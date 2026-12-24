//! The server's answer to one request ([`Reply`]), kept as the JSON text the
//! client reads. `lsp-server`'s `Response` holds a tree of values: a list of
//! a few thousand items was built as a tree, copied and written out, which
//! was most of what a completion or a workspace pull cost.
//!
//! Verus: out of scope (rule 4): the text is `serde_json`'s, compared with `lsp-server`'s own by the
//! tests.

use std::io::{self, Write};

use lsp_server::{ErrorCode, RequestId, ResponseError};
use serde::Serialize;

/// What the server answers a request with.
#[derive(Debug)]
pub(crate) struct Reply {
    pub id: RequestId,
    /// The result as JSON text, or why there is none.
    pub result: Result<Vec<u8>, ResponseError>,
}

/// The message a failed request is answered with.
#[derive(Serialize)]
struct Failure<'a> {
    jsonrpc: &'static str,
    id: &'a RequestId,
    error: &'a ResponseError,
}

impl Reply {
    /// The answer `result`.
    pub(crate) fn ok(id: RequestId, result: &impl Serialize) -> Self {
        match serde_json::to_vec(result) {
            Ok(text) => Self {
                id,
                result: Ok(text),
            },
            Err(err) => Self::err(
                id,
                ErrorCode::InternalError,
                format!("the result is not JSON: {err}"),
            ),
        }
    }

    /// The refusal `code`, which the client may show as `message`.
    pub(crate) fn err(id: RequestId, code: ErrorCode, message: impl Into<String>) -> Self {
        Self {
            id,
            result: Err(ResponseError {
                code: code as i32,
                message: message.into(),
                data: None,
            }),
        }
    }

    /// A refusal the client answers by asking again: the server cannot answer
    /// yet, where an empty answer is one the client keeps.
    pub(crate) fn retrigger(id: RequestId, message: impl Into<String>) -> Self {
        let mut reply = Self::err(id, ErrorCode::ServerCancelled, message);
        if let Err(error) = &mut reply.result {
            error.data = Some(serde_json::json!({ "retriggerRequest": true }));
        }
        reply
    }

    /// Writes the message, framed.
    pub(crate) fn write(&self, writer: &mut dyn Write) -> io::Result<()> {
        let body = match &self.result {
            Ok(result) => {
                let id = serde_json::to_vec(&self.id)?;
                [
                    br#"{"jsonrpc":"2.0","id":"#.as_slice(),
                    &id,
                    br#","result":"#,
                    result,
                    b"}",
                ]
                .concat()
            }
            Err(error) => serde_json::to_vec(&Failure {
                jsonrpc: "2.0",
                id: &self.id,
                error,
            })?,
        };
        write!(writer, "Content-Length: {}\r\n\r\n", body.len())?;
        writer.write_all(&body)?;
        writer.flush()
    }
}

#[cfg(test)]
mod tests {
    use serde_json::{Value, json};

    use super::*;

    fn written(reply: &Reply) -> Value {
        let mut out = Vec::new();
        reply.write(&mut out).unwrap();
        let text = String::from_utf8(out).unwrap();
        let (header, body) = text.split_once("\r\n\r\n").unwrap();
        assert_eq!(header, format!("Content-Length: {}", body.len()));
        serde_json::from_str(body).unwrap()
    }

    /// Each answer is the message `lsp-server` writes for the same result.
    #[test]
    fn a_reply_is_the_message_lsp_server_writes() {
        use lsp_server::{Message, Response};
        let same = |reply: &Reply, response: Response| {
            let mut out = Vec::new();
            Message::Response(response).write(&mut out).unwrap();
            let text = String::from_utf8(out).unwrap();
            let body: Value = serde_json::from_str(text.split_once("\r\n\r\n").unwrap().1).unwrap();
            assert_eq!(written(reply), body);
        };
        for id in [RequestId::from(7), RequestId::from("a \"b\" é".to_owned())] {
            for result in [Value::Null, json!([]), json!({ "a": ["é😀", 1.5, null] })] {
                same(
                    &Reply::ok(id.clone(), &result),
                    Response::new_ok(id.clone(), result),
                );
            }
            same(
                &Reply::err(id.clone(), ErrorCode::RequestFailed, "no \"x\""),
                Response::new_err(
                    id.clone(),
                    ErrorCode::RequestFailed as i32,
                    "no \"x\"".to_owned(),
                ),
            );
        }
        assert_eq!(
            written(&Reply::retrigger(1.into(), "loading"))["error"],
            json!({
                "code": -32802,
                "message": "loading",
                "data": { "retriggerRequest": true },
            })
        );
    }
}
