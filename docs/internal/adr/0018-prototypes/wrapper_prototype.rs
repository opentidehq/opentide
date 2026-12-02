//! Prototype of design (a): wrappers around `Arc<core type>`, getters that lift nested values.
use std::sync::Arc;
use opentide_schema as core;
use pyo3::prelude::*;
use pyo3::sync::PyOnceLock;

#[pyclass(frozen, eq, name = "Organisation", module = "_proto")]
#[derive(PartialEq)]
struct Organisation(Arc<core::objects::metadata::Organisation>);

#[pymethods]
impl Organisation {
    #[getter]
    fn uuid(&self) -> String { self.0.uuid.clone() }
    #[getter]
    fn name(&self) -> String { self.0.name.clone() }
}

#[pyclass(frozen, eq, name = "ObjectMetadata", module = "_proto")]
struct ObjectMetadata(Arc<core::objects::metadata::ObjectMetadata>, PyOnceLock<Py<Organisation>>);
impl PartialEq for ObjectMetadata { fn eq(&self, o: &Self) -> bool { self.0 == o.0 } }

#[pymethods]
impl ObjectMetadata {
    #[getter]
    fn uuid(&self) -> String { self.0.uuid.clone() }
    #[getter]
    fn tlp(&self) -> String { self.0.tlp.clone() }
    #[getter]
    fn contributors(&self) -> Option<Vec<String>> { self.0.contributors.clone() }
    /// Clone-per-access.
    #[getter]
    fn organisation(&self) -> Option<Organisation> {
        self.0.organisation.as_ref().map(|o| Organisation(Arc::new(o.clone())))
    }
    /// Built once, then the same object.
    #[getter]
    fn organisation_cached<'py>(&self, py: Python<'py>) -> PyResult<Option<Py<Organisation>>> {
        let Some(o) = self.0.organisation.as_ref() else { return Ok(None) };
        Ok(Some(self.1.get_or_try_init(py, || Py::new(py, Organisation(Arc::new(o.clone()))))?.clone_ref(py)))
    }
}

#[pyclass(frozen, eq, name = "RuleMetadata", module = "_proto")]
#[derive(PartialEq)]
struct RuleMetadata(Arc<core::objects::metadata::RuleMetadata>);
#[pymethods]
impl RuleMetadata {
    #[getter]
    fn uuid(&self) -> String { self.0.uuid.clone() }
    #[getter]
    fn reviewed(&self) -> Option<String> { self.0.reviewed.clone() }
}

#[pyclass(frozen, eq, name = "DetectionRule_v1_1", module = "_proto")]
struct Rule(Arc<core::objects::rule::RuleV1_1>, PyOnceLock<Py<RuleMetadata>>);
impl PartialEq for Rule { fn eq(&self, o: &Self) -> bool { self.0 == o.0 } }

#[pymethods]
impl Rule {
    #[getter]
    fn name(&self) -> String { self.0.name.clone() }
    #[getter]
    fn techniques(&self) -> Vec<String> { self.0.techniques.clone() }
    #[getter]
    fn metadata(&self) -> RuleMetadata { RuleMetadata(Arc::new(self.0.metadata.clone())) }
    #[getter]
    fn metadata_cached(&self, py: Python<'_>) -> PyResult<Py<RuleMetadata>> {
        Ok(self.1.get_or_try_init(py, || Py::new(py, RuleMetadata(Arc::new(self.0.metadata.clone()))))?.clone_ref(py))
    }
    /// The whole configurations block, cloned (the cost a nested block with many members has).
    #[getter]
    fn configurations_size(&self) -> usize {
        let c = self.0.configurations.clone();
        usize::from(c.is_some())
    }
}

#[pyfunction]
fn rule(json: &str) -> PyResult<Rule> {
    let v: core::objects::rule::RuleV1_1 = serde_json::from_str(json).map_err(|e| pyo3::exceptions::PyValueError::new_err(e.to_string()))?;
    Ok(Rule(Arc::new(v), PyOnceLock::new()))
}
#[pyfunction]
fn metadata(json: &str) -> PyResult<ObjectMetadata> {
    let v: core::objects::metadata::ObjectMetadata = serde_json::from_str(json).map_err(|e| pyo3::exceptions::PyValueError::new_err(e.to_string()))?;
    Ok(ObjectMetadata(Arc::new(v), PyOnceLock::new()))
}

#[pymodule]
fn _proto(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<Organisation>()?; m.add_class::<ObjectMetadata>()?; m.add_class::<RuleMetadata>()?; m.add_class::<Rule>()?;
    m.add_function(wrap_pyfunction!(rule, m)?)?; m.add_function(wrap_pyfunction!(metadata, m)?)?;
    Ok(())
}
