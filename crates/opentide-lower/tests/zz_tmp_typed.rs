use opentide_kql::Dialect;
use opentide_lower::kql;

#[test]
fn dump() {
    let table = "datatable(i:long, l:dynamic, m:dynamic, o:dynamic, ['a b']:dynamic, ['index::1']:long)[1, dynamic([[5],6]), dynamic([1]), dynamic({}), dynamic([]), 1]";
    let small = "datatable(i:long, l:dynamic, m:dynamic, o:dynamic)[1, dynamic([[5],6]), dynamic([1]), dynamic({})]";
    for stage in [
        "mv-expand l to typeof(long)",
        "mv-expand l to typeof(string)",
        "mv-expand x=l to typeof(long)",
        "mv-expand with_itemindex=n l to typeof(long)",
        "mv-expand l to typeof(long), m",
        "mv-expand m, l to typeof(long), o to typeof(real)",
        "mv-expand with_itemindex=m l to typeof(long)",
        "mv-expand l to typeof(long) limit 2",
        "mv-expand with_itemindex=n l to typeof(long), m limit 0",
        "mv-expand l to typeof(long) | mv-expand l",
        "mv-expand l to typeof(long), m | mv-expand m",
        "mv-expand l to typeof(long) | mv-apply l on (where l > 0)",
        "extend y = l | mv-expand y to typeof(long)",
        "extend y = l | mv-expand y to typeof(long), l",
        "mv-expand l to typeof(dynamic), m",
        "project l, m | mv-expand l to typeof(datetime), m to typeof(guid)",
        "as T | mv-expand l to typeof(long) | union T",
        "order by i | mv-expand l to typeof(long)",
    ] {
        for (k, t) in [table, small].iter().enumerate() {
            let query = format!("{t} | {stage}");
            for dialect in [Dialect::Sentinel] {
                match kql::lower(&query, dialect) {
                    Ok(l) => println!("=== {k} {stage}\n{}", l.module.write()),
                    Err(_) => println!("=== {k} {stage}\nrefused"),
                }
            }
        }
    }
}
