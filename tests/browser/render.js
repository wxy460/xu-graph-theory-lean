([start, stop]) => {
    const failures = [], drawings = new Set();
    const article = document.getElementById("detail");
    for (const row of db.targets.slice(start, stop)) {
        try {
            selected = row;
            renderDetail();
            const check = (ok, part) => {if (!ok) failures.push([row.id, part])};
            const text = s => article.querySelector(s)?.textContent;
            check(text("h2").includes(row.title), "title");
            check(text("#readPage").includes(String(Number(row.page) + 17)), "PDF");
            check(text(".pill") === states[row.state], "state");
            if (row.note) check(text(".note") === row.note, "note");
            const code = [...article.querySelectorAll("section.codebox")];
            const expected = row.declarations.split(" ").filter(Boolean);
            check(code.length === expected.length, "declarations");
            for (const [i, item] of code.entries()) {
                const name = expected[i], d = db.declarations[name];
                const source = item.querySelector("a").getAttribute("href");
                check(item.querySelector("b").textContent === name, name);
                check(item.querySelector("code").textContent === d.source, name + " source");
                check(item.querySelector("details pre").textContent === d.signature, name + " type");
                check(item.querySelector("details span").textContent ===
                    (d.axioms.join(" · ") || "无公理依赖"), name + " axioms");
                check(source.endsWith("/" + d.path + "#L" + d.start + "-L" + d.end), name + " lines");
            }
            const unique = new Set();
            for (const e of article.querySelectorAll("[id]")) {
                check(!unique.has(e.id), "duplicate " + e.id);
                unique.add(e.id);
            }
            for (const link of article.querySelectorAll('a[href^="#"]')) {
                check(index.has(link.hash.slice(1)), link.hash);
            }
            for (const el of article.querySelectorAll(".viz, .diagram, .figures")) {
                const name = el.id || el.className;
                drawings.add(name);
                check(el.scrollWidth <= el.clientWidth + 1, name + " width " + el.scrollWidth + "/" + el.clientWidth);
            }
            check(article.scrollWidth <= article.clientWidth + 1, "article width " + article.scrollWidth + "/" + article.clientWidth);
        } catch (e) {
            failures.push([row.id, String(e)]);
        }
    }
    return [failures, [...drawings]];
}
