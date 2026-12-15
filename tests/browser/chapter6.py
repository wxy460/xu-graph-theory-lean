from .common import visit


def check_brooks(p):
    visit(p, "text-6.1-figure64")
    p.wait_for_selector("#colorPanel")

    def color_report():
        return p.locator("#colorSummary").inner_text()

    def coloring(i):
        p.select_option("#colorMode", value=str(i))

    assert "x₄" in color_report() and "→　3" in color_report()
    coloring(1)
    assert "→　2" in color_report()
    p.locator('[data-dot="10"]').press("Enter")
    assert "x₁₁" in color_report()
    p.locator("#colorActions").get_by_text("从头开始").click()
    assert "0 / 11" in color_report()
    p.locator("#colorActions").get_by_text("下一步").click()
    assert "x₁" in color_report()
    coloring(2)
    for omit in range(20):
        p.select_option("#colorCut", str(omit))
        assert (
            "没有同色" in color_report()
            and p.locator("#colorDrawing .omit").count() == 1
        )
    coloring(3)
    assert (
        " = 3" in color_report() and p.locator("#colorDrawing line.route").count() == 3
    )
    p.locator('[data-dot="10"]').click()
    assert (
        " = 0" in color_report() and p.locator("#colorDrawing line.route").count() == 0
    )
    coloring(4)
    p.click('[data-ink="2"]')
    assert "同色边" in color_report() and p.locator("#colorDrawing .clash").count() > 0
    p.click('[data-clear="0"]')
    assert "0 / 11" in color_report()
    p.click('[data-clear="1"]')
    assert "没有同色" in color_report()
    for i, n in [(3, 12), (0, 5), (1, 10)]:
        p.select_option("#colorExample", str(i))
        assert p.locator("#colorDrawing g").count() == n

    visit(p, "ex-6.1.1")
    p.wait_for_selector('#colorDrawing [data-dot="9"]')
    assert p.locator("#colorExample").input_value() == "1"


def check_groetzsch_graph_and_hajos(p):
    visit(p, "text-6.1-force")
    p.wait_for_selector("#colorSummary")
    assert p.input_value("#colorMode") == "5"
    for j, i in enumerate([10, 0, 5, 6, 1]):
        p.locator('[data-dot="' + str(i) + '"]').press("Enter")
        assert p.locator("#colorActions b").inner_text() == str(j + 1) + " / 5"
        assert p.locator("#colorDrawing line.route").count() == 3
        assert "三种颜色" in p.inner_text("#colorSummary")
    p.locator("#colorPanel").get_by_text("后一种").click()
    assert p.locator("#colorActions b").inner_text() == "1 / 5"
    visit(p, "text-6.1-hajos")
    p.wait_for_selector("#hajosProof")
    assert "15 > 12" in p.inner_text("#hajosProof")
    assert p.locator("#hajosPick option").count() > 700
    p.get_by_role("button", name="最多", exact=True).click()
    assert "40 > 12" in p.inner_text("#hajosProof")
    p.select_option("#hajosPick", "5")
    assert "15 > 12" in p.inner_text("#hajosProof")
    p.get_by_role("button", name="13 染色", exact=True).click()
    assert p.locator("#hajosPlot .on").count() == 25
    p.get_by_role("button", name="选取 13 个顶点").click()
    assert p.locator("#hajosPlot .on").count() == 13


def check_kempe_and_subsequences(p):
    visit(p, "thm-6.1.4")
    kp = p.locator("#kempePanel")
    assert kp.locator("#kempePlot g").count() == 10
    for i in [1, 2, 3, 4]:
        kp.locator(f'button[data-step="{i}"]').click()
        assert kp.locator("circle.ring").count() == [4, 3, 3, 1][i - 1]

    assert kp.locator(".kempeRow b").all_text_contents() == ["1", "3", "3", "4", "5"]
    kp.locator('[data-neighbor="1"]').click()
    kp.locator('[data-neighbor="4"]').click()
    assert (
        "同一个" in kp.locator("#kempeStudy").text_content()
        and kp.locator(".ring").count() == 4
    )
    kp.locator('[data-neighbor="2"]').click()
    kp.locator('[data-neighbor="3"]').click()
    assert (
        "不在" in kp.locator("#kempeStudy").text_content()
        and kp.locator(".ring").count() == 3
    )
    visit(p, "ex-6.1.4")
    ms = p.locator("#monotonePanel")
    ms.locator("#monoChoices").wait_for()
    assert ms.locator(".inSeq b").all_text_contents() == ["3", "6", "9", "10"]
    ms.locator('[data-size-mode="0"]').click()
    ms.locator('[data-direction="-1"]').click()
    assert ms.locator(".inSeq b").all_text_contents() == ["3", "2", "1"]
    ms.locator('[data-at="0"]').click()
    ms.locator('[data-at="2"]').click()
    assert ms.locator("button[data-at] b").all_text_contents()[:3] == ["1", "2", "3"]
    for a in ["m", "n"]:
        ms.locator('[data-size="' + a + '"]').select_option("5")
    assert len(ms.locator(".inSeq b").all_text_contents()) == 5
    ms.locator('[data-size-mode="1"]').click()
    ms.locator('[data-direction="1"]').click()
    assert ms.locator(".inSeq b").all_text_contents() == [
        "5",
        "10",
        "15",
        "20",
        "25",
        "26",
    ]


def check_chromatic_polynomial(p):
    visit(p, "problem-6.1.10")
    cp = p.locator("#chromaPanel")
    cp.locator("#countPick").wait_for()
    assert cp.locator("#countPick option").count() == 24
    cp.locator('[data-tab="1"]').click()
    assert (
        cp.locator("#countPick option").count() == 18
        and cp.locator("circle").count() == 8
    )
    cp.locator('[data-tab="2"]').click()
    assert (
        cp.locator("#countPick option").count() == 6
        and cp.locator("circle").count() == 7
    )
    cp.locator("#countPick").select_option("5")
    assert "第 6 种" in cp.locator("#countSwitch").text_content()
    cp.locator("button[data-pos]").last.click()
    assert "第 1 种" in cp.locator("#countSwitch").text_content()
    for k in [1, 2, 3, 4, 5]:
        cp.locator(f'[data-k="{k}"]').click()
        for j, z in enumerate(
            [k * (k - 1) ** 3, k * (k - 1) * (k * k - 3 * k + 3), k * (k - 1) * (k - 2)]
        ):
            cp.locator(f'[data-tab="{j}"]').click()
            assert cp.locator("#countPick option").count() == z
            assert cp.locator("svg").count() == 2 * int(z > 0)


def check_triangle_free(p):
    visit(p, "problem-6.1.9")
    dg = p.locator("#diagonalPanel")
    dg.wait_for()
    for i, n in [(0, 42), (1, 24), (2, 30)]:
        dg.locator(f'[data-diag="{i}"]').click()
        assert dg.locator("#diagSelect option").count() == n
        assert dg.locator("svg").count() == 1 + (i > 0)
        assert dg.locator("path").count() == (14 if i else 7)
        assert dg.locator("path.heavy").count() == 6 * int(i == 1)
        assert dg.locator("g").count() == (11 if i else 6)
        dg.locator('[data-shift="-1"]').click()
        assert dg.locator("#diagSelect").input_value() == str(n - 1)
        dg.locator('[data-shift="1"]').click()
        dg.locator("#diagSelect").select_option(str(n // 2))


def check_edge_coloring(p):
    visit(p, "text-6.2-figure67")
    ep = p.locator("#edgePen")
    ep.wait_for()
    for i, sizes in enumerate([[2, 2, 1], [4, 5, 4, 2], [3, 3, 3, 2]]):
        ep.locator(f'[data-pens="{i}"]').click()

        assert ep.evaluate("el=>el.scrollWidth<=el.clientWidth+1")
        assert ep.locator("#penList button").count() == len(sizes) + 1
        for c, n in enumerate([sum(sizes)] + sizes):
            ep.locator(f'#penList [data-pen="{c}"]').click()
            if i == 2:
                assert ep.locator("#penView button:not(.muted)").count() == n
                assert ep.locator("#penTotals").text_content().endswith(str(n))
            else:
                assert ep.locator("#penView path").count() == sum(sizes)
                assert ep.locator("#penView g").count() == n
                if c:
                    assert (
                        ep.locator("#penView text").all_text_contents() == [str(c)] * n
                    )
        ep.locator("#penView [data-pen]").first.click()

    visit(p, "text-6.2-week")
    p.wait_for_selector("#penView table")
    assert ep.locator("tbody tr").count() == 3


def check_vizing(p):
    visit(p, "text-6.2-figure68")
    viz = p.locator("#vizingPanel")
    viz.wait_for()
    for t in range(6):
        assert viz.locator("#vizingPlot path").count() == 10
        assert viz.locator("path[stroke-dasharray]").count() == int(t < 5)
        assert viz.locator("#vizingProof strong").last.text_content() == (
            "5" if t == 4 else "无"
        )
        assert viz.locator("#vizingPlot text:not(.name)").count() == 9 + int(t == 5)

        if t < 5:
            viz.locator('[data-turn="1"]').click()
    assert viz.locator('[data-turn="1"]').is_disabled()
    viz.locator('[data-turn="-1"]').click()
    assert "染颜色 5" in viz.locator("#vizingApply").text_content()
    viz.locator('[data-turn="0"]').click()
    assert viz.locator('[data-turn="-1"]').is_disabled()
    viz.locator('[data-fan="1"]').click()
    for m in range(1, 6):
        viz.locator(f'[data-mu="{m}"]').click()
        assert viz.locator("#vizingPlot path").count() == 3 * m
        assert viz.locator("#vizingApply").text_content().endswith("= " + str(3 * m))
        assert list(
            map(int, viz.locator("#vizingPlot text:not(.name)").all_text_contents())
        ) == list(range(1, 3 * m + 1))
        assert viz.evaluate("el=>el.scrollWidth<=el.clientWidth+1")

    visit(p, "text-6.2-figure611")
    p.wait_for_selector('#vizingSteps button[data-mu="4"][aria-pressed=true]')


def check_total(p):
    for section, group in [
        ("problem-6.2.10", range(7)),
        ("problem-6.2.5", range(7, 10)),
    ]:
        visit(p, section)
        tab = p.locator("#totalPanel")
        tab.wait_for()
        for i in group:
            tab.locator(f'[data-tableview="{i}"]').click()
            n, k = [
                (2, 3),
                (3, 3),
                (4, 5),
                (5, 5),
                (6, 7),
                (6, 5),
                (8, 8),
                (6, 4),
                (12, 9),
                (9, 7),
            ][i]
            assert tab.locator("#totalGrid tbody tr").count() == n
            assert tab.locator("#totalGrid .diag").count() == (n if i < 7 else 0)
            assert tab.evaluate("el=>el.scrollWidth<=el.clientWidth+1"), (
                i,
                tab.bounding_box(),
            )
            assert tab.locator("#totalGraph g").count() == n
            assert tab.locator("#totalPaint button").count() == k + 1

            for c in range(1, k + 1):
                sel = f'[data-paint="{c}"]'
                tab.locator("#totalGrid " + sel).first.click()
                nc = tab.locator("#totalGrid .diag" + sel).count()
                ne = tab.locator("#totalGrid button[aria-pressed=true]").count()
                assert (
                    tab.locator('#totalGraph path[stroke-width="6"]').count() * 2 + nc
                    == ne
                )
                assert tab.locator('#totalGraph text[fill="white"]').count() == nc
                assert f"颜色 {c}　" in tab.locator("#totalResult").text_content()
                if i in [7, 8]:
                    assert "完备匹配" in tab.locator("#totalResult").text_content()
            tab.locator('#totalPaint [data-paint="0"]').click()
            assert "最大度" in tab.locator("#totalResult").text_content()


def check_lists(p):
    visit(p, "problem-6.2.11")
    lp = p.locator("#listPensPanel")
    lp.wait_for()
    for sz in (2, 3):
        lp.locator(f"[data-lpnum='{sz}']").click()
        for i in range(sz):
            lp.locator(f"[data-lpcolor='{i}']").click()
            for j in range(sz):
                lp.locator(f"[data-lpcolor='{j + 3}']").click()
                assert lp.locator(".lpBlocked").count() == (sz == 2)
                if sz == 2:
                    assert (
                        f"y{'₁₂₃₄'[2 * i + j]}"
                        in lp.locator("#lpStatus").text_content()
                    )
                assert lp.locator("#lpPlot circle").count() == 6
                assert lp.evaluate("el=>el.scrollWidth<=el.clientWidth+1")

    lp.locator("[data-lptype='1']").click()
    for rnd, k in enumerate([3, 2, 1, 2, 1], 1):
        assert lp.locator("button.lpNow").count() == k
        assert lp.locator("#lpPlot path").count() == 9
        assert lp.evaluate("el=>el.scrollWidth<=el.clientWidth+1")

        for e in range(9):
            btn = lp.locator(f"[data-lpedge='{e}']")
            btn.click()
            assert ("→" in lp.locator("#lpStatus").text_content()) == (
                "lpReady" in btn.get_attribute("class")
            )
        lp.locator("button[data-lprank]").click()
        assert lp.locator("#lpGrid strong").count() == 9
        lp.locator("button[data-lprank]").click()
        lp.locator(f"[data-lpround='{rnd % 5 + 1}']").click()


def check_atlas(p):
    visit(p, "text-6.2-figure69")
    at = p.locator("#atlasPanel")
    at.wait_for()
    for i, m in enumerate([3, 5, 7, 9, 10, 8, 10, 11]):
        at.locator("#atIndex").select_option(str(i))
        assert at.locator("#atPicture path").count() == m
        assert "第二类图" in at.locator("#atNumber").text_content()
        assert at.evaluate("el=>el.scrollWidth<=el.clientWidth+1")

    at.locator("#atIndex").select_option("0")
    for i in (0, 1):
        at.locator(f"[data-atpt='{i}']").click()
    assert "第一类图" in at.locator("#atNumber").text_content()
    at.locator("[data-atpair='1-2']").click()
    assert "不连通" in at.locator("#atNumber").text_content()
    at.locator("[data-atreset]").click()
    assert "第二类图" in at.locator("#atNumber").text_content()
    at.locator("[data-atmode='1']").click()
    assert at.locator("#atIndex option").count() == 143
    assert (
        at.evaluate("""panel=>{
      const sel=s=>panel.querySelector(s),all=s=>Array.from(panel.querySelectorAll(s));
      let twos=0;
      for(let i=0;i<143;i++){
        sel("#atIndex").value=i;sel("#atIndex").dispatchEvent(new Event("change",{bubbles:true}));
        const text=sel("#atNumber").textContent;
        if(text.includes("第二类图"))twos++;
        if(!text.includes("χ′"))return -1;
        const t=all("#atMatrix tbody tr").map(row=>Array.from(row.querySelectorAll("td"),e=>Number(e.textContent)));
        if(t.some(r=>r.filter(Boolean).length!==new Set(r.filter(Boolean)).size))return -2;
        if(all("#atPicture path").length*2!==t.flat().filter(Boolean).length)return -3;
      }
      return twos;
    }""")
        == 8
    )
    at.locator("#atKind").select_option("2")
    at.locator("#atOrder").select_option("5")
    assert at.locator("#atIndex option").count() == 4
    at.locator("[data-atmode='2']").click()
    for i, m in enumerate([3, 7, 9, 21]):
        at.locator("#atIndex").select_option(str(i))
        assert at.locator("#atPicture path").count() == m
        assert "χ′ = " + str(i + 3) in at.locator("#atNumber").text_content()
        at.locator("[data-atpen='1']").click()
        assert at.locator('#atPicture path[stroke-width="6"]').count() >= 1
        at.locator("[data-atpen='0']").click()
        assert at.evaluate("el=>el.scrollWidth<=el.clientWidth+1")


def check_asymptotics(p):
    visit(p, "text-6.2-limit")
    rc = p.locator("#racePanel")
    rc.wait_for()
    for mode in (0, 1):
        rc.locator(f'[data-rcmode="{mode}"]').click()
        for step in range(4):
            rc.locator(f'[data-rcstep="{step}"]').click()
            assert rc.locator("#rcPlot path").count() == (3 if mode else 10) + step * 2
            assert list(map(int, rc.locator("#rcSummary b").all_text_contents())) == [
                2 + step * 2,
                2 if mode or not step else 3,
                step * 2 - int(not mode and step > 0),
            ]
            assert rc.locator("#rcScores [data-rcnode]").count() == 10
            rc.locator("#rcPlot [data-rcnode='0']").click()
            assert rc.locator('#rcScores button[aria-pressed="true"]').count() == 1
            assert rc.locator('#rcPlot path[opacity="1"]').count() == 2 + step * 2
            rc.locator('#rcScores [data-rcnode="0"]').click()
            assert rc.evaluate("el=>el.scrollWidth<=el.clientWidth+1")


def check_face_coloring(p):
    visit(p, "thm-6.3")
    ta = p.locator("#taitPanel")
    ta.wait_for()
    assert ta.locator("#taPlot g[data-taedge]").count() == 12
    seen = set()
    for _ in range(24):
        ta.locator("[data-tanext]").click()
        cur = tuple(ta.locator("#taPlot g[data-taedge] text").all_text_contents())
        assert len(cur) == 12 and len(set(cur)) == 3
        seen.add(cur)
    assert len(seen) == 24
    for e in (8, 0, 5, 11):
        ta.locator(f'#taPlot [data-taedge="{e}"]').click()
        assert (
            ta.locator(f'#taEdgeKeys [data-taedge="{e}"]').get_attribute("aria-pressed")
            == "true"
        )
        for mode in [0, 1, 2]:
            ta.locator(f'[data-tamode="{mode}"]').click()
            x, y, z = (
                int(k, 2) for k in ta.locator("#taEquation b").all_text_contents()
            )
            assert x ^ y == z
            if mode:
                assert ta.locator('#taPlot path[stroke-width="4.5"]').count() == 8
    ta.locator("[data-taprev]").click()
    ta.locator("[data-tarow]").click()
    ta.locator('[data-tamode="0"]').click()
    assert (
        list(map(int, ta.locator("#taPlot g[data-taedge] text").all_text_contents()))
        == [1, 3, 1, 3] * 2 + [2] * 4
    )
    ta.locator('#taEdgeKeys [data-taedge="8"]').click()


def check_heawood(p):
    visit(p, "problem-6.3.7")
    ka = p.locator("#auditPanel")
    ka.wait_for()
    for i, n in enumerate([9, 25, 9]):
        ka.locator(f'[data-kaindex="{i}"]').click()
        assert ka.locator("#kaPlot [data-kanode]").count() == n
        for j in range(7):
            ka.locator(f'[data-kashow="{j}"]').click()
            assert ka.locator("#kaPlot path.kaBad").count() == int(j == 4)
            if j == 4:
                assert "xy" in ka.locator("#kaStatus").inner_text()

            if j == 5:
                assert ("无法" in ka.locator("#kaStatus").inner_text()) == (n == 25)
            if j == 6:
                assert "u" not in ka.locator("#kaPlot text").all_text_contents()
        ka.locator("#kaRing button").first.click()
        assert "u₁" in ka.locator("#kaStatus").text_content()
        ka.locator("[data-kazoom]").click()
        ka.locator("[data-kazoom]").click()
        ka.locator("[data-kastep='-1']").click()
        assert ka.locator("[data-kashow='5']").get_attribute("aria-pressed") == "true"
        assert ka.evaluate("el=>el.scrollWidth<=el.clientWidth+1")


def check_configurations(p):
    visit(p, "problem-6.3.8")
    p.locator("#riTypes button").first.wait_for()
    for i, (total, blocked) in enumerate([(12, 0), (24, 0), (84, 24), (240, 120)]):
        p.locator(f'[data-riform="{i}"]').click()
        assert p.locator("#riNav span").inner_text() == f"1 / {total}"
        p.locator('[data-ridir="-1"]').click()
        assert p.locator("#riNav span").inner_text() == f"{total} / {total}"
        p.locator('[data-rimode="1"]').click()
        p.locator("[data-riink]").last.click()
        assert p.locator("#riPlot text").first.text_content() in "1234"
        if blocked:
            p.locator('[data-rimode="2"]').click()
            assert p.locator("#riNav span").inner_text() == f"1 / {blocked}"
            assert not p.locator("#riFree button").count()
            assert p.locator("#riPlot text").first.text_content() == "u"
        assert p.locator("#rimInkPanel").evaluate(
            "el=>el.scrollWidth<=el.clientWidth+1"
        )

    visit(p, "problem-6.3.2")
    area = p.locator("#inkFlowPanel")
    area.wait_for()
    assert area.locator("polygon").count() == 10
    assert "面度 5" in area.inner_text()
    area.locator("#ifKeys [data-ifpick='10']").click()
    assert "面度 12" in area.inner_text()
    area.locator("#ifModes [data-ifmode='1']").click()
    assert "割边的流量为 0" in area.inner_text()


def check_flows(p):
    visit(p, "text-6.4-figure618")
    area = p.locator("#inkFlowPanel")
    area.locator("#ifKeys [data-ifpick='1']").wait_for()
    assert "负值弧数 1" in area.inner_text()
    area.locator("#ifKeys [data-ifpick='1']").click()
    assert "负值弧数 0" in area.inner_text()
    for j in range(6):
        area.locator(f"#ifKeys [data-ifpick='{j}']").click()
        assert area.locator("tbody td:last-child").all_text_contents() == ["0"] * 4
    area.locator("[data-ifreset]").click()
    assert "负值弧数 1" in area.inner_text()
    for j in (1, 2, 3, 4, 5):
        area.locator(f"#ifModes [data-ifmode='{j}']").click()
        if j < 4:
            assert area.locator("tbody td:last-child").all_text_contents() == ["0"] * 4
        if j == 4:
            area.locator("#ifKeys [data-ifpick='3']").click()
            assert "两个偶子图共有" in area.inner_text()
        if j == 5:
            for r in range(10):
                area.locator(f"#ifKeys [data-ifpick='{r}']").click()
                assert area.locator("tbody td:last-child").inner_text() == "0"

    visit(p, "problem-6.4.7")
    area = p.locator("#inkFlowPanel")
    area.wait_for()
    assert "最大绝对值 5" in area.inner_text()
    for i in range(15):
        assert f"{i + 1} / 15" in area.inner_text()
        for j in [6, 7, 8, 9] if i == 0 or i == 8 else [9]:
            area.locator(f"#ifNav [data-ifmode='{j}']").click()
            a, second, c, d = map(
                int,
                [
                    s.replace("−", "-")
                    for s in area.locator("#ifReport td").all_inner_texts()
                ],
            )
            assert (
                a + 2 * second == c
                and 3 * a + second == d
                and 1 <= c <= 5
                and 1 <= abs(d) <= 5
            )
            assert "最大绝对值 " + str([1, 2, 5, 5][j - 6]) in area.inner_text()
            assert (
                int(area.locator("tr.ifSelected td").inner_text().replace("−", "-"))
                == [a, second, c, d][j - 6]
            )
        area.locator("#ifKeys button").last.click()
    area.locator("#ifPlot g[data-ifpick='8'] circle").click()
    assert "9 / 15" in area.inner_text()
    assert area.locator("tr.ifSelected td").inner_text() == "5"
    area.locator("#ifModes button").nth(5).click()
    assert "Petersen 图的正 5 流" in area.inner_text()


def check_four_color(p):
    for slug in (
        "text-6.3-four",
        "text-6.3-edges",
        "text-6.3-nocounter",
        "text-6.4-planefour",
        "def-6.3-p269-2",
    ):
        visit(p, slug)
        p.locator("#fourProof").wait_for()
        assert p.locator("#fourProof a").count() == 3
        assert (
            p.locator("#fourProof a")
            .first.get_attribute("href")
            .endswith("/vendor/README.md")
        )
        assert "20fa34599f5189dd569d96dd22f306c94ab1c446" in p.locator(
            "#fourProof a"
        ).nth(1).get_attribute("href")
        assert p.locator("#fourProof").evaluate("e=>e.scrollWidth<=e.clientWidth+1")
        assert any("MapFour." in s for s in p.locator(".codehead b").all_inner_texts())
        if slug == "text-6.3-four":
            p.locator(".codebox details summary").first.click()
            assert set(
                p.locator(".codebox details span").first.inner_text().split(" · ")
            ) == {"propext", "Classical.choice", "Quot.sound"}
            p.locator("#fourProof a").last.click()
            p.wait_for_url("**#text-6.3-regions")
            assert "MapFour.xy" in p.locator(".codehead b").first.inner_text()
    visit(p, "problem-6.3.9")
    assert not p.locator("#fourProof").count()


def check_mod_three(p):
    visit(p, "text-6.4-sixedge")
    p.locator("#triFlowPanel").wait_for()
    assert "共 8 组" in p.locator("#tfCount").text_content()
    assert p.locator("#tfDrawing path").count() == 20
    assert p.locator("#tfLift").is_enabled()
    p.locator("#tfLift").click()
    assert p.locator("#tfTable tr").nth(3).locator("td").all_text_contents() == [
        "0",
        "0",
        "0",
    ]
    p.locator("#tfPrev").click()
    assert "第 8 组" in p.locator("#tfCount").text_content()
    p.locator("#tfNext").click()
    p.locator("#tfStart").click()
    p.locator("#tfGraph").select_option("1")
    assert "共 6 组" in p.locator("#tfCount").text_content()
    assert p.locator("#tfDrawing path").count() == 18
    p.locator("#tfFilter").select_option("2")
    p.locator("#tfA").select_option("1")
    p.locator("#tfB").select_option("1")
    assert p.locator("#tfC").text_content().endswith("1")
    assert p.locator("#tfLift").is_disabled()
    p.locator("#tfCA").select_option("5")
    assert p.locator("#tfFilter").input_value() == "0"
    assert "共 54 组" in p.locator("#tfCount").text_content()
    assert not p.locator("#tfResidues").is_visible()
    p.locator("#tfGraph").select_option("0")
    assert "共 80 组" in p.locator("#tfCount").text_content()
    p.locator("#tfAB").select_option("2")
    assert p.locator("#tfTable tr").nth(1).locator("td").first.text_content() == "1"
    visit(p, "text-6.4-nofive")
    p.wait_for_function("document.getElementById('tfGraph')?.value==='1'")
    assert p.locator("#tfDrawing path").count() == 18


def check_kochol(p):
    visit(p, "text-6.4-kochol")
    p.locator("#kwFlowPanel").wait_for()
    assert "第 1 组，共 100 组" in p.locator("#kwCount").text_content()
    assert p.locator("#kwDrawing polygon").count() == 15
    assert p.locator("#kwDrawing g[data-kw]").count() == 5
    assert "四条边" in p.locator("#kwWhy").text_content()
    p.locator("#kwPrev").click()
    assert "第 100 组" in p.locator("#kwCount").text_content()
    p.locator("#kwNext").click()
    p.locator("#kwDrawing g[data-kw='0']").click()
    assert p.locator("#kwTable tr.kwOn").get_attribute("data-kw") == "0"
    p.locator("#kwSet").select_option("1")
    assert "共 30 组" in p.locator("#kwCount").text_content()
    p.locator("#kwNext").click()
    p.locator("#kwGood button").first.click()
    assert "四条边" in p.locator("#kwWhy").text_content()
    p.locator("#kwTable tr[data-kw='1']").click()
    assert "顶点 1" in p.locator("#kwWhy").text_content()
    visit(p, "text-6.4-kodd")
    p.wait_for_function(
        "document.getElementById('kwSet')?.value==='1' && document.getElementById('kwCount')?.textContent.startsWith('第 1 组')"
    )
    assert "共 30 组" in p.locator("#kwCount").text_content()


def check_two_match(p):
    visit(p, "text-6.2-rematch")
    panel=p.locator("#twoMatchPanel")
    panel.wait_for()
    assert panel.locator("option").count()==15
    assert panel.locator("tbody td").count()==64
    assert panel.locator("[data-tmedge]").count()==8
    panel.locator("[data-tmmode='1']").click()
    assert panel.locator("#twoMatchMatrix button").all_text_contents()==["?"]*16
    for i in range(15):
        panel.locator("select").select_option(str(i))
        j=i%8
        panel.locator(f"[data-tmedge='{j}']").click()
        assert panel.locator("#twoMatchSelected b").count()==5
        assert panel.locator(f"[data-tmpick='{j}'][aria-pressed=true]").count()==2
        assert panel.locator("#twoMatchCycles b").count()==16
    panel.locator("[data-tmturn='1']").click()
    assert panel.locator("select").input_value()=="0"
    panel.locator("[data-tmturn='-1']").click()
    assert panel.locator("select").input_value()=="14"
    panel.locator("[data-tmmode='0']").click()
    assert panel.locator("#twoMatchMatrix b").count()==48
    panel.locator("[data-tmmode='2']").click()
    assert panel.locator("#twoMatchMatrix b").count()==56
    panel.locator("[data-tmpick='7']").first.click()
    assert panel.locator("[data-tmedge='7'][aria-pressed=true]").count()==1
    assert "新颜色" in panel.locator("#twoMatchSelected").inner_text()


def check_delayed(p):
    visit(p, "text-6.2-totalnine")
    panel=p.locator("#delayedPanel")
    panel.wait_for()
    assert panel.locator("[data-dledge]").count()==9
    assert panel.locator("[data-dlv]").count()==8
    assert panel.locator("tbody tr").count()==8
    panel.locator("[data-dlstep='0']").click()
    assert panel.locator("path[stroke-dasharray]").count()==6
    assert panel.locator(".wrong").count()==6
    panel.locator("[data-dlstep='1']").click()
    assert panel.locator("[marker-end]").count()==5
    panel.locator("[data-dlstep='2']").click()
    for i in range(6):
        assert f"第 {i+1} 种" in panel.locator("#dlCases").inner_text()
        assert panel.locator(".wrong").count()==0
        assert panel.locator("[marker-end]").count()==6
        panel.locator("[data-dlrule='1']").click()
        assert panel.locator(".wrong").count()>0
        assert "选法 0" in panel.locator("#dlStatus").inner_text()
        panel.locator("[data-dlrule='2']").click()
        panel.locator("[data-dlstep='3']").click()
        assert panel.locator("[marker-end]").count()==0
        assert panel.locator("path[stroke-dasharray]").count()==0
        panel.locator("[data-dlstep='2']").click()
        panel.locator("[data-dlturn='1']").click()
    panel.locator("[data-dlv='5']").click()
    assert panel.locator("#dlSelection span").count()==3
    panel.locator("[data-dledge='5']").click()
    assert panel.locator("[data-dlstep='3']").is_disabled()
    panel.locator("[data-dledge='5']").press("Enter")
    assert panel.locator("[data-dledge='5']").get_attribute("aria-label").endswith("颜色 6")
    panel.locator("[data-dlreset]").click()
    assert panel.locator("[data-dlstep='3']").is_enabled()
    panel.locator("[data-dlturn='-1']").click()
    assert "第 6 种" in panel.locator("#dlCases").inner_text()
    panel.locator("[data-dlstep='3']").click()
    visit(p, "text-6.2-totalcapacity")
    panel.locator("[data-dlrule='1'][aria-pressed='true']").wait_for()
    assert "选法 0" in panel.locator("#dlStatus").inner_text()


def check_split_seven(p):
    visit(p, "text-6.2-splitseven")
    panel=p.locator("#splitSevenPanel")
    panel.wait_for()
    assert panel.locator("#splitSevenMatrix tbody td").count()==81
    assert panel.locator("[data-ssedge]").count()==58
    assert panel.locator("#splitSevenPlot line").count()==8
    panel.locator("[data-ssedge='28']").first.click()
    assert panel.locator("#splitSevenPlot line").count()==9
    panel.locator("[data-ssturn='1']").click()
    assert panel.locator("[data-ssedge='0'][aria-pressed=true]").count()==2
    panel.locator("[data-ssturn='-1']").click()
    assert panel.locator("[data-ssedge='28'][aria-pressed=true]").count()==2
    panel.locator("[data-ssink='3']").click()
    assert panel.locator("#splitSevenPlot line").count()==5
    for i in range(3):
        panel.locator(f"[data-sspair='{i}']").click()
        assert panel.evaluate("""el=>{
          for(let j=0;j<29;j++){
            el.querySelector('[data-ssedge="'+j+'"]').click();
            const cells=el.querySelectorAll('[data-ssedge="'+j+'"][aria-pressed=true]');
            if(cells.length!==2||cells[0].innerText!=='×')return false;
            if(el.querySelectorAll('#splitSevenPlot line').length!==5)return false;
            if(el.querySelectorAll('.ssFade').length!==48)return false;
          }
          return true;
        }""")
    panel.locator("[data-ssreset]").click()
    assert panel.locator("[data-sspair='0'][aria-pressed=true]").count()==1
    assert panel.locator("#splitSevenInfo b").count()==7


def check_six_map(p):
    visit(p, "text-6.2-sixdrawing")
    panel=p.locator("#sixMapPanel")
    panel.wait_for()
    assert panel.locator("[data-smline]").count()==24
    assert panel.locator("#smSummary strong").all_text_contents()==["24","24"]
    panel.locator("[data-smedge='3']").click()
    assert "公共邻点 0、5、7" in panel.locator("#smStatus").inner_text()
    panel.locator("[data-smgraph='1']").click()
    assert panel.locator("[data-smline]").count()==23
    assert panel.locator("#smSummary strong").all_text_contents()==["23","19"]
    assert panel.locator("[data-smedge='3']").get_attribute("aria-pressed")=="true"
    panel.locator("[data-smedge='1']").focus()
    p.keyboard.press("Enter")
    assert panel.locator("[data-smedge='1']:focus").count()==1
    assert "公共邻点 5" in panel.locator("#smStatus").inner_text()
    panel.locator("[data-smmode='1']").click()
    panel.locator("[data-smink='3']").click()
    assert panel.locator("#smPlot line[opacity='1']").count()==4
    for d in [0,1]:
        panel.locator(f"[data-smgraph='{d}']").click()
        assert panel.evaluate("""(el,d)=>{
          const press=(k,i)=>el.querySelector('[data-'+k+'="'+i+'"]').dispatchEvent(new MouseEvent("click",{bubbles:true,detail:1}));
          for(let mode=0;mode<=1;mode++){
            press('smmode',mode);
            for(let i=d;i<24;i++){
              press(i%2?'smedge':'smline',i);
              const button=el.querySelector('[data-smedge="'+i+'"]');
              if(button.getAttribute('aria-pressed')!=='true')return false;
              const status=el.querySelector('#smStatus').textContent;
              if(!status.startsWith('边 '+button.firstChild.textContent))return false;
              const count=el.querySelectorAll('#smPlot line[opacity="1"]').length;
              if(count!==(mode?24-d:1+2*Number(button.lastChild.textContent)))return false;
            }
          }
          for(let c=1;c<=6;c++){
            press('smink',c);
            const nodes=[...el.querySelectorAll('#smPlot line[opacity="1"]')].map(line=>line.parentElement.querySelector('title').textContent).join('');
            if(nodes.length!==new Set(nodes).size||!nodes.length)return false;
          }
          return true;
        }""",d)
    panel.locator("[data-smink='0']").click()
    assert panel.locator("#smPlot line[opacity='1']").count()==23
