from .common import visit


def check_automorphisms(p):
    visit(p, "ex-7.1.2")
    p.wait_for_selector("#paDots button")

    def pa_move(k, v=0):
        p.locator(
            '#petActPanel button[data-pa="' + k + '"][data-v="' + str(v) + '"]'
        ).click()

    def pa_map():
        return [
            int(t.split("→")[-1]) - 1
            for t in p.locator("#paDots button").all_text_contents()
        ]

    assert len(pa_map()) == 10 and "120" in p.locator("#paNav").text_content()
    pa_move("unit")
    assert pa_map() == list(range(10))
    pa_move("step", -1)
    assert "第 120 个" in p.locator("#paNav").text_content()
    pa_move("swap", 1)
    pa_move("swap", 4)
    before = pa_map()
    p.locator('#paPlots svg:first-child [data-v="3"]').press("Enter")
    assert p.locator("#paPlots svg:last-child .paPick").get_attribute("data-v") == "3"
    pa_move("inverse")
    assert [pa_map()[v] for v in before] == list(range(10))
    pa_move("mode", 1)
    p.select_option("#paOrder", "10")
    pa_move("type", 1)
    assert pa_map() == [(1 - i) % 10 for i in range(10)]
    p.select_option("#paOrder", "3")
    assert pa_map() == [1, 0, 2]
    pa_move("mode", 2)
    assert len(pa_map()) == 3 and "共 3 个" in p.locator("#paNav").text_content()
    assert p.locator("#paPlots svg:first-child .paHot").count() == 1
    visit(p, "text-7.1-cube")
    p.wait_for_selector(".codebox")
    assert "signedIso" in p.locator("main").text_content()
    visit(p, "ex-7.1.1")
    p.wait_for_selector("#paNav")


def check_circulants(p):
    visit(p, "text-7.2-figure75")
    p.wait_for_selector("#csRings .csSite")

    def cs_btn(key, i):
        p.locator('[data-cs="' + key + '"][data-i="' + str(i) + '"]').click()

    def cs_text(selector="#csStatus"):
        return p.locator(selector).text_content()

    assert p.locator("#csRings svg:first-child .csHot").count() == 2
    assert "D(8, {1, 2})" in cs_text("#csLabel")
    p.locator('[data-cs="side0"][data-i="3"]').press("Enter")
    cs_btn("side1", 2)
    assert "3→2" in cs_text() and "0→7" in cs_text()
    cs_btn("case", 7)
    assert "非强连通" in cs_text("#csLabel") and "{0, 2, 4, 6}" in cs_text()
    cs_btn("step", 1)
    assert "非强连通" not in cs_text("#csLabel")
    p.select_option("#csN", "12")
    cs_btn("type", 0)
    cs_btn("step", 6)
    assert p.locator("#csRings svg:first-child .csHot").count() == 7
    cs_btn("case", 4)
    cs_btn("print", 1)
    assert "没有保持" in cs_text()
    cs_btn("print", 0)
    assert p.locator("#csRings svg:first-child .csHot").count() == 2
    cs_btn("case", 9)
    assert "1→2" in cs_text() and "2→1" in cs_text()
    cs_btn("case", 8)
    assert "不能延拓" in cs_text()
    assert p.locator("#csRings .csRemoved").count() == 2
    cs_btn("side1", 0)
    assert "恒等置换" in cs_text()
    cs_btn("delete", 0)
    assert p.locator("#csRings svg:first-child .csHot").count() == 2
    cs_btn("case", 2)
    assert p.locator("#csRings svg:first-child .csHot").count() == 3
    cs_btn("delete", 1)
    assert (
        p.locator("#csRings svg:first-child .csLine").count() == 9
        and "可以延拓" in cs_text()
    )
    visit(p, "problem-7.2.8")
    p.wait_for_selector("#csRings .csRemoved")
    assert "不能延拓" in cs_text()


def check_semisymmetric(p):
    visit(p, "def-7.2-p298-4")
    p.wait_for_selector("#seCount")

    def se_arg(k, i):
        return p.locator(f'#semiPanel [data-se="{k}"][data-i="{i}"]').first

    def se_hit():
        return int(p.locator("#seCount").inner_text())

    assert se_hit() == 19
    assert (
        p.locator(".seNode.seHit").count() == 19 and p.locator(".seRail").count() == 27
    )
    p.select_option("#seSelect", "27")
    assert se_hit() == 23 and p.locator(".seRail.seHit").count() == 23
    se_arg("steps", 1).click()
    assert se_hit() == 3 and p.locator(".seNode.seHit").count() == 3
    se_arg("node", 13).press("Enter")
    assert (
        p.locator("#seSelect").input_value() == "13"
        and p.locator(".seRail.seHit").count() == 3
    )
    se_arg("move", 1).click()
    assert p.locator("#seSelect").input_value() == "14"
    se_arg("case", 3).click()
    assert se_hit() == 4
    s0 = p.locator("#seList").inner_text()
    se_arg("node", 1).click()
    assert p.locator("#seList").inner_text() == s0
    se_arg("node", 10).click()
    assert se_hit() == 4 and s0 != p.locator("#seList").inner_text()
    se_arg("case", 2).click()
    assert se_hit() == 0
    se_arg("case", 0).click()
    assert se_hit() == 3 and p.locator(".seTriangle").count() == 6
    se_arg("case", 1).click()
    assert se_hit() == 2
    se_arg("node", 2).click()
    assert se_hit() == 1


def check_atoms(p):
    visit(p, "problem-7.2.4")
    p.wait_for_selector("#atStep")

    def at_button(k, v):
        return p.locator(f'#atomPanel [data-at="{k}"][data-v="{v}"]')

    def at_read():
        return p.locator("#atVerdict b").all_text_contents()

    def at_set():
        return p.locator("#atSets b").all_text_contents()

    assert at_read() == ["是正分片", "是正分片"]
    assert at_set() == ["{0, 1}", "{2}", "{3, 4}"]
    assert p.locator(".atArc").count() == 11 and p.locator(".atUse").count() == 2
    at_button("pick", "0234").click()
    assert at_read() == ["是正分片", "不是正分片"]
    assert at_set() == ["{0, 2, 3, 4}", "{1}", "∅"]
    at_button("node", 1).press("Enter")
    assert at_set()[0] == "{0, 2, 3, 4}"
    at_button("node", 0).press("Enter")
    assert at_set()[0] == "{2, 3, 4}"
    at_button("dir", 1).click()
    at_button("pick", "02").click()
    assert at_read() == ["是负分片", "是负分片"]
    assert at_set() == ["{0, 2}", "{1}", "{3, 4}"]
    at_button("pick", "34").click()
    assert at_read() == ["是负分片", "是负分片"]
    at_button("move", 1).click()
    at_button("move", -1).click()
    assert at_set()[0] == "{3, 4}"
    visit(p, "thm-7.2.5")
    assert at_read() == ["是正分片", "不是正分片"]


def check_cuts(p):
    visit(p, "text-7.2-figure715")
    p.wait_for_selector("#pcGroups b")

    def pc_switch(k, i):
        p.locator(f'#pairCutPanel [data-pc="{k}"][data-n="{i}"]').click()

    assert p.locator("#pcGroups b").all_text_contents() == [
        "{0, 4}",
        "{1, 3, 5, 7}",
        "{2, 6}",
    ]
    assert p.locator(".pcEdge").count() == 20
    pc_switch("mode", 2)
    assert p.locator(".pcRemoved").count() == 4 and p.locator(".pcEdge").count() == 2
    pc_switch("node", 5)
    assert p.locator("#pcGroups b").all_text_contents() == [
        "{1, 5}",
        "{0, 2, 4, 6}",
        "{3, 7}",
    ]
    pc_switch("mode", 1)
    assert (
        p.locator(".pcArrow").count() == 8 and p.locator(".pcHot .pcArrow").count() == 2
    )
    pc_switch("end", 6)
    assert p.locator(".pcRing").evaluate("e=>getComputedStyle(e).fill") == "none"
    assert p.locator(".pcHot").count() == 2
    assert (
        "顶点 6" in p.locator("#pcInfo").inner_text()
        and "2 + 2 + 2 + 2 = 8" in p.locator("#pcInfo").inner_text()
    )
    visit(p, "eq-7.2.2")
    p.wait_for_selector(".pcRing")
    assert (
        p.get_by_role("button", name="按终点计数", exact=True).get_attribute(
            "aria-pressed"
        )
        == "true"
    )


def check_cayley(p):
    visit(p, "ex-7.3.3")
    p.wait_for_selector("#cyPair .cyTrace")
    cy = lambda key, n=None: p.locator(
        '[data-cy="'
        + key
        + '"]'
        + ('[data-n="' + str(n) + '"]' if n is not None else "")
    )
    traces = lambda: p.locator("#cyPair .cyTrace").all_text_contents()
    assert traces() == ["g₂ → g₃ → g₄", "g₄ → g₅ → g₂"], traces()
    assert p.locator(".cyArc").count() == 24
    cy("pop").click()
    cy("left", 2).click()
    assert traces() == ["g₂ → g₃", "g₃ → g₀"]
    cy("node", 1).press("Enter")
    cy("b").click()
    cy("a").click()
    assert traces() == ["g₁ → g₄ → g₃", "g₅ → g₁ → g₀"], traces()
    cy("mode", 1).click()
    assert traces() == ["g₁ → g₄", "g₄ → g₅"]
    assert p.locator(".cyArc").count() == 12
    cy("image", 1).click()
    assert traces() == ["g₅", "g₁"]
    cy("b").click()
    assert traces() == ["g₅ → g₁", "g₁ → g₄"]
    cy("left", 0).click()
    assert traces()[0] == traces()[1]
    p.locator("#cyGrid summary").click()
    assert p.locator("#cyGrid td").count() == 36
    assert p.locator("#cayPanel").evaluate("el=>el.scrollWidth<=el.clientWidth+1")
    visit(p, "problem-7.3.6")
    p.wait_for_selector("#cyInfo td")
    for i in range(8):
        cy("pair", i).nth(i % 2).click()
        assert sorted(
            p.locator("#cyInfo tr").last.locator("td").all_text_contents()
        ) == ["10", "11", "20", "30", "31"]
        assert p.locator(".cyVia").count() == 10


def check_frucht(p):
    visit(p, "text-7.3-figure717")
    p.wait_for_selector("#frRead")
    fr = lambda a, n=None: p.locator(
        '[data-fr="' + a + '"]' + ('[data-n="' + str(n) + '"]' if n is not None else "")
    )
    fr_count = lambda: (
        p.locator("#frPlot circle").count(),
        p.locator("#frPlot path").count(),
    )
    assert fr_count() == (66, 72), fr_count()
    fr("mode", 0).click()
    assert p.locator(".frLink").count() == 12
    fr("site", 0).press("Enter")
    fr("color", 0).click()
    assert p.locator(".frPrimary").get_attribute("data-end") == "1"
    fr("toggle").click()
    assert p.locator(".frLink").count() == 6
    fr("next").click()
    assert p.locator(".frPrimary").get_attribute("data-end") == "2"
    fr("group", 1).click()
    assert p.locator(".frLink").count() == 72
    fr("mode", 2).click()
    assert p.locator(".frPrimary").count() == 4
    assert "{2, 3}" in p.locator("#frRead").inner_text()
    fr("mode", 3).click()
    assert "{5, 8, 10, 14}" in p.locator("#frRead").inner_text()
    assert p.locator(".frImage").count() == 4
    fr("other").click()
    assert "{2, 4}" in p.locator("#frRead").inner_text()
    fr("mode", 1).click()
    fr("color", 2).click()
    assert fr_count() == (528, 576), fr_count()
    assert p.locator("#frFocus circle").count() == 13
    fr("zoom").click()
    assert p.locator("#frScroll").evaluate("n=>n.scrollWidth>n.clientWidth")
    fr("zoom").click()
    p.locator("#frTable summary").click()
    fr("cell", 71).click()
    assert p.locator(".frPrimary").get_attribute("data-end") == "18"
    assert p.locator("#frPanel").evaluate("e=>e.scrollWidth<=e.clientWidth+1")
    fr("group", 2).click()
    fr("mirror", 4).press("Enter")
    assert "4 ↦ 9" in p.locator("#frRead").inner_text()
    assert p.locator("#frPlot .frSite").count() == 12
    visit(p, "problem-7.3.7")
    assert p.locator(".frLink").count() == 72


def check_involutions(p):
    visit(p, "problem-7.3.8")

    def iv(k, v):
        return p.locator(f'#involPanel [data-iv="{k}"][data-v="{v}"]')

    assert p.locator("#ivPlots .ivFixed").count() == 8
    assert "25" in p.locator("#ivNav").inner_text()
    iv("kind", 2).click()
    assert "15" in p.locator("#ivNav").inner_text()
    assert p.locator("#ivPlots .ivFixed").count() == 4
    iv("move", -1).click()
    assert "第 15 个" in p.locator("#ivNav").inner_text()
    iv("node", 0).press("Enter")
    assert "{1, 3}" in p.locator("#ivRead").inner_text()
    iv("mode", 1).click()
    assert p.locator("#ivPlots .ivLink").count() == 12
    assert p.locator("#ivPlots .ivNext").count() == 4
    iv("link", 10).press("Enter")
    assert "(1, 4)" in p.locator("#ivRead").inner_text()
    assert iv("edge", 10).get_attribute("aria-pressed") == "true"
    iv("edge", 2).click()
    assert "(0, 5)" in p.locator("#ivRead").inner_text()
    visit(p, "text-7.3-watkins")
    assert p.locator("#ivPlots .ivLink").count() == 12
    assert p.locator("#involPanel").evaluate("e=>e.scrollWidth<=e.clientWidth+1")


def check_transitive(p):
    visit(p, "text-7.3-minimum")

    def vt(k, v):
        return p.locator(f'#vt6Panel [data-vt="{k}"][data-v="{v}"]')

    assert "S₃" in p.locator("#v6Laws").inner_text()
    assert p.locator("#v6Table [aria-pressed=true]").count() == 12
    assert p.locator("#v6Graph .v6Active").count() == 2
    assert "1024" in p.locator("#v6Nav").inner_text()
    vt("law", 5).click()
    assert "(1,0) ↦ B₂" in p.locator("#v6Label").inner_text()
    p.locator('#v6Graph [data-v="4"]').press("Enter")
    assert p.locator("#v6Graph .v6Pick").get_attribute("data-v") == "4"
    vt("sample", 581).click()
    assert p.locator("#v6Stats .v6Diff").count() == 2
    assert not p.locator("#v6Laws").inner_text()
    vt("filter", 3).click()
    assert "24 张" in p.locator("#v6Nav").inner_text()
    vt("move", 1).click()
    assert p.locator("#v6Number").input_value() != "581"
    vt("filter", 1).click()
    assert "96 张" in p.locator("#v6Nav").inner_text()
    vt("sample", 0).click()
    assert "S = ∅" in p.locator("#v6Label").inner_text()
    vt("cell", 1).click()
    assert p.locator("#v6Table [aria-pressed=true]").count() == 3
    assert p.locator("#v6Number").input_value() == "1"
    vt("cell", 22).click()
    assert "ℤ₂" in p.locator("#v6Laws").inner_text()
    p.locator("#v6Number").fill("1023")
    p.locator("#v6Number").press("Enter")
    assert p.locator("#v6Table [aria-pressed=true]").count() == 30
    vt("move", 1).click()
    assert p.locator("#v6Number").input_value() == "0"
    visit(p, "text-7.3-sixboard")
    assert "549" == p.locator("#v6Number").input_value()


def check_cartesian(p):
    visit(p, "text-7.4-figure718")

    def bd(key, num):
        return p.locator(f'#boxDemoPanel [data-bd="{key}"][data-v="{num}"]')

    assert "15" in p.locator("#bdResult").inner_text()
    assert p.locator("#bdGraph .bdJoin").count() == 2
    bd("phase", 1).click()
    assert "10 和 5" in p.locator("#bdResult").inner_text()
    assert p.locator("#bdGraph .bdCut").count() == 2
    bd("layer", -1).click()
    assert p.locator("#bdGraph circle").count() == 10
    p.locator("#bdM").select_option("1")
    assert bd("phase", 1).is_disabled()
    p.locator("#bdM").select_option("6")
    p.locator("#bdN").select_option("8")
    assert p.locator("#bdGraph circle").count() == 48
    assert p.locator("#bdGraph .bdGhost").count() == 2
    bd("mode", 1).click()
    assert p.locator("#bdGraph .bdCollision").count() >= 1
    bd("mask", 63).click()
    assert "三个有向 2 圈" in p.locator("#bdResult").inner_text()
    bd("move", 1).click()
    assert "两个有向三角形" in p.locator("#bdResult").inner_text()
    bd("pick", 1).press("Enter")
    assert p.locator("#bdGraph .bdCollision").count() == 1
    visit(p, "problem-7.4.2")
    assert "0000 — 1000" in p.locator("#bdResult").inner_text()
    p.locator("#bdD").select_option("5")
    p.locator("#bdI").select_option("4")
    p.locator("#bdL").select_option("32")
    bd("digit", 0).click()
    assert "10000 — 10010" in p.locator("#bdResult").inner_text()
    bd("swap", 0).click()
    assert "10010 — 10000" in p.locator("#bdResult").inner_text()
    assert p.locator("#bdGraph rect").count() == 32
    p.locator("#bdD").select_option("2")
    assert p.locator("#bdGraph rect").count() == 4
    assert p.locator("#bdL").input_value() == "4"


def check_layers(p):
    visit(p, "eq-7.4.6")

    def bc(key, num):
        return p.locator(f'#boxCutPanel [data-bc="{key}"][data-v="{num}"]')

    assert p.locator("#bcIndex option").count() == 16
    assert p.locator("#bcIndex").input_value() == "228"
    assert p.locator("#bcGraph .bcS").count() == 3
    assert p.locator("#bcGraph .bcT").count() == 1
    assert "1 < κ₁ = 2" in p.locator("#bcMath").inner_text()
    assert p.locator("#bcLayers .bcSmall").count() == 1
    bc("move", 1).click()
    assert p.locator("#bcIndex").input_value() == "1"
    assert bc("node", 0).is_disabled()
    assert p.locator("#bcIndex").input_value() == "1"
    bc("node", 4).press("Enter")
    assert p.locator("#bcIndex option").count() == 254
    assert p.locator("#bcIndex").input_value() == "17"
    bc("rev", 0).click()
    assert p.locator("#bcIndex").input_value() == "238"
    bc("mode", 2).click()
    assert p.locator("#bcGraph .bcCross").count() == 3
    bc("rev", 0).click()
    assert p.locator("#bcIndex").input_value() == "254"
    bc("scope", 0).click()
    p.locator("#bcIndex").select_option("228")
    assert p.locator("#bcGraph .bcCross").count() == 6
    visit(p, "text-7.4-figure719")
    assert "δ₂⁺ + 1 = 2" in p.locator("#bcMath").inner_text()
    assert p.locator("#bcGraph .bcActive").count() == 1
    bc("node", 4).click()
    assert p.locator("#bcGraph .bcActive").count() == 2


def check_prism(p):
    visit(p, "text-7.4-figure720")

    def br(key, num=0):
        return p.locator(f'#boxRingPanel [data-br="{key}"][data-i="{num}"]')

    assert p.locator("#brGraph .brNode").count() == 10
    assert p.locator("#brGraph line").count() == 15
    assert "04" in p.locator("#brMath").inner_text()
    br("pick", 9).press("Enter")
    br("add", 2).click()
    assert "14 + 01 = 10" in p.locator("#brResult").inner_text()
    br("add", 3).click()
    assert "10 + 04 = 14" in p.locator("#brResult").inner_text()
    br("back").click()
    br("add", 1).click()
    assert "10 + 10 = 00" in p.locator("#brResult").inner_text()
    br("direct", 1).click()
    assert br("add", 3).count() == 0
    assert p.locator("#brGraph path").count() == 20
    br("auto", 1).click()
    assert "长度互素" in p.locator("#brCaption").inner_text()
    assert "10 步" in p.locator("#brResult").inner_text()
    assert p.locator("#brRoute").inner_text().endswith("10")
    br("reset").click()
    assert p.locator("#brRoute").inner_text() == "00"
    br("advance").click()
    assert p.locator("#brRoute").inner_text() == "00 → 10"
    br("finish").click()
    p.locator("#brSize").select_option("6")
    assert "回到起点" in p.locator("#brCaption").inner_text()
    assert p.locator("#brRoute").inner_text().endswith("00")
    p.locator("#brSize").select_option("10")
    assert p.locator("#brGraph .brNode").count() == 20
    assert p.locator("#brGraph .brUsed").count() == 19
    p.locator("#brSize").select_option("3")
    br("direct", 0).click()
    assert p.locator("#brGraph .brUsed").count() == 5


def check_transpositions(p):
    visit(p, "text-7.4-swapiso")

    def sw(key, num):
        return p.locator(f'#swapShowPanel [data-sw="{key}"][data-i="{num}"]')

    def swcount():
        return p.locator("#swCounts").inner_text()

    assert "公共邻点数 2" in swcount()
    assert p.locator("#swTable td").count() == 9
    assert p.locator("#swBoards svg").last.locator("line").count() == 9
    assert "三条边两两相邻" in p.locator("#swExplain").inner_text()
    sw("take", 3).click()
    assert p.locator("#swTable td").count() == 6
    sw("edge", 3).click()
    assert "公共邻点数 0" in swcount()
    sw("preset", 33).click()
    assert "公共邻点数 1" in swcount()
    assert p.locator("#swTable td").count() == 4
    sw("preset", 7).click()
    assert "公共端点 1" in swcount()
    assert "公共邻点数 0" in swcount()
    sw("preset", 63).click()
    sw("take", 4).press("Enter")
    assert "其中有两条边不相邻" in p.locator("#swExplain").inner_text()
    sw("next", 0).click()
    assert p.locator("#swMask").input_value() == "0"
    assert p.locator("#swTable td").count() == 0
    sw("prev", 0).click()
    assert p.locator("#swMask").input_value() == "63"
    p.locator("#swMask").select_option("11")
    assert "公共邻点数 2" in swcount()


def check_alternating_group(p):
    visit(p, "text-7.4-figure721")

    def an(key, i=0):
        return p.locator(f'#altNetPanel [data-an="{key}"][data-i="{i}"]')

    def anLabel():
        return p.locator("#anRead").inner_text()

    assert p.locator("#anPlot rect").count() == 12
    assert p.locator("#anPlot line").count() == 18
    assert p.locator("#anPlot .anActive line").count() == 3
    an("move", 2).click()
    assert "1234 · (1 2)(3 4) = 2143" in anLabel()
    an("move", 2).click()
    assert "2143 · (1 2)(3 4) = 1234" in anLabel()
    an("back").click()
    assert "2143" in anLabel()
    an("mode", 2).click()
    assert "2143" in anLabel()
    assert p.locator("#anPlot line").count() == 24
    assert p.locator("#anPlot .anActive line").count() == 4
    assert an("move", 2).count() == 0
    an("one").click()
    an("move", 3).click()
    assert "2431" in anLabel()
    an("move", 4).click()
    assert "= 1234" in anLabel()
    an("start", 4).press("Enter")
    assert "4213" in anLabel()
    an("mode", 0).click()
    assert p.locator("#anPlot line").count() == 3
    an("move", 0).click()
    assert "= 231" in anLabel()
    an("move", 1).click()
    assert "= 123" in anLabel()


def check_transposition_graphs(p):
    visit(p, "text-7.4-figure722")

    def sf(a, i=0):
        return p.locator(f'#swapFamilyPanel [data-sf="{a}"][data-i="{i}"]')

    def sfSpec(v, e, d):
        assert p.locator("#sfPlot rect").count() == v
        assert p.locator("#sfPlot path").count() == e
        assert p.locator("#sfPlot .sfHot path").count() == d
        assert p.locator("#sfMoves button").count() == d

    def sfLabel():
        return p.locator("#sfPlot .sfHere text").text_content()

    sfSpec(24, 36, 3)
    sf("move", 2).click()
    assert sfLabel() == "4231"
    sf("back").click()
    sf("n", 2).click()
    sfSpec(2, 1, 1)
    sf("move").click()
    assert sfLabel() == "21"
    sf("n", 3).click()
    sfSpec(6, 6, 2)
    for j in (0, 1, 0, 1, 0, 1):
        sf("move", j).click()
    assert sfLabel() == "123"
    sf("start", 312).press("Enter")
    sf("match").click()
    assert sfLabel() == "231"
    sf("move", 2).click()
    assert sfLabel() == "213"
    sf("n", 4).click()
    sfSpec(24, 36, 3)
    sf("mode", 2).click()
    sfSpec(24, 48, 4)
    sf("start", 3412).press("Enter")
    sf("match").click()
    sfSpec(24, 48, 4)
    assert sfLabel() == "2143"
    sf("match").click()
    assert sfLabel() == "3412"
    for k in (1, 3):
        sf("k", k).click()
        sfSpec(24, 36, 3)
    sf("mode", 4).click()
    sfSpec(24, 72, 6)
    sf("size").click()
    sf("hide").click()
    sfSpec(24, 6, 6)
    sf("one").click()
    sf("move", 5).click()
    assert sfLabel() == "1243"


def check_replacement(p):
    visit(p, "text-7.4-figure725")

    def pn(a, i=0):
        return p.locator(f'#portNetPanel [data-pn="{a}"][data-i="{i}"]')

    def pnInfo():
        return p.locator("#pnInfo").inner_text()

    assert p.locator("#pnPlot line").count() == 18
    assert p.locator("#pnPlot .pnStrong line").count() == 5
    pn("point", 3).press("Enter")
    assert "(x,3)" in pnInfo()
    pn("mode").click()
    assert p.locator("#pnPlot line").count() == 6
    assert "编号 3" in pnInfo()
    pn("mode", 1).click()
    pn("tab", 1).click()
    pn("mode").click()
    assert p.locator("#pnPlot line").count() == 6
    pn("point", 1).click()
    assert "边 xu" in pnInfo() and "编号为 2" in pnInfo()
    pn("mode", 1).click()
    assert "(x,1)" in pnInfo() and "(u,2)" in pnInfo()
    assert p.locator("#pnPlot .pnStrong line").count() == 3
    assert p.locator("#pnPlot line").count() == 18
    assert p.locator("#pnPlot rect").count() == 12
    pn("mode", 2).click()
    pn("point", 6).click()
    assert "(z,0) ↔ 1234" in pnInfo()
    pn("step", 2).click()
    assert "(x,2) ↔ 2143" in pnInfo()
    pn("step", 2).click()
    pn("step").click()
    assert "(z,1) ↔ 2314" in pnInfo()
    pn("step", 1).click()
    assert "(z,0) ↔ 1234" in pnInfo()


def check_ports(p):
    visit(p, "text-7.4-portmin")

    def pc(k, i):
        return p.locator(f'#portCutPanel [data-pcut="{k}"][data-i="{i}"]')

    assert "共 16 个" in p.locator("#pcutStep").inner_text()
    assert p.locator("#pcutPlot line").count() == 18
    assert p.locator("#pcutPlot .pcutAcross line").count() == 3
    assert pc("move", 0).get_attribute("aria-disabled") == "true"
    pc("move", 0).press("Enter")
    pc("move", 11).press("Enter")
    assert "第 1 个，共 16 个" in p.locator("#pcutStep").inner_text()
    pc("mode", 3).click()
    assert "共 4 个" in p.locator("#pcutStep").inner_text()
    assert "三角形内的边 0" in p.locator("#pcutNumbers").inner_text()
    assert "连接不同三角形的边 3" in p.locator("#pcutNumbers").inner_text()
    assert "(x,0)" in p.locator("#pcutPart").inner_text()
    pc("move", 0).press("Enter")
    assert "第 6 个，共 2047 个" in p.locator("#pcutStep").inner_text()
    assert p.locator("#pcutPlot .pcutAcross line").count() == 4
    assert p.locator("#pcutLinks span").count() == 4
    pc("mode", 2).click()
    pc("nav", -1).click()
    assert "第 12 个，共 12 个" in p.locator("#pcutStep").inner_text()
    assert "三角形内的边 2" in p.locator("#pcutNumbers").inner_text()
    assert p.locator("#pcutPlot [aria-pressed=true]").count() == 11


def check_semidirect(p):
    visit(p, "ex-7.4.6")

    def rb(k):
        return p.locator(f'#rotateBitsPanel [data-rb="{k}"]')

    def rbv():
        return p.locator("#rbResults [data-bits]").evaluate_all(
            "els=>els.map(e=>e.dataset.bits)"
        )

    assert rbv() == ["0100", "0001", "1000", "0010", "0001", "0001"], rbv()
    rb("a2").click()
    assert rbv()[-1] == rbv()[-2]
    rb("unit").click()
    p.locator("#rbN").select_option("1")
    assert rbv() == ["1"] * 6
    p.locator("#rbN").select_option("8")
    p.locator("#rbJ").select_option("7")
    p.locator("#rbI").select_option("3")
    assert rbv()[1] != rbv()[2] and rbv()[4] == rbv()[5]
    rb("1").click()
    rb("a2").press("Space")
    rb("b7").click()
    rb("inverse").click()
    assert "得到单位元" in p.locator("#rbResults").inner_text()
    assert rbv()[-1] == "00000000" and p.locator("#rbPair").inner_text().endswith(
        ", 0)"
    )
    assert p.locator("#rbJ").input_value() == "5"
    rb("reset").click()
    assert rbv() == ["0110", "1110"], rbv()
    assert p.locator("#rbPair").inner_text().endswith(", 3)")


def check_labels(p):
    visit(p, "text-7.4-twistchange")

    def psw(k, i, scope="portSwapPanel"):
        return p.locator(f'#{scope} [data-psw="{k}"][data-i="{i}"]').first

    def pswCounts():
        return [
            int(t.split()[-1]) for t in p.locator("#pswCount button").all_inner_texts()
        ]

    assert pswCounts() == [29, 28], pswCounts()
    assert p.locator("#pswPlot path").count() == 96
    assert p.locator("#pswPlot g").count() == 64
    assert p.locator("#pswPlot .pswIn").count() == 29
    assert p.locator("#pswPlot .pswOut").count() == 3
    psw("sel", 5, "pswCount").click()
    assert p.locator("#pswPlot .pswIn").count() == 28
    psw("sel", 0, "pswPlot").press("Enter")
    assert "(0100,1)" in p.locator("#pswMoves").inner_text()
    psw("mode", 0).click()
    assert pswCounts() == [28, 28]
    assert "(1000,0)" in p.locator("#pswMoves").inner_text()
    psw("sel", 4, "pswMoves").click()
    assert "(1000,0)" in p.locator("#pswInfo").inner_text()
    p.locator("#pswLimit").select_option("0")
    assert pswCounts() == [1, 1]
    p.locator("#pswLimit").select_option("8")
    assert pswCounts() == [64, 64]
    psw("zoom", 0).click()
    assert p.locator("#pswScroll.zoom").count() == 1
    psw("zoom", 0).click()


def check_hypercubes(p):
    visit(p, "text-7.4-figure727")

    def cnn(k, i=0):
        return p.locator(f'#cubeNetPanel [data-cnn="{k}"][data-v="{i}"]').first

    def cnnGraph(n, e, d):
        assert p.locator("#cnnPlot g").count() == n
        assert p.locator("#cnnPlot path").count() == e
        assert p.locator("#cnnPlot path.cnnHot").count() == d
        assert p.locator("#cnnPlot .cnnOut").count() == 1
        assert p.locator("#cnnLocal button").count() == d - 1
        assert p.locator("#cnnCross button").count() == 1

    def cnnAt(t, s):
        assert t in p.locator("#cnnWhere").inner_text()
        assert str(s) in p.locator("#cnnBar span").inner_text()

    cnnGraph(24, 36, 3)
    cnnAt("(000,0)", 0)
    cnn("go", 12).click()
    cnnAt("(100,0)", 1)
    cnn("vertex", 14).press("Enter")
    cnnAt("(100,2)", 2)
    cnn("go", 17).click()
    cnnAt("(101,2)", 3)
    cnn("undo").click()
    cnnAt("(100,2)", 2)
    cnn("home").click()
    cnnAt("(000,0)", 0)
    cnn("mode", 1).click()
    cnnGraph(64, 96, 3)
    cnnAt("(0000,00)", 0)
    cnn("vertex", 3).click()
    cnnAt("(0000,11)", 0)
    cnn("go", 35).click()
    cnnAt("(1000,11)", 1)
    cnn("mode", 2).click()
    cnnGraph(64, 128, 4)
    cnnAt("(1000,11)", 0)
    cnn("go", 32).click()
    cnnAt("(1000,00)", 1)
    cnn("go", 36).click()
    cnnAt("(1001,00)", 2)
    cnn("zoom").click()
    assert p.locator("#cnnScroll.zoom").count() == 1
    cnn("zoom").click()
    for _ in range(6):
        p.locator("#cnnCross button").click()
    assert "6" in p.locator("#cnnPath").inner_text()


def check_fields(p):
    visit(p, "text-7.4-cliquesix")

    def cqverify(q, x, y, u, v):
        assert p.locator("#cqOrder").input_value() == str(q)
        assert p.locator("#cqBoards button").count() == 2 * q * (q - 1)
        assert p.locator("#cqBoards .cqRow").count() == 2 * (q - 2)
        assert p.locator("#cqBoards .cqOther").count() == 2
        assert ("不是" in p.locator("#cqFacts").inner_text()) == (q in (6, 10, 12))
        r = list(
            map(int, p.locator("#cqMap tr").last.locator("td").all_text_contents())
        )
        assert sorted(r) == list(range(q)) and r[x] == u and r[y] == v
        pairs = [(x, y)] + [(x, i) for i in range(q) if i != x and i != y] + [(y, x)]
        assert p.locator("#cqImages tr").last.locator("td").all_text_contents() == [
            f"({r[i]},{r[j]})" for i, j in pairs
        ]
        assert p.locator("#cliqueNetPanel").evaluate(
            "e=>e.scrollWidth<=e.clientWidth+1"
        )

    cqverify(6, 0, 1, 2, 3)
    p.locator('[data-cq="0-4-1"]').press("Enter")
    p.locator('[data-cq="1-1-2"]').click()
    cqverify(6, 4, 1, 1, 2)
    p.locator("#cqSwap").click()
    cqverify(6, 1, 2, 4, 1)
    for q in range(2, 13):
        p.locator("#cqOrder").select_option(str(q))
        p.locator(f'[data-cq="0-{q - 1}-{q - 2}"]').click()
        p.locator(f'[data-cq="1-0-{q - 1}"]').click()
        cqverify(q, q - 1, q - 2, 0, q - 1)
    p.locator("#cqHome").click()
    cqverify(6, 0, 1, 2, 3)
    visit(p, "problem-7.4.7")
    p.locator("#cubeNetPanel").wait_for()
    cqverify(6, 0, 1, 2, 3)


def check_lexicographic(p):
    visit(p, "problem-7.4.8")

    def lxItem(u, v):
        return p.locator(f'[data-lxt="{u}-{v}"]')

    def lxKind(u, v, msg):
        lxItem(u, v).click()
        assert msg in p.locator("#lxResult").inner_text()
        assert lxItem(u, v).get_attribute("aria-pressed") == "true"

    assert p.locator("#lxPlot line").count() == 3
    assert p.locator("#lxTable button").count() == 144
    assert p.locator("#lxTable .lx2").count() == 12
    assert p.locator("#lxTable .lxGone").count() == 96
    lxKind(0, 0, "相同")
    lxKind(0, 1, "都相邻")
    lxKind(0, 3, "都相邻")
    lxKind(0, 4, "仅在字典")
    p.locator("#lxTurn").click()
    assert lxItem(4, 0).get_attribute("aria-pressed") == "true"
    p.locator("#lxModes button").nth(0).click()
    assert p.locator("#lxPlot line").count() == 11
    assert p.locator("#lxTable .lxGone").count() == 0
    assert "66" in p.locator("#lxStats").inner_text()
    p.locator('[data-lx="8"]').press("Enter")
    assert "(z,2)" in p.locator("#lxStats").inner_text()
    p.locator("#lxReset").click()
    for i in range(12):
        p.locator(f'[data-lx="{i}"]').click()
        assert p.locator("#lxPlot .lxThick").count() == 1
        assert p.locator("#lxPlot line.lx1").count() == 2
        assert p.locator("#lxTable .lx2[aria-pressed=true]").count() == 1


def check_distance_regular(p):
    visit(p, "text-7.4-distfailure")

    def dncheck(a, b, s1, s2):
        assert p.locator("#dnWhere").inner_text().replace(" ", "").split() == [
            "x=" + a,
            "y=" + b,
        ]
        for k, ms in enumerate((s1, s2)):
            board = p.locator(f'[data-dng="{k}"]')
            assert board.locator("button").count() == 16
            assert board.locator(".dnNear").count() == 6
            assert ms in board.locator(".dnMeet").inner_text()
            assert board.locator(".dnChosen").count() == (1 if a == b else 2)

    def dnop(i):
        p.locator("#dnBar button").nth(i).click()

    dncheck("00", "22", "没有边", "没有边")
    dnop(4)
    dncheck("00", "12", "之间有边", "没有边")
    dnop(2)
    dncheck("12", "00", "之间有边", "没有边")
    p.locator('[data-dng="1"] [data-dn="6"]').press("Enter")
    dncheck("12", "12", "相同", "相同")
    dnop(0)
    p.locator('[data-dng="0"] [data-dn="0"]').click()
    dncheck("00", "12", "之间有边", "没有边")
    dnop(3)
    dncheck("00", "22", "没有边", "没有边")
    visit(p, "text-7.4-distrook")
    assert p.locator("#dnGrids section").first.get_attribute("data-dng") == "1"


def check_polya(p):
    visit(p, "text-7.4-fourclasses")

    def py_counts():
        q = p.locator("#pyGraphs section")
        return [g.locator("path").count() for g in q.all()]

    def py_verify():
        n = p.locator("#pyCycles button").count()
        assert "共 " + str(2**n) + " 张" in p.locator("#pyPos").inner_text()
        assert len(py_counts()) == 2 and py_counts()[0] == py_counts()[1]
        return n

    assert p.locator("#pyPick option").count() == 24
    assert py_verify() == 4
    p.locator("#pyBottom button").last.click()
    p.locator("#pyCycles button").last.press("Enter")
    assert py_verify() == 4
    p.locator("#pyTop button").first.click()
    assert py_verify() == 6
    p.select_option("#pyPick", value="2")
    assert py_verify() == 2
    for _ in range(4):
        p.locator("#pyBottom button").last.click()
        assert py_verify() == 2
    visit(p, "text-7.4-polya")
    assert py_verify() == 4


def check_higman_sims(p):
    visit(p, "text-7.4-hsgraph")

    def hc(x, y, n):
        assert ("x = " + str(x) + "　y = " + str(y)) in p.locator(
            "#hsXY"
        ).text_content()
        assert p.locator("#hs100 button").count() == 100
        assert p.locator("#hs100 .hsBoth").count() == n
        assert p.locator("#hs100 .hsActive").count() == (1 if x == y else 2)
        assert p.locator("#hs100 .hsX").count() == 22 - n
        assert p.locator("#hs100 .hsY").count() == 22 - n

    hc(0, 23, 6)
    p.locator("#hsPick button").nth(3).click()
    hc(0, 1, 0)
    p.locator("#hs100 button").first.press("Enter")
    hc(0, 0, 22)
    p.locator("#hsModes button").nth(1).click()
    assert p.locator("#hs22 button").count() == 22
    assert p.locator("#hsBlocks [data-hsb='23']").count() == 1
    p.locator("#hsDesign .vizBar button").first.click()
    assert p.locator("#hsBlocks button").count() == 77
    for x, n in [(1, 21), (2, 5), (4, 1)]:
        p.locator('#hs22 [data-hsv="' + str(x) + '"]').click()
        assert p.locator("#hsBlocks button").count() == n
    p.locator("#hsBlocks button").first.click()
    hc(0, 24, 6)
    visit(p, "text-7.4-hsgroup")
    sel = p.locator("#hsIndex")
    p.select_option("#hsIndex", value="9")
    assert "奇置换" in p.locator("#hsParity").inner_text()
    assert "30" in p.locator("#hsParity").inner_text()
    sel.select_option(value="0")
    assert "偶置换" in p.locator("#hsParity").inner_text()
    p.locator("#hsGen button").nth(1).click()
    hc(54, 92, 6)
    p.locator("#hsGen button").first.click()
    hc(0, 23, 6)
    p.locator("#hsGen button").nth(1).click()
    p.locator("#hsGen button").last.click()
    hc(0, 23, 6)


def check_cubic_orbits(p):
    visit(p, "text-7.2-leastmatrix")
    p.locator("#nineGridPanel").wait_for()
    buttons = p.locator("#ngTable button")
    assert buttons.count() == 81
    assert p.locator("#ngTable .ngZero").count() == 27
    assert "(1,1)" in p.locator("#ngValue").inner_text()
    buttons.nth(7).click()
    p.locator("#ngSwap").click()
    assert buttons.nth(63).get_attribute("aria-pressed") == "true"
    p.locator("#ngPrev").click()
    assert buttons.nth(62).get_attribute("aria-pressed") == "true"
    buttons.nth(80).click()
    p.locator("#ngNext").click()
    assert buttons.nth(0).get_attribute("aria-pressed") == "true"
    buttons.nth(0).press("ArrowUp")
    assert buttons.nth(72).get_attribute("aria-pressed") == "true"
    p.locator("#ngReset").click()
    assert buttons.nth(42).get_attribute("aria-pressed") == "true"


def check_quaternion(p):
    visit(p, "text-7.2-leastquaternion")
    p.locator("#quatNetPanel").wait_for()
    assert (
        p.locator("#qnPair path").count() == 48
        and p.locator("#qnPair circle").count() == 32
    )
    assert p.locator("#qnPair .qnEdge").all_inner_texts() == ["i — k", "k — −i"]
    p.locator("#qnLeft button").nth(7).click()
    assert p.locator("#qnPos").inner_text() == "24 / 24"
    p.locator("#qnNext").click()
    assert p.locator("#qnPos").inner_text() == "1 / 24"
    p.locator("#qnPrev").click()
    assert p.locator("#qnPair .qnEdge").all_inner_texts() == ["−k — i", "−i — −k"]
    p.locator("#qnRight button").nth(0).click()
    assert p.locator("#qnPair .qnEdge").all_inner_texts() == ["−k — −k", "−k — −k"]
    p.locator("#qnReset").click()
    assert p.locator("#qnPos").inner_text() == "6 / 24"


def check_orbit_matrices(p):
    visit(p, "text-7.2-leastframes")
    p.locator("#orbitBoxPanel").wait_for()
    assert p.locator("#obGraph circle").count() == 4
    assert p.locator("#obGraph path").count() == 4
    assert "2 × 9 = 18" in p.locator("#obCell").inner_text()
    p.locator("#obToggle").click()
    assert p.locator("#obGraph path").count() == 2
    assert p.locator("#obGraph circle").count() == 2
    p.locator("#obPrev").click()
    assert "14" in p.locator("#obPos").inner_text()
    assert p.locator("#obGraph path").count() == 8
    p.locator("#obFilter").select_option("40")
    assert p.locator("#obToggle").is_hidden()
    assert p.locator("#obGraph path").count() == 12
    assert p.locator("#obGraph circle").count() == 8
    p.locator("#obNext").click()
    p.locator("#obTable button").nth(15).click()
    assert "1 × 5 = 5" in p.locator("#obCell").inner_text()
    p.locator("#obTable button").nth(3).click()
    assert "没有边" in p.locator("#obCell").inner_text()
    p.locator("#obFilter").select_option("42")
    assert p.locator("#obGraph path").count() == 7
    assert p.locator("#obGraph circle").count() == 8


def check_edge_walks(p):
    visit(p, "text-7.2-leastwalk")
    p.locator("#edgeWalkPanel").wait_for()
    assert p.locator("#ewGraph circle").count() == 24
    assert p.locator("#ewGraph path").count() == 36
    assert p.locator("#ewGraph path[stroke-dasharray]").count() == 2
    assert "共 2 种" in p.locator("#ewPos").inner_text()
    p.locator("#ewStep").click()
    assert "右端点" in p.locator("#ewNow").inner_text()
    p.locator("#ewFinish").click()
    assert "回到起始边。" in p.locator("#ewNow").inner_text()
    assert p.locator("#ewStep").is_disabled()
    p.locator("#ewCounts button").nth(1).click()
    p.locator("#ewG").select_option("8")
    assert "共 4 种" in p.locator("#ewPos").inner_text()
    p.locator("#ewPrev").click()
    assert "第 4 种" in p.locator("#ewPos").inner_text()
    p.locator("#ewFinish").click()
    assert "当前边 (1,8)" in p.locator("#ewNow").inner_text()
    p.locator("#ewBits button").nth(3).click()
    assert "共 64 种" in p.locator("#ewPos").inner_text()
    assert "换边次数 4" in p.locator("#ewNow").inner_text()
    p.locator("#ewReset").click()
    assert p.locator("#ewBack").is_disabled()
    p.locator("#ewMode").select_option("back")
    p.locator("#ewNext").click()
    assert "第 2 种" in p.locator("#ewPos").inner_text()


def check_gray_minimum(p):
    visit(p, "text-7.2-leastcensus")
    p.locator("#orbitAuditPanel").wait_for()
    assert p.locator("#oaLength").inner_text() == "5298"
    assert p.locator("#oaBlock option").count() == 22
    assert p.locator("#oaGrid button").count() == 36
    assert p.locator("#oaGrid td:last-child").all_text_contents() == [
        "2",
        "4",
        "4",
        "2",
    ]
    assert p.locator("#oaGrid .oaBad").count() == 2
    p.locator("#oaPrev").click()
    assert p.locator("#oaPos").input_value() == "5298"
    p.locator("#oaNext").click()
    assert p.locator("#oaPos").input_value() == "1"
    p.locator("#oaKind").select_option("1")
    assert p.locator("#oaLength").inner_text() == "5250"
    p.locator("#oaPos").fill("2019")
    p.locator("#oaPos").press("Tab")
    assert p.locator("#oaPos").input_value() == "2019"
    p.locator("#oaKind").select_option("2")
    assert p.locator("#oaLength").inner_text() == "10"
    p.locator("#oaBlock").select_option("0")
    assert p.locator("#oaGrid .oaShade").count() == 12
    p.locator("#oaGrid button").nth(8).click()
    assert "(0,8)" in p.locator("#oaEdge").inner_text()
    assert "底色相同" in p.locator("#oaRule").inner_text()
    p.locator("#oaKind").select_option("3")
    assert p.locator("#oaLength").inner_text() == "38"
    p.locator("#oaBlock").select_option("3")
    p.locator("#oaGrid button").nth(1).click()
    assert "(2,11)" in p.locator("#oaEdge").inner_text()
    assert "像的右端点" in p.locator("#oaAction").inner_text()
    assert p.locator("#oaGrid .oaImage").count() == 1
    p.locator("#oaPrev").click()
    p.locator("#oaBlock").select_option("19")
    assert p.locator("#oaGrid button").count() == 60
    assert "ℤ₅" in p.locator("#oaReport").inner_text()


def check_gray_lift(p):
    visit(p, "text-7.2-manylaps")
    p.locator("#grayLiftPanel").wait_for()
    assert p.locator("#glRing g").count() == 8
    assert p.locator("#glRing circle").count() == 4
    assert p.locator("#glRing rect").count() == 4
    assert p.locator("#glOrder strong").inner_text() == str(54 * 5**28)
    assert p.locator("#glBack").is_disabled()
    p.locator("#glGo").click()
    assert "∗00" in p.locator("#glCount").inner_text()
    assert "1 − 0 ≡ 1" in p.locator("#glDetails").inner_text()
    p.locator("#glGo").click()
    p.locator("#glNumbers button").nth(1).click()
    assert "0 − 1 ≡ 4" in p.locator("#glDetails").inner_text()
    p.locator("#glBack").click()
    assert "0 − 0 ≡ 0" in p.locator("#glDetails").inner_text()
    p.locator("#glReset").click()
    p.locator("#glLap").click()
    assert "还有非零分量" in p.locator("#glStatus").inner_text()
    assert p.locator("#glNumbers button").all_text_contents() == ["1", "4"] * 4
    p.locator("#glRing g").nth(3).focus()
    p.keyboard.press("Enter")
    assert p.locator("#glNumbers button").nth(3).get_attribute("aria-pressed") == "true"
    p.locator("#glPrime").select_option("13")
    assert p.locator("#glOrder strong").inner_text() == str(54 * 13**28)
    assert p.locator("#glBack").is_disabled()
    p.locator("#glFinish").click()
    assert "已回到新图的起点" in p.locator("#glStatus").inner_text()
    assert p.locator("#glNumbers button").all_text_contents() == ["0"] * 8
    assert p.locator("#glLap").is_disabled()
    p.locator("#glRange").press("ArrowLeft")
    assert p.locator("#glRange").input_value() == "103"
    assert p.locator("#glNumbers button").all_text_contents() == ["0"] * 7 + ["1"]
    p.locator("#glLap").click()
    assert p.locator("#glGo").is_disabled()
