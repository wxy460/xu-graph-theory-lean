from .common import visit


def check_trees(p):
    for anchor, decl in [
        ("thm-2.1.1", "tree_unique_path"),
        ("thm-2.1.5", "spanning_in_cut"),
        ("problem-2.1.17", "packing_bound"),
        ("thm-2.1.7", "fundamental_bond"),
        ("text-2.1-figure25", "Figure25.cycles"),
    ]:
        visit(p, anchor)
        p.wait_for_function(
            "(s)=>document.querySelector('main').textContent.includes(s)", arg=decl
        )

    p.locator("#treePanel").wait_for()
    for i, marked in enumerate(
        [
            [0, 1],
            [0, 1, 2, 8],
            [1, 2, 5, 6],
            [3, 5, 6],
            [4, 6, 7],
            [2, 3, 5],
            [2, 3, 4, 6],
            [4, 7, 8],
            [1, 7, 8],
        ]
    ):
        p.click(f'[data-tree-edge="{i}"]')
        assert (
            p.locator("#treePlot .marked").evaluate_all(
                "gs=>gs.map(g=>Number(g.dataset.line))"
            )
            == marked
        )
    for anchor, decl in [
        ("problem-2.1.1", "long_paths_count"),
        ("problem-2.1.4", "marked_diameter"),
        ("problem-2.1.11", "orientation_cycles"),
        ("problem-2.1.18", "cube_hamilton_connected"),
        ("problem-2.1.8", "Alkane.isomers"),
    ]:
        visit(p, anchor)
        p.wait_for_function(
            "(s)=>document.querySelector('main').textContent.includes(s)", arg=decl
        )

    for i, m in enumerate([1, 2, 3, 4, 4]):
        p.click(f'[data-mol="{i}"]')
        assert p.locator("#molecule .carbon").count() == m
        assert p.locator("#molecule .hydrogen").count() == 2 * m + 2
    p.check("#carbonOnly")
    assert p.locator("#molecule .hydrogen").count() == 0
    assert p.locator("#molecule b").inner_text() == "3，1，1，1"


def check_edge_spaces(p):
    for anchor, decl in [
        ("thm-2.2.1", "cycle_vector_iff"),
        ("text-2.2-support", "SupportExample.isolated"),
        ("thm-2.2.6", "basis_blocks"),
        ("problem-2.2.4", "BlockOrder.fail_spaces"),
        ("problem-2.2.9", "unit_iff_even"),
        ("problem-2.2.3", "VectorExercise.cut_vector"),
    ]:
        visit(p, anchor)
        p.wait_for_function(
            "(s)=>document.querySelector('main').textContent.includes(s)", arg=decl
        )

    def vector():
        return p.locator("#vectorPlot [data-arc]").evaluate_all(
            "gs=>gs.map(g=>Number(g.dataset.value))"
        )

    assert vector() == [-1, 2, -1, 0, -1, 2, 4, 2, -3, 1, 1, -2]
    p.click('[data-space="C"]')
    assert vector() == [8, 4, 1, 6, -5, 4, 4, -11, -7, -12, 7, 11]
    p.locator("#vectorGrid input").first.fill("8.5")
    assert vector() == [8.5, 4, 1, 6, -5, 4, 4.5, -11.5, -7, -12.5, 7, 11]
    p.click('[data-space="BC"]')
    assert p.locator("#vectorGrid tbody tr").count() == 12
    visit(p, "eq-2.2.17")
    p.wait_for_function(
        '()=>document.querySelectorAll("#vectorPlot [data-arc]").length===9'
    )
    assert vector() == [-2, 2, 1.5, 0.5, 1.5, 0, 0.5, -2, 0]


def check_spanning_tree_count(p):
    for anchor, decl in [
        ("prop-2.3.1", "forest_unimodular"),
        ("thm-2.3.2", "UGraph.matrix_tree"),
        ("thm-2.3.3", "spectral_tree"),
        ("problem-2.3.1", "odd_minor_nonsingular"),
        ("problem-2.3.7", "deletion_contraction"),
        ("problem-2.3.9", "arborescence_product"),
        ("ex-2.3", "Figure217.sixty_six"),
    ]:
        visit(p, anchor)
        p.wait_for_function(
            "(s)=>document.querySelector('main').textContent.includes(s)", arg=decl
        )

    assert p.locator("#countSelect option").count() == 66
    assert p.locator("#countPlot .chosen").count() == 5
    p.click('[data-count-filter="0"]')
    n = p.locator("#countSelect option").count()
    assert 0 < n < 66
    p.click("#countNext")
    assert p.locator("#countPlot .required").get_attribute("data-count-arc") == "0"
    visit(p, "text-2.3-figure218")
    p.wait_for_selector("[data-count-pick]")
    assert p.locator("#countSelect option").count() == 16
    p.click('[data-count-pick="13"]')
    assert p.locator("#countPlot .point").evaluate_all(
        "gs=>gs.map(g=>+g.dataset.color)"
    ) == [1, 0, 3, 2, 0, 1, 2, 3]
    assert p.locator("#countPanel .peer").count() == 5


def check_minimum_trees(p):
    for anchor, decl in [
        ("thm-2.4", "UGraph.prim_correct"),
        ("problem-2.4.5", "DirectedGrowthExample.not_minimum"),
        ("text-2.4-cost", "Complexity.printed_count"),
        ("ex-2.4", "Figure219.unique"),
    ]:
        visit(p, anchor)
        p.wait_for_function(
            "(s)=>document.querySelector('main').textContent.includes(s)", arg=decl
        )

    p.click('[data-mst-step="6"]')
    assert p.locator("#mstSum").text_content() == "21"
    p.select_option("#mstRoot", "3")
    assert p.locator("#mstSum").text_content() == "21"
    p.select_option("#mstGraph", "left")
    assert p.locator("#mstSum").text_content() == "18"
    p.select_option("#mstOrder", "1")
    assert p.locator('#mstPlot .chosen[data-mst-edge="9"]').count() == 1
    p.select_option("#mstMethod", "kruskal")
    p.select_option("#mstGraph", "right")
    assert p.locator("#mstSum").text_content() == "10"


def check_routes(p):
    for anchor, decl in [
        ("thm-2.5", "DGraph.dijkstra_correct"),
        ("problem-2.5.1", "DGraph.scan_quadratic"),
        ("text-2.5-figure228", "Figure228.entry_correction"),
    ]:
        visit(p, anchor)
        p.wait_for_function(
            "(s)=>document.querySelector('main').textContent.includes(s)", arg=decl
        )

    assert p.locator("#routeResult strong").inner_text() == "5"
    p.click('[data-route-pair="5,1"]')
    assert p.locator("#routeResult strong").inner_text() == "18"
    visit(p, "problem-2.5.5")
    p.wait_for_function("()=>document.querySelector('#routePanel.fares')!==null")
    assert p.locator("#routeResult strong").inner_text() == "35"
    visit(p, "problem-2.5.4")
    p.wait_for_selector("#routeMode")
    p.select_option("#routeMode", "1")
    assert p.locator("#routeResult strong").inner_text() == "40"
    p.select_option("#routeMode", "2")
    assert p.locator("#routeResult strong").inner_text() == "47"
    visit(p, "ex-2.5.2")
    p.wait_for_selector("#jugPlot")
    for _ in range(8):
        p.click("#puzzleNext")
    assert "已平分" in p.locator("#puzzleInfo").text_content()
    p.select_option("#puzzleSet", "1")
    assert "无法平分" in p.locator("#puzzleInfo").text_content()
    visit(p, "problem-2.5.2")
    p.wait_for_selector(".banks")
    p.select_option("#puzzleSet", "1")
    p.click("#puzzleNext")
    assert "山羊" in p.locator("#puzzleWay").text_content()


def check_electric_networks(p):
    for anchor, decl in [
        ("thm-2.5", "DGraph.dijkstra_correct"),
        ("eq-2.6.2", "DGraph.kvl_matrix"),
        ("problem-2.6.2", "DGraph.tellegen"),
        ("problem-2.6.1", "Figure232.same_solutions"),
    ]:
        visit(p, anchor)
        p.wait_for_function(
            "(s)=>document.querySelector('main').textContent.includes(s)", arg=decl
        )

    cap = p.locator("#circuitPanel")
    cap.wait_for()
    assert p.locator("[data-basis=exercise]").get_attribute("aria-pressed") == "true"
    p.locator("#circuitSliders input").first.fill("6")
    before = p.locator("[data-wire]").evaluate_all("els=>els.map(el=>+el.dataset.w)")
    assert before == [6, 3, 6, -9, -3]
    p.click("[data-basis=book]")
    assert (
        p.locator("[data-wire]").evaluate_all("els=>els.map(el=>+el.dataset.w)")
        == before
    )
    p.click('[data-channel="1"]')
    p.locator("#circuitSliders input").last.fill("5")
    assert p.locator("#circuitResults strong").all_text_contents() == ["0", "0"]


def check_steiner_sat(p):
    visit(p, "text-2.6-truth")
    p.locator("#satNetPanel").wait_for()
    assert p.locator("#snGraph circle").count() == 13
    assert p.locator("#snGraph .included path").count() == 9
    assert p.locator("#snGraph path").count() == 18
    assert "011、100" in p.locator("#snResult").inner_text()
    assert p.locator("#snRows .current").inner_text().startswith("100")
    p.locator('[data-offer="1"]').first.click()
    assert p.locator("#snRows .current").inner_text().startswith("110")
    assert p.locator("#snGraph .included path").count() == 8
    assert "C₂" in p.locator("#snState").inner_text()
    p.locator("#snPrev").click()
    assert p.locator("#snRows .current").inner_text().startswith("101")
    p.locator("#snNext").click()
    p.locator("#snSecond").click()
    assert p.locator("#snGraph circle").count() == 14
    assert "无" in p.locator("#snResult").inner_text()
    p.locator("#snToggle").click()
    for i in range(8):
        p.locator(f'[data-sat="{i}"] button').click()
        assert p.locator("#snGraph path").count() < 10
        assert p.locator("#snGraph path").count() == p.locator("#snGraph .included path").count()
        assert p.locator("#snRows .current").inner_text().startswith(f"{i:03b}")
    p.locator("#snFirst").click()
    p.locator('[data-offer="0"]').first.press("Space")
    assert p.locator("#snGraph .included path").count() == 9
    assert p.locator("#snRows .current").inner_text().startswith("011")


def check_hamilton_sat(p):
    visit(p, "text-2.4-tourcases")
    p.locator("#tourLinesPanel").wait_for()
    assert p.locator("#tlRows .tlLine").count()==4
    assert p.locator("#tlRows [data-tl-node]").count()==55
    assert p.locator("#tlRows .clause").count()==3
    assert p.locator("#tlValue").input_value()=="4"
    assert "55 / 55" in p.locator("#tlOverall").inner_text()
    assert "3 → 7" in p.locator("#tlCard").inner_text()
    assert "15 — 28" in p.locator("#tlCard").inner_text()
    p.locator("#tlNext").click()
    assert "7 → 8" in p.locator("#tlCard").inner_text()
    p.locator("#tlPrev").click()
    assert p.locator("#tlIndex").inner_text()=="0 / 55"
    p.locator("[data-tl-node='0']").click()
    assert "0 → 10" in p.locator("#tlCard").inner_text()
    p.locator("#tlFinish").click()
    assert p.locator("#tlNext").is_disabled()
    assert "回到起点" in p.locator("#tlEdges").inner_text()
    p.locator("#tlStart").click()
    assert p.locator("#tlChoose").input_value()=="0"
    p.locator("[data-tl-toggle='1']").click()
    assert p.locator("#tlValue").input_value()=="6"
    assert "C₂" in p.locator("#tlOverall").inner_text()
    p.locator("#tlSecond").click()
    for i in range(8):
        p.locator("#tlValue").select_option(str(i))
        assert "没有经过" in p.locator("#tlOverall").inner_text()
        assert p.locator("#tlRows [data-tl-node]").count()<68
        assert p.locator("#tlRows .clause").count()+64==int(p.locator("#tlChoose").get_attribute("max"))
    p.locator("#tlChoose").focus()
    p.keyboard.press("End")
    assert "回到起点" in p.locator("#tlEdges").inner_text()
    p.locator("[data-tl-node='8']").press("Enter")
    assert "8 → 9" in p.locator("#tlCard").inner_text()
    p.locator("#tlFirst").click()
    p.locator("#tlValue").select_option("3")
    assert p.locator("#tlRows .clause").count()==3
    assert "220 / 220" in p.locator("#tlOverall").inner_text()
