from .common import visit


def check_first_figures(p):
    visit(p, "problem-1.1.1")
    p.wait_for_selector(".figures")
    assert [g.locator("path").count() for g in p.locator(".figures svg").all()] == [
        16,
        24,
        12,
        16,
        11,
    ]
    visit(p, "problem-1.2.3")
    for i in range(8):
        p.select_option("#viewChoice", value=str(i))
        p.locator('#compare g[data-node="2"]').first.click()
        assert p.locator("#compare path.chosen").count() == 6
    visit(p, "problem-1.3.11")
    p.wait_for_selector(".figures svg")
    assert [f.locator("path").count() for f in p.locator(".figures figure").all()] == [
        5,
        12,
        26,
        68,
    ]


def check_walks(p):
    visit(p, "text-1.4-figure126")
    p.wait_for_selector("#walkPanel")
    for i in range(8):
        p.locator(f'[data-walk="{i}"]').click()
        assert p.locator("#walkPlot .active path").count() == 1
    p.locator('[data-walk="0"]').click()
    p.locator('[data-step="3"]').click()
    assert "反向" in p.locator("#walkStatus").text_content()
    p.locator("#walkNext").click()
    assert "反向" not in p.locator("#walkStatus").text_content()
    visit(p, "problem-1.4.10")
    p.wait_for_selector(".codebox")
    assert "block_identity" in p.locator("main").text_content()


def check_distances(p):
    visit(p, "ex-1.5.5")
    p.wait_for_selector("#networkPanel")
    for i, n in enumerate([2, 4, 8, 3, 6, 12]):
        p.locator(f'[data-network="{i}"]').click()
        assert p.locator("#networkPlot path").count() == 2 * n
        assert p.locator("#networkPlot path.onRoute").count() == i % 3 + 1
        assert p.locator("#networkPlot g").count() == n
    p.locator('[data-network="2"]').click()
    p.select_option("#origin", "001")
    p.select_option("#destination", "000")
    assert "距离 3" in p.locator("#routeText").text_content()
    p.locator("#swapEnds").click()
    assert "距离 1" in p.locator("#routeText").text_content()
    visit(p, "problem-1.5.7")
    p.wait_for_selector(".codebox")
    assert "opposite_exception" in p.locator("main").text_content()
    assert "single_arc_exception" in p.locator("main").text_content()
    for anchor, decl in [
        ("problem-1.5.3", "all_kings"),
        ("problem-1.5.6", "doubledCycle_diameter"),
        ("thm-1.5.2", "undirected_diameter"),
        ("problem-1.5.16", "center_representation"),
        ("problem-1.5.17", "star_mean"),
    ]:
        visit(p, anchor)
        p.wait_for_function(
            "(s)=>document.querySelector('main').textContent.includes(s)", arg=decl
        )

    for anchor, decl in [
        ("problem-1.5.4", "size_of_diameter_two"),
        ("problem-1.5.5", "moore_path"),
        ("problem-1.5.10", "complement_iso"),
        ("problem-1.5.11", "five_minus_edge_example"),
        ("problem-1.5.12", "whitney_cases"),
    ]:
        visit(p, anchor)
        p.wait_for_function(
            "(s)=>document.querySelector('main').textContent.includes(s)", arg=decl
        )


def check_euler_tours(p):
    for anchor, decl in [
        ("ex-1.6.3", "even_iff_balanced_orientation"),
        ("thm-1.6.2", "strong_bipartite_iff_circuit"),
        ("problem-1.6.7", "condensation_iso"),
        ("problem-1.6.9", "transitive_subtournament"),
    ]:
        visit(p, anchor)
        p.wait_for_function(
            "(s)=>document.querySelector('main').textContent.includes(s)", arg=decl
        )

    for anchor, decl in [
        ("thm-1.6.1", "extend_moon"),
        ("thm-1.6.3", "vertex_even_pancyclic"),
        ("problem-1.6.3", "two_removable"),
        ("problem-1.6.5", "short_odd_cycle"),
        ("ex-1.6.6", "nonbipartite_triangle"),
        ("ex-1.6.4", "walk_diameter_add_three"),
    ]:
        visit(p, anchor)
        p.wait_for_function(
            "(s)=>document.querySelector('main').textContent.includes(s)", arg=decl
        )

    assert "有向链" in p.title()
    for anchor, decl in [
        ("problem-1.6.1", "two_even_cycles"),
        ("problem-1.6.8", "petersen_girth"),
    ]:
        visit(p, anchor)
        p.wait_for_function(
            "(s)=>document.querySelector('main').textContent.includes(s)", arg=decl
        )

    for anchor, decl in [
        ("ex-1.7.1", "koenigsberg"),
        ("ex-1.7.2", "kautz_word_euler"),
        ("cor-1.7.1", "same_end_exception"),
        ("text-1.7-two", "two_by_two_exception"),
        ("problem-1.7.2", "partition_by_markers"),
        ("problem-1.7.3", "disjoint_paths_of_balance"),
        ("problem-1.7.5", "doubleDigon_count"),
        ("problem-1.7.7", "odd_atoms"),
        ("problem-1.7.8", "extends_iff"),
        ("problem-1.7.11", "deBruijn_word_iso"),
    ]:
        visit(p, anchor)
        p.wait_for_function(
            "(s)=>document.querySelector('main').textContent.includes(s)", arg=decl
        )


def check_hamilton(p):
    for anchor, decl in [
        ("thm-1.8.1", "hamilton_delete"),
        ("problem-1.8.6", "closure_unique"),
        ("problem-1.8.8", "square_exception"),
        ("thm-1.8.6", "line_hamilton_iff"),
        ("ex-1.8", "witness_valid"),
    ]:
        visit(p, anchor)
        p.wait_for_function(
            "(s)=>document.querySelector('main').textContent.includes(s)", arg=decl
        )

    for i, n in enumerate([30, 48, 10]):
        p.locator(f'[data-tour="{i}"]').click()
        assert p.locator("#tourPick option").count() == n
        p.select_option("#tourPick", value=str(n - 1))
        assert p.locator("#tourPlot .chosen,#tourPlot .added").count() == [10, 12, 9][i]
        p.click("#tourToggle")
        assert p.locator("#tourPlot .plain").count() == [15, 18, 15][i]
    for anchor, decl in [
        ("text-1.8-herschel", "herschel_nonhamiltonian"),
        ("text-1.8-figure154", "four_regions"),
        ("text-1.8-cycle", "polygon_exception"),
        ("problem-1.8.1", "fourPath_counter"),
        ("problem-1.8.4", "pendant_nonhamiltonian"),
        ("problem-1.8.9", "balanced_edges"),
        ("problem-1.8.11", "triplePath_counter"),
        ("problem-1.8.12", "degree_sum_path"),
        ("problem-1.8.10", "printed_forest_counter"),
    ]:
        visit(p, anchor)
        p.wait_for_function(
            "(s)=>document.querySelector('main').textContent.includes(s)", arg=decl
        )

    for anchor, decl in [
        ("problem-1.8.7", "fan_counter"),
        ("thm-1.8.3", "ore_longest_cycle"),
        ("eq-1.8.6", "outside_degree"),
        ("thm-1.8.5", "bondy_thomassen"),
        ("cor-1.8.5.1", "meyniel"),
        ("cor-1.8.5.5", "woodall"),
        ("eq-1.8.14", "path_count"),
    ]:
        visit(p, anchor)
        p.wait_for_function(
            "(s)=>document.querySelector('main').textContent.includes(s)", arg=decl
        )

    for anchor, decl in [
        ("problem-1.8.2", "four_cycle_converses"),
        ("problem-1.8.3", "arc_threshold"),
        ("problem-1.8.13", "overbeck_larisch"),
        ("problem-1.8.14", "bipartite_reduction"),
    ]:
        visit(p, anchor)
        p.wait_for_function(
            "(s)=>document.querySelector('main').textContent.includes(s)", arg=decl
        )


def check_incidence(p):
    for anchor, decl in [
        ("thm-1.9.1", "incidence_cofactor"),
        ("ex-1.9.1", "kautz_power"),
        ("problem-1.9.4", "adj_triangular"),
        ("problem-1.9.10", "laplace_rank"),
        ("problem-1.9.7", "six_cofactor"),
        ("thm-1.9.2", "walk_count"),
    ]:
        visit(p, anchor)
        p.wait_for_function(
            "(s)=>document.querySelector('main').textContent.includes(s)", arg=decl
        )

    p.locator("#powerPick").select_option("2")
    p.click('[data-cell="2,1"]')
    assert p.locator("#matrixChain option").count() == 2
    visit(p, "text-1.9-inc")
    p.click('[data-count="binary"]')
    assert "列和 1" in p.locator("#matrixReading").text_content()
    p.click('[data-count="ends"]')
    assert "列和 2" in p.locator("#matrixReading").text_content()
    visit(p, "problem-1.9.1")
    p.click('[data-matrix="signed"]')
    assert p.locator("#matrixGrid [data-cell]").count() == 54
    for anchor, decl in [
        ("ex-1.9.2", "no_moore"),
        ("ex-1.9.3", "hoffman_singleton"),
        ("text-1.9-kautz", "kautz_maximum_two"),
        ("eq-1.9.7", "moore_two_matrix"),
        ("eq-1.9.10", "possibilities"),
        ("problem-1.9.9", "petersen_spectrum"),
        ("problem-1.9.9", "biclique_spectrum"),
    ]:
        visit(p, anchor)
        p.wait_for_function(
            "(s)=>document.querySelector('main').textContent.includes(s)", arg=decl
        )

    for anchor, decl in [
        ("problem-1.9.5", "independent_powers"),
        ("problem-1.9.6", "ones_iff"),
        ("text-1.9-perron", "perron_frobenius"),
        ("problem-1.9.8", "directed_coefficient"),
    ]:
        visit(p, anchor)
        p.wait_for_function(
            "(s)=>document.querySelector('main').textContent.includes(s)", arg=decl
        )

    assert p.locator("#matrixChain option").count() == 2
    p.select_option("#powerPick", "3")
    assert p.locator("#matrixGrid [data-cell]").all_text_contents() == ["0"] * 36
    p.click('[data-matrix="triangles"]')
    assert p.locator("#matrixChain option").count() == 1
    assert p.locator(".matrixEdge.lit").count() == 3
    p.select_option("#powerPick", "4")
    assert p.locator("#matrixGrid [data-cell]").all_text_contents() == ["0"] * 36


def check_powers(p):
    for anchor, decl in [
        ("prop-1.10.2", "missing_pair"),
        ("thm-1.10.1", "rosenblatt"),
        ("thm-1.10.2", "dulmage_mendelsohn"),
        ("thm-1.10.3", "wielandt"),
        ("ex-1.10.1", "exponent_A"),
        ("ex-1.10.2", "exponent_B"),
        ("problem-1.10.5", "diagonal_bound"),
        ("problem-1.10.4", "order_six_and_above"),
    ]:
        visit(p, anchor)
        p.wait_for_function(
            "(s)=>document.querySelector('main').textContent.includes(s)", arg=decl
        )

    assert (
        p.input_value("#powerPick") == "3"
        and p.locator("#matrixGrid .zero").count() == 0
    )
    assert p.locator("#matrixGrid .nonzero").count() == 36
    p.click("#powerPrev")
    assert p.locator("#matrixGrid .zero").count() >= 6
    p.click('[data-power="sixFive"]')
    assert p.input_value("#powerPick") == "5"
    visit(p, "ex-1.10.1")
    p.select_option("#orderPick", "8")
    assert p.input_value("#powerPick") == "50"
    p.click("#powerPrev")
    assert p.locator("#matrixGrid .zero").count() > 0
    p.click('[data-power="B"]')
    assert (
        p.input_value("#powerPick") == "49"
        and p.locator("#matrixGrid .zero").count() == 0
    )
    visit(p, "problem-1.10.2")
    assert p.locator("#powerFirst").count() == 0
    p.click('[data-power="exerciseB"]')
    assert p.input_value("#powerPick") == "9"
    for anchor, decl in [
        ("text-1.10-order", "complete_four_counterexample"),
        ("text-1.10-gap", "exponent_gap"),
    ]:
        visit(p, anchor)
        p.wait_for_function(
            "(s)=>document.querySelector('main').textContent.includes(s)", arg=decl
        )


def check_extremal(p):
    visit(p, "text-1.9-figure164a")
    p.locator("#dsNetPanel").wait_for()
    for key, n, d, k in (
        ("a", 20, 3, 3),
        ("b", 15, 4, 2),
        ("pet", 10, 3, 2),
        ("five", 24, 5, 2),
        ("seven", 50, 7, 2),
    ):
        p.locator("#dsCase").select_option(key)
        assert p.locator("#dsFigure .dsNode").count() == n
        assert p.locator("#dsLayers button").count() == n
        assert p.locator("#dsFigure .dsEdge2 path").count() == k
        if key == "seven":
            p.locator("#dsEdges").click()
        assert p.locator("#dsFigure path").count() == n * d // 2
        assert p.locator("#dsFigure .dsEdge1 path").count() == d - 1
        assert ("直径 " + str(k)) in p.locator("#dsStats").text_content()

        p.locator("#dsEdges").click()
        assert p.locator("#dsFigure path").count() == d + k - 1
        p.locator("#dsLayers .dsD0 button").press("Enter")
        assert "距离 0" in p.locator("#dsRoute").text_content()
        p.locator("#dsTools button").first.click()
        p.locator("#dsFigure .dsD1").first.click()
        assert "距离 1" in p.locator("#dsRoute").text_content()
        p.locator("#dsTools button").nth(2).click()
        assert "距离 1" in p.locator("#dsRoute").text_content()
        p.locator("#dsTools button").nth(3).click()
        assert ("距离 " + str(k)) in p.locator("#dsRoute").text_content()
        p.locator("#dsZoom").click()
        assert p.locator("#dsFigure").evaluate("e=>e.scrollWidth>e.clientWidth")
        p.locator("#dsZoom").click()
    visit(p, "text-1.9-figure164b")
    p.locator('#dsFigure [data-dsv="14"]').wait_for()
    assert p.locator("#dsCase").input_value() == "b"


def check_five_cycles(p):
    visit(p, "text-1.9-unique7")
    p.locator("#mooreChartPanel").wait_for()
    assert p.locator("#moRing option").count() == 1260
    assert p.locator("#moGrid button").count() == 25
    assert p.locator("#moLists button").count() == 50
    assert p.locator("#moDraw path").count() == 15
    assert p.locator("#moDraw .moDot").count() == 10
    p.locator("#moPrev").click()
    assert p.locator("#moRing").evaluate("el => el.selectedIndex") == 1259
    p.locator("#moNext").click()
    p.locator("#moRing").select_option(index=47)
    p.locator("#moGrid button").nth(13).click()
    assert "A₂(0) ↔ B₃(1)" in p.locator("#moEdge").text_content()
    p.locator('#moDraw [data-mo-v="7"]').press("Enter")
    assert "A₂(1) ↔ B₃(2)" in p.locator("#moEdge").text_content()
    p.locator('#moLists [data-mo-val="1,4,3"]').click()
    assert "A₂(0) ↔ B₄(3)" in p.locator("#moEdge").text_content()
    p.locator("#moModes button").first.click()
    p.locator("#moModes button").last.click()
    assert p.locator("#moGrid button").all_text_contents() == [
        str(i * j % 5) for i in range(5) for j in range(5)
    ]
    for d, n in [(3, 12), (2, 1)]:
        p.locator("#moGraph").select_option(str(d))
        assert p.locator("#moRing option").count() == n
        assert p.locator("#moDraw .moDot").count() == (10 if d == 3 else 5)
        p.locator('#moDraw [data-mo-v="2"]').click()
        assert p.locator("#moDraw .moFocus").count() == (2 if d == 3 else 1)
