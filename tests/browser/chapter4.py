from .common import visit


def check_max_flow(p):
    for anchor, total, best in [("thm-4.1.1", 64, 8), ("problem-4.1.1", 16, 2)]:
        visit(p, anchor)
        panel = p.locator("#flowPanel")
        panel.wait_for()
        assert panel.locator("#flowSide option").count() == total
        panel.locator('[data-flow="2"]').click()
        panel.locator("#flowNext").click()
        panel.locator("#flowMin").click()
        assert panel.locator("#flowTotals b").all_inner_texts() == [str(best)] * 2
        panel.locator("#flowRows summary").click()
        assert panel.locator("#flowRows tbody tr").count() == (12 if total == 64 else 9)

    visit(p, "thm-4.1.2")
    p.wait_for_function(
        "()=>document.querySelector('main').textContent.includes('integral_max_flow')"
    )


def check_menger(p):
    visit(p, "thm-4.2.1")
    panel = p.locator("#flowPanel")
    panel.wait_for()
    for j, n in [(0, 3), (1, 3), (2, 4), (-1, 10)]:
        panel.locator(f'[data-pi="{j}"]').click()
        assert panel.locator("path").count() == n
    sides = set()
    for _ in range(10):
        panel.locator("#flowMin").click()
        sides.add(panel.locator("#flowSide").input_value())
        assert panel.locator("#flowTotals b").all_inner_texts() == ["3", "3"]
    assert len(sides) == 10 and panel.locator("#flowSide option").count() == 64
    for anchor, decl in [
        ("cor-4.2.1.2", "UGraph.edge_menger"),
        ("cor-4.2.1.3", "DGraph.euler_eta_iff"),
        ("problem-4.2.7", "DGraph.directed_partner"),
    ]:
        visit(p, anchor)
        p.wait_for_function(
            "(s)=>document.querySelector('main').textContent.includes(s)", arg=decl
        )

    visit(p, "thm-4.2.2")
    panel = p.locator("#separatorPanel")
    panel.wait_for()
    for j, sz, n in [(3, 10, 8), (0, 8, 30), (1, 8, 22), (2, 7, 0)]:
        panel.locator(f'[data-split="{j}"]').click()
        assert (
            panel.locator(".sv").count() == sz
            and panel.locator("#splitS option").count() == n + 1
        )
        if n:
            panel.locator("#splitMin").click()
            assert "最小分离集" in panel.locator("#splitFact b").inner_text()
        if j >= 2:
            panel.locator('[data-stage="0"]').click()
            assert panel.locator(".sv").count() == 6
    visit(p, "problem-4.2.8")
    p.wait_for_function(
        "(s)=>document.querySelector('main').textContent.includes(s)",
        arg="Representatives.common_iff",
    )
    visit(p, "lem-p175")
    m = p.locator("#shortcutPanel")
    m.wait_for()
    for v, n, r, c in [
        (0, 2, 8, 0),
        (1, 0, 4, 3),
        (2, 1, 5, 4),
        (3, 1, 6, 4),
        (0, 2, 8, 0),
    ]:
        m.locator(f'[data-remove="{v}"]').click()
        actual = m.locator("#removalGraph .lit").count()
        assert actual == r, (v, r, actual)
        assert m.locator("#removalGraph .gone").count() == c
        assert m.locator("#removalGraph .kept").count() == n * 4
        assert m.locator("#removalGraph path").count() == 9
        assert "λ(0, 7) = " + str(n) in m.locator("#removalFact").inner_text()
        assert m.evaluate("e=>e.scrollWidth<=e.clientWidth+1")
    for anchor, decl in [
        ("problem-4.2.4", "UGraph.peyrat"),
        ("ex-4.2.2", "deBruijn_routes"),
        ("text-4.2-copies", "CapacityNetwork.integral_by_menger"),
    ]:
        visit(p, anchor)
        p.wait_for_function(
            "(s)=>document.querySelector('main').textContent.includes(s)", arg=decl
        )


def check_connectivity(p):
    for key, term in [
        ("thm-4.3.1", "DGraph.whitney"),
        ("cor-4.3.1.2", "UGraph.planar_whitney"),
        ("ex-4.3.1", "DGraph.jolivet"),
        ("ex-4.3.2", "UGraph.bondy"),
        ("thm-4.3.2", "DGraph.vertex_criterion"),
        ("cor-4.3.2", "DGraph.delete_arc_vertex"),
    ]:
        visit(p, key)
        p.wait_for_function(
            "(s)=>document.querySelector('main').textContent.includes(s)", arg=term
        )

    visit(p, "text-4.3-figure412")
    m = p.locator("#parameterPanel")
    m.wait_for()
    assert m.locator("#cliqueGraph path").count() == 23
    assert m.locator("#cliqueGraph g.removed").count() == 2
    assert m.locator("#witnessCount").text_content() == "第 1 个，共 3 个"
    m.locator("#witnessNext").click()
    assert "第 2 个" in m.locator("#witnessCount").text_content()
    m.locator("#witnessPrev").click()
    m.locator('[data-witness="1"]').click()
    assert m.locator("#cliqueGraph path.divided").count() == 3
    assert m.locator("#cliqueGraph .lit").count() == 5
    m.locator('[data-witness="2"]').click()
    assert m.locator("#cliqueGraph path.incident").count() == 4
    m.locator('[data-family="1"]').click()
    p.select_option("#param0", value="1")
    assert m.locator("#cliqueGraph circle").count() == 1
    m.locator('[data-witness="0"]').click()
    assert "完全图没有分离集" in m.locator("#witnessFact").text_content()
    m.locator('[data-witness="1"]').click()
    assert "平凡图" in m.locator("#witnessFact").text_content()
    p.select_option("#param0", value="12")
    p.select_option("#param1", value="5")
    p.select_option("#param2", value="3")
    p.select_option("#param3", value="4")
    assert m.locator("#cliqueGraph path.divided").count() == 4
    assert m.locator("#cliqueGraph path").count() == 34
    assert m.evaluate("e=>e.scrollWidth<=e.clientWidth+1")


def check_cube_routes(p):
    visit(p, "problem-4.3.8")
    m = p.locator("#cubePanel")
    m.wait_for()
    assert m.locator(".cubeRow").count() == 4
    assert m.locator('.cubeRow[data-size="3"]').count() == 3
    assert m.locator('.cubeRow[data-size="5"]').count() == 1
    assert m.locator(".cubeWord b").count() == 14
    m.locator("#cubeDim").select_option(value="1")
    assert m.locator("#cubeX button").is_disabled()
    assert m.locator("#cubeY button").is_disabled()
    m.locator("#cubeSwap").click()
    assert m.locator(".cubeWord").all_text_contents() == ["1", "0"]
    m.locator("#cubeDim").select_option(value="5")
    m.locator("#cubeY button").nth(2).click()
    assert m.locator(".cubeWord").last.text_content() == "11011"
    assert m.locator('.cubeRow[data-size="4"]').count() == 4
    assert m.locator('.cubeRow[data-size="6"]').count() == 1
    m.locator("#cubeX button").nth(0).press("Space")
    assert m.locator(".cubeWord").first.text_content() == "10000"
    assert m.locator('.cubeRow[data-size="3"]').count() == 3
    assert m.locator('.cubeRow[data-size="5"]').count() == 2
    assert m.evaluate("e=>e.scrollWidth<=e.clientWidth+1")
    for tag, sym in [
        ("problem-4.3.7", "DGraph.line_connectivity"),
        ("ex-4.3.3", "word_connectivities"),
        ("problem-4.3.8", "CubeRoutes.lengths"),
    ]:
        visit(p, tag)
        p.wait_for_function(
            "(s)=>document.querySelector('main').textContent.includes(s)",
            arg=sym,
            timeout=10000,
        )


def check_fans(p):
    visit(p, "text-4.3-figure413")
    m = p.locator("#fanPanel")
    m.wait_for()
    assert m.locator("#fanPlot circle").count() == 14
    assert m.locator("#fanStats").text_content().endswith("2 + 3 = 5")
    for i, t in enumerate([6, 7, 8, 5, 6, 7]):
        m.locator(f'[data-choice="{i}"]').click()
        assert m.locator("#fanStats").text_content().endswith(f"= {t}")
        assert m.locator("#fanPlot g.selected[role=button]").count() == 2
    m.locator('#fanPlot [role=button][data-arm="1"]').press("Enter")
    m.locator('#fanPlot [role=button][data-arm="2"]').click()
    assert m.locator("#fanStats").text_content().endswith("2 + 3 = 5")
    m.locator('[data-fan="1"]').click()
    assert m.locator("#fanPlot circle").count() == 12
    assert "增至 9" in m.locator("#fanStats").text_content()
    m.locator('[data-choice="-1"]').click()
    assert m.locator("g.omitted").count() == 0
    for i, t in enumerate([8, 8, 9, 8, 9, 10]):
        m.locator(f'[data-rim="{i}"]').press("Space")
        assert m.locator("g.omitted").count() == 1
        assert m.locator("#fanStats").text_content().endswith(f"增至 {t}。")
    assert m.evaluate("e=>e.scrollWidth<=e.clientWidth+1")
    for tag, sym in [
        ("thm-4.3.3", "UGraph.fan_lemma"),
        ("ex-4.3.4", "UGraph.prescribed_cycle"),
        ("ex-4.3.5", "UGraph.dirac_long_cycle"),
    ]:
        visit(p, tag)
        p.wait_for_function(
            "(s)=>document.querySelector('main').textContent.includes(s)",
            arg=sym,
            timeout=10000,
        )

    for num, sym in [
        (9, "UGraph.connected_after_pair"),
        (10, "UGraph.tutte_contraction"),
        (11, "DGraph.cycle_through"),
        (12, "SingleVertex.exception"),
    ]:
        visit(p, f"problem-4.3.{num}")
        p.wait_for_function(
            "(s)=>document.querySelector('main').textContent.includes(s)",
            arg=sym,
            timeout=10000,
        )

    for tag, sym in [
        ("problem-4.3.13", "UGraph.euler_orientation"),
        ("text-4.3-orient", "UGraph.nash_williams_orientation"),
        ("text-4.3-packing", "UGraph.tutte_nash_williams"),
        ("problem-4.3.14", "UGraph.edge_disjoint_trees"),
    ]:
        visit(p, tag)
        p.wait_for_function(
            "(s)=>document.querySelector('main').textContent.includes(s)",
            arg=sym,
            timeout=10000,
        )


def check_augmentations(p):
    for tag, sym in [
        ("thm-4.4.1", "CapacityNetwork.ford_fulkerson"),
        ("thm-4.4.2", "Marking.solve_correct"),
        ("problem-4.4.5", "Marking.cost_bound"),
        ("problem-4.4.4", "Marking.rational"),
    ]:
        visit(p, tag)
        p.wait_for_function(
            "(s)=>document.querySelector('main').textContent.includes(s)",
            arg=sym,
            timeout=10000,
        )

    visit(p, "text-4.4-table")
    p.wait_for_selector("#labelScan")
    assert "[w, t, y]" in p.locator("#labelQueue").text_content()
    p.locator("#labelScan").click()
    assert "[w, t, z, y]" in p.locator("#labelQueue").text_content()
    for tag, name, best in [
        ("ex-4.4.1", "4.15", "8"),
        ("text-4.4-capacity", "扩容", "10"),
        ("problem-4.4.2", "4.4.2", "5"),
        ("problem-4.4.3", "4.4.3", "39"),
    ]:
        visit(p, tag)
        p.wait_for_function(
            "s=>document.querySelector('#labelName')?.textContent.includes(s)",
            arg=name,
            timeout=10000,
        )
        if not p.locator("#labelLast").is_disabled():
            p.locator("#labelLast").click()
        assert p.locator("#labelReport b").all_text_contents() == [best, best]

    visit(p, "text-4.4-figure418")
    p.wait_for_selector("#seqCap")
    p.locator("#seqCap").select_option(label="16")
    p.locator("#seqLast").click()
    assert p.locator("#seqValues b").all_text_contents() == ["32", "33"]
    p.locator("#seqFast").click()
    p.locator("#seqLast").click()
    assert p.locator("#seqValues b").all_text_contents() == ["32", "3"]
    visit(p, "text-4.4-irrational")
    p.wait_for_selector("#seqDetail table")
    p.locator("#seqNext").click()
    assert p.locator("#seqGraph .reverse path").count() == 1
    p.locator("#seqFast").click()
    assert p.locator("#seqValues b").all_text_contents() == ["28"]


def check_minimum_cost(p):
    for tag, sym in [
        ("thm-4.5.1", "CostNetwork.cheapest_iff_cycles"),
        ("thm-4.5.2", "CostNetwork.profitable_auxiliary"),
        ("thm-4.5.3", "CostNetwork.cheapest_iff_no_negative"),
        ("eq-4.5.7", "BlockedCycles.positive_case"),
        ("eq-4.5.8", "BlockedCycles.negative_case"),
        ("eq-4.5.9", "CostNetwork.sum_nonneg"),
        ("def-4.5-p196-2", "CostNetwork.klein_correct"),
        ("text-4.5-successive", "CostNetwork.successive_correct"),
    ]:
        visit(p, tag)
        p.wait_for_function(
            "(s)=>document.querySelector('main').textContent.includes(s)",
            arg=sym,
            timeout=10000,
        )

    visit(p, "ex-4.5.1")
    p.wait_for_selector("#priceNext")
    assert p.locator("#priceReadout b").all_text_contents() == ["8", "62", "1"]
    p.locator("#priceAux").click()
    assert p.locator("#priceGraph path").count() == 19
    p.locator("#priceNext").click()
    assert p.locator("#priceReadout b").all_text_contents() == ["8", "56"]
    p.locator("#priceKlein").click()
    assert p.locator("#priceGraph .reverse path").count() == 4
    visit(p, "problem-4.5.2")
    p.wait_for_selector("#priceCase")
    p.locator("#priceLast").click()
    assert p.locator("#priceReadout b").all_text_contents() == ["11", "55"]
    p.locator("#priceCase").select_option("b")
    assert p.locator("#priceReadout b").all_text_contents() == ["3", "10"]
    p.locator("#priceIncrease").click()
    p.locator("#priceNext").click()
    assert p.locator("#priceReadout b").all_text_contents() == ["1", "2", "1"]


def check_postman(p):
    visit(p, "ex-4.6.1")
    p.wait_for_selector("#postNext")
    p.locator("#postNext").click()
    assert "a₁　x₅→x₁" in p.locator("#postOrder").text_content()
    p.locator("#postB").click()
    p.locator("#postNext").click()
    assert "a₁₅　x₁→x₂" in p.locator("#postOrder").text_content()
    for tag, n, c in [("ex-4.6.2", 15, 44), ("problem-4.6.3", 19, 37)]:
        visit(p, tag)
        p.wait_for_selector("#postDetails summary")
        p.locator("#postB").click()
        assert p.locator("#postRead b").last.text_content() == "16"
        p.locator("#postC").click()
        p.locator("#postEnd").click()
        assert p.locator("#postRead b").all_text_contents() == [
            "x₁",
            str(n),
            str(c),
            str(c),
        ]

    visit(p, "problem-4.6.1")
    p.locator("#postA").click()
    assert "暂不选的割边" in p.locator("#postOrder").text_content()
    p.locator("#postEnd").click()
    assert p.locator("#postK").text_content() == "12 / 12"
    visit(p, "problem-4.6.5")
    p.locator("#postEnd").click()
    assert p.locator("#postRead b").all_text_contents() == ["x₁", "14", "37", "37"]
    p.locator("#postC").click()
    assert p.locator("#postCycle option").count() == 38
    assert p.evaluate(
        """()=>{for(let i=0;i<38;i++){const [t,n,a]=Array.from(document.querySelectorAll('#postRead b'),x=>+x.textContent);if(t-2*n!==a||a<0)return false;document.querySelector('#postAfter').click()}return true}"""
    )


def check_squaring(p):
    visit(p, "problem-4.7.5")
    assert p.locator("#tileRead b").all_text_contents() == [
        "9",
        "69 × 61",
        "2",
        "(34, 23)",
        "4209",
    ]
    p.locator("#tileZoom").click()
    p.locator("#tileFigure").select_option("10")
    p.locator("#tileNext").click()
    assert p.locator("#tilePlot g").count() == 124
    visit(p, "ex-4.7")
    p.locator("#tileMatrix button").nth(3).click()
    assert p.locator("#tileRead b").nth(2).text_content() == "16"
    assert "34 − 18 = 16" in p.locator("#tileInfo").text_content()
    p.locator('#tileNet [data-current="0"] text').click()
    assert "64 − 28 = 36" in p.locator("#tileInfo").text_content()
    visit(p, "thm-4.7.1")
    assert p.locator("#tileRead b").all_text_contents() == [
        "4",
        "2 × 2",
        "0",
        "无",
        "4",
    ]
    assert p.locator("#tileZoom").is_disabled()
    for j in range(5):
        p.locator(f'#tileNet [data-current="{j}"] text').click()
        assert p.locator("#tilePlot .focused").count() == int(j != 4)
        assert p.locator("#tileRead b").nth(2).text_content() == (
            "0" if j == 4 else "1"
        )
        if j < 4:
            assert p.locator("#tilePlot .focused").get_attribute("data-square") == str(
                j
            )
    assert "1 − 1 = 0" in p.locator("#tileInfo").text_content()
    visit(p, "problem-4.7.4")
    assert p.locator("#levelCase option").count() == 63
    p.evaluate("""() => {
      const pick=document.getElementById('levelCase');
      let total=0;
      for(let i=0;i<63;i++){
        pick.value=String(i);pick.dispatchEvent(new Event("change"));
        const btns=()=>[...document.querySelectorAll("#levelList button")],pressed=()=>btns().filter(b=>b.getAttribute('aria-pressed')==='true');
        if(pressed().length<2)throw Error("no pair at "+i);
        const digits=btns().map(b=>b.querySelector("span").textContent.split(" = ")[1]);
        for(let j=0;j<digits.length;j++){
          btns()[j].click();
          const count=digits.filter(x=>x===digits[j]).length;
          if(pressed().length!==count||document.querySelectorAll("#levelPlot g.now[data-gap]").length!==count)throw Error("highlight");
          total++;
        }
      }
      return total;
    }""")
    p.locator("#levelOrder").select_option("4")
    assert p.locator("#levelCase option").count() == 2
    p.locator("#levelPrev").click()
    assert p.locator("#levelCase").input_value() == "1"
    p.locator("#levelOrder").select_option("0")
    visit(p, "problem-4.7.6")
    scale = p.locator("#descentRange")
    for q in range(3, 11):
        scale.fill(str(q))
        assert p.locator("#descentPlot polygon").count() == 2 + (q > 6)
        assert p.locator("#descentPlot .small polygon").count() == 1 + (q == 6)
        assert p.locator("#descentSize").inner_text() == "q = " + str(q)
    visit(p, "problem-4.7.7")
    assert p.locator("#descentPlot .small").count() == 0
    p.locator("#floorScale").click()
    for z in range(13):
        scale.fill(str(z / 2))
        assert p.locator("#descentPlot title").count() == 21 - (z > 4) - (z > 8)
        assert p.locator("#descentPlot .small").count() == (z <= 4)


def check_bands(p):
    visit(p, "text-4.7-leveljoin")
    panel=p.locator("#bandsPanel")
    panel.wait_for()
    for n,k,a,z in [(9,2,8,16),(10,6,34,48),(11,22,154,176),(12,67,586,536),(13,217,2350,1736)]:
        panel.locator(f"[data-bdn='{n}']").click()
        assert panel.locator("#bdForm option").count()==k
        assert panel.locator("#bdY option").count()==a
        assert panel.locator("[data-bdline]").count()==n
        assert f"/ {z}" in panel.locator("#bdStep").inner_text()
        assert panel.locator("[data-bdx]").count()==2
        for i in range(k):
            panel.locator("#bdForm").select_option(str(i))
            assert "与代表相同" in panel.locator("#bdMotion").inner_text()
            assert panel.locator("[data-bdtile]").count()==n
            assert panel.locator("#bdForm").input_value()==str(i)
        panel.locator("[data-bdline]").nth(1).click()
        chosen=panel.locator("[data-bdline]").nth(1).get_attribute("data-bdline")
        assert panel.locator(f"[data-bdtile='{chosen}']").get_attribute("aria-pressed")=="true"
        panel.locator("[data-bdmode='1']").click()
        assert panel.locator("rect.bdPad").count()==n
        panel.locator("[data-bdx]").first.click()
        assert panel.locator("rect.bdPad").count()==0
        panel.locator("[data-bdtile]").first.focus()
        p.keyboard.press("Enter")
        assert panel.locator("[data-bdline]").first.get_attribute("aria-pressed")=="true"
        before=panel.locator("#bdStep").inner_text()
        panel.locator("[data-bdstep='1']").click()
        assert before!=panel.locator("#bdStep").inner_text()
        panel.locator("[data-bdstep='-1']").click()
        assert before==panel.locator("#bdStep").inner_text()
    panel.locator("#bdY").select_option("2")
    assert "没有相配的横坐标表" in panel.locator("#bdFits").inner_text()
    assert panel.locator("rect.bdPad").count()==13
    panel.locator("[data-bdreset]").click()
    assert panel.locator("rect.bdPad").count()==0


def check_twin(p):
    visit(p, "text-4.7-levelsame")
    panel=p.locator("#twinPanel")
    panel.wait_for()
    assert panel.locator("[data-twtile]").count()==24
    assert panel.locator("[data-twboth]").all_inner_texts()==["4","10","12","40"]
    assert panel.locator("[data-twtile][aria-pressed=true]").count()==1
    for s in (1,3,4,12,40):
        panel.locator(f"[data-twsize='{s}']").first.click()
        assert panel.locator(f"[data-twtile='{s}'][aria-pressed=true]").count()==(2 if s in (4,12,40) else 1)
        assert f"边长为 {s}" in panel.locator("#twRead").inner_text()
    panel.locator("[data-twpage='1'] [data-twtile='83']").focus()
    p.keyboard.press("Enter")
    assert "第二种" in panel.locator("#twRead").inner_text()
    panel.locator("[data-twboth='40']").click()
    assert panel.locator("[data-twsize][aria-pressed=true]").count()==2
    panel.locator("[data-twtab='1']").click()
    assert panel.locator("[data-twbox]").count()==4
    assert panel.locator(".twMain circle").count()==4
    for i in (3,2,1,0):
        panel.locator(f"[data-twbox='{i}']").click()
        assert panel.locator(".twMain .twCut").count()==int(i!=3)
        assert ("穿过" if i!=3 else "没有") in panel.locator("#twRead").inner_text()
        assert panel.locator(".twCross").count()==int(i!=3)
    assert panel.locator(".twMain .twBox").get_attribute("width")=="27"
    visit(p, "text-4.7-levelcut")
    assert panel.locator("[data-twtab='1']").get_attribute("aria-pressed")=="true"


def check_square(p):
    visit(p, "text-4.7-table43")
    panel=p.locator("#squarePanel")
    panel.wait_for()
    assert panel.locator("[data-sqtile]").count()==21
    assert "2892152 / 112³" in panel.locator(".sqRatio").inner_text()
    panel.locator("[data-sqsize='2']").click()
    assert "(63, 50)" in panel.locator(".sqRead").inner_text()
    panel.locator("#sqZoom").click()
    assert panel.locator("[data-sqtile='2'] text").text_content()=="2"
    panel.locator("#sqZoom").click()
    panel.locator("#sqOrder").select_option("31")
    assert panel.locator("#sqCount").inner_text()=="已列 54541 个"
    panel.locator("[data-sqgo='3']").click()
    assert "723975840 / 608³" in panel.locator(".sqRatio").inner_text()
    assert panel.locator("[data-sqtile]").count()==31
    panel.locator("[data-sqgo='1']").click()
    assert panel.locator("#sqIndex").input_value()=="54540"
    panel.locator("#sqIndex").fill("60000")
    panel.locator("#sqIndex").press("Enter")
    assert panel.locator("#sqIndex").input_value()=="54541"
    panel.locator("[data-sqgo='0']").click()
    panel.locator("[data-sqgo='2']").click()
    assert panel.locator("#sqIndex").input_value()=="2"
    panel.locator("[data-sqtab='1']").click()
    assert panel.locator("[data-sqtile]").count()==50
    assert panel.locator(".sqMoved").count()==16
    assert "354067620 / 540³" in panel.locator(".sqRatio").first.inner_text()
    assert "357940068 / 540³" in panel.locator(".sqRatio").last.inner_text()
    panel.locator("[data-sqpage='0'] [data-sqtile='144']").focus()
    p.keyboard.press("Enter")
    assert panel.locator("[data-sqtile='144'][aria-pressed='true']").count()==2
    assert "位置不同" in panel.locator("#sqHead").inner_text()
    panel.locator("[data-sqsize='8']").click()
    assert "位置相同" in panel.locator("#sqHead").inner_text()
    assert all("(399, 359)" in t for t in panel.locator(".sqRead").all_inner_texts())
    panel.locator("[data-sqtab='0']").click()
    assert panel.locator("#sqIndex").input_value()=="2"
    assert panel.evaluate("el=>el.scrollWidth<=el.clientWidth+1")
    visit(p, "text-4.7-squarepair")
    panel.locator("[data-sqpage='1']").wait_for()
    assert panel.locator(".sqMoved").count()==16


def check_all_ten(p):
    visit(p, "text-4.7-levelfourteen")
    panel=p.locator("#allTenPanel")
    panel.wait_for()
    assert panel.locator("[data-atnumber]").count()==14
    assert "247656/" in panel.locator("#atPages").inner_text()
    panel.locator("[data-atfilter='1']").click()
    assert panel.locator("[data-atnumber]").count()==6
    assert panel.locator("[data-atpair]").count()==0
    panel.locator("[data-atstep='-1']").click()
    assert "130 × 79" in panel.locator("#atPages").inner_text()
    panel.locator("[data-atfilter='2']").click()
    assert panel.locator("[data-atnumber]").count()==8
    assert "33 × 32" in panel.locator("#atPages").inner_text()
    panel.locator("[data-atpair]").click()
    assert panel.locator(".atOutline").count()==2
    assert "189206/" in panel.locator("#atPages").inner_text()
    assert "153110/" in panel.locator("#atPages").inner_text()
    panel.locator("[data-atpage='1'] [data-attile='1']").focus()
    p.keyboard.press("Enter")
    assert panel.locator("[data-attile='1'][aria-pressed='true']").count()==2
    assert "(8, 9)" in panel.locator("#atPages").inner_text()
    assert "(24, 9)" in panel.locator("#atPages").inner_text()
    panel.locator("[data-atnumber='11']").click()
    assert "130 × 69" in panel.locator("#atPages").inner_text()
    panel.locator("[data-atpair]").click()
    panel.locator("[data-atside='69']").click()
    assert "单独接上" in panel.locator("#atResult").inner_text()


def check_frames(p):
    visit(p, "text-4.7-framefirst")
    panel=p.locator("#squarePanel")
    panel.wait_for()
    assert panel.locator("#sqCount").inner_text()=="已列 213 个"
    assert panel.locator("[data-sqtile]").count()==26
    assert "209012412 / 1115³" in panel.locator(".sqRatio").first.inner_text()
    panel.locator("[data-sqsize='3']").click()
    assert "(304, 301)" in panel.locator(".sqRead").first.inner_text()
    assert "(301, 304)" in panel.locator(".sqRead").last.inner_text()
    panel.locator("[data-sqmotion='1']").click()
    panel.locator("[data-sqmotion='2']").click()
    panel.locator("[data-sqmotion='3']").click()
    assert "(438, 570)" in panel.locator(".sqRead").last.inner_text()
    assert "1672099296 / 2230³" in panel.locator(".sqRatio").last.inner_text()
    panel.locator("#sqZoom").click()
    assert panel.locator("[data-sqpage='1'] [data-sqtile='3'] text").text_content()=="6"
    panel.locator("#sqZoom").click()
    panel.locator("[data-sqmotion='4']").click()
    assert len(set(panel.locator(".sqRead").all_inner_texts()))==1
    panel.locator("#sqOrder").select_option("17")
    panel.locator("#sqIndex").fill("22658")
    panel.locator("#sqIndex").press("Enter")
    assert "6256 × 3539" in panel.locator("[data-sqpage='0']").inner_text()
    panel.locator("#sqOrder").select_option("18")
    panel.locator("#sqIndex").fill("75170")
    panel.locator("#sqIndex").press("Enter")
    assert panel.locator("#sqCount").inner_text()=="已列 110381 个"
    assert "10925 × 6181" in panel.locator("[data-sqpage='0']").inner_text()
    panel.locator("[data-sqmotion='0']").click()
    panel.locator("[data-sqmotion='2']").click()
    panel.locator("[data-sqpage='1'] [data-sqtile='69']").focus()
    p.keyboard.press("Enter")
    assert "(7800, 2987)" in panel.locator(".sqRead").first.inner_text()
    assert "(2987, 3056)" in panel.locator(".sqRead").last.inner_text()
    panel.locator("[data-sqgo='3']").click()
    assert panel.locator("#sqIndex").input_value()=="110381"
    assert "485860825270 / 11351³" in panel.locator(".sqRatio").first.inner_text()
    assert panel.locator("[data-sqtile]").count()==36
    visit(p, "text-4.7-table42")
    assert "110384" in p.locator(".tileCounts").inner_text()
    assert "110381" in p.locator(".tileCounts").inner_text()
    p.locator(".tileCounts a").click()
    assert p.locator("#sqOrder").input_value()=="18"


def check_inside(p):
    visit(p, "text-4.7-levelcopies")
    panel=p.locator("#insidePanel")
    panel.wait_for()
    assert panel.locator("[data-inside]").count()==26
    assert panel.locator("[data-insize]").count()==13
    for s in [3,5,9,11,14,19,20,24,31,33,36,39,42]:
        panel.locator(f"[data-insize='{s}']").click()
        assert panel.locator(f"[data-inside='{s}'][aria-pressed=true]").count()==2
        assert ("位置相同" if s in (3,36,39) else "位置不同")==panel.locator("#inResults").inner_text()
    panel.locator("[data-inside='24']").first.focus()
    p.keyboard.press("Enter")
    assert "(33, 0)" in panel.locator("#inPlots").inner_text()
    panel.locator("[data-inkind='1']").click()
    assert panel.locator("[data-inside]").count()==18
    assert panel.locator(".inPlain").count()==4
    for i,pt in enumerate(["(60, 56)","(0, 56)","(60, 0)","(0, 0)"]):
        panel.locator(f"[data-inpose='{i}']").click()
        assert pt in panel.locator("#inPlots").inner_text()
        assert panel.locator("rect.inBox").count()==1
    panel.locator("[data-inside='1']").last.focus()
    p.keyboard.press("Space")
    assert panel.locator("[data-insize='1']").get_attribute("aria-pressed")=="true"
    assert panel.locator("#inPlots [aria-pressed=true]").count()==2
    panel.locator("#inHelp a").click()
    p.locator("#bandsPanel").wait_for()
    assert p.locator("#bdY option").count()==2350
    assert p.locator("#bdForm option").count()==217
    p.locator("#bdForm").select_option("216")
    assert "复合" in p.locator("#bdForm :checked").inner_text()
    assert "4 个代表是复合的" in p.locator("#bdHelp").inner_text()
    p.locator("#bdY").select_option("2")
    assert "没有相配" in p.locator("#bdFits").inner_text()
    assert p.locator("rect.bdPad").count()==13
    p.locator("#bdY").select_option("0")
    assert p.locator("rect.bdPad").count()==0
    visit(p, "text-4.7-levelinside")
    p.locator("#inStep:not([hidden])").wait_for()
    assert p.locator("[data-inpose='0']").get_attribute("aria-pressed")=="true"


def check_lattice(p):
    visit(p, "text-4.7-levelinvariant")
    panel=p.locator("#latticePanel")
    panel.wait_for()
    for j,(m,a,levels) in enumerate([(9,6,6),(21,13,11),(13,9,7),(13,8,7)]):
        panel.locator(f"[data-ltmodel='{j}']").click()
        assert panel.locator("[data-ltcell]").count()==m
        assert f"a + b = {a+levels} " in panel.locator("#ltTotals").inner_text()
        for i,qty in enumerate([levels-1,a-1,a+levels-3]):
            panel.locator(f"[data-ltmode='{i}']").click()
            assert panel.locator("[data-ltmark]").count()==qty
        assert panel.locator("[data-ltmark='3']").count()==1
        if j>=2:
            panel.locator("[data-ltcell='11']").focus()
            p.keyboard.press("Enter")
            assert ("两次都未选中" in panel.locator("#ltPick").inner_text())==(j==3)
    panel.locator("[data-ltstep='1']").click()
    assert "边长 14" in panel.locator("#ltArrow").inner_text()
    panel.locator("[data-ltstep='-1']").click()
    assert panel.locator("[data-ltcell='11'][aria-pressed=true]").count()==1
    visit(p, "text-4.7-levelnarrow")
    p.locator("[data-ltmodel='1'][aria-pressed=true]").wait_for()
    assert "m = 21" in p.locator("#ltPlot").inner_text()
    visit(p, "text-4.7-levelcorners")
    p.locator("[data-ltmodel='0'][aria-pressed=true]").wait_for()
    assert "m = 9" in p.locator("#ltPlot").inner_text()


def check_axmatch(p):
    visit(p, "text-4.7-axisseven")
    panel=p.locator("#axmatchPanel")
    panel.wait_for()
    for j,(n,simple,total) in enumerate([(14,744,792),(15,2609,2873)]):
        panel.locator(f"[data-axn='{j}']").click()
        assert panel.locator("#axIndex").input_value()==str(simple+1)
        assert f"余下 {simple} 个" in panel.locator("#axCount").inner_text()
        assert panel.locator("[data-axcell]").count()==n
        assert panel.locator(".axBorder").count()==1
        assert panel.locator(".axInner").count()>=9
        assert panel.locator("[data-axpick]").count()>=4
        panel.locator(f"[data-axpick='{simple+1}']").click()
        assert panel.locator("#axIndex").input_value()==str(simple+2)
        assert panel.locator("#axGrid").evaluate("el=>el.scrollWidth<=el.clientWidth+1")
        panel.locator("[data-axkind='1']").click()
        assert panel.locator(".axBorder").count()==0
        panel.locator("[data-axstep='-1']").click()
        assert panel.locator("#axIndex").input_value()==str(simple)
        panel.locator("[data-axcell]").first.focus()
        p.keyboard.press("Enter")
        panel.locator("[data-axzoom]").click()
        assert panel.locator("[data-axcell][aria-pressed=true]").count()==1
        panel.locator("#axOrder [data-axkind='2']").click()
        panel.locator("#axIndex").fill(str(total+1))
        panel.locator("#axIndex").press("Enter")
        assert panel.locator("#axIndex").input_value()==str(total)
        assert panel.locator(".axBorder").count()==1
        panel.locator("[data-axkind='0']").click()
    visit(p, "text-4.7-axisfifteen")
    p.locator("[data-axn='1'][aria-pressed=true]").wait_for()
    assert "2609" in panel.locator("#axCount").inner_text()


def check_axcross(p):
    visit(p, "text-4.7-axissixteen")
    panel=p.locator("#axmatchPanel")
    panel.locator("[data-axn='2'][aria-pressed=true]").wait_for()
    assert "9016" in panel.locator("#axCount").inner_text()
    assert "1256" in panel.locator("#axCount").inner_text()
    assert "排除 3 种" in panel.locator("#axCount").inner_text()
    assert panel.locator("#axIndex").input_value()=="9017"
    for idx,count,compound in [(5299,2,False),(9417,32,True),(10272,None,True)]:
        panel.locator("#axIndex").fill(str(idx))
        panel.locator("#axIndex").press("Enter")
        assert panel.locator(".axBorder").count()==int(compound)
        assert panel.locator("[data-axcell]").count()==16
        if count:
            assert panel.locator("[data-axpick]").count()==count
        assert panel.locator("#axGrid").evaluate("el=>el.scrollWidth<=el.clientWidth+1")
    visit(p, "text-4.7-axisoverlap")
    panel=p.locator("#axcrossPanel")
    panel.wait_for()
    for j,cell in enumerate(["(121, 53)","(35, 37)","(83, 41)"]):
        panel.locator(f"[data-aomode='{j}']").click()
        assert cell in panel.locator("#aoBoards").inner_text()
        assert panel.locator(".aoHit").count()==1
        assert panel.locator("[data-aocell]").count()==16
        panel.locator("[data-aoonly]").click()
        assert panel.locator("[data-aocell]").count()==2
        panel.locator("[data-aozoom]").click()
        assert panel.locator(".aoHit").is_visible()
        if j==0:
            assert "1 × 1 = 1" in panel.locator("#aoBoards").inner_text()
            pass
        panel.locator("[data-aoreset]").click()
        assert panel.locator("[data-aocell]").count()==16
    panel.locator("[data-aomode='0']").click()
    panel.locator("[data-aosize='156']").click()
    panel.locator("[data-aosize='67']").click()
    assert panel.locator(".aoHit").count()==0
    assert "没有公共内点" in panel.locator("#aoReadout").inner_text()
    panel.locator("[data-aocell='1']").focus()
    p.keyboard.press("Enter")
    assert panel.locator("[data-aosize='1'][aria-pressed=true]").count()==1
    visit(p, "text-4.7-axistwins")
    panel.locator("[data-aomode='3'][aria-pressed=true]").wait_for()
    assert panel.locator("[data-aocell]").count()==32
    assert "坐标数之和 19" in panel.locator("#aoBoards").inner_text()
    assert "坐标数之和 18" in panel.locator("#aoBoards").inner_text()
    assert "纵坐标不同" in panel.locator("#aoReadout").inner_text()
    pass
    panel.locator("[data-aosize='254']").click()
    assert "位置相同" in panel.locator("#aoReadout").inner_text()
    panel.locator("[data-aocell='17']").last.click()
    assert "(274, 61)" in panel.locator("#aoBoards").inner_text()
    assert "(274, 254)" in panel.locator("#aoBoards").inner_text()
