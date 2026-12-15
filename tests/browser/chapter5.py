from .common import visit


def check_matching(p):
    visit(p, "text-5.1-figure53")
    p.wait_for_selector("#matchFig")
    assert "违反" in p.locator("#matchCaption").inner_text()
    for figure in range(4):
        p.select_option("#matchFig", str(figure))
        p.locator("[data-mode='0']").click()
        assert p.evaluate("""() => {
          const d=db.matching.hall[+$("matchFig").value],get=s=>[...$("matchPlot").querySelectorAll(s)];
          for(let i=0;i<32;i++){
            const ix=x=>!!(i&(1<<x));
            get("[data-x]").forEach(n=>{
              if((n.getAttribute("aria-pressed")==="true")!==ix(+n.dataset.x))
                $("matchPlot").querySelector('[data-x="'+n.dataset.x+'"]').dispatchEvent(new MouseEvent("click",{bubbles:true}));
            });
            const N=new Set(d.edges.filter(([x])=>ix(x)).map(e=>e[1]));
            if(get(".neighbor").length!==N.size||get(".near").length!==d.edges.filter(e=>ix(e[0])).length)throw Error("neighbors");
            if($("matchInfo").classList.contains("fail")!==(get(".selected").length>N.size))throw Error("inequality");
          }
          return true;
        }""")
        p.locator("#matchModes [data-mode='2']").click()
        p.locator("#matchTools [data-op=start]").click()
        assert p.locator("#matchPlot .selected").count() == [4, 5, 5, 4][figure]
        p.locator("#matchModes [data-mode='1']").click()
        assert p.locator("#matchPlot .picked").count() == [4, 5, 15, 4][figure]
    visit(p, "text-5.1-figure55")
    assert "3 > |S| = 1" in p.locator("#matchInfo").inner_text()
    for i in range(16):
        p.locator('[data-remove="' + str(i) + '"]').press("Enter")
    assert p.locator("#matchPlot .erased").count() == 15
    p.locator("#matchModes [data-op=none]").click()
    assert p.locator("#matchPlot .erased").count() == 0
    visit(p, "text-5.1-figure56")
    for i in range(5):
        p.locator("#matchTools button").nth(i).click()
        assert p.locator("#matchPlot .picked").count() == 3
        assert p.locator("#matchPlot g[data-round][aria-pressed=true]").count() == 4
    p.locator("#matchModes button").first.click()
    assert p.locator("#matchInfo div").count() == 5


def check_tutte(p):
    visit(p, "ex-5.1.1")
    p.wait_for_selector("#dominoSolve")
    for index, k in enumerate([6, 30, 30]):
        p.select_option("#dominoBoard", str(index))
        p.locator("#dominoGrid").click()
        p.locator("#dominoPlot [data-cell]").first.click()
        p.keyboard.press("ArrowRight")
        p.keyboard.press("Enter")
        assert p.locator("#dominoPlot .placed").count() == 2
        p.locator("#dominoNet").click()
        assert p.locator("#dominoPlot .linked").count() == 1
        p.locator("#dominoPlot .placed").first.click()
        assert p.locator("#dominoPlot .placed").count() == 0
        p.locator("#dominoSolve").click()
        assert p.locator("#dominoPlot .linked").count() == k
        assert p.locator("#dominoPlot .last").count() == 2
        assert "还剩 2 格" in p.locator("#dominoCount").inner_text()

        p.locator("#dominoGrid").click()
        assert p.locator("#dominoPlot .bone").count() == k

        p.locator("#dominoClear").click()
        assert p.locator("#dominoPlot .linked").count() == 0


def check_tiles_and_factors(p):
    visit(p, "problem-5.1.3")
    assert p.input_value("#dominoBoard") == "1"
    visit(p, "text-5.1-figure57")
    p.wait_for_selector("#matchFig")
    for fig in range(6, 9):
        p.select_option("#matchFig", str(fig))
        assert ("极小点覆盖" if fig == 6 else "最小点覆盖") in p.locator(
            "#matchInfo"
        ).inner_text()

        p.locator("#matchPlot g.selected").first.click()
        assert p.locator("#matchPlot .gone").count() > 0
        p.locator("#matchTools [data-op='none']").click()
        assert p.locator("#matchPlot .gone").count() == (5 if fig == 8 else 9)
        p.locator("#matchModes [data-mode='1']").click()
        assert p.locator("#matchPlot .picked").count() == (2 if fig == 8 else 3)
    visit(p, "problem-5.1.11")
    p.wait_for_selector("#matchTools [data-first]")
    assert p.input_value("#matchFig") == "9"
    common = set()
    for i in range(6):
        p.locator(f"#matchTools [data-first='{i}']").click()
        for j in range(i + 1, 6):
            p.locator(f"#matchTools [data-second='{j}']").click()
            for key, k in [("picked", 4), ("other", 4), ("common", 1)]:
                assert p.locator(f"#matchPlot .{key}").count() == k
            common.add(p.locator("#matchInfo b").inner_text())
    assert len(common) == 15
    visit(p, "text-5.1-three")
    p.wait_for_selector("#matchTools [data-order]")
    assert p.input_value("#matchFig") == "10"
    for mode, paths in [(0, 36), (1, 9), (2, 12), (3, 12)]:
        p.locator(f"#matchModes [data-mode='{mode}']").click()
        assert p.locator("#matchPlot path").count() == paths
        assert p.locator("#matchPlot .picked").count() == max(0, (mode - 1) * 3)
    result = p.evaluate("""() => {
      const combinations=new Set();
      for(let i=0;i<6;i++){
        document.querySelector('#matchTools [data-order="'+i+'"]').click();
        for(let n=0;n<27;n++){
          for(let j=0;j<3;j++)document.querySelector('#matchPlot [data-choose="'+(3*j+Math.floor(n/3**j)%3)+'"]').dispatchEvent(new MouseEvent("click",{bubbles:true}));
          const paths=[...document.querySelectorAll('#matchPlot path.picked')].map(p=>p.getAttribute('d'));
          if(paths.length!==6)throw Error(paths.join(" "));
          combinations.add(paths.join(' '));
        }
      }
      return combinations.size;
    }""")
    assert result == 162
    p.locator("#matchTools [data-op='start']").click()
    assert (
        p.locator("#matchTools [data-order='0']").get_attribute("aria-pressed")
        == "true"
    )
    p.locator("#matchPlot [data-choose='0']").press("Enter")
    assert (
        p.locator("#matchPlot [data-choose='0']").get_attribute("aria-pressed")
        == "true"
    )


def check_independence(p):
    visit(p, "text-5.2-figure59")
    assert p.locator("#matchFig").input_value() == "11"
    p.locator('#matchTools [data-preset="1"]').click()
    assert "最大独立集" in p.locator("#matchInfo").inner_text()
    p.locator('#matchModes [data-mode="1"]').click()
    assert "最小点覆盖" in p.locator("#matchInfo").inner_text()
    p.locator('#matchPlot [data-vertex="2"]').press("Space")
    assert "未覆盖的边" in p.locator("#matchInfo").inner_text()
    p.locator('#matchModes [data-mode="0"]').click()
    p.locator('#matchTools [data-op="none"]').click()
    assert "空集" in p.locator("#matchInfo").inner_text()
    p.locator("#matchFig").select_option("12")
    for j in (1, 2):
        p.locator(f'#matchModes [data-finish="{j}"]').click()
        assert "最小边覆盖" in p.locator("#matchInfo").inner_text()
    p.locator('#matchPlot [data-link="6"]').press("Enter")
    assert "未覆盖的顶点" in p.locator("#matchInfo").inner_text()
    p.locator("#matchFig").select_option("13")
    p.locator('#matchModes [data-mode="1"]').click()
    for i in range(6):
        p.locator(f'#matchTools [data-round="{i}"]').click()
        assert p.locator("#matchPlot path.gone").count() == 2
        assert p.locator("#matchPlot path.added").count() == 4
    p.locator('#matchModes [data-mode="2"]').click()
    assert "11" in p.locator("#matchInfo").inner_text()
    visit(p, "problem-5.2.8")
    assert "未能到达的集外顶点　{3}" in p.locator("#matchInfo").text_content()
    p.locator('#matchTools [data-round="2"]').click()
    assert "未能到达的集外顶点　{1}" in p.locator("#matchInfo").text_content()
    p.locator('#matchModes [data-mode="1"]').click()
    assert "均可到达" in p.locator("#matchInfo").text_content()
    p.locator('#matchPlot [data-vertex="1"]').press("Space")
    assert "不独立" in p.locator("#matchInfo").text_content()
    p.locator('#matchTools [data-op="start"]').click()
    assert "均可到达" in p.locator("#matchInfo").text_content()
    visit(p, "text-5.2-square")
    assert p.locator("#matchPlot .selected").count() == 4
    assert "已控制全部" in p.locator("#matchInfo").text_content()
    p.locator('#matchPlot [data-vertex="0"]').press("Enter")
    assert "未控制的顶点" in p.locator("#matchInfo").text_content()
    assert p.locator("#matchPlot .neighbor").count() > 0
    p.locator('#matchModes [data-op="none"]').click()
    assert p.locator("#matchPlot .neighbor").count() == 16
    p.locator('#matchModes [data-op="start"]').click()
    assert p.locator("#matchPlot .neighbor").count() == 0


def check_alternating_paths(p):
    visit(p, "text-5.3-figure513")
    assert p.locator("#matchFig").input_value() == "16"
    p.locator('#matchModes [data-mode="1"]').click()
    assert "x₃, y₁" in p.locator("#matchInfo").inner_text()
    assert p.locator("#matchPlot .medge").count() == 7
    p.locator('#matchModes [data-mode="2"]').click()
    assert "x₅ — y₄ — x₂ — y₂" in p.locator("#matchInfo").inner_text()
    p.locator('#matchTools [data-mode="3"]').click()
    assert p.locator("#matchPlot .medge.picked").count() == 5
    visit(p, "problem-5.3.6")
    assert p.locator("#matchFig").input_value() == "17"
    boards = set()
    for k in range(4):
        p.locator(f'#matchModes [data-latin="{k}"]').click()
        boards.add(p.locator(".latin").inner_text())
        assert "各一次" in p.locator("#matchInfo").inner_text()
    assert len(boards) == 4
    pair = p.locator('.latin [data-row="4"][data-pair="2"]')
    pair.click()
    assert p.locator(".latin .duplicate").count() == 4
    assert p.locator("#matchInfo.fail").count() == 1
    assert pair.evaluate("el=>el===document.activeElement")
    pair.press("Enter")
    assert p.locator(".latin .duplicate").count() == 0


def check_hungarian(p):
    visit(p, "ex-5.3.1")
    assert p.locator("#matchFig").input_value() == "18"
    for j, expected in enumerate(
        ["最小点覆盖", "完备匹配", "完备匹配", "没有完备匹配", "最大匹配"]
    ):
        if j < 4:
            p.select_option("#matchFig", value=str(18 + j))
        else:
            p.locator('#matchModes [data-search="1"]').click()
        n = 0
        bnext = p.locator('#matchTools [data-move="next"]')
        while bnext.is_enabled():
            if j == 0 and n == 1:
                assert "x₁ — y₂ — x₂ — y₁" in p.locator("#matchInfo").inner_text()

            bnext.click()
            n += 1
            assert n < 30
        assert expected in p.locator("#matchInfo").inner_text()
        assert ("匹配边数 " + str([4, 5, 5, 4, 5][j])) in p.locator(
            "#matchInfo"
        ).inner_text()
        if j == 4:
            assert "y₃" in p.locator("#matchInfo").inner_text()

        p.locator('#matchTools [data-move="back"]').click()
        assert bnext.is_enabled()
        p.locator('#matchTools [data-move="reset"]').click()
        assert not p.locator('#matchTools [data-move="back"]').is_enabled()


def check_assignments(p):
    visit(p, "ex-5.4.1")
    assert p.locator("#assignBoard td.tight").count() == 12
    visit(p, "ex-5.4.2")
    assert "α = 1" in p.locator("#assignInfo").inner_text()
    p.click('#assignTools [data-go="next"]')
    assert p.locator("#assignBoard td.tight").count() == 15
    for i, (mx, mn) in enumerate(
        [(14, 4), (35, 18), (19, 5), (20, 5), (47, 30), (35, 0)]
    ):
        p.select_option("#assignCase", value=str(i))
        for g, value in enumerate([mx, mn]):
            p.click('#assignTabs [data-view="0"]')
            p.click(f'#assignGoal [data-goal="{g}"]')
            nxt = p.locator('#assignTools [data-go="next"]')
            while nxt.is_enabled():
                nxt.click()
            assert p.locator("#assignBoard td.tight.chosen").count() == 5
            assert p.locator("#assignInfo").inner_text().strip().endswith(str(value))
            p.click('#assignTabs [data-view="1"]')
            assert (
                p.locator("#assignTools [data-option]").count()
                == ([10, 10, 3, 1, 1, 10], [2, 1, 2, 4, 10, 2])[g][i]
            )
    visit(p, "problem-5.4.5")
    assert "12" in p.locator("#assignInfo").inner_text()
    p.click('#assignBoard [data-swap="1"]')
    assert "11" in p.locator("#assignInfo").inner_text()
    p.click('#assignTools [data-custom="main"]')
    assert "12" in p.locator("#assignInfo").inner_text()
    p.click('#assignTools [data-custom="swap"]')
    assert "11" in p.locator("#assignInfo").inner_text()


def check_processing_and_pairing(p):
    visit(p, "ex-5.4.4")
    p.wait_for_selector("#pairSelect")
    assert p.locator("#assignGraph .in").count() == 5
    assert "1 + 1 + 1 + 1 + 1 = 5" in p.locator("#assignInfo").inner_text()
    assert "720" in p.locator("#assignTools").inner_text()
    p.click('[data-example="0"]')
    assert "13 分钟" in p.locator("#assignInfo").inner_text()
    p.click('[data-job="1"]')
    p.click('[data-job="3"]')
    assert "21 分钟" in p.locator("#assignInfo").inner_text()
    p.click('[data-mode="1"]')
    assert "32" in p.locator("#assignTools").inner_text()
    p.select_option("#pairSelect", value="1")
    assert "5 分钟" in p.locator("#assignInfo").inner_text()
    assert p.locator("#jobRoute button").all_text_contents() == [
        "J₃",
        "J₁",
        "J₅",
        "J₂",
        "J₆",
        "J₄",
    ]
    p.select_option("#pairSelect", value="2")
    assert "3 分钟" in p.locator("#assignInfo").inner_text()
    p.click('[data-mode="1"]')
    assert "4 分钟" in p.locator("#assignInfo").inner_text()
    visit(p, "text-5.4-figure519a")
    assert "有向圈" in p.locator("#assignInfo").inner_text()
    assert p.locator("#assignGraph .exception").count() == 2
    visit(p, "text-5.4-figure519b")
    assert p.locator("#assignBoard td.tight").count() == 7
    p.click('[data-label="1"]')
    assert p.locator("#assignBoard td.tight").count() == 8
    p.click('[data-option="3"]')
    assert "8" in p.locator("#assignInfo").inner_text()
    visit(p, "text-5.4-figure520")
    assert p.locator("#jobRoute button").count() == 2
    p.click('[data-rule="1"]')
    assert p.locator("#jobRoute button").count() == 4
    p.click('[data-block="3"]')
    assert "另一方无差别" in p.locator("#assignInfo").inner_text()
    p.click('[data-preset="1"]')
    p.click('[data-rule="0"]')
    assert p.locator("#jobRoute button").count() == 0
    p.select_option("#pairSelect", value="1")
    assert "/ 8" in p.locator("#assignTools").inner_text()
    p.select_option("#pairSelect", value="3")
    for i in range(9):
        p.locator("#assignTools button").last.click()
    assert "弱稳定" in p.locator("#assignInfo").inner_text()
    assert p.locator("#assignBoard td.chosen").count() == 5


def check_salesman(p):
    visit(p, "thm-5.5.2")
    p.wait_for_function(
        "location.hash === '#thm-5.5.2' && document.title.includes('Christofides')"
    )
    assert "1≤L₀/L<3/2" in p.locator("body").inner_text()
    visit(p, "ex-5.5")
    p.wait_for_selector("#salesMatrix")

    def report():
        return p.locator("#salesReport").inner_text()

    def stage(k):
        p.select_option("#salesStage", value=str(k))

    def example(k):
        p.select_option("#salesExample", value=str(k))

    assert "13" in report() and "12" in report()
    p.click('[data-matrix="9"]')
    assert "3" in report() and "x₂" in report()
    p.click('[data-print="1"]')
    assert p.locator('[data-matrix="9"]').inner_text() == "4"
    p.click('[data-print="0"]')
    assert p.locator('[data-matrix="9"]').inner_text() == "3"
    stage(3)
    assert p.locator("#salesDrawing .ring").count() == 4
    assert p.locator("#salesDrawing path.added").count() == 2
    stage(4)
    p.click('[data-leg="6"]')
    assert "累计 12" in report()
    stage(7)
    p.click('[data-opt="1"]')
    assert "共 6 个" in p.locator("#salesActions").inner_text()
    example(1)
    stage(6)
    p.click('[data-leg="7"]')
    assert "累计 14" in report()
    stage(9)
    assert p.locator("[data-hint]").is_disabled() and "13" in report()
    example(2)
    stage(5)
    assert "193" in report()
    p.click('[data-choice="1"]')
    assert "192" in report()
    stage(8)
    for i, c in enumerate([237, 210, 193, 192]):
        p.click(f'[data-at="{i}"]')
        assert str(c) in report()

    stage(9)
    for a, cutEnd, t in [(0, 3, 210), (3, 5, 193), (1, 5, 192)]:
        p.click(f'[data-cut="{a}"]')
        p.click(f'[data-cut="{cutEnd}"]')
        assert str(t) in report()
        p.click("[data-apply]")
        assert str(t) in report()
    assert p.locator("[data-hint]").is_disabled()
