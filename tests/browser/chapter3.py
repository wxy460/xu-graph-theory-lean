from .common import visit


def check_embeddings(p):
    for anchor, decl in [
        ("thm-3.1.1", "UGraph.sphere_iff_plane"),
        ("thm-3.1.3", "Representation.euler"),
        ("text-3.1-log", "Representation.faceBasis"),
        ("eq-3.1.3", "Representation.tree_face_upper"),
        ("cor-3.1.3.1", "Representation.euler_components"),
    ]:
        visit(p, anchor)
        p.wait_for_function(
            "(s)=>document.querySelector('main').textContent.includes(s)", arg=decl
        )

    for anchor, decl in [
        ("thm-3.1.2", "Representation.face_handshake"),
        ("problem-3.1.7", "UGraph.petersen_nonplanar"),
        ("problem-3.1.16", "Representation.curvature_sum"),
        ("cor-3.1.3.4", "nonplanar_biclique_three"),
        ("text-3.1-figure33", "Figure33.closed_walks"),
    ]:
        visit(p, anchor)
        p.wait_for_function(
            "(s)=>document.querySelector('main').textContent.includes(s)", arg=decl
        )

    m = p.locator("#facePanel")
    m.wait_for()
    for i, d in enumerate([9, 1, 6, 3, 2, 3]):
        m.locator(f'[data-face="{i}"]').click()
        assert m.locator("[data-step]").count() == d
        assert (
            m.locator("[data-count]").evaluate_all(
                "es=>es.reduce((s,e)=>s+Number(e.dataset.count),0)"
            )
            == d
        )
        m.locator("[data-step]").last.click()
        assert m.locator("#faceNext").is_disabled()
    for anchor, decl in [
        ("thm-3.1.4", "UGraph.maximal_planar_iff"),
        ("problem-3.1.3", "UGraph.triangulates_iff"),
    ]:
        visit(p, anchor)
        p.wait_for_function(
            "(s)=>document.querySelector('main').textContent.includes(s)", arg=decl
        )

    for anchor, keys in [
        ("problem-3.1.11", ["left", "right"]),
        ("problem-3.1.8", ["primal", "otherLayer"]),
    ]:
        visit(p, anchor)
        for key in keys:
            p.locator(f'[data-mode="{key}"]').click()
            if key in ("left", "right"):
                p.locator('[data-source="1"]').click()
                p.locator('[data-source="0"]').click()
            p.locator('#gridPlot [data-v="2"]').press("Enter")
            assert (
                p.locator("#gridPlot .neighbor").count()
                == p.locator("#gridPlot path.on").count()
                > 0
            )

    visit(p, "problem-3.1.18")
    for k, c in zip(["k5", "k6", "k33", "k44", "k223"], [1, 3, 1, 4, 2]):
        p.locator(f'[data-mode="{k}"]').click()
        assert p.locator("[data-mark]").count() == c
        p.locator("[data-hit]").last.click()
        assert p.locator("#gridPlot path.on").count() == 2

    visit(p, "problem-3.1.17")
    for n in (8, 9, 10):
        p.locator(f'[data-order="{n}"]').click()
        total = 0
        for key in (
            ["first10", "second10"] if n == 8 else ["first10", "second10", "fan"]
        ):
            p.locator(f'[data-mode="{key}"]').click()
            total += p.locator("#gridPlot path").count()
        assert total == n * (n - 1) // 2

    for anchor, decl in [
        ("thm-3.1.6", "Representation.grinberg"),
        ("problem-3.1.2", "Representation.inside_outside"),
        ("ex-3.1.3", "Grid.tutte_nonhamiltonian"),
        ("text-3.1-figure313", "Grid.prism_counter"),
    ]:
        visit(p, anchor)
        p.wait_for_function(
            "(s)=>document.querySelector('main').textContent.includes(s)", arg=decl
        )

    for anchor, items in [
        ("text-3.1-tait", [("tutte", 25), ("grinberg", 25), ("prism", 21)]),
        ("ex-3.1.2", [("fragment", 8), ("augmented", 9)]),
    ]:
        visit(p, anchor)
        for k, c in items:
            p.locator(f'#gridPanel [data-mode="{k}"]').click()
            assert p.locator("#gridPanel [data-face]").count() == c
            for j in p.locator("#rimDegree option").evaluate_all(
                "opts=>opts.map(o=>o.value)"
            ):
                p.locator("#rimDegree").select_option(j)
                assert p.locator("#gridPanel [data-edge].on").count() == int(j)

    for anchor, decl in [
        ("problem-3.1.1", "UGraph.planar_iff_components"),
        ("problem-3.1.14", "UGraph.minimal_complete_five"),
        ("problem-3.2.1", "UGraph.planar_small"),
    ]:
        visit(p, anchor)
        p.wait_for_function(
            "(s)=>document.querySelector('main').textContent.includes(s)", arg=decl
        )


def check_duality(p):
    visit(p, "text-3.2-figure315")
    p.wait_for_selector("#splitWay")
    assert p.locator("#splitPlots [data-extra]").count() == 2
    assert p.locator("#splitPlots [data-route]").count() == 18
    for i, length in enumerate([1, 1, 1, 1, 2, 2, 1, 2, 2]):
        p.select_option("#splitWay", value=str(i))
        assert p.locator("#splitPlots [aria-pressed=true]").count() == 2
        assert p.locator("#splitPlots .mark").count() == (length + 1) * 2
        assert p.locator("#splitStat").inner_text().endswith("路长 " + str(length))
    p.uncheck("#splitRemoved")
    assert p.locator("#splitPlots [data-extra]:visible").count() == 0
    p.check("#splitRemoved")
    p.locator("#splitPlots [data-route='4']").first.focus()
    p.keyboard.press("Enter")
    assert p.locator("#splitWay").input_value() == "4"
    visit(p, "text-3.2-figure316")
    p.wait_for_selector("#branchPanel")
    assert p.locator("#branchPlot .ring").count() == 9
    assert p.locator("#branchPlot .segment").count() == 17
    for i, (n, m) in enumerate([(5, 6), (7, 7), (4, 5), (1, 2)], 1):
        p.locator(f"#branchPanel [data-show='{i}']").click()
        assert p.locator("#branchPlot .unit[aria-pressed=true] .segment").count() == n
        assert p.locator("#branchPlot .mark").count() == m
    p.locator("#branchPlot [data-branch='3']").focus()
    p.keyboard.press("Enter")
    assert "x₄, x₆, x₇, x₉" in p.locator("#branchStat").inner_text()
    assert p.evaluate("document.body.scrollWidth<=window.innerWidth")
    visit(p, "text-3.2-figure319")
    p.wait_for_selector("#branchPanel [data-show='0'][aria-pressed='true']")
    for i, (n, e) in enumerate([(7, 8), (7, 8), (6, 4), (5, 4)]):
        p.locator(f"#branchPanel [data-show='{i}']").click()
        assert p.locator("#branchPlot .branchDot").count() == n
        assert p.locator("#branchPlot path").count() == e
        assert p.locator("#branchPlot .remove").count() == (3 if i == 1 else 0)
    assert p.evaluate("document.body.scrollWidth<=window.innerWidth")
    visit(p, "text-3.2-diamond")
    p.wait_for_selector("#diamondPanel")
    assert [
        d.locator("path.selected").count() for d in p.locator("#diamondPlot svg").all()
    ] == [4, 3]
    assert p.locator("#diamondPlot .mark").count() == 7
    p.locator("#diamondPanel [data-mode='1']").focus()
    p.keyboard.press("Enter")
    assert p.locator("#diamondPlot .mark").count() == 8
    assert len(set(p.locator("#diamondPlot span").all_text_contents())) == 1
    p.locator("#diamondPanel [data-mode='0']").click()
    assert p.locator("#diamondPlot .mark").count() == 7
    assert p.evaluate("document.body.scrollWidth<=window.innerWidth")
    visit(p, "problem-3.2.7")
    p.wait_for_selector("#diamondPanel")
    visit(p, "thm-3.2.4")
    p.wait_for_function(
        "()=>document.querySelector('main').textContent.includes('UGraph.chartrand_harary')"
    )
    visit(p, "thm-3.2.2")
    p.wait_for_selector("#basesPanel")
    assert p.locator("#baseRows .on").count() == 3
    for j, counts in enumerate([[2, 1, 1, 3, 1, 2], [2, 2, 2, 1, 1, 1]]):
        p.locator(f"#basesPanel [data-tree='{j}']").click()
        for e, t in enumerate(counts):
            p.select_option("#basePick", str(e))
            assert p.locator("#baseRows .on").count() == t
            assert p.locator("#baseRows strong").count() == t
    p.locator("#basePlot [data-edge='3']").focus()
    p.keyboard.press("Enter")
    assert p.locator("#basePick").input_value() == "3"
    assert p.evaluate("document.body.scrollWidth<=window.innerWidth")
    visit(p, "problem-3.2.8")
    p.wait_for_selector("#sixPanel")
    assert [s.locator("path").count() for s in p.locator("#sixPlots svg").all()] == [
        8,
        7,
    ]
    for k in range(6):
        p.locator(f"#sixPanel [data-pick='{k}']").click()
        assert p.locator("#sixPlots .selected").count() == 5
        assert sorted(p.locator("#sixPlots .adjacent text").all_text_contents()) == [
            str(v) for v in range(6) if v != k
        ]
    p.locator("#sixPlots [data-pt='1']").last.focus()
    p.keyboard.press("Space")
    assert (
        p.locator("#sixPanel [data-pick='1']").get_attribute("aria-pressed") == "true"
    )
    assert p.evaluate("document.body.scrollWidth<=window.innerWidth")


def check_minors(p):
    visit(p, "thm-3.3.1")
    p.wait_for_function(
        "()=>document.querySelector('main').textContent.includes('Representation.bond_cycle')"
    )
    visit(p, "text-3.3-four")
    p.wait_for_selector("#dualPanel")
    assert p.locator("#dualPick").input_value() == "4"
    rows = set()
    for i in range(14):
        p.click("#dualNext")
        edge = lambda j: tuple(
            t.get_attribute("data-edge")
            for t in p.locator("#dualPair svg")
            .nth(j)
            .locator("[aria-pressed=true]")
            .all()
        )
        assert edge(0) == edge(1)
        rows.add(edge(0))
    assert len(rows) == 14
    visit(p, "text-3.3-figure323")
    p.wait_for_selector("#dualPanel [data-mode='1']")
    p.click("#dualPanel [data-mode='1']")
    assert "面度为 4" in p.inner_text("#dualNote")
    visit(p, "problem-3.3.7")
    p.wait_for_selector("#wheelOrder")
    p.select_option("#wheelOrder", "12")
    p.select_option("#dualPick", "10")
    assert (
        p.locator("#dualPair svg")
        .last.locator("[aria-pressed=true]")
        .get_attribute("data-edge")
        == "11"
    )
    visit(p, "problem-3.3.4")
    p.wait_for_function(
        "()=>document.querySelector('main').textContent.includes('Representation.double_iff')"
    )


def check_five_ports(p):
    visit(p, "text-3.2-split5")
    p.wait_for_selector("#portsPanel")
    for i in range(3):
        p.select_option("#portsPick", str(i))
        for k in range(2):
            assert p.locator("#portsPlots .kept").count() == 18
            assert p.locator("#portsPlots .dropped").count() == (2 if k == 0 else 0)
            assert p.locator("#portsPlots .mark").count() == 6
            assert p.evaluate("document.body.scrollWidth<=window.innerWidth")
            p.click("#portsToggle")
    for item, decl in [
        ("thm-3.2.1", "UGraph.kuratowski"),
        ("thm-3.2.2", "UGraph.mac_lane"),
        ("thm-3.2.3", "UGraph.wagner"),
        ("thm-3.3.3", "UGraph.whitney_planarity"),
    ]:
        visit(p, item)
        p.wait_for_function(
            "(s)=>document.querySelector('main').textContent.includes(s)", arg=decl
        )
    visit(p, "problem-3.2.10")
    p.wait_for_selector("#prismPanel")
    assert p.locator("#permPick option:checked").text_content().split() == list("03142")
    assert p.locator("#permPlots .cluster").count() == 6
    assert p.locator("#permPlots .minorEdge").count() == 9
    p.click('#permExamples [data-key="12340"]')
    assert p.locator("#permState b").text_content() == "平面图"
    p.click('#permExamples [data-key="04321"]')
    assert p.locator("#permState b").text_content() == "平面图"
    p.click("#permPrev")
    p.click("#permNext")
    assert p.locator("#permPick option:checked").text_content().split() == list("04321")
    p.locator('[data-rim="3"]').press("Enter")
    assert p.locator("#permSide").input_value() == "3"
    assert p.evaluate(r"""()=>{
      let count=0,ok=0;
      const pick=document.getElementById("permPick"), side=document.getElementById("permSide");
      for(let option of pick.options){
        pick.value=option.value;pick.onchange();
        const a=option.textContent.split(/\s+/).map(Number);
        const expected=a.map((u,i)=>[2,3].includes(Math.abs(u-a[(i+1)%5])));
        if(!expected.some(Boolean))ok++;
        if((document.querySelector("#permState b").textContent==="非平面图")!==expected.some(Boolean))return false;
        for(let i=0;i<5;i++){
          side.value=String(i);side.onchange();
          const svg=document.querySelectorAll("#permPlots svg");
          if(svg.length!==2||svg[0].querySelectorAll(".ball").length!==10||
             svg[0].querySelectorAll(".strand").length!==15||svg[0].querySelectorAll(".heavy").length!==4)return false;
          if(expected[i]){
            const sets=[...svg[1].querySelectorAll(".cluster text")].map(q=>q.textContent.trim().split(/\s+/).map(
                v=>parseInt(v)+(v.endsWith("′")?5:0)));
            if(sets.length!==6||new Set(sets.flat()).size!==10||svg[1].querySelectorAll(".minorEdge").length!==9)return false;
            const adj=(x,y)=>x<5&&y>=5?a[x]===y-5:x>=5&&y<5?a[y]===x-5:[1,4].includes(Math.abs(x-y));
            for(let s of sets)if(s.some((x,i)=>i&&!adj(s[i-1],x))&&s.some(x=>s.length>1&&!s.some(y=>adj(x,y))))return false;
            for(let s of sets.slice(0,3))for(let t of sets.slice(3))
              if(!s.some(x=>t.some(y=>adj(x,y))))return false;
          }else if(svg[1].querySelectorAll(".ball").length!==4)return false;
          count++;
        }
      }
      return count===600&&ok===10&&document.body.scrollWidth<=window.innerWidth
    }""")


def check_polyhedra(p):
    visit(p, "thm-3.4.2")
    p.wait_for_selector("#solidPlots .markedVertex")
    assert p.locator("#solidChoice").input_value() == "dodecahedron"
    before = p.locator("#solidXYZ").inner_html()
    p.locator("#solidXYZ").focus()
    p.keyboard.press("ArrowRight")
    assert p.locator("#solidXYZ").inner_html() != before
    assert p.evaluate("""()=>{
      const el=id=>document.getElementById(id),pick=el("solidChoice"),sel=el("solidFace");
      const flag=()=>[+document.querySelector("#solidFlat [data-corner][aria-pressed=true]").dataset.corner,
        +document.querySelector("#solidFlat [data-rod][aria-pressed=true]").dataset.rod,+sel.value];
      let checked=0;
      for(const option of pick.options){
        pick.value=option.value;pick.onchange();
        const g=JSON.parse(document.getElementById("data").textContent).grids[pick.value==="stretched"?"tetrahedron":pick.value];
        if(sel.length!==g.rims.length || document.querySelectorAll("#solidFlat .corner").length!==g.points.length)return false;
        const valid=()=>{
          const [v,e,f]=flag();
          return g.edges[e].includes(v)&&g.rims[f].some(([i])=>i===e)
            && el("solidXYZ").querySelector(".pinNumber").textContent===String(v)
            && el("solidXYZ").querySelectorAll("path.rim").length===g.rims[f].length
            && !el("solidPlots").innerHTML.match(/NaN|undefined|Infinity/);
        };
        for(let j=0;j<sel.length;j++){
          sel.value=String(j);sel.onchange();el("lookAt").click();
          if(!valid()||!el("solidXYZ").querySelector('[data-plane="'+j+'"]'))return false;
          for(const [i,id] of ["changeV","changeE","changeF"].entries()){
            const x=flag();el(id).click();
            if(!valid()||flag().some((u,k)=>(u===x[k])===(i===k)))return false;
            el(id).click();if(String(x)!==String(flag()))return false;
          }
          checked++;
        }
        for(let v=0;v<g.points.length;v++){el("flatV"+v).onclick();if(!valid()||flag()[0]!==v)return false}
        for(let e=0;e<g.edges.length;e++){el("flatE"+e).onclick();if(!valid()||flag()[1]!==e)return false}
      }
      pick.value="dodecahedron";pick.onchange();
      return checked===54&&document.body.scrollWidth<=window.innerWidth;
    }""")


def check_dmp(p):
    visit(p, "ex-3.5.1")
    p.wait_for_selector("#dmpPanel")
    p.evaluate("""() => {
      const get=id=>document.getElementById(id),select=(id,v)=>{
        get(id).value=v;get(id).dispatchEvent(new Event('change',{bubbles:true}));
      };
      const data=JSON.parse(get("data").textContent).dmp;
      let n=0,c=0,w=0,f=0;
      for(const key of Object.keys(data)){
        if(key==="transfer")continue;
        const d=data[key];select("dmpSelect",key);
        for(let i=0;i<d.history.length;i++){
          select("dmpStep",i);n++;
          const s=d.history[i],targets=s.faces.length;
          if(get("dmpPrev").disabled!==(i===0)||get("dmpNext").disabled!==(i===d.moves.length)||
            get("dmpFace").options.length!==targets||get("dmpBranch").disabled!==!s.branches.length||
            get("dmpFlat").querySelectorAll("[data-face]").length!==targets)throw Error('stage '+key+' '+i);
          if(d.moves[i]){
            const b=s.branches[get("dmpBranch").selectedIndex],move=d.moves[i];
            if(+get("dmpFace").value!==move[1]||!b.edges.some(e=>e.includes(move[0][0])&&e.includes(move[0][1])))throw Error('next '+key+' '+i);
          }
          for(let j=0;j<Math.max(1,s.branches.length);j++){
            if(s.branches.length)select("dmpBranch",j);
            const b=s.branches[j]??{edges:[],pins:[],places:[]};
            if(get("dmpFlat").querySelectorAll(".pin").length!==b.pins.length||
              get("dmpGraph").querySelectorAll(".highlight").length!==b.edges.length)throw Error('contacts');
            c++;
            for(let a=0;a<targets;a++){
              const el=get("dmpFlat").querySelector('[data-face="'+a+'"]');
              el.dispatchEvent(new MouseEvent("click",{bubbles:true}));
              const bad=b.pins.some(v=>!s.faces[a].includes(v));
              if(get("dmpFlat").querySelectorAll(".boundary").length!==s.faces[a].length||
                !!get("dmpPins").querySelector(".dmpMissing")!==bad||Number(get("dmpFace").value)!==a)throw Error(key+' '+i+' '+a);
              if(b.places.includes(a))w++;
              f++;
            }
          }
        }
      }
      select("dmpSelect","board");get("dmpNext").click();get("dmpPrev").click();
      if(+get("dmpStep").value!==0)throw Error('buttons');
      return [n,c,w,f];
    }""")
    visit(p, "text-3.5-figure326")
    p.wait_for_selector("#transferPanel")
    p.locator("#transferLink").click()
    assert p.locator("#transferPlot .joined").count() == 1
    p.locator("#transferSwap").click()
    assert (
        p.locator("#transferPlot .wall").count() == 3
        and p.locator("#transferLink").is_disabled()
    )
    p.locator("#transferReset").click()
    for anchor, decl in [
        ("thm-3.5.2", "DMP.correct"),
        ("text-3.5-swap", "DMP.Fits.exchange"),
        ("text-3.5-split", "DMP.Surface.allocate"),
        ("text-3.5-certificate", "DMP.Certificate.planar"),
    ]:
        visit(p, anchor)
        p.wait_for_function(
            "(s)=>document.querySelector('main').textContent.includes(s)", arg=decl
        )


def check_straight_segments(p):
    visit(p, "thm-3.1.5")
    sh = p.locator("#shrinkPanel")
    sh.wait_for()
    for u in [0, 1, 2, 4]:
        sh.locator(f'[data-end="{u}"]').click()
        assert sh.locator("svg").last.locator("path").count() == (5 if u < 2 else 6)
    assert "UGraph.fary" in p.locator("main").inner_text()


def check_short_plane(p):
    visit(p, "text-3.1-shorttable")
    panel=p.locator("#shortPlanePanel")
    panel.wait_for()
    assert panel.locator("#splCount b").all_text_contents()==["110","663","198"]
    assert panel.locator("[data-spledge]").count()==7
    assert panel.locator("g.dim").count()==2
    panel.locator("[data-spledge='1']").click()
    assert "0–3" in panel.locator("#splMoves").inner_text()
    assert panel.locator("line.new").count()==1
    panel.locator("[data-splback]").click()
    assert panel.locator("line.new").count()==0
    for n in (5,6,7,8,9,10):
        panel.locator(f"[data-spln='{n}']").click()
        assert panel.locator("circle").count()==n
        panel.locator("[data-spledge='0']").click()
        assert panel.locator("line.bold").count()==n
        assert "Hamilton" in panel.locator("#splWhy").inner_text()
        if n<7:
            assert panel.locator("[data-splshow='parts']").count()==0
            continue
        panel.locator("[data-splshow='parts']").click()
        assert "K₃,₃" in panel.locator("#splWhy").inner_text()
        assert panel.locator("[data-splpair]").count()==9
        panel.locator("[data-splpair='8']").click()
        assert panel.locator("line.picked").count()==1
        assert panel.locator("[data-splpair='8']").get_attribute("aria-pressed")=="true"
        assert panel.locator("[data-splpair='8']").inner_text()==panel.locator("#splChoices b").inner_text()
    panel.locator("[data-splreset]").click()
    assert panel.locator("[data-spledge]").count()==7
