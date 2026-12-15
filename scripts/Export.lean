import XuGraph
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Data.String.Basic
import Lean

open Lean

namespace Audit

def uses (ci : ConstantInfo) : Array Name :=
  let typeDeps := ci.type.getUsedConstants
  match ci with
  | .quotInfo _ => #[]
  | .inductInfo ind => typeDeps ++ ind.ctors.toArray
  | .opaqueInfo op => typeDeps ++ op.value.getUsedConstants
  | .defnInfo d => typeDeps ++ d.value.getUsedConstants
  | .thmInfo t => typeDeps ++ t.value.getUsedConstants
  | _ => typeDeps

abbrev ReverseEdges := Std.HashMap Name (Array Name)

partial def propagate (users : ReverseEdges) (root : Name) (seen : Std.HashSet Name) :
    Std.HashSet Name := Id.run do
  if seen.contains root then return seen
  let mut result := seen.insert root
  for next in users.getD root #[] do
    result := propagate users next result
  return result

def audit (env : Environment) (roots : Array Name) : MetaM (Name → Array Name) := do
  let (_, result) := ((roots.forM CollectAxioms.collect).run env).run {}
  let mut users : ReverseEdges := {}
  let checked := env.checked.get
  for c in result.visited do
    let some ci := checked.find? c | throwError "unknown dependency {c}"
    for d in uses ci do
      users := users.alter d fun prev => some ((prev.getD #[]).push c)
  let groups := result.axioms.map fun ax => (ax, propagate users ax {})
  let deps (c : Name) := groups.filterMap fun (ax,seen) => if seen.contains c then some ax else none
  let covered := roots.foldl (fun s c => (deps c).foldl (fun s n => s.insert n) s) ({} : NameSet)
  for ax in result.axioms do
    unless covered.contains ax do throwError "unassigned axiom {ax}"
  return deps

end Audit

def exportOne (deps : Name → Array Name) (n : Name) : MetaM Json := do
  let env ← getEnv
  let some ci := env.find? n | throwError "unknown declaration {n}"
  let some mod := env.getModuleIdxFor? n | throwError "unknown module for {n}"
  let some spans ← findDeclarationRanges? n | throwError "no source range for {n}"
  let ax := deps n
  let sig := (← Meta.ppExpr ci.type).pretty 100
  let kind := match ci with
    | .thmInfo _ => "theorem"
    | .inductInfo _ => if isStructure env n then "structure" else "inductive"
    | .defnInfo _ => "def"
    | _ => "other"
  return Json.mkObj [
    ("name", toJson n.toString), ("kind", toJson kind),
    ("module", toJson (env.header.moduleNames[mod.toNat]!).toString),
    ("start", toJson spans.range.pos.line), ("end", toJson spans.range.endPos.line),
    ("signature", toJson sig), ("axioms", toJson (ax.map Name.toString))]

open Xu.Five in
def diagrams : Json :=
  let word {n : ℕ} (x : Word n) := s!"{x.1.val}{x.2.1.val}{x.2.2.val}"
  let digit (i : Fin 8) := toString i.val
  let draw {V : Type} (name : String) (directed : Bool) (labels : V → String)
      (vs : List V) (es : List (V × V)) :=
    Json.mkObj [("name", toJson name), ("directed", toJson directed),
      ("vertices", toJson (vs.map labels)), ("edges", toJson (es.map (Prod.map labels labels)))]
  toJson [draw "B" true word (words 2) B, draw "K" true word alphabetK K,
    draw "Q" false word (words 2) Q, draw "D" true digit (List.finRange 8) D,
    draw "G" false digit (List.finRange 8) G]

def petersenViews : Json :=
  toJson ((List.finRange 8).map fun i =>
    let v := Xu.Petersen.views i
    let nodes := (List.finRange 10).map fun j =>
      let (side, r) := v.vertex j
      (if side then 5 else 0) + r.val
    let edges := (List.finRange 15).map fun j =>
      let (x, y) := v.edges j
      (x.val, y.val)
    Json.mkObj [("nodes", toJson nodes), ("edges", toJson edges)])

open Xu.UGraph Xu.Grid in
def branchFigures : Json :=
  let is := List.finRange 26
  let ks := List.finRange 4
  let ns {n : ℕ} := Prod.map (@Fin.val n) (@Fin.val n)
  let labels := List.finRange 6
  let list := fun C : Finset (Fin 6) => (labels.filter (· ∈ C)).map Fin.val
  let system (T : Finset (Fin 6)) (B : Fin 6 → Finset (Fin 6)) := Json.mkObj [
    ("tree",toJson (list T)), ("cycles",toJson (labels.map fun i => list (B i))),
    ("times",toJson (labels.map fun i => systemCount T B i))]
  Json.mkObj [("edges", toJson (is.map fun e => ns (Fig316.ends e))),
    ("six",toJson [((List.finRange 8).map fun i => ns (sixE i)),
      ((List.finRange 7).map fun i => ns (sixCompE i))]),
    ("sixPoints",toJson [labels.map sixP, labels.map sixCompP]),
    ("k4",toJson (labels.map fun i => ns (k4E i))),
    ("k4Points",toJson (ks.map k4P)),
    ("bases",Json.arr #[system FourBases.path FourBases.pathCycles,
      system FourBases.star FourBases.starCycles]),
    ("labels", toJson (is.map fun e => if e.val < 9 then 0 else (Fig316.label e).val + 1)),
    ("pins", toJson (ks.map fun i => (Fig316.pins i).map Fin.val)),
    ("original", toJson ((List.finRange 8).map fun e => ns (Fig319.original e))),
    ("retained", toJson ((List.finRange 5).map fun e => ns (Fig319.retained e))),
    ("star", toJson (ks.map fun e => ns (Fig319.star e))),
    ("pick", toJson ((List.finRange 5).map fun i => (Fig319.pick i).val.val)),
    ("diamond", toJson ((List.finRange 5).map fun i => ns (Diamond.ends i))),
    ("diamondPoints", toJson [ks.map Diamond.quad, ks.map Diamond.tri]),
    ("diamondBounds", toJson ([Diamond.rim, Diamond.face].map fun C =>
      ((List.finRange 5).filter (· ∈ C)).map Fin.val))]

open Xu.UGraph.Fig315 in
def subdivisionRoutes : Json :=
  let idV := fun v : Bool × Fin 5 => (if v.1 then 5 else 0) + v.2.val
  let is := List.finRange 3
  toJson (is.flatMap fun i => is.map fun j => (route (i,j)).map idV)

open Xu.Ramsey in
def ramseyDiagram {k l : ℕ} (w : Witness k l) : Json :=
  let vs := List.finRange w.order
  let label := fun x : Fin w.order => toString x.val
  let edges := Xu.Five.edges vs fun x y => x != y && step w.steps x y
  Json.mkObj [("name", toJson s!"r({k},{l})"), ("directed", toJson false),
    ("vertices", toJson (vs.map label)), ("edges", toJson (edges.map (Prod.map label label)))]

open Xu.Ramsey in
def ramseyDiagrams := toJson [ramseyDiagram witness33, ramseyDiagram witness34,
  ramseyDiagram witness35, ramseyDiagram witness44]

open Xu.Figure126 in
def figure126 : Json :=
  let seq {R : Fin 9 → Fin 5 → Fin 5 → Prop} {a b : Fin 5} (name : String)
      (directed : Bool) (p : Xu.Chain R a b) :=
    Json.mkObj [("name", toJson name), ("directed", toJson directed),
      ("vertices", toJson (p.vertices.map (fun x => x.val + 1))),
      ("edges", toJson (p.edges.map (fun e => e.val + 1)))]
  let es := (List.finRange 9).map (fun e => ((D.tail e).val + 1, (D.head e).val + 1))
  Json.mkObj [("arcs", toJson es), ("walks", toJson [
    seq "W" false W, seq "T" false T, seq "P" false P,
    seq "W′" true Wdir, seq "T′" true Tdir, seq "P′" true Pdir,
    seq "C" true C, seq "C′" true Cdir])]

open Xu in
def lineLabels (X : StrongDigraph) (label : X.V → String) : X.line.V → String :=
  fun a => label (X.graph.tail a) ++ ((label (X.graph.head a)).takeEnd 1).toString

open Xu in
def networkView (X : StrongDigraph) (label : X.V → String) (family : String) (n : ℕ) : Json :=
  let vertices := ((Finset.univ : Finset X.V).val.map label).sort (· ≤ ·)
  let pairs := (Finset.univ : Finset X.E).val.map fun e =>
    toLex (label (X.graph.tail e),label (X.graph.head e))
  let arcs := (pairs.sort (· ≤ ·)).map ofLex
  Json.mkObj [("family",toJson family),("n",toJson n),
    ("vertices",toJson vertices),("edges",toJson arcs)]

open Xu in
def networkSeries (X : StrongDigraph) (label : X.V → String) (family : String) : List Json :=
  let next := lineLabels X label
  [networkView X label family 1,networkView X.line next family 2,
    networkView X.line.line (lineLabels X.line next) family 3]

open Xu in
def networks := toJson (
  networkSeries (floweredBase 2 (by decide)) (fun i : Fin 2 => toString i.val) "B" ++
  networkSeries (kautzBase 2 (by decide)) (fun i : Fin 3 => toString i.val) "K")

open Xu.Hamilton in
def tourData {V : Type} [DecidableEq V] (vertices : List V) (index : V → Nat)
    (nbr : V → List V) (deletions : List (V × V)) : Json :=
  let pairs := vertices.flatMap fun a =>
    (vertices.filter fun b => index a < index b).map (a, ·)
  let edges := (pairs.filter (fun p => decide (p.2 ∈ nbr p.1))).map (Prod.map index index)
  let paths := (pairs.filter (fun p => decide (p.2 ∉ nbr p.1))).map fun p =>
    ((witness nbr p.2 (vertices.length - 1) p.1 [p.1]).getD []).map index
  let cuts := deletions.map fun (x,y) =>
    ((witness nbr y (vertices.length - 1) y [x]).getD []).map index
  Json.mkObj [("size",toJson vertices.length),("edges",toJson edges),
    ("paths",toJson paths),("deletions",toJson cuts)]

open Xu.Hamilton in
def tours : Json :=
  let vs := [false,true].flatMap fun side => (List.finRange 5).map (side, ·)
  let remove := vs.map fun (a,i) => ((a,i),(!a,i))
  toJson [tourData vs (fun (b,i) => (if b then 5 else 0) + i.val) petNeighbors remove,
    tourData (List.finRange 12) Fin.val tietzeNeighbors []]

def matrixRows {m n : ℕ} {α : Type} [ToJson α] (A : Matrix (Fin m) (Fin n) α) : Json :=
  toJson ((List.finRange m).map fun i => (List.finRange n).map (A i))

open Xu in
def graphMatrices {m n : ℕ} (D : DGraph (Fin m) (Fin n)) : Json :=
  let edges := (List.finRange n).map fun e => ((D.tail e).val,(D.head e).val)
  Json.mkObj [("edges",toJson edges), ("adj",matrixRows D.adjMatrix),
    ("base",matrixRows D.underlying.adjMatrix), ("signed",matrixRows D.incidence),
    ("binary",matrixRows D.underlying.incidence), ("ends",matrixRows D.underlying.endpointMatrix),
    ("laplace",matrixRows D.underlying.laplace)]

open Xu.MatrixExamples in
def matrixData : Json :=
  Json.mkObj [("four",graphMatrices four), ("withoutLoop",graphMatrices withoutLoop),
    ("six",graphMatrices six), ("diamond",graphMatrices diamond),
    ("triangles",graphMatrices triangles)]

def binaryRows {n : ℕ} (f : Fin n → Fin n → Bool) : Json :=
  matrixRows (Matrix.of fun i j => (f i j).toNat)

open Xu Xu.PrimitiveExamples Xu.TournamentPowers in
def powerExamples : Json :=
  let family (b : Bool) := toJson ((List.range 7).map fun r =>
    binaryRows (ExtremalPowers.entries r b))
  let slow := toJson ((List.range 4).map fun r => binaryRows (SlowTournaments.entries (r+5)))
  Json.mkObj [("pageA",matrixRows figure165),("pageB",matrixRows triangle),
    ("exerciseA",matrixRows exerciseA),("exerciseB",matrixRows exerciseB),
    ("A",family false),("B",family true),("slow",slow),
    ("sixThree",binaryRows sixThree),("sixFive",binaryRows sixFive),
    ("fiveFour",binaryRows fiveFour),("fiveSix",binaryRows fiveSix)]

def modelRow {k : ℕ} (p : Fin k → Fin (k+1)) : Json :=
  toJson ((List.finRange k).map fun i => (p i).val)

open Xu.Alkane in
def alkaneModels : Json := toJson [modelRow methane,modelRow ethane,modelRow propane,
  modelRow butane,modelRow isobutane]

open Xu.Figure25 in
def figure25 : Json :=
  let row (S : Finset (Fin 9)) := ((List.finRange 9).filter (· ∈ S)).map Fin.val
  let lines := (List.finRange 9).map fun e =>
    let (x,y) := ends e
    Json.mkObj [("ends",toJson (x.val,y.val)), ("tree",toJson (decide (e ∈ tree))),
      ("marked",toJson (row (if e ∈ tree then cut e else circuit e)))]
  toJson lines

def vectorValues {n : ℕ} (v : Fin n → ℤ) : Json :=
  toJson ((List.finRange n).map v)

def vectorExample {m n k l : ℕ} (D : Xu.DGraph (Fin m) (Fin n))
    (tree : Fin k → Fin n) (extra : Fin l → Fin n)
    (P : Matrix (Fin k) (Fin m) ℤ) (B : Matrix (Fin k) (Fin n) ℤ) (C : Matrix (Fin l) (Fin n) ℤ)
    (g : Fin k → ℤ) (g' : Fin n → ℤ) (f : Fin l → ℤ) (f' : Fin n → ℤ) (scale : Nat) : Json :=
  let es := (List.finRange n).map fun e => ((D.tail e).val,(D.head e).val)
  Json.mkObj [("edges",toJson es), ("tree",toJson ((List.finRange k).map (Fin.val ∘ tree))),
    ("extra",toJson ((List.finRange l).map (Fin.val ∘ extra))),
    ("P",matrixRows P), ("B",matrixRows B), ("C",matrixRows C), ("cycleScale",toJson scale),
    ("cut",vectorValues g), ("cutResult",vectorValues g'),
    ("cycle",vectorValues f), ("cycleResult",vectorValues f')]

open Xu.Figure214 in
def vectorsBook : Json :=
  vectorExample graph tree extra potentials B C cutInput cutOutput cycleInput cycleOutput 2

open Xu.VectorExercise in
def vectorsExercise : Json :=
  vectorExample graph tree extra potentials B C cutInput cutOutput cycleInput cycleOutput 1

def vectorData := Json.mkObj [("book",vectorsBook), ("exercise",vectorsExercise)]

def treeArcs {n m : ℕ} (D : Xu.DGraph (Fin n) (Fin m)) : Json :=
  toJson ((List.finRange m).map fun i => ((D.tail i).val,(D.head i).val))

def gridData {n m : ℕ} (E : Fin m → Fin n × Fin n) (P : Fin n → Xu.Grid.Point)
    (s : Option (Fin n → Xu.Grid.Point) := none) : Json :=
  Json.mkObj [("edges",toJson ((List.finRange m).map fun i => ((E i).1.val,(E i).2.val))),
    ("points",toJson ((List.finRange n).map P)),
    ("source",toJson (s.map fun q => (List.finRange n).map q))]

def numberedPairs {n m : ℕ} (E : Fin m → Fin n × Fin n) : Json :=
  toJson ((List.finRange m).map fun i => ((E i).1.val, (E i).2.val))

def dualFigures : Json :=
  Json.mkObj [("permutations", toJson (Xu.UGraph.Prism.catalogue.map fun p =>
      (p.1.map Fin.val,p.2.map Fin.val))),
    ("split", toJson ((List.finRange 3).map fun i =>
      Json.mkObj [("edges", numberedPairs (Xu.SplitDiagram.edges i)),
        ("left", toJson ((List.finRange 3).map fun a => (Xu.SplitDiagram.parts i (.inl a)).val)),
        ("right", toJson ((List.finRange 3).map fun a => (Xu.SplitDiagram.parts i (.inr a)).val))])),
    ("fig322", numberedPairs Xu.Figure322.edges),
    ("dual322", numberedPairs Xu.Figure322.other),
    ("left", gridData Xu.Figure323.edges (Xu.Figure323.positions false)),
    ("right", gridData Xu.Figure323.edges (Xu.Figure323.positions true)),
    ("leftDual", numberedPairs (Xu.Figure323.other false)),
    ("rightDual", numberedPairs (Xu.Figure323.other true)),
    ("prism", gridData Xu.Figure324.edges Xu.Figure324.coords),
    ("bonds", gridData Xu.Figure324.other Xu.Figure324.places),
    ("cycles", toJson ((List.finRange 14).map fun i =>
      let c := Xu.Figure324.table i
      Json.mkObj [("start", toJson c.1.val),
        ("steps", toJson (c.2.1.map fun p => (p.1.val,p.2.val))),
        ("shore", toJson (c.2.2.map Fin.val))]))]

def crossed {n m k : ℕ} (E : Fin m → Fin n × Fin n) (P : Fin n → Xu.Grid.Point)
    (C : Fin k → Fin m × Fin m) : Json :=
  (gridData E P).setObjVal! "hits" (toJson ((List.finRange k).map fun i => ((C i).1.val,(C i).2.val)))

def rimData {n m k : ℕ} (E : Fin m → Fin n × Fin n) (P : Fin n → Xu.Grid.Point)
    (R : Fin k → Xu.Rim (Fin n) (Fin m)) : Json :=
  (gridData E P).setObjVal! "rims" (toJson ((List.finRange k).map fun i =>
    (R i).route.map fun z => (z.1.val,z.2.val)))

def solidData {n m k : ℕ} (E : Fin m → Fin n × Fin n) (P : Fin n → Xu.Grid.Point)
    (R : Fin k → Xu.Rim (Fin n) (Fin m)) (X : Fin n → Xu.Space.Golden.Point) : Json :=
  (rimData E P R).setObjVal! "xyz" (toJson ((List.finRange n).map fun i =>
    [(X i).1,(X i).2.1,(X i).2.2]))

open Xu.Grid in
def grids : Json :=
  Json.mkObj [("isolate",gridData isolateE isolateP),
    ("tetrahedron",solidData polyTetrahedronE polyTetrahedronP polyTetrahedronRims polyTetrahedronX),
    ("cube",solidData polyCubeE polyCubeP polyCubeRims polyCubeX),
    ("regularOctahedron",solidData polyOctahedronE polyOctahedronP polyOctahedronRims polyOctahedronX),
    ("dodecahedron",solidData polyDodecahedronE polyDodecahedronP polyDodecahedronRims polyDodecahedronX),
    ("icosahedron",solidData polyIcosahedronE polyIcosahedronP polyIcosahedronRims polyIcosahedronX),
    ("fig32",gridData fig32E fig32P (some fig32Source)),
    ("fig34",(gridData fig34E fig34P (some fig34Source)).setObjVal! "contractions"
      (toJson ((List.finRange 4).map fun i =>
        ((Xu.Figure36.target i).val,(Xu.Figure36.shared i).map Fin.val,
          (List.finRange 5).map fun j => (Xu.Figure36.merge i j).val)))),
    ("fig36five",gridData Xu.Figure36.five Xu.Figure36.pos),
    ("fig36six",gridData Xu.Figure36.six Xu.Figure36.pos),
    ("fig35",gridData fig35E fig35P (some fig35Source)),
    ("left",gridData leftE leftP (some leftSource)),
    ("right",gridData rightE rightP (some rightSource)),
    ("herschel",gridData herschelE herschelP),
    ("grinberg",rimData grinbergE grinbergP grinbergRims),
    ("tutte",rimData tutteE tutteP tutteRims),
    ("prism",rimData prismE prismP prismRims),
    ("fragment",rimData fragmentE fragmentP fragmentRims),
    ("augmented",rimData augmentedE augmentedP augmentedRims),
    ("primal",gridData primalE primalP),
    ("otherLayer",gridData otherLayerE otherLayerP),
    ("octahedron",gridData octahedronE octahedronP),
    ("first10",gridData (extendE primalE) (extendP primalP)),
    ("second10",gridData (extendE otherLayerE) (extendP otherLayerP)),
    ("fan",gridData fanE fanP),
    ("k5",crossed k5E k5P k5C),
    ("k6",crossed k6E k6P k6C),
    ("k33",crossed k33E k33P k33C),
    ("k44",crossed k44E k44P k44C),
    ("k223",crossed k223E k223P k223C)]

open Xu.DMP in
def layoutTrace {n : ℕ} (d : Input) (P : Fin n → Xu.Grid.Point) : Json :=
  let block (b : Branch) := Json.mkObj [("edges",toJson b.edges),("pins",toJson b.pins),
    ("places",toJson b.places)]
  let scene (s : Stage) := Json.mkObj [("faces",toJson s.faces),("left",toJson s.left),
    ("branches",Json.arr (s.branches.map block).toArray)]
  Json.mkObj [("edges",toJson d.edges),("ring",toJson d.ring),("moves",toJson d.moves),
    ("points",toJson ((List.finRange n).map P)),("history",Json.arr (d.history.map scene).toArray)]

open Xu.DMP Xu.UGraph.Figure326 in
def dmpExamples : Json :=
  Json.mkObj [("board",layoutTrace board boardP),("obstruction",layoutTrace obstruction obstructionP),
    ("left",layoutTrace exerciseL exerciseLP),("right",layoutTrace exerciseR exerciseRP),
    ("five",layoutTrace five fiveP),("three",layoutTrace threeThree threeThreeP),
    ("pet",layoutTrace pet petP),("theta",layoutTrace theta thetaP),
    ("transfer",gridData Xu.UGraph.Figure326.ends pos)]

open Xu.Figure33 in
def faces33 : Json :=
  let edges := List.finRange 12
  let faces := List.finRange 6
  let pairs {n m : Nat} (a : Fin n × Fin m) := (a.1.val,a.2.val)
  let route (r : Route) := (r.1.val,r.2.map pairs)
  Json.mkObj [("ends",toJson (edges.map (pairs ∘ ends))), ("sides",toJson (edges.map (pairs ∘ sides))),
    ("walks",toJson (faces.map fun i => (walks i).map route)),
    ("degrees",toJson (faces.map fun i => (Xu.Figure33.edges i).length))]

open Xu.Figure232 in
def circuitData : Json :=
  let basis (t : Fin 3 → Fin 5) (c : Fin 2 → Fin 5)
      (B : Matrix (Fin 3) (Fin 5) ℤ) (C : Matrix (Fin 2) (Fin 5) ℤ) :=
    Json.mkObj [("tree",toJson ((List.finRange 3).map (Fin.val ∘ t))),
      ("extra",toJson ((List.finRange 2).map (Fin.val ∘ c))), ("B",matrixRows B), ("C",matrixRows C)]
  Json.mkObj [("edges", treeArcs graph), ("M",matrixRows graph.incidence),
    ("book",basis Book.tree Book.extra Book.B Book.C),
    ("exercise",basis Exercise.tree Exercise.extra Exercise.B Exercise.C)]

open Xu in
def countData : Json :=
  let six := Json.mkObj [("edges",treeArcs MatrixExamples.six),
    ("trees",toJson (Figure217.trees.map fun l => l.map Fin.val))]
  let four := Json.mkObj [("edges",treeArcs Figure218.graph),
    ("trees",toJson ((List.finRange 16).map fun i =>
      ((List.finRange 6).filter (· ∈ Figure218.edges i)).map Fin.val)),
    ("group",toJson ((List.finRange 16).map (Fin.val ∘ Figure218.group))),
    ("representatives",toJson ((List.finRange 8).map (Fin.val ∘ Figure218.representative))),
    ("rename",toJson ((List.finRange 16).map fun i =>
      (List.finRange 4).map (Fin.val ∘ Figure218.rename i)))]
  Json.mkObj [("six",six),("four",four)]

def labelValue (x : WithTop ℕ) : Option ℕ := x

def mstRuns {n m : ℕ} (D : Xu.DGraph (Fin n) (Fin m)) (cost : Fin m → ℕ) : Json :=
  let edges := List.finRange m
  let vertices := List.finRange n
  let run (es : List (Fin m)) :=
    let prim (r : Fin n) :=
      let steps := (List.range (n-1)).filterMap fun k =>
        D.primPick cost es (D.primRun cost es r k).seen
      let labels := (List.range n).map fun k =>
        vertices.map fun v => labelValue (D.primNumbers cost es r k v)
      Json.mkObj [("steps",toJson (steps.map Fin.val)),("labels",toJson labels)]
    let kruskal := (List.range (n-1)).filterMap fun k =>
      D.lightEdge cost es (D.kruskalRun cost es k).tag
    Json.mkObj [("prim",toJson (vertices.map prim)),("kruskal",toJson (kruskal.map Fin.val))]
  Json.mkObj [("edges",treeArcs D),("cost",toJson (edges.map cost)),
    ("runs",toJson [run edges,run edges.reverse])]

open Xu Xu.MinimumExercises in
def mstData := Json.mkObj [("book",mstRuns Figure219.graph Figure219.cost),
  ("left",mstRuns Left.graph Left.cost),("right",mstRuns Right.graph Right.cost)]

def arcIds {n : ℕ} (F : Finset (Fin n)) := ((List.finRange n).filter (· ∈ F)).map Fin.val

open Xu in
def routeData {n : ℕ} {E : Type} [DecidableEq E] (D : DGraph (Fin n) E) (w : E → ℕ)
    (es : List E) (roots : List (Fin n)) : Json :=
  let run (r : Fin n) :=
    let start := (List.finRange n).map fun v => labelValue (D.mooreLabels w es r 0 v)
    let init := (D.dijkstra w es r 0,([] : List ℕ),[start])
    let (_,steps,labels) := (List.range (n-1)).foldl (fun (s,ids,rows) _ =>
      let row := (List.finRange n).map fun v => labelValue (D.relaxed w es s v)
      match D.shortestPick w es s with
      | none => (s,ids,row :: rows)
      | some e => (D.shortestAdd w s e,es.idxOf e :: ids,row :: rows)) init
    Json.mkObj [("steps",toJson steps.reverse),("labels",toJson labels.reverse)]
  Json.mkObj [("edges",toJson (es.map fun e => ((D.tail e).val,(D.head e).val))),
    ("costs",toJson (es.map w)),("runs",toJson (roots.map run))]

open Xu in
def pathData := Json.mkObj [
  ("tree",routeData Figure219.graph.paired (Figure219.cost ∘ Prod.fst) Figure223.edges [0]),
  ("minimum",toJson (Figure223.route.edges.map Fin.val)),
  ("example",routeData Figure224.graph Figure224.cost (List.finRange 10) [0]),
  ("matrix",routeData Figure228.graph Figure228.cost (List.finRange 12) (List.finRange 6)),
  ("grid",routeData RouteExercise.graph RouteExercise.cost (List.finRange 22) [0]),
  ("incoming",toJson (arcIds RouteExercise.incoming)),
  ("toward",toJson (arcIds RouteExercise.toward)),
  ("fares",routeData Fares.graph Fares.cost (List.finRange 24) (List.finRange 6))]

def flowData {n m : ℕ} (T : Xu.FlowTable n m) (f : Fin m → ℕ) : Json :=
  let arcs := List.finRange m
  let combine (i : Fin m) := (T.slack f (i,false),T.slack f (i,true))
  let cuts := T.exportedCuts.map fun (s,t,k) => Json.mkObj [
    ("side",toJson (s.map Fin.val)), ("arcs",toJson (t.map Fin.val)), ("cap",toJson k)]
  Json.mkObj [("n", toJson (n+2)),("ends",numberedPairs T.ends),
    ("c",toJson (arcs.map T.limit)),("f",toJson (arcs.map f)),
    ("remaining",toJson (arcs.map combine)),("cuts",toJson cuts)]

def blockerData {n : ℕ} (F : Finset (Finset (Fin n))) : Json :=
  toJson (((F.image (fun s => s.sort (· ≤ ·))).sort (· ≤ ·)).map (·.map Fin.val))

open Xu in
def splitExamples : Json := Json.mkObj [
  ("directed",blockerData (Figure45.D.blockingSets 0 7)),
  ("undirected",blockerData (Figure45.D.bothOrientations.blockingSets 0 7)),
  ("vertex",numberedPairs Figure46.D.ends),
  ("one",toJson (Figure46.D.splitPairs {0})),
  ("between",numberedPairs Figure47.D.ends),
  ("all",toJson (Figure47.D.splitPairs Figure47.I)),
  ("cuts",blockerData (Figure47.D.blockingSets 0 5)),
  ("paths",toJson ([Figure47.top,Figure47.bottom].map (fun p => p.edges.map Fin.val))),
  ("two",toJson ([Figure45.p,Figure45.q].map (fun p => p.edges.map Fin.val))),
  ("three",toJson ([Figure45.u,Figure45.v,Figure45.w].map (fun p => p.edges.map Fin.val)))]

open Xu.CubeRoutes in
def cubeData (n : Nat) : Json :=
  let word (a : Nat) : Word n := fun i => a.testBit (n - 1 - i.val)
  let encode (w : Word n) := (List.ofFn w).foldl (fun r b => 2*r + b.toNat) 0
  let words := List.range (2^n)
  toJson (words.map fun a => words.map fun b =>
    List.ofFn fun i => (verticesFor (word a) (word b) i).map encode)

open Xu in
def queueData {n m : ℕ} (T : FlowTable n m) (f : Fin m → ℕ)
    (q : LabelQueue (Fin (n+2)) (Fin m × Bool)) : Json :=
  let stamp v :=
    match Marking.stamp T.graph T.limit f q v with
    | .blank => Json.null
    | .source => toJson ([] : List ℕ)
    | .fromArc u e b k => toJson [u.val,e.val,b.toNat,k]
  Json.mkObj [("seen",toJson (q.scanned.map Fin.val)),("todo",toJson (q.pending.map Fin.val)),
    ("tags",Json.arr ((List.ofFn stamp).toArray))]

open Xu in
def labellingData {n m : ℕ} (T : FlowTable n m) (f : Fin m → ℕ) : Json :=
  let pass (p : Marking.Pass (Fin (n+2)) (Fin m) ℕ) :=
    let path := (p.marks.trace (FlowTable.sink n)).reverse
    let scans := (List.range p.marks.scanned.length).map (T.frame p.flow)
    Json.mkObj [("f",toJson (List.ofFn p.flow)),
      ("path",toJson (path.map fun a => [a.1.val,a.2.toNat])),
      ("gain",toJson (Marking.amount T.limit p.flow path)),
      ("frames",Json.arr (((scans ++ [p.marks]).map (queueData T p.flow)).toArray))]
  Json.mkObj [("n",toJson (n+2)),("ends",numberedPairs T.ends),("c",toJson (List.ofFn T.limit)),
    ("passes",Json.arr (((T.passes f).map pass).toArray))]

open Xu.Figure418 in
def figure418 : Json :=
  let encode (l : List (Fin 10 × Bool)) := l.map fun (i,b) => (i.val,b.toNat)
  let cases := (List.range 16).map fun j =>
    let m := j+1
    let p := (T m).run 0
    Json.mkObj [("m",toJson m),("c",toJson (List.ofFn (T m).limit)),
      ("fast",toJson ((p.history ++ [p.last]).map (fun q => List.ofFn q.flow))),
      ("paths",toJson (p.history.map fun q => encode (q.marks.trace 7).reverse))]
  Json.mkObj [("ends",numberedPairs (T 1).ends),
    ("slow",toJson ((List.range 33).map fun k => List.ofFn (position k))),
    ("paths",toJson [encode (down 1).edges,encode (up 1).edges]),
    ("cases",Json.arr cases.toArray)]

open Xu.Endless in
def unboundedSteps : Json := Json.mkObj [
  ("ends",numberedPairs graph.ends), ("best",toJson (List.ofFn optimum)),
  ("paths",toJson ((List.range 4).map fun i =>
    (route i).edges.map fun (e,b) => (e.val,b.toNat)))]

open Xu in
def labellingExamples : Json := Json.mkObj [
  ("alternating",figure418),("endless",unboundedSteps),
  ("start",labellingData Figure41.network Figure416.start),
  ("table",queueData Figure41.network Figure416.start Figure416.stopAtY),
  ("wide",labellingData Figure417.wide Figure41.f),
  ("small",labellingData Problem442.T 0),
  ("cargo",labellingData Problem443.T 0)]

open Xu Xu.FlowTable in
def costsData {n m : ℕ} (T : FlowTable n m) (b : Fin m → ℤ) (π : Fin (n+2) → ℤ)
    (original : Option (Ledger m)) (klein : Ledger m) (unlimited : List ℕ) : Json :=
  let encode (r : Ledger m) :=
    Json.arr (((r.history ++ [(r.result,[])]).map (fun ((f,q) : (Fin m → ℕ) × List (Fin m × Bool)) =>
      Json.mkObj [("f",toJson (List.ofFn f)),("value",toJson (T.quantity f)),
        ("cost",toJson (expense b f)),("path",toJson (q.map fun (i : Fin m × Bool) => [i.1.val,i.2.toNat])),
        ("rate",toJson (lineCost b q)),("gain",toJson (Marking.amount T.limit f q))])).toArray)
  Json.mkObj [("ends",numberedPairs T.ends),("c",toJson (List.ofFn T.limit)),
    ("b",toJson (List.ofFn b)),("potential",toJson (List.ofFn π)),("free",toJson unlimited),
    ("book",toJson (original.map encode)),("klein",encode klein),("successive",encode (T.successive b))]

def entrances {n m : ℕ} (D : Xu.DGraph (Fin n) (Fin m)) (T : Finset (Fin m))
    (tour : List (Fin m)) : Json :=
  Json.mkObj [("ends",treeArcs D),("tree",toJson (((List.finRange m).filter (· ∈ T)).map Fin.val)),
    ("tour",toJson (tour.map Fin.val))]

def postalData {n m : ℕ} (D : Xu.DGraph (Fin n) (Fin m)) (w counts : Fin m → ℕ)
    (π : Fin n → ℤ) (tour : List (Fin m)) : Json :=
  Json.mkObj [("ends",treeArcs D),("w",toJson (List.ofFn w)),("tour",toJson (tour.map Fin.val)),
    ("copies",toJson (List.ofFn counts)),("rho",toJson (List.ofFn D.rho)),("price",toJson (List.ofFn π))]

open Xu Exercise461 in
def fleuryData : Json :=
  let order := List.finRange 12
  let choices := (List.range tour.length).map fun k =>
    let used := ((tour.take k).map Prod.fst).toFinset
    let F := Finset.univ \ used
    let x := D.paired.tail tour[k]!
    let edges := (Marking.lists D order x).filter fun a => decide (a.1 ∈ F)
    edges.map fun a => [a.1.val,(D.hasDetour order (F.erase a.1) x (D.paired.head a)).toNat,
      (D.accepts order F x a).toNat]
  Json.mkObj [("ends",treeArcs D),("choices",toJson choices),
    ("steps",toJson (tour.map fun a => [a.1.val,a.2.toNat]))]

open Xu Exercise465 in
def undirectedMail : Json :=
  Json.mkObj [("ends",treeArcs D),("w",toJson (List.ofFn w)),("price",toJson (List.ofFn price)),
    ("steps",toJson (tour.map fun a => [a.1.val,a.2.toNat])),
    ("extra",toJson (((List.finRange 11).filter (· ∈ extra)).map Fin.val)),
    ("cycles",toJson (cycles.map (List.map Fin.val)))]

open Xu in
def postmen : Json := Json.mkObj [
  ("fleury",fleuryData),("guan",undirectedMail),
  ("book",entrances Figure421.D Figure421.tree Figure421.tour),
  ("exercise",entrances Exercise462.D Exercise462.tree Exercise462.tour),
  ("balance",postalData Figure423.D Figure423.w Figure423.n Figure423.π Figure423.tour),
  ("extra",postalData Exercise463.D Exercise463.w Exercise463.n Exercise463.π Exercise463.tour),
  ("paths",toJson (Figure423.paths.map fun p => p.path.edges.map Fin.val))]

def tileData {n : ℕ} (w h : ℕ) (p : Fin n → Xu.Tiling.Piece) : Json :=
  Json.mkObj [("w",toJson w),("h",toJson h),
    ("pieces",toJson (List.ofFn fun i => [(p i).x,(p i).y,(p i).s]))]

open Xu in
def tilingExamples : Json := Json.mkObj [
  ("figures",Json.arr #[tileData 33 32 Figure429.pieces, tileData 112 112 Figure430.pieces,
    tileData 69 61 Figure431.pieces, tileData 4205 4205 Sprague55.pieces,
    tileData 608 608 Tutte26.pieces, tileData 503 503 Wilson25.pieces]),
  ("seeds",Json.arr #[tileData 820 504 Sprague.SeedA.pieces, tileData 820 504 Sprague.SeedB.pieces,
    tileData 154 154 Sprague.SeedC.pieces, tileData 253 253 Sprague.SeedD.pieces]),
  ("candidates",toJson ([3,4,5].flatMap fun n =>
    (Tiling.LevelSearch.casesAt n).zip (Tiling.LevelSearch.values n))),
  ("zero",Json.mkObj [("ends",treeArcs NullCurrent.D),("p",toJson (List.ofFn NullCurrent.potential)),
    ("amounts",toJson (List.ofFn NullCurrent.amounts)),("order",toJson (List.range 4)),
    ("square",tileData 2 2 NullCurrent.pieces)]),
  ("lines",Json.arr #[
    Json.mkObj [("ends",treeArcs Figure431.D),("p",toJson (List.ofFn Figure431.potential)),
      ("amounts",toJson (List.ofFn Figure431.flow)),("order",toJson (List.range 9))],
    Json.mkObj [("ends",treeArcs MatrixExamples.six),("p",toJson (List.ofFn Figure432.potential)),
      ("amounts",toJson (List.ofFn Figure432.g)),
      ("order",toJson (List.ofFn fun i => (Figure432.number i).val)),
      ("K",matrixRows Figure432.K),("C",matrixRows Figure214.C)]]),
  ("counts",toJson [Tiling.table42, Tiling.table43])]

def matchTable {n m l : ℕ} (D : Xu.MatchTable n m l) : Json :=
  let ids {k : ℕ} (S : Finset (Fin k)) :=
    toJson (((List.finRange k).filter (· ∈ S)).map Fin.val)
  Json.mkObj [("n",toJson n),("m",toJson m),
    ("edges",toJson (List.ofFn fun e => ((D.edges e).1.val,(D.edges e).2.val))),
    ("matching",ids D.chosen),("S",ids D.S),("neighbors",ids (D.N D.S))]

open Xu in
def dominoData (n : ℕ) (b : Bool) : Json :=
  let label := fun p : Domino.Cell => n*p.1+p.2
  let A := Domino.board n b
  let P := Domino.horizontal n b
  let occupied := ((A.image label).sort (· ≤ ·))
  let steps := ((P.image (fun t => toLex (label t.1,label t.2))).sort (· ≤ ·)).map ofLex
  Json.mkObj [("n",toJson n),("cells",toJson occupied),("tiles",toJson steps)]

open Xu in
def petersenPairs : Json :=
  let es := (List.finRange 3).flatMap fun i => (List.finRange 5).map fun j => (i,j)
  let tag := fun v : Bool × Fin 5 => (if v.1 then 5 else 0) + v.2.val
  let pairs := es.map fun e => Sym2.lift (β := ℕ × ℕ)
    ⟨fun x y => (min (tag x) (tag y),max (tag x) (tag y)),
     fun _ _ => Prod.ext (min_comm ..) (max_comm ..)⟩ (petersen.ends e)
  let selected := List.ofFn fun i =>
    (es.filter (· ∈ PetersenMatches.choice i)).map (fun e => 5*e.1.val + e.2.val)
  Json.mkObj [("edges",toJson pairs),("chosen",toJson selected)]

open Xu.Figure54 in
def barrierExample : Json :=
  let tag : V → ℕ := Sum.elim (fun x => 9 + x.val) (fun p => p.1.val * 3 + p.2.val)
  let line := fun e : E => (tag (ends e).1,tag (ends e).2)
  toJson (List.ofFn fun i : I => List.ofFn fun j : I =>
    line (i,j,none) :: List.ofFn (fun x : I => line (i,j,some x)))

open Xu in
def matchingRecord {n l : ℕ} (B : MatchTable n n l) (M : Finset (Fin l)) (many : Bool) : Json :=
  let r := B.execute many M
  let step := fun z : Finset (Fin l) × Hungarian.Outcome (Fin n) (Fin n) (Fin l) =>
    Json.mkObj [("M",toJson (arcIds z.1)),
      ("path",toJson ((z.2.path.getD []).reverse.map Fin.val)),
      ("states",toJson ((z.2.past ++ [(z.2.state.S,z.2.state.T)]).map
        fun p => (arcIds p.1,arcIds p.2)))]
  Json.mkObj [("graph",matchTable B),("many",toJson many),("log",toJson (r.log.map step))]

open Xu.Assignment in
def assignedEdges {n : ℕ} (M : Finset (Edge n)) :=
  ((allEdges n).filter (· ∈ M)).map (fun e => (e.1.val,e.2.val))

open Xu.Assignment in
def assignmentRun {n} [NeZero n] (w : Board n ℤ) :=
  let r := kuhnMunkres w
  let step := fun M (u : Label n ℤ) (S T : Finset (Fin n)) P (a : ℤ) =>
    Json.mkObj [("x",toJson (List.ofFn u.x)),("y",toJson (List.ofFn u.y)),
      ("M",toJson (assignedEdges M)),("S",toJson (arcIds S)),("T",toJson (arcIds T)),
      ("path",toJson (List.map (fun e : Edge n => (e.1.val,e.2.val)) P)),("alpha",toJson a)]
  let series := r.log.flatMap (fun z => z.2.visits.map fun v =>
    let D := v.2.state
    step z.1 v.1 D.S D.T (v.2.path.getD []).reverse (if v.2.path.isSome then 0 else alpha w v.1 D))
  toJson (series ++ [step r.answer r.price ∅ ∅ [] 0])

open Xu.Assignment in
def assignmentExample (w : Board 5 ℤ) :=
  let a := Cases.peak w
  let best := fun v => (byValue w (weight w (kuhnMunkres v).answer)).map
    (fun p => List.ofFn fun i => (p i).val)
  let swap := transform a w
  Json.mkObj [("board",toJson (List.ofFn (fun i => List.ofFn (w i)))),
    ("peak",toJson a),("maximum",assignmentRun w),("minimum",assignmentRun swap),
    ("high",toJson (best w)),("low",toJson (best swap))]

open Xu.Assignment Xu.Assignment.Jobs in
def jobData {n} (t : Board (n+1) ℕ) (k : ℕ) :=
  let seq := fun p : Order n => List.ofFn fun i => (p i).val
  Json.mkObj [("board",toJson (List.ofFn fun i => List.ofFn (t i))),
    ("routes",toJson ((orders (n+1)).map fun p =>
      Json.arr #[toJson (seq p),toJson (cost t p),toJson (decide (Follows t p))])),
    ("best",toJson ((routes t k).map seq))]

open Xu.Assignment Xu.Assignment.Jobs in
def jobExamples :=
  Json.mkObj [("tables",Json.arr #[jobData exampleTable 5,jobData exerciseTable 5,jobData small 3]),
    ("book",toJson ([id,reverseMiddle,viaFive,viaSix].map fun p => List.ofFn fun i => (p i).val)),
    ("cycle",toJson (assignedEdges withCycle)),("drawn",toJson (assignedEdges drawn)),
    ("switched",toJson (List.ofFn fun i => List.ofFn (switched i))),
    ("actual",toJson (assignedEdges (kuhnMunkres switched).answer)),
    ("labels",toJson ([printed,corrected].map fun u => (List.ofFn u.x,List.ofFn u.y)))]

open Xu.Assignment Xu.Assignment.Cases Xu.Assignment.Deferred in
def stableData :=
  let row := fun p : I → I => List.ofFn fun i => (p i).val
  let find := fun p : I → I => fun criterion : I → I → Bool =>
    ((allEdges 5).filter fun e => criterion e.1 e.2).map fun e => (e.1.val,(p e.2).val)
  Json.mkObj [("pairs",toJson ((orders 5).map fun p =>
    Json.mkObj [("p",toJson (row p)),("score",toJson (score original p)),
      ("both",toJson (find p fun x z => decide (Blocks original original p x z))),
      ("either",toJson (find p fun x z => decide (StrongBlock original original p x z)))])),
    ("run",toJson (exampleRun.steps.map fun z =>
      ((z.1.1.val,z.1.2.val),assignedEdges z.2))),("result",toJson (row exampleResult))]

open Xu.Assignment.Cases in
def assignmentData := Json.mkObj [
  ("cases",toJson ([original,first,second,workers,A,B].map assignmentExample)),
  ("book",toJson ([bookMax,bookOther,bookMin].map fun p => List.ofFn fun i => (p i).val))]

open Xu Xu.Salesman in
def salesmanData {n m : ℕ} (G : DGraph (Fin 6) (Fin n)) (w : Fin n → ℕ)
    (K : DGraph (Fin 6) (Fin m)) (d : Fin 6 → Fin 6 → ℕ)
    (M : List (Fin 6 × Fin 6)) (tour : List (Fin 6)) (trip : List (Fin 6))
    (opt : List (List (Fin 6))) (original : List (Fin 6)) (other : List (Fin 6))
    (turns : List (List (Fin 6))) : Json :=
  let entry := fun (q : List (Fin 6)) => Json.mkObj [
    ("path",toJson (List.map Fin.val (0 :: (q ++ [0])))),
    ("weight",toJson (via d 0 q 0))]
  let shrink := fun (v : List (Fin 6)) => entry (shortcut 0 v.tail.dropLast)
  Json.mkObj [
    ("edges",toJson (List.ofFn fun i => (((G.tail i).val,(G.head i).val),w i))),
    ("d",toJson (List.ofFn fun i => List.ofFn (d i))),
    ("T",toJson ((TreeRuns.primSteps K (prices K d) 0).map fun e =>
      ((K.tail e).val,(K.head e).val))),
    ("M",toJson (M.map fun e => (e.1.val,e.2.val))),
    ("euler",toJson ((tour :: [other]).filterMap fun l =>
      if l.isEmpty then none else some (List.map Fin.val l,shrink l))),
    ("route",toJson (List.map Fin.val trip)),("direct",toJson (List.map Fin.val original)),
    ("opts",toJson (opt.map entry)),("moves",toJson (turns.map entry))]

open Xu.Salesman.Figure522 in
def example522 := salesmanData graph weight complete distance pairs euler.vertices
  expanded.vertices optimalOrders original.vertices [] []

open Xu.Salesman.Exercise551 in
def problem551 := salesmanData graph weight complete distance pairs euler.vertices
  expanded.vertices optimalOrders original.vertices [] []

open Xu.Salesman.Cities in
def problem552 := salesmanData complete price complete distance pairs euler.vertices
  [] optimalOrders [] other.vertices turns

open Xu in
def colorData : Json :=
  let line := fun {n m : ℕ} (D : DGraph (Fin n) (Fin m)) =>
    toJson (List.ofFn fun e => ((D.tail e).val,(D.head e).val))
  let row := fun {n k : ℕ} (c : Fin n → Fin k) => toJson (List.ofFn fun i => (c i).val + 1)
  let pet := [false,true].flatMap fun b => List.ofFn fun i =>
    (UGraph.Figure61.petersenColor (b,i)).val + 1
  toJson [
    Json.mkObj [("edges",line (DGraph.cycleGraph 4)),("paper",row UGraph.Figure61.pentagonColor)],
    Json.mkObj [("edges",petersenPairs.getObjValD "edges"),("paper",toJson pet)],
    Json.mkObj [("edges",line Grotzsch.D),("paper",row Grotzsch.paper),
      ("greedy",row Grotzsch.firstFit),("layer",toJson (List.ofFn Grotzsch.layer)),
      ("without",toJson (List.ofFn fun e => row (Grotzsch.without e))),
      ("corners",toJson (List.ofFn fun i => (Grotzsch.corner i).val)),
      ("twins",toJson (List.ofFn fun i => (Grotzsch.twin i).val)),
      ("trials",toJson (List.ofFn fun i => List.ofFn (Grotzsch.trial i)))],
    Json.mkObj [("edges",line Chvatal.D),("greedy",row Chvatal.firstFit)]]

open Xu.ColorCounts in
def pathTables : Json :=
  toJson (List.ofFn fun i : Fin 5 => (pathRows (i.val+1)).map fun r =>
    List.ofFn fun j => (fromRow r j).val+1)

open Xu.UGraph in
def listPensData : Json :=
  let vertices : List (Lists24.X ⊕ Lists24.Y) :=
    (List.finRange 2).map Sum.inl ++ (List.finRange 4).map Sum.inr
  let edges := (List.finRange 3) ×ˢ (List.finRange 3)
  Json.mkObj [("points",toJson (vertices.map Lists24.position)),
    ("pairs",toJson (vertices.map Lists24.pairs)),
    ("cases",toJson (edges.map fun e => vertices.map (Lists24.colors e.1 e.2))),
    ("pens",toJson (edges.map Lists33.pens)),
    ("chosen",toJson (edges.map Lists33.paint)),
    ("rank",toJson (edges.map fun e => (Lists33.rank e).val+1))]

open Xu.UGraph.Atlas Xu.UGraph.Figure610 in
def atlasData : Json :=
  let plane {n m k : ℕ} (pos : Fin n → Xu.Grid.Point) (edge : Fin m → Fin n × Fin n)
      (ink : Fin m → Fin k) := Json.mkObj [
    ("points",toJson (List.ofFn pos)),
    ("edges",toJson (List.ofFn fun e => [(edge e).1.val,(edge e).2.val,(ink e).val+1]))]
  Json.mkObj [("cards",toJson (cards.map fun C => Json.mkObj [
    ("key",toJson C.key),("d",toJson C.d),("k",toJson C.k),
    ("table",toJson (List.ofFn fun i : Fin C.n => List.ofFn fun j : Fin C.n => C.color i j))])),
    ("plane",toJson [plane D2.pos D2.edge D2.ink,plane D3.pos D3.edge D3.ink,
      plane D4.pos D4.edge D4.ink,plane D5.pos D5.edge D5.ink])]

open Xu.UGraph.DegreeRace.Demo in
def raceData : Json :=
  toJson ([false,true].map fun b => List.ofFn fun i : Fin 4 => Json.mkObj [
    ("links",toJson ((links b i).map fun e => [e.1.val,e.2.val])),
    ("degree",toJson (List.ofFn (score b i)))])

open Xu.Figure612 in
def taitData : Json := Json.mkObj [
  ("points",toJson (List.ofFn points)),
  ("edges",toJson (List.ofFn fun e : E =>
    [(edges e).1.val,(edges e).2.val,(pairs e).1.val,(pairs e).2.val])),
  ("text",toJson (List.ofFn fun i => (colors i).val)),
  ("samples",toJson (table.map fun c => Json.mkObj [
    ("faces",toJson (List.ofFn fun i => (c i).val)),
    ("lines",toJson (List.ofFn fun i => (induced c i).val+1))]))]

open Xu.KempeAudit in
def auditCase {n m : ℕ} (t : Trial (Fin n) (Fin m)) : Json :=
  let nodes (v : Fin n) (l : List (Fin m)) := (reached t.edges v l).eraseDups.map Fin.val
  let color (c : Fin n → Fin 4) := List.ofFn fun i => if i = t.u then 0 else (c i).val + 1
  Json.mkObj [
    ("points",toJson (List.ofFn t.points)),
    ("edges",toJson (List.ofFn fun i => ((t.edges i).1.val,(t.edges i).2.val))),
    ("center",toJson t.u.val),("neighbors",toJson (t.neighbors.map Fin.val)),
    ("conflict",toJson t.conflict.val),
    ("chains",toJson [nodes t.b t.br,nodes t.b t.bs,nodes t.a t.ar,nodes t.d t.ds,nodes t.d t.fresh]),
    ("rows",toJson [color t.initial,color (change t.edges t.initial t.b t.r t.br),
      color (change t.edges t.initial t.b t.s t.bs),color t.first,color t.both,color t.second,
      List.ofFn fun i => (t.final i).val+1])]

open Xu.KempeAudit in
def auditData : Json := toJson [auditCase Soifer.trial,auditCase Heawood.trial,auditCase Fritsch.trial]

open Xu.RimPalette in
def rimInkData : Json := toJson ([1,2,3,4].map fun n => (table n).map fun f => Json.mkObj
  [("rim",toJson (List.ofFn fun i => (f i).val+1)),("free",toJson ((free f).map fun i => i.val+1))])

open Xu.FlowFigures in
def inkFlowData : Json :=
  let vertex := fun v : Bool × Fin 5 => v.2.val + if v.1 then 5 else 0
  let ids := (List.finRange 3).flatMap fun t => (List.finRange 5).map fun i => (t,i)
  Json.mkObj [
    ("start",toJson (List.ofFn fun i => [((left.tail i).val : ℤ),(left.head i).val,first i])),
    ("full",toJson (List.ofFn fun i => [((Xu.FlowFigures.main.tail i).val : ℤ),
      (Xu.FlowFigures.main.head i).val,positive i])),
    ("binary",toJson (ids.map binary)),("ternary",toJson (ids.map ternary)),
    ("unit",toJson (List.ofFn unit)),("half",toJson (List.ofFn half)),
    ("paint",toJson (List.ofFn fun i => (colors i).val+1)),
    ("pet",toJson (ids.map fun i => [(vertex (arrows.tail i) : ℤ),vertex (arrows.head i),|values i|])),
    ("points",toJson (List.ofFn Xu.Grid.Flow.points)),
    ("arcs",toJson (List.ofFn fun i => [((Xu.Grid.Flow.arcs i).1.val : ℤ),(Xu.Grid.Flow.arcs i).2.val,
      Xu.Grid.Flow.amount i]))]

open Xu.Petersen in
def petActData : Json :=
  let idx := fun v : Site => v.2.val + if v.1 then 5 else 0
  let acts := (List.finRange 5).permutations.map fun row =>
    let p := fun i : Fin 5 => row[i.val]?.getD 0
    Json.mkObj [("p",toJson (row.map Fin.val)),("image",toJson (sites.map (idx ∘ move p)))]
  let pairs := sites.map fun v => [(pairEnds v).1.val,(pairEnds v).2.val]
  let rings := (List.range 8).map fun t =>
    let n := t+3
    [false,true].flatMap fun flip => (List.range n).map fun a =>
      (List.range n).map fun i => (if flip then a+n-i else a+i) % n
  Json.mkObj [("pairs",toJson pairs),("acts",toJson acts),("rings",toJson rings)]

open Xu.Circulant in
def cirStepsData : Json :=
  let shifts := (List.range 11).map fun i =>
    (List.finRange (i+2)).map (shiftRow (i+2))
  let cases := [[8,1,2],[8,1,5],[8,1,4],[8,1,3],[3,1],[4,1,2],[8,1,3,4],[8,2,4]]
  let fork := (List.finRange 3).flatMap fun x =>
    ((List.finRange 3).filter (fun y => decide (x = 0 ∧ y ≠ 0))).map fun y => [x.val,y.val]
  let ordered := (List.finRange 3).flatMap fun x =>
    ((List.finRange 3).filter (fun y => decide (x < y))).map fun y => [x.val,y.val]
  Json.mkObj [("shifts",toJson shifts),("cases",toJson cases),("fork",toJson fork),("ordered",toJson ordered)]

open Xu.Flags in
def semiData : Json :=
  let pts := (List.finRange 5).flatMap fun i => [false,true].map fun b => (i,b)
  let edges := (List.finRange 5).flatMap fun i =>
    ((List.finRange 5).filter (fun j => i < j)).map fun j => (i,j)
  let tbl := pts.map fun x => edges.map fun (i,j) => decide (folkInc x i j)
  let tri := triples.map fun (i,j,k) => [i.val,j.val,k.val]
  let sites := [false,true].flatMap fun b => (List.finRange 3).map fun i => (i,b)
  let prism := sites.map fun v => sites.map fun w => decide (∃ e, Xu.UGraph.prism711.ends e = s(v,w))
  let three := [some (0 : Fin 3),some 1,some 2,none]
  let isolate := three.map fun v => three.map fun w => decide (∃ e, Xu.UGraph.triangleIsolate.ends e = s(v,w))
  Json.mkObj [("points",toJson (pts.map fun (i,b) => (i.val,b))),
    ("pairs",toJson (edges.map fun (i,j) => (i.val,j.val))),("folk",toJson tbl),
    ("triples",toJson tri),("gray",toJson grayRows),("prism",toJson prism),("isolate",toJson isolate)]

open Xu.AtomExample in
def atomData : Json :=
  let showSet := fun l : List (Fin 5) => toJson (l.map Fin.val)
  let sets := vertices.map fun l => Json.mkObj [("set",showSet l),
    ("out",showSet (border false l)),("in",showSet (border true l))]
  Json.mkObj [("arcs",toJson (allArcs.map fun (a,b) => [a.val,b.val])),("sets",toJson sets)]

open Xu.Circulant in
def pairCutData : Json :=
  let points := List.finRange 8
  let pick := fun t : Finset (Fin 8) => (points.filter fun i => i ∈ t).map Fin.val
  Json.mkObj [("edges",toJson (points.flatMap fun x =>
      (points.filter fun y => decide (x < y) && relatives x y).map fun y => [x.val,y.val])),
    ("atoms",toJson ((List.finRange 4).map fun x =>
      let a : Fin 8 := ⟨x.val,by omega⟩
      Json.mkObj [("pair",toJson (pick (mates a))),("near",toJson (pick (opposite a))) ]))]

open Xu.Cayley in
def cayData : Json :=
  let l := List.finRange 6
  Json.mkObj [("mul",toJson (l.map fun i => l.map fun j => (Six.mul i j).val)),
    ("spin",toJson (l.map fun i => (Six.spin i).val)),
    ("perms",toJson (l.map fun i => (List.finRange 3).map fun j => (Six.element i j).val)),
    ("pairs",toJson ((List.finRange 8).map fun i => [(Eight.code i).1.val,(Eight.code i).2.val]))]

open Xu.Cayley Xu.Cayley.Frucht in
def frData : Json :=
  let s := List.finRange 24
  let ar : {m : ℕ} → Fin m → List Nat := fun i => [len i false,len i true]
  let t := fun _ : Fin 1 => Triangle.a
  let tag : Point Triangle.C 1 → Nat := fun p =>
    match p with
    | .site x => 4*x.toAdd.val
    | .arm x _ b j _ => 4*x.toAdd.val+1+b.toNat+j
  let reflectionData := (List.finRange 3).flatMap fun i =>
    let x := Multiplicative.ofAdd i
    ([.site x,center x 0 false,center x 0 true,.arm x 0 true 1 (by decide)] :
      List (Point Triangle.C 1)).map (fun v => tag (reflect t v))
  Json.mkObj [("perms",toJson (s.map fun i => (List.finRange 4).map fun k => (Four.element i k).val)),
    ("next",toJson (s.map fun i => (List.finRange 3).map fun k => (four_target i k).val)),
    ("lengths",toJson ((List.finRange 3).map ar)),
    ("reflect",toJson reflectionData)]

open Xu.UGraph.TwoFours in
def involData : Json :=
  let es := (List.finRange 6).map fun i => [(pair i).1.val,(pair i).2.val]
  let diffs := (List.finRange 2).flatMap fun b => (List.finRange 6).filterMap fun i =>
    if (b,i) ∈ steps then some [b.val,i.val] else none
  Json.mkObj [("edges",toJson es),("steps",toJson diffs)]

open Xu.Cayley.Small.Six in
def vt6Data : Json :=
  toJson ((List.range 1024).map fun i =>
    let t := Xu.Cayley.Small.Six.read i
    let stats := fun b => [out t b, into t b, closed t b]
    [stats false, stats true, (choices t false).map Fin.val, (choices t true).map Fin.val])

open Xu.Boxes in
def boxDemoData : Json :=
  Json.mkObj [("grids", toJson ((List.range 6).map fun i =>
      (List.range 6).map fun j => grid (i+3) (j+1))),
    ("belts", toJson ((List.range 4).map fun i =>
      (List.range (2^(i+1)-1)).map fun j => belt (i+2) (j+2))),
    ("tori",toJson ((List.range 64).map sixSteps))]

open Xu.Boxes.Counter in
def boxCutData : Json :=
  Json.mkObj [("sets", toJson (profiles.map fun k =>
      Json.arr #[toJson (selected k),toJson (border k),toJson (outer k),toJson (crossings k)])),
    ("vertex",toJson minVertex),("edge",toJson minEdge)]

open Xu.Cayley.Direct in
def boxRingData : Json := toJson ((List.range 8).map fun k =>
  Json.mkObj [("moves",toJson (board k)),("undirected",toJson (around k)),("directed",toJson (snake k))])

open Xu.Cayley.Swaps.Table in
def swapShowData : Json := Json.mkObj
  [("pairs",toJson (List.ofFn fun i => [(edge i).1.val,(edge i).2.val])),("sets",toJson (List.ofFn fun m => (options m).map Fin.val)),("rows",toJson (List.ofFn row))]

open Xu.Cayley.Alternating.Figure721 in
def altNetData : Json := Json.mkObj
  [("small",toJson (List.ofFn fun i => figures (small i))),
   ("large",toJson (List.ofFn fun i => figures (name i))),
   ("steps",toJson (List.ofFn fun i => List.ofFn fun j => (next i j).val)),
   ("triangle",toJson (List.ofFn fun i : Fin 3 => [(i+1).val,(i+2).val]))]

open Xu.Cayley.Swaps.Diagram in
def swapFamilyData : Json := Json.mkObj
  [("two",toJson (List.ofFn row2)),("three",toJson (List.ofFn row3)),
    ("star",toJson (List.ofFn fun i => (starOrder i).val)),
    ("bubble",toJson (List.ofFn fun i => (bubbleOrder i).val)),
    ("masks",toJson (List.ofFn fun i => (select i).val))]

open Xu.Replacement Xu.Replacement.Figure726 in
def portNetData : Json := Json.mkObj
  [("local",toJson (List.ofFn fun i => (Figure725.neighbors i).map Fin.val)),
   ("dest",toJson (List.ofFn fun x => List.ofFn fun i => (dest x i).val)),
   ("labels",toJson (List.ofFn fun x => List.ofFn fun i => (labels (x,i)).val)),
   ("other",toJson (List.ofFn fun x => List.ofFn fun i =>
     [(bridge (x,i)).1.val,(bridge (x,i)).2.val]))]

open Xu.Replacement.Figure726 in
def portCutData : Json := Json.mkObj
  [("edges",toJson (row.map fun (a,b) => [a,b])),("minima",toJson minima),
    ("single",toJson singletonCodes),("tri",toJson triangleCodes)]

open Xu.Cayley.Twist in
def rotateBitsData : Json := toJson ((List.finRange 8).map fun k =>
  [table (k.val+1) true, table (k.val+1) false])

open Xu.CubeRoutes.Example in
def portSwapData : Json := toJson ([false,true].map endpoints)

open Xu.CubeRoutes.Network in
def cubeNetData : Json := Json.mkObj [("ccc",toJson (table neighbors727)),
  ("hhc",toJson (table neighbors728)),("full",toJson (table neighborsFull))]

open Xu.Replacement.Double in
def cliqueNetData : Json := Json.mkObj [("orders",toJson (orders.map fun q => (q,supported q))),
  ("actions",toJson actions)]

def lexNetData : Json := toJson Xu.LexProduct.Example.matrix

open Xu.UGraph in
def distNetData : Json := toJson [DistanceTable.table Shrikhande.linked, DistanceTable.table Rook.linked]

open Xu.Polya.Four in
def polyaData : Json :=
  let s := List.finRange 6
  Json.mkObj [("ends",toJson (s.map fun e => ((ends e).1.val,(ends e).2.val))),
    ("rows",toJson ((List.finRange 24).map fun i =>
      Json.mkObj [("permutation",toJson ((List.finRange 4).map fun x => (perm i x).val)),
        ("action",toJson (s.map fun e => (move i e).val)),
        ("roots",toJson (s.map fun e => (root i e).val)),
        ("fixed",toJson (2 ^ cycles i))]))]

open Xu.HigmanSims in
def hsNetData : Json :=
  let vs := List.finRange 100
  Json.mkObj [("adj",toJson (vs.map fun x => ((vs.filter fun y => linked x y).map Fin.val))),
    ("actions",toJson ((List.finRange 10).map fun i =>
      Json.mkObj [("images",toJson (vs.map fun v => (applyTo i v).val)),
        ("order",toJson (turn i))]))]

open Xu.UGraph in
def dsNetData : Json :=
  let adj {n : ℕ} (f : Fin n → Fin n → Bool) :=
    let s := List.finRange n
    toJson (s.map fun x => (s.filter (f x)).map Fin.val)
  Json.mkObj [("a",adj Figure164A.linked),("b",adj Figure164B.linked),
    ("five",adj DegreeFiveGraph.linked),("seven",adj HoffmanSingleton.linked)]

open Xu.ThreeSample in
def triFlowData : Json :=
  toJson ([true, false].map fun k =>
    let vs := List.finRange 3
    let edges := vs.flatMap fun i => (List.finRange (Xu.ThreeSample.size k i)).map fun j =>
      (⟨i,j⟩ : Xu.ThreeSample.Edge k)
    Json.mkObj [
      ("lambda",toJson (lower k)),("sizes",toJson (vs.map (Xu.ThreeSample.size k))),
      ("rows",toJson ((Xu.ThreeSample.rows k).map fun r => Json.mkObj [
        ("pos",toJson (vs.map r.val)),("excess",toJson (vs.map (excess k r))),
        ("beta",toJson (vs.map (level k r))),("start",toJson (edges.map (before r))),
        ("lift",toJson (if ∀ i : Fin 3, level k r i = 0 then edges.map (after r) else []))]))])

open Xu.Kochol.Display in
def kwFlowData : Json :=
  let vs := List.finRange 5
  toJson (Xu.Kochol.Display.rows.map fun r => Json.mkObj [
    ("pair",toJson (vs.map fun i => [(r i).1.val,(r i).2.val])),
    ("sum",toJson (vs.map fun i => (step r i).val)),
    ("spoke",toJson (vs.map fun i => (spoke r i).val)),
    ("ok",toJson (vs.map (suited r)))])

open Xu.Flags.Cubic.ArrayNine in
def nineGridData : Json :=
  toJson (keys.map fun i => Json.mkObj [
    ("pair",toJson [i.1.val,i.2.val]),
    ("values",toJson (keys.map (residue i)))])

open Xu.Flags.Cubic.Eight in
def quatNetData : Json :=
  toJson (labels.map fun g => Json.mkObj [
    ("near",toJson (steps.map fun s => code (g*s))),
    ("image",toJson (code (Xu.Flags.Cubic.Eight.reverse g)))])

def orbitBoxData : Json :=
  toJson (Xu.Flags.Cubic.grids.map fun x => Json.mkObj [
    ("size",toJson (2*x.half)), ("order",toJson x.group), ("matrix",toJson x.weights)])

open Xu.Flags.Cubic.Sample24 in
def edgeWalkData : Json :=
  Json.mkObj [
    ("edges", toJson ((List.finRange 4).flatMap fun i => (List.finRange 9).map fun j =>
      let x := edge i j
      [node false x, node true x, key (step false x false), key (step false x true),
        key (step true x false), key (step true x true)])),
    ("returns", toJson ((List.finRange 4).map returns))]

def orbitAuditData : Json :=
  toJson (Xu.Flags.Cubic.Census.all.map fun x => Json.mkObj [
    ("matrix", toJson x.number), ("group", toJson x.group), ("slots", toJson x.slots),
    ("options", toJson x.options), ("tests", toJson (x.compareRows.map fun (n,a,b) => [n,a,b])),
    ("other", toJson x.remaining),
    ("cases", toJson (x.proofs.map fun p => Json.mkObj [
      ("split", toJson p.separate), ("rows", toJson p.rowMap),
      ("perm", toJson p.perm), ("shift", toJson p.shifts)]))])

open Xu.Flags.Cubic.Lift in
def grayLiftData : Json := Json.mkObj [
  ("ring", toJson ((List.finRange 8).map fun i => (Xu.Flags.Cubic.Lift.ring i).val)),
  ("sizes", toJson (examples.map fun p => (p,toString (54 * p ^ 28))))]

open Xu.Complexity.Stack.ThreeBits in
def satNetData : Json := toJson ([false,true].map fun b =>
  Json.mkObj [("rows",toJson (exampleRows b)),("answers",toJson (table b))])

open Xu.Complexity.Stack.Lanes Xu.Complexity.Stack.ThreeBits in
def tourLinesData : Json := toJson ([false,true].map fun b =>
  let n := (exampleRows b).length
  let N := total n 3
  let out := (List.range N).map fun i =>
    (List.range N).filter fun j => decide (followed b i j)
  let paths := (List.range 8).map fun i =>
    route b (decide (4 ≤ i)) (decide (2 ≤ i%4)) (decide (i%2 = 1))
  Json.mkObj [("arcs",toJson out),("paths",toJson paths)])

open Xu.UGraph.Recolor in
def twoMatchData : Json :=
  let rows (f : Fin 8 → Fin 8 → ℕ) := toJson (List.ofFn fun i => List.ofFn (f i))
  Json.mkObj [("edges",rows initial),("cases",toJson (List.ofFn fun i =>
    Json.mkObj [("pair",toJson (pair i)),("table",rows (finish i))]))]

open Xu.UGraph.SplitSeven in
def splitSevenData : Json :=
  toJson (List.ofFn fun i : Side =>
    let edges := List.ofFn fun j => ((edge i j).1.val,(edge i j).2.val)
    let rows := List.ofFn fun d => List.ofFn (showColor i d)
    Json.mkObj [("edges",toJson edges),("degree",toJson (List.ofFn (rank i))),("rows",toJson rows)])

open Xu.UGraph.Delayed in
def delayedData : Json :=
  let links := List.ofFn fun i => ((edge i).1.val,(edge i).2.val)
  let steps := List.ofFn fun i => Json.mkObj
    [("arcs",toJson (List.ofFn fun j => (row i j).val)),("colors",toJson (List.ofFn (result i)))]
  Json.mkObj [("links",toJson links),("vertices",toJson (List.ofFn label)),
    ("base",toJson (List.ofFn base)),("stages",toJson steps)]

open Xu.UGraph.ThreeTriangles in
def sixMapData : Json :=
  let points := List.ofFn pos
  let rows := [false,true].map fun d =>
    let edges := List.ofFn fun i : Link d => ((edge d i).1.val,(edge d i).2.val)
    let neighbors := List.ofFn fun i : Link d =>
      (List.finRange 10).filterMap fun v => if v ∈ common d i then some v.val else none
    Json.mkObj [("edges",toJson edges),("common",toJson neighbors),
      ("ink",toJson (List.ofFn fun i : Link d => (ink d i).val+1)),("number",toJson (heavy d).card)]
  Json.mkObj [("points",toJson points),("rows",toJson rows)]

open Xu.UGraph.ShortPlane in
def shortPlaneEntry (n : Nat) : Nat → Evidence → Json
  | 0, _ => Json.null
  | _+1, .circle p => Json.mkObj [("tour",toJson (0 :: (p ++ [0])))]
  | _+1, .blocks a b => Json.mkObj [("parts",toJson [List.ofFn a,List.ofFn b])]
  | k+1, .split x y u l =>
      Json.mkObj [("cut",toJson [x,y]),("left",toJson (side n x y u true)),
        ("right",toJson (side n x y u false)),("edges",toJson (options n x y u)),
        ("next",toJson (l.map (shortPlaneEntry n k)))]

open Xu.UGraph.ShortPlane in
def shortPlaneData : Json := toJson (diagrams.map fun p =>
  Json.mkObj [("n",toJson p.1),("frame",toJson (frame p.1)),
    ("counts",toJson (counts 7 p.2)),("start",shortPlaneEntry p.1 7 p.2)])

open Xu.Tiling Xu.Tiling.Packed in
def frameSheet (n : ℕ) (rows : List (ℕ × ℕ × ℕ × List Piece)) : Json := Id.run do
  let alphabet := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_".toList.toArray
  let write (s : String) (u : ℕ) := (s.push alphabet[u/64%64]!).push alphabet[u%64]!
  let mut data := ""
  for (m,w,h,ts) in rows do
    for i in [:m] do
      let a := fastSlot w i
      let b := fastSlot h i
      let mut extra := a/4096 + 4*(b/4096)
      let mut factor := 16
      data := write (write data a) b
      for t in ts do
        let side := fastSlot t.s i
        data := write data side
        extra := extra + factor*(side/4096)
        factor := 2*factor
      for _ in [:(if n == 18 then 4 else if n == 17 then 1 else 0)] do
        data := data.push alphabet[extra%64]!
        extra := extra/64
  return Json.mkObj [("n",toJson n),("data",toJson data)]

def frameCases : Json := toJson (Xu.Tiling.Frame.orders.map (fun row => frameSheet row.1 row.2))

open Xu.Tiling Xu.Tiling.Packed in
def squareSheet (n : ℕ) (rows : List (ℕ × ℕ × List Piece)) : Json := Id.run do
  let alphabet := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_".toList.toArray
  let write (s : String) (u : ℕ) := (s.push alphabet[u/64]!).push alphabet[u%64]!
  let mut data := ""
  for (m,w,ts) in rows do
    for i in [:m] do
      data := write data (fastSlot w i)
      for t in ts do
        data := write data (fastSlot t.s i)
  return Json.mkObj [("n",toJson n),("data",toJson data)]

def squareCases : Json := toJson (Xu.Tiling.Packed.orders.map (fun row => squareSheet row.1 row.2))

open Xu.Tiling Xu.Tiling.LevelSearch in
def bandsOrder {n m : Nat} (c : List Bands) (ts : Fin m → Template n)
    (bucket : Option (Bands → ℕ) := none) : Json :=
  let forms := List.ofFn fun i =>
    let t := ts i
    Json.mkObj [("w",toJson t.width),("h",toJson t.height),
      ("tiles",toJson (List.ofFn fun j =>
        let p := t.piece j
        [p.x,p.y,p.s]))]
  let idx := c.zipIdx
  let batches := match bucket with
    | none => [idx]
    | some key => (List.range 128).map fun k => idx.filter fun a => key a.1 == k
  let pairs := batches.flatMap fun batch =>
    batch.flatMap fun (a,y) =>
      let sameSize := (List.finRange m).filter fun i =>
        let t := ts i
        (t.width == a.width.toNat && t.height == a.height.toNat) ||
          (t.height == a.width.toNat && t.width == a.height.toNat)
      batch.filterMap fun (b,x) =>
        if compatible a b then
          sameSize.findSome? fun i =>
            (Template.motions.find? (fun f => (ts i).covers f a b)).map fun f =>
              Json.mkObj [("form",toJson i.val),("rows",toJson y),("cols",toJson x),
                ("swap",toJson f.swap),("lr",toJson f.lr),("ud",toJson f.ud)]
        else none
  let profiles := c.map fun s => Json.mkObj [("w",toJson s.width),("h",toJson s.height),
    ("lines",toJson s.intervals)]
  Json.mkObj [("n",toJson n),("forms",toJson forms),("pairs",toJson pairs),
    ("profiles",toJson profiles)]

open Xu.Tiling in
def tenCases : Json := bandsOrder AllTen.candidates AllTen.examples

open Xu.Tiling in
def bandsData : Json := toJson [
  bandsOrder Nine.candidates Nine.examples,
  bandsOrder Ten.candidates Ten.examples,
  bandsOrder Eleven.candidates Eleven.examples,
  bandsOrder Twelve.candidates Twelve.examples,
  bandsOrder Thirteen.candidates Thirteen.examples (some Thirteen.bucket)]

open Xu.Tiling Xu.Tiling.LevelSearch in
def axisSheet (n simple total : ℕ) (book : AxisIndex.Index)
    (exclude : ℕ → Bool := fun _ => false) : Json := Id.run do
  let mut sheets := #[]
  let mut groups := #[]
  let mut bad := #[]
  for i in [:total] do
    let t := AxisIndex.row n (book.codes i)
    if exclude i then
      let tiles := (List.ofFn t.piece).map fun p => [p.x,p.y,p.s]
      bad := bad.push (Json.mkObj [("slot",toJson i),("width",toJson t.width),
        ("height",toJson t.height),("tiles",toJson tiles)])
      continue
    let parts := (List.ofFn t.piece).mergeSort fun a b =>
      decide (a.y < b.y ∨ (a.y = b.y ∧ a.x ≤ b.x))
    let bands : Bands := ⟨t.width, t.height, parts.map fun p => (p.y,p.s)⟩
    let tag := book.schedule (AxisIndex.stamp bands)
    let r := AxisIndex.rows tag
    let c := AxisIndex.cols tag
    if AxisIndex.base tag == i && r*c > 1 then
      groups := groups.push [sheets.size,r,c]
    sheets := sheets.push (1,t.width,t.height,parts)
  return Json.mkObj [("simple",toJson simple),("groups",toJson groups),
    ("bad",toJson bad),("forms",frameSheet n sheets.toList)]

open Xu.Tiling in
def axisCasesData : Json := toJson [
  axisSheet 14 744 792 Fourteen.file,
  axisSheet 15 2609 2873 Fifteen.file,
  axisSheet 16 9016 10275 Sixteen.file fun i =>
    if h : i < 9019 then decide (⟨i,h⟩ ∈ Sixteen.invalid) else false]

open Xu.UGraph.ColorTable in
def totalTables : Json :=
  let rows {n : ℕ} (f : Fin n → Fin n → ℕ) := toJson (List.ofFn fun i => List.ofFn (f i))
  toJson [rows (allPairs 2), rows (allPairs 3), rows (allPairs 4), rows (allPairs 5),
    rows (allPairs 6),rows pair33,rows dense8,rows twoThree,rows threeFour,rows threeThree]

open Xu.UGraph in
def fanData : Json :=
  let edges := List.ofFn fun i => ((Figure68.L i).1.val,(Figure68.L i).2.val)
  let steps := List.ofFn fun t => List.ofFn (Figure68.progress t)
  let bundles := List.ofFn fun (m : Fin 5) => List.ofFn fun (i : Fin 3) =>
    List.ofFn fun (j : Fin (m.val+1)) => (Figure611.color (i,j)).val + 1
  Json.mkObj [("edges",toJson edges),("steps",toJson steps),("bundles",toJson bundles)]

open Xu in
def edgeColorData : Json :=
  let pentagon := List.ofFn fun i => (UGraph.Figure67.pentagon i).val + 1
  let pet := (List.finRange 3).flatMap fun i => List.ofFn fun j =>
    (UGraph.Figure67.pet (i,j)).val + 1
  let turns := List.ofFn fun (x : Fin 3) => List.ofFn fun (y : Fin 4) =>
    List.ofFn fun (i : Fin (Timetable.exampleP x y)) => (Timetable.slot ⟨x,y,i⟩).val + 1
  Json.mkObj [("pens",toJson [pentagon,pet]),("turns",toJson turns)]

open Xu in
def diagonalData : Json :=
  let colors := Diagonals.rows.map fun row => List.ofFn fun i => (Diagonals.colors row i).val + 1
  Json.mkObj [("points",toJson (List.ofFn Diagonals.points)),
    ("edges",toJson (List.ofFn fun i => ((Diagonals.edges i).1.val,(Diagonals.edges i).2.val))),
    ("rows",toJson colors)]

open Xu in
def kempeData : Json :=
  let blocks := List.ofFn fun (a : Fin 5) => List.ofFn fun (b : Fin 5) =>
    List.ofFn fun (i : Fin ((a.val+1)*(b.val+1))) => (Erdos.descendingBlocks i).val + 1
  Json.mkObj [("points",toJson (List.ofFn Kempe.points)),
    ("edges",toJson (List.ofFn fun i => ((Kempe.edges i).1.val,(Kempe.edges i).2.val))),
    ("initial",toJson (List.ofFn fun i => if i = 0 then 0 else (Kempe.initial i).val + 1)),
    ("finished",toJson (List.ofFn fun i => (Kempe.finished i).val + 1)),
    ("blocks",toJson blocks)]

open Xu in
def hajosData : Json :=
  let rows := List.ofFn fun (i : Fin 5) =>
    List.ofFn fun (j : Fin 5) => (Hajos.ink (i,j)).val + 1
  let cases := (List.range 6).flatMap fun a => (List.range 6).flatMap fun b =>
    (List.range 6).flatMap fun c => (List.range 6).flatMap fun d =>
      let s := a+b+c+d
      let e := 13-s
      if s ≤ 13 ∧ e ≤ 5 then [[a,b,c,d,e,a*b+b*c+c*d+d*e+e*a]] else []
  Json.mkObj [("colors",toJson rows),("cases",toJson cases)]

open Xu in
def matchingExamples : Json := Json.mkObj [
  ("sales",toJson [example522,problem551,problem552]),
  ("assignment",assignmentData),("jobs",jobExamples),("stable",stableData),
  ("hungarian",Json.arr #[
    matchingRecord Hungarian.fig514 Hungarian.initial514 false,
    matchingRecord Hungarian.fig515 Hungarian.initial515 false,
    matchingRecord Hungarian.left ∅ false,matchingRecord Hungarian.right ∅ false,
    matchingRecord Hungarian.right ∅ true]),
  ("latin",toJson (List.ofFn (fun k => List.ofFn fun i =>
    List.ofFn fun j => (LatinFive.solution k i j).val+1))),
  ("difference",Json.mkObj [
    ("graph",matchTable Figure513.table),
    ("M",toJson (arcIds Figure513.M)),
    ("flipped",toJson (arcIds Figure513.flipped)),
    ("path",toJson (Figure513.augment.edges.map Fin.val)),
    ("cycle",toJson (Figure513.square.edges.map Fin.val))]),
  ("twoArcs",toJson ([false,true].map fun e =>
    ((DGraph.twoArcs.tail e).val,(DGraph.twoArcs.head e).val))),
  ("torus",Json.mkObj [
    ("points",toJson (List.ofFn fun i : DominationSquare.I =>
      List.ofFn fun j : DominationSquare.I =>
        List.ofFn fun k =>
          let p := DominationSquare.closed (i,j) k
          (p.1.val,p.2.val))),
    ("solution",toJson ((((List.finRange 4).product (List.finRange 4)).filter (· ∈ DominationSquare.chosen)).map fun p => (p.1.val,p.2.val)))]),
  ("wheel",Json.mkObj [("edges",toJson (List.ofFn fun i =>
     ((Figure59.edges i).1.val,(Figure59.edges i).2.val))),
     ("sets",toJson [arcIds Figure59.first,arcIds Figure59.second])]),
  ("completion",Json.mkObj [("edges",toJson (List.ofFn fun i =>
     ((Figure510.edges i).1.val,(Figure510.edges i).2.val))),
     ("M",toJson (arcIds Figure510.M)),("U",toJson (arcIds Figure510.U)),
     ("covers",toJson [arcIds Figure510.left,arcIds Figure510.right])]),
  ("change",toJson (List.ofFn fun i =>
     (List.ofFn (fun e => ((Figure512.endpoints i e).1.val,(Figure512.endpoints i e).2.val)),
      [Figure512.rim.map (fun p => p.1.val),(Figure512.longer i).map (fun p => p.1.val)]))),
  ("barrier",barrierExample),
  ("petersen",petersenPairs),
  ("cover",Json.mkObj [("edges",toJson (List.ofFn fun e =>
     ((Figure57.edges e).1.val,(Figure57.edges e).2.val))),
     ("sets",toJson [arcIds Figure57.a,arcIds Figure57.b,arcIds Figure57.c]),
     ("matching",toJson (arcIds Figure57.m))]),
  ("boards",Json.arr #[dominoData 4 false,dominoData 8 false,dominoData 8 true]),
  ("hall",Json.arr #[matchTable Figure51.a,matchTable Figure51.b,
    matchTable Figure52.D,matchTable Figure53.D]),
  ("cubic",toJson Figure55.edges),
  ("rounds",toJson (Figure56.edges.zipWith (fun p i => [p.1.val,p.2.val,i]) Figure56.colors))]

open Xu in
def flowExamples : Json := Json.mkObj [
  ("tiling",tilingExamples),
  ("post",postmen),
  ("prices",Json.mkObj [
    ("example",costsData Figure419.T Figure419.b Figure419.π (some Figure419.book)
      (Figure419.T.purge Figure419.b Figure41.f) []),
    ("a",costsData TransportA.T TransportA.b TransportA.π none (TransportA.T.klein TransportA.b) []),
    ("b",costsData TransportB.T TransportB.b TransportB.π none (TransportB.T.klein TransportB.b)
      (List.range' 2 9))]),
  ("labelling",labellingExamples),
  ("book",flowData Figure41.network Figure41.f),
  ("exercise",flowData Problem411.network Problem411.f),
  ("unit",flowData Figure43.network Figure43.f),
  ("packing",toJson Figure43.routes),("split",splitExamples),
  ("fans",Json.mkObj [("four",toJson Figure413.arms),("six",toJson Figure414.arms),
    ("cycles",toJson Figure414.cycles)]),
  ("cube",Json.arr (([1,2,3,4,5].map cubeData).toArray)),
  ("figure412",toJson Figure412.arcs),
  ("parameters",Json.arr (((Parameters.records 12).map fun (n,d,k,l) =>
    Json.mkObj [("values",toJson [n,d,k,l]),("links",toJson (Parameters.bridges n d k l))]).toArray)),
  ("shortcut",Json.mkObj [("ends",numberedPairs Shortcut.D.ends),
    ("paths",toJson ((Shortcut.p :: Shortcut.L).map (fun p => p.edges.map Fin.val)))])]

open Xu.Pouring in
def jugData (a b c : ℕ) (schedule : List (State × ℕ)) (solution : List State) : Json :=
  let water (s : State) := [s.1,s.2.1,s.2.2]
  let states := schedule.map fun p =>
    Json.mkObj [("levels",toJson (water p.1)),("distance",toJson p.2),
      ("next",toJson ((pour a b c p.1).map water))]
  Json.mkObj [("caps",toJson [a,b,c]),("states",toJson states),
    ("solution",toJson (solution.map water))]

open Xu.RiverCrossing in
def crossingData : Json :=
  let bits (s : Bank) := [s.ferry,s.wolf,s.goat,s.cabbage]
  toJson ((plans Xu.RiverCrossing.origin 7).map fun path => (Xu.RiverCrossing.origin :: path).map bits)

open Xu.Pouring in
def puzzleData := Json.mkObj [("river",crossingData),("water",toJson [
  jugData 12 9 5 TwelveFive.schedule TwelveFive.solution,
  jugData 12 9 7 TwelveSeven.schedule [],
  jugData 8 5 3 EightThree.schedule EightThree.solution,
  jugData 8 5 7 EightSeven.schedule []])]

run_cmd Lean.Elab.Command.liftTermElabM do
  let path ← IO.getEnv "XUGRAPH_EXPORT"
  let some dir := path | throwError "XUGRAPH_EXPORT is unset"
  let names := (← IO.FS.readFile (dir ++ "/names")).trimAscii.toString.splitOn "\n"
  let roots := names.toArray.map String.toName
  let deps ← Audit.audit (← getEnv) roots
  let fourNames := #[``FourColor.theReducibility, ``FourColor.four_color_hypermap,
    ``FourColor.RealPlane.four_color_finite, ``Xu.UGraph.MapFour.four, ``Xu.UGraph.MapFour.points,
    ``Xu.UGraph.MapFour.cubic, ``Xu.UGraph.MapFour.fifth, ``Xu.UGraph.MapFour.plane_flow]
  for n in fourNames do
    let actual ← collectAxioms n
    let allowed := #[``propext, ``Quot.sound, ``Classical.choice]
    unless actual.all allowed.contains do
      throwError "unexpected dependency for {n}: {actual}"
    if roots.contains n then
      unless actual.size == (deps n).size && actual.all (deps n).contains do
        throwError "axiom audit mismatch for {n}"
  if (← IO.getEnv "XUGRAPH_CROSSCHECK") == some "1" then
    for n in roots do
      let expected ← collectAxioms n
      let actual := deps n
      unless actual.size == expected.size && expected.all actual.contains do
        throwError "axiom audit mismatch for {n}"
  let js ← roots.mapM fun n => exportOne deps n
  IO.FS.writeFile (dir ++ "/verified.json") (Json.arr js).compress
  IO.FS.writeFile (dir ++ "/drawings.json") diagrams.compress
  IO.FS.writeFile (dir ++ "/branches.json") branchFigures.compress
  IO.FS.writeFile (dir ++ "/subdivision.json") subdivisionRoutes.compress
  IO.FS.writeFile (dir ++ "/petersen.json") petersenViews.compress
  IO.FS.writeFile (dir ++ "/ramsey.json") ramseyDiagrams.compress
  IO.FS.writeFile (dir ++ "/figure126.json") figure126.compress
  IO.FS.writeFile (dir ++ "/networks.json") networks.compress
  IO.FS.writeFile (dir ++ "/tours.json") tours.compress
  IO.FS.writeFile (dir ++ "/matrices.json") matrixData.compress
  IO.FS.writeFile (dir ++ "/powers.json") powerExamples.compress
  IO.FS.writeFile (dir ++ "/figure25.json") figure25.compress
  IO.FS.writeFile (dir ++ "/alkanes.json") alkaneModels.compress
  IO.FS.writeFile (dir ++ "/vectors.json") vectorData.compress
  IO.FS.writeFile (dir ++ "/duals.json") dualFigures.compress
  IO.FS.writeFile (dir ++ "/grids.json") grids.compress
  IO.FS.writeFile (dir ++ "/dmp.json") dmpExamples.compress
  IO.FS.writeFile (dir ++ "/faces.json") faces33.compress
  IO.FS.writeFile (dir ++ "/circuit.json") circuitData.compress
  IO.FS.writeFile (dir ++ "/counts.json") countData.compress
  IO.FS.writeFile (dir ++ "/mst.json") mstData.compress
  IO.FS.writeFile (dir ++ "/paths.json") pathData.compress
  IO.FS.writeFile (dir ++ "/colors.json") colorData.compress
  IO.FS.writeFile (dir ++ "/listPens.json") listPensData.compress
  IO.FS.writeFile (dir ++ "/atlas.json") atlasData.compress
  IO.FS.writeFile (dir ++ "/race.json") raceData.compress
  IO.FS.writeFile (dir ++ "/tait.json") taitData.compress
  IO.FS.writeFile (dir ++ "/audit.json") auditData.compress
  IO.FS.writeFile (dir ++ "/rimInk.json") rimInkData.compress
  IO.FS.writeFile (dir ++ "/inkFlow.json") inkFlowData.compress
  IO.FS.writeFile (dir ++ "/petAct.json") petActData.compress
  IO.FS.writeFile (dir ++ "/cirSteps.json") cirStepsData.compress
  IO.FS.writeFile (dir ++ "/semi.json") semiData.compress
  IO.FS.writeFile (dir ++ "/atom.json") atomData.compress
  IO.FS.writeFile (dir ++ "/pairCut.json") pairCutData.compress
  IO.FS.writeFile (dir ++ "/cay.json") cayData.compress
  IO.FS.writeFile (dir ++ "/fr.json") frData.compress
  IO.FS.writeFile (dir ++ "/invol.json") involData.compress
  IO.FS.writeFile (dir ++ "/vt6.json") vt6Data.compress
  IO.FS.writeFile (dir ++ "/boxDemo.json") boxDemoData.compress
  IO.FS.writeFile (dir ++ "/boxCut.json") boxCutData.compress
  IO.FS.writeFile (dir ++ "/boxRing.json") boxRingData.compress
  IO.FS.writeFile (dir ++ "/swapShow.json") swapShowData.compress
  IO.FS.writeFile (dir ++ "/altNet.json") altNetData.compress
  IO.FS.writeFile (dir ++ "/swapFamily.json") swapFamilyData.compress
  IO.FS.writeFile (dir ++ "/portNet.json") portNetData.compress
  IO.FS.writeFile (dir ++ "/portCut.json") portCutData.compress
  IO.FS.writeFile (dir ++ "/rotateBits.json") rotateBitsData.compress
  IO.FS.writeFile (dir ++ "/portSwap.json") portSwapData.compress
  IO.FS.writeFile (dir ++ "/cubeNet.json") cubeNetData.compress
  IO.FS.writeFile (dir ++ "/cliqueNet.json") cliqueNetData.compress
  IO.FS.writeFile (dir ++ "/lexNet.json") lexNetData.compress
  IO.FS.writeFile (dir ++ "/distNet.json") distNetData.compress
  IO.FS.writeFile (dir ++ "/polya.json") polyaData.compress
  IO.FS.writeFile (dir ++ "/hsNet.json") hsNetData.compress
  IO.FS.writeFile (dir ++ "/dsNet.json") dsNetData.compress
  IO.FS.writeFile (dir ++ "/triFlow.json") triFlowData.compress
  IO.FS.writeFile (dir ++ "/kwFlow.json") kwFlowData.compress
  IO.FS.writeFile (dir ++ "/nineGrid.json") nineGridData.compress
  IO.FS.writeFile (dir ++ "/quatNet.json") quatNetData.compress
  IO.FS.writeFile (dir ++ "/orbitBox.json") orbitBoxData.compress
  IO.FS.writeFile (dir ++ "/edgeWalk.json") edgeWalkData.compress
  IO.FS.writeFile (dir ++ "/orbitAudit.json") orbitAuditData.compress
  IO.FS.writeFile (dir ++ "/grayLift.json") grayLiftData.compress
  IO.FS.writeFile (dir ++ "/satNet.json") satNetData.compress
  IO.FS.writeFile (dir ++ "/tourLines.json") tourLinesData.compress
  IO.FS.writeFile (dir ++ "/twoMatch.json") twoMatchData.compress
  IO.FS.writeFile (dir ++ "/delayed.json") delayedData.compress
  IO.FS.writeFile (dir ++ "/splitSeven.json") splitSevenData.compress
  IO.FS.writeFile (dir ++ "/sixMap.json") sixMapData.compress
  IO.FS.writeFile (dir ++ "/shortPlane.json") shortPlaneData.compress
  IO.FS.writeFile (dir ++ "/frameCases.json") frameCases.compress
  IO.FS.writeFile (dir ++ "/squareCases.json") squareCases.compress
  IO.FS.writeFile (dir ++ "/tenCases.json") tenCases.compress
  IO.FS.writeFile (dir ++ "/bands.json") bandsData.compress
  IO.FS.writeFile (dir ++ "/axisCases.json") axisCasesData.compress
  IO.FS.writeFile (dir ++ "/totalTables.json") totalTables.compress
  IO.FS.writeFile (dir ++ "/fan.json") fanData.compress
  IO.FS.writeFile (dir ++ "/edgeColors.json") edgeColorData.compress
  IO.FS.writeFile (dir ++ "/diagonals.json") diagonalData.compress
  IO.FS.writeFile (dir ++ "/pathColors.json") pathTables.compress
  IO.FS.writeFile (dir ++ "/kempe.json") kempeData.compress
  IO.FS.writeFile (dir ++ "/hajos.json") hajosData.compress
  IO.FS.writeFile (dir ++ "/matching.json") matchingExamples.compress
  IO.FS.writeFile (dir ++ "/flows.json") flowExamples.compress
  IO.FS.writeFile (dir ++ "/puzzles.json") puzzleData.compress
