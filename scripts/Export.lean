import XuGraph
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Data.String.Basic
import Lean

open Lean

def exportOne (n : Name) : MetaM Json := do
  let env ← getEnv
  let some ci := env.find? n | throwError "unknown declaration {n}"
  let some mod := env.getModuleIdxFor? n | throwError "unknown module for {n}"
  let some spans ← findDeclarationRanges? n | throwError "no source range for {n}"
  let ax ← collectAxioms n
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

run_cmd Lean.Elab.Command.liftTermElabM do
  let path ← IO.getEnv "XUGRAPH_EXPORT"
  let some dir := path | throwError "XUGRAPH_EXPORT is unset"
  let names := (← IO.FS.readFile (dir ++ "/names")).trimAscii.toString.splitOn "\n"
  let js ← names.toArray.mapM fun n => exportOne n.toName
  IO.FS.writeFile (dir ++ "/verified.json") (Json.arr js).compress
  IO.FS.writeFile (dir ++ "/drawings.json") diagrams.compress
  IO.FS.writeFile (dir ++ "/petersen.json") petersenViews.compress
  IO.FS.writeFile (dir ++ "/ramsey.json") ramseyDiagrams.compress
  IO.FS.writeFile (dir ++ "/figure126.json") figure126.compress
  IO.FS.writeFile (dir ++ "/networks.json") networks.compress
  IO.FS.writeFile (dir ++ "/tours.json") tours.compress
  IO.FS.writeFile (dir ++ "/matrices.json") matrixData.compress
  IO.FS.writeFile (dir ++ "/powers.json") powerExamples.compress
  IO.FS.writeFile (dir ++ "/figure25.json") figure25.compress
  IO.FS.writeFile (dir ++ "/alkanes.json") alkaneModels.compress
