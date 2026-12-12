import XuGraph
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
    | .inductInfo _ => "structure"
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

run_cmd Lean.Elab.Command.liftTermElabM do
  let path ← IO.getEnv "XUGRAPH_EXPORT"
  let some dir := path | throwError "XUGRAPH_EXPORT is unset"
  let names := (← IO.FS.readFile (dir ++ "/names")).trimAscii.toString.splitOn "\n"
  let js ← names.toArray.mapM fun n => exportOne n.toName
  IO.FS.writeFile (dir ++ "/verified.json") (Json.arr js).compress
  IO.FS.writeFile (dir ++ "/drawings.json") diagrams.compress
  IO.FS.writeFile (dir ++ "/petersen.json") petersenViews.compress
  IO.FS.writeFile (dir ++ "/ramsey.json") ramseyDiagrams.compress
