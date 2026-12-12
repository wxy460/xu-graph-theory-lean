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

run_cmd Lean.Elab.Command.liftTermElabM do
  let path ← IO.getEnv "XUGRAPH_EXPORT"
  let some dir := path | throwError "XUGRAPH_EXPORT is unset"
  let names := (← IO.FS.readFile (dir ++ "/names")).trimAscii.toString.splitOn "\n"
  let js ← names.toArray.mapM fun n => exportOne n.toName
  IO.FS.writeFile (dir ++ "/verified.json") (Json.arr js).compress
