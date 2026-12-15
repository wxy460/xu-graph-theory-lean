import XuGraph.Chapter04.ThirteenModels
import Mathlib.Data.List.FinRange

namespace Xu.Tiling.Thirteen
open Frame

set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 16000

theorem different : Function.Injective (code ∘ examples) := by
  rw [← List.nodup_ofFn]
  decide +kernel

theorem all_short : ∀ i j,
    ((examples i).piece j).s < (examples i).width ∧
      ((examples i).piece j).s < (examples i).height := by decide +kernel

end Xu.Tiling.Thirteen
