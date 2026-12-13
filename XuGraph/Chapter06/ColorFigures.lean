import XuGraph.Chapter06.Brooks
import XuGraph.Chapter06.ColorCheck
import XuGraph.Chapter03.Wheels

namespace Xu.UGraph

theorem polygon_chi (n : ℕ) :
    (Odd (n+3) → (cycleGraph (n+2)).HasChromaticNumber 3) ∧
    (Even (n+3) → (cycleGraph (n+2)).HasChromaticNumber 2) := by
  have c : (cycleGraph (n+2)).CycleGraph :=
    ⟨(cycleGraph _).diameter_finite.mp (by rw [cycle_diameter];simp),cycle_regular _⟩
  have m : (cycleGraph (n+2)).order = n+3 := Fintype.card_fin _
  exact ⟨fun h => c.three (Wheel.simple_rim _) (m.symm ▸ h),
    fun h => c.even (Wheel.simple_rim _) (m.symm ▸ h)⟩

namespace Figure61

def pentagonColor : Fin 5 → Fin 3 := ![0,1,2,0,1]
def petersenColor : Bool × Fin 5 → Fin 3 :=
  fun ⟨b,i⟩ => if b then ![2,0,0,1,2] i else ![0,2,1,0,1] i

theorem colors : (cycleGraph 4).Proper 3 pentagonColor ∧ petersen.Proper 3 petersenColor := by
  unfold Proper Adj
  decide +kernel

theorem five : (cycleGraph 4).HasChromaticNumber 3 :=
  (polygon_chi 2).1 ⟨2,rfl⟩

theorem outer : ¬ petersen.Colorable 2 := by
  have a : ∀ x y, (cycleGraph 4).Adj x y → petersen.Adj (false,x) (false,y) := by
    unfold Adj
    decide +kernel
  exact fun c => (has_chi_succ.mp five).2 (c.pull (fun x => (false,x)) (fun _ _ => a _ _))

theorem three : petersen.HasChromaticNumber 3 := by
  obtain ⟨s,d,_,t⟩ := petersen_girth
  have b := petersen.regular_max d
  have c := petersen.diameter_finite.mp (by rw [t];simp)
  have n : ¬petersen.Complete := by
    intro h
    rw [complete_max h,petersen_counts.1] at b
    contradiction
  have o : ¬(petersen.CycleGraph ∧ Odd petersen.order) := by
    rintro ⟨h,_⟩
    rw [petersen.regular_max h.2] at b
    contradiction
  have q := brooks s c n o
  rw [b] at q
  exact has_chi_succ.mpr ⟨q,outer⟩

end Figure61
end Xu.UGraph
