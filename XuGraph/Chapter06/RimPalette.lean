import XuGraph.Chapter06.TwoRim

namespace Xu.RimPalette
open UGraph

abbrev Ink := Fin 4

def tuples : (n : ℕ) → List (Fin n → Ink)
  | 0 => [Fin.elim0]
  | n+1 => (List.finRange 4).flatMap fun c => (tuples n).map (Fin.cons c)

theorem all {n} (f : Fin n → Ink) : f ∈ tuples n := by
  induction n with
  | zero => exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ n h =>
    rw [tuples,List.mem_flatMap]
    exact ⟨f 0,List.mem_finRange _,List.mem_map.mpr ⟨Fin.tail f,h _,Fin.cons_self_tail f⟩⟩

def table (n : ℕ) := (tuples (n+1)).filter fun f => decide (∀ i, f i ≠ f (i+1))

def free {n : ℕ} (f : Fin n → Ink) := (List.finRange 4).filter fun a => decide (∀ i, f i ≠ a)

theorem proper {n : ℕ} (f : Fin (n+1) → Ink) :
    f ∈ table n ↔ (cycleGraph n).Proper 4 f := by
  simp only [table,List.mem_filter,all,true_and,decide_eq_true_eq]
  refine ⟨?_,fun h e => h _ _ ⟨e,rfl⟩⟩
  rintro h u v ⟨e,m⟩
  change s(e,e+1) = s(u,v) at m
  rcases Sym2.eq_iff.mp m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h e
  exact (h e).symm

theorem available {n : ℕ} (f : Fin (n+1) → Ink) (a : Ink) :
    (cycleGraph n).apex.Proper 4 (fun v => v.elim a f) ↔ f ∈ table n ∧ a ∈ free f := by
  simp only [proper,free,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
  refine ⟨fun m => ⟨fun x y h => m _ _ (((cycleGraph _).apex_adj x y).mpr h),
    fun i => (m _ _ ((cycleGraph _).apex_link i)).symm⟩,?_⟩
  rintro ⟨m,q⟩ u v ⟨e|i,h⟩
  · change s(some e,some (e+1)) = s(u,v) at h
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact m _ _ ⟨e,rfl⟩
    exact (m _ _ ⟨e,rfl⟩).symm
  change s(none,some i) = s(u,v) at h
  rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (q i).symm
  exact q i

def profile (n : ℕ) :=
  ((table n).length, ((table n).filter fun f => (free f).isEmpty).length)

set_option maxHeartbeats 4500000
set_option maxRecDepth 6000

theorem profiles : [1,2,3,4].map profile = [(12,0),(24,0),(84,24),(240,120)] := by
  decide +kernel

theorem distinct : ∀ i : Fin 4, ((table (i.val+1)).map List.ofFn).Nodup := by
  decide +kernel

end Xu.RimPalette
