import XuGraph.Chapter04.LevelChecks
import XuGraph.Chapter04.LevelBound
import XuGraph.Chapter04.TileFigures
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Finite.Range

namespace Xu.Tiling.Squared
open Finset LevelSearch
noncomputable section
variable {E V : Type*} [Fintype E] {R : Squared E} {n : ℕ}

namespace Wiring
variable (L : R.Wiring V) [LinearOrder V] (r : V ≃o Fin (n+1))

def index (i : E) : Arc := ((r (L.graph.tail i)).val,(r (L.graph.head i)).val)

def indexed := univ.image (L.index r)

def positions (i : ℕ) := if h : i ≤ n then L.y (r.symm ⟨i,Nat.lt_succ_of_le h⟩) else 0

theorem positions_label (v : V) : L.positions r (r v).val = L.y v := by
  rw [positions,dif_pos (Nat.le_of_lt_succ (r v).isLt)]
  simp

theorem gap_index (i) : gap (L.positions r) (L.index r i) = R.current i := by
  rw [gap,index]
  simp only [L.positions_label,L.y_tail,L.y_head,Tile.bottom,current,add_sub_cancel_left]

theorem inj_index (p : R.Perfect) : Function.Injective (L.index r) := by
  intro i j a
  exact p ((L.gap_index r i).symm.trans (by rw [a,L.gap_index];rfl))

theorem different (p : R.Perfect) : Set.InjOn (gap (L.positions r)) ↑(L.indexed r) := by
  intro i m j k h
  obtain ⟨u,_,rfl⟩ := mem_image.mp m
  obtain ⟨v,_,rfl⟩ := mem_image.mp k
  rw [L.gap_index,L.gap_index] at h
  exact congrArg _ (p h)

theorem position_endpoints (a : StrictMono L.y) :
    (r L.source).val = 0 ∧ (r L.sink).val = n := by
  have m (v) : r L.source ≤ r v ∧ r v ≤ r L.sink := by
    rw [r.le_iff_le,r.le_iff_le,← a.le_iff_le,← a.le_iff_le,L.y_source,L.y_sink]
    exact L.y_le v
  have l := (m (r.symm 0)).1
  have u := (m (r.symm (Fin.last n))).2
  rw [r.apply_symm_apply] at l u
  exact ⟨Nat.eq_zero_of_le_zero l,le_antisymm (Nat.le_of_lt_succ (r L.sink).isLt) u⟩

theorem interior (a : StrictMono L.y) {i} (b : 0 < i) (k : i < n) :
    ∃ v, (r v).val = i ∧ v ≠ L.source ∧ v ≠ L.sink := by
  obtain ⟨v,e⟩ := r.surjective ⟨i,k.trans (Nat.lt_succ_self n)⟩
  have t : (r v).val = i := congrArg Fin.val e
  obtain ⟨s,u⟩ := L.position_endpoints r a
  exact ⟨v,t,by rintro rfl;omega,by rintro rfl;omega⟩

theorem shape {limit : ℕ} (p : R.Perfect) (a : StrictMono L.y) (k : R.order ≤ limit) :
    Plausible n (L.indexed r) limit := by
  have t := (L.inj_index r p).injOn (s := ↑(univ : Finset E))
  refine ⟨by rw [indexed,card_image_of_injOn t,card_univ];exact k,?_,?_⟩
  · intro i m
    obtain ⟨j,_,rfl⟩ := mem_image.mp m
    exact ⟨r.strictMono (a.lt_iff_lt.mp (L.increasing j)),
      Nat.le_of_lt_succ (r (L.graph.head j)).isLt⟩
  intro i s u
  obtain ⟨v,rfl,m,h⟩ := L.interior r a s u
  have z (x : V) : (r x).val = (r v).val ↔ x = v := (Fin.val_inj).trans r.injective.eq_iff
  dsimp only
  rw [card_filter,card_filter,indexed,sum_image t,sum_image t]
  simp only [index,z]
  have d := L.branching p m h
  rw [DGraph.degree,add_comm] at d
  exact ⟨L.pos_in m,L.pos_out h,d⟩

theorem harmonic (p : R.Perfect) (a : StrictMono L.y) :
    Harmonic n (L.indexed r) (L.positions r) := by
  intro i s u
  obtain ⟨v,rfl,m,h⟩ := L.interior r a s u
  have z (x : V) : (r x).val = (r v).val ↔ x = v := (Fin.val_inj).trans r.injective.eq_iff
  rw [indexed,sum_image (L.inj_index r p).injOn]
  simp only [term,L.gap_index]
  simp only [index,z]
  exact L.internal m h

variable [Fintype V]

theorem large (p : R.Perfect) (a : StrictMono L.y) : 9 ≤ R.order := by
  by_contra! b
  have m : R.order ≤ 8 := by omega
  have t := L.vertex_bound p
  haveI := L.graph.vertices
  have f : 0 < Fintype.card V := Fintype.card_pos
  obtain ⟨j,g⟩ := Nat.exists_eq_succ_of_ne_zero f.ne'
  let e := (Fintype.orderIsoFinOfCardEq V g).symm
  have h := L.shape e p a m
  have l : 2 ≤ j := by
    by_contra! n
    have u : L.indexed e ⊆ {(0,1)} := by
      intro w i
      have k := h.ordered w i
      exact mem_singleton.mpr (Prod.ext (by dsimp;omega) (by dsimp;omega))
    have r := card_le_card u
    rw [indexed,card_image_of_injOn (L.inj_index e p).injOn,card_univ,card_singleton] at r
    have := R.count
    omega
  exact impossible l (by omega) h (L.harmonic e p a) (L.different e p)

end Wiring

theorem nine (p : R.Perfect) : 9 ≤ R.order := by
  classical
  letI : Fintype (Set.range R.ordinate) := Fintype.ofFinite _
  exact R.levels.large p fun _ _ h => h

theorem minimum : IsLeast {n | ∃ (R : Squared (Fin n)), R.Perfect} 9 := by
  refine ⟨⟨Figure429.rectangle,Figure429.perfect⟩,?_⟩
  rintro n ⟨R,p⟩
  simpa [order] using nine p

end
end Xu.Tiling.Squared
