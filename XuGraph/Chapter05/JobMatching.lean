import XuGraph.Chapter05.JobSequence
import XuGraph.Chapter01.Topological

namespace Xu.Assignment.Jobs

open Finset
variable {n : ℕ} {M : Finset (Edge (n+1))} {p : Order n} {s z : Fin (n+1)}

def links (M : Finset (Edge (n+1))) : DGraph (Fin (n+1)) M := ⟨inferInstance,Subtype.val⟩

theorem link_arc (x y : Fin (n+1)) : (links M).Arc x y ↔ (x,y) ∈ M := by
  constructor
  · rintro ⟨e,rfl'⟩
    exact (show e.val = (x,y) from rfl') ▸ e.property
  exact fun h => ⟨⟨_,h⟩,rfl⟩

theorem Reduced.size (h : Reduced s z M) : M.card = n := by
  have u := ((Ports.free _ _ _).mp h.1).1
  rw [← card_image_of_injOn u,h.2.1,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
    Nat.add_sub_cancel]

theorem transitions_acyclic (h : IsDiagonal p) :
    Chain.Acyclic (links (transitions p)).step := by
  let f := Equiv.ofBijective p h
  apply (links _).acyclic_of_order f.symm
  intro x y a
  obtain ⟨i,_,u⟩ := mem_image.mp ((link_arc x y).mp a)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj u
  change f.symm (f i.castSucc) < f.symm (f i.succ)
  simp

theorem Reduced.ranks (h : Reduced s z M) (f : Equiv.Perm (Fin (n+1)))
    (rise : ∀ e ∈ M, f e.1 < f e.2) :
    f s = 0 ∧ f z = Fin.last n ∧ ∀ e ∈ M, (f e.1).val + 1 = (f e.2).val := by
  obtain ⟨l,r⟩ := (Ports.free _ _ _).mp h.1
  have x := sum_erase_add univ (fun i => (f i).val) (mem_univ z)
  have y := sum_erase_add univ (fun i => (f i).val) (mem_univ s)
  rw [← h.2.1,sum_image l] at x
  rw [← h.2.2,sum_image r] at y
  simp only at x y
  have le : ∀ e ∈ M, (f e.1).val + 1 ≤ (f e.2).val := rise
  have low := sum_le_sum le
  rw [sum_add_distrib,sum_const,smul_eq_mul,h.size,mul_one] at low
  refine ⟨Fin.ext ?_,Fin.ext ?_,(sum_eq_sum_iff_of_le le).mp ?_⟩
  · simp only [Fin.val_zero]
    omega
  · simp only [Fin.val_last]
    omega
  rw [sum_add_distrib,sum_const,smul_eq_mul,h.size,mul_one]
  omega

theorem Reduced.realize (h : Reduced s z M) (a : Chain.Acyclic (links M).step) :
    ∃ p : Order n, IsDiagonal p ∧ p 0 = s ∧ p (Fin.last n) = z ∧ transitions p = M := by
  obtain ⟨g,k⟩ := (links M).topological_order a
  let f := g.trans (Fin.castOrderIso (show (links M).order = n+1 by
    simp [DGraph.order])).toEquiv
  have rise : ∀ e ∈ M, f e.1 < f e.2 :=
    fun e he => k _ _ ((link_arc _ _).mpr he)
  obtain ⟨hs,hz,eq⟩ := h.ranks f rise
  refine ⟨f.symm,f.symm.bijective,(f.symm_apply_eq.mpr hs.symm),
    f.symm_apply_eq.mpr hz.symm,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · intro e he
    have u := eq e he
    let i : Fin n := ⟨(f e.1).val,by omega⟩
    refine mem_image.mpr ⟨i,mem_univ _,Prod.ext ?_ ?_⟩
    · exact f.symm_apply_eq.mpr (Fin.ext rfl)
    exact f.symm_apply_eq.mpr (Fin.ext u)
  rw [h.size,transitions_card f.symm.bijective]

theorem Reduced.realizable_iff (h : Reduced s z M) :
    (∃ p : Order n, IsDiagonal p ∧ p 0 = s ∧ p (Fin.last n) = z ∧ transitions p = M) ↔
      Chain.Acyclic (links M).step := by
  refine ⟨?_,h.realize⟩
  rintro ⟨p,u,_,_,rfl⟩
  exact transitions_acyclic u

theorem restricted_bound {W : Type*} [AddCommMonoid W] [LE W] (t : Board (n+1) W)
    (h : IsDiagonal p) (f : Follows t p) {b : W}
    (lower : ∀ N, Reduced (p 0) (p (Fin.last n)) N →
      (∀ e ∈ N, Arc t e.1 e.2) → b ≤ weight t N) :
    b ≤ cost t p := by
  rw [← transitions_weight t h]
  exact lower _ (reduced h) (all_arcs.mp f)

end Xu.Assignment.Jobs
