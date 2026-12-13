import XuGraph.Chapter06.KYBoundary

namespace Xu.KY
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {G : SimpleGraph V} {S R T A B : Finset V} {x y z : V}

variable {u v : V}

theorem Failure.five (b : Failure G S) : 4 < #S := by
  have o := b.order
  have p := b.sparse S (Subset.refl _) (card_pos.mp (by omega))
  have r : #S * 3 ≤ #(pairs G S) := by
    rw [deg_sum,← sum_const_nat (f := fun _ : V => (3 : ℕ)) (fun _ _ => rfl)]
    exact sum_le_sum fun _ i => b.min i
  unfold pot at p
  omega

theorem two_more (h : x ∉ S) (i : u ∈ S) (j : v ∈ S) (d : u ≠ v)
    (a : G.Adj x u) (c : G.Adj x v) : pot G (insert x S) ≤ pot G S - 2 := by
  let E : Finset (V × V) := {(x,u),(u,x),(x,v),(v,x)}
  have n : #E = 4 := by simp [E,a.ne,a.ne.symm,c.ne,c.ne.symm,d]
  have r : Disjoint E (pairs G S) := by
    apply disjoint_left.mpr
    rintro p t
    simp only [E,mem_insert,mem_singleton] at t
    rcases t with rfl|rfl|rfl|rfl <;> simp [mem_pairs,h]
  have l : E ⊆ pairs G (insert x S) := by
    simp [E,insert_subset_iff,mem_pairs,i,j,a,a.symm,c,c.symm]
  have k := card_le_card (union_subset l (pairs_mono (subset_insert x S)))
  rw [card_union_of_disjoint r,n] at k
  unfold pot
  rw [card_insert_of_notMem h]
  omega

theorem Failure.unique_tri (b : Failure G S) (i : x ∈ S) (j : y ∈ S)
    (t : G.Adj x y) (m : u ∈ S) (n : v ∈ S)
    (a : G.Adj x u) (c : G.Adj y u) (g : G.Adj x v) (e : G.Adj y v) : u = v := by
  by_contra d
  change u ≠ v at d
  have p : pot G {x,y} ≤ 14 := by
    have h : ({(x,y),(y,x)} : Finset _) ⊆ pairs G {x,y} := by
      simp [insert_subset_iff,mem_pairs,t,t.symm]
    have l := card_le_card h
    rw [card_pair (by simp [t.ne])] at l
    unfold pot
    rw [card_pair t.ne]
    omega
  have h := two_more (S := {x,y}) (by simp [a.ne.symm,c.ne.symm]) (by simp) (by simp)
    t.ne a.symm c.symm
  have k := two_more (S := {u,x,y}) (by simp [g.ne.symm,e.ne.symm,d.symm]) (by simp) (by simp)
    t.ne g.symm e.symm
  have size : #({v,u,x,y} : Finset V) = 4 := by
    simp [a.ne.symm,c.ne.symm,g.ne.symm,e.ne.symm,d.symm,t.ne]
  have r : ({v,u,x,y} : Finset V) ⊂ S := by
    have r : ({v,u,x,y} : Finset V) ⊆ S := by simp [insert_subset_iff,i,j,m,n]
    exact ⟨r,fun w => (not_le_of_gt b.five) ((card_le_card w).trans_eq size)⟩
  have q := b.six r (by omega)
  omega

theorem third (l : #(hood G S x) = 3) (i : y ∈ S) (j : z ∈ S) (d : y ≠ z)
    (a : G.Adj x y) (c : G.Adj x z) :
    ∃ u ∈ S, G.Adj x u ∧ u ≠ y ∧ u ≠ z ∧ hood G S x = {y,z,u} := by
  have m : y ∈ hood G S x := in_hood.mpr ⟨i,a⟩
  have n : z ∈ (hood G S x).erase y := mem_erase.mpr ⟨d.symm,in_hood.mpr ⟨j,c⟩⟩
  have p := card_erase_add_one m
  have q := card_erase_add_one n
  obtain ⟨u,h⟩ := card_eq_one.mp (show #(((hood G S x).erase y).erase z) = 1 by omega)
  have r := mem_erase.mp (h.symm ▸ mem_singleton_self u : u ∈ ((hood G S x).erase y).erase z)
  obtain ⟨e,f⟩ := mem_erase.mp r.2
  refine ⟨u,(in_hood.mp f).1,(in_hood.mp f).2,e,r.1,?_⟩
  rw [← h,insert_erase n,insert_erase m]

end
end Xu.KY
