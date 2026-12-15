import XuGraph.Chapter07.TetrahedronCodes

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace Replacement

namespace Figure726

def get (i : ℕ) : T := (Equiv.ofBijective index numbering_order).symm
  ⟨i%12,Nat.mod_lt _ (by decide)⟩

theorem index_get {i : ℕ} (h : i < 12) : (index (get i)).val = i := by
  change ((Equiv.ofBijective index numbering_order) _).val = _
  rw [get,Equiv.apply_symm_apply]
  exact Nat.mod_eq_of_lt h

theorem get_index (a : T) : get (index a).val = a :=
  numbering_order.injective (Fin.ext (index_get (index a).isLt))

def link (a : ℕ × ℕ) := s(get a.1,get a.2)

theorem rows {p : ℕ × ℕ} (h : p ∈ row) :
    product.Adj (get p.1) (get p.2) := by
  obtain ⟨i,j⟩ := format.2 p h
  rw [adjacent,index_get (i.trans j),index_get j]
  exact .inl h

theorem distinct {p q : ℕ × ℕ} (i : p ∈ row) (j : q ∈ row) (e : link p = link q) : p = q := by
  obtain ⟨a,b⟩ := format.2 _ i
  obtain ⟨c,d⟩ := format.2 _ j
  have r := congrArg (Sym2.map (fun x => (index x).val)) e
  simp only [link,Sym2.map_mk,index_get (a.trans b),index_get b,index_get (c.trans d),
    index_get d,Sym2.eq_iff] at r
  rcases r with ⟨l,t⟩|⟨l,t⟩
  · exact Prod.ext l t
  omega

theorem crosses (k : Fin 4096) (p : ℕ × ℕ) (i : p ∈ row) :
    p ∈ crossing k.val ↔ ¬(get p.1 ∈ chosen k ↔ get p.2 ∈ chosen k) := by
  obtain ⟨a,b⟩ := format.2 _ i
  simp only [crossing,List.mem_filter,i,true_and,bne_iff_ne,marked,index_get (a.trans b),index_get b]
  exact not_congr Bool.eq_iff_iff

theorem edge_image (k : Fin 4096) :
    (crossing k.val).toFinset.image link =
      (product.cutFin (chosen k)).image product.ends := by
  ext t
  simp only [mem_image,List.mem_toFinset,UGraph.mem_cutFin]
  constructor
  · rintro ⟨p,i,rfl⟩
    have j := (List.mem_filter.mp i).1
    obtain ⟨e,h⟩ := rows j
    exact ⟨e,(product.sides h).mpr ((crosses k p j).mp i),h⟩
  rintro ⟨e,h,rfl⟩
  obtain ⟨p,i,q,j,e'⟩ := h
  rcases (adjacent p q).mp ⟨e,e'⟩ with r|r
  · refine ⟨_,(crosses k _ r).mpr ?_,?_⟩
    · simp only [get_index]
      exact fun a => j (a.mp i)
    simp [link,get_index,e']
  refine ⟨_,(crosses k _ r).mpr ?_,?_⟩
  · simp only [get_index]
    exact fun a => j (a.mpr i)
  simp only [link,get_index,e']
  exact Sym2.eq_swap ..

theorem cut_card (k : Fin 4096) :
    (product.cutFin (chosen k)).card = (crossing k.val).length := by
  have s : product.Simple := simple ports _ (is_clique A).1.1 (is_clique B).1
  rw [← card_image_of_injective _ s.2,← edge_image,card_image_of_injOn,
    List.toFinset_card_of_nodup (show (crossing k.val).Nodup from format.1.filter _)]
  intro p i q j e
  exact distinct (List.mem_filter.mp (List.mem_toFinset.mp i)).1
    (List.mem_filter.mp (List.mem_toFinset.mp j)).1 e

theorem test_minimum (k : Fin 4096) (l : k.val < 2048) :
    k.val ∈ minima ↔ (product.cutFin (chosen k)).card = product.edgeConnectivity := by
  rw [minimal_iff _ l,edge_eq,cut_card]

end Figure726

end Replacement

end
end Xu
