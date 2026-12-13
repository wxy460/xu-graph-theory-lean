import XuGraph.Chapter06.ColorCountExamples

namespace Xu.ColorCounts
open UGraph
abbrev Row (k : ℕ) := Fin k × Fin k × Fin k × Fin k

def pathRows (k : ℕ) : List (Row k) :=
  let s := List.finRange k
  (s ×ˢ (s ×ˢ (s ×ˢ s))).filter fun (a,b,c,d) => decide (a ≠ b ∧ b ≠ c ∧ c ≠ d)

variable {k : ℕ}

theorem pathRows_nodup (k : ℕ) : (pathRows k).Nodup := by
  have h := List.nodup_finRange k
  exact List.Nodup.filter _ (h.product (h.product (h.product h)))

def fromRow (r : Row k) (i : Fin 4) : Fin k :=
  ![r.1,r.2.1,r.2.2.1,r.2.2.2] i

theorem pathRows_iff (r : Row k) :
    r ∈ pathRows k ↔ (square.deletedEdge 3).Proper k (fromRow r) := by
  obtain ⟨a,b,c,d⟩ := r
  simp only [pathRows,List.mem_filter,List.mem_product,List.mem_finRange,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨h,l,u⟩ x y ⟨⟨e,t⟩,i⟩
    let f := fromRow (a,b,c,d)
    have m : f e ≠ f (e+1) := by
      fin_cases e
      · exact h
      · exact l
      · exact u
      exact (t rfl).elim
    change s(e,e+1) = s(x,y) at i
    rcases Sym2.eq_iff.mp i with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact m
    exact m.symm
  intro p
  exact ⟨p 0 1 ⟨⟨0,by decide⟩,rfl⟩,p 1 2 ⟨⟨1,by decide⟩,rfl⟩,p 2 3 ⟨⟨2,by decide⟩,rfl⟩⟩

theorem closed_iff (r : Row k) :
    square.Proper k (fromRow r) ↔ r ∈ pathRows k ∧ r.1 ≠ r.2.2.2 := by
  rw [proper_erase_iff ends,← pathRows_iff]
  exact and_congr_right fun _ => ne_comm

def pathTable (k : ℕ) : {r // r ∈ pathRows k} ≃ (square.deletedEdge 3).Paintings k where
  toFun r := ⟨_,(pathRows_iff r.val).mp r.property⟩
  invFun p := ⟨(p.val 0,p.val 1,p.val 2,p.val 3),by
    apply (pathRows_iff _).mpr
    have h : fromRow (p.val 0,p.val 1,p.val 2,p.val 3) = p.val := by
      funext i
      fin_cases i <;> rfl
    rw [h]
    exact p.property⟩
  left_inv _ := rfl
  right_inv _ := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl

theorem pathTable_length (k : ℕ) : (pathRows k).length = k*(k-1)^3 := by
  have t : (square.deletedEdge 3).order - 1 = 3 := by simp [order]
  have h := open_square.colorCount k
  rw [t,colorCount,← Nat.card_congr (pathTable k)] at h
  rw [← h,Nat.card_eq_fintype_card]
  let e : {r // r ∈ pathRows k} ≃ ↥(pathRows k).toFinset :=
    Equiv.subtypeEquivRight fun _ => List.mem_toFinset.symm
  rw [Fintype.card_congr e,Fintype.card_coe,List.toFinset_card_of_nodup (pathRows_nodup k)]

end Xu.ColorCounts
