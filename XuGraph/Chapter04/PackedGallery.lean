import XuGraph.Chapter04.PackedMoment

namespace Xu.Tiling.Packed

variable {n m a b c k w : ℕ} {T : List Piece}

theorem increasing_bounds {u : List ℕ} (s : increasing a b u) :
    (∀ z ∈ u, a ≤ z ∧ z < b) ∧ u.Nodup := by
  induction u generalizing a with
  | nil => simp
  | cons x u ih =>
    simp only [increasing,Bool.and_eq_true,decide_eq_true_eq] at s
    obtain ⟨⟨e,f⟩,r⟩ := s
    obtain ⟨lo,no⟩ := ih r
    constructor
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|h
      · exact ⟨e,f⟩
      · have := lo z h
        omega
    · refine List.nodup_cons.mpr ⟨?_,no⟩
      intro hx
      have := lo x hx
      omega

def Gallery (n m a b : ℕ) := ∃ f : Fin m → Template n,
  (∀ j, (f j).Good ∧ (f j).width = (f j).height ∧ a ≤ stamp (f j) ∧ stamp (f j) < b) ∧
    Function.Injective (stamp ∘ f)

theorem gallery_of_check (ok : check n m a b w T) (sz : n ≤ 100) : Gallery n m a b := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨rfl,s⟩,u⟩ := ok
  have r : List.ofFn (fun i : Fin m => stamp (decoded w i T.get)) =
      (List.range m).map (score w T) := by
    apply List.ext_getElem
    · simp
    intro i hi hj
    simp [stamp_eq_score]
  rw [← r] at u
  obtain ⟨g,d⟩ := increasing_bounds u
  refine ⟨fun j => decoded w j T.get,?_,List.nodup_ofFn.mp d⟩
  intro j
  exact ⟨screened_good sz (by simpa using s) j.isLt,rfl,
    g _ (List.mem_ofFn.mpr ⟨j,rfl⟩)⟩

theorem Gallery.join (u : Gallery n m a b) (v : Gallery n k b c)
    (ha : a ≤ b) (hb : b ≤ c) : Gallery n (m+k) a c := by
  obtain ⟨f,r,i⟩ := u
  obtain ⟨g,s,j⟩ := v
  refine ⟨Fin.append f g,?_,?_⟩
  · intro z
    refine Fin.addCases (m := m) (n := k) ?_ ?_ z
    · intro x
      rw [Fin.append_left]
      obtain ⟨h,p,q,d⟩ := r x
      exact ⟨h,p,q,d.trans_le hb⟩
    · intro x
      rw [Fin.append_right]
      obtain ⟨h,p,q,d⟩ := s x
      exact ⟨h,p,ha.trans q,d⟩
  · intro z z'
    induction z using Fin.addCases <;> induction z' using Fin.addCases <;>
      simp only [Function.comp_apply,Fin.append_left,Fin.append_right]
    · intro e
      exact congrArg _ (i e)
    · rename_i x y
      intro e
      exact ((r x).2.2.2.not_ge (e ▸ (s y).2.2.1)).elim
    · rename_i x y
      intro e
      exact ((r y).2.2.2.not_ge (e ▸ (s x).2.2.1)).elim
    · intro e
      exact congrArg _ (j e)

def AtLeast (n m : ℕ) :=
  ∃ f : Fin m → Squared (Fin n), (∀ i, (f i).Perfect ∧ (f i).Simple ∧ (f i).IsSquare) ∧
    (∀ i j, (f i).Similar (f j) → i = j)

theorem Gallery.atLeast (u : Gallery n m a b) (lo : 2 ≤ n) : AtLeast n m := by
  obtain ⟨f,h,r⟩ := u
  refine ⟨fun i => (f i).rectangle (h i).1 lo,?_,?_⟩
  · intro i
    obtain ⟨p,s⟩ := Template.certified (h i).1 lo
    exact ⟨p,s,congrArg Nat.cast (h i).2.1⟩
  · intro i j e
    exact r (stamp_similar (h i).2.1 e)

end Xu.Tiling.Packed
