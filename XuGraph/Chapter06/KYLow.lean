import XuGraph.Chapter06.KYTriangle

namespace Xu.KY
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {G : SimpleGraph V} {S R T A B : Finset V} {x y z : V}

variable {u v : V}

theorem Failure.join (b : Failure G S) (i : x ∈ S) (j : y ∈ S) (e : G.Adj x y)
    (m : #(hood G S y) = 3) (d : hood G S x = {y,u,v})
    (a : u ≠ y) (c : v ≠ y) (r : u ≠ v) : G.Adj u v := by
  by_contra z
  let A := (S.erase x).erase y
  let f : V → V := fun w => if w = v then u else w
  have su := in_hood.mp (show u ∈ hood G S x by simp [d])
  have sv := in_hood.mp (show v ∈ hood G S x by simp [d])
  have within : A ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have au : u ∈ A := mem_erase.mpr ⟨a,mem_erase.mpr ⟨su.2.ne.symm,su.1⟩⟩
  have av : v ∈ A := mem_erase.mpr ⟨c,mem_erase.mpr ⟨sv.2.ne.symm,sv.1⟩⟩
  have t : Collapse A {u,v} {u} f := by
    refine ⟨by simp [insert_subset_iff,au,av],by simp,?_,?_⟩
    · intro w h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl <;> simp [f]
    exact fun w h => if_neg (fun l => h (by simp [l]))
  have n : ¬ Paint (compressed G A {u} f) (reduced A {u,v} {u}) := by
    rintro ⟨g,p⟩
    have diff : ∀ w ∈ ({u,v} : Finset V), ∀ w' ∈ ({u,v} : Finset V), G.Adj w w' → f w ≠ f w' := by
      intro w hw w' hw' adj
      simp only [mem_insert,mem_singleton] at hw hw'
      rcases hw with rfl|rfl <;> rcases hw' with rfl|rfl
      · exact (adj.ne rfl).elim
      · exact (z adj).elim
      · exact (z adj.symm).elim
      exact (adj.ne rfl).elim
    exact b.must_differ i e m d a c (t.color diff p) (by simp [f])
  obtain ⟨W,w,h,k,_⟩ := b.lift within t (by simp) (by simp [r]) n
  let U := ({u,v} : Finset V) ∪ (W \ {u})
  have l : U ⊆ A := t.lift_subset w
  have q : 3 ≤ #U := by
    obtain ⟨s,si⟩ := h
    have r' := (mem_sdiff.mp (Collapse.outside w si)).2
    have v' : ({u,v} : Finset V) ⊂ U :=
      ⟨subset_union_left,fun j' => r' (j' (mem_union_right _ si))⟩
    simpa [r] using card_lt_card v'
  have nx : x ∉ U := fun h' => (mem_erase.mp (mem_erase.mp (l h')).2).1 rfl
  have p : insert x U ⊂ S := by
    refine ⟨insert_subset i (l.trans within), fun h' => ?_⟩
    exact (mem_erase.mp (l ((mem_insert.mp (h' j)).resolve_left e.ne.symm))).1 rfl
  have gap := b.seven p (by rw [card_insert_of_notMem nx]; omega)
  have h' := two_more nx (mem_union_left _ (mem_insert_self u {v}))
    (mem_union_left _ (mem_insert_of_mem (mem_singleton_self v))) r su.2 sv.2
  have g : pot G {u,v} ≤ 20 := by unfold pot; rw [card_pair r]; omega
  change pot G U ≤ _ at k
  omega

theorem Failure.low (b : Failure G S) (i : x ∈ S) (l : #(hood G S x) = 3)
    (hy : y ∈ hood G S x) (hz : z ∈ hood G S x)
    (m : #(hood G S y) = 3) (n : #(hood G S z) = 3) : y = z := by
  by_contra h
  obtain ⟨j,e⟩ := in_hood.mp hy
  obtain ⟨k,a⟩ := in_hood.mp hz
  obtain ⟨v,t,g,c,d,r⟩ := third l j k h e a
  exact b.no_tri i k t a g (b.join i j e m r (Ne.symm h) c d.symm) l n

end
end Xu.KY
