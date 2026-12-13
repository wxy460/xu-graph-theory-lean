import XuGraph.Chapter05.Konig

namespace Xu
open Set
open scoped Classical

theorem hall_on {X Y : Type*} [Finite X] [Finite Y] (T : Set X) (R : X → Y → Prop)
    (h : ∀ S ⊆ T, S.ncard ≤ {y | ∃ x ∈ S, R x y}.ncard) :
    ∃ f : T → Y, Function.Injective f ∧ ∀ x : T, R x.val (f x) := by
  letI := Fintype.ofFinite Y
  let N : T → Finset Y := fun x => {y | R x.val y}.toFinset
  have b (S : Finset T) : S.card ≤ (S.biUnion N).card := by
    have a := h (Subtype.val '' (S : Set T)) (image_subset_iff.mpr fun x _ => x.property)
    have e : {y | ∃ x ∈ Subtype.val '' (S : Set T), R x y} = (S.biUnion N : Set Y) := by
      ext y
      simp only [mem_setOf_eq,mem_image,Finset.mem_coe,Finset.mem_biUnion,N,mem_toFinset]
      exact ⟨by rintro ⟨_,⟨x,m,rfl⟩,r⟩;exact ⟨x,m,r⟩,by rintro ⟨x,m,r⟩;exact ⟨_,⟨x,m,rfl⟩,r⟩⟩
    rwa [Subtype.val_injective.injOn.ncard_image,ncard_coe_finset,e,ncard_coe_finset] at a
  obtain ⟨f,i,a⟩ := (hall N).mpr b
  exact ⟨f,i,fun x => by simpa [N] using a x⟩

namespace UGraph
variable {V E : Type*} {G : UGraph V E} {T : Set V}

theorem match_across (f : T → V) (j : Function.Injective f)
    (w : ∀ v : T, f v ∉ T ∧ G.Adj v.val (f v)) :
    ∃ g : T → E, Function.Injective g ∧ (∀ v : T, G.ends (g v) = s(v.val,f v)) ∧
      G.FreeEdges (range g) ∧ G.Saturates (range g) T := by
  choose g a using fun v => (w v).2
  have u {v t : T} {x} (i : G.Inc (g v) x) (k : G.Inc (g t) x) : v = t := by
    rw [Inc,a,Sym2.mem_iff] at i k
    rcases i with rfl|rfl <;> rcases k with r|r
    · exact Subtype.ext r
    · exact ((w t).1 (r ▸ v.property)).elim
    · exact ((w v).1 (r.symm ▸ t.property)).elim
    exact j r
  have m (v : T) : G.Inc (g v) v := by simp [Inc,a]
  refine ⟨g,fun v t e => u (m v) (e ▸ m v),a,?_,fun x h => ⟨_,mem_range_self (⟨x,h⟩ : T),m _⟩⟩
  rintro _ ⟨v,rfl⟩ _ ⟨t,rfl⟩ x i k
  exact congrArg g (u i k)

end UGraph
end Xu
