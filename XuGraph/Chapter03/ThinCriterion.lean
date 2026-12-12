import XuGraph.Chapter03.Wagner

namespace Xu.UGraph
open Finset
open scoped Classical symmDiff
variable {V E ι : Type*} {G : UGraph V E} [Fintype V] [Fintype E] [DecidableEq E]
  [DecidableEq V] {B : ι → Finset E} {I : Finset ι}

omit [Fintype V] [DecidableEq V] in
theorem Thin.realize (t : Thin B I) :
    ∃ K : UGraph (Option ι) E, ∀ i, K.vertexCuts (some i) = if i ∈ I then B i else ∅ := by
  choose x y f using fun e : E =>
    thin_pair (I.filter (fun i => e ∈ B i)) (t e)
  let K : UGraph (Option ι) E := ⟨inferInstance,fun e => s(x e,y e)⟩
  refine ⟨K,fun i => ?_⟩
  ext e
  rw [K.mem_vertexCuts (show K.ends e = s(x e,y e) from rfl),← f,mem_filter]
  by_cases a : i ∈ I <;> simp [a]

theorem binary_total [DecidableEq ι] (h : ∀ i ∈ I, G.EvenOn (B i))
    (a : ∀ S ⊆ I, binarySum B S = ∅ → S = ∅) (b : I.card + G.order = G.size + G.components)
    (C : Finset E) (e : G.EvenOn C) : GeneratedBy B I C := by
  have sub : I.powerset.image (binarySum B) ⊆ univ.filter G.EvenOn := by
    rintro _ p
    obtain ⟨S,l,rfl⟩ := mem_image.mp p
    exact mem_filter.mpr ⟨mem_univ _,binary_even h (mem_powerset.mp l)⟩
  have inj : Set.InjOn (binarySum B) (↑I.powerset) := by
    intro S s T t d
    have l : S ∆ T ⊆ I := fun _ k => (mem_symmDiff.mp k).elim
      (fun j => mem_powerset.mp s j.1) (fun j => mem_powerset.mp t j.1)
    exact symmDiff_eq_bot.mp (a _ l (by rw [binarySum_diff,d,symmDiff_self];rfl))
  obtain ⟨U,A,k⟩ := G.fundamental_system_exists
  have z := k.basis.size
  have d : I.card = Uᶜ.card := by omega
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injOn inj,card_powerset,d,k.basis.enumerate])
  have m : C ∈ I.powerset.image (binarySum B) := eq.symm ▸ mem_filter.mpr ⟨mem_univ _,e⟩
  obtain ⟨S,s,f⟩ := mem_image.mp m
  exact ⟨S,mem_powerset.mp s,f⟩

theorem planar_by_rows [Fintype ι] [DecidableEq ι] (t : Thin B I) (h : ∀ i ∈ I, G.EvenOn (B i))
    (a : ∀ S ⊆ I, binarySum B S = ∅ → S = ∅) (b : I.card + G.order = G.size + G.components) :
    G.Planar := by
  obtain ⟨K,m⟩ := Thin.realize t
  suffices u : G.DualOn K from G.whitney_planarity.mpr u.has_dual
  apply dual_of_even
  intro C
  constructor
  · intro e
    obtain ⟨S,s,rfl⟩ := binary_total h a b C e
    apply binary_cut
    intro i l
    rw [← show K.vertexCuts (some i) = B i by rw [m,if_pos (s l)]]
    exact ⟨{some i},fun _ => K.mem_cutFin⟩
  intro g
  obtain ⟨S,i,rfl⟩ := K.generate_cuts none g
  refine binary_even (I := univ.erase none) ?_ i
  rintro (_|k) l
  · exact ((mem_erase.mp l).1 rfl).elim
  rw [m]
  split
  · exact h _ (by assumption)
  intro v
  simp [degreeOn]

end Xu.UGraph
