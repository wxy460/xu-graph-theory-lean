import XuGraph.Chapter06.ColorCuts
import XuGraph.Chapter04.SmallConnectivity

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {k : ℕ} {S T : Set V} {c b : V → Fin k}

theorem match_palette [Nonempty V] (u : InjOn c S) (v : InjOn b S) :
    ∃ σ : Equiv.Perm (Fin k), ∀ x ∈ S, σ (c x) = b x := by
  let g := b ∘ Function.invFunOn c S
  have t (x : V) (a : x ∈ S) : g (c x) = b x :=
    congrArg b (u.leftInvOn_invFunOn a)
  have j : InjOn g (c '' S) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ d
    rw [t _ hx,t _ hy] at d
    exact congrArg c (v hx hy d)
  have m : MapsTo g (c '' S) (Finset.univ : Finset (Fin k)) := fun _ _ => Finset.mem_univ _
  obtain ⟨w,r⟩ := m.exists_equiv_extend_of_card_eq (Finset.card_univ.symm) j
  exact ⟨w.trans (⟨Subtype.val,fun z => ⟨z,Finset.mem_univ _⟩,fun _ => rfl,fun _ => rfl⟩ : (Finset.univ : Finset (Fin k)) ≃ Fin k),fun x a =>
    (r _ (mem_image_of_mem c a)).trans (t _ a)⟩

theorem ProperOn.inj (h : G.ProperOn T c) (s : S ⊆ T) (q : G.reduced.IsClique S) :
    InjOn c S := by
  intro x u y v e
  by_contra a
  exact h x (s u) y (s v) (q u v a).2 e

theorem Critical.no_clique_cut (h : G.Critical k) (t : G.reduced.IsClique S) :
    G.Joined Sᶜ := by
  letI := G.vertices
  intro P p x u y v a
  by_contra b
  let A := {z | z ∈ S ∨ P z}
  let B := {z | z ∈ S ∨ ¬P z}
  have sa : S ⊆ A := fun _ m => .inl m
  have sb : S ⊆ B := fun _ m => .inl m
  obtain ⟨i,r⟩ := h.paint (S := A) (fun e => b
    ((show y ∈ A by rw [e];trivial).resolve_left v))
  obtain ⟨j,w⟩ := h.paint (S := B) (fun e =>
    (show x ∈ B by rw [e];trivial).resolve_left u a)
  obtain ⟨σ,d⟩ := match_palette (r.inj sa t) (w.inj sb t)
  let f (z : V) := if P z then σ (i z) else j z
  have l (z : V) (m : z ∈ A) : f z = σ (i z) := by
    by_cases e : P z
    · exact if_pos e
    exact (if_neg e).trans (d z (m.resolve_right e)).symm
  have n (z : V) (m : z ∈ B) : f z = j z := by
    by_cases e : P z
    · exact (if_pos e).trans (d z (m.resolve_right (not_not.mpr e)))
    exact if_neg e
  apply h.no
  refine ⟨f,?_⟩
  intro z q edge
  have g : z ∈ A ∧ q ∈ A ∨ z ∈ B ∧ q ∈ B := by
    by_cases e : z ∈ S
    · by_cases out : P q
      · exact .inl ⟨sa e,.inr out⟩
      exact .inr ⟨sb e,.inr out⟩
    by_cases m : q ∈ S
    · by_cases out : P z
      · exact .inl ⟨.inr out,sa m⟩
      exact .inr ⟨.inr out,sb m⟩
    by_cases out : P z
    · exact .inl ⟨.inr out,.inr ((p z e q m edge).mp out)⟩
    exact .inr ⟨.inr out,.inr (fun pq => out ((p z e q m edge).mpr pq))⟩
  rcases g with ⟨g1,g2⟩|⟨g1,g2⟩
  · rw [l _ g1,l _ g2]
    exact fun eq => r _ g1 _ g2 edge (σ.injective eq)
  rw [n _ g1,n _ g2]
  exact w _ g1 _ g2 edge

theorem Critical.robust (h : G.Critical k) : G.Robust univ := by
  letI := G.vertices
  refine ⟨univ_nonempty,?_,fun x => ?_⟩
  · simpa using h.no_clique_cut (S := ∅) (by simp)
  have m : G.reduced.IsClique {x} := by simp
  simpa [show univ \ {x} = ({x}ᶜ : Set V) by ext;simp] using h.no_clique_cut m

theorem Critical.two_connected [Fintype V] (h : G.Critical k) (t : 3 ≤ k) :
    G.KConnected 2 := by
  have u : G.Loopless := h.simple.1
  exact G.two_connected.mpr ⟨t.trans (h.value.2 u.order_colorable),h.robust.block⟩

theorem Critical.separator [Fintype V] (h : G.Critical k) {A : Finset V}
    (m : Chain.Disconnects G.step A) : ¬ G.reduced.IsClique (A : Set V) := by
  rintro t
  obtain ⟨x,i,y,j,l⟩ := Chain.disconnects_iff.mp m
  exact l ((G.joined_avoiding A).mp (h.no_clique_cut t) x i y j)

end Xu.UGraph
