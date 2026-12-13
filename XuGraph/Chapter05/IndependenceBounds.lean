import XuGraph.Chapter05.ChvatalErdos
import XuGraph.Chapter04.ConnectivityExamples

namespace Xu.UGraph
open Set BondyCut
noncomputable section
variable {V E : Type*} {G : UGraph V E} {k : ℕ} [Fintype V] [Fintype E] [DecidableEq V]
variable {I : Set V} {A B : Finset V} {x y : V}

theorem regular_alpha (l : G.Loopless) (r : G.Regular k) (a : 0 < k) :
    2 * G.independenceNumber ≤ G.order := by
  obtain ⟨S,s⟩ := independent_max l
  have m := (indep_iff_hits.mp s.1.onSet).estimate (k := k) fun x _ => (r x).le
  have u := G.regular_count r
  have w : G.order ≤ 2 * Sᶜ.ncard := by
    apply Nat.le_of_mul_le_mul_right _ a
    rw [u,mul_assoc]
    exact Nat.mul_le_mul_left _ m
  rw [ncard_compl,Nat.card_eq_fintype_card,order] at w
  have t := ncard_le_card S
  rw [Nat.card_eq_fintype_card] at t
  rw [s.number,order]
  omega

theorem odd_regular_hamilton (s : G.Simple) (r : G.Regular k) (o : G.order = 2*k+1)
    (p : 2 ≤ k) (h : G.KConnected k) : G.Hamiltonian := by
  have t := regular_alpha s.1 r (by omega)
  exact chvatal_erdos s (by omega) ((show G.independenceNumber ≤ k by omega).trans h)

def fullVertices (G : UGraph V E) := {x | G.degree x = G.order - 1}

theorem full_iff (s : G.Simple) :
    x ∈ G.fullVertices ↔ ∀ y, x ≠ y → G.Adj x y := by
  let S := ({x} : Set V)ᶜ
  have u : G.neighborsAt x ⊆ S := fun _ h t => Loopless.ne s.1 h (Eq.symm t)
  have w : S.ncard = G.order - 1 := by
    unfold S
    rw [ncard_compl,ncard_singleton,Nat.card_eq_fintype_card,order]
  have v : (G.neighborsAt x).ncard = G.degree x := adjacent_count s x
  change G.degree x = G.order - 1 ↔ _
  rw [← w,← v]
  refine ⟨fun d y n => ?_,fun h => congrArg Set.ncard (Subset.antisymm u ?_)⟩
  · have t := eq_of_subset_of_ncard_le u d.ge
    exact (show y ∈ G.neighborsAt x from t.symm ▸ (show y ∈ S from n.symm))
  exact fun y m => h y (Ne.symm m)

theorem full_in_cut (s : G.Simple) (g : Chain.Gap G.step A B) :
    G.fullVertices ⊆ rest A B := by
  obtain ⟨a,i⟩ := g.left
  obtain ⟨b,j⟩ := g.right
  intro x h t
  have u := (full_iff s).mp h
  rcases t with m|m
  · exact g.missing x m b j (u _ (diff g m j))
  exact g.missing a i x m (G.adj_symm (u _ (diff g i m).symm))

theorem alpha_full_hamilton (s : G.Simple) (n : 3 ≤ G.order)
    (a : G.independenceNumber ≤ G.fullVertices.ncard) : G.Hamiltonian := by
  by_cases h : ∀ x y, x ≠ y → G.Adj x y
  · exact G.complete_hamilton ⟨s,h⟩ n
  push Not at h
  obtain ⟨T,k,e⟩ := Chain.connectivity_noncomplete (R := G.step) h
  obtain ⟨A,B,g,w⟩ := k.gap
  have t := rest_size g.disjoint
  rw [Nat.card_eq_fintype_card] at t
  refine chvatal_erdos s n (a.trans ((ncard_le_ncard (full_in_cut s g)).trans ?_))
  unfold vertexConnectivity
  omega

theorem Independent.gap_degree (m : G.Independent I) (s : G.Simple)
    (g : Chain.Gap G.step A B) (i : x ∈ I) (a : x ∈ A) :
    I.ncard + 2*G.minDegree ≤ G.order + (rest A B).ncard := by
  have u := G.minDegree_sum (n := 2*G.minDegree) le_rfl
  by_cases e : ∃ y ∈ B, y ∈ I
  · obtain ⟨y,b,j⟩ := e
    have k := u x y (diff g a b) (g.missing _ a _ b)
    have v := neighborhood_sum s x y
    have t := union_indep m i j
    have l := ncard_le_ncard (BondyCut.inside g a b)
    have z := ncard_le_card I
    rw [Nat.card_eq_fintype_card] at t z
    unfold order
    omega
  push Not at e
  obtain ⟨y,b⟩ := g.right
  have t := union_opposite m i g a b e
  have v := common m i g a b
  have z := ncard_le_ncard (show I ∩ rest A B ⊆ rest A B from inter_subset_right)
  have w := neighborhood_sum s x y
  have k := u x y (diff g a b) (g.missing _ a _ b)
  rw [Nat.card_eq_fintype_card] at t
  unfold order
  omega

theorem alpha_degree (s : G.Simple)
    (m : G.order + G.vertexConnectivity ≤ 3*G.minDegree) :
    G.independenceNumber ≤ G.minDegree := by
  by_cases h : ∀ x y, x ≠ y → G.Adj x y
  · rw [(alpha_one s).mpr ⟨s,h⟩]
    have u : 0 < G.order := Fintype.card_pos_iff.mpr G.vertices
    omega
  push Not at h
  obtain ⟨T,k,e⟩ := Chain.connectivity_noncomplete (R := G.step) h
  obtain ⟨A,B,g,w⟩ := k.gap
  have t := rest_size g.disjoint
  rw [Nat.card_eq_fintype_card] at t
  have d : (rest A B).ncard = G.vertexConnectivity := by unfold vertexConnectivity;omega
  obtain ⟨I,r⟩ := independent_max s.1
  rw [r.number]
  by_cases j : I ⊆ rest A B
  · exact (ncard_le_ncard j).trans (d.le.trans (G.whitney_bounds.1.trans G.whitney_bounds.2))
  obtain ⟨x,i,p⟩ := not_subset.mp j
  rcases (not_not.mp (show ¬x ∈ ((A : Set V) ∪ B)ᶜ from p)) with a|b
  · have := r.1.gap_degree s g i a
    omega
  have v := r.1.gap_degree s (turn g) i b
  rw [rest,union_comm,← rest] at v
  omega

end
end Xu.UGraph
