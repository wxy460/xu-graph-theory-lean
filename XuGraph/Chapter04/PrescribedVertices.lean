import XuGraph.Chapter04.FanInsert
import XuGraph.Chapter04.SmallConnectivity

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E : Type*} (G : UGraph V E) [Fintype V] {k : ℕ} {A : Finset V}

theorem round_start (h : G.KConnected k) (pos : 2 ≤ k) :
    ∃ B, Chain.RoundOn G.step B ∧ 3 ≤ B.card := by
  have z : k ≤ Fintype.card V - 1 := (G.k_joined.mp h).1
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x,y,n⟩ := exists_pair_ne V
  obtain ⟨e,a,i,b,j,m⟩ := G.connected_iff_cut.mp (G.k_connected h (by omega))
    {x} ⟨x,rfl⟩ ⟨y,n.symm⟩
  have d : a ≠ b := fun t => j (t ▸ i)
  let p : G.Walk a a := .cons e m (.cons e (m.trans (Sym2.eq_swap ..)) (.nil a))
  have r : Chain.RoundOn G.step {a,b} := by
    refine ⟨a,p,by simp [p,Chain.vertices,d.symm],?_⟩
    simp [p,Chain.vertices,pair_comm]
  have t : ({a,b} : Finset V).card = 2 := by simp [d]
  obtain ⟨w,_,hw⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset V).card < (univ : Finset V).card by rw [card_univ];omega)
  obtain ⟨B,l,u,_⟩ := r.extend t.ge (fun _ _ _ s => s.trans (Sym2.eq_swap ..))
    h pos hw (Subset.refl _) (.inr (by omega))
  exact ⟨B,l,u⟩

theorem prescribed_round (h : G.KConnected k) (pos : 2 ≤ k) (bound : A.card ≤ k) :
    ∃ B, Chain.RoundOn G.step B ∧ 3 ≤ B.card ∧ A ⊆ B := by
  induction A using Finset.induction_on with
  | empty =>
    obtain ⟨B,r,c⟩ := G.round_start h pos
    exact ⟨B,r,c,empty_subset _⟩
  | @insert x A hx ih =>
    rw [card_insert_of_notMem hx] at bound
    obtain ⟨B,r,c,s⟩ := ih (by omega)
    by_cases t : x ∈ B
    · exact ⟨B,r,c,insert_subset t s⟩
    exact r.extend (by omega) (fun _ _ _ m => m.trans (Sym2.eq_swap ..))
      h pos t s (.inl (by omega))

theorem prescribed_cycle (h : G.KConnected k) (pos : 2 ≤ k) (bound : A.card ≤ k) :
    ∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ 3 ≤ p.length ∧ ∀ x ∈ A, x ∈ p.vertices := by
  obtain ⟨B,r,c,s⟩ := G.prescribed_round h pos bound
  obtain ⟨v,p,a,b,f⟩ := r.realize (ends := G.ends) (fun _ _ _ z => z) c
  exact ⟨v,p,a,by omega,fun x i => List.mem_toFinset.mp (f.symm ▸ s i)⟩

theorem twice_connectivity (h : G.KConnected k) (pos : 2 ≤ k) :
    ∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ min G.order (2*k) ≤ p.length := by
  let pool := (univ : Finset V).powerset.filter (fun B => Chain.RoundOn G.step B ∧ 3 ≤ B.card)
  obtain ⟨B,r,c⟩ := G.round_start h pos
  have m : B ∈ pool := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),r,c⟩
  obtain ⟨A,t,mx⟩ := exists_max_image pool card ⟨B,m⟩
  obtain ⟨z,d⟩ := (mem_filter.mp t).2
  obtain ⟨v,p,a,b,_⟩ := z.realize (ends := G.ends) (fun _ _ _ eq => eq) d
  refine ⟨v,p,a,?_⟩
  rw [b,order]
  by_contra! fail
  obtain ⟨w,_,i⟩ := exists_mem_notMem_of_card_lt_card
    (show A.card < (univ : Finset V).card by rw [card_univ];omega)
  obtain ⟨U,u,y,s⟩ := z.extend (by omega) (fun _ _ _ q => q.trans (Sym2.eq_swap ..))
    h pos i (Subset.refl A) (.inr (by omega))
  have g := mx U (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),u,y⟩)
  have k := card_le_card s
  rw [card_insert_of_notMem i] at k
  omega

theorem dirac_long_cycle (h : G.KConnected k) (pos : 2 ≤ k) (size : 2*k ≤ G.order) :
    ∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ 2*k ≤ p.length := by
  simpa only [min_eq_right size] using G.twice_connectivity h pos

end Xu.UGraph
