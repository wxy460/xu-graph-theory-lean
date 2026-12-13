import XuGraph.Chapter05.Pairings
import XuGraph.Chapter05.Ports

namespace Xu.UGraph
open Set
variable {V E : Type*} {G : UGraph V E} [Finite V] [Finite E]

theorem complete_values (g : G.Complete) :
    G.matchNumber = Nat.card V / 2 ∧ G.coverNumber = Nat.card V - 1 := by
  classical
  letI := Fintype.ofFinite V
  obtain ⟨x⟩ := G.vertices
  cases isEmpty_or_nonempty E with
  | inl h =>
    haveI : Subsingleton V := ⟨fun a b => Classical.byContradiction fun n => by
      obtain ⟨e,_⟩ := g.2 a b n
      exact isEmptyElim e⟩
    rw [G.empty_numbers.1,G.empty_numbers.2]
    have h : Nat.card V ≤ 1 := by rw [Nat.card_eq_fintype_card]; exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
    omega
  | inr h =>
    let e := Classical.choice h
    haveI : Nonempty E := h
    haveI : Nontrivial V := by
      obtain ⟨⟨u,v⟩,p⟩ := Sym2.mk_surjective (G.ends e)
      exact ⟨u,v,fun a => g.1.1 e (by rw [Loop,← p];exact Sym2.mk_isDiag_iff.mpr a)⟩
    have d : 1 < Nat.card V := by rw [Nat.card_eq_fintype_card];exact Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
    constructor
    · obtain ⟨M,h⟩ := maximum_exists g.1.1
      obtain ⟨A,_,a⟩ := exists_subset_card_eq (s := (univ : Set V))
        (show 2*(Nat.card V / 2) ≤ _ by rw [ncard_univ];omega)
      obtain ⟨T,t⟩ := nonempty_of_ncard_ne_zero ((pairs_count g _ a).trans_ne
        (Nat.doubleFactorial_pos _).ne')
      have q := t.1.count g.1.1
      rw [t.2,a] at q
      have l := h.2 T (t.1.matching g.1.1 (nonempty_of_ncard_ne_zero (by omega)))
      have z := h.1.bound
      rw [h.number]
      omega
    obtain ⟨S,h⟩ := minimum_cover_exists g.1.1
    have c : G.Independent {x} := by
      refine ⟨g.1.1,singleton_nonempty _,?_⟩
      rintro _ rfl _ rfl ⟨a,w⟩
      exact g.1.1 a (by rw [Loop,w,Sym2.mk_isDiag_iff])
    have u := h.2 _ ((G.independent_iff_cover c.2.1).mp c)
    rw [ncard_compl,ncard_singleton] at u
    have v : Sᶜ.ncard ≤ 1 := by
      apply (ncard_le_one (Set.toFinite _)).mpr
      intro a i b j
      by_contra n
      obtain ⟨f,p⟩ := g.2 a b n
      obtain ⟨w,t,k⟩ := h.1.2.2.2 f
      rw [Inc,p,Sym2.mem_iff] at k
      exact k.elim (fun r => i (r ▸ t)) (fun r => j (r ▸ t))
    rw [h.number]
    rw [ncard_compl] at v
    omega

namespace Sides
variable (B : G.Sides)

theorem smaller (a : ∀ x ∈ B.X, ∀ y ∈ B.Y, G.Adj x y) (d : B.X.ncard ≤ B.Y.ncard) :
    G.matchNumber = B.X.ncard ∧ G.coverNumber = B.X.ncard := by
  have w : B.Hall := by
    intro S s
    rcases S.eq_empty_or_nonempty with rfl|⟨x,i⟩
    · simp
    exact (ncard_le_ncard s).trans (d.trans (ncard_le_ncard
      (fun y v => B.neighbor s i (a x (s i) y v))))
  obtain ⟨M,m,t⟩ := B.hall.mpr w
  obtain ⟨e,_⟩ := m.2.1
  haveI : Nonempty E := ⟨e⟩
  have u := (B.saturation m.free).mp t
  have h : G.MaximumMatching M := ⟨m,fun _ k => (B.bound k.free).trans_eq u.symm⟩
  rw [← B.konig,h.number,u]
  exact ⟨rfl,rfl⟩

theorem biclique_values (a : ∀ x ∈ B.X, ∀ y ∈ B.Y, G.Adj x y) :
    G.matchNumber = min B.X.ncard B.Y.ncard ∧ G.coverNumber = min B.X.ncard B.Y.ncard := by
  rcases le_total B.X.ncard B.Y.ncard with u|u
  · rw [min_eq_left u]
    exact B.smaller a u
  rw [min_eq_right u]
  apply B.flip.smaller _ u
  intro y i x j
  obtain ⟨e,m⟩ := a x j y i
  exact ⟨e,m.trans Sym2.eq_swap⟩

end Sides
end Xu.UGraph
