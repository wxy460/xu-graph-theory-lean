import XuGraph.Chapter06.PentagonClones
import XuGraph.Chapter03.DualTable

namespace Xu.Grotzsch
open UGraph
variable {V E : Type*} {G : UGraph V E} {v : V} {c a : Fin 5 → V}

def place (v : V) (c a : Fin 5 → V) : Fin 11 → V :=
  ![c 1,c 4,a 2,a 3,a 0,c 2,c 3,v,a 1,a 4,c 0]

theorem preserves (p : G.PentagonFrame v c)
    (q : ∀ i, G.Adj v (a i) ∧ G.Adj (a i) (c (i-1)) ∧ G.Adj (a i) (c (i+1))) :
    ∀ x y, graph.Adj x y → G.Adj (place v c a x) (place v c a y) := by
  have edge (e) : G.Adj (place v c a (D.tail e)) (place v c a (D.head e)) := by
    fin_cases e
    · exact p.step 0
    · exact p.step 1
    · exact p.step 2
    · exact p.step 3
    · exact p.step 4
    · exact (q 0).2.2
    · exact (q 0).2.1
    · exact (q 1).2.1
    · exact (q 1).2.2
    · exact (q 4).2.2
    · exact (q 4).2.1
    · exact (q 2).2.1
    · exact (q 2).2.2
    · exact (q 3).2.2
    · exact (q 3).2.1
    · exact (q 2).1
    · exact (q 3).1
    · exact (q 0).1
    · exact (q 1).1
    exact (q 4).1
  rintro x y ⟨e,r⟩
  rcases Sym2.eq_iff.mp r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact edge e
  exact G.adj_symm (edge e)

set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096 in
theorem three_steps : ∀ x y : Fin 11, x ≠ y →
    ∃ b d, graph.Adj x b ∧ graph.Adj y d ∧ graph.Adj b d := by
  simp_rw [← valid]
  decide +kernel

theorem two_steps : ∀ x y : Fin 11, ¬graph.Adj x y →
    ∃ b, graph.Adj b x ∧ graph.Adj b y := by
  simp_rw [← valid]
  decide +kernel

theorem unique_map [Fintype V] (s : G.Simple) (t : G.NoTriangle) (small : G.order ≤ 11)
    (f : Fin 11 → V) (p : ∀ x y, graph.Adj x y → G.Adj (f x) (f y)) :
    graph.Isomorphic G := by
  have inj : Function.Injective f := by
    intro x y r
    by_contra ne
    obtain ⟨u,w,e,g,h⟩ := three_steps x y ne
    exact t _ _ _ (p _ _ e) (r.symm ▸ p _ _ g) (p _ _ h)
  have eq : Fintype.card (Fin 11) = Fintype.card V := (Fintype.card_le_of_injective f inj).antisymm
    (by rw [Fintype.card_fin];exact small)
  refine (iso_iff simple.2 s.2).mpr ⟨Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,eq⟩),fun x y => ⟨p x y,fun e => ?_⟩⟩
  by_contra n
  obtain ⟨z,i,j⟩ := two_steps x y n
  exact t _ _ _ (p _ _ i) (p _ _ j) e

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem unique_small (s : G.Simple) (t : G.NoTriangle) (a : G.HasChromaticNumber 4)
    (small : G.order ≤ 11) : graph.Isomorphic G := by
  haveI := G.vertices
  obtain ⟨v,_,top⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty G.degree
  change G.maxDegree = G.degree v at top
  have m := (t.high_degree a).trans top.le
  have d := far_size s v
  have bad := (has_chi_succ.mp a).2
  obtain ⟨c,j,k⟩ := t.find_five (v := v) bad (by omega)
  have p : G.PentagonFrame v c := ⟨t,bad,j,k⟩
  obtain ⟨b,q⟩ := p.clones s small m top
  exact unique_map s t small _ (preserves p q)

omit [DecidableEq V] in
theorem minimum_order (s : G.Simple) (t : G.NoTriangle) (a : G.HasChromaticNumber 4) :
    11 ≤ G.order ∧ (G.order = 11 ↔ graph.Isomorphic G) := by
  classical
  have eq (p : graph.Isomorphic G) : G.order = 11 := (iso_counts p).1.symm.trans counts.1
  exact ⟨le_of_not_gt fun l => l.ne (eq (unique_small s t a l.le)),
    fun h => unique_small s t a h.le,eq⟩

theorem regular_minimum (s : G.Simple) (t : G.NoTriangle) (a : G.HasChromaticNumber 4)
    (r : G.Regular 4) : 12 ≤ G.order := by
  by_contra! h
  obtain ⟨j⟩ := unique_small s t a (Nat.le_of_lt_succ h)
  have e := (j.degree_eq 7).trans counts.2.2.2.2.2
  rw [r] at e
  contradiction

end Xu.Grotzsch
