import XuGraph.Chapter01.Posa
import Mathlib.Combinatorics.SimpleGraph.Circulant

namespace Xu.Hamilton
open Finset SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {i : ℕ}

theorem low_clique (h : OreCondition G) (small : 2*i < Fintype.card V)
    {x y : V} (mx : x ∈ low G i) (my : y ∈ low G i) (ne : x ≠ y) : G.Adj x y := by
  by_contra no
  have a := (mem_filter.mp mx).2
  have b := (mem_filter.mp my).2
  have c := h x y ne no
  omega

theorem outside_hits (h : OreCondition G) (S : Finset V) (ne : S.Nonempty)
    (sub : S ⊆ low G i) (n : #S = i) (v : V) (m : v ∉ S) : ∃ x ∈ S, G.Adj x v := by
  by_contra! no
  have miss : S ⊆ Gᶜ.neighborFinset v := by
    intro w mw
    rw [mem_neighborFinset,compl_adj]
    exact ⟨fun eq => m (eq.symm ▸ mw),fun a => no _ mw a.symm⟩
  obtain ⟨x,mx⟩ := ne
  have bound := h x v (fun eq => m (eq ▸ mx)) (no _ mx)
  have a := (mem_filter.mp (sub mx)).2
  have b := card_le_card miss
  rw [card_neighborFinset_eq_degree,degree_compl] at b
  have c := G.degree_lt_card_verts v
  omega

theorem one_outside (h : OreCondition G) (small : 2*i < Fintype.card V)
    {S : Finset V} (sub : S ⊆ low G i) (n : #S = i) {x y z : V} (mx : x ∈ S)
    (ny : y ∉ S) (nz : z ∉ S) (a : G.Adj x y) (b : G.Adj x z) : y = z := by
  have le : insert y (S.erase x) ⊆ G.neighborFinset x := by
    intro v mv
    rw [mem_neighborFinset]
    rcases mem_insert.mp mv with rfl|mv
    · exact a
    obtain ⟨ne,m⟩ := mem_erase.mp mv
    exact low_clique h small (sub mx) (sub m) ne.symm
  have eq : insert y (S.erase x) = G.neighborFinset x := by
    refine eq_of_subset_of_card_le le ?_
    rw [card_insert_of_notMem (fun k => ny (mem_of_mem_erase k)),card_erase_add_one mx,
      card_neighborFinset_eq_degree,n]
    exact (mem_filter.mp (sub mx)).2
  have m := (G.mem_neighborFinset x z).mpr b
  rw [← eq,mem_insert] at m
  exact (m.resolve_right fun k => nz (mem_of_mem_erase k)).symm

theorem ore_implies_strict (h : OreCondition G) : StrictRange G := by
  intro i pos small
  by_contra! many
  obtain ⟨S,sub,n⟩ := exists_subset_card_eq many
  have ne : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨x,mx⟩ := ne
  have pick (y : V) : ∃ a ∈ S, y ∉ S → G.Adj a y := by
    by_cases my : y ∈ S
    · exact ⟨x,mx,by simp [my]⟩
    obtain ⟨a,m,adj⟩ := outside_hits h S ⟨x,mx⟩ sub n y my
    exact ⟨a,m,fun _ => adj⟩
  choose f mem adj using pick
  have inj : Set.InjOn f (↑Sᶜ : Set V) := by
    intro a ma b mb eq
    have out := mem_compl.mp ma
    have out' := mem_compl.mp mb
    exact one_outside h small sub n (mem a) out out' (adj a out)
      (by rw [eq]; exact adj b out')
  have le := card_le_card_of_injOn f (fun y _ => mem y) inj
  rw [card_compl] at le
  omega

theorem ore_via_posa [Nonempty V] (n : 3 ≤ Fintype.card V) (h : OreCondition G) :
    HasCycle G := posa_strict n (ore_implies_strict h)

theorem square_exception : OreCondition (cycleGraph 4) ∧ ¬PosaCondition (cycleGraph 4) := by
  have deg (v : Fin 4) : @SimpleGraph.degree _ (cycleGraph 4) v
      (@neighborSetFintype _ (cycleGraph 4) _ (fun _ _ => Classical.propDecidable _) v) = 2 := by
    rw [Subsingleton.elim (@neighborSetFintype _ (cycleGraph 4) _ (fun _ _ => Classical.propDecidable _) v)
      (inferInstance : Fintype ((cycleGraph 4).neighborSet v))]
    exact cycleGraph_degree_three_le (n := 1)
  constructor
  · intro x y _ _
    rw [deg,deg,Fintype.card_fin]
  intro p
  have k := p 2 (by decide) (by simp)
  have eq : low (cycleGraph 4) 2 = univ := eq_univ_of_forall fun v =>
    mem_filter.mpr ⟨mem_univ _,(deg v).le⟩
  rw [eq,card_univ,Fintype.card_fin] at k
  omega

end Xu.Hamilton
