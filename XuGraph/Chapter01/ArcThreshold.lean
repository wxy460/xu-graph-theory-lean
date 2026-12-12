import XuGraph.Chapter01.Meyniel
import XuGraph.Chapter01.HamiltonDensity
import XuGraph.Chapter01.Induced

namespace Xu
open Finset SimpleGraph
open scoped Classical
variable {V E : Type*} {x y : V}

namespace DGraph
variable (D : DGraph V E) [Fintype V] [Fintype E] [DecidableEq V]

theorem remove_pair_bound (s : D.Simple) (ne : x ≠ y) :
    D.size ≤ (D.order-2)*(D.order-3) + (D.degree x + D.degree y) := by
  let incident (u : V) := univ.filter (fun e => D.tail e = u) ∪ univ.filter (fun e => D.head e = u)
  let R := univ \ ({x,y} : Finset V)
  have bound (u) : #(incident u) ≤ D.degree u := by
    rw [degree,outDegree,inDegree,← card_filter,← card_filter]
    exact card_union_le _ _
  have sub : univ.image D.ends ⊆ R.offDiag ∪ (incident x ∪ incident y).image D.ends := by
    intro t m
    obtain ⟨e,_,rfl⟩ := mem_image.mp m
    by_cases hit : e ∈ incident x ∪ incident y
    · exact mem_union_right _ (mem_image_of_mem _ hit)
    simp only [incident,mem_union,mem_filter,mem_univ,true_and,not_or] at hit
    refine mem_union_left _ (mem_offDiag.mpr ⟨?_,?_,s.1 e⟩)
    · exact mem_sdiff.mpr ⟨mem_univ _,by rw [mem_insert,mem_singleton];exact not_or.mpr ⟨hit.1.1,hit.2.1⟩⟩
    exact mem_sdiff.mpr ⟨mem_univ _,by rw [mem_insert,mem_singleton];exact not_or.mpr ⟨hit.1.2,hit.2.2⟩⟩
  have size : #R = D.order - 2 := by rw [show R = univ \ {x,y} from rfl,
    card_sdiff_of_subset (subset_univ _),card_pair ne,card_univ];rfl
  have le := (card_le_card sub).trans (card_union_le _ _)
  rw [card_image_of_injective _ s.2,card_univ,offDiag_card,size] at le
  refine le.trans (Nat.add_le_add ?_ (card_image_le.trans
    ((card_union_le _ _).trans (Nat.add_le_add (bound _) (bound _)))))
  rw [show D.order - 3 = D.order - 2 - 1 by omega,Nat.mul_sub _ _ 1,Nat.mul_one]

theorem arc_threshold (s : D.Simple) (strong : D.Strong) (n : 3 ≤ D.order)
    (many : (D.order-1)*(D.order-2)+2 < D.size) : D.Hamiltonian := by
  apply D.meyniel s strong (by omega)
  intro x y ne _
  have le := D.remove_pair_bound s ne
  have eq : (D.order-1)*(D.order-2)+2 = (D.order-2)*(D.order-3) + (2*D.order-2) := by
    generalize D.order = k at *
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le n
    rw [show 3+t-1 = t+2 by omega,show 3+t-2 = t+1 by omega,show 3+t-3 = t by omega,
      show 2*(3+t)-2 = 2*t+4 by omega]
    ring
  omega

end DGraph

namespace Hamilton

def sourceClique (x : V) : LooplessRel V :=
  ⟨fun a b => a ≠ b ∧ b ≠ x,fun _ h => h.1 rfl⟩

def bothDirections (G : SimpleGraph V) : LooplessRel V :=
  ⟨G.Adj,G.loopless.irrefl⟩

variable [Nonempty V]

theorem both_arc (G : SimpleGraph V) (x y : V) :
    (bothDirections G).digraph.Arc x y ↔ G.Adj x y := (bothDirections G).digraph_arc x y

theorem source_not_strong (x : V) [Nontrivial V] : ¬(sourceClique x).digraph.Strong := by
  intro strong
  obtain ⟨y,ne⟩ := exists_ne x
  obtain ⟨a,_,b,hb,arc⟩ := (sourceClique x).digraph.exit_arc strong {x}ᶜ ⟨y,ne⟩ ⟨x,fun h => h rfl⟩
  exact ((sourceClique x).digraph_arc a b |>.mp arc).2 (not_not.mp hb)

variable [Fintype V]

theorem source_size (x : V) :
    (sourceClique x).digraph.size = (Fintype.card V-1)^2 := by
  let D := (sourceClique x).digraph
  have val (v : V) : D.inDegree v = if v = x then 0 else Fintype.card V - 1 := by
    rw [DGraph.in_card (sourceClique x).digraph_simple]
    by_cases hv : v = x
    · simp [hv,LooplessRel.digraph_arc,sourceClique]
    have eq : univ.filter (fun u => D.Arc u v) = univ.erase v := by
      ext u
      simp [D,LooplessRel.digraph_arc,sourceClique,hv]
    rw [eq,if_neg hv,card_erase_of_mem (mem_univ _),card_univ]
  calc
    _ = ∑ v, D.inDegree v := D.degree_sums.2.symm
    _ = ∑ _v ∈ univ.erase x, (Fintype.card V - 1) := by
      rw [← add_sum_erase _ _ (mem_univ x),val,if_pos rfl,zero_add]
      exact sum_congr rfl fun v m => (val v).trans (if_neg (mem_erase.mp m).1)
    _ = _ := by rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,sq]

theorem source_counter (x : V) (n : 4 ≤ Fintype.card V) :
    (sourceClique x).digraph.Simple ∧
    (Fintype.card V-1)*(Fintype.card V-2)+2 < (sourceClique x).digraph.size ∧
    ¬(sourceClique x).digraph.Strong ∧ (sourceClique x).digraph.MeynielCondition ∧
    (sourceClique x).digraph.NonHamiltonian := by
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have no := source_not_strong x
  refine ⟨(sourceClique x).digraph_simple,?_,no,?_,mt ((sourceClique x).digraph.hamilton_strong) no⟩
  · rw [source_size,sq,show Fintype.card V-1 = Fintype.card V-2+1 by omega,mul_add]
    omega
  intro a b ne miss
  exfalso
  apply miss
  by_cases h : b = x
  · exact .inr (((sourceClique x).digraph_arc _ _).mpr ⟨ne.symm,fun e => ne (e.trans h.symm)⟩)
  exact .inl (((sourceClique x).digraph_arc _ _).mpr ⟨ne,h⟩)

theorem both_out (G : SimpleGraph V) (v : V) : (bothDirections G).digraph.outDegree v =
    G.degree v := by
  rw [(bothDirections G).digraph.out_card (bothDirections G).digraph_simple,
    ← card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp only [mem_filter,mem_univ,true_and,mem_neighborFinset,both_arc]

theorem both_size (G : SimpleGraph V) : (bothDirections G).digraph.size = 2 * #G.edgeFinset := by
  rw [← (bothDirections G).digraph.degree_sums.1,← G.sum_degrees_eq_twice_card_edges]
  exact sum_congr rfl fun v _ => both_out G v

theorem both_hamiltonian (G : SimpleGraph V) (n : 3 ≤ Fintype.card V)
    (h : (bothDirections G).digraph.Hamiltonian) : HasCycle G := by
  obtain ⟨a,p,hp⟩ := h
  obtain ⟨q,eq⟩ := p.copy_vertices (S := (UGraph.asGraph G).step)
    (fun u v m => (UGraph.asGraph_adj G u v).mpr ((both_arc G _ _).mp m))
  have len := (p.copy_length q eq).trans hp.length_eq
  exact ⟨a,q,q.reduced_cycle (ends := (UGraph.asGraph G).ends) (fun _ _ _ m => m)
    (eq.symm ▸ hp.1.2.1) (by omega) (by omega),fun v => eq.symm ▸ hp.2 v⟩

abbrev pendantDigraph (x y : V) := (bothDirections (pendantClique x y)).digraph

omit [Fintype V] in
theorem pendant_strong (ne : x ≠ y) : (pendantDigraph x y).Strong := by
  have r (v : V) : (pendantDigraph x y).Reaches v y ∧ (pendantDigraph x y).Reaches y v := by
    by_cases eq : v = y
    · subst v;exact ⟨.refl,.refl⟩
    have adj : (pendantClique x y).Adj v y := ⟨eq,fun _ => rfl,fun p => (ne p.symm).elim⟩
    exact ⟨.single ((both_arc _ _ _).mpr adj),.single ((both_arc _ _ _).mpr adj.symm)⟩
  exact fun v w => (r v).1.trans (r w).2

theorem pendant_arc_count (ne : x ≠ y) :
    (pendantDigraph x y).size = (Fintype.card V-1)*(Fintype.card V-2)+2 := by
  rw [both_size,pendant_size ne]
  have even : 2 ∣ (Fintype.card V-1)*(Fintype.card V-2) := by
    by_cases h : 2 ∣ Fintype.card V-1
    · exact dvd_mul_of_dvd_left h _
    exact dvd_mul_of_dvd_right (by omega) _
  rw [mul_add,Nat.mul_div_cancel' even,mul_one]

theorem pendant_sharp (ne : x ≠ y) (n : 3 ≤ Fintype.card V) :
    (pendantDigraph x y).Simple ∧ (pendantDigraph x y).Strong ∧
    (pendantDigraph x y).NonHamiltonian ∧
    (pendantDigraph x y).size = (Fintype.card V-1)*(Fintype.card V-2)+2 ∧
    ∀ a b, a ≠ b → ¬(pendantDigraph x y).Adj a b →
      2 * Fintype.card V - 2 ≤ (pendantDigraph x y).degree a + (pendantDigraph x y).degree b := by
  have s := (bothDirections (pendantClique x y)).digraph_simple
  refine ⟨s,pendant_strong ne,mt (both_hamiltonian _ n) (pendant_nonhamiltonian n ne),
    pendant_arc_count ne,?_⟩
  intro a b ab _
  have le := (pendantDigraph x y).remove_pair_bound s ab
  rw [pendant_arc_count ne,DGraph.order] at le
  have eq : (Fintype.card V-1)*(Fintype.card V-2)+2 =
      (Fintype.card V-2)*(Fintype.card V-3) + (2*Fintype.card V-2) := by
    generalize Fintype.card V = k at *
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le n
    rw [show 3+t-1 = t+2 by omega,show 3+t-2 = t+1 by omega,show 3+t-3 = t by omega,
      show 2*(3+t)-2 = 2*t+4 by omega]
    ring
  omega

end Hamilton
end Xu
