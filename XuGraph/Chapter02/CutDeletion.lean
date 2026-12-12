import XuGraph.Chapter02.FundamentalBonds

namespace Xu
open Finset

namespace UGraph
variable {V E : Type*} (G : UGraph V E) [Finite V] [Fintype E] [DecidableEq E] {B : Finset E}

theorem deletion_increases (cut : G.IsCut B) : G.components < (G.cograph B).components := by
  obtain ⟨⟨S,s⟩,e,m⟩ := cut
  apply lt_of_le_of_ne
  · let f : Quotient (G.cograph B).related → Quotient G.related :=
      Quotient.map id (fun _ _ h => G.on_reach h)
    have onto : Function.Surjective f := Quotient.map_surjective _ Function.surjective_id
    exact Nat.card_le_card_of_surjective f onto
  intro eq
  obtain ⟨a,u,v⟩ := (G.same_components (F := Bᶜ)).mp eq.symm S ⟨e,(s e).mp m⟩
  exact mem_compl.mp u ((s a).mpr v)

end UGraph

namespace Figure27

def ends : Fin 8 → Fin 7 × Fin 7 :=
  ![(0,1),(1,2),(0,2),(1,3),(3,4),(4,5),(5,6),(3,6)]

def graph : UGraph (Fin 7) (Fin 8) := ⟨inferInstance,fun i => s((ends i).1,(ends i).2)⟩

def removed : Finset (Fin 8) := {0,1,7}

theorem not_cut : ¬ graph.CutEdges removed := by
  rintro ⟨S,h⟩
  have eq (i : Fin 8) (n : i ∉ removed) : (ends i).1 ∈ S ↔ (ends i).2 ∈ S := by
    apply not_not.mp
    exact fun ne => n ((h i).mpr ((graph.sides (e := i) (x := (ends i).1)
      (y := (ends i).2) rfl).mpr ne))
  have a : (3 : Fin 7) ∈ S ↔ 4 ∈ S := eq 4 (by decide)
  have b : (4 : Fin 7) ∈ S ↔ 5 ∈ S := eq 5 (by decide)
  have c : (5 : Fin 7) ∈ S ↔ 6 ∈ S := eq 6 (by decide)
  exact (graph.sides (e := 7) (x := 3) (y := 6) rfl).mp ((h 7).mp (by decide))
    (a.trans (b.trans c))

theorem connected : graph.Connected := by
  have r : ∀ i : Fin 7, graph.related.r 0 i := by
    have a : graph.related.r 0 1 := Relation.ReflTransGen.single ⟨0,rfl⟩
    have b : graph.related.r 0 3 := Relation.ReflTransGen.tail a ⟨3,rfl⟩
    have c : graph.related.r 0 4 := Relation.ReflTransGen.tail b ⟨4,rfl⟩
    intro i
    fin_cases i
    · exact .refl
    · exact a
    · exact Relation.ReflTransGen.single ⟨2,rfl⟩
    · exact b
    · exact c
    · exact Relation.ReflTransGen.tail c ⟨5,rfl⟩
    exact Relation.ReflTransGen.tail b ⟨7,rfl⟩
  exact fun u v => graph.related.trans (graph.related.symm (r u)) (r v)

theorem more_components : graph.components < (graph.cograph removed).components := by
  have iso : ∀ i ∉ removed, (ends i).1 = 0 ∨ (ends i).1 = 2 ↔
      (ends i).2 = 0 ∨ (ends i).2 = 2 := by decide +kernel
  have no : ¬ (graph.cograph removed).components = graph.components := by
    intro eq
    let S : Set (Fin 7) := {x | x = 0 ∨ x = 2}
    have m : 0 ∈ graph.cut S := ⟨0,Or.inl rfl,1,by decide,rfl⟩
    obtain ⟨i,n,u⟩ := (graph.same_components (F := removedᶜ)).mp eq S ⟨0,m⟩
    exact (graph.sides (e := i) (x := (ends i).1) (y := (ends i).2) rfl).mp u
      (iso i (mem_compl.mp n))
  have p : 0 < (graph.cograph removed).components := by
    haveI := (graph.cograph removed).vertices.map (Quotient.mk (graph.cograph removed).related)
    exact Nat.card_pos
  rw [graph.connected_iff_one.mp connected] at no ⊢
  omega

end Figure27
end Xu
