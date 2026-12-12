import XuGraph.Chapter02.CutSize

namespace Xu.CutExamples
open Finset

def pairs : Fin 7 → Fin 4 × Fin 4 := ![(0,1),(0,1),(0,1),(1,2),(2,3),(2,3),(2,3)]

def parallel : UGraph (Fin 4) (Fin 7) := ⟨inferInstance,fun e => s((pairs e).1,(pairs e).2)⟩

def block : Finset (Fin 4) := {0,1}

theorem parallel_cut : parallel.Connected ∧ (∀ e, ¬parallel.Loop e) ∧
    parallel.minDegree = 3 ∧ block.card = 2 ∧ parallel.cutFin block = {3} ∧
    (parallel.cutFin block).card < parallel.minDegree ∧ ¬parallel.minDegree < block.card := by
  have reach : ∀ v, parallel.related.r 0 v := by
    have a : parallel.related.r 0 1 := Relation.ReflTransGen.single ⟨0,rfl⟩
    have b : parallel.related.r 0 2 := Relation.ReflTransGen.tail a ⟨3,rfl⟩
    intro v
    fin_cases v
    · exact .refl
    · exact a
    · exact b
    exact Relation.ReflTransGen.tail b ⟨4,rfl⟩
  have eq : parallel.cutFin block = {3} := by
    ext e
    rw [parallel.mem_cutFin,parallel.sides (e := e)
      (x := (pairs e).1) (y := (pairs e).2) rfl,mem_singleton]
    fin_cases e <;> decide
  refine ⟨fun x y => parallel.related.trans (parallel.related.symm (reach x)) (reach y),?_,
    ?_,by decide,eq,?_,?_⟩
  · intro e
    unfold UGraph.Loop
    fin_cases e <;> decide
  · decide +kernel
  · rw [eq]
    decide +kernel
  decide +kernel

def triangle : DGraph (Fin 3) (Fin 3) := ⟨inferInstance,![(0,1),(1,2),(2,0)]⟩

def two : Set (Fin 3) := {0,1}

def arcGraph := Subgraph.induced triangle.Inc two (show two.Nonempty from ⟨0,Or.inl rfl⟩)

theorem directed_triangle : triangle.Strong ∧
    triangle.underlying.Bond (triangle.underlying.cutFin two) ∧
    ¬ (triangle.restrict arcGraph).Strong := by
  have a : triangle.Arc 0 1 := ⟨0,rfl⟩
  have b : triangle.Arc 1 2 := ⟨1,rfl⟩
  have c : triangle.Arc 2 0 := ⟨2,rfl⟩
  have strong : triangle.Strong := by
    have out : ∀ v, triangle.Reaches 0 v := by
      intro v
      fin_cases v
      · exact .refl
      · exact .single a
      exact Relation.ReflTransGen.tail (.single a) b
    have back : ∀ v, triangle.Reaches v 0 := by
      intro v
      fin_cases v
      · exact .refl
      · exact Relation.ReflTransGen.tail (.single b) c
      exact .single c
    exact fun x y => (back x).trans (out y)
  have conn : triangle.underlying.Connected := triangle.connected_underlying.mp
    (fun x y => Relation.ReflTransGen.mono (r := triangle.Arc) (p := triangle.Adj)
      (fun _ _ t => Or.inl t) (strong x y))
  have ne : two.Nonempty := ⟨0,Or.inl rfl⟩
  have sub : twoᶜ = ({2} : Set (Fin 3)) := by
    ext i
    simp only [two,Set.mem_compl_iff,Set.mem_insert_iff,Set.mem_singleton_iff]
    fin_cases i <;> decide
  have n : twoᶜ.Nonempty := sub.symm ▸ Set.singleton_nonempty _
  refine ⟨strong,(triangle.underlying.bond_iff_joined conn ne n).mpr ⟨?_,?_⟩,?_⟩
  · intro P st x hx y hy px
    have eq := st 0 (Or.inl rfl) 1 (Or.inr rfl) ⟨0,rfl⟩
    rcases (show x = 0 ∨ x = 1 from hx) with rfl|rfl <;>
      rcases (show y = 0 ∨ y = 1 from hy) with rfl|rfl <;> first | exact px | exact eq.mp px | exact eq.mpr px
  · rw [sub]
    rintro P _ x (rfl : x = 2) y (rfl : y = 2) h
    exact h
  intro h
  let u : arcGraph.verts := ⟨1,Or.inr rfl⟩
  let v : arcGraph.verts := ⟨0,Or.inl rfl⟩
  have nv : v ∉ ({u} : Set arcGraph.verts) := fun eq =>
    (by decide : (0 : Fin 3) ≠ 1) (congrArg Subtype.val (show v = u from eq))
  obtain ⟨e,t,_⟩ := (triangle.restrict arcGraph).reach_iff_cut u v |>.mp (h u v) {u} rfl nv
  have tail : triangle.tail e.val = 1 :=
    congrArg Subtype.val (show (triangle.restrict arcGraph).tail e = u from t)
  have head : triangle.head e.val ∈ two := arcGraph.closed e.property (Or.inr rfl)
  have no : ∀ i : Fin 3, triangle.tail i = 1 → triangle.head i ∉ two := by
    simp only [two,Set.mem_insert_iff,Set.mem_singleton_iff]
    decide
  exact no _ tail head

end Xu.CutExamples
