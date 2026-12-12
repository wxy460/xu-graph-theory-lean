import XuGraph.Chapter01.IteratedLine
import XuGraph.Chapter01.Moore

namespace Xu
open Finset
variable {V E : Type*} {d n : ℕ}

def floweredComplete (d : ℕ) (hd : 0 < d) : DGraph (Fin d) (Fin d × Fin d) :=
  ⟨⟨⟨0,hd⟩⟩,id⟩

def completeDigraph (d : ℕ) : DGraph (Fin (d+1)) {p : Fin (d+1) × Fin (d+1) // p.1 ≠ p.2} :=
  ⟨inferInstance,Subtype.val⟩

theorem flowered_regular (d : ℕ) (hd : 0 < d) : (floweredComplete d hd).Regular d := by
  intro x
  constructor
  · unfold DGraph.outDegree
    rw [← card_filter]
    refine Eq.trans ?_ (show #(univ : Finset (Fin d)) = d by simp)
    apply card_bij (fun p _ => p.2)
    · exact fun _ _ => mem_univ _
    · intro p hp q hq e
      exact Prod.ext ((show p.1 = x from (mem_filter.mp hp).2).trans
        (show q.1 = x from (mem_filter.mp hq).2).symm) e
    · exact fun y _ => ⟨(x,y),mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
  · unfold DGraph.inDegree
    rw [← card_filter]
    refine Eq.trans ?_ (show #(univ : Finset (Fin d)) = d by simp)
    apply card_bij (fun p _ => p.1)
    · exact fun _ _ => mem_univ _
    · intro p hp q hq e
      exact Prod.ext e ((show p.2 = x from (mem_filter.mp hp).2).trans
        (show q.2 = x from (mem_filter.mp hq).2).symm)
    · exact fun y _ => ⟨(y,x),mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩

theorem complete_regular (d : ℕ) : (completeDigraph d).Regular d := by
  intro x
  have c : #(univ.erase x) = d := by rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin];omega
  constructor
  · unfold DGraph.outDegree
    rw [← card_filter]
    refine Eq.trans ?_ c
    apply card_bij (fun p _ => p.val.2)
    · intro p h
      have e : p.val.1 = x := (mem_filter.mp h).2
      exact mem_erase.mpr ⟨e ▸ p.property.symm,mem_univ _⟩
    · intro p hp q hq e
      exact Subtype.ext (Prod.ext ((show p.val.1 = x from (mem_filter.mp hp).2).trans
        (show q.val.1 = x from (mem_filter.mp hq).2).symm) e)
    · intro y h
      exact ⟨⟨(x,y),(mem_erase.mp h).1.symm⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
  · unfold DGraph.inDegree
    rw [← card_filter]
    refine Eq.trans ?_ c
    apply card_bij (fun p _ => p.val.1)
    · intro p h
      have e : p.val.2 = x := (mem_filter.mp h).2
      exact mem_erase.mpr ⟨e ▸ p.property,mem_univ _⟩
    · intro p hp q hq e
      exact Subtype.ext (Prod.ext e ((show p.val.2 = x from (mem_filter.mp hp).2).trans
        (show q.val.2 = x from (mem_filter.mp hq).2).symm))
    · intro y h
      exact ⟨⟨(y,x),(mem_erase.mp h).1⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩

theorem complete_digraph (d : ℕ) : (completeDigraph d).Complete := by
  refine ⟨⟨fun a h => a.property h,Subtype.val_injective⟩,?_⟩
  exact fun x y ne => ⟨⟨(x,y),ne⟩,rfl⟩

def floweredBase (d : ℕ) (hd : 2 ≤ d) : StrongDigraph where
  V := Fin d
  E := Fin d × Fin d
  ne := ⟨(⟨0,by omega⟩,⟨0,by omega⟩)⟩
  graph := floweredComplete d (by omega)
  strong := fun x y => .single ⟨(x,y),rfl⟩

def kautzBase (d : ℕ) (hd : 2 ≤ d) : StrongDigraph where
  V := Fin (d+1)
  E := {p : Fin (d+1) × Fin (d+1) // p.1 ≠ p.2}
  ne := ⟨⟨(⟨0,by omega⟩,⟨1,by omega⟩),by simp⟩⟩
  graph := completeDigraph d
  strong := by
    intro x y
    by_cases e : x = y
    · subst y; exact .refl
    exact .single ((complete_digraph d).2 x y e)

def deBruijn (d n : ℕ) (hd : 2 ≤ d) (_ : 1 ≤ n) := (floweredBase d hd).iterate (n-1)
def kautz (d n : ℕ) (hd : 2 ≤ d) (_ : 1 ≤ n) := (kautzBase d hd).iterate (n-1)

theorem binary_deBruijn :
    deBruijn 2 1 (by decide) (by decide) = floweredBase 2 (by decide) ∧
    deBruijn 2 2 (by decide) (by decide) = (deBruijn 2 1 (by decide) (by decide)).line ∧
    deBruijn 2 3 (by decide) (by decide) = (deBruijn 2 2 (by decide) (by decide)).line :=
  ⟨rfl,rfl,rfl⟩

theorem binary_kautz :
    kautz 2 1 (by decide) (by decide) = kautzBase 2 (by decide) ∧
    kautz 2 2 (by decide) (by decide) = (kautz 2 1 (by decide) (by decide)).line ∧
    kautz 2 3 (by decide) (by decide) = (kautz 2 2 (by decide) (by decide)).line :=
  ⟨rfl,rfl,rfl⟩

namespace StrongDigraph

theorem regular_diameter (X : StrongDigraph) (hd : 2 ≤ d) (reg : X.graph.Regular d)
    (one : X.graph.diameter = 1) (hn : 1 ≤ n) : (X.iterate (n-1)).graph.diameter = n := by
  have nc : ¬ X.graph.DirectedCycle := by
    intro c
    have eq : X.graph.size = X.graph.order := Fintype.card_congr (Equiv.ofBijective _ c.2.1)
    have pos : 0 < X.graph.order := Fintype.card_pos_iff.mpr X.graph.vertices
    rw [X.graph.regular_size reg] at eq
    exact (Nat.ne_of_gt hd) (Nat.eq_of_mul_eq_mul_left pos (by simpa using eq))
  rw [X.iterate_diameter nc,one,add_comm,← Nat.cast_one (R := ℕ∞),← Nat.cast_add,Nat.sub_add_cancel hn]

end StrongDigraph

theorem deBruijn_parameters (hd : 2 ≤ d) (hn : 1 ≤ n) :
    (deBruijn d n hd hn).graph.Strong ∧ (deBruijn d n hd hn).graph.Regular d ∧
    (deBruijn d n hd hn).graph.order = d^n := by
  obtain ⟨r,c⟩ := (floweredBase d hd).iterate_regular (d := d) (flowered_regular d (by omega)) (n-1)
  refine ⟨(deBruijn d n hd hn).strong,r,c.trans ?_⟩
  change d^(n-1) * Fintype.card (Fin d) = _
  rw [Fintype.card_fin,← pow_succ,Nat.sub_add_cancel hn]

theorem kautz_parameters (hd : 2 ≤ d) (hn : 1 ≤ n) :
    (kautz d n hd hn).graph.Strong ∧ (kautz d n hd hn).graph.Regular d ∧
    (kautz d n hd hn).graph.order = d^n + d^(n-1) := by
  obtain ⟨r,c⟩ := (kautzBase d hd).iterate_regular (d := d) (complete_regular d) (n-1)
  refine ⟨(kautz d n hd hn).strong,r,c.trans ?_⟩
  change d^(n-1) * Fintype.card (Fin (d+1)) = _
  rw [Fintype.card_fin,mul_add,mul_one,← pow_succ,Nat.sub_add_cancel hn]

theorem network_diameters (hd : 2 ≤ d) (hn : 1 ≤ n) :
    (deBruijn d n hd hn).graph.diameter = n ∧ (kautz d n hd hn).graph.diameter = n := by
  haveI : Nontrivial (Fin d) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin];omega)
  haveI : Nontrivial (Fin (d+1)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin];omega)
  constructor
  · apply (floweredBase d hd).regular_diameter hd (flowered_regular d (by omega)) _ hn
    exact (floweredComplete d (by omega)).diameter_one.mpr (fun x y _ => ⟨(x,y),rfl⟩)
  · apply (kautzBase d hd).regular_diameter hd (complete_regular d) _ hn
    exact (completeDigraph d).diameter_one.mpr (complete_digraph d).2

def DGraph.loops [Fintype E] [DecidableEq V] (D : DGraph V E) :=
  univ.filter (fun e => D.tail e = D.head e)

theorem DGraph.line_loops [Fintype E] [Nonempty E] [DecidableEq V] [DecidableEq E]
    (D : DGraph V E) : #D.line.loops = #D.loops := by
  apply card_bij (fun p _ => p.val.1)
  · intro p hp
    have eq : p.val.1 = p.val.2 := (mem_filter.mp hp).2
    exact mem_filter.mpr ⟨mem_univ _,(congrArg D.tail eq).trans p.property.symm⟩
  · intro p hp q hq e
    exact Subtype.ext (Prod.ext e (((show p.val.1 = p.val.2 from (mem_filter.mp hp).2).symm.trans
      e).trans (show q.val.1 = q.val.2 from (mem_filter.mp hq).2)))
  · intro a ha
    exact ⟨⟨(a,a),(mem_filter.mp ha).2.symm⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩

theorem StrongDigraph.iterate_loops (X : StrongDigraph) (n : ℕ) :
    #(X.iterate n).graph.loops = #X.graph.loops := by
  induction n with
  | zero => rfl
  | succ n ih => exact (X.iterate n).graph.line_loops.trans ih

theorem deBruijn_loops (hd : 2 ≤ d) (hn : 1 ≤ n) :
    #(deBruijn d n hd hn).graph.loops = d ∧
    Function.Injective (deBruijn d n hd hn).graph.ends := by
  constructor
  · refine ((floweredBase d hd).iterate_loops (n-1)).trans ?_
    change #(floweredComplete d (by omega)).loops = d
    refine Eq.trans ?_ (show #(univ : Finset (Fin d)) = d by simp)
    apply card_bij (fun p _ => p.1)
    · exact fun _ _ => mem_univ _
    · intro p hp q hq e
      exact Prod.ext e (((show p.1 = p.2 from (mem_filter.mp hp).2).symm.trans e).trans
        (show q.1 = q.2 from (mem_filter.mp hq).2))
    · exact fun x _ => ⟨(x,x),mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
  · unfold deBruijn
    cases n-1 with
    | zero => exact Function.injective_id
    | succ k => exact Subtype.val_injective

end Xu
