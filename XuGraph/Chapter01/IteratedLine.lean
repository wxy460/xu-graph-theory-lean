import XuGraph.Chapter01.LineCounts

namespace Xu
universe u
variable {V E W F U A : Type*}

theorem DGraph.Isomorphic.trans {D : DGraph V E} {H : DGraph W F} {K : DGraph U A}
    (h : D.Isomorphic H) (g : H.Isomorphic K) : D.Isomorphic K := by
  obtain ⟨p⟩ := h
  obtain ⟨q⟩ := g
  refine ⟨⟨p.vertex.trans q.vertex,p.edge.trans q.edge,?_⟩⟩
  intro a
  simp only [Equiv.trans_apply,q.map_ends,DGraph.tail,DGraph.head,p.map_ends]

theorem DGraph.Isomorphic.symm {D : DGraph V E} {H : DGraph W F}
    (h : D.Isomorphic H) : H.Isomorphic D := by
  obtain ⟨p⟩ := h
  refine ⟨⟨p.vertex.symm,p.edge.symm,?_⟩⟩
  intro a
  obtain ⟨e,rfl⟩ := p.edge.surjective a
  simp only [Equiv.symm_apply_apply,DGraph.tail,DGraph.head,p.map_ends]

theorem DGraph.regular_size [Fintype V] [Fintype E] [DecidableEq V] (D : DGraph V E)
    {d : ℕ} (h : D.Regular d) : D.size = D.order * d := by
  rw [← D.degree_sums.1,Finset.sum_congr rfl (fun x _ => (h x).1)]
  simp [DGraph.order]

theorem DGraph.line_cycle [Fintype V] [Fintype E] [Nonempty E] [DecidableEq V]
    (D : DGraph V E) (s : D.Strong) : D.line.DirectedCycle ↔ D.DirectedCycle := by
  constructor
  · intro c
    have inj : Function.Injective D.head := by
      intro a b h
      obtain ⟨e,he⟩ := (D.strong_ends s).1 (D.head a)
      have eq := c.2.2.1 (a₁ := ⟨(a,e),he.symm⟩) (a₂ := ⟨(b,e),h.symm.trans he.symm⟩) rfl
      exact congrArg (fun t => t.val.1) eq
    exact D.cycle_of_count s (Fintype.card_congr (Equiv.ofBijective D.head
      ⟨inj,(D.strong_ends s).2⟩))
  · intro c
    have he := DGraph.iso_counts (D.cycle_line_iso c)
    obtain ⟨a⟩ := ‹Nonempty E›
    obtain ⟨e,h⟩ := (D.strong_ends s).1 (D.head a)
    letI : Nonempty {p : E × E // D.head p.1 = D.tail p.2} := ⟨⟨(a,e),h.symm⟩⟩
    exact D.line.cycle_of_count (D.line_strong s) he.2.symm

inductive DGraph.Iterated (D : DGraph V E) :
    ℕ → {W F : Type u} → DGraph W F → Prop
  | zero {W F : Type u} {H : DGraph W F} (h : H.Isomorphic D) : Iterated D 0 H
  | step {n : ℕ} {W F : Type u} {H : DGraph W F} [Nonempty F]
      (h : Iterated D n H) : Iterated D (n+1) H.line

structure StrongDigraph where
  V : Type u
  E : Type u
  [fv : Fintype V]
  [fe : Fintype E]
  [dv : DecidableEq V]
  [de : DecidableEq E]
  [ne : Nonempty E]
  graph : DGraph V E
  strong : graph.Strong

attribute [instance] StrongDigraph.fv StrongDigraph.fe StrongDigraph.dv StrongDigraph.de
  StrongDigraph.ne

namespace StrongDigraph
variable (X : StrongDigraph.{u})

def line : StrongDigraph.{u} where
  V := X.E
  E := {p : X.E × X.E // X.graph.head p.1 = X.graph.tail p.2}
  ne := by
    obtain ⟨a⟩ := X.ne
    obtain ⟨e,h⟩ := (X.graph.strong_ends X.strong).1 (X.graph.head a)
    exact ⟨⟨(a,e),h.symm⟩⟩
  graph := X.graph.line
  strong := X.graph.line_strong X.strong

def iterate : ℕ → StrongDigraph.{u}
  | 0 => X
  | n+1 => (iterate n).line

theorem iterate_spec (n : ℕ) : X.graph.Iterated n (X.iterate n).graph := by
  induction n with
  | zero => exact .zero ⟨⟨Equiv.refl _,Equiv.refl _,fun _ => rfl⟩⟩
  | succ n ih => exact DGraph.Iterated.step (H := (X.iterate n).graph) ih

theorem iterate_strong (n : ℕ) : (X.iterate n).graph.Strong := (X.iterate n).strong

theorem iterate_regular {d : ℕ} (h : X.graph.Regular d) (n : ℕ) :
    (X.iterate n).graph.Regular d ∧ (X.iterate n).graph.order = d^n * X.graph.order := by
  induction n with
  | zero => exact ⟨h,by rw [pow_zero,one_mul]; rfl⟩
  | succ n ih =>
    refine ⟨(X.iterate n).graph.line_regular ih.1,?_⟩
    change (X.iterate n).graph.size = _
    rw [(X.iterate n).graph.regular_size ih.1,ih.2,pow_succ]
    ring

theorem iterate_cycle (n : ℕ) :
    (X.iterate n).graph.DirectedCycle ↔ X.graph.DirectedCycle := by
  induction n with
  | zero => rfl
  | succ n ih => exact ((X.iterate n).graph.line_cycle (X.iterate n).strong).trans ih

theorem iterate_diameter (nc : ¬ X.graph.DirectedCycle) (n : ℕ) :
    (X.iterate n).graph.diameter = X.graph.diameter + n := by
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
    have h := (X.iterate n).graph.line_increase (X.iterate n).strong
      (fun c => nc ((X.iterate_cycle n).mp c))
    rw [ih,add_assoc,← Nat.cast_one,← Nat.cast_add] at h
    exact h

theorem iterate_iso {n : ℕ} (pos : 0 < n) :
    (X.iterate n).graph.Isomorphic X.graph ↔ X.graph.DirectedCycle := by
  constructor
  · intro iso
    by_contra nc
    have eq := DGraph.iso_diameter iso
    obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp (X.graph.diameter_finite.mpr X.strong)
    rw [X.iterate_diameter nc,← hk,← Nat.cast_add] at eq
    have : k+n = k := Nat.cast_injective eq
    omega
  · intro h
    clear pos
    induction n with
    | zero => exact ⟨⟨Equiv.refl _,Equiv.refl _,fun _ => rfl⟩⟩
    | succ n ih => exact ((X.iterate n).graph.cycle_line_iso ((X.iterate_cycle n).mpr h)).symm.trans ih

end StrongDigraph
end Xu
