import XuGraph.Chapter02.Computation.MatrixBits
import XuGraph.Chapter01.LineObstructions

namespace Xu.Complexity.Stack

open Function Polynomial
variable {A B : Type} {Γ : Context A} {Δ : Context B} {f g : A → Word}
  {s : Store} {i j k n m : ℕ} {b : Bool}
variable {u v : A → ℕ} {p : Polynomial ℕ} {r : B → A}
open scoped Classical
noncomputable section
variable {P Q : A → Prop}

theorem encode_eq_grid {G : UGraph (Fin n) (Fin m)} {R : ℕ → ℕ → Prop}
    (h : ∀ a b, G.Adj a b ↔ R a.val b.val) : encodeGraph G = grid n n R := by
  unfold grid encodeGraph
  rw [← List.map_coe_finRange_eq_range,List.flatMap_map]
  congr 1
  funext x
  rw [List.map_map]
  exact List.map_congr_left (by intro y _;simp [Function.comp,bit,h])

theorem graph_grid (G : UGraph (Fin n) (Fin m)) :
    encodeGraph G = grid n n (fun i j => ∃ x y, G.Adj x y ∧ x.val = i ∧ y.val = j) := by
  apply encode_eq_grid
  exact fun x y => ⟨fun a => ⟨x,y,a,rfl,rfl⟩,fun ⟨u,v,t,e,f⟩ =>
    Fin.ext (a := u) (b := x) e ▸ Fin.ext (a := v) (b := y) f ▸ t⟩

@[simp] theorem graph_length (G : UGraph (Fin n) (Fin m)) : (encodeGraph G).length = n*n := by
  rw [graph_grid,grid_length]

theorem graph_cell (G : UGraph (Fin n) (Fin m)) (a b : Fin n) :
    cell (encodeGraph G) n a.val b.val ↔ G.Adj a b := by
  rw [graph_grid,grid_cell a.isLt b.isLt]
  exact ⟨fun ⟨u,v,t,e,f⟩ => (Fin.ext (b := a) e : u = a) ▸ (Fin.ext (b := b) f : v = b) ▸ t,
    fun t => ⟨a,b,t,rfl,rfl⟩⟩

def GraphBits (x : Word) (n : ℕ) :=
  0 < n ∧ x.length = n*n ∧ (∀ i < n, ¬ cell x n i i) ∧
    ∀ i < n, ∀ j < n, cell x n i j ↔ cell x n j i

theorem simple_exists {V : Type} [Fintype V] [Nonempty V] (H : SimpleGraph V) :
    ∃ (m : ℕ) (G : UGraph V (Fin m)), G.Simple ∧ ∀ a b, G.Adj a b ↔ H.Adj a b := by
  let α := H.edgeSet
  letI : Fintype α := Fintype.ofFinite _
  let e := (Fintype.equivFin α).symm
  let G : UGraph V (Fin (Fintype.card α)) := ⟨inferInstance,fun i => (e i).val⟩
  refine ⟨_,G,⟨fun i => H.not_isDiag_of_mem_edgeSet (e i).property,
    Subtype.val_injective.comp e.injective⟩,fun a b => ?_⟩
  rw [← H.mem_edgeSet]
  constructor
  · rintro ⟨i,t⟩
    exact (show (e i).val = s(a,b) from t) ▸ (e i).property
  intro t
  exact ⟨e.symm ⟨s(a,b),t⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩

theorem graphBits_iff {x : Word} : GraphBits x n ↔
    ∃ (m : ℕ) (G : UGraph (Fin n) (Fin m)), G.Simple ∧ encodeGraph G = x := by
  constructor
  · rintro ⟨p,l,d,t⟩
    letI : NeZero n := ⟨p.ne'⟩
    let H : SimpleGraph (Fin n) := ⟨fun a b => cell x n a.val b.val,
      fun a b => (t _ a.isLt _ b.isLt).mp,⟨fun a => d _ a.isLt⟩⟩
    obtain ⟨m,G,s,e⟩ := simple_exists H
    refine ⟨m,G,s,grid_ext (graph_length G) l (fun i hi j hj => ?_)⟩
    exact (graph_cell G ⟨i,hi⟩ ⟨j,hj⟩).trans (e _ _)
  rintro ⟨m,G,s,rfl⟩
  obtain ⟨v⟩ := G.vertices
  refine ⟨lt_of_le_of_lt (Nat.zero_le _) v.isLt,graph_length G,?_,?_⟩
  · intro i hi
    exact fun t => (G.toSimpleGraph s).loopless.irrefl ⟨i,hi⟩ ((graph_cell G ⟨i,hi⟩ ⟨i,hi⟩).mp t)
  intro i hi j hj
  exact (graph_cell G ⟨i,hi⟩ ⟨j,hj⟩).trans
    (Iff.trans ⟨G.adj_symm,G.adj_symm⟩ (graph_cell G ⟨j,hj⟩ ⟨i,hi⟩).symm)

theorem Calc.graph (h : Calc Γ f) (l : Num Γ u) :
    Test Γ (fun x => GraphBits (f x) (u x)) := by
  refine l.nonzero.and ((h.length.equal (l.mul l)).and (Test.and ?_ ?_))
  · apply l.ball (R := fun x i => ¬ cell (f x) (u x) i i)
    intro B Δ r e i hi _
    exact ((h.up e).cellAt (l.up e) hi hi).not
  apply l.ball₂ l (R := fun x i j => cell (f x) (u x) i j ↔ cell (f x) (u x) j i)
  intro B Δ r e i j hi hj _ _
  exact ((h.up e).cellAt (l.up e) hi hj).iff ((h.up e).cellAt (l.up e) hj hi)

def root (n : ℕ) := pick (n+1) (fun i => i*i = n)

@[simp] theorem root_square (n : ℕ) : root (n*n) = n := by
  apply pick_spec
  · cases n with
    | zero => decide
    | succ n => exact Nat.lt_succ_of_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  intro i _
  exact ⟨fun h => by nlinarith,by rintro rfl;rfl⟩

theorem Num.rootOf (h : Num Γ u) : Num Γ (fun x => root (u x)) := by
  apply h.succ.pickOf (R := fun x i => i*i = u x)
  intro B Δ r e i hi _
  exact (hi.mul hi).equal (h.up e)


end

end Xu.Complexity.Stack
