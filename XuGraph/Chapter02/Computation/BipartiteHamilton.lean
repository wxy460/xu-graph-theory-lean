import XuGraph.Chapter02.Computation.HamiltonHardness
import XuGraph.Chapter01.BipartiteCriterion

namespace Xu.Complexity.Stack

open Function Polynomial
variable {A B : Type} {Γ : Context A} {Δ : Context B} {f g : A → Word}
  {s : Store} {i j k n m : ℕ} {b : Bool}
variable {u v : A → ℕ} {p : Polynomial ℕ} {r : B → A}
open scoped Classical
noncomputable section
variable {P Q : A → Prop}
variable {F G : A → (ℕ → Bool) → Prop} {q : Polynomial ℕ}
variable {α β γ : Type} {f₀ : A → Valuation → α} {g₀ : A → Valuation → β}
namespace Lanes
open Xu.Decision


def bipartiteLanguage : Problem :=
  {x | ∃ (n m : ℕ) (G : UGraph (Fin n) (Fin m)),
    G.Simple ∧ encodeGraph G = x ∧ G.Hamiltonian ∧ G.Bipartite}

def TwoColors (x y : Word) (n : ℕ) :=
  ∀ i < n, ∀ j < n, cell x n i j → ¬(cell y n i 0 ↔ cell y n j 0)

theorem two_colors {G : UGraph (Fin n) (Fin m)} (l : 3 ≤ n) :
    G.Bipartite ↔ ∃ y : Word, y.length = n*n ∧ TwoColors (encodeGraph G) y n := by
  constructor
  · rintro ⟨c,_,a⟩
    let s (i _ : ℕ) := ∃ x : Fin n, x.val = i ∧ c x = true
    refine ⟨grid n n s,grid_length _ _ _,fun i hi j hj h t => ?_⟩
    have d (x : Fin n) : cell (grid n n s) n x.val 0 ↔ c x = true := by
      rw [grid_cell x.isLt (by omega)]
      exact ⟨fun ⟨y,b,e⟩ => (Fin.ext b : y = x) ▸ e,fun e => ⟨x,rfl,e⟩⟩
    have p := a _ _ ((graph_cell G ⟨i,hi⟩ ⟨j,hj⟩).mp h)
    have q := (d ⟨i,hi⟩).symm.trans (t.trans (d ⟨j,hj⟩))
    exact p (Bool.eq_iff_iff.mpr q)
  rintro ⟨y,_,h⟩
  letI : Nontrivial (Fin n) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp⟩⟩
  apply G.bipartite_of_coloring (fun x => bit (cell y n x.val 0))
  intro i j a e
  exact h i i.isLt j j.isLt ((graph_cell G i j).mpr a)
    (bit_true.symm.trans ((Bool.eq_iff_iff.mp e).trans bit_true))

def BipartiteCheck (x y : Word) :=
  HamiltonCheck x (y.take x.length) ∧ TwoColors x (y.drop x.length) (root x.length)

theorem bipartite_algorithm (a : Calc Γ f) (b : Calc Γ g) :
    Test Γ (fun x => BipartiteCheck (f x) (g x)) := by
  have d := a.length.rootOf
  have w := b.drop a.length
  refine (hamilton_algorithm a (b.take a.length)).and ?_
  apply d.ball₂ d (R := fun x i j =>
    let n := root (f x).length
    let y := (g x).drop (f x).length
    cell (f x) n i j → ¬(cell y n i 0 ↔ cell y n j 0))
  intro B Δ r e i j hi hj _ _
  have t := d.up e
  exact ((a.up e).cellAt t hi hj).imp (((w.up e).cellAt t hi (.const 0)).iff
    ((w.up e).cellAt t hj (.const 0))).not

theorem bipartite_correct (x : Word) :
    x ∈ bipartiteLanguage ↔ ∃ y : Word, y.length = x.length + x.length ∧ BipartiteCheck x y := by
  constructor
  · rintro ⟨n,m,G,s,rfl,p,v⟩
    obtain ⟨y,l,h⟩ := (hamilton_correct _).mp ⟨n,m,G,s,rfl,p⟩
    have k : 3 ≤ n := by simpa only [graph_length,root_square] using h.1
    obtain ⟨z,t,a⟩ := (two_colors k).mp v
    rw [← graph_length G] at t
    refine ⟨y ++ z,by rw [List.length_append,l,t],?_⟩
    rw [BipartiteCheck,← l,List.take_left,List.drop_left,l,graph_length,root_square]
    exact ⟨h,a⟩
  rintro ⟨y,t,h,a⟩
  obtain ⟨n,m,G,s,rfl,p⟩ := (hamilton_correct x).mpr
    ⟨y.take x.length,by rw [List.length_take,t];omega,h⟩
  have k : 3 ≤ n := by simpa only [graph_length,root_square] using h.1
  rw [graph_length,root_square] at a
  refine ⟨n,m,G,s,rfl,p,(two_colors k).mpr ⟨_,?_,a⟩⟩
  rw [List.length_drop,t,graph_length]
  omega

theorem bipartite_np : NP bipartiteLanguage :=
  np_of_check (X+X) BipartiteCheck (fun a b => bipartite_algorithm a b)
    (by simpa only [eval_add,eval_X] using bipartite_correct)

theorem bipartite_sub : bipartiteLanguage ⊆ hamiltonLanguage :=
  fun _ ⟨n,m,G,s,e,p,_⟩ => ⟨n,m,G,s,e,p⟩

theorem edge_parity {R : ℕ → ℕ → Prop} (h : edgeAt R i j) : i%2 ≠ j%2 := by
  unfold edgeAt linkAt at h
  omega

theorem satGraph_bipartite (n m : ℕ) (L : LiteralTable) :
    satGraph n m L ∈ bipartiteLanguage ↔ ∃ w, Satisfied n m L w := by
  refine ⟨fun p => (satGraph_iff n m L).mp (bipartite_sub p),fun z => ?_⟩
  have h := (satGraph_iff n m L).mpr z
  let N := total n m * 4
  have l : 3 ≤ N := by unfold N total;omega
  let R := edgeAt (arcAt n m L)
  letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  let H : SimpleGraph (Fin N) :=
    ⟨fun x y => R x.val y.val,fun _ _ t => t.symm,⟨fun i => edge_loop _ _⟩⟩
  obtain ⟨d,G,s,p⟩ := simple_exists H
  have e : encodeGraph G = satGraph n m L := encode_eq_grid (R := R) p
  refine ⟨N,d,G,s,e,(encoded_ham s (by omega)).mp (e.symm ▸ h),?_⟩
  refine ⟨fun x => decide (x.val%2 = 1),?_,?_⟩
  · rintro (_|_)
    · exact ⟨⟨0,by omega⟩,rfl⟩
    exact ⟨⟨1,by omega⟩,rfl⟩
  intro x y a b
  have k := edge_parity (R := arcAt n m L) ((p _ _).mp a)
  simp only [decide_eq_decide] at b
  omega

theorem bipartite_complete : NPComplete bipartiteLanguage :=
  ⟨bipartite_np,hard_by_sat (satGraph_time.reduction
    (fun h => empty_no_graph (bipartite_sub h)) satGraph_bipartite)⟩

end Lanes

end

end Xu.Complexity.Stack
