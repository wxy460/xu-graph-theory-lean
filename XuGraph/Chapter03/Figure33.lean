import XuGraph.Chapter03.EdgeCurvature

namespace Xu.Figure33
open Finset
abbrev Vertex := Fin 10
abbrev Edge := Fin 12
abbrev Face := Fin 6

def ends (e : Edge) : Vertex × Vertex :=
  ([(0,1),(2,0),(1,3),(1,5),(3,5),(5,3),(5,2),(2,4),(4,4),(3,2),(6,7),(8,9)] :
    List (Vertex × Vertex)).get e

def graph : UGraph Vertex Edge := ⟨inferInstance,fun e => s((ends e).1,(ends e).2)⟩

def sides (e : Edge) : Face × Face :=
  ([(0,2),(0,2),(2,3),(0,3),(3,4),(4,5),(0,5),(0,0),(0,1),(2,5),(2,2),(0,0)] :
    List (Face × Face)).get e

def assignment : FaceAssignment Edge Face :=
  ⟨fun p => if p.2 then (sides p.1).1 else (sides p.1).2⟩

abbrev Route := Vertex × List (Edge × Vertex)

def walks : Face → List Route :=
  ![[(0,[(0,1),(3,5),(6,2),(7,4),(8,4),(7,2),(1,0)]),(8,[(11,9),(11,8)])],
    [(4,[(8,4)])],
    [(0,[(0,1),(2,3),(9,2),(1,0)]),(6,[(10,7),(10,6)])],
    [(1,[(2,3),(4,5),(3,1)])],
    [(3,[(4,5),(5,3)])],
    [(2,[(9,3),(5,5),(6,2)])]]

def check (x y : Vertex) : List (Edge × Vertex) → Bool
  | [] => decide (x = y)
  | (e,z)::t => decide (graph.ends e = s(x,z)) && check z y t

theorem check_sound (x y : Vertex) (t : List (Edge × Vertex)) (h : check x y t = true) :
    ∃ p : graph.Walk x y, p.edges = t.map Prod.fst ∧ p.vertices = x :: t.map Prod.snd := by
  induction t generalizing x with
  | nil =>
    have eq : x = y := of_decide_eq_true h
    subst y
    exact ⟨.nil x,rfl,rfl⟩
  | cons a t ih =>
    obtain ⟨e,z⟩ := a
    obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp h
    obtain ⟨p,m,n⟩ := ih z b
    exact ⟨.cons e (of_decide_eq_true a) p,congrArg (e :: ·) m,congrArg (x :: ·) n⟩

theorem closed_walks (f : Face) (r : Route) (m : r ∈ walks f) :
    ∃ p : graph.Walk r.1 r.1, p.edges = r.2.map Prod.fst ∧
      p.vertices = r.1 :: r.2.map Prod.snd := by
  have h : ∀ i : Face, (walks i).all (fun a => check a.1 a.1 a.2) = true := by decide +kernel
  exact check_sound _ _ _ (List.all_eq_true.mp (h f) _ m)

def edges (i : Face) := (walks i).flatMap (fun a => a.2.map Prod.fst)

set_option maxHeartbeats 2000000 in
theorem multiplicities : ∀ f : Face, ∀ e : Edge, (edges f).count e =
    (if (sides e).1 = f then 1 else 0) + (if (sides e).2 = f then 1 else 0) := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem degrees : ∀ f : Face, (edges f).length = assignment.degree f ∧
    assignment.degree f = ![9,1,6,3,2,3] f := by decide +kernel

theorem handshake : (∑ i, (edges i).length) = 24 := by
  simp_rw [fun i => (degrees i).1]
  rw [assignment.degree_sum]
  decide

def label : Vertex → Fin 3 := ![0,0,0,0,0,0,1,1,2,2]
def root : Fin 3 → Vertex := ![2,6,8]

theorem label_constant (x y : Vertex) (c : graph.related.r x y) : label x = label y := by
  change Relation.ReflTransGen graph.Adj x y at c
  induction c with
  | refl => rfl
  | @tail a b _ t ih =>
    obtain ⟨i,h⟩ := t
    have z : ∀ e, label (ends e).1 = label (ends e).2 := by decide +kernel
    change s((ends i).1,(ends i).2) = s(a,b) at h
    apply ih.trans
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact z i
    exact (z i).symm

theorem to_root (x : Vertex) : graph.related.r x (root (label x)) := by
  have paths : ∀ a : Vertex, ∃ b : Vertex,
      (a = b ∨ ∃ e : Edge, graph.ends e = s(a,b)) ∧
      (b = root (label a) ∨ ∃ e : Edge, graph.ends e = s(b,root (label a))) := by decide +kernel
  have one (a b : Vertex) (h : a = b ∨ graph.Adj a b) : graph.related.r a b := by
    rcases h with rfl|k
    · exact .refl
    exact Relation.ReflTransGen.single k
  obtain ⟨b,m,n⟩ := paths x
  exact graph.related.iseqv.trans (one x b m) (one _ _ n)

theorem components : graph.components = 3 := by
  let f := Quotient.lift (s := graph.related) label (fun a b => label_constant a b)
  let g := fun i => Quotient.mk graph.related (root i)
  have l : Function.LeftInverse g f := by
    intro c
    induction c using Quotient.inductionOn with
    | _ x => exact (Quotient.sound (to_root x)).symm
  have r : Function.RightInverse g f := by
    change ∀ i, label (root i) = i
    decide +kernel
  rw [UGraph.components,Nat.card_congr (show Quotient graph.related ≃ Fin 3 from ⟨f,g,l,r⟩),
    Nat.card_fin]

theorem faces (R : graph.PlaneGraph) : R.faceCount = 6 := by
  have h := R.euler_components
  rw [components] at h
  change 10 + R.faceCount = 12 + 3 + 1 at h
  omega

end Xu.Figure33
