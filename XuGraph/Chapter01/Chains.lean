import XuGraph.Chapter01.Relations
import Mathlib.Data.List.Nodup

namespace Xu

inductive Chain {V E : Type*} (R : E → V → V → Prop) : V → V → Type _ where
  | nil (x : V) : Chain R x x
  | cons {x y z : V} (e : E) (step : R e x y) (rest : Chain R y z) : Chain R x z

variable {V E : Type*} {R : E → V → V → Prop} {x y z : V}

namespace Chain

def vertices : {x y : V} → Chain R x y → List V
  | x, _, .nil _ => [x]
  | x, _, .cons _ _ p => x :: p.vertices

def edges : {x y : V} → Chain R x y → List E
  | _, _, .nil _ => []
  | _, _, .cons e _ p => e :: p.edges

def endpoints (_ : Chain R x y) := (x,y)

def interior (p : Chain R x y) := p.vertices.tail.dropLast

def length (p : Chain R x y) := p.edges.length

def Trail (p : Chain R x y) := p.edges.Nodup

def Path (p : Chain R x y) := p.Trail ∧ p.interior.Nodup

def Closed (_ : Chain R x y) := x = y

def Circuit (p : Chain R x y) := p.Closed ∧ p.Trail

def Cycle (p : Chain R x y) := p.Closed ∧ p.Path

def Simple (p : Chain R x y) := p.vertices.Nodup

def Longest (p : Chain R x y) :=
  p.Path ∧ ∀ ⦃a b : V⦄ (q : Chain R a b), q.Path → q.length ≤ p.length

def Hamilton (p : Chain R x y) := p.Path ∧ ∀ a, a ∈ p.vertices

theorem length_vertices (p : Chain R x y) : p.vertices.length = p.length + 1 := by
  induction p with
  | nil => rfl
  | cons _ _ p ih => simp [vertices, length, edges] at ih ⊢; exact ih

theorem start_mem (p : Chain R x y) : x ∈ p.vertices := by
  cases p <;> simp [vertices]

theorem end_mem (p : Chain R x y) : y ∈ p.vertices := by
  induction p with
  | nil => simp [vertices]
  | cons e h p ih => exact List.mem_cons_of_mem _ ih

def Compatible (R : E → V → V → Prop) (ends : E → Sym2 V) :=
  ∀ ⦃e a b⦄, R e a b → ends e = s(a,b)

theorem vertex_of_edge {ends : E → Sym2 V} (ok : Compatible R ends)
    (p : Chain R x y) {e : E} (he : e ∈ p.edges) {v : V} (hv : v ∈ ends e) :
    v ∈ p.vertices := by
  induction p with
  | nil => simp [edges] at he
  | @cons a b c f step p ih =>
    rcases List.mem_cons.mp he with rfl | he
    · rw [ok step, Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ p.start_mem
    exact List.mem_cons_of_mem _ (ih he)

theorem simple_path {ends : E → Sym2 V} (ok : Compatible R ends)
    (p : Chain R x y) (h : p.Simple) : p.Path := by
  refine ⟨?_,(List.dropLast_sublist _).nodup ((List.tail_sublist _).nodup h)⟩
  induction p with
  | nil => exact List.nodup_nil
  | @cons a b c e step p ih =>
    obtain ⟨absent,nd⟩ := List.nodup_cons.mp h
    exact List.nodup_cons.mpr ⟨fun he => absent
      (vertex_of_edge ok p he (by rw [ok step,Sym2.mem_iff]; exact .inl rfl)),ih nd⟩

theorem suffix (p : Chain R x y) (hz : z ∈ p.vertices) :
    ∃ q : Chain R z y, q.vertices.Sublist p.vertices ∧ q.edges.Sublist p.edges := by
  induction p with
  | nil a =>
    obtain rfl := List.mem_singleton.mp hz
    exact ⟨.nil _, .refl _, .refl _⟩
  | @cons a b c e step p ih =>
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨.cons e step p, .refl _, .refl _⟩
    obtain ⟨q,v,f⟩ := ih hz
    exact ⟨q,List.sublist_cons_of_sublist _ v,List.sublist_cons_of_sublist _ f⟩

theorem erase_repetitions (p : Chain R x y) :
    ∃ q : Chain R x y, q.Simple ∧ q.vertices.Sublist p.vertices ∧ q.edges.Sublist p.edges := by
  induction p with
  | nil x => exact ⟨.nil x,List.nodup_singleton x,.refl _,.refl _⟩
  | @cons a b c e step p ih =>
    obtain ⟨q,nd,v,f⟩ := ih
    by_cases seen : a ∈ q.vertices
    · obtain ⟨r,vr,fr⟩ := q.suffix seen
      exact ⟨r,vr.nodup nd,List.sublist_cons_of_sublist _ (vr.trans v),
        List.sublist_cons_of_sublist _ (fr.trans f)⟩
    exact ⟨.cons e step q,List.nodup_cons.mpr ⟨seen,nd⟩,v.cons₂ _,f.cons₂ _⟩

theorem reach (p : Chain R x y) : Relation.ReflTransGen (fun a b => ∃ e, R e a b) x y := by
  induction p with
  | nil => exact .refl
  | cons e step p ih => exact .head ⟨e,step⟩ ih

theorem of_reach (h : Relation.ReflTransGen (fun a b => ∃ e, R e a b) x y) :
    Nonempty (Chain R x y) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨.nil _⟩
  | head step _ ih =>
    obtain ⟨e,r⟩ := step
    obtain ⟨p⟩ := ih
    exact ⟨.cons e r p⟩

theorem path_iff_reach {ends : E → Sym2 V} (ok : Compatible R ends) (x y : V) :
    (∃ p : Chain R x y, p.Path) ↔ Relation.ReflTransGen (fun a b => ∃ e, R e a b) x y := by
  refine ⟨fun ⟨p,_⟩ => p.reach,fun h => ?_⟩
  obtain ⟨p⟩ := of_reach h
  obtain ⟨q,nd,_⟩ := p.erase_repetitions
  exact ⟨q,simple_path ok q nd⟩

end Chain

namespace UGraph
variable (G : UGraph V E)

abbrev Walk := Chain (fun e a b => G.ends e = s(a,b))

theorem path_iff_reach (x y : V) :
    (∃ p : G.Walk x y, p.Path) ↔ Relation.ReflTransGen G.Adj x y :=
  Chain.path_iff_reach (ends := G.ends) (fun _ _ _ h => h) _ _

end UGraph

namespace DGraph
variable (D : DGraph V E)

abbrev Walk := D.underlying.Walk

abbrev DirectedWalk := Chain (fun a x y => D.ends a = (x,y))

theorem compatible : Chain.Compatible (fun a x y => D.ends a = (x,y)) D.underlying.ends := by
  intro a x y e
  simp [underlying,tail,head,e]

theorem underlying_adj (x y : V) : D.underlying.Adj x y ↔ D.Adj x y := by
  constructor
  · rintro ⟨e,h⟩
    rcases Sym2.eq_iff.mp h with ⟨a,b⟩|⟨a,b⟩
    · exact .inl ⟨e,Prod.ext a b⟩
    · exact .inr ⟨e,Prod.ext a b⟩
  · rintro (⟨e,h⟩|⟨e,h⟩)
    · exact ⟨e,D.compatible h⟩
    · exact ⟨e,(D.compatible h).trans (Sym2.eq_swap ..)⟩

theorem path_iff_reach (x y : V) : (∃ p : D.DirectedWalk x y, p.Path) ↔ D.Reaches x y :=
  Chain.path_iff_reach D.compatible x y

theorem walk_path_iff (x y : V) :
    (∃ p : D.Walk x y, p.Path) ↔ Relation.ReflTransGen D.Adj x y := by
  rw [D.underlying.path_iff_reach,show D.underlying.Adj = D.Adj from
    funext fun a => funext fun b => propext (D.underlying_adj a b)]

theorem path_iff_cut (x y : V) :
    (∃ p : D.DirectedWalk x y, p.Path) ↔
    ∀ S : Set V, x ∈ S → y ∉ S → (D.outCut S).Nonempty :=
  (D.path_iff_reach x y).trans (D.reach_iff_cut x y)

end DGraph
end Xu
