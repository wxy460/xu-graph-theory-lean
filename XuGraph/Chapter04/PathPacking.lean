import XuGraph.Chapter04.FlowPaths
import XuGraph.Chapter02.FundamentalBonds

namespace Xu
open Finset
open scoped Classical

variable {V E A : Type*} {x y : V} {k : ℕ} {R : E → V → V → Prop}

theorem packing_bound (F : A → List E) (L : List A) (B : Finset E)
    (d : (L.flatMap F).Nodup) (h : ∀ p ∈ L, ∃ e ∈ F p, e ∈ B) : L.length ≤ B.card := by
  induction L generalizing B with
  | nil => simp
  | cons p L ih =>
    rw [List.flatMap_cons,List.nodup_append] at d
    obtain ⟨e,i,j⟩ := h p List.mem_cons_self
    have u : L.length ≤ (B.erase e).card := by
      apply ih _ d.2.1
      intro q m
      obtain ⟨w,g,y⟩ := h q (List.mem_cons_of_mem _ m)
      exact ⟨w,g,mem_erase.mpr ⟨(d.2.2 _ i _ (List.mem_flatMap.mpr ⟨q,m,g⟩)).symm,y⟩⟩
    rw [card_erase_of_mem j] at u
    have t := card_pos.mpr ⟨e,j⟩
    rw [List.length_cons];omega

namespace Chain

def InternallyDisjoint (p q : Chain R x y) :=
  ∀ v, v ∈ p.vertices → v ∈ q.vertices → v = x ∨ v = y

def EdgeDisjoint (p q : Chain R x y) := List.Disjoint p.edges q.edges

def EdgePaths (R : E → V → V → Prop) (x y : V) (k : ℕ) :=
  ∃ L : List (Chain R x y), L.length = k ∧ (L.flatMap edges).Nodup ∧ ∀ p ∈ L, p.Path

def InnerPaths (R : E → V → V → Prop) (x y : V) (k : ℕ) :=
  ∃ L : List (Chain R x y), L.length = k ∧ L.Nodup ∧
    L.Pairwise InternallyDisjoint ∧ ∀ p ∈ L, p.Path

theorem edge_family (L : List (Chain R x y)) (h : ∀ p ∈ L, p.Path) :
    (L.flatMap edges).Nodup ↔ L.Pairwise EdgeDisjoint :=
  List.nodup_flatMap.trans (and_iff_right (fun p t => (h p t).1))

theorem EdgePaths.mono {j : ℕ} (p : EdgePaths R x y k) (m : j ≤ k) :
    EdgePaths R x y j := by
  obtain ⟨L,rfl,h,a⟩ := p
  refine ⟨L.take j,List.length_take.trans (min_eq_left m),?_,fun _ q => a _ (List.mem_of_mem_take q)⟩
  apply (edge_family _ (fun _ q => a _ (List.mem_of_mem_take q))).mpr
  exact ((edge_family _ a).mp h).sublist (List.take_sublist _ _)

theorem EdgePaths.bound {B : Finset E} (p : EdgePaths R x y k)
    (b : ∀ q : Chain R x y, ∃ e ∈ q.edges, e ∈ B) : k ≤ B.card := by
  obtain ⟨L,rfl,h,_⟩ := p
  exact packing_bound edges L B h (fun q _ => b q)

theorem leave (p : Chain R x y) {S : Set V} (i : x ∈ S) (j : y ∉ S) :
    ∃ e ∈ p.edges, ∃ a ∈ S, ∃ b ∉ S, R e a b := by
  induction p with
  | nil => contradiction
  | @cons a b c e t p ih =>
    by_cases h : b ∈ S
    · obtain ⟨f,r,q⟩ := ih h j
      exact ⟨f,List.mem_cons_of_mem _ r,q⟩
    exact ⟨e,List.mem_cons_self,a,i,b,h,t⟩

theorem EdgePaths.zero : EdgePaths R x y 0 := ⟨[],by simp⟩

noncomputable def eta (R : E → V → V → Prop) (x y : V) := sSup {k | EdgePaths R x y k}
noncomputable def zeta (R : E → V → V → Prop) (x y : V) := sSup {k | InnerPaths R x y k}

theorem EdgePaths.best (p : EdgePaths R x y k)
    (h : ∀ j, EdgePaths R x y j → j ≤ k) : eta R x y = k :=
  IsGreatest.csSup_eq (s := {j | EdgePaths R x y j}) ⟨p,fun j => h j⟩

end Chain

noncomputable def minSeparator (c : Set V → ℕ) (x y : V) :=
  sInf {k | ∃ S, x ∈ S ∧ y ∉ S ∧ c S = k}

theorem minSeparator_eq {c : Set V → ℕ} {S : Set V}
    (a : x ∈ S) (b : y ∉ S) (h : ∀ T, x ∈ T → y ∉ T → c S ≤ c T) :
    minSeparator c x y = c S := by
  apply IsLeast.csInf_eq
  refine ⟨⟨S,a,b,rfl⟩,?_⟩
  rintro _ ⟨T,u,w,rfl⟩
  exact h T u w

namespace DGraph
variable (D : DGraph V E) [Fintype E]

noncomputable def localEdge (x y : V) := minSeparator D.outSize x y

theorem packing_le_out {S : Set V} (a : x ∈ S) (b : y ∉ S)
    (p : Chain.EdgePaths D.step x y k) : k ≤ D.outSize S := by
  rw [outSize,← card_filter]
  apply p.bound
  intro q
  obtain ⟨e,t,u,i,v,j,h⟩ := q.leave a b
  exact ⟨e,t,mem_filter.mpr ⟨mem_univ _,by simp [Leaves,tail,head,show D.ends e = _ from h,i,j]⟩⟩

end DGraph

namespace UGraph
variable (G : UGraph V E) [Fintype E]

noncomputable def localEdge (x y : V) := minSeparator (fun S => (G.cutFin S).card) x y

theorem packing_le_cut {S : Set V} (a : x ∈ S) (b : y ∉ S)
    (p : Chain.EdgePaths G.step x y k) : k ≤ (G.cutFin S).card := by
  apply p.bound
  intro q
  obtain ⟨e,t,u,i,v,j,h⟩ := q.leave a b
  exact ⟨e,t,G.mem_cutFin.mpr ⟨u,i,v,j,h⟩⟩

end UGraph
end Xu
