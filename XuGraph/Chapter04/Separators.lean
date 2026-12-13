import XuGraph.Chapter04.PathPacking

namespace Xu.Chain
open Finset
open scoped Classical
variable {V E : Type*} {R : E → V → V → Prop} {x y : V} {k : ℕ} {S : Finset V}

def Avoiding (R : E → V → V → Prop) (S : Finset V) (x y : V) :=
  Relation.ReflTransGen (fun a b => a ∉ S ∧ b ∉ S ∧ ∃ e, R e a b) x y

def Separator (R : E → V → V → Prop) (x y : V) (S : Finset V) :=
  x ∉ S ∧ y ∉ S ∧ ∀ p : Chain R x y, ∃ v ∈ p.vertices, v ∈ S

def MinimumSeparator (R : E → V → V → Prop) (x y : V) (S : Finset V) :=
  Separator R x y S ∧ ∀ T, Separator R x y T → S.card ≤ T.card

noncomputable def kappa (R : E → V → V → Prop) (x y : V) :=
  sInf {k | ∃ S, Separator R x y S ∧ S.card = k}

theorem avoiding_walk (i : x ∉ S) : Avoiding R S x y ↔
    ∃ p : Chain R x y, ∀ v ∈ p.vertices, v ∉ S := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨.nil _,by simp [vertices,i]⟩
    | head t _ ih =>
      obtain ⟨_,m,e,z⟩ := t
      obtain ⟨p,a⟩ := ih m
      exact ⟨.cons e z p,by simp [vertices,i];exact a⟩
  rintro ⟨p,h⟩
  clear i
  induction p with
  | nil => exact .refl
  | @cons a b c e w p ih =>
    have t := fun v m => h v (List.mem_cons_of_mem a (l := p.vertices) m)
    exact Relation.ReflTransGen.head ⟨h _ List.mem_cons_self,t b p.start_mem,e,w⟩ (ih t)

theorem separator_iff (i : x ∉ S) (j : y ∉ S) :
    Separator R x y S ↔ ¬ Avoiding R S x y := by
  rw [avoiding_walk i]
  simp [Separator,i,j]

theorem separator_path_iff {ends : E → Sym2 V} (ok : Compatible R ends) (i : x ∉ S) (j : y ∉ S) :
    Separator R x y S ↔ ∀ p : Chain R x y, p.Path → ∃ v ∈ p.vertices, v ∈ S := by
  refine ⟨fun h p _ => h.2.2 p,fun h => ⟨i,j,fun p => ?_⟩⟩
  obtain ⟨q,m,n,_⟩ := p.erase_repetitions
  obtain ⟨v,t,u⟩ := h q (q.simple_path ok m)
  exact ⟨v,n.subset t,u⟩

theorem has_inner (p : Chain R x y) (d : x ≠ y) (h : ∀ e, ¬ R e x y) :
    ∃ v ∈ p.vertices, v ≠ x ∧ v ≠ y := by
  induction p with
  | nil => contradiction
  | @cons a b c e t p ih =>
    by_cases k : b = a
    · subst b
      obtain ⟨v,i,u⟩ := ih d h
      exact ⟨v,List.mem_cons_of_mem _ i,u⟩
    exact ⟨b,List.mem_cons_of_mem _ p.start_mem,k,fun w => h e (w ▸ t)⟩

theorem separator_exists [Fintype V] (d : x ≠ y) (h : ∀ e, ¬ R e x y) :
    ∃ S, Separator R x y S := by
  refine ⟨univ \ {x,y},by simp,by simp,fun p => ?_⟩
  obtain ⟨v,i,a,b⟩ := p.has_inner d h
  exact ⟨v,i,by simp [a,b]⟩

theorem separator_exists_iff [Fintype V] (d : x ≠ y) :
    (∃ S, Separator R x y S) ↔ ∀ e, ¬ R e x y := by
  refine ⟨?_,separator_exists d⟩
  rintro ⟨S,a,b,r⟩ e t
  obtain ⟨v,m,i⟩ := r (.cons e t (.nil y))
  simp only [vertices,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl <;> contradiction

theorem Separator.lower (a : Separator R x y S) : kappa R x y ≤ S.card :=
  Nat.sInf_le (show S.card ∈ {k | ∃ T, Separator R x y T ∧ T.card = k} from ⟨S,a,rfl⟩)

theorem min_separator (w : ∃ S, Separator R x y S) :
    ∃ S, MinimumSeparator R x y S ∧ S.card = kappa R x y := by
  obtain ⟨T,t⟩ := w
  obtain ⟨S,h,r⟩ := Nat.sInf_mem (s := {k | ∃ S, Separator R x y S ∧ S.card = k})
    ⟨_,T,t,rfl⟩
  exact ⟨S,⟨h,fun _ a => r.le.trans a.lower⟩,r⟩

theorem InnerPaths.zero : InnerPaths R x y 0 := ⟨[],by simp⟩

theorem InnerPaths.mono {j : ℕ} (p : InnerPaths R x y k) (l : j ≤ k) : InnerPaths R x y j := by
  obtain ⟨L,rfl,n,u,t⟩ := p
  have m := List.take_sublist j L
  exact ⟨L.take j,List.length_take.trans (min_eq_left l),m.nodup n,u.sublist m,
    fun _ i => t _ (m.subset i)⟩

theorem InnerPaths.bound (p : InnerPaths R x y k) (a : Separator R x y S) : k ≤ S.card := by
  obtain ⟨L,rfl,_,d,_⟩ := p
  let W := fun p : Chain R x y => ((p.vertices.toFinset.erase x).erase y).toList
  refine packing_bound W L S (List.nodup_flatMap.mpr ⟨fun _ _ => nodup_toList _,?_⟩) ?_
  · apply d.imp
    intro p q h v i j
    simp [W] at i j
    exact (h v i.2.2 j.2.2).elim i.2.1 i.1
  intro p _
  obtain ⟨v,m,t⟩ := a.2.2 p
  have u : v ≠ x := fun e => a.1 (e ▸ t)
  have w : v ≠ y := fun e => a.2.1 (e ▸ t)
  exact ⟨v,by simp [W,u,w,m],t⟩

theorem weak_vertex (w : ∃ S, Separator R x y S) : zeta R x y ≤ kappa R x y := by
  obtain ⟨S,t,e⟩ := min_separator w
  apply csSup_le (s := {k | InnerPaths R x y k}) ⟨0,InnerPaths.zero⟩
  exact fun _ (h : InnerPaths R x y _) => (h.bound t.1).trans e.le

theorem InnerPaths.best (p : InnerPaths R x y k)
    (h : ∀ j, InnerPaths R x y j → j ≤ k) : zeta R x y = k :=
  IsGreatest.csSup_eq (s := {j | InnerPaths R x y j}) ⟨p,fun j => h j⟩

theorem inner_map {A : Type*} (d : x ≠ y) (h : ∀ e, ¬ R e x y) {L : List A}
    {P : A → A → Prop} (m : L.Pairwise P) (g : A → Chain R x y)
    (f : ∀ a ∈ L, (g a).Path)
    (u : ∀ a ∈ L, ∀ b ∈ L, P a b → (g a).InternallyDisjoint (g b)) :
    InnerPaths R x y L.length := by
  have t : (L.map g).Pairwise InternallyDisjoint :=
    List.pairwise_map.mpr (m.imp_of_mem fun i j => u _ i _ j)
  refine ⟨L.map g,List.length_map g,?_,t,?_⟩
  · apply t.imp
    intro p q a eq
    subst q
    obtain ⟨v,i,l,r⟩ := p.has_inner d h
    exact (a v i i).elim l r
  intro p i
  obtain ⟨a,j,rfl⟩ := List.mem_map.mp i
  exact f a j

end Xu.Chain
