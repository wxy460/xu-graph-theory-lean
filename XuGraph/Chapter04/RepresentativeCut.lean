import XuGraph.Chapter04.Representatives

namespace Xu.Representatives
open Finset Node
open scoped Classical
variable {X : Type*} {m : ℕ} {A B : Fin m → Set X} {T : Finset X}

theorem large_separator
    (h : ∀ I J : Finset (Fin m), ∃ U : Finset X,
      U ⊆ T ∧ (↑U : Set X) ⊆ overlap A B I J ∧ I.card + J.card ≤ m + U.card)
    (S : Finset (Node m T)) (s : Chain.Separator (network A B T).step start stop S) :
    m ≤ S.card := by
  let L := univ.filter (fun i : Fin m => left i ∈ S)
  let R := univ.filter (fun j : Fin m => right j ∈ S)
  obtain ⟨U,t,w,k⟩ := h Lᶜ Rᶜ
  let f : ↥U → Node m T := fun v => middle ⟨v.val,t v.property⟩
  have inj : Function.Injective f := by
    intro a b h
    have z : (⟨a.val,t a.property⟩ : ↥T) = ⟨b.val,t b.property⟩ := Node.middle.inj h
    exact Subtype.ext (congrArg (fun v : ↥T => v.val) z)
  have sub : L.image left ∪ R.image right ∪ U.attach.image f ⊆ S := by
    intro a g
    rcases mem_union.mp g with z|z
    · rcases mem_union.mp z with l|r
      · obtain ⟨i,p,rfl⟩ := mem_image.mp l
        exact (mem_filter.mp p).2
      obtain ⟨i,p,rfl⟩ := mem_image.mp r
      exact (mem_filter.mp p).2
    obtain ⟨v,_,rfl⟩ := mem_image.mp z
    obtain ⟨p,q⟩ := w v.property
    obtain ⟨i,a,b⟩ := Set.mem_iUnion₂.mp p
    obtain ⟨j,c,d⟩ := Set.mem_iUnion₂.mp q
    have e := triple (v := (⟨v.val,t v.property⟩ : ↥T)) b d s
    exact (e.resolve_left (fun z => (mem_compl.mp a) (mem_filter.mpr ⟨mem_univ _,z⟩))).resolve_right
      fun z => (mem_compl.mp c) (mem_filter.mpr ⟨mem_univ _,z⟩)
  have lr : Disjoint (L.image (left : Fin m → Node m T)) (R.image right) := by
    rw [disjoint_left]
    simp
  have u : Disjoint (L.image left ∪ R.image right) (U.attach.image f) := by
    rw [disjoint_left]
    intro a b e
    obtain ⟨v,_,rfl⟩ := mem_image.mp e
    simp [f] at b
  have il : Function.Injective (left : Fin m → Node m T) := fun _ _ => Node.left.inj
  have ir : Function.Injective (right : Fin m → Node m T) := fun _ _ => Node.right.inj
  have b := card_le_card sub
  rw [card_union_of_disjoint u,card_union_of_disjoint lr,card_image_of_injective _ il,
    card_image_of_injective _ ir,card_image_of_injective _ inj,card_attach] at b
  rw [card_compl,card_compl,Fintype.card_fin] at k
  omega

def Seen (A B : Fin m → Set X) (P : Set (Node m T)) : Node m T → Prop
  | start => True
  | left i => left i ∈ P
  | middle v => middle v ∈ P ∧ ∃ i, left i ∈ P ∧ v.val ∈ A i
  | right j => right j ∈ P ∧ ∃ v : ↥T, middle v ∈ P ∧
      (∃ i, left i ∈ P ∧ v.val ∈ A i) ∧ v.val ∈ B j
  | stop => ∃ j, right j ∈ P ∧ ∃ v : ↥T, middle v ∈ P ∧
      (∃ i, left i ∈ P ∧ v.val ∈ A i) ∧ v.val ∈ B j

theorem seen_link {P : Set (Node m T)} {a b} (h : link A B T a b) (u : Seen A B P a)
    (w : b ∈ P) : Seen A B P b := by
  cases a <;> cases b <;> simp only [link,Seen] at * <;> first
    | contradiction
    | assumption
    | exact ⟨w,_,u,h⟩
    | exact ⟨w,_,u.1,u.2,h⟩
    | exact ⟨_,u⟩

theorem seen_walk {a b : Node m T} (p : (network A B T).DirectedWalk a b) {P : Set (Node m T)}
    (i : Seen A B P a) (t : ∀ v ∈ p.vertices, v ∈ P) : Seen A B P b := by
  induction p with
  | nil => exact i
  | @cons u v w e r q ih =>
    have z : link A B T u v := by
      have g : e.val = (u,v) := r
      have s := e.property
      rw [g] at s
      exact s
    have m := fun j l => t j (List.mem_cons_of_mem u (l := q.vertices) l)
    exact ih (seen_link z i (m _ q.start_mem)) m

theorem route_choice (p : (network A B T).DirectedWalk start stop) :
    ∃ (i j : Fin m) (v : ↥T), left i ∈ p.vertices ∧ right j ∈ p.vertices ∧
      middle v ∈ p.vertices ∧ v.val ∈ A i ∧ v.val ∈ B j := by
  have t := seen_walk p (P := {v | v ∈ p.vertices}) trivial (fun _ i => i)
  obtain ⟨j,a,v,b,⟨i,c,d⟩,e⟩ := t
  exact ⟨i,j,v,c,a,b,d,e⟩

end Xu.Representatives
