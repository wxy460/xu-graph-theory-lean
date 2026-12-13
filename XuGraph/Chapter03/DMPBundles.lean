import XuGraph.Chapter03.GraphBranches

namespace Xu.DMP
open Relation
variable {E : Type*}

def gather (join : E → E → Bool) : List E → List (List E)
  | [] => []
  | e :: t =>
    let gs := gather join t
    let hit (b : List E) := b.any (join e)
    (e :: (gs.filter hit).flatten) :: gs.filter (fun b => !hit b)

variable {join : E → E → Bool} {r : E → E → Prop}

theorem cover (join : E → E → Bool) (t : List E) (x : E) :
    (∃ b ∈ gather join t, x ∈ b) ↔ x ∈ t := by
  induction t with
  | nil => simp [gather]
  | cons e t ih =>
    let gs := gather join t
    let hit (b : List E) := b.any (join e)
    change (∃ b ∈ (e :: (gs.filter hit).flatten) :: gs.filter (fun b => !hit b), x ∈ b) ↔ _
    constructor
    · rintro ⟨b,u,v⟩
      rcases List.mem_cons.mp u with rfl|k
      · rcases List.mem_cons.mp v with rfl|m
        · exact List.mem_cons_self
        obtain ⟨a,l,i⟩ := List.mem_flatten.mp m
        exact List.mem_cons_of_mem _ (ih.mp ⟨a,(List.mem_filter.mp l).1,i⟩)
      exact List.mem_cons_of_mem _ (ih.mp ⟨_,(List.mem_filter.mp k).1,v⟩)
    intro m
    rcases List.mem_cons.mp m with rfl|k
    · exact ⟨_,List.mem_cons_self,List.mem_cons_self⟩
    obtain ⟨b,u,v⟩ := ih.mpr k
    by_cases h : hit b
    · exact ⟨_,List.mem_cons_self,List.mem_cons_of_mem _ (List.mem_flatten.mpr
        ⟨b,List.mem_filter.mpr ⟨u,h⟩,v⟩)⟩
    exact ⟨b,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨u,by simp [h]⟩),v⟩

theorem nonempty (join : E → E → Bool) (t : List E) :
    ∀ b ∈ gather join t, ∃ e, e ∈ b := by
  induction t with
  | nil => simp [gather]
  | cons e t ih =>
    intro b u
    rw [gather] at u
    rcases List.mem_cons.mp u with rfl|k
    · exact ⟨e,List.mem_cons_self⟩
    exact ih _ (List.mem_filter.mp k).1

variable (ok : ∀ e f, join e f ↔ r e f) (sym : ∀ ⦃e f⦄, r e f → r f e)
include ok sym

theorem related (t : List E) : ∀ b ∈ gather join t, ∀ x ∈ b, ∀ y ∈ b, ReflTransGen r x y := by
  induction t with
  | nil => simp [gather]
  | cons e t ih =>
    intro b u
    rw [gather] at u
    rcases List.mem_cons.mp u with rfl|k
    · have from_e (x : E) (h : x ∈ e :: ((gather join t).filter
          (fun b => b.any (join e))).flatten) : ReflTransGen r e x := by
        rcases List.mem_cons.mp h with rfl|m
        · exact .refl
        obtain ⟨a,s,i⟩ := List.mem_flatten.mp m
        obtain ⟨l,j⟩ := List.mem_filter.mp s
        obtain ⟨z,p,q⟩ := List.any_eq_true.mp j
        exact .head ((ok _ _).mp q) (ih a l _ p _ i)
      exact fun x i y j => (ReflTransGen.symmetric (r := r) (fun _ _ a => sym a)
        (from_e x i)).trans (from_e y j)
    exact ih _ (List.mem_filter.mp k).1

theorem closed (t : List E) :
    ∀ b ∈ gather join t, ∀ x ∈ b, ∀ y ∈ t, r x y → y ∈ b := by
  induction t with
  | nil => simp [gather]
  | cons e t ih =>
    intro b u x i y j p
    rw [gather] at u
    rcases List.mem_cons.mp u with rfl|k
    · rcases List.mem_cons.mp j with rfl|v
      · exact List.mem_cons_self
      apply List.mem_cons_of_mem
      apply List.mem_flatten.mpr
      rcases List.mem_cons.mp i with rfl|w
      · obtain ⟨a,l,m⟩ := (cover join _ _).mpr v
        exact ⟨a,List.mem_filter.mpr ⟨l,List.any_eq_true.mpr ⟨_,m,(ok _ _).mpr p⟩⟩,m⟩
      obtain ⟨a,l,m⟩ := List.mem_flatten.mp w
      exact ⟨a,l,ih _ (List.mem_filter.mp l).1 _ m _ v p⟩
    obtain ⟨l,n⟩ := List.mem_filter.mp k
    rcases List.mem_cons.mp j with rfl|v
    · have f : b.any (join y) = true := List.any_eq_true.mpr ⟨x,i,(ok _ _).mpr (sym p)⟩
      simp [f] at n
    exact ih _ l _ i _ v p

theorem exact_class (t : List E) (outside : ∀ ⦃e f⦄, r e f → f ∈ t)
    (b : List E) (u : b ∈ gather join t) (x : E) (i : x ∈ b) (y : E) :
    y ∈ b ↔ ReflTransGen r x y := by
  refine ⟨related ok sym t b u x i y,fun k => ?_⟩
  induction k with
  | refl => exact i
  | tail _ h ih => exact closed ok sym t _ u _ ih _ (outside h) h

end Xu.DMP

namespace Xu.UGraph
open DMP
variable {V E : Type*} {G : UGraph V E} {H : Subgraph G.Inc}

theorem gather_branch {join : E → E → Bool}
    (ok : ∀ e f, join e f ↔ G.outsideStep H e f)
    {t : List E} (rem : ∀ e, e ∈ t ↔ e ∉ H.edges)
    (b : List E) (u : b ∈ gather join t) (x : E) (i : x ∈ b) :
    ∃ B, G.IsBranch H B ∧ (∀ y, y ∈ b ↔ y ∈ B.edges) ∧
      ∀ v, v ∈ G.contact H B ↔ (∃ e ∈ b, G.Inc e v) ∧ v ∈ H.verts := by
  let a : ↥(H.edgesᶜ : Set E) := ⟨x,(rem x).mp ((cover join t x).mp ⟨b,u,i⟩)⟩
  have h (y : E) : y ∈ b ↔ y ∈ (G.hBranch H a).edges :=
    exact_class ok (fun _ _ ⟨v,j,p,q⟩ => ⟨v,j,q,p⟩) t (fun _ f r => (rem f).mpr r.right)
      b u x i y
  exact ⟨_,⟨a,rfl⟩,h,fun v => by simp only [h];rfl⟩

theorem gather_exhaustive {join : E → E → Bool}
    (ok : ∀ e f, join e f ↔ G.outsideStep H e f)
    {t : List E} (rem : ∀ e, e ∈ t ↔ e ∉ H.edges)
    {B : Subgraph G.Inc} (k : G.IsBranch H B) :
    ∃ b ∈ gather join t, ∀ y, y ∈ b ↔ y ∈ B.edges := by
  obtain ⟨a,rfl⟩ := k
  obtain ⟨b,u,i⟩ := (cover join t a.val).mpr ((rem _).mpr a.property)
  exact ⟨b,u,exact_class ok (fun _ _ ⟨v,j,p,q⟩ => ⟨v,j,q,p⟩) t
    (fun _ f r => (rem f).mpr r.right) b u _ i⟩

end Xu.UGraph
