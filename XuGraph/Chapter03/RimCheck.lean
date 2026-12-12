import XuGraph.Chapter03.Peripheral

namespace Xu
open Finset

structure Rim (V E : Type*) where
  start : V
  route : List (E × V)
  root : E
  parents : List (E × E × V)

namespace Rim
variable {V E : Type*} (G : UGraph V E) (F : Rim V E) [DecidableEq V] [DecidableEq E]

def walk (x y : V) : List (E × V) → Bool
  | [] => decide (x = y)
  | (e,z)::t => decide (G.ends e = s(x,z)) && walk z y t

omit [DecidableEq E] in
theorem walk_sound (x y : V) (t : List (E × V)) (h : walk G x y t = true) :
    ∃ p : G.Walk x y, p.edges = t.map Prod.fst ∧ p.vertices = x :: t.map Prod.snd := by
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

def sides := F.route.map Prod.fst

def edges := F.sides.toFinset

def links (C : List E) (a : E) : List (E × E × V) → Bool
  | [] => true
  | (e,b,v)::t =>
    decide (b = a ∨ b ∈ t.map Prod.fst) && decide (v ∈ G.ends e) && decide (v ∈ G.ends b) &&
    decide (∀ i ∈ C, v ∉ G.ends i) && links C a t

theorem links_sound {C : List E} {a : E} {t : List (E × E × V)} (h : links G C a t = true)
    {α : Type} (f : E → α) (p : ∀ e b v, (∀ i ∈ C.toFinset, ¬ G.Inc i v) →
      G.Inc e v → G.Inc b v → f e = f b) :
    ∀ e ∈ t.map Prod.fst, f e = f a := by
  induction t with
  | nil => simp
  | cons x t ih =>
    obtain ⟨e,b,v⟩ := x
    simp only [links,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨m,i⟩,j⟩,n⟩,k⟩ := h
    intro l hl
    rcases List.mem_cons.mp hl with rfl|hl
    · refine (p _ b v (by simpa only [List.mem_toFinset,UGraph.Inc] using n) i j).trans ?_
      exact m.elim (congrArg f) (ih k b)
    exact ih k l hl

abbrev valid :=
  walk G F.start F.start F.route = true ∧ F.route ≠ [] ∧
  (F.route.map Prod.snd).Nodup ∧ F.sides.Nodup ∧
  links G F.sides F.root F.parents = true ∧
  ∀ e, e ∈ F.sides ∨ e = F.root ∨ e ∈ F.parents.map Prod.fst

theorem peripheral (h : valid G F) : G.Peripheral F.edges := by
  obtain ⟨a,b,c,d,e,k⟩ := h
  obtain ⟨p,m,v⟩ := walk_sound G _ _ _ a
  refine ⟨⟨_,p,⟨?_,?_,?_⟩,fun i => by rw [m];exact List.mem_toFinset⟩,?_⟩
  · rw [Chain.length,m,List.length_map]
    exact List.length_pos_iff.mpr b
  · simpa only [v,List.tail_cons] using (show (F.start :: F.route.map Prod.snd).tail.Nodup from c)
  · rw [Chain.Trail,m]
    exact d
  intro α f r
  refine ⟨F.root,fun i n => ?_⟩
  exact ((k i).resolve_left fun l => n (List.mem_toFinset.mpr l)).elim (congrArg f)
    (links_sound G e f r i)

theorem degree (h : valid G F) : F.edges.card = F.route.length := by
  rw [edges,List.toFinset_card_of_nodup h.2.2.2.1,sides,List.length_map]

end Rim

namespace UGraph.Representation
open scoped Classical
noncomputable section
variable {V E I : Type*} {G : UGraph V E} [Fintype V] [Fintype E] [Fintype I]
  (R : G.PlaneGraph) [DecidableEq V] [DecidableEq E]

theorem face_table (A : I → Rim V E) (ok : ∀ i, Rim.valid G (A i))
    (distinct : ∀ i j, (A i).edges = (A j).edges → i = j)
    (size : Fintype.card I = R.faceCount) :
    ∃ f : I ≃ R.Face, (∀ i e, e ∈ R.boundary (f i) ↔ e ∈ (A i).edges) ∧
      ∀ i, R.faceDegree (f i) = (A i).route.length := by
  choose f h k using fun i => R.peripheral_face (Rim.peripheral G _ (ok i))
  have inj : Function.Injective f := by
    intro i j m
    apply distinct
    ext e
    rw [← h,← h,m]
  letI := R.faces_finite
  letI := Fintype.ofFinite R.Face
  have b := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,size.trans Nat.card_eq_fintype_card⟩
  exact ⟨Equiv.ofBijective f b,h,fun i => (k i).trans (Rim.degree G _ (ok i))⟩

end
end UGraph.Representation
end Xu
