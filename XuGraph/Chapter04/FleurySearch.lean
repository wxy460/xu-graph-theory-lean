import XuGraph.Chapter04.FleuryCuts
import XuGraph.Chapter04.LabellingCost

namespace Xu.DGraph
open Finset
variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V]
  (D : DGraph V E) (L : List E) {x y r : V} {F : Finset E} {e : E}

def hasDetour (F : Finset E) (x y : V) : Bool :=
  let Q := LabelQueue.seek D.paired (fun a => decide (a.1 ∈ F)) (Marking.lists D L) x y
  decide (y ∈ Q.entries)

theorem detour_spec (l : ∀ e, e ∈ L) (F : Finset E) (x y : V) :
    D.hasDetour L F x y = true ↔ (D.underlying.onEdges F).related.r x y := by
  let ok := fun a : E × Bool => decide (a.1 ∈ F)
  let Q := LabelQueue.seek D.paired ok (Marking.lists D L) x y
  obtain ⟨v,t⟩ := LabelQueue.seek_spec (Marking.lists_cover D l) ok x y
  have reach : y ∈ Q.entries ↔ D.paired.Via (fun a => ok a = true) x y := by
    constructor
    · intro h
      obtain ⟨p,_,m,_⟩ := v.path _ h
      exact (D.paired.via_walk _).mpr ⟨p,m⟩
    intro a
    exact t.elim id (fun emp => (v.exact emp _).mpr a)
  change decide (y ∈ Q.entries) = true ↔ _
  rw [decide_eq_true_eq,reach]
  constructor
  · exact Relation.ReflTransGen.mono (fun _ _ ⟨i,a,b⟩ =>
      ⟨⟨i.1,of_decide_eq_true a⟩,D.paired_arc.mpr ⟨i.2,b⟩⟩)
  apply Relation.ReflTransGen.mono
  rintro u w ⟨i,h⟩
  obtain ⟨b,c⟩ := (D.paired_arc (e := i.val) (x := u) (y := w)).mp h
  exact ⟨(i.val,b),decide_eq_true i.property,c⟩

def accepts (F : Finset E) (x : V) (a : E × Bool) : Bool :=
  decide (a.1 ∈ F) && ((Marking.lists D L x).all (fun i => decide (i.1 ∈ F → i.1 = a.1))
    || D.hasDetour L (F.erase a.1) x (D.paired.head a))

omit [Fintype V] [DecidableEq E] in
theorem direction_at (l : ∀ e, e ∈ L) (h : D.underlying.Inc e x) :
    ∃ b, (e,b) ∈ Marking.lists D L x := by
  change x ∈ s(D.tail e,D.head e) at h
  obtain a|a := Sym2.mem_iff.mp h
  · subst x
    exact ⟨false,Marking.lists_cover D l (e,false)⟩
  subst x
  exact ⟨true,Marking.lists_cover D l (e,true)⟩

omit [Fintype V] [DecidableEq E] in
theorem mark_step {a : E × Bool} (m : a ∈ Marking.lists D L x) :
    D.underlying.ends a.1 = s(x,D.paired.head a) := by
  exact D.paired_arc.mpr ⟨a.2,Prod.ext (eq_of_beq (List.mem_filter.mp m).2) rfl⟩

theorem accepts_iff (l : ∀ e, e ∈ L) {a : E × Bool} (m : a ∈ Marking.lists D L x) :
    D.accepts L F x a = true ↔ D.underlying.FleuryChoice x F a.1 := by
  have st := D.mark_step L m
  have i : D.underlying.Inc a.1 x := by simp [UGraph.Inc,st]
  simp only [accepts,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,
    D.detour_spec L l,UGraph.FleuryChoice,i,true_and]
  constructor
  · rintro ⟨m,h⟩
    refine ⟨m,fun b f mf hf => ?_⟩
    obtain ⟨t,c⟩ := D.direction_at L l hf
    exact (h.resolve_right (fun p => (D.underlying.detour_iff m st).mpr p b)) (f,t) c mf
  rintro ⟨mf,forced⟩
  refine ⟨mf,?_⟩
  by_cases b : D.underlying.AtBridge F a.1
  · exact .inl fun j mj mj' => forced b _ mj' (by simp [UGraph.Inc,D.mark_step L mj])
  exact .inr ((D.underlying.detour_iff mf st).mp b)

theorem fleury_blocked (l : ∀ e, e ∈ L) (p : D.underlying.FleuryParity r x F)
    (h : (Marking.lists D L x).find? (D.accepts L F x) = none) :
    ∀ e ∈ F, ¬D.underlying.Inc e x := by
  have no (i : E) (m : i ∈ F) (a : D.underlying.Inc i x) :
      ¬ (D.underlying.AtBridge F i → ∀ j ∈ F, D.underlying.Inc j x → j = i) := by
    obtain ⟨b,c⟩ := D.direction_at L l a
    exact fun t => List.find?_eq_none.mp h _ c ((D.accepts_iff L l c).mpr ⟨m,a,t⟩)
  intro e m a
  refine no e m a (fun b f n d => D.underlying.incident_bridges p n m d a ?_ b)
  by_contra w
  exact no f n d (fun k => (w k).elim)

def fleuryRun : ℕ → Finset E → V → List (E × Bool)
  | 0,_,_ => []
  | n+1,F,x =>
    match (Marking.lists D L x).find? (D.accepts L F x) with
    | none => []
    | some a => a :: fleuryRun n (F.erase a.1) (D.paired.head a)

theorem fleury_spec (l : ∀ e, e ∈ L) (n : ℕ) (p : D.underlying.FleuryParity r x F)
    (cap : F.card ≤ n) : ∃ y, ∃ q : D.Walk x y,
    q.edges = (D.fleuryRun L n F x).map Prod.fst ∧ D.underlying.FollowsFleury F q := by
  induction n generalizing x F with
  | zero =>
    have z := card_eq_zero.mp (Nat.eq_zero_of_le_zero cap)
    exact ⟨x,.nil _,rfl,by simp [UGraph.FollowsFleury,z]⟩
  | succ n ih =>
    rw [fleuryRun]
    cases k : (Marking.lists D L x).find? (D.accepts L F x) with
    | none => exact ⟨x,.nil _,rfl,D.fleury_blocked L l p k⟩
    | some a =>
      have m := List.mem_of_find?_eq_some k
      have t := (D.accepts_iff L l m).mp (List.find?_some k)
      have h := D.mark_step L m
      obtain ⟨y,q,d,u⟩ := ih (D.underlying.fleury_parity_step p t.1 h)
        (by rw [card_erase_of_mem t.1];omega)
      exact ⟨y,.cons a.1 h q,congrArg (List.cons a.1) d,t,u⟩

variable [Fintype E]

def fleury (x : V) := D.fleuryRun L (Fintype.card E) univ x

theorem fleury_euler (l : ∀ e, e ∈ L) (h : D.underlying.Eulerian) (x : V) :
    ∃ p : D.Walk x x, p.edges = (D.fleury L x).map Prod.fst ∧
      D.underlying.FollowsFleury univ p ∧ p.EulerCircuit := by
  obtain ⟨y,q,d,a⟩ := D.fleury_spec L l (Fintype.card E)
    (D.underlying.fleury_start h x).1 (by simp)
  have t := D.underlying.fleury_correct h a
  have k : x = y := t.1
  subst y
  exact ⟨q,d,a,t⟩

end Xu.DGraph
