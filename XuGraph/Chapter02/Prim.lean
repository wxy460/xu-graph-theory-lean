import XuGraph.Chapter02.TreeGreedy

namespace Xu
open Finset
variable {V E W : Type*} [DecidableEq V] [DecidableEq E] [LinearOrder W]

structure PrimState (V E : Type*) where
  seen : Finset V
  chosen : Finset E

namespace DGraph
variable (D : DGraph V E) (w : E → W) (es : List E) (r : V)
  {a : E} {S : Finset V} {s : PrimState V E}

def sideOf (S : Finset V) (x : V) := decide (x ∈ S)

def primPick (S : Finset V) := D.lightEdge w es (sideOf S)

def primAdd (s : PrimState V E) (a : E) : PrimState V E :=
  ⟨insert (D.tail a) (insert (D.head a) s.seen),insert a s.chosen⟩

def primRun : ℕ → PrimState V E
  | 0 => ⟨{r},∅⟩
  | n+1 =>
    let s := primRun n
    match D.primPick w es s.seen with
    | none => s
    | some a => D.primAdd s a

def PrimGood (n : ℕ) (s : PrimState V E) :=
  s.seen.card = n+1 ∧ s.chosen.card = n ∧ r ∈ s.seen ∧
  (∀ e ∈ s.chosen, D.tail e ∈ s.seen ∧ D.head e ∈ s.seen) ∧
  (∀ v ∈ s.seen, Relation.ReflTransGen (D.underlying.onEdges s.chosen).Adj r v) ∧
  D.underlying.Greedy w s.chosen

omit [DecidableEq E] in
theorem side_ne (x y : V) : sideOf S x ≠ sideOf S y ↔ ¬(x ∈ S ↔ y ∈ S) := by
  simp [sideOf]

omit [DecidableEq E] in
theorem prim_light (all : ∀ e, e ∈ es) (h : D.primPick w es S = some a) :
    D.underlying.Light w S a := by
  obtain ⟨m,l⟩ := D.pick_spec w es (sideOf S) all h
  have cut (e : E) : e ∈ D.underlying.cut S ↔ sideOf S (D.tail e) ≠ sideOf S (D.head e) :=
    (D.underlying.sides (e := e) rfl).trans (side_ne _ _).symm
  exact ⟨(cut _).mpr m,fun e t => l _ ((cut _).mp t)⟩

theorem prim_progress (all : ∀ e, e ∈ es) {n : ℕ} (g : D.PrimGood w r n s)
    (h : D.primPick w es s.seen = some a) : D.PrimGood w r (n+1) (D.primAdd s a) := by
  obtain ⟨cv,ce,m,closed,reach,t⟩ := g
  have same (e) (q : e ∈ s.chosen) : sideOf s.seen (D.tail e) = sideOf s.seen (D.head e) := by
    simp [sideOf,(closed _ q).1,(closed _ q).2]
  have nz := D.pick_new w es _ all same h
  have safe := D.pick_safe w es _ all same h
  have split := (side_ne _ _).mp (D.pick_spec w es (sideOf s.seen) all h).1
  have cases' : D.tail a ∈ s.seen ∧ D.head a ∉ s.seen ∨ D.head a ∈ s.seen ∧ D.tail a ∉ s.seen :=
    by tauto
  let H := D.underlying.onEdges (insert a s.chosen)
  have step : H.Adj (D.tail a) (D.head a) := ⟨⟨a,mem_insert_self _ _⟩,rfl⟩
  have old (v) (mv : v ∈ s.seen) : Relation.ReflTransGen H.Adj r v :=
    Relation.ReflTransGen.mono (r := (D.underlying.onEdges s.chosen).Adj)
      (fun _ _ ⟨e,l⟩ => ⟨⟨e.val,mem_insert_of_mem e.property⟩,l⟩) (reach v mv)
  have both : Relation.ReflTransGen H.Adj r (D.tail a) ∧
      Relation.ReflTransGen H.Adj r (D.head a) := by
    rcases cases' with u|u
    · exact ⟨old _ u.1,(old _ u.1).tail step⟩
    exact ⟨(old _ u.1).tail (H.adj_symm step),old _ u.1⟩
  unfold PrimGood primAdd
  dsimp only
  refine ⟨?_,by rw [card_insert_of_notMem nz,ce],by simp [m],?_,?_,.step t safe⟩
  · rcases cases' with ⟨u,v⟩|⟨u,v⟩
    · rw [insert_comm,insert_eq_of_mem u,card_insert_of_notMem v,cv]
    rw [insert_eq_of_mem u,card_insert_of_notMem v,cv]
  · intro e l
    rcases mem_insert.mp l with rfl|q
    · simp
    simp [(closed _ q).1,(closed _ q).2]
  intro v mv
  simp only [mem_insert] at mv
  rcases mv with rfl|rfl|b
  · exact both.1
  · exact both.2
  exact old _ b

variable [Fintype V]

def prim := (D.primRun w es r (D.order-1)).chosen

theorem prim_good (all : ∀ e, e ∈ es) (c : D.Connected) (n : ℕ) (hn : n < D.order) :
    D.PrimGood w r n (D.primRun w es r n) := by
  induction n with
  | zero =>
    simp [PrimGood,primRun]
    exact ⟨.refl,.start⟩
  | succ n ih =>
    let s := D.primRun w es r n
    have g : D.PrimGood w r n s := ih (by omega)
    have lt : s.seen.card < (univ : Finset V).card := by rw [g.1,card_univ];exact hn
    obtain ⟨v,_,m⟩ := exists_mem_notMem_of_card_lt_card lt
    have ne : sideOf s.seen r ≠ sideOf s.seen v :=
      (side_ne r v).mpr fun b => m (b.mp g.2.2.1)
    obtain ⟨a,h⟩ := D.pick_exists w es _ all c ne
    rw [primRun]
    change D.PrimGood w r _ (match D.lightEdge w es (sideOf s.seen) with
      | none => s
      | some e => D.primAdd s e)
    rw [h]
    exact D.prim_progress w es r all g h

theorem prim_full (all : ∀ e, e ∈ es) (c : D.Connected) :
    D.underlying.Greedy w (D.prim w es r) ∧ (D.prim w es r).card + 1 = D.order := by
  haveI := D.vertices
  have p : 0 < D.order := Fintype.card_pos
  have g := D.prim_good w es r all c (D.order-1) (by omega)
  exact ⟨g.2.2.2.2.2,(congrArg (·+1) g.2.1).trans (Nat.sub_add_cancel p)⟩

variable [Fintype E] [AddCommMonoid W] [IsOrderedCancelAddMonoid W]

theorem prim_correct (all : ∀ e, e ∈ es) (c : D.Connected) :
    D.underlying.MinimumTree w (D.prim w es r) := by
  obtain ⟨g,s⟩ := D.prim_full w es r all c
  exact UGraph.Greedy.optimal _ _ (D.connected_underlying.mp c) g s

theorem prim_unique (all : ∀ e, e ∈ es) (c : D.Connected) (distinct : Function.Injective w) :
    ∃! T, D.underlying.MinimumTree w T := by
  obtain ⟨r⟩ := D.vertices
  obtain ⟨g,s⟩ := D.prim_full w es r all c
  exact ⟨_,D.prim_correct w es r all c,fun _ t => (UGraph.Greedy.unique _ _ distinct g s t).symm⟩

end DGraph
end Xu
