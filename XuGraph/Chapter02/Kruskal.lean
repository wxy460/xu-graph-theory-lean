import XuGraph.Chapter02.TreeGreedy

namespace Xu
open Finset
variable {V E W : Type*} [DecidableEq V] [DecidableEq E] [LinearOrder W]

structure KruskalState (V E : Type*) where
  tag : V → V
  chosen : Finset E

namespace DGraph
variable (D : DGraph V E) (w : E → W) (es : List E)
  {a : E} {s : KruskalState V E} {n : ℕ}

def kruskalAdd (s : KruskalState V E) (a : E) : KruskalState V E :=
  ⟨fun x => if s.tag x = s.tag (D.tail a) then s.tag (D.head a) else s.tag x,
    insert a s.chosen⟩

def kruskalRun : ℕ → KruskalState V E
  | 0 => ⟨id,∅⟩
  | n+1 =>
    let s := kruskalRun n
    match D.lightEdge w es s.tag with
    | none => s
    | some a => D.kruskalAdd s a

def KruskalGood (n : ℕ) (s : KruskalState V E) :=
  s.chosen.card = n ∧
  (∀ e ∈ s.chosen, s.tag (D.tail e) = s.tag (D.head e)) ∧
  (∀ x y, s.tag x = s.tag y → (D.underlying.onEdges s.chosen).related.r x y) ∧
  D.underlying.Greedy w s.chosen

theorem kruskal_progress (all : ∀ e, e ∈ es) (g : D.KruskalGood w n s)
    (h : D.lightEdge w es s.tag = some a) : D.KruskalGood w (n+1) (D.kruskalAdd s a) := by
  obtain ⟨sz,fix,reach,t⟩ := g
  have ne := D.pick_new w es _ all fix h
  let H := D.underlying.onEdges (insert a s.chosen)
  have edge : H.related.r (D.tail a) (D.head a) := Relation.ReflTransGen.single
    (show H.Adj (D.tail a) (D.head a) from ⟨⟨a,mem_insert_self _ _⟩,rfl⟩)
  have old {x y} (q : s.tag x = s.tag y) : H.related.r x y :=
    Relation.ReflTransGen.mono (r := (D.underlying.onEdges s.chosen).Adj) (p := H.Adj)
      (fun _ _ ⟨e,l⟩ => ⟨⟨e.val,mem_insert_of_mem e.property⟩,l⟩) (reach x y q)
  refine ⟨?_,?_,?_,.step t (D.pick_safe w es _ all fix h)⟩
  · simp [kruskalAdd,ne,sz]
  · intro e m
    rcases mem_insert.mp m with rfl|q
    · simp [kruskalAdd]
    simp [kruskalAdd,fix _ q]
  intro x y eq
  simp only [kruskalAdd] at eq
  split_ifs at eq with u v v
  · exact old (u.trans v.symm)
  · exact H.related.trans (old u) (H.related.trans edge (old eq))
  · exact H.related.trans (old eq) (H.related.trans (H.related.symm edge) (old v.symm))
  exact old eq

omit [DecidableEq V] in
theorem kruskal_eligible (g : D.KruskalGood w n s)
    (f : (D.underlying.onEdges s.chosen).Forest) (a : E) :
    s.tag (D.tail a) ≠ s.tag (D.head a) ↔
      a ∉ s.chosen ∧ (D.underlying.onEdges (insert a s.chosen)).Forest := by
  constructor
  · intro ne
    let S := {v | s.tag v = s.tag (D.tail a)}
    refine ⟨fun m => ne (g.2.1 a m),D.underlying.forest_insert f (S := S) ?_ ?_⟩
    · intro e m c
      exact (D.underlying.sides (e := e) rfl).mp c
        (show s.tag (D.tail e) = _ ↔ s.tag (D.head e) = _ by rw [g.2.1 e m])
    exact ⟨D.tail a,rfl,D.head a,Ne.symm ne,rfl⟩
  rintro ⟨m,l⟩ eq
  obtain ⟨U,h⟩ := D.underlying.forest_on_iff.mp l a (mem_insert_self _ _)
  have cut := (h a (mem_insert_self _ _)).mpr rfl
  have r := g.2.2.1 _ _ eq
  let G := D.underlying.onEdges s.chosen
  have sep : D.tail a ∈ U ↔ D.head a ∈ U := by
    have no (x y : V) (q : G.related.r x y) (hx : x ∈ U) : y ∈ U := by
      by_contra hy
      obtain ⟨e,v⟩ := (G.reach_iff_cut x y).mp q U hx hy
      exact m (((h e.val (mem_insert_of_mem e.property)).mp v) ▸ e.property)
    exact ⟨no _ _ r,no _ _ (G.related.symm r)⟩
  exact (D.underlying.sides (e := a) rfl).mp cut sep

theorem kruskal_light (all : ∀ e, e ∈ es) (g : D.KruskalGood w n s)
    (f : (D.underlying.onEdges s.chosen).Forest) (h : D.lightEdge w es s.tag = some a) :
    a ∉ s.chosen ∧ (D.underlying.onEdges (insert a s.chosen)).Forest ∧
    ∀ b ∉ s.chosen, (D.underlying.onEdges (insert b s.chosen)).Forest → w a ≤ w b := by
  obtain ⟨ne,k⟩ := D.pick_spec w es _ all h
  obtain ⟨m,t⟩ := (D.kruskal_eligible w g f a).mp ne
  exact ⟨m,t,fun b n j => k _ ((D.kruskal_eligible w g f b).mpr ⟨n,j⟩)⟩

variable [Fintype V]

def kruskal := (D.kruskalRun w es (D.order-1)).chosen

theorem kruskal_good (all : ∀ e, e ∈ es) (c : D.Connected) (n : ℕ) (lt : n < D.order) :
    D.KruskalGood w n (D.kruskalRun w es n) := by
  induction n with
  | zero =>
    exact ⟨rfl,by simp [kruskalRun],fun x y e => by
      change x = y at e
      subst y
      exact Relation.ReflTransGen.refl,.start⟩
  | succ n ih =>
    let s := D.kruskalRun w es n
    have g : D.KruskalGood w n s := ih (by omega)
    have ex : ∃ x y, s.tag x ≠ s.tag y := by
      by_contra! eq
      have conn : (D.underlying.onEdges s.chosen).Connected := fun x y => g.2.2.1 _ _ (eq x y)
      obtain ⟨F,t⟩ := (D.underlying.onEdges s.chosen).spanning_tree_iff.mpr conn
      have u := (D.underlying.onEdges s.chosen).spanning_tree_size t
      have l := card_le_univ F
      rw [Fintype.card_coe,g.1] at l
      change F.card + 1 = D.order at u
      omega
    obtain ⟨x,y,m⟩ := ex
    obtain ⟨a,h⟩ := D.pick_exists w es _ all c m
    simp only [kruskalRun,show D.lightEdge w es (D.kruskalRun w es n).tag = some a from h]
    exact D.kruskal_progress w es all g h

theorem kruskal_correct [Fintype E] [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    (all : ∀ e, e ∈ es) (c : D.Connected) :
    D.underlying.MinimumTree w (D.kruskal w es) := by
  haveI := D.vertices
  have p : 0 < D.order := Fintype.card_pos
  have g := D.kruskal_good w es all c (D.order-1) (by omega)
  exact UGraph.Greedy.optimal _ _ (D.connected_underlying.mp c) g.2.2.2
    ((congrArg (· + 1) g.1).trans (Nat.sub_add_cancel p))

end DGraph
end Xu
