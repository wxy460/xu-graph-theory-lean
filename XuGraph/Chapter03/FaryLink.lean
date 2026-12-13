import XuGraph.Chapter03.FlagPair
import XuGraph.Chapter03.PlaneDegrees

namespace Xu.Fary
open Set UGraph
open scoped Classical

variable {V E W : Type*} {G : UGraph V E} {K : UGraph W E}

theorem end_inc {a b : W} (p : K.Walk a b) {e : E} (h : p.edges.getLast? = some e) :
    K.Inc e b := by
  induction p with
  | nil => contradiction
  | cons d t q ih =>
    rw [Chain.edges,List.getLast?_cons] at h
    cases u : q.edges.getLast? with
    | none =>
      cases q with
      | nil =>
        rw [u] at h
        cases h; simp [Inc,show K.ends d = _ from t]
      | cons => simp [Chain.edges] at u
    | some f =>
      rw [u] at h
      cases h;exact ih u

theorem begin_inc {a b : W} (p : K.Walk a b) {e : E} (h : p.edges.head? = some e) :
    K.Inc e a := by
  cases p with
  | nil => contradiction
  | cons d t q => cases h;simp [Inc,show K.ends e = _ from t]

theorem walk_edges {a b : W} (p : K.Walk a b) (f : E → V) (A : V → V → Prop)
    (h : ∀ i ∈ p.edges, ∀ j ∈ p.edges, i ≠ j → ∀ x, K.Inc i x → K.Inc j x → A (f i) (f j))
    (n : p.Trail) : (p.edges.map f).IsChain A := by
  induction p with
  | nil => simp [Chain.edges]
  | cons d t q ih =>
    rw [Chain.Trail,Chain.edges,List.nodup_cons] at n
    have k := ih (fun _ i _ j => h _ (List.mem_cons_of_mem _ i) _ (List.mem_cons_of_mem _ j)) n.2
    rw [Chain.edges,List.map_cons]
    cases u : q.edges with
    | nil => simp
    | cons e l =>
      rw [u,List.map_cons] at k
      have m : e ∈ q.edges := u.symm ▸ List.mem_cons_self
      exact List.isChain_cons_cons.mpr ⟨h _ List.mem_cons_self _ (List.mem_cons_of_mem _ m)
        (fun w => n.1 (w.symm ▸ m)) _ (by simp [Inc,show K.ends d = _ from t])
        (begin_inc q (by rw [u];rfl)),k⟩

section
variable [Fintype V] [Fintype E] (R : G.PlaneGraph)

include R in
theorem delete_joined (s : G.MaximalPlanar) (n : 3 ≤ G.order) (v : V) : G.Joined {v}ᶜ := by
  letI := Fintype.one_lt_card_iff_nontrivial.mp (show 1 < G.order by omega)
  intro P p a m b t h
  obtain ⟨U,i⟩ := R.face_at (R.maximal_connected s) a
  obtain ⟨Z,j⟩ := R.face_at (R.maximal_connected s) b
  let Q (U : R.Face) := ∃ x ∈ ({v}ᶜ : Set V), R.touches U x ∧ P x
  have transfer {D : R.Face} (q : Q D) {z : V} (r : z ∈ ({v}ᶜ : Set V)) (w : R.touches D z) :
      P z := by
    obtain ⟨y,l,o,h⟩ := q
    by_cases k : y = z
    · exact k ▸ h
    exact (p y l z r (R.maximal_clique s D o w k)).mp h
  have reach {D : R.Face} (k : Relation.ReflTransGen R.dual.Adj U D) : Q D := by
    induction k with
    | refl => exact ⟨a,m,i,h⟩
    | @tail Y Z _ e ih =>
      obtain ⟨d,g⟩ := e
      have c : ∃ z ∈ ({v}ᶜ : Set V), G.Inc d z := by
        obtain ⟨⟨x,y⟩,l⟩ := (show ∃ p : V × V, G.ends d = s(p.1,p.2) from
          ⟨_,(G.ends d).out_eq.symm⟩)
        change G.ends d = s(x,y) at l
        by_cases i : x = v
        · have ne : y ≠ v := fun u => s.1.1 d (by simp [Loop,l,i,u])
          exact ⟨y,ne,by simp [Inc,l]⟩
        exact ⟨x,i,by simp [Inc,l]⟩
      obtain ⟨z,r,y⟩ := c
      exact ⟨z,r,R.touches_of_inc ((R.dual_inc _ _).mp (by simp [Inc,g])) y,
        transfer ih r (R.touches_of_inc ((R.dual_inc _ _).mp (by simp [Inc,g])) y)⟩
  exact transfer (reach (R.dual_connected U Z)) t j

theorem dual_link (s : G.MaximalPlanar) (n : 3 ≤ G.order) (v : V) :
    Chain.CycleEdges R.dual.step (G.vertexCuts v) := by
  letI := Fintype.one_lt_card_iff_nontrivial.mp (show 1 < G.order by omega)
  obtain ⟨y,h⟩ := exists_ne v
  exact (R.bond_cycle _).mp ((G.bond_iff_joined (R.maximal_connected s)
    (singleton_nonempty v) ⟨y,h⟩).mpr ⟨Joined.singleton _ _,delete_joined R s n v⟩)

end
end Xu.Fary
