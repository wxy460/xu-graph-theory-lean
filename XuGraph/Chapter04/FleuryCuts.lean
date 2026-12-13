import XuGraph.Chapter02.CutSize
import XuGraph.Chapter02.CutDeletion
import XuGraph.Chapter01.Bridges
import XuGraph.Chapter01.EulerCriteria

namespace Xu.UGraph
open Finset
variable {V E : Type*} (G : UGraph V E) {e f : E} {x y r : V} {F : Finset E}

def AtBridge (F : Finset E) (e : E) := ∃ S, ∀ i ∈ F, i ∈ G.cut S ↔ i = e

theorem at_bridge_iff [Finite V] (m : e ∈ F) :
    G.AtBridge F e ↔ (G.onEdges F).Bridge ⟨e,m⟩ := by
  classical
  let H := G.onEdges F
  let a : F := ⟨e,m⟩
  constructor
  · rintro ⟨S,b⟩
    have c : H.IsCut {a} := by
      refine ⟨⟨S,fun i => ?_⟩,singleton_nonempty _⟩
      change i ∈ ({a} : Finset F) ↔ i.val ∈ G.cut S
      rw [mem_singleton,b _ i.property]
      exact Subtype.ext_iff
    have eq : (H.deletedEdge a).related = (H.cograph {a}).related := by
      apply Setoid.ext
      intro v z
      constructor
      · exact Relation.ReflTransGen.mono (r := (H.deletedEdge a).Adj)
          (fun _ _ ⟨j,d⟩ => ⟨⟨j.val,by simp [j.property]⟩,d⟩)
      exact Relation.ReflTransGen.mono (r := (H.cograph {a}).Adj)
        (fun _ _ ⟨j,d⟩ => ⟨⟨j.val,fun eq => mem_compl.mp j.property (mem_singleton.mpr eq)⟩,d⟩)
    change H.components < Nat.card (Quotient (H.deletedEdge a).related)
    rw [eq]
    exact H.deletion_increases c
  intro h
  obtain ⟨S,b⟩ := H.bridge_cut h
  refine ⟨S,fun i hi => ?_⟩
  change (⟨i,hi⟩ : F) ∈ H.cut S ↔ i = e
  rw [b,Set.mem_singleton_iff,Subtype.mk.injEq]

variable [DecidableEq E]

theorem detour_iff (m : e ∈ F) (h : G.ends e = s(x,y)) :
    ¬ G.AtBridge F e ↔ (G.onEdges (F.erase e)).related.r x y := by
  constructor
  · intro k
    apply ((G.onEdges (F.erase e)).reach_iff_cut _ _).mpr
    intro S a b
    by_contra none
    apply k
    refine ⟨S,fun i m => ⟨fun t => ?_,fun eq => eq.symm ▸ ?_⟩⟩
    · by_contra ne
      exact none ⟨⟨i,mem_erase.mpr ⟨ne,m⟩⟩,t⟩
    exact ⟨x,a,y,b,h⟩
  intro reach
  rintro ⟨S,k⟩
  · have c := (G.sides h).mp ((k e m).mpr rfl)
    have hit : ((G.onEdges (F.erase e)).cut S).Nonempty := by
      by_cases a : x ∈ S
      · exact ((G.onEdges _).reach_iff_cut _ _).mp reach S a (fun b => c (iff_of_true a b))
      exact ((G.onEdges (F.erase e)).reach_iff_cut y x).mp
        ((G.onEdges _).related.symm reach) S (by by_contra b;exact c (iff_of_false a b)) a
    obtain ⟨i,t⟩ := hit
    exact (mem_erase.mp i.property).1 ((k _ (mem_erase.mp i.property).2).mp t)


open scoped Classical in
def FleuryParity (r x : V) (F : Finset E) :=
  ∀ S : Set V, Even #(F.filter fun e => e ∈ G.cut S) ↔ (x ∈ S ↔ r ∈ S)


def FleuryLive (x : V) (F : Finset E) :=
  ∀ S : Set V, x ∈ S → (∀ i ∈ F, i ∉ G.cut S) → ∀ i ∈ F, ∀ v, G.Inc i v → v ∈ S

def FleuryChoice (x : V) (F : Finset E) (e : E) :=
  e ∈ F ∧ G.Inc e x ∧ (G.AtBridge F e → ∀ i ∈ F, G.Inc i x → i = e)

omit [DecidableEq E] in
theorem fleury_start [Fintype V] [Fintype E] [DecidableEq V] (h : G.Eulerian) (r : V) :
    G.FleuryParity r r univ ∧ G.FleuryLive r univ := by
  classical
  obtain ⟨c,d⟩ := G.euler_iff.mp h
  constructor
  · intro S
    simp only [iff_self,iff_true]
    have even : Even (∑ x ∈ S.toFinset, G.degree x) := by
      exact even_iff_two_dvd.mpr (dvd_sum (fun x _ => even_iff_two_dvd.mp (d x)))
    rw [G.cut_degree_sum,Set.coe_toFinset,Nat.even_add] at even
    exact even.mpr (even_two_mul _)
  intro S a b i _ v _
  by_contra nv
  obtain ⟨j,m⟩ := (G.reach_iff_cut r v).mp (c r v) S a nv
  exact b j (mem_univ _) m

theorem fleury_parity_step (par : G.FleuryParity r x F) (m : e ∈ F)
    (h : G.ends e = s(x,y)) : G.FleuryParity r y (F.erase e) := by
  classical
  intro S
  have t := par S
  conv_lhs at t =>
    rw [← insert_erase m,filter_insert]
  split at t
  · rename_i a
    rw [card_insert_of_notMem (by simp),Nat.even_add] at t
    have k := (G.sides h).mp a
    have o : ¬ Even 1 := by decide
    tauto
  rename_i a
  have k := not_not.mp (mt (G.sides h).mpr a)
  tauto

omit [DecidableEq E] in
theorem bridge_separates (par : G.FleuryParity r x F) (m : e ∈ F)
    (b : G.AtBridge F e) : ∃ S : Set V, x ∈ S ∧ r ∉ S ∧ ∀ i ∈ F, i ∈ G.cut S ↔ i = e := by
  classical
  obtain ⟨S,t⟩ := b
  have eq : F.filter (· ∈ G.cut S) = {e} := by
    ext i
    rw [mem_filter,mem_singleton]
    exact ⟨fun a => (t _ a.1).mp a.2,by rintro rfl;exact ⟨m,(t _ m).mpr rfl⟩⟩
  have k := par S
  rw [eq,card_singleton] at k
  have o : ¬ Even 1 := by decide
  by_cases a : x ∈ S
  · exact ⟨S,a,fun v => o (k.mpr (iff_of_true a v)),t⟩
  refine ⟨Sᶜ,a,fun v => o (k.mpr (iff_of_false a v)),fun i mi => ?_⟩
  obtain ⟨⟨u,v⟩,g⟩ := Sym2.mk_surjective (G.ends i)
  change s(u,v) = G.ends i at g
  rw [← t i mi,G.sides g.symm,G.sides g.symm]
  simp only [Set.mem_compl_iff]
  tauto

omit [DecidableEq E] in
theorem incident_bridges (par : G.FleuryParity r x F) (m : e ∈ F) (n : f ∈ F)
    (a : G.Inc e x) (b : G.Inc f x) (p : G.AtBridge F e) (q : G.AtBridge F f) : e = f := by
  classical
  obtain ⟨S,s,l,i⟩ := G.bridge_separates par m p
  obtain ⟨T,t,k,j⟩ := G.bridge_separates par n q
  by_contra ne
  have eq : F.filter (· ∈ G.cut (S ∪ T)) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro g u
    obtain ⟨v,vs,w,d,h⟩ := (mem_filter.mp u).2
    have mg := (mem_filter.mp u).1
    have ws : w ∉ S := fun r => d (.inl r)
    have wt : w ∉ T := fun r => d (.inr r)
    rcases vs with vs|vs
    · have eg := (i g mg).mp ⟨v,vs,w,ws,h⟩
      subst g
      have xt : x = v ∨ x = w := by simpa [Inc,h,Sym2.mem_iff] using a
      rcases xt with rfl|rfl
      · exact ne ((j e mg).mp ⟨x,t,w,wt,h⟩)
      exact wt t
    have fg := (j g mg).mp ⟨v,vs,w,wt,h⟩
    subst g
    have xs : x = v ∨ x = w := by simpa [Inc,h,Sym2.mem_iff] using b
    rcases xs with rfl|rfl
    · exact ne ((i f mg).mp ⟨x,s,w,ws,h⟩).symm
    exact ws s
  exact (show r ∉ S ∪ T from fun z => z.elim l k)
    (((par (S ∪ T)).mp (by rw [eq];simp)).mp (.inl s))


theorem fleury_live_step (live : G.FleuryLive x F) (a : G.FleuryChoice x F e)
    (h : G.ends e = s(x,y)) : G.FleuryLive y (F.erase e) := by
  intro S my closed i mi v hv
  obtain ⟨ne,m⟩ := mem_erase.mp mi
  by_cases mx : x ∈ S
  · apply live S mx _ i m v hv
    intro g mg t
    by_cases eq : g = e
    · subst g
      exact (G.sides h).mp t (iff_of_true mx my)
    exact closed _ (mem_erase.mpr ⟨eq,mg⟩) t
  have forced := a.2.2 ⟨S,fun g mg => ⟨fun t => by
    by_contra z
    exact closed g (mem_erase.mpr ⟨z,mg⟩) t,by
    rintro rfl
    exact (G.sides h).mpr (fun eq => mx (eq.mpr my))⟩⟩
  have n : ∀ g ∈ F, g ∉ G.cut (insert x S) := by
    rintro g mg ⟨p,u,q,w,d⟩
    by_cases eq : g = e
    · subst g
      exact (G.sides h).mp ⟨p,u,q,w,d⟩ (iff_of_true (Set.mem_insert _ _)
        (Set.mem_insert_of_mem _ my))
    rcases u with rfl|u
    · exact eq (forced _ mg (by simp [Inc,d]))
    exact closed g (mem_erase.mpr ⟨eq,mg⟩) ⟨p,u,q,fun z => w (.inr z),d⟩
  exact (live _ (.inl rfl) n i m v hv).resolve_left fun eq => ne (forced i m (eq ▸ hv))

def FollowsFleury : {x y : V} → Finset E → G.Walk x y → Prop
  | x, _, F, .nil _ => ∀ e ∈ F, ¬ G.Inc e x
  | x, _, F, .cons e _ p => G.FleuryChoice x F e ∧ FollowsFleury (F.erase e) p

theorem fleury_finishes {p : G.Walk x y} (par : G.FleuryParity r x F)
    (live : G.FleuryLive x F) (a : G.FollowsFleury F p) :
    y = r ∧ p.Trail ∧ ∀ e, e ∈ p.edges ↔ e ∈ F := by
  induction p generalizing F with
  | nil x =>
    rw [FollowsFleury] at a
    have empty : F = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i mi
      obtain ⟨⟨u,v⟩,h⟩ := Sym2.mk_surjective (G.ends i)
      have vx := live {x} rfl (by
        rintro e me ⟨z,hz,w,_,he⟩
        exact a e me (by rw [Inc,he,Set.mem_singleton_iff.mp hz];simp)) i mi u
          (by simp [Inc,← h])
      exact a i mi (by rw [Inc,← Set.mem_singleton_iff.mp vx,← h];simp)
    subst F
    have eq : r ∈ ({x} : Set V) := ((par _).mp (by simp)).mp rfl
    exact ⟨(Set.mem_singleton_iff.mp eq).symm,List.nodup_nil,by simp [Chain.edges]⟩
  | @cons x y z e h p ih =>
    rw [FollowsFleury] at a
    obtain ⟨eq,tr,used⟩ := ih (G.fleury_parity_step par a.1.1 h)
      (G.fleury_live_step live a.1 h) a.2
    refine ⟨eq,List.nodup_cons.mpr ⟨fun m => notMem_erase _ _ ((used e).mp m),tr⟩,fun i => ?_⟩
    rw [Chain.edges,List.mem_cons,used,mem_erase]
    by_cases k : i = e
    · subst i
      simp [a.1.1]
    simp [k]

theorem fleury_correct [Fintype V] [Fintype E] [DecidableEq V] (h : G.Eulerian)
    {p : G.Walk x y} (a : G.FollowsFleury univ p) : p.EulerCircuit := by
  obtain ⟨par,live⟩ := G.fleury_start h x
  obtain ⟨eq,tr,used⟩ := G.fleury_finishes par live a
  have allE := fun e => (used e).mpr (mem_univ _)
  refine ⟨eq.symm,tr,allE,fun v => ?_⟩
  have reach := (G.euler_iff.mp h).1 x v
  cases reach with
  | refl => exact p.start_mem
  | tail _ m =>
    obtain ⟨i,d⟩ := m
    exact p.vertex_of_edge (ends := G.ends) (fun _ _ _ k => k) (allE i) (by simp [d])

end Xu.UGraph
