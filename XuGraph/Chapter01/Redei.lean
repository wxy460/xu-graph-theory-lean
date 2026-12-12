import XuGraph.Chapter01.Connectivity

namespace Xu
variable {V E : Type*} {R : E → V → V → Prop} {x y z : V}

namespace Chain

def Comparable (R : E → V → V → Prop) :=
  ∀ a b, a ≠ b → (∃ e, R e a b) ∨ (∃ e, R e b a)

theorem insert_vertex (total : Comparable R) (p : Chain R x y) (nd : p.Simple)
    (v : V) (hv : v ∉ p.vertices) :
    ∃ a b, ∃ q : Chain R a b, q.Simple ∧ (a = x ∨ a = v) ∧
      ∀ u, u ∈ q.vertices ↔ u = v ∨ u ∈ p.vertices := by
  induction p with
  | nil x =>
    have ne : v ≠ x := by simpa [vertices] using hv
    rcases total v x ne with ⟨e,h⟩ | ⟨e,h⟩
    · exact ⟨v,x,.cons e h (.nil _),List.nodup_cons.mpr ⟨hv,nd⟩,.inr rfl,
        fun _ => List.mem_cons⟩
    · refine ⟨x,v,.cons e h (.nil _),?_,.inl rfl,?_⟩
      · simp [Simple,vertices,Ne.symm ne]
      · simp [vertices,or_comm]
  | @cons a b c e step p ih =>
    obtain ⟨avoid,ndp⟩ := List.nodup_cons.mp nd
    obtain ⟨ne,absent⟩ := not_or.mp (mt List.mem_cons.mpr hv)
    rcases total v a ne with ⟨f,r⟩|⟨f,r⟩
    · exact ⟨v,c,.cons f r (.cons e step p),List.nodup_cons.mpr ⟨hv,nd⟩,.inr rfl,
        fun _ => List.mem_cons⟩
    obtain ⟨l,t,q,nq,first,mem⟩ := ih ndp absent
    have arc : ∃ g, R g a l := by
      rcases first with rfl|rfl
      · exact ⟨e,step⟩
      · exact ⟨f,r⟩
    obtain ⟨g,ag⟩ := arc
    have na : a ∉ q.vertices := by rw [mem];exact not_or.mpr ⟨Ne.symm ne,avoid⟩
    refine ⟨a,t,.cons g ag q,List.nodup_cons.mpr ⟨na,nq⟩,.inl rfl,fun u => ?_⟩
    simp only [vertices,List.mem_cons,mem,or_left_comm]

theorem span (total : Comparable R) (S : Finset V) (hs : S.Nonempty) :
    ∃ a b, ∃ p : Chain R a b, p.Simple ∧ ∀ u, u ∈ p.vertices ↔ u ∈ S := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert v S hv ih =>
    rcases S.eq_empty_or_nonempty with rfl | h
    · exact ⟨v,v,.nil _,List.nodup_singleton _,by simp [vertices]⟩
    obtain ⟨a,b,p,nd,mem⟩ := ih h
    obtain ⟨x,y,q,nq,_,eq⟩ := insert_vertex total p nd v ((mem v).not.mpr hv)
    exact ⟨x,y,q,nq,fun u => by rw [eq, mem, Finset.mem_insert]⟩

def append : {a b : V} → Chain R a b → Chain R b z → Chain R a z
  | _, _, .nil _, q => q
  | _, _, .cons e step p, q => .cons e step (p.append q)

theorem mem_append (p : Chain R x y) (q : Chain R y z) (u : V) :
    u ∈ (p.append q).vertices ↔ u ∈ p.vertices ∨ u ∈ q.vertices := by
  induction p with
  | nil a =>
    simp only [append,vertices,List.mem_singleton]
    exact ⟨.inr,fun h => h.elim (fun eq => eq.symm ▸ q.start_mem) id⟩
  | cons e r p ih => simp only [append,vertices,List.mem_cons,ih,or_assoc]

theorem reach_mem (p : Chain R x y) {u : V} (hu : u ∈ p.vertices) :
    Relation.ReflTransGen (fun a b => ∃ e, R e a b) x u := by
  induction p with
  | nil a =>
    obtain rfl := List.mem_singleton.mp hu
    exact .refl
  | cons e step p ih =>
    rcases List.mem_cons.mp hu with rfl | h
    · exact .refl
    exact .head ⟨e,step⟩ (ih h)

theorem ordered (p : Chain R x y) {u v : V} (hu : u ∈ p.vertices) (hv : v ∈ p.vertices) :
    Relation.ReflTransGen (fun a b => ∃ e, R e a b) u v ∨
    Relation.ReflTransGen (fun a b => ∃ e, R e a b) v u := by
  induction p with
  | nil a =>
    obtain rfl := List.mem_singleton.mp hu
    obtain rfl := List.mem_singleton.mp hv
    exact .inl .refl
  | cons e step p ih =>
    rcases List.mem_cons.mp hu with rfl | h
    · exact .inl ((Chain.cons e step p).reach_mem hv)
    rcases List.mem_cons.mp hv with rfl | h'
    · exact .inr ((Chain.cons e step p).reach_mem hu)
    exact ih h h'

end Chain
namespace DGraph

variable (D : DGraph V E)

theorem redei [Fintype V] (h : D.Tournament) :
    ∃ x y, ∃ p : D.DirectedWalk x y, p.Hamilton ∧ p.Simple := by
  letI := D.vertices
  have total : Chain.Comparable (fun a x y => D.ends a = (x,y)) :=
    fun x y ne => (D.underlying_adj x y).mp (h.2 x y ne)
  obtain ⟨x,y,p,nd,all⟩ := Chain.span total Finset.univ Finset.univ_nonempty
  exact ⟨x,y,p,⟨p.simple_path D.compatible nd,fun u => (all u).mpr (Finset.mem_univ _)⟩,nd⟩

def Unilateral := ∀ x y, D.Reaches x y ∨ D.Reaches y x

theorem expand_reaches (p : Chain (fun (_ : Unit) a b => D.Reaches a b) x y) :
    ∃ q : D.DirectedWalk x y, p.vertices ⊆ q.vertices := by
  induction p with
  | nil x => exact ⟨.nil x,fun _ h => h⟩
  | @cons a b c e step p ih =>
    obtain ⟨q,hq⟩ := ih
    obtain ⟨r⟩ := Chain.of_reach (R := fun e x y => D.ends e = (x,y)) step
    refine ⟨r.append q,?_⟩
    intro z hz
    rw [Chain.mem_append]
    rcases List.mem_cons.mp hz with rfl | h
    · exact .inl r.start_mem
    exact .inr (hq h)

theorem unilateral_iff [Fintype V] :
    D.Unilateral ↔ ∃ a b, ∃ p : D.DirectedWalk a b, ∀ v, v ∈ p.vertices := by
  letI := D.vertices
  constructor
  · intro h
    have total : Chain.Comparable (fun (_ : Unit) a b => D.Reaches a b) :=
      fun x y _ => (h x y).imp (fun p => ⟨(),p⟩) (fun p => ⟨(),p⟩)
    obtain ⟨x,y,p,_,all⟩ := Chain.span total Finset.univ Finset.univ_nonempty
    obtain ⟨q,sub⟩ := D.expand_reaches p
    exact ⟨x,y,q,fun u => sub ((all u).mpr (Finset.mem_univ _))⟩
  · rintro ⟨a,b,p,all⟩ x y
    exact p.ordered (all x) (all y)

theorem strong_cover [Fintype V] :
    D.Strong ↔ ∀ x y, ∃ p : D.DirectedWalk x y, ∀ v, v ∈ p.vertices := by
  constructor
  · intro h x y
    obtain ⟨a,b,p,all⟩ := D.unilateral_iff.mp (fun s t => .inl (h s t))
    obtain ⟨l⟩ := Chain.of_reach (R := fun e x y => D.ends e = (x,y)) (h x a)
    obtain ⟨r⟩ := Chain.of_reach (R := fun e x y => D.ends e = (x,y)) (h b y)
    exact ⟨l.append (p.append r), fun v =>
      (Chain.mem_append ..).mpr (.inr ((Chain.mem_append ..).mpr (.inl (all v))))⟩
  · intro h x y
    obtain ⟨p,_⟩ := h x y
    exact p.reach

end DGraph
end Xu
