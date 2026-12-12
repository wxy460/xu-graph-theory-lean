import XuGraph.Chapter01.ShortestOdd

namespace Xu
open Finset
variable {V E : Type*} {R : E → V → V → Prop} {x y : V}
namespace Chain

def Euler (p : Chain R x y) := p.Trail ∧ (∀ e, e ∈ p.edges) ∧ ∀ v, v ∈ p.vertices

def EulerCircuit (p : Chain R x y) := p.Closed ∧ p.Euler

def EulerFrom (R : E → V → V → Prop) (x y : V) := ∃ p : Chain R x y, p.Euler

def HasEulerTrail (R : E → V → V → Prop) := ∃ x y, EulerFrom R x y

def Eulerian (R : E → V → V → Prop) := ∃ x, EulerFrom R x x

theorem Eulerian.hasTrail (h : Eulerian R) : HasEulerTrail R := by
  obtain ⟨x,p⟩ := h
  exact ⟨x,x,p⟩

theorem Euler.connected {S : V → V → Prop} (sym : ∀ a b, S a b → S b a)
    (step : ∀ ⦃e a b⦄, R e a b → S a b) {p : Chain R x y} (h : p.Euler) :
    ∀ u v, Relation.ReflTransGen S u v := by
  have all (v : V) : Relation.ReflTransGen S x v := by
    obtain ⟨l,_,_⟩ := p.split_vertex (h.2.2 v)
    exact Relation.ReflTransGen.mono (fun _ _ a => Exists.elim a (fun _ m => step m)) l.reach
  exact fun u v => (Relation.ReflTransGen.symmetric sym (all u)).trans (all v)

theorem rotate_loop (p : Chain R x x) (m : y ∈ p.vertices) :
    ∃ q : Chain R y y, q.edges.Perm p.edges ∧ ∀ v, v ∈ q.vertices ↔ v ∈ p.vertices := by
  obtain ⟨l,r,rfl⟩ := p.split_vertex m
  refine ⟨r.append l,?_,?_⟩
  · rw [append_edges,append_edges]
    exact List.perm_append_comm
  intro v
  rw [mem_append,mem_append,or_comm]

theorem Eulerian.at_vertex (h : Eulerian R) (y : V) : EulerFrom R y y := by
  obtain ⟨x,p,hp⟩ := h
  obtain ⟨q,perm,mem⟩ := p.rotate_loop (hp.2.2 y)
  exact ⟨q,perm.nodup_iff.mpr hp.1,fun e => perm.mem_iff.mpr (hp.2.1 e),
    fun v => (mem v).mpr (hp.2.2 v)⟩

def LongestTrail (p : Chain R x y) :=
  p.Trail ∧ ∀ ⦃u v⦄ (q : Chain R u v), q.Trail → q.length ≤ p.length

def Stuck (p : Chain R x y) := ∀ ⦃e z⦄, R e y z → e ∈ p.edges

theorem longest_trail [Fintype E] (ne : Nonempty V) (R : E → V → V → Prop) :
    ∃ x y, ∃ p : Chain R x y, p.LongestTrail := by
  classical
  let L := (range (Fintype.card E + 1)).filter
    (fun n => ∃ x y, ∃ p : Chain R x y, p.Trail ∧ p.length = n)
  have mem {x y : V} (p : Chain R x y) (tr : p.Trail) : p.length ∈ L :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (List.Nodup.length_le_card tr)),x,y,p,tr,rfl⟩
  obtain ⟨a⟩ := ne
  obtain ⟨n,m,top⟩ := L.exists_max_image id ⟨_,mem (.nil a) (.nil)⟩
  obtain ⟨x,y,p,tr,l⟩ := (mem_filter.mp m).2
  exact ⟨x,y,p,tr,fun _ _ q h => (show q.length ≤ n from top _ (mem q h)).trans_eq l.symm⟩

theorem LongestTrail.stuck {p : Chain R x y} (h : p.LongestTrail) : p.Stuck := by
  intro e z a
  by_contra out
  let q := p.snoc e a
  have tr : q.Trail := by
    unfold q
    rw [Trail,snoc,append_edges,List.nodup_append]
    exact ⟨h.1,List.nodup_singleton _,fun _ m _ he eq => out ((eq.trans (List.mem_singleton.mp he)) ▸ m)⟩
  have le := h.2 q tr
  change (p.append (.cons e a (.nil _))).length ≤ p.length at le
  rw [append_length] at le
  exact Nat.not_succ_le_self _ le

theorem LongestTrail.used {p : Chain R x x} (h : p.LongestTrail) (m : y ∈ p.vertices)
    {e : E} {z : V} (a : R e y z) : e ∈ p.edges := by
  obtain ⟨q,perm,_⟩ := p.rotate_loop m
  have hq : q.LongestTrail :=
    ⟨perm.nodup_iff.mpr h.1,fun _ _ r hr => (h.2 r hr).trans_eq perm.length_eq.symm⟩
  exact perm.mem_iff.mp (hq.stuck a)

theorem euler_of_stuck [Fintype E] {ends : E → Sym2 V} (ok : Compatible R ends)
    (ne : Nonempty V) (edges : ∀ e, ∃ x y, R e x y)
    (reach : ∀ x y, Relation.ReflTransGen (fun a b => ∃ e, R e a b) x y)
    (close : ∀ ⦃a b⦄ (p : Chain R a b), p.Trail → p.Stuck → a = b) : Eulerian R := by
  obtain ⟨x,y,p,h⟩ := longest_trail ne R
  obtain rfl := close p h.1 h.stuck
  have cover (v : V) : v ∈ p.vertices := by
    have r := reach x v
    induction r with
    | refl => exact p.start_mem
    | @tail a b _ step ih =>
      obtain ⟨e,he⟩ := step
      exact p.vertex_of_edge ok (h.used ih he) (by rw [ok he];simp)
  refine ⟨x,p,h.1,?_,cover⟩
  intro e
  obtain ⟨a,b,he⟩ := edges e
  exact h.used (cover a) he

end Chain

abbrev DGraph.Eulerian (D : DGraph V E) := Chain.Eulerian D.step
abbrev UGraph.Eulerian (G : UGraph V E) := Chain.Eulerian G.step

theorem DGraph.connected_of_euler (D : DGraph V E) (h : Chain.HasEulerTrail D.step) :
    D.Connected := by
  obtain ⟨_,_,p,hp⟩ := h
  exact hp.connected (fun _ _ a => Or.symm a) (fun e _ _ a => .inl ⟨e,a⟩)

theorem UGraph.connected_of_euler (G : UGraph V E) (h : Chain.HasEulerTrail G.step) :
    G.Connected := by
  obtain ⟨_,_,p,hp⟩ := h
  exact hp.connected (fun _ _ => G.adj_symm) (fun e _ _ a => ⟨e,a⟩)

end Xu
