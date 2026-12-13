import XuGraph.Chapter05.RingSuccessors
import XuGraph.Chapter05.BondyConnectivity
import XuGraph.Chapter05.OddComponents
import XuGraph.Chapter03.IncidentCycle

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {A : Finset V} {H : Set V} {x y a b u v : V}

def LongestRound (G : UGraph V E) (A : Finset V) :=
  Chain.RoundOn G.step A ∧ ∀ B, Chain.RoundOn G.step B → B.card ≤ A.card

theorem PartAfter.neighbors_in (h : G.PartAfter A H) : G.neighbors H ⊆ A := by
  rintro z ⟨n,x,i,r⟩
  exact by_contra (fun t => n (h.closed _ i _ t r))

theorem PartAfter.no_pass (h : G.PartAfter A H) (r : G.LongestRound A)
    (i : a ∈ G.neighbors H) (j : b ∈ G.neighbors H)
    (p : G.Walk b a) (d : p.Simple) (eq : p.vertices.toFinset = A) : False := by
  obtain ⟨_,w,k,g⟩ := i
  obtain ⟨_,z,m,⟨e,t⟩⟩ := j
  obtain ⟨f,l⟩ := G.adj_symm g
  obtain ⟨q,n,s⟩ := h.linked.path_in k m
  let c : G.Walk a a := .cons f l (q.append (.cons e t p))
  have cc : c.vertices.tail = q.vertices ++ p.vertices := Chain.append_vertices_full q _
  have dis : q.vertices.Disjoint p.vertices := by
    intro i u v
    exact h.outside i (s _ u) (eq ▸ List.mem_toFinset.mpr v)
  have nd : c.vertices.tail.Nodup := by
    rw [cc,List.nodup_append]
    exact ⟨n,d,fun _ i _ j r => dis i (r.symm ▸ j)⟩
  have big := r.2 c.vertices.tail.toFinset ⟨_,c,nd,rfl⟩
  rw [List.toFinset_card_of_nodup nd,cc,List.length_append,← eq,
    List.toFinset_card_of_nodup d,q.length_vertices] at big
  omega

def afterNeighbors (G : UGraph V E) (H : Set V) (p : G.Walk x x) : Set V :=
  {y | ∃ a ∈ G.neighbors H, p.Follows a y}

theorem afterNeighbors_sub {p : G.Walk x x} (e : p.vertices.tail.toFinset = A) :
    G.afterNeighbors H p ⊆ A := by
  rintro z ⟨a,_,h⟩
  exact e ▸ List.mem_toFinset.mpr (Chain.follows_tail h)

theorem PartAfter.after_miss (h : G.PartAfter A H) (r : G.LongestRound A)
    {p : G.Walk x x} (n : p.vertices.tail.Nodup) (e : p.vertices.tail.toFinset = A)
    (i : y ∈ G.afterNeighbors H p) : y ∉ G.neighbors H := by
  obtain ⟨a,m,k⟩ := i
  obtain ⟨q,t,_⟩ := Chain.open_ring k
  exact fun j => h.no_pass r m j q (t.nodup_iff.mpr n) (by rw [← e];ext;rw [List.mem_toFinset,List.mem_toFinset,t.mem_iff])

theorem PartAfter.after_indep (h : G.PartAfter A H) (r : G.LongestRound A)
    (l : G.Loopless) {p : G.Walk x x} (n : p.vertices.tail.Nodup)
    (e : p.vertices.tail.toFinset = A) : G.IndepOn (G.afterNeighbors H p) := by
  rintro y ⟨a,i,w⟩ z ⟨b,j,k⟩ f
  have d := l.ne f
  obtain ⟨g,t⟩ := f
  obtain ⟨q,u⟩ := Chain.turn_segment w k d (fun _ _ _ a => a.trans Sym2.eq_swap) t
  exact h.no_pass r i j q (u.nodup_iff.mpr n) (by rw [← e];ext;rw [List.mem_toFinset,List.mem_toFinset,u.mem_iff])

theorem PartAfter.after_insert (h : G.PartAfter A H) (r : G.LongestRound A)
    (l : G.Loopless) {p : G.Walk x x} (n : p.vertices.tail.Nodup)
    (e : p.vertices.tail.toFinset = A) (m : a ∈ H) :
    G.Independent (insert a (G.afterNeighbors H p)) := by
  refine (h.after_indep r l n e).insert l fun y i g => h.after_miss r n e i ⟨?_,a,m,g⟩
  exact fun b => h.outside _ b (afterNeighbors_sub e i)

theorem PartAfter.after_count [Finite V] (h : G.PartAfter A H)
    {p : G.Walk x x} (n : p.vertices.tail.Nodup) (e : p.vertices.tail.toFinset = A) :
    (G.neighbors H).ncard ≤ (G.afterNeighbors H p).ncard := by
  have t (a : V) (i : a ∈ G.neighbors H) : ∃ b, p.Follows a b :=
    p.follows_cycle (List.mem_toFinset.mp (e.symm ▸ h.neighbors_in i))
  choose! f j using t
  exact ncard_le_ncard_of_injOn f (fun a i => ⟨a,i,j a i⟩)
    (fun a i b k d => Chain.same_previous n (j a i) (d.symm ▸ j b k))

end Xu.UGraph
