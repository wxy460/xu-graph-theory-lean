import XuGraph.Chapter03.ShortPlaneFrame
import XuGraph.Chapter03.EdgeContraction
import XuGraph.Chapter01.HamiltonLeaves

namespace Xu.UGraph
open scoped Classical
open Set
universe u v
variable {V : Type u} {E : Type v} {G : UGraph V E} {n i j k x y : ℕ}

namespace ShortPlane

variable {a b z r : V} {e : E}

theorem copy_tail (d : a ≠ b) (h : G.ends e = s(a,b))
    {u v : {x // x ≠ b}} (q : Decision.Walk (G.contractEdge e d h).Adj u v)
    (s : q.Simple) (t : (⟨a,d⟩ : {x // x ≠ b}) ∉ q.vertices) :
    ∃ p : Decision.Walk G.Adj u.val v.val, p.vertices = q.vertices.map Subtype.val := by
  induction q with
  | nil => exact ⟨.nil _,rfl⟩
  | @cons u v w k g q ih =>
    obtain ⟨m,n⟩ := List.nodup_cons.mp s
    have a1 : u.val ≠ a := fun i => t (List.mem_cons.mpr (.inl (Subtype.ext i.symm)))
    have b1 : v.val ≠ a := fun i =>
      t (.tail _ ((Subtype.ext i : v = ⟨a,d⟩) ▸ q.start_mem))
    obtain ⟨p,z⟩ := ih n fun j => t (.tail _ j)
    have step : G.Adj u.val v.val := by
      rcases (contract_distinct d h (show u ≠ v from fun i => m (i ▸ q.start_mem))).mp g with
        l|l|l
      · exact l
      · exact (a1 l.1).elim
      exact (b1 l.1).elim
    exact ⟨.cons () step p,by simp [Chain.vertices,z]⟩

theorem at_merge (d : a ≠ b) (h : G.ends e = s(a,b))
    {u : {x // x ≠ b}} (m : (⟨a,d⟩ : {x // x ≠ b}) ≠ u)
    (g : (G.contractEdge e d h).Adj ⟨a,d⟩ u) : G.Adj a u.val ∨ G.Adj b u.val := by
  rcases (contract_distinct d h m).mp g with l|l|l
  · exact .inl l
  · exact .inr l.2
  exact (m (Subtype.ext l.1.symm)).elim

theorem lift [Fintype V] [Finite E] (c : G.ThreeConnected) (p : G.Planar)
    (lo : 5 ≤ G.order) (hi : G.order ≤ 10) (d : a ≠ b) (h : G.ends e = s(a,b))
    (t : (G.contractEdge e d h).ThreeConnected)
    (q : (G.contractEdge e d h).Hamiltonian) : G.Hamiltonian := by
  let H := G.contractEdge e d h
  have low : 4 ≤ H.order := t.1
  obtain ⟨v,g,j⟩ := Decision.tour_at ((Decision.undirected H (by omega)).mp q) ⟨a,d⟩
  obtain ⟨w,s,k⟩ := g.mirror ⟨fun _ _ => H.adj_symm⟩
  have n : w.length + 1 = H.order := w.span_length s k
  cases w with
  | nil => exact (by change 0 + 1 = H.order at n;omega)
  | @cons _ u v f i w =>
    obtain ⟨m,s⟩ := List.nodup_cons.mp s
    have gu := at_merge d h (show (⟨a,d⟩ : {x // x ≠ b}) ≠ u from
      fun e => m (e ▸ w.start_mem)) i
    have gv := at_merge d h (show (⟨a,d⟩ : {x // x ≠ b}) ≠ v from
      fun e => m (e ▸ w.end_mem)) j
    obtain ⟨r,qr⟩ := copy_tail d h w s m
    have na : a ∉ r.vertices := by
      rw [qr]
      rintro l
      obtain ⟨z,hz,e⟩ := List.mem_map.mp l
      exact m ((Subtype.ext e : z = ⟨a,d⟩) ▸ hz)
    have nb : b ∉ r.vertices := by
      rw [qr]
      intro l
      obtain ⟨z,_,e⟩ := List.mem_map.mp l
      exact z.property e
    have nr : r.vertices.Nodup := qr.symm ▸ s.map Subtype.val_injective
    have all : ∀ z, z = a ∨ z = b ∨ z ∈ r.vertices := by
      intro z
      by_cases hb : z = b
      · exact .inr (.inl hb)
      rcases List.mem_cons.mp (k ⟨z,hb⟩) with hz|hz
      · exact .inl (congrArg Subtype.val hz)
      exact .inr (.inr (by rw [qr]; exact List.mem_map_of_mem hz))
    have ab : G.Adj a b := ⟨e,h⟩
    rcases gu with gu|gu
    · apply spanning c p lo hi (G.adj_symm ab) (.cons () gu r) _ _ gv.symm
      · simp [Chain.vertices,Ne.symm d,na,nb,nr]
      intro z
      simp only [Chain.vertices,List.mem_cons]
      exact or_left_comm.mp (all z)
    apply spanning c p lo hi ab (.cons () gu r) _ _ gv
    · simp [Chain.vertices,d,na,nb,nr]
    simpa only [Chain.vertices,List.mem_cons] using all

end ShortPlane

end Xu.UGraph
