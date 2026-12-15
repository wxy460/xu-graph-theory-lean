import XuGraph.Chapter03.ShortPlane5
import XuGraph.Chapter03.ShortPlane6
import XuGraph.Chapter03.ShortPlane7
import XuGraph.Chapter03.ShortPlane8
import XuGraph.Chapter03.ShortPlane9
import XuGraph.Chapter03.ShortPlane10

namespace Xu.UGraph
open scoped Classical
open Set
universe u v
variable {V : Type u} {E : Type v} {G : UGraph V E} {n i j k x y : ℕ}

namespace ShortPlane

theorem checked (lo : 5 ≤ n) (hi : n ≤ 10) : Checked n := by
  rcases show n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10

variable {a b z : V}

theorem along (p : Decision.Walk G.Adj a z) : p.vertices.IsChain G.Adj := by
  induction p with
  | nil => exact .singleton _
  | cons e h q ih =>
    cases q with
    | nil => exact .cons_cons h (.singleton _)
    | cons => exact .cons_cons h ih

theorem terminal (p : Decision.Walk G.Adj a z) :
    ∀ h, p.vertices.getLast h = z := by
  induction p with
  | nil => intros; rfl
  | cons e h q ih =>
    cases q with
    | nil => intros; rfl
    | cons => exact fun _ => ih (by simp [Chain.vertices])

theorem labels (s : List V) (a : V) (d : s.Nodup) (u : ∀ v, v ∈ s) :
    Labelling s.length (fun i => if h : i < s.length then s[i] else a) := by
  constructor
  · intro i hi j hj e
    rw [dif_pos hi,dif_pos hj] at e
    exact d.getElem_inj_iff.mp e
  intro v
  obtain ⟨i,h,e⟩ := List.mem_iff_getElem.mp (u v)
  exact ⟨i,h,by rwa [dif_pos h]⟩

theorem spanning [Fintype V] [Finite E] (c : G.ThreeConnected) (p : G.Planar)
    (lo : 5 ≤ G.order) (hi : G.order ≤ 10) (e : G.Adj a b)
    (q : Decision.Walk G.Adj b z) (d : (a :: q.vertices).Nodup)
    (u : ∀ v, v ∈ a :: q.vertices) (t : G.Adj a z ∨ G.Adj b z) :
    G.Hamiltonian := by
  let w : Decision.Walk G.Adj a z := .cons () e q
  rcases t with t|t
  · exact (Decision.undirected G (by omega)).mpr ⟨a,z,⟨w,d,u⟩,G.adj_symm t⟩
  have m : w.vertices.length = G.order :=
    w.length_vertices.trans (w.span_length d u)
  have b1 : 1 < w.vertices.length := by omega
  have h : w.vertices[1] = b := by cases q <;> rfl
  have h' : w.vertices[w.vertices.length-1] = z :=
    (List.getLast_eq_getElem (l := w.vertices) (by simp [w,Chain.vertices])).symm.trans
      (terminal w _)
  apply (checked (m.symm ▸ lo) (m.symm ▸ hi)).results (labels w.vertices a d u) c p
  intro v hv
  rcases List.mem_cons.mp hv with rfl|hv
  · dsimp only
    rw [dif_pos b1,dif_pos (by omega),h,h']
    exact t
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  have it := List.mem_range.mp hi
  have m1 : i + 1 < w.vertices.length := by omega
  dsimp only
  rw [dif_pos (by omega),dif_pos m1]
  exact (along w).getElem i m1

end ShortPlane

end Xu.UGraph
