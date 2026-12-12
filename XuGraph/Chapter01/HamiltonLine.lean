import XuGraph.Chapter01.Hamilton
import XuGraph.Chapter01.EulerNetworks

namespace Xu.DGraph
variable {V E : Type*} (D : DGraph V E) [Nonempty E] {x y : V} {a b : E}

theorem from_line (p : D.line.DirectedWalk a b) :
    ∃ q : D.DirectedWalk (D.head a) (D.head b), q.edges = p.vertices.tail := by
  induction p with
  | nil => exact ⟨.nil _,rfl⟩
  | @cons a c b e h p ih =>
    obtain ⟨q,m⟩ := ih
    have step : D.ends c = (D.head a,D.head c) := by
      rw [D.line_arc.mp ⟨e,h⟩]
      rfl
    refine ⟨.cons c step q,?_⟩
    rw [Chain.vertices,List.tail_cons,Chain.edges,m,← p.first_tail]

theorem to_line (p : D.DirectedWalk x y) (ha : D.head a = x) (hb : D.tail b = y) :
    ∃ q : D.line.DirectedWalk a b, q.vertices.tail = p.edges ++ [b] := by
  induction p generalizing a with
  | nil =>
    obtain ⟨i,h⟩ := D.line_arc.mpr (ha.trans hb.symm)
    exact ⟨.cons i h (.nil b),rfl⟩
  | @cons x z y e s p ih =>
    have head : D.head e = z := congrArg Prod.snd s
    have tail : D.tail e = x := congrArg Prod.fst s
    obtain ⟨i,h⟩ := D.line_arc.mpr (ha.trans tail.symm)
    obtain ⟨q,eq⟩ := ih head hb
    refine ⟨.cons i h q,?_⟩
    rw [Chain.vertices,List.tail_cons,q.first_tail,eq]
    rfl

theorem euler_of_line_hamilton (c : D.Connected) (h : D.line.Hamiltonian) : D.Eulerian := by
  obtain ⟨a,p,hp⟩ := h
  obtain ⟨q,eq⟩ := D.from_line p
  have all (e : E) : e ∈ q.edges := eq.symm ▸ hp.1.mem_tail (hp.2 e)
  refine ⟨D.head a,q,by rw [Chain.Trail,eq];exact hp.1.2.1,all,?_⟩
  intro v
  have r := c (D.head a) v
  cases r with
  | refl => exact q.start_mem
  | tail _ adj =>
    rcases adj with ⟨e,m⟩|⟨e,m⟩
    · exact q.vertex_of_edge D.compatible (all e) (by rw [D.compatible m];simp)
    exact q.vertex_of_edge D.compatible (all e) (by rw [D.compatible m];simp)

theorem line_hamilton_of_euler (h : D.Eulerian) : D.line.Hamiltonian := by
  obtain ⟨x,p,hp⟩ := h
  cases p with
  | nil =>
    obtain ⟨e⟩ := ‹Nonempty E›
    exact (List.not_mem_nil (hp.2.1 e)).elim
  | @cons x y _ a s q =>
    have head : D.head a = y := congrArg Prod.snd s
    have tail : D.tail a = x := congrArg Prod.fst s
    obtain ⟨p,eq⟩ := D.to_line q head tail
    have perm : p.vertices.tail.Perm (a :: q.edges) := by
      rw [eq]
      exact List.perm_append_comm (l₁ := q.edges) (l₂ := [a])
    have cover (e : E) : e ∈ p.vertices.tail := perm.mem_iff.mpr (hp.2.1 e)
    have pos := List.length_pos_of_mem (cover a)
    rw [List.length_tail,p.length_vertices,Nat.add_sub_cancel] at pos
    exact ⟨a,p,D.line.directed_cycle p pos (perm.nodup_iff.mpr hp.1),
      fun e => List.mem_of_mem_tail (cover e)⟩

theorem line_hamilton_iff (c : D.Connected) : D.line.Hamiltonian ↔ D.Eulerian :=
  ⟨D.euler_of_line_hamilton c,D.line_hamilton_of_euler⟩

end Xu.DGraph
