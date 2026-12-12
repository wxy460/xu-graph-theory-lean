import XuGraph.Chapter01.Decomposition

namespace Xu
variable {V E : Type*} {R : E → V → V → Prop} {x y z w : V}
namespace Chain

theorem append_edges (p : Chain R x y) (q : Chain R y z) :
    (p.append q).edges = p.edges ++ q.edges := by
  induction p with
  | nil => rfl
  | cons e _ _ ih => exact congrArg (List.cons e) (ih q)

theorem append_length (p : Chain R x y) (q : Chain R y z) :
    (p.append q).length = p.length + q.length := by
  rw [length,append_edges,List.length_append]
  rfl

theorem reverse_edges (p : Chain R x y) (s : ∀ ⦃e a b⦄, R e a b → R e b a) :
    (p.reverse s).edges = p.edges.reverse := by
  induction p with
  | nil => rfl
  | cons _ _ _ ih => simp only [reverse,snoc,append_edges,ih,edges,List.reverse_cons]

theorem tail_append (p : Chain R x y) (q : Chain R y z) :
    (p.append q).vertices.tail = p.vertices.tail ++ q.vertices.tail := by
  have aux {a b : V} (l : Chain R a b) (r : Chain R b z) :
      (l.append r).vertices = l.vertices ++ r.vertices.tail := by
    induction l with
    | nil => cases r <;> rfl
    | cons _ _ _ ih => exact congrArg (List.cons _) (ih r)
  cases p with
  | nil => rfl
  | cons _ _ l => exact aux l q

theorem drop_append (p : Chain R x y) (q : Chain R y z) :
    (p.append q).vertices.dropLast = p.vertices.dropLast ++ q.vertices.dropLast := by
  induction p with
  | nil => rfl
  | cons _ _ l ih =>
    have ne {a b : V} (r : Chain R a b) : r.vertices ≠ [] := by cases r <;> simp [vertices]
    rw [append,vertices,List.dropLast_cons_of_ne_nil (ne _),ih,vertices,
      List.dropLast_cons_of_ne_nil (ne _),List.cons_append]

theorem interior_append (l : Chain R x y) (p : Chain R y z) (r : Chain R z w)
    (pos : 0 < p.length) :
    (l.append (p.append r)).interior =
      l.vertices.tail ++ (p.interior ++ r.vertices.dropLast) := by
  rw [interior,tail_append]
  cases p with
  | nil => exact False.elim ((lt_irrefl 0) pos)
  | cons e h p =>
    rw [append,vertices,List.tail_cons,List.dropLast_append_of_ne_nil
      (by cases p.append r <;> simp [vertices]),drop_append]
    rfl

theorem interior_sub (p : Chain R x y) : p.interior.Sublist p.vertices :=
  (List.dropLast_sublist _).trans (List.tail_sublist _)

theorem last_of_tail (p : Chain R x y) (pos : 0 < p.length) :
    p.vertices.tail = p.interior ++ [y] := by
  have eq {a b : V} (q : Chain R a b) : q.vertices = q.vertices.dropLast ++ [b] := by
    induction q with
    | nil => rfl
    | cons _ _ r ih =>
      have ne : r.vertices ≠ [] := by cases r <;> simp [vertices]
      rw [vertices,List.dropLast_cons_of_ne_nil ne]
      exact congrArg (List.cons _) ih
  cases p with
  | nil => exact False.elim ((lt_irrefl 0) pos)
  | cons _ _ l => exact eq l

theorem first_of_drop (p : Chain R x y) (pos : 0 < p.length) :
    p.vertices.dropLast = x :: p.interior := by
  cases p with
  | nil => exact False.elim ((lt_irrefl 0) pos)
  | cons _ _ l =>
    have ne : l.vertices ≠ [] := by cases l <;> simp [vertices]
    exact List.dropLast_cons_of_ne_nil ne

theorem split_drop (p : Chain R x y) (hz : z ∈ p.vertices.dropLast) :
    ∃ l : Chain R x z, ∃ r : Chain R z y, 0 < r.length ∧ p.edges = l.edges ++ r.edges ∧
      p.vertices.dropLast = l.vertices.dropLast ++ r.vertices.dropLast ∧
      l.vertices.Sublist p.vertices ∧ r.vertices.Sublist p.vertices := by
  induction p with
  | nil => simp [vertices] at hz
  | @cons a b c e h p ih =>
    have ne : p.vertices ≠ [] := by cases p <;> simp [vertices]
    rw [vertices,List.dropLast_cons_of_ne_nil ne] at hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact ⟨.nil _,.cons e h p,Nat.succ_pos _,rfl,rfl,
        (List.nil_sublist _).cons₂ _,.refl _⟩
    obtain ⟨l,r,pos,eq,v,sl,sr⟩ := ih hz
    refine ⟨.cons e h l,r,pos,congrArg (List.cons e) eq,?_,sl.cons₂ _,
      List.sublist_cons_of_sublist _ sr⟩
    have nl : l.vertices ≠ [] := by cases l <;> simp [vertices]
    rw [vertices,vertices,List.dropLast_cons_of_ne_nil ne,List.dropLast_cons_of_ne_nil nl]
    exact congrArg (List.cons _) v

theorem split_interior (p : Chain R x y) (hz : z ∈ p.interior) :
    ∃ l : Chain R x z, ∃ r : Chain R z y, p.edges = l.edges ++ r.edges ∧
      p.interior = l.vertices.tail ++ r.interior ∧
      p.interior = l.interior ++ r.vertices.dropLast ∧
      l.vertices.Sublist p.vertices ∧ r.vertices.Sublist p.vertices := by
  cases p with
  | nil => simp [interior,vertices] at hz
  | cons e h p =>
    obtain ⟨l,r,pos,eq,v,sl,sr⟩ := p.split_drop hz
    refine ⟨.cons e h l,r,congrArg (List.cons e) eq,?_,v,sl.cons₂ _,
      List.sublist_cons_of_sublist _ sr⟩
    change p.vertices.dropLast = l.vertices ++ r.interior
    rw [v,r.first_of_drop pos]
    change l.vertices.dropLast ++ ([z] ++ r.interior) = _
    rw [← List.append_assoc]
    have len := (Chain.cons e h l).last_of_tail (Nat.succ_pos _)
    change l.vertices = l.vertices.dropLast ++ [z] at len
    rw [← len]

def Arm (p : Chain R x y) := p.Trail ∧ p.vertices.tail.Nodup

theorem half (s : ∀ ⦃e a b⦄, R e a b → R e b a) (p : Chain R x y) (h : p.Path)
    (hz : z ∈ p.vertices) : ∃ a, ∃ l : Chain R a z,
    l.Arm ∧ p.length ≤ 2*l.length ∧ l.vertices ⊆ p.vertices := by
  have reversed {b : V} (q : Chain R z b) (ht : q.Trail) (nd : q.vertices.dropLast.Nodup)
      (len : p.length ≤ 2*q.length) (sub : q.vertices ⊆ p.vertices) :
      ∃ a, ∃ l : Chain R a z, l.Arm ∧ p.length ≤ 2*l.length ∧ l.vertices ⊆ p.vertices := by
    refine ⟨b,q.reverse s,⟨?_,?_⟩,?_,?_⟩
    · rwa [Trail,reverse_edges,List.nodup_reverse]
    · rwa [reverse_vertices,List.tail_reverse,List.nodup_reverse]
    · simp only [length,reverse_edges,List.length_reverse]; exact len
    · rw [reverse_vertices]
      exact fun _ hv => sub (List.mem_reverse.mp hv)
  by_cases inside : z ∈ p.interior
  · obtain ⟨l,r,eq,u,v,sl,sr⟩ := p.split_interior inside
    have trail := h.1
    rw [Trail,eq,List.nodup_append'] at trail
    have len : p.length = l.length + r.length := by rw [length,eq,List.length_append];rfl
    by_cases lo : p.length ≤ 2*l.length
    · have nd := h.2
      rw [u] at nd
      exact ⟨_,l,⟨trail.1,nd.of_append_left⟩,lo,sl.subset⟩
    have nd := h.2
    rw [v] at nd
    exact reversed r trail.2.1 nd.of_append_right (by omega) sr.subset
  by_cases pos : 0 < p.length
  · have ep : z = x ∨ z = y := by
      have split : p.vertices = x :: p.vertices.tail := by cases p <;> rfl
      rw [split,p.last_of_tail pos,List.mem_cons,List.mem_append,List.mem_singleton] at hz
      exact hz.imp_right (fun r => r.resolve_left inside)
    rcases ep with rfl|rfl
    · apply reversed p h.1 _ (by omega) (fun _ a => a)
      rw [p.first_of_drop pos,List.nodup_cons]
      exact ⟨inside,h.2⟩
    refine ⟨_,p,⟨h.1,?_⟩,by omega,fun _ a => a⟩
    rw [p.last_of_tail pos,List.nodup_append']
    exact ⟨h.2,List.nodup_singleton _,List.disjoint_left.mpr fun _ hv hz =>
      inside ((List.mem_singleton.mp hz) ▸ hv)⟩
  exact ⟨z,.nil z,⟨List.nodup_nil,List.nodup_nil⟩,by omega,
    fun _ h' => (List.mem_singleton.mp h').symm ▸ hz⟩

end Chain
end Xu
