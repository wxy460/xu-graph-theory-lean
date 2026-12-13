import XuGraph.Chapter05.DifferenceChain
import XuGraph.Chapter05.AugmentMatch
import XuGraph.Chapter02.Trees

namespace Xu.Alternation
open Set
open scoped symmDiff
variable {V E : Type*} {G : UGraph V E} {M N D : Set E} {x y v : V} {p : G.Walk x y}
  {a b : Bool} {e : E} {l : List E}

theorem Run.other (r : Run M N a b l) : Run N M (!a) (!b) l := by
  induction l generalizing a with
  | nil => rw [Run] at r;rw [Run,r]
  | cons e _ ih =>
    exact ⟨by cases a <;> exact r.1,ih r.2⟩

theorem phased (m : G.FreeEdges M) (n : G.FreeEdges N) (t : p.Trail)
    (s : p.edgeSupport ⊆ M ∆ N) : ∃ a b, Run (M \ N) (N \ M) a b p.edges := by
  induction p with
  | nil => exact ⟨true,true,rfl⟩
  | @cons x y z e eq q ih =>
    obtain ⟨ne,nt⟩ := List.nodup_cons.mp t
    obtain ⟨a,b,r⟩ := ih nt (fun _ j => s (List.mem_cons_of_mem _ j))
    have u : G.Inc e y := by rw [UGraph.Inc,eq];exact Sym2.mem_mk_right _ _
    have h := mem_symmDiff.mp (s (show e ∈ (Chain.cons e eq q).edgeSupport from List.mem_cons_self))
    cases q with
    | nil =>
      rcases h with h|h
      · exact ⟨true,false,h,rfl⟩
      exact ⟨false,true,h,rfl⟩
    | cons f he q =>
      have w : G.Inc f y := by rw [UGraph.Inc,he];exact Sym2.mem_mk_left _ _
      have diff : e ≠ f := fun i => ne (List.mem_cons.mpr (.inl i))
      cases a
      · have j : f ∈ N \ M := r.1
        exact ⟨true,b,h.resolve_right (fun k => diff (n k.1 j.1 u w)),r⟩
      have j : f ∈ M \ N := r.1
      exact ⟨false,b,h.resolve_left (fun k => diff (m k.1 j.1 u w)),r⟩

theorem Run.primary (r : Run (M \ N) (N \ M) a b l) : Run M Mᶜ a b l :=
  r.mono diff_subset (fun _ h => h.2)

theorem Whole.free_switch (m : G.FreeEdges M) (n : G.FreeEdges N)
    (h : Whole G (M ∆ N) p) : G.FreeEdges (UGraph.switched M p) := by
  classical
  have by_point (u : V) (f : E) (i : G.Inc f u) (k : f ∈ UGraph.switched M p) :
      if u ∈ p.vertices then f ∈ N else f ∈ M := by
    rcases mem_symmDiff.mp k with ⟨a,b⟩|⟨a,b⟩
    · split
      · rename_i w
        exact of_not_not fun o => b (h.2.2 u w f (mem_symmDiff.mpr (.inl ⟨a,o⟩)) i)
      exact a
    have w := p.vertex_of_edge (ends := G.ends) (fun _ _ _ j => j) a i
    rw [if_pos w]
    exact ((mem_symmDiff.mp (h.2.1 a)).resolve_left (fun o => b o.1)).1
  intro e a f b u i j
  have c := by_point u e i a
  have d := by_point u f j b
  by_cases w : u ∈ p.vertices
  · rw [if_pos w] at c d
    exact n c d i j
  rw [if_neg w] at c d
  exact m c d i j

variable [Finite E]

theorem Run.closed_even {p : G.Walk x x} (r : Run M Mᶜ a b p.edges) (l : G.Loopless)
    (t : p.Trail) (m : G.FreeEdges M) (n : G.FreeEdges (UGraph.switched M p)) :
    Even p.length := by
  apply r.parity.mpr
  have j := r.at_vertex t l x
  have g := free_iff.mp m x
  have k := free_iff.mp n x
  cases a <;> cases b <;> simp [sign] at j ⊢ <;> omega

def ComponentShape (G : UGraph V E) {x y : V} (p : G.Walk x y) :=
  (p.length = 0 ∧ x = y) ∨
  (∃ c : x = y, (c ▸ p : G.Walk y y).EvenCycle) ∨
  (x ≠ y ∧ p.Simple)

theorem components (l : G.Loopless) (m : G.FreeEdges M) (n : G.FreeEdges N) (v : V) :
    ∃ x y, ∃ p : G.Walk x y, (∀ w, w ∈ p.vertices ↔ Linked G (M ∆ N) v w) ∧
      (∀ e, e ∈ p.edges ↔ e ∈ M ∆ N ∧ Linked G (M ∆ N) v (G.endpoint e false)) ∧
      G.Alternating M N p ∧ ComponentShape G p := by
  have d := thin_diff m n Subset.rfl
  obtain ⟨x,y,p,k,h⟩ := d.through l v
  obtain ⟨a,b,r⟩ := phased m n h.1 h.2.1
  have t := d.nodup l h.1 h.2.1
  refine ⟨x,y,p,h.linked k,h.edges k,⟨⟨h.1,(List.dropLast_sublist _).nodup t⟩,
    a,b,r.mono diff_subset diff_subset⟩,?_⟩
  by_cases q : x = y
  · subst y
    rcases Nat.eq_zero_or_pos p.length with i|i
    · exact .inl ⟨i,rfl⟩
    exact .inr (.inl ⟨rfl,⟨i,t,h.1⟩,r.primary.closed_even l h.1 m (Whole.free_switch m n h)⟩)
  exact .inr (.inr ⟨q,d.simple l h.1 h.2.1 q⟩)

end Xu.Alternation
