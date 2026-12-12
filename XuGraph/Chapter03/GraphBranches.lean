import XuGraph.Chapter03.PlanarBlocks
import XuGraph.Chapter01.Longest

namespace Xu.UGraph
open Set
variable {V E : Type*} (G : UGraph V E) (H : Subgraph G.Inc)

def outsideStep (e f : E) := ∃ x ∉ H.verts, G.Inc e x ∧ G.Inc f x

def branchSetoid : Setoid ↥(H.edgesᶜ : Set E) where
  r e f := Relation.ReflTransGen (G.outsideStep H) e.val f.val
  iseqv := ⟨fun _ => .refl, fun a =>
    Relation.ReflTransGen.symmetric (r := G.outsideStep H)
      (fun _ _ ⟨x,k,i,j⟩ => ⟨x,k,j,i⟩) a,fun a b => a.trans b⟩

def branchEdges (e : ↥(H.edgesᶜ : Set E)) :=
  {d | Relation.ReflTransGen (G.outsideStep H) e.val d}

def hBranch (e : ↥(H.edgesᶜ : Set E)) : Subgraph G.Inc :=
  Subgraph.edgeInduced G.Inc (G.branchEdges H e) ⟨e.val,.refl⟩
    (fun d => ⟨_,(G.ends d).out_fst_mem⟩)

def IsBranch (B : Subgraph G.Inc) := ∃ e, B = G.hBranch H e

def contact (B : Subgraph G.Inc) := B.verts ∩ H.verts

def OutsideWalk {x y : V} (p : G.Walk x y) :=
  (∀ d ∈ p.edges, d ∉ H.edges) ∧ ∀ u ∈ p.interior, u ∉ H.verts

def JoinedEdges (e f : E) := ∃ (x y : V) (p : G.Walk x y),
  p.edges.head? = some e ∧ p.edges.getLast? = some f ∧ G.OutsideWalk H p

variable {G H} {x y z : V} {e f d : E}

theorem outsideStep.left (h : G.outsideStep H e f) : e ∉ H.edges := by
  obtain ⟨_,k,i,_⟩ := h
  exact fun a => k (H.closed a i)

theorem outsideStep.right (h : G.outsideStep H e f) : f ∉ H.edges := by
  obtain ⟨_,k,_,i⟩ := h
  exact fun a => k (H.closed a i)

theorem branch_out {a : ↥(H.edgesᶜ : Set E)} (h : d ∈ (G.hBranch H a).edges) :
    d ∉ H.edges := by
  change Relation.ReflTransGen (G.outsideStep H) a.val d at h
  cases h with
  | refl => exact a.property
  | tail _ t => exact t.right

theorem branch_same {a b : ↥(H.edgesᶜ : Set E)} (h : (G.branchSetoid H).r a b) :
    G.hBranch H a = G.hBranch H b := by
  have eq : G.branchEdges H a = G.branchEdges H b := by
    ext d
    exact ⟨fun m => Relation.ReflTransGen.trans ((G.branchSetoid H).symm h) m,
      fun m => Relation.ReflTransGen.trans h m⟩
  unfold hBranch
  congr 1

theorem branches_disjoint {B C : Subgraph G.Inc} (b : G.IsBranch H B) (c : G.IsBranch H C)
    (n : B ≠ C) : B.EdgeDisjoint C := by
  obtain ⟨i,rfl⟩ := b
  obtain ⟨j,rfl⟩ := c
  apply disjoint_left.mpr
  intro t u v
  let k : ↥(H.edgesᶜ : Set E) := ⟨t,branch_out u⟩
  exact n ((branch_same (G := G) (H := H) (a := i) (b := k) u).trans
    (branch_same (G := G) (H := H) (a := j) (b := k) v).symm)

theorem OutsideWalk.link {p : G.Walk x y} (h : G.OutsideWalk H p)
    (a : p.edges.head? = some e) (b : p.edges.getLast? = some f) :
    Relation.ReflTransGen (G.outsideStep H) e f := by
  induction p generalizing e with
  | nil => contradiction
  | @cons x y z d t q ih =>
    obtain rfl : d = e := Option.some.inj a
    cases q with
    | nil =>
      obtain rfl : d = f := Option.some.inj b
      exact .refl
    | @cons _ u _ i r p =>
      have m : (Chain.cons d t (Chain.cons i r p)).interior =
          y :: (Chain.cons i r p).interior := by
        simp only [Chain.interior,Chain.vertices,List.tail_cons]
        rw [List.dropLast_cons_of_ne_nil (by cases p <;> simp [Chain.vertices])]
      have w : G.outsideStep H d i := ⟨y,h.2 _ (by rw [m];simp),
        by rw [Inc,t];simp,by rw [Inc,r];simp⟩
      refine .head w (ih ⟨fun _ u => h.1 _ (List.mem_cons_of_mem _ u),
        fun _ v => h.2 _ (by rw [m];exact List.mem_cons_of_mem _ v)⟩ rfl ?_)
      simpa only [Chain.edges,List.getLast?_cons_cons] using b

theorem join_outside {p : G.Walk x y} {q : G.Walk y z}
    (h : ∀ v ∈ p.interior, v ∉ H.verts) (k : ∀ v ∈ q.interior, v ∉ H.verts)
    (m : y ∉ H.verts) : ∀ v ∈ (p.append q).interior, v ∉ H.verts := by
  cases q with
  | nil => simpa [Chain.interior,Chain.tail_append,Chain.vertices] using h
  | @cons _ w _ e a q =>
    have e1 : p.vertices.tail ⊆ p.interior ++ [y] := by
      rcases Nat.eq_zero_or_pos p.length with c|c
      · cases p <;> simp [Chain.vertices,Chain.length,Chain.edges] at c ⊢
      rw [p.last_of_tail c];exact List.Subset.refl _
    intro v i
    rw [Chain.interior,Chain.tail_append,List.dropLast_append_of_ne_nil
      (by cases q <;> simp [Chain.vertices])] at i
    rcases List.mem_append.mp i with l|r
    · rcases List.mem_append.mp (e1 l) with a|a
      · exact h v a
      obtain rfl := List.mem_singleton.mp a
      exact m
    exact k v r

end Xu.UGraph
