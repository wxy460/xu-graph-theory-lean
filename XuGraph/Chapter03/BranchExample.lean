import XuGraph.Chapter03.BranchPaths
import XuGraph.Chapter03.GridDrawing

namespace Xu.UGraph.Fig316
open Set

def ends (e : Fin 26) : Fin 17 × Fin 17 :=
  ([(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,8),(8,0),
    (0,9),(9,10),(10,11),(11,2),(10,1),
    (1,12),(0,13),(13,12),(12,14),(14,2),(13,15),(15,14),
    (16,3),(16,5),(16,6),(16,8),(4,7)] : List (Fin 17 × Fin 17)).get e

abbrev graph := Grid.graph ends

def ring : Subgraph graph.Inc where
  verts := {v | v.val < 9}
  edges := {e | e.val < 9}
  nonempty := ⟨0,by decide⟩
  closed := by
    change ∀ ⦃e : Fin 26⦄ ⦃v : Fin 17⦄, e.val < 9 → v ∈ graph.ends e → v.val < 9
    decide +kernel

def label (e : Fin 26) : Fin 4 :=
  if e.val < 14 then 0 else if e.val < 21 then 1 else if e.val < 25 then 2 else 3

def color (v : Fin 17) : Fin 4 :=
  if v.val < 12 then 0 else if v.val < 16 then 1 else 2

def base (i : Fin 4) : Fin 26 := ![10,16,21,25] i

def root (i : Fin 4) : ↥(ring.edgesᶜ : Set (Fin 26)) :=
  ⟨base i,show ¬ (base i).val < 9 from (by decide +kernel : ∀ j, ¬ (base j).val < 9) i⟩

def branch (i : Fin 4) := graph.hBranch ring (root i)

def via (e : Fin 26) : Fin 26 :=
  if e = 12 then 11 else if e = 18 then 17 else if e = 20 then 19 else base (label e)

theorem invariant {d f : Fin 26} (h : Relation.ReflTransGen (graph.outsideStep ring) d f) :
    label d = label f := by
  have q : ∀ (e : Fin 26) (v : Fin 17), ¬v.val < 9 → v ∈ graph.ends e → label e = color v := by
    decide +kernel
  induction h with
  | refl => rfl
  | @tail e f _ k ih =>
    obtain ⟨v,n,a,b⟩ := k
    exact ih.trans ((q e v n a).trans (q f v n b).symm)

theorem mem_branch (i : Fin 4) (d : Fin 26) :
    d ∈ (branch i).edges ↔ 9 ≤ d.val ∧ label d = i := by
  constructor
  · intro h
    have b := branch_out (G := graph) (H := ring) (a := root i) h
    have q := invariant (d := base i) (f := d) h
    exact ⟨Nat.le_of_not_gt b,q.symm.trans ((by decide +kernel : ∀ j, label (base j) = j) i)⟩
  rintro ⟨m,rfl⟩
  have k : ∀ e : Fin 26, 9 ≤ e.val →
      (base (label e) = via e ∨ graph.outsideStep ring (base (label e)) (via e)) ∧
      (via e = e ∨ graph.outsideStep ring (via e) e) := by
    unfold outsideStep Inc
    simp only [ring,mem_setOf_eq]
    decide +kernel
  have lk {u v : Fin 26} (h : u = v ∨ graph.outsideStep ring u v) :
      Relation.ReflTransGen (graph.outsideStep ring) u v :=
    h.elim (fun a => a ▸ .refl) .single
  exact (lk (k d m).1).trans (lk (k d m).2)

theorem exhaustive (B : Subgraph graph.Inc) : graph.IsBranch ring B ↔ ∃! i, B = branch i := by
  constructor
  · rintro ⟨d,rfl⟩
    have h : d.val ∈ (branch (label d.val)).edges :=
      (mem_branch _ _).mpr ⟨Nat.le_of_not_gt d.property,rfl⟩
    refine ⟨label d.val,(branch_same (G := graph) (H := ring)
      (a := root (label d.val)) (b := d) h).symm,?_⟩
    intro j b
    have q : d.val ∈ (graph.hBranch ring d).edges := Relation.ReflTransGen.refl
    rw [b,mem_branch] at q
    exact q.2.symm
  rintro ⟨i,rfl,_⟩
  exact ⟨root i,rfl⟩

def pins (i : Fin 4) : List (Fin 17) := ![[0,1,2],[0,1,2],[3,5,6,8],[4,7]] i

set_option maxHeartbeats 3000000 in
theorem contacts (i : Fin 4) (v : Fin 17) :
    v ∈ graph.contact ring (branch i) ↔ v ∈ pins i := by
  change (∃ e ∈ (branch i).edges, graph.Inc e v) ∧ v.val < 9 ↔ _
  simp only [mem_branch,Inc]
  revert i v
  decide +kernel

end Xu.UGraph.Fig316
