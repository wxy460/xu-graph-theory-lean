import XuGraph.Chapter06.ListGalvin
import XuGraph.Chapter06.PlaneFiveLists
import XuGraph.Chapter06.ListTotal
import XuGraph.Chapter03.GridDrawing

namespace Xu.UGraph
open Set
open scoped Classical

namespace Lists24
abbrev X := Fin 2
abbrev Y := Fin 4
abbrev G := completeBipartite X Y
def edge (e : X × Y) : (X ⊕ Y) × (X ⊕ Y) := (.inl e.1,.inr e.2)
def position : X ⊕ Y → Grid.Point := Sum.elim ![(35,150),(325,150)]
  ![(180,32),(180,110),(180,190),(180,268)]

set_option maxHeartbeats 900000 in
theorem drawing : Grid.test edge position := by decide +kernel

theorem plane : G.Planar := (Grid.straight drawing).planar

def pairs : X ⊕ Y → List ℕ := Sum.elim ![[1,2],[3,4]] ![[1,3],[1,4],[2,3],[2,4]]
def two (x : X ⊕ Y) := (pairs x).toFinset
def three (x : X ⊕ Y) := insert 5 (two x)
theorem sizes : ∀ x, (two x).card = 2 ∧ (three x).card = 3 := by decide +kernel

theorem blocked : ¬∃ c, G.ListColoring two c := by
  rintro ⟨c,h,t⟩
  have no (a b : ℕ) (y : Y) (v : two (.inr y) = {a,b})
      (i : c (.inl 0) = a) (j : c (.inl 1) = b) : False := by
    have m := h (.inr y)
    rw [v,← i,← j,Finset.mem_insert,Finset.mem_singleton] at m
    exact m.elim (t _ _ ⟨(0,y),rfl⟩).symm (t _ _ ⟨(1,y),rfl⟩).symm
  have i : c (.inl 0) = 1 ∨ c (.inl 0) = 2 := by simpa [two,pairs] using h (.inl 0)
  have j : c (.inl 1) = 3 ∨ c (.inl 1) = 4 := by simpa [two,pairs] using h (.inl 1)
  rcases i with i|i <;> rcases j with j|j
  · exact no _ _ 0 (by decide) i j
  · exact no _ _ 1 (by decide) i j
  · exact no _ _ 2 (by decide) i j
  exact no _ _ 3 (by decide) i j

theorem indices : G.chi = 2 ∧ G.chiList = 3 := by
  have b := biclique_parts X Y
  have l : G.Loopless := (completeBipartite_simple X Y).1
  exact ⟨(chi_two.mpr ⟨inferInstance,b⟩).unique,(plane.bip_lists b).antisymm
    (Nat.lt_of_not_ge fun h => blocked ((G.list_iff.mp (l.list_le.mp h)) two (fun x => (sizes x).1)))⟩

def colors (i j : Fin 3) : X ⊕ Y → ℕ :=
  let a := ![1,2,5] i
  let b := ![3,4,5] j
  Sum.elim ![a,b] fun y => (((pairs (.inr y)) ++ [5]).find? fun t => t != a && t != b).getD 0

theorem solutions (i j : Fin 3) : G.ListColoring three (colors i j) := by
  have d : ∀ i j, (∀ x, colors i j x ∈ three x) ∧
      ∀ x y, colors i j (.inl x) ≠ colors i j (.inr y) := by decide +kernel
  refine ⟨(d i j).1,?_⟩
  rintro u v ⟨⟨x,y⟩,t⟩
  change s(Sum.inl x,Sum.inr y) = s(u,v) at t
  rcases Sym2.eq_iff.mp t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (d i j).2 x y
  exact ((d i j).2 x y).symm

end Lists24

namespace Lists33
abbrev G := biclique (Fin 3)
abbrev Edge := Fin 3 × Fin 3

def rank (e : Edge) := e.1 + e.2

def pens (e : Edge) : List ℕ :=
  ![![[2,4,5],[1,3,4],[1,2,4]],![[1,2,3],[2,3,5],[1,4,5]],![[3,4,5],[1,3,5],[1,2,5]]] e.1 e.2

def paint (e : Edge) : ℕ := ![![2,1,4],![1,2,5],![4,3,1]] e.1 e.2

def prefer := Preference.compareAt Prod.fst Prod.snd rank
def ready (i : ℕ) (e : Edge) := i ∈ pens e ∧ i ≤ paint e

theorem rank_ok : G.EdgeColoring 3 rank := by
  rintro ⟨a,b⟩ ⟨c,d⟩ ⟨n,x,p,q⟩ eq
  simp only [Inc,completeBipartite,Sym2.mem_iff] at p q
  change a + b = c + d at eq
  apply n
  rcases p with rfl|rfl <;> simp at q
  · subst c
    exact Prod.ext rfl (add_left_cancel eq)
  subst d
  exact Prod.ext (add_right_cancel eq) rfl

theorem lists : ∀ e, (pens e).toFinset.card = 3 ∧ 1 ≤ paint e ∧ paint e ≤ 5 ∧ paint e ∈ pens e :=
  by decide +kernel

theorem choices : G.ListEdgeColoring (fun e => (pens e).toFinset) paint := by
  have h : ∀ e f, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → paint e ≠ paint f := by decide +kernel
  refine ⟨fun e => List.mem_toFinset.mpr (lists e).2.2.2,?_⟩
  rintro ⟨a,b⟩ ⟨c,d⟩ ⟨n,x,p,q⟩
  apply h _ _ n
  simp only [Inc,completeBipartite,Sym2.mem_iff] at p q
  rcases p with rfl|rfl <;> simp at q
  · exact .inl q
  exact .inr q

set_option maxHeartbeats 1200000 in
theorem rounds : ∀ i : Fin 5, ∀ e, ready (i.val + 1) e → paint e ≠ i.val + 1 →
    ∃ f, paint f = i.val + 1 ∧ prefer e f := by
  unfold ready prefer Preference.compareAt
  decide +kernel

theorem checked (i : Fin 5) :
    ListPaint.Kernel prefer (Finset.univ.filter (ready (i.val+1)))
      (Finset.univ.filter fun e => paint e = i.val+1) := by
  constructor
  · intro e m
    have q := (Finset.mem_filter.mp m).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,q ▸ (lists e).2.2.2,q.ge⟩
  · intro e m f n a
    have d := ((Finset.mem_filter.mp m).2).trans ((Finset.mem_filter.mp n).2).symm
    refine choices.2 _ _ ?_ d
    have u : e ≠ f := by rintro rfl;rcases a with h|h <;> exact h.2.ne rfl
    refine ⟨u,?_⟩
    unfold prefer Preference.compareAt at a
    rcases a with h|h
    · exact ⟨.inl e.1,by simp [Inc,completeBipartite],
        by simp [Inc,completeBipartite,h.1]⟩
    exact ⟨.inr e.2,by simp [Inc,completeBipartite],
      by simp [Inc,completeBipartite,h.1]⟩
  intro e m n
  obtain ⟨f,t,k⟩ := rounds i e (Finset.mem_filter.mp m).2
    (fun q => n (Finset.mem_filter.mpr ⟨Finset.mem_univ _,q⟩))
  exact ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩,k⟩

end Lists33

end Xu.UGraph
