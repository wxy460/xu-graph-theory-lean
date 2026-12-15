import XuGraph.Chapter06.TotalExtension

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}

namespace Delayed

abbrev Choice := Fin 3
abbrev Plan := Fin 9 → Choice

def edge : Fin 9 → Fin 8 × Fin 8 :=
  ![(2,1),(4,3),(5,4),(6,5),(7,6),(0,5),(1,6),(2,4),(3,7)]

def label : Fin 8 → ℕ := ![6,7,1,7,2,3,4,5]
def base : Fin 9 → ℕ := ![1,2,3,4,5,6,6,6,6]

def change (j : Choice) : Choice := if j = 0 then 0 else if j = 1 then 2 else 1

def meet (x : Fin 8) (i : Fin 9) : Bool := (edge i).1 == x || (edge i).2 == x

def ends (x : Fin 8) := (List.finRange 9).filter (meet x)

def seen (v : Plan) (x : Fin 8) :=
  (ends x).map fun i => if (edge i).1 = x then v i else change (v i)

def localRule (n : ℕ) (x : Fin 8) (w : List Choice) : Bool :=
  let c := w.count 0
  let t := w.count 1
  decide (c ≤ 1 ∧ (label x = 6 → c = 0) ∧ t ≤ 1 ∧
    (if label x ≤ 6 then w.length - c ≤ n+1 else t = 0 ∧ w.length - c ≤ n))

def legal (n : ℕ) (v : Plan) := (List.finRange 8).all fun x => localRule n x (seen v x)

def row : Fin 6 → Plan :=
  ![![0,0,2,2,0,1,2,1,2],![0,1,0,2,0,1,2,1,2],![0,1,0,2,1,1,2,1,0],
    ![0,1,1,0,1,1,2,1,0],![1,1,1,0,1,1,2,0,0],![1,1,1,1,1,1,0,0,0]]

def result : Fin 6 → Fin 9 → ℕ :=
  ![![6,6,7,8,6,9,9,8,8],![6,8,6,7,6,8,8,7,9],![6,8,6,7,8,8,9,7,6],
    ![6,8,7,6,7,8,8,9,6],![8,8,7,6,7,8,9,6,6],![8,8,7,8,7,9,6,6,6]]

theorem input :
    (∀ x, ((ends x).map base).Nodup) ∧
    (∀ i, label (edge i).1 ≠ label (edge i).2) ∧
    (∀ i, i.val < 5 → base i = label (edge i).1) ∧
    (∀ i, 5 ≤ i.val → base i = 6) := by decide +kernel

theorem checks :
    (∀ i, legal 2 (row i) = true ∧ legal 1 (row i) = false) ∧
    (∀ i j, i ≠ j → ∃ k, row i k ≠ row j k) ∧
    (∀ i j, (result i j = 6 ↔ row i j = 0) ∧ 6 ≤ result i j ∧ result i j ≤ 9) ∧
    (∀ i x, (label x :: (ends x).map (result i)).Nodup) := by decide +kernel

theorem lookup (v : Plan) (n : ℕ) :
    legal n v =
    (localRule n 0 [v 5] && localRule n 1 [change (v 0),v 6] &&
     localRule n 2 [v 0,v 7] && localRule n 3 [change (v 1),v 8] &&
     localRule n 4 [v 1,change (v 2),change (v 7)] &&
     localRule n 5 [v 2,change (v 3),change (v 5)] &&
     localRule n 6 [v 3,change (v 4),change (v 6)] &&
     localRule n 7 [v 4,change (v 8)]) := by
  rw [show legal n v =
    (localRule n 0 [v 5] && (localRule n 1 [change (v 0),v 6] &&
    (localRule n 2 [v 0,v 7] && (localRule n 3 [change (v 1),v 8] &&
    (localRule n 4 [v 1,change (v 2),change (v 7)] &&
    (localRule n 5 [v 2,change (v 3),change (v 5)] &&
    (localRule n 6 [v 3,change (v 4),change (v 6)] &&
    (localRule n 7 [v 4,change (v 8)] && true)))))))) from rfl]
  simp [Bool.and_assoc]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem exhaust (n : ℕ) (h : n = 1 ∨ n = 2) :
    ∀ f : Choice, localRule n 0 [f] →
    ∀ a g, localRule n 1 [change a,g] →
    ∀ b i, localRule n 3 [change b,i] →
    ∀ h, localRule n 2 [a,h] →
    ∀ c, localRule n 4 [b,change c,change h] →
    ∀ d, localRule n 5 [c,change d,change f] →
    ∀ e, localRule n 6 [d,change e,change g] → localRule n 7 [e,change i] →
    n = 2 ∧ ∃ j, ∀ k, row j k = ![a,b,c,d,e,f,g,h,i] k := by
  rcases h with rfl|rfl <;> decide +kernel

theorem exact_cases {n : ℕ} (h : n = 1 ∨ n = 2) (v : Plan) :
    legal n v ↔ n = 2 ∧ ∃ i, v = row i := by
  constructor
  · rw [lookup]
    simp only [Bool.and_eq_true]
    rintro ⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,i⟩
    obtain ⟨r,j,k⟩ := exhaust n h _ a _ _ b _ _ d _ c _ e _ f _ g i
    refine ⟨r,j,funext fun x => ?_⟩
    rw [k x]
    fin_cases x <;> rfl
  rintro ⟨rfl,j,rfl⟩
  exact (checks.1 j).1

theorem counts : Set.ncard {v | legal 1 v} = 0 ∧ Set.ncard {v | legal 2 v} = 6 := by
  have e : {v | legal 1 v} = (∅ : Set Plan) := by
    ext v
    simp [exact_cases (Or.inl rfl : (1 : ℕ) = 1 ∨ 1 = 2)]
  have f : {v | legal 2 v} = Set.range row := by
    ext v
    simp [exact_cases (Or.inr rfl : (2 : ℕ) = 1 ∨ 2 = 2),Set.mem_range,eq_comm]
  have t : Function.Injective row := by
    intro i j a
    by_contra b
    obtain ⟨m,d⟩ := checks.2.1 i j b
    exact d (congrFun a m)
  rw [e,f,Set.ncard_empty,Set.ncard_range_of_injective t]
  simp

def graph : UGraph (Fin 8) (Fin 9) := ⟨inferInstance,fun i => s((edge i).1,(edge i).2)⟩

theorem graph_simple : graph.Simple := by
  have h : (∀ i, (edge i).1 ≠ (edge i).2) ∧ (∀ i j, (edge i).1 = (edge j).1 →
      (edge i).2 = (edge j).2 → i = j) ∧ ∀ i j, (edge i).1 = (edge j).2 → (edge i).2 ≠ (edge j).1 := by
    decide +kernel
  refine ⟨fun i a => h.1 i a,?_⟩
  intro a b q
  rcases Sym2.eq_iff.mp q with p|p
  · exact h.2.1 _ _ p.1 p.2
  exact (h.2.2 _ _ p.1 p.2).elim

theorem complete (i : Fin 6) :
    ∃ v c, graph.TotalColoring 9 v c ∧ (∀ x, (v x).val+1 = label x) ∧
    ∀ j, (c j).val+1 = result i j := by
  have colors : (∀ x, 1 ≤ label x ∧ label x ≤ 9) := by decide +kernel
  let v : Fin 8 → Fin 9 := fun x => ⟨label x - 1,by have := colors x;omega⟩
  let c : Fin 9 → Fin 9 := fun j => ⟨result i j - 1,by have := checks.2.2.1 i j;omega⟩
  have ve (x) : (v x).val+1 = label x := Nat.sub_add_cancel (colors x).1
  have ce (j) : (c j).val+1 = result i j := Nat.sub_add_cancel (by have := checks.2.2.1 i j;omega)
  have mem {j x} (a : graph.Inc j x) : j ∈ ends x := by
    change x ∈ s((edge j).1,(edge j).2) at a
    rw [Sym2.mem_iff] at a
    rcases a with rfl|rfl <;> simp [ends, meet]
  refine ⟨v,c,⟨?_,?_,?_⟩,ve,ce⟩
  · rintro x y ⟨e,q⟩ eq
    have a : label x = label y := by rw [← ve, ← ve y, eq]
    rcases Sym2.eq_iff.mp q with b|b <;> apply input.2.1 e <;> rw [b.1,b.2] <;> first | exact a | exact a.symm
  · rintro e f ⟨n,x,b,d⟩ eq
    have l := (List.nodup_cons.mp (checks.2.2.2 i x)).2
    exact n (List.inj_on_of_nodup_map l (mem b) (mem d) (by rw [← ce, ← ce f, eq]))
  intro e x a eq
  apply (List.nodup_cons.mp (checks.2.2.2 i x)).1
  exact List.mem_map.mpr ⟨e,mem a,by rw [← ce, ← ve, eq]⟩

end Delayed

end Xu.UGraph
