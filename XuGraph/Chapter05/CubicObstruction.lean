import XuGraph.Chapter05.RegularMatching
import XuGraph.Chapter05.MatchingDegree
import XuGraph.Chapter01.LineObstructions
import XuGraph.Chapter01.Tournaments

namespace Xu.OddObstruction
open Set
open scoped Classical
noncomputable section

abbrev Place (j : ℕ) := Option (Fin (j+1) × Bool)
abbrev Vertex (j : ℕ) := Option (Fin (2*j+1) × Place j)
variable {j : ℕ}

def inside : Place j → Place j → Prop
  | none, none => False
  | none, some (i,_) | some (i,_), none => i ≠ 0
  | some (i,b), some (k,c) => i ≠ k ∨ i = 0 ∧ b ≠ c

def link : Vertex j → Vertex j → Prop
  | none, none => False
  | none, some (_,v) | some (_,v), none => v = none
  | some (a,v), some (b,w) => a = b ∧ inside v w

def skeleton (j : ℕ) : SimpleGraph (Vertex j) where
  Adj := link
  symm := by
    rintro (_|⟨a,_|⟨i,b⟩⟩) (_|⟨c,_|⟨k,d⟩⟩) <;> simp [link,inside] <;> grind
  loopless := ⟨by rintro (_|⟨a,_|⟨i,b⟩⟩) <;> simp [link,inside]⟩

def G (j : ℕ) := UGraph.asGraph (skeleton j)
theorem simple (j : ℕ) : (G j).Simple := UGraph.asGraph_simple _
theorem adj (x y : Vertex j) : (G j).Adj x y ↔ link x y := UGraph.asGraph_adj _ _ _

def atArm (a : Fin (2*j+1)) (v : Place j) : Vertex j := some (a,v)
def arm (a : Fin (2*j+1)) := range (atArm a)
def others (a : Fin (2*j+1)) (i : Fin (j+1)) : Set (Vertex j) :=
  (fun p => atArm a (some p)) '' ((univ \ {i}) ×ˢ (univ : Set Bool))

theorem count (a : Fin (2*j+1)) (i : Fin (j+1)) : (others a i).ncard = 2*j := by
  have h : Function.Injective (fun p => atArm a (some p)) := by
    intro p q e
    simpa [atArm] using e
  rw [others,h.injOn.ncard_image,ncard_prod,ncard_diff (subset_univ _)]
  simp [Nat.card_eq_fintype_card,mul_comm]

theorem regular (j : ℕ) : (G j).Regular (2*j+1) := by
  intro x
  rw [← UGraph.adjacent_count (simple j)]
  cases x with
  | none =>
    have t : {y | (G j).Adj none y} = range (fun a => atArm (j := j) a none) := by
      ext y
      rcases y with _|⟨a,v⟩ <;> simp [adj,link,atArm,eq_comm]
    rw [t,ncard_range_of_injective (by intro a b e;simpa [atArm] using e)]
    simp
  | some p =>
    obtain ⟨a,v⟩ := p
    cases v with
    | none =>
      have t : {y | (G j).Adj (some (a,none)) y} = insert none (others a 0) := by
        ext y
        rcases y with _|⟨b,_|⟨i,c⟩⟩ <;> simp [adj,link,inside,others,atArm,and_comm]
      rw [t,ncard_insert_of_notMem (by simp [others,atArm]),count]
    | some p =>
      obtain ⟨i,b⟩ := p
      let z := if i = 0 then atArm a (some (i,!b)) else atArm a none
      have t : {y | (G j).Adj (some (a,some (i,b))) y} = insert z (others a i) := by
        ext y
        rcases y with _|⟨c,_|⟨k,d⟩⟩ <;> by_cases h : i = 0 <;>
          simp [adj,link,inside,others,z,h,atArm] <;> first | grind | (cases b <;> cases d <;> simp <;> grind)
      rw [t,ncard_insert_of_notMem (by unfold z;split <;> simp [others,atArm]),count]

theorem component (h : 0 < j) (a : Fin (2*j+1)) :
    arm a ∈ (G j).oddParts {none} := by
  have m (v : Place j) : atArm a v ∈ arm a := mem_range_self v
  refine ⟨⟨⟨_,m none⟩,?_,?_,?_⟩,?_⟩
  · rintro _ ⟨v,rfl⟩
    simp [atArm]
  · intro P st
    let i : Fin (j+1) := ⟨1,by omega⟩
    have n : i ≠ 0 := by simp [i,Fin.ext_iff]
    have go (v : Place j) : P (atArm a none) ↔ P (atArm a v) := by
      rcases v with _|⟨k,b⟩
      · exact Iff.rfl
      by_cases e : k = 0
      · refine (st _ (m none) _ (m (some (i,true))) ((adj _ _).mpr ⟨rfl,n⟩)).trans ?_
        exact st _ (m _) _ (m _) ((adj _ _).mpr ⟨rfl,Or.inl (e.symm ▸ n)⟩)
      exact st _ (m none) _ (m _) ((adj _ _).mpr ⟨rfl,e⟩)
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ g
    exact (go v).mp ((go u).mpr g)
  · rintro _ ⟨v,rfl⟩ (_|⟨b,w⟩) k r
    · exact False.elim (k rfl)
    have e : a = b := ((adj _ _).mp r).1
    exact e ▸ m w
  rw [arm,ncard_range_of_injective (by intro x y e;simpa [atArm] using e)]
  simp only [Nat.card_eq_fintype_card,Place,Fintype.card_option,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool]
  exact ⟨j+1,by omega⟩

theorem odd (h : 0 < j) : (G j).oddCount {none} = 2*j+1 := by
  have r : (G j).oddParts {none} = range (arm (j := j)) := by
    refine Subset.antisymm ?_ (range_subset_iff.mpr (component h))
    intro C c
    obtain ⟨_|⟨a,v⟩,m⟩ := c.1.ne
    · exact False.elim (c.1.outside _ m rfl)
    exact ⟨a,(component h a).1.same c.1 ⟨v,rfl⟩ m⟩
  have k : Function.Injective (arm (j := j)) := by
    intro a b e
    have u : atArm a none ∈ arm b := e ▸ mem_range_self _
    obtain ⟨v,l⟩ := u
    exact (Prod.mk.inj (Option.some.inj l)).1.symm
  rw [UGraph.odd_count_eq,r,ncard_range_of_injective k]
  simp

theorem no_matching (h : 0 < j) : ¬ ∃ M, (G j).PerfectMatching M := by
  intro p
  have t := (UGraph.tutte (simple j).1).mp p {none}
  rw [odd h,ncard_singleton] at t
  omega

theorem obstruction (k : ℕ) (h : 2 ≤ k) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq V) (H : UGraph V E),
      H.Simple ∧ H.Regular k ∧ ¬ ∃ M, H.PerfectMatching M := by
  rcases Nat.even_or_odd k with ⟨j,rfl⟩|⟨j,rfl⟩
  · let C := (⊤ : SimpleGraph (Fin (j+j+1)))
    let H := UGraph.asGraph C
    have f : H.Complete := ⟨UGraph.asGraph_simple C,
      fun x y d => (UGraph.asGraph_adj _ x y).mpr d⟩
    refine ⟨_,_,inferInstance,inferInstance,inferInstance,H,f.1,fun x => ?_,?_⟩
    · rw [H.complete_degree f,UGraph.order,Fintype.card_fin,Nat.add_sub_cancel]
    rintro ⟨M,m⟩
    obtain ⟨r,z⟩ := m.even
    simp only [Nat.card_fin] at z
    omega
  exact ⟨_,_,inferInstance,inferInstance,inferInstance,G j,simple j,regular j,
    no_matching (by omega)⟩

end
end Xu.OddObstruction

namespace Xu.Figure55
open OddObstruction
open scoped Classical

theorem example_graph : (G 1).Simple ∧ (G 1).order = 16 ∧ (G 1).Cubic ∧
    (G 1).oddCount {none} = 3 ∧ ¬ ∃ M, (G 1).PerfectMatching M :=
  ⟨simple 1,by simp [UGraph.order,Vertex,Place],regular 1,odd (by decide),no_matching (by decide)⟩

def index : Vertex 1 → ℕ
  | none => 0
  | some (a,none) => 1+5*a.val
  | some (a,some (i,b)) => 2+5*a.val+2*i.val+b.toNat

def edges := (List.range 3).flatMap fun a =>
  let x := 1+5*a
  [(0,x),(x,x+3),(x,x+4),(x+1,x+2),(x+1,x+3),(x+1,x+4),(x+2,x+3),(x+2,x+4)]

instance (a b : Vertex 1) : Decidable (link a b) := by
  rcases a with _|⟨a,_|⟨i,t⟩⟩ <;> rcases b with _|⟨c,_|⟨k,d⟩⟩ <;>
    dsimp only [link,inside] <;> infer_instance

theorem drawing (x y : Vertex 1) :
    (G 1).Adj x y ↔ (index x,index y) ∈ edges ∨ (index y,index x) ∈ edges := by
  rw [adj]
  revert x y
  decide +kernel

end Xu.Figure55
