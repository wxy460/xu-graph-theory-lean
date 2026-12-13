import XuGraph.Chapter07.PartDegrees
import XuGraph.Chapter04.IndexedCuts

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace DGraph
variable {D : DGraph V E} {A B C F₀ T S U : Finset V} [Fintype V]

variable [Fintype E] [DecidableEq V] {P : Finset V → Prop}

theorem out_block_sum (s : D.Simple) (A : Finset V) :
    D.outSize A = ∑ x ∈ A, D.outBlock (D.fringe A) x := by
  rw [D.out_fin,crossingCount,card_eq_sum_card_fiberwise (t := A) (f := D.tail)
    (fun _ i => (mem_filter.mp i).2.1)]
  apply sum_congr rfl
  intro x i
  unfold outBlock
  apply card_bij (fun e _ => D.head e)
  · intro e j
    obtain ⟨m,l⟩ := mem_filter.mp j
    have a : D.Arc x (D.head e) := ⟨e,Prod.ext l rfl⟩
    exact mem_filter.mpr ⟨mem_fringe.mpr ⟨(mem_filter.mp m).2.2,x,i,a⟩,a⟩
  · intro e j f k v
    exact s.2 (Prod.ext ((mem_filter.mp j).2.trans (mem_filter.mp k).2.symm) v)
  intro y j
  obtain ⟨w,e,r⟩ := mem_filter.mp j
  have q := (mem_fringe.mp w).1
  exact ⟨e,by simp [tail,head,r,i,q],congrArg Prod.snd r⟩

theorem part_difference (s : D.Simple) (b : OrbitPartition D.Arc P m) (_a : P A)
    (i : x ∈ A) : D.outBlock (D.fringe A) x = D.minDegree - D.outBlock A x := by
  have h := D.outBlock_fringe i
  rw [← out_eq_row s,(transit_min s b.transitive x).1] at h
  omega

theorem part_smaller (s : D.Simple) (b : OrbitPartition D.Arc P m) (a : P A)
    (c : D.Strong) (i : x ∈ A) : D.outBlock A x < D.minDegree := by
  obtain ⟨y,j,e⟩ := part_exits b c a x i
  have k : 0 < D.outBlock (D.fringe A) x :=
    card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_fringe.mpr ⟨j,_,i,e⟩,e⟩⟩
  rw [part_difference s b a i] at k
  omega

theorem part_cut (s : D.Simple) (b : OrbitPartition D.Arc P m) (a : P A) (i : x ∈ A) :
    D.outSize A = A.card * (D.minDegree - D.outBlock A x) ∧
    D.outSize A = ∑ y ∈ D.fringe A, D.inBlock A y := by
  rw [out_block_sum s]
  refine ⟨?_,D.block_sum A (D.fringe A)⟩
  rw [← smul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro y j
  rw [part_difference s b a j,(part_regular b a i A a y j).1]

theorem part_peak (s : D.Simple) (b : OrbitPartition D.Arc P m) (a : P A)
    (c : D.Strong) (i : x ∈ A) :
    ∃ y ∈ D.fringe A, (∀ z ∈ D.fringe A, D.inBlock A z ≤ D.inBlock A y) ∧
      A.card * (D.minDegree - D.outBlock A x) ≤ (D.fringe A).card * D.inBlock A y := by
  obtain ⟨v,j,e⟩ := part_exits b c a x i
  obtain ⟨y,k,h⟩ := exists_max_image (D.fringe A) (D.inBlock A)
    ⟨v,mem_fringe.mpr ⟨j,_,i,e⟩⟩
  obtain ⟨u,w⟩ := part_cut s b a i
  refine ⟨y,k,h,?_⟩
  rw [← u,w,← smul_eq_mul,← sum_const]
  exact sum_le_sum h

theorem part_in_bound (s : D.Simple) (b : OrbitPartition D.Arc P m) (a : P A)
    (i : x ∈ A) (j : y ∈ D.fringe A) : D.inBlock A y ≤ D.minDegree - D.outBlock A x := by
  obtain ⟨B,⟨d,k⟩,_⟩ := b.incidence y
  have n : A ≠ B := fun w => (mem_fringe.mp j).1 (w.symm ▸ k)
  have u := D.inBlock_disjoint (b.disjoint a d n) y
  rw [(part_regular b a i B d y k).2,← in_eq_row s,(transit_min s b.transitive y).2] at u
  omega

theorem part_le_fringe (s : D.Simple) (b : OrbitPartition D.Arc P m) (a : P A)
    (c : D.Strong) : A.card ≤ (D.fringe A).card := by
  obtain ⟨x,i⟩ := b.nonempty a
  obtain ⟨y,j,_,l⟩ := part_peak s b a c i
  exact Nat.le_of_mul_le_mul_right (l.trans (Nat.mul_le_mul_left _ (part_in_bound s b a i j)))
    (Nat.sub_pos_of_lt (part_smaller s b a c i))

end DGraph

end
end Xu
