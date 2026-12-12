import Mathlib.Data.List.FinRange
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Find

namespace Xu
open Finset SimpleGraph
variable {k l a b n : ℕ}

def RamseyBound (k l n : ℕ) : Prop :=
  0 < n ∧ ∀ {V : Type} (G : SimpleGraph V) (S : Finset V),
    G.CliqueFreeOn S k → Gᶜ.CliqueFreeOn S l → #S < n

theorem RamseyBound.symm (h : RamseyBound k l n) : RamseyBound l k n := by
  refine ⟨h.1, fun G S hk hl => h.2 Gᶜ S hl ?_⟩
  rwa [compl_compl]

theorem ramsey_one_bound (l : ℕ) : RamseyBound 1 l 1 := by
  refine ⟨by decide, ?_⟩
  intro V G S h _
  by_contra! e
  obtain ⟨x,hx⟩ := card_pos.mp e
  have no := h.subset G (Set.singleton_subset_iff.mpr (show x ∈ (S : Set V) from hx))
  exact (by decide : ¬1 < 1) ((cliqueFreeOn_singleton G).mp no)

theorem ramsey_zero_bound (l : ℕ) : RamseyBound 0 l 1 := by
  refine ⟨by decide, ?_⟩
  intro V G S h _
  exact (h (t := ∅) (by simp) ⟨by simp, rfl⟩).elim

section
variable {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V)
    [DecidableRel G.Adj]

def adjacentIn := S.filter (G.Adj x)

theorem shorter (hx : x ∈ S) (hk : G.CliqueFreeOn S (k+1)) (hl : Gᶜ.CliqueFreeOn S l)
    (ha : RamseyBound k l a) : #(adjacentIn G S x) < a := by
  have sub : ↑(adjacentIn G S x) ⊆ (S : Set V) ∩ G.neighborSet x :=
    fun _ hy => mem_filter.mp hy
  exact ha.2 G _ ((hk.of_succ G hx).subset G sub) (hl.subset Gᶜ (sub.trans Set.inter_subset_left))

theorem split_count [DecidableEq V] (hx : x ∈ S) :
    #(adjacentIn G S x) + #(adjacentIn Gᶜ S x) + 1 = #S := by
  have dis : Disjoint (adjacentIn G S x) (adjacentIn Gᶜ S x) :=
    Finset.disjoint_left.mpr fun _ hv hw => (mem_filter.mp hw).2.2 (mem_filter.mp hv).2
  have eq : adjacentIn G S x ∪ adjacentIn Gᶜ S x = S.erase x := by
    ext y
    simp only [adjacentIn, mem_union, mem_filter, compl_adj, mem_erase]
    constructor
    · rintro (⟨h,a⟩ | ⟨h,n,_⟩)
      · exact ⟨a.ne.symm,h⟩
      · exact ⟨n.symm,h⟩
    · rintro ⟨ne,h⟩
      by_cases a : G.Adj x y
      · exact Or.inl ⟨h,a⟩
      · exact Or.inr ⟨h,ne.symm,a⟩
  rw [← card_union_of_disjoint dis,eq,card_erase_add_one hx]

theorem both_bounds [DecidableEq V] (hx : x ∈ S) (hk : G.CliqueFreeOn S (k+1))
    (hl : Gᶜ.CliqueFreeOn S (l+1)) (ha : RamseyBound k (l+1) a)
    (hb : RamseyBound (k+1) l b) :
    #(adjacentIn G S x) < a ∧ #(adjacentIn Gᶜ S x) < b := by
  exact ⟨shorter G S x hx hk hl ha, shorter Gᶜ S x hx hl (by rwa [compl_compl]) hb.symm⟩

theorem even_sum_adjacent : Even (∑ x ∈ S, #(adjacentIn G S x)) := by
  classical
  let H := G.induce (S : Set V)
  have deg (x : S) : H.degree x = #(adjacentIn G S x) := by
    rw [← card_neighborFinset_eq_degree]
    refine card_bij (fun y _ => y.val) ?_ ?_ ?_
    · intro y hy
      exact mem_filter.mpr ⟨y.property, (H.mem_neighborFinset _ _).mp hy⟩
    · exact fun _ _ _ _ => Subtype.ext
    · intro y hy
      obtain ⟨hy,a⟩ := mem_filter.mp hy
      exact ⟨⟨y,hy⟩,(H.mem_neighborFinset _ _).mpr a,rfl⟩
  rw [sum_subtype S (p := fun x => x ∈ S) (fun _ => Iff.rfl)]
  simp_rw [← deg]
  rw [sum_degrees_eq_twice_card_edges]
  exact even_two_mul _
end

theorem ramsey_add_bound (ha : RamseyBound k (l+1) a) (hb : RamseyBound (k+1) l b) :
    RamseyBound (k+1) (l+1) (a+b) := by
  classical
  have := ha.1
  refine ⟨by omega, ?_⟩
  intro V G S hk hl
  by_cases hs : S.Nonempty
  · obtain ⟨x,hx⟩ := hs
    obtain ⟨u,v⟩ := both_bounds G S x hx hk hl ha hb
    have := split_count G S x hx
    omega
  rw [not_nonempty_iff_eq_empty.mp hs, card_empty]
  omega

theorem ramsey_exists (k l : ℕ) : ∃ n, RamseyBound k l n := by
  induction k generalizing l with
  | zero => exact ⟨1,ramsey_zero_bound l⟩
  | succ k ih =>
    induction l with
    | zero => exact ⟨1,(ramsey_zero_bound _).symm⟩
    | succ l ihl =>
      obtain ⟨a,ha⟩ := ih (l+1)
      obtain ⟨b,hb⟩ := ihl
      exact ⟨_,ramsey_add_bound ha hb⟩

open scoped Classical in
noncomputable def ramsey (k l : ℕ) := Nat.find (ramsey_exists k l)

theorem ramsey_spec (k l : ℕ) : RamseyBound k l (ramsey k l) := by
  classical
  exact Nat.find_spec (ramsey_exists k l)

theorem ramsey_le (h : RamseyBound k l n) : ramsey k l ≤ n := by
  classical
  exact Nat.find_min' (ramsey_exists k l) h

theorem ramsey_symm (k l : ℕ) : ramsey k l = ramsey l k :=
  le_antisymm (ramsey_le (ramsey_spec l k).symm) (ramsey_le (ramsey_spec k l).symm)

theorem ramsey_one (l : ℕ) : ramsey 1 l = 1 :=
  le_antisymm (ramsey_le (ramsey_one_bound l)) (ramsey_spec 1 l).1

theorem ramsey_add (k l : ℕ) :
    ramsey (k+1) (l+1) ≤ ramsey k (l+1) + ramsey (k+1) l :=
  ramsey_le (ramsey_add_bound (ramsey_spec _ _) (ramsey_spec _ _))

theorem ramsey_strict (k l : ℕ) (ha : Even (ramsey k (l+1))) (hb : Even (ramsey (k+1) l)) :
    ramsey (k+1) (l+1) < ramsey k (l+1) + ramsey (k+1) l := by
  classical
  let a := ramsey k (l+1)
  let b := ramsey (k+1) l
  have pa : RamseyBound k (l+1) a := ramsey_spec _ _
  have pb : RamseyBound (k+1) l b := ramsey_spec _ _
  have ua := pa.1
  have ub := pb.1
  have bound : RamseyBound (k+1) (l+1) (a+b-1) := by
    refine ⟨by omega, ?_⟩
    intro V G S hk hl
    have le := (ramsey_add_bound pa pb).2 G S hk hl
    by_contra! big
    have deg (x : V) (hx : x ∈ S) : #(adjacentIn G S x) = a - 1 := by
      obtain ⟨u,v⟩ := both_bounds G S x hx hk hl pa pb
      have := split_count G S x hx
      omega
    have even := even_sum_adjacent G S
    rw [sum_congr rfl deg, sum_const, smul_eq_mul, Nat.even_mul] at even
    change Even a at ha
    change Even b at hb
    simp only [Nat.even_iff] at even ha hb
    omega
  exact (ramsey_le bound).trans_lt (Nat.sub_lt (by omega) one_pos)

theorem ramsey_two (k : ℕ) (hk : 0 < k) : ramsey 2 k = k := by
  have low : k ≤ ramsey 2 k := by
    let G : SimpleGraph (Fin (k-1)) := ⊥
    have a : G.CliqueFreeOn ↑(univ : Finset (Fin (k-1))) 2 := by
      rw [cliqueFreeOn_two]
      intro _ _ _ _ _ h
      exact h
    have b : Gᶜ.CliqueFreeOn ↑(univ : Finset (Fin (k-1))) k := by
      apply cliqueFreeOn_of_card_lt
      simp
      omega
    have := (ramsey_spec 2 k).2 G _ a b
    rw [Finset.card_fin] at this
    omega
  refine le_antisymm ?_ low
  clear low
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : k = 0
    · subst k; rw [ramsey_symm,ramsey_one]
    have a := ramsey_add 1 k
    rw [ramsey_one] at a
    change ramsey 2 (k+1) ≤ 1 + ramsey 2 k at a
    have := ih (by omega)
    omega

namespace Ramsey
variable {m : ℕ}

def avoid (p : Fin m → Fin m → Bool) : ℕ → List (Fin m) → Bool
  | 0, _ => false
  | r+1, vs => vs.all fun x => avoid p r (vs.filter fun y => decide (x < y) && p x y)

theorem avoid_sound (G : SimpleGraph (Fin m)) (p : Fin m → Fin m → Bool)
    (valid : ∀ x y, G.Adj x y → p x y) (r : ℕ) (vs : List (Fin m))
    (ok : avoid p r vs) : G.CliqueFreeOn {v | v ∈ vs} r := by
  induction r generalizing vs with
  | zero => simp [avoid] at ok
  | succ r ih =>
    intro S sub clique
    have pos : S.Nonempty := by rw [← card_pos,clique.card_eq]; omega
    let x := S.min' pos
    have hx : x ∈ S := min'_mem S pos
    have step := List.all_eq_true.mp ok x (sub hx)
    apply ih _ step (t := S.erase x)
    · intro y hy
      obtain ⟨ne,mem⟩ := mem_erase.mp hy
      have lt : x < y := lt_of_le_of_ne (min'_le S y mem) (Ne.symm ne)
      exact List.mem_filter.mpr ⟨sub mem, (by rw [Bool.and_eq_true]; exact
        ⟨decide_eq_true lt, valid x y (clique.1 hx mem lt.ne)⟩)⟩
    · exact ⟨clique.1.subset (coe_subset.mpr (erase_subset _ _)),
        by rw [card_erase_of_mem hx,clique.2]; omega⟩

def step (steps : List ℕ) (x y : Fin m) : Bool :=
  steps.contains ((x.val + m - y.val) % m) || steps.contains ((y.val + m - x.val) % m)

def cyclic (m : ℕ) (steps : List ℕ) : SimpleGraph (Fin m) where
  Adj x y := x ≠ y ∧ step steps x y
  symm := by
    intro x y h
    exact ⟨h.1.symm, by rw [step, Bool.or_comm]; exact h.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def certificate (m k l : ℕ) (steps : List ℕ) : Bool :=
  avoid (step steps) k (List.finRange m) &&
  avoid (fun x y => !(step steps x y)) l (List.finRange m)

theorem lower (m k l : ℕ) (steps : List ℕ) (h : certificate m k l steps) :
    m < ramsey k l := by
  rw [certificate, Bool.and_eq_true] at h
  obtain ⟨a,b⟩ := h
  let G := cyclic m steps
  have first := avoid_sound G (step steps) (fun _ _ e => e.2) k _ a
  have second := avoid_sound Gᶜ (fun x y => !(step steps x y)) (by
    intro x y he
    have ne := (G.compl_adj x y).mp he
    simp only [Bool.not_eq_true']
    cases eq : step steps x y
    · rfl
    · exact (ne.2 ⟨ne.1,eq⟩).elim) l _ b
  have hu : {x | x ∈ List.finRange m} = ↑(univ : Finset (Fin m)) := by ext; simp
  rw [hu] at first second
  simpa using (ramsey_spec k l).2 G _ first second

structure Witness (k l : ℕ) where
  order : ℕ
  steps : List ℕ
  valid : certificate order k l steps

theorem Witness.bound (w : Witness k l) : w.order < ramsey k l :=
  lower _ _ _ _ w.valid

end Ramsey

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def Ramsey.witness33 : Ramsey.Witness 3 3 := ⟨5, [1], by decide +kernel⟩

theorem ramsey_33 : ramsey 3 3 = 6 := by
  have hi : ramsey 3 3 ≤ ramsey 2 3 + ramsey 3 2 := ramsey_add 2 2
  rw [ramsey_symm 3 2, ramsey_two 3 (by decide)] at hi
  have lo : 5 < ramsey 3 3 := Ramsey.witness33.bound
  omega

def Ramsey.witness34 : Ramsey.Witness 3 4 := ⟨8, [1,4], by decide +kernel⟩

theorem ramsey_34 : ramsey 3 4 = 9 := by
  have hi : ramsey 3 4 < ramsey 2 4 + ramsey 3 3 :=
    ramsey_strict 2 3 (by rw [ramsey_two _ (by decide)]; decide) (by rw [ramsey_33]; decide)
  rw [ramsey_33,ramsey_two 4 (by decide)] at hi
  have lo : 8 < ramsey 3 4 := Ramsey.witness34.bound
  omega

def Ramsey.witness35 : Ramsey.Witness 3 5 := ⟨13, [1,5], by decide +kernel⟩

theorem ramsey_35 : ramsey 3 5 = 14 := by
  have hi : ramsey 3 5 ≤ ramsey 2 5 + ramsey 3 4 := ramsey_add 2 4
  rw [ramsey_34,ramsey_two 5 (by decide)] at hi
  have lo : 13 < ramsey 3 5 := Ramsey.witness35.bound
  omega

def Ramsey.witness44 : Ramsey.Witness 4 4 := ⟨17, [1,2,4,8], by decide +kernel⟩

theorem ramsey_44 : ramsey 4 4 = 18 := by
  have hi : ramsey 4 4 ≤ ramsey 3 4 + ramsey 4 3 := ramsey_add 3 3
  rw [ramsey_symm 4 3,ramsey_34] at hi
  have lo : 17 < ramsey 4 4 := Ramsey.witness44.bound
  omega

end Xu
