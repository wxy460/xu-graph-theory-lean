import XuGraph.Chapter06.KocholBase

namespace Xu
open Finset ModThree DGraph.Six
open scoped Classical
noncomputable section
namespace Kochol

variable {V E W F : Type} {G : UGraph V E} {D H : DGraph V E}
  {k : ℕ} {x y z : V} {A B S : Finset V}

structure Ports (V : Type) where
  m : V
  a : V
  b : V
  c : V
  d : V

def Ports.count (P : Ports V) (A : Finset V) :=
  bit A P.m + bit A P.a + bit A P.b + (bit A P.c + bit A P.d)

def Thick [Fintype E] [DecidableEq V] (D : DGraph V E) (P : Ports V) :=
  ∀ A : Finset V, A.Nonempty → 5 ≤ D.acrossCount A + P.count A

abbrev Seats (V : Type) := Option (Fin 5 × V)
abbrev Cables (E : Type) := Fin 5 × (E ⊕ Fin 3)

def wheel (D : DGraph V E) (P : Ports V) : DGraph (Seats V) (Cables E) where
  vertices := ⟨none⟩
  ends
    | (i,.inl e) => (some (i,D.tail e),some (i,D.head e))
    | (i,.inr 0) => (some (i,P.m),none)
    | (i,.inr 1) => (some (i,P.a),some (i+1,P.c))
    | (i,.inr 2) => (some (i,P.b),some (i+1,P.d))

def charge (a : Bool) : ℕ := if a then 5 else 0

def pair (a b : Bool) : ℕ := if a && b then 4 else 0

theorem five_bits (f : Fin 5 → Bool) (w : ∃ i, f i = true) :
    5 + ∑ i, pair (f i) (f (i+1)) ≤ ∑ i, charge (f i) := by
  have aux : ∀ a b c d e : Bool, (a || b || c || d || e) = true →
      5 + (pair a b + (pair b c + (pair c d + (pair d e + pair e a)))) ≤
        charge a + (charge b + (charge c + (charge d + charge e))) := by decide
  have z : (f 0 || f 1 || f 2 || f 3 || f 4) = true := by
    obtain ⟨i,a⟩ := w
    fin_cases i <;> simp_all
  simpa [Fin.sum_univ_succ] using aux _ _ _ _ _ z

def hit (A B : Finset V) (x y : V) := if x ∈ A ↔ y ∈ B then 0 else (1:ℕ)

def joinCost (P : Ports V) (A B : Finset V) := bit A P.m + hit A B P.a P.c + hit A B P.b P.d

def live (A : Finset V) : Bool := decide A.Nonempty

theorem join_le (P : Ports V) (A B : Finset V) :
    bit A P.m + bit A P.a + bit A P.b + (bit B P.c + bit B P.d) ≤
      joinCost P A B + pair (live A) (live B) := by
  by_cases a : A.Nonempty
  · by_cases b : B.Nonempty
    · have u (S : Finset V) (x : V) : bit S x ≤ 1 := by unfold bit; split <;> omega
      simp [joinCost,pair,live,a,b]
      have := u A P.a
      have := u A P.b
      have := u B P.c
      have := u B P.d
      omega
    rw [not_nonempty_iff_eq_empty.mp b]
    simp [joinCost,bit,hit,pair,live]
  rw [not_nonempty_iff_eq_empty.mp a]
  simp [joinCost,bit,hit,pair,live]

variable {P : Ports V} [Fintype V] [Fintype E] [DecidableEq V]

def row (U : Finset (Seats V)) (i : Fin 5) : Finset V := univ.filter fun v => some (i,v) ∈ U

@[simp] theorem in_row (U : Finset (Seats V)) (i : Fin 5) (v : V) :
    v ∈ row U i ↔ some (i,v) ∈ U := by simp [row]

theorem wheel_width (D : DGraph V E) (P : Ports V) (U : Finset (Seats V)) (h : none ∉ U) :
    (wheel D P).acrossCount U =
      ∑ i, (D.acrossCount (row U i) + joinCost P (row U i) (row U (i+1))) := by
  rw [across,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_sum_type,across]
  simp [Fin.sum_univ_succ,joinCost,hit,bit,DGraph.tail,DGraph.head,wheel,h,add_assoc]

  congr!

omit [Fintype V] in
theorem wheel_sum (h : Thick D P) (A : Fin 5 → Finset V) (a : ∃ i, (A i).Nonempty) :
    5 ≤ ∑ i, (D.acrossCount (A i) + joinCost P (A i) (A (i+1))) := by
  let f (i : Fin 5) := live (A i)
  have w := five_bits f (by obtain ⟨i,m⟩ := a; exact ⟨i,by simp [f,live,m]⟩)
  have jt := fun i : Fin 5 => join_le P (A i) (A (i+1))
  have c (i : Fin 5) : charge (f i) ≤ D.acrossCount (A i) + P.count (A i) := by
    by_cases e : (A i).Nonempty
    · simpa [charge,f,live,e] using h (A i) e
    simp [charge,f,live,e]
  have d := le_trans w (sum_le_sum (s := univ) (fun i _ => c i))
  have l := sum_le_sum (s := univ) (fun i _ => jt i)
  have q : ∑ i : Fin 5, (bit (A (i+1)) P.c + bit (A (i+1)) P.d) =
      ∑ i, (bit (A i) P.c + bit (A i) P.d) :=
    Equiv.sum_comp (Equiv.addRight (1:Fin 5)) fun i => bit (A i) P.c + bit (A i) P.d
  rw [sum_add_distrib, sum_add_distrib,q] at l
  simp only [Ports.count,sum_add_distrib,f] at d l ⊢
  omega

theorem wheel_five (h : Thick D P) : (wheel D P).underlying.KEdgeConnected 5 := by
  letI := D.vertices
  rw [cut_iff]
  have cut (U : Finset (Seats V)) (a : U.Nonempty) (b : none ∉ U) :
      5 ≤ (wheel D P).acrossCount U := by
    rw [wheel_width _ _ _ b]
    apply wheel_sum h
    obtain ⟨(_|⟨i,x⟩),m⟩ := a
    · contradiction
    exact ⟨i,x,(in_row _ _ _).mpr m⟩
  intro U a b
  by_cases t : none ∈ U
  · rw [← across_compl]
    exact cut _ (by simpa [Finset.nonempty_iff_ne_empty] using b) (by simp [t])
  exact cut _ a t

end Kochol

end
end Xu
