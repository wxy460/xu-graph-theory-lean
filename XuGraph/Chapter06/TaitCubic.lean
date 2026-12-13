import XuGraph.Chapter06.TaitCuts

namespace Xu.UGraph
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {k m : ℕ}
  {x y z : V} {e f : E}

namespace Tait
open Finset

variable [Fintype E] [DecidableEq V] [DecidableEq E]

theorem triple (l : G.Loopless) (c : G.Cubic) (v : V) :
    ∃ a b d, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
      (∀ i, G.Inc i v ↔ i = a ∨ i = b ∨ i = d) ∧
      ∀ A : Finset E, G.degreeOn A v =
        (decide (a ∈ A)).toNat + (decide (b ∈ A)).toNat + (decide (d ∈ A)).toNat := by
  obtain ⟨a,b,d,u,w,t,h⟩ := card_eq_three.mp ((G.incident_card l v).trans (c v))
  refine ⟨a,b,d,u,w,t,fun i => ?_,fun A => ?_⟩
  · simpa [incidentEdges] using (show i ∈ G.incidentEdges v ↔ i ∈ ({a,b,d} : Finset E) by rw [h])
  have q : G.degreeOn A v = ∑ i ∈ G.incidentEdges v, if i ∈ A then 1 else 0 := by
    rw [degreeOn,incidentEdges,sum_filter,← sum_filter_of_ne (s := univ) (p := fun i => i ∈ A)
      (f := fun i => if G.Inc i v then if i ∈ A then 1 else 0 else 0)
      (by intro i _ j;by_contra z;simp [z] at j)]
    rw [show univ.filter (fun i => i ∈ A) = A by ext;simp]
    exact sum_congr rfl fun i mi => by rw [G.mult_inc l,if_pos mi]
  rw [q,h,sum_insert (by simp [u,w]),sum_pair t,← add_assoc]
  by_cases ra : a ∈ A <;> by_cases rb : b ∈ A <;> by_cases rd : d ∈ A <;> simp [ra,rb,rd]

def hue (a b : Bool) : Fin 3 := if !a then 0 else if !b then 1 else 2

theorem pair_check : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    ∀ r : Fin 3, ((decide (i ≠ r)).toNat + (decide (j ≠ r)).toNat +
      (decide (k ≠ r)).toNat) % 2 = 0 := by decide +kernel

theorem bit_check : ∀ i j k p q r : Bool, (i ∨ p) → (j ∨ q) → (k ∨ r) →
    (i.toNat + j.toNat + k.toNat) % 2 = 0 → (p.toNat + q.toNat + r.toNat) % 2 = 0 →
      hue i p ≠ hue j q ∧ hue i p ≠ hue k r ∧ hue j q ≠ hue k r := by decide +kernel

theorem pair_even (l : G.Loopless) (h : G.Cubic) {c : E → Fin 3} (p : G.EdgeColoring 3 c)
    (i : Fin 3) : G.EvenOn (univ.filter fun e => c e ≠ i) := by
  intro x
  obtain ⟨a,b,d,u,w,t,m,s⟩ := triple l h x
  have j := (m a).mpr (Or.inl rfl)
  have k := (m b).mpr (Or.inr (Or.inl rfl))
  have r := (m d).mpr (Or.inr (Or.inr rfl))
  rw [Nat.even_iff,s]
  have dec (e : E) : decide (e ∈ univ.filter fun e => c e ≠ i) = decide (c e ≠ i) := by
    apply Bool.eq_iff_iff.mpr
    simp
  rw [dec,dec,dec]
  exact pair_check _ _ _ (p a b ⟨u,x,j,k⟩) (p a d ⟨w,x,j,r⟩) (p b d ⟨t,x,k,r⟩) i

theorem cover_paints (l : G.Loopless) (h : G.Cubic) {A B : Finset E}
    (a : G.EvenOn A) (b : G.EvenOn B) (m : A ∪ B = univ) :
    G.EdgeColoring 3 (fun i => hue (decide (i ∈ A)) (decide (i ∈ B))) := by
  have t (i : E) : decide (i ∈ A) ∨ decide (i ∈ B) := by
    simp only [decide_eq_true_eq,← mem_union,m,mem_univ]
  rintro e f ⟨d,v,u,w⟩
  obtain ⟨i,j,k,_,_,_,r,s⟩ := triple l h v
  have x := Nat.even_iff.mp (a v)
  have y := Nat.even_iff.mp (b v)
  rw [s] at x y
  obtain ⟨ij,ik,jk⟩ := bit_check _ _ _ _ _ _ (t i) (t j) (t k) x y
  rcases (r e).mp u with rfl|rfl|rfl <;> rcases (r f).mp w with rfl|rfl|rfl <;>
    first | exact ij | exact ik | exact jk | exact ij.symm | exact ik.symm |
      exact jk.symm | exact (d rfl).elim

theorem cubic_cover (l : G.Loopless) (h : G.Cubic) : G.EdgeColorable 3 ↔
    ∃ A B : Finset E, G.EvenOn A ∧ G.EvenOn B ∧ A ∪ B = univ := by
  constructor
  · rintro ⟨c,p⟩
    refine ⟨_,_,pair_even l h p 0,pair_even l h p 1,eq_univ_iff_forall.mpr fun e => ?_⟩
    simp only [mem_union,mem_filter,mem_univ,true_and]
    omega
  rintro ⟨A,B,a,b,m⟩
  exact ⟨_,cover_paints l h a b m⟩

omit [DecidableEq E] in
theorem edge_three (l : G.Loopless) (h : G.Cubic) : G.chiEdge = 3 ↔ G.EdgeColorable 3 := by
  obtain ⟨v⟩ := G.vertices
  obtain ⟨_,p⟩ := G.chiEdge_spec.1
  exact ⟨fun e => chiEdge_le.mp e.le,fun c => le_antisymm (chiEdge_le.mpr c)
    ((h v).symm.trans_le (p.degree l v))⟩

theorem equivalence [Fintype V] (R : G.PlaneGraph) (l : G.Loopless) (h : G.Cubic)
    (b : ∀ e, ¬G.Bridge e) : R.faceChi ≤ 4 ↔ G.chiEdge = 3 := by
  rw [R.face_le,face_cover R b,edge_three l h,cubic_cover l h]

end Tait

end

end Xu.UGraph
