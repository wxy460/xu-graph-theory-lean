import XuGraph.Chapter02.Computation.SteinerFormat
import XuGraph.Chapter02.Computation.HamiltonCheck

namespace Xu.Complexity.Stack

open Function Polynomial
variable {A B : Type} {Γ : Context A} {Δ : Context B} {f g : A → Word}
  {s : Store} {i j k n m : ℕ} {b : Bool}
variable {u v : A → ℕ} {p : Polynomial ℕ} {r : B → A}
open scoped Classical
noncomputable section
variable {P Q : A → Prop}

def TreeOrder (n k : ℕ) (x z : Word) (p : ℕ → ℕ) :=
  (∀ i < k+1, p i < n) ∧ z[p 0]? = some true ∧
  (∀ v < n, z[v]? = some true → ∃ i < k+1, p i = v) ∧
  ∀ i < k+1, 0 < i → ∃ j < i, p j = p i ∨ cell x n (p j) (p i)

theorem TreeOrder.agree {x z : Word} {p q : ℕ → ℕ}
    (h : TreeOrder n k x z p) (e : ∀ i < k+1, q i = p i) : TreeOrder n k x z q := by
  obtain ⟨a,b,c,d⟩ := h
  refine ⟨fun i hi => (e i hi).trans_lt (a i hi),by rw [e 0 (by omega)];exact b,?_,?_⟩
  · intro v hv t
    obtain ⟨i,hi,u⟩ := c v hv t
    exact ⟨i,hi,(e i hi).trans u⟩
  intro i hi r
  obtain ⟨j,hj,u⟩ := d i hi r
  exact ⟨j,hj,by rw [e j (by omega),e i hi];exact u⟩

theorem tree_order_iff (G : UGraph (Fin n) (Fin m)) (S : Set (Fin n)) (k : ℕ) :
    (∃ p, TreeOrder n k (encodeGraph G) (flags S) p) ↔ SmallConnection G S k := by
  constructor
  · rintro ⟨p,a,b,c,d⟩
    let t (i : ℕ) : Fin n :=
      if h : i < k+1 then ⟨p i,a i h⟩ else ⟨p 0,a 0 (Nat.succ_pos _)⟩
    have e (i) (hi : i < k+1) : (t i).val = p i := by simp only [t,dif_pos hi]
    have u : t 0 ∈ S := (flag_iff _).mp (by rw [e 0 (Nat.succ_pos _)];exact b)
    have parents : Parents G.Adj t k := by
      intro i hi h
      obtain ⟨j,hj,r⟩ := d i (by omega) h
      refine ⟨j,hj,?_⟩
      rw [← e i (by omega),← e j (by omega),graph_cell] at r
      exact r.imp_left Fin.ext
    obtain ⟨F,h,s,r⟩ := parents.forest
    refine connection_of_steiner (F := F) ⟨h,t 0,u,fun v z => r v (z.imp_left ?_)⟩ s
    intro hv
    obtain ⟨i,hi,j⟩ := c v.val v.isLt ((flag_iff _).mpr hv)
    exact ⟨i,by omega,Fin.ext ((e i hi).trans j)⟩
  rintro ⟨⟨x,hx⟩,U,sub,h,w⟩
  obtain ⟨t,a,p,q⟩ := enumerate_all h (sub hx) w
  refine ⟨fun i => (t i).val,fun _ _ => Fin.isLt _,(flag_iff _).mpr (a.symm ▸ hx),?_,?_⟩
  · intro v hv r
    obtain ⟨i,hi,e⟩ := q (sub ((flag_iff ⟨v,hv⟩).mp r))
    exact ⟨i,by omega,congrArg Fin.val e⟩
  intro i hi pos
  obtain ⟨j,hj,b⟩ := p i (by omega) pos
  exact ⟨j,hj,b.imp (congrArg Fin.val) (graph_cell G _ _).mpr⟩

theorem tree_matrix {x z : Word} {p : ℕ → ℕ} (h : TreeOrder n k x z p)
    (a : (k+1)*n ≤ m) :
    ∃ y : Word, y.length = m ∧ TreeOrder n k x z (chosen (y.take ((k+1)*n)) n) := by
  let y := grid (k+1) n (fun i j => j = p i)
  have l : y.length = (k+1)*n := grid_length ..
  refine ⟨pad y m,pad_length (l.trans_le a),h.agree ?_⟩
  intro i hi
  rw [← l,take_pad]
  exact pick_spec (h.1 i hi) fun _ hj => grid_cell (R := fun u v => v = p u) hi hj

theorem tree_algorithm {x z y : A → Word} (a : Num Γ u) (b : Num Γ v)
    (w : Calc Γ x) (c : Calc Γ z) (d : Calc Γ y) :
    Test Γ (fun l => TreeOrder (u l) (v l) (x l) (z l) (chosen (y l) (u l))) := by
  refine Test.and ?_ ((c.bitAt (d.chosenAt a (.const 0))).and (Test.and ?_ ?_))
  · apply b.succ.ball (R := fun l i => chosen (y l) (u l) i < u l)
    intro B Δ r e i hi _
    exact ((d.up e).chosenAt (a.up e) hi).lt (a.up e)
  · apply a.ball (R := fun l j => (z l)[j]? = some true →
      ∃ i < v l+1, chosen (y l) (u l) i = j)
    intro B Δ r e j hj _
    apply ((c.up e).bitAt hj).imp
    apply (b.succ.up e).bex (R := fun l i => chosen (y (r l)) (u (r l)) i = j l)
    intro C Λ t l i hi _
    exact ((d.up (e.trans l)).chosenAt (a.up (e.trans l)) hi).equal (hj.up l)
  apply b.succ.ball (R := fun l i =>
    let p := chosen (y l) (u l)
    0 < i → ∃ j < i, p j = p i ∨ cell (x l) (u l) (p j) (p i))
  intro B Δ r e i hi _
  apply hi.nonzero.imp
  apply hi.bex (R := fun l j =>
    let p := chosen (y (r l)) (u (r l))
    p j = p (i l) ∨ cell (x (r l)) (u (r l)) (p j) (p (i l)))
  intro C Λ t l j hj _
  have f := e.trans l
  have v₁ := (d.up f).chosenAt (a.up f) hj
  have v₂ := (d.up f).chosenAt (a.up f) (hi.up l)
  exact (v₁.equal v₂).or ((w.up f).cellAt (a.up f) v₁ v₂)


end

end Xu.Complexity.Stack
