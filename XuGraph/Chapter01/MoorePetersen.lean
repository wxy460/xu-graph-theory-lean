import XuGraph.Chapter01.MooreArray
import XuGraph.Chapter01.PetersenLine
import XuGraph.Chapter01.GirthFive

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace MooreUnique

variable {V E : Type*} {G : UGraph V E} {x y z a b c : V} {d : ℕ}

variable {W T : Type*} {H : UGraph W T} {f : V → Bool}
  [Fintype V] {k : ℕ}

omit [Fintype V] in
theorem iso_labels {X : Type*} (g : G.Simple) (h : H.Simple)
    (a : X → V) (b : X → W) (i : Function.Bijective a) (j : Function.Bijective b)
    (e : ∀ x y, G.Adj (a x) (a y) ↔ H.Adj (b x) (b y)) : G.Isomorphic H := by
  let u := Equiv.ofBijective a i
  let v := Equiv.ofBijective b j
  apply (UGraph.iso_iff (G := G) (H := H) g.2 h.2).mpr
  refine ⟨u.symm.trans v,?_⟩
  intro x y
  obtain ⟨x,rfl⟩ := u.surjective x
  obtain ⟨y,rfl⟩ := u.surjective y
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  exact e x y

theorem petEdges : (∀ x y : F, petersen.Adj (false,x) (false,y) ↔ Rim x y) ∧
    (∀ x y : F, petersen.Adj (true,x) (true,y) ↔ Across x y) ∧
    (∀ x y : F, petersen.Adj (false,x) (true,y) ↔ x = y) := by
  unfold UGraph.Adj
  decide +kernel

namespace Pair

variable (C : Pair G f k) (i j : Fin k)

def ten : Bool × F → V
  | (false,x) => C.L.point i x
  | (true,x) => C.R.point j (C.M i j x)

theorem ten_injective : Function.Injective (C.ten i j) := by
  rintro ⟨u,x⟩ ⟨v,y⟩ e
  cases u <;> cases v <;> simp only [ten,Prod.mk.injEq,true_and,Bool.false_eq_true,
    Bool.true_eq_false,false_and] at e ⊢
  · exact (C.L.p i).inj C.halves.toLocal e
  · exact C.diff _ _ _ _ e
  · exact C.diff _ _ _ _ e.symm
  exact (C.M i j).injective ((C.R.p j).inj C.halves.toLocal e)

theorem ten_edges (x y : Bool × F) : G.Adj (C.ten i j x) (C.ten i j y) ↔ petersen.Adj x y := by
  obtain ⟨u,x⟩ := x
  obtain ⟨v,y⟩ := y
  cases u <;> cases v <;> simp only [ten]
  · rw [C.L.adjacent _ _ _ _ C.halves,petEdges.1,and_iff_right rfl]
  · rw [C.join,petEdges.2.2,Equiv.apply_eq_iff_eq]
  · rw [show G.Adj (C.R.point _ _) (C.L.point _ _) ↔ G.Adj (C.L.point i y)
        (C.R.point j (C.M i j x)) from ⟨G.adj_symm,G.adj_symm⟩,
      show petersen.Adj (true,x) (false,y) ↔ petersen.Adj (false,y) (true,x) from
        ⟨petersen.adj_symm,petersen.adj_symm⟩,C.join,petEdges.2.2,Equiv.apply_eq_iff_eq]
  rw [C.R.adjacent _ _ _ _ C.halves,petEdges.2.1,and_iff_right rfl,C.swap_left]

end Pair

theorem form_pair (r : Rules G d) (hd : d = 3 ∨ d = 7) :
    ∃ f, Nonempty (Pair G f (d-2)) := by
  obtain ⟨p⟩ := first_pentagon r (by omega)
  exact ⟨p.tint,pair_exists r (p.split r hd) hd⟩

variable [Fintype E] [DecidableEq V]

theorem unique2 (h : G.Moore 2 2) : G.Isomorphic (UGraph.cycleGraph 4) := by
  have r := rules h (by decide)
  obtain ⟨p⟩ := first_pentagon r le_rfl
  have e : ∀ i j : F, (UGraph.cycleGraph 4).Adj i j ↔ Rim i j := by unfold UGraph.Adj; decide +kernel
  refine iso_labels r.simple UGraph.pentagon.1 p.atV id ?_ Function.bijective_id ?_
  swap
  · intro i j
    exact (p.induced r.toLocal i j).trans (e i j).symm
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨p.inj r.toLocal,by rw [r.size];decide⟩

theorem unique3 (h : G.Moore 3 2) : G.Isomorphic petersen := by
  have r := rules h (by decide)
  obtain ⟨f,⟨C⟩⟩ := form_pair r (Or.inl rfl)
  refine iso_labels r.simple Petersen.simple (C.ten 0 0) id ?_ Function.bijective_id (C.ten_edges 0 0)
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨C.ten_injective 0 0,by rw [r.size];decide⟩

end MooreUnique

end
end Xu
