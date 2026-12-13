import XuGraph.Chapter06.Chromatic
import XuGraph.Chapter03.FaryCollapse
import XuGraph.Chapter03.ChartrandHarary
import XuGraph.Chapter01.EvenCycles
import Mathlib.Data.Fintype.CardEmbedding

namespace Xu.UGraph
noncomputable section
open scoped Classical
variable {V E F : Type*} {G : UGraph V E} {H : UGraph V F} {k : ℕ} {e : E} {x y : V}

abbrev Paintings (G : UGraph V E) (k : ℕ) := {c // G.Proper k c}

def colorCount (G : UGraph V E) (k : ℕ) := Nat.card (G.Paintings k)

theorem colorCount_pos [Finite V] :
    0 < G.colorCount k ↔ G.Colorable k := by
  rw [colorCount,Nat.card_pos_iff]
  exact ⟨fun ⟨⟨c⟩,_⟩ => ⟨c.val,c.property⟩,fun ⟨c,p⟩ => ⟨⟨⟨c,p⟩⟩,inferInstance⟩⟩

theorem Loopless.colorCount_pos [Finite V] (l : G.Loopless) :
    0 < G.colorCount k ↔ G.chi ≤ k := UGraph.colorCount_pos.trans l.chi_le.symm

theorem colorCount_zero [Finite V] (G : UGraph V E) : G.colorCount 0 = 0 :=
  Nat.eq_zero_of_not_pos fun u => Nat.lt_irrefl _ (Colorable.positive (colorCount_pos.mp u))

theorem colorCount_edgeless [Fintype V] (h : G.Edgeless) (k : ℕ) :
    G.colorCount k = k ^ G.order := by
  have a : ∀ c, G.Proper k c := by
    rintro c x y ⟨i,_⟩
    exact (h.false i).elim
  rw [colorCount,Nat.card_congr (Equiv.subtypeUnivEquiv a),
    Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin]
  rfl

theorem Complete.colorCount [Fintype V] (h : G.Complete) (k : ℕ) :
    G.colorCount k = k.descFactorial G.order := by
  let e : G.Paintings k ≃ (V ↪ Fin k) :=
    { toFun := fun c => ⟨c.val,fun {x y} t => by_contra fun n =>
        c.property x y (h.2 x y n) t⟩
      invFun := fun f => ⟨f,fun _ _ a => f.injective.ne (distinct_adj h.1 a)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [UGraph.colorCount,Nat.card_congr e,Nat.card_eq_fintype_card,
    Fintype.card_embedding_eq,Fintype.card_fin]
  rfl

theorem colorCount_congr (h : ∀ u v, G.Adj u v ↔ H.Adj u v) (k : ℕ) :
    G.colorCount k = H.colorCount k := by
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight fun c => by simp only [Proper,h]

theorem Loopless.count_core (l : G.Loopless) (k : ℕ) :
    G.simpleCore.colorCount k = G.colorCount k :=
  colorCount_congr (fun x y => (G.simpleCore_adj x y).trans
    ⟨And.left,fun a => ⟨a,l.ne a⟩⟩) k

theorem Proper.delete_edge {c : V → Fin k} (p : G.Proper k c) (e : E) :
    (G.deletedEdge e).Proper k c :=
  fun _ _ ⟨i,h⟩ => p _ _ ⟨i.val,h⟩

theorem proper_erase_iff (h : G.ends e = s(x,y)) (c : V → Fin k) :
    G.Proper k c ↔ (G.deletedEdge e).Proper k c ∧ c x ≠ c y := by
  refine ⟨fun p => ⟨p.delete_edge e,p x y ⟨e,h⟩⟩,?_⟩
  rintro ⟨d,n⟩ a b ⟨i,t⟩
  by_cases m : i = e
  · subst i
    rcases Sym2.eq_iff.mp (h.symm.trans t) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact n
    exact n.symm
  exact d a b ⟨⟨i,m⟩,t⟩

def distinctPaintings (h : G.ends e = s(x,y)) (k : ℕ) :
    {c : (G.deletedEdge e).Paintings k // c.val x ≠ c.val y} ≃ G.Paintings k :=
  (Equiv.subtypeSubtypeEquivSubtypeInter _ (fun c => c x ≠ c y)).trans
    (Equiv.subtypeEquivRight fun c => (proper_erase_iff h c).symm)

theorem identify_color (n : x ≠ y) {c : V → Fin k} (p : c x = c y) (u : V) :
    c (identifyEnds n u).val = c u := by
  by_cases a : u = y
  · simp [a,identify_self,p]
  rw [identify_other n a]

def equalPaintings (n : x ≠ y) (h : G.ends e = s(x,y)) (k : ℕ) :
    {c : (G.deletedEdge e).Paintings k // ¬c.val x ≠ c.val y} ≃
    (G.contractEdge e n h).Paintings k where
  toFun c := ⟨fun v => c.val.val v.val,by
    intro u v a
    obtain ⟨z,w,d,q,t,rfl,rfl⟩ := (contract_adj n h _ _).mp a
    dsimp only
    rw [identify_color n (not_not.mp c.property),identify_color n (not_not.mp c.property)]
    exact c.val.property _ _ ⟨⟨d,q⟩,t⟩⟩
  invFun c := ⟨⟨c.val ∘ identifyEnds n,by
    rintro u v ⟨d,t⟩
    exact c.property _ _ ((contract_adj n h _ _).mpr ⟨u,v,d.val,d.property,t,rfl,rfl⟩)⟩,
    not_not.mpr (by simp only [Function.comp_apply,identify_self,identify_other n n])⟩
  left_inv c := Subtype.ext (Subtype.ext (funext (identify_color n (not_not.mp c.property))))
  right_inv c := Subtype.ext (funext fun v => congrArg c.val (identify_val n v))

theorem colorCount_deletion_contraction [Finite V] (n : x ≠ y)
    (h : G.ends e = s(x,y)) (k : ℕ) :
    (G.deletedEdge e).colorCount k = G.colorCount k + (G.contractEdge e n h).colorCount k := by
  unfold colorCount
  rw [← Nat.card_congr (Equiv.sumCompl fun c : (G.deletedEdge e).Paintings k => c.val x ≠ c.val y),
    Nat.card_sum,Nat.card_congr (distinctPaintings h k),Nat.card_congr (equalPaintings n h k)]

theorem Simple.contract_loopless (s : G.Simple) (n : x ≠ y) (h : G.ends e = s(x,y)) :
    (G.contractEdge e n h).Loopless := by
  intro d t
  change (Sym2.map (identifyEnds n) (G.ends d.val)).IsDiag at t
  rw [← G.at_pair,Sym2.map_mk,Sym2.mk_isDiag_iff] at t
  rcases Fary.collapse_eq n t with a|⟨p,q⟩|⟨p,q⟩
  · exact distinct_adj s (show G.Adj _ _ from ⟨d.val,(G.at_pair d.val).symm⟩) a
  · exact d.property (s.2 (by rw [h,← G.at_pair d.val,p,q]))
  exact d.property (s.2 (by rw [h,← G.at_pair d.val,p,q,Sym2.eq_swap]))

end
end Xu.UGraph
