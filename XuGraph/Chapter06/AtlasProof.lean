import XuGraph.Chapter06.AtlasBound

namespace Xu.UGraph
open Set
open scoped Classical
namespace Atlas
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {n a b m : ℕ}

structure Card where
  n : ℕ
  a : ℕ
  d : ℕ
  k : ℕ
  t : ℕ
  deriving DecidableEq

namespace Card
variable {C : Card}

def color (C : Card) (i j : ℕ) := digit C.t (C.n*i+j)

def table (C : Card) := all C.n fun i => all C.n fun j =>
  (C.color i j == C.color j i) && decide (C.color i j ≤ C.k) &&
  (link C.a i j == decide (0 < C.color i j)) &&
  (C.color i j == 0 || all C.n fun z => C.color i j != C.color i z || j == z)

def block (C : Card) := if C.n % 2 = 1 then C.n else C.n-1

def lower (C : Card) := (C.k == C.d) || (C.k == C.d+1 &&
  decide (0 < C.block) && decide (2 * (C.d * (C.block/2)) <
    sum C.block (fun i => deg C.block C.a i)))

def check (C : Card) :=
  decide (0 < C.n) && valid C.n C.a && rooted C.n C.a &&
    high C.n C.a C.d && C.table && C.lower

def Fits (C : Card) (G : UGraph V E) := G.Simple ∧ Labels G C.n C.a

def key (C : Card) := (C.n,score C.n C.a)
def second (C : Card) : Bool := C.k == C.d+1

theorem facts (t : C.check) : 0 < C.n ∧ valid C.n C.a ∧ rooted C.n C.a ∧
    high C.n C.a C.d ∧ C.table ∧ C.lower := by
  simpa only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using t

theorem paint (t : C.table) (h : C.Fits G) : G.EdgeColorable C.k := by
  simp only [table,all_iff,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,
    decide_eq_true_eq] at t
  obtain ⟨s,p,u⟩ := h
  let T := fun x y : V => C.color (p.symm x) (p.symm y)
  have b : ColorTable.Rows T C.k := by
    refine ⟨fun x y => (t (p.symm x) (p.symm y)).1.1.1,
      fun x y => (t (p.symm x) (p.symm y)).1.1.2,fun x y z i j => ?_⟩
    exact p.symm.injective ((((t (p.symm x) (p.symm y)).2.resolve_left i.ne')
      (p.symm z)).resolve_left (not_not.mpr j))
  have a : ColorTable.Represents T G := by
    refine ⟨s,fun x y => ?_⟩
    have r : G.Adj x y ↔ 0 < T x y := by
      simpa only [Equiv.apply_symm_apply,(t (p.symm x) (p.symm y)).1.2,
        decide_eq_true_eq] using u (p.symm x) (p.symm y)
    exact ⟨fun g => ⟨Loopless.ne (G := G) s.1 g,r.mp g⟩,fun h => r.mpr h.2⟩
  exact ⟨_,ColorTable.edges b a⟩

theorem realized (t : C.check) :
    ∃ (s : SimpleGraph (Fin C.n)) (_ : Nonempty (Fin C.n)),
      (asGraph s).Connected ∧ C.Fits (asGraph s) := by
  obtain ⟨n,a,b,_⟩ := facts t
  haveI : NeZero C.n := ⟨n.ne'⟩
  exact ⟨raw a,inferInstance,connects (present a) b,asGraph_simple _,present a⟩

theorem iso_key {D : Card} (h : C.Fits G) (g : D.Fits H) (r : G.Isomorphic H) :
    C.key = D.key := by
  haveI := Fintype.ofEquiv _ (Classical.choose h.2)
  haveI := Fintype.ofEquiv _ (Classical.choose g.2)
  have n : C.n = D.n := (number h.2).symm.trans
    ((Fintype.card_congr (Classical.choice r).vertex).trans (number g.2))
  have s : Labels H C.n D.a := n.symm ▸ g.2
  exact Prod.ext n (by
    change score C.n C.a = score D.n D.a
    rw [← n]
    exact same_score h.2 s r)

theorem fits_iso (h : C.Fits G) (g : C.Fits H) : G.Isomorphic H := same_graph h.2 g.2 h.1 g.1

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem optimal (t : C.check) (h : C.Fits G) :
    G.maxDegree = C.d ∧ G.chiEdge = C.k ∧ (C.k = C.d ∨ C.k = C.d+1) := by
  obtain ⟨_,v,_,a,b,c⟩ := facts t
  have d := maximum h.1 h.2 a
  have lb := Loopless.edge_lower (G := G) h.1.1
  rw [d] at lb
  have ub := chiEdge_le.mpr (paint b h)
  refine ⟨d,?_⟩
  simp only [lower,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at c
  rcases c with eq|⟨⟨eq,pos⟩,large⟩
  · exact ⟨by omega,.inl eq⟩
  haveI : NeZero C.block := ⟨pos.ne'⟩
  have le : C.block ≤ C.n := by unfold block; split <;> omega
  have no : ¬G.chiEdge ≤ C.d :=
    fun w => large.not_ge (capacity h.2 v (chiEdge_le.mp w) _ le)
  exact ⟨by omega,.inr eq⟩

theorem classify (t : C.check) (h : C.Fits G) :
    (G.ClassTwo ↔ C.second) ∧ (G.ClassOne ↔ ¬C.second) := by
  obtain ⟨d,k,p⟩ := optimal t h
  simp only [ClassTwo,ClassOne,h.1,true_and,d,k,second,beq_iff_eq]
  omega

end Card

end Atlas

end Xu.UGraph
