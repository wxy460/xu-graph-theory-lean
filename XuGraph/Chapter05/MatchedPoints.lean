import XuGraph.Chapter05.Paired

namespace Xu.UGraph
open Set
noncomputable section
variable {V E : Type*} {G : UGraph V E} {M : Set E}

def endpoint (G : UGraph V E) (e : E) (b : Bool) :=
  if b then (G.ends e).out.2 else (G.ends e).out.1

theorem pair (G : UGraph V E) (e : E) :
    G.ends e = s(G.endpoint e false,G.endpoint e true) := (G.ends e).out_eq.symm

theorem Loopless.diff (l : G.Loopless) (e : E) :
    G.endpoint e false ≠ G.endpoint e true := by
  intro a
  exact l e (by rw [Loop,G.pair e,Sym2.mk_isDiag_iff];exact a)

theorem Loopless.injective (l : G.Loopless) (e : E) : Function.Injective (G.endpoint e) := by
  rintro (_|_) (_|_) m
  · rfl
  · exact False.elim (l.diff e m)
  · exact False.elim (l.diff e m.symm)
  rfl

theorem endpoint_mem (G : UGraph V E) (e : E) (b) : G.Inc e (G.endpoint e b) := by
  rw [Inc,G.pair e]
  cases b
  · exact Sym2.mem_mk_left _ _
  exact Sym2.mem_mk_right _ _

theorem FreeEdges.count (h : G.FreeEdges M) (l : G.Loopless) :
    (G.matchedPoints M).ncard = 2*M.ncard := by
  let f : M × Bool → G.matchedPoints M :=
    fun b => ⟨G.endpoint b.1 b.2,b.1,b.1.property,G.endpoint_mem _ _⟩
  have i : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    have r : G.endpoint a b = G.endpoint c d := congrArg Subtype.val e
    have eq : a = c := Subtype.ext (h a.property c.property (G.endpoint_mem _ _)
      (r.symm ▸ G.endpoint_mem c d))
    subst c
    rw [l.injective _ r]
  have j : Function.Surjective f := by
    rintro ⟨x,e,m,k⟩
    rw [Inc,G.pair e,Sym2.mem_iff] at k
    rcases k with a|a
    · exact ⟨(⟨e,m⟩,false),Subtype.ext a.symm⟩
    exact ⟨(⟨e,m⟩,true),Subtype.ext a.symm⟩
  have q := Nat.card_congr (Equiv.ofBijective f ⟨i,j⟩)
  rw [Nat.card_prod,Nat.card_coe_set_eq,Nat.card_coe_set_eq,Nat.card_eq_fintype_card,
    Fintype.card_bool,mul_comm] at q
  exact q.symm

theorem Matching.bound [Finite V] (m : G.Matching M) : 2*M.ncard ≤ Nat.card V := by
  rw [← m.free.count m.1]
  exact ncard_le_card _

theorem Matching.perfect_iff [Finite V] (m : G.Matching M) :
    G.PerfectMatching M ↔ 2*M.ncard = Nat.card V := by
  rw [← m.free.count m.1]
  constructor
  · intro h
    rw [show G.matchedPoints M = univ from eq_univ_of_forall fun x => h.2 x (mem_univ x)]
    exact ncard_univ _
  intro h
  have e : G.matchedPoints M = univ :=
    eq_of_subset_of_ncard_le (subset_univ _) (by rw [h,ncard_univ])
  exact ⟨m,fun x _ => show x ∈ G.matchedPoints M by rw [e];trivial⟩

theorem PerfectMatching.count [Finite V] (m : G.PerfectMatching M) :
    2*M.ncard = Nat.card V := m.1.perfect_iff.mp m

theorem PerfectMatching.maximum [Finite V] [Finite E] (m : G.PerfectMatching M) :
    G.MaximumMatching M := by
  refine ⟨m.1,fun N n => ?_⟩
  have a := n.bound
  have b := m.count
  omega

theorem PerfectMatching.even [Finite V] (m : G.PerfectMatching M) :
    Even (Nat.card V) := ⟨M.ncard,by rw [← m.count,two_mul]⟩

end
end Xu.UGraph
