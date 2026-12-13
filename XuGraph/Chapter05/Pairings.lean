import XuGraph.Chapter05.Factors
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma

namespace Xu.UGraph
open Set
noncomputable section
variable {V E : Type*} {G : UGraph V E} {S : Set V} {x y : V} {e : E} {M : Set E}

def pairsOn (G : UGraph V E) (S : Set V) := {M | G.FreeEdges M ∧ G.matchedPoints M = S}

theorem pairs_empty (G : UGraph V E) : G.pairsOn ∅ = {∅} := by
  apply Subset.antisymm
  · intro M h
    apply mem_singleton_iff.mpr
    refine eq_empty_of_forall_notMem fun e i => ?_
    have a : G.endpoint e false ∈ G.matchedPoints M := ⟨_,i,G.endpoint_mem _ _⟩
    rw [h.2] at a
    exact a
  apply singleton_subset_iff.mpr
  exact ⟨fun _ h => h.elim,by ext;simp [matchedPoints,Saturated]⟩

theorem pair_erase (r : M ∈ G.pairsOn S) (h : G.ends e = s(x,y)) (b : e ∈ M) :
    M \ {e} ∈ G.pairsOn (S \ {x,y}) := by
  refine ⟨r.1.subset diff_subset,?_⟩
  rw [← r.2]
  ext z
  have u : z ∈ ({x,y} : Set V) ↔ G.Inc e z := by simp [Inc,h]
  constructor
  · rintro ⟨f,⟨k,d⟩,a⟩
    exact ⟨⟨_,k,a⟩,fun j => d (r.1 k b a (u.mp j))⟩
  rintro ⟨⟨f,k,a⟩,n⟩
  exact ⟨_,⟨k,by rintro (rfl : f = e);exact n (u.mpr a)⟩,a⟩

theorem pair_insert (i : x ∈ S) (j : y ∈ S) (h : G.ends e = s(x,y))
    (r : M ∈ G.pairsOn (S \ {x,y})) : insert e M ∈ G.pairsOn S := by
  have u (z : V) : z ∈ ({x,y} : Set V) ↔ G.Inc e z := by simp [Inc,h]
  have k (z : V) (a : G.Inc e z) (b : G.Saturated M z) : False :=
    (show z ∈ S \ {x,y} by rw [← r.2];exact b).2 ((u _).mpr a)
  constructor
  · rintro f (rfl|m) g (rfl|n) z a b
    · rfl
    · exact False.elim (k z a ⟨_,n,b⟩)
    · exact False.elim (k z b ⟨_,m,a⟩)
    exact r.1 m n a b
  ext z
  constructor
  · rintro ⟨f,(rfl|m),a⟩
    · exact (show ({x,y} : Set V) ⊆ S by rintro _ (rfl|rfl);exact i;exact j) ((u _).mpr a)
    exact (show z ∈ S \ {x,y} by rw [← r.2];exact ⟨_,m,a⟩).1
  intro a
  by_cases g : z ∈ ({x,y} : Set V)
  · exact ⟨_,.inl rfl,(u _).mp g⟩
  obtain ⟨f,b,l⟩ := (show z ∈ G.matchedPoints M by rw [r.2];exact ⟨a,g⟩)
  exact ⟨_,.inr b,l⟩

abbrev Choices (G : UGraph V E) (S : Set V) (x : V) :=
  (y : ↥(S \ {x})) × ↥(G.pairsOn (S \ {x,y.val}))

theorem pairs_step (g : G.Complete) (s : x ∈ S) :
    (G.pairsOn S).ncard = Nat.card (G.Choices S x) := by
  let B := S \ {x}
  choose f t using fun y : B => g.2 x y.val (Ne.symm y.property.2)
  let add (a : G.Choices S x) : G.pairsOn S :=
    ⟨insert (f a.1) a.2.val,pair_insert s a.1.property.1 (t a.1) a.2.property⟩
  have inj : Function.Injective add := by
    rintro ⟨y,⟨M,m⟩⟩ ⟨z,⟨N,n⟩⟩ k
    have q : insert (f y) M = insert (f z) N := congrArg Subtype.val k
    have u := pair_insert s y.property.1 (t y) m
    have e : f y = f z := u.1 (mem_insert _ _) (by rw [q];exact mem_insert _ _)
      (x := x) (by simp [Inc,t]) (by simp [Inc,t])
    have b := (t y).symm.trans (e ▸ (t z))
    have d : y.val = z.val := by rcases Sym2.eq_iff.mp b with a|a;exact a.2;exact a.2.trans a.1
    obtain rfl : y = z := Subtype.ext d
    have out (H : Set E) (w : H ∈ G.pairsOn (S \ {x,y.val})) : f y ∉ H := by
      intro l
      have a : x ∈ G.matchedPoints H := ⟨_,l,by simp [Inc,t]⟩
      rw [w.2] at a
      exact a.2 (mem_insert _ _)
    have h : M = N := by
      ext i
      have e' := Set.ext_iff.mp q i
      simp only [mem_insert_iff] at e'
      by_cases b : i = f y
      · rw [b];exact iff_of_false (out M m) (out N n)
      exact by simpa [b] using e'
    subst N
    rfl
  have onto : Function.Surjective add := by
    rintro ⟨M,m⟩
    obtain ⟨e,i,j⟩ := (show x ∈ G.matchedPoints M by rw [m.2];exact s)
    obtain ⟨y,r⟩ := Sym2.mem_iff_exists.mp j
    have a : y ∈ S := by rw [← m.2];exact ⟨e,i,by simp [Inc,r]⟩
    have b : y ≠ x := by
      intro q
      apply g.1.1 e
      rw [Loop,r,Sym2.mk_isDiag_iff,q]
    let z : B := ⟨y,a,b⟩
    have d : f z = e := g.1.2 ((t z).trans r.symm)
    refine ⟨⟨z,⟨_,pair_erase m r i⟩⟩,Subtype.ext ?_⟩
    change insert (f z) (M \ {e}) = M
    rw [d,insert_diff_singleton,insert_eq_of_mem i]
  exact (Nat.card_coe_set_eq _).symm.trans (Nat.card_congr (Equiv.ofBijective add ⟨inj,onto⟩)).symm

theorem pairs_count [Finite V] [Finite E] (g : G.Complete) (n : ℕ)
    (h : S.ncard = 2*n) : (G.pairsOn S).ncard = Nat.doubleFactorial (2*n-1) := by
  classical
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite E
  induction n generalizing S with
  | zero =>
    rw [show S = ∅ from (ncard_eq_zero (Set.toFinite _)).mp (by omega),pairs_empty,ncard_singleton]
    rfl
  | succ n ih =>
    obtain ⟨x,s⟩ := (ncard_pos (Set.toFinite S)).mp (by omega)
    have t (y : ↥(S \ {x})) : (S \ {x,y.val}).ncard = 2*n := by
      have b : x ≠ y.val := Ne.symm y.property.2
      rw [ncard_diff (by rintro _ (rfl|rfl);exact s;exact y.property.1),ncard_pair b,h]
      omega
    rw [pairs_step g s,Choices,Nat.card_sigma]
    have d (y : ↥(S \ {x})) : Nat.card ↥(G.pairsOn (S \ {x,y.val})) =
        Nat.doubleFactorial (2*n-1) := by rw [Nat.card_coe_set_eq,ih (t y)]
    simp_rw [d]
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq,ncard_diff_singleton_of_mem s,h,
      show 2*(n+1)-1 = 2*n+1 by omega,Nat.doubleFactorial_add_one,Nat.cast_id]

theorem pairs_all (l : G.Loopless) :
    G.pairsOn univ = {M | G.PerfectMatching M} := by
  ext M
  constructor
  · intro r
    have k (v : V) : G.Saturated M v :=
      show v ∈ G.matchedPoints M by rw [r.2];trivial
    obtain ⟨x⟩ := G.vertices
    obtain ⟨e,a,_⟩ := k x
    exact ⟨r.1.matching l ⟨e,a⟩,fun v _ => k v⟩
  intro r
  exact ⟨r.1.free,eq_univ_of_forall fun x => r.2 x trivial⟩

theorem complete_matchings [Finite V] [Finite E] (g : G.Complete) (n : ℕ)
    (h : Nat.card V = 2*n) :
    {M | G.PerfectMatching M}.ncard = Nat.doubleFactorial (2*n-1) := by
  rw [← pairs_all g.1.1]
  exact pairs_count g n (by rw [ncard_univ,h])

end
end Xu.UGraph
