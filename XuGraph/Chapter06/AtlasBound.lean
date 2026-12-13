import XuGraph.Chapter06.AtlasSignature
import XuGraph.Chapter06.RegularCut

namespace Xu.UGraph
open Set
open scoped Classical
namespace Atlas
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {n a b m : ℕ}

theorem pull {k : ℕ} (s : G.Simple) (f : V → W) (i : Function.Injective f)
    (a : ∀ x y, G.Adj x y → H.Adj (f x) (f y)) (b : H.EdgeColorable k) :
    G.EdgeColorable k := by
  have edge (e : E) : ∃ r, H.ends r = Sym2.map f (G.ends e) := by
    obtain ⟨⟨x,y⟩,q⟩ := Sym2.mk_surjective (G.ends e)
    change s(x,y) = _ at q
    rw [← q]
    exact a x y ⟨e,q.symm⟩
  choose u t using edge
  obtain ⟨c,b⟩ := b
  refine ⟨c ∘ u,?_⟩
  rintro e e' ⟨ne,x,ex,ey⟩
  have mem (r : E) (h : G.Inc r x) : H.Inc (u r) (f x) := by
    rw [Inc,t]
    exact Sym2.mem_map.mpr ⟨x,h,rfl⟩
  exact b _ _ ⟨fun h => ne (s.2 (Sym2.map.injective i
    (by rw [← t,← t,h]))),_,mem e ex,mem e' ey⟩

theorem degree [Fintype V] [Fintype E] [DecidableEq V] (s : G.Simple) (p : Fin n ≃ V)
    (h : ∀ i j, G.Adj (p i) (p j) ↔ link a i j) (i : Fin n) :
    G.degree (p i) = deg n a i := by
  rw [← adjacent_count s,deg,sum_eq]
  have k : {y | G.Adj (p i) y}.ncard =
      ∑ y : V, if G.Adj (p i) y then 1 else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,← ncard_coe_finset]
    congr 1
    ext y
    simp
  rw [k,← Equiv.sum_comp p]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [h]
  cases link a i j <;> rfl

theorem incidence [Fintype V] [Fintype E] (s : G.Simple) (l : Labels G n a) :
    sum n (fun i => deg n a i) = 2 * G.size := by
  obtain ⟨p,t⟩ := l
  rw [← G.handshaking,sum_eq,← Equiv.sum_comp p]
  exact Finset.sum_congr rfl fun i _ => (degree s p t i).symm

theorem initial (t : valid n a) (le : m ≤ n) : valid m a := by
  simp only [valid,all_iff,Bool.and_eq_true] at t ⊢
  exact fun i => ⟨(t (i.castLE le)).1,fun j => (t (i.castLE le)).2 (j.castLE le)⟩

def high (n a d : ℕ) : Bool :=
  (all n fun i => decide (deg n a i ≤ d)) && someAt n fun i => deg n a i == d

theorem maximum [Fintype V] [Fintype E] [DecidableEq V] {d : ℕ}
    (s : G.Simple) (l : Labels G n a) (c : high n a d) : G.maxDegree = d := by
  simp only [high,Bool.and_eq_true,all_iff,decide_eq_true_eq,some_iff,beq_iff_eq] at c
  obtain ⟨p,t⟩ := l
  obtain ⟨b,i,h⟩ := c
  apply le_antisymm
  · refine Finset.sup'_le (Finset.univ_nonempty_iff.mpr G.vertices) _ ?_
    intro x _
    obtain ⟨j,rfl⟩ := p.surjective x
    rw [degree s p t]
    exact b j
  rw [← h,← degree s p t]
  exact G.degree_top _

theorem capacity {k : ℕ} (l : Labels G n a) (t : valid n a)
    (c : G.EdgeColorable k) (m : ℕ) [NeZero m] (le : m ≤ n) :
    sum m (fun i => deg m a i) ≤ 2*(k*(m/2)) := by
  let H := asGraph (raw (initial t le))
  have s : H.Simple := asGraph_simple _
  letI := Fintype.ofFinite (raw (initial t le)).edgeSet
  rw [incidence s (present _)]
  obtain ⟨p,u⟩ := l
  let f := fun i : Fin m => p (i.castLE le)
  obtain ⟨_,pr⟩ := pull s f (fun i j h => Fin.ext (congrArg (@Fin.val n) (p.injective h)))
    (fun i j e => (u (i.castLE le) (j.castLE le)).mpr ((asGraph_adj _ _ _).mp e)) c
  have r := EdgeColoring.volume pr s.1
  rw [number (present _)] at r
  exact Nat.mul_le_mul_left _ r

end Atlas

end Xu.UGraph
