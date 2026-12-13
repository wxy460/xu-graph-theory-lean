import XuGraph.Chapter06.TreeColors
import XuGraph.Chapter06.ChromaticPolynomial
import XuGraph.Chapter02.TreeExchange

namespace Xu.UGraph
open scoped Classical
variable {V E F : Type*} {G : UGraph V E} {k : ℕ}

theorem Colorable.merge_nonedge (h : G.Colorable 2) {u v : V} (m : ¬G.Adj u v)
    (t : 3 ≤ k) : ∃ c, G.Proper k c ∧ c u = c v := by
  have l := h.loopless
  obtain ⟨f,p⟩ := h
  let c (a : V) : Fin k :=
    if a = u ∨ a = v then ⟨0,by omega⟩ else ⟨(f a).val + 1,by omega⟩
  refine ⟨c,?_,by simp [c]⟩
  intro a b e y
  have d := l.ne e
  have i := p a b e
  have q : ¬ ((a = u ∨ a = v) ∧ (b = u ∨ b = v)) := by
    rintro ⟨ha,hb⟩
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact d rfl
    · exact m e
    · exact m (G.adj_symm e)
    exact d rfl
  unfold c at y
  split at y <;> split at y
  · exact q ⟨by assumption,by assumption⟩
  all_goals
    have z := congrArg Fin.val y
    dsimp only at z
    omega

theorem colorCount_lt [Fintype V] {H : UGraph V F}
    (sub : ∀ a b, H.Adj a b → G.Adj a b)
    {c : V → Fin k} (p : H.Proper k c) (q : ¬G.Proper k c) :
    G.colorCount k < H.colorCount k := by
  let f : G.Paintings k → H.Paintings k :=
    fun d => ⟨d.val,fun u v a => d.property u v (sub u v a)⟩
  have i : Function.Injective f := fun _ _ e =>
    Subtype.ext (congrArg (fun v : H.Paintings k => v.val) e)
  have j : ¬Function.Surjective f := by
    intro w
    obtain ⟨d,t⟩ := w ⟨c,p⟩
    have a : d.val = c := congrArg Subtype.val t
    exact q (a ▸ d.property)
  unfold colorCount
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_not_surjective f i j

theorem Tree.two (h : G.Tree) : G.Colorable 2 := by
  apply colorable_two.mpr
  rintro ⟨x,p,t,_⟩
  exact h.2 ⟨_,x,p,t,rfl⟩

theorem count_tree_iff [Fintype V] [Fintype E] (s : G.Simple) (h : G.Connected) (t : 3 ≤ k) :
    G.colorCount k = k*(k-1)^(G.order-1) ↔ G.Tree := by
  refine ⟨fun eq => ?_,fun ht => ht.colorCount k⟩
  obtain ⟨T,w⟩ := G.spanning_tree_iff.mpr h
  have all (e : E) : e ∈ T := by
    by_contra n
    have a := (G.at_pair e).symm
    have r : ¬(G.onEdges T).Adj (G.startAt e) (G.finishAt e) := by
      rintro ⟨i,d⟩
      have u : i.val = e := s.2 (Eq.trans d a.symm)
      exact n (u ▸ i.property)
    obtain ⟨c,l,d⟩ := (Tree.two w).merge_nonedge r t
    have y : ¬ G.Proper k c := fun p => p _ _ ⟨e,a⟩ d
    have u := colorCount_lt (fun _ _ ⟨i,b⟩ => ⟨i.val,b⟩) l y
    rw [Tree.colorCount w,eq] at u
    exact (lt_irrefl _) u
  have c := G.spanning_tree_size w
  rw [Finset.eq_univ_of_forall all,Finset.card_univ] at c
  exact G.tree_size.mpr ⟨h,c⟩

theorem Connected.core (h : G.Connected) : G.simpleCore.Connected := by
  intro a b
  induction h a b with
  | refl => exact .refl
  | @tail x y _ e ih =>
    by_cases d : x = y
    · exact d ▸ ih
    exact .tail ih ((G.simpleCore_adj _ _).mpr ⟨e,d⟩)

theorem Loopless.count_tree_iff [Fintype V] (l : G.Loopless) (h : G.Connected) (t : 3 ≤ k) :
    G.colorCount k = k*(k-1)^(G.order-1) ↔ G.simpleCore.Tree := by
  rw [← l.count_core k]
  exact UGraph.count_tree_iff G.simpleCore_simple h.core t

theorem count_tree_all [Fintype V] [Fintype E] (s : G.Simple) (h : G.Connected) :
    (∀ k, G.colorCount k = k*(k-1)^(G.order-1)) ↔ G.Tree :=
  ⟨fun p => (count_tree_iff s h (le_refl 3)).mp (p 3),fun a => a.colorCount⟩

theorem count_tree_polynomial [Fintype V] [Fintype E] (s : G.Simple) (h : G.Connected) :
    G.chromaticPolynomial = Polynomial.X * (Polynomial.X-1)^(G.order-1) ↔ G.Tree := by
  constructor
  · intro p
    apply (count_tree_iff s h (le_refl 3)).mp
    have a := G.chromatic_eval 3
    rw [p] at a
    norm_num at a
    exact_mod_cast a.symm
  intro t
  apply G.chromatic_eval.unique
  intro k
  rw [t.colorCount,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_pow,
    Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_one,Nat.cast_mul,Nat.cast_pow]
  cases k with
  | zero => simp
  | succ n => simp

theorem Connected.count_two [Fintype V] [Fintype E] (h : G.Connected) :
    G.colorCount 2 = 2 ↔ G.Colorable 2 := by
  constructor
  · intro t
    exact colorCount_pos.mp (t.symm ▸ (by decide : 0 < 2))
  rintro ⟨c,p⟩
  let a : G.Paintings 2 := ⟨c,p⟩
  let b : G.Paintings 2 := ⟨Fin.rev ∘ c,fun i j e => Fin.rev_injective.ne (p i j e)⟩
  have r : Nontrivial (G.Paintings 2) := by
    obtain ⟨x⟩ := G.vertices
    refine ⟨a,b,fun e => ?_⟩
    have t : ∀ i : Fin 2, i ≠ i.rev := by decide
    exact t (c x) (congrFun (congrArg Subtype.val e) x)
  have m : 1 < G.colorCount 2 := by
    rw [colorCount,Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff_nontrivial.mpr r
  have u := h.color_upper 2
  norm_num at u
  omega

theorem Connected.count_one [Fintype V] [Fintype E] (h : G.Connected) (n : 2 ≤ G.order) :
    G.colorCount 1 = 1*(1-1)^(G.order-1) := by
  have t : 1*(1-1)^(G.order-1) = 0 := by rw [Nat.sub_self,zero_pow (by omega),mul_zero]
  exact le_antisymm (h.color_upper _) (t ▸ Nat.zero_le _)

end Xu.UGraph
