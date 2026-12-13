import XuGraph.Chapter04.Separators
import XuGraph.Chapter04.EdgeMenger

namespace Xu.DGraph
open Finset
open scoped Classical
noncomputable section
variable {V E : Type*} (D : DGraph V E) (S : Set V) {x y : V}

def outlet (v : V) : V ⊕ S := if h : v ∈ S then .inr ⟨v,h⟩ else .inl v

def contractOutlet : V ⊕ S → V := Sum.elim id Subtype.val

theorem contract_outlet (v : V) : contractOutlet S (outlet S v) = v := by
  unfold outlet
  split <;> rfl

def splitAt : DGraph (V ⊕ S) (S ⊕ E) where
  vertices := ⟨Sum.inl (Classical.choice D.vertices)⟩
  ends := Sum.elim (fun u => (.inl u.val,.inr u)) (fun e => (outlet S (D.tail e),.inl (D.head e)))

def splitVertex (u : V) := D.splitAt {u}

def internalSet (x y : V) := {v | v ≠ x ∧ v ≠ y}

abbrev splitBetween (x y : V) := D.splitAt (internalSet x y)

theorem split_inner (v : S) : (D.splitAt S).ends (.inl v) = (.inl v.val,.inr v) := rfl

theorem split_external (e : E) :
    (D.splitAt S).ends (.inr e) = (outlet S (D.tail e),.inl (D.head e)) := rfl

theorem split_counts [Fintype V] [Fintype E] :
    (D.splitAt S).order = D.order + S.ncard ∧ (D.splitAt S).size = S.ncard + D.size := by
  simp [order,size]
  rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]

theorem contract_walk {a b : V ⊕ S} (p : (D.splitAt S).DirectedWalk a b) :
    ∃ q : D.DirectedWalk (contractOutlet S a) (contractOutlet S b),
      ∀ v : S, v.val ∈ q.vertices → Sum.inr v ≠ a → v.val ≠ contractOutlet S b →
        Sum.inl v ∈ p.edges := by
  induction p with
  | nil u =>
    refine ⟨.nil _,fun v t _ n => ?_⟩
    exact (n (by simpa [Chain.vertices] using t)).elim
  | @cons a c b e r p ih =>
    obtain ⟨q,h⟩ := ih
    cases e with
    | inl w =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((D.split_inner S w).symm.trans r)
      refine ⟨q,fun v t _ n => ?_⟩
      by_cases d : v = w
      · subst v;exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (h v t (by simpa using d) n)
    | inr e =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((D.split_external S e).symm.trans r)
      have step : D.ends e = (contractOutlet S (outlet S (D.tail e)),D.head e) := by
        rw [contract_outlet];rfl
      refine ⟨.cons e step q,fun v t m n => ?_⟩
      rcases List.mem_cons.mp t with i|i
      · rw [contract_outlet] at i
        exact (m (by rw [← i,outlet,dif_pos v.property])).elim
      exact List.mem_cons_of_mem _ (h v i (by simp) n)

theorem split_path (p : (D.splitBetween x y).DirectedWalk (.inl x) (.inl y)) :
    ∃ q : D.DirectedWalk x y, q.Path ∧ ∀ v (i : v ≠ x) (j : v ≠ y),
      v ∈ q.vertices → Sum.inl (⟨v,i,j⟩ : internalSet x y) ∈ p.edges := by
  obtain ⟨r,t⟩ := D.contract_walk (internalSet x y) p
  obtain ⟨q,m,s,_⟩ := r.erase_repetitions
  exact ⟨q,q.simple_path D.compatible m,fun v i j k => t ⟨v,i,j⟩ (s.subset k) (by simp) j⟩

theorem split_packing (d : x ≠ y) (h : ¬D.Arc x y) {k : ℕ}
    (u : Chain.EdgePaths (D.splitBetween x y).step (.inl x) (.inl y) k) :
    Chain.InnerPaths D.step x y k := by
  obtain ⟨L,rfl,t,_⟩ := u
  choose g r w using (fun p : (D.splitBetween x y).DirectedWalk (.inl x) (.inl y) =>
    D.split_path p)
  refine Chain.inner_map d (fun e b => h ⟨e,b⟩) (List.nodup_flatMap.mp t).2 g
    (fun p _ => r p) ?_
  intro p _ q _ b v i j
  by_contra! z
  exact b (w p v z.1 z.2 i) (w q v z.1 z.2 j)

end
end Xu.DGraph
