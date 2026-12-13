import XuGraph.Chapter03.FaryRotate
import XuGraph.Chapter03.FarySqueeze

namespace Xu.Fary
open Set UGraph
open scoped Classical

variable {V E : Type*} {G : UGraph V E} {r x a b : V} {p q l h : List V}
  {D : Finset E} {n : r ≠ x}

theorem chain_lift {A B : V → V → Prop} (t : l.IsChain A)
    (f : ∀ u ∈ l, ∀ v ∈ l, A u v → B u v) : l.IsChain B := by
  induction l with
  | nil => simp
  | cons v l ih =>
    obtain ⟨y,z⟩ := List.isChain_cons.mp t
    exact List.isChain_cons.mpr ⟨fun w i => f _ List.mem_cons_self _
      (List.mem_cons_of_mem _ (List.mem_of_mem_head? i)) (y _ i),
      ih z fun _ i _ j => f _ (List.mem_cons_of_mem _ i) _ (List.mem_cons_of_mem _ j)⟩

theorem replace_chain (A : V → V → Prop) (c : ((l ++ p) ++ h).IsChain A)
    (d : q.IsChain A) (a : q.head? = p.head?) (b : q.getLast? = p.getLast?) :
    ((l ++ q) ++ h).IsChain A := by
  simp only [List.isChain_append,List.getLast?_append] at c ⊢
  rw [a,b]
  tauto

theorem replace_nodup (c : ((l ++ p) ++ h).Nodup)
    (d : q.Nodup) (extra : ∀ u ∈ q, u ∉ l ∧ u ∉ h) : ((l ++ q) ++ h).Nodup := by
  obtain ⟨i,j,e⟩ := List.nodup_append.mp c
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨(List.nodup_append.mp i).1,d,
    fun _ u _ m z => (extra _ m).1 (z ▸ u)⟩,j,?_⟩
  intro y t v w
  rcases List.mem_append.mp t with a|a
  · exact e _ (List.mem_append_left _ a) _ w
  exact fun z => (extra _ a).2 (z.symm ▸ w)

structure Border (G : UGraph V E) (r x : V) (q : List V) : Prop where
  nd : q.Nodup
  mem : ∀ v, v ∈ q ↔ v ≠ x ∧ v ≠ r ∧ (G.Adj r v ∨ G.Adj x v)
  chain : q.IsChain G.Adj
  endEdge : ∀ a b, q.head? = some a → q.getLast? = some b → G.Adj b a

theorem Ear.splice (u : Ear G r x a b) (s : G.Simple)
    (k : Belt G r ((l ++ [a]) ++ x :: b :: h))
    (d : (a :: (p ++ [b])).Nodup) (c : (a :: (p ++ [b])).IsChain G.Adj)
    (m : ∀ v, v ∈ a :: (p ++ [b]) ↔ v ≠ r ∧ G.Adj x v) :
    Border G r x ((l ++ [a]) ++ p ++ b :: h) := by
  have eq : (l ++ [a]) ++ x :: b :: h = l ++ [a,x,b] ++ h := by simp
  rw [eq] at k
  let z := a :: (p ++ [b])
  have t : z.head? = [a,x,b].head? := rfl
  have w : z.getLast? = [a,x,b].getLast? :=
    List.getLast?_eq_some_iff.mpr ⟨a :: p,rfl⟩
  have outside (v) (j : v ∈ l ∨ v ∈ h) : v ≠ a ∧ v ≠ x ∧ v ≠ b := by
    have i := k.nd
    simp only [List.nodup_append,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at i
    grind
  rw [show l ++ [a] ++ p ++ b :: h = l ++ z ++ h by simp [z]]
  have old (v) : G.Adj r v ↔ v ∈ l ∨ v = a ∨ v = x ∨ v = b ∨ v ∈ h := by
    rw [← k.mem];simp
  have only (v) (j : v ∈ z) : v ∉ l ∧ v ∉ h := by
    have ex (y : v ∈ l ∨ v ∈ h) : False := by
      have f := outside v y
      have i : G.Adj r v := (old _).mpr (by tauto)
      have b := u.common _ i ((m _).mp j).2
      tauto
    exact ⟨fun e => ex (.inl e),fun e => ex (.inr e)⟩
  refine ⟨replace_nodup k.nd d only,?_,replace_chain _ k.chain c t w,?_⟩
  · intro v
    have g : v ∈ z ↔ v ≠ r ∧ G.Adj x v := m v
    have f := outside v
    have i : G.Adj r v → v ≠ r := fun y => (distinct_adj s y).symm
    have j : G.Adj x v → v ≠ x := fun y => (distinct_adj s y).symm
    have y := old v
    have aa := u.xa
    have bb := u.xb
    simp only [List.mem_append]
    grind
  intro i j v y
  apply k.endEdge i j
  · simpa only [List.head?_append,t] using v
  simpa only [List.getLast?_append,w] using y

theorem Border.belt (b : Border G r x q) (s : G.Simple) (a : G.Adj r x)
    (k : Kept G r x D) (n : r ≠ x) : Belt (shrink G n D) ⟨r,n⟩ (q.map (identifyEnds n)) := by
  have avoid {v} (i : v ∈ q) : v ≠ x := ((b.mem v).mp i).1
  refine ⟨List.Nodup.map_on ?_ b.nd,?_,(List.isChain_map _).mpr
    (chain_lift b.chain (fun _ i _ j => k.remains n (avoid i) (avoid j))),?_⟩
  · intro u i v j y
    rw [identify_other n (avoid i),identify_other n (avoid j)] at y
    exact congrArg Subtype.val y
  · intro v
    rw [k.neighbors s a,List.mem_map]
    constructor
    · rintro ⟨u,i,rfl⟩
      rw [identify_other n (avoid i)]
      exact ((b.mem u).mp i).2
    intro c
    exact ⟨_,(b.mem _).mpr ⟨v.property,c⟩,identify_val _ _⟩
  intro u v i j
  rw [List.head?_map,Option.map_eq_some_iff] at i
  rw [List.getLast?_map,Option.map_eq_some_iff] at j
  obtain ⟨y,h,rfl⟩ := i
  obtain ⟨z,l,rfl⟩ := j
  exact k.remains n (avoid (List.mem_of_getLast? l)) (avoid (List.mem_of_mem_head? h))
    (b.endEdge _ _ h l)

end Xu.Fary
