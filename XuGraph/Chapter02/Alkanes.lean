import XuGraph.Chapter02.TreeDegrees

namespace Xu.UGraph
open Finset
variable {V E : Type*} (G : UGraph V E)

def attachThree (x : V) : UGraph (V ⊕ Fin 3) (E ⊕ Fin 3) :=
  ⟨⟨.inl x⟩,Sum.elim (fun e => (G.ends e).map Sum.inl) (fun i => s(.inl x,.inr i))⟩

theorem attach_connected (h : G.Connected) (x : V) : (G.attachThree x).Connected := by
  let H := G.attachThree x
  have reach (v) : H.related.r (.inl x) v := by
    cases v with
    | inr i => exact Relation.ReflTransGen.single ⟨.inr i,rfl⟩
    | inl y =>
      apply Relation.ReflTransGen.lift Sum.inl _ (h x y)
      rintro a b ⟨e,eq⟩
      exact ⟨.inl e,congrArg (Sym2.map Sum.inl) eq⟩
  exact fun u v => H.related.trans (H.related.symm (reach u)) (reach v)

variable [Fintype V] [Fintype E] [DecidableEq V]

omit [DecidableEq V] in
theorem attach_tree (h : G.Tree) (x : V) : (G.attachThree x).Tree := by
  apply (G.attachThree x).tree_size.mpr
  refine ⟨G.attach_connected h.1 x,?_⟩
  have eq := (G.tree_size.mp h).2
  simp only [size,order,Fintype.card_sum] at *
  omega

omit [Fintype V] in
theorem attach_degree_old (x v : V) :
    (G.attachThree x).degree (.inl v) = G.degree v + if x = v then 3 else 0 := by
  have old (e : E) : multiplicity (.inl v : V ⊕ Fin 3) ((G.ends e).map Sum.inl) =
      multiplicity v (G.ends e) := by
    induction G.ends e using Sym2.inductionOn with
    | _ a b => simp [multiplicity]
  unfold degree
  rw [Fintype.sum_sum_type]
  simp only [attachThree,Sum.elim_inl,Sum.elim_inr,old]
  by_cases eq : x = v <;> simp [multiplicity,eq]

omit [Fintype V] in
theorem attach_degree_new (x : V) (i : Fin 3) :
    (G.attachThree x).degree (.inr i) = 1 := by
  have old (e : E) : multiplicity (.inr i : V ⊕ Fin 3) ((G.ends e).map Sum.inl) = 0 := by
    induction G.ends e using Sym2.inductionOn with
    | _ a b => simp [multiplicity]
  unfold degree
  rw [Fintype.sum_sum_type]
  simp only [attachThree,Sum.elim_inl,Sum.elim_inr,old]
  simp [multiplicity]

def Alkane (m n : ℕ) := G.Tree ∧ (∀ v, G.degree v = 4 ∨ G.degree v = 1) ∧
  (G.degreeClass 4).card = m ∧ (G.degreeClass 1).card = n

theorem hydrogen_count (t : G.Tree) (d : ∀ v, G.degree v = 4 ∨ G.degree v = 1) :
    (G.degreeClass 1).card = 2 * (G.degreeClass 4).card + 2 := by
  have count (v : V) : G.degree v + (if G.degree v = 1 then 1 else 0) =
      2 + (if G.degree v = 4 then 2 else 0) := by
    rcases d v with a|a <;> simp [a]
  have eq := sum_congr (s₁ := univ) rfl (fun v _ => count v)
  rw [sum_add_distrib,sum_add_distrib,G.handshaking,sum_const,card_univ,smul_eq_mul,
    ← sum_filter,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at eq
  have size_eq := (G.tree_size.mp t).2
  unfold order at size_eq
  unfold degreeClass
  omega

theorem grow_alkane {m n : ℕ} (h : G.Alkane m n) :
    ∃ x, (G.attachThree x).Alkane (m+1) (n+2) := by
  obtain ⟨t,d,a,b⟩ := h
  have eq := G.hydrogen_count t d
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (G.degreeClass 1).card by omega)
  have dx := (mem_filter.mp hx).2
  have deg (v) : (G.attachThree x).degree v = 4 ∨ (G.attachThree x).degree v = 1 := by
    cases v with
    | inr i => exact Or.inr (G.attach_degree_new x i)
    | inl v =>
      rw [G.attach_degree_old]
      by_cases e : x = v
      · subst v; simp [dx]
      simpa [e] using d v
  have c : ((G.attachThree x).degreeClass 4).card = m + 1 := by
    have f (v : V) : (if (G.attachThree x).degree (.inl v) = 4 then 1 else 0 : ℕ) =
        (if G.degree v = 4 then 1 else 0) + (if x = v then 1 else 0) := by
      rw [G.attach_degree_old]
      by_cases e : x = v
      · subst v; simp [dx]
      simp [e]
    unfold degreeClass at a ⊢
    rw [card_filter,Fintype.sum_sum_type]
    simp only [f,sum_add_distrib,attach_degree_new]
    simp [a]
  have r := (G.attachThree x).hydrogen_count (G.attach_tree t x) deg
  exact ⟨x,G.attach_tree t x,deg,c,by omega⟩

end Xu.UGraph

namespace Xu.Alkane

def Exists (m n : ℕ) : Prop := ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E)
    (_ : DecidableEq V) (G : UGraph V E), G.Alkane m n

def single : UGraph Bool Unit := ⟨inferInstance,fun _ => s(false,true)⟩

theorem base : single.Alkane 0 2 := by
  have conn : single.Connected := by
    intro x y
    cases x <;> cases y
    · exact .refl
    · exact Relation.ReflTransGen.single ⟨(),rfl⟩
    · exact Relation.ReflTransGen.single ⟨(),Sym2.eq_swap⟩
    exact .refl
  exact ⟨single.tree_size.mpr ⟨conn,by decide⟩,by decide,by decide,by decide⟩

theorem build (m : ℕ) : Exists m (2*m+2) := by
  induction m with
  | zero => exact ⟨Bool,Unit,inferInstance,inferInstance,inferInstance,single,base⟩
  | succ m ih =>
    obtain ⟨V,E,f,g,i,G,h⟩ := ih
    obtain ⟨x,a⟩ := G.grow_alkane h
    exact ⟨V ⊕ Fin 3,E ⊕ Fin 3,inferInstance,inferInstance,inferInstance,G.attachThree x,
      a⟩

theorem exists_iff {m n : ℕ} (_hm : 1 ≤ m) : Exists m n ↔ n = 2*m+2 := by
  constructor
  · rintro ⟨V,E,f,g,i,G,t,d,a,b⟩
    rw [← a,← b,G.hydrogen_count t d]
  rintro rfl
  exact build m

end Xu.Alkane
