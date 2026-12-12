import XuGraph.Chapter01.EulerCut

namespace Xu.Chain
variable {V E F : Type*} {x y : V} {R : E → V → V → Prop} {S : E ⊕ F → V → V → Prop}
  {P Q : V → Prop}

def Segment (R : E → V → V → Prop) (P Q : V → Prop) (es : List E) :=
  ∃ a b, P a ∧ Q b ∧ ∃ p : Chain R a b, p.edges = es

def TrailPartition (R : E → V → V → Prop) (P Q : V → Prop) (k : ℕ) :=
  ∃ parts : List (List E), parts.length = k ∧ parts.flatten.Nodup ∧
    (∀ e, e ∈ parts.flatten) ∧ ∀ es ∈ parts, es ≠ [] ∧ Segment R P Q es

theorem split_markers (left : ∀ ⦃e a b⦄, S (.inl e) a b → R e a b)
    (right : ∀ ⦃e a b⦄, S (.inr e) a b → Q a ∧ P b)
    (p : Chain S x y) (last : Q y) :
    ∃ b, Q b ∧ ∃ q : Chain R x b, ∃ tail : List (List E),
      tail.length = (p.edges.filterMap Sum.getRight?).length ∧
      q.edges ++ tail.flatten = p.edges.filterMap Sum.getLeft? ∧
      ∀ es ∈ tail, Segment R P Q es := by
  induction p with
  | nil => exact ⟨_,last,.nil _,[],rfl,rfl,by simp⟩
  | @cons a b c e step p ih =>
    obtain ⟨w,h,q,t,len,eq,all⟩ := ih last
    cases e with
    | inl e => exact ⟨w,h,.cons e (left step) q,t,len,congrArg (List.cons e) eq,all⟩
    | inr e =>
      obtain ⟨qa,pb⟩ := right step
      refine ⟨a,qa,.nil _,q.edges :: t,congrArg Nat.succ len,eq,?_⟩
      intro es m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨b,w,pb,h,q,rfl⟩
      exact all es m

theorem partition_by_markers [Fintype F] (f : F)
    (left : ∀ ⦃e a b⦄, S (.inl e) a b → R e a b)
    (right : ∀ ⦃e a b⦄, S (.inr e) a b → Q a ∧ P b)
    (disj : ∀ a, P a → Q a → False) (h : Eulerian S) :
    TrailPartition R P Q (Fintype.card F) := by
  classical
  obtain ⟨x,p,hp⟩ := h
  obtain ⟨a,b,ab,l,r,rfl⟩ := p.split_step (hp.2.1 (.inr f))
  let w := r.append l
  let es : List (E ⊕ F) := .inr f :: w.edges
  have perm : es.Perm (l.append (.cons (.inr f) ab r)).edges := by
    unfold es w
    rw [r.append_edges,l.append_edges,edges]
    exact List.perm_append_comm (l₁ := .inr f :: r.edges) (l₂ := l.edges)
  have nd := perm.nodup_iff.mpr hp.1
  have mem (e : E ⊕ F) := perm.mem_iff.mpr (hp.2.1 e)
  have card : (es.filterMap Sum.getRight?).length = Fintype.card F := by
    have nr : (es.filterMap Sum.getRight?).Nodup :=
      nd.filterMap (by rintro (i|i) (j|j) z <;> simp [Sum.getRight?]; grind)
    have full : (es.filterMap Sum.getRight?).toFinset = Finset.univ := by
      ext z
      exact iff_of_true (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨.inr z,mem _,rfl⟩))
        (Finset.mem_univ _)
    rw [← List.toFinset_card_of_nodup nr,full,Finset.card_univ]
  obtain ⟨qa,pb⟩ := right ab
  obtain ⟨u,qu,q,t,len,eq,all⟩ := w.split_markers left right qa
  have flat : (q.edges :: t).flatten = es.filterMap Sum.getLeft? := eq
  refine ⟨q.edges :: t,(congrArg Nat.succ len).trans card,?_,?_,?_⟩
  · rw [flat]
    exact nd.filterMap (by rintro (i|i) (j|j) z <;> simp [Sum.getLeft?]; grind)
  · intro e
    rw [flat]
    exact List.mem_filterMap.mpr ⟨.inl e,mem _,rfl⟩
  intro t' m
  have seg : Segment R P Q t' := by
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨b,u,pb,qu,q,rfl⟩
    exact all _ m
  refine ⟨?_,seg⟩
  obtain ⟨v,z,pv,qz,d,rfl⟩ := seg
  cases d with
  | nil => exact (disj _ pv qz).elim
  | cons => simp [edges]

end Xu.Chain
