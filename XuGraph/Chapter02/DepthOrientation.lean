import XuGraph.Chapter02.DepthTree

namespace Xu.DepthTree
open Finset

variable {V E : Type*} {G : UGraph V E} {r x y z : V} {p : V → V} {d : V → ℕ}
  {D : DGraph V E} {F : Finset E}

def Towards (r : V) (p : V → V) (x y : V) :=
  Child r p x y ∨ (Anc r p y x ∧ ¬ Child r p y x)

def Follows (r : V) (p : V → V) (D : DGraph V E) (F : Finset E) :=
  ∀ ⦃e x y⦄, D.ends e = (x,y) →
    (e ∈ F ∧ Child r p x y) ∨ (e ∉ F ∧ Anc r p y x ∧ ¬ Child r p y x)

theorem direct [Fintype E] (comp : ∀ x y, G.Adj x y → Anc r p x y ∨ Anc r p y x) :
    ∃ (D : DGraph V E) (F : Finset E), G.IsOrientation D ∧ Follows r p D F := by
  classical
  have each (e : E) : ∃ q : V × V, s(q.1,q.2) = G.ends e ∧ Towards r p q.1 q.2 := by
    obtain ⟨⟨u,v⟩,a⟩ := Sym2.mk_surjective (G.ends e)
    change s(u,v) = G.ends e at a
    have b := (Sym2.eq_swap ..).trans a
    by_cases f : Child r p u v
    · exact ⟨(u,v),a,Or.inl f⟩
    by_cases t : Child r p v u
    · exact ⟨(v,u),b,Or.inl t⟩
    rcases comp u v ⟨e,a.symm⟩ with w|w
    · exact ⟨(v,u),b,Or.inr ⟨w,f⟩⟩
    exact ⟨(u,v),a,Or.inr ⟨w,t⟩⟩
  choose q a t using each
  let D : DGraph V E := ⟨G.vertices,q⟩
  let F := univ.filter fun e => Child r p (q e).1 (q e).2
  refine ⟨D,F,UGraph.ext (funext a),?_⟩
  intro e u v eq
  have k := t e
  change q e = (u,v) at eq
  rw [eq] at k
  have iff : e ∈ F ↔ Child r p u v := by simp [F,eq]
  by_cases m : e ∈ F
  · exact .inl ⟨m,iff.mp m⟩
  exact .inr ⟨m,k.resolve_left (mt iff.mpr m)⟩

theorem Follows.down (f : Follows r p D F) (h : Levels G r p d) (o : G.IsOrientation D)
    (a : Child r p x y) : (D.onEdges F).Arc x y := by
  have adj : G.Adj x y := a.2 ▸ (h.2 y a.1).1
  rw [← show D.underlying = G from o,D.underlying_adj] at adj
  rcases adj with ⟨e,b⟩ | ⟨e,b⟩
  · rcases f b with ⟨m,_⟩|⟨_,w,_⟩
    · exact ⟨⟨e,m⟩,b⟩
    have := h.above w
    have := h.rise a
    omega
  rcases f b with ⟨_,u⟩|⟨_,_,n⟩
  · have := h.rise a
    have := h.rise u
    omega
  exact (n a).elim

theorem Follows.reaches (f : Follows r p D F) (h : Levels G r p d) (o : G.IsOrientation D)
    (a : Anc r p x y) : (D.onEdges F).Reaches x y :=
  Relation.ReflTransGen.mono (fun _ _ t => f.down h o t) a

theorem Follows.spanning [Fintype V] (f : Follows r p D F) (h : Levels G r p d)
    (o : G.IsOrientation D) (s : G.Simple) : D.SpanningOutTree r F := by
  classical
  have e : D.underlying = G := o
  have simple : D.underlying.Simple := e.symm ▸ s
  have ch (i : F) : Child r p (D.tail i) (D.head i) :=
    ((f (e := i) (x := D.tail i) (y := D.head i) rfl).resolve_right
      fun v => v.1 i.property).2
  let target := fun i : F => (⟨D.head i,(ch i).1⟩ : {v // v ≠ r})
  have inj : Function.Injective target := by
    intro i j eq
    have b : D.head i = D.head j := congrArg Subtype.val eq
    have a : D.tail i = D.tail j := (ch i).2.symm.trans ((congrArg p b).trans (ch j).2)
    apply Subtype.ext
    apply simple.2
    change s(D.tail i,D.head i) = s(D.tail j,D.head j)
    rw [a,b]
  have count := Fintype.card_le_of_injective target inj
  rw [Fintype.card_coe,Fintype.card_subtype_compl (fun v => v = r)] at count
  simp only [Fintype.card_unique] at count
  have all (y) := f.reaches h o (h.from_root y)
  have reach (y) : (D.onEdges F).related.r r y :=
    Relation.ReflTransGen.mono (r := (D.onEdges F).Arc) (p := (D.onEdges F).Adj)
      (fun _ _ a => Or.inl a) (all y)
  have c : (D.onEdges F).Connected := fun u v =>
    (D.onEdges F).related.trans ((D.onEdges F).related.symm (reach u)) (reach v)
  have pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr G.vertices
  exact ⟨D.underlying.small_span ((D.onEdges F).connected_underlying.mp c)
    (show F.card + 1 ≤ Fintype.card V by omega),all⟩

theorem exists_orientation [Fintype V] [Fintype E] (G : UGraph V E)
    (s : G.Simple) (c : G.Connected) (r : V) :
    ∃ (D : DGraph V E) (F : Finset E), ∃ p d, G.IsOrientation D ∧ D.SpanningOutTree r F ∧
      Levels G r p d ∧ Follows r p D F := by
  obtain ⟨p,d,h,opt⟩ := maximal G r c
  have comp (x y) (a : G.Adj x y) : Anc r p x y ∨ Anc r p y x := by
    rcases le_total (d x) (d y) with le|le
    · exact Or.inl (no_cross h opt a le)
    exact Or.inr (no_cross h opt (G.adj_symm a) le)
  obtain ⟨D,F,o,f⟩ := direct comp
  exact ⟨D,F,p,d,o,f.spanning h o s,h,f⟩

end Xu.DepthTree
