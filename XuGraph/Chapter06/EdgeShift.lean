import XuGraph.Chapter06.EdgeExchange

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}
open Alternation
variable {S T : Set E} {i j : Fin k} {a b : V} {p : G.Walk a b}
variable {g : E} {u v w : V} {d : E → Fin k} {U : Set V}

noncomputable def paintEdge (c : E → Fin k) (e : E) (i : Fin k) (f : E) :=
  if f = e then i else c f

theorem Missing.restrict (m : G.Missing S c x i) (t : T ⊆ S) : G.Missing T c x i :=
  fun _ u => m (t u)

theorem EdgeProper.fill (h : G.EdgeProper (S \ {e}) c) (p : G.ends e = s(x,y))
    (m : G.Missing (S \ {e}) c x i) (n : G.Missing (S \ {e}) c y i) :
    G.EdgeProper S (paintEdge c e i) := by
  have out (v : V) (a : G.Inc e v) : G.Missing (S \ {e}) c v i := by
    rw [Inc,p,Sym2.mem_iff] at a
    rcases a with rfl|rfl
    · exact m
    exact n
  intro a u b v z l r t
  by_cases q : a = e
  · subst a
    by_contra f
    simp [paintEdge,Ne.symm f] at t
    exact out z l ⟨v,Ne.symm f⟩ r t.symm
  by_cases j : b = e
  · subst b
    simp [paintEdge,q] at t
    exact (out z r ⟨u,q⟩ l t).elim
  exact h ⟨u,q⟩ ⟨v,j⟩ l r (by simpa [paintEdge,q,j] using t)

theorem EdgeProper.shift (h : G.EdgeProper (S \ {e}) c) (p : G.ends e = s(x,y))
    (q : G.ends f = s(x,z)) (r : e ≠ f) (n : f ∈ S) (b : G.Missing (S \ {e}) c y (c f)) :
    G.EdgeProper (S \ {f}) (paintEdge c e (c f)) := by
  apply (h.mono (show (S \ {f}) \ {e} ⊆ S \ {e} from fun _ u => ⟨u.1.1,u.2⟩)).fill p
  · intro g a i t
    exact a.1.2 (h ⟨a.1.1,a.2⟩ ⟨n,r.symm⟩ i (by simp [Inc,q]) t)
  exact b.restrict fun _ a => ⟨a.1.1,a.2⟩

theorem Missing.shift (h : G.Missing (S \ {e}) c x i) (q : G.Inc f x) (m : f ∈ S \ {e}) :
    G.Missing (S \ {f}) (paintEdge c e (c f)) x i := by
  intro g a b
  rw [paintEdge]
  split
  · exact h m q
  next z => exact h ⟨a.1,z⟩ b

def FanStep (G : UGraph V E) (S : Set E) (e : E) (c : E → Fin k) (x u v : V) :=
  ∃ f ∈ S \ {e}, G.ends f = s(x,v) ∧ G.Missing (S \ {e}) c u (c f)

def FanReach (G : UGraph V E) (S : Set E) (e : E) (c : E → Fin k) (x y z : V) :=
  Relation.ReflTransGen (G.FanStep S e c x) y z

def FanShift (G : UGraph V E) (S : Set E) (e : E) (c : E → Fin k) (x : V) (U : Set V) (v : V) :=
  ∃ f ∈ S, G.ends f = s(x,v) ∧ ∃ d, G.EdgeProper (S \ {f}) d ∧
    (∀ i, G.Missing (S \ {e}) c x i → G.Missing (S \ {f}) d x i) ∧
    (∀ i, G.Missing (S \ {e}) c v i → G.Missing (S \ {f}) d v i) ∧
    ∀ g, d g ≠ c g → ∃ w ∈ U, G.ends g = s(x,w)

theorem FanShift.mono (h : G.FanShift S e c x U v) {T : Set V} (s : U ⊆ T) :
    G.FanShift S e c x T v := by
  obtain ⟨f,m,a,d,p,j,k,u⟩ := h
  refine ⟨f,m,a,d,p,j,k,fun g n => ?_⟩
  obtain ⟨w,i,r⟩ := u g n
  exact ⟨w,s i,r⟩

theorem FanShift.next (l : G.Loopless) (t : G.ends e = s(x,y)) (base : y ∈ U) (m : v ∈ U) (o : z ∉ U)
    (h : G.FanShift S e c x U v) (b : G.FanStep S e c x v z) :
    G.FanShift S e c x (insert z U) z := by
  obtain ⟨f,u,a,d,p,j,k,w⟩ := h
  obtain ⟨g,n,q,r⟩ := b
  have d₀ : v ≠ z := fun t => o (t ▸ m)
  have d₁ : z ≠ x := (l.ne ⟨g,q⟩).symm
  have ne : f ≠ g := by
    rintro rfl
    have s := a.symm.trans q
    simp [d₁.symm] at s
    exact d₀ s
  have same (i : E) (u : G.Inc i z) : d i = c i := by
    by_contra f
    obtain ⟨a,j,b⟩ := w i f
    simp [Inc,b,d₁] at u
    exact o (u.symm ▸ j)
  have hq : G.Missing (S \ {f}) d v (d g) := by
    rw [same g (by simp [Inc,q])]
    exact k _ r
  refine ⟨g,n.1,q,_,p.shift a q ne n.1 hq,
    fun i b => (j i b).shift (by simp [Inc,q]) ⟨n.1,ne.symm⟩,?_,?_⟩
  · intro i B b n₁ I
    have bf : b ≠ f := by rintro rfl; simp [Inc,a,d₁,d₀.symm] at I
    have be : b ≠ e := by
      rintro rfl
      have zy : z = y := by simpa [Inc,t,d₁] using I
      exact o (zy.symm ▸ base)
    rw [paintEdge,if_neg bf,same b I]
    exact B ⟨n₁.1,be⟩ I
  intro i a₁
  by_cases h : i = f
  · exact ⟨v,mem_insert_of_mem _ m,h.symm ▸ a⟩
  rw [paintEdge,if_neg h] at a₁
  obtain ⟨z',r',w'⟩ := w i a₁
  exact ⟨z',mem_insert_of_mem _ r',w'⟩

end Xu.UGraph
