import XuGraph.Chapter06.PaintBridge

namespace Xu.UGraph
open Set
open scoped Classical
noncomputable section
variable {V E W F : Type} {G : UGraph V E} {H : UGraph W F} {r x y z : V} {k : ℕ}

open Cluster

structure SquareBoundary (G : UGraph V E) (S : Set V) (a b c d : V) : Prop where
  cover : S = {a,b,c,d}
  ab : G.Adj a b
  bc : G.Adj b c
  cd : G.Adj c d
  da : G.Adj d a
  ac : a ≠ c
  bd : b ≠ d
  gap : ¬ G.Adj a c
  gap' : ¬ G.Adj b d

variable {S T U : Set V} {a b c d : V}

namespace SquareBoundary
variable (q : G.SquareBoundary S a b c d)
include q

theorem turn : G.SquareBoundary S b a d c :=
  ⟨by rw [q.cover];ext; simp only [mem_insert_iff,mem_singleton_iff];tauto,
    G.adj_symm q.ab,G.adj_symm q.da,G.adj_symm q.cd,G.adj_symm q.bc,q.bd,q.ac,q.gap',q.gap⟩

theorem mem : a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S := by rw [q.cover];simp

theorem cross [Finite V] [Finite E] (p : G.Planar) (e : G.Cap S T)
    {f : V → Fin 4} (k : G.ProperOn T f) (u : f a = f c) (v : f b = f d) :
    Cap.Separated G T a b c d ∨ Cap.Separated G T b a d c := by
  by_contra! g
  obtain ⟨ma,mb,mc,md⟩ := q.mem
  have ax := e.sub ma
  have bx := e.sub mb
  have cx := e.sub mc
  have dx := e.sub md
  have t := k a ax b bx q.ab
  obtain ⟨i,j,ia,ib,ja,jb,ij⟩ := (show ∀ (x y : Fin 4), ∃ i j : Fin 4,
    i ≠ x ∧ i ≠ y ∧ j ≠ x ∧ j ≠ y ∧ i ≠ j by decide +kernel) (f a) (f b)
  obtain ⟨A,h,r,m⟩ := Cap.branch ax q.ac (Cap.need_chain k ax u v t ia ib g.2)
  obtain ⟨B,l,w,n⟩ := Cap.branch bx q.bd (Cap.need_chain k bx v u t.symm jb ja g.1)
  have dis : Disjoint A.carrier B.carrier := by
    apply disjoint_left.mpr
    intro z y z'
    rcases (m _ y).2.2 with p|p <;> rcases (n _ z').2.2 with o|o
    · exact t (p.symm.trans o)
    · exact ja (o.symm.trans p)
    · exact ib (p.symm.trans o)
    exact ij (p.symm.trans o)
  have ad : d ∉ A.carrier := fun z => (m _ z).2.2.elim
    (fun y => t (v.trans y).symm) (fun y => ib (v.trans y).symm)
  have cb : c ∉ B.carrier := fun z => (n _ z).2.2.elim
    (fun y => t (u.trans y)) (fun y => ja (u.trans y).symm)
  exact p.no_wagner.1 (five (A := e.hub) (B := A) (C := B) (D := one G c) (F := one G d)
    ⟨e.off.mono_right (fun _ z => (m _ z).1),(e.meet a ma).mono Subset.rfl (singleton_subset_iff.mpr h)⟩
    ⟨e.off.mono_right (fun _ z => (n _ z).1),(e.meet b mb).mono Subset.rfl (singleton_subset_iff.mpr l)⟩
    ⟨e.off.mono_right (singleton_subset_iff.mpr cx),e.meet c mc⟩
    ⟨e.off.mono_right (singleton_subset_iff.mpr dx),e.meet d md⟩
    ⟨dis,a,h,b,l,q.ab⟩ ⟨disjoint_singleton_right.mpr (fun z => (m _ z).2.1 rfl),r⟩
    ⟨disjoint_singleton_right.mpr ad,a,h,d,rfl,G.adj_symm q.da⟩
    ⟨disjoint_singleton_right.mpr cb,b,l,c,rfl,q.bc⟩
    ⟨disjoint_singleton_right.mpr (fun z => (n _ z).2.1 rfl),w⟩
    (linked_one (fun t => k c cx d dx q.cd (congrArg f t)) q.cd))

def Both (G : UGraph V E) (T : Set V) (a b c d : V) :=
  ∃ f : V → Fin 4, G.ProperOn T f ∧ f a = f c ∧ f b = f d

theorem one_or_both [Fintype V] [Fintype E] (m : G.MinimumFour) (e : G.Cap S T) :
    Cap.Separated G T a b c d ∨ Both G T a b c d := by
  obtain ⟨ma,_,mc,_⟩ := q.mem
  obtain ⟨f,p,u,_⟩ := m.pair e ma mc q.ac q.gap
  by_cases v : f b = f d
  · exact .inr ⟨f,p,u,v⟩
  exact .inl ⟨f,p,u,v⟩

theorem one [Fintype V] [Fintype E] (m : G.MinimumFour) (e : G.Cap S T) :
    Cap.Separated G T a b c d ∨ Cap.Separated G T b a d c := by
  rcases q.one_or_both m e with h|⟨f,k,u,v⟩
  · exact .inl h
  exact q.cross m.2.1 e k u v

end SquareBoundary

end

end Xu.UGraph
