import XuGraph.Chapter06.SmallTriangleFree
import XuGraph.Chapter03.EdgeContraction

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {a b c d x y u v : V}

def threeSteps (G : UGraph V E) (x y : V) :=
  ∃ u v, G.Adj x u ∧ G.Adj u v ∧ G.Adj v y

noncomputable def diagonal (G : UGraph V E) (n : x ≠ y) :=
  (G.addEdge x y).contractEdge none n rfl

theorem diagonal_adj (n : x ≠ y) (u v : {w // w ≠ y}) :
    (G.diagonal n).Adj u v ↔ ∃ r s, G.Adj r s ∧ identifyEnds n r = u ∧ identifyEnds n s = v := by
  unfold diagonal
  rw [contract_adj]
  constructor
  · rintro ⟨r,s,_|e,k,h,p,q⟩
    · exact (k rfl).elim
    exact ⟨r,s,⟨e,h⟩,p,q⟩
  rintro ⟨r,s,⟨e,h⟩,p,q⟩
  exact ⟨r,s,some e,by simp,h,p,q⟩

theorem diagonal_pull (n : x ≠ y) (p : (G.diagonal n).Colorable 3) :
    G.Colorable 3 := by
  obtain ⟨f,t⟩ := p
  exact ⟨f ∘ identifyEnds n,fun u v e => t _ _ ((diagonal_adj n _ _).mpr ⟨u,v,e,rfl,rfl⟩)⟩

theorem identify_pair (n : x ≠ y) (h : identifyEnds n a = identifyEnds n b) :
    a = b ∨ a = x ∧ b = y ∨ a = y ∧ b = x := by
  by_cases i : a = y <;> by_cases j : b = y
  · exact .inl (i.trans j.symm)
  · subst a
    rw [identify_self,identify_other n j] at h
    exact .inr (.inr ⟨rfl,(congrArg Subtype.val h).symm⟩)
  · subst b
    rw [identify_other n i,identify_self] at h
    exact .inr (.inl ⟨congrArg Subtype.val h,rfl⟩)
  rw [identify_other n i,identify_other n j] at h
  exact .inl (congrArg Subtype.val h)

theorem NoTriangle.fixed_end (t : G.NoTriangle) (n : x ≠ y) (r : ¬ G.Adj x y)
    (ab : G.Adj a b) (ac : identifyEnds n a = identifyEnds n c)
    (bd : identifyEnds n b = identifyEnds n d) : a = c ∨ b = d := by
  rcases identify_pair n ac with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl h
  all_goals
    rcases identify_pair n bd with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inr h
    all_goals first | exact (t.irrefl _ ab).elim | exact (r ab).elim | exact (r (G.adj_symm ab)).elim

theorem NoTriangle.closed_three (t : G.NoTriangle) (n : x ≠ y) (r : ¬ G.threeSteps x y)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (ad : identifyEnds n a = identifyEnds n d) : False := by
  rcases identify_pair n ad with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · subst d
    exact t a b c ab (G.adj_symm cd) bc
  · exact r ⟨b,c,ab,bc,cd⟩
  exact r ⟨c,b,G.adj_symm cd,G.adj_symm bc,G.adj_symm ab⟩

theorem NoTriangle.diagonal (t : G.NoTriangle) (n : x ≠ y) (r : ¬ G.Adj x y)
    (k : ¬ G.threeSteps x y) : (G.diagonal n).NoTriangle := by
  intro l m w i j h
  obtain ⟨a,b,ab,rfl,rfl⟩ := (diagonal_adj n _ _).mp i
  obtain ⟨c,d,cd,ca,rfl⟩ := (diagonal_adj n _ _).mp j
  obtain ⟨u,v,uv,ub,vd⟩ := (diagonal_adj n _ _).mp h
  rcases t.fixed_end n r ab ca.symm ub.symm with ac|bu
  · subst c
    rcases t.fixed_end n r uv ub vd with e|e
    · subst u
      exact t.closed_three n k (G.adj_symm cd) ab uv vd.symm
    subst v
    exact t.closed_three n k (G.adj_symm ab) cd (G.adj_symm uv) ub.symm
  subst u
  rcases t.fixed_end n r cd ca vd.symm with e|e
  · subst c
    exact t.closed_three n k (G.adj_symm cd) ab uv vd.symm
  subst d
  exact t.closed_three n k ab uv (G.adj_symm cd) ca.symm

end Xu.UGraph
