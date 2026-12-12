import XuGraph.Chapter03.BranchFaces
import XuGraph.Chapter03.SmoothVertex

namespace Xu.UGraph
open Set
open scoped Classical
noncomputable section
variable {V E : Type*} {G : UGraph V E} {x y : V} {e : E}

def identifyEnds (n : x ≠ y) (u : V) : {v // v ≠ y} :=
  if h : u = y then ⟨x,n⟩ else ⟨u,h⟩

theorem identify_other (n : x ≠ y) {u : V} (h : u ≠ y) :
    identifyEnds n u = ⟨u,h⟩ := dif_neg h

theorem identify_self (n : x ≠ y) : identifyEnds n y = ⟨x,n⟩ := dif_pos rfl

theorem identify_val (n : x ≠ y) (u : {v // v ≠ y}) : identifyEnds n u.val = u :=
  identify_other n u.property

def contractEdge (G : UGraph V E) (e : E) (n : x ≠ y) (_ : G.ends e = s(x,y)) :
    UGraph {v // v ≠ y} {d // d ≠ e} :=
  ⟨⟨⟨x,n⟩⟩,fun d => (G.ends d.val).map (identifyEnds n)⟩

theorem contract_adj (n : x ≠ y) (i : G.ends e = s(x,y)) (u v : {z // z ≠ y}) :
    (G.contractEdge e n i).Adj u v ↔ ∃ a b d, d ≠ e ∧ G.ends d = s(a,b) ∧
      identifyEnds n a = u ∧ identifyEnds n b = v := by
  constructor
  · rintro ⟨d,h⟩
    change Sym2.map (identifyEnds n) (G.ends d.val) = s(u,v) at h
    rw [← G.at_pair,Sym2.map_mk,Sym2.eq_iff] at h
    rcases h with k|k
    · exact ⟨_,_,_,d.property,(G.at_pair d.val).symm,k⟩
    exact ⟨_,_,_,d.property,(G.at_pair d.val).symm.trans (Sym2.eq_swap),k.2,k.1⟩
  rintro ⟨a,b,d,q,h,rfl,rfl⟩
  exact ⟨⟨d,q⟩,congrArg (Sym2.map (identifyEnds n)) h⟩

theorem contract_distinct (n : x ≠ y) (i : G.ends e = s(x,y)) {u v : {z // z ≠ y}}
    (m : u ≠ v) : (G.contractEdge e n i).Adj u v ↔ G.Adj u.val v.val ∨
      u.val = x ∧ G.Adj y v.val ∨ v.val = x ∧ G.Adj y u.val := by
  rw [contract_adj]
  constructor
  · rintro ⟨a,b,d,_,p,rfl,rfl⟩
    by_cases h : a = y
    · subst a
      have k : b ≠ y := by rintro rfl;exact m rfl
      rw [identify_self, identify_other n k]
      exact .inr (.inl ⟨rfl,d,p⟩)
    rw [identify_other n h]
    by_cases k : b = y
    · subst b
      rw [identify_self]
      exact .inr (.inr ⟨rfl,G.adj_symm ⟨d,p⟩⟩)
    rw [identify_other n k]
    exact .inl ⟨d,p⟩
  have help (a b : V) (h : G.Adj a b) (p : identifyEnds n a = u)
      (q : identifyEnds n b = v) : ∃ a b d, d ≠ e ∧ G.ends d = s(a,b) ∧
      identifyEnds n a = u ∧ identifyEnds n b = v := by
    obtain ⟨d,k⟩ := h
    refine ⟨a,b,d,?_,k,p,q⟩
    rintro rfl
    apply m
    rw [← p,← q]
    rcases Sym2.eq_iff.mp (k.symm.trans i) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [identify_other n n,identify_self]
    rw [identify_other n n,identify_self]
  rintro (h|⟨a,h⟩|⟨a,h⟩)
  · exact help _ _ h (identify_val n u) (identify_val n v)
  · exact help _ _ h ((identify_self n).trans (Subtype.ext a.symm)) (identify_val n v)
  exact help _ _ (G.adj_symm h) (identify_val n u) ((identify_self n).trans (Subtype.ext a.symm))

theorem Planar.contract [Finite V] [Finite E] (p : G.Planar) (n : x ≠ y)
    (i : G.ends e = s(x,y)) : (G.contractEdge e n i).Planar := by
  obtain ⟨R,a⟩ := p.some.prepare
  let k : ∃ v, v ≠ y := ⟨x,n⟩
  let J := G.offVertex y k
  let x' : J.verts := ⟨x,n⟩
  obtain ⟨U,_,t⟩ := R.neighbors_on_face J (x := y) (fun h => h rfl)
  have tx := t x' (G.adj_symm ⟨e,i⟩)
  apply Planar.of_star (a.restrict J) x' (Function.Embedding.refl _)
  intro b c m w
  rcases (contract_distinct n i m).mp w with h|⟨g,h⟩|⟨g,h⟩
  · exact .inl ((G.drop_adj y k b c).mpr h)
  · have eq : b = x' := Subtype.ext g
    subst b
    exact .inr ⟨.inl rfl,U,tx,t c h⟩
  have eq : c = x' := Subtype.ext g
  subst c
  exact .inr ⟨.inr rfl,U,t b h,tx⟩

end
end Xu.UGraph
