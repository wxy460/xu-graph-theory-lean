import XuGraph.Chapter04.GreedyPairs
import XuGraph.Chapter01.Kings

namespace Xu.UGraph.Pairing
open Finset
variable {V E : Type*} {G : UGraph V E} {x y a b u v : V} {e : E} (P : G.Pairing x y)

def Owns (a u : V) := u = a ∨ u = P.far a

def Unmatched (a : V) := G.Remote x y a ∧ ¬ G.Adj a (P.far a)

def Middle (a u v : V) := u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y ∧ P.Owns a u ∧
  (P.Owns a v ∨ P.Unmatched a ∧ ∀ b, P.Unmatched b → ¬ P.Owns b v)

def Uses (a : V) (e : E) := G.ends e = s(x,a) ∨ G.ends e = s(P.far a,y) ∨
  ∃ u v, G.ends e = s(u,v) ∧ P.Middle a u v

theorem distinct (i : G.Adj x a) (j : G.Adj x b) (d : a ≠ b) :
    ¬P.Owns a b ∧ ¬P.Owns a (P.far b) := by
  have q : b ≠ P.far a := by
    intro z
    have t : G.Adj y b := z.symm ▸ P.target a i
    exact d (P.unique a b i j (z.symm.trans (P.shared b j t).symm))
  have r : P.far b ≠ a := by
    intro z
    have t : G.Adj y a := z ▸ P.target b j
    exact d (P.unique a b i j ((P.shared a i t).trans z.symm))
  exact ⟨fun k => k.elim d.symm q,fun k => k.elim r (fun z => d (P.unique a b i j z.symm))⟩

theorem conflict (i : G.Adj x a) (j : G.Adj x b) (d : a ≠ b)
    (p : P.Owns a u) (q : P.Owns b u) : False := by
  rcases q with rfl|rfl
  · exact (P.distinct i j d).1 p
  exact (P.distinct i j d).2 p

theorem middle_conflict (i : G.Adj x a) (j : G.Adj x b) (d : a ≠ b)
    (p : P.Middle a u v) {r s} (q : P.Middle b r s) (h : s(u,v) = s(r,s)) : False := by
  obtain ⟨_,_,_,_,u1,v1⟩ := p
  obtain ⟨_,_,_,_,r1,s1⟩ := q
  rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact P.conflict i j d u1 r1
  rcases v1 with h|⟨_,h⟩
  · exact P.conflict i j d h r1
  rcases s1 with t|⟨t,_⟩
  · exact P.conflict i j d u1 t
  exact h b t r1

theorem free (i : G.Adj x a) (j : G.Adj x b) (d : a ≠ b) (xy : x ≠ y)
    (p : P.Uses a e) (q : P.Uses b e) : False := by
  have c := P.direct a i
  have k := P.direct b j
  have n : P.far a ≠ P.far b := fun t => d (P.unique _ _ i j t)
  rcases p with p|p|⟨u,v,p,m⟩ <;> rcases q with q|q|⟨r,s,q,g⟩ <;>
    have z := Sym2.eq_iff.mp (p.symm.trans q)
  · grind
  · grind
  · exact z.elim (fun a => g.1 a.1.symm) (fun a => g.2.2.1 a.1.symm)
  · grind
  · grind
  · exact z.elim (fun a => g.2.2.2.1 a.2.symm) (fun a => g.2.1 a.2.symm)
  · exact z.elim (fun a => m.1 a.1) (fun a => m.2.2.1 a.2)
  · exact z.elim (fun a => m.2.2.2.1 a.2) (fun a => m.2.1 a.1)
  exact P.middle_conflict i j d m g (p.symm.trans q)

theorem detour (i : P.Unmatched a) (t : G.Adj a v) (w : G.Adj v (P.far a))
    (b) (j : P.Unmatched b) : ¬ P.Owns b v := by
  rintro (rfl|rfl)
  · exact P.maximal _ a j.1 i.1 j.2 i.2 w
  exact P.maximal a b i.1 j.1 i.2 j.2 t

theorem candidate (s : G.Simple) (hd : G.diameter ≤ 2) (i : G.Adj x a) :
    ∃ p : G.Walk x y, p.length ≤ 4 ∧ ∀ e ∈ p.edges, P.Uses a e := by
  obtain ⟨e,t⟩ := i
  have i : G.Adj x a := ⟨e,t⟩
  by_cases u : a = y
  · subst a
    exact ⟨.cons e t (.nil _),show 1 ≤ 4 from by decide,by simp [Chain.edges,Uses,t]⟩
  obtain ⟨g,k⟩ := G.adj_symm (P.target a i)
  by_cases m : G.Adj y a
  · rw [P.shared _ i m] at k
    refine ⟨.cons e t (.cons g k (.nil _)),show 2 ≤ 4 from by decide,?_⟩
    simp [Chain.edges,Uses,t,k,P.shared _ i m]
  have r : G.Remote x y a := ⟨i,u,m⟩
  have z := P.remote _ r
  have b := (G.avoid_self s i).symm
  have c := (G.avoid_self s z.1).symm
  by_cases f : G.Adj a (P.far a)
  · obtain ⟨l,h⟩ := f
    refine ⟨.cons e t (.cons l h (.cons g k (.nil _))),show 3 ≤ 4 from by decide,?_⟩
    simp only [Chain.edges,List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl|rfl)
    · exact .inl t
    · exact .inr (.inr ⟨_,_,h,b,u,z.2.1,c,.inl rfl,.inl (.inr rfl)⟩)
    exact .inr (.inl k)
  have ne : a ≠ P.far a := fun h => m (h.symm ▸ z.1)
  have near := Chain.distance_two.mp (Chain.diameter_le.mp hd a (P.far a))
  obtain ⟨v,⟨l,h⟩,⟨j,o⟩⟩ := (near.resolve_left ne).resolve_left f
  have left : G.Adj a v := ⟨l,h⟩
  have right : G.Adj v (P.far a) := ⟨j,o⟩
  have vx : v ≠ x := fun y => z.2.2 (y ▸ right)
  have vy : v ≠ y := fun t => m (t ▸ G.adj_symm left)
  have gap := P.detour ⟨r,f⟩ left right
  refine ⟨.cons e t (.cons l h (.cons j o (.cons g k (.nil _)))),le_rfl,?_⟩
  simp only [Chain.edges,List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl|rfl|rfl|rfl)
  · exact .inl t
  · exact .inr (.inr ⟨_,_,h,b,u,vx,vy,.inl rfl,.inr ⟨⟨r,f⟩,gap⟩⟩)
  · exact .inr (.inr ⟨_,_,o.trans (Sym2.eq_swap ..),z.2.1,c,vx,vy,.inr rfl,.inr ⟨⟨r,f⟩,gap⟩⟩)
  exact .inr (.inl k)

end Xu.UGraph.Pairing
