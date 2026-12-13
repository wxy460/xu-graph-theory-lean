import XuGraph.Chapter06.CriticalSeparator
import XuGraph.Chapter01.EndBlock
import XuGraph.Chapter03.Connectors

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {S A B : Set V} {r t z : V}

structure Lobe (G : UGraph V E) (z : V) (S : Set V) (r : V) : Prop where
  away : z ∉ S
  root : r ∈ S
  extra : ∃ u ∈ S, u ≠ r
  connected : G.Joined S
  closed : ∀ x ∈ S, x ≠ r → ∀ y, G.Adj x y → y ≠ z → y ∈ S

theorem lobe_split (a : A ⊂ S) (b : B ⊂ S)
    (u : A ∪ B = S) (m : A ∩ B = {t}) (j : G.Joined A)
    (s : ∀ T ⊆ S, G.Robust T → T ⊆ A ∨ T ⊆ B) (n : z ∉ S)
    (bound : ∀ x ∈ A, x ∉ B → ∀ y, G.Adj x y → y ≠ z → y ∈ S) :
    G.Lobe z A t := by
  have both : t ∈ A ∩ B := m.symm ▸ mem_singleton t
  obtain ⟨v,w,l⟩ := exists_of_ssubset b
  refine ⟨fun i => n (a.1 i),both.1,⟨v,(show v ∈ A ∪ B from u.symm ▸ w).resolve_right l,
    fun e => l (e.symm ▸ both.2)⟩,j,?_⟩
  intro x i d y e k
  have p : x ∉ B := fun h => d (show x ∈ ({t} : Set V) from m ▸ (show x ∈ A ∩ B from ⟨i,h⟩))
  have h := bound x i p y e k
  have i' := insert_subset (a.1 i) (singleton_subset_iff.mpr h)
  exact ((s _ i' (G.robust_pair e)).resolve_right (fun f => p (f (.inl rfl)))) (.inr rfl)

theorem Lobe.remove [Finite V] (g : G.Robust univ) (l : G.Lobe z S r) :
    ∃ x ∈ S, x ≠ r ∧ G.Adj z x ∧ G.Joined (S \ {x}) := by
  induction S using WellFounded.induction (measure (fun T : Set V => T.ncard)).wf generalizing r with
  | h S ih =>
    by_cases ok : G.Robust S
    · obtain ⟨x,i,d⟩ := l.extra
      have zr : z ≠ r := fun e => l.away (e.symm ▸ l.root)
      obtain ⟨a,v,u,b,_,p,e⟩ := (g.2.2 r).exit ⟨trivial,d⟩ ⟨trivial,zr⟩ i l.away
      obtain rfl : b = z := by_contra fun f => p (l.closed a v u.2 b e f)
      exact ⟨a,v,u.2,G.adj_symm e,ok.2.2 a⟩
    have split := G.split_joined l.connected ⟨r,l.root⟩ ok
    have choose (A B : Set V) (t : V) (j : G.Joined A) (w : G.Joined B)
        (a : A ⊂ S) (b : B ⊂ S) (u : A ∪ B = S) (m : A ∩ B = {t})
        (s : ∀ T ⊆ S, G.Robust T → T ⊆ A ∨ T ⊆ B) (f : r ∈ B) :
        ∃ x ∈ S, x ≠ r ∧ G.Adj z x ∧ G.Joined (S \ {x}) := by
      have ll := lobe_split a b u m j s l.away (fun x i p =>
        l.closed x (a.1 i) (fun e => p (e.symm ▸ f)))
      obtain ⟨x,i,d,e,h⟩ := ih A (ncard_lt_ncard a) ll
      have nb : x ∉ B := fun o => d (show x ∈ ({t} : Set V) from
        m ▸ (show x ∈ A ∩ B from ⟨i,o⟩))
      have both : t ∈ A ∩ B := by rw [m];exact rfl
      have eq : S \ {x} = (A \ {x}) ∪ B := by
        rw [← u]
        ext v
        simp only [mem_union,mem_diff,mem_singleton_iff]
        grind
      refine ⟨x,a.1 i,fun c => nb (c.symm ▸ f),e,?_⟩
      rw [eq]
      exact h.of_inter w ⟨t,⟨both.1,d.symm⟩,both.2⟩
    obtain ⟨A,B,t,j,w,a,b,u,m,s⟩ := split
    rcases (show r ∈ A ∪ B from u.symm ▸ l.root) with f|f
    · exact choose B A t w j b a ((union_comm _ _).trans u)
        ((inter_comm _ _).trans m) (fun T p q => (s T p q).symm) f
    exact choose A B t j w a b u m s f

def BrooksPair (G : UGraph V E) (z x y : V) :=
  x ≠ y ∧ G.Adj z x ∧ G.Adj z y ∧ ¬ G.Adj x y ∧ G.Joined ({x,y} : Set V)ᶜ

theorem Robust.brooks_split [Finite V] (g : G.Robust univ) (l : G.Loopless)
    (many : ∀ x y, ∃ w, G.Adj z w ∧ w ≠ x ∧ w ≠ y) (bad : ¬G.Robust {z}ᶜ) :
    ∃ x y, G.BrooksPair z x y := by
  have h : G.Joined {z}ᶜ := by
    rw [show ({z}ᶜ : Set V) = univ \ {z} by ext;simp]
    exact g.2.2 z
  obtain ⟨v,e,_⟩ := many z z
  obtain ⟨A,B,t,j,w,a,b,u,m,s⟩ := G.split_joined h ⟨v,(l.ne e).symm⟩ bad
  have na : G.Lobe z A t := lobe_split a b u m j s (fun i => i rfl)
    (fun _ _ _ _ _ d => d)
  have nb : G.Lobe z B t := lobe_split b a ((union_comm _ _).trans u)
    ((inter_comm _ _).trans m) w (fun T p q => (s T p q).symm) (fun i => i rfl)
    (fun _ _ _ _ _ d => d)
  obtain ⟨x,ix,dx,ex,r⟩ := na.remove g
  obtain ⟨y,iy,dy,ey,p⟩ := nb.remove g
  have xa : x ∉ B := fun o => dx (show x ∈ ({t} : Set V) from
    m ▸ (show x ∈ A ∩ B from ⟨ix,o⟩))
  have yb : y ∉ A := fun o => dy (show y ∈ ({t} : Set V) from
    m ▸ (show y ∈ A ∩ B from ⟨o,iy⟩))
  have zn := l.ne ex
  have zm := l.ne ey
  refine ⟨x,y,fun d => xa (d.symm ▸ iy),ex,ey,
    fun f => yb (na.closed _ ix dx _ f zm.symm),?_⟩
  let U := (A \ {x}) ∪ (B \ {y})
  have q : G.Joined U := r.of_inter p ⟨t,⟨na.root,dx.symm⟩,nb.root,dy.symm⟩
  have iff' (d) : d ∈ U ↔ d ≠ z ∧ d ≠ x ∧ d ≠ y := by
    have hu : d ∈ A ∨ d ∈ B ↔ d ≠ z := by
      rw [← mem_union,u]
      rfl
    simp only [U,mem_union,mem_diff,mem_singleton_iff]
    grind
  obtain ⟨w,ew,wx,wy⟩ := many x y
  have eq : ({x,y} : Set V)ᶜ = insert z U := by
    ext d
    simp only [mem_compl_iff,mem_insert_iff,mem_singleton_iff,iff']
    grind
  rw [eq]
  exact q.insert ⟨z,rfl,w,(iff' w).mpr ⟨(l.ne ew).symm,wx,wy⟩,ew⟩

theorem Robust.brooks_pair [Finite V] (g : G.Robust univ) (s : G.Simple)
    (n : ¬G.Complete) (many : ∀ x y, ∃ w, G.Adj z w ∧ w ≠ x ∧ w ≠ y) :
    ∃ v x y, G.BrooksPair v x y := by
  have l : G.Loopless := s.1
  by_cases full : ∀ y, z ≠ y → G.Adj z y
  · have p : ¬∀ x y, x ≠ y → G.Adj x y := fun t => n ⟨s,t⟩
    push Not at p
    obtain ⟨x,y,d,u⟩ := p
    have zx : z ≠ x := by rintro rfl;exact u (full y d)
    have zy : z ≠ y := by rintro rfl;exact u (G.adj_symm (full x d.symm))
    refine ⟨z,x,y,d,full x zx,full y zy,u,?_⟩
    intro P f a i b j
    have t : z ∈ ({x,y} : Set V)ᶜ := by simp [zx,zy]
    have v (w) (m : w ∈ ({x,y} : Set V)ᶜ) : P z ↔ P w := by
      by_cases e : z = w
      · rw [e]
      exact f _ t _ m (full w e)
    exact (v b j).mp ∘ (v a i).mpr
  by_cases r : G.Robust {z}ᶜ
  · push Not at full
    obtain ⟨x,d,p⟩ := full
    obtain ⟨a,e,_⟩ := many x x
    obtain ⟨v,ev,_,y,i,k,t⟩ := r.2.1.exit (A := {w | G.Adj z w})
      (x := a) (y := x) (l.ne e).symm d.symm e p
    refine ⟨v,z,y,Ne.symm i,G.adj_symm ev,t,k,?_⟩
    rw [show ({z,y} : Set V)ᶜ = {z}ᶜ \ {y} by ext;simp]
    exact r.2.2 y
  exact ⟨z,g.brooks_split l many r⟩

end Xu.UGraph
