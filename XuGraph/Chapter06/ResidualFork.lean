import XuGraph.Chapter06.MinimalLink

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace DGraph.Six

variable {V E A : Type*} {D : DGraph V E} {I J K : Finset E} {U S T : Set V}
  {x y z u v : V} {i j : E}

variable [DecidableEq E] {P Q : Finset E}

def room (D : DGraph V E) (I P : Finset E) (x : V) :=
  I.filter fun i => i ∈ P ∨ D.tail i ∉ comp D (I \ P) x

theorem room_mono (a : P ⊆ I) : P ⊆ room D I P x :=
  fun _ m => mem_filter.mpr ⟨a m,.inl m⟩

theorem retained (q : Q ⊆ room D I P x) (l : Link D (I \ P) x z) :
    Link D (I \ Q) x z := by
  intro S c b
  have a : Closed D (I \ P) (S ∩ comp D (I \ P) x) := by
    intro j m
    have h := closed_comp (x := x) (D := D) j m
    by_cases s : D.tail j ∈ comp D (I \ P) x
    · obtain ⟨i,w⟩ := mem_sdiff.mp m
      have k : j ∉ Q := fun e => (mem_filter.mp (q e)).2.elim w (· s)
      exact and_congr (c _ (mem_sdiff.mpr ⟨i,k⟩)) h
    simp [s,h.not.mp s]
  exact (l _ a ⟨b,mem_comp⟩).1

theorem extract_cross (m : j ∈ I) (b : x ∉ S)
    (t : Tight D P x y) (c : Closed D P S)
    (z : Cross D (S \ comp D (I \ P) x) j) :
    j ∈ room D I P x ∧ Cross D S j := by
  have k : j ∉ P := by
    intro h
    have v := t.hit c.compl (show x ∈ Sᶜ from b) _ h
    exact z (iff_of_false (fun g => v.1 g.1) (fun g => v.2 g.1))
  have e := closed_comp (x := x) (D := D) _ (mem_sdiff.mpr ⟨m,k⟩)
  refine ⟨mem_filter.mpr ⟨m,.inr ?_⟩,fun s => z (and_congr s (not_congr e))⟩
  intro h
  exact z (iff_of_false (fun g => g.2 h) (fun g => g.2 (e.mp h)))

theorem external_fork [Fintype V] (m : Multiple D I) (a : P ⊆ I) (t : Tight D P x y)
    (d : Link D I x u) (k : ¬Link D (I \ P) x u) :
    Fork D (room D I P x) u x y := by
  have n : u ≠ x := by rintro rfl; exact k .refl
  apply fork n (t.1.mono (room_mono a))
  intro S b v w
  by_contra! fail
  have c : Closed D P S := by
    intro i g
    by_contra p
    exact t.no_single v w ⟨g,p,fun j l r =>
      fail _ (room_mono a g) p _ (room_mono a l) r⟩
  obtain ⟨i,e,q,j,f,g,z⟩ := m.two (S := S \ comp D (I \ P) x) ⟨b,k⟩ (fun l => v l.1) d.symm
  obtain ⟨r,s⟩ := extract_cross e v t c q
  obtain ⟨l,o⟩ := extract_cross f v t c g
  exact z (fail _ r s _ l o)

def Route (D : DGraph V E) (I : Finset E) (U : Set V) (x y : V) (P : Finset E) :=
  x ∈ U ∧ y ∈ U ∧ x ≠ y ∧ P ⊆ I ∧ Link D P x y ∧ Link D (I \ P) x y

theorem grow (r : Route D I U x y P) (c : u ∈ U)
    (k : ¬Link D (I \ P) x u) (h : Fork D (room D I P x) u x y) :
    ∃ z Q, Route D I U z u Q ∧ comp D (I \ P) x ⊂ comp D (I \ Q) z := by
  obtain ⟨Q,f,K,l,b,p,q⟩ := h
  obtain ⟨a,d,_,_,_,g⟩ := r
  have s : K ⊆ I \ Q :=
    fun _ m => mem_sdiff.mpr ⟨(mem_filter.mp (l m)).1,disjoint_left.mp b.symm m⟩
  have t : Link D (I \ Q) x u := q.elim (fun e => e.symm.mono s)
    (fun e => (retained f g).trans (e.symm.mono s))
  have j : ∃ z, z ∈ U ∧ Link D (I \ P) x z ∧ Link D Q z u :=
    p.elim (fun e => ⟨x,a,.refl,e.symm⟩) (fun e => ⟨y,d,g,e.symm⟩)
  obtain ⟨z,e,o,link⟩ := j
  have m := (retained f o).symm
  have n : z ≠ u := by rintro rfl; contradiction
  exact ⟨z,Q,⟨e,c,n,Subset.trans f (filter_subset _ _),link,m.trans t⟩,
    fun _ w => m.trans (retained f w),fun sub => k (sub (show u ∈ comp D (I \ Q) z from m.trans t))⟩

theorem choose_path [Fintype V] [Fintype E] (m : Multiple D I) (active : ∃ u, Active D I U u) :
    ∃ x y P, Route D I U x y P ∧ Tight D P x y ∧
      ∀ u ∈ U, Link D I x u → Link D (I \ P) x u := by
  classical
  let R := univ.filter fun w : V × V × Finset E => Route D I U w.1 w.2.1 w.2.2
  let count := fun w : V × V × Finset E =>
    (univ.filter fun z => z ∈ comp D (I \ w.2.2) w.1).card
  have ne : R.Nonempty := by
    obtain ⟨x,a,y,b,c,l⟩ := active
    obtain ⟨P,t,g,d⟩ := m.fork c l
    exact ⟨(x,y,P),mem_filter.mpr ⟨mem_univ _,a,b,c,t,g,d⟩⟩
  obtain ⟨⟨x,y,P⟩,e,best⟩ := R.exists_max_image count ne
  have r : Route D I U x y P := (mem_filter.mp e).2
  obtain ⟨Q,s,t⟩ := r.2.2.2.2.1.tight
  have a : I \ P ⊆ I \ Q := by
    intro j b
    obtain ⟨k,w⟩ := mem_sdiff.mp b
    exact mem_sdiff.mpr ⟨k,fun h => w (s h)⟩
  have q : Route D I U x y Q := ⟨r.1,r.2.1,r.2.2.1,Subset.trans s r.2.2.2.1,t.1,
    r.2.2.2.2.2.mono a⟩
  refine ⟨x,y,Q,q,t,fun u h l => ?_⟩
  by_contra k
  obtain ⟨z,J,v,d⟩ := grow q h k (external_fork m q.2.2.2.1 t l k)
  apply (not_lt.mpr (best (z,u,J) (mem_filter.mpr ⟨mem_univ _,v⟩)))
  apply card_lt_card
  refine ⟨fun i f => mem_filter.mpr ⟨mem_univ _,d.1
    (Link.mono (show Link D (I \ P) x i from (mem_filter.mp f).2) a)⟩,fun sub => ?_⟩
  exact k (Link.mono (show Link D (I \ P) x u from (mem_filter.mp
    (sub (mem_filter.mpr ⟨mem_univ _,v.2.2.2.2.2⟩))).2) a)

end DGraph.Six

end
end Xu
