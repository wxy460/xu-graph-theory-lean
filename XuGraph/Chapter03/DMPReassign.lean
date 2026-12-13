import XuGraph.Chapter03.DMPParts

namespace Xu.DMP
open Set
variable {W V A B P : Set ℕ} {x y : ℕ} {p r s t a : Route} {U Z : Set Edge} {F : Set Route}
  {i : Part W U} {q z : Part V Z} {φ : Part W U → Route}

def Legacy (F : Set Route) (i : Part W U) (φ : Part W U → Route)
    (r s t : Route) (x y : ℕ) (A B : Set ℕ) (q : Part V Z) (a : Route) :=
  ∃ j, i ≠ j ∧ q.val = j.val ∧ pins q = pins j ∧
    ((φ j = a ∧ a ∈ F) ∨
    (φ j = r ∧ ((a = s ∧ Kept x y A (pins i) (pins j)) ∨
      (a = t ∧ Kept x y B (pins i) (pins j)))))

theorem Legacy.symm (k : Legacy F i φ r s t x y A B q a) : Legacy F i φ r t s x y B A q a := by
  obtain ⟨j,m,u,b,h⟩ := k
  exact ⟨j,m,u,b,h.imp_right (fun z => ⟨z.1,z.2.symm⟩)⟩

theorem Fork.legacy (w : Fork r s t x y A B P) (d : Ear W i.val x p y)
    (v : V = W ∪ nodes (arc x p y)) (u : Z = U \ links (arc x p y))
    (f : Fits (insert r F) pins φ) (e : φ i = r) (q : Part V Z)
    (m : ¬q.val ⊆ i.val) : ∃ a, Legacy F i φ r s t x y A B q a := by
  obtain ⟨j,b⟩ := part_ancestor (show W ⊆ V by rw [v];exact subset_union_left)
    (show Z ⊆ U by rw [u];exact diff_subset) q
  have n : i ≠ j := by rintro rfl;contradiction
  have k := other_inside d n v u b
  have h := f.mem j
  rcases h with g|g
  · have c := f.pair i j n (e.trans g.symm)
    have hl := f.sits i
    have hr := f.sits j
    rw [e] at c hl;rw [g] at hr
    obtain ⟨a,b⟩ := part_tips d
    rcases w.parent.allocate c a b hr hl with l|l
    · exact ⟨s,j,n,k.1,k.2,.inr ⟨g,.inl ⟨rfl,l⟩⟩⟩
    exact ⟨t,j,n,k.1,k.2,.inr ⟨g,.inr ⟨rfl,l⟩⟩⟩
  exact ⟨φ j,j,n,k.1,k.2,.inl ⟨rfl,g⟩⟩

theorem Legacy.fit (k : Legacy F i φ r s t x y A B q a)
    (w : Fork r s t x y A B P) (f : Fits (insert r F) pins φ) :
    a ∈ insert s (insert t F) ∧ pins q ⊆ nodes a := by
  obtain ⟨j,_,_,g,m⟩ := k
  rw [g]
  rcases m with ⟨rfl,h⟩|⟨_,⟨rfl,h⟩|⟨rfl,h⟩⟩
  · exact ⟨.inr (.inr h),f.sits j⟩
  · exact ⟨.inl rfl,by rw [w.first.cover];exact h.1.trans subset_union_left⟩
  exact ⟨.inr (.inl rfl),by rw [w.last.cover];exact h.1.trans subset_union_left⟩

theorem Legacy.pair (k : Legacy F i φ r s t x y A B q a)
    (l : Legacy F i φ r s t x y A B z a) (w : Fork r s t x y A B P)
    (f : Fits (insert r F) pins φ) (ns : s ∉ F) (nt : t ∉ F)
    (m : q ≠ z) : Compatible a (pins q) (pins z) := by
  have sub := (k.fit w f).2
  have sub' := (l.fit w f).2
  obtain ⟨j,_,v,g,h⟩ := k
  obtain ⟨j',_,v',g',h'⟩ := l
  have n : j ≠ j' := by rintro rfl; exact m (Subtype.ext (v.trans v'.symm))
  have eq : φ j = φ j' := by grind
  have ag : Agreement (φ j) a := by
    rcases h with ⟨e,_⟩|⟨e,⟨rfl,_⟩|⟨rfl,_⟩⟩
    · rw [e];exact self_agree _
    · rw [e];exact w.front
    rw [e];exact w.back
  rw [g] at sub;rw [g'] at sub';rw [g,g']
  exact (f.pair j j' n eq).change ag (f.sits j) (eq.symm ▸ f.sits j') sub sub'

theorem Legacy.mixed (k : Legacy F i φ r s t x y A B q s)
    (w : Fork r s t x y A B P) (f : Fits (insert r F) pins φ)
    (e : φ i = r) (ns : s ∉ F) (ne : s ≠ t)
    (hx : x ∈ pins i) (hy : y ∈ pins i)
    (m : pins z ⊆ pins i ∪ P) (v : pins z ⊆ nodes s) : Compatible s (pins z) (pins q) := by
  obtain ⟨j,u,_,g,h⟩ := k
  have a : φ j = r ∧ Kept x y A (pins i) (pins j) := by grind
  have b := f.pair i j u (e.trans a.1.symm)
  rw [g];rw [e] at b
  apply w.first.retain w.front _ hx hy b a.2
  · rw [w.first.cover] at v
    exact fun _ k => (m k).elim (fun l => (v k).imp_left (fun y => ⟨l,y⟩)) Or.inr
  rw [w.parent.cover];exact subset_union_left

end Xu.DMP
