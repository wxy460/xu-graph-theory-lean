import XuGraph.Chapter03.DMPContinue

namespace Xu.DMP
open Set
variable {s : Stage} {g : Set Edge} {r p : Route} {e : Edge} {n : ℕ}

def On (s : Stage) (e : Edge) (r : Route) := r ∈ s.pool ∧ e ∈ rim r
def Twin (s : Stage) (e : Edge) :=
  ∃ r t, r ≠ t ∧ ∀ a, On s e a ↔ a = r ∨ a = t
def ConstantOnEdges (s : Stage) (P : Route → Prop) :=
  ∀ e r t, On s e r → On s e t → (P r ↔ P t)
def Linked (s : Stage) :=
  ∀ P, ConstantOnEdges s P → ∀ r ∈ s.pool, ∀ t ∈ s.pool, (P r ↔ P t)

namespace Insertion
variable (d : Insertion s p n)
include d

theorem fresh_on (w : Valid g s) (i : e ∈ links (arc d.x d.q d.y)) (a : Route) :
    On (s.insert p n) e a ↔ a = d.first ∨ a = d.last := by
  unfold On;rw [d.after]
  constructor
  · rintro ⟨t,m⟩
    rcases t with rfl|rfl|t
    · exact .inl rfl
    · exact .inr rfl
    exact (Set.disjoint_left.mp (w.unused _ (d.same t)) m (d.subset i)).elim
  rintro (rfl|rfl)
  · exact ⟨.inl rfl,by rw [d.new_first];exact .inr i⟩
  exact ⟨.inr (.inl rfl),by rw [d.new_last];exact .inl i⟩

theorem old_edge (w : Valid g s) (m : e ∉ links (arc d.x d.q d.y)) :
    (e ∈ rim d.r ↔ e ∈ rim d.first ∨ e ∈ rim d.last) ∧
    ¬ (e ∈ rim d.first ∧ e ∈ rim d.last) := by
  rw [d.prior,d.new_first,d.new_last]
  have h : e ∈ links (arc d.x d.l d.y) → e ∉ links (arc d.y d.h d.x) :=
    fun i => Set.disjoint_left.mp (d.three w).walls.1 i
  simp only [Set.mem_union]
  tauto

theorem replace_on (w : Valid g s) (m : e ∉ links (arc d.x d.q d.y)) :
    ∃ c, (c = d.first ∨ c = d.last) ∧
      ∀ a, On (s.insert p n) e a ↔ (a = c ∧ e ∈ rim d.r) ∨ (a ∈ d.restFaces ∧ e ∈ rim a) := by
  have k := d.old_edge w m
  let c := if e ∈ border d.first then d.first else d.last
  have v : c = d.first ∨ c = d.last := by dsimp only [c];split <;> simp
  have a1 : e ∈ rim d.first → c = d.first := fun i => if_pos i
  have a2 : e ∈ rim d.last → c = d.last := fun i => if_neg (fun m => k.2 ⟨m,i⟩)
  refine ⟨c,v,fun a => ?_⟩
  unfold On;rw [d.after]
  constructor
  · rintro ⟨h,t⟩
    rcases h with rfl|rfl|h
    · exact .inl ⟨(a1 t).symm,k.1.mpr (.inl t)⟩
    · exact .inl ⟨(a2 t).symm,k.1.mpr (.inr t)⟩
    exact .inr ⟨h,t⟩
  rintro (⟨rfl,h⟩|⟨h,t⟩)
  · rcases k.1.mp h with t|t
    · rw [a1 t];exact ⟨.inl rfl,t⟩
    rw [a2 t];exact ⟨.inr (.inl rfl),t⟩
  exact ⟨.inr (.inr h),t⟩

theorem other_iff (w : Valid g s) (a : Route) : a ∈ d.restFaces ↔ a ∈ s.pool ∧ a ≠ d.r := by
  have k := (List.nodup_cons.mp (d.perm.nodup_iff.mpr w.distinct)).1
  rw [d.before]
  exact ⟨fun v => ⟨.inr v,by rintro rfl; contradiction⟩,fun j => j.1.resolve_left j.2⟩

theorem twins (w : Valid g s) (a : ∀ e ∈ g, e ∉ s.rest → Twin s e) :
    ∀ e ∈ g, e ∉ (s.insert p n).rest → Twin (s.insert p n) e := by
  intro e h u
  by_cases k : e ∈ links (arc d.x d.q d.y)
  · exact ⟨_,_,(d.novel w).2.2,d.fresh_on w k⟩
  rw [d.remaining] at u
  obtain ⟨r,t,rt,g1⟩ := a e h (fun m => u ⟨m,k⟩)
  obtain ⟨c,i,b⟩ := d.replace_on w k
  have n : c ∉ s.pool := by rcases i with rfl|rfl; exact (d.novel w).1;exact (d.novel w).2.1
  have ir := ((g1 r).mpr (.inl rfl)).1
  have it := ((g1 t).mpr (.inr rfl)).1
  let f := fun x => if x = d.r then c else x
  refine ⟨f r,f t,?_,fun z => ?_⟩
  · dsimp [f];split <;> split <;> grind
  have s1 := g1 z
  have s2 := g1 d.r
  unfold On at s1 s2
  have r1 := d.member
  rw [b,d.other_iff w]
  dsimp only [f]
  split <;> split <;> grind

theorem linked (w : Valid g s) (a : Linked s) : Linked (s.insert p n) := by
  intro P v
  obtain ⟨e,k,_⟩ := links_start d.x d.y d.q
  have t := d.fresh_on w k
  have eq : P d.first ↔ P d.last := v e _ _ ((t _).mpr (.inl rfl)) ((t _).mpr (.inr rfl))
  let Q (r : Route) := if r = d.r then P d.first else P r
  have extend (z : Edge) (m : z ∉ links (arc d.x d.q d.y)) (r : Route) (j : On s z r) :
      ∃ b, On (s.insert p n) z b ∧ (Q r ↔ P b) := by
    obtain ⟨c,i,h⟩ := d.replace_on w m
    by_cases r1 : r = d.r
    · subst r
      refine ⟨c,(h c).mpr (.inl ⟨rfl,j.2⟩),?_⟩
      rcases i with rfl|rfl <;> simp [Q,eq]
    exact ⟨r,(h r).mpr (.inr ⟨(d.other_iff w r).mpr ⟨j.1,r1⟩,j.2⟩),by simp [Q,r1]⟩
  have q : ConstantOnEdges s Q := by
    intro f r t ir it
    have n1 : f ∉ links (arc d.x d.q d.y) :=
      fun l => Set.disjoint_left.mp (w.unused _ ir.1) ir.2 (d.subset l)
    obtain ⟨b,x,y⟩ := extend _ n1 r ir
    obtain ⟨c,u,g1⟩ := extend _ n1 t it
    exact y.trans ((v _ _ _ x u).trans g1.symm)
  have c (r) (m : r ∈ (s.insert p n).pool) : P r ↔ P d.first := by
    rw [d.after] at m
    rcases m with rfl|rfl|m
    · exact Iff.rfl
    · exact eq.symm
    have u := (d.other_iff w _).mp m
    simpa [Q,u.2] using a Q q r u.1 d.r d.member
  exact fun r i t j => (c r i).trans (c t j).symm

end Insertion
end Xu.DMP
