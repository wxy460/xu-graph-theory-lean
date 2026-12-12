import XuGraph.Chapter01.TransitiveTournament

namespace Xu
variable {V E : Type*} {x y u v : V} {n : ℕ}

namespace DGraph
variable (D : DGraph V E)

theorem exit_arc (s : D.Strong) (S : Set V) (a : S.Nonempty) (b : Sᶜ.Nonempty) :
    ∃ x ∈ S, ∃ y ∉ S, D.Arc x y := by
  obtain ⟨e,he,hf⟩ := D.strong_iff_cut.mp s S a b
  exact ⟨D.tail e,he,D.head e,hf,e,rfl⟩

theorem arc_ne_tournament (t : D.Tournament) (h : D.Arc x y) : x ≠ y := by
  rintro rfl
  exact D.tournament_asymm t h h

theorem moon_triangle [Nontrivial V] (t : D.Tournament) (s : D.Strong) (u : V) :
    Chain.CycleAt D.step u 3 := by
  obtain ⟨z,hz⟩ := exists_ne u
  obtain ⟨w,hw,v,_,a⟩ := D.exit_arc s {u} ⟨u,rfl⟩ ⟨z,hz⟩
  obtain rfl : w = u := hw
  obtain ⟨x,hx,y,hy,b⟩ := D.exit_arc s {x | D.Arc w x} ⟨v,a⟩
    ⟨w,fun h => D.tournament_asymm t h h⟩
  change D.Arc w x at hx
  have xw := (D.arc_ne_tournament t hx).symm
  have xy := D.arc_ne_tournament t b
  have yw : y ≠ w := fun e => D.tournament_asymm t hx (e ▸ b)
  have c := (D.comparable t y w yw).resolve_right hy
  obtain ⟨e,he⟩ := hx
  obtain ⟨f,hf⟩ := b
  obtain ⟨g,hg⟩ := c
  refine ⟨.cons e he (.cons f hf (.cons g hg (.nil _))),D.directed_cycle _ (Nat.succ_pos _) ?_,rfl⟩
  change [x,y,w].Nodup
  simp [xy,xw,yw]

private theorem insert_or_propagate (t : D.Tournament) (p : D.DirectedWalk x y)
    (nd : p.vertices.tail.Nodup) (out : v ∉ p.vertices) :
    (∃ q : D.DirectedWalk x y, q.length = p.length+1 ∧ q.vertices.tail.Nodup ∧
      ∀ z ∈ q.vertices.tail, z = v ∨ z ∈ p.vertices.tail) ∨
    ((D.Arc x v → ∀ z ∈ p.vertices, D.Arc z v) ∧
      (∀ z ∈ p.vertices, D.Arc z v → D.Arc y v)) := by
  induction p with
  | nil =>
    right
    exact ⟨fun a z m => (List.mem_singleton.mp m).symm ▸ a,
      fun z m a => (List.mem_singleton.mp m) ▸ a⟩
  | @cons a b c e h p ih =>
    change p.vertices.Nodup at nd
    have vo : v ∉ p.vertices := fun m => out (List.mem_cons_of_mem _ m)
    have vb : v ≠ b := fun eq => vo (eq.symm ▸ p.start_mem)
    by_cases pre : D.Arc a v → D.Arc b v
    case neg =>
      push Not at pre
      obtain ⟨⟨f,hf⟩,bv⟩ := pre
      obtain ⟨g,hg⟩ := (D.comparable t v b vb).resolve_right bv
      exact .inl ⟨.cons f hf (.cons g hg p),rfl,List.nodup_cons.mpr ⟨vo,nd⟩,
        fun _ m => List.mem_cons.mp m⟩
    rw [p.first_tail] at nd
    have avoid := (List.nodup_cons.mp nd).1
    have rest := (List.nodup_cons.mp nd).2
    rcases ih rest vo with ⟨q,len,nq,sub⟩|⟨al,last⟩
    · left
      refine ⟨.cons e h q,congrArg Nat.succ len,?_,?_⟩
      · change q.vertices.Nodup
        rw [q.first_tail]
        apply List.nodup_cons.mpr
        refine ⟨fun m => ?_,nq⟩
        rcases sub b m with eq|mem
        · exact vb eq.symm
        exact avoid mem
      · change ∀ z ∈ q.vertices, z = v ∨ z ∈ p.vertices
        intro z m
        rw [q.first_tail] at m
        rcases List.mem_cons.mp m with rfl|m
        · exact .inr p.start_mem
        exact (sub _ m).imp_right List.mem_of_mem_tail
    right
    constructor
    · intro av z m
      rcases List.mem_cons.mp m with rfl|m
      · exact av
      exact al (pre av) z m
    · intro z m zv
      rcases List.mem_cons.mp m with rfl|m
      · exact last b p.start_mem (pre zv)
      exact last z m zv

theorem extend_moon [Fintype V] (t : D.Tournament) (s : D.Strong)
    (p : D.DirectedWalk u u) (hp : p.IsCycle) (lo : 3 ≤ p.length) (hi : p.length < Fintype.card V) :
    Chain.CycleAt D.step u (p.length+1) := by
  by_contra no
  have uniform (w : V) (out : w ∉ p.vertices) (z : V) (m : z ∈ p.vertices) :
      D.Arc u w ↔ D.Arc z w := by
    rcases D.insert_or_propagate t p hp.2.1 out with ⟨q,len,nd,_⟩|⟨a,b⟩
    · exact (no ⟨q,D.directed_cycle q (by omega) nd,len⟩).elim
    exact ⟨fun h => a h z m,b z m⟩
  obtain ⟨w,out⟩ := hp.outside hi
  obtain ⟨a,ha,b,hb,ab⟩ := D.exit_arc s {z | z ∈ p.vertices} ⟨u,p.start_mem⟩ ⟨w,out⟩
  let S := {z | z ∉ p.vertices ∧ D.Arc u z}
  obtain ⟨x,⟨hx,ux⟩,y,hy,xy⟩ := D.exit_arc s S ⟨b,hb,(uniform b hb a ha).mpr ab⟩
    ⟨u,fun h => h.1 p.start_mem⟩
  have yo : y ∉ p.vertices := fun m => D.tournament_asymm t xy ((uniform x hx y m).mp ux)
  have back (z : V) (hz : z ∈ p.vertices) : D.Arc y z :=
    (D.comparable t y z (fun eq => yo (eq.symm ▸ hz))).resolve_right
      (fun a => hy ⟨yo,(uniform y yo z hz).mpr a⟩)
  have ne := D.arc_ne_tournament t xy
  obtain ⟨e,he⟩ := ux
  obtain ⟨f,hf⟩ := xy
  cases p with
  | nil => exact (by decide : ¬ 3 ≤ 0) lo
  | @cons _ v _ _ _ q =>
    cases q with
    | nil => exact (by decide : ¬ 3 ≤ 1) lo
    | @cons _ z _ _ _ r =>
      have sub : r.vertices ⊆ u :: v :: r.vertices := fun _ m =>
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)
      obtain ⟨g,hg⟩ := back z (sub r.start_mem)
      apply no
      refine ⟨.cons e he (.cons f hf (.cons g hg r)),D.directed_cycle _ (Nat.succ_pos _) ?_,rfl⟩
      change (x :: y :: r.vertices).Nodup
      have nr : (v :: r.vertices).Nodup := hp.2.1
      exact List.nodup_cons.mpr ⟨fun m => (List.mem_cons.mp m).elim ne (fun n => hx (sub n)),
        List.nodup_cons.mpr ⟨fun m => yo (sub m),(List.nodup_cons.mp nr).2⟩⟩

theorem moon [Fintype V] (t : D.Tournament) (s : D.Strong) :
    Chain.VertexPancyclic D.step := by
  intro u n lo hi
  induction n,lo using Nat.le_induction with
  | base =>
    haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    exact D.moon_triangle t s u
  | succ n hn ih =>
    obtain ⟨p,hp,rfl⟩ := ih (by omega)
    exact D.extend_moon t s p hp hn hi

theorem walk_diameter_add_three [Fintype V] (t : D.Tournament) (s : D.Strong)
    (ord : 5 ≤ Fintype.card V) {d : ℕ} (hd : D.diameter = d) (x y : V) :
    ∃ p : D.DirectedWalk x y, p.length = d+3 := by
  have all : ∀ a b, Nonempty (Chain D.step a b) := fun a b => Chain.of_reach (s a b)
  have bound := ENat.coe_le_coe.mp (hd.ge.trans (Chain.diameter_bound all))
  obtain ⟨p,hp⟩ := Chain.distance_le_iff.mp ((Chain.distance_le_diameter D.step x y).trans hd.le)
  let k := d+3-p.length
  by_cases le : k ≤ Fintype.card V
  · obtain ⟨q,_,l⟩ := D.moon t s y k (by unfold k; omega) le
    refine ⟨p.append q,?_⟩
    rw [Chain.append_length,l]
    unfold k
    omega
  unfold k at le
  obtain ⟨q,_,l⟩ := D.moon t s y (d-p.length) (by omega) (by omega)
  obtain ⟨r,_,m⟩ := D.moon t s y 3 le_rfl (by omega)
  refine ⟨(p.append q).append r,?_⟩
  rw [Chain.append_length,Chain.append_length,l,m]
  omega

end DGraph
end Xu
