import XuGraph.Chapter01.OreLongestCycle
import XuGraph.Chapter01.Fan

namespace Xu
open Finset
variable {V E : Type*} {a b c x y u v : V} {R : E → V → V → Prop}

namespace Chain

theorem append_nil_right (q : Chain R a b) : q.append (.nil b) = q := by
  induction q with
  | nil => rfl
  | cons e h p ih => exact congrArg (Chain.cons e h) ih

theorem gap_tail (p : Chain R a b) (q : Chain R b c) (pos : 0 < p.length) :
    (p.append q).vertices.tail = p.interior ++ q.vertices := by
  rw [tail_append,p.last_of_tail pos,List.append_assoc,List.singleton_append,← q.first_tail]

theorem open_split (p : Chain R a b) (m : u ∈ p.vertices.dropLast) :
    ∃ l : Chain R a u, ∃ r : Chain R u b, p = l.append r ∧ 0 < r.length := by
  induction p with
  | nil => cases m
  | @cons x v z e s p ih =>
    have ne : p.vertices ≠ [] := by cases p <;> simp [vertices]
    rw [vertices,List.dropLast_cons_of_ne_nil ne,List.mem_cons] at m
    rcases m with rfl|m
    · exact ⟨.nil _,.cons e s p,rfl,Nat.succ_pos _⟩
    obtain ⟨l,r,eq,hr⟩ := ih m
    exact ⟨.cons e s l,r,congrArg (cons e s) eq,hr⟩

theorem split_inside (p : Chain R a b) (m : u ∈ p.interior) :
    ∃ l : Chain R a u, ∃ r : Chain R u b, p = l.append r ∧ 0 < l.length ∧ 0 < r.length := by
  cases p with
  | nil => cases m
  | cons e s p =>
    obtain ⟨l,r,eq,hr⟩ := p.open_split m
    exact ⟨.cons e s l,r,congrArg (cons e s) eq,Nat.succ_pos _,hr⟩

end Chain

namespace DGraph
variable {D : DGraph V E} {S : Finset V}

def ReturnTo (D : DGraph V E) (S : Finset V) (x b : V) :=
  ∃ p : D.DirectedWalk x b, ∀ v ∈ p.vertices, v ∈ S → v = b

theorem first_return (p : D.DirectedWalk x y) (m : y ∈ S) :
    ∃ b ∈ S, D.ReturnTo S x b := by
  induction p with
  | nil => exact ⟨_,m,.nil _,fun _ h _ => List.mem_singleton.mp h⟩
  | @cons a b c e s p ih =>
    by_cases ha : a ∈ S
    · exact ⟨_,ha,.nil _,fun _ h _ => List.mem_singleton.mp h⟩
    obtain ⟨d,md,q,h⟩ := ih m
    refine ⟨d,md,.cons e s q,fun v mv k => ?_⟩
    rcases List.mem_cons.mp mv with rfl|m
    · exact (ha k).elim
    exact h v m k

theorem ReturnTo.prepend (out : y ∉ S) (step : D.Arc y x) (ret : D.ReturnTo S x b) :
    D.ReturnTo S y b := by
  obtain ⟨e,s⟩ := step
  obtain ⟨p,h⟩ := ret
  refine ⟨.cons e s p,fun v mv k => ?_⟩
  rcases List.mem_cons.mp mv with rfl|m
  · exact (out k).elim
  exact h v m k

theorem return_arc (out : x ∉ S) (arc : D.Arc x b) : D.ReturnTo S x b :=
  ReturnTo.prepend out arc ⟨.nil _,fun _ h _ => List.mem_singleton.mp h⟩

def SameTour (C : D.DirectedWalk c c) (P : D.DirectedWalk a a) :=
  P.LongestCycle ∧ P.edges.Perm C.edges ∧ ∀ v, v ∈ P.vertices ↔ v ∈ C.vertices

variable {C : D.DirectedWalk c c} {L : D.DirectedWalk a b} {T : D.DirectedWalk b a}

theorem SameTour.shift (same : SameTour C (L.append T)) : SameTour C (T.append L) := by
  have len : (T.append L).length = (L.append T).length := by
    rw [Chain.append_length,Chain.append_length,add_comm]
  have p := same.1.1.2.1
  have m := same.2.1
  have e := same.1.1.2.2
  rw [Chain.tail_append] at p
  rw [Chain.Trail,Chain.append_edges] at e
  rw [Chain.append_edges] at m
  refine ⟨⟨⟨len.symm ▸ same.1.1.1,?_,?_⟩,fun k hk => (same.1.2 k hk).trans_eq len.symm⟩,?_,?_⟩
  · rw [Chain.tail_append]
    exact List.perm_append_comm.nodup_iff.mpr p
  · rw [Chain.Trail,Chain.append_edges]
    exact List.perm_append_comm.nodup_iff.mpr e
  · rw [Chain.append_edges]
    exact List.perm_append_comm.trans m
  intro v
  rw [← same.2.2,Chain.mem_append,Chain.mem_append,or_comm]

variable [DecidableEq V]

def Bypass (C : D.DirectedWalk c c) (L : D.DirectedWalk a b) (T : D.DirectedWalk b a)
    (x : V) :=
  SameTour C (L.append T) ∧ 0 < L.length ∧ x ∉ C.vertices ∧ D.Arc a x ∧
    D.ReturnTo C.vertices.toFinset x b

def GapLength (C : D.DirectedWalk c c) (k : ℕ) :=
  ∃ a b x, ∃ L : D.DirectedWalk a b, ∃ T : D.DirectedWalk b a, Bypass C L T x ∧ L.length = k

def MinGap (C : D.DirectedWalk c c) (L : D.DirectedWalk a b) (T : D.DirectedWalk b a) (x : V) :=
  Bypass C L T x ∧ ∀ k, GapLength C k → L.length ≤ k

theorem gap_exists (strong : D.Strong) (hc : C.LongestCycle) (out : ∃ y, y ∉ C.vertices) :
    ∃ k, GapLength C k := by
  obtain ⟨y,hy⟩ := out
  obtain ⟨e,ma,nx⟩ := D.strong_iff_cut.mp strong {v | v ∈ C.vertices}
    ⟨c,C.start_mem⟩ ⟨y,hy⟩
  let a := D.tail e
  let x := D.head e
  obtain ⟨w⟩ := Chain.of_reach (R := D.step) (strong x a)
  obtain ⟨b,mb,ret⟩ := first_return (S := C.vertices.toFinset) w (List.mem_toFinset.mpr ma)
  obtain ⟨l,r,eq⟩ := C.split_vertex (z := a) ma
  have same : SameTour C (r.append l) := SameTour.shift (by
    rw [← eq];exact ⟨hc,.refl _,fun v => Iff.rfl⟩)
  have ax : D.Arc a x := ⟨e,rfl⟩
  by_cases ab : a = b
  · subst b
    exact ⟨_,a,a,x,r.append l,.nil _,
      ⟨by rwa [Chain.append_nil_right],same.1.1.1,nx,ax,ret⟩,rfl⟩
  obtain ⟨p,q,h⟩ := (r.append l).split_vertex ((same.2.2 b).mpr (List.mem_toFinset.mp mb))
  rw [h] at same
  exact ⟨_,_,_,x,p,q,⟨same,Nat.pos_of_ne_zero (fun h => ab (p.zero_endpoints h)),nx,ax,ret⟩,rfl⟩

theorem minimum_gap (strong : D.Strong) (hc : C.LongestCycle) (out : ∃ y, y ∉ C.vertices) :
    ∃ a b x, ∃ L : D.DirectedWalk a b, ∃ T : D.DirectedWalk b a, MinGap C L T x := by
  classical
  have h := gap_exists strong hc out
  obtain ⟨a,b,x,L,T,t,k⟩ := Nat.find_spec h
  exact ⟨a,b,x,L,T,t,fun i m => k.trans_le (Nat.find_min' h m)⟩

omit [DecidableEq V] in
theorem SameTour.support (same : SameTour C (L.append T)) (pos : 0 < L.length) :
    L.interior.Nodup ∧ T.Simple ∧ List.Disjoint L.interior T.vertices ∧
    ∀ v, v ∈ C.vertices ↔ v ∈ L.interior ∨ v ∈ T.vertices := by
  have nd := same.1.1.2.1
  rw [Chain.gap_tail _ _ pos] at nd
  refine ⟨nd.of_append_left,nd.of_append_right,nd.disjoint,fun v => ?_⟩
  rw [← same.2.2,← List.mem_append,← Chain.gap_tail _ _ pos]
  exact ⟨same.1.1.mem_tail,List.mem_of_mem_tail⟩

theorem Bypass.bound (h : Bypass C L T x) (q : D.DirectedWalk b a) (nd : q.Simple)
    (sub : ∀ v ∈ q.vertices, v ∈ C.vertices) : q.length + 2 ≤ C.length := by
  obtain ⟨sc,_,out,⟨e,s⟩,p,hp⟩ := h
  obtain ⟨r,nr,sr,_⟩ := p.erase_repetitions
  have xb : x ≠ b := fun eq => out (eq.symm ▸ sub _ q.start_mem)
  have pos : r.length ≠ 0 := fun eq => xb (r.zero_endpoints eq)
  let w : D.DirectedWalk a a := .cons e s (r.append q)
  have simp : w.vertices.tail.Nodup := by
    change (r.append q).vertices.Nodup
    rw [Chain.append_vertices_full,List.nodup_append]
    refine ⟨nr,nd.tail,fun u m v n eq => ?_⟩
    have vu : v = b := hp v (eq ▸ sr.subset m)
      (List.mem_toFinset.mpr (sub v (List.mem_of_mem_tail n)))
    rw [Chain.Simple,q.first_tail,List.nodup_cons] at nd
    exact nd.1 (vu ▸ n)
  have cy := D.directed_cycle w (Nat.succ_pos _) simp
  have le := sc.1.2 _ ⟨a,w,cy,rfl⟩
  change (r.append q).length + 1 ≤ (L.append T).length at le
  have same : (L.append T).length = C.length := sc.2.1.length_eq
  rw [same,Chain.append_length] at le
  omega

theorem Bypass.gap_two (h : Bypass C L T x) : 2 ≤ L.length := by
  obtain ⟨_,nt,_,cover⟩ := h.1.support h.2.1
  have le := h.bound T nt fun v m => (cover v).mpr (.inr m)
  have len : (L.append T).length = C.length := h.1.2.1.length_eq
  rw [Chain.append_length] at len
  omega

theorem MinGap.no_shortcut (h : MinGap C L T x) (m : u ∈ L.interior) :
    ¬D.ReturnTo C.vertices.toFinset x u ∧
      ∀ y ∉ C.vertices, D.Arc u y → ¬D.ReturnTo C.vertices.toFinset y b := by
  obtain ⟨l,r,eq,pl,pr⟩ := L.split_inside m
  obtain ⟨⟨same,pos,out,ax,_⟩,min⟩ := h
  subst L
  have cycle : SameTour C (l.append (r.append T)) := by rwa [← Chain.append_assoc]
  rw [Chain.append_length] at min
  constructor
  · intro ret
    have le := min _ ⟨a,u,x,l,r.append T,⟨cycle,pl,out,ax,ret⟩,rfl⟩
    omega
  intro y ny uy ret
  have later := cycle.shift
  rw [Chain.append_assoc] at later
  have le := min _ ⟨u,b,y,r,T.append l,⟨later,pr,ny,uy,ret⟩,rfl⟩
  omega

theorem MinGap.nonadjacent (h : MinGap C L T x) (m : u ∈ L.interior) : ¬D.Adj x u := by
  obtain ⟨left,right⟩ := h.no_shortcut m
  rintro (arc|arc)
  · exact left (return_arc (List.mem_toFinset.not.mpr h.1.2.2.1) arc)
  exact right x h.1.2.2.1 arc h.1.2.2.2.2

theorem MinGap.outer_arcs (h : MinGap C L T x) (m : u ∈ L.interior) (out : y ∉ C.vertices) :
    ¬(D.Arc x y ∧ D.Arc y u) ∧ ¬(D.Arc u y ∧ D.Arc y x) := by
  obtain ⟨left,right⟩ := h.no_shortcut m
  have ny := List.mem_toFinset.not.mpr out
  have nx := List.mem_toFinset.not.mpr h.1.2.2.1
  exact ⟨fun ⟨xy,yu⟩ => left (ReturnTo.prepend nx xy (return_arc ny yu)),
    fun ⟨uy,yx⟩ => right y out uy (ReturnTo.prepend ny yx h.1.2.2.2.2)⟩

end DGraph
end Xu
