import XuGraph.Chapter01.Rotation
import XuGraph.Chapter01.ShortestOdd
import Mathlib.Algebra.GCDMonoid.Finset

namespace Xu
open Finset
variable {V E : Type*} {R : E → V → V → Prop} {x y z w a b c : V}

theorem Chain.sub_append (p : Chain R x y) (q : Chain R y z) :
    p.vertices.Sublist (p.append q).vertices ∧ q.vertices.Sublist (p.append q).vertices := by
  induction p with
  | nil =>
    exact ⟨List.singleton_sublist.mpr q.start_mem,.refl _⟩
  | cons e h p ih => exact ⟨(ih q).1.cons₂ _,List.sublist_cons_of_sublist _ (ih q).2⟩

theorem Chain.append_right (p : Chain R x y) (q : Chain R y z) (r : Chain R z w) :
    p.append (q.append r) = (p.append q).append r := by
  induction p with
  | nil => rfl
  | cons e h p ih => exact congrArg (Chain.cons e h) (ih q)

namespace UGraph
variable (G : UGraph V E)

def CycleTriple :=
  ∃ m n : ℕ, Chain.CycleLength G.step (m+2) ∧ Chain.CycleLength G.step (n+2) ∧
    Chain.CycleLength G.step (m+n+2)

theorem chord_cycle (q : G.Walk a b) (nd : q.Simple) (ne : a ≠ b) (out : x ∉ q.vertices)
    (u : G.Adj x a) (v : G.Adj x b) : Chain.CycleLength G.step (q.length+2) := by
  obtain ⟨e,he⟩ := u
  obtain ⟨f,hf⟩ := G.adj_symm v
  exact ⟨b,.cons f hf (.cons e he q),Chain.cycle_cons (ends := G.ends) (fun _ _ _ h => h)
    hf (.cons e he q) (List.nodup_cons.mpr ⟨out,nd⟩)
    (fun k => ne (q.zero_endpoints (Nat.succ.inj k))),rfl⟩

private theorem two_chords (p : G.Walk a c) (nd : p.Simple) (out : x ∉ p.vertices)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (m : b ∈ p.vertices)
    (u : G.Adj x a) (v : G.Adj x b) (t : G.Adj x c) : G.CycleTriple := by
  obtain ⟨l,r,rfl⟩ := p.split_vertex m
  obtain ⟨ls,rs⟩ := l.sub_append r
  refine ⟨l.length,r.length,
    G.chord_cycle l (ls.nodup nd) ab (fun h => out (ls.subset h)) u v,
    G.chord_cycle r (rs.nodup nd) bc (fun h => out (rs.subset h)) v t,?_⟩
  rw [← Chain.append_length]
  exact G.chord_cycle _ nd ac out u t

theorem three_neighbors (p : G.Walk a y) (nd : p.Simple) (out : x ∉ p.vertices)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (mb : b ∈ p.vertices) (mc : c ∈ p.vertices)
    (u : G.Adj x a) (v : G.Adj x b) (t : G.Adj x c) : G.CycleTriple := by
  obtain ⟨l,r,rfl⟩ := p.split_vertex mb
  rcases (l.mem_append r c).mp mc with m|m
  · have sub := (l.sub_append r).1
    exact G.two_chords l (sub.nodup nd) (fun h => out (sub.subset h)) ac ab bc.symm m u t v
  obtain ⟨q,s,rfl⟩ := r.split_vertex m
  rw [Chain.append_right] at nd out
  have sub := ((l.append q).sub_append s).1
  exact G.two_chords _ (sub.nodup nd) (fun h => out (sub.subset h)) ab ac bc
    ((l.sub_append q).1.subset l.end_mem) u v t

theorem even_of_triple (h : G.CycleTriple) : ∃ x, ∃ p : G.Walk x x, p.EvenCycle := by
  obtain ⟨m,n,a,b,c⟩ := h
  have mk (k : ℕ) (hk : Chain.CycleLength G.step k) (ev : Even k) :
      ∃ x, ∃ p : G.Walk x x, p.EvenCycle := by
    obtain ⟨x,p,hp,rfl⟩ := hk
    exact ⟨x,p,hp,ev⟩
  by_cases l : Even (m+2)
  · exact mk _ a l
  by_cases r : Even (n+2)
  · exact mk _ b r
  apply mk _ c
  simp only [Nat.even_iff] at *
  omega

variable [Fintype V]

noncomputable def cycleLengths : Finset ℕ := by
  classical
  exact (range (G.order+1)).filter (Chain.CycleLength G.step)

noncomputable def cycleGcd := G.cycleLengths.gcd id

theorem length_mem {k : ℕ} : k ∈ G.cycleLengths ↔ Chain.CycleLength G.step k := by
  classical
  unfold cycleLengths
  exact ⟨fun h => (mem_filter.mp h).2,fun h =>
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h.bound.2),h⟩⟩

theorem gcd_of_triple (h : G.CycleTriple) : G.cycleGcd = 1 ∨ G.cycleGcd = 2 := by
  have div {k} (c : Chain.CycleLength G.step k) : G.cycleGcd ∣ k :=
    gcd_dvd (f := id) (G.length_mem.mpr c)
  obtain ⟨m,n,a,b,c⟩ := h
  apply (Nat.dvd_prime Nat.prime_two).mp
  have d := Nat.dvd_sub (dvd_add (div a) (div b)) (div c)
  rwa [show m+2+(n+2)-(m+n+2) = 2 by omega] at d

variable [Fintype E] [DecidableEq V]

theorem triple_at_start (s : G.Simple) (p : G.Walk x y) (hm : p.MaximalLength)
    (d : 3 ≤ G.degree x) : G.CycleTriple := by
  classical
  have many := d.trans_eq (G.lastSet_card s x).symm
  have neighbor (u : V) (m : u ∈ G.lastSet x) :
      u ≠ x ∧ u ∈ p.vertices ∧ G.Adj x u := by
    have a : (G.toSimpleGraph s).Adj x u := (mem_filter.mp m).2
    obtain ⟨e,he⟩ := G.adj_symm a
    exact ⟨a.ne.symm,p.prev_mem hm he,a⟩
  cases p with
  | nil =>
    obtain ⟨v,hv⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) many)
    exact ((neighbor v hv).1 (List.mem_singleton.mp (neighbor v hv).2.1)).elim
  | @cons _ z _ e k q =>
    have m : z ∈ G.lastSet x := mem_filter.mpr ⟨mem_univ _,e,k⟩
    have two : 1 < #((G.lastSet x).erase z) := by rw [card_erase_of_mem m];omega
    obtain ⟨b,hb,c,hc,bc⟩ := one_lt_card.mp two
    obtain ⟨bz,bm⟩ := mem_erase.mp hb
    obtain ⟨cz,cm⟩ := mem_erase.mp hc
    obtain ⟨ba,mb,v⟩ := neighbor _ bm
    obtain ⟨ca,mc,t⟩ := neighbor _ cm
    obtain ⟨out,nd⟩ := List.nodup_cons.mp hm.1
    exact G.three_neighbors q nd out bz.symm cz.symm bc
      ((List.mem_cons.mp mb).resolve_left ba) ((List.mem_cons.mp mc).resolve_left ca) ⟨e,k⟩ v t

theorem triple_of_minDegree (s : G.Simple) (d : 3 ≤ G.minDegree) : G.CycleTriple := by
  obtain ⟨x,y,p,hm⟩ := Chain.maximum G.vertices G.step
  exact G.triple_at_start s p hm (d.trans (inf'_le G.degree (mem_univ x)))

theorem cycle_gcd (s : G.Simple) (d : 3 ≤ G.minDegree) : G.cycleGcd = 1 ∨ G.cycleGcd = 2 :=
  G.gcd_of_triple (G.triple_of_minDegree s d)

end UGraph
end Xu
