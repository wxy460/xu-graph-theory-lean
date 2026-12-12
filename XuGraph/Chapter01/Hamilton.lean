import XuGraph.Chapter01.ExtendTrail
import XuGraph.Chapter01.Moon
import XuGraph.Chapter01.Redei

namespace Xu
open Finset
variable {V E : Type*} {x y : V} {R : E → V → V → Prop}

namespace Chain

def HamiltonCycle (p : Chain R x x) := p.IsCycle ∧ ∀ v, v ∈ p.vertices

def Hamiltonian (R : E → V → V → Prop) := ∃ x, ∃ p : Chain R x x, p.HamiltonCycle

def HamiltonPath (R : E → V → V → Prop) (x y : V) :=
  ∃ p : Chain R x y, p.Hamilton ∧ p.Simple

def HamiltonConnected (R : E → V → V → Prop) := ∀ x y, x ≠ y → HamiltonPath R x y

theorem Hamiltonian.reaches (h : Hamiltonian R) (a b : V) :
    Relation.ReflTransGen (fun x y => ∃ e, R e x y) a b := by
  obtain ⟨w,p,_,all⟩ := h
  obtain ⟨q,_,m⟩ := p.rotate_loop (all a)
  obtain ⟨l,_,_⟩ := q.split_vertex ((m b).mpr (all b))
  exact l.reach

theorem HamiltonCycle.to_path {p : Chain R x x} (h : p.HamiltonCycle) : p.Hamilton :=
  ⟨h.1.cycle.2,h.2⟩

variable [Fintype V]

theorem HamiltonCycle.length_eq {p : Chain R x x} (h : p.HamiltonCycle) :
    p.length = Fintype.card V := by
  classical
  have full : p.vertices.tail.toFinset = univ :=
    eq_univ_of_forall fun v => List.mem_toFinset.mpr (h.1.mem_tail (h.2 v))
  have len := congrArg card full
  rwa [List.toFinset_card_of_nodup h.1.2.1,List.length_tail,p.length_vertices,
    Nat.add_sub_cancel,card_univ] at len

theorem HamiltonCycle.of_length {p : Chain R x x} (cy : p.IsCycle)
    (eq : p.length = Fintype.card V) : p.HamiltonCycle := by
  classical
  have full : p.vertices.tail.toFinset = univ := eq_univ_of_card _ (by
    rw [List.toFinset_card_of_nodup cy.2.1,List.length_tail,p.length_vertices,Nat.add_sub_cancel,eq])
  exact ⟨cy,fun v => List.mem_of_mem_tail
    (List.mem_toFinset.mp (show v ∈ p.vertices.tail.toFinset by rw [full];exact mem_univ v))⟩

theorem hamiltonian_iff : Hamiltonian R ↔ CycleLength R (Fintype.card V) :=
  ⟨fun ⟨x,p,h⟩ => ⟨x,p,h.1,h.length_eq⟩,fun ⟨x,p,h,l⟩ => ⟨x,p,HamiltonCycle.of_length h l⟩⟩

theorem Hamiltonian.at_vertex (h : Hamiltonian R) (a : V) :
    ∃ p : Chain R a a, p.HamiltonCycle := by
  classical
  obtain ⟨x,p,hp⟩ := h
  obtain ⟨q,perm,all⟩ := p.rotate_loop (hp.2 a)
  have le : q.length = Fintype.card V := perm.length_eq.trans hp.length_eq
  have pos : 0 < q.length := (show q.length = p.length from perm.length_eq).symm ▸ hp.1.1
  have cover (v : V) := (all v).mpr (hp.2 v)
  have tail (v : V) : v ∈ q.vertices.tail := by
    have m := cover v
    rw [q.first_tail] at m
    rcases List.mem_cons.mp m with rfl|b
    · rw [q.last_of_tail pos]
      exact List.mem_append_right _ List.mem_cons_self
    exact b
  have full : q.vertices.tail.toFinset = univ :=
    eq_univ_of_forall fun v => List.mem_toFinset.mpr (tail v)
  refine ⟨q,⟨pos,?_,perm.nodup_iff.mpr hp.1.2.2⟩,cover⟩
  suffices h : #q.vertices.tail.toFinset = q.vertices.tail.length from
    (Multiset.toFinset_card_eq_card_iff_nodup (m := (q.vertices.tail : Multiset V))).mp h
  rw [full,card_univ,List.length_tail,q.length_vertices,Nat.add_sub_cancel,le]

end Chain

abbrev UGraph.Hamiltonian (G : UGraph V E) := Chain.Hamiltonian G.step
abbrev DGraph.Hamiltonian (D : DGraph V E) := Chain.Hamiltonian D.step
def UGraph.NonHamiltonian (G : UGraph V E) := ¬ G.Hamiltonian
def DGraph.NonHamiltonian (D : DGraph V E) := ¬ D.Hamiltonian

theorem UGraph.hamilton_connected (G : UGraph V E) (h : G.Hamiltonian) : G.Connected := h.reaches

namespace DGraph
variable (D : DGraph V E)

theorem hamilton_strong (h : D.Hamiltonian) : D.Strong := h.reaches

theorem camion [Fintype V] [Nontrivial V] (t : D.Tournament) (s : D.Strong) :
    D.Hamiltonian := by
  obtain ⟨x⟩ := D.vertices
  have b : Chain.CycleLength D.step 3 := ⟨x,D.moon_triangle t s x⟩
  exact Chain.hamiltonian_iff.mpr ⟨x,D.moon t s x _ b.bound.2 le_rfl⟩

theorem tournament_path [Fintype V] (t : D.Tournament) :
    ∃ x y, Chain.HamiltonPath D.step x y := D.redei t

def singletonTournament : DGraph Unit Empty := ⟨inferInstance,Empty.elim⟩

theorem singleton_exception : singletonTournament.Tournament ∧ singletonTournament.Strong ∧
    singletonTournament.NonHamiltonian := by
  refine ⟨⟨⟨fun i => i.elim,fun i => i.elim⟩,fun _ _ h => (h (Subsingleton.elim ..)).elim⟩,
    fun x y => by rw [Subsingleton.elim x y];exact .refl,?_⟩
  rintro ⟨x,p,c⟩
  cases p with
  | nil => exact (Nat.lt_irrefl 0 c.1.1)
  | cons i => exact i.elim

end DGraph
end Xu
