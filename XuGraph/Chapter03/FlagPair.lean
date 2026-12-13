import XuGraph.Chapter03.FlipCircuits
import XuGraph.Chapter03.IncidentCycle

namespace Xu.UGraph
open Finset
open scoped Classical
noncomputable section
variable {V E F : Type*} {G : UGraph V E} {D : UGraph F E} {x : V} {e : E}

structure Flag (G : UGraph V E) (D : UGraph F E) where
  v : V
  i : E
  u : F
  left : G.Inc i v
  right : D.Inc i u

@[ext]
theorem Flag.ext {a b : Flag G D} (m : a.v = b.v) (n : a.i = b.i) (o : a.u = b.u) :
    a = b := by cases a;cases b;congr

def Flag.rev (a : Flag G D) : Flag D G := ⟨a.u,a.i,a.v,a.right,a.left⟩

instance [Fintype V] [Fintype E] [Fintype F] : Fintype (Flag G D) :=
  Fintype.ofInjective (fun a => (a.v,a.i,a.u)) (by
    intro a b m
    simp only [Prod.mk.injEq] at m
    exact Flag.ext m.1 m.2.1 m.2.2)

variable [Fintype E] {h k : ℕ}

structure FlagPair (G : UGraph V E) (D : UGraph F E) (h k : ℕ) : Prop where
  noLoop : ∀ i, ¬G.Loop i
  noLoop' : ∀ i, ¬D.Loop i
  vertex : ∀ v, Chain.CycleEdges D.step (G.vertexCuts v) ∧ (G.vertexCuts v).card = k
  face : ∀ u, Chain.CycleEdges G.step (D.vertexCuts u) ∧ (D.vertexCuts u).card = h
  connected : G.Connected
  connected' : D.Connected

theorem FlagPair.rev (a : FlagPair G D h k) : FlagPair D G k h :=
  ⟨a.noLoop',a.noLoop,a.face,a.vertex,a.connected',a.connected⟩

theorem inc_cut_iff (n : ∀ i, ¬G.Loop i) : e ∈ G.vertexCuts x ↔ G.Inc e x := by
  rw [vertexCuts,G.mem_cutFin]
  exact ⟨cut_single_inc,fun i => i.in_cut (n _)⟩

theorem size_cut [DecidableEq V] (n : ∀ i, ¬G.Loop i) (v : V) :
    (G.vertexCuts v).card = G.degree v := by
  have a : G.vertexCuts v = univ.filter (fun e => G.Inc e v) := by ext;simp [inc_cut_iff n]
  rw [a,card_filter,degree]
  exact sum_congr rfl fun i _ => (G.mult_inc n v i).symm

omit [Fintype E] in
theorem pair_cycle_at (n : ∀ i, ¬G.Loop i) {C : Finset E} (c : Chain.CycleEdges G.step C)
    (m : e ∈ C) (t : G.Inc e x) : (C.filter (fun i => G.Inc i x)).card = 2 := by
  have p : 0 < (C.filter (fun i => G.Inc i x)).card :=
    card_pos.mpr ⟨e,mem_filter.mpr ⟨m,t⟩⟩
  have l : (C.filter (fun i => G.Inc i x)).card = G.degreeOn C x := by
    rw [card_filter,degreeOn]
    exact sum_congr rfl fun i _ => (G.mult_inc n x i).symm
  rw [l] at p ⊢
  obtain ⟨u,v⟩ := G.cycle_degree c
  obtain ⟨r,d⟩ := u x
  have := v x
  omega

omit [Fintype E] in
theorem spread_cycle {C : Finset E} (c : Chain.CycleEdges G.step C) (m : e ∈ C)
    (P : E → Prop) (p : P e) (s : ∀ i ∈ C, ∀ j ∈ C, ∀ x, G.Inc i x → G.Inc j x → P i → P j) :
    ∀ j ∈ C, P j := by
  let T := C.filter P
  have q : G.EvenOn T := by
    intro v
    by_cases a : ∃ i ∈ T, G.Inc i v
    · obtain ⟨i,l,f⟩ := a
      have z : G.degreeOn C v = G.degreeOn T v := by
        symm
        apply sum_subset (filter_subset _ _)
        intro j k o
        have t : ¬G.Inc j v := fun r => o (mem_filter.mpr ⟨k,s i (mem_filter.mp l).1 j k v f r
          (mem_filter.mp l).2⟩)
        rw [Inc,← G.at_pair,Sym2.mem_iff] at t
        simp [← G.at_pair,multiplicity];grind
      rw [← z]
      exact (G.cycle_degree c).1 _
    have z : G.degreeOn T v = 0 := by
      apply sum_eq_zero
      intro i l
      have t : ¬G.Inc i v := fun z => a ⟨i,l,z⟩
      rw [Inc,← G.at_pair,Sym2.mem_iff] at t
      simp [← G.at_pair,multiplicity];grind
    rw [z]
    exact ⟨0,rfl⟩
  have eq := (G.cycle_minimal c m).2.2 T (filter_subset _ _) q (mem_filter.mpr ⟨m,p⟩)
  exact fun j l => (mem_filter.mp (show j ∈ T from eq.symm ▸ l)).2

namespace Representation
variable [Fintype V] [DecidableEq V] {R : G.PlaneGraph}

theorem Plato.flag_pair (p : R.Plato h k) : FlagPair G R.dual h k := by
  have n : 3 ≤ G.order := by have := p.1.2.1;omega
  have s := p.1.1
  have t := p.1.2
  have a := Prism.bridge_free s n t.robust_all
  have b : ∀ i, ¬R.dual.Loop i := fun i => mt (R.dual_loop i).mp (a i)
  refine ⟨s.1,b,fun v => ⟨(R.bond_cycle _).mp ?_,(size_cut s.1 v).trans (p.2.1 v)⟩,
    fun U => ⟨?_,(size_cut b U).trans ((R.dual_degree U).trans (p.2.2 U))⟩,t.2.1,R.dual_connected⟩
  · obtain ⟨w,d,_⟩ := t.robust_all.neighbor n v
    exact (G.bond_iff_joined t.2.1 (Set.singleton_nonempty v) ⟨w,d.symm⟩).mpr
      ⟨Joined.singleton G v,t.2.2.1 v⟩
  rw [R.face_row a]
  exact R.rim_cycle s t.robust_all n _

end Representation
end
end Xu.UGraph
