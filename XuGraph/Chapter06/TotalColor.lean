import XuGraph.Chapter06.EdgeParameters
import XuGraph.Chapter06.EdgeRegular

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}

structure TotalColoring (G : UGraph V E) (k : ℕ) (u : V → Fin k) (c : E → Fin k) : Prop where
  vertex : G.Proper k u
  edge : G.EdgeColoring k c
  apart : ∀ ⦃e x⦄, G.Inc e x → c e ≠ u x

def TotalColorable (G : UGraph V E) (k : ℕ) := ∃ u c, G.TotalColoring k u c

def HasTotalNumber (G : UGraph V E) (k : ℕ) := IsLeast {j | G.TotalColorable j} k

noncomputable def chiTotal (G : UGraph V E) := sInf {k | G.TotalColorable k}

variable {u : V → Fin k}

theorem TotalColoring.relabel (p : G.TotalColoring k u c) (i : Fin k ↪ Fin m) :
    G.TotalColoring m (i ∘ u) (i ∘ c) :=
  ⟨fun _ _ a => i.injective.ne (p.vertex _ _ a),fun _ _ a => i.injective.ne (p.edge _ _ a),
    fun _ _ a => i.injective.ne (p.apart a)⟩

theorem TotalColorable.mono (a : G.TotalColorable k) (l : k ≤ m) : G.TotalColorable m := by
  obtain ⟨_,_,p⟩ := a
  exact ⟨_,_,p.relabel (Fin.castLEEmb l)⟩

theorem Colorable.total (a : G.Colorable k) (b : G.EdgeColorable m) : G.TotalColorable (k+m) := by
  obtain ⟨u,p⟩ := a
  obtain ⟨e,q⟩ := b
  let j : Fin k ⊕ Fin m ≃ Fin (k+m) := finSumFinEquiv
  exact ⟨fun x => j (.inl (u x)),fun f => j (.inr (e f)),
    fun _ _ h => j.injective.ne (fun r => p _ _ h (Sum.inl.inj r)),
    fun _ _ h => j.injective.ne (fun r => q _ _ h (Sum.inr.inj r)),
    fun _ _ _ => j.injective.ne (by simp)⟩

theorem TotalColorable.bound (a : G.TotalColorable k) : G.chiTotal ≤ k := Nat.sInf_le a

theorem TotalColorable.loopless (p : G.TotalColorable k) : G.Loopless := by
  obtain ⟨_,_,a⟩ := p
  exact a.vertex.loopless

theorem Loopless.total_spec [Finite V] [Finite E] (l : G.Loopless) :
    G.HasTotalNumber G.chiTotal := by
  have n : {k | G.TotalColorable k}.Nonempty :=
    ⟨_,Colorable.total l.chi_spec.1 G.chiEdge_spec.1⟩
  exact ⟨Nat.sInf_mem n,fun _ h => Nat.sInf_le h⟩

theorem Loopless.total_le [Finite V] [Finite E] (l : G.Loopless) :
    G.chiTotal ≤ k ↔ G.TotalColorable k :=
  ⟨fun a => TotalColorable.mono l.total_spec.1 a,fun a => a.bound⟩

theorem Loopless.total_sum [Finite V] [Finite E] (l : G.Loopless) :
    G.chiTotal ≤ G.chi + G.chiEdge :=
  (Colorable.total l.chi_spec.1 G.chiEdge_spec.1).bound

theorem Bipartite.total [Finite V] [Finite E] (b : G.Bipartite) :
    G.chiTotal ≤ G.chiEdge + 2 := by
  obtain ⟨f,_,h⟩ := b
  have t : G.Colorable 2 := ⟨fun x => (Fintype.equivFin Bool (f x)).cast (by simp),
    fun x y a r => h _ _ a ((Fintype.equivFin Bool).injective (Fin.ext (congrArg Fin.val r)))⟩
  rw [add_comm]
  exact (t.total G.chiEdge_spec.1).bound

variable [Fintype E] [DecidableEq V]

theorem TotalColoring.at_vertex (p : G.TotalColoring k u c) (x : V) :
    (G.usedColors univ c x).card = G.degree x ∧ u x ∉ G.usedColors univ c x := by
  constructor
  · simp only [usedColors,mem_univ,Finset.filter_true]
    exact (Finset.card_image_of_injOn (fun _ i _ j => p.edge.incident x (Finset.mem_filter.mp i).2
      (Finset.mem_filter.mp j).2)).trans (G.incident_card p.vertex.loopless x)
  rintro i
  obtain ⟨e,_,h,g⟩ := used_iff.mp i
  exact p.apart h g

theorem TotalColoring.star_bound (p : G.TotalColoring k u c) (x : V) : G.degree x + 1 ≤ k := by
  have a := Finset.card_le_univ (insert (u x) (G.usedColors univ c x))
  rw [Finset.card_insert_of_notMem (p.at_vertex x).2,(p.at_vertex x).1,Fintype.card_fin] at a
  exact a

theorem TotalColoring.full (p : G.TotalColoring k u c) {i : Fin k}
    (d : G.degree x + 1 = k) (n : u x ≠ i) : ∃ e, G.Inc e x ∧ c e = i := by
  have b : insert (u x) (G.usedColors univ c x) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_insert_of_notMem (p.at_vertex x).2,
      (p.at_vertex x).1,Fintype.card_fin,d])
  have a := Finset.mem_insert.mp (show i ∈ insert (u x) (G.usedColors univ c x) by rw [b];simp)
  obtain ⟨e,_,r,h⟩ := used_iff.mp (a.resolve_left n.symm)
  exact ⟨e,r,h⟩

theorem Loopless.total_lower [Fintype V] (l : G.Loopless) : G.maxDegree + 1 ≤ G.chiTotal := by
  obtain ⟨_,_,p⟩ := l.total_spec.1
  obtain ⟨x,_,h⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr G.vertices) G.degree
  change G.maxDegree = _ at h
  rw [h]
  exact p.star_bound x

end Xu.UGraph
