import XuGraph.Chapter03.DualMinors
import XuGraph.Chapter03.ForestPlanar
import XuGraph.Chapter03.Outerplanar
import XuGraph.Chapter01.HamiltonPolygons
import XuGraph.Chapter02.CircleTrees

namespace Xu.UGraph
open Finset
variable {V E W F : Type*} {H : UGraph W F} {G : UGraph V E}

theorem Preserves.cycle_map {φ : W ↪ V} {j : F ↪ E} (h : H.Preserves G φ j)
    {C : Finset F} (c : Chain.CycleEdges H.step C) : Chain.CycleEdges G.step (C.map j) := by
  classical
  obtain ⟨e,l⟩ := c.nonempty
  obtain ⟨B,s,m,t⟩ := G.cycle_in_even ((h.even_map _).mp (H.cycle_degree c).1)
    (mem_map.mpr ⟨e,l,rfl⟩)
  let T := C.filter (fun i => j i ∈ B)
  have a : T.map j = B := by
    ext i
    rw [mem_map]
    refine ⟨?_,fun w => ?_⟩
    · rintro ⟨x,k,rfl⟩
      exact (mem_filter.mp k).2
    obtain ⟨x,d,rfl⟩ := mem_map.mp (s w)
    exact ⟨x,mem_filter.mpr ⟨d,w⟩,rfl⟩
  have even := (h.even_map T).mpr (by rw [a];exact (G.cycle_degree t).1)
  have b : T = C := (H.cycle_minimal c l).2.2 T (filter_subset _ _) even (mem_filter.mpr ⟨l,m⟩)
  rwa [← b,a]

theorem forest_one_region [Fintype V] [Fintype E] (T : G.PlaneGraph) (h : G.Forest) :
    T.faceCount = 1 := by
  have i := G.forest_size.mp h
  have k := T.euler_components
  omega

theorem forest_outer [Fintype V] [Fintype E] (h : G.Forest) : G.Outerplanar := by
  obtain ⟨R⟩ := forest_planar h
  refine ⟨R,R.exterior,R.exterior_spec,fun x => ?_⟩
  have k := Nat.card_eq_one_iff_unique.mp (forest_one_region R h)
  letI := R.faces_finite
  have u : R.point x ∈ closure (⋃ A : R.Face, A.points) := by
    apply closure_mono (s := R.carrierᶜ) _ (R.complement_dense (R.point x))
    exact fun _ a => Set.mem_iUnion.mpr ⟨Region.atPoint a,Region.contains a⟩
  rw [closure_iUnion_of_finite] at u
  obtain ⟨A,a⟩ := Set.mem_iUnion.mp u
  exact k.1.elim A R.exterior ▸ a

theorem outer_of_one_cycle [Fintype V] [Fintype E] (c : Chain.CycleEdges G.step univ)
    (h : G.Simple) (conn : G.Connected) : G.Outerplanar := by
  classical
  obtain ⟨e,m⟩ := c.nonempty
  let T := G.onEdges (univ.erase e)
  obtain ⟨R,U,_,a⟩ := forest_outer (G.cycle_erase_forest c m)
  let x := G.startAt e
  let y := G.finishAt e
  have p : G.ends e = s(x,y) := (G.at_pair e).symm
  obtain ⟨L,t,_,b⟩ := R.prepare_faces
  obtain ⟨W,w⟩ := b U
  have q : G.Planar := by
    apply Planar.of_star t x (Function.Embedding.refl _)
    rintro v z _ ⟨i,k⟩
    by_cases ne : i = e
    · subst i
      have eq := Sym2.eq_iff.mp (p.symm.trans k)
      exact .inr ⟨eq.imp (fun j => j.1.symm) (fun j => j.1.symm),
        ⟨W,w _ (a v),w _ (a z)⟩⟩
    exact .inl ⟨⟨i,mem_erase.mpr ⟨ne,mem_univ _⟩⟩,k⟩
  obtain ⟨P⟩ := q
  have j : G.Peripheral univ := ⟨c,fun _ _ _ => ⟨e,by simp⟩⟩
  obtain ⟨Y,o,_⟩ := P.peripheral_face j
  apply outer_of_face Y
  intro v
  letI : Nontrivial V := ⟨x,y,distinct_adj h ⟨e,p⟩⟩
  obtain ⟨z,k⟩ := exists_ne v
  obtain ⟨i,u,r,b,_,g⟩ := G.connected_iff_cut.mp conn {v}
    (Set.singleton_nonempty _) ⟨z,k⟩
  obtain rfl : u = v := r
  exact P.touches_of_inc ((o i).mpr (mem_univ _)) (by simp [Inc,g])

end Xu.UGraph
