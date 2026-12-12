import XuGraph.Chapter03.FaceDeletion

namespace Xu.UGraph
open Set Metric unitInterval Topology
noncomputable section

variable {V E : Type*} (G : UGraph V E)

theorem components_le_erase [Finite V] (e : E) :
    G.components ≤ (G.deletedEdge e).components := by
  let H := G.deletedEdge e
  let f : Quotient H.related → Quotient G.related := Quotient.map id
    (fun _ _ h => Relation.ReflTransGen.mono (r := H.Adj) (p := G.Adj)
      (fun _ _ ⟨a,ha⟩ => ⟨a.val,ha⟩) h)
  apply Nat.card_le_card_of_surjective f
  intro v
  induction v using Quotient.inductionOn with
  | _ x => exact ⟨Quotient.mk H.related x,rfl⟩

namespace Representation
variable {G} (R : G.PlaneGraph) (e : E)

theorem no_disk {z : ℂ} (m : z ∈ R.openArc e) {r : ℝ} (p : 0 < r)
    (sub : ball z r ⊆ (R.others e)ᶜ) :
    ∃ w ∈ ball z r, w ∉ R.carrier := by
  obtain ⟨t,ht,rfl⟩ := m
  let q := R.curve e
  let s := sphere (q t) (r/2)
  have sb : s ⊆ ball (q t) r := sphere_subset_ball (half_lt_self p)
  have away {u : I} (h : q u ∈ s) : u ∈ Ioo (0 : I) 1 := by
    rcases split_time u with k|k|k
    · subst u
      exact (sub (sb h) (.inl ⟨_,q.source.symm⟩)).elim
    · subst u
      exact (sub (sb h) (.inl ⟨_,q.target.symm⟩)).elim
    exact k
  have outside {u : I} (a : q u ∈ R.others e) : r/2 ≤ dist (q u) (q t) :=
    le_trans (half_le_self p.le) (le_of_not_gt fun k => sub (mem_ball.mpr k) a)
  let A := q '' Iic t
  let B := q '' Ici t
  have ca : IsClosed A := (isClosed_Iic.isCompact.image q.continuous).isClosed
  have cb : IsClosed B := (isClosed_Ici.isCompact.image q.continuous).isClosed
  have meet {S : Set I} {u : I} (c : IsPreconnected S) (b : t ∈ S) (d : u ∈ S)
      (h : q u ∈ R.others e) : (s ∩ q '' S).Nonempty := by
    obtain ⟨v,j,n⟩ := c.intermediate_value b d
      (q.continuous.dist continuous_const).continuousOn
      (show r/2 ∈ Icc (dist (q t) (q t)) (dist (q u) (q t)) from
        ⟨by rw [dist_self];exact (half_pos p).le,outside h⟩)
    exact ⟨q v,mem_sphere.mpr n,v,j,rfl⟩
  have ha : (s ∩ A).Nonempty := meet isPreconnected_Iic self_mem_Iic
    (show (0 : I) ∈ Iic t from ht.1.le) (.inl ⟨_,q.source.symm⟩)
  have hb : (s ∩ B).Nonempty := meet isPreconnected_Ici self_mem_Ici
    (show (1 : I) ∈ Ici t from ht.2.le) (.inl ⟨_,q.target.symm⟩)
  by_contra! full
  have cov : s ⊆ A ∪ B := by
    intro w h
    obtain ⟨v,_,rfl⟩ := (R.arc_or_others e (full w (sb h))).resolve_right (sub (sb h))
    exact (le_total v t).elim (fun l => .inl ⟨v,l,rfl⟩) (fun l => .inr ⟨v,l,rfl⟩)
  have c := isPreconnected_sphere (E := ℂ)
    (Module.one_lt_rank_of_one_lt_finrank (by rw [plane_rank];decide)) (q t) (r/2)
  obtain ⟨_,h,⟨u,j,rfl⟩,⟨v,k,l⟩⟩ := isPreconnected_closed_iff.mp c A B ca cb cov ha hb
  have eq := (R.unique e u (away h) e v l.symm).2
  subst v
  have eq' : u = t := le_antisymm j k
  subst u
  exact (half_pos p).ne (by simpa only [mem_sphere,dist_self] using h)

variable [Finite V] [Finite E]

theorem incident_exists : ∃ U : R.Face, e ∈ R.boundary U := by
  obtain ⟨z,m⟩ := R.arc_nonempty e
  have o := (R.merged e).isOpen (R.others_compact e).isClosed
  obtain ⟨r,p,h⟩ := Metric.isOpen_iff.mp o _ (R.arc_subset_merged _ m)
  obtain ⟨w,b,n⟩ := R.no_disk e m p (h.trans (R.merged e).outside)
  refine ⟨Region.atPoint n,(R.boundary_iff e _).mpr ?_⟩
  exact (Region.atPoint n).parent_eq _ (Region.contains n) (h b)

theorem incident_pos : 0 < R.incidentCount e := by
  letI := R.faces_finite
  obtain ⟨U,m⟩ := R.incident_exists e
  exact Nat.card_pos_iff.mpr ⟨⟨⟨U,m⟩⟩,inferInstance⟩

theorem incident_components :
    R.incidentCount e + (G.deletedEdge e).components = G.components + 2 := by
  classical
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite E
  have a := R.euler_components
  have b := (R.erase e).euler_components
  have c := R.face_deletion e
  have d : (G.deletedEdge e).size + 1 = G.size := by
    change Fintype.card {i : E // ¬ i = e} + 1 = Fintype.card E
    rw [Fintype.card_subtype_compl]
    simpa using Nat.sub_add_cancel (Fintype.card_pos_iff.mpr (show Nonempty E from ⟨e⟩))
  change G.order + (R.erase e).faceCount = (G.deletedEdge e).size +
    (G.deletedEdge e).components + 1 at b
  omega

theorem incident_le_two : R.incidentCount e ≤ 2 := by
  have a := R.incident_components e
  have b := G.components_le_erase e
  omega

theorem bridge_iff_one : G.Bridge e ↔ R.incidentCount e = 1 := by
  have a := R.incident_components e
  have b := R.incident_pos e
  unfold Bridge
  omega

theorem nonbridge_iff_two : ¬G.Bridge e ↔ R.incidentCount e = 2 := by
  have a := R.incident_pos e
  have b := R.incident_le_two e
  rw [R.bridge_iff_one]
  omega

theorem erase_bridge (h : G.Bridge e) : (R.erase e).faceCount = R.faceCount := by
  have a := R.face_deletion e
  rw [(R.bridge_iff_one e).mp h] at a
  omega

theorem erase_nonbridge (h : ¬G.Bridge e) : (R.erase e).faceCount + 1 = R.faceCount := by
  have a := R.face_deletion e
  rw [(R.nonbridge_iff_two e).mp h] at a
  omega

end Representation
end
end Xu.UGraph
