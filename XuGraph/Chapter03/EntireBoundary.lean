import XuGraph.Chapter03.SlitRegions

namespace Xu.UGraph.Representation
open Set Metric PlaneLog unitInterval Topology
noncomputable section
variable {V E : Type*} {G : UGraph V E} (R : G.PlaneGraph) [Finite V] [Finite E]
  {U : R.Face} {e : E}

theorem gap_merged (m : e ∈ R.boundary U) {a b : I} (lt : a < b)
    {x : ℂ} (p : x ∈ (R.merged e).points) (n : x ∉ R.carrier) :
    x ∈ (U.parent (R.remainder_sub e a b)).points := by
  have h := R.in_parent e U U.anchor_mem
  rw [(R.boundary_iff _ _).mp m] at h
  have r := same_region (R.others_compact e).isClosed (R.merged e) h p
  have l := (R.charge_lift U.anchor_out).div (R.charge_lift n)
  have v := R.gap_log e a b lt l r
  exact (ratio_iff (R.remainder_compact e a b) (U.parent (R.remainder_sub e a b))
    (U.subset_parent _ U.anchor_mem) (fun k => n (R.remainder_sub e a b k))).mp v

theorem open_arc_closure (m : e ∈ R.boundary U) {t : I} (i : t ∈ Ioo (0 : I) 1) :
    R.curve e t ∈ closure U.points := by
  by_contra n
  have o : IsOpen ((R.curve e) ⁻¹' (closure U.points)ᶜ) :=
    isClosed_closure.isOpen_compl.preimage (R.curve e).continuous
  obtain ⟨a,b,⟨l,r⟩,miss⟩ :=
    (mem_nhds_iff_exists_Ioo_subset' ⟨0,i.1⟩ ⟨1,i.2⟩).mp (o.mem_nhds (show t ∈ _ from n))
  let W := U.parent (R.remainder_sub e a b)
  have sub : closure U.points ∩ W.points ⊆ U.points := by
    rintro z ⟨u,w⟩
    apply U.closure_out R.compact.isClosed u
    intro h
    have k : z ∉ R.remainder e a b := W.outside w
    obtain ⟨s,_,rfl⟩ := (R.arc_or_others e h).resolve_right (fun q => k (.inl q))
    have j : s ∈ Ioo a b := ⟨lt_of_not_ge fun d => k (.inr ⟨s,.inl d,rfl⟩),
      lt_of_not_ge fun d => k (.inr ⟨s,.inr d,rfl⟩)⟩
    exact miss j u
  have incl := W.connected.isPreconnected.subset_of_closure_inter_subset (U.isOpen R.compact.isClosed)
    ⟨_,U.subset_parent _ U.anchor_mem,U.anchor_mem⟩ sub
  have ballOpen : IsOpen ((R.merged e).points ∩ (closure U.points)ᶜ) :=
    ((R.merged e).isOpen (R.others_compact e).isClosed).inter isClosed_closure.isOpen_compl
  have arc : R.curve e t ∈ R.openArc e := ⟨t,i,rfl⟩
  obtain ⟨ρ,p,s⟩ := Metric.isOpen_iff.mp ballOpen _ ⟨R.arc_subset_merged e arc,n⟩
  obtain ⟨x,hx,k⟩ := R.no_disk e arc p (fun _ y => (R.merged e).outside (s y).1)
  exact (s hx).2 (subset_closure (incl (R.gap_merged m (l.trans r) (s hx).1 k)))

theorem entire_boundary (m : e ∈ R.boundary U) (t : I) :
    R.curve e t ∈ frontier U.points := by
  have h : closure (Ioo (0 : I) 1) ⊆ (R.curve e) ⁻¹' closure U.points :=
    closure_minimal (fun _ i => R.open_arc_closure m i)
      (isClosed_closure.preimage (R.curve e).continuous)
  rw [closure_Ioo zero_lt_one.ne] at h
  exact ⟨h (show t ∈ Icc (0 : I) 1 from ⟨bot_le,le_top⟩),
    fun a => U.outside (interior_subset a) (R.edge_mem e t)⟩

theorem touches_ends (m : e ∈ R.boundary U) :
    R.touches U (R.first e) ∧ R.touches U (R.last e) := by
  have a := R.entire_boundary m 0
  have b := R.entire_boundary m 1
  rw [Path.source] at a
  rw [Path.target] at b
  exact ⟨a.1,b.1⟩

theorem touches_of_inc (m : e ∈ R.boundary U) {v : V} (i : G.Inc e v) : R.touches U v := by
  rw [Inc,← R.endpoints,Sym2.mem_iff] at i
  rcases i with rfl|rfl
  · exact (R.touches_ends m).1
  exact (R.touches_ends m).2

end
end Xu.UGraph.Representation
