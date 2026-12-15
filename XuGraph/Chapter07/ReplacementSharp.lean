import XuGraph.Chapter07.ReplacementSplit

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace Replacement
variable (P : Ports G W) (H : UGraph W F) {S : Set (V × W)}
  [Fintype V] [Fintype E] [Fintype F]

theorem at_least_two (s : ∀ e, ¬G.Loop e) (c : H.Connected) (h : 2 ≤ G.vertexConnectivity) :
    min G.edgeConnectivity (H.edgeConnectivity+1) ≤ (graph P H).edgeConnectivity := by
  have k := G.k_joined.mp (show G.KConnected 2 from h)
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by
    have := k.1;unfold UGraph.order at this;omega)
  apply improved P H s c
  intro x
  simpa using k.2 {x} (by simp)

theorem sharp [Fintype W] [DecidableEq V] [DecidableEq W] (s : ∀ e, ¬G.Loop e)
    (c : H.Connected) (h : 2 ≤ G.vertexConnectivity) (l : H.edgeConnectivity = H.minDegree) :
    (graph P H).edgeConnectivity = min G.edgeConnectivity (H.minDegree+1) := by
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by
    have := h.trans (Chain.connectivity_bound G.step);omega)
  rw [← l]
  exact le_antisymm (by rw [l]; exact upper P H) (at_least_two P H s c h)

omit [Fintype V] in
theorem full_edge [DecidableEq V] (s : ∀ e, ¬G.Loop e) (c : G.Connected)
    (h : G.degree x ≤ G.edgeConnectivity) : G.Joined {x}ᶜ := by
  intro R st u i v j a
  by_contra b
  let T : Set V := {z | z ≠ x ∧ R z}
  let U : Set V := {z | z ≠ x ∧ ¬R z}
  have m : x ∉ T := fun q => q.1 rfl
  have l := G.edge_le (S := T) ⟨u,i,a⟩ ⟨x,m⟩
  have sub : G.cutFin T ⊆ G.incidentEdges x := by
    intro e he
    obtain ⟨p,⟨ip,hp⟩,q,n,r⟩ := G.mem_cutFin.mp he
    have z : q = x := by
      by_contra t
      exact n ⟨t,(st p ip q t ⟨e,r⟩).mp hp⟩
    subst q
    exact mem_filter.mpr ⟨mem_univ _,by simp [UGraph.Inc,r]⟩
  have eq := eq_of_subset_of_card_le sub ((G.incident_card s x).le.trans (h.trans l))
  obtain ⟨e,p,⟨ip,hp⟩,q,n,r⟩ := G.connected_iff_cut.mp c U ⟨v,j,b⟩ ⟨x,fun t => t.1 rfl⟩
  have z : q = x := by
    by_contra t
    exact n ⟨t,fun tq => hp ((st p ip q t ⟨e,r⟩).mpr tq)⟩
  subst q
  have he : e ∈ G.incidentEdges x := mem_filter.mpr ⟨mem_univ _,by simp [UGraph.Inc,r]⟩
  rw [← eq] at he
  obtain ⟨y,i,_,_,r'⟩ := G.mem_cutFin.mp he
  rcases Sym2.eq_iff.mp (r.symm.trans r') with ⟨rfl,_⟩|⟨_,rfl⟩
  · exact hp i.2
  exact m i

theorem finish_complete [Fintype W] [DecidableEq V] (s : ∀ e, ¬G.Loop e)
    (c : G.Connected) (t : H.Complete) :
    (graph P H).edgeConnectivity = G.edgeConnectivity := by
  letI := H.vertices
  let i := G.vertices.some
  haveI : Nontrivial V := ⟨i,_,external P s (i,H.vertices.some)⟩
  apply le_antisymm (upper_outer P H)
  have d := (H.complete_connectivity t).2
  by_cases r : G.edgeConnectivity ≤ H.edgeConnectivity
  · exact (le_min le_rfl r).trans (lower P H)
  have lo : Fintype.card W ≤ G.edgeConnectivity := by
    unfold UGraph.order at d
    omega
  have hi : G.edgeConnectivity ≤ Fintype.card W :=
    (G.whitney_bounds.2.trans (inf'_le G.degree (mem_univ i))).trans_eq (regular P i)
  have z : H.Connected := by
    intro u v
    by_cases h : u = v
    · subst v;exact .refl
    exact Relation.ReflTransGen.single (t.2 u v h)
  have a : ∀ x : V, G.Joined {x}ᶜ :=
    fun x => full_edge s c ((regular P x).le.trans lo)
  apply le_trans _ (improved P H s z a)
  exact le_min le_rfl (hi.trans (by unfold UGraph.order at d;omega))

theorem exercise [Fintype W] [DecidableEq V] [DecidableEq W] (s : ∀ e, ¬G.Loop e)
    (c : G.Connected) (d : H.Connected) :
    (min G.edgeConnectivity H.edgeConnectivity ≤ (graph P H).edgeConnectivity ∧
      (graph P H).edgeConnectivity ≤ min G.edgeConnectivity (H.minDegree+1)) ∧
    (2 ≤ G.vertexConnectivity →
      min G.edgeConnectivity (H.edgeConnectivity+1) ≤ (graph P H).edgeConnectivity) ∧
    (2 ≤ G.vertexConnectivity → H.edgeConnectivity = H.minDegree →
      (graph P H).edgeConnectivity = min G.edgeConnectivity (H.minDegree+1)) ∧
    (H.Complete → (graph P H).edgeConnectivity = G.edgeConnectivity) := by
  haveI : Nontrivial V :=
    ⟨G.vertices.some,_,external P s (G.vertices.some,H.vertices.some)⟩
  exact ⟨bounds P H,at_least_two P H s d,sharp P H s d,finish_complete P H s c⟩

end Replacement

end
end Xu
