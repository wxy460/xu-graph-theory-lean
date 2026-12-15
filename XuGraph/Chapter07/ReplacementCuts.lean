import XuGraph.Chapter07.ReplacementLocal

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace Replacement

variable (P : Ports G W) (H : UGraph W F) {S : Set (V × W)} {T : Set V}
  {p q : V × W} {f : F}

def layer (S : Set (V × W)) (x : V) : Set W := {i | (x,i) ∈ S}

def split (S : Set (V × W)) (x : V) :=
  (layer S x).Nonempty ∧ (layer S x)ᶜ.Nonempty

def uniform (S : Set (V × W)) (x : V) := ∀ i j, (x,i) ∈ S ↔ (x,j) ∈ S

theorem constant_iff : uniform S x ↔ ¬split S x := by
  constructor
  · rintro h ⟨⟨i,a⟩,j,b⟩
    exact b ((h i j).mp a)
  exact fun h i j => ⟨fun a => Classical.byContradiction (fun b => h ⟨⟨i,a⟩,j,b⟩),
    fun b => Classical.byContradiction (fun a => h ⟨⟨j,b⟩,i,a⟩)⟩

theorem local_mem : Sum.inr (x,f) ∈ (graph P H).cut S ↔ f ∈ H.cut (layer S x) := by
  constructor
  · rintro ⟨⟨u,i⟩,a,⟨v,j⟩,b,h⟩
    obtain ⟨rfl,rfl,t⟩ := (internal P H).mp h
    exact ⟨i,a,j,b,t⟩
  rintro ⟨i,a,j,b,h⟩
  exact ⟨(x,i),a,(x,j),b,(internal P H).mpr ⟨rfl,rfl,h⟩⟩

theorem outer_mem : Sum.inl e ∈ (graph P H).cut S ↔
    ∃ b, P.pos (e,b) ∈ S ∧ P.pos (e,!b) ∉ S := by
  constructor
  · rintro ⟨p,i,q,j,t⟩
    obtain ⟨b,rfl,rfl⟩ := (across P H).mp t
    exact ⟨b,i,j⟩
  rintro ⟨b,i,j⟩
  exact ⟨_,i,_,j,(across P H).mpr ⟨b,rfl,rfl⟩⟩

theorem union_mem : Sum.inl e ∈ (graph P H).cut (Prod.fst ⁻¹' T) ↔ e ∈ G.cut T := by
  rw [outer_mem]
  constructor
  · rintro ⟨b,i,j⟩
    exact ⟨_,i,_,j,original P e b⟩
  rintro ⟨x,i,y,j,t⟩
  obtain ⟨b,rfl,rfl⟩ := (other_side P e).mp t
  exact ⟨b,i,j⟩

variable [Fintype E] [Fintype V] [Fintype F]

theorem union_cut (T : Set V) :
    ((graph P H).cutFin (Prod.fst ⁻¹' T)).card = (G.cutFin T).card := by
  symm
  apply card_bij (fun e _ => Sum.inl e)
  · intro e t
    rw [UGraph.mem_cutFin,union_mem]
    exact G.mem_cutFin.mp t
  · exact fun _ _ _ _ h => Sum.inl.inj h
  rintro (e|⟨x,f⟩) h
  · exact ⟨e,G.mem_cutFin.mpr ((union_mem P H).mp ((graph P H).mem_cutFin.mp h)),rfl⟩
  obtain ⟨_,i,_,j,_⟩ := (local_mem P H).mp ((graph P H).mem_cutFin.mp h)
  exact (j i).elim

theorem layer_lower (h : split S x) :
    H.edgeConnectivity ≤ ((graph P H).cutFin S).card := by
  apply le_trans (H.edge_le h.1 h.2)
  apply card_le_card_of_injOn (fun f => Sum.inr (x,f))
  · intro f i
    exact (graph P H).mem_cutFin.mpr ((local_mem P H).mpr (H.mem_cutFin.mp i))
  exact fun _ _ _ _ t => (Prod.mk.inj (Sum.inr.inj t)).2

end Replacement

end
end Xu
