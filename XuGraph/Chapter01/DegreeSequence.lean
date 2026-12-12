import XuGraph.Chapter01.Connectivity
import XuGraph.Chapter01.Tournaments

namespace Xu.UGraph
open Finset
variable {V E : Type*} (G : UGraph V E) {S : Set V}

theorem no_cross (h : ¬G.Connected) (v : V) :
    ∃ S : Set V, S.Nonempty ∧ v ∉ S ∧ ¬(G.cut S).Nonempty := by
  rw [G.connected_iff_cut] at h
  push Not at h
  obtain ⟨S,hs,ht,eq⟩ := h
  by_cases hv : v ∈ S
  · refine ⟨Sᶜ,ht,not_not.mpr hv,?_⟩
    rintro ⟨e,x,hx,y,hy,r⟩
    have hy' : y ∈ S := not_not.mp hy
    have he : e ∈ G.cut S := ⟨y,hy',x,hx,r.trans (Sym2.eq_swap ..)⟩
    simp [eq] at he
  · exact ⟨S,hs,hv,by simp [eq]⟩

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem degree_in_side (h : G.Simple) (none : ¬(G.cut S).Nonempty) {x : V} (hx : x ∈ S) :
    G.degree x + 1 ≤ S.ncard := by
  classical
  let H := G.toSimpleGraph h
  have sub : ↑(insert x (H.neighborFinset x)) ⊆ S := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact hx
    obtain ⟨e,eq⟩ := (H.mem_neighborFinset _ _).mp hy
    exact by_contra fun hn => none ⟨e,x,hx,y,hn,eq⟩
  have a := Set.ncard_le_ncard sub
  rw [Set.ncard_coe_finset,card_insert_of_notMem (by simp),
    SimpleGraph.card_neighborFinset_eq_degree] at a
  rwa [G.simple_degree h]

theorem degree_sequence_connected {n : ℕ} (h : G.Simple) (e : Fin (n+1) ≃ V)
    (sorted : Monotone (fun i => G.degree (e i)))
    (bound : ∀ i, i.val + 1 ≤ n - G.degree (e (Fin.last n)) → i.val + 1 ≤ G.degree (e i)) :
    G.Connected := by
  classical
  by_contra bad
  let v := e (Fin.last n)
  obtain ⟨S,hs,hv,no⟩ := G.no_cross bad v
  have no' : ¬(G.cut Sᶜ).Nonempty := by
    rintro ⟨a,x,hx,y,hy,r⟩
    exact no ⟨a,y,not_not.mp hy,x,hx,r.trans (Sym2.eq_swap ..)⟩
  have high := G.degree_in_side h no' (show v ∈ Sᶜ from hv)
  have total : S.ncard + Sᶜ.ncard = n+1 := by
    rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card,
      ← Fintype.card_congr e, Fintype.card_fin]
  have pos : 0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr hs
  let i : Fin (n+1) := ⟨S.ncard-1,by omega⟩
  have i_eq : i.val+1 = S.ncard := by simp [i,Nat.sub_add_cancel pos]
  have lo : S.ncard ≤ G.degree (e i) := by
    rw [← i_eq]
    exact bound i (by change i.val + 1 ≤ n - G.degree v; omega)
  have prior (u : S) : (e.symm u).val < i.val := by
    by_contra! le
    have cmp : G.degree (e i) ≤ G.degree u := by
      simpa using sorted (show i ≤ e.symm u from le)
    have small := G.degree_in_side h no u.property
    omega
  let f : S → Fin i.val := fun u => ⟨_,prior u⟩
  have inj : Function.Injective f := fun _ _ eq =>
    Subtype.ext (e.symm.injective (Fin.ext (congrArg (@Fin.val i.val) eq)))
  have size := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin,← Set.toFinset_card,← Set.ncard_eq_toFinset_card'] at size
  omega

end Xu.UGraph
