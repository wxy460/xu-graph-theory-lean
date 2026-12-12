import XuGraph.Chapter03.DoubleDual
import XuGraph.Chapter03.GridHull
import XuGraph.Chapter03.RimCheck

namespace Xu.UGraph
open Set
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {K : UGraph W F} {H : UGraph W E}

theorem Iso.degree_eq [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq W]
    (j : G.Iso K) (v : V) : K.degree (j.vertex v) = G.degree v := by
  rw [degree,degree,← Equiv.sum_comp j.edge]
  apply Finset.sum_congr rfl
  intro i _
  rw [j.map_ends,← G.at_pair,Sym2.map_mk]
  simp [multiplicity]

theorem pair_missing {a b : Sym2 V} (u : V) (n : ¬a.IsDiag) (m : ¬b.IsDiag)
    (p : ∀ v, v ≠ u → (v ∈ a ↔ v ∈ b)) : a = b := by
  obtain ⟨⟨x,y⟩,rfl⟩ := Sym2.mk_surjective a
  obtain ⟨⟨w,z⟩,rfl⟩ := Sym2.mk_surjective b
  change ¬s(x,y).IsDiag at n
  change ¬s(w,z).IsDiag at m
  change ∀ v, v ≠ u → (v ∈ s(x,y) ↔ v ∈ s(w,z)) at p
  change s(x,y) = s(w,z)
  simp only [Sym2.mem_iff,Sym2.mk_isDiag_iff,Sym2.eq_iff] at *
  have px := p x
  have py := p y
  have pw := p w
  have pz := p z
  grind

namespace Representation
variable (R : G.PlaneGraph) [Fintype V] [Fintype E]

def Realizes (H : UGraph W E) :=
  ∃ f : W ≃ R.Face, ∀ e, R.dual.ends e = (H.ends e).map f

theorem Realizes.iso {R : G.PlaneGraph} (a : R.Realizes H) : H.Isomorphic R.dual := by
  obtain ⟨f,b⟩ := a
  exact ⟨⟨f,Equiv.refl _,b⟩⟩

theorem Realizes.dualOn {R : G.PlaneGraph} (a : R.Realizes H) : G.DualOn H := by
  classical
  obtain ⟨f,b⟩ := a
  apply dual_of_even
  intro C
  rw [R.dual_even_cut]
  have q (e : E) (U : Set R.Face) : e ∈ R.dual.cut U ↔ e ∈ H.cut (f ⁻¹' U) := by
    have h := b e
    rw [← H.at_pair,Sym2.map_mk] at h
    rw [R.dual.sides h,H.sides (H.at_pair e).symm]
    rfl
  constructor
  · rintro ⟨U,h⟩
    exact ⟨f ⁻¹' U,fun e => (h e).trans (q e U)⟩
  rintro ⟨U,h⟩
  exact ⟨f '' U,fun e => by rw [q,preimage_image_eq U f.injective,h]⟩

theorem realize_table (f : W ≃ R.Face) (h : ∀ i e, e ∈ R.boundary (f i) ↔ H.Inc e i) :
    R.Realizes H := by
  refine ⟨f,fun e => Sym2.ext ?_⟩
  intro U
  obtain ⟨x,rfl⟩ := f.surjective U
  rw [Sym2.mem_map]
  simp only [f.injective.eq_iff,exists_eq_right]
  exact (R.dual_inc _ _).trans (h x e)

theorem realize_missing [Fintype W] (u : W) (a : Fintype.card W = R.faceCount)
    (k : ∀ i j : W, (∀ e, H.Inc e i ↔ H.Inc e j) → i = j)
    (m : ∀ e, ¬ G.Bridge e) (l : ∀ e, ¬H.Loop e)
    (p : ∀ i, i ≠ u → ∃ U, ∀ e, e ∈ R.boundary U ↔ H.Inc e i) : R.Realizes H := by
  classical
  letI := R.faces_finite
  letI := Fintype.ofFinite R.Face
  choose b h using (fun i : {i // i ≠ u} => p i.val i.property)
  have d : ¬Function.Surjective b := by
    intro s
    have c := Fintype.card_le_of_surjective b s
    have v : Fintype.card {i // i ≠ u} < Fintype.card W :=
      Fintype.card_lt_of_injective_not_surjective _ Subtype.val_injective
        (fun j => by obtain ⟨i,t⟩ := j u;exact i.property t)
    exact (v.trans_le (a.trans Nat.card_eq_fintype_card).le).not_ge c
  unfold Function.Surjective at d
  push Not at d
  obtain ⟨Y,t⟩ := d
  let g (i : W) := if h : i = u then Y else b ⟨i,h⟩
  have r : Function.Injective g := by
    intro i j eq
    unfold g at eq
    split_ifs at eq with o q q
    · exact o.trans q.symm
    · exact (t _ eq.symm).elim
    · exact (t _ eq).elim
    apply k
    intro e
    rw [← h ⟨i,o⟩,← h ⟨j,q⟩,eq]
  let f := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨r,a.trans Nat.card_eq_fintype_card⟩)
  refine ⟨f,fun e => pair_missing (f u) (mt (R.dual_loop e).mp (m e)) ?_ ?_⟩
  · have y := l e
    rw [Loop,← H.at_pair,Sym2.mk_isDiag_iff] at y
    rw [← H.at_pair,Sym2.map_mk,Sym2.mk_isDiag_iff]
    exact f.injective.ne y
  intro U n
  obtain ⟨i,rfl⟩ := f.surjective U
  have j : i ≠ u := fun z => n (congrArg f z)
  rw [Sym2.mem_map]
  simp only [f.injective.eq_iff,exists_eq_right]
  have b' : f i = b ⟨i,j⟩ := dif_neg j
  exact (R.dual_inc _ _).trans (by rw [b'];exact h ⟨i,j⟩ e)

end Representation
end
end Xu.UGraph
