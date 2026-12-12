import XuGraph.Chapter02.FundamentalBonds
import XuGraph.Chapter02.ForestComponents

namespace Xu.UGraph
open Finset
open scoped symmDiff
variable {V E : Type*} (G : UGraph V E) {S T : Set V}

theorem complement_cut (S : Set V) : G.cut Sᶜ = G.cut S := by
  ext e
  obtain ⟨⟨x,y⟩,a⟩ := Sym2.mk_surjective (G.ends e)
  change s(x,y) = G.ends e at a
  rw [G.sides a.symm,G.sides a.symm,Set.mem_compl_iff,Set.mem_compl_iff]
  tauto

theorem subset_same_cut (c : G.Connected) (ne : T.Nonempty) (sub : T ⊆ S)
    (eq : G.cut S = G.cut T) : T = S := by
  by_contra n
  obtain ⟨y,m,out⟩ := Set.not_subset.mp (mt (Set.Subset.antisymm sub) n)
  obtain ⟨x,h⟩ := ne
  obtain ⟨e,a⟩ := G.connected_iff_cut.mp c (S ∆ T)
    ⟨y,Set.mem_symmDiff.mpr (Or.inl ⟨m,out⟩)⟩
    ⟨x,fun u => (Set.mem_symmDiff.mp u).elim (fun b => b.2 h) (fun b => b.2 (sub h))⟩
  rw [G.cut_symmDiff,eq,Set.mem_symmDiff] at a
  tauto

theorem joined_restrict (S : Set V) (ne : S.Nonempty) :
    G.Joined S ↔ (G.restrict (Subgraph.induced G.Inc S ne)).Connected := by
  let H := Subgraph.induced G.Inc S ne
  refine ⟨G.connected_of_joined H (fun _ h => h),fun h => ?_⟩
  exact G.joined_of_reach (fun u : H.verts => u.val) (G.restrict H).Adj Subtype.property
    (fun x hx => ⟨⟨x,hx⟩,rfl⟩) (G.restrict_adj H) h

theorem stable_cut (sub : G.cut T ⊆ G.cut S) : G.StableOn S (· ∈ T) := by
  rintro x hx y hy ⟨e,a⟩
  exact not_not.mp fun n => (G.sides a).mp (sub ((G.sides a).mpr n)) (iff_of_true hx hy)

theorem joined_cut (a : G.Joined S) (b : G.Joined Sᶜ)
    (sub : G.cut T ⊆ G.cut S) (ne : (G.cut T).Nonempty) : G.cut T = G.cut S := by
  have left (x) (hx : x ∈ S) (y) (hy : y ∈ S) : x ∈ T ↔ y ∈ T :=
    ⟨a _ (G.stable_cut sub) x hx y hy,a _ (G.stable_cut sub) y hy x hx⟩
  have s : G.cut T ⊆ G.cut Sᶜ := by rw [G.complement_cut];exact sub
  have right (x) (hx : x ∈ Sᶜ) (y) (hy : y ∈ Sᶜ) : x ∈ T ↔ y ∈ T :=
    ⟨b _ (G.stable_cut s) x hx y hy,b _ (G.stable_cut s) y hy x hx⟩
  obtain ⟨e,m⟩ := ne
  obtain ⟨x,hx,y,hy,r⟩ := sub m
  refine Set.Subset.antisymm sub ?_
  rintro f ⟨u,hu,v,hv,t⟩
  rw [G.sides t,← left x hx u hu,← right y hy v hv]
  exact (G.sides r).mp m

variable [Fintype E]

theorem bond_joined (c : G.Connected) (n : Sᶜ.Nonempty) (b : G.Bond (G.cutFin S)) :
    G.Joined S := by
  intro P stable x hx y hy px
  let T := {z | z ∈ S ∧ P z}
  have nt : T.Nonempty := ⟨x,hx,px⟩
  have sub : G.cutFin T ⊆ G.cutFin S := by
    intro e m
    obtain ⟨a,⟨ma,pa⟩,v,nv,r⟩ := G.mem_cutFin.mp m
    exact G.mem_cutFin.mpr ⟨a,ma,v,fun mv => nv ⟨mv,(stable a ma v mv ⟨e,r⟩).mp pa⟩,r⟩
  obtain ⟨z,hz⟩ := n
  obtain ⟨e,m⟩ := G.connected_iff_cut.mp c T nt ⟨z,fun v => hz v.1⟩
  have eq := b.2 _ sub ⟨⟨T,fun _ => G.mem_cutFin⟩,e,G.mem_cutFin.mpr m⟩
  have same := G.subset_same_cut c nt (S := S) (fun _ a => a.1) (by
    ext i
    rw [← G.mem_cutFin,← G.mem_cutFin,eq])
  exact (show y ∈ T by rw [same];exact hy).2

theorem bond_iff_joined (c : G.Connected) (a : S.Nonempty) (b : Sᶜ.Nonempty) :
    G.Bond (G.cutFin S) ↔ G.Joined S ∧ G.Joined Sᶜ := by
  have eq : G.cutFin Sᶜ = G.cutFin S := by ext;rw [G.mem_cutFin,G.mem_cutFin,G.complement_cut]
  constructor
  · intro h
    exact ⟨G.bond_joined c b h,G.bond_joined c (by rwa [compl_compl]) (eq.symm ▸ h)⟩
  rintro ⟨left,right⟩
  obtain ⟨e,m⟩ := G.connected_iff_cut.mp c S a b
  refine ⟨⟨⟨S,fun _ => G.mem_cutFin⟩,e,G.mem_cutFin.mpr m⟩,?_⟩
  rintro C sub ⟨⟨T,s⟩,u,h⟩
  have g := G.joined_cut left right (T := T)
    (fun {i} t => G.mem_cutFin.mp (sub ((s i).mpr t))) ⟨u,(s u).mp h⟩
  ext i
  rw [s,g,G.mem_cutFin]

theorem minimal_cut_iff (c : G.Connected) (a : S.Nonempty) (b : Sᶜ.Nonempty) :
    G.Bond (G.cutFin S) ↔ (G.restrict (Subgraph.induced G.Inc S a)).Connected ∧
      (G.restrict (Subgraph.induced G.Inc Sᶜ b)).Connected := by
  rw [G.bond_iff_joined c a b,G.joined_restrict S a,G.joined_restrict Sᶜ b]

end Xu.UGraph
