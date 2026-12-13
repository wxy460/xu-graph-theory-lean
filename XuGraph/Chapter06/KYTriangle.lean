import XuGraph.Chapter06.KYDiamond

namespace Xu.KY
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {G : SimpleGraph V} {S R T A B : Finset V} {x y z : V}

variable {u v : V}

theorem palette : ∀ a b z : Fin 3, a ≠ b →
    ∃ i j : Fin 3, i ≠ j ∧ i ≠ a ∧ i ≠ z ∧ j ≠ b ∧ j ≠ z := by decide

theorem no_own (G : SimpleGraph V) (S : Finset V) (x : V) : x ∉ hood G S x :=
  fun i => (in_hood.mp i).2.ne rfl

theorem Failure.no_tri (b : Failure G S) (i : x ∈ S) (j : y ∈ S) (k : z ∈ S)
    (e : G.Adj x y) (a : G.Adj x z) (c : G.Adj y z)
    (l : #(hood G S x) = 3) (m : #(hood G S y) = 3) : False := by
  obtain ⟨u,hu,eu,uy,uz,dx⟩ := third l j k c.ne e a
  obtain ⟨v,hv,ev,vx,vz,dy⟩ := third m i k a.ne e.symm c
  have d : u ≠ v := by
    rintro rfl
    exact uz (b.unique_tri i j e hu k eu ev a c)
  have r : (S.erase x).erase y ⊂ S :=
    ⟨(erase_subset _ _).trans (erase_subset _ _),fun h =>
      (mem_erase.mp (mem_erase.mp (h i)).2).1 rfl⟩
  obtain ⟨f,p,q⟩ := b.distinct r (mem_erase.mpr ⟨uy,mem_erase.mpr ⟨eu.ne.symm,hu⟩⟩)
    (mem_erase.mpr ⟨ev.ne.symm,mem_erase.mpr ⟨vx,hv⟩⟩) d
  obtain ⟨α,β,ab,au,az,bv,bz⟩ := palette _ _ (f z) q
  have t := p.add_point β (by
    intro w h
    obtain ⟨o,g⟩ := in_hood.mp h
    obtain ⟨ne,sw⟩ := mem_erase.mp o
    have h' : w ∈ hood G S y := in_hood.mpr ⟨sw,g⟩
    rw [dy] at h'
    simp only [mem_insert,mem_singleton,ne,false_or] at h'
    rcases h' with rfl|rfl
    · exact bz.symm
    exact bv.symm)
  apply b.no
  refine ⟨_,t.add_point α ?_⟩
  rw [dx]
  simp [ab.symm,c.ne.symm,az.symm,uy,au.symm]

theorem Failure.must_differ (b : Failure G S) (i : x ∈ S)
    (e : G.Adj x y) (m : #(hood G S y) = 3) (d : hood G S x = {y,u,v})
    (a : u ≠ y) (c : v ≠ y) {f : V → Fin 3} (p : Proper G ((S.erase x).erase y) f) :
    f u ≠ f v := by
  intro same
  have eq : hood G (S.erase x) y = (hood G S y).erase x := by
    ext w
    simp [in_hood,and_assoc]
  have small : #(hood G (S.erase x) y) < 3 := by
    rw [eq,card_erase_of_mem (in_hood.mpr ⟨i,e.symm⟩),m]
    decide
  obtain ⟨β,h⟩ := available _ f (card_image_le.trans_lt small)
  have q := p.add_point β h
  have bound : #((hood G S x).image (fun w => if w = y then β else f w)) < 3 := by
    rw [d]
    simp only [image_insert,image_singleton,if_neg a,if_neg c,same,
      insert_eq_of_mem (mem_singleton_self _)]
    have := card_insert_le β {f v}
    simpa using Nat.lt_succ_of_le this
  obtain ⟨α,k⟩ := available _ _ bound
  exact b.no ⟨_,q.add_point α k⟩

end
end Xu.KY
