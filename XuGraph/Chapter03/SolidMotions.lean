import XuGraph.Chapter03.FiveSolids

namespace Xu.Space
open Module
noncomputable section

def pairing (L : Vec ≃ₗ[ℝ] Vec) : Vec →ₗ[ℝ] Vec →ₗ[ℝ] ℝ where
  toFun x := {
    toFun := fun y => dot (L x) (L y)
    map_add' := by intros;simp
    map_smul' := by intros;simp }
  map_add' := by intros;apply LinearMap.ext;intro;simp
  map_smul' := by intros;apply LinearMap.ext;intro;simp

def Orthogonal (L : Vec ≃ₗ[ℝ] Vec) : Prop := ∀ x y, dot (L x) (L y) = dot x y

theorem check_basis (L : Vec ≃ₗ[ℝ] Vec) (b : Basis (Fin 3) ℝ Vec)
    (p : ∀ i j, dot (L (b i)) (L (b j)) = dot (b i) (b j)) : Orthogonal L := by
  have q : pairing L = pairing (.refl ℝ Vec) :=
    b.ext (fun i => b.ext (p i))
  intro x y
  exact DFunLike.congr_fun (DFunLike.congr_fun q x) y

namespace Frame
variable {I J : Type*} {h k : ℕ} {S : FlagCount.Trio I h k} {T : FlagCount.Trio J h k}
  (r : Frame S) (s : Frame T)

theorem independent (i : I) : LinearIndependent ℝ ![r.U i,r.X i,r.N i-r.U i] := by
  apply normal_basis
  · rw [r.normU,r.normX,one_mul];exact r.a.ne'
  · rw [comm,r.xu]
  · rw [subL,comm,r.un,r.normU,sub_self]
  · rw [subL,comm (r.N i),comm (r.U i),r.xn,r.xu,sub_self]
  intro t
  have w := r.normN i
  rw [sub_eq_zero.mp t,r.normU] at w
  exact r.b.ne w

def basis (i : I) : Basis (Fin 3) ℝ Vec :=
  Basis.mk (r.independent i) ((r.independent i).span_eq_top_of_card_eq_finrank
    (by simp [Vec,finrank_prod,finrank_self])).ge

theorem basis_pair (i : I) (a b : Fin 3) : dot (r.basis i a) (r.basis i b) =
    (![![1,1,0],![1,r.A,0],![0,0,r.B-1]] : Fin 3 → Fin 3 → ℝ) a b := by
  fin_cases a <;> fin_cases b <;>
    simp [basis,r.normN,r.normX,r.normU,r.xu,r.xn,r.un,comm (r.N i) (r.U i),comm (r.N i) (r.X i),
      comm (r.U i) (r.X i)]

theorem alignment (i : I) (j : J) (u : 3 ≤ h ∧ h ≤ 5 ∧ 3 ≤ k ∧ k ≤ 5) :
    ∃ L : Vec ≃ₗ[ℝ] Vec, Orthogonal L ∧ L (r.X i) = s.X j ∧ L (r.U i) = s.U j ∧ L (r.N i) = s.N j := by
  let L := (r.basis i).equiv (s.basis j) (Equiv.refl _)
  have a (x) : L (r.basis i x) = s.basis j x := Basis.equiv_apply _ _ _ _
  have y : L (r.X i) = s.X j := by simpa [basis] using a 1
  have t : L (r.U i) = s.U j := by simpa [basis] using a 0
  have v : L (r.N i - r.U i) = s.N j - s.U j := by simpa [basis] using a 2
  rw [map_sub,t] at v
  refine ⟨L,check_basis L (r.basis i) ?_,y,t,sub_left_inj.mp v⟩
  intro x w
  obtain ⟨_,_,p,q⟩ := r.parameters s i j u
  rw [a,a,r.basis_pair,s.basis_pair,p,q]

theorem motion (g : I → J) (m : ∀ n i, g (S.s n i) = T.s n (g i))
    (u : 3 ≤ h ∧ h ≤ 5 ∧ 3 ≤ k ∧ k ≤ 5) (a : I) (f : S.From a) :
    ∃ L : Vec ≃ₗ[ℝ] Vec, Orthogonal L ∧ ∀ i, L (r.X i) = s.X (g i) ∧ L (r.U i) = s.U (g i) ∧
      L (r.N i) = s.N (g i) := by
  obtain ⟨L,p,l⟩ := r.alignment s a (g a) u
  obtain ⟨x,y,_⟩ := r.parameters s a (g a) u
  refine ⟨L,p,f _ l ?_⟩
  rintro n i ⟨j,b,c⟩
  rw [m]
  rcases show n = 0 ∨ n = 1 ∨ n = 2 by omega with rfl|rfl|rfl
  · rw [r.changeX,s.changeX,(r.atX i).2.1,(s.atX (g i)).2.1,(r.atX i).2.2,
      (s.atX (g i)).2.2,map_sub,map_smul,j,b,c]
    exact ⟨rfl,rfl,rfl⟩
  · rw [r.changeU,s.changeU,(r.atU i).1,(s.atU (g i)).1,(r.atU i).2.2,
      (s.atU (g i)).2.2,map_sub,map_add,map_smul,map_smul,j,b,c,x,y]
    exact ⟨rfl,rfl,rfl⟩
  rw [r.changeN,s.changeN,(r.atN i).1,(s.atN (g i)).1,(r.atN i).2.1,
    (s.atN (g i)).2.1,map_sub,map_smul,j,b,c]
  exact ⟨rfl,rfl,rfl⟩

end Frame
end
end Xu.Space
