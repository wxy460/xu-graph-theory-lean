import XuGraph.Chapter06.GrotzschTheorem
import XuGraph.Chapter03.GridDrawing
import XuGraph.Chapter06.ColorCounting

namespace Xu.Diagonals
open UGraph

def edges (i : Fin 7) : Fin 6 × Fin 6 :=
  ![(0,1),(1,2),(2,3),(3,0),(0,4),(4,5),(5,2)] i

def points (i : Fin 6) : Grid.Point :=
  ![(42,110),(155,30),(268,110),(155,190),(55,245),(255,245)] i

abbrev G := Grid.graph edges

theorem drawing : Grid.test edges points := by decide +kernel
theorem planar : G.Simple ∧ G.Planar :=
  ⟨Grid.simple drawing,(Grid.straight drawing).planar⟩

set_option synthInstance.maxSize 2048 in
theorem original : G.NoTriangle := by
  unfold NoTriangle Adj
  decide +kernel

theorem blocked : G.threeSteps 0 2 :=
  ⟨4,5,⟨4,rfl⟩,⟨5,rfl⟩,⟨6,rfl⟩⟩

theorem triangle : ¬ (G.diagonal (show (0 : Fin 6) ≠ 2 by decide)).NoTriangle := by
  let n : (0 : Fin 6) ≠ 2 := by decide
  have h : identifyEnds n 0 = identifyEnds n 2 := by rw [identify_self,identify_other n n]
  intro t
  exact t (identifyEnds n 0) (identifyEnds n 4) (identifyEnds n 5)
    ((diagonal_adj n _ _).mpr ⟨0,4,⟨4,rfl⟩,rfl,rfl⟩)
    ((diagonal_adj n _ _).mpr ⟨2,5,G.adj_symm ⟨6,rfl⟩,h.symm,rfl⟩)
    ((diagonal_adj n _ _).mpr ⟨4,5,⟨5,rfl⟩,rfl,rfl⟩)

theorem free : ¬ G.threeSteps 1 3 := by
  unfold threeSteps Adj
  decide +kernel

theorem safe : (G.diagonal (show (1 : Fin 6) ≠ 3 by decide)).NoTriangle :=
  original.diagonal _ (original 0 1 3 ⟨0,rfl⟩ (G.adj_symm ⟨3,rfl⟩)) free

abbrev Row := Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3

def colors (r : Row) (i : Fin 6) : Fin 3 :=
  ![r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1,r.2.2.2.2.2] i

def rows : List Row :=
  let s := List.finRange 3
  (s ×ˢ (s ×ˢ (s ×ˢ (s ×ˢ (s ×ˢ s))))).filter fun (a,b,c,d,u,v) =>
    decide (a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ a ∧ a ≠ u ∧ u ≠ v ∧ v ≠ c)

theorem distinct : rows.Nodup := by
  have h := List.nodup_finRange 3
  exact List.Nodup.filter _ (h.product (h.product (h.product (h.product (h.product h)))))

theorem valid (r : Row) : r ∈ rows ↔ G.Proper 3 (colors r) := by
  obtain ⟨a,b,c,d,u,v⟩ := r
  simp only [rows,List.mem_filter,List.mem_product,List.mem_finRange,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨ab,bc,cd,da,au,uv,vc⟩ x y ⟨e,p⟩
    have t : colors (a,b,c,d,u,v) (edges e).1 ≠ colors (a,b,c,d,u,v) (edges e).2 := by
      fin_cases e
      · exact ab
      · exact bc
      · exact cd
      · exact da
      · exact au
      · exact uv
      exact vc
    rcases Sym2.eq_iff.mp p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact t
    exact t.symm
  intro p
  exact ⟨p 0 1 ⟨0,rfl⟩,p 1 2 ⟨1,rfl⟩,p 2 3 ⟨2,rfl⟩,p 3 0 ⟨3,rfl⟩,p 0 4 ⟨4,rfl⟩,
    p 4 5 ⟨5,rfl⟩,p 5 2 ⟨6,rfl⟩⟩

theorem all (f : Fin 6 → Fin 3) (p : G.Proper 3 f) :
    ∃ r ∈ rows, colors r = f := by
  have h : colors (f 0,f 1,f 2,f 3,f 4,f 5) = f := by funext i; fin_cases i <;> rfl
  exact ⟨_,(valid _).mpr (by rwa [h]),h⟩

set_option maxHeartbeats 2000000 in
theorem counts : rows.length = 42 ∧
    (rows.filter fun r => colors r 0 == colors r 2).length = 24 ∧
    (rows.filter fun r => colors r 1 == colors r 3).length = 30 := by decide +kernel

end Xu.Diagonals

namespace Xu.UGraph
open scoped Classical
variable {V E : Type*} {x y : V}
noncomputable def diagonalColors (G : UGraph V E) (n : x ≠ y) (k : ℕ) :
    {c : G.Paintings k // c.val x = c.val y} ≃ (G.diagonal n).Paintings k where
  toFun c := ⟨fun v => c.val.val v.val,by
    intro u v a
    obtain ⟨z,w,t,rfl,rfl⟩ := (diagonal_adj n _ _).mp a
    dsimp only
    rw [identify_color n c.property,identify_color n c.property]
    exact c.val.property _ _ t⟩
  invFun c := ⟨⟨c.val ∘ identifyEnds n,fun u v t =>
    c.property _ _ ((diagonal_adj n _ _).mpr ⟨u,v,t,rfl,rfl⟩)⟩,by
    simp only [Function.comp_apply,identify_self,identify_other n n]⟩
  left_inv c := Subtype.ext (Subtype.ext (funext (identify_color n c.property)))
  right_inv c := Subtype.ext (funext fun v => congrArg c.val (identify_val n v))

end Xu.UGraph
