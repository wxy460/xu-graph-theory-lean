import XuGraph.Chapter06.TotalStars
import XuGraph.Chapter06.TotalBipartite
import XuGraph.Chapter06.EqualParts

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}

namespace ColorTable
variable {T : V → V → ℕ}

def Rows (T : V → V → ℕ) (k : ℕ) := (∀ x y, T x y = T y x) ∧
  (∀ x y, T x y ≤ k) ∧ ∀ x y z, 0 < T x y → T x y = T x z → y = z

def Vertices (T : V → V → ℕ) := (∀ x, 0 < T x x) ∧
  ∀ x y, x ≠ y → 0 < T x y → T x x ≠ T y y

def Represents (T : V → V → ℕ) (G : UGraph V E) := G.Simple ∧
  ∀ x y, G.Adj x y ↔ x ≠ y ∧ 0 < T x y

def edgeValue (b : Rows T k) (G : UGraph V E) (e : E) : ℕ :=
  Sym2.lift ⟨T,b.1⟩ (G.ends e)

theorem value_at (b : Rows T k) (h : G.ends e = s(x,y)) : edgeValue b G e = T x y := by
  rw [edgeValue,h]
  rfl

theorem range (b : Rows T k) (a : Represents T G) (e : E) :
    0 < edgeValue b G e ∧ edgeValue b G e ≤ k := by
  obtain ⟨⟨x,y⟩,h⟩ := Sym2.mk_surjective (G.ends e)
  rw [value_at b h.symm]
  exact ⟨((a.2 x y).mp ⟨e,h.symm⟩).2,b.2.1 x y⟩

def paint (b : Rows T k) (a : Represents T G) (e : E) : Fin k :=
  ⟨edgeValue b G e-1,by have := range b a e;omega⟩

theorem paint_at (b : Rows T k) (a : Represents T G) (h : G.ends e = s(x,y)) :
    (paint b a e).val+1 = T x y := by
  change edgeValue b G e-1+1 = _
  rw [Nat.sub_add_cancel (range b a e).1,value_at b h]

theorem edges (b : Rows T k) (a : Represents T G) : G.EdgeColoring k (paint b a) := by
  rintro e f ⟨n,x,i,j⟩ w
  obtain ⟨y,p⟩ := Sym2.mem_iff_exists.mp i
  obtain ⟨z,q⟩ := Sym2.mem_iff_exists.mp j
  have h : T x y = T x z := by rw [← paint_at b a p,← paint_at b a q,w]
  have t := b.2.2 _ _ _ (((a.2 x y).mp ⟨e,p⟩).2) h
  exact n (a.1.2 (by rw [p,q,t]))

def vertex (b : Rows T k) (v : Vertices T) (x : V) : Fin k :=
  ⟨T x x-1,by have := b.2.1 x x;have := v.1 x;omega⟩

theorem vertex_at (b : Rows T k) (v : Vertices T) (x : V) : (vertex b v x).val+1 = T x x :=
  Nat.sub_add_cancel (v.1 x)

theorem total (b : Rows T k) (a : Represents T G) (v : Vertices T) :
    G.TotalColoring k (vertex b v) (paint b a) := by
  refine ⟨?_,edges b a,?_⟩
  · intro x y h q
    obtain ⟨r,t⟩ := (a.2 x y).mp h
    exact v.2 x y r t (by rw [← vertex_at b v,← vertex_at b v y,q])
  intro e x i u
  obtain ⟨y,p⟩ := Sym2.mem_iff_exists.mp i
  obtain ⟨d,w⟩ := (a.2 x y).mp ⟨e,p⟩
  exact d (b.2.2 _ _ _ w (by rw [← paint_at b a p,← vertex_at b v,u])).symm

end ColorTable

end Xu.UGraph
