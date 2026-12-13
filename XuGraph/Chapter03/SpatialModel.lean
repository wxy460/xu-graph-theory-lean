import XuGraph.Chapter03.SpatialRigidity

namespace Xu.Space
open UGraph
noncomputable section
variable {V E F W J L : Type*} {G : UGraph V E} {D : UGraph F E} {H : UGraph W J} {K : UGraph L J}

def On (G : UGraph V E) (D : UGraph F E) (x : V) (u : F) : Prop := ∃ e, G.Inc e x ∧ D.Inc e u

structure Model (G : UGraph V E) (D : UGraph F E) where
  X : V → Vec
  U : E → Vec
  N : F → Vec
  A : ℝ
  B : ℝ
  a : 1 < A
  b : 1 < B
  normX : ∀ v, dot (X v) (X v) = A
  normU : ∀ e, dot (U e) (U e) = 1
  normN : ∀ u, dot (N u) (N u) = B
  xu : ∀ e v, G.Inc e v → dot (X v) (U e) = 1
  un : ∀ e u, D.Inc e u → dot (U e) (N u) = 1
  support : ∀ v u, dot (X v) (N u) ≤ 1 ∧ (dot (X v) (N u) = 1 ↔ On G D v u)
  distinctX : Function.Injective X
  distinctU : Function.Injective U
  distinctN : Function.Injective N

def mapFlag (p : G.Iso H) (q : D.Iso K) (m : p.edge = q.edge) (x : Flag G D) : Flag H K :=
  ⟨p.vertex x.v,p.edge x.i,q.vertex x.u,by
    rw [Inc,p.map_ends,Sym2.mem_map];exact ⟨_,x.left,rfl⟩,by
    rw [Inc,m,q.map_ends,Sym2.mem_map];exact ⟨_,x.right,rfl⟩⟩

theorem mapFlag_injective (p : G.Iso H) (q : D.Iso K) (m : p.edge = q.edge) :
    Function.Injective (mapFlag p q m) := fun _ _ t =>
  UGraph.Flag.ext (p.vertex.injective (congrArg Flag.v t)) (p.edge.injective (congrArg Flag.i t))
    (q.vertex.injective (congrArg Flag.u t))

variable {h k : ℕ} [Fintype V] [Fintype E] [Fintype F] [Fintype W] [Fintype J] [Fintype L]

def Model.frame (r : Model G D) (w : G.FlagPair D h k) : Frame w.system where
  X i := r.X i.v
  U i := r.U i.i
  N i := r.N i.u
  A := r.A
  B := r.B
  a := r.a
  b := r.b
  normX _ := r.normX _
  normU _ := r.normU _
  normN _ := r.normN _
  xu i := r.xu _ _ i.left
  xn i := (r.support _ _).2.mpr ⟨_,i.left,i.right⟩
  un i := r.un _ _ i.right
  support _ _ := (r.support _ _).1
  atX i := ⟨r.distinctX.ne (w.zero i).2.2,congrArg r.U (w.zero i).1,congrArg r.N (w.zero i).2.1⟩
  atN i := ⟨congrArg r.X (w.last i).2.1,congrArg r.U (w.last i).1,r.distinctN.ne (w.last i).2.2⟩
  atU i := ⟨congrArg r.X (w.one i).1,r.distinctU.ne (fun t =>
    w.moved 1 i (UGraph.Flag.ext (w.one i).1 t (w.one i).2)),congrArg r.N (w.one i).2⟩

theorem commutes (w : G.FlagPair D h k) (z : H.FlagPair K h k)
    (p : G.Iso H) (q : D.Iso K) (m : p.edge = q.edge) (n : Fin 3) (i : Flag G D) :
    mapFlag p q m (w.flip n i) = z.flip n (mapFlag p q m i) := by
  apply (z.either n _ _ _).resolve_left ((mapFlag_injective p q m).ne (w.moved n i))
  rcases show n = 0 ∨ n = 1 ∨ n = 2 by omega with rfl|rfl|rfl
  · exact ⟨congrArg p.edge (w.zero i).1,congrArg q.vertex (w.zero i).2.1⟩
  · exact ⟨congrArg p.vertex (w.one i).1,congrArg q.vertex (w.one i).2⟩
  exact ⟨congrArg p.edge (w.last i).1,congrArg p.vertex (w.last i).2.1⟩

def sqDist (P Q : Vec) := dot (P-Q) (P-Q)

theorem normalized (r : Model G D) (s : Model H K) (w : G.FlagPair D h k) (z : H.FlagPair K h k)
    (u : 3 ≤ h ∧ h ≤ 5 ∧ 3 ≤ k ∧ k ≤ 5) (p : G.Iso H) (q : D.Iso K) (m : p.edge = q.edge)
    (v v' : V) : sqDist (r.X v) (r.X v') = sqDist (s.X (p.vertex v)) (s.X (p.vertex v')) := by
  have dot_eq (x y) : dot (r.X x) (r.X y) = dot (s.X (p.vertex x)) (s.X (p.vertex y)) := by
    obtain ⟨a,rfl⟩ := w.onto_vertex x
    obtain ⟨b,rfl⟩ := w.onto_vertex y
    exact (r.frame w).rigidity (s.frame z) (mapFlag p q m) (commutes w z p q m) u a (w.all a) b
  simp only [sqDist,subL,subR,dot_eq]

end
end Xu.Space
