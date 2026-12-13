import XuGraph.Chapter05.AssignmentShift

namespace Xu.Assignment
open Finset Hungarian
variable {W : Type*} {n : ℕ} [NeZero n] [AddCommGroup W] [LinearOrder W]
  {M : Finset (Edge n)} {w : Board n W} {u : Label n W} {D : Tree n}
  {U : Finset (Fin n)}

abbrev Ready (w : Board n W) (u : Label n W) (M : Finset (Edge n))
    (U : Finset (Fin n)) (D : Tree n) :=
  Valid Prod.fst Prod.snd (allowed w u) M U D

theorem left_path {x y} {p : (net n).Walk x y} {e : Edge n}
    (s : ∀ v ∈ p.vertices, Inside D v) (m : e ∈ p.edges) : e.1 ∈ D.S ∧ e.2 ∈ D.T := by
  have h (v : Fin n ⊕ Fin n) := Chain.vertex_of_edge (v := v) (R := (net n).step) (ends := (net n).ends)
    (fun _ _ _ k => k) p m
  exact ⟨s _ (h (v := .inl e.1) (by simp [net,Ports.graph])),
    s _ (h (v := .inr e.2) (by simp [net,Ports.graph]))⟩

theorem keep_tree (v : Ready w u M U D) (a : W) : Ready w (shift u D a) M U D := by
  refine ⟨v.free,fun e m => preserve (v.used e m) (v.paired e m) a,v.size,v.seeds,
    v.paired,v.right,?_⟩
  intro i t
  obtain ⟨r,b,c,p,k,l,m,s,g⟩ := v.paths i t
  refine ⟨_,b,c,p,k,l,m,s,fun e h => ?_⟩
  obtain ⟨j,q⟩ := left_path (p := p) s h
  exact preserve (g e h) (iff_of_true j q) a

theorem reached (v : Ready w u M U D) : D.T ⊆ neighbors w u D.S := by
  intro j t
  obtain ⟨e,m,rfl⟩ := v.right j t
  exact mem_filter.mpr ⟨mem_univ _,e.1,(v.paired e m).mpr t,v.used e m⟩

theorem equality_set (v : Ready w u M U D) (c : Stuck w u D) : D.T = neighbors w u D.S := by
  refine Subset.antisymm (reached v) fun j t => ?_
  obtain ⟨i,s,k⟩ := (mem_filter.mp t).2
  exact c (i,j) k s

theorem strict_growth (v : Ready w u M U D) (d : D.T.card < D.S.card) :
    D.T ⊂ neighbors w (update w u D) D.S := by
  refine ⟨reached (keep_tree v _),fun g => new_edge w u d ?_⟩
  exact fun e m t => g (mem_filter.mpr ⟨mem_univ _,e.1,t,m⟩)

variable [IsOrderedAddMonoid W]

theorem improve (f : Feasible w u) (v : Ready w u M U D)
    (c : Stuck w u D) (b : U.card = 1) :
    0 < alpha w u D ∧ D.T = neighbors w u D.S ∧
    D.T ⊂ neighbors w (update w u D) D.S ∧ Feasible w (update w u D) ∧
    Ready w (update w u D) M U D ∧ total (update w u D) < total u := by
  have h := v.size
  rw [b,add_comm] at h
  have g : D.T.card < D.S.card := by omega
  have p := alpha_pos f c g
  exact ⟨p,equality_set v c,strict_growth v g,feasible_update f c g,keep_tree v _,
    (shift_total u _ h).trans_lt (sub_lt_self _ p)⟩

end Xu.Assignment
