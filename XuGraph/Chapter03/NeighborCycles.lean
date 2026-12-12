import XuGraph.Chapter03.HamiltonPiece
import XuGraph.Chapter01.HamiltonDelete

namespace Xu.UGraph
open Set
variable {V E : Type*} {G : UGraph V E} {S : Set V}

def ThreeConnected (G : UGraph V E) [Fintype V] := 4 ≤ G.order ∧ G.Connected ∧
  (∀ x, G.Joined ({x} : Set V)ᶜ) ∧ ∀ x y, G.Joined ({x,y} : Set V)ᶜ

theorem joined_delete (h : G.Joined S) (x : V) {A : Set V} (a : G.Joined A)
    (s : A ⊆ S \ {x}) (k : ∀ v ∈ S \ {x}, G.Adj x v → v ∈ A) :
    G.Joined (S \ {x}) := by
  classical
  intro P st u mu v mv pu
  let Q (z : V) := if z = x then ∃ i ∈ A, P i else P z
  have at_x (i : V) (m : i ∈ S) (n : i ≠ x) (e : G.Adj x i) : Q x ↔ Q i := by
    have t := k i ⟨m,n⟩ e
    simp only [Q,if_pos rfl,if_neg n]
    refine ⟨?_,fun p => ⟨i,t,p⟩⟩
    rintro ⟨b,l,r⟩
    exact a P (fun _ f _ g => st _ (s f) _ (s g)) b l i t r
  have stable : G.StableOn S Q := by
    intro i mi j mj step
    by_cases b : i = x
    · subst i
      by_cases c : j = x
      · rw [c]
      exact at_x j mj c step
    by_cases c : j = x
    · subst j
      exact (at_x i mi b (G.adj_symm step)).symm
    simpa only [Q,if_neg b,if_neg c] using st i ⟨mi,b⟩ j ⟨mj,c⟩ step
  have r := h Q stable u mu.1 v mv.1
  simpa only [Q,if_neg (show u ≠ x from mu.2),if_neg (show v ≠ x from mv.2)] using
    r (by simpa only [Q,if_neg (show u ≠ x from mu.2)] using pu)

variable [Fintype V]

theorem three_of_neighbors (n : 4 ≤ G.order) (h : G.Connected)
    (a : ∀ x, ∃ A : Set V, G.Robust A ∧ x ∉ A ∧ ∀ v, G.Adj x v → v ∈ A) :
    G.ThreeConnected := by
  have start : G.Joined Set.univ := G.joined_of_reach id G.Adj (fun _ => mem_univ _)
    (fun x _ => ⟨x,rfl⟩) (fun _ _ e => e) h
  have one (x : V) : G.Joined ({x} : Set V)ᶜ := by
    obtain ⟨A,d,k,m⟩ := a x
    rw [show ({x} : Set V)ᶜ = Set.univ \ {x} by ext; simp]
    exact joined_delete start x d.2.1 (fun v b => ⟨mem_univ _,fun e =>
      k ((show v = x from e) ▸ b)⟩) (fun v _ => m v)
  refine ⟨n,h,one,fun x y => ?_⟩
  obtain ⟨A,d,k,m⟩ := a y
  rw [show ({x,y} : Set V)ᶜ = ({x} : Set V)ᶜ \ {y} by ext; simp]
  exact joined_delete (one x) y (d.2.2 x)
    (fun v b => ⟨b.2,fun e => k ((show v = y from e) ▸ b.1)⟩)
    fun v b e => ⟨m v e,b.1⟩

theorem robust_cycle {x : V} (p : G.Walk x x)
    (nd : p.vertices.tail.Nodup) (l : 3 ≤ p.length) : G.Robust {v | v ∈ p.vertices} := by
  classical
  let H := Subgraph.induced G.Inc {v | v ∈ p.vertices} ⟨x,p.start_mem⟩
  let f : H.verts ↪ V := Function.Embedding.subtype _
  let a : H.verts := ⟨x,p.start_mem⟩
  have full : G.Full H := fun _ t => t
  obtain ⟨q,k⟩ := pull_piece f (G.full_adj H full) p (a := a) (b := a) rfl rfl
    (fun z m => ⟨⟨z,m⟩,rfl⟩)
  have d : q.vertices.tail.Nodup := by
    apply List.Nodup.of_map f
    rw [show q.vertices.tail.map f = (q.vertices.map f).tail by cases q.vertices <;> rfl,k]
    exact nd
  have b := congrArg List.length k
  rw [List.length_map,Chain.length_vertices,Chain.length_vertices] at b
  have ham : (G.restrict H).Hamiltonian := by
    refine ⟨a,q,q.reduced_cycle (ends := (G.restrict H).ends) (fun _ _ _ t => t) d
      (by omega) (by omega),?_⟩
    intro y
    have t : f y ∈ q.vertices.map f := k.symm ▸ (show f y ∈ p.vertices from y.property)
    obtain ⟨w,m,j⟩ := List.mem_map.mp t
    exact f.injective j ▸ m
  exact G.robust_of_block H ⟨(G.restrict H).hamilton_connected ham,(G.restrict H).hamilton_no_cut ham⟩

end Xu.UGraph

namespace Xu.Rim
variable {V E : Type*} (G : UGraph V E) [DecidableEq V]

abbrev neighborTest (x : V) (d : V × List (E × V)) :=
  walk G d.1 d.1 d.2 = true ∧ 3 ≤ d.2.length ∧ (d.2.map Prod.snd).Nodup ∧
    x ∉ d.1 :: d.2.map Prod.snd ∧
    ∀ e, x ∈ G.ends e → ∀ v ∈ G.ends e, v ∈ d.1 :: d.2.map Prod.snd ∨ v = x

theorem connected_check (a : V) (t : List (E × V)) (w : walk G a a t = true)
    (all : ∀ v, v ∈ a :: t.map Prod.snd) : G.Connected := by
  obtain ⟨p,_,k⟩ := walk_sound G _ _ _ w
  have reach (v : V) : G.related.r a v := by
    obtain ⟨q,_,_⟩ := p.split_vertex (k.symm ▸ all v)
    exact q.reach
  exact fun u v => G.related.iseqv.trans (G.related.iseqv.symm (reach u)) (reach v)

theorem three_check [Fintype V] (s : G.Simple) (n : 4 ≤ G.order) (h : G.Connected)
    (d : V → V × List (E × V)) (k : ∀ x, neighborTest G x (d x)) : G.ThreeConnected := by
  apply UGraph.three_of_neighbors n h
  intro x
  obtain ⟨w,l,m,r,u⟩ := k x
  obtain ⟨p,b,t⟩ := walk_sound G _ _ _ w
  refine ⟨{v | v ∈ p.vertices},UGraph.robust_cycle p (by rw [t];exact m)
    (by rw [Chain.length,b,List.length_map];exact l),?_,?_⟩
  · change x ∉ p.vertices
    rw [t];exact r
  rintro v ⟨e,a⟩
  have z := u e (by rw [a];simp) v (by rw [a];simp)
  change v ∈ p.vertices
  rw [t]
  exact z.resolve_right fun eq => s.1 e (by rw [UGraph.Loop,a,eq];rfl)

end Xu.Rim
