import XuGraph.Chapter01.ProductDistance

namespace Xu
universe u

structure GraphFactor (G : Type u → Type u → Type u) where
  V : Type u
  E : Type u
  [vertices : Fintype V]
  graph : G V E

attribute [instance] GraphFactor.vertices

namespace GraphFactor

def directed (X Y : GraphFactor DGraph) : GraphFactor DGraph where
  V := X.V × Y.V
  E := ProductEdges X.V Y.V X.E Y.E
  graph := X.graph.cartesian Y.graph

def undirected (X Y : GraphFactor UGraph) : GraphFactor UGraph where
  V := X.V × Y.V
  E := ProductEdges X.V Y.V X.E Y.E
  graph := X.graph.cartesian Y.graph

theorem fold_diameter {α : Type*} (prod : α → α → α) (d : α → ℕ∞)
    (h : ∀ x y, d (prod x y) = d x + d y) (x : α) (xs : List α) :
    d (xs.foldl prod x) = ((x :: xs).map d).sum := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih => simp only [List.foldl_cons,ih,h,List.map_cons,List.sum_cons,add_assoc]

theorem directed_diameter (x : GraphFactor DGraph) (xs : List (GraphFactor DGraph)) :
    (xs.foldl directed x).graph.diameter =
    ((x :: xs).map fun z => z.graph.diameter).sum :=
  fold_diameter directed (fun z => z.graph.diameter)
    (fun a b => a.graph.cartesian_diameter b.graph) x xs

theorem undirected_diameter (x : GraphFactor UGraph) (xs : List (GraphFactor UGraph)) :
    (xs.foldl undirected x).graph.diameter =
    ((x :: xs).map fun z => z.graph.diameter).sum :=
  fold_diameter undirected (fun z => z.graph.diameter)
    (fun a b => a.graph.cartesian_diameter b.graph) x xs

end GraphFactor
end Xu
