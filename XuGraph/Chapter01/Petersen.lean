import XuGraph.Chapter01.Examples
import XuGraph.Chapter01.Isomorphisms

namespace Xu.Petersen

structure View where
  edges : Fin 15 → Fin 10 × Fin 10
  vertex : Fin 10 → Bool × Fin 5
  edge : Fin 15 → Fin 3 × Fin 5

def views : Fin 8 → View :=
  ![⟨![(0, 2), (0, 3), (0, 4), (1, 3), (1, 5), (1, 8), (2, 5), (2, 6), (3, 7), (4, 8), (4, 9), (5, 9), (6, 7), (6, 8), (7, 9)],
   ![(false, 0), (false, 3), (false, 1), (false, 4), (true, 0), (false, 2), (true, 1), (true, 4), (true, 3), (true, 2)],
   ![(0, 0), (0, 4), (2, 0), (0, 3), (0, 2), (2, 3), (0, 1), (2, 1), (2, 4), (1, 3), (1, 0), (2, 2), (1, 4), (1, 1), (1, 2)]⟩,
   ⟨![(0, 1), (0, 8), (0, 9), (1, 2), (1, 5), (2, 3), (2, 7), (3, 4), (3, 9), (4, 5), (4, 8), (5, 6), (6, 7), (6, 9), (7, 8)],
   ![(false, 0), (false, 1), (false, 2), (false, 3), (true, 3), (true, 1), (true, 4), (true, 2), (true, 0), (false, 4)],
   ![(0, 0), (2, 0), (0, 4), (0, 1), (2, 1), (0, 2), (2, 2), (2, 3), (0, 3), (1, 1), (1, 3), (1, 4), (1, 2), (2, 4), (1, 0)]⟩,
   ⟨![(0, 1), (0, 4), (0, 5), (1, 2), (1, 6), (2, 3), (2, 7), (3, 4), (3, 8), (4, 9), (5, 7), (5, 8), (6, 8), (6, 9), (7, 9)],
   ![(false, 0), (false, 1), (false, 2), (false, 3), (false, 4), (true, 0), (true, 1), (true, 2), (true, 3), (true, 4)],
   ![(0, 0), (0, 4), (2, 0), (0, 1), (2, 1), (0, 2), (2, 2), (0, 3), (2, 3), (2, 4), (1, 0), (1, 3), (1, 1), (1, 4), (1, 2)]⟩,
   ⟨![(0, 1), (0, 4), (0, 5), (1, 2), (1, 6), (2, 3), (2, 7), (3, 4), (3, 8), (4, 9), (5, 7), (5, 8), (6, 8), (6, 9), (7, 9)],
   ![(false, 0), (false, 1), (false, 2), (false, 3), (false, 4), (true, 0), (true, 1), (true, 2), (true, 3), (true, 4)],
   ![(0, 0), (0, 4), (2, 0), (0, 1), (2, 1), (0, 2), (2, 2), (0, 3), (2, 3), (2, 4), (1, 0), (1, 3), (1, 1), (1, 4), (1, 2)]⟩,
   ⟨![(0, 1), (0, 8), (0, 9), (1, 2), (1, 5), (2, 3), (2, 7), (3, 4), (3, 9), (4, 5), (4, 8), (5, 6), (6, 7), (6, 9), (7, 8)],
   ![(false, 0), (false, 1), (false, 2), (false, 3), (true, 3), (true, 1), (true, 4), (true, 2), (true, 0), (false, 4)],
   ![(0, 0), (2, 0), (0, 4), (0, 1), (2, 1), (0, 2), (2, 2), (2, 3), (0, 3), (1, 1), (1, 3), (1, 4), (1, 2), (2, 4), (1, 0)]⟩,
   ⟨![(0, 1), (0, 2), (0, 3), (1, 5), (1, 8), (2, 6), (2, 7), (3, 4), (3, 9), (4, 5), (4, 6), (5, 7), (6, 8), (7, 9), (8, 9)],
   ![(false, 0), (false, 1), (true, 0), (false, 4), (false, 3), (false, 2), (true, 3), (true, 2), (true, 1), (true, 4)],
   ![(0, 0), (2, 0), (0, 4), (0, 1), (2, 1), (1, 3), (1, 0), (0, 3), (2, 4), (0, 2), (2, 3), (2, 2), (1, 1), (1, 2), (1, 4)]⟩,
   ⟨![(0, 1), (0, 2), (0, 3), (1, 4), (1, 8), (2, 6), (2, 7), (3, 5), (3, 9), (4, 5), (4, 6), (5, 7), (6, 9), (7, 8), (8, 9)],
   ![(false, 0), (false, 1), (true, 0), (false, 4), (false, 2), (false, 3), (true, 2), (true, 3), (true, 1), (true, 4)],
   ![(0, 0), (2, 0), (0, 4), (0, 1), (2, 1), (1, 0), (1, 3), (0, 3), (2, 4), (0, 2), (2, 2), (2, 3), (1, 2), (1, 1), (1, 4)]⟩,
   ⟨![(0, 4), (0, 5), (0, 6), (1, 3), (1, 6), (1, 9), (2, 6), (2, 7), (2, 8), (3, 5), (3, 8), (4, 8), (4, 9), (5, 7), (7, 9)],
   ![(false, 0), (true, 4), (false, 3), (true, 2), (false, 1), (true, 0), (false, 4), (true, 3), (false, 2), (true, 1)],
   ![(0, 0), (2, 0), (0, 4), (1, 2), (2, 4), (1, 4), (0, 3), (2, 3), (0, 2), (1, 0), (2, 2), (0, 1), (2, 1), (1, 3), (1, 1)]⟩]

def View.graph (v : View) : UGraph (Fin 10) (Fin 15) :=
  ⟨inferInstance, fun e => s((v.edges e).1, (v.edges e).2)⟩

def View.Valid (v : View) : Prop :=
  (∀ x y, v.vertex x = v.vertex y → x = y) ∧
  (∀ a b, v.edge a = v.edge b → a = b) ∧
  ∀ a, petersen.ends (v.edge a) = s(v.vertex (v.edges a).1, v.vertex (v.edges a).2)

instance (v : View) : Decidable v.Valid := by unfold View.Valid; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem check_views : ∀ i, (views i).Valid := by decide +kernel

theorem view_isomorphic (v : View) (h : v.Valid) : v.graph.Isomorphic petersen := by
  have iv : Function.Bijective v.vertex := by
    apply (Fintype.bijective_iff_injective_and_card v.vertex).mpr
    exact ⟨fun _ _ => h.1 _ _, by simp⟩
  have ie : Function.Bijective v.edge := by
    apply (Fintype.bijective_iff_injective_and_card v.edge).mpr
    exact ⟨fun _ _ => h.2.1 _ _, by simp⟩
  exact ⟨⟨Equiv.ofBijective _ iv, Equiv.ofBijective _ ie, h.2.2⟩⟩

theorem eight_views (i : Fin 8) : (views i).graph.Isomorphic petersen :=
  view_isomorphic _ (check_views i)

end Xu.Petersen
