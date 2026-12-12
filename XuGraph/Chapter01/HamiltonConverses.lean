import XuGraph.Chapter01.HamiltonFigures
import XuGraph.Chapter01.WalkExamples

namespace Xu.Hamilton
open UGraph

theorem black_universal (c : Fin 9) (hc : c ∈ black) (v : Fin 9) (ne : c ≠ v) :
    figure154.Adj c v := (asGraph_adj triangleJoin _ _).mpr ⟨ne,.inl hc⟩

theorem figure154_block : figure154.Block := by
  have h (v : Fin 9) : Relation.ReflTransGen figure154.Adj 0 v := by
    by_cases e : 0 = v
    · subst v;exact .refl
    exact .single (black_universal 0 (by simp [black]) v e)
  have c : figure154.Connected := fun x y =>
    (Relation.ReflTransGen.symmetric (fun _ _ => figure154.adj_symm) (h x)).trans (h y)
  refine ⟨c,fun x => ?_⟩
  obtain ⟨z,m,n⟩ : ∃ z, z ∈ black ∧ z ≠ x := by
    by_cases e : x = 0
    · subst x;exact ⟨1,by simp [black],by decide⟩
    exact ⟨0,by simp [black],Ne.symm e⟩
  have hz (u : {v // v ≠ x}) : (figure154.withoutVertex x).r ⟨z,n⟩ u := by
    by_cases e : (⟨z,n⟩ : {v // v ≠ x}) = u
    · subst u;exact .refl
    exact Relation.ReflTransGen.single (r := fun a b : {v // v ≠ x} => figure154.Adj a.val b.val)
      (black_universal z m u.val (fun eq => e (Subtype.ext eq)))
  exact (figure154.connected_after_iff c x ⟨z,n⟩).mpr fun u v =>
    (figure154.withoutVertex x).iseqv.trans ((figure154.withoutVertex x).iseqv.symm (hz u)) (hz v)

def twoWayPath : DGraph (Fin 3) (Fin 4) := ⟨inferInstance,![(0,1),(1,0),(1,2),(2,1)]⟩

theorem twoWayPath_counter : twoWayPath.Strong ∧ twoWayPath.NonHamiltonian := by
  have links (x : Fin 3) : twoWayPath.Reaches x 1 ∧ twoWayPath.Reaches 1 x := by
    fin_cases x
    · exact ⟨.single ⟨0,rfl⟩,.single ⟨1,rfl⟩⟩
    · exact ⟨.refl,.refl⟩
    exact ⟨.single ⟨3,rfl⟩,.single ⟨2,rfl⟩⟩
  refine ⟨fun x y => (links x).1.trans (links y).2,?_⟩
  rintro ⟨x,p,hp⟩
  let f : Fin 3 → Bool := fun i => decide (i = 1)
  have ok : ∀ e, f (twoWayPath.ends e).1 ≠ f (twoWayPath.ends e).2 := by decide +kernel
  have even := (Chain.parity_of_coloring (R := twoWayPath.step) f
    (fun e u v h => by have ne := ok e;rw [show twoWayPath.ends e = (u,v) from h] at ne;exact ne)
    p).mpr rfl
  rw [hp.length_eq,Fintype.card_fin] at even
  exact Nat.not_even_iff_odd.mpr (show Odd 3 from ⟨1,rfl⟩) even

theorem fourPath_counter : (pathGraph 3).EquallyBipartite ∧ (pathGraph 3).NonHamiltonian := by
  constructor
  · let f : Fin 4 → Bool := fun i => decide (i.val % 2 = 0)
    refine ⟨f,⟨?_,?_⟩,⟨Fintype.equivOfCardEq ?_⟩⟩
    · intro b
      cases b
      · exact ⟨1,rfl⟩
      exact ⟨0,rfl⟩
    · rintro x y ⟨i,h⟩
      have col : ∀ e : Fin 3, f e.castSucc ≠ f e.succ := by decide +kernel
      rcases Sym2.eq_iff.mp (show s(i.castSucc,i.succ) = s(x,y) from h) with
        ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact col i
      exact (col i).symm
    rw [Fintype.card_subtype,Fintype.card_subtype]
    decide +kernel
  rintro ⟨x,p,hp⟩
  have le : p.length ≤ Fintype.card (Fin 3) := List.Nodup.length_le_card hp.1.2.2
  rw [hp.length_eq,Fintype.card_fin,Fintype.card_fin] at le
  omega

end Xu.Hamilton
