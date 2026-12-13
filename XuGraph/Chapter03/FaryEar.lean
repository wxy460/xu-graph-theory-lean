import XuGraph.Chapter03.FaryBelt

namespace Xu.Fary
open Set UGraph
open scoped Classical

variable {V E : Type*} {G : UGraph V E} {r x a b : V} {l : List V}

structure Ear (G : UGraph V E) (r x a b : V) : Prop where
  rx : G.Adj r x
  ra : G.Adj r a
  rb : G.Adj r b
  xa : G.Adj x a
  xb : G.Adj x b
  ne : a ≠ b
  common : ∀ v, G.Adj r v → G.Adj x v → v = a ∨ v = b

theorem ends_form {l : List V} (n : 2 ≤ l.length) : ∃ a b p, l = a :: (p ++ [b]) := by
  cases l with
  | nil => simp at n
  | cons a q =>
    have t : q ≠ [] := by rintro rfl;simp at n
    exact ⟨a,_,_,congrArg (List.cons a) (List.dropLast_append_getLast t).symm⟩

theorem Belt.low [Fintype V] [Fintype E] (m : G.MaximalPlanar) (n : 4 ≤ G.order)
    (k : Belt G r l) :
    ∃ x ∈ l, l.head? ≠ some x ∧ l.getLast? ≠ some x ∧
      {v | G.Adj r v ∧ G.Adj x v}.ncard ≤ 2 := by
  let S := {v | G.Adj r v}
  have t : S.ncard = l.length := (neighbor_count m.1 r).trans (k.size m.1).symm
  have len : 3 ≤ l.length := by rw [k.size m.1];exact m.degree_three n _
  obtain ⟨a,b,p,rfl⟩ := ends_form (by omega : 2 ≤ l.length)
  have u : (a :: (p ++ [b])).head? = some a := rfl
  have v : (a :: (p ++ [b])).getLast? = some b := List.getLast?_eq_some_iff.mpr ⟨a :: p,rfl⟩
  rw [v,u]
  have ab := k.endEdge _ _ u v
  by_cases f : 4 ≤ S.ncard
  · obtain ⟨i,h,j,g,d,o,e,z⟩ := m.2.1.no_wagner.two_low m.1 (x := r)
      (fun q => distinct_adj m.1 q rfl) (S := S) (fun _ a => a) f
    have w := G.adj_symm ab
    by_cases y : i = a ∨ i = b
    · exact ⟨j,(k.mem _).mpr g,by grind,by grind,z⟩
    exact ⟨i,(k.mem _).mpr h,by grind,by grind,e⟩
  have ct : p.length = 1 := by simp only [List.length_cons,List.length_append,List.length_nil] at len t;omega
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp ct
  have y := k.nd
  simp at y
  have i := (k.mem x).mp (by simp)
  have sub : {v | G.Adj r v ∧ G.Adj x v} ⊆ S \ {x} :=
    fun _ h => ⟨h.1,(distinct_adj m.1 h.2).symm⟩
  refine ⟨x,by simp,by simp [y],by simp [Ne.symm y.2],(ncard_le_ncard sub).trans ?_⟩
  rw [ncard_diff_singleton_of_mem (show x ∈ S from i)]
  omega

theorem Belt.ear [Fintype V] [Fintype E] (m : G.MaximalPlanar) (n : 4 ≤ G.order)
    (k : Belt G r l) :
    ∃ x a b p h, l = (p ++ [a]) ++ x :: b :: h ∧ Ear G r x a b := by
  obtain ⟨x,i,t,u,c⟩ := k.low m n
  obtain ⟨p,q,rfl⟩ := List.append_of_mem i
  have h : p ≠ [] := by rintro rfl;exact t rfl
  have f : q ≠ [] := by rintro rfl; exact u (List.getLast?_eq_some_iff.mpr ⟨p,rfl⟩)
  obtain ⟨b,hq,rfl⟩ := List.exists_cons_of_ne_nil f
  obtain ⟨w,a,eq⟩ : ∃ w a, p = w ++ [a] := ⟨_,_,(List.dropLast_append_getLast h).symm⟩
  subst p
  have s := List.isChain_append.mp k.chain
  have ax := s.2.2 a (by simp) x rfl
  have xb := (List.isChain_cons_cons.mp s.2.1).1
  have ab := (List.nodup_append.mp k.nd).2.2 a (by simp) b (by simp)
  have ra := (k.mem a).mp (by simp)
  have rb := (k.mem b).mp (by simp)
  have u : ({a,b} : Set V) ⊆ {v | G.Adj r v ∧ G.Adj x v} := by
    rintro z (rfl|rfl)
    · exact ⟨ra,G.adj_symm ax⟩
    exact ⟨rb,xb⟩
  have j := eq_of_subset_of_ncard_le u (by rwa [ncard_pair ab])
  exact ⟨_,_,_,_,_,rfl,(k.mem _).mp i,ra,rb,G.adj_symm ax,xb,ab,
    fun v h a => show v ∈ ({_,_} : Set V) from j.symm ▸ (show v ∈ {v | G.Adj r v ∧ G.Adj x v} from ⟨h,a⟩)⟩

end Xu.Fary
