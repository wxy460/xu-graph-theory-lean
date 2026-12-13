import XuGraph.Chapter03.FaryEar

namespace Xu.Fary
open Set UGraph
open scoped Classical

variable {V E : Type*} {G : UGraph V E} {r x a b : V} {p q l : List V}

theorem Belt.turn (k : Belt G x (p ++ r :: q)) : Belt G x (r :: (q ++ p)) := by
  obtain ⟨u,v,w⟩ := List.isChain_append.mp k.chain
  obtain ⟨g,t⟩ := List.isChain_cons.mp v
  refine ⟨?_,?_,List.isChain_cons.mpr ⟨?_,List.isChain_append.mpr ⟨t,u,?_⟩⟩,?_⟩
  · simpa using List.nodup_append_comm.mp k.nd
  · intro z
    rw [← k.mem]
    simp only [List.mem_cons,List.mem_append];tauto
  · intro z h
    rw [List.head?_append] at h
    cases i : q.head? with
    | some y => exact g _ (by simpa [i] using h)
    | none =>
      have o : q = [] := List.head?_eq_none_iff.mp i
      have y : p.head? = some z := by simpa [i] using h
      exact k.endEdge _ _ (by simp [y]) (by simp [o])
  · intro y i z j
    change q.getLast? = some y at i
    change p.head? = some z at j
    exact k.endEdge _ _ (by simp [j]) (by simp [List.getLast?_cons,i])
  intro z y i j
  obtain rfl : r = z := Option.some.inj i
  cases m : p.getLast? with
  | some a =>
    have b : y = a := by simpa [List.getLast?_cons,List.getLast?_append,m,eq_comm] using j
    subst y
    exact w a m _ rfl
  | none =>
    have o : p = [] := List.getLast?_eq_none_iff.mp m
    subst p
    exact k.endEdge _ _ rfl (by simpa using j)

theorem Ear.path [Fintype V] [Fintype E] (d : Ear G r x a b)
    (m : G.MaximalPlanar) (n : 4 ≤ G.order) :
    ∃ p, (a :: (p ++ [b])).Nodup ∧ (a :: (p ++ [b])).IsChain G.Adj ∧
      ∀ v, v ∈ a :: (p ++ [b]) ↔ v ≠ r ∧ G.Adj x v := by
  obtain ⟨l,j⟩ := get_belt m n x
  obtain ⟨h,q,rfl⟩ := List.append_of_mem ((j.mem r).mpr (G.adj_symm d.rx))
  have k := j.turn
  have len : 3 ≤ (r :: (q ++ h)).length := by rw [k.size m.1];exact m.degree_three n _
  obtain ⟨c,e,p,s⟩ := ends_form (by rw [List.length_cons] at len;omega : 2 ≤ (q ++ h).length)
  rw [s] at k len
  obtain ⟨u,nd⟩ := List.nodup_cons.mp k.nd
  have mem (v : V) : v ∈ c :: (p ++ [e]) ↔ v ≠ r ∧ G.Adj x v := by
    rw [← k.mem,List.mem_cons];grind
  obtain ⟨rc,chain⟩ := List.isChain_cons_cons.mp k.chain
  have er := k.endEdge _ e rfl (List.getLast?_eq_some_iff.mpr ⟨r :: c :: p,rfl⟩)
  have f := d.common c rc ((mem c).mp (by simp)).2
  have g := d.common e (G.adj_symm er) ((mem e).mp (by simp)).2
  have ne : c ≠ e := by have z := (List.nodup_cons.mp nd).1; simp at z;exact z.2
  have both : c = a ∧ e = b ∨ c = b ∧ e = a := by grind
  rcases both with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,nd,chain,mem⟩
  have t : (c :: (p ++ [e])).reverse = e :: (p.reverse ++ [c]) := by simp
  refine ⟨p.reverse,?_,?_,?_⟩
  · rw [← t,List.nodup_reverse];exact nd
  · rw [← t,List.isChain_reverse];exact chain.imp (fun _ _ a => G.adj_symm a)
  intro v
  rw [← t,List.mem_reverse,mem]

end Xu.Fary
