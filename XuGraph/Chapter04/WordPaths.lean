import XuGraph.Chapter04.WordRotation

namespace Xu.FreeWord
open Finset
variable {d n : ℕ} {h : 2 ≤ d} {x y : W h n}

theorem adjacent (ne : x ≠ y) (a : (D h n).Arc x y) :
    Chain.ShortInner (D h n).step x y (d-1) (n+2) := by
  let S := (univ.erase (x.val 0)).erase (y.val (Fin.last n))
  have size : d-1 ≤ S.card+1 := by
    have z : d-1-1 ≤ S.card := by
      convert (pred_card_le_card_erase (s := (univ.erase (x.val 0))) (a := y.val (Fin.last n))) using 1
      rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  choose g k l m f using fun u : ↥S => via_letter x y a ne u.val
    (mem_erase.mp (mem_erase.mp u.property).2).1 (mem_erase.mp u.property).1
  have apart (u v : ↥S) (b : u ≠ v) : (g u).InternallyDisjoint (g v) := by
    intro z i j
    rcases f u z i with t|t|q
    · exact .inl t
    · exact .inr t
    rcases f v z j with t|t|r
    · exact .inl t
    · exact .inr t
    exact (b (Subtype.ext (unique _ (q.symm.trans r)))).elim
  have inj : Function.Injective g := by
    intro u v t
    by_contra b
    obtain ⟨z,i,w,r⟩ := m u
    exact (apart u v b z i (t ▸ i)).elim w r
  obtain ⟨e,t⟩ := a
  let p : (D h n).DirectedWalk x y := .cons e t (.nil _)
  let L := (univ : Finset ↥S).toList
  have nd : L.Nodup := nodup_toList _
  have one : ∀ v, p.InternallyDisjoint (g v) := by
    intro v z i _
    simpa [p,Chain.vertices] using i
  have np : p ∉ L.map g := by
    intro a
    obtain ⟨u,_,r⟩ := List.mem_map.mp a
    obtain ⟨z,i,b,w⟩ := m u
    rw [r] at i
    simp [p,Chain.vertices,b,w] at i
  have paths : Chain.ShortInner (D h n).step x y (S.card+1) (n+2) := by
    refine ⟨p :: L.map g,by simp [L],⟨List.nodup_cons.mpr ⟨np,nd.map inj⟩,?_,?_⟩,?_⟩
    · refine List.pairwise_cons.mpr ⟨?_,List.pairwise_map.mpr (nd.imp (fun b => apart _ _ b))⟩
      intro q j
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp j
      exact one u
    · intro q j
      rcases List.mem_cons.mp j with rfl|j
      · simp [Chain.Simple,p,Chain.vertices,ne]
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp j
      exact k u
    intro q j
    rcases List.mem_cons.mp j with rfl|j
    · exact Nat.succ_le_succ (Nat.zero_le _)
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp j
    exact l u
  exact paths.mono size

theorem lift_shift {u v : W h n} (p : (D h n).DirectedWalk u v) (a b : W h (n+1))
    (i : (freeLetters d h).back a = u) (j : (freeLetters d h).front b = v) :
    ∃ q : (D h (n+1)).DirectedWalk a b, q.length = p.length + 1 ∧
      q.vertices = a :: (p.edges ++ [b]) := by
  induction p generalizing a with
  | nil =>
    obtain ⟨e,t⟩ := ((freeLetters d h).overlap a b).mpr (i.trans j.symm)
    exact ⟨.cons e t (.nil _),rfl,rfl⟩
  | @cons u v w e t p ih =>
    have z : (freeLetters d h).front e = u := congrArg Prod.fst t
    obtain ⟨g,o⟩ := ((freeLetters d h).overlap a e).mpr (i.trans z.symm)
    obtain ⟨q,r,k⟩ := ih e (congrArg Prod.snd t) j
    exact ⟨.cons g o q,congrArg Nat.succ r,congrArg (List.cons a) k⟩

theorem shift_path (a b : W h (n+1))
    (p : (D h n).DirectedWalk ((freeLetters d h).back a) ((freeLetters d h).front b)) :
    ∃ q : (D h (n+1)).DirectedWalk a b, q.Simple ∧ q.length ≤ p.length+1 ∧
      ∀ v ∈ q.vertices, v ≠ a → v ≠ b → v ∈ p.edges := by
  obtain ⟨r,l,e⟩ := lift_shift p a b rfl rfl
  obtain ⟨q,h,i,t⟩ := r.shorten
  refine ⟨q,h,t.trans l.le,fun v m u w => ?_⟩
  have a := i m
  simpa [e,u,w] using a

theorem nonadjacent {a b : W h (n+1)} (ne : a ≠ b) (z : ¬ (D h (n+1)).Arc a b)
    (r : Chain.ShortInner (D h n).step ((freeLetters d h).back a) ((freeLetters d h).front b)
      (d-1) (n+2)) : Chain.ShortInner (D h (n+1)).step a b (d-1) (n+1+2) := by
  obtain ⟨L,m,t,u⟩ := r
  choose g e l w using fun p => shift_path a b p
  have apart : (L.map g).Pairwise Chain.InternallyDisjoint := by
    apply List.pairwise_map.mpr
    apply (List.nodup_flatMap.mp ((D h n).family_edges t)).2.imp
    intro p q r v i j
    by_contra! no
    exact r (w p _ i no.1 no.2) (w q _ j no.1 no.2)
  refine ⟨_,(List.length_map g).trans m,⟨?_,apart,?_⟩,?_⟩
  · apply apart.imp
    rintro p _ i rfl
    obtain ⟨v,j,c,b⟩ := p.has_inner ne (fun e t => z ⟨e,t⟩)
    exact (i v j j).elim c b
  · intro q i
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp i
    exact e p
  intro q i
  obtain ⟨p,j,rfl⟩ := List.mem_map.mp i
  exact (l p).trans (Nat.succ_le_succ (u p j))

theorem routes (h : 2 ≤ d) (n : ℕ) (x y : W h n) (ne : x ≠ y) :
    Chain.ShortInner (D h n).step x y (d-1) (n+2) := by
  induction n with
  | zero => exact adjacent ne (((freeLetters d h).shift x y).mpr ⟨fun i => i.elim0,trivial⟩)
  | succ n ih =>
    by_cases a : (D h (n+1)).Arc x y
    · exact adjacent ne a
    exact nonadjacent ne a (ih _ _ (fun e => a (((freeLetters d h).overlap x y).mpr e)))

end Xu.FreeWord
