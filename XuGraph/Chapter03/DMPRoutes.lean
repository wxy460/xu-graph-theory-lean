import XuGraph.Chapter03.DMPFork

namespace Xu.DMP
open Set List
variable {a b x y z v : ℕ} {r s t l p h : Route} {e : Edge}

def Inc (e : Edge) (v : ℕ) := v = e.1 ∨ v = e.2
def links (p : Route) : Set Edge := {e | e ∈ chain p}
def rim (r : Route) : Set Edge := {e | e ∈ border r}

theorem edge_symm (x y : ℕ) : edge x y = edge y x := by simp [edge,min_comm,max_comm]
@[simp] theorem inc_edge : Inc (edge x y) v ↔ v = x ∨ v = y := by
  simp [Inc,edge];omega

theorem chain_cons : chain (x :: y :: p) = edge x y :: chain (y :: p) := rfl
theorem chain_arc : chain (arc x (l ++ y :: p) z) =
    chain (arc x l y) ++ chain (arc y p z) := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    change edge x a :: chain (arc a (l ++ y :: p) z) =
      (edge x a :: chain (arc a l y)) ++ _
    rw [ih];rfl

theorem chain_rev (x y : ℕ) (p : Route) :
    chain (arc y p.reverse x) = (chain (arc x p y)).reverse := by
  induction p generalizing x with
  | nil => exact congrArg (fun e => [e]) (edge_symm y x)
  | cons a p ih =>
    rw [List.reverse_cons,show [a] = a :: ([] : Route) from rfl,chain_arc,ih]
    change _ ++ [edge a x] = (edge x a :: chain (arc a p y)).reverse
    rw [List.reverse_cons,edge_symm a x]

@[simp] theorem links_rev : links (arc y p.reverse x) = links (arc x p y) := by
  ext;simp [links,chain_rev]

theorem chain_in {p : Route} (u : e ∈ links p) (m : Inc e v) : v ∈ p := by
  match p with
  | [] | [_] => simp [links,chain] at u
  | x :: y :: l =>
    rcases List.mem_cons.mp (show e ∈ edge x y :: chain (y :: l) from u) with rfl|h
    · simp only [inc_edge] at m
      simp;tauto
    exact List.mem_cons_of_mem _ (chain_in (p := y :: l) h m)

theorem chain_nodup {p : Route} (u : p.Nodup) : (chain p).Nodup := by
  match p with
  | [] | [_] => simp [chain]
  | x :: y :: l =>
    rw [chain_cons,List.nodup_cons]
    exact ⟨fun m => (List.nodup_cons.mp u).1
      (chain_in (e := edge x y) (v := x) (p := y :: l) m (by simp)),
      chain_nodup (List.nodup_cons.mp u).2⟩

theorem border_round : border (round x l y h) =
    chain (arc x l y) ++ chain (arc y h x) := by
  change chain (arc x (l ++ y :: h) x) = _
  exact chain_arc

theorem rim_round : rim (round x l y h) = links (arc x l y) ∪ links (arc y h x) := by
  ext;simp [rim,links,border_round]

theorem border_swap (p q : Route) : (border (p ++ q)).Perm (border (q ++ p)) := by
  match p,q with
  | [],_ | _,[] => simp
  | x :: l,y :: h =>
    change (border (round x l y h)).Perm (border (round y h x l))
    rw [border_round,border_round]
    exact List.perm_append_comm

theorem border_rot (d : r ~r s) : (border r).Perm (border s) := by
  obtain ⟨i,m,rfl⟩ := List.isRotated_iff_mod.mp d
  rw [List.rotate_eq_drop_append_take m]
  simpa using border_swap (r.take i) (r.drop i)

theorem rim_rot (d : r ~r s) : rim r = rim s :=
  Set.ext fun _ => (border_rot d).mem_iff

theorem border_reverse (r : Route) : (border r.reverse).Perm (border r) := by
  match r with
  | [] => simp
  | x :: l =>
    rw [List.reverse_cons]
    apply (border_rot (List.isRotated_concat x l.reverse)).trans
    change (chain (arc x l.reverse x)).Perm (chain (arc x l x))
    rw [chain_rev];exact List.reverse_perm _

theorem rim_reverse : rim r.reverse = rim r := Set.ext fun _ => (border_reverse r).mem_iff

theorem rim_in (u : e ∈ rim r) (m : Inc e v) : v ∈ r := by
  rcases List.mem_append.mp (chain_in (e := e) (p := r ++ r.take 1) u m) with i|i
  · exact i
  exact List.mem_of_mem_take i

theorem split_at (i : x ∈ r) :
    ∃ l h, r = l ++ x :: h ∧ r.takeWhile (· != x) = l ∧ r.dropWhile (· != x) = x :: h := by
  induction r with
  | nil => contradiction
  | cons a r ih =>
    by_cases k : a = x
    · subst a;exact ⟨[],r,by simp⟩
    obtain ⟨l,h,u,v,w⟩ := ih ((List.mem_cons.mp i).resolve_left (Ne.symm k))
    exact ⟨a :: l,h,by rw [List.cons_append,← u],by simp [k,v],by simp [k,w]⟩

theorem cut_arc (p : Route) (i : x ∈ r) (j : y ∈ r) (k : x ≠ y) :
    ∃ l h, r ~r round x l y h ∧ cut r (arc x p y) =
      (round x l y p.reverse,round x p y h) := by
  obtain ⟨v,w,u,d,f⟩ := split_at i
  have m : y ∈ w ++ v := by rw [u] at j;simp at j; simp; tauto
  obtain ⟨l,h,g,b,c⟩ := split_at m
  refine ⟨l,h,?_,?_⟩
  · rw [u]
    have a := List.isRotated_append (l := v) (l' := x :: w)
    rw [List.cons_append,g] at a
    exact a
  unfold cut
  rw [arc.rev]
  simp only [arc,List.headD_cons,List.getLastD_cons,List.getLastD_concat,d,f,List.cons_append,
    List.dropLast_cons_of_ne_nil (by simp : p ++ [y] ≠ []),List.dropLast_cons_of_ne_nil (by simp : p.reverse ++ [x] ≠ []),List.dropLast_concat]
  simp [k,b,c,round]

theorem round_exists (i : x ∈ r) (j : y ∈ r) (k : x ≠ y) :
    ∃ l h, r ~r round x l y h := by
  obtain ⟨l,h,u,_⟩ := cut_arc [] i j k
  exact ⟨l,h,u⟩

end Xu.DMP
