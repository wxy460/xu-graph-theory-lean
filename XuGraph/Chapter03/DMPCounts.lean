import XuGraph.Chapter03.DMPRun
import XuGraph.Chapter02.PrimCost

namespace Xu.DMP
variable {s t : Stage} {p r : Route} {i : ℕ} {g : List Edge}

theorem without {a b : List Edge} (d : a.Nodup) (k : a ⊆ b) :
    (b.filter (fun e => !a.contains e)).length + a.length ≤ b.length := by
  have u : a ⊆ b.filter a.contains := fun e m =>
    List.mem_filter.mpr ⟨k m,List.contains_iff_mem.mpr m⟩
  have l := (d.subperm u).length_le
  have h := List.length_eq_countP_add_countP (l := b) a.contains
  have e : (fun x => decide ¬a.contains x = true) = (fun x => !a.contains x) := by
    funext x
    cases a.contains x <;> rfl
  rw [e,List.countP_eq_length_filter,List.countP_eq_length_filter] at h
  omega

theorem split_size (r p : Route) :
    (cut r p).1.length + (cut r p).2.length = r.length + 2 * (p.length - 1) := by
  let h := fun v => v != p.headD 0
  let a := r.dropWhile h ++ r.takeWhile h
  let k := fun v => v != p.getLastD 0
  have l : a.length = r.length := by
    rw [show a = _ from rfl,List.length_append,add_comm,← List.length_append,
      List.takeWhile_append_dropWhile]
  have e : (a.takeWhile k).length + (a.dropWhile k).length = r.length := by
    rw [← List.length_append,List.takeWhile_append_dropWhile,l]
  change (a.takeWhile k ++ p.reverse.dropLast).length +
    (p.dropLast ++ a.dropWhile k).length = _
  simp only [List.length_append,List.length_dropLast,List.length_reverse]
  omega

theorem remove_face (fs : List Route) (k : ℕ) :
    (fs.eraseIdx k).flatten.length + (fs[k]?.getD []).length = fs.flatten.length := by
  induction fs generalizing k with
  | nil => simp
  | cons a l ih =>
    cases k with
    | zero => simp [add_comm]
    | succ k => simpa [add_assoc] using congrArg (a.length + ·) (ih k)

def Stage.volume (s : Stage) := s.faces.flatten.length + 2*s.left.length

theorem initial_volume (a : start g r = some s) :
    s.volume ≤ 2 * g.length ∧ s.faces.length = 2 := by
  simp only [start] at a
  split at a
  · rename_i h
    cases a
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem] at h
    obtain ⟨⟨⟨⟨⟨l,_⟩,d⟩,_⟩,_⟩,w⟩ := h
    have q := without d (fun _ m => w _ m)
    have n : (border r).length = r.length := by
      simp only [border,chain,List.length_zipWith,List.length_tail,List.length_append,List.length_take]
      omega
    rw [List.length_map,n] at q
    refine ⟨?_,rfl⟩
    simp only [Stage.volume,List.flatten_cons,List.flatten_nil,List.length_append,
      List.length_reverse,List.length_nil]
    omega
  contradiction

theorem volume_le (h : s.permit p i) : (s.insert p i).volume ≤ s.volume := by
  obtain ⟨_,_,b,j,_,_,_,_,g⟩ := permitted h
  have k : chain p ⊆ s.left := by
    obtain ⟨v,m,rfl⟩ := List.mem_map.mp j
    exact fun e t => (cover _ _ _).mp ⟨v,m,g _ t⟩
  simp only [Stage.permit,Bool.and_eq_true,decide_eq_true_eq] at h
  have a := without h.1.1.1.1.2 k
  have b := remove_face s.faces i
  have c := split_size (s.faces[i]?.getD []) p
  have u : (chain p).length = p.length - 1 := by
    rw [chain,List.length_zipWith,List.length_tail];omega
  rw [u] at a
  simp only [Stage.volume,Stage.insert,List.flatten_cons,List.length_append]
  omega

theorem run_volume {q : List Move} (h : s.run q = some t) :
    t.volume ≤ s.volume ∧ q.length + t.left.length ≤ s.left.length := by
  induction q generalizing s with
  | nil => simp [Stage.run] at h;subst t;simp
  | cons m q ih =>
    obtain ⟨a,i⟩ := m
    rw [Stage.run] at h
    split at h
    · rename_i k
      obtain ⟨u,w⟩ := ih h
      refine ⟨u.trans (volume_le k),?_⟩
      have := decreases k
      rw [List.length_cons]
      omega
    contradiction

end Xu.DMP
