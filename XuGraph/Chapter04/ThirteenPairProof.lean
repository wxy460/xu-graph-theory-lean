import XuGraph.Chapter04.ThirteenKeys
import XuGraph.Chapter04.ThirteenModels

namespace Xu.Tiling.Thirteen
open Template LevelSearch

def packet (l : List Bands) (choices : List (Fin 217)) :=
  l.all fun a => l.all fun b => !compatible a b ||
    choices.any fun i => motions.any fun f => (examples i).covers f a b

theorem packet_combine {l : List Bands} {choices : List (Fin 217)} (h : packet l choices) :
    combine examples l l := by
  simp only [packet,combine,List.all_eq_true,Bool.or_eq_true,List.any_eq_true] at h ⊢
  intro a ha b hb
  rcases h a ha b hb with s|⟨i,_,p⟩
  · exact .inl s
  · exact .inr ⟨i,List.mem_finRange _,p⟩

def joined (l : List (List Bands)) := ∀ z ∈ l, combine examples z z

def relationCount (l : List (List Bands)) := (l.map fun a => joinCount a a).sum

def participating (l : List (List Bands)) := (l.map fun a => usedCount a a).sum

def Census (l : List (List Bands)) (p q r : ℕ) :=
  joined l ∧ l.flatten.length = p ∧ relationCount l = q ∧ participating l = r

theorem thenCons {l : List (List Bands)} {a : List Bands} {ch : List (Fin 217)}
    {p q r u v w : ℕ}
    (h : packet a ch ∧ a.length = p ∧ joinCount a a = q ∧ usedCount a a = r)
    (s : Census l u v w) : Census (a::l) (p+u) (q+v) (r+w) := by
  obtain ⟨g,t,e,b⟩ := h
  obtain ⟨f,c,d,k⟩ := s
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with h|h
    · subst x; exact packet_combine g
    · exact f x h
  · rw [List.flatten_cons,List.length_append,t,c]
  · rw [relationCount,List.map_cons,List.sum_cons,e,← d];rfl
  · rw [participating,List.map_cons,List.sum_cons,b,← k];rfl

theorem concatenate {l a : List (List Bands)} {p q r u v w : ℕ}
    (h : Census a p q r) (s : Census l u v w) : Census (a++l) (p+u) (q+v) (r+w) := by
  obtain ⟨g,t,e,b⟩ := h
  obtain ⟨f,c,d,k⟩ := s
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    exact (List.mem_append.mp hx).elim (g x) (f x)
  · rw [List.flatten_append,List.length_append,t,c]
  · rw [relationCount,List.map_append,List.sum_append,← e,← d];rfl
  · rw [participating,List.map_append,List.sum_append,← b,← k];rfl

theorem none_left : Census [] 0 0 0 := by
  exact ⟨by simp [joined],rfl,rfl,rfl⟩

end Xu.Tiling.Thirteen
