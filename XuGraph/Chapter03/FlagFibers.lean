import XuGraph.Chapter03.FlagPair

namespace Xu.UGraph.FlagPair
open Finset Equiv
open scoped Classical
noncomputable section
variable {V E F : Type*} {G : UGraph V E} {D : UGraph F E} {h k : ℕ}
  [Fintype V] [Fintype E] [Fintype F] (w : FlagPair G D h k)

omit [Fintype F] in
theorem end_size (G : UGraph V E) (l : ∀ i, ¬G.Loop i) (j : E) :
    (univ.filter (fun x => G.Inc j x)).card = 2 := by
  rw [← G.cuts_twice l j,occurrences]
  congr 1
  ext v
  simp [inc_cut_iff l]

def Agree (n : Fin 3) (a b : Flag G D) : Prop :=
  match n with
  | 0 => b.i = a.i ∧ b.u = a.u
  | 1 => b.v = a.v ∧ b.u = a.u
  | 2 => b.i = a.i ∧ b.v = a.v

omit [Fintype E] [Fintype V] [Fintype F] in
theorem agree_rev (a b : Flag G D) (n : Fin 3) (t : Agree n a b) : Agree n b a := by
  fin_cases n <;> exact ⟨t.1.symm,t.2.symm⟩

include w

theorem ends (j : E) (u : F) (g : D.Inc j u) :
    (univ.filter (fun b : Flag G D => b.i = j ∧ b.u = u)).card = 2 := by
  rw [← end_size G w.noLoop j]
  apply card_bij (fun a _ => a.v)
  · intro b m
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2.1 ▸ b.left⟩
  · intro a m b n l
    exact Flag.ext l ((mem_filter.mp m).2.1.trans (mem_filter.mp n).2.1.symm)
      ((mem_filter.mp m).2.2.trans (mem_filter.mp n).2.2.symm)
  exact fun v l => ⟨⟨v,j,u,(mem_filter.mp l).2,g⟩,mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩,rfl⟩

theorem sides (j : E) (x : V) (g : G.Inc j x) :
    (univ.filter (fun b : Flag G D => b.i = j ∧ b.v = x)).card = 2 := by
  rw [← end_size D w.noLoop' j]
  apply card_bij (fun a _ => a.u)
  · intro b m
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2.1 ▸ b.right⟩
  · intro a m b n l
    exact Flag.ext ((mem_filter.mp m).2.2.trans (mem_filter.mp n).2.2.symm)
      ((mem_filter.mp m).2.1.trans (mem_filter.mp n).2.1.symm) l
  exact fun u l => ⟨⟨x,j,u,g,(mem_filter.mp l).2⟩,mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩,rfl⟩

theorem two (a : Flag G D) (n : Fin 3) : (univ.filter (Agree n a)).card = 2 := by
  fin_cases n
  · rw [← w.ends _ _ a.right]
    congr 1;ext b;rw [mem_filter,mem_filter];rfl
  · have f := (inc_cut_iff w.noLoop').mpr a.right
    rw [← pair_cycle_at w.noLoop (w.face a.u).1 f a.left]
    apply card_bij (fun b _ => b.i)
    · intro b m
      obtain ⟨l,r⟩ : b.v = a.v ∧ b.u = a.u := (mem_filter.mp m).2
      exact mem_filter.mpr ⟨(inc_cut_iff w.noLoop').mpr (r ▸ b.right),l ▸ b.left⟩
    · intro b m c n l
      obtain ⟨i,j⟩ : b.v = a.v ∧ b.u = a.u := (mem_filter.mp m).2
      obtain ⟨p,q⟩ : c.v = a.v ∧ c.u = a.u := (mem_filter.mp n).2
      exact Flag.ext (i.trans p.symm) l (j.trans q.symm)
    intro j t
    obtain ⟨l,r⟩ := mem_filter.mp t
    exact ⟨⟨a.v,j,a.u,r,(inc_cut_iff w.noLoop').mp l⟩,mem_filter.mpr
      ⟨mem_univ _,show _ ∧ _ from ⟨rfl,rfl⟩⟩,rfl⟩
  rw [← w.sides _ _ a.left]
  congr 1;ext b;rw [mem_filter,mem_filter];rfl

theorem around_face (u : F) :
    (univ.filter (fun b : Flag G D => b.u = u)).card = 2*h := by
  rw [card_eq_sum_card_fiberwise (f := Flag.i) (t := D.vertexCuts u) (by
    intro b m
    exact (inc_cut_iff w.noLoop').mpr ((mem_filter.mp m).2 ▸ b.right))]
  calc
    _ = ∑ _ ∈ D.vertexCuts u, 2 := sum_congr rfl fun j m => by
      rw [← w.ends j u ((inc_cut_iff w.noLoop').mp m)]
      congr 1
      ext
      simp [and_comm]
    _ = _ := by simp [(w.face u).2,mul_comm]

theorem around_vertex (v : V) :
    (univ.filter (fun b : Flag G D => b.v = v)).card = 2*k := by
  rw [← w.rev.around_face v]
  exact card_bij' (fun a _ => a.rev) (fun a _ => a.rev)
    (fun _ m => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩)
    (fun _ m => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩) (fun _ _ => rfl) (fun _ _ => rfl)

theorem around_edge (j : E) :
    (univ.filter (fun b : Flag G D => b.i = j)).card = 4 := by
  rw [card_eq_sum_card_fiberwise (f := Flag.u) (t := univ.filter (fun u => D.Inc j u)) (by
    intro b m
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2 ▸ b.right⟩)]
  calc
    _ = ∑ _ ∈ univ.filter (fun u => D.Inc j u), 2 := sum_congr rfl fun u m => by
      rw [← w.ends j u (mem_filter.mp m).2]
      congr 1
      ext
      simp
    _ = 4 := by rw [sum_const,end_size D w.noLoop'];rfl

theorem flags : Fintype.card (Flag G D) = 4 * G.size := by
  rw [← card_univ,card_eq_sum_card_fiberwise (f := Flag.i) (t := univ) (by simp)]
  simp only [w.around_edge,sum_const,card_univ,smul_eq_mul,size,mul_comm]

end
end Xu.UGraph.FlagPair
