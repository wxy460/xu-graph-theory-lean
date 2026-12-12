import XuGraph.Chapter01.Extrema
import XuGraph.Chapter01.Operations
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

namespace Xu.UGraph
open Finset
variable {V E : Type*} {k : ℕ} (G : UGraph V E)

def mono (c : V → Fin k) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun u v => if c u = c v then 1 else 0, fun u v => by simp [eq_comm]⟩

def crossGraph (c : V → Fin k) : UGraph V {e : E // mono c (G.ends e) = 0} :=
  ⟨G.vertices, fun e => G.ends e⟩

theorem cross_adj (c : V → Fin k) (x y : V) :
    (G.crossGraph c).Adj x y ↔ G.Adj x y ∧ c x ≠ c y := by
  constructor
  · rintro ⟨⟨e,he⟩,h⟩
    change G.ends e = s(x,y) at h
    rw [h] at he
    exact ⟨⟨e,h⟩, by simpa [mono] using he⟩
  · rintro ⟨⟨e,h⟩,hne⟩
    exact ⟨⟨e,by simp [h,mono,hne]⟩, h⟩

variable [Fintype E]

def loss (c : V → Fin k) := ∑ e, mono c (G.ends e)

variable [DecidableEq V]

def localLoss (c : V → Fin k) (x : V) :=
  ∑ e, multiplicity x (G.ends e) * mono c (G.ends e)

theorem cross_degree (c : V → Fin k) (x : V) :
    (G.crossGraph c).degree x + G.localLoss c x = G.degree x := by
  let P (e : E) := mono c (G.ends e) = 0
  let f (e : E) := multiplicity x (G.ends e)
  have keep : (G.crossGraph c).degree x = ∑ e with P e, f e :=
    (sum_subtype _ (fun e => show e ∈ univ.filter P ↔ P e by simp) f).symm
  rw [keep, sum_filter, localLoss, degree, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  dsimp [P, f]
  induction G.ends e using Sym2.inductionOn with
  | _ a b => by_cases eq : c a = c b <;> simp [mono, eq]

theorem update_loss (c : V → Fin k) (x : V) (i : Fin k) (h : ∀ e, ¬G.Loop e) :
    G.loss (Function.update c x i) + G.localLoss c x =
    G.loss c + G.localLoss (Function.update c x i) x := by
  unfold loss localLoss
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  have ne := h e
  unfold Loop at ne
  generalize G.ends e = p at ne ⊢
  induction p using Sym2.inductionOn with
  | _ a b =>
    change a ≠ b at ne
    by_cases ha : a = x
    · subst a; simp [multiplicity, Ne.symm ne, add_comm]
    by_cases hb : b = x
    · subst b; simp [multiplicity, ne, add_comm]
    simp [multiplicity, ha, hb, mono, Function.update_of_ne]

theorem sum_local_loss (c : V → Fin k) (x : V) (h : ∀ e, ¬G.Loop e) :
    ∑ i, G.localLoss (Function.update c x i) x = G.degree x := by
  unfold localLoss degree
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  have ne := h e
  unfold Loop at ne
  generalize G.ends e = p at ne ⊢
  induction p using Sym2.inductionOn with
  | _ a b =>
    change a ≠ b at ne
    by_cases ha : a = x
    · subst a; simp [multiplicity, Ne.symm ne, mono, Function.update_of_ne]
    by_cases hb : b = x
    · subst b; simp [multiplicity, ne, mono, Function.update_of_ne]
    simp [multiplicity, ha, hb]

theorem local_bound (c : V → Fin k) (h : ∀ e, ¬G.Loop e)
    (opt : ∀ d : V → Fin k, G.loss c ≤ G.loss d) (x : V) :
    (k-1) * G.degree x ≤ k * (G.crossGraph c).degree x := by
  have best (i : Fin k) (_ : i ∈ univ) :
      G.localLoss c x ≤ G.localLoss (Function.update c x i) x := by
    have := G.update_loss c x i h
    have := opt (Function.update c x i)
    omega
  have bound := card_nsmul_le_sum _ _ _ best
  rw [G.sum_local_loss c x h, card_univ, Fintype.card_fin, smul_eq_mul] at bound
  rw [Nat.sub_mul, one_mul]
  have eq := congrArg (k * ·) (G.cross_degree c x)
  simp only [mul_add] at eq
  omega

variable [Fintype V]

theorem loss_minimizer (hk : 0 < k) (hn : k ≤ Fintype.card V) (h : ∀ e, ¬G.Loop e) :
    ∃ c : V → Fin k, Function.Surjective c ∧ ∀ d : V → Fin k, G.loss c ≤ G.loss d := by
  classical
  letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨b,_,hb⟩ := univ.exists_min_image (fun d : V → Fin k => G.loss d) univ_nonempty
  let best := univ.filter (fun d : V → Fin k => G.loss d = G.loss b)
  have mem (d : V → Fin k) : d ∈ best ↔ G.loss d = G.loss b := by simp [best]
  obtain ⟨c,hc,full⟩ := best.exists_max_image (fun d => #(univ.image d)) ⟨b,(mem b).mpr rfl⟩
  have opt (d : V → Fin k) : G.loss c ≤ G.loss d := ((mem c).mp hc).trans_le (hb d (mem_univ _))
  refine ⟨c, ?_, opt⟩
  by_contra ns
  have ni : ¬Function.Injective c := by
    intro inj
    have sz := Fintype.card_le_of_injective c inj
    rw [Fintype.card_fin] at sz
    exact ns ((Fintype.bijective_iff_injective_and_card c).mpr
      ⟨inj, by rw [Fintype.card_fin]; omega⟩).2
  unfold Function.Injective at ni
  unfold Function.Surjective at ns
  push Not at ni ns
  obtain ⟨x,y,xy,ne⟩ := ni
  obtain ⟨i,missing⟩ := ns
  let d := Function.update c x i
  have noLoss : G.localLoss d x = 0 := by
    apply sum_eq_zero
    intro e _
    have neq := h e
    unfold Loop at neq
    generalize G.ends e = p at neq ⊢
    induction p using Sym2.inductionOn with
    | _ u v =>
      change u ≠ v at neq
      by_cases l : u = x
      · subst u; simp [d, multiplicity, mono, Ne.symm neq, Ne.symm (missing v)]
      by_cases r : v = x
      · subst v; simp [d, multiplicity, mono, neq, missing u]
      simp [multiplicity,l,r]
  have still : d ∈ best := by
    have upd := G.update_loss c x i h
    change G.loss d + G.localLoss c x = G.loss c + G.localLoss d x at upd
    rw [mem, ← (mem c).mp hc]
    have := opt d
    omega
  have sub : insert i (univ.image c) ⊆ univ.image d := by
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact mem_image.mpr ⟨x,mem_univ _,by simp [d]⟩
    obtain ⟨v,_,rfl⟩ := mem_image.mp hj
    by_cases e : v = x
    · subst v
      exact mem_image.mpr ⟨y,mem_univ _,by simp [d, Ne.symm ne, xy]⟩
    exact mem_image.mpr ⟨v,mem_univ _,by simp [d,e]⟩
  have impossible := (card_le_card sub).trans (full d still)
  rw [card_insert_of_notMem (by simpa using missing)] at impossible
  omega

theorem spanning_parts (hk : 0 < k) (hn : k ≤ G.order) (h : ∀ e, ¬G.Loop e) :
    ∃ c : V → Fin k, Function.Surjective c ∧
      (∀ x y, (G.crossGraph c).Adj x y → c x ≠ c y) ∧
      (∀ x, (k - 1) * G.degree x ≤ k * (G.crossGraph c).degree x) ∧
      (k - 1) * G.size ≤ k * (G.crossGraph c).size := by
  obtain ⟨c,surj,opt⟩ := G.loss_minimizer hk hn h
  have point := G.local_bound c h opt
  refine ⟨c, surj, fun x y a => ((G.cross_adj c x y).mp a).2, point, ?_⟩
  have total := sum_le_sum (s := univ) (fun x _ => point x)
  rw [← mul_sum, ← mul_sum, handshaking, handshaking, mul_left_comm (k-1),
    mul_left_comm k] at total
  omega

theorem bipartite_spanning (hn : 2 ≤ G.order) (h : ∀ e, ¬G.Loop e) :
    ∃ c : V → Fin 2, (G.crossGraph c).Bipartite ∧
      (∀ x, G.degree x ≤ 2 * (G.crossGraph c).degree x) ∧
      G.size ≤ 2 * (G.crossGraph c).size := by
  obtain ⟨c,hs,hc,hv,he⟩ := G.spanning_parts (by decide : 0 < 2) hn h
  let b : Fin 2 → Bool := fun i => decide (i = 1)
  have bij : Function.Bijective b := by
    apply (Fintype.bijective_iff_injective_and_card b).mpr
    exact ⟨by unfold Function.Injective; decide, by simp⟩
  refine ⟨c, ⟨b ∘ c, bij.2.comp hs, fun x y a e => hc x y a (bij.1 e)⟩, ?_, ?_⟩
  · simpa using hv
  · simpa using he

omit [DecidableEq V] in
theorem part_limit (c : V → Fin k) (hs : Function.Surjective c) : k ≤ Fintype.card V := by
  simpa using Fintype.card_le_of_surjective c hs

end Xu.UGraph
