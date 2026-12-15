import XuGraph.Chapter06.ThreeMinimal

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace ModThree

variable {V : Type*} {S A B : Finset V} {x y z : V}
namespace Task
variable {P Q : Task V} {D H : Multiset (V × V)} {L M : Multiset (Sym2 V)}

def Border (D : Multiset (V × V)) (A : Finset V) :=
  ∀ ⦃e⦄, e ∈ D → ¬(e.1 ∈ A ∧ e.2 ∈ A)

theorem split_off (D : Multiset (V × V)) (A : Finset V) :
    ∃ I H, I + H = D ∧ Within (forget I) A ∧ Border H A := by
  let p := fun e : V × V => e.1 ∈ A ∧ e.2 ∈ A
  refine ⟨_,_,Multiset.filter_add_not p D,?_,fun _ m => (Multiset.mem_filter.mp m).2⟩
  intro x y m
  obtain ⟨⟨u,v⟩,b,e⟩ := Multiset.mem_map.mp m
  obtain ⟨a,c⟩ := (Multiset.mem_filter.mp b).2
  rcases Sym2.eq_iff.mp (show s(u,v) = s(x,y) from e) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨a,c⟩
  exact ⟨c,a⟩

theorem Border.width (b : Border H A) (e : B ⊆ A) :
    ModThree.width (forget H) B = (∑ x ∈ B, rise H x) + ∑ x ∈ B, fall H x := by
  induction H using Multiset.induction_on with
  | empty => simp [rise,fall]
  | cons t H ih =>
    rcases t with ⟨x,y⟩
    have n : ¬(x ∈ B ∧ y ∈ B) := fun k =>
      b (Multiset.mem_cons_self _ _) ⟨e k.1,e k.2⟩
    rw [forget_cons,width_cons,ih (fun _ m => b (Multiset.mem_cons_of_mem m)),rise_cons,fall_cons]
    by_cases a : x ∈ B <;> by_cases d : y ∈ B <;> simp [a,d] at n ⊢ <;> omega

def inner (P : Task V) (A : Finset V) (D H : Multiset (V × V)) : Task V where
  nodes := A
  edges := forget D
  plus x := P.plus x + rise H x
  minus x := P.minus x + fall H x
  want := P.want

theorem inner_off (P : Task V) (A B : Finset V) (D H : Multiset (V × V)) :
    (P.inner A D H).off B = P.off B + net H B := by
  simp only [off,inner,net,sum_sub_distrib,Nat.cast_add,sum_add_distrib,Nat.cast_sum]
  abel

theorem inner_degree (f : forget D + forget H = P.edges) (b : Border H A) (u : B ⊆ A) :
    (P.inner A D H).degree B = P.degree B := by
  simp only [degree,total,inner,← f,width_add,b.width u,sum_add_distrib]
  omega

theorem Valid.inner (h : P.Valid) (a : A ⊆ P.nodes)
    (f : forget D + forget H = P.edges) (d : Within (forget D) A) (b : Border H A)
    (v : net (D+H) A + P.off A = P.goal A) (t : ¬P.Slack A) :
    (P.inner A D H).Valid := by
  have u : ∀ ⦃B⦄, (P.inner A D H).Short B → P.Short B := by
    intro B w
    refine ⟨⟨w.1.1.trans a,w.1.2.1,fun z => w.1.2.2 (a.trans z)⟩,fun s => w.2 ?_⟩
    rw [Adequate,inner_degree f b w.1.1]
    exact s
  constructor
  · exact d
  · change P.goal A = (P.inner A D H).off A
    rw [inner_off,← v,net_add,net_full d,zero_add,add_comm]
  · have e := inner_degree f b (Subset.refl A)
    rw [degree,show (P.inner A D H).edges = forget D from rfl,d.full,zero_add] at e
    exact e.le.trans (h.tight a t)
  · intro B i
    rw [inner_degree f b i]
    exact h.parity B (i.trans a)
  · exact fun _ w => h.exempt (u w)
  exact fun _ _ i j => h.unique (u i) (u j)

theorem Counter.slack (h : P.Counter) (a : Piece P.nodes A) (s : 1 < #A) : P.Slack A := by
  by_contra t
  obtain ⟨T,f,g,l⟩ := h.shrink a.1 s
  obtain ⟨D,H,rfl,d,b⟩ := split_off T A
  rw [forget_add] at f
  have w : (P.inner A D H).weight < P.weight := by
    simp only [weight,inner,← f,Multiset.card_add]
    have := a.lt
    omega
  obtain ⟨I,i,k⟩ := h.less _ (h.inner a.1 f d b g t) w
  change forget I = forget D at i
  apply h.bad
  refine ⟨I + H,by rw [forget_add,i,f],?_⟩
  intro x m
  by_cases r : x ∈ A
  · have v := k x r
    rw [inner_off] at v
    rw [net_add,add_assoc,add_comm (net H _)]
    exact v
  have j := l x m r
  rw [net_add,net_outside d r] at j
  rw [net_add,net_outside (i.symm ▸ d : Within (forget I) A) r]
  exact j

end Task

end ModThree

end
end Xu
