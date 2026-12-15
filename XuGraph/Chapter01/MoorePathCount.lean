import XuGraph.Chapter01.MooreSingleton

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace MooreUnique

variable {V E : Type*} {G : UGraph V E} {x y z a b c : V} {d : ℕ}

variable [Fintype V]

abbrev Run (G : UGraph V E) :=
  (a : V) × (b : ↥(near G a)) × (c : ↥((near G b.val).erase a)) ×
    ↥((near G c.val).erase b.val)

theorem run_count (r : Rules G d) : Fintype.card (Run G) = (d^2+1)*d*(d-1)^2 := by
  have q (a b : V) (t : G.Adj a b) :
      Fintype.card ↥((near G b).erase a) = d-1 := by
    rw [Fintype.card_coe,card_erase_of_mem (mem_near.mpr (G.adj_symm t)),r.degree]
  have u (a : V) (b : ↥(near G a)) :
      Fintype.card ((c : ↥((near G b.val).erase a)) × ↥((near G c.val).erase b.val)) =
        (d-1)*(d-1) := by
    rw [Fintype.card_sigma]
    have e (c : ↥((near G b.val).erase a)) := q b.val c.val (mem_near.mp (mem_erase.mp c.property).2)
    simp only [e,sum_const,card_univ,smul_eq_mul,q a b.val (mem_near.mp b.property)]
  unfold Run
  rw [Fintype.card_sigma]
  have w (a : V) :
      Fintype.card ((b : ↥(near G a)) × (c : ↥((near G b.val).erase a)) ×
        ↥((near G c.val).erase b.val)) = d*((d-1)*(d-1)) := by
    rw [Fintype.card_sigma]
    simp only [u,sum_const,card_univ,Fintype.card_coe,r.degree,smul_eq_mul]
  simp only [w,sum_const,card_univ,r.size,smul_eq_mul]
  ring

omit [Fintype V] in
theorem Pentagon.same {p q : Pentagon G} (t : ∀ i, p.atV i = q.atV i) : p = q := by
  cases p
  cases q
  simp only [Pentagon.mk.injEq]
  exact funext t

def part (r : Local G) (p : Pentagon G) : Run G :=
  ⟨p.atV 0,⟨p.atV 1,mem_near.mpr (p.step 0)⟩,
    ⟨p.atV 2,mem_erase.mpr ⟨(p.inj r).ne (by decide),mem_near.mpr (p.step 1)⟩⟩,
    ⟨p.atV 3,mem_erase.mpr ⟨(p.inj r).ne (by decide),mem_near.mpr (p.step 2)⟩⟩⟩

theorem part_bijective (r : Local G) : Function.Bijective (part r) := by
  constructor
  · intro p q h
    have e : p.atV 0 = q.atV 0 := congrArg Sigma.fst h
    have a : p.atV 1 = q.atV 1 := congrArg (fun x : Run G => x.2.1.val) h
    have b : p.atV 2 = q.atV 2 := congrArg (fun x : Run G => x.2.2.1.val) h
    have c : p.atV 3 = q.atV 3 := congrArg (fun x : Run G => x.2.2.2.val) h
    apply Pentagon.same
    intro i
    fin_cases i
    · exact e
    · exact a
    · exact b
    · exact c
    refine r.square ((p.inj r).ne (by decide : (0:F) ≠ 3))
      (G.adj_symm (p.step 4)) (p.step 3) ?_ ?_
    · rw [e]
      exact G.adj_symm (q.step 4)
    rw [c]
    exact q.step 3
  rintro ⟨a,⟨b,hb⟩,⟨c,hc⟩,⟨x,hx⟩⟩
  obtain ⟨ca,bc⟩ := mem_erase.mp hc
  obtain ⟨xb,cx⟩ := mem_erase.mp hx
  have ab := mem_near.mp hb
  obtain ⟨y,ay,xy⟩ := r.close ab (mem_near.mp bc) (mem_near.mp cx) ca.symm xb.symm
  refine ⟨⟨![a,b,c,x,y],?_⟩,rfl⟩
  intro i
  fin_cases i
  · exact ab
  · exact mem_near.mp bc
  · exact mem_near.mp cx
  · exact xy
  exact G.adj_symm ay

theorem rooted_count (r : Rules G d) : Nat.card (Pentagon G) = (d^2+1)*d*(d-1)^2 := by
  rw [Nat.card_congr (Equiv.ofBijective _ (part_bijective r.toLocal)),Nat.card_eq_fintype_card]
  exact run_count r

end MooreUnique

end
end Xu
