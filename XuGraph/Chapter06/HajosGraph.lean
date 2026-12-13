import XuGraph.Chapter06.ChromaticBounds

namespace Xu.Hajos
open UGraph Finset

abbrev Point := Fin 5 × Fin 5

def gap (i j : Fin 5) := i+1 = j ∨ j+1 = i

instance (i j : Fin 5) : Decidable (gap i j) := inferInstanceAs (Decidable (i+1 = j ∨ j+1 = i))

def model : SimpleGraph Point where
  Adj x y := x ≠ y ∧ ¬gap x.1 y.1
  symm := fun _ _ h => ⟨h.1.symm,fun j => h.2 j.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

abbrev graph := asGraph model

theorem adj (x y : Point) : graph.Adj x y ↔ x ≠ y ∧ ¬gap x.1 y.1 := asGraph_adj _ _ _

def ink (x : Point) : Fin 13 := ⟨(5*x.2.val+x.1.val)/2,by omega⟩

set_option maxHeartbeats 1000000 in
theorem proper : graph.Proper 13 ink := by
  simp only [Proper,adj]
  decide +kernel

theorem independence (S : Set Point) (h : graph.Independent S) : S.ncard ≤ 2 := by
  by_contra! b
  obtain ⟨x,y,z,i,j,k,d,e,f⟩ := (Set.two_lt_ncard_iff (Set.toFinite _)).mp b
  have l (a b) (m : a ∈ S) (n : b ∈ S) (u : a ≠ b) : gap a.1 b.1 :=
    by_contra fun t => h.onSet a m b n ((adj a b).mpr ⟨u,t⟩)
  have g : ∀ a b c, gap a b → gap a c → ¬gap b c := by decide +kernel
  exact g _ _ _ (l x y i j d) (l x z i k e) (l y z j k f)

theorem thirteen : graph.HasChromaticNumber 13 := by
  refine has_chi_succ.mpr ⟨⟨ink,proper⟩,?_⟩
  rintro ⟨c,p⟩
  have b (i) : classSize c i ≤ 2 := by
    rcases proper_iff_classes.mp p i with a|a
    · by_contra! h
      obtain ⟨x,m⟩ := card_pos.mp (show 0 < #{x | c x = i} from lt_trans (by decide) h)
      exact Set.nonempty_iff_ne_empty.mp ⟨x,(mem_filter.mp m).2⟩ a
    have t := independence _ a
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card] at t
    simpa [classSize,colorClass,Fintype.card_subtype] using t
  have z := sum_le_sum (s := univ) fun i _ => b i
  rw [sum_classes,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,Fintype.card_prod,
    Fintype.card_fin] at z
  contradiction

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem five_counts : ∀ a b c d e : Fin 6, a.val+b.val+c.val+d.val+e.val = 13 →
    15 ≤ a.val*b.val+b.val*c.val+c.val*d.val+d.val*e.val+e.val*a.val := by decide +kernel

end Xu.Hajos
