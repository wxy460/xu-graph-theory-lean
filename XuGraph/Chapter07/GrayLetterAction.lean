import XuGraph.Chapter07.GrayLetters
import XuGraph.Chapter07.GrayFlagSwap

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
variable {K : Type} [Group K] {p : K →* Equiv.Perm V} {q : K →* Equiv.Perm W}
variable {x₀ : Fin m → V} {y₀ : Fin n → W} {C : Fin m → Fin n → ℕ}
variable {I : Type}
variable {r : Supply R p q x₀ y₀ C} {e f : Letter m n} {g u : K}

theorem Trunks.recover {i j : Fin m} (a : Trunks p x₀) (t : p g (x₀ i) = x₀ j) :
    i = j ∧ g = 1 := a.unique (by simpa using t)

theorem across {x y : V} (a : Loose p x) (b : ¬Loose p y) (t : p g x = y) : False :=
  b (t ▸ (loose_move p g x).mpr a : Loose p y)

theorem across' {x y : V} (a : ¬Loose p x) (b : Loose p y) (t : p g x = y) : False :=
  a ((loose_move p g x).mp (t.symm ▸ b))

namespace Supply
variable (r)

theorem separate (l : Legal C e) (k : Legal C f)
    (s : p g (r.src e) = r.src f) (t : q g (r.dst e) = r.dst f) : e = f := by
  have l₀ := r.base.left
  have r₀ := r.base.right
  have j (i : Fin m) (j : Fin n) (b : Bool) :
      Loose q (r.dst (.bond i j b)) := (loose_move _ _ _).mpr (r₀.loose _)
  have w (j : Fin n) (b : Bool) (v : Legal C (.west j b)) :
      ¬ Loose p (r.src (.west j b)) := ((r.west_ok j).valid b (r.west_key v)).2
  have a (i : Fin m) (b : Bool) (v : Legal C (.east i b)) :
      ¬ Loose q (r.dst (.east i b)) := ((r.east_ok i).valid b (r.east_key v)).2
  cases e <;> cases f
  · obtain ⟨rfl,rfl⟩ := l₀.recover s
    simp only [dst,map_one,Equiv.Perm.one_apply] at t
    obtain ⟨rfl,eq⟩ := r₀.unique t
    rw [(r.bond_ok _ _).inj (r.key l) (r.key k) eq]
  · exact (across (j _ _ _) (a _ _ k) t).elim
  · exact (across (l₀.loose _) (w _ _ k) s).elim
  · exact (across' (a _ _ l) (j _ _ _) t).elim
  · obtain ⟨rfl,rfl⟩ := l₀.recover s
    simp only [dst,map_one,Equiv.Perm.one_apply] at t
    rw [(r.east_ok _).inj (r.east_key l) (r.east_key k) t]
  · exact (across (l₀.loose _) (w _ _ k) s).elim
  · exact (across' (w _ _ l) (l₀.loose _) s).elim
  · exact (across' (w _ _ l) (l₀.loose _) s).elim
  obtain ⟨rfl,rfl⟩ := r₀.recover t
  simp only [src,map_one,Equiv.Perm.one_apply] at s
  rw [(r.west_ok _).inj (r.west_key l) (r.west_key k) s]

def mark (d : Paired R p q) (l : Legal C e) (g : K) : Flag R :=
  ⟨(p g (r.src e),q g (r.dst e)),(d.act g _ _).mp (r.related l)⟩

theorem mark_eq [Finite V] [Finite W] (d : Paired R p q) (h : Board R) (o : Odd (Nat.card K))
    {l : Legal C e} {k : Legal C f} (t : r.mark d l g = r.mark d k u) : e = f ∧ g = u := by
  have w : (p g (r.src e),q g (r.dst e)) = (p u (r.src f),q u (r.dst f)) :=
    congrArg Subtype.val t
  obtain ⟨a,b⟩ := Prod.mk.inj w
  have m := r.separate (g := u⁻¹*g) l k (by simp [a]) (by simp [b])
  subst f
  exact ⟨rfl,d.flag_inj h o (r.related l) w⟩

end Supply

end Flags.Cubic

end
end Xu
