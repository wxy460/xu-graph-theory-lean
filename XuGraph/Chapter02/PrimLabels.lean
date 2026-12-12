import XuGraph.Chapter02.Prim

namespace Xu.DGraph
open Finset
variable {V E W : Type*} [DecidableEq V] [LinearOrder W] (D : DGraph V E)
  (w : E → W) (es : List E) {S : Finset V} {v : V} {a : E}

def primLinks (S : Finset V) (v : V) (a : E) :=
  (D.tail a ∈ S ∧ D.head a = v) ∨ (D.head a ∈ S ∧ D.tail a = v)

def linkList (S : Finset V) (v : V) :=
  es.filter fun a => decide (D.tail a ∈ S ∧ D.head a = v ∨ D.head a ∈ S ∧ D.tail a = v)

def primLabel (S : Finset V) (v : V) : WithTop W :=
  match (D.linkList es S v).argmin w with
  | none => ⊤
  | some e => ↑(w e)

theorem link_mem (all : ∀ e, e ∈ es) : a ∈ D.linkList es S v ↔ D.primLinks S v a := by
  simp [linkList,primLinks,all]

theorem le_label (all : ∀ e, e ∈ es) (z : WithTop W) :
    z ≤ D.primLabel w es S v ↔ ∀ e, D.primLinks S v e → z ≤ ↑(w e) := by
  unfold primLabel
  cases h : (D.linkList es S v).argmin w with
  | none =>
    rw [List.argmin_eq_none] at h
    exact iff_of_true le_top (fun e a => by
      have b := (D.link_mem es all).mpr a
      simp [h] at b)
  | some e =>
    have t := Option.mem_def.mpr h
    exact ⟨fun u b m => u.trans
      (WithTop.coe_le_coe.mpr (List.le_of_mem_argmin ((D.link_mem es all).mpr m) t)),
      fun u => u e ((D.link_mem es all).mp (List.argmin_mem t))⟩

theorem label_bound (all : ∀ e, e ∈ es) (h : D.primLinks S v a) :
    D.primLabel w es S v ≤ ↑(w a) :=
  (D.le_label w es all _).mp le_rfl _ h

theorem label_relax (all : ∀ e, e ∈ es) (S : Finset V) (u v : V) :
    D.primLabel w es (insert u S) v = min (D.primLabel w es S v) (D.primLabel w es {u} v) := by
  have z (e : E) : D.primLinks (insert u S) v e ↔ D.primLinks S v e ∨ D.primLinks {u} v e := by
    simp only [primLinks,mem_insert,mem_singleton]
    tauto
  apply le_antisymm
  · rw [le_min_iff,D.le_label w es all,D.le_label w es all]
    exact ⟨fun _ h => D.label_bound w es all ((z _).mpr (.inl h)),
      fun _ h => D.label_bound w es all ((z _).mpr (.inr h))⟩
  rw [D.le_label w es all]
  intro e h
  exact ((z e).mp h).elim (fun b => (min_le_left _ _).trans (D.label_bound w es all b))
    (fun b => (min_le_right _ _).trans (D.label_bound w es all b))

def outsideEnd (S : Finset V) (a : E) := if D.tail a ∈ S then D.head a else D.tail a

theorem links_pick (all : ∀ e, e ∈ es) (h : D.primPick w es S = some a) :
    D.outsideEnd S a ∉ S ∧ D.primLinks S (D.outsideEnd S a) a := by
  have z := (side_ne _ _).mp (D.pick_spec w es (sideOf S) all h).1
  by_cases t : D.tail a ∈ S
  · exact ⟨by simp [outsideEnd,t,show D.head a ∉ S from fun b => z (iff_of_true t b)],
      Or.inl ⟨t,(if_pos t).symm⟩⟩
  exact ⟨by simp [outsideEnd,t],Or.inr ⟨by tauto,(if_neg t).symm⟩⟩

theorem label_minimum (all : ∀ e, e ∈ es) (h : D.primPick w es S = some a) :
    D.primLabel w es S (D.outsideEnd S a) = ↑(w a) ∧
    ∀ v ∉ S, D.primLabel w es S (D.outsideEnd S a) ≤ D.primLabel w es S v := by
  have l (x) (n : x ∉ S) : (w a : WithTop W) ≤ D.primLabel w es S x := by
    rw [D.le_label w es all]
    intro e b
    apply WithTop.coe_le_coe.mpr
    apply (D.pick_spec w es (sideOf S) all h).2
    rw [side_ne]
    rcases b with ⟨m,rfl⟩|⟨m,rfl⟩ <;> tauto
  obtain ⟨n,r⟩ := D.links_pick w es all h
  have u := D.label_bound w es all r
  exact ⟨u.antisymm (l _ n),fun x t => u.trans (l x t)⟩

theorem label_failure (all : ∀ e, e ∈ es) :
    D.primPick w es S = none ↔ ∀ v ∉ S, D.primLabel w es S v = ⊤ := by
  constructor
  · intro p v m
    apply top_unique
    rw [D.le_label w es all]
    intro e l
    have t : sideOf S (D.tail e) ≠ sideOf S (D.head e) := by
      rw [side_ne]
      rcases l with ⟨b,rfl⟩|⟨b,rfl⟩ <;> tauto
    rw [primPick,lightEdge,List.argmin_eq_none] at p
    have mem : e ∈ es.filter (fun b => sideOf S (D.tail b) != sideOf S (D.head b)) :=
      List.mem_filter.mpr ⟨all _,by simpa using t⟩
    simp [p] at mem
  intro z
  cases p : D.primPick w es S with
  | none => rfl
  | some a =>
    have eq := (D.label_minimum w es all p).1
    rw [z _ (D.links_pick w es all p).1] at eq
    exact ((WithTop.coe_lt_top (w a)).ne' eq).elim

end Xu.DGraph
