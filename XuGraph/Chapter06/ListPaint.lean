import XuGraph.Chapter06.EdgeIndex

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E}

namespace ListPaint
variable {R D : V → V → Prop} {L : V → Finset ℕ} {c : V → ℕ} {S : Finset V}

def Pick (R : V → V → Prop) (L : V → Finset ℕ) (c : V → ℕ) :=
  (∀ x, c x ∈ L x) ∧ ∀ x y, R x y → c x ≠ c y

def PickOn (R : V → V → Prop) (S : Finset V) (L : V → Finset ℕ) (c : V → ℕ) :=
  (∀ x ∈ S, c x ∈ L x) ∧ ∀ x ∈ S, ∀ y ∈ S, R x y → c x ≠ c y

def Choosable (R : V → V → Prop) (k : ℕ) :=
  ∀ L : V → Finset ℕ, (∀ x, k ≤ (L x).card) → ∃ c, Pick R L c

noncomputable def index (R : V → V → Prop) := sInf {k | Choosable R k}

theorem Choosable.mono (h : Choosable R k) (p : k ≤ m) : Choosable R m :=
  fun L s => h L fun x => p.trans (s x)

theorem exact_size : Choosable R k ↔
    ∀ L : V → Finset ℕ, (∀ x, (L x).card = k) → ∃ c, Pick R L c := by
  refine ⟨fun p L h => p L fun x => (h x).ge,?_⟩
  intro t L h
  choose M a b using fun x => exists_subset_card_eq (h x)
  obtain ⟨c,w,hc⟩ := t M b
  exact ⟨c,fun x => a x (w x),hc⟩

theorem Choosable.palette [Finite V] (h : Choosable R k)
    (M : V → Finset W) (a : ∀ x, k ≤ (M x).card) :
    ∃ p : V → W, (∀ x, p x ∈ M x) ∧ ∀ x y, R x y → p x ≠ p y := by
  letI := Fintype.ofFinite V
  let U := univ.biUnion M
  obtain ⟨i,inj⟩ := Countable.exists_injective_nat U
  let j := Function.extend (Subtype.val : U → W) i (fun _ => 0)
  have ji (u : U) : j u = i u := Subtype.val_injective.extend_apply _ _ u
  have su (x : V) : M x ⊆ U := fun w m => mem_biUnion.mpr ⟨x,mem_univ _,m⟩
  obtain ⟨p,t,g⟩ := h (fun x => (M x).image j) (fun x => by
    rw [card_image_of_injOn]
    · exact a x
    intro w hw z hz eq
    exact congrArg Subtype.val (inj (a₁ := ⟨w,su x hw⟩) (a₂ := ⟨z,su x hz⟩) (by
      rw [← ji,← ji]
      exact eq)))
  choose f b q using fun x => mem_image.mp (t x)
  refine ⟨f,b,fun x y u d => g _ _ u ?_⟩
  rw [← q,← q,d]

theorem Choosable.fixed (h : Choosable R k) :
    ∃ p : V → Fin k, ∀ x y, R x y → p x ≠ p y := by
  obtain ⟨p,t,g⟩ := h (fun _ => range k) (by simp)
  exact ⟨fun v => ⟨p v,mem_range.mp (t v)⟩,fun x y u d => g _ _ u (congrArg Fin.val d)⟩

theorem PickOn.univ [Fintype V] (h : PickOn R univ L c) : Pick R L c :=
  ⟨fun x => h.1 x (mem_univ _),fun x y => h.2 x (mem_univ _) y (mem_univ _)⟩

theorem extend (sym : ∀ ⦃a b⦄, R a b → R b a) (ne : ∀ ⦃a b⦄, R a b → a ≠ b)
    (p : PickOn R (S.erase x) L c) (a : ℕ) (ha : a ∈ L x)
    (avoid : ∀ y ∈ S, R x y → a ≠ c y) :
    PickOn R S L (fun v => if v = x then a else c v) := by
  simp only [PickOn]
  constructor
  · intro u hu
    split
    · subst u
      exact ha
    · exact p.1 u (mem_erase.mpr ⟨by assumption,hu⟩)
  intro u i v j adj
  split
  · subst u
    rw [if_neg (ne adj).symm]
    exact avoid v j adj
  split
  · subst v
    exact (avoid u i (sym adj)).symm
  exact p.2 u (mem_erase.mpr ⟨by assumption,i⟩) v (mem_erase.mpr ⟨by assumption,j⟩) adj

theorem greedyOn (sym : ∀ ⦃a b⦄, R a b → R b a) (ne : ∀ ⦃a b⦄, R a b → a ≠ b)
    (S : Finset V) (room : ∀ s ⊆ S, s.Nonempty → ∃ x ∈ s, (s.filter (R x)).card < (L x).card) :
    ∃ c, PickOn R S L c := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with z|a
    · exact ⟨fun _ => 0,by simp [PickOn,z]⟩
    obtain ⟨x,hx,w⟩ := room S (by exact Subset.rfl) a
    obtain ⟨c,p⟩ := ih _ (erase_ssubset hx) (fun s i => room s (i.trans (erase_subset _ _)))
    obtain ⟨b,u,v⟩ := exists_mem_notMem_of_card_lt_card
      ((card_image_le (s := S.filter (R x)) (f := c)).trans_lt w)
    exact ⟨_,extend sym ne p b u fun y j r eq =>
      v (mem_image.mpr ⟨y,mem_filter.mpr ⟨j,r⟩,eq.symm⟩)⟩

theorem greedy [Fintype V] (sym : ∀ ⦃a b⦄, R a b → R b a)
    (ne : ∀ ⦃a b⦄, R a b → a ≠ b) (bound : ∀ x, (univ.filter (R x)).card < k) :
    Choosable R k := by
  intro L h
  obtain ⟨c,t⟩ := greedyOn (L := L) sym ne univ (by
    rintro s i ⟨x,m⟩
    exact ⟨x,m,(card_le_card (filter_subset_filter _ i)).trans_lt ((bound x).trans_le (h x))⟩)
  exact ⟨c,t.univ⟩

theorem spec [Finite V] (sym : ∀ ⦃a b⦄, R a b → R b a) (ne : ∀ ⦃a b⦄, R a b → a ≠ b) :
    IsLeast {k | Choosable R k} (index R) := by
  letI := Fintype.ofFinite V
  have t : Choosable R (Fintype.card V+1) :=
    greedy sym ne fun x => Nat.lt_succ_of_le (card_le_univ _)
  exact ⟨Nat.sInf_mem ⟨_,t⟩,fun _ h => Nat.sInf_le h⟩

end ListPaint

end Xu.UGraph
