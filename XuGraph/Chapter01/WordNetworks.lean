import XuGraph.Chapter01.WordGraph

namespace Xu
variable {d n : ℕ}

noncomputable instance Alphabet.wordFintype {A : Type*} [Fintype A] (B : Alphabet A) (k : ℕ) :
    Fintype (B.Word k) := Fintype.ofInjective (fun x => x.val) Subtype.val_injective

instance Alphabet.wordDecidableEq {A : Type*} [DecidableEq A] (B : Alphabet A) (k : ℕ) :
    DecidableEq (B.Word k) := fun a b => decidable_of_iff (a.val = b.val) Subtype.ext_iff.symm

def freeLetters (d : ℕ) (hd : 2 ≤ d) : Alphabet (Fin d) :=
  ⟨fun _ _ => True,⟨⟨0,by omega⟩⟩,fun a => ⟨a,trivial⟩⟩

def distinctNeighbors (d : ℕ) (hd : 2 ≤ d) : Alphabet (Fin (d+1)) where
  rule := (· ≠ ·)
  start := inferInstance
  next a := by
    by_cases z : a = 0
    · exact ⟨⟨1,by omega⟩,by simp [z]⟩
    exact ⟨0,z⟩

def deBruijnWords (d n : ℕ) (hd : 2 ≤ d) (_ : 1 ≤ n) := (freeLetters d hd).graph (n-1)
def kautzWords (d n : ℕ) (hd : 2 ≤ d) (_ : 1 ≤ n) := (distinctNeighbors d hd).graph (n-1)

theorem deBruijn_word_iso (hd : 2 ≤ d) (hn : 1 ≤ n) :
    (deBruijn d n hd hn).graph.Isomorphic (deBruijnWords d n hd hn) := by
  let B := freeLetters d hd
  apply B.iterate_iso (floweredBase d hd)
  refine (DGraph.iso_iff (fun _ _ h => h) (B.ends_injective 0)).mpr ⟨B.singleton,?_⟩
  intro x y
  rw [B.shift]
  exact iff_of_true ⟨(x,y),rfl⟩ ⟨fun i => i.elim0,trivial⟩

theorem kautz_word_iso (hd : 2 ≤ d) (hn : 1 ≤ n) :
    (kautz d n hd hn).graph.Isomorphic (kautzWords d n hd hn) := by
  let B := distinctNeighbors d hd
  apply B.iterate_iso (kautzBase d hd)
  refine (DGraph.iso_iff Subtype.val_injective (B.ends_injective 0)).mpr ⟨B.singleton,?_⟩
  intro x y
  rw [B.shift]
  constructor
  · rintro ⟨e,h⟩
    have eq : e.val = (x,y) := h
    exact ⟨fun i => i.elim0,show x ≠ y from
      (show (x,y).1 ≠ (x,y).2 from eq ▸ e.property)⟩
  exact fun h => ⟨⟨(x,y),h.2⟩,rfl⟩

namespace DGraph
variable {V E W F : Type*} {D : DGraph V E} {H : DGraph W F}

theorem Isomorphic.strong (h : D.Isomorphic H) (s : D.Strong) : H.Strong := by
  obtain ⟨p⟩ := h
  intro x y
  obtain ⟨a,rfl⟩ := p.vertex.surjective x
  obtain ⟨b,rfl⟩ := p.vertex.surjective y
  have c := s a b
  induction c with
  | refl => exact .refl
  | tail _ m ih => exact .tail ih ((p.arc _ _).mp m)

theorem Isomorphic.regular [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq W]
    (h : D.Isomorphic H) (reg : D.Regular d) : H.Regular d := by
  obtain ⟨p⟩ := h
  intro x
  obtain ⟨v,rfl⟩ := p.vertex.surjective x
  constructor
  · rw [← (reg v).1]
    exact (Fintype.sum_equiv p.edge _ _ (fun a => by
      simp [tail,p.map_ends])).symm
  rw [← (reg v).2]
  exact (Fintype.sum_equiv p.edge _ _ (fun a => by
    simp [head,p.map_ends])).symm

end DGraph

theorem deBruijn_word_euler (hd : 2 ≤ d) (hn : 1 ≤ n) :
    (deBruijnWords d n hd hn).order = d^n ∧ (deBruijnWords d n hd hn).Regular d ∧
    (deBruijnWords d n hd hn).Strong ∧ (deBruijnWords d n hd hn).Eulerian := by
  have iso := deBruijn_word_iso hd hn
  obtain ⟨s,r,c⟩ := deBruijn_parameters hd hn
  exact ⟨(DGraph.iso_counts iso).1.symm.trans c,iso.regular r,iso.strong s,
    DGraph.regular_euler _ (iso.strong s) (iso.regular r)⟩

theorem kautz_word_euler (hd : 2 ≤ d) (hn : 1 ≤ n) :
    (kautzWords d n hd hn).order = d^n + d^(n-1) ∧ (kautzWords d n hd hn).Regular d ∧
    (kautzWords d n hd hn).Strong ∧ (kautzWords d n hd hn).Eulerian := by
  have iso := kautz_word_iso hd hn
  obtain ⟨s,r,c⟩ := kautz_parameters hd hn
  exact ⟨(DGraph.iso_counts iso).1.symm.trans c,iso.regular r,iso.strong s,
    DGraph.regular_euler _ (iso.strong s) (iso.regular r)⟩

end Xu
