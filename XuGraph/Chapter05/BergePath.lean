import XuGraph.Chapter05.PositiveComponent

namespace Xu
open Set Alternation
open scoped symmDiff
variable {V E : Type*} {G : UGraph V E} {M N : Set E} {x y : V} {p : G.Walk x y}

namespace Alternation

theorem Whole.other (h : Whole G (M ∆ N) p) : Whole G (N ∆ M) p :=
  symmDiff_comm M N ▸ h

variable [Finite E]

theorem Run.exposed {b : Bool} (r : Run M Mᶜ false b p.edges) (t : p.Trail)
    (l : G.Loopless) (n : G.FreeEdges (UGraph.switched M p)) (d : x ≠ y) :
    G.Unsaturated M x := by
  have h := r.at_vertex t l x
  have k := free_iff.mp n x
  rw [unsat_iff]
  simp [d.symm,sign] at h
  omega

theorem positive_trail (m : G.FreeEdges M) (n : G.FreeEdges N) (l : G.Loopless)
    (u : M.ncard < N.ncard) :
    ∃ x y, ∃ p : G.Walk x y, Whole G (M ∆ N) p ∧
      Run (M \ N) (N \ M) false true p.edges ∧ G.Augmenting M p := by
  have a := difference M (M ∆ N) (fun _ => 2)
  rw [symmDiff_symmDiff_cancel_left,mass_const,mass_const] at a
  obtain ⟨x,y,p,h,k⟩ := positive_component m n l (signed M (fun _ => 2))
    Subset.rfl (by omega)
  have f := Whole.free_switch m n h
  obtain ⟨b,c,r⟩ := phased m n h.1 h.2.1
  have q := difference M p.edgeSupport (fun _ => 2)
  rw [mass_const,mass_const] at q
  have z := r.primary.size h.1
  unfold UGraph.switched at z
  have e : b = false ∧ c = true := by
    cases b <;> cases c <;> simp [sign] at z ⊢ <;> omega
  obtain ⟨rfl,rfl⟩ := e
  have d : x ≠ y := by
    rintro rfl
    exact Bool.false_ne_true (r.parity.mp (r.primary.closed_even l h.1 m f))
  have t := (thin_diff m n Subset.rfl).simple l h.1 h.2.1 d
  refine ⟨x,y,p,h,r,⟨p.simple_path (ends := G.ends) (fun _ _ _ k => k) t,false,true,r.primary⟩,
    d,r.primary.exposed h.1 l f d,?_⟩
  have k := r.primary.at_vertex h.1 l y
  have w := free_iff.mp f y
  rw [unsat_iff]
  simp [sign,d] at k
  omega

end Alternation

namespace UGraph
variable [Finite E]

theorem berge_augmenting (m : G.Matching M) : G.MaximumMatching M ↔ ¬G.HasAugmentation M := by
  refine ⟨MaximumMatching.no_augmentation,fun h => ⟨m,?_⟩⟩
  intro N n
  by_contra! k
  obtain ⟨x,y,p,_,_,a⟩ := positive_trail m.free n.free m.1 k
  exact h ⟨x,y,p,a⟩

theorem exchange_free (l : G.Loopless) (m : G.FreeEdges M) (n : G.FreeEdges N)
    (d : Disjoint M N) (u : M.ncard < N.ncard) :
    ∃ A B, G.FreeEdges A ∧ G.FreeEdges B ∧ Disjoint A B ∧ A ∪ B = M ∪ N ∧
      A.ncard = M.ncard + 1 ∧ B.ncard + 1 = N.ncard := by
  obtain ⟨x,y,p,h,r,a⟩ := positive_trail m n l u
  obtain ⟨k,i,_⟩ := a.increase l m
  obtain ⟨j,v⟩ := Run.delete_ends (M := N) (p := p) r.other.primary h.1 l n
  refine ⟨_,_,k.free,j,?_,?_,i,v.symm⟩
  · apply disjoint_left.mpr
    intro e s t
    have q : e ∈ p.edgeSupport → e ∈ M ∆ N := fun w => h.2.1 w
    have b : e ∈ M → e ∉ N := fun t => disjoint_left.mp d t
    simp only [switched,mem_symmDiff] at q s t
    tauto
  ext e
  have q : e ∈ p.edgeSupport → e ∈ M ∆ N := fun w => h.2.1 w
  have b : e ∈ M → e ∉ N := fun t => disjoint_left.mp d t
  simp only [switched,mem_union,mem_symmDiff] at q ⊢
  tauto

theorem exchange_matchings (m : G.Matching M) (n : G.Matching N)
    (d : Disjoint M N) (u : M.ncard < N.ncard) :
    ∃ A B, G.Matching A ∧ G.Matching B ∧ Disjoint A B ∧ A ∪ B = M ∪ N ∧
      A.ncard = M.ncard + 1 ∧ B.ncard + 1 = N.ncard := by
  obtain ⟨A,B,i,j,k,w,a,b⟩ := exchange_free m.1 m.free n.free d u
  have p := (ncard_pos (Set.toFinite M)).mpr m.2.1
  exact ⟨A,B,i.matching m.1 ((ncard_pos (Set.toFinite A)).mp (by omega)),
    j.matching m.1 ((ncard_pos (Set.toFinite B)).mp (by omega)),k,w,a,b⟩

theorem Forest.perfect_unique (l : G.Forest) (m : G.PerfectMatching M)
    (n : G.PerfectMatching N) : M = N := by
  by_contra d
  obtain ⟨e,u⟩ := symmDiff_nonempty.mpr d
  have thin := thin_diff m.1.free n.1.free Subset.rfl
  obtain ⟨x,y,p,i,h⟩ := thin.through m.1.1 (G.endpoint e false)
  have j := h.2.2 _ i _ u (G.endpoint_mem _ _)
  obtain ⟨a,b,r⟩ := phased m.1.free n.1.free h.1 h.2.1
  by_cases z : x = y
  · subst y
    exact l ⟨_,x,p,⟨List.length_pos_of_mem j,thin.nodup m.1.1 h.1 h.2.1,h.1⟩,rfl⟩
  cases a
  · exact r.primary.exposed h.1 m.1.1 (Whole.free_switch m.1.free n.1.free h) z
      (m.2 x (mem_univ _))
  exact Run.exposed (M := N) (p := p) (b := !b) r.other.primary h.1 n.1.1
    (Whole.free_switch n.1.free m.1.free h.other) z (n.2 x (mem_univ _))

end UGraph
end Xu
