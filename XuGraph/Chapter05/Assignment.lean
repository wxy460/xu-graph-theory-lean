import XuGraph.Chapter05.Konig

namespace Xu.UGraph.Sides
open Set
noncomputable section
variable {V E : Type*} {G : UGraph V E} (B : G.Sides) {M : Set E}

def leftEnd (e : E) : B.X := ⟨B.L e,B.left e⟩
def rightEnd (e : E) : B.Y := ⟨B.R e,B.right e⟩

theorem locate {e : E} {x : B.X} {y : B.Y} : G.ends e = s(x.val,y.val) ↔
    B.leftEnd e = x ∧ B.rightEnd e = y := by
  rw [B.ends,Sym2.eq_iff]
  exact ⟨fun h => (h.elim (fun t => ⟨Subtype.ext t.1,Subtype.ext t.2⟩)
    (fun t => (B.diff (B.left e) y.property t.1).elim)),
    fun h => .inl ⟨congrArg Subtype.val h.1,congrArg Subtype.val h.2⟩⟩

def assignments := {M | G.Matching M ∧ G.Saturates M B.X}

abbrev Routes := (f : B.X ↪ B.Y) × ((x : B.X) → {e : E // G.ends e = s(x.val,(f x).val)})

def edgesOf (r : B.Routes) : Set E := range (fun x => (r.2 x).val)

theorem valid (r : B.Routes) : B.edgesOf r ∈ B.assignments := by
  have a (x) := B.locate.mp (r.2 x).property
  obtain ⟨v,h⟩ := B.xne
  haveI : Nonempty B.X := ⟨⟨v,h⟩⟩
  refine ⟨FreeEdges.matching (B.free_iff.mpr ⟨?_,?_⟩) B.no_loops (range_nonempty _),?_⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ g
    have e : i = j := (a i).1.symm.trans ((Subtype.ext g).trans (a j).1)
    rw [e]
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ g
    have e : i = j := r.1.injective ((a i).2.symm.trans ((Subtype.ext g).trans (a j).2))
    rw [e]
  intro x m
  let i : B.X := ⟨x,m⟩
  exact ⟨_,⟨i,rfl⟩,Sym2.mem_iff_exists.mpr ⟨_,(r.2 i).property⟩⟩

theorem edges_inj : Function.Injective B.edgesOf := by
  rintro ⟨f,r⟩ ⟨g,s⟩ t
  have a (x : B.X) : (r x).val = (s x).val := by
    have m : (r x).val ∈ B.edgesOf ⟨f,r⟩ := ⟨_,rfl⟩
    have n : (s x).val ∈ B.edgesOf ⟨f,r⟩ := by rw [t];exact ⟨_,rfl⟩
    exact (B.valid _).1.free m n (x := x.val)
      (Sym2.mem_iff_exists.mpr ⟨_,(r x).property⟩) (Sym2.mem_iff_exists.mpr ⟨_,(s x).property⟩)
  have c : f = g := by
    ext x
    exact congrArg Subtype.val ((B.locate.mp (r x).property).2.symm.trans
      ((congrArg B.rightEnd (a x)).trans (B.locate.mp (s x).property).2))
  subst g
  have h : r = s := funext fun x => Subtype.ext (a x)
  rw [h]

theorem route_exists (h : M ∈ B.assignments) : ∃ r, B.edgesOf r = M := by
  have b (x : B.X) : ∃ e ∈ M, B.leftEnd e = x := by
    obtain ⟨e,m,u⟩ := (B.sat_X x.property).mp (h.2 _ x.property)
    exact ⟨e,m,Subtype.ext u⟩
  choose f a c using b
  have i : Function.Injective (fun x => B.rightEnd (f x)) := by
    intro x y e
    have t := (B.free_iff.mp h.1.free).2 (a x) (a y) (congrArg Subtype.val e)
    exact (c x).symm.trans ((congrArg B.leftEnd t).trans (c y))
  refine ⟨⟨⟨_,i⟩,fun x => ⟨f x,B.locate.mpr ⟨c x,rfl⟩⟩⟩,?_⟩
  change range f = M
  refine Subset.antisymm (range_subset_iff.mpr a) ?_
  intro e m
  exact ⟨B.leftEnd e,(B.free_iff.mp h.1.free).1 (a _) m (congrArg Subtype.val (c _))⟩

theorem count_assignments : B.assignments.ncard = Nat.card B.Routes := by
  have k : B.assignments = range B.edgesOf :=
    Subset.antisymm (fun _ h => B.route_exists h) (range_subset_iff.mpr B.valid)
  rw [k,ncard_range_of_injective B.edges_inj]

theorem too_many [Finite V] (a : B.Y.ncard < B.X.ncard) : B.assignments = ∅ := by
  refine eq_empty_of_forall_notMem fun M h => ?_
  have i := B.hall_necessary h.1.free h.2 B.X (Subset.rfl)
  exact a.not_ge (i.trans (ncard_le_ncard (B.neighbors_Y Subset.rfl)))

end
end Xu.UGraph.Sides
