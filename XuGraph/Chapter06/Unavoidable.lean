import XuGraph.Chapter06.DiskPattern

namespace Xu.UGraph
open Set
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {k m : ℕ}
  {x y z : V} {e f : E}

namespace DiskPattern

variable {n : ℕ} {r : V} {l : List V}

def Ring (G : UGraph V E) (r : V) (a : WheelIndex n → V) :=
  Function.Injective a ∧ (∀ v, G.Adj r v ↔ v ∈ range a) ∧ ∀ i, G.Adj (a i) (a (i+1))

theorem ring_of_belt (b : Fary.Belt G r l) (t : l.length = n+3) :
    ∃ a : WheelIndex n → V, Ring G r a := by
  let a : WheelIndex n → V := fun i => l.get (i.cast t.symm)
  refine ⟨a,fun i j h => Fin.ext (congrArg (@Fin.val l.length) (List.nodup_iff_injective_get.mp b.nd h)),?_,?_⟩
  · intro v
    rw [← b.mem,List.mem_iff_get]
    exact ⟨fun ⟨i,h⟩ => ⟨i.cast t,h⟩,fun ⟨i,h⟩ => ⟨i.cast t.symm,h⟩⟩
  intro i
  by_cases h : i = Fin.last (n+2)
  · have f : i.val = n+2 := by rw [h,Fin.val_last]
    have q : (i+1).val = 0 := by rw [Fin.val_add_one,if_pos h]
    apply b.endEdge
    · rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)]
      exact congrArg some (congrArg l.get (Fin.ext q.symm))
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)]
    exact congrArg some (congrArg l.get (Fin.ext (by change l.length-1 = i.val;omega)))
  have f : i.val ≠ n+2 := fun u => h (Fin.ext u)
  have q : (i+1).val = i.val+1 := by rw [Fin.val_add_one,if_neg h]
  have e : a (i+1) = l[i.val+1]'(by have := i.isLt;unfold WheelIndex at *;omega) :=
    congrArg l.get (Fin.ext q)
  rw [e]
  exact List.isChain_iff_getElem.mp b.chain i.val (by have := i.isLt;unfold WheelIndex at *;omega)

theorem round_iff (s : G.Simple) :
    (round n).Occurs G ↔ ∃ (r : V) (a : WheelIndex n → V), Ring G r a := by
  constructor
  · rintro ⟨f,g,h,k⟩
    change (wheel n).Preserves G f g at h
    refine ⟨f none,fun i => f (some i),fun _ _ p => Option.some.inj (f.injective p),?_,?_⟩
    · intro v
      constructor
      · intro m
        obtain ⟨_|j,w,u⟩ := k none ((center n _).mpr rfl) v m
        · exact (distinct_adj (Wheel.simple n) w rfl).elim
        exact ⟨j,u⟩
      rintro ⟨j,rfl⟩
      exact h.adj ((cycleGraph _).apex_link _)
    exact fun i => h.adj ⟨Sum.inl i,rfl⟩
  rintro ⟨r,a,p,b,c⟩
  have link (i) := (b (a i)).mpr ⟨i,rfl⟩
  let f : Option (WheelIndex n) ↪ V := ⟨fun v => v.elim r a,by
    rintro (_|i) (_|j) q
    · rfl
    · exact (distinct_adj s (link j) q).elim
    · exact (distinct_adj s (link i) q.symm).elim
    exact congrArg some (p q)⟩
  have t : ∀ x y, (wheel n).Adj x y → G.Adj (f x) (f y) := by
    rintro u v ⟨e|i,z⟩
    · change s(some e,some (e+1)) = s(u,v) at z
      rcases Sym2.eq_iff.mp z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact c e
      exact G.adj_symm (c e)
    change s(none,some i) = s(u,v) at z
    rcases Sym2.eq_iff.mp z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact link i
    exact G.adj_symm (link i)
  obtain ⟨g,h⟩ := preserves_of_adj (Wheel.simple n) f t
  refine ⟨f,g,h,fun u w v d => ?_⟩
  obtain rfl := (center n u).mp w
  obtain ⟨j,pj⟩ := (b v).mp d
  exact ⟨some j,(cycleGraph _).apex_link _,pj⟩

theorem low_degree [Fintype V] [Fintype E] (m : G.MaximalPlanar) (a : 4 ≤ G.order) :
    ∃ n ≤ 2, (round n).Occurs G := by
  letI := G.vertices
  obtain ⟨r,_,l⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty G.degree
  have low : G.degree r ≤ 5 := l.symm.trans_le (m.2.1.min_degree m.1)
  have t := m.degree_three a r
  obtain ⟨w,k⟩ := Fary.get_belt m a r
  refine ⟨G.degree r-3,by omega,(round_iff m.1).mpr ⟨r,?_⟩⟩
  exact ring_of_belt k (by rw [k.size m.1];omega)

theorem unavoidable : Unavoidable collection 4 := by
  intro X A _ _ K h m
  obtain ⟨n,t,j⟩ := low_degree m h
  refine ⟨_,?_,j⟩
  simp only [collection,Finset.mem_insert,Finset.mem_singleton]
  interval_cases n <;> simp

theorem threshold (n : ℕ) : Unavoidable collection n ↔ 4 ≤ n := by
  constructor
  · intro t
    by_contra! h
    exact three_exception.2 (t _ (show n ≤ 3 by omega) three_exception.1)
  exact fun h _ _ _ _ K l m => unavoidable K (h.trans l) m

end DiskPattern

end

end Xu.UGraph
