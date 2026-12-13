import XuGraph.Chapter06.Vizing
import XuGraph.Chapter01.Cartesian
import XuGraph.Chapter01.WhitneyStars

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}

variable {H : UGraph W F}

theorem Simple.cartesian (s : G.Simple) (t : H.Simple) : (G.cartesian H).Simple := by
  constructor
  · rintro (⟨e,b⟩ | ⟨a,f⟩)
    · obtain ⟨x,y,n,h⟩ := Whitney.endpoints s e
      simp [Loop,UGraph.cartesian,h,n]
    obtain ⟨x,y,n,h⟩ := Whitney.endpoints t f
    simp [Loop,UGraph.cartesian,h,n]
  rintro (⟨e,b⟩ | ⟨a,f⟩) (⟨g,c⟩ | ⟨d,i⟩) w
  · obtain ⟨x,y,_,h⟩ := Whitney.endpoints s e
    obtain ⟨u,v,_,j⟩ := Whitney.endpoints s g
    simp [UGraph.cartesian,h,j] at w
    suffices e = g ∧ b = c by simp [this]
    exact ⟨s.2 (by rw [h,j,Sym2.eq_iff]; tauto),by tauto⟩
  · obtain ⟨x,y,n,h⟩ := Whitney.endpoints s e
    obtain ⟨u,v,_,j⟩ := Whitney.endpoints t i
    simp [UGraph.cartesian,h,j] at w
    grind
  · obtain ⟨x,y,_,h⟩ := Whitney.endpoints t f
    obtain ⟨u,v,n,j⟩ := Whitney.endpoints s g
    simp [UGraph.cartesian,h,j] at w
    grind
  obtain ⟨x,y,_,h⟩ := Whitney.endpoints t f
  obtain ⟨u,v,_,j⟩ := Whitney.endpoints t i
  simp [UGraph.cartesian,h,j] at w
  suffices a = d ∧ f = i by simp [this]
  exact ⟨by tauto,t.2 (by rw [h,j,Sym2.eq_iff]; tauto)⟩

theorem inc_horizontal (G : UGraph V E) (H : UGraph W F) (e : E) (b : W) (x : V) (y : W) :
    (G.cartesian H).Inc (.inl (e,b)) (x,y) ↔ G.Inc e x ∧ b = y := by
  simp [Inc,cartesian,Sym2.mem_map]

theorem inc_vertical (G : UGraph V E) (H : UGraph W F) (a : V) (f : F) (x : V) (y : W) :
    (G.cartesian H).Inc (.inr (a,f)) (x,y) ↔ H.Inc f y ∧ a = x := by
  simp [Inc,cartesian,Sym2.mem_map]

namespace ProductColor

def combine (p : 0 < m) (h : E → Fin (k+1)) (d : F → Fin m) (a : V → Fin (k+1)) :
    ProductEdges V W E F → Fin (k+m)
  | .inl (e,_) => ⟨(h e).val,by omega⟩
  | .inr (x,f) => ⟨if (d f).val = 0 then (a x).val else k + (d f).val,by split <;> omega⟩

theorem valid {h : E → Fin (k+1)} {d : F → Fin m} {a : V → Fin (k+1)}
    (p : 0 < m) (l : G.EdgeColoring (k+1) h) (r : H.EdgeColoring m d)
    (u : ∀ x, G.Missing univ h x (a x)) : (G.cartesian H).EdgeColoring (k+m) (combine p h d a) := by
  rintro (⟨e,b⟩ | ⟨v,f⟩) (⟨g,c⟩ | ⟨z,i⟩) ⟨n,⟨x,y⟩,I,J⟩ eq <;>
    simp only [inc_horizontal,inc_vertical] at I J <;>
    replace eq := congrArg Fin.val eq <;> simp only [combine,I.2,J.2] at eq
  · exact n (by rw [I.2,J.2,l.incident x I.1 J.1 (Fin.ext eq)])
  · exact u x (e:=e) trivial I.1 (Fin.ext (by split at eq <;> omega))
  · exact u x (e:=g) trivial J.1 (Fin.ext (by split at eq <;> omega))
  have w : d f = d i := Fin.ext (by split_ifs at eq <;> omega)
  exact n (by rw [I.2,J.2,r.incident y I.1 J.1 w])

end ProductColor

theorem simple_of_product (s : (G.cartesian H).Simple) : G.Simple := by
  obtain ⟨b⟩ := H.vertices
  constructor
  · intro e t
    apply s.1 (.inl (e,b))
    obtain ⟨⟨x,y⟩,h⟩ := Sym2.mk_surjective (G.ends e)
    simp [Loop,← h] at t
    simp [Loop,cartesian,← h,t]
  intro e f h
  have a := s.2 (a₁:=.inl (e,b)) (a₂:=.inl (f,b)) (by simp [cartesian,h])
  simpa using a

variable [Fintype V] [Fintype E] [DecidableEq V] [Fintype W] [Fintype F] [DecidableEq W]

theorem max_cartesian (G : UGraph V E) (H : UGraph W F) :
    (G.cartesian H).maxDegree = G.maxDegree + H.maxDegree := by
  apply le_antisymm
  · apply Finset.sup'_le (Finset.univ_nonempty_iff.mpr (G.cartesian H).vertices)
    rintro ⟨x,y⟩ _
    rw [cartesian_degree]
    exact Nat.add_le_add (G.degree_top _) (H.degree_top _)
  obtain ⟨x,_,e⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr G.vertices) G.degree
  obtain ⟨y,_,f⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr H.vertices) H.degree
  change G.maxDegree = _ at e
  change H.maxDegree = _ at f
  rw [e,f,← cartesian_degree]
  exact (G.cartesian H).degree_top _

theorem ClassOne.product [Nonempty F] (t : H.ClassOne) (s : G.Simple) :
    (G.cartesian H).ClassOne := by
  have j := Simple.cartesian s t.1
  refine ⟨j,le_antisymm ?_ (vizing j).1⟩
  rw [max_cartesian]
  obtain ⟨h,l⟩ := chiEdge_le.mp (vizing s).2
  obtain ⟨d,r⟩ := chiEdge_le.mp t.2.le
  have p : 0 < H.maxDegree := Nat.lt_of_le_of_lt (Nat.zero_le _) (d (Classical.arbitrary F)).isLt
  have a : ∀ x, ∃ i, G.Missing univ h x i := by
    intro x
    have b := missing_degree (G:=G) s.1 univ h x
    have u := G.degree_top x
    obtain ⟨i,w⟩ := Finset.card_pos.mp (show 0 < (G.omittedColors univ h x).card by omega)
    exact ⟨_,mem_omittedColors.mp w⟩
  choose f u using a
  exact chiEdge_le.mpr ⟨_,ProductColor.valid p l r u⟩

theorem ClassOne.product_iff [Nonempty F] (t : H.ClassOne) :
    (G.cartesian H).ClassOne ↔ G.Simple :=
  ⟨fun h => simple_of_product h.1,t.product⟩

end Xu.UGraph
