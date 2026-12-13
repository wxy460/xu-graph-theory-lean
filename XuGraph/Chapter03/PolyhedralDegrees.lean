import XuGraph.Chapter03.Polyhedral

namespace Xu.UGraph.Representation
open Finset
open scoped Classical
noncomputable section
variable {V E : Type*} {G : UGraph V E} [Fintype V] [Fintype E] [DecidableEq V]
    {R : G.PlaneGraph} {h k : ℕ}

theorem degreeClassSum {A : Type*} [Fintype A] (d : A → ℕ) (w : ℕ → ℤ) {m : ℕ}
    (l : ∀ a, 3 ≤ d a) (u : ∀ a, d a ≤ m) :
    (∑ i ∈ Icc 3 m, w i * (#{a | d a = i} : ℤ)) = ∑ a, w (d a) := by
  rw [← sum_by_class d w u]
  apply sum_subset (fun i hi => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2))
  intro i h b
  have f : univ.filter (fun a => d a = i) = ∅ := by
    apply eq_empty_of_forall_notMem
    exact fun a t => b (mem_Icc.mpr ⟨(mem_filter.mp t).2 ▸ l a,Nat.le_of_lt_succ (mem_range.mp h)⟩)
  simp [f]

theorem Polyhedral.handshakes [Fintype R.Face] (p : R.Polyhedral) :
    (∑ i ∈ Icc 3 G.maxDegree, (i : ℤ) * ((G.degreeClass i).card : ℤ)) = 2 * (G.size : ℤ) ∧
    (∑ i ∈ Icc 3 (2*G.size), (i : ℤ) * ((R.faceClass i).card : ℤ)) = 2 * (G.size : ℤ) := by
  have u (v : V) : G.degree v ≤ G.maxDegree := le_sup' G.degree (mem_univ v)
  unfold degreeClass faceClass
  rw [degreeClassSum G.degree (fun i => i) p.vertex u,degreeClassSum R.faceDegree
    (fun i => i) p.face R.degree_le_size,← Nat.cast_sum,← Nat.cast_sum,G.handshaking,R.face_degree_sum]
  norm_cast

theorem Polyhedral.balance [Fintype R.Face] (p : R.Polyhedral) :
    (∑ i ∈ Icc 3 (2*G.size), ((i : ℤ) - 4) * ((R.faceClass i).card : ℤ)) +
      (∑ i ∈ Icc 3 G.maxDegree, ((i : ℤ) - 4) * ((G.degreeClass i).card : ℤ)) = -8 := by
  have u (v : V) : G.degree v ≤ G.maxDegree := le_sup' G.degree (mem_univ v)
  unfold degreeClass faceClass
  rw [degreeClassSum G.degree (fun i => i-4) p.vertex u,degreeClassSum R.faceDegree
    (fun i => i-4) p.face R.degree_le_size,sum_sub_distrib,sum_sub_distrib,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_univ,card_univ,
    ← Nat.cast_sum,← Nat.cast_sum,G.handshaking,R.face_degree_sum]
  have a := p.euler
  rw [order,faceCount,Nat.card_eq_fintype_card] at a
  omega

theorem Plato.counts [Fintype R.Face] (p : R.Plato h k) :
    (R.faceClass h).card = R.faceCount ∧ (G.degreeClass k).card = G.order := by
  have a : ∀ x, G.degree x = k := p.2.1
  simp [degreeClass,faceClass,p.2.2,a,faceCount,Nat.card_eq_fintype_card,order]

theorem Plato.edges (p : R.Plato h k) :
    h * R.faceCount = 2 * G.size ∧ k * G.order = 2 * G.size :=
  ⟨R.all_degrees p.2.2,(mul_comm _ _).trans (G.regular_count p.2.1)⟩

theorem Plato.balance (p : R.Plato h k) :
    ((h : ℤ)-4) * R.faceCount + ((k : ℤ)-4) * G.order = -8 := by
  have a := congrArg (Nat.cast : ℕ → ℤ) p.edges.1
  have b := congrArg (Nat.cast : ℕ → ℤ) p.edges.2
  push_cast at a b
  rw [sub_mul,sub_mul,a,b]
  have := p.1.euler
  omega

theorem Plato.bounds (p : R.Plato h k) :
    3 ≤ h ∧ h ≤ 5 ∧ 3 ≤ k ∧ k ≤ 5 := by
  obtain ⟨U,u,v⟩ := p.1.small_face
  rw [p.2.2 U] at u v
  have lo := p.1.vertex G.vertices.some
  rw [p.2.1] at lo
  refine ⟨u,v,lo,?_⟩
  by_contra! a
  have b := Nat.mul_le_mul_right G.order a
  rw [p.edges.2] at b
  have z := R.edge_bound p.1.1 (by have := p.1.2.1;omega)
  omega

theorem Plato.triangles (p : R.Plato 3 k) : (6-k) * G.order = 12 := by
  rw [Nat.sub_mul,p.edges.2]
  have a := p.edges.1
  have b := p.1.euler
  omega

theorem Plato.squares (p : R.Plato 4 k) : (4-k) * G.order = 8 := by
  rw [Nat.sub_mul,p.edges.2]
  have a := p.edges.1
  have b := p.1.euler
  omega

theorem Plato.pentagons (p : R.Plato 5 k) : (10-3*k) * G.order = 20 := by
  rw [Nat.sub_mul,Nat.mul_assoc,p.edges.2]
  have a := p.edges.1
  have b := p.1.euler
  omega

end
end Xu.UGraph.Representation
