import XuGraph.Chapter01.ChainMap
import XuGraph.Chapter01.CubeDistance
import XuGraph.Chapter01.LineObstructions
import XuGraph.Chapter01.OddWalk

namespace Xu
variable {V E : Type*} {x y z u : V} {R : E → V → V → Prop}

theorem Chain.join_simple (p : Chain R x y) (q : Chain R z u) (hp : p.Simple) (hq : q.Simple)
    (dis : ∀ a ∈ p.vertices, ∀ b ∈ q.vertices, a ≠ b) (step : ∃ e, R e y z) :
    ∃ w : Chain R x u, w.Simple ∧ w.length = p.length + q.length + 1 := by
  obtain ⟨e,he⟩ := step
  refine ⟨p.append (.cons e he q),?_,?_⟩
  · have eq : (p.append (.cons e he q)).vertices = p.vertices ++ q.vertices := by
      rw [(p.append (.cons e he q)).first_tail,Chain.tail_append]
      change x :: (p.vertices.tail ++ q.vertices) = _
      rw [← List.cons_append,← p.first_tail]
    rw [Simple,eq]
    exact List.nodup_append.mpr ⟨hp,hq,dis⟩
  · rw [Chain.append_length]
    exact (Nat.add_assoc _ _ _).symm

namespace Cube
open UGraph
variable {n k : ℕ}
abbrev Bits (n : ℕ) := Fin n → Bool
abbrev graph (n : ℕ) := asGraph (cube n)

def layer (b : Bool) (v : Bits n) : Bits (n+1) := cubeProduct n (b,v)

theorem injective_layer (b : Bool) : Function.Injective (layer (n := n) b) :=
  fun _ _ e => congrArg Prod.snd ((cubeProduct n).injective e)

theorem across (b : Bool) (v : Bits n) : (graph (n+1)).Adj (layer b v) (layer (!b) v) :=
  (asGraph_adj _ _ _).mpr ((cubeProduct n).map_adj_iff.mpr
    (.inl ⟨(Bool.not_ne_self b).symm,rfl⟩))

theorem lift_walk (b : Bool) {v w : Bits n} (p : (graph n).Walk v w) (hp : p.Simple) :
    ∃ q : (graph (n+1)).Walk (layer b v) (layer b w),
      q.Simple ∧ q.length = p.length ∧ q.vertices = p.vertices.map (layer b) := by
  have step : ∀ ⦃e a c⦄, (graph n).step e a c → (graph (n+1)).Adj (layer b a) (layer b c) :=
    fun e a c h => (asGraph_adj _ _ _).mpr ((cubeProduct n).map_adj_iff.mpr
      (.inr ⟨(asGraph_adj (cube n) a c).mp ⟨e,h⟩,rfl⟩))
  obtain ⟨q,m,l⟩ := p.map_vertices (T := (graph (n+1)).step) (layer b) step
  exact ⟨q,show q.vertices.Nodup by rw [m];exact List.Nodup.map (injective_layer b) hp,l,m⟩

theorem layer_path (b : Bool) {v w z : Bits n} (p : (graph n).Walk v w) (q : (graph n).Walk w z)
    (hp : p.Simple) (hq : q.Simple) :
    ∃ r : (graph (n+1)).Walk (layer b v) (layer (!b) z),
      r.Simple ∧ r.length = p.length + q.length + 1 := by
  obtain ⟨l,hl,nl,ml⟩ := lift_walk b p hp
  obtain ⟨r,hr,nr,mr⟩ := lift_walk (!b) q hq
  rw [← nl,← nr]
  refine l.join_simple r hl hr ?_ (across b w)
  rw [ml,mr]
  intro a ha c hc e
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hc
  exact (Bool.not_ne_self b) (congrArg Prod.fst ((cubeProduct n).injective e.symm))

theorem path_length (v : Bits n) (lt : k < 2^n) :
    ∃ w, ∃ p : (graph n).Walk v w, p.Simple ∧ p.length = k := by
  induction n generalizing k with
  | zero =>
    rw [pow_zero] at lt
    exact ⟨v,.nil _,List.nodup_singleton _,(Nat.eq_zero_of_le_zero (by omega)).symm⟩
  | succ n ih =>
    obtain ⟨⟨b,x⟩,rfl⟩ := (cubeProduct n).surjective v
    by_cases small : k < 2^n
    · obtain ⟨w,p,hp,l⟩ := ih x small
      obtain ⟨q,hq,m,_⟩ := lift_walk b p hp
      exact ⟨_,q,hq,m.trans l⟩
    have pos : 0 < 2^n := by positivity
    rw [pow_succ] at lt
    obtain ⟨w,p,hp,l⟩ := ih (k := 2^n-1) x (by omega)
    obtain ⟨z,q,hq,m⟩ := ih (k := k-2^n) w (by omega)
    obtain ⟨r,hr,o⟩ := layer_path b p q hp hq
    exact ⟨_,r,hr,o.trans (by omega)⟩

theorem cycle_length (v : Bits (n+1)) (lo : 2 ≤ k) (hi : k ≤ 2^n) :
    Chain.CycleAt (graph (n+1)).step v (k+k) := by
  obtain ⟨⟨b,x⟩,rfl⟩ := (cubeProduct n).surjective v
  obtain ⟨w,p,hp,len⟩ := path_length (k := k-1) x (by omega)
  have flip : ∀ ⦃e a c⦄, (graph n).step e a c → (graph n).step e c a :=
    fun _ _ _ h => h.trans Sym2.eq_swap
  have nd : (p.reverse flip).Simple := by
    unfold Chain.Simple
    rw [p.reverse_vertices,List.nodup_reverse]
    exact hp
  have rev : (p.reverse flip).length = p.length := by
    rw [Chain.length,p.reverse_edges,List.length_reverse]
    rfl
  have joined := layer_path (!b) p (p.reverse flip) hp nd
  rw [Bool.not_not,rev] at joined
  obtain ⟨r,hr,m⟩ := joined
  change Chain.CycleAt (graph (n+1)).step (layer b x) (k+k)
  obtain ⟨e,he⟩ := across b x
  refine ⟨.cons e he r,Chain.cycle_cons (ends := (graph (n+1)).ends)
    (fun _ _ _ h => h) he r hr (by omega),?_⟩
  change r.length+1 = k+k
  omega

theorem vertex_even_pancyclic (n : ℕ) : Chain.VertexEvenPancyclic (graph n).step := by
  intro v m ev lo hi
  rw [cube_order] at hi
  obtain ⟨k,rfl⟩ := ev
  cases n with
  | zero => rw [pow_zero] at hi; omega
  | succ n =>
    rw [pow_succ] at hi
    exact cycle_length v (by omega) (by omega)

end Cube
end Xu
