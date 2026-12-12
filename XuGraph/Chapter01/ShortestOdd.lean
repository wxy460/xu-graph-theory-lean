import XuGraph.Chapter01.BipartiteCriterion
import XuGraph.Chapter01.ChainMap

namespace Xu
variable {V E : Type*} {R : E → V → V → Prop} {x y z : V}
namespace Chain

theorem split_vertex (p : Chain R x y) (m : z ∈ p.vertices) :
    ∃ l : Chain R x z, ∃ r : Chain R z y, p = l.append r := by
  induction p with
  | nil =>
    obtain rfl := List.mem_singleton.mp m
    exact ⟨.nil _,.nil _,rfl⟩
  | cons e h p ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨.nil _,.cons e h p,rfl⟩
    obtain ⟨l,r,rfl⟩ := ih m
    exact ⟨.cons e h l,r,rfl⟩

theorem odd_subcycle {ends : E → Sym2 V} (ok : Compatible R ends)
    (p : Chain R x x) (odd : Odd p.length) :
    ∃ a, ∃ q : Chain R a a, q.OddCycle ∧ q.length ≤ p.length := by
  obtain ⟨L,red,perm⟩ := p.decompose
  rw [length,perm.length_eq] at odd ⊢
  clear perm
  induction L with
  | nil => exact (Nat.not_even_iff_odd.mpr odd ⟨0,rfl⟩).elim
  | cons c cs ih =>
    rw [List.flatMap_cons,List.length_append] at odd ⊢
    by_cases ev : Even c.walk.length
    · have tailOdd : Odd (cs.flatMap LoopPart.edges).length := by
        rw [← Nat.not_even_iff_odd] at odd ⊢
        exact fun h => odd (ev.add h)
      obtain ⟨a,q,h,l⟩ := ih tailOdd (fun b m => red b (List.mem_cons_of_mem _ m))
      exact ⟨a,q,h,l.trans (Nat.le_add_left _ _)⟩
    obtain ⟨pos,nd⟩ := red c List.mem_cons_self
    have n : c.walk.length ≠ 2 := fun e => ev (e ▸ even_two)
    exact ⟨c.base,c.walk,⟨c.walk.reduced_cycle ok nd pos n,Nat.not_even_iff_odd.mp ev⟩,
      Nat.le_add_right _ _⟩

def ShortestOdd (p : Chain R x x) :=
  p.OddCycle ∧ ∀ ⦃v⦄ (q : Chain R v v), Odd q.length → p.length ≤ q.length

theorem exists_shortest_odd {ends : E → Sym2 V} (ok : Compatible R ends) (has : HasOddCycle R) :
    ∃ a, ∃ p : Chain R a a, p.ShortestOdd := by
  classical
  obtain ⟨x,w,hw⟩ := has
  have ex : ∃ n, ∃ u, ∃ p : Chain R u u, p.OddCycle ∧ p.length = n := ⟨_,x,w,hw,rfl⟩
  obtain ⟨u,p,hp,l⟩ := Nat.find_spec ex
  refine ⟨u,p,hp,?_⟩
  intro v q h
  obtain ⟨a,r,hr,le⟩ := q.odd_subcycle ok h
  exact l.trans_le ((Nat.find_min' ex ⟨a,r,hr,rfl⟩).trans le)

end Chain

namespace UGraph
variable (G : UGraph V E) {w a b c : V}

theorem shortest_odd [Nontrivial V] (h : ¬ G.Bipartite) :
    ∃ u, ∃ p : G.Walk u u, p.ShortestOdd :=
  Chain.exists_shortest_odd (ends := G.ends) (fun _ _ _ e => e)
    (by_contra fun no => h (G.bipartite_iff_no_odd.mpr ⟨inferInstance,no⟩))

private theorem odd_segment (p : G.Walk x x) (hp : p.ShortestOdd)
    (q : G.Walk a b) (ab : a ≠ b) (u : G.Adj w a) (v : G.Adj w b) :
    0 < q.length ∧ (Odd q.length → p.length ≤ q.length+2) := by
  refine ⟨Nat.pos_of_ne_zero (fun h => ab (q.zero_endpoints h)),?_⟩
  obtain ⟨e,he⟩ := u
  obtain ⟨f,hf⟩ := v
  let r : G.Walk b b := .cons f (hf.trans Sym2.eq_swap) (.cons e he q)
  exact fun h => hp.2 r (h.add_even even_two)

private theorem three_segments (p : G.Walk x x) (hp : p.ShortestOdd) (long : 5 ≤ p.length)
    (l : G.Walk a b) (m : G.Walk b c) (r : G.Walk c a)
    (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) (u : G.Adj w a) (v : G.Adj w b) (t : G.Adj w c)
    (len : l.length + m.length + r.length = p.length) : False := by
  have L := G.odd_segment p hp l ab u v
  have M := G.odd_segment p hp m bc v t
  have R := G.odd_segment p hp r ca t u
  have odd := hp.1.2
  simp only [Nat.odd_iff] at L M R odd
  omega

theorem shortest_odd_neighbors (p : G.Walk x x) (hp : p.ShortestOdd) (long : 5 ≤ p.length)
    (ma : a ∈ p.vertices) (mb : b ∈ p.vertices) (mc : c ∈ p.vertices)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (u : G.Adj w a) (v : G.Adj w b) (t : G.Adj w c) : False := by
  obtain ⟨i,j,ij⟩ := p.split_vertex ma
  have rot (z : V) (m : z ∈ p.vertices) : z ∈ (j.append i).vertices := by
    rw [ij,Chain.mem_append] at m
    exact (j.mem_append i z).mpr m.symm
  obtain ⟨q,r,qr⟩ := (j.append i).split_vertex (rot b mb)
  have total : q.length + r.length = p.length := by
    rw [ij,← Chain.append_length,← qr,Chain.append_length,Chain.append_length,add_comm]
  have m := rot c mc
  rw [qr,Chain.mem_append] at m
  rcases m with m|m
  · obtain ⟨l,s,eq⟩ := q.split_vertex m
    rw [eq,Chain.append_length] at total
    exact G.three_segments p hp long l s r ac bc.symm ab.symm u t v total
  obtain ⟨l,s,eq⟩ := r.split_vertex m
  rw [eq,Chain.append_length,← add_assoc] at total
  exact G.three_segments p hp long q l s ab bc ac.symm u v t total

end UGraph
end Xu
