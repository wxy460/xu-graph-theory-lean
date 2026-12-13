import XuGraph.Chapter06.KempeAudit

namespace Xu.KempeAudit
open UGraph

structure Trial (V E : Type) where
  edges : E → V × V
  points : V → Grid.Point
  u : V
  a : V
  b : V
  d : V
  r : V
  s : V
  conflict : E
  initial : V → Fin 4
  first : V → Fin 4
  both : V → Fin 4
  second : V → Fin 4
  final : V → Fin 4
  br : List E
  bs : List E
  ar : List E
  ds : List E
  fresh : List E

namespace Trial
variable {V E : Type} [Nonempty V] [DecidableEq V] (D : Trial V E)

abbrev G := Grid.graph D.edges

def neighbors := [D.a,D.b,D.d,D.r,D.s]

abbrev Ring :=
  D.u ∉ D.neighbors ∧ D.neighbors.Nodup ∧
  D.neighbors.map D.initial = [1,0,1,3,2] ∧
  (∀ e, (D.edges e).1 = D.u → (D.edges e).2 ∈ D.neighbors) ∧
  (∀ e, (D.edges e).2 = D.u → (D.edges e).1 ∈ D.neighbors) ∧
  (∀ v ∈ D.neighbors, ∃ e, D.edges e = (D.u,v) ∨ D.edges e = (v,D.u))

abbrev Chains :=
  Valid D.edges D.u D.initial D.b D.r D.br ∧ D.r ∈ reached D.edges D.b D.br ∧
  Valid D.edges D.u D.initial D.b D.s D.bs ∧ D.s ∈ reached D.edges D.b D.bs ∧
  Valid D.edges D.u D.initial D.a D.r D.ar ∧ D.r ∉ reached D.edges D.a D.ar ∧
  Valid D.edges D.u D.initial D.d D.s D.ds ∧ D.s ∉ reached D.edges D.d D.ds ∧
  ∀ v, v ∈ reached D.edges D.a D.ar → v ∉ reached D.edges D.d D.ds

abbrev Changes :=
  Partial D.edges D.u D.initial ∧
  (∀ i, D.first i = change D.edges D.initial D.a D.r D.ar i) ∧
  (∀ i, D.both i = if i ∈ reached D.edges D.a D.ar then D.first i
                   else change D.edges D.initial D.d D.s D.ds i) ∧
  (∀ v ∈ D.neighbors, D.both v ≠ 1) ∧
  (∀ e, (D.edges e).1 ≠ D.u → (D.edges e).2 ≠ D.u →
    (D.both (D.edges e).1 = D.both (D.edges e).2 ↔ e = D.conflict)) ∧
  (D.edges D.conflict).1 ≠ D.u ∧ (D.edges D.conflict).2 ≠ D.u ∧
  D.both (D.edges D.conflict).1 = 1 ∧
  Valid D.edges D.u D.first D.d D.s D.fresh ∧
  (∀ i, D.second i = change D.edges D.first D.d D.s D.fresh i) ∧
  (∀ e, D.final (D.edges e).1 ≠ D.final (D.edges e).2)

omit [DecidableEq V] in
theorem ring_neighbors (h : D.Ring) (x : V) : D.G.Adj D.u x ↔ x ∈ D.neighbors := by
  obtain ⟨_,_,_,l,r,m⟩ := h
  constructor
  · rintro ⟨e,t⟩
    rcases Sym2.eq_iff.mp t with ⟨i,j⟩|⟨i,j⟩
    · exact j ▸ l e i
    exact i ▸ r e j
  intro a
  obtain ⟨e,p|p⟩ := m x a
  · exact ⟨e,by change s((D.edges e).1,(D.edges e).2) = _;rw [p]⟩
  exact ⟨e,by change s((D.edges e).1,(D.edges e).2) = _;rw [p];exact Sym2.eq_swap⟩

def branch (f : V → Fin 4) (x y : V) := D.G.island (twoColors D.u f (f x) (f y)) x

open scoped Classical in
def Obstruction :=
  D.G.Simple ∧ D.G.Planar ∧ D.G.ProperOn {D.u}ᶜ D.initial ∧
  D.r ∈ D.branch D.initial D.b D.r ∧ D.s ∈ D.branch D.initial D.b D.s ∧
  D.r ∉ D.branch D.initial D.a D.r ∧ D.s ∉ D.branch D.initial D.d D.s ∧
  Disjoint (D.branch D.initial D.a D.r) (D.branch D.initial D.d D.s) ∧
  D.first = D.G.interchange D.u D.initial D.a D.r ∧ D.G.ProperOn {D.u}ᶜ D.first ∧
  (∀ v, D.both v = if v ∈ D.branch D.initial D.a D.r then D.first v
     else D.G.interchange D.u D.initial D.d D.s v) ∧
  (∀ v, D.G.Adj D.u v → D.both v ≠ 1) ∧ ¬D.G.ProperOn {D.u}ᶜ D.both ∧
  D.second = D.G.interchange D.u D.first D.d D.s ∧ D.G.ProperOn {D.u}ᶜ D.second ∧
  D.G.Proper 4 D.final

theorem obstruction (g : Grid.test D.edges D.points) (r : D.Ring) (k : D.Chains)
    (h : D.Changes) : D.Obstruction := by
  obtain ⟨br,t,bs,w,ar,p,ds,q,j⟩ := k
  obtain ⟨a,b,c,f,i,l,m,_,ds',z,y⟩ := h
  have v := partial_ok _ _ _ a
  have eq := (funext b).trans (is_swap _ _ _ _ _ ar)
  have eq' := (funext z).trans (is_swap _ _ _ _ _ ds')
  have v' : D.G.ProperOn {D.u}ᶜ D.first := eq.symm ▸ v.interchange D.a D.r
  refine ⟨Grid.simple g,(Grid.straight g).planar,v,
    (exact_component _ _ _ _ _ br _).mpr t,(exact_component _ _ _ _ _ bs _).mpr w,
    mt (exact_component _ _ _ _ _ ar _).mp p,mt (exact_component _ _ _ _ _ ds _).mp q,
    Set.disjoint_left.mpr (fun {x} u v =>
      j _ ((exact_component _ _ _ _ _ ar x).mp u) ((exact_component _ _ _ _ _ ds x).mp v)),
    eq,v',?_,fun x e => f x ((D.ring_neighbors r x).mp e),?_,eq',?_,total_ok _ _ y⟩
  · intro x
    simp only [branch,exact_component _ _ _ _ _ ar,c x,is_swap _ _ _ _ _ ds,G]
  · intro good
    exact good _ l _ m ⟨D.conflict,rfl⟩ ((i _ l m).mpr rfl)
  rw [eq']
  exact v'.interchange D.d D.s

end Trial
end Xu.KempeAudit
