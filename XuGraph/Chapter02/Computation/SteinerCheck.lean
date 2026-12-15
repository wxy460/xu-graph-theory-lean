import XuGraph.Chapter02.Computation.SteinerOrder

namespace Xu.Complexity.Stack

open Function Polynomial
variable {A B : Type} {Γ : Context A} {Δ : Context B} {f g : A → Word}
  {s : Store} {i j k n m : ℕ} {b : Bool}
variable {u v : A → ℕ} {p : Polynomial ℕ} {r : B → A}
open scoped Classical
noncomputable section
variable {P Q : A → Prop}

def SteinerCheck (w y : Word) :=
  let n := field w 0
  let x := graphPart w n
  let z := terminalPart w n
  let k := boundPart w n
  GraphBits x n ∧ z.length = n ∧ packTree n x z k = w ∧
    TreeOrder n k x z (chosen (y.take ((k+1)*n)) n)

theorem steiner_algorithm (a : Calc Γ f) (b : Calc Γ g) :
    Test Γ (fun i => SteinerCheck (f i) (g i)) := by
  have c := a.fieldAt (.const 0)
  have x := a.graphPartOf c
  have z := a.terminalsOf c
  have d := a.boundOf c
  exact (x.graph c).and ((z.length.equal c).and
    (((c.packOf x z d).equal a).and (tree_algorithm c d x z (b.take (d.succ.mul c)))))

theorem steiner_correct (w : Word) :
    w ∈ steinerLanguage ↔ ∃ y : Word, y.length = w.length^2 ∧ SteinerCheck w y := by
  constructor
  · rintro ⟨n,m,G,S,k,s,_,rfl,F,a,b⟩
    obtain ⟨o,u,v,i,t⟩ := unpack_steiner G S k
    obtain ⟨p,j⟩ := (tree_order_iff G S k).mpr (connection_of_steiner a b)
    obtain ⟨y,e,h⟩ := tree_matrix j t
    refine ⟨y,e,?_⟩
    simp only [SteinerCheck,o,u,v,i]
    exact ⟨graphBits_iff.mpr ⟨_,G,s,rfl⟩,flags_length S,(pack_steiner G S k).symm,h⟩
  rintro ⟨y,_,h,l,e,p⟩
  let n := field w 0
  let S : Set (Fin n) := {v | (terminalPart w n)[v.val]? = some true}
  let k := boundPart w n
  obtain ⟨m,G,s,t⟩ := graphBits_iff.mp h
  have j : flags S = terminalPart w n := flags_of_word l
  have c : SmallConnection G S k := (tree_order_iff G S k).mp (by
    rw [t,j];exact ⟨_,p⟩)
  refine ⟨n,m,G,S,k,s,c.1,?_,connection_iff.mp c⟩
  rw [pack_steiner,t,j]
  exact e

theorem steiner_np : NP steinerLanguage :=
  np_of_check (X^2) SteinerCheck (fun h l => steiner_algorithm h l)
    (by simpa only [eval_pow,eval_X] using steiner_correct)

theorem encoded_tree {G : UGraph (Fin n) (Fin m)} (s : G.Simple) (S : Set (Fin n)) (k : ℕ) :
    encodeSteiner G S k ∈ steinerLanguage ↔ SmallConnection G S k := by
  constructor
  · intro h
    obtain ⟨y,_,c⟩ := (steiner_correct _).mp h
    obtain ⟨o,u,v,i,_⟩ := unpack_steiner G S k
    simp only [SteinerCheck,o,u,v,i] at c
    exact (tree_order_iff G S k).mp ⟨_,c.2.2.2⟩
  exact fun h => ⟨n,m,G,S,k,s,h.1,rfl,connection_iff.mp h⟩


end

end Xu.Complexity.Stack
