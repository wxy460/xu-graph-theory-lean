import XuGraph.Chapter01.WhitneyStars

namespace Xu.UGraph.Whitney
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F}

def edgeOnly : UGraph (Fin 2) Unit := ⟨inferInstance,fun _ => s(0,1)⟩

def withIsolate : UGraph (Fin 3) Unit := ⟨inferInstance,fun _ => s(0,1)⟩

theorem isolated_exception :
    edgeOnly.Simple ∧ withIsolate.Simple ∧ edgeOnly.size = 1 ∧ withIsolate.size = 1 ∧
    Nonempty (edgeOnly.line ≃g withIsolate.line) ∧ ¬ edgeOnly.Isomorphic withIsolate := by
  have l : edgeOnly.Simple := ⟨by intro e;unfold Loop;decide +revert,fun _ _ _ => Subsingleton.elim _ _⟩
  have r : withIsolate.Simple := ⟨by intro e;unfold Loop;decide +revert,fun _ _ _ => Subsingleton.elim _ _⟩
  refine ⟨l,r,by decide,by decide,⟨⟨Equiv.refl _,?_⟩⟩,fun h => ?_⟩
  · intro a b
    cases a
    cases b
    exact iff_of_false (withIsolate.line.loopless.irrefl _) (edgeOnly.line.loopless.irrefl _)
  · exact (by decide : edgeOnly.order ≠ withIsolate.order) (iso_counts h).1

theorem closed_cover (c : G.Connected) (P : V → Prop) (x : V) (hx : P x)
    (step : ∀ ⦃e u v⦄, G.ends e = s(u,v) → P u → P v) (y : V) : P y := by
  have r := c x y
  induction r with
  | refl => exact hx
  | tail _ adj ih =>
    obtain ⟨e,h⟩ := adj
    exact step h ih

theorem iso_of_small [Subsingleton E] (s : G.Simple) (t : H.Simple) (c : G.Connected)
    (d : H.Connected) (i : G.line ≃g H.line) : G.Isomorphic H := by
  classical
  haveI : Subsingleton F := i.surjective.subsingleton
  cases isEmpty_or_nonempty E with
  | inl empty =>
    obtain ⟨x⟩ := G.vertices
    obtain ⟨y⟩ := H.vertices
    have l := closed_cover c (fun a => x = a) x rfl (fun {e} => (empty.false e).elim)
    have r := closed_cover d (fun b => y = b) y rfl
      (fun {e} => (empty.false (i.symm e)).elim)
    let v : V ≃ W := ⟨fun _ => y,fun _ => x,l,r⟩
    exact ⟨⟨v,i.toEquiv,fun e => (empty.false e).elim⟩⟩
  | inr has =>
    obtain ⟨a⟩ := has
    haveI : Nonempty E := ⟨a⟩
    haveI : Nonempty F := ⟨i a⟩
    obtain ⟨x,y,xy,e⟩ := endpoints s a
    obtain ⟨u,v,uv,h⟩ := endpoints t (i a)
    have all (z : V) : z = x ∨ z = y := by
      obtain ⟨b,hb⟩ := touches c z
      unfold Inc at hb
      rwa [Subsingleton.elim b a,e,Sym2.mem_iff] at hb
    have all' (w : W) : w = u ∨ w = v := by
      obtain ⟨b,hb⟩ := touches d w
      unfold Inc at hb
      rwa [Subsingleton.elim b (i a),h,Sym2.mem_iff] at hb
    let f : V ≃ W := ⟨fun z => if z = x then u else v,fun w => if w = u then x else y,
      fun z => by rcases all z with rfl|rfl <;> simp [Ne.symm xy,Ne.symm uv],
      fun w => by rcases all' w with rfl|rfl <;> simp [Ne.symm xy,Ne.symm uv]⟩
    refine ⟨⟨f,i.toEquiv,?_⟩⟩
    intro b
    rw [Subsingleton.elim b a,e]
    change H.ends (i a) = _
    simp [h,f,Ne.symm xy]

end Xu.UGraph.Whitney
