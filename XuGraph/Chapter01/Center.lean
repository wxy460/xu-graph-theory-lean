import XuGraph.Chapter01.Diameter
import XuGraph.Chapter01.Operations

namespace Xu.UGraph
variable {V E : Type*} (G : UGraph V E)

noncomputable def eccentricity (x : V) := ⨆ y, G.distance x y

noncomputable def radius := ⨅ x, G.eccentricity x

def Central (x : V) := G.eccentricity x = G.radius

theorem center_nonempty : {x | G.Central x}.Nonempty :=
  csInf_mem (Set.range_nonempty_iff_nonempty.mpr G.vertices)

def center := Subgraph.induced G.Inc {x | G.Central x} G.center_nonempty

theorem distance_le_eccentricity (x y : V) : G.distance x y ≤ G.eccentricity x :=
  le_iSup _ y

theorem eccentricity_le {x : V} {d : ℕ∞} :
    G.eccentricity x ≤ d ↔ ∀ y, G.distance x y ≤ d := iSup_le_iff

theorem diameter_eccentricity : G.diameter = ⨆ x, G.eccentricity x := rfl

theorem radius_bounds : G.radius ≤ G.diameter ∧ G.diameter ≤ 2 * G.radius := by
  obtain ⟨u,hu⟩ := G.center_nonempty
  have eq : G.eccentricity u = G.radius := hu
  rw [← eq]
  refine ⟨le_iSup G.eccentricity u,?_⟩
  rw [two_mul]
  apply Chain.diameter_le.mpr
  intro x y
  exact (Chain.triangle _ x u y).trans
    (add_le_add ((G.distance_symm x u).trans_le (G.distance_le_eccentricity u x))
      (G.distance_le_eccentricity u y))

theorem eccentricity_adjacent {x y : V} (a : G.Adj x y) :
    G.eccentricity x ≤ G.eccentricity y + 1 ∧ G.eccentricity y ≤ G.eccentricity x + 1 :=
  ⟨G.eccentricity_le.mpr fun z => (G.adjacent_distance a z).1.trans
    (add_le_add_left (G.distance_le_eccentricity y z) _),
   G.eccentricity_le.mpr fun z => (G.adjacent_distance a z).2.trans
    (add_le_add_left (G.distance_le_eccentricity x z) _)⟩

theorem level_lower_bound (l : V → ℕ) (step : ∀ x y, G.Adj x y → l x ≤ l y + 1) (x y : V) :
    ((l x - l y : ℕ) : ℕ∞) ≤ G.distance x y := by
  apply le_iInf
  intro p
  rw [ENat.coe_le_coe]
  induction p with
  | nil => simp
  | @cons a b c e h p ih =>
    have := step a b ⟨e,h⟩
    change _ ≤ p.length + 1
    omega

def centerExtension : UGraph (V ⊕ (Bool × Bool)) (E ⊕ (V × Bool) ⊕ Bool) where
  vertices := G.vertices.map Sum.inl
  ends
    | .inl e => (G.ends e).map Sum.inl
    | .inr (.inl (x,b)) => s(.inl x,.inr (b,false))
    | .inr (.inr b) => s(.inr (b,false),.inr (b,true))

private def coordinate (b : Bool) : V ⊕ (Bool × Bool) → ℕ
  | .inl _ => 2
  | .inr (i,t) => if i = b then (if t then 4 else 3) else (if t then 0 else 1)

private theorem lipschitz (b : Bool) :
    ∀ u v, G.centerExtension.Adj u v → coordinate b u ≤ coordinate b v + 1 := by
  intro u v h
  obtain ⟨e,r⟩ := h
  rcases e with e | (⟨x,i⟩ | i)
  · change (G.ends e).map Sum.inl = s(u,v) at r
    generalize G.ends e = p at r
    induction p using Sym2.inductionOn with
    | _ a c =>
      rcases Sym2.eq_iff.mp r with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [coordinate]
  · rcases Sym2.eq_iff.mp r with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      cases i <;> cases b <;> simp [coordinate]
  · rcases Sym2.eq_iff.mp r with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      cases i <;> cases b <;> simp [coordinate]

theorem center_eccentricity (x : V) : G.centerExtension.eccentricity (.inl x) = 2 := by
  have near (a : V) (b : Bool) :
      G.centerExtension.distance (.inl a) (.inr (b,false)) ≤ 1 :=
    Chain.distance_one.mpr (.inr ⟨.inr (.inl (a,b)),rfl⟩)
  have arm (b : Bool) :
      G.centerExtension.distance (.inr (b,false)) (.inr (b,true)) ≤ 1 :=
    Chain.distance_one.mpr (.inr ⟨.inr (.inr b),rfl⟩)
  refine le_antisymm (G.centerExtension.eccentricity_le.mpr ?_) ?_
  · rintro (y | ⟨b,t⟩)
    · rw [show (2 : ℕ∞) = 1+1 by norm_num]
      exact (Chain.triangle _ _ (Sum.inr (false,false) : V ⊕ (Bool × Bool)) _).trans (add_le_add (near x false)
        ((G.centerExtension.distance_symm _ _).trans_le (near y false)))
    · cases t
      · exact (near x b).trans (by norm_num)
      · rw [show (2 : ℕ∞) = 1+1 by norm_num]
        exact (Chain.triangle _ _ (Sum.inr (b,false) : V ⊕ (Bool × Bool)) _).trans (add_le_add (near x b) (arm b))
  · have h := G.centerExtension.level_lower_bound _ (G.lipschitz true) (.inl x) (.inr (false,true))
    exact (show (2 : ℕ∞) ≤ _ by simpa [coordinate] using h).trans
      (G.centerExtension.distance_le_eccentricity _ _)

theorem center_outer (b t : Bool) : 2 < G.centerExtension.eccentricity (.inr (b,t)) := by
  have h := G.centerExtension.level_lower_bound _ (G.lipschitz b) (.inr (b,t)) (.inr (!b,true))
  apply lt_of_lt_of_le _ (h.trans (G.centerExtension.distance_le_eccentricity _ _))
  cases b <;> cases t <;> norm_num [coordinate]

theorem extension_radius : G.centerExtension.radius = 2 := by
  obtain ⟨x⟩ := G.vertices
  refine le_antisymm ((iInf_le G.centerExtension.eccentricity (.inl x)).trans_eq
    (G.center_eccentricity x)) (le_iInf ?_)
  rintro (a | ⟨b,t⟩)
  · exact (G.center_eccentricity a).ge
  · exact (G.center_outer b t).le

theorem extension_center (x : V ⊕ (Bool × Bool)) :
    G.centerExtension.Central x ↔ ∃ y : V, x = .inl y := by
  rw [Central,G.extension_radius]
  rcases x with x | ⟨b,t⟩
  · simp [G.center_eccentricity]
  · simp [(G.center_outer b t).ne']

theorem extension_connected : G.centerExtension.Connected := by
  obtain ⟨x⟩ := G.vertices
  have near (y : V ⊕ (Bool × Bool)) :
      Relation.ReflTransGen G.centerExtension.Adj (.inl x) y := by
    have a := G.centerExtension.distance_le_eccentricity (.inl x) y
    rw [G.center_eccentricity] at a
    obtain ⟨p⟩ := Chain.distance_finite.mp (ne_top_of_le_ne_top (by norm_num) a)
    exact p.reach
  exact fun u v => (Relation.ReflTransGen.symmetric (r := G.centerExtension.Adj)
    (fun _ _ a => G.centerExtension.adj_symm a) (near u)).trans (near v)

theorem center_edges (e : E ⊕ (V × Bool) ⊕ Bool) :
    e ∈ G.centerExtension.center.edges ↔ ∃ a : E, e = .inl a := by
  change (∀ x, G.centerExtension.Inc e x → G.centerExtension.Central x) ↔ _
  constructor
  · intro h
    rcases e with e | (⟨x,b⟩ | b)
    · exact ⟨e,rfl⟩
    · obtain ⟨v,he⟩ := (G.extension_center _).mp (h (.inr (b,false)) (Sym2.mem_mk_right ..))
      cases he
    · obtain ⟨v,he⟩ := (G.extension_center _).mp (h (.inr (b,false)) (Sym2.mem_mk_left ..))
      cases he
  · rintro ⟨a,rfl⟩ x hx
    apply (G.extension_center _).mpr
    change x ∈ (G.ends a).map Sum.inl at hx
    generalize G.ends a = p at hx
    induction p using Sym2.inductionOn with
    | _ u v =>
      rw [Sym2.map_mk,Sym2.mem_iff] at hx
      exact hx.elim (fun e => ⟨u,e⟩) (fun e => ⟨v,e⟩)

theorem center_representation :
    G.Isomorphic (G.centerExtension.restrict G.centerExtension.center) := by
  let v : V → G.centerExtension.center.verts :=
    fun x => ⟨.inl x,(G.extension_center _).mpr ⟨x,rfl⟩⟩
  let f : E → G.centerExtension.center.edges :=
    fun a => ⟨.inl a,(G.center_edges _).mpr ⟨a,rfl⟩⟩
  have vb : Function.Bijective v := by
    refine ⟨fun _ _ h => Sum.inl.inj (congrArg Subtype.val h),?_⟩
    rintro ⟨x,hx⟩
    obtain ⟨u,rfl⟩ := (G.extension_center x).mp hx
    exact ⟨u,rfl⟩
  have fb : Function.Bijective f := by
    refine ⟨fun _ _ h => Sum.inl.inj (congrArg Subtype.val h),?_⟩
    rintro ⟨e,he⟩
    obtain ⟨a,rfl⟩ := (G.center_edges e).mp he
    exact ⟨a,rfl⟩
  refine ⟨⟨Equiv.ofBijective _ vb,Equiv.ofBijective _ fb,fun a => ?_⟩⟩
  apply Sym2.map.injective Subtype.val_injective
  rw [restrict_ends,Sym2.map_map]
  rfl

end Xu.UGraph
