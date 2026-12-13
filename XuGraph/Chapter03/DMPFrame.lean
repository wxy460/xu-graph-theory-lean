import XuGraph.Chapter03.DMPFork

namespace Xu.DMP
open Set
variable {r s t f g h : Route} {X Y A B P : Set ℕ} {x y : ℕ} {F : Set Route}

def Neighbors (r s t : Route) := Compatible r (nodes r ∩ nodes s) (nodes r ∩ nodes t)

theorem Neighbors.swap (a : Neighbors r s t) : Neighbors r t s := Compatible.symm a

structure Frame (F : Set Route) : Prop where
  agree : ∀ ⦃r s⦄, r ∈ F → s ∈ F → Agreement r s
  triple : ∀ ⦃r s t⦄, r ∈ F → s ∈ F → t ∈ F → r ≠ s → r ≠ t → s ≠ t → Neighbors r s t

theorem self_agree (r : Route) : Agreement r r := fun _ _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl

theorem Frame.two (a : Agreement r s) : Frame {r,s} := by
  constructor
  · rintro u v (rfl|rfl) (rfl|rfl)
    · exact self_agree _
    · exact a
    · exact a.symm
    exact self_agree _
  intro u v w i j k p q z
  simp only [mem_insert_iff,mem_singleton_iff] at i j k
  grind

theorem Frame.narrow (w : Frame (insert r F)) (j : r ∉ F)
    (a : Agreement r s) (o : ∀ t ∈ F, nodes s ∩ nodes t ⊆ nodes r) : Frame (insert s F) := by
  have b {t} (m : t ∈ F) : t ∈ insert r F := mem_insert_of_mem _ m
  have c {t} (m : t ∈ F) : r ≠ t := fun l => j (l.symm ▸ m)
  have nr := mem_insert r F
  have d {t} (m : t ∈ F) := a.symm.trans (w.agree nr (b m)) (o _ m)
  have k {t} (m : t ∈ F) : nodes t ∩ nodes s ⊆ nodes t ∩ nodes r :=
    fun _ i => ⟨i.1,o _ m ⟨i.2,i.1⟩⟩
  have l {t} (m : t ∈ F) : nodes s ∩ nodes t ⊆ nodes r ∩ nodes t :=
    fun _ i => ⟨o _ m i,i.2⟩
  constructor
  · rintro u v (rfl|i) (rfl|m)
    · exact self_agree _
    · exact d m
    · exact (d i).symm
    exact w.agree (b i) (b m)
  intro u v z i m n uv uz vz
  rcases i with rfl|i
  · have iv := m.resolve_left uv.symm
    have iz := n.resolve_left uz.symm
    have g := w.triple nr (b iv) (b iz) (c iv) (c iz) vz
    exact ((Compatible.mono g (l iv) (l iz))).change a
      (o _ iv) (o _ iz) inter_subset_left inter_subset_left
  rcases m with rfl|m
  · have iz := n.resolve_left vz.symm
    exact Compatible.mono (w.triple (b i) nr (b iz) (c i).symm uz (c iz)) (k i) (Subset.refl _)
  rcases n with rfl|n
  · exact Compatible.mono (w.triple (b i) (b m) nr uv (c i).symm (c m).symm)
      (Subset.refl _) (k i)
  exact w.triple (b i) (b m) (b n) uv uz vz

theorem Fork.frame (w : Fork r s t x y A B P) (f : Frame (insert r F)) (j : r ∉ F)
    (o : ∀ z ∈ F, P ∩ nodes z ⊆ nodes r) : Frame (insert s (insert t F)) := by
  have l {z} (m : z ∈ F) : nodes s ∩ nodes z ⊆ nodes r := by
    rw [w.first.cover]
    intro a k
    exact k.1.elim (fun i => w.parent.cover.symm ▸ (show a ∈ A ∪ B from .inl i))
      (fun i => o _ m ⟨i,k.2⟩)
  have k {z} (m : z ∈ F) : nodes t ∩ nodes z ⊆ nodes r := by
    rw [w.last.cover]
    intro a z
    exact z.1.elim (fun i => w.parent.cover.symm ▸ (show a ∈ A ∪ B from .inr i))
      (fun i => o _ m ⟨i,z.2⟩)
  have a := f.narrow j w.front (fun _ m => l m)
  have b := f.narrow j w.back (fun _ m => k m)
  have ss {z} (i : z ∈ F) : z ∈ insert s F := mem_insert_of_mem _ i
  have tt {z} (i : z ∈ F) : z ∈ insert t F := mem_insert_of_mem _ i
  have ns := mem_insert s F
  have nt := mem_insert t F
  have old {z} (i : z ∈ F) : Neighbors z s t := by
    have u : nodes z ∩ nodes s ⊆ A := fun _ h =>
      w.inter_first ▸ (show _ ∈ nodes r ∩ nodes s from ⟨l i ⟨h.2,h.1⟩,h.2⟩)
    have v : nodes z ∩ nodes t ⊆ B := fun _ h =>
      w.inter_last ▸ (show _ ∈ nodes r ∩ nodes t from ⟨k i ⟨h.2,h.1⟩,h.2⟩)
    exact (w.parent.good.mono u v).change (f.agree (mem_insert _ _) (mem_insert_of_mem _ i))
      (fun _ h => l i ⟨h.2,h.1⟩) (fun _ h => k i ⟨h.2,h.1⟩) inter_subset_left inter_subset_left
  have fst {z} (i : z ∈ F) : Neighbors s z t :=
    w.first.good.mono (fun _ h => w.inter_first ▸ (show _ ∈ nodes r ∩ nodes s from ⟨l i h,h.1⟩))
      (by rw [w.inter_both])
  have snd {z} (i : z ∈ F) : Neighbors t z s :=
    w.last.good.mono (fun _ h => w.inter_last ▸ (show _ ∈ nodes r ∩ nodes t from ⟨k i h,h.1⟩))
      (by rw [inter_comm,w.inter_both])
  constructor
  · rintro u v (rfl|rfl|i) (rfl|rfl|m)
    · exact self_agree _
    · exact w.across
    · exact a.agree ns (ss m)
    · exact w.across.symm
    · exact self_agree _
    · exact b.agree nt (tt m)
    · exact a.agree (ss i) ns
    · exact b.agree (tt i) nt
    exact a.agree (ss i) (ss m)
  intro u v z i m n uv uz vz
  rcases i with rfl|rfl|i
  · rcases m.resolve_left uv.symm with rfl|mv
    · exact (fst ((n.resolve_left uz.symm).resolve_left vz.symm)).swap
    rcases n.resolve_left uz.symm with rfl|n
    · exact fst mv
    exact a.triple ns (ss mv) (ss n) uv uz vz
  · rcases m with rfl|m
    · exact (snd ((n.resolve_left vz.symm).resolve_left uz.symm)).swap
    rcases n with rfl|n
    · exact snd (m.resolve_left uv.symm)
    exact b.triple nt m n uv uz vz
  rcases m with rfl|m
  · rcases n.resolve_left vz.symm with rfl|n
    · exact old i
    exact a.triple (ss i) ns (ss n) uv uz vz
  rcases n with rfl|n
  · rcases m with rfl|m
    · exact (old i).swap
    exact a.triple (ss i) (ss m) ns uv uz vz
  exact b.triple (tt i) m n uv uz vz

end Xu.DMP
