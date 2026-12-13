import XuGraph.Chapter03.DMPBundles

namespace Xu.DMP

abbrev Edge := ℕ × ℕ
abbrev Route := List ℕ

def edge (x y : ℕ) : Edge := (min x y,max x y)
def chain (p : Route) : List Edge := p.zipWith edge p.tail
def border (p : Route) := chain (p ++ p.take 1)
def simple (p : Route) : Bool := decide p.Nodup

structure Stage where
  faces : List Route
  left : List Edge
  deriving Repr, DecidableEq

def start (g : List Edge) (r : Route) : Option Stage :=
  let es := g.map fun e => edge e.1 e.2
  let c := border r
  if 3 ≤ r.length && simple r && decide c.Nodup && decide es.Nodup && es.all (fun e => e.1 != e.2) &&
      c.all es.contains then
    some ⟨[r,r.reverse],es.filter (fun e => !c.contains e)⟩
  else none

def shared (onRing : Route) (e f : Edge) : Bool :=
  ((!onRing.contains e.1) && (e.1 == f.1 || e.1 == f.2)) ||
  ((!onRing.contains e.2) && (e.2 == f.1 || e.2 == f.2))

def support (b : List Edge) : Route := (b.flatMap fun e => [e.1,e.2]).eraseDups

structure Branch where
  edges : List Edge
  pins : Route
  places : List ℕ
  deriving Repr, DecidableEq

def Stage.branches (s : Stage) : List Branch :=
  let v := s.faces.flatten.eraseDups
  (gather (shared v) s.left).map fun b =>
    let p := (support b).filter v.contains
    let u := s.faces.zipIdx.filterMap fun (f,i) =>
      if p.all f.contains then some i else none
    ⟨b,p,u⟩

def Stage.obstruction (s : Stage) : Option Branch :=
  s.branches.find? fun b => b.places.isEmpty

def cut (r p : Route) : Route × Route :=
  let h := fun v => v != p.headD 0
  let a := r.dropWhile h ++ r.takeWhile h
  let k := fun v => v != p.getLastD 0
  (a.takeWhile k ++ p.reverse.dropLast,p.dropLast ++ a.dropWhile k)

def Stage.insert (s : Stage) (p : Route) (i : ℕ) : Stage :=
  let (l,r) := cut (s.faces[i]?.getD []) p
  let es := chain p
  ⟨l :: r :: s.faces.eraseIdx i,s.left.filter (fun e => !es.contains e)⟩

def Stage.permit (s : Stage) (p : Route) (i : ℕ) : Bool :=
  let bs := s.branches
  let f := bs.any fun b => b.places.length == 1
  let es := chain p
  2 ≤ p.length && decide es.Nodup && simple p && p.tail.dropLast.all (fun v => !s.faces.flatten.contains v) &&
    bs.all (fun b => !b.places.isEmpty) &&
    bs.any fun b => (!f || b.places.length == 1) && b.places.contains i &&
      b.pins.contains (p.headD 0) && b.pins.contains (p.getLastD 0) && es.all b.edges.contains

abbrev Move := Route × ℕ

def Stage.run (s : Stage) : List Move → Option Stage
  | [] => some s
  | (p,i) :: rest =>
    if s.permit p i then (s.insert p i).run rest else none

structure Input where
  edges : List Edge
  ring : Route
  moves : List Move
  deriving Repr

def Input.finalStage (d : Input) : Option Stage :=
  (start d.edges d.ring).bind fun s => s.run d.moves

def Input.complete (d : Input) (faces : ℕ) : Bool :=
  d.finalStage.any fun s => s.left.isEmpty && (s.faces.length == faces) &&
    s.faces.all fun r => 3 ≤ r.length && simple r

def Input.blocked (d : Input) (e : Edge) : Bool :=
  d.finalStage.any fun s => s.branches.any fun b => b.edges.contains e && b.places.isEmpty

def Stage.history (s : Stage) : List Move → List Stage
  | [] => [s]
  | (p,i) :: rest => s :: (s.insert p i).history rest

def Input.history (d : Input) : List Stage :=
  ((start d.edges d.ring).map fun s => s.history d.moves).getD []

theorem permitted {s : Stage} {p : Route} {i : ℕ} (h : s.permit p i) :
    (2 ≤ p.length ∧ p.Nodup ∧ (∀ v ∈ p.tail.dropLast, v ∉ s.faces.flatten)) ∧
    (∀ b ∈ s.branches, b.places ≠ []) ∧
    ∃ b ∈ s.branches, ((∃ c ∈ s.branches, c.places.length = 1) → b.places.length = 1) ∧
      i ∈ b.places ∧ p.headD 0 ∈ b.pins ∧ p.getLastD 0 ∈ b.pins ∧
      ∀ e ∈ chain p, e ∈ b.edges := by
  simp only [Stage.permit,simple,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    Bool.not_eq_true', Bool.or_eq_true,List.any_eq_true,
    beq_iff_eq,List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨l,_⟩,a⟩,q⟩,f⟩,b,j,⟨⟨⟨g,m⟩,x⟩,y⟩,z⟩ := h
  simp at f
  have qq : ∀ v ∈ p.tail.dropLast, v ∉ s.faces.flatten := by simpa using q
  refine ⟨⟨l,a,qq⟩,f,b,j,?_,m,x,y,z⟩
  rintro ⟨c,t,u⟩
  exact g.resolve_left (fun n => Bool.false_ne_true (n.symm.trans
    (List.any_eq_true.mpr ⟨c,t,beq_iff_eq.mpr u⟩)))

theorem faces_after {s t : Stage} {q : List Move} (h : s.run q = some t) :
    t.faces.length = s.faces.length + q.length := by
  induction q generalizing s with
  | nil => simp [Stage.run] at h;rw [← h];simp
  | cons m q ih =>
    obtain ⟨p,i⟩ := m
    rw [Stage.run] at h
    split at h
    · rename_i a
      obtain ⟨_,_,b,u,_,w,_⟩ := permitted a
      have j : i < s.faces.length := by
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp u
        obtain ⟨⟨r,k⟩,l,e⟩ := List.mem_filterMap.mp w
        dsimp only at e
        split at e
        · cases e
          simpa using List.snd_lt_of_mem_zipIdx l
        contradiction
      rw [ih h]
      simp only [Stage.insert,List.length_cons,List.length_eraseIdx]
      split <;> omega
    contradiction

end Xu.DMP
