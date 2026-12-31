module

public import MobilityMatters.Papers.IgnoranceR

@[expose] public section

/-!
# Ignorance-R: the invariants (`proof/bhs-ignorance-repair.md`, §4.1)

The invariant `Inv` of a configuration has three parts:

* `GInv` (global, a property of the whiteboards and the states only):
  - `blank`: an unvisited whiteboard is the initial one;
  - `entries` (J5): every entry of the directory names a visited node `u` reached from `h` by a
    safe path `fwd`, with a safe way back `bwd`; both are shorter than the directory; `req ≤ 2`;
  - `nodup` (J5): the nodes of the entries are pairwise distinct;
  - `visReg` (J7): a visited node is the node of an entry or the target of a registrar;
  - `regNew`, `regUniq` (J7): the target of a registrar is not registered, and two registrars
    have different targets;
  - `explored` (J2b): an explored port leads to a visited node, not to `b`;
  - `unexp` (J2c): no agent has an unexplored port as its pending port;
  - `dang` (J2c): every dangerous port is the pending port of some agent;
  - `pendUniq` (J3): two agents never have the same pending port;
  - `reqs` (J8): if the node of an entry still has an unexplored port, then the requests not
    taken and the agents attached to the entry are at least two;
* `AgOK` (J3, J4, J6), one clause per mode: where the agent is, what it carries, and that its
  walk is safe;
* `posb`: no agent stands at the black hole.

Every event preserves `Inv` (`inv_step`), so every configuration of a run satisfies it
(`inv_run`).
-/

set_option linter.unusedSectionVars false

namespace MobilityMatters.Papers.IgnoranceR

open Classical

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel

/-! ## Definitions -/

section Defs

variable {V : Type*} {D k : ℕ} (G : PortGraph V D) (b h : V)

/-- The modes with a pending port (a cautious step in progress). -/
def Pend : RMode → Prop
  | .OUT => True
  | .BACK => True
  | .BACKNEW => True
  | _ => False

/-- The modes of a registrar. -/
def Reg : RMode → Prop
  | .BACKNEW => True
  | .REG => True
  | _ => False

/-- The agent carries the paths of an entry of the directory. -/
def InDir (d : List (Entry D)) (s : RState D) : Prop := ∃ e ∈ d, e.fwd = s.fwd ∧ e.bwd = s.bwd

/-- The agent is attached to the entry: it is not waiting, and its node is that of the entry. -/
def Att (e : Entry D) (s : RState D) : Prop := s.mode ≠ .W ∧ s.fwd = e.fwd

/-- The target of a registrar: the far end of its pending port. -/
def target (s : RState D) : Option V := follow (net G) h (s.fwd ++ s.p.toList)

/-- An entry of a directory of length `m` is well formed. -/
def EntryOK (B : V → RBoard D) (m : ℕ) (e : Entry D) : Prop :=
  ∃ u, SafeP (net G) b h e.fwd u ∧ SafeP (net G) b u e.bwd h ∧ (B u).visited = true ∧
    e.fwd.length < m ∧ e.bwd.length < m ∧ e.req ≤ 2

/-- The node of the entry has an unexplored port. -/
def HasUnexp (B : V → RBoard D) (e : Entry D) : Prop :=
  ∃ u, follow (net G) h e.fwd = some u ∧ ∃ p : Fin D, p.val < G.degree u ∧
    (B u).port p = .unexplored

/-- The global invariant: a property of the whiteboards `B` and the states `S`. -/
structure GInv (B : V → RBoard D) (S : Fin k → RState D) : Prop where
  blank : ∀ x, (B x).visited = false → B x = IgnoranceR.blank D
  entries : ∀ e ∈ (B h).dir, EntryOK G b h B (B h).dir.length e
  nodup : ((B h).dir.map (fun e => follow (net G) h e.fwd)).Nodup
  visReg : ∀ x, (B x).visited = true →
    (∃ e ∈ (B h).dir, follow (net G) h e.fwd = some x) ∨
      (∃ i, Reg (S i).mode ∧ target G h (S i) = some x)
  regNew : ∀ i, Reg (S i).mode → ∀ e ∈ (B h).dir, follow (net G) h e.fwd ≠ target G h (S i)
  regUniq : ∀ i i', i ≠ i' → Reg (S i).mode → Reg (S i').mode →
    target G h (S i) ≠ target G h (S i')
  explored : ∀ x (p : Fin D), p.val < G.degree x → (B x).port p = .explored →
    G.nbr x p ≠ b ∧ (B (G.nbr x p)).visited = true
  unexp : ∀ x (p : Fin D), (B x).port p = .unexplored → ∀ i, Pend (S i).mode →
    ¬ (follow (net G) h (S i).fwd = some x ∧ (S i).p = some p)
  dang : ∀ x (p : Fin D), p.val < G.degree x → (B x).port p = .dangerous →
    ∃ i, Pend (S i).mode ∧ follow (net G) h (S i).fwd = some x ∧ (S i).p = some p
  pendUniq : ∀ i i', i ≠ i' → Pend (S i).mode → Pend (S i').mode →
    follow (net G) h (S i).fwd = follow (net G) h (S i').fwd → (S i).p = (S i').p → False
  reqs : ∀ e ∈ (B h).dir, HasUnexp G h B e →
    e.req = 2 ∨ (e.req = 1 ∧ ∃ i, Att e (S i)) ∨
      (e.req = 0 ∧ ∃ i₁ i₂, i₁ ≠ i₂ ∧ Att e (S i₁) ∧ Att e (S i₂))

/-- The agent walks along `path` from `x0`, and `todo` is what is left: it stands at the node
reached by the part already walked, or it is in transit on the last port of that part. -/
def WalkOK (x0 : V) (path todo : List (Fin D)) (pos : V) (st : Status D) : Prop :=
  (st = .here ∧ ∃ pre, path = pre ++ todo ∧ follow (net G) x0 pre = some pos) ∨
  (∃ p, st = .transit p ∧ ∃ pre, path = pre ++ p :: todo ∧ follow (net G) x0 pre = some pos)

/-- The local invariant of an agent, one clause per mode. -/
def AgOK (B : V → RBoard D) (s : RState D) (pos : V) (st : Status D) (en : Option (Fin D)) :
    Prop :=
  match s.mode with
  | .W => pos = h ∧ (st = .here ∨ ∃ out, st = .done out ∧ CoversSafe (net G) b h out)
  | .GO => InDir (B h).dir s ∧ WalkOK G h s.fwd s.todo pos st
  | .RET => InDir (B h).dir s ∧ WalkOK G h s.fwd s.todo pos st
  | .X => InDir (B h).dir s ∧ st = .here ∧ follow (net G) h s.fwd = some pos
  | .OUT => InDir (B h).dir s ∧ ∃ p u, s.p = some p ∧ follow (net G) h s.fwd = some u ∧
      p.val < G.degree u ∧
      ((st = .transit p ∧ pos = u) ∨ (st = .here ∧ pos = G.nbr u p ∧ en = some (G.rev u p)) ∨
        (st = .dead ∧ pos = u ∧ G.nbr u p = b))
  | .BACK => InDir (B h).dir s ∧ ∃ p u, s.p = some p ∧ follow (net G) h s.fwd = some u ∧
      p.val < G.degree u ∧ G.nbr u p ≠ b ∧ (B (G.nbr u p)).visited = true ∧
      ((st = .transit (G.rev u p) ∧ pos = G.nbr u p) ∨ (st = .here ∧ pos = u))
  | .BACKNEW => InDir (B h).dir s ∧ ∃ p u, s.p = some p ∧ follow (net G) h s.fwd = some u ∧
      p.val < G.degree u ∧ G.nbr u p ≠ b ∧ (B (G.nbr u p)).visited = true ∧
      s.q = some (G.rev u p) ∧
      ((st = .transit (G.rev u p) ∧ pos = G.nbr u p) ∨ (st = .here ∧ pos = u))
  | .REG => InDir (B h).dir s ∧ ∃ p u, s.p = some p ∧ follow (net G) h s.fwd = some u ∧
      p.val < G.degree u ∧ G.nbr u p ≠ b ∧ (B (G.nbr u p)).visited = true ∧
      s.q = some (G.rev u p) ∧ WalkOK G u s.bwd s.todo pos st
  | .HOME => InDir (B h).dir s ∧ ∃ u, follow (net G) h s.fwd = some u ∧
      (∀ p : Fin D, p.val < G.degree u → (B u).port p ≠ .unexplored) ∧
      WalkOK G u s.bwd s.todo pos st

/-- **The invariant** of a configuration. -/
structure Inv (c : Config V (RState D) (RBoard D) D k) : Prop where
  g : GInv G b h c.board c.state
  ag : ∀ i, AgOK G b h c.board (c.state i) (c.pos i) (c.status i) (c.entry i)
  posb : ∀ i, c.pos i ≠ b

end Defs

/-! ## Basic facts -/

section Basic

variable {V : Type*} {D k : ℕ} {G : PortGraph V D} {b h : V}

@[simp] lemma pend_W : ¬ Pend .W := id
@[simp] lemma pend_GO : ¬ Pend .GO := id
@[simp] lemma pend_X : ¬ Pend .X := id
@[simp] lemma pend_OUT : Pend .OUT := trivial
@[simp] lemma pend_BACK : Pend .BACK := trivial
@[simp] lemma pend_BACKNEW : Pend .BACKNEW := trivial
@[simp] lemma pend_REG : ¬ Pend .REG := id
@[simp] lemma pend_RET : ¬ Pend .RET := id
@[simp] lemma pend_HOME : ¬ Pend .HOME := id
@[simp] lemma reg_W : ¬ Reg .W := id
@[simp] lemma reg_GO : ¬ Reg .GO := id
@[simp] lemma reg_X : ¬ Reg .X := id
@[simp] lemma reg_OUT : ¬ Reg .OUT := id
@[simp] lemma reg_BACK : ¬ Reg .BACK := id
@[simp] lemma reg_BACKNEW : Reg .BACKNEW := trivial
@[simp] lemma reg_REG : Reg .REG := trivial
@[simp] lemma reg_RET : ¬ Reg .RET := id
@[simp] lemma reg_HOME : ¬ Reg .HOME := id

lemma pend_ne_W {m : RMode} (hm : Pend m) : m ≠ .W := by
  rintro rfl; exact hm

lemma reg_ne_W {m : RMode} (hm : Reg m) : m ≠ .W := by
  rintro rfl; exact hm

lemma inDir_mono {d d' : List (Entry D)} {s : RState D}
    (hd : ∀ e ∈ d, ∃ e' ∈ d', e'.fwd = e.fwd ∧ e'.bwd = e.bwd) (hs : InDir d s) :
    InDir d' s := by
  obtain ⟨e, he, h1, h2⟩ := hs
  obtain ⟨e', he', h3, h4⟩ := hd e he
  exact ⟨e', he', h3.trans h1, h4.trans h2⟩

/-- The whiteboards only grow: visited stays visited, a port that is not unexplored stays so,
and the entries of the directory keep their paths. -/
def BoardMono (h : V) (B B' : V → RBoard D) : Prop :=
  (∀ x, (B x).visited = true → (B' x).visited = true) ∧
  (∀ x p, (B x).port p ≠ .unexplored → (B' x).port p ≠ .unexplored) ∧
  (∀ e ∈ (B h).dir, ∃ e' ∈ (B' h).dir, e'.fwd = e.fwd ∧ e'.bwd = e.bwd)

lemma boardMono_refl (B : V → RBoard D) : BoardMono h B B :=
  ⟨fun _ hx => hx, fun _ _ hx => hx, fun e he => ⟨e, he, rfl, rfl⟩⟩

/-- **The local invariant of an agent that does not act** survives a growth of the
whiteboards. -/
lemma agOK_mono {B B' : V → RBoard D} (hm : BoardMono h B B') {s : RState D} {pos : V}
    {st : Status D} {en : Option (Fin D)} (hA : AgOK G b h B s pos st en) :
    AgOK G b h B' s pos st en := by
  obtain ⟨hv, hp, hd⟩ := hm
  cases hmode : s.mode <;> simp only [AgOK, hmode] at hA ⊢
  · exact hA
  · exact ⟨inDir_mono hd hA.1, hA.2⟩
  · exact ⟨inDir_mono hd hA.1, hA.2⟩
  · exact ⟨inDir_mono hd hA.1, hA.2⟩
  · obtain ⟨h1, p, u, h2, h3, h4, h5, h6, h7⟩ := hA
    exact ⟨inDir_mono hd h1, p, u, h2, h3, h4, h5, hv _ h6, h7⟩
  · obtain ⟨h1, p, u, h2, h3, h4, h5, h6, h7, h8⟩ := hA
    exact ⟨inDir_mono hd h1, p, u, h2, h3, h4, h5, hv _ h6, h7, h8⟩
  · obtain ⟨h1, p, u, h2, h3, h4, h5, h6, h7, h8⟩ := hA
    exact ⟨inDir_mono hd h1, p, u, h2, h3, h4, h5, hv _ h6, h7, h8⟩
  · exact ⟨inDir_mono hd hA.1, hA.2⟩
  · obtain ⟨h1, u, h2, h3, h4⟩ := hA
    exact ⟨inDir_mono hd h1, u, h2, fun p hpu => hp _ _ (h3 p hpu), h4⟩

/-- Two states look the same to the global invariant. -/
def SameProj (s' s : RState D) : Prop :=
  (Pend s'.mode ↔ Pend s.mode) ∧ (Reg s'.mode ↔ Reg s.mode) ∧ (s'.mode = .W ↔ s.mode = .W) ∧
    s'.fwd = s.fwd ∧ s'.p = s.p

lemma sameProj_refl (s : RState D) : SameProj s s := ⟨Iff.rfl, Iff.rfl, Iff.rfl, rfl, rfl⟩

/-- **The global invariant reads the states only through `SameProj`.** -/
lemma gInv_of_sameProj {B : V → RBoard D} {S S' : Fin k → RState D}
    (hg : GInv G b h B S) (hS : ∀ j, SameProj (S' j) (S j)) : GInv G b h B S' := by
  have ht : ∀ j, target G h (S' j) = target G h (S j) := fun j => by
    simp only [target, (hS j).2.2.2.1, (hS j).2.2.2.2]
  have hatt : ∀ e j, Att e (S' j) ↔ Att e (S j) := fun e j => by
    simp only [Att, ne_eq, (hS j).2.2.1, (hS j).2.2.2.1]
  refine ⟨hg.blank, hg.entries, hg.nodup, ?_, ?_, ?_, hg.explored, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases hg.visReg x hx with h1 | ⟨i, hi, hti⟩
    · exact Or.inl h1
    · exact Or.inr ⟨i, (hS i).2.1.mpr hi, (ht i).trans hti⟩
  · intro i hi e he
    rw [ht i]; exact hg.regNew i ((hS i).2.1.mp hi) e he
  · intro i i' hii hi hi'
    rw [ht i, ht i']; exact hg.regUniq i i' hii ((hS i).2.1.mp hi) ((hS i').2.1.mp hi')
  · intro x p hx i hi
    rw [(hS i).2.2.2.1, (hS i).2.2.2.2]; exact hg.unexp x p hx i ((hS i).1.mp hi)
  · intro x p hp hx
    obtain ⟨i, hi, h1, h2⟩ := hg.dang x p hp hx
    exact ⟨i, (hS i).1.mpr hi, (hS i).2.2.2.1 ▸ h1, (hS i).2.2.2.2 ▸ h2⟩
  · intro i i' hii hi hi'
    rw [(hS i).2.2.2.1, (hS i).2.2.2.2, (hS i').2.2.2.1, (hS i').2.2.2.2]
    exact hg.pendUniq i i' hii ((hS i).1.mp hi) ((hS i').1.mp hi')
  · intro e he hu
    rcases hg.reqs e he hu with h1 | ⟨h1, i, hi⟩ | ⟨h1, i₁, i₂, h12, h1', h2'⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨h1, i, (hatt e i).mpr hi⟩)
    · exact Or.inr (Or.inr ⟨h1, i₁, i₂, h12, (hatt e i₁).mpr h1', (hatt e i₂).mpr h2'⟩)

lemma sameProj_update {S : Fin k → RState D} {i : Fin k} {s' : RState D}
    (hs : SameProj s' (S i)) : ∀ j, SameProj (Function.update S i s' j) (S j) := by
  intro j
  by_cases hj : j = i
  · subst hj; simpa using hs
  · rw [Function.update_of_ne hj]; exact sameProj_refl _

end Basic

/-! ## The initial configuration -/

section Init

variable {V : Type*} {D k : ℕ} {G : PortGraph V D} {b h : V}

theorem inv_init (n : ℕ) (hhb : h ≠ b) :
    Inv G b h (BlackHoleModel.init (k := k) (ignoranceR n D) h) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals simp [BlackHoleModel.init, ignoranceR, blank, initState, Pend, Reg, AgOK]
  exact fun _ => hhb

end Init

/-! ## Walks along recorded paths -/

section Walks

variable {V : Type*} {D : ℕ} {G : PortGraph V D} {b : V}

@[simp] lemma net_degree : (net G).degree = G.degree := rfl
@[simp] lemma net_nbr : (net G).nbr = G.nbr := rfl
@[simp] lemma net_rev : (net G).rev = G.rev := rfl

lemma safeP_split {x0 y x : V} {pre rest : List (Fin D)} (hs : SafeP (net G) b x0 (pre ++ rest) y)
    (hf : follow (net G) x0 pre = some x) : SafeP (net G) b x rest y := by
  obtain ⟨z, h1, h2⟩ := safeP_append.mp hs
  rw [safeP_follow h1] at hf; cases hf; exact h2

lemma walkOK_start (x0 : V) (path : List (Fin D)) : WalkOK G x0 path path x0 .here :=
  Or.inl ⟨rfl, [], rfl, rfl⟩

lemma walkOK_here {x0 x : V} {path todo : List (Fin D)} {st : Status D}
    (hw : WalkOK G x0 path todo x st) (hst : st = .here) :
    ∃ pre, path = pre ++ todo ∧ follow (net G) x0 pre = some x := by
  rcases hw with ⟨-, h⟩ | ⟨p, hp, -⟩
  · exact h
  · rw [hst] at hp; cases hp

lemma walkOK_transit {x0 x : V} {path todo : List (Fin D)} {p : Fin D}
    (hw : WalkOK G x0 path todo x (.transit p)) :
    ∃ pre, path = pre ++ p :: todo ∧ follow (net G) x0 pre = some x := by
  rcases hw with ⟨hp, -⟩ | ⟨q, hq, h⟩
  · cases hp
  · cases hq; exact h

/-- At the node, the next port of a safe walk exists. -/
lemma walkOK_next {x0 y x : V} {path ts : List (Fin D)} {t : Fin D}
    (hs : SafeP (net G) b x0 path y) (hw : WalkOK G x0 path (t :: ts) x .here) :
    t.val < G.degree x ∧ WalkOK G x0 path ts x (.transit t) := by
  obtain ⟨pre, hpath, hf⟩ := walkOK_here hw rfl
  subst hpath
  have := safeP_split hs hf
  exact ⟨this.2.1, Or.inr ⟨t, rfl, pre, rfl, hf⟩⟩

/-- At the end of a walk the agent is at the end of the path. -/
lemma walkOK_done {x0 x : V} {path : List (Fin D)} (hw : WalkOK G x0 path [] x .here) :
    follow (net G) x0 path = some x := by
  obtain ⟨pre, rfl, hf⟩ := walkOK_here hw rfl
  simpa using hf

/-- An arrival on a safe walk. -/
lemma walkOK_arrive {x0 y x : V} {path todo : List (Fin D)} {p : Fin D}
    (hs : SafeP (net G) b x0 path y) (hw : WalkOK G x0 path todo x (.transit p)) :
    p.val < G.degree x ∧ G.nbr x p ≠ b ∧ WalkOK G x0 path todo (G.nbr x p) .here := by
  obtain ⟨pre, hpath, hf⟩ := walkOK_transit hw
  subst hpath
  have hs' := safeP_split hs hf
  refine ⟨hs'.2.1, safeP_src hs'.2.2, Or.inl ⟨rfl, pre ++ [p], by simp, ?_⟩⟩
  rw [follow_append_of hf]
  exact follow_single _ _ hs'.2.1

lemma follow_snoc {x0 u : V} {ps : List (Fin D)} {p : Fin D} (hf : follow (net G) x0 ps = some u)
    (hp : p.val < G.degree u) : follow (net G) x0 (ps ++ [p]) = some (G.nbr u p) := by
  rw [follow_append_of hf]; exact follow_single _ _ hp

end Walks

/-! ## Facts read from the invariant -/

section Facts

variable {V : Type*} {D k : ℕ} {G : PortGraph V D} {b h : V}

/-- The entry of an agent: its node `u`, safe paths there and back. -/
lemma GInv.entry_of {B : V → RBoard D} {S : Fin k → RState D} (hg : GInv G b h B S)
    {s : RState D} (hs : InDir (B h).dir s) :
    ∃ u, SafeP (net G) b h s.fwd u ∧ SafeP (net G) b u s.bwd h ∧ (B u).visited = true ∧
      s.fwd.length < (B h).dir.length ∧ s.bwd.length < (B h).dir.length := by
  obtain ⟨e, he, h1, h2⟩ := hs
  obtain ⟨u, h3, h4, h5, h6, h7, -⟩ := hg.entries e he
  exact ⟨u, h1 ▸ h3, h2 ▸ h4, h5, h1 ▸ h6, h2 ▸ h7⟩

lemma entryOK_mono {B B' : V → RBoard D} {m m' : ℕ} {e : Entry D}
    (hv : ∀ x, (B x).visited = true → (B' x).visited = true) (hmm : m ≤ m')
    (he : EntryOK G b h B m e) : EntryOK G b h B' m' e := by
  obtain ⟨u, h1, h2, h3, h4, h5, h6⟩ := he
  exact ⟨u, h1, h2, hv u h3, by omega, by omega, h6⟩

lemma hasUnexp_of_mono {B B' : V → RBoard D} (hm : BoardMono h B B') {e : Entry D}
    (hu : HasUnexp G h B' e) : HasUnexp G h B e := by
  obtain ⟨u, h1, p, h2, h3⟩ := hu
  refine ⟨u, h1, p, h2, ?_⟩
  by_contra hne
  exact hm.2.1 u p hne h3

lemma unexp_of_mono {B B' : V → RBoard D} (hm : BoardMono h B B') {x : V} {p : Fin D}
    (hu : (B' x).port p = .unexplored) : (B x).port p = .unexplored := by
  by_contra hne
  exact hm.2.1 x p hne hu

end Facts

/-! ## The generic step lemmas -/

section StepGeneric

variable {V : Type*} {D k : ℕ} {G : PortGraph V D} {b h : V}

lemma update_dir_of {B : V → RBoard D} {x : V} {nb : RBoard D} (hnb : nb.dir = (B x).dir) :
    (Function.update B x nb h).dir = (B h).dir := by
  by_cases hx : h = x
  · subst hx; simp [hnb]
  · rw [Function.update_of_ne hx]

/-- **An action of the agent `i`** preserves the invariant if the new whiteboard and state
satisfy the global invariant, the whiteboards only grow, and the agent's own clause holds. -/
lemma inv_actStep_of {n : ℕ} {c : Config V (RState D) (RBoard D) D k} {i : Fin k}
    (hI : Inv G b h c) {s' : RState D} {nb : RBoard D} {a : Action D}
    (hr : (ignoranceR n D).act (c.state i) (viewOf (net G) c i) = (s', nb, a))
    (hg : GInv G b h (Function.update c.board (c.pos i) nb) (Function.update c.state i s'))
    (hm : BoardMono h c.board (Function.update c.board (c.pos i) nb))
    (hi : AgOK G b h (Function.update c.board (c.pos i) nb) s' (c.pos i)
      (afterAct (net G) (c.pos i) a) (c.entry i)) :
    Inv G b h (actStep (net G) (ignoranceR n D) c i) := by
  unfold actStep
  rw [hr]
  dsimp only
  refine ⟨hg, fun j => ?_, hI.posb⟩
  by_cases hj : j = i
  · subst hj; simpa using hi
  · simp only [Function.update_of_ne hj]; exact agOK_mono hm (hI.ag j)

/-- **A silent action** (the whiteboard is written back unchanged, and the state of the agent
keeps its projection) preserves the invariant if the agent's own clause holds. -/
lemma inv_actStep_silent {n : ℕ} {c : Config V (RState D) (RBoard D) D k} {i : Fin k}
    (hI : Inv G b h c) {s' : RState D} {a : Action D}
    (hr : (ignoranceR n D).act (c.state i) (viewOf (net G) c i) = (s', c.board (c.pos i), a))
    (hs : SameProj s' (c.state i))
    (hi : AgOK G b h c.board s' (c.pos i) (afterAct (net G) (c.pos i) a) (c.entry i)) :
    Inv G b h (actStep (net G) (ignoranceR n D) c i) := by
  refine inv_actStep_of hI hr ?_ ?_ ?_
  · rw [Function.update_eq_self]; exact gInv_of_sameProj hI.g (sameProj_update hs)
  · rw [Function.update_eq_self]; exact boardMono_refl _
  · rw [Function.update_eq_self]; exact hi

lemma afterAct_go {x : V} {t : Fin D} (ht : t.val < G.degree x) :
    afterAct (net G) x (.go t) = .transit t := by
  simp [afterAct, ht]

@[simp] lemma afterAct_wait {x : V} : afterAct (net G) x .wait = .here := rfl

@[simp] lemma afterAct_stop {x : V} {out : List (Fin D)} :
    afterAct (net G) x (.stop out) = .done out := rfl

end StepGeneric

/-! ## Arrivals -/

section Arrive

variable {V : Type*} {D k : ℕ} {G : PortGraph V D} {b h : V}
variable {c : Config V (RState D) (RBoard D) D k} {i : Fin k} {p : Fin D}

lemma inv_arrive_alive (hI : Inv G b h c) (hnb : G.nbr (c.pos i) p ≠ b)
    (hi : AgOK G b h c.board (c.state i) (G.nbr (c.pos i) p) .here (some (G.rev (c.pos i) p))) :
    Inv G b h (arriveStep (net G) b c i p) := by
  unfold arriveStep
  simp only [net_nbr, hnb, ↓reduceIte]
  refine ⟨hI.g, fun j => ?_, fun j => ?_⟩
  · by_cases hj : j = i
    · subst hj; simpa using hi
    · simp only [Function.update_of_ne hj]; exact hI.ag j
  · by_cases hj : j = i
    · subst hj; simpa using hnb
    · simp only [Function.update_of_ne hj]; exact hI.posb j

lemma inv_arrive_dead (hI : Inv G b h c) (hb : G.nbr (c.pos i) p = b)
    (hi : AgOK G b h c.board (c.state i) (c.pos i) .dead (c.entry i)) :
    Inv G b h (arriveStep (net G) b c i p) := by
  unfold arriveStep
  simp only [net_nbr, hb, ↓reduceIte]
  refine ⟨hI.g, fun j => ?_, hI.posb⟩
  by_cases hj : j = i
  · subst hj; simpa using hi
  · simp only [Function.update_of_ne hj]; exact hI.ag j

/-- **An arrival preserves the invariant.**  Only an agent on the first half of a cautious
step can arrive at the black hole. -/
theorem inv_arrive (hI : Inv G b h c) (hs : c.status i = .transit p) :
    Inv G b h (arriveStep (net G) b c i p) := by
  have hA := hI.ag i
  have hg := hI.g
  rw [hs] at hA
  cases hmode : (c.state i).mode <;> simp only [AgOK, hmode] at hA
  · simp at hA
  · obtain ⟨hin, hw⟩ := hA
    obtain ⟨u, hsf, -, -⟩ := hg.entry_of hin
    obtain ⟨-, hnb, hw'⟩ := walkOK_arrive hsf hw
    exact inv_arrive_alive hI hnb (by simp only [AgOK, hmode]; exact ⟨hin, hw'⟩)
  · simp at hA
  · obtain ⟨hin, p', u, hp, hf, hpu, hst⟩ := hA
    rcases hst with ⟨hst, hpos⟩ | ⟨hst, -⟩ | ⟨hst, -⟩
    · cases hst
      by_cases hb : G.nbr (c.pos i) p = b
      · exact inv_arrive_dead hI hb (by
          simp only [AgOK, hmode]
          exact ⟨hin, p, u, hp, hf, hpu, Or.inr (Or.inr ⟨trivial, hpos, hpos ▸ hb⟩)⟩)
      · exact inv_arrive_alive hI hb (by
          simp only [AgOK, hmode]
          exact ⟨hin, p, u, hp, hf, hpu, Or.inr (Or.inl ⟨trivial, by rw [hpos], by rw [hpos]⟩)⟩)
    · cases hst
    · cases hst
  · obtain ⟨hin, p', u, hp, hf, hpu, hnbu, hvis, hst⟩ := hA
    rcases hst with ⟨hst, hpos⟩ | ⟨hst, -⟩
    · cases hst
      obtain ⟨u', hsf, -, -⟩ := hg.entry_of hin
      have hu : u' = u := safeP_unique hsf hf
      subst hu
      have hback : G.nbr (c.pos i) (G.rev u' p') = u' := by rw [hpos]; exact G.rev_spec _ _ hpu
      exact inv_arrive_alive hI (by rw [hback]; exact safeP_tgt hsf) (by
        simp only [AgOK, hmode]
        exact ⟨hin, p', u', hp, hf, hpu, hnbu, hvis, Or.inr ⟨trivial, hback⟩⟩)
    · cases hst
  · obtain ⟨hin, p', u, hp, hf, hpu, hnbu, hvis, hq, hst⟩ := hA
    rcases hst with ⟨hst, hpos⟩ | ⟨hst, -⟩
    · cases hst
      obtain ⟨u', hsf, -, -⟩ := hg.entry_of hin
      have hu : u' = u := safeP_unique hsf hf
      subst hu
      have hback : G.nbr (c.pos i) (G.rev u' p') = u' := by rw [hpos]; exact G.rev_spec _ _ hpu
      exact inv_arrive_alive hI (by rw [hback]; exact safeP_tgt hsf) (by
        simp only [AgOK, hmode]
        exact ⟨hin, p', u', hp, hf, hpu, hnbu, hvis, hq, Or.inr ⟨trivial, hback⟩⟩)
    · cases hst
  · obtain ⟨hin, p', u, hp, hf, hpu, hnbu, hvis, hq, hw⟩ := hA
    obtain ⟨u', hsf, hsb, -⟩ := hg.entry_of hin
    have hu : u' = u := safeP_unique hsf hf
    subst hu
    obtain ⟨-, hnb, hw'⟩ := walkOK_arrive hsb hw
    exact inv_arrive_alive hI hnb (by
      simp only [AgOK, hmode]; exact ⟨hin, p', u', hp, hf, hpu, hnbu, hvis, hq, hw'⟩)
  · obtain ⟨hin, hw⟩ := hA
    obtain ⟨u, hsf, -, -⟩ := hg.entry_of hin
    obtain ⟨-, hnb, hw'⟩ := walkOK_arrive hsf hw
    exact inv_arrive_alive hI hnb (by simp only [AgOK, hmode]; exact ⟨hin, hw'⟩)
  · obtain ⟨hin, u, hf, hports, hw⟩ := hA
    obtain ⟨u', hsf, hsb, -⟩ := hg.entry_of hin
    have hu : u' = u := safeP_unique hsf hf
    subst hu
    obtain ⟨-, hnb, hw'⟩ := walkOK_arrive hsb hw
    exact inv_arrive_alive hI hnb (by
      simp only [AgOK, hmode]; exact ⟨hin, u', hf, hports, hw'⟩)

end Arrive

/-! ## The directory: its length, and the covering walk when it is full -/

section Full

variable {V : Type*} {D k : ℕ} {G : PortGraph V D} {b h : V}
variable {B : V → RBoard D} {S : Fin k → RState D}

lemma GInv.node_some (hg : GInv G b h B S) {e : Entry D} (he : e ∈ (B h).dir) :
    ∃ u, follow (net G) h e.fwd = some u ∧ u ≠ b ∧ (B u).visited = true := by
  obtain ⟨u, h1, -, h3, -⟩ := hg.entries e he
  exact ⟨u, safeP_follow h1, safeP_tgt h1, h3⟩

/-- **The directory has at most `n − 1` entries**: their nodes are distinct and none is `b`. -/
lemma GInv.dir_length_le [Fintype V] (hg : GInv G b h B S) :
    (B h).dir.length ≤ Fintype.card V - 1 := by
  have hsub : ((B h).dir.map (fun e => follow (net G) h e.fwd)).toFinset ⊆
      ((Finset.univ : Finset V).erase b).image some := by
    intro o ho
    rw [List.mem_toFinset, List.mem_map] at ho
    obtain ⟨e, he, rfl⟩ := ho
    obtain ⟨u, hu, hub, -⟩ := hg.node_some he
    rw [hu]
    exact Finset.mem_image.mpr ⟨u, by simp [hub], rfl⟩
  have h1 := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hg.nodup, List.length_map] at h1
  have h2 := (Finset.card_image_le (s := (Finset.univ : Finset V).erase b) (f := some))
  rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ] at h2
  omega

/-- **A full directory names every node other than `b`.** -/
lemma GInv.full [Fintype V] (hg : GInv G b h B S)
    (hlen : (B h).dir.length = Fintype.card V - 1) (y : V) (hy : y ≠ b) :
    ∃ e ∈ (B h).dir, follow (net G) h e.fwd = some y := by
  by_contra hne
  push Not at hne
  have hsub : ((B h).dir.map (fun e => follow (net G) h e.fwd)).toFinset ⊆
      (((Finset.univ : Finset V).erase b).erase y).image some := by
    intro o ho
    rw [List.mem_toFinset, List.mem_map] at ho
    obtain ⟨e, he, rfl⟩ := ho
    obtain ⟨u, hu, hub, -⟩ := hg.node_some he
    have huy : u ≠ y := fun huy => hne e he (huy ▸ hu)
    rw [hu]
    exact Finset.mem_image.mpr ⟨u, by simp [hub, huy], rfl⟩
  have h1 := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hg.nodup, List.length_map] at h1
  have h2 := (Finset.card_image_le (s := ((Finset.univ : Finset V).erase b).erase y) (f := some))
  rw [Finset.card_erase_of_mem (by simp [hy]), Finset.card_erase_of_mem (Finset.mem_univ b),
    Finset.card_univ] at h2
  have h3 : 2 ≤ Fintype.card V := by
    have := Finset.card_le_univ ({y, b} : Finset V)
    rw [Finset.card_pair hy] at this; exact this
  omega

/-- **The walk of a full directory covers the safe nodes.** -/
lemma GInv.cover [Fintype V] (hg : GInv G b h B S) (hhb : h ≠ b)
    (hlen : (B h).dir.length = Fintype.card V - 1) :
    CoversSafe (net G) b h (walkOf (B h).dir) := by
  obtain ⟨w, hw, hbw, -, hall⟩ := trace_walkOf hhb (B h).dir (fun e he => by
    obtain ⟨u, h1, h2, -⟩ := hg.entries e he
    exact ⟨u, h1, h2⟩)
  refine ⟨w, hw, hbw, fun y hy => ?_⟩
  obtain ⟨e, he, hf⟩ := hg.full hlen y hy
  exact hall e he y hf

end Full

/-! ## The silent rows -/

section Silent

variable {V : Type*} {D k : ℕ} {G : PortGraph V D} {b h : V} {n : ℕ}
variable {c : Config V (RState D) (RBoard D) D k} {i : Fin k}

lemma inv_act_GO (hI : Inv G b h c) (hs : c.status i = .here) (hm : (c.state i).mode = .GO) :
    Inv G b h (actStep (net G) (ignoranceR n D) c i) := by
  have hA := hI.ag i
  simp only [AgOK, hm, hs] at hA
  obtain ⟨hin, hw⟩ := hA
  obtain ⟨u, hsf, -, -⟩ := hI.g.entry_of hin
  cases ht : (c.state i).todo with
  | cons t ts =>
    rw [ht] at hw
    obtain ⟨htd, hw'⟩ := walkOK_next hsf hw
    refine inv_actStep_silent hI (s' := { c.state i with todo := ts }) (a := .go t) ?_
      (sameProj_refl _) ?_
    · simp [ignoranceR, viewOf, actR, hm, ht]
    · rw [afterAct_go htd]; simp only [AgOK, hm]; exact ⟨hin, hw'⟩
  | nil =>
    rw [ht] at hw
    have hf := walkOK_done hw
    refine inv_actStep_silent hI (s' := { c.state i with mode := .X }) (a := .wait) ?_ ?_ ?_
    · simp [ignoranceR, viewOf, actR, hm, ht]
    · simp [SameProj, hm]
    · simp only [AgOK, afterAct_wait]; exact ⟨hin, trivial, hf⟩

lemma inv_act_RET (hI : Inv G b h c) (hs : c.status i = .here) (hm : (c.state i).mode = .RET) :
    Inv G b h (actStep (net G) (ignoranceR n D) c i) := by
  have hA := hI.ag i
  simp only [AgOK, hm, hs] at hA
  obtain ⟨hin, hw⟩ := hA
  obtain ⟨u, hsf, -, -⟩ := hI.g.entry_of hin
  cases ht : (c.state i).todo with
  | cons t ts =>
    rw [ht] at hw
    obtain ⟨htd, hw'⟩ := walkOK_next hsf hw
    refine inv_actStep_silent hI (s' := { c.state i with todo := ts }) (a := .go t) ?_
      (sameProj_refl _) ?_
    · simp [ignoranceR, viewOf, actR, hm, ht]
    · rw [afterAct_go htd]; simp only [AgOK, hm]; exact ⟨hin, hw'⟩
  | nil =>
    rw [ht] at hw
    have hf := walkOK_done hw
    refine inv_actStep_silent hI (s' := { c.state i with mode := .X }) (a := .wait) ?_ ?_ ?_
    · simp [ignoranceR, viewOf, actR, hm, ht]
    · simp [SameProj, hm]
    · simp only [AgOK, afterAct_wait]; exact ⟨hin, trivial, hf⟩

lemma inv_act_X_none (hI : Inv G b h c) (hs : c.status i = .here) (hm : (c.state i).mode = .X)
    (hp : firstUnexp (G.degree (c.pos i)) (c.board (c.pos i)).port = none) :
    Inv G b h (actStep (net G) (ignoranceR n D) c i) := by
  have hA := hI.ag i
  simp only [AgOK, hm, hs] at hA
  obtain ⟨hin, -, hf⟩ := hA
  refine inv_actStep_silent hI (s' := { c.state i with mode := .HOME, todo := (c.state i).bwd })
    (a := .wait) ?_ ?_ ?_
  · simp [ignoranceR, viewOf, actR, hm, hp]
  · simp [SameProj, hm]
  · simp only [AgOK, afterAct_wait]
    exact ⟨hin, c.pos i, hf, firstUnexp_none hp, walkOK_start _ _⟩

lemma inv_act_REG_cons (hI : Inv G b h c) (hs : c.status i = .here) (hm : (c.state i).mode = .REG)
    {t : Fin D} {ts : List (Fin D)} (ht : (c.state i).todo = t :: ts) :
    Inv G b h (actStep (net G) (ignoranceR n D) c i) := by
  have hA := hI.ag i
  simp only [AgOK, hm, hs] at hA
  obtain ⟨hin, p, u, hp, hf, hpu, hnb, hvis, hq, hw⟩ := hA
  obtain ⟨u', hsf, hsb, -⟩ := hI.g.entry_of hin
  have hu : u' = u := safeP_unique hsf hf
  subst hu
  rw [ht] at hw
  obtain ⟨htd, hw'⟩ := walkOK_next hsb hw
  refine inv_actStep_silent hI (s' := { c.state i with todo := ts }) (a := .go t) ?_
    (sameProj_refl _) ?_
  · simp [ignoranceR, viewOf, actR, hm, ht]
  · rw [afterAct_go htd]; simp only [AgOK, hm]
    exact ⟨hin, p, u', hp, hf, hpu, hnb, hvis, hq, hw'⟩

lemma inv_act_HOME_cons (hI : Inv G b h c) (hs : c.status i = .here)
    (hm : (c.state i).mode = .HOME) {t : Fin D} {ts : List (Fin D)}
    (ht : (c.state i).todo = t :: ts) :
    Inv G b h (actStep (net G) (ignoranceR n D) c i) := by
  have hA := hI.ag i
  simp only [AgOK, hm, hs] at hA
  obtain ⟨hin, u, hf, hports, hw⟩ := hA
  obtain ⟨u', hsf, hsb, -⟩ := hI.g.entry_of hin
  have hu : u' = u := safeP_unique hsf hf
  subst hu
  rw [ht] at hw
  obtain ⟨htd, hw'⟩ := walkOK_next hsb hw
  refine inv_actStep_silent hI (s' := { c.state i with todo := ts }) (a := .go t) ?_
    (sameProj_refl _) ?_
  · simp [ignoranceR, viewOf, actR, hm, ht]
  · rw [afterAct_go htd]; simp only [AgOK, hm]
    exact ⟨hin, u', hf, hports, hw'⟩

/-- An agent on the first half of a cautious step, at the far node, always has its entry
port. -/
lemma inv_act_OUT_none (hI : Inv G b h c) (hs : c.status i = .here)
    (hm : (c.state i).mode = .OUT) (he : c.entry i = none) :
    Inv G b h (actStep (net G) (ignoranceR n D) c i) := by
  have hA := hI.ag i
  simp only [AgOK, hm, hs] at hA
  obtain ⟨-, p, u, -, -, -, hst⟩ := hA
  rcases hst with ⟨h1, -⟩ | ⟨-, -, h2⟩ | ⟨h3, -⟩
  · cases h1
  · rw [he] at h2; cases h2
  · cases h3

end Silent

/-! ## Taking a request -/

section Take

variable {V : Type*} {D k : ℕ} {G : PortGraph V D} {b h : V}
variable {B : V → RBoard D} {S : Fin k → RState D} {i : Fin k}

lemma dirExt_set {d : List (Entry D)} {j : ℕ} (hj : j < d.length) {x : Entry D}
    (h1 : x.fwd = d[j].fwd) (h2 : x.bwd = d[j].bwd) :
    ∀ e ∈ d, ∃ e' ∈ d.set j x, e'.fwd = e.fwd ∧ e'.bwd = e.bwd := by
  intro e he
  obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem he
  by_cases hjj : j = j'
  · subst hjj; exact ⟨x, List.mem_set hj x, h1, h2⟩
  · refine ⟨d[j'], ?_, rfl, rfl⟩
    have : (d.set j x)[j']'(by simpa using hj') = d[j'] := by
      rw [List.getElem_set]; simp [hjj]
    rw [← this]; exact List.getElem_mem _

lemma upd_ne {S : Fin k → RState D} {i j : Fin k} {s' : RState D} (hj : j ≠ i) :
    Function.update S i s' j = S j := Function.update_of_ne hj _ _

/-- **Taking a request** preserves the global invariant. -/
lemma gInv_take (hg : GInv G b h B S) (hhv : (B h).visited = true) (hiW : (S i).mode = .W)
    {e : Entry D} {d' : List (Entry D)} (ht : takeReq (B h).dir = some (e, d')) :
    GInv G b h (Function.update B h { B h with dir := d' })
      (Function.update S i { S i with mode := .GO, fwd := e.fwd, bwd := e.bwd, todo := e.fwd }) := by
  obtain ⟨j₀, hj₀, hje, hreq, hd'⟩ := takeReq_some ht
  set B' := Function.update B h { B h with dir := d' } with hB'
  set s' : RState D := { S i with mode := .GO, fwd := e.fwd, bwd := e.bwd, todo := e.fwd }
  set S' := Function.update S i s' with hS'
  set e₁ : Entry D := { e with req := e.req - 1 }
  have hvis : ∀ y, (B' y).visited = (B y).visited := by
    intro y; by_cases hy : y = h
    · subst hy; simp [B']
    · simp [B', hy]
  have hport : ∀ y, (B' y).port = (B y).port := by
    intro y; by_cases hy : y = h
    · subst hy; simp [B']
    · simp [B', hy]
  have hdir : (B' h).dir = d' := by simp [B']
  have heh : e ∈ (B h).dir := hje ▸ List.getElem_mem hj₀
  have hmem : ∀ e' ∈ d', e' ∈ (B h).dir ∨ e' = e₁ := fun e' he' => by
    rw [hd'] at he'; exact List.mem_or_eq_of_mem_set he'
  have hlen : d'.length = (B h).dir.length := by rw [hd', List.length_set]
  have hext := dirExt_set (x := e₁) hj₀ (by simp [e₁, hje]) (by simp [e₁, hje])
  rw [← hd'] at hext
  have hSi : S' i = s' := by simp [S']
  have hSj : ∀ j, j ≠ i → S' j = S j := fun j hj => upd_ne hj
  have hnotW : ∀ j, (S j).mode ≠ .W → j ≠ i := fun j hj hji => hj (hji ▸ hiW)
  have hatt : ∀ (e' : Entry D) j, Att e' (S j) → Att e' (S' j) := by
    intro e' j hj
    rw [hSj j (hnotW j hj.1)]; exact hj
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [hvis] at hy
    by_cases hyh : y = h
    · subst hyh; rw [hhv] at hy; cases hy
    · rw [show B' y = B y by simp [B', hyh]]; exact hg.blank y hy
  · intro e' he'
    rw [hdir] at he' ⊢
    rcases hmem e' he' with he' | rfl
    · exact entryOK_mono (fun y hy => (hvis y).symm ▸ hy) hlen.ge (hg.entries e' he')
    · obtain ⟨u, h1, h2, h3, h4, h5, h6⟩ := hg.entries e heh
      exact ⟨u, h1, h2, (hvis u).symm ▸ h3, by simpa [e₁, hlen] using h4,
        by simpa [e₁, hlen] using h5, by simp only [e₁]; omega⟩
  · rw [hdir, hd', List.map_set]
    have : follow (net G) h e₁.fwd =
        ((B h).dir.map (fun e => follow (net G) h e.fwd))[j₀]'(by simpa using hj₀) := by
      simp [e₁, hje]
    rw [this, List.set_getElem_self]
    exact hg.nodup
  · intro y hy
    rw [hvis] at hy
    rcases hg.visReg y hy with ⟨e', he', hf⟩ | ⟨j, hj, htj⟩
    · obtain ⟨e'', he'', hf', -⟩ := hext e' he'
      exact Or.inl ⟨e'', hdir ▸ he'', hf' ▸ hf⟩
    · exact Or.inr ⟨j, by rw [hSj j (hnotW j (reg_ne_W hj))]; exact hj,
        by rw [hSj j (hnotW j (reg_ne_W hj))]; exact htj⟩
  · intro j hj e' he'
    have hji : j ≠ i := by rintro rfl; rw [hSi] at hj; exact hj
    rw [hSj j hji] at hj ⊢
    rw [hdir] at he'
    rcases hmem e' he' with he' | rfl
    · exact hg.regNew j hj e' he'
    · exact hg.regNew j hj e heh
  · intro j j' hjj hj hj'
    have hji : j ≠ i := by rintro rfl; rw [hSi] at hj; exact hj
    have hji' : j' ≠ i := by rintro rfl; rw [hSi] at hj'; exact hj'
    rw [hSj j hji, hSj j' hji'] at *
    exact hg.regUniq j j' hjj hj hj'
  · intro y p hp hy
    rw [hport] at hy
    obtain ⟨h1, h2⟩ := hg.explored y p hp hy
    exact ⟨h1, (hvis _).symm ▸ h2⟩
  · intro y p hy j hj
    rw [hport] at hy
    have hji : j ≠ i := by rintro rfl; rw [hSi] at hj; exact hj
    rw [hSj j hji] at hj ⊢
    exact hg.unexp y p hy j hj
  · intro y p hp hy
    rw [hport] at hy
    obtain ⟨j, hj, h1, h2⟩ := hg.dang y p hp hy
    have hji := hnotW j (pend_ne_W hj)
    exact ⟨j, by rw [hSj j hji]; exact hj, by rw [hSj j hji]; exact h1,
      by rw [hSj j hji]; exact h2⟩
  · intro j j' hjj hj hj'
    have hji : j ≠ i := by rintro rfl; rw [hSi] at hj; exact hj
    have hji' : j' ≠ i := by rintro rfl; rw [hSi] at hj'; exact hj'
    rw [hSj j hji, hSj j' hji'] at *
    exact hg.pendUniq j j' hjj hj hj'
  · intro e' he' hu
    have hu' : HasUnexp G h B e' := by
      obtain ⟨u, h1, p, h2, h3⟩ := hu
      exact ⟨u, h1, p, h2, by rw [← hport]; exact h3⟩
    rw [hdir] at he'
    rcases hmem e' he' with he' | rfl
    · rcases hg.reqs e' he' hu' with h1 | ⟨h1, j, hj⟩ | ⟨h1, j₁, j₂, h12, hj₁, hj₂⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨h1, j, hatt e' j hj⟩)
      · exact Or.inr (Or.inr ⟨h1, j₁, j₂, h12, hatt e' j₁ hj₁, hatt e' j₂ hj₂⟩)
    · have hu'' : HasUnexp G h B e := hu'
      have hai : Att e₁ (S' i) := by rw [hSi]; exact ⟨by simp [s'], rfl⟩
      have hattm : ∀ j, Att e (S j) → Att e₁ (S' j) := fun j hj => hatt e₁ j hj
      rcases hg.reqs e heh hu'' with h1 | ⟨h1, j, hj⟩ | ⟨h1, -⟩
      · exact Or.inr (Or.inl ⟨by simp [e₁, h1], i, hai⟩)
      · exact Or.inr (Or.inr ⟨by simp [e₁, h1], j, i, hnotW j hj.1, hattm j hj, hai⟩)
      · omega

end Take

/-! ## The row `W` -/

section RowW

variable {V : Type*} {D k : ℕ} {G : PortGraph V D} {b h : V} {n : ℕ}
variable {c : Config V (RState D) (RBoard D) D k} {i : Fin k}

lemma inv_act_W_vis [Fintype V] (hn : n = Fintype.card V) (hhb : h ≠ b) (hI : Inv G b h c)
    (hs : c.status i = .here) (hm : (c.state i).mode = .W)
    (hv : (c.board (c.pos i)).visited = true) :
    Inv G b h (actStep (net G) (ignoranceR n D) c i) := by
  have hA := hI.ag i
  simp only [AgOK, hm, hs] at hA
  have hpos : c.pos i = h := hA.1
  rw [hpos] at hv
  by_cases hlen : (c.board h).dir.length = n - 1
  · refine inv_actStep_silent hI (s' := c.state i) (a := .stop (walkOf (c.board h).dir)) ?_
      (sameProj_refl _) ?_
    · simp [ignoranceR, viewOf, actR, hm, hpos, hv, hlen]
    · simp only [AgOK, hm, afterAct_stop]
      exact ⟨hpos, Or.inr ⟨_, rfl, hI.g.cover hhb (hn ▸ hlen)⟩⟩
  · cases ht : takeReq (c.board h).dir with
    | none =>
      refine inv_actStep_silent hI (s' := c.state i) (a := .wait) ?_ (sameProj_refl _) ?_
      · simp [ignoranceR, viewOf, actR, hm, hpos, hv, hlen, ht]
      · simp only [AgOK, hm, afterAct_wait]; exact ⟨hpos, Or.inl trivial⟩
    | some r =>
      obtain ⟨e, d'⟩ := r
      obtain ⟨j₀, hj₀, hje, -, hd'⟩ := takeReq_some ht
      have hext := dirExt_set (x := { e with req := e.req - 1 }) hj₀ (by simp [hje])
        (by simp [hje])
      rw [← hd'] at hext
      set s' : RState D := { c.state i with mode := .GO, fwd := e.fwd, bwd := e.bwd, todo := e.fwd }
      refine inv_actStep_of hI (s' := s') (nb := { c.board h with dir := d' }) (a := .wait)
        ?_ ?_ ?_ ?_
      · simp [ignoranceR, viewOf, actR, hm, hpos, hv, hlen, ht, s']
      · rw [hpos]; exact gInv_take hI.g hv hm ht
      · rw [hpos]
        refine ⟨fun y hy => ?_, fun y p hy => ?_, ?_⟩
        · by_cases hyh : y = h
          · subst hyh; simpa using hy
          · simpa [hyh] using hy
        · by_cases hyh : y = h
          · subst hyh; simpa using hy
          · simpa [hyh] using hy
        · simpa using hext
      · rw [hpos]
        simp only [AgOK, afterAct_wait, Function.update_self]
        refine ⟨⟨{ e with req := e.req - 1 }, ?_, rfl, rfl⟩, hpos ▸ walkOK_start _ _⟩
        rw [hd']; exact List.mem_set hj₀ _

lemma actR_W_unvisited {s : RState D} (hm : s.mode = .W) {B : RBoard D}
    (hB : B.visited = false) (deg : ℕ) (en : Option (Fin D)) :
    actR n s ⟨deg, B, en⟩ = actR n s ⟨deg, homeInit D, en⟩ := by
  simp [actR, hm, hB, homeInit]

/-- **The first action at the home base**: the configuration with the home whiteboard already
initialised satisfies the invariant. -/
lemma inv_homeInit (hhb : h ≠ b) (hI : Inv G b h c) (hv : (c.board h).visited = false) :
    Inv G b h { c with board := Function.update c.board h (homeInit D) } := by
  have hblank := hI.g.blank h hv
  have hdir0 : (c.board h).dir = [] := by rw [hblank]; rfl
  have hallW : ∀ j, (c.state j).mode = .W := by
    intro j
    have hA := hI.ag j
    cases hmode : (c.state j).mode <;> simp only [AgOK, hmode, hdir0, InDir] at hA <;>
      simp_all
  have hnovis : ∀ x, (c.board x).visited = false := by
    intro x
    by_contra hx
    simp only [Bool.not_eq_false] at hx
    rcases hI.g.visReg x hx with ⟨e, he, -⟩ | ⟨j, hj, -⟩
    · rw [hdir0] at he; cases he
    · rw [hallW j] at hj; exact hj
  have hbl : ∀ x, x ≠ h → (Function.update c.board h (homeInit D)) x = blank D := by
    intro x hx; rw [Function.update_of_ne hx]; exact hI.g.blank x (hnovis x)
  have hports : ∀ x p, (Function.update c.board h (homeInit D) x).port p = .unexplored := by
    intro x p
    by_cases hx : x = h
    · subst hx; simp [homeInit]
    · rw [hbl x hx]; rfl
  have hnp : ∀ j, ¬ Pend (c.state j).mode := fun j => by rw [hallW j]; exact id
  have hnr : ∀ j, ¬ Reg (c.state j).mode := fun j => by rw [hallW j]; exact id
  suffices hg : GInv G b h (Function.update c.board h (homeInit D)) c.state by
    refine ⟨hg, fun j => ?_, hI.posb⟩
    have hA := hI.ag j
    simp only [AgOK, hallW j] at hA ⊢
    exact hA
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hxh : x = h
    · subst hxh; simp [homeInit] at hx
    · exact hbl x hxh
  · intro e he
    simp only [Function.update_self, homeInit, List.mem_singleton] at he ⊢
    subst he
    exact ⟨h, ⟨rfl, hhb⟩, ⟨rfl, hhb⟩, by simp, by simp, by simp, le_rfl⟩
  · simp [homeInit]
  · intro x hx
    by_cases hxh : x = h
    · subst hxh; exact Or.inl ⟨⟨[], [], 2⟩, by simp [homeInit], rfl⟩
    · rw [hbl x hxh] at hx; cases hx
  · intro j hj; exact absurd hj (hnr j)
  · intro j _ _ hj; exact absurd hj (hnr j)
  · intro x p _ hx; rw [hports] at hx; cases hx
  · intro x p _ j hj; exact absurd hj (hnp j)
  · intro x p _ hx; rw [hports] at hx; cases hx
  · intro j _ _ hj; exact absurd hj (hnp j)
  · intro e he _
    simp only [Function.update_self, homeInit, List.mem_singleton] at he
    subst he; exact Or.inl rfl

lemma inv_act_W [Fintype V] (hn : n = Fintype.card V) (hhb : h ≠ b) (hI : Inv G b h c)
    (hs : c.status i = .here) (hm : (c.state i).mode = .W) :
    Inv G b h (actStep (net G) (ignoranceR n D) c i) := by
  have hpos : c.pos i = h := by
    have hA := hI.ag i
    simp only [AgOK, hm] at hA
    exact hA.1
  by_cases hv : (c.board h).visited = true
  · exact inv_act_W_vis hn hhb hI hs hm (hpos ▸ hv)
  · have hv' : (c.board h).visited = false := by simpa using hv
    set c₁ : Config V (RState D) (RBoard D) D k :=
      { c with board := Function.update c.board h (homeInit D) } with hc₁
    have heq : actStep (net G) (ignoranceR n D) c i = actStep (net G) (ignoranceR n D) c₁ i := by
      have hr : (ignoranceR n D).act (c.state i) (viewOf (net G) c i) =
          (ignoranceR n D).act (c₁.state i) (viewOf (net G) c₁ i) := by
        simp only [ignoranceR, viewOf, c₁, hpos, Function.update_self]
        exact actR_W_unvisited hm hv' _ _
      unfold actStep
      rw [← hr]
      simp [c₁, hpos]
    rw [heq]
    exact inv_act_W_vis hn hhb (inv_homeInit hhb hI hv') hs hm (by simp [c₁, hpos, homeInit])

end RowW

/-! ## Helpers for the events that change one agent and one whiteboard -/

section Helpers

variable {V : Type*} {D k : ℕ} {G : PortGraph V D} {b h : V}

@[simp] lemma setPort_visited (B : RBoard D) (p : Fin D) (st : PState) :
    (setPort B p st).visited = B.visited := rfl

@[simp] lemma setPort_dir (B : RBoard D) (p : Fin D) (st : PState) :
    (setPort B p st).dir = B.dir := rfl

lemma setPort_port (B : RBoard D) (p r : Fin D) (st : PState) :
    (setPort B p st).port r = if r = p then st else B.port r := by
  simp [setPort, Function.update_apply]

/-- The attachments survive a change of the state of `i` that keeps its node and does not make
it wait. -/
lemma att_update {S : Fin k → RState D} {i : Fin k} {s' : RState D}
    (hs : ∀ e, Att e (S i) → Att e s') :
    ∀ e j, Att e (S j) → Att e (Function.update S i s' j) := by
  intro e j hj
  by_cases hji : j = i
  · subst hji; simpa using hs e hj
  · rw [upd_ne hji]; exact hj

/-- `reqs` survives when the directory and the attachments survive and no unexplored port
appears. -/
lemma reqs_of {B B' : V → RBoard D} {S S' : Fin k → RState D} (hg : GInv G b h B S)
    (hd : (B' h).dir = (B h).dir) (hu : ∀ e, HasUnexp G h B' e → HasUnexp G h B e)
    (ha : ∀ e j, Att e (S j) → Att e (S' j)) :
    ∀ e ∈ (B' h).dir, HasUnexp G h B' e →
      e.req = 2 ∨ (e.req = 1 ∧ ∃ i, Att e (S' i)) ∨
        (e.req = 0 ∧ ∃ i₁ i₂, i₁ ≠ i₂ ∧ Att e (S' i₁) ∧ Att e (S' i₂)) := by
  intro e he hue
  rw [hd] at he
  rcases hg.reqs e he (hu e hue) with h1 | ⟨h1, j, hj⟩ | ⟨h1, j₁, j₂, h12, hj₁, hj₂⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl ⟨h1, j, ha e j hj⟩)
  · exact Or.inr (Or.inr ⟨h1, j₁, j₂, h12, ha e j₁ hj₁, ha e j₂ hj₂⟩)

end Helpers

/-! ## `X → OUT`: the first half of a cautious step -/

section RowXO

variable {V : Type*} {D k : ℕ} {G : PortGraph V D} {b h : V} {n : ℕ}
variable {c : Config V (RState D) (RBoard D) D k} {i : Fin k}

lemma inv_act_X_some (hI : Inv G b h c) (hs : c.status i = .here) (hm : (c.state i).mode = .X)
    {p : Fin D} (hp : firstUnexp (G.degree (c.pos i)) (c.board (c.pos i)).port = some p) :
    Inv G b h (actStep (net G) (ignoranceR n D) c i) := by
  have hg := hI.g
  have hA := hI.ag i
  simp only [AgOK, hm, hs] at hA
  obtain ⟨hin, -, hf⟩ := hA
  obtain ⟨hpd, hpu⟩ := firstUnexp_some hp
  set u := c.pos i with hu
  obtain ⟨u', hsf, -, hvu, -⟩ := hg.entry_of hin
  have hux : u' = u := safeP_unique hsf hf
  subst hux
  set nb := setPort (c.board u) p .dangerous with hnb
  set B' := Function.update c.board u nb with hB'
  set s' : RState D := { c.state i with mode := .OUT, p := some p } with hs'
  set S' := Function.update c.state i s' with hS'
  have hvis : ∀ y, (B' y).visited = (c.board y).visited := by
    intro y; by_cases hy : y = u
    · subst hy; simp [B', nb]
    · simp [B', hy]
  have hdirB : ∀ y, (B' y).dir = (c.board y).dir := by
    intro y; by_cases hy : y = u
    · subst hy; simp [B', nb]
    · simp [B', hy]
  have hport : ∀ y r, ¬ (y = u ∧ r = p) → (B' y).port r = (c.board y).port r := by
    intro y r hyr; by_cases hy : y = u
    · subst hy
      have hrp : r ≠ p := fun hr => hyr ⟨rfl, hr⟩
      simp [B', nb, setPort_port, hrp]
    · simp [B', hy]
  have hportu : (B' u).port p = .dangerous := by simp [B', nb, setPort_port]
  have hunexp : ∀ y r, (B' y).port r = .unexplored → (c.board y).port r = .unexplored := by
    intro y r hy
    by_cases hyr : y = u ∧ r = p
    · obtain ⟨rfl, rfl⟩ := hyr; rw [hportu] at hy; cases hy
    · rwa [hport y r hyr] at hy
  have hSi : S' i = s' := by simp [S']
  have hSj : ∀ j, j ≠ i → S' j = c.state j := fun j hj => upd_ne hj
  have hmono : BoardMono h c.board B' := by
    refine ⟨fun y hy => (hvis y).symm ▸ hy, fun y r hy hy' => hy (hunexp y r hy'), ?_⟩
    rw [hdirB h]; exact fun e he => ⟨e, he, rfl, rfl⟩
  have hr : (ignoranceR n D).act (c.state i) (viewOf (net G) c i) = (s', nb, .go p) := by
    simp [ignoranceR, viewOf, actR, hm, hp, s', nb, u]
  have hgB : GInv G b h B' S' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y hy
      rw [hvis] at hy
      have hyu : y ≠ u := by rintro rfl; rw [hvu] at hy; cases hy
      rw [show B' y = c.board y by simp [B', hyu]]; exact hg.blank y hy
    · intro e he
      rw [hdirB] at he ⊢
      exact entryOK_mono (fun y hy => (hvis y).symm ▸ hy) le_rfl (hg.entries e he)
    · rw [hdirB]; exact hg.nodup
    · intro y hy
      rw [hvis] at hy
      rcases hg.visReg y hy with ⟨e, he, hfe⟩ | ⟨j, hj, htj⟩
      · exact Or.inl ⟨e, (hdirB h).symm ▸ he, hfe⟩
      · have hji : j ≠ i := by rintro rfl; rw [hm] at hj; exact hj
        exact Or.inr ⟨j, by rw [hSj j hji]; exact hj, by rw [hSj j hji]; exact htj⟩
    · intro j hj e he
      have hji : j ≠ i := by rintro rfl; rw [hSi] at hj; exact hj
      rw [hSj j hji] at hj ⊢
      rw [hdirB] at he
      exact hg.regNew j hj e he
    · intro j j' hjj hj hj'
      have hji : j ≠ i := by rintro rfl; rw [hSi] at hj; exact hj
      have hji' : j' ≠ i := by rintro rfl; rw [hSi] at hj'; exact hj'
      rw [hSj j hji, hSj j' hji'] at *
      exact hg.regUniq j j' hjj hj hj'
    · intro y r hr hy
      have hyr : ¬ (y = u ∧ r = p) := by
        rintro ⟨rfl, rfl⟩; rw [hportu] at hy; cases hy
      rw [hport y r hyr] at hy
      obtain ⟨h1, h2⟩ := hg.explored y r hr hy
      exact ⟨h1, (hvis _).symm ▸ h2⟩
    · intro y r hy j hj
      by_cases hji : j = i
      · subst hji
        rw [hSi]
        rintro ⟨hfy, hpr⟩
        have hfy' : follow (net G) h (c.state j).fwd = some y := hfy
        rw [hf] at hfy'
        have hyu : y = u := (Option.some.inj hfy').symm
        simp only [s', Option.some.injEq] at hpr
        subst hpr
        rw [hyu, hportu] at hy; cases hy
      · rw [hSj j hji] at hj ⊢
        exact hg.unexp y r (hunexp y r hy) j hj
    · intro y r hr hy
      by_cases hyr : y = u ∧ r = p
      · obtain ⟨rfl, rfl⟩ := hyr
        exact ⟨i, by rw [hSi]; trivial, by rw [hSi]; exact hf, by rw [hSi]⟩
      · rw [hport y r hyr] at hy
        obtain ⟨j, hj, h1, h2⟩ := hg.dang y r hr hy
        have hji : j ≠ i := by rintro rfl; rw [hm] at hj; exact hj
        exact ⟨j, by rw [hSj j hji]; exact hj, by rw [hSj j hji]; exact h1,
          by rw [hSj j hji]; exact h2⟩
    · have key : ∀ j, j ≠ i → Pend (c.state j).mode → follow (net G) h (c.state j).fwd = some u →
          (c.state j).p = some p → False := by
        intro j _ hj h1 h2
        exact hg.unexp u p hpu j hj ⟨h1, h2⟩
      intro j j' hjj hj hj' hfj hpj
      by_cases hji : j = i
      · subst hji
        have hji' : j' ≠ j := Ne.symm hjj
        rw [hSi, hSj j' hji'] at *
        exact key j' hji' hj' (hfj ▸ hf) hpj.symm
      · by_cases hji' : j' = i
        · subst hji'
          rw [hSi, hSj j hji] at *
          exact key j hji hj (hfj.trans hf) hpj
        · rw [hSj j hji, hSj j' hji'] at *
          exact hg.pendUniq j j' hjj hj hj' hfj hpj
    · exact reqs_of hg (hdirB h) (fun e he => hasUnexp_of_mono hmono he)
        (att_update (fun e he => ⟨by simp [s'], he.2⟩))
  have hiB : AgOK G b h B' s' u (afterAct (net G) u (.go p)) (c.entry i) := by
    rw [afterAct_go hpd]
    simp only [AgOK]
    refine ⟨?_, p, u, rfl, hf, hpd, Or.inl ⟨rfl, rfl⟩⟩
    rw [hdirB h]; exact hin
  exact inv_actStep_of hI hr hgB hmono hiB

end RowXO

/-! ## A port becomes explored; an agent ends its cautious step -/

section Explore

variable {V : Type*} {D k : ℕ} {G : PortGraph V D} {b h : V}
variable {B : V → RBoard D} {S : Fin k → RState D}

/-- **A port of a visited node becomes explored**, its far end being visited and not `b`. -/
lemma gInv_explore (hg : GInv G b h B S) {y : V} {r : Fin D} (hy : (B y).visited = true)
    (hr : r.val < G.degree y → G.nbr y r ≠ b ∧ (B (G.nbr y r)).visited = true) :
    GInv G b h (Function.update B y (setPort (B y) r .explored)) S := by
  set B' := Function.update B y (setPort (B y) r .explored) with hB'
  have hvis : ∀ z, (B' z).visited = (B z).visited := by
    intro z; by_cases hz : z = y
    · subst hz; simp [B']
    · simp [B', hz]
  have hdirB : ∀ z, (B' z).dir = (B z).dir := by
    intro z; by_cases hz : z = y
    · subst hz; simp [B']
    · simp [B', hz]
  have hport : ∀ z t, ¬ (z = y ∧ t = r) → (B' z).port t = (B z).port t := by
    intro z t hzt; by_cases hz : z = y
    · subst hz
      have htr : t ≠ r := fun ht => hzt ⟨rfl, ht⟩
      simp [B', setPort_port, htr]
    · simp [B', hz]
  have hporty : (B' y).port r = .explored := by simp [B', setPort_port]
  have hunexp : ∀ z t, (B' z).port t = .unexplored → (B z).port t = .unexplored := by
    intro z t hz
    by_cases hzt : z = y ∧ t = r
    · obtain ⟨rfl, rfl⟩ := hzt; rw [hporty] at hz; cases hz
    · rwa [hport z t hzt] at hz
  have hmono : BoardMono h B B' := by
    refine ⟨fun z hz => (hvis z).symm ▸ hz, fun z t hz hz' => hz (hunexp z t hz'), ?_⟩
    rw [hdirB h]; exact fun e he => ⟨e, he, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hg.pendUniq, ?_⟩
  · intro z hz
    rw [hvis] at hz
    have hzy : z ≠ y := by rintro rfl; rw [hy] at hz; cases hz
    rw [show B' z = B z by simp [B', hzy]]; exact hg.blank z hz
  · intro e he
    rw [hdirB] at he ⊢
    exact entryOK_mono (fun z hz => (hvis z).symm ▸ hz) le_rfl (hg.entries e he)
  · rw [hdirB]; exact hg.nodup
  · intro z hz
    rw [hvis] at hz
    rcases hg.visReg z hz with ⟨e, he, hfe⟩ | h2
    · exact Or.inl ⟨e, (hdirB h).symm ▸ he, hfe⟩
    · exact Or.inr h2
  · intro j hj e he
    rw [hdirB] at he
    exact hg.regNew j hj e he
  · exact hg.regUniq
  · intro z t ht hz
    by_cases hzt : z = y ∧ t = r
    · obtain ⟨rfl, rfl⟩ := hzt
      obtain ⟨h1, h2⟩ := hr ht
      exact ⟨h1, (hvis _).symm ▸ h2⟩
    · rw [hport z t hzt] at hz
      obtain ⟨h1, h2⟩ := hg.explored z t ht hz
      exact ⟨h1, (hvis _).symm ▸ h2⟩
  · intro z t hz j hj
    exact hg.unexp z t (hunexp z t hz) j hj
  · intro z t ht hz
    have hzt : ¬ (z = y ∧ t = r) := by
      rintro ⟨rfl, rfl⟩; rw [hporty] at hz; cases hz
    rw [hport z t hzt] at hz
    exact hg.dang z t ht hz
  · exact reqs_of hg (hdirB h) (fun e he => hasUnexp_of_mono hmono he) (fun _ _ hj => hj)

lemma boardMono_explore {y : V} {r : Fin D} :
    BoardMono h B (Function.update B y (setPort (B y) r .explored)) := by
  refine ⟨fun z hz => ?_, fun z t hz => ?_, fun e he => ?_⟩
  · by_cases hzy : z = y
    · subst hzy; simpa using hz
    · simpa [hzy] using hz
  · by_cases hzy : z = y
    · subst hzy
      simp only [Function.update_self, setPort_port]
      split_ifs <;> simp_all
    · simpa [hzy] using hz
  · refine ⟨e, ?_, rfl, rfl⟩
    by_cases hhy : h = y
    · subst hhy; simpa using he
    · simpa [hhy] using he

/-- **An agent ends its cautious step** (it leaves the modes with a pending port), its pending
port being no longer dangerous. -/
lemma gInv_unpend (hg : GInv G b h B S) {i : Fin k} {s' : RState D}
    (hp' : ¬ Pend s'.mode) (hreg : Reg s'.mode ↔ Reg (S i).mode)
    (hW : s'.mode ≠ .W) (hWi : (S i).mode ≠ .W) (hf : s'.fwd = (S i).fwd) (hpp : s'.p = (S i).p)
    (hnd : ∀ y r, follow (net G) h (S i).fwd = some y → (S i).p = some r →
      (B y).port r ≠ .dangerous) :
    GInv G b h B (Function.update S i s') := by
  set S' := Function.update S i s' with hS'
  have hSi : S' i = s' := by simp [S']
  have hSj : ∀ j, j ≠ i → S' j = S j := fun j hj => upd_ne hj
  have hpend : ∀ j, Pend (S' j).mode → j ≠ i ∧ Pend (S j).mode := by
    intro j hj
    have hji : j ≠ i := by rintro rfl; rw [hSi] at hj; exact hp' hj
    exact ⟨hji, by rw [← hSj j hji]; exact hj⟩
  have ht : ∀ j, target G h (S' j) = target G h (S j) := by
    intro j; by_cases hji : j = i
    · subst hji; simp only [target, hSi, hf, hpp]
    · rw [hSj j hji]
  have hregj : ∀ j, Reg (S' j).mode ↔ Reg (S j).mode := by
    intro j; by_cases hji : j = i
    · subst hji; rw [hSi]; exact hreg
    · rw [hSj j hji]
  have hatt : ∀ e j, Att e (S j) → Att e (S' j) := by
    intro e j hj; by_cases hji : j = i
    · subst hji; rw [hSi]; exact ⟨hW, hf.trans hj.2⟩
    · rw [hSj j hji]; exact hj
  refine ⟨hg.blank, hg.entries, hg.nodup, ?_, ?_, ?_, hg.explored, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases hg.visReg x hx with h1 | ⟨j, hj, htj⟩
    · exact Or.inl h1
    · exact Or.inr ⟨j, (hregj j).mpr hj, (ht j).trans htj⟩
  · intro j hj e he
    rw [ht j]; exact hg.regNew j ((hregj j).mp hj) e he
  · intro j j' hjj hj hj'
    rw [ht j, ht j']; exact hg.regUniq j j' hjj ((hregj j).mp hj) ((hregj j').mp hj')
  · intro x r hx j hj
    obtain ⟨hji, hj'⟩ := hpend j hj
    rw [hSj j hji]; exact hg.unexp x r hx j hj'
  · intro x r hr hx
    obtain ⟨j, hj, h1, h2⟩ := hg.dang x r hr hx
    have hji : j ≠ i := by
      rintro rfl; exact hnd x r h1 h2 hx
    exact ⟨j, by rw [hSj j hji]; exact hj, by rw [hSj j hji]; exact h1,
      by rw [hSj j hji]; exact h2⟩
  · intro j j' hjj hj hj'
    obtain ⟨hji, hj1⟩ := hpend j hj
    obtain ⟨hji', hj1'⟩ := hpend j' hj'
    rw [hSj j hji, hSj j' hji']
    exact hg.pendUniq j j' hjj hj1 hj1'
  · exact reqs_of hg rfl (fun _ he => he) hatt

end Explore

/-! ## The agents on duty stand on visited nodes -/

section NodeVisited

variable {V : Type*} {D k : ℕ} {G : PortGraph V D} {b h : V}
variable {c : Config V (RState D) (RBoard D) D k}

lemma Inv.inDir (hI : Inv G b h c) (j : Fin k) (hj : (c.state j).mode ≠ .W) :
    InDir (c.board h).dir (c.state j) := by
  have hA := hI.ag j
  cases hmode : (c.state j).mode <;> simp only [AgOK, hmode] at hA
  · exact absurd hmode hj
  all_goals exact hA.1

lemma Inv.node_visited (hI : Inv G b h c) (j : Fin k) (hj : (c.state j).mode ≠ .W) :
    ∃ x, SafeP (net G) b h (c.state j).fwd x ∧ (c.board x).visited = true := by
  obtain ⟨u, h1, -, h3, -⟩ := hI.g.entry_of (hI.inDir j hj)
  exact ⟨u, h1, h3⟩

/-- The target of a registrar is a visited node. -/
lemma Inv.target_visited (hI : Inv G b h c) (j : Fin k) (hj : Reg (c.state j).mode) :
    ∃ v, target G h (c.state j) = some v ∧ (c.board v).visited = true := by
  have hA := hI.ag j
  cases hmode : (c.state j).mode <;> simp only [AgOK, hmode] at hA <;>
    simp only [hmode, Reg] at hj
  · obtain ⟨-, p, u, hp, hf, hpu, -, hv, -⟩ := hA
    exact ⟨G.nbr u p, by simp [target, hp, follow_snoc hf hpu], hv⟩
  · obtain ⟨-, p, u, hp, hf, hpu, -, hv, -⟩ := hA
    exact ⟨G.nbr u p, by simp [target, hp, follow_snoc hf hpu], hv⟩

/-- A nonempty directory lies at a visited home base. -/
lemma GInv.home_visited {B : V → RBoard D} {S : Fin k → RState D} (hg : GInv G b h B S)
    {e : Entry D} (he : e ∈ (B h).dir) : (B h).visited = true := by
  by_contra hv
  simp only [Bool.not_eq_true] at hv
  rw [hg.blank h hv] at he
  cases he

end NodeVisited

/-! ## The rows `OUT`, `BACK`, `BACKNEW` -/

section RowOUT

variable {V : Type*} {D k : ℕ} {G : PortGraph V D} {b h : V} {n : ℕ}
variable {c : Config V (RState D) (RBoard D) D k} {i : Fin k}

lemma newBoard_port_ne_dangerous (q r : Fin D) : (newBoard q).port r ≠ .dangerous := by
  simp only [newBoard, Function.update_apply]
  split_ifs <;> simp

lemma newBoard_port_explored {q r : Fin D} (h : (newBoard q).port r = .explored) : r = q := by
  simp only [newBoard, Function.update_apply] at h
  split_ifs at h with hr
  · exact hr

/-- **The `OUT` row, at a new node**: the node becomes visited and the agent its registrar. -/
lemma inv_act_OUT_new (hI : Inv G b h c) (hm : (c.state i).mode = .OUT)
    (hin : InDir (c.board h).dir (c.state i)) {p : Fin D} {u : V} (hp : (c.state i).p = some p)
    (hf : follow (net G) h (c.state i).fwd = some u) (hpu : p.val < G.degree u)
    (hpos : c.pos i = G.nbr u p) (hen : c.entry i = some (G.rev u p))
    (hvv : (c.board (c.pos i)).visited = false) :
    Inv G b h (actStep (net G) (ignoranceR n D) c i) := by
  have hg := hI.g
  set v := c.pos i with hv
  set q := G.rev u p with hqdef
  have hq : q.val < G.degree v := hpos ▸ G.rev_valid u p hpu
  have hnq : G.nbr v q = u := by rw [hpos]; exact G.rev_spec u p hpu
  obtain ⟨u', hsf, -, hvu, -⟩ := hg.entry_of hin
  have hu : u' = u := safeP_unique hsf hf
  subst hu
  have hvb : v ≠ b := hI.posb i
  have hblank : c.board v = blank D := hg.blank v hvv
  obtain ⟨e₀, he₀, -⟩ := id hin
  have hhv : (c.board h).visited = true := hg.home_visited he₀
  have hvh : v ≠ h := by rintro hvh; rw [hvh, hhv] at hvv; cases hvv
  have hvu' : v ≠ u' := by rintro hvu'; rw [hvu', hvu] at hvv; cases hvv
  set nb : RBoard D := newBoard q with hnb
  set B' := Function.update c.board v nb with hB'
  set s' : RState D := { c.state i with mode := .BACKNEW, q := some q } with hs'
  set S' := Function.update c.state i s' with hS'
  have hBv : B' v = nb := by simp [B']
  have hBy : ∀ y, y ≠ v → B' y = c.board y := fun y hy => by simp [B', hy]
  have hdirB : (B' h).dir = (c.board h).dir := by rw [hBy h (Ne.symm hvh)]
  have hSi : S' i = s' := by simp [S']
  have hSj : ∀ j, j ≠ i → S' j = c.state j := fun j hj => upd_ne hj
  have hvisB : ∀ y, (c.board y).visited = true → (B' y).visited = true := by
    intro y hy
    by_cases hyv : y = v
    · subst hyv; rw [hBv]; rfl
    · rw [hBy y hyv]; exact hy
  have hnodev : ∀ x, (c.board x).visited = true → x ≠ v := by
    rintro x hx rfl; rw [hvv] at hx; cases hx
  have htarget : target G h s' = some v := by
    simp only [target, s', hp, Option.toList_some]
    rw [follow_snoc hf hpu, hpos]
  -- the node of an agent with a pending port is visited, hence not `v`
  have hpendnode : ∀ j, Pend (S' j).mode → ∃ x, follow (net G) h (S' j).fwd = some x ∧ x ≠ v := by
    intro j hj
    by_cases hji : j = i
    · subst hji; rw [hSi]; exact ⟨u', hf, Ne.symm hvu'⟩
    · rw [hSj j hji] at hj ⊢
      obtain ⟨x, hx, hxv⟩ := hI.node_visited j (pend_ne_W hj)
      exact ⟨x, safeP_follow hx, hnodev x hxv⟩
  have hmono : BoardMono h c.board B' := by
    refine ⟨hvisB, fun y r hy => ?_, ?_⟩
    · by_cases hyv : y = v
      · subst hyv; rw [hblank] at hy; exact absurd rfl hy
      · rw [hBy y hyv]; exact hy
    · rw [hdirB]; exact fun e he => ⟨e, he, rfl, rfl⟩
  have hr : (ignoranceR n D).act (c.state i) (viewOf (net G) c i) = (s', nb, .go q) := by
    simp [ignoranceR, viewOf, actR, hm, hen, hvv, s', nb, q, v]
  have hgB : GInv G b h B' S' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y hy
      by_cases hyv : y = v
      · subst hyv; rw [hBv] at hy; cases hy
      · rw [hBy y hyv] at hy ⊢; exact hg.blank y hy
    · intro e he
      rw [hdirB] at he ⊢
      exact entryOK_mono hvisB le_rfl (hg.entries e he)
    · rw [hdirB]; exact hg.nodup
    · intro y hy
      by_cases hyv : y = v
      · subst hyv
        exact Or.inr ⟨i, by rw [hSi]; trivial, by rw [hSi]; exact htarget⟩
      · rw [hBy y hyv] at hy
        rcases hg.visReg y hy with ⟨e, he, hfe⟩ | ⟨j, hj, htj⟩
        · exact Or.inl ⟨e, hdirB ▸ he, hfe⟩
        · have hji : j ≠ i := by rintro rfl; rw [hm] at hj; exact hj
          exact Or.inr ⟨j, by rw [hSj j hji]; exact hj, by rw [hSj j hji]; exact htj⟩
    · intro j hj e he
      rw [hdirB] at he
      by_cases hji : j = i
      · subst hji
        rw [hSi, htarget]
        obtain ⟨x, hx, -, hxv⟩ := hg.node_some he
        rw [hx]; intro hxv'; exact hnodev x hxv (Option.some.inj hxv')
      · rw [hSj j hji] at hj ⊢; exact hg.regNew j hj e he
    · have key : ∀ j, j ≠ i → Reg (c.state j).mode → target G h (c.state j) ≠ some v := by
        intro j _ hj
        obtain ⟨w, hw, hwv⟩ := hI.target_visited j hj
        rw [hw]; intro hw'; exact hnodev w hwv (Option.some.inj hw')
      intro j j' hjj hj hj'
      by_cases hji : j = i
      · subst hji
        have hji' : j' ≠ j := Ne.symm hjj
        rw [hSi, hSj j' hji', htarget] at *
        exact fun h' => key j' hji' hj' h'.symm
      · by_cases hji' : j' = i
        · subst hji'
          rw [hSi, hSj j hji, htarget] at *
          exact key j hji hj
        · rw [hSj j hji, hSj j' hji'] at *
          exact hg.regUniq j j' hjj hj hj'
    · intro y r hr hy
      by_cases hyv : y = v
      · subst hyv
        rw [hBv] at hy
        have := newBoard_port_explored hy
        subst this
        rw [hnq]
        exact ⟨safeP_tgt hsf, hvisB _ hvu⟩
      · rw [hBy y hyv] at hy
        obtain ⟨h1, h2⟩ := hg.explored y r hr hy
        exact ⟨h1, hvisB _ h2⟩
    · intro y r hy j hj
      by_cases hyv : y = v
      · subst hyv
        obtain ⟨x, hx, hxv⟩ := hpendnode j hj
        rintro ⟨hfy, -⟩
        rw [hx] at hfy; exact hxv (Option.some.inj hfy)
      · rw [hBy y hyv] at hy
        by_cases hji : j = i
        · subst hji
          rw [hSi]
          exact hg.unexp y r hy j (by rw [hm]; trivial)
        · rw [hSj j hji] at hj ⊢
          exact hg.unexp y r hy j hj
    · intro y r hr hy
      by_cases hyv : y = v
      · subst hyv; rw [hBv] at hy; exact absurd hy (newBoard_port_ne_dangerous q r)
      · rw [hBy y hyv] at hy
        obtain ⟨j, hj, h1, h2⟩ := hg.dang y r hr hy
        by_cases hji : j = i
        · subst hji
          exact ⟨j, by rw [hSi]; trivial, by rw [hSi]; exact h1, by rw [hSi]; exact h2⟩
        · exact ⟨j, by rw [hSj j hji]; exact hj, by rw [hSj j hji]; exact h1,
            by rw [hSj j hji]; exact h2⟩
    · have hP : ∀ j, Pend (S' j).mode → Pend (c.state j).mode := by
        intro j hj; by_cases hji : j = i
        · subst hji; rw [hm]; trivial
        · rwa [hSj j hji] at hj
      have hF : ∀ j, (S' j).fwd = (c.state j).fwd ∧ (S' j).p = (c.state j).p := by
        intro j; by_cases hji : j = i
        · subst hji; rw [hSi]; exact ⟨rfl, rfl⟩
        · rw [hSj j hji]; exact ⟨rfl, rfl⟩
      intro j j' hjj hj hj' hfj hpj
      rw [(hF j).1, (hF j').1] at hfj
      rw [(hF j).2, (hF j').2] at hpj
      exact hg.pendUniq j j' hjj (hP j hj) (hP j' hj') hfj hpj
    · refine reqs_of hg hdirB (fun e he => ?_) (att_update (fun e he => ⟨by simp [s'], he.2⟩))
      obtain ⟨x, hx, r, hr, hxr⟩ := he
      refine ⟨x, hx, r, hr, ?_⟩
      by_cases hxv : x = v
      · rw [hxv, hblank]; rfl
      · rwa [hBy x hxv] at hxr
  have hiB : AgOK G b h B' s' v (afterAct (net G) v (.go q)) (c.entry i) := by
    rw [afterAct_go hq]
    simp only [AgOK]
    refine ⟨by rw [hdirB]; exact hin, p, u', hp, hf, hpu, by rw [← hpos]; exact hvb,
      by rw [← hpos, hBv]; rfl, rfl, Or.inl ⟨rfl, hpos⟩⟩
  exact inv_actStep_of hI hr hgB hmono hiB

/-- **The `OUT` row**: back along the link just used, marking its port explored. -/
lemma inv_act_OUT (hI : Inv G b h c) (hs : c.status i = .here) (hm : (c.state i).mode = .OUT) :
    Inv G b h (actStep (net G) (ignoranceR n D) c i) := by
  have hg := hI.g
  have hA := hI.ag i
  simp only [AgOK, hm, hs] at hA
  obtain ⟨hin, p, u, hp, hf, hpu, hst⟩ := hA
  rcases hst with ⟨h1, -⟩ | ⟨-, hpos, hen⟩ | ⟨h3, -⟩
  · cases h1
  · by_cases hvv : (c.board (c.pos i)).visited = true
    · set v := c.pos i with hv
      set q := G.rev u p with hqdef
      have hq : q.val < G.degree v := hpos ▸ G.rev_valid u p hpu
      have hnq : G.nbr v q = u := by rw [hpos]; exact G.rev_spec u p hpu
      obtain ⟨u', hsf, -, hvu, -⟩ := hg.entry_of hin
      have hu : u' = u := safeP_unique hsf hf
      subst hu
      have hvb : v ≠ b := hI.posb i
      set nb : RBoard D := setPort (c.board v) q .explored with hnb
      set s' : RState D := { c.state i with mode := .BACK } with hs'
      have hr : (ignoranceR n D).act (c.state i) (viewOf (net G) c i) = (s', nb, .go q) := by
        simp [ignoranceR, viewOf, actR, hm, hen, hvv, s', nb, q, v]
      have hgB : GInv G b h (Function.update c.board v nb) (Function.update c.state i s') := by
        have h1 : GInv G b h c.board (Function.update c.state i s') :=
          gInv_of_sameProj hg (sameProj_update (by simp [SameProj, s', hm]))
        exact gInv_explore h1 hvv (fun _ => by rw [hnq]; exact ⟨safeP_tgt hsf, hvu⟩)
      have hmono : BoardMono h c.board (Function.update c.board v nb) := boardMono_explore
      have hiB : AgOK G b h (Function.update c.board v nb) s' v (afterAct (net G) v (.go q))
          (c.entry i) := by
        rw [afterAct_go hq]
        simp only [AgOK]
        refine ⟨?_, p, u', hp, hf, hpu, by rw [← hpos]; exact hvb, ?_, Or.inl ⟨rfl, hpos⟩⟩
        · rw [update_dir_of (by simp [nb])]; exact hin
        · rw [← hpos]; simpa [nb] using hvv
      exact inv_actStep_of hI hr hgB hmono hiB
    · exact inv_act_OUT_new hI hm hin hp hf hpu hpos hen (by simpa using hvv)
  · cases h3

/-- **The `BACK` row**: the pending port becomes explored; the agent resumes its expansion. -/
lemma inv_act_BACK (hI : Inv G b h c) (hs : c.status i = .here) (hm : (c.state i).mode = .BACK) :
    Inv G b h (actStep (net G) (ignoranceR n D) c i) := by
  have hg := hI.g
  have hA := hI.ag i
  simp only [AgOK, hm, hs] at hA
  obtain ⟨hin, p, u, hp, hf, hpu, hnb, hvis, hst⟩ := hA
  rcases hst with ⟨h1, -⟩ | ⟨-, hpos⟩
  · cases h1
  obtain ⟨u', hsf, -, hvu, -⟩ := hg.entry_of hin
  have hu : u' = u := safeP_unique hsf hf
  subst hu
  set nb : RBoard D := setPort (c.board (c.pos i)) p .explored with hnbd
  set s' : RState D := { c.state i with mode := .X } with hs'
  have hr : (ignoranceR n D).act (c.state i) (viewOf (net G) c i) = (s', nb, .wait) := by
    simp [ignoranceR, viewOf, actR, hm, hp, markExplored, s', nb]
  have hvx : (c.board (c.pos i)).visited = true := hpos ▸ hvu
  have h1 : GInv G b h (Function.update c.board (c.pos i) nb) c.state :=
    gInv_explore hg hvx (fun _ => by rw [hpos]; exact ⟨hnb, hvis⟩)
  have hgB : GInv G b h (Function.update c.board (c.pos i) nb) (Function.update c.state i s') := by
    refine gInv_unpend h1 (by simp [s']) (by simp [s', hm]) (by simp [s']) (by simp [hm]) rfl rfl ?_
    intro y r hy hr
    rw [hf] at hy
    have hyu : y = c.pos i := (Option.some.inj hy).symm.trans hpos.symm
    rw [hp] at hr
    cases hr
    rw [hyu]
    simp [nb, setPort_port]
  have hmono : BoardMono h c.board (Function.update c.board (c.pos i) nb) := boardMono_explore
  have hiB : AgOK G b h (Function.update c.board (c.pos i) nb) s' (c.pos i)
      (afterAct (net G) (c.pos i) .wait) (c.entry i) := by
    simp only [AgOK, afterAct_wait]
    refine ⟨?_, trivial, hpos ▸ hf⟩
    rw [update_dir_of (by simp [nb])]; exact hin
  exact inv_actStep_of hI hr hgB hmono hiB

/-- **The `BACKNEW` row**: the pending port becomes explored; the registrar starts home. -/
lemma inv_act_BACKNEW (hI : Inv G b h c) (hs : c.status i = .here)
    (hm : (c.state i).mode = .BACKNEW) :
    Inv G b h (actStep (net G) (ignoranceR n D) c i) := by
  have hg := hI.g
  have hA := hI.ag i
  simp only [AgOK, hm, hs] at hA
  obtain ⟨hin, p, u, hp, hf, hpu, hnb, hvis, hq, hst⟩ := hA
  rcases hst with ⟨h1, -⟩ | ⟨-, hpos⟩
  · cases h1
  obtain ⟨u', hsf, -, hvu, -⟩ := hg.entry_of hin
  have hu : u' = u := safeP_unique hsf hf
  subst hu
  set nb : RBoard D := setPort (c.board (c.pos i)) p .explored with hnbd
  set s' : RState D := { c.state i with mode := .REG, todo := (c.state i).bwd } with hs'
  have hr : (ignoranceR n D).act (c.state i) (viewOf (net G) c i) = (s', nb, .wait) := by
    simp [ignoranceR, viewOf, actR, hm, hp, markExplored, s', nb]
  have hvx : (c.board (c.pos i)).visited = true := hpos ▸ hvu
  have h1 : GInv G b h (Function.update c.board (c.pos i) nb) c.state :=
    gInv_explore hg hvx (fun _ => by rw [hpos]; exact ⟨hnb, hvis⟩)
  have hgB : GInv G b h (Function.update c.board (c.pos i) nb) (Function.update c.state i s') := by
    refine gInv_unpend h1 (by simp [s']) (by simp [s', hm]) (by simp [s']) (by simp [hm]) rfl rfl ?_
    intro y r hy hr
    rw [hf] at hy
    have hyu : y = c.pos i := (Option.some.inj hy).symm.trans hpos.symm
    rw [hp] at hr
    cases hr
    rw [hyu]
    simp [nb, setPort_port]
  have hmono : BoardMono h c.board (Function.update c.board (c.pos i) nb) := boardMono_explore
  have hiB : AgOK G b h (Function.update c.board (c.pos i) nb) s' (c.pos i)
      (afterAct (net G) (c.pos i) .wait) (c.entry i) := by
    simp only [AgOK, afterAct_wait]
    refine ⟨?_, p, u', hp, hf, hpu, hnb, hmono.1 _ hvis, hq, ?_⟩
    · rw [update_dir_of (by simp [nb])]; exact hin
    · rw [← hpos]; exact walkOK_start _ _
  exact inv_actStep_of hI hr hgB hmono hiB

end RowOUT

/-! ## Registration at the home base; the end of a duty -/

section RowREG

variable {V : Type*} {D k : ℕ} {G : PortGraph V D} {b h : V} {n : ℕ}
variable {c : Config V (RState D) (RBoard D) D k} {i : Fin k}

/-- **The registration** (`REG` at the home base): the target becomes a new entry. -/
lemma inv_act_REG_nil (hI : Inv G b h c) (hs : c.status i = .here) (hm : (c.state i).mode = .REG)
    (ht : (c.state i).todo = []) :
    Inv G b h (actStep (net G) (ignoranceR n D) c i) := by
  have hg := hI.g
  have hA := hI.ag i
  simp only [AgOK, hm, hs] at hA
  obtain ⟨hin, p, u, hp, hf, hpu, hnb, hvis, hq, hw⟩ := hA
  obtain ⟨u', hsf, hsb, hvu, hlf, hlb⟩ := hg.entry_of hin
  have hu : u' = u := safeP_unique hsf hf
  subst hu
  rw [ht] at hw
  have hposh : c.pos i = h := (safeP_unique hsb (walkOK_done hw)).symm
  obtain ⟨e₀, he₀, -⟩ := id hin
  have hhv : (c.board h).visited = true := hg.home_visited he₀
  set d := (c.board h).dir with hd
  set ne := newEntry (c.state i) with hne
  set nb : RBoard D := { c.board h with dir := d ++ [ne] } with hnbd
  set s' : RState D := { c.state i with mode := .RET, todo := (c.state i).fwd } with hs'
  set B' := Function.update c.board h nb with hB'
  set S' := Function.update c.state i s' with hS'
  have hr : (ignoranceR n D).act (c.state i) (viewOf (net G) c i) = (s', nb, .wait) := by
    simp [ignoranceR, viewOf, actR, hm, ht, hposh, s', nb, d, ne]
  have hvisB : ∀ y, (B' y).visited = (c.board y).visited := by
    intro y; by_cases hy : y = h
    · subst hy; simp [B', nb]
    · simp [B', hy]
  have hportB : ∀ y, (B' y).port = (c.board y).port := by
    intro y; by_cases hy : y = h
    · subst hy; simp [B', nb]
    · simp [B', hy]
  have hdirB : (B' h).dir = d ++ [ne] := by simp [B', nb]
  have hSi : S' i = s' := by simp [S']
  have hSj : ∀ j, j ≠ i → S' j = c.state j := fun j hj => upd_ne hj
  have hfne : follow (net G) h ne.fwd = target G h (c.state i) := by simp [ne, newEntry, target]
  have htgt : target G h (c.state i) = some (G.nbr u' p) := by
    simp [target, hp, follow_snoc hf hpu]
  have hmono : BoardMono h c.board B' := by
    refine ⟨fun y hy => (hvisB y).symm ▸ hy, fun y r hy => (hportB y).symm ▸ hy, ?_⟩
    rw [hdirB]; exact fun e he => ⟨e, List.mem_append_left _ he, rfl, rfl⟩
  have hgB : GInv G b h B' S' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y hy
      rw [hvisB] at hy
      have hyh : y ≠ h := by rintro rfl; rw [hhv] at hy; cases hy
      rw [show B' y = c.board y by simp [B', hyh]]; exact hg.blank y hy
    · intro e he
      rw [hdirB] at he ⊢
      rw [List.length_append, List.length_singleton]
      rcases List.mem_append.mp he with he | he
      · exact entryOK_mono (fun y hy => (hvisB y).symm ▸ hy) (Nat.le_succ _) (hg.entries e he)
      · rw [List.mem_singleton] at he
        subst he
        refine ⟨G.nbr u' p, ?_, ?_, (hvisB _).symm ▸ hvis, ?_, ?_, le_rfl⟩
        · simp only [ne, newEntry, hp, Option.toList_some]
          rw [safeP_append]
          exact ⟨u', hsf, safeP_tgt hsf, hpu, rfl, hnb⟩
        · simp only [ne, newEntry, hq, Option.toList_some, List.singleton_append]
          refine ⟨hnb, G.rev_valid _ _ hpu, ?_⟩
          simp only [net_nbr]
          rw [G.rev_spec _ _ hpu]; exact hsb
        · simp [ne, newEntry, hp]; omega
        · simp [ne, newEntry, hq]; omega
    · rw [hdirB, List.map_append, List.nodup_append]
      refine ⟨hg.nodup, List.nodup_singleton _, ?_⟩
      intro a ha a' ha'
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at ha'
      subst ha'
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      rw [hfne]
      exact hg.regNew i (by rw [hm]; trivial) e he
    · intro y hy
      rw [hvisB] at hy
      rcases hg.visReg y hy with ⟨e, he, hfe⟩ | ⟨j, hj, htj⟩
      · exact Or.inl ⟨e, by rw [hdirB]; exact List.mem_append_left _ he, hfe⟩
      · by_cases hji : j = i
        · subst hji
          exact Or.inl ⟨ne, by rw [hdirB]; simp, hfne.trans htj⟩
        · exact Or.inr ⟨j, by rw [hSj j hji]; exact hj, by rw [hSj j hji]; exact htj⟩
    · intro j hj e he
      have hji : j ≠ i := by rintro rfl; rw [hSi] at hj; exact hj
      rw [hSj j hji] at hj ⊢
      rw [hdirB] at he
      rcases List.mem_append.mp he with he | he
      · exact hg.regNew j hj e he
      · rw [List.mem_singleton] at he
        subst he
        rw [hfne]
        exact hg.regUniq i j (Ne.symm hji) (by rw [hm]; trivial) hj
    · intro j j' hjj hj hj'
      have hji : j ≠ i := by rintro rfl; rw [hSi] at hj; exact hj
      have hji' : j' ≠ i := by rintro rfl; rw [hSi] at hj'; exact hj'
      rw [hSj j hji, hSj j' hji'] at *
      exact hg.regUniq j j' hjj hj hj'
    · intro y r hr hy
      rw [hportB] at hy
      obtain ⟨h1, h2⟩ := hg.explored y r hr hy
      exact ⟨h1, (hvisB _).symm ▸ h2⟩
    · intro y r hy j hj
      rw [hportB] at hy
      have hji : j ≠ i := by rintro rfl; rw [hSi] at hj; exact hj
      rw [hSj j hji] at hj ⊢
      exact hg.unexp y r hy j hj
    · intro y r hr hy
      rw [hportB] at hy
      obtain ⟨j, hj, h1, h2⟩ := hg.dang y r hr hy
      have hji : j ≠ i := by rintro rfl; rw [hm] at hj; exact hj
      exact ⟨j, by rw [hSj j hji]; exact hj, by rw [hSj j hji]; exact h1,
        by rw [hSj j hji]; exact h2⟩
    · intro j j' hjj hj hj'
      have hji : j ≠ i := by rintro rfl; rw [hSi] at hj; exact hj
      have hji' : j' ≠ i := by rintro rfl; rw [hSi] at hj'; exact hj'
      rw [hSj j hji, hSj j' hji'] at *
      exact hg.pendUniq j j' hjj hj hj'
    · intro e he hu
      have hu' : HasUnexp G h c.board e := by
        obtain ⟨x, h1, r, h2, h3⟩ := hu
        exact ⟨x, h1, r, h2, by rw [← hportB]; exact h3⟩
      rw [hdirB] at he
      rcases List.mem_append.mp he with he | he
      · have hatt := att_update (S := c.state) (i := i) (s' := s')
          (fun e he => ⟨by simp [s'], he.2⟩)
        rcases hg.reqs e he hu' with h1 | ⟨h1, j, hj⟩ | ⟨h1, j₁, j₂, h12, hj₁, hj₂⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl ⟨h1, j, hatt e j hj⟩)
        · exact Or.inr (Or.inr ⟨h1, j₁, j₂, h12, hatt e j₁ hj₁, hatt e j₂ hj₂⟩)
      · rw [List.mem_singleton] at he
        subst he
        exact Or.inl rfl
  have hiB : AgOK G b h B' s' (c.pos i) (afterAct (net G) (c.pos i) .wait) (c.entry i) := by
    simp only [AgOK, afterAct_wait]
    refine ⟨?_, ?_⟩
    · rw [hdirB]
      obtain ⟨e, he, h1, h2⟩ := hin
      exact ⟨e, List.mem_append_left _ he, h1, h2⟩
    · rw [hposh]; exact walkOK_start _ _
  have hB'' : Function.update c.board (c.pos i) nb = B' := by rw [hposh]
  rw [← hB''] at hgB hmono hiB
  exact inv_actStep_of hI hr hgB hmono hiB

/-- **The end of a duty** (`HOME` at the home base): the agent waits again; its node has no
unexplored port, so no request count needs it. -/
lemma inv_act_HOME_nil (hI : Inv G b h c) (hs : c.status i = .here)
    (hm : (c.state i).mode = .HOME) (ht : (c.state i).todo = []) :
    Inv G b h (actStep (net G) (ignoranceR n D) c i) := by
  have hg := hI.g
  have hA := hI.ag i
  simp only [AgOK, hm, hs] at hA
  obtain ⟨hin, u, hf, hports, hw⟩ := hA
  obtain ⟨u', hsf, hsb, -⟩ := hg.entry_of hin
  have hu : u' = u := safeP_unique hsf hf
  subst hu
  rw [ht] at hw
  have hposh : c.pos i = h := (safeP_unique hsb (walkOK_done hw)).symm
  set s' : RState D := { c.state i with mode := .W } with hs'
  set S' := Function.update c.state i s' with hS'
  have hSi : S' i = s' := by simp [S']
  have hSj : ∀ j, j ≠ i → S' j = c.state j := fun j hj => upd_ne hj
  have hr : (ignoranceR n D).act (c.state i) (viewOf (net G) c i) =
      (s', c.board (c.pos i), .wait) := by
    simp [ignoranceR, viewOf, actR, hm, ht, s']
  have hpend : ∀ j, Pend (S' j).mode ↔ Pend (c.state j).mode := by
    intro j; by_cases hji : j = i
    · subst hji; rw [hSi, hm]; simp [s']
    · rw [hSj j hji]
  have hreg : ∀ j, Reg (S' j).mode ↔ Reg (c.state j).mode := by
    intro j; by_cases hji : j = i
    · subst hji; rw [hSi, hm]; simp [s']
    · rw [hSj j hji]
  have hfp : ∀ j, (S' j).fwd = (c.state j).fwd ∧ (S' j).p = (c.state j).p := by
    intro j; by_cases hji : j = i
    · subst hji; rw [hSi]; exact ⟨rfl, rfl⟩
    · rw [hSj j hji]; exact ⟨rfl, rfl⟩
  have ht' : ∀ j, target G h (S' j) = target G h (c.state j) := by
    intro j; simp only [target, (hfp j).1, (hfp j).2]
  have hgB : GInv G b h c.board S' := by
    refine ⟨hg.blank, hg.entries, hg.nodup, ?_, ?_, ?_, hg.explored, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases hg.visReg x hx with h1 | ⟨j, hj, htj⟩
      · exact Or.inl h1
      · exact Or.inr ⟨j, (hreg j).mpr hj, (ht' j).trans htj⟩
    · intro j hj e he
      rw [ht' j]; exact hg.regNew j ((hreg j).mp hj) e he
    · intro j j' hjj hj hj'
      rw [ht' j, ht' j']; exact hg.regUniq j j' hjj ((hreg j).mp hj) ((hreg j').mp hj')
    · intro x r hx j hj
      rw [(hfp j).1, (hfp j).2]; exact hg.unexp x r hx j ((hpend j).mp hj)
    · intro x r hr hx
      obtain ⟨j, hj, h1, h2⟩ := hg.dang x r hr hx
      exact ⟨j, (hpend j).mpr hj, (hfp j).1 ▸ h1, (hfp j).2 ▸ h2⟩
    · intro j j' hjj hj hj'
      rw [(hfp j).1, (hfp j).2, (hfp j').1, (hfp j').2]
      exact hg.pendUniq j j' hjj ((hpend j).mp hj) ((hpend j').mp hj')
    · have hatt : ∀ e j, Att e (c.state j) → HasUnexp G h c.board e → Att e (S' j) := by
        intro e j hj hu
        by_cases hji : j = i
        · subst hji
          exfalso
          obtain ⟨x, hx, r, hr, hxr⟩ := hu
          rw [← hj.2, hf] at hx
          cases hx
          exact hports r hr hxr
        · rw [hSj j hji]; exact hj
      intro e he hu
      rcases hg.reqs e he hu with h1 | ⟨h1, j, hj⟩ | ⟨h1, j₁, j₂, h12, hj₁, hj₂⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨h1, j, hatt e j hj hu⟩)
      · exact Or.inr (Or.inr ⟨h1, j₁, j₂, h12, hatt e j₁ hj₁ hu, hatt e j₂ hj₂ hu⟩)
  refine inv_actStep_of hI hr ?_ ?_ ?_
  · rw [Function.update_eq_self]; exact hgB
  · rw [Function.update_eq_self]; exact boardMono_refl _
  · rw [Function.update_eq_self]
    simp only [AgOK, afterAct_wait]
    exact ⟨hposh, Or.inl trivial⟩

end RowREG

/-! ## Every event preserves the invariant -/

section Step

variable {V : Type*} [Fintype V] {D k : ℕ} {G : PortGraph V D} {b h : V} {n : ℕ}

/-- **An action preserves the invariant.** -/
theorem inv_actStep (hn : n = Fintype.card V) (hhb : h ≠ b)
    {c : Config V (RState D) (RBoard D) D k} (hI : Inv G b h c) {i : Fin k}
    (hs : c.status i = .here) : Inv G b h (actStep (net G) (ignoranceR n D) c i) := by
  cases hm : (c.state i).mode
  · exact inv_act_W hn hhb hI hs hm
  · exact inv_act_GO hI hs hm
  · cases hp : firstUnexp (G.degree (c.pos i)) (c.board (c.pos i)).port with
    | none => exact inv_act_X_none hI hs hm hp
    | some p => exact inv_act_X_some hI hs hm hp
  · exact inv_act_OUT hI hs hm
  · exact inv_act_BACK hI hs hm
  · exact inv_act_BACKNEW hI hs hm
  · cases ht : (c.state i).todo with
    | nil => exact inv_act_REG_nil hI hs hm ht
    | cons t ts => exact inv_act_REG_cons hI hs hm ht
  · exact inv_act_RET hI hs hm
  · cases ht : (c.state i).todo with
    | nil => exact inv_act_HOME_nil hI hs hm ht
    | cons t ts => exact inv_act_HOME_cons hI hs hm ht

/-- **Every event preserves the invariant.** -/
theorem inv_step (hn : n = Fintype.card V) (hhb : h ≠ b)
    {c : Config V (RState D) (RBoard D) D k} (hI : Inv G b h c) (e : Fin k × Bool) :
    Inv G b h (step (net G) b (ignoranceR n D) c e) := by
  obtain ⟨i, x⟩ := e
  cases x with
  | false => simpa using hI
  | true =>
    cases hs : c.status i with
    | here => rw [step_here _ _ _ c i hs]; exact inv_actStep hn hhb hI hs
    | transit p => rw [step_transit _ _ _ c i p hs]; exact inv_arrive hI hs
    | dead => rw [step_dead _ _ _ c i hs]; exact hI
    | done o => rw [step_done _ _ _ c i o hs]; exact hI

/-- **Every configuration of a run satisfies the invariant.** -/
theorem inv_run (hn : n = Fintype.card V) (hhb : h ≠ b) (σ : ℕ → Fin k × Bool) (t : ℕ) :
    Inv G b h (run (net G) b h (ignoranceR n D) σ t) := by
  induction t with
  | zero => exact inv_init n hhb
  | succ t ih => exact inv_step hn hhb ih (σ t)

end Step

end MobilityMatters.Papers.IgnoranceR
