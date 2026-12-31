module

public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleDisperseTree

@[expose] public section

/-!
# a common ready round by an Euler-tour broadcast on a stored spanning tree (hub task #2195)

[Chand2026Triangle] §IV, cited [20]: termination detection of dispersion.  Given a rule with the
contract `TreeDoneCert` (dispersion, a stored rooted spanning tree, frozen non-leaders, a leader
flag first raised at `s`), one uniform local rule (for instance: a phase bit in the register; the
leader walks an Euler tour of the stored tree, reading `parOf`/`kidsOf` from the light of the agent
it visits and returning through the arrival port `rev`, once to count the tour length and once to
hand every agent a countdown, and returns home) makes every agent signal `some 0` in one common
first-ready round `r ≤ C'·(n·log₂²n) + C'`, with one agent on every node at `r` and registers within
`C'·(D·log₂n) + C'` bits in every round, including the rounds after the signal.

Construction (`ebRule`): the low register bit is the phase.  Phase 0 (`eb0`) runs the given rule on
the projected lights.  When the leader's `done` flag is raised it keeps its phase-0 light inside a
phase-1 light (`eb1`) and walks the tour (`ebMove`: next child port after the one it returned
from, else the parent port, recording the arrival port `rev`).  The first tour counts its length
`L`; in the second tour an agent first visited at step `u` takes the countdown `L - u` and stays;
all countdowns and the leader reach `0` in the round `s + 2L + 3`.  The tour analysis
(`eb_claim`, `eb_tour`) proves that the walk visits every node and returns home after
`L ≤ 2(n - 1)` steps.

| source | Lean name | status |
|---|---|---|
| [Chand2026Triangle] §IV, cited [20] | `detect_of_treeDone` | PROVED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleDisperseBroadcast

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleDisperseTree

/-! ## Encodings of the two phases in the register -/

/-- A phase-0 light: the register doubled (low bit `0`). -/
def eb0 {D : ℕ} (l : TMem 1 D) : TMem 1 D := { l with reg := 2 * l.reg }

/-- A phase-1 light: the stored base light `l` and a code `(tg, x, y, z)`, low bit `1`. -/
def eb1 {D : ℕ} (l : TMem 1 D) (tg x y z : ℕ) : TMem 1 D :=
  { l with reg := 2 * Nat.pair l.reg (Nat.pair tg (Nat.pair x (Nat.pair y z))) + 1 }

/-- The base light stored in a light of either phase. -/
def ebBase {D : ℕ} (l : TMem 1 D) : TMem 1 D :=
  if l.reg % 2 = 0 then { l with reg := l.reg / 2 } else { l with reg := (Nat.unpair (l.reg / 2)).1 }

/-- The phase-1 code. -/
def ebCode {D : ℕ} (l : TMem 1 D) : ℕ := (Nat.unpair (l.reg / 2)).2
/-- The kind: `0`, `1` leader in tour 1/2, `2` leader fired, `3` countdown. -/
def ebTag {D : ℕ} (l : TMem 1 D) : ℕ := (Nat.unpair (ebCode l)).1
/-- First counter. -/
def ebX {D : ℕ} (l : TMem 1 D) : ℕ := (Nat.unpair (Nat.unpair (ebCode l)).2).1
/-- Second counter. -/
def ebY {D : ℕ} (l : TMem 1 D) : ℕ := (Nat.unpair (Nat.unpair (Nat.unpair (ebCode l)).2).2).1
/-- Third counter. -/
def ebZ {D : ℕ} (l : TMem 1 D) : ℕ := (Nat.unpair (Nat.unpair (Nat.unpair (ebCode l)).2).2).2

theorem eb_ext {D : ℕ} {a b : TMem 1 D} (h1 : a.mem = b.mem) (h2 : a.label = b.label)
    (h3 : a.reg = b.reg) : a = b := by
  obtain ⟨m1, l1, r1⟩ := a
  obtain ⟨m2, l2, r2⟩ := b
  dsimp only at h1 h2 h3
  subst h1 h2 h3
  rfl

theorem eb0_mod {D : ℕ} (l : TMem 1 D) : (eb0 l).reg % 2 = 0 := by
  show 2 * l.reg % 2 = 0
  omega

theorem eb1_mod {D : ℕ} (l : TMem 1 D) (tg x y z : ℕ) : ¬ (eb1 l tg x y z).reg % 2 = 0 := by
  show ¬ (2 * Nat.pair l.reg (Nat.pair tg (Nat.pair x (Nat.pair y z))) + 1) % 2 = 0
  omega

theorem ebBase_eb0 {D : ℕ} (l : TMem 1 D) : ebBase (eb0 l) = l := by
  unfold ebBase
  rw [ite_eq_left (eb0_mod l)]
  exact eb_ext rfl rfl (show 2 * l.reg / 2 = l.reg by omega)

theorem eb1_half {D : ℕ} (l : TMem 1 D) (tg x y z : ℕ) :
    (eb1 l tg x y z).reg / 2 = Nat.pair l.reg (Nat.pair tg (Nat.pair x (Nat.pair y z))) := by
  show (2 * Nat.pair l.reg (Nat.pair tg (Nat.pair x (Nat.pair y z))) + 1) / 2 = _
  omega

theorem ebBase_eb1 {D : ℕ} (l : TMem 1 D) (tg x y z : ℕ) : ebBase (eb1 l tg x y z) = l := by
  unfold ebBase
  rw [ite_eq_right (eb1_mod l tg x y z)]
  refine eb_ext rfl rfl ?_
  show (Nat.unpair ((eb1 l tg x y z).reg / 2)).1 = l.reg
  rw [eb1_half, Nat.unpair_pair]

theorem ebCode_eb1 {D : ℕ} (l : TMem 1 D) (tg x y z : ℕ) :
    ebCode (eb1 l tg x y z) = Nat.pair tg (Nat.pair x (Nat.pair y z)) := by
  unfold ebCode
  rw [eb1_half, Nat.unpair_pair]

theorem ebTag_eb1 {D : ℕ} (l : TMem 1 D) (tg x y z : ℕ) : ebTag (eb1 l tg x y z) = tg := by
  simp only [ebTag, ebCode_eb1, Nat.unpair_pair]

theorem ebX_eb1 {D : ℕ} (l : TMem 1 D) (tg x y z : ℕ) : ebX (eb1 l tg x y z) = x := by
  simp only [ebX, ebCode_eb1, Nat.unpair_pair]

theorem ebY_eb1 {D : ℕ} (l : TMem 1 D) (tg x y z : ℕ) : ebY (eb1 l tg x y z) = y := by
  simp only [ebY, ebCode_eb1, Nat.unpair_pair]

theorem ebZ_eb1 {D : ℕ} (l : TMem 1 D) (tg x y z : ℕ) : ebZ (eb1 l tg x y z) = z := by
  simp only [ebZ, ebCode_eb1, Nat.unpair_pair]

/-- The ready output: the fired leader and the expired countdowns. -/
def ebReady (D : ℕ) (l : TMem 1 D) : Option ℕ :=
  if ¬ l.reg % 2 = 0 ∧ (ebTag l = 2 ∨ (ebTag l = 3 ∧ ebX l = 0)) then some 0 else none

theorem ebReady_eb0 {D : ℕ} (l : TMem 1 D) : ebReady D (eb0 l) = none := by
  unfold ebReady
  exact ite_eq_right (fun h => h.1 (eb0_mod l))

theorem ebReady_eb1 {D : ℕ} (l : TMem 1 D) (tg x y z : ℕ) :
    ebReady D (eb1 l tg x y z) = if tg = 2 ∨ (tg = 3 ∧ x = 0) then some 0 else none := by
  simp only [ebReady, ebTag_eb1, ebX_eb1, eb1_mod, not_false_eq_true, true_and]

/-! ## Co-located lights -/

/-- Some co-located light (the only one, when there is exactly one). -/
noncomputable def ebPick {α : Type*} (m : Multiset α) : Option α := m.toList.head?

theorem ebPick_zero {α : Type*} : ebPick (0 : Multiset α) = none := by
  simp [ebPick]

theorem ebPick_single {α : Type*} (a : α) : ebPick ({a} : Multiset α) = some a := by
  simp [ebPick, Multiset.toList_singleton]

theorem ebPick_mem {α : Type*} {m : Multiset α} {a : α} (h : ebPick m = some a) : a ∈ m := by
  rw [← Multiset.mem_toList]
  unfold ebPick at h
  cases hl : m.toList with
  | nil => rw [hl] at h; simp at h
  | cons b t =>
    rw [hl] at h
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    simp

/-- The light the walking leader reads: the co-located agent's base light, or its own. -/
noncomputable def ebView {D : ℕ} (l : TMem 1 D) (others : Multiset (TMem 1 D)) : TMem 1 D :=
  match ebPick others with
  | some o => ebBase o
  | none => l

theorem eb_co0 {n k : ℕ} {L : Type*} (pos : Fin k → Fin n) (lt : Fin k → L) (i : Fin k)
    (h : ∀ a, a ≠ i → pos a ≠ pos i) : tCoLights pos lt i = 0 := by
  unfold tCoLights
  have : (Finset.univ.filter fun a => a ≠ i ∧ pos a = pos i) = ∅ := by
    apply Finset.filter_eq_empty_iff.2
    intro a _ ha
    exact h a ha.1 ha.2
  rw [this, Finset.empty_val, Multiset.map_zero]

theorem eb_co1 {n k : ℕ} {L : Type*} (pos : Fin k → Fin n) (lt : Fin k → L) (i j : Fin k)
    (hj : j ≠ i) (hp : pos j = pos i) (hu : ∀ a, a ≠ i → pos a = pos i → a = j) :
    tCoLights pos lt i = {lt j} := by
  unfold tCoLights
  have : (Finset.univ.filter fun a => a ≠ i ∧ pos a = pos i) = {j} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      exact hu a h1 h2
    · intro h
      rw [h]
      exact ⟨hj, hp⟩
  rw [this, Finset.singleton_val, Multiset.map_singleton]

/-! ## The tour step -/

/-- The next child port at or after `a`. -/
noncomputable def ebNext {D : ℕ} (K : Finset (Fin D)) (a : ℕ) : Option (Fin D) :=
  if h : (K.filter fun q => a ≤ q.val).Nonempty then
    some ((K.filter fun q => a ≤ q.val).min' h) else none

/-- One step of the tour: down the next child port (arriving fresh), up the parent port
(recording the port at the parent), or stop. -/
noncomputable def ebMove {D : ℕ} (rv : Fin D → Fin D) (par : Option (Fin D)) (K : Finset (Fin D))
    (a : ℕ) : Option (Fin D × ℕ) :=
  match ebNext K a with
  | some q => some (q, 0)
  | none =>
    match par with
    | some p => some (p, (rv p).val + 1)
    | none => none

theorem ebNext_spec {D : ℕ} {K : Finset (Fin D)} {a : ℕ} {q : Fin D} (h : ebNext K a = some q) :
    q ∈ K ∧ a ≤ q.val ∧ ∀ q' ∈ K, a ≤ q'.val → q ≤ q' := by
  unfold ebNext at h
  split at h
  · rename_i hne
    cases h
    have hm := Finset.min'_mem _ hne
    rw [Finset.mem_filter] at hm
    exact ⟨hm.1, hm.2, fun q' hq' ha => Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hq', ha⟩)⟩
  · cases h

theorem ebNext_eq_none {D : ℕ} {K : Finset (Fin D)} {a : ℕ} (h : ∀ q ∈ K, q.val < a) :
    ebNext K a = none := by
  unfold ebNext
  split
  · rename_i hne
    obtain ⟨q, hq⟩ := hne
    rw [Finset.mem_filter] at hq
    exact absurd (h q hq.1) (by omega)
  · rfl

theorem ebNext_none_lt {D : ℕ} {K : Finset (Fin D)} {a : ℕ} (h : ebNext K a = none) :
    ∀ q ∈ K, q.val < a := by
  intro q hq
  by_contra hlt
  have hne : (K.filter fun q => a ≤ q.val).Nonempty := ⟨q, Finset.mem_filter.2 ⟨hq, by omega⟩⟩
  unfold ebNext at h
  split at h
  · cases h
  · contradiction

theorem ebMove_down {D : ℕ} {rv : Fin D → Fin D} {par : Option (Fin D)} {K : Finset (Fin D)}
    {a : ℕ} {q : Fin D} (h : ebNext K a = some q) : ebMove rv par K a = some (q, 0) := by
  simp only [ebMove, h]

theorem ebMove_up {D : ℕ} {rv : Fin D → Fin D} {par : Option (Fin D)} {K : Finset (Fin D)}
    {a : ℕ} {p : Fin D} (h : ebNext K a = none) (hp : par = some p) :
    ebMove rv par K a = some (p, (rv p).val + 1) := by
  simp only [ebMove, h, hp]

theorem ebMove_stop {D : ℕ} {rv : Fin D → Fin D} {par : Option (Fin D)} {K : Finset (Fin D)}
    {a : ℕ} (h : ebNext K a = none) (hp : par = none) : ebMove rv par K a = none := by
  simp only [ebMove, h, hp]

theorem ebMove_snd {D : ℕ} {rv : Fin D → Fin D} {par : Option (Fin D)} {K : Finset (Fin D)}
    {a : ℕ} {q : Fin D} {b : ℕ} (h : ebMove rv par K a = some (q, b)) : b ≤ D := by
  cases hn : ebNext K a with
  | some q' =>
    rw [ebMove_down hn] at h
    cases h
    exact Nat.zero_le _
  | none =>
    cases hp : par with
    | some p =>
      rw [ebMove_up hn hp] at h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact (rv p).isLt
    | none =>
      rw [ebMove_stop hn hp] at h
      cases h

/-- The tour step on (node, arrival code). -/
noncomputable def ebStep (w : GraphAgentInstance) (par : Fin w.n → Option (Fin w.D))
    (kids : Fin w.n → Finset (Fin w.D)) (st : Fin w.n × ℕ) : Fin w.n × ℕ :=
  match ebMove (w.G.rev st.1) (par st.1) (kids st.1) st.2 with
  | some (q, b) => (w.G.nbr st.1 q, b)
  | none => st

theorem ebStep_of_move (w : GraphAgentInstance) (par : Fin w.n → Option (Fin w.D))
    (kids : Fin w.n → Finset (Fin w.D)) {v : Fin w.n} {a : ℕ} {q : Fin w.D} {b : ℕ}
    (h : ebMove (w.G.rev v) (par v) (kids v) a = some (q, b)) :
    ebStep w par kids (v, a) = (w.G.nbr v q, b) := by
  simp only [ebStep, h]

theorem ebStep_of_stop (w : GraphAgentInstance) (par : Fin w.n → Option (Fin w.D))
    (kids : Fin w.n → Finset (Fin w.D)) {v : Fin w.n} {a : ℕ}
    (h : ebMove (w.G.rev v) (par v) (kids v) a = none) : ebStep w par kids (v, a) = (v, a) := by
  simp only [ebStep, h]

theorem ebStep_snd_le (w : GraphAgentInstance) (par : Fin w.n → Option (Fin w.D))
    (kids : Fin w.n → Finset (Fin w.D)) (st : Fin w.n × ℕ) (h : st.2 ≤ w.D) :
    (ebStep w par kids st).2 ≤ w.D := by
  obtain ⟨v, a⟩ := st
  cases hm : ebMove (w.G.rev v) (par v) (kids v) a with
  | none =>
    rw [ebStep_of_stop w par kids hm]
    exact h
  | some qb =>
    obtain ⟨q, b⟩ := qb
    rw [ebStep_of_move w par kids hm]
    exact ebMove_snd hm

/-! ## Rooted trees given by parent ports and child ports -/

/-- A rooted spanning tree on the nodes, given by parent ports, child ports and depths. -/
structure EbTree (w : GraphAgentInstance) (par : Fin w.n → Option (Fin w.D))
    (kids : Fin w.n → Finset (Fin w.D)) (dep : Fin w.n → ℕ) (root : Fin w.n) : Prop where
  root_iff : ∀ v, par v = none ↔ v = root
  dep0 : ∀ v, par v = none ↔ dep v = 0
  up : ∀ v p, par v = some p → p.val < w.G.degree v ∧ dep v = dep (w.G.nbr v p) + 1
  kid : ∀ v q, q ∈ kids v ↔ q.val < w.G.degree v ∧ par (w.G.nbr v q) = some (w.G.rev v q)

/-- The parent node (the root is its own parent). -/
noncomputable def ebAnc (w : GraphAgentInstance) (par : Fin w.n → Option (Fin w.D))
    (v : Fin w.n) : Fin w.n :=
  match par v with
  | some p => w.G.nbr v p
  | none => v

open Classical in
/-- The subtree of `y`. -/
noncomputable def ebSub (w : GraphAgentInstance) (par : Fin w.n → Option (Fin w.D))
    (y : Fin w.n) : Finset (Fin w.n) :=
  Finset.univ.filter fun z => ∃ m, (ebAnc w par)^[m] z = y

theorem mem_ebSub {w : GraphAgentInstance} {par : Fin w.n → Option (Fin w.D)} {y z : Fin w.n} :
    z ∈ ebSub w par y ↔ ∃ m, (ebAnc w par)^[m] z = y := by
  unfold ebSub
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem ebAnc_some {w : GraphAgentInstance} {par : Fin w.n → Option (Fin w.D)} {v : Fin w.n}
    {p : Fin w.D} (h : par v = some p) : ebAnc w par v = w.G.nbr v p := by
  simp only [ebAnc, h]

theorem ebAnc_none {w : GraphAgentInstance} {par : Fin w.n → Option (Fin w.D)} {v : Fin w.n}
    (h : par v = none) : ebAnc w par v = v := by
  simp only [ebAnc, h]

theorem eb_rev_rev (w : GraphAgentInstance) {v : Fin w.n} {p : Fin w.D}
    (hp : p.val < w.G.degree v) : w.G.rev (w.G.nbr v p) (w.G.rev v p) = p := by
  by_contra hne
  have h1 := w.G.rev_valid v p hp
  have h2 := w.G.rev_valid _ _ h1
  rw [w.G.rev_spec v p hp] at h2
  have h3 := w.G.rev_spec _ _ h1
  rw [w.G.rev_spec v p hp] at h3
  exact w.G.nbr_inj v _ _ h2 hp hne h3

theorem EbTree.dep_root {w : GraphAgentInstance} {par : Fin w.n → Option (Fin w.D)}
    {kids : Fin w.n → Finset (Fin w.D)} {dep : Fin w.n → ℕ} {root : Fin w.n}
    (hT : EbTree w par kids dep root) : dep root = 0 :=
  (hT.dep0 root).1 ((hT.root_iff root).2 rfl)

theorem EbTree.child {w : GraphAgentInstance} {par : Fin w.n → Option (Fin w.D)}
    {kids : Fin w.n → Finset (Fin w.D)} {dep : Fin w.n → ℕ} {root : Fin w.n}
    (hT : EbTree w par kids dep root) {y : Fin w.n} {q : Fin w.D} (hq : q ∈ kids y) :
    par (w.G.nbr y q) = some (w.G.rev y q) ∧ w.G.nbr (w.G.nbr y q) (w.G.rev y q) = y ∧
      dep (w.G.nbr y q) = dep y + 1 ∧ ebAnc w par (w.G.nbr y q) = y ∧
      w.G.rev (w.G.nbr y q) (w.G.rev y q) = q := by
  obtain ⟨hlt, hp⟩ := (hT.kid y q).1 hq
  have hs := w.G.rev_spec y q hlt
  have hd := (hT.up _ _ hp).2
  rw [hs] at hd
  exact ⟨hp, hs, hd, by rw [ebAnc_some hp, hs], eb_rev_rev w hlt⟩

theorem EbTree.chain {w : GraphAgentInstance} {par : Fin w.n → Option (Fin w.D)}
    {kids : Fin w.n → Finset (Fin w.D)} {dep : Fin w.n → ℕ} {root : Fin w.n}
    (hT : EbTree w par kids dep root) :
    ∀ (m : ℕ) (z c : Fin w.n), (ebAnc w par)^[m] z = c → c ≠ root → dep z = dep c + m := by
  intro m
  induction m with
  | zero =>
    intro z c h _
    rw [← h]
    rfl
  | succ m ih =>
    intro z c h hc
    rw [Function.iterate_succ_apply] at h
    cases hp : par z with
    | none =>
      have hz := (hT.root_iff z).1 hp
      rw [ebAnc_none hp, hz,
        Function.iterate_fixed (ebAnc_none ((hT.root_iff root).2 rfl))] at h
      exact absurd h.symm hc
    | some p =>
      have h1 := ih _ _ h hc
      rw [ebAnc_some hp] at h1
      have h2 := (hT.up z p hp).2
      omega

theorem EbTree.sub_child_sub {w : GraphAgentInstance} {par : Fin w.n → Option (Fin w.D)}
    {kids : Fin w.n → Finset (Fin w.D)} {dep : Fin w.n → ℕ} {root : Fin w.n}
    (hT : EbTree w par kids dep root) {y : Fin w.n} {q : Fin w.D} (hq : q ∈ kids y) :
    ebSub w par (w.G.nbr y q) ⊆ ebSub w par y := by
  obtain ⟨_, _, _, ha, _⟩ := hT.child hq
  intro z hz
  obtain ⟨m, hm⟩ := mem_ebSub.1 hz
  exact mem_ebSub.2 ⟨m + 1, by rw [Function.iterate_succ_apply', hm, ha]⟩

theorem EbTree.not_mem_child {w : GraphAgentInstance} {par : Fin w.n → Option (Fin w.D)}
    {kids : Fin w.n → Finset (Fin w.D)} {dep : Fin w.n → ℕ} {root : Fin w.n}
    (hT : EbTree w par kids dep root) {y : Fin w.n} {q : Fin w.D} (hq : q ∈ kids y) :
    y ∉ ebSub w par (w.G.nbr y q) := by
  obtain ⟨_, _, hd, _, _⟩ := hT.child hq
  intro hy
  obtain ⟨m, hm⟩ := mem_ebSub.1 hy
  have hc : w.G.nbr y q ≠ root := fun h => by
    have := hT.dep_root
    rw [h] at hd
    omega
  have := hT.chain m y _ hm hc
  omega

theorem EbTree.card_child {w : GraphAgentInstance} {par : Fin w.n → Option (Fin w.D)}
    {kids : Fin w.n → Finset (Fin w.D)} {dep : Fin w.n → ℕ} {root : Fin w.n}
    (hT : EbTree w par kids dep root) {y : Fin w.n} {q : Fin w.D} (hq : q ∈ kids y) :
    (ebSub w par (w.G.nbr y q)).card < (ebSub w par y).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (hT.sub_child_sub hq)]
  exact ⟨y, mem_ebSub.2 ⟨0, rfl⟩, hT.not_mem_child hq⟩

theorem EbTree.disj {w : GraphAgentInstance} {par : Fin w.n → Option (Fin w.D)}
    {kids : Fin w.n → Finset (Fin w.D)} {dep : Fin w.n → ℕ} {root : Fin w.n}
    (hT : EbTree w par kids dep root) {y : Fin w.n} {q1 q2 : Fin w.D} (h1 : q1 ∈ kids y)
    (h2 : q2 ∈ kids y) (hne : q1 ≠ q2) {z : Fin w.n} (hz1 : z ∈ ebSub w par (w.G.nbr y q1))
    (hz2 : z ∈ ebSub w par (w.G.nbr y q2)) : False := by
  obtain ⟨_, _, hd1, _, _⟩ := hT.child h1
  obtain ⟨_, _, hd2, _, _⟩ := hT.child h2
  obtain ⟨m1, hm1⟩ := mem_ebSub.1 hz1
  obtain ⟨m2, hm2⟩ := mem_ebSub.1 hz2
  have r0 := hT.dep_root
  have hc1 : w.G.nbr y q1 ≠ root := fun h => by rw [h] at hd1; omega
  have hc2 : w.G.nbr y q2 ≠ root := fun h => by rw [h] at hd2; omega
  have e1 := hT.chain m1 z _ hm1 hc1
  have e2 := hT.chain m2 z _ hm2 hc2
  have hm : m1 = m2 := by omega
  subst hm
  rw [hm1] at hm2
  exact w.G.nbr_inj y q1 q2 ((hT.kid y q1).1 h1).1 ((hT.kid y q2).1 h2).1 hne hm2

theorem EbTree.decomp {w : GraphAgentInstance} {par : Fin w.n → Option (Fin w.D)}
    {kids : Fin w.n → Finset (Fin w.D)} {dep : Fin w.n → ℕ} {root : Fin w.n}
    (hT : EbTree w par kids dep root) {y z : Fin w.n} (hz : z ∈ ebSub w par y) (hzy : z ≠ y) :
    ∃ q ∈ kids y, z ∈ ebSub w par (w.G.nbr y q) := by
  classical
  have hex : ∃ m, (ebAnc w par)^[m] z = y := mem_ebSub.1 hz
  have hspec := Nat.find_spec hex
  have hmin : ∀ m, m < Nat.find hex → ¬ (ebAnc w par)^[m] z = y := fun m hm => Nat.find_min hex hm
  have h0 : Nat.find hex ≠ 0 := by
    intro h
    rw [h] at hspec
    exact hzy hspec
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hcy : (ebAnc w par)^[j] z ≠ y := hmin j (by omega)
  rw [hj, Function.iterate_succ_apply'] at hspec
  generalize hc : (ebAnc w par)^[j] z = c at hspec hcy
  cases hp : par c with
  | none =>
    rw [ebAnc_none hp] at hspec
    exact absurd hspec hcy
  | some p =>
    rw [ebAnc_some hp] at hspec
    have hpl := (hT.up c p hp).1
    have hv := w.G.rev_valid c p hpl
    have hs := w.G.rev_spec c p hpl
    have hrr := eb_rev_rev w hpl
    refine ⟨w.G.rev c p, ?_, ?_⟩
    · rw [hT.kid, ← hspec]
      refine ⟨hv, ?_⟩
      rw [hs, hrr, hp]
    · rw [← hspec, hs]
      exact mem_ebSub.2 ⟨j, hc⟩

theorem EbTree.reach_root {w : GraphAgentInstance} {par : Fin w.n → Option (Fin w.D)}
    {kids : Fin w.n → Finset (Fin w.D)} {dep : Fin w.n → ℕ} {root : Fin w.n}
    (hT : EbTree w par kids dep root) :
    ∀ d (z : Fin w.n), dep z = d → ∃ m, (ebAnc w par)^[m] z = root := by
  intro d
  induction d with
  | zero =>
    intro z hz
    exact ⟨0, (hT.root_iff z).1 ((hT.dep0 z).2 hz)⟩
  | succ d ih =>
    intro z hz
    cases hp : par z with
    | none => exact absurd ((hT.dep0 z).1 hp) (by omega)
    | some p =>
      have h2 := (hT.up z p hp).2
      obtain ⟨m, hm⟩ := ih (w.G.nbr z p) (by omega)
      exact ⟨m + 1, by rw [Function.iterate_succ_apply, ebAnc_some hp, hm]⟩

/-! ## The Euler tour -/

/-- The tour of the subtree of `y`: back at `y` with all children done after `T` steps, at
most `2(|subtree| - 1)`, never a stop state at a node of depth `≤ dep y` before, and every node
of the subtree visited. -/
abbrev EbClaim (w : GraphAgentInstance) (par : Fin w.n → Option (Fin w.D))
    (kids : Fin w.n → Finset (Fin w.D)) (dep : Fin w.n → ℕ) (y : Fin w.n) : Prop :=
  ∃ T b, T + 2 ≤ 2 * (ebSub w par y).card ∧ (ebStep w par kids)^[T] (y, 0) = (y, b) ∧
    (∀ q ∈ kids y, q.val < b) ∧
    (∀ m < T, dep y < dep ((ebStep w par kids)^[m] (y, 0)).1 ∨
      (((ebStep w par kids)^[m] (y, 0)).1 = y ∧
        ∃ q ∈ kids y, ((ebStep w par kids)^[m] (y, 0)).2 ≤ q.val)) ∧
    (∀ z ∈ ebSub w par y, ∃ m ≤ T, ((ebStep w par kids)^[m] (y, 0)).1 = z)

theorem eb_inner {w : GraphAgentInstance} {par : Fin w.n → Option (Fin w.D)}
    {kids : Fin w.n → Finset (Fin w.D)} {dep : Fin w.n → ℕ} {root : Fin w.n}
    (hT : EbTree w par kids dep root) (y : Fin w.n)
    (hch : ∀ q ∈ kids y, EbClaim w par kids dep (w.G.nbr y q)) :
    ∀ N a, ((kids y).filter fun q => a ≤ q.val).card = N →
    ∃ (T b : ℕ) (S : Finset (Fin w.n)),
      (∀ z ∈ S, ∃ q ∈ kids y, a ≤ q.val ∧ z ∈ ebSub w par (w.G.nbr y q)) ∧ T ≤ 2 * S.card ∧
      (ebStep w par kids)^[T] (y, a) = (y, b) ∧ (∀ q ∈ kids y, q.val < b) ∧
      (∀ m < T, dep y < dep ((ebStep w par kids)^[m] (y, a)).1 ∨
        (((ebStep w par kids)^[m] (y, a)).1 = y ∧
          ∃ q ∈ kids y, ((ebStep w par kids)^[m] (y, a)).2 ≤ q.val)) ∧
      (∀ q ∈ kids y, a ≤ q.val → ∀ z ∈ ebSub w par (w.G.nbr y q),
        ∃ m ≤ T, ((ebStep w par kids)^[m] (y, a)).1 = z) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro a hN
  cases hn : ebNext (kids y) a with
  | none =>
    have hlt := ebNext_none_lt hn
    refine ⟨0, a, ∅, by simp, Nat.zero_le _, rfl, hlt,
      fun m hm => absurd hm (Nat.not_lt_zero m), ?_⟩
    intro q hq ha
    exact absurd (hlt q hq) (by omega)
  | some q0 =>
    obtain ⟨hq0, haq0, hmin⟩ := ebNext_spec hn
    obtain ⟨hpc, hsc, hdc, -, hrc⟩ := hT.child hq0
    obtain ⟨Tc, bc, hTc, hitc, hbc, hstc, hvisc⟩ := hch q0 hq0
    have hsub : ((kids y).filter fun q => q0.val + 1 ≤ q.val) ⊆
        ((kids y).filter fun q => a ≤ q.val) := by
      intro q hq
      rw [Finset.mem_filter] at hq ⊢
      exact ⟨hq.1, by omega⟩
    have hlt : ((kids y).filter fun q => q0.val + 1 ≤ q.val).card < N := by
      rw [← hN]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset hsub]
      refine ⟨q0, Finset.mem_filter.2 ⟨hq0, haq0⟩, fun h => ?_⟩
      rw [Finset.mem_filter] at h
      omega
    obtain ⟨T', b', S', hS', hT', hit', hb', hst', hvis'⟩ := ih _ hlt (q0.val + 1) rfl
    have h1 : (ebStep w par kids)^[1] (y, a) = (w.G.nbr y q0, 0) :=
      ebStep_of_move w par kids (ebMove_down hn)
    have hA : ∀ j, (ebStep w par kids)^[j + 1] (y, a) =
        (ebStep w par kids)^[j] (w.G.nbr y q0, 0) := by
      intro j
      rw [Function.iterate_add_apply, h1]
    have hup : ebStep w par kids (w.G.nbr y q0, bc) = (y, q0.val + 1) := by
      rw [ebStep_of_move w par kids (ebMove_up (ebNext_eq_none hbc) hpc), hsc, hrc]
    have h2 : (ebStep w par kids)^[Tc + 1 + 1] (y, a) = (y, q0.val + 1) := by
      rw [hA, Function.iterate_succ_apply', hitc, hup]
    have hB : ∀ j, (ebStep w par kids)^[j + (Tc + 1 + 1)] (y, a) =
        (ebStep w par kids)^[j] (y, q0.val + 1) := by
      intro j
      rw [Function.iterate_add_apply, h2]
    refine ⟨T' + (Tc + 1 + 1), b', ebSub w par (w.G.nbr y q0) ∪ S', ?_, ?_, ?_, hb', ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_union.1 hz with hz | hz
      · exact ⟨q0, hq0, haq0, hz⟩
      · obtain ⟨q, hq, hqa, hzq⟩ := hS' z hz
        exact ⟨q, hq, by omega, hzq⟩
    · have hdisj : Disjoint (ebSub w par (w.G.nbr y q0)) S' := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        obtain ⟨q, hq, hqa, hzq⟩ := hS' z hz2
        exact hT.disj hq0 hq (fun h => by rw [← h] at hqa; omega) hz1 hzq
      have hu := Finset.card_union_add_card_inter (ebSub w par (w.G.nbr y q0)) S'
      rw [Finset.disjoint_iff_inter_eq_empty.1 hdisj, Finset.card_empty] at hu
      omega
    · rw [hB, hit']
    · intro m hm
      by_cases hm1 : m = 0
      · subst hm1
        right
        exact ⟨rfl, q0, hq0, haq0⟩
      by_cases hm2 : m < Tc + 1 + 1
      · left
        obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
        rw [hA]
        by_cases hj : j < Tc
        · rcases hstc j hj with h | ⟨h, -⟩
          · omega
          · rw [h]
            omega
        · have hjT : j = Tc := by omega
          rw [hjT, hitc]
          show dep y < dep (w.G.nbr y q0)
          omega
      · obtain ⟨j, rfl⟩ : ∃ j, m = j + (Tc + 1 + 1) := ⟨m - (Tc + 1 + 1), by omega⟩
        rw [hB]
        exact hst' j (by omega)
    · intro q hq hqa z hz
      by_cases hqq : q = q0
      · rw [hqq] at hz
        obtain ⟨j, hj, hjz⟩ := hvisc z hz
        exact ⟨j + 1, by omega, by rw [hA]; exact hjz⟩
      · have hle : q0.val ≤ q.val := hmin q hq hqa
        have hne : q0.val ≠ q.val := fun h => hqq (Fin.ext h).symm
        obtain ⟨j, hj, hjz⟩ := hvis' q hq (by omega) z hz
        exact ⟨j + (Tc + 1 + 1), by omega, by rw [hB]; exact hjz⟩

theorem eb_claim {w : GraphAgentInstance} {par : Fin w.n → Option (Fin w.D)}
    {kids : Fin w.n → Finset (Fin w.D)} {dep : Fin w.n → ℕ} {root : Fin w.n}
    (hT : EbTree w par kids dep root) :
    ∀ N (y : Fin w.n), (ebSub w par y).card = N → EbClaim w par kids dep y := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro y hN
  have hch : ∀ q ∈ kids y, EbClaim w par kids dep (w.G.nbr y q) := by
    intro q hq
    exact ih _ (by rw [← hN]; exact hT.card_child hq) _ rfl
  obtain ⟨T, b, S, hS, hTS, hit, hb, hst, hvis⟩ := eb_inner hT y hch _ 0 rfl
  have hSsub : S ⊆ (ebSub w par y).erase y := by
    intro z hz
    obtain ⟨q, hq, -, hzq⟩ := hS z hz
    rw [Finset.mem_erase]
    refine ⟨fun hzy => ?_, hT.sub_child_sub hq hzq⟩
    rw [hzy] at hzq
    exact hT.not_mem_child hq hzq
  have hy : y ∈ ebSub w par y := mem_ebSub.2 ⟨0, rfl⟩
  have hc1 := Finset.card_le_card hSsub
  have hc2 := Finset.card_erase_of_mem hy
  have hc3 : 0 < (ebSub w par y).card := Finset.card_pos.2 ⟨y, hy⟩
  refine ⟨T, b, by omega, hit, hb, hst, ?_⟩
  intro z hz
  by_cases hzy : z = y
  · exact ⟨0, Nat.zero_le _, hzy.symm⟩
  · obtain ⟨q, hq, hzq⟩ := hT.decomp hz hzy
    exact hvis q hq (Nat.zero_le _) z hzq

theorem eb_tour {w : GraphAgentInstance} {par : Fin w.n → Option (Fin w.D)}
    {kids : Fin w.n → Finset (Fin w.D)} {dep : Fin w.n → ℕ} {root : Fin w.n}
    (hT : EbTree w par kids dep root) :
    ∃ L b, L + 2 ≤ 2 * w.n ∧ (ebStep w par kids)^[L] (root, 0) = (root, b) ∧
      (∀ q ∈ kids root, q.val < b) ∧
      (∀ m < L, ∃ q b', ebMove (w.G.rev ((ebStep w par kids)^[m] (root, 0)).1)
        (par ((ebStep w par kids)^[m] (root, 0)).1) (kids ((ebStep w par kids)^[m] (root, 0)).1)
        ((ebStep w par kids)^[m] (root, 0)).2 = some (q, b')) ∧
      (∀ z, ∃ m ≤ L, ((ebStep w par kids)^[m] (root, 0)).1 = z) := by
  obtain ⟨T, b, hT2, hit, hb, hst, hvis⟩ := eb_claim hT _ root rfl
  have huniv : ∀ z, z ∈ ebSub w par root := fun z => by
    obtain ⟨m, hm⟩ := hT.reach_root (dep z) z rfl
    exact mem_ebSub.2 ⟨m, hm⟩
  have hcard : (ebSub w par root).card = w.n := by
    rw [Finset.eq_univ_of_forall huniv, Finset.card_univ, Fintype.card_fin]
  refine ⟨T, b, by omega, hit, hb, ?_, fun z => hvis z (huniv z)⟩
  intro m hm
  have h := hst m hm
  obtain ⟨v, a, hva⟩ : ∃ v a, (ebStep w par kids)^[m] (root, 0) = (v, a) := ⟨_, _, rfl⟩
  rw [hva] at h ⊢
  dsimp only at h ⊢
  cases hn : ebNext (kids v) a with
  | some q => exact ⟨q, 0, ebMove_down hn⟩
  | none =>
    cases hp : par v with
    | some p => exact ⟨p, _, ebMove_up hn rfl⟩
    | none =>
      exfalso
      have hv := (hT.root_iff v).1 hp
      rcases h with h | ⟨-, q, hq, hqa⟩
      · rw [hv] at h
        omega
      · rw [hv] at hn
        have := ebNext_none_lt hn q hq
        omega

/-! ## The composed rule -/

/-- Run the given rule on projected lights, in phase 0. -/
noncomputable def ebRun (rule : TRule 1) (D deg : ℕ) (rv : Fin D → Fin D) (l : TMem 1 D)
    (others : Multiset (TMem 1 D)) :
    TMem 1 D × MobilityMatters.Graphs.AgentsRound.AgentAct (Fin D) :=
  (eb0 (rule D deg rv l (others.map ebBase)).1, (rule D deg rv l (others.map ebBase)).2)

/-- Phase 0: the given rule; the leader's flag starts tour 1; a tour-2 leader hands a countdown;
a tour-1 leader co-located leaves the agent unchanged. -/
noncomputable def ebPhase0 (rule : TRule 1) (done : ∀ D, TMem 1 D → Bool) (D deg : ℕ)
    (rv : Fin D → Fin D) (l : TMem 1 D) (others : Multiset (TMem 1 D)) :
    TMem 1 D × MobilityMatters.Graphs.AgentsRound.AgentAct (Fin D) :=
  if done D l = true then (eb1 l 0 0 0 0, .stay)
  else
    match ebPick others with
    | some o =>
      if o.reg % 2 = 0 then ebRun rule D deg rv l others
      else if ebTag o = 1 then (eb1 l 3 (ebZ o - ebY o) 0 0, .stay)
      else (eb0 l, .stay)
    | none => ebRun rule D deg rv l others

/-- Phase 1: countdown, fired leader, walking leader. -/
noncomputable def ebPhase1 (parOf : ∀ D, TMem 1 D → Option (Fin D))
    (kidsOf : ∀ D, TMem 1 D → Finset (Fin D)) (D : ℕ) (rv : Fin D → Fin D) (l : TMem 1 D)
    (tg x y z : ℕ) (others : Multiset (TMem 1 D)) :
    TMem 1 D × MobilityMatters.Graphs.AgentsRound.AgentAct (Fin D) :=
  if tg = 3 then (eb1 l 3 (x - 1) 0 0, .stay)
  else if tg = 2 then (eb1 l 2 0 0 0, .stay)
  else
    match ebMove rv (parOf D (ebView l others)) (kidsOf D (ebView l others)) x with
    | some (q, b) => (eb1 l tg b (y + 1) z, .leave q)
    | none => if tg = 0 then (eb1 l 1 0 0 y, .stay) else (eb1 l 2 0 0 0, .stay)

/-- The composed rule. -/
noncomputable def ebRule (rule : TRule 1) (parOf : ∀ D, TMem 1 D → Option (Fin D))
    (kidsOf : ∀ D, TMem 1 D → Finset (Fin D)) (done : ∀ D, TMem 1 D → Bool) (D deg : ℕ)
    (rv : Fin D → Fin D) (l : TMem 1 D) (others : Multiset (TMem 1 D)) :
    TMem 1 D × MobilityMatters.Graphs.AgentsRound.AgentAct (Fin D) :=
  if l.reg % 2 = 0 then ebPhase0 rule done D deg rv (ebBase l) others
  else ebPhase1 parOf kidsOf D rv (ebBase l) (ebTag l) (ebX l) (ebY l) (ebZ l) others

theorem ebRule_eb0 {rule : TRule 1} {parOf : ∀ D, TMem 1 D → Option (Fin D)}
    {kidsOf : ∀ D, TMem 1 D → Finset (Fin D)} {done : ∀ D, TMem 1 D → Bool} {D deg : ℕ}
    {rv : Fin D → Fin D} (l : TMem 1 D) (others : Multiset (TMem 1 D)) :
    ebRule rule parOf kidsOf done D deg rv (eb0 l) others = ebPhase0 rule done D deg rv l others := by
  rw [ebRule, ite_eq_left (eb0_mod l), ebBase_eb0]

theorem ebRule_eb1 {rule : TRule 1} {parOf : ∀ D, TMem 1 D → Option (Fin D)}
    {kidsOf : ∀ D, TMem 1 D → Finset (Fin D)} {done : ∀ D, TMem 1 D → Bool} {D deg : ℕ}
    {rv : Fin D → Fin D} (l : TMem 1 D) (tg x y z : ℕ) (others : Multiset (TMem 1 D)) :
    ebRule rule parOf kidsOf done D deg rv (eb1 l tg x y z) others =
      ebPhase1 parOf kidsOf D rv l tg x y z others := by
  rw [ebRule, ite_eq_right (eb1_mod l tg x y z), ebBase_eb1, ebTag_eb1, ebX_eb1, ebY_eb1, ebZ_eb1]

theorem ebPhase0_run {rule : TRule 1} {done : ∀ D, TMem 1 D → Bool} {D deg : ℕ}
    {rv : Fin D → Fin D} {l : TMem 1 D} {others : Multiset (TMem 1 D)} (hd : done D l = false)
    (hall : ∀ o ∈ others, o.reg % 2 = 0) :
    ebPhase0 rule done D deg rv l others = ebRun rule D deg rv l others := by
  rw [ebPhase0, ite_eq_right (show ¬ done D l = true by rw [hd]; decide)]
  cases hp : ebPick others with
  | none => rfl
  | some o => exact ite_eq_left (hall o (ebPick_mem hp))

theorem ebPhase0_start {rule : TRule 1} {done : ∀ D, TMem 1 D → Bool} {D deg : ℕ}
    {rv : Fin D → Fin D} {l : TMem 1 D} {others : Multiset (TMem 1 D)} (hd : done D l = true) :
    ebPhase0 rule done D deg rv l others = (eb1 l 0 0 0 0, .stay) := by
  rw [ebPhase0, ite_eq_left hd]

theorem ebPhase0_meet {rule : TRule 1} {done : ∀ D, TMem 1 D → Bool} {D deg : ℕ}
    {rv : Fin D → Fin D} {l : TMem 1 D} (hd : done D l = false) (lL : TMem 1 D) (τ x y z : ℕ) :
    ebPhase0 rule done D deg rv l {eb1 lL τ x y z} =
      if τ = 1 then (eb1 l 3 (z - y) 0 0, .stay) else (eb0 l, .stay) := by
  rw [ebPhase0, ite_eq_right (show ¬ done D l = true by rw [hd]; decide), ebPick_single]
  dsimp only
  rw [ite_eq_right (eb1_mod lL τ x y z), ebTag_eb1, ebZ_eb1, ebY_eb1]

theorem ebPhase1_cd {parOf : ∀ D, TMem 1 D → Option (Fin D)}
    {kidsOf : ∀ D, TMem 1 D → Finset (Fin D)} {D : ℕ} {rv : Fin D → Fin D} {l : TMem 1 D}
    {x y z : ℕ} {others : Multiset (TMem 1 D)} :
    ebPhase1 parOf kidsOf D rv l 3 x y z others = (eb1 l 3 (x - 1) 0 0, .stay) := by
  rw [ebPhase1, ite_eq_left rfl]

theorem ebPhase1_fired {parOf : ∀ D, TMem 1 D → Option (Fin D)}
    {kidsOf : ∀ D, TMem 1 D → Finset (Fin D)} {D : ℕ} {rv : Fin D → Fin D} {l : TMem 1 D}
    {x y z : ℕ} {others : Multiset (TMem 1 D)} :
    ebPhase1 parOf kidsOf D rv l 2 x y z others = (eb1 l 2 0 0 0, .stay) := by
  rw [ebPhase1, ite_eq_right (show ¬ (2 : ℕ) = 3 by decide), ite_eq_left rfl]

theorem ebPhase1_move {parOf : ∀ D, TMem 1 D → Option (Fin D)}
    {kidsOf : ∀ D, TMem 1 D → Finset (Fin D)} {D : ℕ} {rv : Fin D → Fin D} {l : TMem 1 D}
    {tg x y z : ℕ} {others : Multiset (TMem 1 D)} {q : Fin D} {b : ℕ} (h3 : tg ≠ 3) (h2 : tg ≠ 2)
    (hm : ebMove rv (parOf D (ebView l others)) (kidsOf D (ebView l others)) x = some (q, b)) :
    ebPhase1 parOf kidsOf D rv l tg x y z others = (eb1 l tg b (y + 1) z, .leave q) := by
  rw [ebPhase1, ite_eq_right h3, ite_eq_right h2, hm]

theorem ebPhase1_stop {parOf : ∀ D, TMem 1 D → Option (Fin D)}
    {kidsOf : ∀ D, TMem 1 D → Finset (Fin D)} {D : ℕ} {rv : Fin D → Fin D} {l : TMem 1 D}
    {tg x y z : ℕ} {others : Multiset (TMem 1 D)} (h3 : tg ≠ 3) (h2 : tg ≠ 2)
    (hm : ebMove rv (parOf D (ebView l others)) (kidsOf D (ebView l others)) x = none) :
    ebPhase1 parOf kidsOf D rv l tg x y z others =
      if tg = 0 then (eb1 l 1 0 0 y, .stay) else (eb1 l 2 0 0 0, .stay) := by
  rw [ebPhase1, ite_eq_right h3, ite_eq_right h2, hm]

/-! ## Runs of the composed rule -/

theorem eb_hstep {rule : TRule 1} {parOf : ∀ D, TMem 1 D → Option (Fin D)}
    {kidsOf : ∀ D, TMem 1 D → Finset (Fin D)} {done : ∀ D, TMem 1 D → Bool}
    {w : GraphAgentInstance} {k : ℕ} (R : PhaseRun (ebRule rule parOf kidsOf done) w k) (t : ℕ)
    (i : Fin k) {out : TMem 1 w.D × MobilityMatters.Graphs.AgentsRound.AgentAct (Fin w.D)}
    (h : ebRule rule parOf kidsOf done w.D (w.G.degree (R.pos t i)) (w.G.rev (R.pos t i))
      (R.lt t i) (tCoLights (R.pos t) (R.lt t) i) = out) :
    R.pos (t + 1) i = tStepTo w.G (R.pos t i) out.2 ∧
      R.lt (t + 1) i = { out.1 with label := (R.lt t i).label } := by
  subst h
  exact R.hstep t i

/-- The run of the given rule from the same start (as `TriangleSetupTree.phaseStates`). -/
noncomputable def ebStates {w : GraphAgentInstance} {k : ℕ} (rule : TRule 1)
    (start : Fin k → Fin w.n) (light : Fin k → TMem 1 w.D) :
    ℕ → (Fin k → Fin w.n) × (Fin k → TMem 1 w.D)
  | 0 => (start, light)
  | t + 1 =>
    let (pos, lt) := ebStates rule start light t
    let step := fun i => rule w.D (w.G.degree (pos i)) (w.G.rev (pos i)) (lt i)
      (tCoLights pos lt i)
    (fun i => tStepTo w.G (pos i) (step i).2,
      fun i => { (step i).1 with label := (lt i).label })

/-- The phase run of the given rule from the start of `R` with zero registers. -/
noncomputable def ebStart {rule' : TRule 1} {w : GraphAgentInstance} {k : ℕ}
    (R : PhaseRun rule' w k) (rule : TRule 1) : PhaseRun rule w k where
  pos t := (ebStates rule (R.pos 0) (fun i => phaseLight w.D 0 (some (R.lab i))) t).1
  lt t := (ebStates rule (R.pos 0) (fun i => phaseLight w.D 0 (some (R.lab i))) t).2
  hstep := fun _ _ => ⟨rfl, rfl⟩
  lab := R.lab
  hlab := R.hlab
  hlabk := R.hlabk
  label0 := fun _ => rfl
  hkn := R.hkn
  hconn := R.hconn

theorem eb_sim {rule : TRule 1} {parOf : ∀ D, TMem 1 D → Option (Fin D)}
    {kidsOf : ∀ D, TMem 1 D → Finset (Fin D)} {done : ∀ D, TMem 1 D → Bool}
    {w : GraphAgentInstance} {k : ℕ} (R : PhaseRun (ebRule rule parOf kidsOf done) w k)
    (P : PhaseRun rule w k) (hp0 : R.pos 0 = P.pos 0) (hl0 : ∀ i, R.lt 0 i = eb0 (P.lt 0 i))
    (s : ℕ) (hbefore : ∀ t < s, ∀ i, done w.D (P.lt t i) = false) :
    ∀ t ≤ s, R.pos t = P.pos t ∧ R.lt t = fun i => eb0 (P.lt t i) := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨hp0, funext hl0⟩
  | succ t ih =>
    intro ht
    obtain ⟨hp, hl⟩ := ih (by omega)
    have hall : ∀ i, ∀ o ∈ tCoLights (P.pos t) (fun j => eb0 (P.lt t j)) i, o.reg % 2 = 0 := by
      intro i o ho
      unfold tCoLights at ho
      obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 ho
      exact eb0_mod _
    have hmap : ∀ i, (tCoLights (P.pos t) (fun j => eb0 (P.lt t j)) i).map ebBase =
        tCoLights (P.pos t) (P.lt t) i := by
      intro i
      unfold tCoLights
      rw [Multiset.map_map]
      congr 1
      funext j
      exact ebBase_eb0 _
    have hst : ∀ i, ebRule rule parOf kidsOf done w.D (w.G.degree (R.pos t i))
        (w.G.rev (R.pos t i)) (R.lt t i) (tCoLights (R.pos t) (R.lt t) i) =
        (eb0 (rule w.D (w.G.degree (P.pos t i)) (w.G.rev (P.pos t i)) (P.lt t i)
            (tCoLights (P.pos t) (P.lt t) i)).1,
          (rule w.D (w.G.degree (P.pos t i)) (w.G.rev (P.pos t i)) (P.lt t i)
            (tCoLights (P.pos t) (P.lt t) i)).2) := by
      intro i
      rw [hp, hl, ebRule_eb0, ebPhase0_run (hbefore t (by omega) i) (hall i), ebRun, hmap]
    constructor
    · funext i
      exact (eb_hstep R t i (hst i)).1.trans (by rw [hp]; exact ((P.hstep t i).1).symm)
    · funext i
      exact (eb_hstep R t i (hst i)).2.trans (by rw [hl, (P.hstep t i).2]; rfl)

/-- The configuration after the leader's flag: homes, frozen lights, the leader, and the fixed
point of every non-leader alone at its home. -/
structure EbCtx (rule : TRule 1) (done : ∀ D, TMem 1 D → Bool) (w : GraphAgentInstance)
    (k : ℕ) where
  h0 : Fin k → Fin w.n
  hb : Function.Bijective h0
  L0 : Fin k → TMem 1 w.D
  i0 : Fin k
  fix : ∀ i, i ≠ i0 →
    (rule w.D (w.G.degree (h0 i)) (w.G.rev (h0 i)) (L0 i) 0).2 = .stay ∧
    { (rule w.D (w.G.degree (h0 i)) (w.G.rev (h0 i)) (L0 i) 0).1 with label := (L0 i).label } =
      L0 i
  nd : ∀ i, i ≠ i0 → done w.D (L0 i) = false

/-- The agent at a node. -/
noncomputable def EbCtx.inv {rule : TRule 1} {done : ∀ D, TMem 1 D → Bool}
    {w : GraphAgentInstance} {k : ℕ} (c : EbCtx rule done w k) (v : Fin w.n) : Fin k :=
  (Equiv.ofBijective c.h0 c.hb).symm v

theorem EbCtx.h0_inv {rule : TRule 1} {done : ∀ D, TMem 1 D → Bool}
    {w : GraphAgentInstance} {k : ℕ} (c : EbCtx rule done w k) (v : Fin w.n) :
    c.h0 (c.inv v) = v :=
  (Equiv.ofBijective c.h0 c.hb).apply_symm_apply v

theorem EbCtx.inv_h0 {rule : TRule 1} {done : ∀ D, TMem 1 D → Bool}
    {w : GraphAgentInstance} {k : ℕ} (c : EbCtx rule done w k) (i : Fin k) :
    c.inv (c.h0 i) = i :=
  (Equiv.ofBijective c.h0 c.hb).symm_apply_apply i

/-- The stored parent port at a node. -/
noncomputable def EbCtx.par {rule : TRule 1} {done : ∀ D, TMem 1 D → Bool}
    {w : GraphAgentInstance} {k : ℕ} (c : EbCtx rule done w k)
    (parOf : ∀ D, TMem 1 D → Option (Fin D)) (v : Fin w.n) : Option (Fin w.D) :=
  parOf w.D (c.L0 (c.inv v))

/-- The stored child ports at a node. -/
noncomputable def EbCtx.kids {rule : TRule 1} {done : ∀ D, TMem 1 D → Bool}
    {w : GraphAgentInstance} {k : ℕ} (c : EbCtx rule done w k)
    (kidsOf : ∀ D, TMem 1 D → Finset (Fin D)) (v : Fin w.n) : Finset (Fin w.D) :=
  kidsOf w.D (c.L0 (c.inv v))

/-- The tour state after `m` steps. -/
noncomputable def EbCtx.xs {rule : TRule 1} {done : ∀ D, TMem 1 D → Bool}
    {w : GraphAgentInstance} {k : ℕ} (c : EbCtx rule done w k)
    (parOf : ∀ D, TMem 1 D → Option (Fin D)) (kidsOf : ∀ D, TMem 1 D → Finset (Fin D))
    (m : ℕ) : Fin w.n × ℕ :=
  (ebStep w (c.par parOf) (c.kids kidsOf))^[m] (c.h0 c.i0, 0)

theorem EbCtx.xs_succ {rule : TRule 1} {done : ∀ D, TMem 1 D → Bool}
    {w : GraphAgentInstance} {k : ℕ} (c : EbCtx rule done w k)
    (parOf : ∀ D, TMem 1 D → Option (Fin D)) (kidsOf : ∀ D, TMem 1 D → Finset (Fin D))
    (m : ℕ) :
    c.xs parOf kidsOf (m + 1) = ebStep w (c.par parOf) (c.kids kidsOf) (c.xs parOf kidsOf m) :=
  Function.iterate_succ_apply' _ _ _

theorem eb_xs_le {rule : TRule 1} {done : ∀ D, TMem 1 D → Bool}
    {w : GraphAgentInstance} {k : ℕ} (c : EbCtx rule done w k)
    (parOf : ∀ D, TMem 1 D → Option (Fin D)) (kidsOf : ∀ D, TMem 1 D → Finset (Fin D)) :
    ∀ m, (c.xs parOf kidsOf m).2 ≤ w.D := by
  intro m
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rw [EbCtx.xs_succ]
    exact ebStep_snd_le w _ _ _ ih

theorem eb_tree {rule : TRule 1} {done : ∀ D, TMem 1 D → Bool}
    {w : GraphAgentInstance} {k : ℕ} (c : EbCtx rule done w k)
    (parOf : ∀ D, TMem 1 D → Option (Fin D)) (kidsOf : ∀ D, TMem 1 D → Finset (Fin D))
    (depth : Fin k → ℕ)
    (hdepth : ∀ i, (parOf w.D (c.L0 i) = none ↔ depth i = 0) ∧
      ∀ q, parOf w.D (c.L0 i) = some q → q.val < w.G.degree (c.h0 i) ∧
        ∃ j, c.h0 j = w.G.nbr (c.h0 i) q ∧ depth i = depth j + 1)
    (hroot : ∀ i, parOf w.D (c.L0 i) = none ↔ i = c.i0)
    (hkids : ∀ i (q : Fin w.D), q ∈ kidsOf w.D (c.L0 i) ↔
      q.val < w.G.degree (c.h0 i) ∧ ∃ j, c.h0 j = w.G.nbr (c.h0 i) q ∧
        parOf w.D (c.L0 j) = some (w.G.rev (c.h0 i) q)) :
    EbTree w (c.par parOf) (c.kids kidsOf) (fun v => depth (c.inv v)) (c.h0 c.i0) where
  root_iff v := by
    show parOf w.D (c.L0 (c.inv v)) = none ↔ v = c.h0 c.i0
    rw [hroot]
    constructor
    · intro h
      rw [← h, c.h0_inv]
    · intro h
      rw [h, c.inv_h0]
  dep0 v := (hdepth (c.inv v)).1
  up v p hp := by
    obtain ⟨h1, j, hj, hd⟩ := (hdepth (c.inv v)).2 p hp
    rw [c.h0_inv] at h1 hj
    refine ⟨h1, ?_⟩
    show depth (c.inv v) = depth (c.inv (w.G.nbr v p)) + 1
    rw [← hj, c.inv_h0]
    exact hd
  kid v q := by
    show q ∈ kidsOf w.D (c.L0 (c.inv v)) ↔
      q.val < w.G.degree v ∧ parOf w.D (c.L0 (c.inv (w.G.nbr v q))) = some (w.G.rev v q)
    rw [hkids, c.h0_inv]
    constructor
    · rintro ⟨h1, j, hj, hp⟩
      refine ⟨h1, ?_⟩
      rw [← hj, c.inv_h0]
      exact hp
    · rintro ⟨h1, hp⟩
      exact ⟨h1, c.inv (w.G.nbr v q), c.h0_inv _, hp⟩

theorem eb_co_nl {rule : TRule 1} {done : ∀ D, TMem 1 D → Bool}
    {w : GraphAgentInstance} {k : ℕ} (c : EbCtx rule done w k) {pos : Fin k → Fin w.n}
    (lt : Fin k → TMem 1 w.D) {x : Fin w.n} (hp0 : pos c.i0 = x)
    (hpi : ∀ i, i ≠ c.i0 → pos i = c.h0 i) (i : Fin k) (hi : i ≠ c.i0) :
    (x = c.h0 i → tCoLights pos lt i = {lt c.i0}) ∧ (x ≠ c.h0 i → tCoLights pos lt i = 0) := by
  constructor
  · intro hx
    apply eb_co1 pos lt i c.i0 (Ne.symm hi) (by rw [hp0, hpi i hi, hx])
    intro a ha hpa
    by_contra hne
    rw [hpi a hne, hpi i hi] at hpa
    exact ha (c.hb.1 hpa)
  · intro hx
    apply eb_co0 pos lt i
    intro a ha hpa
    by_cases hai : a = c.i0
    · rw [hai, hp0, hpi i hi] at hpa
      exact hx hpa
    · rw [hpi a hai, hpi i hi] at hpa
      exact ha (c.hb.1 hpa)

theorem eb_co_leader {rule : TRule 1} {done : ∀ D, TMem 1 D → Bool}
    {w : GraphAgentInstance} {k : ℕ} (c : EbCtx rule done w k) {pos : Fin k → Fin w.n}
    (lt : Fin k → TMem 1 w.D) {x : Fin w.n} (hp0 : pos c.i0 = x)
    (hpi : ∀ i, i ≠ c.i0 → pos i = c.h0 i) :
    (x = c.h0 c.i0 → tCoLights pos lt c.i0 = 0) ∧
      (x ≠ c.h0 c.i0 → tCoLights pos lt c.i0 = {lt (c.inv x)}) := by
  constructor
  · intro hx
    apply eb_co0 pos lt c.i0
    intro a ha hpa
    rw [hpi a ha, hp0, hx] at hpa
    exact ha (c.hb.1 hpa)
  · intro hx
    have hj : c.inv x ≠ c.i0 := fun h => hx (by rw [← h, c.h0_inv])
    apply eb_co1 pos lt c.i0 (c.inv x) hj (by rw [hpi _ hj, c.h0_inv, hp0])
    intro a ha hpa
    rw [hpi a ha, hp0] at hpa
    rw [← hpa, c.inv_h0]

theorem eb_view {rule : TRule 1} {done : ∀ D, TMem 1 D → Bool}
    {w : GraphAgentInstance} {k : ℕ} (c : EbCtx rule done w k) {pos : Fin k → Fin w.n}
    (lt : Fin k → TMem 1 w.D) {x : Fin w.n} (hp0 : pos c.i0 = x)
    (hpi : ∀ i, i ≠ c.i0 → pos i = c.h0 i) (hnl : ∀ i, i ≠ c.i0 → ebBase (lt i) = c.L0 i) :
    ebView (c.L0 c.i0) (tCoLights pos lt c.i0) = c.L0 (c.inv x) := by
  by_cases hx : x = c.h0 c.i0
  · rw [(eb_co_leader c lt hp0 hpi).1 hx]
    simp only [ebView, ebPick_zero]
    rw [hx, c.inv_h0]
  · rw [(eb_co_leader c lt hp0 hpi).2 hx]
    simp only [ebView, ebPick_single]
    exact hnl _ (fun h => hx (by rw [← h, c.h0_inv]))

theorem eb_alone0 {rule : TRule 1} {parOf : ∀ D, TMem 1 D → Option (Fin D)}
    {kidsOf : ∀ D, TMem 1 D → Finset (Fin D)} {done : ∀ D, TMem 1 D → Bool}
    {w : GraphAgentInstance} {k : ℕ} (c : EbCtx rule done w k)
    (R : PhaseRun (ebRule rule parOf kidsOf done) w k) {t : ℕ} {i : Fin k} (hi : i ≠ c.i0)
    (hp : R.pos t i = c.h0 i) (hl : R.lt t i = eb0 (c.L0 i))
    (hco : tCoLights (R.pos t) (R.lt t) i = 0) :
    R.pos (t + 1) i = c.h0 i ∧ R.lt (t + 1) i = eb0 (c.L0 i) := by
  obtain ⟨hfs, hfl⟩ := c.fix i hi
  obtain ⟨e1, e2⟩ := eb_hstep R t i
    (out := ebRun rule w.D (w.G.degree (c.h0 i)) (w.G.rev (c.h0 i)) (c.L0 i) 0)
    (by rw [hp, hl, hco, ebRule_eb0, ebPhase0_run (c.nd i hi) (fun o ho => by simp at ho)])
  have hlab : (R.lt t i).label = (c.L0 i).label := by rw [hl]; rfl
  constructor
  · rw [e1, hp]
    unfold ebRun
    rw [Multiset.map_zero, hfs]
    rfl
  · rw [e2, hlab]
    unfold ebRun
    rw [Multiset.map_zero]
    show eb0 { (rule w.D (w.G.degree (c.h0 i)) (w.G.rev (c.h0 i)) (c.L0 i) 0).1 with
      label := (c.L0 i).label } = eb0 (c.L0 i)
    rw [hfl]

theorem eb_meet0 {rule : TRule 1} {parOf : ∀ D, TMem 1 D → Option (Fin D)}
    {kidsOf : ∀ D, TMem 1 D → Finset (Fin D)} {done : ∀ D, TMem 1 D → Bool}
    {w : GraphAgentInstance} {k : ℕ} (c : EbCtx rule done w k)
    (R : PhaseRun (ebRule rule parOf kidsOf done) w k) {t : ℕ} {i : Fin k} (hi : i ≠ c.i0)
    (hp : R.pos t i = c.h0 i) (hl : R.lt t i = eb0 (c.L0 i)) {lL : TMem 1 w.D} {τ x y z : ℕ}
    (hco : tCoLights (R.pos t) (R.lt t) i = {eb1 lL τ x y z}) :
    R.pos (t + 1) i = c.h0 i ∧
      R.lt (t + 1) i = if τ = 1 then eb1 (c.L0 i) 3 (z - y) 0 0 else eb0 (c.L0 i) := by
  obtain ⟨e1, e2⟩ := eb_hstep R t i
    (out := if τ = 1 then (eb1 (c.L0 i) 3 (z - y) 0 0, .stay) else (eb0 (c.L0 i), .stay))
    (by rw [hp, hl, hco, ebRule_eb0, ebPhase0_meet (c.nd i hi)])
  have hlab : (R.lt t i).label = (c.L0 i).label := by rw [hl]; rfl
  constructor
  · rw [e1, hp]
    split_ifs <;> rfl
  · rw [e2, hlab]
    split_ifs <;> rfl

theorem eb_count {rule : TRule 1} {parOf : ∀ D, TMem 1 D → Option (Fin D)}
    {kidsOf : ∀ D, TMem 1 D → Finset (Fin D)} {done : ∀ D, TMem 1 D → Bool}
    {w : GraphAgentInstance} {k : ℕ} (R : PhaseRun (ebRule rule parOf kidsOf done) w k) {t : ℕ}
    {i : Fin k} {l : TMem 1 w.D} {d : ℕ} (hl : R.lt t i = eb1 l 3 d 0 0) :
    R.pos (t + 1) i = R.pos t i ∧ R.lt (t + 1) i = eb1 l 3 (d - 1) 0 0 := by
  obtain ⟨e1, e2⟩ := eb_hstep R t i (out := (eb1 l 3 (d - 1) 0 0, .stay))
    (by rw [hl, ebRule_eb1, ebPhase1_cd])
  have hlab : (R.lt t i).label = l.label := by rw [hl]; rfl
  exact ⟨e1, by rw [e2, hlab]; rfl⟩

theorem eb_fired {rule : TRule 1} {parOf : ∀ D, TMem 1 D → Option (Fin D)}
    {kidsOf : ∀ D, TMem 1 D → Finset (Fin D)} {done : ∀ D, TMem 1 D → Bool}
    {w : GraphAgentInstance} {k : ℕ} (R : PhaseRun (ebRule rule parOf kidsOf done) w k) {t : ℕ}
    {i : Fin k} {l : TMem 1 w.D} (hl : R.lt t i = eb1 l 2 0 0 0) :
    R.pos (t + 1) i = R.pos t i ∧ R.lt (t + 1) i = eb1 l 2 0 0 0 := by
  obtain ⟨e1, e2⟩ := eb_hstep R t i (out := (eb1 l 2 0 0 0, .stay))
    (by rw [hl, ebRule_eb1, ebPhase1_fired])
  have hlab : (R.lt t i).label = l.label := by rw [hl]; rfl
  exact ⟨e1, by rw [e2, hlab]; rfl⟩

theorem eb_lead_start {rule : TRule 1} {parOf : ∀ D, TMem 1 D → Option (Fin D)}
    {kidsOf : ∀ D, TMem 1 D → Finset (Fin D)} {done : ∀ D, TMem 1 D → Bool}
    {w : GraphAgentInstance} {k : ℕ} (c : EbCtx rule done w k)
    (R : PhaseRun (ebRule rule parOf kidsOf done) w k) {t : ℕ}
    (hp : R.pos t c.i0 = c.h0 c.i0) (hl : R.lt t c.i0 = eb0 (c.L0 c.i0))
    (hd : done w.D (c.L0 c.i0) = true) :
    R.pos (t + 1) c.i0 = c.h0 c.i0 ∧ R.lt (t + 1) c.i0 = eb1 (c.L0 c.i0) 0 0 0 0 := by
  obtain ⟨e1, e2⟩ := eb_hstep R t c.i0 (out := (eb1 (c.L0 c.i0) 0 0 0 0, .stay))
    (by rw [hl, ebRule_eb0, ebPhase0_start hd])
  have hlab : (R.lt t c.i0).label = (c.L0 c.i0).label := by rw [hl]; rfl
  exact ⟨e1.trans hp, by rw [e2, hlab]; rfl⟩

theorem eb_walk {rule : TRule 1} {parOf : ∀ D, TMem 1 D → Option (Fin D)}
    {kidsOf : ∀ D, TMem 1 D → Finset (Fin D)} {done : ∀ D, TMem 1 D → Bool}
    {w : GraphAgentInstance} {k : ℕ} (c : EbCtx rule done w k)
    (R : PhaseRun (ebRule rule parOf kidsOf done) w k) {t : ℕ} {x : Fin w.n}
    {τ a y z : ℕ} (hτ3 : τ ≠ 3) (hτ2 : τ ≠ 2) (hp : R.pos t c.i0 = x)
    (hl : R.lt t c.i0 = eb1 (c.L0 c.i0) τ a y z)
    (hv : ebView (c.L0 c.i0) (tCoLights (R.pos t) (R.lt t) c.i0) = c.L0 (c.inv x)) :
    (∀ q b, ebMove (w.G.rev x) (c.par parOf x) (c.kids kidsOf x) a = some (q, b) →
      R.pos (t + 1) c.i0 = w.G.nbr x q ∧ R.lt (t + 1) c.i0 = eb1 (c.L0 c.i0) τ b (y + 1) z) ∧
    (ebMove (w.G.rev x) (c.par parOf x) (c.kids kidsOf x) a = none →
      R.pos (t + 1) c.i0 = x ∧
        R.lt (t + 1) c.i0 = if τ = 0 then eb1 (c.L0 c.i0) 1 0 0 y else eb1 (c.L0 c.i0) 2 0 0 0) := by
  have hm : ebMove (w.G.rev (R.pos t c.i0))
      (parOf w.D (ebView (c.L0 c.i0) (tCoLights (R.pos t) (R.lt t) c.i0)))
      (kidsOf w.D (ebView (c.L0 c.i0) (tCoLights (R.pos t) (R.lt t) c.i0))) a =
      ebMove (w.G.rev x) (c.par parOf x) (c.kids kidsOf x) a := by
    rw [hv, hp]
    rfl
  have hlab : (R.lt t c.i0).label = (c.L0 c.i0).label := by rw [hl]; rfl
  constructor
  · intro q b hmb
    obtain ⟨e1, e2⟩ := eb_hstep R t c.i0 (out := (eb1 (c.L0 c.i0) τ b (y + 1) z, .leave q))
      (by rw [hl, ebRule_eb1]; exact ebPhase1_move hτ3 hτ2 (hm.trans hmb))
    exact ⟨e1.trans (by rw [hp]; rfl), by rw [e2, hlab]; rfl⟩
  · intro hmn
    obtain ⟨e1, e2⟩ := eb_hstep R t c.i0
      (out := if τ = 0 then (eb1 (c.L0 c.i0) 1 0 0 y, .stay) else (eb1 (c.L0 c.i0) 2 0 0 0, .stay))
      (by rw [hl, ebRule_eb1]; exact ebPhase1_stop hτ3 hτ2 (hm.trans hmn))
    refine ⟨e1.trans ?_, ?_⟩
    · rw [hp]
      split_ifs <;> rfl
    · rw [e2, hlab]
      split_ifs <;> rfl

theorem eb_nv {τ m : ℕ} {P : ℕ → Prop} (hτ : τ = 0 ∨ τ = 1) (hv : ¬ (τ = 1 ∧ ∃ m' < m, P m')) :
    τ = 0 ∨ ∀ m' < m, ¬ P m' := by
  rcases hτ with h | h
  · exact Or.inl h
  · exact Or.inr fun m' hm' he => hv ⟨h, m', hm', he⟩

/-- The configuration at step `m` of a tour (`τ = 0` counting, `τ = 1` handing countdowns). -/
abbrev EbStage {rule : TRule 1} {parOf : ∀ D, TMem 1 D → Option (Fin D)}
    {kidsOf : ∀ D, TMem 1 D → Finset (Fin D)} {done : ∀ D, TMem 1 D → Bool}
    {w : GraphAgentInstance} {k : ℕ} (c : EbCtx rule done w k)
    (R : PhaseRun (ebRule rule parOf kidsOf done) w k) (τ z t0 m : ℕ) : Prop :=
  R.pos (t0 + m) c.i0 = (c.xs parOf kidsOf m).1 ∧
  R.lt (t0 + m) c.i0 = eb1 (c.L0 c.i0) τ (c.xs parOf kidsOf m).2 m z ∧
  ∀ i, i ≠ c.i0 → R.pos (t0 + m) i = c.h0 i ∧
    ((τ = 0 ∨ ∀ m' < m, (c.xs parOf kidsOf m').1 ≠ c.h0 i) → R.lt (t0 + m) i = eb0 (c.L0 i)) ∧
    (τ = 1 → (∃ m' < m, (c.xs parOf kidsOf m').1 = c.h0 i) →
      R.lt (t0 + m) i = eb1 (c.L0 i) 3 (z + 1 - m) 0 0)

theorem eb_stage {rule : TRule 1} {parOf : ∀ D, TMem 1 D → Option (Fin D)}
    {kidsOf : ∀ D, TMem 1 D → Finset (Fin D)} {done : ∀ D, TMem 1 D → Bool}
    {w : GraphAgentInstance} {k : ℕ} (c : EbCtx rule done w k)
    (R : PhaseRun (ebRule rule parOf kidsOf done) w k) (L : ℕ)
    (hmv : ∀ m < L, ∃ q b, ebMove (w.G.rev (c.xs parOf kidsOf m).1)
      (c.par parOf (c.xs parOf kidsOf m).1) (c.kids kidsOf (c.xs parOf kidsOf m).1)
      (c.xs parOf kidsOf m).2 = some (q, b))
    (τ z t0 : ℕ) (hτ : τ = 0 ∨ τ = 1)
    (h0p : R.pos t0 c.i0 = c.h0 c.i0) (h0l : R.lt t0 c.i0 = eb1 (c.L0 c.i0) τ 0 0 z)
    (h0i : ∀ i, i ≠ c.i0 → R.pos t0 i = c.h0 i ∧ R.lt t0 i = eb0 (c.L0 i)) :
    ∀ m ≤ L, EbStage c R τ z t0 m := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨h0p, h0l, fun i hi => ⟨(h0i i hi).1, fun _ => (h0i i hi).2,
      fun _ ⟨m', hm', _⟩ => absurd hm' (Nat.not_lt_zero m')⟩⟩
  | succ m ih =>
    intro hm
    obtain ⟨hp0, hl0, hnl⟩ := ih (by omega)
    obtain ⟨q, b, hqb⟩ := hmv m (by omega)
    have hpi : ∀ i, i ≠ c.i0 → R.pos (t0 + m) i = c.h0 i := fun i hi => (hnl i hi).1
    have hbase : ∀ i, i ≠ c.i0 → ebBase (R.lt (t0 + m) i) = c.L0 i := by
      intro i hi
      by_cases hv : τ = 1 ∧ ∃ m' < m, (c.xs parOf kidsOf m').1 = c.h0 i
      · rw [(hnl i hi).2.2 hv.1 hv.2, ebBase_eb1]
      · rw [(hnl i hi).2.1 (eb_nv hτ hv), ebBase_eb0]
    have hview := eb_view c (R.lt (t0 + m)) hp0 hpi hbase
    obtain ⟨e1, e2⟩ := (eb_walk c R (by omega) (by omega) hp0 hl0 hview).1 q b hqb
    have hxs : c.xs parOf kidsOf (m + 1) = (w.G.nbr (c.xs parOf kidsOf m).1 q, b) := by
      rw [EbCtx.xs_succ]
      exact ebStep_of_move w (c.par parOf) (c.kids kidsOf) hqb
    refine ⟨?_, ?_, ?_⟩
    · rw [hxs]
      exact e1
    · rw [hxs]
      exact e2
    · intro i hi
      have hpi' := hpi i hi
      by_cases hv : τ = 1 ∧ ∃ m' < m, (c.xs parOf kidsOf m').1 = c.h0 i
      · obtain ⟨f1, f2⟩ := eb_count R ((hnl i hi).2.2 hv.1 hv.2)
        refine ⟨f1.trans hpi', fun h => ?_, fun _ _ => ?_⟩
        · exfalso
          obtain ⟨h1, m', hm', he⟩ := hv
          rcases h with h | h
          · omega
          · exact h m' (by omega) he
        · exact f2.trans (congrArg (fun d => eb1 (c.L0 i) 3 d 0 0) (by omega))
      · have hnv := eb_nv hτ hv
        have hl := (hnl i hi).2.1 hnv
        by_cases hxi : (c.xs parOf kidsOf m).1 = c.h0 i
        · have hco := (eb_co_nl c (R.lt (t0 + m)) hp0 hpi i hi).1 hxi
          rw [hl0] at hco
          obtain ⟨f1, f2⟩ := eb_meet0 c R hi hpi' hl hco
          refine ⟨f1, fun h => ?_, fun h1 _ => ?_⟩
          · rcases h with h | h
            · exact f2.trans (ite_eq_right (by omega))
            · exact absurd hxi (h m (by omega))
          · exact f2.trans ((ite_eq_left h1).trans
              (congrArg (fun d => eb1 (c.L0 i) 3 d 0 0) (by omega)))
        · have hco := (eb_co_nl c (R.lt (t0 + m)) hp0 hpi i hi).2 hxi
          obtain ⟨f1, f2⟩ := eb_alone0 c R hi hpi' hl hco
          refine ⟨f1, fun _ => f2, fun h1 ⟨m', hm', he⟩ => ?_⟩
          exfalso
          rcases hnv with h | h
          · omega
          · by_cases hlt : m' < m
            · exact h m' hlt he
            · have hmm : m' = m := by omega
              rw [hmm] at he
              exact hxi he

theorem eb_stage_end {rule : TRule 1} {parOf : ∀ D, TMem 1 D → Option (Fin D)}
    {kidsOf : ∀ D, TMem 1 D → Finset (Fin D)} {done : ∀ D, TMem 1 D → Bool}
    {w : GraphAgentInstance} {k : ℕ} (c : EbCtx rule done w k)
    (R : PhaseRun (ebRule rule parOf kidsOf done) w k) (L b : ℕ)
    (hL : c.xs parOf kidsOf L = (c.h0 c.i0, b)) (hb : ∀ q ∈ c.kids kidsOf (c.h0 c.i0), q.val < b)
    (hroot : c.par parOf (c.h0 c.i0) = none) (τ z t0 : ℕ) (hτ : τ = 0 ∨ τ = 1)
    (hst : EbStage c R τ z t0 L) :
    R.pos (t0 + L + 1) c.i0 = c.h0 c.i0 ∧
      R.lt (t0 + L + 1) c.i0 =
        (if τ = 0 then eb1 (c.L0 c.i0) 1 0 0 L else eb1 (c.L0 c.i0) 2 0 0 0) ∧
      ∀ i, i ≠ c.i0 → R.pos (t0 + L + 1) i = c.h0 i ∧
        (R.lt (t0 + L) i = eb0 (c.L0 i) → R.lt (t0 + L + 1) i = eb0 (c.L0 i)) ∧
        (∀ d, R.lt (t0 + L) i = eb1 (c.L0 i) 3 d 0 0 →
          R.lt (t0 + L + 1) i = eb1 (c.L0 i) 3 (d - 1) 0 0) := by
  obtain ⟨hp0, hl0, hnl⟩ := hst
  rw [hL] at hp0 hl0
  dsimp only at hp0 hl0
  have hpi : ∀ i, i ≠ c.i0 → R.pos (t0 + L) i = c.h0 i := fun i hi => (hnl i hi).1
  have hbase : ∀ i, i ≠ c.i0 → ebBase (R.lt (t0 + L) i) = c.L0 i := by
    intro i hi
    by_cases hv : τ = 1 ∧ ∃ m' < L, (c.xs parOf kidsOf m').1 = c.h0 i
    · rw [(hnl i hi).2.2 hv.1 hv.2, ebBase_eb1]
    · rw [(hnl i hi).2.1 (eb_nv hτ hv), ebBase_eb0]
  have hview := eb_view c (R.lt (t0 + L)) hp0 hpi hbase
  have hstop : ebMove (w.G.rev (c.h0 c.i0)) (c.par parOf (c.h0 c.i0))
      (c.kids kidsOf (c.h0 c.i0)) b = none :=
    ebMove_stop (ebNext_eq_none hb) hroot
  obtain ⟨e1, e2⟩ := (eb_walk c R (by omega) (by omega) hp0 hl0 hview).2 hstop
  refine ⟨e1, e2, fun i hi => ?_⟩
  have hxi : c.h0 c.i0 ≠ c.h0 i := fun h => hi (c.hb.1 h).symm
  have hco := (eb_co_nl c (R.lt (t0 + L)) hp0 hpi i hi).2 hxi
  refine ⟨?_, fun hl => (eb_alone0 c R hi (hpi i hi) hl hco).2, fun d hl => (eb_count R hl).2⟩
  by_cases hv : τ = 1 ∧ ∃ m' < L, (c.xs parOf kidsOf m').1 = c.h0 i
  · exact (eb_count R ((hnl i hi).2.2 hv.1 hv.2)).1.trans (hpi i hi)
  · exact (eb_alone0 c R hi (hpi i hi) ((hnl i hi).2.1 (eb_nv hτ hv)) hco).1

theorem eb_stages {rule : TRule 1} {parOf : ∀ D, TMem 1 D → Option (Fin D)}
    {kidsOf : ∀ D, TMem 1 D → Finset (Fin D)} {done : ∀ D, TMem 1 D → Bool}
    {w : GraphAgentInstance} {k : ℕ} (c : EbCtx rule done w k)
    (R : PhaseRun (ebRule rule parOf kidsOf done) w k) (s L b : ℕ)
    (hs0 : ∀ i, R.pos s i = c.h0 i) (hsl : ∀ i, R.lt s i = eb0 (c.L0 i))
    (hd0 : done w.D (c.L0 c.i0) = true)
    (hL : c.xs parOf kidsOf L = (c.h0 c.i0, b)) (hb : ∀ q ∈ c.kids kidsOf (c.h0 c.i0), q.val < b)
    (hroot : c.par parOf (c.h0 c.i0) = none)
    (hmv : ∀ m < L, ∃ q b', ebMove (w.G.rev (c.xs parOf kidsOf m).1)
      (c.par parOf (c.xs parOf kidsOf m).1) (c.kids kidsOf (c.xs parOf kidsOf m).1)
      (c.xs parOf kidsOf m).2 = some (q, b'))
    (hvis : ∀ i, i ≠ c.i0 → ∃ m < L, (c.xs parOf kidsOf m).1 = c.h0 i) :
    (∀ m ≤ L, EbStage c R 0 0 (s + 1) m) ∧ (∀ m ≤ L, EbStage c R 1 L (s + 1 + L + 1) m) ∧
    ∀ j, (∀ i, R.pos (s + 1 + L + 1 + L + 1 + j) i = c.h0 i) ∧
      R.lt (s + 1 + L + 1 + L + 1 + j) c.i0 = eb1 (c.L0 c.i0) 2 0 0 0 ∧
      ∀ i, i ≠ c.i0 → R.lt (s + 1 + L + 1 + L + 1 + j) i = eb1 (c.L0 i) 3 0 0 0 := by
  have hpi : ∀ i, i ≠ c.i0 → R.pos s i = c.h0 i := fun i _ => hs0 i
  obtain ⟨a1, a2⟩ := eb_lead_start c R (hs0 c.i0) (hsl c.i0) hd0
  have a3 : ∀ i, i ≠ c.i0 → R.pos (s + 1) i = c.h0 i ∧ R.lt (s + 1) i = eb0 (c.L0 i) := by
    intro i hi
    have hxi : c.h0 c.i0 ≠ c.h0 i := fun h => hi (c.hb.1 h).symm
    exact eb_alone0 c R hi (hs0 i) (hsl i) ((eb_co_nl c (R.lt s) (hs0 c.i0) hpi i hi).2 hxi)
  have st1 := eb_stage c R L hmv 0 0 (s + 1) (Or.inl rfl) a1 a2 a3
  obtain ⟨b1, b2, b3⟩ := eb_stage_end c R L b hL hb hroot 0 0 (s + 1) (Or.inl rfl) (st1 L le_rfl)
  rw [ite_eq_left rfl] at b2
  have b4 : ∀ i, i ≠ c.i0 → R.pos (s + 1 + L + 1) i = c.h0 i ∧
      R.lt (s + 1 + L + 1) i = eb0 (c.L0 i) := by
    intro i hi
    exact ⟨(b3 i hi).1, (b3 i hi).2.1 (((st1 L le_rfl).2.2 i hi).2.1 (Or.inl rfl))⟩
  have st2 := eb_stage c R L hmv 1 L (s + 1 + L + 1) (Or.inr rfl) b1 b2 b4
  obtain ⟨d1, d2, d3⟩ :=
    eb_stage_end c R L b hL hb hroot 1 L (s + 1 + L + 1) (Or.inr rfl) (st2 L le_rfl)
  rw [ite_eq_right Nat.one_ne_zero] at d2
  have d4 : ∀ i, i ≠ c.i0 → R.pos (s + 1 + L + 1 + L + 1) i = c.h0 i ∧
      R.lt (s + 1 + L + 1 + L + 1) i = eb1 (c.L0 i) 3 0 0 0 := by
    intro i hi
    obtain ⟨m', hm', he⟩ := hvis i hi
    have h1 := ((st2 L le_rfl).2.2 i hi).2.2 rfl ⟨m', hm', he⟩
    refine ⟨(d3 i hi).1, ?_⟩
    have h2 := (d3 i hi).2.2 _ h1
    rw [show L + 1 - L - 1 = 0 by omega] at h2
    exact h2
  refine ⟨st1, st2, ?_⟩
  intro j
  induction j with
  | zero =>
    refine ⟨fun i => ?_, d2, fun i hi => (d4 i hi).2⟩
    by_cases hi : i = c.i0
    · rw [hi]
      exact d1
    · exact (d4 i hi).1
  | succ j ih =>
    obtain ⟨g1, g2, g3⟩ := ih
    obtain ⟨f1, f2⟩ := eb_fired R g2
    refine ⟨fun i => ?_, f2, fun i hi => (eb_count R (g3 i hi)).2⟩
    by_cases hi : i = c.i0
    · rw [hi]
      exact f1.trans (g1 c.i0)
    · exact (eb_count R (g3 i hi)).1.trans (g1 i)

/-- A light of the run after `s`: the frozen light, or a phase-1 light with small counters. -/
abbrev EbOk {D : ℕ} (l0 : TMem 1 D) (V : ℕ) (l : TMem 1 D) : Prop :=
  l = eb0 l0 ∨ ∃ τ x y z, τ ≤ 3 ∧ x ≤ V ∧ y ≤ V ∧ z ≤ V ∧ l = eb1 l0 τ x y z

theorem eb_after {rule : TRule 1} {parOf : ∀ D, TMem 1 D → Option (Fin D)}
    {kidsOf : ∀ D, TMem 1 D → Finset (Fin D)} {done : ∀ D, TMem 1 D → Bool}
    {w : GraphAgentInstance} {k : ℕ} (c : EbCtx rule done w k)
    (R : PhaseRun (ebRule rule parOf kidsOf done) w k) (s L : ℕ)
    (st1 : ∀ m ≤ L, EbStage c R 0 0 (s + 1) m)
    (st2 : ∀ m ≤ L, EbStage c R 1 L (s + 1 + L + 1) m)
    (fin : ∀ j, (∀ i, R.pos (s + 1 + L + 1 + L + 1 + j) i = c.h0 i) ∧
      R.lt (s + 1 + L + 1 + L + 1 + j) c.i0 = eb1 (c.L0 c.i0) 2 0 0 0 ∧
      ∀ i, i ≠ c.i0 → R.lt (s + 1 + L + 1 + L + 1 + j) i = eb1 (c.L0 i) 3 0 0 0)
    (hD : ∀ m, (c.xs parOf kidsOf m).2 ≤ w.D) :
    ∀ t, s < t → ∀ i, EbOk (c.L0 i) (w.D + L + 1) (R.lt t i) ∧
      (t < s + 1 + L + 1 + L + 1 → ebReady w.D (R.lt t i) = none) := by
  intro t hst i
  by_cases h1 : t ≤ s + 1 + L
  · obtain ⟨m, rfl⟩ : ∃ m, t = s + 1 + m := ⟨t - (s + 1), by omega⟩
    obtain ⟨_, hl0, hnl⟩ := st1 m (by omega)
    by_cases hi : i = c.i0
    · rw [hi, hl0]
      refine ⟨Or.inr ⟨0, (c.xs parOf kidsOf m).2, m, 0, by omega, (hD m).trans (by omega),
        by omega, by omega, rfl⟩, fun _ => ?_⟩
      rw [ebReady_eb1]
      exact ite_eq_right (by omega)
    · rw [(hnl i hi).2.1 (Or.inl rfl)]
      exact ⟨Or.inl rfl, fun _ => ebReady_eb0 _⟩
  by_cases h2 : t ≤ s + 1 + L + 1 + L
  · obtain ⟨m, rfl⟩ : ∃ m, t = s + 1 + L + 1 + m := ⟨t - (s + 1 + L + 1), by omega⟩
    obtain ⟨_, hl0, hnl⟩ := st2 m (by omega)
    by_cases hi : i = c.i0
    · rw [hi, hl0]
      refine ⟨Or.inr ⟨1, (c.xs parOf kidsOf m).2, m, L, by omega, (hD m).trans (by omega),
        by omega, by omega, rfl⟩, fun _ => ?_⟩
      rw [ebReady_eb1]
      exact ite_eq_right (by omega)
    · by_cases hv : ∃ m' < m, (c.xs parOf kidsOf m').1 = c.h0 i
      · rw [(hnl i hi).2.2 rfl hv]
        refine ⟨Or.inr ⟨3, L + 1 - m, 0, 0, by omega, by omega, by omega, by omega, rfl⟩,
          fun _ => ?_⟩
        rw [ebReady_eb1]
        exact ite_eq_right (by omega)
      · rw [(hnl i hi).2.1 (Or.inr fun m' hm' he => hv ⟨m', hm', he⟩)]
        exact ⟨Or.inl rfl, fun _ => ebReady_eb0 _⟩
  · obtain ⟨j, rfl⟩ : ∃ j, t = s + 1 + L + 1 + L + 1 + j :=
      ⟨t - (s + 1 + L + 1 + L + 1), by omega⟩
    obtain ⟨_, g2, g3⟩ := fin j
    refine ⟨?_, fun h => absurd h (by omega)⟩
    by_cases hi : i = c.i0
    · rw [hi, g2]
      exact Or.inr ⟨2, 0, 0, 0, by omega, by omega, by omega, by omega, rfl⟩
    · rw [g3 i hi]
      exact Or.inr ⟨3, 0, 0, 0, by omega, by omega, by omega, by omega, rfl⟩

/-! ## Register sizes -/

theorem eb_pair_lt {a b B : ℕ} (ha : a < 2 ^ B) (hb : b < 2 ^ B) : Nat.pair a b < 2 ^ (2 * B) := by
  have h2 : 2 ^ (2 * B) = 2 ^ B * 2 ^ B := by rw [two_mul, pow_add]
  rw [h2]
  unfold Nat.pair
  split_ifs with h
  · have := Nat.mul_le_mul (Nat.succ_le_of_lt hb) (Nat.succ_le_of_lt hb)
    nlinarith
  · have := Nat.mul_le_mul (Nat.succ_le_of_lt ha) (Nat.succ_le_of_lt ha)
    nlinarith

theorem eb1_size {D : ℕ} (l : TMem 1 D) (tg x y z B : ℕ) (hl : l.reg < 2 ^ B)
    (ht : tg < 2 ^ B) (hx : x < 2 ^ B) (hy : y < 2 ^ B) (hz : z < 2 ^ B) :
    Nat.size (eb1 l tg x y z).reg ≤ 16 * B + 1 := by
  have h1 := eb_pair_lt hy hz
  have hx2 : x < 2 ^ (2 * B) := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2 := eb_pair_lt hx2 h1
  have ht2 : tg < 2 ^ (2 * (2 * B)) :=
    lt_of_lt_of_le ht (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h3 := eb_pair_lt ht2 h2
  have hl2 : l.reg < 2 ^ (2 * (2 * (2 * B))) :=
    lt_of_lt_of_le hl (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h4 := eb_pair_lt hl2 h3
  apply Nat.size_le.2
  show 2 * Nat.pair l.reg (Nat.pair tg (Nat.pair x (Nat.pair y z))) + 1 < 2 ^ (16 * B + 1)
  rw [pow_succ, show 16 * B = 2 * (2 * (2 * (2 * B))) by ring]
  omega

theorem eb0_size {D : ℕ} (l : TMem 1 D) (S : ℕ) (hl : Nat.size l.reg ≤ S) :
    Nat.size (eb0 l).reg ≤ S + 1 := by
  have := Nat.size_le.1 hl
  apply Nat.size_le.2
  show 2 * l.reg < 2 ^ (S + 1)
  rw [pow_succ]
  omega

/-! ## The whole run -/

theorem eb_main {rule : TRule 1} {parOf : ∀ D, TMem 1 D → Option (Fin D)}
    {kidsOf : ∀ D, TMem 1 D → Finset (Fin D)} {done : ∀ D, TMem 1 D → Bool} {C : ℕ}
    (h : TreeDoneCert rule parOf kidsOf done C) (w : GraphAgentInstance) (k : ℕ)
    (R : PhaseRun (ebRule rule parOf kidsOf done) w k) (hn : 2 ≤ w.n)
    (hzero : ∀ i, R.lt 0 i = phaseLight w.D 0 (some (R.lab i))) :
    Bounded R (16 * C + 100) ∧
      ∃ r ≤ (16 * C + 100) * (w.n * Nat.log2 w.n ^ 2) + (16 * C + 100),
        Function.Bijective (R.pos r) ∧ (∀ t < r, ∀ i, ebReady w.D (R.lt t i) = none) ∧
        (∀ i, ebReady w.D (R.lt r i) = some 0) := by
  obtain ⟨P, hP0, hPl, hPlab⟩ : ∃ P : PhaseRun rule w k, P.pos 0 = R.pos 0 ∧
      (∀ i, P.lt 0 i = phaseLight w.D 0 (some (R.lab i))) ∧ P.lab = R.lab :=
    ⟨ebStart R rule, rfl, fun _ => rfl, rfl⟩
  obtain ⟨bd, s, hs, i0, hbij, ⟨depth, hdepth⟩, hroot, hkids, hfix, hbefore, hdone, hdoneO⟩ :=
    h w k P hn (fun i => by rw [hPl, hPlab])
  have hsim := eb_sim R P hP0.symm (fun i => by rw [hzero, hPl]; rfl) s hbefore
  obtain ⟨c, hc1, hc2, hc3⟩ : ∃ c : EbCtx rule done w k, c.h0 = P.pos s ∧ c.L0 = P.lt s ∧
      c.i0 = i0 :=
    ⟨⟨P.pos s, hbij, P.lt s, i0, hfix, hdoneO⟩, rfl, rfl, rfl⟩
  rw [← hc1, ← hc2] at hdepth hkids
  rw [← hc2, ← hc3] at hroot hdone
  have hT := eb_tree c parOf kidsOf depth hdepth hroot hkids
  obtain ⟨L, b, hL2, hit, hbk, hmv, hvis⟩ := eb_tour hT
  have hroot' : c.par parOf (c.h0 c.i0) = none := by
    show parOf w.D (c.L0 (c.inv (c.h0 c.i0))) = none
    rw [c.inv_h0]
    exact (hroot c.i0).2 rfl
  have hvis' : ∀ i, i ≠ c.i0 → ∃ m < L, (c.xs parOf kidsOf m).1 = c.h0 i := by
    intro i hi
    obtain ⟨m, hm, he⟩ := hvis (c.h0 i)
    refine ⟨m, lt_of_le_of_ne hm ?_, he⟩
    intro hmL
    rw [hmL, hit] at he
    exact hi (c.hb.1 he).symm
  have hs0 : ∀ i, R.pos s i = c.h0 i := fun i => by rw [(hsim s le_rfl).1, hc1]
  have hsl : ∀ i, R.lt s i = eb0 (c.L0 i) := fun i => by rw [(hsim s le_rfl).2, hc2]
  obtain ⟨st1, st2, fin⟩ := eb_stages c R s L b hs0 hsl hdone hit hbk hroot' hmv hvis'
  have haft := eb_after c R s L st1 st2 fin (eb_xs_le c parOf kidsOf)
  -- numeric facts
  have hkn := R.hkn
  have hnlt : w.n < 2 ^ (Nat.log2 w.n + 1) := Nat.lt_log2_self
  have hlog1 : 1 ≤ Nat.log2 w.n := by
    by_contra hc
    have h0 : Nat.log2 w.n = 0 := by omega
    rw [h0] at hnlt
    norm_num at hnlt
    omega
  have hD1 : 1 ≤ w.D := by
    have hk2 : 2 ≤ k := by omega
    obtain ⟨i, hi⟩ : ∃ i : Fin k, i ≠ c.i0 := by
      by_cases h0 : c.i0 = ⟨0, by omega⟩
      · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
        rw [h0] at h
        have := congrArg Fin.val h
        simp at this
      · exact ⟨⟨0, by omega⟩, fun h => h0 h.symm⟩
    cases hq : parOf w.D (c.L0 i) with
    | none => exact absurd ((hroot i).1 hq) hi
    | some q => exact Nat.lt_of_le_of_lt (Nat.zero_le _) q.isLt
  have hpowS : ∀ i, (c.L0 i).reg < 2 ^ (C * (w.D * Nat.log2 w.n) + C) := by
    intro i
    rw [hc2]
    exact Nat.size_le.1 (bd s i)
  have hBig : ∀ v ≤ w.D + L + 3,
      v < 2 ^ (C * (w.D * Nat.log2 w.n) + C + w.D + Nat.log2 w.n + 4) := by
    intro v hv
    have a1 : w.D < 2 ^ w.D := Nat.lt_two_pow_self
    have a2 : 2 ^ w.D ≤ 2 ^ (w.D + Nat.log2 w.n + 2) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have a3 : 2 ^ (Nat.log2 w.n + 1) ≤ 2 ^ (w.D + Nat.log2 w.n + 2) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have a4 : 2 ^ (w.D + Nat.log2 w.n + 2) * 4 ≤
        2 ^ (C * (w.D * Nat.log2 w.n) + C + w.D + Nat.log2 w.n + 4) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have e1 : (16 * C + 100) * (w.D * Nat.log2 w.n) =
      16 * (C * (w.D * Nat.log2 w.n)) + 100 * (w.D * Nat.log2 w.n) := by ring
  have f1 : w.D * 1 ≤ w.D * Nat.log2 w.n := Nat.mul_le_mul (le_refl _) hlog1
  have f2 : 1 * Nat.log2 w.n ≤ w.D * Nat.log2 w.n := Nat.mul_le_mul hD1 (le_refl _)
  have hS1 : ∀ x : ℕ, x ≤ C * (w.D * Nat.log2 w.n) + C + 1 →
      x ≤ (16 * C + 100) * (w.D * Nat.log2 w.n) + (16 * C + 100) := by
    intro x hx
    omega
  have hS2 : 16 * (C * (w.D * Nat.log2 w.n) + C + w.D + Nat.log2 w.n + 4) + 1 ≤
      (16 * C + 100) * (w.D * Nat.log2 w.n) + (16 * C + 100) := by
    omega
  refine ⟨fun t i => ?_, s + 1 + L + 1 + L + 1, ?_, ?_, ?_, ?_⟩
  · by_cases hts : t ≤ s
    · rw [(hsim t hts).2]
      exact hS1 _ (eb0_size _ _ (bd t i))
    · rcases (haft t (by omega) i).1 with hh | ⟨τ, x, y, z, hτ, hx, hy, hz, hh⟩
      · rw [hh]
        exact hS1 _ (eb0_size _ _ (by rw [hc2]; exact bd s i))
      · rw [hh]
        refine le_trans (eb1_size _ τ x y z _ ?_ ?_ ?_ ?_ ?_) hS2
        · exact lt_of_lt_of_le (hpowS i) (Nat.pow_le_pow_right (by norm_num) (by omega))
        · exact hBig τ (by omega)
        · exact hBig x (by omega)
        · exact hBig y (by omega)
        · exact hBig z (by omega)
  · have hl2 : 1 ≤ Nat.log2 w.n ^ 2 := Nat.one_le_pow _ _ hlog1
    have hX : w.n * 1 ≤ w.n * Nat.log2 w.n ^ 2 := Nat.mul_le_mul (le_refl _) hl2
    have e2 : (16 * C + 100) * (w.n * Nat.log2 w.n ^ 2) =
        16 * (C * (w.n * Nat.log2 w.n ^ 2)) + 100 * (w.n * Nat.log2 w.n ^ 2) := by ring
    omega
  · have hpr : R.pos (s + 1 + L + 1 + L + 1) = c.h0 := funext fun i => (fin 0).1 i
    rw [hpr]
    exact c.hb
  · intro t ht i
    by_cases hts : t ≤ s
    · rw [(hsim t hts).2]
      exact ebReady_eb0 _
    · exact (haft t (by omega) i).2 ht
  · intro i
    have g2 : R.lt (s + 1 + L + 1 + L + 1) c.i0 = eb1 (c.L0 c.i0) 2 0 0 0 := (fin 0).2.1
    by_cases hi : i = c.i0
    · rw [hi, g2, ebReady_eb1]
      exact ite_eq_left (Or.inl rfl)
    · have g3 : R.lt (s + 1 + L + 1 + L + 1) i = eb1 (c.L0 i) 3 0 0 0 := (fin 0).2.2 i hi
      rw [g3, ebReady_eb1]
      exact ite_eq_left (Or.inr ⟨rfl, rfl⟩)

/-- From leader-detected dispersion with a stored tree, a common first-ready round. -/
theorem detect_of_treeDone {rule : TRule 1} {parOf : ∀ D, TMem 1 D → Option (Fin D)}
    {kidsOf : ∀ D, TMem 1 D → Finset (Fin D)} {done : ∀ D, TMem 1 D → Bool} {C : ℕ}
    (h : TreeDoneCert rule parOf kidsOf done C) :
    ∃ (rule' : TRule 1) (ready : ∀ D, TMem 1 D → Option ℕ) (C' : ℕ),
      ∀ (w : GraphAgentInstance) (k : ℕ) (R : PhaseRun rule' w k), 2 ≤ w.n →
        (∀ i, R.lt 0 i = phaseLight w.D 0 (some (R.lab i))) →
        Bounded R C' ∧
        ∃ r ≤ C' * (w.n * Nat.log2 w.n ^ 2) + C',
          Function.Bijective (R.pos r) ∧
          (∀ t < r, ∀ i, ready w.D (R.lt t i) = none) ∧
          (∀ i, ready w.D (R.lt r i) = some 0) := by
  exact ⟨ebRule rule parOf kidsOf done, ebReady, 16 * C + 100,
    fun w k R hn hzero => eb_main h w k R hn hzero⟩

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleDisperseBroadcast
