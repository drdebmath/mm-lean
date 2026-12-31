module

public import MobilityMatters.Survey.ConsensusAmoebots.BinaryQtbc
public import MobilityMatters.Survey.ConsensusAmoebots.BinaryColours
public import MobilityMatters.Formalization.Bound.ConsensusAmoebots.Binary

@[expose] public section

/-!
# Binary consensus by silent particles: three colours suffice

Hub task 7366.  Source: [DiLuna2026Consensus] (`DiLuna2026Consensus.pdf`), Claim 8 and Corollary 9
(p. 10); Definitions 1 (p. 5), 3 and 4 (p. 6), 5 and 6 (p. 7); Algorithm 1 = LE (p. 11); Theorem 10
(p. 13).  Model: `model_binary` of `ConsensusModel.lean`, unchanged: FCOM (a particle does not see its own
colour), any fixed frames, back-contraction, Look and Move separate, so decisions can be stale.

**The row `lb_DiLuna2026Consensus_binary_0` is false at its model.**  One algorithm with three colours
(`tri`) solves binary consensus, quiescently terminating, on every admitted instance.

| Source | Lean name | Status |
|---|---|---|
| Claim 8 and Corollary 9, binary: no algorithm with three colours solves every instance; row `lb_DiLuna2026Consensus_binary_0` | `binaryThreeColours_refutes`, `binaryThreeColours_row_false` | REFUTED at `model_binary` (the negation is PROVED, no hypothesis) |
| A three-colour algorithm (not in the source) | `BinaryThreeColours.tri` | DEFINED |
| It solves every admitted instance, `n >= 2` | `BinaryThreeColours.tri_solves` | PROVED; hypothesis: `CAdmits w` (Def. 1: at least two particles, contracted, connected, no hole) |
| The same under the condition `EndsInitial` of `BinaryColours.lean`, `n >= 3` | `BinaryThreeColours.tri_endsInitial`, `BinaryThreeColours.tri_positions` | PROVED; hypotheses: `CAdmits w`, `3 <= w.n` |
| Claim 8 without back-contraction (`tri` uses it, as Corollary 9 allows) | none | NOT STATED |
| Claim 8 and Corollary 9, majority | none | NOT STATED |
| Time of the algorithm | none | NOT STATED (only that every fair run decides) |

The row is not proved and cannot be.  The bound of four colours survives where
`four_colours_of_endsInitial` (`BinaryColours.lean`) puts it: on **two** particles, for algorithms that
end in an initial configuration.  From three particles on, `tri` ends with the shape it started from, so
that condition does not save the bound there.

## Why the argument of the source fails

Claim 8 takes for granted that the two outcomes need two colours besides `c0` and `c1`.  Here `c1` is
also the final colour for the value 1, and only the value 0 has a new colour, 2.  What the fourth colour
would tell is read from the shapes instead: an *expanded* particle of colour 2 has been eroded by the
leader election, a *contracted* one has decided, and a leaf is recognised in the 2-hop view.

## The algorithm, at least three particles in sight

1. A particle with a neighbour of colour 1 takes 1, if each such neighbour is *settled*: a leaf, or with a
   further neighbour of colour 1.  Otherwise it waits.
2. A particle that is no leaf and has no neighbour of colour 1 gives up its own 1 for 0.  It does not see
   its colour, so it does this at each activation.  A mixed start may decide either value.
3. So a 1 beside another 1, or on a leaf, is permanent and spreads (`spread_done`), and every other 1
   vanishes (`no_lone`).
4. With no 1 in sight: the leader election LE (`lesc` of the library) on the particles that do not
   have colour 2.  An eroded particle takes 2 and expands toward a neighbour that is no leaf; a leaf takes
   2 without moving, while it has an expanded neighbour.  For this a contracted particle beside a leaf
   without colour 2 takes 0, expands toward that leaf, and contracts back later.  The leader takes 2 contracted, which is the decision 0, and it spreads.

With one other particle in sight the rule is `BinaryColours.pairAlgo` of hub task 6800, which separates
the two particles.

## Proof

* `chosen_dec`: the rule on the view is the relation `Dec` on the configuration.
* `invD`, `perm_mono`: permanent particles of colour 1 stay so, although decisions are stale.
* A permanent 1 at the start: `no_commit`, nobody decides 0; `spread_done`, all declare 1.
* None at the start: `no_perm`, none appears; `decides`, the leader election ends in a decision
  (connectedness under stale decisions is `Qtbc.stale_connected`); `PI`, the invariant from then on;
  `none_done`, all declare 0.
* `quiet_perm`, `quiet_none`: a particle that has declared, and its neighbours, never change again.
* `up_run`, `solves_two`: on two particles the run is the one of `pairAlgo` with renamed colours.

`BinaryQtbc.lean` is imported for its general lemmas (names `Qtbc.*`), not for its algorithm or rows.

## Search before the proof

The same rule table was checked by a program, with every admissible choice of direction in place of the
frames: all interleavings on all hole-free shapes and colourings for `n = 3, 4, 5`, and random runs for
`n = 6..15`; no failure.  No other table was searched, and nothing here depends on the search.
-/

namespace MobilityMatters.Survey.ConsensusAmoebots

open MobilityMatters MobilityMatters.Matter Formalization
open MobilityMatters.Assemble.Matter MobilityMatters.Assemble.Matter.Silbot
open Survey.LeaderElectionAmoebots.SilbotLesc
open scoped Classical
noncomputable section

namespace BinaryThreeColours

open Qtbc (hd Nb Vis hd_inj crossing exists_nbr other occ_conn init_cont adj_ne exp_iff opp_zero
  opp_only)

/-! ## The algorithm -/

/-- The neighbour in direction `d` exists and is a leaf: the viewer is its only neighbour. -/
def leafAt {q : ℕ} (v : ColView q) (d : ZMod 6) : Prop :=
  v.near d ≠ none ∧ ∀ e, e ≠ d + 3 → v.far d e = none

/-- The viewer has at most one neighbour. -/
def ownLeaf {q : ℕ} (v : ColView q) : Prop :=
  ∀ d d', v.near d ≠ none → v.near d' ≠ none → d = d'

/-- At least three particles are in sight, the viewer included. -/
def many {q : ℕ} (v : ColView q) : Prop :=
  (∃ d d', d ≠ d' ∧ v.near d ≠ none ∧ v.near d' ≠ none) ∨
    ∃ d e, e ≠ d + 3 ∧ v.near d ≠ none ∧ v.far d e ≠ none

/-- A neighbour has colour `c1`. -/
def nearOne (v : ColView 3) : Prop := ∃ d σ, v.near d = some σ ∧ σ.colour = 1

/-- Every neighbour of colour `c1` is a leaf or has another neighbour of colour `c1`. -/
def settled (v : ColView 3) : Prop :=
  ∀ d σ, v.near d = some σ → σ.colour = 1 →
    leafAt v d ∨ ∃ e τ, e ≠ d + 3 ∧ v.far d e = some τ ∧ τ.colour = 1

/-- A neighbour that is no leaf is contracted with the third colour: it has decided for `c0`. -/
def nearCom (v : ColView 3) : Prop :=
  ∃ d σ, v.near d = some σ ∧ σ.colour = 2 ∧ σ.expanded = false ∧ ¬ leafAt v d

/-- A visible particle has colour `c1`. -/
def seesOne (v : ColView 3) : Prop := ∃ σ, Sees v σ ∧ σ.colour = 1

/-- The viewer is expanded toward a leaf. -/
def onLeaf (v : ColView 3) : Prop := ∃ d, v.toward d = true ∧ leafAt v d

/-- The neighbour in direction `d` is a leaf without the third colour. -/
def rawLeaf (v : ColView 3) (d : ZMod 6) : Prop :=
  leafAt v d ∧ ∃ σ, v.near d = some σ ∧ σ.colour ≠ 2

/-- For the leader election the particles without the third colour count as contracted. -/
def colCell : Option (Seen 3) → Silbot.Cell
  | none => .empty
  | some s => if s.colour = 2 then .expanded else .contracted

/-- The view of the leader election.  The own node counts as contracted. -/
def triLe (v : ColView 3) : Silbot.View where
  near d := colCell (v.near d)
  far d e := if e = d + 3 then .contracted else colCell (v.far d e)
  nearEdge _ := false
  farEdge _ _ := false

/-- No change. -/
def idle {α : Type} : Act 3 α := ⟨none, .stay, false⟩

/-- The rule for at least three particles. -/
def triRule (v : ColView 3) : Act 3 (ZMod 6) :=
  if nearOne v then (if settled v then take v 1 else idle)
  else if nearCom v then take v 2
  else if seesOne v then (if v.expanded = false ∧ ¬ ownLeaf v then ⟨some 0, .stay, false⟩ else idle)
  else if ownLeaf v then
    (if (∃ d σ, v.near d = some σ ∧ σ.expanded = true) ∧ ¬ locFinal (triLe v)
      then ⟨some 2, .stay, false⟩ else idle)
  else if ¬ v.expanded = false ∧ ¬ onLeaf v then idle
  else if locFinal (triLe v) then take v 2
  else if v.expanded = false then
    (if h : ∃ d, rawLeaf v d then ⟨some 0, .expand h.choose, false⟩
    else match lesc (triLe v) with
      | .stay => ⟨some 0, .stay, false⟩
      | .expand d => ⟨some 2, .expand d, false⟩)
  else if ∃ d, rawLeaf v d then idle else ⟨some 0, .back, false⟩

/-- Two colours of the pair algorithm among three. -/
def up (c : Fin 2) : Fin 3 := if c = 0 then 0 else 1
/-- The colour that the pair algorithm reads. -/
def down (c : Fin 3) : Fin 2 := if c = 0 then 0 else 1

theorem down_up : ∀ c, down (up c) = c := by decide

/-- A visible particle, as the pair algorithm reads it. -/
def downSeen (s : Seen 3) : Seen 2 := ⟨down s.colour, s.expanded, s.toward⟩

/-- The view, as the pair algorithm reads it. -/
def downView (v : ColView 3) : ColView 2 :=
  ⟨v.own.map down, v.expanded, v.toward, fun d => (v.near d).map downSeen,
    fun d e => (v.far d e).map downSeen⟩

/-- An action of the pair algorithm in three colours. -/
def upAct {α : Type} (p : Act 2 α) : Act 3 α := ⟨p.recolour.map up, p.mv, p.halt⟩

/-- **The algorithm with three colours**: `c0 = 0`, `c1 = 1`, and `2`, which stands for `c0`.  With at
most one other particle in sight it is the pair algorithm of `BinaryColours.lean`. -/
def tri : Algo where
  q := 3
  c0 := 0
  c1 := 1
  ne := by decide
  dec c := if c = 1 then .one else .zero
  rule v := if many v then triRule v else upAct (BinaryColours.pairRule (downView v))

/-! ## The rule in global terms -/

variable {w : MatterInstance}

/-- Particle `i` is contracted. -/
def Cont {n : ℕ} (s : CState (Fin n) 3) (i : Fin n) : Prop := (s.shape i).tail = none

/-- `j` has at most one neighbour. -/
def Lf (w : MatterInstance) (j : Fin w.n) : Prop := ∀ k k', Nb w j k → Nb w j k' → k = k'

def HasD (w : MatterInstance) (s : CState (Fin w.n) 3) (i : Fin w.n) : Prop :=
  ∃ j, Nb w i j ∧ s.colour j = 1

def Stl (w : MatterInstance) (s : CState (Fin w.n) 3) (i : Fin w.n) : Prop :=
  ∀ j, Nb w i j → s.colour j = 1 → Lf w j ∨ ∃ k, k ≠ i ∧ Nb w j k ∧ s.colour k = 1

/-- `j` has decided for `c0`. -/
def Com (w : MatterInstance) (s : CState (Fin w.n) 3) (j : Fin w.n) : Prop :=
  ¬ Lf w j ∧ Cont s j ∧ s.colour j = 2

def HasCom (w : MatterInstance) (s : CState (Fin w.n) 3) (i : Fin w.n) : Prop :=
  ∃ j, Nb w i j ∧ Com w s j

def SeesD (w : MatterInstance) (s : CState (Fin w.n) 3) (i : Fin w.n) : Prop :=
  ∃ j, Vis w i j ∧ s.colour j = 1

/-- `i` is expanded toward a leaf. -/
def OnLf (w : MatterInstance) (s : CState (Fin w.n) 3) (i : Fin w.n) : Prop :=
  ∃ j, Nb w i j ∧ Lf w j ∧ (s.shape i).tail = some (hd w j)

def RawLf (w : MatterInstance) (s : CState (Fin w.n) 3) (i j : Fin w.n) : Prop :=
  Nb w i j ∧ Lf w j ∧ s.colour j ≠ 2

/-- The nodes without the third colour, `i` included: what `i` takes for the contracted set. -/
def Cs (w : MatterInstance) (s : CState (Fin w.n) 3) (i : Fin w.n) : Set Node :=
  {x | ∃ j, hd w j = x ∧ (j = i ∨ s.colour j ≠ 2)}

/-- Take colour `c`, contract back, and declare iff all neighbours are done. -/
def Takes (w : MatterInstance) (s : CState (Fin w.n) 3) (i : Fin w.n) (c : Fin 3)
    (p : Act 3 Node) : Prop :=
  p.recolour = some c ∧ (p.mv = .stay ∨ p.mv = .back) ∧ (¬ Cont s i → p.mv = .back) ∧
    (p.halt = true ↔ ∀ j, Nb w i j → s.colour j = c ∧ Cont s j)

/-- What particle `i` decides on the configuration `s`. -/
inductive Dec (w : MatterInstance) (s : CState (Fin w.n) 3) (i : Fin w.n) : Act 3 Node → Prop
  | d1 {p} : HasD w s i → Stl w s i → Takes w s i 1 p → Dec w s i p
  | d0 : HasD w s i → ¬ Stl w s i → Dec w s i idle
  | com {p} : ¬ HasD w s i → HasCom w s i → Takes w s i 2 p → Dec w s i p
  | far0 : ¬ HasD w s i → ¬ HasCom w s i → SeesD w s i → Cont s i → ¬ Lf w i →
      Dec w s i ⟨some 0, .stay, false⟩
  | far1 : ¬ HasD w s i → ¬ HasCom w s i → SeesD w s i → ¬ (Cont s i ∧ ¬ Lf w i) → Dec w s i idle
  | lf1 : ¬ HasCom w s i → ¬ SeesD w s i → Lf w i → (∃ j, Nb w i j ∧ ¬ Cont s j) →
      ¬ LocFinal (Cs w s i) (hd w i) → Dec w s i ⟨some 2, .stay, false⟩
  | lf0 : ¬ HasCom w s i → ¬ SeesD w s i → Lf w i →
      ¬ ((∃ j, Nb w i j ∧ ¬ Cont s j) ∧ ¬ LocFinal (Cs w s i) (hd w i)) → Dec w s i idle
  | ero : ¬ HasCom w s i → ¬ SeesD w s i → ¬ Lf w i → ¬ Cont s i → ¬ OnLf w s i → Dec w s i idle
  | fin {p} : ¬ HasCom w s i → ¬ SeesD w s i → ¬ Lf w i → (Cont s i ∨ OnLf w s i) →
      LocFinal (Cs w s i) (hd w i) → Takes w s i 2 p → Dec w s i p
  | cert (j) : ¬ HasCom w s i → ¬ SeesD w s i → ¬ Lf w i → Cont s i →
      ¬ LocFinal (Cs w s i) (hd w i) → RawLf w s i j → Dec w s i ⟨some 0, .expand (hd w j), false⟩
  | rest : ¬ HasCom w s i → ¬ SeesD w s i → ¬ Lf w i → Cont s i →
      ¬ LocFinal (Cs w s i) (hd w i) → (∀ j, ¬ RawLf w s i j) → targets (Cs w s i) (hd w i) = ∅ →
      Dec w s i ⟨some 0, .stay, false⟩
  | le (q) : ¬ HasCom w s i → ¬ SeesD w s i → ¬ Lf w i → Cont s i → (∀ j, ¬ RawLf w s i j) →
      q ∈ targets (Cs w s i) (hd w i) → Dec w s i ⟨some 2, .expand q, false⟩
  | bk0 : ¬ HasCom w s i → ¬ SeesD w s i → ¬ Lf w i → ¬ Cont s i →
      ¬ LocFinal (Cs w s i) (hd w i) → (∃ j, RawLf w s i j) → Dec w s i idle
  | bk : ¬ HasCom w s i → ¬ SeesD w s i → ¬ Lf w i → ¬ Cont s i → OnLf w s i →
      ¬ LocFinal (Cs w s i) (hd w i) → (∀ j, ¬ RawLf w s i j) → Dec w s i ⟨some 0, .back, false⟩

/-- The particles stand where they started. -/
def Heads (w : MatterInstance) (s : CState (Fin w.n) 3) : Prop := ∀ i, (s.shape i).head = hd w i

section Bridge
variable {s : CState (Fin w.n) 3} {i : Fin w.n} {o : LocalOrientation}

theorem seenAt_spec (hH : Heads w s) {x : Node} {σ : Seen 3} (h : seenAt s i o x = some σ) :
    ∃ j, j ≠ i ∧ hd w j = x ∧ σ.colour = s.colour j ∧ (σ.expanded = false ↔ Cont s j) := by
  unfold seenAt at h
  split at h
  · next hs =>
    injection h with h
    subst h
    refine ⟨hs.choose, hs.choose_spec.1, by rw [← hH]; exact hs.choose_spec.2, rfl, ?_⟩
    simp [exp_iff, Cont]
  · cases h

theorem seenAt_ex (hw : CAdmits w) (hH : Heads w s) {j : Fin w.n} (hj : j ≠ i) :
    ∃ σ, seenAt s i o (hd w j) = some σ ∧ σ.colour = s.colour j ∧
      (σ.expanded = false ↔ Cont s j) := by
  have hs : ∃ k, k ≠ i ∧ (s.shape k).head = hd w j := ⟨j, hj, hH j⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, seenAt s i o (hd w j) = some σ := by
    unfold seenAt
    rw [dite_eq_left hs]
    exact ⟨_, rfl⟩
  obtain ⟨k, -, h2, h3, h4⟩ := seenAt_spec hH hσ
  have := hd_inj hw h2
  subst this
  exact ⟨σ, hσ, h3, h4⟩

theorem near_eq (hH : Heads w s) (d : ZMod 6) :
    (cview false s i o).near d = seenAt s i o (hd w i + dirVec (o.toGlobal d)) := by
  simp only [cview, Amp.neighbour, hH i]

theorem far_eq (hH : Heads w s) (d e : ZMod 6) :
    (cview false s i o).far d e =
      seenAt s i o (hd w i + dirVec (o.toGlobal d) + dirVec (o.toGlobal e)) := by
  simp only [cview, Amp.neighbour, hH i]

theorem near_spec (hH : Heads w s) {d : ZMod 6} {σ : Seen 3}
    (h : (cview false s i o).near d = some σ) :
    ∃ j, Nb w i j ∧ hd w j = hd w i + dirVec (o.toGlobal d) ∧ σ.colour = s.colour j ∧
      (σ.expanded = false ↔ Cont s j) := by
  rw [near_eq hH] at h
  obtain ⟨j, -, h2, h3⟩ := seenAt_spec hH h
  exact ⟨j, ⟨_, h2⟩, h2, h3⟩

theorem near_ex (hw : CAdmits w) (hH : Heads w s) (o : LocalOrientation) {j : Fin w.n}
    (h : Nb w i j) : ∃ d σ, (cview false s i o).near d = some σ ∧
      hd w j = hd w i + dirVec (o.toGlobal d) ∧ σ.colour = s.colour j ∧
      (σ.expanded = false ↔ Cont s j) := by
  obtain ⟨e, he⟩ := id h
  obtain ⟨d, rfl⟩ := vb_toGlobal_surj o e
  obtain ⟨σ, h1, h2⟩ := seenAt_ex (o := o) hw hH h.vis.1
  exact ⟨d, σ, by rw [near_eq hH, ← he]; exact h1, he, h2⟩

theorem far_spec (hH : Heads w s) {d e : ZMod 6} {σ : Seen 3} {j : Fin w.n}
    (hj : hd w j = hd w i + dirVec (o.toGlobal d)) (h : (cview false s i o).far d e = some σ) :
    ∃ k, k ≠ i ∧ Nb w j k ∧ σ.colour = s.colour k := by
  rw [far_eq hH, ← hj] at h
  obtain ⟨k, h1, h2, h3, -⟩ := seenAt_spec hH h
  exact ⟨k, h1, ⟨_, h2⟩, h3⟩

theorem far_ex (hw : CAdmits w) (hH : Heads w s) {d : ZMod 6} {j k : Fin w.n}
    (hj : hd w j = hd w i + dirVec (o.toGlobal d)) (hk : k ≠ i) (h : Nb w j k) :
    ∃ e σ, e ≠ d + 3 ∧ (cview false s i o).far d e = some σ ∧ σ.colour = s.colour k := by
  obtain ⟨e', he⟩ := id h
  obtain ⟨e, rfl⟩ := vb_toGlobal_surj o e'
  obtain ⟨σ, h1, h2, -⟩ := seenAt_ex (o := o) hw hH hk
  refine ⟨e, σ, ?_, by rw [far_eq hH, ← hj, ← he]; exact h1, h2⟩
  rintro rfl
  apply hk
  apply hd_inj hw
  rw [he, hj, add_assoc, opp_zero o.rot o.flip d, add_zero]

theorem leafAt_iff (hw : CAdmits w) (hH : Heads w s) {d : ZMod 6} {j : Fin w.n} (hij : Nb w i j)
    (hj : hd w j = hd w i + dirVec (o.toGlobal d)) :
    leafAt (cview false s i o) d ↔ Lf w j := by
  constructor
  · rintro ⟨-, h⟩
    have key : ∀ k, Nb w j k → k = i := by
      intro k hk
      by_contra hne
      obtain ⟨e, σ, h1, h2, -⟩ := far_ex (o := o) hw hH hj hne hk
      rw [h e h1] at h2; cases h2
    exact fun k k' h1 h2 => (key k h1).trans (key k' h2).symm
  · intro h
    refine ⟨?_, fun e _ => ?_⟩
    · obtain ⟨σ, h1, -⟩ := seenAt_ex (o := o) hw hH hij.vis.1
      rw [near_eq hH, ← hj, h1]; simp
    · by_contra hne
      obtain ⟨σ, hσ⟩ := Option.ne_none_iff_exists'.1 hne
      obtain ⟨k, h1, h2, -⟩ := far_spec hH hj hσ
      exact h1 (h k i h2 hij.symm)

theorem hasD_iff (hw : CAdmits w) (hH : Heads w s) :
    nearOne (cview false s i o) ↔ HasD w s i := by
  constructor
  · rintro ⟨d, σ, h1, h2⟩
    obtain ⟨j, h3, -, h4, -⟩ := near_spec hH h1
    exact ⟨j, h3, h4.symm.trans h2⟩
  · rintro ⟨j, h1, h2⟩
    obtain ⟨d, σ, h3, -, h4, -⟩ := near_ex hw hH o h1
    exact ⟨d, σ, h3, h4.trans h2⟩

theorem stl_iff (hw : CAdmits w) (hH : Heads w s) :
    settled (cview false s i o) ↔ Stl w s i := by
  constructor
  · intro h j h1 h2
    obtain ⟨d, σ, h3, h4, h5, -⟩ := near_ex hw hH o h1
    rcases h d σ h3 (h5.trans h2) with h6 | ⟨e, τ, h6, h7, h8⟩
    · exact Or.inl ((leafAt_iff hw hH h1 h4).1 h6)
    · obtain ⟨k, k1, k2, k3⟩ := far_spec hH h4 h7
      exact Or.inr ⟨k, k1, k2, k3.symm.trans h8⟩
  · intro h d σ h1 h2
    obtain ⟨j, h3, h4, h5, -⟩ := near_spec hH h1
    rcases h j h3 (h5.symm.trans h2) with h6 | ⟨k, k1, k2, k3⟩
    · exact Or.inl ((leafAt_iff hw hH h3 h4).2 h6)
    · obtain ⟨e, τ, h6, h7, h8⟩ := far_ex (o := o) hw hH h4 k1 k2
      exact Or.inr ⟨e, τ, h6, h7, h8.trans k3⟩

theorem com_iff (hw : CAdmits w) (hH : Heads w s) :
    nearCom (cview false s i o) ↔ HasCom w s i := by
  constructor
  · rintro ⟨d, σ, h1, h2, h3, h4⟩
    obtain ⟨j, h5, h6, h7, h8⟩ := near_spec hH h1
    exact ⟨j, h5, fun h => h4 ((leafAt_iff hw hH h5 h6).2 h), h8.1 h3, h7.symm.trans h2⟩
  · rintro ⟨j, h1, h2, h3, h4⟩
    obtain ⟨d, σ, h5, h6, h7, h8⟩ := near_ex hw hH o h1
    exact ⟨d, σ, h5, h7.trans h4, h8.2 h3, fun h => h2 ((leafAt_iff hw hH h1 h6).1 h)⟩

theorem sees_iff (hw : CAdmits w) (hH : Heads w s) :
    seesOne (cview false s i o) ↔ SeesD w s i := by
  constructor
  · rintro ⟨σ, h, hc⟩
    rcases h with ⟨d, h⟩ | ⟨d, e, h⟩
    · obtain ⟨j, h1, -, h2, -⟩ := near_spec hH h
      exact ⟨j, h1.vis, h2.symm.trans hc⟩
    · rw [far_eq hH] at h
      obtain ⟨j, h1, h2, h3, -⟩ := seenAt_spec hH h
      exact ⟨j, ⟨h1, Or.inr (Or.inr ⟨_, ⟨_, rfl⟩, ⟨_, h2⟩⟩)⟩, h3.symm.trans hc⟩
  · rintro ⟨j, h, hc⟩
    rcases h.2 with e | e | ⟨y, ⟨e1, rfl⟩, ⟨e2, he⟩⟩
    · exact absurd (hd_inj hw e) h.1
    · obtain ⟨d, σ, h1, -, h2, -⟩ := near_ex hw hH o e
      exact ⟨σ, Or.inl ⟨d, h1⟩, h2.trans hc⟩
    · obtain ⟨d1, rfl⟩ := vb_toGlobal_surj o e1
      obtain ⟨d2, rfl⟩ := vb_toGlobal_surj o e2
      obtain ⟨σ, h1, h2, -⟩ := seenAt_ex (o := o) hw hH h.1
      exact ⟨σ, Or.inr ⟨d1, d2, by rw [far_eq hH, ← he]; exact h1⟩, h2.trans hc⟩

theorem near_ne (hw : CAdmits w) (hH : Heads w s) {d : ZMod 6} :
    (cview false s i o).near d ≠ none ↔ ∃ j, Nb w i j ∧ hd w j = hd w i + dirVec (o.toGlobal d) := by
  constructor
  · intro h
    obtain ⟨σ, h⟩ := Option.ne_none_iff_exists'.1 h
    obtain ⟨j, h1, h2, -⟩ := near_spec hH h
    exact ⟨j, h1, h2⟩
  · rintro ⟨j, h1, h2⟩
    obtain ⟨σ, h3, -⟩ := seenAt_ex (o := o) hw hH h1.vis.1
    rw [near_eq hH, ← h2, h3]; simp

theorem ownLeaf_iff (hw : CAdmits w) (hH : Heads w s) :
    ownLeaf (cview false s i o) ↔ Lf w i := by
  constructor
  · intro h k k' h1 h2
    obtain ⟨d, σ, h3, h4, -⟩ := near_ex hw hH o h1
    obtain ⟨d', σ', h3', h4', -⟩ := near_ex hw hH o h2
    have := h d d' (by rw [h3]; simp) (by rw [h3']; simp)
    subst this
    exact hd_inj hw (h4.trans h4'.symm)
  · intro h d d' h1 h2
    obtain ⟨j, k1, k2⟩ := (near_ne hw hH).1 h1
    obtain ⟨j', k1', k2'⟩ := (near_ne hw hH).1 h2
    have := h j j' k1 k1'
    subst this
    exact vb_toGlobal_injective o (vb_dirVec_inj _ _ (add_left_cancel (k2.symm.trans k2')))

theorem dir_split : ∀ g : ZMod 6, dirVec (g + 1) + dirVec (g - 1) = dirVec g := by decide

theorem onLeaf_iff (hw : CAdmits w) (hH : Heads w s) :
    onLeaf (cview false s i o) ↔ OnLf w s i := by
  have ht : ∀ d, (cview false s i o).toward d = true ↔
      (s.shape i).tail = some (hd w i + dirVec (o.toGlobal d)) := by
    intro d
    simp only [cview, towardOf, decide_eq_true_eq, hH i]
    constructor
    · rintro ⟨x, h1, rfl, -⟩; exact h1
    · intro h
      refine ⟨_, h, rfl, o.toGlobal d + 1, o.toGlobal d - 1, ?_⟩
      rw [add_assoc, dir_split]
  constructor
  · rintro ⟨d, h1, h2⟩
    obtain ⟨j, h3, h4⟩ := (near_ne hw hH).1 h2.1
    exact ⟨j, h3, (leafAt_iff hw hH h3 h4).1 h2, by rw [h4]; exact (ht d).1 h1⟩
  · rintro ⟨j, h1, h2, h3⟩
    obtain ⟨d, σ, h4, h5, -⟩ := near_ex hw hH o h1
    exact ⟨d, (ht d).2 (by rw [← h5]; exact h3), (leafAt_iff hw hH h1 h5).2 h2⟩

theorem rawLeaf_spec (hw : CAdmits w) (hH : Heads w s) {d : ZMod 6}
    (h : rawLeaf (cview false s i o) d) :
    ∃ j, RawLf w s i j ∧ hd w j = hd w i + dirVec (o.toGlobal d) := by
  obtain ⟨h1, σ, h2, h3⟩ := h
  obtain ⟨j, h4, h5, h6, -⟩ := near_spec hH h2
  exact ⟨j, ⟨h4, (leafAt_iff hw hH h4 h5).1 h1, by rw [← h6]; exact h3⟩, h5⟩

theorem rawLeaf_iff (hw : CAdmits w) (hH : Heads w s) :
    (∃ d, rawLeaf (cview false s i o) d) ↔ ∃ j, RawLf w s i j := by
  constructor
  · rintro ⟨d, h⟩
    obtain ⟨j, h, -⟩ := rawLeaf_spec hw hH h
    exact ⟨j, h⟩
  · rintro ⟨j, h1, h2, h3⟩
    obtain ⟨d, σ, h4, h5, h6, -⟩ := near_ex hw hH o h1
    exact ⟨d, (leafAt_iff hw hH h1 h5).2 h2, σ, h4, by rw [h6]; exact h3⟩

theorem view_expanded : (cview false s i o).expanded = false ↔ Cont s i := by
  simp [cview, exp_iff, Cont]

theorem exp_nbr_iff (hw : CAdmits w) (hH : Heads w s) :
    (∃ d σ, (cview false s i o).near d = some σ ∧ σ.expanded = true) ↔
      ∃ j, Nb w i j ∧ ¬ Cont s j := by
  constructor
  · rintro ⟨d, σ, h1, h2⟩
    obtain ⟨j, h3, -, -, h4⟩ := near_spec hH h1
    exact ⟨j, h3, fun h => by rw [h4.2 h] at h2; cases h2⟩
  · rintro ⟨j, h1, h2⟩
    obtain ⟨d, σ, h3, -, -, h4⟩ := near_ex hw hH o h1
    exact ⟨d, σ, h3, by rw [← Bool.not_eq_false]; exact fun h => h2 (h4.1 h)⟩

/-- Shapes whose contracted set is `Cs`. -/
def fake (w : MatterInstance) (s : CState (Fin w.n) 3) (i j : Fin w.n) : Silbot.Shape :=
  ⟨hd w j, if j = i ∨ s.colour j ≠ 2 then none else some (hd w j)⟩

theorem fake_set : contractedSet (fake w s i) = Cs w s i := by
  ext x
  constructor
  · rintro ⟨j, h1, h2⟩
    refine ⟨j, h1, ?_⟩
    by_contra h
    have h2' : (fake w s i j).tail = none := h2
    simp [fake, h] at h2'
  · rintro ⟨j, h1, h2⟩
    exact ⟨j, h1, show (fake w s i j).tail = none by simp only [fake]; exact ite_eq_left h2⟩

theorem fake_self : (fake w s i i).contracted :=
  show (fake w s i i).tail = none by simp [fake]

theorem cell_seenAt (hw : CAdmits w) (hH : Heads w s) {x : Node} (hx : x ≠ hd w i) :
    colCell (seenAt s i o x) = .contracted ↔ x ∈ Cs w s i := by
  constructor
  · intro h
    cases hs : seenAt s i o x with
    | none => rw [hs] at h; cases h
    | some σ =>
      obtain ⟨j, -, h3, h4, -⟩ := seenAt_spec hH hs
      refine ⟨j, h3, Or.inr fun h2 => ?_⟩
      rw [hs, colCell, ite_eq_left (h4.trans h2)] at h
      cases h
  · rintro ⟨j, rfl, h⟩
    have hj : j ≠ i := fun e => hx (by rw [e])
    obtain ⟨σ, h3, h4, -⟩ := seenAt_ex (o := o) hw hH hj
    rw [h3, colCell, ite_eq_right (by rw [h4]; exact h.resolve_left hj)]

theorem le_near (hw : CAdmits w) (hH : Heads w s) (d : ZMod 6) :
    (triLe (cview false s i o)).near d = .contracted ↔
      (Silbot.look Silbot.leaderReading.sensing (fake w s i) i o).near d = .contracted := by
  rw [vb_near, fake_set]
  change colCell ((cview false s i o).near d) = .contracted ↔ _
  rw [near_eq hH, cell_seenAt hw hH (adj_ne _ _)]
  rfl

theorem le_far (hw : CAdmits w) (hH : Heads w s) (d e : ZMod 6) :
    (triLe (cview false s i o)).far d e = .contracted ↔
      (Silbot.look Silbot.leaderReading.sensing (fake w s i) i o).far d e = .contracted := by
  rw [vb_far, fake_set]
  change _ ↔ hd w i + _ + _ ∈ _
  simp only [triLe]
  by_cases he : e = d + 3
  · subst he
    have h0 := opp_zero o.rot o.flip d
    rw [ite_eq_left rfl, add_assoc, h0, add_zero]
    simp only [true_iff]
    exact ⟨i, rfl, Or.inl rfl⟩
  · rw [ite_eq_right he, far_eq hH, cell_seenAt hw hH]
    intro h
    rw [add_assoc] at h
    exact he (opp_only o.rot o.flip d e (add_eq_left.1 h))

theorem le_locFinal (hw : CAdmits w) (hH : Heads w s) :
    locFinal (triLe (cview false s i o)) ↔ LocFinal (Cs w s i) (hd w i) := by
  have h := vb_locFinal_iff (fake w s i) i o fake_self
  rw [fake_set] at h
  change _ ↔ LocFinal (Cs w s i) (hd w i) at h
  rw [← h]
  have : localContracted (triLe (cview false s i o)) =
      localContracted (Silbot.look Silbot.leaderReading.sensing (fake w s i) i o) := by
    ext x
    simp only [vb_mem_localContracted, le_near hw hH, le_far hw hH]
  unfold locFinal
  rw [this]

theorem le_decision (hw : CAdmits w) (hH : Heads w s) :
    (lesc (triLe (cview false s i o)) = .stay ↔ targets (Cs w s i) (hd w i) = ∅) ∧
      ∀ d, lesc (triLe (cview false s i o)) = .expand d →
        hd w i + dirVec (o.toGlobal d) ∈ targets (Cs w s i) (hd w i) := by
  refine vb_decision_core _ _ _ o ⟨i, rfl, Or.inl rfl⟩ (le_locFinal hw hH) ?_ ?_
  · have h := vb_T_eq (fake w s i) i o
    rw [fake_set] at h
    change vbT _ (hd w i) = _ at h
    rw [h]
    congr 1
    ext d
    simp only [n1, Finset.mem_filter, Finset.mem_univ, true_and, le_near hw hH]
  · intro d
    have h := vb_degAt_eq (fake w s i) i o d
    rw [fake_set] at h
    change _ = deg _ (hd w i + _) at h
    rw [← h]
    unfold degAt
    congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, le_far hw hH]

theorem done_iff (hw : CAdmits w) (hH : Heads w s) (c : Fin 3) :
    nbrsDone (cview false s i o) c ↔ ∀ j, Nb w i j → s.colour j = c ∧ Cont s j := by
  constructor
  · intro h j hj
    obtain ⟨d, σ, h1, -, h2, h3⟩ := near_ex hw hH o hj
    obtain ⟨h4, h5⟩ := h d σ h1
    exact ⟨h2.symm.trans h4, h3.1 h5⟩
  · intro h d σ h1
    obtain ⟨j, h2, -, h3, h4⟩ := near_spec hH h1
    exact ⟨h3.trans (h j h2).1, h4.2 (h j h2).2⟩

theorem take_takes (hw : CAdmits w) (hH : Heads w s) (c : Fin 3) :
    Takes w s i c ⟨(take (cview false s i o) c).recolour,
      resolveMv (s.shape i) o (take (cview false s i o) c).mv,
      (take (cview false s i o) c).halt⟩ := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp only [take]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro h
    have : (cview false s i o).expanded = true := by
      rw [← Bool.not_eq_false, view_expanded]
      exact h
    simp only [take, this, ite_true, resolveMv]
  · simp only [take, decide_eq_true_eq]
    exact done_iff hw hH c

/-- With at least three particles every view shows two others. -/
theorem many_of (hw : CAdmits w) (hn : 3 ≤ w.n) (hH : Heads w s) : many (cview false s i o) := by
  obtain ⟨j, hj⟩ := exists_nbr hw i
  obtain ⟨d, σ, h1, h2, -⟩ := near_ex hw hH o hj
  obtain ⟨k, hk⟩ : ∃ k : Fin w.n, ¬ (k = i ∨ k = j) := by
    by_contra h
    push Not at h
    have h1 : (Finset.univ : Finset (Fin w.n)) ⊆ {i, j} := fun k _ => by
      simpa using h k
    have h2 := (Finset.card_le_card h1).trans Finset.card_le_two
    rw [Finset.card_univ, Fintype.card_fin] at h2
    omega
  obtain ⟨a, b, ha, hb, hab⟩ := crossing hw (P := fun k => k = i ∨ k = j) (Or.inl rfl) hk
  push Not at hb
  rcases ha with rfl | rfl
  · obtain ⟨d', σ', h1', h2', -⟩ := near_ex hw hH o hab
    refine Or.inl ⟨d, d', ?_, by rw [h1]; simp, by rw [h1']; simp⟩
    rintro rfl
    exact hb.2 (hd_inj hw (h2'.trans h2.symm))
  · obtain ⟨e, τ, h3, h4, -⟩ := far_ex (o := o) hw hH h2 hb.1 hab
    exact Or.inr ⟨d, e, h3, by rw [h1]; simp, by rw [h4]; simp⟩

theorem SeesD.of_hasD (h : HasD w s i) : SeesD w s i := by
  obtain ⟨j, h1, h2⟩ := h
  exact ⟨j, h1.vis, h2⟩

/-- **The rule in global terms.** -/
theorem chosen_dec (hw : CAdmits w) (hn : 3 ≤ w.n) (hH : Heads w s)
    (O : Fin w.n → LocalOrientation) : Dec w s i (chosen tri false O s i) := by
  have hm : tri.rule (cview false s i (O i)) = triRule (cview false s i (O i)) :=
    ite_eq_left (many_of hw hn hH)
  unfold chosen
  rw [hm]
  unfold triRule
  by_cases cD : HasD w s i
  · rw [ite_eq_left ((hasD_iff hw hH).2 cD)]
    by_cases cS : Stl w s i
    · rw [ite_eq_left ((stl_iff hw hH).2 cS)]
      exact .d1 cD cS (take_takes hw hH 1)
    · rw [ite_eq_right (fun h => cS ((stl_iff hw hH).1 h))]
      exact .d0 cD cS
  rw [ite_eq_right (fun h => cD ((hasD_iff hw hH).1 h))]
  by_cases cC : HasCom w s i
  · rw [ite_eq_left ((com_iff hw hH).2 cC)]
    exact .com cD cC (take_takes hw hH 2)
  rw [ite_eq_right (fun h => cC ((com_iff hw hH).1 h))]
  by_cases cF : SeesD w s i
  · rw [ite_eq_left ((sees_iff hw hH).2 cF)]
    have e1 := and_congr (view_expanded (s := s) (i := i) (o := O i))
      (not_congr (ownLeaf_iff (s := s) (i := i) (o := O i) hw hH))
    by_cases cE : Cont s i ∧ ¬ Lf w i
    · rw [ite_eq_left (e1.2 cE)]; exact .far0 cD cC cF cE.1 cE.2
    · rw [ite_eq_right (fun h => cE (e1.1 h))]; exact .far1 cD cC cF cE
  rw [ite_eq_right (fun h => cF ((sees_iff hw hH).1 h))]
  have eN := le_locFinal (s := s) (i := i) (o := O i) hw hH
  have eK := view_expanded (s := s) (i := i) (o := O i)
  have eR := rawLeaf_iff (s := s) (i := i) (o := O i) hw hH
  by_cases cL : Lf w i
  · rw [ite_eq_left ((ownLeaf_iff hw hH).2 cL)]
    have e1 := and_congr (exp_nbr_iff (s := s) (i := i) (o := O i) hw hH) (not_congr eN)
    by_cases cE : (∃ j, Nb w i j ∧ ¬ Cont s j) ∧ ¬ LocFinal (Cs w s i) (hd w i)
    · rw [ite_eq_left (e1.2 cE)]; exact .lf1 cC cF cL cE.1 cE.2
    · rw [ite_eq_right (fun h => cE (e1.1 h))]; exact .lf0 cC cF cL cE
  rw [ite_eq_right (fun h => cL ((ownLeaf_iff hw hH).1 h))]
  have e2 := and_congr (not_congr eK) (not_congr (onLeaf_iff (s := s) (i := i) (o := O i) hw hH))
  by_cases cE : ¬ Cont s i ∧ ¬ OnLf w s i
  · rw [ite_eq_left (e2.2 cE)]; exact .ero cC cF cL cE.1 cE.2
  rw [ite_eq_right (fun h => cE (e2.1 h))]
  have cE' : Cont s i ∨ OnLf w s i := by tauto
  by_cases cN : LocFinal (Cs w s i) (hd w i)
  · rw [ite_eq_left (eN.2 cN)]; exact .fin cC cF cL cE' cN (take_takes hw hH 2)
  rw [ite_eq_right (fun h => cN (eN.1 h))]
  by_cases cK : Cont s i
  · rw [ite_eq_left (eK.2 cK)]
    by_cases cR : ∃ d, rawLeaf (cview false s i (O i)) d
    · rw [dite_eq_left cR]
      obtain ⟨j, h1, h2⟩ := rawLeaf_spec hw hH cR.choose_spec
      have e : resolveMv (s.shape i) (O i) (.expand cR.choose) = .expand (hd w j) := by
        simp only [resolveMv, Amp.neighbour, hH i, h2]
      dsimp only
      rw [e]
      exact .cert j cC cF cL cK cN h1
    · rw [dite_eq_right cR]
      have hR : ∀ j, ¬ RawLf w s i j := fun j hj => cR (eR.2 ⟨j, hj⟩)
      obtain ⟨k1, k2⟩ := le_decision (s := s) (i := i) (o := O i) hw hH
      cases hl : lesc (triLe (cview false s i (O i))) with
      | stay => exact .rest cC cF cL cK cN hR (k1.1 hl)
      | expand d =>
        have := k2 d hl
        simp only [resolveMv, Amp.neighbour, hH i]
        exact .le _ cC cF cL cK hR this
  · rw [ite_eq_right (fun h => cK (eK.1 h))]
    by_cases cR : ∃ j, RawLf w s i j
    · rw [ite_eq_left (eR.2 cR)]; exact .bk0 cC cF cL cK cN cR
    · rw [ite_eq_right (fun h => cR (eR.1 h))]
      exact .bk cC cF cL cK (cE'.resolve_left cK) cN fun j hj => cR ⟨j, hj⟩

end Bridge

/-! ## One event -/

/-- The movement part of taking a final colour. -/
def Hm (s : CState (Fin w.n) 3) (i : Fin w.n) (p : Act 3 Node) : Prop :=
  (p.mv = .stay ∧ Cont s i) ∨ p.mv = .back

/-- The kinds of decisions; only the particle's own shape matters. -/
inductive Kd (w : MatterInstance) (s : CState (Fin w.n) 3) (i : Fin w.n) (p : Act 3 Node) : Prop
  | idle : p = idle → Kd w s i p
  | one : p.recolour = some 1 → Hm s i p → Kd w s i p
  | com : p.recolour = some 2 → Hm s i p → Kd w s i p
  | leaf : Lf w i → p = ⟨some 2, .stay, false⟩ → Kd w s i p
  | stay0 : ¬ Lf w i → Cont s i → p = ⟨some 0, .stay, false⟩ → Kd w s i p
  | back0 : ¬ Lf w i → p = ⟨some 0, .back, false⟩ → Kd w s i p
  | cert (j) : ¬ Lf w i → Cont s i → Nb w i j → Lf w j → p = ⟨some 0, .expand (hd w j), false⟩ →
      Kd w s i p
  | ero (j) : ¬ Lf w i → Cont s i → Nb w i j → ¬ Lf w j → p = ⟨some 2, .expand (hd w j), false⟩ →
      Kd w s i p

theorem Kd.congr {s s' : CState (Fin w.n) 3} {i : Fin w.n} {p : Act 3 Node} (h : Kd w s i p)
    (e : s'.shape i = s.shape i) : Kd w s' i p := by
  have hc : Cont s' i ↔ Cont s i := by unfold Cont; rw [e]
  cases h with
  | idle h => exact .idle h
  | one h h' => exact .one h (h'.imp (fun h => ⟨h.1, hc.2 h.2⟩) id)
  | com h h' => exact .com h (h'.imp (fun h => ⟨h.1, hc.2 h.2⟩) id)
  | leaf h h' => exact .leaf h h'
  | stay0 h h' h2 => exact .stay0 h (hc.2 h') h2
  | back0 h h' => exact .back0 h h'
  | cert j h h1 h2 h3 h4 => exact .cert j h (hc.2 h1) h2 h3 h4
  | ero j h h1 h2 h3 h4 => exact .ero j h (hc.2 h1) h2 h3 h4

theorem Takes.hm {s : CState (Fin w.n) 3} {i : Fin w.n} {p : Act 3 Node} {c : Fin 3}
    (h : Takes w s i c p) : Hm s i p := by
  by_cases hc : Cont s i
  · exact h.2.1.imp (fun h => ⟨h, hc⟩) id
  · exact Or.inr (h.2.2.1 hc)

theorem Dec.kd {s : CState (Fin w.n) 3} {i : Fin w.n} {p : Act 3 Node} (h : Dec w s i p) :
    Kd w s i p := by
  cases h with
  | d1 _ _ h => exact .one h.1 h.hm
  | d0 => exact .idle rfl
  | com _ _ h => exact .com h.1 h.hm
  | far0 _ _ _ h1 h2 => exact .stay0 h2 h1 rfl
  | far1 => exact .idle rfl
  | lf1 _ _ h => exact .leaf h rfl
  | lf0 => exact .idle rfl
  | ero => exact .idle rfl
  | fin _ _ _ _ _ h => exact .com h.1 h.hm
  | cert j _ _ h1 h2 _ h3 => exact .cert j h1 h2 h3.1 h3.2.1 rfl
  | rest _ _ h1 h2 => exact .stay0 h1 h2 rfl
  | le q _ _ h1 h2 h3 h4 =>
    obtain ⟨⟨j, h5, h6⟩, h7⟩ := sf_target_mem h4
    subst h5
    have hj : j ≠ i := by rintro rfl; exact h7.ne rfl
    exact .ero j h1 h2 h7 (fun hl => h3 j ⟨h7, hl, h6.resolve_left hj⟩) rfl
  | bk0 => exact .idle rfl
  | bk _ _ h => exact .back0 h rfl

/-- The basic invariant. -/
structure Base (w : MatterInstance) (s : CState (Fin w.n) 3) : Prop where
  heads : Heads w s
  tail : ∀ i y, (s.shape i).tail = some y → ∃ j, hd w j = y ∧ Nb w i j
  lf : ∀ i, Lf w i → Cont s i
  pend : ∀ i p, s.pending i = some p → Kd w s i p

/-- The new shape after a Move that is not prevented. -/
def Sh (w : MatterInstance) (s : CState (Fin w.n) 3) (i : Fin w.n) (p : Act 3 Node) (x : Amp) :
    Prop :=
  (p.mv = .stay ∧ x = s.shape i) ∨ (p.mv = .back ∧ x = ⟨hd w i, none⟩) ∨
    ∃ y, p.mv = .expand y ∧ Cont s i ∧ x = ⟨hd w i, some y⟩ ∧ ¬ edgeOccupied s.shape (hd w i) y

/-- What one event does. -/
inductive Tr (w : MatterInstance) (s s' : CState (Fin w.n) 3) : Prop
  | same : s' = s → Tr w s s'
  | look (i p) : s.pending i = none → Dec w s i p → s'.shape = s.shape → s'.colour = s.colour →
      s'.done = s.done → s'.pending = Function.update s.pending i (some p) → Tr w s s'
  | void (i p) : s.pending i = some p →
      (∃ y, p.mv = .expand y ∧ edgeOccupied s.shape (hd w i) y) → s'.shape = s.shape →
      s'.colour = s.colour → s'.done = s.done → s'.pending = Function.update s.pending i none →
      Tr w s s'
  | move (i p x) : s.pending i = some p → Sh w s i p x → s'.shape = Function.update s.shape i x →
      s'.colour = Function.update s.colour i (p.recolour.getD (s.colour i)) →
      s'.done = Function.update s.done i (s.done i || p.halt) →
      s'.pending = Function.update s.pending i none → Tr w s s'

theorem next_sh {s : CState (Fin w.n) 3} (hb : Base w s) {i : Fin w.n} {p : Act 3 Node}
    (hp : s.pending i = some p) :
    (nextShape s.shape i p.mv = none ∧ ∃ y, p.mv = .expand y ∧ edgeOccupied s.shape (hd w i) y) ∨
      ∃ x, nextShape s.shape i p.mv = some x ∧ Sh w s i p x := by
  have hk := hb.pend i p hp
  have hexp : ∀ y, p.mv = .expand y → Cont s i ∧ lattice.Adj (hd w i) y := by
    intro y hy
    cases hk with
    | idle h => rw [h] at hy; cases hy
    | one _ h => rcases h with ⟨h, -⟩ | h <;> rw [h] at hy <;> cases hy
    | com _ h => rcases h with ⟨h, -⟩ | h <;> rw [h] at hy <;> cases hy
    | leaf _ h => rw [h] at hy; cases hy
    | stay0 _ _ h => rw [h] at hy; cases hy
    | back0 _ h => rw [h] at hy; cases hy
    | cert j _ h1 h2 _ h => rw [h] at hy; cases hy; exact ⟨h1, h2⟩
    | ero j _ h1 h2 _ h => rw [h] at hy; cases hy; exact ⟨h1, h2⟩
  cases hm : p.mv with
  | stay =>
    right
    refine ⟨s.shape i, ?_, Or.inl ⟨hm, rfl⟩⟩
    unfold nextShape
    cases ht : (s.shape i).tail with
    | none => rfl
    | some y =>
      obtain ⟨j, hj, -⟩ := hb.tail i y ht
      have ho : occupiedAt s.shape y := ⟨j, (hb.heads j).trans hj⟩
      simp only [ho, ite_true]
  | back =>
    right
    refine ⟨⟨hd w i, none⟩, ?_, Or.inr (Or.inl ⟨hm, rfl⟩)⟩
    unfold nextShape
    have hh := hb.heads i
    cases ht : (s.shape i).tail with
    | none =>
      simp only [Option.some.injEq]
      cases hs : s.shape i with
      | mk a b => rw [hs] at ht hh; simp only at ht hh; rw [ht, hh]
    | some y => simp only [hh]
  | expand y =>
    obtain ⟨hc, ha⟩ := hexp y hm
    unfold nextShape
    have hc' : (s.shape i).tail = none := hc
    rw [hc']
    simp only [hb.heads i]
    by_cases he : edgeOccupied s.shape (hd w i) y
    · exact Or.inl ⟨by simp [he], y, rfl, he⟩
    · exact Or.inr ⟨⟨hd w i, some y⟩, by simp [he, ha], Or.inr (Or.inr ⟨y, hm, hc, rfl, he⟩)⟩

/-- An admitted run on an admitted instance of at least three particles. -/
structure Ctx (w : MatterInstance) (r : Silbot.Run (Fin w.n)) : Prop where
  hw : CAdmits w
  hn : 3 ≤ w.n
  hr : Adm binaryKind tri w r

/-- The configurations of a run. -/
abbrev St (w : MatterInstance) (r : Silbot.Run (Fin w.n)) (t : ℕ) : CState (Fin w.n) 3 :=
  crun tri false w r t

/-- The action that `i` would decide at time `t`. -/
abbrev ch (w : MatterInstance) (r : Silbot.Run (Fin w.n)) (t : ℕ) (i : Fin w.n) : Act 3 Node :=
  chosen tri false r.orient (St w r t) i

variable {r : Silbot.Run (Fin w.n)}

theorem step_look (H : Ctx w r) {t : ℕ} {i : Fin w.n} (h : r.ev t = .look i) :
    (St w r t).pending i = none ∧ St w r (t + 1) = ⟨(St w r t).shape, (St w r t).colour,
      Function.update (St w r t).pending i (some (ch w r t i)), (St w r t).done⟩ := by
  have hp : (St w r t).pending i = none := (H.hr.2.2 t i).1 h
  refine ⟨hp, ?_⟩
  change (St w r t).step tri false r.orient (r.ev t) = _
  rw [h]
  simp only [CState.step]
  split
  · rfl
  · next h => exact absurd hp h

theorem step_move {t : ℕ} {i : Fin w.n} {p : Act 3 Node}
    (h : r.ev t = .move i) (hp : (St w r t).pending i = some p) :
    (nextShape (St w r t).shape i p.mv = none → St w r (t + 1) = ⟨(St w r t).shape,
      (St w r t).colour, Function.update (St w r t).pending i none, (St w r t).done⟩) ∧
    ∀ x, nextShape (St w r t).shape i p.mv = some x → St w r (t + 1) =
      ⟨Function.update (St w r t).shape i x,
        Function.update (St w r t).colour i (p.recolour.getD ((St w r t).colour i)),
        Function.update (St w r t).pending i none,
        Function.update (St w r t).done i ((St w r t).done i || p.halt)⟩ := by
  have e : St w r (t + 1) = (St w r t).step tri false r.orient (r.ev t) := rfl
  rw [e, h]
  constructor
  · intro hx; simp only [CState.step, hp, hx]; rfl
  · intro x hx; simp only [CState.step, hp, hx]; rfl

theorem tr_of (H : Ctx w r) {t : ℕ} (hb : Base w (St w r t)) : Tr w (St w r t) (St w r (t + 1)) := by
  cases hev : r.ev t with
  | idle =>
    refine .same ?_
    change (St w r t).step tri false r.orient (r.ev t) = _
    rw [hev]; rfl
  | look i =>
    obtain ⟨h1, h2⟩ := step_look H hev
    exact .look i (ch w r t i) h1 (chosen_dec H.hw H.hn hb.heads r.orient) (by rw [h2]) (by rw [h2])
      (by rw [h2]) (by rw [h2])
  | move i =>
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 ((H.hr.2.2 t i).2 hev)
    obtain ⟨k1, k2⟩ := step_move hev hp
    rcases next_sh hb hp with ⟨h1, h2⟩ | ⟨x, h1, h2⟩
    · have := k1 h1
      exact .void i p hp h2 (by rw [this]) (by rw [this]) (by rw [this]) (by rw [this])
    · have := k2 x h1
      exact .move i p x hp h2 (by rw [this]) (by rw [this]) (by rw [this]) (by rw [this])

theorem Base.next {s s' : CState (Fin w.n) 3} (hb : Base w s) (h : Tr w s s') : Base w s' := by
  cases h with
  | same h => rw [h]; exact hb
  | look i p h1 h2 e1 e2 e3 e4 =>
    refine ⟨fun j => by rw [e1]; exact hb.heads j, fun j => by rw [e1]; exact hb.tail j,
      fun j h => by unfold Cont; rw [e1]; exact hb.lf j h, fun j q hq => ?_⟩
    rw [e4] at hq
    refine Kd.congr (s := s) ?_ (by rw [e1])
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self] at hq
      cases hq
      exact h2.kd
    · rw [Function.update_of_ne hj] at hq; exact hb.pend j q hq
  | void i p h1 h2 e1 e2 e3 e4 =>
    refine ⟨fun j => by rw [e1]; exact hb.heads j, fun j => by rw [e1]; exact hb.tail j,
      fun j h => by unfold Cont; rw [e1]; exact hb.lf j h, fun j q hq => ?_⟩
    rw [e4] at hq
    refine Kd.congr (s := s) ?_ (by rw [e1])
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self] at hq
      cases hq
    · rw [Function.update_of_ne hj] at hq; exact hb.pend j q hq
  | move i p x h1 h2 e1 e2 e3 e4 =>
    have hk := hb.pend i p h1
    have ho : ∀ j, j ≠ i → s'.shape j = s.shape j := fun j hj => by
      rw [e1, Function.update_of_ne hj]
    have hi : s'.shape i = x := by rw [e1, Function.update_self]
    refine ⟨fun j => ?_, fun j y => ?_, fun j h => ?_, fun j q hq => ?_⟩
    · by_cases hj : j = i
      · subst hj; rw [hi]
        rcases h2 with ⟨-, h⟩ | ⟨-, h⟩ | ⟨y, -, -, h, -⟩
        · rw [h]; exact hb.heads j
        · rw [h]
        · rw [h]
      · rw [ho j hj]; exact hb.heads j
    · by_cases hj : j = i
      · subst hj; rw [hi]
        rcases h2 with ⟨-, h⟩ | ⟨-, h⟩ | ⟨z, hz, -, h, -⟩
        · rw [h]; exact hb.tail j y
        · rw [h]; intro h; cases h
        · rw [h]; intro h
          cases h
          cases hk with
          | idle h => rw [h] at hz; cases hz
          | one _ h => rcases h with ⟨h, -⟩ | h <;> rw [h] at hz <;> cases hz
          | com _ h => rcases h with ⟨h, -⟩ | h <;> rw [h] at hz <;> cases hz
          | leaf _ h => rw [h] at hz; cases hz
          | stay0 _ _ h => rw [h] at hz; cases hz
          | back0 _ h => rw [h] at hz; cases hz
          | cert k _ h1 h2 _ h => rw [h] at hz; cases hz; exact ⟨k, rfl, h2⟩
          | ero k _ h1 h2 _ h => rw [h] at hz; cases hz; exact ⟨k, rfl, h2⟩
      · rw [ho j hj]; exact hb.tail j y
    · by_cases hj : j = i
      · subst hj
        unfold Cont
        rw [hi]
        rcases h2 with ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨z, hz, -⟩
        · rw [h']; exact hb.lf j h
        · rw [h']
        · exfalso
          cases hk with
          | idle h => rw [h] at hz; cases hz
          | one _ h => rcases h with ⟨h, -⟩ | h <;> rw [h] at hz <;> cases hz
          | com _ h => rcases h with ⟨h, -⟩ | h <;> rw [h] at hz <;> cases hz
          | leaf _ h => rw [h] at hz; cases hz
          | stay0 _ _ h => rw [h] at hz; cases hz
          | back0 _ h => rw [h] at hz; cases hz
          | cert k h1 => exact h1 h
          | ero k h1 => exact h1 h
      · unfold Cont; rw [ho j hj]; exact hb.lf j h
    · rw [e4] at hq
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self] at hq
        cases hq
      · rw [Function.update_of_ne hj] at hq
        exact (hb.pend j q hq).congr (ho j hj)

theorem base (H : Ctx w r) (t : ℕ) : Base w (St w r t) := by
  induction t with
  | zero =>
    refine ⟨fun i => rfl, fun i y h => ?_, fun i _ => init_cont H.hw i, fun i p h => by cases h⟩
    have : (w.init i).tail = none := init_cont H.hw i
    change (w.init i).tail = some y at h
    rw [this] at h; cases h
  | succ t ih => exact ih.next (tr_of H ih)

theorem tr (H : Ctx w r) (t : ℕ) : Tr w (St w r t) (St w r (t + 1)) := tr_of H (base H t)

theorem ch_dec (H : Ctx w r) (t : ℕ) (i : Fin w.n) : Dec w (St w r t) i (ch w r t i) :=
  chosen_dec H.hw H.hn (base H t).heads r.orient

/-! ## One particle -/

/-- What an event does to one particle: nothing visible, or its pending action is carried out. -/
theorem part {s s' : CState (Fin w.n) 3} (h : Tr w s s') (i : Fin w.n) :
    (s'.shape i = s.shape i ∧ s'.colour i = s.colour i ∧ s'.done i = s.done i) ∨
      ∃ p, s.pending i = some p ∧ s'.pending i = none ∧ Sh w s i p (s'.shape i) ∧
        s'.colour i = p.recolour.getD (s.colour i) ∧ s'.done i = (s.done i || p.halt) ∧
        ∀ j, j ≠ i → s'.shape j = s.shape j ∧ s'.colour j = s.colour j ∧
          s'.pending j = s.pending j := by
  cases h with
  | same h => rw [h]; exact Or.inl ⟨rfl, rfl, rfl⟩
  | look j p _ _ e1 e2 e3 => exact Or.inl ⟨by rw [e1], by rw [e2], by rw [e3]⟩
  | void j p _ _ e1 e2 e3 => exact Or.inl ⟨by rw [e1], by rw [e2], by rw [e3]⟩
  | move j p x h1 h2 e1 e2 e3 e4 =>
    by_cases hj : i = j
    · subst hj
      refine Or.inr ⟨p, h1, by rw [e4, Function.update_self], by rw [e1, Function.update_self]; exact h2,
        by rw [e2, Function.update_self], by rw [e3, Function.update_self], fun k hk => ⟨?_, ?_, ?_⟩⟩
      · rw [e1, Function.update_of_ne hk]
      · rw [e2, Function.update_of_ne hk]
      · rw [e4, Function.update_of_ne hk]
    · exact Or.inl ⟨by rw [e1, Function.update_of_ne hj], by rw [e2, Function.update_of_ne hj],
        by rw [e3, Function.update_of_ne hj]⟩

/-- A pending action is an old one, or decided now. -/
theorem pend {s s' : CState (Fin w.n) 3} (h : Tr w s s') {i : Fin w.n} {p : Act 3 Node}
    (hp : s'.pending i = some p) : s'.shape i = s.shape i ∧ s'.colour i = s.colour i ∧
      (s.pending i = some p ∨ (Dec w s i p ∧ s'.shape = s.shape ∧ s'.colour = s.colour ∧
        s.pending i = none ∧ ∀ j, j ≠ i → s'.pending j = s.pending j)) := by
  cases h with
  | same h => rw [h] at hp ⊢; exact ⟨rfl, rfl, Or.inl hp⟩
  | look j q h1 h2 e1 e2 e3 e4 =>
    refine ⟨by rw [e1], by rw [e2], ?_⟩
    rw [e4] at hp
    by_cases hj : i = j
    · subst hj
      rw [Function.update_self] at hp
      cases hp
      exact Or.inr ⟨h2, e1, e2, h1, fun k hk => by rw [e4, Function.update_of_ne hk]⟩
    · rw [Function.update_of_ne hj] at hp; exact Or.inl hp
  | void j q h1 h2 e1 e2 e3 e4 =>
    refine ⟨by rw [e1], by rw [e2], ?_⟩
    rw [e4] at hp
    by_cases hj : i = j
    · subst hj; rw [Function.update_self] at hp; cases hp
    · rw [Function.update_of_ne hj] at hp; exact Or.inl hp
  | move j q x h1 h2 e1 e2 e3 e4 =>
    rw [e4] at hp
    by_cases hj : i = j
    · subst hj; rw [Function.update_self] at hp; cases hp
    · rw [Function.update_of_ne hj] at hp
      exact ⟨by rw [e1, Function.update_of_ne hj], by rw [e2, Function.update_of_ne hj], Or.inl hp⟩

/-- A pending action was decided at an earlier Look; the particle itself has not changed since. -/
theorem pend_dec (H : Ctx w r) {t : ℕ} {i : Fin w.n} {p : Act 3 Node}
    (h : (St w r t).pending i = some p) : ∃ l < t, Dec w (St w r l) i p ∧
      (St w r t).shape i = (St w r l).shape i ∧ (St w r t).colour i = (St w r l).colour i := by
  induction t with
  | zero => cases h
  | succ t ih =>
    obtain ⟨h1, h2, h3 | ⟨h3, -⟩⟩ := pend (tr H t) h
    · obtain ⟨l, k1, k2, k3, k4⟩ := ih h3
      exact ⟨l, by omega, k2, h1.trans k3, h2.trans k4⟩
    · exact ⟨t, by omega, h3, h1, h2⟩

/-- Without a pending action nothing changes up to the next Look. -/
theorem free_persist (H : Ctx w r) {i : Fin w.n} {a : ℕ} (h : (St w r a).pending i = none) (n : ℕ)
    (hl : ∀ v, a ≤ v → v < a + n → r.ev v ≠ .look i) : (St w r (a + n)).pending i = none ∧
      (St w r (a + n)).shape i = (St w r a).shape i ∧
      (St w r (a + n)).colour i = (St w r a).colour i := by
  induction n with
  | zero => exact ⟨h, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun v hv hv' => hl v hv (by omega)
    have hp : (St w r (a + n + 1)).pending i = none := by
      cases hev : r.ev (a + n) with
      | idle =>
        have : St w r (a + n + 1) = St w r (a + n) := by
          change (St w r (a + n)).step tri false r.orient (r.ev (a + n)) = _
          rw [hev]; rfl
        rw [this]; exact h1
      | look j =>
        have hj : i ≠ j := by rintro rfl; exact hl _ (by omega) (by omega) hev
        rw [(step_look H hev).2]
        change Function.update (St w r (a + n)).pending j _ i = none
        rw [Function.update_of_ne hj]; exact h1
      | move j =>
        have hj : i ≠ j := by rintro rfl; exact (H.hr.2.2 _ _).2 hev h1
        obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 ((H.hr.2.2 _ j).2 hev)
        obtain ⟨k1, k2⟩ := step_move hev hp
        cases hx : nextShape (St w r (a + n)).shape j p.mv with
        | none =>
          rw [k1 hx]; change Function.update (St w r (a + n)).pending j _ i = none
          rw [Function.update_of_ne hj]; exact h1
        | some x =>
          rw [k2 x hx]; change Function.update (St w r (a + n)).pending j _ i = none
          rw [Function.update_of_ne hj]; exact h1
    refine ⟨hp, ?_⟩
    rcases part (tr H (a + n)) i with ⟨k1, k2, -⟩ | ⟨p, k1, -⟩
    · exact ⟨k1.trans h2, k2.trans h3⟩
    · rw [h1] at k1; cases k1

theorem pend_persist (H : Ctx w r) {i : Fin w.n} {a : ℕ} {p : Act 3 Node}
    (h : (St w r a).pending i = some p) (n : ℕ)
    (hl : ∀ v, a ≤ v → v < a + n → r.ev v ≠ .move i) : (St w r (a + n)).pending i = some p ∧
      (St w r (a + n)).shape i = (St w r a).shape i ∧
      (St w r (a + n)).colour i = (St w r a).colour i := by
  induction n with
  | zero => exact ⟨h, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun v hv hv' => hl v hv (by omega)
    have hp : (St w r (a + n + 1)).pending i = some p := by
      cases hev : r.ev (a + n) with
      | idle =>
        have : St w r (a + n + 1) = St w r (a + n) := by
          change (St w r (a + n)).step tri false r.orient (r.ev (a + n)) = _
          rw [hev]; rfl
        rw [this]; exact h1
      | look j =>
        have hj : i ≠ j := by
          rintro rfl
          rw [(step_look H hev).1] at h1; cases h1
        rw [(step_look H hev).2]
        change Function.update (St w r (a + n)).pending j _ i = _
        rw [Function.update_of_ne hj]; exact h1
      | move j =>
        have hj : i ≠ j := by rintro rfl; exact hl _ (by omega) (by omega) hev
        obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 ((H.hr.2.2 _ j).2 hev)
        obtain ⟨k1, k2⟩ := step_move hev hq
        cases hx : nextShape (St w r (a + n)).shape j q.mv with
        | none =>
          rw [k1 hx]; change Function.update (St w r (a + n)).pending j _ i = _
          rw [Function.update_of_ne hj]; exact h1
        | some x =>
          rw [k2 x hx]; change Function.update (St w r (a + n)).pending j _ i = _
          rw [Function.update_of_ne hj]; exact h1
    refine ⟨hp, ?_⟩
    obtain ⟨k1, k2, -⟩ := pend (tr H (a + n)) hp
    exact ⟨k1.trans h2, k2.trans h3⟩

/-- A pending action is carried out later, unless the edge is occupied. -/
theorem carried (H : Ctx w r) {i : Fin w.n} {a : ℕ} {p : Act 3 Node}
    (h : (St w r a).pending i = some p) : ∃ m ≥ a, (St w r m).pending i = some p ∧
      (St w r m).shape i = (St w r a).shape i ∧ (St w r m).colour i = (St w r a).colour i ∧
      (St w r (m + 1)).pending i = none ∧
      ((∃ y, p.mv = .expand y ∧ edgeOccupied (St w r m).shape (hd w i) y ∧
          (St w r (m + 1)).shape i = (St w r m).shape i) ∨
        (Sh w (St w r m) i p ((St w r (m + 1)).shape i) ∧
          (St w r (m + 1)).colour i = p.recolour.getD ((St w r m).colour i) ∧
          (St w r (m + 1)).done i = ((St w r m).done i || p.halt))) := by
  have hex : ∃ v, a ≤ v ∧ r.ev v = .move i := by
    obtain ⟨u, h1, h2⟩ := (H.hr.2.1 i a).2; exact ⟨u, h1, h2⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h1
  have := pend_persist H h n fun v hv hv' hev => Nat.find_min hex (by omega) ⟨hv, hev⟩
  rw [← hn] at this
  generalize Nat.find hex = m at *
  refine ⟨m, h1, this.1, this.2.1, this.2.2, ?_⟩
  obtain ⟨k1, k2⟩ := step_move h2 this.1
  rcases next_sh (base H m) this.1 with ⟨g1, y, g2, g3⟩ | ⟨x, g1, g2⟩
  · rw [k1 g1]
    exact ⟨Function.update_self .., Or.inl ⟨y, g2, g3, rfl⟩⟩
  · rw [k2 x g1]
    refine ⟨Function.update_self .., Or.inr ⟨?_, Function.update_self .., Function.update_self ..⟩⟩
    change Sh w _ i p (Function.update (St w r m).shape i x i)
    rw [Function.update_self]; exact g2

/-- The next Look of a particle without a pending action. -/
theorem next_look (H : Ctx w r) {i : Fin w.n} {a : ℕ} (h : (St w r a).pending i = none) :
    ∃ l ≥ a, (St w r l).shape i = (St w r a).shape i ∧ (St w r l).colour i = (St w r a).colour i ∧
      (St w r (l + 1)).pending i = some (ch w r l i) ∧
      (St w r (l + 1)).shape = (St w r l).shape ∧ (St w r (l + 1)).colour = (St w r l).colour := by
  have hex : ∃ v, a ≤ v ∧ r.ev v = .look i := by
    obtain ⟨u, h1, h2⟩ := (H.hr.2.1 i a).1; exact ⟨u, h1, h2⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h1
  have := free_persist H h n fun v hv hv' hev => Nat.find_min hex (by omega) ⟨hv, hev⟩
  rw [← hn] at this
  generalize Nat.find hex = l at *
  refine ⟨l, h1, this.2.1, this.2.2, ?_⟩
  rw [(step_look H h2).2]
  exact ⟨Function.update_self .., rfl, rfl⟩

/-- From every time on, there is a time without a pending action. -/
theorem gets_free (H : Ctx w r) (i : Fin w.n) (a : ℕ) : ∃ b ≥ a, (St w r b).pending i = none := by
  cases h : (St w r a).pending i with
  | none => exact ⟨a, le_rfl, h⟩
  | some p =>
    obtain ⟨m, h1, -, -, -, h2, -⟩ := carried H h
    exact ⟨m + 1, by omega, h2⟩

/-! ## Particles of colour `c1` -/

/-- A particle of colour `c1` that keeps its colour for ever: a leaf, or with a neighbour of colour
`c1`. -/
def Perm (w : MatterInstance) (s : CState (Fin w.n) 3) (j : Fin w.n) : Prop :=
  s.colour j = 1 ∧ (Lf w j ∨ HasD w s j)

/-- A pending action that is no recolouring to `c0` or to the third colour. -/
def Calm (s : CState (Fin w.n) 3) (j : Fin w.n) : Prop :=
  ∀ p, s.pending j = some p → p = idle ∨ (p.recolour = some 1 ∧ Hm s j p)

structure InvD (w : MatterInstance) (s : CState (Fin w.n) 3) : Prop where
  cont : ∀ j, s.colour j = 1 → Cont s j
  calm : ∀ j, Perm w s j → Calm s j
  leaf : ∀ l q, Nb w l q → Lf w l → s.colour l = 1 → s.colour q ≠ 2 ∧ Cont s q ∧ Calm s q
  src : ∀ k p, s.pending k = some p → p.recolour = some 1 → ∃ j, Nb w k j ∧ Perm w s j
  wit : ∀ k p, s.pending k = some p → p.recolour = some 1 → s.colour k ≠ 1 →
    ∀ j, Nb w k j → s.colour j = 1 → Lf w j ∨ ∃ k', k' ≠ k ∧ Nb w j k' ∧ s.colour k' = 1

theorem Dec.one {s : CState (Fin w.n) 3} {i : Fin w.n} {p : Act 3 Node} (h : Dec w s i p)
    (hp : p.recolour = some 1) : HasD w s i ∧ Stl w s i ∧ Takes w s i 1 p := by
  cases h with
  | d1 h1 h2 h3 => exact ⟨h1, h2, h3⟩
  | com _ _ h => rw [h.1] at hp; cases hp
  | fin _ _ _ _ _ h => rw [h.1] at hp; cases hp
  | _ => cases hp

theorem Dec.ofD {s : CState (Fin w.n) 3} {i : Fin w.n} {p : Act 3 Node} (h : Dec w s i p)
    (hd : HasD w s i) : p = idle ∨ (p.recolour = some 1 ∧ Hm s i p) := by
  cases h with
  | d1 h1 h2 h3 => exact Or.inr ⟨h3.1, h3.hm⟩
  | d0 => exact Or.inl rfl
  | com h => exact absurd hd h
  | far0 h => exact absurd hd h
  | far1 h => exact absurd hd h
  | lf1 _ h => exact absurd (SeesD.of_hasD hd) h
  | lf0 _ h => exact absurd (SeesD.of_hasD hd) h
  | ero _ h => exact absurd (SeesD.of_hasD hd) h
  | fin _ h => exact absurd (SeesD.of_hasD hd) h
  | cert _ _ h => exact absurd (SeesD.of_hasD hd) h
  | rest _ h => exact absurd (SeesD.of_hasD hd) h
  | le _ _ h => exact absurd (SeesD.of_hasD hd) h
  | bk0 _ h => exact absurd (SeesD.of_hasD hd) h
  | bk _ h => exact absurd (SeesD.of_hasD hd) h

/-- A neighbour of a leaf that is no leaf itself exists: with three particles, two neighbours are not
both leaves. -/
theorem not_lf (H : Ctx w r) {l q : Fin w.n} (h : Nb w l q) (hl : Lf w l) : ¬ Lf w q := by
  intro hq
  obtain ⟨k, hk⟩ : ∃ k : Fin w.n, ¬ (k = l ∨ k = q) := by
    by_contra h
    push Not at h
    have h1 : (Finset.univ : Finset (Fin w.n)) ⊆ {l, q} := fun k _ => by simpa using h k
    have h2 := (Finset.card_le_card h1).trans Finset.card_le_two
    rw [Finset.card_univ, Fintype.card_fin] at h2
    have := H.hn
    omega
  obtain ⟨a, b, ha, hb, hab⟩ := crossing H.hw (P := fun k => k = l ∨ k = q) (Or.inl rfl) hk
  push Not at hb
  rcases ha with rfl | rfl
  · exact hb.2 (hl b q hab h)
  · exact hb.1 (hq b l hab h.symm)

/-- A leaf without a permanent neighbour does nothing visible if it is `c1`; needed for `calm`. -/
theorem Dec.leafD {s : CState (Fin w.n) 3} {i : Fin w.n} {p : Act 3 Node} (h : Dec w s i p)
    (hl : Lf w i) (h' : ∀ q, Nb w i q → s.colour q ≠ 2 ∧ Cont s q) :
    p = idle ∨ (p.recolour = some 1 ∧ Hm s i p) := by
  cases h with
  | d1 h1 h2 h3 => exact Or.inr ⟨h3.1, h3.hm⟩
  | com _ h => obtain ⟨j, h1, -, -, h2⟩ := h; exact absurd h2 (h' j h1).1
  | lf1 _ _ _ h => obtain ⟨j, h1, h2⟩ := h; exact absurd (h' j h1).2 h2
  | far0 _ _ _ _ h => exact absurd hl h
  | fin _ _ h => exact absurd hl h
  | cert _ _ _ h => exact absurd hl h
  | rest _ _ h => exact absurd hl h
  | le _ _ _ h => exact absurd hl h
  | bk _ _ h => exact absurd hl h
  | _ => exact Or.inl rfl

theorem Stl.perm {s : CState (Fin w.n) 3} {k j : Fin w.n} (h : Stl w s k) (h1 : Nb w k j)
    (h2 : s.colour j = 1) : Perm w s j :=
  ⟨h2, (h j h1 h2).imp id fun ⟨k', _, h3, h4⟩ => ⟨k', h3, h4⟩⟩

/-- `c1` is kept by a calm particle. -/
theorem calm_keep {s s' : CState (Fin w.n) 3} (h : Tr w s s') {j : Fin w.n} (hc : Calm s j)
    (h1 : s.colour j = 1) : s'.colour j = 1 := by
  rcases part h j with ⟨-, e, -⟩ | ⟨p, hp, -, -, e, -⟩
  · rw [e]; exact h1
  · rw [e]
    rcases hc p hp with rfl | ⟨h2, -⟩
    · exact h1
    · rw [h2]; rfl

theorem InvD.perm {s s' : CState (Fin w.n) 3} (hI : InvD w s) (h : Tr w s s') {j : Fin w.n}
    (hj : Perm w s j) : Perm w s' j := by
  refine ⟨calm_keep h (hI.calm j hj) hj.1, hj.2.imp id ?_⟩
  rintro ⟨k, h1, h2⟩
  exact ⟨k, h1, calm_keep h (hI.calm k ⟨h2, Or.inr ⟨j, h1.symm, hj.1⟩⟩) h2⟩

theorem Kd.one' {s : CState (Fin w.n) 3} {i : Fin w.n} {p : Act 3 Node} (h : Kd w s i p)
    (h1 : p.recolour = some 1) : Hm s i p := by
  cases h with
  | one _ h => exact h
  | com h => rw [h] at h1; cases h1
  | idle h => rw [h] at h1; cases h1
  | leaf _ h => rw [h] at h1; cases h1
  | stay0 _ _ h => rw [h] at h1; cases h1
  | back0 _ h => rw [h] at h1; cases h1
  | cert _ _ _ _ _ h => rw [h] at h1; cases h1
  | ero _ _ _ _ _ h => rw [h] at h1; cases h1

theorem Kd.none' {s : CState (Fin w.n) 3} {i : Fin w.n} {p : Act 3 Node} (h : Kd w s i p)
    (h1 : p.recolour = none) : p = BinaryThreeColours.idle := by
  cases h with
  | idle h => exact h
  | one h => rw [h] at h1; cases h1
  | com h => rw [h] at h1; cases h1
  | leaf _ h => rw [h] at h1; cases h1
  | stay0 _ _ h => rw [h] at h1; cases h1
  | back0 _ h => rw [h] at h1; cases h1
  | cert _ _ _ _ _ h => rw [h] at h1; cases h1
  | ero _ _ _ _ _ h => rw [h] at h1; cases h1

theorem Sh.hm {s : CState (Fin w.n) 3} {i : Fin w.n} {p : Act 3 Node} {x : Amp}
    (h : Sh w s i p x) (h1 : Hm s i p) : x.tail = none := by
  rcases h with ⟨h2, h3⟩ | ⟨-, h3⟩ | ⟨y, h2, -⟩
  · rcases h1 with ⟨-, h1⟩ | h1
    · rw [h3]; exact h1
    · rw [h1] at h2; cases h2
  · rw [h3]
  · rcases h1 with ⟨h1, -⟩ | h1 <;> rw [h1] at h2 <;> cases h2

theorem Sh.idle {s : CState (Fin w.n) 3} {i : Fin w.n} {x : Amp}
    (h : Sh w s i BinaryThreeColours.idle x) : x = s.shape i := by
  rcases h with ⟨-, h⟩ | ⟨h, -⟩ | ⟨y, h, -⟩
  · exact h
  · cases h
  · cases h

/-- A calm contracted particle stays contracted. -/
theorem calm_cont {s s' : CState (Fin w.n) 3} (h : Tr w s s') {j : Fin w.n} (hc : Calm s j)
    (h1 : Cont s j) : Cont s' j := by
  unfold Cont at h1 ⊢
  rcases part h j with ⟨e, -⟩ | ⟨p, hp, -, hs, -⟩
  · rw [e]; exact h1
  · rcases hc p hp with rfl | ⟨-, h2⟩
    · rw [hs.idle]; exact h1
    · exact hs.hm h2

theorem amp_eq {s : CState (Fin w.n) 3} (hb : Base w s) {j : Fin w.n} (h : Cont s j) :
    s.shape j = ⟨hd w j, none⟩ := by
  have hh := hb.heads j
  have ht : (s.shape j).tail = none := h
  cases hs : s.shape j with
  | mk a b => rw [hs] at ht hh; simp only at ht hh; rw [ht, hh]

theorem Hm.congr {s s' : CState (Fin w.n) 3} {i : Fin w.n} {p : Act 3 Node} (h : Hm s i p)
    (e : s'.shape i = s.shape i) : Hm s' i p :=
  h.imp (fun h => ⟨h.1, by unfold Cont; rw [e]; exact h.2⟩) id

theorem calm_look {s s' : CState (Fin w.n) 3} {i : Fin w.n} {p : Act 3 Node}
    (h : p = idle ∨ (p.recolour = some 1 ∧ Hm s i p)) (e : s'.shape i = s.shape i) :
    p = idle ∨ (p.recolour = some 1 ∧ Hm s' i p) :=
  h.imp id fun h => ⟨h.1, h.2.congr e⟩

/-- A new particle of colour `c1`. -/
theorem InvD.new {s s' : CState (Fin w.n) 3} (hb : Base w s) (h : Tr w s s')
    {j : Fin w.n} (h1 : s'.colour j = 1) (h0 : s.colour j ≠ 1) :
    (∃ p, s.pending j = some p ∧ p.recolour = some 1) ∧
      s'.pending j = none ∧ Cont s' j ∧ ∀ k, k ≠ j → s'.shape k = s.shape k ∧
        s'.colour k = s.colour k ∧ s'.pending k = s.pending k := by
  rcases part h j with ⟨-, e, -⟩ | ⟨p, hp, hp', hsh, e, -, ho⟩
  · exact absurd (e.symm.trans h1) h0
  · have h2 : p.recolour = some 1 := by
      rw [e] at h1
      cases hc : p.recolour with
      | none => rw [hc] at h1; exact absurd h1 h0
      | some c => rw [hc] at h1; exact congrArg some h1
    exact ⟨⟨p, hp, h2⟩, hp', hsh.hm ((hb.pend j p hp).one' h2), ho⟩

theorem InvD.next {s s' : CState (Fin w.n) 3} (hb : Base w s) (hI : InvD w s)
    (h : Tr w s s') : InvD w s' := by
  have hP := fun j => hI.perm h (j := j)
  constructor
  · intro j h1
    by_cases h0 : s.colour j = 1
    · rcases part h j with ⟨e, -⟩ | ⟨p, hp, -, hs, hc, -⟩
      · unfold Cont; rw [e]; exact hI.cont j h0
      · have hk := hb.pend j p hp
        rw [hc] at h1
        cases hr : p.recolour with
        | none =>
          have := hk.none' hr
          subst this
          unfold Cont; rw [hs.idle]; exact hI.cont j h0
        | some c =>
          rw [hr] at h1
          have h1 : c = 1 := h1
          subst h1
          exact hs.hm (hk.one' hr)
    · exact (InvD.new hb h h1 h0).2.2.1
  · intro j hj p hp
    obtain ⟨e1, e2, hp' | ⟨hd', e3, e4, -⟩⟩ := pend h hp
    · refine calm_look (hI.calm j ?_ p hp') e1
      have h1 : s.colour j = 1 := e2 ▸ hj.1
      refine ⟨h1, ?_⟩
      rcases hj.2 with hl | ⟨k, k1, k2⟩
      · exact Or.inl hl
      · by_cases k0 : s.colour k = 1
        · exact Or.inr ⟨k, k1, k0⟩
        · obtain ⟨⟨q, q1, q2⟩, -⟩ := InvD.new hb h k2 k0
          exact (hI.wit k q q1 q2 k0 j k1.symm h1).imp id fun ⟨k', _, h3, h4⟩ => ⟨k', h3, h4⟩
    · refine calm_look ?_ e1
      have h1 : s.colour j = 1 := e2 ▸ hj.1
      rcases hj.2 with hl | ⟨k, k1, k2⟩
      · exact hd'.leafD hl fun q hq => ⟨(hI.leaf j q hq hl h1).1, (hI.leaf j q hq hl h1).2.1⟩
      · exact hd'.ofD ⟨k, k1, by rw [← e4]; exact k2⟩
  · intro l q hlq hl h1
    by_cases h0 : s.colour l = 1
    · obtain ⟨i1, i2, i3⟩ := hI.leaf l q hlq hl h0
      refine ⟨?_, calm_cont h i3 i2, fun p hp => ?_⟩
      · rcases part h q with ⟨-, e, -⟩ | ⟨p, hp, -, -, hc, -⟩
        · rw [e]; exact i1
        · rw [hc]
          rcases i3 p hp with rfl | ⟨h2, -⟩
          · exact i1
          · rw [h2]; exact (by decide : (1 : Fin 3) ≠ 2)
      · obtain ⟨e1, -, hp' | ⟨hd', -⟩⟩ := pend h hp
        · exact calm_look (i3 p hp') e1
        · exact calm_look (hd'.ofD ⟨l, hlq.symm, h0⟩) e1
    · obtain ⟨⟨p, hp, h2⟩, -, -, ho⟩ := InvD.new hb h h1 h0
      obtain ⟨j, k1, k2⟩ := hI.src l p hp h2
      have : j = q := hl j q k1 hlq
      subst this
      obtain ⟨o1, o2, o3⟩ := ho j k1.vis.1
      refine ⟨by rw [o2, k2.1]; decide, by unfold Cont; rw [o1]; exact hI.cont j k2.1, fun p hp => ?_⟩
      rw [o3] at hp
      exact calm_look (hI.calm j k2 p hp) o1
  · intro k p hp h2
    obtain ⟨-, -, hp' | ⟨hd', -⟩⟩ := pend h hp
    · obtain ⟨j, k1, k2⟩ := hI.src k p hp' h2
      exact ⟨j, k1, hP j k2⟩
    · obtain ⟨⟨j, k1, k2⟩, h3, -⟩ := hd'.one h2
      exact ⟨j, k1, hP j (h3.perm k1 k2)⟩
  · intro k p hp h2 h3 j hkj hj
    obtain ⟨-, e2, hp' | ⟨hd', -, e4, -⟩⟩ := pend h hp
    · rw [e2] at h3
      by_cases h0 : s.colour j = 1
      · refine (hI.wit k p hp' h2 h3 j hkj h0).imp id ?_
        rintro ⟨k', g1, g2, g3⟩
        exact ⟨k', g1, g2, (hP k' ⟨g3, Or.inr ⟨j, g2.symm, h0⟩⟩).1⟩
      · obtain ⟨⟨q, q1, q2⟩, -⟩ := InvD.new hb h hj h0
        obtain ⟨m, m1, m2⟩ := hI.src j q q1 q2
        exact Or.inr ⟨m, fun e => h3 (e ▸ m2.1), m1, (hP m m2).1⟩
    · rw [e4] at hj ⊢
      exact (hd'.one h2).2.1 j hkj hj

theorem init_colour (i : Fin w.n) : (St w r 0).colour i = if w.colour i then 1 else 0 := rfl

theorem invD (H : Ctx w r) (t : ℕ) : InvD w (St w r t) := by
  induction t with
  | zero =>
    refine ⟨fun j _ => init_cont H.hw j, fun j _ p hp => (by cases hp), fun l q _ _ _ => ⟨?_,
      init_cont H.hw q, fun p hp => (by cases hp)⟩, fun k p hp => (by cases hp),
      fun k p hp => (by cases hp)⟩
    rw [init_colour]; split <;> decide
  | succ t ih => exact ih.next (base H t) (tr H t)

theorem perm_mono (H : Ctx w r) {t u : ℕ} (htu : t ≤ u) {j : Fin w.n} (h : Perm w (St w r t) j) :
    Perm w (St w r u) j := by
  induction u, htu using Nat.le_induction with
  | base => exact h
  | succ u _ ih => exact (invD H u).perm (tr H u) ih

theorem perm_shape (H : Ctx w r) {t : ℕ} {j : Fin w.n} (h : Perm w (St w r t) j) :
    (St w r t).shape j = ⟨hd w j, none⟩ := amp_eq (base H t) ((invD H t).cont j h.1)

/-! ### Lone particles of colour `c1` -/

/-- Colour `c1`, but no leaf and without a neighbour of this colour. -/
def Lone (w : MatterInstance) (s : CState (Fin w.n) 3) (j : Fin w.n) : Prop :=
  s.colour j = 1 ∧ ¬ Perm w s j

theorem lone_back (H : Ctx w r) {t : ℕ} {j : Fin w.n} (h : Lone w (St w r (t + 1)) j) :
    Lone w (St w r t) j := by
  have hI := invD H t
  have ht := tr H t
  refine ⟨?_, fun hp => h.2 (hI.perm ht hp)⟩
  by_contra h0
  obtain ⟨⟨p, hp, h2⟩, -⟩ := InvD.new (base H t) ht h.1 h0
  obtain ⟨m, m1, m2⟩ := hI.src j p hp h2
  exact h.2 ⟨h.1, Or.inr ⟨m, m1, (hI.perm ht m2).1⟩⟩

theorem lone_mono (H : Ctx w r) {t u : ℕ} (htu : t ≤ u) {j : Fin w.n} (h : Lone w (St w r u) j) :
    Lone w (St w r t) j := by
  induction u, htu using Nat.le_induction with
  | base => exact h
  | succ u _ ih => exact ih (lone_back H h)

/-- The neighbours of a lone particle have never moved. -/
theorem lone_nbr (H : Ctx w r) {t : ℕ} {j k : Fin w.n} (h : Lone w (St w r t) j) (hk : Nb w j k) :
    Cont (St w r t) k ∧ Calm (St w r t) k := by
  induction t with
  | zero => exact ⟨init_cont H.hw k, fun p hp => by cases hp⟩
  | succ t ih =>
    have h0 := lone_back H h
    obtain ⟨i1, i2⟩ := ih h0
    refine ⟨calm_cont (tr H t) i2 i1, fun p hp => ?_⟩
    obtain ⟨e1, -, hp' | ⟨hd', -⟩⟩ := pend (tr H t) hp
    · exact calm_look (i2 p hp') e1
    · exact calm_look (hd'.ofD ⟨j, hk.symm, h0.1⟩) e1

/-- A contracted particle that is no leaf and has no neighbour of colour `c1` recolours. -/
theorem Dec.act {s : CState (Fin w.n) 3} {i : Fin w.n} {p : Act 3 Node} (h : Dec w s i p)
    (h1 : ¬ HasD w s i) (h2 : ¬ Lf w i) (h3 : Cont s i) : p.recolour = some 0 ∨ p.recolour = some 2 := by
  cases h with
  | d1 h => exact absurd h h1
  | d0 h => exact absurd h h1
  | com _ _ h => exact Or.inr h.1
  | far0 => exact Or.inl rfl
  | far1 _ _ _ h => exact absurd ⟨h3, h2⟩ h
  | lf1 => exact Or.inr rfl
  | lf0 _ _ h => exact absurd h h2
  | ero _ _ _ h => exact absurd h3 h
  | fin _ _ _ _ _ h => exact Or.inr h.1
  | cert => exact Or.inl rfl
  | rest => exact Or.inl rfl
  | le => exact Or.inr rfl
  | bk0 _ _ _ h => exact absurd h3 h
  | bk => exact Or.inl rfl

theorem edge_spec {s : CState (Fin w.n) 3} (hw : CAdmits w) (hb : Base w s) {i : Fin w.n} {y : Node}
    (h : edgeOccupied s.shape (hd w i) y) (hc : Cont s i) :
    ∃ k, Nb w i k ∧ hd w k = y ∧ (s.shape k).tail = some (hd w i) := by
  obtain ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · rw [hb.heads k] at h1
    have := hd_inj hw h1
    subst this
    have hc' : (s.shape k).tail = none := hc
    rw [hc'] at h2; cases h2
  · obtain ⟨j, h3, h4⟩ := hb.tail k _ h2
    have := hd_inj hw h3
    subst this
    rw [hb.heads k] at h1
    exact ⟨k, h4.symm, h1, h2⟩

/-- Lone particles disappear. -/
theorem lone_gone (H : Ctx w r) (j : Fin w.n) : ∃ T, ∀ t ≥ T, ¬ Lone w (St w r t) j := by
  suffices h : ∃ T, ¬ Lone w (St w r T) j by
    obtain ⟨T, hT⟩ := h
    exact ⟨T, fun t ht h => hT (lone_mono H ht h)⟩
  by_contra hall
  push Not at hall
  obtain ⟨b, -, hb⟩ := gets_free H j 0
  obtain ⟨l, -, -, -, hp, -⟩ := next_look H hb
  obtain ⟨m, -, k1, k2, k3, k4, k5⟩ := carried H hp
  have hl := hall l
  have hnl : ¬ Lf w j := fun h => hl.2 ⟨hl.1, Or.inl h⟩
  have hnd : ¬ HasD w (St w r l) j := fun h => hl.2 ⟨hl.1, Or.inr h⟩
  have hre := (ch_dec H l j).act hnd hnl ((invD H l).cont j hl.1)
  rcases k5 with ⟨y, -, h2, -⟩ | ⟨-, h2, -⟩
  · obtain ⟨k, g1, -, g3⟩ := edge_spec H.hw (base H m) h2 ((invD H m).cont j (hall m).1)
    have : ((St w r m).shape k).tail = none := (lone_nbr H (hall m) g1).1
    rw [this] at g3; cases g3
  · have h3 := (hall (m + 1)).1
    rw [h2] at h3
    rcases hre with e | e <;> rw [e, Option.getD_some] at h3 <;> exact absurd h3 (by decide)

theorem no_lone (H : Ctx w r) : ∃ T, ∀ t ≥ T, ∀ j, ¬ Lone w (St w r t) j := by
  choose f hf using lone_gone H
  exact ⟨Finset.univ.sup f, fun t ht j =>
    hf j t ((Finset.le_sup (f := f) (Finset.mem_univ j)).trans ht)⟩

/-! ## Some `c1` is permanent: everybody takes `c1` -/

theorem spread (H : Ctx w r) {k : Fin w.n} {t0 : ℕ} (hk : Perm w (St w r t0) k) :
    ∃ T, ∀ t ≥ T, ∀ j, Perm w (St w r t) j := by
  obtain ⟨T0, hT0⟩ := no_lone H
  have hall : ∀ j, ∃ T, Perm w (St w r T) j := by
    by_contra hno
    push Not at hno
    obtain ⟨y, hy⟩ := hno
    obtain ⟨a, b, ⟨Ta, ha⟩, hb, hab⟩ := crossing H.hw
      (P := fun j => ∃ T, Perm w (St w r T) j) ⟨t0, hk⟩ (by push Not; exact hy)
    push Not at hb
    obtain ⟨c, hc, hf⟩ := gets_free H b (max T0 Ta)
    obtain ⟨l, hl, -, -, hp, -⟩ := next_look H hf
    obtain ⟨m, hm, -, -, -, -, k5⟩ := carried H hp
    have haD : ∀ u ≥ Ta, (St w r u).colour a = 1 := fun u hu => (perm_mono H hu ha).1
    have hD : HasD w (St w r l) b := ⟨a, hab.symm, haD l (by omega)⟩
    have hbn : (St w r l).colour b ≠ 1 := fun h => hb l ⟨h, Or.inr hD⟩
    have hS : Stl w (St w r l) b := by
      intro j hj h1
      have hpj : Perm w (St w r l) j := by
        by_contra h
        exact hT0 l (by omega) j ⟨h1, h⟩
      exact hpj.2.imp id fun ⟨k', h2, h3⟩ => ⟨k', fun e => hbn (e ▸ h3), h2, h3⟩
    have hd1 := ch_dec H l b
    have hr1 : (ch w r l b).recolour = some 1 ∧ Hm (St w r l) b (ch w r l b) := by
      generalize ch w r l b = p at hd1
      rcases hd1.ofD hD with rfl | h
      · exfalso
        generalize hq : (idle : Act 3 Node) = q at hd1
        cases hd1 with
        | d1 _ _ h => rw [← hq] at h; exact absurd h.1 (by simp [idle])
        | d0 _ h => exact h hS
        | com h => exact h hD
        | far0 h => exact h hD
        | far1 h => exact h hD
        | lf1 _ h => exact h (SeesD.of_hasD hD)
        | lf0 _ h => exact h (SeesD.of_hasD hD)
        | ero _ h => exact h (SeesD.of_hasD hD)
        | fin _ h => exact h (SeesD.of_hasD hD)
        | cert _ _ h => exact h (SeesD.of_hasD hD)
        | rest _ h => exact h (SeesD.of_hasD hD)
        | le _ _ h => exact h (SeesD.of_hasD hD)
        | bk0 _ h => exact h (SeesD.of_hasD hD)
        | bk _ h => exact h (SeesD.of_hasD hD)
      · exact h
    rcases k5 with ⟨y, h2, -⟩ | ⟨-, h2, -⟩
    · rcases hr1.2 with ⟨h, -⟩ | h <;> rw [h] at h2 <;> cases h2
    · refine hb (m + 1) ⟨by rw [h2, hr1.1]; rfl, Or.inr ⟨a, hab.symm, haD _ (by omega)⟩⟩
  choose f hf using hall
  exact ⟨Finset.univ.sup f, fun t ht j =>
    perm_mono H ((Finset.le_sup (f := f) (Finset.mem_univ j)).trans ht) (hf j)⟩

theorem spread_done (H : Ctx w r) {k : Fin w.n} {t0 : ℕ} (hk : Perm w (St w r t0) k) :
    ∃ T, ∀ t ≥ T, ∀ j, Perm w (St w r t) j ∧ (St w r t).done j = true := by
  obtain ⟨T, hT⟩ := spread H hk
  have hall : ∀ j, ∃ u, (St w r u).done j = true := by
    intro b
    obtain ⟨c, hc, hf⟩ := gets_free H b T
    obtain ⟨l, hl, -, -, hp, -⟩ := next_look H hf
    obtain ⟨m, hm, -, -, -, -, k5⟩ := carried H hp
    have hl' := hT l (by omega)
    obtain ⟨a, ha⟩ := exists_nbr H.hw b
    have hD : HasD w (St w r l) b := ⟨a, ha, (hl' a).1⟩
    have hS : Stl w (St w r l) b := by
      intro j hj h1
      by_cases hlf : Lf w j
      · exact Or.inl hlf
      · right
        unfold Lf at hlf
        push Not at hlf
        obtain ⟨x, y, h2, h3, h4⟩ := hlf
        by_cases hx : x = b
        · exact ⟨y, fun e => h4 (hx.trans e.symm), h3, (hl' y).1⟩
        · exact ⟨x, hx, h2, (hl' x).1⟩
    have hd1 := ch_dec H l b
    have ht : Takes w (St w r l) b 1 (ch w r l b) := by
      generalize ch w r l b = p at hd1
      cases hd1 with
      | d1 _ _ h => exact h
      | d0 _ h => exact absurd hS h
      | com h => exact absurd hD h
      | far0 h => exact absurd hD h
      | far1 h => exact absurd hD h
      | lf1 _ h => exact absurd (SeesD.of_hasD hD) h
      | lf0 _ h => exact absurd (SeesD.of_hasD hD) h
      | ero _ h => exact absurd (SeesD.of_hasD hD) h
      | fin _ h => exact absurd (SeesD.of_hasD hD) h
      | cert _ _ h => exact absurd (SeesD.of_hasD hD) h
      | rest _ h => exact absurd (SeesD.of_hasD hD) h
      | le _ _ h => exact absurd (SeesD.of_hasD hD) h
      | bk0 _ h => exact absurd (SeesD.of_hasD hD) h
      | bk _ h => exact absurd (SeesD.of_hasD hD) h
    have hh := ht.2.2.2.2 fun j _ => ⟨(hl' j).1, (invD H l).cont j (hl' j).1⟩
    rcases k5 with ⟨y, h2, -⟩ | ⟨-, -, h2⟩
    · rcases ht.2.1 with h | h <;> rw [h] at h2 <;> cases h2
    · exact ⟨m + 1, by rw [h2, hh, Bool.or_true]⟩
  choose f hf using hall
  exact ⟨max T (Finset.univ.sup f), fun t ht j => ⟨hT t (le_trans (le_max_left _ _) ht) j,
    done_mono tri false w r j (((Finset.le_sup (f := f) (Finset.mem_univ j)).trans
      (le_max_right _ _)).trans ht) (hf j)⟩⟩

/-! ## The third colour -/

/-- A pending action that takes `c0`, or erodes. -/
def Act' (p : Act 3 Node) : Prop := p.recolour = some 0 ∨ ∃ q, p = ⟨some 2, .expand q, false⟩

/-- A particle that is no leaf has decided to take the third colour for good. -/
def Cmt (w : MatterInstance) (s : CState (Fin w.n) 3) (j : Fin w.n) : Prop :=
  ¬ Lf w j ∧ ∃ p, s.pending j = some p ∧ p.recolour = some 2 ∧ Hm s j p

/-- Shapes and colours of the particles that are no leaves: with the third colour contracted (decided)
or expanded toward such a particle (eroded), otherwise contracted or expanded toward a leaf. -/
structure ShI (w : MatterInstance) (s : CState (Fin w.n) 3) : Prop where
  two : ∀ j, ¬ Lf w j → s.colour j = 2 → Cont s j ∨
    ∃ q, Nb w j q ∧ ¬ Lf w q ∧ (s.shape j).tail = some (hd w q)
  raw : ∀ j, ¬ Lf w j → s.colour j ≠ 2 → Cont s j ∨ OnLf w s j
  pnd : ∀ j p, s.pending j = some p → Act' p → s.colour j ≠ 2

theorem Dec.act_spec {s : CState (Fin w.n) 3} {i : Fin w.n} {p : Act 3 Node} (h : Dec w s i p)
    (ha : Act' p) : ¬ Lf w i ∧ (Cont s i ∨ OnLf w s i) := by
  have hT : ∀ c, c ≠ 0 → Takes w s i c p → False := by
    intro c hc h
    rcases ha with e | ⟨q, e⟩
    · rw [h.1] at e; exact hc (Option.some.inj e)
    · rcases h.2.1 with h | h <;> rw [e] at h <;> cases h
  have hI : ¬ Act' (idle : Act 3 Node) := by
    rintro (e | ⟨q, e⟩) <;> cases e
  cases h with
  | d1 _ _ h => exact (hT 1 (by decide) h).elim
  | com _ _ h => exact (hT 2 (by decide) h).elim
  | fin _ _ _ _ _ h => exact (hT 2 (by decide) h).elim
  | d0 => exact absurd ha hI
  | far1 => exact absurd ha hI
  | lf0 => exact absurd ha hI
  | ero => exact absurd ha hI
  | bk0 => exact absurd ha hI
  | lf1 => rcases ha with e | ⟨q, e⟩ <;> cases e
  | far0 _ _ _ h1 h2 => exact ⟨h2, Or.inl h1⟩
  | cert _ _ _ h1 h2 => exact ⟨h1, Or.inl h2⟩
  | rest _ _ h1 h2 => exact ⟨h1, Or.inl h2⟩
  | le _ _ _ h1 h2 => exact ⟨h1, Or.inl h2⟩
  | bk _ _ h1 _ h2 => exact ⟨h1, Or.inr h2⟩

/-- A particle without the third colour, or with it and decided. -/
theorem ShI.home {s : CState (Fin w.n) 3} (hw : CAdmits w) (hS : ShI w s) {i : Fin w.n}
    (h1 : ¬ Lf w i) (h2 : Cont s i ∨ OnLf w s i) : s.colour i ≠ 2 ∨ Com w s i := by
  by_cases h : s.colour i = 2
  · right
    rcases h2 with h2 | ⟨j, h3, h4, h5⟩
    · exact ⟨h1, h2, h⟩
    · rcases hS.two i h1 h with h2 | ⟨q, k1, k2, k3⟩
      · exact ⟨h1, h2, h⟩
      · rw [h5] at k3
        exact absurd (hd_inj hw (Option.some.inj k3) ▸ h4) k2
  · exact Or.inl h

theorem ShI.next {s s' : CState (Fin w.n) 3} (hw : CAdmits w) (hb : Base w s) (hS : ShI w s)
    (h : Tr w s s') (hc : ∀ i p, Dec w s i p → Com w s i → ¬ Act' p) : ShI w s' := by
  have key : ∀ j, ¬ Lf w j →
      (s'.colour j = 2 → Cont s' j ∨ ∃ q, Nb w j q ∧ ¬ Lf w q ∧ (s'.shape j).tail = some (hd w q)) ∧
      (s'.colour j ≠ 2 → Cont s' j ∨ OnLf w s' j) := by
    intro j hj
    have old : s'.shape j = s.shape j → s'.colour j = s.colour j →
      (s'.colour j = 2 → Cont s' j ∨ ∃ q, Nb w j q ∧ ¬ Lf w q ∧ (s'.shape j).tail = some (hd w q)) ∧
      (s'.colour j ≠ 2 → Cont s' j ∨ OnLf w s' j) := by
      intro e1 e2
      unfold Cont OnLf
      rw [e1, e2]
      exact ⟨hS.two j hj, hS.raw j hj⟩
    rcases part h j with ⟨e1, e2, -⟩ | ⟨p, hp, -, hs, hcol, -⟩
    · exact old e1 e2
    · cases hb.pend j p hp with
      | idle e => subst e; exact old hs.idle hcol
      | one e hm => exact ⟨fun _ => Or.inl (hs.hm hm), fun _ => Or.inl (hs.hm hm)⟩
      | com e hm => exact ⟨fun _ => Or.inl (hs.hm hm), fun _ => Or.inl (hs.hm hm)⟩
      | leaf h => exact absurd h hj
      | stay0 _ h1 e =>
        subst e
        have : Cont s' j := hs.hm (Or.inl ⟨rfl, h1⟩)
        exact ⟨fun _ => Or.inl this, fun _ => Or.inl this⟩
      | back0 _ e =>
        subst e
        have : Cont s' j := hs.hm (Or.inr rfl)
        exact ⟨fun _ => Or.inl this, fun _ => Or.inl this⟩
      | cert k _ _ h2 h3 e =>
        subst e
        refine ⟨fun h => ?_, fun _ => Or.inr ⟨k, h2, h3, ?_⟩⟩
        · rw [hcol] at h; exact absurd h (show (0 : Fin 3) ≠ 2 by decide)
        · rcases hs with ⟨h, -⟩ | ⟨h, -⟩ | ⟨y, h, -, h', -⟩ <;> cases h
          rw [h']
      | ero k _ _ h2 h3 e =>
        subst e
        refine ⟨fun _ => Or.inr ⟨k, h2, h3, ?_⟩, fun h => absurd hcol h⟩
        rcases hs with ⟨h, -⟩ | ⟨h, -⟩ | ⟨y, h, -, h', -⟩ <;> cases h
        rw [h']
  refine ⟨fun j hj => (key j hj).1, fun j hj => (key j hj).2, fun j p hp ha => ?_⟩
  obtain ⟨-, e, hp' | ⟨hd', -⟩⟩ := pend h hp
  · rw [e]; exact hS.pnd j p hp' ha
  · rw [e]
    obtain ⟨h1, h2⟩ := hd'.act_spec ha
    exact (hS.home hw h1 h2).resolve_right fun h => hc j p hd' h ha

theorem shI_zero (H : Ctx w r) : ShI w (St w r 0) :=
  ⟨fun j _ _ => Or.inl (init_cont H.hw j), fun j _ _ => Or.inl (init_cont H.hw j),
    fun j p hp => by cases hp⟩

/-- Nobody has decided for the third colour. -/
def NC (w : MatterInstance) (s : CState (Fin w.n) 3) : Prop := ∀ j, ¬ Com w s j ∧ ¬ Cmt w s j

theorem com_new {s s' : CState (Fin w.n) 3} (hb : Base w s) (h : Tr w s s') {j : Fin w.n}
    (hj : Com w s' j) : Com w s j ∨ Cmt w s j := by
  obtain ⟨h1, h2, h3⟩ := hj
  rcases part h j with ⟨e1, e2, -⟩ | ⟨p, hp, -, hs, hcol, -⟩
  · left; unfold Com Cont at *; rw [e1] at h2; rw [e2] at h3; exact ⟨h1, h2, h3⟩
  · rw [hcol] at h3
    cases hb.pend j p hp with
    | idle e =>
      subst e
      left
      refine ⟨h1, ?_, h3⟩
      unfold Cont at *; rw [hs.idle] at h2; exact h2
    | one e => rw [e] at h3; exact absurd h3 (show (1 : Fin 3) ≠ 2 by decide)
    | com e hm => exact Or.inr ⟨h1, p, hp, e, hm⟩
    | leaf h => exact absurd h h1
    | stay0 _ _ e => subst e; exact absurd h3 (show (0 : Fin 3) ≠ 2 by decide)
    | back0 _ e => subst e; exact absurd h3 (show (0 : Fin 3) ≠ 2 by decide)
    | cert k _ _ _ _ e => subst e; exact absurd h3 (show (0 : Fin 3) ≠ 2 by decide)
    | ero k _ _ _ _ e =>
      subst e
      unfold Cont at h2
      rcases hs with ⟨h, -⟩ | ⟨h, -⟩ | ⟨y, h, -, h', -⟩ <;> cases h
      rw [h'] at h2; cases h2

/-- A decision for the third colour. -/
theorem Dec.cmt {s : CState (Fin w.n) 3} {i : Fin w.n} {p : Act 3 Node} (h : Dec w s i p)
    (h1 : ¬ Lf w i) (h2 : p.recolour = some 2) (h3 : Hm s i p) : HasCom w s i ∨
      (¬ SeesD w s i ∧ (Cont s i ∨ OnLf w s i) ∧ LocFinal (Cs w s i) (hd w i)) := by
  cases h with
  | com _ h => exact Or.inl h
  | fin _ h4 _ h5 h6 => exact Or.inr ⟨h4, h5, h6⟩
  | d1 _ _ h => rw [h.1] at h2; cases h2
  | lf1 _ _ h => exact absurd h h1
  | le q => rcases h3 with ⟨h, -⟩ | h <;> cases h
  | _ => cases h2

theorem cmt_new {s s' : CState (Fin w.n) 3} (h : Tr w s s') {j : Fin w.n} (hj : Cmt w s' j) :
    Cmt w s j ∨ (s.pending j = none ∧ s'.shape = s.shape ∧ s'.colour = s.colour ∧
      (∀ k, k ≠ j → s'.pending k = s.pending k) ∧ (HasCom w s j ∨
      (¬ SeesD w s j ∧ (Cont s j ∨ OnLf w s j) ∧ LocFinal (Cs w s j) (hd w j)))) := by
  obtain ⟨h1, p, h2, h3, h4⟩ := hj
  obtain ⟨e, -, hp | ⟨hd', e1, e2, e3, e4⟩⟩ := pend h h2
  · exact Or.inl ⟨h1, p, hp, h3, h4.congr e.symm⟩
  · exact Or.inr ⟨e3, e1, e2, e4, hd'.cmt h1 h3 (h4.congr e.symm)⟩

theorem nc_zero : NC w (St w r 0) := by
  refine fun j => ⟨fun h => ?_, fun ⟨_, p, hp, _⟩ => by cases hp⟩
  have := h.2.2
  rw [init_colour] at this
  split at this <;> exact absurd this (by decide)

/-- Up to time `t` nobody has decided for the third colour. -/
def NCt (w : MatterInstance) (r : Silbot.Run (Fin w.n)) (t : ℕ) : Prop := ∀ u ≤ t, NC w (St w r u)

theorem NCt.mono {t u : ℕ} (h : NCt w r t) (hu : u ≤ t) : NCt w r u := fun v hv => h v (hv.trans hu)

theorem shI (H : Ctx w r) {t : ℕ} (hN : NCt w r t) : ShI w (St w r t) := by
  induction t with
  | zero => exact shI_zero H
  | succ t ih =>
    exact (ih (hN.mono (by omega))).next H.hw (base H t) (tr H t)
      fun i p _ h => absurd h (hN t (by omega) i).1

/-- The nodes whose particle never had the third colour up to time `t`. -/
def Ec (w : MatterInstance) (r : Silbot.Run (Fin w.n)) (t : ℕ) : Set Node :=
  {x | ∃ i, hd w i = x ∧ ∀ u ≤ t, (St w r u).colour i ≠ 2}

theorem mem_Ec (H : Ctx w r) {t : ℕ} {i : Fin w.n} :
    hd w i ∈ Ec w r t ↔ ∀ u ≤ t, (St w r u).colour i ≠ 2 := by
  constructor
  · rintro ⟨j, h1, h2⟩
    rw [← hd_inj H.hw h1]; exact h2
  · exact fun h => ⟨i, rfl, h⟩

/-- Without the third colour now: never had it, or permanent `c1`. -/
theorem never2 (H : Ctx w r) {t : ℕ} (hS : ∀ u ≤ t, ShI w (St w r u)) {i : Fin w.n}
    (h1 : (St w r t).colour i ≠ 2) (h2 : ¬ Perm w (St w r t) i) :
    ∀ u ≤ t, (St w r u).colour i ≠ 2 := by
  induction t with
  | zero => intro u hu; rw [Nat.le_zero.1 hu]; exact h1
  | succ t ih =>
    have h2' : ¬ Perm w (St w r t) i := fun h => h2 ((invD H t).perm (tr H t) h)
    have h1' : (St w r t).colour i ≠ 2 := by
      intro h0
      rcases part (tr H t) i with ⟨-, e, -⟩ | ⟨p, hp, -, -, hcol, -⟩
      · exact h1 (e.trans h0)
      · rw [hcol, h0] at h1
        have hk := (base H t).pend i p hp
        have hS' := (hS t (by omega)).pnd i p hp
        cases hr : p.recolour with
        | none => rw [hr] at h1; exact h1 rfl
        | some c =>
          rw [hr] at h1 hcol
          have hc : c = 0 ∨ c = 1 := by
            have h1 : c ≠ 2 := h1
            exact (by decide : ∀ c : Fin 3, c ≠ 2 → c = 0 ∨ c = 1) c h1
          rcases hc with rfl | rfl
          · exact hS' (Or.inl hr) h0
          · obtain ⟨j, k1, k2⟩ := (invD H t).src i p hp hr
            exact h2 ⟨hcol, Or.inr ⟨j, k1, ((invD H t).perm (tr H t) k2).1⟩⟩
    intro u hu
    rcases Nat.lt_or_ge u (t + 1) with h | h
    · exact ih (fun v hv => hS v (by omega)) h1' h2' u (by omega)
    · rw [le_antisymm hu h]; exact h1

/-- How a particle gets the third colour before the first decision. -/
theorem to2 (H : Ctx w r) {t : ℕ} (hN : NCt w r t) {i : Fin w.n} (h1 : (St w r t).colour i ≠ 2)
    (h2 : (St w r (t + 1)).colour i = 2) : ∃ l < t, ¬ SeesD w (St w r l) i ∧
      ¬ LocFinal (Cs w (St w r l) i) (hd w i) ∧
      (∀ j, j ≠ i → (St w r (t + 1)).colour j = (St w r t).colour j) ∧
      ((Lf w i ∧ ∃ q, Nb w i q ∧ ¬ Cont (St w r l) q) ∨
        (¬ Lf w i ∧ (∀ j, ¬ RawLf w (St w r l) i j) ∧ ∃ q, Nb w i q ∧ ¬ Lf w q ∧
          hd w q ∈ targets (Cs w (St w r l) i) (hd w i) ∧
          ((St w r (t + 1)).shape i).tail = some (hd w q) ∧
          ¬ edgeOccupied (St w r t).shape (hd w i) (hd w q))) := by
  rcases part (tr H t) i with ⟨-, e, -⟩ | ⟨p, hp, -, hs, hcol, -, ho⟩
  · exact absurd (e.symm.trans h2) h1
  have hr : p.recolour = some 2 := by
    rw [hcol] at h2
    cases hc : p.recolour with
    | none => rw [hc] at h2; exact absurd h2 h1
    | some c => rw [hc] at h2; exact congrArg some h2
  have hk := (base H t).pend i p hp
  obtain ⟨l, hl, hd', hsh, -⟩ := pend_dec H hp
  refine ⟨l, hl, ?_⟩
  have ho' : ∀ j, j ≠ i → (St w r (t + 1)).colour j = (St w r t).colour j := fun j hj => (ho j hj).2.1
  cases hd' with
  | d1 _ _ h => rw [h.1] at hr; cases hr
  | com _ h => obtain ⟨j, -, h⟩ := h; exact absurd h (hN l hl.le j).1
  | fin _ _ h _ _ h' => exact absurd ⟨h, p, hp, hr, h'.hm.congr hsh⟩ (hN t le_rfl i).2
  | lf1 _ h3 h4 h5 h6 => exact ⟨h3, h6, ho', Or.inl ⟨h4, h5⟩⟩
  | le q _ h3 h4 h5 h6 h7 =>
    refine ⟨h3, h7.2.1, ho', Or.inr ⟨h4, h6, ?_⟩⟩
    cases hk with
    | ero j _ _ k1 k2 e =>
      cases e
      refine ⟨j, k1, k2, h7, ?_⟩
      rcases hs with ⟨h, -⟩ | ⟨h, -⟩ | ⟨y, h, -, h', h''⟩ <;> cases h
      exact ⟨by rw [h'], h''⟩
    | idle e => cases e
    | one e => cases e
    | com _ e => rcases e with ⟨e, -⟩ | e <;> cases e
    | leaf _ e => cases e
    | stay0 _ _ e => cases e
    | back0 _ e => cases e
    | cert _ _ _ _ _ e => cases e
  | _ => cases hr

/-- The first time with the third colour. -/
theorem first2 (H : Ctx w r) {t : ℕ} {i : Fin w.n} (h : hd w i ∉ Ec w r t) : ∃ u < t,
    (∀ v ≤ u, (St w r v).colour i ≠ 2) ∧ (St w r (u + 1)).colour i = 2 := by
  rw [mem_Ec H] at h
  push Not at h
  have hex : ∃ u, (St w r u).colour i = 2 := ⟨h.choose, h.choose_spec.2⟩
  have hle : Nat.find hex ≤ t := (Nat.find_min' hex h.choose_spec.2).trans h.choose_spec.1
  have hsp := Nat.find_spec hex
  have hmin := fun v => Nat.find_min hex (m := v)
  generalize Nat.find hex = m at *
  cases m with
  | zero => rw [init_colour] at hsp; split at hsp <;> exact absurd hsp (by decide)
  | succ m => exact ⟨m, by omega, fun v hv => hmin v (by omega), hsp⟩

/-- As long as a leaf is without the third colour, so is its neighbour. -/
theorem leaf_nbr (H : Ctx w r) {t : ℕ} (hN : NCt w r t) {l q : Fin w.n} (hl : Lf w l) (hq : Nb w l q)
    (h : hd w l ∈ Ec w r t) : hd w q ∈ Ec w r t := by
  by_contra hn
  obtain ⟨u, hu, h1, h2⟩ := first2 H hn
  obtain ⟨m, hm, -, -, -, ⟨h3, -⟩ | ⟨-, h3, -⟩⟩ := to2 H (hN.mono hu.le) (h1 u le_rfl) h2
  · exact not_lf H hq hl h3
  · exact h3 l ⟨hq.symm, hl, (mem_Ec H).1 h m (by omega)⟩

theorem Ec_anti {t u : ℕ} (h : t ≤ u) : Ec w r u ⊆ Ec w r t := by
  rintro x ⟨i, h1, h2⟩
  exact ⟨i, h1, fun v hv => h2 v (hv.trans h)⟩

/-- What a particle without `c1` in sight sees is the set `Ec`. -/
theorem Cs_ball (H : Ctx w r) {t : ℕ} (hN : NCt w r t) {i : Fin w.n} (hi : hd w i ∈ Ec w r t)
    (hD : ¬ SeesD w (St w r t) i) :
    ∀ x ∈ Ball2 (hd w i), (x ∈ Cs w (St w r t) i ↔ x ∈ Ec w r t) := by
  intro x hx
  constructor
  · rintro ⟨j, rfl, h⟩
    by_cases hj : j = i
    · rw [hj]; exact hi
    · refine (mem_Ec H).2 (never2 H (fun u hu => shI H (hN.mono hu)) (h.resolve_left hj) ?_)
      exact fun h => hD ⟨j, ⟨hj, hx⟩, h.1⟩
  · rintro ⟨j, rfl, h⟩
    exact ⟨j, rfl, Or.inr (h t le_rfl)⟩

theorem locFinal_congr {C C' : Set Node} {p : Node} (h : ∀ x ∈ Ball2 p, (x ∈ C ↔ x ∈ C')) :
    LocFinal C p ↔ LocFinal C' p :=
  ⟨fun hC x hx y hy => hC x ⟨(h x hx.2).2 hx.1, hx.2⟩ y ⟨(h y hy.2).2 hy.1, hy.2⟩,
    fun hC x hx y hy => hC x ⟨(h x hx.2).1 hx.1, hx.2⟩ y ⟨(h y hy.2).1 hy.1, hy.2⟩⟩

/-- Before the first decision the sets `Ec` form a trace of stale leader election steps; the leaves
are eroded toward their only neighbour. -/
theorem Ec_step (H : Ctx w r) {u : ℕ} (hN : NCt w r u) : Ec w r (u + 1) = Ec w r u ∨
    ∃ i q l, l ≤ u ∧ hd w i ∈ Ec w r u ∧ Ec w r (u + 1) = Ec w r u \ {hd w i} ∧ Nb w i q ∧
      hd w q ∈ targets (Ec w r l) (hd w i) ∧ ¬ Lf w q ∧ (Lf w i ∨ (¬ Lf w i ∧
        ((St w r (u + 1)).shape i).tail = some (hd w q) ∧
        ¬ edgeOccupied (St w r u).shape (hd w i) (hd w q))) := by
  by_cases hall : ∀ i, hd w i ∈ Ec w r u → (St w r (u + 1)).colour i ≠ 2
  · left
    refine Set.Subset.antisymm (Ec_anti (Nat.le_succ u)) ?_
    rintro x ⟨i, rfl, h2⟩
    refine ⟨i, rfl, fun v hv => ?_⟩
    rcases Nat.lt_or_ge v (u + 1) with h | h
    · exact h2 v (by omega)
    · rw [le_antisymm hv h]; exact hall i ((mem_Ec H).2 h2)
  · right
    push Not at hall
    obtain ⟨i, hi, h2⟩ := hall
    obtain ⟨l, hl, k1, k2, k3, k4⟩ := to2 H hN ((mem_Ec H).1 hi u le_rfl) h2
    have hil := Ec_anti hl.le hi
    have hball := Cs_ball H (hN.mono hl.le) hil k1
    have hset : Ec w r (u + 1) = Ec w r u \ {hd w i} := by
      ext x
      constructor
      · rintro ⟨j, rfl, h⟩
        refine ⟨(mem_Ec H).2 fun v hv => h v (by omega), fun e => ?_⟩
        rw [hd_inj H.hw e] at h
        exact h _ le_rfl h2
      · rintro ⟨⟨j, rfl, h⟩, hne⟩
        have hji : j ≠ i := fun e => hne (by rw [e]; rfl)
        refine (mem_Ec H).2 fun v hv => ?_
        rcases Nat.lt_or_ge v (u + 1) with h' | h'
        · exact h v (by omega)
        · rw [le_antisymm hv h', k3 j hji]; exact h u le_rfl
    rw [locFinal_congr hball] at k2
    rcases k4 with ⟨h3, q, h4, -⟩ | ⟨h3, -, q, h4, h5, h6, h7, h8⟩
    · refine ⟨i, q, l, hl.le, hi, hset, h4, ?_, not_lf H h4 h3, Or.inl h3⟩
      have hqE := leaf_nbr H (hN.mono hl.le) h3 h4 hil
      obtain ⟨d, hd'⟩ := id h4
      refine ⟨hil, k2, Or.inl ⟨d, Or.inl ?_, ⟨hqE, h4⟩⟩⟩
      ext x
      constructor
      · rintro ⟨⟨j, rfl, -⟩, h⟩
        rw [h3 j q h h4]; exact hd'
      · rintro rfl
        exact ⟨by rw [← hd']; exact hqE, d, rfl⟩
    · exact ⟨i, q, l, hl.le, hi, hset, h4, by rw [← Qtbc.targets_congr hball]; exact h6, h5,
        Or.inr ⟨h3, h7, h8⟩⟩

theorem Ec_zero (H : Ctx w r) : Ec w r 0 = contractedSet w.init := by
  ext x
  constructor
  · rintro ⟨i, h, -⟩
    exact ⟨i, h, init_cont H.hw i⟩
  · rintro ⟨i, h, -⟩
    refine ⟨i, h, fun u hu => ?_⟩
    rw [Nat.le_zero.1 hu, init_colour]; split <;> decide

/-! ### With a permanent `c1` nobody decides for the third colour -/

theorem perm_nbr (H : Ctx w r) {k y : Fin w.n} (hk : Perm w (St w r 0) k) (hy : Nb w k y) (t : ℕ) :
    (St w r t).colour y ≠ 2 ∧ Calm (St w r t) y := by
  induction t with
  | zero =>
    refine ⟨?_, fun p hp => by cases hp⟩
    rw [init_colour]; split <;> decide
  | succ t ih =>
    obtain ⟨i1, i2⟩ := ih
    refine ⟨?_, fun p hp => ?_⟩
    · rcases part (tr H t) y with ⟨-, e, -⟩ | ⟨p, hp, -, -, hc, -⟩
      · rw [e]; exact i1
      · rw [hc]
        rcases i2 p hp with rfl | ⟨h2, -⟩
        · exact i1
        · rw [h2]; exact (by decide : (1 : Fin 3) ≠ 2)
    · obtain ⟨e1, -, hp' | ⟨hd', -⟩⟩ := pend (tr H t) hp
      · exact calm_look (i2 p hp') e1
      · exact calm_look (hd'.ofD ⟨k, hy.symm, (perm_mono H (Nat.zero_le t) hk).1⟩) e1

theorem no_commit (H : Ctx w r) {k : Fin w.n} (hk : Perm w (St w r 0) k) (t : ℕ) : NCt w r t := by
  induction t with
  | zero => intro u hu; rw [Nat.le_zero.1 hu]; exact nc_zero
  | succ t ih =>
    intro u hu
    rcases Nat.lt_or_ge u (t + 1) with h | h
    · exact ih u (by omega)
    rw [le_antisymm hu h]
    have hN := ih t le_rfl
    intro j
    refine ⟨fun h => (com_new (base H t) (tr H t) h).elim (hN j).1 (hN j).2, fun h => ?_⟩
    rcases cmt_new (tr H t) h with h' | ⟨-, -, -, -, ⟨m, -, h'⟩ | ⟨h1, h2, h3⟩⟩
    · exact (hN j).2 h'
    · exact (hN m).1 h'
    have hS := shI H ih
    have hj2 := (hS.home H.hw h.1 h2).resolve_right (hN j).1
    have hjP : ¬ Perm w (St w r t) j := fun hp => hp.2.elim h.1 fun h => h1 (SeesD.of_hasD h)
    have hjE : hd w j ∈ Ec w r t :=
      (mem_Ec H).2 (never2 H (fun u hu => shI H (ih.mono hu)) hj2 hjP)
    have hkt := fun u => (perm_mono H (Nat.zero_le u) hk)
    have hkE : hd w k ∈ Ec w r t := (mem_Ec H).2 fun u _ => by rw [(hkt u).1]; decide
    have hconn : ConnectedShape (Ec w r (min t t)) := by
      refine Qtbc.stale_connected (C := fun a => Ec w r (min a t)) ?_ ?_ ?_ t
      · simp only [Nat.zero_min]
        rw [Ec_zero H]; exact occ_conn H.hw
      · intro a
        rcases Nat.lt_or_ge a t with ha | ha
        · rw [Nat.min_eq_left (show a + 1 ≤ t from ha), Nat.min_eq_left ha.le]
          rcases Ec_step H (ih.mono ha.le) with h | ⟨i, q, l, g1, g2, g3, -, g4, -⟩
          · exact Or.inl h
          · exact Or.inr ⟨_, _, l, g1, g2, g3, by rw [Nat.min_eq_left (by omega)]; exact g4⟩
        · left
          rw [Nat.min_eq_right (by omega), Nat.min_eq_right ha]
      · exact fun a => ⟨_, Ec_anti (Nat.min_le_right a t) hkE⟩
    rw [Nat.min_self] at hconn
    have hF : Final (Ec w r t) := by
      by_contra hF
      exact ex_not_locFinal hconn hF hjE ((locFinal_congr (Cs_ball H ih hjE h1)).1 h3)
    have hkj : k ≠ j := by rintro rfl; exact hjP (hkt t)
    exact h1 (SeesD.of_hasD ⟨k, hF.2 _ hjE _ hkE fun e => hkj (hd_inj H.hw e).symm, (hkt t).1⟩)

/-! ## No permanent `c1`: the leader election ends with a decision -/

section None
variable (H : Ctx w r) (hP : ∀ j, ¬ Perm w (St w r 0) j)
include H hP

theorem no_perm (t : ℕ) : ∀ j, ¬ Perm w (St w r t) j := by
  induction t with
  | zero => exact hP
  | succ t ih =>
    have old : ∀ j, (St w r (t + 1)).colour j = 1 → (St w r t).colour j = 1 := by
      intro j h
      by_contra h0
      obtain ⟨⟨p, h1, h2⟩, -⟩ := InvD.new (base H t) (tr H t) h h0
      obtain ⟨m, -, h3⟩ := (invD H t).src j p h1 h2
      exact ih m h3
    rintro j ⟨h1, h2⟩
    refine ih j ⟨old j h1, h2.imp id ?_⟩
    rintro ⟨k, h3, h4⟩
    exact ⟨k, h3, old k h4⟩

theorem no_one {t : ℕ} {i : Fin w.n} {p : Act 3 Node} (h : (St w r t).pending i = some p) :
    p.recolour ≠ some 1 := by
  intro h1
  obtain ⟨m, -, h3⟩ := (invD H t).src i p h h1
  exact no_perm H hP t m h3

theorem old_one {t : ℕ} {j : Fin w.n} (h : (St w r (t + 1)).colour j = 1) :
    (St w r t).colour j = 1 := by
  by_contra h0
  obtain ⟨⟨p, h1, h2⟩, -⟩ := InvD.new (base H t) (tr H t) h h0
  exact no_one H hP h1 h2

theorem two_step {t : ℕ} (hS : ShI w (St w r t)) {i : Fin w.n} (h : (St w r t).colour i = 2) :
    (St w r (t + 1)).colour i = 2 := by
  rcases part (tr H t) i with ⟨-, e, -⟩ | ⟨p, hp, -, -, hcol, -⟩
  · exact e.trans h
  · rw [hcol]
    cases hr : p.recolour with
    | none => exact h
    | some c =>
      have h1 : c ≠ 1 := fun e => no_one H hP hp (by rw [hr, e])
      have h0 : c ≠ 0 := fun e => hS.pnd i p hp (Or.inl (by rw [hr, e])) h
      exact (by decide : ∀ c : Fin 3, c ≠ 1 → c ≠ 0 → c = 2) c h1 h0

theorem ero_step {t : ℕ} (hN : NCt w r t) {i : Fin w.n} (hi : ¬ Lf w i)
    (h : (St w r t).colour i = 2) : (St w r (t + 1)).shape i = (St w r t).shape i := by
  have hS := shI H hN
  rcases part (tr H t) i with ⟨e, -⟩ | ⟨p, hp, -, hs, -⟩
  · exact e
  · cases (base H t).pend i p hp with
    | idle e => subst e; exact hs.idle
    | one e => exact absurd e (no_one H hP hp)
    | com e hm => exact absurd ⟨hi, p, hp, e, hm⟩ (hN t le_rfl i).2
    | leaf h => exact absurd h hi
    | stay0 _ _ e => exact absurd h (hS.pnd i p hp (Or.inl (by rw [e])))
    | back0 _ e => exact absurd h (hS.pnd i p hp (Or.inl (by rw [e])))
    | cert _ _ _ _ _ e => exact absurd h (hS.pnd i p hp (Or.inl (by rw [e])))
    | ero _ _ _ _ _ e => exact absurd h (hS.pnd i p hp (Or.inr ⟨_, e⟩))

theorem ero_keep {a n : ℕ} (hN : NCt w r (a + n)) {i : Fin w.n} (hi : ¬ Lf w i)
    (h : (St w r a).colour i = 2) : (St w r (a + n)).shape i = (St w r a).shape i ∧
      (St w r (a + n)).colour i = 2 := by
  induction n with
  | zero => exact ⟨rfl, h⟩
  | succ n ih =>
    obtain ⟨i1, i2⟩ := ih (hN.mono (by omega))
    have hN' : NCt w r (a + n) := hN.mono (by omega)
    exact ⟨(ero_step H hP hN' hi i2).trans i1, two_step H hP (shI H hN') i2⟩

/-- Before the first decision the particles without the third colour are simply connected. -/
theorem good_before {t : ℕ} (hN : NCt w r t) : Good (Ec w r t) := by
  have hG0 : Good (Ec w r 0) := by
    rw [Ec_zero H]
    refine ⟨(Set.finite_range (hd w)).subset ?_, ?_, by rw [Qtbc.occ_eq H.hw]; exact H.hw.2.2.2⟩
    · rintro x ⟨i, h, -⟩; exact ⟨i, h⟩
    · exact ⟨_, ⟨0, by have := H.hn; omega⟩, rfl, init_cont H.hw _⟩
  let T : Node → Option Node := fun x =>
    if h : ∃ i, hd w i = x then
      (if Lf w h.choose then some (hd w (exists_nbr H.hw h.choose).choose)
        else ((St w r t).shape h.choose).tail) else none
  have hT : ∀ i, T (hd w i) = if Lf w i then some (hd w (exists_nbr H.hw i).choose)
      else ((St w r t).shape i).tail := by
    intro i
    have h : ∃ j, hd w j = hd w i := ⟨i, rfl⟩
    have e : h.choose = i := hd_inj H.hw h.choose_spec
    change (if h : ∃ j, hd w j = hd w i then _ else none) = _
    rw [dite_eq_left h]
    simp only [e]
  have key := stale_safe (C := fun a => Ec w r (min a t)) (T := T) ?_ ?_ t
  · simp only [Nat.min_self] at key; exact key
  · simp only [Nat.zero_min]; exact hG0
  · intro a
    beta_reduce
    rcases Nat.lt_or_ge a t with ha | ha
    · rw [Nat.min_eq_left (show a + 1 ≤ t from ha), Nat.min_eq_left ha.le]
      rcases Ec_step H (hN.mono ha.le) with h | ⟨i, q, l, h1, h2, h3, h4, h5, h6, h7⟩
      · exact Or.inl h
      · refine Or.inr ⟨_, hd w q, l, h1, h2, h3, ?_, by rw [Nat.min_eq_left (by omega)]; exact h5, ?_⟩
        · rw [hT]
          rcases h7 with h7 | ⟨h7, h8, -⟩
          · rw [ite_eq_left h7]
            congr 2
            exact h7 _ _ (exists_nbr H.hw i).choose_spec h4
          · rw [ite_eq_right h7]
            obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show a + 1 ≤ t from ha)
            have hc : (St w r (a + 1)).colour i = 2 := by
              by_contra hc
              have : hd w i ∈ Ec w r (a + 1) := (mem_Ec H).2
                (never2 H (fun u hu => shI H (hN.mono (hu.trans ha))) hc (no_perm H hP _ i))
              rw [h3] at this
              exact this.2 rfl
            have := (ero_keep H hP (a := a + 1) (n := n) (hN.mono hn.ge) h7 hc).1
            rw [hn, this, h8]
        · rintro ⟨hqE, hTq⟩
          rcases h7 with h7 | ⟨h7, -, h9⟩
          · exact hqE (leaf_nbr H (hN.mono ha.le) h7 h4 h2)
          · rw [hT, ite_eq_right h6] at hTq
            have hc : (St w r a).colour q = 2 := by
              by_contra hc
              exact hqE ((mem_Ec H).2
                (never2 H (fun u hu => shI H (hN.mono (hu.trans ha.le))) hc (no_perm H hP _ q)))
            obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le ha.le
            have := (ero_keep H hP (a := a) (n := n) (hN.mono hn.ge) h6 hc).1
            rw [hn, this] at hTq
            exact h9 ⟨q, Or.inr ⟨(base H a).heads q, hTq⟩⟩
    · left
      rw [Nat.min_eq_right (by omega), Nat.min_eq_right ha]

/-- **Somebody decides for the third colour.** -/
theorem decides : ∃ t, ¬ NC w (St w r t) := by
  by_contra hno
  push Not at hno
  have hN : ∀ t, NCt w r t := fun t u _ => hno u
  have hS := fun t => shI H (hN t)
  obtain ⟨T0, hT0⟩ := no_lone H
  have hone : ∀ t ≥ T0, ∀ j, (St w r t).colour j ≠ 1 := fun t ht j h =>
    hT0 t ht j ⟨h, no_perm H hP t j⟩
  let I : Fin w.n → Prop := fun i => ∀ u, (St w r u).colour i ≠ 2
  have hI : ∀ i, ∃ T, ∀ t ≥ T, (St w r t).colour i ≠ 2 → I i := by
    intro i
    by_cases h : I i
    · exact ⟨0, fun _ _ _ => h⟩
    · unfold I at h
      push Not at h
      obtain ⟨u, hu⟩ := h
      refine ⟨u, fun t ht h => absurd ?_ h⟩
      induction t, ht using Nat.le_induction with
      | base => exact hu
      | succ t _ ih => exact two_step H hP (hS t) (by by_contra h'; exact h' (ih h'))
  choose f hf using hI
  obtain ⟨T, hT1, hT2⟩ : ∃ T, T0 ≤ T ∧ ∀ t ≥ T, ∀ i, (St w r t).colour i ≠ 2 → I i :=
    ⟨max T0 (Finset.univ.sup f), le_max_left _ _, fun t ht i =>
      hf i t (((Finset.le_sup (f := f) (Finset.mem_univ i)).trans (le_max_right _ _)).trans ht)⟩
  have hG := good_before H hP (hN T)
  have hmem : ∀ i, hd w i ∈ Ec w r T ↔ I i := fun i => by
    rw [mem_Ec H]
    exact ⟨fun h => hT2 T le_rfl i (h T le_rfl), fun h u _ => h u⟩
  have hCs : ∀ t ≥ T, ∀ i, I i → Cs w (St w r t) i = Ec w r T := by
    intro t ht i hi
    ext x
    constructor
    · rintro ⟨j, rfl, h⟩
      rw [hmem]
      rcases h with rfl | h
      · exact hi
      · exact hT2 t ht j h
    · rintro ⟨j, h, h'⟩
      subst h
      exact ⟨j, rfl, Or.inr ((hmem j).1 ⟨j, rfl, h'⟩ t)⟩
  have nD : ∀ t ≥ T, ∀ i, ¬ SeesD w (St w r t) i := fun t ht i ⟨j, _, h⟩ =>
    hone t (hT1.trans ht) j h
  have nC : ∀ t i, ¬ HasCom w (St w r t) i := fun t i ⟨j, _, h⟩ => (hno t j).1 h
  -- what a remaining particle that is no leaf decides
  have look : ∀ l ≥ T, ∀ i, I i → ¬ Lf w i → (St w r (l + 1)).pending i = some (ch w r l i) →
      (St w r (l + 1)).shape = (St w r l).shape →
      ¬ LocFinal (Ec w r T) (hd w i) ∧
      ((Cont (St w r l) i ∧ ∃ j, RawLf w (St w r l) i j ∧
          ch w r l i = ⟨some 0, .expand (hd w j), false⟩) ∨
        (Cont (St w r l) i ∧ (∀ j, ¬ RawLf w (St w r l) i j) ∧ (targets (Ec w r T) (hd w i) = ∅ ∨ ∃ q ∈ targets (Ec w r T) (hd w i),
          ch w r l i = ⟨some 2, .expand q, false⟩)) ∨
        (¬ Cont (St w r l) i ∧ ∃ j, RawLf w (St w r l) i j) ∨
        (¬ Cont (St w r l) i ∧ ch w r l i = ⟨some 0, .back, false⟩)) := by
    intro l hl i hi hlf hp hsh
    have hd' := ch_dec H l i
    generalize ch w r l i = p at hp hd'
    rw [← hCs l hl i hi]
    cases hd' with
    | d1 h => exact absurd (SeesD.of_hasD h) (nD l hl i)
    | d0 h => exact absurd (SeesD.of_hasD h) (nD l hl i)
    | com _ h => exact absurd h (nC l i)
    | far0 _ _ h => exact absurd h (nD l hl i)
    | far1 _ _ h => exact absurd h (nD l hl i)
    | lf1 _ _ h => exact absurd h hlf
    | lf0 _ _ h => exact absurd h hlf
    | ero _ _ _ h1 h2 => exact absurd ((hS l).raw i hlf (hi l)) (by tauto)
    | fin _ _ _ _ _ h => exact absurd ⟨hlf, _, hp, h.1, h.hm.congr (by rw [hsh])⟩ (hno (l + 1) i).2
    | cert j _ _ _ h1 h2 h3 => exact ⟨h2, Or.inl ⟨h1, j, h3, rfl⟩⟩
    | rest _ _ _ h1 h2 h4 h3 => exact ⟨h2, Or.inr (Or.inl ⟨h1, h4, Or.inl h3⟩)⟩
    | le q _ _ _ h1 h4 h3 => exact ⟨h3.2.1, Or.inr (Or.inl ⟨h1, h4, Or.inr ⟨q, h3, rfl⟩⟩)⟩
    | bk0 _ _ _ h1 h2 h3 => exact ⟨h2, Or.inr (Or.inr (Or.inl ⟨h1, h3⟩))⟩
    | bk _ _ _ h1 _ h2 => exact ⟨h2, Or.inr (Or.inr (Or.inr ⟨h1, rfl⟩))⟩
  have hF : ¬ Final (Ec w r T) := by
    intro hF
    obtain ⟨p, hp, hpl⟩ : ∃ p, I p ∧ ¬ Lf w p := by
      obtain ⟨x, i, rfl, hi⟩ := hF.1
      have hi := (mem_Ec H).2 hi
      by_cases h : Lf w i
      · obtain ⟨q, hq⟩ := exists_nbr H.hw i
        exact ⟨q, (hmem q).1 (leaf_nbr H (hN T) h hq hi), not_lf H hq h⟩
      · exact ⟨i, (hmem i).1 hi, h⟩
    obtain ⟨b, hb, h1⟩ := gets_free H p T
    obtain ⟨l, hl, -, -, h2, h3, -⟩ := next_look H h1
    exact (look l (by omega) p hp hpl h2 h3).1 fun x hx y hy => hF.2 x hx.1 y hy.1
  have hLF : ∀ i, I i → ¬ LocFinal (Ec w r T) (hd w i) := fun i hi =>
    ex_not_locFinal hG.2.2.1 hF ((hmem i).2 hi)
  -- no leaf remains
  have hnl : ∀ i, I i → ¬ Lf w i := by
    intro i hi hlf
    obtain ⟨q, hq⟩ := exists_nbr H.hw i
    have hql := not_lf H hq hlf
    have hqI : I q := (hmem q).1 (leaf_nbr H (hN T) hlf hq ((hmem i).2 hi))
    have hexp : ∃ a ≥ T, ¬ Cont (St w r a) q := by
      obtain ⟨b, hb, h1⟩ := gets_free H q T
      obtain ⟨l, hl, -, -, h2, h3, -⟩ := next_look H h1
      obtain ⟨m, hm, -, k1, -, -, k5⟩ := carried H h2
      rcases (look l (by omega) q hqI hql h2 h3).2 with ⟨h4, j, h5, h6⟩ | ⟨-, h5, -⟩ | ⟨h4, -⟩ | ⟨h4, -⟩
      · rw [h6] at k5
        refine ⟨m + 1, by omega, fun hc => ?_⟩
        rcases k5 with ⟨y, h7, h8, -⟩ | ⟨h7, -⟩
        · cases h7
          have hcm : Cont (St w r m) q := by unfold Cont at h4 ⊢; rw [k1, h3]; exact h4
          obtain ⟨k, g1, g2, g3⟩ := edge_spec H.hw (base H m) h8 hcm
          have := hd_inj H.hw g2
          subst this
          have h9 : ((St w r m).shape k).tail = none := (base H m).lf k h5.2.1
          rw [h9] at g3; cases g3
        · unfold Cont at hc
          rcases h7 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨y, h, -, h', -⟩ <;> cases h
          rw [h'] at hc; cases hc
      · exact absurd ⟨hq.symm, hlf, hi l⟩ (h5 i)
      · exact ⟨l, by omega, h4⟩
      · exact ⟨l, by omega, h4⟩
    obtain ⟨a, ha, hqa⟩ := hexp
    have hstay : ∀ u ≥ a, ¬ Cont (St w r u) q := by
      intro u hu
      induction u, hu using Nat.le_induction with
      | base => exact hqa
      | succ u _ ih =>
        rcases part (tr H u) q with ⟨e, -⟩ | ⟨p, hp, -, hs, -⟩
        · unfold Cont at ih ⊢; rw [e]; exact ih
        · cases (base H u).pend q p hp with
          | idle e => subst e; unfold Cont at ih ⊢; rw [hs.idle]; exact ih
          | one e => exact absurd e (no_one H hP hp)
          | com e hm => exact absurd ⟨hql, p, hp, e, hm⟩ (hno u q).2
          | leaf h => exact absurd h hql
          | stay0 _ h => exact absurd h ih
          | cert _ _ h => exact absurd h ih
          | ero _ _ h => exact absurd h ih
          | back0 _ e =>
            exfalso
            obtain ⟨l, -, h1, -⟩ := pend_dec H hp
            subst e
            generalize hpp : (⟨some 0, .back, false⟩ : Act 3 Node) = p at h1
            cases h1 with
            | bk _ _ _ _ _ _ h => exact h i ⟨hq.symm, hlf, hi l⟩
            | d1 _ _ h => rw [← hpp] at h; cases h.1
            | com _ _ h => rw [← hpp] at h; cases h.1
            | fin _ _ _ _ _ h => rw [← hpp] at h; cases h.1
            | _ => cases hpp
    obtain ⟨b, hb, h1⟩ := gets_free H i a
    obtain ⟨l, hl, -, -, h2, -⟩ := next_look H h1
    obtain ⟨m, hm, -, -, -, -, k5⟩ := carried H h2
    have hd' := ch_dec H l i
    have hr : ch w r l i = ⟨some 2, .stay, false⟩ := by
      generalize ch w r l i = p at hd'
      cases hd' with
      | lf1 => rfl
      | lf0 _ _ _ h =>
        exact absurd ⟨⟨q, hq, hstay l (by omega)⟩, by rw [hCs l (by omega) i hi]; exact hLF i hi⟩ h
      | d1 h => exact absurd (SeesD.of_hasD h) (nD l (by omega) i)
      | d0 h => exact absurd (SeesD.of_hasD h) (nD l (by omega) i)
      | com _ h => exact absurd h (nC l i)
      | far0 _ _ h => exact absurd h (nD l (by omega) i)
      | far1 _ _ h => exact absurd h (nD l (by omega) i)
      | ero _ _ h => exact absurd hlf h
      | fin _ _ h => exact absurd hlf h
      | cert _ _ _ h => exact absurd hlf h
      | rest _ _ h => exact absurd hlf h
      | le _ _ _ h => exact absurd hlf h
      | bk0 _ _ h => exact absurd hlf h
      | bk _ _ h => exact absurd hlf h
    rcases k5 with ⟨y, h, -⟩ | ⟨-, h, -⟩
    · rw [hr] at h; cases h
    · rw [hr] at h; exact hi (m + 1) h
  -- somebody else erodes
  obtain ⟨p, q0, hpq⟩ := exists_target hG hF
  obtain ⟨⟨i, rfl, hi'⟩, -⟩ := id hpq
  have hi : I i := (hmem i).1 hpq.1
  have hlf := hnl i hi
  have noRaw : ∀ t, ∀ j, ¬ (t ≥ T ∧ RawLf w (St w r t) i j) := fun t j ⟨ht, h⟩ =>
    hnl j (hT2 t ht j h.2.2) h.2.1
  have hcon : ∃ a ≥ T, (St w r a).pending i = none ∧ Cont (St w r a) i := by
    obtain ⟨b, hb, h1⟩ := gets_free H i T
    by_cases hc : Cont (St w r b) i
    · exact ⟨b, hb, h1, hc⟩
    obtain ⟨l, hl, e1, -, h2, h3, -⟩ := next_look H h1
    obtain ⟨m, hm, -, -, -, h5, k5⟩ := carried H h2
    have hcl : ¬ Cont (St w r l) i := by unfold Cont at hc ⊢; rw [e1]; exact hc
    refine ⟨m + 1, by omega, h5, ?_⟩
    rcases (look l (by omega) i hi hlf h2 h3).2 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, j, h⟩ | ⟨-, h⟩
    · exact absurd h hcl
    · exact absurd h hcl
    · exact absurd ⟨by omega, h⟩ (noRaw l j)
    · rw [h] at k5
      rcases k5 with ⟨y, h, -⟩ | ⟨h, -⟩
      · cases h
      · exact h.hm (Or.inr rfl)
  obtain ⟨a, ha, h1, hc⟩ := hcon
  obtain ⟨l, hl, e1, -, h2, h3, -⟩ := next_look H h1
  obtain ⟨m, hm, -, k1, -, -, k5⟩ := carried H h2
  have hcl : Cont (St w r l) i := by unfold Cont at hc ⊢; rw [e1]; exact hc
  rcases (look l (by omega) i hi hlf h2 h3).2 with ⟨-, j, h, -⟩ | ⟨-, -, h | ⟨q, hq, h⟩⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact noRaw l j ⟨by omega, h⟩
  · rw [h] at hpq; exact hpq
  · rw [h] at k5
    rcases k5 with ⟨y, h7, h8, -⟩ | ⟨-, h7, -⟩
    · cases h7
      have hcm : Cont (St w r m) i := by unfold Cont at hcl ⊢; rw [k1, h3]; exact hcl
      obtain ⟨k, g1, rfl, g3⟩ := edge_spec H.hw (base H m) h8 hcm
      have hk : I k := (hmem k).1 (sf_target_mem hq).1
      rcases (hS m).raw k (hnl k hk) (hk m) with g4 | ⟨j, -, g5, g6⟩
      · unfold Cont at g4; rw [g4] at g3; cases g3
      · rw [g6] at g3
        exact hlf (hd_inj H.hw (Option.some.inj g3) ▸ g5)
    · exact hi (m + 1) h7
  · exact h hcl
  · exact h hcl

end None

/-! ## After the first decision for the third colour -/

/-- A particle that has decided keeps its state. -/
theorem com_keep {s s' : CState (Fin w.n) 3} (hb : Base w s) (hS : ShI w s) (h : Tr w s s')
    (h1 : ∀ i p, s.pending i = some p → p.recolour ≠ some 1) {j : Fin w.n} (hj : Com w s j) :
    Com w s' j := by
  obtain ⟨hl, hc, h2⟩ := hj
  rcases part h j with ⟨e1, e2, -⟩ | ⟨p, hp, -, hs, hcol, -⟩
  · exact ⟨hl, by unfold Cont at hc ⊢; rw [e1]; exact hc, e2.trans h2⟩
  · cases hb.pend j p hp with
    | idle e => subst e; exact ⟨hl, by unfold Cont at hc ⊢; rw [hs.idle]; exact hc, hcol.trans h2⟩
    | one e => exact absurd e (h1 j p hp)
    | com e hm => exact ⟨hl, hs.hm hm, by rw [hcol, e]; rfl⟩
    | leaf h => exact absurd h hl
    | stay0 _ _ e => exact absurd h2 (hS.pnd j p hp (Or.inl (by rw [e])))
    | back0 _ e => exact absurd h2 (hS.pnd j p hp (Or.inl (by rw [e])))
    | cert _ _ _ _ _ e => exact absurd h2 (hS.pnd j p hp (Or.inl (by rw [e])))
    | ero _ _ _ _ _ e => exact absurd h2 (hS.pnd j p hp (Or.inr ⟨_, e⟩))

/-- A decision is carried out. -/
theorem cmt_step {s s' : CState (Fin w.n) 3} (h : Tr w s s') {j : Fin w.n} (hj : Cmt w s j) :
    Cmt w s' j ∨ Com w s' j := by
  obtain ⟨hl, p, hp, h2, hm⟩ := hj
  cases h with
  | same h => rw [h]; exact Or.inl ⟨hl, p, hp, h2, hm⟩
  | look i q h1 _ e1 e2 e3 e4 =>
    have hij : j ≠ i := by rintro rfl; rw [hp] at h1; cases h1
    exact Or.inl ⟨hl, p, by rw [e4, Function.update_of_ne hij]; exact hp, h2, hm.congr (by rw [e1])⟩
  | void i q h1 h3 e1 e2 e3 e4 =>
    have hij : j ≠ i := by
      rintro rfl
      rw [hp] at h1; cases h1
      obtain ⟨y, h3, -⟩ := h3
      rcases hm with ⟨h, -⟩ | h <;> rw [h] at h3 <;> cases h3
    exact Or.inl ⟨hl, p, by rw [e4, Function.update_of_ne hij]; exact hp, h2, hm.congr (by rw [e1])⟩
  | move i q x h1 h3 e1 e2 e3 e4 =>
    by_cases hij : j = i
    · subst hij
      rw [hp] at h1; cases h1
      refine Or.inr ⟨hl, ?_, ?_⟩
      · unfold Cont; rw [e1, Function.update_self]; exact h3.hm hm
      · rw [e2, Function.update_self, h2]; rfl
    · exact Or.inl ⟨hl, p, by rw [e4, Function.update_of_ne hij]; exact hp, h2,
        hm.congr (by rw [e1, Function.update_of_ne hij])⟩

/-- The invariant from the first decision on.  `K` are the particles without the third colour at that
time, pairwise neighbours; `p0` is the first to decide.  It may be a last lone `c1` itself. -/
structure PI (w : MatterInstance) (K : Fin w.n → Prop) (p0 : Fin w.n) (s : CState (Fin w.n) 3) :
    Prop where
  sh : ShI w s
  sub : ∀ j, s.colour j ≠ 2 → K j
  pn : ∀ j, Cmt w s j → K j ∨ HasCom w s j
  cm : ∀ j, Com w s j → K j ∨ HasCom w s j
  d : (∀ j, s.colour j ≠ 1) ∨ (s.colour p0 = 1 ∧ (∀ j, j ≠ p0 → s.colour j ≠ 1) ∧
    ∀ j, ¬ Com w s j ∧ (j ≠ p0 → ¬ Cmt w s j))
  live : Com w s p0 ∨ Cmt w s p0

theorem PI.stay {K : Fin w.n → Prop} (hK : ∀ i j, K i → K j → i ≠ j → Nb w i j) {p0 : Fin w.n}
    {s : CState (Fin w.n) 3} (hI : PI w K p0 s) {i : Fin w.n} {p : Act 3 Node} (h : Dec w s i p)
    (hc : Com w s i) : ¬ Act' p := by
  intro ha
  have hone : ∀ j, s.colour j ≠ 1 := hI.d.resolve_right fun h => (h.2.2 i).1 hc
  have hD : ¬ SeesD w s i := fun ⟨j, _, h⟩ => hone j h
  have hL : ¬ HasCom w s i → LocFinal (Cs w s i) (hd w i) := by
    intro hn
    have hi := (hI.cm i hc).resolve_right hn
    have hm : ∀ j, (j = i ∨ s.colour j ≠ 2) → K j := by
      rintro j (rfl | h)
      · exact hi
      · exact hI.sub j h
    rintro _ ⟨⟨a, rfl, ha⟩, -⟩ _ ⟨⟨b, rfl, hb⟩, -⟩ hab
    exact hK a b (hm a ha) (hm b hb) fun e => hab (by rw [e])
  have hT : ∀ c, c ≠ 0 → Takes w s i c p → False := by
    intro c hc h
    rcases ha with e | ⟨q, e⟩
    · rw [h.1] at e; exact hc (Option.some.inj e)
    · rcases h.2.1 with h | h <;> rw [e] at h <;> cases h
  cases h with
  | d1 _ _ h => exact hT 1 (by decide) h
  | com _ _ h => exact hT 2 (by decide) h
  | fin _ _ _ _ _ h => exact hT 2 (by decide) h
  | far0 _ _ h => exact hD h
  | cert _ h _ _ _ h' => exact h' (hL h)
  | rest h _ _ _ h' => exact h' (hL h)
  | le _ h _ _ _ _ h' => exact h'.2.1 (hL h)
  | bk _ _ _ h => exact h hc.2.1
  | _ => rcases ha with e | ⟨q, e⟩ <;> cases e

/-- What a decision needs, in the invariant. -/
theorem PI.new {K : Fin w.n → Prop} (hw : CAdmits w) {p0 : Fin w.n}
    {s : CState (Fin w.n) 3} (hI : PI w K p0 s) {i : Fin w.n} (hl : ¬ Lf w i)
    (h : Cont s i ∨ OnLf w s i) : K i ∨ HasCom w s i := by
  rcases hI.sh.home hw hl h with h | h
  · exact Or.inl (hI.sub i h)
  · exact hI.cm i h

section None
variable (H : Ctx w r) (hP : ∀ j, ¬ Perm w (St w r 0) j)
include H hP

theorem post_step {K : Fin w.n → Prop} (hK : ∀ i j, K i → K j → i ≠ j → Nb w i j) {p0 : Fin w.n}
    {t : ℕ} (hI : PI w K p0 (St w r t)) : PI w K p0 (St w r (t + 1)) := by
  have hb := base H t
  have ht := tr H t
  have h1 : ∀ i p, (St w r t).pending i = some p → p.recolour ≠ some 1 := fun i p =>
    no_one H hP
  have hkeep := fun j => com_keep hb hI.sh ht h1 (j := j)
  have hhas : ∀ j, HasCom w (St w r t) j → HasCom w (St w r (t + 1)) j :=
    fun j ⟨k, g1, g2⟩ => ⟨k, g1, hkeep k g2⟩
  have hcn : ∀ j, Cmt w (St w r (t + 1)) j → K j ∨ HasCom w (St w r t) j := by
    intro j hj
    rcases cmt_new ht hj with h | ⟨-, -, -, -, h | ⟨-, h, -⟩⟩
    · exact hI.pn j h
    · exact Or.inr h
    · exact hI.new H.hw hj.1 h
  refine ⟨hI.sh.next H.hw hb ht fun i p hd' hc => hI.stay hK hd' hc, fun j hj => ?_,
    fun j hj => (hcn j hj).imp id (hhas j), fun j hj => ?_, ?_, ?_⟩
  · exact hI.sub j fun h => hj (two_step H hP hI.sh h)
  · rcases com_new hb ht hj with h | h
    · exact (hI.cm j h).imp id (hhas j)
    · exact (hI.pn j h).imp id (hhas j)
  · rcases hI.d with h | ⟨g1, g2, g3⟩
    · exact Or.inl fun j hj => h j (old_one H hP hj)
    · have hc0 := hI.live.resolve_left (g3 p0).1
      by_cases hc : (St w r (t + 1)).colour p0 = 1
      · refine Or.inr ⟨hc, fun j hj h => g2 j hj (old_one H hP h), fun j => ⟨fun h => ?_, fun hj h => ?_⟩⟩
        · rcases com_new hb ht h with h' | h'
          · exact (g3 j).1 h'
          · by_cases hj : j = p0
            · subst hj
              have := h.2.2
              rw [hc] at this; exact absurd this (by decide)
            · exact (g3 j).2 hj h'
        · rcases cmt_new ht h with h' | ⟨-, -, -, -, ⟨k, -, h'⟩ | ⟨k1, k2, -⟩⟩
          · exact (g3 j).2 hj h'
          · exact (g3 k).1 h'
          · have hj2 := (hI.sh.home H.hw h.1 k2).resolve_right (g3 j).1
            refine k1 (SeesD.of_hasD ⟨p0, hK _ _ (hI.sub j hj2) (hI.sub p0 ?_) hj, g1⟩)
            rw [g1]; decide
      · refine Or.inl fun j hj => ?_
        by_cases h : j = p0
        · exact hc (h ▸ hj)
        · exact g2 j h (old_one H hP hj)
  · rcases hI.live with h | h
    · exact Or.inl (hkeep p0 h)
    · exact (cmt_step ht h).symm

theorem post : ∃ K p0 t1, (∀ i j, K i → K j → i ≠ j → Nb w i j) ∧
    (∀ t ≥ t1, PI w K p0 (St w r t)) ∧ ∀ t, ShI w (St w r t) := by
  have hex := decides H hP
  have hsp := Nat.find_spec hex
  have hmin := fun v => Nat.find_min hex (m := v)
  generalize Nat.find hex = m at *
  cases m with
  | zero => exact absurd nc_zero hsp
  | succ t =>
    have hN : NCt w r t := fun u hu => by by_contra h; exact hmin u (by omega) h
    have hNt := hN t le_rfl
    have hb := base H t
    have ht := tr H t
    have hS := shI H hN
    have hnc : ∀ j, ¬ Com w (St w r (t + 1)) j := fun j h =>
      (com_new hb ht h).elim (hNt j).1 (hNt j).2
    have hnew : ∀ j, Cmt w (St w r (t + 1)) j → (St w r (t + 1)).colour = (St w r t).colour ∧
        (∀ k, k ≠ j → (St w r (t + 1)).pending k = (St w r t).pending k) ∧
        (St w r (t + 1)).shape = (St w r t).shape ∧
        ¬ SeesD w (St w r t) j ∧ (St w r t).colour j ≠ 2 ∧
        LocFinal (Cs w (St w r t) j) (hd w j) := by
      intro j hj
      rcases cmt_new ht hj with h | ⟨-, e1, e2, e3, ⟨k, -, h⟩ | ⟨k1, k2, k3⟩⟩
      · exact absurd h (hNt j).2
      · exact absurd h (hNt k).1
      · exact ⟨e2, e3, e1, k1, (hS.home H.hw hj.1 k2).resolve_right (hNt j).1, k3⟩
    obtain ⟨p0, hp0⟩ : ∃ p0, Cmt w (St w r (t + 1)) p0 := by
      unfold NC at hsp
      push Not at hsp
      obtain ⟨j, hj⟩ := hsp
      exact ⟨j, hj (hnc j)⟩
    obtain ⟨e2, e3, e1, k1, k2, k3⟩ := hnew p0 hp0
    have hE : ∀ i, (St w r t).colour i ≠ 2 → hd w i ∈ Ec w r t := fun i hi =>
      (mem_Ec H).2 (never2 H (fun u hu => shI H (hN.mono hu)) hi (no_perm H hP t i))
    have hF : Final (Ec w r t) := by
      by_contra hF
      exact ex_not_locFinal (good_before H hP hN).2.2.1 hF (hE p0 k2)
        ((locFinal_congr (Cs_ball H hN (hE p0 k2) k1)).1 k3)
    have hK : ∀ i j, (St w r t).colour i ≠ 2 → (St w r t).colour j ≠ 2 → i ≠ j → Nb w i j :=
      fun i j hi hj hij => hF.2 _ (hE i hi) _ (hE j hj) fun e => hij (hd_inj H.hw e)
    have hone : ∀ j, j ≠ p0 → (St w r t).colour j ≠ 1 := fun j hj h =>
      k1 (SeesD.of_hasD ⟨j, hK p0 j k2 (by rw [h]; decide) hj.symm, h⟩)
    have hS' : ShI w (St w r (t + 1)) := hS.next H.hw hb ht fun i p _ h => absurd h (hNt i).1
    have hI : PI w (fun i => (St w r t).colour i ≠ 2) p0 (St w r (t + 1)) := by
      refine ⟨hS', fun j hj => by rw [e2] at hj; exact hj,
        fun j hj => Or.inl (hnew j hj).2.2.2.2.1, fun j hj => absurd hj (hnc j), ?_, Or.inr hp0⟩
      rw [e2]
      by_cases hc : (St w r t).colour p0 = 1
      · refine Or.inr ⟨hc, hone, fun j => ⟨hnc j, fun hj h => ?_⟩⟩
        obtain ⟨-, e3', -⟩ := hnew j h
        obtain ⟨g1, q, g2, g3, g4⟩ := hp0
        rw [e3' p0 hj.symm] at g2
        exact (hNt p0).2 ⟨g1, q, g2, g3, g4.congr (by rw [e1])⟩
      · exact Or.inl fun j => by
          by_cases h : j = p0
          · rw [h]; exact hc
          · exact hone j h
    have hall : ∀ u ≥ t + 1, PI w (fun i => (St w r t).colour i ≠ 2) p0 (St w r u) := by
      intro u hu
      induction u, hu using Nat.le_induction with
      | base => exact hI
      | succ u _ ih => exact post_step H hP hK ih
    refine ⟨_, p0, t + 1, hK, hall, fun u => ?_⟩
    rcases Nat.lt_or_ge u (t + 1) with h | h
    · exact shI H (hN.mono (by omega))
    · exact (hall u h).sh

/-- The final state of a particle in this case. -/
def Two (s : CState (Fin w.n) 3) (j : Fin w.n) : Prop := s.colour j = 2 ∧ Cont s j

theorem two_mono (hS : ∀ t, ShI w (St w r t)) {t u : ℕ} (htu : t ≤ u) {j : Fin w.n}
    (h : Two (St w r t) j) : Two (St w r u) j := by
  induction u, htu using Nat.le_induction with
  | base => exact h
  | succ u _ ih =>
    refine ⟨two_step H hP (hS u) ih.1, ?_⟩
    by_cases hl : Lf w j
    · exact (base H (u + 1)).lf j hl
    · exact (com_keep (base H u) (hS u) (tr H u) (fun i p => no_one H hP) ⟨hl, ih.2, ih.1⟩).2.1

theorem com_mono (hS : ∀ t, ShI w (St w r t)) {t u : ℕ} (htu : t ≤ u) {j : Fin w.n}
    (h : Com w (St w r t) j) : Com w (St w r u) j :=
  have := two_mono H hP hS htu ⟨h.2.2, h.2.1⟩
  ⟨h.1, this.2, this.1⟩

omit hP in
/-- A decided neighbour is followed, and with all neighbours done the particle declares. -/
theorem follow {T : ℕ} (hT : ∀ t ≥ T, ∀ j, (St w r t).colour j ≠ 1) (i : Fin w.n)
    (hc : ∀ t ≥ T, HasCom w (St w r t) i) : ∃ u, Two (St w r u) i ∧
      ((∀ t ≥ T, ∀ j, Nb w i j → Two (St w r t) j) → (St w r u).done i = true) := by
  obtain ⟨b, hb, h1⟩ := gets_free H i T
  obtain ⟨l, hl, -, -, h2, h3, -⟩ := next_look H h1
  obtain ⟨m, hm, -, k1, -, -, k5⟩ := carried H h2
  have hd' := ch_dec H l i
  have hD : ¬ SeesD w (St w r l) i := fun ⟨j, _, h⟩ => hT l (by omega) j h
  have hC := hc l (by omega)
  have ht : Takes w (St w r l) i 2 (ch w r l i) := by
    generalize ch w r l i = p at hd'
    cases hd' with
    | com _ _ h => exact h
    | fin _ _ _ _ _ h => exact h
    | d1 h => exact absurd (SeesD.of_hasD h) hD
    | d0 h => exact absurd (SeesD.of_hasD h) hD
    | far0 _ h => exact absurd hC h
    | far1 _ h => exact absurd hC h
    | lf1 h => exact absurd hC h
    | lf0 h => exact absurd hC h
    | ero h => exact absurd hC h
    | cert _ h => exact absurd hC h
    | rest h => exact absurd hC h
    | le _ h => exact absurd hC h
    | bk0 h => exact absurd hC h
    | bk h => exact absurd hC h
  rcases k5 with ⟨y, h, -⟩ | ⟨g1, g2, g3⟩
  · rcases ht.2.1 with e | e <;> rw [e] at h <;> cases h
  · refine ⟨m + 1, ⟨by rw [g2, ht.1]; rfl, g1.hm (ht.hm.congr (by rw [k1, h3]))⟩, fun h => ?_⟩
    rw [g3, ht.2.2.2.2 fun j hj => h l (by omega) j hj, Bool.or_true]

theorem none_done : (∀ t, ShI w (St w r t)) ∧
    ∃ T, ∀ t ≥ T, ∀ j, Two (St w r t) j ∧ (St w r t).done j = true := by
  obtain ⟨K, p0, t1, hK, hI, hS⟩ := post H hP
  refine ⟨hS, ?_⟩
  obtain ⟨T0, hT0⟩ := no_lone H
  have hone : ∀ t ≥ T0, ∀ j, (St w r t).colour j ≠ 1 := fun t ht j h =>
    hT0 t ht j ⟨h, no_perm H hP t j⟩
  have hp0 : ∃ t, Com w (St w r t) p0 := by
    rcases (hI t1 le_rfl).live with h | ⟨h0, p, hp, h1, h2⟩
    · exact ⟨t1, h⟩
    · obtain ⟨m, -, -, k1, -, -, k5⟩ := carried H hp
      rcases k5 with ⟨y, h, -⟩ | ⟨g1, g2, -⟩
      · rcases h2 with ⟨e, -⟩ | e <;> rw [e] at h <;> cases h
      · exact ⟨m + 1, h0, g1.hm (h2.congr k1), by rw [g2, h1]; rfl⟩
  have hall : ∀ j, ¬ Lf w j → ∃ t, Com w (St w r t) j := by
    by_contra hno
    push Not at hno
    obtain ⟨y, hyl, hy⟩ := hno
    let Q : Fin w.n → Prop := fun j => (¬ Lf w j ∧ ∃ t, Com w (St w r t) j) ∨
      (Lf w j ∧ ∃ q, Nb w j q ∧ ∃ t, Com w (St w r t) q)
    have hy' : ¬ Q y := by
      rintro (⟨-, t, h⟩ | ⟨h, -⟩)
      · exact hy t h
      · exact hyl h
    obtain ⟨t, hp0t⟩ := hp0
    obtain ⟨a, b, ha, hb, hab⟩ := crossing H.hw (P := Q) (i := p0) (Or.inl ⟨hp0t.1, t, hp0t⟩) hy'
    rcases ha with ⟨-, Ta, ha⟩ | ⟨ha, q, h1, Tq, h2⟩
    · by_cases hbl : Lf w b
      · exact hb (Or.inr ⟨hbl, a, hab.symm, Ta, ha⟩)
      · obtain ⟨u, hu, -⟩ := follow H (T := max T0 Ta)
          (fun t ht => hone t (le_trans (le_max_left _ _) ht)) b
          fun t ht => ⟨a, hab.symm, com_mono H hP hS (le_trans (le_max_right _ _) ht) ha⟩
        exact hb (Or.inl ⟨hbl, u, hbl, hu.2, hu.1⟩)
    · rw [ha q b h1 hab] at h2
      exact hb (Or.inl ⟨h2.1, Tq, h2⟩)
  -- a common time for the particles that are no leaves
  have hall' : ∀ j, ∃ t, ¬ Lf w j → Com w (St w r t) j := by
    intro j
    by_cases h : Lf w j
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨t, ht⟩ := hall j h; exact ⟨t, fun _ => ht⟩
  choose f hf using hall'
  have hT1 : ∀ t ≥ max T0 (Finset.univ.sup f), ∀ j, ¬ Lf w j → Com w (St w r t) j :=
    fun t ht j hj => com_mono H hP hS (((Finset.le_sup (f := f) (Finset.mem_univ j)).trans
      (le_max_right _ _)).trans ht) (hf j hj)
  have hcom : ∀ t ≥ max T0 (Finset.univ.sup f), ∀ i, HasCom w (St w r t) i ∨ ¬ Lf w i := by
    intro t ht i
    by_cases h : Lf w i
    · obtain ⟨q, hq⟩ := exists_nbr H.hw i
      exact Or.inl ⟨q, hq, hT1 t ht q (not_lf H hq h)⟩
    · exact Or.inr h
  have htwo : ∀ i, ∃ u, Two (St w r u) i := by
    intro i
    by_cases h : Lf w i
    · obtain ⟨u, hu, -⟩ := follow H (T := max T0 (Finset.univ.sup f))
        (fun t ht => hone t (le_trans (le_max_left _ _) ht)) i
        fun t ht => (hcom t ht i).resolve_right fun h' => h' h
      exact ⟨u, hu⟩
    · have := hT1 _ le_rfl i h
      exact ⟨_, this.2.2, this.2.1⟩
  choose g hg using htwo
  have hT2 : ∀ t ≥ max T0 (Finset.univ.sup g), ∀ j, Two (St w r t) j := fun t ht j =>
    two_mono H hP hS (((Finset.le_sup (f := g) (Finset.mem_univ j)).trans
      (le_max_right _ _)).trans ht) (hg j)
  have hdone : ∀ i, ∃ u, (St w r u).done i = true := by
    intro i
    obtain ⟨b, hb, h1⟩ := gets_free H i (max T0 (Finset.univ.sup g))
    obtain ⟨l, hl, -, -, h2, -⟩ := next_look H h1
    obtain ⟨m, hm, -, -, -, -, k5⟩ := carried H h2
    have hl' := hT2 l (by omega)
    have hd' := ch_dec H l i
    have hD : ¬ SeesD w (St w r l) i := fun ⟨j, _, h⟩ =>
      hone l (le_trans (le_max_left _ _) (hb.trans hl)) j h
    have hL : LocFinal (Cs w (St w r l) i) (hd w i) := by
      rintro _ ⟨⟨a, rfl, ha⟩, -⟩ _ ⟨⟨b, rfl, hb⟩, -⟩ hab
      have e1 := ha.resolve_right fun h => h (hl' a).1
      have e2 := hb.resolve_right fun h => h (hl' b).1
      exact absurd (by rw [e1, e2]) hab
    have hC : Lf w i → HasCom w (St w r l) i := by
      intro h
      obtain ⟨q, hq⟩ := exists_nbr H.hw i
      exact ⟨q, hq, not_lf H hq h, (hl' q).2, (hl' q).1⟩
    have ht : Takes w (St w r l) i 2 (ch w r l i) := by
      generalize ch w r l i = p at hd'
      cases hd' with
      | com _ _ h => exact h
      | fin _ _ _ _ _ h => exact h
      | d1 h => exact absurd (SeesD.of_hasD h) hD
      | d0 h => exact absurd (SeesD.of_hasD h) hD
      | far0 _ _ h => exact absurd h hD
      | far1 _ _ h => exact absurd h hD
      | lf1 h _ h' => exact absurd (hC h') h
      | lf0 h _ h' => exact absurd (hC h') h
      | ero _ _ _ h => exact absurd (hl' i).2 h
      | cert _ _ _ _ _ h => exact absurd hL h
      | rest _ _ _ _ h => exact absurd hL h
      | le _ _ _ _ _ _ h => exact absurd hL h.2.1
      | bk0 _ _ _ h => exact absurd (hl' i).2 h
      | bk _ _ _ h => exact absurd (hl' i).2 h
    rcases k5 with ⟨y, h, -⟩ | ⟨-, -, g3⟩
    · rcases ht.2.1 with e | e <;> rw [e] at h <;> cases h
    · exact ⟨m + 1, by rw [g3, ht.2.2.2.2 fun j _ => hl' j, Bool.or_true]⟩
  choose e he using hdone
  exact ⟨max (max T0 (Finset.univ.sup g)) (Finset.univ.sup e), fun t ht j =>
    ⟨hT2 t (le_trans (le_max_left _ _) ht) j, done_mono tri false w r j
      (((Finset.le_sup (f := e) (Finset.mem_univ j)).trans (le_max_right _ _)).trans ht) (he j)⟩⟩

end None

/-! ## Quiescence -/

theorem Dec.halts {s : CState (Fin w.n) 3} {i : Fin w.n} {p : Act 3 Node} (h : Dec w s i p)
    (hh : p.halt = true) : (HasD w s i ∧ Stl w s i ∧ Takes w s i 1 p) ∨
      (Takes w s i 2 p ∧ (HasCom w s i ∨ ¬ Lf w i)) := by
  cases h with
  | d1 h1 h2 h3 => exact Or.inl ⟨h1, h2, h3⟩
  | com _ h1 h2 => exact Or.inr ⟨h2, Or.inl h1⟩
  | fin _ _ h1 _ _ h2 => exact Or.inr ⟨h2, Or.inr h1⟩
  | _ => cases hh

/-- A stable property of the declared particles and their neighbours gives quiescence. -/
theorem quiet_of (H : Ctx w r) {P : ℕ → Fin w.n → Prop} {c : Fin 3}
    (hP1 : ∀ t j, P t j → P (t + 1) j)
    (hP2 : ∀ t j, P t j → (St w r t).colour j = c ∧ Cont (St w r t) j)
    (hP3 : ∀ t i p, (St w r t).pending i = some p → p.halt = true →
      (St w r (t + 1)).colour i = p.recolour.getD ((St w r t).colour i) →
      Sh w (St w r t) i p ((St w r (t + 1)).shape i) →
      P (t + 1) i ∧ ∀ j, Nb w i j → P (t + 1) j) : QuietAfter (St w r) := by
  have hdone : ∀ t i, (St w r t).done i = true → P t i ∧ ∀ j, Nb w i j → P t j := by
    intro t
    induction t with
    | zero => intro i h; cases h
    | succ t ih =>
      intro i h
      have old : (St w r t).done i = true → P (t + 1) i ∧ ∀ j, Nb w i j → P (t + 1) j :=
        fun h => ⟨hP1 t i (ih i h).1, fun j hj => hP1 t j ((ih i h).2 j hj)⟩
      rcases part (tr H t) i with ⟨-, -, e⟩ | ⟨p, hp, -, hs, hc, e, -⟩
      · exact old (e.symm.trans h)
      · rw [e, Bool.or_eq_true] at h
        rcases h with h | h
        · exact old h
        · exact hP3 t i p hp h hc hs
  have hmono : ∀ {t u j}, t ≤ u → P t j → P u j := by
    intro t u j htu h
    induction u, htu using Nat.le_induction with
    | base => exact h
    | succ u _ ih => exact hP1 u j ih
  intro t i hd' j hj u hu
  have hPj : P t j := by
    obtain ⟨h1, h2⟩ := hdone t i hd'
    rcases hj with rfl | ⟨-, hj⟩
    · exact h1
    · change lattice.Adj ((St w r t).shape i).head ((St w r t).shape j).head at hj
      rw [(base H t).heads i, (base H t).heads j] at hj
      exact h2 j hj
  have h1 := hP2 t j hPj
  have h2 := hP2 u j (hmono hu hPj)
  exact ⟨(amp_eq (base H u) h2.2).trans (amp_eq (base H t) h1.2).symm, h2.1.trans h1.1.symm⟩

theorem quiet_perm (H : Ctx w r) {k : Fin w.n} (hk : Perm w (St w r 0) k) :
    QuietAfter (St w r) := by
  refine quiet_of H (P := fun t j => Perm w (St w r t) j) (c := 1)
    (fun t j h => perm_mono H (Nat.le_succ t) h) (fun t j h => ⟨h.1, (invD H t).cont j h.1⟩) ?_
  intro t i p hp hh hc _
  obtain ⟨l, hl, hd', hsh, -⟩ := pend_dec H hp
  rcases hd'.halts hh with ⟨h1, h2, h3⟩ | ⟨h1, ⟨j, -, h2⟩ | h2⟩
  · have hall : ∀ j, Nb w i j → Perm w (St w r (t + 1)) j := fun j hj =>
      perm_mono H (by omega) (h2.perm hj (h3.2.2.2.1 hh j hj).1)
    obtain ⟨j, hj⟩ := exists_nbr H.hw i
    exact ⟨⟨by rw [hc, h3.1]; rfl, Or.inr ⟨j, hj, (hall j hj).1⟩⟩, hall⟩
  · exact absurd h2 (no_commit H hk l l le_rfl j).1
  · exact absurd ⟨h2, p, hp, h1.1, h1.hm.congr hsh⟩ (no_commit H hk t t le_rfl i).2

theorem quiet_none (H : Ctx w r) (hP : ∀ j, ¬ Perm w (St w r 0) j) : QuietAfter (St w r) := by
  have hS := (none_done H hP).1
  refine quiet_of H (P := fun t j => Two (St w r t) j) (c := 2)
    (fun t j h => two_mono H hP hS (Nat.le_succ t) h) (fun t j h => h) ?_
  intro t i p hp hh hc hs
  obtain ⟨l, hl, hd', hsh, -⟩ := pend_dec H hp
  rcases hd'.halts hh with ⟨-, -, h3⟩ | ⟨h1, -⟩
  · exact absurd h3.1 (no_one H hP hp)
  · exact ⟨⟨by rw [hc, h1.1]; rfl, hs.hm (h1.hm.congr hsh)⟩, fun j hj =>
      two_mono H hP hS (show l ≤ t + 1 by omega) (h1.2.2.2.1 hh j hj)⟩

/-! ## At least three particles -/

theorem exists_run (hw : CAdmits w) : ∃ r, Adm binaryKind tri w r := by
  have hn : 0 < w.n := by have := hw.1; omega
  refine ⟨atomicRun (fun j => ⟨j % w.n, Nat.mod_lt _ hn⟩), atomicRun_adm _ _ w _ trivial ?_⟩
  intro i t
  refine ⟨w.n * t + i.val, ?_, Fin.ext ?_⟩
  · have := Nat.le_mul_of_pos_left t hn
    omega
  · change (w.n * t + i.val) % w.n = i.val
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]

/-- Every run on at least three particles is quiescent and ends in a correct decision. -/
theorem run_ok (H : Ctx w r) : QuietAfter (St w r) ∧ ∃ t, DecidedAt binaryKind tri w (St w r t) := by
  have hn : 0 < w.n := by have := H.hn; omega
  by_cases hP : ∃ k, Perm w (St w r 0) k
  · obtain ⟨k, hk⟩ := hP
    obtain ⟨T, hT⟩ := spread_done H hk
    refine ⟨quiet_perm H hk, T, fun i => ⟨(hT T le_rfl i).2, (invD H T).cont i (hT T le_rfl i).1.1⟩,
      (1 : Fin 3), fun i => (hT T le_rfl i).1.1, ?_⟩
    refine ⟨by decide, fun h => ?_, fun _ => rfl⟩
    have := hk.1
    rw [init_colour, h k] at this
    exact absurd this (by decide)
  · have hP : ∀ j, ¬ Perm w (St w r 0) j := fun j hj => hP ⟨j, hj⟩
    obtain ⟨T, hT⟩ := (none_done H hP).2
    refine ⟨quiet_none H hP, T, fun i => ⟨(hT T le_rfl i).2, (hT T le_rfl i).1.2⟩,
      (2 : Fin 3), fun i => (hT T le_rfl i).1.1, ?_⟩
    refine ⟨by decide, fun _ => rfl, fun h => ?_⟩
    exfalso
    have hc : ∀ i, (St w r 0).colour i = 1 := fun i => by rw [init_colour, h i]; rfl
    obtain ⟨j, hj⟩ := exists_nbr H.hw ⟨0, hn⟩
    exact hP ⟨0, hn⟩ ⟨hc _, Or.inr ⟨j, hj, hc j⟩⟩

theorem solves_three (hw : CAdmits w) (hn : 3 ≤ w.n) : CSolves binaryKind tri w :=
  ⟨exists_run hw, fun _ hr => run_ok ⟨hw, hn, hr⟩⟩

/-! ## Two particles -/

/-- A configuration of the pair algorithm, in three colours. -/
def upState {n : ℕ} (s : CState (Fin n) 2) : CState (Fin n) 3 :=
  ⟨s.shape, fun i => up (s.colour i), fun i => (s.pending i).map upAct, s.done⟩

theorem up_seen {n : ℕ} (s : CState (Fin n) 2) (i : Fin n) (o : LocalOrientation) (x : Node) :
    (seenAt (upState s) i o x).map downSeen = seenAt s i o x := by
  unfold seenAt
  by_cases h : ∃ j, j ≠ i ∧ (s.shape j).head = x
  · have h' : ∃ j, j ≠ i ∧ ((upState s).shape j).head = x := h
    rw [dite_eq_left h, dite_eq_left h']
    simp only [Option.map_some, downSeen, upState, down_up]
    rfl
  · have h' : ¬ ∃ j, j ≠ i ∧ ((upState s).shape j).head = x := h
    rw [dite_eq_right h, dite_eq_right h']
    rfl

theorem up_view {n : ℕ} (s : CState (Fin n) 2) (i : Fin n) (o : LocalOrientation) :
    downView (cview false (upState s) i o) = cview false s i o := by
  unfold downView cview
  congr 1
  · funext d; exact up_seen s i o _
  · funext d e; exact up_seen s i o _

theorem not_many (hn : w.n = 2) (s : CState (Fin w.n) 3) (i : Fin w.n) (o : LocalOrientation) :
    ¬ many (cview false s i o) := by
  have hone : ∀ j k : Fin w.n, j ≠ i → k ≠ i → j = k := by
    intro j k h1 h2
    have := Fin.val_ne_of_ne h1
    have := Fin.val_ne_of_ne h2
    exact Fin.ext (by omega)
  have hs : ∀ x, seenAt s i o x ≠ none → ∃ j, j ≠ i ∧ (s.shape j).head = x := by
    intro x h
    by_contra hno
    exact h (dite_eq_right hno)
  rintro (⟨d, d', hdd, h1, h2⟩ | ⟨d, e, -, h1, h2⟩)
  · obtain ⟨j, j1, j2⟩ := hs _ h1
    obtain ⟨k, k1, k2⟩ := hs _ h2
    rw [hone j k j1 k1, k2] at j2
    exact hdd (vb_toGlobal_injective o (vb_dirVec_inj _ _ (add_left_cancel j2))).symm
  · obtain ⟨j, j1, j2⟩ := hs _ h1
    obtain ⟨k, k1, k2⟩ := hs _ h2
    rw [← hone j k j1 k1, j2] at k2
    exact sf_dir_ne_zero _ (left_eq_add.1 k2)

theorem up_chosen (hn : w.n = 2) (s : CState (Fin w.n) 2) (O : Fin w.n → LocalOrientation)
    (i : Fin w.n) :
    chosen tri false O (upState s) i = upAct (chosen BinaryColours.pairAlgo false O s i) := by
  have h : tri.rule (cview false (upState s) i (O i)) =
      upAct (BinaryColours.pairRule (cview false s i (O i))) :=
    (ite_eq_right (not_many hn _ i (O i))).trans
      (congrArg (fun v => upAct (BinaryColours.pairRule v)) (up_view s i (O i)))
  unfold chosen
  rw [h]
  rfl

theorem up_pend {n : ℕ} (s : CState (Fin n) 2) (i : Fin n) (a : Option (Act 2 Node)) :
    Function.update (upState s).pending i (a.map upAct) =
      fun j => (Function.update s.pending i a j).map upAct := by
  funext j
  by_cases hj : j = i
  · subst hj; simp only [Function.update_self]
  · simp only [Function.update_of_ne hj]; rfl

theorem up_col {n : ℕ} (s : CState (Fin n) 2) (i : Fin n) (p : Act 2 Node) :
    Function.update (upState s).colour i ((upAct p).recolour.getD ((upState s).colour i)) =
      fun j => up (Function.update s.colour i (p.recolour.getD (s.colour i)) j) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self, upAct, upState]
    cases p.recolour <;> rfl
  · simp only [Function.update_of_ne hj]; rfl

theorem up_step (hn : w.n = 2) (s : CState (Fin w.n) 2) (O : Fin w.n → LocalOrientation)
    (e : Event (Fin w.n)) : (upState s).step tri false O e =
      upState (CState.step BinaryColours.pairAlgo false O s e) := by
  cases e with
  | idle => rfl
  | look i =>
    cases hp : s.pending i with
    | none =>
      have hp' : (upState s).pending i = none := congrArg (Option.map upAct) hp
      refine (ite_eq_left hp').trans (Eq.trans ?_ (congrArg upState (ite_eq_left hp).symm))
      have h2 := (congrArg (fun a => Function.update (upState s).pending i (some a))
        (up_chosen hn s O i)).trans (up_pend s i (some _))
      exact congrArg (fun f => (⟨s.shape, fun i => up (s.colour i), f, s.done⟩ :
        CState (Fin w.n) 3)) h2
    | some p =>
      have h0 : s.pending i ≠ none := by rw [hp]; exact Option.some_ne_none _
      have hp' : (upState s).pending i ≠ none := fun h => h0 (Option.map_eq_none_iff.1 h)
      exact (ite_eq_right hp').trans (congrArg upState (ite_eq_right h0).symm)
  | move i =>
    cases hp : s.pending i with
    | none =>
      have hp' : (upState s).pending i = none := congrArg (Option.map upAct) hp
      simp only [CState.step]
      rw [hp, hp']
    | some p =>
      have hp' : (upState s).pending i = some (upAct p) := congrArg (Option.map upAct) hp
      simp only [CState.step]
      rw [hp, hp']
      have e : nextShape (upState s).shape i (upAct p).mv = nextShape s.shape i p.mv := rfl
      cases hx : nextShape s.shape i p.mv with
      | none =>
        rw [hx] at e
        simp only [e, hx]
        exact congrArg (fun f => (⟨s.shape, fun i => up (s.colour i), f, s.done⟩ :
          CState (Fin w.n) 3)) (up_pend s i none)
      | some x =>
        rw [hx] at e
        simp only [e, hx]
        exact congrArg₂ (fun g f => (⟨Function.update s.shape i x, g, f,
          Function.update s.done i (s.done i || p.halt)⟩ : CState (Fin w.n) 3))
          (up_col s i p) (up_pend s i none)

theorem up_run (hn : w.n = 2) (r : Silbot.Run (Fin w.n)) (t : ℕ) :
    crun tri false w r t = upState (crun BinaryColours.pairAlgo false w r t) := by
  induction t with
  | zero =>
    change cinit tri w = upState (cinit BinaryColours.pairAlgo w)
    unfold cinit upState
    congr 1
    funext i
    dsimp only
    split <;> rfl
  | succ t ih =>
    change (crun tri false w r t).step tri false r.orient (r.ev t) = _
    rw [ih]
    exact up_step hn _ _ _

theorem solves_two (hw : CAdmits w) (hn : w.n = 2) : CSolves binaryKind tri w := by
  obtain ⟨-, h⟩ := BinaryColours.pairAlgo_solves hw hn
  refine ⟨exists_run hw, fun r hr => ?_⟩
  have hr' : Adm binaryKind BinaryColours.pairAlgo w r := by
    refine ⟨hr.1, hr.2.1, fun t i => ⟨fun e => ?_, fun e h0 => ?_⟩⟩
    · have h1 : (crun tri false w r t).pending i = none := (hr.2.2 t i).1 e
      rw [up_run hn] at h1
      exact Option.map_eq_none_iff.1 h1
    · refine (hr.2.2 t i).2 e ?_
      change (crun tri false w r t).pending i = none
      rw [up_run hn]
      exact Option.map_eq_none_iff.2 h0
  obtain ⟨h1, t, h2, col, h3, h4⟩ := h r hr'
  change QuietAfter (crun tri false w r) ∧ ∃ t, DecidedAt binaryKind tri w (crun tri false w r t)
  constructor
  · intro t i hd' j hj u hu
    rw [up_run hn] at hd' hj ⊢
    rw [up_run hn]
    obtain ⟨k1, k2⟩ := h1 t i hd' j hj u hu
    exact ⟨k1, congrArg up k2⟩
  · refine ⟨t, ?_⟩
    rw [up_run hn]
    refine ⟨h2, up col, fun i => congrArg up (h3 i), ?_⟩
    have : tri.dec (up col) = BinaryColours.pairAlgo.dec col :=
      (by decide : ∀ c : Fin 2, (if up c = 1 then Verdict.one else Verdict.zero) =
        if c = 0 then Verdict.zero else Verdict.one) col
    rw [this]; exact h4

/-! ## The results -/

/-- **Three colours solve binary consensus** with quiescent termination on every admitted instance:
every simply connected contracted start of at least two particles, every fair run with stale
decisions, all frames. -/
theorem tri_solves (hw : CAdmits w) : CSolves binaryKind tri w := by
  by_cases hn : w.n = 2
  · exact solves_two hw hn
  · exact solves_three hw (by have := hw.1; omega)

/-- From three particles on, no particle ever leaves its node. -/
theorem tri_positions (hw : CAdmits w) (hn : 3 ≤ w.n) (hr : Adm binaryKind tri w r) (t : ℕ)
    (i : Fin w.n) : ((crun tri false w r t).shape i).head = (w.init i).head :=
  (base ⟨hw, hn, hr⟩ t).heads i

/-- From three particles on, every decided configuration has the shape of the start, so it is again an
initial configuration (Def. 1).  The bound `four_colours_of_endsInitial` needs two particles. -/
theorem tri_endsInitial (hw : CAdmits w) (hn : 3 ≤ w.n) : EndsInitial binaryKind tri w := by
  intro r hr t hd'
  have H : Ctx w r := ⟨hw, hn, hr⟩
  have : (crun tri false w r t).shape = w.init := by
    funext i
    have h1 := amp_eq (base H t) (hd'.1 i).2
    have h2 : (w.init i).tail = none := init_cont hw i
    have h3 : w.init i = ⟨(w.init i).head, (w.init i).tail⟩ := rfl
    rw [h2] at h3
    exact h1.trans h3.symm
  change CAdmits { w with init := (crun tri false w r t).shape }
  rw [this]
  exact hw

end BinaryThreeColours

/-- **The row `lb_DiLuna2026Consensus_binary_0` is false at its model.**  [DiLuna2026Consensus] Claim 8
and Corollary 9 (p. 10), binary consensus, say that no algorithm with three colours solves every
instance; `BinaryThreeColours.tri` does. -/
theorem binaryThreeColours_row_false : ¬ Claims.consensus_amoebots.obligation_lb_DiLuna2026Consensus_binary_0
    model_binary model_binary_assumptions := fun h =>
  h ⟨BinaryThreeColours.tri, 0, ⟨_, lineWorld_admits 2 0 le_rfl, trivial⟩, fun _ _ => le_refl 3,
    trivial, trivial, fun _ hw => BinaryThreeColours.tri_solves hw.1⟩

/-- The same with the bound form of the row that `accept.py` reads. -/
theorem binaryThreeColours_refutes :
    ¬ Claims.consensus_amoebots.obligation_lb_DiLuna2026Consensus_binary_0_at_model :=
  binaryThreeColours_row_false

end

end MobilityMatters.Survey.ConsensusAmoebots
