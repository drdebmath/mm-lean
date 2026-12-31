module

public import MobilityMatters.Assemble.GraphAgents.Pebbles

@[expose] public section

/-!
# A finite-state agent with pebbles on the oriented line (hub task #785, graph-agent finding 37)

NOT GENERATED. Additive: no existing file changes. Design contract posted on #785 and approved by
the coordinator on 8 Dec 2026 (conditions 1-5).

## Finding

Engine finding GA-finite-agent: the graph-agent engine implements agent memory only as an
unbounded register (`usesReg`) and has no carried pebbles. The treasure-hunt variant `line-pebbles`
(`Survey/TreasureHunt/Models.lean`, `Claims/TreasureHunt/LinePebbles.lean`) reads a finite-state
agent with pebbles ([Dobrev2026Pebbles]). This file gives that source model its own semantics.
It does not wire the model into the generator. The `VARIANT_MODELS` route and the exemptions in
`scripts/generate_models.py` are posted as 2b patch text on #785.

## The source model ([Dobrev2026Pebbles] §2.1-2.2, LNCS pp. 256-257)

The world is the oriented discrete line `ℤ` with an empty tape. One deterministic agent starts at
`0`, and a stationary treasure lies at an unknown `z ∈ ℤ`. The controller `FSAgent K` has `K`
states. Its only inputs besides the state are whether the present cell holds a pebble and whether
the bag is empty. A nonhalting action rewrites the present cell and moves one edge left or right.
A cell holds at most one indistinguishable pebble. The starting supply `k` is not part of the
controller: it enters only through `hasSupply (some k)`. `none` is the unlimited bag of Thm 8.
Writing a new pebble needs supply; without supply the cell stays empty. The cost is the first
arrival `firstHit` (`hitCost`, cost `0` at `z = 0`, `none` for a missed target). The distance
is `dist z = |z|`. It is not the framework's `size` (`Framework/Core.lean`, node count).

## Rows of the source (text only, NO row booked, NO MODEL in the generated claims)

Write `H(A,k,z)` for the first-hit moves and `W(A,k,d) = max(H(A,k,d), H(A,k,-d))` for `d ≥ 1`
(`worstHit`).
* Thm 5 pp. 267-268 (P2 and the two-pebble lower bound), fixed `k = 2`: the upper bound constructs
  an `A` with `K` states (the displayed construction needs `K ≥ 4`) with `W ≤ C d²/K` **for all
  sufficiently large d**. The lower bound: for every `K`-state solver with `k = 2`, `W ≥ c d²/K`
  **for all sufficiently large d**. The `K` dependence and the eventual-in-`d` qualifier are kept.
  STATED ONLY / text only.
* Thm 7 p. 268 (P1): for each fixed `4 ≤ k ≤ 10` there is a finite controller `A`, independent of
  `z`, with `W/d = O(d^(1/(k-2)))`; for each fixed `k ≥ 11`, `O(10^r d^(1/(4r)))` with `r = ⌊k/5⌋`.
  The corollary with `O(log log d)` pebbles and `O(d log d)` needs a supply that grows with `d`.
  STATED ONLY / text only.
* Thm 8 p. 268: every deterministic finite controller with a bag that never reports empty has
  `W ≥ c d log d` for `d ≥ d₀` (proof omitted in the paper). Text only.
* Thm 4 p. 267: for every `k < 2` and every finite deterministic `A` some `z` is never hit (proof
  omitted in the paper). Text only.
* Thms 9-11 p. 269 change the supply or use randomization. They are outside this model.

## What is proved here

| Item | Lean name | Status |
|---|---|---|
| the supply is never exceeded, carried + placed = `k` | `frun_card_le`, `carried_add_card` | PROVED |
| the engine invariant (≤ 1 label per cell, injective placed labels, carried + placed = `k`) | `Bridged`, `bridged_run`, `run_at_card_le_one`, `run_count` | PROVED |
| bridge to the pebble engine (`GraphAgents/Pebbles.lean`) on `ℤ`, for every `k` | `toProgram`, `bridged_run`, `walk_eq` | PROVED |
| equal first-hit times, derived from run equality | `firstHit_bridge` | PROVED |
| `k = 0` gives back exactly the marker-free controller | `frun_zero_supply`, `restrict0_liftMF` | PROVED |
| separating execution | `separation`, `no_markerFree_rule` | PROVED |

The bridge: `toProgram A k` is a `PebbleProgram` with `k` pebbles, all carried at the start. The
entry port is hidden, port `0` is left and port `1` is right (`lineMoves`). The view is projected to
"a pebble lies here" and "a pebble is carried". Writing on an empty cell drops the least carried
label. Erasing picks up the pebbles of the cell, which by the invariant is the only one there.
`Bridged` relates the node, state and halt flag, and maps the tape to the image of the placed
labels. It also carries injectivity on the placed labels, so it holds the invariant that the
"sole present pebble" and the drop need. The bridge is a trace bridge on `ℤ`. It does not
identify the finite `GraphAgentInstance` worlds of `Core.lean` with `ℤ`.

The older reading: at `k = 0` both input bits are constant (`false`, `true`). The source run is
the run of the marker-free controller `restrict0 A` on the same line with the same moves, with an
empty tape. Every marker-free controller arises in this way (`restrict0_liftMF`).

Separation (`sepAgent`, one state, `k = 1`): on a marked cell erase and go left; on an unmarked
cell with supply, mark and go right; otherwise go left. The positions are `0, 1, 0, -1, 0`. In
rounds 2 and 3 the state, the degree and the entry port (here the configuration's entry field,
which the view hides) agree, but the agent moves left and then right. Hence no rule that sees only
(state, degree, entry) reproduces this run (`no_markerFree_rule`). This is a statement about this
controller only. It does **not** say that one pebble is strictly stronger than every marker-free
finite controller; the example does not show that.
-/

namespace MobilityMatters.Assemble.GraphAgents.FiniteStateAgent

open MobilityMatters.Assemble.GraphAgents.Pebbles

/-! ## The source model -/

/-- What a source controller outputs: its next state, the new content of the present cell
(`true`: a pebble), the direction (`true`: right), and whether it halts. -/
structure FSOut (K : ℕ) where
  next : Fin K
  write : Bool
  right : Bool
  halt : Bool

/-- **A finite controller with `K` states**. Its inputs: whether the present cell holds a pebble,
and whether the bag is empty. The supply `k` is not part of the controller. -/
structure FSAgent (K : ℕ) where
  init : Fin K
  δ : Fin K → Bool → Bool → FSOut K

/-- A configuration of the source model. -/
structure FConf (K : ℕ) where
  pos : ℤ
  state : Fin K
  tape : Finset ℤ
  halted : Bool

/-- The bag is not empty: `some k` is a starting supply of `k` pebbles, `none` an unlimited bag. -/
def hasSupply : Option ℕ → Finset ℤ → Bool
  | none, _ => true
  | some k, tape => decide (tape.card < k)

variable {K : ℕ}

/-- The output of the controller in a configuration. -/
def srcOut (A : FSAgent K) (k : Option ℕ) (c : FConf K) : FSOut K :=
  A.δ c.state (decide (c.pos ∈ c.tape)) (!hasSupply k c.tape)

/-- The tape after writing: a new pebble needs supply (otherwise the cell stays empty). -/
def newTape (o : FSOut K) (k : Option ℕ) (c : FConf K) : Finset ℤ :=
  if o.write then (if hasSupply k c.tape then insert c.pos c.tape else c.tape)
  else c.tape.erase c.pos

/-- The active step. -/
def fact (A : FSAgent K) (k : Option ℕ) (c : FConf K) : FConf K where
  pos := if (srcOut A k c).halt then c.pos
    else if (srcOut A k c).right then c.pos + 1 else c.pos - 1
  state := (srcOut A k c).next
  tape := newTape (srcOut A k c) k c
  halted := (srcOut A k c).halt

/-- One round of the source model. -/
def fstep (A : FSAgent K) (k : Option ℕ) (c : FConf K) : FConf K :=
  if c.halted then c else fact A k c

/-- The source start. -/
def finit (A : FSAgent K) : FConf K := ⟨0, A.init, ∅, false⟩

/-- The source run. -/
def frun (A : FSAgent K) (k : Option ℕ) : ℕ → FConf K
  | 0 => finit A
  | t + 1 => fstep A k (frun A k t)

theorem fstep_of_halted (A : FSAgent K) (k : Option ℕ) {c : FConf K} (hc : c.halted = true) :
    fstep A k c = c := by simp [fstep, hc]

theorem fstep_of_active (A : FSAgent K) (k : Option ℕ) {c : FConf K} (hc : c.halted = false) :
    fstep A k c = fact A k c := by simp [fstep, hc]

theorem frun_card_le (A : FSAgent K) (k t : ℕ) : (frun A (some k) t).tape.card ≤ k := by
  induction t with
  | zero => simp [frun, finit]
  | succ t ih =>
    show (fstep A (some k) (frun A (some k) t)).tape.card ≤ k
    cases hc : (frun A (some k) t).halted
    · rw [fstep_of_active A _ hc]
      simp only [fact, newTape]
      split
      · split
        · rename_i hs
          simp only [hasSupply, decide_eq_true_eq] at hs
          exact (Finset.card_insert_le _ _).trans hs
        · exact ih
      · exact (Finset.card_erase_le).trans ih
    · rw [fstep_of_halted A _ hc]; exact ih

/-- The carried pebbles of the source. -/
def carried (k : ℕ) (c : FConf K) : ℕ := k - c.tape.card

theorem carried_add_card (A : FSAgent K) (k t : ℕ) :
    carried k (frun A (some k) t) + (frun A (some k) t).tape.card = k :=
  Nat.sub_add_cancel (frun_card_le A k t)

theorem unlimited_never_empty (tape : Finset ℤ) : hasSupply none tape = true := rfl

/-! ## First hit -/

open Classical in
noncomputable def firstHit (f : ℕ → ℤ) (z : ℤ) : Option ℕ :=
  if h : ∃ t, f t = z then some (Nat.find h) else none

theorem firstHit_eq_some_iff (f : ℕ → ℤ) (z : ℤ) (T : ℕ) :
    firstHit f z = some T ↔ f T = z ∧ ∀ t < T, f t ≠ z := by
  classical
  unfold firstHit
  split
  · rename_i h
    rw [Option.some.injEq, Nat.find_eq_iff]
  · rename_i h
    exact ⟨fun hc => by simp at hc, fun hT => absurd ⟨T, hT.1⟩ h⟩

noncomputable def hitCost (A : FSAgent K) (k : Option ℕ) (z : ℤ) : Option ℕ :=
  firstHit (fun t => (frun A k t).pos) z

def dist (z : ℤ) : ℕ := z.natAbs

noncomputable def worstHit (A : FSAgent K) (k : Option ℕ) (d : ℕ) : Option ℕ :=
  match hitCost A k d, hitCost A k (-(d : ℤ)) with
  | some a, some b => some (max a b)
  | _, _ => none

theorem hitCost_zero (A : FSAgent K) (k : Option ℕ) : hitCost A k 0 = some 0 := by
  rw [hitCost, firstHit_eq_some_iff]
  exact ⟨rfl, fun t ht => absurd ht (Nat.not_lt_zero t)⟩

/-! ## The marker-free reading -/

structure MFOut (K : ℕ) where
  next : Fin K
  right : Bool
  halt : Bool

structure MFAgent (K : ℕ) where
  init : Fin K
  δ : Fin K → MFOut K

structure MFConf (K : ℕ) where
  pos : ℤ
  state : Fin K
  halted : Bool

def mfstep (B : MFAgent K) (c : MFConf K) : MFConf K :=
  if c.halted then c else
    ⟨if (B.δ c.state).halt then c.pos else if (B.δ c.state).right then c.pos + 1 else c.pos - 1,
      (B.δ c.state).next, (B.δ c.state).halt⟩

theorem mfstep_of_active (B : MFAgent K) {c : MFConf K} (hc : c.halted = false) :
    mfstep B c = ⟨if (B.δ c.state).halt then c.pos else if (B.δ c.state).right then c.pos + 1
      else c.pos - 1, (B.δ c.state).next, (B.δ c.state).halt⟩ := by simp [mfstep, hc]

def mfrun (B : MFAgent K) : ℕ → MFConf K
  | 0 => ⟨0, B.init, false⟩
  | t + 1 => mfstep B (mfrun B t)

def restrict0 (A : FSAgent K) : MFAgent K :=
  ⟨A.init, fun s => ⟨(A.δ s false true).next, (A.δ s false true).right, (A.δ s false true).halt⟩⟩

def liftMF (B : MFAgent K) : FSAgent K :=
  ⟨B.init, fun s _ _ => ⟨(B.δ s).next, false, (B.δ s).right, (B.δ s).halt⟩⟩

theorem restrict0_liftMF (B : MFAgent K) : restrict0 (liftMF B) = B := rfl

theorem frun_zero_supply (A : FSAgent K) (t : ℕ) :
    (frun A (some 0) t).tape = ∅ ∧ (frun A (some 0) t).pos = (mfrun (restrict0 A) t).pos ∧
    (frun A (some 0) t).state = (mfrun (restrict0 A) t).state ∧
    (frun A (some 0) t).halted = (mfrun (restrict0 A) t).halted := by
  induction t with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ t ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    show (fstep A _ (frun A _ t)).tape = ∅ ∧ (fstep A _ (frun A _ t)).pos = (mfstep _ (mfrun _ t)).pos ∧
      (fstep A _ (frun A _ t)).state = (mfstep _ (mfrun _ t)).state ∧
      (fstep A _ (frun A _ t)).halted = (mfstep _ (mfrun _ t)).halted
    cases hc : (frun A (some 0) t).halted
    · have hm : (mfrun (restrict0 A) t).halted = false := h4 ▸ hc
      have ho : srcOut A (some 0) (frun A (some 0) t) = A.δ (frun A (some 0) t).state false true := by
        simp [srcOut, h1, hasSupply]
      rw [fstep_of_active A _ hc]
      rw [mfstep_of_active _ hm]
      simp only [fact, newTape, ho, h1]
      refine ⟨by simp [hasSupply], ?_, ?_, ?_⟩ <;> simp only [h2, h3] <;> rfl
    · have hm : (mfrun (restrict0 A) t).halted = true := h4 ▸ hc
      rw [fstep_of_halted A _ hc]
      have hs : mfstep (restrict0 A) (mfrun (restrict0 A) t) = mfrun (restrict0 A) t := by
        simp [mfstep, hm]
      rw [hs]
      exact ⟨h1, h2, h3, h4⟩

/-! ## The bridge to the pebble engine -/

def lineMoves : PortMoves ℤ where
  deg _ := 2
  next v j := if j = 0 then v - 1 else v + 1
  entry _ j := if j = 0 then some 1 else some 0

def lineSlot : PebbleSlot := pebblesSlot false

def toAction {k : ℕ} (o : FSOut K) (here carried : Finset (Fin k)) : PebbleAction k where
  pick := if o.write then ∅ else here
  drop := if o.write then
      (if here.Nonempty then ∅ else if hc : carried.Nonempty then {carried.min' hc} else ∅)
    else ∅
  move := if o.halt then none else some (if o.right then 1 else 0)
  halt := o.halt

def toProgram (A : FSAgent K) (k : ℕ) : PebbleProgram where
  pebbles := k
  states := K
  hstates := A.init.pos
  init := A.init
  step s v := ((A.δ s (decide v.here.Nonempty) (!decide v.carried.Nonempty)).next,
    toAction (A.δ s (decide v.here.Nonempty) (!decide v.carried.Nonempty)) v.here v.carried)

def engOut (A : FSAgent K) (k : ℕ) (e : PConf ℤ (toProgram A k)) : FSOut K :=
  A.δ e.state (decide e.here.Nonempty) (!decide e.carried.Nonempty)

structure Bridged (A : FSAgent K) (k : ℕ) (e : PConf ℤ (toProgram A k)) (c : FConf K) : Prop where
  node : e.node = c.pos
  state : e.state = c.state
  halted : e.halted = c.halted
  mem : ∀ v, v ∈ c.tape ↔ ∃ q, e.pos q = some v
  inj : ∀ q q' v, e.pos q = some v → e.pos q' = some v → q = q'

variable {A : FSAgent K} {k : ℕ} {e : PConf ℤ (toProgram A k)} {c : FConf K}

theorem tape_card (h : Bridged A k e c) : e.carried.card + c.tape.card = k := by
  have himg : c.tape = (Finset.univ.filter (fun q => ¬ e.pos q = none)).image
      (fun q => (e.pos q).getD 0) := by
    ext v
    rw [h.mem v]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, hq⟩; exact ⟨q, by simp [hq], by simp [hq]⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hq
      exact ⟨q, by simp [hw]⟩
  have hinj : Set.InjOn (fun q => (e.pos q).getD 0)
      ↑(Finset.univ.filter (fun q => ¬ e.pos q = none)) := by
    intro q hq q' hq' heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq hq'
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hq
    obtain ⟨w', hw'⟩ := Option.ne_none_iff_exists'.mp hq'
    simp only [hw, hw', Option.getD_some] at heq
    subst heq
    exact h.inj q q' w hw hw'
  rw [himg, Finset.card_image_of_injOn hinj]
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (toProgram A k).pebbles)))
    (fun q => e.pos q = none)
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact this

theorem here_iff (h : Bridged A k e c) : e.here.Nonempty ↔ c.pos ∈ c.tape := by
  rw [h.mem]
  constructor
  · rintro ⟨q, hq⟩
    simp only [PConf.here, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact ⟨q, hq.trans (by rw [h.node])⟩
  · rintro ⟨q, hq⟩
    exact ⟨q, by simp only [PConf.here, Finset.mem_filter, Finset.mem_univ, true_and]; rw [hq, h.node]⟩

theorem carried_iff (h : Bridged A k e c) : e.carried.Nonempty ↔ c.tape.card < k := by
  rw [← Finset.card_pos]; have := tape_card h; omega

theorem engOut_eq (h : Bridged A k e c) : engOut A k e = srcOut A (some k) c := by
  unfold engOut srcOut
  rw [h.state, decide_eq_decide.mpr (here_iff h)]
  simp only [hasSupply]
  rw [decide_eq_decide.mpr (carried_iff h)]

theorem step_fields (e : PConf ℤ (toProgram A k)) (he : e.halted = false) :
    (step lineSlot lineMoves e).node = (if (engOut A k e).halt then e.node
      else if (engOut A k e).right then e.node + 1 else e.node - 1) ∧
    (step lineSlot lineMoves e).state = (engOut A k e).next ∧
    (step lineSlot lineMoves e).halted = (engOut A k e).halt ∧
    (step lineSlot lineMoves e).entry = (if (engOut A k e).halt then e.entry
      else some (if (engOut A k e).right then 0 else 1)) ∧
    (step lineSlot lineMoves e).pos = movePebbles e (toAction (engOut A k e) e.here e.carried) := by
  have hout : (toProgram A k).step e.state (view lineSlot lineMoves e) =
      ((engOut A k e).next, toAction (engOut A k e) e.here e.carried) := rfl
  simp only [step, he, hout, Bool.false_eq_true, ite_false]
  cases hh : (engOut A k e).halt <;> cases hr : (engOut A k e).right <;>
    simp [toAction, hh, hr, lineMoves] <;> rfl

theorem tape_step (h : Bridged A k e c) (o : FSOut K) :
    (∀ v, v ∈ newTape o (some k) c ↔
      ∃ q, movePebbles e (toAction o e.here e.carried) q = some v) ∧
    (∀ q q' v, movePebbles e (toAction o e.here e.carried) q = some v →
      movePebbles e (toAction o e.here e.carried) q' = some v → q = q') := by
  cases hw : o.write
  · have hpos : ∀ q, movePebbles e (toAction o e.here e.carried) q =
        if e.pos q = some e.node then none else e.pos q := by
      intro q; simp [movePebbles, toAction, hw, PConf.here]
    have ht : newTape o (some k) c = c.tape.erase c.pos := by simp [newTape, hw]
    rw [ht]
    refine ⟨fun v => ?_, fun q q' v hq hq' => ?_⟩
    · rw [Finset.mem_erase, h.mem]
      constructor
      · rintro ⟨hne, q, hq⟩
        refine ⟨q, ?_⟩
        rw [hpos, ite_eq_right (by rw [hq, h.node]; exact fun hh => hne (Option.some.inj hh)), hq]
      · rintro ⟨q, hq⟩
        rw [hpos] at hq
        by_cases hc : e.pos q = some e.node
        · rw [ite_eq_left hc] at hq; exact absurd hq (by simp)
        · rw [ite_eq_right hc] at hq
          exact ⟨fun hv => hc (hq.trans (by rw [hv, h.node])), q, hq⟩
    · rw [hpos] at hq hq'
      by_cases hc : e.pos q = some e.node
      · rw [ite_eq_left hc] at hq; exact absurd hq (by simp)
      by_cases hc' : e.pos q' = some e.node
      · rw [ite_eq_left hc'] at hq'; exact absurd hq' (by simp)
      rw [ite_eq_right hc] at hq; rw [ite_eq_right hc'] at hq'
      exact h.inj q q' v hq hq'
  · by_cases hhere : e.here.Nonempty
    · have hpos : movePebbles e (toAction o e.here e.carried) = e.pos := by
        funext q; simp [movePebbles, toAction, hw, hhere]
      have ht : newTape o (some k) c = c.tape := by
        have hm := (here_iff h).mp hhere
        simp only [newTape, hw, ite_true]
        split
        · exact Finset.insert_eq_of_mem hm
        · rfl
      rw [hpos, ht]; exact ⟨h.mem, h.inj⟩
    · by_cases hcar : e.carried.Nonempty
      · have hm0 : e.pos (e.carried.min' hcar) = none :=
          (Finset.mem_filter.mp (e.carried.min'_mem hcar)).2
        obtain ⟨q0, hq0⟩ : ∃ q0, q0 = e.carried.min' hcar := ⟨_, rfl⟩
        have hq0none : e.pos q0 = none := hq0 ▸ hm0
        have hpos : ∀ q, movePebbles e (toAction o e.here e.carried) q =
            if q = q0 then some e.node else e.pos q := by
          intro q
          rw [hq0]
          by_cases hq : q = e.carried.min' hcar
          · subst hq; simp [movePebbles, toAction, hw, hhere, hcar, hm0]
          · simp [movePebbles, toAction, hw, hhere, hcar, hq]
        have ht : newTape o (some k) c = insert c.pos c.tape := by
          have hs : c.tape.card < k := (carried_iff h).mp hcar
          simp [newTape, hw, hasSupply, hs]
        have hnot : ∀ q, e.pos q ≠ some e.node := by
          intro q hq; exact hhere ⟨q, by simp [PConf.here, hq]⟩
        rw [ht]
        refine ⟨fun v => ?_, fun q q' v hq hq' => ?_⟩
        · rw [Finset.mem_insert, h.mem]
          constructor
          · rintro (rfl | ⟨q, hq⟩)
            · exact ⟨q0, by rw [hpos, ite_eq_left rfl, h.node]⟩
            · refine ⟨q, ?_⟩
              have : q ≠ q0 := by rintro rfl; rw [hq0none] at hq; exact absurd hq (by simp)
              rw [hpos, ite_eq_right this, hq]
          · rintro ⟨q, hq⟩
            rw [hpos] at hq
            by_cases hqq : q = q0
            · rw [ite_eq_left hqq] at hq; left; rw [← h.node]; exact (Option.some.inj hq).symm
            · rw [ite_eq_right hqq] at hq; exact Or.inr ⟨q, hq⟩
        · rw [hpos] at hq hq'
          by_cases ha : q = q0 <;> by_cases hb : q' = q0
          · rw [ha, hb]
          · rw [ite_eq_left ha] at hq; rw [ite_eq_right hb] at hq'
            exact absurd (hq'.trans hq.symm) (hnot q')
          · rw [ite_eq_right ha] at hq; rw [ite_eq_left hb] at hq'
            exact absurd (hq.trans hq'.symm) (hnot q)
          · rw [ite_eq_right ha] at hq; rw [ite_eq_right hb] at hq'
            exact h.inj q q' v hq hq'
      · have hpos : movePebbles e (toAction o e.here e.carried) = e.pos := by
          funext q; simp [movePebbles, toAction, hw, hhere, hcar]
        have ht : newTape o (some k) c = c.tape := by
          have hs : ¬ c.tape.card < k := fun hs => hcar ((carried_iff h).mpr hs)
          simp [newTape, hw, hasSupply, hs]
        rw [hpos, ht]; exact ⟨h.mem, h.inj⟩

theorem bridged_step (h : Bridged A k e c) :
    Bridged A k (step lineSlot lineMoves e) (fstep A (some k) c) := by
  cases hc : c.halted
  · have he : e.halted = false := h.halted.trans hc
    obtain ⟨h1, h2, h3, -, h5⟩ := step_fields e he
    rw [engOut_eq h] at h1 h2 h3 h5
    obtain ⟨hm, hi⟩ := tape_step h (srcOut A (some k) c)
    rw [fstep_of_active A _ hc]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [h1, h.node]; rfl
    · rw [h2]; rfl
    · rw [h3]; rfl
    · intro v; rw [h5]; exact hm v
    · rw [h5]; exact hi
  · have he : e.halted = true := h.halted.trans hc
    have hs : step lineSlot lineMoves e = e := by simp [step, he]
    rw [hs, fstep_of_halted A _ hc]; exact h

theorem bridged_init (A : FSAgent K) (k : ℕ) :
    Bridged A k (initConf lineSlot (toProgram A k) 0) (finit A) where
  node := rfl
  state := rfl
  halted := rfl
  mem v := by simp [initConf, lineSlot, pebblesSlot, finit]
  inj q _ v hq := by simp [initConf, lineSlot, pebblesSlot] at hq

theorem bridged_run (A : FSAgent K) (k t : ℕ) :
    Bridged A k (run lineSlot lineMoves (toProgram A k) 0 t) (frun A (some k) t) := by
  induction t with
  | zero => exact bridged_init A k
  | succ t ih => exact bridged_step ih

theorem walk_eq (A : FSAgent K) (k : ℕ) :
    walk lineSlot lineMoves (toProgram A k) 0 = fun t => (frun A (some k) t).pos :=
  funext fun t => (bridged_run A k t).node

theorem firstHit_bridge (A : FSAgent K) (k : ℕ) (z : ℤ) :
    firstHit (walk lineSlot lineMoves (toProgram A k) 0) z = hitCost A (some k) z := by
  rw [walk_eq]; rfl

theorem run_at_card_le_one (A : FSAgent K) (k t : ℕ) (v : ℤ) :
    ((run lineSlot lineMoves (toProgram A k) 0 t).at v).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [PConf.at, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact (bridged_run A k t).inj a b v ha hb

theorem run_count (A : FSAgent K) (k t : ℕ) :
    (run lineSlot lineMoves (toProgram A k) 0 t).carried.card + (frun A (some k) t).tape.card = k :=
  tape_card (bridged_run A k t)

/-! ## The separating execution -/

def sepAgent : FSAgent 1 :=
  ⟨0, fun _ marked bagEmpty =>
    if marked then ⟨0, false, false, false⟩
    else if !bagEmpty then ⟨0, true, true, false⟩ else ⟨0, false, false, false⟩⟩

theorem run_entry_succ (A : FSAgent K) (k t : ℕ) (hh : (frun A (some k) t).halted = false) :
    (run lineSlot lineMoves (toProgram A k) 0 (t + 1)).entry =
      if (srcOut A (some k) (frun A (some k) t)).halt then
        (run lineSlot lineMoves (toProgram A k) 0 t).entry
      else some (if (srcOut A (some k) (frun A (some k) t)).right then 0 else 1) := by
  have h := bridged_run A k t
  have he := h.halted.trans hh
  rw [show run lineSlot lineMoves (toProgram A k) 0 (t + 1) =
    step lineSlot lineMoves (run lineSlot lineMoves (toProgram A k) 0 t) from rfl,
    (step_fields _ he).2.2.2.1, engOut_eq h]

theorem sep_src :
    (frun sepAgent (some 1) 2).pos = 0 ∧ (frun sepAgent (some 1) 3).pos = -1 ∧
    (frun sepAgent (some 1) 4).pos = 0 ∧
    (frun sepAgent (some 1) 1).halted = false ∧ (frun sepAgent (some 1) 2).halted = false ∧
    (srcOut sepAgent (some 1) (frun sepAgent (some 1) 1)).halt = false ∧
    (srcOut sepAgent (some 1) (frun sepAgent (some 1) 1)).right = false ∧
    (srcOut sepAgent (some 1) (frun sepAgent (some 1) 2)).halt = false ∧
    (srcOut sepAgent (some 1) (frun sepAgent (some 1) 2)).right = false := by
  decide

theorem separation :
    let E := run lineSlot lineMoves (toProgram sepAgent 1) 0
    (E 2).state = (E 3).state ∧ lineMoves.deg (E 2).node = lineMoves.deg (E 3).node ∧
    (E 2).entry = (E 3).entry ∧ (E 3).node = (E 2).node - 1 ∧ (E 4).node = (E 3).node + 1 := by
  intro E
  obtain ⟨p2, p3, p4, h1, h2, o1h, o1r, o2h, o2r⟩ := sep_src
  have n2 := (bridged_run sepAgent 1 2).node
  have n3 := (bridged_run sepAgent 1 3).node
  have n4 := (bridged_run sepAgent 1 4).node
  have e2 := run_entry_succ sepAgent 1 1 h1
  have e3 := run_entry_succ sepAgent 1 2 h2
  rw [o1h, o1r] at e2; rw [o2h, o2r] at e3
  refine ⟨Subsingleton.elim (α := Fin 1) _ _, rfl, ?_, ?_, ?_⟩
  · simp only [E]; rw [e2, e3]; rfl
  · simp only [E]; rw [n2, n3, p2, p3]; rfl
  · simp only [E]; rw [n3, n4, p3, p4]; rfl

theorem no_markerFree_rule :
    ¬ ∃ f : Fin (toProgram sepAgent 1).states → ℕ → Option ℕ → ℤ, ∀ t,
      (run lineSlot lineMoves (toProgram sepAgent 1) 0 (t + 1)).node =
        (run lineSlot lineMoves (toProgram sepAgent 1) 0 t).node +
          f (run lineSlot lineMoves (toProgram sepAgent 1) 0 t).state
            (lineMoves.deg (run lineSlot lineMoves (toProgram sepAgent 1) 0 t).node)
            (run lineSlot lineMoves (toProgram sepAgent 1) 0 t).entry := by
  rintro ⟨f, hf⟩
  obtain ⟨hs, hd, hen, h3, h4⟩ := separation
  have a := hf 2
  have b := hf 3
  have key : f (run lineSlot lineMoves (toProgram sepAgent 1) 0 2).state
      (lineMoves.deg (run lineSlot lineMoves (toProgram sepAgent 1) 0 2).node)
      (run lineSlot lineMoves (toProgram sepAgent 1) 0 2).entry =
    f (run lineSlot lineMoves (toProgram sepAgent 1) 0 3).state
      (lineMoves.deg (run lineSlot lineMoves (toProgram sepAgent 1) 0 3).node)
      (run lineSlot lineMoves (toProgram sepAgent 1) 0 3).entry := by
    rw [hs, hd, hen]
  have h3' : (run lineSlot lineMoves (toProgram sepAgent 1) 0 3).node =
      (run lineSlot lineMoves (toProgram sepAgent 1) 0 2).node - 1 := h3
  have h4' : (run lineSlot lineMoves (toProgram sepAgent 1) 0 4).node =
      (run lineSlot lineMoves (toProgram sepAgent 1) 0 3).node + 1 := h4
  simp only [Nat.reduceAdd] at a b
  rw [← key] at b
  generalize f (run lineSlot lineMoves (toProgram sepAgent 1) 0 2).state
      (lineMoves.deg (run lineSlot lineMoves (toProgram sepAgent 1) 0 2).node)
      (run lineSlot lineMoves (toProgram sepAgent 1) 0 2).entry = x at a b
  omega

end MobilityMatters.Assemble.GraphAgents.FiniteStateAgent
