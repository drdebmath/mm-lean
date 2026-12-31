module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation
public import MobilityMatters.Survey.BlackHoleSearch.TokensLivelockCentreReach
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolBookInv

@[expose] public section

/-!
# Dobrev et al. (2013), Lemma 14 (p. 43), Grab-Token (Alg. 5, p. 36): the empty-handed sweep H -> Sr_p -> H -> Sr_o -> H

Piece of hub #3255 (`TokensLivelockDepGrab.dobrev_grab_departures_stop`), which is proved from
this stub and its three siblings. Source: Dobrev, Flocchini, Kralovic, Santoro, TCS 472 (2013)
[Dobrev2013Tokens]. Protocol `TokensProtocolImplementation.dobrevProtocol w` (hub #16 as repaired
by #3112) in the native semantics of `TokenPlaces.lean`.

Proof: after `T` no place changes, so no take happens. Any reachable memory with a grab frame
(`grab0`–`grab3`) has one of seven top shapes (`GrabStk`, `memReach_grabStk`), carries no token
(`reachable_grab_carry_zero`), and satisfies the positional/trace invariant (`GSI`,
`memReach_GSI`). Since `inhibit` blocks `r4auto` whenever a grab frame is on the stack, every
arrival of the live agent advances through `.route`/`home` (cancelling the trace back to `H`) and
then around the empty-handed loop `grab0` (at `H`) → `grab1` (at `Sr_p`) → `grab2` (at `H`) →
`grab3` (at `Sr_o`) → `grab0` (`step_grab0`–`step_grab3`). Every grab frame takes when the centre
holds a token, contradicting constant places after `T`, so all three centres are empty at `t + 1`.

| Source | Lean name | Status |
|---|---|---|
| Lemma 14 (p. 43) with Alg. 5 (p. 36): after the token places stop changing, a live agent in Grab-Token (outside Explore) sees the centres of H, Sr1, Sr2 empty | `dobrev_grab_sweep` | PROVED |
| Grab stack shapes (at most one grab frame, only `.route`/`home` from `wk1` above `grab0`) | `GrabStk`, `memReach_grabStk` | PROVED |
| Trace/pending invariant for `sus0`–`sus4`, `r4grab`, `scan _ false true`, `grab0`–`grab3` | `GSI`, `memReach_GSI` | PROVED |
| Carry-0 invariant: any live reachable agent with a grab frame carries no token | `reachable_grab_carry_zero` | PROVED |
| Arrival stepping and the empty-handed sweep `H -> Sr_p -> H -> Sr_o -> H` | `next_arrival`, `step_grab0`–`step_grab3`, `sweep_from_grab1` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensLivelockGrabSweep
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

/-! ## Grab stack shape and trace/pending invariants -/

/-- Whether a control frame is one of the Grab-Token frames (`grab0`–`grab3`). -/
def isGrab : Fr → Bool
  | .grab0 | .grab1 | .grab2 | .grab3 => true
  | _ => false

/-- Whether the control stack contains a Grab-Token frame. -/
def hasGrab (stk : List Fr) : Bool := stk.any isGrab

/-- If `hasGrab stk = true`, i.e. some frame of `stk` is one of `grab0`–`grab3`, then `inhibit stk = true`: the presence of a Grab-Token frame inhibits `r4auto`. -/
theorem inhibit_of_hasGrab {stk : List Fr} (h : hasGrab stk = true) :
    inhibit stk = true := by
  simp only [hasGrab, inhibit, List.any_eq_true] at h ⊢
  obtain ⟨f, hf, hfg⟩ := h
  refine ⟨f, hf, ?_⟩
  cases f <;> simp_all [isGrab]

/-- Every reachable stack with a grab frame has at most one grab frame and only the
`.route`/`home` prefix pushed by `wk1` above `grab0`. -/
def GrabStk (p : ℕ) (stk : List Fr) : Prop :=
  hasGrab stk = false ∨
  ∃ rest, hasGrab rest = false ∧ (
    stk = .route [p] :: .home :: .grab0 :: rest ∨
    stk = .route [] :: .home :: .grab0 :: rest ∨
    stk = .home :: .grab0 :: rest ∨
    stk = .grab0 :: rest ∨
    stk = .grab1 :: rest ∨
    stk = .grab2 :: rest ∨
    stk = .grab3 :: rest)

/-- The `ResGrabStk` predicate on a result of a step: for `.act`, `.ctl` and `.fin` results, the resulting memory `m'` satisfies `GrabStk (primP m') m'.stk`, with the primary store `primP m'` read from the resulting memory. -/
def ResGrabStk : Res → Prop
  | .act _ _ _ m' => GrabStk (primP m') m'.stk
  | .ctl m' => GrabStk (primP m') m'.stk
  | .fin _ m' => GrabStk (primP m') m'.stk

/-- If `hasGrab (fr :: l) = false`, then neither the head frame `fr` nor the tail `l` contains a Grab-Token frame: `isGrab fr = false` and `hasGrab l = false`. -/
theorem hasGrab_cons_false {fr : Fr} {l : List Fr} (h : hasGrab (fr :: l) = false) :
    isGrab fr = false ∧ hasGrab l = false := by
  simpa [hasGrab] using h

/-- The Grab-Token test on a cons stack unfolds definitionally: `hasGrab (f :: l)` is `isGrab f || hasGrab l`. -/
theorem hasGrab_cons (f : Fr) (l : List Fr) : hasGrab (f :: l) = (isGrab f || hasGrab l) := rfl

/-- The empty stack contains no Grab-Token frame: `hasGrab [] = false`. -/
theorem hasGrab_nil : hasGrab [] = false := rfl

/-- One step preserves the Grab-Token stack shape: if `GrabStk (primP m) (fr :: m.stk)`, i.e. the stack with `fr` on top of `m.stk` has at most one grab frame in one of the seven permitted shapes, then `ResGrabStk (step1 N Δ v m fr)`. -/
theorem step1_grabStk (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr)
    (h : GrabStk (primP m) (fr :: m.stk)) : ResGrabStk (step1 N Δ v m fr) := by
  rcases h with hng | ⟨rest, hrest, hshape⟩
  · obtain ⟨hfr, htl⟩ := hasGrab_cons_false hng
    cases fr
    case scan x here prog =>
      cases here <;> cases prog <;> simp only [step1] <;> (repeat' split) <;>
        exact Or.inl (by simp [hasGrab_cons, isGrab, push, htl])
    case grab0 => simp [isGrab] at hfr
    case grab1 => simp [isGrab] at hfr
    case grab2 => simp [isGrab] at hfr
    case grab3 => simp [isGrab] at hfr
    case wk1 =>
      simp only [step1]
      split
      · exact Or.inl htl
      · exact Or.inr ⟨m.stk, htl, Or.inl rfl⟩
    case sus2 =>
      simp only [step1]
      split
      · exact Or.inr ⟨m.stk, htl, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
      · split
        · exact Or.inl (by simp [hasGrab_cons, isGrab, push, htl])
        · exact Or.inl (by simp [hasGrab_cons, isGrab, push, htl])
    case sus3 =>
      simp only [step1]
      split
      · exact Or.inr ⟨m.stk, htl, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
      · exact Or.inl (by simp [hasGrab_cons, isGrab, push, htl])
    case sus4 =>
      simp only [step1]
      split
      · exact Or.inr ⟨m.stk, htl, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
      · exact Or.inl (by simp [hasGrab_cons, isGrab, push, htl])
    case r4grab wake =>
      simp only [step1]
      split
      · exact Or.inr ⟨.r4wake wake :: m.stk, by simp [hasGrab_cons, isGrab, htl],
          Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
      · exact Or.inl (by simp [hasGrab_cons, isGrab, push, htl])
    all_goals
      simp only [step1]
      (repeat' split) <;>
        exact Or.inl (by simp [hasGrab_cons, hasGrab_nil, isGrab, push, addNode, addQuasi, htl])
  · rcases hshape with h1 | h1 | h1 | h1 | h1 | h1 | h1
    · injection h1 with hfr htl; subst hfr
      simp only [step1, ResGrabStk, push, htl]
      exact Or.inr ⟨rest, hrest, Or.inr (Or.inl rfl)⟩
    · injection h1 with hfr htl; subst hfr
      simp only [step1, ResGrabStk, htl]
      exact Or.inr ⟨rest, hrest, Or.inr (Or.inr (Or.inl rfl))⟩
    · injection h1 with hfr htl; subst hfr
      simp only [step1]
      cases m.trace with
      | nil =>
        simp only [ResGrabStk, htl]
        exact Or.inr ⟨rest, hrest, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
      | cons s tl =>
        simp only [ResGrabStk, push, htl]
        exact Or.inr ⟨rest, hrest, Or.inr (Or.inr (Or.inl rfl))⟩
    · injection h1 with hfr htl; subst hfr
      simp only [step1]
      split
      · exact Or.inl (htl ▸ hrest)
      · split
        · exact Or.inl (htl ▸ hrest)
        · exact Or.inr ⟨rest, hrest, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [push, htl])))))⟩
    · injection h1 with hfr htl; subst hfr
      simp only [step1]
      split
      · exact Or.inl (htl ▸ hrest)
      · exact Or.inr ⟨rest, hrest, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [push, htl]))))))⟩
    · injection h1 with hfr htl; subst hfr
      simp only [step1]
      split
      · exact Or.inl (htl ▸ hrest)
      · exact Or.inr ⟨rest, hrest, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [push, htl]))))))⟩
    · injection h1 with hfr htl; subst hfr
      simp only [step1]
      split
      · cases ((if 1 - primP m = 0 then m.sr1 else m.sr2) || m.stk.contains Fr.r4fin)
        · exact Or.inl (by simp [hasGrab_cons, hasGrab_nil, isGrab])
        · exact Or.inl (htl ▸ hrest)
      · exact Or.inr ⟨rest, hrest, Or.inr (Or.inr (Or.inr (Or.inl (by simp [push, htl]))))⟩

/-- Running `exec` for `f` fuel preserves the Grab-Token stack shape: for every `f` and `m`, if `GrabStk (primP m) m.stk` then `ResGrabStk (exec N Δ v f m)`. -/
theorem exec_grabStk (N Δ : ℕ) (v : NView) : ∀ (f : ℕ) (m : Mem),
    GrabStk (primP m) m.stk → ResGrabStk (exec N Δ v f m)
  | 0, m, h => h
  | f + 1, m, h => by
    simp only [exec]
    rcases hs : m.stk with _ | ⟨fr, rest⟩
    · exact Or.inl (by simp [hasGrab, hs])
    · have hr := step1_grabStk N Δ v { m with stk := rest } fr (by simpa [primP, hs] using h)
      dsimp only
      rcases h1 : step1 N Δ v { m with stk := rest } fr with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
      · rw [h1] at hr; exact hr
      · rw [h1] at hr; exact exec_grabStk N Δ v f m' hr
      · rw [h1] at hr; exact hr

/-- Arriving does not change the primary store: `primP (arrive u m) = primP m` for every view `u` and memory `m`. -/
theorem arrive_primP (u : NView) (m : Mem) : primP (arrive u m) = primP m := by
  unfold arrive; split <;> (try split) <;> rfl

/-- The automatic R4 step preserves the Grab-Token stack shape: if `GrabStk (primP m) m.stk` then `GrabStk (primP (r4auto u m)) (r4auto u m).stk`. -/
theorem r4auto_grabStk (u : NView) (m : Mem) (h : GrabStk (primP m) m.stk) :
    GrabStk (primP (r4auto u m)) (r4auto u m).stk := by
  unfold r4auto
  split
  · exact Or.inl (by simp [hasGrab_cons, hasGrab_nil, isGrab])
  · exact h

/-- Every memory reachable under `TokensLivelockCentreMemReach.MemReach N Δ m` satisfies the Grab-Token stack shape `GrabStk (primP m) m.stk`. -/
theorem memReach_grabStk {N Δ : ℕ} {m : Mem} (hm : TokensLivelockCentreMemReach.MemReach N Δ m) :
    GrabStk (primP m) m.stk := by
  induction hm with
  | init => exact Or.inl (by simp [mem0, hasGrab_cons, hasGrab_nil, isGrab])
  | @step m m' s u _ hs _ _ _ hm' ih =>
    have h1 : GrabStk (primP (r4auto u (arrive u m))) (r4auto u (arrive u m)).stk :=
      r4auto_grabStk u _ (by rw [arrive_primP, TokensLivelockCentreMemReach.arrive_stk]; exact ih)
    have hR := exec_grabStk N Δ u 256 _ h1
    unfold coreRule at hm'
    rw [hs] at hm'
    simp only at hm'
    rcases hx : exec N Δ u 256 (r4auto u (arrive u m)) with ⟨o, a, wf, m1⟩ | m1 | ⟨g, m1⟩ <;>
      rw [hx] at hR hm'
    · cases a with
      | wait =>
        simp only [Encodable.encodek, Option.some.injEq] at hm'
        subst hm'; exact hR
      | go p =>
        dsimp only at hm'
        split at hm' <;> (simp only [Encodable.encodek, Option.some.injEq] at hm'; subst hm'; exact hR)
    · simp only [Encodable.encodek, Option.some.injEq] at hm'; subst hm'; exact hR
    · simp only [Encodable.encodek, Option.some.injEq] at hm'; subst hm'; exact hR

/-! ## Trace/pending invariant for Suspend and Grab-Token frames -/

/-- Adjacency constraint on frames that require an empty trace (`H`) when exposed. -/
def GChain : List Fr → Prop
  | [] => True
  | a :: l =>
      (l.head? = some .sus0 → a = .home) ∧
      (∀ w, l.head? = some (.r4grab w) → a = .home) ∧
      (∀ x, l.head? = some (.scan x false true) → a = .home) ∧
      (l.head? = some .sus3 → a = .home ∨ ∃ x here, a = .scan x here true) ∧
      (l.head? = some .grab0 → a = .home) ∧
      GChain l

/-- Frames that only ever appear at the top of the stack. -/
def GNoTop (l : List Fr) : Prop :=
  .sus1 ∉ l ∧ .sus2 ∉ l ∧ .sus4 ∉ l ∧ .grab1 ∉ l ∧ .grab2 ∉ l ∧ .grab3 ∉ l

/-- The top-only frame ban is hereditary on tails: if `GNoTop l`, i.e. none of `sus1`, `sus2`, `sus4`, `grab1`, `grab2`, `grab3` occurs in `l`, then none of them occurs in `l.tail`. -/
theorem gNoTop_tail {l : List Fr} (h : GNoTop l) : GNoTop l.tail := by
  cases l with
  | nil => exact h
  | cons a l =>
    exact ⟨fun hm => h.1 (List.mem_cons_of_mem a hm),
      fun hm => h.2.1 (List.mem_cons_of_mem a hm),
      fun hm => h.2.2.1 (List.mem_cons_of_mem a hm),
      fun hm => h.2.2.2.1 (List.mem_cons_of_mem a hm),
      fun hm => h.2.2.2.2.1 (List.mem_cons_of_mem a hm),
      fun hm => h.2.2.2.2.2 (List.mem_cons_of_mem a hm)⟩

/-- Exec-time trace invariant (after `arrive`, pending cleared). -/
def GIS (m : Mem) : Prop :=
  GChain m.stk ∧ GNoTop m.stk.tail ∧
  (m.stk.head? = some .sus0 → m.trace = []) ∧
  (m.stk.head? = some .sus1 → ∃ s, m.trace = [s]) ∧
  (m.stk.head? = some .sus2 → m.trace = []) ∧
  (m.stk.head? = some .sus3 → m.trace = []) ∧
  (m.stk.head? = some .sus4 → m.trace = []) ∧
  (∀ w, m.stk.head? = some (.r4grab w) → m.trace = []) ∧
  (∀ x, m.stk.head? = some (.scan x false true) → m.trace = []) ∧
  (m.stk.head? = some .grab0 → m.trace = []) ∧
  (m.stk.head? = some .grab1 → ∃ s, m.trace = [s]) ∧
  (m.stk.head? = some .grab2 → m.trace = []) ∧
  (m.stk.head? = some .grab3 → ∃ s, m.trace = [s])

/-- Exec-time invariant after a control step (excludes top-only move targets). -/
def GIX (m : Mem) : Prop :=
  GIS m ∧
  m.stk.head? ≠ some .sus1 ∧ m.stk.head? ≠ some .sus2 ∧
  m.stk.head? ≠ some .grab1 ∧ m.stk.head? ≠ some .grab2 ∧ m.stk.head? ≠ some .grab3

/-- Result invariant of `step1` and `exec`. -/
def GRX : Res → Prop
  | .act _ a _ m' =>
      GChain m'.stk ∧ GNoTop m'.stk.tail ∧
      (m'.stk.head? = some .sus0 → m'.trace = [] ∧ a = .wait) ∧
      (m'.stk.head? = some .sus1 → m'.trace = [] ∧ a = .go (primP m')) ∧
      (m'.stk.head? = some .sus2 → ∃ s, m'.trace = [s] ∧ a = .go s.2) ∧
      (m'.stk.head? = some .sus3 → m'.trace = [] ∧ a = .wait) ∧
      (m'.stk.head? = some .sus4 → m'.trace = [] ∧ a = .wait) ∧
      (∀ w, m'.stk.head? = some (.r4grab w) → m'.trace = [] ∧ a = .wait) ∧
      (∀ x, m'.stk.head? = some (.scan x false true) → m'.trace = [] ∧ a = .wait) ∧
      (m'.stk.head? = some .grab0 → (m'.trace = [] ∧ a = .wait) ∨ ∃ s, m'.trace = [s] ∧ a = .go s.2) ∧
      (m'.stk.head? = some .grab1 → m'.trace = [] ∧ a = .go (primP m')) ∧
      (m'.stk.head? = some .grab2 → ∃ s, m'.trace = [s] ∧ a = .go s.2) ∧
      (m'.stk.head? = some .grab3 → m'.trace = [] ∧ a = .go (1 - primP m'))
  | .ctl m' => GIX m'
  | .fin _ m' => GIX m'

/-- Stored-memory invariant (between steps). -/
def GSI (m : Mem) : Prop :=
  GChain m.stk ∧ GNoTop m.stk.tail ∧
  (m.stk.head? = some .sus0 → m.trace = [] ∧ m.pending = none) ∧
  (m.stk.head? = some .sus1 → m.trace = [] ∧ m.pending = some (primP m)) ∧
  (m.stk.head? = some .sus2 → ∃ s, m.trace = [s] ∧ m.pending = some s.2) ∧
  (m.stk.head? = some .sus3 → m.trace = [] ∧ m.pending = none) ∧
  (m.stk.head? = some .sus4 → m.trace = [] ∧ m.pending = none) ∧
  (∀ w, m.stk.head? = some (.r4grab w) → m.trace = [] ∧ m.pending = none) ∧
  (∀ x, m.stk.head? = some (.scan x false true) → m.trace = [] ∧ m.pending = none) ∧
  (m.stk.head? = some .grab0 → (m.trace = [] ∧ m.pending = none) ∨ ∃ s, m.trace = [s] ∧ m.pending = some s.2) ∧
  (m.stk.head? = some .grab1 → m.trace = [] ∧ m.pending = some (primP m)) ∧
  (m.stk.head? = some .grab2 → ∃ s, m.trace = [s] ∧ m.pending = some s.2) ∧
  (m.stk.head? = some .grab3 → m.trace = [] ∧ m.pending = some (1 - primP m))

/-- A stack whose head is none of the 11 tracked frames satisfies `GIX`. -/
theorem gix_of_plain (m : Mem) (hc : GChain m.stk) (ht : GNoTop m.stk.tail)
    (h0 : m.stk.head? ≠ some .sus0) (h1 : m.stk.head? ≠ some .sus1)
    (h2 : m.stk.head? ≠ some .sus2) (h3 : m.stk.head? ≠ some .sus3)
    (h4 : m.stk.head? ≠ some .sus4) (h5 : ∀ w, m.stk.head? ≠ some (.r4grab w))
    (h6 : ∀ x, m.stk.head? ≠ some (.scan x false true)) (hg0 : m.stk.head? ≠ some .grab0)
    (hg1 : m.stk.head? ≠ some .grab1) (hg2 : m.stk.head? ≠ some .grab2)
    (hg3 : m.stk.head? ≠ some .grab3) : GIX m :=
  ⟨⟨hc, ht, fun h => absurd h h0, fun h => absurd h h1, fun h => absurd h h2,
    fun h => absurd h h3, fun h => absurd h h4, fun w h => absurd h (h5 w),
    fun x h => absurd h (h6 x), fun h => absurd h hg0, fun h => absurd h hg1,
    fun h => absurd h hg2, fun h => absurd h hg3⟩, h1, h2, hg1, hg2, hg3⟩

/-- An atomic result whose head is none of the 11 tracked frames satisfies `GRX`. -/
theorem grx_act_of_plain {o a wf} (m : Mem) (hc : GChain m.stk) (ht : GNoTop m.stk.tail)
    (h0 : m.stk.head? ≠ some .sus0) (h1 : m.stk.head? ≠ some .sus1)
    (h2 : m.stk.head? ≠ some .sus2) (h3 : m.stk.head? ≠ some .sus3)
    (h4 : m.stk.head? ≠ some .sus4) (h5 : ∀ w, m.stk.head? ≠ some (.r4grab w))
    (h6 : ∀ x, m.stk.head? ≠ some (.scan x false true)) (hg0 : m.stk.head? ≠ some .grab0)
    (hg1 : m.stk.head? ≠ some .grab1) (hg2 : m.stk.head? ≠ some .grab2)
    (hg3 : m.stk.head? ≠ some .grab3) : GRX (.act o a wf m) :=
  ⟨hc, ht, fun h => absurd h h0, fun h => absurd h h1, fun h => absurd h h2,
    fun h => absurd h h3, fun h => absurd h h4, fun w h => absurd h (h5 w),
    fun x h => absurd h (h6 x), fun h => absurd h hg0, fun h => absurd h hg1,
    fun h => absurd h hg2, fun h => absurd h hg3⟩

/-- One step preserves the exec-time trace invariant: given `GChain (fr :: m.stk)`, `GNoTop m.stk`, `hH` saying `m.trace = []` whenever `fr` is one of `sus0`, `sus2`, `sus3`, `sus4`, `grab0`, `grab2`, `r4grab w` or `scan x false true`, and `h1` saying `∃ s, m.trace = [s]` whenever `fr` is `sus1`, `grab1` or `grab3`, the result satisfies `GRX (step1 N Δ v m fr)`. -/
theorem step1_ginv (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr)
    (hch : GChain (fr :: m.stk)) (hnt : GNoTop m.stk)
    (hH : fr = .sus0 ∨ fr = .sus2 ∨ fr = .sus3 ∨ fr = .sus4 ∨ fr = .grab0 ∨ fr = .grab2 ∨
      (∃ w, fr = .r4grab w) ∨ (∃ x, fr = .scan x false true) → m.trace = [])
    (h1 : fr = .sus1 ∨ fr = .grab1 ∨ fr = .grab3 → ∃ s, m.trace = [s]) :
    GRX (step1 N Δ v m fr) := by
  have hn1 : m.stk.head? ≠ some .sus1 := fun h => hnt.1 (TokensLivelockCentreMemReach.head_mem h)
  have hn2 : m.stk.head? ≠ some .sus2 := fun h => hnt.2.1 (TokensLivelockCentreMemReach.head_mem h)
  have hn4 : m.stk.head? ≠ some .sus4 := fun h => hnt.2.2.1 (TokensLivelockCentreMemReach.head_mem h)
  have hng1 : m.stk.head? ≠ some .grab1 := fun h => hnt.2.2.2.1 (TokensLivelockCentreMemReach.head_mem h)
  have hng2 : m.stk.head? ≠ some .grab2 := fun h => hnt.2.2.2.2.1 (TokensLivelockCentreMemReach.head_mem h)
  have hng3 : m.stk.head? ≠ some .grab3 := fun h => hnt.2.2.2.2.2 (TokensLivelockCentreMemReach.head_mem h)
  have htl : GNoTop m.stk.tail := gNoTop_tail hnt
  simp only [GChain] at hch
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩ := hch
  cases fr
  case home =>
    simp only [step1]
    cases htr : m.trace with
    | nil =>
      refine ⟨⟨hc6, htl, fun _ => htr, fun hh => absurd hh hn1, fun hh => absurd hh hn2,
        fun _ => htr, fun hh => absurd hh hn4, fun _ _ => htr, fun _ _ => htr,
        fun _ => htr, fun hh => absurd hh hng1, fun hh => absurd hh hng2, fun hh => absurd hh hng3⟩,
        hn1, hn2, hng1, hng2, hng3⟩
    | cons s tl =>
      exact grx_act_of_plain _ ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩ hnt
        (by simp [push]) (by simp [push]) (by simp [push]) (by simp [push])
        (by simp [push]) (by simp [push]) (by simp [push])
        (by simp [push]) (by simp [push]) (by simp [push]) (by simp [push])
  case scan x here prog =>
    unfold GNoTop at hnt htl
    cases here <;> cases prog <;> simp only [step1] <;> (repeat' split) <;>
      simp_all [GRX, GIX, GIS, GChain, GNoTop, push]
  case sus0 =>
    unfold GNoTop at hnt htl
    have htr := hH (Or.inl rfl)
    simp only [step1]; (repeat' split) <;>
      simp_all [GRX, GChain, GNoTop, push, primP]
  case sus1 =>
    unfold GNoTop at hnt htl
    obtain ⟨s, hs⟩ := h1 (Or.inl rfl)
    simp only [step1]
    simp_all [GRX, GChain, GNoTop, push, backP]
  case sus2 =>
    unfold GNoTop at hnt htl
    have htr := hH (Or.inr (Or.inl rfl))
    simp only [step1]
    split
    · simp_all [GRX, GIX, GIS, GChain, GNoTop, push]
    · split <;> simp_all [GRX, GIX, GIS, GChain, GNoTop, push]
  case sus3 =>
    unfold GNoTop at hnt htl
    have htr := hH (Or.inr (Or.inr (Or.inl rfl)))
    simp only [step1]
    split <;> simp_all [GRX, GIX, GIS, GChain, GNoTop, push]
  case sus4 =>
    unfold GNoTop at hnt htl
    have htr := hH (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    simp only [step1]
    split <;> simp_all [GRX, GIX, GIS, GChain, GNoTop, push]
  case grab0 =>
    unfold GNoTop at hnt htl
    have htr := hH (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    simp only [step1]
    split
    · exact gix_of_plain _ hc6 htl (fun h => by cases hc1 h) hn1 hn2
        (fun h => by rcases hc4 h with h' | ⟨_, _, h'⟩ <;> cases h')
        hn4 (fun w h => by cases hc2 w h) (fun y h => by cases hc3 y h)
        (fun h => by cases hc5 h) hng1 hng2 hng3
    · split
      · exact grx_act_of_plain _ hc6 htl (fun h => by cases hc1 h) hn1 hn2
          (fun h => by rcases hc4 h with h' | ⟨_, _, h'⟩ <;> cases h')
          hn4 (fun w h => by cases hc2 w h) (fun y h => by cases hc3 y h)
          (fun h => by cases hc5 h) hng1 hng2 hng3
      · simp_all [GRX, GChain, GNoTop, push, primP]
  case grab1 =>
    unfold GNoTop at hnt htl
    obtain ⟨s, hs⟩ := h1 (Or.inr (Or.inl rfl))
    simp only [step1]
    split
    · exact grx_act_of_plain _ hc6 htl (fun h => by cases hc1 h) hn1 hn2
        (fun h => by rcases hc4 h with h' | ⟨_, _, h'⟩ <;> cases h')
        hn4 (fun w h => by cases hc2 w h) (fun y h => by cases hc3 y h)
        (fun h => by cases hc5 h) hng1 hng2 hng3
    · simp_all [GRX, GChain, GNoTop, push, backP]
  case grab2 =>
    unfold GNoTop at hnt htl
    have htr := hH (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    simp only [step1]
    split
    · exact grx_act_of_plain _ hc6 htl (fun h => by cases hc1 h) hn1 hn2
        (fun h => by rcases hc4 h with h' | ⟨_, _, h'⟩ <;> cases h')
        hn4 (fun w h => by cases hc2 w h) (fun y h => by cases hc3 y h)
        (fun h => by cases hc5 h) hng1 hng2 hng3
    · simp_all [GRX, GChain, GNoTop, push, primP]
  case grab3 =>
    unfold GNoTop at hnt htl
    obtain ⟨s, hs⟩ := h1 (Or.inr (Or.inr rfl))
    simp only [step1]
    split
    · cases ((if 1 - primP m = 0 then m.sr1 else m.sr2) || m.stk.contains Fr.r4fin)
      · exact grx_act_of_plain _ (by simp [GChain]) (by simp [GNoTop])
          (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp) (by simp)
      · exact grx_act_of_plain _ hc6 htl (fun h => by cases hc1 h) hn1 hn2
          (fun h => by rcases hc4 h with h' | ⟨_, _, h'⟩ <;> cases h')
          hn4 (fun w h => by cases hc2 w h) (fun y h => by cases hc3 y h)
          (fun h => by cases hc5 h) hng1 hng2 hng3
    · simp_all [GRX, GChain, GNoTop, push, backP]
  case r4go wake =>
    unfold GNoTop at hnt htl
    simp only [step1]
    split <;> simp_all [GRX, GIX, GIS, GChain, GNoTop, push]
  case r4grab wake =>
    unfold GNoTop at hnt htl
    have htr := hH (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨wake, rfl⟩)))))))
    simp only [step1]
    split <;> simp_all [GRX, GIX, GIS, GChain, GNoTop, push]
  case wk1 =>
    unfold GNoTop at hnt htl
    simp only [step1]
    split <;> simp_all [GRX, GIX, GIS, GChain, GNoTop, push]
  all_goals
    have hns0 : m.stk.head? ≠ some .sus0 := fun h => by cases hc1 h
    have hnr4 : ∀ w, m.stk.head? ≠ some (.r4grab w) := fun w h => by cases hc2 w h
    have hnsc : ∀ x, m.stk.head? ≠ some (.scan x false true) := fun x h => by cases hc3 x h
    have hns3 : m.stk.head? ≠ some .sus3 := fun h => by rcases hc4 h with h' | ⟨_, _, h'⟩ <;> cases h'
    have hng0 : m.stk.head? ≠ some .grab0 := fun h => by cases hc5 h
    unfold GNoTop at hnt htl
    simp only [step1]
    (repeat' split) <;>
      first
      | exact gix_of_plain _ (by simp [GChain, push, addNode, addQuasi, hc6, hns0, hnr4, hnsc, hns3, hng0])
          (by simp [GNoTop, push, addNode, addQuasi, hnt, htl])
          (by simp [push, addNode, addQuasi, hns0]) (by simp [push, addNode, addQuasi, hn1])
          (by simp [push, addNode, addQuasi, hn2]) (by simp [push, addNode, addQuasi, hns3])
          (by simp [push, addNode, addQuasi, hn4]) (by simp [push, addNode, addQuasi, hnr4])
          (by simp [push, addNode, addQuasi, hnsc]) (by simp [push, addNode, addQuasi, hng0])
          (by simp [push, addNode, addQuasi, hng1]) (by simp [push, addNode, addQuasi, hng2])
          (by simp [push, addNode, addQuasi, hng3])
      | exact grx_act_of_plain _ (by simp [GChain, push, hc6, hns0, hnr4, hnsc, hns3, hng0])
          (by simp [GNoTop, push, hnt, htl])
          (by simp [push, hns0]) (by simp [push, hn1])
          (by simp [push, hn2]) (by simp [push, hns3])
          (by simp [push, hn4]) (by simp [push, hnr4])
          (by simp [push, hnsc]) (by simp [push, hng0])
          (by simp [push, hng1]) (by simp [push, hng2])
          (by simp [push, hng3])

/-- A memory `m` satisfying `GIX m`, the exec-time invariant with the top-only heads `sus1`, `sus2`, `grab1`, `grab2` and `grab3` excluded, produces a waiting result satisfying `GRX (.act o .wait wf m)` for any outcome `o` and witness list `wf`: the `GIX` trace conditions give the `GRX` trace-and-action conditions for a `wait` action, and the excluded heads are discharged by the corresponding `GIX` exclusions. -/
theorem grx_wait_of_gix {o wf} (m : Mem) (h : GIX m) : GRX (.act o .wait wf m) := by
  obtain ⟨⟨c1, c2, h0, _, h2, h3, h4, h5, h6, hg0, _, _, _⟩, n1, n2, ng1, ng2, ng3⟩ := h
  exact ⟨c1, c2, fun hh => ⟨h0 hh, rfl⟩, fun hh => absurd hh n1, fun hh => absurd hh n2,
    fun hh => ⟨h3 hh, rfl⟩, fun hh => ⟨h4 hh, rfl⟩, fun w hh => ⟨h5 w hh, rfl⟩,
    fun x hh => ⟨h6 x hh, rfl⟩, fun hh => Or.inl ⟨hg0 hh, rfl⟩, fun hh => absurd hh ng1,
    fun hh => absurd hh ng2, fun hh => absurd hh ng3⟩

/-- One `step1` step preserves the exec-time result invariant from the exec-time input invariant. Given `hi : GIS m` and `hs : m.stk = fr :: rest`, the memory `{ m with stk := rest }` with top frame `fr` supplied to `step1 N Δ v` yields `GRX (step1 N Δ v { m with stk := rest } fr)`: the `GIS` trace conditions for the head `fr` supply exactly the empty-trace and singleton-trace hypotheses of `step1_ginv`, together with `GChain (fr :: m.stk)` and `GNoTop m.stk`. -/
theorem step1_ginv_of_GIS (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) (rest : List Fr)
    (hi : GIS m) (hs : m.stk = fr :: rest) : GRX (step1 N Δ v { m with stk := rest } fr) := by
  obtain ⟨c1, c2, h0, h1, h2, h3, h4, h5, h6, hg0, hg1, hg2, hg3⟩ := hi
  rw [hs] at c1 c2 h0 h1 h2 h3 h4 h5 h6 hg0 hg1 hg2 hg3
  refine step1_ginv N Δ v _ fr c1 c2 ?_ ?_
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | ⟨w, rfl⟩ | ⟨x, rfl⟩)
    · exact h0 rfl
    · exact h2 rfl
    · exact h3 rfl
    · exact h4 rfl
    · exact hg0 rfl
    · exact hg2 rfl
    · exact h5 w rfl
    · exact h6 x rfl
  · rintro (rfl | rfl | rfl)
    · exact h1 rfl
    · exact hg1 rfl
    · exact hg3 rfl

/-- Running `exec N Δ v` for `f` fuel preserves the exec-time result invariant. For every `f` and `m`, if `hi : GIS m` and, when `f = 0`, additionally `GIX m` (the zero-fuel case is a single waiting action), then `GRX (exec N Δ v f m)`: each step is handled by `step1_ginv_of_GIS`, and a control result re-enters the recursion with its `GIX` invariant. -/
theorem exec_ginv (N Δ : ℕ) (v : NView) : ∀ (f : ℕ) (m : Mem), GIS m → (f = 0 → GIX m) →
    GRX (exec N Δ v f m)
  | 0, m, _, hx => by
    simp only [exec]
    exact grx_wait_of_gix m (hx rfl)
  | f + 1, m, hi, _ => by
    simp only [exec]
    rcases hs : m.stk with _ | ⟨fr, rest⟩
    · simp [GRX, hs, GChain, GNoTop]
    · have hr := step1_ginv_of_GIS N Δ v m fr rest hi hs
      dsimp only
      rcases h1 : step1 N Δ v { m with stk := rest } fr with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
      · dsimp only; rw [h1] at hr; exact hr
      · dsimp only; rw [h1] at hr; exact exec_ginv N Δ v f m' hr.1 (fun _ => hr)
      · dsimp only; rw [h1] at hr; exact hr

/-- Arrival converts the stored-memory invariant to the exec-time invariant. Given `h : GSI m` and `hent : ∀ p, m.pending = some p → u.entry ≠ none` (a pending port `p` can only be consumed when the view `u` has an entry), `arrive u m` satisfies `GIS (arrive u m)`: the `GSI` trace-and-pending conditions become trace conditions once the pending port is cleared by the arrival, and `GChain` and `GNoTop` are unchanged. -/
theorem arrive_GIS (u : NView) (m : Mem) (h : GSI m)
    (hent : ∀ p, m.pending = some p → u.entry ≠ none) : GIS (arrive u m) := by
  obtain ⟨c1, c2, h0, h1, h2, h3, h4, h5, h6, hg0, hg1, hg2, hg3⟩ := h
  rcases hp : m.pending with _ | p
  · rw [TokensLivelockCentreMemReach.arrive_none u m hp]
    refine ⟨c1, c2, fun hh => (h0 hh).1, fun hh => ?_, fun hh => ?_, fun hh => (h3 hh).1,
      fun hh => (h4 hh).1, fun w hh => (h5 w hh).1, fun x hh => (h6 x hh).1, fun hh => ?_,
      fun hh => ?_, fun hh => ?_, fun hh => ?_⟩
    · have := (h1 hh).2; rw [hp] at this; cases this
    · obtain ⟨s, _, h'⟩ := h2 hh; rw [hp] at h'; cases h'
    · rcases hg0 hh with h' | ⟨s, _, h'⟩
      · exact h'.1
      · rw [hp] at h'; cases h'
    · have := (hg1 hh).2; rw [hp] at this; cases this
    · obtain ⟨s, _, h'⟩ := hg2 hh; rw [hp] at h'; cases h'
    · have := (hg3 hh).2; rw [hp] at this; cases this
  · rcases he : u.entry with _ | e
    · exact absurd he (hent p hp)
    · simp only [arrive, hp, he]
      refine ⟨c1, c2, fun hh => ?_, fun hh => ?_, fun hh => ?_, fun hh => ?_, fun hh => ?_,
        fun w hh => ?_, fun x hh => ?_, fun hh => ?_, fun hh => ?_, fun hh => ?_, fun hh => ?_⟩
      · have := (h0 hh).2; rw [hp] at this; cases this
      · simp [(h1 hh).1]
      · obtain ⟨s, hs1, hs2⟩ := h2 hh
        rw [hp] at hs2
        have hps : p = s.2 := Option.some.inj hs2
        simp [hs1, hps]
      · have := (h3 hh).2; rw [hp] at this; cases this
      · have := (h4 hh).2; rw [hp] at this; cases this
      · have := (h5 w hh).2; rw [hp] at this; cases this
      · have := (h6 x hh).2; rw [hp] at this; cases this
      · rcases hg0 hh with h' | ⟨s, hs1, hs2⟩
        · rw [hp] at h'; cases h'.2
        · rw [hp] at hs2
          have hps : p = s.2 := Option.some.inj hs2
          simp [hs1, hps]
      · simp [(hg1 hh).1]
      · obtain ⟨s, hs1, hs2⟩ := hg2 hh
        rw [hp] at hs2
        have hps : p = s.2 := Option.some.inj hs2
        simp [hs1, hps]
      · simp [(hg3 hh).1]

/-- The automatic R4 step preserves the exec-time invariant: if `h : GIS m` then `GIS (r4auto u m)`. The `r4auto` step either leaves `m` unchanged or pushes a frame in a way that retains the `GChain`, `GNoTop` and head-trace conditions of `GIS`. -/
theorem r4auto_GIS (u : NView) (m : Mem) (h : GIS m) : GIS (r4auto u m) := by
  unfold r4auto
  split
  · simp [GIS, GChain, GNoTop]
  · exact h

/-- A `GIX` memory with no pending action satisfies the stored-memory invariant. Given `h : GIX m` and `hp : m.pending = none`, conclude `GSI m`: the `GIX` heads that would require a pending port (`sus1`, `sus2`, `grab1`, `grab2`, `grab3`) are excluded, and every other head condition combines its `GIS` trace condition with `hp`. -/
theorem gsi_of_gix (m : Mem) (h : GIX m) (hp : m.pending = none) : GSI m := by
  obtain ⟨⟨c1, c2, h0, _, _, h3, h4, h5, h6, hg0, _, _, _⟩, n1, n2, ng1, ng2, ng3⟩ := h
  exact ⟨c1, c2, fun hh => ⟨h0 hh, hp⟩, fun hh => absurd hh n1, fun hh => absurd hh n2,
    fun hh => ⟨h3 hh, hp⟩, fun hh => ⟨h4 hh, hp⟩, fun w hh => ⟨h5 w hh, hp⟩,
    fun x hh => ⟨h6 x hh, hp⟩, fun hh => Or.inl ⟨hg0 hh, hp⟩, fun hh => absurd hh ng1,
    fun hh => absurd hh ng2, fun hh => absurd hh ng3⟩

/-- A waiting result with no pending action satisfies the stored-memory invariant. Given `h : GRX (.act o .wait wf m)` and `hp : m.pending = none`, conclude `GSI m`: the `GRX` conditions for a `wait` action force the trace shape of every head, while the heads requiring a `go` action or a pending port are contradictory for a `wait` action. -/
theorem gsi_of_grx_wait {o wf} (m : Mem) (h : GRX (.act o .wait wf m)) (hp : m.pending = none) :
    GSI m := by
  obtain ⟨c1, c2, h0, h1, h2, h3, h4, h5, h6, hg0, hg1, hg2, hg3⟩ := h
  refine ⟨c1, c2, fun hh => ⟨(h0 hh).1, hp⟩, fun hh => (by cases (h1 hh).2),
    fun hh => (by obtain ⟨_, _, h'⟩ := h2 hh; cases h'), fun hh => ⟨(h3 hh).1, hp⟩,
    fun hh => ⟨(h4 hh).1, hp⟩, fun w hh => ⟨(h5 w hh).1, hp⟩, fun x hh => ⟨(h6 x hh).1, hp⟩,
    fun hh => ?_, fun hh => (by cases (hg1 hh).2),
    fun hh => (by obtain ⟨_, _, h'⟩ := hg2 hh; cases h'), fun hh => (by cases (hg3 hh).2)⟩
  rcases hg0 hh with ⟨ht, _⟩ | ⟨_, _, ha⟩
  · exact Or.inl ⟨ht, hp⟩
  · cases ha

/-- A `go p` result, read with `p` as the new pending port, satisfies the stored-memory invariant. Given `h : GRX (.act o (.go p) wf m)`, conclude `GSI { m with pending := some p }`: each head condition of `GRX` identifies `p` with the port that head requires (the primary port `primP m`, a traced port `s.2`, or `1 - primP m`), so the pending component is `some p` for exactly the heads that require one. -/
theorem gsi_of_grx_go_lt {o wf p} (m : Mem) (h : GRX (.act o (.go p) wf m)) :
    GSI { m with pending := some p } := by
  obtain ⟨c1, c2, h0, h1, h2, h3, h4, h5, h6, hg0, hg1, hg2, hg3⟩ := h
  refine ⟨c1, c2, fun hh => (by cases (h0 hh).2), fun hh => ?_, fun hh => ?_,
    fun hh => (by cases (h3 hh).2), fun hh => (by cases (h4 hh).2),
    fun w hh => (by cases (h5 w hh).2), fun x hh => (by cases (h6 x hh).2),
    fun hh => ?_, fun hh => ?_, fun hh => ?_, fun hh => ?_⟩
  · obtain ⟨ht, ha⟩ := h1 hh; injection ha with hp'; subst hp'; exact ⟨ht, rfl⟩
  · obtain ⟨s, hs, ha⟩ := h2 hh; injection ha with hp'; subst hp'; exact ⟨s, hs, rfl⟩
  · rcases hg0 hh with ⟨_, ha⟩ | ⟨s, hs, ha⟩
    · cases ha
    · injection ha with hp'; subst hp'; exact Or.inr ⟨s, hs, rfl⟩
  · obtain ⟨ht, ha⟩ := hg1 hh; injection ha with hp'; subst hp'; exact ⟨ht, rfl⟩
  · obtain ⟨s, hs, ha⟩ := hg2 hh; injection ha with hp'; subst hp'; exact ⟨s, hs, rfl⟩
  · obtain ⟨ht, ha⟩ := hg3 hh; injection ha with hp'; subst hp'; exact ⟨ht, rfl⟩

/-- A `go p` result whose port `p` is at or beyond the degree bound satisfies the stored-memory invariant with `m` unchanged. Given `h : GRX (.act o (.go p) wf m)`, `hlt : ¬ p < d`, `hdeg : m.trace = [] → 2 ≤ d` and `hport : ∀ s, m.trace = [s] → s.2 < d`, conclude `GSI m`: the heads that would require a pending port have ports below `d` (by `hdeg` with `primP_lt`, or by `hport`), contradicting `hlt`, so only the no-pending heads remain. -/
theorem gsi_of_grx_go_ge {o wf p d} (m : Mem) (h : GRX (.act o (.go p) wf m))
    (hlt : ¬ p < d) (hdeg : m.trace = [] → 2 ≤ d)
    (hport : ∀ s, m.trace = [s] → s.2 < d) : GSI m := by
  obtain ⟨c1, c2, h0, h1, h2, h3, h4, h5, h6, hg0, hg1, hg2, hg3⟩ := h
  refine ⟨c1, c2, fun hh => (by cases (h0 hh).2), fun hh => ?_, fun hh => ?_,
    fun hh => (by cases (h3 hh).2), fun hh => (by cases (h4 hh).2),
    fun w hh => (by cases (h5 w hh).2), fun x hh => (by cases (h6 x hh).2),
    fun hh => ?_, fun hh => ?_, fun hh => ?_, fun hh => ?_⟩
  · obtain ⟨ht, ha⟩ := h1 hh; injection ha with hp'; have := hdeg ht; have := TokensLivelockCentreMemReach.primP_lt m; omega
  · obtain ⟨s, hs, ha⟩ := h2 hh; injection ha with hp'; have := hport s hs; omega
  · rcases hg0 hh with ⟨_, ha⟩ | ⟨s, hs, ha⟩
    · cases ha
    · injection ha with hp'; have := hport s hs; omega
  · obtain ⟨ht, ha⟩ := hg1 hh; injection ha with hp'; have := hdeg ht; have := TokensLivelockCentreMemReach.primP_lt m; omega
  · obtain ⟨s, hs, ha⟩ := hg2 hh; injection ha with hp'; have := hport s hs; omega
  · obtain ⟨ht, ha⟩ := hg3 hh; injection ha with hp'; have := hdeg ht; have := TokensLivelockCentreMemReach.primP_lt m; omega

/-- Every memory reachable under `TokensLivelockCentreMemReach.MemReach N Δ m` satisfies the stored-memory invariant `GSI m`. By induction on the reachability derivation: the initial memory `mem0` satisfies `GSI` directly, and each step first applies `arrive_GIS` and `r4auto_GIS` to reach `GIS`, then `exec_ginv` for 256 steps, and finally converts the resulting `GRX` result back to `GSI` according as the action is `wait`, a `go` below the degree, a `go` at or beyond the degree, or a control/finishing result. -/
theorem memReach_GSI {N Δ : ℕ} {m : Mem} (hm : TokensLivelockCentreMemReach.MemReach N Δ m) : GSI m := by
  induction hm with
  | init => simp [GSI, mem0, GChain, GNoTop]
  | @step m m' s u _ hs hent hdeg hport hm' ih =>
    have hIS : GIS (r4auto u (arrive u m)) := r4auto_GIS u _ (arrive_GIS u m ih hent)
    have hpx : (r4auto u (arrive u m)).pending = none :=
      (TokensProtocolTraceSound.r4auto_tp u _).2.trans (TokensProtocolTraceSound.arrive_pending u m)
    have htx : (r4auto u (arrive u m)).trace = (arrive u m).trace :=
      (TokensProtocolTraceSound.r4auto_tp u _).1
    have hR := exec_ginv N Δ u 256 _ hIS (fun h => absurd h (by decide))
    have hT := TokensProtocolTraceSound.exec_tp N Δ u 256 (r4auto u (arrive u m))
    unfold coreRule at hm'
    rw [hs] at hm'
    simp only at hm'
    rcases hx : exec N Δ u 256 (r4auto u (arrive u m)) with ⟨o, a, wf, m1⟩ | m1 | ⟨g, m1⟩ <;>
      rw [hx] at hR hT hm'
    · have hp1 : m1.pending = none := hT.2.trans hpx
      have ht1 : m1.trace = (arrive u m).trace := hT.1.trans htx
      cases a with
      | wait =>
        simp only [Encodable.encodek, Option.some.injEq] at hm'
        subst hm'
        exact gsi_of_grx_wait m1 hR hp1
      | go p =>
        dsimp only at hm'
        split at hm'
        · simp only [Encodable.encodek, Option.some.injEq] at hm'
          subst hm'
          exact gsi_of_grx_go_lt m1 hR
        · rename_i hlt
          simp only [Encodable.encodek, Option.some.injEq] at hm'
          subst hm'
          exact gsi_of_grx_go_ge m1 hR hlt (fun h => hdeg (ht1 ▸ h))
            (fun s h => hport s [] (ht1 ▸ h))
    · have hp1 : m1.pending = none := hT.2.trans hpx
      simp only [Encodable.encodek, Option.some.injEq] at hm'
      subst hm'
      exact gsi_of_gix m1 hR hp1
    · have hp1 : m1.pending = none := hT.2.trans hpx
      simp only [Encodable.encodek, Option.some.injEq] at hm'
      subst hm'
      exact gsi_of_gix m1 hR hp1

/-! ## Carry-0 invariant on grab stacks -/

/-- The carry-0 condition on a `step1`/`exec` result, indexed by the carried count `c` of the view. For an atomic result `.act o _ _ m'`, if `hasGrab m'.stk = true` then either the operation is `none` and `c = 0`, or the operation is `some (true, none)`; for a control result `.ctl m'` or a finishing result `.fin _ m'`, if `hasGrab m'.stk = true` then `c = 0`. -/
def GrabCarOK (c : ℕ) : Res → Prop
  | .act o _ _ m' => hasGrab m'.stk = true → (o = none ∧ c = 0) ∨ o = some (true, none)
  | .ctl m' => hasGrab m'.stk = true → c = 0
  | .fin _ m' => hasGrab m'.stk = true → c = 0

/-- One `step1` step preserves the carry-0 condition on grab stacks. Given `hhand : TokensProtocolHandStack.HandStk u.carried (fr :: m.stk)`, `hgs : GrabStk (primP m) (fr :: m.stk)` and `hcar : hasGrab (fr :: m.stk) = true → u.carried = 0`, conclude `GrabCarOK u.carried (step1 N Δ u m fr)`: when the stack has a grab frame, `hcar` gives `u.carried = 0`, and the `GrabStk` shape forces the result's operation to be one of the two forms allowed by `GrabCarOK`. -/
theorem step1_grab_carry (N Δ : ℕ) (u : NView) (m : Mem) (fr : Fr)
    (hhand : TokensProtocolHandStack.HandStk u.carried (fr :: m.stk))
    (hgs : GrabStk (primP m) (fr :: m.stk))
    (hcar : hasGrab (fr :: m.stk) = true → u.carried = 0) :
    GrabCarOK u.carried (step1 N Δ u m fr) := by
  rcases hgs with hng | ⟨rest, hrest, hshape⟩
  · obtain ⟨hfr, htl⟩ := hasGrab_cons_false hng
    cases fr
    case scan x here prog =>
      cases here <;> cases prog <;> simp only [step1] <;> (repeat' split) <;>
        (intro hg; simp [hasGrab_cons, isGrab, push, htl] at hg)
    case grab0 => simp [isGrab] at hfr
    case grab1 => simp [isGrab] at hfr
    case grab2 => simp [isGrab] at hfr
    case grab3 => simp [isGrab] at hfr
    case wk1 =>
      simp only [step1]
      split
      · intro hg; simp [htl] at hg
      · intro _; exact Or.inr rfl
    case sus2 =>
      simp only [TokensProtocolHandStack.HandStk] at hhand
      simp only [step1]
      split
      · intro _; exact hhand.1
      · split <;> (intro hg; simp [hasGrab_cons, isGrab, push, htl] at hg)
    case sus3 =>
      simp only [TokensProtocolHandStack.HandStk] at hhand
      simp only [step1]
      split
      · intro _; exact hhand.1
      · intro hg; simp [hasGrab_cons, isGrab, push, htl] at hg
    case sus4 =>
      simp only [TokensProtocolHandStack.HandStk] at hhand
      simp only [step1]
      split
      · intro _; exact hhand.1
      · intro hg; simp [hasGrab_cons, isGrab, push, htl] at hg
    case r4grab wake =>
      simp only [step1]
      split
      · rename_i hc0; intro _; exact hc0
      · intro hg; simp [hasGrab_cons, isGrab, push, htl] at hg
    all_goals
      simp only [step1]
      (repeat' split) <;>
        (intro hg; simp [hasGrab_cons, hasGrab_nil, isGrab, push, addNode, addQuasi, htl] at hg)
  · have hc0 : u.carried = 0 := by
      apply hcar
      rcases hshape with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> rw [h1] <;> simp [hasGrab_cons, isGrab]
    rcases hshape with h1 | h1 | h1 | h1 | h1 | h1 | h1
    · injection h1 with hfr _; subst hfr
      simp [step1, GrabCarOK, hc0]
    · injection h1 with hfr _; subst hfr
      simp [step1, GrabCarOK, hc0]
    · injection h1 with hfr _; subst hfr
      simp only [step1]
      cases m.trace <;> simp [GrabCarOK, hc0]
    · injection h1 with hfr htl; subst hfr
      simp only [step1]
      split
      · intro _; exact hc0
      · split
        · intro hg; rw [htl] at hg; simp [hrest] at hg
        · intro _; exact Or.inl ⟨rfl, hc0⟩
    · injection h1 with hfr htl; subst hfr
      simp only [step1]
      split
      · intro hg; rw [htl] at hg; simp [hrest] at hg
      · intro _; exact Or.inl ⟨rfl, hc0⟩
    · injection h1 with hfr htl; subst hfr
      simp only [step1]
      split
      · intro hg; rw [htl] at hg; simp [hrest] at hg
      · intro _; exact Or.inl ⟨rfl, hc0⟩
    · injection h1 with hfr htl; subst hfr
      simp only [step1]
      split
      · cases ((if 1 - primP m = 0 then m.sr1 else m.sr2) || m.stk.contains Fr.r4fin)
        · intro hg; simp [hasGrab_cons, hasGrab_nil, isGrab] at hg
        · intro hg; rw [htl] at hg; simp [hrest] at hg
      · intro _; exact Or.inl ⟨rfl, hc0⟩

theorem exec_grab_carry (N Δ : ℕ) (u : NView) (hc : u.carried ≤ 1) :
    ∀ (f : ℕ) (m : Mem),
      TokensProtocolHandStack.HandStk u.carried m.stk → GrabStk (primP m) m.stk →
      (hasGrab m.stk = true → u.carried = 0) →
      GrabCarOK u.carried (exec N Δ u f m)
  | 0, m, _, _, hcar => fun hg => Or.inl ⟨rfl, hcar hg⟩
  | f + 1, m, hh, hgs, hcar => by
    simp only [exec]
    rcases hs : m.stk with _ | ⟨fr, rest⟩
    · intro hg; simp [hs, hasGrab_nil] at hg
    · have hh' : TokensProtocolHandStack.HandStk u.carried (fr :: rest) := by rw [← hs]; exact hh
      have hgs' : GrabStk (primP { m with stk := rest }) (fr :: rest) := by
        simpa [primP, hs] using hgs
      have hcar' : hasGrab (fr :: rest) = true → u.carried = 0 := by rw [← hs]; exact hcar
      have hgc := step1_grab_carry N Δ u { m with stk := rest } fr hh' hgs' hcar'
      have hfg := TokensProtocolHandStack.frame_good N Δ u { m with stk := rest } fr hc hh'
      have hfs := step1_grabStk N Δ u { m with stk := rest } fr hgs'
      dsimp only
      rcases h1 : step1 N Δ u { m with stk := rest } fr with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
      · rw [h1] at hgc; exact hgc
      · rw [h1] at hgc hfg hfs
        exact exec_grab_carry N Δ u hc f m' hfg hfs hgc
      · rw [h1] at hgc; exact hgc

theorem grab_carry_step_agent (w : GraphInst) {k : ℕ} (c : Configuration w k) (i : Fin k)
    (r : Resources w k) (v : LocalView w.D) (m0 : Mem)
    (hdec : Encodable.decode (α := Mem) (c.agents.state i) = some m0)
    (hvcar : v.carried = c.resources.carry i)
    (hle : c.resources.carry i ≤ 1)
    (hht : TokensProtocolHandStack.HandTop w.D (c.resources.carry i) m0.stk)
    (hgs : GrabStk (primP m0) m0.stk)
    (hih : hasGrab m0.stk = true → c.resources.carry i = 0)
    (x : Fin w.n)
    (hch : Chosen c.resources r i x ((dobrevProtocol w).rule (c.agents.state i) v).operation)
    (m' : Mem)
    (hm' : Encodable.decode (α := Mem) ((dobrevProtocol w).rule (c.agents.state i) v).state = some m')
    (hg : hasGrab m'.stk = true) : r.carry i = 0 := by
  let core := coreRule w.n (delta w) (c.agents.state i) (forget v)
  let dec := decorate w.D core
  change Chosen c.resources r i x (TokensProtocolImplementation.guard (c.agents.state i) v dec).operation at hch
  change Encodable.decode (α := Mem) (TokensProtocolImplementation.guard (c.agents.state i) v dec).state = some m' at hm'
  by_cases hok : opOK v dec.operation = true
  · rw [guard_passes _ _ _ hok] at hch hm'
    have hcore_car : (forget v).carried = c.resources.carry i := hvcar
    by_cases hcs : (∃ l ini, m0.stk.head? = some (.cs1 l ini)) ∨
        (∃ l ini, m0.stk.head? = some (.cs2 l ini))
    · exfalso
      have hng : hasGrab m0.stk = false := by
        rcases hgs with h | ⟨rest, _, hsh⟩
        · exact h
        · rcases hcs with ⟨l, ini, hhd⟩ | ⟨l, ini, hhd⟩ <;>
            rcases hsh with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> rw [h1] at hhd <;> simp at hhd
      rcases hcs with ⟨l, ini, hhd⟩ | ⟨l, ini, hhd⟩
      · rcases hstk : m0.stk with _ | ⟨f, rest⟩
        · rw [hstk] at hhd; simp at hhd
        · rw [hstk] at hhd hng; simp at hhd; subst hhd
          have htl := (hasGrab_cons_false hng).2
          have hinh : inhibit (arrive (forget v) m0).stk = true := by
            rw [TokensLivelockCentreMemReach.arrive_stk, hstk]; simp [inhibit]
          have hrr : r4auto (forget v) (arrive (forget v) m0) = arrive (forget v) m0 :=
            TokensProtocolHandStack.r4auto_inhibit _ _ hinh
          have hex : exec w.n (delta w) (forget v) 256 (r4auto (forget v) (arrive (forget v) m0)) =
              .act none (.go (entryN (forget v))) []
                (push { arrive (forget v) m0 with stk := rest } [.cs2 l ini]) := by
            rw [hrr, show (256 : ℕ) = 255 + 1 from rfl]
            simp [exec, TokensLivelockCentreMemReach.arrive_stk, hstk, step1]
          simp only [dec, decorate, core, coreRule, hdec, hex] at hm'
          split at hm' <;>
            (simp only [Encodable.encodek, Option.some.injEq] at hm'; subst hm';
             simp [hasGrab_cons, isGrab, push, htl] at hg)
      · rcases hstk : m0.stk with _ | ⟨f, rest⟩
        · rw [hstk] at hhd; simp at hhd
        · rw [hstk] at hhd hng; simp at hhd; subst hhd
          have htl := (hasGrab_cons_false hng).2
          have hinh : inhibit (arrive (forget v) m0).stk = true := by
            rw [TokensLivelockCentreMemReach.arrive_stk, hstk]; simp [inhibit]
          have hrr : r4auto (forget v) (arrive (forget v) m0) = arrive (forget v) m0 :=
            TokensProtocolHandStack.r4auto_inhibit _ _ hinh
          have hex : exec w.n (delta w) (forget v) 256 (r4auto (forget v) (arrive (forget v) m0)) =
              step1 w.n (delta w) (forget v) { arrive (forget v) m0 with stk := rest } (.cs2 l ini) := by
            rw [hrr, show (256 : ℕ) = 255 + 1 from rfl]
            simp [exec, TokensLivelockCentreMemReach.arrive_stk, hstk, step1]
          simp only [dec, decorate, core, coreRule, hdec, hex, step1] at hm'
          simp only [Encodable.encodek, Option.some.injEq] at hm'; subst hm'
          split_ifs at hg <;> simp [hasGrab_cons, isGrab, push, htl] at hg
    · push Not at hcs
      have hhs : TokensProtocolHandStack.HandStk (forget v).carried m0.stk := by
        rw [hcore_car]; exact TokensProtocolHandStack.handTop_stk hht hcs.1 hcs.2
      let m1 := r4auto (forget v) (arrive (forget v) m0)
      have hhs1 : TokensProtocolHandStack.HandStk (forget v).carried m1.stk := by
        dsimp only [m1]; unfold r4auto
        split
        · simp [TokensProtocolHandStack.HandStk, hcore_car, hle]
        · rw [TokensLivelockCentreMemReach.arrive_stk]; exact hhs
      have hgs1 : GrabStk (primP m1) m1.stk :=
        r4auto_grabStk _ _ (by rw [arrive_primP, TokensLivelockCentreMemReach.arrive_stk]; exact hgs)
      have hih1 : hasGrab m1.stk = true → (forget v).carried = 0 := by
        dsimp only [m1]; unfold r4auto
        split
        · intro h; simp [hasGrab_cons, hasGrab_nil, isGrab] at h
        · rw [TokensLivelockCentreMemReach.arrive_stk, hcore_car]; exact hih
      have hgc := exec_grab_carry w.n (delta w) (forget v) (hcore_car ▸ hle) 256 m1 hhs1 hgs1 hih1
      simp only [dec, decorate, core, coreRule, hdec] at hch hm'
      rcases hex : exec w.n (delta w) (forget v) 256 m1 with ⟨o, a, wf, m2⟩ | m2 | ⟨g, m2⟩ <;>
        rw [hex] at hgc hch hm'
      · have hm2stk : m'.stk = m2.stk := by
          cases a with
          | wait => simp only [Encodable.encodek, Option.some.injEq] at hm'; subst hm'; rfl
          | go p =>
            dsimp only at hm'
            split at hm' <;> (simp only [Encodable.encodek, Option.some.injEq] at hm'; subst hm'; rfl)
        rcases hgc (hm2stk ▸ hg) with ⟨rfl, hc0⟩ | rfl
        · cases a with
          | wait =>
            simp only [convOp, Chosen] at hch
            rw [hch, ← hcore_car, hc0]
          | go p =>
            dsimp only at hch
            split at hch <;> (simp only [convOp, Chosen] at hch; rw [hch, ← hcore_car, hc0])
        · cases a with
          | wait =>
            simp only [convOp, convPlace, Chosen] at hch
            obtain ⟨_, _, rfl⟩ := hch; simp [replace]
          | go p =>
            dsimp only at hch
            split at hch <;>
              (simp only [convOp, convPlace, Chosen] at hch; obtain ⟨_, _, rfl⟩ := hch; simp [replace])
      · simp only [Encodable.encodek, Option.some.injEq] at hm'; subst hm'
        simp only [convOp, Chosen] at hch
        rw [hch, ← hcore_car]; exact hgc hg
      · simp only [Encodable.encodek, Option.some.injEq] at hm'; subst hm'
        simp only [convOp, Chosen] at hch
        rw [hch, ← hcore_car]; exact hgc hg
  · have hok' : opOK v dec.operation = false := by simpa using hok
    obtain ⟨hst, hop, _⟩ := guard_fires_keeps_state (c.agents.state i) v dec hok'
    rw [hst] at hm'; rw [hop] at hch
    rw [hdec, Option.some.injEq] at hm'; subst hm'
    have hr : r = c.resources := hch
    rw [hr]; exact hih hg

/-- Every live agent on a reachable configuration with a grab frame on its stack carries no token. -/
theorem reachable_grab_carry_zero (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) {k : ℕ}
    {c : Configuration w k} (hc : Reachable b (dobrevProtocol w) c) :
    ∀ i, c.agents.status i ≠ .dead → ∀ m,
      Encodable.decode (α := Mem) (c.agents.state i) = some m →
      hasGrab m.stk = true → c.resources.carry i = 0 := by
  induction hc with
  | initial =>
    intro i _ m hm hg
    have h0 : Encodable.decode (α := Mem) (Encodable.encode mem0) = some m := hm
    rw [Encodable.encodek, Option.some.injEq] at h0
    subst h0
    simp [mem0, hasGrab_cons, hasGrab_nil, isGrab] at hg
  | @next c d i death hr hstep ih =>
    have hbook := TokensProtocolBookInv.bookInv_reachable w b hr
    cases hstep with
    | delay => exact ih
    | node _ r en hch htc =>
      intro j hnd m' hm' hg
      rw [compute_resources]
      rw [compute_state] at hm'
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self] at hm'
        have hndi : c.agents.status j ≠ .dead := by rw [en.1]; simp
        obtain ⟨m0, hm0, hht⟩ := hbook.hand j hndi
        have hgs := memReach_grabStk (TokensLivelockCentreReach.dobrev_states_memReach w b hb hr j m0 hm0)
        exact grab_carry_step_agent w c j r (localView c j) m0 hm0 rfl (hbook.carry_le j) hht hgs
          (ih j hndi m0 hm0) (c.agents.pos j) hch m' hm' hg
      · rw [Function.update_of_ne hji] at hm'
        have hndc : c.agents.status j ≠ .dead := by
          intro hd
          apply hnd
          rw [(TokensProtocolTraceSound.compute_fields c i r _).2.2.2, Function.update_of_ne hji, hd]
        have hcar : r.carry j = c.resources.carry j := by
          cases htc with
          | keep => rfl
          | put _ _ _ => simp [replace, Function.update_of_ne hji]
          | take _ _ _ _ => simp [replace, Function.update_of_ne hji]
        rw [hcar]; exact ih j hndc m' hm' hg
    | arrival _ p tail transit _ safe r hch htc =>
      intro j hnd m' hm' hg
      rw [compute_resources]
      rw [compute_state] at hm'
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self] at hm'
        have hndi : c.agents.status j ≠ .dead := by rw [transit]; simp
        obtain ⟨m0, hm0, hht⟩ := hbook.hand j hndi
        have hgs := memReach_grabStk (TokensLivelockCentreReach.dobrev_states_memReach w b hb hr j m0 hm0)
        have hds : (delivered c b j p).agents.state j = c.agents.state j := by rw [delivered_state]
        rw [hds] at hch hm'
        exact grab_carry_step_agent w c j r (localView (delivered c b j p) j) m0 hm0 rfl
          (hbook.carry_le j) hht hgs (ih j hndi m0 hm0) (w.G.nbr (c.agents.pos j) p) hch m' hm' hg
      · rw [Function.update_of_ne hji, delivered_state] at hm'
        have hndc : c.agents.status j ≠ .dead := by
          intro hd
          apply hnd
          rw [(TokensProtocolTraceSound.compute_fields (delivered c b i p) i r _).2.2.2, Function.update_of_ne hji]
          simp [delivered, MobilityMatters.Papers.BlackHoleModel.arriveStep,
            MobilityMatters.Papers.BlackHoleModel.net, safe, Function.update_of_ne hji, hd]
        have hcar : r.carry j = c.resources.carry j := by
          cases htc with
          | keep => rfl
          | put _ _ _ => simp [replace, Function.update_of_ne hji]
          | take _ _ _ _ => simp [replace, Function.update_of_ne hji]
        rw [hcar]; exact ih j hndc m' hm' hg
    | death _ p tail transit _ black =>
      intro j hnd m' hm' hg
      by_cases hji : j = i
      · subst hji
        exfalso; apply hnd
        simp [destroy, delivered, MobilityMatters.Papers.BlackHoleModel.arriveStep,
          MobilityMatters.Papers.BlackHoleModel.net, black]
      · have hst : (destroy c b i p).agents.state j = c.agents.state j := by
          change (delivered c b i p).agents.state j = _; rw [delivered_state]
        rw [hst] at hm'
        have hndc : c.agents.status j ≠ .dead := by
          intro hd; apply hnd
          simp [destroy, delivered, MobilityMatters.Papers.BlackHoleModel.arriveStep,
            MobilityMatters.Papers.BlackHoleModel.net, black, Function.update_of_ne hji, hd]
        have hcar : (destroy c b i p).resources.carry j = c.resources.carry j := by
          simp [destroy, Function.update_of_ne hji]
        rw [hcar]; exact ih j hndc m' hm' hg

/-! ## Execution stepping and the empty-handed sweep -/

theorem exec_succ_cons (N Δ : ℕ) (v : NView) (f : ℕ) (m : Mem) (fr : Fr) (rest : List Fr)
    (h : m.stk = fr :: rest) :
    exec N Δ v (f + 1) m = match step1 N Δ v { m with stk := rest } fr with
      | .ctl m' => exec N Δ v f m'
      | r => r := by
  conv_lhs => unfold exec
  rw [h]
  rfl

theorem places_const {w : GraphInst} {k : ℕ} {b : Fin w.n} {P : TokenPlaces.Protocol w}
    (e : Execution w k b P) (T : ℕ)
    (hT : ∀ t, T ≤ t → (e.config (t+1)).resources.places = (e.config t).resources.places)
    {u : ℕ} (hu : T ≤ u) :
    (e.config u).resources.places = (e.config T).resources.places := by
  induction u, hu using Nat.le_induction with
  | base => rfl
  | succ u hTu ih => rw [hT u hTu, ih]

theorem step_unchanged_other {w : GraphInst} {k : ℕ} {b : Fin w.n} {P : TokenPlaces.Protocol w}
    {c d : Configuration w k} {j i : Fin k} {death : Bool}
    (hs : Step b P c d j death) (hij : j ≠ i) :
    d.agents.status i = c.agents.status i ∧
    d.agents.pos i = c.agents.pos i ∧
    d.agents.state i = c.agents.state i ∧
    d.resources.carry i = c.resources.carry i := by
  have hji : i ≠ j := Ne.symm hij
  cases hs with
  | delay => exact ⟨rfl, rfl, rfl, rfl⟩
  | node _ r _ _ htc =>
    obtain ⟨h1, _, h3, h4⟩ := TokensProtocolTraceSound.compute_fields c j r _
    refine ⟨by rw [h4, Function.update_of_ne hji], by rw [h3],
      by rw [h1, Function.update_of_ne hji], ?_⟩
    rw [compute_resources]
    cases htc with
    | keep => rfl
    | put _ _ _ => simp [replace, Function.update_of_ne hji]
    | take _ _ _ _ => simp [replace, Function.update_of_ne hji]
  | arrival _ p _ _ _ safe r _ htc =>
    obtain ⟨h1, _, h3, h4⟩ := TokensProtocolTraceSound.compute_fields (delivered c b j p) j r _
    have hds : (delivered c b j p).agents.state i = c.agents.state i := by rw [delivered_state]
    have hdp : (delivered c b j p).agents.pos i = c.agents.pos i := by
      simp [delivered, MobilityMatters.Papers.BlackHoleModel.arriveStep,
        MobilityMatters.Papers.BlackHoleModel.net, safe, Function.update_of_ne hji]
    have hdst : (delivered c b j p).agents.status i = c.agents.status i := by
      simp [delivered, MobilityMatters.Papers.BlackHoleModel.arriveStep,
        MobilityMatters.Papers.BlackHoleModel.net, safe, Function.update_of_ne hji]
    refine ⟨by rw [h4, Function.update_of_ne hji, hdst], by rw [h3, hdp],
      by rw [h1, Function.update_of_ne hji, hds], ?_⟩
    rw [compute_resources]
    cases htc with
    | keep => rfl
    | put _ _ _ => simp [replace, Function.update_of_ne hji]
    | take _ _ _ _ => simp [replace, Function.update_of_ne hji]
  | death _ p _ _ _ black =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [destroy, delivered, MobilityMatters.Papers.BlackHoleModel.arriveStep,
        MobilityMatters.Papers.BlackHoleModel.net, black, Function.update_of_ne hji]
    · simp [destroy, delivered, MobilityMatters.Papers.BlackHoleModel.arriveStep,
        MobilityMatters.Papers.BlackHoleModel.net, black]
    · change (delivered c b j p).agents.state i = _; rw [delivered_state]
    · simp [destroy, Function.update_of_ne hji]

theorem op_none_of_places_eq {w : GraphInst} {k : ℕ} {r0 r : Resources w k}
    {i : Fin k} {x : Fin w.n} {o : Option (Bool × Place w.D)}
    (hc : Chosen r0 r i x o) (hp : r.places = r0.places) : o = none := by
  rcases o with _ | ⟨_ | _, p⟩
  · rfl
  · obtain ⟨_, _, hpos, rfl⟩ := hc
    have h := congrFun hp (x, p)
    simp only [replace, Function.update_self] at h
    omega
  · obtain ⟨_, _, rfl⟩ := hc
    have h := congrFun hp (x, p)
    simp only [replace, Function.update_self] at h
    omega

/-- At the next arrival of a live in-transit agent `i` after `T`, it arrives safely at
`x' = nbr pos q`, performs no token operation, and updates its state/status via the rule. -/
theorem next_arrival (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    (e : Execution w (delta w + 1) b (dobrevProtocol w)) (hs : Scheduler e)
    (T : ℕ) (hT : ∀ t, T ≤ t → (e.config (t+1)).resources.places = (e.config t).resources.places)
    (i : Fin (delta w + 1)) (halive : ∀ u, (e.config u).agents.status i ≠ .dead)
    {s : ℕ} (hsT : T ≤ s) {q : Fin w.D} {m : Mem}
    (htr : (e.config s).agents.status i = .transit q)
    (hm : Encodable.decode (α := Mem) ((e.config s).agents.state i) = some m) :
    ∃ u, s ≤ u ∧
      let c := e.config u
      let x' := w.G.nbr (c.agents.pos i) q
      let d := delivered c b i q
      let v := localView d i
      let rep := (dobrevProtocol w).rule (c.agents.state i) v
      c.agents.pos i = (e.config s).agents.pos i ∧
      c.agents.state i = (e.config s).agents.state i ∧
      c.resources.carry i = (e.config s).resources.carry i ∧
      q.val < w.G.degree (c.agents.pos i) ∧
      m.pending = some q.val ∧
      TokensProtocolTraceSound.TraceBack w b (c.agents.pos i) m.trace ∧
      v.degree = w.G.degree x' ∧
      v.entry = some (w.G.rev (c.agents.pos i) q) ∧
      v.tokens none = (e.config T).resources.places (x', none) ∧
      v.carried = c.resources.carry i ∧
      TokensProtocolTraceSound.TraceBack w b x' (arrive (forget v) m).trace ∧
      rep.operation = none ∧
      (e.config (u + 1)).agents.pos i = x' ∧
      (e.config (u + 1)).agents.state i = rep.state ∧
      (e.config (u + 1)).agents.status i = afterAct (net w.G) x' rep.action := by
  classical
  have hex : ∃ u, s ≤ u ∧ e.selected u = i := by
    obtain ⟨u, hsu, hsel, _⟩ := hs.1 s i q htr
    exact ⟨u, hsu, hsel⟩
  let u := Nat.find hex
  have hu : s ≤ u ∧ e.selected u = i := Nat.find_spec hex
  have hkeep : ∀ v, s ≤ v → v ≤ u →
      (e.config v).agents.status i = (e.config s).agents.status i ∧
      (e.config v).agents.pos i = (e.config s).agents.pos i ∧
      (e.config v).agents.state i = (e.config s).agents.state i ∧
      (e.config v).resources.carry i = (e.config s).resources.carry i := by
    intro v hsv hvu
    induction v, hsv using Nat.le_induction with
    | base => exact ⟨rfl, rfl, rfl, rfl⟩
    | succ v hsv ih =>
      have hne : e.selected v ≠ i := fun heq =>
        Nat.find_min hex (by omega) ⟨hsv, heq⟩
      obtain ⟨h1, h2, h3, h4⟩ := step_unchanged_other (e.next v) hne
      obtain ⟨i1, i2, i3, i4⟩ := ih (by omega)
      exact ⟨h1.trans i1, h2.trans i2, h3.trans i3, h4.trans i4⟩
  obtain ⟨hst, hpos, hstate, hcar⟩ := hkeep u hu.1 le_rfl
  have htru : (e.config u).agents.status i = .transit q := hst.trans htr
  have hmu : Encodable.decode (α := Mem) ((e.config u).agents.state i) = some m := by
    rw [hstate]; exact hm
  have hstep : Step b (dobrevProtocol w) (e.config u) (e.config (u + 1)) i (e.death u) := by
    have := e.next u; rwa [hu.2] at this
  generalize hd_eq : e.config (u + 1) = d_next at hstep
  generalize hdt_eq : e.death u = dth at hstep
  cases hstep with
  | delay _ _ hnt => exact absurd htru (hnt q)
  | node _ _ hen _ _ =>
    have h1 : (e.config u).agents.status i = .here := hen.1
    rw [htru] at h1; cases h1
  | death _ p' _ htr' _ black =>
    exfalso
    have := halive (u + 1)
    rw [hd_eq] at this
    exact this (by simp [destroy, delivered, MobilityMatters.Papers.BlackHoleModel.arriveStep,
      MobilityMatters.Papers.BlackHoleModel.net, black])
  | arrival _ p' _ htr' _ safe r hch _ =>
    rw [htru] at htr'; injection htr' with hp'; subst hp'
    have hinv := TokensProtocolTraceSound.inv_reachable w b hb (execution_reachable e u) i
    rw [htru] at hinv
    obtain ⟨hxb, hqdeg, m1, hm1, hpend, htb⟩ := hinv
    rw [hmu, Option.some.injEq] at hm1; subst hm1
    have hposd : (delivered (e.config u) b i q).agents.pos i = w.G.nbr ((e.config u).agents.pos i) q :=
      delivered_pos (e.config u) b i q safe
    have hentd : (delivered (e.config u) b i q).agents.entry i =
        some (w.G.rev ((e.config u).agents.pos i) q) := by
      simp [delivered, MobilityMatters.Papers.BlackHoleModel.arriveStep,
        MobilityMatters.Papers.BlackHoleModel.net, safe]
    have hds : (delivered (e.config u) b i q).agents.state i = (e.config u).agents.state i := by
      rw [delivered_state]
    have hhere : TokensProtocolTraceSound.HereOK w b m (w.G.nbr ((e.config u).agents.pos i) q)
        ((delivered (e.config u) b i q).agents.entry i) := by
      unfold TokensProtocolTraceSound.HereOK; simp only [hpend]
      exact ⟨(e.config u).agents.pos i, q, rfl, hqdeg, hxb, htb, rfl, hentd⟩
    have htb' : TokensProtocolTraceSound.TraceBack w b (w.G.nbr ((e.config u).agents.pos i) q)
        (arrive (forget (localView (delivered (e.config u) b i q) i)) m).trace :=
      TokensProtocolTraceSound.arrive_ok w b m _ _ (localView (delivered (e.config u) b i q) i) rfl hhere
    have hpeq : r.places = (e.config u).resources.places := by
      have := hT u (le_trans hsT hu.1)
      rw [hd_eq, compute_resources] at this
      exact this
    rw [hds] at hch
    have hop : ((dobrevProtocol w).rule ((e.config u).agents.state i)
        (localView (delivered (e.config u) b i q) i)).operation = none :=
      op_none_of_places_eq hch hpeq
    have hcf := TokensProtocolTraceSound.compute_fields (delivered (e.config u) b i q) i r
      ((dobrevProtocol w).rule ((delivered (e.config u) b i q).agents.state i)
        (localView (delivered (e.config u) b i q) i))
    refine ⟨u, hu.1, hpos, hstate, hcar, hqdeg, hpend, htb, ?_, hentd, ?_, rfl, htb', hop, ?_, ?_, ?_⟩
    · show w.G.degree ((delivered (e.config u) b i q).agents.pos i) = _; rw [hposd]
    · show (e.config u).resources.places ((delivered (e.config u) b i q).agents.pos i, none) = _
      rw [hposd, places_const e T hT (le_trans hsT hu.1)]
    · rw [hd_eq, hcf.2.2.1, hposd]
    · rw [hd_eq, hcf.1, Function.update_self, hds]
    · rw [hd_eq, hcf.2.2.2, Function.update_self, hposd, hds]

theorem rule_go_none (w : GraphInst) (s : ℕ) (v : LocalView w.D) (m m' : Mem) (p' : ℕ)
    (wf : List (Option ℕ)) (hdec : Encodable.decode (α := Mem) s = some m)
    (hg : hasGrab m.stk = true)
    (hex : exec w.n (delta w) (forget v) 256 (arrive (forget v) m) = .act none (.go p') wf m')
    (hp' : p' < v.degree) (hdeg : v.degree ≤ w.D) :
    ((dobrevProtocol w).rule s v).state = Encodable.encode { m' with pending := some p' } ∧
    ((dobrevProtocol w).rule s v).action = .go ⟨p', lt_of_lt_of_le hp' hdeg⟩ := by
  have hinh : inhibit (arrive (forget v) m).stk = true := by
    rw [TokensLivelockCentreMemReach.arrive_stk]; exact inhibit_of_hasGrab hg
  have hrr : r4auto (forget v) (arrive (forget v) m) = arrive (forget v) m :=
    TokensProtocolHandStack.r4auto_inhibit _ _ hinh
  have hp'f : p' < (forget v).degree := hp'
  have hp'D : p' < w.D := lt_of_lt_of_le hp' hdeg
  have hcore : coreRule w.n (delta w) s (forget v) =
      ⟨none, Encodable.encode { m' with pending := some p' }, .go p', wf, none⟩ := by
    simp [coreRule, hdec, hrr, hex, hp'f]
  change (genRule w.n (delta w) w.D s v).state = _ ∧ (genRule w.n (delta w) w.D s v).action = _
  simp [genRule, TokensProtocolImplementation.guard, decorate, hcore, convOp, opOK, hp'D]

theorem rule_take_centre_ne_none (w : GraphInst) (s : ℕ) (v : LocalView w.D) (m m' : Mem)
    (wf : List (Option ℕ)) (hdec : Encodable.decode (α := Mem) s = some m)
    (hg : hasGrab m.stk = true)
    (hex : exec w.n (delta w) (forget v) 256 (arrive (forget v) m) =
      .act (some (false, none)) .wait wf m')
    (hcar : v.carried = 0) (htok : 0 < v.tokens none) :
    ((dobrevProtocol w).rule s v).operation ≠ none := by
  have hinh : inhibit (arrive (forget v) m).stk = true := by
    rw [TokensLivelockCentreMemReach.arrive_stk]; exact inhibit_of_hasGrab hg
  have hrr : r4auto (forget v) (arrive (forget v) m) = arrive (forget v) m :=
    TokensProtocolHandStack.r4auto_inhibit _ _ hinh
  have hcore : coreRule w.n (delta w) s (forget v) =
      ⟨some (false, none), Encodable.encode m', .wait, wf, none⟩ := by
    simp [coreRule, hdec, hrr, hex]
  change (genRule w.n (delta w) w.D s v).operation ≠ none
  simp [genRule, TokensProtocolImplementation.guard, decorate, hcore, convOp, convPlace, opOK,
    placeOK, hcar, htok]

theorem afterAct_go_lt (w : GraphInst) (x : Fin w.n) (q : Fin w.D) (hq : q.val < w.G.degree x) :
    afterAct (net w.G) x (.go q) = .transit q := by
  simp [afterAct, net, hq]

/-- Helper for running `.grab0` at `H` (from `grab0 :: rest`, `home :: grab0 :: rest`, or
`route [] :: home :: grab0 :: rest` when `m_arr.trace = []`): centre of `H` is empty, and
the agent departs with `grab1 :: rest`. -/
theorem step_at_grab0_empty (w : GraphInst) (b : Fin w.n)
    (e : Execution w (delta w + 1) b (dobrevProtocol w)) (T : ℕ)
    (i : Fin (delta w + 1)) (u : ℕ) (x' : Fin w.n) (v : LocalView w.D)
    (m : Mem) (rest : List Fr)
    (hdec : Encodable.decode (α := Mem) ((e.config u).agents.state i) = some m)
    (hg : hasGrab m.stk = true)
    (hcar : v.carried = 0)
    (hdeg : v.degree = w.G.degree x')
    (htok : v.tokens none = (e.config T).resources.places (x', none))
    (htb : TokensProtocolTraceSound.TraceBack w b x' (arrive (forget v) m).trace)
    (htr0 : (arrive (forget v) m).trace = [])
    (hstk : m.stk = .grab0 :: rest ∨ m.stk = .home :: .grab0 :: rest ∨
      m.stk = .route [] :: .home :: .grab0 :: rest)
    (hop : ((dobrevProtocol w).rule ((e.config u).agents.state i) v).operation = none)
    (hstate : (e.config (u + 1)).agents.state i =
      ((dobrevProtocol w).rule ((e.config u).agents.state i) v).state)
    (hstatus : (e.config (u + 1)).agents.status i =
      afterAct (net w.G) x' ((dobrevProtocol w).rule ((e.config u).agents.state i) v).action) :
    (e.config T).resources.places (w.h, none) = 0 ∧
    ∃ q' : Fin w.D, ∃ m' : Mem,
      (e.config (u + 1)).agents.status i = .transit q' ∧
      Encodable.decode (α := Mem) ((e.config (u + 1)).agents.state i) = some m' ∧
      m'.stk = .grab1 :: rest ∧ primP m' = primP m := by
  have hx' : x' = w.h := by rw [htr0] at htb; exact htb
  subst hx'
  have hcarr : (forget v).carried = 0 := hcar
  have htokf : tok (forget v) none = (e.config T).resources.places (w.h, none) := htok
  have ha_stk := TokensLivelockCentreMemReach.arrive_stk (forget v) m
  have ha_p := arrive_primP (forget v) m
  have hex_step : exec w.n (delta w) (forget v) 256 (arrive (forget v) m) =
      if 0 < (e.config T).resources.places (w.h, none) then
        .act (some (false, none)) .wait [] { arrive (forget v) m with stk := rest }
      else
        .act none (.go (primP m)) [] (push { arrive (forget v) m with stk := rest } [.grab1]) := by
    have hsr1 : (arrive (forget v) m).sr1 = m.sr1 := by
      unfold arrive; split <;> (try split) <;> rfl
    rcases hstk with h1 | h1 | h1
    · rw [show (256 : ℕ) = 255 + 1 from rfl, exec_succ_cons _ _ _ _ _ _ _ (ha_stk.trans h1)]
      simp only [step1, hcarr, Nat.not_lt_zero, ↓reduceIte, htokf]
      split_ifs <;> simp [primP, hsr1]
    · rw [show (256 : ℕ) = 255 + 1 from rfl, exec_succ_cons _ _ _ _ _ _ _ (ha_stk.trans h1)]
      simp only [step1, htr0]
      rw [show (255 : ℕ) = 254 + 1 from rfl, exec_succ_cons _ _ _ _ _ _ _ rfl]
      simp only [step1, hcarr, Nat.not_lt_zero, ↓reduceIte, htokf]
      split_ifs <;> simp [primP, hsr1]
    · rw [show (256 : ℕ) = 255 + 1 from rfl, exec_succ_cons _ _ _ _ _ _ _ (ha_stk.trans h1)]
      simp only [step1]
      rw [show (255 : ℕ) = 254 + 1 from rfl, exec_succ_cons _ _ _ _ _ _ _ rfl]
      simp only [step1, htr0]
      rw [show (254 : ℕ) = 253 + 1 from rfl, exec_succ_cons _ _ _ _ _ _ _ rfl]
      simp only [step1, hcarr, Nat.not_lt_zero, ↓reduceIte, htokf]
      split_ifs <;> simp [primP, hsr1]
  have hzero : (e.config T).resources.places (w.h, none) = 0 := by
    by_contra hne
    have hpos : 0 < (e.config T).resources.places (w.h, none) := Nat.pos_of_ne_zero hne
    rw [ite_eq_left hpos] at hex_step
    exact rule_take_centre_ne_none w _ v m _ [] hdec hg hex_step hcar (htok ▸ hpos) hop
  rw [ite_eq_right (by omega)] at hex_step
  have hp_lt : primP m < v.degree := by
    rw [hdeg]
    exact lt_of_lt_of_le (TokensLivelockCentreMemReach.primP_lt m) (TokensPortsInv.degree_two_le w w.h)
  have hdeg_le : v.degree ≤ w.D := hdeg ▸ w.G.degree_le w.h
  obtain ⟨hru_st, hru_act⟩ := rule_go_none w _ v m _ (primP m) [] hdec hg hex_step hp_lt hdeg_le
  refine ⟨hzero, ⟨primP m, lt_of_lt_of_le hp_lt hdeg_le⟩,
    { push { arrive (forget v) m with stk := rest } [.grab1] with pending := some (primP m) },
    ?_, ?_, rfl, ha_p⟩
  · rw [hstatus, hru_act]
    exact afterAct_go_lt w w.h _ (hdeg ▸ hp_lt)
  · rw [hstate, hru_st, Encodable.encodek]

theorem step_grab0 (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    (e : Execution w (delta w + 1) b (dobrevProtocol w)) (hs : Scheduler e)
    (T : ℕ) (hT : ∀ t, T ≤ t → (e.config (t+1)).resources.places = (e.config t).resources.places)
    (i : Fin (delta w + 1)) (halive : ∀ u, (e.config u).agents.status i ≠ .dead)
    {s : ℕ} (hsT : T ≤ s) {q : Fin w.D} {m : Mem} {rest : List Fr}
    (htr : (e.config s).agents.status i = .transit q)
    (hm : Encodable.decode (α := Mem) ((e.config s).agents.state i) = some m)
    (hstk : m.stk = .grab0 :: rest) :
    (e.config T).resources.places (w.h, none) = 0 ∧
    ∃ s' q' m', s ≤ s' ∧ (e.config s').agents.status i = .transit q' ∧
      Encodable.decode (α := Mem) ((e.config s').agents.state i) = some m' ∧
      m'.stk = .grab1 :: rest ∧ primP m' = primP m := by
  have hg : hasGrab m.stk = true := by simp [hstk, hasGrab_cons, isGrab]
  have hcar0 : (e.config s).resources.carry i = 0 :=
    reachable_grab_carry_zero w b hb (execution_reachable e s) i (halive s) m hm hg
  have hgsi := memReach_GSI (TokensLivelockCentreReach.dobrev_states_memReach w b hb (execution_reachable e s) i m hm)
  obtain ⟨u, hsu, _, hstateu, hcar, _, hpend, _, hdeg, hent, htok, hvcar, htb', hop, _, hst, hstat⟩ :=
    next_arrival w b hb e hs T hT i halive hsT htr hm
  have hdecu : Encodable.decode (α := Mem) ((e.config u).agents.state i) = some m := by
    rw [hstateu]; exact hm
  have htr0 : (arrive (forget (localView (delivered (e.config u) b i q) i)) m).trace = [] := by
    rcases hgsi.2.2.2.2.2.2.2.2.2.1 (by simp [hstk]) with ⟨_, hpn⟩ | ⟨st, hmtr, hmp⟩
    · rw [hpend] at hpn; cases hpn
    · rw [hpend] at hmp
      have hqs : q.val = st.2 := Option.some.inj hmp
      simp [arrive, hpend, forget, hent, hmtr, hqs]
  obtain ⟨h0, q', m', h1, h2, h3, h4⟩ :=
    step_at_grab0_empty w b e T i u _ _ m rest hdecu hg (hvcar.trans (hcar.trans hcar0))
      hdeg htok htb' htr0 (Or.inl hstk) hop hst hstat
  exact ⟨h0, u + 1, q', m', by omega, h1, h2, h3, h4⟩

theorem step_grab1 (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    (e : Execution w (delta w + 1) b (dobrevProtocol w)) (hs : Scheduler e)
    (T : ℕ) (hT : ∀ t, T ≤ t → (e.config (t+1)).resources.places = (e.config t).resources.places)
    (i : Fin (delta w + 1)) (halive : ∀ u, (e.config u).agents.status i ≠ .dead)
    {s : ℕ} (hsT : T ≤ s) {q : Fin w.D} {m : Mem} {rest : List Fr}
    (htr : (e.config s).agents.status i = .transit q)
    (hm : Encodable.decode (α := Mem) ((e.config s).agents.state i) = some m)
    (hstk : m.stk = .grab1 :: rest) :
    (∀ j : Fin w.D, j.val = primP m → (e.config T).resources.places (w.G.nbr w.h j, none) = 0) ∧
    ∃ s' q' m', s ≤ s' ∧ (e.config s').agents.status i = .transit q' ∧
      Encodable.decode (α := Mem) ((e.config s').agents.state i) = some m' ∧
      m'.stk = .grab2 :: rest ∧ primP m' = primP m := by
  have hg : hasGrab m.stk = true := by simp [hstk, hasGrab_cons, isGrab]
  have hcar0 : (e.config s).resources.carry i = 0 :=
    reachable_grab_carry_zero w b hb (execution_reachable e s) i (halive s) m hm hg
  have hgsi := memReach_GSI (TokensLivelockCentreReach.dobrev_states_memReach w b hb (execution_reachable e s) i m hm)
  obtain ⟨hmtr, hmp⟩ := hgsi.2.2.2.2.2.2.2.2.2.2.1 (by simp [hstk])
  obtain ⟨u, hsu, _, hstateu, hcar, _, hpend, htb, hdeg, hent, htok, hvcar, htb', hop, _, hst, hstat⟩ :=
    next_arrival w b hb e hs T hT i halive hsT htr hm
  have hposH : (e.config u).agents.pos i = w.h := by rw [hmtr] at htb; exact htb
  have hqp : q.val = primP m := Option.some.inj (hpend.symm.trans hmp)
  have hdecu : Encodable.decode (α := Mem) ((e.config u).agents.state i) = some m := by
    rw [hstateu]; exact hm
  let v := localView (delivered (e.config u) b i q) i
  have hvent : v.entry = some (w.G.rev ((e.config u).agents.pos i) q) := hent
  have htr1 : (arrive (forget v) m).trace = [(q.val, (w.G.rev ((e.config u).agents.pos i) q).val)] := by
    simp [arrive, hpend, forget, hvent, hmtr]
  have hvcar0 : v.carried = 0 := hvcar.trans (hcar.trans hcar0)
  have ha_stk := TokensLivelockCentreMemReach.arrive_stk (forget v) m
  have hex_step : exec w.n (delta w) (forget v) 256 (arrive (forget v) m) =
      if 0 < (e.config T).resources.places (w.G.nbr ((e.config u).agents.pos i) q, none) then
        .act (some (false, none)) .wait [] { arrive (forget v) m with stk := rest }
      else
        .act none (.go (w.G.rev ((e.config u).agents.pos i) q).val) []
          (push { arrive (forget v) m with stk := rest } [.grab2]) := by
    have htokf : tok (forget v) none =
        (e.config T).resources.places (w.G.nbr ((e.config u).agents.pos i) q, none) := htok
    rw [show (256 : ℕ) = 255 + 1 from rfl, exec_succ_cons _ _ _ _ _ _ _ (ha_stk.trans hstk)]
    simp only [step1, htokf, backP, htr1]
    split_ifs <;> rfl
  have hzero : (e.config T).resources.places (w.G.nbr ((e.config u).agents.pos i) q, none) = 0 := by
    by_contra hne
    have hpos : 0 < (e.config T).resources.places (w.G.nbr ((e.config u).agents.pos i) q, none) :=
      Nat.pos_of_ne_zero hne
    rw [ite_eq_left hpos] at hex_step
    exact rule_take_centre_ne_none w _ v m _ [] hdecu hg hex_step hvcar0 (htok ▸ hpos) hop
  rw [ite_eq_right (by omega)] at hex_step
  have hrev_lt : (w.G.rev ((e.config u).agents.pos i) q).val < v.degree := by
    rw [hdeg]
    exact TokensLivelockCentreReach.traceBack_view w b _ _ htb' _ [] htr1
  have hdeg_le : v.degree ≤ w.D := hdeg ▸ w.G.degree_le _
  obtain ⟨hru_st, hru_act⟩ := rule_go_none w _ v m _ _ [] hdecu hg hex_step hrev_lt hdeg_le
  refine ⟨fun j hj => ?_, u + 1,
    ⟨(w.G.rev ((e.config u).agents.pos i) q).val, lt_of_lt_of_le hrev_lt hdeg_le⟩,
    { push { arrive (forget v) m with stk := rest } [.grab2] with
      pending := some (w.G.rev ((e.config u).agents.pos i) q).val },
    by omega, ?_, ?_, rfl, arrive_primP (forget v) m⟩
  · have hjq : j = q := Fin.ext (hj.trans hqp.symm)
    rw [hjq, ← hposH]; exact hzero
  · rw [hstat, hru_act]
    exact afterAct_go_lt w _ _ (hdeg ▸ hrev_lt)
  · rw [hst, hru_st, Encodable.encodek]

theorem step_grab2 (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    (e : Execution w (delta w + 1) b (dobrevProtocol w)) (hs : Scheduler e)
    (T : ℕ) (hT : ∀ t, T ≤ t → (e.config (t+1)).resources.places = (e.config t).resources.places)
    (i : Fin (delta w + 1)) (halive : ∀ u, (e.config u).agents.status i ≠ .dead)
    {s : ℕ} (hsT : T ≤ s) {q : Fin w.D} {m : Mem} {rest : List Fr}
    (htr : (e.config s).agents.status i = .transit q)
    (hm : Encodable.decode (α := Mem) ((e.config s).agents.state i) = some m)
    (hstk : m.stk = .grab2 :: rest) :
    (e.config T).resources.places (w.h, none) = 0 ∧
    ∃ s' q' m', s ≤ s' ∧ (e.config s').agents.status i = .transit q' ∧
      Encodable.decode (α := Mem) ((e.config s').agents.state i) = some m' ∧
      m'.stk = .grab3 :: rest ∧ primP m' = primP m := by
  have hg : hasGrab m.stk = true := by simp [hstk, hasGrab_cons, isGrab]
  have hcar0 : (e.config s).resources.carry i = 0 :=
    reachable_grab_carry_zero w b hb (execution_reachable e s) i (halive s) m hm hg
  have hgsi := memReach_GSI (TokensLivelockCentreReach.dobrev_states_memReach w b hb (execution_reachable e s) i m hm)
  obtain ⟨st, hmtr, hmp⟩ := hgsi.2.2.2.2.2.2.2.2.2.2.2.1 (by simp [hstk])
  obtain ⟨u, hsu, _, hstateu, hcar, _, hpend, _, hdeg, hent, htok, hvcar, htb', hop, _, hst, hstat⟩ :=
    next_arrival w b hb e hs T hT i halive hsT htr hm
  have hdecu : Encodable.decode (α := Mem) ((e.config u).agents.state i) = some m := by
    rw [hstateu]; exact hm
  let v := localView (delivered (e.config u) b i q) i
  have hvent : v.entry = some (w.G.rev ((e.config u).agents.pos i) q) := hent
  have htr0 : (arrive (forget v) m).trace = [] := by
    have hqs : q.val = st.2 := Option.some.inj (hpend.symm.trans hmp)
    simp [arrive, hpend, forget, hvent, hmtr, hqs]
  have hx' : w.G.nbr ((e.config u).agents.pos i) q = w.h := by rw [htr0] at htb'; exact htb'
  have hvcar0 : v.carried = 0 := hvcar.trans (hcar.trans hcar0)
  have ha_stk := TokensLivelockCentreMemReach.arrive_stk (forget v) m
  have ha_p := arrive_primP (forget v) m
  have hex_step : exec w.n (delta w) (forget v) 256 (arrive (forget v) m) =
      if 0 < (e.config T).resources.places (w.h, none) then
        .act (some (false, none)) .wait [] { arrive (forget v) m with stk := rest }
      else
        .act none (.go (1 - primP m)) [] (push { arrive (forget v) m with stk := rest } [.grab3]) := by
    have htokf : tok (forget v) none = (e.config T).resources.places (w.h, none) := by
      rw [← hx']; exact htok
    have ha_p' : primP { arrive (forget v) m with stk := rest } = primP m := ha_p
    rw [show (256 : ℕ) = 255 + 1 from rfl, exec_succ_cons _ _ _ _ _ _ _ (ha_stk.trans hstk)]
    simp only [step1, htokf, ha_p']
    split_ifs <;> rfl
  have hzero : (e.config T).resources.places (w.h, none) = 0 := by
    by_contra hne
    have hpos : 0 < (e.config T).resources.places (w.h, none) := Nat.pos_of_ne_zero hne
    rw [ite_eq_left hpos] at hex_step
    exact rule_take_centre_ne_none w _ v m _ [] hdecu hg hex_step hvcar0 (by rw [htok, hx']; exact hpos) hop
  rw [ite_eq_right (by omega)] at hex_step
  have hp_lt : 1 - primP m < v.degree := by
    rw [hdeg, hx']; have := TokensLivelockCentreMemReach.primP_lt m
    have := TokensPortsInv.degree_two_le w w.h; omega
  have hdeg_le : v.degree ≤ w.D := hdeg ▸ w.G.degree_le _
  obtain ⟨hru_st, hru_act⟩ := rule_go_none w _ v m _ (1 - primP m) [] hdecu hg hex_step hp_lt hdeg_le
  refine ⟨hzero, u + 1, ⟨1 - primP m, lt_of_lt_of_le hp_lt hdeg_le⟩,
    { push { arrive (forget v) m with stk := rest } [.grab3] with pending := some (1 - primP m) },
    by omega, ?_, ?_, rfl, ha_p⟩
  · rw [hstat, hru_act]
    exact afterAct_go_lt w _ _ (hdeg ▸ hp_lt)
  · rw [hst, hru_st, Encodable.encodek]

theorem step_grab3 (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    (e : Execution w (delta w + 1) b (dobrevProtocol w)) (hs : Scheduler e)
    (T : ℕ) (hT : ∀ t, T ≤ t → (e.config (t+1)).resources.places = (e.config t).resources.places)
    (i : Fin (delta w + 1)) (halive : ∀ u, (e.config u).agents.status i ≠ .dead)
    {s : ℕ} (hsT : T ≤ s) {q : Fin w.D} {m : Mem} {rest : List Fr}
    (htr : (e.config s).agents.status i = .transit q)
    (hm : Encodable.decode (α := Mem) ((e.config s).agents.state i) = some m)
    (hstk : m.stk = .grab3 :: rest) :
    (∀ j : Fin w.D, j.val = 1 - primP m → (e.config T).resources.places (w.G.nbr w.h j, none) = 0) ∧
    ∃ s' q' m', s ≤ s' ∧ (e.config s').agents.status i = .transit q' ∧
      Encodable.decode (α := Mem) ((e.config s').agents.state i) = some m' ∧
      m'.stk = .grab0 :: rest ∧ primP m' = primP m := by
  have hg : hasGrab m.stk = true := by simp [hstk, hasGrab_cons, isGrab]
  have hcar0 : (e.config s).resources.carry i = 0 :=
    reachable_grab_carry_zero w b hb (execution_reachable e s) i (halive s) m hm hg
  have hgsi := memReach_GSI (TokensLivelockCentreReach.dobrev_states_memReach w b hb (execution_reachable e s) i m hm)
  obtain ⟨hmtr, hmp⟩ := hgsi.2.2.2.2.2.2.2.2.2.2.2.2 (by simp [hstk])
  obtain ⟨u, hsu, _, hstateu, hcar, _, hpend, htb, hdeg, hent, htok, hvcar, htb', hop, _, hst, hstat⟩ :=
    next_arrival w b hb e hs T hT i halive hsT htr hm
  have hposH : (e.config u).agents.pos i = w.h := by rw [hmtr] at htb; exact htb
  have hqp : q.val = 1 - primP m := Option.some.inj (hpend.symm.trans hmp)
  have hdecu : Encodable.decode (α := Mem) ((e.config u).agents.state i) = some m := by
    rw [hstateu]; exact hm
  let v := localView (delivered (e.config u) b i q) i
  have hvent : v.entry = some (w.G.rev ((e.config u).agents.pos i) q) := hent
  have htr1 : (arrive (forget v) m).trace = [(q.val, (w.G.rev ((e.config u).agents.pos i) q).val)] := by
    simp [arrive, hpend, forget, hvent, hmtr]
  have hvcar0 : v.carried = 0 := hvcar.trans (hcar.trans hcar0)
  have ha_stk := TokensLivelockCentreMemReach.arrive_stk (forget v) m
  have hzero : (e.config T).resources.places (w.G.nbr ((e.config u).agents.pos i) q, none) = 0 := by
    by_contra hne
    have hpos : 0 < (e.config T).resources.places (w.G.nbr ((e.config u).agents.pos i) q, none) :=
      Nat.pos_of_ne_zero hne
    have htokf : tok (forget v) none =
        (e.config T).resources.places (w.G.nbr ((e.config u).agents.pos i) q, none) := htok
    have hex_take : ∃ m', exec w.n (delta w) (forget v) 256 (arrive (forget v) m) =
        .act (some (false, none)) .wait [] m' := by
      rw [show (256 : ℕ) = 255 + 1 from rfl, exec_succ_cons _ _ _ _ _ _ _ (ha_stk.trans hstk)]
      simp only [step1, htokf, hpos, ↓reduceIte]
      split_ifs <;> exact ⟨_, rfl⟩
    obtain ⟨m', hex'⟩ := hex_take
    exact rule_take_centre_ne_none w _ v m m' [] hdecu hg hex' hvcar0 (htok ▸ hpos) hop
  have hex_go : exec w.n (delta w) (forget v) 256 (arrive (forget v) m) =
      .act none (.go (w.G.rev ((e.config u).agents.pos i) q).val) []
        (push { arrive (forget v) m with stk := rest } [.grab0]) := by
    have htokf : tok (forget v) none = 0 := htok.trans hzero
    rw [show (256 : ℕ) = 255 + 1 from rfl, exec_succ_cons _ _ _ _ _ _ _ (ha_stk.trans hstk)]
    simp only [step1, htokf, Nat.not_lt_zero, ↓reduceIte, backP, htr1]
  have hrev_lt : (w.G.rev ((e.config u).agents.pos i) q).val < v.degree := by
    rw [hdeg]
    exact TokensLivelockCentreReach.traceBack_view w b _ _ htb' _ [] htr1
  have hdeg_le : v.degree ≤ w.D := hdeg ▸ w.G.degree_le _
  obtain ⟨hru_st, hru_act⟩ := rule_go_none w _ v m _ _ [] hdecu hg hex_go hrev_lt hdeg_le
  refine ⟨fun j hj => ?_, u + 1,
    ⟨(w.G.rev ((e.config u).agents.pos i) q).val, lt_of_lt_of_le hrev_lt hdeg_le⟩,
    { push { arrive (forget v) m with stk := rest } [.grab0] with
      pending := some (w.G.rev ((e.config u).agents.pos i) q).val },
    by omega, ?_, ?_, rfl, arrive_primP (forget v) m⟩
  · have hjq : j = q := Fin.ext (hj.trans hqp.symm)
    rw [hjq, ← hposH]; exact hzero
  · rw [hstat, hru_act]
    exact afterAct_go_lt w _ _ (hdeg ▸ hrev_lt)
  · rw [hst, hru_st, Encodable.encodek]

/-- Once in transit with `grab1 :: rest`, three arrivals sweep `Sr_p`, `H`, and `Sr_o`. -/
theorem sweep_from_grab1 (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    (e : Execution w (delta w + 1) b (dobrevProtocol w)) (hs : Scheduler e)
    (T : ℕ) (hT : ∀ t, T ≤ t → (e.config (t+1)).resources.places = (e.config t).resources.places)
    (i : Fin (delta w + 1)) (halive : ∀ u, (e.config u).agents.status i ≠ .dead)
    {s : ℕ} (hsT : T ≤ s) {q : Fin w.D} {m : Mem} {rest : List Fr}
    (htr : (e.config s).agents.status i = .transit q)
    (hm : Encodable.decode (α := Mem) ((e.config s).agents.state i) = some m)
    (hstk : m.stk = .grab1 :: rest) :
    ∀ x : Fin w.n, (x = w.h ∨ ∃ j : Fin w.D, j.val < 2 ∧ j.val < w.G.degree w.h ∧
      x = w.G.nbr w.h j) → (e.config T).resources.places (x, none) = 0 := by
  obtain ⟨h1, s2, q2, m2, hs12, htr2, hm2, hstk2, hp2⟩ :=
    step_grab1 w b hb e hs T hT i halive hsT htr hm hstk
  obtain ⟨hH, s3, q3, m3, hs23, htr3, hm3, hstk3, hp3⟩ :=
    step_grab2 w b hb e hs T hT i halive (le_trans hsT hs12) htr2 hm2 hstk2
  obtain ⟨h3, _⟩ :=
    step_grab3 w b hb e hs T hT i halive (le_trans hsT (le_trans hs12 hs23)) htr3 hm3 hstk3
  intro x hx
  rcases hx with rfl | ⟨j, hj2, _, rfl⟩
  · exact hH
  · have hpm := TokensLivelockCentreMemReach.primP_lt m
    by_cases hj : j.val = primP m
    · exact h1 j hj
    · exact h3 j (by rw [hp3, hp2]; omega)

/-- Cancelling the trace back to `H` under `.home :: .grab0 :: rest` reaches `.grab1 :: rest`. -/
theorem step_home_cancel (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    (e : Execution w (delta w + 1) b (dobrevProtocol w)) (hs : Scheduler e)
    (T : ℕ) (hT : ∀ t, T ≤ t → (e.config (t+1)).resources.places = (e.config t).resources.places)
    (i : Fin (delta w + 1)) (halive : ∀ u, (e.config u).agents.status i ≠ .dead)
    (rest : List Fr) :
    ∀ (n : ℕ) (s : ℕ) (q : Fin w.D) (m : Mem) (st : ℕ × ℕ) (tl : List (ℕ × ℕ)),
      tl.length = n → T ≤ s →
      (e.config s).agents.status i = .transit q →
      Encodable.decode (α := Mem) ((e.config s).agents.state i) = some m →
      m.stk = .home :: .grab0 :: rest →
      m.trace = st :: tl → m.pending = some st.2 →
      ∃ s' q' m', T ≤ s' ∧ (e.config s').agents.status i = .transit q' ∧
        Encodable.decode (α := Mem) ((e.config s').agents.state i) = some m' ∧
        m'.stk = .grab1 :: rest := by
  intro n
  induction n with
  | zero =>
    intro s q m st tl hlen hsT htr hm hstk hmtr hmp
    have htl : tl = [] := List.eq_nil_of_length_eq_zero hlen
    subst htl
    have hg : hasGrab m.stk = true := by simp [hstk, hasGrab_cons, isGrab]
    have hcar0 : (e.config s).resources.carry i = 0 :=
      reachable_grab_carry_zero w b hb (execution_reachable e s) i (halive s) m hm hg
    obtain ⟨u, hsu, _, hstateu, hcar, _, hpend, _, hdeg, hent, htok, hvcar, htb', hop, _, hst, hstat⟩ :=
      next_arrival w b hb e hs T hT i halive hsT htr hm
    have hdecu : Encodable.decode (α := Mem) ((e.config u).agents.state i) = some m := by
      rw [hstateu]; exact hm
    have htr0 : (arrive (forget (localView (delivered (e.config u) b i q) i)) m).trace = [] := by
      have hqs : q.val = st.2 := Option.some.inj (hpend.symm.trans hmp)
      simp [arrive, hpend, forget, hent, hmtr, hqs]
    obtain ⟨_, q', m', h1, h2, h3, _⟩ :=
      step_at_grab0_empty w b e T i u _ _ m rest hdecu hg (hvcar.trans (hcar.trans hcar0))
        hdeg htok htb' htr0 (Or.inr (Or.inl hstk)) hop hst hstat
    exact ⟨u + 1, q', m', by omega, h1, h2, h3⟩
  | succ n ih =>
    intro s q m st tl hlen hsT htr hm hstk hmtr hmp
    rcases tl with _ | ⟨st', tl'⟩
    · simp at hlen
    · have hg : hasGrab m.stk = true := by simp [hstk, hasGrab_cons, isGrab]
      obtain ⟨u, hsu, _, hstateu, _, _, hpend, _, hdeg, hent, _, _, htb', _, _, hst, hstat⟩ :=
        next_arrival w b hb e hs T hT i halive hsT htr hm
      have hdecu : Encodable.decode (α := Mem) ((e.config u).agents.state i) = some m := by
        rw [hstateu]; exact hm
      let v := localView (delivered (e.config u) b i q) i
      have hvent : v.entry = some (w.G.rev ((e.config u).agents.pos i) q) := hent
      have htr1 : (arrive (forget v) m).trace = st' :: tl' := by
        have hqs : q.val = st.2 := Option.some.inj (hpend.symm.trans hmp)
        simp [arrive, hpend, forget, hvent, hmtr, hqs]
      have ha_stk := TokensLivelockCentreMemReach.arrive_stk (forget v) m
      have hex_go : exec w.n (delta w) (forget v) 256 (arrive (forget v) m) =
          .act none (.go st'.2) [] (push { arrive (forget v) m with stk := .grab0 :: rest } [.home]) := by
        rw [show (256 : ℕ) = 255 + 1 from rfl, exec_succ_cons _ _ _ _ _ _ _ (ha_stk.trans hstk)]
        simp only [step1, htr1]
      have hlt : st'.2 < v.degree := by
        rw [hdeg]; exact TokensLivelockCentreReach.traceBack_view w b _ _ htb' st' tl' htr1
      have hdeg_le : v.degree ≤ w.D := hdeg ▸ w.G.degree_le _
      obtain ⟨hru_st, hru_act⟩ := rule_go_none w _ v m _ st'.2 [] hdecu hg hex_go hlt hdeg_le
      have htr' : (e.config (u + 1)).agents.status i = .transit ⟨st'.2, lt_of_lt_of_le hlt hdeg_le⟩ := by
        rw [hstat, hru_act]; exact afterAct_go_lt w _ _ (hdeg ▸ hlt)
      have hm' : Encodable.decode (α := Mem) ((e.config (u + 1)).agents.state i) =
          some { push { arrive (forget v) m with stk := .grab0 :: rest } [.home] with pending := some st'.2 } := by
        rw [hst, hru_st, Encodable.encodek]
      exact ih (u + 1) _ _ st' tl' (by simpa using hlen) (by omega) htr' hm' rfl htr1 rfl

/-- From `.home :: .grab0 :: rest` or `.route [] :: .home :: .grab0 :: rest`, reaches `.grab1 :: rest`. -/
theorem step_home_or_route0 (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    (e : Execution w (delta w + 1) b (dobrevProtocol w)) (hs : Scheduler e)
    (T : ℕ) (hT : ∀ t, T ≤ t → (e.config (t+1)).resources.places = (e.config t).resources.places)
    (i : Fin (delta w + 1)) (halive : ∀ u, (e.config u).agents.status i ≠ .dead)
    {s : ℕ} (hsT : T ≤ s) {q : Fin w.D} {m : Mem} {rest : List Fr}
    (htr : (e.config s).agents.status i = .transit q)
    (hm : Encodable.decode (α := Mem) ((e.config s).agents.state i) = some m)
    (hstk : m.stk = .home :: .grab0 :: rest ∨ m.stk = .route [] :: .home :: .grab0 :: rest) :
    ∃ s' q' m', T ≤ s' ∧ (e.config s').agents.status i = .transit q' ∧
      Encodable.decode (α := Mem) ((e.config s').agents.state i) = some m' ∧
      m'.stk = .grab1 :: rest := by
  have hg : hasGrab m.stk = true := by
    rcases hstk with h | h <;> simp [h, hasGrab_cons, isGrab]
  have hcar0 : (e.config s).resources.carry i = 0 :=
    reachable_grab_carry_zero w b hb (execution_reachable e s) i (halive s) m hm hg
  obtain ⟨u, hsu, _, hstateu, hcar, _, _, _, hdeg, _, htok, hvcar, htb', hop, _, hst, hstat⟩ :=
    next_arrival w b hb e hs T hT i halive hsT htr hm
  have hdecu : Encodable.decode (α := Mem) ((e.config u).agents.state i) = some m := by
    rw [hstateu]; exact hm
  let v := localView (delivered (e.config u) b i q) i
  have ha_stk := TokensLivelockCentreMemReach.arrive_stk (forget v) m
  rcases htr1 : (arrive (forget v) m).trace with _ | ⟨st', tl'⟩
  · obtain ⟨_, q', m', h1, h2, h3, _⟩ :=
      step_at_grab0_empty w b e T i u _ _ m rest hdecu hg (hvcar.trans (hcar.trans hcar0))
        hdeg htok htb' htr1 (Or.inr hstk) hop hst hstat
    exact ⟨u + 1, q', m', by omega, h1, h2, h3⟩
  · have hex_go : exec w.n (delta w) (forget v) 256 (arrive (forget v) m) =
        .act none (.go st'.2) [] (push { arrive (forget v) m with stk := .grab0 :: rest } [.home]) := by
      rcases hstk with h1 | h1
      · rw [show (256 : ℕ) = 255 + 1 from rfl, exec_succ_cons _ _ _ _ _ _ _ (ha_stk.trans h1)]
        simp only [step1, htr1]
      · rw [show (256 : ℕ) = 255 + 1 from rfl, exec_succ_cons _ _ _ _ _ _ _ (ha_stk.trans h1)]
        simp only [step1]
        rw [show (255 : ℕ) = 254 + 1 from rfl, exec_succ_cons _ _ _ _ _ _ _ rfl]
        simp only [step1, htr1]
    have hlt : st'.2 < v.degree := by
      rw [hdeg]; exact TokensLivelockCentreReach.traceBack_view w b _ _ htb' st' tl' htr1
    have hdeg_le : v.degree ≤ w.D := hdeg ▸ w.G.degree_le _
    obtain ⟨hru_st, hru_act⟩ := rule_go_none w _ v m _ st'.2 [] hdecu hg hex_go hlt hdeg_le
    have htr' : (e.config (u + 1)).agents.status i = .transit ⟨st'.2, lt_of_lt_of_le hlt hdeg_le⟩ := by
      rw [hstat, hru_act]; exact afterAct_go_lt w _ _ (hdeg ▸ hlt)
    have hm' : Encodable.decode (α := Mem) ((e.config (u + 1)).agents.state i) =
        some { push { arrive (forget v) m with stk := .grab0 :: rest } [.home] with pending := some st'.2 } := by
      rw [hst, hru_st, Encodable.encodek]
    exact step_home_cancel w b hb e hs T hT i halive rest tl'.length (u + 1) _ _ st' tl' rfl
      (by omega) htr' hm' rfl htr1 rfl

theorem dobrev_grab_sweep (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    (e : Execution w (delta w + 1) b (dobrevProtocol w)) (hs : Scheduler e)
    (T : ℕ) (hT : ∀ t, T ≤ t → (e.config (t+1)).resources.places = (e.config t).resources.places)
    (t : ℕ) (ht : T ≤ t) (p : Fin w.D) (m : Mem)
    (htr : (e.config (t+1)).agents.status (e.selected t) = .transit p)
    (hm : Encodable.decode (α := Mem) ((e.config (t+1)).agents.state (e.selected t)) = some m)
    (hg : (m.stk.any fun | .grab0 | .grab1 | .grab2 | .grab3 => true | _ => false) = true)
    (hno : ¬ (Fr.exAfter ∈ m.stk ∨
      (m.stk.any fun
        | .exStart _ _ | .exBeta | .bGo _ _ | .bChk _ | .bBack => true
        | _ => false) = true))
    (halive : ∀ u, (e.config u).agents.status (e.selected t) ≠ .dead) :
    ∃ u, t ≤ u ∧ (e.config u).resources.carry (e.selected t) = 0 ∧
      ∀ x : Fin w.n, (x = w.h ∨ ∃ j : Fin w.D, j.val < 2 ∧ j.val < w.G.degree w.h ∧
        x = w.G.nbr w.h j) → (e.config u).resources.places (x, none) = 0 := by
  have _ := hno
  let i := e.selected t
  have hgi : hasGrab m.stk = true := hg
  have hcar0 : (e.config (t + 1)).resources.carry i = 0 :=
    reachable_grab_carry_zero w b hb (execution_reachable e (t + 1)) i (halive (t + 1)) m hm hgi
  have hgs := memReach_grabStk (TokensLivelockCentreReach.dobrev_states_memReach w b hb (execution_reachable e (t + 1)) i m hm)
  have hcentres : ∀ x : Fin w.n, (x = w.h ∨ ∃ j : Fin w.D, j.val < 2 ∧ j.val < w.G.degree w.h ∧
      x = w.G.nbr w.h j) → (e.config T).resources.places (x, none) = 0 := by
    rcases hgs with hng | ⟨rest, _, hshape⟩
    · rw [hng] at hgi; cases hgi
    · rcases hshape with h1 | h1 | h1 | h1 | h1 | h1 | h1
      · -- .route [primP m] :: .home :: .grab0 :: rest
        obtain ⟨u, hsu, _, hstateu, _, _, _, _, hdeg, _, _, _, _, _, _, hst, hstat⟩ :=
          next_arrival w b hb e hs T hT i halive (by omega : T ≤ t + 1) htr hm
        have hdecu : Encodable.decode (α := Mem) ((e.config u).agents.state i) = some m := by
          rw [hstateu]; exact hm
        let v := localView (delivered (e.config u) b i p) i
        have ha_stk := TokensLivelockCentreMemReach.arrive_stk (forget v) m
        have hex_go : exec w.n (delta w) (forget v) 256 (arrive (forget v) m) =
            .act none (.go (primP m)) []
              (push { arrive (forget v) m with stk := .home :: .grab0 :: rest } [.route []]) := by
          rw [show (256 : ℕ) = 255 + 1 from rfl, exec_succ_cons _ _ _ _ _ _ _ (ha_stk.trans h1)]
          simp only [step1]
        have hp_lt : primP m < v.degree := by
          rw [hdeg]
          exact lt_of_lt_of_le (TokensLivelockCentreMemReach.primP_lt m) (TokensPortsInv.degree_two_le w _)
        have hdeg_le : v.degree ≤ w.D := hdeg ▸ w.G.degree_le _
        obtain ⟨hru_st, hru_act⟩ := rule_go_none w _ v m _ (primP m) [] hdecu hgi hex_go hp_lt hdeg_le
        have htr' : (e.config (u + 1)).agents.status i =
            .transit ⟨primP m, lt_of_lt_of_le hp_lt hdeg_le⟩ := by
          rw [hstat, hru_act]; exact afterAct_go_lt w _ _ (hdeg ▸ hp_lt)
        have hm' : Encodable.decode (α := Mem) ((e.config (u + 1)).agents.state i) =
            some { push { arrive (forget v) m with stk := .home :: .grab0 :: rest } [.route []] with
              pending := some (primP m) } := by
          rw [hst, hru_st, Encodable.encodek]
        obtain ⟨s1, q1, m1, hs1, htr1, hm1, hstk1⟩ :=
          step_home_or_route0 w b hb e hs T hT i halive (by omega : T ≤ u + 1) htr' hm' (Or.inr rfl)
        exact sweep_from_grab1 w b hb e hs T hT i halive hs1 htr1 hm1 hstk1
      · -- .route [] :: .home :: .grab0 :: rest
        obtain ⟨s1, q1, m1, hs1, htr1, hm1, hstk1⟩ :=
          step_home_or_route0 w b hb e hs T hT i halive (by omega : T ≤ t + 1) htr hm (Or.inr h1)
        exact sweep_from_grab1 w b hb e hs T hT i halive hs1 htr1 hm1 hstk1
      · -- .home :: .grab0 :: rest
        obtain ⟨s1, q1, m1, hs1, htr1, hm1, hstk1⟩ :=
          step_home_or_route0 w b hb e hs T hT i halive (by omega : T ≤ t + 1) htr hm (Or.inl h1)
        exact sweep_from_grab1 w b hb e hs T hT i halive hs1 htr1 hm1 hstk1
      · -- .grab0 :: rest
        obtain ⟨_, s1, q1, m1, hs1, htr1, hm1, hstk1, _⟩ :=
          step_grab0 w b hb e hs T hT i halive (by omega : T ≤ t + 1) htr hm h1
        exact sweep_from_grab1 w b hb e hs T hT i halive (by omega) htr1 hm1 hstk1
      · -- .grab1 :: rest
        exact sweep_from_grab1 w b hb e hs T hT i halive (by omega : T ≤ t + 1) htr hm h1
      · -- .grab2 :: rest
        obtain ⟨_, s3, q3, m3, hs3, htr3, hm3, hstk3, _⟩ :=
          step_grab2 w b hb e hs T hT i halive (by omega : T ≤ t + 1) htr hm h1
        obtain ⟨_, s0, q0, m0, hs0, htr0, hm0, hstk0, _⟩ :=
          step_grab3 w b hb e hs T hT i halive (by omega) htr3 hm3 hstk3
        obtain ⟨_, s1, q1, m1, hs1, htr1, hm1, hstk1, _⟩ :=
          step_grab0 w b hb e hs T hT i halive (by omega) htr0 hm0 hstk0
        exact sweep_from_grab1 w b hb e hs T hT i halive (by omega) htr1 hm1 hstk1
      · -- .grab3 :: rest
        obtain ⟨_, s0, q0, m0, hs0, htr0, hm0, hstk0, _⟩ :=
          step_grab3 w b hb e hs T hT i halive (by omega : T ≤ t + 1) htr hm h1
        obtain ⟨_, s1, q1, m1, hs1, htr1, hm1, hstk1, _⟩ :=
          step_grab0 w b hb e hs T hT i halive (by omega) htr0 hm0 hstk0
        exact sweep_from_grab1 w b hb e hs T hT i halive (by omega) htr1 hm1 hstk1
  refine ⟨t + 1, by omega, hcar0, fun x hx => ?_⟩
  rw [places_const e T hT (by omega : T ≤ t + 1)]
  exact hcentres x hx

end MobilityMatters.Survey.BlackHoleSearch.TokensLivelockGrabSweep
