module

public import MobilityMatters.Survey.TreasureHunt.Rows.LinePebblesTwo
public import MobilityMatters.Survey.TreasureHunt.Rows.LinePebblesMany
public import MobilityMatters.Survey.TreasureHunt.Rows.LinePebblesSupply
public import MobilityMatters.Formalization.Claims.TreasureHunt.LinePebbles

@[expose] public section

/-!
# The variant `line-pebbles` of the family `treasure-hunt`: model and survey rows (hub task #6536)

HAND-WRITTEN. The theorems of [Dobrev2026Pebbles] are proved in `Rows/LinePebblesTwo.lean`,
`Rows/LinePebblesMany.lean` and `Rows/LinePebblesSupply.lean` over the statements of
`LinePebblesModel.lean`. This file assembles a `Formalization.Model` over the same finite-state
agent, transfers the upper bounds to it and binds the two generated rows of
`Formalization/Claims/TreasureHunt/LinePebbles.lean`.

## The model `model_line_pebbles` ([Dobrev2026Pebbles] §2.1-2.2, pp. 256-257)

* `World = ℤ`: the position `z` of the treasure; the agent starts at `0` on an empty path.
* `Algo = LineAlgo`: a controller with `K` states, independent of `z`, and its supply schedule
  `k(d)`, the number of pebbles in the bag at the start when the treasure is at distance `d = |z|`.
* `Solves` (= `goal`): the agent arrives at `z` (`hitCost ≠ none`).
* `time`: the moves up to the first arrival (`hitCost`). It is the junk value `0` when there is no
  arrival; `timeBounded = Solves` marks that case.
* `bits`: the **number of pebbles** `k(|z|)`, not bits. The number of states is in no slot: it is
  the field `K` of the algorithm, and `line_pebbles_two_at_model` reads it there.
* `size = |z|`: the distance, the source's own parameter ("cost vs the distance `n` of the
  treasure", p. 257). It is not a node count: the path is infinite.
* `edges = |z|`: the edges between the start and the treasure. It is not the edge count of the
  infinite path.
* `degree = 2`, `team = agents = 1`. `colours = 0`: the agent has no lights; its states are not
  counted here.

## Rows

| Source | Lean name | Status |
|---|---|---|
| generated row `_0` (restated 26 Dec 2026: `O(log log d)` pebbles, `O(d log d)` moves) | `Dobrev2026Pebbles_line_pebbles_0_at_model` | PROVED |
| `O(d log d)` moves with `O(log log d)` pebbles (abstract p. 253; Thm 2 p. 266; text after Thm 7, p. 268) | `line_pebbles_supply_at_model` | PROVED, from `r0Supply_holds`; row `_0` follows from this algorithm |
| Thm 7 (p. 268), `4 ≤ k ≤ 10` | `line_pebbles_fixed_small_at_model` | PROVED, from `thm7_holds` |
| Thm 7 (p. 268), `k ≥ 11` | `line_pebbles_fixed_large_at_model` | PROVED, from `thm7_holds` |
| generated row `_1` (restated 26 Dec 2026: `O(d²/K)` moves with exactly two pebbles) | `Dobrev2026Pebbles_line_pebbles_1_at_model` | PROVED for even `K ≥ 4` |
| Thm 5, upper bound (pp. 267-268): `O(d²/K)` with exactly two pebbles | `line_pebbles_two_at_model` | PROVED for even `K ≥ 4` (the construction's own restriction), from `thm5Upper_holds`; row `_1` follows from it |
| Thm 5, lower bound; Thm 8 | none here | NOT STATED at this model; see below |
| an algorithm that solves every world | `sweep_solves_at_model` | PROVED |
| an algorithm that fails | `rightAgent_fails_at_model` | PROVED |
| the schedule can give the distance away | `schedule_reveals_distance` | PROVED (not in the source) |

## Declared deviation: the supply schedule

The `O(log log d)` row needs a supply that grows with the distance against one fixed controller,
so the schedule `k(d)` is part of the algorithm. The supply can then tell the agent something
about `d`: with `k(d) = d` a two-state agent needs at most `3 d` moves
(`schedule_reveals_distance`). The bound `Ω(d log d)` of Thm 8 is therefore false at this model.
**No lower bound and no tightness row may be read on `model_line_pebbles`.** They stay on
`LinePebbles.thm8Lower` (unlimited bag) and `LinePebbles.thm5Lower` (two pebbles), proved as
`thm8Lower_holds` and `thm5Lower_holds`.

At `d = 1` the source's bound `d log d` is `0`, so `line_pebbles_supply_at_model` gives
`C d (log d + 1)` at every distance and `C d log d` for `d ≥ 2`. `log` is `Nat.log 2`.
-/

namespace MobilityMatters.Survey.TreasureHunt.LinePebblesBinding

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents.FiniteStateAgent
open MobilityMatters.Survey.TreasureHunt.Models.LinePebbles

/-- An algorithm of the variant: a finite-state controller and its supply schedule. -/
structure LineAlgo where
  /-- the number of states of the controller, independent of the treasure -/
  K : ℕ
  /-- the controller ([Dobrev2026Pebbles] p. 257) -/
  agent : FSAgent K
  /-- the number of pebbles in the bag at the start, for each distance of the treasure -/
  supply : ℕ → ℕ

/-- The first arrival at `z`, with the supply for the distance `|z|`. -/
noncomputable def lineHit (a : LineAlgo) (z : ℤ) : Option ℕ :=
  hitCost a.agent (some (a.supply z.natAbs)) z

/-- The model of the variant `line-pebbles`. `bits` is the number of pebbles; `size` and `edges`
are the distance `|z|`, not counts of the infinite path (module docstring). -/
noncomputable def model_line_pebbles : Model where
  assumptions := [("agent-memory", "finite"), ("direction", "undirected"),
    ("dynamics", "static"), ("graph-size", "locally-finite"), ("markers", "pebbles"),
    ("topology", "path")]
  World := ℤ
  Algo := LineAlgo
  goal a z := lineHit a z ≠ none
  Solves a z := lineHit a z ≠ none
  team _ := 1
  size z := z.natAbs
  edges z := z.natAbs
  degree _ := 2
  agents _ := 1
  colours _ := 0
  bits a z := a.supply z.natAbs
  time a z := (lineHit a z).getD 0
  timeBounded a z := lineHit a z ≠ none

/-- The model has the assumptions the survey records for the variant. -/
theorem model_line_pebbles_assumptions : model_line_pebbles.assumptions = Claims.treasure_hunt.assumptions_line_pebbles := rfl

/-- The time is the first arrival. -/
theorem time_eq {a : LineAlgo} {z : ℤ} {T : ℕ} (h : lineHit a z = some T) :
    model_line_pebbles.time a z = T := by
  show (lineHit a z).getD 0 = T
  rw [h]; rfl

/-- A bound on the worst cost at distance `|z|` bounds the time in the world `z`. -/
theorem of_worst {a : LineAlgo} {z : ℤ} {T : ℕ}
    (h : worstHit a.agent (some (a.supply z.natAbs)) z.natAbs = some T) :
    model_line_pebbles.Solves a z ∧ model_line_pebbles.time a z ≤ T := by
  unfold worstHit at h
  split at h
  · rename_i x y hx hy
    have hT : max x y = T := by simpa using h
    rcases Int.natAbs_eq z with hz | hz
    · have e : lineHit a z = some x := by unfold lineHit; rw [← hx, ← hz]
      exact ⟨by show lineHit a z ≠ none; rw [e]; simp, by rw [time_eq e]; omega⟩
    · have e : lineHit a z = some y := by unfold lineHit; rw [← hy, ← hz]
      exact ⟨by show lineHit a z ≠ none; rw [e]; simp, by rw [time_eq e]; omega⟩
  · simp at h

/-- The first arrival at a cell nearer than an arrival. -/
theorem hit_nearer {K : ℕ} (A : FSAgent K) (k : Option ℕ) {T : ℕ}
    (h : worstHit A k 2 = some T) : ∃ T', worstHit A k 1 = some T' ∧ T' ≤ T := by
  unfold worstHit at h
  split at h
  · rename_i x y hx hy
    have hT : max x y = T := by simpa using h
    have key : ∀ (e : ℤ) (X : ℕ), e = 1 ∨ e = -1 → hitCost A k (2 * e) = some X →
        ∃ Y ≤ X, hitCost A k e = some Y := by
      intro e X he hX
      obtain ⟨p, -⟩ := (firstHit_eq_some_iff _ _ _).mp hX
      have : ∃ t ≤ X, (frun A k t).pos = e := by
        by_contra hc
        push Not at hc
        have : ∀ t ≤ X, (frun A k t).pos * e < 1 := by
          intro t
          induction t with
          | zero => intro _; simp [frun, finit]
          | succ t ih =>
            intro ht
            have h1 := ih (by omega)
            have h2 := MobilityMatters.Survey.TreasureHunt.Rows.LinePebblesSupply.step_unit A k t
            have h3 := hc (t + 1) ht
            rcases he with rfl | rfl <;> omega
        have h1 := this X le_rfl
        rw [p] at h1
        rcases he with rfl | rfl <;> omega
      obtain ⟨t, ht, e1⟩ := this
      classical
      have hex : ∃ t, (frun A k t).pos = e := ⟨t, e1⟩
      refine ⟨Nat.find hex, (Nat.find_min' hex e1).trans ht, ?_⟩
      exact (firstHit_eq_some_iff _ _ _).mpr ⟨Nat.find_spec hex, fun s hs => Nat.find_min hex hs⟩
    obtain ⟨x', hx', ex⟩ := key 1 x (.inl rfl) (by simpa using hx)
    obtain ⟨y', hy', ey⟩ := key (-1) y (.inr rfl) (by simpa using hy)
    refine ⟨max x' y', ?_, by omega⟩
    unfold worstHit
    rw [show ((1 : ℕ) : ℤ) = 1 from rfl, ex, ey]
  · simp at h

/-- **`O(d log d)` moves with `O(log log d)` pebbles** ([Dobrev2026Pebbles] abstract p. 253, Thm 2
p. 266, text after Thm 7 p. 268), at the model: one algorithm finds the treasure in every world
with at most `C (log log d + 1)` pebbles, `d = |z|`. -/
theorem line_pebbles_supply_at_model : ∃ (C : ℕ) (a : LineAlgo), ∀ z : ℤ,
    model_line_pebbles.Solves a z ∧
    model_line_pebbles.bits a z ≤ C * (Nat.log 2 (Nat.log 2 z.natAbs) + 1) ∧
    model_line_pebbles.time a z ≤ C * z.natAbs * (Nat.log 2 z.natAbs + 1) ∧
    (2 ≤ z.natAbs → model_line_pebbles.time a z ≤ C * z.natAbs * Nat.log 2 z.natAbs) := by
  obtain ⟨C, K, A, k, hk, hT⟩ := Rows.LinePebblesSupply.r0Supply_holds
  refine ⟨2 * C, ⟨K, A, fun d => k (max d 2)⟩, fun z => ?_⟩
  have hb : k (max z.natAbs 2) ≤ C * (Nat.log 2 (Nat.log 2 z.natAbs) + 1) := by
    rcases le_or_gt 2 z.natAbs with h | h
    · rw [max_eq_left h]; exact hk _
    · rw [max_eq_right h.le]
      refine (hk 2).trans (Nat.mul_le_mul_left _ ?_)
      have : Nat.log 2 (Nat.log 2 2) = 0 := by
        rw [show Nat.log 2 2 = 1 from Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)]
        simp
      omega
  have hbits : model_line_pebbles.bits ⟨K, A, fun d => k (max d 2)⟩ z ≤
      2 * C * (Nat.log 2 (Nat.log 2 z.natAbs) + 1) := by
    show k (max z.natAbs 2) ≤ _
    nlinarith
  rcases le_or_gt 2 z.natAbs with h | h
  · obtain ⟨T, h1, h2⟩ := hT _ h
    obtain ⟨s, t⟩ := of_worst (a := ⟨K, A, fun d => k (max d 2)⟩) (z := z) (T := T)
      (by show worstHit A (some (k (max _ 2))) _ = _; rw [max_eq_left h]; exact h1)
    refine ⟨s, hbits, ?_, fun _ => ?_⟩ <;> nlinarith
  · rcases Nat.lt_or_ge z.natAbs 1 with h0 | h0
    · obtain rfl : z = 0 := by omega
      have e : lineHit ⟨K, A, fun d => k (max d 2)⟩ 0 = some 0 := hitCost_zero _ _
      refine ⟨by show lineHit _ _ ≠ none; rw [e]; simp, hbits, ?_, fun h => by simp at h⟩
      rw [time_eq e]; exact Nat.zero_le _
    · obtain ⟨T, h1, h2⟩ := hT 2 le_rfl
      obtain ⟨T', h3, h4⟩ := hit_nearer _ _ h1
      have hz : z.natAbs = 1 := by omega
      obtain ⟨s, t⟩ := of_worst (a := ⟨K, A, fun d => k (max d 2)⟩) (z := z) (T := T')
        (by show worstHit A (some (k (max _ 2))) _ = _; rw [hz]; exact h3)
      refine ⟨s, hbits, ?_, fun h => by omega⟩
      rw [hz]
      rw [show Nat.log 2 2 = 1 from Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)] at h2
      simp only [Nat.log_one_right]
      omega

/-- An algorithm that finds every treasure gives the row. -/
theorem claim_of_solves (a : LineAlgo) (h : ∀ z, model_line_pebbles.Solves a z) :
    Claim model_line_pebbles .finite .finite .finite .finite :=
  ⟨a, trivial, trivial, trivial, trivial, ⟨(0 : ℤ), trivial⟩, fun z _ => h z⟩

/-- **Survey row `_0`** of [Dobrev2026Pebbles], by the algorithm of `line_pebbles_supply_at_model`:
`O(log log d)` pebbles and `O(d log d)` moves. -/
theorem Dobrev2026Pebbles_line_pebbles_0_at_model :
    Claims.treasure_hunt.obligation_Dobrev2026Pebbles_line_pebbles_0 model_line_pebbles
      model_line_pebbles_assumptions := by
  obtain ⟨C, a, h⟩ := line_pebbles_supply_at_model
  refine ⟨a, trivial, trivial, ⟨C, fun z => ?_⟩, ⟨⟨2 * C, fun z => ?_⟩, fun z _ => (h z).1⟩,
    ⟨(0 : ℤ), trivial⟩, fun z _ => (h z).1⟩
  · exact (h z).2.1.trans_eq (Nat.mul_succ _ _)
  · obtain ⟨-, -, h1, h2⟩ := h z
    show model_line_pebbles.time a z ≤ 2 * C * (z.natAbs * Nat.log 2 z.natAbs) + 2 * C
    rcases le_or_gt 2 z.natAbs with hz | hz
    · have := h2 hz
      nlinarith [Nat.zero_le (C * (z.natAbs * Nat.log 2 z.natAbs))]
    · have h0 : Nat.log 2 z.natAbs = 0 := Nat.log_of_lt hz
      rw [h0] at h1 ⊢
      nlinarith

/-- **[Dobrev2026Pebbles] Thm 5, upper bound** (pp. 267-268), at the model, for **exactly two
pebbles** in every world: for every even `K ≥ 4` an algorithm with `K` states finds every treasure,
in at most `C d²/K` moves when `d = |z|` is large. `C` does not depend on `K`. -/
theorem line_pebbles_two_at_model : ∃ C : ℕ, ∀ K : ℕ, 4 ≤ K → Even K →
    ∃ a : LineAlgo, a.K = K ∧ (∀ z, model_line_pebbles.bits a z = 2) ∧
      (∀ z, model_line_pebbles.Solves a z) ∧
      ∃ d₀ : ℕ, ∀ z : ℤ, d₀ ≤ z.natAbs →
        model_line_pebbles.time a z * K ≤ C * z.natAbs ^ 2 := by
  obtain ⟨C, h⟩ := Rows.LinePebblesTwo.thm5Upper_holds
  refine ⟨C, fun K hK hE => ?_⟩
  obtain ⟨A, hs, d₀, hd⟩ := h K hK hE
  refine ⟨⟨K, A, fun _ => 2⟩, rfl, fun _ => rfl, fun z => hs z, d₀, fun z hz => ?_⟩
  obtain ⟨T, h1, h2⟩ := hd _ hz
  exact (Nat.mul_le_mul_right K (of_worst (a := ⟨K, A, fun _ => 2⟩) h1).2).trans h2

/-- **Survey row `_1`** of [Dobrev2026Pebbles]: `O(d²/K)` moves with exactly two pebbles and `K`
states, for every even `K ≥ 4`; `line_pebbles_two_at_model`. -/
theorem Dobrev2026Pebbles_line_pebbles_1_at_model :
    Claims.treasure_hunt.obligation_Dobrev2026Pebbles_line_pebbles_1 model_line_pebbles
      model_line_pebbles_assumptions LineAlgo.K :=
  line_pebbles_two_at_model

/-- **[Dobrev2026Pebbles] Thm 7** (p. 268) at the model, exactly `k` pebbles, `4 ≤ k ≤ 10`:
`time/d = O(d^{1/(k-2)})`, written without reals. -/
theorem line_pebbles_fixed_small_at_model (k : ℕ) (h4 : 4 ≤ k) (h10 : k ≤ 10) :
    ∃ a : LineAlgo, (∀ z, model_line_pebbles.bits a z = k) ∧
      (∀ z, model_line_pebbles.Solves a z) ∧ ∃ C d₀ : ℕ, ∀ z : ℤ, d₀ ≤ z.natAbs →
        model_line_pebbles.time a z ^ (k - 2) ≤ C ^ (k - 2) * z.natAbs ^ (k - 1) := by
  obtain ⟨K, A, hs, C, d₀, hd⟩ := Rows.LinePebblesMany.thm7_holds.1 k h4 h10
  refine ⟨⟨K, A, fun _ => k⟩, fun _ => rfl, fun z => hs z, C, d₀, fun z hz => ?_⟩
  obtain ⟨T, h1, h2⟩ := hd _ hz
  exact (Nat.pow_le_pow_left (of_worst (a := ⟨K, A, fun _ => k⟩) h1).2 _).trans h2

/-- **[Dobrev2026Pebbles] Thm 7** (p. 268) at the model, exactly `k ≥ 11` pebbles, `r = ⌊k/5⌋`:
`time/d = O(10^r d^{1/4^r})`, written without reals. -/
theorem line_pebbles_fixed_large_at_model (k : ℕ) (h11 : 11 ≤ k) :
    ∃ a : LineAlgo, (∀ z, model_line_pebbles.bits a z = k) ∧
      (∀ z, model_line_pebbles.Solves a z) ∧ ∃ C d₀ : ℕ, ∀ z : ℤ, d₀ ≤ z.natAbs →
        model_line_pebbles.time a z ^ (4 ^ (k / 5)) ≤
          (C * 10 ^ (k / 5)) ^ (4 ^ (k / 5)) * z.natAbs ^ (4 ^ (k / 5) + 1) := by
  obtain ⟨K, A, hs, C, d₀, hd⟩ := Rows.LinePebblesMany.thm7_holds.2 k h11
  refine ⟨⟨K, A, fun _ => k⟩, fun _ => rfl, fun z => hs z, C, d₀, fun z hz => ?_⟩
  obtain ⟨T, h1, h2⟩ := hd _ hz
  exact (Nat.pow_le_pow_left (of_worst (a := ⟨K, A, fun _ => k⟩) h1).2 _).trans h2

/-! ## An algorithm that fails and one that solves -/

/-- The agent that only moves right misses the treasure at `-1`, whatever its supply. -/
theorem rightAgent_fails_at_model (s : ℕ → ℕ) :
    ¬ model_line_pebbles.Solves ⟨1, rightAgent, s⟩ (-1 : ℤ) :=
  fun h => h (rightAgent_miss _)

/-- As long as `t ≤ k`, a supply of `k` pebbles is as good as the unlimited bag. -/
theorem frun_some_eq_none {K : ℕ} (A : FSAgent K) (k t : ℕ) (h : t ≤ k) :
    frun A (some k) t = frun A none t ∧ (frun A none t).tape.card ≤ t := by
  induction t with
  | zero => exact ⟨rfl, by simp [frun, finit]⟩
  | succ t ih =>
    obtain ⟨e, c⟩ := ih (by omega)
    have hs : hasSupply (some k) (frun A none t).tape = hasSupply none (frun A none t).tape := by
      simp only [hasSupply, decide_eq_true_eq]; omega
    constructor
    · show fstep A (some k) (frun A (some k) t) = fstep A none (frun A none t)
      rw [e]
      unfold fstep fact srcOut newTape
      rw [hs]
    · show (fstep A none (frun A none t)).tape.card ≤ t + 1
      unfold fstep
      split
      · omega
      · simp only [fact, newTape, hasSupply]
        split
        · exact (Finset.card_insert_le _ _).trans (by simpa using c)
        · exact Finset.card_erase_le.trans (by omega)

/-- An arrival within `k` moves with the unlimited bag is the same arrival with `k` pebbles. -/
theorem hitCost_some_of_none {K : ℕ} {A : FSAgent K} {z : ℤ} {T k : ℕ}
    (h : hitCost A none z = some T) (hk : T ≤ k) : hitCost A (some k) z = some T := by
  unfold hitCost at h ⊢
  rw [firstHit_eq_some_iff] at h ⊢
  refine ⟨?_, fun t ht => ?_⟩
  · show (frun A (some k) T).pos = z
    rw [(frun_some_eq_none A k T hk).1]; exact h.1
  · show (frun A (some k) t).pos ≠ z
    rw [(frun_some_eq_none A k t (by omega)).1]; exact h.2 t ht

/-- The sweep agent with a supply as large as its worst cost at the distance. -/
noncomputable def sweepAlgo : LineAlgo :=
  ⟨2, sweepAgent, fun d => (worstHit sweepAgent none d).getD 0⟩

/-- The sweep agent finds the treasure in every world, with a finite supply. -/
theorem sweep_solves_at_model (z : ℤ) : model_line_pebbles.Solves sweepAlgo z := by
  obtain ⟨T, hT⟩ := worstHit_of_solves sweep_solves z.natAbs
  obtain ⟨X, hX⟩ := Option.ne_none_iff_exists'.mp (sweep_solves z)
  have hle : X ≤ T := by
    have hT' := hT
    unfold worstHit at hT'
    split at hT'
    · rename_i x y hx hy
      have hm : max x y = T := by simpa using hT'
      rcases Int.natAbs_eq z with hz | hz
      · rw [← hz, hX] at hx; have : X = x := by simpa using hx
        omega
      · rw [← hz, hX] at hy; have : X = y := by simpa using hy
        omega
    · simp at hT'
  show hitCost sweepAgent (some ((worstHit sweepAgent none z.natAbs).getD 0)) z ≠ none
  rw [hT]
  show hitCost sweepAgent (some T) z ≠ none
  rw [hitCost_some_of_none hX hle]; simp

/-! ## The supply schedule can give the distance away -/

/-- State `0`: lay pebbles leftwards until the bag is empty; state `1`: go right for ever. -/
def unaryAgent : FSAgent 2 :=
  ⟨0, fun s m e => if s = 0 ∧ e = false then ⟨0, true, false, false⟩ else ⟨1, m, true, false⟩⟩

/-- One step of `unaryAgent` in state `0` with a pebble left: lay it and go left. -/
theorem unary_lay {d : ℕ} {p : ℤ} {T : Finset ℤ} (h : hasSupply (some d) T = true) :
    fstep unaryAgent (some d) ⟨p, 0, T, false⟩ = ⟨p - 1, 0, insert p T, false⟩ := by
  simp [fstep, fact, srcOut, newTape, unaryAgent, h]

/-- One step of `unaryAgent` in state `1`, or with the bag empty: go right in state `1`. -/
theorem unary_go {d : ℕ} {c : FConf 2} (hc : c.halted = false)
    (h : c.state = 1 ∨ hasSupply (some d) c.tape = false) :
    (fstep unaryAgent (some d) c).pos = c.pos + 1 ∧
    (fstep unaryAgent (some d) c).state = 1 ∧
    (fstep unaryAgent (some d) c).halted = false := by
  rcases h with h | h <;> simp [fstep, fact, srcOut, unaryAgent, h, hc]

/-- The first `d` steps of `unaryAgent` lay a pebble on each cell of `(-t, 0]`. -/
theorem unary_left (d t : ℕ) (h : t ≤ d) :
    frun unaryAgent (some d) t = ⟨-(t : ℤ), 0, Finset.Ioc (-(t : ℤ)) 0, false⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hs : hasSupply (some d) (Finset.Ioc (-(t : ℤ)) 0) = true := by
      simp only [hasSupply, Int.card_Ioc, decide_eq_true_eq]; omega
    have e : insert (-(t : ℤ)) (Finset.Ioc (-(t : ℤ)) 0) =
        Finset.Ioc (-((t + 1 : ℕ) : ℤ)) 0 := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Ioc]; omega
    rw [show frun unaryAgent (some d) (t + 1) =
      fstep unaryAgent (some d) (frun unaryAgent (some d) t) from rfl, ih (by omega),
      unary_lay hs, e, show -(t : ℤ) - 1 = -((t + 1 : ℕ) : ℤ) by push_cast; ring]

/-- From step `d + 1` on, `unaryAgent` moves right from `-d`. -/
theorem unary_right (d t : ℕ) :
    (frun unaryAgent (some d) (d + 1 + t)).pos = -(d : ℤ) + 1 + t ∧
    (frun unaryAgent (some d) (d + 1 + t)).state = 1 ∧
    (frun unaryAgent (some d) (d + 1 + t)).halted = false := by
  induction t with
  | zero =>
    have hs : hasSupply (some d) (Finset.Ioc (-(d : ℤ)) 0) = false := by
      simp [hasSupply]
    have h := unary_go (d := d) (c := ⟨-(d : ℤ), 0, Finset.Ioc (-(d : ℤ)) 0, false⟩) rfl (.inr hs)
    rw [← unary_left d d le_rfl] at h
    refine ⟨h.1.trans ?_, h.2⟩
    rw [unary_left d d le_rfl]; simp
  | succ t ih =>
    obtain ⟨p, s, a⟩ := ih
    have h := unary_go (d := d) a (.inl s)
    refine ⟨h.1.trans ?_, h.2⟩
    rw [p]; push_cast; ring

/-- With the schedule `k(d) = d` a two-state agent needs at most `3 d` moves, so no lower
bound of the source may be read on `model_line_pebbles` (module docstring). -/
theorem schedule_reveals_distance (z : ℤ) :
    model_line_pebbles.Solves ⟨2, unaryAgent, id⟩ z ∧
    model_line_pebbles.time ⟨2, unaryAgent, id⟩ z ≤ 3 * z.natAbs := by
  classical
  have : ∃ t ≤ 3 * z.natAbs, (frun unaryAgent (some z.natAbs) t).pos = z := by
    rcases le_or_gt z 0 with h | h
    · exact ⟨z.natAbs, by omega, by rw [unary_left _ _ le_rfl]; show -(z.natAbs : ℤ) = z; omega⟩
    · refine ⟨z.natAbs + 1 + (2 * z.natAbs - 1), by omega, ?_⟩
      rw [(unary_right _ _).1]; omega
  obtain ⟨t, ht, e⟩ := this
  have hex : ∃ t, (frun unaryAgent (some z.natAbs) t).pos = z := ⟨t, e⟩
  have h : lineHit ⟨2, unaryAgent, id⟩ z = some (Nat.find hex) :=
    (firstHit_eq_some_iff _ _ _).mpr ⟨Nat.find_spec hex, fun s hs => Nat.find_min hex hs⟩
  refine ⟨by show lineHit _ _ ≠ none; rw [h]; simp, ?_⟩
  rw [time_eq h]; exact (Nat.find_min' hex e).trans ht

end MobilityMatters.Survey.TreasureHunt.LinePebblesBinding
