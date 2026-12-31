module

public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GProtocol
public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GTokens

@[expose] public section

/-!
# Theorem 5 of [Shibata2022Almost], gathered phase: the minor's token count is sound (hub task #3480 split)

Part of the soundness proof `KnowsKT5GSound.protocol_sound` (no agent of `KnowsKT5GProtocol`
ever reports a wrong ring size). `S t i` below abbreviates `PSt.dec ((c t).st i)`, the record of
agent `i` at round `t`; `v` is its view `viewOf home (c t) i`.

Proof: the sweep invariant `Sweep` (start node `y`, direction `σ = ∓1` for mode `0`/`1`,
position `y + σ (D + [not blocked])`, `c` = token sightings at `y + σ d`, `d ≤ D`, `f` = the
first one) holds at every round in which the minor (rank `0`) is in mode `0`/`1` with `nv = 0`
and does not see all `k` agents (`sweep_run`, by induction over the run, one step in
`w_step_sweep`); at round `0` the minor sees all `k` agents. At the `(k+1)`-st sighting,
token periodicity (`KnowsKT5GTokens.tok_period`, windows at `f` and `f + 1`) gives
`D + 1 - f = n` (`tok_gap`).

| Source | Lean name | Status |
| --- | --- | --- |
| [Shibata2022Almost] §4.1 (`k+1` token sightings in one direction give `n`), minor's sweeps | `minor_tok_sound` | PROVED |
| helper: the `(k+1)`-st sighting is `n` steps after the first | `tok_gap` | PROVED |
| helper: the minor's sweep invariant over the run | `Sweep`, `sweep_run`, `w_step_sweep` | DEFINED / PROVED |
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GMinorTok

open MobilityMatters.Assemble.UniformDeployment
open MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GProtocol

/-- Counting lemma: the filtered count over `range (m + 1)` is the count over `range m`
plus one exactly when `p m` holds. This is the induction step of `cnt_add`. -/
theorem cnt_succ (p : ℕ → Prop) [DecidablePred p] (m : ℕ) :
    ((Finset.range (m + 1)).filter p).card =
      ((Finset.range m).filter p).card + if p m then 1 else 0 := by
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

/-- Splitting a filtered range count: the count over `range (a + m)` is the count over
`range a` plus the count of the shifted predicate `d ↦ p (a + d)` over `range m`. Used through
`tcnt_add` in `tok_gap`, with `a` the offset `f` (or `f + 1`) of the first token sighting. -/
theorem cnt_add (p : ℕ → Prop) [DecidablePred p] (a : ℕ) : ∀ m : ℕ,
    ((Finset.range (a + m)).filter p).card =
      ((Finset.range a).filter p).card + ((Finset.range m).filter fun d => p (a + d)).card
  | 0 => by simp
  | m + 1 => by
    rw [show a + (m + 1) = (a + m) + 1 by omega, cnt_succ, cnt_succ, cnt_add p a m]
    omega

/-- A filtered range count is monotone in the length of the range: enlarging `range a` to
`range b` (`a ≤ b`) cannot lose counted values. -/
theorem cnt_mono (p : ℕ → Prop) [DecidablePred p] {a b : ℕ} (h : a ≤ b) :
    ((Finset.range a).filter p).card ≤ ((Finset.range b).filter p).card :=
  Finset.card_le_card fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨by omega, hx.2⟩

/-- `cnt_add` for the token predicate `d ↦ ∃ j, home j = y + σ * d` of the one-direction walk
that starts at `y` in direction `σ`: the token sightings among the first `a` steps plus those among
the next `m` steps give all sightings over `range (a + m)`. -/
theorem tcnt_add {n k : ℕ} (home : Fin k → ZMod n) (y σ : ZMod n) (a m : ℕ) :
    ((Finset.range (a + m)).filter fun d => ∃ j, home j = y + σ * ((d : ℕ) : ZMod n)).card =
      ((Finset.range a).filter fun d => ∃ j, home j = y + σ * ((d : ℕ) : ZMod n)).card +
      ((Finset.range m).filter fun d => ∃ j, home j = y + σ * ((a + d : ℕ) : ZMod n)).card :=
  cnt_add _ a m

/-- The `(k+1)`-st token sighting of a one-direction walk lies `n` steps after the first. -/
theorem tok_gap {n k : ℕ} [NeZero n] (home : Fin k → ZMod n) (hh : Function.Injective home)
    (y σ : ZMod n) (hσ : σ = 1 ∨ σ = -1) (D f : ℕ)
    (hc : ((Finset.range (D + 1)).filter fun d => ∃ j, home j = y + σ * ((d : ℕ) : ZMod n)).card = k)
    (htok : ∃ j, home j = y + σ * ((D + 1 : ℕ) : ZMod n))
    (hf0 : ((Finset.range f).filter fun d => ∃ j, home j = y + σ * ((d : ℕ) : ZMod n)).card = 0)
    (hff : ∃ j, home j = y + σ * ((f : ℕ) : ZMod n)) (hfD : f ≤ D) : D + 1 - f = n := by
  have w1 := KnowsKT5GTokens.tok_period home hh y σ hσ f
  have w2 := KnowsKT5GTokens.tok_period home hh y σ hσ (f + 1)
  have a1 := tcnt_add home y σ f n
  have a2 := tcnt_add home y σ (f + 1) n
  have s1 := cnt_succ (fun d => ∃ j, home j = y + σ * ((d : ℕ) : ZMod n)) f
  have s2 := cnt_succ (fun d => ∃ j, home j = y + σ * ((d : ℕ) : ZMod n)) (D + 1)
  simp only [hff, htok, ite_true] at s1 s2
  rcases lt_trichotomy (D + 1) (f + n) with h | h | h
  · have := cnt_mono (fun d => ∃ j, home j = y + σ * ((d : ℕ) : ZMod n))
      (show D + 1 + 1 ≤ f + n by omega)
    omega
  · omega
  · have := cnt_mono (fun d => ∃ j, home j = y + σ * ((d : ℕ) : ZMod n))
      (show f + 1 + n ≤ D + 1 by omega)
    omega

/-- One sweep move from `p`: `σ = 1` clockwise, `σ = -1` counter-clockwise. -/
theorem mv {n : ℕ} (hn : 2 ≤ n) (e : Option (ZMod n)) (p σ : ZMod n) (m : Move)
    (hm : (σ = 1 ∧ m = .cw) ∨ (σ = -1 ∧ m = .ccw)) :
    moveResult .undirected e p m =
      p + σ * (if decide (m ≠ .stay ∧ moveResult .undirected e p m = p) = true then 0 else 1) := by
  have : Fact (1 < n) := ⟨by omega⟩
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [moveResult] <;> split_ifs <;> simp_all [sub_eq_add_neg]

/-- The minor's sweep invariant: the walk starts at node `y` in direction `σ` (`σ = ∓1` in mode
`0`/`1`), the position is `p = y + σ * (D + [not blocked])`, the token count `c` is the number of
token sightings at `y + σ * d` for `d ≤ D`, and once `c ≥ 1` the field `f ≤ D` is the offset of the
first sighting (the count over `range f` is `0` and there is an agent at `y + σ * f`). -/
def Sweep {n k : ℕ} (home : Fin k → ZMod n) (s : PSt) (p : ZMod n) (b : Bool) : Prop :=
  ∃ y σ : ZMod n, (σ = 1 ∨ σ = -1) ∧ (s.mode = 0 → σ = -1) ∧ (s.mode = 1 → σ = 1) ∧
    p = y + σ * ((s.D : ZMod n) + (if b = true then 0 else 1)) ∧
    s.c = ((Finset.range (s.D + 1)).filter fun d => ∃ j, home j = y + σ * ((d : ℕ) : ZMod n)).card ∧
    (1 ≤ s.c → s.f ≤ s.D ∧ (∃ j, home j = y + σ * ((s.f : ℕ) : ZMod n)) ∧
      ((Finset.range s.f).filter fun d => ∃ j, home j = y + σ * ((d : ℕ) : ZMod n)).card = 0)

/-- The `Sweep` invariant holds from a fresh sweep record: `D = 0`, the count `c` says whether the
start node `p` holds an agent, and `f = 0`. The direction `σ` is the one the mode dictates (`-1` in
mode `0`, `1` in mode `1`), and `p' = p + σ * (if b' then 0 else 1)` is the position after the
step. Used for the first move of a sweep in `w_step_sweep`. -/
theorem sweep_start {n k : ℕ} (home : Fin k → ZMod n) (p σ p' : ZMod n) (b' : Bool)
    (hσ : σ = 1 ∨ σ = -1) (hp' : p' = p + σ * (if b' = true then 0 else 1)) (s' : PSt)
    (hD : s'.D = 0) (hc : s'.c = if decide (∃ j, home j = p) = true then 1 else 0) (hf : s'.f = 0)
    (hm0 : s'.mode = 0 → σ = -1) (hm1 : s'.mode = 1 → σ = 1) : Sweep home s' p' b' := by
  refine ⟨p, σ, hσ, hm0, hm1, ?_, ?_, ?_⟩
  · rw [hp', hD]; simp
  · rw [hc, hD, cnt_succ]; simp
  · intro h1
    rw [hf, hD]
    rw [hc] at h1
    refine ⟨le_refl 0, ?_, by simp⟩
    split_ifs at h1 with h
    · simpa using h
    · omega

/-- The retry after a refused clockwise move (mode `1`): the incoming invariant has the blocked bit
`true` (`hS`), the record fields `D`, `c`, `f` and the mode are unchanged, and the invariant keeps
the start node `y` and the direction `σ = 1`, with the new position `p' = p + 1 * (if b' then 0
else 1)`. The outcome `b'` of the new clockwise attempt is open (in `w_step_sweep` it is the
blocked bit of the new move, which can be `true` or `false`). -/
theorem sweep_blocked {n k : ℕ} (home : Fin k → ZMod n) (s s' : PSt) (p p' : ZMod n) (b' : Bool)
    (hS : Sweep home s p true) (hm : s.mode = 1) (hp' : p' = p + 1 * (if b' = true then 0 else 1))
    (hD : s'.D = s.D) (hc : s'.c = s.c) (hf : s'.f = s.f) (hmo : s'.mode = s.mode) :
    Sweep home s' p' b' := by
  obtain ⟨y, σ, hσ, h0, h1, hp, hcc, hff⟩ := hS
  have hσ1 := h1 hm
  subst hσ1
  refine ⟨y, 1, hσ, by omega, fun _ => rfl, ?_, ?_, ?_⟩
  · rw [hp', hp, hD]; simp only [ite_true]; ring
  · rw [hc, hD]; exact hcc
  · rw [hc, hf, hD]; exact hff

/-- One successful move of a sweep: the direction is the one of the mode (`σ0 = -1` in mode `0`,
`σ0 = 1` in mode `1`), `D` grows by one, the token count `c` grows by one exactly when the node left
holds an agent, and `f` is set to that new offset `D + 1` when it is the first sighting (`c = 0`).
The start node `y` and the direction are kept. -/
theorem sweep_move {n k : ℕ} (home : Fin k → ZMod n) (s s' : PSt) (p p' σ0 : ZMod n) (b' : Bool)
    (hS : Sweep home s p false) (hm : (s.mode = 0 ∧ σ0 = -1) ∨ (s.mode = 1 ∧ σ0 = 1))
    (hp' : p' = p + σ0 * (if b' = true then 0 else 1))
    (hD : s'.D = s.D + 1)
    (hc : s'.c = if decide (∃ j, home j = p) = true then s.c + 1 else s.c)
    (hf : s'.f = if decide (∃ j, home j = p) = true ∧ s.c = 0 then s.D + 1 else s.f)
    (hmo : s'.mode = s.mode) : Sweep home s' p' b' := by
  obtain ⟨y, σ, hσ, h0, h1, hp, hcc, hff⟩ := hS
  have hσ0 : σ = σ0 := by
    rcases hm with ⟨a, b⟩ | ⟨a, b⟩
    · rw [h0 a, b]
    · rw [h1 a, b]
  subst hσ0
  simp only [Bool.false_eq_true, ite_false] at hp
  have hpG : (∃ j, home j = p) ↔ ∃ j, home j = y + σ * ((s.D + 1 : ℕ) : ZMod n) := by
    rw [hp]; push_cast; exact Iff.rfl
  refine ⟨y, σ, hσ, fun h => h0 (hmo ▸ h), fun h => h1 (hmo ▸ h), ?_, ?_, ?_⟩
  · rw [hp', hp, hD]; push_cast; ring
  · rw [hc, hD, cnt_succ, ← hcc]
    by_cases hG : ∃ j, home j = y + σ * ((s.D + 1 : ℕ) : ZMod n)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true (hpG.2 hG))), ite_eq_left_of_eq_true _ _ (eq_true hG)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hG (hpG.1 (of_decide_eq_true h)))), ite_eq_right_of_eq_false _ _ (eq_false hG), add_zero]
  · intro hc1
    rw [hf, hD]
    by_cases hG : ∃ j, home j = y + σ * ((s.D + 1 : ℕ) : ZMod n)
    · have ht : decide (∃ j, home j = p) = true := decide_eq_true (hpG.2 hG)
      by_cases hc0 : s.c = 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨ht, hc0⟩)]
        refine ⟨le_refl _, hG, ?_⟩
        rw [← hcc, hc0]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hc0 h.2))]
        obtain ⟨a, b, c⟩ := hff (by omega)
        exact ⟨by omega, b, c⟩
    · have ht : ¬ decide (∃ j, home j = p) = true := fun h => hG (hpG.1 (of_decide_eq_true h))
      have hc' : 1 ≤ s.c := by
        rw [hc, ite_eq_right_of_eq_false _ _ (eq_false ht)] at hc1; exact hc1
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => ht h.1))]
      obtain ⟨a, b, c⟩ := hff hc'
      exact ⟨by omega, b, c⟩

/-- A nonzero ring-size field `nv` of the minor is preserved by the minor's step `wStep`. -/
theorem w_nv_ne {k : ℕ} {s : PSt} {v : View} (h : s.nv ≠ 0) : (wStep k s v).1.nv ≠ 0 := by
  unfold wStep
  dsimp only [tokStart, tokMove]
  split
  · exact h
  · split <;> (try split_ifs) <;> simp_all

/-- The minor's step `wStep` never changes the rank field `rk`. -/
theorem w_rk {k : ℕ} (s : PSt) (v : View) : (wStep k s v).1.rk = s.rk := by
  unfold wStep
  dsimp only [tokStart, tokMove]
  split
  · rfl
  · split <;> (try split_ifs) <;> rfl

set_option maxHeartbeats 1000000 in
/-- A major's step `mStep` never changes the rank field `rk`, for a record in mode `≤ 4`. -/
theorem m_rk {k : ℕ} (s : PSt) (v : View) (hmo : s.mode ≤ 4) : (mStep k s v).1.rk = s.rk := by
  obtain hm | hm | hm | hm | hm :
      s.mode = 0 ∨ s.mode = 1 ∨ s.mode = 2 ∨ s.mode = 3 ∨ s.mode = 4 := by omega
  all_goals
    unfold mStep
    simp (config := {zeta := false}) only [hm]
    dsimp only [tokStart, tokMove, tellStart, tellStep]
  all_goals (try split_ifs)
  all_goals rfl

/-- The decoded step `pStepS` preserves the rank `rk` whenever the mode is `≤ 4`: it is the minor's
step `wStep` (`w_rk`) or the major's `mStep` (`m_rk`). `sweep_run` uses it backwards: from the new
rank `0` it infers that the old record had rank `0`. -/
theorem pStepS_rk {k : ℕ} (s : PSt) (v : View) (hmo : s.mode ≤ 4) :
    (pStepS k s v).1.rk = s.rk := by
  unfold pStepS
  split_ifs
  · exact w_rk s v
  · exact m_rk s v hmo


/-- One round of a run keeps the `Sweep` invariant. Hypotheses: the old record has mode `≤ 4`
(`hmo`); the NEW record `(wStep k s v).1` has mode `≤ 1` (`h1`) and `nv = 0` (`h2`); the token
bit at the node is `v.token` (`hvt`) and the blocked bit is `v.blocked = b` (`hvb`); `IH` gives the
old invariant when the old record has mode `≤ 1`, `nv = 0` and the view does not show all `k`
agents (the case where the view shows all `k` agents contradicts `h1`). Depending on the mode and
the bit, the record starts a sweep (`sweep_start`, the mode-`0`-blocked and mode-`2` branches, which
do not use `IH`), retries a refused clockwise move (`sweep_blocked`) or moves one step in the sweep
direction (`sweep_move`); the last two use the invariant from `IH`. -/
theorem w_step_sweep {n k : ℕ} (hn : 2 ≤ n) (home : Fin k → ZMod n) (e : Option (ZMod n))
    (s : PSt) (p : ZMod n) (b : Bool) (v : View) (hvt : v.token = decide (∃ j, home j = p))
    (hvb : v.blocked = b) (hmo : s.mode ≤ 4)
    (IH : s.mode ≤ 1 → s.nv = 0 → v.agents ≠ k → Sweep home s p b)
    (h1 : (wStep k s v).1.mode ≤ 1) (h2 : (wStep k s v).1.nv = 0) :
    Sweep home (wStep k s v).1 (moveResult .undirected e p (wStep k s v).2)
      (decide ((wStep k s v).2 ≠ .stay ∧ moveResult .undirected e p (wStep k s v).2 = p)) := by
  have hnv : s.nv = 0 := by
    by_contra h
    exact w_nv_ne h h2
  obtain hm | hm | hm | hm | hm :
      s.mode = 0 ∨ s.mode = 1 ∨ s.mode = 2 ∨ s.mode = 3 ∨ s.mode = 4 := by omega
  · by_cases hA : v.agents = k
    · exfalso
      revert h1
      simp [wStep, hnv, hm, hA]
    by_cases hb : v.blocked = true
    · have hw : wStep k s v = ({ tokStart v.token { s with t := s.t + 1 } with mode := 1 }, .cw) := by
        simp [wStep, hnv, hm, hA, hb]
      rw [hw]
      exact sweep_start home p 1 _ _ (Or.inl rfl) (mv hn e p 1 .cw (Or.inl ⟨rfl, rfl⟩)) _ rfl
        (by rw [← hvt]; rfl) rfl (fun h => by simp at h) (fun _ => rfl)
    · have hw : wStep k s v = (tokMove k v.token { s with t := s.t + 1 }, .ccw) := by
        simp [wStep, hnv, hm, hA, hb]
      rw [hw]
      have hS := IH (by omega) hnv hA
      have hbf : b = false := by rw [← hvb]; simpa using hb
      subst hbf
      exact sweep_move home s _ p _ (-1) _ hS (Or.inl ⟨hm, rfl⟩)
        (mv hn e p (-1) .ccw (Or.inr ⟨rfl, rfl⟩)) rfl (by rw [← hvt]; rfl) (by rw [← hvt]; rfl) rfl
  · by_cases hA : v.agents = k
    · exfalso
      revert h1
      simp [wStep, hnv, hm, hA]
    by_cases hb : v.blocked = true
    · have hw : wStep k s v = ({ s with t := s.t + 1 }, .cw) := by
        simp [wStep, hnv, hm, hA, hb]
      rw [hw]
      have hS := IH (by omega) hnv hA
      have hbt : b = true := by rw [← hvb]; exact hb
      subst hbt
      exact sweep_blocked home s _ p _ _ hS hm (mv hn e p 1 .cw (Or.inl ⟨rfl, rfl⟩)) rfl rfl rfl rfl
    · have hw : wStep k s v = (tokMove k v.token { s with t := s.t + 1 }, .cw) := by
        simp [wStep, hnv, hm, hA, hb]
      rw [hw]
      have hS := IH (by omega) hnv hA
      have hbf : b = false := by rw [← hvb]; simpa using hb
      subst hbf
      exact sweep_move home s _ p _ 1 _ hS (Or.inr ⟨hm, rfl⟩)
        (mv hn e p 1 .cw (Or.inl ⟨rfl, rfl⟩)) rfl (by rw [← hvt]; rfl) (by rw [← hvt]; rfl) rfl
  · by_cases hA : 2 ≤ v.agents ∧ v.agents < k
    · exfalso
      revert h1
      simp [wStep, hnv, hm, hA]
    · have hw : wStep k s v = ({ tokStart v.token { s with t := s.t + 1 } with mode := 0 }, .ccw) := by
        simp only [wStep, hnv, hm, hA, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
      rw [hw]
      exact sweep_start home p (-1) _ _ (Or.inr rfl) (mv hn e p (-1) .ccw (Or.inr ⟨rfl, rfl⟩)) _ rfl
        (by rw [← hvt]; rfl) rfl (fun _ => rfl) (fun h => by simp at h)
  · exfalso
    revert h1
    simp only [wStep, hnv, hm, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
    split_ifs <;> simp
  · exfalso
    revert h1
    simp [wStep, hnv, hm]

/-- At round `0` the minor sees all `k` agents: the run starts gathered on `x` (`IsRun.1`), so
`viewOf` reports `agents = k`. This is the base case of `sweep_run`. -/
theorem agents0 {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n} {rk mm : Fin k → ℕ}
    {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hR : IsRun n k home x rk mm bl e c) (i : Fin k) : (viewOf home (c 0) i).agents = k := by
  rw [hR.1]; simp [viewOf]

/-- The record, the position and the blocked bit at round `t + 1` of a run, read off the step rule
`c (t + 1) = c t .nextN` (`IsRun.2`): the state is `pStep` of the view at `t`, the position is
`moveResult` of the chosen move, and the blocked bit says that the agent chose a move and stayed. -/
theorem step_facts {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n} {rk mm : Fin k → ℕ}
    {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hR : IsRun n k home x rk mm bl e c) (t : ℕ) (i : Fin k) :
    (c (t + 1)).st i = (pStep k ((c t).st i) (viewOf home (c t) i)).1 ∧
    (c (t + 1)).pos i = moveResult .undirected (e t) ((c t).pos i)
      (pStep k ((c t).st i) (viewOf home (c t) i)).2 ∧
    (c (t + 1)).blocked i = decide ((pStep k ((c t).st i) (viewOf home (c t) i)).2 ≠ .stay ∧
      moveResult .undirected (e t) ((c t).pos i) (pStep k ((c t).st i) (viewOf home (c t) i)).2 =
        (c t).pos i) := by
  rw [hR.2 t]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Conf.nextN, pK, Bool.not_false, Bool.and_self, ↓reduceIte]
  exact decide_eq_decide.2 Iff.rfl

/-- The move chosen from an encoded record, `pStep k s.enc v`, is the move of the decoded step
`pStepS k s v` (by `dec_enc`). Used to rewrite the position and the blocked bit of a run in terms of
the record. -/
theorem pStep_snd (k : ℕ) (s : PSt) (v : View) : (pStep k s.enc v).2 = (pStepS k s v).2 := by
  simp only [pStep, dec_enc]

/-- The `Sweep` invariant holds at every round in which the minor (rank `0`) is in mode `≤ 1`, has
`nv = 0` and does not see all `k` agents. Induction over the run: the base case is `agents0` (a
rank-`0` agent at round `0` does see all `k` agents), and the step is `w_step_sweep`, after
rewriting the run's records with `step_facts`, `pStep_snd` and the rank preservation `pStepS_rk`. -/
theorem sweep_run {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n} {rk mm : Fin k → ℕ}
    {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hS : StartOk n k home rk) (hR : IsRun n k home x rk mm bl e c) (i : Fin k) :
    ∀ t, (PSt.dec ((c t).st i)).rk = 0 → (PSt.dec ((c t).st i)).mode ≤ 1 →
      (PSt.dec ((c t).st i)).nv = 0 → (viewOf home (c t) i).agents ≠ k →
      Sweep home (PSt.dec ((c t).st i)) ((c t).pos i) ((c t).blocked i)
  | 0 => fun _ _ _ ha => absurd (agents0 hR i) ha
  | t + 1 => by
    intro hr hm hnv _
    obtain ⟨s, hs, hinv⟩ := run_inv hS hR t i
    obtain ⟨hst, hpos, hbl⟩ := step_facts hR t i
    rw [hs, pStep_enc] at hst
    rw [hs, pStep_snd] at hpos hbl
    have hd' : PSt.dec ((c (t + 1)).st i) = (pStepS k s (viewOf home (c t) i)).1 := by
      rw [hst, dec_enc]
    rw [hd'] at hr hm hnv ⊢
    have hrk : s.rk = 0 := by rw [pStepS_rk s _ hinv.2.2.1] at hr; exact hr
    have hw : pStepS k s (viewOf home (c t) i) = wStep k s (viewOf home (c t) i) := by
      simp only [pStepS, hrk, ↓reduceIte]
    rw [hw] at hm hnv hpos hbl ⊢
    rw [hpos, hbl]
    have IH := sweep_run hS hR i t
    have hd : PSt.dec ((c t).st i) = s := by rw [hs, dec_enc]
    rw [hd] at IH
    exact w_step_sweep (by have := hS.1; omega) home (e t) s ((c t).pos i) ((c t).blocked i) _
      rfl rfl hinv.2.2.1 (IH hrk) hm hnv

/-- **The minor's sweeps**: a successful move of a sweep (mode `0` counter-clockwise or mode `1`
clockwise, not blocked, no meeting) sets `nv` to `0` or to `n`. -/
theorem minor_tok_sound {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c) (t : ℕ) (i : Fin k)
    (hr : (PSt.dec ((c t).st i)).rk = 0) (hm : (PSt.dec ((c t).st i)).mode ≤ 1) (hnv : (PSt.dec ((c t).st i)).nv = 0)
    (ha : (viewOf home (c t) i).agents ≠ k) (hb : (viewOf home (c t) i).blocked = false) :
    (tokMove k (viewOf home (c t) i).token (PSt.dec ((c t).st i))).nv = 0 ∨ (tokMove k (viewOf home (c t) i).token (PSt.dec ((c t).st i))).nv = n := by
  have hS' := sweep_run hs hc i t hr hm hnv ha
  obtain ⟨s, hst, hinv⟩ := run_inv hs hc t i
  have hd : PSt.dec ((c t).st i) = s := by rw [hst, dec_enc]
  rw [hd] at hS' hnv ⊢
  obtain ⟨y, σ, hσ, -, -, hp, hcc, hff⟩ := hS'
  have hb' : (c t).blocked i = false := hb
  rw [hb'] at hp
  simp only [Bool.false_eq_true, ite_false] at hp
  show (if s.nv = 0 ∧ (viewOf home (c t) i).token = true ∧ s.c + 1 = k + 1 then s.D + 1 - s.f
      else s.nv) = 0 ∨ (if s.nv = 0 ∧ (viewOf home (c t) i).token = true ∧ s.c + 1 = k + 1 then
      s.D + 1 - s.f else s.nv) = n
  split_ifs with h
  · right
    obtain ⟨-, htok, hck⟩ := h
    have : NeZero n := ⟨by have := hs.1; omega⟩
    have hck' : s.c = k := by omega
    obtain ⟨hfD, hf1, hf0⟩ := hff (by have := hs.2.1; omega)
    refine tok_gap home hs.2.2.2.1 y σ hσ s.D s.f (hcc.symm.trans hck') ?_ hf0 hf1 hfD
    have h' : ∃ j, home j = (c t).pos i := of_decide_eq_true htok
    rw [hp] at h'
    push_cast
    exact h'
  · left
    exact hnv

end MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GMinorTok
