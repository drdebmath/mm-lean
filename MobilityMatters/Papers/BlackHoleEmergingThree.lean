module

public import MobilityMatters.Papers.BlackHoleEmerging

@[expose] public section

/-!
# Three synchronous agents locate an eventually-emerging black hole [Bonnet2026Searching]

The model is the one of `BlackHoleEmerging` (synchronous rounds, `mates`, the black hole
appearing at `u` at the time `t₀`, explicit termination `SSolved`).  The agents know `n` and the
orientation (port `0` is clockwise, `x ↦ x + 1`); they never change a whiteboard.

## The protocol (Algorithm A3 of the paper, §3.3; the paper gives no pseudo-code)

After the round `0` (the agent `0` moves clockwise), the time is cut into phases of `n - 1`
rounds; the phase `k` starts at `tau n k = 1 + k (n - 1)`, its base node is `-k`, and the role of
the agent `i` is `(i + k) mod 3`:
* the **traveler** starts at `base + 1` and moves clockwise `n - 2` times, reaching `base - 1`;
* the **waiter** moves once counterclockwise, to `base - 1`, and waits;
* the **next traveler** waits at `base`.
At the last round of the phase (the meeting, `cc n k`) the traveler and the waiter check that
they are together (`mates` not empty).  The roles then rotate (traveler → waiter → next
traveler → traveler), and the configuration is the same, one node counterclockwise.
* A traveler that misses the waiter stops, reporting the next node clockwise.
* A waiter that misses the traveler moves clockwise to the next traveler and becomes the
  follower of a cautious walk (Procedure 1 of the paper); the next traveler, which should be
  alone at the start of the next phase, sees it and becomes the leader.

## The proof

`onPlan`: up to the first detection, the execution follows the plan, and an agent is alive iff
it has not been on `u` since `t₀` (`alive`).  `solve`: let `t₁ = tau k + j` be the first time an
agent of the plan is on `u` after `t₀`, and `d` the offset of `u` from the base of the phase `k`.
* `d = 0`, `j = 0`: the waiter and the next traveler die at the base; the traveler detects it at
  the meeting of the phase `k` (`tdet`).
* `d = 0`, `j ≥ 1`: only the next traveler dies; the waiter of the phase `k + 1` detects it.
* `1 ≤ d ≤ n - 2`: only the traveler dies, on its tour; the waiter detects it (`wdet`), and the
  cautious walk (`walk_all`) starting at the base finds the black hole.
* `d = n - 1`: the waiter dies, then the traveler arrives there; the traveler of the phase
  `k + 1` detects it.
These are the four cases of the proof of Theorem 4 of the paper.  The formal proof also checks
what the paper leaves implicit: every agent that survives terminates with the right output (the
agents other than the reporter are dead), a detection implies that the black hole has appeared
(so the cautious walk is safe), the warning reaches the next traveler before it leaves, and no
other meeting gives a false alarm.

## Results

* `three_agents_solve_emerging`: three agents solve the problem on the oriented ring of every
  `n ≥ 3` nodes, home base `0` (`three_agents_solve_emerging_home`: any home base); a black hole
  appearing at the home base at the time `0` is located as well.
* `three_agents_solve_emerging_time`: the black hole is located by the time `t₀ + 8 n + 10`
  (the first death within two phases of `t₀`, a detection within the next phase, a cautious
  walk of at most `3 n + 4` rounds).
* `threeProtocol_board`: the protocol never changes a whiteboard.

The same protocol works for `n ∈ {3, 4}`: when `n` is known, the pre-processing Algorithm A0 of
the paper (stated for `n ≥ 5`) is not needed.
-/

namespace MobilityMatters.Papers.BlackHoleEmergingThree

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Papers.BlackHoleSyncModel MobilityMatters.Papers.BlackHoleEmerging

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ## The protocol -/

/-- The state of an agent: `nrm i t` (the agent `i` at the time `t`, no black hole detected),
`ldr m` / `fol m` (leader / follower of the cautious walk, `m` rounds after its start). -/
inductive St where
  | nrm (i t : ℕ)
  | ldr (m : ℕ)
  | fol (m : ℕ)

/-- The code of a state. -/
def enc : St → ℕ
  | .nrm i t => 3 * Nat.pair i t
  | .ldr m => 3 * m + 1
  | .fol m => 3 * m + 2

/-- The state of a code. -/
def dec (s : ℕ) : St :=
  if s % 3 = 0 then .nrm (Nat.unpair (s / 3)).1 (Nat.unpair (s / 3)).2
  else if s % 3 = 1 then .ldr (s / 3) else .fol (s / 3)

@[simp] lemma dec_enc (s : St) : dec (enc s) = s := by
  cases s with
  | nrm i t =>
    have h1 : 3 * Nat.pair i t % 3 = 0 := by omega
    have h2 : 3 * Nat.pair i t / 3 = Nat.pair i t := by omega
    simp [enc, dec, h1, h2, Nat.unpair_pair]
  | ldr m =>
    have h1 : (3 * m + 1) % 3 = 1 := by omega
    have h2 : (3 * m + 1) / 3 = m := by omega
    simp [enc, dec, h1, h2]
  | fol m =>
    have h1 : (3 * m + 2) % 3 = 2 := by omega
    have h2 : (3 * m + 2) / 3 = m := by omega
    simp [enc, dec, h1, h2]

/-- One round of an agent in the state `s`; `e` tells whether no other active agent is at its
node.  Port `0` is clockwise (`x ↦ x + 1`).

Normal mode (`nrm i t`), with phases of `n - 1` rounds from the time `1`: in the phase `k`, the
role of the agent `i` is `(i + k) mod 3` (`0` traveler, `1` waiter, `2` next traveler); at the
round `j` of the phase the traveler moves clockwise (`j < n - 2`) and at `j = n - 2` checks that
the waiter is with it (else it stops: the black hole is the next node clockwise); the waiter
moves counterclockwise at `j = 0` and at `j = n - 2` checks that the traveler is with it (else it
moves clockwise to warn the next traveler, as follower of a cautious walk); a traveler that is
not alone at `j = 0` has been warned, and leads the cautious walk. -/
def step (n : ℕ) : St → Bool → St × Action 2
  | .nrm i t, e =>
    if t = 0 then (.nrm i 1, if i = 0 then .go 0 else .wait)
    else
      if (i + (t - 1) / (n - 1)) % 3 = 0 then
        if (t - 1) % (n - 1) = 0 ∧ e = false then (.ldr 1, .go 0)
        else if (t - 1) % (n - 1) = n - 2 then (.nrm i (t + 1), if e then .stop [0] else .wait)
        else (.nrm i (t + 1), .go 0)
      else if (i + (t - 1) / (n - 1)) % 3 = 1 then
        if (t - 1) % (n - 1) = 0 then (.nrm i (t + 1), .go 1)
        else if (t - 1) % (n - 1) = n - 2 ∧ e = true then (.fol 0, .go 0)
        else (.nrm i (t + 1), .wait)
      else (.nrm i (t + 1), .wait)
  | .ldr m, _ => (.ldr (m + 1), if m % 3 = 1 then .go 1 else .go 0)
  | .fol m, e =>
    if m % 3 = 2 then (if e then (.fol m, .stop [0]) else (.fol (m + 1), .go 0))
    else (.fol (m + 1), .wait)

/-- **The protocol** for the ring of `n` nodes (Algorithm A3 of [Bonnet2026Searching]): the
states are coded by natural numbers, and the whiteboards are never changed. -/
def threeProtocol (n : ℕ) : SProtocol ℕ ℕ 2 where
  init := fun i => enc (.nrm i 0)
  board0 := 0
  act := fun s v =>
    (enc (step n (dec s) v.mates.isEmpty).1, v.board, (step n (dec s) v.mates.isEmpty).2)

/-- The protocol never changes a whiteboard. -/
theorem threeProtocol_board : ∀ n s v, ((threeProtocol n).act s v).2.1 = v.board :=
  fun _ _ _ => rfl

lemma step_ldr (n m : ℕ) (e : Bool) :
    step n (.ldr m) e = (.ldr (m + 1), if m % 3 = 1 then .go 1 else .go 0) := rfl

lemma step_fol_wait (n m : ℕ) (e : Bool) (hm : m % 3 ≠ 2) :
    step n (.fol m) e = (.fol (m + 1), .wait) := by simp [step, hm]

/-! ## The plan: the nodes of the agents when no black hole is detected -/

section Plan

variable (n : ℕ)

/-- The start of the phase `k`. -/
def tau (k : ℕ) : ℕ := 1 + k * (n - 1)
/-- The phase of the time `t ≥ 1`. -/
def ph (t : ℕ) : ℕ := (t - 1) / (n - 1)
/-- The round of the time `t ≥ 1` within its phase. -/
def lj (t : ℕ) : ℕ := (t - 1) % (n - 1)
/-- The role of the agent `i` in the phase `k`: `0` traveler, `1` waiter, `2` next traveler. -/
def role (i k : ℕ) : ℕ := (i + k) % 3
/-- The base node of the phase `k` (where the waiter and the next traveler start). -/
def bse (k : ℕ) : ZMod n := -(k : ZMod n)
/-- The offset from the base node, for the role `r` at the round `j` of a phase. -/
def off (r j : ℕ) : ℕ := if r = 0 then j + 1 else if r = 1 then (if j = 0 then 0 else n - 1) else 0
/-- The planned node of the agent `i` at the time `t` (relative to the home base). -/
def plan (i t : ℕ) : ZMod n :=
  if t = 0 then 0 else bse n (ph n t) + ((off n (role i (ph n t)) (lj n t) : ℕ) : ZMod n)

/-- The node reached by an action. -/
def dest (x : ZMod n) : Action 2 → ZMod n
  | .go p => if p.val = 0 then x + 1 else x - 1
  | _ => x

/-- The status after an action (ignoring the black hole). -/
def stat : Action 2 → SStatus 2
  | .stop o => .done o
  | _ => .here

variable {n}

lemma ph_lj (k j : ℕ) (hj : j < n - 1) :
    ph n (tau n k + j) = k ∧ lj n (tau n k + j) = j := by
  have e : tau n k + j - 1 = j + (n - 1) * k := by simp only [tau]; rw [Nat.mul_comm]; omega
  simp only [ph, lj, e]
  refine ⟨?_, ?_⟩
  · rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

lemma decomp (hn : 3 ≤ n) (t : ℕ) (ht : 1 ≤ t) :
    t = tau n (ph n t) + lj n t ∧ lj n t < n - 1 := by
  have h := Nat.div_add_mod (t - 1) (n - 1)
  refine ⟨?_, Nat.mod_lt _ (by omega)⟩
  simp only [tau, ph, lj]
  rw [Nat.mul_comm]; omega

lemma tau_succ (k : ℕ) : tau n (k + 1) = tau n k + (n - 1) := by
  simp only [tau, Nat.add_mul, Nat.one_mul]; omega

lemma tau_pos (k : ℕ) : 1 ≤ tau n k := by simp [tau]

lemma tau_mono {k k' : ℕ} (h : k < k') : tau n k + (n - 1) ≤ tau n k' := by
  have : (k + 1) * (n - 1) ≤ k' * (n - 1) := Nat.mul_le_mul_right _ h
  simp only [tau, Nat.add_mul, Nat.one_mul] at this ⊢; omega

lemma le_tau (hn : 3 ≤ n) (k : ℕ) : k ≤ tau n k := by
  have : k * 1 ≤ k * (n - 1) := Nat.mul_le_mul_left _ (by omega)
  simp only [tau]; omega

lemma plan_zero (i : ℕ) : plan n i 0 = 0 := by simp [plan]

lemma plan_phase (_hn : 3 ≤ n) (i k j : ℕ) (hj : j < n - 1) :
    plan n i (tau n k + j) = bse n k + ((off n (role i k) j : ℕ) : ZMod n) := by
  obtain ⟨h1, h2⟩ := ph_lj k j hj
  have : tau n k + j ≠ 0 := by have := tau_pos (n := n) k; omega
  simp only [plan, this, ↓reduceIte, h1, h2]

lemma cast_pred (hn : 3 ≤ n) : (((n - 1 : ℕ)) : ZMod n) = -1 := by
  rw [Nat.cast_sub (by omega), ZMod.natCast_self]; simp

lemma cast_pred2 (hn : 3 ≤ n) : (((n - 2 : ℕ)) : ZMod n) + 1 = -1 := by
  rw [Nat.cast_sub (by omega), ZMod.natCast_self]; push_cast; ring

lemma cast_inj (x y : ℕ) (hx : x < n) (hy : y < n) : ((x : ℕ) : ZMod n) = (y : ZMod n) ↔ x = y := by
  rw [ZMod.natCast_eq_natCast_iff']
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

lemma off_lt (hn : 3 ≤ n) (r j : ℕ) (hj : j < n - 1) : off n r j < n := by
  simp only [off]; split_ifs <;> omega

lemma bse_succ (k : ℕ) : bse n (k + 1) = bse n k - 1 := by
  simp only [bse]; push_cast; ring

lemma role_succ (i k : ℕ) : role (i) (k + 1) = (role i k + 1) % 3 := by
  simp only [role]; omega

/-- The planned move of an agent that does not detect anything. -/
lemma step_normal (hn : 3 ≤ n) (i t : ℕ) (hi : i < 3) (e : Bool)
    (h0 : 1 ≤ t → role i (ph n t) = 0 → lj n t = 0 → e = true)
    (h1 : 1 ≤ t → lj n t = n - 2 → role i (ph n t) ≤ 1 → e = false) :
    (step n (.nrm i t) e).1 = .nrm i (t + 1) ∧
      dest n (plan n i t) (step n (.nrm i t) e).2 = plan n i (t + 1) ∧
      stat (step n (.nrm i t) e).2 = .here := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hp1 : plan n i 1 = ((off n (role i 0) 0 : ℕ) : ZMod n) := by
      have := plan_phase hn i 0 0 (by omega)
      simp only [tau, Nat.zero_mul, Nat.add_zero, bse, Nat.cast_zero, neg_zero, zero_add] at this
      exact this
    simp only [step, ↓reduceIte, true_and, plan_zero, hp1]
    have hr : role i 0 = i := by simp only [role]; omega
    rw [hr]
    by_cases hi0 : i = 0
    · subst hi0; simp [dest, stat, off]
    · simp [dest, stat, off, hi0]
  obtain ⟨hdt, hjl⟩ := decomp hn t ht
  set k := ph n t with hk
  set j := lj n t with hj
  have hph : (t - 1) / (n - 1) = k := rfl
  have hlj : (t - 1) % (n - 1) = j := rfl
  have ht0 : t ≠ 0 := by omega
  have hpt : plan n i t = bse n k + ((off n (role i k) j : ℕ) : ZMod n) := by
    rw [hdt]; exact plan_phase hn i k j hjl
  have hr : role i k < 3 := Nat.mod_lt _ (by norm_num)
  have hri : (i + k) % 3 = role i k := rfl
  by_cases hend : j = n - 2
  · have hnext : plan n i (t + 1) = bse n k - 1 + ((off n ((role i k + 1) % 3) 0 : ℕ) : ZMod n) := by
      have : t + 1 = tau n (k + 1) + 0 := by rw [tau_succ]; omega
      rw [this, plan_phase hn i (k + 1) 0 (by omega), bse_succ, role_succ]
    have hoff : off n 0 j = n - 1 := by simp only [off, ↓reduceIte]; omega
    have hoff1 : off n 1 j = n - 1 := by simp only [off]; simp; omega
    have he := h1 ht hend
    rw [hnext, hpt]
    have hr3 : role i k = 0 ∨ role i k = 1 ∨ role i k = 2 := by omega
    rcases hr3 with h | h | h
    · have he' := he (by omega)
      simp only [step, ht0, ↓reduceIte, hph, hlj, hri, h, hend, he', true_and, hoff]
      simp only [show ¬ (n - 2 = 0) by omega, false_and, ↓reduceIte, Bool.false_eq_true]
      simp [dest, stat, off, cast_pred2 hn]; ring
    · have he' := he (by omega)
      simp only [step, ht0, ↓reduceIte, hph, hlj, hri, h, hend, he', hoff1, one_ne_zero]
      simp only [show ¬ (n - 2 = 0) by omega, ↓reduceIte, Bool.false_eq_true, and_false]
      simp [dest, stat, off, cast_pred hn, show n - 2 ≠ 0 by omega]; ring
    · simp only [step, ht0, ↓reduceIte, hph, hlj, hri, h, OfNat.ofNat_ne_zero, true_and]
      simp only [show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
      simp [dest, stat, off]
  · have hnext : plan n i (t + 1) = bse n k + ((off n (role i k) (j + 1) : ℕ) : ZMod n) := by
      have : t + 1 = tau n k + (j + 1) := by omega
      rw [this, plan_phase hn i k (j + 1) (by omega)]
    rw [hnext, hpt]
    have hr3 : role i k = 0 ∨ role i k = 1 ∨ role i k = 2 := by omega
    rcases hr3 with h | h | h
    · have hc : ¬ (j = 0 ∧ e = false) := by
        rintro ⟨hj0, he⟩
        have := h0 ht h hj0
        rw [this] at he; cases he
      simp only [step, ht0, ↓reduceIte, hph, hlj, hri, h, hc, hend, true_and]
      simp [dest, stat, off]; ring
    · by_cases hj0 : j = 0
      · simp only [step, ht0, ↓reduceIte, hph, hlj, hri, h, hj0, one_ne_zero, true_and]
        simp only [dest, stat, off, ↓reduceIte, one_ne_zero, Nat.add_eq_zero_iff, and_false]
        refine ⟨?_, trivial⟩
        rw [cast_pred hn]; simp; ring
      · simp only [step, ht0, ↓reduceIte, hph, hlj, hri, h, hj0, hend, one_ne_zero, false_and,
          true_and]
        simp [dest, stat, off, hj0]
    · simp only [step, ht0, ↓reduceIte, hph, hlj, hri, h, OfNat.ofNat_ne_zero, true_and]
      simp only [show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
      simp [dest, stat, off]

end Plan

/-! ## The execution -/

section Run

variable {n : ℕ} (hn : 3 ≤ n) (h u : ZMod n) (t₀ : ℕ)

/-- The ring. -/
abbrev NN (n : ℕ) (hn : 3 ≤ n) : Net (ZMod n) 2 := net (ring n hn 2 le_rfl)

/-- The execution with the black hole appearing at `u` at the time `t₀`, home base `h`. -/
abbrev X : ℕ → SConfig (ZMod n) ℕ ℕ 2 3 := erun (NN n hn) u t₀ h (threeProtocol n)

/-- No other active agent is at the node of `i`. -/
def mE (c : SConfig (ZMod n) ℕ ℕ 2 3) (i : Fin 3) : Bool := ((mateIds c i).map c.state).isEmpty

lemma mE_iff (c : SConfig (ZMod n) ℕ ℕ 2 3) (i : Fin 3) :
    mE c i = true ↔ ∀ j, j ≠ i → c.status j = .here → c.pos j ≠ c.pos i := by
  simp only [mE, List.isEmpty_iff, List.map_eq_nil_iff, mateIds, List.filter_eq_nil_iff,
    List.mem_finRange, true_implies, decide_eq_true_eq, not_and]

lemma X_succ (t : ℕ) :
    X hn h u t₀ (t + 1) = eround (NN n hn) (hole u t₀ (t + 1)) (threeProtocol n) (X hn h u t₀ t) :=
  rfl

lemma dest_add (x y : ZMod n) (a : Action 2) : dest n (x + y) a = x + dest n y a := by
  cases a with
  | go p => simp only [dest]; split_ifs <;> ring
  | wait => rfl
  | stop o => rfl

lemma afterN_ring (x : ZMod n) (e : Option (Fin 2)) (a : Action 2) :
    (afterN (NN n hn) x e a).1 = dest n x a ∧ (afterN (NN n hn) x e a).2.2 = stat a := by
  cases a with
  | go p =>
    simp only [afterN, NN, net, ring, dest, stat]
    have := p.isLt
    simp only [this, ↓reduceIte, and_true]
  | wait => simp [afterN, dest, stat]
  | stop o => simp [afterN, dest, stat]

/-- One round of an active agent. -/
lemma agent_step (t : ℕ) (i : Fin 3) (hi : (X hn h u t₀ t).status i = .here) (st : St)
    (hs : (X hn h u t₀ t).state i = enc st) :
    (X hn h u t₀ (t + 1)).state i = enc (step n st (mE (X hn h u t₀ t) i)).1 ∧
    (X hn h u t₀ (t + 1)).pos i = dest n ((X hn h u t₀ t).pos i) (step n st (mE (X hn h u t₀ t) i)).2 ∧
    (X hn h u t₀ (t + 1)).status i =
      if t₀ ≤ t + 1 ∧ dest n ((X hn h u t₀ t).pos i) (step n st (mE (X hn h u t₀ t) i)).2 = u
      then .dead else stat (step n st (mE (X hn h u t₀ t) i)).2 := by
  have hres : res (NN n hn) (threeProtocol n) (X hn h u t₀ t) i =
      (enc (step n st (mE (X hn h u t₀ t) i)).1, (sview (NN n hn) (X hn h u t₀ t) i).board,
        (step n st (mE (X hn h u t₀ t) i)).2) := by
    simp only [res, threeProtocol, hs, dec_enc, sview, mE]
  obtain ⟨a1, a2⟩ := afterN_ring hn ((X hn h u t₀ t).pos i) ((X hn h u t₀ t).entry i)
    (step n st (mE (X hn h u t₀ t) i)).2
  have hpm : pmove (NN n hn) (threeProtocol n) (X hn h u t₀ t) i =
      afterN (NN n hn) ((X hn h u t₀ t).pos i) ((X hn h u t₀ t).entry i)
        (step n st (mE (X hn h u t₀ t) i)).2 := by
    simp only [pmove, hi, ↓reduceIte, hres]
  rw [X_succ]
  refine ⟨?_, ?_, ?_⟩
  · simp only [eround, hi, ↓reduceIte, hres]
  · show (pmove (NN n hn) (threeProtocol n) (X hn h u t₀ t) i).1 = _
    rw [hpm, a1]
  · rw [eround_here _ _ _ _ i hi, hpm, a1, a2]
    simp only [hole]
    by_cases ht : t₀ ≤ t + 1
    · simp only [ht, ↓reduceIte, Option.some.injEq, true_and]
      by_cases hd : dest n ((X hn h u t₀ t).pos i) (step n st (mE (X hn h u t₀ t) i)).2 = u
      · simp [hd]
      · simp [hd, Ne.symm hd]
    · simp [ht]

lemma X_dead (t : ℕ) (i : Fin 3) (hd : (X hn h u t₀ t).status i = .dead) :
    (X hn h u t₀ (t + 1)).status i = .dead := eround_dead _ _ _ _ i hd

lemma X_dead_le {t t' : ℕ} (htt : t ≤ t') (i : Fin 3) (hd : (X hn h u t₀ t).status i = .dead) :
    (X hn h u t₀ t').status i = .dead := brun_dead_stable _ _ _ h htt i hd

/-! ### The normal regime -/

/-- The agent `i` is alive at `t` in the normal regime: it has not been on `u` since `t₀`. -/
def alive (i t : ℕ) : Prop := ∀ s, max t₀ 1 ≤ s → s ≤ t → h + plan n i s ≠ u

/-- The agent with the role `r` in the phase `k`. -/
def ag (r k : ℕ) : Fin 3 := ⟨(r + 3 - k % 3) % 3, Nat.mod_lt _ (by norm_num)⟩

lemma role_ag (r k : ℕ) (hr : r < 3) : role (ag r k).val k = r := by
  simp only [ag, role]; omega

lemma ag_role (i : Fin 3) (k : ℕ) : ag (role i.val k) k = i := by
  apply Fin.ext; simp only [ag, role]; have := i.isLt; omega

lemma ag_val (r k : ℕ) : (ag r k).val = (r + 3 - k % 3) % 3 := rfl

/-- A detection at the time `t`: the traveler and the waiter meet there, and exactly one of
them is alive. -/
def Det (t : ℕ) : Prop :=
  1 ≤ t ∧ lj n t = n - 2 ∧
    (alive h u t₀ (ag 0 (ph n t)).val t ↔ ¬ alive h u t₀ (ag 1 (ph n t)).val t)

/-- The configuration at `t` follows the plan. -/
def OnPlan (t : ℕ) : Prop :=
  ∀ i : Fin 3, ((X hn h u t₀ t).status i = .here ↔ alive h u t₀ i.val t) ∧
    ((X hn h u t₀ t).status i = .here ∨ (X hn h u t₀ t).status i = .dead) ∧
    ((X hn h u t₀ t).status i = .here →
      (X hn h u t₀ t).pos i = h + plan n i.val t ∧ (X hn h u t₀ t).state i = enc (.nrm i.val t))

lemma alive_mono {i t t' : ℕ} (htt : t ≤ t') (ha : alive h u t₀ i t') : alive h u t₀ i t :=
  fun s h1 h2 => ha s h1 (le_trans h2 htt)

lemma alive_succ (i t : ℕ) :
    alive h u t₀ i (t + 1) ↔ alive h u t₀ i t ∧ ¬ (t₀ ≤ t + 1 ∧ h + plan n i (t + 1) = u) := by
  constructor
  · intro ha
    refine ⟨alive_mono h u t₀ (Nat.le_succ t) ha, fun ⟨h1, h2⟩ => ha (t + 1) (by omega) le_rfl h2⟩
  · rintro ⟨ha, hb⟩ s h1 h2
    rcases Nat.lt_or_ge s (t + 1) with h3 | h3
    · exact ha s h1 (by omega)
    · have : s = t + 1 := by omega
      subst this
      exact fun h4 => hb ⟨by omega, h4⟩

lemma onPlan_zero : OnPlan hn h u t₀ 0 := by
  intro i
  refine ⟨⟨fun _ s h1 h2 => by omega, fun _ => rfl⟩, Or.inl rfl, fun _ => ⟨?_, rfl⟩⟩
  simp [X, erun, brun, BlackHoleSyncModel.init, plan_zero]

lemma off_eq_zero_or (r j : ℕ) : off n r j = 0 ∨ off n r j = n - 1 ∨ r = 0 := by
  simp only [off]; split_ifs <;> omega

lemma onPlan_succ (t : ℕ) (hP : OnPlan hn h u t₀ t) (hD : ¬ Det h u t₀ t) :
    OnPlan hn h u t₀ (t + 1) := by
  intro i
  obtain ⟨hA, hHD, hpos⟩ := hP i
  rcases hHD with hi | hi
  · obtain ⟨hp, hs⟩ := hpos hi
    have hal := hA.1 hi
    have hstep := step_normal hn i.val t i.isLt (mE (X hn h u t₀ t) i) ?_ ?_
    · obtain ⟨s1, s2, s3⟩ := hstep
      obtain ⟨a1, a2, a3⟩ := agent_step hn h u t₀ t i hi _ hs
      rw [hp, dest_add, s2] at a2 a3
      rw [s3] at a3
      rw [s1] at a1
      have hiff := alive_succ h u t₀ i.val t
      refine ⟨?_, ?_, fun _ => ⟨a2, a1⟩⟩
      · by_cases hc : t₀ ≤ t + 1 ∧ h + plan n (↑i) (t + 1) = u
        · rw [a3, ite_eq_left_of_eq_true _ _ (eq_true hc), hiff]
          constructor
          · intro h'; cases h'
          · rintro ⟨-, h'⟩; exact absurd hc h'
        · rw [a3, ite_eq_right_of_eq_false _ _ (eq_false hc), hiff]; exact ⟨fun _ => ⟨hal, hc⟩, fun _ => rfl⟩
      · rw [a3]; split_ifs <;> simp
    · -- a traveler at the start of a phase is alone
      intro ht hr hj
      rw [mE_iff]
      intro j hji hjh
      obtain ⟨hpj, -⟩ := (hP j).2.2 hjh
      rw [hpj, hp]
      obtain ⟨hdt, hjl⟩ := decomp hn t ht
      rw [hdt, plan_phase hn _ _ _ hjl, plan_phase hn _ _ _ hjl, hj]
      intro heq
      have hrj : role j.val (ph n t) ≠ 0 := by
        intro h'
        apply hji
        rw [← ag_role j (ph n t), ← ag_role i (ph n t), h', hr]
      have h1 : off n (role j.val (ph n t)) 0 = 0 := by simp [off, hrj]
      have h2 : off n (role i.val (ph n t)) 0 = 1 := by simp [off, hr]
      rw [h1, h2] at heq
      have := (cast_inj (n := n) 0 1 (by omega) (by omega)).1 (add_left_cancel (add_left_cancel heq))
      omega
    · -- at a meeting, the partner is alive
      intro ht hj hr
      have hpart : ∃ j : Fin 3, j ≠ i ∧ role j.val (ph n t) ≤ 1 ∧ alive h u t₀ j.val t := by
        have hri : role i.val (ph n t) < 3 := Nat.mod_lt _ (by norm_num)
        have hD' : ¬ (alive h u t₀ (ag 0 (ph n t)).val t ↔ ¬ alive h u t₀ (ag 1 (ph n t)).val t) :=
          fun hh => hD ⟨ht, hj, hh⟩
        rcases Nat.lt_or_ge (role i.val (ph n t)) 1 with h0 | h0
        · have hi0 : ag 0 (ph n t) = i := by rw [← ag_role i (ph n t)]; congr 1; omega
          refine ⟨ag 1 (ph n t), ?_, by rw [role_ag _ _ (by norm_num)], ?_⟩
          · intro h'; have h1 := role_ag 1 (ph n t) (by norm_num); rw [h'] at h1; omega
          · by_contra hc; apply hD'; rw [hi0]; exact ⟨fun _ => hc, fun _ => hal⟩
        · have hi1 : ag 1 (ph n t) = i := by rw [← ag_role i (ph n t)]; congr 1; omega
          refine ⟨ag 0 (ph n t), ?_, by rw [role_ag _ _ (by norm_num)]; omega, ?_⟩
          · intro h'; have h1 := role_ag 0 (ph n t) (by norm_num); rw [h'] at h1; omega
          · by_contra hc; apply hD'; rw [hi1]; exact ⟨fun h2 => absurd h2 hc, fun h2 => absurd hal h2⟩
      obtain ⟨j, hji, hrj, hja⟩ := hpart
      have hjh : (X hn h u t₀ t).status j = .here := ((hP j).1).2 hja
      obtain ⟨hpj, -⟩ := (hP j).2.2 hjh
      rcases hm : mE (X hn h u t₀ t) i with _ | _
      · rfl
      · exfalso
        rw [mE_iff] at hm
        apply hm j hji hjh
        rw [hpj, hp]
        obtain ⟨hdt, hjl⟩ := decomp hn t ht
        rw [hdt, plan_phase hn _ _ _ hjl, plan_phase hn _ _ _ hjl, hj]
        have e1 : ∀ r, r ≤ 1 → off n r (n - 2) = n - 1 := by
          intro r hr; simp only [off]; split_ifs <;> omega
        rw [e1 _ hrj, e1 _ hr]
  · refine ⟨?_, Or.inr (X_dead hn h u t₀ t i hi), fun h' => by rw [X_dead hn h u t₀ t i hi] at h'; cases h'⟩
    rw [X_dead hn h u t₀ t i hi]
    simp only [reduceCtorEq, false_iff]
    intro ha
    have := hA.2 (alive_mono h u t₀ (Nat.le_succ t) ha)
    rw [hi] at this; cases this

/-- **The normal regime**: up to the first detection, the execution follows the plan. -/
lemma onPlan (t : ℕ) (hD : ∀ s < t, ¬ Det h u t₀ s) : OnPlan hn h u t₀ t := by
  induction t with
  | zero => exact onPlan_zero hn h u t₀
  | succ t ih =>
    exact onPlan_succ hn h u t₀ t (ih fun s hs => hD s (by omega)) (hD t (by omega))

end Run

/-! ## Detections -/

section Detect

variable {n : ℕ} (hn : 3 ≤ n) (h u : ZMod n) (t₀ : ℕ)

/-- The time of the meeting of the phase `m`. -/
def cc (n m : ℕ) : ℕ := tau n m + (n - 2)

include hn in
lemma ph_cc (m : ℕ) : ph n (cc n m) = m ∧ lj n (cc n m) = n - 2 := ph_lj m (n - 2) (by omega)

lemma cc_ne (m : ℕ) : cc n m ≠ 0 := by have := tau_pos (n := n) m; simp only [cc]; omega

lemma follow_zero (x : ZMod n) : follow (NN n hn) x [0] = some (x + 1) := by
  simp [follow, NN, net, ring]

lemma mE_false (c : SConfig (ZMod n) ℕ ℕ 2 3) (i j : Fin 3) (hji : j ≠ i)
    (hj : c.status j = .here) (hp : c.pos j = c.pos i) : mE c i = false := by
  rcases hm : mE c i with _ | _
  · rfl
  · exact absurd hp ((mE_iff c i).1 hm j hji hj)

lemma mE_true (c : SConfig (ZMod n) ℕ ℕ 2 3) (i : Fin 3)
    (hj : ∀ j, j ≠ i → c.status j = .here → c.pos j ≠ c.pos i) : mE c i = true :=
  (mE_iff c i).2 hj

lemma fin3_cases {a f g : Fin 3} (haf : a ≠ f) (hag : a ≠ g) (hfg : f ≠ g) (j : Fin 3) :
    j = a ∨ j = f ∨ j = g := by
  have h1 : a.val ≠ f.val := fun h => haf (Fin.ext h)
  have h2 : a.val ≠ g.val := fun h => hag (Fin.ext h)
  have h3 : f.val ≠ g.val := fun h => hfg (Fin.ext h)
  have := a.isLt; have := f.isLt; have := g.isLt; have := j.isLt
  by_cases ja : j.val = a.val
  · exact Or.inl (Fin.ext ja)
  by_cases jf : j.val = f.val
  · exact Or.inr (Or.inl (Fin.ext jf))
  · exact Or.inr (Or.inr (Fin.ext (by omega)))

lemma ag_ne (r r' k : ℕ) (hr : r < 3) (hr' : r' < 3) (h : r ≠ r') : ag r k ≠ ag r' k := by
  intro he
  have h1 := role_ag r k hr
  rw [he, role_ag r' k hr'] at h1
  exact h (h1.symm)

lemma ag_cases (k : ℕ) (j : Fin 3) : j = ag 0 k ∨ j = ag 1 k ∨ j = ag 2 k :=
  fin3_cases (ag_ne 0 1 k (by norm_num) (by norm_num) (by norm_num))
    (ag_ne 0 2 k (by norm_num) (by norm_num) (by norm_num))
    (ag_ne 1 2 k (by norm_num) (by norm_num) (by norm_num)) j

include hn in
lemma neg_one_ne : (-1 : ZMod n) ≠ 0 := by
  have : ((1 : ℕ) : ZMod n) ≠ 0 := zmod_natCast_ne_zero (by norm_num) (by omega)
  simpa using this

/-- The status of an agent of the plan, from `OnPlan`. -/
lemma onPlan_dead {t : ℕ} (hP : OnPlan hn h u t₀ t) (i : Fin 3) (hi : ¬ alive h u t₀ i.val t) :
    (X hn h u t₀ t).status i = .dead := by
  rcases (hP i).2.1 with h1 | h1
  · exact absurd ((hP i).1.1 h1) hi
  · exact h1

/-- **Detection by the traveler**: the waiter is missing, so the black hole is the next node
clockwise; the traveler stops, and it is the only survivor. -/
theorem tdet (m : ℕ) (hD : ∀ s < cc n m, ¬ Det h u t₀ s)
    (ha : alive h u t₀ (ag 0 m).val (cc n m)) (hw : ¬ alive h u t₀ (ag 1 m).val (cc n m))
    (hv : ¬ alive h u t₀ (ag 2 m).val (cc n m)) (hu : u = h + bse n m) :
    SSolved (NN n hn) u (X hn h u t₀ (cc n m + 1)) := by
  have hP := onPlan hn h u t₀ (cc n m) hD
  set a := ag 0 m
  obtain ⟨hph, hlj⟩ := ph_cc hn m
  have hah : (X hn h u t₀ (cc n m)).status a = .here := (hP a).1.2 ha
  obtain ⟨hpa, hsa⟩ := (hP a).2.2 hah
  have hdead : ∀ j, j ≠ a → (X hn h u t₀ (cc n m)).status j = .dead := by
    intro j hj
    rcases ag_cases m j with rfl | rfl | rfl
    · exact absurd rfl hj
    · exact onPlan_dead hn h u t₀ hP _ hw
    · exact onPlan_dead hn h u t₀ hP _ hv
  have hmE : mE (X hn h u t₀ (cc n m)) a = true :=
    mE_true _ _ fun j hj h1 => by rw [hdead j hj] at h1; cases h1
  have hpos : (X hn h u t₀ (cc n m)).pos a = u - 1 := by
    rw [hpa, hu]
    simp only [cc]
    rw [plan_phase hn _ _ _ (by omega), role_ag 0 m (by norm_num)]
    simp only [off, ↓reduceIte]
    rw [show n - 2 + 1 = n - 1 by omega, cast_pred hn]; ring
  have hstep : step n (.nrm a.val (cc n m)) true = (.nrm a.val (cc n m + 1), .stop [0]) := by
    have h1 : (a.val + (cc n m - 1) / (n - 1)) % 3 = 0 := by
      have := role_ag 0 m (by norm_num)
      show role a.val (ph n (cc n m)) = 0
      rw [hph]; exact this
    have h2 : (cc n m - 1) % (n - 1) = n - 2 := hlj
    simp only [step, cc_ne m, ↓reduceIte, h1, h2, show n - 2 ≠ 0 by omega, false_and,
      ↓reduceIte]
  obtain ⟨-, a2, a3⟩ := agent_step hn h u t₀ (cc n m) a hah _ hsa
  rw [hmE, hstep] at a2 a3
  simp only [dest, stat, hpos] at a2 a3
  have hne : ¬ (u - 1 = u) := by
    intro h'; apply neg_one_ne hn; linear_combination h'
  simp only [hne, and_false, ↓reduceIte] at a3
  refine ⟨⟨a, by rw [a3]; simp⟩, fun i hi => ?_⟩
  by_cases hia : i = a
  · subst hia
    refine ⟨[0], a3, ?_⟩
    rw [a2, follow_zero]; simp
  · exact absurd (X_dead hn h u t₀ _ i (hdead i hia)) hi

/-! ### The cautious walk -/

/-- The cautious walk, at the time `w + 3 m`: the leader `a` is at `x + m + 1` (or died there),
the follower `f` at `x + m`, the third agent `g` is dead, and `x + m` is not the black hole. -/
def WI (a f g : Fin 3) (x : ZMod n) (w m : ℕ) : Prop :=
  (X hn h u t₀ (w + 3 * m)).status g = .dead ∧
  (X hn h u t₀ (w + 3 * m)).status f = .here ∧
  (X hn h u t₀ (w + 3 * m)).pos f = x + ((m : ℕ) : ZMod n) ∧
  (X hn h u t₀ (w + 3 * m)).state f = enc (.fol (3 * m + 1)) ∧
  (((X hn h u t₀ (w + 3 * m)).status a = .here ∧
      (X hn h u t₀ (w + 3 * m)).pos a = x + ((m + 1 : ℕ) : ZMod n) ∧
      (X hn h u t₀ (w + 3 * m)).state a = enc (.ldr (3 * m + 1)) ∧
      x + ((m + 1 : ℕ) : ZMod n) ≠ u) ∨
    ((X hn h u t₀ (w + 3 * m)).status a = .dead ∧ x + ((m + 1 : ℕ) : ZMod n) = u)) ∧
  x + ((m : ℕ) : ZMod n) ≠ u

lemma stat_ite_here (t : ℕ) (y : ZMod n) (a : Action 2) (hy : y ≠ u) (ha : stat a = .here) :
    (if t₀ ≤ t ∧ y = u then (SStatus.dead : SStatus 2) else stat a) = .here := by
  simp [hy, ha]

lemma walk_step (a f g : Fin 3) (haf : a ≠ f) (_hag : a ≠ g) (_hfg : f ≠ g) (x : ZMod n)
    (w m : ℕ) (hw : t₀ ≤ w) (hI : WI hn h u t₀ a f g x w m)
    (hl : (X hn h u t₀ (w + 3 * m)).status a = .here) : WI hn h u t₀ a f g x w (m + 1) := by
  obtain ⟨hg, hf, hpf, hsf, hal, hxm⟩ := hI
  obtain ⟨-, hpa, hsa, hxa⟩ : (X hn h u t₀ (w + 3 * m)).status a = .here ∧
      (X hn h u t₀ (w + 3 * m)).pos a = x + ((m + 1 : ℕ) : ZMod n) ∧
      (X hn h u t₀ (w + 3 * m)).state a = enc (.ldr (3 * m + 1)) ∧
      x + ((m + 1 : ℕ) : ZMod n) ≠ u := by
    rcases hal with h1 | h1
    · exact h1
    · rw [h1.1] at hl; cases hl
  set T := w + 3 * m with hT
  have hm1 : (3 * m + 1) % 3 = 1 := by omega
  have hm2 : (3 * m + 2) % 3 = 2 := by omega
  have hm3 : (3 * m + 3) % 3 = 0 := by omega
  -- round `T`: the leader comes back, the follower waits
  obtain ⟨a1, a2, a3⟩ := agent_step hn h u t₀ T a hl _ hsa
  obtain ⟨f1, f2, f3⟩ := agent_step hn h u t₀ T f hf _ hsf
  rw [step_ldr] at a1 a2 a3
  rw [step_fol_wait n _ _ (by omega)] at f1 f2 f3
  simp only [hm1, ↓reduceIte, dest, stat, Fin.isValue] at a1 a2 a3 f1 f2 f3
  have hpa1 : x + ((m + 1 : ℕ) : ZMod n) - 1 = x + ((m : ℕ) : ZMod n) := by push_cast; ring
  simp only [hpa, Fin.val_one, one_ne_zero, ↓reduceIte, hpa1] at a2 a3
  rw [hpf] at f2 f3
  simp only [hxm, and_false, ↓reduceIte] at a3 f3
  have hg1 := X_dead hn h u t₀ T g hg
  -- round `T + 1`: the follower sees the leader, both move clockwise
  have hmE1 : mE (X hn h u t₀ (T + 1)) f = false :=
    mE_false _ f a haf a3 (by rw [a2, f2])
  obtain ⟨b1, b2, b3⟩ := agent_step hn h u t₀ (T + 1) a a3 _ a1
  obtain ⟨g1, g2, g3⟩ := agent_step hn h u t₀ (T + 1) f f3 _ f1
  rw [step_ldr] at b1 b2 b3
  rw [hmE1] at g1 g2 g3
  simp only [step, hm2, ↓reduceIte, Bool.false_eq_true, dest, stat, Fin.isValue,
    show (2 : ℕ) ≠ 1 by norm_num] at b1 b2 b3 g1 g2 g3
  have hpb : x + ((m : ℕ) : ZMod n) + 1 = x + ((m + 1 : ℕ) : ZMod n) := by push_cast; ring
  simp only [Fin.val_zero, ↓reduceIte, a2, f2, hpb] at b2 b3 g2 g3
  simp only [hxa, and_false, ↓reduceIte] at b3 g3
  have hg2 := X_dead hn h u t₀ _ g hg1
  -- round `T + 2`: the leader moves on, the follower waits
  obtain ⟨c1, c2, c3⟩ := agent_step hn h u t₀ (T + 1 + 1) a b3 _ b1
  obtain ⟨d1, d2, d3⟩ := agent_step hn h u t₀ (T + 1 + 1) f g3 _ g1
  rw [step_ldr] at c1 c2 c3
  rw [step_fol_wait n _ _ (by omega)] at d1 d2 d3
  simp only [show (3 * m + 2 + 1) % 3 ≠ 1 by omega, ↓reduceIte, dest, stat, Fin.isValue,
    Fin.val_zero] at c1 c2 c3 d1 d2 d3
  have hpc : x + ((m + 1 : ℕ) : ZMod n) + 1 = x + ((m + 1 + 1 : ℕ) : ZMod n) := by push_cast; ring
  simp only [b2, g2, hpc] at c2 c3 d2 d3
  simp only [hxa, and_false, ↓reduceIte] at d3
  have hg3 := X_dead hn h u t₀ _ g hg2
  have hT3 : w + 3 * (m + 1) = T + 1 + 1 + 1 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hT3]; exact hg3
  · rw [hT3]; exact d3
  · rw [hT3]; exact d2
  · rw [hT3, d1, show 3 * m + 1 + 1 + 1 + 1 = 3 * (m + 1) + 1 by ring]
  · rw [hT3]
    by_cases hu' : x + ((m + 1 + 1 : ℕ) : ZMod n) = u
    · right
      refine ⟨?_, hu'⟩
      rw [c3, ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, hu'⟩)]
    · left
      refine ⟨?_, c2, by rw [c1, show 3 * m + 1 + 1 + 1 + 1 = 3 * (m + 1) + 1 by ring], hu'⟩
      simp only [c3, hu', and_false, ↓reduceIte]
  · exact hxa

lemma walk_end (a f g : Fin 3) (haf : a ≠ f) (hag : a ≠ g) (hfg : f ≠ g) (x : ZMod n)
    (w m : ℕ) (hI : WI hn h u t₀ a f g x w m)
    (hd : (X hn h u t₀ (w + 3 * m)).status a = .dead) :
    SSolved (NN n hn) u (X hn h u t₀ (w + 3 * m + 2)) := by
  obtain ⟨hg, hf, hpf, hsf, hal, hxm⟩ := hI
  have hxa : x + ((m + 1 : ℕ) : ZMod n) = u := by
    rcases hal with h1 | h1
    · rw [h1.1] at hd; cases hd
    · exact h1.2
  set T := w + 3 * m with hT
  obtain ⟨f1, f2, f3⟩ := agent_step hn h u t₀ T f hf _ hsf
  rw [step_fol_wait n _ _ (by omega)] at f1 f2 f3
  simp only [dest, stat, hpf, hxm, and_false, ↓reduceIte] at f2 f3
  have ha1 := X_dead hn h u t₀ T a hd
  have hg1 := X_dead hn h u t₀ T g hg
  have hmE : mE (X hn h u t₀ (T + 1)) f = true := by
    refine mE_true _ _ fun j hj h1 => ?_
    rcases fin3_cases haf hag hfg j with rfl | rfl | rfl
    · rw [ha1] at h1; cases h1
    · exact absurd rfl hj
    · rw [hg1] at h1; cases h1
  obtain ⟨g1, g2, g3⟩ := agent_step hn h u t₀ (T + 1) f f3 _ f1
  rw [hmE] at g1 g2 g3
  simp only [step, show (3 * m + 1 + 1) % 3 = 2 by omega, ↓reduceIte, dest, stat, f2,
    hxm, and_false] at g2 g3
  have ha2 := X_dead hn h u t₀ _ a ha1
  have hg2 := X_dead hn h u t₀ _ g hg1
  rw [show T + 2 = T + 1 + 1 by omega]
  refine ⟨⟨f, by rw [g3]; simp⟩, fun i hi => ?_⟩
  rcases fin3_cases haf hag hfg i with rfl | rfl | rfl
  · exact absurd ha2 hi
  · refine ⟨[0], g3, ?_⟩
    rw [g2, follow_zero, ← hxa]; push_cast; ring_nf
  · exact absurd hg2 hi

/-- The cautious walk ends: the leader reaches the black hole within `n - 1` steps. -/
theorem walk_all_time (a f g : Fin 3) (haf : a ≠ f) (hag : a ≠ g) (hfg : f ≠ g) (x : ZMod n)
    (w : ℕ) (hw : t₀ ≤ w) (hI : WI hn h u t₀ a f g x w 0) :
    ∃ T, T ≤ w + 3 * n + 2 ∧ SSolved (NN n hn) u (X hn h u t₀ T) := by
  have : NeZero n := ⟨by omega⟩
  have key : ∀ d m, x + ((m + 1 + d : ℕ) : ZMod n) = u → WI hn h u t₀ a f g x w m →
      ∃ T, T ≤ w + 3 * (m + 1 + d) + 2 ∧ SSolved (NN n hn) u (X hn h u t₀ T) := by
    intro d
    induction d with
    | zero =>
      intro m hm hI
      refine ⟨_, by omega, walk_end hn h u t₀ a f g haf hag hfg x w m hI ?_⟩
      rcases hI.2.2.2.2.1 with h1 | h1
      · exact absurd hm h1.2.2.2
      · exact h1.1
    | succ d ih =>
      intro m hm hI
      by_cases hl : (X hn h u t₀ (w + 3 * m)).status a = .here
      · obtain ⟨T, hT, hs⟩ := ih (m + 1) (by rw [← hm]; congr 2; ring)
          (walk_step hn h u t₀ a f g haf hag hfg x w m hw hI hl)
        exact ⟨T, by omega, hs⟩
      · refine ⟨_, by omega, walk_end hn h u t₀ a f g haf hag hfg x w m hI ?_⟩
        rcases hI.2.2.2.2.1 with h1 | h1
        · exact absurd h1.1 hl
        · exact h1.1
  have hD : 1 ≤ (u - x).val := by
    rcases Nat.eq_zero_or_pos (u - x).val with h0 | h0
    · exfalso
      have : u - x = 0 := (ZMod.val_eq_zero _).1 h0
      apply hI.2.2.2.2.2
      simp only [Nat.cast_zero, add_zero]
      linear_combination -this
    · exact h0
  have hDn : (u - x).val < n := ZMod.val_lt _
  obtain ⟨T, hT, hs⟩ := key ((u - x).val - 1) 0 (by
    rw [show 0 + 1 + ((u - x).val - 1) = (u - x).val by omega, ZMod.natCast_zmod_val]; ring) hI
  exact ⟨T, by omega, hs⟩

/-- The cautious walk ends: the leader reaches the black hole within `n - 1` steps. -/
theorem walk_all (a f g : Fin 3) (haf : a ≠ f) (hag : a ≠ g) (hfg : f ≠ g) (x : ZMod n)
    (w : ℕ) (hw : t₀ ≤ w) (hI : WI hn h u t₀ a f g x w 0) :
    ∃ T, SSolved (NN n hn) u (X hn h u t₀ T) :=
  let ⟨T, _, hs⟩ := walk_all_time hn h u t₀ a f g haf hag hfg x w hw hI
  ⟨T, hs⟩

/-- **Detection by the waiter**: the traveler is missing; the waiter warns the next traveler,
and they locate the black hole by a cautious walk clockwise. -/
theorem wdet_time (m : ℕ) (hD : ∀ s < cc n m, ¬ Det h u t₀ s)
    (hw : alive h u t₀ (ag 1 m).val (cc n m)) (ht : ¬ alive h u t₀ (ag 0 m).val (cc n m))
    (hv : alive h u t₀ (ag 2 m).val (cc n m)) (ht0 : t₀ ≤ cc n m) (hu0 : u ≠ h + bse n m) :
    ∃ T, T ≤ cc n m + 3 * n + 4 ∧ SSolved (NN n hn) u (X hn h u t₀ T) := by
  have hP := onPlan hn h u t₀ (cc n m) hD
  set c := cc n m with hc
  set a := ag 0 m
  set wa := ag 1 m
  set v := ag 2 m
  have haw : a ≠ wa := ag_ne 0 1 m (by norm_num) (by norm_num) (by norm_num)
  have hav : a ≠ v := ag_ne 0 2 m (by norm_num) (by norm_num) (by norm_num)
  have hwv : wa ≠ v := ag_ne 1 2 m (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hph, hlj⟩ := ph_cc hn m
  have had := onPlan_dead hn h u t₀ hP a ht
  have hwh : (X hn h u t₀ c).status wa = .here := (hP wa).1.2 hw
  have hvh : (X hn h u t₀ c).status v = .here := (hP v).1.2 hv
  obtain ⟨hpw, hsw⟩ := (hP wa).2.2 hwh
  obtain ⟨hpv, hsv⟩ := (hP v).2.2 hvh
  set x := h + bse n m with hx
  have hpw' : (X hn h u t₀ c).pos wa = x - 1 := by
    rw [hpw, hc]; simp only [cc]
    rw [plan_phase hn _ _ _ (by omega), role_ag 1 m (by norm_num)]
    simp only [off, one_ne_zero, ↓reduceIte, show n - 2 ≠ 0 by omega, cast_pred hn]; ring
  have hpv' : (X hn h u t₀ c).pos v = x := by
    rw [hpv, hc]; simp only [cc]
    rw [plan_phase hn _ _ _ (by omega), role_ag 2 m (by norm_num)]
    simp only [off, OfNat.ofNat_ne_zero, ↓reduceIte, show (2 : ℕ) ≠ 1 by norm_num, Nat.cast_zero]
    ring
  have hx1 : x - 1 ≠ x := by intro h'; apply neg_one_ne hn; linear_combination h'
  have hmE : mE (X hn h u t₀ c) wa = true := by
    refine mE_true _ _ fun j hj h1 => ?_
    rcases fin3_cases haw hav hwv j with rfl | rfl | rfl
    · rw [had] at h1; cases h1
    · exact absurd rfl hj
    · rw [hpv', hpw']; exact Ne.symm hx1
  have hrw : (wa.val + (c - 1) / (n - 1)) % 3 = 1 := by
    show role wa.val (ph n c) = 1; rw [hph]; exact role_ag 1 m (by norm_num)
  have hrv : (v.val + (c - 1) / (n - 1)) % 3 = 2 := by
    show role v.val (ph n c) = 2; rw [hph]; exact role_ag 2 m (by norm_num)
  have hl : (c - 1) % (n - 1) = n - 2 := hlj
  have hsw1 : step n (.nrm wa.val c) true = (.fol 0, .go 0) := by
    simp only [step, cc_ne m, hc, ↓reduceIte] at hrw hl ⊢
    simp only [hrw, hl, one_ne_zero, ↓reduceIte, show n - 2 ≠ 0 by omega, and_self]
  have hsv1 : ∀ e, step n (.nrm v.val c) e = (.nrm v.val (c + 1), .wait) := by
    intro e
    simp only [step, cc_ne m, hc, ↓reduceIte] at hrv ⊢
    simp only [hrv, OfNat.ofNat_ne_zero, ↓reduceIte, show (2 : ℕ) ≠ 1 by norm_num]
  -- round `c`
  obtain ⟨w1, w2, w3⟩ := agent_step hn h u t₀ c wa hwh _ hsw
  obtain ⟨v1, v2, v3⟩ := agent_step hn h u t₀ c v hvh _ hsv
  rw [hmE, hsw1] at w1 w2 w3
  rw [hsv1] at v1 v2 v3
  simp only [dest, stat, Fin.val_zero, ↓reduceIte, hpw', hpv', sub_add_cancel] at w2 w3 v2 v3
  simp only [Ne.symm hu0, and_false, ↓reduceIte] at w3 v3
  have ha1 := X_dead hn h u t₀ c a had
  -- round `c + 1`
  have hmE1 : mE (X hn h u t₀ (c + 1)) v = false := mE_false _ v wa hwv w3 (by rw [w2, v2])
  have hc1 : c + 1 = tau n (m + 1) + 0 := by rw [tau_succ, hc]; simp only [cc]; omega
  obtain ⟨hph1, hlj1⟩ := ph_lj (n := n) (m + 1) 0 (by omega)
  rw [← hc1] at hph1 hlj1
  have hsv2 : step n (.nrm v.val (c + 1)) false = (.ldr 1, .go 0) := by
    have h1 : (v.val + (c + 1 - 1) / (n - 1)) % 3 = 0 := by
      show role v.val (ph n (c + 1)) = 0
      rw [hph1, role_succ, role_ag 2 m (by norm_num)]
    have h2 : (c + 1 - 1) % (n - 1) = 0 := hlj1
    simp only [step, Nat.add_one_ne_zero, ↓reduceIte, h1, h2, and_self]
  obtain ⟨y1, y2, y3⟩ := agent_step hn h u t₀ (c + 1) v v3 _ v1
  obtain ⟨z1, z2, z3⟩ := agent_step hn h u t₀ (c + 1) wa w3 _ w1
  rw [hmE1, hsv2] at y1 y2 y3
  rw [step_fol_wait n 0 _ (by norm_num)] at z1 z2 z3
  simp only [dest, stat, Fin.val_zero, ↓reduceIte, v2, w2] at y2 y3 z2 z3
  simp only [Ne.symm hu0, and_false, ↓reduceIte] at z3
  have ha2 := X_dead hn h u t₀ _ a ha1
  have hI : WI hn h u t₀ v wa a x (c + 1 + 1) 0 := by
    simp only [WI, Nat.mul_zero, Nat.add_zero, Nat.cast_zero, add_zero, zero_add, Nat.cast_one]
    refine ⟨ha2, z3, z2, z1, ?_, Ne.symm hu0⟩
    by_cases hu1 : x + 1 = u
    · right; refine ⟨?_, hu1⟩
      rw [y3]; simp only [hu1, and_true, show t₀ ≤ c + 1 + 1 by omega, ↓reduceIte]
    · left; refine ⟨?_, y2, y1, hu1⟩
      rw [y3]; simp only [hu1, and_false, ↓reduceIte]
  obtain ⟨T, hT, hs⟩ :=
    walk_all_time hn h u t₀ v wa a (Ne.symm hwv) (Ne.symm hav) (Ne.symm haw) x _ (by omega) hI
  exact ⟨T, by omega, hs⟩

/-- **Detection by the waiter** (without the time bound). -/
theorem wdet (m : ℕ) (hD : ∀ s < cc n m, ¬ Det h u t₀ s)
    (hw : alive h u t₀ (ag 1 m).val (cc n m)) (ht : ¬ alive h u t₀ (ag 0 m).val (cc n m))
    (hv : alive h u t₀ (ag 2 m).val (cc n m)) (ht0 : t₀ ≤ cc n m) (hu0 : u ≠ h + bse n m) :
    ∃ T, SSolved (NN n hn) u (X hn h u t₀ T) :=
  let ⟨T, _, hs⟩ := wdet_time hn h u t₀ m hD hw ht hv ht0 hu0
  ⟨T, hs⟩

end Detect

/-! ## The first death, and the case analysis -/

section Cases

variable {n : ℕ} (hn : 3 ≤ n) (h u : ZMod n) (t₀ : ℕ)

/-- The offset of the black hole from the base node of the phase `k`. -/
def dd (h u : ZMod n) (k : ℕ) : ℕ := (u - h - bse n k).val

include hn

lemma dd_lt (k : ℕ) : dd h u k < n := by
  have : NeZero n := ⟨by omega⟩
  exact ZMod.val_lt _

lemma u_eq (k : ℕ) : u = h + bse n k + ((dd h u k : ℕ) : ZMod n) := by
  have : NeZero n := ⟨by omega⟩
  simp only [dd, ZMod.natCast_zmod_val]; ring

lemma dd_succ (k : ℕ) :
    dd h u (k + 1) = if dd h u k = n - 1 then 0 else dd h u k + 1 := by
  have h1 := u_eq hn h u k
  have h2 := u_eq hn h u (k + 1)
  rw [bse_succ] at h2
  have h3 : ((dd h u (k + 1) : ℕ) : ZMod n) = ((dd h u k + 1 : ℕ) : ZMod n) := by
    push_cast; linear_combination h1 - h2
  have hl := dd_lt hn h u k
  split_ifs with hd
  · rw [hd, show n - 1 + 1 = n by omega, ZMod.natCast_self] at h3
    exact (cast_inj _ 0 (dd_lt hn h u _) (by omega)).1 (by simpa using h3)
  · exact (cast_inj _ _ (dd_lt hn h u _) (by omega)).1 h3

lemma hit_iff (i k j : ℕ) (hj : j < n - 1) :
    h + plan n i (tau n k + j) = u ↔ off n (role i k) j = dd h u k := by
  rw [plan_phase hn i k j hj]
  conv_lhs => rw [u_eq hn h u k]
  rw [← add_assoc]
  constructor
  · intro he
    exact (cast_inj _ _ (off_lt hn _ _ hj) (dd_lt hn h u k)).1 (add_left_cancel he)
  · intro he; rw [he]

omit hn in
lemma ag_succ (r k : ℕ) (hr : r < 3) : ag r (k + 1) = ag ((r + 2) % 3) k := by
  apply Fin.ext; simp only [ag_val]; omega

/-- The hypotheses on the first time `t₁ = tau k + j` an agent is on the black hole. -/
structure First (t₁ k j : ℕ) : Prop where
  hj : j < n - 1
  ht : t₁ = tau n k + j
  h0 : max t₀ 1 ≤ t₁
  hmin : ∀ s, max t₀ 1 ≤ s → s < t₁ → ∀ i : Fin 3, h + plan n i.val s ≠ u

variable {hn h u t₀}

lemma First.alive_before {t₁ k j : ℕ} (F : First (n := n) h u t₀ t₁ k j) (s : ℕ) (hs : s < t₁)
    (i : Fin 3) : alive h u t₀ i.val s :=
  fun s' h1 h2 => F.hmin s' h1 (by omega) i

lemma First.noDet_before {t₁ k j : ℕ} (F : First (n := n) h u t₀ t₁ k j) (s : ℕ) (hs : s < t₁) :
    ¬ Det h u t₀ s := by
  rintro ⟨-, -, hd⟩
  exact (hd.1 (F.alive_before (hn := hn) s hs _)) (F.alive_before (hn := hn) s hs _)

omit hn in
lemma not_alive {i s t : ℕ} (hs : max t₀ 1 ≤ s) (hst : s ≤ t) (hh : h + plan n i s = u) :
    ¬ alive h u t₀ i t := fun ha => ha s hs hst hh

lemma First.alive1 {t₁ k j : ℕ} (F : First (n := n) h u t₀ t₁ k j) (i : ℕ)
    (hA : ∀ j', j ≤ j' → j' ≤ n - 2 → off n (role i k) j' ≠ dd h u k) :
    alive h u t₀ i (cc n k) := by
  intro s hs1 hs2 hh
  rcases Nat.lt_or_ge s t₁ with h1 | h1
  · exact F.hmin s hs1 h1 ⟨i % 3, Nat.mod_lt _ (by norm_num)⟩ (by
      have : plan n (i % 3) s = plan n i s := by simp [plan, role]
      simp only [this]; exact hh)
  · have hs : s = tau n k + (s - tau n k) := by have := F.ht; omega
    rw [hs, hit_iff hn h u i k _ (by simp only [cc] at hs2; omega)] at hh
    exact hA _ (by have := F.ht; omega) (by simp only [cc] at hs2; omega) hh

lemma First.alive2 {t₁ k j : ℕ} (F : First (n := n) h u t₀ t₁ k j) (i : ℕ)
    (hA : ∀ j', j ≤ j' → j' ≤ n - 2 → off n (role i k) j' ≠ dd h u k)
    (hB : ∀ j', j' ≤ n - 2 → off n (role i (k + 1)) j' ≠ dd h u (k + 1)) :
    alive h u t₀ i (cc n (k + 1)) := by
  intro s hs1 hs2 hh
  have hts := tau_succ (n := n) k
  rcases Nat.lt_or_ge s t₁ with h1 | h1
  · exact F.hmin s hs1 h1 ⟨i % 3, Nat.mod_lt _ (by norm_num)⟩ (by
      have : plan n (i % 3) s = plan n i s := by simp [plan, role]
      simp only [this]; exact hh)
  · rcases Nat.lt_or_ge s (tau n (k + 1)) with h2 | h2
    · have hs : s = tau n k + (s - tau n k) := by have := F.ht; omega
      rw [hs, hit_iff hn h u i k _ (by omega)] at hh
      exact hA _ (by have := F.ht; omega) (by omega) hh
    · have hs : s = tau n (k + 1) + (s - tau n (k + 1)) := by omega
      rw [hs, hit_iff hn h u i (k + 1) _ (by simp only [cc] at hs2; omega)] at hh
      exact hB _ (by simp only [cc] at hs2; omega) hh

/-- Between the start of the phase `k` and the meeting of the phase `k + 1`, the only meeting is
the one of the phase `k`. -/
lemma meet_window (k s : ℕ) (h1 : tau n k ≤ s) (h2 : s < cc n (k + 1)) (hs : 1 ≤ s)
    (hl : lj n s = n - 2) : s = cc n k := by
  obtain ⟨hd, hlt⟩ := decomp hn s hs
  have hts := tau_succ (n := n) k
  simp only [cc] at h2 ⊢
  rcases Nat.lt_or_ge (ph n s) k with p1 | p1
  · have := tau_mono (n := n) p1; omega
  rcases Nat.lt_or_ge (k + 1) (ph n s) with p2 | p2
  · have := tau_mono (n := n) p2; omega
  rcases Nat.lt_or_ge k (ph n s) with p3 | p3
  · have : ph n s = k + 1 := by omega
    rw [this] at hd; omega
  · have : ph n s = k := by omega
    rw [this] at hd; omega

lemma First.noDet0 {t₁ k j : ℕ} (F : First (n := n) h u t₀ t₁ k j) (s : ℕ) (hs : s < cc n k) :
    ¬ Det h u t₀ s := by
  rcases Nat.lt_or_ge s t₁ with h1 | h1
  · exact F.noDet_before (hn := hn) s h1
  · rintro ⟨hs1, hl, -⟩
    have hts := tau_succ (n := n) k
    have := meet_window (hn := hn) k s (by have := F.ht; omega) (by simp only [cc] at hs ⊢; omega)
      hs1 hl
    omega

lemma First.noDet1 {t₁ k j : ℕ} (F : First (n := n) h u t₀ t₁ k j) (hc : ¬ Det h u t₀ (cc n k))
    (s : ℕ) (hs : s < cc n (k + 1)) : ¬ Det h u t₀ s := by
  rcases Nat.lt_or_ge s t₁ with h1 | h1
  · exact F.noDet_before (hn := hn) s h1
  · intro hD
    have := meet_window (hn := hn) k s (by have := F.ht; omega) hs hD.1 hD.2.1
    subst this; exact hc hD

lemma ne_of_dd (k : ℕ) (hd : dd h u k ≠ 0) : u ≠ h + bse n k := by
  intro he
  have h1 := u_eq hn h u k
  have : ((dd h u k : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by
    simp only [Nat.cast_zero]; linear_combination he - h1
  exact hd ((cast_inj _ _ (dd_lt hn h u k) (by omega)).1 this)

lemma eq_of_dd (k : ℕ) (hd : dd h u k = 0) : u = h + bse n k := by
  have h1 := u_eq hn h u k
  rw [hd, Nat.cast_zero, add_zero] at h1; exact h1

variable (hn h u t₀)

omit hn in
lemma bound_mono {P : ℕ → Prop} {B B' : ℕ} (hB : B ≤ B') (hP : ∃ T, T ≤ B ∧ P T) :
    ∃ T, T ≤ B' ∧ P T :=
  let ⟨T, hT, hs⟩ := hP
  ⟨T, le_trans hT hB, hs⟩

/-- **Every appearance of the black hole is located, within `8 n + 10` rounds of the
appearance**: the first death within two phases of `t₀`, a detection within the next phase, and
a cautious walk of at most `3 n + 4` rounds. -/
theorem solve_time : ∃ T, T ≤ t₀ + 8 * n + 10 ∧ SSolved (NN n hn) u (X hn h u t₀ T) := by
  have : NeZero n := ⟨by omega⟩
  -- the first time an agent of the plan is on the black hole
  have hex' : ∃ s, s ≤ max t₀ 1 + 2 * n ∧ max t₀ 1 ≤ s ∧ ∃ i : Fin 3, h + plan n i.val s = u := by
    obtain ⟨hd0, hl0⟩ := decomp hn (max t₀ 1) (by omega)
    set k := ph n (max t₀ 1) + 1
    have hk : tau n k = tau n (ph n (max t₀ 1)) + (n - 1) := tau_succ _
    by_cases hd : dd h u k = 0
    · refine ⟨tau n k + 0, by omega, by omega, ag 2 k, ?_⟩
      rw [hit_iff hn h u _ k 0 (by omega), role_ag 2 k (by norm_num), hd]; simp [off]
    · have := dd_lt hn h u k
      refine ⟨tau n k + (dd h u k - 1), by omega, by omega, ag 0 k, ?_⟩
      rw [hit_iff hn h u _ k _ (by omega), role_ag 0 k (by norm_num)]; simp only [off, ↓reduceIte]
      omega
  have hex : ∃ s, max t₀ 1 ≤ s ∧ ∃ i : Fin 3, h + plan n i.val s = u :=
    let ⟨s, _, hs⟩ := hex'; ⟨s, hs⟩
  classical
  set t₁ := Nat.find hex with ht₁
  have ht₁b : t₁ ≤ max t₀ 1 + 2 * n := by
    obtain ⟨s, hs, hs'⟩ := hex'
    exact le_trans (Nat.find_min' hex hs') hs
  obtain ⟨h0, i₁, hi₁⟩ : max t₀ 1 ≤ t₁ ∧ ∃ i : Fin 3, h + plan n i.val t₁ = u := Nat.find_spec hex
  have hmin : ∀ s, max t₀ 1 ≤ s → s < t₁ → ∀ i : Fin 3, h + plan n i.val s ≠ u :=
    fun s h1 h2 i hh => Nat.find_min hex h2 ⟨h1, i, hh⟩
  obtain ⟨hdt, hjl⟩ := decomp hn t₁ (by omega)
  set k := ph n t₁
  set j := lj n t₁
  have F : First (n := n) h u t₀ t₁ k j := ⟨hjl, hdt, h0, hmin⟩
  have hhit : off n (role i₁.val k) j = dd h u k := by
    rw [hdt, hit_iff hn h u _ k j hjl] at hi₁; exact hi₁
  have hr := role_ag 0 k (by norm_num)
  have hr1 := role_ag 1 k (by norm_num)
  have hr2 := role_ag 2 k (by norm_num)
  have hdl := dd_lt hn h u k
  have hds := dd_succ hn h u k
  have hcc : t₁ ≤ cc n k := by simp only [cc]; omega
  have hts := tau_succ (n := n) k
  have hcc1 : cc n k < cc n (k + 1) := by simp only [cc]; omega
  have hb0 : cc n k ≤ t₀ + 3 * n := by simp only [cc]; omega
  have hb1 : cc n (k + 1) ≤ t₀ + 5 * n := by simp only [cc]; omega
  have hroles : ∀ r, r < 3 → role (ag r (k + 1)).val k = (r + 2) % 3 := by
    intro r hr'; rw [ag_succ r k hr', role_ag _ _ (Nat.mod_lt _ (by norm_num))]
  have hrs : ∀ r, r < 3 → role (ag r (k + 1)).val (k + 1) = r := fun r hr' => role_ag r _ hr'
  have hoff0 : ∀ j', off n 0 j' = j' + 1 := fun j' => by simp [off]
  have hoff1 : ∀ j', off n 1 j' = 0 ∨ off n 1 j' = n - 1 := fun j' => by
    simp only [off, one_ne_zero, ↓reduceIte]; split_ifs <;> omega
  have hoff1' : ∀ j', 1 ≤ j' → off n 1 j' = n - 1 := fun j' hj' => by
    simp only [off, one_ne_zero, ↓reduceIte]; split_ifs <;> omega
  have hoff2 : ∀ j', off n 2 j' = 0 := fun j' => by simp [off]
  have hri : role i₁.val k < 3 := Nat.mod_lt _ (by norm_num)
  by_cases hd0 : dd h u k = 0
  · by_cases hj0 : j = 0
    · -- (a) the waiter and the next traveler die at the start of the phase `k`
      refine ⟨_, by omega, tdet hn h u t₀ k (F.noDet0 (hn := hn)) ?_ ?_ ?_ (eq_of_dd (hn := hn) k hd0)⟩
      · exact F.alive1 (hn := hn) _ fun j' _ _ => by rw [hr, hoff0]; omega
      · refine not_alive (s := t₁) h0 hcc ?_
        rw [hdt, hit_iff hn h u _ k j hjl, hr1, hj0, hd0]; simp [off]
      · refine not_alive (s := t₁) h0 hcc ?_
        rw [hdt, hit_iff hn h u _ k j hjl, hr2, hoff2, hd0]
    · -- (c0) the next traveler dies alone: the waiter of the phase `k + 1` detects it
      have hd1 : dd h u (k + 1) = 1 := by rw [hds, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hd0]
      have hA0 : alive h u t₀ (ag 1 (k + 1)).val (cc n (k + 1)) :=
        F.alive2 (hn := hn) _ (fun j' _ _ => by rw [hroles 1 (by norm_num)]; simp [hoff0]; omega)
          (fun j' _ => by rw [hrs 1 (by norm_num), hd1]; rcases hoff1 j' with e | e <;> omega)
      have hA2 : alive h u t₀ (ag 2 (k + 1)).val (cc n (k + 1)) :=
        F.alive2 (hn := hn) _ (fun j' hj' _ => by
            rw [hroles 2 (by norm_num), show (2 + 2) % 3 = 1 by norm_num, hoff1' j' (by omega)]
            omega)
          (fun j' _ => by rw [hrs 2 (by norm_num), hd1, hoff2]; omega)
      have hc : ¬ Det h u t₀ (cc n k) := by
        rintro ⟨-, -, hD⟩
        rw [(ph_cc hn k).1] at hD
        have e1 : ag 0 k = ag 1 (k + 1) := by rw [ag_succ 1 k (by norm_num)]
        have e2 : ag 1 k = ag 2 (k + 1) := by rw [ag_succ 2 k (by norm_num)]
        rw [e1, e2] at hD
        exact hD.1 (alive_mono h u t₀ hcc1.le hA0) (alive_mono h u t₀ hcc1.le hA2)
      refine bound_mono (by omega)
        (wdet_time hn h u t₀ (k + 1) (F.noDet1 (hn := hn) hc) hA0 ?_ hA2 ?_ ?_)
      · refine not_alive (s := t₁) h0 (by omega) ?_
        rw [hdt, hit_iff hn h u _ k j hjl, hroles 0 (by norm_num), hd0]; simp [off]
      · omega
      · exact ne_of_dd (hn := hn) (k + 1) (by omega)
  by_cases hdn : dd h u k = n - 1
  · -- (d) the waiter (and then the traveler) die at the waiter's node: the traveler of the
    -- phase `k + 1` detects it
    have hd1 : dd h u (k + 1) = 0 := by rw [hds, ite_eq_left_of_eq_true _ _ (eq_true hdn)]
    have hjc : 1 ≤ j := by
      rcases (show role i₁.val k = 0 ∨ role i₁.val k = 1 ∨ role i₁.val k = 2 by omega)
        with e | e | e
      · rw [e, hoff0] at hhit; omega
      · rw [e] at hhit; by_contra hc; simp only [off, one_ne_zero, ↓reduceIte,
          show j = 0 by omega] at hhit; omega
      · rw [e, hoff2] at hhit; omega
    have hk0 : h + plan n (ag 0 k).val (cc n k) = u := by
      simp only [cc]; rw [hit_iff hn h u _ k _ (by omega), hr, hoff0, hdn]; omega
    have hk1 : h + plan n (ag 1 k).val (cc n k) = u := by
      simp only [cc]; rw [hit_iff hn h u _ k _ (by omega), hr1, hoff1' _ (by omega), hdn]
    have hc : ¬ Det h u t₀ (cc n k) := by
      rintro ⟨-, -, hD⟩
      rw [(ph_cc hn k).1] at hD
      exact (not_alive (s := cc n k) (by omega) le_rfl hk0)
        (hD.2 (not_alive (s := cc n k) (by omega) le_rfl hk1))
    refine ⟨_, by omega, tdet hn h u t₀ (k + 1) (F.noDet1 (hn := hn) hc) ?_ ?_ ?_ (eq_of_dd (hn := hn) (k + 1) hd1)⟩
    · exact F.alive2 (hn := hn) _
        (fun j' _ _ => by rw [hroles 0 (by norm_num), show (0 + 2) % 3 = 2 by norm_num, hoff2]; omega)
        (fun j' _ => by rw [hrs 0 (by norm_num), hoff0, hd1]; omega)
    · rw [ag_succ 1 k (by norm_num)]
      exact not_alive (s := cc n k) (by omega) hcc1.le hk0
    · rw [ag_succ 2 k (by norm_num)]
      exact not_alive (s := cc n k) (by omega) hcc1.le hk1
  · -- (b) the traveler dies alone during its tour: the waiter detects it
    have hT : role i₁.val k = 0 := by
      rcases (show role i₁.val k = 0 ∨ role i₁.val k = 1 ∨ role i₁.val k = 2 by omega)
        with e | e | e
      · exact e
      · rw [e] at hhit; rcases hoff1 j with e' | e' <;> omega
      · rw [e, hoff2] at hhit; omega
    rw [hT, hoff0] at hhit
    refine bound_mono (by omega) (wdet_time hn h u t₀ k (F.noDet0 (hn := hn)) ?_ ?_ ?_ (by omega)
      (ne_of_dd (hn := hn) k hd0))
    · exact F.alive1 (hn := hn) _ fun j' _ _ => by rw [hr1]; rcases hoff1 j' with e | e <;> omega
    · refine not_alive (s := t₁) h0 hcc ?_
      rw [hdt, hit_iff hn h u _ k j hjl, hr, hoff0]; omega
    · exact F.alive1 (hn := hn) _ fun j' _ _ => by rw [hr2, hoff2]; omega

/-- **Every appearance of the black hole is located.** -/
theorem solve : ∃ T, SSolved (NN n hn) u (X hn h u t₀ T) :=
  let ⟨T, _, hs⟩ := solve_time hn h u t₀
  ⟨T, hs⟩

end Cases

/-- **Three synchronous agents that know `n` locate an eventually-emerging black hole on every
oriented ring of `n ≥ 3` nodes** ([Bonnet2026Searching], Theorem 4 and its small rings), with
any home base `h`, explicit termination, and no whiteboard (`threeProtocol_board`); a black hole
appearing at the home base at the time `0` is located as well. -/
theorem three_agents_solve_emerging_home (n : ℕ) (hn : 3 ≤ n) (h : ZMod n) :
    ESolves (ring n hn 2 le_rfl) h (threeProtocol n) 3 :=
  ⟨by norm_num, fun u t₀ _ => solve hn h u t₀⟩

/-- **The time bound**: with any home base `h`, the black hole appearing at `u` at the time `t₀`
is located (every survivor has terminated with the right output) by the time `t₀ + 8 n + 10`. -/
theorem three_agents_solve_emerging_time (n : ℕ) (hn : 3 ≤ n) (h u : ZMod n) (t₀ : ℕ) :
    ∃ T, T ≤ t₀ + 8 * n + 10 ∧ SSolved (net (ring n hn 2 le_rfl)) u
      (erun (k := 3) (net (ring n hn 2 le_rfl)) u t₀ h (threeProtocol n) T) :=
  solve_time hn h u t₀

/-- **Three synchronous agents that know `n` locate an eventually-emerging black hole on every
oriented ring of `n ≥ 3` nodes**, home base `0`. -/
theorem three_agents_solve_emerging (n : ℕ) (hn : 3 ≤ n) :
    ESolves (ring n hn 2 le_rfl) 0 (threeProtocol n) 3 :=
  three_agents_solve_emerging_home n hn 0

end MobilityMatters.Papers.BlackHoleEmergingThree
