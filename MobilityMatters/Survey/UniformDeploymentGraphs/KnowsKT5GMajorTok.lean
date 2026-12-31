module

public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GProtocol
public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GTokens
public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GLockstep

@[expose] public section

/-!
# Theorem 5 of [Shibata2022Almost], gathered phase: the majors' token count is sound (hub task #3480 split)

Part of the soundness proof `KnowsKT5GSound.protocol_sound` (no agent of `KnowsKT5GProtocol`
ever reports a wrong ring size). `S t i` below abbreviates `PSt.dec ((c t).st i)`, the record of
agent `i` at round `t`; `v` is its view `viewOf home (c t) i`.

Proof (hub task #3493). A major in mode `0` at round `t ≥ 1` was in mode `0` at every earlier
round (`mStep_mode_back`) and then always tried to move clockwise (`mStep0`). By induction on the
round (`walk`), its record satisfies `WInv`: it stands on `x + (D + [not blocked])`, its count
`c` is the number of tokens on `x + d`, `d ≤ D` (`cnt`), and `f` is the first such `d`. A
clockwise try either fails (blocked, same node) or succeeds (`cw_res`). If the agent sees a token
on `x + (D + 1)` with `c = k`, the window of `n` nodes from `x + f` holds exactly `k` tokens
(`KnowsKT5GTokens.tok_period`, `σ = 1`), so `D + 1 = f + n` (`count_n`) and `nv` becomes `n`.

| Source | Lean name | Status |
| --- | --- | --- |
| [Shibata2022Almost] §4.1 (`k+1` token sightings in one direction give `n`), majors' clockwise walk | `major_tok_sound` | PROVED (for the protocol `KnowsKT5GProtocol`, our own variant of Algorithms 4-6) |
| helper: the walk invariant of a mode-`0` major | `walk` | PROVED |
| helper: `k + 1` sightings from the first one span `n` nodes | `count_n` | PROVED |
| helper: the token count on a window and the walk invariant | `cnt`, `WInv` | DEFINED |
| helper: recursion and prefix split of the token count | `cnt_succ`, `cnt_add` | PROVED |
| helper: base case and step of the walk invariant | `winv_base`, `winv_step` | PROVED |
| helper: the two outcomes of a clockwise try | `cw_res` | PROVED |
| helper: a mode-`0` major was in mode `0` before, and its one-step record equations | `mStep_mode_back`, `mStep0` | PROVED |
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GMajorTok

open MobilityMatters.Assemble.UniformDeployment
open MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GProtocol

/-- The number of tokens on the nodes `x + d`, `d < m`. -/
def cnt {n k : ℕ} (home : Fin k → ZMod n) (x : ZMod n) (m : ℕ) : ℕ :=
  ∑ d ∈ Finset.range m, if (∃ j, home j = x + (d : ZMod n)) then 1 else 0

/-- The walk invariant of a mode-`0` major on node `q` with blocked flag `b`. -/
def WInv {n k : ℕ} (home : Fin k → ZMod n) (x q : ZMod n) (b : Bool) (D c f : ℕ) : Prop :=
  q = x + ((D + if b = true then 0 else 1 : ℕ) : ZMod n) ∧ c = cnt home x (D + 1) ∧
    cnt home x f = 0 ∧ (1 ≤ c → f ≤ D ∧ ∃ j, home j = x + (f : ZMod n))

/-- One step of the token count: extending the window from `m` to `m + 1` adds one exactly when
some agent's home is the new last node `x + m`. Used by `count_n` and `winv_step`. -/
theorem cnt_succ {n k : ℕ} (home : Fin k → ZMod n) (x : ZMod n) (m : ℕ) :
    cnt home x (m + 1) = cnt home x m + if (∃ j, home j = x + (m : ZMod n)) then 1 else 0 := by
  unfold cnt; exact Finset.sum_range_succ _ _

/-- The token count splits at a prefix: the tokens on `x + d`, `d < a + m`, are those on `x + d`,
`d < a`, plus those on `x + (a + d)`, `d < m`. Used by `count_n` to cut the window at `f`. -/
theorem cnt_add {n k : ℕ} (home : Fin k → ZMod n) (x : ZMod n) (a m : ℕ) :
    cnt home x (a + m) = cnt home x a +
      ∑ d ∈ Finset.range m, if (∃ j, home j = x + ((a + d : ℕ) : ZMod n)) then 1 else 0 := by
  unfold cnt; exact Finset.sum_range_add _ _ _

/-- **`k + 1` sightings from the first one span `n` nodes.** -/
theorem count_n {n k : ℕ} [NeZero n] {home : Fin k → ZMod n} (hh : Function.Injective home)
    {x : ZMod n} {D f : ℕ} (hD : cnt home x (D + 1) = k) (hf0 : cnt home x f = 0) (hfD : f ≤ D)
    (hTf : ∃ j, home j = x + (f : ZMod n)) (hT : ∃ j, home j = x + ((D + 1 : ℕ) : ZMod n)) :
    D + 1 - f = n := by
  have hW : (∑ d ∈ Finset.range n,
      if (∃ j, home j = x + ((f + d : ℕ) : ZMod n)) then 1 else 0) = k := by
    have h := KnowsKT5GTokens.tok_period home hh x 1 (Or.inl rfl) f
    simp only [one_mul, Finset.card_filter] at h
    exact h
  rcases lt_trichotomy (D + 1) (f + n) with h | h | h
  · exfalso
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show f ≤ D + 1 by omega)
    have h1 : cnt home x (D + 1 + 1) = k + 1 := by rw [cnt_succ, hD]; simp only [hT, ↓reduceIte]
    have h2 : cnt home x (D + 1 + 1) ≤ k := by
      rw [show D + 1 + 1 = f + (m + 1) by omega, cnt_add, hf0, zero_add]
      exact le_trans (Finset.sum_le_sum_of_subset
        (Finset.range_mono (show m + 1 ≤ n by omega))) hW.le
    omega
  · omega
  · exfalso
    have h1 : cnt home x (f + (n + 1)) = k + 1 := by
      rw [cnt_add, hf0, zero_add, Finset.sum_range_succ, hW]
      have : ((f + n : ℕ) : ZMod n) = (f : ZMod n) := by
        rw [Nat.cast_add, ZMod.natCast_self, add_zero]
      rw [this]; simp [hTf]
    have h2 : cnt home x (f + (n + 1)) ≤ cnt home x (D + 1) := by
      unfold cnt
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (show f + (n + 1) ≤ D + 1 by omega))
    omega

/-- Base case of `WInv`, at round `1` of a run: a major that was in mode `0` at round `0` starts
its sweep on `x` with `D = 0`, `f = 0` and count `c = 1` exactly when a home is on `x`; its first
clockwise try either is blocked (`q' = x`, `b' = true`) or succeeds (`q' = x + 1`, `b' = false`),
the two outcomes `cw_res` allows on the start node. -/
theorem winv_base {n k : ℕ} (home : Fin k → ZMod n) (x q' : ZMod n) (b' : Bool)
    (hq' : (q' = x ∧ b' = true) ∨ (q' = x + 1 ∧ b' = false)) :
    WInv home x q' b' 0 (if decide (∃ j, home j = x) = true then 1 else 0) 0 := by
  refine ⟨?_, ?_, by simp [cnt], ?_⟩
  · rcases hq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rw [cnt, Finset.sum_range_one]; simp
  · intro h
    by_cases hx : ∃ j, home j = x
    · simpa using hx
    · simp [hx] at h

/-- `WInv` is preserved by one step of a mode-`0` major. Two different flags are involved.
The node follows the outcome `hq'` of the clockwise try made in this step (the two cases of
`cw_res`): refused, the node stays `q` and the new flag is `b' = true`; accepted, the node
becomes `q + 1` and `b' = false`. The counters follow the incoming flag `b` of the previous try,
which the step reads as `v.blocked`: if `b = true` they keep `D`, `c`, `f`; if `b = false` then
`D` grows by one, `c` grows by one exactly when `q` carries a token, and `f = D + 1` at the first
sighting (`c = 0`), as the record equations of `mStep0` give. -/
theorem winv_step {n k : ℕ} (home : Fin k → ZMod n) {x q q' : ZMod n} {b b' : Bool}
    {D c f : ℕ} (h : WInv home x q b D c f)
    (hq' : (q' = q ∧ b' = true) ∨ (q' = q + 1 ∧ b' = false)) :
    WInv home x q' b' (if b = true then D else D + 1)
      (if b = true then c else if decide (∃ j, home j = q) = true then c + 1 else c)
      (if b = true then f else
        if decide (∃ j, home j = q) = true ∧ c = 0 then D + 1 else f) := by
  obtain ⟨hq, hc, hf0, hf⟩ := h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hq ⊢
    subst hq
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases hq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · simp; ring
    · rw [cnt_succ, ← hc]
      by_cases hP : ∃ j, home j = x + ((D + 1 : ℕ) : ZMod n)
      · simp only [hP, decide_true, ↓reduceIte]
      · simp only [hP, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
    · by_cases hP : ∃ j, home j = x + ((D + 1 : ℕ) : ZMod n)
      · by_cases hc0 : c = 0
        · simp only [hP, decide_true, hc0, and_self, ↓reduceIte]
          rw [← hc0, hc]
        · simp only [hP, decide_true, hc0, and_false, ↓reduceIte, hf0]
      · simp only [hP, decide_false, Bool.false_eq_true, false_and, ↓reduceIte, hf0]
    · by_cases hP : ∃ j, home j = x + ((D + 1 : ℕ) : ZMod n)
      · by_cases hc0 : c = 0
        · simp only [hP, decide_true, hc0, and_self, ↓reduceIte]
          intro _; refine ⟨le_refl _, ?_⟩; first | exact hP | trivial
        · simp only [hP, decide_true, hc0, and_false, ↓reduceIte]
          intro _
          obtain ⟨h1, h2⟩ := hf (by omega)
          exact ⟨by omega, h2⟩
      · simp only [hP, decide_false, Bool.false_eq_true, false_and, ↓reduceIte]
        intro h1
        obtain ⟨h1, h2⟩ := hf h1
        exact ⟨by omega, h2⟩
  · simp only [↓reduceIte, add_zero] at hq ⊢
    refine ⟨?_, hc, hf0, hf⟩
    rcases hq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa using hq
    · rw [hq]; simp; ring

/-- The two outcomes of a major's clockwise try from node `q` (`n ≥ 2`; `m` is the edge missing
in that round, so `m = some q` exactly when `q`'s clockwise edge is missing): either the try is
blocked, the agent stays on `q` and the flag
`decide (Move.cw ≠ .stay ∧ moveResult .undirected m q .cw = q)` is `true`, or it succeeds, the
agent lands on `q + 1` and that flag is `false`. The case split used by `walk`. -/
theorem cw_res {n : ℕ} (hn : 2 ≤ n) (m : Option (ZMod n)) (q : ZMod n) :
    (moveResult .undirected m q .cw = q ∧
      decide (Move.cw ≠ .stay ∧ moveResult .undirected m q .cw = q) = true) ∨
    (moveResult .undirected m q .cw = q + 1 ∧
      decide (Move.cw ≠ .stay ∧ moveResult .undirected m q .cw = q) = false) := by
  have : Fact (1 < n) := ⟨by omega⟩
  by_cases h : m = some q
  · left; simp [moveResult, h]
  · right; simp [moveResult, h]

/-- A major cannot enter mode `0` in one step: from mode `1` the result is not mode `0` (the
case split of the proof), and from mode `≥ 2` the mode stays `≥ 2`
(`KnowsKT5GLockstep.mStep_mode`). So a major in mode `0` at round `t + 1` was in mode `0` at
round `t`. -/
theorem mStep_mode_back (k : ℕ) (s : PSt) (v : View) (h : (mStep k s v).1.mode = 0) :
    s.mode = 0 := by
  obtain h0 | h1 | h2 : s.mode = 0 ∨ s.mode = 1 ∨ 2 ≤ s.mode := by omega
  · exact h0
  · exfalso
    revert h
    unfold mStep
    simp (config := {zeta := false}) only [h1]
    dsimp only [tellStart]
    split_ifs <;> simp
  · have := KnowsKT5GLockstep.mStep_mode k s v h2
    omega

set_option maxHeartbeats 2000000 in
/-- The one-step record equations of a major that is in mode `0` before the step (`hm`) and
after it (`h`): the move is clockwise (`.cw`), and `D`, `c`, `f` follow the sweep — in round `0`
the sweep starts (`D = 0`, `c` is the token on the start node, `f = 0`); afterwards, if the view's flag
`v.blocked` says the previous move was refused they are unchanged, and otherwise `D` becomes `D + 1`, adds the token on the current
node to `c`, and records `f = D + 1` at the first sighting (`c = 0`). -/
theorem mStep0 (k : ℕ) (s : PSt) (v : View) (hm : s.mode = 0) (h : (mStep k s v).1.mode = 0) :
    (mStep k s v).2 = .cw ∧
    (mStep k s v).1.D = (if s.t = 0 then 0 else if v.blocked = true then s.D else s.D + 1) ∧
    (mStep k s v).1.c = (if s.t = 0 then (if v.token = true then 1 else 0) else
      if v.blocked = true then s.c else if v.token = true then s.c + 1 else s.c) ∧
    (mStep k s v).1.f = (if s.t = 0 then 0 else if v.blocked = true then s.f else
      if v.token = true ∧ s.c = 0 then s.D + 1 else s.f) := by
  revert h
  unfold mStep
  simp (config := {zeta := false}) only [hm]
  dsimp only [tokStart, tokMove, tellStart]
  split_ifs <;> simp_all

/-- The walk invariant `WInv` of a major of rank ≠ 0 in mode `0`, at every round `t ≥ 1` of a
gathered run (`hs`, `hc`): induction on the round. Round `1` is `winv_base`, with the start node
`x` and the two outcomes of `cw_res`; the step rewrites the record with the equations `mStep0`
(using `mStep_mode_back` to keep mode `0`) and applies `winv_step`. -/
theorem walk {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c) (i : Fin k) :
    ∀ t, 1 ≤ t → (PSt.dec ((c t).st i)).rk ≠ 0 → (PSt.dec ((c t).st i)).mode = 0 →
      WInv home x ((c t).pos i) ((c t).blocked i) (PSt.dec ((c t).st i)).D
        (PSt.dec ((c t).st i)).c (PSt.dec ((c t).st i)).f
  | 0, h, _, _ => absurd h (by omega)
  | t + 1, _, hr, hm => by
    obtain ⟨s, hsi, I⟩ := run_inv hs hc t i
    obtain ⟨hd, hp, hb⟩ := KnowsKT5GLockstep.step_eqs hc t i s hsi
    rw [hd, KnowsKT5GLockstep.pStepS_rk] at hr
    have hP : pStepS k s (viewOf home (c t) i) = mStep k s (viewOf home (c t) i) := by
      simp only [pStepS, hr, ↓reduceIte]
    rw [hd, hP] at hm ⊢
    rw [hP] at hp hb
    have hs0 : s.mode = 0 := mStep_mode_back k s _ hm
    obtain ⟨hmv, hD, hC, hF⟩ := mStep0 k s _ hs0 hm
    rw [hmv] at hp hb
    rw [hD, hC, hF, hp, hb]
    have hvb : (viewOf home (c t) i).blocked = (c t).blocked i := rfl
    have hvt : (viewOf home (c t) i).token = decide (∃ j, home j = (c t).pos i) := rfl
    rw [hvb, hvt]
    have hcw := cw_res (by have := hs.1; omega) (e t) ((c t).pos i)
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0
      have ht0 : s.t = 0 := I.1
      have hx : (c 0).pos i = x := by rw [hc.1]
      simp only [ht0, ↓reduceIte]
      rw [hx] at hcw ⊢
      exact winv_base home x _ _ hcw
    · have ht0 : s.t ≠ 0 := by rw [I.1]; omega
      simp only [ht0, ↓reduceIte]
      have IH := walk hs hc i t h0 (by rw [hsi, dec_enc]; exact hr)
        (by rw [hsi, dec_enc]; exact hs0)
      rw [hsi, dec_enc] at IH
      exact winv_step home IH hcw

/-- **The majors' clockwise walk**: a successful move of a major in mode `0` after round `0`
sets `nv` to `0` or to `n`. -/
theorem major_tok_sound {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c) (t : ℕ) (i : Fin k)
    (hr : (PSt.dec ((c t).st i)).rk ≠ 0) (hm : (PSt.dec ((c t).st i)).mode = 0) (ht : 1 ≤ t) (hnv : (PSt.dec ((c t).st i)).nv = 0)
    (hb : (viewOf home (c t) i).blocked = false) :
    (tokMove k (viewOf home (c t) i).token (PSt.dec ((c t).st i))).nv = 0 ∨ (tokMove k (viewOf home (c t) i).token (PSt.dec ((c t).st i))).nv = n := by
  have : NeZero n := ⟨by have := hs.1; omega⟩
  have hW := walk hs hc i t ht hr hm
  have hb2 : (c t).blocked i = false := hb
  have hvt : (viewOf home (c t) i).token = decide (∃ j, home j = (c t).pos i) := rfl
  rw [hvt]
  rw [hb2] at hW
  generalize PSt.dec ((c t).st i) = s at hW hnv ⊢
  obtain ⟨hq, hcnt, hf0, hf⟩ := hW
  simp only [Bool.false_eq_true, ↓reduceIte] at hq
  rw [hq]
  simp only [tokMove]
  split_ifs with h
  · right
    obtain ⟨_, hT, hck⟩ := h
    have hk : 4 ≤ k := hs.2.1
    obtain ⟨hfD, hTf⟩ := hf (by omega)
    exact count_n hs.2.2.2.1 (by omega) hf0 hfD hTf (by simpa using hT)
  · left
    exact hnv

end MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GMajorTok
