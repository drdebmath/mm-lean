module

public import MobilityMatters.Survey.UniformDeploymentMyopic.Models.SsyncQuiescent

@[expose] public section

/-!
# `uniform-deployment-myopic/ssync-quiescent`, row 0 (Theorem 4 of [Shibata2026Myopic]): fidelity report

Hub task #3315.  Route (1) of the coordinator ruling of 11 Dec 2026: a FIDELITY REPORT, not a proof
of the row.

## Table

| source | Lean | status |
|---|---|---|
| Thm 4, p. 525 (row `obligation_Shibata2026Myopic_ssync_quiescent_0`) | — | WITHHELD (NOT STATED here): the row is existential (some algorithm with at most 20 colours solves every admitted world), so the gap below does not refute it; it refutes only the route "verify Algorithms 1-4 as printed" |
| Algs 1, 2, 4 (pp. 516, 519, 523), the clauses that fire on `worldN` | `LiteralRules` | DEFINED (one field per clause, quoted below) |
| paper gap: the literal reading deadlocks on the admitted `worldN` | `literal_reading_fails_worldN` | PROVED (for every algorithm satisfying `LiteralRules`, under FSYNC, a fair SSYNC schedule) |
| non-vacuity of `LiteralRules` | `literalWitness`, `literalWitness_rules`, `literalWitness_fails_worldN` | PROVED (a consistency witness only, not the paper's algorithm) |
| Lemma 2 (interval adjusting) | — | NOT STATED: its proof is omitted in the paper |

## Finding: paper gap (literal reading of Algs 1-4; Lemma 2's proof omitted)

Not "paper refuted": the theorem may well hold for a repaired protocol; no repair is attempted
here (that is research and needs the user's decision; it would be our own design).

`worldN` (model file, admitted by `admits_worldN`): `n = 6`, `k = 2`, `φ = 3 = ⌊6/2⌋`, robots `r0`
at node `0` and `r1` at node `1`, both `F`.  Read on the rendered PDF pages (pdftotext drops the
negation and floor glyphs):
1. Alg 1 (p. 516): `r0` sees `bDis = ∞` (r1 is 5 nodes back, `> φ`), `fDis = 1`: line 5
   (`bDis > fDis`) gives `NB`; `r1` sees `bDis = 1`, `fDis = ∞`: line 3 gives `B`.
2. Alg 2 (p. 519): `NB` with `fDis = 1`, `bDis = ∞ ≥ 2`: line 4, `r0` moves back to node `5`,
   colour unchanged.  `B` (Alg 4, p. 523) acts only on `fCol = M` or `bCol ∈ {RI, MB}`: idle.
3. Alg 2 line 5: `fDis = 2`, `fCol = B` gives `I2-A`.  `r1` (back `(2, NB)`) idle.
4. No rule fires any more: `I2-A` acts only on `bCol = I2-B` (Alg 2 lines 10-14) or through
   Adjust (Alg 3, needs `RI/MF/ME/RM/Q`); `B` as in 2.  The gaps stay `2` and `4` (uniform needs
   `3, 3`).  In a group of a base and one robot no robot emits `I2-B` (only Alg 2 line 6, which needs
   `fCol = I2-A`).
Only one robot is enabled at each step, so every fair schedule gives this run; the Lean proof uses
FSYNC.  Lines whose negations pdftotext drops (Alg 2 lines 3, 6, 7) and their precedence are never
reached.  Second reader (11 Dec 2026, independent re-read of the 300 dpi renders of PDF pages 8, 11
and 15): steps 1-4 CONFIRMED.

Simulation (a literal Python reading, `ownscratch/lane6/t3315/sim.py`, re-run by the second reader):
FSYNC, `n ≤ 12`, `φ ∈ {⌊n/k⌋, ∞}`, starts with a robot at node 0: `k = 2` fails on 104 of 130 starts
(all STUCK); failures for every `k`.  Other gaps noted on #3315: the RIB/MDB rules are omitted
(p. 522); in merge case (ii) nothing starts `ME`; p. 515 says a uniform start gives all-`E`, false
when `n mod k ≠ 0`.

Import closure: the model file `Models/SsyncQuiescent.lean` only; no `Claims` import (the row is not
stated here).
-/

namespace MobilityMatters.Survey.UniformDeploymentMyopic.Proofs.SsyncQuiescentThm4

open MobilityMatters.Survey.UniformDeploymentMyopic.Models.SsyncQuiescent

universe u

/-- The literal clauses of Algorithms 1, 2 and 4 that fire (or do not fire) on `worldN`. -/
structure LiteralRules (alg : Algo) (F NB B I2A : Fin alg.ncol) : Prop where
  /-- All robots start with `F` (p. 512). -/
  init : alg.c0 = F
  /-- Alg 1 line 5 (p. 516): `bDis > fDis` gives `NB` (here `bDis = ∞`, `fDis = 1`). -/
  f_nb : alg.rule 3 ⟨none, F, some (1, {F})⟩ = (NB, .stay)
  /-- Alg 1 line 3: `bDis < ∞ ∧ fDis = ∞` gives `B`. -/
  f_b : alg.rule 3 ⟨some (1, {F}), F, none⟩ = (B, .stay)
  /-- Alg 2 line 4 (p. 519): `fDis = 1 ∧ bDis ≥ 2`: move back, colour unchanged. -/
  nb_back : alg.rule 3 ⟨none, NB, some (1, {B})⟩ = (NB, .bwd)
  /-- Alg 4 lines 3-7 (p. 523): `B` acts only on `fCol = M` or `bCol ∈ {RI, MB}`. -/
  b_idle1 : alg.rule 3 ⟨some (1, {NB}), B, none⟩ = (B, .stay)
  /-- Alg 2 line 5: `fDis = 2 ∧ fCol ∈ {B, I2-A}` gives `I2-A`. -/
  nb_i2a : alg.rule 3 ⟨none, NB, some (2, {B})⟩ = (I2A, .stay)
  /-- Alg 4: `B` idle. -/
  b_idle2 : alg.rule 3 ⟨some (2, {NB}), B, none⟩ = (B, .stay)
  /-- Alg 2 lines 9-15 and Alg 3 (Adjust) lines 1-5: `I2-A` idle without `bCol = I2-B`. -/
  i2a_idle : alg.rule 3 ⟨none, I2A, some (2, {B})⟩ = (I2A, .stay)
  /-- Alg 4: `B` idle. -/
  b_idle3 : alg.rule 3 ⟨some (2, {I2A}), B, none⟩ = (B, .stay)

/-- Two robots on `6` nodes at `p0, p1` with colours `a, b`. -/
def cfg {C : Type u} (p0 p1 : ZMod 6) (a b : C) : Config C 6 2 := ⟨![p0, p1], ![a, b]⟩

/-- Membership in `occ` for a two-robot configuration `cfg p0 p1 a b`: robot `i` sees colour `x`
at distance `d` in direction `e` exactly when the other robot stands at offset `e * d` from robot
`i` and shows `x`.  The positions `p0`, `p1` are arbitrary (`p0 = p1` is allowed); `occ` records
only the other robot, never robot `i` itself. -/
theorem mem_occ_cfg {C : Type u} (p0 p1 : ZMod 6) (a b x : C) (i : Fin 2) (e : ZMod 6) (d : ℕ) :
    x ∈ occ (cfg p0 p1 a b) i e d ↔
      (i = 0 ∧ p1 = p0 + e * (d : ZMod 6) ∧ b = x) ∨ (i = 1 ∧ p0 = p1 + e * (d : ZMod 6) ∧ a = x) := by
  fin_cases i <;> simp [occ, cfg, Fin.exists_fin_two]

/-- The set form of `mem_occ_cfg`: at a fixed distance, `occ` is the singleton of the colour of
the other robot when that robot is at offset `e * d`, and empty otherwise.  It turns a membership
goal about `occ` into arithmetic on positions. -/
theorem occ_cfg_eq {C : Type u} (p0 p1 : ZMod 6) (a b : C) (i : Fin 2) (e : ZMod 6) (d : ℕ) :
    occ (cfg p0 p1 a b) i e d =
      {x | (i = 0 ∧ p1 = p0 + e * (d : ZMod 6) ∧ b = x) ∨ (i = 1 ∧ p0 = p1 + e * (d : ZMod 6) ∧ a = x)} := by
  ext x; exact mem_occ_cfg p0 p1 a b x i e d

/-- A side is `(∞, ⊥)` when no admissible distance `1 ≤ δ < n` with `δ ≤ φ` carries a nonempty
colour set: `sideOf` then returns `none`.  This is the hypothesis form used to read a side as
empty from positional data. -/
theorem sideOf_none {C : Type u} (phi : ℕ∞) (n : ℕ) (f : ℕ → Set C)
    (h : ∀ δ : ℕ, 1 ≤ δ → δ < n → (δ : ℕ∞) ≤ phi → ¬ (f δ).Nonempty) : sideOf phi n f = none := by
  unfold sideOf
  split
  · next h' =>
    obtain ⟨δ, h1, h2, h3, h4⟩ := h'
    exact absurd h4 (h δ h1 h2 h3)
  · rfl

open Classical in
/-- If `d` (`1 ≤ d < n`, `d ≤ φ`) is the first distance with a nonempty colour set, then `sideOf`
returns `some (d, f d)`: a side names the nearest robot within range and the colours shown there. -/
theorem sideOf_some {C : Type u} (phi : ℕ∞) (n : ℕ) (f : ℕ → Set C) (d : ℕ)
    (h1 : 1 ≤ d) (h2 : d < n) (h3 : (d : ℕ∞) ≤ phi) (h4 : (f d).Nonempty)
    (hmin : ∀ δ : ℕ, 1 ≤ δ → δ < d → ¬ (f δ).Nonempty) : sideOf phi n f = some (d, f d) := by
  have h : ∃ δ : ℕ, 1 ≤ δ ∧ δ < n ∧ (δ : ℕ∞) ≤ phi ∧ (f δ).Nonempty := ⟨d, h1, h2, h3, h4⟩
  unfold sideOf
  rw [dite_eq_left_of_eq_true (eq_true h)]
  have hf : Nat.find h = d :=
    (Nat.find_eq_iff h).2 ⟨⟨h1, h2, h3, h4⟩, fun m hm ⟨k1, _, _, k4⟩ => hmin m k1 hm k4⟩
  rw [hf]

/-- `(δ : ℕ∞) ≤ 3` gives `δ ≤ 3`: converts the visibility bound `φ = 3` into a natural-number
bound for case analysis. -/
theorem le3 {δ : ℕ} (h : (δ : ℕ∞) ≤ 3) : δ ≤ 3 := by exact_mod_cast h

/-- Robot `i` sees nothing in direction `e` within `3` when no offset `1..3` hits the other. -/
theorem side_none {C : Type u} (p0 p1 : ZMod 6) (a b : C) (i : Fin 2) (e : ZMod 6)
    (h : ∀ δ : ℕ, 1 ≤ δ → δ ≤ 3 →
      ¬ ((i = 0 ∧ p1 = p0 + e * (δ : ZMod 6)) ∨ (i = 1 ∧ p0 = p1 + e * (δ : ZMod 6)))) :
    sideOf (3 : ℕ∞) 6 (occ (cfg p0 p1 a b) i e) = none := by
  apply sideOf_none
  rintro δ h1 - h3 ⟨x, hx⟩
  rw [mem_occ_cfg] at hx
  apply h δ h1 (le3 h3)
  rcases hx with ⟨h5, h6, -⟩ | ⟨h5, h6, -⟩
  · exact Or.inl ⟨h5, h6⟩
  · exact Or.inr ⟨h5, h6⟩

/-- The positive counterpart of `side_none`: with two robots, if the colour set at distance `d`
(`1 ≤ d ≤ 3`) is exactly `{y}` and no smaller distance hits the other robot, the side of robot
`i` in direction `e` is `some (d, {y})`. -/
theorem side_some {C : Type u} (p0 p1 : ZMod 6) (a b : C) (i : Fin 2) (e : ZMod 6) (d : ℕ)
    (y : C) (h1 : 1 ≤ d) (h3 : d ≤ 3)
    (hset : occ (cfg p0 p1 a b) i e d = {y})
    (hmin : ∀ δ : ℕ, 1 ≤ δ → δ < d →
      ¬ ((i = 0 ∧ p1 = p0 + e * (δ : ZMod 6)) ∨ (i = 1 ∧ p0 = p1 + e * (δ : ZMod 6)))) :
    sideOf (3 : ℕ∞) 6 (occ (cfg p0 p1 a b) i e) = some (d, {y}) := by
  rw [sideOf_some (3 : ℕ∞) 6 _ d h1 (by omega) (by exact_mod_cast h3) (by rw [hset]; exact ⟨y, rfl⟩), hset]
  rintro δ k1 k2 ⟨x, hx⟩
  rw [mem_occ_cfg] at hx
  apply hmin δ k1 k2
  rcases hx with ⟨h5, h6, -⟩ | ⟨h5, h6, -⟩
  · exact Or.inl ⟨h5, h6⟩
  · exact Or.inr ⟨h5, h6⟩

/-- The views in the start configuration of `worldN` (robot `0` at `0`, robot `1` at `1`, colours
`a`, `b`): robot `0` sees nobody behind and robot `1` at distance `1` ahead, while robot `1` sees
robot `0` at distance `1` behind and nobody ahead.  `run_stuck` uses them in its first two rounds
(colours `F,F`, then `NB,B`). -/
theorem view01 {C : Type u} (a b : C) :
    view (3 : ℕ∞) (cfg 0 1 a b) 0 = ⟨none, a, some (1, {b})⟩ ∧
    view (3 : ℕ∞) (cfg 0 1 a b) 1 = ⟨some (1, {a}), b, none⟩ := by
  refine ⟨?_, ?_⟩
  · show View.mk _ _ _ = _
    rw [side_none 0 1 a b 0 (-1) (by intro δ h1 h3; interval_cases δ <;> decide),
      side_some 0 1 a b 0 1 1 b le_rfl (by norm_num)
        (by rw [occ_cfg_eq]; ext x; simp) (by intro δ h1 h2; omega)]
    rfl
  · show View.mk _ _ _ = _
    rw [side_none 0 1 a b 1 1 (by intro δ h1 h3; interval_cases δ <;> decide),
      side_some 0 1 a b 1 (-1) 1 a le_rfl (by norm_num)
        (by rw [occ_cfg_eq]; ext x; simp) (by intro δ h1 h2; omega)]
    rfl

/-- The views after the first backward move of `worldN` (robot `0` at `5`, robot `1` at `1`):
robot `0` sees robot `1` at distance `2` ahead and nobody behind, while robot `1` sees robot `0`
at distance `2` behind and nobody ahead.  `run_stuck` uses them for the step `NB,B → I2-A,B` and
then at its fixed point (colours `I2-A,B`). -/
theorem view51 {C : Type u} (a b : C) :
    view (3 : ℕ∞) (cfg 5 1 a b) 0 = ⟨none, a, some (2, {b})⟩ ∧
    view (3 : ℕ∞) (cfg 5 1 a b) 1 = ⟨some (2, {a}), b, none⟩ := by
  refine ⟨?_, ?_⟩
  · show View.mk _ _ _ = _
    rw [side_none 5 1 a b 0 (-1) (by intro δ h1 h3; interval_cases δ <;> decide),
      side_some 5 1 a b 0 1 2 b (by norm_num) (by norm_num)
        (by rw [occ_cfg_eq]; ext x; simp; exact ⟨fun h => h.2.symm, fun h => ⟨by decide, h.symm⟩⟩)
        (by intro δ h1 h2; interval_cases δ; decide)]
    rfl
  · show View.mk _ _ _ = _
    rw [side_none 5 1 a b 1 1 (by intro δ h1 h3; interval_cases δ <;> decide),
      side_some 5 1 a b 1 (-1) 2 a (by norm_num) (by norm_num)
        (by rw [occ_cfg_eq]; ext x; simp; exact ⟨fun h => h.2.symm, fun h => ⟨by decide, h.symm⟩⟩)
        (by intro δ h1 h2; interval_cases δ; decide)]
    rfl

/-- Unfolding of `step` under FSYNC: with every robot active and `φ = 3`, one round applies the
rule of every robot to its current view simultaneously. -/
theorem step_fsync (alg : Algo) (c : Config (Fin alg.ncol) 6 2) :
    step alg (3 : ℕ∞) (fun _ => true) c =
      ⟨fun i => c.pos i + (((alg.rule 3 (view (3 : ℕ∞) c i)).2.toInt : ℤ) : ZMod 6),
        fun i => (alg.rule 3 (view (3 : ℕ∞) c i)).1⟩ := rfl

/-- One FSYNC step from a two-robot configuration. -/
theorem step_cfg (alg : Algo) (p0 p1 : ZMod 6) (a b a' b' : Fin alg.ncol) (m0 m1 : Move)
    (h0 : alg.rule 3 (view (3 : ℕ∞) (cfg p0 p1 a b) 0) = (a', m0))
    (h1 : alg.rule 3 (view (3 : ℕ∞) (cfg p0 p1 a b) 1) = (b', m1)) :
    step alg (3 : ℕ∞) (fun _ => true) (cfg p0 p1 a b) =
      cfg (p0 + ((m0.toInt : ℤ) : ZMod 6)) (p1 + ((m1.toInt : ℤ) : ZMod 6)) a' b' := by
  rw [step_fsync]
  apply Config.ext <;> funext i <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, h0, h1] <;> rfl

/-- Position arithmetic used by the trace: on `ZMod 6`, `0` moved backward is `5`. -/
theorem mv0 : (0 : ZMod 6) + ((Move.bwd.toInt : ℤ) : ZMod 6) = 5 := by decide
/-- Position arithmetic used by the trace: on `ZMod 6`, `1` staying is `1`. -/
theorem mv1 : (1 : ZMod 6) + ((Move.stay.toInt : ℤ) : ZMod 6) = 1 := by decide
/-- Position arithmetic used by the trace: on `ZMod 6`, `5` staying is `5`. -/
theorem mv5 : (5 : ZMod 6) + ((Move.stay.toInt : ℤ) : ZMod 6) = 5 := by decide

/-- The transient of `worldN` under any algorithm satisfying `LiteralRules`: from robots at `0`
and `1` both coloured `F`, the FSYNC rounds give `(0,1)` with `F,F`, then `(0,1)` with `NB,B`,
then `(5,1)` with `NB,B`, then `(5,1)` with `I2-A,B`, which is a fixed point.  Its forward gaps
are `2` and `4`, so it is not uniform, and no rule of the literal reading fires again. -/
theorem run_stuck (alg : Algo) {F NB B I2A : Fin alg.ncol} (H : LiteralRules alg F NB B I2A) :
    ∀ t, run alg worldN fsync (t + 3) = cfg 5 1 I2A B := by
  have e0 : run alg worldN fsync 0 = cfg 0 1 F F := by
    rw [← H.init]
    apply Config.ext <;> funext i <;> fin_cases i <;> rfl
  have e1 : run alg worldN fsync 1 = cfg 0 1 NB B := by
    show step alg (3 : ℕ∞) (fun _ => true) (run alg worldN fsync 0) = _
    rw [e0, step_cfg alg 0 1 F F NB B .stay .stay
      (by rw [(view01 F F).1]; exact H.f_nb) (by rw [(view01 F F).2]; exact H.f_b)]
    rfl
  have e2 : run alg worldN fsync 2 = cfg 5 1 NB B := by
    show step alg (3 : ℕ∞) (fun _ => true) (run alg worldN fsync 1) = _
    rw [e1, step_cfg alg 0 1 NB B NB B .bwd .stay
      (by rw [(view01 NB B).1]; exact H.nb_back) (by rw [(view01 NB B).2]; exact H.b_idle1)]
    rw [mv0, mv1]
  have e3 : run alg worldN fsync 3 = cfg 5 1 I2A B := by
    show step alg (3 : ℕ∞) (fun _ => true) (run alg worldN fsync 2) = _
    rw [e2, step_cfg alg 5 1 NB B I2A B .stay .stay
      (by rw [(view51 NB B).1]; exact H.nb_i2a) (by rw [(view51 NB B).2]; exact H.b_idle2)]
    rw [mv5, mv1]
  intro t
  induction t with
  | zero => exact e3
  | succ t ih =>
    show step alg (3 : ℕ∞) (fun _ => true) (run alg worldN fsync (t + 3)) = _
    rw [ih, step_cfg alg 5 1 I2A B I2A B .stay .stay
      (by rw [(view51 I2A B).1]; exact H.i2a_idle) (by rw [(view51 I2A B).2]; exact H.b_idle3)]
    rw [mv5, mv1]

/-- `cfg 5 1 a b` is not uniform: the forward gap of robot `0` is `2` and that of robot `1` is
`4`, while `n = 6`, `k = 2` asks for the gaps `3` and `3`. -/
theorem not_uniform_51 {C : Type u} (a b : C) : ¬ Uniform (cfg 5 1 a b) := by
  intro h
  have := (h 0).1 1 (by decide)
  revert this
  show ¬ (6 / 2 ≤ ((1 : ZMod 6) - 5).val)
  decide

/-- **Counterexample to the literal reading of Algorithms 1-4** (paper gap, not a refutation of
Theorem 4): every algorithm whose rule agrees with the printed clauses on the views met fails the
admitted world `worldN` under the FSYNC schedule, a fair SSYNC schedule. -/
theorem literal_reading_fails_worldN (alg : Algo) {F NB B I2A : Fin alg.ncol}
    (H : LiteralRules alg F NB B I2A) : ¬ Solves alg worldN := by
  intro h
  obtain ⟨t, hU, hq⟩ := h fsync (fair_fsync worldN.one_le_k)
  have hp : (cfg 5 1 I2A B : Config (Fin alg.ncol) 6 2).pos = (run alg worldN fsync t).pos := by
    rw [← run_stuck alg H t]; exact hq 3
  apply not_uniform_51 I2A B
  unfold Uniform at hU ⊢
  rw [hp]
  exact hU

/-- Non-vacuity of `LiteralRules`: a 20-colour rule (colours `0 = F`, `1 = NB`, `2 = B`,
`3 = I2-A`) that satisfies every clause.  It is only a consistency witness, not the paper's
algorithm. -/
def literalWitness : Algo where
  ncol := 20
  c0 := 0
  rule _ v :=
    if v.own = 0 then (if v.back.isNone then (1, .stay) else (2, .stay))
    else if v.own = 1 then (if v.fwd.map Prod.fst = some 1 then (1, .bwd) else (3, .stay))
    else (v.own, .stay)

/-- The witness rule meets every clause of `LiteralRules` (with `0 = F`, `1 = NB`, `2 = B`,
`3 = I2-A`), so the hypotheses of `literal_reading_fails_worldN` are consistent. -/
theorem literalWitness_rules : LiteralRules literalWitness (0 : Fin 20) (1 : Fin 20) (2 : Fin 20) (3 : Fin 20) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The explicit 20-colour witness fails the admitted world `worldN`: the counterexample is not
vacuous.  It does not show that no 20-colour algorithm satisfies the row, only that this literal
reading does not. -/
theorem literalWitness_fails_worldN : ¬ Solves literalWitness worldN :=
  literal_reading_fails_worldN literalWitness literalWitness_rules

end MobilityMatters.Survey.UniformDeploymentMyopic.Proofs.SsyncQuiescentThm4
