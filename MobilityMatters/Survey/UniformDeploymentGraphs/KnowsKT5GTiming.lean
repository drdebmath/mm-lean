module

public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GProtocol
public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GLockstep

@[expose] public section

/-!
# Theorem 5 of [Shibata2022Almost], gathered phase: the majors' timing rule is sound (hub task #3480 split)

Part of the soundness proof `KnowsKT5GSound.protocol_sound` (no agent of `KnowsKT5GProtocol`
ever reports a wrong ring size). `S t i` below abbreviates `PSt.dec ((c t).st i)`, the record of
agent `i` at round `t`; `v` is its view `viewOf home (c t) i`.

Proof (hub task #3494). Let `m0 = lm` be the last meeting of the majors before `t` and `P` their
node then. The majors stay in mode `0` up to `t` and move clockwise; by `ab` and the blocked bit
they were blocked in every step `m0 .. t-1`, so they stay on `P` and the missing edge is `(P, P+1)`
in these steps (`froz`). The minor is stopped or in mode `≤ 2`, in mode `2` exactly when the majors
remember a meeting in the previous round (`minv`; mode `3` needs `2 ≤ agents < k`, impossible while
the majors are together). From `m0` the minor listens one round, walks counter-clockwise to `P+1`
(round `m0 + n`), is blocked once, walks clockwise and is back on `P` at round `m0 + 2n`, the next
meeting; it is off `P` in rounds `m0+2 .. m0+2n-1`. A stopped minor off `P` never meets the majors
again; a minor stopped on `P` at `m0+1` gives a meeting at `m0+2 < t`. So `t = m0 + 2n`.

| Source | Lean name | Status |
| --- | --- | --- |
| [Shibata2022Almost] §4.1 (the minor's forced trip around the missing edge takes `2n` rounds) | `timing_sound` | PROVED (for the protocol `KnowsKT5GProtocol`, our own variant of Algorithms 4-6) |
| helper: the minor's mode invariant and walk (inside the proof) | `minv`, `ccw`, `cw` | PROVED |
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GTiming

open MobilityMatters.Assemble.UniformDeployment
open MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GProtocol

/-- The minor's stop condition (it stays forever): a ring size is recorded (`s.nv ≠ 0`), the
shuttling deadline `DW s.nv` has passed (`DW s.nv ≤ s.t`) and the minor has not entered the
receiving mode (`s.mode ≤ 2`). -/
def Stp (s : PSt) : Prop := s.nv ≠ 0 ∧ DW s.nv ≤ s.t ∧ s.mode ≤ 2

/-- **The stopped minor stays put**: from a state satisfying `Stp` (a ring size known, the
shuttling deadline passed, mode `≤ 2`) one `wStep` adds one round and returns `.stay`, and
`Stp` still holds. The stop test is the first branch of `wStep`, so the view `v` is not read.
In `timing_sound` this is iterated in `stpD`: a minor stopped off the majors' node can never
meet them again, and one stopped on it would give a further meeting, which `hnoML` excludes. -/
theorem w_stp {k : ℕ} {s : PSt} {v : View} (h : Stp s) :
    Stp (wStep k s v).1 ∧ (wStep k s v).2 = .stay := by
  have h' : s.nv ≠ 0 ∧ DW s.nv ≤ s.t ∧ s.mode ≤ 2 := h
  have e : wStep k s v = ({ s with t := s.t + 1 }, .stay) := by
    simp only [wStep]; exact ite_eq_left_of_eq_true _ _ (eq_true h')
  rw [e]
  exact ⟨⟨h'.1, Nat.le_succ_of_le h'.2.1, h'.2.2⟩, rfl⟩

/-- Meeting in mode `0` or `1`: a minor that is not stopped and sees all `k` agents
(`v.agents = k`) switches to the listening mode `2` and stays on its node. -/
theorem w_A {k : ℕ} {s : PSt} {v : View} (hn : ¬Stp s) (hm : s.mode = 0 ∨ s.mode = 1)
    (ha : v.agents = k) : (wStep k s v).1.mode = 2 ∧ (wStep k s v).2 = .stay := by
  have hn' : ¬(s.nv ≠ 0 ∧ DW s.nv ≤ s.t ∧ s.mode ≤ 2) := hn
  simp only [wStep]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hn')]
  rcases hm with hm | hm <;> simp [hm, ha]

/-- Unblocked sweep: a minor in mode `0` that is not stopped, does not see all `k` agents
and is not blocked moves one node counter-clockwise (`.ccw`), counting the token it sees
(`tokMove`); its mode stays `0`. -/
theorem w_B {k : ℕ} {s : PSt} {v : View} (hn : ¬Stp s) (hm : s.mode = 0)
    (ha : v.agents ≠ k) (hb : v.blocked = false) :
    (wStep k s v).1.mode = 0 ∧ (wStep k s v).2 = .ccw := by
  have hn' : ¬(s.nv ≠ 0 ∧ DW s.nv ≤ s.t ∧ s.mode ≤ 2) := hn
  simp only [wStep]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hn')]
  simp [hm, ha, hb, tokMove]

/-- Turn at the missing edge: a minor in mode `0` that is not stopped, does not see all `k`
agents and is blocked moves clockwise (`.cw`) and switches to mode `1`; `tokStart` restarts
the token count of the sweep on the current node. -/
theorem w_C {k : ℕ} {s : PSt} {v : View} (hn : ¬Stp s) (hm : s.mode = 0)
    (ha : v.agents ≠ k) (hb : v.blocked = true) :
    (wStep k s v).1.mode = 1 ∧ (wStep k s v).2 = .cw := by
  have hn' : ¬(s.nv ≠ 0 ∧ DW s.nv ≤ s.t ∧ s.mode ≤ 2) := hn
  simp only [wStep]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hn')]
  simp [hm, ha, hb, tokStart]

/-- Clockwise sweep: a minor in mode `1` that is not stopped and does not see all `k` agents
keeps mode `1` and moves clockwise (`.cw`), counting a token when it is not blocked. -/
theorem w_D {k : ℕ} {s : PSt} {v : View} (hn : ¬Stp s) (hm : s.mode = 1)
    (ha : v.agents ≠ k) : (wStep k s v).1.mode = 1 ∧ (wStep k s v).2 = .cw := by
  have hn' : ¬(s.nv ≠ 0 ∧ DW s.nv ≤ s.t ∧ s.mode ≤ 2) := hn
  simp only [wStep]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hn')]
  cases hb : v.blocked <;> simp [hm, ha, tokMove]

/-- Leaving the listening mode: a minor in mode `2` that is not stopped and is not in the
reception window `2 ≤ v.agents ∧ v.agents < k` resumes the counter-clockwise sweep (mode `0`,
move `.ccw`); `tokStart` restarts the token count. -/
theorem w_E {k : ℕ} {s : PSt} {v : View} (hn : ¬Stp s) (hm : s.mode = 2)
    (ha : ¬(2 ≤ v.agents ∧ v.agents < k)) :
    (wStep k s v).1.mode = 0 ∧ (wStep k s v).2 = .ccw := by
  have hn' : ¬(s.nv ≠ 0 ∧ DW s.nv ≤ s.t ∧ s.mode ≤ 2) := hn
  simp only [wStep]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hn')]
  simp only [hm]
  rw [ite_eq_right_of_eq_false _ _ (eq_false ha)]
  simp

/-- Informed majors stay informed: a mode `≠ 0` stays `≠ 0` in one `mStep` (mode `≥ 2` is kept
by `mStep_mode`, mode `1` goes to `tellStart` or stays). In `timing_sound` this gives `hmode`:
a major in mode `0` at round `t` was in mode `0` in every earlier round. -/
theorem m_mode_pos {k : ℕ} {s : PSt} {v : View} (h : s.mode ≠ 0) : (mStep k s v).1.mode ≠ 0 := by
  by_cases h2 : 2 ≤ s.mode
  · have := KnowsKT5GLockstep.mStep_mode k s v h2
    omega
  · have h1 : s.mode = 1 := by omega
    simp only [mStep, h1]
    split_ifs <;> simp [tellStart]

set_option maxHeartbeats 4000000 in
/-- **One step of an uninformed major that stays uninformed**: the move is `.cw`, the
"met in the previous round" latch becomes `decide (v.agents = k) && !s.mlp` (so it is `true`
exactly in the first round of a meeting), and
* if the latch is `true` the meeting is recorded: `lm = s.t`, `hl = true`, `ab = true`;
* otherwise `lm` and `hl` are kept and `ab` becomes `s.ab && (decide (s.t = 0) || v.blocked)`,
  the "blocked in every round since the meeting" flag that the timing rule `(t - lm) / 2`
  reads.
`timing_sound` uses this in `mst` and `hist` for the meeting history of the major. -/
theorem m0_step {k : ℕ} {s : PSt} {v : View} (hm : s.mode = 0) (h0 : (mStep k s v).1.mode = 0) :
    (mStep k s v).2 = .cw ∧
    (mStep k s v).1.mlp = (decide (v.agents = k) && !s.mlp) ∧
    ((decide (v.agents = k) && !s.mlp) = true →
      (mStep k s v).1.lm = s.t ∧ (mStep k s v).1.hl = true ∧ (mStep k s v).1.ab = true) ∧
    ((decide (v.agents = k) && !s.mlp) = false →
      (mStep k s v).1.lm = s.lm ∧ (mStep k s v).1.hl = s.hl ∧
      (mStep k s v).1.ab = (s.ab && (decide (s.t = 0) || v.blocked))) := by
  revert h0
  simp only [mStep, hm]
  split_ifs <;> simp_all [tellStart, tokStart, tokMove]

/-- The agent of rank `0` (the minor) steps by `wStep`. -/
theorem pS_w {k : ℕ} {s : PSt} {v : View} (h : s.rk = 0) : pStepS k s v = wStep k s v := by
  simp only [pStepS, h, ↓reduceIte]

/-- Every agent of rank `≠ 0` (a major) steps by `mStep`. -/
theorem pS_m {k : ℕ} {s : PSt} {v : View} (h : s.rk ≠ 0) : pStepS k s v = mStep k s v := by
  simp only [pStepS, h, ↓reduceIte]

/-- The blocked bit of the view is the blocked bit of the configuration. -/
theorem vb {n k : ℕ} (home : Fin k → ZMod n) (c : Conf n k ℕ) (j : Fin k) :
    (viewOf home c j).blocked = c.blocked j := rfl

/-- Clockwise move when `(p, p + 1)` is not the missing edge: `p` goes to `p + 1`. -/
theorem mr_cw {n : ℕ} {e : Option (ZMod n)} {p : ZMod n} (h : e ≠ some p) :
    moveResult .undirected e p .cw = p + 1 := by
  simp [moveResult, h]

/-- Counter-clockwise move on an undirected ring when `(p - 1, p)` is not the missing edge:
`p` goes to `p - 1`. -/
theorem mr_ccw {n : ℕ} {e : Option (ZMod n)} {p : ZMod n} (h : e ≠ some (p - 1)) :
    moveResult .undirected e p .ccw = p - 1 := by
  simp [moveResult, h]

/-- `1 ≤ j < n` makes `j` nonzero in `ZMod n`: the minor that walked `j` steps from `P` is not
back on `P`. -/
theorem zne {n j : ℕ} (h0 : 0 < j) (h1 : j < n) : ((j : ℕ) : ZMod n) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt h0 h1

/-- Meeting test: the view of agent `j` counts all `k` agents exactly when every agent is on
the node of `j`. -/
theorem ag_k {n k : ℕ} (home : Fin k → ZMod n) (c : Conf n k ℕ) (j : Fin k) :
    (viewOf home c j).agents = k ↔ ∀ l, c.pos l = c.pos j := by
  have h := Finset.card_filter_eq_iff (s := (Finset.univ : Finset (Fin k)))
    (p := fun l => c.pos l = c.pos j)
  rw [Finset.card_univ, Fintype.card_fin] at h
  simp only [viewOf, h, Finset.mem_univ, true_implies]

/-- An agent whose node no other agent occupies sees exactly one agent, itself. -/
theorem ag_one {n k : ℕ} (home : Fin k → ZMod n) (c : Conf n k ℕ) (w : Fin k)
    (h : ∀ l, l ≠ w → c.pos l ≠ c.pos w) : (viewOf home c w).agents = 1 := by
  simp only [viewOf]
  rw [Finset.card_eq_one]
  refine ⟨w, ?_⟩
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hl
    by_contra hne
    exact h l hne hl
  · rintro rfl
    rfl

/-- **One round of a run**: for agent `j` at round `r` the stored record at round `r + 1` is
`pStepS` applied to the decoded record and the view, its node is `moveResult .undirected (e r)`
applied to the old node, and its blocked bit is set when a real move did not change the node.
`run_inv` (decoding) composed with `KnowsKT5GLockstep.step_eqs`. -/
theorem stepR {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n} {rk mm : Fin k → ℕ}
    {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c) (r : ℕ) (j : Fin k) :
    PSt.dec ((c (r + 1)).st j) = (pStepS k (PSt.dec ((c r).st j)) (viewOf home (c r) j)).1 ∧
    (c (r + 1)).pos j = moveResult .undirected (e r) ((c r).pos j)
      (pStepS k (PSt.dec ((c r).st j)) (viewOf home (c r) j)).2 ∧
    (c (r + 1)).blocked j =
      decide ((pStepS k (PSt.dec ((c r).st j)) (viewOf home (c r) j)).2 ≠ .stay ∧
        moveResult .undirected (e r) ((c r).pos j)
          (pStepS k (PSt.dec ((c r).st j)) (viewOf home (c r) j)).2 = (c r).pos j) := by
  obtain ⟨s, h1, -⟩ := run_inv hs hc r j
  rw [h1, dec_enc]
  exact KnowsKT5GLockstep.step_eqs hc r j s h1

/-- The round counter `t` stored in the record of agent `j` at round `r` is `r`. -/
theorem tR {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n} {rk mm : Fin k → ℕ}
    {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c) (r : ℕ) (j : Fin k) :
    (PSt.dec ((c r).st j)).t = r := by
  obtain ⟨s, h1, h2⟩ := run_inv hs hc r j
  rw [h1, dec_enc]
  exact h2.1

/-- The rank stored in the record of agent `j` is `rk j` in every round. -/
theorem rkR {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n} {rk mm : Fin k → ℕ}
    {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c) (r : ℕ) (j : Fin k) :
    (PSt.dec ((c r).st j)).rk = rk j := by
  induction r with
  | zero => rw [KnowsKT5GLockstep.init_rec hc j]
  | succ r ih => rw [(stepR hs hc r j).1, KnowsKT5GLockstep.pStepS_rk, ih]

/-- **The timing rule**: a major in mode `0` at a meeting (`v.agents = k`, no meeting in the
previous round), blocked in every round since the previous meeting `lm` (`ab`, and blocked now),
with gap `t - lm > 2`, reads `(t - lm) / 2 = n`. -/
theorem timing_sound {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c) (t : ℕ) (i : Fin k)
    (hr : (PSt.dec ((c t).st i)).rk ≠ 0) (hm : (PSt.dec ((c t).st i)).mode = 0) (hnv : (PSt.dec ((c t).st i)).nv = 0)
    (ha : (viewOf home (c t) i).agents = k) (hp : (PSt.dec ((c t).st i)).mlp = false) (hl : (PSt.dec ((c t).st i)).hl = true)
    (hab : (PSt.dec ((c t).st i)).ab = true) (hb : t = 0 ∨ (viewOf home (c t) i).blocked = true) (hg : 2 < t - (PSt.dec ((c t).st i)).lm) :
    (t - (PSt.dec ((c t).st i)).lm) / 2 = n := by
  classical
  -- `nv = 0` and `mlp = false` at `t` are not needed
  clear hnv hp
  have hn3 : 3 ≤ n := hs.1
  have hk4 : 4 ≤ k := hs.2.1
  have : Fact (1 < n) := ⟨by omega⟩
  have one_ne : (1 : ZMod n) ≠ 0 := one_ne_zero
  -- the minor
  obtain ⟨w, hw⟩ : ∃ w : Fin k, rk w = 0 := by
    let f : Fin k → Fin k := fun j => ⟨rk j, hs.2.2.2.2.2 j⟩
    have hf : Function.Injective f := fun a b h =>
      hs.2.2.2.2.1 (by simpa [f] using congrArg Fin.val h)
    obtain ⟨w, hw⟩ := (Finite.injective_iff_surjective.1 hf) ⟨0, by omega⟩
    exact ⟨w, by simpa [f] using congrArg Fin.val hw⟩
  have hrkw : ∀ q, (PSt.dec ((c q).st w)).rk = 0 := fun q => (rkR hs hc q w).trans hw
  have hri : rk i ≠ 0 := by rw [← rkR hs hc t i]; exact hr
  have hrki : ∀ q, (PSt.dec ((c q).st i)).rk ≠ 0 := fun q => by rw [rkR hs hc q i]; exact hri
  have hmaj : ∀ j, j ≠ w → ∀ q, (PSt.dec ((c q).st j)).rk ≠ 0 := fun j hj q h =>
    hj (hs.2.2.2.2.1 (((rkR hs hc q j).symm.trans h).trans hw.symm))
  -- the major `i` is in mode `0` up to `t`
  have hmode : ∀ q, q ≤ t → (PSt.dec ((c q).st i)).mode = 0 := by
    have step : ∀ q, (PSt.dec ((c q).st i)).mode ≠ 0 →
        (PSt.dec ((c (q + 1)).st i)).mode ≠ 0 := by
      intro q h
      rw [(stepR hs hc q i).1, pS_m (hrki q)]
      exact m_mode_pos h
    have hd : ∀ d q, (PSt.dec ((c q).st i)).mode ≠ 0 →
        (PSt.dec ((c (q + d)).st i)).mode ≠ 0 := by
      intro d
      induction d with
      | zero => intro q h; exact h
      | succ d ih => intro q h; rw [← Nat.add_assoc]; exact step _ (ih q h)
    intro q hq
    by_contra h
    have h' := hd (t - q) q h
    rw [Nat.add_sub_cancel' hq] at h'
    exact h' hm
  have hlock : ∀ q, q ≤ t → ∀ j, j ≠ w → (c q).pos j = (c q).pos i := fun q hq j hj =>
    ((KnowsKT5GLockstep.majors_lockstep hs hc q i j (hrki q) (hmaj j hj q)
      (by simp [hmode q hq])).1).symm
  have agI : ∀ q, q ≤ t →
      ((viewOf home (c q) i).agents = k ↔ (c q).pos w = (c q).pos i) := by
    intro q hq
    rw [ag_k]
    constructor
    · intro h; exact h w
    · intro h l
      by_cases hl : l = w
      · rw [hl, h]
      · exact hlock q hq l hl
  have agW : ∀ q, q ≤ t →
      ((viewOf home (c q) w).agents = k ↔ (c q).pos w = (c q).pos i) := by
    intro q hq
    rw [ag_k]
    constructor
    · intro h; exact (h i).symm
    · intro h l
      by_cases hl : l = w
      · rw [hl]
      · rw [hlock q hq l hl, h]
  have agW1 : ∀ q, q ≤ t → (c q).pos w ≠ (c q).pos i →
      (viewOf home (c q) w).agents = 1 := by
    intro q hq h
    apply ag_one
    intro l hl
    rw [hlock q hq l hl]
    exact fun h' => h h'.symm
  -- one step of the major `i`
  have mst : ∀ q, q < t →
      (c (q + 1)).pos i = moveResult .undirected (e q) ((c q).pos i) .cw ∧
      (c (q + 1)).blocked i = decide (moveResult .undirected (e q) ((c q).pos i) .cw = (c q).pos i) ∧
      (PSt.dec ((c (q + 1)).st i)).mlp =
        (decide ((viewOf home (c q) i).agents = k) && !(PSt.dec ((c q).st i)).mlp) ∧
      ((decide ((viewOf home (c q) i).agents = k) && !(PSt.dec ((c q).st i)).mlp) = true →
        (PSt.dec ((c (q + 1)).st i)).lm = q ∧ (PSt.dec ((c (q + 1)).st i)).hl = true ∧
          (PSt.dec ((c (q + 1)).st i)).ab = true) ∧
      ((decide ((viewOf home (c q) i).agents = k) && !(PSt.dec ((c q).st i)).mlp) = false →
        (PSt.dec ((c (q + 1)).st i)).lm = (PSt.dec ((c q).st i)).lm ∧
          (PSt.dec ((c (q + 1)).st i)).hl = (PSt.dec ((c q).st i)).hl ∧
          (PSt.dec ((c (q + 1)).st i)).ab =
            ((PSt.dec ((c q).st i)).ab && (decide (q = 0) || (viewOf home (c q) i).blocked))) := by
    intro q hq
    obtain ⟨h1, h2, h3⟩ := stepR hs hc q i
    rw [pS_m (hrki q)] at h1 h2 h3
    have h0 : (mStep k (PSt.dec ((c q).st i)) (viewOf home (c q) i)).1.mode = 0 := by
      rw [← h1]; exact hmode (q + 1) hq
    obtain ⟨g1, g2, g3, g4⟩ := m0_step (hmode q hq.le) h0
    rw [g1] at h2 h3
    rw [tR hs hc q i] at g3 g4
    refine ⟨h2, ?_, ?_, ?_, ?_⟩
    · rw [h3]; exact decide_eq_decide.2 ⟨fun h => h.2, fun h => ⟨by decide, h⟩⟩
    · rw [h1, g2]
    · intro h; rw [h1]; exact g3 h
    · intro h; rw [h1]; exact g4 h
  -- the meeting history of `i`
  have hist : ∀ r, r ≤ t → (PSt.dec ((c r).st i)).hl = true →
      (PSt.dec ((c r).st i)).lm < r ∧
      (decide ((viewOf home (c (PSt.dec ((c r).st i)).lm) i).agents = k) &&
        !(PSt.dec ((c (PSt.dec ((c r).st i)).lm).st i)).mlp) = true ∧
      (∀ q, (PSt.dec ((c r).st i)).lm < q → q < r →
        (decide ((viewOf home (c q) i).agents = k) && !(PSt.dec ((c q).st i)).mlp) = false) ∧
      ((PSt.dec ((c r).st i)).ab = true → ∀ q, (PSt.dec ((c r).st i)).lm < q → q < r →
        (viewOf home (c q) i).blocked = true) := by
    intro r
    induction r with
    | zero =>
      intro _ h
      rw [KnowsKT5GLockstep.init_rec hc i] at h
      simp at h
    | succ r ih =>
      intro hr1 hhl
      obtain ⟨-, -, -, T, F⟩ := mst r (by omega)
      cases hml : (decide ((viewOf home (c r) i).agents = k) && !(PSt.dec ((c r).st i)).mlp)
      · obtain ⟨e1, e2, e3⟩ := F hml
        rw [e2] at hhl
        obtain ⟨a1, a2, a3, a4⟩ := ih (by omega) hhl
        rw [e1, e3]
        refine ⟨by omega, a2, ?_, ?_⟩
        · intro q h1 h2
          rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2 | h2
          · exact a3 q h1 h2
          · rw [h2]; exact hml
        · intro hab' q h1 h2
          rw [Bool.and_eq_true] at hab'
          rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2 | h2
          · exact a4 hab'.1 q h1 h2
          · have hq0 : r ≠ 0 := by omega
            rw [h2]
            simpa [hq0] using hab'.2
      · obtain ⟨e1, e2, e3⟩ := T hml
        rw [e1]
        refine ⟨by omega, hml, ?_, ?_⟩
        · intro q h1 h2; omega
        · intro _ q h1 h2; omega
  obtain ⟨hlt, hML0, hnoML, hblk⟩ := hist t le_rfl hl
  generalize hm0 : (PSt.dec ((c t).st i)).lm = m0 at hlt hML0 hnoML hblk hg ⊢
  have hblk' : ∀ q, m0 < q → q ≤ t → (c q).blocked i = true := by
    intro q h1 h2
    rcases Nat.lt_or_ge q t with h | h
    · exact hblk hab q h1 h
    · have hqt : q = t := by omega
      rw [hqt]
      rcases hb with h0 | h0
      · omega
      · exact h0
  -- the majors are frozen on their node from `m0` to `t`
  have froz : ∀ q, m0 ≤ q → q < t → e q = some ((c q).pos i) ∧ (c (q + 1)).pos i = (c q).pos i := by
    intro q h1 h2
    obtain ⟨p1, b1, -⟩ := mst q h2
    have hb1 : (c (q + 1)).blocked i = true := hblk' (q + 1) (by omega) (by omega)
    rw [b1, decide_eq_true_iff] at hb1
    refine ⟨?_, p1.trans hb1⟩
    by_contra hne
    rw [mr_cw hne] at hb1
    exact one_ne (by linear_combination hb1)
  obtain ⟨P, hP⟩ : ∃ P, P = (c m0).pos i := ⟨_, rfl⟩
  have posI : ∀ q, m0 ≤ q → q ≤ t → (c q).pos i = P := by
    have h : ∀ d, m0 + d ≤ t → (c (m0 + d)).pos i = P := by
      intro d
      induction d with
      | zero => intro _; exact hP.symm
      | succ d ih =>
        intro hd
        rw [← Nat.add_assoc, (froz (m0 + d) (by omega) (by omega)).2]
        exact ih (by omega)
    intro q h1 h2
    have h' := h (q - m0) (by omega)
    rwa [Nat.add_sub_cancel' h1] at h'
  have eP : ∀ q, m0 ≤ q → q < t → e q = some P := fun q h1 h2 => by
    rw [← posI q h1 h2.le]; exact (froz q h1 h2).1
  have hT : (c t).pos w = P := ((agI t le_rfl).1 ha).trans (posI t hlt.le le_rfl)
  -- the minor's mode invariant
  have minv : ∀ q, q ≤ t → Stp (PSt.dec ((c q).st w)) ∨
      ((PSt.dec ((c q).st w)).mode ≤ 2 ∧
        ((PSt.dec ((c q).st w)).mode = 2 ↔ (PSt.dec ((c q).st i)).mlp = true)) := by
    intro q
    induction q with
    | zero =>
      intro _
      right
      rw [KnowsKT5GLockstep.init_rec hc w, KnowsKT5GLockstep.init_rec hc i]
      simp [hw]
    | succ q ih =>
      intro hq
      have hwS := (stepR hs hc q w).1
      rw [pS_w (hrkw q)] at hwS
      rw [hwS]
      rcases ih (by omega) with hst | ⟨hle, hiff⟩
      · left; exact (w_stp hst).1
      · by_cases hst : Stp (PSt.dec ((c q).st w))
        · left; exact (w_stp hst).1
        · right
          obtain ⟨-, -, hmlp, -, -⟩ := mst q (by omega)
          rw [hmlp]
          have hAw := agW q (by omega)
          have hAi := agI q (by omega)
          have hA1 := agW1 q (by omega)
          generalize PSt.dec ((c q).st w) = sw at hst hle hiff ⊢
          generalize PSt.dec ((c q).st i) = si at hiff ⊢
          generalize viewOf home (c q) w = vw at hAw hA1 ⊢
          generalize viewOf home (c q) i = vi at hAi ⊢
          generalize (c q).pos w = pw at hAw hAi hA1
          generalize (c q).pos i = pi at hAw hAi hA1
          have hmo : sw.mode = 0 ∨ sw.mode = 1 ∨ sw.mode = 2 := by omega
          by_cases htog : pw = pi
          · have h1 := hAw.2 htog
            have h2 := hAi.2 htog
            rcases hmo with h | h | h
            · have hf : si.mlp = false := by
                cases hh : si.mlp
                · rfl
                · have := hiff.2 hh; omega
              rw [(w_A hst (Or.inl h) h1).1]
              simp [h2, hf]
            · have hf : si.mlp = false := by
                cases hh : si.mlp
                · rfl
                · have := hiff.2 hh; omega
              rw [(w_A hst (Or.inr h) h1).1]
              simp [h2, hf]
            · have hf : si.mlp = true := hiff.1 h
              rw [(w_E hst h (by omega)).1]
              simp [h2, hf]
          · have h1 := hA1 htog
            have h2 : vi.agents ≠ k := fun h => htog (hAi.1 h)
            rcases hmo with h | h | h
            · cases hb : vw.blocked
              · rw [(w_B hst h (by omega) hb).1]; simp [h2]
              · rw [(w_C hst h (by omega) hb).1]; simp [h2]
            · rw [(w_D hst h (by omega)).1]; simp [h2]
            · rw [(w_E hst h (by omega)).1]; simp [h2]
  -- one step of the minor
  have wst : ∀ q, PSt.dec ((c (q + 1)).st w) =
        (wStep k (PSt.dec ((c q).st w)) (viewOf home (c q) w)).1 ∧
      (c (q + 1)).pos w = moveResult .undirected (e q) ((c q).pos w)
        (wStep k (PSt.dec ((c q).st w)) (viewOf home (c q) w)).2 ∧
      (c (q + 1)).blocked w =
        decide ((wStep k (PSt.dec ((c q).st w)) (viewOf home (c q) w)).2 ≠ .stay ∧
          moveResult .undirected (e q) ((c q).pos w)
            (wStep k (PSt.dec ((c q).st w)) (viewOf home (c q) w)).2 = (c q).pos w) := by
    intro q
    have h := stepR hs hc q w
    rw [pS_w (hrkw q)] at h
    exact h
  -- a stopped minor stays
  have stpD : ∀ d q, Stp (PSt.dec ((c q).st w)) →
      Stp (PSt.dec ((c (q + d)).st w)) ∧ (c (q + d)).pos w = (c q).pos w := by
    intro d
    induction d with
    | zero => intro q h; exact ⟨h, rfl⟩
    | succ d ih =>
      intro q h
      obtain ⟨h1, h2⟩ := ih q h
      obtain ⟨g1, g2, -⟩ := wst (q + d)
      have hs' := w_stp (k := k) (v := viewOf home (c (q + d)) w) h1
      rw [← Nat.add_assoc]
      refine ⟨by rw [g1]; exact hs'.1, ?_⟩
      rw [g2, hs'.2]
      exact h2
  have contra : ∀ q, q ≤ t → Stp (PSt.dec ((c q).st w)) → (c q).pos w ≠ P → False := by
    intro q hq h hne
    have h' := stpD (t - q) q h
    rw [Nat.add_sub_cancel' hq] at h'
    exact hne (h'.2.symm.trans hT)
  -- round `m0`
  have hA0 : (viewOf home (c m0) i).agents = k := by
    rw [Bool.and_eq_true] at hML0
    exact of_decide_eq_true hML0.1
  have hmlp0 : (PSt.dec ((c m0).st i)).mlp = false := by
    rw [Bool.and_eq_true] at hML0
    simpa using hML0.2
  have hP0 : (c m0).pos w = P := ((agI m0 hlt.le).1 hA0).trans hP.symm
  -- round `m0 + 1`
  have hmlp1 : (PSt.dec ((c (m0 + 1)).st i)).mlp = true := by
    rw [(mst m0 hlt).2.2.1, hML0]
  have hpos1 : (c (m0 + 1)).pos w = P := by
    rw [(wst m0).2.1]
    have hmv : (wStep k (PSt.dec ((c m0).st w)) (viewOf home (c m0) w)).2 = .stay := by
      rcases minv m0 hlt.le with hst | ⟨hle, hiff⟩
      · exact (w_stp hst).2
      · by_cases hst : Stp (PSt.dec ((c m0).st w))
        · exact (w_stp hst).2
        · have h2 : (PSt.dec ((c m0).st w)).mode ≠ 2 := fun h => by
            have h' := hiff.1 h
            rw [hmlp0] at h'
            exact Bool.false_ne_true h'
          exact (w_A hst (by omega) ((agW m0 hlt.le).2 (hP0.trans hP))).2
    rw [hmv]
    exact hP0
  have hm2 : m0 + 2 < t := by omega
  -- round `m0 + 2`
  have hpos2 : (c (m0 + 2)).pos w = P - 1 ∧ (PSt.dec ((c (m0 + 2)).st w)).mode = 0 ∧
      (c (m0 + 2)).blocked w = false := by
    by_cases hst : Stp (PSt.dec ((c (m0 + 1)).st w))
    · exfalso
      have hp2 : (c (m0 + 2)).pos w = P := by
        rw [(stpD 1 (m0 + 1) hst).2, hpos1]
      have hA2 : (viewOf home (c (m0 + 2)) i).agents = k :=
        (agI (m0 + 2) hm2.le).2 (by rw [hp2, posI (m0 + 2) (by omega) hm2.le])
      have hml2 : (PSt.dec ((c (m0 + 2)).st i)).mlp = false := by
        rw [(mst (m0 + 1) (by omega)).2.2.1, hmlp1]; simp
      have h' := hnoML (m0 + 2) (by omega) hm2
      rw [hA2, hml2] at h'
      simp at h'
    · have hmode1 : (PSt.dec ((c (m0 + 1)).st w)).mode = 2 := by
        rcases minv (m0 + 1) (by omega) with h | ⟨_, hiff⟩
        · exact absurd h hst
        · exact hiff.2 hmlp1
      have hAw1 : (viewOf home (c (m0 + 1)) w).agents = k :=
        (agW (m0 + 1) (by omega)).2 (by rw [hpos1, posI (m0 + 1) (by omega) (by omega)])
      obtain ⟨r1, r2⟩ := w_E (k := k) hst hmode1 (by rw [hAw1]; omega)
      obtain ⟨s1, s2, s3⟩ := wst (m0 + 1)
      have he := eP (m0 + 1) (by omega) (by omega)
      have hmr : moveResult .undirected (e (m0 + 1)) ((c (m0 + 1)).pos w) .ccw = P - 1 := by
        rw [he, hpos1]
        apply mr_ccw
        intro h
        have h' := Option.some.inj h
        exact one_ne (by linear_combination h')
      refine ⟨?_, ?_, ?_⟩
      · rw [s2, r2, hmr]
      · rw [s1, r1]
      · rw [s3, r2, hmr, hpos1, decide_eq_false_iff_not]
        rintro ⟨-, h⟩
        exact one_ne (by linear_combination -h)
  -- the counter-clockwise walk
  have ccw : ∀ j, 1 ≤ j → j ≤ n - 1 → m0 + 1 + j ≤ t →
      (c (m0 + 1 + j)).pos w = P - (j : ZMod n) ∧ (PSt.dec ((c (m0 + 1 + j)).st w)).mode = 0 ∧
        (c (m0 + 1 + j)).blocked w = false := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro _ hj ht
      rcases Nat.eq_zero_or_pos j with h0 | hj0
      · subst h0
        have e1 : m0 + 1 + (0 + 1) = m0 + 2 := by omega
        have e2 : (((0 + 1 : ℕ)) : ZMod n) = 1 := by simp
        rw [e1, e2]
        exact hpos2
      · obtain ⟨p1, p2, p3⟩ := ih hj0 (by omega) (by omega)
        have hqt : m0 + 1 + j < t := by omega
        have hne : (c (m0 + 1 + j)).pos w ≠ P := by
          rw [p1]; intro h; exact zne (n := n) hj0 (by omega) (by linear_combination -h)
        have hst : ¬ Stp (PSt.dec ((c (m0 + 1 + j)).st w)) := fun h => contra _ hqt.le h hne
        have hag : (viewOf home (c (m0 + 1 + j)) w).agents ≠ k := fun h =>
          hne (((agW _ hqt.le).1 h).trans (posI _ (by omega) hqt.le))
        obtain ⟨r1, r2⟩ := w_B hst p2 hag (by rw [vb]; exact p3)
        obtain ⟨s1, s2, s3⟩ := wst (m0 + 1 + j)
        have he := eP (m0 + 1 + j) (by omega) hqt
        have hmr : moveResult .undirected (e (m0 + 1 + j)) ((c (m0 + 1 + j)).pos w) .ccw =
            P - ((j + 1 : ℕ) : ZMod n) := by
          rw [he, p1, mr_ccw]
          · push_cast; ring
          · intro h
            have h' := Option.some.inj h
            exact zne (n := n) (j := j + 1) (by omega) (by omega) (by push_cast; linear_combination h')
        have e1 : m0 + 1 + (j + 1) = m0 + 1 + j + 1 := by omega
        rw [e1]
        refine ⟨by rw [s2, r2, hmr], by rw [s1, r1], ?_⟩
        rw [s3, r2, hmr, p1, decide_eq_false_iff_not]
        rintro ⟨-, h⟩
        push_cast at h
        exact one_ne (by linear_combination -h)
  have hnt : m0 + n < t := by
    by_contra hcon
    have h1 := (ccw (t - m0 - 1) (by omega) (by omega) (by omega)).1
    rw [show m0 + 1 + (t - m0 - 1) = t by omega, hT] at h1
    exact zne (n := n) (j := t - m0 - 1) (by omega) (by omega) (by linear_combination h1)
  -- the turn at `P + 1`
  have hcast : ((n - 1 : ℕ) : ZMod n) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), ZMod.natCast_self, Nat.cast_one, zero_sub]
  obtain ⟨q1, q2, q3⟩ := ccw (n - 1) (by omega) le_rfl (by omega)
  rw [hcast, sub_neg_eq_add] at q1
  have e1 : m0 + 1 + (n - 1) = m0 + n := by omega
  rw [e1] at q1 q2 q3
  have hneP1 : P + 1 ≠ P := fun h => one_ne (by linear_combination h)
  have hst0 : ¬ Stp (PSt.dec ((c (m0 + n)).st w)) := fun h =>
    contra (m0 + n) hnt.le h (by rw [q1]; exact hneP1)
  have hag0 : (viewOf home (c (m0 + n)) w).agents ≠ k := fun h =>
    hneP1 (q1.symm.trans (((agW _ hnt.le).1 h).trans (posI _ (by omega) hnt.le)))
  obtain ⟨r1, r2⟩ := w_B hst0 q2 hag0 (by rw [vb]; exact q3)
  obtain ⟨s1, s2, s3⟩ := wst (m0 + n)
  have hmr : moveResult .undirected (e (m0 + n)) ((c (m0 + n)).pos w) .ccw = P + 1 := by
    rw [eP (m0 + n) (by omega) hnt, q1]
    simp [moveResult]
  have t1 : (c (m0 + n + 1)).pos w = P + 1 := by rw [s2, r2, hmr]
  have t2 : (PSt.dec ((c (m0 + n + 1)).st w)).mode = 0 := by rw [s1, r1]
  have t3 : (c (m0 + n + 1)).blocked w = true := by
    rw [s3, r2, hmr, q1]; simp
  have hnt1 : m0 + n + 1 < t := by
    rcases Nat.lt_or_ge (m0 + n + 1) t with h | h
    · exact h
    · exfalso
      rw [show m0 + n + 1 = t by omega, hT] at t1
      exact hneP1 t1.symm
  have hst1 : ¬ Stp (PSt.dec ((c (m0 + n + 1)).st w)) := fun h =>
    contra (m0 + n + 1) hnt1.le h (by rw [t1]; exact hneP1)
  have hag1 : (viewOf home (c (m0 + n + 1)) w).agents ≠ k := fun h =>
    hneP1 (t1.symm.trans (((agW _ hnt1.le).1 h).trans (posI _ (by omega) hnt1.le)))
  obtain ⟨r1', r2'⟩ := w_C hst1 t2 hag1 (by rw [vb]; exact t3)
  obtain ⟨s1', s2', -⟩ := wst (m0 + n + 1)
  have hmr' : moveResult .undirected (e (m0 + n + 1)) ((c (m0 + n + 1)).pos w) .cw = P + 1 + 1 := by
    rw [eP (m0 + n + 1) (by omega) hnt1, t1, mr_cw]
    intro h
    exact hneP1 (Option.some.inj h).symm
  -- the clockwise walk back
  have cw : ∀ j, 1 ≤ j → j ≤ n - 1 → m0 + n + 1 + j ≤ t →
      (c (m0 + n + 1 + j)).pos w = P + 1 + (j : ZMod n) ∧
        (PSt.dec ((c (m0 + n + 1 + j)).st w)).mode = 1 := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro _ hj ht
      rcases Nat.eq_zero_or_pos j with h0 | hj0
      · subst h0
        have e2 : m0 + n + 1 + (0 + 1) = m0 + n + 1 + 1 := by omega
        rw [e2]
        refine ⟨by rw [s2', r2', hmr']; push_cast; ring, by rw [s1', r1']⟩
      · obtain ⟨p1, p2⟩ := ih hj0 (by omega) (by omega)
        have hqt : m0 + n + 1 + j < t := by omega
        have hne : (c (m0 + n + 1 + j)).pos w ≠ P := by
          rw [p1]; intro h
          exact zne (n := n) (j := 1 + j) (by omega) (by omega) (by push_cast; linear_combination h)
        have hst : ¬ Stp (PSt.dec ((c (m0 + n + 1 + j)).st w)) := fun h => contra _ hqt.le h hne
        have hag : (viewOf home (c (m0 + n + 1 + j)) w).agents ≠ k := fun h =>
          hne (((agW _ hqt.le).1 h).trans (posI _ (by omega) hqt.le))
        obtain ⟨r1, r2⟩ := w_D hst p2 hag
        obtain ⟨s1, s2, -⟩ := wst (m0 + n + 1 + j)
        have e2 : m0 + n + 1 + (j + 1) = m0 + n + 1 + j + 1 := by omega
        rw [e2]
        refine ⟨?_, by rw [s1, r1]⟩
        rw [s2, r2, eP _ (by omega) hqt, p1, mr_cw]
        · push_cast; ring
        · intro h
          have h' := Option.some.inj h
          exact zne (n := n) (j := 1 + j) (by omega) (by omega) (by push_cast; linear_combination -h')
  have hge : m0 + 2 * n ≤ t := by
    by_contra hcon
    have h1 := (cw (t - m0 - n - 1) (by omega) (by omega) (by omega)).1
    rw [show m0 + n + 1 + (t - m0 - n - 1) = t by omega, hT] at h1
    exact zne (n := n) (j := 1 + (t - m0 - n - 1)) (by omega) (by omega)
      (by push_cast; linear_combination -h1)
  have hle : t ≤ m0 + 2 * n := by
    by_contra hcon
    have h1 := (cw (n - 1) (by omega) le_rfl (by omega)).1
    have h2 := (cw (n - 2) (by omega) (by omega) (by omega)).1
    have eQ : m0 + n + 1 + (n - 1) = (m0 + n + 1 + (n - 2)) + 1 := by omega
    rw [eQ, hcast] at h1
    have hp1 : (c (m0 + n + 1 + (n - 2) + 1)).pos w = P := by rw [h1]; ring
    have hp2 : (c (m0 + n + 1 + (n - 2))).pos w ≠ P := by
      rw [h2]; intro h
      exact zne (n := n) (j := 1 + (n - 2)) (by omega) (by omega) (by push_cast; linear_combination h)
    have hAQ : (viewOf home (c (m0 + n + 1 + (n - 2))) i).agents ≠ k := fun h =>
      hp2 (((agI _ (by omega)).1 h).trans (posI _ (by omega) (by omega)))
    have hml : (PSt.dec ((c (m0 + n + 1 + (n - 2) + 1)).st i)).mlp = false := by
      rw [(mst _ (by omega)).2.2.1]; simp [hAQ]
    have hA : (viewOf home (c (m0 + n + 1 + (n - 2) + 1)) i).agents = k :=
      (agI _ (by omega)).2 (by rw [hp1, posI _ (by omega) (by omega)])
    have h' := hnoML (m0 + n + 1 + (n - 2) + 1) (by omega) (by omega)
    rw [hA, hml] at h'
    simp at h'
  omega

end MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GTiming
