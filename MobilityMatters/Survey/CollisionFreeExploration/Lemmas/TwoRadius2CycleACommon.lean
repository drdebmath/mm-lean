module

public import MobilityMatters.Survey.CollisionFreeExploration.Shared.ObsExtra
public import MobilityMatters.Survey.CollisionFreeExploration.Shared.Actb
public import MobilityMatters.Survey.CollisionFreeExploration.Shared.PorttoSpec
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2BothCommon

@[expose] public section

/-!
# The radius-2 handshake when only the earlier robot has a safe node

Shared run facts for the safety and liveness arguments in hub tasks #568 and #571.
The geometry uses the entering-port priority of Papin et al. (2026), Definition 4.1, p. 5.
The observation and signalling transitions are those of `TwoRadius2Algo.r2Algo`.

| source | Lean name | status |
|---|---|---|
| `r2Algo` signal loop of the robot with no safe node | `sigB`, `actB`, `bstep`, `settleB` | PROVED |
| `r2Algo` first signal from the robot with no safe node | `cycleA_eventually_settles`, and with the bound of 13 rounds `cycleA_settles_within` | PROVED |

The observation and excursion facts (`obs_run`, `end_obs`, `CycInv`, `cyc_core`, `cyc_step`,
`cyc_settle`, `frozen_step` and the small transition facts) are stated and proved in
`TwoRadius2BothCommon`. This file imports it and only re-exports those names.
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2CycleACommon

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Run
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2SafeSet

export MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2BothCommon (sig_settle tr_stop stopped_mode active_of_mode active_succ entry_succ viewOf_entry CycInv cyc_core cyc_settle_core obs_run end_obs occ_eq cyc_step frozen_step cyc_settle count5)


/-! ## The agent without a safe node: observation, signal, settling -/

/-- The observation also keeps `ox`, `kind` and records the last view in `last`. -/
theorem obs_extra (w : CFInstance) (s : ℕ) (P : Fin w.k) (hact : Active w s P)
    (hm : (memAt w s P).mode = 2) (hc : (memAt w s P).cnt = 1) (hmv : (memAt w s P).moved = false) :
    ∀ k, k ≤ 4 → (memAt w (s + k) P).ox = (memAt w s P).ox ∧
      (memAt w (s + k) P).kind = (memAt w s P).kind ∧
      (0 < k → (memAt w (s + k) P).last = otherAt (viewOf w (s + k - 1) P))
  := ObsExtra.obs_extra w s P hact hm hc hmv

/-- If `portTo vw ws` returns `p`, then `p` is a port of the view and the one-step walk `[p]` is the same as `ws` on the view. -/
theorem portTo_spec (vw : View) (ws : List ℕ) (p : ℕ) (h : portTo vw ws = some p) :
    p < vw.deg ∧ vw.same [p] ws = true := by
  exact PorttoSpec.portTo_spec vw ws p h

/-- What the chosen signal satisfies on the view. -/
def KindSpec (vw : View) (wv ox : List ℕ) : Kind → Prop
  | .none => True
  | .free p => p < vw.deg ∧ vw.same [p] wv = false ∧ vw.same [p] ox = false
  | .intoBase p => p < vw.deg ∧ vw.same [p] wv = true
  | .intoX p => p < vw.deg ∧ vw.same [p] ox = true

/-- If none of the three port searches succeeds, there is no port. -/
theorem no_signal_port (vw : View) (wv ox : List ℕ)
    (hf : ∀ p < vw.deg, vw.same [p] wv = false → vw.same [p] ox = true)
    (hb : portTo vw wv = none) (hx : portTo vw ox = none) : vw.deg = 0 := by
  by_contra h
  have hp : 0 ∈ List.range vw.deg := List.mem_range.2 (Nat.pos_of_ne_zero h)
  unfold portTo at hb hx
  have hb0 := List.find?_eq_none.1 hb 0 hp
  have hx0 := List.find?_eq_none.1 hx 0 hp
  have hbf : vw.same [0] wv = false := by simpa using hb0
  have hf0 := hf 0 (List.mem_range.1 hp) hbf
  exact hx0 hf0

/-- The bookkeeping of a signalling round of an agent without a safe port, not away. -/
theorem sigB (N : ℕ) (m : Mem) (vw : View) (hsx : m.sx = none) (haw : m.away = false)
    (hfs : m.fSelf = false) :
    ∃ m3 : Mem, signalStep N m vw = signalAct m3 vw ∧ m3.mode = m.mode ∧ m3.moved = m.moved ∧
      m3.sx = none ∧ m3.wv = m.wv ∧ m3.away = false ∧ m3.fSelf = false ∧ m3.last = m.last ∧
      m3.fOther = (m.fOther || !(occAt vw m.wv)) ∧
      m3.ox = (if (otherAt vw).isSome ∧ otherAt vw ≠ some m.wv then otherAt vw else m.ox) ∧
      (m3.kind = m.kind ∨ (m.kind = .none ∧ m3.fOther = true ∧ m3.ox.isSome ∧
        KindSpec vw m.wv (m3.ox.getD []) m3.kind)) ∧
      (m.kind ≠ .none → m3.kind = m.kind) ∧
      (0 < vw.deg → m3.fOther = true → m3.ox.isSome → m3.kind ≠ .none) := by
  unfold signalStep
  simp only [hsx, haw, hfs, Bool.or_false, Bool.false_and, Bool.false_eq_true, ite_false,
    Bool.not_false, Option.isNone_none, Bool.true_and, ite_true]
  refine ⟨_, rfl, ?_⟩
  by_cases h1 : ((otherAt vw).isSome && decide (otherAt vw ≠ some m.wv)) = true
  all_goals simp only [h1, ite_true, ite_false, Bool.false_eq_true]
  all_goals split
  all_goals (try split)
  all_goals (try split)
  all_goals (try split)
  all_goals (try (rename_i hf; have hf1 := List.find?_some hf; have hf2 := List.mem_of_find?_eq_some hf))
  all_goals simp_all [KindSpec]
  all_goals (try exact portTo_spec _ _ _ ‹portTo _ _ = some _›)
  all_goals first | exact no_signal_port vw _ _ (by assumption) (by assumption) (by assumption) | aesop

/-- The action of a signalling round of an agent without a safe port, not away. -/
theorem actB (m3 : Mem) (vw : View) (hsx : m3.sx = none) (haw : m3.away = false) :
    ((signalAct m3 vw).2 = .stay ∧
      (signalAct m3 vw).1 = { m3 with cnt := m3.cnt + 1, last := otherAt vw }) ∨
    ∃ p, (signalAct m3 vw).2 = .move p ∧
      (signalAct m3 vw).1 = { m3 with cnt := m3.cnt + 1, last := otherAt vw, away := true } ∧
      (m3.kind = .free p ∨ (m3.kind = .intoBase p ∧ otherAt vw = m3.ox ∧ m3.last = some m3.wv) ∨
        (m3.kind = .intoX p ∧ otherAt vw = some m3.wv ∧ m3.last = m3.ox)) := by
  exact Actb.actB m3 vw hsx haw

/-- The signal of the agent without a safe node, on the graph: `free` to a neighbour of `v` other
than `u` and `x`, `intoBase` into `u`, `intoX` into `x`. -/
def KOK (g : CFGraph) (v u x : Fin g.n) : Kind → Prop
  | .none => True
  | .free p => p < g.deg v ∧ g.nbr v p ≠ u ∧ g.nbr v p ≠ x
  | .intoBase p => p < g.deg v ∧ g.nbr v p = u
  | .intoX p => p < g.deg v ∧ g.nbr v p = x

/-- The memory `m` the signalling round `r` of `B` (no safe node, on its base `v`) starts from. -/
def BI (w : CFInstance) (T r : ℕ) (B : Fin w.k) (m : Mem) (wvB : List ℕ) (u v x : Fin w.g.n) :
    Prop :=
  m.mode = 3 ∧ m.moved = false ∧ m.sx = none ∧ m.wv = wvB ∧ m.away = false ∧ m.fSelf = false ∧
    m.last = otherAt (viewOf w (r - 1) B) ∧
    (∀ ws, m.ox = some ws → ws.length ≤ 2 ∧ w.g.endNode v ws = some x) ∧
    (m.ox.isSome → T + 8 ≤ r) ∧
    (m.kind ≠ .none → m.fOther = true ∧ m.ox.isSome) ∧ KOK w.g v u x m.kind

/-- Memory and action constraints when the robot without a safe node waits for one more round. -/
structure WaitRound (m next : Mem) (vw : View) : Prop where
  keepKind : m.kind ≠ .none → next.kind = m.kind
  recordOx : next.ox = if (otherAt vw).isSome ∧ otherAt vw ≠ some m.wv then otherAt vw else m.ox
  chooseKind : 0 < vw.deg → occAt vw m.wv = false → (otherAt vw).isSome →
    otherAt vw ≠ some m.wv → next.kind ≠ .none
  waits : match next.kind with
    | .none => True
    | .free _ => False
    | .intoBase _ => ¬ (otherAt vw = next.ox ∧ m.last = some m.wv)
    | .intoX _ => ¬ (otherAt vw = some m.wv ∧ m.last = next.ox)

/-- **One signalling round of `B`** on its base `v` (no safe node): it stays (and the invariant
holds at the next round) or signals, into a neighbour other than `u` and `x`, into `u` while `A`
has just left it for `x`, or into `x` while `A` has just come back to `u`. -/
theorem bstep (w : CFInstance) (hk : w.k = 2) (T r : ℕ) (A B : Fin w.k)
    (hAB : A ≠ B) (u v x : Fin w.g.n) (wvB : List ℕ) (hwl : wvB.length ≤ 2)
    (hwe : w.g.endNode v wvB = some u)
    (hact : Active w r B) (hBr : (st w r B).pos = v) (hBr1 : (st w (r - 1) B).pos = v)
    (hAr : (st w r A).pos = u ∨ ((st w r A).pos = x ∧ T + 7 ≤ r))
    (hou : (st w r A).pos = u → otherAt (viewOf w r B) = some wvB)
    (m : Mem)
    (htr : tr w.bound (memAt w r B) (viewOf w r B) = signalStep w.bound m (viewOf w r B))
    (hI : BI w T r B m wvB u v x) :
    (Active w (r + 1) B ∧ (st w (r + 1) B).pos = v ∧
      BI w T (r + 1) B (memAt w (r + 1) B) wvB u v x ∧
      WaitRound m (memAt w (r + 1) B) (viewOf w r B)) ∨
    ∃ p, p < w.g.deg v ∧ Active w (r + 1) B ∧ (st w (r + 1) B).pos = w.g.nbr v p ∧
      (st w (r + 1) B).entry = some (w.g.back v p) ∧
      (memAt w (r + 1) B).mode = 3 ∧ (memAt w (r + 1) B).moved = false ∧
      (memAt w (r + 1) B).sx = none ∧ (memAt w (r + 1) B).away = true ∧
      (memAt w (r + 1) B).fOther = true ∧ T + 7 ≤ r ∧
      ((w.g.nbr v p ≠ u ∧ w.g.nbr v p ≠ x) ∨
        (w.g.nbr v p = u ∧ (st w r A).pos = x ∧ (st w (r - 1) A).pos = u) ∨
        (w.g.nbr v p = x ∧ (st w r A).pos = u ∧ (st w (r - 1) A).pos = x)) := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11⟩ := hI
  set vw := viewOf w r B with hvw
  obtain ⟨m3, hs, j1, j2, j3, j4, j5, j6, j7, j8, j9, j10, j11, j12⟩ := sigB w.bound m vw i3 i5 i6
  rw [hs] at htr
  have hmem : memAt w (r + 1) B = (signalAct m3 vw).1 :=
    (memAt_succ_active w r B hact).trans (congrArg Prod.fst htr)
  have hpos' : (st w (r + 1) B).pos = w.g.after v (signalAct m3 vw).2 := by
    rw [← hBr]; exact (pos_succ_active w r B hact).trans (by rw [htr])
  have hent' := entry_succ w r B hact
  rw [htr] at hent'
  -- the walk the view shows to `A`
  have hoA : ∀ ws, otherAt vw = some ws →
      ws.length ≤ 2 ∧ w.g.endNode v ws = some (st w r A).pos := by
    intro ws h
    have := otherAt_viewOf_some w r B A hk hAB ws h
    rw [hBr] at this; exact this
  -- the recorded excursion node
  have hox : ∀ ws, m3.ox = some ws → ws.length ≤ 2 ∧ w.g.endNode v ws = some x := by
    intro ws h
    rw [j9] at h
    split_ifs at h with hc
    · obtain ⟨hl, he⟩ := hoA ws h
      refine ⟨hl, ?_⟩
      rcases hAr with hu | ⟨hx, -⟩
      · exact absurd (hou hu) (by rw [i4] at hc; exact hc.2)
      · rw [he, hx]
    · exact i8 ws h
  have hoxT : m3.ox.isSome → T + 7 ≤ r := by
    intro h
    rw [j9] at h
    split_ifs at h with hc
    · rcases hAr with hu | ⟨-, h7⟩
      · exact absurd (hou hu) (by rw [i4] at hc; exact hc.2)
      · exact h7
    · have := i9 h; omega
  -- the kind of `m3` on the graph
  have hdeg : vw.deg = w.g.deg v := by rw [hvw, ← hBr]; rfl
  have hsame : ∀ p, p < w.g.deg v → ∀ ws (y : Fin w.g.n), ws.length ≤ 2 →
      w.g.endNode v ws = some y → (vw.same [p] ws = true ↔ w.g.nbr v p = y) := by
    intro p hp ws y hl he
    rw [hvw, same_viewOf, hBr, endNode_one _ _ p hp, he]
    constructor
    · rintro ⟨-, -, z, h1, h2⟩
      exact (Option.some.inj h1).trans (Option.some.inj h2).symm
    · intro h; exact ⟨by simp, hl, y, by rw [h], rfl⟩
  have hk3 : KOK w.g v u x m3.kind ∧ (m3.kind ≠ .none → m3.fOther = true ∧ m3.ox.isSome) := by
    rcases j10 with h | ⟨-, hf, hs, hK⟩
    · rw [h]
      refine ⟨i11, fun hne => ?_⟩
      obtain ⟨a1, a2⟩ := i10 hne
      refine ⟨by rw [j8, a1]; rfl, ?_⟩
      rw [j9]; split_ifs with hc
      · exact hc.1
      · exact a2
    · refine ⟨?_, fun _ => ⟨hf, hs⟩⟩
      obtain ⟨ws, hws⟩ := Option.isSome_iff_exists.1 hs
      obtain ⟨hl, he⟩ := hox ws hws
      rw [hws, Option.getD_some, i4] at hK
      revert hK
      cases m3.kind with
      | none => intro _; trivial
      | free p =>
        rintro ⟨hp1, hp2, hp3⟩
        rw [hdeg] at hp1
        refine ⟨hp1, fun h => ?_, fun h => ?_⟩
        · have := (hsame p hp1 wvB u hwl hwe).2 h; rw [this] at hp2; exact absurd hp2 (by simp)
        · have := (hsame p hp1 ws x hl he).2 h; rw [this] at hp3; exact absurd hp3 (by simp)
      | intoBase p =>
        rintro ⟨hp1, hp2⟩
        rw [hdeg] at hp1
        exact ⟨hp1, (hsame p hp1 wvB u hwl hwe).1 hp2⟩
      | intoX p =>
        rintro ⟨hp1, hp2⟩
        rw [hdeg] at hp1
        exact ⟨hp1, (hsame p hp1 ws x hl he).1 hp2⟩
  rcases actB m3 vw j3 j5 with ⟨ha, hm⟩ | ⟨p, ha, hm, hkind⟩
  · left
    refine ⟨active_succ w r B hact (by rw [htr, ha]; simp), by rw [hpos', ha]; rfl, ?_⟩
    rw [hmem, hm]
    refine ⟨⟨by rw [j1, i1], by rw [j2, i2], j3, by rw [j4, i4], j5, j6,
      by rw [show r + 1 - 1 = r by omega], hox, fun h => by have := hoxT h; omega, hk3.2, hk3.1⟩,
      ⟨j11, j9, ?_, ?_⟩⟩
    · intro hd hoff hs hne
      exact j12 hd (by simp [j8, hoff]) (by rw [j9, ite_eq_left (show _ from ⟨hs, hne⟩)]; exact hs)
    · change match m3.kind with
        | .none => True
        | .free _ => False
        | .intoBase _ => ¬ (otherAt vw = m3.ox ∧ m.last = some m.wv)
        | .intoX _ => ¬ (otherAt vw = some m.wv ∧ m.last = m3.ox)
      cases h : m3.kind with
      | none => trivial
      | free p => simp [signalAct, j3, j5, h] at ha
      | intoBase p =>
        rw [← j7, ← j4]
        intro hmove
        simp [signalAct, j3, j5, h, hmove] at ha
      | intoX p =>
        rw [← j7, ← j4]
        intro hmove
        simp [signalAct, j3, j5, h, hmove] at ha
  · right
    have hne : m3.kind ≠ .none := by rcases hkind with h | ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> simp
    obtain ⟨hf3, hs3⟩ := hk3.2 hne
    have hT7 := hoxT hs3
    have hpd : p < w.g.deg v := by
      have := hk3.1
      rcases hkind with h | ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at this <;> exact this.1
    refine ⟨p, hpd, active_succ w r B hact (by rw [htr, ha]; simp), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hT7, ?_⟩
    · rw [hpos', ha]; simp [CFGraph.after, hpd]
    · rw [hent', ha]; simp [hBr, hpd]
    · rw [hmem, hm]; simp [j1, i1]
    · rw [hmem, hm]; simp [j2, i2]
    · rw [hmem, hm]; simp [j3]
    · rw [hmem, hm]
    · rw [hmem, hm]; simp [hf3]
    · obtain ⟨ws, hws⟩ := Option.isSome_iff_exists.1 hs3
      obtain ⟨hl, he⟩ := hox ws hws
      have hK := hk3.1
      have hlast : ∀ ws', m3.last = some ws' →
          w.g.endNode v ws' = some (st w (r - 1) A).pos := by
        intro ws' h
        rw [j7, i7] at h
        have := (otherAt_viewOf_some w (r - 1) B A hk hAB ws' h).2
        rwa [hBr1] at this
      rcases hkind with h | ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩
      · rw [h] at hK; exact Or.inl hK.2
      · rw [h] at hK
        refine Or.inr (Or.inl ⟨hK.2, ?_, ?_⟩)
        · rw [hws] at h1
          have := (hoA ws h1).2; rw [he] at this; exact (Option.some.inj this).symm
        · have := hlast _ (by rw [h2, j4, i4]); rw [hwe] at this
          exact (Option.some.inj this).symm
      · rw [h] at hK
        refine Or.inr (Or.inr ⟨hK.2, ?_, ?_⟩)
        · rw [j4, i4] at h1
          have := (hoA wvB h1).2; rw [hwe] at this; exact (Option.some.inj this).symm
        · rw [hws] at h2
          have := hlast _ h2; rw [he] at this; exact (Option.some.inj this).symm

/-- A robot that sees the full excursion cannot wait at every round of it. -/
theorem cannot_wait_excursion (m0 m1 m2 m3 : Mem) (vw0 vw1 vw2 : View) (wv ox : List ℕ)
    (hdeg : 0 < vw0.deg) (hoff : occAt vw0 m0.wv = false) (hd : ox ≠ wv)
    (hw0 : m0.wv = wv) (hw1 : m1.wv = wv) (hw2 : m2.wv = wv)
    (hl0 : m0.last = some wv) (hl2 : m2.last = some ox)
    (hv0 : otherAt vw0 = some ox) (hv1 : otherAt vw1 = some ox)
    (hv2 : otherAt vw2 = some wv)
    (h0 : WaitRound m0 m1 vw0) (h1 : WaitRound m1 m2 vw1) (h2 : WaitRound m2 m3 vw2) :
    False := by
  have hk1 := h0.chooseKind hdeg hoff (by rw [hv0]; rfl) (by simpa [hv0, hw0] using hd)
  have hx1 : m1.ox = some ox := by simp [h0.recordOx, hv0, hw0, hd]
  have ha := h0.waits
  cases hkind : m1.kind with
  | none => exact hk1 hkind
  | free p => simp [hkind] at ha
  | intoBase p =>
    rw [hkind] at ha
    exact ha ⟨hv0.trans hx1.symm, hl0.trans (congrArg some hw0.symm)⟩
  | intoX p =>
    have hk2 := (h1.keepKind hk1).trans hkind
    have hk3 := (h2.keepKind (by rw [hk2]; simp)).trans hk2
    have hx2 : m2.ox = some ox := by simp [h1.recordOx, hv1, hw1, hd]
    have hx3 : m3.ox = some ox := by simp [h2.recordOx, hv2, hw2, hx2]
    have ha2 := h2.waits
    rw [hk3] at ha2
    exact ha2 ⟨hv2.trans (congrArg some hw2.symm), hl2.trans hx3.symm⟩

/-- **The settling of `B`** one round after its signal: it returns by its entry port. -/
theorem settleB (w : CFInstance) (hp : w.g.PortsOk) (d : ℕ) (B : Fin w.k) (v : Fin w.g.n)
    (p : ℕ) (hpd : p < w.g.deg v) (hact : Active w d B) (hpos : (st w d B).pos = w.g.nbr v p)
    (hent : (st w d B).entry = some (w.g.back v p)) (h3 : (memAt w d B).mode = 3)
    (hmv : (memAt w d B).moved = false) (hsx : (memAt w d B).sx = none)
    (haw : (memAt w d B).away = true) (hfo : (memAt w d B).fOther = true) :
    Active w (d + 1) B ∧ (memAt w (d + 1) B).mode = 4 ∧ (memAt w (d + 1) B).cnt = 1 ∧
      (memAt w (d + 1) B).away = false ∧ (st w (d + 1) B).pos = v := by
  have htr := tr_sig w.bound _ (viewOf w d B) h3 hmv
  have key : (signalStep w.bound (memAt w d B) (viewOf w d B)).1.mode = 4 ∧
      (signalStep w.bound (memAt w d B) (viewOf w d B)).1.cnt = 1 ∧
      (signalStep w.bound (memAt w d B) (viewOf w d B)).1.away = false ∧
      (signalStep w.bound (memAt w d B) (viewOf w d B)).2 =
        .move ((viewOf w d B).entry.getD 0) := by
    unfold signalStep
    simp [hsx, haw, hfo, settleStep]
  obtain ⟨k1, k2, k3, k4⟩ := key
  have hback := hp.1 v p hpd
  refine ⟨active_succ w d B hact (by rw [htr, k4]; simp), ?_, ?_, ?_, ?_⟩
  · rw [memAt_succ_active w d B hact, htr, k1]
  · rw [memAt_succ_active w d B hact, htr, k2]
  · rw [memAt_succ_active w d B hact, htr, k3]
  · rw [pos_succ_active w d B hact, htr, k4]
    simp only [CFGraph.after, viewOf_entry, hent, Option.getD_some, hpos]
    rw [ite_eq_left hback.1]; exact hback.2.1

/-- `B` is on `v` at round `r`, about to run a signalling round from a memory satisfying `BI`. -/
def PreB (w : CFInstance) (T r : ℕ) (B : Fin w.k) (wvB : List ℕ) (u v x : Fin w.g.n) : Prop :=
  Active w r B ∧ (st w r B).pos = v ∧ ∃ m : Mem,
    tr w.bound (memAt w r B) (viewOf w r B) = signalStep w.bound m (viewOf w r B) ∧
    BI w T r B m wvB u v x

/-- The signalling prefix of B before its first departure; after the end-observation round,
the virtual signalling memory is the actual memory. -/
def BPrefix (w : CFInstance) (T start n : ℕ) (B : Fin w.k) (wvB : List ℕ) (u v x : Fin w.g.n) :
    Prop :=
  ∀ j, j ≤ n → PreB w T (start + j) B wvB u v x ∧
    (0 < j → BI w T (start + j) B (memAt w (start + j) B) wvB u v x)

/-- `B` signals in round `r` (the right disjunct of `bstep`). -/
def BMoved (w : CFInstance) (T r : ℕ) (A B : Fin w.k) (u v x : Fin w.g.n) : Prop :=
  ∃ p, p < w.g.deg v ∧ Active w (r + 1) B ∧ (st w (r + 1) B).pos = w.g.nbr v p ∧
      (st w (r + 1) B).entry = some (w.g.back v p) ∧
      (memAt w (r + 1) B).mode = 3 ∧ (memAt w (r + 1) B).moved = false ∧
      (memAt w (r + 1) B).sx = none ∧ (memAt w (r + 1) B).away = true ∧
      (memAt w (r + 1) B).fOther = true ∧ T + 7 ≤ r ∧
      ((w.g.nbr v p ≠ u ∧ w.g.nbr v p ≠ x) ∨
        (w.g.nbr v p = u ∧ (st w r A).pos = x ∧ (st w (r - 1) A).pos = u) ∨
        (w.g.nbr v p = x ∧ (st w r A).pos = u ∧ (st w (r - 1) A).pos = x))

/-- The memory `endObs` hands to the first signalling round of an agent without a safe port. -/
def bEnd (m : Mem) (wv : List ℕ) : Mem :=
  { m with
    mode := 3, cnt := 0, wv := wv, sx := none, wvx := [],
    fOther := m.seen.any (fun o => o ≠ some wv), fSelf := false, away := false }

/-- The first signal from B brings both robots to settling at most 13 rounds after `TB`, with
distinct positions beforehand. -/
theorem cycleA_settles_within (w : CFInstance) (hw : WellFormed axes_two_radius_2 w)
    (T TB r0 : ℕ) (A B : Fin w.k) (hAB : A ≠ B) (hd : (st w T A).pos ≠ (st w T B).pos)
    (hnear : Near w.g (st w T A).pos (st w T B).pos)
    (hA : (memAt w T A).mode = 2 ∧ (memAt w T A).cnt = 1 ∧
      (memAt w T A).seen = [otherAt (viewOf w T A)] ∧
      (memAt w T A).last = otherAt (viewOf w T A) ∧
      (memAt w T A).moved = false ∧ (memAt w T A).ox = none ∧ (memAt w T A).kind = .none)
    (hr0 : (r0 = T ∧ TB = T) ∨ (T ≤ r0 ∧ TB = r0 + 1))
    (hBpos : ∀ r, T ≤ r → r ≤ TB → (st w r B).pos = (st w T B).pos)
    (hB : (memAt w TB B).mode = 2 ∧ (memAt w TB B).cnt = 1 ∧
      (memAt w TB B).seen = [otherAt (viewOf w r0 B)] ∧
      (memAt w TB B).last = otherAt (viewOf w r0 B) ∧
      (memAt w TB B).moved = false ∧ (memAt w TB B).ox = none ∧ (memAt w TB B).kind = .none)
    (hSA : ∃ x, SafeNode w.g (st w T A).pos (st w T B).pos x)
    (hSB : ∀ x, ¬ SafeNode w.g (st w T B).pos (st w T A).pos x) :
    ∃ s, T < s ∧ s ≤ TB + 13 ∧ (∀ t, T ≤ t → t < s → (st w t A).pos ≠ (st w t B).pos) ∧
      (Active w s A ∧ Active w s B ∧
        (memAt w s A).mode = 4 ∧ (memAt w s A).cnt = 1 ∧ (memAt w s A).away = false ∧
        (memAt w s B).mode = 4 ∧ (memAt w s B).cnt = 1 ∧ (memAt w s B).away = false ∧
        (st w s A).pos = (st w T A).pos ∧ (st w s B).pos = (st w T B).pos) := by
  have hk : w.k = 2 := hw.2.2.2.1.1
  have hp : w.g.PortsOk := hw.1
  have hBA : B ≠ A := Ne.symm hAB
  obtain ⟨a1, a2, a3, -, a5, -, -⟩ := hA
  obtain ⟨b1, b2, b3, -, b5, b6, b7⟩ := hB
  have hTB : T ≤ TB := by omega
  have hactA : Active w T A := active_of_mode w T A (by rw [a1]; decide) (by rw [a1]; decide)
  have hactB : Active w TB B := active_of_mode w TB B (by rw [b1]; decide) (by rw [b1]; decide)
  have obsA := obs_run w T A hactA a1 a2 a5
  have obsB := obs_run w TB B hactB b1 b2 b5
  set u := (st w T A).pos with hu
  set v := (st w T B).pos with hv
  have hposA4 : ∀ k, k ≤ 4 → (st w (T + k) A).pos = u := fun k hk4 => (obsA k hk4).2.2.2.2.2.1
  -- `B` on its base up to round `TB + 4`
  have hB4 : ∀ r, T ≤ r → r ≤ TB + 4 → (st w r B).pos = v := by
    intro r h1 h2
    by_cases h : r ≤ TB
    · exact hBpos r h1 h
    · have hps := (obsB (r - TB) (by omega)).2.2.2.2.2.1
      rw [show TB + (r - TB) = r by omega] at hps
      rw [hps]; exact hBpos TB hTB le_rfl
  -- the walks to the other base
  obtain ⟨wvA, hoA⟩ := Option.isSome_iff_exists.1
    ((otherAt_viewOf_isSome_iff w T A B hk hBA).2 hnear)
  obtain ⟨hwlA, hweA⟩ := otherAt_viewOf_some w T A B hk hBA wvA hoA
  obtain ⟨wvB, hoB⟩ := Option.isSome_iff_exists.1
    ((otherAt_viewOf_isSome_iff w T B A hk hAB).2 (near_symm w.g hp hnear))
  obtain ⟨hwlB, hweB⟩ := otherAt_viewOf_some w T B A hk hAB wvB hoB
  have baseViewB : ∀ q, (st w q B).pos = v → (st w q A).pos = u →
      otherAt (viewOf w q B) = some wvB := by
    intro q hqB hqA
    rw [← hoB]
    apply otherAt_congr
    intro i
    by_cases hi : i = A
    · rw [hi, hqA]
    · rw [other_eq w hk hBA hi, hqB]
  -- `A` ends its observation
  have hseenA : ∀ o ∈ (memAt w (T + 4) A).seen, o = some wvA := by
    rw [(obsA 4 le_rfl).2.2.2.2.1, a3]
    intro o ho
    simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_range] at ho
    rcases ho with rfl | ⟨j, hj, rfl⟩
    · exact hoA
    · rw [← hoA]
      apply otherAt_congr
      intro i
      by_cases hi : i = A
      · rw [hi, hposA4 j (by omega)]
      · rw [other_eq w hk hBA hi, hB4 (T + j) (by omega) (by omega)]
  have hlenA : (memAt w (T + 4) A).seen.length = 5 := by
    rw [(obsA 4 le_rfl).2.2.2.2.1, a3]; simp
  have hmajA : majority (memAt w (T + 4) A).seen = some wvA := by
    apply majority_eq _ _ (by omega)
    rw [List.count_eq_length.2 (fun b hb => (hseenA b hb).symm), hlenA]; omega
  obtain ⟨oa1, oa2, oa3, oa4, -, -, -⟩ := obsA 4 le_rfl
  obtain ⟨pA, hpdA, hsA, wvxA, hxlA, hxeA, mA, htrA, m3, m0, mmv, msx, mwv, mwvx, mfs, maw, mfo⟩ :=
    end_obs w hp (T + 4) A (memAt w (T + 4) A) oa2 oa3 oa4 u v (hposA4 4 le_rfl) wvA hmajA hwlA
      hweA hSA
  set xA := w.g.nbr u pA with hxA
  have C5 : CycInv w (T + 4 + 1) A (0 + 1) u xA pA wvA wvxA (false || !decide ((st w (T + 4) B).pos = v)) :=
    cyc_core w hp (T + 4) A mA oa1 htrA 0 u xA pA hpdA rfl wvA wvxA false m3 m0 mmv msx mwv mwvx
      (by rw [mfs]; decide) (by rw [maw]; decide) (mfo hseenA) (by simp [hposA4 4 le_rfl])
      (by intro h; simp at h) _
      (by rw [ite_eq_right (by decide), occ_eq w hk (T + 4) A B hBA wvA v hwlA
        (by rw [hposA4 4 le_rfl]; exact hweA)]) (by simp)
  rw [hB4 (T + 4) (by omega) (by omega)] at C5
  simp only [decide_true, Bool.not_true, Bool.or_false] at C5
  -- `A`'s excursion while `B` is on its base
  have Ainv : ∀ n, (∀ r, T ≤ r → r ≤ T + 4 + n → (st w r B).pos = v) →
      CycInv w (T + 5 + n) A (n + 1) u xA pA wvA wvxA false := by
    intro n
    induction n with
    | zero => intro _; exact C5
    | succ n ih =>
      intro hBn
      exact frozen_step w hk hp (T + 5 + n) A B hBA (n + 1) u xA v pA hpdA rfl wvA wvxA hwlA
        hweA hxlA hxeA (ih (fun r h1 h2 => hBn r h1 (by omega))) (hBn _ (by omega) (by omega))
  have hxAu : xA ≠ u := hp.2.1 u pA hpdA
  have posA : ∀ r, T ≤ r → (∀ r', T ≤ r' → r' < r → (st w r' B).pos = v) →
      (st w r A).pos = if T + 4 ≤ r ∧ 3 ≤ (r - (T + 4)) % 5 then xA else u := by
    intro r h1 hBr
    by_cases h4 : r ≤ T + 4
    · rw [ite_eq_right (by omega)]
      have := hposA4 (r - T) (by omega)
      rwa [show T + (r - T) = r by omega] at this
    · have hI := (Ainv (r - T - 5) (fun r' h1 h2 => hBr r' h1 (by omega))).2.2.2.2.2.2.2.2.2.2.1
      rw [show T + 5 + (r - T - 5) = r by omega] at hI
      rw [hI]
      have e : 3 ≤ (r - T - 5 + 1) % 5 ↔ (T + 4 ≤ r ∧ 3 ≤ (r - (T + 4)) % 5) := by
        constructor <;> intro h <;> omega
      simp only [e]
  -- `B` ends its observation: the majority is `A`'s base
  have goodB : ∀ r, T ≤ r → r ≤ TB + 3 → ¬ (T + 4 ≤ r ∧ 3 ≤ (r - (T + 4)) % 5) →
      otherAt (viewOf w r B) = some wvB := by
    intro r h1 h2 hn
    exact baseViewB r (hB4 r h1 (by omega))
      ((posA r h1 (fun r' h1' h2' => hB4 r' h1' (by omega))).trans (ite_eq_right hn))
  have hseenB : (memAt w (TB + 4) B).seen = [otherAt (viewOf w r0 B), otherAt (viewOf w TB B),
      otherAt (viewOf w (TB + 1) B), otherAt (viewOf w (TB + 2) B),
      otherAt (viewOf w (TB + 3) B)] := by
    rw [(obsB 4 le_rfl).2.2.2.2.1, b3]; simp [List.range_succ]
  have hgood : ∀ r, T ≤ r → r ≤ TB + 3 →
      (T + 4 ≤ r ∧ 3 ≤ (r - (T + 4)) % 5) ∨ otherAt (viewOf w r B) = some wvB := by
    intro r h1 h2
    by_cases h : T + 4 ≤ r ∧ 3 ≤ (r - (T + 4)) % 5
    · exact Or.inl h
    · exact Or.inr (goodB r h1 h2 h)
  have hmajB : majority (memAt w (TB + 4) B).seen = some wvB := by
    apply majority_eq _ _ (by rw [hseenB]; simp)
    rw [hseenB]
    apply count5 _ _ _ _ _ _ _ _ _ _ _ (hgood r0 (by omega) (by omega)) (hgood TB hTB (by omega))
      (hgood (TB + 1) (by omega) (by omega)) (hgood (TB + 2) (by omega) (by omega))
      (hgood (TB + 3) (by omega) (by omega))
    split_ifs <;> omega
  -- `B` ends its observation: no safe port
  obtain ⟨ob1, ob2, ob3, ob4, -, ob6, -⟩ := obsB 4 le_rfl
  obtain ⟨ox1, ok1, ol1⟩ := obs_extra w TB B hactB b1 b2 b5 4 le_rfl
  have hposB4 : (st w (TB + 4) B).pos = v := hB4 (TB + 4) (by omega) le_rfl
  have hsxB : (List.range (viewOf w (TB + 4) B).deg).find? (safePort (viewOf w (TB + 4) B) wvB)
      = none := by
    rw [List.find?_eq_none]
    intro q hq hsq
    have hqd : q < w.g.deg (st w (TB + 4) B).pos := List.mem_range.1 hq
    have := (safePort_viewOf_iff w hp (TB + 4) B wvB u hwlB (by rw [hposB4]; exact hweB) q
      hqd).1 hsq
    rw [hposB4] at this
    exact hSB _ this
  have htr0 : tr w.bound (memAt w (TB + 4) B) (viewOf w (TB + 4) B) =
      signalStep w.bound (bEnd (memAt w (TB + 4) B) wvB) (viewOf w (TB + 4) B) := by
    rw [tr_end w.bound _ _ ob2 ob3 ob4]
    simp only [endObs, hmajB, Option.getD_some, hsxB]
    rfl
  have hBI0 : BI w T (TB + 4) B (bEnd (memAt w (TB + 4) B) wvB) wvB u v xA := by
    refine ⟨rfl, ob4, rfl, rfl, rfl, rfl, ol1 (by omega), ?_, ?_, ?_, ?_⟩
    · intro ws h; simp only [bEnd, ox1, b6] at h; exact absurd h (by simp)
    · intro h; simp only [bEnd, ox1, b6] at h; exact absurd h (by simp)
    · intro h; simp only [bEnd, ok1, b7] at h; exact absurd rfl h
    · simp only [bEnd, ok1, b7]; trivial
  -- `B` waits on `v` and signals once
  have hu7 : ∀ r, T ≤ r → (st w r A).pos =
      (if T + 4 ≤ r ∧ 3 ≤ (r - (T + 4)) % 5 then xA else u) →
      ((st w r A).pos = u ∨ ((st w r A).pos = xA ∧ T + 7 ≤ r)) := by
    intro r _ h
    rw [h]; split_ifs with hc
    · right; exact ⟨rfl, by omega⟩
    · left; rfl
  have prefixPosB : ∀ n, BPrefix w T (TB + 4) n B wvB u v xA →
      ∀ r, T ≤ r → r ≤ TB + 4 + n → (st w r B).pos = v := by
    intro n hpre r h1 h2
    by_cases h : r ≤ TB + 4
    · exact hB4 r h1 h
    · have hpos := (hpre (r - (TB + 4)) (by omega)).1.2.1
      rwa [show TB + 4 + (r - (TB + 4)) = r by omega] at hpos
  have claim : ∀ n, BPrefix w T (TB + 4) n B wvB u v xA ∨
      ∃ j, j < n ∧ BPrefix w T (TB + 4) j B wvB u v xA ∧
        BMoved w T (TB + 4 + j) A B u v xA := by
    intro n
    induction n with
    | zero =>
      left
      intro j hj
      rw [show j = 0 by omega]
      exact ⟨⟨ob1, hposB4, _, htr0, hBI0⟩, by omega⟩
    | succ n ih =>
      rcases ih with hall | ⟨j, hj, hpre, hmv⟩
      · have hBv := prefixPosB n hall
        obtain ⟨hact, hBr, m, htr, hI⟩ := (hall n le_rfl).1
        have hpA := posA (TB + 4 + n) (by omega) (fun r' h1 h2 => hBv r' h1 (by omega))
        rcases bstep w hk T (TB + 4 + n) A B hAB u v xA wvB hwlB hweB hact hBr
            (hBv _ (by omega) (by omega)) (hu7 _ (by omega) hpA) (baseViewB _ hBr) m htr hI with
          ⟨a1, a2, a3, -⟩ | hm
        · left
          intro j hj
          by_cases hjn : j ≤ n
          · exact hall j hjn
          · rw [show TB + 4 + j = TB + 4 + n + 1 by omega]
            exact ⟨⟨a1, a2, _, tr_sig w.bound _ _ a3.1 a3.2.1, a3⟩, fun _ => a3⟩
        · exact Or.inr ⟨n, by omega, hall, hm⟩
      · exact Or.inr ⟨j, by omega, hpre, hmv⟩
  -- Choose the first phase-3 round after B has finished the end-observation round.
  let b := TB + 5
  let q := b + (8 - (b - (T + 4)) % 5) % 5
  let n := q + 3 - (TB + 4)
  have hqB : TB + 5 ≤ q := by dsimp [q, b]; omega
  have hq : (q - (T + 4)) % 5 = 3 := by dsimp [q, b]; omega
  have hn : TB + 4 + n = q + 3 := by dsimp [n]; omega
  have hq9 : q ≤ TB + 9 := by dsimp [q, b]; omega
  have hleave : ∃ j, j < n ∧ BPrefix w T (TB + 4) j B wvB u v xA ∧
      BMoved w T (TB + 4 + j) A B u v xA := by
    rcases claim n with hpre | hmv
    · exfalso
      have hBv : ∀ z, T ≤ z → z ≤ q + 3 → (st w z B).pos = v := by
        rw [← hn]
        exact prefixPosB n hpre
      have hI : ∀ z, TB + 5 ≤ z → z ≤ q + 3 → BI w T z B (memAt w z B) wvB u v xA := by
        intro z hz1 hz2
        have hIz := (hpre (z - (TB + 4)) (by omega)).2 (by omega)
        rwa [show TB + 4 + (z - (TB + 4)) = z by omega] at hIz
      have hpos : ∀ z, T ≤ z → z ≤ q + 3 → (st w z A).pos =
          if T + 4 ≤ z ∧ 3 ≤ (z - (T + 4)) % 5 then xA else u :=
        fun z hz1 hz2 => posA z hz1 (fun z' hz1' hz2' => hBv z' hz1' (by omega))
      have hAu : (st w (q - 1) A).pos = u := (hpos _ (by omega) (by omega)).trans (ite_eq_right (by omega))
      have hAx : (st w q A).pos = xA := (hpos _ (by omega) (by omega)).trans (ite_eq_left (by omega))
      have hAx' : (st w (q + 1) A).pos = xA :=
        (hpos _ (by omega) (by omega)).trans (ite_eq_left (by omega))
      have hAu' : (st w (q + 2) A).pos = u :=
        (hpos _ (by omega) (by omega)).trans (ite_eq_right (by omega))
      have hxNear : Near w.g (st w q B).pos (st w q A).pos := by
        rw [hBv _ (by omega) (by omega), hAx]
        exact near_symm w.g hp hsA.2.2.1
      obtain ⟨ox, hxo⟩ := Option.isSome_iff_exists.1
        ((otherAt_viewOf_isSome_iff w q B A hk hAB).2 hxNear)
      have hxo' : otherAt (viewOf w (q + 1) B) = some ox := by
        rw [← hxo]
        apply otherAt_congr
        intro i
        by_cases hi : i = A
        · rw [hi, hAx', hAx]
        · rw [other_eq w hk hBA hi, hBv _ (by omega) (by omega), hBv _ (by omega) (by omega)]
      have hne : ox ≠ wvB := by
        intro he
        have hend := (otherAt_viewOf_some w q B A hk hAB ox hxo).2
        rw [hBv _ (by omega) (by omega), he, hweB, hAx] at hend
        exact hxAu (Option.some.inj hend).symm
      have hwait : ∀ z, q ≤ z → z ≤ q + 2 →
          WaitRound (memAt w z B) (memAt w (z + 1) B) (viewOf w z B) := by
        intro z hz1 hz2
        have hzB := hBv z (by omega) (by omega)
        have hi := hI z (by omega) (by omega)
        have hact := (hpre (z - (TB + 4)) (by omega)).1.1
        rw [show TB + 4 + (z - (TB + 4)) = z by omega] at hact
        rcases bstep w hk T z A B hAB u v xA wvB hwlB hweB hact hzB
            (hBv _ (by omega) (by omega)) (hu7 _ (by omega) (hpos z (by omega) (by omega)))
            (baseViewB z hzB) (memAt w z B) (tr_sig w.bound _ _ hi.1 hi.2.1) hi with
          ⟨-, -, -, hstay⟩ | ⟨p, hpd, -, hmove, -⟩
        · exact hstay
        · exact False.elim (hp.2.1 v p hpd (hmove.symm.trans (hBv _ (by omega) (by omega))))
      have hdeg : 0 < (viewOf w q B).deg := by
        change 0 < w.g.deg (st w q B).pos
        rw [hBv _ (by omega) (by omega)]
        by_contra hn
        have hdeg0 : w.g.deg v = 0 := by omega
        rw [← hv, ← hu] at hweB
        cases wvB with
        | nil =>
          rw [endNode_nil] at hweB
          exact hd ((Option.some.inj hweB).symm)
        | cons p ws => simp [CFGraph.endNode, CFGraph.walkEnd, hdeg0] at hweB
      have hI0 := hI q hqB (by omega)
      have hI1 := hI (q + 1) (by omega) (by omega)
      have hI2 := hI (q + 2) (by omega) (by omega)
      have hoff : occAt (viewOf w q B) (memAt w q B).wv = false := by
        rw [hI0.2.2.2.1, occ_eq w hk q B A hAB wvB u hwlB
          (by rw [hBv _ (by omega) (by omega)]; exact hweB), hAx]
        simp [hxAu]
      have hlast : (memAt w q B).last = some wvB :=
        hI0.2.2.2.2.2.2.1.trans (baseViewB _ (hBv _ (by omega) (by omega)) hAu)
      have hlast' : (memAt w (q + 2) B).last = some ox := by
        rw [hI2.2.2.2.2.2.2.1, show q + 2 - 1 = q + 1 by omega]
        exact hxo'
      exact cannot_wait_excursion _ _ _ _ _ _ _ wvB ox hdeg hoff hne
        hI0.2.2.2.1 hI1.2.2.2.1 hI2.2.2.2.1 hlast hlast' hxo hxo'
        (baseViewB _ (hBv _ (by omega) (by omega)) hAu')
        (hwait q le_rfl (by omega)) (hwait (q + 1) (by omega) (by omega))
        (hwait (q + 2) (by omega) le_rfl)
    · exact hmv
  obtain ⟨j, hjn, hpre, hmv⟩ := hleave
  obtain ⟨p, hpd, hactd, hposd, hentd, h3, hmvd, hsxd, hawd, hfod, hT7, hcase⟩ := hmv
  set r := TB + 4 + j with hr
  have hBv := prefixPosB j hpre
  have hxAv : xA ≠ v := hsA.2.1
  have posAd := posA (r + 1) (by omega) (fun r' h1 h2 => hBv r' h1 (by omega))
  have posAr := posA r (by omega) (fun r' h1 h2 => hBv r' h1 (by omega))
  have posAr1 := posA (r - 1) (by omega) (fun r' h1 h2 => hBv r' h1 (by omega))
  have hyv : w.g.nbr v p ≠ v := hp.2.1 v p hpd
  have hdist : (st w (r + 1) A).pos ≠ (st w (r + 1) B).pos := by
    rw [posAd, hposd]
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · split_ifs
      · exact fun h => h2 h.symm
      · exact fun h => h1 h.symm
    · rw [posAr] at h2
      rw [posAr1] at h3
      split_ifs at h2 h3 with c1 c2
      · exact absurd h3 hxAu
      · rw [ite_eq_left (by omega), h1]; exact hxAu
      · exact absurd h2.symm hxAu
      · exact absurd h2.symm hxAu
    · rw [posAr] at h2
      rw [posAr1] at h3
      split_ifs at h2 h3 with c1 c2
      · exact absurd h2 hxAu
      · exact absurd h2 hxAu
      · rw [ite_eq_right (by omega), h1]; exact fun h => hxAu h.symm
      · exact absurd h3.symm hxAu
  have CA := Ainv (r + 1 - T - 5) (fun r' h1 h2 => hBv r' h1 (by omega))
  rw [show T + 5 + (r + 1 - T - 5) = r + 1 by omega] at CA
  obtain ⟨sA1, sA2, sA3, sA4, sA5⟩ := cyc_settle w hk hp (r + 1) A B hBA
    (r + 1 - T - 5 + 1) u xA v pA hpdA rfl wvA wvxA hwlA hweA hxlA hxeA false CA (by omega)
    (Or.inr (by rw [hposd]; exact hyv))
  obtain ⟨sB1, sB2, sB3, sB4, sB5⟩ :=
    settleB w hp (r + 1) B v p hpd hactd hposd hentd h3 hmvd hsxd hawd hfod
  refine ⟨r + 1 + 1, by omega, by omega, ?_, sA1, sB1, sA2, sA3, sA4, sB2, sB3, sB4, sA5, sB5⟩
  intro t hTt ht
  by_cases htd : t = r + 1
  · rw [htd]; exact hdist
  · rw [posA t hTt (fun z hz1 hz2 => hBv z hz1 (by omega)), hBv t hTt (by omega)]
    split_ifs
    · exact hxAv
    · exact hd

/-- The first signal from B brings both robots to settling, with distinct positions beforehand. -/
theorem cycleA_eventually_settles (w : CFInstance) (hw : WellFormed axes_two_radius_2 w)
    (T TB r0 : ℕ) (A B : Fin w.k) (hAB : A ≠ B) (hd : (st w T A).pos ≠ (st w T B).pos)
    (hnear : Near w.g (st w T A).pos (st w T B).pos)
    (hA : (memAt w T A).mode = 2 ∧ (memAt w T A).cnt = 1 ∧
      (memAt w T A).seen = [otherAt (viewOf w T A)] ∧
      (memAt w T A).last = otherAt (viewOf w T A) ∧
      (memAt w T A).moved = false ∧ (memAt w T A).ox = none ∧ (memAt w T A).kind = .none)
    (hr0 : (r0 = T ∧ TB = T) ∨ (T ≤ r0 ∧ TB = r0 + 1))
    (hBpos : ∀ r, T ≤ r → r ≤ TB → (st w r B).pos = (st w T B).pos)
    (hB : (memAt w TB B).mode = 2 ∧ (memAt w TB B).cnt = 1 ∧
      (memAt w TB B).seen = [otherAt (viewOf w r0 B)] ∧
      (memAt w TB B).last = otherAt (viewOf w r0 B) ∧
      (memAt w TB B).moved = false ∧ (memAt w TB B).ox = none ∧ (memAt w TB B).kind = .none)
    (hSA : ∃ x, SafeNode w.g (st w T A).pos (st w T B).pos x)
    (hSB : ∀ x, ¬ SafeNode w.g (st w T B).pos (st w T A).pos x) :
    ∃ s, T < s ∧ (∀ t, T ≤ t → t < s → (st w t A).pos ≠ (st w t B).pos) ∧
      (Active w s A ∧ Active w s B ∧
        (memAt w s A).mode = 4 ∧ (memAt w s A).cnt = 1 ∧ (memAt w s A).away = false ∧
        (memAt w s B).mode = 4 ∧ (memAt w s B).cnt = 1 ∧ (memAt w s B).away = false ∧
        (st w s A).pos = (st w T A).pos ∧ (st w s B).pos = (st w T B).pos) := by
  obtain ⟨s, h1, -, h2⟩ := cycleA_settles_within w hw T TB r0 A B hAB hd hnear hA hr0 hBpos hB hSA hSB
  exact ⟨s, h1, h2⟩

end MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2CycleACommon
