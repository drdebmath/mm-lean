module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Bridge
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PivotsS1Inv
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PivotsS1AlignSight

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): case S1, the alignment potential never increases (al_mono)

Piece of hub task #3502 (`PivotsS1Align.align_s1`, case S1 of `ready_s1`, #3405), [Bhagat2024Fat]
§3.3, Lemmas 3.2-3.4 (pp. 88-89).  Common hypotheses: the S1 start of `ready_s1` (`i ≠ j` on the
topmost line `Y = start i 1`), its two ends `a ≠ b` (least and largest `x` on the topmost start
line), and a time `s₀` at which both ends show `horizontal move`, `horizontal alignment move` or
`pivot` and every other robot is `off`/`mid` at its start point.  "Ready" at `t`: two robots
`pivot` on one horizontal line, every other robot `off`/`mid` and more than 8 below.

**The potential** `alPot r Y a b t = offCnt + endRk a b + endRk b a`: `offCnt` counts the robots
other than the ends on the topmost start line that are `off`; `endRk t c e` is the rank of the end
`c` against the other end `e`: if `c` is strictly lower than `e`, `horizontal move` 2,
`horizontal alignment move` 1, anything else (`pivot`) 3 (demotion, `horizontal move`, alignment,
`pivot` still to come); otherwise (higher or level) `pivot` 0, anything else 1.

**To prove** `al_mono`: let `[s, s₁)` be an epoch with `s₀ ≤ s` (so every *Compute* at a time
`≥ s₁` uses the snapshot of a *Look* at a time `≥ s ≥ s₀`) and no time `≤ T` ready.  For
`s₁ ≤ τ ≤ τ' ≤ T` the potential at `τ'` is at most that at `τ`, and strictly smaller if some robot of
the topmost start line shows another colour at `τ'` than at `τ`.  Route: an invariant over the
events from `s₁` on (`Bridge.compute_gRule`, the invariant `PivotsS1Inv.inv_s1` may be imported):
an inner robot of the line goes only `off → mid` (`selectRule`; `offRule`'s `TwoPiv` branch would
need a ready time at the *Look*) and `mid` stays; the ends stay in `{horizontal move, horizontal
alignment move, pivot}`; each end sees the other (both more than 8 above `Y`, every other robot on
or below `Y`: the sibling geometry piece `PivotsS1AlignSight.al_sight`); a lower `horizontal move`
end sees a higher mover, so it never turns `pivot` directly, only `horizontal alignment move` (2 → 1)
when the higher end is `pivot`; an alignment move rises exactly to the height of the higher `pivot`
(1 → 1 when level), then `pivot` (1 → 0); a lower `pivot` turns `horizontal move` (3 → 2,
`pivotRule` demotion); a higher or level end never sees a strictly higher mover, so `horizontal move`
→ `pivot` (1 → 0), and a higher or level `pivot` keeps `pivot` (two level pivots are a ready time).
Heights change only by alignment moves, which never pass the other end, so a change of the roles
lower/level keeps the ranks.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemmas 3.2-3.4, case S1 (piece of #3502) | `al_mono` | PROVED (hub task #3616; uses `PivotsS1AlignSight.al_sight` #3618 and `PivotsS1Inv.iv_all` #3500) |
| potential (definitions) | `endRk`, `offCnt`, `alPot` | DEFINED |

**Proof (hub task #3616).** An invariant `AJ r t c e` of the two ends, proved from time 0 by
induction over the events (`aj_step`): pending moves of an end (horizontal / pivot moves keep the
height, an alignment move rises exactly to the height of the other end, which is `pivot`), and
three clauses on the snapshot an end holds.  From `s₀` the ends stay in `{horizontal move,
horizontal alignment move, pivot}` (`am_end_compute`); the epoch makes every snapshot used at a
time `≥ s₁` fresh (`am_fresh`); then each event lowers or keeps the potential and every colour
change on the topmost line lowers it (`pot_step`), chained by induction.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS1AlignMono

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

open Classical in
/-- The rank of the end `c` against the other end `e` at time `t`. -/
noncomputable def endRk {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (t : ℕ) (c e : Fin k) : ℕ :=
  if r.posAt t c 1 < r.posAt t e 1 then
    (if colAt r t c = cHmove then 2 else if colAt r t c = cAmove then 1 else 3)
  else (if colAt r t c = cPivot then 0 else 1)

open Classical in
/-- The robots other than the ends `a`, `b` on the line `Y` that are `off` at time `t`. -/
noncomputable def offCnt {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (Y : ℝ) (a b : Fin k) (t : ℕ) : ℕ :=
  (Finset.univ.filter (fun l => l ≠ a ∧ l ≠ b ∧ inst.start l 1 = Y ∧ colAt r t l = cOff)).card

/-- The alignment potential at time `t`. -/
noncomputable def alPot {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (Y : ℝ) (a b : Fin k) (t : ℕ) : ℕ :=
  offCnt r Y a b t + endRk r t a b + endRk r t b a




/-! Helpers (hub task #3616). -/

/-- The three colours of an end after its vertical move. -/
def HAP (x : Col) : Prop := x = cHmove ∨ x = cAmove ∨ x = cPivot

/-- Membership in the three-element colour set `({cHmove, cAmove, cPivot} : Finset Col)` gives the disjunctive form `HAP x`: `x` is `cHmove`, `cAmove` or `cPivot`. -/
theorem am_hap_mem {x : Col} (h : x ∈ ({cHmove, cAmove, cPivot} : Finset Col)) : HAP x := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  exact h

/-- The robot of an event (`none` for `idle`). -/
def evR {n : ℕ} {Q : Type*} : Assemble.PlaneEvents.Ev n Q → Option (Fin n)
  | .idle => none
  | .look i => some i
  | .compute i => some i
  | .progress i _ => some i
  | .arrive i => some i

/-- Framing for one plane event: if `evR e ≠ some m`, i.e. the event `e` is not one of the events of robot `m` (an `idle` event acts on no robot), then running `e` from the state `s` under the adversary `adv` leaves both the configuration and the phase of `m` unchanged. -/
theorem am_frame {n : ℕ} {sys : Common.System (Fin n)} {S : Type*}
    {alg : Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (s : Assemble.PlaneEvents.EState sys S) (adv : sys.Adv)
    (e : Assemble.PlaneEvents.Ev n sys.Pos) (m : Fin n) (h : evR e ≠ some m) :
    (s.run alg paths adv e).conf m = s.conf m ∧ (s.run alg paths adv e).phase m = s.phase m := by
  rcases e with _ | i | i | ⟨i, q⟩ | i
  · exact ⟨rfl, rfl⟩
  · have hmi : m ≠ i := fun hh => h (by subst hh; rfl)
    rcases hph : s.phase i with _ | ⟨a, cf⟩ | y <;>
      simp [Assemble.PlaneEvents.EState.run, PivotsS1Inv.iv_upd, hph, hmi]
  · have hmi : m ≠ i := fun hh => h (by subst hh; rfl)
    rcases hph : s.phase i with _ | ⟨a, cf⟩ | y <;>
      simp [Assemble.PlaneEvents.EState.run, PivotsS1Inv.iv_upd, hph, hmi]
  · have hmi : m ≠ i := fun hh => h (by subst hh; rfl)
    rcases hph : s.phase i with _ | ⟨a, cf⟩ | y
    · simp [Assemble.PlaneEvents.EState.run, hph]
    · simp [Assemble.PlaneEvents.EState.run, hph]
    · by_cases hon : paths.on (s.conf i).1.1 y q <;>
        simp [Assemble.PlaneEvents.EState.run, PivotsS1Inv.iv_upd, hph, hon, hmi]
  · have hmi : m ≠ i := fun hh => h (by subst hh; rfl)
    rcases hph : s.phase i with _ | ⟨a, cf⟩ | y <;>
      simp [Assemble.PlaneEvents.EState.run, PivotsS1Inv.iv_upd, hph, hmi]

/-- At most one robot changes at each event. -/
theorem am_one {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (j0 : Fin k) : ∃ j, ∀ m, m ≠ j →
      (r.state (t + 1)).conf m = (r.state t).conf m ∧
        (r.state (t + 1)).phase m = (r.state t).phase m := by
  rcases hev : r.ev t with _ | j | j | ⟨j, q⟩ | j
  · refine ⟨j0, fun m _ => ?_⟩
    rw [PivotsS1Inv.iv_step_state, hev]
    exact ⟨rfl, rfl⟩
  all_goals
    refine ⟨j, fun m hm => ?_⟩
    rw [PivotsS1Inv.iv_step_state, hev]
    exact am_frame _ _ _ m (by simp only [evR, ne_eq, Option.some.injEq]; exact fun h => hm h.symm)

/-- How one event changes one robot of a run of `bhagatProg`. -/
theorem am_cases {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (l : Fin k) :
    (((r.state (t + 1)).conf l).1 = ((r.state t).conf l).1 ∧
        (r.state (t + 1)).phase l = (r.state t).phase l) ∨
    ((r.state t).phase l = .idle ∧ ((r.state (t + 1)).conf l).1 = ((r.state t).conf l).1 ∧
        (r.state (t + 1)).phase l = .looked (r.adv t) (r.state t).seen) ∨
    (r.ev t = .compute l ∧ ∃ a cf, (r.state t).phase l = .looked a cf) ∨
    (∃ (y q : P), (r.state t).phase l = .moving y ∧ q ∈ segment ℝ (r.posAt t l) y ∧
        r.posAt (t + 1) l = q ∧ colAt r (t + 1) l = colAt r t l ∧
        (r.state (t + 1)).phase l = (r.state t).phase l) ∨
    (r.ev t = .arrive l ∧ ∃ y : P, (r.state t).phase l = .moving y ∧
        r.posAt (t + 1) l = y ∧ colAt r (t + 1) l = colAt r t l ∧
        (r.state (t + 1)).phase l = .idle) := by
  have hc := PivotsS1Inv.iv_cases
    (alg := PlaneAlgo.algorithm axes_fat ((bhagatProg.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_fat ((bhagatProg.run k).at inst.pattern))
    (r.state t) (r.adv t) (r.ev t) l
  rw [← PivotsS1Inv.iv_step_state] at hc
  rcases hc with h | h | ⟨hev, a, cf, hph, -⟩ | ⟨y, q, hy, hq, hc, hp⟩ | ⟨hev, y, hy, hc, hp⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨hev, a, cf, hph⟩))
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨y, q, hy, hq, ?_, ?_, hp⟩)))
    · show ((r.state (t + 1)).conf l).1.1 = q
      rw [hc]
    · show ((r.state (t + 1)).conf l).1.2 = ((r.state t).conf l).1.2
      rw [hc]
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hev, y, hy, ?_, ?_, hp⟩)))
    · show ((r.state (t + 1)).conf l).1.1 = y
      rw [hc]
    · show ((r.state (t + 1)).conf l).1.2 = ((r.state t).conf l).1.2
      rw [hc]

/-- A *Compute* does not move the robot. -/
theorem am_pc {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) {t' t : ℕ}
    {m : Fin k} (h : ((r.state t').conf m).1 = ((r.state t).conf m).1) :
    colAt r t' m = colAt r t m ∧ r.posAt t' m 1 = r.posAt t m 1 := by
  have h2 : r.posAt t' m = r.posAt t m := by
    show ((r.state t').conf m).1.1 = ((r.state t).conf m).1.1
    rw [h]
  refine ⟨?_, by rw [h2]⟩
  unfold colAt
  rw [h]

/-- A *Compute* does not move the computing robot: if `r.ev t = .compute x` and robot `x` was in the `.looked a' cf` phase at time `t`, then its position at `t + 1` is the same as at `t`. -/
theorem am_cpos {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (x : Fin k) (hev : r.ev t = .compute x) (a' : _) (cf : _)
    (hph : (r.state t).phase x = .looked a' cf) : r.posAt (t + 1) x = r.posAt t x := by
  show ((r.state (t + 1)).conf x).1.1 = ((r.state t).conf x).1.1
  rw [PivotsS1Inv.iv_step_state, hev]
  simp [Assemble.PlaneEvents.EState.run, hph, PivotsS1Inv.iv_upd]

/-- The snapshot a robot holds was taken at its last *Look*, and it has held it since. -/
theorem am_hist {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (c : Fin k) :
    ∀ t a' (cf : Fin k → P × Col), (r.state t).phase c = .looked a' cf →
      ∃ L, L < t ∧ cf = (r.state L).seen ∧
        ∀ u, L < u → u ≤ t → (r.state u).phase c = .looked a' cf := by
  intro t
  induction t with
  | zero =>
    intro a' cf h
    simp [Assemble.PlaneEvents.ERun.state] at h
  | succ t ih =>
    intro a' cf h
    rcases am_cases r t c with ⟨-, hp⟩ | ⟨-, -, hp⟩ | ⟨hev, a0, cf0, hph⟩ |
        ⟨y, q, hy, -, -, -, hp⟩ | ⟨-, y, -, -, -, hp⟩
    · rw [hp] at h
      obtain ⟨L, hL, hcf, hall⟩ := ih a' cf h
      refine ⟨L, by omega, hcf, fun u h1 h2 => ?_⟩
      rcases Nat.lt_or_ge u (t + 1) with hu | hu
      · exact hall u h1 (by omega)
      · obtain rfl : u = t + 1 := by omega
        rw [hp]
        exact h
    · rw [hp] at h
      injection h with h1 h2
      refine ⟨t, by omega, h2.symm, fun u h1' h2' => ?_⟩
      obtain rfl : u = t + 1 := by omega
      rw [hp, h1, h2]
    · obtain ⟨-, σ, -, -, hm⟩ := Bridge.compute_gRule inst r d hadm t c a0 cf0 hev hph
      rw [hm] at h
      cases h
    · rw [hp, hy] at h
      cases h
    · rw [hp] at h
      cases h

/-- After a completed cycle, every snapshot is newer than its end. -/
theorem am_fresh {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (c : Fin k) (b t : ℕ)
    (hbt : b < t) (hevb : r.ev b = .arrive c) (y : P) (hyb : (r.state b).phase c = .moving y) :
    ∀ a' (cf : Fin k → P × Col), (r.state t).phase c = .looked a' cf →
      ∃ L, b < L ∧ L < t ∧ cf = (r.state L).seen := by
  intro a' cf hph
  obtain ⟨L, hL, hcf, hall⟩ := am_hist r d hadm c t a' cf hph
  refine ⟨L, ?_, hL, hcf⟩
  by_contra hle
  push Not at hle
  have hid : (r.state (b + 1)).phase c = .idle := by
    rw [PivotsS1Inv.iv_step_state, hevb]
    simp [Assemble.PlaneEvents.EState.run, hyb]
  have h := hall (b + 1) (by omega) (by omega)
  rw [hid] at h
  cases h

/-- The height (coordinate `1`) of a point `q` on the segment from `x` to `y` is at most the larger of the heights of the endpoints `x` and `y`. -/
theorem am_seg_hi {x y q : P} (h : q ∈ segment ℝ x y) : q 1 ≤ max (x 1) (y 1) := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := h
  have e : (u • x + v • y) 1 = u * x 1 + v * y 1 := by simp
  rw [e]
  obtain rfl : u = 1 - v := by linarith
  rcases le_total (x 1) (y 1) with h | h
  · rw [max_eq_right h]; nlinarith [mul_nonneg hu (sub_nonneg.2 h)]
  · rw [max_eq_left h]; nlinarith [mul_nonneg hv (sub_nonneg.2 h)]

/-- If the endpoints `x` and `y` of a segment have the same height, then every point `q` on the segment has that same height. -/
theorem am_seg_eq {x y q : P} (hq : q ∈ segment ℝ x y) (h : y 1 = x 1) : q 1 = x 1 := by
  have h1 := PivotsS1Inv.iv_seg1 hq
  have h2 := am_seg_hi hq
  rw [h, min_self] at h1
  rw [h, max_self] at h2
  linarith

/-- If the endpoint `x` is no higher than the endpoint `y`, then a point `q` on the segment from `x` to `y` lies between them in height: `x 1 ≤ q 1 ≤ y 1`. -/
theorem am_seg_up {x y q : P} (hq : q ∈ segment ℝ x y) (h : x 1 ≤ y 1) :
    x 1 ≤ q 1 ∧ q 1 ≤ y 1 := by
  have h1 := PivotsS1Inv.iv_seg1 hq
  have h2 := am_seg_hi hq
  rw [min_eq_left h] at h1
  rw [max_eq_right h] at h2
  exact ⟨h1, h2⟩

/-! The rule of an end, read from the snapshot. -/

/-- The `hmoveRule` outcome for a robot at `p` seeing the others `O`, when `hz` says that any `x` in `oth p O` whose colour is in `moverS1` and whose height exceeds `p 1` is the distinguished entry `z`. Either `hmoveRule` keeps the height (`(hmoveRule p O).2 = p`) with colour `cHmove` or `cPivot`, and in the `cPivot` case a distinguished mover `z` seen in `oth p O` is no higher than `p`; or `hmoveRule` returns colour `cAmove`, `z` is seen in `oth p O` with colour `cPivot` strictly above `p`, and the destination has height `z.1 1`. -/
theorem am_hm (p : P) (O : Finset (P × Col)) (z : P × Col)
    (hz : ∀ x ∈ oth p O, x.2 ∈ moverS1 → p 1 < x.1 1 → x = z) :
    (((hmoveRule p O).1 = cHmove ∨ (hmoveRule p O).1 = cPivot) ∧ (hmoveRule p O).2 = p ∧
      ((hmoveRule p O).1 = cPivot → z ∈ oth p O → z.2 ∈ moverS1 → z.1 1 ≤ p 1)) ∨
    ((hmoveRule p O).1 = cAmove ∧ z ∈ oth p O ∧ z.2 = cPivot ∧ p 1 < z.1 1 ∧
      (hmoveRule p O).2 1 = z.1 1) := by
  unfold hmoveRule
  split_ifs with h1 h2
  · right
    obtain ⟨x, hx⟩ := id h1
    have hx' := Finset.mem_filter.1 hx
    have hxz := hz x hx'.1 hx'.2.1 hx'.2.2
    subst hxz
    refine ⟨rfl, hx'.1, h2 x hx, hx'.2.2, ?_⟩
    apply le_antisymm
    · exact Finset.sup'_le h1 _ (fun y hy => le_of_eq (congrArg (fun w : P × Col => w.1 1)
        (hz y (Finset.mem_filter.1 hy).1 (Finset.mem_filter.1 hy).2.1
          (Finset.mem_filter.1 hy).2.2)))
    · exact Finset.le_sup' (fun y : P × Col => y.1 1) hx
  · left
    exact ⟨Or.inl rfl, rfl, fun h => absurd (show cHmove = cPivot from h) (by decide)⟩
  all_goals
    left
    refine ⟨by first | exact Or.inl rfl | exact Or.inr rfl, rfl, fun _ hzo hzm => ?_⟩
    by_contra hlt
    push Not at hlt
    exact h1 ⟨z, Finset.mem_filter.2 ⟨hzo, hzm, hlt⟩⟩

/-- The `gR` outcome for an end `c` at time `L` whose colour is `cHmove`, with `e ≠ c` the other end, `σ ∈ {1, -1}`, and no robot other than `c` and `e` in `moverS1` at `L`. Either `gR` keeps the position `r.posAt L c` with colour `cHmove` or `cPivot`, and in the `cPivot` case, if `e` is seen on the fat boundary (`SeesFatBoundary (r.posAt L) c e`) and `e` is in `moverS1`, then `e` is no higher than `c`; or `gR` returns colour `cAmove`, `e` is `cPivot` and strictly higher than `c`, and the destination height is `r.posAt L e 1`. -/
theorem am_outH {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (L : ℕ)
    (c e : Fin k) (hec : e ≠ c) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (hcol : colAt r L c = cHmove)
    (hoth : ∀ m, m ≠ c → m ≠ e → colAt r L m ∉ moverS1) :
    (((PivotsS1Inv.gR r L σ c).1 = cHmove ∨ (PivotsS1Inv.gR r L σ c).1 = cPivot) ∧
        (PivotsS1Inv.gR r L σ c).2 = r.posAt L c ∧
        ((PivotsS1Inv.gR r L σ c).1 = cPivot → SeesFatBoundary (r.posAt L) c e →
          colAt r L e ∈ moverS1 → r.posAt L e 1 ≤ r.posAt L c 1)) ∨
    ((PivotsS1Inv.gR r L σ c).1 = cAmove ∧ colAt r L e = cPivot ∧
        r.posAt L c 1 < r.posAt L e 1 ∧ (PivotsS1Inv.gR r L σ c).2 1 = r.posAt L e 1) := by
  unfold PivotsS1Inv.gR
  rw [hcol]
  have hb := PivotsS1Inv.iv_b_hmove (flipX σ (r.posAt L c))
    ((gviewF (PivotsS1Inv.sn r L) c).image fun x : P × Col => (flipX σ x.1, x.2))
  have hz : ∀ x ∈ oth (flipX σ (r.posAt L c))
      ((gviewF (PivotsS1Inv.sn r L) c).image fun x : P × Col => (flipX σ x.1, x.2)),
      x.2 ∈ moverS1 → (flipX σ (r.posAt L c)) 1 < x.1 1 →
        x = (flipX σ (r.posAt L e), colAt r L e) := by
    intro x hx hm _
    have hx' := Finset.mem_filter.1 hx
    obtain ⟨m, -, rfl⟩ := PivotsS1Inv.iv_mem r L c σ hx'.1
    have hmc : m ≠ c := by
      rintro rfl
      exact hx'.2 rfl
    by_cases hme : m = e
    · rw [hme]
    · exact absurd hm (hoth m hmc hme)
  rcases am_hm _ _ _ hz with ⟨h1, h2, h3⟩ | ⟨h1, -, h3, h4, h5⟩
  · left
    have hg : gRule σ (r.posAt L c) cHmove (gviewF (PivotsS1Inv.sn r L) c) =
        ((hmoveRule (flipX σ (r.posAt L c))
          ((gviewF (PivotsS1Inv.sn r L) c).image fun x : P × Col => (flipX σ x.1, x.2))).1,
          r.posAt L c) :=
      PivotsS1Inv.iv_gstay hσ (hb.trans (Prod.ext rfl h2))
    rw [hg]
    refine ⟨h1, rfl, fun hp hs hm => ?_⟩
    by_contra hlt
    push Not at hlt
    have hin := PivotsS1Inv.iv_in_view r L c e σ hec hs
    have hne : (flipX σ (r.posAt L e), colAt r L e).1 ≠ flipX σ (r.posAt L c) := by
      intro h
      have h' := congrArg (fun v : P => v 1) h
      simp [EntryRule.er_fl1] at h'
      linarith
    have := h3 hp (PivotsS1Inv.iv_mem_oth hin hne) hm
    have h'' : r.posAt L e 1 ≤ r.posAt L c 1 := by simpa [EntryRule.er_fl1] using this
    linarith
  · right
    refine ⟨by rw [PivotsS1Inv.iv_g1, hb]; exact h1, h3, by simpa [EntryRule.er_fl1] using h4, ?_⟩
    rw [PivotsS1Inv.iv_g2, hb, h5]
    simp [EntryRule.er_fl1]

/-- The `gR` outcome for an end `c` at time `L` whose colour is `cPivot`, with `e` the other end, `σ ∈ {1, -1}`, no `TwoPiv` in the reflected view, no robot other than `c` and `e` in `pivFam` at `L`, and `e`'s `pivFam` colour, if any, being `cPivot`. Either `gR` stays at `(cPivot, r.posAt L c)`, or it demotes to `(cHmove, r.posAt L c)` with `e` `cPivot` and strictly higher than `c`. -/
theorem am_outP {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (L : ℕ)
    (c e : Fin k) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (hcol : colAt r L c = cPivot)
    (hT : ¬ TwoPiv ((gviewF (PivotsS1Inv.sn r L) c).image fun x : P × Col => (flipX σ x.1, x.2)))
    (hoth : ∀ m, m ≠ c → m ≠ e → colAt r L m ∉ pivFam)
    (hepiv : colAt r L e ∈ pivFam → colAt r L e = cPivot) :
    PivotsS1Inv.gR r L σ c = (cPivot, r.posAt L c) ∨
      (PivotsS1Inv.gR r L σ c = (cHmove, r.posAt L c) ∧ colAt r L e = cPivot ∧
        r.posAt L c 1 < r.posAt L e 1) := by
  unfold PivotsS1Inv.gR
  rw [hcol]
  have hb := PivotsS1Inv.iv_b_pivot (flipX σ (r.posAt L c))
    ((gviewF (PivotsS1Inv.sn r L) c).image fun x : P × Col => (flipX σ x.1, x.2))
  unfold pivotRule at hb
  by_cases h1 : (pivs ((gviewF (PivotsS1Inv.sn r L) c).image
      fun x : P × Col => (flipX σ x.1, x.2))).card = 2 ∧
      (flipX σ (r.posAt L c)) 1 < pY ((gviewF (PivotsS1Inv.sn r L) c).image
        fun x : P × Col => (flipX σ x.1, x.2))
  · rw [if_pos h1] at hb
    right
    refine ⟨PivotsS1Inv.iv_gstay hσ hb, ?_⟩
    have hne : (pivs ((gviewF (PivotsS1Inv.sn r L) c).image
        fun x : P × Col => (flipX σ x.1, x.2))).Nonempty :=
      Finset.card_pos.1 (by rw [h1.1]; norm_num)
    have h2 := h1.2
    unfold pY at h2
    rw [dif_pos hne] at h2
    obtain ⟨x, hx, hlt⟩ := (Finset.lt_sup'_iff hne).1 h2
    have hxm := Finset.mem_filter.1 hx
    obtain ⟨m, -, rfl⟩ := PivotsS1Inv.iv_mem r L c σ hxm.1
    have hlt' : r.posAt L c 1 < r.posAt L m 1 := by simpa [EntryRule.er_fl1] using hlt
    have hmc : m ≠ c := by
      rintro rfl
      exact lt_irrefl _ hlt'
    by_cases hme : m = e
    · subst hme
      exact ⟨hepiv hxm.2, hlt'⟩
    · exact absurd hxm.2 (hoth m hmc hme)
  · rw [if_neg h1, if_pos (Or.inl hT)] at hb
    left
    exact PivotsS1Inv.iv_gstay hσ hb

/-- The `gR` outcome for a robot `c` at time `L` whose colour is `cAmove` (with `σ ∈ {1, -1}`): the robot turns `cPivot` and stays at its position `r.posAt L c`. -/
theorem am_outA {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (L : ℕ)
    (c : Fin k) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (hcol : colAt r L c = cAmove) :
    PivotsS1Inv.gR r L σ c = (cPivot, r.posAt L c) := by
  unfold PivotsS1Inv.gR
  rw [hcol]
  exact PivotsS1Inv.iv_gstay hσ (PivotsS1Inv.iv_b_amove _ _)

/-- The `gR` outcome for a robot `c` at time `L` whose colour is `cVmove`: the first component becomes `cHmove` and the destination keeps the current height `r.posAt L c 1`. -/
theorem am_outV {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (L : ℕ)
    (c : Fin k) (σ : ℝ) (hcol : colAt r L c = cVmove) :
    (PivotsS1Inv.gR r L σ c).1 = cHmove ∧ (PivotsS1Inv.gR r L σ c).2 1 = r.posAt L c 1 := by
  unfold PivotsS1Inv.gR
  rw [hcol]
  obtain ⟨g1, g2⟩ := PivotsS1Inv.iv_gmove (σ := σ) (p := r.posAt L c)
    (O := gviewF (PivotsS1Inv.sn r L) c) (PivotsS1Inv.iv_b_vmove _ _)
  exact ⟨g1, by rw [g2, PivotsS1Inv.iv_hd1, EntryRule.er_fl1]⟩

/-- The `gR` outcome for a robot `c` at time `L` whose colour is `cMid`, with `σ ∈ {1, -1}` and no `TwoPiv` in the reflected view: the robot stays `cMid` at its position `r.posAt L c`. -/
theorem am_outM {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (L : ℕ)
    (c : Fin k) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (hcol : colAt r L c = cMid)
    (hT : ¬ TwoPiv ((gviewF (PivotsS1Inv.sn r L) c).image fun x : P × Col => (flipX σ x.1, x.2))) :
    PivotsS1Inv.gR r L σ c = (cMid, r.posAt L c) := by
  unfold PivotsS1Inv.gR
  rw [hcol]
  exact PivotsS1Inv.iv_gstay hσ ((PivotsS1Inv.iv_b_off _ _ _ (Or.inr rfl) hT).trans
    (PivotsS1Inv.iv_sel_mid _ _))

/-! Facts of the invariant `G`. -/

theorem am_noth {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {Y : ℝ}
    {a b : Fin k} {L : ℕ} (hG : PivotsS1Inv.G inst r Y a b L) (m : Fin k) (hma : m ≠ a)
    (hmb : m ≠ b) : colAt r L m ∉ moverS1 ∧ colAt r L m ∉ pivFam := by
  rcases ((hG m).1 hma hmb).1 with h | h <;> rw [h] <;> exact ⟨by decide, by decide⟩

theorem am_epiv {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {Y : ℝ}
    {a b : Fin k} {L : ℕ} (hG : PivotsS1Inv.G inst r Y a b L) (c : Fin k) (hc : c = a ∨ c = b) :
    colAt r L c ∈ pivFam → colAt r L c = cPivot := by
  intro hp
  rcases (hG c).2 hc with ⟨hcol, -⟩ | ⟨hcol, -⟩ | ⟨hcol, -⟩
  · rcases hcol with h | h <;> rw [h] at hp <;> exact absurd hp (by decide)
  · rw [hcol] at hp
    exact absurd hp (by decide)
  · rcases hcol with h | h | h
    · rw [h] at hp
      exact absurd hp (by decide)
    · rw [h] at hp
      exact absurd hp (by decide)
    · exact h

theorem am_en_hap {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {Y : ℝ}
    {a b : Fin k} {L : ℕ} (hG : PivotsS1Inv.G inst r Y a b L) (c : Fin k) (hc : c = a ∨ c = b)
    (h : HAP (colAt r L c)) : Y + 8 < r.posAt L c 1 := by
  rcases (hG c).2 hc with ⟨hcol, -⟩ | ⟨hcol, -⟩ | ⟨-, h8, -⟩
  · exfalso
    rcases h with h | h | h <;> rcases hcol with h' | h' <;> rw [h'] at h <;>
      exact absurd h (by decide)
  · exfalso
    rcases h with h | h | h <;> rw [hcol] at h <;> exact absurd h (by decide)
  · exact h8

/-- **The rule of an end at its *Compute***, in terms of the snapshot it holds. -/
theorem am_end_compute {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d)
    (i : Fin k) (htop : ∀ l, inst.start l 1 ≤ inst.start i 1) (a b : Fin k) (hab : a ≠ b)
    (t : ℕ) (hG : ∀ L ≤ t, PivotsS1Inv.G inst r (inst.start i 1) a b L)
    (hnr : ∀ L ≤ t, ¬ PivotsS1Inv.Ready r L)
    (x w : Fin k) (hxw : (x = a ∧ w = b) ∨ (x = b ∧ w = a)) (hev : r.ev t = .compute x) :
    ∀ a' (cf : Fin k → P × Col), (r.state t).phase x = .looked a' cf →
      r.posAt (t + 1) x = r.posAt t x ∧ (cf x).1 = r.posAt t x ∧
      ∃ y : P, (r.state (t + 1)).phase x = .moving y ∧
        (colAt r t x = cVmove → colAt r (t + 1) x = cHmove ∧ y 1 = r.posAt t x 1) ∧
        (colAt r t x = cAmove → colAt r (t + 1) x = cPivot ∧ y 1 = r.posAt t x 1) ∧
        (colAt r t x = cPivot → y 1 = r.posAt t x 1 ∧ (colAt r (t + 1) x = cPivot ∨
          (colAt r (t + 1) x = cHmove ∧ (cf w).2 = cPivot ∧ r.posAt t x 1 < (cf w).1 1))) ∧
        (colAt r t x = cHmove →
          ((colAt r (t + 1) x = cHmove ∨ colAt r (t + 1) x = cPivot) ∧ y 1 = r.posAt t x 1 ∧
            (colAt r (t + 1) x = cPivot → SeesFatBoundary (fun l => (cf l).1) x w →
              (cf w).2 ∈ moverS1 → (cf w).1 1 ≤ r.posAt t x 1)) ∨
          (colAt r (t + 1) x = cAmove ∧ (cf w).2 = cPivot ∧ r.posAt t x 1 < (cf w).1 1 ∧
            y 1 = (cf w).1 1)) := by
  intro a' cf hph
  have hpos := am_cpos r t x hev a' cf hph
  obtain ⟨hposcf, σ, hσ, hcol', hph''⟩ := Bridge.compute_gRule inst r d hadm t x a' cf hev hph
  obtain ⟨L, hLt, -, -, -, hcf, hcolL⟩ := EntryLook.el_inv r t x a' cf hph
  subst hcf
  have hGL := hG L hLt.le
  have hnrL := hnr L hLt.le
  have hcol : colAt r (t + 1) x = (PivotsS1Inv.gR r L σ x).1 := hcol'
  have hph1 : (r.state (t + 1)).phase x = .moving (PivotsS1Inv.gR r L σ x).2 := hph''
  have hpL : r.posAt L x = r.posAt t x := hposcf
  have hcL : colAt r L x = colAt r t x := hcolL.symm
  have hT := PivotsS1Inv.iv_notTwo htop hGL hnrL x σ
  have hwx : w ≠ x := by
    rcases hxw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab.symm
    · exact hab
  have hmab : ∀ m, m ≠ x → m ≠ w → m ≠ a ∧ m ≠ b := by
    intro m h1 h2
    rcases hxw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h1, h2⟩
    · exact ⟨h2, h1⟩
  have hwab : w = a ∨ w = b := by
    rcases hxw with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact Or.inr rfl
    · exact Or.inl rfl
  refine ⟨hpos, hposcf, _, hph1, fun hv => ?_, fun hA => ?_, fun hP => ?_, fun hH => ?_⟩
  · rw [← hcL] at hv
    obtain ⟨g1, g2⟩ := am_outV r L x σ hv
    exact ⟨by rw [hcol]; exact g1, by rw [g2, hpL]⟩
  · rw [← hcL] at hA
    have g := am_outA r L x σ hσ hA
    exact ⟨by rw [hcol, g], by rw [g, hpL]⟩
  · rw [← hcL] at hP
    rcases am_outP r L x w σ hσ hP hT
        (fun m h1 h2 => (am_noth hGL m (hmab m h1 h2).1 (hmab m h1 h2).2).2)
        (am_epiv hGL w hwab) with g | ⟨g, hwP, hlt⟩
    · exact ⟨by rw [g, hpL], Or.inl (by rw [hcol, g])⟩
    · exact ⟨by rw [g, hpL], Or.inr ⟨by rw [hcol, g], hwP, by rw [← hpL]; exact hlt⟩⟩
  · rw [← hcL] at hH
    rcases am_outH r L x w hwx σ hσ hH
        (fun m h1 h2 => (am_noth hGL m (hmab m h1 h2).1 (hmab m h1 h2).2).1) with
      ⟨g1, g2, g3⟩ | ⟨g1, g2, g3, g4⟩
    · left
      refine ⟨by rw [hcol]; exact g1, by rw [g2, hpL], fun hp hs hm => ?_⟩
      have := g3 (by rw [← hcol]; exact hp) hs hm
      rw [hpL] at this
      exact this
    · right
      exact ⟨by rw [hcol]; exact g1, g2, by rw [← hpL]; exact g3, g4⟩

/-! The height invariant of the two ends. -/

/-- **The invariant of the end `c` against the other end `e`**: a pending move keeps the height
unless it is an alignment move up to the height of `e`, which is then `pivot`; an aligning end is
not above `e` and level with it once it stopped; a snapshot of `e` with a colour of `HAP` shows
`e` not higher than now, a `pivot` strictly above a `horizontal move` end is still there, and a
seen `e` not above a `horizontal move` end is still not above it. -/
def AJ {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (c e : Fin k) : Prop :=
  (∀ y : P, (r.state t).phase c = .moving y →
      ((colAt r t c = cHmove ∨ colAt r t c = cPivot) → y 1 = r.posAt t c 1) ∧
      (colAt r t c = cAmove →
        colAt r t e = cPivot ∧ r.posAt t c 1 ≤ y 1 ∧ y 1 = r.posAt t e 1)) ∧
  (colAt r t c = cAmove → colAt r t e = cPivot ∧ r.posAt t c 1 ≤ r.posAt t e 1 ∧
      ((∀ y : P, (r.state t).phase c ≠ .moving y) → r.posAt t e 1 ≤ r.posAt t c 1)) ∧
  (∀ a (cf : Fin k → P × Col), (r.state t).phase c = .looked a cf →
      (HAP (cf e).2 → HAP (colAt r t e) ∧ (cf e).1 1 ≤ r.posAt t e 1) ∧
      (colAt r t c = cHmove → (cf e).2 = cPivot → r.posAt t c 1 < (cf e).1 1 →
        colAt r t e = cPivot ∧ r.posAt t e 1 = (cf e).1 1) ∧
      (colAt r t c = cHmove → HAP (cf e).2 → (cf e).1 1 ≤ r.posAt t c 1 →
        r.posAt t e 1 ≤ r.posAt t c 1))

theorem aj_zero {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (c e : Fin k) :
    AJ r 0 c e := by
  have h0 : r.c₀ = PlaneInstance.initialConf axes_fat ((bhagatProg.run k).at inst.pattern) rfl
      inst := hadm.1
  have hc : colAt r 0 c = cOff := by
    show (r.c₀ c).1.2 = cOff
    rw [h0]; rfl
  refine ⟨fun y h => by simp [Assemble.PlaneEvents.ERun.state] at h,
    fun h => absurd (hc.symm.trans h) (by decide),
    fun a cf h => by simp [Assemble.PlaneEvents.ERun.state] at h⟩

/-- The invariant of `c` against `e` when `c` does not change and `e` changes in an admitted
way. -/
theorem aj_other {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {t : ℕ}
    {c e : Fin k} (hJ : AJ r t c e)
    (hcc : colAt r (t + 1) c = colAt r t c) (hpc : r.posAt (t + 1) c 1 = r.posAt t c 1)
    (hphc : (r.state (t + 1)).phase c = (r.state t).phase c)
    (hE1 : HAP (colAt r t e) → HAP (colAt r (t + 1) e))
    (hE2 : colAt r t e = cPivot → colAt r (t + 1) e = cPivot ∨ r.posAt t e 1 < r.posAt t c 1)
    (hE4 : HAP (colAt r t e) → r.posAt t e 1 ≤ r.posAt (t + 1) e 1)
    (hE5 : colAt r t e = cHmove ∨ colAt r t e = cPivot → r.posAt (t + 1) e 1 = r.posAt t e 1)
    (hE6 : colAt r t e = cAmove → colAt r t c = cPivot ∨ r.posAt (t + 1) e 1 = r.posAt t e 1) :
    AJ r (t + 1) c e := by
  obtain ⟨hM, hA, hS⟩ := hJ
  refine ⟨fun y hy => ?_, fun hca => ?_, fun a cf hcf => ?_⟩
  · rw [hphc] at hy
    obtain ⟨m1, m2⟩ := hM y hy
    simp only [hcc, hpc]
    refine ⟨m1, fun hca => ?_⟩
    obtain ⟨p1, p2, p3⟩ := m2 hca
    have hpe := hE5 (Or.inr p1)
    have hce : colAt r (t + 1) e = cPivot := by
      rcases hE2 p1 with h | h
      · exact h
      · exfalso; linarith
    exact ⟨hce, p2, by rw [hpe]; exact p3⟩
  · rw [hcc] at hca
    obtain ⟨p1, p2, p3⟩ := hA hca
    have hpe := hE5 (Or.inr p1)
    have hce : colAt r (t + 1) e = cPivot := by
      rcases hE2 p1 with h | h
      · exact h
      · exfalso; linarith
    refine ⟨hce, by rw [hpc, hpe]; exact p2, fun hn => ?_⟩
    rw [hpc, hpe]
    exact p3 (fun y hy => hn y (by rw [hphc]; exact hy))
  · rw [hphc] at hcf
    obtain ⟨s1, s2, s3⟩ := hS a cf hcf
    simp only [hcc, hpc]
    refine ⟨fun hk => ?_, fun hch hk hlt => ?_, fun hch hk hle => ?_⟩
    · obtain ⟨q1, q2⟩ := s1 hk
      exact ⟨hE1 q1, q2.trans (hE4 q1)⟩
    · obtain ⟨q1, q2⟩ := s2 hch hk hlt
      have hpe := hE5 (Or.inr q1)
      have hce : colAt r (t + 1) e = cPivot := by
        rcases hE2 q1 with h | h
        · exact h
        · exfalso; linarith
      exact ⟨hce, by rw [hpe]; exact q2⟩
    · have hh := s3 hch hk hle
      obtain ⟨q1, -⟩ := s1 hk
      rcases q1 with h | h | h
      · rw [hE5 (Or.inl h)]; exact hh
      · rcases hE6 h with h' | h'
        · rw [hch] at h'; exact absurd h' (by decide)
        · rw [h']; exact hh
      · rw [hE5 (Or.inr h)]; exact hh

theorem aj_same {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {t : ℕ}
    {c e : Fin k} (hJ : AJ r t c e)
    (hcc : colAt r (t + 1) c = colAt r t c) (hpc : r.posAt (t + 1) c 1 = r.posAt t c 1)
    (hphc : (r.state (t + 1)).phase c = (r.state t).phase c)
    (hce : colAt r (t + 1) e = colAt r t e) (hpe : r.posAt (t + 1) e 1 = r.posAt t e 1) :
    AJ r (t + 1) c e :=
  aj_other hJ hcc hpc hphc (fun h => by rw [hce]; exact h) (fun h => Or.inl (hce.trans h))
    (fun _ => le_of_eq hpe.symm) (fun _ => hpe) (fun _ => Or.inr hpe)

/-- **One event keeps the invariant of the two ends.** -/
theorem aj_step {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d)
    (i : Fin k) (htop : ∀ l, inst.start l 1 ≤ inst.start i 1) (a b : Fin k) (hab : a ≠ b)
    (ha : inst.start a 1 = inst.start i 1) (hb : inst.start b 1 = inst.start i 1)
    (t : ℕ) (hG : ∀ L ≤ t + 1, PivotsS1Inv.G inst r (inst.start i 1) a b L)
    (hnr : ∀ L ≤ t, ¬ PivotsS1Inv.Ready r L)
    (hJ : ∀ c e, (c = a ∧ e = b) ∨ (c = b ∧ e = a) → AJ r t c e)
    (c e : Fin k) (hce : (c = a ∧ e = b) ∨ (c = b ∧ e = a)) : AJ r (t + 1) c e := by
  have hec : (e = a ∧ c = b) ∨ (e = b ∧ c = a) := by
    rcases hce with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  have hne : c ≠ e := by
    rcases hce with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab
    · exact hab.symm
  have hcab : c = a ∨ c = b := by
    rcases hce with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have hJce := hJ c e hce
  have hJec := hJ e c hec
  have hG' : ∀ L ≤ t, PivotsS1Inv.G inst r (inst.start i 1) a b L := fun L hL => hG L (by omega)
  obtain ⟨jr, hjr⟩ := am_one r t a
  have unc : ∀ m, m ≠ jr → colAt r (t + 1) m = colAt r t m ∧
      r.posAt (t + 1) m 1 = r.posAt t m 1 ∧ (r.state (t + 1)).phase m = (r.state t).phase m :=
    fun m hm => ⟨(am_pc r (congrArg Prod.fst (hjr m hm).1)).1, (am_pc r (congrArg Prod.fst (hjr m hm).1)).2, (hjr m hm).2⟩
  by_cases hjc : jr = c
  · have hej : e ≠ jr := by
      intro h
      exact hne (hjc.symm.trans h.symm)
    obtain ⟨hce', hpe, -⟩ := unc e hej
    rcases am_cases r t c with ⟨hc, hp⟩ | ⟨hidle, hc, hp⟩ | ⟨hev, a', cf, hph⟩ |
        ⟨y, q, hy, hq, hq', hcc, hp⟩ | ⟨hev, y, hy, hyp, hcc, hp⟩
    · refine aj_same hJce ?_ ?_ hp hce' hpe
      · exact (am_pc r hc).1
      · exact (am_pc r hc).2
    · have hcc : colAt r (t + 1) c = colAt r t c := by
        exact (am_pc r hc).1
      have hpc : r.posAt (t + 1) c 1 = r.posAt t c 1 := by
        exact (am_pc r hc).2
      obtain ⟨-, hA, -⟩ := hJce
      refine ⟨fun y hy => ?_, fun hca => ?_, fun a cf hcf => ?_⟩
      · rw [hp] at hy; cases hy
      · rw [hcc] at hca
        obtain ⟨p1, p2, p3⟩ := hA hca
        refine ⟨by rw [hce']; exact p1, by rw [hpc, hpe]; exact p2, fun _ => ?_⟩
        rw [hpc, hpe]
        exact p3 (fun y hy => by rw [hidle] at hy; cases hy)
      · rw [hp] at hcf
        injection hcf with h1 h2
        subst h2
        refine ⟨fun hk => ⟨by rw [hce']; exact hk, le_of_eq (Eq.trans rfl hpe.symm)⟩,
          fun _ hk _ => ⟨by rw [hce']; exact hk, hpe.trans rfl⟩,
          fun _ _ hle => ?_⟩
        rw [hpe, hpc]
        rw [hpc] at hle
        exact hle
    · obtain ⟨hpos, -, y0, hph1, hV, hA, hP, hH⟩ :=
        am_end_compute r d hadm i htop a b hab t hG' hnr c e hce hev a' cf hph
      have hpos1 : r.posAt (t + 1) c 1 = r.posAt t c 1 := by rw [hpos]
      obtain ⟨-, -, hS⟩ := hJce
      obtain ⟨hS1, hS2, -⟩ := hS a' cf hph
      have hR : ((colAt r (t + 1) c = cHmove ∨ colAt r (t + 1) c = cPivot) →
            y0 1 = r.posAt t c 1) ∧
          (colAt r (t + 1) c = cAmove → colAt r t e = cPivot ∧ r.posAt t c 1 ≤ y0 1 ∧
            y0 1 = r.posAt t e 1) := by
        rcases ((hG' t le_rfl) c).2 hcab with ⟨hcol, hpos0, -⟩ | ⟨hcol, -⟩ | ⟨hcol, -⟩
        · have hY : r.posAt (t + 1) c 1 = inst.start i 1 := by
            rw [hpos, hpos0]
            rcases hcab with rfl | rfl
            · exact ha
            · exact hb
          have hn : colAt r (t + 1) c ≠ cHmove ∧ colAt r (t + 1) c ≠ cPivot ∧
              colAt r (t + 1) c ≠ cAmove := by
            rcases ((hG (t + 1) le_rfl) c).2 hcab with ⟨hcol1, -⟩ | ⟨hcol1, -⟩ | ⟨-, h8, -⟩
            · rcases hcol1 with h | h <;> rw [h] <;> exact ⟨by decide, by decide, by decide⟩
            · rw [hcol1]; exact ⟨by decide, by decide, by decide⟩
            · exfalso; linarith
          exact ⟨fun h => by
              rcases h with h | h
              · exact absurd h hn.1
              · exact absurd h hn.2.1,
            fun h => absurd h hn.2.2⟩
        · obtain ⟨g1, g2⟩ := hV hcol
          refine ⟨fun _ => g2, fun h => ?_⟩
          rw [g1] at h; exact absurd h (by decide)
        · rcases hcol with hcol | hcol | hcol
          · rcases hH hcol with ⟨hn, hy0, -⟩ | ⟨hn, hk, hlt, hy0⟩
            · refine ⟨fun _ => hy0, fun h => ?_⟩
              rcases hn with hn | hn <;> rw [hn] at h <;> exact absurd h (by decide)
            · obtain ⟨q1, q2⟩ := hS2 hcol hk hlt
              refine ⟨fun h => ?_, fun _ => ⟨q1, by rw [hy0]; exact hlt.le, by rw [hy0, q2]⟩⟩
              rcases h with h | h <;> rw [hn] at h <;> exact absurd h (by decide)
          · obtain ⟨g1, g2⟩ := hA hcol
            refine ⟨fun _ => g2, fun h => ?_⟩
            rw [g1] at h; exact absurd h (by decide)
          · obtain ⟨g2, g1⟩ := hP hcol
            refine ⟨fun _ => g2, fun h => ?_⟩
            rcases g1 with g1 | ⟨g1, -⟩ <;> rw [g1] at h <;> exact absurd h (by decide)
      refine ⟨fun y hy => ?_, fun hA' => ?_, fun a cf h => ?_⟩
      · rw [hph1] at hy
        injection hy with hyy
        subst hyy
        refine ⟨fun h => by rw [hpos1]; exact hR.1 h, fun h => ?_⟩
        obtain ⟨p1, p2, p3⟩ := hR.2 h
        exact ⟨hce'.trans p1, by rw [hpos1]; exact p2, by rw [hpe]; exact p3⟩
      · obtain ⟨p1, p2, p3⟩ := hR.2 hA'
        exact ⟨hce'.trans p1, by rw [hpos1, hpe]; linarith, fun hn => absurd hph1 (hn y0)⟩
      · rw [hph1] at h; cases h
    · obtain ⟨hM, -, -⟩ := hJce
      obtain ⟨m1, m2⟩ := hM y hy
      have hq1 : r.posAt (t + 1) c 1 = q 1 := by rw [hq']
      refine ⟨fun y' hy' => ?_, fun hca => ?_, fun a cf h => ?_⟩
      · rw [hp, hy] at hy'
        injection hy' with hyy
        subst hyy
        rw [hcc]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rw [hq1, am_seg_eq hq (m1 h)]; exact (m1 h)
        · obtain ⟨p1, p2, p3⟩ := m2 h
          refine ⟨hce'.trans p1, ?_, by rw [hpe]; exact p3⟩
          rw [hq1]; exact (am_seg_up hq p2).2
      · rw [hcc] at hca
        obtain ⟨p1, p2, p3⟩ := m2 hca
        refine ⟨hce'.trans p1, ?_, fun hn => absurd (by rw [hp]; exact hy) (hn y)⟩
        rw [hq1, hpe, ← p3]; exact (am_seg_up hq p2).2
      · rw [hp, hy] at h; cases h
    · obtain ⟨hM, -, -⟩ := hJce
      obtain ⟨-, m2⟩ := hM y hy
      have hy1 : r.posAt (t + 1) c 1 = y 1 := by rw [hyp]
      refine ⟨fun y' hy' => ?_, fun hca => ?_, fun a cf h => ?_⟩
      · rw [hp] at hy'; cases hy'
      · rw [hcc] at hca
        obtain ⟨p1, -, p3⟩ := m2 hca
        refine ⟨hce'.trans p1, le_of_eq (by rw [hy1, hpe, p3]),
          fun _ => le_of_eq (by rw [hy1, hpe, p3])⟩
      · rw [hp] at h; cases h
  · obtain ⟨hcc, hpc, hphc⟩ := unc c (fun h => hjc h.symm)
    by_cases hje : jr = e
    · obtain ⟨hMe, -, hSe⟩ := hJec
      rcases am_cases r t e with ⟨hc, -⟩ | ⟨-, hc, -⟩ | ⟨hev, a', cf, hph⟩ |
          ⟨y, q, hy, hq, hq', hce, -⟩ | ⟨hev, y, hy, hyp, hce, -⟩
      · refine aj_same hJce hcc hpc hphc ?_ ?_
        · exact (am_pc r hc).1
        · exact (am_pc r hc).2
      · refine aj_same hJce hcc hpc hphc ?_ ?_
        · exact (am_pc r hc).1
        · exact (am_pc r hc).2
      · obtain ⟨hpos, -, y0, -, hV, hA, hP, hH⟩ :=
          am_end_compute r d hadm i htop a b hab t hG' hnr e c hec hev a' cf hph
        have hpos1 : r.posAt (t + 1) e 1 = r.posAt t e 1 := by rw [hpos]
        obtain ⟨hS1, -, -⟩ := hSe a' cf hph
        refine aj_other hJce hcc hpc hphc (fun h => ?_) (fun h => ?_) (fun _ => le_of_eq hpos1.symm)
          (fun _ => hpos1) (fun _ => Or.inr hpos1)
        · rcases h with h | h | h
          · rcases hH h with ⟨hn, -⟩ | ⟨hn, -⟩
            · rcases hn with hn | hn
              · exact Or.inl hn
              · exact Or.inr (Or.inr hn)
            · exact Or.inr (Or.inl hn)
          · exact Or.inr (Or.inr (hA h).1)
          · rcases (hP h).2 with hn | ⟨hn, -⟩
            · exact Or.inr (Or.inr hn)
            · exact Or.inl hn
        · rcases (hP h).2 with hn | ⟨-, hk, hlt⟩
          · exact Or.inl hn
          · right
            have hle := (hS1 (by rw [hk]; exact Or.inr (Or.inr rfl))).2
            linarith
      · obtain ⟨m1, m2⟩ := hMe y hy
        have hq1 : r.posAt (t + 1) e 1 = q 1 := by rw [hq']
        refine aj_other hJce hcc hpc hphc (fun h => by rw [hce]; exact h)
          (fun h => Or.inl (hce.trans h)) (fun h => ?_) (fun h => ?_) (fun h => Or.inl (m2 h).1)
        · rcases h with h | h | h
          · exact le_of_eq (by rw [hq1, am_seg_eq hq (m1 (Or.inl h))])
          · rw [hq1]; exact (am_seg_up hq (m2 h).2.1).1
          · exact le_of_eq (by rw [hq1, am_seg_eq hq (m1 (Or.inr h))])
        · rw [hq1, am_seg_eq hq (m1 h)]
      · obtain ⟨m1, m2⟩ := hMe y hy
        have hy1 : r.posAt (t + 1) e 1 = y 1 := by rw [hyp]
        refine aj_other hJce hcc hpc hphc (fun h => by rw [hce]; exact h)
          (fun h => Or.inl (hce.trans h)) (fun h => ?_) (fun h => ?_) (fun h => Or.inl (m2 h).1)
        · rcases h with h | h | h
          · exact le_of_eq (by rw [hy1, m1 (Or.inl h)])
          · rw [hy1]; exact (m2 h).2.1
          · exact le_of_eq (by rw [hy1, m1 (Or.inr h)])
        · rw [hy1, m1 h]
    · obtain ⟨hce', hpe, -⟩ := unc e (fun h => hje h.symm)
      exact aj_same hJce hcc hpc hphc hce' hpe

/-! The ranks. -/

open Classical in
theorem rk_lo {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (c e : Fin k) (h : r.posAt t c 1 < r.posAt t e 1) :
    endRk r t c e = (if colAt r t c = cHmove then 2 else if colAt r t c = cAmove then 1 else 3) := by
  unfold endRk
  rw [if_pos h]

open Classical in
theorem rk_hi {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (c e : Fin k) (h : ¬ r.posAt t c 1 < r.posAt t e 1) :
    endRk r t c e = (if colAt r t c = cPivot then 0 else 1) := by
  unfold endRk
  rw [if_neg h]

theorem rk_A {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (c e : Fin k) (h : colAt r t c = cAmove) : endRk r t c e = 1 := by
  by_cases hl : r.posAt t c 1 < r.posAt t e 1
  · rw [rk_lo r t c e hl, h]; decide
  · rw [rk_hi r t c e hl, h]; decide

theorem rk_congr {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {t t' : ℕ}
    {c e : Fin k} (h1 : r.posAt t' c 1 = r.posAt t c 1) (h2 : r.posAt t' e 1 = r.posAt t e 1)
    (h3 : colAt r t' c = colAt r t c) : endRk r t' c e = endRk r t c e := by
  unfold endRk
  rw [h1, h2, h3]

theorem off_eq {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {Y : ℝ}
    {a b : Fin k} {t t' : ℕ}
    (h : ∀ l, l ≠ a → l ≠ b → inst.start l 1 = Y → colAt r t' l = colAt r t l) :
    offCnt r Y a b t' = offCnt r Y a b t := by
  unfold offCnt
  congr 1
  apply Finset.filter_congr
  intro l _
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, (h l h1 h2 h3).symm.trans h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, (h l h1 h2 h3).trans h4⟩

theorem off_lt {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {Y : ℝ}
    {a b : Fin k} {t t' : ℕ} (jr : Fin k) (hj : jr ≠ a ∧ jr ≠ b ∧ inst.start jr 1 = Y)
    (h0 : colAt r t jr = cOff) (h1 : colAt r t' jr ≠ cOff)
    (hrest : ∀ l, l ≠ jr → colAt r t' l = colAt r t l) :
    offCnt r Y a b t' < offCnt r Y a b t := by
  unfold offCnt
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset ?_).2 ⟨jr, ?_, ?_⟩
  · intro l hl
    rw [Finset.mem_filter] at hl ⊢
    refine ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, ?_⟩
    by_cases hlj : l = jr
    · subst hlj
      exact absurd hl.2.2.2.2 h1
    · rw [← hrest l hlj]
      exact hl.2.2.2.2
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hj.1, hj.2.1, hj.2.2, h0⟩
  · exact fun h => h1 (Finset.mem_filter.1 h).2.2.2.2

theorem pot_same {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {Y : ℝ}
    {a b : Fin k} {t : ℕ} (hc : ∀ m, colAt r (t + 1) m = colAt r t m)
    (hpa : r.posAt (t + 1) a 1 = r.posAt t a 1) (hpb : r.posAt (t + 1) b 1 = r.posAt t b 1) :
    alPot r Y a b (t + 1) ≤ alPot r Y a b t ∧
      ((∃ l, inst.start l 1 = Y ∧ colAt r (t + 1) l ≠ colAt r t l) →
        alPot r Y a b (t + 1) < alPot r Y a b t) := by
  have e : alPot r Y a b (t + 1) = alPot r Y a b t := by
    unfold alPot
    rw [off_eq (fun l _ _ _ => hc l), rk_congr hpa hpb (hc a), rk_congr hpb hpa (hc b)]
  exact ⟨e.le, fun ⟨l, _, hl⟩ => absurd (hc l) hl⟩

theorem pot_comb {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {Y : ℝ}
    {a b c e : Fin k} {t : ℕ} (hce : (c = a ∧ e = b) ∨ (c = b ∧ e = a))
    (h0 : offCnt r Y a b (t + 1) = offCnt r Y a b t)
    (h1 : endRk r (t + 1) e c = endRk r t e c) (h2 : endRk r (t + 1) c e ≤ endRk r t c e) :
    alPot r Y a b (t + 1) ≤ alPot r Y a b t ∧
      (endRk r (t + 1) c e < endRk r t c e → alPot r Y a b (t + 1) < alPot r Y a b t) := by
  unfold alPot
  rcases hce with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · constructor
    · omega
    · intro h; omega
  · constructor
    · omega
    · intro h; omega

/-- **The rank of an end does not increase at its *Compute***, and drops if its colour changes. -/
theorem rk_compute {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d)
    (i : Fin k) (htop : ∀ l, inst.start l 1 ≤ inst.start i 1) (a b : Fin k) (hab : a ≠ b)
    (s₀ t : ℕ) (hG : ∀ L ≤ t, PivotsS1Inv.G inst r (inst.start i 1) a b L)
    (hnr : ∀ L ≤ t, ¬ PivotsS1Inv.Ready r L)
    (hH : ∀ L, s₀ ≤ L → L ≤ t → HAP (colAt r L a) ∧ HAP (colAt r L b)) (hst : s₀ ≤ t)
    (c e : Fin k) (hce : (c = a ∧ e = b) ∨ (c = b ∧ e = a)) (hJ : AJ r t c e)
    (hev : r.ev t = .compute c) (a' : _) (cf : Fin k → P × Col)
    (hph : (r.state t).phase c = .looked a' cf)
    (hfr : ∃ L, s₀ ≤ L ∧ L < t ∧ cf = (r.state L).seen)
    (hpe : r.posAt (t + 1) e 1 = r.posAt t e 1) :
    endRk r (t + 1) c e ≤ endRk r t c e ∧
      (colAt r (t + 1) c ≠ colAt r t c → endRk r (t + 1) c e < endRk r t c e) := by
  obtain ⟨hpos, hcfx, y0, -, -, hA, hP, hHm⟩ :=
    am_end_compute r d hadm i htop a b hab t hG hnr c e hce hev a' cf hph
  have hpos1 : r.posAt (t + 1) c 1 = r.posAt t c 1 := by rw [hpos]
  have hlow : (r.posAt (t + 1) c 1 < r.posAt (t + 1) e 1) ↔ (r.posAt t c 1 < r.posAt t e 1) := by
    rw [hpos1, hpe]
  have hcab : c = a ∨ c = b := by
    rcases hce with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have heab : e = a ∨ e = b := by
    rcases hce with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inr h
    · exact Or.inl h
  have hHAP : ∀ L, s₀ ≤ L → L ≤ t → HAP (colAt r L c) ∧ HAP (colAt r L e) := by
    intro L h1 h2
    rcases hce with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hH L h1 h2
    · exact ⟨(hH L h1 h2).2, (hH L h1 h2).1⟩
  have hec : e ≠ c := by
    rcases hce with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab.symm
    · exact hab
  obtain ⟨-, hJA, hJS⟩ := hJ
  obtain ⟨hS1, -, hS3⟩ := hJS a' cf hph
  rcases (hHAP t hst le_rfl).1 with hc | hc | hc
  · rcases hHm hc with ⟨hn, -, hpv⟩ | ⟨hn, hk, hlt, -⟩
    · rcases hn with hn | hn
      · have e1 : endRk r (t + 1) c e = endRk r t c e := rk_congr hpos1 hpe (hn.trans hc.symm)
        exact ⟨e1.le, fun h => absurd (hn.trans hc.symm) h⟩
      · obtain ⟨L, hsL, hLt, hcf⟩ := hfr
        subst hcf
        have hGL := hG L hLt.le
        obtain ⟨hcHL, heHL⟩ := hHAP L hsL hLt.le
        have hpL : r.posAt L c = r.posAt t c := hcfx
        have hc8 := am_en_hap hGL c hcab hcHL
        have he8 := am_en_hap hGL e heab heHL
        have hsee : SeesFatBoundary (r.posAt L) c e :=
          PivotsS1AlignSight.al_sight (r.posAt L) c e hec.symm (inst.start i 1) (by linarith)
            (by linarith) (fun m hm1 hm2 => by
              have hmab : m ≠ a ∧ m ≠ b := by
                rcases hce with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨hm1, hm2⟩
                · exact ⟨hm2, hm1⟩
              rw [((hGL m).1 hmab.1 hmab.2).2.1]
              exact htop m)
        have hmov : ((r.state L).seen e).2 ∈ moverS1 := by
          show colAt r L e ∈ moverS1
          rcases heHL with h | h | h <;> rw [h] <;> decide
        have hle := hpv hn hsee hmov
        have hle2 := hS3 hc heHL hle
        have hn0 : ¬ (r.posAt t c 1 < r.posAt t e 1) := not_lt.2 hle2
        have hn1 : ¬ (r.posAt (t + 1) c 1 < r.posAt (t + 1) e 1) := fun h => hn0 (hlow.1 h)
        rw [rk_hi r (t + 1) c e hn1, rk_hi r t c e hn0, hn, hc]
        exact ⟨by decide, fun _ => by decide⟩
    · have hle := (hS1 (by rw [hk]; exact Or.inr (Or.inr rfl))).2
      have hl0 : r.posAt t c 1 < r.posAt t e 1 := lt_of_lt_of_le hlt hle
      rw [rk_lo r (t + 1) c e (hlow.2 hl0), rk_lo r t c e hl0, hn, hc]
      exact ⟨by decide, fun _ => by decide⟩
  · obtain ⟨hn, -⟩ := hA hc
    obtain ⟨-, -, h3⟩ := hJA hc
    have hle := h3 (fun y h => by rw [hph] at h; cases h)
    have hn0 : ¬ (r.posAt t c 1 < r.posAt t e 1) := not_lt.2 hle
    have hn1 : ¬ (r.posAt (t + 1) c 1 < r.posAt (t + 1) e 1) := fun h => hn0 (hlow.1 h)
    rw [rk_hi r (t + 1) c e hn1, rk_hi r t c e hn0, hn, hc]
    exact ⟨by decide, fun _ => by decide⟩
  · rcases (hP hc).2 with hn | ⟨hn, hk, hlt⟩
    · have e1 : endRk r (t + 1) c e = endRk r t c e := rk_congr hpos1 hpe (hn.trans hc.symm)
      exact ⟨e1.le, fun h => absurd (hn.trans hc.symm) h⟩
    · have hle := (hS1 (by rw [hk]; exact Or.inr (Or.inr rfl))).2
      have hl0 : r.posAt t c 1 < r.posAt t e 1 := lt_of_lt_of_le hlt hle
      rw [rk_lo r (t + 1) c e (hlow.2 hl0), rk_lo r t c e hl0, hn, hc]
      exact ⟨by decide, fun _ => by decide⟩

/-- **One step of the potential** after the first epoch from `s₀`. -/
theorem pot_step {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d)
    (i : Fin k) (htop : ∀ l, inst.start l 1 ≤ inst.start i 1) (a b : Fin k) (hab : a ≠ b)
    (s₀ t : ℕ) (hG : ∀ L ≤ t + 1, PivotsS1Inv.G inst r (inst.start i 1) a b L)
    (hnr : ∀ L ≤ t, ¬ PivotsS1Inv.Ready r L)
    (hJ : ∀ c e, (c = a ∧ e = b) ∨ (c = b ∧ e = a) → AJ r t c e)
    (hH : ∀ L, s₀ ≤ L → L ≤ t → HAP (colAt r L a) ∧ HAP (colAt r L b)) (hst : s₀ ≤ t)
    (hfr : ∀ c a' (cf : Fin k → P × Col), (r.state t).phase c = .looked a' cf →
      ∃ L, s₀ ≤ L ∧ L < t ∧ cf = (r.state L).seen) :
    alPot r (inst.start i 1) a b (t + 1) ≤ alPot r (inst.start i 1) a b t ∧
      ((∃ l, inst.start l 1 = inst.start i 1 ∧ colAt r (t + 1) l ≠ colAt r t l) →
        alPot r (inst.start i 1) a b (t + 1) < alPot r (inst.start i 1) a b t) := by
  have hG' : ∀ L ≤ t, PivotsS1Inv.G inst r (inst.start i 1) a b L := fun L hL => hG L (by omega)
  obtain ⟨jr, hjr⟩ := am_one r t a
  have hcs : ∀ m, m ≠ jr → colAt r (t + 1) m = colAt r t m := fun m hm => by
    exact (am_pc r (congrArg Prod.fst (hjr m hm).1)).1
  have hps : ∀ m, m ≠ jr → r.posAt (t + 1) m 1 = r.posAt t m 1 := fun m hm => by
    exact (am_pc r (congrArg Prod.fst (hjr m hm).1)).2
  have hall : (colAt r (t + 1) jr = colAt r t jr) → ∀ m, colAt r (t + 1) m = colAt r t m := by
    intro h m
    by_cases hm : m = jr
    · rw [hm]; exact h
    · exact hcs m hm
  have hallp : (r.posAt (t + 1) jr 1 = r.posAt t jr 1) → ∀ m,
      r.posAt (t + 1) m 1 = r.posAt t m 1 := by
    intro h m
    by_cases hm : m = jr
    · rw [hm]; exact h
    · exact hps m hm
  -- moves of an end
  have hmove : ∀ c e, (c = a ∧ e = b) ∨ (c = b ∧ e = a) → jr = c →
      (∀ m, colAt r (t + 1) m = colAt r t m) →
      ((colAt r t c = cHmove ∨ colAt r t c = cPivot) →
        r.posAt (t + 1) c 1 = r.posAt t c 1) →
      (colAt r t c = cAmove → colAt r t e = cPivot ∧ r.posAt (t + 1) c 1 ≤ r.posAt t e 1 ∧
        r.posAt t c 1 ≤ r.posAt t e 1) →
      alPot r (inst.start i 1) a b (t + 1) ≤ alPot r (inst.start i 1) a b t ∧
      ((∃ l, inst.start l 1 = inst.start i 1 ∧ colAt r (t + 1) l ≠ colAt r t l) →
        alPot r (inst.start i 1) a b (t + 1) < alPot r (inst.start i 1) a b t) := by
    intro c e hce hjc hc hHP hAm
    have hec : e ≠ c := by
      rcases hce with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab.symm
      · exact hab
    have hpe : r.posAt (t + 1) e 1 = r.posAt t e 1 := hps e (by rw [hjc]; exact hec)
    have hHc : HAP (colAt r t c) := by
      rcases hce with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hH t hst le_rfl).1
      · exact (hH t hst le_rfl).2
    have h0 : offCnt r (inst.start i 1) a b (t + 1) = offCnt r (inst.start i 1) a b t :=
      off_eq (fun l _ _ _ => hc l)
    have h12 : endRk r (t + 1) c e = endRk r t c e ∧ endRk r (t + 1) e c = endRk r t e c := by
      rcases hHc with h | h | h
      · exact ⟨rk_congr (hHP (Or.inl h)) hpe (hc c), rk_congr hpe (hHP (Or.inl h)) (hc e)⟩
      · obtain ⟨p1, p2, p3⟩ := hAm h
        refine ⟨by rw [rk_A r (t + 1) c e ((hc c).trans h), rk_A r t c e h], ?_⟩
        have hn0 : ¬ (r.posAt t e 1 < r.posAt t c 1) := not_lt.2 p3
        have hn1 : ¬ (r.posAt (t + 1) e 1 < r.posAt (t + 1) c 1) := by
          rw [hpe]; exact not_lt.2 p2
        rw [rk_hi r (t + 1) e c hn1, rk_hi r t e c hn0, hc e]
      · exact ⟨rk_congr (hHP (Or.inr h)) hpe (hc c), rk_congr hpe (hHP (Or.inr h)) (hc e)⟩
    have := pot_comb hce h0 h12.2 h12.1.le
    exact ⟨this.1, fun ⟨l, _, hl⟩ => absurd (hc l) hl⟩
  rcases am_cases r t jr with ⟨hc, -⟩ | ⟨-, hc, -⟩ | ⟨hev, a', cf, hph⟩ |
      ⟨y, q, hy, hq, hq', hcj, -⟩ | ⟨hev, y, hy, hyp, hcj, -⟩
  · have h1 : colAt r (t + 1) jr = colAt r t jr := by
      exact (am_pc r hc).1
    have h2 : r.posAt (t + 1) jr 1 = r.posAt t jr 1 := by
      exact (am_pc r hc).2
    exact pot_same (hall h1) (hallp h2 a) (hallp h2 b)
  · have h1 : colAt r (t + 1) jr = colAt r t jr := by
      exact (am_pc r hc).1
    have h2 : r.posAt (t + 1) jr 1 = r.posAt t jr 1 := by
      exact (am_pc r hc).2
    exact pot_same (hall h1) (hallp h2 a) (hallp h2 b)
  · have hpj := am_cpos r t jr hev a' cf hph
    have hp' := hallp (by rw [hpj])
    by_cases hjab : jr = a ∨ jr = b
    · have hmain : ∀ c e, (c = a ∧ e = b) ∨ (c = b ∧ e = a) → jr = c →
          alPot r (inst.start i 1) a b (t + 1) ≤ alPot r (inst.start i 1) a b t ∧
          ((∃ l, inst.start l 1 = inst.start i 1 ∧ colAt r (t + 1) l ≠ colAt r t l) →
            alPot r (inst.start i 1) a b (t + 1) < alPot r (inst.start i 1) a b t) := by
        intro c e hce hjc
        subst hjc
        have hec : e ≠ jr := by
          rcases hce with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hab.symm
          · exact hab
        have h0 : offCnt r (inst.start i 1) a b (t + 1) = offCnt r (inst.start i 1) a b t := by
          refine off_eq (fun l hla hlb _ => hcs l ?_)
          rcases hce with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hla
          · exact hlb
        have h1 : endRk r (t + 1) e jr = endRk r t e jr :=
          rk_congr (hp' e) (hp' jr) (hcs e hec)
        obtain ⟨r1, r2⟩ := rk_compute inst r d hadm i htop a b hab s₀ t hG' hnr hH hst jr e hce
          (hJ jr e hce) hev a' cf hph (hfr jr a' cf hph) (hp' e)
        obtain ⟨p1, p2⟩ := pot_comb hce h0 h1 r1
        refine ⟨p1, fun ⟨l, _, hl⟩ => p2 (r2 ?_)⟩
        by_cases hlj : l = jr
        · rw [← hlj]; exact hl
        · exact absurd (hcs l hlj) hl
      rcases hjab with h | h
      · exact hmain a b (Or.inl ⟨rfl, rfl⟩) h
      · exact hmain b a (Or.inr ⟨rfl, rfl⟩) h
    · push Not at hjab
      have hk1 : endRk r (t + 1) a b = endRk r t a b :=
        rk_congr (hp' a) (hp' b) (hcs a (fun h => hjab.1 h.symm))
      have hk2 : endRk r (t + 1) b a = endRk r t b a :=
        rk_congr (hp' b) (hp' a) (hcs b (fun h => hjab.2 h.symm))
      obtain ⟨hc0, -, -, -⟩ := ((hG' t le_rfl) jr).1 hjab.1 hjab.2
      obtain ⟨hc1, -, -, -⟩ := ((hG (t + 1) le_rfl) jr).1 hjab.1 hjab.2
      by_cases hsame : colAt r (t + 1) jr = colAt r t jr
      · exact pot_same (hall hsame) (hp' a) (hp' b)
      · -- `off` turns `mid`
        have hoff : colAt r t jr = cOff ∧ colAt r (t + 1) jr = cMid := by
          rcases hc0 with h0 | h0
          · refine ⟨h0, ?_⟩
            rcases hc1 with h1 | h1
            · exact absurd (h1.trans h0.symm) hsame
            · exact h1
          · exfalso
            apply hsame
            obtain ⟨-, σ, hσ, hcol', -⟩ := Bridge.compute_gRule inst r d hadm t jr a' cf hev hph
            obtain ⟨L, hLt, -, -, -, hcf, hcolL⟩ := EntryLook.el_inv r t jr a' cf hph
            subst hcf
            have hcol : colAt r (t + 1) jr = (PivotsS1Inv.gR r L σ jr).1 := hcol'
            have hT := PivotsS1Inv.iv_notTwo htop (hG' L hLt.le) (hnr L hLt.le) jr σ
            rw [hcol, am_outM r L jr σ hσ (hcolL.symm.trans h0) hT, h0]
        by_cases hY : inst.start jr 1 = inst.start i 1
        · have hlt : offCnt r (inst.start i 1) a b (t + 1) < offCnt r (inst.start i 1) a b t :=
            off_lt jr ⟨hjab.1, hjab.2, hY⟩ hoff.1 (by rw [hoff.2]; decide) hcs
          unfold alPot
          rw [hk1, hk2]
          constructor
          · omega
          · intro _; omega
        · have h0 : offCnt r (inst.start i 1) a b (t + 1) = offCnt r (inst.start i 1) a b t :=
            off_eq (fun l _ _ hl => hcs l (fun h => hY (h ▸ hl)))
          unfold alPot
          rw [hk1, hk2, h0]
          refine ⟨le_rfl, fun ⟨l, hl, hne⟩ => ?_⟩
          by_cases hlj : l = jr
          · subst hlj; exact absurd hl hY
          · exact absurd (hcs l hlj) hne
  · have hc' := hall hcj
    have hq1 : r.posAt (t + 1) jr 1 = q 1 := by rw [hq']
    by_cases hjab : jr = a ∨ jr = b
    · have hmain : ∀ c e, (c = a ∧ e = b) ∨ (c = b ∧ e = a) → jr = c →
          alPot r (inst.start i 1) a b (t + 1) ≤ alPot r (inst.start i 1) a b t ∧
          ((∃ l, inst.start l 1 = inst.start i 1 ∧ colAt r (t + 1) l ≠ colAt r t l) →
            alPot r (inst.start i 1) a b (t + 1) < alPot r (inst.start i 1) a b t) := by
        intro c e hce hjc
        subst hjc
        obtain ⟨m1, m2⟩ := (hJ jr e hce).1 y hy
        refine hmove jr e hce rfl hc' (fun h => by rw [hq1, am_seg_eq hq (m1 h)]) (fun h => ?_)
        obtain ⟨p1, p2, p3⟩ := m2 h
        exact ⟨p1, by rw [hq1, ← p3]; exact (am_seg_up hq p2).2, p2.trans p3.le⟩
      rcases hjab with h | h
      · exact hmain a b (Or.inl ⟨rfl, rfl⟩) h
      · exact hmain b a (Or.inr ⟨rfl, rfl⟩) h
    · push Not at hjab
      exact pot_same hc' (hps a (fun h => hjab.1 h.symm)) (hps b (fun h => hjab.2 h.symm))
  · have hc' := hall hcj
    have hy1 : r.posAt (t + 1) jr 1 = y 1 := by rw [hyp]
    by_cases hjab : jr = a ∨ jr = b
    · have hmain : ∀ c e, (c = a ∧ e = b) ∨ (c = b ∧ e = a) → jr = c →
          alPot r (inst.start i 1) a b (t + 1) ≤ alPot r (inst.start i 1) a b t ∧
          ((∃ l, inst.start l 1 = inst.start i 1 ∧ colAt r (t + 1) l ≠ colAt r t l) →
            alPot r (inst.start i 1) a b (t + 1) < alPot r (inst.start i 1) a b t) := by
        intro c e hce hjc
        subst hjc
        obtain ⟨m1, m2⟩ := (hJ jr e hce).1 y hy
        refine hmove jr e hce rfl hc' (fun h => by rw [hy1, m1 h]) (fun h => ?_)
        obtain ⟨p1, p2, p3⟩ := m2 h
        exact ⟨p1, le_of_eq (by rw [hy1, p3]), p2.trans p3.le⟩
      rcases hjab with h | h
      · exact hmain a b (Or.inl ⟨rfl, rfl⟩) h
      · exact hmain b a (Or.inr ⟨rfl, rfl⟩) h
    · push Not at hjab
      exact pot_same hc' (hps a (fun h => hjab.1 h.symm)) (hps b (fun h => hjab.2 h.symm))

/-- **The alignment potential never increases after the first epoch from `s₀`, and drops at every
colour change on the topmost start line.** -/
theorem al_mono (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i j : Fin k) (hij : i ≠ j) (hy : inst.start i 1 = inst.start j 1)
    (htop : ∀ l, inst.start l 1 ≤ inst.start i 1)
    (a b : Fin k) (hab : a ≠ b) (ha : inst.start a 1 = inst.start i 1)
    (hb : inst.start b 1 = inst.start i 1)
    (hend : ∀ l, inst.start l 1 = inst.start i 1 →
      inst.start a 0 ≤ inst.start l 0 ∧ inst.start l 0 ≤ inst.start b 0) :
    ∀ s₀, (colAt r s₀ a ∈ ({cHmove, cAmove, cPivot} : Finset Col) ∧
        colAt r s₀ b ∈ ({cHmove, cAmove, cPivot} : Finset Col) ∧
        ∀ l, l ≠ a → l ≠ b → (colAt r s₀ l = cOff ∨ colAt r s₀ l = cMid) ∧
          r.posAt s₀ l = inst.start l) →
      ∀ s s₁ T, s₀ ≤ s → r.EpochOn d.crashedᶜ s s₁ →
      (∀ t' ≤ T, ¬ (∃ x y : Fin k, x ≠ y ∧ colAt r t' x = cPivot ∧ colAt r t' y = cPivot ∧
          r.posAt t' x 1 = r.posAt t' y 1 ∧
          ∀ l, l ≠ x → l ≠ y → (colAt r t' l = cOff ∨ colAt r t' l = cMid) ∧
            r.posAt t' l 1 + 8 < r.posAt t' x 1)) →
      ∀ τ τ', s₁ ≤ τ → τ ≤ τ' → τ' ≤ T →
        alPot r (inst.start i 1) a b τ' ≤ alPot r (inst.start i 1) a b τ ∧
        ((∃ l, inst.start l 1 = inst.start i 1 ∧ colAt r τ' l ≠ colAt r τ l) →
          alPot r (inst.start i 1) a b τ' < alPot r (inst.start i 1) a b τ) := by
  intro s₀ hs₀ s s₁ T hs hep hnoR τ τ' h1 h2 h3
  have hR : ∀ t ≤ T, ¬ PivotsS1Inv.Ready r t := fun t ht => hnoR t ht
  have hG : ∀ t ≤ T, PivotsS1Inv.G inst r (inst.start i 1) a b t := fun t ht =>
    PivotsS1Inv.iv_all k inst hk hinj hfat r d hadm i j hij hy htop a b hab ha hb hend t
      (fun t' h' => hR t' (by omega))
  have hJ : ∀ t ≤ T, ∀ c e, (c = a ∧ e = b) ∨ (c = b ∧ e = a) → AJ r t c e := by
    intro t
    induction t with
    | zero => intro _ c e _; exact aj_zero inst r d hadm c e
    | succ t ih =>
      intro ht c e hce
      exact aj_step inst r d hadm i htop a b hab ha hb t (fun L hL => hG L (by omega))
        (fun L hL => hR L (by omega)) (ih (by omega)) c e hce
  have hH : ∀ t, s₀ ≤ t → t ≤ T → HAP (colAt r t a) ∧ HAP (colAt r t b) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => intro _; exact ⟨am_hap_mem hs₀.1, am_hap_mem hs₀.2.1⟩
    | succ t hst ih =>
      intro htT
      have ih' := ih (by omega)
      have step : ∀ c e, (c = a ∧ e = b) ∨ (c = b ∧ e = a) → HAP (colAt r t c) →
          HAP (colAt r (t + 1) c) := by
        intro c e hce hc
        rcases am_cases r t c with ⟨hc', -⟩ | ⟨-, hc', -⟩ | ⟨hev, a', cf, hph⟩ |
            ⟨-, -, -, -, -, hcc, -⟩ | ⟨-, -, -, -, hcc, -⟩
        · have e1 : colAt r (t + 1) c = colAt r t c := by
            exact (am_pc r hc').1
          rw [e1]; exact hc
        · have e1 : colAt r (t + 1) c = colAt r t c := by
            exact (am_pc r hc').1
          rw [e1]; exact hc
        · obtain ⟨-, -, _y, -, -, hA, hP, hHm⟩ := am_end_compute r d hadm i htop a b hab t
            (fun L hL => hG L (by omega)) (fun L hL => hR L (by omega)) c e hce hev a' cf hph
          rcases hc with h | h | h
          · rcases hHm h with ⟨hn, -⟩ | ⟨hn, -⟩
            · rcases hn with hn | hn
              · exact Or.inl hn
              · exact Or.inr (Or.inr hn)
            · exact Or.inr (Or.inl hn)
          · exact Or.inr (Or.inr (hA h).1)
          · rcases (hP h).2 with hn | ⟨hn, -⟩
            · exact Or.inr (Or.inr hn)
            · exact Or.inl hn
        · rw [hcc]; exact hc
        · rw [hcc]; exact hc
      exact ⟨step a b (Or.inl ⟨rfl, rfl⟩) ih'.1, step b a (Or.inr ⟨rfl, rfl⟩) ih'.2⟩
  have hcr : d.crashed = ∅ := by
    obtain ⟨-, -, ⟨hfin, hcard⟩, -, -⟩ := hadm
    have hc : d.crashed.ncard ≤ 0 := hcard
    exact (Set.ncard_eq_zero hfin).1 (Nat.le_zero.1 hc)
  have hall : ∀ m : Fin k, m ∈ d.crashedᶜ := by intro m; simp [hcr]
  have hcyc : ∀ m, ∃ a' c', s ≤ a' ∧ a' ≤ c' ∧ c' < s₁ ∧ r.Looks a' m ∧ r.Completes c' m := by
    intro m
    rcases hep.2 m (hall m) with ⟨t, -, hHt⟩ | ⟨a', c', hxa, hac, hcy, hLk, hC⟩
    · exact absurd hHt.1 (by rw [show axes_fat.terminate = false from rfl]; decide)
    · exact ⟨a', c', hxa, hac, hcy, hLk, hC⟩
  have hfr : ∀ t, s₁ ≤ t → ∀ c a' (cf : Fin k → P × Col), (r.state t).phase c = .looked a' cf →
      ∃ L, s₀ ≤ L ∧ L < t ∧ cf = (r.state L).seen := by
    intro t ht c a' cf hph
    obtain ⟨a'', c', hsa, hac, hcs, -, hC⟩ := hcyc c
    obtain ⟨hevc, y, hyc⟩ := hC
    obtain ⟨L, hL1, hL2, hL3⟩ := am_fresh r d hadm c c' t (by omega) hevc y hyc a' cf hph
    exact ⟨L, by omega, hL2, hL3⟩
  have step : ∀ t, s₁ ≤ t → t < T →
      alPot r (inst.start i 1) a b (t + 1) ≤ alPot r (inst.start i 1) a b t ∧
      ((∃ l, inst.start l 1 = inst.start i 1 ∧ colAt r (t + 1) l ≠ colAt r t l) →
        alPot r (inst.start i 1) a b (t + 1) < alPot r (inst.start i 1) a b t) := by
    intro t ht htT
    have hs1 : s ≤ s₁ := hep.1
    exact pot_step inst r d hadm i htop a b hab s₀ t (fun L hL => hG L (by omega))
      (fun L hL => hR L (by omega)) (hJ t (by omega))
      (fun L h1 h2 => hH L h1 (by omega)) (by omega) (hfr t ht)
  have key : ∀ n, τ + n ≤ T →
      alPot r (inst.start i 1) a b (τ + n) ≤ alPot r (inst.start i 1) a b τ ∧
      ((∃ l, inst.start l 1 = inst.start i 1 ∧ colAt r (τ + n) l ≠ colAt r τ l) →
        alPot r (inst.start i 1) a b (τ + n) < alPot r (inst.start i 1) a b τ) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨le_rfl, fun ⟨l, _, hl⟩ => absurd rfl hl⟩
    | succ n ih =>
      intro hn
      obtain ⟨i1, i2⟩ := ih (by omega)
      obtain ⟨st1, st2⟩ := step (τ + n) (by omega) (by omega)
      have e : τ + (n + 1) = τ + n + 1 := by omega
      rw [e]
      refine ⟨st1.trans i1, fun ⟨l, hl, hne⟩ => ?_⟩
      by_cases hc : colAt r (τ + n) l = colAt r τ l
      · exact lt_of_lt_of_le (st2 ⟨l, hl, fun h => hne (h.trans hc)⟩) i1
      · exact lt_of_le_of_lt st1 (i2 ⟨l, hl, hc⟩)
  obtain ⟨n, rfl⟩ : ∃ n, τ' = τ + n := ⟨τ' - τ, by omega⟩
  exact key n h3

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS1AlignMono
