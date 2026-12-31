module

public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.Certificate
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A1Wide.Defs
public import MobilityMatters.Survey.ExplorationLuminous.Shared.DupW4FrameRight

@[expose] public section

/-! Supplementary to Bramas2026AsyncGrid §4.1 (PDF p. 10, footnote 4): a rule set of the hub's
own for the grids with four lines or columns. -/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2

/-!
| Source | Lean name | Status |
|---|---|---|
| Four-line or four-column grids, supplementary rule set in the hub model (wall following); the paper's special rules for this case (§4.1, PDF p. 10, footnote 4) are not formalised | `a1ThinWidth4` | PROVED in the hub model, for this supplementary rule set |

The grid consists of the outer perimeter and the perimeter of the rectangle inset by one.
On the inner perimeter, a unit step stays inside the inset rectangle exactly when two
steps in the same direction stay inside the grid. A robot keeps the corresponding wall
on its right. The same local rule works on both perimeters and in either orientation.
The start places a robot on each perimeter. Each robot advances on every activation.
The hub model allows several robots on a node, so the rule needs only wall observations.
The certificate concerns fair atomic rounds (GR-async), with arbitrary oriented frames.
This wall-following construction is independent of the special rules in the footnote.
-/

def w4Box (r w h : ℤ) (p : ℤ × ℤ) : Prop :=
  r ≤ p.1 ∧ p.1 ≤ r + w ∧ r ≤ p.2 ∧ p.2 ≤ r + h

/-- Number the four edges in order, counting each corner with its outgoing edge. -/
def w4Point (r w h k : ℤ) : ℤ × ℤ :=
  if k < w then (r + k, r)
  else if k < w + h then (r + w, r + k - w)
  else if k < 2 * w + h then (r + 2 * w + h - k, r + h)
  else (r, r + 2 * (w + h) - k)

private theorem w4_point_zero (r w h : ℤ) (hw : 0 < w) :
    w4Point r w h 0 = (r, r) := by
  rw [w4Point, ite_eq_left hw, add_zero]

def w4Direction (w h k : ℤ) : ℤ × ℤ :=
  if k < w then (1, 0)
  else if k < w + h then (0, 1)
  else if k < 2 * w + h then (-1, 0)
  else (0, -1)

private theorem w4_point_box {r w h k : ℤ} (hw : 0 < w) (hh : 0 < h)
    (hk : 0 ≤ k) (hl : k < 2 * (w + h)) : w4Box r w h (w4Point r w h k) := by
  unfold w4Point
  split_ifs <;> simp only [w4Box] <;> omega

private theorem w4_point_in_grid {a b : ℕ} {r w h k : ℤ}
    (hr : 0 ≤ r) (hw : 0 < w) (hh : 0 < h) (hk : 0 ≤ k) (hl : k < 2 * (w + h))
    (ha : (a : ℤ) = 2 * r + w + 1) (hb : (b : ℤ) = 2 * r + h + 1) :
    A1W.inG a b (w4Point r w h k) := by
  obtain ⟨hx, hx', hy, hy'⟩ := w4_point_box (r := r) hw hh hk hl
  exact ⟨by omega, by omega, by omega, by omega⟩

open MobilityMatters.Assemble.GridEgo in
private theorem w4_direction_unit (w h k : ℤ) : mNorm (w4Direction w h k) = 1 := by
  unfold w4Direction
  split_ifs <;> decide

open MobilityMatters.Assemble.GridEgo in
private theorem w4_wall {r w h k : ℤ} (hw : 0 < w) (hh : 0 < h)
    (hk : 0 ≤ k) (hl : k < 2 * (w + h)) {d : ℤ × ℤ} (hd : mNorm d = 1) :
    (w4Box r w h (w4Point r w h k + d) ∧
      ¬ w4Box r w h (w4Point r w h k + qRotInv d)) ↔ d = w4Direction w h k := by
  have h := A1W.mem_dirs4.mpr hd
  simp only [A1W.dirs4, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp only [w4Point, w4Direction] <;>
    split_ifs <;> simp only [w4Box, qRotInv, Prod.mk_add_mk, Prod.mk.injEq] <;> norm_num <;> omega

private theorem w4_next (r : ℤ) {w h k : ℕ} (hw : 0 < w) (hh : 0 < h)
    (hk : k < 2 * (w + h)) :
    w4Point r w h (((k + 1) % (2 * (w + h)) : ℕ) : ℤ) =
      w4Point r w h k + w4Direction w h k := by
  by_cases hn : k + 1 < 2 * (w + h)
  · rw [Nat.mod_eq_of_lt hn]
    push_cast
    simp only [w4Point, w4Direction]
    split_ifs <;> simp only [Prod.mk_add_mk, Prod.mk.injEq] <;> omega
  · rw [show k + 1 = 2 * (w + h) by omega, Nat.mod_self, Nat.cast_zero]
    simp only [w4Point, w4Direction]
    split_ifs <;> simp only [Prod.mk_add_mk, Prod.mk.injEq, true_and] <;> omega

/-- Every boundary point lies on one of the four indexed edges. -/
private theorem w4_index {r : ℤ} {w h : ℕ} (hw : 0 < w) (hh : 0 < h) {p : ℤ × ℤ}
    (hp : w4Box r w h p)
    (hs : p.2 = r ∨ p.1 = r + w ∨ p.2 = r + h ∨ p.1 = r) :
    ∃ k : ℕ, k < 2 * (w + h) ∧ w4Point r w h k = p := by
  obtain ⟨x, y⟩ := p
  obtain ⟨hx, hx', hy, hy'⟩ := hp
  simp only at hx hx' hy hy' hs
  have enter (j : ℤ) (hj : 0 ≤ j) (hj' : j < 2 * ((w : ℤ) + h))
      (he : w4Point r w h j = (x, y)) :
      ∃ k : ℕ, k < 2 * (w + h) ∧ w4Point r w h k = (x, y) :=
    ⟨j.toNat, by omega, by rwa [Int.toNat_of_nonneg hj]⟩
  by_cases hbot : y = r ∧ x < r + w
  · apply enter (x - r) (by omega) (by omega)
    rw [w4Point, ite_eq_left (by omega)]
    simp only [Prod.mk.injEq]
    omega
  by_cases hright : x = r + w ∧ y < r + h
  · apply enter ((w : ℤ) + y - r) (by omega) (by omega)
    rw [w4Point, ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [Prod.mk.injEq]
    omega
  by_cases htop : y = r + h ∧ r < x
  · apply enter (2 * (w : ℤ) + h - (x - r)) (by omega) (by omega)
    rw [w4Point, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [Prod.mk.injEq]
    omega
  have hleft : x = r ∧ r < y := by omega
  apply enter (2 * ((w : ℤ) + h) - (y - r)) (by omega) (by omega)
  rw [w4Point, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [Prod.mk.injEq]
  omega

def w4Probe (r : ℤ) (d : ℤ × ℤ) : ℤ × ℤ :=
  if r = 0 then d else d + d

open MobilityMatters.Assemble.GridEgo in
private theorem w4_probe_box {a b : ℕ} {r w h : ℤ} {p d : ℤ × ℤ}
    (hr : r = 0 ∨ r = 1) (hp : w4Box r w h p) (hd : mNorm d = 1)
    (ha : (a : ℤ) = 2 * r + w + 1) (hb : (b : ℤ) = 2 * r + h + 1) :
    A1W.inG a b (p + w4Probe r d) ↔ w4Box r w h (p + d) := by
  obtain ⟨x, y⟩ := p
  have h := A1W.mem_dirs4.mpr hd
  simp only [A1W.dirs4, List.mem_cons, List.mem_nil_iff, or_false] at h
  simp only [w4Box] at hp
  rcases hr with rfl | rfl <;> rcases h with rfl | rfl | rfl | rfl <;>
    simp only [w4Probe, one_ne_zero, ite_true, ite_false, A1W.inG, w4Box, Prod.mk_add_mk] <;> omega

open MobilityMatters.Assemble.GridEgo in
private theorem w4_inset_unit {a b : ℕ} {w h : ℤ} {p d : ℤ × ℤ}
    (hp : w4Box 1 w h p) (hd : mNorm d = 1)
    (ha : (a : ℤ) = w + 3) (hb : (b : ℤ) = h + 3) : A1W.inG a b (p + d) := by
  obtain ⟨x, y⟩ := p
  have h := A1W.mem_dirs4.mpr hd
  simp only [A1W.dirs4, List.mem_cons, List.mem_nil_iff, or_false] at h
  simp only [w4Box] at hp
  rcases h with rfl | rfl | rfl | rfl <;> simp only [A1W.inG, Prod.mk_add_mk] <;> omega

open MobilityMatters.Assemble.GridEgo in
private theorem w4_probe_norm (r : ℤ) {d : ℤ × ℤ} (hd : mNorm d = 1) :
    mNorm (w4Probe r d) ≤ 2 := by
  have h := A1W.mem_dirs4.mpr hd
  simp only [A1W.dirs4, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> unfold w4Probe <;> split_ifs <;> decide

open MobilityMatters.Assemble.GridEgo in
private theorem w4_right_norm (d : ℤ × ℤ) : mNorm (qRotInv d) = mNorm d := by
  simp [qRotInv, mNorm, Nat.add_comm]

open MobilityMatters.Assemble.GridEgo in
/-- An oriented frame commutes with the quarter turn `qRotInv` to the right;
shared proof `dupW4_frame_right` in `Shared/DupW4FrameRight.lean`. -/
private theorem w4_frame_right (f : GFrame) (hf : f.Oriented) (d : ℤ × ℤ) :
    qRotInv (f.fwd d) = f.fwd (qRotInv d) :=
  dupW4_frame_right f hf d

open Classical MobilityMatters.Assemble.GridEgo MobilityMatters.Graphs in
noncomputable def w4Inset (v : HopView (ℤ × ℤ) (Fin 1)) : ℤ :=
  if ∀ d, mNorm d = 1 → d ∈ v.visible then 1 else 0

open MobilityMatters.Assemble.GridEgo MobilityMatters.Graphs in
def w4Candidate (v : HopView (ℤ × ℤ) (Fin 1)) (r : ℤ) (d : ℤ × ℤ) : Prop :=
  mNorm d = 1 ∧ w4Probe r d ∈ v.visible ∧ w4Probe r (qRotInv d) ∉ v.visible

open Classical in
noncomputable def w4Rule : Rule 1 := fun v =>
  (0, if h : ∃ d, w4Candidate v (w4Inset v) d then .step (Classical.choose h) else .stay)

open MobilityMatters.Assemble.GridEgo in
/-- The visible offsets of the view of radius two; shared proof `dupW4_visible`
in `Shared/DupW4FrameRight.lean`. -/
private theorem w4_visible {a b : ℕ} (adv : Fin 4 → GFrame)
    (c : Fin 4 → (Fin a × Fin b) × Fin 1) (i : Fin 4) (d : ℤ × ℤ) (hd : mNorm d ≤ 2) :
    (adv i).fwd d ∈ (egoView a b 2 adv c i).visible ↔ A1W.inG a b (gAx (c i).1 + d) :=
  dupW4_visible adv c i d hd

open Classical MobilityMatters.Assemble.GridEgo in
private theorem w4_rule_at {a b : ℕ} {r w h k : ℤ}
    (hr : r = 0 ∨ r = 1) (hw : 0 < w) (hh : 0 < h) (hk : 0 ≤ k) (hl : k < 2 * (w + h))
    (ha : (a : ℤ) = 2 * r + w + 1) (hb : (b : ℤ) = 2 * r + h + 1)
    (adv : Fin 4 → GFrame) (c : Fin 4 → (Fin a × Fin b) × Fin 1) (i : Fin 4)
    (hf : (adv i).Oriented) (hp : gAx (c i).1 = w4Point r w h k) :
    (w4Rule (egoView a b 2 adv c i)).2 = .step ((adv i).fwd (w4Direction w h k)) := by
  let v := egoView a b 2 adv c i
  let f := adv i
  let u := w4Direction w h k
  have hu : mNorm u = 1 := w4_direction_unit w h k
  have hbox := w4_point_box (r := r) hw hh hk hl
  have hright := (w4_wall (r := r) hw hh hk hl hu).2 rfl
  have hprobe (d : ℤ × ℤ) (hd : mNorm d = 1) :
      w4Probe r (f.fwd d) ∈ v.visible ↔ w4Box r w h (w4Point r w h k + d) := by
    have he : w4Probe r (f.fwd d) = f.fwd (w4Probe r d) := by
      unfold w4Probe
      split_ifs <;> simp [GFrame.fwd_add]
    rw [he, w4_visible adv c i _ (w4_probe_norm r hd), hp]
    exact w4_probe_box hr hbox hd ha hb
  have hins : w4Inset v = r := by
    rcases hr with rfl | rfl
    · rw [w4Inset, ite_eq_right]
      intro hall
      have hd : mNorm (qRotInv u) = 1 := by rw [w4_right_norm]; exact hu
      apply hright.2
      apply (hprobe _ hd).1
      exact hall (f.fwd (qRotInv u)) (by rw [GFrame.mNorm_fwd, hd])
    · rw [w4Inset, ite_eq_left]
      intro d hd
      have he : mNorm (f.bwd d) = 1 := by rw [← f.mNorm_fwd, f.fwd_bwd, hd]
      rw [← f.fwd_bwd d, w4_visible adv c i _ (by omega : mNorm (f.bwd d) ≤ 2), hp]
      exact w4_inset_unit hbox he (by omega) (by omega)
  have hcand (d : ℤ × ℤ) (hd : mNorm d = 1) : w4Candidate v r (f.fwd d) ↔ d = u := by
    unfold w4Candidate
    rw [f.mNorm_fwd, hd, w4_frame_right f hf,
      hprobe d hd, hprobe _ (by rw [w4_right_norm, hd])]
    simpa only [true_and] using w4_wall (r := r) hw hh hk hl hd
  have hex : ∃ d, w4Candidate v (w4Inset v) d :=
    ⟨f.fwd u, by rw [hins]; exact (hcand u hu).2 rfl⟩
  have hchoose : Classical.choose hex = f.fwd u := by
    let chosen := Classical.choose hex
    have hh' : w4Candidate v r chosen :=
      hins ▸ (show w4Candidate v (w4Inset v) chosen from Classical.choose_spec hex)
    let d := f.bwd chosen
    have hfd : f.fwd d = chosen := f.fwd_bwd _
    have hd : mNorm d = 1 := by rw [← f.mNorm_fwd, hfd]; exact hh'.1
    have he := (hcand d hd).1 (hfd.symm ▸ hh')
    exact hfd.symm.trans (congrArg f.fwd he)
  change (w4Rule v).2 = _
  simp only [w4Rule, dite_eq_left hex, hchoose]
  rfl

open MobilityMatters.Assemble.GridEgo MobilityMatters.Common in
noncomputable def w4Program (a b : ℕ) : Algorithm (egoSystem a b 2 (Fin 1) 4) (Fin 1) :=
  { init := 0, initLight := (0 : Fin 1), compute := fun _ v => (0, w4Rule v) }

open Classical in
noncomputable def w4Count (σ : ℕ → Set (Fin 4)) (i : Fin 4) : ℕ → ℕ
  | 0 => 0
  | t + 1 => w4Count σ i t + if i ∈ σ t then 1 else 0

open Classical in
private theorem w4_count_reaches (σ : ℕ → Set (Fin 4)) (i : Fin 4)
    (hf : ∀ t, ∃ t' ≥ t, i ∈ σ t') (T n : ℕ) :
    ∃ t ≥ T, w4Count σ i t = w4Count σ i T + n := by
  have hit (m s : ℕ) (ha : i ∈ σ (s + m)) :
      ∃ t ≥ s, w4Count σ i t = w4Count σ i s + 1 := by
    induction m generalizing s with
    | zero =>
      exact ⟨s + 1, by omega, by simp [w4Count, show i ∈ σ s by simpa using ha]⟩
    | succ m ih =>
      by_cases h : i ∈ σ s
      · exact ⟨s + 1, by omega, by simp [w4Count, h]⟩
      · have h' : i ∈ σ (s + 1 + m) := by rwa [show s + 1 + m = s + (m + 1) by omega]
        obtain ⟨t, ht, he⟩ := ih (s + 1) h'
        exact ⟨t, by omega, by simpa [w4Count, h] using he⟩
  induction n with
  | zero => exact ⟨T, le_rfl, by simp⟩
  | succ n ih =>
    obtain ⟨s, hs, he⟩ := ih
    obtain ⟨u, hu, ha⟩ := hf s
    obtain ⟨t, ht, ht'⟩ := hit (u - s) s (by rwa [Nat.add_sub_of_le hu])
    exact ⟨t, by omega, by omega⟩

open Classical MobilityMatters.Assemble.GridEgo MobilityMatters.Common in
private theorem w4_follow {a b w h : ℕ} {r : ℤ}
    (hr : r = 0 ∨ r = 1) (hw : 0 < w) (hh : 0 < h)
    (ha : (a : ℤ) = 2 * r + w + 1) (hb : (b : ℤ) = 2 * r + h + 1)
    (e : Execution (egoSystem a b 2 (Fin 1) 4) (w4Program a b))
    (hor : ∀ t i, (e.adv t i).Oriented) (i : Fin 4)
    (hstart : gAx (e.conf 0 i).1.1 = w4Point r w h 0) (t : ℕ) :
    gAx (e.conf t i).1.1 = w4Point r w h (w4Count e.sched i t % (2 * (w + h)) : ℕ) := by
  induction t with
  | zero => simpa [w4Count] using hstart
  | succ t ih =>
    let k := w4Count e.sched i t % (2 * (w + h))
    have hk : k < 2 * (w + h) := Nat.mod_lt _ (by omega)
    change gAx (e.conf t i).1.1 = w4Point r w h k at ih
    let d := w4Direction w h k
    by_cases hact : i ∈ e.sched t
    · have hrule := w4_rule_at hr (by omega : 0 < (w : ℤ)) (by omega : 0 < (h : ℤ))
        (by omega : 0 ≤ (k : ℤ)) (by omega : (k : ℤ) < 2 * ((w : ℤ) + h))
        ha hb (e.adv t) (fun j => (e.conf t j).1) i (hor t i) ih
      have hnext := w4_next r hw hh hk
      have hlt := Nat.mod_lt (k + 1) (show 0 < 2 * (w + h) by omega)
      obtain ⟨q, hq⟩ := A1W.exists_node _ (w4_point_in_grid (k := (((k + 1) % (2 * (w + h)) : ℕ) : ℤ))
        (by omega) (by omega) (by omega) (by omega) (by omega) ha hb)
      have hdelta : gAx q - gAx (e.conf t i).1.1 = d := by rw [hq, hnext, ih, add_sub_cancel_left]
      rw [e.step_eq t]
      simp only [step, ite_eq_left hact]
      change gAx ((egoSystem a b 2 (Fin 1) 4).move (e.adv t) (fun j => (e.conf t j).1) i
        (w4Rule (egoView a b 2 (e.adv t) (fun j => (e.conf t j).1) i)).2) = _
      rw [hrule]
      have hm := A1W.ego_move_step' (φ := 2) (C := Fin 1) (e.adv t) (fun j => (e.conf t j).1)
        i d q hdelta (w4_direction_unit _ _ _)
      rw [show w4Direction w h k = d from rfl, hm, hq]
      simp only [w4Count, ite_eq_left hact]
      congr 2
      exact Nat.mod_add_mod _ _ _
    · rw [e.step_eq t]
      simp only [step, ite_eq_right hact, w4Count]
      exact ih

open MobilityMatters.Assemble.GridEgo in
def w4Start (a b : ℕ) (ha : 4 ≤ a) (hb : 4 ≤ b) (i : Fin 4) : Fin a × Fin b :=
  if i = 0 then (⟨0, by omega⟩, ⟨0, by omega⟩)
  else if i = 1 then (⟨1, by omega⟩, ⟨1, by omega⟩)
  else if i = 2 then (⟨2, by omega⟩, ⟨0, by omega⟩)
  else (⟨0, by omega⟩, ⟨2, by omega⟩)

open Classical MobilityMatters.Assemble.GridEgo in
private theorem w4_visits {a b w h : ℕ} {r : ℤ}
    (hr : r = 0 ∨ r = 1) (hw : 0 < w) (hh : 0 < h)
    (ha : (a : ℤ) = 2 * r + w + 1) (hb : (b : ℤ) = 2 * r + h + 1)
    (e : MobilityMatters.Common.Execution (egoSystem a b 2 (Fin 1) 4) (w4Program a b))
    (hor : ∀ t i, (e.adv t i).Oriented) (i : Fin 4)
    (hfair : ∀ t, ∃ t' ≥ t, i ∈ e.sched t')
    (hstart : gAx (e.conf 0 i).1.1 = w4Point r w h 0)
    {v : Fin a × Fin b} (hv : w4Box r w h (gAx v))
    (hwall : (gAx v).2 = r ∨ (gAx v).1 = r + w ∨ (gAx v).2 = r + h ∨ (gAx v).1 = r)
    (T : ℕ) : ∃ t ≥ T, (e.conf t i).1.1 = v := by
  obtain ⟨k, hk, he⟩ := w4_index hw hh hv hwall
  let n := w4Count e.sched i T
  let L := 2 * (w + h)
  have hle : n ≤ k + n * L := by
    have h := Nat.mul_le_mul_left n (show 1 ≤ L by dsimp [L]; omega)
    simp only [Nat.mul_one] at h
    omega
  obtain ⟨t, ht, ht'⟩ := w4_count_reaches e.sched i hfair T (k + n * L - n)
  have hmod : w4Count e.sched i t % L = k := by
    rw [ht', show w4Count e.sched i T = n from rfl, Nat.add_sub_of_le hle]
    simpa using Nat.mod_eq_of_lt hk
  refine ⟨t, ht, gAx_injective a b ?_⟩
  rw [w4_follow hr hw hh ha hb e hor i hstart t, hmod, he]

/-- Four oblivious one-colour robots perpetually explore the grids of this width. -/
theorem a1ThinWidth4 (a b : ℕ) (hsize : (a = 4 ∧ 4 ≤ b) ∨ (b = 4 ∧ 4 ≤ a)) :
    ∃ (start : Fin 4 → Fin a × Fin b) (rule : Rule 1),
      Explores (fun _ => 0) 0 start rule := by
  have ha : 4 ≤ a := by omega
  have hb : 4 ≤ b := by omega
  refine ⟨w4Start a b ha hb, w4Rule, ?_⟩
  intro e hstart hfair hor v T
  let ax := @MobilityMatters.Assemble.GridEgo.gAx a b
  have hx := v.1.isLt
  have hy := v.2.isLt
  have hax : ∀ i, ax (e.conf 0 i).1.1 = ax (w4Start a b ha hb i) := by
    intro i
    rw [hstart]
  by_cases hout : (ax v).2 = 0 ∨ (ax v).1 = (a : ℤ) - 1 ∨
      (ax v).2 = (b : ℤ) - 1 ∨ (ax v).1 = 0
  · let w := a - 1
    let h := b - 1
    obtain ⟨t, ht, hv⟩ := w4_visits (r := 0) (w := w) (h := h) (Or.inl rfl)
      (by dsimp [w]; omega) (by dsimp [h]; omega)
      (by dsimp [w]; omega) (by dsimp [h]; omega) e hor 0 (hfair 0)
      (by
        change ax (e.conf 0 _).1.1 = _
        rw [hax, w4_point_zero _ _ _ (by dsimp [w]; omega)]
        simp [ax, w4Start, MobilityMatters.Assemble.GridEgo.gAx])
      (v := v) (by simp only [w4Box, MobilityMatters.Assemble.GridEgo.gAx]; dsimp [w, h]; omega)
      (by simp only [ax, MobilityMatters.Assemble.GridEgo.gAx] at hout ⊢; dsimp [w, h]; omega) T
    exact ⟨t, ht, 0, hv⟩
  · let w := a - 3
    let h := b - 3
    obtain ⟨t, ht, hv⟩ := w4_visits (r := 1) (w := w) (h := h) (Or.inr rfl)
      (by dsimp [w]; omega) (by dsimp [h]; omega)
      (by dsimp [w]; omega) (by dsimp [h]; omega) e hor 1 (hfair 1)
      (by
        change ax (e.conf 0 _).1.1 = _
        rw [hax, w4_point_zero _ _ _ (by dsimp [w]; omega)]
        simp [ax, w4Start, MobilityMatters.Assemble.GridEgo.gAx])
      (v := v) (by simp only [w4Box, ax, MobilityMatters.Assemble.GridEgo.gAx] at hout ⊢; dsimp [w, h]; omega)
      (by simp only [ax, MobilityMatters.Assemble.GridEgo.gAx] at hout ⊢; dsimp [w, h]; omega) T
    exact ⟨t, ht, 1, hv⟩

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2
