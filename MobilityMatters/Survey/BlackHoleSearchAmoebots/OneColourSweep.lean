module
public import MobilityMatters.Survey.BlackHoleSearchAmoebots.OneColourReturn
@[expose] public section
/-!
# One colour and the proximity goal: the step of a sweep, and the nodes it misses

Hub task #7437 (continues #7431). Model: `model_proximity` of `ParticleModel.lean`, unchanged, with its
declared restrictions (three particles, no Δ start), rotations fixed for the run. Source:
[DiLuna2026Proximity], arXiv 2611.12170v1; pages are PDF pages. The source gives the particles a common
chirality only (p. 3), so the adversary chooses the three rotations.

All motions are in the round robin. "Solver" means: the one-colour rule solves every admitted instance of the
proximity goal. `LoneStays`, `Strip`, `Cut`, `Sweep` and "third outcome" are as in `OneColourReturn.lean`.
`Least`: the group sweeps with `E`, and every step with which it sweeps is a multiple of `E`. `bound` is the number
`3 (23 * 23 * 7) ^ 3`; it depends on nothing.

| Source | Lean name | Status |
|---|---|---|
| Corollary 2, second half (p. 6): 3 particles, 1 colour, proximity goal; row `obligation_lb_DiLuna2026Proximity_proximity_1` | `cor2_three_one` (`Lower.lean`) | STATED ONLY; neither proved nor refuted here |
| not in the source: **the step grows with the width for some rule**: `zigzag` sweeps the strip of width `W` with the least step `(W, 0)` | `oneColourSweep_grows` | PROVED for this rule, whose lone particles stay. Hypotheses: `3 ≤ W`; equal rotations; the strip between the sides 2 and 5; the straight start at the lower side. We do not claim that the rule is a solver |
| not in the source: **a sweep with the least step `e` enters at most `bound / e` of the nodes ahead of it**; if it enters all nodes that are far enough ahead, then `e ≤ bound`, for every width | `oneColourSweep_misses` | PROVED for all rotations. Hypotheses: solver; `LoneStays rule`; `2 ≤ W`; `Start s` in the strip |
| not in the source: between two far ends, a black hole at each of these missed nodes changes nothing until somebody reads the first end | `oneColourSweep_missed_hole` | PROVED for all rotations. Hypotheses as before; both ends at distance at least `n`, which depends on the rule, the rotations, the start, `W` and the time bound `R`. For a step at most `bound` the set of missed nodes may be empty |
| not in the source: the sweep back from an end misses nodes in the same way, also counting the nodes entered before the end | `oneColourSweep_back` | PROVED for all rotations. Hypotheses: solver; `LoneStays rule`; `Skew j k`; `2 ≤ W`; `Start s` in the strip with its end. The third outcome at the end is left as an alternative |
| not in the source: a bound on the step of a solver | - | NOT FORMALISED; open |
| not in the source: an exclusion of the sweep, by unequal rotations or otherwise | - | NOT FORMALISED; open |
| not in the source: the second end of a parallelogram; the third outcome at an end; returns by way of a side that is not parallel | - | NOT FORMALISED; open |

**No survey row is proved here.** If Corollary 2 holds, there is no solver, and the theorems with this
hypothesis (all but `oneColourSweep_grows`) are necessary conditions without an instance. They do not contradict
each other, so they do not prove Corollary 2.

## What this says about the step

* A general argument about one-colour rules whose lone particles stay cannot bound the step: `zigzag` goes up
  along one lattice direction and down along another one, so its step is the width.
* A solver pays for a large step: in one pass it enters at most the fraction `bound / e` of the nodes. So for a step
  above `bound` it needs more passes, and must come back from the ends at other places modulo the step.
* For a step at most `bound` nothing follows: `OneColourMotions.sweeper` finds the black hole for equal
  rotations on its areas. The theorems here hold for all rotations but do not use that they can differ.

## The proofs

* `zigzag`: each particle moves only in a few shapes of the group, one mover in each. `up_test`, `top_test`,
  `dn0_test`, `dn_test`, `bot_test` compute one piece of 12 to 18 turns in a window of height at most 11
  (`decide +kernel`, small); `phase` moves the window along the strip. The period has `27 W - 21` turns. The
  start does not come back up to translation inside a period (`round`), so no other step is possible.
* `least`: the shortest period divides each period (division with remainder).
* `count`: the group is together within 11 at each new node (`OneColourReturn.together`), so there are at most
  `bound (W + 1)` configurations at such times, with the turn and up to a translation along the strip. Two equal
  ones differ by a step, hence by a multiple of the least step, and enter the same class of nodes.
* `miss`: the strip has `(W + 1) e` classes of nodes modulo the step.

## What is left

A solver with steps above `bound` for large `W` is not excluded. An idea, not proved: for a fixed width the
motion between two far ends depends only on the class of the length modulo the steps
(`oneColourReturn_end_class`), so one would choose a length for which the group is back at the first end at the
same place modulo the step after a few passes. This needs the second end, and an exclusion of the third
outcome there. No search was made for this file. Import closure: 53 files (the task allows 62).
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots
open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter
namespace OneColourSweep
open Fresh OneColourFixedOpp OneColourProximity OneColourSide OneColourStarts OneColourNear OneColourMotions
  OneColourReturn

/-! ## The rule `zigzag`, in pieces -/

/-- An empty node. -/
def isE : Cell 1 → Bool
  | .empty => true
  | _ => false

/-- The action of `zigzag`: the first five cases for a group on a line in direction `1`, which moves up, and its
turn at the upper side; the others are their mirror images, for direction `5` and the lower side. -/
def zigAct (v : View 1) : Silbot.Action :=
  if isC (v.near 4) && (isC (v.far 4 4) || isC (v.far 1 1)) then .expand 1
  else if isC (v.far 1 1) && isC (v.far 0 1) then .expand 0
  else if isC (v.far 1 1) && isE (v.near 1) then .expand 1
  else if isC (v.near 1) && isC (v.near 4) && isB (v.far 1 1) then .expand 0
  else if isC (v.near 1) && isC (v.far 1 2) && !isB (v.near 4) then .expand 0
  else if isC (v.near 2) && (isC (v.far 2 2) || isC (v.far 5 5)) then .expand 5
  else if isC (v.far 5 5) && isC (v.far 0 5) then .expand 0
  else if isC (v.far 5 5) && isE (v.near 5) then .expand 5
  else if isC (v.near 5) && isC (v.near 2) && isB (v.far 5 5) then .expand 0
  else if isC (v.near 5) && isC (v.far 5 4) && !isB (v.near 2) then .expand 0
  else .stay

/-- **The rule** (ours): one colour, and the colour is never changed. -/
def zigzag (v : View 1) : Option (Fin 1) × Silbot.Action := (none, zigAct v)

/-- A window of the strip. -/
def Reg (lo hi : ℤ) (x : Node) : Prop := lo ≤ x.2 ∧ x.2 ≤ hi
instance (lo hi : ℤ) : DecidablePred (Reg lo hi) := fun _ => by unfold Reg; infer_instance

/-- The group on its way up, in direction `1`. -/
def upS : Fin 3 → Node := ![(0, 2), (0, 1), (0, 0)]
/-- The group after the turn at the upper side. -/
def dnS : Fin 3 → Node := ![(0, 2), (1, 1), (2, 0)]

/-- The group on its way down, in direction `5`; particle `0` is expanded. -/
def dnX : Cf := ![⟨(-1, 3), some (0, 2)⟩, ⟨(1, 1), none⟩, ⟨(2, 0), none⟩]
/-- The motion of `zigzag` in a window. -/
abbrev zc (lo hi : ℤ) (c : Cf) := rflow zigzag (fun _ => 0) (Reg lo hi) c
/-- The heights of the group stay in the window. -/
def Good (c : Cf) : Prop := (∀ i, -1 ≤ (c i).head.2 ∧ (c i).head.2 ≤ 3)
/-- The place of particle `0` relative to particle `2` on the way up. -/
def IsU (c : Cf) : Prop := (c 0).tail = none ∧ (c 0).head = (c 2).head + (0, 2)
instance : DecidablePred Good := fun _ => by unfold Good; infer_instance
instance : DecidablePred IsU := fun _ => by unfold IsU; infer_instance

theorem up_test : ∀ lo ∈ Finset.Icc (-4 : ℤ) 0, ∀ hi ∈ Finset.Icc (3 : ℤ) 7,
    (∀ i, zc lo hi (con upS) 12 i = shift (0,1) (con upS) i) ∧ ∀ m < 12, Good (zc lo hi (con upS) m) ∧
      0 ≤ (zc lo hi (con upS) m 2).head.2 ∧ (0 < m → ¬ IsU (zc lo hi (con upS) m)) := by decide +kernel
theorem top_test : ∀ lo ∈ Finset.Icc (-4 : ℤ) (-1),
    (∀ i, zc lo 2 (con upS) 15 i = con dnS i) ∧ ∀ m < 15, Good (zc lo 2 (con upS) m) ∧
      0 ≤ (zc lo 2 (con upS) m 2).head.2 := by decide +kernel
theorem dn0_test : ∀ lo ∈ Finset.Icc (-4 : ℤ) (-1),
    (∀ i, zc lo 2 (con dnS) 15 i = shift (1,-1) dnX i) ∧ ∀ m < 15, Good (zc lo 2 (con dnS) m) ∧
      ¬ IsU (zc lo 2 (con dnS) m) := by decide +kernel
theorem dn_test : ∀ lo ∈ Finset.Icc (-4 : ℤ) (-1), ∀ hi ∈ Finset.Icc (3 : ℤ) 7,
    (∀ i, zc lo hi dnX 15 i = shift (1,-1) dnX i) ∧ ∀ m < 15, Good (zc lo hi dnX m) ∧
      ¬ IsU (zc lo hi dnX m) := by decide +kernel
theorem bot_test : ∀ hi ∈ Finset.Icc (3 : ℤ) 7,
    (∀ i, zc 0 hi dnX 18 i = shift (2,0) (con upS) i) ∧ ∀ m < 18, Good (zc 0 hi dnX m) ∧
      (3 ∣ m → ¬ IsU (zc 0 hi dnX m)) := by decide +kernel

/-! ## Periods -/

section Periods
variable {rule : View 1 → Option (Fin 1) × Silbot.Action} {K : Fin 3 → ZMod 6}
  {H : Node → Prop} [DecidablePred H] {c : Cf} {E : Node}

theorem shift_inj {D D' : Node} {c : Cf} (h : shift D c = shift D' c) : D = D' :=
  add_left_cancel (congrArg (fun S => S.head) (congrFun h 0))

theorem iterS {F : ℕ → Cf} {r q : ℕ} (h : ∀ n, F (r + q + n) = shift E (F (r + n))) (a n : ℕ) :
    F (r + a * q + n) = shift (a • E) (F (r + n)) := by
  induction a with
  | zero => rw [zero_mul, add_zero, zero_smul, shift_zero]
  | succ a ih =>
    rw [show r + (a + 1) * q + n = r + q + (a * q + n) by ring, h, ← add_assoc, ih, shift_shift, succ_nsmul]

/-- One configuration twice at the same turn, up to a translation of the region: a sweep. -/
theorem sweep_of (hE : ∀ x, H (x + E) ↔ H x) {t u : ℕ} (htu : t < u) (h3 : t % 3 = u % 3)
    (h : rflow rule K H c u = shift E (rflow rule K H c t)) : Sweep rule K H c E := by
  have go : ∀ n, rflow rule K H c (u + n) = shift E (rflow rule K H c (t + n)) := by
    intro n
    induction n with
    | zero => exact h
    | succ n ih =>
      have e : tn (u + n) = tn (t + n) := Fin.ext (by simp only [tn]; omega)
      rw [← add_assoc, ← add_assoc, rflow, rflow, ih, e, ract_shift hE]
  refine ⟨3 * t, u - t, ⟨t, rfl⟩, by omega, by omega, fun n => ?_⟩
  rw [show 3 * t + (u - t) + n = u + (2 * t + n) by omega, go]
  congr 2; omega

/-- **The least step**: all steps with which a motion sweeps are multiples of one of them. -/
def Least (rule : View 1 → Option (Fin 1) × Silbot.Action) (K : Fin 3 → ZMod 6) (H : Node → Prop)
    [DecidablePred H] (c : Cf) (E : Node) : Prop :=
  Sweep rule K H c E ∧ ∀ V, Sweep rule K H c V → ∃ a : ℕ, 0 < a ∧ V = a • E

theorem least {V0 : Node} (h : Sweep rule K H c V0) : ∃ E, Least rule K H c E := by
  classical
  have hex : ∃ q, 3 ∣ q ∧ 0 < q ∧ ∃ E r, ∀ n, rflow rule K H c (r + q + n) = shift E (rflow rule K H c (r + n)) :=
    let ⟨r, q, _, h3, hq, h⟩ := h
    ⟨q, h3, hq, V0, r, h⟩
  obtain ⟨h3, hq, E, r, hE⟩ := Nat.find_spec hex
  have hmin := fun m (hm : m < Nat.find hex) => Nat.find_min hex hm
  generalize Nat.find hex = q at *
  refine ⟨E, ⟨3 * r, q, ⟨r, rfl⟩, h3, hq, fun n => ?_⟩, ?_⟩
  · rw [show 3 * r + q + n = r + q + (2 * r + n) by ring, hE]
    congr 2; ring
  rintro V ⟨r', q', -, h3', hq', hV⟩
  have hd := Nat.div_add_mod q' q
  have hlt := Nat.mod_lt q' hq
  obtain ⟨a, ha⟩ : ∃ a, a = q' / q := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = q' % q := ⟨_, rfl⟩
  rw [← ha, ← hb] at hd
  rw [← hb] at hlt
  -- the rest `b` of the longer period is a period
  have key : ∀ n, shift (a • E) (rflow rule K H c (r + r' + b + n)) = shift V (rflow rule K H c (r + r' + n)) := by
    intro n
    have h1 := iterS hE a (r' + b + n)
    have h2 := hV (r + n)
    rw [show r + a * q + (r' + b + n) = r' + q' + (r + n) by rw [← hd]; ring, h2] at h1
    rw [show r + r' + b + n = r + (r' + b + n) by ring, ← h1]
    congr 2; ring
  have hb0 : b = 0 := by
    by_contra hne
    refine hmin b hlt ⟨?_, by omega, V - a • E, r + r', fun n => ?_⟩
    · have h4 : 3 ∣ q * a := h3.mul_right a
      omega
    · have := congrArg (shift (-(a • E))) (key n)
      rw [shift_shift, shift_shift, add_neg_cancel, shift_zero, ← sub_eq_add_neg] at this
      exact this
  subst hb0
  have hVE := shift_inj (key 0)
  refine ⟨a, ?_, hVE.symm⟩
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · subst h0; omega
  · exact h0

end Periods

/-! ## The motion of `zigzag` in the strip -/

theorem reg_agree {c : Cf} {lo hi : ℤ} {n : ℕ}
    (h : ∀ m < n, Good (zc (max lo (-4)) (min hi 7) c m)) :
    ∀ m ≤ n, zc lo hi c m = zc (max lo (-4)) (min hi 7) c m := by
  simp only [Good, zc] at h
  refine agree fun m hm i d => ?_
  have h1 := h m hm i
  have key : ∀ y : Node, -3 ≤ y.2 → y.2 ≤ 5 → (Reg lo hi y ↔ Reg (max lo (-4)) (min hi 7) y) := fun y a b => by
    unfold Reg; omega
  have dv : ∀ d : ZMod 6, -1 ≤ (dirVec d).2 ∧ (dirVec d).2 ≤ 1 := by decide
  have h2 := dv d
  refine ⟨key _ ?_ ?_, fun e => ?_⟩
  · simp only [Prod.snd_add]; omega
  · simp only [Prod.snd_add]; omega
  · have h3 := dv e
    exact key _ (by simp only [Prod.snd_add]; omega) (by simp only [Prod.snd_add]; omega)

/-- The motion of `zigzag` in the strip, seen from the node `D`. -/
theorem window {W : ℤ} {c : Cf} (D : Node) {n : ℕ} {lo hi : ℤ} (hlo : lo = max (-W - D.2) (-4))
    (hhi : hi = min (-D.2) 7) (h : ∀ m < n, Good (zc lo hi c m)) :
    ∀ m ≤ n, rflow zigzag (fun _ => 0) (Strip 2 W) (shift D c) m = shift D (zc lo hi c m) := by
  intro m hm
  subst hlo hhi
  rw [← reg_agree h m hm]
  refine rflow_move (fun x => ?_) c m
  show (-W ≤ 0 * (x.1 + D.1) + 1 * (x.2 + D.2) ∧ 0 * (x.1 + D.1) + 1 * (x.2 + D.2) ≤ 0) ↔
    -W - D.2 ≤ x.2 ∧ x.2 ≤ -D.2
  omega

/-- The start: a straight group whose last particle is on the lower side. -/
def zigStart (W : ℤ) (i : Fin 3) : Node := upS i + (0, -W)

theorem zigStart_con (W : ℤ) : con (zigStart W) = shift (0, -W) (con upS) := rfl

/-- The motion of `zigzag` in the strip. -/
abbrev zs (W : ℤ) (t : ℕ) : Cf := rflow zigzag (fun _ => 0) (Strip 2 W) (con (zigStart W)) t

/-- The group is as at the start, up to a translation along the strip. -/
def Bot (W : ℤ) (c : Cf) : Prop := IsU c ∧ (c 2).head.2 = -W

theorem isU_shift {D : Node} {c : Cf} : IsU (shift D c) ↔ IsU c := by
  simp only [IsU, shift, shS, Option.map_eq_none_iff]
  rw [add_right_comm, add_left_inj]

/-- One phase of the motion. -/
theorem phase {W : ℤ} {k n : ℕ} {D D' : Node} {c c' : Cf} (h0 : zs W (3 * k) = shift D c) {lo hi : ℤ}
    (hlo : lo = max (-W - D.2) (-4)) (hhi : hi = min (-D.2) 7) (h : ∀ m < 3 * n, Good (zc lo hi c m))
    (hc : ∀ i, zc lo hi c (3 * n) i = shift D' c' i) :
    zs W (3 * (k + n)) = shift (D' + D) c' ∧ ∀ m < 3 * n, zs W (3 * k + m) = shift D (zc lo hi c m) := by
  have h1 : ∀ m ≤ 3 * n, zs W (3 * k + m) = shift D (zc lo hi c m) := fun m hm => by
    show rflow _ _ _ _ _ = _
    rw [rflow_add]
    exact (congrArg (fun c => rflow zigzag (fun _ => 0) (Strip 2 W) c m) h0).trans
      (window D hlo hhi h m hm)
  refine ⟨?_, fun m hm => h1 m hm.le⟩
  rw [mul_add, h1 _ le_rfl, show zc lo hi c (3 * n) = shift D' c' from funext hc, shift_shift]

theorem up_phase (w k : ℕ) (hk : k ≤ w + 1) : zs (w + 3) (3 * (4 * k)) = shift (0, -(w + 3) + k) (con upS) ∧
    ∀ m < 3 * (4 * k), 0 < m → ¬ Bot (w + 3) (zs (w + 3) m) := by
  induction k with
  | zero => exact ⟨by simp [zs, rflow, zigStart_con], fun m hm => by omega⟩
  | succ k ih =>
    obtain ⟨h0, h1⟩ := ih (by omega)
    have t := up_test (max (-k) (-4)) (Finset.mem_Icc.2 (by omega)) (min (w + 3 - k) 7)
      (Finset.mem_Icc.2 (by omega))
    obtain ⟨a, b⟩ := phase (n := 4) h0 (by simp only []; congr 1; ring) (by simp only []; congr 1; ring)
      (fun m hm => (t.2 m hm).1) t.1
    refine ⟨?_, fun m hm hm0 => ?_⟩
    · rw [show 4 * (k + 1) = 4 * k + 4 by ring, a]
      congr 1
      simp only [Prod.mk_add_mk, Nat.cast_add, Nat.cast_one]
      exact Prod.ext (by simp) (by simp only []; ring)
    · by_cases hlt : m < 3 * (4 * k)
      · exact h1 m hlt hm0
      · obtain ⟨r, rfl⟩ : ∃ r, m = 3 * (4 * k) + r := ⟨m - 3 * (4 * k), by omega⟩
        obtain ⟨-, t2, t3⟩ := t.2 r (by omega)
        rw [b r (by omega)]
        rintro ⟨u1, u2⟩
        rw [isU_shift] at u1
        by_cases hr : 0 < r
        · exact t3 hr u1
        · change (_ : ℤ) + (-((w : ℤ) + 3) + k) = _ at u2
          omega

theorem down_phase (w k : ℕ) (hk : k ≤ w) :
    zs (w + 3) (3 * (4 * (w + 1) + 10 + 5 * k)) = shift (1 + k, -3 - k) dnX ∧
    ∀ m < 3 * (4 * (w + 1) + 10 + 5 * k), 0 < m → ¬ Bot (w + 3) (zs (w + 3) m) := by
  induction k with
  | zero =>
    obtain ⟨h0, h1⟩ := up_phase w (w + 1) le_rfl
    have e : (-((w : ℤ) + 3) + (w + 1 : ℕ)) = -2 := by push_cast; ring
    rw [e] at h0
    have t := top_test (max (-w - 1) (-4)) (Finset.mem_Icc.2 (by omega))
    obtain ⟨a, b⟩ := phase (n := 5) (D' := 0) h0 (lo := max (-w - 1) (-4)) (hi := 2)
      (by simp only []; congr 1; ring) (by norm_num) (fun m hm => (t.2 m hm).1)
      (fun i => (t.1 i).trans (by rw [shift_zero]))
    rw [zero_add] at a
    have t' := dn0_test (max (-w - 1) (-4)) (Finset.mem_Icc.2 (by omega))
    obtain ⟨a', b'⟩ := phase (n := 5) a (lo := max (-w - 1) (-4)) (hi := 2)
      (by simp only []; congr 1; ring) (by norm_num) (fun m hm => (t'.2 m hm).1) t'.1
    refine ⟨?_, fun m hm hm0 => ?_⟩
    · rw [show 4 * (w + 1) + 10 + 5 * 0 = 4 * (w + 1) + 5 + 5 by ring, a']
      congr 1
    · by_cases hlt : m < 3 * (4 * (w + 1))
      · exact h1 m hlt hm0
      · by_cases hlt2 : m < 3 * (4 * (w + 1) + 5)
        · obtain ⟨r, rfl⟩ : ∃ r, m = 3 * (4 * (w + 1)) + r := ⟨m - 3 * (4 * (w + 1)), by omega⟩
          rw [b r (by omega)]
          rintro ⟨-, u2⟩
          have := (t.2 r (by omega)).2
          change (_ : ℤ) + -2 = _ at u2
          omega
        · obtain ⟨r, rfl⟩ : ∃ r, m = 3 * (4 * (w + 1) + 5) + r := ⟨m - 3 * (4 * (w + 1) + 5), by omega⟩
          rw [b' r (by omega)]
          rintro ⟨u1, -⟩
          rw [isU_shift] at u1
          exact (t'.2 r (by omega)).2 u1
  | succ k ih =>
    obtain ⟨h0, h1⟩ := ih (by omega)
    have t := dn_test (max (-w + k) (-4)) (Finset.mem_Icc.2 (by omega)) (min (3 + k) 7)
      (Finset.mem_Icc.2 (by omega))
    obtain ⟨a, b⟩ := phase (n := 5) h0 (by simp only []; congr 1; ring) (by simp only []; congr 1; ring)
      (fun m hm => (t.2 m hm).1) t.1
    refine ⟨?_, fun m hm hm0 => ?_⟩
    · rw [show 4 * (w + 1) + 10 + 5 * (k + 1) = 4 * (w + 1) + 10 + 5 * k + 5 by ring, a]
      congr 1
      simp only [Prod.mk_add_mk, Nat.cast_add, Nat.cast_one]
      exact Prod.ext (by simp only []; ring) (by simp only []; ring)
    · by_cases hlt : m < 3 * (4 * (w + 1) + 10 + 5 * k)
      · exact h1 m hlt hm0
      · obtain ⟨r, rfl⟩ : ∃ r, m = 3 * (4 * (w + 1) + 10 + 5 * k) + r :=
          ⟨m - 3 * (4 * (w + 1) + 10 + 5 * k), by omega⟩
        rw [b r (by omega)]
        rintro ⟨u1, -⟩
        rw [isU_shift] at u1
        exact (t.2 r (by omega)).2 u1

theorem round (w : ℕ) : zs (w + 3) (3 * (9 * w + 20)) = shift ((w : ℤ) + 3, 0) (zs (w + 3) (3 * 0)) ∧
    ∀ m < 3 * (9 * w + 20), 0 < m → 3 ∣ m → ¬ Bot (w + 3) (zs (w + 3) m) := by
  obtain ⟨h0, h1⟩ := down_phase w w le_rfl
  have t := bot_test (min (3 + w) 7) (Finset.mem_Icc.2 (by omega))
  obtain ⟨a, b⟩ := phase (n := 6) h0 (lo := 0) (hi := min (3 + w) 7)
    (by simp only []; rw [show -((w : ℤ) + 3) - (-3 - w) = 0 by ring]; rfl) (by simp only []; congr 1; ring)
    (fun m hm => (t.2 m hm).1) t.1
  refine ⟨?_, fun m hm hm0 h3 => ?_⟩
  · rw [show 9 * w + 20 = 4 * (w + 1) + 10 + 5 * w + 6 by ring, a]
    show _ = shift _ (shift (0, -((w : ℤ) + 3)) (con upS))
    rw [shift_shift]
    congr 1
    exact Prod.ext (by simp only [Prod.mk_add_mk]; ring) (by simp only [Prod.mk_add_mk]; ring)
  · by_cases hlt : m < 3 * (4 * (w + 1) + 10 + 5 * w)
    · exact h1 m hlt hm0
    · obtain ⟨r, rfl⟩ : ∃ r, m = 3 * (4 * (w + 1) + 10 + 5 * w) + r :=
        ⟨m - 3 * (4 * (w + 1) + 10 + 5 * w), by omega⟩
      rw [b r (by omega)]
      rintro ⟨u1, -⟩
      rw [isU_shift] at u1
      exact (t.2 r (by omega)).2 (by omega) u1

/-- The step of `zigzag` in the strip of width `w + 3` is `w + 3`. -/
theorem zig_least (w : ℕ) :
    Least zigzag (fun _ => 0) (Strip 2 (w + 3)) (con (zigStart (w + 3))) ((w : ℤ) + 3, 0) := by
  obtain ⟨h0, h1⟩ := round w
  have hsw : Sweep zigzag (fun _ => 0) (Strip 2 ((w : ℤ) + 3)) (con (zigStart (w + 3))) ((w : ℤ) + 3, 0) :=
    sweep_of_eq (strip_shift (by simp [hgt, ht, sd])) (by omega) h0
  refine ⟨hsw, ?_⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 3 * (9 * w + 20) := ⟨_, rfl⟩
  have hper : ∀ n, zs (w + 3) (0 + Q + n) = shift ((w : ℤ) + 3, 0) (zs (w + 3) (0 + n)) := fun n => by
    show rflow _ _ _ _ _ = shift _ (rflow _ _ _ _ _)
    rw [zero_add, zero_add, hQ, rflow_add]
    have h0' : rflow zigzag (fun _ => 0) (Strip 2 ((w : ℤ) + 3)) (con (zigStart (w + 3))) (3 * (9 * w + 20)) =
      shift ((w : ℤ) + 3, 0) (con (zigStart (w + 3))) := h0
    rw [h0', rflow_shift (strip_shift (by simp [hgt, ht, sd]))]
  rw [← hQ] at h1
  rintro V ⟨r, q, -, h3, hq, hV⟩
  have hV2 : V.2 = 0 := by
    have := rate (x := fun t => (zs (w + 3) t 0).head.2) (r := 0) (q := Q) (r' := r) (q' := q) (e := 0) (e' := V.2)
      (fun n => by simp only [hper]; rfl) (fun n => by simp only [zs, hV]; rfl)
    have hQ0 : (Q : ℤ) ≠ 0 := by omega
    rw [mul_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hQ0
  have hd := Nat.div_add_mod q Q
  have hlt := Nat.mod_lt q (show 0 < Q by omega)
  obtain ⟨b, hb⟩ : ∃ b, b = q / Q := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = q % Q := ⟨_, rfl⟩
  rw [← hb, ← hm] at hd
  rw [← hm] at hlt
  have e1 := iterS (F := zs (w + 3)) hper (r + b) m
  have e2 := iterS (F := zs (w + 3)) hper r 0
  have e3 := hV (r * Q - r)
  have hrQ : r ≤ r * Q := Nat.le_mul_of_pos_right r (by omega)
  rw [show r + q + (r * Q - r) = 0 + (r + b) * Q + m by rw [add_mul]; have := mul_comm Q b; omega,
    show r + (r * Q - r) = 0 + r * Q + 0 by omega] at e3
  have e4 := (e1.symm.trans e3).trans (congrArg (shift V) e2)
  rw [zero_add, zero_add, shift_shift] at e4
  have e5 := congrArg (shift (-((r + b) • (((w : ℤ) + 3, 0) : Node)))) e4
  rw [shift_shift, shift_shift, add_neg_cancel, shift_zero] at e5
  have hm0 : m = 0 := by
    by_contra hne
    refine h1 m hlt (by omega) (by
      have : 3 ∣ Q * b := (Dvd.intro _ hQ.symm).mul_right b
      omega) ?_
    rw [e5]
    refine ⟨isU_shift.2 (by show IsU (con (zigStart (w + 3))); simp [IsU, con, zigStart, upS]; ring), ?_⟩
    show (0 : ℤ) + -((w : ℤ) + 3) + _ = _
    simp [hV2]
  subst hm0
  have e6 := shift_inj ((shift_zero _).trans e5)
  refine ⟨b, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos b with h | h
    · subst h; omega
    · exact h
  · rw [add_smul] at e6
    have := eq_neg_of_add_eq_zero_left e6.symm
    rw [neg_neg] at this
    exact (add_left_cancel (this.trans rfl))

theorem zig_lone : LoneStays zigzag := by
  rintro v ⟨h1, h2⟩
  have a : ∀ d, isC (v.near d) = false := fun d => by rcases h1 d with h | h <;> rw [h] <;> rfl
  have b : ∀ d e, isC (v.far d e) = false := fun d e => by rcases h2 d e with h | h | h <;> rw [h] <;> rfl
  simp [zigzag, zigAct, a, b]

/-! ## How many nodes a sweep enters -/

section Count
variable {rule : View 1 → Option (Fin 1) × Silbot.Action} {K : Fin 3 → ZMod 6}
  {j k : ZMod 6} {W : ℤ} {E : Node}

/-- **The bound**: `3` turns, and for each particle `23 ^ 2` places around particle `0` and `7` shapes. It
depends neither on the rule nor on the rotations nor on the width. It is not optimised. -/
def bound : ℕ := 3 * (23 * 23 * 7) ^ 3

/-- What a configuration is up to a translation along the strip, with the turn. -/
def key (j : ZMod 6) (t : ℕ) (c : Cf) : ℤ × ℕ × (Fin 3 → Node × Option Node) :=
  (hgt j (c 0).head, t % 3, fun i => ((c i).head - (c 0).head, (c i).tail.map (· - (c i).head)))

/-- The possible values of `key`. -/
def keys (W : ℤ) : Finset (ℤ × ℕ × (Fin 3 → Node × Option Node)) :=
  Finset.Icc (-W) 0 ×ˢ Finset.range 3 ×ˢ Fintype.piFinset fun _ =>
    (Finset.Icc (-11) 11 ×ˢ Finset.Icc (-11) 11) ×ˢ insert none (Finset.univ.image fun d => some (dirVec d))

theorem keys_card (hW : 0 ≤ W) : ((keys W).card : ℤ) = bound * (W + 1) := by
  have h7 : (insert none (Finset.univ.image fun d : ZMod 6 => some (dirVec d))).card = 7 := by decide
  rw [keys, Finset.card_product, Finset.card_product, Fintype.card_piFinset_const, Finset.card_product, h7,
    Finset.card_product, Finset.card_range, Int.card_Icc, Int.card_Icc, bound]
  push_cast
  rw [Int.toNat_of_nonneg (by omega)]
  norm_num
  ring

theorem key_mem {t : ℕ} {c : Cf} (hv : ∀ i, Val (c i)) (h : Together 11 c) (h0 : Strip j W (c 0).head) :
    key j t c ∈ keys W := by
  simp only [key, keys, Finset.mem_product, Finset.mem_Icc, Finset.mem_range, Fintype.mem_piFinset,
    Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨h0, Nat.mod_lt _ (by decide), fun i => ⟨h i 0, ?_⟩⟩
  cases hw : (c i).tail with
  | none => exact Or.inl rfl
  | some w =>
    obtain ⟨d, hd⟩ := hv i w hw
    exact Or.inr ⟨d, by rw [hd]; simp⟩

theorem key_eq {t u : ℕ} {c c' : Cf} (h : key j t c = key j u c') :
    t % 3 = u % 3 ∧ c' = shift ((c' 0).head - (c 0).head) c ∧ hgt j ((c' 0).head - (c 0).head) = 0 := by
  simp only [key, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h2, funext fun i => ?_, by simp only [hgt, ht_sub] at h1 ⊢; omega⟩
  have h4 := congrFun h3 i
  rw [Prod.mk.injEq] at h4
  obtain ⟨h4, h5⟩ := h4
  have e1 : (c' i).head = (c i).head + ((c' 0).head - (c 0).head) := by
    rw [sub_eq_iff_eq_add] at h4
    rw [h4]; abel
  simp only [shift]
  revert e1 h5
  generalize c i = S, c' i = S', (c' 0).head - (c 0).head = D
  obtain ⟨p, a⟩ := S
  obtain ⟨p', a'⟩ := S'
  intro h5 (e1 : p' = p + D)
  subst e1
  cases a with
  | none => cases a' with
    | none => rfl
    | some y => simp at h5
  | some x => cases a' with
    | none => simp at h5
    | some y =>
      have h6 : x - p = y - (p + D) := by simpa using h5
      have : y = x + D := by
        rw [sub_eq_sub_iff_add_eq_add] at h6
        refine add_right_cancel (b := p) ?_
        rw [← h6]; abel
      subst this; rfl

/-- The node `y` is entered again and again, moved by multiples of `E`. -/
def Often (rule : View 1 → Option (Fin 1) × Silbot.Action) (K : Fin 3 → ZMod 6) (H : Node → Prop)
    [DecidablePred H] (c : Cf) (E x : Node) : Prop :=
  ∀ n0 : ℕ, ∃ n ≥ n0, ∃ t i, (rflow rule K H c t i).head = x + n • E

/-- **The counting**: the nodes that are entered far ahead lie in at most `bound * (W + 1)` classes modulo the
least step. -/
theorem count {c : Cf} (hW : 0 ≤ W) (hv : ∀ i, Val (c i))
    (hin : ∀ i, Strip j W (c i).head ∧ ∀ w, (c i).tail = some w → Strip j W w)
    (hE : Least rule K (Strip j W) c E) (hj : hgt j E = 0) (hk : Skew j k) (he : 0 < hgt k E) {B : ℤ}
    (hn : ∀ t, B ≤ hgt k (rflow rule K (Strip j W) c (t + 1) (tn t)).head → RNew rule K (Strip j W) c t →
      Together 11 (rflow rule K (Strip j W) c t))
    {M : Finset Node} (hM : ∀ x ∈ M, Strip j W x ∧ 0 ≤ hgt k x ∧ hgt k x < hgt k E)
    (ho : ∀ x ∈ M, Often rule K (Strip j W) c E x) : (M.card : ℤ) ≤ bound * (W + 1) := by
  classical
  have hE0 : E ≠ 0 := by rintro rfl; simp [hgt, ht] at he
  obtain ⟨n1, -, hn1⟩ := start_box fun i => (c i).head
  have hsm (x : Node) (n : ℕ) : hgt k (x + n • E) = hgt k x + n * hgt k E := by
    simp only [hgt]; rw [ht_add, ht_nsmul]
  -- the first visit
  have ex : ∀ x ∈ M, ∃ n t : ℕ, (rflow rule K (Strip j W) c (t + 1) (tn t)).head = x + n • E ∧
      Together 11 (rflow rule K (Strip j W) c t) := by
    intro x hx
    obtain ⟨n, hnn, hvis⟩ := ho x hx (B.natAbs + 2 * n1.natAbs + 1)
    obtain ⟨-, x0, -⟩ := hM x hx
    have hy : (B.natAbs + 2 * n1.natAbs + 1 : ℤ) ≤ hgt k (x + n • E) := by
      rw [hsm]
      have h1 : (n : ℤ) * 1 ≤ n * hgt k E := mul_le_mul_of_nonneg_left (by omega) (by positivity)
      have h2 : (B.natAbs + 2 * n1.natAbs + 1 : ℤ) ≤ n := by exact_mod_cast hnn
      omega
    generalize hyE : x + n • E = y at *
    have hs := Nat.find_spec hvis
    have hmin := fun m (hm : m < Nat.find hvis) => Nat.find_min hvis hm
    generalize Nat.find hvis = u at *
    obtain ⟨i, hi⟩ := hs
    cases u with
    | zero =>
      have h1 := (ht_box (sd_side k) (hn1 i)).2
      change (c i).head = y at hi
      rw [hi] at h1
      simp only [hgt] at hy
      omega
    | succ t =>
      have hit : i = tn t := by
        by_contra hne
        exact hmin t (by omega) ⟨i, by rw [← rflow_other hne]; exact hi⟩
      subst hit
      refine ⟨n, t, by rw [hi, hyE], hn t (by rw [hi]; omega) fun u hu l h => ?_⟩
      exact hmin u (by omega) ⟨l, h.trans hi⟩
  choose! n t h1 h2 using ex
  -- two first visits in the same configuration are in the same class
  have core : ∀ x ∈ M, ∀ y ∈ M, t x ≤ t y →
      key j (t x) (rflow rule K (Strip j W) c (t x)) = key j (t y) (rflow rule K (Strip j W) c (t y)) → x = y := by
    intro x hx y hy hxy h
    obtain ⟨e1, e2, e3⟩ := key_eq h
    generalize (rflow rule K (Strip j W) c (t y) 0).head - (rflow rule K (Strip j W) c (t x) 0).head = V at e2 e3
    obtain ⟨a, ha⟩ : ∃ a : ℕ, V = a • E := by
      rcases hxy.lt_or_eq with hlt | heq
      · obtain ⟨a, -, ha⟩ := hE.2 V (sweep_of (strip_shift e3) hlt e1 e2)
        exact ⟨a, ha⟩
      · rw [heq] at e2
        exact ⟨0, by rw [zero_smul]; exact (shift_inj ((shift_zero _).trans e2)).symm⟩
    have e4 : rflow rule K (Strip j W) c (t y + 1) = shift V (rflow rule K (Strip j W) c (t x + 1)) := by
      rw [rflow, rflow, show tn (t y) = tn (t x) from Fin.ext e1.symm, ← ract_shift (strip_shift e3), ← e2]
    have e5 : y + n y • E = x + n x • E + V := by
      rw [← h1 y hy, ← h1 x hx, e4, show tn (t y) = tn (t x) from Fin.ext e1.symm]; rfl
    obtain ⟨-, x0, x1⟩ := hM x hx
    obtain ⟨-, y0, y1⟩ := hM y hy
    have e6 := congrArg (hgt k) e5
    rw [ha, hsm, hsm, hsm] at e6
    have e7 := congrArg (hgt j) e5
    have hsj (x : Node) (n : ℕ) : hgt j (x + n • E) = hgt j x := by
      have : hgt j (x + n • E) = hgt j x + n * hgt j E := by simp only [hgt]; rw [ht_add, ht_nsmul]
      rw [this, hj, mul_zero, add_zero]
    rw [ha, hsj, hsj, hsj] at e7
    have e8 : hgt k y = hgt k x := by
      have := congrArg (· % hgt k E) e6
      simp only [Int.add_mul_emod_self_right] at this
      rwa [Int.emod_eq_of_lt y0 y1, Int.emod_eq_of_lt x0 x1] at this
    by_contra hne
    refine along_ne hk (E := x - y) (sub_ne_zero.2 hne) ?_ ?_ <;> simp only [hgt] at e7 e8 ⊢ <;>
      rw [ht_sub] <;> omega
  rw [← keys_card hW]
  refine Int.ofNat_le.2 (Finset.card_le_card_of_injOn
    (fun x => key j (t x) (rflow rule K (Strip j W) c (t x))) (fun x hx => ?_) fun x hx y hy h => ?_)
  · exact key_mem (rflow_val hv _) (h2 x hx) (rflow_in hin _ 0).1
  · rcases le_total (t x) (t y) with h' | h'
    · exact core x hx y hy h' h
    · exact (core y hy x hx h' h.symm).symm

/-- The nodes of one period of the strip. -/
theorem box_nodes (hk : Skew j k) (hW : 0 ≤ W) {e : ℤ} (he : 0 ≤ e) :
    ∃ X : Finset Node, (∀ x, x ∈ X ↔ Strip j W x ∧ 0 ≤ hgt k x ∧ hgt k x < e) ∧
      (X.card : ℤ) = (W + 1) * e := by
  classical
  choose f h1 h2 using node hk
  refine ⟨(Finset.Icc (-W) 0 ×ˢ Finset.Ico 0 e).image fun p => f p.1 p.2, fun x => ?_, ?_⟩
  · simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Finset.mem_Ico, Prod.exists]
    constructor
    · rintro ⟨a, b, h, rfl⟩
      simp only [Strip]; rw [h1, h2]; exact h
    · refine fun h => ⟨hgt j x, hgt k x, h, ?_⟩
      by_contra hne
      refine along_ne hk (E := _ - x) (sub_ne_zero.2 hne) ?_ ?_ <;> simp only [hgt] at h1 h2 ⊢ <;>
        rw [ht_sub] <;> first | rw [h1, sub_self] | rw [h2, sub_self]
  · rw [Finset.card_image_of_injOn, Finset.card_product, Int.card_Icc, Int.card_Ico]
    · push_cast
      rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]; ring
    · rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
      have h : f a b = f a' b' := h
      exact Prod.ext ((h1 a b).symm.trans (by rw [h, h1])) ((h2 a b).symm.trans (by rw [h, h2]))

/-- **The nodes that a motion misses.** The region `H` is a strip as far as the group sees from the time
`3 * R` on. -/
theorem miss {H : Node → Prop} [DecidablePred H] {s : Fin 3 → Node} (hW : 0 ≤ W) (hh : ∀ i, H (s i))
    (hHS : ∀ x, H x → Strip j W x) (hnew : ∀ t, RNew rule K H (con s) t → Together 11 (rflow rule K H (con s) t))
    {R : ℕ} (hag : ∀ t, rflow rule K (Strip j W) (rflow rule K H (con s) (3 * R)) t =
      rflow rule K H (con s) (3 * R + t))
    (hE : Least rule K H (con s) E) (hj : hgt j E = 0) (hk : Skew j k) (he : 0 < hgt k E) :
    ∃ M : Finset Node, (∀ x ∈ M, Strip j W x ∧ 0 ≤ hgt k x ∧ hgt k x < hgt k E) ∧
      (W + 1) * (hgt k E - bound) ≤ M.card ∧
      ∃ n0 : ℕ, ∀ x ∈ M, ∀ n ≥ n0, ∀ t i, (rflow rule K H (con s) t i).head ≠ x + n • E := by
  classical
  obtain ⟨c, hc⟩ : ∃ c, c = rflow rule K H (con s) (3 * R) := ⟨_, rfl⟩
  rw [← hc] at hag
  have hv : ∀ i, Val (c i) := fun i => hc ▸ rflow_val (con_val s) _ i
  have hin : ∀ i, Strip j W (c i).head ∧ ∀ w, (c i).tail = some w → Strip j W w := fun i => by
    have := rflow_in (rule := rule) (K := K) (H := H) (start_in hh) (3 * R) i
    rw [hc]; exact ⟨hHS _ this.1, fun w hw => hHS _ (this.2 w hw)⟩
  have hL : Least rule K (Strip j W) c E := by
    obtain ⟨⟨r, q, h3, h3', hq, h⟩, hmin⟩ := hE
    refine ⟨⟨r, q, h3, h3', hq, fun n => ?_⟩, ?_⟩
    · rw [hag, hag, show 3 * R + (r + q + n) = r + q + (3 * R + n) by ring, h]
      congr 2; ring
    · rintro V ⟨r, q, h3, h3', hq, h⟩
      refine hmin V ⟨3 * R + r, q, by omega, h3', hq, fun n => ?_⟩
      rw [show 3 * R + r + q + n = 3 * R + (r + q + n) by ring, ← hag, h, hag, add_assoc]
  obtain ⟨n1, -, hn1⟩ := start_box s
  have hlow : ∀ u ≤ 3 * R, ∀ i, hgt k (rflow rule K H (con s) u i).head ≤ 2 * (n1 + 3 * R) := fun u hu i => by
    have h1 := (ht_box (sd_side k) (rflow_box (rule := rule) (K := K) (H := H) (con_val s) hn1 u i)).2
    have : (u : ℤ) ≤ 3 * R := by exact_mod_cast hu
    simp only [hgt]; omega
  have hn : ∀ t, 2 * (n1 + 3 * R) + 1 ≤ hgt k (rflow rule K (Strip j W) c (t + 1) (tn t)).head →
      RNew rule K (Strip j W) c t → Together 11 (rflow rule K (Strip j W) c t) := by
    intro t h1 h2
    have e : tn (3 * R + t) = tn t := Fin.ext (by simp only [tn]; omega)
    rw [hag] at h1 ⊢
    refine hnew _ fun u hu l => ?_
    rw [e, add_assoc]
    by_cases huR : u ≤ 3 * R
    · intro h; have := hlow u huR l; rw [h] at this; omega
    · have := h2 (u - 3 * R) (by omega) l
      rw [hag, hag, show 3 * R + (u - 3 * R) = u by omega] at this
      exact this
  obtain ⟨X, hX, hXc⟩ := box_nodes hk hW he.le
  have h1 := count (M := X.filter fun x => Often rule K (Strip j W) c E x) hW hv hin hL hj hk he hn
    (fun x hx => (hX x).1 (Finset.mem_filter.1 hx).1) fun x hx => (Finset.mem_filter.1 hx).2
  have h2 := Finset.card_filter_add_card_filter_not (s := X) fun x => Often rule K (Strip j W) c E x
  refine ⟨X.filter fun x => ¬ Often rule K (Strip j W) c E x, fun x hx => (hX x).1 (Finset.mem_filter.1 hx).1,
    ?_, ?_⟩
  · have h3 : (X.card : ℤ) = (X.filter fun x => Often rule K (Strip j W) c E x).card +
        (X.filter fun x => ¬ Often rule K (Strip j W) c E x).card := by exact_mod_cast h2.symm
    linarith
  · have h3 : ∀ x ∈ X.filter fun x => ¬ Often rule K (Strip j W) c E x, ∃ n0 : ℕ, ∀ n ≥ n0, ∀ t i,
        (rflow rule K (Strip j W) c t i).head ≠ x + n • E := fun x hx => by
      have := (Finset.mem_filter.1 hx).2
      unfold Often at this; push Not at this; exact this
    choose! g hg using h3
    refine ⟨(X.filter fun x => ¬ Often rule K (Strip j W) c E x).sup g + (2 * (n1 + 3 * R) + 1).natAbs,
      fun x hx n hn t i h => ?_⟩
    by_cases ht : t ≤ 3 * R
    · have h4 := hlow t ht i
      rw [h] at h4
      have h5 : hgt k (x + n • E) = hgt k x + n * hgt k E := by simp only [hgt]; rw [ht_add, ht_nsmul]
      have h6 : (n : ℤ) * 1 ≤ n * hgt k E := mul_le_mul_of_nonneg_left (by omega) (by positivity)
      have h7 := ((hX x).1 (Finset.mem_filter.1 hx).1).2.1
      omega
    · have h4 := hg x hx n (by have := Finset.le_sup (f := g) hx; omega) (t - 3 * R) i
      rw [hag, show 3 * R + (t - 3 * R) = t by omega] at h4
      exact h4 h

/-- All steps of a motion are along the strip if one is, and lead to the same side. -/
theorem least_along {H : Node → Prop} [DecidablePred H] {c : Cf} {V : Node} (hE : Least rule K H c E)
    (hV : Sweep rule K H c V) (h0 : hgt j V = 0) :
    hgt j E = 0 ∧ ∀ k, 0 < hgt k V → 0 < hgt k E := by
  obtain ⟨a, ha, rfl⟩ := hE.2 V hV
  have ha' : (0 : ℤ) < a := by exact_mod_cast ha
  simp only [hgt] at h0 ⊢
  rw [ht_nsmul] at h0
  refine ⟨(mul_eq_zero.1 h0).resolve_left ha'.ne', fun k hk => ?_⟩
  rw [ht_nsmul] at hk
  exact (mul_pos_iff_of_pos_left ha').1 hk

end Count

/-- The straight start is a start. -/
theorem zig_start (W : ℤ) : Start (zigStart W) := by
  have h0 : zigStart W 0 ∈ Set.range (zigStart W) := ⟨0, rfl⟩
  have h1 : zigStart W 1 ∈ Set.range (zigStart W) := ⟨1, rfl⟩
  have h2 : zigStart W 2 ∈ Set.range (zigStart W) := ⟨2, rfl⟩
  have a0 : (induced (Set.range (zigStart W))).Adj ⟨_, h1⟩ ⟨_, h0⟩ :=
    show lattice.Adj (zigStart W 1) (zigStart W 0) from ⟨1, by simp [zigStart, upS, dirVec]; ring⟩
  have a2 : (induced (Set.range (zigStart W))).Adj ⟨_, h1⟩ ⟨_, h2⟩ :=
    show lattice.Adj (zigStart W 1) (zigStart W 2) from ⟨4, by simp [zigStart, upS, dirVec]⟩
  refine ⟨fun a b h => ?_, SimpleGraph.connected_iff_exists_forall_reachable _ |>.2 ⟨⟨_, h1⟩, ?_⟩, fun h => ?_⟩
  · have h' : upS a = upS b := add_right_cancel h
    clear h
    revert a b; decide
  · rintro ⟨_, ⟨i, rfl⟩⟩
    fin_cases i
    · exact a0.reachable
    · exact SimpleGraph.Reachable.refl _
    · exact a2.reachable
  · obtain ⟨d, hd⟩ := h 0 2 (by decide)
    have hd' : upS 2 + (0, -W) = upS 0 + (0, -W) + dirVec d := hd
    rw [add_right_comm, add_left_inj] at hd'
    clear hd
    revert d; decide

end OneColourSweep

/-! ## The results -/

open OneColourSweep OneColourReturn OneColourNear OneColourMotions OneColourProximity OneColourSide Fresh in
/-- **No bound for all rules: a rule whose step grows with the width.** The rule `zigzag` has one colour, and its
lone particles stay. For equal rotations and every width `W ≥ 3`, from the straight start at the lower side, the
group sweeps in the strip between side `2` and side `5` with the step `(W, 0)`; and every step with which it
sweeps is a multiple `(a W, 0)`, `a ≥ 1`. We do not say that `zigzag` is a solver, and nothing about other
rotations. -/
theorem oneColourSweep_grows {W : ℤ} (hW : 3 ≤ W) : LoneStays zigzag ∧
    Start (zigStart W) ∧ (∀ i, Strip 2 W (zigStart W i)) ∧
    Sweep zigzag (fun _ => 0) (Strip 2 W) (con (zigStart W)) (W, 0) ∧
    ∀ E, Sweep zigzag (fun _ => 0) (Strip 2 W) (con (zigStart W)) E → ∃ a : ℕ, 0 < a ∧ E = (a * W, 0) := by
  obtain ⟨w, rfl⟩ : ∃ w : ℕ, W = w + 3 := ⟨(W - 3).toNat, by omega⟩
  refine ⟨zig_lone, ?_, ?_, (zig_least w).1, fun E hE => ?_⟩
  · exact zig_start _
  · intro i
    fin_cases i <;> simp [Strip, hgt, ht, sd, zigStart, upS] <;> omega
  · obtain ⟨a, ha, rfl⟩ := (zig_least w).2 E hE
    exact ⟨a, ha, by simp⟩

open OneColourSweep OneColourReturn OneColourNear OneColourMotions OneColourProximity OneColourSide Fresh in
/-- **A sweep with a large step misses nodes.** Let a one-colour rule solve every admitted instance, and let its
lone particles stay. In the strip of width `W ≥ 2` between side `j` and the opposite side, for all rotations and
every start, there is a least step `E ≠ 0` along the strip: the group sweeps with `E`, and all its steps are
multiples of `E`. For each side `k` toward which `E` leads, with `e = hgt k E`:
* of the `(W + 1) e` nodes of the strip with heights `0 ≤ hgt k x < e`, at least `(W + 1) (e - bound)` are
  such that nobody ever enters `x + n E`, for all `n` from some `n0` on;
* so, if the group enters every node of the strip that is far enough ahead, then `e ≤ bound`.
`bound` does not depend on the rule, the rotations, the start or the width. -/
theorem oneColourSweep_misses (rule : View 1 → Option (Fin 1) × Silbot.Action)
    (out : View 1 → Finset (List (ZMod 6)))
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w) (hl : LoneStays rule)
    (K : Fin 3 → ZMod 6) (j : ZMod 6) {W : ℤ} (hW : 2 ≤ W) {s : Fin 3 → Node} (h0 : Start s)
    (hh : ∀ i, Strip j W (s i)) :
    ∃ E, E ≠ 0 ∧ hgt j E = 0 ∧ Least rule K (Strip j W) (con s) E ∧ ∀ k, Skew j k → 0 < hgt k E →
      (∃ M : Finset Node, (∀ x ∈ M, Strip j W x ∧ 0 ≤ hgt k x ∧ hgt k x < hgt k E) ∧
        (W + 1) * (hgt k E - bound) ≤ M.card ∧
        ∃ n0 : ℕ, ∀ x ∈ M, ∀ n ≥ n0, ∀ t i, (rflow rule K (Strip j W) (con s) t i).head ≠ x + n • E) ∧
      ((∃ m, ∀ x, Strip j W x → m ≤ hgt k x → ∃ t i, (rflow rule K (Strip j W) (con s) t i).head = x) →
        hgt k E ≤ bound) := by
  have hL := long_strip' (j := j) hW
  obtain ⟨V, hV0, hVj, hV⟩ := (oneColourReturn_strip rule out hsol K j hW h0 hh).1 hl
  obtain ⟨E, hE⟩ := least hV
  obtain ⟨hEj, -⟩ := least_along hE hV hVj
  refine ⟨E, drift_ne hL hsol h0 hh hE.1.drift, hEj, hE, fun k hk he => ?_⟩
  have key := miss (R := 0) (by omega) hh (fun _ h => h) (fun t ht => together hL.like hl h0 hh hsol ht)
    (fun t => by rw [mul_zero, zero_add]; rfl) hE hEj hk he
  refine ⟨key, ?_⟩
  obtain ⟨M, hM, hc, n0, hn⟩ := key
  rintro ⟨m, hm⟩
  by_contra hlt
  have hpos : 0 < (W + 1) * (hgt k E - bound) := mul_pos (by omega) (by omega)
  obtain ⟨x, hx⟩ : M.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨x1, x2, -⟩ := hM x hx
  have hsm (j : ZMod 6) (n : ℕ) : hgt j (x + n • E) = hgt j x + n * hgt j E := by
    simp only [hgt]; rw [ht_add, ht_nsmul]
  obtain ⟨t, i, h⟩ := hm (x + (n0 + m.natAbs) • E) (by
    unfold Strip; rw [hsm, hEj, mul_zero, add_zero]; exact x1) (by
    rw [hsm]
    have : ((n0 + m.natAbs : ℕ) : ℤ) * 1 ≤ (n0 + m.natAbs : ℕ) * hgt k E :=
      mul_le_mul_of_nonneg_left (by omega) (by positivity)
    have := le_abs_self m
    push_cast at *
    omega)
  exact hn x hx _ (by omega) t i h

open OneColourSweep OneColourReturn OneColourNear OneColourMotions OneColourProximity OneColourSide
  OneColourFixedOpp Fresh in
/-- **A black hole that the first sweep misses, between two ends.** Hypotheses as in `oneColourSweep_misses`. There
is a least step `E ≠ 0`, and for each side `k` toward which it leads a set `M` of at least
`(W + 1) (hgt k E - bound)` nodes, no two in the same class modulo `E`, and `n0`, such that for every `R`, in every
parallelogram of width `W` whose ends are at distance at least some `n`: with the black hole at any of its nodes
`x + a E`, `x ∈ M`, `a ≥ n0`, the group moves as without a black hole up to a time `T ≥ R` at which somebody
reads the end `k`, and all three particles are alive then. -/
theorem oneColourSweep_missed_hole (rule : View 1 → Option (Fin 1) × Silbot.Action)
    (out : View 1 → Finset (List (ZMod 6)))
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w) (hl : LoneStays rule)
    (K : Fin 3 → ZMod 6) (j : ZMod 6) {W : ℤ} (hW : 2 ≤ W) {s : Fin 3 → Node} (h0 : Start s)
    (hh : ∀ i, Strip j W (s i)) :
    ∃ E, E ≠ 0 ∧ hgt j E = 0 ∧ Least rule K (Strip j W) (con s) E ∧ ∀ k, Skew j k → 0 < hgt k E →
      ∃ (M : Finset Node) (n0 : ℕ), (∀ x ∈ M, Strip j W x ∧ 0 ≤ hgt k x ∧ hgt k x < hgt k E) ∧
        (W + 1) * (hgt k E - bound) ≤ M.card ∧
        ∀ R : ℕ, ∃ n : ℤ, ∀ m m', n ≤ m → n ≤ m' → ∀ A : Area,
          (∀ x, A.Has x ↔ Strip j W x ∧ -m' ≤ hgt k x ∧ hgt k x ≤ m) →
          ∃ T ≥ R, (∃ i, m - 2 < hgt k (rflow rule K (Strip j W) (con s) T i).head) ∧
            ∀ x ∈ M, ∀ a ≥ n0, ∀ t ≤ T, sq rule A K (x + a • E) rr (emb (con s)) t =
              emb (rflow rule K (Strip j W) (con s) t) := by
  obtain ⟨E, hE0, hEj, hE, h⟩ := oneColourSweep_misses rule out hsol hl K j hW h0 hh
  obtain ⟨V, hV0, hVj, hV, -, hfirst⟩ := oneColourReturn_first_end rule out hsol hl K j hW h0 hh
  refine ⟨E, hE0, hEj, hE, fun k hk he => ?_⟩
  obtain ⟨⟨M, hM, hc, n0, hn⟩, -⟩ := h k hk he
  refine ⟨M, n0, hM, hc, fun R => ?_⟩
  have hkV : 0 < hgt k V := by
    obtain ⟨a, ha, rfl⟩ := hE.2 V hV
    have : hgt k (a • E) = a * hgt k E := by simp only [hgt]; rw [ht_nsmul]
    rw [this]; exact mul_pos (by exact_mod_cast ha) he
  obtain ⟨n, hn'⟩ := hfirst k hkV R
  refine ⟨n, fun m m' hm hm' A hA => ?_⟩
  obtain ⟨T, hTR, hag, -, i, hi⟩ := hn' m m' hm hm' A hA
  refine ⟨T, hTR, ⟨i, by rw [← hag T le_rfl]; exact hi⟩, fun x hx a ha t ht => ?_⟩
  obtain ⟨n1, -, hn1⟩ := start_box s
  rw [run_region (rule := rule) (K := K) (H := A.Has) (A := A) (N := n1 + T) (T := T) (fun _ _ => Iff.rfl)
    (fun u hu i => (rflow_box (con_val s) hn1 u i).mono (by have : (u : ℤ) ≤ T := by exact_mod_cast hu.le
                                                            omega))
    (fun u hu i => by rw [hag (u + 1) hu]; exact hn x hx a ha _ i) t ht, hag t ht]

open OneColourSweep OneColourReturn OneColourNear OneColourMotions OneColourProximity OneColourSide Fresh in
/-- **The way back misses nodes too.** Hypotheses as in `oneColourReturn_after_end`: the strip of width `W ≥ 2` with an
end at height `m` above side `k`. Either the third outcome occurs at this end, or there is a least step `F`
along the strip, away from the end; and of the `(W + 1) f` nodes `x` of the strip with `0 ≤ hgt (k + 3) x < f`,
`f = hgt (k + 3) F`, at least `(W + 1) (f - bound)` are such that nobody enters `x + n F` for `n ≥ n0` during the
whole motion, before and after the end. -/
theorem oneColourSweep_back (rule : View 1 → Option (Fin 1) × Silbot.Action)
    (out : View 1 → Finset (List (ZMod 6)))
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w) (hl : LoneStays rule)
    (K : Fin 3 → ZMod 6) {j k : ZMod 6} (hk : Skew j k) {W : ℤ} (hW : 2 ≤ W) (m : ℤ) {s : Fin 3 → Node}
    (h0 : Start s) (hh : ∀ i, Cut j W k m (s i)) :
    (∃ F, hgt j F = 0 ∧ 0 < hgt (k + 3) F ∧ Least rule K (Cut j W k m) (con s) F ∧
      ∃ M : Finset Node, (∀ x ∈ M, Strip j W x ∧ 0 ≤ hgt (k + 3) x ∧ hgt (k + 3) x < hgt (k + 3) F) ∧
        (W + 1) * (hgt (k + 3) F - bound) ≤ M.card ∧
        ∃ n0 : ℕ, ∀ x ∈ M, ∀ n ≥ n0, ∀ t i, (rflow rule K (Cut j W k m) (con s) t i).head ≠ x + n • F) ∨
    ∀ T : ℕ, ∃ r ≥ T, 3 ∣ r ∧ Together 17 (rflow rule K (Cut j W k m) (con s) r) ∧
      (∀ i, hgt k (rflow rule K (Cut j W k m) (con s) r i).head ≤ -T) ∧
      Apart (rflow rule K (Strip j W) (rflow rule K (Cut j W k m) (con s) r)) := by
  rcases oneColourReturn_after_end rule out hsol hl K hk hW m h0 hh with ⟨V, hVj, hVk, hV⟩ | h
  swap
  · exact Or.inr h
  left
  have hL := long_cut hk hW m
  obtain ⟨F, hF⟩ := least hV
  obtain ⟨hFj, hFk⟩ := least_along hF hV hVj
  have hF3 : 0 < hgt (k + 3) F := hFk _ (by rw [hgt_opp]; omega)
  refine ⟨F, hFj, hF3, hF, ?_⟩
  -- from some time on nobody reads the end
  obtain ⟨B, hB⟩ := below (con_val s) hV.drift hVk.le
  obtain ⟨r, q, ⟨r1, rfl⟩, ⟨q1, rfl⟩, hq, hper⟩ := hV
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = B.natAbs + m.natAbs + 2 := ⟨_, rfl⟩
  have hfar : ∀ n i, hgt k (rflow rule K (Cut j W k m) (con s) (3 * (r1 + a * q1) + n) i).head ≤ m - 2 := by
    intro n i
    rw [show 3 * (r1 + a * q1) + n = 3 * r1 + a * (3 * q1) + n by ring,
      iterS (F := rflow rule K (Cut j W k m) (con s)) hper a n]
    have h1 := hB (3 * r1 + n) i
    have h2 : hgt k (a • V) = a * hgt k V := by simp only [hgt]; rw [ht_nsmul]
    have h3 : (a : ℤ) * hgt k V ≤ a * -1 := mul_le_mul_of_nonneg_left (by omega) (by positivity)
    simp only [hgt] at h1 h2 h3 ⊢
    rw [OneColourStarts.ht_shift, h2]
    omega
  refine miss (R := r1 + a * q1) (by omega) hh (fun _ h => h.1) (fun t ht => together hL.like hl h0 hh hsol ht)
    (fun t => ?_) hF hFj (skew_opp hk) hF3
  rw [rflow_add]
  refine agree (T := t) (fun u _ i d => ?_) t le_rfl
  have h1 := hfar u i
  rw [rflow_add] at h1
  have h2 := same_cut (j := j) (W := W) h1 d
  exact ⟨h2.1.symm, fun e => (h2.2 e).symm⟩

end MobilityMatters.Survey.BlackHoleSearchAmoebots
