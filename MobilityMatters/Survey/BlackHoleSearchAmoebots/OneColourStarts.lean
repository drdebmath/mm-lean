module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.OneColourPair

@[expose] public section

/-!
# One colour and the proximity goal: the same start at two sides, and a start deep in the area

Hub task #7417 (continues #7405). Model: `model_proximity` of `ParticleModel.lean`, unchanged, with its
declared restrictions (three particles, no Δ start), rotations fixed for the run. Source:
[DiLuna2026Proximity], arXiv 2611.12170v1; pages are PDF pages. The source gives the particles a common
chirality only (p. 3), so the adversary chooses the three rotations.

A *deep* start is a start moved so far into the half-plane that its depth is at least a bound `n`. The
bound depends on the rule, the rotations, the start and the side. All motions are in the round robin.
The outcomes at a side are those of `oneColourMotions_side`: `Along` (first), `Inward` (second),
`Splits` (third), and `Waits`, the third outcome in the form of `oneColourUnequal_side`.

| Source | Lean name | Status |
|---|---|---|
| Corollary 2, second half (p. 6): 3 particles, 1 colour, proximity goal; row `obligation_lb_DiLuna2026Proximity_proximity_1` | `cor2_three_one` (`Lower.lean`) | STATED ONLY; neither proved nor refuted here |
| not in the source: one vector `D ≠ 0` decides, for a deep start, what happens at each of the six sides, unless the group separates for ever in the plane | `oneColourStarts_vector` | PROVED for all rotations. Hypotheses: the rule solves every admitted instance; `Start s`. Nothing is assumed about a particle that sees nobody |
| not in the source: a deep start at two opposite sides: one of the two outcomes is the second one and no other, or both are the first one and no other | `oneColourStarts_opposite` | PROVED for all rotations. Hypotheses: the rule solves every admitted instance; a particle that sees nobody and no boundary stays (`(rule seesNone).2 = .stay`); `Side a b`; `Start s` |
| not in the source: so the pairs (third, third), (first, third) and (third, first) do not occur at two opposite sides from a deep start | `oneColourStarts_pairs` | PROVED. Hypotheses as before |
| not in the source: in the third outcome the configuration from which the group separates is not an initial configuration, and no initial configuration leads to it in the plane | `oneColourStarts_side` | PROVED for all rotations, every start in the half-plane, deep or not. Hypotheses: the rule solves every admitted instance; `LoneStays rule`; `Side a b`; `Start s` |
| not in the source: the rules `shuttle c κ` of `OneColourPair.lean`, which have the third outcome, are not solvers | `oneColourStarts_shuttle_fails` | PROVED for all `c`, `κ` and every output rule. No hypothesis |
| not in the source: the same exclusions for a start near a side, or at two sides that are not parallel | - | NOT FORMALISED; open |
| not in the source: lone particles that walk, if the group separates for ever in the plane | - | NOT FORMALISED; open |

**No survey row is proved here.** If Corollary 2 holds, no rule satisfies the hypothesis that it solves
every admitted instance; the first four theorems are then necessary conditions for a solver without an
instance. They do not contradict each other, so they do not prove Corollary 2.

## The proofs

* In the plane the motion of a solver from a start is periodic up to a translation `D ≠ 0`
  (`oneColourProximity_solver`). `D` does not depend on a side.
* `deep_run`: if `D` does not lead to the side, the depth of the group stays bounded from below by that of
  the start minus a constant. A deep start therefore never reads the boundary, and the motion at the side is the
  motion in the plane. It is periodic with `D`; so the group stays together, which excludes the third
  outcome, and the sign of `ht a b D` separates the first two (`rate`).
* `reaches`: if `D` leads to the side, somebody reads the boundary at some time, from every start.
* At opposite sides the height of `D` has opposite signs. So the group reaches at most one of them.
* `not_apart`: from an initial configuration the group of a solver whose lone particles stay does not
  separate in the plane. In the third outcome it does. So the third outcome needs the boundary.
* `shuttle_apart`: from its own start, but without a side, the pair of `shuttle c κ` walks away from the third
  particle for ever. This is the use of a second start: at the side the pair comes back over old nodes,
  far from the side it does not come back.

## What is left

The exclusions are for deep starts. After the group has reached a side it is no longer in a deep initial
configuration, and nothing is proved about which outcomes can follow each other there.
No search was made for this file.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

namespace OneColourStarts

open Fresh OneColourFixedOpp OneColourProximity OneColourSide

/-! ## The outcomes at a side -/

section Outcomes
variable (rule : View 1 → Option (Fin 1) × Silbot.Action) (K : Fin 3 → ZMod 6) (a b : ℤ) (c : Cf)

/-- The first outcome of `oneColourMotions_side`: a periodic motion along the side. -/
def Along : Prop := ∃ E, E ≠ 0 ∧ ht a b E = 0 ∧ RDrift rule K (Half a b) c E

/-- The second outcome: from some time on, a periodic motion away from the side that does not read it. -/
def Inward : Prop := ∃ D, ht a b D < 0 ∧ ∃ r q, 0 < q ∧ ∀ n,
  (∀ i, ht a b (rflow rule K (Half a b) c (r + n) i).head ≤ -2) ∧
  rflow rule K (Half a b) c (r + q + n) = shift D (rflow rule K (Half a b) c (r + n))

/-- The third outcome: deeper and deeper, in configurations that separate for ever in the plane. -/
def Splits : Prop := ∀ T : ℕ, ∃ r ≥ T, 3 ∣ r ∧ (∀ i, ht a b (rflow rule K (Half a b) c r i).head ≤ -T) ∧
  Apart (flow rule K (rflow rule K (Half a b) c r))

/-- The third outcome of `oneColourUnequal_side`: particle 2 waits alone, at any distance. -/
def Waits : Prop := ∀ R T : ℕ, ∃ r ≥ T, (∀ i, ht a b (rflow rule K (Half a b) c r i).head ≤ -T) ∧
  Box 1000 ((rflow rule K (Half a b) c r 0).head - (rflow rule K (Half a b) c r 1).head) ∧
  ¬ Box R ((rflow rule K (Half a b) c r 2).head - (rflow rule K (Half a b) c r 0).head) ∧
  ¬ Box R ((rflow rule K (Half a b) c r 2).head - (rflow rule K (Half a b) c r 1).head)

/-- Nobody ever reads the boundary, and the motion is the motion in the plane. -/
def Unseen : Prop := ∀ t, rflow rule K (Half a b) c t = flow rule K c t ∧
  ∀ i, ht a b (rflow rule K (Half a b) c t i).head ≤ -2

/-- Only the first outcome. -/
def OnlyAlong : Prop := Along rule K a b c ∧ ¬ Inward rule K a b c ∧ ¬ Splits rule K a b c ∧ ¬ Waits rule K a b c

/-- Only the second outcome. -/
def OnlyInward : Prop :=
  Inward rule K a b c ∧ ¬ Along rule K a b c ∧ ¬ Splits rule K a b c ∧ ¬ Waits rule K a b c

end Outcomes

/-! ## Sequences that are periodic up to a constant -/

theorem iter {x : ℕ → ℤ} {r q : ℕ} {e : ℤ} (h : ∀ n, x (r + q + n) = x (r + n) + e) (k n : ℕ) :
    x (r + k * q + n) = x (r + n) + k * e := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show r + (k + 1) * q + n = r + q + (k * q + n) by ring, h, ← add_assoc, ih]
    push_cast; ring

/-- Two periods of one sequence have the same rate. -/
theorem rate {x : ℕ → ℤ} {r q r' q' : ℕ} {e e' : ℤ} (h : ∀ n, x (r + q + n) = x (r + n) + e)
    (h' : ∀ n, x (r' + q' + n) = x (r' + n) + e') : (q' : ℤ) * e = q * e' := by
  have h1 := iter h q' r'
  have h2 := iter h' q r
  rw [show r' + q * q' + r = r + q' * q + r' by ring, show r' + r = r + r' by ring] at h2
  linarith

/-! ## A deep start -/

section Deep
variable {rule : View 1 → Option (Fin 1) × Silbot.Action} {K : Fin 3 → ZMod 6} {a b : ℤ}

theorem flow_add (c : Cf) (k n : ℕ) :
    flow rule K c (3 * k + n) = flow rule K (flow rule K c (3 * k)) n := by
  simp only [flow_eq]; exact rflow_add c k n

theorem drift_iff {c : Cf} {D : Node} : Drift rule K c D ↔ RDrift rule K (fun _ => True) c D := by
  unfold Drift RDrift; simp only [flow_eq]

/-- The height of a particle in a periodic motion. -/
theorem ht_shift (D : Node) (c : Cf) (i : Fin 3) : ht a b (shift D c i).head = ht a b (c i).head + ht a b D :=
  ht_add a b _ _

/-- If the translation does not lead to the side, the height is bounded. -/
theorem height (hs : Side a b) {s : Fin 3 → Node} {D : Node} (hD : Drift rule K (con s) D)
    (hd : ht a b D ≤ 0) : ∃ B : ℤ, ∀ t i, ht a b (flow rule K (con s) t i).head ≤ B := by
  obtain ⟨r, q, hq, h⟩ := hD
  obtain ⟨n, -, hn⟩ := start_box s
  refine ⟨2 * (n + (r + q : ℕ)), fun t => ?_⟩
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro i
    by_cases ht' : t < r + q
    · have h1 := (ht_box hs (flow_box (rule := rule) (K := K) hn t i)).2
      have h2 : (t : ℤ) ≤ (r + q : ℕ) := by exact_mod_cast ht'.le
      omega
    · have h1 := h (t - (r + q))
      rw [show r + q + (t - (r + q)) = t by omega] at h1
      have h2 := ih (r + (t - (r + q))) (by omega) i
      rw [h1, ht_shift]; omega

/-- **A deep start whose translation does not lead to the side**: nobody reads the boundary. -/
theorem deep_run (hs : Side a b) {s : Fin 3 → Node} {D : Node} (hD : Drift rule K (con s) D)
    (hd : ht a b D ≤ 0) : ∃ n : ℤ, ∀ V, ht a b V ≤ -n → Unseen rule K a b (con fun i => s i + V) := by
  obtain ⟨B, hB⟩ := height hs hD hd
  refine ⟨B + 2, fun V hV => ?_⟩
  have h1 : ∀ t i, ht a b (flow rule K (con fun i => s i + V) t i).head ≤ -2 := fun t i => by
    show ht a b (flow rule K (shift V (con s)) t i).head ≤ -2
    rw [flow_shiftc, ht_shift]; have := hB t i; omega
  have h2 : ∀ t, rflow rule K (Half a b) (con fun i => s i + V) t = flow rule K (con fun i => s i + V) t :=
    fun t => follow (fun m _ i => deep_half hs (h1 m i)) t le_rfl
  exact fun t => ⟨h2 t, fun i => by rw [h2]; exact h1 t i⟩

theorem drift_move {s : Fin 3 → Node} {D : Node} (hD : Drift rule K (con s) D) (V : Node) :
    Drift rule K (con fun i => s i + V) D := by
  obtain ⟨r, q, hq, h⟩ := hD
  refine ⟨r, q, hq, fun n => ?_⟩
  show flow rule K (shift V (con s)) _ = shift D (flow rule K (shift V (con s)) _)
  rw [flow_shiftc, flow_shiftc, h, shift_comm]

/-- A periodic motion that does not read the boundary stays together, so it has not the third outcome. -/
theorem unseen_close {s : Fin 3 → Node} {D : Node} (hD : Drift rule K (con s) D)
    (hu : Unseen rule K a b (con s)) : ¬ Splits rule K a b (con s) ∧ ¬ Waits rule K a b (con s) := by
  obtain ⟨R, hR⟩ := drift_together (con_val s) (drift_iff.1 hD)
  simp only [← flow_eq] at hR
  constructor
  · intro h
    obtain ⟨r, -, ⟨k, rfl⟩, -, h⟩ := h 0
    obtain ⟨T, hT⟩ := h R
    apply hT T le_rfl
    rw [(hu _).1, ← flow_add]
    exact hR _
  · intro h
    obtain ⟨r, -, -, -, h, -⟩ := h R.toNat 0
    apply h
    rw [(hu r).1]
    exact (hR r 2 0).mono (Int.self_le_toNat R)

/-- The heights in the half-plane, if the motion is periodic. -/
theorem heights {c : Cf} {r q : ℕ} {E : Node}
    (h : ∀ n, rflow rule K (Half a b) c (r + q + n) = shift E (rflow rule K (Half a b) c (r + n))) (n : ℕ) :
    ht a b (rflow rule K (Half a b) c (r + q + n) 0).head =
      ht a b (rflow rule K (Half a b) c (r + n) 0).head + ht a b E := by
  rw [h, ht_shift]

theorem only_along {s : Fin 3 → Node} {D : Node} (hD : Drift rule K (con s) D) (h0 : D ≠ 0)
    (hd : ht a b D = 0) (hu : Unseen rule K a b (con s)) : OnlyAlong rule K a b (con s) := by
  have hc := unseen_close hD hu
  obtain ⟨r, q, hq, h⟩ := hD
  have h' : ∀ n, rflow rule K (Half a b) (con s) (r + q + n) =
      shift D (rflow rule K (Half a b) (con s) (r + n)) := fun n => by rw [(hu _).1, (hu _).1, h]
  refine ⟨⟨D, h0, hd, r, q, hq, h'⟩, ?_, hc⟩
  rintro ⟨E, hE, r', q', hq', h2⟩
  have := rate (x := fun t => ht a b (rflow rule K (Half a b) (con s) t 0).head) (heights h')
    (heights fun n => (h2 n).2)
  rw [hd, mul_zero] at this
  have h3 : (q : ℤ) * ht a b E < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hq) hE
  omega

theorem only_inward {s : Fin 3 → Node} {D : Node} (hD : Drift rule K (con s) D)
    (hd : ht a b D < 0) (hu : Unseen rule K a b (con s)) : OnlyInward rule K a b (con s) := by
  have hc := unseen_close hD hu
  obtain ⟨r, q, hq, h⟩ := hD
  have h' : ∀ n, rflow rule K (Half a b) (con s) (r + q + n) =
      shift D (rflow rule K (Half a b) (con s) (r + n)) := fun n => by rw [(hu _).1, (hu _).1, h]
  refine ⟨⟨D, hd, r, q, hq, fun n => ⟨(hu _).2, h' n⟩⟩, ?_, hc⟩
  rintro ⟨E, -, hE, r', q', hq', h2⟩
  have := rate (x := fun t => ht a b (rflow rule K (Half a b) (con s) t 0).head) (heights h') (heights h2)
  rw [hE, mul_zero] at this
  have h3 : (q' : ℤ) * ht a b D < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hq') hd
  omega

/-- **If the translation leads to the side, the group reaches it**, from every start. -/
theorem reaches (hs : Side a b) {s : Fin 3 → Node} {D : Node} (hD : Drift rule K (con s) D)
    (hd : 0 < ht a b D) : ∃ t i, -2 < ht a b (rflow rule K (Half a b) (con s) t i).head := by
  by_contra hc
  push Not at hc
  have h2 : ∀ t, rflow rule K (Half a b) (con s) t = flow rule K (con s) t := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih => exact follow (fun m hm i => deep_half hs (by rw [← ih m hm]; exact hc m i)) t le_rfl
  obtain ⟨r, q, hq, h⟩ := hD
  have h3 := iter (x := fun t => ht a b (flow rule K (con s) t 0).head) (r := r) (q := q) (e := ht a b D)
    (fun n => by rw [h, ht_shift])
  obtain ⟨k, hk⟩ : ∃ k : ℕ, -ht a b (flow rule K (con s) (r + 0) 0).head ≤ k := ⟨_, Int.self_le_toNat _⟩
  have h4 := h3 k 0
  have h5 := hc (r + k * q + 0) 0
  rw [h2] at h5
  have h6 : (k : ℤ) * 1 ≤ k * ht a b D := mul_le_mul_of_nonneg_left (by omega) (by positivity)
  omega

/-- **From an initial configuration the group of a solver whose lone particles stay does not separate in
the plane**, and so not from a configuration that is reached from it. -/
theorem not_apart {out : View 1 → Finset (List (ZMod 6))}
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w)
    (hst : (rule seesNone).2 = .stay) {s : Fin 3 → Node} (h0 : Start s) (k : ℕ) :
    ¬ Apart (flow rule K (flow rule K (con s) (3 * k))) := by
  obtain ⟨D, -, hD⟩ := oneColourProximity_drift rule out hsol hst K h0
  obtain ⟨R, hR⟩ := drift_together (con_val s) (drift_iff.1 hD)
  intro h
  obtain ⟨T, hT⟩ := h R
  apply hT T le_rfl
  rw [← flow_add, flow_eq]
  exact hR _

end Deep

/-- The height above the opposite side. -/
theorem ht_neg (a b : ℤ) (x : Node) : ht (-a) (-b) x = -ht a b x := by simp only [ht]; ring

theorem side_neg {a b : ℤ} (hs : Side a b) : Side (-a) (-b) := by
  unfold Side at *; omega

/-! ## The rule of `OneColourPair.lean` without a side -/

section Shuttle
open OneColourPair
variable {c κ : ZMod 6}

theorem wl_plane (k : ZMod 6) (v : Node) : wl (fun _ => True) k v = false :=
  decide_eq_false (not_not.2 trivial)

/-- A step of one of the pair in the plane, while the third particle is out of sight. -/
theorem plane_step (s : Bool) {p q x z : Node} {d : ZMod 6} (ex : x = p + dirVec d)
    (zp : ¬ Box 2 (z - p) ∧ ¬ Box 2 (p - z)) (zq : ¬ Box 2 (z - q) ∧ ¬ Box 2 (q - z)) (npq : p ≠ q)
    (npz : p ≠ z) (nqz : q ≠ z) (nqx : q ≠ x) (nzx : z ≠ x)
    (h1 : pk (tab κ) 0 false (q - p) off = some d) (h2 : pk (tab κ) 0 false (p - q) off = none) :
    Step (tab κ) c (kk c κ) (fun _ => True) (fun _ => True) (tri s p q z) (tri s x q z) := by
  refine step_p (d := d) trivial trivial trivial trivial npq npz nqz
    (fun e => OneColourUnequal.dir_ne p d (ex.symm.trans e.symm)) nqx nzx ex ?_ ?_ ?_ trivial
  · rw [wl_plane, pk_far zp.1]; exact h1
  · rw [wl_plane, pk_far zq.1]; exact h2
  · rw [wl_plane, pk_far zq.2, pk_comm, pk_far zp.2]; exact alone_third κ _

/-- The configurations at which the walk in the plane is watched. -/
def far : ℕ → Fin 3 → Node
  | 0 => start
  | n + 1 => tri true ((n : ℤ) - 5, -1) ((n : ℤ) - 6, -1) (-9, 0)

theorem far_path (n : ℕ) :
    Path (tab κ) c (kk c κ) (fun _ => True) (fun _ => True) (far n) (far (n + 1)) := by
  cases n with
  | zero =>
    have p := play_path (c := c) (κ := κ) (H := fun _ => True) (P := fun _ => True) (ρ := rowB) (b := (-8, 0))
      (fun _ _ => trivial) (fun _ _ => trivial) false 5 (by decide) (play_out κ)
    have e1 : at3 false (-8, 0) ((1, -1), (2, -1), (0, 0)) = far 0 := by decide
    have e2 : at3 false (-8, 0) ((2, -1), (3, -1), (-1, 0)) = far 1 := by
      show _ = tri true (((0 : ℕ) : ℤ) - 5, -1) (((0 : ℕ) : ℤ) - 6, -1) (-9, 0)
      decide
    rwa [e1, e2] at p
  | succ n =>
    have fz : ∀ m : ℤ, -6 ≤ m → (¬ Box 2 (((-9, 0) : Node) - (m, -1)) ∧ ¬ Box 2 (((m, -1) : Node) - (-9, 0))) := by
      intro m hm
      simp only [Box, Prod.fst_sub, Prod.snd_sub]; omega
    have nz : ∀ m : ℤ, ((m, -1) : Node) ≠ (-9, 0) := fun m => nd (Or.inr (by norm_num))
    have s1 : Step (tab κ) c (kk c κ) (fun _ => True) (fun _ => True)
        (tri true ((n : ℤ) - 5, -1) ((n : ℤ) - 6, -1) (-9, 0))
        (tri true ((n : ℤ) - 4, -1) ((n : ℤ) - 6, -1) (-9, 0)) := by
      refine plane_step (d := 0) true (Prod.ext (by simp only [Prod.fst_add, dirVec]; ring) (by simp [dirVec]))
        (fz _ (by omega)) (fz _ (by omega)) (nd (by omega)) (nz _) (nz _) (nd (by omega)) (nz _).symm ?_ ?_
      · rw [show (((n : ℤ) - 6, -1) : Node) - ((n : ℤ) - 5, -1) = (-1, 0) from
          Prod.ext (by simp only [Prod.fst_sub]; ring) (by simp)]
        exact (alone_front κ).1
      · rw [show (((n : ℤ) - 5, -1) : Node) - ((n : ℤ) - 6, -1) = (1, 0) from
          Prod.ext (by simp only [Prod.fst_sub]; ring) (by simp)]
        exact (alone_rear κ).1
    have s2 : Step (tab κ) c (kk c κ) (fun _ => True) (fun _ => True)
        (tri true ((n : ℤ) - 4, -1) ((n : ℤ) - 6, -1) (-9, 0))
        (tri true ((n : ℤ) - 4, -1) ((n : ℤ) - 5, -1) (-9, 0)) := by
      rw [tri_swap true, tri_swap true ((n : ℤ) - 4, -1) ((n : ℤ) - 5, -1)]
      refine plane_step (d := 0) _ (Prod.ext (by simp only [Prod.fst_add, dirVec]; ring) (by simp [dirVec]))
        (fz _ (by omega)) (fz _ (by omega)) (nd (by omega)) (nz _) (nz _) (nd (by omega)) (nz _).symm ?_ ?_
      · rw [show (((n : ℤ) - 4, -1) : Node) - ((n : ℤ) - 6, -1) = (2, 0) from
          Prod.ext (by simp only [Prod.fst_sub]; ring) (by simp)]
        exact (alone_rear κ).2
      · rw [show (((n : ℤ) - 6, -1) : Node) - ((n : ℤ) - 4, -1) = (-2, 0) from
          Prod.ext (by simp only [Prod.fst_sub]; ring) (by simp)]
        exact (alone_front κ).2.2 _
    have e : far (n + 1 + 1) = tri true ((n : ℤ) - 4, -1) ((n : ℤ) - 5, -1) (-9, 0) := by
      show tri true (((n + 1 : ℕ) : ℤ) - 5, -1) (((n + 1 : ℕ) : ℤ) - 6, -1) (-9, 0) = _
      rw [show ((n + 1 : ℕ) : ℤ) - 5 = (n : ℤ) - 4 by push_cast; ring,
        show ((n + 1 : ℕ) : ℤ) - 6 = (n : ℤ) - 5 by push_cast; ring]
    rw [e]
    exact Relation.ReflTransGen.head s1 (Relation.ReflTransGen.single s2)

/-- **Without a side the pair does not come back**: the distance to the third particle is unbounded. -/
theorem shuttle_apart (R : ℤ) : ∃ t, ¬ Together R (flow (shuttle c κ) (kk c κ) (con start) t) := by
  obtain ⟨u, -, u2, -⟩ := visits (T := tab κ) (c := c) (K := kk c κ) (H := fun _ => True) (ev := rrE)
    (P := fun _ => True) (G := far) (s0 := ast start) rrE_fair far_path (fun _ => trivial)
    ⟨rfl, fun _ => Or.inl rfl⟩
  have h := (u2 (R.toNat + 1)).1
  refine ⟨u (R.toNat + 1) / 2, fun hT => ?_⟩
  have h' := hT 0 2
  rw [flow_eq, ← arun_half] at h'
  change Box R (((arun (rule (tab κ) c) (kk c κ) (fun _ => True) rrE (ast start) (u (R.toNat + 1))).1 0).head -
    ((arun (rule (tab κ) c) (kk c κ) (fun _ => True) rrE (ast start) (u (R.toNat + 1))).1 2).head) at h'
  rw [h] at h'
  change Box R ((((R.toNat : ℕ) : ℤ) - 6, -1) - ((-9, 0) : Node)) at h'
  have := Int.self_le_toNat R
  simp only [Box, Prod.fst_sub, Prod.snd_sub] at h'
  omega

end Shuttle

end OneColourStarts

/-! ## The results -/

open OneColourStarts OneColourProximity OneColourSide Fresh in
/-- **One vector decides at all six sides.** If a one-colour rule solves every admitted instance, then for
all rotations and every start, either the group separates for ever in the plane, or there is `D ≠ 0` with
the following property at each side `ht a b = 0`, for this start moved to depth `n` or more:
* `D` leads to the side: somebody reads the boundary at some time;
* `D` is parallel to the side: nobody ever reads it, and only the first outcome occurs;
* `D` leads away from the side: nobody ever reads it, and only the second outcome occurs.
Nothing is assumed about particles that see nobody. -/
theorem oneColourStarts_vector (rule : View 1 → Option (Fin 1) × Silbot.Action)
    (out : View 1 → Finset (List (ZMod 6)))
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w)
    (K : Fin 3 → ZMod 6) {s : Fin 3 → Node} (h0 : Start s) :
    Apart (flow rule K (con s)) ∨ ∃ D, D ≠ 0 ∧ Drift rule K (con s) D ∧ ∀ a b, Side a b →
      ∃ n : ℤ, ∀ V, ht a b V ≤ -n →
        (0 < ht a b D ∧ ∃ t i, -2 < ht a b (rflow rule K (Half a b) (con fun i => s i + V) t i).head) ∨
        (ht a b D = 0 ∧ Unseen rule K a b (con fun i => s i + V) ∧ OnlyAlong rule K a b (con fun i => s i + V)) ∨
        (ht a b D < 0 ∧ Unseen rule K a b (con fun i => s i + V) ∧
          OnlyInward rule K a b (con fun i => s i + V)) := by
  rcases oneColourProximity_solver rule out hsol K h0 with ⟨D, hD0, hD⟩ | h
  · refine Or.inr ⟨D, hD0, hD, fun a b hs => ?_⟩
    rcases lt_trichotomy (ht a b D) 0 with hd | hd | hd
    · obtain ⟨n, hn⟩ := deep_run hs hD hd.le
      exact ⟨n, fun V hV => Or.inr (Or.inr ⟨hd, hn V hV, only_inward (drift_move hD V) hd (hn V hV)⟩)⟩
    · obtain ⟨n, hn⟩ := deep_run hs hD hd.le
      exact ⟨n, fun V hV => Or.inr (Or.inl ⟨hd, hn V hV, only_along (drift_move hD V) hD0 hd (hn V hV)⟩)⟩
    · exact ⟨0, fun V _ => Or.inl ⟨hd, reaches hs (drift_move hD V) hd⟩⟩
  · exact Or.inl h

open OneColourStarts OneColourProximity OneColourSide Fresh in
/-- **One start at two opposite sides.** Let a one-colour rule solve every admitted instance, and let a
particle that sees nobody and no boundary stay. For all rotations and every start there is a depth `n`
such that, if the start is at depth `n` or more at a side and at the opposite side, then at one of the two
sides only the second outcome occurs, or at both sides only the first one. The start can be moved
differently for the two sides (`V` and `W`). In a wide area one start is deep for both sides. -/
theorem oneColourStarts_opposite (rule : View 1 → Option (Fin 1) × Silbot.Action)
    (out : View 1 → Finset (List (ZMod 6)))
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w)
    (hst : (rule seesNone).2 = .stay) (K : Fin 3 → ZMod 6) {a b : ℤ} (hs : Side a b)
    {s : Fin 3 → Node} (h0 : Start s) :
    ∃ n : ℤ, ∀ V W, ht a b V ≤ -n → ht (-a) (-b) W ≤ -n →
      OnlyInward rule K a b (con fun i => s i + V) ∨ OnlyInward rule K (-a) (-b) (con fun i => s i + W) ∨
      (OnlyAlong rule K a b (con fun i => s i + V) ∧ OnlyAlong rule K (-a) (-b) (con fun i => s i + W)) := by
  rcases oneColourStarts_vector rule out hsol K h0 with h | ⟨D, -, -, h⟩
  · exact absurd h (not_apart hsol hst h0 0)
  · obtain ⟨n1, h1⟩ := h a b hs
    obtain ⟨n2, h2⟩ := h (-a) (-b) (side_neg hs)
    refine ⟨max n1 n2, fun V W hV hW => ?_⟩
    have l1 := le_max_left n1 n2
    have l2 := le_max_right n1 n2
    have h1 := h1 V (by omega)
    have h2 := h2 W (by omega)
    rw [ht_neg] at h2
    rcases h1 with ⟨d1, -⟩ | ⟨d1, -, h1⟩ | ⟨-, -, h1⟩
    · rcases h2 with ⟨d2, -⟩ | ⟨d2, -⟩ | ⟨-, -, h2⟩
      · omega
      · omega
      · exact Or.inr (Or.inl h2)
    · rcases h2 with ⟨d2, -⟩ | ⟨-, -, h2⟩ | ⟨d2, -⟩
      · omega
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
      · omega
    · exact Or.inl h1

open OneColourStarts OneColourProximity OneColourSide Fresh in
/-- **Pairs of outcomes that cannot be combined.** Hypotheses as in `oneColourStarts_opposite`. From a deep
start, the third outcome does not occur at two opposite sides, and it does not occur at one side together
with the first outcome at the opposite side. Both forms of the third outcome are covered: `Splits`
(`oneColourMotions_side`) and `Waits` (`oneColourUnequal_side`, rotations `c, c, c + 3`). -/
theorem oneColourStarts_pairs (rule : View 1 → Option (Fin 1) × Silbot.Action)
    (out : View 1 → Finset (List (ZMod 6)))
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w)
    (hst : (rule seesNone).2 = .stay) (K : Fin 3 → ZMod 6) {a b : ℤ} (hs : Side a b)
    {s : Fin 3 → Node} (h0 : Start s) :
    ∃ n : ℤ, ∀ V W, ht a b V ≤ -n → ht (-a) (-b) W ≤ -n →
      let third := fun a b V => Splits rule K a b (con fun i => s i + V) ∨ Waits rule K a b (con fun i => s i + V)
      ¬ (third a b V ∧ third (-a) (-b) W) ∧
      ¬ (Along rule K a b (con fun i => s i + V) ∧ third (-a) (-b) W) ∧
      ¬ (third a b V ∧ Along rule K (-a) (-b) (con fun i => s i + W)) := by
  obtain ⟨n, hn⟩ := oneColourStarts_opposite rule out hsol hst K hs h0
  refine ⟨n, fun V W hV hW => ?_⟩
  have h := hn V W hV hW
  unfold OnlyInward OnlyAlong at h
  dsimp only
  tauto

open OneColourStarts OneColourMotions OneColourProximity OneColourSide Fresh in
/-- **The third outcome needs the boundary.** This is `oneColourMotions_side` with one more clause in the
third outcome: the configuration from which the group separates is not a configuration that the group
reaches in the plane from an initial configuration `s'` (after `u` turns, `u` divisible by three, so that
the same particle has its turn). For `u = 0`: it is not itself an initial configuration. -/
theorem oneColourStarts_side (rule : View 1 → Option (Fin 1) × Silbot.Action)
    (out : View 1 → Finset (List (ZMod 6)))
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w) (hl : LoneStays rule)
    (K : Fin 3 → ZMod 6) {a b : ℤ} (hs : Side a b) {s : Fin 3 → Node} (h0 : Start s)
    (hh : ∀ i, Half a b (s i)) :
    Along rule K a b (con s) ∨ Inward rule K a b (con s) ∨
    ∀ T : ℕ, ∃ r ≥ T, 3 ∣ r ∧ (∀ i, ht a b (rflow rule K (Half a b) (con s) r i).head ≤ -T) ∧
      Apart (flow rule K (rflow rule K (Half a b) (con s) r)) ∧
      ∀ s', Start s' → ∀ u, 3 ∣ u → rflow rule K (Half a b) (con s) r ≠ flow rule K (con s') u := by
  rcases oneColourMotions_side rule out hsol hl K hs h0 hh with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr fun T => ?_)
    obtain ⟨r, h1, h2, h3, h4⟩ := h T
    refine ⟨r, h1, h2, h3, h4, ?_⟩
    rintro s' hs' _ ⟨k, rfl⟩ e
    rw [e] at h4
    exact not_apart hsol (hl _ seesNone_nobody) hs' k h4

open OneColourStarts OneColourPair OneColourProximity OneColourSide Fresh in
/-- **The rules of `OneColourPair.lean` are not solvers.** At the side `x = 0` the pair of `shuttle c κ`
comes back to the third particle again and again (`oneColourPair_shuttle`). From the same start far from
every side it does not come back, and the rule fails on an admitted instance, for every output rule. -/
theorem oneColourStarts_shuttle_fails (c κ : ZMod 6) (out : View 1 → Finset (List (ZMod 6))) :
    ∃ w : World, w.Admitted ∧ ¬ Solves .proximity (alg (shuttle c κ) out) w := by
  by_contra hc
  push Not at hc
  obtain ⟨D, -, hD⟩ := oneColourProximity_drift (shuttle c κ) out hc
    (shuttle_loneStays c κ _ OneColourMotions.seesNone_nobody) (kk c κ) start_ok
  obtain ⟨R, hR⟩ := drift_together (con_val start) (drift_iff.1 hD)
  obtain ⟨t, ht⟩ := shuttle_apart (c := c) (κ := κ) R
  exact ht (by rw [flow_eq]; exact hR t)

end MobilityMatters.Survey.BlackHoleSearchAmoebots
