module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.OneColourStarts

@[expose] public section

/-!
# One colour and the proximity goal: all six sides, starts near a side, and from one side to the next

Hub task #7423 (continues #7417). Model: `model_proximity` of `ParticleModel.lean`, unchanged, with its
declared restrictions (three particles, no Δ start), rotations fixed for the run. Source:
[DiLuna2026Proximity], arXiv 2611.12170v1; pages are PDF pages. The source gives the particles a common
chirality only (p. 3), so the adversary chooses the three rotations.

The sides are `sd j`, `j : ZMod 6`, in cyclic order; `j` and `j + 3` are opposite. The outcomes at a side are
those of `OneColourStarts.lean`: `Along` (first), `Inward` (second), `Splits` and `Waits` (third). `Par` and
`Off`: nobody ever reads the side, and only the first (second) outcome occurs. All motions are in the round
robin. "Solver" means: the one-colour rule solves every admitted instance of the proximity goal.

| Source | Lean name | Status |
|---|---|---|
| Corollary 2, second half (p. 6): 3 particles, 1 colour, proximity goal; row `obligation_lb_DiLuna2026Proximity_proximity_1` | `cor2_three_one` (`Lower.lean`) | STATED ONLY; neither proved nor refuted here |
| not in the source: the two possible lists of outcomes at the six sides for a deep start | `oneColourNear_six` | PROVED for all rotations. Hypotheses: solver; `Start s`; depth at least `n` at each side. One alternative is left open: the group separates for ever in the plane. Nothing is assumed about a particle that sees nobody |
| not in the source: combinations of outcomes at sides that are parallel or not, which cannot occur | `oneColourNear_combinations` | PROVED for all rotations. Hypotheses: solver; a particle that sees nobody and no boundary stays (`(rule seesNone).2 = .stay`); `Start s`; depth at least `n` at each side |
| not in the source: starts at any depth: somebody reads the side, or the outcome is the one that the vector `D` of the plane gives; if `D` does not lead to the side, it is read only from depths less than a bound | `oneColourNear_start` | PROVED for all rotations. Hypotheses: solver; `(rule seesNone).2 = .stay`; `Start s` |
| not in the source: after the visits to a side the group goes to another side toward which one vector `E ≠ 0` leads; nobody reads any other side before | `oneColourNear_next` | PROVED for all rotations, starts at any depth in the half-plane. Hypotheses: solver; `LoneStays rule`; `Start s`; an area with this side whose other bounds are at least `n`. The third outcome in the form `Splits` is left as an alternative |
| not in the source: in a proper area every node is entered before a configuration comes back | `oneColourNear_repeat` | PROVED for all rotations. Hypotheses: solver; `A.Proper`; `Start s` in `A`; the same configuration at `t` and `t + p`, `3 ∣ p`, `0 < p`, and another one at some `t + u` |
| not in the source: a group that goes back and forth on one line between two parallel sides fails on an admitted instance | `oneColourNear_back_and_forth_fails` | PROVED for every rule and all rotations, also for walking lone particles. Hypotheses: `Side a b`; `Start s` in the half-plane; `BackAndForth` for a configuration that is reached after `3 k` turns |
| not in the source: a rule with the property `BackAndForth` | - | NOT FORMALISED; we do not show that the class is not empty |
| not in the source: a group that comes back to a side at another place along it; what happens after the second side, or in a corner | - | NOT FORMALISED; open |
| not in the source: an exclusion of the third outcome at a side toward which `D` leads | - | NOT FORMALISED; open |

**No survey row is proved here.** If Corollary 2 holds, there is no solver, and the theorems with this
hypothesis are necessary conditions without an instance. They do not contradict each other, so they do not
prove Corollary 2.

## The six sides

`D = (p, q)` has the heights `p, p + q, q, -p, -p - q, -q` above the six sides. Up to symmetry there are two
cases (`direction`): `D` is parallel to two opposite sides, leads to the two sides between them on one hand
and away from the two on the other; or it leads to three consecutive sides and away from the other three.
So a deep start leaves the outcome open only at the two or three consecutive sides toward which `D` leads.
There the third outcome is not excluded, also not at two or three of them.

## The proofs

* `vector`: `oneColourStarts_vector` with one depth for all sides. The rest of the first part is the sign
  of the heights (`hgt_opp`, `hgt_next`).
* `agree`, `rflow_move`: two regions give the same motion as long as the particles read the same boundary.
* `next`: `E` bounds the height above each side to which it does not lead, and the height above some other
  side is unbounded. So in a wide area there is a first time at which another side is read.
* `entered_or_rest`: if nobody enters `h`, the run with the black hole at `h` is the motion without one, and
  a solver must come to rest within two hops of `h`. A motion that comes back to a configuration and is not
  constant does not come to rest.
* `no_back_and_forth`: in a parallelogram with two sides at distance `n |ht D|` and two sides of any
  length (`long_strip`) the configuration comes back after one round. The time does not depend on the length.

## What is left

A group that comes back to the first side at another place is not excluded: it can enter new nodes in each
round, as `OneColourMotions.sweeper` does for equal rotations. An argument against it must use the
rotations. No search was made for this file.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

namespace OneColourNear

open Fresh OneColourFixedOpp OneColourProximity OneColourSide OneColourStarts

/-! ## The six sides in cyclic order -/

/-- The coefficients of side `j`. The sides `j` and `j + 3` are opposite, `j` and `j + 1` are neighbours. -/
def sd (j : ZMod 6) : ℤ × ℤ :=
  match j with
  | 0 => (1, 0)
  | 1 => (1, 1)
  | 2 => (0, 1)
  | 3 => (-1, 0)
  | 4 => (-1, -1)
  | 5 => (0, -1)

/-- The height of a node above side `j`. -/
abbrev hgt (j : ZMod 6) (x : Node) : ℤ := ht (sd j).1 (sd j).2 x

/-- The half-plane of side `j`. -/
abbrev HP (j : ZMod 6) : Node → Prop := Half (sd j).1 (sd j).2

theorem all6 {P : ZMod 6 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 := by
  refine ⟨fun h => ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩, ?_⟩
  rintro ⟨h0, h1, h2, h3, h4, h5⟩ i
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by revert i; decide
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem sd_side (j : ZMod 6) : Side (sd j).1 (sd j).2 := by
  revert j; unfold Side; decide

theorem sd_opp : ∀ j, (sd (j + 3)).1 = -(sd j).1 ∧ (sd (j + 3)).2 = -(sd j).2 := by decide

theorem sd_next : ∀ j, (sd (j + 1)).1 = (sd j).1 + (sd (j + 2)).1 ∧
    (sd (j + 1)).2 = (sd j).2 + (sd (j + 2)).2 := by decide

theorem hgt_opp (j : ZMod 6) (x : Node) : hgt (j + 3) x = -hgt j x := by
  simp only [hgt, ht, sd_opp]; ring

theorem hgt_next (j : ZMod 6) (x : Node) : hgt (j + 1) x = hgt j x + hgt (j + 2) x := by
  simp only [hgt, ht, (sd_next j).1, (sd_next j).2]; ring

theorem hgt_4 (j : ZMod 6) (x : Node) : hgt (j + 4) x = -hgt (j + 1) x := by
  rw [← hgt_opp, show j + 1 + 3 = j + 4 by ring]

theorem hgt_5 (j : ZMod 6) (x : Node) : hgt (j + 5) x = -hgt (j + 2) x := by
  rw [← hgt_opp, show j + 2 + 3 = j + 5 by ring]

/-- **The directions of a vector up to symmetry**: `D ≠ 0` is parallel to two opposite sides `k`, `k + 3`
and leads to the two sides between them, or it leads to three consecutive sides. -/
theorem direction {D : Node} (h0 : D ≠ 0) : ∃ k, 0 < hgt (k + 1) D ∧ 0 < hgt (k + 2) D ∧
    (hgt k D = 0 ∨ 0 < hgt k D) := by
  have hD : ¬ (D.1 = 0 ∧ D.2 = 0) := fun h => h0 (Prod.ext h.1 h.2)
  by_contra hc
  push Not at hc
  have h (k : ZMod 6) : ¬ (0 < hgt (k + 1) D ∧ 0 < hgt (k + 2) D ∧ (hgt k D = 0 ∨ 0 < hgt k D)) := by
    rintro ⟨a, b, c⟩
    have := hc k a b
    omega
  have a0 : ¬ (0 < 1 * D.1 + 1 * D.2 ∧ 0 < 0 * D.1 + 1 * D.2 ∧
    (1 * D.1 + 0 * D.2 = 0 ∨ 0 < 1 * D.1 + 0 * D.2)) := h 0
  have a1 : ¬ (0 < 0 * D.1 + 1 * D.2 ∧ 0 < -1 * D.1 + 0 * D.2 ∧
    (1 * D.1 + 1 * D.2 = 0 ∨ 0 < 1 * D.1 + 1 * D.2)) := h 1
  have a2 : ¬ (0 < -1 * D.1 + 0 * D.2 ∧ 0 < -1 * D.1 + -1 * D.2 ∧
    (0 * D.1 + 1 * D.2 = 0 ∨ 0 < 0 * D.1 + 1 * D.2)) := h 2
  have a3 : ¬ (0 < -1 * D.1 + -1 * D.2 ∧ 0 < 0 * D.1 + -1 * D.2 ∧
    (-1 * D.1 + 0 * D.2 = 0 ∨ 0 < -1 * D.1 + 0 * D.2)) := h 3
  have a4 : ¬ (0 < 0 * D.1 + -1 * D.2 ∧ 0 < 1 * D.1 + 0 * D.2 ∧
    (-1 * D.1 + -1 * D.2 = 0 ∨ 0 < -1 * D.1 + -1 * D.2)) := h 4
  have a5 : ¬ (0 < 1 * D.1 + 0 * D.2 ∧ 0 < 1 * D.1 + 1 * D.2 ∧
    (0 * D.1 + -1 * D.2 = 0 ∨ 0 < 0 * D.1 + -1 * D.2)) := h 5
  omega

/-! ## A start at the six sides -/

section Starts
variable (rule : View 1 → Option (Fin 1) × Silbot.Action) (K : Fin 3 → ZMod 6)

/-- Somebody reads side `j` at some time. -/
def Reads (j : ZMod 6) (c : Cf) : Prop := ∃ t i, -2 < hgt j (rflow rule K (HP j) c t i).head

/-- Nobody ever reads side `j`, and only the first outcome occurs there. -/
def Par (j : ZMod 6) (c : Cf) : Prop :=
  Unseen rule K (sd j).1 (sd j).2 c ∧ OnlyAlong rule K (sd j).1 (sd j).2 c

/-- Nobody ever reads side `j`, and only the second outcome occurs there. -/
def Off (j : ZMod 6) (c : Cf) : Prop :=
  Unseen rule K (sd j).1 (sd j).2 c ∧ OnlyInward rule K (sd j).1 (sd j).2 c

/-- The third outcome at side `j`, in one of its two forms. -/
def Third (j : ZMod 6) (c : Cf) : Prop :=
  Splits rule K (sd j).1 (sd j).2 c ∨ Waits rule K (sd j).1 (sd j).2 c

/-- The first or the third outcome at side `j`. -/
def Stays (j : ZMod 6) (c : Cf) : Prop := Along rule K (sd j).1 (sd j).2 c ∨ Third rule K j c

end Starts

section Vector
variable {rule : View 1 → Option (Fin 1) × Silbot.Action} {K : Fin 3 → ZMod 6}

theorem Off.not_stays {j : ZMod 6} {c : Cf} (h : Off rule K j c) : ¬ Stays rule K j c := by
  obtain ⟨-, -, h1, h2, h3⟩ := h
  rintro (h | h | h)
  exacts [h1 h, h2 h, h3 h]

theorem Par.not_third {j : ZMod 6} {c : Cf} (h : Par rule K j c) : ¬ Third rule K j c := by
  obtain ⟨-, -, -, h2, h3⟩ := h
  rintro (h | h)
  exacts [h2 h, h3 h]

/-- `oneColourStarts_vector` with one depth for all six sides. -/
theorem vector {out : View 1 → Finset (List (ZMod 6))}
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w) {s : Fin 3 → Node} (h0 : Start s) :
    Apart (flow rule K (con s)) ∨ ∃ D, D ≠ 0 ∧ ∃ n : ℤ, ∀ j V, hgt j V ≤ -n →
      (0 < hgt j D ∧ Reads rule K j (con fun i => s i + V)) ∨
      (hgt j D = 0 ∧ Par rule K j (con fun i => s i + V)) ∨
      (hgt j D < 0 ∧ Off rule K j (con fun i => s i + V)) := by
  rcases oneColourStarts_vector rule out hsol K h0 with h | ⟨D, hD, -, h⟩
  · exact Or.inl h
  · choose n hn using fun j => h _ _ (sd_side j)
    obtain ⟨N, hN⟩ := (Set.finite_range n).bddAbove
    refine Or.inr ⟨D, hD, N, fun j V hV => hn j V ?_⟩
    have := hN (Set.mem_range_self j)
    show hgt j V ≤ _
    omega

/-- If nobody reads the side, the motion is the motion in the plane. -/
theorem unseen_of {a b : ℤ} (hs : Side a b) {c : Cf}
    (hc : ∀ t i, ht a b (rflow rule K (Half a b) c t i).head ≤ -2) : Unseen rule K a b c := by
  refine fun t => ⟨?_, hc t⟩
  induction t using Nat.strong_induction_on with
  | _ t ih => exact follow (fun m hm i => deep_half hs (by rw [← ih m hm]; exact hc m i)) t le_rfl

end Vector

/-! ## The same motion in two regions -/

section Regions
variable {rule : View 1 → Option (Fin 1) × Silbot.Action} {K : Fin 3 → ZMod 6}
  {H H' : Node → Prop} [DecidablePred H] [DecidablePred H']

/-- A particle at `u` reads the same boundary in both regions. -/
def Same (H H' : Node → Prop) (u : Node) : Prop :=
  ∀ d, (H' (u + dirVec d) ↔ H (u + dirVec d)) ∧ ∀ e, H' (u + dirVec d + dirVec e) ↔ H (u + dirVec d + dirVec e)

theorem rdec_same {f : Conf} {i : Fin 3} {S : Silbot.Shape} (hS : f i = some S) (h : Same H H' S.head) :
    rdec rule K H' f i S = rdec rule K H f i S := by
  have s1 : (full f).shape i = S := by simp [full, hS]
  have hv : rview H' f i ⟨K i, false⟩ = rview H f i ⟨K i, false⟩ := by
    unfold rview rcell
    simp only [s1, View.mk.injEq]
    exact ⟨funext fun d => by simp only [(h _).1], funext fun d => funext fun e => by simp only [(h _).2 _],
      trivial⟩
  unfold rdec
  rw [hv]
  split_ifs
  · cases (rule (rview H f i ⟨K i, false⟩)).2 with
    | stay => rfl
    | expand d => simp only [aim, clip, (h _).1]
  · rfl

/-- **As long as the particles read the same boundary, the motions in two regions are equal.** -/
theorem agree {c : Cf} {T : ℕ} (h : ∀ m < T, ∀ i, Same H H' (rflow rule K H c m i).head) :
    ∀ m ≤ T, rflow rule K H' c m = rflow rule K H c m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    rw [rflow, rflow, ih (by omega), ract, ract, rdec_same rfl (h m (by omega) _)]

/-- `ract_shift` for two regions. -/
theorem ract_move {D : Node} (hD : ∀ x, H' (x + D) ↔ H x) (c : Cf) (i : Fin 3) :
    ract rule K H' (shift D c) i = shift D (ract rule K H c i) := by
  have hc : ∀ u o x, rcell H' (emb (shift D c)) (u + D) o (x + D) = rcell H (emb c) u o x := by
    intro u o x
    unfold rcell
    rw [pcell_shift]; simp only [hD]
  have hv : ∀ o, rview H' (emb (shift D c)) i o = rview H (emb c) i o := by
    intro o
    have e : ((full (emb (shift D c))).shape i).head = ((full (emb c)).shape i).head + D := rfl
    have e' := congrArg View.own (pview_shift D c i o)
    simp only [pview] at e'
    unfold rview
    simp only [View.mk.injEq]
    refine ⟨funext fun d => ?_, funext fun d => funext fun g => ?_, e'⟩
    · rw [e, add_shift, hc]
    · rw [e, add_shift _ (dirVec _) D, add_shift (_ + _) (dirVec _) D, hc]
  have hd : rdec rule K H' (emb (shift D c)) i (shS D (c i)) = shD D (rdec rule K H (emb c) i (c i)) := by
    unfold rdec
    rw [hv]
    have : (shS D (c i)).tail = none ↔ (c i).tail = none := by simp [shS]
    simp only [this]
    split_ifs
    · cases (rule (rview H (emb c) i ⟨K i, false⟩)).2 with
      | stay => rfl
      | expand d =>
        show clip H' (.toward ((c i).head + D + dirVec _)) = _
        rw [add_shift]
        simp only [aim, clip, hD]
        split_ifs <;> rfl
    · rfl
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [ract, shift, Function.update_self]
    rw [← mv_shift, ← hd]
  · simp only [ract, shift, Function.update_of_ne hj]

theorem rflow_move {D : Node} (hD : ∀ x, H' (x + D) ↔ H x) (c : Cf) (t : ℕ) :
    rflow rule K H' (shift D c) t = shift D (rflow rule K H c t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [rflow, rflow, ih, ract_move hD]

/-! ## From one side to the next -/

/-- The area with the six bounds `hgt i x ≤ M i`. -/
def areaOf (M : ZMod 6 → ℤ) : Area := ⟨-M 3, M 0, -M 5, M 2, -M 4, M 1⟩

theorem areaOf_has {M : ZMod 6 → ℤ} {x : Node} : (areaOf M).Has x ↔ ∀ i, hgt i x ≤ M i := by
  rw [all6]
  show ((-M 3 ≤ x.1 ∧ x.1 ≤ M 0) ∧ (-M 5 ≤ x.2 ∧ x.2 ≤ M 2) ∧ -M 4 ≤ x.1 + x.2 ∧ x.1 + x.2 ≤ M 1) ↔
    (1 * x.1 + 0 * x.2 ≤ M 0 ∧ 1 * x.1 + 1 * x.2 ≤ M 1 ∧ 0 * x.1 + 1 * x.2 ≤ M 2 ∧
      -1 * x.1 + 0 * x.2 ≤ M 3 ∧ -1 * x.1 + -1 * x.2 ≤ M 4 ∧ 0 * x.1 + -1 * x.2 ≤ M 5)
  omega

theorem same_area {M : ZMod 6 → ℤ} {j : ZMod 6} (hj : M j = 0) {u : Node}
    (h : ∀ i, i ≠ j → hgt i u ≤ M i - 2) : Same (HP j) (areaOf M).Has u := by
  have key : ∀ y : Node, (∀ i, hgt i y ≤ hgt i u + 2) → ((areaOf M).Has y ↔ HP j y) := by
    intro y hy
    rw [areaOf_has]
    refine ⟨fun h' => by have := h' j; rw [hj] at this; exact this, fun h' i => ?_⟩
    by_cases hi : i = j
    · subst hi; rw [hj]; exact h'
    · have := h i hi; have := hy i; omega
  intro d
  refine ⟨key _ fun i => ?_, fun e => key _ fun i => ?_⟩
  · have := ht_dir (sd_side i) d
    simp only [hgt, ht_add]; omega
  · have := ht_dir (sd_side i) d
    have := ht_dir (sd_side i) e
    simp only [hgt, ht_add]; omega

/-- **After the last visit to a side.** If the motion at side `j` is periodic with `E ≠ 0`, then in every
wide area with this side the group moves as at side `j` alone, until somebody reads another side; and
that is a side toward which `E` leads. -/
theorem next {c : Cf} (hv : ∀ i, Val (c i)) {j : ZMod 6} {E : Node} (hE : RDrift rule K (HP j) c E)
    (h0 : E ≠ 0) (R : ℕ) : ∃ n : ℤ, ∀ M : ZMod 6 → ℤ, M j = 0 → (∀ i, i ≠ j → n ≤ M i) →
      ∃ T ≥ R, (∀ t ≤ T, rflow rule K (areaOf M).Has c t = rflow rule K (HP j) c t) ∧
        (∀ t < T, ∀ x i, i ≠ j → hgt i (rflow rule K (areaOf M).Has c t x).head ≤ M i - 2) ∧
        ∃ x i, i ≠ j ∧ 0 < hgt i E ∧ M i - 2 < hgt i (rflow rule K (areaOf M).Has c T x).head := by
  classical
  obtain ⟨r, q, hq, hp⟩ := hE
  obtain ⟨n0, -, hn0⟩ := start_box fun i => (c i).head
  have bound : ∀ i, ∀ t, (t ≤ R ∨ hgt i E ≤ 0) → ∀ x,
      hgt i (rflow rule K (HP j) c t x).head ≤ 2 * (n0 + (R + r + q : ℕ)) := by
    intro i t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ht' x
      by_cases hs : t ≤ R + r + q
      · have h1 := (ht_box (sd_side i) (rflow_box (rule := rule) (K := K) (H := HP j) hv hn0 t x)).2
        have h2 : (t : ℤ) ≤ (R + r + q : ℕ) := by exact_mod_cast hs
        simp only [hgt]; omega
      · have hE' : hgt i E ≤ 0 := ht'.resolve_left (by omega)
        have h1 := hp (t - (r + q))
        rw [show r + q + (t - (r + q)) = t by omega] at h1
        have h2 := ih (r + (t - (r + q))) (by omega) (Or.inr hE') x
        rw [h1]
        simp only [hgt, ht_shift] at h2 hE' ⊢; omega
  refine ⟨2 * (n0 + (R + r + q : ℕ)) + 2, fun M hj hM => ?_⟩
  have hex : ∃ t, ∃ x i, i ≠ j ∧ M i - 2 < hgt i (rflow rule K (HP j) c t x).head := by
    obtain ⟨i, hi, hiE⟩ : ∃ i, i ≠ j ∧ 0 < hgt i E := by
      obtain ⟨k, h1, h2, -⟩ := direction h0
      by_cases h : k + 1 = j
      · have h3 : ∀ k : ZMod 6, k + 2 ≠ k + 1 := by decide
        exact ⟨k + 2, fun e => h3 k (e.trans h.symm), h2⟩
      · exact ⟨k + 1, h, h1⟩
    have h3 := iter (x := fun t => hgt i (rflow rule K (HP j) c t 0).head) (r := r) (q := q) (e := hgt i E)
      (fun n => by simp only [hp, hgt, ht_shift])
    obtain ⟨k, hk⟩ : ∃ k : ℕ, M i - hgt i (rflow rule K (HP j) c (r + 0) 0).head ≤ k :=
      ⟨_, Int.self_le_toNat _⟩
    have h4 := h3 k 0
    refine ⟨r + k * q + 0, 0, i, hi, ?_⟩
    have h6 : (k : ℤ) * 1 ≤ k * hgt i E := mul_le_mul_of_nonneg_left (by omega) (by positivity)
    omega
  obtain ⟨T, hT, hmin⟩ : ∃ T, (∃ x i, i ≠ j ∧ M i - 2 < hgt i (rflow rule K (HP j) c T x).head) ∧
      ∀ t < T, ∀ x i, i ≠ j → hgt i (rflow rule K (HP j) c t x).head ≤ M i - 2 := by
    refine ⟨Nat.find hex, Nat.find_spec hex, fun t ht x i hi => ?_⟩
    by_contra hc
    exact Nat.find_min hex ht ⟨x, i, hi, not_le.1 hc⟩
  have hag := agree (rule := rule) (K := K) (H := HP j) (H' := (areaOf M).Has) (c := c) (T := T)
    fun m hm x => same_area hj fun i hi => hmin m hm x i hi
  obtain ⟨x, i, hi, hx⟩ := hT
  have hM' := hM i hi
  refine ⟨T, ?_, hag, fun t ht y k hk => by rw [hag t ht.le]; exact hmin t ht y k hk, x, i, hi, ?_, ?_⟩
  · by_contra hc
    have := bound i T (Or.inl (by omega)) x
    omega
  · by_contra hc
    have := bound i T (Or.inr (by omega)) x
    omega
  · rw [hag T le_rfl]; exact hx

end Regions

/-! ## A finite area: every node is entered before a configuration comes back -/

section Finite
variable {rule : View 1 → Option (Fin 1) × Silbot.Action} {K : Fin 3 → ZMod 6}
  {out : View 1 → Finset (List (ZMod 6))} {A : Area} {s : Fin 3 → Node}

/-- **A node on which nobody ever is**: then a solver comes to rest within two hops of it. -/
theorem entered_or_rest (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w)
    (hP : A.Proper) (h0 : Start s) (hA : ∀ i, A.Has (s i)) {h : Node} (hh : A.Has h) :
    (∃ t x, (rflow rule K A.Has (con s) t x).head = h) ∨
    ∃ T, (∀ u ≥ T, rflow rule K A.Has (con s) u = rflow rule K A.Has (con s) T) ∧
      ∀ x, InN2 (rflow rule K A.Has (con s) T x).head h := by
  by_cases hc : ∃ t x, (rflow rule K A.Has (con s) t x).head = h
  · exact Or.inl hc
  push Not at hc
  obtain ⟨T, h1, h2⟩ := solved_run (K := K) (hsol ⟨A, h, s⟩ ⟨hP, hh, hA, fun i => hc 0 i, h0.distinct,
    h0.connected, h0.not_delta⟩) rr rr_fair
  have hb : ∀ t i, Box (|A.x0| + |A.x1| + |A.y0| + |A.y1|) (rflow rule K A.Has (con s) t i).head := by
    intro t i
    have h3 := (rflow_in (rule := rule) (K := K) (H := A.Has) (c := con s)
      (fun i => ⟨hA i, fun _ h => by cases h⟩) t i).1
    have h := fun x : ℤ => And.intro (neg_abs_le x) (And.intro (le_abs_self x) (abs_nonneg x))
    have a1 := h A.x0
    have a2 := h A.x1
    have a3 := h A.y0
    have a4 := h A.y1
    simp only [Area.Has] at h3
    simp only [Box]; omega
  have hr : ∀ t, sq rule A K h rr (emb (con s)) t = emb (rflow rule K A.Has (con s) t) := fun t =>
    run_region (rule := rule) (K := K) (H := A.Has) (A := A) (b := h) (c := con s) (T := t)
      (fun _ _ => Iff.rfl) (fun u _ i => hb u i) (fun u _ i => hc _ i) t le_rfl
  refine Or.inr ⟨T, fun u hu => ?_, fun x => ?_⟩
  · have h3 : sq rule A K h rr (emb (con s)) u = sq rule A K h rr (emb (con s)) T := h1 u hu
    rw [hr, hr] at h3
    exact funext fun i => Option.some.inj (congrFun h3 i)
  · refine h2 x _ ?_
    show sq rule A K h rr (emb (con s)) T x = _
    rw [hr]; rfl

theorem periodic {H : Node → Prop} [DecidablePred H] {c : Cf} {t p : ℕ} (h3 : 3 ∣ p)
    (h : rflow rule K H c (t + p) = rflow rule K H c t) (n : ℕ) :
    rflow rule K H c (t + p + n) = rflow rule K H c (t + n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have e : tn (t + p + n) = tn (t + n) := Fin.ext (by simp only [tn]; omega)
    rw [← add_assoc, ← add_assoc, rflow, rflow, ih, e]

/-- **Before a configuration comes back, a solver has entered every node of the area.** -/
theorem entered_before (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w)
    (hP : A.Proper) (h0 : Start s) (hA : ∀ i, A.Has (s i)) {t p u : ℕ} (h3 : 3 ∣ p) (hp : 0 < p)
    (h : rflow rule K A.Has (con s) (t + p) = rflow rule K A.Has (con s) t)
    (hu : rflow rule K A.Has (con s) (t + u) ≠ rflow rule K A.Has (con s) t) {b : Node} (hb : A.Has b) :
    ∃ v < t + p, ∃ x, (rflow rule K A.Has (con s) v x).head = b := by
  have per := periodic h3 h
  rcases entered_or_rest (K := K) hsol hP h0 hA hb with ⟨v, x, hx⟩ | ⟨T, hT, -⟩
  · induction v using Nat.strong_induction_on with
    | _ v ih =>
      by_cases hv : v < t + p
      · exact ⟨v, hv, x, hx⟩
      · refine ih (t + (v - (t + p))) (by omega) ?_
        rw [← per, show t + p + (v - (t + p)) = v by omega]; exact hx
  · exfalso
    have more : ∀ k n, rflow rule K A.Has (con s) (t + k * p + n) = rflow rule K A.Has (con s) (t + n) := by
      intro k n
      induction k with
      | zero => simp
      | succ k ih => rw [show t + (k + 1) * p + n = t + p + (k * p + n) by ring, per, ← add_assoc, ih]
    have hl : T ≤ T * p := Nat.le_mul_of_pos_right T hp
    apply hu
    rw [← more T u, hT _ (by omega), ← hT (t + T * p + 0) (by omega), more, add_zero]

end Finite

/-! ## Back and forth between two parallel sides -/

theorem ht_nsmul (a b : ℤ) (n : ℕ) (D : Node) : ht a b (n • D) = n * ht a b D := by
  simp only [ht, Prod.smul_fst, Prod.smul_snd]
  simp only [nsmul_eq_mul]; ring

section Class
variable (rule : View 1 → Option (Fin 1) × Silbot.Action) (K : Fin 3 → ZMod 6)

/-- **Back and forth on one line.** At the side `ht a b = 0` the configuration `c` leads away from the side:
for all large `n` it becomes `e`, moved by `n • D`. At the opposite side `e` leads back: it becomes `c`, moved
by `-(n • D)`. Before that, nobody comes next to the line where the other side would be. All times are
divisible by three, so that the same particle has its turn. -/
def BackAndForth (a b : ℤ) (c : Cf) : Prop :=
  ∃ (D : Node) (e : Cf) (n0 : ℕ), ht a b D < 0 ∧
    (∃ r q, 3 ∣ r ∧ 3 ∣ q ∧ ∀ n : ℕ, n0 ≤ n →
      rflow rule K (Half a b) c (r + n * q) = shift (n • D) e ∧
      ∀ m < r + n * q, ∀ i, n * ht a b D + 2 ≤ ht a b (rflow rule K (Half a b) c m i).head) ∧
    ∃ r q, 3 ∣ r ∧ 3 ∣ q ∧ ∀ n : ℕ, n0 ≤ n →
      rflow rule K (Half (-a) (-b)) e (r + n * q) = shift (-(n • D)) c ∧
      ∀ m < r + n * q, ∀ i, n * ht a b D + 2 ≤ ht (-a) (-b) (rflow rule K (Half (-a) (-b)) e m i).head

end Class

/-- A parallelogram with two sides on lines `x.1 = const` and two on lines `x.2 = const`. -/
theorem para1 {x0 x1 y0 y1 : ℤ} (hx : x0 + 2 ≤ x1) (hy : y0 + 2 ≤ y1) :
    (⟨x0, x1, y0, y1, x0 + y0, x1 + y1⟩ : Area).Proper := by
  have key : ∀ (P : Node → Prop) [DecidablePred P] (x y z : Node),
      (⟨x0, x1, y0, y1, x0 + y0, x1 + y1⟩ : Area).Has x → (⟨x0, x1, y0, y1, x0 + y0, x1 + y1⟩ : Area).Has y →
      (⟨x0, x1, y0, y1, x0 + y0, x1 + y1⟩ : Area).Has z → P x → P y → P z → x ≠ y → x ≠ z → y ≠ z →
      SideOK ((⟨x0, x1, y0, y1, x0 + y0, x1 + y1⟩ : Area).nodes.filter P) := fun P _ x y z h1 h2 h3 k1 k2 k3 a b c =>
    Or.inr (Finset.two_lt_card_iff.2 ⟨x, y, z, Finset.mem_filter.2 ⟨Area.mem_nodes.2 h1, k1⟩,
      Finset.mem_filter.2 ⟨Area.mem_nodes.2 h2, k2⟩, Finset.mem_filter.2 ⟨Area.mem_nodes.2 h3, k3⟩, a, b, c⟩)
  refine ⟨⟨by show x0 < x1; omega, by show y0 < y1; omega, by show x0 + y0 < x1 + y1; omega⟩,
    ⟨key _ (x0, y0) (x0, y0 + 1) (x0, y0 + 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
      key _ (x1, y0) (x1, y0 + 1) (x1, y0 + 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩,
    ⟨key _ (x0, y0) (x0 + 1, y0) (x0 + 2, y0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
      key _ (x0, y1) (x0 + 1, y1) (x0 + 2, y1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩,
    Or.inl (Finset.card_eq_one.2 ⟨(x0, y0), ?_⟩), Or.inl (Finset.card_eq_one.2 ⟨(x1, y1), ?_⟩)⟩
  case refine_37 | refine_38 =>
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Area.mem_nodes, Area.Has, Finset.mem_singleton, Prod.mk.injEq]
    omega
  all_goals first
    | exact rfl
    | (simp only [Area.Has]; omega)
    | (simp only [ne_eq, Prod.mk.injEq]; omega)

/-- A parallelogram with two sides on lines `x.1 = const` and two on lines `x.1 + x.2 = const`. -/
theorem para2 {x0 x1 s0 s1 : ℤ} (hx : x0 + 2 ≤ x1) (hs : s0 + 2 ≤ s1) :
    (⟨x0, x1, s0 - x1, s1 - x0, s0, s1⟩ : Area).Proper := by
  have key : ∀ (P : Node → Prop) [DecidablePred P] (x y z : Node),
      (⟨x0, x1, s0 - x1, s1 - x0, s0, s1⟩ : Area).Has x → (⟨x0, x1, s0 - x1, s1 - x0, s0, s1⟩ : Area).Has y →
      (⟨x0, x1, s0 - x1, s1 - x0, s0, s1⟩ : Area).Has z → P x → P y → P z → x ≠ y → x ≠ z → y ≠ z →
      SideOK ((⟨x0, x1, s0 - x1, s1 - x0, s0, s1⟩ : Area).nodes.filter P) := fun P _ x y z h1 h2 h3 k1 k2 k3 a b c =>
    Or.inr (Finset.two_lt_card_iff.2 ⟨x, y, z, Finset.mem_filter.2 ⟨Area.mem_nodes.2 h1, k1⟩,
      Finset.mem_filter.2 ⟨Area.mem_nodes.2 h2, k2⟩, Finset.mem_filter.2 ⟨Area.mem_nodes.2 h3, k3⟩, a, b, c⟩)
  refine ⟨⟨by show x0 < x1; omega, by show s0 - x1 < s1 - x0; omega, by show s0 < s1; omega⟩,
    ⟨key _ (x0, s0 - x0) (x0, s0 - x0 + 1) (x0, s0 - x0 + 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
      key _ (x1, s0 - x1) (x1, s0 - x1 + 1) (x1, s0 - x1 + 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩,
    ⟨Or.inl (Finset.card_eq_one.2 ⟨(x1, s0 - x1), ?_⟩), Or.inl (Finset.card_eq_one.2 ⟨(x0, s1 - x0), ?_⟩)⟩,
    key _ (x0, s0 - x0) (x0 + 1, s0 - x0 - 1) (x0 + 2, s0 - x0 - 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    key _ (x0, s1 - x0) (x0 + 1, s1 - x0 - 1) (x0 + 2, s1 - x0 - 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  case refine_19 | refine_20 =>
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Area.mem_nodes, Area.Has, Finset.mem_singleton, Prod.mk.injEq]
    omega
  all_goals first
    | exact rfl
    | (simp only [Area.Has]; omega)
    | (simp only [ne_eq, Prod.mk.injEq]; omega)

/-- **A long strip**: an area of width `W` between two parallel sides that looks like the strip up to
distance `L`, and a node of it at distance `L`. -/
theorem long_strip {a b : ℤ} (hs : Side a b) {W L : ℤ} (hW : 2 ≤ W) (hL : 2 ≤ L) :
    ∃ A : Area, A.Proper ∧ (∀ x, Box L x → (A.Has x ↔ -W ≤ ht a b x ∧ ht a b x ≤ 0)) ∧
      ∃ h, A.Has h ∧ ¬ Box (L - 1) h := by
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨_, para1 (x0 := -W) (x1 := 0) (y0 := -L) (y1 := L) (by omega) (by omega), fun x hx => ?_, (0, L), ?_, ?_⟩ <;>
      simp only [Box, Area.Has, ht] at * <;> omega
  · refine ⟨_, para1 (x0 := 0) (x1 := W) (y0 := -L) (y1 := L) (by omega) (by omega), fun x hx => ?_, (0, L), ?_, ?_⟩ <;>
      simp only [Box, Area.Has, ht] at * <;> omega
  · refine ⟨_, para1 (x0 := -L) (x1 := L) (y0 := -W) (y1 := 0) (by omega) (by omega), fun x hx => ?_, (L, 0), ?_, ?_⟩ <;>
      simp only [Box, Area.Has, ht] at * <;> omega
  · refine ⟨_, para1 (x0 := -L) (x1 := L) (y0 := 0) (y1 := W) (by omega) (by omega), fun x hx => ?_, (L, 0), ?_, ?_⟩ <;>
      simp only [Box, Area.Has, ht] at * <;> omega
  · refine ⟨_, para2 (x0 := -L) (x1 := L) (s0 := -W) (s1 := 0) (by omega) (by omega), fun x hx => ?_, (L, -L), ?_, ?_⟩ <;>
      simp only [Box, Area.Has, ht] at * <;> omega
  · refine ⟨_, para2 (x0 := -L) (x1 := L) (s0 := 0) (s1 := W) (by omega) (by omega), fun x hx => ?_, (L, -L), ?_, ?_⟩ <;>
      simp only [Box, Area.Has, ht] at * <;> omega

/-- The half-plane on the other side of the line at height `-W`. -/
def Above (a b W : ℤ) (x : Node) : Prop := -W ≤ ht a b x

instance (a b W : ℤ) : DecidablePred (Above a b W) := fun _ => by unfold Above; infer_instance

/-- In the strip, a particle that is not next to the far line reads only the near one, and conversely. -/
theorem same_strip {a b : ℤ} (hs : Side a b) {W L : ℤ} {A : Area}
    (hA : ∀ x, Box L x → (A.Has x ↔ -W ≤ ht a b x ∧ ht a b x ≤ 0)) {u : Node} (hu : Box (L - 2) u) :
    (-W + 2 ≤ ht a b u → Same (Half a b) A.Has u) ∧ (ht a b u ≤ -2 → Same (Above a b W) A.Has u) := by
  have b1 : ∀ d, Box L (u + dirVec d) := fun d => (hu.add d).mono (by omega)
  have b2 : ∀ d e, Box L (u + dirVec d + dirVec e) := fun d e => ((hu.add d).add e).mono (by omega)
  refine ⟨fun h d => ?_, fun h d => ?_⟩ <;>
  · have h1 := ht_dir hs d
    refine ⟨?_, fun e => ?_⟩
    · rw [hA _ (b1 d)]; simp only [Half, Above, ht_add]; omega
    · have h2 := ht_dir hs e
      rw [hA _ (b2 d e)]; simp only [Half, Above, ht_add]; omega

section Bounce
variable {rule : View 1 → Option (Fin 1) × Silbot.Action} {K : Fin 3 → ZMod 6}
  {out : View 1 → Finset (List (ZMod 6))}

theorem no_back_and_forth (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w)
    {a b : ℤ} (hs : Side a b) {s : Fin 3 → Node} (h0 : Start s) (hh : ∀ i, Half a b (s i)) (k : ℕ) :
    ¬ BackAndForth rule K a b (rflow rule K (Half a b) (con s) (3 * k)) := by
  rintro ⟨D, e, n0, hD, ⟨r, q, ⟨r1, rfl⟩, ⟨q1, rfl⟩, go⟩, r', q', ⟨r2, rfl⟩, ⟨q2, rfl⟩, back⟩
  obtain ⟨n1, hn1, hbox⟩ := start_box s
  obtain ⟨c, hc⟩ : ∃ c, c = rflow rule K (Half a b) (con s) (3 * k) := ⟨_, rfl⟩
  rw [← hc] at go back
  -- the width of the strip
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = n0 + (2 * (n1 + 3 * k) + 2).toNat +
      (ht a b (c 0).head - ht a b (e 0).head).natAbs + 1 := ⟨_, rfl⟩
  obtain ⟨go1, go2⟩ := go n (by omega)
  obtain ⟨ba1, ba2⟩ := back n (by omega)
  obtain ⟨W, hW⟩ : ∃ W : ℤ, W = -(n * ht a b D) := ⟨_, rfl⟩
  have hnW : (n : ℤ) ≤ W := by
    have : (n : ℤ) * 1 ≤ n * -ht a b D := mul_le_mul_of_nonneg_left (by omega) (by positivity)
    rw [hW]; linarith
  have hDn : ht a b (n • D) = -W := by rw [ht_nsmul, hW]; ring
  have eW : (n : ℤ) * ht a b D = -W := by rw [hW]; ring
  rw [eW] at go2 ba2
  obtain ⟨p1, hp1⟩ : ∃ p, p = r1 + n * q1 := ⟨_, rfl⟩
  obtain ⟨p2, hp2⟩ : ∃ p, p = r2 + n * q2 := ⟨_, rfl⟩
  rw [show 3 * r1 + n * (3 * q1) = 3 * p1 by rw [hp1]; ring] at go1 go2
  rw [show 3 * r2 + n * (3 * q2) = 3 * p2 by rw [hp2]; ring] at ba1 ba2
  obtain ⟨L, hL⟩ : ∃ L : ℤ, L = n1 + (3 * k + 3 * p1 + 3 * p2 : ℕ) + 3 := ⟨_, rfl⟩
  obtain ⟨A, hP, hA, h, hAh, hfar⟩ := long_strip hs (W := W) (L := L) (by omega) (by omega)
  have cv := con_val s
  -- from the start to the far side
  have run1 := agree (rule := rule) (K := K) (H := Half a b) (H' := A.Has) (c := con s) (T := 3 * k + 3 * p1)
    fun m hm i => by
      have hb := rflow_box (rule := rule) (K := K) (H := Half a b) cv hbox m i
      refine (same_strip hs hA (hb.mono (by push_cast at hL; omega))).1 ?_
      by_cases hmk : m < 3 * k
      · have := (ht_box hs hb).1
        omega
      · obtain ⟨m', rfl⟩ : ∃ m', m = 3 * k + m' := ⟨m - 3 * k, by omega⟩
        rw [rflow_add, ← hc]
        exact go2 m' (by omega) i
  have e1 : rflow rule K (Half a b) (con s) (3 * k + 3 * p1) = shift (n • D) e := by
    rw [rflow_add, ← hc, go1]
  have e1' : rflow rule K A.Has (con s) (3 * k + 3 * p1) = shift (n • D) e := by rw [run1 _ le_rfl, e1]
  -- and back
  have hmove : ∀ x, Above a b W (x + n • D) ↔ Half (-a) (-b) x := fun x => by
    simp only [Above, Half, ht_add, hDn, ht_neg]; omega
  have ev : ∀ i, Val (shift (n • D) e i) := fun i => by rw [← e1]; exact rflow_val cv _ i
  have eb : ∀ i, Box (n1 + (3 * k + 3 * p1 : ℕ)) (shift (n • D) e i).head := fun i => by
    rw [← e1]; exact rflow_box cv hbox _ i
  have run2 := agree (rule := rule) (K := K) (H := Above a b W) (H' := A.Has) (c := shift (n • D) e) (T := 3 * p2)
    fun m hm i => by
      have hb := rflow_box (rule := rule) (K := K) (H := Above a b W) ev eb m i
      refine (same_strip hs hA (hb.mono (by push_cast at hL ⊢; omega))).2 ?_
      have := ba2 m hm i
      rw [ht_neg] at this
      rw [rflow_move hmove, ht_shift, hDn]; omega
  have e2 : rflow rule K A.Has (con s) (3 * k + (3 * p1 + 3 * p2)) = c := by
    rw [show 3 * k + (3 * p1 + 3 * p2) = 3 * (k + p1) + 3 * p2 by ring, rflow_add,
      show 3 * (k + p1) = 3 * k + 3 * p1 by ring, e1', run2 _ le_rfl, rflow_move hmove, ba1, shift_shift,
      neg_add_cancel, shift_zero]
  have e0 : rflow rule K A.Has (con s) (3 * k) = c := by rw [run1 _ (by omega), hc]
  -- the configuration at the far side is another one
  have hne : shift (n • D) e ≠ c := fun h' => by
    have h1 := congrArg (fun c : Cf => ht a b (c 0).head) h'
    simp only [ht_shift, hDn] at h1
    omega
  have hpos : 0 < 3 * p1 + 3 * p2 := by
    by_contra hz
    rw [show 3 * k + (3 * p1 + 3 * p2) = 3 * k + 3 * p1 by omega, e1'] at e2
    exact hne e2
  have hin : ∀ i, A.Has (s i) := fun i => by
    have hb := hbox i
    have := (ht_box hs hb).1
    exact (hA _ (hb.mono (by omega))).2 ⟨by omega, hh i⟩
  obtain ⟨v, hv, x, hx⟩ := entered_before (K := K) hsol hP h0 hin (t := 3 * k) (p := 3 * p1 + 3 * p2)
    (u := 3 * p1) (by omega) hpos (by rw [e2, e0]) (by rw [e1', e0]; exact hne) hAh
  apply hfar
  rw [← hx]
  exact (rflow_box cv hbox v x).mono (by push_cast at hL; omega)

end Bounce

end OneColourNear

/-! ## The results -/

open OneColourNear OneColourStarts OneColourProximity OneColourSide Fresh in
/-- **The outcomes at the six sides.** Let a one-colour rule solve every admitted instance. For all
rotations and every start, either the group separates for ever in the plane, or there are a side `k` and a
depth `n` such that, for this start moved to depth `n` or more at a side, one of two lists holds:
* at `k` and `k + 3` nobody ever reads the side and only the first outcome occurs, at `k + 4` and `k + 5`
  nobody reads it and only the second one occurs, and the group reaches `k + 1` and `k + 2`;
* at `k + 3`, `k + 4`, `k + 5` nobody ever reads the side and only the second outcome occurs, and the group
  reaches `k`, `k + 1` and `k + 2`.
The start can be moved differently for each side. Nothing is assumed about particles that see nobody. -/
theorem oneColourNear_six (rule : View 1 → Option (Fin 1) × Silbot.Action)
    (out : View 1 → Finset (List (ZMod 6)))
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w)
    (K : Fin 3 → ZMod 6) {s : Fin 3 → Node} (h0 : Start s) :
    Apart (flow rule K (con s)) ∨ ∃ (k : ZMod 6) (n : ℤ), ∀ V : ZMod 6 → Node, (∀ j, hgt j (V j) ≤ -n) →
      let c := fun j => con fun i => s i + V j
      (Par rule K k (c k) ∧ Reads rule K (k + 1) (c (k + 1)) ∧ Reads rule K (k + 2) (c (k + 2)) ∧
        Par rule K (k + 3) (c (k + 3)) ∧ Off rule K (k + 4) (c (k + 4)) ∧ Off rule K (k + 5) (c (k + 5))) ∨
      (Reads rule K k (c k) ∧ Reads rule K (k + 1) (c (k + 1)) ∧ Reads rule K (k + 2) (c (k + 2)) ∧
        Off rule K (k + 3) (c (k + 3)) ∧ Off rule K (k + 4) (c (k + 4)) ∧ Off rule K (k + 5) (c (k + 5))) := by
  rcases vector (K := K) hsol h0 with h | ⟨D, hD, n, h⟩
  · exact Or.inl h
  obtain ⟨k, h1, h2, h3⟩ := direction hD
  refine Or.inr ⟨k, n, fun V hV => ?_⟩
  have pos : ∀ j, 0 < hgt j D → Reads rule K j (con fun i => s i + V j) := fun j hj => by
    rcases h j _ (hV j) with h | h | h
    exacts [h.2, absurd h.1 (by omega), absurd h.1 (by omega)]
  have zer : ∀ j, hgt j D = 0 → Par rule K j (con fun i => s i + V j) := fun j hj => by
    rcases h j _ (hV j) with h | h | h
    exacts [absurd h.1 (by omega), h.2, absurd h.1 (by omega)]
  have neg : ∀ j, hgt j D < 0 → Off rule K j (con fun i => s i + V j) := fun j hj => by
    rcases h j _ (hV j) with h | h | h
    exacts [absurd h.1 (by omega), absurd h.1 (by omega), h.2]
  have o3 := hgt_opp k D
  have o4 := hgt_4 k D
  have o5 := hgt_5 k D
  rcases h3 with h3 | h3
  · exact Or.inl ⟨zer _ h3, pos _ h1, pos _ h2, zer _ (by omega), neg _ (by omega), neg _ (by omega)⟩
  · exact Or.inr ⟨pos _ h3, pos _ h1, pos _ h2, neg _ (by omega), neg _ (by omega), neg _ (by omega)⟩

open OneColourNear OneColourStarts OneColourProximity OneColourSide Fresh in
/-- **Combinations that cannot occur at the six sides.** Hypotheses as in `oneColourStarts_opposite`. For
one start, moved to depth `n` or more at each side (`c j` at side `j`):
* at two neighbouring sides only the second outcome occurs;
* the first and the third outcome do not occur at all three of the sides `j`, `j + 2`, `j + 4`;
* if the third outcome occurs at `j`, only the second one occurs at the opposite side;
* if the first or the third outcome occurs at `j` and at `j + 2`, only the second one occurs at `j + 4`;
* if the third outcome occurs at `j` and at `j + 2`, only the second one occurs at `j + 3`, `j + 4`, `j + 5`;
* if the third outcome occurs at `j` and at `j + 1`, only the second one occurs at `j + 3` and `j + 4`. -/
theorem oneColourNear_combinations (rule : View 1 → Option (Fin 1) × Silbot.Action)
    (out : View 1 → Finset (List (ZMod 6)))
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w)
    (hst : (rule seesNone).2 = .stay) (K : Fin 3 → ZMod 6) {s : Fin 3 → Node} (h0 : Start s) :
    ∃ n : ℤ, ∀ V : ZMod 6 → Node, (∀ j, hgt j (V j) ≤ -n) →
      let c := fun j => con fun i => s i + V j
      let second := fun j => Off rule K j (c j)
      let third := fun j => Third rule K j (c j)
      let stays := fun j => Stays rule K j (c j)
      (∃ k, second k ∧ second (k + 1)) ∧
      ∀ j, ¬ (stays j ∧ stays (j + 2) ∧ stays (j + 4)) ∧ (third j → second (j + 3)) ∧
        (stays j → stays (j + 2) → second (j + 4)) ∧
        (third j → third (j + 2) → second (j + 3) ∧ second (j + 4) ∧ second (j + 5)) ∧
        (third j → third (j + 1) → second (j + 3) ∧ second (j + 4)) := by
  rcases vector (K := K) hsol h0 with h | ⟨D, hD, n, h⟩
  · exact absurd h (not_apart hsol hst h0 0)
  refine ⟨n, fun V hV => ?_⟩
  dsimp only
  have neg : ∀ j, hgt j D < 0 → Off rule K j (con fun i => s i + V j) := fun j hj => by
    rcases h j _ (hV j) with h | h | h
    exacts [absurd h.1 (by omega), absurd h.1 (by omega), h.2]
  have st : ∀ j, Stays rule K j (con fun i => s i + V j) → 0 ≤ hgt j D := fun j hj => by
    rcases h j _ (hV j) with h | h | h
    exacts [h.1.le, h.1.ge, absurd hj h.2.not_stays]
  have th : ∀ j, Third rule K j (con fun i => s i + V j) → 0 < hgt j D := fun j hj => by
    rcases h j _ (hV j) with h | h | h
    exacts [h.1, absurd hj h.2.not_third, absurd (Or.inr hj) h.2.not_stays]
  constructor
  · obtain ⟨k, h1, h2, -⟩ := direction hD
    refine ⟨k + 4, neg _ (by have := hgt_4 k D; omega), ?_⟩
    rw [show k + 4 + 1 = k + 5 by ring]
    exact neg _ (by have := hgt_5 k D; omega)
  intro j
  have o1 := hgt_next j D
  have o3 := hgt_opp j D
  have o4 := hgt_4 j D
  have o5 := hgt_5 j D
  -- if `D` leads neither away from `j` nor from `j + 2`, it leads away from `j + 4`
  have key : 0 ≤ hgt j D → 0 ≤ hgt (j + 2) D → hgt (j + 4) D < 0 := by
    intro h1 h2
    by_contra hc
    obtain ⟨k, k1, k2, -⟩ := direction hD
    have z : ∀ i, hgt i D = 0 := by
      have z0 : hgt j D = 0 := by omega
      have z2 : hgt (j + 2) D = 0 := by omega
      have cover : ∀ i j : ZMod 6, i = j ∨ i = j + 1 ∨ i = j + 2 ∨ i = j + 3 ∨ i = j + 4 ∨ i = j + 5 := by decide
      intro i
      rcases cover i j with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have := z (k + 1)
    omega
  refine ⟨fun ⟨a, b, c⟩ => ?_, fun a => neg _ (by have := th _ a; omega), fun a b => neg _ (key (st _ a) (st _ b)),
    fun a b => ?_, fun a b => ?_⟩
  · have := key (st _ a) (st _ b)
    have := st _ c
    omega
  · have := th _ a
    have := th _ b
    exact ⟨neg _ (by omega), neg _ (by omega), neg _ (by omega)⟩
  · have := th _ a
    have := th _ b
    exact ⟨neg _ (by omega), neg _ (by omega)⟩

open OneColourNear OneColourStarts OneColourProximity OneColourSide Fresh in
/-- **Starts at any depth, near a side or not.** Hypotheses as in `oneColourStarts_opposite`. The vector `D ≠ 0`
of the motion in the plane decides, at each side `j` and for this start moved by any `V`:
* if `D` leads to the side, somebody reads it;
* if not, somebody reads it only from the finitely many depths less than a bound `n`; and if nobody reads
  it, only the first outcome occurs (`D` parallel to the side) or only the second one (`D` away from it).
So all other outcomes come from a visit to the side, and near a side that `D` does not lead to there are
only finitely many cases up to translation along the side. -/
theorem oneColourNear_start (rule : View 1 → Option (Fin 1) × Silbot.Action)
    (out : View 1 → Finset (List (ZMod 6)))
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w)
    (hst : (rule seesNone).2 = .stay) (K : Fin 3 → ZMod 6) {s : Fin 3 → Node} (h0 : Start s) :
    ∃ D, D ≠ 0 ∧ Drift rule K (con s) D ∧ ∀ j,
      (0 < hgt j D ∧ ∀ V, Reads rule K j (con fun i => s i + V)) ∨
      (hgt j D ≤ 0 ∧ ∃ n : ℤ, ∀ V,
        (Reads rule K j (con fun i => s i + V) → -n < hgt j V) ∧
        (¬ Reads rule K j (con fun i => s i + V) →
          (hgt j D = 0 ∧ Par rule K j (con fun i => s i + V)) ∨
          (hgt j D < 0 ∧ Off rule K j (con fun i => s i + V)))) := by
  obtain ⟨D, hD0, hD⟩ := oneColourProximity_drift rule out hsol hst K h0
  refine ⟨D, hD0, hD, fun j => ?_⟩
  have hs := sd_side j
  by_cases hd : 0 < hgt j D
  · exact Or.inl ⟨hd, fun V => reaches hs (drift_move hD V) hd⟩
  · obtain ⟨n, hn⟩ := deep_run hs hD (not_lt.1 hd)
    refine Or.inr ⟨not_lt.1 hd, n, fun V => ⟨?_, fun hr => ?_⟩⟩
    · rintro ⟨t, i, h⟩
      by_contra hc
      exact absurd h (not_lt.2 ((hn V (not_lt.1 hc) t).2 i))
    · unfold Reads at hr
      push Not at hr
      have hu := unseen_of hs hr
      rcases (not_lt.1 hd).lt_or_eq with h | h
      · exact Or.inr ⟨h, hu, only_inward (drift_move hD V) h hu⟩
      · exact Or.inl ⟨h, hu, only_along (drift_move hD V) hD0 h hu⟩

open OneColourNear OneColourStarts OneColourMotions OneColourProximity OneColourSide Fresh in
/-- **From a side to the next side.** Let a one-colour rule solve every admitted instance, and let its lone
particles stay. For all rotations and every start in the half-plane of side `j`, deep or not: the third
outcome occurs at side `j`, or there is a vector `E ≠ 0` that does not lead to side `j` and such that, for
every `R`, in every area `areaOf M` with side `j` whose other bounds are at least some `n`:
* up to some time `T ≥ R` the group moves as if side `j` were the only side;
* before `T` nobody reads another side;
* at `T` somebody reads a side `i ≠ j` toward which `E` leads.
By `direction` the vector `E` leads to two or three consecutive sides. -/
theorem oneColourNear_next (rule : View 1 → Option (Fin 1) × Silbot.Action)
    (out : View 1 → Finset (List (ZMod 6)))
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w) (hl : LoneStays rule)
    (K : Fin 3 → ZMod 6) (j : ZMod 6) {s : Fin 3 → Node} (h0 : Start s) (hh : ∀ i, HP j (s i)) :
    Splits rule K (sd j).1 (sd j).2 (con s) ∨
    ∃ E, E ≠ 0 ∧ hgt j E ≤ 0 ∧ RDrift rule K (HP j) (con s) E ∧ ∀ R : ℕ, ∃ n : ℤ, ∀ M : ZMod 6 → ℤ,
      M j = 0 → (∀ i, i ≠ j → n ≤ M i) →
      ∃ T ≥ R, (∀ t ≤ T, rflow rule K (areaOf M).Has (con s) t = rflow rule K (HP j) (con s) t) ∧
        (∀ t < T, ∀ x i, i ≠ j → hgt i (rflow rule K (areaOf M).Has (con s) t x).head ≤ M i - 2) ∧
        ∃ x i, i ≠ j ∧ 0 < hgt i E ∧ M i - 2 < hgt i (rflow rule K (areaOf M).Has (con s) T x).head := by
  rcases oneColourMotions_side rule out hsol hl K (sd_side j) h0 hh with ⟨E, hE, h1, h2⟩ | ⟨E, h1, r, q, hq, h2⟩ | h
  · exact Or.inr ⟨E, hE, h1.le, h2, next (con_val s) h2 hE⟩
  · have hE : E ≠ 0 := by rintro rfl; simp [ht] at h1
    have h3 : RDrift rule K (HP j) (con s) E := ⟨r, q, hq, fun n => (h2 n).2⟩
    exact Or.inr ⟨E, hE, h1.le, h3, next (con_val s) h3 hE⟩
  · exact Or.inl h

open OneColourNear OneColourProximity OneColourSide Fresh in
/-- **In a finite area a solver enters every node before a configuration comes back.** Let a one-colour
rule solve every admitted instance. In every proper area `A`, for all rotations and every start in `A`: if
the round robin without a black hole has the same configuration at `t` and `t + p` (`p` divisible by
three), and another one at some time `t + u`, then every node of `A` has been entered before `t + p`.
Nothing is assumed about particles that see nobody. -/
theorem oneColourNear_repeat (rule : View 1 → Option (Fin 1) × Silbot.Action)
    (out : View 1 → Finset (List (ZMod 6)))
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w)
    (K : Fin 3 → ZMod 6) {A : Area} (hP : A.Proper) {s : Fin 3 → Node} (h0 : Start s)
    (hA : ∀ i, A.Has (s i)) {t p u : ℕ} (h3 : 3 ∣ p) (hp : 0 < p)
    (h : rflow rule K A.Has (con s) (t + p) = rflow rule K A.Has (con s) t)
    (hu : rflow rule K A.Has (con s) (t + u) ≠ rflow rule K A.Has (con s) t) :
    ∀ b, A.Has b → ∃ v < t + p, ∃ x, (rflow rule K A.Has (con s) v x).head = b :=
  fun _ hb => entered_before hsol hP h0 hA h3 hp h hu hb

open OneColourNear OneColourProximity OneColourSide Fresh in
/-- **A group that goes back and forth between two parallel sides fails**, for every one-colour rule, every
output rule, all rotations and every start in a half-plane: if from some configuration that the group reaches
there (after `3 k` turns) it goes back and forth on one line between the side and an opposite one, the rule
fails on an admitted instance. In a long strip the group enters only nodes near this line, and a black
hole far away is not found. So no solver has this combination of outcomes. -/
theorem oneColourNear_back_and_forth_fails (rule : View 1 → Option (Fin 1) × Silbot.Action)
    (out : View 1 → Finset (List (ZMod 6)))
    (K : Fin 3 → ZMod 6) {a b : ℤ} (hs : Side a b) {s : Fin 3 → Node} (h0 : Start s)
    (hh : ∀ i, Half a b (s i)) (k : ℕ)
    (h : BackAndForth rule K a b (rflow rule K (Half a b) (con s) (3 * k))) :
    ∃ w : World, w.Admitted ∧ ¬ Solves .proximity (alg rule out) w := by
  by_contra hc
  push Not at hc
  exact no_back_and_forth hc hs h0 hh k h

end MobilityMatters.Survey.BlackHoleSearchAmoebots
