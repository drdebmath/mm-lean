module
public import MobilityMatters.Survey.BlackHoleSearchAmoebots.OneColourClash
@[expose] public section
/-!
# One colour, rules with compass: the first step from the straight start

Hub task #7516 (continues #7510). Model: `model_proximity` of `ParticleModel.lean`, unchanged, with its declared
restrictions (three particles, no Δ start), rotations fixed for the run. Source: [DiLuna2026Proximity], arXiv
2611.12170v1; pages are PDF pages. The model is on pp. 3-4, the initial configuration and the problem are Definitions 1 and 2
(p. 4): the particles have a common chirality only (p. 3), so the adversary chooses their rotations; the scheduler is fair and
asynchronous (p. 4).

No theorem here assumes that the rule does or does not use the compass. `act rule κ x y` is the decision of a contracted
particle of rotation `κ` at the origin that sees contracted fellows at `x` and `y` and no boundary; the direction is read from
outside. So `act rule κ (dirVec a) (dirVec a + dirVec a)` is the decision of an end of the straight start, whose neighbour is
in direction `a`, and `act rule κ (dirVec v) (dirVec (3 + v))` is that of the middle particle.

| Source | Lean name | Status |
|---|---|---|
| Corollary 2, second half (p. 6): 3 particles, 1 colour, proximity goal; row `obligation_lb_DiLuna2026Proximity_proximity_1` | `cor2_three_one` (`Lower.lean`) | STATED ONLY; neither proved nor refuted here |
| not in the source, part of (1) of the task: **if for some rotation an end of the straight start goes to a node that is not next to the middle particle, the rule fails on some admitted instance** | `oneColourCompass_away` | PROVED for every rule and every output rule. Hypotheses: `act rule κ (dirVec a) (dirVec a + dirVec a) = some d`; `d` is not `a`, `a + 1`, `a - 1`. Nothing is assumed about the middle particle |
| not in the source: the same for the straight and the bent starts | `oneColourCompass_leaves` | PROVED. Hypotheses: `Shp a c` (the start is straight, or bent at the neighbour); `Leaves a c d` (the target is far from the middle of the two fellows); the particle decides `d` for some rotation |
| not in the source: which directions these are | `oneColourCompass_directions` | PROVED. No hypothesis. Straight start: 3 of 6; bent start: 2 of 6 |
| not in the source, first half of (2) of the task, **without the rules that push**: the middle particle of the straight start stays for all rotations | `oneColourCompass_middle` | PROVED: some admitted instance is not solved. Hypotheses: the middle particle stays for all rotations; no end expands toward the middle particle, for any rotation |
| not in the source: the same if only some lines are used | `oneColourCompass_circles` | PROVED. Hypothesis: `Circles rule μ κ V`: on the lines `V` the middle particle, of rotation `μ`, stays, and the ends, of rotations `κ` and `κ + 3`, stay or go around it to a line of `V` |
| not in the source, first half of (2) of the task: the middle particle stays, and an end pushes into it for some rotation | - | NOT FORMALISED; open. The search is undecided, see below |
| not in the source, second half of (2) of the task: **what is missing** | `oneColourCompass_remains` | PROVED: `cor2_three_one` is equivalent to its restriction to the rules with `¬ Free rl` and `Left rl`. No hypothesis. The restricted statement is open |
| not in the source: `Left` in words | `oneColourCompass_left` | PROVED. Hypothesis: `Left rule`. Then the middle particle of the straight start moves for some rotation, or an end pushes into it for some rotation |
| not in the source: a rule with compass to which `oneColourCompass_away` applies | `oneColourCompass_example` | PROVED. No hypothesis |

**No survey row is proved here.** The instances exist by contradiction (some instance of a short list is not solved); they
are not named.

## The proof

* `survivors`: a fair run of a solver comes to rest with a survivor, and all survivors are within two hops of the black hole.
  `Ends` is this property for the runs from a configuration.
* `first_death`, `after_death`: the black hole is the target of the first step. The particle looks, goes there and is dead. Its
  two fellows are next to each other and **have not looked yet**, so their rotations are still free. `Off`: twice the distance
  of the black hole from the middle of the two is at least five, so no two nodes with this middle are both within two
  hops of the black hole (`Off.not`).
* **A lone particle walks** (`worlds`). Turn the instance by half a turn around the middle of the two fellows. This gives
  a second instance with the same two survivors. In the interior a lone particle is never at rest (`lone_moves`), so in both
  instances both survivors live for ever, the two runs are equal, and they come to rest within two hops of both
  black holes. These are at least five hops apart.
* **A lone particle stays** (`stays_false`). Give the two survivors opposite rotations. As long as both act together, the
  configuration is symmetric about the middle. By `Off.not` it must not come to rest. So (`moves`, `swaps`, `leaves`), for all
  rotations: a particle next to its only fellow moves; if it does not push the fellow, then the two change places in two
  moves; if it pushes, then the fellow goes elsewhere. These three facts hold everywhere in the interior. So the
  scheduler can go on for ever with one particle at a fixed node `z`: the outer one pushes, the one at `z` leaves,
  the outer one enters `z`; or the two change places. Nobody enters the black hole, which is at least two hops from `z`.
* `no_circle`: the ends have opposite rotations and act together. The line turns around the middle particle and never comes
  near a black hole that is five hops away.
* `never`, `two_moves`, `survivors` are `win_of_trap`, `rn_two`, `solved_run` of the earlier files, for any goal, for any
  rotations, and with the survivor.

## What the search says (a guide, not proved in Lean)

`ownscratch/lane1/t7516`. Different from `w.cpp` and `w2.cpp` of #7510: the middle particle is fixed to stay, the first step of
the ends is fixed, and a lone particle that walks away for ever counts as a failure. The time was about 40 CPU-minutes, more than the 30
that the task allows, because the runs for certificates came on top.

* An end steps away from the middle particle: no table survives in the plane, in a second (lone particles stay) or a few
  seconds (they walk). The defeating schedules use only views with one fellow; this led to the proof above, which
  needs no certificate.
* An end pushes into the middle particle, which stays in the straight start: undecided after 210 seconds, neither a table nor
  a contradiction. With the extra conditions "all ends push", "two survivors that see each other stay" and "apart from the
  straight line at most one particle is enabled" no table survives.

## What is left

The rules of `Left` that use the compass. In the straight start each end stays, slides to a node next to the middle particle or
pushes into it, and the middle particle moves for some rotation or an end pushes for some rotation. `after_death` and
`stays_false` need two fellows that have not looked yet; they say nothing about later deaths.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots
open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter
namespace OneColourCompass
open Fresh OneColourFixedOpp OneColourProximity OneColourSide OneColourSchedules OneColourBent
open OneColourMotions (start_of)
open OneColourFixed (Hex)

/-! ## Runs with any rotations -/

section Bridge
variable {rule : View 1 → Option (Fin 1) × Silbot.Action} {out : View 1 → Finset (List (ZMod 6))} {w : World}
  {K : Fin 3 → ZMod 6}

/-- Every fair run of a solver comes to rest with a survivor, and then every survivor is within two hops of the black
hole (`solved_run`, with the survivor). -/
theorem survivors (hs : Solves .proximity (alg rule out) w) (ms : ℕ → Mac)
    (hf : ∀ i t, ∃ u ≥ t, (ms u).Has i) :
    ∃ t, (∃ i, sq rule w.area K w.hole ms (strt w) t i ≠ none) ∧ (∀ u ≥ t, sq rule w.area K w.hole ms (strt w) u = sq rule w.area K w.hole ms (strt w) t) ∧
      ∀ i S, sq rule w.area K w.hole ms (strt w) t i = some S → InN2 S.head w.hole := by
  let r : Silbot.Run (Fin 3) := ⟨fun t => blk (ms (t / 4)) (t % 4), ori K⟩
  have hev : ∀ n k, k < 4 → r.ev (4 * n + k) = blk (ms n) k := by
    intro n k hk
    show blk (ms ((4 * n + k) / 4)) ((4 * n + k) % 4) = _
    rw [show (4 * n + k) / 4 = n by omega, show (4 * n + k) % 4 = k by omega]
  have hst : ∀ t, states (alg rule out) w r (t + 1) =
      (states (alg rule out) w r t).step (alg rule out) w (ori K) (r.ev t) := fun _ => rfl
  have main : ∀ n, Rel (states (alg rule out) w r (4 * n)) (sq rule w.area K w.hole ms (strt w) n)
      fun _ => none := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun i => rfl, fun i S hS => Option.some.inj hS, fun _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨s1, s2, s3, e1, e2, e3, -, -, -, -, hr⟩ :=
        st_blk (rule := rule) (out := out) (w := w) (K := K) ih (ms n)
      have f0 := hst (4 * n)
      have f1 := hst (4 * n + 1)
      have f2 := hst (4 * n + 2)
      have f3 := hst (4 * n + 3)
      have e0 := hev n 0 (by omega)
      rw [add_zero] at e0
      rw [e0, ← e1] at f0
      rw [f0, hev n 1 (by omega), ← e2] at f1
      rw [f1, hev n 2 (by omega), ← e3] at f2
      rw [f2, hev n 3 (by omega)] at f3
      rw [show 4 * (n + 1) = 4 * n + 3 + 1 by omega, f3]
      exact hr
  have hph : ∀ t, Ph (states (alg rule out) w r t) (r.ev t) := by
    intro t
    obtain ⟨n, hN⟩ : ∃ n, t = 4 * n ∨ t = 4 * n + 1 ∨ t = 4 * n + 2 ∨ t = 4 * n + 3 :=
      ⟨t / 4, by omega⟩
    obtain ⟨s1, s2, s3, e1, e2, e3, p0, p1, p2, p3, -⟩ :=
      st_blk (rule := rule) (out := out) (w := w) (K := K) (main n) (ms n)
    have f0 := hst (4 * n)
    have f1 := hst (4 * n + 1)
    have f2 := hst (4 * n + 2)
    have e0 := hev n 0 (by omega)
    rw [add_zero] at e0
    rw [e0, ← e1] at f0
    rw [f0, hev n 1 (by omega), ← e2] at f1
    rw [f1, hev n 2 (by omega), ← e3] at f2
    rcases hN with h | h | h | h
    · rw [h, e0]; exact p0
    · rw [h, f0, hev n 1 (by omega)]; exact p1
    · rw [h, f1, hev n 2 (by omega)]; exact p2
    · rw [h, f2, hev n 3 (by omega)]; exact p3
  have hfair : Silbot.Fair r := by
    intro i t
    obtain ⟨u, hu, hm⟩ := hf i t
    have h0 := hev u 0 (by omega)
    have h1 := hev u 1 (by omega)
    have h2 := hev u 2 (by omega)
    have h3 := hev u 3 (by omega)
    cases hmu : ms u with
    | nop => rw [hmu] at hm; exact hm.elim
    | one j =>
      rw [hmu] at hm h0 h1
      obtain rfl : i = j := hm
      exact ⟨⟨4 * u + 0, by omega, h0⟩, ⟨4 * u + 1, by omega, h1⟩⟩
    | two j k hjk =>
      rw [hmu] at hm h0 h1 h2 h3
      rcases (hm : i = j ∨ i = k) with rfl | rfl
      · exact ⟨⟨4 * u + 0, by omega, h0⟩, ⟨4 * u + 2, by omega, h2⟩⟩
      · exact ⟨⟨4 * u + 1, by omega, h1⟩, ⟨4 * u + 3, by omega, h3⟩⟩
  obtain ⟨t, ⟨i0, hi0⟩, hc, hg⟩ := hs r ⟨fun _ => rfl, hph, hfair⟩
  obtain ⟨ha, hsh, -⟩ := main t
  have hcc := hc (4 * t) (by omega)
  rw [hcc] at ha hsh
  refine ⟨t, ⟨i0, fun h0 => ?_⟩, fun u hu => ?_, fun i S hS => ?_⟩
  · have := ha i0
    rw [hi0, h0] at this; cases this
  · exact rel_unique (main u) (main t) ((hc (4 * u) (by omega)).trans (hc (4 * t) (by omega)).symm)
  · have h1 := hg i (by rw [ha, hS]; rfl)
    have h2 := (h1.2 _ h1.1).1
    rw [hsh i S hS] at h2
    exact h2

end Bridge

section Engine
variable {rule : View 1 → Option (Fin 1) × Silbot.Action} {A : Area} {K : Fin 3 → ZMod 6} {b : Node}

/-- Every fair run from `f`, with the rotations `K`, comes to rest with a survivor within two hops of `b`, and with no
survivor farther away. -/
def Ends (rule : View 1 → Option (Fin 1) × Silbot.Action) (A : Area) (K : Fin 3 → ZMod 6) (b : Node) (f : Conf) : Prop :=
  ∀ ms : ℕ → Mac, (∀ i t, ∃ u ≥ t, (ms u).Has i) → ∃ t, (∃ i, sq rule A K b ms f t i ≠ none) ∧
    (∀ u ≥ t, sq rule A K b ms f u = sq rule A K b ms f t) ∧
    ∀ i S, sq rule A K b ms f t i = some S → InN2 S.head b

theorem Ends.cons {f : Conf} (m : Mac) (h : Ends rule A K b f) : Ends rule A K b (ap rule A K b f m) := by
  intro ms hf
  let ms' : ℕ → Mac := fun t => Nat.casesOn t m ms
  have hs : ∀ t, sq rule A K b ms' f (t + 1) = sq rule A K b ms (ap rule A K b f m) t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      show ap rule A K b (sq rule A K b ms' f (t + 1)) (ms t) = _
      rw [ih]; rfl
  obtain ⟨t, h1, h2, h3⟩ := h ms' fun i t => by
    obtain ⟨u, hu, h1⟩ := hf i t
    exact ⟨u + 1, by omega, h1⟩
  have e : sq rule A K b ms (ap rule A K b f m) t = sq rule A K b ms' f t := by rw [← hs, h2 (t + 1) (by omega)]
  refine ⟨t, by rw [e]; exact h1, fun u hu => ?_, by rw [e]; exact h3⟩
  rw [← hs, h2 (u + 1) (by omega), e]

theorem Ends.list {f : Conf} : ∀ l : List Mac, Ends rule A K b f → Ends rule A K b (rn rule A K b f l)
  | [], h => h
  | m :: l, h => Ends.list l (h.cons m)

/-- **Traps** (`win_of_trap`, for any goal `Q`). -/
theorem never {b : Node} (Q : Conf → Prop) (Z : Conf → Prop)
    (h : ∀ f, Z f → ∃ l1 l2, Z (rn rule A K b f (l1 ++ l2)) ∧
      (∀ i, f i ≠ none → ∃ m ∈ l1 ++ l2, Mac.Has m i) ∧
      (¬ Q f ∨ rn rule A K b f l1 ≠ f))
    {f : Conf} (hf : Z f) : ∃ ms : ℕ → Mac, (∀ i t, ∃ u ≥ t, (ms u).Has i) ∧
      ∀ t, ¬ ((∀ u ≥ t, sq rule A K b ms f u = sq rule A K b ms f t) ∧ Q (sq rule A K b ms f t)) := by
  classical
  have h' : ∀ f, Z f → ∃ l, Z (rn rule A K b f l) ∧ (∀ i, ∃ m ∈ l, Mac.Has m i) ∧
      (¬ Q f ∨ ∃ n ≤ l.length, rn rule A K b f (l.take n) ≠ f) := by
    intro f hf
    obtain ⟨l1, l2, h1, h2, h3⟩ := h f hf
    have hd : ∀ L : List (Fin 3), (∀ i ∈ L, f i = none) → rn rule A K b f (L.map .one) = f := by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons a L ih =>
        intro hL
        have e : rn rule A K b f ((a :: L).map .one) =
          rn rule A K b (ap rule A K b f (.one a)) (L.map .one) := rfl
        rw [e, ap_dead (hL a (by simp))]
        exact ih fun i hi => hL i (by simp [hi])
    obtain ⟨D, hD, hD'⟩ : ∃ D : List Mac, rn rule A K b f D = f ∧ ∀ i, f i = none → .one i ∈ D := by
      refine ⟨(([0, 1, 2] : List (Fin 3)).filter fun i => decide (f i = none)).map .one,
        hd _ fun i hi => by simpa using (List.mem_filter.1 hi).2, fun i hi =>
        List.mem_map.2 ⟨i, List.mem_filter.2 ⟨by clear hi; fin_cases i <;> simp, by simpa using hi⟩, rfl⟩⟩
    refine ⟨(D ++ l1) ++ l2, ?_, fun i => ?_, ?_⟩
    · rw [List.append_assoc, rn_append, hD]; exact h1
    · by_cases hi : f i = none
      · refine ⟨.one i, ?_, rfl⟩
        rw [List.append_assoc]
        exact List.mem_append_left _ (hD' i hi)
      · obtain ⟨m, hm, hh⟩ := h2 i hi
        refine ⟨m, ?_, hh⟩
        rw [List.append_assoc]
        exact List.mem_append_right _ hm
    · refine h3.imp id fun h3 => ⟨(D ++ l1).length, ?_, ?_⟩
      · rw [List.length_append (as := D ++ l1)]; omega
      · rw [List.take_left, rn_append, hD]; exact h3
  clear h
  choose! B hB1 hB2 hB3 using h'
  let nx : Conf × List Mac → Conf × List Mac := fun x =>
    match x.2 with
    | [] => (x.1, B x.1)
    | e :: l => (ap rule A K b x.1 e, l)
  let X : ℕ → Conf × List Mac := fun t => nx^[t] (f, [])
  have hX : ∀ t, X (t + 1) = nx (X t) := fun t => Function.iterate_succ_apply' _ _ _
  let cur : ℕ → Mac := fun t => ((X t).2.head?).getD .nop
  have hst : ∀ t, sq rule A K b cur f t = (X t).1 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      show ap rule A K b (sq rule A K b cur f t) (cur t) = _
      rw [ih, hX]
      rcases hx : (X t).2 with _ | ⟨e, l⟩
      · simp [cur, nx, hx, ap]
      · simp [cur, nx, hx]
  have hinv : ∀ t, Z (rn rule A K b (X t).1 (X t).2) := by
    intro t
    induction t with
    | zero => exact hf
    | succ t ih =>
      rw [hX]
      rcases hx : (X t).2 with _ | ⟨e, l⟩
      · rw [hx] at ih
        simp only [nx, hx]
        exact hB1 _ ih
      · rw [hx] at ih
        simp only [nx, hx]
        exact ih
  have hadv : ∀ n t, n ≤ (X t).2.length → (X (t + n)).1 = rn rule A K b (X t).1 ((X t).2.take n) ∧
      (X (t + n)).2 = (X t).2.drop n := by
    intro n
    induction n with
    | zero => intro t _; exact ⟨by simp [rn], by simp⟩
    | succ n ih =>
      intro t hn
      rcases hx : (X t).2 with _ | ⟨e, l⟩
      · simp [hx] at hn
      · have h1 : X (t + 1) = (ap rule A K b (X t).1 e, l) := by rw [hX]; simp only [nx, hx]
        have h2 := ih (t + 1) (by rw [h1]; simp only [hx, List.length_cons] at hn; simp; omega)
        rw [h1] at h2
        rw [show t + (n + 1) = t + 1 + n by omega]
        exact ⟨by rw [h2.1]; rfl, by rw [h2.2]; rfl⟩
  have hbd : ∀ t, ∃ u ≥ t, (X u).2 = [] := fun t =>
    ⟨t + (X t).2.length, by omega, by rw [(hadv _ t le_rfl).2]; simp⟩
  have hblock : ∀ u, (X u).2 = [] → Z (X u).1 ∧ X (u + 1) = ((X u).1, B (X u).1) := by
    intro u hu
    have := hinv u
    rw [hu] at this
    exact ⟨this, by rw [hX]; simp only [nx, hu]⟩
  refine ⟨cur, fun i t => ?_, ?_⟩
  · obtain ⟨u, hu, h0⟩ := hbd t
    obtain ⟨hz, h1⟩ := hblock u h0
    obtain ⟨m, hm, hmi⟩ := hB2 _ hz i
    obtain ⟨a, c, hac⟩ := List.append_of_mem hm
    have h2 := (hadv a.length (u + 1) (by rw [h1, hac]; simp)).2
    rw [h1, hac] at h2
    refine ⟨u + 1 + a.length, by omega, ?_⟩
    have : cur (u + 1 + a.length) = m := by simp [cur, h2]
    rw [this]; exact hmi
  · rintro t ⟨hq, hg⟩
    obtain ⟨u, hu, h0⟩ := hbd t
    obtain ⟨hz, h1⟩ := hblock u h0
    have hcu := hq u hu
    rw [hst u] at hcu
    rcases hB3 _ hz with hb | ⟨n, hle, hn⟩
    · exact hb (hcu ▸ hg)
    · apply hn
      have h2 := (hadv n (u + 1) (by rw [h1]; exact hle)).1
      rw [h1] at h2
      rw [← h2, ← hst, hq _ (by omega), hcu]

/-- A trap in which something changes in each round, or the goal does not hold, has no run that ends. -/
theorem Ends.no_trap {f : Conf} (h : Ends rule A K b f) (Z : Conf → Prop)
    (hZ : ∀ f, Z f → ∃ l1 l2, Z (rn rule A K b f (l1 ++ l2)) ∧ (∀ i, f i ≠ none → ∃ m ∈ l1 ++ l2, Mac.Has m i) ∧
      (¬ (∀ i S, f i = some S → InN2 S.head b) ∨ rn rule A K b f l1 ≠ f)) : ¬ Z f := fun hf => by
  obtain ⟨ms, h1, h2⟩ := never (fun f => ∀ i S, f i = some S → InN2 S.head b) Z hZ hf
  obtain ⟨t, -, h3, h4⟩ := h ms h1
  exact h2 t ⟨h3, h4⟩

/-- A configuration that nobody changes is at the goal. -/
theorem Ends.rest {f : Conf} (h : Ends rule A K b f) (hf : ∀ i, ap rule A K b f (.one i) = f) :
    ∀ i S, f i = some S → InN2 S.head b := by
  by_contra hn
  refine h.no_trap (fun g => g = f) ?_ rfl
  rintro g rfl
  refine ⟨[.one 0, .one 1, .one 2], [], ?_, fun i _ => ⟨.one i, by fin_cases i <;> simp, rfl⟩, Or.inl hn⟩
  simp only [rn, List.append_nil, List.foldl, hf]

/-! ## Decisions in the plane, for any rotation -/

/-- **The decision of a contracted particle** of rotation `κ` at `0`, away from the boundary, that sees contracted fellows
at `a` and `c`: the direction, seen from outside. -/
def act (rule : View 1 → Option (Fin 1) × Silbot.Action) (κ : ZMod 6) (a c : Node) : Option (ZMod 6) :=
  out0 κ (rule (vue a c κ)).2

/-- A decision as a target. -/
def tgt (p : Node) : Option (ZMod 6) → Silbot.Decision
  | none => .stay
  | some d => .toward (p + dirVec d)

theorem act_sym (κ : ZMod 6) (a c : Node) : act rule κ a c = act rule κ c a := by
  have : vue a c κ = vue c a κ := by simp only [vue, cel, or_comm]
  unfold act; rw [this]

theorem act_far (κ : ZMod 6) (a : Node) {c c' : Node} (h : ¬ Hex 2 c) (h' : ¬ Hex 2 c') :
    act rule κ a c = act rule κ a c' := by
  have key : ∀ x, Hex 2 x → cel a c x = cel a c' x := fun x hx => by
    have h1 : x ≠ c := fun e => h (e ▸ hx)
    have h2 : x ≠ c' := fun e => h' (e ▸ hx)
    simp only [cel, h1, h2]
  have : vue a c κ = vue a c' κ := by
    unfold vue
    congr 1
    · funext d
      exact key _ (by have := hex_dir (κ + d); simp only [Hex] at *; omega)
    · funext d e
      exact key _ (hex_plus (hex_dir _) (hex_dir _))
  unfold act; rw [this]

theorem act_turn (g κ : ZMod 6) (a c : Node) : act rule (κ + g) (R g a) (R g c) = (act rule κ a c).map (g + ·) := by
  have : vue (R g a) (R g c) (κ + g) = vue a c κ := by
    simp only [vue, add_comm κ g, add_assoc, ← R_dir, ← R_add, cel_R]
  unfold act; rw [this]
  cases (rule (vue a c κ)).2 with
  | stay => rfl
  | expand d => simp only [out0, Option.map_some]; congr 1; ring

theorem act_half (κ : ZMod 6) (a : Node) :
    act rule (κ + 3) (-a) (10, 0) = (act rule κ a (10, 0)).map (3 + ·) := by
  rw [act_far (κ + 3) (-a) far_out (by decide : ¬ Hex 2 (-(10, 0) : Node)), ← R_three, ← R_three, act_turn]

/-- What a contracted particle decides if all living particles are contracted. -/
theorem wf_act {u : Fin 3 → Option Node} {i : Fin 3} {p : Node} (hu : Dj u) (h : u i = some p) (hp : Dp A p) :
    wf rule A K (cn u) i = tgt p (act rule (K i) (off u p (i + 1)) (off u p (i + 2))) := by
  have hS := cn_some h
  have e : ((full (cn u)).shape i) = ⟨p, none⟩ := by simp [full, hS]
  rw [wf_region (H := Un) hS fun x hx => ⟨fun _ => trivial, fun _ => by
    have := hp (x - p) (by simp only [Box, Hex] at *; omega)
    rwa [add_sub_cancel] at this⟩]
  have hc : ∀ x, Hex 2 x → ∀ o, rcell Un (cn u) p o (p + x) = cel (off u p (i + 1)) (off u p (i + 2)) x :=
    fun x hx o => by
      unfold rcell
      rw [ite_eq_right (not_not.2 (show Un _ from trivial))]; exact cn_cell hu h o hx
  have hv : rview Un (cn u) i ⟨K i, false⟩ = vue (off u p (i + 1)) (off u p (i + 2)) (K i) := by
    have g : ∀ d : ZMod 6, (⟨K i, false⟩ : LocalOrientation).toGlobal d = K i + d := fun _ => rfl
    unfold rview vue
    simp only [e, g, View.mk.injEq]
    refine ⟨funext fun d => hc _ ?_ _, funext fun d => funext fun e => ?_, rfl⟩
    · have := hex_dir (K i + d); simp only [Hex] at *; omega
    · rw [add_assoc]; exact hc _ (hex_plus (hex_dir _) (hex_dir _)) _
  unfold rdec
  rw [ite_eq_left rfl]
  show clip Un (aim p (K i) (rule (rview Un (cn u) i ⟨K i, false⟩)).2) = _
  rw [hv, aim_out]; rfl

/-- Equal shapes have equal heads. -/
theorem hd_eq {S T : Silbot.Shape} (h : some S = some T) : S.head = T.head := by rw [Option.some.inj h]
/-- Equal shapes have equal tails. -/
theorem tl_eq {S T : Silbot.Shape} (h : some S = some T) : S.tail = T.tail := by rw [Option.some.inj h]

/-! ## Two survivors -/

/-- `i` is at `p`, `j` at `q`, and the third particle is dead. -/
def two (i j : Fin 3) (p q : Node) : Fin 3 → Option Node := fun x => if x = i then some p else if x = j then some q else none

theorem cn_two (i j : Fin 3) (p q : Node) : cn (two i j p q) = pr i j (C p) (C q) := by
  funext x; unfold cn two Fresh.pr; split_ifs <;> rfl

theorem two_dj {i j : Fin 3} {p q : Node} (h : p ≠ q) : Dj (two i j p q) := by
  intro x y z hx hy
  unfold two at hx hy
  split_ifs at hx hy <;> simp_all

theorem wf_two {i j : Fin 3} (hij : i ≠ j) {p q : Node} (h : p ≠ q) (hp : Dp A p) :
    wf rule A K (pr i j (C p) (C q)) i = tgt p (act rule (K i) (q - p) (10, 0)) := by
  rw [← cn_two, wf_act (two_dj h) (by simp [two]) hp]
  obtain ⟨f1, f2, f3⟩ := fin_ne i
  rcases fin_two i j hij with rfl | rfl
  · simp [off, two, f1, f2, f3.symm]
  · rw [act_sym]; simp [off, two, f1, f2, f3]

theorem wf_two' {i j : Fin 3} (hij : i ≠ j) (hK : K j = K i + 3) {p q : Node} (h : p ≠ q) (hq : Dp A q) :
    wf rule A K (pr i j (C p) (C q)) j = tgt q ((act rule (K i) (q - p) (10, 0)).map (3 + ·)) := by
  rw [pr_comm hij, wf_two hij.symm h.symm hq, hK, ← act_half, neg_sub]

/-- What a particle reads at `x` if a fellow at `dirVec u` is expanded toward it. -/
def celX (κ u : ZMod 6) (x : Node) : Cell 1 :=
  if x = 0 then .self else if x = dirVec u then .expanded 0 (some (u + 3 - κ)) else .empty

/-- **The decision of a particle that a fellow pushes**: the fellow is at `dirVec u` and expanded toward the particle. -/
def psd (rule : View 1 → Option (Fin 1) × Silbot.Action) (κ u : ZMod 6) : Option (ZMod 6) :=
  out0 κ (rule ⟨fun d => celX κ u (dirVec (κ + d)), fun d e => celX κ u (dirVec (κ + d) + dirVec (κ + e)), none⟩).2

theorem dirTo_back (κ u : ZMod 6) (p : Node) : dirTo ⟨κ, false⟩ (p + dirVec u) p = some (u + 3 - κ) := by
  have h : ∀ u z : ZMod 6, dirVec u + dirVec z = 0 ↔ z = u + 3 := by decide
  have e : ∀ d, (p = p + dirVec u + dirVec ((⟨κ, false⟩ : LocalOrientation).toGlobal d)) ↔ d = u + 3 - κ := fun d => by
    show p = p + dirVec u + dirVec (κ + d) ↔ _
    rw [add_assoc, eq_comm, add_eq_left, h]
    exact ⟨fun h => by rw [← h]; ring, fun h => by rw [h]; ring⟩
  unfold dirTo
  simp only [e]
  generalize u + 3 - κ = z
  revert z; decide

theorem wf_pushed {i j : Fin 3} (hij : i ≠ j) {p : Node} {u : ZMod 6} (hp : Dp A p) :
    wf rule A K (pr i j (C p) (X (p + dirVec u) p)) i = tgt p (psd rule (K i) u) := by
  have hu : p + dirVec u ≠ p := fun e => dirVec_ne u (add_eq_left.1 e)
  generalize hf : pr i j (C p) (X (p + dirVec u) p) = f
  have hi : f i = some ⟨p, none⟩ := by rw [← hf]; exact pr_left _ _ _ _
  have hj : f j = some ⟨p + dirVec u, some p⟩ := by rw [← hf]; exact pr_right hij _ _
  have hl : ∀ l S, f l = some S → l = i ∧ S.head = p ∨ l = j ∧ S.head = p + dirVec u := fun l S h => by
    rw [← hf] at h
    unfold Fresh.pr at h
    split_ifs at h with h1 h2
    · cases h; exact Or.inl ⟨h1, rfl⟩
    · cases h; exact Or.inr ⟨h2, rfl⟩
  have inj : OneColourFixedOpp.Inj f := fun x y S T hx hy e => by
    rcases hl x S hx with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hl y T hy with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · rw [a1, b1]
    · exact absurd (b2.symm.trans (e.symm.trans a2)) hu
    · exact absurd (a2.symm.trans (e.trans b2)) hu
    · rw [a1, b1]
  have e : ((full f).shape i) = ⟨p, none⟩ := by simp [full, hi]
  rw [wf_region (H := Un) hi fun x hx => ⟨fun _ => trivial, fun _ => by
    have := hp (x - p) (by simp only [Box, Hex] at *; omega)
    rwa [add_sub_cancel] at this⟩]
  have hc : ∀ x, rcell Un f p ⟨K i, false⟩ (p + x) = celX (K i) u x := fun x => by
    unfold rcell pcell celX
    rw [ite_eq_right (not_not.2 (show Un _ from trivial))]
    by_cases h0 : x = 0
    · subst h0; simp
    rw [ite_eq_right h0, ite_eq_right fun e => h0 (add_eq_left.1 e)]
    by_cases h1 : x = dirVec u
    · subst h1
      have a : (full f).at (p + dirVec u) = some j := OneColourFixedOpp.at_some inj hj
      have t : ((full f).shape j).tail = some p := by simp [full, hj]
      rw [a]; dsimp only; rw [t]; dsimp only
      rw [ite_eq_left (Or.inl rfl), ite_eq_left rfl, dirTo_back]
    · rw [OneColourFixedOpp.at_none fun l S h e => ?_, ite_eq_right h1]
      rcases hl l S h with ⟨-, a2⟩ | ⟨-, a2⟩
      · exact h0 (add_eq_left.1 (e.symm.trans a2))
      · exact h1 (add_left_cancel (e.symm.trans a2))
  unfold rdec
  rw [ite_eq_left rfl]
  show clip Un (aim p (K i) (rule (rview Un f i ⟨K i, false⟩)).2) = _
  have hv : rview Un f i ⟨K i, false⟩ =
      ⟨fun d => celX (K i) u (dirVec (K i + d)), fun d e => celX (K i) u (dirVec (K i + d) + dirVec (K i + e)), none⟩ := by
    have g : ∀ d : ZMod 6, (⟨K i, false⟩ : LocalOrientation).toGlobal d = K i + d := fun _ => rfl
    unfold rview
    simp only [e, g, add_assoc, hc, Option.bind_none]
  rw [hv, aim_out]; rfl

/-! ## Moves -/

/-- **Two particles move at the same time**, for any rotations. -/
theorem two_moves {j : Fin 3} {q : Node} {e : ZMod 6} (hij : i ≠ j) (hu : Dj u) (h : u i = some p) (h' : u j = some q)
    (hb : p ≠ b) (hb' : q ≠ b) 
    (hd : wf rule A K (cn u) i = .toward (p + dirVec d)) (he : wf rule A K (cn u) j = .toward (q + dirVec e))
    (hx : ∀ l, u l ≠ some (p + dirVec d)) (hy : ∀ l, u l ≠ some (q + dirVec e)) (hxy : p + dirVec d ≠ q + dirVec e) :
    rn rule A K b (cn u) [.two i j hij, .two i j hij] =
      cn (Function.update (Function.update u i (if p + dirVec d = b then none else some (p + dirVec d))) j
        (if q + dirVec e = b then none else some (q + dirVec e))) := by
  generalize hX : p + dirVec d = x at *
  generalize hY : q + dirVec e = y at *
  have hpq : p ≠ q := fun e => hij (hu i j p h (by rw [h', e]))
  let f : Conf := Function.update (Function.update (cn u) i (some ⟨p, some x⟩)) j (some ⟨q, some y⟩)
  have s1 : ap rule A K b (cn u) (.two i j hij) = f := by
    simp only [ap]
    rw [hd, he, ← hX, OneColourBent.push_out h hb, hX]
    have hS : xn u i p x j = some ⟨q, none⟩ := by
      unfold xn; rw [Function.update_of_ne hij.symm]; exact cn_some h'
    have hE : ¬ Edg (xn u i p x) q y := by
      rintro ⟨l, hl⟩
      by_cases hli : l = i
      · subst hli
        unfold xn at hl
        rw [Function.update_self] at hl
        rcases hl with hl | hl <;> cases hl
        · exact hpq rfl
        · exact hy l h
      · unfold xn at hl
        rw [Function.update_of_ne hli] at hl
        rcases hl with hl | hl <;> · have := (cn_inv hl).2; cases this
    unfold push
    rw [hS]
    have : mv (xn u i p x) ⟨q, none⟩ (.toward y) = ⟨q, some y⟩ := by
      unfold mv; exact ite_eq_left ⟨⟨e, hY.symm⟩, hE⟩
    dsimp only
    rw [this, ite_eq_right hb']; rfl
  have fi : f i = some ⟨p, some x⟩ := by simp only [f]; rw [Function.update_of_ne hij, Function.update_self]
  have fj : f j = some ⟨q, some y⟩ := Function.update_self _ _ _
  have fl : ∀ l, l ≠ i → l ≠ j → f l = cn u l := fun l h1 h2 => by
    simp only [f]; rw [Function.update_of_ne h2, Function.update_of_ne h1]
  have wi : wf rule A K f i = .stay := by unfold wf; rw [fi]; rfl
  have wj : wf rule A K f j = .stay := by unfold wf; rw [fj]; rfl
  have free : ∀ l z, l ≠ i → l ≠ j → (∀ l, u l ≠ some z) → (f l).map (·.head) ≠ some z := fun l z h1 h2 hz hl => by
    rw [fl l h1 h2] at hl
    unfold cn at hl
    cases hq : u l with
    | none => rw [hq] at hl; cases hl
    | some r => rw [hq] at hl; exact hz l (by rw [hq]; exact hl)
  show ap rule A K b (ap rule A K b (cn u) (.two i j hij)) (.two i j hij) = _
  rw [s1]
  simp only [ap]
  rw [wi, wj]
  have o1 : ¬ Occ f x := by
    rintro ⟨l, hl⟩
    by_cases h1 : l = i
    · subst h1; rw [fi] at hl; exact hx l (by rw [h]; exact hl)
    by_cases h2 : l = j
    · subst h2; rw [fj] at hl; exact hx l (by rw [h']; exact hl)
    · exact free l x h1 h2 hx hl
  let f' : Conf := Function.update f i (if x = b then none else some ⟨x, none⟩)
  have p1 : push b f i .stay = f' := by
    unfold push; rw [fi]
    have : mv f ⟨p, some x⟩ .stay = ⟨x, none⟩ := by unfold mv; exact ite_eq_right o1
    dsimp only; rw [this]
  have fj' : f' j = some ⟨q, some y⟩ := by simp only [f']; rw [Function.update_of_ne hij.symm, fj]
  have o2 : ¬ Occ f' y := by
    rintro ⟨l, hl⟩
    by_cases h1 : l = i
    · subst h1
      simp only [f', Function.update_self] at hl
      split_ifs at hl
      · cases hl
      · exact hxy (Option.some.inj hl)
    by_cases h2 : l = j
    · subst h2; rw [fj'] at hl; exact hy l (by rw [h']; exact hl)
    · simp only [f'] at hl
      rw [Function.update_of_ne h1] at hl
      exact free l y h1 h2 hy hl
  have p2 : push b f' j .stay = Function.update f' j (if y = b then none else some ⟨y, none⟩) := by
    unfold push; rw [fj']
    have : mv f' ⟨q, some y⟩ .stay = ⟨y, none⟩ := by unfold mv; exact ite_eq_right o2
    dsimp only; rw [this]
  rw [p1, p2]
  funext l
  by_cases h2 : l = j
  · subst h2; unfold cn; rw [Function.update_self, Function.update_self]; split_ifs <;> rfl
  by_cases h1 : l = i
  · subst h1; unfold cn; simp only [f']
    rw [Function.update_of_ne h2, Function.update_of_ne h2, Function.update_self, Function.update_self]
    split_ifs <;> rfl
  · unfold cn; simp only [f']
    rw [Function.update_of_ne h2, Function.update_of_ne h2, Function.update_of_ne h1, Function.update_of_ne h1,
      fl l h1 h2]; rfl

/-- Both survivors look, both expand, both contract. -/
theorem pair_moves {i j : Fin 3} (hij : i ≠ j) {p q : Node} {d e : ZMod 6} (hpq : p ≠ q) (hb : p ≠ b) (hb' : q ≠ b)
    (hd : wf rule A K (pr i j (C p) (C q)) i = .toward (p + dirVec d))
    (he : wf rule A K (pr i j (C p) (C q)) j = .toward (q + dirVec e))
    (h1 : p + dirVec d ≠ q) (h2 : q + dirVec e ≠ p) (h3 : p + dirVec d ≠ q + dirVec e)
    (h4 : p + dirVec d ≠ b) (h5 : q + dirVec e ≠ b) :
    rn rule A K b (pr i j (C p) (C q)) [.two i j hij, .two i j hij] =
      pr i j (C (p + dirVec d)) (C (q + dirVec e)) := by
  have n1 : p ≠ p + dirVec d := fun e => dirVec_ne d (add_eq_left.1 e.symm)
  have n2 : q ≠ q + dirVec e := fun h => dirVec_ne e (add_eq_left.1 h.symm)
  rw [← cn_two] at hd he ⊢
  rw [two_moves hij (two_dj hpq) (by simp [two]) (by simp [two, hij.symm]) hb hb' hd he ?_ ?_ h3, ite_eq_right h4,
    ite_eq_right h5, ← cn_two]
  · congr 1
    funext x
    by_cases hj : x = j
    · subst hj; rw [Function.update_self]; simp [two, hij.symm]
    · rw [Function.update_of_ne hj]
      by_cases hi : x = i
      · subst hi; rw [Function.update_self]; simp [two]
      · rw [Function.update_of_ne hi]; simp [two, hi, hj]
  · intro l h
    unfold two at h
    split_ifs at h
    · exact n1 (Option.some.inj h)
    · exact h1 (Option.some.inj h).symm
  · intro l h
    unfold two at h
    split_ifs at h
    · exact h2 (Option.some.inj h).symm
    · exact n2 (Option.some.inj h)

/-- The first half of it changes the configuration. -/
theorem pair_changes {i j : Fin 3} (hij : i ≠ j) {p : Node} {T : Option Silbot.Shape} {d : ZMod 6}
    (hT : T ≠ some ⟨p + dirVec d, some p⟩) (hb : p ≠ b)
    (hd : wf rule A K (pr i j (C p) T) i = .toward (p + dirVec d))
    (hT' : ∀ S, T = some S → S.tail = none) :
    ap rule A K b (pr i j (C p) T) (.two i j hij) ≠ pr i j (C p) T := by
  intro hc
  have h0 := congrFun hc i
  simp only [ap] at h0
  rw [hd, Fresh.push_out hij hb d hT (fun e => by have := hT' _ e; cases this)] at h0
  have : ∀ g : Conf, push b g j (wf rule A K (pr i j (C p) T) j) i = g i := fun g => by
    unfold push
    cases g j with
    | none => rfl
    | some S => exact Function.update_of_ne hij _ _
  rw [this, pr_left, pr_left] at h0
  cases h0

theorem third {i j : Fin 3} {S T : Option Silbot.Shape} {l : Fin 3} (h1 : l ≠ i) (h2 : l ≠ j) :
    ap rule A K b (pr i j S T) (.one l) = pr i j S T := ap_dead (by simp [Fresh.pr, h1, h2])

/-- If both survivors stay, the black hole is within two hops of both. -/
theorem Ends.stay {i j : Fin 3} (hij : i ≠ j) {p q : Node} (h : Ends rule A K b (pr i j (C p) (C q))) (hb : p ≠ b)
    (hb' : q ≠ b) (h1 : wf rule A K (pr i j (C p) (C q)) i = .stay) (h2 : wf rule A K (pr i j (C p) (C q)) j = .stay) :
    Hex 2 (b - p) ∧ Hex 2 (b - q) := by
  have g := h.rest fun l => by
    by_cases e1 : l = i
    · subst e1; simp only [ap]; rw [h1]; exact Fresh.push_stay hb
    by_cases e2 : l = j
    · subst e2; simp only [ap]; rw [h2, pr_comm hij]; exact Fresh.push_stay hb'
    · exact third e1 e2
  exact ⟨hex_of_inN2 (g i _ (pr_left _ _ _ _)), hex_of_inN2 (g j _ (pr_right hij _ _))⟩

end Engine

/-! ## A lone particle stays: the two survivors never come to rest -/

/-- The area of all instances here: the hexagon with 41 nodes on each side. -/
def big : Area := hexa 0 0 20

theorem big_has {v : Node} (h : Hex 30 v) : big.Has v := by
  simp only [Hex, Area.Has, big, hexa] at *; omega

theorem big_dp {v : Node} (h : Hex 12 v) : Dp big v := fun y hy =>
  big_has (by simp only [Hex, Prod.fst_add, Prod.snd_add] at *; omega)

/-- The black hole `b` is far from the middle of `p` and `q`: no two nodes with the same middle are both within two hops
of `b`. -/
def Off (b p q : Node) : Prop := ¬ Hex 4 (b - p + (b - q))

instance (b p q : Node) : Decidable (Off b p q) := by unfold Off; infer_instance

theorem Off.not {b p q x y : Node} (h : Off b p q) (e : x + y = p + q) : ¬ (Hex 2 (b - x) ∧ Hex 2 (b - y)) := by
  rintro ⟨h1, h2⟩
  apply h
  have : b - p + (b - q) = b - x + (b - y) := by
    rw [show b - p + (b - q) = b + b - (p + q) by abel, ← e]; abel
  rw [this]; exact hex_plus h1 h2

section Stays
variable {rule : View 1 → Option (Fin 1) × Silbot.Action}

/-- **What the first death gives**: for all rotations `κ` and all directions `u` there is a configuration with two survivors
next to each other, which have not looked yet, in direction `u`, with opposite rotations, and the black hole is far from their
middle. If the rule solves all admitted instances, the runs from there end. -/
def Pairs (rule : View 1 → Option (Fin 1) × Silbot.Action) : Prop :=
  ∀ κ u : ZMod 6, ∃ (K : Fin 3 → ZMod 6) (p b : Node), K 1 = κ ∧ K 2 = κ + 3 ∧ Hex 2 p ∧ Hex 1 b ∧
    Off b p (p + dirVec u) ∧ Ends rule big K b (pr 1 2 (C p) (C (p + dirVec u)))

variable (hP : Pairs rule) (hl : ∀ κ, act rule κ (10, 0) (10, 0) = none)

theorem off_ne {b p : Node} {u : ZMod 6} (h : Off b p (p + dirVec u)) :
    ¬ Hex 1 (b - p) ∧ ¬ Hex 1 (b - (p + dirVec u)) := by
  have := hex_dir u
  unfold Off at h
  simp only [Hex, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at *
  constructor <;> omega

theorem ne_hex {b p : Node} (h : ¬ Hex 1 (b - p)) : p ≠ b := fun e => h (by rw [e, sub_self]; decide)

include hP in
/-- (1) A particle that sees one contracted fellow next to it does not stay. -/
theorem moves (κ u : ZMod 6) : act rule κ (dirVec u) (10, 0) ≠ none := by
  intro h
  obtain ⟨K, p, b, k1, k2, hp, -, ho, hs⟩ := hP κ u
  have hq : Hex 3 (p + dirVec u) := hex_plus hp (hex_dir u)
  have hpq : p ≠ p + dirVec u := fun e => dirVec_ne u (add_eq_left.1 e.symm)
  obtain ⟨n1, n2⟩ := off_ne ho
  have e1 := wf_two (rule := rule) (A := big) (K := K) (i := 1) (j := 2) (by decide) hpq
    (big_dp (by simp only [Hex] at *; omega))
  have e2 := wf_two' (rule := rule) (A := big) (K := K) (i := 1) (j := 2) (by decide) (by rw [k1, k2]) hpq
    (big_dp (by simp only [Hex] at *; omega))
  rw [add_sub_cancel_left, k1, h] at e1 e2
  exact ho.not rfl (hs.stay (by decide) (ne_hex n1) (ne_hex n2) e1 e2)

/-- Small facts about directions. -/
theorem dirs1 : ∀ u d : ZMod 6, d ≠ u → dirVec d ≠ dirVec u ∧ dirVec u + dirVec (3 + d) ≠ 0 ∧
    dirVec d ≠ dirVec u + dirVec (3 + d) ∧ dirVec u + dirVec (3 + d) - dirVec d = dirVec u - dirVec d - dirVec d := by
  decide

theorem dirs2 : ∀ u d e : ZMod 6, d ≠ u → Hex 2 (dirVec u - dirVec d - dirVec d) →
    dirVec u - dirVec d - dirVec d ≠ 0 ∧ dirVec e ≠ dirVec u - dirVec d - dirVec d ∧
    dirVec u - dirVec d - dirVec d + dirVec (3 + e) ≠ 0 ∧
    dirVec e ≠ dirVec u - dirVec d - dirVec d + dirVec (3 + e) ∧
    (dirVec d + dirVec e = dirVec u ∨ dirVec d + dirVec e = 0 ∨
      ¬ Hex 2 (dirVec u - dirVec d - dirVec d - dirVec e - dirVec e)) := by decide +kernel

theorem opp_dir : ∀ d : ZMod 6, dirVec (3 + d) = -dirVec d := by decide

include hl in
theorem act_out {κ : ZMod 6} {v : Node} (h : ¬ Hex 2 v) : act rule κ v (10, 0) = none := by
  rw [act_sym, act_far κ (10, 0) h far_out]; exact hl κ

/-- The two moves of a slide, from any place: `i` is at `p`, `j` at `p + dirVec u`. -/
theorem slide {K : Fin 3 → ZMod 6} {b p : Node} {i j : Fin 3} (hij : i ≠ j) (hK : K j = K i + 3) {u d : ZMod 6}
    (hp : Hex 8 p) (hd : act rule (K i) (dirVec u) (10, 0) = some d) (hdu : d ≠ u) (h1 : p ≠ b) (h2 : p + dirVec u ≠ b)
    (h3 : p + dirVec d ≠ b) (h4 : p + dirVec u - dirVec d ≠ b) :
    rn rule big K b (pr i j (C p) (C (p + dirVec u))) [.two i j hij, .two i j hij] =
        pr i j (C (p + dirVec d)) (C (p + dirVec u - dirVec d)) ∧
      ap rule big K b (pr i j (C p) (C (p + dirVec u))) (.two i j hij) ≠ pr i j (C p) (C (p + dirVec u)) := by
  obtain ⟨a1, a2, a3, -⟩ := dirs1 u d hdu
  have hq : Hex 9 (p + dirVec u) := hex_plus hp (hex_dir u)
  have hpq : p ≠ p + dirVec u := fun e => dirVec_ne u (add_eq_left.1 e.symm)
  have e1 := wf_two (rule := rule) (A := big) (K := K) hij hpq (big_dp (by simp only [Hex] at *; omega))
  have e2 := wf_two' (rule := rule) (A := big) (K := K) hij hK hpq (big_dp (by simp only [Hex] at *; omega))
  rw [add_sub_cancel_left, hd] at e1 e2
  have e3 : p + dirVec u + dirVec (3 + d) = p + dirVec u - dirVec d := by rw [opp_dir]; abel
  refine ⟨?_, pair_changes hij (fun e => ?_) h1 e1 fun S e => ?_⟩
  · rw [pair_moves hij hpq h1 h2 e1 e2 ?_ ?_ ?_ h3 (by rw [e3]; exact h4), e3]
    · exact fun e => a1 (add_left_cancel e)
    · rw [add_assoc]; exact fun e => a2 (add_eq_left.1 e)
    · rw [add_assoc]; exact fun e => a3 (add_left_cancel e)
  · exact a1 (add_left_cancel (hd_eq e)).symm
  · rw [← Option.some.inj e]

/-- The second half of a slide. -/
theorem slide2 {K : Fin 3 → ZMod 6} {b x : Node} {i j : Fin 3} (hij : i ≠ j) (hK : K j = K i + 3) {u d e : ZMod 6}
    (hx : Hex 9 x) (hdu : d ≠ u) (hv : Hex 2 (dirVec u - dirVec d - dirVec d))
    (he : act rule (K i) (dirVec u - dirVec d - dirVec d) (10, 0) = some e)
    (h1 : x ≠ b) (h2 : x + (dirVec u - dirVec d - dirVec d) ≠ b)
    (h3 : x + dirVec e ≠ b) (h4 : x + (dirVec u - dirVec d - dirVec d) - dirVec e ≠ b) :
    rn rule big K b (pr i j (C x) (C (x + (dirVec u - dirVec d - dirVec d)))) [.two i j hij, .two i j hij] =
        pr i j (C (x + dirVec e)) (C (x + (dirVec u - dirVec d - dirVec d) - dirVec e)) := by
  obtain ⟨a0, a1, a2, a3, -⟩ := dirs2 u d e hdu hv
  generalize dirVec u - dirVec d - dirVec d = v at *
  have hq : Hex 11 (x + v) := hex_plus hx hv
  have hpq : x ≠ x + v := fun e => a0 (add_eq_left.1 e.symm)
  have e1 := wf_two (rule := rule) (A := big) (K := K) hij hpq (big_dp (by simp only [Hex] at *; omega))
  have e2 := wf_two' (rule := rule) (A := big) (K := K) hij hK hpq (big_dp (by simp only [Hex] at *; omega))
  rw [add_sub_cancel_left, he] at e1 e2
  have e3 : x + v + dirVec (3 + e) = x + v - dirVec e := by rw [opp_dir]; abel
  rw [pair_moves hij hpq h1 h2 e1 e2 ?_ ?_ ?_ h3 (by rw [e3]; exact h4), e3]
  · exact fun e => a1 (add_left_cancel e)
  · rw [add_assoc]; exact fun e => a2 (add_eq_left.1 e)
  · rw [add_assoc]; exact fun e => a3 (add_left_cancel e)

include hP hl in
/-- (2) If it does not push its fellow, then the two change places in two moves. -/
theorem swaps {κ u d : ZMod 6} (hd : act rule κ (dirVec u) (10, 0) = some d) (hdu : d ≠ u) :
    ∃ e, Hex 2 (dirVec u - dirVec d - dirVec d) ∧ act rule κ (dirVec u - dirVec d - dirVec d) (10, 0) = some e ∧
      dirVec d + dirVec e = dirVec u := by
  obtain ⟨K, p, b, k1, k2, hp, hb, ho, hs⟩ := hP κ u
  have hij : (1 : Fin 3) ≠ 2 := by decide
  have hK : K 2 = K 1 + 3 := by rw [k1, k2]
  obtain ⟨n1, n2⟩ := off_ne ho
  have du := hex_dir u
  have dd := hex_dir d
  have ho' : ¬ Hex 4 (b - p + (b - (p + dirVec u))) := ho
  obtain ⟨a1, a2, a3, -⟩ := dirs1 u d hdu
  have hv3 : Hex 3 (dirVec u - dirVec d - dirVec d) := by
    simp only [Hex, Prod.fst_sub, Prod.snd_sub] at *; omega
  have ex : p + dirVec u - dirVec d = p + dirVec d + (dirVec u - dirVec d - dirVec d) := by abel
  have b3 : p + dirVec d ≠ b := by
    rintro rfl; apply ho'
    simp only [Hex, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at *; omega
  have b4 : p + dirVec u - dirVec d ≠ b := by
    rintro rfl; apply ho'
    simp only [Hex, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at *; omega
  obtain ⟨s1, s2⟩ := slide hij hK (by simp only [Hex] at *; omega) (by rw [k1]; exact hd) hdu (ne_hex n1) (ne_hex n2) b3 b4
  have hs1 := hs.list [.two 1 2 hij, .two 1 2 hij]
  rw [s1, ex] at hs1
  rw [ex] at s1 b4
  have hx : Hex 3 (p + dirVec d) := hex_plus hp dd
  have v0 : dirVec u - dirVec d - dirVec d ≠ 0 := by
    have : ∀ u d : ZMod 6, d ≠ u → dirVec u - dirVec d - dirVec d ≠ 0 := by decide
    exact this u d hdu
  have hpq : p + dirVec d ≠ p + dirVec d + (dirVec u - dirVec d - dirVec d) := fun e => v0 (add_eq_left.1 e.symm)
  have w1 := wf_two (rule := rule) (A := big) (K := K) hij hpq (big_dp (by simp only [Hex] at *; omega))
  have w2 := wf_two' (rule := rule) (A := big) (K := K) hij hK hpq
    (big_dp (by have := hex_plus hx hv3; simp only [Hex] at *; omega))
  rw [add_sub_cancel_left, k1] at w1 w2
  cases he : act rule κ (dirVec u - dirVec d - dirVec d) (10, 0) with
  | none =>
    rw [he] at w1 w2
    exact absurd (hs1.stay hij b3 b4 w1 w2) (ho.not (by abel))
  | some e =>
    have hv : Hex 2 (dirVec u - dirVec d - dirVec d) := by
      by_contra hc; rw [act_out hl hc] at he; cases he
    obtain ⟨-, c1, c2, c3, c4⟩ := dirs2 u d e hdu hv
    have de := hex_dir e
    have b5 : p + dirVec d + dirVec e ≠ b := by
      rintro rfl; apply ho'
      simp only [Hex, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at *; omega
    have b6 : p + dirVec d + (dirVec u - dirVec d - dirVec d) - dirVec e ≠ b := by
      rintro rfl; apply ho'
      simp only [Hex, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at *; omega
    have s3 := slide2 hij hK (by simp only [Hex] at *; omega) hdu hv (by rw [k1]; exact he) b3 b4 b5 b6
    refine ⟨e, hv, rfl, ?_⟩
    rcases c4 with c4 | c4 | c4
    · exact c4
    · -- back to the same places: a cycle
      exfalso
      have e1 : p + dirVec d + dirVec e = p := by rw [add_assoc, c4, add_zero]
      have e2 : p + dirVec d + (dirVec u - dirVec d - dirVec d) - dirVec e = p + dirVec u := by
        rw [show p + dirVec d + (dirVec u - dirVec d - dirVec d) - dirVec e =
          p + dirVec u - (dirVec d + dirVec e) by abel, c4, sub_zero]
      rw [e1, e2] at s3
      refine hs.no_trap (fun f => f = pr 1 2 (C p) (C (p + dirVec u))) ?_ rfl
      rintro f rfl
      refine ⟨[.two 1 2 hij], [.two 1 2 hij, .two 1 2 hij, .two 1 2 hij], ?_, fun l hl => ?_, Or.inr s2⟩
      · show rn rule big K b _ ([.two 1 2 hij, .two 1 2 hij] ++ [.two 1 2 hij, .two 1 2 hij]) = _
        rw [rn_append, s1, s3]
      · refine ⟨.two 1 2 hij, by simp, ?_⟩
        by_contra hc
        simp only [Mac.Has, not_or] at hc
        exact hl (by simp [Fresh.pr, hc.1, hc.2])
    · -- out of sight
      exfalso
      have hs2 := hs1.list [.two 1 2 hij, .two 1 2 hij]
      rw [s3] at hs2
      have g : p + dirVec d + (dirVec u - dirVec d - dirVec d) - dirVec e - (p + dirVec d + dirVec e) =
          dirVec u - dirVec d - dirVec d - dirVec e - dirVec e := by abel
      have hpq' : p + dirVec d + dirVec e ≠ p + dirVec d + (dirVec u - dirVec d - dirVec d) - dirVec e := fun h => by
        rw [← h, sub_self] at g; rw [← g] at c4; exact c4 (by decide)
      have w3 := wf_two (rule := rule) (A := big) (K := K) hij hpq'
        (big_dp (by simp only [Hex, Prod.fst_add, Prod.snd_add] at *; omega))
      have w4 := wf_two' (rule := rule) (A := big) (K := K) hij hK hpq'
        (big_dp (by simp only [Hex, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at *; omega))
      rw [g, act_out hl c4] at w3 w4
      exact ho.not (by abel) (hs2.stay hij b5 b6 w3 w4)

/-- The push: `j` at `p + dirVec u` expands toward `p`. -/
theorem push_step {K : Fin 3 → ZMod 6} {b p : Node} {i j : Fin 3} (hij : i ≠ j) (hK : K j = K i + 3) {u : ZMod 6}
    (hp : Hex 8 p) (hd : act rule (K i) (dirVec u) (10, 0) = some u) (h2 : p + dirVec u ≠ b) :
    ap rule big K b (pr i j (C p) (C (p + dirVec u))) (.one j) = pr i j (C p) (X (p + dirVec u) p) := by
  have hpq : p ≠ p + dirVec u := fun e => dirVec_ne u (add_eq_left.1 e.symm)
  have e2 := wf_two' (rule := rule) (A := big) (K := K) hij hK hpq
    (big_dp (by have := hex_plus hp (hex_dir u); simp only [Hex] at *; omega))
  rw [add_sub_cancel_left, hd] at e2
  have e3 : p + dirVec u + dirVec (3 + u) = p := by rw [opp_dir]; abel
  simp only [ap]
  rw [e2, pr_comm hij]
  show push b _ j (.toward (p + dirVec u + dirVec (3 + u))) = _
  rw [Fresh.push_out hij.symm h2 _ (fun e => by cases tl_eq e) (fun e => by cases tl_eq e), e3, pr_comm hij.symm]

include hP in
/-- (3) If a particle pushes its fellow, then the fellow goes elsewhere. -/
theorem leaves {κ u : ZMod 6} (hd : act rule κ (dirVec u) (10, 0) = some u) : ∃ d, psd rule κ u = some d ∧ d ≠ u := by
  obtain ⟨K, p, b, k1, k2, hp, hb, ho, hs⟩ := hP κ u
  have hij : (1 : Fin 3) ≠ 2 := by decide
  have hK : K 2 = K 1 + 3 := by rw [k1, k2]
  obtain ⟨n1, n2⟩ := off_ne ho
  have s1 := push_step (b := b) hij hK (by simp only [Hex] at *; omega) (by rw [k1]; exact hd) (ne_hex n2)
  have hs1 := hs.cons (.one 2)
  rw [s1] at hs1
  have w := wf_pushed (rule := rule) (A := big) (K := K) hij (p := p) (u := u) (big_dp (by simp only [Hex] at *; omega))
  rw [k1] at w
  by_contra hn
  push Not at hn
  have hi : ap rule big K b (pr 1 2 (C p) (X (p + dirVec u) p)) (.one 1) = pr 1 2 (C p) (X (p + dirVec u) p) := by
    simp only [ap]
    rw [w]
    cases h : psd rule κ u with
    | none => exact Fresh.push_stay (ne_hex n1)
    | some d => rw [hn d h]; exact Fresh.push_taken hij (ne_hex n1) _
  have g := hs1.rest fun l => by
    by_cases e1 : l = 1
    · subst e1; exact hi
    by_cases e2 : l = 2
    · subst e2; simp only [ap]; rw [pr_comm hij]; exact Fresh.push_block hij.symm (ne_hex n2) rfl _
    · exact third e1 e2
  exact ho.not rfl ⟨hex_of_inN2 (g 1 _ (pr_left _ _ _ _)), hex_of_inN2 (g 2 _ (pr_right hij _ _))⟩

include hP hl in
/-- **If a lone particle stays, the two survivors never come to rest.** One of them is always at the node `z`: a push makes
the particle at `z` go to a neighbour of `z`, and the other one enters `z`; or the two change places. -/
theorem stays_false : False := by
  obtain ⟨K, z, b, k1, k2, hz, hb, ho, hs⟩ := hP 0 0
  obtain ⟨nz, -⟩ := off_ne ho
  have zb := ne_hex nz
  have nb : ∀ d, z + dirVec d ≠ b := fun d e => nz (by rw [← e, add_sub_cancel_left]; exact hex_dir d)
  refine hs.no_trap (fun f => ∃ i j : Fin 3, i ≠ j ∧ K j = K i + 3 ∧ ∃ u, f = pr i j (C z) (C (z + dirVec u))) ?_
    ⟨1, 2, by decide, by rw [k1, k2], 0, rfl⟩
  rintro f ⟨i, j, hij, hK, u, rfl⟩
  have hK' : K i = K j + 3 := by rw [hK, add_assoc, show (3 : ZMod 6) + 3 = 0 by decide, add_zero]
  have hz8 : Hex 8 z := by simp only [Hex] at *; omega
  have turn : ∀ l : List Mac, (∃ m ∈ l, Mac.Has m i) → (∃ m ∈ l, Mac.Has m j) →
      ∀ x, pr i j (C z) (C (z + dirVec u)) x ≠ none → ∃ m ∈ l, Mac.Has m x := fun l h1 h2 x hx => by
    by_cases e1 : x = i
    · rw [e1]; exact h1
    by_cases e2 : x = j
    · rw [e2]; exact h2
    · exact absurd (by simp [Fresh.pr, e1, e2]) hx
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (moves hP (K i) u)
  by_cases hdu : d = u
  · subst hdu
    obtain ⟨x, hx, hxu⟩ := leaves hP hd
    have s1 := push_step (b := b) hij hK hz8 hd (nb d)
    have w := wf_pushed (rule := rule) (A := big) (K := K) hij (p := z) (u := d) (big_dp (by simp only [Hex] at *; omega))
    rw [hx] at w
    have dne : dirVec x ≠ dirVec d := fun e => hxu (OneColourSchedules.dir_inj _ _ e)
    refine ⟨[.one j], [.one i, .one i, .one j], ⟨j, i, hij.symm, hK', x, ?_⟩,
      turn _ ⟨.one i, by simp, rfl⟩ ⟨.one j, by simp, rfl⟩, Or.inr ?_⟩
    · show ap rule big K b (ap rule big K b (ap rule big K b (ap rule big K b _ (.one j)) (.one i)) (.one i)) (.one j) = _
      rw [s1]
      have s2 : ap rule big K b (pr i j (C z) (X (z + dirVec d) z)) (.one i) =
          pr i j (X z (z + dirVec x)) (X (z + dirVec d) z) := by
        simp only [ap]; rw [w]
        refine Fresh.push_out hij zb x (fun e => ?_) (fun e => ?_)
        · exact dne (add_left_cancel (hd_eq e)).symm
        · exact dirVec_ne d (add_eq_left.1 (hd_eq e))
      rw [s2]
      have s3 : ap rule big K b (pr i j (X z (z + dirVec x)) (X (z + dirVec d) z)) (.one i) =
          pr i j (C (z + dirVec x)) (X (z + dirVec d) z) := by
        simp only [ap]
        rw [Fresh.push_in hij (fun e => dirVec_ne x (add_eq_left.1 e.symm)) (fun e => ?_), ite_eq_right (nb x)]
        simp only [Option.map_some, Option.some.injEq] at e
        exact dne (add_left_cancel e).symm
      rw [s3, pr_comm hij]
      simp only [ap]
      rw [Fresh.push_in hij.symm (fun e => dirVec_ne d (add_eq_left.1 e)) (fun e => ?_), ite_eq_right zb]
      simp only [Option.map_some, Option.some.injEq] at e
      exact dirVec_ne x (add_eq_left.1 e)
    · show ap rule big K b _ (.one j) ≠ _
      rw [s1]
      intro e
      have := congrFun e j
      rw [pr_right hij, pr_right hij] at this
      cases this
  · obtain ⟨e, hv, he, hde⟩ := swaps hP hl hd hdu
    have e4 : z + dirVec u - dirVec d = z + dirVec e := by rw [← hde]; abel
    have ex : z + dirVec u - dirVec d = z + dirVec d + (dirVec u - dirVec d - dirVec d) := by abel
    obtain ⟨s1, s2⟩ := slide hij hK hz8 hd hdu zb (nb u) (nb d) (by rw [e4]; exact nb e)
    have e5 : z + dirVec d + dirVec e = z + dirVec u := by rw [add_assoc, hde]
    have e6 : z + dirVec d + (dirVec u - dirVec d - dirVec d) - dirVec e = z := by rw [← hde]; abel
    have s3 := slide2 hij hK (hex_plus hz8 (hex_dir d)) hdu hv he (nb d) (by rw [← ex, e4]; exact nb e)
      (by rw [e5]; exact nb u) (by rw [e6]; exact zb)
    rw [e5, e6] at s3
    refine ⟨[.two i j hij], [.two i j hij, .two i j hij, .two i j hij], ⟨j, i, hij.symm, hK', u, ?_⟩,
      turn _ ⟨.two i j hij, by simp, Or.inl rfl⟩ ⟨.two i j hij, by simp, Or.inr rfl⟩, Or.inr s2⟩
    show rn rule big K b _ ([.two i j hij, .two i j hij] ++ [.two i j hij, .two i j hij]) = _
    rw [rn_append, s1, ex, s3, pr_comm hij]

end Stays

/-! ## A lone particle walks: two worlds -/

section Walks
variable {rule : View 1 → Option (Fin 1) × Silbot.Action} {A : Area} {K : Fin 3 → ZMod 6} {b : Node}

theorem push_none {f : Conf} {x y : Fin 3} {a : Silbot.Decision} (h : f y = none) : push b f x a y = none := by
  unfold push
  cases hx : f x with
  | none => exact h
  | some S =>
    have : y ≠ x := fun e => by rw [e, hx] at h; cases h
    exact (Function.update_of_ne this _ _).trans h

/-- No particle is expanded toward its own node. -/
def Sound (f : Conf) : Prop := ∀ i S, f i = some S → S.tail ≠ some S.head

theorem sound_push {f : Conf} (hf : Sound f) (x : Fin 3) (a : Silbot.Decision) : Sound (push b f x a) := by
  intro i S hS
  unfold push at hS
  cases hx : f x with
  | none => rw [hx] at hS; exact hf i S hS
  | some T =>
    rw [hx] at hS
    dsimp only at hS
    by_cases hi : i = x
    · subst hi
      rw [Function.update_self] at hS
      split_ifs at hS
      obtain rfl := Option.some.inj hS
      have hT := hf i T hx
      unfold mv
      split
      · split_ifs
        · exact hT
        · exact fun e => nomatch e
      · exact hT
      · rename_i w _ _
        split_ifs with h
        · obtain ⟨⟨d, hd⟩, -⟩ := h
          exact fun e => dirVec_ne d (add_eq_left.1 (hd.symm.trans (Option.some.inj e)))
        · exact hT
    · rw [Function.update_of_ne hi] at hS; exact hf i S hS

/-- **A lone particle that walks is never at rest** in the interior. -/
theorem lone_moves (hw : ∀ κ, act rule κ (10, 0) (10, 0) ≠ none) {f : Conf} (hf : Sound f) {x : Fin 3} {S : Silbot.Shape}
    (hS : f x = some S) (ho : ∀ y, y ≠ x → f y = none) (hp : Dp A S.head) : ap rule A K b f (.one x) ≠ f := by
  intro hc
  have h0 := congrFun hc x
  obtain ⟨p, t⟩ := S
  simp only [ap, push, hS, Function.update_self] at h0
  split_ifs at h0
  have h1 := Option.some.inj h0
  cases t with
  | some w =>
    have hne : p ≠ w := fun e => hf x _ hS (by rw [e])
    have : ¬ Occ f w := by
      rintro ⟨y, hy⟩
      by_cases h : y = x
      · subst h; rw [hS] at hy; exact hne (Option.some.inj hy)
      · rw [ho y h] at hy; cases hy
    have e : mv f ⟨p, some w⟩ (wf rule A K f x) = ⟨w, none⟩ := by unfold mv; exact ite_eq_right this
    rw [e] at h1
    cases congrArg (fun S : Silbot.Shape => S.tail) h1
  | none =>
    have hu : f = cn fun y => if y = x then some p else none := by
      funext y
      unfold cn
      by_cases h : y = x
      · subst h; rw [hS]; simp
      · rw [ho y h]; simp [h]
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hw (K x))
    have w := wf_act (rule := rule) (A := A) (K := K) (u := fun y => if y = x then some p else none) (i := x) (p := p)
      (fun a c q h1 h2 => by
        dsimp only at h1 h2; split_ifs at h1 h2 with e1 e2; rw [e1, e2]) (by simp) hp
    rw [← hu] at w
    obtain ⟨f1, f2, -⟩ := fin_ne x
    simp only [off, f1, f2, ite_false] at w
    rw [hd] at w
    have hE : ¬ Edg f p (p + dirVec d) := by
      rintro ⟨y, hy⟩
      by_cases h : y = x
      · subst h; rw [hS] at hy
        rcases hy with hy | hy <;> cases tl_eq hy
      · rw [ho y h] at hy; rcases hy with hy | hy <;> cases hy
    have e : mv f ⟨p, none⟩ (wf rule A K f x) = ⟨p, some (p + dirVec d)⟩ := by
      rw [w]; unfold mv tgt; exact ite_eq_left ⟨⟨d, rfl⟩, hE⟩
    rw [e] at h1
    cases congrArg (fun S : Silbot.Shape => S.tail) h1

/-- The particles take turns. -/
def robin (t : ℕ) : Mac := .one (tn t)

theorem robin_fair (i : Fin 3) (t : ℕ) : ∃ u ≥ t, (robin u).Has i := by
  have := i.isLt
  exact ⟨3 * t + i, by omega, Fin.ext (by simp only [tn]; omega)⟩

theorem sound_sq {f : Conf} (hf : Sound f) : ∀ t, Sound (sq rule A K b robin f t)
  | 0 => hf
  | t + 1 => sound_push (sound_sq hf t) _ _

theorem dead_stays {f : Conf} {y : Fin 3} {t : ℕ} (h : sq rule A K b robin f t y = none) :
    ∀ u ≥ t, sq rule A K b robin f u y = none := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base => exact h
  | succ u _ ih => exact push_none ih

/-- If a lone particle walks, two survivors of a solver both live for ever. -/
theorem both_live (hw : ∀ κ, act rule κ (10, 0) (10, 0) ≠ none) (hb : ∀ p, Hex 2 (b - p) → Dp A p) {f : Conf}
    (hf : Sound f) (h0 : f 0 = none) (hs : Ends rule A K b f) (t : ℕ) (y : Fin 3) (hy : y ≠ 0) :
    sq rule A K b robin f t y ≠ none := by
  intro hd
  obtain ⟨T, ⟨x, hx⟩, hr, hg⟩ := hs robin robin_fair
  have hT := hr (T + t) (by omega)
  have d0 : sq rule A K b robin f T 0 = none := by
    rw [← hT]; exact dead_stays (t := 0) h0 _ (by omega)
  have dy : sq rule A K b robin f T y = none := by rw [← hT]; exact dead_stays hd _ (by omega)
  obtain ⟨S, hS⟩ := Option.ne_none_iff_exists'.1 hx
  have ho : ∀ z, z ≠ x → sq rule A K b robin f T z = none := fun z hz => by
    have x0 : x ≠ 0 := fun e => hx (by rw [e]; exact d0)
    have xy : x ≠ y := fun e => hx (by rw [e]; exact dy)
    have key : ∀ x y z : Fin 3, y ≠ 0 → z ≠ x → x ≠ 0 → x ≠ y → z = 0 ∨ z = y := by decide
    have := key x y z hy hz x0 xy
    rcases this with rfl | rfl
    exacts [d0, dy]
  obtain ⟨u, hu, hm⟩ := robin_fair x T
  have e : robin u = .one x := by rw [show x = tn u from hm]; rfl
  have h1 := hr (u + 1) (by omega)
  have h2 : sq rule A K b robin f (u + 1) = ap rule A K b (sq rule A K b robin f u) (robin u) := rfl
  rw [h2, e, hr u hu] at h1
  exact lone_moves hw (sound_sq hf T) hS ho (hb _ (hex_of_inN2 (hg x S hS))) h1

/-- **Two worlds**: the same two survivors, the same rotations of the two, two places of the black hole that are more than
four hops apart. If a lone particle walks, the runs do not both end. -/
theorem worlds {K' : Fin 3 → ZMod 6} {b' : Node} (hw : ∀ κ, act rule κ (10, 0) (10, 0) ≠ none)
    (hb : ∀ p, Hex 2 (b - p) → Dp A p) (hb' : ∀ p, Hex 2 (b' - p) → Dp A p) (hK : ∀ i, i ≠ 0 → K i = K' i) {f : Conf}
    (hf : Sound f) (h0 : f 0 = none) (h1 : Ends rule A K b f) (h2 : Ends rule A K' b' f) : Hex 4 (b - b') := by
  have l1 := both_live hw hb hf h0 h1
  have l2 := both_live hw hb' hf h0 h2
  have key : ∀ t, sq rule A K b robin f t = sq rule A K' b' robin f t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have a1 := l1 (t + 1) (tn t)
      have a2 := l2 (t + 1) (tn t)
      change push b (sq rule A K b robin f t) (tn t) (wf rule A K (sq rule A K b robin f t) (tn t)) =
        push b' (sq rule A K' b' robin f t) (tn t) (wf rule A K' (sq rule A K' b' robin f t) (tn t))
      change _ → push b (sq rule A K b robin f t) (tn t) (wf rule A K (sq rule A K b robin f t) (tn t)) _ ≠ none at a1
      change _ → push b' (sq rule A K' b' robin f t) (tn t) (wf rule A K' (sq rule A K' b' robin f t) (tn t)) _ ≠ none at a2
      have d0 : sq rule A K b robin f t 0 = none := dead_stays (t := 0) h0 _ (by omega)
      rw [← ih] at a2 ⊢
      generalize sq rule A K b robin f t = g at *
      generalize tn t = x at *
      by_cases hx : x = 0
      · subst hx; unfold push; rw [d0]
      · have w : wf rule A K' g x = wf rule A K g x := by unfold wf vf; rw [hK x hx]
        rw [w] at a2 ⊢
        have a1 := a1 hx
        have a2 := a2 hx
        unfold push at a1 a2 ⊢
        cases hg : g x with
        | none => rfl
        | some S =>
          simp only [hg, Function.update_self] at a1 a2 ⊢
          split_ifs at a1 a2 ⊢ <;> simp_all
  obtain ⟨T, -, r1, g1⟩ := h1 robin robin_fair
  obtain ⟨T', -, r2, g2⟩ := h2 robin robin_fair
  obtain ⟨S, hS⟩ := Option.ne_none_iff_exists'.1 (l1 T 1 (by decide))
  have n1 := hex_of_inN2 (g1 1 S hS)
  have n2 := hex_of_inN2 (g2 1 S (by
    rw [← r2 (T + T') (by omega), ← key, r1 (T + T') (by omega)]; exact hS))
  simp only [Hex, Prod.fst_sub, Prod.snd_sub] at *; omega

end Walks

/-! ## The first death -/

section First
variable {rule : View 1 → Option (Fin 1) × Silbot.Action}

theorem ends_start {out : View 1 → Finset (List (ZMod 6))} {w : World} (hs : Solves .proximity (alg rule out) w)
    (K : Fin 3 → ZMod 6) : Ends rule w.area K w.hole (strt w) := fun ms hf => survivors hs ms hf

/-- Particle `0` looks, expands to the black hole, contracts and is dead. -/
theorem first_death {K : Fin 3 → ZMod 6} {s : Fin 3 → Node} {d : ZMod 6} (hd : Function.Injective s) (hs : Hex 12 (s 0))
    (hb : ∀ i, s i ≠ s 0 + dirVec d) (h : act rule (K 0) (s 1 - s 0) (s 2 - s 0) = some d) :
    rn rule big K (s 0 + dirVec d) (cn fun i => some (s i)) [.one 0, .one 0] = pr 1 2 (C (s 1)) (C (s 2)) := by
  have hu : Dj fun i => some (s i) := fun i j p h1 h2 => hd (Option.some.inj (h1.trans h2.symm))
  have w := wf_act (rule := rule) (A := big) (K := K) hu (i := 0) rfl (big_dp hs)
  simp only [off] at w
  rw [show (0 : Fin 3) + 1 = 1 by decide, show (0 : Fin 3) + 2 = 2 by decide, h] at w
  have s1 : ap rule big K (s 0 + dirVec d) (cn fun i => some (s i)) (.one 0) =
      xn (fun i => some (s i)) 0 (s 0) (s 0 + dirVec d) := by
    simp only [ap]; rw [w]; exact OneColourBent.push_out rfl (hb 0) d
  show ap rule big K _ (ap rule big K _ _ (.one 0)) (.one 0) = _
  rw [s1]
  have ho : ¬ Occ (xn (fun i => some (s i)) 0 (s 0) (s 0 + dirVec d)) (s 0 + dirVec d) := by
    rintro ⟨j, hj⟩
    unfold xn at hj
    by_cases h : j = 0
    · subst h; rw [Function.update_self] at hj; exact hb 0 (Option.some.inj hj)
    · rw [Function.update_of_ne h] at hj; exact hb j (Option.some.inj hj)
  have hS : xn (fun i => some (s i)) 0 (s 0) (s 0 + dirVec d) 0 = some ⟨s 0, some (s 0 + dirVec d)⟩ :=
    Function.update_self _ _ _
  have e : ∀ a, mv (xn (fun i => some (s i)) 0 (s 0) (s 0 + dirVec d)) ⟨s 0, some (s 0 + dirVec d)⟩ a =
      ⟨s 0 + dirVec d, none⟩ := fun a => by unfold mv; exact ite_eq_right ho
  simp only [ap, push, hS, e, ite_true]
  funext x
  fin_cases x <;> rfl

/-- The nodes `dirVec a` and `dirVec a + dirVec c` and the origin form a start: straight, or bent at `dirVec a`. -/
def Shp (a c : ZMod 6) : Prop := c = a ∨ c = a + 1 ∨ c = a - 1

instance (a c : ZMod 6) : Decidable (Shp a c) := by unfold Shp; infer_instance

/-- **The step leaves the group**: the target of the step `d` is far from the middle of the two fellows. -/
def Leaves (a c d : ZMod 6) : Prop := Off (dirVec d) (dirVec a) (dirVec a + dirVec c)

instance (a c d : ZMod 6) : Decidable (Leaves a c d) := by unfold Leaves; infer_instance

theorem shp_turn : ∀ g a c d : ZMod 6, Shp a c → Leaves a c d → Shp (a + g) (c + g) ∧ Leaves (a + g) (c + g) (d + g) := by
  decide +kernel

theorem shp_facts : ∀ a c : ZMod 6, Shp a c → dirVec a + dirVec c ≠ 0 ∧ (∀ d, dirVec a + dirVec c ≠ dirVec d) ∧
    (∀ d, dirVec a ≠ dirVec a + (dirVec a + dirVec c) + dirVec d) ∧ dirVec c ≠ 0 := by decide

theorem start1 {a c : ZMod 6} (h : Shp a c) : Start ![0, dirVec a, dirVec a + dirVec c] := by
  obtain ⟨h1, h2, -, h4⟩ := shp_facts a c h
  have h0 := dirVec_ne a
  have e : dirVec a ≠ dirVec a + dirVec c := fun e => h4 (add_eq_left.1 e.symm)
  refine start_of 1 ?_ ?_ ⟨0, 2, by decide, fun d => ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] at hij ⊢
    exacts [absurd hij.symm h0, absurd hij.symm h1, absurd hij h0, absurd hij e, absurd hij h1, absurd hij.symm e]
  · intro i hi
    fin_cases i
    · exact ⟨3 + a, by show (0 : Node) = dirVec a + _; rw [opp_dir, add_neg_cancel]⟩
    · exact absurd rfl hi
    · exact ⟨c, rfl⟩
  · show dirVec a + dirVec c ≠ 0 + dirVec d
    rw [zero_add]; exact h2 d

theorem start2 {a c : ZMod 6} (h : Shp a c) :
    Start ![dirVec a + (dirVec a + dirVec c), dirVec a, dirVec a + dirVec c] := by
  obtain ⟨h1, h2, h3, h4⟩ := shp_facts a c h
  have h0 := dirVec_ne a
  have e : dirVec a ≠ dirVec a + dirVec c := fun e => h4 (add_eq_left.1 e.symm)
  have e1 : dirVec a + (dirVec a + dirVec c) ≠ dirVec a := fun e => h1 (add_eq_left.1 e)
  have e2 : dirVec a + (dirVec a + dirVec c) ≠ dirVec a + dirVec c := fun e => h0 (add_eq_right.1 e)
  refine start_of 2 ?_ ?_ ⟨0, 1, by decide, h3⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] at hij ⊢
    exacts [absurd hij e1, absurd hij e2, absurd hij.symm e1, absurd hij e, absurd hij.symm e2, absurd hij.symm e]
  · intro i hi
    fin_cases i
    · exact ⟨a, by show dirVec a + (dirVec a + dirVec c) = dirVec a + dirVec c + _; abel⟩
    · exact ⟨3 + c, by show dirVec a = dirVec a + dirVec c + _; rw [opp_dir]; abel⟩
    · exact absurd rfl hi

theorem big_admitted {s : Fin 3 → Node} (hs : Start s) (h : ∀ i, Hex 4 (s i)) {b : Node} (hb : Hex 5 b)
    (hn : ∀ i, s i ≠ b) : (⟨big, b, s⟩ : World).Admitted :=
  ⟨hexa_proper 0 0 (by norm_num), big_has (by simp only [Hex] at *; omega),
    fun i => big_has (by have := h i; simp only [Hex] at *; omega), hn, hs.distinct, hs.connected, hs.not_delta⟩

variable {out : View 1 → Finset (List (ZMod 6))}
  (hS : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w)
include hS

/-- The two worlds of one first step, for all rotations of the two fellows. -/
theorem after_death {κ a c d : ZMod 6} (h : Shp a c) (hl : Leaves a c d)
    (hr : act rule κ (dirVec a) (dirVec a + dirVec c) = some d) (κ1 κ2 : ZMod 6) :
    Ends rule big ![κ, κ1, κ2] (dirVec d) (pr 1 2 (C (dirVec a)) (C (dirVec a + dirVec c))) ∧
      Ends rule big ![κ + 3, κ1, κ2] (dirVec a + (dirVec a + dirVec c) - dirVec d)
        (pr 1 2 (C (dirVec a)) (C (dirVec a + dirVec c))) := by
  obtain ⟨n1, n2⟩ := off_ne hl
  have n1 := ne_hex n1
  have n2 := ne_hex n2
  have da := hex_dir a
  have dc := hex_dir c
  have dd := hex_dir d
  constructor
  · have hb : ∀ i, ![0, dirVec a, dirVec a + dirVec c] i ≠ dirVec d := fun i => by
      fin_cases i
      exacts [(dirVec_ne d).symm, n1, n2]
    have ad := big_admitted (start1 h) (fun i => by
      fin_cases i
      · exact (by decide : Hex 4 (0 : Node))
      · show Hex 4 (dirVec a); simp only [Hex] at *; omega
      · show Hex 4 (dirVec a + dirVec c); simp only [Hex, Prod.fst_add, Prod.snd_add] at *; omega) (b := dirVec d)
      (by simp only [Hex] at *; omega) hb
    have e := (ends_start (hS _ ad) ![κ, κ1, κ2]).list [.one 0, .one 0]
    have f := first_death (rule := rule) (K := ![κ, κ1, κ2]) (d := d) (start1 h).distinct
      (by show Hex 12 (0 : Node); decide) (fun i => by
        show _ ≠ (0 : Node) + dirVec d; rw [zero_add]; exact hb i) (by
        show act rule κ (dirVec a - 0) (dirVec a + dirVec c - 0) = _; rw [sub_zero, sub_zero]; exact hr)
    rw [show ![0, dirVec a, dirVec a + dirVec c] 0 + dirVec d = dirVec d from zero_add _] at f
    rw [← show rn rule big ![κ, κ1, κ2] (dirVec d) _ _ = pr 1 2 (C (dirVec a)) (C (dirVec a + dirVec c)) from f]
    exact e
  · generalize hP : dirVec a = p at *
    generalize hQ : p + dirVec c = q at *
    have hb : ∀ i, ![p + q, p, q] i ≠ p + q - dirVec d := fun i => by
      fin_cases i
      · exact fun e => dirVec_ne d (sub_eq_self.1 e.symm)
      · exact fun e => n2 (by
          have : p = p + q - dirVec d := e
          rw [eq_sub_iff_add_eq] at this
          exact (add_left_cancel this).symm)
      · exact fun e => n1 (by
          have e : q = p + q - dirVec d := e
          have : q + dirVec d = q + p := by rw [eq_sub_iff_add_eq] at e; rw [e, add_comm]
          exact (add_left_cancel this).symm)
    have st : Start ![p + q, p, q] := by have := start2 h; rwa [hP, hQ] at this
    have hq : Hex 2 q := by rw [← hQ]; exact hex_plus da dc
    have ad := big_admitted st (fun i => by
      fin_cases i
      · show Hex 4 (p + q); simp only [Hex, Prod.fst_add, Prod.snd_add] at *; omega
      · show Hex 4 p; simp only [Hex] at *; omega
      · show Hex 4 q; simp only [Hex] at *; omega) (b := p + q - dirVec d)
      (by simp only [Hex, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at *; omega) hb
    have e := (ends_start (hS _ ad) ![κ + 3, κ1, κ2]).list [.one 0, .one 0]
    have ed : p + q + dirVec (3 + d) = p + q - dirVec d := by rw [opp_dir]; abel
    have f := first_death (rule := rule) (K := ![κ + 3, κ1, κ2]) (d := 3 + d) st.distinct
      (by show Hex 12 (p + q); simp only [Hex, Prod.fst_add, Prod.snd_add] at *; omega) (fun i => by
        show _ ≠ p + q + dirVec (3 + d); rw [ed]; exact hb i) (by
        show act rule (κ + 3) (p - (p + q)) (q - (p + q)) = _
        rw [show p - (p + q) = R 3 q by rw [R_three]; abel, show q - (p + q) = R 3 p by rw [R_three]; abel, act_turn,
          act_sym, hr]; rfl)
    rw [show ![p + q, p, q] 0 + dirVec (3 + d) = p + q - dirVec d from ed] at f
    rw [← show rn rule big ![κ + 3, κ1, κ2] (p + q - dirVec d) _ _ = pr 1 2 (C p) (C q) from f]
    exact e

/-- **No step of a solver leaves the group**, for any rotation. -/
theorem no_leave {κ a c d : ZMod 6} (h : Shp a c) (hl : Leaves a c d)
    (hr : act rule κ (dirVec a) (dirVec a + dirVec c) = some d) : False := by
  have turn : ∀ g, Shp (a + g) (c + g) ∧ Leaves (a + g) (c + g) (d + g) ∧
      act rule (κ + g) (dirVec (a + g)) (dirVec (a + g) + dirVec (c + g)) = some (d + g) := fun g => by
    obtain ⟨h1, h2⟩ := shp_turn g a c d h hl
    refine ⟨h1, h2, ?_⟩
    rw [add_comm a g, add_comm c g, ← R_dir, ← R_dir, ← R_add, act_turn, hr, add_comm d g]; rfl
  have lone : ∀ κ, act rule κ (10, 0) (10, 0) = (act rule 0 (10, 0) (10, 0)).map (κ + ·) := fun κ => by
    have := act_turn (rule := rule) κ 0 (10, 0) (10, 0)
    rw [zero_add] at this
    have n : ¬ Hex 2 (R κ (10, 0)) := (by decide : ∀ κ : ZMod 6, ¬ Hex 2 (R κ (10, 0))) κ
    rw [← this, act_far κ (10, 0) far_out n, act_sym, act_far κ (R κ (10, 0)) far_out n]
  by_cases hw : act rule 0 (10, 0) (10, 0) = none
  · refine stays_false (rule := rule) (fun κ' u => ?_) fun κ => by rw [lone, hw]; rfl
    obtain ⟨h1, h2, h3⟩ := turn (u - c)
    have e := (after_death hS h1 h2 h3 κ' (κ' + 3)).1
    rw [show c + (u - c) = u by ring] at e h2
    refine ⟨_, dirVec (a + (u - c)), dirVec (d + (u - c)), rfl, rfl, ?_, hex_dir _, h2, e⟩
    have := hex_dir (a + (u - c)); simp only [Hex] at *; omega
  · obtain ⟨e1, e2⟩ := after_death hS h hl hr 0 0
    have da := hex_dir a
    have dc := hex_dir c
    have dd := hex_dir d
    have := worlds (A := big) (fun κ => by rw [lone]; simpa using hw)
      (fun p hp => big_dp (by simp only [Hex, Prod.fst_sub, Prod.snd_sub] at *; omega))
      (fun p hp => big_dp (by simp only [Hex, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at *; omega))
      (fun i hi => by fin_cases i; exacts [absurd rfl hi, rfl, rfl])
      (f := pr 1 2 (C (dirVec a)) (C (dirVec a + dirVec c))) (fun i S h => by
        unfold Fresh.pr at h; split_ifs at h <;> · cases h; exact fun e => nomatch e) (by simp [Fresh.pr]) e1 e2
    apply hl
    rwa [show dirVec d - (dirVec a + (dirVec a + dirVec c) - dirVec d) =
      dirVec d - dirVec a + (dirVec d - (dirVec a + dirVec c)) by abel] at this

end First

/-! ## The middle particle stays -/

section Line
variable {rule : View 1 → Option (Fin 1) × Silbot.Action} {out : View 1 → Finset (List (ZMod 6))}

/-- The straight line through the origin: the ends are `1` and `2`. -/
def lin (v : ZMod 6) : Fin 3 → Node := ![0, dirVec v, dirVec (3 + v)]

theorem lin_facts : ∀ v : ZMod 6, Function.Injective (lin v) ∧ (∀ i, Hex 1 (lin v i)) ∧
    (∃ i j, i ≠ j ∧ ∀ d, lin v j ≠ lin v i + dirVec d) ∧
    0 - dirVec v = dirVec (3 + v) ∧ dirVec (3 + v) - dirVec v = dirVec (3 + v) + dirVec (3 + v) ∧
    dirVec v - dirVec (3 + v) = R 3 (dirVec (3 + v) + dirVec (3 + v)) ∧ 0 - dirVec (3 + v) = R 3 (dirVec (3 + v)) := by
  decide

theorem lin_start (v : ZMod 6) : Start (lin v) := by
  obtain ⟨h1, -, h2, -⟩ := lin_facts v
  refine start_of 0 h1 (fun i hi => ?_) h2
  fin_cases i
  · exact absurd rfl hi
  · exact ⟨v, (zero_add _).symm⟩
  · exact ⟨3 + v, (zero_add _).symm⟩

theorem lin_slide : ∀ v e : ZMod 6, e = 3 + v + 1 ∨ e = 3 + v - 1 → ∃ v', v' = v - (e - (3 + v)) ∧
    dirVec v + dirVec e = dirVec v' ∧ dirVec (3 + v) + dirVec (3 + e) = dirVec (3 + v') := by decide

/-- **A set `V` of lines that the slides do not leave**: the middle particle, of rotation `μ`, stays on each of them, and an end with
rotation `κ` at `dirVec v` stays or goes around the middle to a line of `V`. Then the rule is no solver. -/
theorem no_circle (hS : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w) (μ κ : ZMod 6) (V : ZMod 6 → Prop)
    {v : ZMod 6} (hv : V v) (hm : ∀ v, V v → act rule μ (dirVec v) (dirVec (3 + v)) = none)
    (he : ∀ v, V v → ∀ e, act rule κ (dirVec (3 + v)) (dirVec (3 + v) + dirVec (3 + v)) = some e →
      (e = 3 + v + 1 ∨ e = 3 + v - 1) ∧ V (v - (e - (3 + v)))) : False := by
  have far : ∀ v i, lin v i ≠ (5, 0) := fun v i e => by
    have := (lin_facts v).2.1 i
    rw [e] at this; exact absurd this (by decide)
  have ad := big_admitted (lin_start v) (fun i => by
    have := (lin_facts v).2.1 i; simp only [Hex] at *; omega) (b := (5, 0)) (by decide) (far v)
  have es : Ends rule big ![μ, κ, κ + 3] (5, 0) (cn fun i => some (lin v i)) := ends_start (hS _ ad) ![μ, κ, κ + 3]
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  refine es.no_trap (fun f => ∃ v, V v ∧ f = cn fun i => some (lin v i)) ?_ ⟨v, hv, rfl⟩
  rintro f ⟨v, hv, rfl⟩
  obtain ⟨inj, h1, -, r1, r2, r3, r4⟩ := lin_facts v
  have hu : Dj fun i => some (lin v i) := fun i j p a c => inj (Option.some.inj (a.trans c.symm))
  have dp : ∀ v i, Dp big (lin v i) := fun v i => big_dp (by
    have := (lin_facts v).2.1 i; simp only [Hex] at *; omega)
  have w0 : ∀ v, V v → wf rule big ![μ, κ, κ + 3] (cn fun i => some (lin v i)) 0 = .stay := fun v hv => by
    have inj := (lin_facts v).1
    rw [wf_act (fun i j p a c => inj (Option.some.inj (a.trans c.symm))) (i := 0) rfl (dp v 0)]
    show tgt _ (act rule μ (dirVec v - 0) (dirVec (3 + v) - 0)) = _
    rw [sub_zero, sub_zero, hm v hv]; rfl
  have w1 := wf_act (rule := rule) (A := big) (K := ![μ, κ, κ + 3]) hu (i := 1) rfl (dp v 1)
  have w2 := wf_act (rule := rule) (A := big) (K := ![μ, κ, κ + 3]) hu (i := 2) rfl (dp v 2)
  change _ = tgt _ (act rule κ (dirVec (3 + v) - dirVec v) (0 - dirVec v)) at w1
  change _ = tgt _ (act rule (κ + 3) (0 - dirVec (3 + v)) (dirVec v - dirVec (3 + v))) at w2
  rw [act_sym, r1, r2] at w1
  rw [r3, r4, act_turn] at w2
  have goal : ¬ ∀ i S, (cn fun i => some (lin v i)) i = some S → InN2 S.head (5, 0) := fun h =>
    absurd (hex_of_inN2 (h 0 ⟨0, none⟩ rfl)) (by decide)
  have stay0 : ∀ v, V v → ap rule big ![μ, κ, κ + 3] (5, 0) (cn fun i => some (lin v i)) (.one 0) =
      cn fun i => some (lin v i) := fun v hv => by
    simp only [ap]; rw [w0 v hv]; exact OneColourBent.push_stay rfl (far v 0)
  cases ha : act rule κ (dirVec (3 + v)) (dirVec (3 + v) + dirVec (3 + v)) with
  | none =>
    rw [ha] at w1 w2
    refine ⟨[.one 0, .one 1, .one 2], [], ⟨v, hv, ?_⟩, fun i _ => ⟨.one i, by fin_cases i <;> simp, rfl⟩, Or.inl goal⟩
    have s1 : ap rule big ![μ, κ, κ + 3] (5, 0) (cn fun i => some (lin v i)) (.one 1) = cn fun i => some (lin v i) := by
      simp only [ap]; rw [w1]; exact OneColourBent.push_stay rfl (far v 1)
    have s2 : ap rule big ![μ, κ, κ + 3] (5, 0) (cn fun i => some (lin v i)) (.one 2) = cn fun i => some (lin v i) := by
      simp only [ap]; rw [w2]; exact OneColourBent.push_stay rfl (far v 2)
    show ap rule big ![μ, κ, κ + 3] (5, 0) (ap rule big ![μ, κ, κ + 3] (5, 0)
      (ap rule big ![μ, κ, κ + 3] (5, 0) (cn fun i => some (lin v i)) (.one 0)) (.one 1)) (.one 2) = _
    rw [stay0 v hv, s1, s2]
  | some e =>
    rw [ha] at w1 w2
    obtain ⟨h2, h3⟩ := he v hv e ha
    obtain ⟨v', hv', e1, e2⟩ := lin_slide v e h2
    rw [← hv'] at h3
    have inj' := (lin_facts v').1
    have free : ∀ (k : Fin 3), k ≠ 0 → ∀ l, (fun i => some (lin v i)) l ≠ some (lin v' k) := fun k hk l h => by
      have key : ∀ (v e : ZMod 6), e = 3 + v + 1 ∨ e = 3 + v - 1 → ∀ (k l : Fin 3), k ≠ 0 →
        lin v l ≠ lin (v - (e - (3 + v))) k := by decide
      have := key v e h2 k l hk
      rw [← hv'] at this
      exact this (Option.some.inj h)
    refine ⟨[.two 1 2 h12, .two 1 2 h12], [.one 0], ⟨v', h3, ?_⟩, fun i _ => ?_, Or.inl goal⟩
    · have m := two_moves (rule := rule) (A := big) (K := ![μ, κ, κ + 3]) (b := (5, 0)) h12 hu (p := dirVec v)
        (q := dirVec (3 + v)) (d := e) (e := 3 + e) rfl rfl (far v 1) (far v 2) w1 w2
        (by rw [e1]; exact free 1 (by decide)) (by rw [e2]; exact free 2 (by decide))
        (by rw [e1, e2]; exact fun h => h12 (inj' h))
      rw [e1, e2, ite_eq_right (show dirVec v' ≠ (5, 0) from far v' 1),
        ite_eq_right (show dirVec (3 + v') ≠ (5, 0) from far v' 2)] at m
      have m' : rn rule big ![μ, κ, κ + 3] (5, 0) (cn fun i => some (lin v i)) [.two 1 2 h12, .two 1 2 h12] =
          cn fun i => some (lin v' i) := by
        rw [m]; congr 1; funext x; fin_cases x <;> rfl
      rw [rn_append, m']; exact stay0 v' h3
    · fin_cases i
      exacts [⟨.one 0, by simp, rfl⟩, ⟨.two 1 2 h12, by simp, Or.inl rfl⟩, ⟨.two 1 2 h12, by simp, Or.inr rfl⟩]

end Line

end OneColourCompass

/-! ## The theorems -/

open OneColourCompass OneColourSchedules OneColourBent Fresh

/-- **A first step that leaves the group.** Any rule, with or without compass. A particle with rotation `κ` stands at the
origin, its fellows at `dirVec a` and `dirVec a + dirVec c`, all contracted, no boundary in sight (`Shp`: the start is
straight, or bent at `dirVec a`). If it decides to go in a direction `d` whose target is far from the middle of the two
fellows (`Leaves`), then the rule fails on some admitted instance, for every output rule. -/
theorem oneColourCompass_leaves (rule : View 1 → Option (Fin 1) × Silbot.Action) (out : View 1 → Finset (List (ZMod 6)))
    {κ a c d : ZMod 6} (h : Shp a c) (hl : Leaves a c d) (hr : act rule κ (dirVec a) (dirVec a + dirVec c) = some d) :
    ∃ w : World, w.Admitted ∧ ¬ Solves .proximity (alg rule out) w := by
  by_contra hn
  push Not at hn
  exact no_leave hn h hl hr

/-- `Leaves` in words. For the straight start: every direction but the one toward the neighbour and the two next to it. For
a start bent at the neighbour: two directions of the six. -/
theorem oneColourCompass_directions : ∀ a d : ZMod 6, (Leaves a a d ↔ d ≠ a ∧ d ≠ a + 1 ∧ d ≠ a - 1) ∧
    (Leaves a (a + 1) d ↔ d = a + 3 ∨ d = a + 4) ∧ (Leaves a (a - 1) d ↔ d = a + 2 ∨ d = a + 3) := by decide +kernel

/-- **The straight start.** If for some rotation an end of the straight start goes to a node that is not next to the
middle particle, the rule fails on some admitted instance. Nothing is assumed about the middle particle. -/
theorem oneColourCompass_away (rule : View 1 → Option (Fin 1) × Silbot.Action) (out : View 1 → Finset (List (ZMod 6)))
    {κ a d : ZMod 6} (hr : act rule κ (dirVec a) (dirVec a + dirVec a) = some d) (h0 : d ≠ a) (h1 : d ≠ a + 1)
    (h2 : d ≠ a - 1) : ∃ w : World, w.Admitted ∧ ¬ Solves .proximity (alg rule out) w :=
  oneColourCompass_leaves rule out (Or.inl rfl) ((oneColourCompass_directions a d).1.2 ⟨h0, h1, h2⟩) hr

/-- **The rule goes around on the lines `V`**: `V` is a nonempty set of straight lines through a middle particle. On each
of them the middle particle, of rotation `μ`, stays, and the end at `dirVec v`, of rotation `κ`, stays or goes to a
neighbour node of the middle particle, so that the line is again in `V`. -/
def OneColourCompass.Circles (rule : View 1 → Option (Fin 1) × Silbot.Action) (μ κ : ZMod 6) (V : ZMod 6 → Prop) : Prop :=
  (∃ v, V v) ∧ (∀ v, V v → act rule μ (dirVec v) (dirVec (3 + v)) = none) ∧
    ∀ v, V v → ∀ e, act rule κ (dirVec (3 + v)) (dirVec (3 + v) + dirVec (3 + v)) = some e →
      (e = 3 + v + 1 ∨ e = 3 + v - 1) ∧ V (v - (e - (3 + v)))

/-- A rule that goes around fails on some admitted instance. -/
theorem oneColourCompass_circles (rule : View 1 → Option (Fin 1) × Silbot.Action) (out : View 1 → Finset (List (ZMod 6)))
    {μ κ : ZMod 6} {V : ZMod 6 → Prop} (h : Circles rule μ κ V) :
    ∃ w : World, w.Admitted ∧ ¬ Solves .proximity (alg rule out) w := by
  by_contra hn
  push Not at hn
  obtain ⟨⟨v, hv⟩, h1, h2⟩ := h
  exact no_circle hn μ κ V hv h1 h2

/-- **The middle particle stays.** If in the straight start the middle particle stays for every rotation, and no end
expands toward the middle particle, for any rotation, then the rule fails on some admitted instance. -/
theorem oneColourCompass_middle (rule : View 1 → Option (Fin 1) × Silbot.Action) (out : View 1 → Finset (List (ZMod 6)))
    (hm : ∀ κ v, act rule κ (dirVec v) (dirVec (3 + v)) = none)
    (hp : ∀ κ a, act rule κ (dirVec a) (dirVec a + dirVec a) ≠ some a) :
    ∃ w : World, w.Admitted ∧ ¬ Solves .proximity (alg rule out) w := by
  by_contra hn
  have hc : Circles rule 0 0 fun _ => True := by
    refine ⟨⟨0, trivial⟩, fun v _ => hm 0 v, fun v _ e he => ⟨?_, trivial⟩⟩
    by_contra h
    rw [not_or] at h
    exact hn (oneColourCompass_away rule out he (fun h' => hp 0 _ (h' ▸ he)) h.1 h.2)
  exact hn (oneColourCompass_circles rule out hc)

/-- **What is left**: no first step leaves the group, and the rule does not go around. -/
def OneColourCompass.Left (rule : View 1 → Option (Fin 1) × Silbot.Action) : Prop :=
  (∀ κ a c d, Shp a c → act rule κ (dirVec a) (dirVec a + dirVec c) = some d → ¬ Leaves a c d) ∧ ∀ μ κ V, ¬ Circles rule μ κ V

/-- A rule that is left moves the middle particle of the straight start for some rotation, or an end pushes into the
middle particle for some rotation. -/
theorem oneColourCompass_left {rule : View 1 → Option (Fin 1) × Silbot.Action} (h : Left rule) :
    (∃ κ v, act rule κ (dirVec v) (dirVec (3 + v)) ≠ none) ∨
      ∃ κ a, act rule κ (dirVec a) (dirVec a + dirVec a) = some a := by
  by_contra hn
  push Not at hn
  refine h.2 0 0 (fun _ => True) ⟨⟨0, trivial⟩, fun v _ => hn.1 0 v, fun v _ e he => ⟨?_, trivial⟩⟩
  by_contra h'
  rw [not_or] at h'
  exact h.1 0 _ _ e (Or.inl rfl) he
    ((oneColourCompass_directions (3 + v) e).1.2 ⟨fun h'' => hn.2 0 _ (h'' ▸ he), h'.1, h'.2⟩)

/-- **What is missing for Corollary 2**: the statement for the rules that use the compass and are left. -/
theorem oneColourCompass_remains : cor2_three_one ↔ ∀ (rl : View 1 → Option (Fin 1) × Silbot.Action)
    (o : View 1 → Finset (List (ZMod 6))), ¬ Free rl → Left rl →
      ∃ w : World, w.Admitted ∧ ¬ Solves .proximity (alg rl o) w := by
  rw [oneColourClash_remains]
  refine ⟨fun h rl o hf _ => h rl o hf, fun h rl o hf => ?_⟩
  by_cases hL : Left rl
  · exact h rl o hf hL
  · by_cases h1 : ∀ κ a c d, Shp a c → act rl κ (dirVec a) (dirVec a + dirVec c) = some d → ¬ Leaves a c d
    · have h2 : ¬ ∀ μ κ V, ¬ Circles rl μ κ V := fun h2 => hL ⟨h1, h2⟩
      push Not at h2
      obtain ⟨μ, κ, V, hc⟩ := h2
      exact oneColourCompass_circles rl o hc
    · push Not at h1
      obtain ⟨κ, a, c, d, h2, h3, h4⟩ := h1
      exact oneColourCompass_leaves rl o h2 h4 h3

/-- The theorems are about rules with compass too: the rule "go in direction `0` of the own compass" uses the compass, and
its first step leaves the group for some rotation. -/
theorem oneColourCompass_example : ¬ Free (fun _ => (none, .expand 0)) ∧
    ∃ κ a, Leaves a a κ ∧ act (fun _ => (none, .expand 0)) κ (dirVec a) (dirVec a + dirVec a) = some κ := by
  refine ⟨fun h => ?_, 3, 0, by decide, by decide⟩
  have h1 := out_free h (1, 0) (2, 0) 0
  have h2 := out_free h (1, 0) (2, 0) 1
  rw [← h1] at h2
  exact absurd h2 (by decide)

end MobilityMatters.Survey.BlackHoleSearchAmoebots

