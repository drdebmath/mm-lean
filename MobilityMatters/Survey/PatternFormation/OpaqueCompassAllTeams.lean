module

import all MobilityMatters.Survey.PatternFormation.BoseOpaque.Formation
public import MobilityMatters.Survey.PatternFormation.BoseOpaque.Formation
public import MobilityMatters.Survey.PatternFormation.BoseOpaque.SmallTeams
public import MobilityMatters.Formalization.Bound.PatternFormation.OpaqueLightsCompass

@[expose] public section

/-!
# Pattern formation, opaque robots with lights and a compass: every team, three colours (hub task 7290)

Source: [Bose2021Opaque] (arXiv v4), Theorem 8 (Section 6.2, p. 25): "For a set of opaque and
luminous robots with two axis agreement, APF is deterministically solvable from any initial
configuration using three colors." The model is `model_opaque_lights_compass` (point robots,
opaque, ASYNC, rigid moves, compass frames, lights); its docstring records the reading of the
source (hub task 307).

**The program is ours, not the paper's.** It has the paper's two stages and its number of colours,
but other moves:

* *Election* (`lowRule`; the paper's `BecomeLeader`, Section 6.2). The first robot (least
  coordinate `1`, then least coordinate `0`) sees that it is the first, because opacity never
  hides all robots on the way to an earlier one. It walks away along one fixed direction, each
  time by the sum of the distances to the robots in sight, until these lie in a narrow cone
  (`InCone`), and then takes the colour `1`. A robot hides only robots on the same ray, so the
  cone holds the hidden robots too.
* *Formation* (`BoseOpaque.formRule_Formation`; the paper's Algorithm 4). This is the rule of the
  variant with one axis (hub tasks 932 and 1997), which uses the four colours `off`, `terminal`,
  `leader`, `done`. Here `terminal` and `done` share the colour `2`: with a compass the staged
  robots are west of the leader (smaller coordinate `0`) and the placed ones east of it, so a
  robot that sees the leader decodes the view (`decView`). A robot in flight may be read with the
  wrong one of the two colours; `form_bad_staging` and `form_bad_placing` show that nobody moves
  because of it. The first needs the cone: no target lies in it, so a robot on the way to its
  staging point is never on a target.

The proof follows the three-colour run with a six-colour run on the same events (`shadow_run`,
`agree_all`), and uses the invariant of the one-axis formation (`BoseOpaque.StageInv`). The lemmas
of that file are private, hence the `import all`.

| Source | Lean | Status |
|---|---|---|
| Thm 8, p. 25, row `obligation_Bose2021Opaque_opaque_lights_compass_0` | `obligation_Bose2021Opaque_opaque_lights_compass_0` | PROVED (at the bound model, with our program) |
| Section 6.2, p. 25, the leader election with two axes | `elected` | PROVED (for our election) |
| Theorem 6 (p. 24), formation from a leader configuration | `form_ends` | PROVED (from leader configurations with the cone property) |
| the three-colour rule on abstract runs | `rule3_forms` | PROVED |
| Section 3.2, p. 7, collision-free moves; uniform final colour | none | NOT STATED (the model's goal has no such clause) |
| Section 3.2, p. 7, patterns with multiplicities | none | NOT STATED (the model has set patterns) |

Model remarks. Frames are chosen again at every *Look*, while the source's frames are persistent,
so the row says more than the source here; the goal `GoalTerminating` says less, by the two
clauses above. The survey records no lower bound on the colours. An exact-arithmetic test of the
rule (random ASYNC schedules with stale looks, 3 to 6 robots, about 16000 runs) found no failure
before the proof.
-/

namespace MobilityMatters.Survey.PatternFormation.OpaqueCompassAll

open MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Assemble.Plane.OpaqueEventAbs
open MobilityMatters.Survey.PatternFormation.BoseOpaque
open Classical

noncomputable section

/-! ## The three-colour rule -/

/-- A view with the three colours `0` (off), `1` (leader) and `2` (marked). -/
abbrev CView (n : ℕ) := LightView .none (Fin 3) n

/-- The three-colour code of the colours of `BoseOpaque.formRule_Formation`: `terminal` and `done`
share the colour `2`. -/
def enc (c : Fin 6) : Fin 3 := if c = off then 0 else if c = leader then 1 else 2

/-- The colour that a robot at `p` with the code `c` stands for, when the leader is at `A`: a marked
robot west of the leader is staged, any other marked robot is placed. -/
def dec (A p : P) (c : Fin 3) : Fin 6 :=
  if c = 0 then off else if c = 1 then leader else if p 0 < A 0 then terminal else done

/-- The points in sight, without the robot's own point. -/
def others {n : ℕ} (v : CView n) : Finset P := (show Finset P from v.seen).erase v.own

/-- `a` is before `b`: first by coordinate `1`, then by coordinate `0`. -/
def Before (a b : P) : Prop := a 1 < b 1 ∨ (a 1 = b 1 ∧ a 0 < b 0)

/-- `x` lies in the open cone at `A` of slope `h + 2`. No target of the pattern lies in it. -/
def InCone (h : ℝ) (A x : P) : Prop :=
  A 0 < x 0 ∧ A 1 < x 1 ∧ (x 0 - A 0) * (h + 2) < x 1 - A 1

/-- The sum of the coordinate distances to the points in sight. -/
def spread {n : ℕ} (v : CView n) : ℝ :=
  ∑ p ∈ others v, (|p 0 - v.own 0| + |p 1 - v.own 1|)

/-- The election: the first robot in sight walks away until the others are in its cone, and then
takes the colour `1`. -/
def lowRule {n : ℕ} (F : Multiset P) (v : CView n) : Fin 3 × P :=
  if ∀ p ∈ others v, Before v.own p then
    if ∀ p ∈ others v, InCone (shiftH F) v.own p then (1, v.own)
    else (0, !₂[v.own 0 - spread v, v.own 1 - (shiftH F + 3) * spread v])
  else (0, v.own)

/-- Some robot in sight (or the robot itself) has the colour `1`. -/
def LeadSeen {n : ℕ} (v : CView n) : Prop :=
  ∃ q ∈ (show Finset (P × Fin 3) from v.othersLights), q.2 = 1

/-- The six-colour view that a three-colour view stands for, when the leader is at `A`. -/
def decView {n : ℕ} (A : P) (v : CView n) : OView 0 :=
  ⟨v.own, v.seen, v.ownLight.map (dec A v.own),
    (show Finset (P × Fin 3) from v.othersLights).image fun q => (q.1, dec A q.1 q.2)⟩

/-- **The three-colour rule**: idle on two points or fewer; with the leader in sight, the formation
rule on the decoded view; without it, a robot of colour `0` takes part in the election and any other
robot stays. -/
def rule3 {n : ℕ} (F : Multiset P) (v : CView n) : Fin 3 × P :=
  if F.card ≤ 2 then (v.ownLight.getD 0, v.own)
  else if h : LeadSeen v then
    (enc (formRule_Formation F (decView (Classical.choose h).1 v)).1,
      (formRule_Formation F (decView (Classical.choose h).1 v)).2)
  else if v.ownLight = some 0 then lowRule F v
  else (v.ownLight.getD 0, v.own)

/-! ## Views in a compass frame -/

/-- The three-colour view of robot `i`. -/
abbrev vw {n : ℕ} (Fr : Frame) (cf : OSnap n (Fin 3)) (i : Fin n) : CView n :=
  oview .unlimited (opaqueSight n) Fr cf i

theorem axF_of_one {Fr : Frame} (h : Fr.R = 1) : AxF Fr := by
  simp [AxF, h]

theorem cl0 {Fr : Frame} (h : Fr.R = 1) (x : P) :
    (Fr.toLocal x) 0 = Fr.scale * (x 0 - Fr.origin 0) := by
  rw [loc0 (axF_of_one h), h]; simp

theorem cl1 {Fr : Frame} (h : Fr.R = 1) (x : P) :
    (Fr.toLocal x) 1 = Fr.scale * (x 1 - Fr.origin 1) := loc1 (axF_of_one h) x

theorem before_local {Fr : Frame} (h : Fr.R = 1) (a b : P) :
    Before (Fr.toLocal a) (Fr.toLocal b) ↔ Before a b := by
  have hs := Fr.scale_pos
  simp only [Before, cl0 h, cl1 h, mul_lt_mul_iff_right₀ hs, mul_right_inj' hs.ne',
    sub_lt_sub_iff_right, sub_left_inj]

theorem inCone_local {Fr : Frame} (h : Fr.R = 1) (c : ℝ) (a b : P) :
    InCone c (Fr.toLocal a) (Fr.toLocal b) ↔ InCone c a b := by
  have hs := Fr.scale_pos
  have e : ((Fr.scale * (b 0 - Fr.origin 0) - Fr.scale * (a 0 - Fr.origin 0)) * (c + 2) <
      Fr.scale * (b 1 - Fr.origin 1) - Fr.scale * (a 1 - Fr.origin 1)) ↔
      (b 0 - a 0) * (c + 2) < b 1 - a 1 := by
    rw [show (Fr.scale * (b 0 - Fr.origin 0) - Fr.scale * (a 0 - Fr.origin 0)) * (c + 2) =
        Fr.scale * ((b 0 - a 0) * (c + 2)) by ring,
      show Fr.scale * (b 1 - Fr.origin 1) - Fr.scale * (a 1 - Fr.origin 1) =
        Fr.scale * (b 1 - a 1) by ring, mul_lt_mul_iff_right₀ hs]
  simp only [InCone, cl0 h, cl1 h, e, mul_lt_mul_iff_right₀ hs, sub_lt_sub_iff_right]

theorem mem_others {n : ℕ} {Fr : Frame} {cf : OSnap n (Fin 3)} {i : Fin n} {q : P}
    (hq : q ∈ others (vw Fr cf i)) :
    ∃ j, j ≠ i ∧ SeesOpaque (fun l => (cf l).1) i j ∧ q = Fr.toLocal (cf j).1 ∧
      (cf j).1 ≠ (cf i).1 := by
  obtain ⟨hne, hq⟩ := Finset.mem_erase.1 hq
  rcases (mem_seen _ _ _ _ _ _).1 hq with h | ⟨j, hj, h⟩
  · exact absurd h hne
  · have := (mem_inSight_unlimited cf i j).1 hj
    exact ⟨j, this.1, this.2, h, fun he => hne (by rw [h, he]; rfl)⟩

theorem others_mem {n : ℕ} {Fr : Frame} {cf : OSnap n (Fin 3)} {i j : Fin n} (hji : j ≠ i)
    (hs : SeesOpaque (fun l => (cf l).1) i j) (hne : (cf j).1 ≠ (cf i).1) :
    Fr.toLocal (cf j).1 ∈ others (vw Fr cf i) :=
  Finset.mem_erase.2 ⟨fun h => hne (toLocal_inj Fr h),
    (mem_seen _ _ _ _ _ _).2 (Or.inr ⟨j, (mem_inSight_unlimited cf i j).2 ⟨hji, hs⟩, rfl⟩)⟩

theorem leadSeen_iff {n : ℕ} {Fr : Frame} {cf : OSnap n (Fin 3)} {i : Fin n} :
    LeadSeen (vw Fr cf i) ↔ (cf i).2 = 1 ∨
      ∃ j, j ≠ i ∧ SeesOpaque (fun l => (cf l).1) i j ∧ (cf j).2 = 1 := by
  constructor
  · rintro ⟨q, hq, h1⟩
    rcases (mem_othersLights _ _ _ _ _ _).1 hq with rfl | ⟨j, hj, rfl⟩
    · exact Or.inl h1
    · have := (mem_inSight_unlimited cf i j).1 hj
      exact Or.inr ⟨j, this.1, this.2, h1⟩
  · rintro (h | ⟨j, h1, h2, h3⟩)
    · exact ⟨_, (mem_othersLights _ _ _ _ _ _).2 (Or.inl rfl), h⟩
    · exact ⟨_, (mem_othersLights _ _ _ _ _ _).2
        (Or.inr ⟨j, (mem_inSight_unlimited cf i j).2 ⟨h1, h2⟩, rfl⟩), h3⟩

/-- Towards any other point, a robot sees one on the segment. -/
theorem toward {n : ℕ} (cf : OSnap n (Fin 3)) (i j : Fin n) (h : (cf j).1 ≠ (cf i).1) :
    ∃ l β, l ≠ i ∧ SeesOpaque (fun l => (cf l).1) i l ∧ (cf l).1 ≠ (cf i).1 ∧ 0 < β ∧ β ≤ 1 ∧
      ∀ d : Fin 2, (cf l).1 d - (cf i).1 d = β * ((cf j).1 d - (cf i).1 d) := by
  obtain ⟨l, hl, hne, hs, hseg⟩ := near_visible_ne (fun l => (cf l).1) i j h
  obtain ⟨β, h0, h1, hc⟩ := seg_coord hseg
  refine ⟨l, β, hl, hs, hne, lt_of_le_of_ne h0 ?_, h1, fun d => by rw [hc d]; ring⟩
  rintro rfl
  exact hne (by ext d; have := hc d; simpa using this)

theorem rule3_noLead {n : ℕ} {F : Multiset P} (hF : 2 < F.card) {v : CView n}
    (h : ¬ LeadSeen v) (h0 : v.ownLight = some 0) : rule3 F v = lowRule F v := by
  unfold rule3
  rw [ite_eq_right (by omega), dite_eq_right h, ite_eq_left h0]

theorem rule3_mark {n : ℕ} {F : Multiset P} (hF : 2 < F.card) {v : CView n}
    (h : ¬ LeadSeen v) (h0 : v.ownLight ≠ some 0) :
    rule3 F v = (v.ownLight.getD 0, v.own) := by
  unfold rule3
  rw [ite_eq_right (by omega), dite_eq_right h, ite_eq_right h0]

/-- **A robot of colour `0` that sees no leader and is not the first one stays.** -/
theorem rule3_later {n : ℕ} {F : Multiset P} (hF : 2 < F.card) {Fr : Frame} (hR : Fr.R = 1)
    (cf : OSnap n (Fin 3)) (i a : Fin n) (h0 : (cf i).2 = 0) (hl : ¬ LeadSeen (vw Fr cf i))
    (hb : Before (cf a).1 (cf i).1) : rule3 F (vw Fr cf i) = (0, Fr.toLocal (cf i).1) := by
  rw [rule3_noLead hF hl (by show some _ = _; rw [h0])]
  have hne : (cf a).1 ≠ (cf i).1 := by
    intro h; rw [h] at hb; rcases hb with h | ⟨-, h⟩ <;> exact lt_irrefl _ h
  obtain ⟨l, β, hli, hs, hcl, hβ, -, hc⟩ := toward cf i a hne
  have hbl : Before (cf l).1 (cf i).1 := by
    have e0 := hc 0
    have e1 := hc 1
    rcases hb with h | ⟨h, h'⟩
    · left; nlinarith
    · right; rw [h] at e1; exact ⟨by linarith, by nlinarith⟩
  unfold lowRule
  rw [ite_eq_right]
  · rfl
  · intro hall
    have := (before_local hR _ _).1 (hall _ (others_mem hli hs hcl))
    rcases this with h | ⟨h, h'⟩ <;> rcases hbl with g | ⟨g, g'⟩ <;> linarith

/-! ## The election -/

/-- The point at distance `N` on the way of the first robot. -/
def ray (K : ℝ) (A : P) (N : ℝ) : P := !₂[A 0 - N, A 1 - K * N]

theorem ray_0 (K : ℝ) (A : P) (N : ℝ) : ray K A N 0 = A 0 - N := by simp [ray]
theorem ray_1 (K : ℝ) (A : P) (N : ℝ) : ray K A N 1 = A 1 - K * N := by simp [ray]

theorem ray_zero (K : ℝ) (A : P) : ray K A 0 = A := by
  ext d; fin_cases d
  · show ray K A 0 0 = A 0; rw [ray_0]; ring
  · show ray K A 0 1 = A 1; rw [ray_1]; ring

/-- The configuration `p` with the first robot `a` at distance `N` on its way. -/
def walk {n : ℕ} (K : ℝ) (p : Config n) (a : Fin n) (N : ℝ) : Config n :=
  fun j => if j = a then ray K (p a) N else p j

/-- Its snapshot, with every light `0`. -/
def snp {n : ℕ} (K : ℝ) (p : Config n) (a : Fin n) (N : ℝ) : OSnap n (Fin 3) :=
  fun j => (walk K p a N j, 0)

theorem walk_a {n : ℕ} (K : ℝ) (p : Config n) (a : Fin n) (N : ℝ) :
    walk K p a N a = ray K (p a) N := by simp [walk]

theorem walk_ne {n : ℕ} (K : ℝ) (p : Config n) {a j : Fin n} (N : ℝ) (h : j ≠ a) :
    walk K p a N j = p j := by simp [walk, h]

theorem ray_before {K : ℝ} (hK : 1 ≤ K) {A x : P} (h : Before A x) {N : ℝ} (hN : 0 ≤ N) :
    Before (ray K A N) x := by
  unfold Before
  rw [ray_0, ray_1]
  rcases h with h | ⟨h, h'⟩
  · left; nlinarith
  · rcases hN.eq_or_lt with rfl | hN
    · right; constructor <;> linarith
    · left; nlinarith

theorem not_leadSeen_snp {n : ℕ} (K : ℝ) (p : Config n) (a : Fin n) (N : ℝ) (Fr : Frame)
    (i : Fin n) : ¬ LeadSeen (vw Fr (snp K p a N) i) := by
  rw [leadSeen_iff]
  rintro (h | ⟨j, -, -, h⟩) <;> exact absurd h (by simp [snp])

/-- The robots that are not the first one stay during the election. -/
theorem rule3_snp_ne {n : ℕ} {F : Multiset P} (hF : 2 < F.card) {K : ℝ} (hK : 1 ≤ K)
    {p : Config n} {a : Fin n} (hlow : ∀ j, j ≠ a → Before (p a) (p j)) {Fr : Frame}
    (hR : Fr.R = 1) {N : ℝ} (hN : 0 ≤ N) {j : Fin n} (hj : j ≠ a) :
    rule3 F (vw Fr (snp K p a N) j) = (0, Fr.toLocal (p j)) := by
  have h := rule3_later hF hR (snp K p a N) j a rfl (not_leadSeen_snp K p a N Fr j) (by
    show Before (walk K p a N a) (walk K p a N j)
    rw [walk_a, walk_ne K p N hj]
    exact ray_before hK (hlow j hj) hN)
  rw [h]
  show (0, Fr.toLocal (walk K p a N j)) = _
  rw [walk_ne K p N hj]

/-- **The first robot** takes the colour `1` when all the others are in its cone, and otherwise
walks on by at least the distance it has walked. -/
theorem rule3_snp_a {n : ℕ} {F : Multiset P} (hF : 2 < F.card)
    {p : Config n} {a b : Fin n} (hba : b ≠ a) (hlow : ∀ j, j ≠ a → Before (p a) (p j)) {Fr : Frame}
    (hR : Fr.R = 1) {N : ℝ} (hN : 0 ≤ N) :
    (rule3 F (vw Fr (snp (shiftH F + 3) p a N) a) =
        (1, Fr.toLocal (ray (shiftH F + 3) (p a) N)) ∧
      ∀ j, j ≠ a → InCone (shiftH F) (ray (shiftH F + 3) (p a) N) (p j)) ∨
    ((¬ ∀ j, j ≠ a → InCone (shiftH F) (ray (shiftH F + 3) (p a) N) (p j)) ∧
      ∃ G, 0 < G ∧ N ≤ G ∧ rule3 F (vw Fr (snp (shiftH F + 3) p a N) a) =
        (0, Fr.toLocal (ray (shiftH F + 3) (p a) (N + G)))) := by
  have hH := shiftH_ge_five F
  set K := shiftH F + 3 with hKdef
  have hK : 1 ≤ K := by linarith
  set cf := snp K p a N with hcf
  have hca : (cf a).1 = ray K (p a) N := walk_a K p a N
  have hcj : ∀ j, j ≠ a → (cf j).1 = p j := fun j hj => walk_ne K p N hj
  have hbef : ∀ j, j ≠ a → Before (ray K (p a) N) (p j) := fun j hj =>
    ray_before hK (hlow j hj) hN
  have hne : ∀ j, j ≠ a → (cf j).1 ≠ (cf a).1 := by
    intro j hj h
    have := hbef j hj
    rw [← hcj j hj, h, hca] at this
    rcases this with h | ⟨-, h⟩ <;> exact lt_irrefl _ h
  have hown : (vw Fr cf a).own = Fr.toLocal (ray K (p a) N) := by
    show Fr.toLocal (cf a).1 = _; rw [hca]
  rw [rule3_noLead hF (not_leadSeen_snp K p a N Fr a) rfl]
  have h1 : ∀ q ∈ others (vw Fr cf a), Before (vw Fr cf a).own q := by
    intro q hq
    obtain ⟨j, hj, -, rfl, -⟩ := mem_others hq
    rw [hown, before_local hR, hcj j hj]
    exact hbef j hj
  have h2 : (∀ q ∈ others (vw Fr cf a), InCone (shiftH F) (vw Fr cf a).own q) ↔
      ∀ j, j ≠ a → InCone (shiftH F) (ray K (p a) N) (p j) := by
    constructor
    · intro h j hj
      obtain ⟨l, β, hl, hs, hcl, hβ, -, hc⟩ := toward cf a j (hne j hj)
      have h3 := h _ (others_mem hl hs hcl)
      rw [hown, inCone_local hR] at h3
      have e0 := hc 0
      have e1 := hc 1
      rw [hca, hcj j hj] at e0 e1
      obtain ⟨g0, g1, g2⟩ := h3
      refine ⟨?_, ?_, ?_⟩
      · have : 0 < β * (p j 0 - ray K (p a) N 0) := by linarith
        have := (mul_pos_iff_of_pos_left hβ).1 this
        linarith
      · have : 0 < β * (p j 1 - ray K (p a) N 1) := by linarith
        have := (mul_pos_iff_of_pos_left hβ).1 this
        linarith
      · rw [e0, e1, mul_assoc] at g2
        exact (mul_lt_mul_iff_right₀ hβ).1 g2
    · intro h q hq
      obtain ⟨j, hj, -, rfl, -⟩ := mem_others hq
      rw [hown, inCone_local hR, hcj j hj]
      exact h j hj
  unfold lowRule
  rw [ite_eq_left h1]
  by_cases h3 : ∀ j, j ≠ a → InCone (shiftH F) (ray K (p a) N) (p j)
  · left
    rw [ite_eq_left (h2.2 h3), hown]
    exact ⟨rfl, h3⟩
  · right
    refine ⟨h3, spread (vw Fr cf a) / Fr.scale, ?_⟩
    have hs := Fr.scale_pos
    obtain ⟨l, β, hl, hsee, hcl, -, -, -⟩ := toward cf a b (hne b hba)
    have hterm : |(Fr.toLocal (cf l).1) 0 - (vw Fr cf a).own 0| +
        |(Fr.toLocal (cf l).1) 1 - (vw Fr cf a).own 1| ≤ spread (vw Fr cf a) :=
      Finset.single_le_sum (f := fun q : P => |q 0 - (vw Fr cf a).own 0| +
        |q 1 - (vw Fr cf a).own 1|) (fun q _ => by positivity) (others_mem hl hsee hcl)
    rw [hown, hcj l hl, cl0 hR, cl0 hR, cl1 hR, cl1 hR,
      show Fr.scale * (p l 0 - Fr.origin 0) - Fr.scale * (ray K (p a) N 0 - Fr.origin 0) =
        Fr.scale * (p l 0 - ray K (p a) N 0) by ring,
      show Fr.scale * (p l 1 - Fr.origin 1) - Fr.scale * (ray K (p a) N 1 - Fr.origin 1) =
        Fr.scale * (p l 1 - ray K (p a) N 1) by ring, abs_mul, abs_mul, abs_of_pos hs,
      ← mul_add] at hterm
    have hge : |p l 0 - ray K (p a) N 0| + |p l 1 - ray K (p a) N 1| ≤
        spread (vw Fr cf a) / Fr.scale := by
      rw [le_div_iff₀ hs]; linarith
    refine ⟨?_, ?_, ?_⟩
    · refine lt_of_lt_of_le ?_ hge
      rcases hbef l hl with h | ⟨-, h⟩
      · have := abs_pos.2 (sub_pos.2 h).ne'
        have := abs_nonneg (p l 0 - ray K (p a) N 0)
        linarith
      · have := abs_pos.2 (sub_pos.2 h).ne'
        have := abs_nonneg (p l 1 - ray K (p a) N 1)
        linarith
    · refine le_trans ?_ hge
      have e1 := le_abs_self (p l 1 - ray K (p a) N 1)
      rw [ray_1] at e1 ⊢
      have := abs_nonneg (p l 0 - ray K (p a) N 0)
      have h4 : p a 1 ≤ p l 1 := by
        rcases hlow l hl with h | ⟨h, -⟩ <;> linarith
      nlinarith
    · rw [ite_eq_right (fun h => h3 (h2.1 h)), hown]
      refine Prod.ext rfl ?_
      ext d
      have hsg : Fr.scale * (spread (vw Fr cf a) / Fr.scale) = spread (vw Fr cf a) :=
        mul_div_cancel₀ _ hs.ne'
      fin_cases d
      · show (!₂[_, _] : P) 0 = (Fr.toLocal (ray K (p a) (N + spread (vw Fr cf a) / Fr.scale))) 0
        rw [pt2_zero, cl0 hR, cl0 hR, ray_0, ray_0]
        linear_combination hsg
      · show (!₂[_, _] : P) 1 = (Fr.toLocal (ray K (p a) (N + spread (vw Fr cf a) / Fr.scale))) 1
        rw [pt2_one, cl1 hR, cl1 hR, ray_1, ray_1]
        linear_combination K * hsg

/-- Far enough on its way, the first robot has all the others in its cone. -/
theorem far_inCone {n : ℕ} (F : Multiset P) (p : Config n) (a : Fin n) :
    ∃ B : ℝ, ∀ N, B ≤ N → ∀ j, InCone (shiftH F) (ray (shiftH F + 3) (p a) N) (p j) := by
  have hH := shiftH_ge_five F
  refine ⟨1 + ∑ j, (shiftH F + 3) * (|p j 0 - p a 0| + |p j 1 - p a 1|), fun N hN j => ?_⟩
  have h1 : (shiftH F + 3) * (|p j 0 - p a 0| + |p j 1 - p a 1|) ≤
      ∑ j, (shiftH F + 3) * (|p j 0 - p a 0| + |p j 1 - p a 1|) :=
    Finset.single_le_sum (f := fun j => (shiftH F + 3) * (|p j 0 - p a 0| + |p j 1 - p a 1|))
      (fun j _ => by positivity) (Finset.mem_univ j)
  have a0 := abs_nonneg (p j 0 - p a 0)
  have a1 := abs_nonneg (p j 1 - p a 1)
  have b0 := neg_abs_le (p j 0 - p a 0)
  have b1 := neg_abs_le (p j 1 - p a 1)
  have c0 := le_abs_self (p j 0 - p a 0)
  have hN' : 1 + (shiftH F + 3) * (|p j 0 - p a 0| + |p j 1 - p a 1|) ≤ N := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [ray_0]; nlinarith
  · rw [ray_1]
    have d0 : |p j 0 - p a 0| + |p j 1 - p a 1| + 1 ≤ N := by nlinarith
    nlinarith
  · rw [ray_0, ray_1]
    have d0 := mul_le_mul_of_nonneg_right c0 (show 0 ≤ shiftH F + 2 by linarith)
    have d1 := mul_nonneg a1 (show 0 ≤ shiftH F + 2 by linarith)
    nlinarith

/-! ## One robot across an event -/

/-- What an event does to one robot, by the phase of that robot (rigid moves). -/
theorem robot_step {n : ℕ} {L : Type} [DecidableEq L]
    {sight : Config n → Fin n → Fin n → Prop} (rule : LightView .none L n → L × P)
    (g : GS n L) (fr : Fin n → Frame) (tr : Fin n → ℝ) (e : Ev n P) (j : Fin n) :
    let g' := gstep .unlimited sight .rigid rule g fr tr e
    (g'.pos j = g.pos j ∧ g'.lt j = g.lt j ∧ g'.ph j = g.ph j ∧
        (e = .compute j → ∀ Fr τ cf, g.ph j ≠ .looked Fr τ cf)) ∨
    (g.ph j = .idle ∧ g'.pos j = g.pos j ∧ g'.lt j = g.lt j ∧
        g'.ph j = .looked (fr j) (tr j) (cur g)) ∨
    (∃ Fr τ cf, g.ph j = .looked Fr τ cf ∧ g'.pos j = g.pos j ∧
        g'.lt j = (rule (oview .unlimited sight Fr cf j)).1 ∧
        g'.ph j = .moving (Fr.toGlobal (rule (oview .unlimited sight Fr cf j)).2)) ∨
    (∃ y, g.ph j = .moving y ∧ g'.pos j ∈ segment ℝ (g.pos j) y ∧ g'.lt j = g.lt j ∧
        g'.ph j = .moving y) ∨
    (∃ y, g.ph j = .moving y ∧ g'.pos j = y ∧ g'.lt j = g.lt j ∧ g'.ph j = .idle) := by
  intro g'
  rcases e with _ | i | i | ⟨i, q⟩ | i
  · exact Or.inl ⟨rfl, rfl, rfl, fun h => by cases h⟩
  · by_cases hij : j = i
    · subst hij
      cases hp : g.ph j with
      | idle => right; left; simp [g', gstep, hp]
      | looked Fr τ cf => left; simp [g', gstep, hp]
      | moving y => left; simp [g', gstep, hp]
    · left; cases hp : g.ph i <;> simp [g', gstep, hp, Function.update_of_ne hij]
  · by_cases hij : j = i
    · subst hij
      cases hp : g.ph j with
      | idle => left; simp [g', gstep, hp]
      | looked Fr τ cf => right; right; left; exact ⟨Fr, τ, cf, rfl, by simp [g', gstep, hp, moveTo]⟩
      | moving y => left; simp [g', gstep, hp]
    · left
      have hne : ¬ (Ev.compute i : Ev n P) = .compute j := fun h => hij (by cases h; rfl)
      cases hp : g.ph i <;> simp [g', gstep, hp, Function.update_of_ne hij, Ne.symm hij]
  · by_cases hij : j = i
    · subst hij
      cases hp : g.ph j with
      | idle => left; simp [g', gstep, hp]
      | looked Fr τ cf => left; simp [g', gstep, hp]
      | moving y =>
        by_cases hq : q ∈ segment ℝ (g.pos j) y
        · right; right; right; left; exact ⟨y, rfl, by simp [g', gstep, hp, hq]⟩
        · left; simp [g', gstep, hp, hq]
    · left
      cases hp : g.ph i <;> simp [g', gstep, hp]
      split_ifs <;> simp [Function.update_of_ne hij]
  · by_cases hij : j = i
    · subst hij
      cases hp : g.ph j with
      | idle => left; simp [g', gstep, hp]
      | looked Fr τ cf => left; simp [g', gstep, hp]
      | moving y => right; right; right; right; exact ⟨y, rfl, by simp [g', gstep, hp]⟩
    · left; cases hp : g.ph i <;> simp [g', gstep, hp, Function.update_of_ne hij]

/-! ## The election ends -/

/-- The phases of a robot that stays during the election. -/
def StayPh {n : ℕ} (K : ℝ) (p : Config n) (a j : Fin n) : GPh n (Fin 3) → Prop
  | .idle => True
  | .moving y => y = p j
  | .looked Fr _ cf => Fr.R = 1 ∧ ∃ N, 0 ≤ N ∧ cf = snp K p a N

/-- The robots other than the first one have not moved and keep the light `0`. -/
def StayInv {n : ℕ} (K : ℝ) (p : Config n) (a : Fin n) (g : GS n (Fin 3)) : Prop :=
  ∀ j, j ≠ a → g.pos j = p j ∧ g.lt j = 0 ∧ StayPh K p a j (g.ph j)

/-- The first robot is on its way, at distance `N`; its walk ends at distance `M` or more. -/
def WalkPh {n : ℕ} (K : ℝ) (p : Config n) (a : Fin n) (M N : ℝ) : GPh n (Fin 3) → Prop
  | .idle => M ≤ N
  | .moving y => ∃ N', N ≤ N' ∧ M ≤ N' ∧ y = ray K (p a) N'
  | .looked Fr _ cf => M ≤ N ∧ Fr.R = 1 ∧ cf = snp K p a N

/-- The light, the place and the phase of the first robot during its walk. -/
def WalkInv {n : ℕ} (K : ℝ) (p : Config n) (a : Fin n) (M : ℝ) (g : GS n (Fin 3)) : Prop :=
  g.lt a = 0 ∧ ∃ N, 0 ≤ N ∧ g.pos a = ray K (p a) N ∧ WalkPh K p a M N (g.ph a)

/-- The first robot has just taken the colour `1`, and the others are in its cone. -/
def Elected {n : ℕ} (F : Multiset P) (p : Config n) (a : Fin n) (g : GS n (Fin 3)) : Prop :=
  g.lt a = 1 ∧ ∃ N, 0 ≤ N ∧ g.pos a = ray (shiftH F + 3) (p a) N ∧ g.ph a = .moving (g.pos a) ∧
    ∀ j, j ≠ a → InCone (shiftH F) (g.pos a) (p j)

theorem WalkInv.mono {n : ℕ} {K : ℝ} {p : Config n} {a : Fin n} {M M' : ℝ} (h : M' ≤ M)
    {g : GS n (Fin 3)} (hg : WalkInv K p a M g) : WalkInv K p a M' g := by
  obtain ⟨h0, N, hN, hp, hph⟩ := hg
  refine ⟨h0, N, hN, hp, ?_⟩
  cases hc : g.ph a with
  | idle => rw [hc] at hph; exact h.trans hph
  | looked Fr τ cf => rw [hc] at hph; exact ⟨h.trans hph.1, hph.2⟩
  | moving y =>
    rw [hc] at hph
    obtain ⟨N', h1, h2, h3⟩ := hph
    exact ⟨N', h1, h.trans h2, h3⟩

theorem cur_eq_snp {n : ℕ} {K : ℝ} {p : Config n} {a : Fin n} {g : GS n (Fin 3)}
    (hS : StayInv K p a g) (h0 : g.lt a = 0) {N : ℝ} (hN : g.pos a = ray K (p a) N) :
    cur g = snp K p a N := by
  funext j
  by_cases hj : j = a
  · subst hj; simp [cur, snp, walk, h0, hN]
  · simp [cur, snp, walk, hj, (hS j hj).1, (hS j hj).2.1]

theorem stay_step {n : ℕ} {F : Multiset P} (hF : 2 < F.card) {p : Config n} {a : Fin n}
    (hlow : ∀ j, j ≠ a → Before (p a) (p j)) {M : ℝ} {g : GS n (Fin 3)}
    (hS : StayInv (shiftH F + 3) p a g) (hW : WalkInv (shiftH F + 3) p a M g)
    {fr : Fin n → Frame} (hfr : ∀ i, (fr i).R = 1) (tr : Fin n → ℝ) (e : Ev n P) :
    StayInv (shiftH F + 3) p a (gstep .unlimited (opaqueSight n) .rigid (rule3 F) g fr tr e) := by
  have hK : 1 ≤ shiftH F + 3 := by linarith [shiftH_ge_five F]
  intro j hj
  obtain ⟨hp, hl, hph⟩ := hS j hj
  obtain ⟨h0, N, hN, hpa, -⟩ := hW
  rcases robot_step (sight := opaqueSight n) (rule3 F) g fr tr e j with ⟨h1, h2, h3, -⟩ | ⟨-, h1, h2, h3⟩ |
    ⟨Fr, τ, cf, hc, h1, h2, h3⟩ | ⟨y, hc, h1, h2, h3⟩ | ⟨y, hc, h1, h2, h3⟩
  · rw [h1, h2, h3]; exact ⟨hp, hl, hph⟩
  · rw [h1, h2, h3]
    exact ⟨hp, hl, hfr j, N, hN, cur_eq_snp hS h0 hpa⟩
  · rw [hc] at hph
    obtain ⟨hR, N', hN', rfl⟩ := hph
    rw [rule3_snp_ne hF hK hlow hR hN' hj] at h2 h3
    rw [h1, h2, h3]
    exact ⟨hp, rfl, Fr.toGlobal_toLocal _⟩
  · rw [hc] at hph
    rw [show y = p j from hph, hp, segment_same] at h1
    rw [h2, h3, show _ = p j from h1]
    exact ⟨rfl, hl, hph⟩
  · rw [hc] at hph
    rw [h1, h2, h3]
    exact ⟨hph, hl, trivial⟩

theorem walk_compute {n : ℕ} {F : Multiset P} (hF : 2 < F.card) {p : Config n} {a b : Fin n}
    (hba : b ≠ a) (hlow : ∀ j, j ≠ a → Before (p a) (p j)) {M : ℝ} {g g' : GS n (Fin 3)}
    (hW : WalkInv (shiftH F + 3) p a M g) {Fr : Frame} {τ : ℝ} {cf : OSnap n (Fin 3)}
    (hc : g.ph a = .looked Fr τ cf) (h1 : g'.pos a = g.pos a)
    (h2 : g'.lt a = (rule3 F (vw Fr cf a)).1)
    (h3 : g'.ph a = .moving (Fr.toGlobal (rule3 F (vw Fr cf a)).2)) :
    Elected F p a g' ∨ ∃ N G, 0 ≤ N ∧ M ≤ N ∧ 0 < G ∧ N ≤ G ∧
      (¬ ∀ j, j ≠ a → InCone (shiftH F) (ray (shiftH F + 3) (p a) N) (p j)) ∧
      WalkInv (shiftH F + 3) p a (N + G) g' := by
  obtain ⟨h0, N, hN, hpa, hph⟩ := hW
  rw [hc] at hph
  obtain ⟨hM, hR, rfl⟩ := hph
  rcases rule3_snp_a hF hba hlow hR hN with ⟨he, hcone⟩ | ⟨hcone, G, hG, hNG, he⟩
  · left
    rw [he, Fr.toGlobal_toLocal] at h3
    rw [he] at h2
    refine ⟨h2, N, hN, h1.trans hpa, ?_, ?_⟩
    · rw [h3, h1, hpa]
    · rw [h1, hpa]; exact hcone
  · right
    rw [he, Fr.toGlobal_toLocal] at h3
    rw [he] at h2
    refine ⟨N, G, hN, hM, hG, hNG, hcone, h2, N, hN, h1.trans hpa, ?_⟩
    rw [h3]
    exact ⟨N + G, by linarith, le_rfl, rfl⟩

theorem ray_segment {K : ℝ} {A z : P} {N N' : ℝ} (h : N ≤ N')
    (hz : z ∈ segment ℝ (ray K A N) (ray K A N')) :
    ∃ N'', N ≤ N'' ∧ N'' ≤ N' ∧ z = ray K A N'' := by
  obtain ⟨β, h0, h1, hc⟩ := seg_coord hz
  refine ⟨N + β * (N' - N), by nlinarith, by nlinarith, ?_⟩
  ext d; fin_cases d
  · show z 0 = ray K A _ 0
    rw [hc 0, ray_0, ray_0, ray_0]; ring
  · show z 1 = ray K A _ 1
    rw [hc 1, ray_1, ray_1, ray_1]; ring

theorem walk_step {n : ℕ} {F : Multiset P} (hF : 2 < F.card) {p : Config n} {a b : Fin n}
    (hba : b ≠ a) (hlow : ∀ j, j ≠ a → Before (p a) (p j)) {M : ℝ} {g : GS n (Fin 3)}
    (hS : StayInv (shiftH F + 3) p a g) (hW : WalkInv (shiftH F + 3) p a M g)
    {fr : Fin n → Frame} (hfr : ∀ i, (fr i).R = 1) (tr : Fin n → ℝ) (e : Ev n P) :
    Elected F p a (gstep .unlimited (opaqueSight n) .rigid (rule3 F) g fr tr e) ∨
      WalkInv (shiftH F + 3) p a M
        (gstep .unlimited (opaqueSight n) .rigid (rule3 F) g fr tr e) := by
  rcases robot_step (sight := opaqueSight n) (rule3 F) g fr tr e a with ⟨h1, h2, h3, -⟩ | ⟨hc, h1, h2, h3⟩ |
    ⟨Fr, τ, cf, hc, h1, h2, h3⟩ | ⟨y, hc, h1, h2, h3⟩ | ⟨y, hc, h1, h2, h3⟩
  · right
    unfold WalkInv
    rw [h1, h2, h3]; exact hW
  · right
    obtain ⟨h0, N, hN, hpa, hph⟩ := hW
    rw [hc] at hph
    unfold WalkInv
    rw [h1, h2, h3]
    exact ⟨h0, N, hN, hpa, hph, hfr a, cur_eq_snp hS h0 hpa⟩
  · rcases walk_compute hF hba hlow hW hc h1 h2 h3 with h | ⟨N, G, hN, hM, hG, -, -, h⟩
    · exact Or.inl h
    · exact Or.inr (h.mono (by linarith))
  · right
    obtain ⟨h0, N, hN, hpa, hph⟩ := hW
    rw [hc] at hph
    obtain ⟨N', hNN, hM, rfl⟩ := hph
    rw [hpa] at h1
    obtain ⟨N'', g1, g2, g3⟩ := ray_segment hNN h1
    unfold WalkInv
    rw [g3, h2, h3]
    exact ⟨h0, N'', hN.trans g1, rfl, N', g2, hM, rfl⟩
  · right
    obtain ⟨h0, N, hN, hpa, hph⟩ := hW
    rw [hc] at hph
    obtain ⟨N', hNN, hM, rfl⟩ := hph
    unfold WalkInv
    rw [h1, h2, h3]
    exact ⟨h0, N', hN.trans hNN, rfl, hM⟩

/-- **The election ends**: the first robot takes the colour `1` with all the others in its cone,
and no other robot has moved. -/
theorem elected {n : ℕ} {F : Multiset P} (hF : 2 < F.card) {p : Config n} {a b : Fin n}
    (hba : b ≠ a) (hlow : ∀ j, j ≠ a → Before (p a) (p j))
    {g : ℕ → GS n (Fin 3)} {fr : ℕ → Fin n → Frame} {tr : ℕ → Fin n → ℝ} {ev : ℕ → Ev n P}
    (hrun : IsRun .unlimited (opaqueSight n) .rigid (rule3 F) g fr tr ev)
    (hfr : ∀ t i, (fr t i).R = 1) (h0 : g 0 = ⟨p, fun _ => 0, fun _ => .idle⟩) :
    ∃ t, Elected F p a (g t) ∧ StayInv (shiftH F + 3) p a (g t) := by
  by_contra hno
  push Not at hno
  have hstart : StayInv (shiftH F + 3) p a (g 0) ∧ WalkInv (shiftH F + 3) p a 0 (g 0) := by
    rw [h0]
    exact ⟨fun j _ => ⟨rfl, rfl, trivial⟩, rfl, 0, le_rfl, (ray_zero _ _).symm, le_rfl⟩
  have hstep : ∀ t M, StayInv (shiftH F + 3) p a (g t) → WalkInv (shiftH F + 3) p a M (g t) →
      StayInv (shiftH F + 3) p a (g (t + 1)) ∧ WalkInv (shiftH F + 3) p a M (g (t + 1)) := by
    intro t M hS hW
    have h1 := stay_step hF hlow hS hW (hfr t) (tr t) (ev t)
    have h2 := walk_step hF hba hlow hS hW (hfr t) (tr t) (ev t)
    rw [← hrun.step t] at h1 h2
    exact ⟨h1, h2.resolve_left fun h => hno _ h h1⟩
  have hfwd : ∀ M s t, StayInv (shiftH F + 3) p a (g t) → WalkInv (shiftH F + 3) p a M (g t) →
      StayInv (shiftH F + 3) p a (g (t + s)) ∧ WalkInv (shiftH F + 3) p a M (g (t + s)) := by
    intro M s t hS hW
    induction s with
    | zero => exact ⟨hS, hW⟩
    | succ s ih => exact hstep _ M ih.1 ih.2
  have hjump : ∀ t M, StayInv (shiftH F + 3) p a (g t) → WalkInv (shiftH F + 3) p a M (g t) →
      ∃ t' N G, 0 ≤ N ∧ M ≤ N ∧ 0 < G ∧ N ≤ G ∧
      (¬ ∀ j, j ≠ a → InCone (shiftH F) (ray (shiftH F + 3) (p a) N) (p j)) ∧
      StayInv (shiftH F + 3) p a (g t') ∧ WalkInv (shiftH F + 3) p a (N + G) (g t') := by
    intro t M hS hW
    obtain ⟨l, c, hl, hlc, hph, hev⟩ := activity hrun a t
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ c by omega)
    obtain ⟨hS', hW'⟩ := hfwd M s t hS hW
    have hS'' := (hstep _ M hS' hW').1
    rcases walk_compute (g' := g (t + s + 1)) hF hba hlow hW' hph
      (by rw [hrun.step, hev]; simp [gstep, hph]) (light_after hrun hph hev)
      (target_after hrun hph hev) with h | ⟨N, G, h1, h2, h3, h4, h5, h6⟩
    · exact absurd hS'' (hno _ h)
    · exact ⟨_, N, G, h1, h2, h3, h4, h5, hS'', h6⟩
  obtain ⟨t₁, N₁, ε, hN₁, -, hε, -, -, hS₁, hW₁⟩ := hjump 0 0 hstart.1 hstart.2
  have hgrow : ∀ k : ℕ, ∃ t, StayInv (shiftH F + 3) p a (g t) ∧
      WalkInv (shiftH F + 3) p a (ε + k * ε) (g t) := by
    intro k
    induction k with
    | zero => exact ⟨t₁, hS₁, hW₁.mono (by simp [hN₁])⟩
    | succ k ih =>
      obtain ⟨t, hS, hW⟩ := ih
      obtain ⟨t', N, G, h1, h2, h3, h4, -, h6, h7⟩ := hjump t _ hS hW
      refine ⟨t', h6, h7.mono ?_⟩
      push_cast
      have : 0 ≤ (k : ℝ) * ε := by positivity
      nlinarith
  obtain ⟨B, hB⟩ := far_inCone F p a
  obtain ⟨k, hk⟩ := exists_nat_ge (B / ε)
  obtain ⟨t, hS, hW⟩ := hgrow k
  obtain ⟨-, N, -, -, h2, -, -, h5, -⟩ := hjump t _ hS hW
  refine h5 fun j _ => hB N ?_ j
  have := (div_le_iff₀ hε).1 hk
  linarith

/-! ## The three-colour run follows a six-colour run -/

/-- Two phases that go on in the same way: a held *Look* has the same frame and gives the same
answer up to the code of the colours. -/
def PhRel {n : ℕ} (r3 : CView n → Fin 3 × P) (r6 : Rule n) (i : Fin n) :
    GPh n (Fin 3) → GPh n (Fin 6) → Prop
  | .idle, .idle => True
  | .moving y, .moving y' => y = y'
  | .looked Fr _ cf, .looked Fr' _ cf' => Fr = Fr' ∧
      (r3 (vw Fr cf i)).1 = enc (r6 (oview .unlimited (opaqueSight n) Fr cf' i)).1 ∧
      (r3 (vw Fr cf i)).2 = (r6 (oview .unlimited (opaqueSight n) Fr cf' i)).2
  | _, _ => False

/-- The three-colour state `g3` codes the six-colour state `g6`. -/
structure Rel {n : ℕ} (r3 : CView n → Fin 3 × P) (r6 : Rule n) (g3 : GS n (Fin 3))
    (g6 : GS n (Fin 6)) : Prop where
  pos : g3.pos = g6.pos
  lt : ∀ i, g3.lt i = enc (g6.lt i)
  ph : ∀ i, PhRel r3 r6 i (g3.ph i) (g6.ph i)

/-- The two rules agree on the current snapshot, for robot `i` in the frame `Fr`. -/
def Agree {n : ℕ} (r3 : CView n → Fin 3 × P) (r6 : Rule n) (g6 : GS n (Fin 6)) (Fr : Frame)
    (i : Fin n) : Prop :=
  r3 (vw Fr (fun j => (g6.pos j, enc (g6.lt j))) i) =
    (enc (r6 (oview .unlimited (opaqueSight n) Fr (cur g6) i)).1,
      (r6 (oview .unlimited (opaqueSight n) Fr (cur g6) i)).2)

theorem Rel.cur_eq {n : ℕ} {r3 : CView n → Fin 3 × P} {r6 : Rule n} {g3 : GS n (Fin 3)}
    {g6 : GS n (Fin 6)} (h : Rel r3 r6 g3 g6) :
    cur g3 = fun j => (g6.pos j, enc (g6.lt j)) := by
  funext j; simp [cur, h.pos, h.lt j]

theorem Rel.step {n : ℕ} {r3 : CView n → Fin 3 × P} {r6 : Rule n} {g3 : GS n (Fin 3)}
    {g6 : GS n (Fin 6)} (h : Rel r3 r6 g3 g6) (fr : Fin n → Frame) (tr : Fin n → ℝ) (e : Ev n P)
    (hag : ∀ i, g6.ph i = .idle → Agree r3 r6 g6 (fr i) i) :
    Rel r3 r6 (gstep .unlimited (opaqueSight n) .rigid r3 g3 fr tr e)
      (gstep .unlimited (opaqueSight n) .rigid r6 g6 fr tr e) := by
  rcases e with _ | i | i | ⟨i, q⟩ | i
  · exact h
  · have hi := h.ph i
    cases h3 : g3.ph i <;> cases h6 : g6.ph i <;> rw [h3, h6] at hi <;>
      first
      | exact absurd hi id
      | skip
    · simp only [gstep, h3, h6]
      refine ⟨h.pos, h.lt, fun j => ?_⟩
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self]
        have := hag j h6
        unfold Agree at this
        rw [h.cur_eq]
        exact ⟨rfl, by rw [this], by rw [this]⟩
      · simp only [Function.update_of_ne hj]; exact h.ph j
    · simpa only [gstep, h3, h6] using h
    · simpa only [gstep, h3, h6] using h
  · have hi := h.ph i
    cases h3 : g3.ph i <;> cases h6 : g6.ph i <;> rw [h3, h6] at hi <;>
      first
      | exact absurd hi id
      | skip
    · simpa only [gstep, h3, h6] using h
    · simp only [gstep, h3, h6]
      obtain ⟨rfl, h1, h2⟩ := hi
      refine ⟨h.pos, fun j => ?_, fun j => ?_⟩
      · by_cases hj : j = i
        · subst hj; simp only [Function.update_self]; exact h1
        · simp only [Function.update_of_ne hj]; exact h.lt j
      · by_cases hj : j = i
        · subst hj
          simp only [Function.update_self, moveTo]
          show Frame.toGlobal _ _ = Frame.toGlobal _ _
          rw [← h2]
        · simp only [Function.update_of_ne hj]; exact h.ph j
    · simpa only [gstep, h3, h6] using h
  · have hi := h.ph i
    cases h3 : g3.ph i <;> cases h6 : g6.ph i <;> rw [h3, h6] at hi <;>
      first
      | exact absurd hi id
      | skip
    · simpa only [gstep, h3, h6] using h
    · simpa only [gstep, h3, h6] using h
    · obtain rfl : _ = _ := hi
      simp only [gstep, h3, h6, h.pos]
      split_ifs
      · exact ⟨rfl, h.lt, h.ph⟩
      · exact h
  · have hi := h.ph i
    cases h3 : g3.ph i <;> cases h6 : g6.ph i <;> rw [h3, h6] at hi <;>
      first
      | exact absurd hi id
      | skip
    · simpa only [gstep, h3, h6] using h
    · simpa only [gstep, h3, h6] using h
    · obtain rfl : _ = _ := hi
      simp only [gstep, h3, h6]
      refine ⟨by rw [h.pos], h.lt, fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self]; trivial
      · simp only [Function.update_of_ne hj]; exact h.ph j

/-- The six-colour run with the same events. -/
def shadow {n : ℕ} (r6 : Rule n) (g0 : GS n (Fin 6)) (fr : ℕ → Fin n → Frame)
    (tr : ℕ → Fin n → ℝ) (ev : ℕ → Ev n P) : ℕ → GS n (Fin 6)
  | 0 => g0
  | t + 1 => gstep .unlimited (opaqueSight n) .rigid r6 (shadow r6 g0 fr tr ev t) (fr t) (tr t)
      (ev t)

/-- If the rules agree along the six-colour run, the two runs stay related and the six-colour run
is fair. -/
theorem shadow_run {n : ℕ} {r3 : CView n → Fin 3 × P} {r6 : Rule n}
    {g : ℕ → GS n (Fin 3)} {fr : ℕ → Fin n → Frame} {tr : ℕ → Fin n → ℝ} {ev : ℕ → Ev n P}
    (hrun : IsRun .unlimited (opaqueSight n) .rigid r3 g fr tr ev) {g0 : GS n (Fin 6)}
    (h0 : Rel r3 r6 (g 0) g0)
    (hag : ∀ t i, (shadow r6 g0 fr tr ev t).ph i = .idle →
      Agree r3 r6 (shadow r6 g0 fr tr ev t) (fr t i) i) :
    (∀ t, Rel r3 r6 (g t) (shadow r6 g0 fr tr ev t)) ∧
      OpaqueRun r6 (shadow r6 g0 fr tr ev) fr tr ev := by
  have hrel : ∀ t, Rel r3 r6 (g t) (shadow r6 g0 fr tr ev t) := by
    intro t
    induction t with
    | zero => exact h0
    | succ t ih => rw [hrun.step t]; exact ih.step _ _ _ (hag t)
  refine ⟨hrel, fun t => rfl, fun i T => ?_⟩
  obtain ⟨t, ht, he, y, hy⟩ := hrun.fair i T
  refine ⟨t, ht, he, ?_⟩
  have := (hrel t).ph i
  rw [hy] at this
  cases h6 : (shadow r6 g0 fr tr ev t).ph i with
  | idle => rw [h6] at this; exact absurd this id
  | looked Fr τ cf => rw [h6] at this; exact absurd this id
  | moving y' => exact ⟨y', rfl⟩

/-! ## The two rules agree during the formation -/

theorem enc_dec (A p : P) (c : Fin 3) : enc (dec A p c) = c := by
  unfold dec enc
  fin_cases c
  · simp
  · simp; decide
  · by_cases h : p 0 < A 0 <;> simp [h] <;> decide

theorem enc_eq_one {c : Fin 6} : enc c = 1 ↔ c = leader := by
  revert c; unfold enc; decide

theorem enc_eq_zero {c : Fin 6} : enc c = 0 ↔ c = off := by
  revert c; unfold enc; decide

theorem dec_local {Fr : Frame} (hR : Fr.R = 1) (A p : P) (c : Fin 3) :
    dec (Fr.toLocal A) (Fr.toLocal p) c = dec A p c := by
  have : (Fr.toLocal p) 0 < (Fr.toLocal A) 0 ↔ p 0 < A 0 := by
    rw [cl0 hR, cl0 hR, mul_lt_mul_iff_right₀ Fr.scale_pos, sub_lt_sub_iff_right]
  unfold dec
  simp only [this]

/-- The six-colour rule of the formation phase; its second phase never runs. -/
abbrev r6 (F : Multiset P) : Rule F.card := runRule (fun _ v => stay v) formRule_Formation F

section Form

variable {F : Multiset P} (C : FormCtx F)

/-- The colour that robot `j` of the state `g` is read with. -/
def rd (g : GS F.card (Fin 6)) (j : Fin F.card) : Fin 6 := dec C.A (g.pos j) (enc (g.lt j))

/-- The snapshot with the colours that are read. -/
def rdc (g : GS F.card (Fin 6)) : OSnap F.card (Fin 6) := fun j => (g.pos j, rd C g j)

/-- The coded snapshot. -/
def codc (g : GS F.card (Fin 6)) : OSnap F.card (Fin 3) := fun j => (g.pos j, enc (g.lt j))

theorem rd_eq_leader {g : GS F.card (Fin 6)} {j : Fin F.card} :
    rd C g j = leader ↔ g.lt j = leader := by
  rw [← enc_eq_one, ← enc_eq_one, rd, enc_dec]

theorem rd_eq_off {g : GS F.card (Fin 6)} {j : Fin F.card} : rd C g j = off ↔ g.lt j = off := by
  rw [← enc_eq_zero, ← enc_eq_zero, rd, enc_dec]

theorem view_ext {v w : OView 0} (h1 : v.own = w.own) (h2 : v.seen = w.seen)
    (h3 : v.ownLight = w.ownLight) (h4 : v.othersLights = w.othersLights) : v = w := by
  cases v; cases w; simp only at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl

theorem decView_lights {Fr : Frame} (hR : Fr.R = 1) (g : GS F.card (Fin 6)) (i : Fin F.card)
    (x : P × Fin 6) :
    x ∈ (show Finset (P × Fin 3) from (vw Fr (codc g) i).othersLights).image
        (fun q => (q.1, dec (Fr.toLocal C.A) q.1 q.2)) ↔
      x ∈ (oview .unlimited (opaqueSight F.card) Fr (rdc C g) i).othersLights := by
  have key : ∀ j, ((Fr.toLocal (g.pos j), dec (Fr.toLocal C.A) (Fr.toLocal (g.pos j))
      (enc (g.lt j))) : P × Fin 6) = (Fr.toLocal (rdc C g j).1, (rdc C g j).2) := fun j =>
    Prod.ext rfl (dec_local hR C.A (g.pos j) (enc (g.lt j)))
  rw [mem_othersLights, Finset.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rcases (mem_othersLights _ _ _ _ _ _).1 hq with rfl | ⟨j, hj, rfl⟩
    · exact Or.inl (key i)
    · exact Or.inr ⟨j, hj, key j⟩
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨_, (mem_othersLights _ _ _ _ _ _).2 (Or.inl rfl), key i⟩
    · exact ⟨_, (mem_othersLights _ _ _ _ _ _).2 (Or.inr ⟨j, hj, rfl⟩), key j⟩

theorem decView_eq {Fr : Frame} (hR : Fr.R = 1) (g : GS F.card (Fin 6)) (i : Fin F.card) :
    decView (Fr.toLocal C.A) (vw Fr (codc g) i) =
      r0 (oview .unlimited (opaqueSight F.card) Fr (rdc C g) i) :=
  view_ext rfl rfl (congrArg some (dec_local hR C.A (g.pos i) (enc (g.lt i))))
    (Finset.ext (decView_lights C hR g i))

/-- What the state of a formation run gives about the leader. -/
structure HasLeader (g : GS F.card (Fin 6)) : Prop where
  pos : g.pos C.a = C.A
  lt : g.lt C.a = leader
  other : ∀ j, j ≠ C.a → g.lt j ≠ leader

variable {C}

theorem rule3_lead {Fr : Frame} (hFr : Fr.R = 1)
    {g : GS F.card (Fin 6)} (hL : HasLeader C g) {i : Fin F.card}
    (hs : LeadSeen (vw Fr (codc g) i)) :
    rule3 F (vw Fr (codc g) i) =
      (enc (formRule_Formation F (r0 (oview .unlimited (opaqueSight F.card) Fr (rdc C g) i))).1,
        (formRule_Formation F (r0 (oview .unlimited (opaqueSight F.card) Fr (rdc C g) i))).2) := by
  have hF := C.hF
  have hA : (Classical.choose hs).1 = Fr.toLocal C.A := by
    obtain ⟨hq, h1⟩ := Classical.choose_spec hs
    have key : ∀ j, enc (g.lt j) = 1 → Fr.toLocal (g.pos j) = Fr.toLocal C.A := by
      intro j hj
      by_cases hja : j = C.a
      · rw [hja, hL.pos]
      · exact absurd (enc_eq_one.1 hj) (hL.other j hja)
    rcases (mem_othersLights _ _ _ _ _ _).1 hq with h | ⟨j, -, h⟩
    · rw [h] at h1 ⊢; exact key _ h1
    · rw [h] at h1 ⊢; exact key _ h1
  unfold rule3
  rw [ite_eq_right (by omega), dite_eq_left hs, hA, decView_eq C hFr]

theorem leadSeen_colour {Fr : Frame} {g : GS F.card (Fin 6)} {i : Fin F.card} :
    LeadSeen (vw Fr (codc g) i) ↔
      hasColour (r0 (oview .unlimited (opaqueSight F.card) Fr (cur g) i)) leader := by
  rw [leadSeen_iff, hasColour_iff]
  constructor
  · rintro (h | ⟨j, h1, h2, h3⟩)
    · exact ⟨_, (mem_colPos _ _ _ _ _).2 (Or.inl ⟨rfl, enc_eq_one.1 h⟩)⟩
    · exact ⟨_, (mem_colPos _ _ _ _ _).2 (Or.inr ⟨j, h1, h2, rfl, enc_eq_one.1 h3⟩)⟩
  · rintro ⟨q, hq⟩
    rcases (mem_colPos _ _ _ _ _).1 hq with ⟨-, h⟩ | ⟨j, h1, h2, -, h3⟩
    · exact Or.inl (enc_eq_one.2 h)
    · exact Or.inr ⟨j, h1, h2, enc_eq_one.2 h3⟩

/-- The formation rule keeps a robot of colour `done` in place. -/
theorem form_done {v : OView 0} (h : v.ownLight = some done) :
    formRule_Formation F v = (done, v.own) := by
  unfold formRule_Formation
  rw [h, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
  simp [stay, h]

/-- **If every robot in sight is read with its own colour, the two rules agree.** -/
theorem agree_right {Fr : Frame} (hFr : Fr.R = 1) {g : GS F.card (Fin 6)} (hL : HasLeader C g)
    {i : Fin F.card} (hs : LeadSeen (vw Fr (codc g) i)) (hi : rd C g i = g.lt i)
    (hj : ∀ j, j ≠ i → SeesOpaque g.pos i j → rd C g j = g.lt j) :
    Agree (rule3 F) (r6 F) g Fr i := by
  have hv : oview .unlimited (opaqueSight F.card) Fr (rdc C g) i =
      oview .unlimited (opaqueSight F.card) Fr (cur g) i := by
    refine oview_congr ?_ rfl ?_
    · simp [rdc, cur, hi]
    · intro j hm
      have := (mem_inSight_unlimited _ i j).1 hm
      simp [rdc, cur, hj j this.1 this.2]
  unfold Agree r6
  show rule3 F (vw Fr (codc g) i) = _
  rw [rule3_lead hFr hL hs, hv]
  by_cases hd : g.lt i = done
  · rw [form_done (by show some _ = _; simp [cur, hd]),
      runRule_done _ _ _ _ _ _ (show (cur g i).2 = done from hd)]
    rfl
  · rw [runRule_hasLeader _ _ _ C.hF _ _ _ (show (cur g i).2 ≠ done from hd)
      (leadSeen_colour.1 hs)]

/-- When both rules leave the robot as it is, they agree. -/
theorem agree_stay {Fr : Frame} {g : GS F.card (Fin 6)} {i : Fin F.card}
    (h3 : rule3 F (vw Fr (codc g) i) = (enc (g.lt i), Fr.toLocal (g.pos i)))
    (h6 : r6 F (oview .unlimited (opaqueSight F.card) Fr (cur g) i) =
      (g.lt i, Fr.toLocal (g.pos i))) : Agree (rule3 F) (r6 F) g Fr i := by
  unfold Agree
  rw [show (fun j => (g.pos j, enc (g.lt j))) = codc g from rfl, h3, h6]

/-- A robot that sees no leader stays, under the three-colour rule. -/
theorem rule3_hidden (hF : 2 < F.card) {Fr : Frame} (hFr : Fr.R = 1) {g : GS F.card (Fin 6)} {i : Fin F.card}
    (hs : ¬ LeadSeen (vw Fr (codc g) i))
    (ho : g.lt i = off → ∃ a, Before (g.pos a) (g.pos i)) :
    rule3 F (vw Fr (codc g) i) = (enc (g.lt i), Fr.toLocal (g.pos i)) := by
  by_cases h : g.lt i = off
  · obtain ⟨a, ha⟩ := ho h
    rw [rule3_later hF hFr (codc g) i a (enc_eq_zero.2 h) hs ha, h]
    rfl
  · rw [rule3_mark hF hs]
    · rfl
    · intro h'
      exact h (enc_eq_zero.1 (Option.some_injective _ h'))

/-- The six-colour rule at a robot of colour `terminal` that sees no leader. -/
theorem r6_term_hidden {Fr : Frame} {g : GS F.card (Fin 6)} {i : Fin F.card}
    (hF : 2 < F.card) (ht : g.lt i = terminal)
    (hs : ¬ LeadSeen (vw Fr (codc g) i)) :
    (r6 F (oview .unlimited (opaqueSight F.card) Fr (cur g) i)).1 ≠ done := by
  rw [leadSeen_colour] at hs
  have hown : (r0 (oview .unlimited (opaqueSight F.card) Fr (cur g) i)).ownLight =
      some terminal := by show some _ = _; simp [cur, ht]
  unfold r6
  rw [runRule_r0]
  generalize r0 (oview .unlimited (opaqueSight F.card) Fr (cur g) i) = w at hs hown
  unfold dispatch
  rw [ite_eq_right, ite_eq_right hs]
  · split_ifs
    · simp only [stay, hown]; decide
    · unfold phaseOne
      simp only [hown, Option.getD_some]
      simp [show ¬ (terminal = off) by decide]
      try decide
  · rintro (h | h)
    · omega
    · rw [hown] at h; exact absurd (Option.some_injective _ h) (by decide)

theorem authMove_cases (st : Stage F.card) (i : Fin F.card) {c : Fin 6} {y : P}
    {g : GS F.card (Fin 6)} (hG : StageGeom C st g) (h : authMove C st i = some (c, y)) :
    (c = done ∧ (g.lt i = terminal ∨ g.lt i = leader)) ∨ g.lt i = off := by
  cases st with
  | staging m hm mv =>
    cases mv with
    | true => simp [authMove] at h
    | false =>
      right
      simp only [authMove] at h
      split_ifs at h with hi
      have hg := hG i
      rw [ite_eq_right (fun h' => by rw [h', C.hidx_a] at hi; omega), ite_eq_right (by omega)] at hg
      exact hg.2
  | placing k hk1 hkn mv =>
    cases mv with
    | true => simp [authMove] at h
    | false =>
      left
      simp only [authMove] at h
      split_ifs at h with hi
      have hg := hG i
      rw [ite_eq_right (fun h' => by rw [h', C.hidx_a] at hi; omega), ite_eq_left (by omega)] at hg
      cases h
      exact ⟨rfl, Or.inl hg.2⟩
  | leaderMove mv =>
    cases mv with
    | true => simp [authMove] at h
    | false =>
      left
      simp only [authMove] at h
      split_ifs at h with hi
      have hg := hG i
      rw [ite_eq_left hi] at hg
      cases h
      exact ⟨rfl, Or.inr hg.2⟩
  | finished => simp [authMove] at h

/-- The robots of colour `off` are above the start of the leader. -/
theorem off_above {st : Stage F.card} {g : GS F.card (Fin 6)} (hG : StageGeom C st g)
    {i : Fin F.card} (ho : g.lt i = off) : ∃ a, g.pos a 1 < g.pos i 1 := by
  refine ⟨C.a, ?_⟩
  have key : ∀ j, j ≠ C.a → C.A 1 < C.p₀ j 1 := C.ha_y
  rcases st with ⟨m, hm, _ | _⟩ | ⟨k, h1, h2, _ | _⟩ | ⟨_ | _⟩ | _
  all_goals
    have ha := hG C.a
    have hi := hG i
    try simp only [ite_true] at ha
  · split_ifs at hi with h h'
    · rw [hi.2] at ho; exact absurd ho (by decide)
    · rw [hi.2] at ho; exact absurd ho (by decide)
    · rw [ha.1, hi.1]; exact key i h
  · split_ifs at hi with h h' h''
    · rw [hi.2] at ho; exact absurd ho (by decide)
    · rw [hi.2] at ho; exact absurd ho (by decide)
    · rw [hi.2.2.1] at ho; exact absurd ho (by decide)
    · rw [ha.1, hi.1]; exact key i h
  · split_ifs at hi with h h'
    all_goals rw [hi.2] at ho; exact absurd ho (by decide)
  · split_ifs at hi with h h' h''
    · rw [hi.2] at ho; exact absurd ho (by decide)
    · rw [hi.2] at ho; exact absurd ho (by decide)
    · rw [hi.2.2.1] at ho; exact absurd ho (by decide)
    · rw [hi.2] at ho; exact absurd ho (by decide)
  · split_ifs at hi with h
    all_goals rw [hi.2] at ho; exact absurd ho (by decide)
  · split_ifs at hi with h
    · rw [hi.2.2.1] at ho; exact absurd ho (by decide)
    · rw [hi.2] at ho; exact absurd ho (by decide)
  · rw [hi.2] at ho; exact absurd ho (by decide)

/-- **A robot that sees no leader**: the two rules agree. -/
theorem agree_hidden {Fr : Frame} (hFr : Fr.R = 1) {st : Stage F.card} {g : GS F.card (Fin 6)}
    (hG : StageGeom C st g) {i : Fin F.card} (hnm : ¬ isMovingRobot C st i)
    (hs : ¬ LeadSeen (vw Fr (codc g) i)) : Agree (rule3 F) (r6 F) g Fr i := by
  refine agree_stay (rule3_hidden C.hF hFr hs fun h => ?_) ?_
  · obtain ⟨a, ha⟩ := off_above hG h
    exact ⟨a, Or.inl ha⟩
  · by_cases ho : g.lt i = off
    · have := runRule_off_hidden_stay (fun _ v => stay v) formRule_Formation F C.hF
        (axF_of_one hFr) (cur g) i ho (fun j => C.stageGeom_no_cand_sym hG j) (off_above hG ho)
        (fun h => hs (leadSeen_colour.2 h))
      rw [ho]; exact this
    · have he := rule_eval_of_stageInv C (fun _ v => stay v) (axF_of_one hFr) hG i hnm
      cases ha : authMove C st i with
      | none =>
        rw [ha] at he
        exact Prod.ext he.1 (by rw [← he.2, Fr.toLocal_toGlobal])
      | some cy =>
        obtain ⟨c, y⟩ := cy
        rw [ha] at he
        rcases authMove_cases st i hG ha with ⟨rfl, ht | hl⟩ | h
        · exact absurd he.1 (r6_term_hidden C.hF ht hs)
        · exact absurd (leadSeen_iff.2 (Or.inl (enc_eq_one.2 hl))) hs
        · exact absurd h ho

/-! ### Which colours are read wrongly -/

theorem rd_of_off {g : GS F.card (Fin 6)} {j : Fin F.card} (h : g.lt j = off) :
    rd C g j = g.lt j := by rw [h]; exact rd_eq_off (C := C) |>.2 h

theorem rd_of_leader {g : GS F.card (Fin 6)} {j : Fin F.card} (h : g.lt j = leader) :
    rd C g j = g.lt j := by rw [h]; exact rd_eq_leader (C := C) |>.2 h

theorem rd_west {g : GS F.card (Fin 6)} {j : Fin F.card} (h : g.lt j = terminal ∨ g.lt j = done)
    (hx : g.pos j 0 < C.A 0) : rd C g j = terminal := by
  have h2 : enc (g.lt j) = 2 := by rcases h with h | h <;> rw [h] <;> decide
  unfold rd dec
  rw [h2, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left hx]

theorem rd_east {g : GS F.card (Fin 6)} {j : Fin F.card} (h : g.lt j = terminal ∨ g.lt j = done)
    (hx : ¬ g.pos j 0 < C.A 0) : rd C g j = done := by
  have h2 : enc (g.lt j) = 2 := by rcases h with h | h <;> rw [h] <;> decide
  unfold rd dec
  rw [h2, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right hx]

theorem S_west (hσ : C.σ = 1) {k : ℕ} (hk : 1 ≤ k) : C.S k 0 < C.A 0 := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  simp only [FormCtx.S, stagePt, pt2_zero, hσ]
  have := mul_pos C.u_pos (show (0 : ℝ) < k by linarith)
  linarith

theorem T_east (hσ : C.σ = 1) (k : Fin F.card) : ¬ C.T k 0 < C.A 0 := by
  simp only [FormCtx.T, targetPt, pt2_zero, hσ]
  have := mul_pos C.u_pos (show (0 : ℝ) < patPts F k 0 by linarith [(patPts_bounds C.hnd k).1])
  linarith

theorem idx_pos {i : Fin F.card} (h : i ≠ C.a) : 1 ≤ (C.idx i).val := C.idx_pos_of_ne_a h

/-- The position of the leader in the decoded view. -/
theorem lead_pos {Fr : Frame} {g : GS F.card (Fin 6)} (hL : HasLeader C g) {i : Fin F.card}
    (hs : LeadSeen (vw Fr (codc g) i)) :
    leaderPos (r0 (oview .unlimited (opaqueSight F.card) Fr (rdc C g) i)) = Fr.toLocal C.A := by
  have hall : ∀ q ∈ colPos (r0 (oview .unlimited (opaqueSight F.card) Fr (rdc C g) i)) leader,
      q = Fr.toLocal C.A := by
    intro q hq
    have key : ∀ j, rd C g j = leader → Fr.toLocal (g.pos j) = Fr.toLocal C.A := by
      intro j hj
      by_cases hja : j = C.a
      · rw [hja, hL.pos]
      · exact absurd (rd_eq_leader C |>.1 hj) (hL.other j hja)
    rcases (mem_colPos _ _ _ _ _).1 hq with ⟨rfl, h⟩ | ⟨j, -, -, rfl, h⟩
    · exact key _ h
    · exact key _ h
  have hne : (colPos (r0 (oview .unlimited (opaqueSight F.card) Fr (rdc C g) i)) leader).Nonempty := by
    rcases leadSeen_iff.1 hs with h | ⟨j, h1, h2, h3⟩
    · exact ⟨_, (mem_colPos _ _ _ _ _).2
        (Or.inl ⟨rfl, (rd_eq_leader C).2 (enc_eq_one.1 h)⟩)⟩
    · exact ⟨_, (mem_colPos _ _ _ _ _).2
        (Or.inr ⟨j, h1, h2, rfl, (rd_eq_leader C).2 (enc_eq_one.1 h3)⟩)⟩
  unfold leaderPos
  rw [dite_eq_left hne]
  exact hall _ (Classical.choose_spec hne)

/-- **A robot flies east to its staging point and is read as placed.** The others stay: the only
point read as placed is inside the cone, and no target is. -/
theorem form_bad_staging {Fr : Frame} (hFr : Fr.R = 1) {g : GS F.card (Fin 6)}
    (hL : HasLeader C g) {i z : Fin F.card} (hs : LeadSeen (vw Fr (codc g) i)) (hzi : z ≠ i)
    (hza : z ≠ C.a) (hsee : SeesOpaque g.pos i z) (hz : rd C g z = done)
    (hzw : ¬ g.pos z 0 < C.A 0)
    (hzc : (g.pos z 0 - C.A 0) * (shiftH F + 2) < g.pos z 1 - C.A 1)
    (hj : ∀ j, j ≠ z → rd C g j = g.lt j ∧ g.lt j ≠ done) :
    formRule_Formation F (r0 (oview .unlimited (opaqueSight F.card) Fr (rdc C g) i)) =
      (g.lt i, Fr.toLocal (g.pos i)) := by
  have hn := C.hF
  have hA := lead_pos hL hs
  have hsc := Fr.scale_pos
  obtain ⟨hi, hid⟩ := hj i (Ne.symm hzi)
  have hown : (r0 (oview .unlimited (opaqueSight F.card) Fr (rdc C g) i)).ownLight =
      some (g.lt i) := congrArg some hi
  have hme : (r0 (oview .unlimited (opaqueSight F.card) Fr (rdc C g) i)).own =
      Fr.toLocal (g.pos i) := rfl
  have hD : ∀ q ∈ colPos (r0 (oview .unlimited (opaqueSight F.card) Fr (rdc C g) i)) done,
      q = Fr.toLocal (g.pos z) := by
    intro q hq
    rcases (mem_colPos _ _ _ _ _).1 hq with ⟨rfl, h⟩ | ⟨j, -, -, rfl, h⟩
    · exact absurd (hi ▸ h) hid
    · by_cases hjz : j = z
      · subst hjz; rfl
      · exact absurd ((hj j hjz).1 ▸ h) (hj j hjz).2
  have hzD : Fr.toLocal (g.pos z) ∈
      colPos (r0 (oview .unlimited (opaqueSight F.card) Fr (rdc C g) i)) done :=
    (mem_colPos _ _ _ _ _).2 (Or.inr ⟨z, hzi, hsee, rfl, hz⟩)
  have hM : (colPos (r0 (oview .unlimited (opaqueSight F.card) Fr (rdc C g) i)) terminal).card ≤
      F.card - 2 := by
    have hsub : colPos (r0 (oview .unlimited (opaqueSight F.card) Fr (rdc C g) i)) terminal ⊆
        ((Finset.univ.erase C.a).erase z).image fun j => Fr.toLocal (g.pos j) := by
      intro q hq
      have key : ∀ j, rd C g j = terminal → j ∈ (Finset.univ.erase C.a).erase z := by
        intro j hjt
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩⟩
        · rintro rfl; rw [hz] at hjt; exact absurd hjt (by decide)
        · rintro rfl
          rw [(rd_eq_leader C).2 hL.lt] at hjt; exact absurd hjt (by decide)
      rcases (mem_colPos _ _ _ _ _).1 hq with ⟨rfl, h⟩ | ⟨j, -, -, rfl, h⟩
      · exact Finset.mem_image.2 ⟨i, key i h, rfl⟩
      · exact Finset.mem_image.2 ⟨j, key j h, rfl⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hza, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  generalize r0 (oview .unlimited (opaqueSight F.card) Fr (rdc C g) i) = w at *
  have hstay : stay w = (g.lt i, Fr.toLocal (g.pos i)) := by simp [stay, hown, hme]
  -- no target in the decoded view
  have hno : ∀ (σ u : ℝ) (k : Fin F.card), (σ = 1 ∨ σ = -1) → 0 < u →
      targetPt F (leaderPos w) σ u k ≠ Fr.toLocal (g.pos z) := by
    intro σ u k hσ hu h
    have hb := patPts_bounds C.hnd k
    have hH := shiftH_ge_five F
    have e0 := congrArg (fun q : P => q 0) h
    have e1 := congrArg (fun q : P => q 1) h
    simp only [targetPt, pt2_zero, pt2_one, hA, cl0 hFr, cl1 hFr] at e0 e1
    have f0 : σ * u * patPts F k 0 = Fr.scale * (g.pos z 0 - C.A 0) := by linarith
    have f1 : u * (shiftH F + patPts F k 1) = Fr.scale * (g.pos z 1 - C.A 1) := by linarith
    have f2 : 0 ≤ Fr.scale * (g.pos z 0 - C.A 0) := mul_nonneg hsc.le (by linarith)
    have hux : 0 < u * patPts F k 0 := mul_pos hu (by linarith)
    rcases hσ with rfl | rfl
    · have f3 := mul_lt_mul_of_pos_left hzc hsc
      have f4 : (u * patPts F k 0) * (shiftH F + 2) < u * (shiftH F + patPts F k 1) := by
        rw [f1, show u * patPts F k 0 = Fr.scale * (g.pos z 0 - C.A 0) by linarith]
        linarith
      have f5 : patPts F k 0 * (shiftH F + 2) < shiftH F + patPts F k 1 := by
        rw [mul_assoc] at f4; exact lt_of_mul_lt_mul_left f4 hu.le
      nlinarith
    · linarith
  have hc : g.lt i = off ∨ g.lt i = terminal ∨ g.lt i = leader := by
    by_cases h : enc (g.lt i) = 0
    · exact Or.inl (enc_eq_zero.1 h)
    · by_cases h' : enc (g.lt i) = 1
      · exact Or.inr (Or.inr (enc_eq_one.1 h'))
      · refine Or.inr (Or.inl ?_)
        have h2 : enc (g.lt i) = 2 := by omega
        have := hi
        unfold rd dec at this
        rw [h2, ite_eq_right (by decide), ite_eq_right (by decide)] at this
        split_ifs at this
        · exact this.symm
        · exact absurd this.symm hid
  rcases hc with h | h | h
  · rw [formRule_off (hown.trans (by rw [h]))]
    unfold formRuleOff
    dsimp only
    rw [ite_eq_right fun hh => Finset.ne_empty_of_mem hzD hh.2.2.1, hstay]
  · rw [formRule_terminal (hown.trans (by rw [h]))]
    unfold formRuleTerm
    dsimp only
    split_ifs with h3 hidx hcond
    · exfalso
      obtain ⟨hσ, hu, -, -⟩ := Classical.choose_spec (Classical.choose_spec h3)
      obtain ⟨-, hMk, hT⟩ := hcond
      have hk : (Classical.choose hidx).val ≤ F.card - 2 := by
        rw [hMk, Finset.card_image_of_injective _ (stagePt_inj hσ hu), Nat.card_Icc] at hM
        omega
      refine hno _ _ ⟨(Classical.choose hidx).val + 1, by omega⟩ hσ hu (hD _ (hT ?_))
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩)
    all_goals exact hstay
  · rw [formRule_leader (hown.trans (by rw [h]))]
    unfold formRuleLead
    dsimp only
    rw [dite_eq_right, hstay]
    rintro ⟨-, -, σ, u, hσ, hu, hDe⟩
    refine hno σ u ⟨1, by omega⟩ hσ hu (hD _ ?_)
    rw [hDe]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩)

/-- **A robot flies west of the leader to its target and is read as staged.** The others stay: its
own target is still free, and a staged robot reads the number of its point off its direction. -/
theorem form_bad_placing (hσ1 : C.σ = 1) {Fr : Frame} (hFr : Fr.R = 1) {g : GS F.card (Fin 6)}
    (hL : HasLeader C g) {i z : Fin F.card} (hs : LeadSeen (vw Fr (codc g) i)) (hzi : z ≠ i)
    (hsee : SeesOpaque g.pos i z) (hz : rd C g z = terminal)
    (hj : ∀ j, j ≠ z → rd C g j = g.lt j)
    (hd : ∀ j, j ≠ z → g.lt j = done → (C.idx z).val < (C.idx j).val)
    (hioff : g.lt i ≠ off)
    (hterm : g.lt i = terminal → 1 ≤ (C.idx i).val ∧ (C.idx i).val < (C.idx z).val ∧
      g.pos i = C.S (C.idx i).val) :
    formRule_Formation F (r0 (oview .unlimited (opaqueSight F.card) Fr (rdc C g) i)) =
      (g.lt i, Fr.toLocal (g.pos i)) := by
  have hn := C.hF
  have hA := lead_pos hL hs
  have hsc := Fr.scale_pos
  have hi := hj i (Ne.symm hzi)
  have hown : (r0 (oview .unlimited (opaqueSight F.card) Fr (rdc C g) i)).ownLight =
      some (g.lt i) := congrArg some hi
  have hme : (r0 (oview .unlimited (opaqueSight F.card) Fr (rdc C g) i)).own =
      Fr.toLocal (g.pos i) := rfl
  have hzM : Fr.toLocal (g.pos z) ∈
      colPos (r0 (oview .unlimited (opaqueSight F.card) Fr (rdc C g) i)) terminal :=
    (mem_colPos _ _ _ _ _).2 (Or.inr ⟨z, hzi, hsee, rfl, hz⟩)
  have hD : (colPos (r0 (oview .unlimited (opaqueSight F.card) Fr (rdc C g) i)) done).card ≤
      (Finset.univ.filter fun j : Fin F.card => (C.idx z).val < j.val).card := by
    have hsub : colPos (r0 (oview .unlimited (opaqueSight F.card) Fr (rdc C g) i)) done ⊆
        (Finset.univ.filter fun j : Fin F.card => (C.idx z).val < j.val).image
          fun j => Fr.toLocal (g.pos (C.idx.symm j)) := by
      intro q hq
      have key : ∀ j, rd C g j = done → Fr.toLocal (g.pos j) ∈
          (Finset.univ.filter fun j : Fin F.card => (C.idx z).val < j.val).image
            fun j => Fr.toLocal (g.pos (C.idx.symm j)) := by
        intro j hjt
        have hjz : j ≠ z := by rintro rfl; rw [hz] at hjt; exact absurd hjt (by decide)
        exact Finset.mem_image.2 ⟨C.idx j, Finset.mem_filter.2 ⟨Finset.mem_univ _,
          hd j hjz (hj j hjz ▸ hjt)⟩, by simp⟩
      rcases (mem_colPos _ _ _ _ _).1 hq with ⟨rfl, h⟩ | ⟨j, -, -, rfl, h⟩
      · exact key i h
      · exact key j h
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  generalize r0 (oview .unlimited (opaqueSight F.card) Fr (rdc C g) i) = w at *
  have hstay : stay w = (g.lt i, Fr.toLocal (g.pos i)) := by simp [stay, hown, hme]
  have hc : g.lt i = terminal ∨ g.lt i = leader ∨ g.lt i = done := by
    by_cases h' : enc (g.lt i) = 1
    · exact Or.inr (Or.inl (enc_eq_one.1 h'))
    · have h0 : enc (g.lt i) ≠ 0 := fun h => hioff (enc_eq_zero.1 h)
      have h2 : enc (g.lt i) = 2 := by omega
      have := hi
      unfold rd dec at this
      rw [h2, ite_eq_right (by decide), ite_eq_right (by decide)] at this
      split_ifs at this
      · exact Or.inl this.symm
      · exact Or.inr (Or.inr this.symm)
  rcases hc with h | h | h
  · obtain ⟨hi1, hi2, hi3⟩ := hterm h
    have key : ∀ (σ' u' : ℝ) (k' : Fin F.card), (σ' = 1 ∨ σ' = -1) → 0 < u' →
        w.own = stagePt F.card (leaderPos w) σ' u' k'.val →
        (Finset.univ.filter fun j : Fin F.card => k'.val < j.val).image
          (targetPt F (leaderPos w) σ' u') ⊆ colPos w done → False := by
      intro σ' u' k' hσ hu hk hT
      have hcard := Finset.card_le_card hT
      rw [Finset.card_image_of_injective _ (targetPt_inj C.hnd hσ hu)] at hcard
      have hkk : (C.idx z).val ≤ k'.val := by
        by_contra hlt
        push Not at hlt
        have : (Finset.univ.filter fun j : Fin F.card => (C.idx z).val < j.val).card <
            (Finset.univ.filter fun j : Fin F.card => k'.val < j.val).card := by
          apply Finset.card_lt_card
          refine Finset.ssubset_iff_subset_ne.2 ⟨fun j hj => ?_, fun he => ?_⟩
          · have := (Finset.mem_filter.1 hj).2
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
          · have : C.idx z ∈ Finset.univ.filter fun j : Fin F.card => k'.val < j.val :=
              Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩
            rw [← he] at this
            exact lt_irrefl _ (Finset.mem_filter.1 this).2
        omega
      rw [hme, hi3, FormCtx.S, stagePt_toLocal (axF_of_one hFr), hA, hFr, hσ1] at hk
      have hU : 0 < Fr.scale * C.u := mul_pos hsc C.u_pos
      generalize Fr.scale * C.u = U at *
      have e0 := congrArg (fun q : P => q 0) hk
      have e1 := congrArg (fun q : P => q 1) hk
      simp only [stagePt, pt2_zero, pt2_one, Matrix.one_apply_eq, one_mul] at e0 e1
      have hin : (C.idx i).val < k'.val := by omega
      have hkn : k'.val + 1 ≤ F.card := k'.isLt
      generalize (C.idx i).val = m at *
      generalize k'.val = l at *
      have r1 : (1 : ℝ) ≤ m := by exact_mod_cast hi1
      have r2 : (m : ℝ) + 1 ≤ l := by exact_mod_cast hin
      have r3 : (l : ℝ) + 1 ≤ F.card := by exact_mod_cast hkn
      have hl0 : (0 : ℝ) < l := by linarith
      have hn0 : (0 : ℝ) < (F.card : ℝ) ^ 2 := by nlinarith
      have hσ' : σ' = 1 := by
        rcases hσ with h | h
        · exact h
        · rw [h] at e0
          have := mul_pos hU (show (0 : ℝ) < m by linarith)
          have := mul_pos hu hl0
          linarith
      rw [hσ'] at e0
      have g0 : U * m = u' * l := by linarith
      have g1 : U * (F.card ^ 2 + m ^ 2 - 1) = u' * (F.card ^ 2 + l ^ 2 - 1) := by
        have e2 : U * (1 + ((m : ℝ) ^ 2 - 1) / (F.card : ℝ) ^ 2) =
            u' * (1 + ((l : ℝ) ^ 2 - 1) / (F.card : ℝ) ^ 2) := by linarith
        field_simp at e2
        linarith
      have g2 : u' * ((l - m) * ((F.card : ℝ) ^ 2 - 1 - m * l)) = 0 := by
        linear_combination ((F.card : ℝ) ^ 2 + m ^ 2 - 1) * (-g0) + (m : ℝ) * g1
      have g3 : 0 < (F.card : ℝ) ^ 2 - 1 - m * l := by nlinarith
      have g4 := mul_pos hu (mul_pos (show (0 : ℝ) < l - m by linarith) g3)
      linarith
    rw [formRule_terminal (hown.trans (by rw [h]))]
    unfold formRuleTerm
    dsimp only
    split_ifs with h3 hidx hcond
    · exfalso
      obtain ⟨hσ, hu, -, -⟩ := Classical.choose_spec (Classical.choose_spec h3)
      obtain ⟨-, hk⟩ := Classical.choose_spec hidx
      obtain ⟨-, -, hT⟩ := hcond
      exact key _ _ _ hσ hu hk hT
    all_goals exact hstay
  · rw [formRule_leader (hown.trans (by rw [h]))]
    unfold formRuleLead
    dsimp only
    rw [dite_eq_right fun hh => Finset.ne_empty_of_mem hzM hh.2.1, hstay]
  · rw [form_done (hown.trans (by rw [h])), hme, h]

/-- A robot that is moving in the state machine is moving. -/
theorem mover_ph {st : Stage F.card} {g : GS F.card (Fin 6)} (hG : StageGeom C st g)
    {i : Fin F.card} (hm : isMovingRobot C st i) : g.ph i ≠ .idle := by
  have h0 : (C.idx C.a).val = 0 := C.hidx_a
  rcases st with ⟨m, hm', _ | _⟩ | ⟨k, h1, h2, _ | _⟩ | ⟨_ | _⟩ | _
  · exact absurd hm id
  · have hi := hG i
    have hm : (C.idx i).val = m + 1 := hm
    rw [ite_eq_right (fun h => by rw [h] at hm; omega), ite_eq_right (by omega),
      ite_eq_left hm] at hi
    rw [hi.2.2.2]; intro h; cases h
  · exact absurd hm id
  · have hi := hG i
    have hm : (C.idx i).val = k := hm
    rw [ite_eq_right (fun h => by rw [h] at hm; omega), ite_eq_right (by omega),
      ite_eq_left hm] at hi
    rw [hi.2.2.2]; intro h; cases h
  · exact absurd hm id
  · have hi := hG i
    have hm : i = C.a := hm
    rw [ite_eq_left hm] at hi
    rw [hi.2.2.2]; intro h; cases h
  · exact absurd hm id

/-- **During the formation the two rules agree** at every robot that is not in flight. -/
theorem agree_all (hσ : C.σ = 1) (hcone : ∀ i, i ≠ C.a → InCone (shiftH F) C.A (C.p₀ i))
    {Fr : Frame} (hFr : Fr.R = 1) {st : Stage F.card} {g : GS F.card (Fin 6)}
    (hG : StageGeom C st g) {i : Fin F.card} (hnm : ¬ isMovingRobot C st i) :
    Agree (rule3 F) (r6 F) g Fr i := by
  by_cases hs : LeadSeen (vw Fr (codc g) i)
  swap
  · exact agree_hidden hFr hG hnm hs
  have h0 : (C.idx C.a).val = 0 := C.hidx_a
  have hev := rule_eval_of_stageInv C (fun _ v => stay v) (axF_of_one hFr) hG i hnm
  have hnoop : authMove C st i = none → r6 F (oview .unlimited (opaqueSight F.card) Fr (cur g) i) =
      (g.lt i, Fr.toLocal (g.pos i)) := by
    intro ha
    rw [ha] at hev
    exact Prod.ext hev.1 (by rw [← hev.2, Fr.toLocal_toGlobal])
  have hstay : HasLeader C g → authMove C st i = none →
      formRule_Formation F (r0 (oview .unlimited (opaqueSight F.card) Fr (rdc C g) i)) =
        (g.lt i, Fr.toLocal (g.pos i)) → Agree (rule3 F) (r6 F) g Fr i := by
    intro hL ha hf
    exact agree_stay (by rw [rule3_lead hFr hL hs, hf]) (hnoop ha)
  have hnoL : (∀ j, g.lt j = done) → False := by
    intro hall
    rcases leadSeen_iff.1 hs with h | ⟨j, -, -, h⟩
    · have := enc_eq_one.1 h; rw [hall i] at this; exact absurd this (by decide)
    · have := enc_eq_one.1 h; rw [hall j] at this; exact absurd this (by decide)
  rcases st with ⟨m, hm, _ | _⟩ | ⟨k, h1, h2, _ | _⟩ | ⟨_ | _⟩ | _
  · -- staging, at rest
    have hL : HasLeader C g := by
      refine ⟨?_, ?_, fun j hj => ?_⟩
      · have := hG C.a; rw [ite_eq_left rfl] at this; exact this.1
      · have := hG C.a; rw [ite_eq_left rfl] at this; exact this.2
      · have := hG j
        rw [ite_eq_right hj] at this
        split_ifs at this <;> rw [this.2] <;> decide
    have hr : ∀ j, rd C g j = g.lt j := by
      intro j
      by_cases hj : j = C.a
      · rw [hj]; exact rd_of_leader hL.lt
      · have := hG j
        rw [ite_eq_right hj] at this
        split_ifs at this
        · rw [rd_west (Or.inl this.2) (by rw [this.1]; exact S_west hσ (idx_pos hj)), this.2]
        · exact rd_of_off this.2
    exact agree_right hFr hL hs (hr i) fun j _ _ => hr j
  · -- staging, one robot in flight
    have hL : HasLeader C g := by
      refine ⟨?_, ?_, fun j hj => ?_⟩
      · have := hG C.a; rw [ite_eq_left rfl] at this; exact this.1
      · have := hG C.a; rw [ite_eq_left rfl] at this; exact this.2
      · have := hG j
        rw [ite_eq_right hj] at this
        split_ifs at this
        · rw [this.2]; decide
        · rw [this.2.2.1]; decide
        · rw [this.2]; decide
    have hr : ∀ j, (C.idx j).val ≠ m + 1 → rd C g j = g.lt j ∧ g.lt j ≠ done := by
      intro j hjm
      by_cases hj : j = C.a
      · rw [hj]; exact ⟨rd_of_leader hL.lt, by rw [hL.lt]; decide⟩
      · have := hG j
        rw [ite_eq_right hj] at this
        split_ifs at this
        · rw [rd_west (Or.inl this.2) (by rw [this.1]; exact S_west hσ (idx_pos hj)), this.2]
          exact ⟨rfl, by decide⟩
        · exact ⟨rd_of_off this.2, by rw [this.2]; decide⟩
    have him : (C.idx i).val ≠ m + 1 := hnm
    obtain ⟨z, hz⟩ : ∃ z, (C.idx z).val = m + 1 := ⟨C.r (m + 1) (by omega), C.idx_r _ _⟩
    have hza : z ≠ C.a := fun h => by rw [h] at hz; omega
    have hzi : z ≠ i := fun h => him (h ▸ hz)
    have hzu : ∀ j, j ≠ z → (C.idx j).val ≠ m + 1 := fun j hj h =>
      hj (C.idx.injective (Fin.ext (h.trans hz.symm)))
    have hgz := hG z
    rw [ite_eq_right hza, ite_eq_right (by omega), ite_eq_left hz] at hgz
    by_cases hw : g.pos z 0 < C.A 0
    · refine agree_right hFr hL hs (hr i him).1 fun j _ _ => ?_
      by_cases hjz : j = z
      · rw [hjz, rd_west (Or.inl hgz.2.2.1) hw, hgz.2.2.1]
      · exact (hr j (hzu j hjz)).1
    by_cases hsee : SeesOpaque g.pos i z
    · refine hstay hL rfl (form_bad_staging hFr hL hs hzi hza hsee
        (rd_east (Or.inl hgz.2.2.1) hw) hw ?_ fun j hj => hr j (hzu j hj))
      obtain ⟨β, b0, b1, hc⟩ := seg_coord hgz.1
      obtain ⟨c0, c1, c2⟩ := hcone z hza
      have s0 := S_west (C := C) hσ (k := m + 1) (by omega)
      have s1 := (stagePt_y_bounds C.hF (A := C.A) (σ := C.σ) C.u_pos (k := m + 1)
        (by omega) (by omega)).1
      have s2 := C.u_pos
      have hH := shiftH_ge_five F
      have s3 : (C.S (m + 1) 0 - C.A 0) * (shiftH F + 2) < C.S (m + 1) 1 - C.A 1 := by
        have : (C.S (m + 1) 0 - C.A 0) * (shiftH F + 2) < 0 :=
          mul_neg_of_neg_of_pos (by linarith) (by linarith)
        have s1' : C.A 1 + C.u ≤ C.S (m + 1) 1 := s1
        linarith
      have e : (g.pos z 1 - C.A 1) - (g.pos z 0 - C.A 0) * (shiftH F + 2) =
          (1 - β) * ((C.p₀ z 1 - C.A 1) - (C.p₀ z 0 - C.A 0) * (shiftH F + 2)) +
          β * ((C.S (m + 1) 1 - C.A 1) - (C.S (m + 1) 0 - C.A 0) * (shiftH F + 2)) := by
        rw [hc 0, hc 1]; ring
      have p1 := mul_nonneg (sub_nonneg.2 b1) (sub_pos.2 c2).le
      have p2 := mul_nonneg b0 (sub_pos.2 s3).le
      rcases b0.eq_or_lt with h | h
      · rw [← h] at e; linarith
      · have := mul_pos h (sub_pos.2 s3); linarith
    · refine agree_right hFr hL hs (hr i him).1 fun j _ hj => ?_
      by_cases hjz : j = z
      · exact absurd (hjz ▸ hj) hsee
      · exact (hr j (hzu j hjz)).1
  · -- placing, at rest
    have hL : HasLeader C g := by
      refine ⟨?_, ?_, fun j hj => ?_⟩
      · have := hG C.a; rw [ite_eq_left rfl] at this; exact this.1
      · have := hG C.a; rw [ite_eq_left rfl] at this; exact this.2
      · have := hG j
        rw [ite_eq_right hj] at this
        split_ifs at this <;> rw [this.2] <;> decide
    have hr : ∀ j, rd C g j = g.lt j := by
      intro j
      by_cases hj : j = C.a
      · rw [hj]; exact rd_of_leader hL.lt
      · have := hG j
        rw [ite_eq_right hj] at this
        split_ifs at this
        · rw [rd_west (Or.inl this.2) (by rw [this.1]; exact S_west hσ (idx_pos hj)), this.2]
        · rw [rd_east (Or.inr this.2) (by rw [this.1]; exact T_east hσ _), this.2]
    exact agree_right hFr hL hs (hr i) fun j _ _ => hr j
  · -- placing, one robot in flight
    have hL : HasLeader C g := by
      refine ⟨?_, ?_, fun j hj => ?_⟩
      · have := hG C.a; rw [ite_eq_left rfl] at this; exact this.1
      · have := hG C.a; rw [ite_eq_left rfl] at this; exact this.2
      · have := hG j
        rw [ite_eq_right hj] at this
        split_ifs at this
        · rw [this.2]; decide
        · rw [this.2.2.1]; decide
        · rw [this.2]; decide
    have hr : ∀ j, (C.idx j).val ≠ k → rd C g j = g.lt j := by
      intro j hjk
      by_cases hj : j = C.a
      · rw [hj]; exact rd_of_leader hL.lt
      · have := hG j
        rw [ite_eq_right hj] at this
        split_ifs at this
        · rw [rd_west (Or.inl this.2) (by rw [this.1]; exact S_west hσ (idx_pos hj)), this.2]
        · rw [rd_east (Or.inr this.2) (by rw [this.1]; exact T_east hσ _), this.2]
    have hik : (C.idx i).val ≠ k := hnm
    obtain ⟨z, hz⟩ : ∃ z, (C.idx z).val = k := ⟨C.r k h2, C.idx_r _ _⟩
    have hza : z ≠ C.a := fun h => by rw [h] at hz; omega
    have hzi : z ≠ i := fun h => hik (h ▸ hz)
    have hzu : ∀ j, j ≠ z → (C.idx j).val ≠ k := fun j hj h =>
      hj (C.idx.injective (Fin.ext (h.trans hz.symm)))
    have hgz := hG z
    rw [ite_eq_right hza, ite_eq_right (by omega), ite_eq_left hz] at hgz
    by_cases hw : g.pos z 0 < C.A 0
    swap
    · refine agree_right hFr hL hs (hr i hik) fun j _ _ => ?_
      by_cases hjz : j = z
      · rw [hjz, rd_east (Or.inr hgz.2.2.1) hw, hgz.2.2.1]
      · exact hr j (hzu j hjz)
    by_cases hsee : SeesOpaque g.pos i z
    · have hgi := hG i
      refine hstay hL rfl (form_bad_placing hσ hFr hL hs hzi hsee
        (rd_west (Or.inr hgz.2.2.1) hw) (fun j hj => hr j (hzu j hj)) (fun j hj hjd => ?_)
        (fun ho => ?_) fun ht => ?_)
      · have := hG j
        have hjk := hzu j hj
        split_ifs at this with g1 g2
        · rw [this.2] at hjd; exact absurd hjd (by decide)
        · rw [this.2] at hjd; exact absurd hjd (by decide)
        · omega
      · split_ifs at hgi
        · rw [hgi.2] at ho; exact absurd ho (by decide)
        · rw [hgi.2] at ho; exact absurd ho (by decide)
        · rw [hgi.2] at ho; exact absurd ho (by decide)
      · split_ifs at hgi with g1 g2
        · rw [hgi.2] at ht; exact absurd ht (by decide)
        · exact ⟨idx_pos g1, by omega, hgi.1⟩
        · rw [hgi.2] at ht; exact absurd ht (by decide)
    · refine agree_right hFr hL hs (hr i hik) fun j _ hj => ?_
      by_cases hjz : j = z
      · exact absurd (hjz ▸ hj) hsee
      · exact hr j (hzu j hjz)
  · -- the leader is about to leave
    have hL : HasLeader C g := by
      refine ⟨?_, ?_, fun j hj => ?_⟩
      · have := hG C.a; rw [ite_eq_left rfl] at this; exact this.1
      · have := hG C.a; rw [ite_eq_left rfl] at this; exact this.2
      · have := hG j
        rw [ite_eq_right hj] at this
        rw [this.2]; decide
    have hr : ∀ j, rd C g j = g.lt j := by
      intro j
      by_cases hj : j = C.a
      · rw [hj]; exact rd_of_leader hL.lt
      · have := hG j
        rw [ite_eq_right hj] at this
        rw [rd_east (Or.inr this.2) (by rw [this.1]; exact T_east hσ _), this.2]
    exact agree_right hFr hL hs (hr i) fun j _ _ => hr j
  · refine (hnoL fun j => ?_).elim
    have := hG j
    split_ifs at this
    · exact this.2.2.1
    · exact this.2
  · exact (hnoL fun j => (hG j).2).elim

/-- **The formation phase**: a three-colour run that starts as a six-colour leader configuration with
all robots in the cone of the leader forms the pattern and stops. The descent is that of
`BoseOpaque.leader_forms`. -/
theorem form_ends (hσ : C.σ = 1) (hcone : ∀ i, i ≠ C.a → InCone (shiftH F) C.A (C.p₀ i))
    {g : ℕ → GS F.card (Fin 3)} {fr : ℕ → Fin F.card → Frame} {tr : ℕ → Fin F.card → ℝ}
    {ev : ℕ → Ev F.card P}
    (hrun : IsRun .unlimited (opaqueSight F.card) .rigid (rule3 F) g fr tr ev)
    (hfr : ∀ t i, (fr t i).R = 1) {g0 : GS F.card (Fin 6)}
    (h0 : Rel (rule3 F) (r6 F) (g 0) g0)
    (hInit : StageInv C (r6 F) (.staging 0 (by have := C.hF; omega) false) g0) :
    Survey.PatternFormation.GoalTerminating (fun t => (g t).pos) F := by
  have hF := C.hF
  have hAx : OneAxis fr := fun t i => axF_of_one (hfr t i)
  let s := shadow (r6 F) g0 fr tr ev
  let stepFn : (t : ℕ) → { st : Stage F.card // StageInv C (r6 F) st (s t) } :=
    Nat.rec ⟨.staging 0 (by omega) false, hInit⟩ fun t prev =>
      ⟨Classical.choose (stageInv_step C (fun _ v => stay v) (fr := fr t) (tr := tr t)
          (e := ev t) (hAx t) prev.2),
        (Classical.choose_spec (stageInv_step C (fun _ v => stay v) (fr := fr t) (tr := tr t)
          (e := ev t) (hAx t) prev.2)).2⟩
  let st : ℕ → Stage F.card := fun t => (stepFn t).1
  have hInv : ∀ t, StageInv C (r6 F) (st t) (s t) := fun t => (stepFn t).2
  have hMono : ∀ t, st (t + 1) = st t ∨ stageRank (st t) < stageRank (st (t + 1)) := fun t =>
    (Classical.choose_spec (stageInv_step C (fun _ v => stay v) (fr := fr t) (tr := tr t)
      (e := ev t) (hAx t) (stepFn t).2)).1
  obtain ⟨hrel, hrun6⟩ := shadow_run hrun h0 fun t i hi =>
    agree_all hσ hcone (hfr t i) (hInv t).1 fun hm => mover_ph (hInv t).1 hm hi
  have hReach : ∀ d t, 4 * (F.card - 1) + 2 - stageRank (st t) ≤ d →
      ∃ T ≥ t, st T = .finished := by
    intro d
    induction d with
    | zero =>
      intro t hle
      have hmax := (stageRank_le_max (st t)).1
      exact ⟨t, le_rfl, (stageRank_le_max (st t)).2.mp (by omega)⟩
    | succ d ih =>
      intro t hle
      by_cases hfin : st t = .finished
      · exact ⟨t, le_rfl, hfin⟩
      · obtain ⟨t', htt', hgt⟩ := stage_advances C (fun _ v => stay v) hrun6 hAx (t₀ := 0)
          (fun t _ => hInv t) (fun t _ => hMono t) (Nat.zero_le t) hfin
        obtain ⟨T, hT, hfinT⟩ := ih t' (by omega)
        exact ⟨T, by omega, hfinT⟩
  obtain ⟨T, -, hfinT⟩ := hReach (4 * (F.card - 1) + 2) 0 (by omega)
  have hStay : ∀ t ≥ T, st t = .finished := by
    intro t ht
    induction ht with
    | refl => exact hfinT
    | @step m hm ih =>
      rcases hMono m with heq | hlt
      · exact heq.trans ih
      · rw [ih] at hlt
        have hmax := (stageRank_le_max (st (m + 1))).1
        have hf : stageRank (Stage.finished (n := F.card)) = 4 * (F.card - 1) + 2 := rfl
        rw [hf] at hlt
        omega
  have hend : ∀ t ≥ T, ∀ i, (g t).pos i = C.T (C.idx i) := by
    intro t ht i
    have hGt := (hInv t).1
    rw [hStay t ht] at hGt
    rw [(hrel t).pos]
    exact (hGt i).1
  refine ⟨T, fun i t ht => ?_, similarTo_of_target_bijection C.hnd C.hσ C.u_pos (π := C.idx)
    fun i => hend T le_rfl i⟩
  show (g t).pos i = (g T).pos i
  rw [hend t ht i, hend T le_rfl i]

end Form

/-! ## Every run forms the pattern -/

theorem isRun_shift {n : ℕ} {r : CView n → Fin 3 × P} {g : ℕ → GS n (Fin 3)}
    {fr : ℕ → Fin n → Frame} {tr : ℕ → Fin n → ℝ} {ev : ℕ → Ev n P}
    (h : IsRun .unlimited (opaqueSight n) .rigid r g fr tr ev) (T : ℕ) :
    IsRun .unlimited (opaqueSight n) .rigid r (fun t => g (T + t)) (fun t => fr (T + t))
      (fun t => tr (T + t)) (fun t => ev (T + t)) := by
  refine ⟨fun t => h.step (T + t), fun i t₀ => ?_⟩
  obtain ⟨t, ht, h1, h2⟩ := h.fair i (T + t₀)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (show T ≤ t by omega)
  exact ⟨s, by omega, h1, h2⟩

/-- Some robot is before all the others. -/
theorem exists_first {n : ℕ} (hn : 0 < n) {p : Config n} (hp : Function.Injective p) :
    ∃ a, ∀ j, j ≠ a → Before (p a) (p j) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨b, -, hb⟩ := Finset.univ.exists_min_image (fun j => p j 1) Finset.univ_nonempty
  obtain ⟨a, ha, hmin⟩ := (Finset.univ.filter fun j => p j 1 = p b 1).exists_min_image
    (fun j => p j 0) ⟨b, by simp⟩
  have ha1 := (Finset.mem_filter.1 ha).2
  refine ⟨a, fun j hj => ?_⟩
  rcases (hb j (Finset.mem_univ j)).lt_or_eq with h | h
  · left; rw [ha1]; exact h
  · right
    refine ⟨ha1.trans h, lt_of_le_of_ne (hmin j (by simp [h])) fun he => hj (hp ?_)⟩
    ext d; fin_cases d
    · exact he.symm
    · exact (ha1.trans h).symm

/-- **The three-colour rule forms every pattern of distinct points** from every start on distinct
points, in every fair ASYNC run of opaque robots with compass frames and rigid moves, and the robots
stop. -/
theorem rule3_forms (F : Multiset P) (hnd : F.Nodup) {p : Config F.card}
    (hp : Function.Injective p) {g : ℕ → GS F.card (Fin 3)} {fr : ℕ → Fin F.card → Frame}
    {tr : ℕ → Fin F.card → ℝ} {ev : ℕ → Ev F.card P}
    (hrun : IsRun .unlimited (opaqueSight F.card) .rigid (rule3 F) g fr tr ev)
    (hfr : ∀ t i, (fr t i).R = 1) (h0 : g 0 = ⟨p, fun _ => 0, fun _ => .idle⟩) :
    Survey.PatternFormation.GoalTerminating (fun t => (g t).pos) F := by
  have hAx : OneAxis fr := fun t i => axF_of_one (hfr t i)
  by_cases hF : F.card ≤ 2
  · -- at most two robots: nobody moves
    have hr : Rel (rule3 F) (r6 F) (g 0) (initial p) := by
      rw [h0]; exact ⟨rfl, fun _ => enc_eq_zero.2 rfl, fun _ => trivial⟩
    obtain ⟨hrel, hrun6⟩ := shadow_run hrun hr fun t i _ => by
      unfold Agree r6 runRule dispatch rule3
      rw [ite_eq_left hF, ite_eq_left (Or.inl hF)]
      rfl
    have := small_forms _ _ F hF rfl hnd p hp _ fr tr ev hrun6 hAx rfl
    have he : (fun t => (g t).pos) = fun t => (shadow (r6 F) (initial p) fr tr ev t).pos :=
      funext fun t => (hrel t).pos
    rw [he]; exact this
  push Not at hF
  obtain ⟨a, hlow⟩ := exists_first (by omega) hp
  obtain ⟨b, hba⟩ : ∃ b : Fin F.card, b ≠ a := by
    have : Nontrivial (Fin F.card) := Fin.nontrivial_iff_two_le.2 (by omega)
    exact exists_ne a
  obtain ⟨t₁, ⟨hla, N, hN, hpa, hpha, hcone⟩, hS⟩ := elected hF hba hlow hrun hfr h0
  have hcone' : ∀ i, i ≠ a → InCone (shiftH F) ((g t₁).pos a) ((g t₁).pos i) := by
    intro i hi; rw [(hS i hi).1]; exact hcone i hi
  have hinj : Function.Injective (g t₁).pos := by
    intro i j hij
    by_contra hne
    by_cases hi : i = a
    · have := (hcone' j fun h => hne (hi.trans h.symm)).1
      rw [← hij, hi] at this; exact lt_irrefl _ this
    · by_cases hj : j = a
      · have := (hcone' i hi).1
        rw [hij, hj] at this; exact lt_irrefl _ this
      · rw [(hS i hi).1, (hS j hj).1] at hij; exact hne (hp hij)
  have hx : ∀ i, i ≠ a → 0 < (1 : ℝ) * ((g t₁).pos i 0 - (g t₁).pos a 0) := fun i hi => by
    have := (hcone' i hi).1; linarith
  obtain ⟨idx, hidx_a, hidx_lt⟩ := exists_lexIdx hinj (Or.inl rfl) hx
  let C : FormCtx F :=
    { hF := hF, hnd := hnd, p₀ := (g t₁).pos, hp₀ := hinj, a := a, σ := 1, hσ := Or.inl rfl
      ha_y := fun i hi => (hcone' i hi).2.1, ha_x := hx, idx := idx, hidx_a := hidx_a
      hidx_lt := hidx_lt }
  let g0 : GS F.card (Fin 6) :=
    ⟨(g t₁).pos, fun i => if i = a then leader else off, fun i =>
      match (g t₁).ph i with
      | .idle => .idle
      | .moving y => .moving y
      | .looked Fr τ _ => .looked Fr τ fun j => ((g t₁).pos j, off)⟩
  have hheld : ∀ (Fr : Frame), Fr.R = 1 → ∀ i, i ≠ a →
      r6 F (oview .unlimited (opaqueSight F.card) Fr (fun j => ((g t₁).pos j, off)) i) =
        (off, Fr.toLocal ((g t₁).pos i)) := by
    intro Fr hR i hi
    refine runRule_off_hidden_stay _ _ F hF (axF_of_one hR) (fun j => ((g t₁).pos j, off)) i rfl
      (fun j => ⟨(by decide : (off : Fin 6) ≠ candidate), (by decide : (off : Fin 6) ≠ symmetry)⟩) ⟨a, (hcone' i hi).2.1⟩ ?_
    rintro ⟨q, hq, hc⟩
    rcases (mem_othersLights _ _ _ _ _ _).1 hq with rfl | ⟨j, -, rfl⟩ <;>
      exact absurd (show (off : Fin 6) = leader from hc) (by decide)
  have hrel : Rel (rule3 F) (r6 F) (g t₁) g0 := by
    refine ⟨rfl, fun i => ?_, fun i => ?_⟩
    · show (g t₁).lt i = enc (if i = a then leader else off)
      by_cases hi : i = a
      · rw [ite_eq_left hi, hi, hla]; decide
      · rw [ite_eq_right hi, (hS i hi).2.1]; decide
    · show PhRel _ _ i ((g t₁).ph i) (match (g t₁).ph i with
        | .idle => .idle
        | .moving y => .moving y
        | .looked Fr τ _ => .looked Fr τ fun j => ((g t₁).pos j, off))
      cases hph : (g t₁).ph i with
      | idle => trivial
      | moving y => exact rfl
      | looked Fr τ cf =>
        have hi : i ≠ a := by rintro rfl; rw [hpha] at hph; cases hph
        have h3 := (hS i hi).2.2
        rw [hph] at h3
        obtain ⟨hR, N', hN', rfl⟩ := h3
        have e3 := rule3_snp_ne hF (show 1 ≤ shiftH F + 3 by linarith [shiftH_ge_five F]) hlow hR
          hN' hi
        refine ⟨rfl, ?_, ?_⟩
        · rw [e3, hheld Fr hR i hi]; exact (enc_eq_zero.2 rfl).symm
        · rw [e3, hheld Fr hR i hi, (hS i hi).1]
  have hnoop : PendingNoops (r6 F) g0 := by
    intro i
    have e0 : g0.ph i = match (g t₁).ph i with
        | .idle => .idle
        | .moving y => .moving y
        | .looked Fr τ _ => .looked Fr τ fun j => ((g t₁).pos j, off) := rfl
    by_cases hi : i = a
    · rw [hi] at e0 ⊢
      rw [hpha] at e0
      rw [e0]
    · have h3 := (hS i hi).2.2
      cases hph : (g t₁).ph i with
      | idle => rw [hph] at e0; rw [e0]; trivial
      | moving y =>
        rw [hph] at h3 e0
        rw [e0]; exact (show y = p i from h3).trans (hS i hi).1.symm
      | looked Fr τ cf =>
        rw [hph] at h3 e0
        rw [e0]
        have e1 := hheld Fr h3.1 i hi
        refine ⟨?_, ?_⟩
        · rw [e1]; exact (ite_eq_right hi).symm
        · rw [e1]; exact Fr.toGlobal_toLocal _
  have hInit := stageInv_init C (r6 F) (g := g0) rfl (ite_eq_left rfl)
    (fun i hi => ite_eq_right hi) hnoop
  obtain ⟨T, hT, hsim⟩ := form_ends (C := C) rfl hcone' (isRun_shift hrun t₁)
    (fun t i => hfr (t₁ + t) i) hrel hInit
  refine ⟨t₁ + T, fun i t ht => ?_, hsim⟩
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (show t₁ ≤ t by omega)
  exact hT i s (by omega)

/-- `rule3_forms` with the size of the team as a variable. -/
theorem forms_of_card {n : ℕ} {F : Multiset P} (hn : F.card = n) (hnd : F.Nodup) {p : Config n}
    (hp : Function.Injective p) {g : ℕ → GS n (Fin 3)} {fr : ℕ → Fin n → Frame}
    {tr : ℕ → Fin n → ℝ} {ev : ℕ → Ev n P}
    (hrun : IsRun .unlimited (opaqueSight n) .rigid (rule3 F) g fr tr ev)
    (hfr : ∀ t i, (fr t i).R = 1) (h0 : g 0 = ⟨p, fun _ => 0, fun _ => .idle⟩) :
    Survey.PatternFormation.GoalTerminating (fun t => (g t).pos) F := by
  subst hn
  exact rule3_forms F hnd hp hrun hfr h0

/-! ## The engine bridge: `model_opaque_lights_compass`

The bridge of `Assemble/Plane/OpaqueEventAbs.lean` (hub task 1990) is stated for `model_opaque_lights`
only; this is its copy for the compass variant. -/

section Bridge

open MobilityMatters.Formalization MobilityMatters.Survey.PatternFormation.Models

/-- The system of an algorithm of the variant. -/
abbrev SysC {k : ℕ} (alg : PlaneAlgo axes_opaque_lights_compass k) :=
  PlaneAlgo.system axes_opaque_lights_compass alg
/-- The engine's algorithm. -/
abbrev EngC {k : ℕ} (alg : PlaneAlgo axes_opaque_lights_compass k) :=
  PlaneAlgo.algorithm axes_opaque_lights_compass alg
/-- The engine's paths. -/
abbrev PthC {k : ℕ} (alg : PlaneAlgo axes_opaque_lights_compass k) :=
  MobilityMatters.Assemble.PlaneEvents.planePaths axes_opaque_lights_compass alg
/-- The engine's event states. -/
abbrev StC {k : ℕ} (alg : PlaneAlgo axes_opaque_lights_compass k) :=
  EState (SysC alg) (planeState axes_opaque_lights_compass.memory)

/-- **The abstract rule of an algorithm**: its colour and its local destination on a view. -/
def ruleC {k : ℕ} (alg : PlaneAlgo axes_opaque_lights_compass k) :
    LightView .none (Fin alg.c) k → Fin alg.c × P :=
  fun v => ((alg.compute v).2.1, (alg.compute v).2.2)

/-- The global phase of a phase of the event model. -/
def absPhC {k : ℕ} (alg : PlaneAlgo axes_opaque_lights_compass k) (j : Fin k) :
    Phase (SysC alg) → GPh k (Fin alg.c)
  | .idle => .idle
  | .looked a cf => .looked ((show PlaneAdv k from a).frames j)
      ((show PlaneAdv k from a).travel j) (fun l => ((cf l).1, (cf l).2))
  | .moving y => .moving y

/-- The global state of a state of the event model (the internal state is dropped). -/
def absSC {k : ℕ} (alg : PlaneAlgo axes_opaque_lights_compass k) (s : StC alg) : GS k (Fin alg.c) :=
  ⟨fun j => (s.conf j).1.1, fun j => (s.conf j).1.2, fun j => absPhC alg j (s.phase j)⟩

theorem conf_updC {k : ℕ} (alg : PlaneAlgo axes_opaque_lights_compass k)
    (c : Configuration (SysC alg) (planeState axes_opaque_lights_compass.memory)) (i j : Fin k)
    (v : ((SysC alg).Pos × (SysC alg).Light) × planeState axes_opaque_lights_compass.memory) :
    Function.update c i v j = if j = i then v else c j :=
  Function.update_apply c i v j

/-- **The event model of the opaque compass variant is simulated by the opaque abstraction.** -/
theorem abs_runC {k : ℕ} (alg : PlaneAlgo axes_opaque_lights_compass k) (s : StC alg)
    (adv : (SysC alg).Adv) (ev : Ev k P) :
    absSC alg (s.run (EngC alg) (PthC alg) adv ev) =
      gstep .unlimited (opaqueSight k) .rigid (ruleC alg) (absSC alg s)
        (show PlaneAdv k from adv).frames (show PlaneAdv k from adv).travel ev := by
  have hph' : ∀ j, (absSC alg s).ph j = absPhC alg j (s.phase j) := fun _ => rfl
  rcases ev with _ | i | i | ⟨i, q⟩ | i
  · rfl
  · cases hph : s.phase i with
    | idle =>
      simp only [EState.run, gstep, hph, hph', absPhC]
      refine GS.ext' rfl rfl (funext fun j => ?_)
      by_cases h : j = i
      · subst h
        simp only [absSC, Function.update_self]
        rfl
      · simp [absSC, Function.update_of_ne h]
    | looked a cf => simp only [EState.run, gstep, hph, hph', absPhC]
    | moving y => simp only [EState.run, gstep, hph, hph', absPhC]
  · cases hph : s.phase i with
    | looked a cf =>
      simp only [EState.run, gstep, hph, hph', absPhC]
      refine GS.ext' (funext fun j => ?_) (funext fun j => ?_) (funext fun j => ?_)
      · simp only [absSC]
        rw [conf_updC]
        split_ifs with h
        · subst h; rfl
        · rfl
      · simp only [absSC]
        rw [conf_updC]
        by_cases h : j = i
        · subst h
          simp only [↓reduceIte]
          exact (Function.update_self (β := fun _ => Fin alg.c) j _
            (fun j => (s.conf j).1.2)).symm
        · simp only [h, ↓reduceIte]
          exact (Function.update_of_ne (β := fun _ => Fin alg.c) h _
            (fun j => (s.conf j).1.2)).symm
      · show absPhC alg j (Function.update s.phase i _ j) = Function.update (absSC alg s).ph i _ j
        by_cases h : j = i
        · subst h
          rw [Function.update_self, Function.update_self]
          rfl
        · rw [Function.update_of_ne h, Function.update_of_ne h]
          rfl
    | idle => simp only [EState.run, gstep, hph, hph', absPhC]
    | moving y => simp only [EState.run, gstep, hph, hph', absPhC]
  · cases hph : s.phase i with
    | moving y =>
      simp only [EState.run, gstep, hph, hph', absPhC]
      split_ifs with h1 h2 h2
      · refine GS.ext' (funext fun j => ?_) (funext fun j => ?_) rfl
        · simp only [absSC]
          rw [conf_updC]
          by_cases h : j = i
          · subst h; simp only [↓reduceIte]
            exact (Function.update_self (β := fun _ => P) j q (fun j => (s.conf j).1.1)).symm
          · simp only [h, ↓reduceIte]
            exact (Function.update_of_ne (β := fun _ => P) h q (fun j => (s.conf j).1.1)).symm
        · simp only [absSC]
          rw [conf_updC]
          split_ifs with h
          · subst h; rfl
          · rfl
      · exact absurd h1 h2
      · exact absurd h2 h1
      · rfl
    | idle => simp only [EState.run, gstep, hph, hph', absPhC]
    | looked a cf => simp only [EState.run, gstep, hph, hph', absPhC]
  · cases hph : s.phase i with
    | moving y =>
      simp only [EState.run, gstep, hph, hph', absPhC]
      refine GS.ext' (funext fun j => ?_) (funext fun j => ?_) (funext fun j => ?_)
      · simp only [absSC]
        rw [conf_updC]
        by_cases h : j = i
        · subst h; simp only [↓reduceIte]
          exact (Function.update_self (β := fun _ => P) j y (fun j => (s.conf j).1.1)).symm
        · simp only [h, ↓reduceIte]
          exact (Function.update_of_ne (β := fun _ => P) h y (fun j => (s.conf j).1.1)).symm
      · simp only [absSC]
        rw [conf_updC]
        split_ifs with h
        · subst h; rfl
        · rfl
      · simp only [absSC, Function.update_apply]
        split_ifs with h
        · subst h; rfl
        · rfl
    | idle => simp only [EState.run, gstep, hph, hph', absPhC]
    | looked a cf => simp only [EState.run, gstep, hph, hph', absPhC]


/-- **The program**: three colours, all robots start with the colour `0`, and `rule3` is the rule for
every team. -/
def compassProgram : PlaneUniformProgram axes_opaque_lights_compass where
  c := 3
  init := idleState axes_opaque_lights_compass.memory
  initLight := (0 : Fin 3)
  compute := fun F v => (idleState axes_opaque_lights_compass.memory,
    (rule3 (n := 0) F v).1, (rule3 (n := 0) F v).2)

theorem ruleC_program (n : ℕ) (F : Multiset P) :
    ruleC ((compassProgram.run n).at F) = rule3 F := rfl

/-- **Every admitted event run** of the program forms the pattern, and the robots stop. -/
theorem event_forms (w : PlaneWorld)
    (r : PlaneEventRun axes_opaque_lights_compass ((compassProgram.run w.1).at w.2.pattern))
    (d : PlaneEventCrash r) (hcard : w.2.pattern.card = w.1)
    (hinj : Function.Injective w.2.start) (hnd : w.2.pattern.Nodup)
    (hadm : parts_opaque_lights_compass.eventAdmitted axes_opaque_lights_compass
      (PlaneInstance.initialConf axes_opaque_lights_compass
        ((compassProgram.run w.1).at w.2.pattern) rfl w.2) r d) :
    Survey.PatternFormation.GoalTerminating r.posAt w.2.pattern := by
  obtain ⟨h0, hfr, hcr, hfair, -⟩ := hadm
  have hfr' : ∀ m i, ((show PlaneAdv w.1 from r.adv m).frames i).R = 1 := fun m i =>
    mem_compassFrames_similarity.1 (PlaneUnit.withUnit.left hfr m i)
  have hcr' : d.crashed = ∅ := (Set.ncard_eq_zero hcr.1).1 (Nat.le_zero.1 hcr.2)
  have hnh : ∀ i, ¬ PlaneEventRun.Halts r i := fun i =>
    PlaneEventRun.not_halts (PlaneAlgo.noHalt_of_axes _ rfl) r i
  let alg := (compassProgram.run w.1).at w.2.pattern
  let g : ℕ → GS w.1 (Fin 3) := fun t => absSC alg (r.state t)
  have hIR : IsRun .unlimited (opaqueSight w.1) .rigid (rule3 w.2.pattern) g
      (fun t => (show PlaneAdv w.1 from r.adv t).frames)
      (fun t => (show PlaneAdv w.1 from r.adv t).travel) r.ev := by
    refine ⟨fun t => abs_runC alg (r.state t) (r.adv t) (r.ev t), ?_⟩
    intro i T
    obtain ⟨t, ht, he, y, hy⟩ := hfair i (by rw [hcr']; exact Set.notMem_empty i) (hnh i) T
    refine ⟨t, ht, he, y, ?_⟩
    show absPhC alg i ((r.state t).phase i) = _
    rw [hy]; rfl
  have hg0 : g 0 = ⟨w.2.start, fun _ => 0, fun _ => .idle⟩ := by
    show absSC alg ⟨r.c₀, fun _ => .idle⟩ = _
    rw [h0]; rfl
  exact forms_of_card hcard hnd hinj hIR hfr' hg0

/-- Three robots spread out, with their own positions as the pattern. -/
def threeRobotsC : model_opaque_lights_compass.World :=
  ⟨⟨3, ⟨Compose.spreadConfig, strongSnapshot (n := 3) Compose.spreadConfig⟩⟩, by
      refine ⟨by simp [TeamOk, goal_opaque_lights_compass, Problems.GatherAny], trivial, ?_⟩
      refine ⟨?_, Compose.spreadConfig_injective, fun _ => ?_⟩
      · simp [strongSnapshot]
      · exact Multiset.Nodup.map Compose.spreadConfig_injective Finset.univ.nodup⟩

/-- **[Bose2021Opaque] Thm 8** (p. 25), row `obligation_Bose2021Opaque_opaque_lights_compass_0` at
the variant's model: one program with three colours forms every pattern of distinct points with every
admitted team, from every start on distinct points, under every admitted event run. -/
theorem obligation_Bose2021Opaque_opaque_lights_compass_0 :
    Claims.pattern_formation.obligation_Bose2021Opaque_opaque_lights_compass_0_at_model := by
  show ClaimT model_opaque_lights_compass Bound.finite (Bound.atMost fun _ => 3) Bound.finite
    Bound.finite
  let uu : Compose.UniformAlgo (parts_opaque_lights_compass.readings axes_opaque_lights_compass
      goal_opaque_lights_compass) goal_opaque_lights_compass :=
    ⟨compassProgram, parts_opaque_lights_compass.uniform_admissible axes_opaque_lights_compass
      goal_opaque_lights_compass rfl compassProgram⟩
  have hrun : ∀ w : model_opaque_lights_compass.World,
      Compose.uniformRun axes_opaque_lights_compass goal_opaque_lights_compass
        (parts_opaque_lights_compass.readings axes_opaque_lights_compass goal_opaque_lights_compass)
        (parts_opaque_lights_compass.admitsIdle axes_opaque_lights_compass
          goal_opaque_lights_compass rfl) uu () w.1.1 =
      ⟨w.1.1, compassProgram.run w.1.1, uu.2 _ w.2.1⟩ := by
    intro w
    have hkT : TeamOk goal_opaque_lights_compass.team w.1.1 := w.2.1
    simp only [Compose.uniformRun, hkT, ↓reduceDIte]
    rfl
  refine ⟨uu, 0, ⟨⟨threeRobotsC, ⟨@Compose.composeT_admits axes_opaque_lights_compass
    goal_opaque_lights_compass parts_opaque_lights_compass rfl uu threeRobotsC, trivial⟩⟩,
    ?_, trivial, trivial, ?_⟩⟩
  · intro w _
    show (Compose.modelOf axes_opaque_lights_compass goal_opaque_lights_compass
      (parts_opaque_lights_compass.readings axes_opaque_lights_compass
        goal_opaque_lights_compass)).colours
      (Compose.uniformRun axes_opaque_lights_compass goal_opaque_lights_compass
        (parts_opaque_lights_compass.readings axes_opaque_lights_compass goal_opaque_lights_compass)
        (parts_opaque_lights_compass.admitsIdle axes_opaque_lights_compass
          goal_opaque_lights_compass rfl) uu () w.1.1) ≤ 3
    rw [hrun w]
    exact le_rfl
  · rintro w -
    show (Compose.modelOf axes_opaque_lights_compass goal_opaque_lights_compass
      (parts_opaque_lights_compass.readings axes_opaque_lights_compass
        goal_opaque_lights_compass)).Solves
      (Compose.uniformRun axes_opaque_lights_compass goal_opaque_lights_compass
        (parts_opaque_lights_compass.readings axes_opaque_lights_compass goal_opaque_lights_compass)
        (parts_opaque_lights_compass.admitsIdle axes_opaque_lights_compass
          goal_opaque_lights_compass rfl) uu () w.1.1) w
    rw [hrun w]
    show _ = _ ∧ (if (parts_opaque_lights_compass.readings axes_opaque_lights_compass
      goal_opaque_lights_compass).events then _ else _)
    refine ⟨rfl, ?_⟩
    have hev : (parts_opaque_lights_compass.readings axes_opaque_lights_compass
        goal_opaque_lights_compass).events :=
      (⟨rfl, rfl⟩ : PlaneScheduler.async = PlaneScheduler.async ∧
        axes_opaque_lights_compass.atomicAsync = false)
    simp only [hev, ↓reduceIte]
    intro hw r d hadm
    obtain ⟨hcard, hinj, hset⟩ :
        w.1.2.pattern.card = w.1.1 ∧ Function.Injective w.1.2.start ∧
          (goal_opaque_lights_compass.patternSet = true → w.1.2.pattern.Nodup) := w.2.2.2
    exact event_forms w.1 r d hcard hinj (hset rfl) hadm

end Bridge

end

end MobilityMatters.Survey.PatternFormation.OpaqueCompassAll
