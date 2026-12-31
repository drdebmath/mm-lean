module

public import MobilityMatters.Survey.Scattering.LimitedLower

@[expose] public section

/-!
# `scattering/limited`: every algorithm needs `Ω(n)` expected rounds (hub task #7085)

Source: [Izumi2018Connectivity] (TCS 738, 2018), §4.1, p. 49: Proposition 1 and Theorem 3, "any
scattering algorithm takes `Ω(n)` rounds if the initial configuration is `C`", where `C` is a line of
robots at unit steps with two robots on the middle point. The theorem speaks of every
connectivity-preserving algorithm (abstract p. 42, p. 43), as the two rows do, not only of conservative
ones. Everything is over the coin model `LimitedCoinModel.model_limited_coins` (#7063).

| source | Lean | status |
|---|---|---|
| start `C`, p. 49, with `K` robots on each side of the two middle ones, `n = 2K + 2` | `line`, `line_connected` | DEFINED; connected PROVED |
| Proposition 1, p. 49 (a robot midway between robots at distance 1 does not move) | `stay` | PROVED, for every solver and all coins |
| not in the source: one round from a connected configuration keeps it connected, for all coins | `round_connected` | PROVED, for every solver |
| not in the source: a robot moves at most 2 in one round | `jump` | PROVED, for every solver, connected team of at least 2 |
| Theorem 3, p. 49, induction | `line_inv` | PROVED, FSYNC |
| Theorem 3, p. 49, FSYNC in place of the printed order | `line_expected` | PROVED, for every solver; expected epochs `≥ ⌊K/3⌋ + 1` |
| Theorem 3, p. 49, under the printed round-robin schedule | none | NOT CLAIMED |
| row `obligation_lb_Izumi2018Connectivity_limited_0` | `obligation_lb_Izumi2018Connectivity_limited_0_at_model` | PROVED, `c = 6` |
| row `obligation_optimal_time_limited_lower` (the same statement) | `obligation_optimal_time_limited_lower_at_model` | PROVED, `c = 6` |

**Hypotheses.** "Solver" is `Solver A`: `A` solves every admitted world of the model. No other
hypothesis is used. CPS is a solver (`LimitedCoins.cps_solves`), so the statements are not empty.
The time of the model is the worst case over the allowed adversaries, so the bound against the one
adversary `fsyncAdv` (all robots active, one round is one epoch) suffices. `line_expected` does not
assume that the time is bounded.

**Where the solver property is used.** Only in `round_connected`. A connected configuration `c` is
itself the start of an admitted world, for the same algorithm. An event of probability 1 meets every
cylinder of finitely many coins, and the algorithm reads finitely many, so connectivity after one round
holds for every coin string. `sub_round` applies this to the world that consists of the robots visible
from robot `i` (connected, since all of them see `i`; nonempty, since it contains `i`), where robot `i`
has the same view.

**Gaps of the printed proof** (p. 49), none of which makes the theorem false:
1. The proof says that only the robots `r_k` and `r_(2n-k)` can move in round `k`. It does not argue why
   robots that have already moved cannot come into the range of robots further inside. `jump` repairs
   this: in one round the part of the line still at rest shrinks by at most 3 on each side.
2. The index range `n ≤ k ≤ 2n` gives `2n + 1` robots, not `2n`.
3. Proposition 1 is argued in one sentence (equal destinations have positive probability).
-/

namespace MobilityMatters.Survey.Scattering.LimitedLinearLower

open MeasureTheory
open scoped ENNReal
open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.Plane.CoinRuns
open LimitedCoinModel
open LimitedLower (adj_iff eq_of_antipodal)

noncomputable section

variable {k : ℕ} {A : LocalProgram}

/-! ## One round -/

/-- The view of robot `i` in the frame with the global axes, centred at the robot. -/
def vw (c : Config k) (i : Fin k) : Plane.View .weak :=
  ⟨({ compassFrame with origin := c i } : Frame).toLocal (c i),
    Multiplicity.observe .weak (visiblePositions (.limited 1)
      ({ compassFrame with origin := c i } : Frame) c i)⟩

/-- The displacement of robot `i` with the coins `x`. -/
def dsp (A : LocalProgram) (c : Config k) (i : Fin k) (x : Coin) : P := A.prog (vw c i) x

open Classical in
/-- One round: the robots of `S` move, robot `i` with the coins `x i`. -/
def oneRound (A : LocalProgram) (c : Config k) (S : Set (Fin k)) (x : Fin k → Coin) : Config k :=
  fun i => if i ∈ S then c i + dsp A c i (x i) else c i

theorem toLocal_eq (c : Config k) (i : Fin k) (x : P) :
    ({ compassFrame with origin := c i } : Frame).toLocal x = x - c i := by
  simp [Frame.toLocal, compassFrame, Matrix.one_mulVec]

theorem vw_own (c : Config k) (i : Fin k) : (vw c i).own = 0 := by
  show ({ compassFrame with origin := c i } : Frame).toLocal (c i) = 0
  rw [toLocal_eq, sub_self]

theorem mem_points (c : Config k) (i : Fin k) (r : P) :
    r ∈ points (vw c i) ↔ ∃ j, dist (c i) (c j) ≤ 1 ∧ r = c j - c i := by
  rw [← rel_view c i r]
  show _ ↔ (vw c i).own + r ∈ points (vw c i)
  rw [vw_own, zero_add]

/-- The robot stands on a multiple location exactly if two robots stand at its point. -/
theorem multi_iff (c : Config k) (i : Fin k) :
    Multi (vw c i) ↔ ∃ a b, a ≠ b ∧ c a = c i ∧ c b = c i := by
  classical
  let F : Frame := { compassFrame with origin := c i }
  have hcount : F.toLocal (c i) ∈ ((visibleRobots (.limited 1) c i).val.map fun j => F.toLocal (c j))
      ↔ ∃ j, j ≠ i ∧ c j = c i := by
    simp only [Multiset.mem_map, visibleRobots, Finset.mem_val, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨j, ⟨h1, -⟩, h2⟩
      rw [toLocal_eq, toLocal_eq] at h2
      exact ⟨j, h1, sub_left_injective h2⟩
    · rintro ⟨j, h1, h2⟩
      refine ⟨j, ⟨h1, ?_⟩, by rw [h2]⟩
      show dist (c i) (c j) ≤ 1
      rw [h2, dist_self]; exact zero_le_one
  have h1 : Multi (vw c i) ↔ ∃ j, j ≠ i ∧ c j = c i := by
    rw [← hcount, ← Multiset.count_pos]
    have hc : Multiset.count (F.toLocal (c i)) (visiblePositions (.limited 1) F c i) =
        Multiset.count (F.toLocal (c i))
          ((visibleRobots (.limited 1) c i).val.map fun j => F.toLocal (c j)) + 1 := by
      rw [visiblePositions, Multiset.count_cons_self]
    constructor
    · intro h
      obtain ⟨a, -, h2⟩ := Finset.mem_image.1 h
      obtain ⟨h3, h4⟩ := Prod.mk.inj h2
      have h3' : a = F.toLocal (c i) := h3
      rw [h3'] at h4
      have h5 := Occupancy.ofCount_multiple.1 h4
      have h6 : ¬ Multiset.count (F.toLocal (c i)) (visiblePositions (.limited 1) F c i) = 1 := h5
      omega
    · intro h
      refine Finset.mem_image.2 ⟨F.toLocal (c i), ?_, ?_⟩
      · rw [Multiset.mem_toFinset]; exact Multiset.mem_cons_self _ _
      · have : Occupancy.ofCount (Multiset.count (F.toLocal (c i))
            (visiblePositions (.limited 1) F c i)) = .multiple := by
          rw [Occupancy.ofCount_multiple]
          omega
        exact Prod.ext rfl this
  rw [h1]
  constructor
  · rintro ⟨j, hj, h⟩
    exact ⟨j, i, hj, h, rfl⟩
  · rintro ⟨a, b, hab, ha, hb⟩
    by_cases h : a = i
    · exact ⟨b, fun hbi => hab (h.trans hbi.symm), hb⟩
    · exact ⟨a, h, ha⟩

/-- Robots with the same visible points and the same own multiplicity move alike. -/
theorem dsp_congr {k' : ℕ} {c : Config k} {c' : Config k'} {i : Fin k} {i' : Fin k'}
    (h1 : ∀ r, (∃ j, dist (c i) (c j) ≤ 1 ∧ r = c j - c i) ↔
      ∃ j, dist (c' i') (c' j) ≤ 1 ∧ r = c' j - c' i')
    (h2 : (∃ a b, a ≠ b ∧ c a = c i ∧ c b = c i) ↔ ∃ a b, a ≠ b ∧ c' a = c' i' ∧ c' b = c' i')
    (x : Coin) : dsp A c i x = dsp A c' i' x := by
  refine A.localWeak _ _ x (by rw [vw_own, vw_own]) ?_ (by rw [multi_iff, multi_iff]; exact h2)
  ext r
  rw [mem_points, mem_points]
  exact h1 r

/-- A round of the run with global axes is `oneRound`. -/
theorem run_succ (A : LocalProgram) (s : Config k) (adv : AdaptAdv k)
    (hf : ∀ ω t i, adv.frames ω t i = compassFrame) (ω : CoinOutcome k) (t : ℕ) :
    adaptRun (.limited 1) .rigid A.prog s adv ω (t + 1) =
      oneRound A (adaptRun (.limited 1) .rigid A.prog s adv ω t) (adv.active ω t) (ω.tape t) := by
  classical
  funext i
  rw [adaptRun_succ]
  set c := adaptRun (.limited 1) .rigid A.prog s adv ω t
  unfold oneRound
  split_ifs with hi
  · rw [coinStep_active _ _ _ _ _ _ hi]
    have hF : (adv.planeAdv ω t c).frames i = { compassFrame with origin := c i } := by
      show ({ adv.frames ω t i with origin := c i } : Frame) = _
      rw [hf]
    simp only [planeMove, hF]
    have e := Frame.toLocal_toGlobal ({ compassFrame with origin := c i } : Frame) (dsp A c i (ω.tape t i))
    rw [toLocal_eq] at e
    exact (sub_eq_iff_eq_add'.1 e)
  · exact coinStep_inactive _ _ _ _ _ _ hi

/-! ## A solver keeps every connected configuration connected, for all coins -/

/-- `A` solves every admitted world: the premise of the two rows. -/
def Solver (A : LocalProgram) : Prop := ∀ w : LimitedWorld, w.Admitted → SolvesLimited A w

/-- The robots of `S` first, then all robots, with the global axes. -/
def firstAdv (S : Set (Fin k)) : CoinAdv k where
  sched := fun t => if t = 0 then S else Set.univ
  frames := fun _ _ => compassFrame
  travel := fun _ _ => 1

/-- An event of probability 1 contains an outcome with any prescribed first coins of round 0. -/
theorem exists_outcome {G : CoinOutcome k → Prop} (hG : ProbOne (coinLaw k) G) (m : ℕ)
    (x : Fin k → Coin) : ∃ ω, G ω ∧ ∀ i, ∀ b < m, ω (0, i, b) = x i b := by
  classical
  obtain ⟨E, hE, h1, h⟩ := hG
  let I : Finset (ℕ × Fin k × ℕ) := {0} ×ˢ (Finset.univ ×ˢ Finset.range m)
  let C : Set (CoinOutcome k) := Set.pi (I : Set (ℕ × Fin k × ℕ)) fun q => {x q.2.1 q.2.2}
  have hC : coinLaw k C ≠ 0 := by
    have : coinLaw k C = ∏ q ∈ I, _ :=
      Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)
    rw [this, Finset.prod_ne_zero_iff]
    intro q _
    rw [fairCoin_face]
    simp
  have hEc : coinLaw k Eᶜ = 0 := (prob_compl_eq_zero_iff hE).2 h1
  obtain ⟨ω, hω, hωE⟩ : ∃ ω ∈ C, ω ∈ E := by
    by_contra hcon
    push Not at hcon
    exact hC (measure_mono_null (fun ω hω => hcon ω hω) hEc)
  refine ⟨ω, h ω hωE, fun i b hb => ?_⟩
  exact hω (0, i, b) (by simp [I, hb])

/-- **Connectivity after one round, for all coins.** -/
theorem round_connected (hA : Solver A) {c : Config k} (hc : (visibilityGraph 1 c).Connected)
    {S : Set (Fin k)} (hS : S.Nonempty) (x : Fin k → Coin) :
    (visibilityGraph 1 (oneRound A c S x)).Connected := by
  classical
  have hk : 1 ≤ k := by
    obtain ⟨i⟩ := hc.nonempty
    exact Nat.one_le_iff_ne_zero.2 fun h => by subst h; exact i.elim0
  have hss : IsSSync (firstAdv S).sched := by
    refine ⟨fun t => ?_, fun a t => ⟨t + 1, by omega, by simp [firstAdv]⟩⟩
    by_cases h : t = 0
    · simpa [firstAdv, h] using hS
    · exact ⟨⟨0, hk⟩, by simp [firstAdv, h]⟩
  have hall : Allowed A ⟨k, c⟩ (ofOblivious (firstAdv S)) :=
    ⟨(fair_ofOblivious_iff _).2 hss, fun _ _ _ => rfl, crashBound_ofOblivious _ _,
      seesChoices_ofOblivious _ _ _⟩
  obtain ⟨ω, hω, hx⟩ := exists_outcome (hA ⟨k, c⟩ ⟨hk, hc⟩ _ hall) A.bits x
  have h1 : (visibilityGraph 1 (adaptRun (.limited 1) .rigid A.prog c (ofOblivious (firstAdv S)) ω
      (0 + 1))).Connected := hω.2 1
  rw [run_succ A c _ (fun _ _ _ => rfl)] at h1
  have hact : (ofOblivious (firstAdv S)).active ω 0 = S := by
    simp [AdaptAdv.active, ofOblivious, firstAdv]
  rw [hact, adaptRun_zero] at h1
  have he : oneRound A c S (ω.tape 0) = oneRound A c S x := by
    funext i
    unfold oneRound dsp
    rw [A.reads (vw c i) (ω.tape 0 i) (x i) (fun b hb => hx i b hb)]
  rwa [he] at h1

/-- A connected graph has an edge that leaves a given proper nonempty set of robots. -/
theorem exists_leaving {c : Config k} (hc : (visibilityGraph 1 c).Connected) (T : Set (Fin k))
    {a b : Fin k} (ha : a ∈ T) (hb : b ∉ T) :
    ∃ a ∈ T, ∃ b ∉ T, dist (c a) (c b) ≤ 1 := by
  obtain ⟨p⟩ := hc.preconnected a b
  obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart T ha hb
  exact ⟨d.fst, h1, d.snd, h2, ((adj_iff c _ _).1 d.adj).2⟩

open Classical in
/-- **The world of the robots visible from robot `i`.** Some robots `S` at the point of `i` (`i` among
them) are active with equal coins. Afterwards the visible robots are still connected. -/
theorem sub_round (hA : Solver A) {c : Config k} {i : Fin k} {S : Set (Fin k)} (hi : i ∈ S)
    (hS : ∀ j ∈ S, c j = c i) (x : Coin) (T : Set (Fin k)) {a b : Fin k}
    (ha : dist (c i) (c a) ≤ 1) (haT : a ∈ T) (hb : dist (c i) (c b) ≤ 1) (hbT : b ∉ T) :
    ∃ a ∈ T, ∃ b ∉ T, dist (c i) (c a) ≤ 1 ∧ dist (c i) (c b) ≤ 1 ∧
      dist (if a ∈ S then c i + dsp A c i x else c a)
        (if b ∈ S then c i + dsp A c i x else c b) ≤ 1 := by
  let V := {j : Fin k // dist (c i) (c j) ≤ 1}
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let c' : Config (Fintype.card V) := fun l => c (e l).1
  let o : V := ⟨i, by simp⟩
  have hoc : c' (e.symm o) = c i := by simp [c', o]
  have hstar : ∀ l, (visibilityGraph 1 c').Reachable (e.symm o) l := by
    intro l
    by_cases h : e.symm o = l
    · rw [h]
    · refine SimpleGraph.Adj.reachable ((adj_iff c' _ _).2 ⟨h, ?_⟩)
      rw [hoc]; exact (e l).2
  have hc' : (visibilityGraph 1 c').Connected :=
    { preconnected := fun l m => (hstar l).symm.trans (hstar m), nonempty := ⟨e.symm o⟩ }
  have h := round_connected hA hc' (S := {l | (e l).1 ∈ S}) ⟨e.symm o, by simpa [o] using hi⟩
    (fun _ => x)
  have hval : ∀ l, oneRound A c' {l | (e l).1 ∈ S} (fun _ => x) l =
      if (e l).1 ∈ S then c i + dsp A c i x else c (e l).1 := by
    intro l
    unfold oneRound
    by_cases hl : (e l).1 ∈ S
    · have hcl : c' l = c i := hS _ hl
      have hd : dsp A c' l x = dsp A c i x := by
        refine dsp_congr (fun r => ?_) ?_ x
        · rw [hcl]
          constructor
          · rintro ⟨m, h1, h2⟩; exact ⟨(e m).1, h1, h2⟩
          · rintro ⟨j, h1, h2⟩; exact ⟨e.symm ⟨j, h1⟩, by simpa [c'] using h1, by simpa [c'] using h2⟩
        · rw [hcl]
          constructor
          · rintro ⟨p, q, hpq, h1, h2⟩
            exact ⟨(e p).1, (e q).1, fun hh => hpq (e.injective (Subtype.ext hh)), h1, h2⟩
          · rintro ⟨p, q, hpq, h1, h2⟩
            refine ⟨e.symm ⟨p, by rw [h1, dist_self]; exact zero_le_one⟩,
              e.symm ⟨q, by rw [h2, dist_self]; exact zero_le_one⟩, fun hh => hpq ?_, ?_, ?_⟩
            · exact congrArg Subtype.val (e.symm.injective hh)
            · simpa [c'] using h1
            · simpa [c'] using h2
      rw [ite_eq_left (show l ∈ {l | (e l).1 ∈ S} from hl), ite_eq_left hl, hd, hcl]
    · rw [ite_eq_right (show l ∉ {l | (e l).1 ∈ S} from hl), ite_eq_right hl]
  obtain ⟨p, hp, q, hq, hd⟩ := exists_leaving h {l | (e l).1 ∈ T} (a := e.symm ⟨a, ha⟩)
    (b := e.symm ⟨b, hb⟩) (by simpa using haT) (by simpa using hbT)
  rw [hval, hval] at hd
  exact ⟨(e p).1, hp, (e q).1, hq, (e p).2, (e q).2, hd⟩

/-- **Jump.** In a connected team of at least two robots a robot moves at most 2, for all coins. -/
theorem jump (hA : Solver A) {c : Config k} (hc : (visibilityGraph 1 c).Connected) {i j : Fin k}
    (hij : j ≠ i) (x : Coin) : ‖dsp A c i x‖ ≤ 2 := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := exists_leaving hc {i} (Set.mem_singleton i) (b := j) (by simpa using hij)
  obtain rfl : a = i := ha
  obtain ⟨p, hp, q, hq, -, h2, h3⟩ := sub_round hA (S := {a}) (Set.mem_singleton a)
    (by rintro _ rfl; rfl) x {a} (by simp) (Set.mem_singleton a) hab hb
  obtain rfl : p = a := hp
  rw [ite_eq_left (Set.mem_singleton p), ite_eq_right hq] at h3
  have h4 := dist_triangle (c p + dsp A c p x) (c q) (c p)
  rw [dist_comm (c q) (c p)] at h4
  have h5 : dist (c p + dsp A c p x) (c p) = ‖dsp A c p x‖ := by simp [dist_eq_norm]
  linarith

/-- If robot `i` sees only robots at its own point and at `± u` around it, and one at `+ u`, its
destination is within distance 1 of `+ u`. -/
theorem near_side (hA : Solver A) {c : Config k} {i a : Fin k} {u : P} (hu : ‖u‖ = 1)
    (hsee : ∀ j, dist (c i) (c j) ≤ 1 → c j = c i ∨ c j = c i + u ∨ c j = c i - u)
    (ha : c a = c i + u) (x : Coin) : dist (c i + dsp A c i x) (c i + u) ≤ 1 := by
  classical
  have hu0 : u ≠ 0 := fun h => by rw [h, norm_zero] at hu; exact zero_ne_one hu
  have hne : c i ≠ c i + u := fun h => hu0 (by simpa using h)
  obtain ⟨p, hp, q, hq, -, h2, h3⟩ := sub_round hA (c := c) (i := i) (S := {j | c j = c i}) rfl
    (fun _ h => h) x {j | c j = c i + u} (a := a) (b := i)
    (by rw [ha, dist_eq_norm]; simp [hu]) ha (by simp) hne
  have hp' : c p = c i + u := hp
  have hpS : p ∉ {j | c j = c i} := fun h => hne ((show c p = c i from h).symm.trans hp')
  rw [ite_eq_right hpS, hp'] at h3
  rcases hsee q h2 with h | h | h
  · rw [ite_eq_left (show q ∈ {j | c j = c i} from h)] at h3
    rwa [dist_comm]
  · exact absurd h hq
  · have hqS : q ∉ {j | c j = c i} := fun h' => hu0 (by
      have h'' : c q = c i := h'
      rw [h] at h''; simpa using h'')
    rw [ite_eq_right hqS, h, dist_eq_norm] at h3
    have e : c i + u - (c i - u) = (2 : ℝ) • u := by rw [two_smul]; abel
    rw [e, norm_smul, hu] at h3
    norm_num at h3

/-- **Proposition 1** (p. 49). A robot that sees only robots at its own point and at two antipodal
points at distance 1, with a robot at each of them, does not move, for all coins. Several robots at
one of the three points are allowed. -/
theorem stay (hA : Solver A) {c : Config k} {i a b : Fin k} {u : P} (hu : ‖u‖ = 1)
    (hsee : ∀ j, dist (c i) (c j) ≤ 1 → c j = c i ∨ c j = c i + u ∨ c j = c i - u)
    (ha : c a = c i + u) (hb : c b = c i - u) (x : Coin) : c i + dsp A c i x = c i := by
  refine eq_of_antipodal hu (near_side hA hu hsee ha x) ?_
  have := near_side hA (c := c) (i := i) (u := -u) (by rwa [norm_neg]) (a := b) (fun j hj => ?_)
    (by rw [hb, sub_eq_add_neg]) x
  · rwa [← sub_eq_add_neg] at this
  · rw [← sub_eq_add_neg, sub_neg_eq_add]
    rcases hsee j hj with h | h | h
    exacts [Or.inl h, Or.inr (Or.inr h), Or.inr (Or.inl h)]

/-! ## The line of p. 49 -/

/-- The place of a robot on the line: `-K, …, K`, and one more robot at `0`. -/
def lz (K : ℕ) (i : Fin (2 * K + 2)) : ℤ := if (i : ℕ) = 2 * K + 1 then 0 else (i : ℤ) - K

/-- **The start `C`** (p. 49): robots at unit steps on a line, two of them on the middle point. -/
def line (K : ℕ) : Config (2 * K + 2) := fun i => !₂[(lz K i : ℝ), 0]

theorem lz_le (K : ℕ) (i : Fin (2 * K + 2)) : |lz K i| ≤ K := by
  have := i.2
  unfold lz
  split_ifs
  · simp
  · rw [abs_le]; omega

theorem lz_surj {K : ℕ} {z : ℤ} (hz : |z| ≤ K) : ∃ i, lz K i = z := by
  rw [abs_le] at hz
  refine ⟨⟨(z + K).toNat, by omega⟩, ?_⟩
  unfold lz
  have : ((z + K).toNat : ℤ) = z + K := Int.toNat_of_nonneg (by omega)
  rw [ite_eq_right (by show ¬ (z + K).toNat = 2 * K + 1; omega)]
  show ((z + K).toNat : ℤ) - K = z
  omega

theorem line_dist (K : ℕ) (i j : Fin (2 * K + 2)) :
    dist (line K i) (line K j) = ((|lz K i - lz K j| : ℤ) : ℝ) := by
  have h := dist_sq (line K i) (line K j)
  simp only [line, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self] at h
  rw [Int.cast_abs, Int.cast_sub, ← abs_of_nonneg (dist_nonneg (x := line K i) (y := line K j)),
    ← sq_eq_sq_iff_abs_eq_abs]
  simp only [line]
  rw [h]; ring

theorem line_norm (K : ℕ) (i : Fin (2 * K + 2)) : ‖line K i‖ = ((|lz K i| : ℤ) : ℝ) := by
  have h := dist_sq (line K i) 0
  rw [dist_zero_right] at h
  simp only [line, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply, sub_zero] at h
  rw [Int.cast_abs, ← abs_of_nonneg (norm_nonneg (line K i)), ← sq_eq_sq_iff_abs_eq_abs]
  simp only [line]
  rw [h]; ring

theorem line_connected (K : ℕ) : (visibilityGraph 1 (line K)).Connected := by
  obtain ⟨o, ho⟩ := lz_surj (K := K) (z := 0) (by simp)
  have hstep : ∀ i j, |lz K i - lz K j| ≤ 1 → (visibilityGraph 1 (line K)).Reachable i j := by
    intro i j h
    by_cases hij : i = j
    · rw [hij]
    · refine SimpleGraph.Adj.reachable ((adj_iff _ _ _).2 ⟨hij, ?_⟩)
      rw [line_dist]; exact_mod_cast h
  have hreach : ∀ m : ℕ, ∀ i, (lz K i).natAbs = m → (visibilityGraph 1 (line K)).Reachable i o := by
    intro m
    induction m with
    | zero => intro i hi; exact hstep i o (by rw [ho, Int.natAbs_eq_zero.1 hi]; simp)
    | succ m ih =>
      intro i hi
      have hK := lz_le K i
      rw [abs_le] at hK
      rcases lt_or_ge 0 (lz K i) with h | h
      · obtain ⟨j, hj⟩ := lz_surj (K := K) (z := lz K i - 1) (by rw [abs_le]; omega)
        exact (hstep i j (by rw [hj]; simp)).trans (ih j (by omega))
      · obtain ⟨j, hj⟩ := lz_surj (K := K) (z := lz K i + 1) (by rw [abs_le]; omega)
        exact (hstep i j (by rw [hj]; simp)).trans (ih j (by omega))
  exact { preconnected := fun i j => (hreach _ i rfl).trans (hreach _ j rfl).symm, nonempty := ⟨o⟩ }

/-- The world of the line. -/
def lineWorld (K : ℕ) : LimitedWorld := ⟨2 * K + 2, line K⟩

theorem lineWorld_admitted (K : ℕ) : (lineWorld K).Admitted :=
  ⟨by show 1 ≤ 2 * K + 2; omega, line_connected K⟩

/-- The part of the line up to distance `R` from the middle is at rest; all other robots are farther
than `R` from the middle. -/
def Inv (K : ℕ) (R : ℤ) (c : Config (2 * K + 2)) : Prop :=
  ∀ i, (|lz K i| ≤ R → c i = line K i) ∧ (R < |lz K i| → (R : ℝ) < ‖c i‖)

/-- One round, all robots active, costs at most 3 = range 1 + jump 2. -/
theorem inv_step (hA : Solver A) {K : ℕ} {R : ℤ} (hR : R ≤ K) {c : Config (2 * K + 2)}
    (hc : (visibilityGraph 1 c).Connected) (h : Inv K R c) (x : Fin (2 * K + 2) → Coin) :
    Inv K (R - 3) (oneRound A c Set.univ x) := by
  classical
  have hval : ∀ i, oneRound A c Set.univ x i = c i + dsp A c i (x i) := fun i =>
    ite_eq_left (Set.mem_univ i)
  have hrest : ∀ i, |lz K i| ≤ R - 1 → oneRound A c Set.univ x i = line K i := by
    intro i hi
    have hci : c i = line K i := (h i).1 (by omega)
    have hz := abs_le.1 hi
    let u : P := !₂[1, 0]
    have hu : ‖u‖ = 1 := (LimitedCoinModel.norm_one u).2 (by simp [u])
    have hplus : ∀ j, lz K j = lz K i + 1 → line K j = line K i + u := by
      intro j hj
      ext l; fin_cases l <;> simp [line, hj, u]
    have hminus : ∀ j, lz K j = lz K i - 1 → line K j = line K i - u := by
      intro j hj
      ext l; fin_cases l <;> simp [line, hj, u]
    obtain ⟨a, ha⟩ := lz_surj (K := K) (z := lz K i + 1) (by rw [abs_le]; omega)
    obtain ⟨b, hb⟩ := lz_surj (K := K) (z := lz K i - 1) (by rw [abs_le]; omega)
    have hca : c a = c i + u := by
      rw [hci, (h a).1 (by rw [ha, abs_le]; omega), hplus a ha]
    have hcb : c b = c i - u := by
      rw [hci, (h b).1 (by rw [hb, abs_le]; omega), hminus b hb]
    rw [hval, stay hA hu ?_ hca hcb, hci]
    intro j hj
    rcases le_or_gt |lz K j| R with hjR | hjR
    · have hcj := (h j).1 hjR
      rw [hci, hcj, line_dist] at hj
      have hj' : |lz K i - lz K j| ≤ 1 := by exact_mod_cast hj
      rw [abs_le] at hj'
      rw [hci, hcj]
      have h3 : lz K j = lz K i ∨ lz K j = lz K i + 1 ∨ lz K j = lz K i - 1 := by omega
      rcases h3 with h3 | h3 | h3
      · left; simp only [line, h3]
      · exact Or.inr (Or.inl (hplus j h3))
      · exact Or.inr (Or.inr (hminus j h3))
    · exfalso
      have h1 := (h j).2 hjR
      have h2 : ‖c i‖ ≤ (R : ℝ) - 1 := by
        rw [hci, line_norm]; exact_mod_cast hi
      have h3 := norm_sub_norm_le (c j) (c i)
      rw [← dist_eq_norm, dist_comm] at h3
      linarith
  intro i
  refine ⟨fun hi => hrest i (by omega), fun hi => ?_⟩
  rcases le_or_gt |lz K i| (R - 1) with h1 | h1
  · rw [hrest i h1, line_norm]
    exact_mod_cast hi
  · have hn : (R : ℝ) ≤ ‖c i‖ := by
      rcases le_or_gt |lz K i| R with h2 | h2
      · rw [(h i).1 h2, line_norm]
        have : R ≤ |lz K i| := by omega
        exact_mod_cast this
      · exact ((h i).2 h2).le
    obtain ⟨j, hj⟩ : ∃ j : Fin (2 * K + 2), j ≠ i := exists_ne i
    have h3 := jump hA hc hj (x i)
    have h4 := norm_sub_norm_le (c i) (-dsp A c i (x i))
    rw [sub_neg_eq_add, norm_neg] at h4
    rw [hval]
    push_cast
    linarith

/-- **Theorem 3, the induction** (p. 49, repaired): after `t` rounds the part of the line up to distance
`K - 3 t` from the middle is at rest, for all coins, and the team is connected. -/
theorem line_inv (hA : Solver A) (K : ℕ) (ω : CoinOutcome (2 * K + 2)) (t : ℕ) :
    (visibilityGraph 1 (runOf A (lineWorld K) (fsyncAdv (2 * K + 2)) ω t)).Connected ∧
      Inv K (K - 3 * t) (runOf A (lineWorld K) (fsyncAdv (2 * K + 2)) ω t) := by
  induction t with
  | zero =>
    refine ⟨line_connected K, fun i => ⟨fun _ => rfl, fun hi => ?_⟩⟩
    have := lz_le K i
    exfalso
    push_cast at hi
    omega
  | succ t ih =>
    have hs : runOf A (lineWorld K) (fsyncAdv (2 * K + 2)) ω (t + 1) =
        oneRound A (runOf A (lineWorld K) (fsyncAdv (2 * K + 2)) ω t) Set.univ (ω.tape t) := by
      have hact : (fsyncAdv (2 * K + 2)).active ω t = Set.univ := by
        simp [AdaptAdv.active, fsyncAdv]
      have := run_succ A (line K) (fsyncAdv (2 * K + 2)) (fun _ _ _ => rfl) ω t
      rw [hact] at this
      exact this
    rw [hs]
    refine ⟨round_connected hA ih.1 (Set.univ_nonempty (α := Fin (2 * K + 2))) _, ?_⟩
    have := inv_step hA (by omega) ih.1 ih.2 (ω.tape t)
    rwa [show ((K : ℤ) - 3 * ((t + 1 : ℕ) : ℤ)) = K - 3 * t - 3 by push_cast; ring]

/-- A run from the line that is scattered in round `T` has `K < 3 T`. -/
theorem scattered_late (hA : Solver A) (K : ℕ) (ω : CoinOutcome (2 * K + 2)) {T : ℕ}
    (hT : IsScattered (runOf A (lineWorld K) (fsyncAdv (2 * K + 2)) ω T)) : K < 3 * T := by
  by_contra hcon
  have h := (line_inv hA K ω T).2
  let a : Fin (2 * K + 2) := ⟨K, by omega⟩
  let b : Fin (2 * K + 2) := ⟨2 * K + 1, by omega⟩
  have ha : lz K a = 0 := by
    unfold lz
    rw [ite_eq_right (show ¬ K = 2 * K + 1 by omega)]
    exact sub_self _
  have hb : lz K b = 0 := ite_eq_left rfl
  have hR : (0 : ℤ) ≤ K - 3 * T := by omega
  have e : a = b := hT (by
    rw [(h a).1 (by rw [ha]; simpa using hR), (h b).1 (by rw [hb]; simpa using hR)]
    simp only [line, ha, hb])
  have : K = 2 * K + 1 := congrArg Fin.val e
  omega

/-- In FSYNC every round is an epoch. -/
theorem full_epochs (m : ℕ) : ∀ a, EpochsBetween (fun _ => (Set.univ : Set (Fin k))) m a (a + m) := by
  induction m with
  | zero => intro a; exact le_rfl
  | succ m ih =>
    intro a
    refine ⟨a + 1, ⟨Nat.le_succ a, fun i => ⟨a, le_rfl, Nat.lt_succ_self a, trivial⟩⟩, ?_⟩
    have := ih (a + 1)
    rwa [show a + 1 + m = a + (m + 1) by omega] at this

/-- **[Izumi2018Connectivity] Theorem 3 (p. 49), with FSYNC in place of the printed schedule**: from the
line of `n = 2K + 2` robots, every solver needs at least `⌊K/3⌋ + 1` expected epochs until the robots
are scattered for good. No bound on the time of the solver is assumed. -/
theorem line_expected (hA : Solver A) (K : ℕ) :
    ((K / 3 + 1 : ℕ) : ℝ≥0∞) ≤ ∫⁻ ω, ((lastEpochs ((fsyncAdv (lineWorld K).n).sched ω)
      (runOf A (lineWorld K) (fsyncAdv (lineWorld K).n) ω) : ℕ∞) : ℝ≥0∞)
        ∂(coinLaw (lineWorld K).n) := by
  classical
  have hpt : ∀ ω, ((K / 3 + 1 : ℕ) : ℝ≥0∞) ≤ ((lastEpochs ((fsyncAdv (lineWorld K).n).sched ω)
      (runOf A (lineWorld K) (fsyncAdv (lineWorld K).n) ω) : ℕ∞) : ℝ≥0∞) := by
    intro ω
    have h : ((K / 3 + 1 : ℕ) : ℕ∞) ≤ lastEpochs ((fsyncAdv (lineWorld K).n).sched ω)
        (runOf A (lineWorld K) (fsyncAdv (lineWorld K).n) ω) := by
      refine le_iInf₂ fun T hT => ?_
      have h1 : K < 3 * T := scattered_late hA K ω (hT T le_rfl)
      have h2 : T ≤ epochsUpTo ((fsyncAdv (lineWorld K).n).sched ω) T := by
        unfold epochsUpTo
        refine Nat.le_findGreatest le_rfl ?_
        have := full_epochs (k := (lineWorld K).n) T 0
        rwa [zero_add] at this
      exact_mod_cast (show K / 3 + 1 ≤ T by omega).trans h2
    exact_mod_cast ENat.toENNReal_le.2 h
  calc ((K / 3 + 1 : ℕ) : ℝ≥0∞)
      = ∫⁻ _, ((K / 3 + 1 : ℕ) : ℝ≥0∞) ∂(coinLaw (lineWorld K).n) := by
        rw [lintegral_const, measure_univ, mul_one]
    _ ≤ _ := lintegral_mono hpt

/-! ## The two rows -/

/-- The common statement of the two rows, for every solver of the model, with `c = 6`. -/
theorem needs_linear : NeedsOmegaTimeT model_limited_coins (fun w => model_limited_coins.size w) := by
  intro A hsol
  have hA : Solver A := fun w hw => hsol w hw trivial
  refine ⟨6, by norm_num, fun N => ⟨lineWorld N, lineWorld_admitted N, trivial, ?_, ?_⟩⟩
  · show N ≤ 2 * N + 2
    omega
  · by_cases hb : model_limited_coins.timeBounded A (lineWorld N)
    · right
      have hm : ExpTimeLe A (lineWorld N) (model_limited_coins.time A (lineWorld N)) :=
        Nat.sInf_mem (s := {m | ExpTimeLe A (lineWorld N) m}) hb
      have h := (line_expected hA N).trans (hm _ (fsync_allowed A (lineWorld_admitted N).1))
      have h' : N / 3 + 1 ≤ model_limited_coins.time A (lineWorld N) := by exact_mod_cast h
      show 2 * N + 2 ≤ 6 * model_limited_coins.time A (lineWorld N) + 6
      omega
    · exact Or.inl hb

/-- Row `obligation_lb_Izumi2018Connectivity_limited_0`: `Ω(n)` expected rounds, for every solver. -/
theorem obligation_lb_Izumi2018Connectivity_limited_0_at_model :
    Claims.scattering.obligation_lb_Izumi2018Connectivity_limited_0 model_limited_coins
      model_limited_coins_assumptions := needs_linear

/-- Row `obligation_optimal_time_limited_lower`: the same statement. -/
theorem obligation_optimal_time_limited_lower_at_model :
    Claims.scattering.obligation_optimal_time_limited_lower model_limited_coins
      model_limited_coins_assumptions := needs_linear

end

end MobilityMatters.Survey.Scattering.LimitedLinearLower
