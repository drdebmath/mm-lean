module

public import MobilityMatters.Formalization.Bound.GrayHoleExploration.RingF2fUnknown
public import MobilityMatters.Survey.GrayHoleExploration.RingCoords
public import MobilityMatters.Survey.GrayHoleExploration.RingUnknownLower

@[expose] public section

/-!
# Four agents that talk only when they meet fail on a ring of unknown size (hub task #6264)

Every protocol for at most four co-located honest agents with face-to-face communication fails on
some oriented ring with at least `n₀` nodes, for every `n₀`: a lower bound on the size does not help.

## Table: source → Lean name → status

| Source | Lean name | Status |
|---|---|---|
| [Bhattacharya2026GrayHole] Thm 6 p. 26, row `obligation_lb_Bhattacharya2026GrayHole_ring_f2f_unknown_0` | `ring_f2f_unknown_lb` | PROVED |
| the same for a fixed protocol, all sizes `n ≥ n₀` | `four_agents_fail` | PROVED |
| Lemma 8 p. 25, at most two agents left | `two_left` | PROVED |
| Thm 6, Case 2a | `enter` | PROVED |
| Thm 6, Case 2b, the rings `R₁`, `R₂`, `R₃` of Fig. 10 | `three_left` (one or two agents left: `endgame_one`, `endgame_two`) | PROVED |
| Observation 2, equal views on rings of different sizes | `sim_step`, `At.quiet`, `At.exit` | PROVED |

## Proof

The agents are followed on a line (`LC`): the home is `0`, and a ring of size `n` is the line modulo
`n`.  `quiet` is the run on the line in which nobody is destroyed.  `At n g t L` says that on the ring
of size `n` with the hole at `g` the adversary can produce the line configuration `L` at the start of
round `t`.  As long as the living agents stay in a window of `n` consecutive nodes, a round of the ring
is a round of the line, in which an active hole removes the agents that start at it or enter it.

1. Let `a` be the first agent that moves to distance two from the home, from `-1` to `-2` (else mirror
   the line, `quiet_neg`).  If another agent uses `-1` in that round, a hole at `-1` leaves two agents.
   Otherwise three agents are left, and the hole may be `-1` or `-2`.
2. `enter`: if an agent moves to `-1` later, the hole `-1` destroys it.
3. `far`: if nobody does, some agent moves from `d` to `d + 1`, for every large `d`.  The rings of
   `d + 1` and `d + 2` nodes with hole `-1`, and of `d + 2` nodes with hole `-2`, then stay
   indistinguishable, and the last agents cannot leave `0, …, d - 1` (`endgame_one`, `endgame_two`).

## Declared deviations

* The row is read over the class `n₀ ≤ n`, for every `n₀` (ruling of audit #2491): every algorithm for
  at most four agents fails on some admitted instance of the class.
* The memory of the agents is not restricted, which makes the lower bound stronger.
* Lemma 8 is proved by induction on the number of living agents, so the adversary acts in one round at
  a time; the source lets it act in every round in which an agent moves from the home to the hole.
* The agents do not recognise the home: the model gives them no home flag.  In the source (Sect. 1.1)
  the nodes are anonymous except for the home.  So this row is weaker than Theorem 6 on this point.
-/

namespace MobilityMatters.Survey.GrayHoleExploration.Rows.RingF2fUnknownLower

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GrayHole
open MobilityMatters.Survey.GrayHoleExploration.Models
open MobilityMatters.Survey.GrayHoleExploration.RingCoords
-- the old full names of the shared declarations still resolve (hub task 6479)
export MobilityMatters.Survey.GrayHoleExploration.RingUnknownLower
  (dvd_two first_fail ringG ringG_oriented pr pr_val pr_iff mv ent mv_bound mv_neg moveTo_pr ndvd
    home pr_zero)

/-! ## The line system -/

/-- A configuration on the line. -/
structure LC (k : ℕ) where
  pos : Fin k → ℤ
  alive : Fin k → Bool
  entry : Fin k → Option ℕ
  state : Fin k → ℕ

variable {k : ℕ} (P : Proto) (s : ℤ)

/-- What an agent sees on the line. -/
def lview (L : LC k) (a : Fin k) : View where
  deg := 2
  entry := L.entry a
  mates := (List.finRange k).filterMap fun j =>
    if j ≠ a ∧ L.alive j = true ∧ L.pos j = L.pos a then some (j.val, P.say (L.state j)) else none
  board := []
  pebbles := 0
  carry := 0

/-- What an agent does on the line. -/
def lact (L : LC k) (a : Fin k) : ℕ × Action := P.act (L.state a) (lview P L a)

/-- A round on the line in which nobody is destroyed. -/
def lq (L : LC k) : LC k where
  pos a := L.pos a + mv s (lact P L a).2.move
  alive := L.alive
  entry a := ent (L.entry a) (lact P L a).2.move
  state a := (lact P L a).1

/-- The configuration after the agents of `K` are destroyed. -/
def kill (L : LC k) (K : Fin k → Bool) : LC k := { L with alive := fun a => L.alive a && !K a }

/-- The quiet run on the line. -/
def quiet (L : LC k) : ℕ → LC k
  | 0 => L
  | i + 1 => lq P s (quiet L i)

/-- The number of living agents. -/
def cnt (L : LC k) : ℕ := (Finset.univ.filter fun a => L.alive a = true).card

variable {P s}

/-- Destroying no agent leaves a line configuration unchanged: for every `L : LC k`,
-- `kill L (fun _ => false) = L`. -/
theorem kill_none (L : LC k) : kill L (fun _ => false) = L := by
  cases L
  simp [kill]

/-- For a line configuration `L`, a destruction predicate `K`, and an agent `a`,
-- `a` is alive in `kill L K` if and only if `a` is alive in `L` and `K a` is not `true`. -/
theorem kill_alive {L : LC k} {K : Fin k → Bool} {a : Fin k} :
    (kill L K).alive a = true ↔ L.alive a = true ∧ ¬ K a = true := by
  simp [kill]

/-- For a protocol `P`, a direction `s`, an initial line configuration `L`, and any number
-- of rounds `i`, the quiet run `quiet P s L i` has the same alive flags as `L`: no agent is
-- destroyed in a quiet round. -/
theorem quiet_alive (L : LC k) (i : ℕ) : (quiet P s L i).alive = L.alive := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih

/-- For `s = 1 ∨ s = -1` (`hs`), a line configuration `L`, a round `i`, and an agent `a`,
-- the position of `a` after one more quiet round, in `quiet P s L (i + 1)`, differs from its position
-- in `quiet P s L i` by at most one: it is at least the old position minus `1` and at most the old
-- position plus `1`. -/
theorem quiet_step (hs : s = 1 ∨ s = -1) (L : LC k) (i : ℕ) (a : Fin k) :
    (quiet P s L i).pos a - 1 ≤ (quiet P s L (i + 1)).pos a ∧
      (quiet P s L (i + 1)).pos a ≤ (quiet P s L i).pos a + 1 := by
  have h := mv_bound hs (lact P (quiet P s L i) a).2.move
  have e : (quiet P s L (i + 1)).pos a =
      (quiet P s L i).pos a + mv s (lact P (quiet P s L i) a).2.move := rfl
  omega

/-- For `s = 1 ∨ s = -1` (`hs`), a line configuration `L`, a round `i`, and an agent `a`,
-- the position of `a` in the quiet run `quiet P s L i` is at most its starting position `L.pos a`
-- plus `i`, since each quiet round moves an agent by at most one. -/
theorem quiet_le (hs : s = 1 ∨ s = -1) (L : LC k) (i : ℕ) (a : Fin k) :
    (quiet P s L i).pos a ≤ L.pos a + i := by
  induction i with
  | zero => simp [quiet]
  | succ i ih =>
    have := quiet_step (P := P) hs L i a
    push_cast
    omega

/-- If every `a ∈ S` is alive in `L` (`L.alive a = true`) and is destroyed by `K` (`K a = true`),
then `kill L K` removes at least the agents of `S`, so `cnt (kill L K) + S.card ≤ cnt L`.
Here `cnt` counts the agents with `alive = true`. -/
theorem cnt_kill {L : LC k} {K : Fin k → Bool} (S : Finset (Fin k))
    (h : ∀ a ∈ S, L.alive a = true ∧ K a = true) : cnt (kill L K) + S.card ≤ cnt L := by
  classical
  unfold cnt
  rw [← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card fun a ha => ?_
    rw [Finset.mem_union, Finset.mem_filter] at ha
    rw [Finset.mem_filter]
    rcases ha with ha | ha
    · exact ⟨Finset.mem_univ _, (kill_alive.1 ha.2).1⟩
    · exact ⟨Finset.mem_univ _, (h a ha).1⟩
  · rw [Finset.disjoint_left]
    intro a ha hb
    rw [Finset.mem_filter] at ha
    exact (kill_alive.1 ha.2).2 (h a hb).2

/-- A quiet round destroys no agent, so the quiet run `quiet P s L i` has the same number of
living agents as the starting configuration `L`: `cnt (quiet P s L i) = cnt L`. -/
theorem cnt_quiet (L : LC k) (i : ℕ) : cnt (quiet P s L i) = cnt L := by
  unfold cnt
  rw [quiet_alive]

/-- If `a` is alive in `L` (`h`) and destroyed by `K` (`hK : K a = true`), then after `i` quiet
rounds `a` is still alive, so `kill (quiet P s L i) K` removes at least `a`:
`cnt (kill (quiet P s L i) K) + 1 ≤ cnt L`. -/
theorem cnt_kill_one {L : LC k} {K : Fin k → Bool} {i : ℕ} {a : Fin k} (h : L.alive a = true)
    (hK : K a = true) : cnt (kill (quiet P s L i) K) + 1 ≤ cnt L := by
  have := cnt_kill (L := quiet P s L i) (K := K) {a} (by simp [quiet_alive, h, hK])
  rwa [Finset.card_singleton, cnt_quiet] at this

/-- If `a` and `b` are distinct (`hab : b ≠ a`), both are alive in `L` (`h` and `h'`) and both
are destroyed by `K` (`hK` and `hK'`), then after `i` quiet rounds both are still alive, so
`kill (quiet P s L i) K` removes at least these two agents:
`cnt (kill (quiet P s L i) K) + 2 ≤ cnt L`. -/
theorem cnt_kill_two {L : LC k} {K : Fin k → Bool} {i : ℕ} {a b : Fin k} (h : L.alive a = true)
    (hK : K a = true) (h' : L.alive b = true) (hK' : K b = true) (hab : b ≠ a) :
    cnt (kill (quiet P s L i) K) + 2 ≤ cnt L := by
  classical
  have := cnt_kill (L := quiet P s L i) (K := K) {b, a} (by simp [quiet_alive, h, hK, h', hK'])
  rwa [Finset.card_pair hab, cnt_quiet] at this

/-- If no agent is alive in `L` (`cnt L = 0`), then no agent `a` is alive in `L`:
`¬ L.alive a = true`. -/
theorem dead_of_cnt {L : LC k} (h : cnt L = 0) (a : Fin k) : ¬ L.alive a = true := by
  intro ha
  have h1 := Finset.card_eq_zero.1 h
  have : a ∈ Finset.univ.filter fun a => L.alive a = true := by simp [ha]
  rw [h1] at this
  exact absurd this (Finset.notMem_empty _)

/-! ## One round -/

variable (P) in
/-- The environment on the ring of size `n`. -/
def wE (n : ℕ) (hn : 3 ≤ n) (g : Fin n) (ha : HoleAdv) : Env n 2 k :=
  ⟨ringG n hn, g, .byzantine, .none, P, ∅, advIdle, ha⟩

variable (s) in
/-- The configuration `C` of the ring is the line configuration `L`. -/
structure Sim (n : ℕ) (hn : 3 ≤ n) (L : LC k) (C : Config n k) : Prop where
  alive : ∀ a, C.alive a = L.alive a
  pos : ∀ a, L.alive a = true → C.pos a = pr n hn s (L.pos a)
  entry : ∀ a, L.alive a = true → C.entry a = L.entry a
  state : ∀ a, L.alive a = true → C.state a = L.state a
  carry : ∀ a, C.carry a = 0

/-- **A round of the ring is a round of the line** in which an active hole removes the agents that
start at it or enter it. -/
theorem sim_step (hs : s = 1 ∨ s = -1) {n : ℕ} {hn : 3 ≤ n} {g : Fin n} {ha : HoleAdv} {t : ℕ}
    {L : LC k} {C : Config n k} (S : Sim s n hn L C)
    (win : ∀ a b, L.alive a = true → L.alive b = true →
      pr n hn s (L.pos a) = pr n hn s (L.pos b) → L.pos a = L.pos b)
    {K : Fin k → Bool} (hK : ∀ a, L.alive a = true → (K a = true ↔ ha.act t = true ∧
      (pr n hn s (L.pos a) = g ∨ pr n hn s ((lq P s L).pos a) = g))) :
    Sim s n hn (kill (lq P s L) K) ((wE P n hn g ha).round t C) := by
  have hup : ∀ a, (wE P n hn g ha).up t C a = true ↔
      L.alive a = true ∧ ¬ (ha.act t = true ∧ C.pos a = g) := by
    intro a
    have h : (wE P n hn g ha).up t C a = (C.alive a &&
      (decide (a ∈ (∅ : Finset (Fin k))) || !ha.act t || decide (C.pos a ≠ g))) := rfl
    rw [h, S.alive a]
    cases ha.act t <;> simp
  have hview : ∀ a, (wE P n hn g ha).up t C a = true →
      (wE P n hn g ha).view t C a = lview P L a := by
    intro a hu
    have hal := ((hup a).1 hu).1
    have hm : (wE P n hn g ha).mates t C a = (lview P L a).mates := by
      unfold Env.mates lview
      refine congrArg (fun f => List.filterMap f (List.finRange k)) (funext fun j => ?_)
      by_cases hj : j ≠ a ∧ L.alive j = true ∧ L.pos j = L.pos a
      · have hp : C.pos j = C.pos a := by rw [S.pos j hj.2.1, S.pos a hal, hj.2.2]
        rw [ite_eq_left hj, ite_eq_left ⟨hj.1, (hup j).2 ⟨hj.2.1, hp ▸ ((hup a).1 hu).2⟩, hp⟩]
        have : (wE P n hn g ha).sayOf t C j a = some (P.say (C.state j)) := by
          simp [Env.sayOf, wE]
        rw [this, S.state j hj.2.1]
        rfl
      · rw [ite_eq_right hj, ite_eq_right]
        rintro ⟨h1, h2, h3⟩
        have h4 := ((hup j).1 h2).1
        rw [S.pos j h4, S.pos a hal] at h3
        exact hj ⟨h1, h4, win j a h4 hal h3⟩
    unfold Env.view
    rw [hm, S.entry a hal, S.carry a]
    rfl
  have hres : ∀ a, (wE P n hn g ha).up t C a = true →
      (wE P n hn g ha).res t C a = lact P L a := by
    intro a hu
    unfold Env.res
    rw [hview a hu, S.state a ((hup a).1 hu).1]
    rfl
  have hdest : ∀ a, (wE P n hn g ha).up t C a = true →
      (wE P n hn g ha).dest t C a =
        (pr n hn s ((lq P s L).pos a), (lq P s L).entry a) := by
    intro a hu
    have hal := ((hup a).1 hu).1
    unfold Env.dest
    rw [hres a hu, S.pos a hal, S.entry a hal]
    have : (if a ∈ (wE P n hn g ha).B then (wE P n hn g ha).adv.move t C a
        else (lact P L a).2.move) = (lact P L a).2.move := by simp [wE]
    rw [this]
    exact moveTo_pr hn hs _ _ _
  have hon : ∀ a, (wE P n hn g ha).honestUp t C a = (wE P n hn g ha).up t C a := by
    intro a
    simp [Env.honestUp, wE]
  have hsurv : ∀ a, (kill (lq P s L) K).alive a = true → (wE P n hn g ha).up t C a = true := by
    intro a h
    obtain ⟨h1, h2⟩ := kill_alive.1 h
    refine (hup a).2 ⟨h1, fun h3 => h2 ((hK a h1).2 ⟨h3.1, .inl ?_⟩)⟩
    rw [← S.pos a h1]
    exact h3.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a
    rw [Bool.eq_iff_iff, kill_alive]
    have h : ((wE P n hn g ha).round t C).alive a = ((wE P n hn g ha).up t C a &&
      (decide (a ∈ (∅ : Finset (Fin k))) || !ha.act t ||
        decide (((wE P n hn g ha).dest t C a).1 ≠ g))) := rfl
    rw [h]
    by_cases hu : (wE P n hn g ha).up t C a = true
    · obtain ⟨h1, h2⟩ := (hup a).1 hu
      rw [S.pos a h1] at h2
      rw [hdest a hu, hK a h1, hu]
      have h1' : (lq P s L).alive a = true := h1
      simp only [h1', true_and]
      cases hact : ha.act t
      · simp
      · rw [hact] at h2
        simp only [true_and] at h2
        simp [h2]
    · constructor
      · intro h
        rw [Bool.and_eq_true] at h
        exact absurd h.1 hu
      · intro h
        exact absurd (hsurv a (kill_alive.2 h)) hu
  · intro a h
    have hu := hsurv a h
    simp only [Env.round, hu, ite_true, hdest a hu]
    rfl
  · intro a h
    have hu := hsurv a h
    simp only [Env.round, hu, ite_true, hdest a hu]
    rfl
  · intro a h
    have hu := hsurv a h
    simp only [Env.round, hon, hu, ite_true, hres a hu]
    rfl
  · intro a
    have h1 : (wE P n hn g ha).picks t C a = false := by
      simp [Env.picks, Env.wantsPick, wE]
    have h2 : (wE P n hn g ha).drops t C a = false := by
      simp [Env.drops, wE]
    simp [Env.round, h1, h2, S.carry a]

/-! ## What the adversary can force -/

variable (P) in
/-- The run on the ring of size `n` with hole `g`. -/
def wR (n : ℕ) (hn : 3 ≤ n) (g : Fin n) (ha : HoleAdv) : ℕ → Config n k :=
  (wE P n hn g ha).run (initConfig .none .none P (home n hn) fun _ => home n hn)

variable (P s) in
/-- On the ring of size `n` with the hole at `g`, the adversary can produce `L` at the start of round
`t`, whatever it does later. -/
def At (n : ℕ) (g : ℤ) (t : ℕ) (L : LC k) : Prop :=
  ∃ hn : 3 ≤ n, ∃ f : ℕ → Bool, ∀ ha : HoleAdv, (∀ i, i < t → ha.act i = f i) →
    Sim s n hn L (wR P n hn (pr n hn s g) ha t)

variable (P k) in
/-- The protocol explores every ring with at least `n₀` nodes. -/
def Good (n₀ : ℕ) : Prop :=
  ∀ (n : ℕ) (hn : 3 ≤ n), n₀ ≤ n → ∀ g u : Fin n, g ≠ home n hn → u ≠ g → ∀ ha,
    VisitedIO (wR (k := k) P n hn g ha) ∅ u

variable (P k) in
/-- The start on the line. -/
def L0 : LC k := ⟨fun _ => 0, fun _ => true, fun _ => none, fun a => P.init a.val⟩


/-- At round `0`, the adversary can produce the initial line configuration `L0 k P` on the ring
of size `n` with the hole represented by `g`, for any `g : ℤ` (given `hn : 3 ≤ n`).
`L0 k P` has every agent at position `0`, alive, with no entry and the initial state
`P.init a.val`. -/
theorem At.start {n : ℕ} (hn : 3 ≤ n) (g : ℤ) : At P s n g 0 (L0 k P) := by
  refine ⟨hn, fun _ => false, fun ha _ => ⟨fun _ => rfl, fun a _ => ?_, fun _ _ => rfl,
    fun _ _ => rfl, fun _ => rfl⟩⟩
  exact (pr_zero hn).symm

/-- If all living agents of `L` lie in the window `lo ≤ L.pos a < lo + n` (`h`), then two living
agents `a` and `b` with the same ring position (`e : pr n hn s (L.pos a) = pr n hn s (L.pos b)`)
have the same line position: `L.pos a = L.pos b`. Here `pr n hn s` is the projection from the
line to the ring of size `n` in direction `s`, and `hs` says `s = 1 ∨ s = -1`. -/
theorem win_pr (hs : s = 1 ∨ s = -1) {n : ℕ} (hn : 3 ≤ n) {L : LC k} {lo : ℤ}
    (h : ∀ a, L.alive a = true → lo ≤ L.pos a ∧ L.pos a < lo + n) (a b : Fin k)
    (ha : L.alive a = true) (hb : L.alive b = true)
    (e : pr n hn s (L.pos a) = pr n hn s (L.pos b)) : L.pos a = L.pos b := by
  have h1 := h a ha
  have h2 := h b hb
  rw [pr_iff hn hs, dvd_two (by omega) (by omega)] at e
  omega

/-- One more round, with an active (`b = true`) or inactive hole. -/
theorem At.step (hs : s = 1 ∨ s = -1) {n t : ℕ} {g lo : ℤ} {L : LC k} (A : At P s n g t L)
    (hw : ∀ a, L.alive a = true → lo ≤ L.pos a ∧ L.pos a < lo + n) (b : Bool) {K : Fin k → Bool}
    (hK : ∀ a, L.alive a = true → (K a = true ↔ b = true ∧
      ((n : ℤ) ∣ L.pos a - g ∨ (n : ℤ) ∣ (lq P s L).pos a - g))) :
    At P s n g (t + 1) (kill (lq P s L) K) := by
  obtain ⟨hn, f, h⟩ := A
  refine ⟨hn, fun i => if i = t then b else f i, fun ha hf => ?_⟩
  have h1 := h ha fun i hi => (hf i (by omega)).trans (ite_eq_right (by omega))
  have h2 : ha.act t = b := (hf t (by omega)).trans (ite_eq_left rfl)
  refine sim_step hs h1 (win_pr hs hn hw) fun a hal => ?_
  rw [hK a hal, h2, pr_iff hn hs, pr_iff hn hs]

/-- Quiet rounds. -/
theorem At.quiet (hs : s = 1 ∨ s = -1) {n t : ℕ} {g lo : ℤ} {L : LC k} (A : At P s n g t L) (m : ℕ)
    (hw : ∀ j, j < m → ∀ a, L.alive a = true →
      lo ≤ (quiet P s L j).pos a ∧ (quiet P s L j).pos a < lo + n) :
    At P s n g (t + m) (quiet P s L m) := by
  induction m with
  | zero => exact A
  | succ m ih =>
    have h := At.step hs (ih fun j hj => hw j (by omega))
      (fun a ha => hw m (by omega) a (by rwa [quiet_alive] at ha)) false
      (K := fun _ => false) (by simp)
    rw [kill_none] at h
    exact h

/-- `i` quiet rounds, then a round in which the hole is active. -/
theorem At.exit (hs : s = 1 ∨ s = -1) {n t : ℕ} {g : ℤ} {L : LC k} (A : At P s n g t L) (lo : ℤ)
    {i : ℕ} (hw : ∀ j, j ≤ i → ∀ a, L.alive a = true →
      lo ≤ (RingF2fUnknownLower.quiet P s L j).pos a ∧
        (RingF2fUnknownLower.quiet P s L j).pos a < lo + n)
    {K : Fin k → Bool} (hK : ∀ a, L.alive a = true → (K a = true ↔
      ((n : ℤ) ∣ (RingF2fUnknownLower.quiet P s L i).pos a - g ∨
        (n : ℤ) ∣ (RingF2fUnknownLower.quiet P s L (i + 1)).pos a - g))) :
    At P s n g (t + i + 1) (kill (RingF2fUnknownLower.quiet P s L (i + 1)) K) := by
  refine At.step hs (At.quiet hs A i fun j hj => hw j (by omega))
    (fun a ha => hw i le_rfl a (by rwa [quiet_alive] at ha)) true fun a ha => ?_
  rw [quiet_alive] at ha
  rw [hK a ha]
  simp only [true_and]
  rfl

/-- If the quiet run stays in a window and avoids a safe node, exploration fails. -/
theorem At.never (hs : s = 1 ∨ s = -1) {n₀ n t : ℕ} (H : Good k P n₀) (hn₀ : n₀ ≤ n) {g : ℤ}
    {L : LC k} (A : At P s n g t L) (lo z : ℤ)
    (hw : ∀ j a, L.alive a = true → lo ≤ (RingF2fUnknownLower.quiet P s L j).pos a ∧
      (RingF2fUnknownLower.quiet P s L j).pos a < lo + n)
    (hg : ¬ (n : ℤ) ∣ g) (hz : ¬ (n : ℤ) ∣ z - g)
    (hv : ∀ j a, L.alive a = true → ¬ (n : ℤ) ∣ (RingF2fUnknownLower.quiet P s L j).pos a - z) :
    False := by
  obtain ⟨hn, f, h⟩ := A
  let ha : HoleAdv := ⟨fun i => if i < t then f i else false, fun _ => false⟩
  have hsim : ∀ m, Sim s n hn (RingF2fUnknownLower.quiet P s L m)
      (wR P n hn (pr n hn s g) ha (t + m)) := by
    intro m
    induction m with
    | zero => exact h ha fun i hi => ite_eq_left hi
    | succ m ih =>
      have hact : ha.act (t + m) = false := ite_eq_right (by omega)
      have h2 := sim_step (P := P) (g := pr n hn s g) (ha := ha) (t := t + m) hs ih
        (win_pr hs hn fun a hal => hw m a (by rwa [quiet_alive] at hal))
        (K := fun _ => false) (by simp [hact])
      rw [kill_none] at h2
      exact h2
  have hgh : pr n hn s g ≠ home n hn := by
    rw [← pr_zero (s := s) hn, Ne, pr_iff hn hs, sub_zero]
    exact hg
  have hzg : pr n hn s z ≠ pr n hn s g := by
    rw [Ne, pr_iff hn hs]
    exact hz
  obtain ⟨t', ht, a, -, hal, hp⟩ := H n hn hn₀ _ _ hgh hzg ha t
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [(hsim m).alive a] at hal
  rw [(hsim m).pos a hal, pr_iff hn hs] at hp
  rw [quiet_alive] at hal
  exact hv m a hal hp

/-- If nobody is alive, exploration fails. -/
theorem At.dead (hs : s = 1 ∨ s = -1) {n₀ n t : ℕ} (H : Good k P n₀) (hn₀ : n₀ ≤ n) {g : ℤ}
    {L : LC k} (A : At P s n g t L) (hg : ¬ (n : ℤ) ∣ g) (h : cnt L = 0) : False :=
  At.never hs H hn₀ A 0 0 (fun _ a ha => absurd ha (dead_of_cnt h a)) hg
    (by rwa [zero_sub, dvd_neg]) (fun _ a ha => absurd ha (dead_of_cnt h a))

/-! ## The last agents -/

/-- **One agent left**, on the ring of `d + 1` nodes with hole `d`, or of `d + 2` nodes with hole
`d + 1` or `d`: it is destroyed in the first ring when it leaves `0, …, d - 1`. -/
theorem endgame_one (hs : s = 1 ∨ s = -1) {n₀ d t : ℕ} (H : Good k P n₀) (hd : n₀ ≤ d) (h2 : 2 ≤ d)
    {L : LC k} {g : ℤ} (hg : g = -1 ∨ g = -2) (A : At P s (d + 1) (-1) t L)
    (B : At P s (d + 2) g t L) (hc : cnt L ≤ 1)
    (hw : ∀ a, L.alive a = true → 0 ≤ L.pos a ∧ L.pos a < d) : False := by
  by_cases hall : ∀ j a, L.alive a = true →
      0 ≤ (quiet P s L j).pos a ∧ (quiet P s L j).pos a < d
  · rcases hg with rfl | rfl
    · refine At.never hs H (by omega) B 0 d (fun j a ha => ?_) (ndvd ?_ ?_ ?_) (ndvd ?_ ?_ ?_)
        (fun j a ha => ?_)
      any_goals (push_cast <;> omega)
      · have := hall j a ha
        push_cast
        omega
      · have := hall j a ha
        apply ndvd <;> push_cast <;> omega
    · refine At.never hs H (by omega) B 0 (-1) (fun j a ha => ?_) (ndvd ?_ ?_ ?_) (ndvd ?_ ?_ ?_)
        (fun j a ha => ?_)
      any_goals (push_cast <;> omega)
      · have := hall j a ha
        push_cast
        omega
      · have := hall j a ha
        apply ndvd <;> push_cast <;> omega
  · obtain ⟨i, hi, hx⟩ := first_fail (p := fun j => ∀ a, L.alive a = true →
      0 ≤ (quiet P s L j).pos a ∧ (quiet P s L j).pos a < d) hw hall
    push Not at hx
    obtain ⟨a, ha, hx⟩ := hx
    have A' := At.exit hs A 0 (i := i) (K := fun _ => true)
      (fun j hj b hb => by have := hi j hj b hb; push_cast; omega) (fun b hb => by
        have hba : b = a := Finset.card_le_one.1 hc b (by simp [hb]) a (by simp [ha])
        subst hba
        have h1 := hi i le_rfl b hb
        have h3 := quiet_step (P := P) hs L i b
        refine iff_of_true rfl (.inr ?_)
        rw [dvd_two (by push_cast; omega) (by push_cast; omega)]
        push_cast
        by_cases h0 : 0 ≤ (quiet P s L (i + 1)).pos b
        · have := hx h0
          omega
        · omega)
    have hc' := cnt_kill_one (P := P) (s := s) (K := fun _ => true) (i := i + 1) ha rfl
    exact At.dead hs H (by omega) A' (ndvd (by push_cast; omega) (by push_cast; omega) (by omega))
      (by omega)

/-- **Two agents left** on the three rings of Fig. 10. -/
theorem endgame_two (hs : s = 1 ∨ s = -1) {n₀ d t : ℕ} (H : Good k P n₀) (hd : n₀ ≤ d) (h2 : 2 ≤ d)
    {L : LC k} (R1 : At P s (d + 1) (-1) t L) (R2 : At P s (d + 2) (-2) t L)
    (R3 : At P s (d + 2) (-1) t L) (hc : cnt L ≤ 2)
    (hw : ∀ a, L.alive a = true → 0 ≤ L.pos a ∧ L.pos a < d) : False := by
  by_cases hall : ∀ j a, L.alive a = true →
      0 ≤ (quiet P s L j).pos a ∧ (quiet P s L j).pos a < d
  · refine At.never hs H (by omega) R3 0 d (fun j a ha => ?_) (ndvd ?_ ?_ ?_) (ndvd ?_ ?_ ?_)
      (fun j a ha => ?_)
    any_goals (push_cast <;> omega)
    · have := hall j a ha
      push_cast
      omega
    · have := hall j a ha
      apply ndvd <;> push_cast <;> omega
  · obtain ⟨i, hi, hx⟩ := first_fail (p := fun j => ∀ a, L.alive a = true →
      0 ≤ (quiet P s L j).pos a ∧ (quiet P s L j).pos a < d) hw hall
    push Not at hx
    obtain ⟨a, ha, hx⟩ := hx
    have st := fun b => quiet_step (P := P) hs L i b
    have hx' : (quiet P s L (i + 1)).pos a = -1 ∨ (quiet P s L (i + 1)).pos a = d := by
      have h1 := hi i le_rfl a ha
      have h3 := st a
      by_cases h0 : 0 ≤ (quiet P s L (i + 1)).pos a
      · have := hx h0
        omega
      · omega
    have w1 : ∀ n : ℕ, d ≤ n → ∀ j, j ≤ i → ∀ b, L.alive b = true →
        0 ≤ (quiet P s L j).pos b ∧ (quiet P s L j).pos b < 0 + n := by
      intro n hn j hj b hb
      have := hi j hj b hb
      omega
    have k1 : ∀ b, L.alive b = true → (((d + 1 : ℕ) : ℤ) ∣ (quiet P s L i).pos b - -1 ∨
        ((d + 1 : ℕ) : ℤ) ∣ (quiet P s L (i + 1)).pos b - -1 ↔
        (quiet P s L (i + 1)).pos b = -1 ∨ (quiet P s L (i + 1)).pos b = d) := by
      intro b hb
      have h1 := hi i le_rfl b hb
      have h3 := st b
      rw [dvd_two (by push_cast; omega) (by push_cast; omega),
        dvd_two (by push_cast; omega) (by push_cast; omega)]
      push_cast
      omega
    by_cases hY : ∃ b, b ≠ a ∧ L.alive b = true ∧
        ((quiet P s L (i + 1)).pos b = -1 ∨ (quiet P s L (i + 1)).pos b = d)
    · obtain ⟨b, hba, hb, hbx⟩ := hY
      have A' := At.exit hs R1 0 (w1 _ (by omega)) (K := fun b => decide
        ((quiet P s L (i + 1)).pos b = -1 ∨ (quiet P s L (i + 1)).pos b = d))
        (fun b hb => by rw [k1 b hb, decide_eq_true_eq])
      have hc' := cnt_kill_two (P := P) (s := s) (i := i + 1) (K := fun b => decide
        ((quiet P s L (i + 1)).pos b = -1 ∨ (quiet P s L (i + 1)).pos b = d)) ha
        (decide_eq_true hx') hb (decide_eq_true hbx) hba
      exact At.dead hs H (by omega) A'
        (ndvd (by push_cast; omega) (by push_cast; omega) (by omega)) (by omega)
    · push Not at hY
      have A' := At.exit hs R1 0 (w1 _ (by omega)) (K := fun b => decide (b = a))
        (fun b hb => by
          rw [k1 b hb, decide_eq_true_eq]
          constructor
          · rintro rfl
            exact hx'
          · intro h
            by_contra hba
            have := hY b hba hb
            omega)
      have hc' := cnt_kill_one (P := P) (s := s) (i := i + 1) (K := fun b => decide (b = a)) ha
        (decide_eq_true rfl)
      have hw' : ∀ b, (kill (quiet P s L (i + 1)) fun b => decide (b = a)).alive b = true →
          0 ≤ (kill (quiet P s L (i + 1)) fun b => decide (b = a)).pos b ∧
            (kill (quiet P s L (i + 1)) fun b => decide (b = a)).pos b < d := by
        intro b hb
        rw [kill_alive, quiet_alive, decide_eq_true_eq] at hb
        have h1 := hi i le_rfl b hb.1
        have h3 := st b
        have h4 := hY b hb.2 hb.1
        show 0 ≤ (quiet P s L (i + 1)).pos b ∧ (quiet P s L (i + 1)).pos b < d
        omega
      rcases hx' with hx' | hx'
      · refine endgame_one hs H hd h2 (.inl rfl) A' (At.exit hs R3 0 (w1 _ (by omega))
          fun b hb => ?_) (by omega) hw'
        have h1 := hi i le_rfl b hb
        have h3 := st b
        rw [dvd_two (by push_cast; omega) (by push_cast; omega),
          dvd_two (by push_cast; omega) (by push_cast; omega), decide_eq_true_eq]
        push_cast
        constructor
        · rintro rfl
          omega
        · intro h
          by_contra hba
          have := hY b hba hb
          omega
      · refine endgame_one hs H hd h2 (.inr rfl) A' (At.exit hs R2 0 (w1 _ (by omega))
          fun b hb => ?_) (by omega) hw'
        have h1 := hi i le_rfl b hb
        have h3 := st b
        rw [dvd_two (by push_cast; omega) (by push_cast; omega),
          dvd_two (by push_cast; omega) (by push_cast; omega), decide_eq_true_eq]
        push_cast
        constructor
        · rintro rfl
          omega
        · intro h
          by_contra hba
          have := hY b hba hb
          omega

/-! ## Rings of every large size -/

/-- Case 2a: an agent that moves to the hole `-1` is destroyed, on every large ring. -/
theorem enter (hs : s = 1 ∨ s = -1) {t D N : ℕ} {L : LC k}
    (hw : ∀ a, L.alive a = true → 0 ≤ L.pos a ∧ L.pos a ≤ D) (A : ∀ n, N ≤ n → At P s n (-1) t L)
    (hall : ¬ ∀ j a, L.alive a = true → 0 ≤ (quiet P s L j).pos a) :
    ∃ (t' D' N' : ℕ) (L' : LC k), cnt L' + 1 ≤ cnt L ∧
      (∀ a, L'.alive a = true → 0 ≤ L'.pos a ∧ L'.pos a ≤ D') ∧
      ∀ n, N' ≤ n → At P s n (-1) t' L' := by
  obtain ⟨i, hi, hx⟩ := first_fail (p := fun j => ∀ a, L.alive a = true →
    0 ≤ (quiet P s L j).pos a) (fun a ha => (hw a ha).1) hall
  push Not at hx
  obtain ⟨a, ha, hx⟩ := hx
  refine ⟨t + i + 1, D + i + 1, N + D + i + 5,
    kill (quiet P s L (i + 1)) (fun b => decide ((quiet P s L (i + 1)).pos b < 0)),
    cnt_kill_one ha (decide_eq_true hx), fun b hb => ?_, fun n hn => ?_⟩
  · rw [kill_alive, quiet_alive, decide_eq_true_eq] at hb
    have h1 := hw b hb.1
    have h2 := quiet_le (P := P) hs L (i + 1) b
    have h3 := hb.2
    show 0 ≤ (quiet P s L (i + 1)).pos b ∧ (quiet P s L (i + 1)).pos b ≤ _
    push_cast at h2 ⊢
    omega
  · refine At.exit hs (A n (by omega)) 0 (fun j hj b hb => ?_) (fun b hb => ?_)
    · have h1 := hw b hb
      have h2 := quiet_le (P := P) hs L j b
      have h3 := hi j hj b hb
      omega
    · have h1 := hw b hb
      have h2 := quiet_le (P := P) hs L i b
      have h3 := hi i le_rfl b hb
      have h4 := quiet_step (P := P) hs L i b
      rw [dvd_two (by omega) (by omega), dvd_two (by omega) (by omega), decide_eq_true_eq]
      omega

/-- If nobody moves to `-1`, some agent moves from `d` to `d + 1`, for every `d ≥ D`. -/
theorem far (hs : s = 1 ∨ s = -1) {n₀ t D N : ℕ} (H : Good k P n₀) {L : LC k}
    (hw : ∀ a, L.alive a = true → 0 ≤ L.pos a ∧ L.pos a ≤ D) (A : ∀ n, N ≤ n → At P s n (-1) t L)
    (hall : ∀ j a, L.alive a = true → 0 ≤ (quiet P s L j).pos a) {d : ℕ} (hd : D ≤ d) :
    ∃ i z, L.alive z = true ∧ (quiet P s L i).pos z = d ∧ (quiet P s L (i + 1)).pos z = d + 1 ∧
      ∀ j, j ≤ i → ∀ a, L.alive a = true →
        0 ≤ (quiet P s L j).pos a ∧ (quiet P s L j).pos a ≤ d := by
  by_cases hfar : ∀ j a, L.alive a = true → (quiet P s L j).pos a ≤ d
  · exfalso
    refine At.never hs H (n := N + n₀ + d + 5) (by omega) (A _ (by omega)) 0 (d + 1)
      (fun j a ha => ?_) (ndvd ?_ ?_ ?_) (ndvd ?_ ?_ ?_) (fun j a ha => ?_)
    any_goals (push_cast <;> omega)
    · have := hall j a ha
      have := hfar j a ha
      push_cast
      omega
    · have := hall j a ha
      have := hfar j a ha
      apply ndvd <;> push_cast <;> omega
  · obtain ⟨i, hi, hx⟩ := first_fail (p := fun j => ∀ a, L.alive a = true →
      (quiet P s L j).pos a ≤ d) (fun a ha => by have := hw a ha; show L.pos a ≤ d; omega) hfar
    push Not at hx
    obtain ⟨z, hz, hx⟩ := hx
    have h1 := hi i le_rfl z hz
    have h2 := quiet_step (P := P) hs L i z
    exact ⟨i, z, hz, by omega, by omega, fun j hj a ha => ⟨hall j a ha, hi j hj a ha⟩⟩

section Boundary

variable {L : LC k} {d i t : ℕ}

/-- The agents that use node `d` in round `i`. -/
def usesD (P : Proto) (s : ℤ) (L : LC k) (d i : ℕ) (b : Fin k) : Bool :=
  decide ((quiet P s L i).pos b = d ∨ (quiet P s L (i + 1)).pos b = d)

variable (hs : s = 1 ∨ s = -1)
  (hi : ∀ j, j ≤ i → ∀ a, L.alive a = true →
    0 ≤ (quiet P s L j).pos a ∧ (quiet P s L j).pos a ≤ d)

include hs hi

/-- The ring of `d + 1` nodes with hole `d`. -/
theorem cut_one (h2 : 2 ≤ d) (A : At P s (d + 1) (-1) t L) {K : Fin k → Bool}
    (hK : ∀ b, L.alive b = true → K b = usesD P s L d i b)
    (hn : ∀ b, L.alive b = true → 0 ≤ (quiet P s L (i + 1)).pos b) :
    At P s (d + 1) (-1) (t + i + 1) (kill (quiet P s L (i + 1)) K) := by
  refine At.exit hs A 0 (fun j hj b hb => ?_) (fun b hb => ?_)
  · have := hi j hj b hb
    push_cast
    omega
  · have h1 := hi i le_rfl b hb
    have h3 := hn b hb
    have h4 := quiet_step (P := P) hs L i b
    rw [hK b hb, dvd_two (by push_cast; omega) (by push_cast; omega),
      dvd_two (by push_cast; omega) (by push_cast; omega), usesD, decide_eq_true_eq]
    push_cast
    omega

/-- The ring of `d + 2` nodes with hole `d`. -/
theorem cut_two (h2 : 2 ≤ d) (A : At P s (d + 2) (-2) t L) {K : Fin k → Bool}
    (hK : ∀ b, L.alive b = true → K b = usesD P s L d i b) :
    At P s (d + 2) (-2) (t + i + 1) (kill (quiet P s L (i + 1)) K) := by
  refine At.exit hs A 0 (fun j hj b hb => ?_) (fun b hb => ?_)
  · have := hi j hj b hb
    push_cast
    omega
  · have h1 := hi i le_rfl b hb
    have h4 := quiet_step (P := P) hs L i b
    rw [hK b hb, dvd_two (by push_cast; omega) (by push_cast; omega),
      dvd_two (by push_cast; omega) (by push_cast; omega), usesD, decide_eq_true_eq]
    push_cast
    omega

/-- The ring of `d + 2` nodes with hole `d + 1`, when only `z` uses `d`. -/
theorem cut_three (h2 : 2 ≤ d) (A : At P s (d + 2) (-1) t L) {z : Fin k}
    (hz' : (quiet P s L (i + 1)).pos z = d + 1)
    (hK : ∀ b, L.alive b = true → decide (b = z) = usesD P s L d i b)
    (hn : ∀ b, L.alive b = true → 0 ≤ (quiet P s L (i + 1)).pos b) :
    At P s (d + 2) (-1) (t + i + 1) (kill (quiet P s L (i + 1)) fun b => decide (b = z)) := by
  refine At.exit hs A 0 (fun j hj b hb => ?_) (fun b hb => ?_)
  · have := hi j hj b hb
    push_cast
    omega
  · have h1 := hi i le_rfl b hb
    have h3 := hn b hb
    have h4 := quiet_step (P := P) hs L i b
    have h5 := hK b hb
    rw [dvd_two (by push_cast; omega) (by push_cast; omega),
      dvd_two (by push_cast; omega) (by push_cast; omega), decide_eq_true_eq]
    push_cast
    constructor
    · rintro rfl
      omega
    · intro h
      by_contra hbz
      rw [decide_eq_false hbz, usesD, eq_comm, decide_eq_false_iff_not] at h5
      omega

/-- The agents that do not use `d` end the round in `0, …, d - 1`. -/
theorem cut_window {K : Fin k → Bool} (hK : ∀ b, L.alive b = true → K b = usesD P s L d i b)
    (hn : ∀ b, L.alive b = true → 0 ≤ (quiet P s L (i + 1)).pos b) (b : Fin k)
    (hb : (kill (quiet P s L (i + 1)) K).alive b = true) :
    0 ≤ (kill (quiet P s L (i + 1)) K).pos b ∧ (kill (quiet P s L (i + 1)) K).pos b < d := by
  rw [kill_alive, quiet_alive] at hb
  have h1 := hi i le_rfl b hb.1
  have h3 := hn b hb.1
  have h4 := quiet_step (P := P) hs L i b
  have h5 := hb.2
  rw [hK b hb.1, usesD, decide_eq_true_eq] at h5
  show 0 ≤ (quiet P s L (i + 1)).pos b ∧ (quiet P s L (i + 1)).pos b < d
  omega

end Boundary

/-- When only `z` uses `d`. -/
theorem only_z {L : LC k} {d i : ℕ} {z : Fin k} (hz : usesD P s L d i z = true)
    (hY : ¬ ∃ b, b ≠ z ∧ L.alive b = true ∧ usesD P s L d i b = true) (b : Fin k)
    (hb : L.alive b = true) : decide (b = z) = usesD P s L d i b := by
  by_cases h : b = z
  · rw [h, hz, decide_eq_true rfl]
  · rw [decide_eq_false h, eq_comm, ← Bool.not_eq_true]
    exact fun h' => hY ⟨b, h, hb, h'⟩

/-- **Lemma 8**: at most two living agents, none at the hole `-1`, fail. -/
theorem two_left (hs : s = 1 ∨ s = -1) {n₀ : ℕ} (H : Good k P n₀) (m : ℕ) (hm : m ≤ 2) :
    ∀ (t D N : ℕ) (L : LC k), cnt L ≤ m → (∀ a, L.alive a = true → 0 ≤ L.pos a ∧ L.pos a ≤ D) →
      (∀ n, N ≤ n → At P s n (-1) t L) → False := by
  induction m with
  | zero =>
    intro t D N L hc _ A
    exact At.dead hs H (n := N + n₀ + 5) (by omega) (A _ (by omega))
      (ndvd (by push_cast; omega) (by push_cast; omega) (by omega)) (by omega)
  | succ m ih =>
    intro t D N L hc hw A
    by_cases hall : ∀ j a, L.alive a = true → 0 ≤ (quiet P s L j).pos a
    · obtain ⟨i, z, hz, hz1, hz2, hi⟩ := far hs H hw A hall (d := D + N + n₀ + 5) (by omega)
      have hzu : usesD P s L (D + N + n₀ + 5) i z = true := decide_eq_true (.inl hz1)
      have R1 := A (D + N + n₀ + 5 + 1) (by omega)
      by_cases hY : ∃ b, b ≠ z ∧ L.alive b = true ∧ usesD P s L (D + N + n₀ + 5) i b = true
      · obtain ⟨b, hbz, hb, hbu⟩ := hY
        have hc' := cnt_kill_two (P := P) (s := s) (i := i + 1) hz hzu hb hbu hbz
        exact At.dead hs H (by omega) (cut_one hs hi (by omega) R1 (fun _ _ => rfl) (hall _))
          (ndvd (by push_cast; omega) (by push_cast; omega) (by omega)) (by omega)
      · have hK := only_z hzu hY
        have hc' := cnt_kill_one (P := P) (s := s) (i := i + 1) (K := fun b => decide (b = z)) hz
          (decide_eq_true rfl)
        exact endgame_one hs H (by omega) (by omega) (.inl rfl)
          (cut_one hs hi (by omega) R1 hK (hall _))
          (cut_three hs hi (by omega) (A _ (by omega)) hz2 hK (hall _)) (by omega)
          (cut_window hs hi hK (hall _))
    · obtain ⟨t', D', N', L', hc', hw', A'⟩ := enter hs hw A hall
      exact ih (by omega) t' D' N' L' (by omega) hw' A'

/-- **Case 2**: at most three living agents that do not know whether the hole is `-1` or `-2` fail. -/
theorem three_left (hs : s = 1 ∨ s = -1) {n₀ : ℕ} (H : Good k P n₀) {t D N : ℕ} {L : LC k}
    (hc : cnt L ≤ 3) (hw : ∀ a, L.alive a = true → 0 ≤ L.pos a ∧ L.pos a ≤ D)
    (A : ∀ n, N ≤ n → At P s n (-1) t L) (B : ∀ n, N ≤ n → At P s n (-2) t L) : False := by
  by_cases hall : ∀ j a, L.alive a = true → 0 ≤ (quiet P s L j).pos a
  · obtain ⟨i, z, hz, hz1, hz2, hi⟩ := far hs H hw A hall (d := D + N + n₀ + 5) (by omega)
    have hzu : usesD P s L (D + N + n₀ + 5) i z = true := decide_eq_true (.inl hz1)
    have R1 := A (D + N + n₀ + 5 + 1) (by omega)
    have R2 := B (D + N + n₀ + 5 + 2) (by omega)
    by_cases hY : ∃ b, b ≠ z ∧ L.alive b = true ∧ usesD P s L (D + N + n₀ + 5) i b = true
    · obtain ⟨b, hbz, hb, hbu⟩ := hY
      have hc' := cnt_kill_two (P := P) (s := s) (i := i + 1) hz hzu hb hbu hbz
      exact endgame_one hs H (by omega) (by omega) (.inr rfl)
        (cut_one hs hi (by omega) R1 (fun _ _ => rfl) (hall _))
        (cut_two hs hi (by omega) R2 fun _ _ => rfl)
        (by omega) (cut_window hs hi (fun _ _ => rfl) (hall _))
    · have hK := only_z hzu hY
      have hc' := cnt_kill_one (P := P) (s := s) (i := i + 1) (K := fun b => decide (b = z)) hz
        (decide_eq_true rfl)
      exact endgame_two hs H (by omega) (by omega) (cut_one hs hi (by omega) R1 hK (hall _))
        (cut_two hs hi (by omega) R2 hK)
        (cut_three hs hi (by omega) (A _ (by omega)) hz2 hK (hall _)) (by omega)
        (cut_window hs hi hK (hall _))
  · obtain ⟨t', D', N', L', hc', hw', A'⟩ := enter hs hw A hall
    exact two_left hs H 2 le_rfl t' D' N' L' (by omega) hw' A'

/-! ## The first visit to distance two -/

/-- The first agent at distance two moves from `-1` to `-2`. -/
theorem first_far (hs : s = 1 ∨ s = -1) {n₀ : ℕ} (H : Good k P n₀) (hk : k ≤ 4) {i : ℕ} {a : Fin k}
    (hi : ∀ j, j ≤ i → ∀ b, -1 ≤ (quiet P s (L0 k P) j).pos b ∧ (quiet P s (L0 k P) j).pos b ≤ 1)
    (ha : (quiet P s (L0 k P) (i + 1)).pos a = -2) : False := by
  have hc : cnt (L0 k P) ≤ 4 := by
    refine (Finset.card_filter_le _ _).trans ?_
    simpa using hk
  have st := fun b => quiet_step (P := P) hs (L0 k P) i b
  have hi' := hi i le_rfl
  have ha' : (quiet P s (L0 k P) i).pos a = -1 := by
    have := st a
    have := hi' a
    omega
  have w : ∀ n : ℕ, 5 ≤ n → ∀ j, j ≤ i → ∀ b, (L0 k P).alive b = true →
      -1 ≤ (quiet P s (L0 k P) j).pos b ∧ (quiet P s (L0 k P) j).pos b < -1 + n := by
    intro n hn j hj b _
    have := hi j hj b
    omega
  have k1 : ∀ n : ℕ, 5 ≤ n → ∀ b, ((n : ℤ) ∣ (quiet P s (L0 k P) i).pos b - -1 ∨
      (n : ℤ) ∣ (quiet P s (L0 k P) (i + 1)).pos b - -1 ↔
      (quiet P s (L0 k P) i).pos b = -1 ∨ (quiet P s (L0 k P) (i + 1)).pos b = -1) := by
    intro n hn b
    have h1 := hi' b
    have h2 := st b
    rw [dvd_two (by omega) (by omega), dvd_two (by omega) (by omega)]
    omega
  by_cases hY : ∃ b, b ≠ a ∧
      ((quiet P s (L0 k P) i).pos b = -1 ∨ (quiet P s (L0 k P) (i + 1)).pos b = -1)
  · obtain ⟨b, hba, hb⟩ := hY
    have hc' := cnt_kill_two (P := P) (s := s) (i := i + 1) (L := L0 k P) (K := fun b => decide
      ((quiet P s (L0 k P) i).pos b = -1 ∨ (quiet P s (L0 k P) (i + 1)).pos b = -1)) (a := a)
      rfl (decide_eq_true (.inl ha')) rfl (decide_eq_true hb) hba
    refine two_left hs H 2 le_rfl (0 + i + 1) 2 5 _ (by omega) (fun b hb => ?_) (fun n hn =>
      At.exit hs (At.start (by omega) _) (-1) (w n hn) (K := fun b => decide
        ((quiet P s (L0 k P) i).pos b = -1 ∨ (quiet P s (L0 k P) (i + 1)).pos b = -1))
        fun b _ => by rw [k1 n hn b, decide_eq_true_eq])
    rw [kill_alive, decide_eq_true_eq] at hb
    have h1 := hi' b
    have h2 := st b
    have h3 := hb.2
    show 0 ≤ (quiet P s (L0 k P) (i + 1)).pos b ∧ (quiet P s (L0 k P) (i + 1)).pos b ≤ _
    push_cast
    omega
  · push Not at hY
    have hc' := cnt_kill_one (P := P) (s := s) (i := i + 1) (L := L0 k P)
      (K := fun b => decide (b = a)) (a := a) rfl (decide_eq_true rfl)
    refine three_left hs H (t := 0 + i + 1) (D := 2) (N := 5)
      (L := kill (quiet P s (L0 k P) (i + 1)) fun b => decide (b = a)) (by omega)
      (fun b hb => ?_)
      (fun n hn => At.exit hs (At.start (by omega) _) (-1) (w n hn) fun b _ => ?_)
      (fun n hn => At.exit hs (At.start (by omega) _) (-1) (w n hn) fun b _ => ?_)
    · rw [kill_alive, decide_eq_true_eq] at hb
      have h1 := hi' b
      have h2 := st b
      have h3 := hY b hb.2
      show 0 ≤ (quiet P s (L0 k P) (i + 1)).pos b ∧ (quiet P s (L0 k P) (i + 1)).pos b ≤ _
      push_cast
      omega
    · rw [k1 n hn b, decide_eq_true_eq]
      constructor
      · rintro rfl
        exact .inl ha'
      · intro h
        by_contra hba
        have := hY b hba
        omega
    · have h1 := hi' b
      have h2 := st b
      rw [dvd_two (by omega) (by omega), dvd_two (by omega) (by omega), decide_eq_true_eq]
      constructor
      · rintro rfl
        omega
      · intro h
        by_contra hba
        have := hY b hba
        omega

/-- The mirrored line. -/
theorem quiet_neg (L L' : LC k) (h : L'.alive = L.alive ∧ L'.entry = L.entry ∧ L'.state = L.state ∧
    ∀ a, L'.pos a = -L.pos a) (i : ℕ) :
    (quiet P (-s) L' i).alive = (quiet P s L i).alive ∧
      (quiet P (-s) L' i).entry = (quiet P s L i).entry ∧
      (quiet P (-s) L' i).state = (quiet P s L i).state ∧
      ∀ a, (quiet P (-s) L' i).pos a = -(quiet P s L i).pos a := by
  induction i with
  | zero => exact h
  | succ i ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have hact : ∀ a, lact P (quiet P (-s) L' i) a = lact P (quiet P s L i) a := by
      intro a
      unfold lact lview
      simp only [h1, h2, h3, h4, neg_inj]
    refine ⟨h1, funext fun a => ?_, funext fun a => ?_, fun a => ?_⟩
    · show ent _ _ = ent _ _
      rw [hact, h2]
    · show (lact P _ a).1 = (lact P _ a).1
      rw [hact]
    · show _ + mv (-s) _ = -(_ + mv s _)
      rw [hact, h4, mv_neg]
      ring

/-- **[Bhattacharya2026GrayHole] Thm 6 for a fixed protocol**: at most four agents do not explore
every ring with at least `n₀` nodes. -/
theorem four_agents_fail (n₀ : ℕ) (hk : k ≤ 4) : ¬ Good k P n₀ := by
  intro H
  by_cases hall : ∀ j b, -1 ≤ (quiet P 1 (L0 k P) j).pos b ∧ (quiet P 1 (L0 k P) j).pos b ≤ 1
  · refine At.never (.inl rfl) H (n := n₀ + 5) (by omega) (At.start (by omega) (-1)) (-1) 2
      (fun j a _ => ?_) (ndvd ?_ ?_ ?_) (ndvd ?_ ?_ ?_) (fun j a _ => ?_)
    any_goals (push_cast <;> omega)
    · have := hall j a
      push_cast
      omega
    · have := hall j a
      apply ndvd <;> push_cast <;> omega
  · obtain ⟨i, hi, hx⟩ := first_fail (p := fun j => ∀ b, -1 ≤ (quiet P 1 (L0 k P) j).pos b ∧
      (quiet P 1 (L0 k P) j).pos b ≤ 1) (fun b => by simp [quiet, L0]) hall
    push Not at hx
    obtain ⟨a, hx⟩ := hx
    have h1 := hi i le_rfl a
    have h2 := quiet_step (P := P) (.inl rfl) (L0 k P) i a
    by_cases h3 : (quiet P 1 (L0 k P) (i + 1)).pos a = -2
    · exact first_far (.inl rfl) H hk hi h3
    · have h4 : (quiet P 1 (L0 k P) (i + 1)).pos a = 2 := by
        have := hx (by omega)
        omega
      have hm := fun j => (quiet_neg (P := P) (s := 1) (L0 k P) (L0 k P)
        ⟨rfl, rfl, rfl, fun _ => rfl⟩ j).2.2.2
      refine first_far (s := -1) (.inr rfl) H hk (i := i) (a := a) (fun j hj b => ?_) ?_
      · have := hi j hj b
        rw [hm]
        omega
      · rw [hm, h4]

/-! ## The row -/

/-- The instance with `k` agents at the home `0` and the hole `g`. -/
def worldOf (k n : ℕ) (hn : 3 ≤ n) (g : Fin n) (hg : g ≠ home n hn) : GHInst where
  n := n
  D := 2
  G := ringG n hn
  noLoops := oriented_noLoops (ringG_oriented hn)
  connected := oriented_connected (ringG_oriented hn)
  h := home n hn
  g := g
  hole_ne_home := hg
  k := k
  f := 0
  start _ := home n hn
  start_safe _ := hg.symm

/-- **[Bhattacharya2026GrayHole] Thm 6 p. 26**: four agents with face-to-face communication fail on
rings of unknown size, also when they know that the size is at least `n₀`. -/
theorem ring_f2f_unknown_lb :
    Claims.gray_hole_exploration.obligation_lb_Bhattacharya2026GrayHole_ring_f2f_unknown_0_at_model := by
  intro n₀
  rintro ⟨alg, ha, -, -, -, ⟨w, -, -⟩, hall⟩
  have hk : (alg : GHAlgo).k ≤ 4 := ha w
  refine four_agents_fail (P := (alg : GHAlgo).P) n₀ hk fun n hn hn₀ g u hg hu adv => ?_
  have hS := solves_iff.1 (hall ⟨worldOf (alg : GHAlgo).k n hn g hg,
    ringG_oriented hn, fun _ => rfl, fun _ _ => rfl⟩
    (admits_iff.2 ⟨rfl, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩) hn₀)
  exact hS adv ∅ advIdle (by simp) u (ring_reach (ringG_oriented hn) hg.symm hu)

end MobilityMatters.Survey.GrayHoleExploration.Rows.RingF2fUnknownLower
