module

public import MobilityMatters.Formalization.Bound.GrayHoleExploration.RingWhiteboardsUnknown
public import MobilityMatters.Survey.GrayHoleExploration.RingCoords
public import MobilityMatters.Survey.GrayHoleExploration.RingUnknownLower

@[expose] public section

/-!
# Three agents fail on a ring of unknown size with whiteboards (hub task #6267)

Every protocol for at most three co-located honest agents fails on some oriented ring with at least
`n₀` nodes, for every `n₀`, although the nodes have unbounded append-only whiteboards: a lower bound
on the size does not help.

## Table: source → Lean name → status

| Source | Lean name | Status |
|---|---|---|
| [Bhattacharya2026GrayHole] Thm 2 p. 8 with `f = 0`, row `obligation_lb_Bhattacharya2026GrayHole_ring_whiteboards_unknown_0` | `ring_whiteboards_unknown_lb` | PROVED |
| the same for a fixed protocol, all sizes `n ≥ n₀` | `three_agents_fail` | PROVED |
| Thm 2, equal views on the common safe path of `I₁`, `I₂`, `I₃` | `sim_step`, `crun_sim` | PROVED |
| Thm 2, the sets `M`, `P`, `F` and the count | `first_far` | PROVED |
| Thm 2 for `f ≥ 1` Byzantine agents | none | NOT STATED (no Byzantine agents in this variant) |

## Proof

The agents and the boards are followed on a line (`LC`): the home is `0`, and a ring of size `n` is the
line modulo `n`.  `quiet` is the run in which nobody is destroyed (`E₀` of the source).

1. Let `r` be the first round in which an agent moves to distance two from the home, from `-1` to `-2`
   (else mirror the line, `quiet_neg`).  If there is no such round, a node at distance two is never
   visited.  The hole is inactive before round `r` and active from round `r` on.
2. `crun` is the run after round `r` in which an agent that leaves the common safe path
   `0, …, d - 1` is destroyed.  With hole `-1` on `d + 1` nodes (`I₁`) both exits lead to the hole.  If
   nobody leaves to `d`, then `crun` is also the run with hole `-1` on `d + 3` nodes (`I₃`), and the
   safe node `d` is not visited.  If nobody else uses `-1`, it is also the run with hole `-2` on
   `d + 2` nodes (`I₂`), and the safe node `-1` is not visited again.
3. Otherwise three different agents are destroyed in `I₁`, and nobody is left.

## Declared deviations

* The row is read over the class `n₀ ≤ n`, for every `n₀` (ruling of audit #2491): every algorithm for
  at most three agents fails on some admitted instance of the class.
* In the engine, agents at the same node also see each other and exchange a message, and the memory of
  the agents is not restricted.  Both make the lower bound stronger.
* In `I₂` the hole is active in every round from `r` on; the source activates it when an agent enters.
  The living agents see no difference.
* The coordinate lemmas (`pr`, `mv`, `moveTo_pr`) are shared with `Rows/RingF2fUnknownLower.lean`
  through `RingUnknownLower.lean` (hub task 6479).
-/

namespace MobilityMatters.Survey.GrayHoleExploration.Rows.RingWhiteboardsUnknownLower

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GrayHole
open MobilityMatters.Survey.GrayHoleExploration.Models
open MobilityMatters.Survey.GrayHoleExploration.RingCoords
-- the old full names of the shared declarations still resolve (hub task 6479)
export MobilityMatters.Survey.GrayHoleExploration.RingUnknownLower
  (dvd_two first_fail ringG ringG_oriented pr pr_val pr_iff mv ent mv_bound mv_neg moveTo_pr ndvd
    home pr_zero)

/-! ## The line system with boards -/

/-- A configuration on the line. -/
structure LC (k : ℕ) where
  pos : Fin k → ℤ
  alive : Fin k → Bool
  entry : Fin k → Option ℕ
  state : Fin k → ℕ
  board : ℤ → List (ℕ × ℕ)

variable {k : ℕ} (P : Proto) (s : ℤ)

/-- What an agent sees on the line. -/
def lview (L : LC k) (a : Fin k) : View where
  deg := 2
  entry := L.entry a
  mates := (List.finRange k).filterMap fun j =>
    if j ≠ a ∧ L.alive j = true ∧ L.pos j = L.pos a then some (j.val, P.say (L.state j)) else none
  board := L.board (L.pos a)
  pebbles := 0
  carry := 0

/-- What an agent does on the line. -/
def lact (L : LC k) (a : Fin k) : ℕ × Action := P.act (L.state a) (lview P L a)

/-- The entries that the living agents append at `z`. -/
def lentries (L : LC k) (z : ℤ) : List (ℕ × ℕ) :=
  (List.finRange k).filterMap fun a =>
    if L.alive a = true ∧ L.pos a = z then (lact P L a).2.write.map fun m => (a.val, m) else none

/-- A round on the line in which nobody is destroyed. -/
def lq (L : LC k) : LC k where
  pos a := L.pos a + mv s (lact P L a).2.move
  alive := L.alive
  entry a := ent (L.entry a) (lact P L a).2.move
  state a := (lact P L a).1
  board z := L.board z ++ lentries P L z

/-- The configuration after the agents of `K` are destroyed. -/
def kill (L : LC k) (K : Fin k → Bool) : LC k := { L with alive := fun a => L.alive a && !K a }

/-- The quiet run on the line. -/
def quiet (L : LC k) : ℕ → LC k
  | 0 => L
  | i + 1 => lq P s (quiet L i)

/-- A round in which the agents that leave `0, …, d - 1` are destroyed. -/
def cut (d : ℕ) (L : LC k) : LC k :=
  kill (lq P s L) fun a => decide (¬ (0 ≤ (lq P s L).pos a ∧ (lq P s L).pos a < d))

/-- The run on the common safe path `0, …, d - 1`. -/
def crun (d : ℕ) (L : LC k) : ℕ → LC k
  | 0 => L
  | m + 1 => cut P s d (crun d L m)

variable {P s}

/-- Killing no agent, with the destruction predicate `fun _ => false`, leaves the line
configuration `L` unchanged. -/
theorem kill_none (L : LC k) : kill L (fun _ => false) = L := by
  cases L
  simp [kill]

/-- After killing according to `K`, agent `a` is alive in `kill L K` exactly when `a` was
alive in `L` and `K a` is not `true`. -/
theorem kill_alive {L : LC k} {K : Fin k → Bool} {a : Fin k} :
    (kill L K).alive a = true ↔ L.alive a = true ∧ ¬ K a = true := by
  simp [kill]

/-- In one quiet round `lq P s L`, with a direction `s` satisfying `s = 1` or `s = -1`,
agent `a` moves at most one step on the line: its new position lies between `L.pos a - 1` and
`L.pos a + 1` inclusive. -/
theorem lq_step (hs : s = 1 ∨ s = -1) (L : LC k) (a : Fin k) :
    L.pos a - 1 ≤ (lq P s L).pos a ∧ (lq P s L).pos a ≤ L.pos a + 1 := by
  have h := mv_bound hs (lact P L a).2.move
  have e : (lq P s L).pos a = L.pos a + mv s (lact P L a).2.move := rfl
  omega

/-- The quiet run `quiet P s L` destroys nobody: after any number `i` of rounds, its
`alive` field is still `L.alive`. -/
theorem quiet_alive (L : LC k) (i : ℕ) : (quiet P s L i).alive = L.alive := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih

/-- For the protocol `P` and direction `s`, the bound `d`, the line configuration `L`, the number of rounds `m` and the agent `a`: agent `a` is alive in `crun P s d L (m + 1)` exactly when `a` is alive in `crun P s d L m` and the position of `a` after one quiet round `lq P s (crun P s d L m)` lies in `0 ≤ (lq P s (crun P s d L m)).pos a ∧ (lq P s (crun P s d L m)).pos a < d`. The second condition is the survival test used by `cut`: leaving the interval `0, …, d - 1` destroys the agent. There are no explicit hypotheses. -/
theorem crun_succ_alive {d : ℕ} {L : LC k} {m : ℕ} {a : Fin k} :
    (crun P s d L (m + 1)).alive a = true ↔ (crun P s d L m).alive a = true ∧
      0 ≤ (lq P s (crun P s d L m)).pos a ∧ (lq P s (crun P s d L m)).pos a < d := by
  refine kill_alive.trans ?_
  rw [decide_eq_true_eq, not_not]
  rfl

/-- For the protocol `P` and direction `s`, the bound `d`, the line configuration `L`, the number of rounds `m` and the agent `a`: if every agent alive in `L` starts in the interval `0 ≤ L.pos a ∧ L.pos a < d` (hypothesis `h`), and agent `a` is alive in `crun P s d L m` (hypothesis `ha`), then the position of `a` in `crun P s d L m` still lies in that interval, `0 ≤ (crun P s d L m).pos a ∧ (crun P s d L m).pos a < d`. Only the initially alive agents are assumed to start in the interval. -/
theorem crun_window {d : ℕ} {L : LC k}
    (h : ∀ a, L.alive a = true → 0 ≤ L.pos a ∧ L.pos a < d) (m : ℕ) (a : Fin k)
    (ha : (crun P s d L m).alive a = true) :
    0 ≤ (crun P s d L m).pos a ∧ (crun P s d L m).pos a < d := by
  cases m with
  | zero => exact h a ha
  | succ m => exact (crun_succ_alive.1 ha).2

/-- A destroyed agent stays destroyed. -/
theorem crun_mono {d : ℕ} {L : LC k} {a : Fin k} {m m' : ℕ} (hm : m ≤ m')
    (h : (crun P s d L m').alive a = true) : (crun P s d L m).alive a = true := by
  induction m', hm using Nat.le_induction with
  | base => exact h
  | succ m' _ ih => exact ih (crun_succ_alive.1 h).1

/-! ## One round -/

variable (P) in
/-- The environment on the ring of size `n`. -/
def wE (n : ℕ) (hn : 3 ≤ n) (g : Fin n) (ha : HoleAdv) : Env n 2 k :=
  ⟨ringG n hn, g, .grayErasing, .whiteboards, P, ∅, advIdle, ha⟩

variable (s) in
/-- The configuration `C` of the ring is the line configuration `L`, with equal boards on the nodes
`lo, …, d - 1`. -/
structure Sim (n : ℕ) (hn : 3 ≤ n) (lo d : ℤ) (L : LC k) (C : Config n k) : Prop where
  alive : ∀ a, C.alive a = L.alive a
  pos : ∀ a, L.alive a = true → C.pos a = pr n hn s (L.pos a)
  entry : ∀ a, L.alive a = true → C.entry a = L.entry a
  state : ∀ a, L.alive a = true → C.state a = L.state a
  carry : ∀ a, C.carry a = 0
  board : ∀ z, lo ≤ z → z < d → C.board (pr n hn s z) = L.board z

/-- **A round of the ring is a round of the line** in which an active hole removes the agents that
start at it or enter it.  The boards agree on the nodes `lo', …, d - 1`, which an active hole must
avoid. -/
theorem sim_step (hs : s = 1 ∨ s = -1) {n : ℕ} {hn : 3 ≤ n} {g : Fin n} {ha : HoleAdv} {t : ℕ}
    {lo lo' d : ℤ} {L : LC k} {C : Config n k} (S : Sim s n hn lo d L C) (hd : d - lo ≤ n)
    (win : ∀ a, L.alive a = true → lo ≤ L.pos a ∧ L.pos a < d) (hlo : lo ≤ lo')
    (hg : ha.act t = true → ∀ z, lo' ≤ z → z < d → pr n hn s z ≠ g)
    {K : Fin k → Bool} (hK : ∀ a, L.alive a = true → (K a = true ↔ ha.act t = true ∧
      (pr n hn s (L.pos a) = g ∨ pr n hn s ((lq P s L).pos a) = g))) :
    Sim s n hn lo' d (kill (lq P s L) K) ((wE P n hn g ha).round t C) := by
  have inj : ∀ z z', lo ≤ z → z < d → lo ≤ z' → z' < d → pr n hn s z = pr n hn s z' → z = z' := by
    intro z z' h1 h2 h3 h4 e
    rw [pr_iff hn hs, dvd_two (by omega) (by omega)] at e
    omega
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
        exact hj ⟨h1, h4, inj _ _ (win j h4).1 (win j h4).2 (win a hal).1 (win a hal).2 h3⟩
    have hb : C.board (C.pos a) = L.board (L.pos a) := by
      rw [S.pos a hal]
      exact S.board _ (win a hal).1 (win a hal).2
    unfold Env.view
    rw [hm, S.entry a hal, S.carry a, hb]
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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · intro z h1 h2
    have hen : (wE P n hn g ha).entries t C (pr n hn s z) = lentries P L z := by
      unfold Env.entries lentries
      refine congrArg (fun f => List.filterMap f (List.finRange k)) (funext fun a => ?_)
      by_cases h : L.alive a = true ∧ L.pos a = z
      · have hp : C.pos a = pr n hn s z := by rw [S.pos a h.1, h.2]
        have hu : (wE P n hn g ha).up t C a = true :=
          (hup a).2 ⟨h.1, fun h3 => hg h3.1 z h1 h2 (hp.symm.trans h3.2)⟩
        have hw : (wE P n hn g ha).writeOf t C a = (lact P L a).2.write := by
          unfold Env.writeOf
          rw [hres a hu]
          exact ite_eq_right (Finset.notMem_empty a)
        rw [ite_eq_left h, ite_eq_left ⟨hu, hp⟩, hw]
      · rw [ite_eq_right h, ite_eq_right]
        rintro ⟨hu, hp⟩
        have hal := ((hup a).1 hu).1
        rw [S.pos a hal] at hp
        exact h ⟨hal, inj _ _ (win a hal).1 (win a hal).2 (by omega) h2 hp⟩
    show (wE P n hn g ha).newBoard t C (pr n hn s z) = L.board z ++ lentries P L z
    unfold Env.newBoard
    rw [ite_eq_left (show (wE (k := k) P n hn g ha).marking = .whiteboards from rfl),
      ite_eq_right (fun h => hg h.1 z h1 h2 h.2), hen, S.board z (by omega) h2]

/-! ## Runs -/

variable (P) in
/-- The run on the ring of size `n` with hole `g`. -/
def wR (n : ℕ) (hn : 3 ≤ n) (g : Fin n) (ha : HoleAdv) : ℕ → Config n k :=
  (wE P n hn g ha).run (initConfig .whiteboards .none P (home n hn) fun _ => home n hn)

variable (P k) in
/-- The protocol explores every ring with at least `n₀` nodes. -/
def Good (n₀ : ℕ) : Prop :=
  ∀ (n : ℕ) (hn : 3 ≤ n), n₀ ≤ n → ∀ g u : Fin n, g ≠ home n hn → u ≠ g → ∀ ha,
    VisitedIO (wR (k := k) P n hn g ha) ∅ u

variable (P k) in
/-- The start on the line. -/
def L0 : LC k := ⟨fun _ => 0, fun _ => true, fun _ => none, fun a => P.init a.val, fun _ => []⟩


/-- For the ring size `n` with `3 ≤ n` (`hn`), the hole `g`, the hole adversary `ha`, and the interval bounds `lo` and `d`, the initial line configuration `L0 k P` (all `k` agents at `0`, alive, with no entry, initial state `P.init a.val` for agent `a`, and empty boards) simulates the round-0 ring configuration `wR P n hn g ha 0` under `Sim s n hn lo d`. The hole `g`, the adversary `ha` and the interval `lo, …, d - 1` are arbitrary: no hypothesis relates them, and round `0` has not yet been played. -/
theorem sim_start {n : ℕ} (hn : 3 ≤ n) (g : Fin n) (ha : HoleAdv) (lo d : ℤ) :
    Sim s n hn lo d (L0 k P) (wR P n hn g ha 0) :=
  ⟨fun _ => rfl, fun _ _ => (pr_zero hn).symm, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl,
    fun _ _ _ => rfl⟩

/-- Rounds before the first activation. -/
theorem quiet_sim (hs : s = 1 ∨ s = -1) {n : ℕ} {hn : 3 ≤ n} {g : Fin n} {ha : HoleAdv}
    {lo d : ℤ} (hd : d - lo ≤ n) (m : ℕ) (hact : ∀ j, j < m → ha.act j = false)
    (hw : ∀ j, j < m → ∀ a, lo ≤ (quiet P s (L0 k P) j).pos a ∧ (quiet P s (L0 k P) j).pos a < d) :
    Sim s n hn lo d (quiet P s (L0 k P) m) (wR P n hn g ha m) := by
  induction m with
  | zero => exact sim_start hn g ha lo d
  | succ m ih =>
    have h1 := hact m (by omega)
    have h := sim_step (P := P) (g := g) (ha := ha) (t := m) (lo' := lo) hs
      (ih (fun j hj => hact j (by omega)) fun j hj => hw j (by omega)) hd
      (fun a _ => hw m (by omega) a) le_rfl (fun h => by rw [h1] at h; cases h)
      (K := fun _ => false) (by simp [h1])
    rw [kill_none] at h
    exact h

/-- **The common safe path.**  If the hole stays active, is not on the path, and every exit that is
used leads to it, then the run on the ring is `crun`. -/
theorem crun_sim (hs : s = 1 ∨ s = -1) {n : ℕ} {hn : 3 ≤ n} {g : Fin n} {ha : HoleAdv} {d T : ℕ}
    {L : LC k} (S : Sim s n hn 0 d L (wR P n hn g ha T)) (hd : d ≤ n)
    (hw : ∀ a, L.alive a = true → 0 ≤ L.pos a ∧ L.pos a < d) (hact : ∀ t, T ≤ t → ha.act t = true)
    (hg : ∀ z : ℤ, 0 ≤ z → z < d → pr n hn s z ≠ g)
    (hout : ∀ m a, (crun P s d L m).alive a = true →
      ((lq P s (crun P s d L m)).pos a = -1 ∨ (lq P s (crun P s d L m)).pos a = d) →
      pr n hn s ((lq P s (crun P s d L m)).pos a) = g) (m : ℕ) :
    Sim s n hn 0 d (crun P s d L m) (wR P n hn g ha (T + m)) := by
  induction m with
  | zero => exact S
  | succ m ih =>
    refine sim_step hs ih (by omega) (crun_window hw m) le_rfl (fun _ => hg) fun a hal => ?_
    have h1 := crun_window hw m a hal
    have h2 := lq_step (P := P) hs (crun P s d L m) a
    rw [decide_eq_true_eq]
    constructor
    · intro h
      exact ⟨hact _ (Nat.le_add_right T m), .inr (hout m a hal (by omega))⟩
    · rintro ⟨-, h | h⟩ h3
      · exact hg _ h1.1 h1.2 h
      · exact hg _ h3.1 h3.2 h

/-- If the living agents avoid a safe node from some round on, exploration fails. -/
theorem never {n₀ n : ℕ} {hn : 3 ≤ n} (H : Good k P n₀) (hn₀ : n₀ ≤ n) {g u : Fin n}
    {ha : HoleAdv} (hg : g ≠ home n hn) (hu : u ≠ g) {lo d : ℤ} {T : ℕ} {R : ℕ → LC k}
    (S : ∀ m, Sim s n hn lo d (R m) (wR P n hn g ha (T + m))) (M : ℕ)
    (hv : ∀ m, M ≤ m → ∀ a, (R m).alive a = true → pr n hn s ((R m).pos a) ≠ u) : False := by
  obtain ⟨t, ht, a, -, hal, hp⟩ := H n hn hn₀ g u hg hu ha (T + M)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show T ≤ t by omega)
  rw [(S m).alive a] at hal
  rw [(S m).pos a hal] at hp
  exact hv m (by omega) a hal hp

/-! ## The three rings -/

/-- For the ring size `n` with `3 ≤ n` (`hn`) and direction `s = 1 ∨ s = -1` (`hs`), the line coordinates `z` and `z'` whose difference lies strictly between `-(n : ℤ)` and `n` (hypotheses `h1 : -(n : ℤ) < z - z'` and `h2 : z - z' < n`) and are distinct (`h0 : z ≠ z'`) project to different nodes: `pr n hn s z ≠ pr n hn s z'`. A nonzero difference with absolute value below `n` cannot be a multiple of `n`, so the two coordinates cannot represent the same ring node. -/
theorem pr_ne {n : ℕ} (hn : 3 ≤ n) (hs : s = 1 ∨ s = -1) {z z' : ℤ} (h1 : -(n : ℤ) < z - z')
    (h2 : z - z' < n) (h0 : z ≠ z') : pr n hn s z ≠ pr n hn s z' := by
  rw [Ne, pr_iff hn hs]
  exact ndvd h1 h2 (by omega)

/-- **The count of Theorem 2.**  The first agent at distance two moves from `-1` to `-2` in round
`i`. -/
theorem first_far (hs : s = 1 ∨ s = -1) {n₀ : ℕ} (H : Good k P n₀) (hk : k ≤ 3) {i : ℕ} {a : Fin k}
    (hi : ∀ j, j ≤ i → ∀ b, -1 ≤ (quiet P s (L0 k P) j).pos b ∧ (quiet P s (L0 k P) j).pos b ≤ 1)
    (ha : (quiet P s (L0 k P) (i + 1)).pos a = -2) : False := by
  obtain ⟨d, hd, hd3⟩ : ∃ d : ℕ, n₀ ≤ d ∧ 3 ≤ d := ⟨n₀ + 3, by omega, by omega⟩
  have st : ∀ b, (quiet P s (L0 k P) i).pos b - 1 ≤ (quiet P s (L0 k P) (i + 1)).pos b ∧
      (quiet P s (L0 k P) (i + 1)).pos b ≤ (quiet P s (L0 k P) i).pos b + 1 :=
    fun b => lq_step hs _ b
  have hi' := hi i le_rfl
  have ha' : (quiet P s (L0 k P) i).pos a = -1 := by
    have := st a
    have := hi' a
    omega
  let adv : HoleAdv := ⟨fun t => decide (i ≤ t), fun _ => false⟩
  have hact : ∀ t, i ≤ t → adv.act t = true := fun t h => decide_eq_true h
  have hidle : ∀ t, t < i → adv.act t = false := fun t h => decide_eq_false (by omega)
  -- the agents destroyed in round `i`
  let K : Fin k → Bool := fun b => decide
    ((quiet P s (L0 k P) i).pos b = -1 ∨ (quiet P s (L0 k P) (i + 1)).pos b = -1)
  have hKt : ∀ b, K b = true ↔
      ((quiet P s (L0 k P) i).pos b = -1 ∨ (quiet P s (L0 k P) (i + 1)).pos b = -1) :=
    fun b => decide_eq_true_iff
  obtain ⟨L, hL⟩ : ∃ L, L = kill (quiet P s (L0 k P) (i + 1)) K := ⟨_, rfl⟩
  have hLa : ∀ b, L.alive b = true → ¬ K b = true := by
    intro b hb
    rw [hL] at hb
    exact (kill_alive.1 hb).2
  have hw : ∀ b, L.alive b = true → 0 ≤ L.pos b ∧ L.pos b < d := by
    intro b hb
    have h1 := hLa b hb
    rw [hKt] at h1
    have h2 := hi' b
    have h3 := st b
    have h4 : L.pos b = (quiet P s (L0 k P) (i + 1)).pos b := by rw [hL]; rfl
    omega
  -- round `i`
  have first : ∀ (n : ℕ) (hn : 3 ≤ n) (g : ℤ), d + 1 ≤ n →
      (∀ z : ℤ, 0 ≤ z → z < d → pr n hn s z ≠ pr n hn s g) →
      (∀ b, K b = true ↔ (pr n hn s ((quiet P s (L0 k P) i).pos b) = pr n hn s g ∨
        pr n hn s ((quiet P s (L0 k P) (i + 1)).pos b) = pr n hn s g)) →
      Sim s n hn 0 d L (wR P n hn (pr n hn s g) adv (i + 1)) := by
    intro n hn g hdn hg hKg
    rw [hL]
    refine sim_step (lo := -1) (lo' := 0) hs (quiet_sim hs (by omega) i hidle fun j hj b => ?_)
      (by omega) (fun b _ => ?_) (by omega) (fun _ => hg) fun b _ => ?_
    · have := hi j (by omega) b
      omega
    · have := hi' b
      omega
    · rw [hKg b, hact i le_rfl]
      simp only [true_and]
      rfl
  have hK1 : ∀ (n : ℕ) (hn : 3 ≤ n), 4 ≤ n → ∀ b, K b = true ↔
      (pr n hn s ((quiet P s (L0 k P) i).pos b) = pr n hn s (-1) ∨
        pr n hn s ((quiet P s (L0 k P) (i + 1)).pos b) = pr n hn s (-1)) := by
    intro n hn h4 b
    have h1 := hi' b
    have h2 := st b
    rw [hKt, pr_iff hn hs, pr_iff hn hs, dvd_two (by omega) (by omega),
      dvd_two (by omega) (by omega)]
    omega
  have hact' : ∀ t, i + 1 ≤ t → adv.act t = true := fun t h => hact t (by omega)
  by_cases hF : ∃ m f, (crun P s d L m).alive f = true ∧ (lq P s (crun P s d L m)).pos f = d
  · obtain ⟨mf, f, hf, hfd⟩ := hF
    have hf0 : L.alive f = true := crun_mono (Nat.zero_le _) hf
    have hfdead : ¬ (crun P s d L (mf + 1)).alive f = true := by
      rw [crun_succ_alive]
      omega
    have ha0 : ¬ L.alive a = true := fun h => hLa a h ((hKt a).2 (.inl ha'))
    by_cases hP : (∃ p, K p = true ∧ (quiet P s (L0 k P) (i + 1)).pos p ≠ -2) ∨
        ∃ m p, (crun P s d L m).alive p = true ∧ (lq P s (crun P s d L m)).pos p = -1
    · -- the ring of `d + 1` nodes with hole `-1`: three agents are destroyed
      obtain ⟨p, mp, hpa, hpf, hpdead⟩ : ∃ p mp, p ≠ a ∧ p ≠ f ∧
          ¬ (crun P s d L mp).alive p = true := by
        rcases hP with ⟨p, hp, hp2⟩ | ⟨m, p, hp, hp1⟩
        · refine ⟨p, 0, ?_, ?_, fun h => hLa p h hp⟩
          · rintro rfl
            exact hp2 ha
          · rintro rfl
            exact hLa p hf0 hp
        · have hpd : ¬ (crun P s d L (m + 1)).alive p = true := by
            rw [crun_succ_alive]
            omega
          refine ⟨p, m + 1, ?_, ?_, hpd⟩
          · rintro rfl
            exact ha0 (crun_mono (Nat.zero_le _) hp)
          · rintro rfl
            rcases lt_trichotomy m mf with h | h | h
            · exact hpd (crun_mono h hf)
            · subst h
              omega
            · exact hfdead (crun_mono h hp)
      have haf : a ≠ f := by
        rintro rfl
        exact ha0 hf0
      have hall : ∀ b, b = a ∨ b = p ∨ b = f := by
        intro b
        have h1 := b.isLt
        have h2 := a.isLt
        have h3 := p.isLt
        have h4 := f.isLt
        simp only [Fin.ext_iff, ne_eq] at hpa hpf haf ⊢
        omega
      have hg : ∀ z : ℤ, 0 ≤ z → z < d →
          pr (d + 1) (by omega) s z ≠ pr (d + 1) (by omega) s (-1) := fun z h1 h2 =>
        pr_ne _ hs (by push_cast; omega) (by push_cast; omega) (by omega)
      refine never H (n := d + 1) (hn := by omega) (by omega) (g := pr (d + 1) (by omega) s (-1))
        (u := home (d + 1) (by omega)) (ha := adv) ?_ ?_
        (crun_sim hs (first (d + 1) (by omega) (-1) le_rfl hg (hK1 _ _ (by omega))) (by omega) hw
          hact' hg fun m b _ hb => ?_) (mp + mf + 1) fun m hm b hb => ?_
      · rw [← pr_zero (s := s)]
        exact (hg 0 le_rfl (by omega)).symm
      · rw [← pr_zero (s := s)]
        exact hg 0 le_rfl (by omega)
      · rw [pr_iff _ hs, dvd_two (by push_cast; omega) (by push_cast; omega)]
        push_cast
        omega
      · exfalso
        rcases hall b with rfl | rfl | rfl
        · exact ha0 (crun_mono (Nat.zero_le _) hb)
        · exact hpdead (crun_mono (by omega) hb)
        · exact hfdead (crun_mono (by omega) hb)
    · -- the ring of `d + 2` nodes with hole `-2`: the node `-1` is not visited again
      push Not at hP
      obtain ⟨hP0, hP1⟩ := hP
      have hg : ∀ z : ℤ, 0 ≤ z → z < d →
          pr (d + 2) (by omega) s z ≠ pr (d + 2) (by omega) s (-2) := fun z h1 h2 =>
        pr_ne _ hs (by push_cast; omega) (by push_cast; omega) (by omega)
      refine never H (n := d + 2) (hn := by omega) (by omega) (g := pr (d + 2) (by omega) s (-2))
        (u := pr (d + 2) (by omega) s (-1)) (ha := adv) ?_
        (pr_ne _ hs (by push_cast; omega) (by push_cast; omega) (by omega))
        (crun_sim hs (first (d + 2) (by omega) (-2) (by omega) hg fun b => ?_) (by omega) hw
          hact' hg fun m b hal hb => ?_) 0 fun m _ b hb => ?_
      · rw [← pr_zero (s := s)]
        exact (hg 0 le_rfl (by omega)).symm
      · have h1 := hi' b
        have h2 := st b
        have h3 := hP0 b
        rw [hKt] at h3 ⊢
        rw [pr_iff _ hs, pr_iff _ hs, dvd_two (by push_cast; omega) (by push_cast; omega),
          dvd_two (by push_cast; omega) (by push_cast; omega)]
        push_cast
        constructor
        · intro h
          have := h3 h
          omega
        · intro h
          omega
      · have := hP1 m b hal
        rw [pr_iff _ hs, dvd_two (by push_cast; omega) (by push_cast; omega)]
        push_cast
        omega
      · have := crun_window hw m b hb
        exact pr_ne _ hs (by push_cast; omega) (by push_cast; omega) (by omega)
  · -- the ring of `d + 3` nodes with hole `-1`: the node `d` is not visited
    push Not at hF
    have hg : ∀ z : ℤ, 0 ≤ z → z < d →
        pr (d + 3) (by omega) s z ≠ pr (d + 3) (by omega) s (-1) := fun z h1 h2 =>
      pr_ne _ hs (by push_cast; omega) (by push_cast; omega) (by omega)
    refine never H (n := d + 3) (hn := by omega) (by omega) (g := pr (d + 3) (by omega) s (-1))
      (u := pr (d + 3) (by omega) s d) (ha := adv) ?_
      (pr_ne _ hs (by push_cast; omega) (by push_cast; omega) (by omega))
      (crun_sim hs (first (d + 3) (by omega) (-1) (by omega) hg (hK1 _ _ (by omega))) (by omega) hw
        hact' hg fun m b hal hb => ?_) 0 fun m _ b hb => ?_
    · rw [← pr_zero (s := s)]
      exact (hg 0 le_rfl (by omega)).symm
    · have := hF m b hal
      rw [hb.resolve_right this]
    · have := crun_window hw m b hb
      exact pr_ne _ hs (by push_cast; omega) (by push_cast; omega) (by omega)

/-- The mirrored line. -/
theorem quiet_neg (L L' : LC k) (h : L'.alive = L.alive ∧ L'.entry = L.entry ∧ L'.state = L.state ∧
    (∀ a, L'.pos a = -L.pos a) ∧ ∀ z, L'.board z = L.board (-z)) (i : ℕ) :
    (quiet P (-s) L' i).alive = (quiet P s L i).alive ∧
      (quiet P (-s) L' i).entry = (quiet P s L i).entry ∧
      (quiet P (-s) L' i).state = (quiet P s L i).state ∧
      (∀ a, (quiet P (-s) L' i).pos a = -(quiet P s L i).pos a) ∧
      ∀ z, (quiet P (-s) L' i).board z = (quiet P s L i).board (-z) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    have hact : ∀ a, lact P (quiet P (-s) L' i) a = lact P (quiet P s L i) a := by
      intro a
      unfold lact lview
      simp only [h1, h2, h3, h4, h5, neg_inj, neg_neg]
    refine ⟨h1, funext fun a => ?_, funext fun a => ?_, fun a => ?_, fun z => ?_⟩
    · show ent _ _ = ent _ _
      rw [hact, h2]
    · show (lact P _ a).1 = (lact P _ a).1
      rw [hact]
    · show _ + mv (-s) _ = -(_ + mv s _)
      rw [hact, h4, mv_neg]
      ring
    · show _ ++ lentries P _ z = _ ++ lentries P _ (-z)
      rw [h5]
      unfold lentries
      simp only [hact, h1, h4, neg_eq_iff_eq_neg]

/-- **[Bhattacharya2026GrayHole] Thm 2 with `f = 0`, for a fixed protocol**: at most three agents do
not explore every ring with at least `n₀` nodes. -/
theorem three_agents_fail (n₀ : ℕ) (hk : k ≤ 3) : ¬ Good k P n₀ := by
  intro H
  by_cases hall : ∀ j b, -1 ≤ (quiet P 1 (L0 k P) j).pos b ∧ (quiet P 1 (L0 k P) j).pos b ≤ 1
  · have h1 : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := .inl rfl
    refine never (s := 1) H (n := n₀ + 5) (hn := by omega) (by omega)
      (g := pr (n₀ + 5) (by omega) 1 (-1)) (u := pr (n₀ + 5) (by omega) 1 2)
      (ha := ⟨fun _ => false, fun _ => false⟩) (lo := -1) (d := 2) (T := 0)
      (R := quiet P 1 (L0 k P)) ?_
      (pr_ne _ h1 (by push_cast; omega) (by push_cast; omega) (by omega)) (fun m => ?_) 0
      fun m _ b _ => ?_
    · rw [← pr_zero (s := 1)]
      exact pr_ne _ h1 (by push_cast; omega) (by push_cast; omega) (by omega)
    · rw [Nat.zero_add]
      refine quiet_sim h1 (by push_cast; omega) m (fun _ _ => rfl) fun j _ b => ?_
      have := hall j b
      omega
    · have := hall m b
      exact pr_ne _ h1 (by push_cast; omega) (by push_cast; omega) (by omega)
  · obtain ⟨i, hi, hx⟩ := first_fail (p := fun j => ∀ b, -1 ≤ (quiet P 1 (L0 k P) j).pos b ∧
      (quiet P 1 (L0 k P) j).pos b ≤ 1) (fun b => by simp [quiet, L0]) hall
    push Not at hx
    obtain ⟨a, hx⟩ := hx
    have h1 := hi i le_rfl a
    have h2 : (quiet P 1 (L0 k P) i).pos a - 1 ≤ (quiet P 1 (L0 k P) (i + 1)).pos a ∧
      (quiet P 1 (L0 k P) (i + 1)).pos a ≤ (quiet P 1 (L0 k P) i).pos a + 1 :=
      lq_step (.inl rfl) _ a
    by_cases h3 : (quiet P 1 (L0 k P) (i + 1)).pos a = -2
    · exact first_far (.inl rfl) H hk hi h3
    · have h4 : (quiet P 1 (L0 k P) (i + 1)).pos a = 2 := by
        have := hx (by omega)
        omega
      have hm := fun j => (quiet_neg (P := P) (s := 1) (L0 k P) (L0 k P)
        ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩ j).2.2.2.1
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

/-- **[Bhattacharya2026GrayHole] Thm 2 p. 8 with `f = 0`**: three agents with whiteboards fail on
rings of unknown size, also when they know that the size is at least `n₀`. -/
theorem ring_whiteboards_unknown_lb :
    Claims.gray_hole_exploration.obligation_lb_Bhattacharya2026GrayHole_ring_whiteboards_unknown_0_at_model := by
  intro n₀
  rintro ⟨alg, ha, -, -, -, ⟨w, -, -⟩, hall⟩
  have hk : (alg : GHAlgo).k ≤ 3 := ha w
  refine three_agents_fail (P := (alg : GHAlgo).P) n₀ hk fun n hn hn₀ g u hg hu adv => ?_
  have hS := solves_iff.1 (hall ⟨worldOf (alg : GHAlgo).k n hn g hg,
    ringG_oriented hn, fun _ => rfl, fun _ _ => rfl⟩
    (admits_iff.2 ⟨rfl, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩) hn₀)
  exact hS adv ∅ advIdle (by simp) u (ring_reach (ringG_oriented hn) hg.symm hu)

end MobilityMatters.Survey.GrayHoleExploration.Rows.RingWhiteboardsUnknownLower
