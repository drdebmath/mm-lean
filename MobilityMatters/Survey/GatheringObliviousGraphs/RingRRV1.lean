module

public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRAssemble

@[expose] public section

/-!
# GATHERRING, part 5: Lemma V.1 (12 Nov 2026)

`proof/gatherring-lemma-v1.md` §S1–S4 (Theorem A), §L1 (landing) and §L4 (the composition by a
potential), in Lean.  **Result: `v1Hyp : RingRRAssemble.V1Hyp`**, so GATHERRING gathers every
acceptable configuration of rings of at least six nodes (`gathers_ge7'`, `gathers_six'`).

**§1, runs.**  On an occupancy `O : ZMod n → Prop`: a run of `m` empty nodes from `a`
(`RunA`), the largest `m` (`maxRun`, by `Nat.findGreatest`), and the nodes of a biggest run
(`bigR`).  A biggest run next to an occupied node `x` is `x + d, …, x + M d`, and `x + (M+1) d` is
occupied (`big_right`, `big_left`).

**§2–5, Theorem A** on a window of `k` rounds under (W2) and (Flee): `F1`, `F2a`, `F2b`, `lemmaA`,
`run_fwd`, `lemmaB`, `thmA`.

**§6, the rule**: move `m1` answers (Flee) in cases (iii), (i-a) (`rule_flee`) and (Into) in case
(i-b) (`rule_into`).

**§7–8, one step on occupancies**: reflection, one biggest hole (`UniqS`), the step into a biggest
hole (`into_occ`), the landing (`land_flee`, `land_into`, `inv_of_land`).

**§9–11, executions**: the potential `Phi` (`phi_step`, `phi_drop`), the exit bound `t1_exit`
(`k (6n + 4)` rounds), and `v1Hyp`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRV1

open MobilityMatters.Formalization
open MobilityMatters.Schedule
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRRule

/-! ## 1. Runs of empty nodes -/

section runs

variable {n : ℕ} (O : ZMod n → Prop)

/-- `m` empty nodes from `a`. -/
def RunA (a : ZMod n) (m : ℕ) : Prop := ∀ i : ℕ, i < m → ¬ O (a + i)

open Classical in
/-- **The size of a biggest run** of empty nodes. -/
noncomputable def maxRun : ℕ := Nat.findGreatest (fun m => ∃ a, RunA O a m) n

/-- **A node of a biggest run.** -/
def bigR (y : ZMod n) : Prop :=
  ∃ a : ZMod n, ∃ i : ℕ, RunA O a (maxRun O) ∧ i < maxRun O ∧ a + i = y

open Classical in
/-- A biggest run is attained: some starting node `a` has a run of length
`maxRun O` of empty nodes, i.e. `RunA O a (maxRun O)`. The empty run of
length `0` supplies the witness when no nonempty run exists. -/
theorem maxRun_spec : ∃ a, RunA O a (maxRun O) :=
  Nat.findGreatest_spec (P := fun m => ∃ a, RunA O a m) (m := 0) (n := n) (Nat.zero_le _)
    ⟨0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩

open Classical in
/-- Any run of length at most `n` is no longer than a biggest run: if
`RunA O a m` holds (the nodes `a, a+1, …, a+m-1` are all empty) and
`m ≤ n`, then `m ≤ maxRun O`. The bound `m ≤ n` is the search bound of
`Nat.findGreatest` used to define `maxRun`. -/
theorem le_maxRun {a : ZMod n} {m : ℕ} (h : RunA O a m) (hm : m ≤ n) : m ≤ maxRun O :=
  Nat.le_findGreatest hm ⟨a, h⟩

open Classical in
/-- A biggest run is at most as long as the ring: `maxRun O ≤ n`.
This is just the search bound of `Nat.findGreatest` in the definition of
`maxRun`; no hypothesis on `O` is needed. -/
theorem maxRun_le : maxRun O ≤ n := Nat.findGreatest_le _

/-- With an occupied node, a run is shorter than the ring. -/
theorem run_lt [NeZero n] {z : ZMod n} (hz : O z) {a : ZMod n} {m : ℕ} (h : RunA O a m) : m < n := by
  by_contra hc
  push Not at hc
  apply h (z - a).val (lt_of_lt_of_le (ZMod.val_lt _) hc)
  rw [ZMod.natCast_zmod_val]; simpa using hz

/-- Casts of distinct residues below `n` are distinct in `ZMod n`: for a
nontrivial ring (`NeZero n`), if `v < n` and `w < n` and the casts of
`v` and `w` to `ZMod n` are equal, then `v = w` as natural numbers. -/
theorem natCast_inj {v w : ℕ} [NeZero n] (hv : v < n) (hw : w < n)
    (h : (v : ZMod n) = (w : ZMod n)) : v = w := by
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hw] at this

/-- With two occupied nodes, a run leaves at least two nodes. -/
theorem run_le_two [NeZero n] {z₁ z₂ : ZMod n} (h₁ : O z₁) (h₂ : O z₂) (hne : z₁ ≠ z₂)
    {a : ZMod n} {m : ℕ} (h : RunA O a m) : m + 2 ≤ n := by
  have hlt := run_lt O h₁ h
  by_contra hc
  push Not at hc
  have hm : m = n - 1 := by omega
  -- the only node outside the run is `a - 1`
  have out : ∀ z, O z → z = a - 1 := by
    intro z hz
    have hv := ZMod.val_lt (z - a)
    by_cases hv' : (z - a).val < m
    · exact absurd (by rw [ZMod.natCast_zmod_val]; simpa using hz) (h _ hv')
    · have : (z - a).val = n - 1 := by omega
      have e : z - a = ((n - 1 : ℕ) : ZMod n) := by rw [← this, ZMod.natCast_zmod_val]
      rw [Nat.cast_sub (by have := NeZero.pos n; omega), ZMod.natCast_self] at e
      linear_combination e
  exact hne ((out _ h₁).trans (out _ h₂).symm)

/-- **A biggest run beside an occupied node, on its `+` side**: it starts at `x + 1`, and `x + M + 1`
is occupied. -/
theorem big_right [NeZero n] {x : ZMod n} (hx : O x) (hb : bigR O (x + 1)) :
    RunA O (x + 1) (maxRun O) ∧ O (x + 1 + (maxRun O : ZMod n)) := by
  obtain ⟨a, i, hr, hi, hai⟩ := hb
  have hM := run_lt O hx hr
  have ha : a = x + 1 := by
    by_cases h0 : i = 0
    · subst h0; simpa using hai
    · exfalso
      apply hr (i - 1) (by omega)
      rw [show a + ((i - 1 : ℕ) : ZMod n) = x by
        rw [Nat.cast_sub (by omega)]; linear_combination hai]
      exact hx
  subst ha
  refine ⟨hr, ?_⟩
  by_contra hno
  have : maxRun O + 1 ≤ maxRun O := le_maxRun O (a := x + 1) (m := maxRun O + 1) (fun j hj => by
    by_cases hj' : j < maxRun O
    · exact hr j hj'
    · rw [show j = maxRun O by omega]; exact hno) (by omega)
  omega

/-- **On the `−` side**: the run is `x − M, …, x − 1`, and `x − M − 1` is occupied. -/
theorem big_left [NeZero n] {x : ZMod n} (hx : O x) (hb : bigR O (x - 1)) :
    RunA O (x - (maxRun O : ZMod n)) (maxRun O) ∧ O (x - (maxRun O : ZMod n) - 1) := by
  obtain ⟨a, i, hr, hi, hai⟩ := hb
  have hM := run_lt O hx hr
  have hi' : i = maxRun O - 1 := by
    by_contra hc
    apply hr (i + 1) (by omega)
    rw [show a + ((i + 1 : ℕ) : ZMod n) = x by push_cast; linear_combination hai]
    exact hx
  have ha : a = x - (maxRun O : ZMod n) := by
    rw [hi'] at hai
    have : (1 : ℕ) ≤ maxRun O := by omega
    rw [Nat.cast_sub this] at hai
    push_cast at hai; linear_combination hai
  subst ha
  refine ⟨hr, ?_⟩
  by_contra hno
  have : maxRun O + 1 ≤ maxRun O := le_maxRun O (a := x - (maxRun O : ZMod n) - 1)
    (m := maxRun O + 1) (fun j hj => by
      by_cases hj0 : j = 0
      · subst hj0; simpa using hno
      · have := hr (j - 1) (by omega)
        rwa [show x - (maxRun O : ZMod n) - 1 + (j : ZMod n) =
          x - (maxRun O : ZMod n) + ((j - 1 : ℕ) : ZMod n) by
            rw [Nat.cast_sub (by omega)]; ring]) (by omega)
  omega

end runs

/-! ## 2. Executions: one round -/

section exec

variable {axes : GatherAxes} {w : RingInstance} {alg : RingProgram} (e : Execution axes w alg)

/-- The occupancy at round `s`. -/
def occS (s : ℕ) : ZMod w.n → Prop := OccC (e.pos s)

/-- The size of a biggest hole at round `s`. -/
noncomputable def MS (s : ℕ) : ℕ := maxRun (occS e s)

/-- A node of a biggest hole at round `s`. -/
def bigS (s : ℕ) (y : ZMod w.n) : Prop := bigR (occS e s) y

/-- **(Flee)** at round `s` ([proof/gatherring-lemma-v1.md] §S2): the robot of the round stays
when no neighbour is a node of a biggest hole, and otherwise steps away from such a neighbour. -/
def Flee (s : ℕ) : Prop :=
  ∀ j, e.active s = {j} →
    (¬ bigS e s (e.pos s j + 1) ∧ ¬ bigS e s (e.pos s j - 1) → e.pos (s + 1) j = e.pos s j) ∧
    (bigS e s (e.pos s j + 1) ∨ bigS e s (e.pos s j - 1) →
      (bigS e s (e.pos s j + 1) ∧ e.pos (s + 1) j = e.pos s j - 1) ∨
      (bigS e s (e.pos s j - 1) ∧ e.pos (s + 1) j = e.pos s j + 1))

/-- **(W2)**: two occupied nodes. -/
def Two (s : ℕ) : Prop := ∃ y₁ y₂, y₁ ≠ y₂ ∧ occS e s y₁ ∧ occS e s y₂

/-- Occupancy one round later, when round `s` activates exactly the single
robot `j` (`e.active s = {j}`). A node `y` is occupied at round `s + 1`
iff `y` is the mover's new position `e.pos (s + 1) j`, or some other
robot `i ≠ j` already stood on `y` at round `s` and hence stays there.
In particular the mover's old node may become empty. -/
theorem occ_next {s : ℕ} {j : Fin alg.robots} (hj : e.active s = {j}) (y : ZMod w.n) :
    occS e (s + 1) y ↔ (y = e.pos (s + 1) j ∨ ∃ i, i ≠ j ∧ e.pos s i = y) := by
  constructor
  · rintro ⟨i, hi⟩
    by_cases hij : i = j
    · subst hij; left; exact hi.symm
    · right; exact ⟨i, hij, by rw [← hi, e.step_idle s i (by rw [hj]; exact hij)]⟩
  · rintro (h | ⟨i, hij, hi⟩)
    · exact ⟨j, h.symm⟩
    · exact ⟨i, by rw [e.step_idle s i (by rw [hj]; exact hij), hi]⟩

/-- **F1 (one step)**: under (Flee) and (W2), the biggest hole does not shrink, and grows when the
mover's node empties. -/
theorem F1 [NeZero w.n] {s : ℕ} (hT : Two e s) (hF : Flee e s) {j : Fin alg.robots}
    (hj : e.active s = {j}) :
    MS e s ≤ MS e (s + 1) ∧ (¬ occS e (s + 1) (e.pos s j) → MS e s + 1 ≤ MS e (s + 1)) := by
  set x := e.pos s j with hxdef
  set M := MS e s with hMdef
  have hMe : M = maxRun (occS e s) := rfl
  have hMe' : MS e (s + 1) = maxRun (occS e (s + 1)) := rfl
  have hx : occS e s x := ⟨j, rfl⟩
  obtain ⟨y₁, y₂, hne, h₁, h₂⟩ := hT
  have hn := NeZero.pos w.n
  -- the same occupancy if the robot stays
  have same : e.pos (s + 1) j = x → ∀ y, occS e (s + 1) y ↔ occS e s y := by
    intro hs y
    rw [occ_next e hj]
    constructor
    · rintro (h | ⟨i, -, hi⟩)
      · exact ⟨j, by rw [h, hs]⟩
      · exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩
      by_cases hij : i = j
      · left; rw [hs, ← hi, hij]
      · right; exact ⟨i, hij, hi⟩
  have others : ∀ y, ¬ occS e s y → y ≠ e.pos (s + 1) j → ¬ occS e (s + 1) y := by
    intro y hy hy' h
    rcases (occ_next e hj y).1 h with h | ⟨i, -, hi⟩
    · exact hy' h
    · exact hy ⟨i, hi⟩
  obtain ⟨hstay, hmove⟩ := hF j hj
  by_cases hb : bigS e s (x + 1) ∨ bigS e s (x - 1)
  · rcases hmove hb with ⟨hb1, hp⟩ | ⟨hb1, hp⟩
    · obtain ⟨hr, -⟩ := big_right (occS e s) hx hb1
      have h2 := run_le_two (occS e s) h₁ h₂ hne hr
      have hr' : RunA (occS e (s + 1)) (x + 1) M := by
        intro i hi
        refine others _ (hr i hi) ?_
        rw [hp]; intro he
        have : ((i + 2 : ℕ) : ZMod w.n) = 0 := by push_cast; linear_combination he
        rw [ZMod.natCast_eq_zero_iff] at this
        have := Nat.le_of_dvd (by omega) this; omega
      refine ⟨le_maxRun _ hr' (by omega), fun hxe => ?_⟩
      apply le_maxRun (occS e (s + 1)) (a := x) (m := M + 1) (fun i hi => ?_) (by omega)
      by_cases hi0 : i = 0
      · subst hi0; simpa using hxe
      · have := hr' (i - 1) (by omega)
        rwa [show x + 1 + ((i - 1 : ℕ) : ZMod w.n) = x + (i : ZMod w.n) by
          rw [Nat.cast_sub (by omega)]; ring] at this
    · obtain ⟨hr, -⟩ := big_left (occS e s) hx hb1
      have h2 := run_le_two (occS e s) h₁ h₂ hne hr
      have hr' : RunA (occS e (s + 1)) (x - (M : ZMod w.n)) M := by
        intro i hi
        refine others _ (hr i hi) ?_
        rw [hp]; intro he
        have : ((M + 1 - i : ℕ) : ZMod w.n) = 0 := by
          rw [Nat.cast_sub (by omega)]; push_cast; linear_combination -he
        rw [ZMod.natCast_eq_zero_iff] at this
        have := Nat.le_of_dvd (by omega) this; omega
      refine ⟨le_maxRun _ hr' (by omega), fun hxe => ?_⟩
      apply le_maxRun (occS e (s + 1)) (a := x - (M : ZMod w.n)) (m := M + 1) (fun i hi => ?_)
        (by omega)
      by_cases hiM : i = M
      · subst hiM; simpa using hxe
      · exact hr' i (by omega)
  · push Not at hb
    have hs := hstay hb
    have hsame := same hs
    have : MS e (s + 1) = M := by
      simp only [MS, hMdef, MS]
      congr 1; funext y; exact propext (hsame y)
    refine ⟨this.ge, fun hxe => absurd ((hsame x).2 hx) hxe⟩

end exec

/-! ## 3. A window with the biggest hole constant: F2, F3 -/

section window

variable {axes : GatherAxes} {w : RingInstance} {alg : RingProgram} (e : Execution axes w alg)
  [NeZero w.n] (π : Equiv.Perm (Fin alg.robots))
  (hπ : ∀ t j, t % alg.robots = j.val → e.active t = {π j}) (hk : 0 < alg.robots) (t : ℕ)
  (hW : ∀ s, t ≤ s → s < t + alg.robots → Two e s ∧ Flee e s)

/-- The robot of round `s`. -/
def robOf (s : ℕ) : Fin alg.robots := π ⟨s % alg.robots, Nat.mod_lt _ hk⟩

include hπ in
/-- The active robot of round `s` is `robOf π hk s`, under the round-robin
hypothesis `hπ` carried in the section. By definition `robOf π hk s` is
`π ⟨s % alg.robots, _⟩`, so `e.active s = {robOf π hk s}`. -/
theorem act_robOf (s : ℕ) : e.active s = {robOf π hk s} := hπ s _ rfl

include hπ hW hk in
/-- `M` never shrinks in the window. -/
theorem M_mono (s : ℕ) (hs : t ≤ s) : ∀ s', s ≤ s' → s' ≤ t + alg.robots → MS e s ≤ MS e s' := by
  intro s' hs'
  induction s', hs' using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ s' hs' ih =>
    intro hle
    obtain ⟨hT, hF⟩ := hW s' (by omega) (by omega)
    exact le_trans (ih (by omega)) (F1 e hT hF (act_robOf e π hπ hk s')).1

variable (hc : MS e (t + alg.robots) = MS e t)

include hπ hW hc hk in
/-- With `M` the same at both ends, `M` is constant. -/
theorem M_const (s : ℕ) (h1 : t ≤ s) (h2 : s ≤ t + alg.robots) : MS e s = MS e t := by
  have h3 := M_mono e π hπ hk t hW t le_rfl s h1 h2
  have h4 := M_mono e π hπ hk t hW s h1 (t + alg.robots) h2 le_rfl
  omega

include hπ hW hc hk in
/-- **F2(a): no node empties.** -/
theorem F2a (s : ℕ) (h1 : t ≤ s) : ∀ s', s ≤ s' → s' ≤ t + alg.robots → ∀ y,
    occS e s y → occS e s' y := by
  intro s' hs'
  induction s', hs' using Nat.le_induction with
  | base => intro _ y h; exact h
  | succ s' hs' ih =>
    intro hle y hy
    have hy' := ih (by omega) y hy
    obtain ⟨hT, hF⟩ := hW s' (by omega) (by omega)
    set j := robOf π hk s'
    have hj := act_robOf e π hπ hk s'
    obtain ⟨i, hi⟩ := hy'
    by_cases hij : i = j
    · by_contra hno
      have := (F1 e hT hF hj).2 (by
        have : e.pos s' (robOf π hk s') = y := by
          rw [show robOf π hk s' = i from hij.symm]; exact hi
        rw [this]; exact hno)
      have e1 := M_const e π hπ hk t hW hc s' (by omega) (by omega)
      have e2 := M_const e π hπ hk t hW hc (s' + 1) (by omega) hle
      omega
    · exact ⟨i, by rw [e.step_idle s' i (by rw [hj]; exact hij), hi]⟩

include hπ hW hc hk in
/-- **F2(b)**: a node of a biggest hole at a later round was one at every earlier round. -/
theorem F2b (s s' : ℕ) (h1 : t ≤ s) (h2 : s ≤ s') (h3 : s' ≤ t + alg.robots) (y : ZMod w.n)
    (hb : bigS e s' y) : bigS e s y := by
  obtain ⟨a, i, hr, hi, hai⟩ := hb
  have e1 := M_const e π hπ hk t hW hc s h1 (by omega)
  have e2 := M_const e π hπ hk t hW hc s' (by omega) h3
  have hM : maxRun (occS e s) = maxRun (occS e s') := by
    show MS e s = MS e s'; omega
  refine ⟨a, i, fun m hm h => ?_, by rw [hM]; exact hi, hai⟩
  exact hr m (by rw [← hM]; exact hm) (F2a e π hπ hk t hW hc s h1 s' h2 h3 _ h)

/-- A node of a biggest hole is empty. -/
theorem big_empty {s : ℕ} {y : ZMod w.n} (hb : bigS e s y) : ¬ occS e s y := by
  obtain ⟨a, i, hr, hi, rfl⟩ := hb
  exact hr i hi

/-- The nodes of a run of the biggest size are nodes of a biggest hole. -/
theorem big_of_run {s : ℕ} {a : ZMod w.n} (hr : RunA (occS e s) a (MS e s)) (i : ℕ)
    (hi : i < MS e s) : bigS e s (a + i) := ⟨a, i, hr, hi, rfl⟩

/-! ## 4. Lemma A: no robot steps into a biggest hole -/

/-- The robot of round `s` steps onto a node of a biggest hole. -/
def StepIn (s : ℕ) : Prop :=
  (bigS e s (e.pos s (robOf π hk s) + 1) ∧ e.pos (s + 1) (robOf π hk s) = e.pos s (robOf π hk s) + 1) ∨
  (bigS e s (e.pos s (robOf π hk s) - 1) ∧ e.pos (s + 1) (robOf π hk s) = e.pos s (robOf π hk s) - 1)

include hπ hW hc in
/-- **The first entry into an empty run of the biggest size is a step into a biggest hole.** -/
theorem first_entry (s u : ℕ) (h1 : t ≤ s) (h2 : s < u) (h3 : u ≤ t + alg.robots) (a : ZMod w.n)
    (hΛ : RunA (occS e s) a (MS e t)) (hu : ¬ RunA (occS e u) a (MS e t)) :
    ∃ s', s ≤ s' ∧ s' < u ∧ StepIn e π hk s' ∧ RunA (occS e s') a (MS e t) ∧
      ∃ i, i < MS e t ∧ e.pos (s' + 1) (robOf π hk s') = a + i := by
  classical
  have hex : ∃ m, ¬ RunA (occS e (s + m)) a (MS e t) := ⟨u - s, by rw [show s + (u - s) = u by omega]; exact hu⟩
  set m := Nat.find hex with hm
  have hmspec : ¬ RunA (occS e (s + m)) a (MS e t) := Nat.find_spec hex
  have hm0 : m ≠ 0 := by intro h0; rw [h0] at hmspec; exact hmspec (by simpa using hΛ)
  have hmu : m ≤ u - s := Nat.find_min' hex (by rw [show s + (u - s) = u by omega]; exact hu)
  have hprev : RunA (occS e (s + (m - 1))) a (MS e t) := by
    have := Nat.find_min hex (show m - 1 < m by omega); simpa using this
  set s' := s + (m - 1) with hs'
  have hs'1 : s' + 1 = s + m := by omega
  -- a node of the run gets a robot at round `s'`
  simp only [RunA, not_forall, not_not, exists_prop] at hmspec
  obtain ⟨i, hi, hocc⟩ := hmspec
  have htarget : ∃ i, i < MS e t ∧ e.pos (s' + 1) (robOf π hk s') = a + i := by
    have hj := act_robOf e π hπ hk s'
    have hocc' := hocc
    rw [← hs'1] at hocc'
    rcases (occ_next e hj _).1 hocc' with htgt | ⟨i', -, hi'⟩
    · exact ⟨i, hi, htgt.symm⟩
    · exact absurd ⟨i', hi'⟩ (hprev i hi)
  refine ⟨s', by omega, by omega, ?_, hprev, htarget⟩
  rw [← hs'1] at hocc
  have hj := act_robOf e π hπ hk s'
  set j := robOf π hk s'
  rcases (occ_next e hj _).1 hocc with htgt | ⟨i', -, hi'⟩
  swap
  · exact absurd ⟨i', hi'⟩ (hprev i hi)
  -- the mover's target is `a + i`; it moved, so to a neighbour
  obtain ⟨hT, hF⟩ := hW s' (by omega) (by omega)
  obtain ⟨hstay, hmove⟩ := hF j hj
  have hMs' : MS e s' = MS e t := M_const e π hπ hk t hW hc s' (by omega) (by omega)
  have hbig : bigS e s' (a + i) := by
    have := big_of_run e (a := a) (s := s') (by rw [hMs']; exact hprev) i (by rw [hMs']; exact hi)
    exact this
  by_cases hb : bigS e s' (e.pos s' j + 1) ∨ bigS e s' (e.pos s' j - 1)
  · rcases hmove hb with ⟨-, hp⟩ | ⟨-, hp⟩
    · right; refine ⟨?_, hp⟩; rw [← hp, ← htgt]; exact hbig
    · left; refine ⟨?_, hp⟩; rw [← hp, ← htgt]; exact hbig
  · push Not at hb
    have := hstay hb
    exact absurd ⟨j, by rw [← this, ← htgt]⟩ (hprev i hi)

include hπ hW hc hk in
/-- **The robot that ends on `y`** (steps 2–4 of Lemma A): if both neighbours of an occupied
node `y` are nodes of a biggest hole at round `s`, then at some later round of the window neither
is. -/
theorem q_late (s : ℕ) (h1 : t ≤ s) (h2 : s < t + alg.robots) (y : ZMod w.n)
    (hy : occS e s y) (hR : bigS e s (y + 1)) (hL : bigS e s (y - 1)) :
    ∃ τ, s < τ ∧ τ < t + alg.robots ∧ ¬ bigS e τ (y + 1) ∧ ¬ bigS e τ (y - 1) := by
  have hyk : occS e (t + alg.robots) y := F2a e π hπ hk t hW hc s h1 (t + alg.robots) (by omega) le_rfl y hy
  obtain ⟨q, hq⟩ := hyk
  obtain ⟨τ, hτ1, hτ2, hqτ, huniq⟩ := RingRRContract.rr_window ⟨π, hπ⟩ hk t q
  -- `q` keeps its node before and after its round
  have before : ∀ r, t ≤ r → r ≤ τ → e.pos r q = e.pos t q := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => intro _; rfl
    | succ r hr ih =>
      intro hle
      rw [e.step_idle r q (fun h => by have := huniq r hr (by omega) h; omega), ih (by omega)]
  have after : ∀ r, τ + 1 ≤ r → r ≤ t + alg.robots → e.pos r q = e.pos (τ + 1) q := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => intro _; rfl
    | succ r hr ih =>
      intro hle
      rw [e.step_idle r q (fun h => by have := huniq r (by omega) (by omega) h; omega), ih (by omega)]
  have hqy : e.pos (τ + 1) q = y := by rw [← after (t + alg.robots) (by omega) le_rfl]; exact hq
  have hjτ : e.active τ = {q} := by
    rw [act_robOf e π hπ hk τ]
    have := hqτ; rw [act_robOf e π hπ hk τ, Set.mem_singleton_iff] at this; rw [this]
  obtain ⟨hT, hF⟩ := hW τ hτ1 hτ2
  obtain ⟨hstay, hmove⟩ := hF q hjτ
  -- the moves are to neighbours
  have c2 : (2 : ZMod w.n) ≠ 0 := by
    obtain ⟨a, i, hr, hi, -⟩ := hR
    obtain ⟨y₁, y₂, hne, h₁, h₂⟩ := (hW s h1 h2).1
    have := run_le_two (occS e s) h₁ h₂ hne hr
    exact_mod_cast RingRRFull.natCast_ne_zero_of_lt (n := w.n) (d := 2) (by norm_num) (by omega)
  have hne : ∀ z : ZMod w.n, z + 1 ≠ z - 1 := fun z h => c2 (by linear_combination h)
  -- where `q` stands at its round
  have hpos : e.pos τ q = y := by
    by_contra hneq
    have hmv : e.pos (τ + 1) q ≠ e.pos τ q := by rw [hqy]; exact fun h => hneq h.symm
    by_cases hb : bigS e τ (e.pos τ q + 1) ∨ bigS e τ (e.pos τ q - 1)
    · -- `q` came from `y ± 1`, a node of a biggest hole at `s`
      have hfrom : e.pos τ q = y + 1 ∨ e.pos τ q = y - 1 := by
        rcases hmove hb with ⟨-, hp⟩ | ⟨-, hp⟩
        · left; rw [hqy] at hp; linear_combination -hp
        · right; rw [hqy] at hp; linear_combination -hp
      by_cases hτs : τ ≤ s
      · have hbR := F2b e π hπ hk t hW hc τ s hτ1 hτs (by omega) _ hR
        have hbL := F2b e π hπ hk t hW hc τ s hτ1 hτs (by omega) _ hL
        rcases hfrom with h | h
        · exact big_empty e hbR ⟨q, h⟩
        · exact big_empty e hbL ⟨q, h⟩
      · have hs := before s h1 (by omega)
        have hτ := before τ hτ1 le_rfl
        rcases hfrom with h | h
        · exact big_empty e hR ⟨q, by rw [hs, ← hτ, h]⟩
        · exact big_empty e hL ⟨q, by rw [hs, ← hτ, h]⟩
    · push Not at hb
      exact hmv (hstay hb)
  -- `q` stays at its round, so it sees no biggest hole beside it
  have c1 : (1 : ZMod w.n) ≠ 0 := by
    intro h; apply c2; linear_combination 2 * h
  have hst : ¬ bigS e τ (y + 1) ∧ ¬ bigS e τ (y - 1) := by
    by_contra hc'
    have hb' : bigS e τ (e.pos τ q + 1) ∨ bigS e τ (e.pos τ q - 1) := by rw [hpos]; tauto
    rcases hmove hb' with ⟨-, hp⟩ | ⟨-, hp⟩
    · rw [hqy, hpos] at hp; exact c1 (by linear_combination hp)
    · rw [hqy, hpos] at hp; exact c1 (by linear_combination -hp)
  -- and its round is after `s`
  have hτs : s < τ := by
    by_contra hle
    push Not at hle
    exact hst.1 (F2b e π hπ hk t hW hc τ s hτ1 hle (by omega) _ hR)
  exact ⟨τ, hτs, hτ2, hst⟩

include hπ hW hc in
/-- **Lemma A** ([proof/gatherring-lemma-v1.md] §S4): in a window with the biggest hole of the
same size at both ends, no robot steps onto a node of a biggest hole. -/
theorem lemmaA : ∀ s, t ≤ s → s < t + alg.robots → ¬ StepIn e π hk s := by
  suffices H : ∀ m s, t + alg.robots - s = m → t ≤ s → s < t + alg.robots → ¬ StepIn e π hk s by
    intro s h1 h2; exact H _ s rfl h1 h2
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
  intro s hm h1 h2 hS
  have hj := act_robOf e π hπ hk s
  set j := robOf π hk s with hjdef
  set y := e.pos s j with hydef
  have hy : occS e s y := ⟨j, rfl⟩
  obtain ⟨hT, hF⟩ := hW s h1 h2
  obtain ⟨hstay, hmove⟩ := hF j hj
  have hMs : MS e s = MS e t := M_const e π hπ hk t hW hc s h1 (by omega)
  set M := MS e t with hMdef
  have hMe : maxRun (occS e s) = M := hMs
  obtain ⟨y₁, y₂, hne, o₁, o₂⟩ := hT
  -- the biggest hole beside `y` gives `M ≥ 1` and `M + 2 ≤ n`
  have hbig1 : bigS e s (y + 1) ∨ bigS e s (y - 1) := by
    rcases hS with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have hM1 : 1 ≤ M ∧ M + 2 ≤ w.n := by
    rcases hbig1 with ⟨a, i, hr, hi, -⟩ | ⟨a, i, hr, hi, -⟩ <;>
      exact ⟨by rw [← hMe]; omega, by rw [← hMe]; exact run_le_two _ o₁ o₂ hne hr⟩
  have c2 : (2 : ZMod w.n) ≠ 0 := by
    exact_mod_cast RingRRFull.natCast_ne_zero_of_lt (n := w.n) (d := 2) (by norm_num) (by omega)
  -- both neighbours are nodes of a biggest hole
  have hRL : bigS e s (y + 1) ∧ bigS e s (y - 1) := by
    rcases hS with ⟨hR, hp⟩ | ⟨hL, hp⟩
    · refine ⟨hR, ?_⟩
      rcases hmove (Or.inl hR) with ⟨-, hp'⟩ | ⟨hL, -⟩
      · exact absurd (by linear_combination hp' - hp : (2 : ZMod w.n) = 0) c2
      · exact hL
    · refine ⟨?_, hL⟩
      rcases hmove (Or.inr hL) with ⟨hR, -⟩ | ⟨-, hp'⟩
      · exact hR
      · exact absurd (by linear_combination hp - hp' : (2 : ZMod w.n) = 0) c2
  obtain ⟨τ, hτ1, hτ2, nR, nL⟩ := q_late e π hπ hk t hW hc s h1 h2 y hy hRL.1 hRL.2
  have hMτ : MS e τ = M := M_const e π hπ hk t hW hc τ (by omega) (by omega)
  have later : ∀ s', s < s' → s' < t + alg.robots → ¬ StepIn e π hk s' := fun s' a b =>
    IH (t + alg.robots - s') (by omega) s' rfl (by omega) b
  rcases hS with ⟨-, hp⟩ | ⟨-, hp⟩
  · -- the robot stepped to `y + 1`; the biggest hole on its other side is `y − M, …, y − 1`
    obtain ⟨hr, -⟩ := big_left (occS e s) hy hRL.2
    rw [hMe] at hr
    have hnot : ¬ RunA (occS e τ) (y - (M : ZMod w.n)) M := by
      intro hr'
      apply nL
      have := big_of_run e (s := τ) (a := y - (M : ZMod w.n)) (by rw [hMτ]; exact hr') (M - 1)
        (by rw [hMτ]; omega)
      rwa [show y - (M : ZMod w.n) + ((M - 1 : ℕ) : ZMod w.n) = y - 1 by
        rw [Nat.cast_sub (by omega)]; ring] at this
    obtain ⟨s', hs1, hs2, hSt, -, i, hi, htgt⟩ :=
      first_entry e π hπ hk t hW hc s τ h1 hτ1 (by omega) _ hr hnot
    by_cases hss : s' = s
    · subst hss
      rw [hp] at htgt
      have : ((M + 1 - i : ℕ) : ZMod w.n) = 0 := by
        rw [Nat.cast_sub (by omega)]; push_cast; linear_combination htgt
      rw [ZMod.natCast_eq_zero_iff] at this
      have := Nat.le_of_dvd (by omega) this; omega
    · exact later s' (by omega) (by omega) hSt
  · -- the robot stepped to `y − 1`; the biggest hole on its other side is `y + 1, …, y + M`
    obtain ⟨hr, -⟩ := big_right (occS e s) hy hRL.1
    rw [hMe] at hr
    have hnot : ¬ RunA (occS e τ) (y + 1) M := by
      intro hr'
      apply nR
      have := big_of_run e (s := τ) (a := y + 1) (by rw [hMτ]; exact hr') 0 (by rw [hMτ]; omega)
      simpa using this
    obtain ⟨s', hs1, hs2, hSt, -, i, hi, htgt⟩ :=
      first_entry e π hπ hk t hW hc s τ h1 hτ1 (by omega) _ hr hnot
    by_cases hss : s' = s
    · subst hss
      rw [hp] at htgt
      have : ((i + 2 : ℕ) : ZMod w.n) = 0 := by push_cast; linear_combination -htgt
      rw [ZMod.natCast_eq_zero_iff] at this
      have := Nat.le_of_dvd (by omega) this; omega
    · exact later s' (by omega) (by omega) hSt

/-! ## 5. Biggest holes stay; Lemma B; Theorem A -/

include hπ hk in
/-- **F3**: each robot has one round in the window, and keeps its node before and after it. -/
theorem rr_robot (q : Fin alg.robots) : ∃ τ, t ≤ τ ∧ τ < t + alg.robots ∧ e.active τ = {q} ∧
    (∀ r, t ≤ r → r ≤ τ → e.pos r q = e.pos t q) ∧
    (∀ r, τ + 1 ≤ r → r ≤ t + alg.robots → e.pos r q = e.pos (τ + 1) q) := by
  obtain ⟨τ, hτ1, hτ2, hqτ, huniq⟩ := RingRRContract.rr_window ⟨π, hπ⟩ hk t q
  refine ⟨τ, hτ1, hτ2, ?_, ?_, ?_⟩
  · rw [act_robOf e π hπ hk τ]
    have := hqτ; rw [act_robOf e π hπ hk τ, Set.mem_singleton_iff] at this; rw [this]
  · intro r hr
    induction r, hr using Nat.le_induction with
    | base => intro _; rfl
    | succ r hr ih =>
      intro hle
      rw [e.step_idle r q (fun h => by have := huniq r hr (by omega) h; omega), ih (by omega)]
  · intro r hr
    induction r, hr using Nat.le_induction with
    | base => intro _; rfl
    | succ r hr ih =>
      intro hle
      rw [e.step_idle r q (fun h => by have := huniq r (by omega) (by omega) h; omega), ih (by omega)]

include hπ hW hc hk in
/-- **A run of the biggest size stays empty** to the end of the window (Lemma A and (Flee)). -/
theorem run_fwd (s : ℕ) (h1 : t ≤ s) (a : ZMod w.n) (hr : RunA (occS e s) a (MS e t)) :
    ∀ s', s ≤ s' → s' ≤ t + alg.robots → RunA (occS e s') a (MS e t) := by
  intro s' hs'
  induction s', hs' using Nat.le_induction with
  | base => intro _; exact hr
  | succ s' hs' ih =>
    intro hle i hi hocc
    have hr' := ih (by omega)
    have hj := act_robOf e π hπ hk s'
    rcases (occ_next e hj _).1 hocc with hp | ⟨l, -, hl⟩
    · obtain ⟨-, hF⟩ := hW s' (by omega) (by omega)
      obtain ⟨hstay, hmove⟩ := hF _ hj
      have hMs' : MS e s' = MS e t := M_const e π hπ hk t hW hc s' (by omega) (by omega)
      have hbig : bigS e s' (a + i) :=
        big_of_run e (by rw [hMs']; exact hr') i (by rw [hMs']; exact hi)
      have hx : occS e s' (e.pos s' (robOf π hk s')) := ⟨_, rfl⟩
      by_cases hb : bigS e s' (e.pos s' (robOf π hk s') + 1) ∨
          bigS e s' (e.pos s' (robOf π hk s') - 1)
      · rcases hmove hb with ⟨-, hp'⟩ | ⟨-, hp'⟩
        · apply lemmaA e π hπ hk t hW hc s' (by omega) (by omega)
          right; refine ⟨?_, hp'⟩; rw [← hp', ← hp]; exact hbig
        · apply lemmaA e π hπ hk t hW hc s' (by omega) (by omega)
          left; refine ⟨?_, hp'⟩; rw [← hp', ← hp]; exact hbig
      · rw [not_or] at hb
        exact hr' i hi (by rw [hp, hstay hb]; exact hx)
    · exact hr' i hi ⟨l, hl⟩

/-- A run of `M` empty nodes at every time of the window. -/
def RunW (a : ZMod w.n) : Prop :=
  ∀ s, t ≤ s → s ≤ t + alg.robots → RunA (occS e s) a (MS e t)

include hπ hW hc hk in
/-- A run of the biggest size at one round of the window persists through
the whole window. If `s` lies in the window (`t ≤ s ≤ t + alg.robots`)
and the nodes `a, …, a + MS e t - 1` are empty at round `s`
(`RunA (occS e s) a (MS e t)`), then `RunW e t a` holds: the same run
of length `MS e t` is present at every round between `t` and
`t + alg.robots` inclusive. The section hypotheses `hπ`, `hW` (two
occupied nodes and Flee on each round) and `hc` (the biggest hole has
the same size at both ends of the window) are used. -/
theorem runW_of (s : ℕ) (h1 : t ≤ s) (h2 : s ≤ t + alg.robots) (a : ZMod w.n)
    (hr : RunA (occS e s) a (MS e t)) : RunW e t a := by
  intro s' h1' h2'
  rcases le_total s s' with h | h
  · exact run_fwd e π hπ hk t hW hc s h1 a hr s' h h2'
  · intro i hi hocc
    exact hr i hi (F2a e π hπ hk t hW hc s' h1' s h h2 _ hocc)

include hπ hW hk in
/-- A persistent run of the biggest size leaves room for two occupied
nodes. If `RunW e t a` holds, then `MS e t + 2 ≤ w.n`: at round `t`
the hypothesis `hW` supplies two distinct occupied nodes, and a run of
empty nodes in a ring with two occupied nodes has length at most
`w.n - 2` (see `run_le_two`). -/
theorem runW_two {a : ZMod w.n} (hr : RunW e t a) : MS e t + 2 ≤ w.n := by
  obtain ⟨⟨y₁, y₂, hne, o₁, o₂⟩, -⟩ := hW t le_rfl (by omega)
  exact run_le_two _ o₁ o₂ hne (hr t le_rfl (by omega))

include hπ hW hc hk in
/-- The node after a run of the biggest size is occupied at every time. -/
theorem runW_right {a : ZMod w.n} (hr : RunW e t a) (s : ℕ) (h1 : t ≤ s)
    (h2 : s ≤ t + alg.robots) : occS e s (a + (MS e t : ZMod w.n)) := by
  by_contra hno
  have hMs := M_const e π hπ hk t hW hc s h1 h2
  have h2' := runW_two e π hπ hk t hW hr
  have := le_maxRun (occS e s) (a := a) (m := MS e t + 1) (fun i hi => by
      by_cases h' : i < MS e t
      · exact hr s h1 h2 i h'
      · rw [show i = MS e t by omega]; exact hno) (by omega)
  have : MS e t + 1 ≤ MS e s := this
  omega

include hπ hW hc hk in
/-- The node before a run of the biggest size is occupied at every time. -/
theorem runW_left {a : ZMod w.n} (hr : RunW e t a) (s : ℕ) (h1 : t ≤ s)
    (h2 : s ≤ t + alg.robots) : occS e s (a - 1) := by
  by_contra hno
  have hMs := M_const e π hπ hk t hW hc s h1 h2
  have h2' := runW_two e π hπ hk t hW hr
  have := le_maxRun (occS e s) (a := a - 1) (m := MS e t + 1) (fun i hi => by
      cases i with
      | zero => simpa using hno
      | succ i =>
        have := hr s h1 h2 i (by omega)
        rwa [show a - 1 + ((i + 1 : ℕ) : ZMod w.n) = a + (i : ZMod w.n) by push_cast; ring])
    (by omega)
  have : MS e t + 1 ≤ MS e s := this
  omega

include hπ hW hc hk in
/-- **Lemma B** ([proof/gatherring-lemma-v1.md] §S4): before a biggest hole `a, …, a + M − 1`
there is an island of two nodes `a − 2, a − 1`, and before it another biggest hole. -/
theorem lemmaB (hM : 1 ≤ MS e t) {a : ZMod w.n} (hr : RunW e t a) :
    RunW e t (a - ((MS e t + 2 : ℕ) : ZMod w.n)) := by
  set M := MS e t with hMdef
  have h2' : M + 2 ≤ w.n := runW_two e π hπ hk t hW hr
  have c1 : (1 : ZMod w.n) ≠ 0 := by
    exact_mod_cast RingRRFull.natCast_ne_zero_of_lt (n := w.n) (d := 1) (by norm_num) (by omega)
  obtain ⟨q, hq⟩ := runW_left e π hπ hk t hW hc hr (t + alg.robots) (by omega) le_rfl
  obtain ⟨τ, hτ1, hτ2, hjτ, -, after⟩ := rr_robot e π hπ hk t q
  have hqa : e.pos (τ + 1) q = a - 1 := by rw [← after (t + alg.robots) (by omega) le_rfl]; exact hq
  obtain ⟨hT, hF⟩ := hW τ hτ1 hτ2
  obtain ⟨hstay, hmove⟩ := hF q hjτ
  have hMτ : MS e τ = M := M_const e π hπ hk t hW hc τ hτ1 (by omega)
  have hx : occS e τ (e.pos τ q) := ⟨q, rfl⟩
  have hrτ := hr τ hτ1 (by omega)
  by_cases hpos : e.pos τ q = a - 1
  · -- `q` stands next to the hole at its round: it leaves
    have hb : bigS e τ (e.pos τ q + 1) := by
      rw [hpos, sub_add_cancel]
      have := big_of_run e (s := τ) (a := a) (by rw [hMτ]; exact hrτ) 0 (by rw [hMτ]; omega)
      simpa using this
    rcases hmove (Or.inl hb) with ⟨-, hp⟩ | ⟨-, hp⟩
    · rw [hqa, hpos] at hp; exact (c1 (by linear_combination hp)).elim
    · rw [hqa, hpos] at hp; exact (c1 (by linear_combination -hp)).elim
  · -- `q` stepped onto `a − 1`
    have hb : bigS e τ (e.pos τ q + 1) ∨ bigS e τ (e.pos τ q - 1) := by
      by_contra hb; rw [not_or] at hb
      exact hpos (by rw [← hstay hb, hqa])
    rcases hmove hb with ⟨-, hp⟩ | ⟨hL, hp⟩
    · -- from `a`: but `a` is empty
      rw [hqa] at hp
      exfalso
      apply hrτ 0 (by omega)
      have : e.pos τ q = a := by linear_combination -hp
      simpa [this] using hx
    · -- from `a − 2`, fleeing the biggest hole `a − M − 2, …, a − 3`
      obtain ⟨hr', -⟩ := big_left (occS e τ) hx hL
      have hm : maxRun (occS e τ) = M := hMτ
      rw [hm] at hr'
      have hpa : e.pos τ q = a - 2 := by rw [hqa] at hp; linear_combination -hp
      rw [hpa] at hr'
      have := runW_of e π hπ hk t hW hc τ hτ1 (by omega) _ hr'
      convert this using 1
      push_cast; ring

include hπ hW hc hk in
/-- Iterating a persistent biggest run around the ring. If the biggest
hole at round `t` is nonempty (`1 ≤ MS e t`) and `RunW e t a` holds,
then for every `j : ℕ` the run shifted backwards by `j * (MS e t + 2)`
nodes, `RunW e t (a - ((j * (MS e t + 2) : ℕ) : ZMod w.n))`, also holds.
Each step moves by one run of length `MS e t` plus the two occupied
nodes beside it. The section hypotheses `hπ`, `hW`, `hc` and `hk` are
used. -/
theorem runW_iter (hM : 1 ≤ MS e t) {a : ZMod w.n} (hr : RunW e t a) :
    ∀ j : ℕ, RunW e t (a - ((j * (MS e t + 2) : ℕ) : ZMod w.n)) := by
  intro j
  induction j with
  | zero => simpa using hr
  | succ j ih =>
    have := lemmaB e π hπ hk t hW hc hM ih
    convert this using 1
    push_cast; ring

include hπ hW hc hk in
/-- **Theorem A** ([proof/gatherring-lemma-v1.md] §S3): in a window of `k` rounds under (W2) and
(Flee), if the biggest hole has the same size `M ≥ 1` at both ends, then at every time of the
window every occupied node has exactly one occupied neighbour and every empty node is a node of a
biggest hole. -/
theorem thmA (hM : 1 ≤ MS e t) (s : ℕ) (h1 : t ≤ s) (h2 : s ≤ t + alg.robots) :
    RingRRCyc.AllTwoA (occS e s) ∧ ∀ z, ¬ occS e s z → bigS e s z := by
  set M := MS e t with hMdef
  obtain ⟨a, ha⟩ := maxRun_spec (occS e t)
  have hr : RunW e t a := runW_of e π hπ hk t hW hc t le_rfl (by omega) a ha
  have h2' : M + 2 ≤ w.n := runW_two e π hπ hk t hW hr
  have hMs : MS e s = M := M_const e π hπ hk t hW hc s h1 h2
  set c := M + 2 with hcdef
  -- every node, by its distance before `a + M − 1`
  have key : ∀ z : ZMod w.n, ∃ j r : ℕ, r < c ∧
      z = a - ((j * c : ℕ) : ZMod w.n) + (M : ZMod w.n) - 1 - (r : ZMod w.n) := by
    intro z
    refine ⟨(a + M - 1 - z).val / c, (a + M - 1 - z).val % c, Nat.mod_lt _ (by omega), ?_⟩
    have hd := Nat.div_add_mod (a + M - 1 - z).val c
    have hv : (((a + M - 1 - z).val : ℕ) : ZMod w.n) = a + M - 1 - z := ZMod.natCast_zmod_val _
    have hd' : ((c * ((a + M - 1 - z).val / c) + (a + M - 1 - z).val % c : ℕ) : ZMod w.n) =
        a + M - 1 - z := by rw [hd]; exact hv
    push_cast at hd' ⊢
    linear_combination hd'
  have runAt : ∀ j : ℕ, RunA (occS e s) (a - ((j * c : ℕ) : ZMod w.n)) M := fun j =>
    runW_iter e π hπ hk t hW hc hM hr j s h1 h2
  have leftAt : ∀ j : ℕ, occS e s (a - ((j * c : ℕ) : ZMod w.n) - 1) := fun j =>
    runW_left e π hπ hk t hW hc (runW_iter e π hπ hk t hW hc hM hr j) s h1 h2
  have rightAt : ∀ j : ℕ, occS e s (a - ((j * c : ℕ) : ZMod w.n) + (M : ZMod w.n)) := fun j =>
    runW_right e π hπ hk t hW hc (runW_iter e π hπ hk t hW hc hM hr j) s h1 h2
  -- the three kinds of nodes
  have kind : ∀ z : ZMod w.n,
      (∃ j i : ℕ, i < M ∧ z = a - ((j * c : ℕ) : ZMod w.n) + (i : ZMod w.n)) ∨
      (∃ j : ℕ, z = a - ((j * c : ℕ) : ZMod w.n) - 1) ∨
      (∃ j : ℕ, z = a - (((j + 1) * c : ℕ) : ZMod w.n) + (M : ZMod w.n)) := by
    intro z
    obtain ⟨j, r, hr, hz⟩ := key z
    by_cases h0 : r < M
    · left; refine ⟨j, M - 1 - r, by omega, ?_⟩
      rw [hz, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    · by_cases h3 : r = M
      · right; left; refine ⟨j, ?_⟩; rw [hz, h3]; ring
      · right; right; refine ⟨j, ?_⟩
        rw [hz, show r = M + 1 by omega, hcdef]; push_cast; ring
  have emptyKind : ∀ j i : ℕ, i < M → ¬ occS e s (a - ((j * c : ℕ) : ZMod w.n) + (i : ZMod w.n)) :=
    fun j i hi => runAt j i hi
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · rcases kind z with ⟨j, i, hi, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact absurd hz (emptyKind j i hi)
    · -- the left node of an island: its right neighbour is empty
      right
      refine ⟨?_, ?_⟩
      · have := emptyKind j 0 (by omega); simpa using this
      · have := rightAt (j + 1)
        convert this using 1; rw [hcdef]; push_cast; ring
    · -- the right node of an island: its left neighbour is empty
      left
      refine ⟨?_, ?_⟩
      · have := leftAt j
        convert this using 1; rw [hcdef]; push_cast; ring
      · have := emptyKind (j + 1) (M - 1) (by omega)
        convert this using 2; rw [Nat.cast_sub hM]; push_cast; ring
  · rcases kind z with ⟨j, i, hi, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact big_of_run e (by rw [hMs]; exact runAt j) i (by rw [hMs]; exact hi)
    · exact absurd (leftAt j) hz
    · exact absurd (rightAt (j + 1)) hz

end window

/-! ## 6. The rule in task T1: (Flee) and (Into) -/

section rule

open RingRRCyc RingRRAssemble RingRRCheck

variable {n : ℕ} [NeZero n]

/-- A node of a biggest run is empty: if `bigR O y` holds, some run of
length `maxRun O` contains `y` as one of its `maxRun O` empty nodes, so
`¬ O y`. -/
theorem bigR_empty {O : ZMod n → Prop} {y : ZMod n} (h : bigR O y) : ¬ O y := by
  obtain ⟨a, i, hr, hi, rfl⟩ := h
  exact hr i hi

/-- A hole is no longer than a biggest run: if `HoleA O x len` holds
(the nodes `x, …, x + len - 1` are empty, with occupied nodes at
`x - 1` and `x + len`), then `len ≤ maxRun O`. The emptiness part of
`HoleA` is a `RunA O x len`, and `HoleA` gives `len < n`, hence
`len ≤ n`, for `le_maxRun`. -/
theorem hole_le_max {O : ZMod n → Prop} {x : ZMod n} {len : ℕ} (h : HoleA O x len) :
    len ≤ maxRun O :=
  le_maxRun O (a := x) h.2.2.2.2 h.2.1.le

/-- A run of the biggest size, with an occupied node somewhere, is a hole. -/
theorem hole_of_run {O : ZMod n → Prop} {z : ZMod n} (hz : O z) {a : ZMod n}
    (hr : RunA O a (maxRun O)) (h1 : 1 ≤ maxRun O) : HoleA O a (maxRun O) := by
  have hlt := run_lt O hz hr
  refine ⟨h1, hlt, ?_, ?_, hr⟩
  · by_contra hno
    have := le_maxRun O (a := a - 1) (m := maxRun O + 1) (fun i hi => by
      cases i with
      | zero => simpa using hno
      | succ i =>
        have := hr i (by omega)
        rwa [show a - 1 + ((i + 1 : ℕ) : ZMod n) = a + (i : ZMod n) by push_cast; ring]) (by omega)
    omega
  · by_contra hno
    have := le_maxRun O (a := a) (m := maxRun O + 1) (fun i hi => by
      by_cases h' : i < maxRun O
      · exact hr i h'
      · rw [show i = maxRun O by omega]; exact hno) (by omega)
    omega

/-- **A biggest hole of the rule** (`BigA`) is a hole of the size `maxRun`. -/
theorem bigA_iff {O : ZMod n → Prop} {z : ZMod n} (hz : O z) (x : ZMod n) (len : ℕ) :
    BigA O x len ↔ HoleA O x len ∧ len = maxRun O := by
  constructor
  · rintro ⟨h, hmax⟩
    refine ⟨h, le_antisymm (hole_le_max h) ?_⟩
    have h1 : 1 ≤ maxRun O := le_trans h.1 (hole_le_max h)
    obtain ⟨a, ha⟩ := maxRun_spec O
    exact hmax a _ (hole_of_run hz ha h1)
  · rintro ⟨h, rfl⟩
    exact ⟨h, fun y l hy => hole_le_max hy⟩

/-- The right neighbour of an occupied node is a biggest hole exactly
when it is a node of a biggest run. For `O p` (occupied at `p`), there
exists `len` with `BigA O (p + 1) len` (a hole of length `len` starting
at `p + 1` of maximal length) iff `bigR O (p + 1)`. This is the
`+`-side test of move `m1` in terms of `bigR`. -/
theorem nbR_iff {O : ZMod n → Prop} {p : ZMod n} (hp : O p) :
    (∃ len, BigA O (p + 1) len) ↔ bigR O (p + 1) := by
  constructor
  · rintro ⟨len, hb⟩
    obtain ⟨h, rfl⟩ := (bigA_iff hp _ _).1 hb
    exact ⟨p + 1, 0, h.2.2.2.2, h.1, by simp⟩
  · intro hb
    have h1 : 1 ≤ maxRun O := by obtain ⟨a, i, -, hi, -⟩ := hb; omega
    obtain ⟨hr, -⟩ := big_right O hp hb
    exact ⟨_, (bigA_iff hp _ _).2 ⟨hole_of_run hp hr h1, rfl⟩⟩

/-- The `-` neighbour of an occupied node is a biggest hole exactly
when it is a node of a biggest run. For `O p` (occupied at `p`), there
is a `y` and `len` with `BigA O y len` and `y + (len : ZMod n) = p`
(a biggest hole ending at `p`, with occupied node `p` on its right)
iff `bigR O (p - 1)`. This is the `−`-side test of move `m1` in
terms of `bigR`. -/
theorem nbL_iff {O : ZMod n → Prop} {p : ZMod n} (hp : O p) :
    (∃ y len, BigA O y len ∧ y + (len : ZMod n) = p) ↔ bigR O (p - 1) := by
  constructor
  · rintro ⟨y, len, hb, hy⟩
    obtain ⟨h, rfl⟩ := (bigA_iff hp _ _).1 hb
    exact ⟨y, maxRun O - 1, h.2.2.2.2, by have := h.1; omega, by
      rw [Nat.cast_sub h.1]; push_cast; linear_combination hy⟩
  · intro hb
    have h1 : 1 ≤ maxRun O := by obtain ⟨a, i, -, hi, -⟩ := hb; omega
    obtain ⟨hr, -⟩ := big_left O hp hb
    exact ⟨_, _, (bigA_iff hp _ _).2 ⟨hole_of_run hp hr h1, rfl⟩, by ring⟩

/-- **The two tests of move `m1`, in a frame**: "a biggest hole on my `+` side" and "on my `−`
side" are `bigR` at the two neighbours. -/
theorem nb_frame {O : ZMod n → Prop} {p : ZMod n} (hp : O p) (o : Bool) :
    ((∃ len, BigA (fun z => O (p + sign o * z)) 1 len) ↔ bigR O (p + sign o)) ∧
    ((∃ x len, BigA (fun z => O (p + sign o * z)) x len ∧ x + (len : ZMod n) = 0) ↔
      bigR O (p - sign o)) := by
  have hb : ∀ x len, BigA (fun z => O (p + sign o * z)) x len ↔
      BigA O (holeMap p o x len) len :=
    fun x len => ⟨big_of_affine O p o x len, big_to_affine O p o x len⟩
  simp only [hb]
  cases o
  · simp only [holeMap, sign, Bool.false_eq_true, ite_false]
    constructor
    · rw [show p + -1 = p - 1 by ring, ← nbL_iff hp]
      constructor
      · rintro ⟨len, h⟩; exact ⟨_, len, h, by ring⟩
      · rintro ⟨y, len, h, hy⟩
        exact ⟨len, by convert h using 1; linear_combination -hy⟩
    · rw [show p - -1 = p + 1 by ring, ← nbR_iff hp]
      constructor
      · rintro ⟨x, len, h, hx⟩
        exact ⟨len, by convert h using 1; linear_combination hx⟩
      · rintro ⟨len, h⟩
        exact ⟨-(len : ZMod n), len, by convert h using 1; ring, by ring⟩
  · simp only [holeMap, sign, ite_true]
    refine ⟨nbR_iff hp, ?_⟩
    rw [← nbL_iff hp]
    constructor
    · rintro ⟨x, len, h, hx⟩; exact ⟨_, len, h, by linear_combination hx⟩
    · rintro ⟨y, len, h, hy⟩
      exact ⟨y - p, len, by rwa [add_sub_cancel], by linear_combination hy⟩

/-- In task T1 the rule plays move `m1`. -/
theorem grMove_T1 {k : ℕ} (c : Fin k → ZMod n) (p : ZMod n) (o : Bool) (h : InT1 (OccC c)) :
    grMove n (view .none c p o) = mT1 (fun z => OccC c (p + sign o * z)) := by
  obtain ⟨n1, n2, n3, np, n4, n5, n6, n7⟩ := h
  unfold grMove
  dsimp only
  rw [occV_view, if_neg (by rw [o1_iff]; exact n1), if_neg (by rw [o2_iff]; exact n2),
    if_neg (by rw [o3_iff]; exact n3), if_neg (by rw [p_iff]; exact np),
    if_neg (by rw [twoHoles_iff]; exact n4), if_neg (by rw [oneHole_iff]; exact n5),
    if_neg (by rw [noHole_iff, oneHole_iff]; rintro (h | h); exact n6 h; exact n7 h)]

/-- **(Flee)** from the rule: in task T1, case (iii) or case (i) with one biggest hole. -/
theorem rule_flee {k : ℕ} (c : Fin k → ZMod n) (hT1 : InT1 (OccC c))
    (hcase : (¬ AllTwoA (OccC c) ∧ ¬ TwoOnesA (OccC c)) ∨
      (AllTwoA (OccC c) ∧ UniqueBigA (OccC c)))
    (x : ZMod n) (hx : OccC c x) (o : Bool) :
    (¬ bigR (OccC c) (x + 1) ∧ ¬ bigR (OccC c) (x - 1) →
      x + sign o * (grMove n (view .none c x o)).delta = x) ∧
    (bigR (OccC c) (x + 1) ∨ bigR (OccC c) (x - 1) →
      (bigR (OccC c) (x + 1) ∧ x + sign o * (grMove n (view .none c x o)).delta = x - 1) ∨
      (bigR (OccC c) (x - 1) ∧ x + sign o * (grMove n (view .none c x o)).delta = x + 1)) := by
  classical
  rw [grMove_T1 c x o hT1]
  unfold mT1
  dsimp only
  simp only [(nb_frame hx o).1, (nb_frame hx o).2, mul_one]
  rcases hcase with ⟨hA, hTO⟩ | ⟨hA, hU⟩
  · rw [if_neg (show ¬ AllTwoA (fun z => OccC c (x + sign o * z)) from by rw [allTwo_iff]; exact hA),
      if_neg (show ¬ TwoHolesA (fun z => OccC c (x + sign o * z))
      (fun l₁ l₂ => l₁ = 1 ∧ l₂ = 1) from by rw [twoHoles_iff]; exact hTO)]
    cases o <;> simp only [sign, Bool.false_eq_true, ite_false, ite_true] <;>
      by_cases hR : bigR (OccC c) (x + 1) <;> by_cases hL : bigR (OccC c) (x - 1) <;>
      simp_all [Move.delta, sub_eq_add_neg] <;> ring
  · rw [if_pos (show AllTwoA (fun z => OccC c (x + sign o * z)) from by rw [allTwo_iff]; exact hA),
      if_pos (show UniqueBigA (fun z => OccC c (x + sign o * z)) from by rw [uniqueBig_iff]; exact hU)]
    have hR0 := @bigR_empty _ _ (OccC c) (x + 1)
    have hL0 := @bigR_empty _ _ (OccC c) (x - 1)
    have hAx := hA x hx
    cases o <;> simp only [sign, Bool.false_eq_true, ite_false, ite_true] <;>
      by_cases hR : bigR (OccC c) (x + 1) <;> by_cases hL : bigR (OccC c) (x - 1) <;>
      simp_all [Move.delta, sub_eq_add_neg] <;> ring

/-- **(Into)** from the rule: in task T1, case (i) with several biggest holes, a robot next to a
biggest hole steps into it. -/
theorem rule_into {k : ℕ} (c : Fin k → ZMod n) (hT1 : InT1 (OccC c))
    (hA : AllTwoA (OccC c)) (hU : ¬ UniqueBigA (OccC c))
    (x : ZMod n) (hx : OccC c x) (o : Bool) :
    (¬ bigR (OccC c) (x + 1) ∧ ¬ bigR (OccC c) (x - 1) →
      x + sign o * (grMove n (view .none c x o)).delta = x) ∧
    (bigR (OccC c) (x + 1) → x + sign o * (grMove n (view .none c x o)).delta = x + 1) ∧
    (bigR (OccC c) (x - 1) → x + sign o * (grMove n (view .none c x o)).delta = x - 1) := by
  classical
  rw [grMove_T1 c x o hT1]
  unfold mT1
  dsimp only
  simp only [(nb_frame hx o).1, (nb_frame hx o).2, mul_one]
  rw [if_pos (show AllTwoA (fun z => OccC c (x + sign o * z)) from by rw [allTwo_iff]; exact hA),
    if_neg (show ¬ UniqueBigA (fun z => OccC c (x + sign o * z)) from by rw [uniqueBig_iff]; exact hU)]
  have hR0 := @bigR_empty _ _ (OccC c) (x + 1)
  have hL0 := @bigR_empty _ _ (OccC c) (x - 1)
  have hAx := hA x hx
  cases o <;> simp only [sign, Bool.false_eq_true, ite_false, ite_true] <;>
    by_cases hR : bigR (OccC c) (x + 1) <;> by_cases hL : bigR (OccC c) (x - 1) <;>
    simp_all [Move.delta, sub_eq_add_neg] <;> ring

end rule

/-! ## 7. One step, on occupancies: reflection, uniqueness, the step into a biggest hole -/

section occ

open RingRRCyc

variable {n : ℕ} [NeZero n]

/-- Two runs whose first nodes follow occupied nodes, sharing a node, start at the same node. -/
theorem run_same {O : ZMod n → Prop} {b b' : ZMod n} {l l' i i' : ℕ} (hb : O (b - 1))
    (hb' : O (b' - 1)) (hr : RunA O b l) (hr' : RunA O b' l') (hi : i < l) (hi' : i' < l')
    (he : b + i = b' + i') : b = b' := by
  rcases lt_trichotomy i i' with h | rfl | h
  · exfalso
    apply hr' (i' - i - 1) (by omega)
    rw [show b' + ((i' - i - 1 : ℕ) : ZMod n) = b - 1 by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; linear_combination -he]
    exact hb
  · linear_combination he
  · exfalso
    apply hr (i - i' - 1) (by omega)
    rw [show b + ((i - i' - 1 : ℕ) : ZMod n) = b' - 1 by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; linear_combination he]
    exact hb'

/-- **One biggest hole**, on runs: every run of the biggest size starts at the same node. -/
def UniqS (O : ZMod n → Prop) : Prop := ∃ a, ∀ b, RunA O b (maxRun O) → b = a

/-- Three consecutive occupied nodes. -/
def ThreeRow (O : ZMod n → Prop) : Prop := ∃ y, O (y - 1) ∧ O y ∧ O (y + 1)

/-- `ThreeRow O` says some `y` has `O (y - 1)`, `O y` and `O (y + 1)`.
Such an occupied `y` has occupied neighbours on both sides, so it
cannot satisfy the two alternatives in `AllTwoA O` (exactly one
occupied neighbour on each side, in the sense of that definition).
Hence `ThreeRow O` implies `¬ AllTwoA O`. -/
theorem three_not_allTwo {O : ZMod n → Prop} (h : ThreeRow O) : ¬ AllTwoA O := by
  obtain ⟨y, h1, h2, h3⟩ := h
  intro hA
  rcases hA y h2 with ⟨-, h⟩ | ⟨h, -⟩
  · exact h h1
  · exact h h3

/-- With `O z` (an occupied node `z`) and `1 ≤ maxRun O` (a biggest
run is nonempty), `UniqueBigA O` and `UniqS O` say the same thing:
`UniqueBigA O` gives a `BigA` hole of maximal length with every hole
of that length starting at the same node, while `UniqS O` gives a
node `a` such that every run of length `maxRun O` starts at `a`. -/
theorem uniq_iff {O : ZMod n → Prop} {z : ZMod n} (hz : O z) (h1 : 1 ≤ maxRun O) :
    UniqueBigA O ↔ UniqS O := by
  constructor
  · rintro ⟨x, len, hb, hu⟩
    obtain ⟨hh, rfl⟩ := (bigA_iff hz _ _).1 hb
    exact ⟨x, fun b hr => hu b (hole_of_run hz hr h1)⟩
  · rintro ⟨a, ha⟩
    obtain ⟨a', ha'⟩ := maxRun_spec O
    have e := ha a' ha'
    subst e
    exact ⟨a', maxRun O, (bigA_iff hz _ _).2 ⟨hole_of_run hz ha' h1, rfl⟩,
      fun y hy => ha y hy.2.2.2.2⟩

/-- A run of the biggest size, with an occupied node, follows an occupied node. -/
theorem run_prev {O : ZMod n → Prop} {z : ZMod n} (hz : O z) {a : ZMod n}
    (hr : RunA O a (maxRun O)) (h1 : 1 ≤ maxRun O) : O (a - 1) :=
  (hole_of_run hz hr h1).2.2.1

/-! ### Reflection -/

/-- The occupancy read backwards. -/
def refl (O : ZMod n → Prop) : ZMod n → Prop := fun y => O (-y)

/-- Reflection is involutive: reflecting `O` twice, with
`refl O y = O (-y)`, returns the original occupancy `O`. -/
theorem refl_refl (O : ZMod n → Prop) : refl (refl O) = O := by
  funext y; simp [refl]

/-- Reflection reverses a run. If `RunA O a m` (the nodes
`a, a + 1, …, a + m - 1` are empty), then the reflected occupancy
`refl O` has a run of the same length `m` starting at
`-(a + (m : ZMod n) - 1)`. -/
theorem run_refl {O : ZMod n → Prop} {a : ZMod n} {m : ℕ} (h : RunA O a m) :
    RunA (refl O) (-(a + (m : ZMod n) - 1)) m := by
  intro i hi
  have := h (m - 1 - i) (by omega)
  simp only [refl]
  convert this using 2
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring

/-- Reflection does not change the size of a biggest run:
`maxRun (refl O) = maxRun O`. -/
theorem maxRun_refl (O : ZMod n → Prop) : maxRun (refl O) = maxRun O := by
  have key : ∀ O : ZMod n → Prop, maxRun O ≤ maxRun (refl O) := fun O => by
    obtain ⟨a, ha⟩ := maxRun_spec O
    exact le_maxRun _ (run_refl ha) (maxRun_le O)
  have := key (refl O)
  rw [refl_refl] at this
  exact le_antisymm this (key O)

/-- Reflection sends a node of a biggest run to a node of a biggest
run of the reflected occupancy: `bigR O y` implies
`bigR (refl O) (-y)`. -/
theorem bigR_refl {O : ZMod n → Prop} {y : ZMod n} (h : bigR O y) : bigR (refl O) (-y) := by
  obtain ⟨a, i, hr, hi, rfl⟩ := h
  refine ⟨-(a + (maxRun O : ZMod n) - 1), maxRun O - 1 - i, ?_, ?_, ?_⟩
  · rw [maxRun_refl]; exact run_refl hr
  · rw [maxRun_refl]; omega
  · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring

/-- Reflection, on nodes of biggest runs, is the negation test:
`bigR (refl O) y` holds exactly when `bigR O (-y)` holds. -/
theorem bigR_refl_iff {O : ZMod n → Prop} {y : ZMod n} : bigR (refl O) y ↔ bigR O (-y) := by
  constructor
  · intro h
    have := bigR_refl h
    rwa [refl_refl] at this
  · intro h
    have := bigR_refl h
    rwa [neg_neg] at this

/-- Uniqueness of a biggest run is preserved under reflection in
this direction: if `UniqS (refl O)` (all runs of length
`maxRun (refl O)` start at one node), then `UniqS O` (all runs of
length `maxRun O` start at one node). -/
theorem uniq_refl {O : ZMod n → Prop} (h : UniqS (refl O)) : UniqS O := by
  obtain ⟨a, ha⟩ := h
  refine ⟨-(a + (maxRun O : ZMod n) - 1), fun b hb => ?_⟩
  have := ha _ (by rw [maxRun_refl]; exact run_refl hb)
  rw [← this]; ring

/-- Three consecutive occupied nodes are preserved under reflection
in this direction: if `ThreeRow (refl O)`, then `ThreeRow O`. -/
theorem three_refl {O : ZMod n → Prop} (h : ThreeRow (refl O)) : ThreeRow O := by
  obtain ⟨y, h1, h2, h3⟩ := h
  refine ⟨-y, ?_, h2, ?_⟩
  · simp only [refl] at h3; convert h3 using 1; ring
  · simp only [refl] at h1; convert h1 using 1; ring

/-- The two-node island condition is preserved under reflection:
if `AllTwoA O`, then `AllTwoA (refl O)`. -/
theorem allTwo_refl {O : ZMod n → Prop} (h : AllTwoA O) : AllTwoA (refl O) := by
  intro y hy
  simp only [refl] at hy ⊢
  rcases h (-y) hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · right; exact ⟨by convert h2 using 1; ring, by convert h1 using 1; ring⟩
  · left; exact ⟨by convert h2 using 1; ring, by convert h1 using 1; ring⟩

open Classical in
/-- The number of nodes of biggest holes. -/
noncomputable def bigCard (O : ZMod n → Prop) : ℕ := (Finset.univ.filter (fun y => bigR O y)).card

/-- `bigCard O` counts the nodes `y` with `bigR O y` (nodes of
biggest runs). It is at most `n`, the number of nodes of `ZMod n`:
no hypothesis on `O` is needed. -/
theorem bigCard_le (O : ZMod n → Prop) : bigCard O ≤ n := by
  classical
  unfold bigCard
  calc _ ≤ (Finset.univ : Finset (ZMod n)).card := Finset.card_filter_le _ _
    _ = n := ZMod.card n

/-- Monotonicity of `bigCard`: if every node of a biggest run for `O'` is a node of a biggest run for `O`, then `bigCard O' ≤ bigCard O`. -/
theorem bigCard_mono {O O' : ZMod n → Prop} (h : ∀ y, bigR O' y → bigR O y) :
    bigCard O' ≤ bigCard O := by
  classical
  unfold bigCard
  apply Finset.card_le_card
  intro y hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  exact h y hy

/-- Strict monotonicity of `bigCard`: if every node of a biggest run for `O'` is a node of a biggest run for `O`, and `y₀` is a node of a biggest run for `O` but not for `O'`, then `bigCard O' < bigCard O`. -/
theorem bigCard_lt {O O' : ZMod n → Prop} (h : ∀ y, bigR O' y → bigR O y) (y₀ : ZMod n)
    (h₀ : bigR O y₀) (h₀' : ¬ bigR O' y₀) : bigCard O' < bigCard O := by
  classical
  unfold bigCard
  apply Finset.card_lt_card
  have hsub : Finset.univ.filter (fun y => bigR O' y) ⊆ Finset.univ.filter (fun y => bigR O y) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact h y hy
  refine (Finset.ssubset_iff_of_subset hsub).2 ⟨y₀, ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h₀
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h₀'

/-- Reflection preserves the number of nodes of biggest runs: `bigCard (refl O) = bigCard O`. -/
theorem bigCard_refl (O : ZMod n → Prop) : bigCard (refl O) = bigCard O := by
  classical
  unfold bigCard
  apply Finset.card_bij (fun y _ => -y)
  · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact bigR_refl_iff.1 hy
  · intro a _ b _ h; exact neg_inj.1 h
  · intro y hy
    refine ⟨-y, ?_, neg_neg y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [bigR_refl_iff, neg_neg]; exact hy

/-! ### The step into a biggest hole -/

/-- A natural number strictly between `0` and `n` casts to a nonzero element of `ZMod n`. -/
theorem cne {d : ℕ} (h1 : 0 < d) (h2 : d < n) : ((d : ℕ) : ZMod n) ≠ 0 :=
  RingRRFull.natCast_ne_zero_of_lt h1 h2

/-- **Move `m1` in case (i-b), on occupancies, toward `+`**: the biggest size stays; for `M ≥ 2`
the nodes of biggest holes only lose; for `M = 1` three consecutive nodes are occupied after. -/
theorem into_occ (h4 : 4 ≤ n) {O O' : ZMod n → Prop} {x : ZMod n} (hx : O x) (hA : AllTwoA O)
    (hB : bigR O (x + 1)) (hU : ¬ UniqS O)
    (h1 : O' (x + 1)) (h2 : ∀ y, y ≠ x → y ≠ x + 1 → (O' y ↔ O y)) :
    maxRun O' = maxRun O ∧ (2 ≤ maxRun O → ∀ y, bigR O' y → bigR O y) ∧
      (maxRun O = 1 → ThreeRow O') := by
  set M := maxRun O with hMdef
  obtain ⟨hr, hend⟩ := big_right O hx hB
  have hM1 : 1 ≤ M := by obtain ⟨a, i, -, hi, -⟩ := hB; omega
  have c1 : ((1 : ℕ) : ZMod n) ≠ 0 := cne (by norm_num) (by omega)
  have c2 : ((2 : ℕ) : ZMod n) ≠ 0 := cne (by norm_num) (by omega)
  have c3 : ((3 : ℕ) : ZMod n) ≠ 0 := cne (by norm_num) (by omega)
  push_cast at c1 c2 c3
  have hxm : O (x - 1) := by
    rcases hA x hx with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd (by simpa using h) (hr 0 (by omega))
    · exact h
  have ne1 : x - 1 ≠ x := fun h => c1 (by linear_combination -h)
  have ne2 : x - 1 ≠ x + 1 := fun h => c2 (by linear_combination -h)
  have hxm' : O' (x - 1) := (h2 _ ne1 ne2).2 hxm
  -- a run through `x` has one node
  have short : ∀ a m, RunA O' a m → (∃ i, i < m ∧ a + (i : ZMod n) = x) → m ≤ 1 := by
    rintro a m hr' ⟨i, hi, hai⟩
    by_contra hm
    by_cases hi1 : i + 1 < m
    · apply hr' (i + 1) hi1
      rw [show a + ((i + 1 : ℕ) : ZMod n) = x + 1 by push_cast; linear_combination hai]; exact h1
    · apply hr' (i - 1) (by omega)
      rw [show a + ((i - 1 : ℕ) : ZMod n) = x - 1 by
        rw [Nat.cast_sub (by omega)]; push_cast; linear_combination hai]; exact hxm'
  have avoid : ∀ a m, RunA O' a m → (∀ i, i < m → a + (i : ZMod n) ≠ x) → RunA O a m := by
    intro a m hr' hav i hi ho
    by_cases he : a + (i : ZMod n) = x + 1
    · exact hr' i hi (by rw [he]; exact h1)
    · exact hr' i hi ((h2 _ (hav i hi) he).2 ho)
  have hle : maxRun O' ≤ M := by
    obtain ⟨a, ha⟩ := maxRun_spec O'
    by_cases hx' : ∃ i, i < maxRun O' ∧ a + (i : ZMod n) = x
    · have := short a _ ha hx'; omega
    · push Not at hx'
      exact le_maxRun O (avoid a _ ha hx') (maxRun_le O')
  have hge : M ≤ maxRun O' := by
    have hU' : ∃ b, RunA O b M ∧ b ≠ x + 1 := by
      by_contra hc
      push Not at hc
      exact hU ⟨x + 1, fun b hb => hc b hb⟩
    obtain ⟨b, hb, hbne⟩ := hU'
    have hbp : O (b - 1) := run_prev hx hb hM1
    refine le_maxRun O' (a := b) (fun i hi ho => ?_) (maxRun_le O)
    have hx1 : b + (i : ZMod n) ≠ x := fun he => hb i hi (by rw [he]; exact hx)
    have hx2 : b + (i : ZMod n) ≠ x + 1 := fun he =>
      hbne (run_same (l := M) (l' := M) (i' := 0) hbp (by simpa using hx) hb hr hi hM1 (by simpa using he))
    exact hb i hi ((h2 _ hx1 hx2).1 ho)
  have hEq : maxRun O' = M := le_antisymm hle hge
  refine ⟨hEq, fun h2M y hy => ?_, fun h1M => ?_⟩
  · obtain ⟨a, i, hr', hi, rfl⟩ := hy
    rw [hEq] at hr' hi
    have hav : ∀ i, i < M → a + (i : ZMod n) ≠ x := fun i hi he => by
      have := short a M hr' ⟨i, hi, he⟩; omega
    exact ⟨a, i, avoid a M hr' hav, hi, rfl⟩
  · -- `x + 1`, `x + 2`, `x + 3` are occupied after
    rw [← hMdef, h1M] at hend
    have hx2 : O (x + 2) := by convert hend using 1; push_cast; ring
    have hx3 : O (x + 3) := by
      rcases hA (x + 2) hx2 with ⟨h, -⟩ | ⟨-, h⟩
      · convert h using 1; ring
      · exact absurd (by convert h using 1; ring) (hr 0 (by omega))
    refine ⟨x + 2, ?_, ?_, ?_⟩
    · convert h1 using 1; ring
    · exact (h2 _ (fun h => c2 (by linear_combination h)) (fun h => c1 (by linear_combination h))).2 hx2
    · rw [show x + 2 + 1 = x + 3 by ring]
      exact (h2 _ (fun h => c3 (by linear_combination h)) (fun h => c2 (by linear_combination h))).2 hx3

/-- **The same toward `−`**, by reflection. -/
theorem into_occ_left (h4 : 4 ≤ n) {O O' : ZMod n → Prop} {x : ZMod n} (hx : O x)
    (hA : AllTwoA O) (hB : bigR O (x - 1)) (hU : ¬ UniqS O)
    (h1 : O' (x - 1)) (h2 : ∀ y, y ≠ x → y ≠ x - 1 → (O' y ↔ O y)) :
    maxRun O' = maxRun O ∧ (2 ≤ maxRun O → ∀ y, bigR O' y → bigR O y) ∧
      (maxRun O = 1 → ThreeRow O') := by
  have := into_occ h4 (O := refl O) (O' := refl O') (x := -x) (by simpa [refl] using hx)
    (allTwo_refl hA) (by rw [bigR_refl_iff]; convert hB using 1; ring)
    (fun h => hU (uniq_refl h)) (by simp only [refl]; convert h1 using 1; ring)
    (fun y hy1 hy2 => by
      simp only [refl]
      exact h2 _ (fun h => hy1 (by rw [← neg_neg y, h])) (fun h => hy2 (by rw [← neg_neg y, h]; ring)))
  rw [maxRun_refl, maxRun_refl] at this
  obtain ⟨e1, e2, e3⟩ := this
  refine ⟨e1, fun hM y hy => ?_, fun hM => three_refl (e3 hM)⟩
  have := e2 hM (-y) (by rw [bigR_refl_iff, neg_neg]; exact hy)
  rwa [bigR_refl_iff, neg_neg] at this

/-! ### A step that empties no node -/

/-- Runs decrease under pointwise more occupancy: if `O y` implies `O' y` for every `y`, then a run of `m` empty nodes for `O'` starting at `a` is also a run of `m` empty nodes for `O` starting at `a`. -/
theorem mono_run {O O' : ZMod n → Prop} (hmono : ∀ y, O y → O' y) {a : ZMod n} {m : ℕ}
    (h : RunA O' a m) : RunA O a m := fun i hi ho => h i hi (hmono _ ho)

/-- Nodes of biggest runs decrease under pointwise more occupancy with the same biggest size: if `O y` implies `O' y` for every `y` and `maxRun O' = maxRun O`, then `bigR O' y` implies `bigR O y`. -/
theorem mono_big {O O' : ZMod n → Prop} (hmono : ∀ y, O y → O' y) (hM : maxRun O' = maxRun O)
    {y : ZMod n} (h : bigR O' y) : bigR O y := by
  obtain ⟨a, i, hr, hi, rfl⟩ := h
  rw [hM] at hr hi
  exact ⟨a, i, mono_run hmono hr, hi, rfl⟩

/-- Uniqueness of the biggest run is preserved under pointwise more occupancy with the same biggest size: if `O y` implies `O' y` for every `y`, `maxRun O' = maxRun O`, and `UniqS O`, then `UniqS O'`. -/
theorem mono_uniq {O O' : ZMod n → Prop} (hmono : ∀ y, O y → O' y) (hM : maxRun O' = maxRun O)
    (h : UniqS O) : UniqS O' := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, fun b hb => ha b (by rw [← hM]; exact mono_run hmono hb)⟩

/-- Three consecutive occupied nodes persist under pointwise more occupancy: if `O y` implies `O' y` for every `y` and `ThreeRow O`, then `ThreeRow O'`. -/
theorem mono_three {O O' : ZMod n → Prop} (hmono : ∀ y, O y → O' y) (h : ThreeRow O) :
    ThreeRow O' := by
  obtain ⟨y, h1, h2, h3⟩ := h
  exact ⟨y, hmono _ h1, hmono _ h2, hmono _ h3⟩

/-- **A step that grows the biggest hole** (only `x` may empty) leaves one biggest hole. -/
theorem grow_uniq {O O' : ZMod n → Prop} {x z : ZMod n} (hz : O' z)
    (hmono : ∀ y, y ≠ x → O y → O' y) (hlt : maxRun O < maxRun O') : UniqS O' := by
  have hthrough : ∀ b, RunA O' b (maxRun O') → ∃ i, i < maxRun O' ∧ b + (i : ZMod n) = x := by
    intro b hb
    by_contra hc
    push Not at hc
    have : maxRun O' ≤ maxRun O := le_maxRun O (a := b) (fun i hi ho => hb i hi
      (hmono _ (hc i hi) ho)) (maxRun_le O')
    omega
  have h1 : 1 ≤ maxRun O' := by omega
  obtain ⟨a, ha⟩ := maxRun_spec O'
  refine ⟨a, fun b hb => ?_⟩
  obtain ⟨i, hi, hbi⟩ := hthrough b hb
  obtain ⟨i', hi', hai⟩ := hthrough a ha
  exact run_same (run_prev hz hb h1) (run_prev hz ha h1) hb ha hi hi' (by rw [hbi, hai])

end occ

/-! ## 8. Landing: a step of task T1 keeps two holes -/

section land

open RingRRCyc RingRRAssemble RingRRCheck RingRRRule

variable {n : ℕ} [NeZero n]

/-- The first node of a hole. -/
def Start (O : ZMod n → Prop) (y : ZMod n) : Prop := ¬ O y ∧ O (y - 1)

/-- Two holes. -/
def TwoStarts (O : ZMod n → Prop) : Prop := ∃ u v, u ≠ v ∧ Start O u ∧ Start O v

/-- The first node `y` of a hole of length `l` for `O` is a start: `y` itself is empty and `y - 1` is occupied. -/
theorem start_of_hole {O : ZMod n → Prop} {y : ZMod n} {l : ℕ} (h : HoleA O y l) : Start O y :=
  ⟨by have := h.2.2.2.2 0 (by have := h.1; omega); simpa using this, h.2.2.1⟩

/-- Given an occupied node `z` and a start `y` (empty, with `y - 1` occupied), there is a hole of some length `l` starting at `y`. -/
theorem hole_at_start {O : ZMod n → Prop} {z y : ZMod n} (hz : O z) (h : Start O y) :
    ∃ l, HoleA O y l := by
  obtain ⟨x, len, hh, m, hm, hxy⟩ := RingRRShape.empty_in_hole O z hz y h.1
  by_cases hm0 : m = 0
  · subst hm0; simp at hxy; subst hxy; exact ⟨len, hh⟩
  · exfalso
    apply hh.2.2.2.2 (m - 1) (by omega)
    rw [show x + ((m - 1 : ℕ) : ZMod n) = y - 1 by
      rw [Nat.cast_sub (by omega)]; push_cast; linear_combination hxy]
    exact h.2

/-- In task T1, given an occupied node `z`, there are two distinct starts, i.e. `TwoStarts O`. -/
theorem two_starts_T1 {O : ZMod n → Prop} {z : ZMod n} (hz : O z) (hT1 : InT1 O) :
    TwoStarts O := by
  obtain ⟨-, -, -, -, -, n5, n6, n7⟩ := hT1
  have : ∃ x l, HoleA O x l := by
    by_contra hc; push Not at hc; exact n6 hc
  obtain ⟨u, lu, hu⟩ := this
  by_contra hc
  have hall : ∀ y l, HoleA O y l → y = u := by
    intro y l hy
    by_contra hne
    exact hc ⟨y, u, hne, start_of_hole hy, start_of_hole hu⟩
  by_cases h5 : 5 ≤ lu
  · exact n5 ⟨u, lu, hu, h5, hall⟩
  · exact n7 ⟨u, lu, hu, by omega, hall⟩

/-- Exactly two holes. -/
theorem exact_two {O : ZMod n → Prop} {u v : ZMod n} (huv : u ≠ v) {lu lv : ℕ}
    (hlu : HoleA O u lu) (hlv : HoleA O v lv) (hall : ∀ y, Start O y → y = u ∨ y = v) :
    TwoHolesA O (fun a b => a = lu ∧ b = lv) :=
  ⟨u, lu, v, lv, hlu, hlv, huv, ⟨rfl, rfl⟩, fun y l hy => hall y (start_of_hole hy)⟩

/-- In task T1 outside case (ii), a hole of one node and a biggest hole are not the only holes. -/
theorem third_start {O : ZMod n → Prop} (hT1 : InT1 O) (hTO : ¬ TwoOnesA O) {u v : ZMod n}
    (huv : u ≠ v) (hlu : HoleA O u 1) {lv : ℕ} (hlv : HoleA O v lv)
    (hle : lv = 1 ∨ 2 ≤ lv) : ∃ y, Start O y ∧ y ≠ u ∧ y ≠ v := by
  by_contra hc
  push Not at hc
  have hall : ∀ y, Start O y → y = u ∨ y = v := fun y hy => by
    by_cases h : y = u
    · exact Or.inl h
    · exact Or.inr (hc y hy h)
  obtain ⟨x₁, l₁, x₂, l₂, h₁, h₂, hne, ⟨rfl, rfl⟩, hu⟩ := exact_two huv hlu hlv hall
  rcases hle with rfl | h2
  · exact hTO ⟨x₁, 1, x₂, 1, h₁, h₂, hne, ⟨rfl, rfl⟩, hu⟩
  · exact hT1.2.2.2.2.1 ⟨x₁, 1, x₂, _, h₁, h₂, hne, ⟨rfl, h2⟩, hu⟩

/-- **(Flee) toward `−`**: two holes remain. -/
theorem land_flee (h5 : 5 ≤ n) {O O' : ZMod n → Prop} {x : ZMod n} (hT1 : InT1 O)
    (hTO : ¬ TwoOnesA O) (hx : O x) (hB : bigR O (x + 1))
    (h1 : O' (x - 1)) (h2 : ∀ y, y ≠ x → y ≠ x - 1 → (O' y ↔ O y)) : TwoStarts O' := by
  have c1 : ((1 : ℕ) : ZMod n) ≠ 0 := cne (by norm_num) (by omega)
  have c2 : ((2 : ℕ) : ZMod n) ≠ 0 := cne (by norm_num) (by omega)
  push_cast at c1 c2
  obtain ⟨hr, hend⟩ := big_right O hx hB
  have hM1 : 1 ≤ maxRun O := by obtain ⟨a, i, -, hi, -⟩ := hB; omega
  have hH : HoleA O (x + 1) (maxRun O) := hole_of_run hx hr hM1
  -- a start away from `x ± 1`
  have far : ∃ y, Start O y ∧ y ≠ x + 1 ∧ y ≠ x - 1 := by
    obtain ⟨u, v, huv, hu, hv⟩ := two_starts_T1 hx hT1
    by_cases hxm : Start O (x - 1)
    · obtain ⟨l, hl⟩ := hole_at_start hx hxm
      have hl1 : l = 1 := by
        by_contra hne
        exact hl.2.2.2.2 1 (by have := hl.1; omega) (by simpa using hx)
      subst hl1
      exact third_start hT1 hTO (fun h => c2 (by linear_combination -h)) hl hH
        (by omega) |>.imp fun y ⟨a, b, c⟩ => ⟨a, c, b⟩
    · by_cases hu1 : u = x + 1
      · refine ⟨v, hv, fun h => huv (hu1.trans h.symm), fun h => hxm (h ▸ hv)⟩
      · exact ⟨u, hu, hu1, fun h => hxm (h ▸ hu)⟩
  obtain ⟨y, hy, hy1, hy2⟩ := far
  have hyx : y ≠ x := fun h => hy.1 (h ▸ hx)
  have hy' : Start O' y := by
    refine ⟨fun ho => hy.1 ((h2 y hyx hy2).1 ho), (h2 _ ?_ ?_).2 hy.2⟩
    · intro h; exact hy1 (by linear_combination h)
    · intro h; exact hyx (by linear_combination h)
  by_cases hox : O' x
  · refine ⟨x + 1, y, fun h => hy1 h.symm, ⟨fun ho => ?_, by simpa using hox⟩, hy'⟩
    exact hr 0 (by omega) (by simpa using (h2 _ (fun h => c1 (by linear_combination h))
      (fun h => c2 (by linear_combination h))).1 ho)
  · exact ⟨x, y, hyx.symm, ⟨hox, h1⟩, hy'⟩

/-- **(Into) toward `+`**: two holes remain. -/
theorem land_into (h5 : 5 ≤ n) {O O' : ZMod n → Prop} {x : ZMod n} (hT1 : InT1 O)
    (hTO : ¬ TwoOnesA O) (hx : O x) (hA : AllTwoA O) (hU : ¬ UniqS O) (hB : bigR O (x + 1))
    (h1 : O' (x + 1)) (h2 : ∀ y, y ≠ x → y ≠ x + 1 → (O' y ↔ O y)) : TwoStarts O' := by
  have c1 : ((1 : ℕ) : ZMod n) ≠ 0 := cne (by norm_num) (by omega)
  have c2 : ((2 : ℕ) : ZMod n) ≠ 0 := cne (by norm_num) (by omega)
  push_cast at c1 c2
  obtain ⟨hr, hend⟩ := big_right O hx hB
  have hM1 : 1 ≤ maxRun O := by obtain ⟨a, i, -, hi, -⟩ := hB; omega
  have hH : HoleA O (x + 1) (maxRun O) := hole_of_run hx hr hM1
  have hxm : O (x - 1) := by
    rcases hA x hx with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd (by simpa using h) (hr 0 (by omega))
    · exact h
  -- a start of `O` that stays a start
  have keep : ∀ y, Start O y → y ≠ x + 1 → Start O' y := by
    intro y hy hy1
    have hyx : y ≠ x := fun h => hy.1 (h ▸ hx)
    refine ⟨fun ho => hy.1 ((h2 y hyx hy1).1 ho), (h2 _ ?_ ?_).2 hy.2⟩
    · intro h; exact hy1 (by linear_combination h)
    · intro h
      exact hr 0 (by omega) (by have := hy.2; rw [h] at this; simpa using this)
  by_cases hM2 : 2 ≤ maxRun O
  · -- the entered hole keeps its other nodes
    have hs : Start O' (x + 2) := by
      refine ⟨fun ho => hr 1 hM2 ?_, by convert h1 using 1; ring⟩
      have := (h2 (x + 2) (fun h => c2 (by linear_combination h))
        (fun h => c1 (by linear_combination h))).1 ho
      convert this using 1; push_cast; ring
    have hU' : ∃ b, RunA O b (maxRun O) ∧ b ≠ x + 1 := by
      by_contra hc
      push Not at hc
      exact hU ⟨x + 1, fun b hb => hc b hb⟩
    obtain ⟨b, hb, hbne⟩ := hU'
    have hbs : Start O b := ⟨by simpa using hb 0 hM1, run_prev hx hb hM1⟩
    refine ⟨x + 2, b, fun h => ?_, hs, keep b hbs hbne⟩
    exact hr 0 hM1 (by rw [show x + 1 + ((0 : ℕ) : ZMod n) = b - 1 by
      rw [← h]; push_cast; ring]; exact hbs.2)
  · have hM : maxRun O = 1 := by omega
    rw [hM] at hH
    obtain ⟨u, v, huv, hu, hv⟩ := two_starts_T1 hx hT1
    -- a start other than `x + 1`
    have other : ∃ y, Start O y ∧ y ≠ x + 1 := by
      by_cases h : u = x + 1
      · exact ⟨v, hv, fun h' => huv (h.trans h'.symm)⟩
      · exact ⟨u, hu, h⟩
    obtain ⟨y, hy, hy1⟩ := other
    by_cases hox : O' x
    · obtain ⟨l, hl⟩ := hole_at_start hx hy
      have hll : l = 1 := by
        have := hole_le_max hl; have := hl.1; omega
      subst hll
      obtain ⟨y', hy', h1', h2'⟩ := third_start hT1 hTO (Ne.symm hy1) hH hl (Or.inl rfl)
      exact ⟨y', y, h2', keep y' hy' h1', keep y hy hy1⟩
    · refine ⟨x, y, fun h => hy.1 (h ▸ hx), ⟨hox, (h2 _ ?_ ?_).2 hxm⟩, keep y hy hy1⟩
      · intro h; exact c1 (by linear_combination -h)
      · intro h; exact c2 (by linear_combination -h)

/-- Reflection in the `sign` form: `refl O z` is `O (0 + sign false * z)`, i.e. `O (-z)` since `sign false = -1`. -/
theorem refl_eq (O : ZMod n → Prop) : refl O = fun z => O (0 + sign false * z) := by
  funext z; simp [refl, sign]

theorem inT1_refl {O : ZMod n → Prop} (h : InT1 O) : InT1 (refl O) := by
  rw [refl_eq]
  unfold InT1 at h ⊢
  rw [o1_iff, o2_iff, o3_iff, p_iff, twoHoles_iff, oneHole_iff, noHole_iff, oneHole_iff]
  exact h

theorem twoOnes_refl {O : ZMod n → Prop} (h : ¬ TwoOnesA O) : ¬ TwoOnesA (refl O) := by
  rw [refl_eq]
  unfold TwoOnesA at h ⊢
  rw [twoHoles_iff]
  exact h

/-- The last node of a hole is the last node of a hole with a start. -/
theorem end_hole {O : ZMod n → Prop} {z e : ZMod n} (hz : O z) (he : ¬ O e) (he1 : O (e + 1)) :
    ∃ x len, HoleA O x len ∧ x + ((len - 1 : ℕ) : ZMod n) = e := by
  obtain ⟨x, len, hh, m, hm, hxm⟩ := RingRRShape.empty_in_hole O z hz e he
  refine ⟨x, len, hh, ?_⟩
  have : m = len - 1 := by
    by_contra hc
    apply hh.2.2.2.2 (m + 1) (by omega)
    rw [show x + ((m + 1 : ℕ) : ZMod n) = e + 1 by push_cast; linear_combination hxm]
    exact he1
  rw [← this, hxm]

theorem twoStarts_refl {O : ZMod n → Prop} {z : ZMod n} (hz : O z) (h : TwoStarts (refl O)) :
    TwoStarts O := by
  obtain ⟨u, v, huv, hu, hv⟩ := h
  simp only [Start, refl] at hu hv
  obtain ⟨x₁, l₁, h₁, e₁⟩ := end_hole hz hu.1 (by convert hu.2 using 1; ring)
  obtain ⟨x₂, l₂, h₂, e₂⟩ := end_hole hz hv.1 (by convert hv.2 using 1; ring)
  refine ⟨x₁, x₂, fun he => huv ?_, start_of_hole h₁, start_of_hole h₂⟩
  subst he
  have := holeA_len_unique h₁ h₂
  subst this
  have : -u = -v := e₁.symm.trans e₂
  exact neg_inj.1 this

/-- **(Flee) toward `+`**, by reflection. -/
theorem land_flee_right (h5 : 5 ≤ n) {O O' : ZMod n → Prop} {x : ZMod n} (hT1 : InT1 O)
    (hTO : ¬ TwoOnesA O) (hx : O x) (hB : bigR O (x - 1))
    (h1 : O' (x + 1)) (h2 : ∀ y, y ≠ x → y ≠ x + 1 → (O' y ↔ O y)) : TwoStarts O' := by
  apply twoStarts_refl h1
  apply land_flee h5 (O := refl O) (x := -x) (inT1_refl hT1) (twoOnes_refl hTO)
    (by simpa [refl] using hx) (by rw [bigR_refl_iff]; convert hB using 1; ring)
    (by simp only [refl]; convert h1 using 1; ring)
  intro y hy1 hy2
  simp only [refl]
  exact h2 _ (fun h => hy1 (by rw [← neg_neg y, h])) (fun h => hy2 (by rw [← neg_neg y, h]; ring))

/-- **(Into) toward `−`**, by reflection. -/
theorem land_into_left (h5 : 5 ≤ n) {O O' : ZMod n → Prop} {x : ZMod n} (hT1 : InT1 O)
    (hTO : ¬ TwoOnesA O) (hx : O x) (hA : AllTwoA O) (hU : ¬ UniqS O) (hB : bigR O (x - 1))
    (h1 : O' (x - 1)) (h2 : ∀ y, y ≠ x → y ≠ x - 1 → (O' y ↔ O y)) : TwoStarts O' := by
  apply twoStarts_refl h1
  apply land_into h5 (O := refl O) (x := -x) (inT1_refl hT1) (twoOnes_refl hTO)
    (by simpa [refl] using hx) (allTwo_refl hA) (fun h => hU (uniq_refl h))
    (by rw [bigR_refl_iff]; convert hB using 1; ring)
    (by simp only [refl]; convert h1 using 1; ring)
  intro y hy1 hy2
  simp only [refl]
  exact h2 _ (fun h => hy1 (by rw [← neg_neg y, h])) (fun h => hy2 (by rw [← neg_neg y, h]; ring))

/-- **Two holes and not task T1: the shape of task T4 or T5.** -/
theorem inv_of_land (h5 : 5 ≤ n) {k : ℕ} (hk : 0 < k) (c : Fin k → ZMod n)
    (h2 : TwoStarts (OccC c)) (hn : ¬ InT1 (OccC c)) : ∃ g a b, RingRRContract.Inv c g a b := by
  obtain ⟨u, v, huv, hu, hv⟩ := h2
  have hz : OccC c (u - 1) := hu.2
  have hO1 : ¬ O1A (OccC c) := by
    rintro ⟨x, hx⟩
    exact huv (by linear_combination ((hx _).1 hu.2) - ((hx _).1 hv.2))
  have st : ∀ x : ZMod n, (∀ y, OccC c y ↔ (y = x ∨ y = x + 1)) → ∀ w, Start (OccC c) w →
      w = x + 2 := by
    intro x hx w hw
    rcases (hx _).1 hw.2 with h | h
    · exact absurd ((hx w).2 (Or.inr (by linear_combination h))) hw.1
    · linear_combination h
  have hO2 : ¬ O2A (OccC c) := by
    rintro ⟨x, hx⟩; exact huv ((st x hx u hu).trans (st x hx v hv).symm)
  have st3 : ∀ x : ZMod n, (∀ y, OccC c y ↔ (y = x - 1 ∨ y = x ∨ y = x + 1)) →
      ∀ w, Start (OccC c) w → w = x + 2 := by
    intro x hx w hw
    rcases (hx _).1 hw.2 with h | h | h
    · exact absurd ((hx w).2 (Or.inr (Or.inl (by linear_combination h)))) hw.1
    · exact absurd ((hx w).2 (Or.inr (Or.inr (by linear_combination h)))) hw.1
    · linear_combination h
  have hO3 : ¬ O3A (OccC c) := by
    rintro ⟨x, hx⟩; exact huv ((st3 x hx u hu).trans (st3 x hx v hv).symm)
  obtain ⟨lu, hlu⟩ := hole_at_start hz hu
  obtain ⟨lv, hlv⟩ := hole_at_start hz hv
  have hNo : ¬ NoHoleA (OccC c) := fun h => h u lu hlu
  have hOne : ∀ P, ¬ OneHoleA (OccC c) P := by
    rintro P ⟨x, len, -, -, hall⟩
    exact huv ((hall u lu hlu).trans (hall v lv hlv).symm)
  unfold InT1 at hn
  by_cases hP : PA (OccC c)
  · obtain ⟨g, hg⟩ := RingRRShape.inv_of_P h5 c hP
    exact ⟨g, 1, 1, hg⟩
  · have hT : TwoHolesA (OccC c) (fun l₁ l₂ => l₁ = 1 ∧ 2 ≤ l₂) := by
      by_contra hT
      exact hn ⟨hO1, hO2, hO3, hP, hT, hOne _, hNo, hOne _⟩
    exact RingRRShape.inv_of_twoHoles c hk hT

end land

/-! ## 9. Executions in task T1 -/

section potential

variable {n : ℕ} [NeZero n]

open Classical in
/-- The potential of a configuration before its first growth. -/
noncomputable def Psi (O : ZMod n → Prop) : ℕ := bigCard O + if ThreeRow O then 0 else n + 1

open Classical in
/-- **The potential of task T1**: it never grows, and drops within two epochs. -/
noncomputable def Phi (O : ZMod n → Prop) : ℕ := (n - maxRun O) + if UniqS O then 0 else Psi O

theorem Phi_le (O : ZMod n → Prop) : Phi O ≤ 3 * n + 1 := by
  have := bigCard_le O
  unfold Phi Psi
  split_ifs <;> omega

/-- A node of a biggest hole after an occupied node starts a run of the biggest size. -/
theorem run_of_big_start {O : ZMod n → Prop} {y : ZMod n} (hb : bigR O y) (hp : O (y - 1)) :
    RunA O y (maxRun O) := by
  obtain ⟨a, i, hr, hi, hai⟩ := hb
  by_cases hi0 : i = 0
  · subst hi0; simp at hai; rw [← hai]; exact hr
  · exfalso
    apply hr (i - 1) (by omega)
    rw [show a + ((i - 1 : ℕ) : ZMod n) = y - 1 by
      rw [Nat.cast_sub (by omega)]; push_cast; linear_combination hai]
    exact hp

end potential

section execT1

open RingRRCyc RingRRAssemble RingRRCheck RingRRRule

variable {axes : GatherAxes} {w : RingInstance} {alg : RingProgram} (e : Execution axes w alg)
  [NeZero w.n] (halg : alg.move = grMove) (hm : axes.multiplicity = .none) (h6 : 6 ≤ w.n)

/-- Task T1 outside case (ii). -/
def InT1s (s : ℕ) : Prop := InT1 (occS e s) ∧ ¬ TwoOnesA (occS e s)

/-- Case (i) with several biggest holes. -/
def CaseB (s : ℕ) : Prop := AllTwoA (occS e s) ∧ ¬ UniqS (occS e s)

/-- **(Into)** at round `s`. -/
def Into (s : ℕ) : Prop :=
  ∀ j, e.active s = {j} →
    (¬ bigS e s (e.pos s j + 1) ∧ ¬ bigS e s (e.pos s j - 1) → e.pos (s + 1) j = e.pos s j) ∧
    (bigS e s (e.pos s j + 1) → e.pos (s + 1) j = e.pos s j + 1) ∧
    (bigS e s (e.pos s j - 1) → e.pos (s + 1) j = e.pos s j - 1)

omit [NeZero w.n] in
theorem occ_of_T1 {n : ℕ} {O : ZMod n → Prop} (h : InT1 O) : ∃ z, O z := by
  obtain ⟨-, -, -, -, -, -, n6, -⟩ := h
  by_contra hc
  push Not at hc
  exact n6 (fun x len hh => hc _ hh.2.2.1)

omit [NeZero w.n] in
theorem m1_of_T1 {n : ℕ} [NeZero n] {O : ZMod n → Prop} (h : InT1 O) : 1 ≤ maxRun O := by
  obtain ⟨-, -, -, -, -, -, n6, -⟩ := h
  by_contra hc
  apply n6
  intro x len hh
  have := hole_le_max hh; have := hh.1; omega

theorem two_of_T1 (s : ℕ) (h : InT1 (occS e s)) : Two e s := by
  obtain ⟨z, hz⟩ := occ_of_T1 h
  by_contra hc
  apply h.1
  refine ⟨z, fun y => ⟨fun hy => ?_, fun h => h ▸ hz⟩⟩
  by_contra hne
  exact hc ⟨y, z, hne, hy, hz⟩

include halg hm in
theorem step_pos {s : ℕ} {j : Fin alg.robots} (hj : e.active s = {j}) :
    e.pos (s + 1) j = e.pos s j + sign (e.orient s j) *
      (grMove w.n (view .none (e.pos s) (e.pos s j) (e.orient s j))).delta := by
  have := e.step_active s j (by rw [hj]; rfl)
  unfold dest at this; rw [hm, halg] at this; exact this

include halg hm in
theorem flee_of (s : ℕ) (hT : InT1s e s) (hnB : ¬ CaseB e s) : Flee e s := by
  intro j hj
  rw [step_pos e halg hm hj]
  obtain ⟨z, hz⟩ := occ_of_T1 hT.1
  have hcase : (¬ AllTwoA (occS e s) ∧ ¬ TwoOnesA (occS e s)) ∨
      (AllTwoA (occS e s) ∧ UniqueBigA (occS e s)) := by
    by_cases hA : AllTwoA (occS e s)
    · right
      refine ⟨hA, (uniq_iff hz (m1_of_T1 hT.1)).2 ?_⟩
      by_contra hU; exact hnB ⟨hA, hU⟩
    · left; exact ⟨hA, hT.2⟩
  exact rule_flee (e.pos s) hT.1 hcase (e.pos s j) ⟨j, rfl⟩ (e.orient s j)

include halg hm in
theorem into_of (s : ℕ) (hT : InT1s e s) (hB : CaseB e s) : Into e s := by
  intro j hj
  rw [step_pos e halg hm hj]
  obtain ⟨z, hz⟩ := occ_of_T1 hT.1
  exact rule_into (e.pos s) hT.1 hB.1
    (fun h => hB.2 ((uniq_iff hz (m1_of_T1 hT.1)).1 h)) (e.pos s j) ⟨j, rfl⟩ (e.orient s j)

omit [NeZero w.n] in
theorem step_occ {s : ℕ} {j : Fin alg.robots} (hj : e.active s = {j}) (y : ZMod w.n)
    (h1 : y ≠ e.pos s j) (h2 : y ≠ e.pos (s + 1) j) : occS e (s + 1) y ↔ occS e s y := by
  rw [occ_next e hj]
  constructor
  · rintro (h | ⟨i, -, hi⟩)
    · exact absurd h h2
    · exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    right; exact ⟨i, fun hij => h1 (by rw [← hi, hij]), hi⟩

omit [NeZero w.n] in
theorem step_same {s : ℕ} {j : Fin alg.robots} (hj : e.active s = {j})
    (hp : e.pos (s + 1) j = e.pos s j) : occS e (s + 1) = occS e s := by
  funext y
  apply propext
  by_cases hy : y = e.pos s j
  · subst hy; exact ⟨fun _ => ⟨j, rfl⟩, fun _ => ⟨j, hp⟩⟩
  · exact step_occ e hj y hy (by rw [hp]; exact hy)

include halg hm h6 in
/-- **Landing** (`proof/gatherring-lemma-v1.md` §L1): a step of task T1 outside case (ii) keeps
two holes. -/
theorem land_step (s : ℕ) {j : Fin alg.robots} (hj : e.active s = {j}) (hT : InT1s e s) :
    TwoStarts (occS e (s + 1)) := by
  have hx : occS e s (e.pos s j) := ⟨j, rfl⟩
  have hnew : occS e (s + 1) (e.pos (s + 1) j) := ⟨j, rfl⟩
  have h5 : 5 ≤ w.n := by omega
  have same : e.pos (s + 1) j = e.pos s j → TwoStarts (occS e (s + 1)) := fun hp => by
    rw [step_same e hj hp]; exact two_starts_T1 hx hT.1
  by_cases hB : CaseB e s
  · obtain ⟨i1, i2, i3⟩ := into_of e halg hm s hT hB j hj
    by_cases hR : bigS e s (e.pos s j + 1)
    · have hp := i2 hR
      exact land_into h5 hT.1 hT.2 hx hB.1 hB.2 hR (by rw [← hp]; exact hnew)
        (fun y h1 h2 => step_occ e hj y h1 (by rw [hp]; exact h2))
    · by_cases hL : bigS e s (e.pos s j - 1)
      · have hp := i3 hL
        exact land_into_left h5 hT.1 hT.2 hx hB.1 hB.2 hL (by rw [← hp]; exact hnew)
          (fun y h1 h2 => step_occ e hj y h1 (by rw [hp]; exact h2))
      · exact same (i1 ⟨hR, hL⟩)
  · obtain ⟨f1, f2⟩ := flee_of e halg hm s hT hB j hj
    by_cases hb : bigS e s (e.pos s j + 1) ∨ bigS e s (e.pos s j - 1)
    · rcases f2 hb with ⟨hR, hp⟩ | ⟨hL, hp⟩
      · exact land_flee h5 hT.1 hT.2 hx hR (by rw [← hp]; exact hnew)
          (fun y h1 h2 => step_occ e hj y h1 (by rw [hp]; exact h2))
      · exact land_flee_right h5 hT.1 hT.2 hx hL (by rw [← hp]; exact hnew)
          (fun y h1 h2 => step_occ e hj y h1 (by rw [hp]; exact h2))
    · push Not at hb
      exact same (f1 hb)

include halg hm h6 in
/-- **The exit of task T1, one step at a time**: T1 again, or the shape of T4/T5, or two holes of
one node. -/
theorem exit_step (s : ℕ) (hk : 0 < alg.robots) {j : Fin alg.robots} (hj : e.active s = {j})
    (hT : InT1s e s) : InT1s e (s + 1) ∨ (∃ g a b, RingRRContract.Inv (e.pos (s + 1)) g a b) ∨
      TwoOnesA (OccC (e.pos (s + 1))) := by
  by_cases h1 : InT1 (occS e (s + 1))
  · by_cases h2 : TwoOnesA (occS e (s + 1))
    · exact Or.inr (Or.inr h2)
    · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr (Or.inl (inv_of_land (by omega) hk (e.pos (s + 1))
      (land_step e halg hm h6 s hj hT) h1))

include halg hm h6 in
/-- **One step of task T1 and the potential**: it does not grow; it drops when the biggest hole
grows, and when a robot steps into a biggest hole in case (i-b). -/
theorem phi_step (s : ℕ) {j : Fin alg.robots} (hj : e.active s = {j}) (hT : InT1s e s) :
    Phi (occS e (s + 1)) ≤ Phi (occS e s) ∧
      (MS e s < MS e (s + 1) → Phi (occS e (s + 1)) < Phi (occS e s)) ∧
      (CaseB e s → e.pos (s + 1) j ≠ e.pos s j → Phi (occS e (s + 1)) < Phi (occS e s)) := by
  set O := occS e s with hOdef
  set O' := occS e (s + 1) with hO'def
  have hx : O (e.pos s j) := ⟨j, rfl⟩
  have hnew : O' (e.pos (s + 1) j) := ⟨j, rfl⟩
  have hM1 : 1 ≤ maxRun O := m1_of_T1 hT.1
  have hMn : maxRun O' ≤ w.n := maxRun_le O'
  have hMn0 : maxRun O ≤ w.n := maxRun_le O
  have hMe : MS e s = maxRun O := rfl
  have hMe' : MS e (s + 1) = maxRun O' := rfl
  have hcard := bigCard_le O
  have hcard' := bigCard_le O'
  by_cases hB : CaseB e s
  · obtain ⟨i1, i2, i3⟩ := into_of e halg hm s hT hB j hj
    have hthree : ¬ ThreeRow O := fun h => three_not_allTwo h hB.1
    -- a move into a biggest hole drops the potential
    have strict : e.pos (s + 1) j ≠ e.pos s j → maxRun O' = maxRun O ∧ Phi O' < Phi O := by
      intro hmv
      have key : maxRun O' = maxRun O ∧ (2 ≤ maxRun O → bigCard O' < bigCard O) ∧
          (maxRun O = 1 → ThreeRow O') := by
        by_cases hR : bigS e s (e.pos s j + 1)
        · have hp := i2 hR
          obtain ⟨a1, a2, a3⟩ := into_occ (by omega) hx hB.1 hR hB.2 (O' := O')
            (by rw [← hp]; exact hnew) (fun y h1 h2 => step_occ e hj y h1 (by rw [hp]; exact h2))
          exact ⟨a1, fun h => bigCard_lt (a2 h) _ hR (fun hb => bigR_empty hb (by rw [← hp]; exact hnew)), a3⟩
        · by_cases hL : bigS e s (e.pos s j - 1)
          · have hp := i3 hL
            obtain ⟨a1, a2, a3⟩ := into_occ_left (by omega) hx hB.1 hL hB.2 (O' := O')
              (by rw [← hp]; exact hnew)
              (fun y h1 h2 => step_occ e hj y h1 (by rw [hp]; exact h2))
            exact ⟨a1, fun h => bigCard_lt (a2 h) _ hL (fun hb => bigR_empty hb (by rw [← hp]; exact hnew)), a3⟩
          · exact absurd (i1 ⟨hR, hL⟩) hmv
      obtain ⟨k1, k2, k3⟩ := key
      refine ⟨k1, ?_⟩
      unfold Phi Psi
      rw [k1, if_neg hB.2, if_neg hthree]
      by_cases hM2 : 2 ≤ maxRun O
      · have := k2 hM2
        split_ifs <;> omega
      · have h3 := k3 (by omega)
        split_ifs <;> omega
    by_cases hmv : e.pos (s + 1) j = e.pos s j
    · have heq : O' = O := step_same e hj hmv
      refine ⟨by rw [heq], fun h => ?_, fun _ h => absurd hmv h⟩
      rw [hMe, hMe', heq] at h; omega
    · obtain ⟨k1, k2⟩ := strict hmv
      exact ⟨k2.le, fun h => by rw [hMe, hMe', k1] at h; omega, fun _ _ => k2⟩
  · have hF := flee_of e halg hm s hT hB
    have hTw := two_of_T1 e s hT.1
    obtain ⟨g1, g2⟩ := F1 e hTw hF hj
    rw [hMe, hMe'] at g1 g2
    have hmono' : ∀ y, y ≠ e.pos s j → O y → O' y := by
      intro y hy ho
      by_cases hy2 : y = e.pos (s + 1) j
      · rw [hy2]; exact hnew
      · exact (step_occ e hj y hy hy2).2 ho
    by_cases hlt : maxRun O < maxRun O'
    · have hU := grow_uniq hnew hmono' hlt
      have : Phi O' < Phi O := by
        unfold Phi
        rw [if_pos hU]
        split_ifs <;> omega
      exact ⟨this.le, fun _ => this, fun h => absurd h hB⟩
    · have heqM : maxRun O' = maxRun O := by omega
      have hmono : ∀ y, O y → O' y := by
        intro y ho
        by_cases hy : y = e.pos s j
        · by_contra hno
          have := g2 (by rw [← hy]; exact hno)
          omega
        · exact hmono' y hy ho
      have hle : Phi O' ≤ Phi O := by
        have hc := bigCard_mono (fun y hy => mono_big hmono heqM hy)
        unfold Phi Psi
        rw [heqM]
        by_cases hU : UniqS O
        · rw [if_pos hU, if_pos (mono_uniq hmono heqM hU)]
        · rw [if_neg hU]
          by_cases h3 : ThreeRow O
          · rw [if_pos h3, if_pos (mono_three hmono h3)]
            split_ifs <;> omega
          · rw [if_neg h3]
            split_ifs <;> omega
      exact ⟨hle, fun h => by rw [hMe, hMe'] at h; omega, fun h => absurd h hB⟩

end execT1

/-! ## 10. Two epochs drop the potential; the exit bound of task T1 -/

section windows

open RingRRCyc RingRRAssemble RingRRCheck RingRRRule

variable {axes : GatherAxes} {w : RingInstance} {alg : RingProgram} (e : Execution axes w alg)
  [NeZero w.n] (halg : alg.move = grMove) (hm : axes.multiplicity = .none) (h6 : 6 ≤ w.n)
  (π : Equiv.Perm (Fin alg.robots))
  (hπ : ∀ t j, t % alg.robots = j.val → e.active t = {π j}) (hk : 0 < alg.robots)

include halg hm h6 hπ hk in
/-- **Theorem A, corollary** ([proof/gatherring-lemma-v1.md] §S3): an epoch of task T1 that never
meets case (i-b) grows the biggest hole. -/
theorem grow_window (s : ℕ) (hT : ∀ u, s ≤ u → u ≤ s + alg.robots → InT1s e u)
    (hnB : ∀ u, s ≤ u → u < s + alg.robots → ¬ CaseB e u) : MS e s < MS e (s + alg.robots) := by
  have hW : ∀ u, s ≤ u → u < s + alg.robots → Two e u ∧ Flee e u := fun u h1 h2 =>
    ⟨two_of_T1 e u (hT u h1 h2.le).1, flee_of e halg hm u (hT u h1 h2.le) (hnB u h1 h2)⟩
  have hle := M_mono e π hπ hk s hW s le_rfl (s + alg.robots) (by omega) le_rfl
  by_contra hc
  have hc' : MS e (s + alg.robots) = MS e s := by omega
  have hTs := hT s le_rfl (by omega)
  obtain ⟨hA, hE⟩ := thmA e π hπ hk s hW hc' (m1_of_T1 hTs.1) s le_rfl (by omega)
  apply hnB s le_rfl (by omega)
  refine ⟨hA, ?_⟩
  obtain ⟨z, hz⟩ := occ_of_T1 hTs.1
  obtain ⟨u, v, huv, hu, hv⟩ := two_starts_T1 hz hTs.1
  rintro ⟨a, ha⟩
  apply huv
  rw [ha u (run_of_big_start (hE u hu.1) hu.2), ha v (run_of_big_start (hE v hv.1) hv.2)]

include halg hm h6 hπ hk in
/-- **Proposition C** ([proof/gatherring-lemma-v1.md] §S6): from case (i-b), within one epoch a
robot steps into a biggest hole. -/
theorem into_window (s₁ : ℕ) (hT : ∀ u, s₁ ≤ u → u ≤ s₁ + alg.robots → InT1s e u)
    (hB : CaseB e s₁) : ∃ u, s₁ ≤ u ∧ u < s₁ + alg.robots ∧ CaseB e u ∧
      e.pos (u + 1) (robOf π hk u) ≠ e.pos u (robOf π hk u) := by
  by_contra hc
  push Not at hc
  -- nothing moves
  have still : ∀ r, s₁ ≤ r → r ≤ s₁ + alg.robots → e.pos r = e.pos s₁ := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => intro _; rfl
    | succ r hr ih =>
      intro hle
      have hpr := ih (by omega)
      have hBr : CaseB e r := by unfold CaseB occS at hB ⊢; rw [hpr]; exact hB
      have hst := hc r hr (by omega) hBr
      rw [← hpr]
      funext i
      by_cases hi : i = robOf π hk r
      · rw [hi, hst]
      · exact e.step_idle r i (by rw [act_robOf e π hπ hk r]; exact hi)
  have hTs := hT s₁ le_rfl (by omega)
  obtain ⟨z, hz⟩ := occ_of_T1 hTs.1
  have hM1 := m1_of_T1 hTs.1
  obtain ⟨a, ha⟩ := maxRun_spec (occS e s₁)
  obtain ⟨q, hq⟩ := run_prev hz ha hM1
  obtain ⟨τ, hτ1, hτ2, hjτ, before, -⟩ := rr_robot e π hπ hk s₁ q
  have hpτ := still τ hτ1 (by omega)
  have hOτ : occS e τ = occS e s₁ := by unfold occS; rw [hpτ]
  have hBτ : CaseB e τ := by rw [CaseB, hOτ]; exact hB
  have hqτ : e.pos τ q = a - 1 := by rw [hpτ]; exact hq
  obtain ⟨-, i2, -⟩ := into_of e halg hm τ (by unfold InT1s; rw [hOτ]; exact hTs) hBτ q hjτ
  have hbig : bigS e τ (e.pos τ q + 1) := by
    rw [hqτ, sub_add_cancel]
    unfold bigS; rw [hOτ]
    exact ⟨a, 0, ha, hM1, by simp⟩
  have hmv := i2 hbig
  have hrob : robOf π hk τ = q := by
    have := act_robOf e π hπ hk τ
    rw [hjτ] at this
    exact (Set.singleton_eq_singleton_iff.1 this).symm
  have := hc τ hτ1 hτ2 hBτ
  rw [hrob, hmv] at this
  have c1 : ((1 : ℕ) : ZMod w.n) ≠ 0 := cne (by norm_num) (by omega)
  exact c1 (by push_cast; linear_combination this)

include halg hm h6 hπ hk in
/-- **Two epochs of task T1 drop the potential.** -/
theorem phi_drop (s : ℕ) (hT : ∀ u, s ≤ u → u ≤ s + 2 * alg.robots → InT1s e u) :
    Phi (occS e (s + 2 * alg.robots)) < Phi (occS e s) := by
  have stp := fun u (hu1 : s ≤ u) (hu2 : u < s + 2 * alg.robots) =>
    phi_step e halg hm h6 u (act_robOf e π hπ hk u) (hT u hu1 hu2.le)
  have mono : ∀ u v, s ≤ u → u ≤ v → v ≤ s + 2 * alg.robots →
      Phi (occS e v) ≤ Phi (occS e u) := by
    intro u v hu huv
    induction v, huv using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ v hv ih =>
      intro hle
      exact le_trans (stp v (by omega) (by omega)).1 (ih (by omega))
  have strict : ∃ u, s ≤ u ∧ u < s + 2 * alg.robots ∧
      Phi (occS e (u + 1)) < Phi (occS e u) := by
    by_cases hB : ∃ u, s ≤ u ∧ u < s + alg.robots ∧ CaseB e u
    · obtain ⟨s₁, h1, h2, hB1⟩ := hB
      obtain ⟨u, hu1, hu2, hBu, hmv⟩ := into_window e halg hm h6 π hπ hk s₁
        (fun u a b => hT u (by omega) (by omega)) hB1
      exact ⟨u, by omega, by omega, (stp u (by omega) (by omega)).2.2 hBu hmv⟩
    · push Not at hB
      have hg := grow_window e halg hm h6 π hπ hk s (fun u a b => hT u a (by omega)) hB
      by_contra hc
      push Not at hc
      have : ∀ v, s ≤ v → v ≤ s + alg.robots → MS e v ≤ MS e s := by
        intro v hv
        induction v, hv using Nat.le_induction with
        | base => intro _; exact le_rfl
        | succ v hv ih =>
          intro hle
          by_contra hgt
          have hlt : MS e v < MS e (v + 1) := by have := ih (by omega); omega
          have := (stp v hv (by omega)).2.1 hlt
          have := hc v hv (by omega)
          omega
      have := this (s + alg.robots) (by omega) le_rfl
      omega
  obtain ⟨u, hu1, hu2, hlt⟩ := strict
  exact lt_of_le_of_lt (mono (u + 1) _ (by omega) (by omega) le_rfl)
    (lt_of_lt_of_le hlt (mono s u le_rfl hu1 (by omega)))

include halg hm h6 hπ hk in
/-- **Lemma V.1, as the exit bound of task T1**: from task T1 outside case (ii), within
`k (6n + 4)` rounds the run reaches the shape of task T4/T5 or two holes of one node. -/
theorem t1_exit (t₁ : ℕ) (hT : InT1s e t₁) :
    ∃ t, t₁ < t ∧ t ≤ t₁ + alg.robots * (6 * w.n + 4) ∧
      ((∃ g a b, RingRRContract.Inv (e.pos t) g a b) ∨ TwoOnesA (OccC (e.pos t))) := by
  by_contra hc
  push Not at hc
  have hall : ∀ u, t₁ ≤ u → u ≤ t₁ + alg.robots * (6 * w.n + 4) → InT1s e u := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => intro _; exact hT
    | succ u hu ih =>
      intro hle
      rcases exit_step e halg hm h6 u hk (act_robOf e π hπ hk u) (ih (by omega)) with h | h | h
      · exact h
      · exact absurd h (fun ⟨g, a, b, hh⟩ => (hc (u + 1) (by omega) hle).1 g a b hh)
      · exact absurd h (hc (u + 1) (by omega) hle).2
  have drop : ∀ m, m ≤ 3 * w.n + 2 →
      Phi (occS e (t₁ + 2 * alg.robots * m)) + m ≤ Phi (occS e t₁) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm'
      have h1 := ih (by omega)
      have h2 := phi_drop e halg hm h6 π hπ hk (t₁ + 2 * alg.robots * m) (fun u a b =>
        hall u (by omega) (by
          have : 2 * alg.robots * m + 2 * alg.robots ≤ alg.robots * (6 * w.n + 4) := by
            have : 2 * alg.robots * (m + 1) ≤ 2 * alg.robots * (3 * w.n + 2) :=
              Nat.mul_le_mul_left _ hm'
            nlinarith
          omega))
      rw [show t₁ + 2 * alg.robots * (m + 1) = t₁ + 2 * alg.robots * m + 2 * alg.robots by ring]
      omega
  have := drop (3 * w.n + 2) le_rfl
  have := Phi_le (occS e t₁)
  omega

end windows

/-! ## 11. `V1Hyp` discharged -/

open RingRRCyc RingRRAssemble in
/-- **Lemma V.1 holds** in the form the assembly uses: `V1Hyp` is a theorem. -/
theorem v1Hyp : V1Hyp := by
  intro axes w alg e halg hm hRR h6 t₁ hT1 hTO
  haveI : NeZero w.n := ⟨by omega⟩
  obtain ⟨π, hπ⟩ := hRR
  have hk : 0 < alg.robots := by
    obtain ⟨z, j, -⟩ := occ_of_T1 hT1
    exact j.pos
  obtain ⟨t, h1, h2, h3⟩ := t1_exit e halg hm h6 π hπ hk t₁ ⟨hT1, hTO⟩
  refine ⟨t, h1.le, h2, ?_⟩
  rcases h3 with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

open RingRRCyc RingRRAssemble in
/-- **GATHERRING gathers every acceptable configuration, `n ≥ 7`**: within `k (7n + 12) + 2`
rounds every robot is on one node, for good. -/
theorem gathers_ge7' {axes : GatherAxes} {w : RingInstance} {alg : RingProgram}
    (e : Execution axes w alg) (halg : alg.move = grMove) (hm : axes.multiplicity = .none)
    (hRR : RoundRobin e.active) (h7 : 7 ≤ w.n) (t₀ : ℕ) (hk : 0 < alg.robots)
    (hO3 : ¬ O3A (OccC (e.pos t₀))) (hO2 : O2A (OccC (e.pos t₀)) → alg.robots = 2)
    (hfull : NoHoleA (OccC (e.pos t₀)) → Function.Injective (e.pos t₀)) :
    ∃ x, ∀ t', t₀ + alg.robots * (7 * w.n + 12) + 2 ≤ t' → ∀ j, e.pos t' j = x :=
  gathers_ge7 e halg hm hRR v1Hyp h7 t₀ hk hO3 hO2 hfull

open RingRRCyc RingRRAssemble in
/-- **GATHERRING gathers every acceptable configuration of the 6-ring.** -/
theorem gathers_six' {axes : GatherAxes} {w : RingInstance} {alg : RingProgram}
    (e : Execution axes w alg) (halg : alg.move = grMove) (hm : axes.multiplicity = .none)
    (hRR : RoundRobin e.active) (h6 : w.n = 6) (t₀ : ℕ) (hk : 0 < alg.robots)
    (hO3 : ¬ O3A (OccC (e.pos t₀))) (hO2 : O2A (OccC (e.pos t₀)) → alg.robots = 2)
    (hfull : NoHoleA (OccC (e.pos t₀)) → Function.Injective (e.pos t₀)) :
    ∃ x, ∀ t', t₀ + alg.robots * (7 * w.n + 12) + 2 ≤ t' → ∀ j, e.pos t' j = x :=
  gathers_six e halg hm hRR v1Hyp h6 t₀ hk hO3 hO2 hfull

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRV1
