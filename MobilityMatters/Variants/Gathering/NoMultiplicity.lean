module

public import Mathlib.Tactic
public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Basic

@[expose] public section

/-!
# Gathering without multiplicity detection, SSYNC (Atom)

Survey variant `gathering/no-multiplicity`: unlimited visibility, transparent robots, no faults,
SSYNC, `n >= 2` robots, point bodies. Without multiplicity detection, deterministic oblivious
robots cannot gather.

## The model (own, small, this module)

Robots are points of the plane `Pt = R x R`. A robot `i` has a local frame; here frames are the
similarities `q |-> s i * (q - p)` with `s i != 0` (a subclass of the paper's frames; an
impossibility proved against this class holds a fortiori in the paper's model, which allows these
frames). The view of `i` is the **set** of occupied points in its frame (own position included):
there is no multiplicity detection and no memory (oblivious). An algorithm is a map
`Algo = Set Pt -> Pt` from views to a destination in local coordinates (deterministic).
In Atom (SSYNC) an active robot reaches its destination at once (`nxt`); a schedule is *fair* if
every step activates someone and every robot is active infinitely often. `Solves alg n` says that
from every injective start, for every frames and every fair schedule, the robots gather at some
time (`Gathered`: all at one point). Proving that `Solves` fails is stronger than the paper's
"gather and stay".

## Status table

| source | Lean name | status |
|---|---|---|
| Prencipe2007Impossibility, Theorem 2 (Atom, `n >= 3` via Lemmas 4-6) | `no_gathering_without_multiplicity` (`n = m + 2`, so `n >= 2`) | PROVED in the module's model, by a shorter argument than the paper's (see below) |
| Theorem 1 ([9], Corda -> Atom, `C ⊂ Z`), hence ASYNC | none | STATED ONLY (ASYNC not modelled) |
| `n = 2` taken from Suzuki-Yamashita | covered by `n = m + 2`, `m = 0` | PROVED (the same construction works for `n = 2`) |
| Lemma 1 (robots on one point behave as one) | `view_pair`, `dest_black` (same view, same destination) | PROVED (as used) |
| Lemmas 2, 3, 4 (building E-configurations) | `imm_dev`, `lemma_L` | PROVED, used in simplified form |
| Lemma 5 (E1 never gathers) | `E1_next`, `fair_exec` | PROVED (simpler schedule) |
| Lemma 6 (E2 never gathers) | `exec_key` | PROVED (simpler schedule; fairness proved explicitly) |
| non-vacuity: some algorithm gathers in the same model | `solves_single` (`n = 1`, trivial) | the real counterpart (multiplicity detection, Cieliebak et al.) is STATED ONLY; the lower bound is shown here only against the trivial `n = 1` witness |

## Proof (adversary): frames `s = 1` for the black robots `0..m`, `s = -1` for the white robot `m+1`

Two-point configurations in which a black robot and the white robot sit at different points have the
same view (`view_pair`). The adversary (`act`) works as follows.
* **E1** (all blacks at `P`, the white at `Q != P`): all robots have the view `{0, Q-P}`, so the
  blacks go to `P + d` and the white to `Q - d`. If `P + d = Q`, activate everyone: they swap and
  stay in E1. Otherwise activate only the blacks on even times and only the white on odd times:
  neither move reaches the other point (both conditions are `d = Q - P`), so E1 persists. This
  replaces Rules B1, B2, W1, W2 of Schedule 2.
* **Elsewhere**: activate everyone, unless that would gather everyone at a point `p`; then
  deactivate one robot `r` that is off `p` (the white if it is off `p`): all others reach `p`,
  `r` stays, so there is a unique deviator (white deviating = E1, a black deviating = E2).
  This is Lemma 4 / Rule 2 of Schedules 1 and 3.
* Fairness (the paper does not prove it for Rule 2.2): after deactivating a black `r`, the white
  and `r` have the same view, so the next imminent gathering cannot be at the white's point
  (`lemma_L`), and the white is then the deviator: E1, which is fair by parity (`exec_key`).
Never gathering needs no use of the hypothesis that the algorithm solves the problem.

## Survey linkage (artifact audit, hub task 334, 22 Nov 2026)

Classification: **(a) proof of a generated row through a bridge**. Catalogue record
`gathering/no-multiplicity/lower_bound/Prencipe2007Impossibility` (declaration
`Claims.gathering.obligation_lb_Prencipe2007Impossibility_no_multiplicity_0`). Bridge:
`Survey/Gathering/Bridge.lean` (`Bridge.no_multiplicity_question`, built on `no_gathering_without_multiplicity`
via `NoMultiplicity.exec`, `fair_exec`, `run_eq_exec`), used by
`obligation_lb_Prencipe2007Impossibility_no_multiplicity_0_discharged` (and the two optimality rows of
the variant) in `Survey/Gathering/Proofs.lean`. The records
`gathering/lights-ssync/lower_bound/Prencipe2007Impossibility` and `.../lights-async/...` are proved by
other modules (`OneColourLower`, `LightsAsyncOneColour`).
-/

open Classical

namespace MobilityMatters.Variants.Gathering.NoMultiplicity

abbrev Pt := ℝ × ℝ
abbrev Config (n : ℕ) := Fin n → Pt
/-- A deterministic oblivious algorithm without multiplicity detection: a set of points
(the view, in local coordinates) to a destination in local coordinates. -/
abbrev Algo := Set Pt → Pt

theorem ite_t {α : Sort _} {p : Prop} [Decidable p] (h : p) (a b : α) : ite p a b = a := by
  simp [h]
theorem ite_f {α : Sort _} {p : Prop} [Decidable p] (h : ¬ p) (a b : α) : ite p a b = b := by
  simp [h]
theorem dite_t {α : Sort _} {p : Prop} [Decidable p] (h : p) (a : p → α) (b : ¬ p → α) :
    dite p a b = a h := by
  simp [h]

section Model
variable {n : ℕ}

/-- The view of robot `i`: the *set* of occupied points in its local frame. -/
def view (s : Fin n → ℝ) (c : Config n) (i : Fin n) : Set Pt :=
  (fun q => s i • (q - c i)) '' Set.range c

/-- Global destination of `i` (the algorithm answers in local coordinates). -/
noncomputable def dest (alg : Algo) (s : Fin n → ℝ) (c : Config n) (i : Fin n) : Pt :=
  c i + (s i)⁻¹ • alg (view s c i)

/-- Atom step: robots of `A` reach their destination, the others stay. -/
noncomputable def nxt (alg : Algo) (s : Fin n → ℝ) (c : Config n) (A : Finset (Fin n)) :
    Config n :=
  fun i => if i ∈ A then dest alg s c i else c i

/-- The execution under a schedule. -/
noncomputable def run (alg : Algo) (s : Fin n → ℝ) (sched : ℕ → Finset (Fin n))
    (c0 : Config n) : ℕ → Config n
  | 0 => c0
  | t + 1 => nxt alg s (run alg s sched c0 t) (sched t)

/-- A fair atomic schedule. -/
structure Fair (sched : ℕ → Finset (Fin n)) : Prop where
  nonempty : ∀ t, (sched t).Nonempty
  infinitely : ∀ i t, ∃ t', t ≤ t' ∧ i ∈ sched t'

def Gathered (c : Config n) : Prop := ∀ i j, c i = c j

/-- The algorithm gathers from every injective start, every frames, every fair schedule. -/
def Solves (alg : Algo) (n : ℕ) : Prop :=
  ∀ (s : Fin n → ℝ), (∀ i, s i ≠ 0) → ∀ c0 : Config n, Function.Injective c0 →
    ∀ sched : ℕ → Finset (Fin n), Fair sched → ∃ t, Gathered (run alg s sched c0 t)

/-- Non-vacuity, trivial: with one robot every algorithm solves gathering. -/
theorem solves_single (alg : Algo) : Solves alg 1 :=
  fun _ _ c0 _ sched _ => ⟨0, fun i j => by rw [Subsingleton.elim i j]⟩

theorem nxt_mem (alg : Algo) (s : Fin n → ℝ) (c : Config n) (A : Finset (Fin n)) {i : Fin n}
    (h : i ∈ A) : nxt alg s c A i = nxt alg s c Finset.univ i := by
  simp [nxt, h]

/-- Two points, a black (frame `1`) and the white (frame `-1`) on different points: same view. -/
theorem view_pair (s : Fin n → ℝ) (c : Config n) (A B : Pt) (i j : Fin n)
    (hrange : Set.range c = {A, B}) (hi : c i = A) (hj : c j = B) (si : s i = 1)
    (sj : s j = -1) : view s c i = view s c j := by
  unfold view
  rw [hrange, Set.image_pair, Set.image_pair, hi, hj, si, sj]
  simp only [one_smul, neg_smul, sub_self, neg_sub, smul_zero]
  exact Set.pair_comm _ _

theorem range_two (c : Config n) (A B : Pt) (h : ∀ i, c i = A ∨ c i = B)
    (hA : ∃ i, c i = A) (hB : ∃ i, c i = B) : Set.range c = {A, B} := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    rcases h i with h | h <;> simp [h]
  · intro hx
    rcases hx with rfl | rfl
    · obtain ⟨i, hi⟩ := hA; exact ⟨i, hi⟩
    · obtain ⟨i, hi⟩ := hB; exact ⟨i, hi⟩

end Model

/-! ### The adversary's frames -/

/-- The white robot. -/
def wh (m : ℕ) : Fin (m + 2) := Fin.last (m + 1)

/-- Frames: black robots `1`, white robot `-1`. -/
def sg (m : ℕ) : Fin (m + 2) → ℝ := fun i => if i = wh m then -1 else 1

theorem sg_white (m : ℕ) : sg m (wh m) = -1 := by simp [sg]
theorem sg_black {m : ℕ} {i : Fin (m + 2)} (h : i ≠ wh m) : sg m i = 1 := by simp [sg, h]
theorem sg_ne (m : ℕ) : ∀ i, sg m i ≠ 0 := by
  intro i; unfold sg; split_ifs <;> norm_num

theorem zero_ne_wh (m : ℕ) : (0 : Fin (m + 2)) ≠ wh m := by
  intro h
  have := congrArg Fin.val h
  simp [wh] at this

theorem dest_black (alg : Algo) {m : ℕ} (c : Config (m + 2)) {i : Fin (m + 2)} (h : i ≠ wh m) :
    dest alg (sg m) c i = c i + alg (view (sg m) c i) := by
  simp [dest, sg_black h]

theorem dest_white (alg : Algo) {m : ℕ} (c : Config (m + 2)) :
    dest alg (sg m) c (wh m) = c (wh m) - alg (view (sg m) c (wh m)) := by
  simp [dest, sg_white, sub_eq_add_neg]

/-- A unique deviator: robot `r` is off `p`, all the others are on `p`. -/
def Dev {m : ℕ} (c : Config (m + 2)) (r : Fin (m + 2)) (p : Pt) : Prop :=
  c r ≠ p ∧ ∀ i, i ≠ r → c i = p

theorem exists_ne_fin (m : ℕ) (r : Fin (m + 2)) : ∃ i, i ≠ r := exists_ne r

theorem Dev.not_gathered {m : ℕ} {c : Config (m + 2)} {r : Fin (m + 2)} {p : Pt}
    (h : Dev c r p) : ¬ Gathered c := by
  intro hg
  obtain ⟨i, hi⟩ := exists_ne_fin m r
  exact h.1 ((hg r i).trans (h.2 i hi))

/-- E1: the white alone at `Q`, all blacks at `P != Q`. -/
def E1 {m : ℕ} (c : Config (m + 2)) : Prop :=
  ∃ P Q : Pt, P ≠ Q ∧ c (wh m) = Q ∧ ∀ i, i ≠ wh m → c i = P

theorem Dev.E1 {m : ℕ} {c : Config (m + 2)} {p : Pt} (h : Dev c (wh m) p) : E1 c :=
  ⟨p, c (wh m), fun e => h.1 e.symm, rfl, h.2⟩

theorem E1.not_gathered {m : ℕ} {c : Config (m + 2)} (h : E1 c) : ¬ Gathered c := by
  obtain ⟨P, Q, hPQ, hw, hb⟩ := h
  intro hg
  exact hPQ ((hb 0 (zero_ne_wh m)).symm.trans ((hg 0 (wh m)).trans hw))

/-- Lemma 1 / views in E1 and E2: all deviators and their partners see the same set. -/
theorem view_black_white (m : ℕ) (c : Config (m + 2)) (A B : Pt) (i : Fin (m + 2))
    (hi : c i = A) (hj : c (wh m) = B) (hne : i ≠ wh m)
    (h : ∀ k, c k = A ∨ c k = B) :
    view (sg m) c i = view (sg m) c (wh m) :=
  view_pair (sg m) c A B i (wh m) (range_two c A B h ⟨i, hi⟩ ⟨wh m, hj⟩) hi hj (sg_black hne)
    (sg_white m)

/-! ### E1: the swap / alternate step -/

section E1step
variable (alg : Algo) {m : ℕ}

/-- In E1, the common local answer. -/
noncomputable def dE1 (c : Config (m + 2)) : Pt := alg (view (sg m) c (wh m))

theorem E1_dest_black {c : Config (m + 2)} {P Q : Pt} (hw : c (wh m) = Q)
    (hb : ∀ i, i ≠ wh m → c i = P) {i : Fin (m + 2)} (hi : i ≠ wh m) :
    dest alg (sg m) c i = P + dE1 alg c := by
  have hv : view (sg m) c i = view (sg m) c (wh m) :=
    view_black_white m c P Q i (hb i hi) hw hi
      (fun k => by by_cases hk : k = wh m
                   · exact Or.inr (hk ▸ hw)
                   · exact Or.inl (hb k hk))
  rw [dest_black alg c hi, hb i hi, hv]; rfl

theorem E1_dest_white {c : Config (m + 2)} {Q : Pt} (hw : c (wh m) = Q) :
    dest alg (sg m) c (wh m) = Q - dE1 alg c := by
  rw [dest_white, hw]; rfl

/-- The adversary's active set. -/
noncomputable def cond (c : Config (m + 2)) : Prop :=
  nxt alg (sg m) c Finset.univ 0 = c (wh m)

/-- One step in E1 stays in E1 (Lemma 5, with a simpler schedule). -/
theorem E1_next (c : Config (m + 2)) (hE : E1 c) (A : Finset (Fin (m + 2)))
    (hA : (cond alg c ∧ A = Finset.univ) ∨
          (¬ cond alg c ∧ (A = Finset.univ.erase (wh m) ∨ A = {wh m}))) :
    E1 (nxt alg (sg m) c A) := by
  obtain ⟨P, Q, hPQ, hw, hb⟩ := hE
  have h0 : nxt alg (sg m) c Finset.univ 0 = P + dE1 alg c := by
    simp [nxt, E1_dest_black alg hw hb (zero_ne_wh m)]
  have hcond : cond alg c ↔ P + dE1 alg c = Q := by
    unfold cond; rw [h0, hw]
  rcases hA with ⟨hc, rfl⟩ | ⟨hc, rfl | rfl⟩
  · -- swap
    rw [hcond] at hc
    refine ⟨Q, P, fun e => hPQ e.symm, ?_, ?_⟩
    · simp [nxt, E1_dest_white alg hw, ← hc]
    · intro i hi
      simp [nxt, E1_dest_black alg hw hb hi, hc]
  · rw [hcond] at hc
    refine ⟨P + dE1 alg c, Q, hc, ?_, ?_⟩
    · simp [nxt, hw]
    · intro i hi
      simp [nxt, hi, E1_dest_black alg hw hb hi]
  · rw [hcond] at hc
    refine ⟨P, Q - dE1 alg c, ?_, ?_, ?_⟩
    · intro e; apply hc; rw [e]; abel
    · simp [nxt, E1_dest_white alg hw]
    · intro i hi
      simp [nxt, hi, hb i hi]

end E1step

/-! ### The strategy -/

section Strategy
variable (alg : Algo) (m : ℕ)

/-- The deviator chosen when everyone would gather: the white if it is off the point. -/
noncomputable def pick (c : Config (m + 2)) : Fin (m + 2) :=
  if c (wh m) ≠ nxt alg (sg m) c Finset.univ (wh m) then wh m
  else if h : ∃ i, c i ≠ nxt alg (sg m) c Finset.univ i then Classical.choose h else wh m

/-- The adversary's active set at time `t` in configuration `c`. -/
noncomputable def act (t : ℕ) (c : Config (m + 2)) : Finset (Fin (m + 2)) :=
  if E1 c then
    (if cond alg c then Finset.univ
     else if Even t then Finset.univ.erase (wh m) else {wh m})
  else if Gathered (nxt alg (sg m) c Finset.univ) then Finset.univ.erase (pick alg m c)
  else Finset.univ

/-- The adversary's execution. -/
noncomputable def exec (c0 : Config (m + 2)) : ℕ → Config (m + 2)
  | 0 => c0
  | t + 1 => nxt alg (sg m) (exec c0 t) (act alg m t (exec c0 t))

variable {alg m}

theorem pick_ne (c : Config (m + 2)) (hng : ¬ Gathered c)
    (himm : Gathered (nxt alg (sg m) c Finset.univ)) :
    c (pick alg m c) ≠ nxt alg (sg m) c Finset.univ (pick alg m c) := by
  unfold pick
  by_cases hw : c (wh m) ≠ nxt alg (sg m) c Finset.univ (wh m)
  · rw [ite_t hw]; exact hw
  · rw [ite_f hw]
    have h : ∃ i, c i ≠ nxt alg (sg m) c Finset.univ i := by
      by_contra hcon
      push Not at hcon
      exact hng (fun i j => by rw [hcon i, hcon j]; exact himm i j)
    rw [dite_t h]; exact Classical.choose_spec h

theorem pick_white (c : Config (m + 2))
    (hw : c (wh m) ≠ nxt alg (sg m) c Finset.univ (wh m)) : pick alg m c = wh m := by
  unfold pick; rw [ite_t hw]

/-- Imminent gathering: deactivating `pick` leaves a unique deviator. -/
theorem imm_dev (c : Config (m + 2)) (hng : ¬ Gathered c)
    (himm : Gathered (nxt alg (sg m) c Finset.univ)) :
    Dev (nxt alg (sg m) c (Finset.univ.erase (pick alg m c))) (pick alg m c)
      (nxt alg (sg m) c Finset.univ (pick alg m c)) := by
  constructor
  · have h : nxt alg (sg m) c (Finset.univ.erase (pick alg m c)) (pick alg m c)
        = c (pick alg m c) := by simp [nxt]
    rw [h]; exact pick_ne c hng himm
  · intro i hi
    rw [nxt_mem alg (sg m) c _ (by simp [hi])]
    exact himm i _

/-- Lemma L: after deactivating a black `r`, the white and `r` share their view; hence the
next imminent gathering is not at the white's point. -/
theorem lemma_L (c : Config (m + 2)) (r : Fin (m + 2)) (p : Pt) (hD : Dev c r p)
    (hr : r ≠ wh m) (himm : Gathered (nxt alg (sg m) c Finset.univ)) :
    c (wh m) ≠ nxt alg (sg m) c Finset.univ (wh m) := by
  intro heq
  have hw : c (wh m) = p := hD.2 _ (Ne.symm hr)
  have hv : view (sg m) c r = view (sg m) c (wh m) :=
    view_black_white m c (c r) p r rfl hw hr
      (fun k => by by_cases hk : k = r
                   · exact Or.inl (hk ▸ rfl)
                   · exact Or.inr (hD.2 k hk))
  have h1 : nxt alg (sg m) c Finset.univ r = c r + alg (view (sg m) c (wh m)) := by
    simp [nxt, dest_black alg c hr, hv]
  have h2 : nxt alg (sg m) c Finset.univ (wh m) = p - alg (view (sg m) c (wh m)) := by
    simp [nxt, dest_white, hw]
  have h3 := himm r (wh m)
  rw [h1, h2] at h3
  rw [h2, hw] at heq
  have hd : alg (view (sg m) c (wh m)) = 0 := by
    have : p - alg (view (sg m) c (wh m)) = p - 0 := by rw [← heq]; simp
    simpa using (sub_right_injective this)
  rw [hd] at h3
  apply hD.1
  simpa using h3

theorem E1_act_ok (c : Config (m + 2)) (t : ℕ) (hE : E1 c) :
    E1 (nxt alg (sg m) c (act alg m t c)) := by
  apply E1_next alg c hE
  unfold act
  rw [ite_t hE]
  by_cases hc : cond alg c
  · left; exact ⟨hc, by rw [ite_t hc]⟩
  · right
    refine ⟨hc, ?_⟩
    rw [ite_f hc]
    by_cases he : Even t
    · left; rw [ite_t he]
    · right; rw [ite_f he]

theorem exec_succ (c0 : Config (m + 2)) (t : ℕ) :
    exec alg m c0 (t + 1) = nxt alg (sg m) (exec alg m c0 t) (act alg m t (exec alg m c0 t)) :=
  rfl

theorem notGathered (c0 : Config (m + 2)) (hinj : Function.Injective c0) :
    ∀ t, ¬ Gathered (exec alg m c0 t) := by
  intro t
  induction t with
  | zero =>
    intro hg
    have := hinj (hg 0 (wh m))
    exact zero_ne_wh m this
  | succ t ih =>
    rw [exec_succ]
    set c := exec alg m c0 t with hc
    by_cases hE : E1 c
    · exact (E1_act_ok c t hE).not_gathered
    · by_cases himm : Gathered (nxt alg (sg m) c Finset.univ)
      · have : act alg m t c = Finset.univ.erase (pick alg m c) := by
          unfold act; rw [ite_f hE, ite_t himm]
        rw [this]
        exact (imm_dev c ih himm).not_gathered
      · have : act alg m t c = Finset.univ := by
          unfold act; rw [ite_f hE, ite_f himm]
        rw [this]; exact himm

theorem E1_forever (c0 : Config (m + 2)) (t : ℕ) (h : E1 (exec alg m c0 t)) :
    ∀ j, E1 (exec alg m c0 (t + j)) := by
  intro j
  induction j with
  | zero => exact h
  | succ j ih => rw [← add_assoc, exec_succ]; exact E1_act_ok _ _ ih

theorem exec_key (c0 : Config (m + 2)) (hinj : Function.Injective c0) (t : ℕ) :
    ∃ t', t ≤ t' ∧ (act alg m t' (exec alg m c0 t') = Finset.univ ∨ E1 (exec alg m c0 t')) := by
  set c := exec alg m c0 t with hc
  by_cases hE : E1 c
  · exact ⟨t, le_rfl, Or.inr hE⟩
  by_cases himm : Gathered (nxt alg (sg m) c Finset.univ)
  swap
  · refine ⟨t, le_rfl, Or.inl ?_⟩
    show act alg m t c = _
    unfold act; rw [ite_f hE, ite_f himm]
  have hng := notGathered (alg := alg) c0 hinj t
  have hact : act alg m t c = Finset.univ.erase (pick alg m c) := by
    unfold act; rw [ite_f hE, ite_t himm]
  have hD := imm_dev c hng himm
  have hsucc : exec alg m c0 (t + 1) = nxt alg (sg m) c (Finset.univ.erase (pick alg m c)) := by
    rw [exec_succ, hact]
  by_cases hr : pick alg m c = wh m
  · refine ⟨t + 1, by omega, Or.inr ?_⟩
    rw [hsucc]
    rw [hr] at hD ⊢
    exact hD.E1
  · set c' := exec alg m c0 (t + 1) with hc'
    have hD' : Dev c' (pick alg m c) (nxt alg (sg m) c Finset.univ (pick alg m c)) := by
      rw [hsucc]; exact hD
    by_cases hE' : E1 c'
    · exact ⟨t + 1, by omega, Or.inr hE'⟩
    by_cases himm' : Gathered (nxt alg (sg m) c' Finset.univ)
    swap
    · refine ⟨t + 1, by omega, Or.inl ?_⟩
      show act alg m (t + 1) c' = _
      unfold act; rw [ite_f hE', ite_f himm']
    have hL := lemma_L c' _ _ hD' hr himm'
    have hpw : pick alg m c' = wh m := pick_white c' hL
    have hng' := notGathered (alg := alg) c0 hinj (t + 1)
    have hact' : act alg m (t + 1) c' = Finset.univ.erase (pick alg m c') := by
      unfold act; rw [ite_f hE', ite_t himm']
    have hD'' := imm_dev c' hng' himm'
    refine ⟨t + 2, by omega, Or.inr ?_⟩
    show E1 (exec alg m c0 (t + 1 + 1))
    rw [exec_succ, hact']
    rw [hpw] at hD'' ⊢
    exact hD''.E1

theorem act_nonempty (c : Config (m + 2)) (t : ℕ) : (act alg m t c).Nonempty := by
  unfold act
  split_ifs
  · exact Finset.univ_nonempty
  · exact ⟨0, by simp [zero_ne_wh m]⟩
  · exact ⟨wh m, by simp⟩
  · obtain ⟨i, hi⟩ := exists_ne_fin m (pick alg m c)
    exact ⟨i, by simp [hi]⟩
  · exact Finset.univ_nonempty

theorem fair_exec (c0 : Config (m + 2)) (hinj : Function.Injective c0) :
    Fair (fun t => act alg m t (exec alg m c0 t)) := by
  refine ⟨fun t => act_nonempty _ _, ?_⟩
  intro i t
  obtain ⟨t', ht', h | hE⟩ := exec_key c0 hinj t
  · exact ⟨t', ht', by rw [h]; simp⟩
  · by_cases hi : i = wh m
    · -- need an odd time with E1
      subst hi
      rcases Nat.even_or_odd t' with he | ho
      · refine ⟨t' + 1, by omega, ?_⟩
        have hE1 : E1 (exec alg m c0 (t' + 1)) := E1_forever c0 t' hE 1
        have hodd : ¬ Even (t' + 1) := Nat.not_even_iff_odd.mpr he.add_one
        show wh m ∈ act alg m (t' + 1) _
        unfold act; rw [ite_t hE1]
        split_ifs <;> simp
      · refine ⟨t', ht', ?_⟩
        have hodd : ¬ Even t' := Nat.not_even_iff_odd.mpr ho
        show wh m ∈ act alg m t' _
        unfold act; rw [ite_t hE]
        split_ifs <;> simp
    · rcases Nat.even_or_odd t' with he | ho
      · refine ⟨t', ht', ?_⟩
        show i ∈ act alg m t' _
        unfold act; rw [ite_t hE]
        split_ifs <;> simp [hi]
      · refine ⟨t' + 1, by omega, ?_⟩
        have hE1 : E1 (exec alg m c0 (t' + 1)) := E1_forever c0 t' hE 1
        have hev : Even (t' + 1) := ho.add_one
        show i ∈ act alg m (t' + 1) _
        unfold act; rw [ite_t hE1]
        split_ifs <;> simp [hi]

theorem run_eq_exec (c0 : Config (m + 2)) :
    ∀ t, run alg (sg m) (fun t => act alg m t (exec alg m c0 t)) c0 t = exec alg m c0 t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih => simp only [run, exec, ih]

end Strategy

/-- **Prencipe2007Impossibility, Theorem 2** (Atom, deterministic oblivious robots without
multiplicity detection, `n = m + 2 >= 2`, unlimited visibility, no common frame): no algorithm
gathers. The adversary uses frames `1` (black) and `-1` (white) and a fair schedule. -/
theorem no_gathering_without_multiplicity (m : ℕ) (alg : Algo) : ¬ Solves alg (m + 2) := by
  intro h
  let c0 : Config (m + 2) := fun i => (((i : ℕ) : ℝ), (0 : ℝ))
  have hinj : Function.Injective c0 := by
    intro i j hij
    have : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := congrArg Prod.fst hij
    exact Fin.ext (by exact_mod_cast this)
  obtain ⟨t, ht⟩ := h (sg m) (sg_ne m) c0 hinj _ (fair_exec (alg := alg) c0 hinj)
  rw [run_eq_exec] at ht
  exact notGathered (alg := alg) c0 hinj t ht

end MobilityMatters.Variants.Gathering.NoMultiplicity
