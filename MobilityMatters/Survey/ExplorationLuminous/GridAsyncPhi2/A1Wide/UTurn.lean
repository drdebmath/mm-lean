module

public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A1Wide.Defs
public import MobilityMatters.Survey.ExplorationLuminous.Shared.DupLfReachSucc

@[expose] public section

/-! Bramas2026AsyncGrid §4.1, Figs. 5–6: the U-turn at the left wall, from rows `s, s - 1` to rows `s - 1, s - 2`. -/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2

namespace A1W

open MobilityMatters.Assemble.GridEgo

/-!
## Status

| source | Lean name | status |
|---|---|---|
| Bramas2026AsyncGrid §4.1, Figs. 5–6 (U-turn at the left wall), rules of the simulator file `A1W.a1Table` | `A1W.a1_uturn` | PROVED |

Method: the 24 enabled-direction facts of the six moves depend only on whether `s = 3` and
whether `s + 2 = b` (the left wall is fixed, the sentinel is far for `5 ≤ a`); each is
transferred from one of four concrete grids (`5 × 5, s = 3`; `5 × 6, s = 3`; `5 × 6, s = 4`;
`5 × 7, s = 4`) checked by `decide`, through `ruleHit_congr` on the 13 cells of `ball2`.
-/

/-- Every offset at distance at most two is one of the 13 cells of `ball2`. -/
theorem ut_mem_ball2_of_mNorm {d : ℤ × ℤ} (hd : mNorm d ≤ 2) : d ∈ ball2 := by
  obtain ⟨x, y⟩ := d
  simp only [mNorm] at hd
  have hx : x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by omega
  have hy : y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 := by omega
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;>
    first | (exfalso; revert hd; decide) | decide

/-- Two robots with the same window on `ball2` are enabled in the same directions. -/
theorem ut_hits_congr_ball {a b a' b' : ℕ} {C C' : Finset (ℤ × ℤ)} {p p' : ℤ × ℤ}
    (h : ∀ d ∈ ball2, win a b C p d = win a' b' C' p' d) :
    hits a b C p = hits a' b' C' p' := by
  unfold hits
  exact List.filter_congr
    (fun u _ => ruleHit_congr _ _ (fun d hd => h d (ut_mem_ball2_of_mNorm hd)) u)

/-- `n + 1` moves: a `Good` first move, then `n` moves. -/
theorem ut_reach_succ {a b : ℕ} {C C1 C' : Finset (ℤ × ℤ)} {n : ℕ} (hG : Good a b C)
    (hN : nxt a b C = C1) (hR : Reach a b C1 n C') : Reach a b C (n + 1) C' := by exact MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A1W.reach_succ hG hN hR

theorem ut_reach_zero {a b : ℕ} (C : Finset (ℤ × ℤ)) : Reach a b C 0 C :=
  ⟨fun _ h => absurd h (Nat.not_lt_zero _), rfl⟩

/-- A configuration of four distinct robots on the grid where only `p` is enabled. -/
theorem ut_good_of {a b : ℕ} {p q r t u : ℤ × ℤ}
    (hpq : p ≠ q) (hpr : p ≠ r) (hpt : p ≠ t) (hqr : q ≠ r) (hqt : q ≠ t) (hrt : r ≠ t)
    (gp : inG a b p) (gq : inG a b q) (gr : inG a b r) (gt : inG a b t)
    (hp : hits a b {p, q, r, t} p = [u]) (hq : hits a b {p, q, r, t} q = [])
    (hr : hits a b {p, q, r, t} r = []) (ht : hits a b {p, q, r, t} t = [])
    (hu : inG a b (p + u)) (hn : p + u ∉ ({p, q, r, t} : Finset (ℤ × ℤ))) :
    Good a b {p, q, r, t} := by exact MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A1W.good_of hpq hpr hpt hqr hqt hrt gp gq gr gt hp hq hr ht hu hn

/-- One move of the enabled robot `p`. -/
theorem ut_nxt_of {a b : ℕ} {p q r t u : ℤ × ℤ}
    (hp : hits a b {p, q, r, t} p = [u]) (hq : hits a b {p, q, r, t} q = [])
    (hr : hits a b {p, q, r, t} r = []) (ht : hits a b {p, q, r, t} t = []) :
    nxt a b {p, q, r, t} = {p + u, q, r, t} := by
  simp only [nxt, Finset.image_insert, Finset.image_singleton, step1, hp, hq, hr, ht]

/-- The configuration after move 1 of the U-turn. -/
def cU1 (a s : ℤ) : Finset (ℤ × ℤ) := {(0, s), (0, s - 2), (1, s - 1), (a - 1, s)}

/-- The configuration after move 2 of the U-turn. -/
def cU2 (a s : ℤ) : Finset (ℤ × ℤ) := {(0, s - 1), (0, s - 2), (1, s - 1), (a - 1, s)}

/-- The configuration after move 3 of the U-turn. -/
def cU3 (a s : ℤ) : Finset (ℤ × ℤ) := {(0, s - 1), (1, s - 2), (1, s - 1), (a - 1, s)}

/-- The configuration after move 4 of the U-turn. -/
def cU4 (a s : ℤ) : Finset (ℤ × ℤ) := {(0, s - 1), (2, s - 2), (1, s - 1), (a - 1, s)}

/-- The configuration after move 5 of the U-turn. -/
def cU5 (a s : ℤ) : Finset (ℤ × ℤ) := {(0, s - 1), (2, s - 2), (2, s - 1), (a - 1, s)}

/-- Two parameter tuples whose U-turn windows see the same walls. -/
def SimU (a b : ℕ) (s : ℤ) (a' b' : ℕ) (s' : ℤ) : Prop :=
  5 ≤ a ∧ 3 ≤ s ∧ s + 2 ≤ (b : ℤ) ∧ 5 ≤ a' ∧ 3 ≤ s' ∧ s' + 2 ≤ (b' : ℤ) ∧
  (s = 3 ↔ s' = 3) ∧ (s + 2 = b ↔ s' + 2 = b')

/-- The enabled directions of the 24 robot positions of the six moves. -/
def HVU (a b : ℕ) (s : ℤ) : Prop :=
  (hits a b (cfgEL a s 0) (0, s - 1) = [(0, -1)] ∧
    hits a b (cfgEL a s 0) (0, s) = [] ∧
    hits a b (cfgEL a s 0) (1, s - 1) = [] ∧
    hits a b (cfgEL a s 0) ((a : ℤ) - 1, s) = []) ∧
  (hits a b (cU1 a s) (0, s) = [(0, -1)] ∧
    hits a b (cU1 a s) (0, s - 2) = [] ∧
    hits a b (cU1 a s) (1, s - 1) = [] ∧
    hits a b (cU1 a s) ((a : ℤ) - 1, s) = []) ∧
  (hits a b (cU2 a s) (0, s - 2) = [(1, 0)] ∧
    hits a b (cU2 a s) (0, s - 1) = [] ∧
    hits a b (cU2 a s) (1, s - 1) = [] ∧
    hits a b (cU2 a s) ((a : ℤ) - 1, s) = []) ∧
  (hits a b (cU3 a s) (1, s - 2) = [(1, 0)] ∧
    hits a b (cU3 a s) (0, s - 1) = [] ∧
    hits a b (cU3 a s) (1, s - 1) = [] ∧
    hits a b (cU3 a s) ((a : ℤ) - 1, s) = []) ∧
  (hits a b (cU4 a s) (1, s - 1) = [(1, 0)] ∧
    hits a b (cU4 a s) (0, s - 1) = [] ∧
    hits a b (cU4 a s) (2, s - 2) = [] ∧
    hits a b (cU4 a s) ((a : ℤ) - 1, s) = []) ∧
  (hits a b (cU5 a s) (0, s - 1) = [(1, 0)] ∧
    hits a b (cU5 a s) (2, s - 2) = [] ∧
    hits a b (cU5 a s) (2, s - 1) = [] ∧
    hits a b (cU5 a s) ((a : ℤ) - 1, s) = [])

theorem hitsU_tr1 {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ} (hS : SimU a b s a' b' s') :
    hits a b (cfgEL a s 0) (0, s - 1) = hits a' b' (cfgEL a' s' 0) (0, s' - 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  apply ut_hits_congr_ball
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, cfgEL, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, or_true, add_zero, ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega

theorem hitsU_tr2 {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ} (hS : SimU a b s a' b' s') :
    hits a b (cfgEL a s 0) (0, s) = hits a' b' (cfgEL a' s' 0) (0, s') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  apply ut_hits_congr_ball
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, cfgEL, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, add_zero, ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega

theorem hitsU_tr3 {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ} (hS : SimU a b s a' b' s') :
    hits a b (cfgEL a s 0) (1, s - 1) = hits a' b' (cfgEL a' s' 0) (1, s' - 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  apply ut_hits_congr_ball
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, cfgEL, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, and_true, add_zero] <;>
  split_ifs <;> first | rfl | omega

theorem hitsU_tr4 {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ} (hS : SimU a b s a' b' s') :
    hits a b (cfgEL a s 0) ((a : ℤ) - 1, s) = hits a' b' (cfgEL a' s' 0) ((a' : ℤ) - 1, s') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  apply ut_hits_congr_ball
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, cfgEL, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, true_and, and_true, or_true, add_zero, ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega

theorem hitsU_tr5 {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ} (hS : SimU a b s a' b' s') :
    hits a b (cU1 a s) (0, s) = hits a' b' (cU1 a' s') (0, s') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  apply ut_hits_congr_ball
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, cU1, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, add_zero, ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega

theorem hitsU_tr6 {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ} (hS : SimU a b s a' b' s') :
    hits a b (cU1 a s) (0, s - 2) = hits a' b' (cU1 a' s') (0, s' - 2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  apply ut_hits_congr_ball
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, cU1, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, or_true, add_zero, ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega

theorem hitsU_tr7 {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ} (hS : SimU a b s a' b' s') :
    hits a b (cU1 a s) (1, s - 1) = hits a' b' (cU1 a' s') (1, s' - 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  apply ut_hits_congr_ball
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, cU1, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, or_true, add_zero, ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega

theorem hitsU_tr8 {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ} (hS : SimU a b s a' b' s') :
    hits a b (cU1 a s) ((a : ℤ) - 1, s) = hits a' b' (cU1 a' s') ((a' : ℤ) - 1, s') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  apply ut_hits_congr_ball
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, cU1, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, true_and, and_true, or_true, add_zero, ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega

theorem hitsU_tr9 {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ} (hS : SimU a b s a' b' s') :
    hits a b (cU2 a s) (0, s - 2) = hits a' b' (cU2 a' s') (0, s' - 2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  apply ut_hits_congr_ball
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, cU2, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, or_true, add_zero, ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega

theorem hitsU_tr10 {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ} (hS : SimU a b s a' b' s') :
    hits a b (cU2 a s) (0, s - 1) = hits a' b' (cU2 a' s') (0, s' - 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  apply ut_hits_congr_ball
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, cU2, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, add_zero, ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega

theorem hitsU_tr11 {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ} (hS : SimU a b s a' b' s') :
    hits a b (cU2 a s) (1, s - 1) = hits a' b' (cU2 a' s') (1, s' - 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  apply ut_hits_congr_ball
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, cU2, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, or_true, add_zero, ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega

theorem hitsU_tr12 {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ} (hS : SimU a b s a' b' s') :
    hits a b (cU2 a s) ((a : ℤ) - 1, s) = hits a' b' (cU2 a' s') ((a' : ℤ) - 1, s') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  apply ut_hits_congr_ball
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, cU2, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, true_and, and_true, or_true, add_zero, ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega

theorem hitsU_tr13 {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ} (hS : SimU a b s a' b' s') :
    hits a b (cU3 a s) (1, s - 2) = hits a' b' (cU3 a' s') (1, s' - 2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  apply ut_hits_congr_ball
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, cU3, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, or_true, add_zero, ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega

theorem hitsU_tr14 {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ} (hS : SimU a b s a' b' s') :
    hits a b (cU3 a s) (0, s - 1) = hits a' b' (cU3 a' s') (0, s' - 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  apply ut_hits_congr_ball
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, cU3, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, add_zero, ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega

theorem hitsU_tr15 {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ} (hS : SimU a b s a' b' s') :
    hits a b (cU3 a s) (1, s - 1) = hits a' b' (cU3 a' s') (1, s' - 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  apply ut_hits_congr_ball
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, cU3, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, or_true, add_zero, ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega

theorem hitsU_tr16 {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ} (hS : SimU a b s a' b' s') :
    hits a b (cU3 a s) ((a : ℤ) - 1, s) = hits a' b' (cU3 a' s') ((a' : ℤ) - 1, s') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  apply ut_hits_congr_ball
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, cU3, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, true_and, and_true, or_true, add_zero, ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega

theorem hitsU_tr17 {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ} (hS : SimU a b s a' b' s') :
    hits a b (cU4 a s) (1, s - 1) = hits a' b' (cU4 a' s') (1, s' - 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  apply ut_hits_congr_ball
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, cU4, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, or_true, add_zero, ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega

theorem hitsU_tr18 {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ} (hS : SimU a b s a' b' s') :
    hits a b (cU4 a s) (0, s - 1) = hits a' b' (cU4 a' s') (0, s' - 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  apply ut_hits_congr_ball
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, cU4, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, add_zero, ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega

theorem hitsU_tr19 {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ} (hS : SimU a b s a' b' s') :
    hits a b (cU4 a s) (2, s - 2) = hits a' b' (cU4 a' s') (2, s' - 2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  apply ut_hits_congr_ball
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, cU4, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, or_true, add_zero, ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega

theorem hitsU_tr20 {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ} (hS : SimU a b s a' b' s') :
    hits a b (cU4 a s) ((a : ℤ) - 1, s) = hits a' b' (cU4 a' s') ((a' : ℤ) - 1, s') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  apply ut_hits_congr_ball
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, cU4, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, true_and, and_true, or_true, add_zero, ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega

theorem hitsU_tr21 {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ} (hS : SimU a b s a' b' s') :
    hits a b (cU5 a s) (0, s - 1) = hits a' b' (cU5 a' s') (0, s' - 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  apply ut_hits_congr_ball
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, cU5, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, add_zero, ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega

theorem hitsU_tr22 {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ} (hS : SimU a b s a' b' s') :
    hits a b (cU5 a s) (2, s - 2) = hits a' b' (cU5 a' s') (2, s' - 2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  apply ut_hits_congr_ball
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, cU5, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, or_true, add_zero, ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega

theorem hitsU_tr23 {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ} (hS : SimU a b s a' b' s') :
    hits a b (cU5 a s) (2, s - 1) = hits a' b' (cU5 a' s') (2, s' - 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  apply ut_hits_congr_ball
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, cU5, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, or_true, add_zero, ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega

theorem hitsU_tr24 {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ} (hS : SimU a b s a' b' s') :
    hits a b (cU5 a s) ((a : ℤ) - 1, s) = hits a' b' (cU5 a' s') ((a' : ℤ) - 1, s') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  apply ut_hits_congr_ball
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, cU5, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, true_and, and_true, or_true, add_zero, ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega

theorem hvU_transfer {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ}
    (hS : SimU a b s a' b' s') (h : HVU a' b' s') : HVU a b s := by
  obtain ⟨⟨e1, e2, e3, e4⟩, ⟨e5, e6, e7, e8⟩, ⟨e9, e10, e11, e12⟩, ⟨e13, e14, e15, e16⟩, ⟨e17, e18, e19, e20⟩, ⟨e21, e22, e23, e24⟩⟩ := h
  exact ⟨⟨(hitsU_tr1 hS).trans e1, (hitsU_tr2 hS).trans e2, (hitsU_tr3 hS).trans e3, (hitsU_tr4 hS).trans e4⟩,
    ⟨(hitsU_tr5 hS).trans e5, (hitsU_tr6 hS).trans e6, (hitsU_tr7 hS).trans e7, (hitsU_tr8 hS).trans e8⟩,
    ⟨(hitsU_tr9 hS).trans e9, (hitsU_tr10 hS).trans e10, (hitsU_tr11 hS).trans e11, (hitsU_tr12 hS).trans e12⟩,
    ⟨(hitsU_tr13 hS).trans e13, (hitsU_tr14 hS).trans e14, (hitsU_tr15 hS).trans e15, (hitsU_tr16 hS).trans e16⟩,
    ⟨(hitsU_tr17 hS).trans e17, (hitsU_tr18 hS).trans e18, (hitsU_tr19 hS).trans e19, (hitsU_tr20 hS).trans e20⟩,
    ⟨(hitsU_tr21 hS).trans e21, (hitsU_tr22 hS).trans e22, (hitsU_tr23 hS).trans e23, (hitsU_tr24 hS).trans e24⟩⟩

theorem hvU_5_5_3 : HVU 5 5 3 := by
  unfold HVU cU1 cU2 cU3 cU4 cU5; decide

theorem hvU_5_6_3 : HVU 5 6 3 := by
  unfold HVU cU1 cU2 cU3 cU4 cU5; decide

theorem hvU_5_6_4 : HVU 5 6 4 := by
  unfold HVU cU1 cU2 cU3 cU4 cU5; decide

theorem hvU_5_7_4 : HVU 5 7 4 := by
  unfold HVU cU1 cU2 cU3 cU4 cU5; decide

theorem hvU (a b : ℕ) (s : ℤ) (ha : 5 ≤ a) (hs : 3 ≤ s) (hsb : s + 2 ≤ (b : ℤ)) : HVU a b s := by
  rcases (show s = 3 ∨ 4 ≤ s by omega) with h3 | h3 <;>
  rcases (show s + 2 = b ∨ s + 3 ≤ b by omega) with h4 | h4
  · exact hvU_transfer (by unfold SimU; omega) hvU_5_5_3
  · exact hvU_transfer (by unfold SimU; omega) hvU_5_6_3
  · exact hvU_transfer (by unfold SimU; omega) hvU_5_6_4
  · exact hvU_transfer (by unfold SimU; omega) hvU_5_7_4

/-- Figs. 5–6: six moves turn the formation at the left wall; on the way the robots visit
`(0, s - 2)` and `(1, s - 2)`. -/
theorem a1_uturn (a b : ℕ) (s : ℤ) (ha : 5 ≤ a) (hs : 3 ≤ s) (hsb : s + 2 ≤ (b : ℤ)) :
    Reach a b (cfgEL a s 0) 6 (cfgER a s 1) ∧
      (0, s - 2) ∈ run a b (cfgEL a s 0) 1 ∧ (1, s - 2) ∈ run a b (cfgEL a s 0) 3 := by
  obtain ⟨⟨e1, e2, e3, e4⟩, ⟨e5, e6, e7, e8⟩, ⟨e9, e10, e11, e12⟩, ⟨e13, e14, e15, e16⟩, ⟨e17, e18, e19, e20⟩, ⟨e21, e22, e23, e24⟩⟩ :=
    hvU a b s ha hs hsb
  have c0 : cfgEL a s 0 = {(0, s - 1), (0, s), (1, s - 1), ((a : ℤ) - 1, s)} := by
    ext ⟨i, j⟩; simp only [cfgEL, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  rw [c0] at e1 e2 e3 e4
  have c1 : cU1 a s = {(0, s), (0, s - 2), (1, s - 1), ((a : ℤ) - 1, s)} := by
    ext ⟨i, j⟩; simp only [cU1, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  rw [c1] at e5 e6 e7 e8
  have c2 : cU2 a s = {(0, s - 2), (0, s - 1), (1, s - 1), ((a : ℤ) - 1, s)} := by
    ext ⟨i, j⟩; simp only [cU2, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  rw [c2] at e9 e10 e11 e12
  have c3 : cU3 a s = {(1, s - 2), (0, s - 1), (1, s - 1), ((a : ℤ) - 1, s)} := by
    ext ⟨i, j⟩; simp only [cU3, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  rw [c3] at e13 e14 e15 e16
  have c4 : cU4 a s = {(1, s - 1), (0, s - 1), (2, s - 2), ((a : ℤ) - 1, s)} := by
    ext ⟨i, j⟩; simp only [cU4, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  rw [c4] at e17 e18 e19 e20
  have c5 : cU5 a s = {(0, s - 1), (2, s - 2), (2, s - 1), ((a : ℤ) - 1, s)} := by
    ext ⟨i, j⟩; simp only [cU5, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  rw [c5] at e21 e22 e23 e24
  have n0 : nxt a b (cfgEL a s 0) = cU1 a s := by
    rw [c0, ut_nxt_of e1 e2 e3 e4]
    ext ⟨i, j⟩
    simp only [cU1, Prod.mk_add_mk, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  have g0 : Good a b (cfgEL a s 0) := by
    rw [c0]
    refine ut_good_of ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ e1 e2 e3 e4 ?_ ?_ <;>
      simp only [ne_eq, inG, Prod.mk.injEq, Prod.mk_add_mk, Finset.mem_insert,
        Finset.mem_singleton] <;> omega
  have n1 : nxt a b (cU1 a s) = cU2 a s := by
    rw [c1, ut_nxt_of e5 e6 e7 e8]
    ext ⟨i, j⟩
    simp only [cU2, Prod.mk_add_mk, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  have g1 : Good a b (cU1 a s) := by
    rw [c1]
    refine ut_good_of ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ e5 e6 e7 e8 ?_ ?_ <;>
      simp only [ne_eq, inG, Prod.mk.injEq, Prod.mk_add_mk, Finset.mem_insert,
        Finset.mem_singleton] <;> omega
  have n2 : nxt a b (cU2 a s) = cU3 a s := by
    rw [c2, ut_nxt_of e9 e10 e11 e12]
    ext ⟨i, j⟩
    simp only [cU3, Prod.mk_add_mk, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  have g2 : Good a b (cU2 a s) := by
    rw [c2]
    refine ut_good_of ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ e9 e10 e11 e12 ?_ ?_ <;>
      simp only [ne_eq, inG, Prod.mk.injEq, Prod.mk_add_mk, Finset.mem_insert,
        Finset.mem_singleton] <;> omega
  have n3 : nxt a b (cU3 a s) = cU4 a s := by
    rw [c3, ut_nxt_of e13 e14 e15 e16]
    ext ⟨i, j⟩
    simp only [cU4, Prod.mk_add_mk, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  have g3 : Good a b (cU3 a s) := by
    rw [c3]
    refine ut_good_of ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ e13 e14 e15 e16 ?_ ?_ <;>
      simp only [ne_eq, inG, Prod.mk.injEq, Prod.mk_add_mk, Finset.mem_insert,
        Finset.mem_singleton] <;> omega
  have n4 : nxt a b (cU4 a s) = cU5 a s := by
    rw [c4, ut_nxt_of e17 e18 e19 e20]
    ext ⟨i, j⟩
    simp only [cU5, Prod.mk_add_mk, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  have g4 : Good a b (cU4 a s) := by
    rw [c4]
    refine ut_good_of ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ e17 e18 e19 e20 ?_ ?_ <;>
      simp only [ne_eq, inG, Prod.mk.injEq, Prod.mk_add_mk, Finset.mem_insert,
        Finset.mem_singleton] <;> omega
  have n5 : nxt a b (cU5 a s) = cfgER a s 1 := by
    rw [c5, ut_nxt_of e21 e22 e23 e24]
    ext ⟨i, j⟩
    simp only [cfgER, Prod.mk_add_mk, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  have g5 : Good a b (cU5 a s) := by
    rw [c5]
    refine ut_good_of ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ e21 e22 e23 e24 ?_ ?_ <;>
      simp only [ne_eq, inG, Prod.mk.injEq, Prod.mk_add_mk, Finset.mem_insert,
        Finset.mem_singleton] <;> omega
  refine ⟨ut_reach_succ g0 n0 <| ut_reach_succ g1 n1 <| ut_reach_succ g2 n2 <|
    ut_reach_succ g3 n3 <| ut_reach_succ g4 n4 <| ut_reach_succ g5 n5 (ut_reach_zero _), ?_, ?_⟩
  · show (0, s - 2) ∈ nxt a b (cfgEL a s 0)
    rw [n0]; simp [cU1]
  · show (1, s - 2) ∈ nxt a b (nxt a b (nxt a b (cfgEL a s 0)))
    rw [n0, n1, n2]; simp [cU3]

end A1W

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2

