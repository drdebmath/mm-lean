module

public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A1Wide.Defs
public import MobilityMatters.Survey.ExplorationLuminous.Shared.DupLfReachSucc

@[expose] public section

/-! Bramas2026AsyncGrid §4.1, Figs. 2–4: the start of a lap at the sentinel and the translation of the exploration formation toward the opposite wall (rows `s` and `s - 1`). -/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2

namespace A1W

open MobilityMatters.Assemble.GridEgo

/-- Every offset at distance at most two is one of the 13 cells of `ball2`. -/
theorem lf_mem_ball2 {d : ℤ × ℤ} (hd : mNorm d ≤ 2) : d ∈ ball2 := by
  obtain ⟨x, y⟩ := d
  simp only [mNorm] at hd
  have hx : x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by omega
  have hy : y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 := by omega
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;>
    first | (exfalso; revert hd; decide) | decide

/-- Two robots with the same window on `ball2` are enabled in the same directions. -/
theorem lf_hits_congr {a b a' b' : ℕ} {C C' : Finset (ℤ × ℤ)} {p p' : ℤ × ℤ}
    (h : ∀ d ∈ ball2, win a b C p d = win a' b' C' p' d) :
    hits a b C p = hits a' b' C' p' := by
  unfold hits
  exact List.filter_congr
    (fun u _ => ruleHit_congr _ _ (fun d hd => h d (lf_mem_ball2 hd)) u)

/-- `n + 1` moves: a `Good` first move, then `n` moves. -/
theorem lf_reach_succ {a b : ℕ} {C C1 C' : Finset (ℤ × ℤ)} {n : ℕ} (hG : Good a b C)
    (hN : nxt a b C = C1) (hR : Reach a b C1 n C') : Reach a b C (n + 1) C' := by exact MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A1W.reach_succ hG hN hR

theorem lf_reach_zero {a b : ℕ} (C : Finset (ℤ × ℤ)) : Reach a b C 0 C :=
  ⟨fun _ h => absurd h (Nat.not_lt_zero _), rfl⟩

/-- A configuration of four distinct robots on the grid where only `p` is enabled. -/
theorem lf_good_of {a b : ℕ} {p q r t u : ℤ × ℤ}
    (hpq : p ≠ q) (hpr : p ≠ r) (hpt : p ≠ t) (hqr : q ≠ r) (hqt : q ≠ t) (hrt : r ≠ t)
    (gp : inG a b p) (gq : inG a b q) (gr : inG a b r) (gt : inG a b t)
    (hp : hits a b {p, q, r, t} p = [u]) (hq : hits a b {p, q, r, t} q = [])
    (hr : hits a b {p, q, r, t} r = []) (ht : hits a b {p, q, r, t} t = [])
    (hu : inG a b (p + u)) (hn : p + u ∉ ({p, q, r, t} : Finset (ℤ × ℤ))) :
    Good a b {p, q, r, t} := by exact MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A1W.good_of hpq hpr hpt hqr hqt hrt gp gq gr gt hp hq hr ht hu hn

/-- One move of the enabled robot `p`. -/
theorem lf_nxt_of {a b : ℕ} {p q r t u : ℤ × ℤ}
    (hp : hits a b {p, q, r, t} p = [u]) (hq : hits a b {p, q, r, t} q = [])
    (hr : hits a b {p, q, r, t} r = []) (ht : hits a b {p, q, r, t} t = []) :
    nxt a b {p, q, r, t} = {p + u, q, r, t} := by
  simp only [nxt, Finset.image_insert, Finset.image_singleton, step1, hp, hq, hr, ht]

/-- The L, enabled robot first. -/
def lfI0 (a s : ℤ) : Finset (ℤ × ℤ) := {(a - 2, s), (a - 3, s), (a - 1, s), (a - 3, s - 1)}

/-- After the first move of the lap start. -/
def lfI1 (a s : ℤ) : Finset (ℤ × ℤ) := {(a - 3, s), (a - 2, s - 1), (a - 1, s), (a - 3, s - 1)}

/-- After the second move of the lap start. -/
def lfI2 (a s : ℤ) : Finset (ℤ × ℤ) := {(a - 3, s - 1), (a - 4, s), (a - 2, s - 1), (a - 1, s)}

/-- After the third move of the lap start. -/
def lfI3 (a s : ℤ) : Finset (ℤ × ℤ) := {(a - 2, s - 1), (a - 4, s), (a - 4, s - 1), (a - 1, s)}

/-- Two parameter tuples whose lap starts see the same walls. -/
def SimI (a b : ℕ) (s : ℤ) (a' b' : ℕ) (s' : ℤ) : Prop :=
  5 ≤ a ∧ 3 ≤ s ∧ s + 2 ≤ (b : ℤ) ∧ 5 ≤ a' ∧ 3 ≤ s' ∧ s' + 2 ≤ (b' : ℤ) ∧
  (a = 5 ∧ a' = 5 ∨ a = 6 ∧ a' = 6 ∨ 7 ≤ a ∧ 7 ≤ a') ∧
  (s + 2 = b ∧ s' + 2 = b' ∨ s + 3 ≤ b ∧ s' + 3 ≤ b')

/-- The enabled directions of the sixteen robot positions of the lap start. -/
def HVI (a b : ℕ) (s : ℤ) : Prop :=
  (hits a b (lfI0 a s) ((a : ℤ) - 2, s) = [(0, -1)] ∧
    hits a b (lfI0 a s) ((a : ℤ) - 3, s) = [] ∧
    hits a b (lfI0 a s) ((a : ℤ) - 1, s) = [] ∧
    hits a b (lfI0 a s) ((a : ℤ) - 3, s - 1) = []) ∧
  (hits a b (lfI1 a s) ((a : ℤ) - 3, s) = [(-1, 0)] ∧
    hits a b (lfI1 a s) ((a : ℤ) - 2, s - 1) = [] ∧
    hits a b (lfI1 a s) ((a : ℤ) - 1, s) = [] ∧
    hits a b (lfI1 a s) ((a : ℤ) - 3, s - 1) = []) ∧
  (hits a b (lfI2 a s) ((a : ℤ) - 3, s - 1) = [(-1, 0)] ∧
    hits a b (lfI2 a s) ((a : ℤ) - 4, s) = [] ∧
    hits a b (lfI2 a s) ((a : ℤ) - 2, s - 1) = [] ∧
    hits a b (lfI2 a s) ((a : ℤ) - 1, s) = []) ∧
  (hits a b (lfI3 a s) ((a : ℤ) - 2, s - 1) = [(-1, 0)] ∧
    hits a b (lfI3 a s) ((a : ℤ) - 4, s) = [] ∧
    hits a b (lfI3 a s) ((a : ℤ) - 4, s - 1) = [] ∧
    hits a b (lfI3 a s) ((a : ℤ) - 1, s) = [])

theorem hitsI_tr1 {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ}
    (hS : SimI a b s a' b' s') :
    hits a b (lfI0 a s) ((a : ℤ) - 2, s) = hits a' b' (lfI0 a' s') ((a' : ℤ) - 2, s') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  apply lf_hits_congr
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, lfI0, Finset.mem_insert, Finset.mem_singleton,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, add_zero,
    ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega
theorem hitsI_tr2 {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ}
    (hS : SimI a b s a' b' s') :
    hits a b (lfI0 a s) ((a : ℤ) - 3, s) = hits a' b' (lfI0 a' s') ((a' : ℤ) - 3, s') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  apply lf_hits_congr
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, lfI0, Finset.mem_insert, Finset.mem_singleton,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, or_true, add_zero,
    ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega
theorem hitsI_tr3 {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ}
    (hS : SimI a b s a' b' s') :
    hits a b (lfI0 a s) ((a : ℤ) - 1, s) = hits a' b' (lfI0 a' s') ((a' : ℤ) - 1, s') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  apply lf_hits_congr
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, lfI0, Finset.mem_insert, Finset.mem_singleton,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, or_true, add_zero,
    ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega
theorem hitsI_tr4 {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ}
    (hS : SimI a b s a' b' s') :
    hits a b (lfI0 a s) ((a : ℤ) - 3, s - 1) = hits a' b' (lfI0 a' s') ((a' : ℤ) - 3, s' - 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  apply lf_hits_congr
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, lfI0, Finset.mem_insert, Finset.mem_singleton,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add, true_and, and_true, or_true, add_zero,
    ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega
theorem hitsI_tr5 {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ}
    (hS : SimI a b s a' b' s') :
    hits a b (lfI1 a s) ((a : ℤ) - 3, s) = hits a' b' (lfI1 a' s') ((a' : ℤ) - 3, s') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  apply lf_hits_congr
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, lfI1, Finset.mem_insert, Finset.mem_singleton,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, add_zero,
    ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega
theorem hitsI_tr6 {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ}
    (hS : SimI a b s a' b' s') :
    hits a b (lfI1 a s) ((a : ℤ) - 2, s - 1) = hits a' b' (lfI1 a' s') ((a' : ℤ) - 2, s' - 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  apply lf_hits_congr
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, lfI1, Finset.mem_insert, Finset.mem_singleton,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, or_true, add_zero,
    ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega
theorem hitsI_tr7 {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ}
    (hS : SimI a b s a' b' s') :
    hits a b (lfI1 a s) ((a : ℤ) - 1, s) = hits a' b' (lfI1 a' s') ((a' : ℤ) - 1, s') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  apply lf_hits_congr
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, lfI1, Finset.mem_insert, Finset.mem_singleton,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, or_true, add_zero,
    ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega
theorem hitsI_tr8 {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ}
    (hS : SimI a b s a' b' s') :
    hits a b (lfI1 a s) ((a : ℤ) - 3, s - 1) = hits a' b' (lfI1 a' s') ((a' : ℤ) - 3, s' - 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  apply lf_hits_congr
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, lfI1, Finset.mem_insert, Finset.mem_singleton,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add, true_and, and_true, or_true, add_zero,
    ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega
theorem hitsI_tr9 {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ}
    (hS : SimI a b s a' b' s') :
    hits a b (lfI2 a s) ((a : ℤ) - 3, s - 1) = hits a' b' (lfI2 a' s') ((a' : ℤ) - 3, s' - 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  apply lf_hits_congr
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, lfI2, Finset.mem_insert, Finset.mem_singleton,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, add_zero,
    ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega
theorem hitsI_tr10 {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ}
    (hS : SimI a b s a' b' s') :
    hits a b (lfI2 a s) ((a : ℤ) - 4, s) = hits a' b' (lfI2 a' s') ((a' : ℤ) - 4, s') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  apply lf_hits_congr
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, lfI2, Finset.mem_insert, Finset.mem_singleton,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, or_true, add_zero,
    ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega
theorem hitsI_tr11 {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ}
    (hS : SimI a b s a' b' s') :
    hits a b (lfI2 a s) ((a : ℤ) - 2, s - 1) = hits a' b' (lfI2 a' s') ((a' : ℤ) - 2, s' - 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  apply lf_hits_congr
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, lfI2, Finset.mem_insert, Finset.mem_singleton,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, or_true, add_zero,
    ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega
theorem hitsI_tr12 {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ}
    (hS : SimI a b s a' b' s') :
    hits a b (lfI2 a s) ((a : ℤ) - 1, s) = hits a' b' (lfI2 a' s') ((a' : ℤ) - 1, s') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  apply lf_hits_congr
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, lfI2, Finset.mem_insert, Finset.mem_singleton,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add, true_and, and_true, or_true, add_zero,
    ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega
theorem hitsI_tr13 {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ}
    (hS : SimI a b s a' b' s') :
    hits a b (lfI3 a s) ((a : ℤ) - 2, s - 1) = hits a' b' (lfI3 a' s') ((a' : ℤ) - 2, s' - 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  apply lf_hits_congr
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, lfI3, Finset.mem_insert, Finset.mem_singleton,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, add_zero,
    ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega
theorem hitsI_tr14 {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ}
    (hS : SimI a b s a' b' s') :
    hits a b (lfI3 a s) ((a : ℤ) - 4, s) = hits a' b' (lfI3 a' s') ((a' : ℤ) - 4, s') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  apply lf_hits_congr
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, lfI3, Finset.mem_insert, Finset.mem_singleton,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, or_true, add_zero,
    ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega
theorem hitsI_tr15 {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ}
    (hS : SimI a b s a' b' s') :
    hits a b (lfI3 a s) ((a : ℤ) - 4, s - 1) = hits a' b' (lfI3 a' s') ((a' : ℤ) - 4, s' - 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  apply lf_hits_congr
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, lfI3, Finset.mem_insert, Finset.mem_singleton,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, or_true, add_zero,
    ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega
theorem hitsI_tr16 {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ}
    (hS : SimI a b s a' b' s') :
    hits a b (lfI3 a s) ((a : ℤ) - 1, s) = hits a' b' (lfI3 a' s') ((a' : ℤ) - 1, s') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  apply lf_hits_congr
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, lfI3, Finset.mem_insert, Finset.mem_singleton,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add, true_and, and_true, or_true, add_zero,
    ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega

theorem hvI_transfer {a b : ℕ} {s : ℤ} {a' b' : ℕ} {s' : ℤ}
    (hS : SimI a b s a' b' s') (h : HVI a' b' s') : HVI a b s := by
  obtain ⟨⟨e1, e2, e3, e4⟩, ⟨e5, e6, e7, e8⟩, ⟨e9, e10, e11, e12⟩, ⟨e13, e14, e15, e16⟩⟩ := h
  exact ⟨⟨(hitsI_tr1 hS).trans e1, (hitsI_tr2 hS).trans e2, (hitsI_tr3 hS).trans e3, (hitsI_tr4 hS).trans e4⟩,
    ⟨(hitsI_tr5 hS).trans e5, (hitsI_tr6 hS).trans e6, (hitsI_tr7 hS).trans e7, (hitsI_tr8 hS).trans e8⟩,
    ⟨(hitsI_tr9 hS).trans e9, (hitsI_tr10 hS).trans e10, (hitsI_tr11 hS).trans e11, (hitsI_tr12 hS).trans e12⟩,
    ⟨(hitsI_tr13 hS).trans e13, (hitsI_tr14 hS).trans e14, (hitsI_tr15 hS).trans e15, (hitsI_tr16 hS).trans e16⟩⟩

theorem hvI_5_5_3 : HVI 5 5 3 := by
  unfold HVI lfI0 lfI1 lfI2 lfI3; decide

theorem hvI_5_6_3 : HVI 5 6 3 := by
  unfold HVI lfI0 lfI1 lfI2 lfI3; decide

theorem hvI_6_5_3 : HVI 6 5 3 := by
  unfold HVI lfI0 lfI1 lfI2 lfI3; decide

theorem hvI_6_6_3 : HVI 6 6 3 := by
  unfold HVI lfI0 lfI1 lfI2 lfI3; decide

theorem hvI_7_5_3 : HVI 7 5 3 := by
  unfold HVI lfI0 lfI1 lfI2 lfI3; decide

theorem hvI_7_6_3 : HVI 7 6 3 := by
  unfold HVI lfI0 lfI1 lfI2 lfI3; decide

theorem hvI (a b : ℕ) (s : ℤ) (ha : 5 ≤ a) (hs : 3 ≤ s) (hsb : s + 2 ≤ (b : ℤ)) :
    HVI a b s := by
  rcases (show a = 5 ∨ a = 6 ∨ 7 ≤ a by omega) with h1 | h1 | h1 <;>
  rcases (show s + 2 = b ∨ s + 3 ≤ b by omega) with h2 | h2
  · exact hvI_transfer (by unfold SimI; omega) hvI_5_5_3
  · exact hvI_transfer (by unfold SimI; omega) hvI_5_6_3
  · exact hvI_transfer (by unfold SimI; omega) hvI_6_5_3
  · exact hvI_transfer (by unfold SimI; omega) hvI_6_6_3
  · exact hvI_transfer (by unfold SimI; omega) hvI_7_5_3
  · exact hvI_transfer (by unfold SimI; omega) hvI_7_6_3

/-- The formation at `x + 1`, enabled robot first. -/
def lfT0 (a s x : ℤ) : Finset (ℤ × ℤ) := {(x + 1, s), (x + 1, s - 1), (x + 2, s - 1), (a - 1, s)}

/-- After the first move of the translation. -/
def lfT1 (a s x : ℤ) : Finset (ℤ × ℤ) := {(x + 1, s - 1), (x, s), (x + 2, s - 1), (a - 1, s)}

/-- After the second move of the translation. -/
def lfT2 (a s x : ℤ) : Finset (ℤ × ℤ) := {(x + 2, s - 1), (x, s), (x, s - 1), (a - 1, s)}

/-- Two parameter tuples whose translations see the same walls. -/
def SimT (a b : ℕ) (s x : ℤ) (a' b' : ℕ) (s' x' : ℤ) : Prop :=
  5 ≤ a ∧ 3 ≤ s ∧ s + 2 ≤ (b : ℤ) ∧ 0 ≤ x ∧ x + 5 ≤ (a : ℤ) ∧
  5 ≤ a' ∧ 3 ≤ s' ∧ s' + 2 ≤ (b' : ℤ) ∧ 0 ≤ x' ∧ x' + 5 ≤ (a' : ℤ) ∧
  (x = 0 ∧ x' = 0 ∨ x = 1 ∧ x' = 1 ∨ 2 ≤ x ∧ 2 ≤ x') ∧
  (s + 2 = b ∧ s' + 2 = b' ∨ s + 3 ≤ b ∧ s' + 3 ≤ b')

/-- The enabled directions of the twelve robot positions of the translation. -/
def HVT (a b : ℕ) (s x : ℤ) : Prop :=
  (hits a b (lfT0 a s x) (x + 1, s) = [(-1, 0)] ∧
    hits a b (lfT0 a s x) (x + 1, s - 1) = [] ∧
    hits a b (lfT0 a s x) (x + 2, s - 1) = [] ∧
    hits a b (lfT0 a s x) ((a : ℤ) - 1, s) = []) ∧
  (hits a b (lfT1 a s x) (x + 1, s - 1) = [(-1, 0)] ∧
    hits a b (lfT1 a s x) (x, s) = [] ∧
    hits a b (lfT1 a s x) (x + 2, s - 1) = [] ∧
    hits a b (lfT1 a s x) ((a : ℤ) - 1, s) = []) ∧
  (hits a b (lfT2 a s x) (x + 2, s - 1) = [(-1, 0)] ∧
    hits a b (lfT2 a s x) (x, s) = [] ∧
    hits a b (lfT2 a s x) (x, s - 1) = [] ∧
    hits a b (lfT2 a s x) ((a : ℤ) - 1, s) = [])

theorem hitsT_tr1 {a b : ℕ} {s x : ℤ} {a' b' : ℕ} {s' x' : ℤ}
    (hS : SimT a b s x a' b' s' x') :
    hits a b (lfT0 a s x) (x + 1, s) = hits a' b' (lfT0 a' s' x') (x' + 1, s') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hS
  apply lf_hits_congr
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, lfT0, Finset.mem_insert, Finset.mem_singleton,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, add_zero,
    ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega
theorem hitsT_tr2 {a b : ℕ} {s x : ℤ} {a' b' : ℕ} {s' x' : ℤ}
    (hS : SimT a b s x a' b' s' x') :
    hits a b (lfT0 a s x) (x + 1, s - 1) = hits a' b' (lfT0 a' s' x') (x' + 1, s' - 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hS
  apply lf_hits_congr
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, lfT0, Finset.mem_insert, Finset.mem_singleton,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, or_true, add_zero,
    ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega
theorem hitsT_tr3 {a b : ℕ} {s x : ℤ} {a' b' : ℕ} {s' x' : ℤ}
    (hS : SimT a b s x a' b' s' x') :
    hits a b (lfT0 a s x) (x + 2, s - 1) = hits a' b' (lfT0 a' s' x') (x' + 2, s' - 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hS
  apply lf_hits_congr
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, lfT0, Finset.mem_insert, Finset.mem_singleton,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, or_true, add_zero,
    ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega
theorem hitsT_tr4 {a b : ℕ} {s x : ℤ} {a' b' : ℕ} {s' x' : ℤ}
    (hS : SimT a b s x a' b' s' x') :
    hits a b (lfT0 a s x) ((a : ℤ) - 1, s) = hits a' b' (lfT0 a' s' x') ((a' : ℤ) - 1, s') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hS
  apply lf_hits_congr
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, lfT0, Finset.mem_insert, Finset.mem_singleton,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add, true_and, and_true, or_true, add_zero,
    ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega
theorem hitsT_tr5 {a b : ℕ} {s x : ℤ} {a' b' : ℕ} {s' x' : ℤ}
    (hS : SimT a b s x a' b' s' x') :
    hits a b (lfT1 a s x) (x + 1, s - 1) = hits a' b' (lfT1 a' s' x') (x' + 1, s' - 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hS
  apply lf_hits_congr
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, lfT1, Finset.mem_insert, Finset.mem_singleton,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, add_zero,
    ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega
theorem hitsT_tr6 {a b : ℕ} {s x : ℤ} {a' b' : ℕ} {s' x' : ℤ}
    (hS : SimT a b s x a' b' s' x') :
    hits a b (lfT1 a s x) (x, s) = hits a' b' (lfT1 a' s' x') (x', s') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hS
  apply lf_hits_congr
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, lfT1, Finset.mem_insert, Finset.mem_singleton,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, or_true, add_zero,
    ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega
theorem hitsT_tr7 {a b : ℕ} {s x : ℤ} {a' b' : ℕ} {s' x' : ℤ}
    (hS : SimT a b s x a' b' s' x') :
    hits a b (lfT1 a s x) (x + 2, s - 1) = hits a' b' (lfT1 a' s' x') (x' + 2, s' - 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hS
  apply lf_hits_congr
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, lfT1, Finset.mem_insert, Finset.mem_singleton,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, or_true, add_zero,
    ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega
theorem hitsT_tr8 {a b : ℕ} {s x : ℤ} {a' b' : ℕ} {s' x' : ℤ}
    (hS : SimT a b s x a' b' s' x') :
    hits a b (lfT1 a s x) ((a : ℤ) - 1, s) = hits a' b' (lfT1 a' s' x') ((a' : ℤ) - 1, s') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hS
  apply lf_hits_congr
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, lfT1, Finset.mem_insert, Finset.mem_singleton,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add, true_and, and_true, or_true, add_zero,
    ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega
theorem hitsT_tr9 {a b : ℕ} {s x : ℤ} {a' b' : ℕ} {s' x' : ℤ}
    (hS : SimT a b s x a' b' s' x') :
    hits a b (lfT2 a s x) (x + 2, s - 1) = hits a' b' (lfT2 a' s' x') (x' + 2, s' - 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hS
  apply lf_hits_congr
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, lfT2, Finset.mem_insert, Finset.mem_singleton,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, add_zero,
    ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega
theorem hitsT_tr10 {a b : ℕ} {s x : ℤ} {a' b' : ℕ} {s' x' : ℤ}
    (hS : SimT a b s x a' b' s' x') :
    hits a b (lfT2 a s x) (x, s) = hits a' b' (lfT2 a' s' x') (x', s') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hS
  apply lf_hits_congr
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, lfT2, Finset.mem_insert, Finset.mem_singleton,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, or_true, add_zero,
    ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega
theorem hitsT_tr11 {a b : ℕ} {s x : ℤ} {a' b' : ℕ} {s' x' : ℤ}
    (hS : SimT a b s x a' b' s' x') :
    hits a b (lfT2 a s x) (x, s - 1) = hits a' b' (lfT2 a' s' x') (x', s' - 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hS
  apply lf_hits_congr
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, lfT2, Finset.mem_insert, Finset.mem_singleton,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, or_true, add_zero,
    ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega
theorem hitsT_tr12 {a b : ℕ} {s x : ℤ} {a' b' : ℕ} {s' x' : ℤ}
    (hS : SimT a b s x a' b' s' x') :
    hits a b (lfT2 a s x) ((a : ℤ) - 1, s) = hits a' b' (lfT2 a' s' x') ((a' : ℤ) - 1, s') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hS
  apply lf_hits_congr
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, lfT2, Finset.mem_insert, Finset.mem_singleton,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add, true_and, and_true, or_true, add_zero,
    ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega

theorem hvT_transfer {a b : ℕ} {s x : ℤ} {a' b' : ℕ} {s' x' : ℤ}
    (hS : SimT a b s x a' b' s' x') (h : HVT a' b' s' x') : HVT a b s x := by
  obtain ⟨⟨e1, e2, e3, e4⟩, ⟨e5, e6, e7, e8⟩, ⟨e9, e10, e11, e12⟩⟩ := h
  exact ⟨⟨(hitsT_tr1 hS).trans e1, (hitsT_tr2 hS).trans e2, (hitsT_tr3 hS).trans e3, (hitsT_tr4 hS).trans e4⟩,
    ⟨(hitsT_tr5 hS).trans e5, (hitsT_tr6 hS).trans e6, (hitsT_tr7 hS).trans e7, (hitsT_tr8 hS).trans e8⟩,
    ⟨(hitsT_tr9 hS).trans e9, (hitsT_tr10 hS).trans e10, (hitsT_tr11 hS).trans e11, (hitsT_tr12 hS).trans e12⟩⟩

theorem hvT_5_5_3_0 : HVT 5 5 3 0 := by
  unfold HVT lfT0 lfT1 lfT2; decide

theorem hvT_5_6_3_0 : HVT 5 6 3 0 := by
  unfold HVT lfT0 lfT1 lfT2; decide

theorem hvT_6_5_3_1 : HVT 6 5 3 1 := by
  unfold HVT lfT0 lfT1 lfT2; decide

theorem hvT_6_6_3_1 : HVT 6 6 3 1 := by
  unfold HVT lfT0 lfT1 lfT2; decide

theorem hvT_7_5_3_2 : HVT 7 5 3 2 := by
  unfold HVT lfT0 lfT1 lfT2; decide

theorem hvT_7_6_3_2 : HVT 7 6 3 2 := by
  unfold HVT lfT0 lfT1 lfT2; decide

theorem hvT (a b : ℕ) (s : ℤ) (ha : 5 ≤ a) (hs : 3 ≤ s) (hsb : s + 2 ≤ (b : ℤ)) (x : ℤ)
    (hx : 0 ≤ x) (hxa : x + 5 ≤ (a : ℤ)) : HVT a b s x := by
  rcases (show x = 0 ∨ x = 1 ∨ 2 ≤ x by omega) with h1 | h1 | h1 <;>
  rcases (show s + 2 = b ∨ s + 3 ≤ b by omega) with h2 | h2
  · exact hvT_transfer (by unfold SimT; omega) hvT_5_5_3_0
  · exact hvT_transfer (by unfold SimT; omega) hvT_5_6_3_0
  · exact hvT_transfer (by unfold SimT; omega) hvT_6_5_3_1
  · exact hvT_transfer (by unfold SimT; omega) hvT_6_6_3_1
  · exact hvT_transfer (by unfold SimT; omega) hvT_7_5_3_2
  · exact hvT_transfer (by unfold SimT; omega) hvT_7_6_3_2

/-- Fig. 4 a)–b) and the following moves: from the L, four moves form the exploration formation
just left of the sentinel. -/
theorem a1_init (a b : ℕ) (s : ℤ) (ha : 5 ≤ a) (hs : 3 ≤ s) (hsb : s + 2 ≤ (b : ℤ)) :
    Reach a b (cfgL a s) 4 (cfgEL a s (a - 4)) := by
  obtain ⟨⟨e1, e2, e3, e4⟩, ⟨e5, e6, e7, e8⟩, ⟨e9, e10, e11, e12⟩, ⟨e13, e14, e15, e16⟩⟩ :=
    hvI a b s ha hs hsb
  have c0 : cfgL a s = lfI0 a s := by
    ext ⟨i, j⟩; simp only [cfgL, lfI0, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  rw [c0]
  unfold lfI0 at e1 e2 e3 e4
  unfold lfI1 at e5 e6 e7 e8
  unfold lfI2 at e9 e10 e11 e12
  unfold lfI3 at e13 e14 e15 e16
  refine lf_reach_succ (C1 := lfI1 a s) ?_ ?_ <| lf_reach_succ (C1 := lfI2 a s) ?_ ?_ <|
    lf_reach_succ (C1 := lfI3 a s) ?_ ?_ <|
    lf_reach_succ (C1 := cfgEL a s ((a : ℤ) - 4)) ?_ ?_ (lf_reach_zero _)
  · unfold lfI0
    refine lf_good_of ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ e1 e2 e3 e4 ?_ ?_ <;>
      simp only [ne_eq, inG, Prod.mk.injEq, Prod.mk_add_mk, Finset.mem_insert,
        Finset.mem_singleton] <;> omega
  · unfold lfI0
    rw [lf_nxt_of e1 e2 e3 e4]
    ext ⟨i, j⟩
    simp only [lfI1, Prod.mk_add_mk, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  · unfold lfI1
    refine lf_good_of ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ e5 e6 e7 e8 ?_ ?_ <;>
      simp only [ne_eq, inG, Prod.mk.injEq, Prod.mk_add_mk, Finset.mem_insert,
        Finset.mem_singleton] <;> omega
  · unfold lfI1
    rw [lf_nxt_of e5 e6 e7 e8]
    ext ⟨i, j⟩
    simp only [lfI2, Prod.mk_add_mk, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  · unfold lfI2
    refine lf_good_of ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ e9 e10 e11 e12 ?_ ?_ <;>
      simp only [ne_eq, inG, Prod.mk.injEq, Prod.mk_add_mk, Finset.mem_insert,
        Finset.mem_singleton] <;> omega
  · unfold lfI2
    rw [lf_nxt_of e9 e10 e11 e12]
    ext ⟨i, j⟩
    simp only [lfI3, Prod.mk_add_mk, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  · unfold lfI3
    refine lf_good_of ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ e13 e14 e15 e16 ?_ ?_ <;>
      simp only [ne_eq, inG, Prod.mk.injEq, Prod.mk_add_mk, Finset.mem_insert,
        Finset.mem_singleton] <;> omega
  · unfold lfI3
    rw [lf_nxt_of e13 e14 e15 e16]
    ext ⟨i, j⟩
    simp only [cfgEL, Prod.mk_add_mk, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega

/-- Fig. 4: three moves translate the exploration formation by one node toward the left wall. -/
theorem a1_transL (a b : ℕ) (s : ℤ) (ha : 5 ≤ a) (hs : 3 ≤ s) (hsb : s + 2 ≤ (b : ℤ)) (x : ℤ) (hx : 0 ≤ x) (hxa : x + 5 ≤ (a : ℤ)) :
    Reach a b (cfgEL a s (x + 1)) 3 (cfgEL a s x) := by
  obtain ⟨⟨e1, e2, e3, e4⟩, ⟨e5, e6, e7, e8⟩, ⟨e9, e10, e11, e12⟩⟩ :=
    hvT a b s ha hs hsb x hx hxa
  have c0 : cfgEL a s (x + 1) = lfT0 a s x := by
    ext ⟨i, j⟩; simp only [cfgEL, lfT0, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  rw [c0]
  unfold lfT0 at e1 e2 e3 e4
  unfold lfT1 at e5 e6 e7 e8
  unfold lfT2 at e9 e10 e11 e12
  refine lf_reach_succ (C1 := lfT1 a s x) ?_ ?_ <| lf_reach_succ (C1 := lfT2 a s x) ?_ ?_ <|
    lf_reach_succ (C1 := cfgEL a s x) ?_ ?_ (lf_reach_zero _)
  · unfold lfT0
    refine lf_good_of ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ e1 e2 e3 e4 ?_ ?_ <;>
      simp only [ne_eq, inG, Prod.mk.injEq, Prod.mk_add_mk, Finset.mem_insert,
        Finset.mem_singleton] <;> omega
  · unfold lfT0
    rw [lf_nxt_of e1 e2 e3 e4]
    ext ⟨i, j⟩
    simp only [lfT1, Prod.mk_add_mk, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  · unfold lfT1
    refine lf_good_of ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ e5 e6 e7 e8 ?_ ?_ <;>
      simp only [ne_eq, inG, Prod.mk.injEq, Prod.mk_add_mk, Finset.mem_insert,
        Finset.mem_singleton] <;> omega
  · unfold lfT1
    rw [lf_nxt_of e5 e6 e7 e8]
    ext ⟨i, j⟩
    simp only [lfT2, Prod.mk_add_mk, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  · unfold lfT2
    refine lf_good_of ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ e9 e10 e11 e12 ?_ ?_ <;>
      simp only [ne_eq, inG, Prod.mk.injEq, Prod.mk_add_mk, Finset.mem_insert,
        Finset.mem_singleton] <;> omega
  · unfold lfT2
    rw [lf_nxt_of e9 e10 e11 e12]
    ext ⟨i, j⟩
    simp only [cfgEL, Prod.mk_add_mk, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega

end A1W

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2
