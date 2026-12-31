module

public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A1Wide.Defs
public import MobilityMatters.Survey.ExplorationLuminous.Shared.DupLfReachSucc

@[expose] public section

/-! Bramas2026AsyncGrid §4.1: the translation of the formation back toward the sentinel (rows `s - 1` and `s - 2`). -/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2

namespace A1W

open MobilityMatters.Assemble.GridEgo

/-- Every offset at distance at most two is one of the 13 cells of `ball2`. -/
theorem mem_ball2_of_mNorm {d : ℤ × ℤ} (hd : mNorm d ≤ 2) : d ∈ ball2 := by
  obtain ⟨x, y⟩ := d
  simp only [mNorm] at hd
  have hx : x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by omega
  have hy : y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 := by omega
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;>
    first | (exfalso; revert hd; decide) | decide

/-- Two robots with the same window on `ball2` are enabled in the same directions. -/
theorem hits_congr_ball {a b a' b' : ℕ} {C C' : Finset (ℤ × ℤ)} {p p' : ℤ × ℤ}
    (h : ∀ d ∈ ball2, win a b C p d = win a' b' C' p' d) :
    hits a b C p = hits a' b' C' p' := by
  unfold hits
  exact List.filter_congr
    (fun u _ => ruleHit_congr _ _ (fun d hd => h d (mem_ball2_of_mNorm hd)) u)

theorem reach_zero {a b : ℕ} (C : Finset (ℤ × ℤ)) : Reach a b C 0 C :=
  ⟨fun _ h => absurd h (Nat.not_lt_zero _), rfl⟩

/-- One move of the enabled robot `p`. -/
theorem nxt_of {a b : ℕ} {p q r t u : ℤ × ℤ}
    (hp : hits a b {p, q, r, t} p = [u]) (hq : hits a b {p, q, r, t} q = [])
    (hr : hits a b {p, q, r, t} r = []) (ht : hits a b {p, q, r, t} t = []) :
    nxt a b {p, q, r, t} = {p + u, q, r, t} := by
  simp only [nxt, Finset.image_insert, Finset.image_singleton, step1, hp, hq, hr, ht]

/-- After the first move. -/
def cR1 (a s x : ℤ) : Finset (ℤ × ℤ) := {(x, s - 1), (x + 1, s - 1), (x + 2, s - 2), (a - 1, s)}

/-- After the second move. -/
def cR2 (a s x : ℤ) : Finset (ℤ × ℤ) := {(x, s - 1), (x + 2, s - 1), (x + 2, s - 2), (a - 1, s)}

/-- Two parameter tuples whose formations see the same walls. -/
def SimR (a b : ℕ) (s x : ℤ) (a' b' : ℕ) (s' x' : ℤ) : Prop :=
  5 ≤ a ∧ 3 ≤ s ∧ s + 2 ≤ (b : ℤ) ∧ 1 ≤ x ∧ x + 4 ≤ (a : ℤ) ∧
  5 ≤ a' ∧ 3 ≤ s' ∧ s' + 2 ≤ (b' : ℤ) ∧ 1 ≤ x' ∧ x' + 4 ≤ (a' : ℤ) ∧
  (x = 1 ↔ x' = 1) ∧ (x + 4 = a ↔ x' + 4 = a') ∧ (s = 3 ↔ s' = 3) ∧ (s + 2 = b ↔ s' + 2 = b')

/-- The enabled directions of the twelve robot positions of the three moves. -/
def HVR (a b : ℕ) (s x : ℤ) : Prop :=
  (hits a b (cfgER a s x) (x + 1, s - 2) = [(1, 0)] ∧
    hits a b (cfgER a s x) (x, s - 1) = [] ∧
    hits a b (cfgER a s x) (x + 1, s - 1) = [] ∧
    hits a b (cfgER a s x) ((a : ℤ) - 1, s) = []) ∧
  (hits a b (cR1 a s x) (x + 1, s - 1) = [(1, 0)] ∧
    hits a b (cR1 a s x) (x, s - 1) = [] ∧
    hits a b (cR1 a s x) (x + 2, s - 2) = [] ∧
    hits a b (cR1 a s x) ((a : ℤ) - 1, s) = []) ∧
  (hits a b (cR2 a s x) (x, s - 1) = [(1, 0)] ∧
    hits a b (cR2 a s x) (x + 2, s - 1) = [] ∧
    hits a b (cR2 a s x) (x + 2, s - 2) = [] ∧
    hits a b (cR2 a s x) ((a : ℤ) - 1, s) = [])

theorem hitsR_tr1 {a b : ℕ} {s x : ℤ} {a' b' : ℕ} {s' x' : ℤ}
    (hS : SimR a b s x a' b' s' x') :
    hits a b (cfgER a s x) (x + 1, s - 2) = hits a' b' (cfgER a' s' x') (x' + 1, s' - 2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hS
  apply hits_congr_ball
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, cfgER, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, or_true, add_zero, ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega

theorem hitsR_tr2 {a b : ℕ} {s x : ℤ} {a' b' : ℕ} {s' x' : ℤ}
    (hS : SimR a b s x a' b' s' x') :
    hits a b (cfgER a s x) (x, s - 1) = hits a' b' (cfgER a' s' x') (x', s' - 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hS
  apply hits_congr_ball
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, cfgER, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, or_true, add_zero, ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega

theorem hitsR_tr3 {a b : ℕ} {s x : ℤ} {a' b' : ℕ} {s' x' : ℤ}
    (hS : SimR a b s x a' b' s' x') :
    hits a b (cfgER a s x) (x + 1, s - 1) = hits a' b' (cfgER a' s' x') (x' + 1, s' - 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hS
  apply hits_congr_ball
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, cfgER, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, or_true, add_zero, ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega

theorem hitsR_tr4 {a b : ℕ} {s x : ℤ} {a' b' : ℕ} {s' x' : ℤ}
    (hS : SimR a b s x a' b' s' x') :
    hits a b (cfgER a s x) ((a : ℤ) - 1, s) = hits a' b' (cfgER a' s' x') ((a' : ℤ) - 1, s') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hS
  apply hits_congr_ball
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, cfgER, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, true_and, and_true, or_true, add_zero, ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega

theorem hitsR_tr5 {a b : ℕ} {s x : ℤ} {a' b' : ℕ} {s' x' : ℤ}
    (hS : SimR a b s x a' b' s' x') :
    hits a b (cR1 a s x) (x + 1, s - 1) = hits a' b' (cR1 a' s' x') (x' + 1, s' - 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hS
  apply hits_congr_ball
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, cR1, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, or_true, add_zero, ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega

theorem hitsR_tr6 {a b : ℕ} {s x : ℤ} {a' b' : ℕ} {s' x' : ℤ}
    (hS : SimR a b s x a' b' s' x') :
    hits a b (cR1 a s x) (x, s - 1) = hits a' b' (cR1 a' s' x') (x', s' - 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hS
  apply hits_congr_ball
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, cR1, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, or_true, add_zero, ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega

theorem hitsR_tr7 {a b : ℕ} {s x : ℤ} {a' b' : ℕ} {s' x' : ℤ}
    (hS : SimR a b s x a' b' s' x') :
    hits a b (cR1 a s x) (x + 2, s - 2) = hits a' b' (cR1 a' s' x') (x' + 2, s' - 2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hS
  apply hits_congr_ball
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, cR1, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, or_true, add_zero, ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega

theorem hitsR_tr8 {a b : ℕ} {s x : ℤ} {a' b' : ℕ} {s' x' : ℤ}
    (hS : SimR a b s x a' b' s' x') :
    hits a b (cR1 a s x) ((a : ℤ) - 1, s) = hits a' b' (cR1 a' s' x') ((a' : ℤ) - 1, s') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hS
  apply hits_congr_ball
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, cR1, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, true_and, and_true, or_true, add_zero, ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega

theorem hitsR_tr9 {a b : ℕ} {s x : ℤ} {a' b' : ℕ} {s' x' : ℤ}
    (hS : SimR a b s x a' b' s' x') :
    hits a b (cR2 a s x) (x, s - 1) = hits a' b' (cR2 a' s' x') (x', s' - 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hS
  apply hits_congr_ball
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, cR2, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, or_true, add_zero, ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega

theorem hitsR_tr10 {a b : ℕ} {s x : ℤ} {a' b' : ℕ} {s' x' : ℤ}
    (hS : SimR a b s x a' b' s' x') :
    hits a b (cR2 a s x) (x + 2, s - 1) = hits a' b' (cR2 a' s' x') (x' + 2, s' - 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hS
  apply hits_congr_ball
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, cR2, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, or_true, add_zero, ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega

theorem hitsR_tr11 {a b : ℕ} {s x : ℤ} {a' b' : ℕ} {s' x' : ℤ}
    (hS : SimR a b s x a' b' s' x') :
    hits a b (cR2 a s x) (x + 2, s - 2) = hits a' b' (cR2 a' s' x') (x' + 2, s' - 2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hS
  apply hits_congr_ball
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, cR2, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, true_and, and_true, true_or, or_true, add_zero, ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega

theorem hitsR_tr12 {a b : ℕ} {s x : ℤ} {a' b' : ℕ} {s' x' : ℤ}
    (hS : SimR a b s x a' b' s' x') :
    hits a b (cR2 a s x) ((a : ℤ) - 1, s) = hits a' b' (cR2 a' s' x') ((a' : ℤ) - 1, s') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hS
  apply hits_congr_ball
  intro d hd
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [win, inG, cR2, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, true_and, and_true, or_true, add_zero, ↓reduceIte] <;>
  split_ifs <;> first | rfl | omega

theorem hvR_transfer {a b : ℕ} {s x : ℤ} {a' b' : ℕ} {s' x' : ℤ}
    (hS : SimR a b s x a' b' s' x') (h : HVR a' b' s' x') : HVR a b s x := by
  obtain ⟨⟨e1, e2, e3, e4⟩, ⟨e5, e6, e7, e8⟩, ⟨e9, e10, e11, e12⟩⟩ := h
  exact ⟨⟨(hitsR_tr1 hS).trans e1, (hitsR_tr2 hS).trans e2, (hitsR_tr3 hS).trans e3, (hitsR_tr4 hS).trans e4⟩,
    ⟨(hitsR_tr5 hS).trans e5, (hitsR_tr6 hS).trans e6, (hitsR_tr7 hS).trans e7, (hitsR_tr8 hS).trans e8⟩,
    ⟨(hitsR_tr9 hS).trans e9, (hitsR_tr10 hS).trans e10, (hitsR_tr11 hS).trans e11, (hitsR_tr12 hS).trans e12⟩⟩

theorem hvR_5_5_3_1 : HVR 5 5 3 1 := by
  unfold HVR cR1 cR2; decide

theorem hvR_5_6_3_1 : HVR 5 6 3 1 := by
  unfold HVR cR1 cR2; decide

theorem hvR_5_6_4_1 : HVR 5 6 4 1 := by
  unfold HVR cR1 cR2; decide

theorem hvR_5_7_4_1 : HVR 5 7 4 1 := by
  unfold HVR cR1 cR2; decide

theorem hvR_6_5_3_1 : HVR 6 5 3 1 := by
  unfold HVR cR1 cR2; decide

theorem hvR_6_6_3_1 : HVR 6 6 3 1 := by
  unfold HVR cR1 cR2; decide

theorem hvR_6_6_4_1 : HVR 6 6 4 1 := by
  unfold HVR cR1 cR2; decide

theorem hvR_6_7_4_1 : HVR 6 7 4 1 := by
  unfold HVR cR1 cR2; decide

theorem hvR_6_5_3_2 : HVR 6 5 3 2 := by
  unfold HVR cR1 cR2; decide

theorem hvR_6_6_3_2 : HVR 6 6 3 2 := by
  unfold HVR cR1 cR2; decide

theorem hvR_6_6_4_2 : HVR 6 6 4 2 := by
  unfold HVR cR1 cR2; decide

theorem hvR_6_7_4_2 : HVR 6 7 4 2 := by
  unfold HVR cR1 cR2; decide

theorem hvR_7_5_3_2 : HVR 7 5 3 2 := by
  unfold HVR cR1 cR2; decide

theorem hvR_7_6_3_2 : HVR 7 6 3 2 := by
  unfold HVR cR1 cR2; decide

theorem hvR_7_6_4_2 : HVR 7 6 4 2 := by
  unfold HVR cR1 cR2; decide

theorem hvR_7_7_4_2 : HVR 7 7 4 2 := by
  unfold HVR cR1 cR2; decide

theorem hvR (a b : ℕ) (s : ℤ) (ha : 5 ≤ a) (hs : 3 ≤ s) (hsb : s + 2 ≤ (b : ℤ)) (x : ℤ)
    (hx : 1 ≤ x) (hxa : x + 4 ≤ (a : ℤ)) : HVR a b s x := by
  rcases (show x = 1 ∨ 2 ≤ x by omega) with h1 | h1 <;>
  rcases (show x + 4 = a ∨ x + 5 ≤ a by omega) with h2 | h2 <;>
  rcases (show s = 3 ∨ 4 ≤ s by omega) with h3 | h3 <;>
  rcases (show s + 2 = b ∨ s + 3 ≤ b by omega) with h4 | h4
  · exact hvR_transfer (by unfold SimR; omega) hvR_5_5_3_1
  · exact hvR_transfer (by unfold SimR; omega) hvR_5_6_3_1
  · exact hvR_transfer (by unfold SimR; omega) hvR_5_6_4_1
  · exact hvR_transfer (by unfold SimR; omega) hvR_5_7_4_1
  · exact hvR_transfer (by unfold SimR; omega) hvR_6_5_3_1
  · exact hvR_transfer (by unfold SimR; omega) hvR_6_6_3_1
  · exact hvR_transfer (by unfold SimR; omega) hvR_6_6_4_1
  · exact hvR_transfer (by unfold SimR; omega) hvR_6_7_4_1
  · exact hvR_transfer (by unfold SimR; omega) hvR_6_5_3_2
  · exact hvR_transfer (by unfold SimR; omega) hvR_6_6_3_2
  · exact hvR_transfer (by unfold SimR; omega) hvR_6_6_4_2
  · exact hvR_transfer (by unfold SimR; omega) hvR_6_7_4_2
  · exact hvR_transfer (by unfold SimR; omega) hvR_7_5_3_2
  · exact hvR_transfer (by unfold SimR; omega) hvR_7_6_3_2
  · exact hvR_transfer (by unfold SimR; omega) hvR_7_6_4_2
  · exact hvR_transfer (by unfold SimR; omega) hvR_7_7_4_2

/-- Three moves translate the returning formation by one node toward the sentinel. -/
theorem a1_transR (a b : ℕ) (s : ℤ) (ha : 5 ≤ a) (hs : 3 ≤ s) (hsb : s + 2 ≤ (b : ℤ)) (x : ℤ) (hx : 1 ≤ x) (hxa : x + 4 ≤ (a : ℤ)) :
    Reach a b (cfgER a s x) 3 (cfgER a s (x + 1)) := by
  obtain ⟨⟨e1, e2, e3, e4⟩, ⟨e5, e6, e7, e8⟩, ⟨e9, e10, e11, e12⟩⟩ :=
    hvR a b s ha hs hsb x hx hxa
  have c0 : cfgER a s x = {(x + 1, s - 2), (x, s - 1), (x + 1, s - 1), ((a : ℤ) - 1, s)} := by
    ext ⟨i, j⟩; simp only [cfgER, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  have c1 : cR1 a s x = {(x + 1, s - 1), (x, s - 1), (x + 2, s - 2), ((a : ℤ) - 1, s)} := by
    ext ⟨i, j⟩; simp only [cR1, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  have c2 : cR2 a s x = {(x, s - 1), (x + 2, s - 1), (x + 2, s - 2), ((a : ℤ) - 1, s)} := rfl
  rw [c0] at e1 e2 e3 e4
  rw [c1] at e5 e6 e7 e8
  rw [c2] at e9 e10 e11 e12
  refine reach_succ (C1 := cR1 a s x) ?_ ?_ <| reach_succ (C1 := cR2 a s x) ?_ ?_ <|
    reach_succ (C1 := cfgER a s (x + 1)) ?_ ?_ (reach_zero _)
  · rw [c0]
    refine good_of ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ e1 e2 e3 e4 ?_ ?_ <;>
      simp only [ne_eq, inG, Prod.mk.injEq, Prod.mk_add_mk, Finset.mem_insert,
        Finset.mem_singleton] <;> omega
  · rw [c0, nxt_of e1 e2 e3 e4]
    ext ⟨i, j⟩
    simp only [cR1, Prod.mk_add_mk, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  · rw [c1]
    refine good_of ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ e5 e6 e7 e8 ?_ ?_ <;>
      simp only [ne_eq, inG, Prod.mk.injEq, Prod.mk_add_mk, Finset.mem_insert,
        Finset.mem_singleton] <;> omega
  · rw [c1, nxt_of e5 e6 e7 e8]
    ext ⟨i, j⟩
    simp only [cR2, Prod.mk_add_mk, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  · rw [c2]
    refine good_of ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ e9 e10 e11 e12 ?_ ?_ <;>
      simp only [ne_eq, inG, Prod.mk.injEq, Prod.mk_add_mk, Finset.mem_insert,
        Finset.mem_singleton] <;> omega
  · rw [c2, nxt_of e9 e10 e11 e12]
    ext ⟨i, j⟩
    simp only [cfgER, Prod.mk_add_mk, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega


end A1W

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2
