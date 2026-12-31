module

public import MobilityMatters.Survey.ExplorationLuminous.GridRauchPeriod

@[expose] public section

/-!
# [Rauch2021Chirality], the thin grids: a leader and a tower

On the grids with `a ≤ 2` or `b ≤ 2` the program uses `thinRules`: the leader `F` moves away from
the tower `L L` behind it (straight on; round a corner; back over the tower at the end of a path)
and the tower moves onto the leader's node.  On a `2 × b` grid the pair runs round the boundary
cycle, which holds every node (`cyc_period`); on a `1 × b` grid it bounces between the ends
(`path_period`).  The `a × 2` and `a × 1` grids are the turned ones (`isoC`, `isoP`).

`search/grid-rauch/VONE33.md` §5 proposed `TRAIN` and `PATH` for these grids.  `PATH` needs a
robot in a tower to know its own colour, which the engine does not give (a robot reads only the
multiset of its node), so we use this one rule set for all thin grids instead.  It was checked
with the simulator of `search/grid-rauch` on every grid with `min (a, b) ≤ 2` and the other side
up to 64 (every state's successors under all frames; 0 failures).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridRauch

open MobilityMatters.Graphs MobilityMatters.Common MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Assemble.GridEgo Cell

theorem bw_True : bw True = true := rfl
theorem bw_False : bw False = false := rfl

/-- `robot_tac`, with the walls that `simp` decides on its own. -/
macro "robot_tac'" : tactic => `(tactic| (
    rw [outs_rel]
    simp (disch := omega) only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Prod.mk_sub_mk, near_00, near_U, near_L, near_D, near_R, near_far, wl_eq, bw_t, bw_f,
      relCode_far, relCode_far1, bw_True, bw_False]
    exact outs_check _ (by decide)))

/-- The thin rule table. -/
abbrev TR := thinRules

/-- The leader `F` on `p`, the tower `L L` on `q`. -/
def Fc (p q : ℤ × ℤ) : Multiset Ent := {(p, cF), (q, cL), (q, cL)}

section steps
variable {a b : ℕ} {S' : Multiset Ent}

/-- One step of the pair: the leader moves by `u`, the tower by `v`. -/
theorem pair_step {p q u v p' q' : ℤ × ℤ} (h : AStep TR a b (Fc p q) S')
    (h1 : ∀ o ∈ outs TR a b (Fc p q) p, ∃ w ∈ [(u, cF)], o = (p + w.1, w.2))
    (h2 : ∀ o ∈ outs TR a b (Fc p q) q, ∃ w ∈ [(v, cL)], o = (q + w.1, w.2))
    (hp : p + u = p') (hq : q + v = q') : S' = Fc p' q' := by
  obtain ⟨v1, h1', v2, h2', v3, h3', rfl⟩ := step3 [(u, cF)] [(v, cL)] [(v, cL)] h h1 h2 h2
  simp only [List.mem_singleton] at h1' h2' h3'; subst h1' h2' h3'
  simp only [Fc, hp, hq]

/-! ### The cycle of a `2 × b` grid -/

theorem cyc_top {y : ℤ} (ha : a = 2) (hy : 1 ≤ y) (hy' : y + 2 ≤ b)
    (h : AStep TR a b (Fc (0, y) (0, y - 1)) S') : S' = Fc (0, y + 1) (0, y) := by
  rcases (show y = 1 ∨ 2 ≤ y by omega) with h0 | h0 <;>
  exact pair_step (u := (0, 1)) (v := (0, 1)) h (by unfold Fc; robot_tac') (by unfold Fc; robot_tac')
    (by ext <;> simp) (by ext <;> simp)

theorem cyc_tr (ha : a = 2) (hb : 2 ≤ b)
    (h : AStep TR a b (Fc (0, (b : ℤ) - 1) (0, (b : ℤ) - 2)) S') :
    S' = Fc (1, (b : ℤ) - 1) (0, (b : ℤ) - 1) := by
  rcases (show b = 2 ∨ 3 ≤ b by omega) with h0 | h0 <;>
  exact pair_step (u := (1, 0)) (v := (0, 1)) h (by unfold Fc; robot_tac') (by unfold Fc; robot_tac')
    (by ext <;> simp) (by ext <;> simp; ring)

theorem cyc_rd (ha : a = 2) (hb : 2 ≤ b)
    (h : AStep TR a b (Fc (1, (b : ℤ) - 1) (0, (b : ℤ) - 1)) S') :
    S' = Fc (1, (b : ℤ) - 2) (1, (b : ℤ) - 1) :=
  pair_step (u := (0, -1)) (v := (1, 0)) h (by unfold Fc; robot_tac') (by unfold Fc; robot_tac')
    (by ext <;> simp; ring) (by ext <;> simp)

theorem cyc_bot {y : ℤ} (ha : a = 2) (hy : 1 ≤ y) (hy' : y + 2 ≤ b)
    (h : AStep TR a b (Fc (1, y) (1, y + 1)) S') : S' = Fc (1, y - 1) (1, y) := by
  rcases (show y + 2 = b ∨ y + 3 ≤ b by omega) with h0 | h0 <;>
  exact pair_step (u := (0, -1)) (v := (0, -1)) h (by unfold Fc; robot_tac') (by unfold Fc; robot_tac')
    (by ext <;> simp; ring) (by ext <;> simp)

theorem cyc_bl (ha : a = 2) (hb : 2 ≤ b) (h : AStep TR a b (Fc (1, 0) (1, 1)) S') :
    S' = Fc (0, 0) (1, 0) := by
  rcases (show b = 2 ∨ 3 ≤ b by omega) with h0 | h0 <;>
  exact pair_step (u := (-1, 0)) (v := (0, -1)) h (by unfold Fc; robot_tac') (by unfold Fc; robot_tac')
    (by ext <;> simp) (by ext <;> simp)

theorem cyc_lu (ha : a = 2) (hb : 2 ≤ b) (h : AStep TR a b (Fc (0, 0) (1, 0)) S') :
    S' = Fc (0, 1) (0, 0) :=
  pair_step (u := (0, 1)) (v := (-1, 0)) h (by unfold Fc; robot_tac') (by unfold Fc; robot_tac')
    (by ext <;> simp) (by ext <;> simp)

/-! ### The path `1 × b` -/

theorem path_r {y : ℤ} (ha : a = 1) (hy : 1 ≤ y) (hy' : y + 2 ≤ b)
    (h : AStep TR a b (Fc (0, y) (0, y - 1)) S') : S' = Fc (0, y + 1) (0, y) := by
  rcases (show y = 1 ∨ 2 ≤ y by omega) with h0 | h0 <;>
  exact pair_step (u := (0, 1)) (v := (0, 1)) h (by unfold Fc; robot_tac') (by unfold Fc; robot_tac')
    (by ext <;> simp) (by ext <;> simp)

theorem path_re (ha : a = 1) (hb : 2 ≤ b)
    (h : AStep TR a b (Fc (0, (b : ℤ) - 1) (0, (b : ℤ) - 2)) S') :
    S' = Fc (0, (b : ℤ) - 2) (0, (b : ℤ) - 1) := by
  rcases (show b = 2 ∨ 3 ≤ b by omega) with h0 | h0 <;>
  exact pair_step (u := (0, -1)) (v := (0, 1)) h (by unfold Fc; robot_tac') (by unfold Fc; robot_tac')
    (by ext <;> simp; ring) (by ext <;> simp; ring)

theorem path_l {y : ℤ} (ha : a = 1) (hy : 1 ≤ y) (hy' : y + 2 ≤ b)
    (h : AStep TR a b (Fc (0, y) (0, y + 1)) S') : S' = Fc (0, y - 1) (0, y) := by
  rcases (show y + 2 = b ∨ y + 3 ≤ b by omega) with h0 | h0 <;>
  exact pair_step (u := (0, -1)) (v := (0, -1)) h (by unfold Fc; robot_tac') (by unfold Fc; robot_tac')
    (by ext <;> simp; ring) (by ext <;> simp)

theorem path_le (ha : a = 1) (hb : 2 ≤ b) (h : AStep TR a b (Fc (0, 0) (0, 1)) S') :
    S' = Fc (0, 1) (0, 0) := by
  rcases (show b = 2 ∨ 3 ≤ b by omega) with h0 | h0 <;>
  exact pair_step (u := (0, 1)) (v := (0, -1)) h (by unfold Fc; robot_tac') (by unfold Fc; robot_tac')
    (by ext <;> simp) (by ext <;> simp)

end steps

/-! ### Runs -/

theorem run_nextG {rs : List Rule} {a b : ℕ} {π : ℕ → Multiset Ent} (hπ : IsRun rs a b π) {t : ℕ}
    {S T : Multiset Ent} (h0 : π t = S) (hs : ∀ S', AStep rs a b S S' → S' = T) : π (t + 1) = T := by
  have h := hπ t
  rw [h0] at h
  exact hs _ h

/-- **A periodic run visits every node for ever.** -/
theorem forever_of {π : ℕ → Multiset Ent} {S0 : Multiset Ent} {P : ℕ} (hP : 1 ≤ P)
    {Q : ℤ × ℤ → Prop}
    (hper : ∀ s, π s = S0 → π (s + P) = S0 ∧ ∀ q, Q q → ∃ k ≤ P, Occ (π (s + k)) q)
    {t0 : ℕ} (h0 : π t0 = S0) (q : ℤ × ℤ) (hq : Q q) (T : ℕ) : ∃ t ≥ T, Occ (π t) q := by
  have hn : ∀ n : ℕ, π (t0 + n * P) = S0 := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      rw [show t0 + (n + 1) * P = t0 + n * P + P by ring]
      exact (hper _ ih).1
  obtain ⟨k, -, hk⟩ := (hper _ (hn T)).2 q hq
  refine ⟨t0 + T * P + k, ?_, hk⟩
  have : T ≤ T * P := Nat.le_mul_of_pos_right T hP
  omega

theorem occF {p q r : ℤ × ℤ} (h : p = r) : Occ (Fc p q) r := occ1 h

section cycle
variable {a b : ℕ} {π : ℕ → Multiset Ent} (hπ : IsRun TR a b π) (ha : a = 2) (hb : 2 ≤ b)
include hπ ha hb

omit hb in
theorem cyc_top_iter {t : ℕ} (h0 : π t = Fc (0, 1) (0, 0)) :
    ∀ k : ℕ, k + 2 ≤ b → π (t + k) = Fc (0, (k : ℤ) + 1) (0, k)
  | 0, _ => by simpa using h0
  | k + 1, hk => by
    have ih := cyc_top_iter h0 k (by omega)
    have h1 : π (t + k) = Fc (0, (k : ℤ) + 1) (0, (k : ℤ) + 1 - 1) := by rw [ih]; simp
    rw [← add_assoc, run_nextG hπ h1 (fun S' h => cyc_top ha (by omega) (by omega) h)]
    push_cast; ring_nf

omit hb in
theorem cyc_bot_iter {s : ℕ} (h0 : π s = Fc (1, (b : ℤ) - 2) (1, (b : ℤ) - 1)) :
    ∀ j : ℕ, j + 2 ≤ b → π (s + j) = Fc (1, (b : ℤ) - 2 - j) (1, (b : ℤ) - 1 - j)
  | 0, _ => by simpa using h0
  | j + 1, hj => by
    have ih := cyc_bot_iter h0 j (by omega)
    have h1 : π (s + j) = Fc (1, (b : ℤ) - 2 - j) (1, ((b : ℤ) - 2 - j) + 1) := by rw [ih]; ring_nf
    rw [← add_assoc, run_nextG hπ h1 (fun S' h => cyc_bot ha (by omega) (by omega) h)]
    push_cast; ring_nf

/-- **The cycle of a `2 × b` grid**: back after `2b` rounds, every node visited. -/
theorem cyc_period {t : ℕ} (h0 : π t = Fc (0, 1) (0, 0)) :
    π (t + 2 * b) = Fc (0, 1) (0, 0) ∧ ∀ q, InG a b q → ∃ k ≤ 2 * b, Occ (π (t + k)) q := by
  have hT := cyc_top_iter hπ ha h0
  have h1 : π (t + (b - 2)) = Fc (0, (b : ℤ) - 1) (0, (b : ℤ) - 2) := by
    rw [hT (b - 2) (by omega)]; push_cast [Nat.cast_sub hb]; ring_nf
  have h2 := run_nextG hπ h1 (fun S' h => cyc_tr ha hb h)
  have h3 := run_nextG hπ h2 (fun S' h => cyc_rd ha hb h)
  have hB := cyc_bot_iter hπ ha h3
  have h4 : π (t + (b - 2) + 1 + 1 + (b - 2)) = Fc (1, 0) (1, 1) := by
    rw [hB (b - 2) (by omega)]; push_cast [Nat.cast_sub hb]; ring_nf
  have h5 := run_nextG hπ h4 (fun S' h => cyc_bl ha hb h)
  have h6 := run_nextG hπ h5 (fun S' h => cyc_lu ha hb h)
  refine ⟨by rw [show t + 2 * b = t + (b - 2) + 1 + 1 + (b - 2) + 1 + 1 by omega]; exact h6, ?_⟩
  rintro ⟨x, y⟩ hq
  simp only [InG] at hq
  rcases (show (x = 0 ∧ 1 ≤ y) ∨ (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y + 2 ≤ b) ∨ (x = 1 ∧ y + 1 = b) by
    omega) with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = y - 1 := ⟨(y - 1).toNat, by omega⟩
    refine ⟨k, by omega, ?_⟩
    rw [hT k (by omega)]; apply occF; ext <;> simp <;> omega
  · refine ⟨(b - 2) + 1 + 1 + (b - 2) + 1, by omega, ?_⟩
    rw [← add_assoc, ← add_assoc, ← add_assoc, ← add_assoc, h5]; apply occF; ext <;> simp <;> omega
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = b - 2 - y := ⟨((b : ℤ) - 2 - y).toNat, by omega⟩
    refine ⟨(b - 2) + 1 + 1 + j, by omega, ?_⟩
    rw [← add_assoc, ← add_assoc, ← add_assoc, hB j (by omega)]; apply occF; ext <;> simp <;> omega
  · refine ⟨(b - 2) + 1, by omega, ?_⟩
    rw [← add_assoc, h2]; apply occF; ext <;> simp <;> omega

end cycle

section path
variable {a b : ℕ} {π : ℕ → Multiset Ent} (hπ : IsRun TR a b π) (ha : a = 1) (hb : 2 ≤ b)
include hπ ha hb

omit hb in
theorem path_r_iter {t : ℕ} (h0 : π t = Fc (0, 1) (0, 0)) :
    ∀ k : ℕ, k + 2 ≤ b → π (t + k) = Fc (0, (k : ℤ) + 1) (0, k)
  | 0, _ => by simpa using h0
  | k + 1, hk => by
    have ih := path_r_iter h0 k (by omega)
    have h1 : π (t + k) = Fc (0, (k : ℤ) + 1) (0, (k : ℤ) + 1 - 1) := by rw [ih]; simp
    rw [← add_assoc, run_nextG hπ h1 (fun S' h => path_r ha (by omega) (by omega) h)]
    push_cast; ring_nf

omit hb in
theorem path_l_iter {s : ℕ} (h0 : π s = Fc (0, (b : ℤ) - 2) (0, (b : ℤ) - 1)) :
    ∀ j : ℕ, j + 2 ≤ b → π (s + j) = Fc (0, (b : ℤ) - 2 - j) (0, (b : ℤ) - 1 - j)
  | 0, _ => by simpa using h0
  | j + 1, hj => by
    have ih := path_l_iter h0 j (by omega)
    have h1 : π (s + j) = Fc (0, (b : ℤ) - 2 - j) (0, ((b : ℤ) - 2 - j) + 1) := by rw [ih]; ring_nf
    rw [← add_assoc, run_nextG hπ h1 (fun S' h => path_l ha (by omega) (by omega) h)]
    push_cast; ring_nf

/-- **The path `1 × b`**: back after `2(b − 1)` rounds, every node visited. -/
theorem path_period {t : ℕ} (h0 : π t = Fc (0, 1) (0, 0)) :
    π (t + (2 * b - 2)) = Fc (0, 1) (0, 0) ∧
      ∀ q, InG a b q → ∃ k ≤ 2 * b - 2, Occ (π (t + k)) q := by
  have hR := path_r_iter hπ ha h0
  have h1 : π (t + (b - 2)) = Fc (0, (b : ℤ) - 1) (0, (b : ℤ) - 2) := by
    rw [hR (b - 2) (by omega)]; push_cast [Nat.cast_sub hb]; ring_nf
  have h2 := run_nextG hπ h1 (fun S' h => path_re ha hb h)
  have hL := path_l_iter hπ ha h2
  have h3 : π (t + (b - 2) + 1 + (b - 2)) = Fc (0, 0) (0, 1) := by
    rw [hL (b - 2) (by omega)]; push_cast [Nat.cast_sub hb]; ring_nf
  have h4 := run_nextG hπ h3 (fun S' h => path_le ha hb h)
  refine ⟨by rw [show t + (2 * b - 2) = t + (b - 2) + 1 + (b - 2) + 1 by omega]; exact h4, ?_⟩
  rintro ⟨x, y⟩ hq
  simp only [InG] at hq
  rcases (show 1 ≤ y ∨ y = 0 by omega) with hy | hy
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = y - 1 := ⟨(y - 1).toNat, by omega⟩
    refine ⟨k, by omega, ?_⟩
    rw [hR k (by omega)]; apply occF; ext <;> simp <;> omega
  · refine ⟨(b - 2) + 1 + (b - 2), by omega, ?_⟩
    rw [← add_assoc, ← add_assoc, h3]; apply occF; ext <;> simp <;> omega

end path

/-! ### The turned thin grids -/

/-- The quarter turn from the grid `a × 2` onto the grid `2 × a`. -/
def isoC (a : ℕ) : Iso a 2 2 a where
  τ q := (1 - q.2, q.1)
  g := ⟨1, false⟩
  hdir q i := by
    obtain ⟨x, y⟩ := q
    fin_cases i <;> simp [dirs, perm] <;> ring
  hinj := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  hgrid q := by
    obtain ⟨x, y⟩ := q
    simp only [InG]; omega

/-- The quarter turn from the grid `a × 1` onto the grid `1 × a`. -/
def isoP (a : ℕ) : Iso a 1 1 a where
  τ q := (-q.2, q.1)
  g := ⟨1, false⟩
  hdir q i := by
    obtain ⟨x, y⟩ := q
    fin_cases i <;> simp [dirs, perm] <;> ring
  hinj := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  hgrid q := by
    obtain ⟨x, y⟩ := q
    simp only [InG]; omega

/-- **Every thin grid is explored perpetually** (but the grid of one node, where nothing moves),
from the designated start: the tower on `(0,0)`, the leader on `(0,1)` (or on `(1,0)` when the
grid has one column). -/
theorem thin_forever {a b : ℕ} {π : ℕ → Multiset Ent} (hπ : IsRun TR a b π) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hthin : ¬ (3 ≤ a ∧ 3 ≤ b)) (h11 : ¬ (a = 1 ∧ b = 1))
    (h0 : π 0 = Fc (if 2 ≤ b then (0, 1) else (1, 0)) (0, 0)) (q : ℤ × ℤ) (hq : InG a b q)
    (T : ℕ) : ∃ t ≥ T, Occ (π t) q := by
  rcases (show (a = 1 ∧ 2 ≤ b) ∨ (a = 2 ∧ 2 ≤ b) ∨ (3 ≤ a ∧ b = 2) ∨ (2 ≤ a ∧ b = 1) by omega)
    with ⟨ha1, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha3, hb2⟩ | ⟨ha2, hb1⟩
  · rw [if_pos hb2] at h0
    exact forever_of (P := 2 * b - 2) (by omega) (fun s hs => path_period hπ ha1 hb2 hs) h0 q hq T
  · rw [if_pos hb2] at h0
    exact forever_of (P := 2 * b) (by omega) (fun s hs => cyc_period hπ ha2 hb2 hs) h0 q hq T
  · subst hb2
    rw [if_pos le_rfl] at h0
    have hr := isRun_map (isoC a) hπ
    have h0' : (π 0).map (isoC a).ent = Fc (0, 0) (1, 0) := by
      rw [h0, Fc, Fc, map3]; simp [isoC, Iso.ent]
    have h1 := run_nextG hr h0' (fun S' h => cyc_lu rfl (by omega) h)
    have hq' : InG 2 a ((isoC a).τ q) := ((isoC a).hgrid q).1 hq
    obtain ⟨t, ht, ho⟩ := forever_of (π := fun t => (π t).map (isoC a).ent) (P := 2 * a) (by omega)
      (fun s hs => cyc_period hr rfl (by omega) hs) h1
      _ hq' T
    exact ⟨t, ht, (occ_map (isoC a) _ _).1 ho⟩
  · subst hb1
    rw [if_neg (by omega)] at h0
    have hr := isRun_map (isoP a) hπ
    have h0' : (π 0).map (isoP a).ent = Fc (0, 1) (0, 0) := by
      rw [h0, Fc, Fc, map3]; simp [isoP, Iso.ent]
    have hq' : InG 1 a ((isoP a).τ q) := ((isoP a).hgrid q).1 hq
    obtain ⟨t, ht, ho⟩ := forever_of (π := fun t => (π t).map (isoP a).ent) (P := 2 * a - 2) (by omega)
      (fun s hs => path_period hr rfl ha2 hs) h0'
      _ hq' T
    exact ⟨t, ht, (occ_map (isoP a) _ _).1 ho⟩

end MobilityMatters.Survey.ExplorationLuminous.GridRauch
