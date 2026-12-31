module

public import MobilityMatters.Survey.Separation.Async.ThreeClean

@[expose] public section

/-!
# Third revision for `separation/async`: a clean state stays clean

Hub task: a piece of #6969.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots",
Theorem 2 with its algorithm and proof, pp. 186-189.  **The program is our own third revision**
(`Async/RevisedThree.lean`, task 6925), never the printed one, and the statement is ours about it.  No survey row is
booked.

`Clean` holds the places and the targets of all robots, so it is an invariant of single events.

| source | Lean | status |
|---|---|---|
| pp. 187-189, every event keeps a clean state clean (ours) | `clean_keeps : CleanKeeps` | PROVED, no hypothesis |
| p. 188, a state of the service gives `Serving` in every view (ours) | `serving` | PROVED |
| p. 187, a *Look* of a follower, of a leader, in the service (ours) | `serve_foll`, `serve_lead` | PROVED |
| p. 188, when all followers are on their rows the final phase begins (ours) | `serve_finish` | PROVED |
| p. 188, the reading of the final phase is `Ξ` and legitimate (ours) | `finish_reading` | PROVED |
| p. 188, a *Look* of a follower, of a leader, in the final phase (ours) | `finish_foll`, `finish_lead` | PROVED |
| a move along a segment keeps the service, the final phase (ours) | `serve_move`, `finish_move` | PROVED |

## The argument

A robot is a point of a team on a grid (`Team`): its cell is fixed, so the followers, the leaders and their bases are
the same after every event.

* **Move.**  The folded abscissa is affine inside a cell (`fold_mix`), and every condition of `Serve` and `Finish`
  holds between the place and the aim if it holds at both.
* **Look, which rule.**  A clean state on one level is equidistant (`level_home`, `equi_of_cells`), so rule C does
  not apply; all leaders are near their bases, so no break is complete.  The grid rules remain.
* **Look in the service**, some follower not on its row.  A follower goes down only for the signal of its own leader,
  which is at rest there; no pattern can be read, since two colours of followers are present.
* **Look in the final phase.**  A signal is the last one, already obeyed (`finish_signal`), and the reading is `Ξ`.
  A new call is given only when no other colour calls; a leader goes down only while its caller holds the call.

The aim is any point of the way to the destination, so the minimum move is not used.
-/

namespace MobilityMatters.Survey.Separation.Async.Revised.Three

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

/-! ## Bases, columns and signal points -/

/-- Two columns of the followers of one base, at different distances from it. -/
theorem two_dist {n : ℕ} (hn : 5 ≤ n) {b : ℝ} (hb : Base n b) :
    ∃ i < n, ∃ j < n, (¬ Base n ((i : ℝ) - half n) ∧ Own b ((i : ℝ) - half n)) ∧
      (¬ Base n ((j : ℝ) - half n) ∧ Own b ((j : ℝ) - half n)) ∧
        |(i : ℝ) - half n - b| < |(j : ℝ) - half n - b| := by
  have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  unfold Own
  by_cases ho : Odd n
  · obtain rfl := (base_odd ho).1 hb
    refine ⟨1, by omega, 0, by omega, ⟨?_, by rw [mul_zero]⟩, ⟨?_, by rw [mul_zero]⟩, ?_⟩
    · rw [base_odd ho, hh]; push_cast; intro h; linarith
    · rw [base_odd ho, hh]; push_cast; intro h; linarith
    · rw [hh, abs_of_neg (by push_cast; linarith), abs_of_neg (by push_cast; linarith)]
      push_cast; linarith
  · rcases (base_even ho).1 hb with rfl | rfl
    · have e2 : ((n - 2 : ℕ) : ℝ) = n - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
      have e3 : ((n - 3 : ℕ) : ℝ) = n - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
      refine ⟨n - 2, by omega, n - 3, by omega, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · rw [base_even ho, e2, hh]; rintro (e | e) <;> linarith
      · rw [e2, hh]; exact mul_nonneg (by linarith) (by linarith)
      · rw [base_even ho, e3, hh]; rintro (e | e) <;> linarith
      · rw [e3, hh]; exact mul_nonneg (by linarith) (by linarith)
      · rw [e2, e3, hh, abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
    · refine ⟨1, by omega, 2, by omega, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · rw [base_even ho, hh]; push_cast; rintro (e | e) <;> linarith
      · rw [hh]; push_cast; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · rw [base_even ho, hh]; push_cast; rintro (e | e) <;> linarith
      · rw [hh]; push_cast; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · push_cast
        rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith

theorem onCol_abs {n : ℕ} {v : ℝ} (hv : OnCol n v) : |v| ≤ half n := by
  obtain ⟨j, hj, rfl⟩ := hv
  have h1 : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  unfold half
  rw [abs_le]; constructor <;> linarith

/-- Two bases that do not serve a follower are equal. -/
theorem not_own_one {n : ℕ} {b b' v : ℝ} (hb : Base n b) (hb' : Base n b') (h : ¬ Own b v)
    (h' : ¬ Own b' v) : b = b' := by
  unfold Own at h h'
  by_cases ho : Odd n
  · rw [(base_odd ho).1 hb, (base_odd ho).1 hb']
  · rcases (base_even ho).1 hb with rfl | rfl <;> rcases (base_even ho).1 hb' with rfl | rfl <;>
      first | rfl | (exfalso; push Not at h h'; linarith)

/-- The own followers are closer to a base than the others. -/
theorem own_closer {n : ℕ} {b v v' : ℝ} (hb : Base n b) (hv : OnCol n v) (h : Own b v)
    (h' : ¬ Own b v') : |v - b| < |v' - b| := by
  have a := abs_le.1 (onCol_abs hv)
  unfold Own at h h'
  push Not at h'
  by_cases ho : Odd n
  · rw [(base_odd ho).1 hb, mul_zero] at h'; exact absurd h' (lt_irrefl _)
  · rcases (base_even ho).1 hb with rfl | rfl
    · have hp : 0 < half n := by
        rcases (abs_nonneg v |>.trans (onCol_abs hv)).eq_or_lt with e | e
        · rw [← e, mul_zero] at h'; exact absurd h' (lt_irrefl _)
        · exact e
      have h1 : 0 ≤ v := nonneg_of_mul_nonneg_left h hp
      have h2 : v' < 0 := by by_contra hc; push Not at hc; nlinarith [mul_nonneg hc hp.le]
      rw [abs_of_nonpos (by linarith), abs_of_neg (by linarith)]; linarith
    · have hp : 0 < half n := by
        rcases (abs_nonneg v |>.trans (onCol_abs hv)).eq_or_lt with e | e
        · rw [← e, neg_zero, mul_zero] at h'; exact absurd h' (lt_irrefl _)
        · exact e
      have h1 : v ≤ 0 := by by_contra hc; push Not at hc; nlinarith [mul_pos hc hp]
      have h2 : 0 < v' := by by_contra hc; push Not at hc; nlinarith [mul_nonneg (neg_nonneg.2 hc) hp.le]
      rw [abs_of_nonneg (by linarith), abs_of_pos (by linarith)]; linarith

/-- For even `n` a column is known from its distance to a base. -/
theorem dist_one {n : ℕ} (ho : ¬ Odd n) {b v v' : ℝ} (hb : Base n b) (hv : OnCol n v)
    (hv' : OnCol n v') (h : |v - b| = |v' - b|) : v = v' := by
  have a := abs_le.1 (onCol_abs hv)
  have a' := abs_le.1 (onCol_abs hv')
  rcases (base_even ho).1 hb with rfl | rfl
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h; linarith
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h; linarith

/-- The form of a signal point: on the lower half circle, not on the base column, on the inner side of an end
base. -/
theorem sig_form {n κ k : ℕ} {b v : ℝ} (hb : Base n b) (hv : OnCol n v) (ho : Own b v) (hf : Foll n v)
    (h1 : 1 ≤ k) (h2 : k ≤ κ) : ∃ s a d : ℝ, (s = 1 ∨ s = -1) ∧ 0 < a ∧ 0 < d ∧ a ^ 2 + d ^ 2 = 1 / 9 ∧
      (b ≠ 0 → Real.sign b = -s) ∧ ∀ Ξ, sig n κ b Ξ v k = (b + s * a, Ξ - d) := by
  have hv' := abs_le.1 (onCol_abs hv)
  obtain ⟨i, s, hi, hin, hs, rfl⟩ := col_offset hb hv ho hf
  obtain ⟨p, q⟩ := theta_mem hi hin h1 h2
  have hsin := Real.sin_pos_of_pos_of_lt_pi p (by linarith [Real.pi_pos])
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith, q⟩
  have hsq := Real.sin_sq_add_cos_sq (theta n κ i k)
  refine ⟨s, Real.cos (theta n κ i k) / 3, Real.sin (theta n κ i k) / 3, hs, by linarith, by linarith,
    by nlinarith, fun hb0 => ?_, fun Ξ => sig_eval n κ b Ξ k hi hs⟩
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hin' : 2 * (i : ℝ) < n := by exact_mod_cast hin
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  have hodd : ¬ Odd n := fun ho => hb0 ((base_odd ho).1 hb)
  rcases (base_even hodd).1 hb with rfl | rfl
  · rw [Real.sign_of_pos (by rw [hh]; linarith)]
    rcases hs with rfl | rfl
    · exfalso; linarith [hv'.2]
    · norm_num
  · rw [Real.sign_of_neg (by rw [hh]; linarith)]
    rcases hs with rfl | rfl
    · rfl
    · exfalso; linarith [hv'.1]

/-! ## A team on a grid -/

/-- The robots of a grid in folded units; `e` gives the cell of each robot. -/
structure Team {n m : ℕ} (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (e : Fin n ≃ Fin n) : Prop where
  n5 : 5 ≤ n
  cell : ∀ j, Col n (e j) (x j).1
  two : ∃ i j, col i ≠ col j
  twice : ∀ i, ∃ j, j ≠ i ∧ col j = col i

/-- The point at the fraction `β` of the way from `a` to `b`. -/
def partWay (a b : ℝ × ℝ) (β : ℝ) : ℝ × ℝ := (a.1 + β * (b.1 - a.1), a.2 + β * (b.2 - a.2))

theorem mix_self (a : ℝ × ℝ) (β : ℝ) : partWay a a β = a := by
  unfold partWay; ext <;> simp

theorem mix_onWay (b Ξ : ℝ) (S : ℝ × ℝ) (s s' β : ℝ) :
    partWay (onWay b Ξ S s) (onWay b Ξ S s') β = onWay b Ξ S (s + β * (s' - s)) := by
  unfold partWay onWay; ext <;> simp only <;> ring

theorem onWay_zero (b Ξ : ℝ) (S : ℝ × ℝ) : onWay b Ξ S 0 = (b, Ξ) := by
  unfold onWay; ext <;> simp

theorem onWay_one (b Ξ : ℝ) (S : ℝ × ℝ) : onWay b Ξ S 1 = S := by
  unfold onWay; ext <;> simp

theorem mem_palette {n m : ℕ} (col : Fin n → Fin m) (j : Fin n) : col j ∈ palette col :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem rowOf_le {n m : ℕ} (col : Fin n → Fin m) (Ξ : ℝ) (j : Fin n) : rowOf col Ξ j ≤ Ξ - 3 / 2 := by
  have : (1 : ℝ) ≤ rk (palette col) (col j) := by exact_mod_cast rk_pos (mem_palette col j)
  unfold rowOf row; linarith

theorem Team.foll_iff {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {j : Fin n}
    (h : Team x col e) : Foll n (x j).1 ↔ ¬ Base n (((e j : ℕ) : ℝ) - half n) :=
  ⟨fun hf => ((h.cell j).foll hf).2, fun hb => foll_of_col (by have := h.n5; omega) hb (h.cell j)⟩

theorem Team.abs_foll {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {j : Fin n}
    (h : Team x col e) (hf : Foll n (x j).1) : (x j).1 = ((e j : ℕ) : ℝ) - half n :=
  ((h.cell j).foll hf).1

theorem Team.onCol {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {j : Fin n}
    (h : Team x col e) (hf : Foll n (x j).1) : OnCol n (x j).1 := ⟨e j, (e j).isLt, h.abs_foll hf⟩

theorem Team.lead_iff {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b : ℝ} {j :
    Fin n} (h : Team x col e) : Leads x b j ↔ Base n b ∧ b = ((e j : ℕ) : ℝ) - half n := by
  constructor
  · rintro ⟨hb, hw⟩
    refine ⟨hb, ?_⟩
    obtain ⟨k, -, rfl, hc⟩ := fcol_of_wide h.n5 hb hw
    have : FCol n (e j) (x j).1 := by
      rcases h.cell j with ⟨a, c⟩ | c
      · exact .inl ⟨a, wide_of_near c⟩
      · exact .inr c
    rw [this.index h.n5 hc]
  · rintro ⟨hb, rfl⟩
    refine ⟨hb, wide_of_near ?_⟩
    rcases h.cell j with ⟨-, c⟩ | ⟨a, -⟩
    · exact c
    · exact absurd hb a

theorem Team.lead_near {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b : ℝ} {j :
    Fin n} (h : Team x col e) (hl : Leads x b j) : Near (x j).1 b := by
  obtain ⟨hb, rfl⟩ := h.lead_iff.1 hl
  exact (h.cell j).near

theorem Team.lead_one {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b : ℝ} {j j'
    : Fin n} (h : Team x col e) (hl : Leads x b j) (hl' : Leads x b j') : j = j' := by
  have a := (h.lead_iff.1 hl).2
  have a' := (h.lead_iff.1 hl').2
  have : ((e j : ℕ) : ℝ) = (e j' : ℕ) := by linarith
  exact e.injective (Fin.ext (by exact_mod_cast this))

theorem Team.lead_base {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' : ℝ} {j
    : Fin n} (h : Team x col e) (hl : Leads x b j) (hl' : Leads x b' j) : b = b' :=
  (h.lead_iff.1 hl).2.trans (h.lead_iff.1 hl').2.symm

theorem Team.lead_ex {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b : ℝ}
    (h : Team x col e) (hb : Base n b) : ∃ l, Leads x b l := by
  obtain ⟨j, hj, rfl⟩ := base_index (by have := h.n5; omega) hb
  exact ⟨e.symm ⟨j, hj⟩, h.lead_iff.2 ⟨hb, by rw [Equiv.apply_symm_apply]⟩⟩

theorem Team.foll_or {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n}
    (h : Team x col e) (j : Fin n) : Foll n (x j).1 ∨ ∃ b, Leads x b j := by
  by_cases hb : Base n (((e j : ℕ) : ℝ) - half n)
  · exact .inr ⟨_, h.lead_iff.2 ⟨hb, rfl⟩⟩
  · exact .inl (h.foll_iff.2 hb)

theorem Team.not_foll {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b : ℝ} {j :
    Fin n} (h : Team x col e) (hl : Leads x b j) : ¬ Foll n (x j).1 := fun hf =>
  hf b hl.1 (h.lead_near hl)

theorem Team.foll_inj {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {j j' : Fin n}
    (h : Team x col e) (hf : Foll n (x j).1) (hf' : Foll n (x j').1)
    (hx : (x j).1 = (x j').1) : j = j' := by
  rw [h.abs_foll hf, h.abs_foll hf'] at hx
  have : ((e j : ℕ) : ℝ) = (e j' : ℕ) := by linarith
  exact e.injective (Fin.ext (by exact_mod_cast this))

theorem Team.base_ex (n : ℕ) : ∃ b, Base n b := by
  by_cases hn : Odd n
  · exact ⟨0, (base_odd hn).2 rfl⟩
  · exact ⟨half n, (base_even hn).2 (.inl rfl)⟩

theorem Team.foll_at {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n}
    (h : Team x col e) {i : ℕ} (hi : i < n) (hb : ¬ Base n ((i : ℝ) - half n)) :
    ∃ f, Foll n (x f).1 ∧ (x f).1 = (i : ℝ) - half n := by
  have hf : Foll n (x (e.symm ⟨i, hi⟩)).1 := h.foll_iff.2 (by rw [Equiv.apply_symm_apply]; exact hb)
  exact ⟨_, hf, by rw [h.abs_foll hf, Equiv.apply_symm_apply]⟩

/-- Every base serves two followers at different distances. -/
theorem Team.served_two {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b : ℝ}
    (h : Team x col e) (hb : Base n b) : ∃ f f', Foll n (x f).1 ∧ Foll n (x f').1 ∧
    Own b (x f).1 ∧ Own b (x f').1 ∧ |(x f).1 - b| < |(x f').1 - b| := by
  obtain ⟨i, hi, j, hj, ⟨bi, oi⟩, ⟨bj, oj⟩, hlt⟩ := two_dist h.n5 hb
  obtain ⟨f, hf, ef⟩ := h.foll_at hi bi
  obtain ⟨f', hf', ef'⟩ := h.foll_at hj bj
  exact ⟨f, f', hf, hf', ef ▸ oi, ef' ▸ oj, by rw [ef, ef']; exact hlt⟩

theorem Team.served_ne {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b : ℝ}
    (h : Team x col e) (hb : Base n b) (g : Fin n) :
    ∃ r, Foll n (x r).1 ∧ Own b (x r).1 ∧ r ≠ g := by
  obtain ⟨f, f', hf, hf', o, o', hlt⟩ := h.served_two hb
  by_cases hg : f = g
  · exact ⟨f', hf', o', fun e' => by rw [hg, e'] at hlt; exact lt_irrefl _ hlt⟩
  · exact ⟨f, hf, o, hg⟩

/-! ### Two states with the same cells -/

theorem Team.same_foll {n m : ℕ} {x x' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {j : Fin
    n} (h : Team x col e) (h' : Team x' col e) : Foll n (x' j).1 ↔ Foll n (x j).1 := by
  rw [h.foll_iff, h'.foll_iff]

theorem Team.same_lead {n m : ℕ} {x x' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b : ℝ} {j
    : Fin n} (h : Team x col e) (h' : Team x' col e) : Leads x' b j ↔ Leads x b j := by
  rw [h.lead_iff, h'.lead_iff]

theorem Team.same_abs {n m : ℕ} {x x' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {j : Fin n}
    (h : Team x col e) (h' : Team x' col e) (hf : Foll n (x j).1) : (x' j).1 = (x j).1 := by
  rw [h.abs_foll hf, h'.abs_foll ((h.same_foll h').2 hf)]

theorem Team.same_caller {n m : ℕ} {x x' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b : ℝ}
    {f l : Fin n} (h : Team x col e) (h' : Team x' col e) (hc : Caller col x b l f) :
    Caller col x' b l f := by
  obtain ⟨hf, hcol, hmin⟩ := hc
  refine ⟨(h.same_foll h').2 hf, hcol, fun f' hf' hc' => ?_⟩
  have hf' := (h.same_foll h').1 hf'
  rw [h.same_abs h' hf, h.same_abs h' hf']
  exact hmin f' hf' hc'

theorem Team.same_signal {n m : ℕ} {x x' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b Ξ :
    ℝ} {f : Fin n} (h : Team x col e) (h' : Team x' col e) (hf : Foll n (x f).1) :
    signalFor col x' b Ξ f = signalFor col x b Ξ f := by
  unfold signalFor; rw [h.same_abs h' hf]

/-! ### Signals -/

theorem Team.signal_form {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b : ℝ} {f
    : Fin n} (h : Team x col e) (hb : Base n b) (hf : Foll n (x f).1) (ho : Own b (x f).1) :
    ∃ s a d : ℝ, (s = 1 ∨ s = -1) ∧ 0 < a ∧ 0 < d ∧ a ^ 2 + d ^ 2 = 1 / 9 ∧ (b ≠ 0 → Real.sign b = -s) ∧
      ∀ Ξ, signalFor col x b Ξ f = (b + s * a, Ξ - d) :=
  sig_form hb (h.onCol hf) ho hf (rk_pos (mem_palette col f)) (rk_le _ _)

/-- What a point of the ray to a signal point is like. -/
theorem Team.way_facts {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b Ξ : ℝ} {f
    : Fin n} (h : Team x col e) (hb : Base n b) (hf : Foll n (x f).1) (ho : Own b (x f).1) {s : ℝ}
    (h0 : 0 ≤ s) (h1 : s ≤ 1) : Near (onWay b Ξ (signalFor col x b Ξ f) s).1 b ∧
      ¬ Outside b (onWay b Ξ (signalFor col x b Ξ f) s).1 ∧
      (onWay b Ξ (signalFor col x b Ξ f) s).2 ≤ Ξ ∧ Ξ - 1 / 3 < (onWay b Ξ (signalFor col x b Ξ f) s).2 ∧
      |(onWay b Ξ (signalFor col x b Ξ f) s).1 - b| ^ 2 + ((onWay b Ξ (signalFor col x b Ξ f) s).2 - Ξ) ^ 2 =
        s ^ 2 / 9 ∧
      ((onWay b Ξ (signalFor col x b Ξ f) s).1 = b → s = 0) ∧
      ((onWay b Ξ (signalFor col x b Ξ f) s).2 = Ξ → s = 0) := by
  obtain ⟨σ, a, d, hσ, ha, hd, hc, hsg, e'⟩ := h.signal_form (col := col) hb hf ho
  rw [e' Ξ]
  have ha' : a < 1 / 3 := by nlinarith
  have hd' : d < 1 / 3 := by nlinarith
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have e1 : (onWay b Ξ (b + σ * a, Ξ - d) s).1 = b + s * (σ * a) := by unfold onWay; simp only; ring
  have e2 : (onWay b Ξ (b + σ * a, Ξ - d) s).2 = Ξ - s * d := by unfold onWay; simp only; ring
  have hsa : s * a < 1 / 3 := by nlinarith
  have hsa0 : 0 ≤ s * a := mul_nonneg h0 ha.le
  have hab : |s * (σ * a)| = s * a := by
    rcases hσ with rfl | rfl
    · rw [one_mul, abs_of_nonneg hsa0]
    · rw [show s * (-1 * a) = -(s * a) by ring, abs_neg, abs_of_nonneg hsa0]
  rw [e1, e2]
  refine ⟨?_, ?_, by nlinarith [mul_nonneg h0 hd.le], by nlinarith, ?_, fun e3 => ?_, fun e3 => ?_⟩
  · unfold Near; rw [add_sub_cancel_left, hab]; exact hsa
  · unfold Outside
    split_ifs with hb0
    · rw [hb0, zero_add, hab]; linarith
    · rw [hsg hb0, add_sub_cancel_left]
      have : -σ * (s * (σ * a)) = -(σ ^ 2 * (s * a)) := by ring
      rw [this, hσ2]; linarith
  · rw [add_sub_cancel_left, sq_abs]
    calc _ = s ^ 2 * (σ ^ 2 * a ^ 2 + d ^ 2) := by ring
      _ = s ^ 2 / 9 := by rw [hσ2, one_mul, hc]; ring
  · have : s * (σ * a) = 0 := by linarith
    rcases mul_eq_zero.1 this with e4 | e4
    · exact e4
    · exfalso; rcases hσ with rfl | rfl <;> linarith
  · have : s * d = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hd.ne'

/-- **A leader on the ray for `f` that stands at a signal point for `g` is at the signal point for `f = g`.** -/
theorem Team.way_decode {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b Ξ : ℝ} {f
    : Fin n} (h : Team x col e) (hb : Base n b) (hf : Foll n (x f).1) (ho : Own b (x f).1)
    {g : Fin n} (hg : Foll n (x g).1) (hog : Own b (x g).1) {s : ℝ} {k : ℕ} (h0 : 0 ≤ s) (h1 : s ≤ 1)
    (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card)
    (he : onWay b Ξ (signalFor col x b Ξ f) s = sig n (palette col).card b Ξ (x g).1 k) :
    s = 1 ∧ f = g ∧ k = rk (palette col) (col f) := by
  obtain ⟨-, -, -, -, hc, -, -⟩ := h.way_facts (col := col) (Ξ := Ξ) hb hf ho h0 h1
  obtain ⟨σ, a, d, hσ, ha, hd, hc', -, e'⟩ := sig_form hb (h.onCol hg) hog hg k1 k2
  have hs : s = 1 := by
    rw [he, e' Ξ, sq_abs] at hc
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have : s ^ 2 = 1 := by
      have : (b + σ * a - b) ^ 2 + (Ξ - d - Ξ) ^ 2 = σ ^ 2 * a ^ 2 + d ^ 2 := by ring
      simp only at hc
      rw [this, hσ2, one_mul, hc'] at hc; linarith
    nlinarith
  subst hs
  rw [onWay_one] at he
  obtain ⟨i, s, hi, hin, hs, hu⟩ := col_offset hb (h.onCol hf) ho hf
  obtain ⟨i', s', hi', hin', hs', hu'⟩ := col_offset hb (h.onCol hg) hog hg
  unfold signalFor at he
  rw [hu, hu'] at he
  obtain ⟨-, r2, r3, r4⟩ := p4_decode n _ b Ξ Ξ i i' _ _ s s' hi hi' hin hin'
    (rk_pos (mem_palette col f)) (rk_le _ _) k1 k2 hs hs' he
  exact ⟨rfl, h.foll_inj hf hg (by rw [hu, hu', r2, r3]), r4.symm⟩

theorem Team.signal_inj {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b Ξ : ℝ} {f
    : Fin n} (h : Team x col e) (hb : Base n b) (hf : Foll n (x f).1) (ho : Own b (x f).1)
    {g : Fin n} (hg : Foll n (x g).1) (hog : Own b (x g).1) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1)
    (he : onWay b Ξ (signalFor col x b Ξ f) s = signalFor col x b Ξ g) : s = 1 ∧ f = g := by
  obtain ⟨a, c, -⟩ := h.way_decode hb hf ho hg hog h0 h1 (rk_pos (mem_palette col g)) (rk_le _ _) he
  exact ⟨a, c⟩

theorem Team.not_own_odd {n : ℕ} {b : ℝ} (ho : Odd n) (hb : Base n b) (v : ℝ) : Own b v := by
  unfold Own; rw [(base_odd ho).1 hb, mul_zero]

/-- For even `n` a leader has at most one caller. -/
theorem Team.caller_one {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b : ℝ} {j f
    l : Fin n} (h : Team x col e) (ho : ¬ Odd n) (hb : Base n b) (hc : Caller col x b l f)
    (hc' : Caller col x b l j) : f = j :=
  h.foll_inj hc.1 hc'.1 (dist_one ho hb (h.onCol hc.1) (h.onCol hc'.1)
    (le_antisymm (hc.2.2 _ hc'.1 hc'.2.1) (hc'.2.2 _ hc.1 hc.2.1)))

/-- Two calls of one follower in one direction are for one leader. -/
theorem Team.towards_one {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' : ℝ}
    {f : Fin n} (h : Team x col e) (hb : Base n b) (hb' : Base n b') (hf : Foll n (x f).1) {v v' : ℝ}
    (ht : Towards x b f v) (ht' : Towards x b' f v') (hv : 0 < v * v') : b = b' := by
  rcases ht with ⟨a, o⟩ | ⟨a, o⟩ <;> rcases ht' with ⟨a', o'⟩ | ⟨a', o'⟩
  · exact own_unique hb hb' (h.onCol hf) o o'
  · nlinarith
  · nlinarith
  · exact not_own_one hb hb' o o'

/-- The aims of the leaders are near their bases. -/
theorem Team.aim_near {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b Ξ : ℝ} {l
    : Fin n} (h : Team x col e) (hC : Serve col x y Ξ ∨ Finish col x y Ξ) (hl : Leads x b l) :
    Near (y l).1 b := by
  have hbb : Near b b := by unfold Near; rw [sub_self, abs_zero]; norm_num
  rcases hC with hS | hF
  · obtain ⟨f, hf, ho, s, s', -, -, h0, h1, -, e', -⟩ := hS.lead b l hl
    rw [e']; exact (h.way_facts hl.1 hf ho h0 h1).1
  · rcases hF.lead b l hl with ⟨-, e1, e2⟩ | ⟨e1, e2⟩ | ⟨-, e2, -⟩ |
      ⟨-, ⟨f, hf, ho, s, s', h0, h1, h3, -, e'⟩ | ⟨-, -, e2, -⟩⟩
    · rw [e2, e1]; exact hbb
    · rw [e2, e1]; exact hbb
    · rw [e2]; exact hbb
    · rw [e']; exact (h.way_facts hl.1 hf ho h0 (h1.trans h3)).1
    · rw [e2]; exact hbb

theorem Team.aim_abs {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {Ξ : ℝ} {f : Fin n}
    (hC : Serve col x y Ξ ∨ Finish col x y Ξ) (hf : Foll n (x f).1) : (y f).1 = (x f).1 := by
  rcases hC with hS | hF
  · exact (hS.foll f hf).1
  · exact (hF.foll f hf).1

/-- A move along the segment keeps the cells. -/
theorem Team.moved {n m : ℕ} {x x' y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ : ℝ}
    (h : Team x col e) (hC : Serve col x y Ξ ∨ Finish col x y Ξ) {i : Fin n} {β : ℝ} (h0 : 0 ≤ β)
    (h1 : β ≤ 1) (hi : x' i = partWay (x i) (y i) β) (hne : ∀ j, j ≠ i → x' j = x j) : Team x' col e := by
  refine ⟨h.n5, fun j => ?_, h.two, h.twice⟩
  by_cases hj : j = i
  swap
  · rw [hne j hj]; exact h.cell j
  subst hj
  rw [hi]
  rcases h.foll_or j with hf | ⟨b, hl⟩
  · have : (partWay (x j) (y j) β).1 = (x j).1 := by unfold partWay; simp only; rw [aim_abs hC hf]; ring
    rw [this]; exact h.cell j
  · have a := abs_lt.1 (h.lead_near hl)
    have a' := abs_lt.1 (h.aim_near hC hl)
    obtain ⟨hb, rfl⟩ := h.lead_iff.1 hl
    refine .inl ⟨hb, ?_⟩
    unfold Near partWay
    rw [abs_lt]
    simp only
    rcases h0.eq_or_lt with rfl | h0
    · constructor <;> linarith
    constructor <;> nlinarith [mul_pos h0 (sub_pos.2 a.1), mul_pos h0 (sub_pos.2 a.2), mul_pos h0 (sub_pos.2 a'.1), mul_pos h0 (sub_pos.2 a'.2),
      mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 a.1).le, mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 a.2).le]

/-! ## A move along the segment -/

theorem serve_move {n m : ℕ} {x x' y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ β : ℝ} {i
    : Fin n} (h : Team x col e) (h' : Team x' col e) (hS : Serve col x y Ξ) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hi : x' i = partWay (x i) (y i) β) (hne : ∀ j, j ≠ i → x' j = x j) : Serve col x' y Ξ := by
  by_cases hy : y i = x i
  · rw [hy, mix_self] at hi
    rwa [show x' = x from funext fun j => by by_cases hj : j = i
                                             · rw [hj, hi]
                                             · exact hne j hj]
  have F := fun j => h.same_foll h' (j := j)
  have still : ∀ f, Foll n (x f).1 → ∀ b, Leads x b i → f ≠ i := fun f hf b hl e' =>
    h.not_foll hl (e' ▸ hf)
  refine ⟨?_, fun f hf' => ?_, fun b l hl' => ?_⟩
  · obtain ⟨f, f', hf, hf', hc⟩ := hS.two
    exact ⟨f, f', (F f).2 hf, (F f').2 hf', hc⟩
  · have hf := (F f).1 hf'
    obtain ⟨a, hc⟩ := hS.foll f hf
    refine ⟨a.trans (h.same_abs h' hf).symm, ?_⟩
    by_cases hfi : f = i
    · subst hfi
      obtain ⟨c1, c2, c3, b, l, hl, ho, d1, d2⟩ := hc.resolve_left fun hc => hy hc.1
      have hlf : l ≠ f := fun e' => h.not_foll hl (e' ▸ hf)
      refine .inr ⟨c1, ?_, ?_, b, l, (h.same_lead h').2 hl, ?_, ?_, ?_⟩
      · rw [hi]; show _ ≤ (x f).2 + β * ((y f).2 - (x f).2); nlinarith
      · rw [hi]; show (x f).2 + β * ((y f).2 - (x f).2) ≤ Ξ; nlinarith
      · rw [h.same_abs h' hf]; exact ho
      · rw [hne l hlf, h.same_signal h' hf]; exact d1
      · rw [hne l hlf]; exact d2
    · rw [hne f hfi]
      refine hc.imp_right fun ⟨c1, c2, c3, b, l, hl, ho, d1, d2⟩ => ?_
      have hli : l ≠ i := fun e' => hy (e' ▸ d2)
      refine ⟨c1, c2, c3, b, l, (h.same_lead h').2 hl, ho, ?_, ?_⟩
      · rw [hne l hli, h.same_signal h' hf]; exact d1
      · rw [hne l hli]; exact d2
  · have hl := (h.same_lead h').1 hl'
    obtain ⟨f, hf, ho, s, s', s0, s1, s0', s1', ex, ey, c1, c2⟩ := hS.lead b l hl
    by_cases hli : l = i
    · subst hli
      have hfl := still f hf b hl
      refine ⟨f, (F f).2 hf, by rw [h.same_abs h' hf]; exact ho, s + β * (s' - s), s', by nlinarith,
        by nlinarith, s0', s1', ?_, ?_, ?_, ?_⟩
      · rw [hi, h.same_signal h' hf, ex, ey, mix_onWay]
      · rw [h.same_signal h' hf]; exact ey
      · rw [hne f hfl]; intro hlt; exact c1 (by by_contra hc; push Not at hc; nlinarith)
      · rw [hne f hfl]; intro hlt; exact c2 (by by_contra hc; push Not at hc; nlinarith)
    · by_cases hfi : f = i
      · subst hfi
        -- the leader holds the signal of the follower that moves
        obtain ⟨-, -, -, b', l', hl2, ho', d1, d2⟩ := (hS.foll f hf).2.resolve_left fun hc => hy hc.1
        obtain rfl := own_unique hl.1 hl2.1 (h.onCol hf) ho ho'
        obtain rfl := h.lead_one hl hl2
        obtain ⟨rfl, -⟩ := h.signal_inj hl.1 hf ho hf ho s0 s1 (ex.symm.trans d1)
        obtain ⟨rfl, -⟩ := h.signal_inj hl.1 hf ho hf ho s0' s1' (ey.symm.trans (d2.trans d1))
        exact ⟨f, (F f).2 hf, by rw [h.same_abs h' hf]; exact ho, 1, 1, s0, s1, s0', s1',
          by rw [hne l hli, h.same_signal h' hf]; exact ex, by rw [h.same_signal h' hf]; exact ey,
          fun hc => absurd hc (lt_irrefl _), fun hc => absurd hc (lt_irrefl _)⟩
      · exact ⟨f, (F f).2 hf, by rw [h.same_abs h' hf]; exact ho, s, s', s0, s1, s0', s1',
          by rw [hne l hli, h.same_signal h' hf]; exact ex, by rw [h.same_signal h' hf]; exact ey,
          by rw [hne f hfi]; exact c1, by rw [hne f hfi]; exact c2⟩

theorem finish_move {n m : ℕ} {x x' y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ β : ℝ}
    {i : Fin n} (h : Team x col e) (h' : Team x' col e) (hF : Finish col x y Ξ) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hi : x' i = partWay (x i) (y i) β) (hne : ∀ j, j ≠ i → x' j = x j) : Finish col x' y Ξ := by
  by_cases hy : y i = x i
  · rw [hy, mix_self] at hi
    rwa [show x' = x from funext fun j => by by_cases hj : j = i
                                             · rw [hj, hi]
                                             · exact hne j hj]
  have F := fun j => h.same_foll h' (j := j)
  have L := fun b l => h.same_lead h' (b := b) (j := l)
  -- the gap after the move
  have G : ∀ f, Foll n (x f).1 → ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
      gap col x' Ξ f = gap col x Ξ f + s * (gap col y Ξ f - gap col x Ξ f) := by
    intro f hf
    by_cases hfi : f = i
    · subst hfi
      refine ⟨β, h0, h1, ?_⟩
      unfold gap; rw [hi]; unfold partWay; simp only; ring
    · exact ⟨0, le_rfl, zero_le_one, by unfold gap; rw [hne f hfi]; ring⟩
  have done : ∀ {b l}, LeadDone col x y Ξ b l → LeadDone col x' y Ξ b l := by
    rintro b l ⟨⟨f, hf, hc⟩, e1, e2⟩
    have hli : l ≠ i := fun e' => hy (e' ▸ e2)
    exact ⟨⟨f, (F f).2 hf, hc⟩, by rw [hne l hli]; exact e1, by rw [hne l hli]; exact e2⟩
  have waits : ∀ {b l}, LeadWaits x y Ξ b l → LeadWaits x' y Ξ b l := by
    rintro b l ⟨e1, e2⟩
    have hli : l ≠ i := fun e' => hy (e' ▸ e2)
    exact ⟨by rw [hne l hli]; exact e1, by rw [hne l hli]; exact e2⟩
  have tow : ∀ {b f v v'}, Foll n (x f).1 → Towards x b f v → 0 < v * v' → Towards x' b f v' := by
    intro b f v v' hf ht hv
    unfold Towards
    rw [h.same_abs h' hf]
    rcases ht with ⟨a, o⟩ | ⟨a, o⟩
    · exact .inl ⟨by by_contra hc; push Not at hc; nlinarith, o⟩
    · exact .inr ⟨by by_contra hc; push Not at hc; nlinarith, o⟩
  have ne0 : ∀ f, Foll n (x f).1 → (gap col x' Ξ f ≠ 0 ∨ gap col y Ξ f ≠ 0) →
      gap col x Ξ f ≠ 0 ∨ gap col y Ξ f ≠ 0 := by
    intro f hf hc
    obtain ⟨s, -, -, eg⟩ := G f hf
    by_contra hn
    push Not at hn
    rw [eg, hn.1, hn.2] at hc
    norm_num at hc
  refine ⟨fun f hf' => ?_, fun f hf' hg => ?_, fun f hf' hg => ?_, fun f hf' hg b l hl' ho hcal => ?_,
    fun b l hl' => ?_, fun f hf' hg => ?_⟩
  · have hf := (F f).1 hf'
    obtain ⟨a1, a2, a3⟩ := hF.foll f hf
    obtain ⟨s, s0, s1, eg⟩ := G f hf
    refine ⟨a1.trans (h.same_abs h' hf).symm, ?_, a3⟩
    rw [abs_le] at a2 a3 ⊢
    rw [eg]; constructor <;> nlinarith
  · have hf := (F f).1 hf'
    obtain ⟨s, s0, s1, eg⟩ := G f hf
    by_cases hsame : 0 < gap col x Ξ f * gap col x' Ξ f
    · obtain ⟨b, l, hl, hcal, ht, hd⟩ := hF.back f hf (fun e' => by rw [e', zero_mul] at hsame; exact lt_irrefl _ hsame)
      refine ⟨b, l, (L b l).2 hl, h.same_caller h' hcal, tow hf ht hsame, fun hlt => done (hd ?_)⟩
      generalize gap col x' Ξ f = z at *
      generalize gap col x Ξ f = a at *
      generalize gap col y Ξ f = c at *
      rcases lt_or_ge 0 a with ha | ha
      · have hz : 0 < z := by by_contra hc; push Not at hc; nlinarith
        have : c < z := by by_contra hc; push Not at hc; nlinarith
        have : c < a := by by_contra hc; push Not at hc; nlinarith
        nlinarith
      · have ha : a < 0 := lt_of_le_of_ne ha fun e' => by rw [e', zero_mul] at hsame; exact lt_irrefl _ hsame
        have hz : z < 0 := by by_contra hc; push Not at hc; nlinarith
        have : z < c := by by_contra hc; push Not at hc; nlinarith
        have : a < c := by by_contra hc; push Not at hc; nlinarith
        nlinarith
    · have hsy : 0 < gap col y Ξ f * gap col x' Ξ f ∧
          gap col y Ξ f * gap col x' Ξ f ≥ gap col x' Ξ f ^ 2 := by
        generalize gap col x' Ξ f = z at *
        generalize gap col x Ξ f = a at *
        generalize gap col y Ξ f = c at *
        push Not at hsame
        have key : c * z ≥ z ^ 2 := by
          have : z ^ 2 = (1 - s) * (a * z) + s * (c * z) := by rw [sq]; nth_rewrite 1 [eg]; ring
          rcases s1.eq_or_lt with rfl | s1
          · nlinarith
          · have p := mul_nonneg (sub_pos.2 s1).le (neg_nonneg.2 hsame)
            by_contra hc
            push Not at hc
            have hz2 : 0 < z ^ 2 := by positivity
            rcases le_or_gt 0 (c * z) with q | q
            · nlinarith [mul_nonneg (sub_pos.2 s1).le q]
            · nlinarith [mul_nonneg s0 (neg_pos.2 q).le]
        exact ⟨lt_of_lt_of_le (by positivity) key, key⟩
      obtain ⟨b, l, hl, hcal, ht, -⟩ := hF.out f hf (fun e' => by rw [e', zero_mul] at hsy; exact lt_irrefl _ hsy.1)
      refine ⟨b, l, (L b l).2 hl, h.same_caller h' hcal, tow hf ht hsy.1, fun hlt => ?_⟩
      exfalso; nlinarith [hsy.2]
  · have hf := (F f).1 hf'
    obtain ⟨s, s0, s1, eg⟩ := G f hf
    obtain ⟨b, l, hl, hcal, ht, hd⟩ := hF.out f hf hg
    refine ⟨b, l, (L b l).2 hl, h.same_caller h' hcal, tow hf ht (mul_self_pos.2 hg), fun hlt => ?_⟩
    refine (hd ?_).imp_right waits
    rw [eg] at hlt
    by_contra hc
    push Not at hc
    nlinarith
  · have hf := (F f).1 hf'
    obtain ⟨s, s0, s1, eg⟩ := G f hf
    rw [h.same_abs h' hf] at ho
    refine done (hF.own f hf ?_ b l ((L b l).1 hl') ho (h'.same_caller h hcal))
    rcases hg with hg | hg
    · by_contra hc
      push Not at hc
      rw [eg] at hg
      nlinarith [hc.1, hc.2]
    · exact .inr hg
  · have hl := (L b l).1 hl'
    rcases hF.lead b l hl with hd | hd | hd | hd
    · exact .inl (done hd)
    · exact .inr (.inl (waits hd))
    · refine .inr (.inr (.inl ?_))
      obtain ⟨e1, e2, a1, a2, a3, f, hcal, ey, eg, ht⟩ := hd
      have hfi : f ≠ i := fun e' => hy (e' ▸ ey)
      have g1 : gap col x' Ξ f = gap col x Ξ f := by unfold gap; rw [hne f hfi]
      have ht' : Towards x' b f (gap col x Ξ f) := by
        unfold Towards; rw [hne f hfi]; exact ht
      have cal' := h.same_caller h' hcal
      by_cases hli : l = i
      · subst hli
        refine ⟨?_, e2, a1, ?_, ?_, f, cal', by rw [hne f hfi]; exact ey, by rw [g1]; exact eg,
          by rw [g1]; exact ht'⟩
        · rw [hi]; unfold partWay; simp only; rw [e1, e2]; ring
        · rw [hi]; unfold partWay; simp only; nlinarith
        · rw [hi]; unfold partWay; simp only; nlinarith
      · exact ⟨by rw [hne l hli]; exact e1, e2, a1, by rw [hne l hli]; exact a2, by rw [hne l hli]; exact a3,
          f, cal', by rw [hne f hfi]; exact ey, by rw [g1]; exact eg, by rw [g1]; exact ht'⟩
    · refine .inr (.inr (.inr ?_))
      obtain ⟨rest, hd⟩ := hd
      have hfi : ∀ f, Foll n (x f).1 → f ≠ i := fun f hf e' => hy (e' ▸ (rest f hf).2)
      refine ⟨fun f hf' => ?_, ?_⟩
      · have hf := (F f).1 hf'
        rw [hne f (hfi f hf)]; exact rest f hf
      by_cases hli : l = i
      · subst hli
        rcases hd with ⟨f, hf, ho, s, s', s0, s1, s2, ex, ey⟩ | ⟨ab, e1, e2, a1, a2⟩
        · refine .inl ⟨f, (F f).2 hf, by rw [h.same_abs h' hf]; exact ho, s + β * (s' - s), s', s0,
            by nlinarith, by nlinarith, ?_, by rw [h.same_signal h' hf]; exact ey⟩
          rw [hi, h.same_signal h' hf, ex, ey, mix_onWay]
        · refine .inr ⟨fun f hf => ab f ((F f).1 hf), ?_, e2, ?_, a2⟩
          · rw [hi]; unfold partWay; simp only; rw [e1, e2]; ring
          · rw [hi]; unfold partWay; simp only; nlinarith
      · rw [hne l hli]
        rcases hd with ⟨f, hf, ho, s, s', s0, s1, s2, ex, ey⟩ | ⟨ab, hd⟩
        · exact .inl ⟨f, (F f).2 hf, by rw [h.same_abs h' hf]; exact ho, s, s', s0, s1, s2,
            by rw [h.same_signal h' hf]; exact ex, by rw [h.same_signal h' hf]; exact ey⟩
        · exact .inr ⟨fun f hf => ab f ((F f).1 hf), hd⟩
  · have hf := (F f).1 hf'
    obtain ⟨o1, o2⟩ := hF.order f hf (ne0 f hf hg)
    exact ⟨fun f' hf2 hg' => o1 f' ((F f').1 hf2) (ne0 f' ((F f').1 hf2) hg'), fun b l hl =>
      ⟨fun hc => done ((o2 b l ((L b l).1 hl)).1 hc), fun hc =>
        ((o2 b l ((L b l).1 hl)).2 hc).imp waits done⟩⟩

/-! ## The heights may be counted from any level -/

/-- The heights counted from `v`. -/
def lower {n : ℕ} (v : ℝ) (x : Fin n → ℝ × ℝ) (j : Fin n) : ℝ × ℝ := ((x j).1, (x j).2 - v)

theorem lower_lower {n : ℕ} (v : ℝ) (x : Fin n → ℝ × ℝ) : lower (-v) (lower v x) = x := by
  funext j; unfold lower; ext <;> simp

theorem lower_eq {n : ℕ}
    {v : ℝ} {j j' : Fin n} {x y : Fin n → ℝ × ℝ} (h : y j = x j') : lower v y j = lower v x j' := by
  unfold lower; rw [h]

theorem rowOf_shift {n m : ℕ} {col : Fin n → Fin m} {Ξ : ℝ}
    (v : ℝ) (f : Fin n) : rowOf col (Ξ - v) f = rowOf col Ξ f - v := by
  unfold rowOf row; ring

theorem gap_shift {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {Ξ : ℝ}
    (v : ℝ) (f : Fin n) : gap col (lower v x) (Ξ - v) f = gap col x Ξ f := by
  unfold gap; rw [rowOf_shift]; unfold lower; ring

theorem way_shift {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {Ξ : ℝ}
    {v b s : ℝ} {l f : Fin n} (h : y l = onWay b Ξ (signalFor col x b Ξ f) s) :
    lower v y l = onWay b (Ξ - v) (signalFor col (lower v x) b (Ξ - v) f) s := by
  unfold lower; rw [h]; unfold onWay signalFor sig
  refine Prod.ext rfl ?_
  simp only; ring

theorem serve_shift {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {Ξ : ℝ}
    (v : ℝ) (h : Serve col x y Ξ) : Serve col (lower v x) (lower v y) (Ξ - v) := by
  refine ⟨h.two, fun f hf => ?_, fun b l hl => ?_⟩
  · obtain ⟨a, h1⟩ := h.foll f hf
    refine ⟨a, ?_⟩
    rw [rowOf_shift]
    rcases h1 with ⟨e1, h1⟩ | ⟨c1, c2, c3, b, l, hl, ho, e1, e2⟩
    · refine .inl ⟨lower_eq e1, ?_⟩
      unfold lower; simp only
      exact h1.imp (fun h => by rw [h]) (fun h => by rw [h])
    · refine .inr ⟨sub_le_sub_right c1 v, sub_le_sub_right c2 v, sub_le_sub_right c3 v, b, l, hl, ho, ?_,
        lower_eq e2⟩
      rw [← onWay_one b Ξ (signalFor col x b Ξ f)] at e1
      rw [way_shift e1, onWay_one]
  · obtain ⟨f, hf, ho, s, s', a1, a2, a3, a4, e1, e2, c1, c2⟩ := h.lead b l hl
    refine ⟨f, hf, ho, s, s', a1, a2, a3, a4, way_shift e1, way_shift e2, ?_, ?_⟩
    · rw [rowOf_shift]; intro hc e'; exact c1 hc (sub_left_inj.1 e')
    · rw [rowOf_shift]; intro hc; exact sub_left_inj.2 (c2 hc)

theorem finish_shift {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {Ξ : ℝ}
    (v : ℝ) (h : Finish col x y Ξ) : Finish col (lower v x) (lower v y) (Ξ - v) := by
  have done : ∀ {b l}, LeadDone col x y Ξ b l → LeadDone col (lower v x) (lower v y) (Ξ - v) b l := by
    rintro b l ⟨a, e1, e2⟩
    exact ⟨a, by rw [rowOf_shift]; unfold lower; rw [e1], lower_eq e2⟩
  have waits : ∀ {b l}, LeadWaits x y Ξ b l → LeadWaits (lower v x) (lower v y) (Ξ - v) b l := by
    rintro b l ⟨e1, e2⟩
    exact ⟨by unfold lower; rw [e1], lower_eq e2⟩
  refine ⟨fun f hf => ?_, fun f hf => ?_, fun f hf => ?_, fun f hf => ?_, fun b l hl => ?_, fun f hf => ?_⟩
  · rw [gap_shift, gap_shift]; exact h.foll f hf
  · rw [gap_shift, gap_shift]
    intro hg
    obtain ⟨b, l, hl, hc, ht, hd⟩ := h.back f hf hg
    exact ⟨b, l, hl, hc, ht, fun hx => done (hd hx)⟩
  · rw [gap_shift, gap_shift]
    intro hg
    obtain ⟨b, l, hl, hc, ht, hd⟩ := h.out f hf hg
    exact ⟨b, l, hl, hc, ht, fun hx => (hd hx).imp_right waits⟩
  · rw [gap_shift, gap_shift]
    exact fun hg b l hl ho hc => done (h.own f hf hg b l hl ho hc)
  · rcases h.lead b l hl with hd | hd | ⟨e1, e2, a1, a2, a3, f, hc, ey, eg, ht⟩ | ⟨rest, hd⟩
    · exact .inl (done hd)
    · exact .inr (.inl (waits hd))
    · refine .inr (.inr (.inl ⟨e1, e2, ?_, sub_le_sub_right a2 v, sub_le_sub_right a3 v, f, hc, lower_eq ey, ?_, ?_⟩))
      · rw [rowOf_shift]; exact sub_le_sub_right a1 v
      · rw [gap_shift]; exact eg
      · rw [gap_shift]; exact ht
    · refine .inr (.inr (.inr ⟨fun f hf => ⟨?_, lower_eq (rest f hf).2⟩, ?_⟩))
      · rw [rowOf_shift, ← (rest f hf).1]; rfl
      · rcases hd with ⟨f, hf, ho, s, s', a1, a2, a3, e1, e2⟩ | ⟨ab, e1, e2, a1, a2⟩
        · exact .inl ⟨f, hf, ho, s, s', a1, a2, a3, way_shift e1, way_shift e2⟩
        · exact .inr ⟨ab, e1, e2, sub_le_sub_right a1 v, sub_le_sub_right a2 v⟩
  · rw [gap_shift, gap_shift]
    intro hg
    obtain ⟨o1, o2⟩ := h.order f hf hg
    exact ⟨fun f' hf' hg' => o1 f' hf' (by rwa [gap_shift, gap_shift] at hg'), fun b l hl =>
      ⟨fun hc => done ((o2 b l hl).1 hc), fun hc => ((o2 b l hl).2 hc).imp waits done⟩⟩

/-! ## What a robot sees -/

/-- `Q` contains all robots except `i`. -/
def Sight {n m : ℕ} (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (i : Fin n) (Q : GridView m) : Prop :=
  ∀ q, q ∈ Q ↔ ∃ j, j ≠ i ∧ q = (x j, col j)

theorem Sight.mem {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {i : Fin n} {Q : GridView m}
    (hQ : Sight x col i Q) {j : Fin n} (hj : j ≠ i) : (x j, col j) ∈ Q := (hQ _).2 ⟨j, hj, rfl⟩

theorem Sight.all {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {i : Fin n} {Q : GridView m}
    (hQ : Sight x col i Q) (h0 : (x i).2 = 0) (q : (ℝ × ℝ) × Fin m) :
    q ∈ insert ((((x i).1, 0) : ℝ × ℝ), col i) Q ↔ ∃ j, q = (x j, col j) := by
  have e0 : (((x i).1, 0) : ℝ × ℝ) = x i := Prod.ext rfl h0.symm
  rw [e0, Finset.mem_insert, hQ]
  constructor
  · rintro (rfl | ⟨j, -, rfl⟩)
    · exact ⟨i, rfl⟩
    · exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    by_cases hj : j = i
    · subst hj; exact .inl rfl
    · exact .inr ⟨j, hj, rfl⟩

theorem Team.sees_near {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i : Fin n}
    {Q : GridView m} (h : Team x col e) (hQ : Sight x col i Q) :
    ∀ q ∈ Q, ∀ b, Base n b → Wide q.1.1 b → Near q.1.1 b := by
  intro q hq b hb hw
  obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
  exact h.lead_near ⟨hb, hw⟩

theorem Team.sees_tight {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i : Fin n}
    {Q : GridView m} (h : Team x col e) (hQ : Sight x col i Q) : Tight n (pts Q (x i).1) := by
  intro p hp b hb hw
  rcases Finset.mem_insert.1 hp with rfl | hp
  · exact h.lead_near (j := i) ⟨hb, hw⟩
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    exact h.sees_near hQ q hq b hb hw

/-! ## The service: what a robot sees satisfies `Serving` -/

theorem serving {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ : ℝ}
    (h : Team x col e) (hS : Serve col x y Ξ) {R : GridView m}
    (hR : ∀ q, q ∈ R ↔ ∃ j, q = (x j, col j)) (todo : ∃ f, Foll n (x f).1 ∧ (x f).2 ≠ rowOf col Ξ f) :
    Serving n (palette col) R Ξ := by
  have mem : ∀ j, (x j, col j) ∈ R := fun j => (hR _).2 ⟨j, rfl⟩
  refine ⟨h.n5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨j, rfl⟩ := (hR q).1 hq
    exact ⟨e j, (e j).isLt, h.cell j⟩
  · intro k hk
    refine ⟨_, mem (e.symm ⟨k, hk⟩), ?_⟩
    have := h.cell (e.symm ⟨k, hk⟩)
    rwa [Equiv.apply_symm_apply] at this
  · intro q hq q' hq' k hk hk'
    obtain ⟨j, rfl⟩ := (hR q).1 hq
    obtain ⟨j', rfl⟩ := (hR q').1 hq'
    have a := (h.cell j).index hk.near
    have a' := (h.cell j').index hk'.near
    rw [e.injective (Fin.ext (a.trans a'.symm))]
  · ext c
    constructor
    · intro hc
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hc
      obtain ⟨j, rfl⟩ := (hR q).1 hq
      exact mem_palette col j
    · intro hc
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc
      exact Finset.mem_image.2 ⟨_, mem j, rfl⟩
  · obtain ⟨a, a', haa⟩ := h.two
    exact Finset.one_lt_card.2 ⟨_, mem_palette col a, _, mem_palette col a', haa⟩
  · intro q hq
    obtain ⟨j, rfl⟩ := (hR q).1 hq
    obtain ⟨j', hne, hc⟩ := h.twice j
    refine ⟨_, mem j', fun e' => hne ?_, hc⟩
    have e1 : (x j').1 = (x j).1 := congrArg (fun q : (ℝ × ℝ) × Fin m => q.1.1) e'
    have a := h.cell j'
    rw [e1] at a
    exact e.injective (Fin.ext (a.index (h.cell j).near))
  · intro q hq b hb hn
    obtain ⟨l, rfl⟩ := (hR q).1 hq
    obtain ⟨f, hf, ho, s, -, s0, s1, -, -, ex, -⟩ := hS.lead b l ⟨hb, wide_of_near hn⟩
    obtain ⟨-, -, a1, -, a2, a3, -⟩ := h.way_facts (col := col) (Ξ := Ξ) hb hf ho s0 s1
    show (x l).2 ≤ Ξ ∧ |(x l).1 - b| ^ 2 + ((x l).2 - Ξ) ^ 2 ≤ (1 / 3) ^ 2 ∧ ((x l).1 = b → (x l).2 = Ξ)
    rw [ex]
    refine ⟨a1, by rw [a2]; nlinarith, fun e' => ?_⟩
    rw [a3 e', onWay_zero]
  · intro q hq hf
    obtain ⟨f, rfl⟩ := (hR q).1 hq
    obtain ⟨-, ⟨-, hg⟩ | ⟨c1, c2, c3, b, l, hl, ho, ex, -⟩⟩ := hS.foll f hf
    · exact .inl hg
    by_cases hg : Good (palette col) Ξ (x f, col f)
    · exact .inl hg
    unfold Good at hg
    push Not at hg
    refine .inr ⟨lt_of_le_of_ne (c1.trans c2) (Ne.symm hg.2), lt_of_le_of_ne c3 hg.1, b, hl.1, _, mem l,
      h.lead_near hl, ex, rk_pos (mem_palette col f), rk_le _ _, ho, hf, fun q hq hqf hqo hne => ?_⟩
    obtain ⟨g, rfl⟩ := (hR q).1 hq
    by_contra hgg
    unfold Good at hgg
    push Not at hgg
    obtain ⟨-, ⟨-, hg'⟩ | ⟨-, -, -, b', l', hl', ho', ex', -⟩⟩ := hS.foll g hqf
    · exact hg'.elim hgg.1 hgg.2
    obtain rfl := own_unique hl.1 hl'.1 (h.onCol hqf) hqo ho'
    obtain rfl := h.lead_one hl hl'
    rw [ex, ← onWay_one b Ξ (signalFor col x b Ξ f)] at ex'
    exact hne (by rw [(h.signal_inj hl.1 hf ho hqf hqo zero_le_one le_rfl ex').2])
  · intro q hq b hb hn q' hq' k hs
    obtain ⟨l, rfl⟩ := (hR q).1 hq
    obtain ⟨g, rfl⟩ := (hR q').1 hq'
    obtain ⟨f, hf, ho, s, -, s0, s1, -, -, ex, -⟩ := hS.lead b l ⟨hb, wide_of_near hn⟩
    obtain ⟨hs1, k1, k2, hog, hg, -⟩ := hs
    obtain ⟨-, rfl, ek⟩ := h.way_decode hb hf ho hg hog s0 s1 k1 k2 (ex.symm.trans hs1)
    exact ek
  · obtain ⟨f, hf, hr⟩ := todo
    exact ⟨_, mem f, hf, hr⟩

/-- In the service no leader is outside its base. -/
theorem serve_inside {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ b : ℝ}
    (h : Team x col e) (hS : Serve col x y Ξ) {l : Fin n} (hl : Leads x b l) :
    ¬ Outside b (x l).1 := by
  obtain ⟨f, hf, ho, s, -, s0, s1, -, -, ex, -⟩ := hS.lead b l hl
  rw [ex]; exact (h.way_facts hl.1 hf ho s0 s1).2.1

/-! ## The service: the *Look* of a follower -/

theorem serve_foll_dest {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ : ℝ} {i
    : Fin n} {Q : GridView m} {t : ℝ × ℝ}
    (h : Team x col e) (hS : Serve col x y Ξ) (hQ : Sight x col i Q) (h0 : (x i).2 = 0)
    (todo : ∃ f, Foll n (x f).1 ∧ (x f).2 ≠ rowOf col Ξ f) (hf : Foll n (x i).1)
    (ht : FollowerStep n (palette col) Q (x i).1 t) : t = x i ∨ t = ((x i).1, rowOf col Ξ i) ∧
      ∃ b l, Leads x b l ∧ Own b (x i).1 ∧ x l = signalFor col x b Ξ i := by
  have e0 : (((x i).1, 0) : ℝ × ℝ) = x i := Prod.ext rfl h0.symm
  have hR := hQ.all h0
  have hv := serving h hS hR todo
  have hT : tidy n Q = Q := tidy_eq (h.sees_near hQ)
  have hself := Finset.mem_insert_self ((((x i).1, 0) : ℝ × ℝ), col i) Q
  have hin : ∀ q ∈ Q, q ∈ insert ((((x i).1, 0) : ℝ × ℝ), col i) Q := fun q hq => Finset.mem_insert_of_mem hq
  have h4 := p4_follower hv hT (h.sees_tight hQ) hf ht
  rw [e0] at h4
  refine h4.elim .inl fun h4 => ?_
  have h4 : t = ((x i).1, rowOf col Ξ i) := h4
  unfold FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ⟨-, ht⟩ | ⟨-, rfl⟩⟩ | ⟨-, ⟨-, rfl⟩ | ⟨ha, ⟨-, c', hc', Ξ', hR', hS'⟩ | ⟨-, rfl⟩⟩⟩
  · -- the signal of the own leader
    refine .inr ⟨h4, ?_⟩
    obtain ⟨b, hb, q, hq, hn, Ξ', k, hs, -, -, -⟩ := ht
    obtain ⟨l, hli, rfl⟩ := (hQ q).1 hq
    have hl : Leads x b l := ⟨hb, wide_of_near hn⟩
    obtain rfl : Ξ' = Ξ := hv.signal_height hb (hin _ hq) hn (T := ((x i).1, 0)) (h.onCol hf)
      (fun q hq hne => (Finset.mem_insert.1 hq).resolve_left fun e => hne (by rw [e])) hs
    obtain ⟨f, hff, ho, s, -, s0, s1, -, -, ex, -⟩ := hS.lead b l hl
    obtain ⟨hs1, k1, k2, hog, -, -⟩ := hs
    obtain ⟨-, rfl, rfl⟩ := h.way_decode hb hff ho hf hog s0 s1 k1 k2 (ex.symm.trans hs1)
    exact ⟨b, l, hl, ho, hs1⟩
  · exact .inl e0
  · exact .inl e0
  · -- all leaders are on their base columns, so nobody is in transit
    left
    have hgood : ∀ q ∈ insert ((((x i).1, 0) : ℝ × ℝ), col i) Q, Foll n q.1.1 → Good (palette col) Ξ q := by
      intro q hq hqf
      by_contra hg
      obtain ⟨b, hb, ho, l, hl, hln, hs, -⟩ := hv.transit hq hqf hg
      have hlQ : l ∈ Q := (Finset.mem_insert.1 hl).resolve_left fun e =>
        hf b hb (by rw [e] at hln; exact hln)
      have hlb : l.1.1 = b := by
        by_contra hne
        exact ha ⟨b, hb, l, hlQ, wide_of_near hln, hne⟩
      have e1 := (hv.disc l hl b hb hln).2.2 hlb
      have e2 := sig_below (Ξ := Ξ) hb (hv.onCol hq hqf) ho hqf hs.2.1 hs.2.2.1
      rw [← hs.1, e1] at e2
      exact lt_irrefl _ e2
    rcases hgood _ hself hf with h0' | h0'
    · have h0' : (0 : ℝ) = Ξ := h0'
      have hgood' : ∀ q ∈ insert ((((x i).1, 0) : ℝ × ℝ), c') Q, Foll n q.1.1 → Good (palette col) 0 q := by
        intro q hq hqf
        rcases Finset.mem_insert.1 hq with rfl | hq
        · exact .inl rfl
        · rw [h0']; exact hgood q (hin q hq) hqf
      have hr : row Ξ' (rk (palette col) c') = 0 := by
        rcases pattern_of_good hgood' hR'.1.1 with ⟨-, h'⟩ | ⟨r, h1, h'⟩
        · have h1 := h' _ (Finset.mem_insert_self _ _) hf
          have : (0 : ℝ) ≤ rk (palette col) c' := Nat.cast_nonneg _
          unfold Right row at h1
          simp only at h1
          linarith
        · rw [(h' _ (Finset.mem_insert_self _ _) hf).2]; exact h1.symm
      have hno : ¬ ∃ b, Needs n (palette col) (insert (((x i).1, 0), c') Q) Ξ' (x i).1 c' b := by
        rintro ⟨b, hb, -, l, hl, h1, -, h2⟩
        apply h2
        rw [hr]
        rcases Finset.mem_insert.1 hl with rfl | hl
        · rfl
        · rw [h0']
          exact (hv.disc l (hin l hl) b hb (by unfold Near; rw [h1]; norm_num)).2.2 h1
      rcases hS' with ⟨-, rfl⟩ | ⟨-, ⟨⟨hx, -⟩, -⟩ | ⟨-, rfl⟩⟩
      · exact e0
      · exact absurd hx hno
      · rw [hr]; exact e0
    · rw [h4]
      exact Prod.ext rfl (h0'.symm.trans h0.symm)
  · exact .inl e0

/-- The *Look* of a follower keeps the service. -/
theorem serve_foll {n m : ℕ} {x y y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ β : ℝ} {i
    : Fin n} {Q : GridView m} {t : ℝ × ℝ}
    (h : Team x col e) (hS : Serve col x y Ξ) (hQ : Sight x col i Q) (h0 : (x i).2 = 0)
    (todo : ∃ f, Foll n (x f).1 ∧ (x f).2 ≠ rowOf col Ξ f) (hf : Foll n (x i).1)
    (ht : FollowerStep n (palette col) Q (x i).1 t) (hy : y i = x i) (b0 : 0 ≤ β) (b1 : β ≤ 1)
    (hi : y' i = partWay (x i) t β) (hne : ∀ j, j ≠ i → y' j = y j) : Serve col x y' Ξ := by
  have trivial_ : y' i = x i → Serve col x y' Ξ := fun h1 => by
    rwa [show y' = y from funext fun j => by by_cases hj : j = i
                                             · rw [hj, h1, hy]
                                             · exact hne j hj]
  have lne : ∀ {b l}, Leads x b l → l ≠ i := fun hl e' => h.not_foll hl (e' ▸ hf)
  by_cases hr : (x i).2 = rowOf col Ξ i
  · refine trivial_ ?_
    rcases serve_foll_dest h hS hQ h0 todo hf ht with rfl | ⟨rfl, -⟩
    · rw [hi, mix_self]
    · rw [hi, ← hr]; exact mix_self _ _
  rcases serve_foll_dest h hS hQ h0 todo hf ht with rfl | ⟨rfl, b, l, hl, ho, ex⟩
  · exact trivial_ (by rw [hi, mix_self])
  have hle : rowOf col Ξ i ≤ (x i).2 ∧ (x i).2 ≤ Ξ := by
    have := rowOf_le col Ξ i
    rcases (hS.foll i hf).2 with ⟨-, e1 | e1⟩ | ⟨c1, c2, c3, -⟩
    · rw [e1]; constructor <;> linarith
    · exact absurd e1 hr
    · exact ⟨c1.trans c2, c3⟩
  -- the leader is at rest
  have ey : y l = x l := by
    obtain ⟨g, hg, hog, s, s', s0, s1, s0', s1', e1, e2, c1, c2⟩ := hS.lead b l hl
    obtain ⟨rfl, rfl⟩ := h.signal_inj hl.1 hg hog hf ho s0 s1 (e1.symm.trans ex)
    have : s' = 1 := by
      by_contra hs
      exact hr (c2 (lt_of_le_of_ne s1' hs))
    rw [e2, e1, this]
  refine ⟨hS.two, fun g hg => ?_, fun b l hl => ?_⟩
  · by_cases hgi : g = i
    · subst hgi
      rw [hi]
      refine ⟨by unfold partWay; simp, .inr ⟨?_, ?_, hle.2, b, l, hl, ho, ex, by rw [hne l (lne hl)]; exact ey⟩⟩
      · unfold partWay; simp only; nlinarith [hle.1]
      · unfold partWay; simp only; nlinarith [hle.1]
    · rw [hne g hgi]
      obtain ⟨a, hc⟩ := hS.foll g hg
      refine ⟨a, hc.imp_right fun ⟨c1, c2, c3, b, l, hl, ho, d1, d2⟩ =>
        ⟨c1, c2, c3, b, l, hl, ho, d1, by rw [hne l (lne hl)]; exact d2⟩⟩
  · rw [hne l (lne hl)]; exact hS.lead b l hl

/-! ## The service: the *Look* of a leader -/

theorem serve_lead_dest {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ σ b :
    ℝ} {i : Fin n} {Q : GridView m} {t : ℝ × ℝ}
    (h : Team x col e) (hS : Serve col x y Ξ) (hQ : Sight x col i Q) (h0 : (x i).2 = 0)
    (todo : ∃ f, Foll n (x f).1 ∧ (x f).2 ≠ rowOf col Ξ f) (hl : Leads x b i)
    (ht : LeaderStep σ n (palette col) Q b (x i).1 t) : t = x i ∨
      (∀ f, Foll n (x f).1 → Own b (x f).1 → x i = signalFor col x b Ξ f → rowOf col Ξ f < (x f).2 →
        (x f).2 ≤ Ξ → False) ∧
      ∃ f, Foll n (x f).1 ∧ Own b (x f).1 ∧ ∃ s s' : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ s' ∧ s' ≤ 1 ∧
        x i = onWay b Ξ (signalFor col x b Ξ f) s ∧ t = onWay b Ξ (signalFor col x b Ξ f) s' ∧
        (s < s' → (x f).2 ≠ rowOf col Ξ f) ∧ (s' < s → (x f).2 = rowOf col Ξ f) := by
  have e0 : (((x i).1, 0) : ℝ × ℝ) = x i := Prod.ext rfl h0.symm
  have hR := hQ.all h0
  have hv := serving h hS hR todo
  have hT : tidy n Q = Q := tidy_eq (h.sees_near hQ)
  have hself := Finset.mem_insert_self ((((x i).1, 0) : ℝ × ℝ), col i) Q
  have hin : ∀ q ∈ Q, q ∈ insert ((((x i).1, 0) : ℝ × ℝ), col i) Q := fun q hq => Finset.mem_insert_of_mem hq
  have hb := hl.1
  have fne : ∀ {f}, Foll n (x f).1 → f ≠ i := fun hf e' => h.not_foll hl (e' ▸ hf)
  have hd : ∀ {b l}, Leads x b l → (x l).2 ≤ Ξ ∧ |(x l).1 - b| ^ 2 + ((x l).2 - Ξ) ^ 2 ≤ (1 / 3) ^ 2 ∧
      ((x l).1 = b → (x l).2 = Ξ) := fun {b l} hl => hv.disc _ ((hR _).2 ⟨l, rfl⟩) b hl.1 (h.lead_near hl)
  unfold LeaderStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, rfl⟩ | ⟨hl0, ⟨⟨-, hB⟩, -⟩ | ⟨-, ht⟩⟩
  · exact .inl e0
  · exfalso
    rcases hB with hB | ⟨q, hq, b', hb', -, hw, hB⟩
    · exact serve_inside h hS hl hB
    · obtain ⟨l, -, rfl⟩ := (hQ q).1 hq
      exact serve_inside h hS ⟨hb', hw⟩ hB
  -- no follower obeys this leader
  have idle : ∀ {b l}, Leads x b l → (¬ ∃ Ξ, Two.Live n (palette col) Q b (x l) Ξ) → ∀ f, Foll n (x f).1 →
      Own b (x f).1 → Good (palette col) Ξ (x f, col f) := by
    intro b l hl hno f hf ho
    by_contra hg
    obtain ⟨b', hb', ho', q, hq, hqn, hs, -⟩ := hv.transit ((hR _).2 ⟨f, rfl⟩) hf hg
    obtain rfl := own_unique hl.1 hb' (h.onCol hf) ho ho'
    obtain ⟨l', rfl⟩ := (hR q).1 hq
    obtain rfl := h.lead_one hl (j' := l') ⟨hb', wide_of_near hqn⟩
    obtain ⟨g1, g2, -⟩ := (hv.place _ ((hR _).2 ⟨f, rfl⟩) hf).resolve_left hg
    exact hno ⟨Ξ, _, hQ.mem (fne hf), _, ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
      fun r hr => hs.2.2.2.2.2 r (hin r hr)⟩, g1, g2.le⟩
  have hl0' : ¬ ∃ Ξ, Two.Live n (palette col) Q b (x i) Ξ := by rw [← e0]; exact hl0
  have good0 := idle hl hl0'
  have nolive : ∀ f, Foll n (x f).1 → Own b (x f).1 → x i = signalFor col x b Ξ f → rowOf col Ξ f < (x f).2 →
      (x f).2 ≤ Ξ → False := by
    intro f hf ho ex c1 c2
    refine hl0' ⟨Ξ, _, hQ.mem (fne hf), rk (palette col) (col f), ⟨ex, rk_pos (mem_palette col f), rk_le _ _,
      ho, hf, fun q hq hqf hqo _ => ?_⟩, c1, c2⟩
    obtain ⟨g, -, rfl⟩ := (hQ q).1 hq
    exact good0 g hqf hqo
  have side0 : SideOK n (palette col) Q b ((x i).1, 0) Ξ := by
    refine ⟨fun q hq hqf hqo => ?_, ?_⟩
    · obtain ⟨g, -, rfl⟩ := (hQ q).1 hq
      exact good0 g hqf hqo
    · rw [e0]; exact hd hl
  -- the rule SIGNAL
  have sg : SignalStep σ n (palette col) Q b (x i).1 Ξ t → t = x i ∨
      ∃ f, Foll n (x f).1 ∧ Own b (x f).1 ∧ ∃ s s' : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ s' ∧ s' ≤ 1 ∧
        x i = onWay b Ξ (signalFor col x b Ξ f) s ∧ t = onWay b Ξ (signalFor col x b Ξ f) s' ∧
        (s < s' → (x f).2 ≠ rowOf col Ξ f) ∧ (s' < s → (x f).2 = rowOf col Ξ f) := by
    rintro (⟨⟨u0, v0⟩, ⟨-, q, hq, hqt, -, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨hnb, ⟨-, q, hq, hqt, ⟨s, s0, r1, r2⟩, rfl⟩ | ⟨hno, rfl⟩⟩)
    · obtain ⟨f, -, rfl⟩ := (hQ q).1 hq
      refine .inr ⟨f, hqt.1, hqt.2.1, 0, 1, le_rfl, zero_le_one, zero_le_one, le_rfl, ?_, ?_, fun _ => hqt.2.2,
        fun hc => absurd hc (by norm_num)⟩
      · rw [onWay_zero]; exact Prod.ext u0 (h0.trans v0)
      · rw [onWay_one]; rfl
    · exact .inl e0
    · obtain ⟨f, -, rfl⟩ := (hQ q).1 hq
      have ex : x i = onWay b Ξ (signalFor col x b Ξ f) s := by
        refine Prod.ext ?_ ?_
        · show (x i).1 = b + s * _
          have : (x i).1 - b = s * ((signalFor col x b Ξ f).1 - b) := r1
          linarith
        · show (x i).2 = Ξ + s * _
          have : 0 - Ξ = s * ((signalFor col x b Ξ f).2 - Ξ) := r2
          linarith
      have s1 : s ≤ 1 := by
        obtain ⟨σ', a, d, hσ, -, -, hc, -, e'⟩ := h.signal_form (col := col) hb hqt.1 hqt.2.1
        have h2 := (hd hl).2.1
        have hσ2 : σ' ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
        rw [ex, e' Ξ, sq_abs] at h2
        have : ((onWay b Ξ (b + σ' * a, Ξ - d) s).1 - b) ^ 2 + ((onWay b Ξ (b + σ' * a, Ξ - d) s).2 - Ξ) ^ 2 =
            s ^ 2 * (σ' ^ 2 * a ^ 2 + d ^ 2) := by unfold onWay; simp only; ring
        rw [this, hσ2, one_mul, hc] at h2
        nlinarith
      exact .inr ⟨f, hqt.1, hqt.2.1, s, 1, s0.le, s1, zero_le_one, le_rfl, ex, by rw [onWay_one]; rfl,
        fun _ => hqt.2.2, fun hc => absurd hc (not_lt.2 s1)⟩
    · obtain ⟨f, hf, ho, s, -, s0, s1, -, -, ex, -⟩ := hS.lead b i hl
      refine .inr ⟨f, hf, ho, s, 0, s0, s1, le_rfl, zero_le_one, ex, (onWay_zero _ _ _).symm,
        fun hc => absurd hc (not_lt.2 s0), fun hs => ?_⟩
      by_contra hr
      refine hno ⟨_, hQ.mem (fne hf), ⟨hf, ho, hr⟩, s, hs, ?_, ?_⟩
      · show (x i).1 - b = s * ((signalFor col x b Ξ f).1 - b)
        rw [ex]; unfold onWay; simp only; ring
      · show 0 - Ξ = s * ((signalFor col x b Ξ f).2 - Ξ)
        rw [← h0, ex]; unfold onWay; simp only; ring
  have sg' := fun ht => (sg ht).imp_right fun h => And.intro nolive h
  rcases ht with ⟨-, ⟨-, Ξ₁, hJ, ht⟩ | ⟨-, rfl⟩⟩ | ⟨hno, ht⟩
  · obtain ⟨r, hr, hro, -⟩ := h.served_ne hb i
    obtain rfl : Ξ = Ξ₁ := sideOK_unique (hQ.mem (fne hr)) (mem_palette col r) hr hro side0 hJ.2
    exact sg' ht
  · exact .inl e0
  -- all followers are good
  have goodL : ∀ {b' l}, Leads x b' l → ∀ f, Foll n (x f).1 → Own b' (x f).1 →
      Good (palette col) Ξ (x f, col f) := by
    intro b' l hl'
    by_cases hbb : b' = b
    · subst hbb; exact good0
    · refine idle hl' fun ⟨Ξ', hL⟩ => hno ⟨Ξ', b', hl'.1, hbb, _, hQ.mem fun e' => ?_, h.lead_near hl', hL⟩
      subst e'
      exact hbb (h.lead_base hl' hl)
  have good : ∀ q ∈ Q, Foll n q.1.1 → Good (palette col) Ξ q := by
    intro q hq hqf
    obtain ⟨f, -, rfl⟩ := (hQ q).1 hq
    by_contra hg
    obtain ⟨b', hb', ho', -⟩ := hv.transit ((hR _).2 ⟨f, rfl⟩) hqf hg
    obtain ⟨l, hl'⟩ := h.lead_ex hb'
    exact hg (goodL hl' f hqf ho')
  have hsv : Servable n (palette col) Q Ξ := by
    obtain ⟨f, hf, hr⟩ := todo
    exact ⟨good, _, hQ.mem (fne hf), hf, hr⟩
  -- two colours of followers: there is no reading
  have flat : ∀ Ξ', ¬ OnePattern n (palette col) Q Ξ' := by
    intro Ξ' hP
    rcases pattern_of_good good hP.1 with ⟨-, hall⟩ | ⟨r, -, hr⟩
    · obtain ⟨q, hq, hqf, hq'⟩ := hsv.2
      exact hq' (hall q hq hqf)
    · obtain ⟨f, f', hf, hf', hc⟩ := hS.two
      exact hc (rk_inj (mem_palette col f) (mem_palette col f')
        ((hr _ (hQ.mem (fne hf)) hf).2.trans (hr _ (hQ.mem (fne hf')) hf').2.symm))
  rcases ht with ⟨⟨Ξ', hR', -⟩, -⟩ | ⟨-, ⟨-, Ξ₂, hs₂, ht⟩ | ⟨hn, -⟩⟩
  · exact absurd hR'.1 (flat Ξ')
  · obtain rfl := servable_unique hsv hs₂
    rcases ht with ⟨-, ht⟩ | ⟨hnr, -⟩
    · exact sg' ht
    · refine absurd ?_ hnr
      unfold Ready
      rw [hT]
      refine ⟨side0, fun b' hb' _ q hq hw => ?_⟩
      obtain ⟨l, -, rfl⟩ := (hQ q).1 hq
      refine ⟨fun q hq hqf hqo => ?_, hd ⟨hb', hw⟩⟩
      exact good q hq hqf
  · exact absurd ⟨fun ⟨Ξ', hR'⟩ => flat Ξ' hR'.1, Ξ, hsv⟩ hn

/-- The *Look* of a leader keeps the service. -/
theorem serve_lead {n m : ℕ} {x y y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ β σ b :
    ℝ} {i : Fin n} {Q : GridView m} {t : ℝ × ℝ}
    (h : Team x col e) (hS : Serve col x y Ξ) (hQ : Sight x col i Q) (h0 : (x i).2 = 0)
    (todo : ∃ f, Foll n (x f).1 ∧ (x f).2 ≠ rowOf col Ξ f) (hl : Leads x b i)
    (ht : LeaderStep σ n (palette col) Q b (x i).1 t) (hy : y i = x i) (b0 : 0 ≤ β) (b1 : β ≤ 1)
    (hi : y' i = partWay (x i) t β) (hne : ∀ j, j ≠ i → y' j = y j) : Serve col x y' Ξ := by
  rcases serve_lead_dest h hS hQ h0 todo hl ht with rfl | ⟨nolive, f, hf, ho, s, s', s0, s1, s0', s1', ex, et, c1, c2⟩
  · rwa [show y' = y from funext fun j => by by_cases hj : j = i
                                             · rw [hj, hi, mix_self, hy]
                                             · exact hne j hj]
  have fne : ∀ {f}, Foll n (x f).1 → f ≠ i := fun hf e' => h.not_foll hl (e' ▸ hf)
  refine ⟨hS.two, fun g hg => ?_, fun b' l hl' => ?_⟩
  · rw [hne g (fne hg)]
    obtain ⟨a, hc | ⟨d1, d2, d3, b', l, hl', ho', d4, d5⟩⟩ := hS.foll g hg
    · exact ⟨a, .inl hc⟩
    refine ⟨a, ?_⟩
    by_cases hli : l = i
    · subst hli
      obtain rfl := h.lead_base hl' hl
      rcases (d1.trans d2).eq_or_lt with e1 | e1
      · exact .inl ⟨Prod.ext a (by linarith), .inr e1.symm⟩
      · exact (nolive g hg ho' d4 e1 d3).elim
    · exact .inr ⟨d1, d2, d3, b', l, hl', ho', d4, by rw [hne l hli]; exact d5⟩
  · by_cases hli : l = i
    · subst hli
      obtain rfl := h.lead_base hl' hl
      refine ⟨f, hf, ho, s, s + β * (s' - s), s0, s1, by nlinarith, by nlinarith, ex, ?_, fun hc => c1 ?_,
        fun hc => c2 ?_⟩
      · rw [hi, ← mix_onWay, ← ex, ← et]
      · by_contra hx; push Not at hx; nlinarith
      · by_contra hx; push Not at hx; nlinarith
    · rw [hne l hli]; exact hS.lead b' l hl'

/-- When all followers are on their rows, the end of the service is a state of the final phase. -/
theorem serve_finish {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {Ξ : ℝ} (hS : Serve col x y Ξ)
    (todo : ¬ ∃ f, Foll n (x f).1 ∧ (x f).2 ≠ rowOf col Ξ f) : Finish col x y Ξ := by
  push Not at todo
  have rest : ∀ f, Foll n (x f).1 → (x f).2 = rowOf col Ξ f ∧ y f = x f := by
    intro f hf
    have hr := todo f hf
    obtain ⟨a, ⟨e1, -⟩ | ⟨c1, c2, -⟩⟩ := hS.foll f hf
    · exact ⟨hr, e1⟩
    · exact ⟨hr, Prod.ext a (by linarith)⟩
  have gx : ∀ f, Foll n (x f).1 → gap col x Ξ f = 0 := fun f hf => sub_eq_zero.2 (rest f hf).1
  have gy : ∀ f, Foll n (x f).1 → gap col y Ξ f = 0 := fun f hf => by
    unfold gap; rw [(rest f hf).2]; exact gx f hf
  refine ⟨fun f hf => ?_, fun f hf hg => absurd (gx f hf) hg, fun f hf hg => absurd (gy f hf) hg,
    fun f hf hg => ?_, fun b l hl => ?_, fun f hf hg => ?_⟩
  · rw [gx f hf, gy f hf, abs_zero, (rest f hf).2]; exact ⟨rfl, by norm_num, by norm_num⟩
  · rw [gx f hf, gy f hf] at hg; exact absurd hg (by simp)
  · obtain ⟨f, hf, ho, s, s', s0, s1, s0', s1', ex, ey, c1, -⟩ := hS.lead b l hl
    exact .inr (.inr (.inr ⟨rest, .inl ⟨f, hf, ho, s, s', s0', not_lt.1 fun hc => c1 hc (rest f hf).1, s1,
      ex, ey⟩⟩))
  · rw [gx f hf, gy f hf] at hg; exact absurd hg (by simp)

/-! ## The final phase: the reading is `Ξ` -/

/-- A follower with a call, now or as its aim, has the colour of all calls. -/
theorem finish_two_right {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ : ℝ}
    (h : Team x col e) (hF : Finish col x y Ξ) : ∃ f, Foll n (x f).1 ∧ gap col x Ξ f = 0 := by
  by_contra hno
  push Not at hno
  obtain ⟨b, hb⟩ := Team.base_ex n
  obtain ⟨f, f', hf, hf', ho, ho', hlt⟩ := h.served_two hb
  have hc : col f = col f' := (hF.order f' hf' (.inl (hno f' hf'))).1 f hf (.inl (hno f hf))
  obtain ⟨b₂, l, hl, hcal, ht, -⟩ := hF.back f' hf' (hno f' hf')
  rcases ht with ⟨-, o⟩ | ⟨-, o⟩
  · obtain rfl := own_unique hb hl.1 (h.onCol hf') ho' o
    exact absurd (hcal.2.2 f hf (hc.trans hcal.2.1)) (not_le.2 hlt)
  · obtain ⟨g, -, hg, -, og, -⟩ := h.served_two hl.1
    have hcg : col g = col f' := (hF.order f' hf' (.inl (hno f' hf'))).1 g hg (.inl (hno g hg))
    exact absurd (hcal.2.2 g hg (hcg.trans hcal.2.1)) (not_le.2 (own_closer hl.1 (h.onCol hg) og o))

theorem finish_reading {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ : ℝ} {Q
    : GridView m} (h : Team x col e) (hF : Finish col x y Ξ) (hsub : ∀ q ∈ Q, ∃ j, q = (x j, col j))
    (hall : ∀ f, Foll n (x f).1 → (x f, col f) ∈ Q)
    (hl : Odd n ∨ ∃ b, Base n b ∧ ∃ l ∈ Q, Near l.1.1 b) :
    Reading n (palette col) Q Ξ ∧ Legit n (palette col) Q Ξ := by
  have one : ∀ f f', Foll n (x f).1 → Foll n (x f').1 → gap col x Ξ f ≠ 0 → gap col x Ξ f' ≠ 0 →
      col f = col f' := fun f f' hf hf' hg hg' => (hF.order f' hf' (.inl hg')).1 f hf (.inl hg)
  have cne : ∀ {f b}, Calls n (palette col) Q Ξ (x f, col f) b → gap col x Ξ f ≠ 0 := by
    rintro f b ⟨-, -, ⟨a, -⟩ | ⟨a, -⟩⟩
    · exact a.ne
    · exact a.ne'
  have hP : Pattern n (palette col) Q Ξ := by
    refine ⟨?_, fun q hq hqf => ?_, fun q hq q' hq' hqf hqf' b hc hc' => ?_⟩
    · obtain ⟨f, hf, hg⟩ := finish_two_right h hF
      exact ⟨_, hall f hf, hf, sub_eq_zero.1 hg⟩
    · obtain ⟨f, rfl⟩ := hsub q hq
      refine ⟨(hF.foll f hqf).2.1, fun hg => ?_⟩
      obtain ⟨b, l, hl, hcal, ht, -⟩ := hF.back f hqf hg
      refine ⟨b, hl.1, fun q' hq' hqf' hc => ?_, ht⟩
      obtain ⟨g, rfl⟩ := hsub q' hq'
      exact hcal.2.2 g hqf' (hc.trans hcal.2.1)
    · obtain ⟨f, rfl⟩ := hsub q hq
      obtain ⟨f', rfl⟩ := hsub q' hq'
      exact one f f' hqf hqf' (cne hc) (cne hc')
  have hO : OnePattern n (palette col) Q Ξ := by
    refine ⟨hP, fun q hq q' hq' hqf hqf' hg hg' => ?_⟩
    obtain ⟨f, rfl⟩ := hsub q hq
    obtain ⟨f', rfl⟩ := hsub q' hq'
    exact one f f' hqf hqf' hg hg'
  have hL : Legit n (palette col) Q Ξ := by
    intro q hq hqf b hc q' hq' hn
    obtain ⟨f, rfl⟩ := hsub q hq
    obtain ⟨l', rfl⟩ := hsub q' hq'
    have hg := cne hc
    obtain ⟨b', l, hl, hcal, ht, -⟩ := hF.back f hqf hg
    obtain rfl := h.towards_one hc.1 hl.1 hqf hc.2.2 ht (mul_self_pos.2 hg)
    obtain rfl := h.lead_one hl ⟨hc.1, wide_of_near hn⟩
    exact hcal.2.1.symm
  have hFull : Full n Q := by
    intro j hj hfj
    obtain ⟨f, hf, ef⟩ := h.foll_at hj fun hb => hfj _ hb (by unfold Near; rw [sub_self, abs_zero]; norm_num)
    exact ⟨_, hall f hf, ef⟩
  exact ⟨⟨hO, .inl hL, fun Ξ' hO' hL' => (pattern_unique h.n5 hFull hl hP hL hO'.1 (hL' hL)).le⟩, hL⟩

/-- In the final phase no leader is outside its base. -/
theorem finish_inside {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ b : ℝ}
    (h : Team x col e) (hF : Finish col x y Ξ) {l : Fin n} (hl : Leads x b l) :
    ¬ Outside b (x l).1 := by
  have hbb : ¬ Outside b b := by
    unfold Outside
    split_ifs with hb
    · rw [hb, abs_zero]; norm_num
    · rw [sub_self, mul_zero]; exact lt_irrefl _
  rcases hF.lead b l hl with ⟨-, e1, -⟩ | ⟨e1, -⟩ | ⟨e1, -⟩ | ⟨-, ⟨f, hf, ho, s, s', h0, h1, h3, ex, -⟩ | ⟨-, e1, -⟩⟩
  · rw [e1]; exact hbb
  · rw [e1]; exact hbb
  · rw [e1]; exact hbb
  · rw [ex]; exact (h.way_facts hl.1 hf ho (h0.trans h1) h3).2.1
  · rw [e1]; exact hbb

/-- **In the final phase a signal is the last one, already obeyed.** -/
theorem finish_signal {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ b : ℝ} {Q
    : GridView m} (h : Team x col e) (hF : Finish col x y Ξ) {l g : Fin n} (hl : Leads x b l) {Ξ' : ℝ}
    {k : ℕ} (hs : Signals n (palette col) Q b (x l) Ξ' (x g) k)
    (hin : ∀ r, Foll n (x r).1 → r ≠ g → (x r, col r) ∈ Q) :
    Ξ' = Ξ ∧ k = rk (palette col) (col g) ∧ (x g).2 = rowOf col Ξ g := by
  obtain ⟨hs1, k1, k2, hog, hg, hgood⟩ := hs
  obtain ⟨σ', a, d, hσ, ha, hd, hc, -, e'⟩ := sig_form hl.1 (h.onCol hg) hog hg k1 k2
  have hoff : (x l).1 ≠ b := by
    rw [hs1, e' Ξ']
    intro h1
    have h1 : b + σ' * a = b := h1
    rcases hσ with rfl | rfl <;> linarith
  rcases hF.lead b l hl with ⟨-, e1, -⟩ | ⟨e1, -⟩ | ⟨e1, -⟩ | ⟨rest, ⟨f, hf, ho, s, s', h0, h1, h3, ex, -⟩ | ⟨-, e1, -⟩⟩
  · exact absurd (by rw [e1]) hoff
  · exact absurd (by rw [e1]) hoff
  · exact absurd e1 hoff
  swap
  · exact absurd e1 hoff
  obtain ⟨-, -, a1, a2, -⟩ := h.way_facts (col := col) (Ξ := Ξ) hl.1 hf ho (h0.trans h1) h3
  rw [← ex] at a1 a2
  obtain ⟨r, hr, hro, hrg⟩ := h.served_ne hl.1 g
  have hd' : d < 1 / 3 := by nlinarith
  have a3 : (x l).2 = Ξ' - d := by rw [hs1, e' Ξ']
  obtain rfl : Ξ' = Ξ := good_unique (mem_palette col r)
    (hgood _ (hin r hr hrg) hr hro fun e2 => hrg (h.foll_inj hr hg (congrArg Prod.fst e2)))
    (.inr (rest r hr).1) (abs_lt.2 ⟨by linarith, by linarith⟩)
  obtain ⟨-, rfl, ek⟩ := h.way_decode hl.1 hf ho hg hog (h0.trans h1) h3 k1 k2 (ex.symm.trans hs1)
  exact ⟨rfl, ek, (rest _ hg).1⟩

/-! ## The final phase: the states of a leader -/

/-- A leader at the height of its row, whose colour a follower has, is done. -/
theorem done_of_row {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ b : ℝ}
    (h : Team x col e) (hF : Finish col x y Ξ) {l : Fin n} (hl : Leads x b l)
    (hr : (x l).2 = rowOf col Ξ l) (hc : ∃ f, Foll n (x f).1 ∧ col f = col l) : LeadDone col x y Ξ b l := by
  have hlow := rowOf_le col Ξ l
  rcases hF.lead b l hl with hd | ⟨e1, -⟩ | ⟨e1, e2, a1, a2, -⟩ | ⟨-, ⟨f, hf, ho, s, s', h0, h1, h3, ex, -⟩ | ⟨ab, -⟩⟩
  · exact hd
  · exfalso; rw [e1] at hr; simp only at hr; linarith
  · exact ⟨hc, Prod.ext e1 hr, Prod.ext (e2.trans e1.symm) (by linarith)⟩
  · exfalso
    obtain ⟨-, -, -, a2, -⟩ := h.way_facts (col := col) (Ξ := Ξ) hl.1 hf ho (h0.trans h1) h3
    rw [← ex] at a2; linarith
  · obtain ⟨f, hf, hc⟩ := hc
    exact absurd hc (ab f hf)

/-- A leader on its base column, but not at its row and not called, waits. -/
theorem waits_of {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ b : ℝ}
    (h : Team x col e) (hF : Finish col x y Ξ) {l : Fin n} (hl : Leads x b l)
    (hb : (x l).1 = b) (hr : (x l).2 ≠ rowOf col Ξ l) (hc : ∃ f, Foll n (x f).1 ∧ col f = col l)
    (hm : ¬ LeadMoves col x y Ξ b l) : LeadWaits x y Ξ b l := by
  rcases hF.lead b l hl with ⟨-, e1, -⟩ | hd | hd | ⟨-, ⟨f, hf, ho, s, s', h0, h1, h3, ex, ey⟩ | ⟨ab, -⟩⟩
  · exact absurd (by rw [e1]) hr
  · exact hd
  · exact absurd hd hm
  · obtain ⟨-, -, -, -, -, a, -⟩ := h.way_facts (col := col) (Ξ := Ξ) hl.1 hf ho (h0.trans h1) h3
    have hs : s = 0 := a (by rw [← ex]; exact hb)
    obtain rfl : s' = s := le_antisymm h1 (by rw [hs]; exact h0)
    refine ⟨?_, ey.trans ex.symm⟩
    rw [ex, hs, onWay_zero]
  · obtain ⟨f, hf, hc⟩ := hc
    exact absurd hc (ab f hf)

/-- If a leader has the colour of a follower, both leaders have a colour of followers. -/
theorem present {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b : ℝ}
    (h : Team x col e) {b₀ : ℝ} {l₀ f : Fin n} (hl₀ : Leads x b₀ l₀) (hf : Foll n (x f).1)
    (hc : col f = col l₀) {l : Fin n} (hl : Leads x b l) : ∃ f, Foll n (x f).1 ∧ col f = col l := by
  by_cases hll : l = l₀
  · exact ⟨f, hf, by rw [hll]; exact hc⟩
  obtain ⟨j, hj, hjc⟩ := h.twice l
  rcases h.foll_or j with hjf | ⟨b', hb'⟩
  · exact ⟨j, hjf, hjc⟩
  · have n1 : b₀ ≠ b := fun e' => hll (h.lead_one hl (e' ▸ hl₀))
    have n2 : b' ≠ b := fun e' => hj (h.lead_one (e' ▸ hb') hl)
    obtain rfl := base_third hl.1 hl₀.1 hb'.1 n1 n2
    obtain rfl := h.lead_one hl₀ hb'
    exact ⟨f, hf, hc.trans hjc⟩

/-! ## The final phase: a new aim of a follower -/

theorem finish_set {n m : ℕ} {x y y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {Ξ : ℝ} {i : Fin n}
    (hF : Finish col x y Ξ) (hf : Foll n (x i).1) (hy : y i = x i)
    (hnl : ∀ b l, Leads x b l → l ≠ i) {v : ℝ} (hi : y' i = ((x i).1, rowOf col Ξ i + v))
    (hne : ∀ j, j ≠ i → y' j = y j) (hv : |v| ≤ 1 / 4)
    (hA : gap col x Ξ i ≠ 0 → gap col x Ξ i * v < gap col x Ξ i ^ 2 → ∀ b l, Leads x b l → Caller col x b l i →
      Towards x b i (gap col x Ξ i) → LeadDone col x y Ξ b l)
    (hB : v ≠ 0 → ∃ b l, Leads x b l ∧ Caller col x b l i ∧ Towards x b i v ∧
      (gap col x Ξ i * v < v ^ 2 → Odd n ∨ LeadWaits x y Ξ b l))
    (hC : 0 < v → ∀ b l, Leads x b l → Own b (x i).1 → Caller col x b l i → LeadDone col x y Ξ b l)
    (hD : ∀ b l, Leads x b l → LeadDone col x y Ξ b l ∨ LeadWaits x y Ξ b l ∨
      (LeadMoves col x y Ξ b l ∧ ∃ f, f ≠ i ∧ Caller col x b l f ∧ y f = x f ∧ |gap col x Ξ f| = 1 / 4 ∧
        Towards x b f (gap col x Ξ f)))
    (hE : v ≠ 0 → gap col x Ξ i = 0 → (∀ f', Foll n (x f').1 → (gap col x Ξ f' ≠ 0 ∨ gap col y Ξ f' ≠ 0) →
        col f' = col i) ∧ ∀ b l, Leads x b l → (col l < col i → LeadDone col x y Ξ b l) ∧
          (col i < col l → LeadWaits x y Ξ b l ∨ LeadDone col x y Ξ b l)) :
    Finish col x y' Ξ := by
  have gi : gap col y' Ξ i = v := by unfold gap; rw [hi]; ring
  have gyi : gap col y Ξ i = gap col x Ξ i := by unfold gap; rw [hy]
  have g : ∀ f, f ≠ i → gap col y' Ξ f = gap col y Ξ f := fun f hfi => by unfold gap; rw [hne f hfi]
  have done : ∀ {b l}, Leads x b l → LeadDone col x y Ξ b l → LeadDone col x y' Ξ b l := by
    rintro b l hl ⟨a, e1, e2⟩
    exact ⟨a, e1, by rw [hne l (hnl b l hl)]; exact e2⟩
  have waits : ∀ {b l}, Leads x b l → LeadWaits x y Ξ b l → LeadWaits x y' Ξ b l := by
    rintro b l hl ⟨e1, e2⟩
    exact ⟨e1, by rw [hne l (hnl b l hl)]; exact e2⟩
  -- all callers have one colour, also with the new aim
  have ord : ∀ f, Foll n (x f).1 → (gap col x Ξ f ≠ 0 ∨ gap col y' Ξ f ≠ 0) →
      (∀ f', Foll n (x f').1 → (gap col x Ξ f' ≠ 0 ∨ gap col y Ξ f' ≠ 0) → col f' = col f) ∧
      ∀ b l, Leads x b l → (col l < col f → LeadDone col x y Ξ b l) ∧
        (col f < col l → LeadWaits x y Ξ b l ∨ LeadDone col x y Ξ b l) := by
    intro f hff hg
    by_cases hfi : f = i
    · subst hfi
      by_cases hg0 : gap col x Ξ f = 0
      · rw [gi, hg0] at hg
        exact hE (hg.resolve_left fun h => h rfl) hg0
      · exact hF.order f hff (.inl hg0)
    · rw [g f hfi] at hg; exact hF.order f hff hg
  refine ⟨fun f hff => ?_, fun f hff hg => ?_, fun f hff hg => ?_, fun f hff hg b l hl ho hc => ?_,
    fun b l hl => ?_, fun f hff hg => ⟨fun f' hf' hg' => ?_, fun b l hl => ?_⟩⟩
  · by_cases hfi : f = i
    · subst hfi
      rw [gi, hi]
      exact ⟨rfl, (hF.foll f hff).2.1, hv⟩
    · rw [g f hfi, hne f hfi]; exact hF.foll f hff
  · by_cases hfi : f = i
    · subst hfi
      obtain ⟨b, l, hl, hc, ht, -⟩ := hF.back f hff hg
      exact ⟨b, l, hl, hc, ht, fun hx => done hl (hA hg (by rwa [gi] at hx) b l hl hc ht)⟩
    · rw [g f hfi]
      obtain ⟨b, l, hl, hc, ht, hd⟩ := hF.back f hff hg
      exact ⟨b, l, hl, hc, ht, fun hx => done hl (hd hx)⟩
  · by_cases hfi : f = i
    · subst hfi
      rw [gi] at hg ⊢
      obtain ⟨b, l, hl, hc, ht, hd⟩ := hB hg
      exact ⟨b, l, hl, hc, ht, fun hx => (hd hx).imp_right (waits hl)⟩
    · rw [g f hfi] at hg ⊢
      obtain ⟨b, l, hl, hc, ht, hd⟩ := hF.out f hff hg
      exact ⟨b, l, hl, hc, ht, fun hx => (hd hx).imp_right (waits hl)⟩
  · refine done hl ?_
    by_cases hfi : f = i
    · subst hfi
      rcases hg with hg | hg
      · exact hF.own f hff (.inl hg) b l hl ho hc
      · exact hC (by rwa [gi] at hg) b l hl ho hc
    · rw [g f hfi] at hg
      exact hF.own f hff hg b l hl ho hc
  · rcases hD b l hl with hd | hd | ⟨⟨e1, e2, a1, a2, a3, -⟩, f, hfi, hc, ey, eg, ht⟩
    · exact .inl (done hl hd)
    · exact .inr (.inl (waits hl hd))
    · refine .inr (.inr (.inl ?_))
      unfold LeadMoves
      rw [hne l (hnl b l hl)]
      exact ⟨e1, e2, a1, a2, a3, f, hc, by rw [hne f hfi]; exact ey, eg, ht⟩
  · by_cases hfi : f' = i
    · subst hfi
      by_cases hff' : f = f'
      · rw [hff']
      · rw [g f hff'] at hg
        exact ((ord f' hf' hg').1 f hff hg).symm
    · rw [g f' hfi] at hg'
      exact (ord f hff hg).1 f' hf' hg'
  · exact ⟨fun hc => done hl (((ord f hff hg).2 b l hl).1 hc), fun hc =>
      (((ord f hff hg).2 b l hl).2 hc).imp (waits hl) (done hl)⟩

/-! ## The final phase: the *Look* of a follower -/

/-- A follower stays, or all leaders are on their base columns and it replies under the true reading. -/
theorem finish_foll_dest {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ : ℝ}
    {i : Fin n} {Q : GridView m} {t : ℝ × ℝ}
    (h : Team x col e) (hF : Finish col x y Ξ) (hQ : Sight x col i Q) (h0 : (x i).2 = 0)
    (hf : Foll n (x i).1) (ht : FollowerStep n (palette col) Q (x i).1 t) : t = x i ∨
      (∀ b l, Leads x b l → (x l).1 = b) ∧ Legit n (palette col) (insert (((x i).1, 0), col i) Q) Ξ ∧
        Reply n (palette col) (insert (((x i).1, 0), col i) Q) (x i).1 (col i) Ξ t := by
  have e0 : (((x i).1, 0) : ℝ × ℝ) = x i := Prod.ext rfl h0.symm
  have hR := hQ.all h0
  have hT : tidy n Q = Q := tidy_eq (h.sees_near hQ)
  have lne : ∀ {b l}, Leads x b l → l ≠ i := fun hl e' => h.not_foll hl (e' ▸ hf)
  unfold FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ⟨-, ht⟩ | ⟨-, rfl⟩⟩ | ⟨-, ⟨-, rfl⟩ | ⟨ha, ht⟩⟩
  · left
    obtain ⟨b, hb, q, hq, hn, Ξ', k, hs, -, -, rfl⟩ := ht
    obtain ⟨l, hli, rfl⟩ := (hQ q).1 hq
    rw [e0] at hs
    obtain ⟨rfl, rfl, hr⟩ := finish_signal h hF ⟨hb, wide_of_near hn⟩ hs fun r _ hr => hQ.mem hr
    exact Prod.ext rfl hr.symm
  · exact .inl e0
  · exact .inl e0
  have home : ∀ b l, Leads x b l → (x l).1 = b := by
    intro b l hl
    by_contra hne
    exact ha ⟨b, hl.1, _, hQ.mem (lne hl), hl.2, hne⟩
  obtain ⟨b, hb⟩ := Team.base_ex n
  obtain ⟨l, hl⟩ := h.lead_ex hb
  obtain ⟨hRd, hL⟩ := finish_reading h hF (Q := insert (((x i).1, 0), col i) Q) (fun q hq => (hR q).1 hq)
    (fun f _ => (hR _).2 ⟨f, rfl⟩) (.inr ⟨b, hb, _, (hR _).2 ⟨l, rfl⟩, h.lead_near hl⟩)
  rcases ht with ⟨-, c', hc', Ξ', hR', hS⟩ | ⟨-, rfl⟩
  · have hu : Inner n (x i).1 := fun b hb hw => h.not_foll ⟨hb, hw⟩ hf
    have hg : GridFacts n (palette col) Q (x i).1 := by
      refine ⟨h.n5, fun q hq => ?_, ⟨e i, (e i).isLt, h.cell i⟩, fun q hq q' hq' k hk hk' => ?_, fun k hk => ?_⟩
      · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
        exact ⟨e j, (e j).isLt, h.cell j⟩
      · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
        obtain ⟨j', -, rfl⟩ := (hQ q').1 hq'
        rw [e.injective (Fin.ext (((h.cell j).index hk.near).trans ((h.cell j').index hk'.near).symm))]
      · have hc := h.cell (e.symm ⟨k, hk⟩)
        rw [Equiv.apply_symm_apply] at hc
        by_cases hj : e.symm ⟨k, hk⟩ = i
        · rw [hj] at hc; exact .inl hc
        · exact .inr ⟨_, hQ.mem hj, hc⟩
    obtain ⟨rfl, rfl⟩ := reading_colour hg hu.foll hc' (mem_palette col i) hR' hRd
    exact .inr ⟨home, hL, hS⟩
  · exact .inl e0

theorem finish_foll {n m : ℕ} {x y y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ β : ℝ}
    {i : Fin n} {Q : GridView m} {t : ℝ × ℝ}
    (h : Team x col e) (hF : Finish col x y Ξ) (hQ : Sight x col i Q) (h0 : (x i).2 = 0)
    (hf : Foll n (x i).1) (ht : FollowerStep n (palette col) Q (x i).1 t) (hy : y i = x i) (b0 : 0 ≤ β)
    (b1 : β ≤ 1) (hi : y' i = partWay (x i) t β) (hne : ∀ j, j ≠ i → y' j = y j) : Finish col x y' Ξ := by
  have e0 : (((x i).1, 0) : ℝ × ℝ) = x i := Prod.ext rfl h0.symm
  have hR := hQ.all h0
  have still : y' i = x i → Finish col x y' Ξ := fun h1 => by
    rwa [show y' = y from funext fun j => by by_cases hj : j = i
                                             · rw [hj, h1, hy]
                                             · exact hne j hj]
  have hnl : ∀ b l, Leads x b l → l ≠ i := fun b l hl e' => h.not_foll hl (e' ▸ hf)
  rcases finish_foll_dest h hF hQ h0 hf ht with rfl | ⟨home, hL, hS⟩
  · exact still (by rw [hi, mix_self])
  -- the aim as a height above the row
  have ex : (x i).2 = rowOf col Ξ i + gap col x Ξ i := by unfold gap; ring
  have aim : ∀ d, t = ((x i).1, rowOf col Ξ i + d) →
      y' i = ((x i).1, rowOf col Ξ i + (gap col x Ξ i + β * (d - gap col x Ξ i))) := by
    intro d hd
    rw [hi, hd]
    refine Prod.ext (by unfold partWay; simp) ?_
    unfold partWay; simp only
    rw [ex]; ring
  have fix : ∀ d, t = ((x i).1, rowOf col Ξ i + d) → gap col x Ξ i + β * (d - gap col x Ξ i) = gap col x Ξ i →
      Finish col x y' Ξ := by
    intro d hd e'
    refine still ?_
    rw [aim d hd, e', ← ex]
  have hg4 := abs_le.1 (hF.foll i hf).2.1
  -- the conditions of the rule, in terms of the team
  have needs : ∀ b, Needs n (palette col) (insert (((x i).1, 0), col i) Q) Ξ (x i).1 (col i) b ↔
      ∃ l, Leads x b l ∧ Caller col x b l i ∧ (x l).2 ≠ rowOf col Ξ l := by
    intro b
    constructor
    · rintro ⟨hb, hcl, q, hq, q1, q2, q3⟩
      obtain ⟨l, rfl⟩ := (hR q).1 hq
      have q2 : col l = col i := q2
      refine ⟨l, ⟨hb, wide_of_near ?_⟩, ⟨hf, q2.symm, fun f' hf' hc => ?_⟩, ?_⟩
      · rw [show (x l).1 = b from q1]; unfold Near; rw [sub_self, abs_zero]; norm_num
      · exact hcl _ ((hR _).2 ⟨f', rfl⟩) hf' (hc.trans q2)
      · unfold rowOf; rw [q2]; exact q3
    · rintro ⟨l, hl, hc, hr⟩
      refine ⟨hl.1, fun q hq hqf hqc => ?_, _, (hR _).2 ⟨l, rfl⟩, home b l hl, hc.2.1.symm, ?_⟩
      · obtain ⟨f', rfl⟩ := (hR q).1 hq
        exact hc.2.2 f' hqf (hqc.trans hc.2.1)
      · rw [hc.2.1]; exact hr
  have tooDone : ∀ {b l}, Leads x b l → Caller col x b l i → (x l).2 = rowOf col Ξ l → LeadDone col x y Ξ b l :=
    fun hl hc hr => done_of_row h hF hl hr ⟨i, hf, hc.2.1⟩
  have lower_ : ∀ {b l}, Leads x b l → col l < col i → (x l).2 ≠ rowOf col Ξ l →
      LowerOff n (palette col) (insert (((x i).1, 0), col i) Q) Ξ (col i) := fun {b l} hl hc hr =>
    ⟨b, hl.1, _, (hR _).2 ⟨l, rfl⟩, h.lead_near hl, hc, hr⟩
  have eT : ∀ {b l}, LeadDone col x y Ξ b l → (x l).2 = rowOf col Ξ l := fun hd => by rw [hd.2.1]
  rcases hS with ⟨⟨-, hx⟩, -⟩ | ⟨-, ⟨⟨⟨b₀, hN⟩, hlow⟩, hS⟩ | ⟨hno, ht⟩⟩
  · exact absurd hL hx
  swap
  · -- to the row
    have ht : t = ((x i).1, rowOf col Ξ i + 0) := by rw [add_zero]; exact ht
    by_cases hg : gap col x Ξ i = 0
    · exact fix 0 ht (by rw [hg]; ring)
    have ho := hF.order i hf (.inl hg)
    have hdone : ∀ b l, Leads x b l → Caller col x b l i → LeadDone col x y Ξ b l := by
      intro b l hl hc
      by_contra hd
      refine hno ⟨⟨b, (needs b).2 ⟨l, hl, hc, fun hr => hd (tooDone hl hc hr)⟩⟩, ?_⟩
      rintro ⟨b₁, hb₁, q, hq, hn, q2, q3⟩
      obtain ⟨l₁, rfl⟩ := (hR q).1 hq
      exact q3 (eT ((ho.2 b₁ l₁ ⟨hb₁, wide_of_near hn⟩).1 q2))
    have ev : gap col x Ξ i + β * (0 - gap col x Ξ i) = (1 - β) * gap col x Ξ i := by ring
    refine finish_set hF hf hy hnl (aim 0 ht) hne ?_ (fun _ _ b l hl hc _ => hdone b l hl hc) (fun hv => ?_)
      (fun _ b l hl _ hc => hdone b l hl hc) (fun b l hl => ?_) (fun _ hg' => absurd hg' hg)
    · rw [ev, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - β)]
      nlinarith [abs_nonneg (gap col x Ξ i), (hF.foll i hf).2.1]
    · rw [ev] at hv ⊢
      have hb1 : 0 < 1 - β := lt_of_le_of_ne (by linarith) (left_ne_zero_of_mul hv).symm
      obtain ⟨b, l, hl, hc, ht, -⟩ := hF.back i hf hg
      refine ⟨b, l, hl, hc, ?_, fun hx => ?_⟩
      · exact ht.imp (fun ⟨a, o⟩ => ⟨by nlinarith, o⟩) (fun ⟨a, o⟩ => ⟨by nlinarith, o⟩)
      · exfalso
        have p := mul_self_pos.2 hg
        nlinarith [mul_nonneg (mul_nonneg b0 hb1.le) p.le]
    · rcases hF.lead b l hl with hd | hd | hd | ⟨rest, -⟩
      · exact .inl hd
      · exact .inr (.inl hd)
      · obtain ⟨-, -, -, -, -, f, hc, ey, eg, ht⟩ := id hd
        by_cases hfi : f = i
        · subst hfi; exact .inl (hdone b l hl hc)
        · exact .inr (.inr ⟨hd, f, hfi, hc, ey, eg, ht⟩)
      · exact absurd (sub_eq_zero.2 (rest i hf).1) hg
  rcases hS with ⟨⟨hst, hst'⟩, hS⟩ | ⟨-, rfl⟩
  swap
  · exact still (by rw [hi, e0, mix_self])
  -- a call: all leaders are at `Ξ` or on a row, the followers of the other colours are on their rows
  obtain ⟨l₀, hl₀, hc₀, hr₀⟩ := (needs b₀).1 hN
  have pres : ∀ {b l}, Leads x b l → ∃ f, Foll n (x f).1 ∧ col f = col l := fun hl => present h hl₀ hf hc₀.2.1 hl
  have others : ∀ f, Foll n (x f).1 → col f ≠ col i → gap col x Ξ f = 0 := fun f hff hc =>
    sub_eq_zero.2 (hst' _ ((hR _).2 ⟨f, rfl⟩) hff hc)
  have lows : ∀ {b l}, Leads x b l → col l < col i → LeadDone col x y Ξ b l := fun {b l} hl hc => by
    by_contra hd
    exact hlow (lower_ hl hc fun hr => hd (done_of_row h hF hl hr (pres hl)))
  have highs : ∀ {b l}, Leads x b l → col i < col l → LeadWaits x y Ξ b l ∨ LeadDone col x y Ξ b l := by
    intro b l hl hc
    by_cases hr : (x l).2 = rowOf col Ξ l
    · exact .inr (done_of_row h hF hl hr (pres hl))
    refine .inl (waits_of h hF hl (home b l hl) hr (pres hl) ?_)
    rintro ⟨-, -, -, -, -, f, hcf, -, eg, -⟩
    rw [others f hcf.1 (by rw [hcf.2.1]; exact hc.ne'), abs_zero] at eg
    norm_num at eg
  have hE : (∀ f', Foll n (x f').1 → (gap col x Ξ f' ≠ 0 ∨ gap col y Ξ f' ≠ 0) → col f' = col i) ∧
      ∀ b l, Leads x b l → (col l < col i → LeadDone col x y Ξ b l) ∧
        (col i < col l → LeadWaits x y Ξ b l ∨ LeadDone col x y Ξ b l) := by
    refine ⟨fun f hff hg => ?_, fun b l hl => ⟨lows hl, highs hl⟩⟩
    by_contra hc
    have hgx := others f hff hc
    have hgy := hg.resolve_left fun h => h hgx
    obtain ⟨b, l, hl, hcf, -, hd⟩ := hF.out f hff hgy
    rcases hd (by rw [hgx, zero_mul]; positivity) with ho | hw
    · obtain rfl : b = b₀ := ((base_odd ho).1 hl.1).trans ((base_odd ho).1 hl₀.1).symm
      obtain rfl := h.lead_one hl hl₀
      exact hc (hcf.2.1.trans hc₀.2.1.symm)
    · rcases lt_or_gt_of_ne hc with hlt | hlt
      · have e1 := eT (lows hl (by rw [← hcf.2.1]; exact hlt))
        have := rowOf_le col Ξ l
        rw [hw.1] at e1; simp only at e1; linarith
      · exact hr₀ (eT (((hF.order f hff hg).2 b₀ l₀ hl₀).1 (by rw [← hc₀.2.1]; exact hlt)))
  -- the leaders after the call; a leader that the robot has called already needs a reason
  have hD : (∀ b l, Leads x b l → LeadMoves col x y Ξ b l → Caller col x b l i → |gap col x Ξ i| = 1 / 4 →
      Towards x b i (gap col x Ξ i) → LeadDone col x y Ξ b l) → ∀ b l, Leads x b l →
      LeadDone col x y Ξ b l ∨ LeadWaits x y Ξ b l ∨
      (LeadMoves col x y Ξ b l ∧ ∃ f, f ≠ i ∧ Caller col x b l f ∧ y f = x f ∧ |gap col x Ξ f| = 1 / 4 ∧
        Towards x b f (gap col x Ξ f)) := by
    intro hm b l hl
    by_cases hd : LeadMoves col x y Ξ b l
    · obtain ⟨-, -, -, -, -, f, hc, ey, eg, hto⟩ := id hd
      by_cases hfi : f = i
      · subst hfi; exact .inl (hm b l hl hd hc eg hto)
      · exact .inr (.inr ⟨hd, f, hfi, hc, ey, eg, hto⟩)
    · by_cases hr : (x l).2 = rowOf col Ξ l
      · exact .inl (done_of_row h hF hl hr (pres hl))
      · exact .inr (.inl (waits_of h hF hl (home b l hl) hr (pres hl) hd))
  rcases hS with ⟨⟨b₁, hN₁, ho₁⟩, ht⟩ | ⟨hno, ht⟩
  · -- the call of the own leader: down
    obtain ⟨l₁, hl₁, hc₁, hr₁⟩ := (needs b₁).1 hN₁
    have ht : t = ((x i).1, rowOf col Ξ i + -(1 / 4)) := by rw [ht]; rfl
    by_cases hv : gap col x Ξ i + β * (-(1 / 4) - gap col x Ξ i) = gap col x Ξ i
    · exact fix _ ht hv
    have a := aim _ ht
    have hg : gap col x Ξ i ≤ 0 := by
      by_contra hg
      push Not at hg
      exact hr₁ (eT (hF.own i hf (.inl hg) b₁ l₁ hl₁ ho₁ hc₁))
    have v1 : gap col x Ξ i + β * (-(1 / 4) - gap col x Ξ i) ≤ gap col x Ξ i := by nlinarith [hg4.1]
    have v2 : -(1 / 4) ≤ gap col x Ξ i + β * (-(1 / 4) - gap col x Ξ i) := by nlinarith [hg4.1]
    have hq : gap col x Ξ i ≠ -(1 / 4) := fun e' => hv (by rw [e']; ring)
    generalize gap col x Ξ i + β * (-(1 / 4) - gap col x Ξ i) = v at *
    have hq' : |gap col x Ξ i| ≠ 1 / 4 := by rw [abs_of_nonpos hg]; intro e'; exact hq (by linarith)
    refine finish_set hF hf hy hnl a hne (abs_le.2 ⟨v2, by linarith⟩) (fun _ hx => ?_) (fun hv0 => ?_)
      (fun hx => absurd hx (not_lt.2 (v1.trans hg))) (hD fun _ _ _ _ _ eg _ => absurd eg hq') (fun _ _ => hE)
    · exfalso; nlinarith
    · refine ⟨b₁, l₁, hl₁, hc₁, .inl ⟨lt_of_le_of_ne (v1.trans hg) hv0, ho₁⟩, fun _ => ?_⟩
      by_cases ho : Odd n
      · exact .inl ho
      refine .inr (waits_of h hF hl₁ (home _ _ hl₁) hr₁ ⟨i, hf, hc₁.2.1⟩ ?_)
      rintro ⟨-, -, -, -, -, f, hcf, -, eg, -⟩
      obtain rfl := h.caller_one ho hl₁.1 hcf hc₁
      exact hq' eg
  · -- the call of the other leader: up
    have ht : t = ((x i).1, rowOf col Ξ i + 1 / 4) := ht
    by_cases hv : gap col x Ξ i + β * (1 / 4 - gap col x Ξ i) = gap col x Ξ i
    · exact fix _ ht hv
    have a := aim _ ht
    have ownDone : ∀ {b l}, Leads x b l → Own b (x i).1 → Caller col x b l i → LeadDone col x y Ξ b l := by
      intro b l hl ho hc
      by_contra hd
      exact hno ⟨b, (needs b).2 ⟨l, hl, hc, fun hr => hd (tooDone hl hc hr)⟩, ho⟩
    have ho₀ : ¬ Own b₀ (x i).1 := fun ho => hno ⟨b₀, hN, ho⟩
    have hodd : ¬ Odd n := fun ho => ho₀ (Team.not_own_odd ho hl₀.1 _)
    have v1 : gap col x Ξ i ≤ gap col x Ξ i + β * (1 / 4 - gap col x Ξ i) := by nlinarith [hg4.2]
    have v2 : gap col x Ξ i + β * (1 / 4 - gap col x Ξ i) ≤ 1 / 4 := by nlinarith [hg4.2]
    have hq : gap col x Ξ i ≠ 1 / 4 := fun e' => hv (by rw [e']; ring)
    generalize gap col x Ξ i + β * (1 / 4 - gap col x Ξ i) = v at *
    have neg : |gap col x Ξ i| = 1 / 4 → gap col x Ξ i < 0 := fun eg => by
      by_contra hc
      push Not at hc
      exact hq (by rwa [abs_of_nonneg hc] at eg)
    refine finish_set hF hf hy hnl a hne (abs_le.2 ⟨hg4.1.trans v1, v2⟩) (fun _ hx b l hl hc ht => ?_)
      (fun hv0 => ?_) (fun _ b l hl ho hc => ownDone hl ho hc) (hD fun b l hl _ hc eg ht => ?_) (fun _ _ => hE)
    · rcases ht with ⟨-, o⟩ | ⟨p, -⟩
      · exact ownDone hl o hc
      · exfalso; nlinarith
    · rcases lt_or_gt_of_ne hv0 with hv0 | hv0
      · have hg0 : gap col x Ξ i < 0 := lt_of_le_of_lt v1 hv0
        obtain ⟨b, l, hl, hc, ht, -⟩ := hF.back i hf hg0.ne
        refine ⟨b, l, hl, hc, .inl ⟨hv0, ?_⟩, fun hx => ?_⟩
        · exact (ht.resolve_right fun hx => absurd hx.1 (not_lt.2 hg0.le)).2
        · exfalso; nlinarith
      · refine ⟨b₀, l₀, hl₀, hc₀, .inr ⟨hv0, ho₀⟩, fun _ => .inr ?_⟩
        refine waits_of h hF hl₀ (home _ _ hl₀) hr₀ ⟨i, hf, hc₀.2.1⟩ ?_
        rintro ⟨-, -, -, -, -, f, hcf, -, eg, hto⟩
        obtain rfl := h.caller_one hodd hl₀.1 hcf hc₀
        rcases hto with ⟨-, o⟩ | ⟨p, -⟩
        · exact ho₀ o
        · exact absurd (neg eg) (not_lt.2 p.le)
    · exact ownDone hl (ht.resolve_right fun hx => absurd (neg eg) (not_lt.2 hx.1.le)).2 hc

/-! ## The final phase: the *Look* of a leader -/

/-- A leader stays, or it goes home while all followers rest on their rows, or it goes down to its row while its
caller holds the call. -/
theorem finish_lead_dest {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ σ b :
    ℝ} {i : Fin n} {Q : GridView m} {t : ℝ × ℝ}
    (h : Team x col e) (hF : Finish col x y Ξ) (hQ : Sight x col i Q) (h0 : (x i).2 = 0)
    (hl : Leads x b i) (ht : LeaderStep σ n (palette col) Q b (x i).1 t) : t = x i ∨
      ((∀ f, Foll n (x f).1 → (x f).2 = rowOf col Ξ f ∧ y f = x f) ∧ t = (b, Ξ) ∧
        ((∃ f, Foll n (x f).1 ∧ Own b (x f).1 ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
            x i = onWay b Ξ (signalFor col x b Ξ f) s) ∨
          ((∀ f, Foll n (x f).1 → col f ≠ col i) ∧ (x i).1 = b ∧ (x i).2 ≤ Ξ))) ∨
      (¬ LeadDone col x y Ξ b i ∧ t = (b, rowOf col Ξ i) ∧ (x i).1 = b ∧ rowOf col Ξ i ≤ (x i).2 ∧ (x i).2 ≤ Ξ ∧
        ∃ f, Caller col x b i f ∧ y f = x f ∧ |gap col x Ξ f| = 1 / 4 ∧ Towards x b f (gap col x Ξ f)) := by
  have e0 : (((x i).1, 0) : ℝ × ℝ) = x i := Prod.ext rfl h0.symm
  have hT : tidy n Q = Q := tidy_eq (h.sees_near hQ)
  have fne : ∀ {f}, Foll n (x f).1 → f ≠ i := fun hf e' => h.not_foll hl (e' ▸ hf)
  obtain ⟨hRd, hL⟩ := finish_reading h hF (Q := Q) (fun q hq => by obtain ⟨j, -, hj⟩ := (hQ q).1 hq; exact ⟨j, hj⟩)
    (fun f hf => hQ.mem (fne hf)) (by
      by_cases ho : Odd n
      · exact .inl ho
      right
      have hbb : -b ≠ b := by
        have hr : (5 : ℝ) ≤ n := by exact_mod_cast h.n5
        have hh : half n = ((n : ℝ) - 1) / 2 := rfl
        rcases (base_even ho).1 hl.1 with e' | e' <;> rw [e', hh] <;> intro e' <;> linarith
      have hb' : Base n (-b) := (base_neg n b).2 hl.1
      obtain ⟨l, hl'⟩ := h.lead_ex hb'
      exact ⟨-b, hb', _, hQ.mem (fun e' => hbb (h.lead_base (e' ▸ hl') hl)), h.lead_near hl'⟩)
  -- no follower obeys a signal
  have nolive : ∀ {b l}, Leads x b l → ∀ Ξ', ¬ Two.Live n (palette col) Q b (x l) Ξ' := by
    rintro b l hl' Ξ' ⟨q, hq, k, hs, c1, -⟩
    obtain ⟨g, -, rfl⟩ := (hQ q).1 hq
    obtain ⟨rfl, rfl, hr⟩ := finish_signal h hF hl' hs fun r hr _ => hQ.mem (fne hr)
    exact absurd hr c1.ne'
  unfold LeaderStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, rfl⟩ | ⟨-, ⟨⟨-, hB⟩, -⟩ | ⟨-, ⟨⟨Ξ', b', hb', -, q, hq, hn, hLv⟩, -⟩ | ⟨-, ht⟩⟩⟩
  · exact .inl e0
  · exfalso
    rcases hB with hB | ⟨q, hq, b', hb', -, hw, hB⟩
    · exact finish_inside h hF hl hB
    · obtain ⟨l, -, rfl⟩ := (hQ q).1 hq
      exact finish_inside h hF ⟨hb', hw⟩ hB
  · obtain ⟨l, -, rfl⟩ := (hQ q).1 hq
    exact absurd hLv (nolive ⟨hb', wide_of_near hn⟩ Ξ')
  rcases ht with ⟨-, Ξ', ⟨hR', -⟩, ht⟩ | ⟨hno, -⟩
  swap
  · exact absurd ⟨Ξ, hRd, hL⟩ hno
  obtain rfl := reading_unique hRd hR'
  -- a complete call is for this leader and has its colour
  have called : ∀ k, Called n (palette col) Q b Ξ k → k = rk (palette col) (col i) ∧ ∃ f, Caller col x b i f ∧
      |gap col x Ξ f| = 1 / 4 ∧ Towards x b f (gap col x Ξ f) := by
    rintro k ⟨q, hq, hqf, rfl, hc⟩
    obtain ⟨f, -, rfl⟩ := (hQ q).1 hq
    have hto : Towards x b f (gap col x Ξ f) ∧ |gap col x Ξ f| = 1 / 4 := by
      rcases hc with ⟨o, eg⟩ | ⟨o, eg⟩
      · have eg : gap col x Ξ f = -(1 / 4) := eg
        rw [eg]; exact ⟨.inl ⟨by norm_num, o⟩, by norm_num⟩
      · have eg : gap col x Ξ f = 1 / 4 := eg
        rw [eg]; exact ⟨.inr ⟨by norm_num, o⟩, by norm_num⟩
    have hg : gap col x Ξ f ≠ 0 := fun e' => by have := hto.2; rw [e', abs_zero] at this; norm_num at this
    obtain ⟨b', l, hl', hcal, ht', -⟩ := hF.back f hqf hg
    obtain rfl := h.towards_one hl.1 hl'.1 hqf hto.1 ht' (mul_self_pos.2 hg)
    obtain rfl := h.lead_one hl' hl
    exact ⟨by rw [← hcal.2.1], f, hcal, hto.2, hto.1⟩
  have hhome : LeadHome col x y Ξ b i → t = (b, Ξ) →
      (∀ f, Foll n (x f).1 → (x f).2 = rowOf col Ξ f ∧ y f = x f) ∧ t = (b, Ξ) ∧
        ((∃ f, Foll n (x f).1 ∧ Own b (x f).1 ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
            x i = onWay b Ξ (signalFor col x b Ξ f) s) ∨
          ((∀ f, Foll n (x f).1 → col f ≠ col i) ∧ (x i).1 = b ∧ (x i).2 ≤ Ξ)) := by
    rintro ⟨rest, hd⟩ rfl
    refine ⟨rest, rfl, ?_⟩
    rcases hd with ⟨f, hf, ho, s, s', h0, h1, h3, ex, -⟩ | ⟨ab, e1, -, a1, a2⟩
    · exact .inl ⟨f, hf, ho, s, h0.trans h1, h3, ex⟩
    · exact .inr ⟨ab, e1, a1.trans a2⟩
  rcases ht with ⟨hc, rfl⟩ | ⟨hnc, ht⟩
  · -- to `(b, Ξ)`: off the base column, or the colour of the other leader is absent
    have noCol : (x i).1 = b → ∀ f, Foll n (x f).1 → col f ≠ col i := by
      intro hub f hf hcf
      obtain ⟨b', hb', hbb, q, hq, hn, hab⟩ := hc.resolve_left fun h => h hub
      obtain ⟨l, -, rfl⟩ := (hQ q).1 hq
      obtain ⟨g, hg, hgc⟩ := present h hl hf hcf (l := l) ⟨hb', wide_of_near hn⟩
      exact hab _ (hQ.mem (fne hg)) hg hgc
    rcases hF.lead b i hl with ⟨⟨f, hf, hcf⟩, e1, -⟩ | ⟨e1, -⟩ | ⟨e1, -, -, -, -, f, hcf, -⟩ | hd
    · exact absurd hcf (noCol (by rw [e1]) f hf)
    · exact .inl e1.symm
    · exact absurd hcf.2.1 (noCol e1 f hcf.1)
    · exact .inr (.inl (hhome hd rfl))
  have hub : (x i).1 = b := by by_contra hx; exact hnc (.inl hx)
  rcases ht with ⟨-, k, hk, rfl⟩ | ⟨hnk, ⟨⟨hX, hrows⟩, rfl⟩ | ⟨-, rfl⟩⟩
  · -- down to the row
    obtain ⟨rfl, f, hcf, eg, hto⟩ := called k hk
    by_cases hd : LeadDone col x y Ξ b i
    · left; rw [hd.2.1]; rfl
    have hg : gap col x Ξ f ≠ 0 := fun e' => by rw [e', abs_zero] at eg; norm_num at eg
    -- the caller does not move
    have ey : y f = x f := by
      obtain ⟨b', l, hl', hcal, ht', hdn⟩ := hF.back f hcf.1 hg
      obtain rfl := h.towards_one hl.1 hl'.1 hcf.1 hto ht' (mul_self_pos.2 hg)
      obtain rfl := h.lead_one hl' hl
      have h1 : ¬ gap col x Ξ f * gap col y Ξ f < gap col x Ξ f ^ 2 := fun hx => hd (hdn hx)
      obtain ⟨a1, -, a3⟩ := hF.foll f hcf.1
      have a3 := abs_le.1 a3
      have : gap col y Ξ f = gap col x Ξ f := by
        push Not at h1
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 4)).1 eg with e' | e' <;> rw [e'] at h1 ⊢ <;> linarith
      refine Prod.ext a1 ?_
      unfold gap at this; linarith
    have hr := rowOf_le col Ξ i
    have hb : rowOf col Ξ i ≤ (x i).2 ∧ (x i).2 ≤ Ξ := by
      rcases hF.lead b i hl with hd' | ⟨e1, -⟩ | ⟨-, -, a1, a2, a3, -⟩ | ⟨rest, -⟩
      · exact absurd hd' hd
      · rw [e1]; exact ⟨by simp only; linarith, le_rfl⟩
      · exact ⟨a1.trans a2, a3⟩
      · exact absurd (sub_eq_zero.2 (rest f hcf.1).1) hg
    exact .inr (.inr ⟨hd, rfl, hub, hb.1, hb.2, f, hcf, ey, eg, hto⟩)
  · -- between the rows
    rcases hF.lead b i hl with ⟨-, e1, -⟩ | ⟨e1, -⟩ | ⟨-, -, -, -, -, f, hcf, -, eg, hto⟩ | hd
    · exfalso
      refine hrows _ (rk_pos (mem_palette col i)) (rk_le _ _) ?_
      rw [← h0, e1]; rfl
    · exact .inl e1.symm
    · exfalso
      refine hnk ⟨rk (palette col) (col i), ⟨_, hQ.mem (fne hcf.1), hcf.1, by rw [← hcf.2.1], ?_⟩,
        fun k hk => (called k hk).1⟩
      rcases hto with ⟨p, o⟩ | ⟨p, o⟩
      · rw [abs_of_neg p] at eg
        exact .inl ⟨o, by show gap col x Ξ f = _; linarith⟩
      · rw [abs_of_pos p] at eg
        exact .inr ⟨o, eg⟩
    · exact .inr (.inl (hhome hd rfl))
  · exact .inl e0

theorem finish_lead {n m : ℕ} {x y y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ β σ b :
    ℝ} {i : Fin n} {Q : GridView m} {t : ℝ × ℝ}
    (h : Team x col e) (hF : Finish col x y Ξ) (hQ : Sight x col i Q) (h0 : (x i).2 = 0)
    (hl : Leads x b i) (ht : LeaderStep σ n (palette col) Q b (x i).1 t) (hy : y i = x i) (b0 : 0 ≤ β)
    (b1 : β ≤ 1) (hi : y' i = partWay (x i) t β) (hne : ∀ j, j ≠ i → y' j = y j) : Finish col x y' Ξ := by
  have fne : ∀ {f}, Foll n (x f).1 → f ≠ i := fun hf e' => h.not_foll hl (e' ▸ hf)
  have eyf : ∀ {f}, Foll n (x f).1 → y' f = y f := fun hf => hne _ (fne hf)
  have g : ∀ f, Foll n (x f).1 → gap col y' Ξ f = gap col y Ξ f := fun f hf => by unfold gap; rw [eyf hf]
  -- the other leaders
  have rest_ : ∀ {b l}, Leads x b l → l ≠ i → LeadDone col x y' Ξ b l ∨ LeadWaits x y' Ξ b l ∨
      LeadMoves col x y' Ξ b l ∨ LeadHome col x y' Ξ b l := by
    intro b l hl' hli
    rcases hF.lead b l hl' with hd | hd | ⟨e1, e2, a1, a2, a3, f, hc, ey, hd⟩ | ⟨rest, hd⟩
    · left; unfold LeadDone; rw [hne l hli]; exact hd
    · right; left; unfold LeadWaits; rw [hne l hli]; exact hd
    · right; right; left
      unfold LeadMoves
      rw [hne l hli]
      exact ⟨e1, e2, a1, a2, a3, f, hc, by rw [eyf hc.1]; exact ey, hd⟩
    · right; right; right
      unfold LeadHome
      rw [hne l hli]
      exact ⟨fun f hf => by rw [eyf hf]; exact rest f hf, hd⟩
  rcases finish_lead_dest h hF hQ h0 hl ht with rfl | ⟨rest, rfl, hd⟩ | ⟨hnd, rfl, e1, a1, a2, q, hq, ey, eg, hto⟩
  · rwa [show y' = y from funext fun j => by by_cases hj : j = i
                                             · rw [hj, hi, mix_self, hy]
                                             · exact hne j hj]
  · -- home: nobody calls
    have gx : ∀ f, Foll n (x f).1 → gap col x Ξ f = 0 := fun f hf => sub_eq_zero.2 (rest f hf).1
    have gy : ∀ f, Foll n (x f).1 → gap col y' Ξ f = 0 := fun f hf => by
      rw [g f hf]; unfold gap; rw [(rest f hf).2]; exact gx f hf
    refine ⟨fun f hf => ?_, fun f hf hg => absurd (gx f hf) hg, fun f hf hg => absurd (gy f hf) hg,
      fun f hf hg => ?_, fun b' l hl' => ?_, fun f hf hg => ?_⟩
    · rw [g f hf, eyf hf]; exact hF.foll f hf
    · rw [gx f hf, gy f hf] at hg; exact absurd hg (by simp)
    · by_cases hli : l = i
      swap
      · exact rest_ hl' hli
      subst hli
      obtain rfl := h.lead_base hl' hl
      refine .inr (.inr (.inr ⟨fun f hf => by rw [eyf hf]; exact rest f hf, ?_⟩))
      rcases hd with ⟨f, hf, ho, s, s0, s1, ex⟩ | ⟨ab, e1, a1⟩
      · refine .inl ⟨f, hf, ho, s, s + β * (0 - s), by nlinarith, by nlinarith, s1, ex, ?_⟩
        rw [hi, ← mix_onWay, onWay_zero, ← ex]
      · refine .inr ⟨ab, e1, ?_, ?_, ?_⟩
        · rw [hi]; unfold partWay; simp only; rw [e1]; ring
        · rw [hi]; unfold partWay; simp only; nlinarith
        · rw [hi]; unfold partWay; simp only; nlinarith
    · rw [gx f hf, gy f hf] at hg; exact absurd hg (by simp)
  · -- down to the row, the caller holds the call
    have hg : gap col x Ξ q ≠ 0 := fun e' => by rw [e', abs_zero] at eg; norm_num at eg
    have egy : gap col y Ξ q = gap col x Ξ q := by unfold gap; rw [ey]
    have done : ∀ {b' l}, Leads x b' l → LeadDone col x y Ξ b' l → LeadDone col x y' Ξ b' l := by
      intro b' l hl' hd
      have hli : l ≠ i := by
        rintro rfl
        obtain rfl := h.lead_base hl' hl
        exact hnd hd
      unfold LeadDone; rw [hne l hli]; exact hd
    refine ⟨fun f hf => ?_, fun f hf hg' => ?_, fun f hf hg' => ?_, fun f hf hg' b' l hl' ho hc => ?_,
      fun b' l hl' => ?_, fun f hf hg' => ?_⟩
    · rw [g f hf, eyf hf]; exact hF.foll f hf
    · rw [g f hf]
      obtain ⟨b', l, hl', hc, ht', hd⟩ := hF.back f hf hg'
      exact ⟨b', l, hl', hc, ht', fun hx => done hl' (hd hx)⟩
    · rw [g f hf] at hg' ⊢
      obtain ⟨b', l, hl', hc, ht', hd⟩ := hF.out f hf hg'
      refine ⟨b', l, hl', hc, ht', fun hx => ?_⟩
      by_cases ho : Odd n
      · exact .inl ho
      have hw := (hd hx).resolve_left ho
      by_cases hli : l = i
      · exfalso
        subst hli
        obtain rfl := h.lead_base hl' hl
        obtain rfl := h.caller_one ho hl.1 hc hq
        rw [egy] at hx
        nlinarith
      · right; unfold LeadWaits; rw [hne l hli]; exact hw
    · rw [g f hf] at hg'
      exact done hl' (hF.own f hf hg' b' l hl' ho hc)
    · by_cases hli : l = i
      swap
      · exact rest_ hl' hli
      subst hli
      obtain rfl := h.lead_base hl' hl
      refine .inr (.inr (.inl ⟨e1, ?_, ?_, ?_, a2, q, hq, by rw [eyf hq.1]; exact ey, eg, hto⟩))
      · rw [hi]; unfold partWay; simp only; rw [e1]; ring
      · rw [hi]; unfold partWay; simp only; nlinarith
      · rw [hi]; unfold partWay; simp only; nlinarith
    · rw [g f hf] at hg'
      obtain ⟨o1, o2⟩ := hF.order f hf hg'
      refine ⟨fun f' hf' hg2 => o1 f' hf' (by rwa [g f' hf'] at hg2), fun b' l hl' =>
        ⟨fun hc => done hl' ((o2 b' l hl').1 hc), fun hc => ?_⟩⟩
      rcases (o2 b' l hl').2 hc with hw | hd
      · by_cases hli : l = i
        · exfalso
          subst hli
          have := o1 q hq.1 (.inl hg)
          rw [← hq.2.1, this] at hc
          exact lt_irrefl _ hc
        · left; unfold LeadWaits; rw [hne l hli]; exact hw
      · exact .inr (done hl' hd)

/-! ## One *Look* under the grid rules -/

theorem clean_look {n m : ℕ} {x y y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ β σ : ℝ}
    {i : Fin n} {Q : GridView m} {t : ℝ × ℝ}
    (h : Team x col e) (hC : Serve col x y Ξ ∨ Finish col x y Ξ) (hQ : Sight x col i Q)
    (h0 : (x i).2 = 0) (ht : GridStep σ n (palette col) Q (x i).1 t) (hy : y i = x i) (b0 : 0 ≤ β) (b1 : β ≤ 1)
    (hi : y' i = partWay (x i) t β) (hne : ∀ j, j ≠ i → y' j = y j) :
    Serve col x y' Ξ ∨ Finish col x y' Ξ := by
  have hC' : (Serve col x y Ξ ∧ ∃ f, Foll n (x f).1 ∧ (x f).2 ≠ rowOf col Ξ f) ∨ Finish col x y Ξ := by
    rcases hC with hS | hF
    · by_cases todo : ∃ f, Foll n (x f).1 ∧ (x f).2 ≠ rowOf col Ξ f
      · exact .inl ⟨hS, todo⟩
      · exact .inr (serve_finish hS todo)
    · exact .inr hF
  rcases ht with ⟨hu, ht⟩ | ⟨-, b, hb, hw, ht⟩
  · rcases hC' with ⟨hS, todo⟩ | hF
    · exact .inl (serve_foll h hS hQ h0 todo hu.foll ht hy b0 b1 hi hne)
    · exact .inr (finish_foll h hF hQ h0 hu.foll ht hy b0 b1 hi hne)
  · rcases hC' with ⟨hS, todo⟩ | hF
    · exact .inl (serve_lead h hS hQ h0 todo ⟨hb, hw⟩ ht hy b0 b1 hi hne)
    · exact .inr (finish_lead h hF hQ h0 ⟨hb, hw⟩ ht hy b0 b1 hi hne)

/-! ## A clean state on one level is equidistant -/

theorem level_home {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ b : ℝ}
    (h : Team x col e) (hC : Serve col x y Ξ ∨ Finish col x y Ξ) (hlev : ∀ i j, (x i).2 = (x j).2)
    {l : Fin n} (hl : Leads x b l) : (x l).1 = b := by
  rcases hC with hS | hF
  · obtain ⟨f, hf, ho, s, -, s0, s1, -, -, ex, -⟩ := hS.lead b l hl
    obtain ⟨-, -, a1, a2, -, -, a3⟩ := h.way_facts (col := col) (Ξ := Ξ) hl.1 hf ho s0 s1
    rw [← ex] at a1 a2 a3
    by_cases hX : (x l).2 = Ξ
    · rw [ex, a3 hX, onWay_zero]
    exfalso
    have key : ∀ g, Foll n (x g).1 → Own b (x g).1 → x l = signalFor col x b Ξ g := by
      intro g hg hog
      have hr := rowOf_le col Ξ g
      rcases (hS.foll g hg).2 with ⟨-, e1 | e1⟩ | ⟨-, -, -, b', l', hl', ho', d1, -⟩
      · exact absurd ((hlev l g).trans e1) hX
      · rw [hlev l g, e1] at a2; linarith
      · obtain rfl := own_unique hl.1 hl'.1 (h.onCol hg) hog ho'
        obtain rfl := h.lead_one hl hl'
        exact d1
    obtain ⟨r, hr, hro, hne⟩ := h.served_ne hl.1 f
    have e1 := key f hf ho
    rw [← onWay_one b Ξ (signalFor col x b Ξ f), key r hr hro] at e1
    exact hne (h.signal_inj hl.1 hf ho hr hro zero_le_one le_rfl e1.symm).2.symm
  · rcases hF.lead b l hl with ⟨-, e1, -⟩ | ⟨e1, -⟩ | ⟨e1, -⟩ | ⟨rest, ⟨f, hf, ho, s, s', h0, h1, h3, ex, -⟩ | ⟨-, e1, -⟩⟩
    · rw [e1]
    · rw [e1]
    · exact e1
    · exfalso
      obtain ⟨-, -, -, a2, -⟩ := h.way_facts (col := col) (Ξ := Ξ) hl.1 hf ho (h0.trans h1) h3
      rw [← ex, hlev l f, (rest f hf).1] at a2
      have := rowOf_le col Ξ f
      linarith
    · exact e1

/-! ## From the plane to folded units -/

/-- Inside a cell the folded abscissa is affine. -/
theorem fold_mix {n : ℕ} (hn : 5 ≤ n) {i : ℕ} (hi : i < n) {u v β : ℝ} (hu : FCol n i (fold n u))
    (hv : FCol n i (fold n v)) (b0 : 0 ≤ β) (b1 : β ≤ 1) :
    fold n (u + β * (v - u)) = fold n u + β * (fold n v - fold n u) := by
  by_cases ho : Odd n
  · rw [fold_odd ho, fold_odd ho, fold_odd ho]
  have neg : ∀ {w : ℝ}, -1 ≤ w → w < -(1 / 6) → fold n w = w - (n / 2 - 1) := by
    intro w h1 h2
    unfold fold
    rw [ite_eq_right ho, ite_eq_left (abs_le.2 ⟨h1, by linarith⟩), Real.sign_of_neg (by linarith)]; ring
  have pos : ∀ {w : ℝ}, 1 / 6 < w → w ≤ 1 → fold n w = w + (n / 2 - 1) := by
    intro w h1 h2
    unfold fold
    rw [ite_eq_right ho, ite_eq_left (abs_le.2 ⟨by linarith, h2⟩), Real.sign_of_pos (by linarith)]; ring
  have same : u = v → fold n (u + β * (v - u)) = fold n u + β * (fold n v - fold n u) := by
    rintro rfl; simp
  rcases fcol_even hn ho hi hu with ⟨a, a1, a2⟩ | ⟨a, a1, a2⟩ | ⟨a, a1, a2⟩ | ⟨a, a1, a2⟩ <;>
    rcases fcol_even hn ho hi hv with ⟨c, c1, c2⟩ | ⟨c, c1, c2⟩ | ⟨c, c1, c2⟩ | ⟨c, c1, c2⟩ <;>
    first
      | (exfalso; omega)
      | exact same (by rw [a2, c2])
      | skip
  · have hw : -1 ≤ u + β * (v - u) ∧ u + β * (v - u) < -(1 / 6) := by
      rcases on_way (a := u) (b := v) b0 b1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [neg a1 a2, neg c1 c2, neg hw.1 hw.2]; ring
  · have hw : 1 / 6 < u + β * (v - u) ∧ u + β * (v - u) ≤ 1 := by
      rcases on_way (a := u) (b := v) b0 b1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [pos a1 a2, pos c1 c2, pos hw.1 hw.2]; ring

/-- Folded units of a point on a segment inside a cell. -/
theorem shape_mix {n : ℕ} (hn : 5 ≤ n) {α c h β : ℝ} {i : ℕ} (hi : i < n) {a d q : P}
    (ha : FCol n i (fold n ((a 0 - c) / α))) (hd : FCol n i (fold n ((d 0 - c) / α))) (b0 : 0 ≤ β) (b1 : β ≤ 1)
    (hq : ∀ k, q k = a k + β * (d k - a k)) : spot n α c h q = partWay (spot n α c h a) (spot n α c h d) β := by
  unfold spot partWay
  refine Prod.ext ?_ ?_
  · simp only
    rw [← fold_mix hn hi ha hd b0 b1, hq 0]
    congr 1; ring
  · simp only
    rw [hq 1]; ring

theorem team_of {n m : ℕ}
    {α c : ℝ} {p : Fin n → P} {col : Fin n → Fin m} (hn : 5 ≤ n) (h2 : ∃ i j, col i ≠ col j)
    (hc : ∀ i, ∃ j, j ≠ i ∧ col j = col i) {e : Fin n ≃ Fin n}
    (he : ∀ i, FCol n (e i) (fold n ((p i 0 - c) / α)))
    (hN : ∀ b l, Leads (shape n α c p) b l → Near (shape n α c p l).1 b) : Team (shape n α c p) col e := by
  refine ⟨hn, fun j => ?_, h2, hc⟩
  rcases he j with ⟨hb, hw⟩ | h
  · exact .inl ⟨hb, hN _ j ⟨hb, hw⟩⟩
  · exact .inr h

/-- Every robot exactly on the column of its cell: the abscissae are equidistant. -/
theorem equi_of_cells {n : ℕ} {α c : ℝ} (hα : 0 < α) {p : Fin n → P} (hn : 5 ≤ n) {e : Fin n ≃ Fin n}
    (he : ∀ i, FCol n (e i) (fold n ((p i 0 - c) / α)))
    (hx : ∀ i, fold n ((p i 0 - c) / α) = ((e i : ℕ) : ℝ) - half n) : Equi n α c (Finset.univ.image p) := by
  have hf : ∀ i : Fin n, ∃ j : Fin n, FCol n i (fold n (((j : ℕ) : ℝ) - half n)) := fun i => by
    obtain ⟨i', hi'⟩ := e.surjective i
    obtain ⟨j, hj, h⟩ := cell_centre hn i.isLt (hi' ▸ he i')
    exact ⟨⟨j, hj⟩, h⟩
  choose f hf using hf
  have hinj : Function.Injective f := fun a a' haa => by
    have h1 := hf a
    rw [haa] at h1
    exact Fin.ext (h1.index hn (hf a'))
  refine ⟨hα, fun j hj => ?_⟩
  obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.1 hinj) ⟨j, hj⟩
  have h1 := hf i
  rw [hi] at h1
  have h2 : fold n ((j : ℝ) - half n) = ((i : ℕ) : ℝ) - half n := by
    rcases h1 with ⟨hb, hw⟩ | ⟨-, h⟩
    · exact lead_centre hn hb hw
    · exact h
  refine ⟨p (e.symm i), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
  have h3 := hx (e.symm i)
  have h4 := he (e.symm i)
  rw [Equiv.apply_symm_apply] at h3 h4
  have h5 := unfold_fold hn i.isLt h4
  have h6 := unfold_fold hn i.isLt h1
  rw [h3] at h5
  rw [h2] at h6
  exact h5.symm.trans h6

/-- **Every event keeps a clean state clean.** -/
theorem clean_keeps : CleanKeeps := by
  intro δ _ w r hr hn h2 α c t hC
  obtain ⟨hFr, hN, Ξ, hC⟩ := hC
  have hFr' := framed_succ hr hn h2 hFr
  have hx := hFr.inj hn
  have hF := hFr.isFrame
  obtain ⟨hα, e, he⟩ := id hFr
  have hT := team_of (col := w.1.col) hn h2 w.2.2.2 (fun i => (he i).1) hN
  rcases run_event hr (fun a b e => hx (congrArg (fun q : P => q 0) e)) with
    ⟨hp, hg⟩ | ⟨i, q, hq, hp, hg⟩ | ⟨i, z, σ, D, β, O, hi, hp, hg, hv, hsc, hσ, b0, b1, hz, hD⟩
  · rw [hp, hg]; exact ⟨hFr, hN, Ξ, hC⟩
  · -- one robot advances
    obtain ⟨β, b0, b1, eq⟩ := Two.Pre.seg hq
    have hmix : shape w.1.n α c (r.posAt (t + 1)) i =
        partWay (shape w.1.n α c (r.posAt t) i) (shape w.1.n α c (aimAt r t) i) β := by
      unfold shape
      rw [hp, Function.update_self]
      exact shape_mix hn (e i).isLt (he i).1 (he i).2 b0 b1 eq
    have hne : ∀ j, j ≠ i → shape w.1.n α c (r.posAt (t + 1)) j = shape w.1.n α c (r.posAt t) j := fun j hj => by
      unfold shape; rw [hp, Function.update_of_ne hj]
    have hT' := hT.moved hC b0 b1 hmix hne
    refine ⟨hFr', fun b l hl => hT'.lead_near hl, Ξ, ?_⟩
    rw [hg]
    exact hC.imp (fun h => serve_move hT hT' h b0 b1 hmix hne) (fun h => finish_move hT hT' h b0 b1 hmix hne)
  · -- one robot looks
    refine ⟨hFr', by rw [hp]; exact hN, ?_⟩
    -- rule C does not apply
    have hun : ¬ Two.Uneven w.1.n (r.posAt t) := by
      rintro ⟨hlev, hno⟩
      refine hno ⟨α, c, equi_of_cells hα hn (fun i => (he i).1) fun j => ?_⟩
      have hlev' : ∀ a b, (shape w.1.n α c (r.posAt t) a).2 = (shape w.1.n α c (r.posAt t) b).2 := fun a b => by
        unfold shape spot; simp only; rw [hlev a b]
      rcases hT.foll_or j with hf | ⟨b, hl⟩
      · exact hT.abs_foll hf
      · exact (level_home hT hC hlev' hl).trans (hT.lead_iff.1 hl).2
    -- the break is not complete
    have hin : InFrame w.1.n α c (Finset.univ.image (r.posAt t)) := by
      refine ⟨hF, fun hB => ?_⟩
      obtain ⟨b, hb⟩ := Team.base_ex w.1.n
      obtain ⟨l, hl⟩ := hT.lead_ex hb
      have h1 := (hB _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)) b hb hl.2).1
      have h3 := hT.lead_near hl
      unfold Near at h3
      have h1 : |(shape w.1.n α c (r.posAt t) l).1 - b| = 1 / 2 := h1
      rw [h1] at h3; norm_num at h3
    have hG : OnFrame σ (r.posAt t i) O D := by
      rcases rule_cases hn hv h2 hx hD with ⟨hu, -⟩ | ⟨-, ⟨-, hG⟩ | ⟨hno, -⟩⟩
      · exact absurd hu hun
      · exact hG
      · exact absurd ⟨α, c, hin⟩ hno
    obtain ⟨α', c', hin', s, hs, hu⟩ := hG
    rw [hv.card, hv.pos_eq] at hin'
    obtain ⟨rfl, rfl⟩ := frame_same hn hF hin'.1
    rw [hv.card] at hs hu
    have hK : pal O = palette w.1.col := by
      ext k
      constructor
      · intro hk
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hk
        obtain ⟨j, -, rfl⟩ := (hv.mem q).1 hq
        exact mem_palette _ j
      · intro hk
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hk
        by_cases hj : j = i
        · obtain ⟨j', hj', hc⟩ := w.2.2.2 j
          exact Finset.mem_image.2 ⟨_, (hv.mem _).2 ⟨j', hj ▸ hj', rfl⟩, hc⟩
        · exact Finset.mem_image.2 ⟨_, (hv.mem _).2 ⟨j, hj, rfl⟩, rfl⟩
    rw [hK] at hs
    -- heights from the robot that looks
    set v := (shape w.1.n α' c' (r.posAt t) i).2 with hvdef
    have low : ∀ (p : Fin w.1.n → P) j, lower v (shape w.1.n α' c' p) j = spot w.1.n α' c' (r.posAt t i 1) (p j) := by
      intro p j
      rw [hvdef]
      unfold lower shape spot
      refine Prod.ext rfl ?_
      simp only; ring
    have hTl : Team (lower v (shape w.1.n α' c' (r.posAt t))) w.1.col e := ⟨hn, hT.cell, h2, w.2.2.2⟩
    have hQ : Sight (lower v (shape w.1.n α' c' (r.posAt t))) w.1.col i (view w.1.n α' c' (r.posAt t i 1) O) := by
      intro q
      unfold view
      rw [Finset.mem_image]
      constructor
      · rintro ⟨q', hq', rfl⟩
        obtain ⟨j, hj, rfl⟩ := (hv.mem q').1 hq'
        exact ⟨j, hj, Prod.ext (low _ j).symm rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨_, (hv.mem _).2 ⟨j, hj, rfl⟩, Prod.ext (low _ j).symm rfl⟩
    have hcell : FCol w.1.n (e i) s.1 := by
      have hfa := facts hsc (by rw [hv.card]; exact hn) (α := α') (c := c')
        (by rw [hv.card, hv.pos_eq]; exact hF)
      rw [hv.card, hK] at hfa
      exact gridStep_cell hσ hfa (he i).1 hs
    have eD : spot w.1.n α' c' (r.posAt t i 1) D = s := by
      have h0 : (D 0 - c') / α' = unfold w.1.n s.1 := congrArg Prod.fst hu
      have h1 : (D 1 - r.posAt t i 1) / α' = s.2 := congrArg Prod.snd hu
      unfold spot
      rw [h0, h1, fold_unfold hn (e i).isLt hcell]
    have hcD : FCol w.1.n (e i) (fold w.1.n ((D 0 - c') / α')) := by
      have : fold w.1.n ((D 0 - c') / α') = s.1 := congrArg Prod.fst eD
      rw [this]; exact hcell
    have hlook := clean_look (y' := lower v (shape w.1.n α' c' (aimAt r (t + 1)))) (σ := σ) (t := s) (β := β) hTl
      (hC.imp (serve_shift v) (finish_shift v)) hQ (by show v - v = 0; ring) hs
      (by rw [low, low, hi]) b0 b1
      (by
        rw [low, low, hg, Function.update_self, ← eD]
        exact shape_mix hn (e i).isLt (he i).1 hcD b0 b1 hz)
      (fun j hj => by rw [low, low, hg, Function.update_of_ne hj])
    refine ⟨Ξ - v - -v, ?_⟩
    rw [hp]
    have := hlook.imp (serve_shift (-v)) (finish_shift (-v))
    rwa [lower_lower, lower_lower] at this

end

end MobilityMatters.Survey.Separation.Async.Revised.Three
