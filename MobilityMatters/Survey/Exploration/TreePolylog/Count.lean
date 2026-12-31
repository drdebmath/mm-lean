module

public import MobilityMatters.Survey.Exploration.ChooseNextTree
public import Mathlib.Data.ENat.Lattice

@[expose] public section

/-!
# Branch sizes on an arbitrary port graph (the non-backtracking walks)

For a node `u` and a valid port `c` of `u`, the **branch** `Br(u,c)` is the set of
non-backtracking walks that start at `u` through `c`.  On a tree it is the component of
`T − u` that contains `nbr u c`.  We never use that the graph is a tree here: every statement
is about an arbitrary port-labelled graph, so that it applies to the run of the algorithm on
every instance of the model, admitted or not (`proof/tree-polylog-progress.md`, §0).

* `cnt R u c` counts the branch walks of length at most `R`:
  `cnt (R+1) u c = 1 + Σ_{q ≠ rev u c valid at y} cnt R y q`, `y = nbr u c`.
* **Stability** (`cnt_stable`): once `cnt R u c < R`, the count is constant from `R` on.
* `sz u c : ℕ∞` is the stable value (or `⊤`); it satisfies the exact recursion `sz_rec`.
* `val j u c : Option ℕ` is what `Explore_j` returns: `some (sz u c)` if `sz u c < 2^j`,
  `none` (FAIL) otherwise (`val_some_iff`, `val_none_iff`).
-/

namespace MobilityMatters.Survey.Exploration.TreePolylog

open MobilityMatters.Graphs.AgentsRound

variable {V : Type*} {D : ℕ} (G : PortGraph V D)

/-- The valid ports of `y` other than `e`. -/
def oports (y : V) (e : Fin D) : Finset (Fin D) :=
  Finset.univ.filter (fun q => q.val < G.degree y ∧ q ≠ e)

/-- The number of non-backtracking walks of length `1, …, R` that start at `u` through `c`. -/
def cnt : ℕ → V → Fin D → ℕ
  | 0, _, _ => 0
  | R + 1, u, c => 1 + ∑ q ∈ oports G (G.nbr u c) (G.rev u c), cnt R (G.nbr u c) q

variable {G}

/-- The count at horizon `0` is `0`: by the base case of the definition of `cnt`, no non-backtracking walk of length `1, …, 0` starts at `u` through `c`. -/
@[simp] theorem cnt_zero (u : V) (c : Fin D) : cnt G 0 u c = 0 := rfl

/-- The successor case of the definition of `cnt`: the walks of length at most `R + 1` starting at `u` through `c` consist of the walk consisting of the single step to `y = G.nbr u c` (the `1`), together with, for each `q ∈ oports G y (G.rev u c)` — a valid port of `y` other than the reverse port — the walks of length at most `R` starting at `y` through `q`. -/
theorem cnt_succ (R : ℕ) (u : V) (c : Fin D) :
    cnt G (R + 1) u c = 1 + ∑ q ∈ oports G (G.nbr u c) (G.rev u c), cnt G R (G.nbr u c) q := rfl

/-- One-step monotonicity of `cnt` in the horizon: for every `u` and `c`, `cnt G R u c ≤ cnt G (R + 1) u c`. Enlarging the horizon by one can only add walks; the successor step applies `Finset.sum_le_sum` to the induction hypothesis over the ports in `oports G (G.nbr u c) (G.rev u c)`. -/
theorem cnt_mono_succ (R : ℕ) : ∀ (u : V) (c : Fin D), cnt G R u c ≤ cnt G (R + 1) u c := by
  induction R with
  | zero =>
    intro u c
    exact Nat.zero_le _
  | succ R ih =>
    intro u c
    rw [cnt_succ, cnt_succ]
    exact Nat.add_le_add_left (Finset.sum_le_sum fun q _ => ih _ _) _

/-- Monotonicity of `cnt` in the horizon: if `h : R ≤ R'` then `cnt G R u c ≤ cnt G R' u c` for every `u` and `c`. This iterates `cnt_mono_succ` along `Nat.le_induction` from `R` to `R'`. -/
theorem cnt_mono {R R' : ℕ} (h : R ≤ R') (u : V) (c : Fin D) : cnt G R u c ≤ cnt G R' u c := by
  induction R', h using Nat.le_induction with
  | base => exact le_rfl
  | succ R' _ ih => exact ih.trans (cnt_mono_succ R' u c)

/-- **One step of stability.** -/
theorem cnt_stable_succ (R : ℕ) : ∀ (u : V) (c : Fin D), cnt G R u c < R →
    cnt G (R + 1) u c = cnt G R u c := by
  induction R with
  | zero => intro u c h; omega
  | succ R ih =>
    intro u c h
    rw [cnt_succ] at h
    rw [cnt_succ, cnt_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro q hq
    apply ih
    have := Finset.single_le_sum (f := fun q => cnt G R (G.nbr u c) q) (fun _ _ => Nat.zero_le _) hq
    omega

/-- **Stability**: once `cnt R u c < R`, the count never changes again. -/
theorem cnt_stable {R : ℕ} {u : V} {c : Fin D} (h : cnt G R u c < R) :
    ∀ R', R ≤ R' → cnt G R' u c = cnt G R u c := by
  intro R' hR'
  induction R', hR' using Nat.le_induction with
  | base => rfl
  | succ R' hle ih =>
    rw [cnt_stable_succ R' u c (by omega), ih]

/-- If the count is never below its horizon, the branch is infinite. -/
theorem cnt_ge_of_not_stable {u : V} {c : Fin D} (h : ¬ ∃ R, cnt G R u c < R) (R : ℕ) :
    R ≤ cnt G R u c := by
  by_contra hc
  exact h ⟨R, by omega⟩

open Classical in
/-- **The size of a branch**, in `ℕ∞`: the stable count, or `⊤`. -/
noncomputable def sz (u : V) (c : Fin D) : ℕ∞ :=
  if h : ∃ R, cnt G R u c < R then (cnt G (Nat.find h) u c : ℕ∞) else ⊤

/-- If `h : cnt G R u c < R`, then the count has stabilised by horizon `R` and the branch size `sz (G := G) u c` (the stable value in `ℕ∞`) is exactly the cast of `cnt G R u c`. The hypothesis is a witness for the `∃ R, cnt G R u c < R` condition in the definition of `sz`, and `cnt_stable` identifies the count at the least such horizon with the count at `R`. -/
theorem sz_eq_of_lt {R : ℕ} {u : V} {c : Fin D} (h : cnt G R u c < R) :
    sz (G := G) u c = cnt G R u c := by
  classical
  have hex : ∃ R, cnt G R u c < R := ⟨R, h⟩
  unfold sz
  rw [dif_pos hex]
  have hm : Nat.find hex ≤ R := Nat.find_min' hex h
  have := cnt_stable (Nat.find_spec hex) R hm
  rw [this]

/-- If `h : ¬ ∃ R, cnt G R u c < R`, the count never falls below its horizon, so the branch is infinite and `sz (G := G) u c = ⊤`. This is the `dif_neg` case of the definition of `sz`. -/
theorem sz_eq_top {u : V} {c : Fin D} (h : ¬ ∃ R, cnt G R u c < R) : sz (G := G) u c = ⊤ := by
  classical
  unfold sz
  rw [dif_neg h]

/-- The count at any horizon `R`, cast to `ℕ∞`, is at most the branch size `sz (G := G) u c`: if some `R₀` satisfies `cnt G R₀ u c < R₀`, use `sz_eq_of_lt` and either `cnt_mono` (when `R ≤ R₀`) or stability (`cnt_stable`) (when `R₀ ≤ R`); if no such horizon exists, `sz` is `⊤` by `sz_eq_top` and the inequality is `le_top`. -/
theorem cnt_le_sz (R : ℕ) (u : V) (c : Fin D) : (cnt G R u c : ℕ∞) ≤ sz (G := G) u c := by
  by_cases h : ∃ R, cnt G R u c < R
  · obtain ⟨R₀, hR₀⟩ := h
    rw [sz_eq_of_lt hR₀]
    rcases le_total R R₀ with hle | hle
    · exact_mod_cast cnt_mono hle u c
    · exact_mod_cast (cnt_stable hR₀ R hle).le
  · rw [sz_eq_top h]; exact le_top

/-- A finite size is reached by the count at a large enough horizon. -/
theorem sz_eq_coe_iff {u : V} {c : Fin D} {v : ℕ} :
    sz (G := G) u c = v ↔ ∃ R, cnt G R u c < R ∧ cnt G R u c = v := by
  constructor
  · intro h
    by_cases hex : ∃ R, cnt G R u c < R
    · obtain ⟨R, hR⟩ := hex
      refine ⟨R, hR, ?_⟩
      rw [sz_eq_of_lt hR] at h
      exact_mod_cast h
    · rw [sz_eq_top hex] at h; exact absurd h (ENat.top_ne_natCast v)
  · rintro ⟨R, hR, rfl⟩
    exact sz_eq_of_lt hR

/-- `sz (G := G) u c ≠ ⊤` if and only if some horizon witnesses stability, `∃ R, cnt G R u c < R`. Forward, the contrapositive of `sz_eq_top`; backward, `sz_eq_of_lt` gives `sz (G := G) u c` as a natural-number cast, which is never `⊤` (`ENat.coe_ne_top`). -/
theorem sz_ne_top_iff {u : V} {c : Fin D} : sz (G := G) u c ≠ ⊤ ↔ ∃ R, cnt G R u c < R := by
  constructor
  · intro h
    by_contra hc
    exact h (sz_eq_top hc)
  · rintro ⟨R, hR⟩
    rw [sz_eq_of_lt hR]
    exact ENat.coe_ne_top _

/-- **The recursion of the sizes**: a branch is its first node and the branches beyond it. -/
theorem sz_rec (u : V) (c : Fin D) :
    sz (G := G) u c = 1 + ∑ q ∈ oports G (G.nbr u c) (G.rev u c), sz (G := G) (G.nbr u c) q := by
  classical
  set y := G.nbr u c
  set P := oports G y (G.rev u c)
  by_cases hall : ∀ q ∈ P, ∃ R, cnt G R y q < R
  · -- every sub-branch is finite
    choose! Rq hRq using hall
    set R₀ := P.sup Rq
    have hsub : ∀ q ∈ P, ∀ R, R₀ ≤ R → cnt G R y q = cnt G (Rq q) y q := by
      intro q hq R hR
      exact cnt_stable (hRq q hq) R ((Finset.le_sup hq).trans hR)
    set sv : ℕ := ∑ q ∈ P, cnt G (Rq q) y q
    set R := R₀ + sv + 1
    have hcR : cnt G (R + 1) u c = 1 + sv := by
      rw [cnt_succ]
      congr 1
      exact Finset.sum_congr rfl fun q hq => hsub q hq R (by omega)
    have hlt : cnt G (R + 1) u c < R + 1 := by rw [hcR]; omega
    rw [sz_eq_of_lt hlt, hcR, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
    congr 1
    exact Finset.sum_congr rfl fun q hq => (sz_eq_of_lt (hRq q hq)).symm
  · -- some sub-branch is infinite
    push Not at hall
    obtain ⟨q₀, hq₀, hinf⟩ := hall
    have hinf' : ¬ ∃ R, cnt G R y q₀ < R := by
      rintro ⟨R, hR⟩; exact absurd hR (not_lt.2 (hinf R))
    have hu : ¬ ∃ R, cnt G R u c < R := by
      rintro ⟨R, hR⟩
      cases R with
      | zero => omega
      | succ R =>
        have hR' : 1 + ∑ q ∈ P, cnt G R y q < R + 1 := hR
        have h1 := Finset.single_le_sum (f := fun q => cnt G R y q) (fun _ _ => Nat.zero_le _) hq₀
        have h2 := hinf R
        omega
    rw [sz_eq_top hu]
    have : sz (G := G) y q₀ = ⊤ := sz_eq_top hinf'
    have hle : sz (G := G) y q₀ ≤ ∑ q ∈ P, sz (G := G) y q :=
      Finset.single_le_sum (f := fun q => sz (G := G) y q) (fun _ _ => bot_le) hq₀
    rw [this, top_le_iff] at hle
    rw [hle]
    simp

/-- A branch has at least one walk. -/
theorem one_le_sz (u : V) (c : Fin D) : 1 ≤ sz (G := G) u c := by
  rw [sz_rec]; exact le_self_add

/-! ## What `Explore_j` returns -/

/-- **The value of a branch at level `j`**: its size if it is below `2^j`, FAIL (`none`)
otherwise. -/
def val (j : ℕ) (u : V) (c : Fin D) : Option ℕ :=
  if cnt G (2 ^ j) u c < 2 ^ j then some (cnt G (2 ^ j) u c) else none

/-- `val (G := G) j u c = some v` if and only if the branch size `sz (G := G) u c` equals `v` (as a natural number) and `v < 2 ^ j`. `val` returns `some (cnt G (2 ^ j) u c)` exactly when `cnt G (2 ^ j) u c < 2 ^ j`; in that case `sz_eq_of_lt` identifies the size with that count, and conversely `cnt_le_sz` forces the count at horizon `2 ^ j` to be at most `v < 2 ^ j`, hence equal to `v`. -/
theorem val_some_iff {j : ℕ} {u : V} {c : Fin D} {v : ℕ} :
    val (G := G) j u c = some v ↔ sz (G := G) u c = v ∧ v < 2 ^ j := by
  unfold val
  constructor
  · intro h
    split_ifs at h with hlt
    · cases h
      exact ⟨sz_eq_of_lt hlt, hlt⟩
  · rintro ⟨hs, hv⟩
    have hle : (cnt G (2 ^ j) u c : ℕ∞) ≤ v := hs ▸ cnt_le_sz _ u c
    have hle' : cnt G (2 ^ j) u c ≤ v := by exact_mod_cast hle
    have hlt : cnt G (2 ^ j) u c < 2 ^ j := by omega
    rw [if_pos hlt, sz_eq_of_lt hlt] at *
    have : cnt G (2 ^ j) u c = v := by exact_mod_cast hs
    rw [this]

/-- `val (G := G) j u c = none` if and only if `(2 ^ j : ℕ∞) ≤ sz (G := G) u c`. `val` returns `none` exactly when `cnt G (2 ^ j) u c ≥ 2 ^ j`, which with `cnt_le_sz` bounds `2 ^ j` by `sz`; conversely, if `sz` were below `2 ^ j`, `sz_eq_of_lt` would give a count at horizon `2 ^ j` below `2 ^ j`, contradicting the bound. -/
theorem val_none_iff {j : ℕ} {u : V} {c : Fin D} :
    val (G := G) j u c = none ↔ (2 ^ j : ℕ∞) ≤ sz (G := G) u c := by
  unfold val
  constructor
  · intro h
    split_ifs at h with hlt
    have : 2 ^ j ≤ cnt G (2 ^ j) u c := by omega
    have h2 := cnt_le_sz (G := G) (2 ^ j) u c
    calc (2 ^ j : ℕ∞) = ((2 ^ j : ℕ) : ℕ∞) := by push_cast; rfl
      _ ≤ (cnt G (2 ^ j) u c : ℕ∞) := by exact_mod_cast this
      _ ≤ _ := h2
  · intro h
    rw [if_neg]
    intro hlt
    rw [sz_eq_of_lt hlt] at h
    have : ((2 ^ j : ℕ) : ℕ∞) ≤ (cnt G (2 ^ j) u c : ℕ∞) := by push_cast; exact h
    have := (ENat.natCast_le_natCast.1 this)
    omega

/-- If `h : val (G := G) j u c = some v`, then `v < 2 ^ j`: this is the second component of `val_some_iff` applied to `h`. -/
theorem val_some_lt {j : ℕ} {u : V} {c : Fin D} {v : ℕ} (h : val (G := G) j u c = some v) :
    v < 2 ^ j := (val_some_iff.1 h).2

end MobilityMatters.Survey.Exploration.TreePolylog
