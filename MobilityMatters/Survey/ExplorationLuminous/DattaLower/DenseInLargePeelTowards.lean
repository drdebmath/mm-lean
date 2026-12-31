module

public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.FairRuns
public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseSwap
public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseThree
public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseInLargeFreeze
public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseInLargeCompress
public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseInLargeOutward
public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseInLargeOneSingleton

@[expose] public section

/-!
# Datta et al. (2013), Theorem 3.1, border robots only step in, five or more robots: first missing inward move at x, no outward move, k ≥ 2x+2, G(x)

Subtask of hub task 78 (`DenseInLarge.lean`).  Case of the written proof
`proof/datta2013-dense-in-large.md`, §3G; the proof below uses only endings of the §2 kind (it avoids those of §4 and §5).  Notation of that proof: `B(b)` an inward move of an
end `b`-tower next to a singleton, `A(b)` an outward one, `G(b)` / `D(b)` a singleton next to a `b`-tower
moving towards / away from it.  Start with one block on nodes `0 … k-1`; node `k` is never visited.

Proof (written for this file; it takes a one-sided route that avoids the endings of §4 and §5).
Neither `B(x)` nor `A(x)` exists, so an end `x`-tower next to a singleton stays.  Let
`P = R(0,x+1,0)`, the view of an isolated `(x+1)`-tower.

* `P` moves (`some_case`).  Compress to `S_x` (`DenseInLargeFreeze.compress_to`).  Round 1
  activates every robot: the end towers (`(0,x,1)`, `(1,x,0)`) and the interior singletons
  (`(1,1,1)`, `hM`) stay, and both inner border singletons join the end towers by `G(x)`.  Round 2:
  these two robots see `(0,x+1,0)` and step back, which gives `S_x` with the same labels.  A
  recurrent cycle (`DenseInLargeCompress.defeats_of_relabel_cycle`).
* `P = none` (`none_case`): an isolated `(x+1)`-tower is inert.  Peel from the left only.  Level
  `t` compresses the left end of the residual block into an `x`-tower by `B(1), …, B(x-1)`
  (`lc_round`).  The next singleton (view `(x,1,1)`) joins it by `G(x)` (`pe_round`), leaving an
  isolated `(x+1)`-tower on node `t(x+1)+x-1` (robots `t(x+1), …, t(x+1)+x`, `pk`) and a gap
  (`levels`).  After `L = ⌊(k-x)/(x+1)⌋ ≥ 1` levels the residual block `[s, k-1]`,
  `s = L(x+1)`, has `r ∈ [x, 2x]` robots.  It compresses fully by `B(b)` for `b ≤ (r-1)/2 < x`
  (`fi_round`, `fin_compress`), and ends as in `DenseInLargeCompress.compress`:
  - odd `r`: an isolated `r`-tower that either stays (freeze) or splits `q` robots each way
    and returns by `B(q)` (cycle);
  - even `r`: two adjacent `(q+1)`-towers that stay (freeze), step out (cycle through `S_q`),
    or exchange one robot each way (cycle).

  The peeled robots see `(0,x+1,0)` throughout (`view_peel`) and are activated in the freeze
  round or in the first round of each cycle, where they stay.  Every configuration lies in
  `[0, k-1]` (`Reach`), so a freeze leaves node `k` unvisited (`defeats_freeze`).

`hd`, `h5` are not used beyond `2x+2 ≤ k`.

| source | Lean name | status |
|---|---|---|
| [Datta2013Local] Lemmas 3.5-3.8 (repaired), this case | `peelTowards` | PROVED |
| `R(0,x+1,0)` moves: peel and split back | `some_case` | PROVED (helper) |
| `R(0,x+1,0) = none`: repeated one-sided peeling, compression, endings | `none_case` | PROVED (helper) |
| peeled towers, configurations by node numbers | `pk`, `mk`, `cfgP`, `fc`, `levF`, `finF`, `qn` | DEFINED |
| counts and views | `fc_mk_peel`, `fc_mk_res`, `fc_mk_gap`, `view_cfgP`, `view_res`, `view_peel`, `fc_gl`, `fc_clamp`, `fc_clampP`, `fc_qn` | PROVED (helper) |
| rounds and prefixes avoiding node `k` | `lc_round`, `pe_round`, `fi_round`, `level_inner`, `levels`, `fin_compress`, `Reach` | PROVED (helper) |
-/

namespace MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseInLargePeelTowards

open MobilityMatters.Survey.ExplorationLuminous.DattaLower.FairRuns

/-! ### Arithmetic of the peeled towers -/

theorem mulgap (a b c : ℕ) (h : a < b) : a * c + c ≤ b * c := by
  have h' : a + 1 ≤ b := h
  have := Nat.mul_le_mul h' (le_refl c)
  rw [Nat.add_mul, Nat.one_mul] at this
  exact this

theorem base_le (x j : ℕ) :
    j / (x + 1) * (x + 1) ≤ j ∧ j < j / (x + 1) * (x + 1) + (x + 1) := by
  have h1 := Nat.div_add_mod j (x + 1)
  have h2 := Nat.mod_lt j (show 0 < x + 1 by omega)
  have h3 : (x + 1) * (j / (x + 1)) = j / (x + 1) * (x + 1) := Nat.mul_comm _ _
  omega

theorem base_sep (x i j : ℕ) :
    i / (x + 1) * (x + 1) = j / (x + 1) * (x + 1) ∨
    i / (x + 1) * (x + 1) + (x + 1) ≤ j / (x + 1) * (x + 1) ∨
    j / (x + 1) * (x + 1) + (x + 1) ≤ i / (x + 1) * (x + 1) := by
  rcases lt_trichotomy (i / (x + 1)) (j / (x + 1)) with h | h | h
  · exact Or.inr (Or.inl (mulgap _ _ _ h))
  · exact Or.inl (by rw [h])
  · exact Or.inr (Or.inr (mulgap _ _ _ h))

theorem base_lt (x L j : ℕ) (hj : j < L * (x + 1)) :
    j / (x + 1) * (x + 1) + (x + 1) ≤ L * (x + 1) :=
  mulgap _ _ _ ((Nat.div_lt_iff_lt_mul (by omega)).2 hj)

theorem base_eq (x i j : ℕ) (h1 : i * (x + 1) ≤ j) (h2 : j < i * (x + 1) + (x + 1)) :
    j / (x + 1) * (x + 1) = i * (x + 1) := by
  have a : j / (x + 1) < i + 1 :=
    (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [Nat.add_mul, Nat.one_mul]; exact h2)
  have b : i ≤ j / (x + 1) := (Nat.le_div_iff_mul_le (by omega)).2 h1
  have : j / (x + 1) = i := by omega
  rw [this]

/-! ### Configurations given by node numbers -/

/-- The node of a robot of the peeled towers: robots `t(x+1), …, t(x+1)+x` on node `t(x+1)+x-1`. -/
def pk (x j : ℕ) : ℕ := j / (x + 1) * (x + 1) + x - 1

/-- Peeled towers on the robots below `s`, the robots from `s` on placed by `g` from node `s`. -/
def mk (x s : ℕ) (g : ℕ → ℕ) (j : ℕ) : ℕ := if j < s then pk x j else s + g (j - s)

/-- The labelled configuration of a node function. -/
def cfgP (n k : ℕ) (f : ℕ → ℕ) (j : Fin k) : ZMod n := ((f j.val : ℕ) : ZMod n)

/-- The number of robots `j < r` with `g j = w`. -/
def fc (r : ℕ) (g : ℕ → ℕ) (w : ℕ) : ℕ := ((Finset.range r).filter (fun j => g j = w)).card

theorem cnt_cfgP {n k : ℕ} (hk : k < n) (f : ℕ → ℕ) (hf : ∀ j, j < k → f j < k) (v : ℕ)
    (hv : v < n) : DenseSwap.cnt (cfgP n k f) (v : ZMod n) = fc k f v :=
  DenseInLargeOneSingleton.cnt_nat f (fun j hj => by have := hf j hj; omega) v hv

theorem fc_zero_of_ge (k : ℕ) (f : ℕ → ℕ) (hf : ∀ j, j < k → f j < k) (v : ℕ) (hv : k ≤ v) :
    fc k f v = 0 := by
  unfold fc
  rw [Finset.card_eq_zero]
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
  rintro ⟨hj, he⟩
  have := hf j hj
  omega

theorem view_cfgP {n k : ℕ} (hk : k < n) (f : ℕ → ℕ) (hf : ∀ j, j < k → f j < k) (i : Fin k) :
    DenseSwap.cnt (cfgP n k f) (cfgP n k f i - 1) =
        (if f i.val = 0 then 0 else fc k f (f i.val - 1)) ∧
      DenseSwap.cnt (cfgP n k f) (cfgP n k f i) = fc k f (f i.val) ∧
      DenseSwap.cnt (cfgP n k f) (cfgP n k f i + 1) = fc k f (f i.val + 1) := by
  have hi := hf i.val i.isLt
  refine ⟨?_, cnt_cfgP hk f hf _ (by omega), ?_⟩
  · split_ifs with h0
    · have e : cfgP n k f i - 1 = ((n - 1 : ℕ) : ZMod n) := by
        simp only [cfgP, h0, Nat.cast_zero, Nat.cast_sub (show 1 ≤ n by omega), ZMod.natCast_self]
        simp
      rw [e, cnt_cfgP hk f hf _ (by omega), fc_zero_of_ge k f hf _ (by omega)]
    · have e : cfgP n k f i - 1 = ((f i.val - 1 : ℕ) : ZMod n) := by
        simp only [cfgP, Nat.cast_sub (show 1 ≤ f i.val by omega), Nat.cast_one]
      rw [e, cnt_cfgP hk f hf _ (by omega)]
  · have e : cfgP n k f i + 1 = ((f i.val + 1 : ℕ) : ZMod n) := by simp [cfgP]
    rw [e, cnt_cfgP hk f hf _ (by omega)]

/-! ### Counts with peeled towers -/

/-- The counts at the peeled tower of robot `i` and its two neighbours: `x+1`, `0`, `0`. -/
theorem fc_mk_peel (x L k : ℕ) (hx : 2 ≤ x) (hsk : L * (x + 1) ≤ k) (g : ℕ → ℕ) (i : ℕ)
    (hi : i < L * (x + 1)) :
    1 ≤ pk x i ∧ fc k (mk x (L * (x + 1)) g) (pk x i) = x + 1 ∧
      fc k (mk x (L * (x + 1)) g) (pk x i - 1) = 0 ∧
      fc k (mk x (L * (x + 1)) g) (pk x i + 1) = 0 := by
  have K1i := base_le x i
  have K5i := base_lt x L i hi
  have hp : pk x i = i / (x + 1) * (x + 1) + x - 1 := rfl
  refine ⟨by omega, ?_, ?_, ?_⟩
  · unfold fc
    have e : (Finset.range k).filter (fun j => mk x (L * (x + 1)) g j = pk x i) =
        Finset.Ico (i / (x + 1) * (x + 1)) (i / (x + 1) * (x + 1) + (x + 1)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      have K1j := base_le x j
      have S := base_sep x i j
      unfold mk pk
      split_ifs with hj <;> omega
    rw [e, Nat.card_Ico]
    omega
  · unfold fc
    rw [Finset.card_eq_zero]
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
    have K1j := base_le x j
    have S := base_sep x i j
    unfold mk pk
    split_ifs with hj <;> omega
  · unfold fc
    rw [Finset.card_eq_zero]
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
    have K1j := base_le x j
    have S := base_sep x i j
    unfold mk pk
    split_ifs with hj <;> omega

/-- A robot placed by `g` is at node `s + w` only if it is one of the robots from `s` on. -/
theorem mk_res_mem (x L : ℕ) (g : ℕ → ℕ) (w i : ℕ)
    (he : mk x (L * (x + 1)) g i = L * (x + 1) + w) :
    L * (x + 1) ≤ i ∧ g (i - L * (x + 1)) = w := by
  unfold mk at he
  split_ifs at he with h
  · have := base_lt x L i h
    have := base_le x i
    unfold pk at he
    omega
  · omega

/-- The counts from node `s` on are those of the robots placed by `g`. -/
theorem fc_mk_res (x L k : ℕ) (hsk : L * (x + 1) ≤ k) (g : ℕ → ℕ) (w : ℕ) :
    fc k (mk x (L * (x + 1)) g) (L * (x + 1) + w) = fc (k - L * (x + 1)) g w := by
  unfold fc
  apply Finset.card_bij (fun i _ => i - L * (x + 1))
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    have := mk_res_mem x L g w i hi.2
    exact ⟨by omega, this.2⟩
  · intro i hi j hj h
    simp only [Finset.mem_filter, Finset.mem_range] at hi hj
    have := mk_res_mem x L g w i hi.2
    have := mk_res_mem x L g w j hj.2
    omega
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_range] at hc
    refine ⟨L * (x + 1) + c, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    have hn : ¬ (L * (x + 1) + c < L * (x + 1)) := by omega
    unfold mk
    simp only [hn, ↓reduceIte]
    have : L * (x + 1) + c - L * (x + 1) = c := by omega
    rw [this, hc.2]

/-- The gap node `s - 1` is empty. -/
theorem fc_mk_gap (x L k : ℕ) (hx : 2 ≤ x) (hL : 1 ≤ L) (g : ℕ → ℕ) :
    fc k (mk x (L * (x + 1)) g) (L * (x + 1) - 1) = 0 := by
  unfold fc
  rw [Finset.card_eq_zero]
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
  have K1j := base_le x j
  have h1 : 1 * (x + 1) ≤ L * (x + 1) := Nat.mul_le_mul hL (le_refl _)
  unfold mk
  split_ifs with hj
  · have := base_lt x L j hj
    unfold pk
    omega
  · omega

theorem mk_lt (x L k : ℕ) (hx : 2 ≤ x) (hsk : L * (x + 1) ≤ k) (g : ℕ → ℕ)
    (hg : ∀ c, c < k - L * (x + 1) → g c < k - L * (x + 1)) :
    ∀ j, j < k → mk x (L * (x + 1)) g j < k := by
  intro j hj
  unfold mk
  split_ifs with h
  · have := base_lt x L j h
    have := base_le x j
    unfold pk
    omega
  · have := hg (j - L * (x + 1)) (by omega)
    omega

/-- The view of a robot placed by `g`: the counts of `g` around its node. -/
theorem view_res {n k : ℕ} (hk : k < n) (x L : ℕ) (hx : 2 ≤ x) (hsk : L * (x + 1) ≤ k)
    (g : ℕ → ℕ) (hg : ∀ c, c < k - L * (x + 1) → g c < k - L * (x + 1))
    (i : Fin k) (hi : L * (x + 1) ≤ i.val) :
    DenseSwap.cnt (cfgP n k (mk x (L * (x + 1)) g)) (cfgP n k (mk x (L * (x + 1)) g) i - 1) =
        (if g (i.val - L * (x + 1)) = 0 then 0
          else fc (k - L * (x + 1)) g (g (i.val - L * (x + 1)) - 1)) ∧
      DenseSwap.cnt (cfgP n k (mk x (L * (x + 1)) g)) (cfgP n k (mk x (L * (x + 1)) g) i) =
        fc (k - L * (x + 1)) g (g (i.val - L * (x + 1))) ∧
      DenseSwap.cnt (cfgP n k (mk x (L * (x + 1)) g)) (cfgP n k (mk x (L * (x + 1)) g) i + 1) =
        fc (k - L * (x + 1)) g (g (i.val - L * (x + 1)) + 1) := by
  obtain ⟨h1, h2, h3⟩ := view_cfgP hk _ (mk_lt x L k hx hsk g hg) i
  have hm : mk x (L * (x + 1)) g i.val = L * (x + 1) + g (i.val - L * (x + 1)) := by
    have hn : ¬ (i.val < L * (x + 1)) := by omega
    unfold mk
    simp only [hn, ↓reduceIte]
  rw [hm] at h1 h2 h3
  generalize g (i.val - L * (x + 1)) = w at h1 h2 h3 ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]
    by_cases hw : w = 0
    · subst hw
      by_cases hs0 : L * (x + 1) = 0
      · simp [hs0]
      · have hL : 0 < L := Nat.pos_of_ne_zero (fun h => hs0 (by rw [h, Nat.zero_mul]))
        simp only [Nat.add_zero, hs0, ↓reduceIte]
        exact fc_mk_gap x L k hx hL g
    · have hc : ¬ (L * (x + 1) + w = 0) := by omega
      simp only [hc, hw, ↓reduceIte]
      have e : L * (x + 1) + w - 1 = L * (x + 1) + (w - 1) := by omega
      rw [e]
      exact fc_mk_res x L k hsk g (w - 1)
  · rw [h2]
    exact fc_mk_res x L k hsk g w
  · rw [h3, Nat.add_assoc]
    exact fc_mk_res x L k hsk g (w + 1)

/-! ### Left compression and peeling -/

/-- The residual block with its left end compressed into a `b`-tower. -/
def gl (b c : ℕ) : ℕ := if c < b then b - 1 else c

theorem gl_lt (r b c : ℕ) (hb : 1 ≤ b) (hbr : b ≤ r) (hc : c < r) : gl b c < r := by
  unfold gl; split_ifs <;> omega

theorem fc_gl (r b w : ℕ) (hb : 1 ≤ b) (hbr : b ≤ r) :
    fc r (gl b) w = if w = b - 1 then b else if b ≤ w ∧ w < r then 1 else 0 := by
  unfold fc
  split_ifs with h1 h2
  · have e : (Finset.range r).filter (fun c => gl b c = w) = Finset.range b := by
      ext c; simp only [Finset.mem_filter, Finset.mem_range]; unfold gl; split_ifs <;> omega
    rw [e, Finset.card_range]
  · rw [Finset.card_eq_one]
    refine ⟨w, ?_⟩
    ext c; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; unfold gl
    split_ifs <;> omega
  · rw [Finset.card_eq_zero]
    ext c; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
    unfold gl; split_ifs <;> omega

/-- Level `L`, stage `b`: `L` peeled towers, then a `b`-tower and singletons up to node `k-1`. -/
abbrev levF (x L b : ℕ) : ℕ → ℕ := mk x (L * (x + 1)) (gl b)

theorem levF_lt (x L b k : ℕ) (hx : 2 ≤ x) (hb : 1 ≤ b) (hsb : L * (x + 1) + b ≤ k) :
    ∀ j, j < k → levF x L b j < k :=
  mk_lt x L k hx (by omega) (gl b) (fun c hc => gl_lt _ b c hb (by omega) hc)

theorem inside_cfgP {n k : ℕ} (hk : k < n) (f : ℕ → ℕ) (hf : ∀ j, j < k → f j < k)
    (i : Fin k) : cfgP n k f i ≠ (k : ZMod n) := by
  intro h
  have hi := hf i.val i.isLt
  have := DenseSwap.natCast_inj_of_lt (n := n) (by omega) hk h
  omega

/-- A finite schedule from `p` to `q` all of whose positions avoid node `k`. -/
def Reach {n k : ℕ} (R : ℕ → ℕ → ℕ → Option Bool) (p q : Fin k → ZMod n) : Prop :=
  ∃ l : List (Finset (Fin k) × (Fin k → Bool)), exec (ringNext R) p l = q ∧
    ∀ t i, exec (ringNext R) p (l.take t) i ≠ (k : ZMod n)

theorem reach_refl {n k : ℕ} (R : ℕ → ℕ → ℕ → Option Bool) (p : Fin k → ZMod n)
    (hp : ∀ i, p i ≠ (k : ZMod n)) : Reach R p p :=
  ⟨[], rfl, fun t i => by simpa [exec] using hp i⟩

theorem reach_trans {n k : ℕ} {R : ℕ → ℕ → ℕ → Option Bool} {p q r : Fin k → ZMod n}
    (h1 : Reach R p q) (h2 : Reach R q r) : Reach R p r := by
  obtain ⟨l₁, e₁, i₁⟩ := h1
  obtain ⟨l₂, e₂, i₂⟩ := h2
  refine ⟨l₁ ++ l₂, by rw [exec_append, e₁, e₂], fun t i => ?_⟩
  by_cases ht : t ≤ l₁.length
  · rw [List.take_append_of_le_length ht]
    exact i₁ t i
  · obtain ⟨m, rfl⟩ : ∃ m, t = l₁.length + m := ⟨t - l₁.length, by omega⟩
    rw [List.take_append, exec_append,
      List.take_of_length_le (show l₁.length ≤ l₁.length + m by omega), e₁,
      Nat.add_sub_cancel_left]
    exact i₂ m i

theorem reach_step {n k : ℕ} {R : ℕ → ℕ → ℕ → Option Bool} {p : Fin k → ZMod n}
    (S : Finset (Fin k)) (o : Fin k → Bool) (hp : ∀ i, p i ≠ (k : ZMod n))
    (hq : ∀ i, ringNext R p S o i ≠ (k : ZMod n)) : Reach R p (ringNext R p S o) := by
  refine ⟨[(S, o)], rfl, fun t i => ?_⟩
  cases t with
  | zero => exact hp i
  | succ t => simpa [exec] using hq i

/-- **`B(b)` on the left end of the residual block**: stage `b` to stage `b+1`. -/
theorem lc_round {n k : ℕ} (hk : k < n) (R : ℕ → ℕ → ℕ → Option Bool) (x L b : ℕ) (hx : 2 ≤ x)
    (hb : 1 ≤ b) (hsb : L * (x + 1) + b < k)
    (hB : R 0 b 1 = some true ∨ R 1 b 0 = some false) :
    ∃ o : Fin k → Bool, ringNext R (cfgP n k (levF x L b))
      (Finset.univ.filter (fun j : Fin k => L * (x + 1) ≤ j.val ∧ j.val < L * (x + 1) + b)) o =
      cfgP n k (levF x L (b + 1)) := by
  classical
  refine DenseInLargeCompress.round_of_moves R _ _ _ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨c1, c2, c3⟩ := view_res hk x L hx (by omega) (gl b)
      (fun c hc => gl_lt _ b c hb (by omega) hc) j hj.1
    have hg : gl b (j.val - L * (x + 1)) = b - 1 := by unfold gl; split_ifs <;> omega
    have F := fun w => fc_gl (k - L * (x + 1)) b w hb (by omega)
    have e1 : (if b - 1 = 0 then 0 else fc (k - L * (x + 1)) (gl b) (b - 1 - 1)) = 0 := by
      rw [F]; split_ifs <;> omega
    have e2 : fc (k - L * (x + 1)) (gl b) (b - 1) = b := by rw [F]; split_ifs <;> omega
    have e3 : fc (k - L * (x + 1)) (gl b) (b - 1 + 1) = 1 := by rw [F]; split_ifs <;> omega
    rw [hg, e1] at c1
    rw [hg, e2] at c2
    rw [hg, e3] at c3
    have a1 : levF x L (b + 1) j.val = levF x L b j.val + 1 := by
      unfold levF mk gl; split_ifs <;> omega
    have ht : cfgP n k (levF x L (b + 1)) j = cfgP n k (levF x L b) j + 1 := by
      show ((levF x L (b + 1) j.val : ℕ) : ZMod n) = ((levF x L b j.val : ℕ) : ZMod n) + 1
      rw [a1, Nat.cast_add, Nat.cast_one]
    rw [ht]
    exact (DenseThree.move_opts R _ j 0 b 1 c1 c2 c3).2.1 hB
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    show ((levF x L (b + 1) j.val : ℕ) : ZMod n) = ((levF x L b j.val : ℕ) : ZMod n)
    congr 1
    unfold levF mk gl; split_ifs <;> omega

/-- **`G(x)`: peeling**: the singleton next to the `x`-tower joins it; the next level starts. -/
theorem pe_round {n k : ℕ} (hk : k < n) (R : ℕ → ℕ → ℕ → Option Bool) (x L : ℕ) (hx : 2 ≤ x)
    (hsx : L * (x + 1) + x + 1 < k) (hGx : R x 1 1 = some false ∨ R 1 1 x = some true)
    (pr : Fin k) (hpr : pr.val = L * (x + 1) + x) :
    ∃ o : Fin k → Bool, ringNext R (cfgP n k (levF x L x)) {pr} o =
      cfgP n k (levF x (L + 1) 1) := by
  classical
  have eL : (L + 1) * (x + 1) = L * (x + 1) + (x + 1) := by ring
  refine DenseInLargeCompress.round_of_moves R _ _ _ ?_ ?_
  · intro j hj
    rw [Finset.mem_singleton] at hj
    have hjv : j.val = L * (x + 1) + x := by rw [hj]; exact hpr
    obtain ⟨c1, c2, c3⟩ := view_res hk x L hx (by omega) (gl x)
      (fun c hc => gl_lt _ x c (by omega) (by omega) hc) j (by omega)
    have hg : gl x (j.val - L * (x + 1)) = x := by unfold gl; split_ifs <;> omega
    have F := fun w => fc_gl (k - L * (x + 1)) x w (by omega) (by omega)
    have e1 : (if x = 0 then 0 else fc (k - L * (x + 1)) (gl x) (x - 1)) = x := by
      rw [F]; split_ifs <;> omega
    have e2 : fc (k - L * (x + 1)) (gl x) x = 1 := by rw [F]; split_ifs <;> omega
    have e3 : fc (k - L * (x + 1)) (gl x) (x + 1) = 1 := by rw [F]; split_ifs <;> omega
    rw [hg, e1] at c1
    rw [hg, e2] at c2
    rw [hg, e3] at c3
    have hb := base_eq x L j.val (by omega) (by omega)
    have a1 : levF x L x j.val = levF x (L + 1) 1 j.val + 1 := by
      unfold levF mk gl pk; split_ifs <;> omega
    have ht : cfgP n k (levF x (L + 1) 1) j = cfgP n k (levF x L x) j - 1 := by
      show ((levF x (L + 1) 1 j.val : ℕ) : ZMod n) = ((levF x L x j.val : ℕ) : ZMod n) - 1
      rw [a1, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    rw [ht]
    exact (DenseThree.move_opts R _ j x 1 1 c1 c2 c3).2.2 hGx
  · intro j hj
    rw [Finset.mem_singleton] at hj
    have hjv : j.val ≠ L * (x + 1) + x := fun h => hj (Fin.ext (by omega))
    show ((levF x (L + 1) 1 j.val : ℕ) : ZMod n) = ((levF x L x j.val : ℕ) : ZMod n)
    congr 1
    by_cases hr : L * (x + 1) ≤ j.val ∧ j.val < L * (x + 1) + (x + 1)
    · have hb := base_eq x L j.val hr.1 hr.2
      unfold levF mk gl pk; split_ifs <;> omega
    · unfold levF mk gl; split_ifs <;> omega

/-- The left compression of one level: stage `1` to stage `b ≤ x`. -/
theorem level_inner {n k : ℕ} (hk : k < n) (R : ℕ → ℕ → ℕ → Option Bool) (x L : ℕ)
    (hx : 2 ≤ x) (hlow : ∀ b : ℕ, 1 ≤ b → b < x → (R 0 b 1 = some true ∨ R 1 b 0 = some false))
    (hL : L * (x + 1) + x + 1 < k) :
    ∀ b, 1 ≤ b → b ≤ x → Reach R (cfgP n k (levF x L 1)) (cfgP n k (levF x L b)) := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base =>
    intro _
    exact reach_refl R _ (inside_cfgP hk _ (levF_lt x L 1 k hx le_rfl (by omega)))
  | succ b hb ih =>
    intro hbx
    obtain ⟨o, ho⟩ := lc_round (n := n) hk R x L b hx hb (by omega) (hlow b hb (by omega))
    refine reach_trans (ih (by omega)) ?_
    rw [← ho]
    exact reach_step _ o (inside_cfgP hk _ (levF_lt x L b k hx hb (by omega)))
      (fun i => by rw [ho]; exact inside_cfgP hk _ (levF_lt x L (b + 1) k hx (by omega) (by omega)) i)

/-- **Repeated peeling**: from the block to `L` peeled towers and the residual block. -/
theorem levels {n k : ℕ} (hk : k < n) (R : ℕ → ℕ → ℕ → Option Bool) (x : ℕ) (hx : 2 ≤ x)
    (hlow : ∀ b : ℕ, 1 ≤ b → b < x → (R 0 b 1 = some true ∨ R 1 b 0 = some false))
    (hGx : R x 1 1 = some false ∨ R 1 1 x = some true) :
    ∀ L, L * (x + 1) + x ≤ k → Reach R (cfgP n k (levF x 0 1)) (cfgP n k (levF x L 1)) := by
  intro L
  induction L with
  | zero =>
    intro _
    exact reach_refl R _ (inside_cfgP hk _ (levF_lt x 0 1 k hx le_rfl (by omega)))
  | succ L ih =>
    intro hL
    have eL : (L + 1) * (x + 1) = L * (x + 1) + (x + 1) := by ring
    refine reach_trans (ih (by omega))
      (reach_trans (level_inner hk R x L hx hlow (by omega) x (by omega) le_rfl) ?_)
    obtain ⟨pr, hpr⟩ : ∃ pr : Fin k, pr.val = L * (x + 1) + x := ⟨⟨L * (x + 1) + x, by omega⟩, rfl⟩
    obtain ⟨o, ho⟩ := pe_round (n := n) hk R x L hx (by omega) hGx pr hpr
    rw [← ho]
    exact reach_step _ o (inside_cfgP hk _ (levF_lt x L x k hx (by omega) (by omega)))
      (fun i => by rw [ho]; exact inside_cfgP hk _ (levF_lt x (L + 1) 1 k hx le_rfl (by omega)) i)

/-! ### Full compression of the last residual block -/

/-- The last residual block in the pattern `S_b` of its own nodes. -/
abbrev finF (x k L b : ℕ) : ℕ → ℕ :=
  mk x (L * (x + 1)) (DenseInLargeFreeze.clampNode (k - L * (x + 1)) b)

theorem fc_clamp (r b w : ℕ) (hb : 1 ≤ b) (hbr : 2 * b + 1 ≤ r) :
    fc r (DenseInLargeFreeze.clampNode r b) w = DenseInLargeFreeze.cntS r b w :=
  (DenseInLargeCompress.cnt_sPos_filter (n := r + w + 1) (k := r) (by omega) b hb (by omega) w
    (by omega)).symm.trans
    (DenseInLargeFreeze.cnt_sPos (n := r + w + 1) (k := r) (by omega) b hb hbr w (by omega))

theorem fc_clampP (r q w : ℕ) (hq1 : 2 * q + 1 ≤ r) (hq2 : r ≤ 2 * q + 2) :
    fc r (DenseInLargeFreeze.clampNode r (q + 1)) w =
      if w = q then (if r = 2 * q + 1 then r else q + 1)
      else if w = q + 1 ∧ r = 2 * q + 2 then q + 1 else 0 :=
  (DenseInLargeCompress.cnt_sPos_filter (n := r + w + 1) (k := r) (by omega) (q + 1) (by omega)
    (by omega) w (by omega)).symm.trans
    (DenseInLargeCompress.cntP (n := r + w + 1) (k := r) (by omega) hq1 hq2 w (by omega))

theorem finF_lt (x k L b : ℕ) (hx : 2 ≤ x) (hb : 1 ≤ b) (hsk : L * (x + 1) + b ≤ k) :
    ∀ j, j < k → finF x k L b j < k :=
  mk_lt x L k hx (by omega) _
    (fun c hc => DenseInLargeCompress.clamp_lt _ b c hb (by omega) hc)

/-- The view of a robot placed by `g`, from the counts of `g`. -/
theorem res_counts {n k : ℕ} (hk : k < n) (x L : ℕ) (hx : 2 ≤ x) (hsk : L * (x + 1) ≤ k)
    (g : ℕ → ℕ) (hg : ∀ c, c < k - L * (x + 1) → g c < k - L * (x + 1))
    (i : Fin k) (hi : L * (x + 1) ≤ i.val) (w a b c : ℕ) (hw : g (i.val - L * (x + 1)) = w)
    (ha : (if w = 0 then 0 else fc (k - L * (x + 1)) g (w - 1)) = a)
    (hb : fc (k - L * (x + 1)) g w = b) (hc : fc (k - L * (x + 1)) g (w + 1) = c) :
    DenseSwap.cnt (cfgP n k (mk x (L * (x + 1)) g)) (cfgP n k (mk x (L * (x + 1)) g) i - 1) = a ∧
      DenseSwap.cnt (cfgP n k (mk x (L * (x + 1)) g)) (cfgP n k (mk x (L * (x + 1)) g) i) = b ∧
      DenseSwap.cnt (cfgP n k (mk x (L * (x + 1)) g)) (cfgP n k (mk x (L * (x + 1)) g) i + 1) =
        c := by
  obtain ⟨c1, c2, c3⟩ := view_res hk x L hx hsk g hg i hi
  rw [hw] at c1 c2 c3
  exact ⟨c1.trans ha, c2.trans hb, c3.trans hc⟩

/-- The view of a robot of a peeled tower: `(0, x+1, 0)`. -/
theorem view_peel {n k : ℕ} (hk : k < n) (x L : ℕ) (hx : 2 ≤ x) (hsk : L * (x + 1) ≤ k)
    (g : ℕ → ℕ) (hg : ∀ c, c < k - L * (x + 1) → g c < k - L * (x + 1))
    (i : Fin k) (hi : i.val < L * (x + 1)) :
    DenseSwap.cnt (cfgP n k (mk x (L * (x + 1)) g)) (cfgP n k (mk x (L * (x + 1)) g) i - 1) = 0 ∧
      DenseSwap.cnt (cfgP n k (mk x (L * (x + 1)) g)) (cfgP n k (mk x (L * (x + 1)) g) i) =
        x + 1 ∧
      DenseSwap.cnt (cfgP n k (mk x (L * (x + 1)) g)) (cfgP n k (mk x (L * (x + 1)) g) i + 1) =
        0 := by
  obtain ⟨h1, h2, h3⟩ := view_cfgP hk _ (mk_lt x L k hx hsk g hg) i
  have hm : mk x (L * (x + 1)) g i.val = pk x i.val := by
    unfold mk
    simp only [hi, ↓reduceIte]
  rw [hm] at h1 h2 h3
  obtain ⟨p1, p2, p3, p4⟩ := fc_mk_peel x L k hx hsk g i.val hi
  have h0 : ¬ (pk x i.val = 0) := by omega
  simp only [h0, ↓reduceIte] at h1
  exact ⟨h1.trans p3, h2.trans p2, h3.trans p4⟩

/-- **`B(b)` on both ends of the last residual block**: `S_b` to `S_(b+1)`. -/
theorem fi_round {n k : ℕ} (hk : k < n) (R : ℕ → ℕ → ℕ → Option Bool) (x L b : ℕ) (hx : 2 ≤ x)
    (hb : 1 ≤ b) (hbr : L * (x + 1) + 2 * b + 1 ≤ k)
    (hB : R 0 b 1 = some true ∨ R 1 b 0 = some false) :
    ∃ o : Fin k → Bool, ringNext R (cfgP n k (finF x k L b))
      (Finset.univ.filter (fun j : Fin k => L * (x + 1) ≤ j.val ∧
        (j.val < L * (x + 1) + b ∨ k - b ≤ j.val))) o =
      cfgP n k (finF x k L (b + 1)) := by
  classical
  have F := fun w => fc_clamp (k - L * (x + 1)) b w hb (by omega)
  have hg : ∀ c, c < k - L * (x + 1) →
      DenseInLargeFreeze.clampNode (k - L * (x + 1)) b c < k - L * (x + 1) :=
    fun c hc => DenseInLargeCompress.clamp_lt _ b c hb (by omega) hc
  refine DenseInLargeCompress.round_of_moves R _ _ _ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rcases hj.2 with hj2 | hj2
    · obtain ⟨c1, c2, c3⟩ := res_counts hk x L hx (by omega) _ hg j hj.1 (b - 1) 0 b 1
        (by unfold DenseInLargeFreeze.clampNode; split_ifs <;> omega)
        (by rw [F]; unfold DenseInLargeFreeze.cntS; split_ifs <;> omega)
        (by rw [F]; unfold DenseInLargeFreeze.cntS; split_ifs <;> omega)
        (by rw [F]; unfold DenseInLargeFreeze.cntS; split_ifs <;> omega)
      have a1 : finF x k L (b + 1) j.val = finF x k L b j.val + 1 := by
        unfold finF mk DenseInLargeFreeze.clampNode; split_ifs <;> omega
      have ht : cfgP n k (finF x k L (b + 1)) j = cfgP n k (finF x k L b) j + 1 := by
        show ((finF x k L (b + 1) j.val : ℕ) : ZMod n) = ((finF x k L b j.val : ℕ) : ZMod n) + 1
        rw [a1, Nat.cast_add, Nat.cast_one]
      rw [ht]
      exact (DenseThree.move_opts R _ j 0 b 1 c1 c2 c3).2.1 hB
    · obtain ⟨c1, c2, c3⟩ := res_counts hk x L hx (by omega) _ hg j hj.1
        (k - L * (x + 1) - b) 1 b 0
        (by unfold DenseInLargeFreeze.clampNode; split_ifs <;> omega)
        (by rw [F]; unfold DenseInLargeFreeze.cntS; split_ifs <;> omega)
        (by rw [F]; unfold DenseInLargeFreeze.cntS; split_ifs <;> omega)
        (by rw [F]; unfold DenseInLargeFreeze.cntS; split_ifs <;> omega)
      have a1 : finF x k L b j.val = finF x k L (b + 1) j.val + 1 := by
        unfold finF mk DenseInLargeFreeze.clampNode; split_ifs <;> omega
      have ht : cfgP n k (finF x k L (b + 1)) j = cfgP n k (finF x k L b) j - 1 := by
        show ((finF x k L (b + 1) j.val : ℕ) : ZMod n) = ((finF x k L b j.val : ℕ) : ZMod n) - 1
        rw [a1, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      rw [ht]
      exact (DenseThree.move_opts R _ j 1 b 0 c1 c2 c3).2.2 hB.symm
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    show ((finF x k L (b + 1) j.val : ℕ) : ZMod n) = ((finF x k L b j.val : ℕ) : ZMod n)
    congr 1
    unfold finF mk DenseInLargeFreeze.clampNode; split_ifs <;> omega

/-- The full compression of the last residual block: `S_1` to `S_b`, `b ≤ q+1`. -/
theorem fin_compress {n k : ℕ} (hk : k < n) (R : ℕ → ℕ → ℕ → Option Bool) (x L q : ℕ)
    (hx : 2 ≤ x) (hq : q < x) (hqr : L * (x + 1) + 2 * q + 1 ≤ k)
    (hlow : ∀ b : ℕ, 1 ≤ b → b < x → (R 0 b 1 = some true ∨ R 1 b 0 = some false)) :
    ∀ b, 1 ≤ b → b ≤ q + 1 → Reach R (cfgP n k (finF x k L 1)) (cfgP n k (finF x k L b)) := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base =>
    intro _
    exact reach_refl R _ (inside_cfgP hk _ (finF_lt x k L 1 hx le_rfl (by omega)))
  | succ b hb ih =>
    intro hbq
    obtain ⟨o, ho⟩ := fi_round (n := n) hk R x L b hx hb (by omega) (hlow b hb (by omega))
    refine reach_trans (ih (by omega)) ?_
    rw [← ho]
    exact reach_step _ o (inside_cfgP hk _ (finF_lt x k L b hx hb (by omega)))
      (fun i => by rw [ho]; exact inside_cfgP hk _ (finF_lt x k L (b + 1) hx (by omega) (by omega)) i)

theorem lev_eq_fin {n k : ℕ} (x L : ℕ) :
    cfgP n k (levF x L 1) = cfgP n k (finF x k L 1) := by
  funext j
  show ((levF x L 1 j.val : ℕ) : ZMod n) = ((finF x k L 1 j.val : ℕ) : ZMod n)
  congr 1
  have := j.isLt
  unfold levF finF mk gl DenseInLargeFreeze.clampNode; split_ifs <;> omega

/-! ### Endings when the isolated `(x+1)`-tower stays -/

theorem peel_same (x k L b b' j : ℕ) (hj : j < L * (x + 1)) :
    finF x k L b j = finF x k L b' j := by
  unfold finF mk
  simp only [hj, ↓reduceIte]

/-- A freeze after a prefix that avoids node `k`. -/
theorem defeats_freeze {n k : ℕ} (R : ℕ → ℕ → ℕ → Option Bool) (p₀ F : Fin k → ZMod n)
    (hinj : Function.Injective p₀) (hr : Reach R p₀ F)
    (hstay : ∀ i, ∃ o, DenseSwap.rdest R F i o = F i) : Defeats n k R := by
  classical
  obtain ⟨l, hl, hin⟩ := hr
  obtain ⟨o, ho⟩ := DenseInLargeCompress.round_of_moves R F F Finset.univ (fun j _ => hstay j)
    (fun j hj => absurd (Finset.mem_univ j) hj)
  exact DenseThree.defeats_of_frozen R p₀ hinj l o (by rw [hl]; exact ho) (k : ZMod n) hin

/-- **Peeled towers inert**: `L ≥ 1` peeled towers, the last residual block of size
`r ∈ [x, 2x]` fully compressed; freeze or recurrent cycle. -/
theorem none_case {n k : ℕ} (hk : k < n) (R : ℕ → ℕ → ℕ → Option Bool)
    (hX : R 1 1 0 = some false) (hY : R 0 1 1 = some true) (x : ℕ) (hx : 2 ≤ x)
    (hlow : ∀ b : ℕ, 1 ≤ b → b < x → (R 0 b 1 = some true ∨ R 1 b 0 = some false))
    (hGx : R x 1 1 = some false ∨ R 1 1 x = some true) (hP : R 0 (x + 1) 0 = none)
    (L : ℕ) (hL : 1 ≤ L) (hr1 : L * (x + 1) + x ≤ k) (hr2 : k ≤ L * (x + 1) + 2 * x) :
    Defeats n k R := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hL1 : 1 * (x + 1) ≤ L * (x + 1) := Nat.mul_le_mul hL (le_refl _)
  obtain ⟨q, hq1, hq2⟩ : ∃ q, 2 * q + 1 ≤ k - L * (x + 1) ∧ k - L * (x + 1) ≤ 2 * q + 2 :=
    ⟨(k - L * (x + 1) - 1) / 2, by omega, by omega⟩
  have hqx : q < x := by omega
  -- the start and the prefix
  have hl0 : ∀ j, levF x 0 1 j = j := by
    intro j; unfold levF mk gl; simp only [Nat.zero_mul]; split_ifs <;> omega
  have hinj : Function.Injective (cfgP n k (levF x 0 1)) := by
    intro i j h
    change ((levF x 0 1 i.val : ℕ) : ZMod n) = ((levF x 0 1 j.val : ℕ) : ZMod n) at h
    rw [hl0, hl0] at h
    exact Fin.ext (DenseSwap.natCast_inj_of_lt (by omega) (by omega) h)
  have hreach : Reach R (cfgP n k (levF x 0 1)) (cfgP n k (finF x k L (q + 1))) := by
    refine reach_trans (levels hk R x hx hlow hGx L hr1) ?_
    rw [lev_eq_fin]
    exact fin_compress hk R x L q hx hqx (by omega) hlow (q + 1) (by omega) le_rfl
  -- views at the final configuration
  have hg : ∀ b, 1 ≤ b → b ≤ k - L * (x + 1) → ∀ c, c < k - L * (x + 1) →
      DenseInLargeFreeze.clampNode (k - L * (x + 1)) b c < k - L * (x + 1) :=
    fun b hb hbr c hc => DenseInLargeCompress.clamp_lt _ b c hb hbr hc
  have FP := fun w => fc_clampP (k - L * (x + 1)) q w hq1 hq2
  have hpeel : ∀ j : Fin k, j.val < L * (x + 1) →
      ∃ o, DenseSwap.rdest R (cfgP n k (finF x k L (q + 1))) j o =
        cfgP n k (finF x k L (q + 1)) j := by
    intro j hj
    obtain ⟨c1, c2, c3⟩ := view_peel hk x L hx (by omega) _ (hg (q + 1) (by omega) (by omega)) j hj
    exact (DenseThree.move_opts R _ j 0 (x + 1) 0 c1 c2 c3).1 (Or.inl hP)
  obtain ⟨z, hz⟩ : ∃ z : Fin k, z.val = L * (x + 1) := ⟨⟨L * (x + 1), by omega⟩, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Fin k, e.val = k - 1 := ⟨⟨k - 1, by omega⟩, rfl⟩
  have hFeq : ∀ i j : Fin k, finF x k L (q + 1) i.val = finF x k L (q + 1) j.val →
      cfgP n k (finF x k L (q + 1)) i = cfgP n k (finF x k L (q + 1)) j := by
    intro i j h
    show ((finF x k L (q + 1) i.val : ℕ) : ZMod n) = ((finF x k L (q + 1) j.val : ℕ) : ZMod n)
    rw [h]
  have hzF : ∀ b, 1 ≤ b → 2 * b ≤ k - L * (x + 1) + 1 →
      finF x k L b z.val = L * (x + 1) + (b - 1) := by
    intro b hb hbr; unfold finF mk DenseInLargeFreeze.clampNode; split_ifs <;> omega
  -- moving robots of a round: target one node to the left or right
  have hleft : ∀ (b b' : ℕ) (j : Fin k), finF x k L b j.val = finF x k L b' j.val + 1 →
      cfgP n k (finF x k L b') j = cfgP n k (finF x k L b) j - 1 := by
    intro b b' j h
    show ((finF x k L b' j.val : ℕ) : ZMod n) = ((finF x k L b j.val : ℕ) : ZMod n) - 1
    rw [h, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  have hright : ∀ (b b' : ℕ) (j : Fin k), finF x k L b' j.val = finF x k L b j.val + 1 →
      cfgP n k (finF x k L b') j = cfgP n k (finF x k L b) j + 1 := by
    intro b b' j h
    show ((finF x k L b' j.val : ℕ) : ZMod n) = ((finF x k L b j.val : ℕ) : ZMod n) + 1
    rw [h, Nat.cast_add, Nat.cast_one]
  have hsame : ∀ (b b' : ℕ) (j : Fin k), finF x k L b' j.val = finF x k L b j.val →
      cfgP n k (finF x k L b') j = cfgP n k (finF x k L b) j := by
    intro b b' j h
    show ((finF x k L b' j.val : ℕ) : ZMod n) = ((finF x k L b j.val : ℕ) : ZMod n)
    rw [h]
  have hpeel' : ∀ (b : ℕ) (j : Fin k), j.val < L * (x + 1) →
      ∃ o, DenseSwap.rdest R (cfgP n k (finF x k L (q + 1))) j o =
        cfgP n k (finF x k L b) j := by
    intro b j hj
    rw [hsame (q + 1) b j (peel_same x k L b (q + 1) j.val hj)]
    exact hpeel j hj
  -- the first round of a split cycle changes the positions (robot `z` moves)
  have hzmove : 1 ≤ q → cfgP n k (finF x k L q) ≠ cfgP n k (finF x k L (q + 1)) := by
    intro hq0 h
    have h' := congrFun h z
    change ((finF x k L q z.val : ℕ) : ZMod n) = ((finF x k L (q + 1) z.val : ℕ) : ZMod n) at h'
    rw [hzF q hq0 (by omega), hzF (q + 1) (by omega) (by omega)] at h'
    have := DenseSwap.natCast_inj_of_lt (by omega) (by omega) h'
    omega
  rcases Nat.lt_or_ge (k - L * (x + 1)) (2 * q + 2) with hodd | heven
  · -- odd residual: one isolated tower of `r = 2q+1` robots on node `s+q`
    have hq0 : 1 ≤ q := by omega
    have hres : ∀ j : Fin k, L * (x + 1) ≤ j.val →
        DenseSwap.cnt (cfgP n k (finF x k L (q + 1))) (cfgP n k (finF x k L (q + 1)) j - 1) = 0 ∧
        DenseSwap.cnt (cfgP n k (finF x k L (q + 1))) (cfgP n k (finF x k L (q + 1)) j) =
          k - L * (x + 1) ∧
        DenseSwap.cnt (cfgP n k (finF x k L (q + 1))) (cfgP n k (finF x k L (q + 1)) j + 1) = 0 :=
      fun j hj => res_counts hk x L hx (by omega) _ (hg (q + 1) (by omega) (by omega)) j hj q 0
        (k - L * (x + 1)) 0
        (by unfold DenseInLargeFreeze.clampNode; split_ifs <;> omega)
        (by rw [FP]; split_ifs <;> omega) (by rw [FP]; split_ifs <;> omega)
        (by rw [FP]; split_ifs <;> omega)
    by_cases hT : R 0 (k - L * (x + 1)) 0 = none
    · -- the tower stays: freeze
      refine defeats_freeze R _ _ hinj hreach (fun i => ?_)
      by_cases hi : i.val < L * (x + 1)
      · exact hpeel i hi
      · obtain ⟨c1, c2, c3⟩ := hres i (by omega)
        exact (DenseThree.move_opts R _ i 0 _ 0 c1 c2 c3).1 (Or.inl hT)
    -- the tower splits: `q` robots each way give `S_q`, and `B(q)` returns
    have hmv : R 0 (k - L * (x + 1)) 0 = some false ∨ R 0 (k - L * (x + 1)) 0 = some true := by
      rcases DenseThree.opt_cases (R 0 (k - L * (x + 1)) 0) with h | h | h
      · exact absurd h hT
      · exact Or.inl h
      · exact Or.inr h
    obtain ⟨l, hl, -⟩ := hreach
    obtain ⟨S1, hS1⟩ : ∃ S : Finset (Fin k), ∀ j, j ∈ S ↔ j.val ≠ L * (x + 1) + q :=
      ⟨Finset.univ.filter (fun j : Fin k => j.val ≠ L * (x + 1) + q), fun j => by simp⟩
    obtain ⟨o₁, ho₁⟩ : ∃ o, ringNext R (cfgP n k (finF x k L (q + 1))) S1 o =
        cfgP n k (finF x k L q) := by
      refine DenseInLargeCompress.round_of_moves R _ _ _ ?_ ?_
      · intro j hj
        rw [hS1] at hj
        by_cases hjs : j.val < L * (x + 1)
        · exact hpeel' q j hjs
        obtain ⟨c1, c2, c3⟩ := hres j (by omega)
        by_cases hlt : j.val < L * (x + 1) + q
        · rw [hleft (q + 1) q j
            (by unfold finF mk DenseInLargeFreeze.clampNode; split_ifs <;> omega)]
          exact (DenseThree.move_opts R _ j 0 _ 0 c1 c2 c3).2.2 hmv
        · rw [hright (q + 1) q j
            (by unfold finF mk DenseInLargeFreeze.clampNode; split_ifs <;> omega)]
          exact (DenseThree.move_opts R _ j 0 _ 0 c1 c2 c3).2.1 hmv.symm
      · intro j hj
        rw [hS1] at hj
        exact hsame (q + 1) q j
          (by unfold finF mk DenseInLargeFreeze.clampNode; split_ifs <;> omega)
    obtain ⟨o₂, ho₂⟩ := fi_round (n := n) hk R x L q hx hq0 (by omega) (hlow q hq0 hqx)
    refine DenseInLargeCompress.defeats_of_relabel_cycle R _ _ hinj l hl S1 ?_ (S1, o₁)
      [(Finset.univ.filter (fun j : Fin k => L * (x + 1) ≤ j.val ∧
        (j.val < L * (x + 1) + q ∨ k - q ≤ j.val)), o₂)] (Equiv.refl _) ?_ ?_ ?_
    · intro r₀
      by_cases h : r₀.val = L * (x + 1) + q
      · refine ⟨Equiv.swap r₀ z, DenseInLargeCompress.comp_swap _ r₀ z (hFeq r₀ z ?_), ?_⟩
        · unfold finF mk DenseInLargeFreeze.clampNode; split_ifs <;> omega
        · rw [Equiv.swap_apply_left, hS1]; omega
      · exact ⟨Equiv.refl _, fun _ => rfl, by rw [hS1]; exact h⟩
    · show ringNext R (ringNext R _ S1 o₁) _ o₂ = _
      rw [ho₁, ho₂]
      rfl
    · intro r₀ hr₀
      exact ⟨(S1, o₁), List.mem_cons_self .., hr₀⟩
    · show ringNext R _ S1 o₁ ≠ _
      rw [ho₁]
      exact hzmove hq0
  · -- even residual: two adjacent `(q+1)`-towers on nodes `s+q`, `s+q+1`
    have hresL : ∀ j : Fin k, L * (x + 1) ≤ j.val → j.val ≤ L * (x + 1) + q →
        DenseSwap.cnt (cfgP n k (finF x k L (q + 1))) (cfgP n k (finF x k L (q + 1)) j - 1) = 0 ∧
        DenseSwap.cnt (cfgP n k (finF x k L (q + 1))) (cfgP n k (finF x k L (q + 1)) j) = q + 1 ∧
        DenseSwap.cnt (cfgP n k (finF x k L (q + 1))) (cfgP n k (finF x k L (q + 1)) j + 1) =
          q + 1 :=
      fun j hj hj' => res_counts hk x L hx (by omega) _ (hg (q + 1) (by omega) (by omega)) j hj q 0 (q + 1)
        (q + 1) (by unfold DenseInLargeFreeze.clampNode; split_ifs <;> omega)
        (by rw [FP]; split_ifs <;> omega) (by rw [FP]; split_ifs <;> omega)
        (by rw [FP]; split_ifs <;> omega)
    have hresR : ∀ j : Fin k, L * (x + 1) + q + 1 ≤ j.val →
        DenseSwap.cnt (cfgP n k (finF x k L (q + 1))) (cfgP n k (finF x k L (q + 1)) j - 1) =
          q + 1 ∧
        DenseSwap.cnt (cfgP n k (finF x k L (q + 1))) (cfgP n k (finF x k L (q + 1)) j) = q + 1 ∧
        DenseSwap.cnt (cfgP n k (finF x k L (q + 1))) (cfgP n k (finF x k L (q + 1)) j + 1) = 0 :=
      fun j hj => res_counts hk x L hx (by omega) _ (hg (q + 1) (by omega) (by omega)) j (by omega) (q + 1)
        (q + 1) (q + 1) 0 (by unfold DenseInLargeFreeze.clampNode; split_ifs <;> omega)
        (by rw [FP]; split_ifs <;> omega) (by rw [FP]; split_ifs <;> omega)
        (by rw [FP]; split_ifs <;> omega)
    by_cases hstay : R 0 (q + 1) (q + 1) = none ∨ R (q + 1) (q + 1) 0 = none
    · -- both towers stay: freeze
      refine defeats_freeze R _ _ hinj hreach (fun i => ?_)
      by_cases hi : i.val < L * (x + 1)
      · exact hpeel i hi
      by_cases hi' : i.val ≤ L * (x + 1) + q
      · obtain ⟨c1, c2, c3⟩ := hresL i (by omega) hi'
        exact (DenseThree.move_opts R _ i 0 (q + 1) (q + 1) c1 c2 c3).1 hstay
      · obtain ⟨c1, c2, c3⟩ := hresR i (by omega)
        exact (DenseThree.move_opts R _ i (q + 1) (q + 1) 0 c1 c2 c3).1 hstay.symm
    push Not at hstay
    obtain ⟨hs1, hs2⟩ := hstay
    obtain ⟨l, hl, -⟩ := hreach
    by_cases hout : R 0 (q + 1) (q + 1) = some false ∨ R (q + 1) (q + 1) 0 = some true
    · -- an outward move: `q` robots of each tower step out, `S_q`, and `B(q)` returns
      have hq0 : 1 ≤ q := by
        rcases Nat.eq_zero_or_pos q with h | h
        · subst h
          simp only [Nat.zero_add] at hout
          rcases hout with h' | h'
          · rw [hY] at h'; exact absurd h' (by decide)
          · rw [hX] at h'; exact absurd h' (by decide)
        · exact h
      obtain ⟨S1, hS1⟩ : ∃ S : Finset (Fin k), ∀ j, j ∈ S ↔
          (j.val ≠ L * (x + 1) + q ∧ j.val ≠ L * (x + 1) + q + 1) :=
        ⟨Finset.univ.filter (fun j : Fin k =>
          j.val ≠ L * (x + 1) + q ∧ j.val ≠ L * (x + 1) + q + 1), fun j => by simp⟩
      obtain ⟨o₁, ho₁⟩ : ∃ o, ringNext R (cfgP n k (finF x k L (q + 1))) S1 o =
          cfgP n k (finF x k L q) := by
        refine DenseInLargeCompress.round_of_moves R _ _ _ ?_ ?_
        · intro j hj
          rw [hS1] at hj
          by_cases hjs : j.val < L * (x + 1)
          · exact hpeel' q j hjs
          by_cases hlt : j.val < L * (x + 1) + q
          · obtain ⟨c1, c2, c3⟩ := hresL j (by omega) (by omega)
            rw [hleft (q + 1) q j
              (by unfold finF mk DenseInLargeFreeze.clampNode; split_ifs <;> omega)]
            exact (DenseThree.move_opts R _ j 0 (q + 1) (q + 1) c1 c2 c3).2.2 hout
          · obtain ⟨c1, c2, c3⟩ := hresR j (by omega)
            rw [hright (q + 1) q j
              (by unfold finF mk DenseInLargeFreeze.clampNode; split_ifs <;> omega)]
            exact (DenseThree.move_opts R _ j (q + 1) (q + 1) 0 c1 c2 c3).2.1 hout.symm
        · intro j hj
          rw [hS1] at hj
          exact hsame (q + 1) q j
            (by unfold finF mk DenseInLargeFreeze.clampNode; split_ifs <;> omega)
      obtain ⟨o₂, ho₂⟩ := fi_round (n := n) hk R x L q hx hq0 (by omega) (hlow q hq0 hqx)
      refine DenseInLargeCompress.defeats_of_relabel_cycle R _ _ hinj l hl S1 ?_ (S1, o₁)
        [(Finset.univ.filter (fun j : Fin k => L * (x + 1) ≤ j.val ∧
          (j.val < L * (x + 1) + q ∨ k - q ≤ j.val)), o₂)] (Equiv.refl _) ?_ ?_ ?_
      · intro r₀
        by_cases h1 : r₀.val = L * (x + 1) + q
        · refine ⟨Equiv.swap r₀ z, DenseInLargeCompress.comp_swap _ r₀ z (hFeq r₀ z ?_), ?_⟩
          · unfold finF mk DenseInLargeFreeze.clampNode; split_ifs <;> omega
          · rw [Equiv.swap_apply_left, hS1]; omega
        by_cases h2 : r₀.val = L * (x + 1) + q + 1
        · refine ⟨Equiv.swap r₀ e, DenseInLargeCompress.comp_swap _ r₀ e (hFeq r₀ e ?_), ?_⟩
          · unfold finF mk DenseInLargeFreeze.clampNode; split_ifs <;> omega
          · rw [Equiv.swap_apply_left, hS1]; omega
        · exact ⟨Equiv.refl _, fun _ => rfl, by rw [hS1]; exact ⟨h1, h2⟩⟩
      · show ringNext R (ringNext R _ S1 o₁) _ o₂ = _
        rw [ho₁, ho₂]
        rfl
      · intro r₀ hr₀
        exact ⟨(S1, o₁), List.mem_cons_self .., hr₀⟩
      · show ringNext R _ S1 o₁ ≠ _
        rw [ho₁]
        exact hzmove hq0
    · -- only inward moves: one robot of each tower exchange their nodes
      push Not at hout
      obtain ⟨ho1, ho2⟩ := hout
      have hin1 : R 0 (q + 1) (q + 1) = some true := by
        rcases DenseThree.opt_cases (R 0 (q + 1) (q + 1)) with h | h | h
        · exact absurd h hs1
        · exact absurd h ho1
        · exact h
      have hin2 : R (q + 1) (q + 1) 0 = some false := by
        rcases DenseThree.opt_cases (R (q + 1) (q + 1) 0) with h | h | h
        · exact absurd h hs2
        · exact h
        · exact absurd h ho2
      have hFz : finF x k L (q + 1) z.val = L * (x + 1) + q := by
        unfold finF mk DenseInLargeFreeze.clampNode; split_ifs <;> omega
      have hFe : finF x k L (q + 1) e.val = L * (x + 1) + q + 1 := by
        unfold finF mk DenseInLargeFreeze.clampNode; split_ifs <;> omega
      have hPze : cfgP n k (finF x k L (q + 1)) e = cfgP n k (finF x k L (q + 1)) z + 1 := by
        show ((finF x k L (q + 1) e.val : ℕ) : ZMod n) =
          ((finF x k L (q + 1) z.val : ℕ) : ZMod n) + 1
        rw [hFe, hFz, Nat.cast_add, Nat.cast_one]
      have hPez : cfgP n k (finF x k L (q + 1)) z = cfgP n k (finF x k L (q + 1)) e - 1 := by
        rw [hPze]; ring
      obtain ⟨S1, hS1⟩ : ∃ S : Finset (Fin k), ∀ j, j ∈ S ↔
          (j.val < L * (x + 1) ∨ j = z ∨ j = e) :=
        ⟨Finset.univ.filter (fun j : Fin k => j.val < L * (x + 1) ∨ j = z ∨ j = e),
          fun j => by simp⟩
      obtain ⟨o, ho⟩ := DenseInLargeCompress.round_of_moves R (cfgP n k (finF x k L (q + 1)))
        (fun j => cfgP n k (finF x k L (q + 1)) (Equiv.swap z e j)) S1
        (by
          intro j hj
          rw [hS1] at hj
          rcases hj with hj | hj | hj
          · have h1 : j ≠ z := fun h => by rw [h] at hj; omega
            have h2 : j ≠ e := fun h => by rw [h] at hj; omega
            rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
            exact hpeel j hj
          · rw [hj, Equiv.swap_apply_left, hPze]
            obtain ⟨c1, c2, c3⟩ := hresL z (by omega) (by omega)
            exact (DenseThree.move_opts R _ z 0 (q + 1) (q + 1) c1 c2 c3).2.1 (Or.inl hin1)
          · rw [hj, Equiv.swap_apply_right, hPez]
            obtain ⟨c1, c2, c3⟩ := hresR e (by omega)
            exact (DenseThree.move_opts R _ e (q + 1) (q + 1) 0 c1 c2 c3).2.2 (Or.inl hin2))
        (by
          intro j hj
          rw [hS1] at hj
          push Not at hj
          rw [Equiv.swap_apply_of_ne_of_ne hj.2.1 hj.2.2])
      refine DenseInLargeCompress.defeats_of_relabel_cycle R _ _ hinj l hl S1 ?_ (S1, o) []
        (Equiv.swap z e) ho ?_ ?_
      · intro r₀
        by_cases h0 : r₀.val < L * (x + 1)
        · exact ⟨Equiv.refl _, fun _ => rfl, by rw [hS1]; exact Or.inl h0⟩
        by_cases h1 : r₀.val ≤ L * (x + 1) + q
        · refine ⟨Equiv.swap r₀ z, DenseInLargeCompress.comp_swap _ r₀ z (hFeq r₀ z ?_), ?_⟩
          · unfold finF mk DenseInLargeFreeze.clampNode; split_ifs <;> omega
          · rw [Equiv.swap_apply_left, hS1]; exact Or.inr (Or.inl rfl)
        · refine ⟨Equiv.swap r₀ e, DenseInLargeCompress.comp_swap _ r₀ e (hFeq r₀ e ?_), ?_⟩
          · have := r₀.isLt
            unfold finF mk DenseInLargeFreeze.clampNode; split_ifs <;> omega
          · rw [Equiv.swap_apply_left, hS1]; exact Or.inr (Or.inr rfl)
      · intro r₀ hr₀
        exact ⟨(S1, o), List.mem_cons_self .., hr₀⟩
      · show ringNext R _ S1 o ≠ _
        rw [ho]
        intro h
        have h' := congrFun h z
        simp only [Equiv.swap_apply_left] at h'
        rw [hPze] at h'
        have h1 : (1 : ZMod n) = 0 := by linear_combination h'
        have : Fact (1 < n) := ⟨by omega⟩
        exact one_ne_zero h1

/-! ### The isolated `(x+1)`-tower moves: peel and split back -/

/-- `S_x` after both inner border singletons joined the end towers. -/
def qn (x k j : ℕ) : ℕ := if j ≤ x then x - 1 else if k - x - 1 ≤ j then k - x else j

theorem fc_qn (x k w : ℕ) (hx : 2 ≤ x) (hk2 : 2 * x + 2 ≤ k) :
    fc k (qn x k) w = if w = x - 1 then x + 1 else if w = k - x then x + 1
      else if x + 1 ≤ w ∧ w + x + 2 ≤ k then 1 else 0 := by
  unfold fc
  split_ifs with h1 h2 h3
  · have e : (Finset.range k).filter (fun j => qn x k j = w) = Finset.range (x + 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; unfold qn; split_ifs <;> omega
    rw [e, Finset.card_range]
  · have e : (Finset.range k).filter (fun j => qn x k j = w) = Finset.Ico (k - x - 1) k := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; unfold qn
      split_ifs <;> omega
    rw [e, Nat.card_Ico]; omega
  · rw [Finset.card_eq_one]
    refine ⟨w, ?_⟩
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; unfold qn
    split_ifs <;> omega
  · rw [Finset.card_eq_zero]
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
    unfold qn; split_ifs <;> omega

/-- **`R(0,x+1,0)` moves**: at `S_x` both inner border singletons join the end towers (`G(x)`),
and from the symmetric view `(0,x+1,0)` they step back; every robot is activated in the first
round. -/
theorem some_case {n k : ℕ} (hk : k < n) (R : ℕ → ℕ → ℕ → Option Bool) (hM : R 1 1 1 = none)
    (x : ℕ) (hx : 2 ≤ x) (hk2 : 2 * x + 2 ≤ k)
    (hlow : ∀ b : ℕ, 1 ≤ b → b < x → (R 0 b 1 = some true ∨ R 1 b 0 = some false))
    (hL : R 0 x 1 = none) (hR : R 1 x 0 = none)
    (hGx : R x 1 1 = some false ∨ R 1 1 x = some true)
    (hPm : R 0 (x + 1) 0 = some true ∨ R 0 (x + 1) 0 = some false) : Defeats n k R := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hxk : 2 * x + 1 ≤ k := by omega
  obtain ⟨l, hl, -⟩ :=
    DenseInLargeFreeze.compress_to (n := n) (k := k) hk R x (by omega) hxk hlow
  have hinj : Function.Injective (DenseInLargeFreeze.sPos n k 1) := by
    intro i j h
    rw [DenseInLargeFreeze.sPos_one] at h
    exact Fin.ext (DenseSwap.natCast_inj_of_lt (by omega) (by omega) h)
  have hqlt : ∀ j, j < k → qn x k j < k := by intro j hj; unfold qn; split_ifs <;> omega
  have F := fun w => fc_qn x k w hx hk2
  -- round 1: `S_x` to `Q`, every robot activated
  obtain ⟨o₁, ho₁⟩ : ∃ o, ringNext R (DenseInLargeFreeze.sPos n k x) Finset.univ o =
      cfgP n k (qn x k) := by
    refine DenseInLargeCompress.round_of_moves R _ _ _ ?_
      (fun j hj => absurd (Finset.mem_univ j) hj)
    intro j _
    obtain ⟨h1, h2, h3⟩ := DenseInLargeFreeze.view_sPos hk x (by omega) hxk j
    have hsame : qn x k j.val = DenseInLargeFreeze.clampNode k x j.val →
        cfgP n k (qn x k) j = DenseInLargeFreeze.sPos n k x j := by
      intro h
      show ((qn x k j.val : ℕ) : ZMod n) = ((DenseInLargeFreeze.clampNode k x j.val : ℕ) : ZMod n)
      rw [h]
    by_cases ha : j.val < x
    · obtain ⟨c1, c2, c3⟩ := DenseInLargeOutward.view_left hk x (by omega) hxk j ha
      rw [hsame (by unfold qn DenseInLargeFreeze.clampNode; split_ifs <;> omega)]
      exact (DenseThree.move_opts R _ j 0 x 1 c1 c2 c3).1 (Or.inl hL)
    by_cases hb : j.val = x
    · have hcl : DenseInLargeFreeze.clampNode k x j.val = x := by
        unfold DenseInLargeFreeze.clampNode; split_ifs <;> omega
      rw [hcl] at h1 h2 h3
      have c1 : DenseSwap.cnt (DenseInLargeFreeze.sPos n k x)
          (DenseInLargeFreeze.sPos n k x j - 1) = x :=
        h1.trans (by unfold DenseInLargeFreeze.cntS; split_ifs <;> omega)
      have c2 : DenseSwap.cnt (DenseInLargeFreeze.sPos n k x)
          (DenseInLargeFreeze.sPos n k x j) = 1 :=
        h2.trans (by unfold DenseInLargeFreeze.cntS; split_ifs <;> omega)
      have c3 : DenseSwap.cnt (DenseInLargeFreeze.sPos n k x)
          (DenseInLargeFreeze.sPos n k x j + 1) = 1 :=
        h3.trans (by unfold DenseInLargeFreeze.cntS; split_ifs <;> omega)
      have e : cfgP n k (qn x k) j = DenseInLargeFreeze.sPos n k x j - 1 := by
        have a1 : DenseInLargeFreeze.clampNode k x j.val = qn x k j.val + 1 := by
          unfold qn DenseInLargeFreeze.clampNode; split_ifs <;> omega
        show ((qn x k j.val : ℕ) : ZMod n) =
          ((DenseInLargeFreeze.clampNode k x j.val : ℕ) : ZMod n) - 1
        rw [a1, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      rw [e]
      exact (DenseThree.move_opts R _ j x 1 1 c1 c2 c3).2.2 hGx
    by_cases hc : j.val < k - x - 1
    · obtain ⟨c1, c2, c3⟩ := DenseInLargeOutward.view_mid hk x (by omega) hxk j (by omega)
        (by omega)
      rw [hsame (by unfold qn DenseInLargeFreeze.clampNode; split_ifs <;> omega)]
      exact (DenseThree.move_opts R _ j 1 1 1 c1 c2 c3).1 (Or.inl hM)
    by_cases hd : j.val = k - x - 1
    · have hcl : DenseInLargeFreeze.clampNode k x j.val = k - x - 1 := by
        unfold DenseInLargeFreeze.clampNode; split_ifs <;> omega
      rw [hcl] at h1 h2 h3
      have c1 : DenseSwap.cnt (DenseInLargeFreeze.sPos n k x)
          (DenseInLargeFreeze.sPos n k x j - 1) = 1 :=
        h1.trans (by unfold DenseInLargeFreeze.cntS; split_ifs <;> omega)
      have c2 : DenseSwap.cnt (DenseInLargeFreeze.sPos n k x)
          (DenseInLargeFreeze.sPos n k x j) = 1 :=
        h2.trans (by unfold DenseInLargeFreeze.cntS; split_ifs <;> omega)
      have c3 : DenseSwap.cnt (DenseInLargeFreeze.sPos n k x)
          (DenseInLargeFreeze.sPos n k x j + 1) = x :=
        h3.trans (by unfold DenseInLargeFreeze.cntS; split_ifs <;> omega)
      have e : cfgP n k (qn x k) j = DenseInLargeFreeze.sPos n k x j + 1 := by
        have a1 : qn x k j.val = DenseInLargeFreeze.clampNode k x j.val + 1 := by
          unfold qn DenseInLargeFreeze.clampNode; split_ifs <;> omega
        show ((qn x k j.val : ℕ) : ZMod n) =
          ((DenseInLargeFreeze.clampNode k x j.val : ℕ) : ZMod n) + 1
        rw [a1, Nat.cast_add, Nat.cast_one]
      rw [e]
      exact (DenseThree.move_opts R _ j 1 1 x c1 c2 c3).2.1 hGx.symm
    · obtain ⟨c1, c2, c3⟩ := DenseInLargeOutward.view_right hk x (by omega) hxk j (by omega)
      rw [hsame (by unfold qn DenseInLargeFreeze.clampNode; split_ifs <;> omega)]
      exact (DenseThree.move_opts R _ j 1 x 0 c1 c2 c3).1 (Or.inl hR)
  -- round 2: the two robots step back from `(0, x+1, 0)`
  obtain ⟨rx, hrx⟩ : ∃ r : Fin k, r.val = x := ⟨⟨x, by omega⟩, rfl⟩
  obtain ⟨ry, hry⟩ : ∃ r : Fin k, r.val = k - x - 1 := ⟨⟨k - x - 1, by omega⟩, rfl⟩
  obtain ⟨o₂, ho₂⟩ : ∃ o, ringNext R (cfgP n k (qn x k)) {rx, ry} o =
      DenseInLargeFreeze.sPos n k x := by
    refine DenseInLargeCompress.round_of_moves R _ _ _ ?_ ?_
    · intro j hj
      obtain ⟨h1, h2, h3⟩ := view_cfgP hk (qn x k) hqlt j
      rcases Finset.mem_insert.mp hj with hj | hj
      · have hjv : j.val = x := by rw [hj]; exact hrx
        have hq : qn x k j.val = x - 1 := by unfold qn; split_ifs <;> omega
        rw [hq] at h1 h2 h3
        have c1 : DenseSwap.cnt (cfgP n k (qn x k)) (cfgP n k (qn x k) j - 1) = 0 :=
          h1.trans (by rw [F]; split_ifs <;> omega)
        have c2 : DenseSwap.cnt (cfgP n k (qn x k)) (cfgP n k (qn x k) j) = x + 1 :=
          h2.trans (by rw [F]; split_ifs <;> omega)
        have c3 : DenseSwap.cnt (cfgP n k (qn x k)) (cfgP n k (qn x k) j + 1) = 0 :=
          h3.trans (by rw [F]; split_ifs <;> omega)
        have e : DenseInLargeFreeze.sPos n k x j = cfgP n k (qn x k) j + 1 := by
          have a1 : DenseInLargeFreeze.clampNode k x j.val = qn x k j.val + 1 := by
            unfold qn DenseInLargeFreeze.clampNode; split_ifs <;> omega
          show ((DenseInLargeFreeze.clampNode k x j.val : ℕ) : ZMod n) =
            ((qn x k j.val : ℕ) : ZMod n) + 1
          rw [a1, Nat.cast_add, Nat.cast_one]
        rw [e]
        exact (DenseThree.move_opts R _ j 0 (x + 1) 0 c1 c2 c3).2.1 hPm
      · rw [Finset.mem_singleton] at hj
        have hjv : j.val = k - x - 1 := by rw [hj]; exact hry
        have hq : qn x k j.val = k - x := by unfold qn; split_ifs <;> omega
        rw [hq] at h1 h2 h3
        have c1 : DenseSwap.cnt (cfgP n k (qn x k)) (cfgP n k (qn x k) j - 1) = 0 :=
          h1.trans (by rw [F]; split_ifs <;> omega)
        have c2 : DenseSwap.cnt (cfgP n k (qn x k)) (cfgP n k (qn x k) j) = x + 1 :=
          h2.trans (by rw [F]; split_ifs <;> omega)
        have c3 : DenseSwap.cnt (cfgP n k (qn x k)) (cfgP n k (qn x k) j + 1) = 0 :=
          h3.trans (by rw [F]; split_ifs <;> omega)
        have e : DenseInLargeFreeze.sPos n k x j = cfgP n k (qn x k) j - 1 := by
          have a1 : qn x k j.val = DenseInLargeFreeze.clampNode k x j.val + 1 := by
            unfold qn DenseInLargeFreeze.clampNode; split_ifs <;> omega
          show ((DenseInLargeFreeze.clampNode k x j.val : ℕ) : ZMod n) =
            ((qn x k j.val : ℕ) : ZMod n) - 1
          rw [a1, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        rw [e]
        exact (DenseThree.move_opts R _ j 0 (x + 1) 0 c1 c2 c3).2.2 hPm.symm
    · intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have h1 : j.val ≠ x := fun h => hj.1 (Fin.ext (by omega))
      have h2 : j.val ≠ k - x - 1 := fun h => hj.2 (Fin.ext (by omega))
      show ((DenseInLargeFreeze.clampNode k x j.val : ℕ) : ZMod n) = ((qn x k j.val : ℕ) : ZMod n)
      congr 1
      unfold qn DenseInLargeFreeze.clampNode; split_ifs <;> omega
  refine DenseInLargeCompress.defeats_of_relabel_cycle R (DenseInLargeFreeze.sPos n k 1)
    (DenseInLargeFreeze.sPos n k x) hinj l hl Finset.univ
    (fun _ => ⟨Equiv.refl _, fun _ => rfl, Finset.mem_univ _⟩)
    (Finset.univ, o₁) [({rx, ry}, o₂)] (Equiv.refl _) ?_ ?_ ?_
  · show ringNext R (ringNext R (DenseInLargeFreeze.sPos n k x) Finset.univ o₁) {rx, ry} o₂ = _
    rw [ho₁, ho₂]
    rfl
  · intro r _
    exact ⟨(Finset.univ, o₁), List.mem_cons_self .., Finset.mem_univ r⟩
  · show ringNext R (DenseInLargeFreeze.sPos n k x) Finset.univ o₁ ≠ _
    rw [ho₁]
    intro h
    have h' := congrFun h rx
    change ((qn x k rx.val : ℕ) : ZMod n) =
      ((DenseInLargeFreeze.clampNode k x rx.val : ℕ) : ZMod n) at h'
    have a1 : qn x k rx.val = x - 1 := by unfold qn; split_ifs <;> omega
    have a2 : DenseInLargeFreeze.clampNode k x rx.val = x := by
      unfold DenseInLargeFreeze.clampNode; split_ifs <;> omega
    rw [a1, a2] at h'
    have := DenseSwap.natCast_inj_of_lt (by omega) (by omega) h'
    omega

/-- **First missing inward move at x, no outward move, k ≥ 2x+2, G(x): repeated peeling towards the towers**: the scheduler defeats the rule. -/
theorem peelTowards (n k : ℕ) (hk : k < n) (hd : n < 2 * k) (h5 : 5 ≤ k)
    (R : ℕ → ℕ → ℕ → Option Bool) (hX : R 1 1 0 = some false) (hY : R 0 1 1 = some true)
    (hM : R 1 1 1 = none)
    (x : ℕ) (hx2 : 2 ≤ x) (hxk : 2 * x + 1 ≤ k)
    (hlow : ∀ b : ℕ, 1 ≤ b → b < x → (R 0 b 1 = some true ∨ R 1 b 0 = some false))
    (hBx : ¬ (R 0 x 1 = some true ∨ R 1 x 0 = some false))
    (hAx : ¬ (R 0 x 1 = some false ∨ R 1 x 0 = some true)) (hk2 : 2 * x + 2 ≤ k)
    (hGx : (R x 1 1 = some false ∨ R 1 1 x = some true)) :
    Defeats n k R := by
  classical
  -- `n < 2k`, `5 ≤ k` are not needed beyond `2x+2 ≤ k`
  have _unused := And.intro hd (And.intro h5 hxk)
  have hL : R 0 x 1 = none :=
    DenseInLargeFreeze.opt_none _ (fun h => hBx (Or.inl h)) (fun h => hAx (Or.inl h))
  have hR : R 1 x 0 = none :=
    DenseInLargeFreeze.opt_none _ (fun h => hAx (Or.inr h)) (fun h => hBx (Or.inr h))
  by_cases hP : R 0 (x + 1) 0 = none
  · obtain ⟨L, hL1, hL2⟩ : ∃ L, L * (x + 1) ≤ k - x ∧ k - x < L * (x + 1) + (x + 1) :=
      ⟨(k - x) / (x + 1), (base_le x (k - x)).1, (base_le x (k - x)).2⟩
    have hLpos : 1 ≤ L := by
      rcases Nat.eq_zero_or_pos L with h | h
      · rw [h, Nat.zero_mul] at hL2
        omega
      · exact h
    exact none_case hk R hX hY x hx2 hlow hGx hP L hLpos (by omega) (by omega)
  · have hPm : R 0 (x + 1) 0 = some true ∨ R 0 (x + 1) 0 = some false := by
      rcases DenseThree.opt_cases (R 0 (x + 1) 0) with h | h | h
      · exact absurd h hP
      · exact Or.inr h
      · exact Or.inl h
    exact some_case hk R hM x hx2 hk2 hlow hL hR hGx hPm

end MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseInLargePeelTowards
