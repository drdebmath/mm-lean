module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpOcc
public import MobilityMatters.Survey.ObliviousExploration.Shared.B1pPjInj
public import MobilityMatters.Survey.ObliviousExploration.Shared.TakewhileGetCommon
public import MobilityMatters.Survey.ObliviousExploration.Shared.B1sDminPos
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Aperiodic

@[expose] public section

/-!
# Set-Up type B1, blocks of size at least 3: no two players face the same gap

Subtask of hub task 2403 (FlocchiniTeams/SetUpSafeB1.lean, `playersB1_safe`); hub task 2543.
[Flocchini2013Ring] Algorithmica 65(3) 2013 §3.2 pp.8-12 (Set-Up type B1, p.9).

Branch 3 of `playersB1` (not one leader, blocks of size `b ≠ 2`): the players are the border
robots of `C` (mirror neither themselves nor an index neighbour) with least mirror distance.
Suppose robots `j` (last of block `A`, at `p`) and `j + 1` (first of block `B`, at `p + 2`) are
both players.

* Not one leader gives two robots with equal views (`b1s_exists_max`, `b1s_two_leaders`); a
  rotation is excluded by `rotation_eq_zero`, so the configuration has a reflection
  `x ↦ a - x` (`b1s_refl`), which is the computed `axis` (`b1s_axis`, `reflection_unique`), and
  the robot `mirror i` sits on `a - pj i` (`b1s_mirror`).
* The mirror distance of robot `i` is `‖a - 2 pj i‖` (`b1sNrm`); equal distances of `j` and
  `j + 1` give `a - 2p = 2` (then `mirror j = j + 1`, excluded from `C`) or `n = 2m` with
  `a = 2q + m`, `q = p + 1` (`b1s_nrm_eq`, `b1s_two_mul`; `n ∤ 4` as `n ≥ 18`).
* In the second case the interdistance is `1`, the run of `B` from `q + 1` has `e = r + 1` robots
  and so has the run of `A` back from `q - 1` (both blocks have size `bsize 0 = e`, `e ≥ 3`).
  Either `e = m - 1` (each half ring between `q` and `q + m` is full), or `e ≤ m - 5`: then the last
  robot of `B` and the first robot of `A` have mirror distance `< m - 2 = dm`, so they are not in
  `C`, which forces their mirrors to be their outer index neighbours and the gaps
  `(q + e, q + m - e)`, `(q - m + e, q - e)` to be empty. In both cases the half rings
  `q + (0, m)` and `q - (0, m)` carry the same pattern, so the configuration is invariant under the
  rotation by `m`, which `rotation_eq_zero` excludes (`0 < m < n`).

The brute force over every symmetric tower-free configuration with `17 ≤ k < n ≤ 34`,
`gcd(n, k) = 1`, found no counterexample (lane-3 scratch, not a proof).

| Item | Lean | Status | `#print axioms` |
|---|---|---|---|
| no facing players in branch 3 of playersB1 | `playersB1_sym_no_facing` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-! Old names of the shared helpers of `Rows/Shared/Helpers18.lean`, for files outside the scope of hub task 4638. -/

/-- Old name of `lexLe_refl`. -/
alias b1s_lexLe_refl := lexLe_refl
/-- Old name of `fb_lexLe_total`. -/
alias b1s_lexLe_total := fb_lexLe_total
/-- Old name of `fb_lexLe_antisymm`. -/
alias b1s_lexLe_antisymm := fb_lexLe_antisymm
/-- Old name of `eq_of_cast_eq`. -/
alias b1s_natCast_inj := eq_of_cast_eq
/-- Old name of `cast_fw`. -/
alias b1s_fw_cast := cast_fw
/-- Old name of `cast_bw`. -/
alias b1s_bw_cast := cast_bw
/-- Old name of `exc_pj_congr`. -/
alias b1s_pj_congr := exc_pj_congr
/-- Old name of `exc_link_congr`. -/
alias b1s_link_congr := exc_link_congr

/-- Transitivity of the boolean lexicographic order `lexLe` on lists of naturals: if
`lexLe l m` and `lexLe m p` both hold, then `lexLe l p` holds. -/
theorem b1s_lexLe_trans : ∀ l m p : List ℕ, lexLe l m = true → lexLe m p = true →
    lexLe l p = true := lexLe_trans_common

/-- A list has an element of maximal `lexLe`-image. -/
theorem b1s_exists_max (f : ℕ → List ℕ) : ∀ l : List ℕ, l ≠ [] →
    ∃ x ∈ l, ∀ y ∈ l, lexLe (f y) (f x) = true
  | [], h => absurd rfl h
  | a :: l, _ => by
    by_cases hl : l = []
    · subst hl
      exact ⟨a, by simp, fun y hy => by simp at hy; subst hy; exact lexLe_refl _⟩
    obtain ⟨x, hx, hmax⟩ := b1s_exists_max f l hl
    cases h : lexLe (f a) (f x) with
    | true =>
      refine ⟨x, List.mem_cons_of_mem _ hx, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h
      · exact hmax y hy
    | false =>
      have h' := fb_lexLe_total _ _ h
      refine ⟨a, by simp, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact lexLe_refl _
      · exact b1s_lexLe_trans _ _ _ (hmax y hy) h'

/-- Not exactly one leader: two different robots have the same view. -/
theorem b1s_two_leaders (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g)
    (hL : ((robots n g).filter (leader n g)).length ≠ 1) :
    ∃ i₁ i₂, i₁ < kk n g ∧ i₂ < kk n g ∧ i₁ ≠ i₂ ∧ rview n g i₁ = rview n g i₂ := by
  obtain ⟨x, hx, hmax⟩ := b1s_exists_max (rview n g) (robots n g) (by
    unfold robots
    intro h
    have := congrArg List.length h
    simp at this
    omega)
  have hxK : x < kk n g := by simpa [robots] using hx
  have hlx : leader n g x = true := List.all_eq_true.mpr (fun y hy => hmax y hy)
  have hxL : x ∈ (robots n g).filter (leader n g) := List.mem_filter.mpr ⟨hx, hlx⟩
  have hnd : ((robots n g).filter (leader n g)).Nodup := List.Nodup.filter _ List.nodup_range
  obtain ⟨y, hyL, hyx⟩ : ∃ y ∈ (robots n g).filter (leader n g), y ≠ x := by
    by_contra hcon
    push Not at hcon
    have h1 := List.eq_replicate_iff.mpr ⟨rfl, hcon⟩
    have h2 : ((robots n g).filter (leader n g)).length ≤ 1 := by
      have := hnd
      rw [h1] at this
      exact List.nodup_replicate.mp this
    have h3 := List.length_pos_of_mem hxL
    omega
  have hy := List.mem_filter.mp hyL
  have hyK : y < kk n g := by simpa [robots] using hy.1
  have v1 : lexLe (rview n g y) (rview n g x) = true := hmax y hy.1
  have v2 : lexLe (rview n g x) (rview n g y) = true := List.all_eq_true.mp hy.2 x hx
  exact ⟨x, y, hxK, hyK, hyx.symm, fb_lexLe_antisymm _ _ v2 v1⟩

/-- The view at `x` is one of the two one-sided readings: `viewAt n g x` is `vmax (seqF n g x) (seqB n g x)`, so it equals either the forward sequence `seqF n g x` or the backward sequence `seqB n g x`. -/
theorem b1s_viewAt_cases (n : ℕ) (g : ℕ → ℕ) (x : ℕ) :
    viewAt n g x = seqF n g x ∨ viewAt n g x = seqB n g x := by
  unfold viewAt vmax
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Pointwise equality from equality of lists: if mapping `f` and `h` over `List.range n` give the same list, then `f t = h t` for every `t < n`. -/
theorem b1s_map_range {n : ℕ} {f h : ℕ → ℕ} (e : (List.range n).map f = (List.range n).map h)
    (t : ℕ) (ht : t < n) : f t = h t := by
  have := congrArg (fun l => l[t]?) e
  simpa [ht] using this


/-- The cap `2` in the view sequences is inert for a tower-free population: under `h1`, every `cnt y` is at most `1`, so `min (cnt y) 2 = cnt y`. -/
theorem b1s_min {n : ℕ} (cnt : ZMod n → ℕ) (h1 : ∀ y, cnt y ≤ 1) (y : ZMod n) :
    min (cnt y) 2 = cnt y := Nat.min_eq_left (by have := h1 y; omega)

/-- Equal forward views give equal populations at equal forward offsets: under `hg` (`g` is `cnt` read at natural representatives) and `h1` (tower-free, so the cap `2` in `seqF` is inert), `seqF n g p = seqF n g q` implies `cnt (p + t) = cnt (q + t)` for every offset `t : ZMod n`. -/
theorem b1s_seqF {n : ℕ} [NeZero n] (cnt : ZMod n → ℕ) (g : ℕ → ℕ) (hg : ∀ x : ℕ, g x = cnt x)
    (h1 : ∀ y, cnt y ≤ 1)
    (p q : ℕ) (e : seqF n g p = seqF n g q) (t : ZMod n) :
    cnt (p + t) = cnt (q + t) := by
  have e' : (List.range n).map (fun t => min (g (fw n p t)) 2) =
      (List.range n).map (fun t => min (g (fw n q t)) 2) := e
  have h : min (g (fw n p t.val)) 2 = min (g (fw n q t.val)) 2 :=
    b1s_map_range e' t.val (ZMod.val_lt t)
  rwa [hg, hg, cast_fw, cast_fw, ZMod.natCast_zmod_val, b1s_min cnt h1,
    b1s_min cnt h1] at h

/-- Equal backward views give equal populations at equal backward offsets: under `hg` (`g` is `cnt` read at natural representatives) and `h1` (tower-free, so the cap `2` in `seqB` is inert), `seqB n g p = seqB n g q` implies `cnt (p - t) = cnt (q - t)` for every offset `t : ZMod n`. -/
theorem b1s_seqB {n : ℕ} [NeZero n] (cnt : ZMod n → ℕ) (g : ℕ → ℕ) (hg : ∀ x : ℕ, g x = cnt x)
    (h1 : ∀ y, cnt y ≤ 1)
    (p q : ℕ) (e : seqB n g p = seqB n g q) (t : ZMod n) :
    cnt (p - t) = cnt (q - t) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have e' : (List.range n).map (fun t => min (g (bw n p t)) 2) =
      (List.range n).map (fun t => min (g (bw n q t)) 2) := e
  have h : min (g (bw n p t.val)) 2 = min (g (bw n q t.val)) 2 :=
    b1s_map_range e' t.val (ZMod.val_lt t)
  rwa [hg, hg, cast_bw _ _ _ hn, cast_bw _ _ _ hn, ZMod.natCast_zmod_val,
    b1s_min cnt h1, b1s_min cnt h1] at h

/-- A forward view equal to a backward view identifies populations mirrored about the midpoint: under `hg` (`g` is `cnt` read at natural representatives) and `h1` (tower-free, so the cap `2` in the sequences is inert), `seqF n g p = seqB n g q` implies `cnt (p + t) = cnt (q - t)` for every offset `t : ZMod n`. -/
theorem b1s_seqFB {n : ℕ} [NeZero n] (cnt : ZMod n → ℕ) (g : ℕ → ℕ) (hg : ∀ x : ℕ, g x = cnt x)
    (h1 : ∀ y, cnt y ≤ 1)
    (p q : ℕ) (e : seqF n g p = seqB n g q) (t : ZMod n) :
    cnt (p + t) = cnt (q - t) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have e' : (List.range n).map (fun t => min (g (fw n p t)) 2) =
      (List.range n).map (fun t => min (g (bw n q t)) 2) := e
  have h : min (g (fw n p t.val)) 2 = min (g (bw n q t.val)) 2 :=
    b1s_map_range e' t.val (ZMod.val_lt t)
  rwa [hg, hg, cast_fw, cast_bw _ _ _ hn, ZMod.natCast_zmod_val,
    b1s_min cnt h1, b1s_min cnt h1] at h

/-- Equal views at two different nodes: the configuration is symmetric about their sum
(a rotation is excluded by aperiodicity). -/
theorem b1s_refl (n k : ℕ) [NeZero n] (hc : Nat.Coprime n k) (cnt : ZMod n → ℕ)
    (hsum : ∑ x, cnt x = k) (g : ℕ → ℕ) (hg : ∀ x : ℕ, g x = cnt x) (h1 : ∀ y, cnt y ≤ 1)
    (p q : ℕ) (hpq : (p : ZMod n) ≠ q) (hv : viewAt n g p = viewAt n g q) :
    ∀ y, cnt ((((p + q) % n : ℕ) : ZMod n) - y) = cnt y := by
  have rot : (∀ x, cnt (x + ((q : ZMod n) - p)) = cnt x) → False := fun h =>
    hpq (sub_eq_zero.mp (rotation_eq_zero hc cnt hsum _ h)).symm
  rw [ZMod.natCast_mod, Nat.cast_add]
  rcases b1s_viewAt_cases n g p with hp | hp <;> rcases b1s_viewAt_cases n g q with hq' | hq' <;>
    rw [hp, hq'] at hv
  · exfalso; apply rot; intro x
    have := b1s_seqF cnt g hg h1 p q hv (x - p)
    rw [show (p : ZMod n) + (x - p) = x by abel,
      show (q : ZMod n) + (x - p) = x + (q - p) by abel] at this
    exact this.symm
  · intro y
    have := b1s_seqFB cnt g hg h1 p q hv (y - p)
    rw [show (p : ZMod n) + (y - p) = y by abel,
      show (q : ZMod n) - (y - p) = p + q - y by abel] at this
    exact this.symm
  · intro y
    have := b1s_seqFB cnt g hg h1 q p hv.symm (y - q)
    rw [show (q : ZMod n) + (y - q) = y by abel,
      show (p : ZMod n) - (y - q) = p + q - y by abel] at this
    exact this.symm
  · exfalso; apply rot; intro x
    have := b1s_seqB cnt g hg h1 p q hv (p - x)
    rw [show (p : ZMod n) - (p - x) = x by abel,
      show (q : ZMod n) - (p - x) = x + (q - p) by abel] at this
    exact this.symm

/-- The axis of a configuration symmetric about `a0` is `a0`. -/
theorem b1s_axis (n k : ℕ) [NeZero n] (hc : Nat.Coprime n k) (cnt : ZMod n → ℕ)
    (hsum : ∑ x, cnt x = k) (g : ℕ → ℕ) (hg : ∀ x : ℕ, g x = cnt x) (a0 : ℕ) (ha0 : a0 < n)
    (hr : ∀ y, cnt ((a0 : ZMod n) - y) = cnt y) : axis n g = a0 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have key : ∀ a : ℕ, ((List.range n).all fun x => g (bw n a x) == g x) = true ↔
      ∀ y : ZMod n, cnt ((a : ZMod n) - y) = cnt y := by
    intro a
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
    constructor
    · intro h y
      have := h y.val (ZMod.val_lt y)
      rwa [hg, hg, cast_bw n a _ hn, ZMod.natCast_zmod_val] at this
    · intro h x _
      rw [hg, hg, cast_bw n a _ hn, h]
  unfold axis
  cases hf : List.find? (fun a => (List.range n).all fun x => g (bw n a x) == g x)
      (List.range n) with
  | none =>
    exfalso
    exact List.find?_eq_none.mp hf a0 (List.mem_range.mpr ha0) ((key a0).mpr hr)
  | some a =>
    have hpa := List.find?_some hf
    have hp := (key a).mp hpa
    have ha := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have := reflection_unique hc cnt hsum _ _ hp hr
    simpa using eq_of_cast_eq ha ha0 this


/-! ### Robots, links and positions -/

/-- Reducing `a` modulo `K` first does not change the predecessor step: for `0 < K`, `(a % K + K - 1) % K = (a + K - 1) % K`. -/
theorem b1s_mod_pred (K a : ℕ) (hK : 0 < K) : (a % K + K - 1) % K = (a + K - 1) % K := by
  conv_rhs => rw [← Nat.mod_add_div a K]
  rw [show a % K + K * (a / K) + K - 1 = (a % K + K - 1) + K * (a / K) by
    have := Nat.mod_lt a hK; omega, Nat.add_mul_mod_self_left]

/-- Positions of distinct robots are distinct: when `0 < kk n g` (there is at least one robot), `pj n g` is injective on indices below `kk n g`, so `pj n g i = pj n g i'` with `i, i' < kk n g` gives `i = i'`. -/
theorem b1s_pj_inj (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g) (i i' : ℕ) (hi : i < kk n g)
    (hi' : i' < kk n g) (h : pj n g i = pj n g i') : i = i' :=
  pj_inj_of_lt n g hK i i' hi hi' h

/-- The next robot lies `gap n g r` steps forward from robot `r`: under `0 < kk n g`, the position of robot `r + 1` in `ZMod n` is the position of robot `r` plus `gap n g r`. -/
theorem b1s_pj_succ (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g) (r : ℕ) :
    ((pj n g (r + 1) : ℕ) : ZMod n) = pj n g r + gap n g r := by
  have ha := pj_occupied n g hK r
  have hb := pj_occupied n g hK (r + 1)
  have e : pj n g (r + 1) = fw n (pj n g r) (gap n g r) := by
    unfold fw gap
    rw [Nat.add_mod_mod, show pj n g r + (pj n g (r + 1) + n - pj n g r) = pj n g (r + 1) + n by
      omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb.1]
  rw [e, cast_fw]

/-- Folding `min` from a positive initial value over a list of positive naturals stays positive: if `0 < m` and every `x ∈ l` is positive, then `0 < l.foldr min m`. -/
theorem b1s_foldr_min_pos (m : ℕ) (hm : 0 < m) : ∀ l : List ℕ, (∀ x ∈ l, 0 < x) →
    0 < l.foldr min m
  | [], _ => hm
  | a :: l, h => by
    simp only [List.foldr_cons]
    exact lt_min_iff.mpr ⟨h a (by simp), b1s_foldr_min_pos m hm l (fun x hx => h x (by simp [hx]))⟩

/-- Old name of `dmin_pos_of_two_le` (Shared/B1sDminPos, hub task 4934). -/
theorem b1s_dmin_pos (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hk2 : 2 ≤ kk n g) : 0 < dmin n g :=
  dmin_pos_of_two_le n g hn hk2

/-- A linked gap attains the interdistance: `link n g r` says `gap n g r = dmin n g`, so when `dmin n g = 1` a linked index `r` has `gap n g r = 1`. -/
theorem b1s_gap_one (n : ℕ) (g : ℕ → ℕ) (hd : dmin n g = 1) (r : ℕ) (h : link n g r = true) :
    gap n g r = 1 := by
  simpa [link, hd] using h

theorem b1s_gap_two (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g) (hd : dmin n g = 1) (r : ℕ)
    (h : link n g r = false) : 2 ≤ gap n g r := by
  have h1 := dmin_le_gap n g hK r
  have h2 : gap n g r ≠ 1 := by intro e; simp [link, e, hd] at h
  omega

theorem b1s_pj_addK (n : ℕ) (g : ℕ → ℕ) (x : ℕ) : pj n g (x + kk n g) = pj n g x := by
  unfold pj; rw [Nat.add_mod_right]

theorem b1s_chain_fw (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g) (hd : dmin n g = 1) (i m : ℕ)
    (h : ∀ s < m, link n g (i + s) = true) :
    ∀ t ≤ m, ((pj n g (i + t) : ℕ) : ZMod n) = pj n g i + t := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    rw [← Nat.add_assoc, b1s_pj_succ n g hK, b1s_gap_one n g hd _ (h t (by omega)),
      ih (by omega)]
    push_cast; ring

theorem b1s_chain_bw (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g) (hd : dmin n g = 1) (i m : ℕ)
    (hm : m ≤ kk n g) (h : ∀ s < m, link n g (i + kk n g - 1 - s) = true) :
    ∀ t ≤ m, ((pj n g (i + kk n g - t) : ℕ) : ZMod n) = pj n g i - t := by
  intro t
  induction t with
  | zero => intro _; simp [b1s_pj_addK]
  | succ t ih =>
    intro ht
    have e := b1s_pj_succ n g hK (i + kk n g - 1 - t)
    rw [b1s_gap_one n g hd _ (h t (by omega)),
      show i + kk n g - 1 - t + 1 = i + kk n g - t by omega, ih (by omega)] at e
    rw [show i + kk n g - (t + 1) = i + kk n g - 1 - t by omega]
    push_cast
    linear_combination -e

theorem b1s_takeWhile_get (p : ℕ → Bool) : ∀ (l : List ℕ) (i : ℕ), i < (l.takeWhile p).length →
    ∃ x, l[i]? = some x ∧ p x = true := takeWhile_get_common p

theorem b1s_takeWhile_stop (p : ℕ → Bool) : ∀ (l : List ℕ), (l.takeWhile p).length < l.length →
    ∃ x, l[(l.takeWhile p).length]? = some x ∧ p x = false
  | [], h => by simp at h
  | a :: l, h => by
    by_cases ha : p a = true
    · rw [List.takeWhile_cons_of_pos ha] at h ⊢
      obtain ⟨x, hx, hpx⟩ := b1s_takeWhile_stop p l (by simpa using h)
      exact ⟨x, by simpa using hx, hpx⟩
    · rw [List.takeWhile_cons_of_neg ha]
      exact ⟨a, rfl, by simpa using ha⟩

theorem b1s_run_le (p : ℕ → Bool) (K : ℕ) : ((List.range K).takeWhile p).length ≤ K := by
  simpa using (List.takeWhile_sublist p (l := List.range K)).length_le

theorem b1s_run_get (p : ℕ → Bool) (K t : ℕ) (ht : t < ((List.range K).takeWhile p).length) :
    p t = true := by
  obtain ⟨x, hx, hp⟩ := b1s_takeWhile_get p (List.range K) t ht
  have htK : t < K := lt_of_lt_of_le ht (b1s_run_le p K)
  rw [List.getElem?_range htK] at hx
  cases hx; exact hp

theorem b1s_run_stop (p : ℕ → Bool) (K : ℕ) (h : ((List.range K).takeWhile p).length < K) :
    p ((List.range K).takeWhile p).length = false := by
  obtain ⟨x, hx, hp⟩ := b1s_takeWhile_stop p (List.range K) (by simpa using h)
  rw [List.getElem?_range h] at hx
  cases hx; exact hp

theorem b1s_takeWhile_zero (m : ℕ) (hm : 0 < m) (P : ℕ → Bool) (h : P 0 = false) :
    ((List.range m).takeWhile P).length = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp [List.range_succ_eq_map, h]

theorem b1s_not_all_links (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g) (hkn : kk n g < n)
    (hd : dmin n g = 1) (i : ℕ) (h : ∀ s < kk n g, link n g (i + s) = true) : False := by
  have e := b1s_chain_fw n g hK hd i (kk n g) h (kk n g) le_rfl
  rw [b1s_pj_addK] at e
  have : ((kk n g : ℕ) : ZMod n) = 0 := by linear_combination -e
  rw [ZMod.natCast_eq_zero_iff] at this
  exact absurd (Nat.le_of_dvd hK this) (by omega)

/-- In a type-B1 configuration all blocks have the size of the block of robot `0`. -/
theorem b1s_kind (n : ℕ) (g : ℕ → ℕ) (h : kind n g = .B1) :
    ∀ i < kk n g, bsize n g i = bsize n g 0 := by
  unfold kind at h
  split_ifs at h with h1 h2 h3
  intro i hi
  have := List.all_eq_true.mp h3 i (by simp [robots, hi])
  simpa using this

theorem b1s_idx_succ (K M i : ℕ) (hM : M < K) (hi : i < K) (h : (M + K - i) % K = 1) :
    M % K = (i + 1) % K := by
  rcases Nat.lt_or_ge M i with h1 | h1
  · rw [Nat.mod_eq_of_lt (by omega : M + K - i < K)] at h
    rw [show i + 1 = K by omega, show M = 0 by omega, Nat.mod_self, Nat.zero_mod]
  · rw [show M + K - i = (M - i) + K by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at h
    rw [show M = i + 1 by omega]

theorem b1s_idx_pred (K M i : ℕ) (hM : M < K) (hi : i < K) (h : (M + K - i) % K = K - 1) :
    M % K = (i + K - 1) % K := by
  rcases Nat.lt_or_ge M i with h1 | h1
  · rw [Nat.mod_eq_of_lt (by omega : M + K - i < K)] at h
    rw [show i + K - 1 = M + K by omega, Nat.add_mod_right]
  · rw [show M + K - i = (M - i) + K by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at h
    rw [show i + K - 1 = M by omega]

/-! ### Distances on the ring -/

/-- The ring distance of `x` to `0`. -/
def b1sNrm {n : ℕ} (x : ZMod n) : ℕ := min x.val (-x).val

theorem b1s_nrm_neg {n : ℕ} (x : ZMod n) : b1sNrm (-x) = b1sNrm x := by
  unfold b1sNrm; rw [neg_neg, min_comm]

theorem b1s_nrm_eq {n : ℕ} [NeZero n] (x y : ZMod n) (h : b1sNrm x = b1sNrm y) :
    x = y ∨ x = -y := by
  unfold b1sNrm at h
  rcases min_choice x.val (-x).val with hx | hx <;> rcases min_choice y.val (-y).val with hy | hy <;>
    rw [hx, hy] at h
  · exact Or.inl (ZMod.val_injective n h)
  · exact Or.inr (ZMod.val_injective n h)
  · exact Or.inr (neg_eq_iff_eq_neg.mp (ZMod.val_injective n h))
  · exact Or.inl (neg_inj.mp (ZMod.val_injective n h))

theorem b1s_nrm_le {n : ℕ} [NeZero n] (t : ℕ) (ht : t < n) (x : ZMod n)
    (h : x = t ∨ x = -t) : b1sNrm x ≤ t := by
  unfold b1sNrm
  rcases h with rfl | rfl
  · exact le_trans (min_le_left _ _) (by rw [ZMod.val_natCast_of_lt ht])
  · exact le_trans (min_le_right _ _) (by rw [neg_neg, ZMod.val_natCast_of_lt ht])

theorem b1s_two_mul {n : ℕ} [NeZero n] (w : ZMod n) (h : 2 * w = 0) : w = 0 ∨ n = 2 * w.val := by
  have hv := ZMod.val_lt w
  have h' : ((2 * w.val : ℕ) : ZMod n) = 0 := by push_cast; rw [ZMod.natCast_zmod_val]; exact h
  rw [ZMod.natCast_eq_zero_iff] at h'
  obtain ⟨c, hc⟩ := h'
  rcases c with _ | _ | c
  · left; rw [← ZMod.val_eq_zero]; omega
  · right; omega
  · exfalso
    have : n * 2 ≤ n * (c + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
    omega

theorem b1s_subval (n x y : ℕ) [NeZero n] (_hx : x < n) (hy : y < n) :
    (x + n - y) % n = ((x : ZMod n) - (y : ZMod n)).val := by
  have : ((x + n - y : ℕ) : ZMod n) = (x : ZMod n) - y := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]
  rw [← this, ZMod.val_natCast]

/-! ### Branch 3 of `playersB1` -/

/-- The candidate set `C` of branch 3 of `playersB1` (border robots whose mirror is neither
themselves nor an index neighbour). -/
def b1sC (n : ℕ) (g : ℕ → ℕ) (j : ℕ) : Bool :=
  (link n g j != link n g (j + kk n g - 1)) && (mirror n g j != j) &&
    ((mirror n g j + kk n g - j) % kk n g != 1) &&
      ((mirror n g j + kk n g - j) % kk n g != kk n g - 1)

/-- The mirror distance of branch 3 of `playersB1`. -/
def b1sDist (n : ℕ) (g : ℕ → ℕ) (j : ℕ) : ℕ :=
  min ((pj n g (mirror n g j) + n - pj n g j) % n) ((pj n g j + n - pj n g (mirror n g j)) % n)

/-- A player of branch 3 is in `C` with the least mirror distance. -/
theorem b1s_mem (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g)
    (hL : ((robots n g).filter (leader n g)).length ≠ 1) (h2 : bsize n g 0 ≠ 2) (i : ℕ)
    (hi : i < kk n g) (hm : (pj n g i, outward n g i) ∈ playersB1 n g) :
    b1sC n g i = true ∧ ∀ i' < kk n g, b1sC n g i' = true → b1sDist n g i ≤ b1sDist n g i' := by
  unfold playersB1 at hm
  simp only [hL, h2, ↓reduceIte] at hm
  obtain ⟨a, ha, hea⟩ := List.mem_map.mp hm
  rw [List.mem_filter] at ha
  have haC := List.mem_filter.mp ha.1
  have halt : a < kk n g := by simpa [robots] using haC.1
  simp only [Prod.mk.injEq] at hea
  have hai : a = i := b1s_pj_inj n g hK a i halt hi hea.1
  subst hai
  refine ⟨haC.2, fun i' hi' hC => ?_⟩
  have hdm : b1sDist n g a = (((robots n g).filter (b1sC n g)).map (b1sDist n g)).foldr min n :=
    beq_iff_eq.mp ha.2
  rw [hdm]
  exact foldr_min_le n _ _ (List.mem_map.mpr ⟨i', List.mem_filter.mpr
    ⟨List.mem_range.mpr hi', hC⟩, rfl⟩)

/-- With the axis `a0`, the mirror of robot `i` is the robot on `a0 - pj i`. -/
theorem b1s_mirror (n : ℕ) [NeZero n] (g : ℕ → ℕ) (cnt : ZMod n → ℕ) (hg : ∀ x : ℕ, g x = cnt x)
    (hK : 0 < kk n g) (a0 : ℕ) (hax : axis n g = a0)
    (hr : ∀ y, cnt ((a0 : ZMod n) - y) = cnt y) (i : ℕ) :
    mirror n g i < kk n g ∧ ((pj n g (mirror n g i) : ℕ) : ZMod n) = a0 - pj n g i := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hxn : bw n a0 (pj n g i) < n := Nat.mod_lt _ hn
  have hxc : ((bw n a0 (pj n g i) : ℕ) : ZMod n) = a0 - pj n g i := cast_bw _ _ _ hn
  have hocc : 0 < g (bw n a0 (pj n g i)) := by
    rw [hg, hxc, hr, ← hg]; exact (pj_occupied n g hK i).2
  have hmem : bw n a0 (pj n g i) ∈ occ n g := (mem_occ n g _).mpr ⟨hxn, hocc⟩
  have hlt : (occ n g).idxOf (bw n a0 (pj n g i)) < kk n g := List.idxOf_lt_length_of_mem hmem
  have hpj : pj n g ((occ n g).idxOf (bw n a0 (pj n g i))) = bw n a0 (pj n g i) := by
    rw [pj_eq n g hK]
    simp only [Nat.mod_eq_of_lt hlt]
    exact List.getElem_idxOf hlt
  unfold mirror
  rw [hax]
  exact ⟨hlt, by rw [hpj, hxc]⟩

theorem b1s_core (n k : ℕ) [NeZero n] (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (cnt : ZMod n → ℕ) (hsum : ∑ x, cnt x = k) (g : ℕ → ℕ) (hg : ∀ x : ℕ, g x = cnt x)
    (h1 : ∀ y, cnt y ≤ 1) (hK : kk n g = k) (hB : ∀ i < kk n g, bsize n g i = bsize n g 0)
    (hL : ((robots n g).filter (leader n g)).length ≠ 1) (h2 : bsize n g 0 ≠ 2)
    (j : ℕ) (hj : j < kk n g) (hl : link n g j = false) (hgap : gap n g j = 2)
    (hm : (pj n g j, outward n g j) ∈ playersB1 n g)
    (hm' : (pj n g ((j + 1) % kk n g), outward n g ((j + 1) % kk n g)) ∈ playersB1 n g) :
    False := by
  have hn : 0 < n := by omega
  have hK0 : 0 < kk n g := by omega
  have hK2 : 2 ≤ kk n g := by omega
  have hKn : kk n g < n := by omega
  have hd : dmin n g = 1 := by
    have a := b1s_dmin_pos n g hn hK2
    have b := dmin_le_gap n g hK0 j
    have c : dmin n g ≠ 2 := by intro e; simp [link, e, hgap] at hl
    omega
  have hocc : ∀ i, cnt (pj n g i : ZMod n) ≠ 0 := by
    intro i; have := (pj_occupied n g hK0 i).2; rw [hg] at this; omega
  have hemp : ∀ i t, 0 < t → t < gap n g i → cnt ((pj n g i : ZMod n) + t) = 0 := by
    intro i t ht0 ht
    have := between_empty n g i t ht0 ht
    rwa [hg, cast_fw] at this
  have hlinkT : ∀ i, link n g i = true → ((pj n g (i + 1) : ℕ) : ZMod n) = pj n g i + 1 := by
    intro i h; rw [b1s_pj_succ n g hK0, b1s_gap_one n g hd i h]; push_cast; ring
  -- the robot `j1 = j + 1`
  obtain ⟨j1, hJ⟩ : ∃ j1, j1 = (j + 1) % kk n g := ⟨_, rfl⟩
  rw [← hJ] at hm'
  have hj1lt : j1 < kk n g := by rw [hJ]; exact Nat.mod_lt _ hK0
  have hP1 : ((pj n g j1 : ℕ) : ZMod n) = pj n g j + 2 := by
    rw [hJ, exc_pj_congr n g _ (j + 1) (Nat.mod_mod _ _), b1s_pj_succ n g hK0, hgap]
    push_cast; ring
  have hj1prev : (j1 + kk n g - 1) % kk n g = j % kk n g := by
    rw [hJ, b1s_mod_pred _ _ hK0, show j + 1 + kk n g - 1 = j + kk n g by omega,
      Nat.add_mod_right]
  have hone : (j1 + kk n g - j) % kk n g = 1 := by
    rw [hJ]
    rcases succ_mod_cases (kk n g) j hK0 with ⟨a, b⟩ | ⟨a, b⟩
    · rw [Nat.mod_eq_of_lt hj] at a b
      rw [b, show j + 1 + kk n g - j = 1 + kk n g by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt hj] at a
      rw [b, show 0 + kk n g - j = 1 by omega, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hCj, hminj⟩ := b1s_mem n g hK0 hL h2 j hj hm
  obtain ⟨hCj1, hminj1⟩ := b1s_mem n g hK0 hL h2 j1 hj1lt hm'
  -- the reflection
  obtain ⟨i₁, i₂, hi₁, hi₂, hne, hv⟩ := b1s_two_leaders n g hK0 hL
  have hpne : ((pj n g i₁ : ℕ) : ZMod n) ≠ pj n g i₂ := fun e =>
    hne (b1s_pj_inj n g hK0 _ _ hi₁ hi₂ (eq_of_cast_eq (pj_occupied n g hK0 i₁).1
      (pj_occupied n g hK0 i₂).1 e))
  have hr := b1s_refl n k hc cnt hsum g hg h1 _ _ hpne hv
  have hax := b1s_axis n k hc cnt hsum g hg _ (Nat.mod_lt _ hn) hr
  generalize (pj n g i₁ + pj n g i₂) % n = a0 at hr hax
  have hmir := b1s_mirror n g cnt hg hK0 a0 hax hr
  have hdist : ∀ i, b1sDist n g i = b1sNrm ((a0 : ZMod n) - 2 * (pj n g i : ZMod n)) := by
    intro i
    have hm1 := (pj_occupied n g hK0 (mirror n g i)).1
    have hp1 := (pj_occupied n g hK0 i).1
    unfold b1sDist b1sNrm
    rw [b1s_subval n _ _ hm1 hp1, b1s_subval n _ _ hp1 hm1, (hmir i).2]
    congr 2 <;> ring
  have hdeq : b1sDist n g j = b1sDist n g j1 :=
    le_antisymm (hminj j1 hj1lt hCj1) (hminj1 j hj hCj)
  rw [hdist, hdist, hP1] at hdeq
  rcases b1s_nrm_eq _ _ hdeq with e | e
  · have h4 : ((4 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination e
    rw [ZMod.natCast_eq_zero_iff] at h4
    exact absurd (Nat.le_of_dvd (by norm_num) h4) (by omega)
  have e2 : 2 * ((a0 : ZMod n) - 2 * (pj n g j : ZMod n) - 2) = 0 := by linear_combination e
  rcases b1s_two_mul _ e2 with e3 | e3
  · -- the mirror of `j` is `j + 1`, excluded from `C`
    have hmj : mirror n g j = j1 := by
      apply b1s_pj_inj n g hK0 _ _ (hmir j).1 hj1lt
      apply eq_of_cast_eq (pj_occupied n g hK0 _).1 (pj_occupied n g hK0 _).1
      rw [(hmir j).2, hP1]; linear_combination e3
    have c := hCj
    simp only [b1sC, Bool.and_eq_true, bne_iff_ne, ne_eq] at c
    rw [hmj] at c
    exact c.1.2 hone
  -- the main case: `n = 2 m` and the axis is `2 q + m`
  obtain ⟨m, hmdef⟩ : ∃ m, m = ((a0 : ZMod n) - 2 * (pj n g j : ZMod n) - 2).val := ⟨_, rfl⟩
  rw [← hmdef] at e3
  have hmw : ((m : ℕ) : ZMod n) = (a0 : ZMod n) - 2 * (pj n g j : ZMod n) - 2 := by
    rw [hmdef, ZMod.natCast_zmod_val]
  have hm9 : 9 ≤ m := by omega
  have hmm : ((m : ℕ) : ZMod n) + m = 0 := by
    rw [← Nat.cast_add, ← two_mul, ← e3, ZMod.natCast_self]
  obtain ⟨q, hq⟩ : ∃ q : ZMod n, q = pj n g j + 1 := ⟨_, rfl⟩
  have ha0q : (a0 : ZMod n) = 2 * q + m := by rw [hmw, hq]; ring
  have hsym : ∀ z : ZMod n, cnt (q + (m - z)) = cnt (q + z) := by
    intro z; rw [← hr (q + z), ha0q]; congr 1; ring
  have hq0 : cnt q = 0 := by
    have := hemp j 1 (by omega) (by omega); rw [Nat.cast_one] at this; rw [hq]; exact this
  have hqm : cnt (q + (m : ZMod n)) = 0 := by
    have := hsym 0; simp only [sub_zero, add_zero] at this; rw [this]; exact hq0
  have hdj : b1sDist n g j = m - 2 := by
    rw [hdist]
    have f1 : (a0 : ZMod n) - 2 * (pj n g j : ZMod n) = ((m + 2 : ℕ) : ZMod n) := by
      push_cast; rw [hmw]; ring
    have f2 : -((a0 : ZMod n) - 2 * (pj n g j : ZMod n)) = ((m - 2 : ℕ) : ZMod n) := by
      rw [f1, Nat.cast_sub (by omega)]; push_cast; linear_combination -hmm
    unfold b1sNrm
    rw [f2, f1, ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)]
    omega
  -- forward run from `j1` (block `B`)
  have hlj1 : link n g j1 = true := by
    have c := hCj1
    simp only [b1sC, Bool.and_eq_true, bne_iff_ne, ne_eq] at c
    rw [exc_link_congr n g _ j hj1prev, hl] at c
    simpa using c.1.1.1
  obtain ⟨r, hr_def⟩ : ∃ r, r = fwdRun n g j1 := ⟨_, rfl⟩
  have hrun : ∀ s < r, link n g (j1 + s) = true := by
    intro s hs; rw [hr_def] at hs
    exact b1s_run_get (fun t => link n g (j1 + t)) (kk n g) s hs
  have hrK : r < kk n g := by
    rcases Nat.lt_or_ge r (kk n g) with h | h
    · exact h
    · exact (b1s_not_all_links n g hK0 hKn hd j1 (fun s hs => hrun s (by omega))).elim
  have hrstop : link n g (j1 + r) = false := by
    rw [hr_def] at hrK ⊢
    exact b1s_run_stop (fun t => link n g (j1 + t)) (kk n g) hrK
  have hbs1 : bsize n g j1 = r + 1 := by
    have hb0 : bwdRun n g j1 = 0 := by
      unfold bwdRun
      apply b1s_takeWhile_zero _ hK0
      show link n g (j1 + kk n g - 1 - 0) = false
      rw [Nat.sub_zero, exc_link_congr n g _ j hj1prev, hl]
    unfold bsize; rw [hb0]; omega
  -- backward run from `j` (block `A`)
  have hljm : link n g (j + kk n g - 1) = true := by
    have c := hCj
    simp only [b1sC, Bool.and_eq_true, bne_iff_ne, ne_eq, hl] at c
    cases h : link n g (j + kk n g - 1)
    · rw [h] at c; exact absurd rfl c.1.1.1
    · rfl
  obtain ⟨r', hr'_def⟩ : ∃ r', r' = bwdRun n g j := ⟨_, rfl⟩
  have hrun' : ∀ s < r', link n g (j + kk n g - 1 - s) = true := by
    intro s hs; rw [hr'_def] at hs
    exact b1s_run_get (fun t => link n g (j + kk n g - 1 - t)) (kk n g) s hs
  have hr'K : r' < kk n g := by
    rcases Nat.lt_or_ge r' (kk n g) with h | h
    · exact h
    · exfalso
      exact b1s_not_all_links n g hK0 hKn hd j (fun s hs => by
        have := hrun' (kk n g - 1 - s) (by omega)
        rwa [show j + kk n g - 1 - (kk n g - 1 - s) = j + s by omega] at this)
  have hr'stop : link n g (j + kk n g - 1 - r') = false := by
    rw [hr'_def] at hr'K ⊢
    exact b1s_run_stop (fun t => link n g (j + kk n g - 1 - t)) (kk n g) hr'K
  have hbs0 : bsize n g j = r' + 1 := by
    have hf0 : fwdRun n g j = 0 := by
      unfold fwdRun; apply b1s_takeWhile_zero _ hK0; simpa using hl
    unfold bsize; rw [hf0]; omega
  have hrr : r = r' := by
    have a := hB j hj; have b := hB j1 hj1lt; omega
  subst hrr
  have hr2 : 2 ≤ r := by
    have a := hB j1 hj1lt
    have hr1 : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · rw [h0, add_zero] at hrstop; rw [hrstop] at hlj1; exact absurd hlj1 (by decide)
      · exact h0
    omega
  -- occupancy along the two runs
  have hU : ∀ t ≤ r, cnt (q + ((t : ZMod n) + 1)) ≠ 0 := by
    intro t ht
    have e := b1s_chain_fw n g hK0 hd j1 r hrun t ht
    have o := hocc (j1 + t)
    rw [e, hP1] at o
    convert o using 2; rw [hq]; ring
  have hUe : cnt (q + ((r : ZMod n) + 2)) = 0 := by
    have := hemp (j1 + r) 1 (by omega) (by have := b1s_gap_two n g hK0 hd _ hrstop; omega)
    rw [b1s_chain_fw n g hK0 hd j1 r hrun r le_rfl, hP1] at this
    convert this using 2; rw [hq]; push_cast; ring
  have hLo : ∀ t ≤ r, cnt (q - ((t : ZMod n) + 1)) ≠ 0 := by
    intro t ht
    have e := b1s_chain_bw n g hK0 hd j r hr'K.le hrun' t ht
    have o := hocc (j + kk n g - t)
    rw [e] at o
    convert o using 2; rw [hq]; ring
  have hLe : cnt (q - ((r : ZMod n) + 2)) = 0 := by
    have hg2 := b1s_gap_two n g hK0 hd _ hr'stop
    have e1 := b1s_pj_succ n g hK0 (j + kk n g - 1 - r)
    rw [show j + kk n g - 1 - r + 1 = j + kk n g - r by omega,
      b1s_chain_bw n g hK0 hd j r hr'K.le hrun' r le_rfl] at e1
    have := hemp (j + kk n g - 1 - r) (gap n g (j + kk n g - 1 - r) - 1) (by omega) (by omega)
    rw [Nat.cast_sub (by omega)] at this
    convert this using 2
    rw [hq]; push_cast; linear_combination e1
  -- the run `1 .. r + 1` stops before `m`, and either fills the half ring or is short
  have hrm : r + 2 ≤ m := by
    by_contra h; push Not at h
    have o := hU (m - 1) (by omega)
    rw [show q + (((m - 1 : ℕ) : ZMod n) + 1) = q + m by rw [Nat.cast_sub (by omega)]; ring] at o
    exact o hqm
  have hcase : r + 2 = m ∨ r + 6 ≤ m := by
    by_contra hne; push Not at hne
    obtain ⟨s, hs1, hs3, hs⟩ : ∃ s, 1 ≤ s ∧ s ≤ 3 ∧ m = r + 2 + s :=
      ⟨m - (r + 2), by omega, by omega, by omega⟩
    have o := hU (s - 1) (by omega)
    have hsy := hsym (s : ZMod n)
    rw [show q + ((m : ZMod n) - s) = q + ((r : ZMod n) + 2) by rw [hs]; push_cast; ring,
      hUe] at hsy
    rw [show q + (((s - 1 : ℕ) : ZMod n) + 1) = q + s by rw [Nat.cast_sub hs1]; ring] at o
    exact o hsy.symm
  -- upper half, short run: the last robot of `B` is excluded from `C`, so its gap is symmetric
  have hSplitU : r + 6 ≤ m → ∀ z : ℕ, r + 1 < z → z + r + 1 < m → cnt (q + (z : ZMod n)) = 0 := by
    intro h6
    obtain ⟨ie, hie_def⟩ : ∃ ie, ie = (j1 + r) % kk n g := ⟨_, rfl⟩
    have hie : ie < kk n g := by rw [hie_def]; exact Nat.mod_lt _ hK0
    have hPie : ((pj n g ie : ℕ) : ZMod n) = q + ((r : ZMod n) + 1) := by
      rw [hie_def, exc_pj_congr n g _ (j1 + r) (Nat.mod_mod _ _),
        b1s_chain_fw n g hK0 hd j1 r hrun r le_rfl, hP1, hq]; ring
    have hlie : link n g ie = false := by
      rw [hie_def, exc_link_congr n g _ (j1 + r) (Nat.mod_mod _ _)]; exact hrstop
    have hprev_mod : (ie + kk n g - 1) % kk n g = (j1 + (r - 1)) % kk n g := by
      rw [hie_def, b1s_mod_pred _ _ hK0,
        show j1 + r + kk n g - 1 = j1 + (r - 1) + kk n g by omega, Nat.add_mod_right]
    have hlie' : link n g (ie + kk n g - 1) = true := by
      rw [exc_link_congr n g _ _ hprev_mod]; exact hrun (r - 1) (by omega)
    have hPprev : ((pj n g (ie + kk n g - 1) : ℕ) : ZMod n) = q + r := by
      rw [exc_pj_congr n g _ _ hprev_mod, b1s_chain_fw n g hK0 hd j1 r hrun (r - 1) (by omega),
        hP1, hq, Nat.cast_sub (by omega)]
      push_cast; ring
    have hMie : ((pj n g (mirror n g ie) : ℕ) : ZMod n) = q + m - ((r : ZMod n) + 1) := by
      rw [(hmir ie).2, hPie, ha0q]; ring
    have hdie : b1sDist n g ie < m - 2 := by
      rw [hdist, hPie, ha0q,
        show 2 * q + (m : ZMod n) - 2 * (q + ((r : ZMod n) + 1)) = (m : ZMod n) - 2 * (r + 1) by
          ring]
      rcases le_or_gt (2 * (r + 1)) m with hle | hlt
      · have := b1s_nrm_le (m - 2 * (r + 1)) (by omega) ((m : ZMod n) - 2 * ((r : ZMod n) + 1))
          (Or.inl (by rw [Nat.cast_sub hle]; push_cast; ring))
        omega
      · have := b1s_nrm_le (2 * (r + 1) - m) (by omega) ((m : ZMod n) - 2 * ((r : ZMod n) + 1))
          (Or.inr (by rw [Nat.cast_sub hlt.le]; push_cast; ring))
        omega
    have o1 : cnt (q + (r : ZMod n)) ≠ 0 := by
      have := hU (r - 1) (by omega)
      rwa [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel] at this
    have o2 : cnt (q + ((r : ZMod n) - 1)) ≠ 0 := by
      have := hU (r - 2) (by omega)
      convert this using 2; rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hc3 : (mirror n g ie + kk n g - ie) % kk n g = 1 := by
      by_contra hne3
      have hC : b1sC n g ie = true := by
        simp only [b1sC, Bool.and_eq_true, bne_iff_ne, ne_eq]
        refine ⟨⟨⟨by rw [hlie, hlie']; decide, ?_⟩, hne3⟩, ?_⟩
        · intro hmi
          have e := hMie
          rw [hmi, hPie] at e
          have hs := hsym ((r : ZMod n) + 2)
          rw [show (m : ZMod n) - ((r : ZMod n) + 2) = r by linear_combination -e, hUe] at hs
          exact o1 hs
        · intro hp
          have hidx := b1s_idx_pred _ _ _ (hmir ie).1 hie hp
          have e : ((pj n g (mirror n g ie) : ℕ) : ZMod n) = q + r := by
            rw [exc_pj_congr n g _ _ hidx, hPprev]
          rw [hMie] at e
          have hs := hsym ((r : ZMod n) + 2)
          rw [show (m : ZMod n) - ((r : ZMod n) + 2) = r - 1 by linear_combination e, hUe] at hs
          exact o2 hs
      have := hminj ie hie hC
      rw [hdj] at this
      omega
    have hidx := b1s_idx_succ _ _ _ (hmir ie).1 hie hc3
    have hgcast : ((gap n g ie : ℕ) : ZMod n) = (m : ZMod n) - 2 * ((r : ZMod n) + 1) := by
      have e1 := b1s_pj_succ n g hK0 ie
      rw [← exc_pj_congr n g _ _ hidx, hMie, hPie] at e1
      linear_combination -e1
    have hgn : gap n g ie < n := Nat.mod_lt _ hn
    have hle : 2 * (r + 1) ≤ m := by
      by_contra hlt; push Not at hlt
      have hG : gap n g ie = 3 * m - 2 * (r + 1) := by
        apply eq_of_cast_eq hgn (by omega)
        rw [hgcast, Nat.cast_sub (by omega)]; push_cast; linear_combination -hmm
      have := hemp ie (2 * m - r) (by omega) (by omega)
      have key : q + ((r : ZMod n) + 1) + ((2 * m - r : ℕ) : ZMod n) =
          q + (((0 : ℕ) : ZMod n) + 1) := by
        rw [Nat.cast_sub (by omega)]; push_cast; linear_combination hmm
      rw [hPie, key] at this
      exact hU 0 (by omega) this
    have hG : gap n g ie = m - 2 * (r + 1) := by
      apply eq_of_cast_eq hgn (by omega)
      rw [hgcast, Nat.cast_sub hle]; push_cast; ring
    intro z hz1 hz2
    have := hemp ie (z - (r + 1)) (by omega) (by omega)
    rw [hPie, Nat.cast_sub (by omega)] at this
    convert this using 2; push_cast; ring
  -- lower half, short run: the first robot of `A` is excluded from `C`
  have hSplitL : r + 6 ≤ m → ∀ z : ℕ, r + 1 < z → z + r + 1 < m → cnt (q - (z : ZMod n)) = 0 := by
    intro h6
    obtain ⟨jf, hjf⟩ : ∃ x, x = (j + kk n g - r) % kk n g := ⟨_, rfl⟩
    have hjfK : jf < kk n g := by rw [hjf]; exact Nat.mod_lt _ hK0
    have hjf_mod : jf % kk n g = (j + kk n g - r) % kk n g := by rw [hjf, Nat.mod_mod]
    have hPf : ((pj n g jf : ℕ) : ZMod n) = q - ((r : ZMod n) + 1) := by
      rw [exc_pj_congr n g _ _ hjf_mod, b1s_chain_bw n g hK0 hd j r hr'K.le hrun' r le_rfl, hq]
      ring
    have hlf : link n g jf = true := by
      rw [exc_link_congr n g jf (j + kk n g - 1 - (r - 1))
        (by rw [hjf_mod, show j + kk n g - 1 - (r - 1) = j + kk n g - r by omega])]
      exact hrun' (r - 1) (by omega)
    have hpf_mod : (jf + kk n g - 1) % kk n g = (j + kk n g - 1 - r) % kk n g := by
      rw [hjf, b1s_mod_pred _ _ hK0,
        show j + kk n g - r + kk n g - 1 = (j + kk n g - 1 - r) + kk n g by omega,
        Nat.add_mod_right]
    have hlf' : link n g (jf + kk n g - 1) = false := by
      rw [exc_link_congr n g _ _ hpf_mod]; exact hr'stop
    have hPf1 : ((pj n g (jf + 1) : ℕ) : ZMod n) = q - r := by
      rw [hlinkT jf hlf, hPf]; ring
    have hPi0 : ((pj n g (jf + kk n g - 1) : ℕ) : ZMod n) + gap n g (jf + kk n g - 1) =
        q - ((r : ZMod n) + 1) := by
      have e1 := b1s_pj_succ n g hK0 (jf + kk n g - 1)
      rw [show jf + kk n g - 1 + 1 = jf + kk n g by omega, b1s_pj_addK, hPf] at e1
      exact e1.symm
    have hMf : ((pj n g (mirror n g jf) : ℕ) : ZMod n) = q + m + ((r : ZMod n) + 1) := by
      rw [(hmir jf).2, hPf, ha0q]; ring
    have hdf : b1sDist n g jf < m - 2 := by
      rw [hdist, hPf, ha0q,
        show 2 * q + (m : ZMod n) - 2 * (q - ((r : ZMod n) + 1)) = (m : ZMod n) + 2 * (r + 1) by
          ring]
      rcases le_or_gt (2 * (r + 1)) m with hle | hlt
      · have := b1s_nrm_le (m - 2 * (r + 1)) (by omega) ((m : ZMod n) + 2 * ((r : ZMod n) + 1))
          (Or.inr (by rw [Nat.cast_sub hle]; push_cast; linear_combination hmm))
        omega
      · have := b1s_nrm_le (2 * (r + 1) - m) (by omega) ((m : ZMod n) + 2 * ((r : ZMod n) + 1))
          (Or.inl (by rw [Nat.cast_sub hlt.le]; push_cast; linear_combination hmm))
        omega
    have hc4 : (mirror n g jf + kk n g - jf) % kk n g = kk n g - 1 := by
      by_contra hne4
      have hC : b1sC n g jf = true := by
        simp only [b1sC, Bool.and_eq_true, bne_iff_ne, ne_eq]
        refine ⟨⟨⟨by rw [hlf, hlf']; decide, ?_⟩, ?_⟩, hne4⟩
        · intro hmi
          have e := hMf
          rw [hmi, hPf] at e
          have hs := hsym (-((r : ZMod n) + 2))
          rw [show q + ((m : ZMod n) - -((r : ZMod n) + 2)) = q - (((r - 1 : ℕ) : ZMod n) + 1) by
              rw [Nat.cast_sub (by omega)]; push_cast; linear_combination -e,
            show q + -((r : ZMod n) + 2) = q - ((r : ZMod n) + 2) by ring, hLe] at hs
          exact hLo (r - 1) (by omega) hs
        · intro h3
          have hidx := b1s_idx_succ _ _ _ (hmir jf).1 hjfK h3
          have e : ((pj n g (mirror n g jf) : ℕ) : ZMod n) = q - r := by
            rw [exc_pj_congr n g _ _ hidx, hPf1]
          rw [hMf] at e
          have hs := hsym (-((r : ZMod n) + 2))
          rw [show q + ((m : ZMod n) - -((r : ZMod n) + 2)) = q - (((r - 2 : ℕ) : ZMod n) + 1) by
              rw [Nat.cast_sub (by omega)]; push_cast; linear_combination e,
            show q + -((r : ZMod n) + 2) = q - ((r : ZMod n) + 2) by ring, hLe] at hs
          exact hLo (r - 2) (by omega) hs
      have := hminj jf hjfK hC
      rw [hdj] at this
      omega
    have hidx := b1s_idx_pred _ _ _ (hmir jf).1 hjfK hc4
    have e2 : ((pj n g (jf + kk n g - 1) : ℕ) : ZMod n) = q + m + ((r : ZMod n) + 1) := by
      rw [← exc_pj_congr n g _ _ hidx, hMf]
    have hgcast : ((gap n g (jf + kk n g - 1) : ℕ) : ZMod n) =
        (m : ZMod n) - 2 * ((r : ZMod n) + 1) := by
      have e1 := hPi0
      rw [e2] at e1
      linear_combination e1 - hmm
    have hgn : gap n g (jf + kk n g - 1) < n := Nat.mod_lt _ hn
    have hle : 2 * (r + 1) ≤ m := by
      by_contra hlt; push Not at hlt
      have hG : gap n g (jf + kk n g - 1) = 3 * m - 2 * (r + 1) := by
        apply eq_of_cast_eq hgn (by omega)
        rw [hgcast, Nat.cast_sub (by omega)]; push_cast; linear_combination -hmm
      have := hemp (jf + kk n g - 1) (m - r) (by omega) (by omega)
      have key : q + (m : ZMod n) + ((r : ZMod n) + 1) + ((m - r : ℕ) : ZMod n) =
          q + (((0 : ℕ) : ZMod n) + 1) := by
        rw [Nat.cast_sub (by omega)]; push_cast; linear_combination hmm
      rw [e2, key] at this
      exact hU 0 (by omega) this
    have hG : gap n g (jf + kk n g - 1) = m - 2 * (r + 1) := by
      apply eq_of_cast_eq hgn (by omega)
      rw [hgcast, Nat.cast_sub hle]; push_cast; ring
    intro z hz1 hz2
    have := hemp (jf + kk n g - 1) (m - (r + 1) - z) (by omega) (by omega)
    rw [e2] at this
    convert this using 2
    rw [Nat.cast_sub (by omega : z ≤ m - (r + 1)), Nat.cast_sub (by omega : r + 1 ≤ m)]
    push_cast; linear_combination -hmm
  -- the two half rings
  have hUp : ∀ z : ℕ, 0 < z → z < m →
      (cnt (q + (z : ZMod n)) ≠ 0 ↔ (z ≤ r + 1 ∨ m ≤ z + r + 1)) := by
    intro z hz0 hzm
    by_cases hS : z ≤ r + 1 ∨ m ≤ z + r + 1
    · simp only [hS, iff_true]
      rcases hS with hS | hS
      · have := hU (z - 1) (by omega)
        rwa [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel] at this
      · have := hU (m - z - 1) (by omega)
        have hs := hsym ((m - z : ℕ) : ZMod n)
        rw [show q + ((m : ZMod n) - ((m - z : ℕ) : ZMod n)) = q + z by
          rw [Nat.cast_sub hzm.le]; ring] at hs
        rw [hs]
        rwa [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel] at this
    · simp only [hS, iff_false, not_not]
      push Not at hS
      rcases hcase with hc | hc
      · omega
      · exact hSplitU hc z (by omega) (by omega)
  have hLow : ∀ z : ℕ, 0 < z → z < m →
      (cnt (q - (z : ZMod n)) ≠ 0 ↔ (z ≤ r + 1 ∨ m ≤ z + r + 1)) := by
    intro z hz0 hzm
    by_cases hS : z ≤ r + 1 ∨ m ≤ z + r + 1
    · simp only [hS, iff_true]
      rcases hS with hS | hS
      · have := hLo (z - 1) (by omega)
        rwa [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel] at this
      · have := hLo (m - z - 1) (by omega)
        have hs := hsym (-(z : ZMod n))
        rw [show q + ((m : ZMod n) - -(z : ZMod n)) = q - ((m - z : ℕ) : ZMod n) by
            rw [Nat.cast_sub hzm.le]; linear_combination hmm,
          show q + -(z : ZMod n) = q - z by ring] at hs
        rw [← hs]
        rwa [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel] at this
    · simp only [hS, iff_false, not_not]
      push Not at hS
      rcases hcase with hc | hc
      · omega
      · exact hSplitL hc z (by omega) (by omega)
  -- so the configuration is invariant under the rotation by `m = n / 2`
  have hhalf : ∀ z : ℕ, 0 < z → z < m → cnt (q + (z : ZMod n) + m) = cnt (q + (z : ZMod n)) := by
    intro z hz0 hzm
    rw [show q + (z : ZMod n) + m = q - ((m - z : ℕ) : ZMod n) by
      rw [Nat.cast_sub hzm.le]; linear_combination hmm]
    have a := hUp z hz0 hzm
    have b := hLow (m - z) (by omega) (by omega)
    have hSS : (z ≤ r + 1 ∨ m ≤ z + r + 1) ↔ (m - z ≤ r + 1 ∨ m ≤ m - z + r + 1) := by
      constructor <;> intro h <;> omega
    have hab := a.trans (hSS.trans b.symm)
    have c1 := h1 (q + (z : ZMod n))
    have c2 := h1 (q - ((m - z : ℕ) : ZMod n))
    by_cases hA : cnt (q + (z : ZMod n)) = 0
    · have hB' : cnt (q - ((m - z : ℕ) : ZMod n)) = 0 := by
        by_contra hB'; exact (hab.mpr hB') hA
      rw [hA, hB']
    · have hB' := hab.mp hA
      omega
  have hrot : ∀ y : ZMod n, cnt (y + m) = cnt y := by
    intro y
    have hyz : y = q + (((y - q).val : ℕ) : ZMod n) := by rw [ZMod.natCast_zmod_val]; ring
    have hzlt := ZMod.val_lt (y - q)
    generalize (y - q).val = z at hyz hzlt
    subst hyz
    rcases Nat.lt_trichotomy z m with hz | hz | hz
    · rcases Nat.eq_zero_or_pos z with h0 | h0
      · subst h0; simp only [Nat.cast_zero, add_zero]; rw [hqm, hq0]
      · exact hhalf z h0 hz
    · subst hz; rw [add_assoc, hmm, add_zero, hqm, hq0]
    · rw [show q + (z : ZMod n) + m = q + ((z - m : ℕ) : ZMod n) by
          rw [Nat.cast_sub hz.le]; linear_combination hmm,
        show q + (z : ZMod n) = q + ((z - m : ℕ) : ZMod n) + m by
          rw [Nat.cast_sub hz.le]; ring]
      exact (hhalf (z - m) (by omega) (by omega)).symm
  have h0 := rotation_eq_zero hc cnt hsum m hrot
  rw [ZMod.natCast_eq_zero_iff] at h0
  exact absurd (Nat.le_of_dvd (by omega) h0) (by omega)

/-- Type B1, blocks of size other than 2, not a single leader: two players never face the same
gap of length 2. -/
theorem playersB1_sym_no_facing (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c : Fin k → ZMod n) (hfree : ∀ x < n, cfgOf c x ≤ 1) (hK : kind n (cfgOf c) = .B1)
    (hL : ((robots n (cfgOf c)).filter (leader n (cfgOf c))).length ≠ 1)
    (h2 : bsize n (cfgOf c) 0 ≠ 2) (j : ℕ) (hj : j < kk n (cfgOf c))
    (hl : link n (cfgOf c) j = false) (hg : gap n (cfgOf c) j = 2)
    (hm : (pj n (cfgOf c) j, outward n (cfgOf c) j) ∈ playersB1 n (cfgOf c))
    (hm' : (pj n (cfgOf c) ((j + 1) % kk n (cfgOf c)),
      outward n (cfgOf c) ((j + 1) % kk n (cfgOf c))) ∈ playersB1 n (cfgOf c)) : False := by
  have hn : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  have hsum : ∑ y : ZMod n, ringCount c y = k := by
    have h := Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ) (t := Finset.univ)
      (fun j _ => Finset.mem_univ (c j))
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  have h1 : ∀ y : ZMod n, ringCount c y ≤ 1 := by
    intro y
    have := hfree y.val (ZMod.val_lt y)
    unfold cfgOf at this
    rwa [ZMod.natCast_zmod_val] at this
  exact b1s_core n k hk hkn hc (ringCount c) hsum (cfgOf c) (fun _ => rfl) h1
    (kk_cfgOf n k hn c hfree) (b1s_kind n (cfgOf c) hK) hL h2 j hj hl hg hm hm'

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
