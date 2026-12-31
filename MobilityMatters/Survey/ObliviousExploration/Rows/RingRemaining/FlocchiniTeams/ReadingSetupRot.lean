module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingBlocks

@[expose] public section

/-!
# Set-Up players commute with rotations

Subtask of hub task 2394 (FlocchiniTeams/Reading.lean, `moveOf_spec`). See the brief.
[Flocchini2013Ring] Algorithmica 65(3) 2013, Section 3: Set-Up types pp.8-9, Tower-Creation p.15.

Proof.  Rotating `g` by `r` (`g' z = g (fw n r z)`) lists the same robots from node `r % n` on:
`occ n g'` mapped by `fw n r` is `occ n g` rotated by `s` (the number of robots below `r % n`), so
robot `j` of `g'` sits on robot `j + s` of `g` (`setupRot_shift`).  Every index quantity of Rules.lean
is periodic mod `kk` (`sRot_*_congr`) and commutes with the shift: gaps, `dmin`, links, runs,
isolated robots, block sizes, first/last robots, views (`setupRot_viewAt`: the occupancy sequences of
`g'` at `x` are those of `g` at `fw n r x`), leaders, leading blocks and the type (`setupRot_kind`).
Each player set is then described as `∃ j < kk, …` (`sRot_mem_*`) and transferred through the
bijection `j ↦ (j + s) % kk` (`sRot_transfer`), with `fw n r` injective on the nodes.  Types A, B2, C:
the maxima/minima (`sRotSA`, `sRotMA`, `sRotB2s`, `sRotB2S`, `sRotB2dm`) are taken over equal sets.  Type D: by
`final_blocks` every block has at least `k / 2 ≥ 9` robots, so every index read in a block lies inside
it.  Type B1: the number of leaders is invariant; with more than one leader two robots on distinct
nodes share a view, so `g` is symmetric (`fb_view_refl`), its axis is unique (`reflection_unique`),
the axis of `g'` is that of `g` moved by `-2r`, and `mirror` commutes with the shift
(`sRot_mirror_rot`); `blocksBetween`, the candidate sets and distances follow.

| Item | Lean | Status | `#print axioms` |
|---|---|---|---|
| Set-Up players commute with rotations | `setupPlayers_rot` | PROVED | propext, Classical.choice, Quot.sound |
| robot indices shift under a rotation | `setupRot_shift` | PROVED | propext, Classical.choice, Quot.sound |
| the Set-Up type is invariant | `setupRot_kind` | PROVED | propext, Classical.choice, Quot.sound |
| type A / B1 / B2 / C / D players | `setupRot_A'`, `setupRot_B1'`, `setupRot_B2'`, `setupRot_C'`, `setupRot_D'` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- Splitting `occ n g` at `ρ`: the occupied nodes below `ρ` (from `List.range ρ`) come first, then the occupied nodes from `ρ` up to `n` (from `List.range' ρ (n - ρ)`). Requires `ρ ≤ n` so that the second interval ends at `n` and the two parts reassemble into `List.range n`. -/
theorem sRot_occ_split (n : ℕ) (g : ℕ → ℕ) (ρ : ℕ) (hρ : ρ ≤ n) :
    occ n g = (List.range ρ).filter (fun x => decide (0 < g x)) ++
      (List.range' ρ (n - ρ)).filter (fun x => decide (0 < g x)) := by
  unfold occ
  rw [← List.filter_append]
  congr 1
  have h := (List.range'_append_1 (s := 0) (m := ρ) (n := n - ρ))
  rw [Nat.zero_add] at h
  rw [List.range_eq_range', List.range_eq_range', h]
  congr 1; omega

/-- The occupied nodes of the rotated occupancy `fun z => g (fw n r z)` (the robot at `x` is seen at node `x - r % n`). The first part lists the original occupied nodes from `r % n` to `n`, shifted back by `r % n`; the second lists those below `r % n`, wrapped by adding `n - r % n`. Requires `0 < n` so that `r % n < n`. -/
theorem sRot_occ_rot (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (hn : 0 < n) :
    occ n (fun z => g (fw n r z)) =
      ((List.range' (r % n) (n - r % n)).filter (fun x => decide (0 < g x))).map (· - r % n) ++
      ((List.range (r % n)).filter (fun x => decide (0 < g x))).map (· + (n - r % n)) := by
  have hρn : r % n < n := Nat.mod_lt _ hn
  unfold occ
  have e : List.range n = List.range (n - r % n) ++ List.range' (n - r % n) (r % n) := by
    have h := (List.range'_append_1 (s := 0) (m := n - r % n) (n := r % n))
    rw [Nat.zero_add] at h
    rw [List.range_eq_range', List.range_eq_range', h]; congr 1; omega
  rw [e, List.filter_append]
  congr 1
  · rw [List.range'_eq_map_range, List.filter_map, List.map_map]
    have : ((· - r % n) ∘ (r % n + ·)) = id := by funext x; simp
    rw [this, List.map_id]
    apply List.filter_congr
    intro x hx
    have hx' := List.mem_range.mp hx
    simp only [Function.comp, fw]
    congr 3
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show x < n by omega), Nat.mod_eq_of_lt (by omega)]
  · rw [List.range'_eq_map_range, List.filter_map]
    have : ((n - r % n + ·) : ℕ → ℕ) = (· + (n - r % n)) := by funext x; omega
    rw [this]
    congr 1
    apply List.filter_congr
    intro x hx
    have hx' := List.mem_range.mp hx
    simp only [Function.comp, fw]
    congr 3
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show x + (n - r % n) < n by omega),
      show r % n + (x + (n - r % n)) = x + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Mapping the occupied nodes of the rotated occupancy back by `fw n r` restores `occ n g`, but rotated by the number of occupied nodes below `r % n`. Requires `0 < n` so that `r % n < n`. -/
theorem sRot_occ_map (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (hn : 0 < n) :
    (occ n (fun z => g (fw n r z))).map (fw n r) =
      (occ n g).rotate ((List.range (r % n)).filter (fun x => decide (0 < g x))).length := by
  have hρn : r % n < n := Nat.mod_lt _ hn
  rw [sRot_occ_rot n g r hn, sRot_occ_split n g (r % n) hρn.le, List.rotate_append_length_eq,
    List.map_append, List.map_map, List.map_map]
  congr 1
  · rw [List.map_congr_left (g := id), List.map_id]
    intro b hb
    have hb1 := List.mem_range'_1.mp (List.mem_filter.mp hb).1
    simp only [Function.comp, fw, id]
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show b - r % n < n by omega),
      show r % n + (b - r % n) = b by omega, Nat.mod_eq_of_lt (by omega)]
  · rw [List.map_congr_left (g := id), List.map_id]
    intro a ha
    have ha1 := List.mem_range.mp (List.mem_filter.mp ha).1
    simp only [Function.comp, fw, id]
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show a + (n - r % n) < n by omega),
      show r % n + (a + (n - r % n)) = a + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Index transfer for a rotated list: if `l'.map f` is `l` rotated by `m`, then the `i`-th entry of `l'` (with default `0`, taken under `f`) is the `((i + m) % l.length)`-th entry of `l` (with the same default). Requires `i < l'.length` so that `i` is a genuine index of `l'`; the lengths of `l` and `l'` are then equal. -/
theorem sRot_getD_rot (l l' : List ℕ) (f : ℕ → ℕ) (m : ℕ) (h : l'.map f = l.rotate m) (i : ℕ)
    (hi : i < l'.length) : f (l'.getD i 0) = l.getD ((i + m) % l.length) 0 := by
  have hlen : l'.length = l.length := by simpa using congrArg List.length h
  have hl : 0 < l.length := by omega
  have := congrArg (fun L => L[i]?) h
  simp only [List.getElem?_map, List.getElem?_rotate (show i < l.length by omega)] at this
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi] at *
  rw [List.getElem?_eq_getElem (Nat.mod_lt _ hl)] at this ⊢
  simp only [Option.map_some, Option.some.injEq] at this
  simpa using this

/-- Rotating the occupancy by `r` (as `fun z => g (fw n r z)`) preserves the number of occupied nodes, and the robot indices shift by a constant `s` (the number of occupied nodes below `r % n`): `fw n r (pj n (rotated) j) = pj n g (j + s)` for every `j`. Requires `0 < n` and `0 < kk n g` (there is at least one occupied node, so indices mod `kk` are meaningful). -/
theorem setupRot_shift (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (hn : 0 < n) (hk : 0 < kk n g) :
    kk n (fun z => g (fw n r z)) = kk n g ∧
      ∃ s, ∀ j, fw n r (pj n (fun z => g (fw n r z)) j) = pj n g (j + s) := by
  have aux := sRot_occ_map n g r hn
  have hK : kk n (fun z => g (fw n r z)) = kk n g := by
    have := congrArg List.length aux
    simpa [kk] using this
  refine ⟨hK, ((List.range (r % n)).filter (fun x => decide (0 < g x))).length, fun j => ?_⟩
  have hk' : 0 < kk n (fun z => g (fw n r z)) := hK ▸ hk
  unfold pj
  refine (sRot_getD_rot _ _ _ _ aux (j % kk n _) (Nat.mod_lt j hk')).trans ?_
  show (occ n g).getD ((j % kk n _ + _) % kk n g) 0 = _
  rw [hK, Nat.mod_add_mod]


/-! ### Periodicity of the robot indices -/

/-- If two Boolean predicates agree on every element of `l`, then `takeWhile` with either predicate scans `l` identically and gives the same prefix. -/
theorem sRot_takeWhile_congr {p q : ℕ → Bool} (l : List ℕ) (h : ∀ x ∈ l, p x = q x) :
    l.takeWhile p = l.takeWhile q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.takeWhile_cons, h a (List.mem_cons_self ..),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- Old name of `exc_pj_congr`, for files outside the scope of hub task 4638. -/
alias sRot_pj_congr := exc_pj_congr

/-- Old name of `exc_link_congr`, for files outside the scope of hub task 4638. -/
alias sRot_link_congr := exc_link_congr

/-- The gap `gap n g a` (the distance from robot `a` to the next robot) depends only on `a` modulo `kk n g`, the number of occupied nodes. -/
theorem sRot_gap_congr (n : ℕ) (g : ℕ → ℕ) (a b : ℕ) (h : a % kk n g = b % kk n g) :
    gap n g a = gap n g b := by
  unfold gap
  rw [exc_pj_congr n g a b h, exc_pj_congr n g (a + 1) (b + 1) (Nat.ModEq.add_right 1 h)]

/-- The forward run `fwdRun n g a` (the number of consecutive links `j, j+1, …` starting at `a`) depends only on `a` modulo `kk n g`. -/
theorem sRot_fwdRun_congr (n : ℕ) (g : ℕ → ℕ) (a b : ℕ) (h : a % kk n g = b % kk n g) :
    fwdRun n g a = fwdRun n g b := by
  unfold fwdRun
  congr 2
  funext t
  exact exc_link_congr n g _ _ (Nat.ModEq.add_right t h)

/-- The backward run `bwdRun n g a` (the number of consecutive links `j-1, j-2, …` ending at `a`) depends only on `a` modulo `kk n g`. -/
theorem sRot_bwdRun_congr (n : ℕ) (g : ℕ → ℕ) (a b : ℕ) (h : a % kk n g = b % kk n g) :
    bwdRun n g a = bwdRun n g b := by
  unfold bwdRun
  congr 1
  apply sRot_takeWhile_congr
  intro t ht
  have ht' := List.mem_range.mp ht
  apply exc_link_congr
  rw [show a + kk n g - 1 - t = a + (kk n g - 1 - t) by omega,
    show b + kk n g - 1 - t = b + (kk n g - 1 - t) by omega]
  exact Nat.ModEq.add_right _ h

/-- The backward run from `a` is a prefix of `List.range (kk n g)`, so its length is at most `kk n g`. -/
theorem sRot_bwdRun_le (n : ℕ) (g : ℕ → ℕ) (a : ℕ) : bwdRun n g a ≤ kk n g := by
  unfold bwdRun
  exact (List.takeWhile_prefix _).length_le.trans (by simp)

/-- The forward run from `a` is a prefix of `List.range (kk n g)`, so its length is at most `kk n g`. -/
theorem sRot_fwdRun_le (n : ℕ) (g : ℕ → ℕ) (a : ℕ) : fwdRun n g a ≤ kk n g := by
  unfold fwdRun
  exact (List.takeWhile_prefix _).length_le.trans (by simp)

/-- Whether robot `a` is `isolated` (linked neither to the next nor to the previous robot) depends only on `a` modulo `kk n g`. -/
theorem sRot_isolated_congr (n : ℕ) (g : ℕ → ℕ) (a b : ℕ) (h : a % kk n g = b % kk n g) :
    isolated n g a = isolated n g b := by
  unfold isolated
  rw [exc_link_congr n g a b h, exc_link_congr n g (a + kk n g - 1) (b + kk n g - 1)]
  rcases Nat.eq_zero_or_pos (kk n g) with h0 | h0
  · simp [h0] at h ⊢; omega
  rw [show a + kk n g - 1 = a + (kk n g - 1) by omega, show b + kk n g - 1 = b + (kk n g - 1) by omega]
  exact Nat.ModEq.add_right _ h

/-- The block size `bsize n g a = bwdRun n g a + fwdRun n g a + 1` depends only on `a` modulo `kk n g`, the number of occupied nodes: if `a % kk n g = b % kk n g`, then `bsize n g a = bsize n g b`, because both the backward and forward runs are periodic mod `kk n g`. -/
theorem sRot_bsize_congr (n : ℕ) (g : ℕ → ℕ) (a b : ℕ) (h : a % kk n g = b % kk n g) :
    bsize n g a = bsize n g b := by
  unfold bsize; rw [sRot_bwdRun_congr n g a b h, sRot_fwdRun_congr n g a b h]

/-- The first robot of the block of robot `a`, `firstOf n g a = (a + kk n g - bwdRun n g a) % kk n g`, depends only on `a` modulo `kk n g`: if `a % kk n g = b % kk n g`, then `firstOf n g a = firstOf n g b`, using periodicity of `bwdRun`. -/
theorem sRot_firstOf_congr (n : ℕ) (g : ℕ → ℕ) (a b : ℕ) (h : a % kk n g = b % kk n g) :
    firstOf n g a = firstOf n g b := by
  unfold firstOf
  rw [sRot_bwdRun_congr n g a b h]
  have := sRot_bwdRun_le n g b
  rw [show a + kk n g - bwdRun n g b = a + (kk n g - bwdRun n g b) by omega,
    show b + kk n g - bwdRun n g b = b + (kk n g - bwdRun n g b) by omega]
  exact Nat.ModEq.add_right _ h

/-- The last robot of the block of robot `a`, `lastOf n g a = (a + fwdRun n g a) % kk n g`, depends only on `a` modulo `kk n g`: if `a % kk n g = b % kk n g`, then `lastOf n g a = lastOf n g b`, using periodicity of `fwdRun`. -/
theorem sRot_lastOf_congr (n : ℕ) (g : ℕ → ℕ) (a b : ℕ) (h : a % kk n g = b % kk n g) :
    lastOf n g a = lastOf n g b := by
  unfold lastOf
  rw [sRot_fwdRun_congr n g a b h]
  exact Nat.ModEq.add_right _ h

/-- The view `rview n g a = viewAt n g (pj n g a)` of robot `a` depends only on `a` modulo `kk n g`: if `a % kk n g = b % kk n g`, then `rview n g a = rview n g b`, because `pj` is periodic mod `kk n g`. -/
theorem sRot_rview_congr (n : ℕ) (g : ℕ → ℕ) (a b : ℕ) (h : a % kk n g = b % kk n g) :
    rview n g a = rview n g b := by unfold rview; rw [exc_pj_congr n g a b h]

/-- Whether robot `a` is a `leader` (its view is lexicographically maximal among the views of the `kk n g` robots) depends only on `a` modulo `kk n g`: if `a % kk n g = b % kk n g`, then `leader n g a = leader n g b`, using periodicity of `rview`. -/
theorem sRot_leader_congr (n : ℕ) (g : ℕ → ℕ) (a b : ℕ) (h : a % kk n g = b % kk n g) :
    leader n g a = leader n g b := by unfold leader; rw [sRot_rview_congr n g a b h]

/-- Whether the block of robot `a` is `leading` (it contains a non-isolated leader) depends only on `a` modulo `kk n g`: if `a % kk n g = b % kk n g`, then `leading n g a = leading n g b`, using periodicity of `firstOf`. -/
theorem sRot_leading_congr (n : ℕ) (g : ℕ → ℕ) (a b : ℕ) (h : a % kk n g = b % kk n g) :
    leading n g a = leading n g b := by unfold leading; rw [sRot_firstOf_congr n g a b h]

/-! ### Reindexing the robots -/

/-- For `0 < K` and `j < K`, the shift map `j' ↦ (j' + s) % K` is surjective onto `j` from indices below `K`: there is `j' < K` with `(j' + s) % K = j` (take `j' = (j + (K - s % K)) % K`). -/
theorem sRot_shift_surj (K s j : ℕ) (hK : 0 < K) (hj : j < K) : ∃ j' < K, (j' + s) % K = j := by
  refine ⟨(j + (K - s % K)) % K, Nat.mod_lt _ hK, ?_⟩
  have h1 := Nat.mod_add_div s K
  have h2 := Nat.mod_lt s hK
  rw [Nat.mod_add_mod]
  rw [show j + (K - s % K) + s = j + K * (1 + s / K) by rw [Nat.mul_add, Nat.mul_one]; omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

/-- If `P` is periodic mod `K` (`hP`: `a % K = b % K` implies `P a ↔ P b`) and `0 < K`, then existence of `j < K` with `P (j + s)` is equivalent to existence of `j < K` with `P j`: shifting the index by `s` permutes the residues mod `K`. -/
theorem sRot_ex_shift (K s : ℕ) (hK : 0 < K) (P : ℕ → Prop)
    (hP : ∀ a b, a % K = b % K → (P a ↔ P b)) : (∃ j < K, P (j + s)) ↔ ∃ j < K, P j := by
  constructor
  · rintro ⟨j, -, hj⟩
    exact ⟨(j + s) % K, Nat.mod_lt _ hK, (hP _ _ (Nat.mod_mod _ _)).2 hj⟩
  · rintro ⟨j, hj, hP'⟩
    obtain ⟨j', hj', e⟩ := sRot_shift_surj K s j hK hj
    exact ⟨j', hj', (hP _ _ (by rw [e, Nat.mod_eq_of_lt hj])).2 hP'⟩

/-- If `f` is periodic mod `K` (`hf`: `a % K = b % K` implies `f a = f b`) and `0 < K`, then scanning `List.range K` for `f (j + s)` gives the same result as scanning for `f j`: the shift by `s` permutes the residues mod `K`. -/
theorem sRot_any_shift (K s : ℕ) (hK : 0 < K) (f : ℕ → Bool)
    (hf : ∀ a b, a % K = b % K → f a = f b) :
    (List.range K).any (fun j => f (j + s)) = (List.range K).any f := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  exact sRot_ex_shift K s hK (fun j => f j = true) (fun a b h => by rw [hf a b h])

/-- If `f` is periodic mod `K` (`hf`: `a % K = b % K` implies `f a = f b`) and `0 < K`, then `f (j + s)` holds for all `j < K` exactly when `f j` holds for all `j < K`: the shift by `s` permutes the residues mod `K`. -/
theorem sRot_all_shift (K s : ℕ) (hK : 0 < K) (f : ℕ → Bool)
    (hf : ∀ a b, a % K = b % K → f a = f b) :
    (List.range K).all (fun j => f (j + s)) = (List.range K).all f := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h j hj
    obtain ⟨j', hj', e⟩ := sRot_shift_surj K s j hK hj
    rw [hf j (j' + s) (by rw [e, Nat.mod_eq_of_lt hj])]
    exact h j' hj'
  · intro h j _
    rw [hf (j + s) ((j + s) % K) (Nat.mod_mod _ _).symm]
    exact h _ (Nat.mod_lt _ hK)

/-- `d ≤ l.foldr min c` holds exactly when `d ≤ c` and `d ≤ x` for every `x ∈ l`: the right fold of `min` starting from `c` is bounded below by `d` precisely when the seed and every element are. -/
theorem sRot_le_foldr_min (c d : ℕ) (l : List ℕ) : d ≤ l.foldr min c ↔ d ≤ c ∧ ∀ x ∈ l, d ≤ x := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.foldr_cons, le_min_iff, ih, List.mem_cons, forall_eq_or_imp]; tauto

/-- `l.foldr max c ≤ d` holds exactly when `c ≤ d` and `x ≤ d` for every `x ∈ l`: the right fold of `max` starting from `c` is bounded above by `d` precisely when the seed and every element are. -/
theorem sRot_foldr_max_le (c d : ℕ) (l : List ℕ) : l.foldr max c ≤ d ↔ c ≤ d ∧ ∀ x ∈ l, x ≤ d := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.foldr_cons, max_le_iff, ih, List.mem_cons, forall_eq_or_imp]; tauto

/-- The right fold of `min` with seed `c` depends only on the set of elements of the list: if `l` and `l'` have the same members (`h`), then `l.foldr min c = l'.foldr min c`. The order and multiplicity of the elements do not matter. -/
theorem sRot_foldr_min_eq (c : ℕ) (l l' : List ℕ) (h : ∀ x, x ∈ l ↔ x ∈ l') :
    l.foldr min c = l'.foldr min c := by
  apply le_antisymm
  · have := (sRot_le_foldr_min c _ l).1 le_rfl
    exact (sRot_le_foldr_min c _ l').2 ⟨this.1, fun x hx => this.2 x ((h x).2 hx)⟩
  · have := (sRot_le_foldr_min c _ l').1 le_rfl
    exact (sRot_le_foldr_min c _ l).2 ⟨this.1, fun x hx => this.2 x ((h x).1 hx)⟩

/-- The right fold of `max` with seed `c` depends only on the set of elements of the list: if `l` and `l'` have the same members (`h`), then `l.foldr max c = l'.foldr max c`. The order and multiplicity of the elements do not matter. -/
theorem sRot_foldr_max_eq (c : ℕ) (l l' : List ℕ) (h : ∀ x, x ∈ l ↔ x ∈ l') :
    l.foldr max c = l'.foldr max c := by
  apply le_antisymm
  · have := (sRot_foldr_max_le c _ l').1 le_rfl
    exact (sRot_foldr_max_le c _ l).2 ⟨this.1, fun x hx => this.2 x ((h x).1 hx)⟩
  · have := (sRot_foldr_max_le c _ l).1 le_rfl
    exact (sRot_foldr_max_le c _ l').2 ⟨this.1, fun x hx => this.2 x ((h x).2 hx)⟩

/-! ### Casts -/

/-- Stepping forward `t` steps from node `x` on the ring of size `n`, `fw n x t = (x + t) % n`, becomes addition in `ZMod n`: its cast is `(x : ZMod n) + t`. Requires `NeZero n` so that `ZMod n` is the ring of residues mod `n`. -/
theorem sRot_fw_cast (n : ℕ) [NeZero n] (x t : ℕ) : ((fw n x t : ℕ) : ZMod n) = (x : ZMod n) + t := by
  rw [fb_fw_cast, ZMod.natCast_zmod_val]

/-- Stepping backward `t` steps from node `x` on the ring of size `n`, `bw n x t`, becomes subtraction in `ZMod n`: its cast is `(x : ZMod n) - t`. Requires `NeZero n` so that `ZMod n` is the ring of residues mod `n`. -/
theorem sRot_bw_cast (n : ℕ) [NeZero n] (x t : ℕ) : ((bw n x t : ℕ) : ZMod n) = (x : ZMod n) - t := by
  have : bw n x t = bw n x (t % n) := by unfold bw; rw [Nat.mod_mod]
  rw [this, fb_bw_cast n x _ (Nat.mod_lt _ (NeZero.pos n)), ZMod.natCast_zmod_val, ZMod.natCast_mod]

/-- The forward distance from node `b` to node `a` on the ring of size `n`, `(a + n - b) % n`, is the canonical representative in `0, …, n - 1` of `(a : ZMod n) - b` in `ZMod n`. Requires `NeZero n` and `b < n` (so the natural-number subtraction `a + n - b` is genuine). -/
theorem sRot_dist_cast (n : ℕ) [NeZero n] (a b : ℕ) (hb : b < n) :
    (a + n - b) % n = ((a : ZMod n) - b).val := by
  rw [← ZMod.val_natCast, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]

/-- Stepping forward lands on a genuine node of the ring: `fw n x t = (x + t) % n` is always `< n`. Requires `NeZero n` so that the modulus is positive. -/
theorem sRot_fw_lt (n : ℕ) [NeZero n] (x t : ℕ) : fw n x t < n := Nat.mod_lt _ (NeZero.pos n)

/-- Stepping backward lands on a genuine node of the ring: `bw n x t` is always `< n`. Requires `NeZero n` so that the modulus is positive. -/
theorem sRot_bw_lt (n : ℕ) [NeZero n] (x t : ℕ) : bw n x t < n := Nat.mod_lt _ (NeZero.pos n)

/-- Stepping forward by `r` is injective on genuine nodes: if `a, b < n` and `fw n r a = fw n r b`, then `a = b`. The hypotheses `ha` and `hb` are needed to lift equality in `ZMod n` back to equality of the representatives. -/
theorem sRot_fw_inj (n : ℕ) [NeZero n] (r a b : ℕ) (ha : a < n) (hb : b < n)
    (h : fw n r a = fw n r b) : a = b := by
  have := congrArg (fun v : ℕ => (v : ZMod n)) h
  simp only [sRot_fw_cast] at this
  exact eq_of_cast_eq ha hb (add_left_cancel this)

/-- Forward steps compose: stepping forward `t` from `a` and then `r` from the result is the same as stepping forward `r` from `a` and then `t` (equivalently, `fw n r (fw n a t) = fw n (fw n r a) t`). Requires `NeZero n` so that both sides are genuine nodes and can be compared in `ZMod n`. -/
theorem sRot_rot_fw (n : ℕ) [NeZero n] (r a t : ℕ) : fw n r (fw n a t) = fw n (fw n r a) t := by
  apply eq_of_cast_eq (sRot_fw_lt n _ _) (sRot_fw_lt n _ _)
  simp only [sRot_fw_cast]; ring

/-- A forward step after a backward step commutes with the order of the steps: `fw n r (bw n a t) = bw n (fw n r a) t`. Requires `NeZero n` so that both sides are genuine nodes and can be compared in `ZMod n`. -/
theorem sRot_rot_bw (n : ℕ) [NeZero n] (r a t : ℕ) : fw n r (bw n a t) = bw n (fw n r a) t := by
  apply eq_of_cast_eq (sRot_fw_lt n _ _) (sRot_bw_lt n _ _)
  simp only [sRot_fw_cast, sRot_bw_cast]; ring

/-! ### Index lemmas -/

/-- The view at a node is unchanged by rotating the occupancy: for the rotated occupancy `fun z => g (fw n r z)`, the view at `x` equals the view of `g` at the corresponding node `fw n r x`, because the forward and backward occupancy sequences (`seqF`, `seqB`) are carried along by the rotation. Requires `0 < n` so that `fw n r` is a rotation of the ring. -/
theorem setupRot_viewAt (n : ℕ) (g : ℕ → ℕ) (r x : ℕ) (hn : 0 < n) :
    viewAt n (fun z => g (fw n r z)) x = viewAt n g (fw n r x) := by
  have : NeZero n := ⟨by omega⟩
  unfold viewAt seqF seqB
  simp only [sRot_rot_fw, sRot_rot_bw]

/-- The gap between consecutive robots is preserved by a rotation, with indices shifted by `s`: `gap n (fun z => g (fw n r z)) j = gap n g (j + s)`. Here `s` is the shift from `hS`, which says robot `j` of the rotated occupancy sits at robot `j + s` of `g` (after applying `fw n r`), and `hK` says the rotation preserves the number `kk` of occupied nodes. Requires `0 < n` and `0 < kk n g` so that robot indices and gaps are meaningful. -/
theorem setupRot_gap (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (hn : 0 < n) (hk : 0 < kk n g)
    (hK : kk n (fun z => g (fw n r z)) = kk n g) (s : ℕ)
    (hS : ∀ j, fw n r (pj n (fun z => g (fw n r z)) j) = pj n g (j + s)) (j : ℕ) :
    gap n (fun z => g (fw n r z)) j = gap n g (j + s) := by
  have : NeZero n := ⟨by omega⟩
  have hk' : 0 < kk n (fun z => g (fw n r z)) := hK ▸ hk
  unfold gap
  rw [sRot_dist_cast n _ _ (pj_occupied n _ hk' j).1, sRot_dist_cast n _ _ (pj_occupied n g hk _).1]
  congr 1
  rw [show j + s + 1 = (j + 1) + s by omega, ← hS, ← hS, sRot_fw_cast, sRot_fw_cast]; ring

/-- The interdistance `dmin` — the minimum of `gap n g j` over all robot indices `j < kk n g` (folded with `min`, defaulting to `n`) — is unchanged by rotating the occupancy by `r`. The rotation preserves `kk` (`hK`), and `hS` shifts every gap by the same `s` (`setupRot_gap`), so the rotated occupancy has the same multiset of gaps. Requires `0 < n` and `0 < kk n g` so that the gaps are meaningful. -/
theorem setupRot_dmin (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (hn : 0 < n) (hk : 0 < kk n g)
    (hK : kk n (fun z => g (fw n r z)) = kk n g) (s : ℕ)
    (hS : ∀ j, fw n r (pj n (fun z => g (fw n r z)) j) = pj n g (j + s)) :
    dmin n (fun z => g (fw n r z)) = dmin n g := by
  unfold dmin
  apply sRot_foldr_min_eq
  intro v
  simp only [List.mem_map, List.mem_range, hK, setupRot_gap n g r hn hk hK s hS]
  exact sRot_ex_shift _ s hk (fun j => gap n g j = v)
    (fun a b h => by rw [sRot_gap_congr n g a b h])

/-- `link n g j` says robot `j` is linked to the next robot, i.e. `gap n g j = dmin n g`. Under a rotation the gap and `dmin` both transfer with the index shift `s` (`setupRot_gap`, `setupRot_dmin`), so link status is preserved at `j + s`. Requires `0 < n` and `0 < kk n g` (`hK` and `hS` as in `setupRot_gap`). -/
theorem setupRot_link (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (hn : 0 < n) (hk : 0 < kk n g)
    (hK : kk n (fun z => g (fw n r z)) = kk n g) (s : ℕ)
    (hS : ∀ j, fw n r (pj n (fun z => g (fw n r z)) j) = pj n g (j + s)) (j : ℕ) :
    link n (fun z => g (fw n r z)) j = link n g (j + s) := by
  unfold link; rw [setupRot_gap n g r hn hk hK s hS, setupRot_dmin n g r hn hk hK s hS]

/-- `isolated n g j` says robot `j` is linked to neither neighbour: `!link n g j && !link n g (j + kk n g - 1)`. Both links transfer under a rotation with index shift `s` (`setupRot_link`), and `j + kk n g - 1 + s = (j + s) + kk n g - 1`, so isolated status is preserved at `j + s`. Requires `0 < n` and `0 < kk n g` (`hK` and `hS` as in `setupRot_link`). -/
theorem setupRot_isolated (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (hn : 0 < n) (hk : 0 < kk n g)
    (hK : kk n (fun z => g (fw n r z)) = kk n g) (s : ℕ)
    (hS : ∀ j, fw n r (pj n (fun z => g (fw n r z)) j) = pj n g (j + s)) (j : ℕ) :
    isolated n (fun z => g (fw n r z)) j = isolated n g (j + s) := by
  unfold isolated
  rw [setupRot_link n g r hn hk hK s hS, setupRot_link n g r hn hk hK s hS, hK,
    show j + kk n g - 1 + s = j + s + kk n g - 1 by omega]

/-- `fwdRun n g j` counts the consecutive linked steps `j, j+1, …` starting at `j`. Each link in the scan transfers under a rotation with index shift `s` (`setupRot_link`), and the scan length `kk` is preserved (`hK`), so the forward run at `j` for the rotated occupancy equals that at `j + s` for `g`. Requires `0 < n` and `0 < kk n g`. -/
theorem setupRot_fwdRun (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (hn : 0 < n) (hk : 0 < kk n g)
    (hK : kk n (fun z => g (fw n r z)) = kk n g) (s : ℕ)
    (hS : ∀ j, fw n r (pj n (fun z => g (fw n r z)) j) = pj n g (j + s)) (j : ℕ) :
    fwdRun n (fun z => g (fw n r z)) j = fwdRun n g (j + s) := by
  unfold fwdRun
  rw [hK]
  congr 2
  funext t
  rw [setupRot_link n g r hn hk hK s hS, show j + t + s = j + s + t by omega]

/-- `bwdRun n g j` counts the consecutive linked steps `j-1, j-2, …` ending at `j` (scanned via `link n g (j + kk n g - 1 - t)`). Each link transfers under a rotation with index shift `s` (`setupRot_link`), and the scan length `kk` is preserved (`hK`), so the backward run at `j` for the rotated occupancy equals that at `j + s` for `g`. Requires `0 < n` and `0 < kk n g`. -/
theorem setupRot_bwdRun (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (hn : 0 < n) (hk : 0 < kk n g)
    (hK : kk n (fun z => g (fw n r z)) = kk n g) (s : ℕ)
    (hS : ∀ j, fw n r (pj n (fun z => g (fw n r z)) j) = pj n g (j + s)) (j : ℕ) :
    bwdRun n (fun z => g (fw n r z)) j = bwdRun n g (j + s) := by
  unfold bwdRun
  rw [hK]
  congr 1
  apply sRot_takeWhile_congr
  intro t ht
  have := List.mem_range.mp ht
  rw [setupRot_link n g r hn hk hK s hS, show j + kk n g - 1 - t + s = j + s + kk n g - 1 - t by omega]

/-- `bsize n g j = bwdRun n g j + fwdRun n g j + 1` is the size of the block containing robot `j`. Both runs transfer under a rotation with index shift `s` (`setupRot_bwdRun`, `setupRot_fwdRun`), so block size is preserved at `j + s`. Requires `0 < n` and `0 < kk n g` (`hK` and `hS` as in the run lemmas). -/
theorem setupRot_bsize (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (hn : 0 < n) (hk : 0 < kk n g)
    (hK : kk n (fun z => g (fw n r z)) = kk n g) (s : ℕ)
    (hS : ∀ j, fw n r (pj n (fun z => g (fw n r z)) j) = pj n g (j + s)) (j : ℕ) :
    bsize n (fun z => g (fw n r z)) j = bsize n g (j + s) := by
  unfold bsize; rw [setupRot_bwdRun n g r hn hk hK s hS, setupRot_fwdRun n g r hn hk hK s hS]

/-- `firstOf n g j = (j + kk n g - bwdRun n g j) % kk n g` is the index of the first robot of the block containing `j`. The backward run transfers with index shift `s` (`setupRot_bwdRun`) and `kk` is preserved (`hK`), so shifting the rotated first robot by `s` and reducing mod `kk` gives `firstOf n g (j + s)`. Requires `0 < n` and `0 < kk n g`. -/
theorem setupRot_firstOf (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (hn : 0 < n) (hk : 0 < kk n g)
    (hK : kk n (fun z => g (fw n r z)) = kk n g) (s : ℕ)
    (hS : ∀ j, fw n r (pj n (fun z => g (fw n r z)) j) = pj n g (j + s)) (j : ℕ) :
    (firstOf n (fun z => g (fw n r z)) j + s) % kk n g = firstOf n g (j + s) := by
  unfold firstOf
  rw [setupRot_bwdRun n g r hn hk hK s hS, hK, Nat.mod_add_mod]
  have := sRot_bwdRun_le n g (j + s)
  congr 1; omega

/-- `lastOf n g j = (j + fwdRun n g j) % kk n g` is the index of the last robot of the block containing `j`. The forward run transfers with index shift `s` (`setupRot_fwdRun`) and `kk` is preserved (`hK`), so shifting the rotated last robot by `s` and reducing mod `kk` gives `lastOf n g (j + s)`. Requires `0 < n` and `0 < kk n g`. -/
theorem setupRot_lastOf (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (hn : 0 < n) (hk : 0 < kk n g)
    (hK : kk n (fun z => g (fw n r z)) = kk n g) (s : ℕ)
    (hS : ∀ j, fw n r (pj n (fun z => g (fw n r z)) j) = pj n g (j + s)) (j : ℕ) :
    (lastOf n (fun z => g (fw n r z)) j + s) % kk n g = lastOf n g (j + s) := by
  unfold lastOf
  rw [setupRot_fwdRun n g r hn hk hK s hS, hK, Nat.mod_add_mod]
  congr 1; omega

/-- `rview n g j` is the view at robot `j`'s node, `viewAt n g (pj n g j)`. Rotating the occupancy moves the view at `x` to `fw n r x` (`setupRot_viewAt`), and `hS` says robot `j` of the rotated occupancy sits at robot `j + s` of `g` after that rotation, so the views agree at the shifted index. The hypotheses `_hk` and `_hK` are unused: only `hn` and `hS` are needed. -/
theorem setupRot_rview (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (hn : 0 < n) (_hk : 0 < kk n g)
    (_hK : kk n (fun z => g (fw n r z)) = kk n g) (s : ℕ)
    (hS : ∀ j, fw n r (pj n (fun z => g (fw n r z)) j) = pj n g (j + s)) (j : ℕ) :
    rview n (fun z => g (fw n r z)) j = rview n g (j + s) := by
  unfold rview; rw [setupRot_viewAt n g r _ hn, hS]

/-- `leader n g j` says every robot's view is lexicographically at most `j`'s view (`(List.range (kk n g)).all fun j' => lexLe (rview n g j') (rview n g j)`), i.e. `j` has a maximal view. Views transfer with index shift `s` (`setupRot_rview`) and the scanned range `kk` is preserved (`hK`), so leadership is preserved at `j + s`. Requires `0 < n` and `0 < kk n g`. -/
theorem setupRot_leader (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (hn : 0 < n) (hk : 0 < kk n g)
    (hK : kk n (fun z => g (fw n r z)) = kk n g) (s : ℕ)
    (hS : ∀ j, fw n r (pj n (fun z => g (fw n r z)) j) = pj n g (j + s)) (j : ℕ) :
    leader n (fun z => g (fw n r z)) j = leader n g (j + s) := by
  unfold leader
  rw [hK]
  simp only [setupRot_rview n g r hn hk hK s hS]
  exact sRot_all_shift _ s hk (fun j' => lexLe (rview n g j') (rview n g (j + s)))
    (fun a b h => by simp only [sRot_rview_congr n g a b h])

/-- `firstOf` is a residue modulo `kk`, hence strictly below `kk`: for the rotated occupancy this follows from `Nat.mod_lt` with the preserved bound `hK ▸ hk`. The hypotheses `_hn` and `_hS` are unused; only `hk` (via `hK`) is needed. -/
theorem setupRot_firstOf_lt (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (_hn : 0 < n) (hk : 0 < kk n g)
    (hK : kk n (fun z => g (fw n r z)) = kk n g) (s : ℕ)
    (_hS : ∀ j, fw n r (pj n (fun z => g (fw n r z)) j) = pj n g (j + s)) (j : ℕ) : firstOf n (fun z => g (fw n r z)) j < kk n g := by
  rw [← hK]; exact Nat.mod_lt _ (hK ▸ hk)

/-- Pure arithmetic injectivity of the shift modulo `K`: if `a, b < K` and `(a + s) % K = (b + s) % K`, then `a = b`. The shift `s` cancels (modular addition is cancellative), and the bounds `ha`, `hb` turn the residues back into `a` and `b` themselves. -/
theorem sRot_mod_inj (K s a b : ℕ) (ha : a < K) (hb : b < K) (h : (a + s) % K = (b + s) % K) :
    a = b := by
  have := Nat.ModEq.add_right_cancel' s h
  rwa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-- `leading` of the rotated occupancy at `j` equals `leading` of `g` at the shifted index `j + s`: the block of `j` contains a non-isolated leader iff the shifted block does, since `firstOf`, `isolated` and `leader` all transfer under the rotation (`setupRot_firstOf`, `setupRot_isolated`, `setupRot_leader`), and shifting by `s` permutes `List.range (kk n g)`. Requires `0 < n` and `0 < kk n g`, with `hK` preserving `kk` and `hS` saying robot `j` of the rotated occupancy sits at robot `j + s` of `g` after `fw n r`. -/
theorem setupRot_leading (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (hn : 0 < n) (hk : 0 < kk n g)
    (hK : kk n (fun z => g (fw n r z)) = kk n g) (s : ℕ)
    (hS : ∀ j, fw n r (pj n (fun z => g (fw n r z)) j) = pj n g (j + s)) (j : ℕ) :
    leading n (fun z => g (fw n r z)) j = leading n g (j + s) := by
  unfold leading
  rw [hK]
  have e : ∀ j', (firstOf n (fun z => g (fw n r z)) j' == firstOf n (fun z => g (fw n r z)) j && !isolated n (fun z => g (fw n r z)) j' && leader n (fun z => g (fw n r z)) j') =
      (firstOf n g (j' + s) == firstOf n g (j + s) && !isolated n g (j' + s) && leader n g (j' + s)) := by
    intro j'
    rw [setupRot_isolated n g r hn hk hK s hS, setupRot_leader n g r hn hk hK s hS, ← setupRot_firstOf n g r hn hk hK s hS j',
      ← setupRot_firstOf n g r hn hk hK s hS j]
    congr 2
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact ⟨fun h => by rw [h], fun h => sRot_mod_inj _ s _ _ (setupRot_firstOf_lt n g r hn hk hK s hS j')
      (setupRot_firstOf_lt n g r hn hk hK s hS j) h⟩
  simp only [e]
  exact sRot_any_shift _ s hk (fun j' => firstOf n g j' == firstOf n g (j + s) && !isolated n g j' &&
    leader n g j') (fun a b h => by
      simp only [sRot_firstOf_congr n g a b h, sRot_isolated_congr n g a b h, sRot_leader_congr n g a b h])

/-- The Set-Up `kind` of the rotated occupancy equals that of `g`: every test in `kind` — presence of an isolated robot, presence of a non-leading robot, uniformity of block sizes, and the interdistance `dmin` — transfers under the rotation with index shift `s` (`setupRot_isolated`, `setupRot_leading`, `setupRot_bsize`, `setupRot_dmin`), and shifting by `s` permutes `List.range (kk n g)`. Requires `0 < n` and `0 < kk n g`, with `hK` preserving `kk` and `hS` as in `setupRot_leading`. -/
theorem setupRot_kind (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (hn : 0 < n) (hk : 0 < kk n g)
    (hK : kk n (fun z => g (fw n r z)) = kk n g) (s : ℕ)
    (hS : ∀ j, fw n r (pj n (fun z => g (fw n r z)) j) = pj n g (j + s)) :
    kind n (fun z => g (fw n r z)) = kind n g := by
  unfold kind robots
  rw [hK]
  have e1 : (List.range (kk n g)).any (isolated n (fun z => g (fw n r z))) = (List.range (kk n g)).any (isolated n g) := by
    rw [show isolated n (fun z => g (fw n r z)) = fun j => isolated n g (j + s) from funext (setupRot_isolated n g r hn hk hK s hS)]
    exact sRot_any_shift _ s hk _ (sRot_isolated_congr n g)
  have e2 : (List.range (kk n g)).any (fun j => !leading n (fun z => g (fw n r z)) j) =
      (List.range (kk n g)).any (fun j => !leading n g j) := by
    simp only [setupRot_leading n g r hn hk hK s hS]
    exact sRot_any_shift _ s hk (fun j => !leading n g j)
      (fun a b h => by simp only [sRot_leading_congr n g a b h])
  have e3 : (List.range (kk n g)).all (fun j => bsize n (fun z => g (fw n r z)) j == bsize n (fun z => g (fw n r z)) 0) =
      (List.range (kk n g)).all (fun j => bsize n g j == bsize n g 0) := by
    simp only [setupRot_bsize n g r hn hk hK s hS, Nat.zero_add]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
    constructor
    · intro h j hj
      obtain ⟨j', hj', e⟩ := sRot_shift_surj _ s j hk hj
      obtain ⟨j0, hj0, e0⟩ := sRot_shift_surj _ s 0 hk hk
      rw [sRot_bsize_congr n g j (j' + s) (by rw [e, Nat.mod_eq_of_lt hj]), h j' hj',
        sRot_bsize_congr n g 0 (j0 + s) (by rw [e0, Nat.zero_mod]), h j0 hj0]
    · intro h j hj
      rw [sRot_bsize_congr n g (j + s) ((j + s) % kk n g) (Nat.mod_mod _ _).symm,
        h _ (Nat.mod_lt _ hk), sRot_bsize_congr n g s (s % kk n g) (Nat.mod_mod _ _).symm,
        h _ (Nat.mod_lt _ hk)]
  rw [e1, e2, e3, setupRot_dmin n g r hn hk hK s hS]


/-! ### Transfer of player sets -/

/-- Transfer of an existential over a bounded range under a shift: if `0 < K`, `Q'` agrees with `Q` shifted by `s` on every `j < K` (`hQ`), and `Q` is periodic mod `K` (`hper`), then some `j < K` satisfies `Q'` iff some `j < K` satisfies `Q`, because shifting by `s` permutes the residues mod `K` (`sRot_ex_shift`). -/
theorem sRot_transfer (K s : ℕ) (hK : 0 < K) (Q' Q : ℕ → Prop) (hQ : ∀ j < K, (Q' j ↔ Q (j + s)))
    (hper : ∀ a b, a % K = b % K → (Q a ↔ Q b)) : (∃ j < K, Q' j) ↔ ∃ j < K, Q j := by
  rw [← sRot_ex_shift K s hK Q hper]
  exact ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, (hQ j hj).1 h⟩, fun ⟨j, hj, h⟩ => ⟨j, hj, (hQ j hj).2 h⟩⟩

/-- Transfer of a universal statement over a bounded range under a shift: if `0 < K`, `Q'` agrees with `Q` shifted by `s` on every `j < K` (`hQ`), and `Q` is periodic mod `K` (`hper`), then `Q'` holds for all `j < K` iff `Q` holds for all `j < K`. This is `sRot_transfer` applied to the negations. -/
theorem sRot_all_transfer (K s : ℕ) (hK : 0 < K) (Q' Q : ℕ → Prop) (hQ : ∀ j < K, (Q' j ↔ Q (j + s)))
    (hper : ∀ a b, a % K = b % K → (Q a ↔ Q b)) : (∀ j < K, Q' j) ↔ ∀ j < K, Q j := by
  have := sRot_transfer K s hK (fun j => ¬ Q' j) (fun j => ¬ Q j)
    (fun j hj => not_congr (hQ j hj)) (fun a b h => not_congr (hper a b h))
  constructor
  · intro h j hj
    by_contra hc
    obtain ⟨j', hj', h'⟩ := this.2 ⟨j, hj, hc⟩
    exact h' (h j' hj')
  · intro h j hj
    by_contra hc
    obtain ⟨j', hj', h'⟩ := this.1 ⟨j, hj, hc⟩
    exact h' (h j' hj')

/-- Stepping forward by `r` is injective on genuine nodes of the ring of size `n`: for `a, b < n`, `fw n r a = fw n r b` iff `a = b` (`sRot_fw_inj`, and the converse by rewriting). Requires `NeZero n` so that the forward steps are genuine ring positions. -/
theorem sRot_fw_iff (n : ℕ) [NeZero n] (r a b : ℕ) (ha : a < n) (hb : b < n) :
    fw n r a = fw n r b ↔ a = b := ⟨sRot_fw_inj n r a b ha hb, fun h => h ▸ rfl⟩

/-- The node `pj n (fun z => g (fw n r z)) j` of robot `j` of the rotated occupancy is a genuine node of the ring (`< n`): it is an occupied node, hence in `occ`, once `kk` of the rotated occupancy is positive, which `hK` and `hk` give. The hypotheses `_hn` and `_hS` are unused. -/
theorem sRot_pj_lt (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (_hn : 0 < n) (hk : 0 < kk n g)
    (hK : kk n (fun z => g (fw n r z)) = kk n g) (s : ℕ)
    (_hS : ∀ j, fw n r (pj n (fun z => g (fw n r z)) j) = pj n g (j + s)) (j : ℕ) : pj n (fun z => g (fw n r z)) j < n :=
  (pj_occupied n _ (hK ▸ hk) j).1

/-- The inward destination `inward n g a` — one step from `pj n g a`, forward if `link n g a` and backward otherwise — depends only on `a` modulo `kk n g`: if `a % kk n g = b % kk n g`, then `inward n g a = inward n g b`, since `link` and `pj` are periodic mod `kk n g` (`exc_link_congr`, `exc_pj_congr`). -/
theorem sRot_inward_congr (n : ℕ) (g : ℕ → ℕ) (a b : ℕ) (h : a % kk n g = b % kk n g) :
    inward n g a = inward n g b := by
  unfold inward; rw [exc_link_congr n g a b h, exc_pj_congr n g a b h]

/-- The outward destination `outward n g a` — one step from `pj n g a`, backward if `link n g a` and forward otherwise — depends only on `a` modulo `kk n g`: if `a % kk n g = b % kk n g`, then `outward n g a = outward n g b`, since `link` and `pj` are periodic mod `kk n g` (`exc_link_congr`, `exc_pj_congr`). -/
theorem sRot_outward_congr (n : ℕ) (g : ℕ → ℕ) (a b : ℕ) (h : a % kk n g = b % kk n g) :
    outward n g a = outward n g b := by
  unfold outward; rw [exc_link_congr n g a b h, exc_pj_congr n g a b h]

/-- The inward destination `inward n g j` is a genuine node of the ring: it is one forward or backward step from `pj n g j`, and both `fw` and `bw` land below `n`. Requires `NeZero n` so that the modulus is positive. -/
theorem sRot_inward_lt (n : ℕ) [NeZero n] (g : ℕ → ℕ) (j : ℕ) : inward n g j < n := by
  unfold inward; split
  · exact sRot_fw_lt n _ _
  · exact sRot_bw_lt n _ _

/-- The outward destination `outward n g j` is a genuine node of the ring: it is one backward or forward step from `pj n g j`, and both `bw` and `fw` land below `n`. Requires `NeZero n` so that the modulus is positive. -/
theorem sRot_outward_lt (n : ℕ) [NeZero n] (g : ℕ → ℕ) (j : ℕ) : outward n g j < n := by
  unfold outward; split
  · exact sRot_bw_lt n _ _
  · exact sRot_fw_lt n _ _

/-- The inward destination commutes with rotation: stepping forward by `r` from `inward` of robot `j` of the rotated occupancy gives `inward` of robot `j + s` of `g`. The link test transfers under the rotation (`setupRot_link`), the step itself commutes with the rotation (`sRot_rot_fw`/`sRot_rot_bw`), and `hS` identifies the shifted robot. Requires `0 < n` and `0 < kk n g`, with `hK` preserving `kk`. -/
theorem sRot_inward_rot (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (hn : 0 < n) (hk : 0 < kk n g)
    (hK : kk n (fun z => g (fw n r z)) = kk n g) (s : ℕ)
    (hS : ∀ j, fw n r (pj n (fun z => g (fw n r z)) j) = pj n g (j + s)) (j : ℕ) :
    fw n r (inward n (fun z => g (fw n r z)) j) = inward n g (j + s) := by
  have : NeZero n := ⟨by omega⟩
  unfold inward
  rw [setupRot_link n g r hn hk hK s hS]
  split
  · rw [sRot_rot_fw, hS]
  · rw [sRot_rot_bw, hS]

/-- The outward destination commutes with rotation: stepping forward by `r` from `outward` of robot `j` of the rotated occupancy gives `outward` of robot `j + s` of `g`. The link test transfers under the rotation (`setupRot_link`), the step itself commutes with the rotation (`sRot_rot_bw`/`sRot_rot_fw`), and `hS` identifies the shifted robot. Requires `0 < n` and `0 < kk n g`, with `hK` preserving `kk`. -/
theorem sRot_outward_rot (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (hn : 0 < n) (hk : 0 < kk n g)
    (hK : kk n (fun z => g (fw n r z)) = kk n g) (s : ℕ)
    (hS : ∀ j, fw n r (pj n (fun z => g (fw n r z)) j) = pj n g (j + s)) (j : ℕ) :
    fw n r (outward n (fun z => g (fw n r z)) j) = outward n g (j + s) := by
  have : NeZero n := ⟨by omega⟩
  unfold outward
  rw [setupRot_link n g r hn hk hK s hS]
  split
  · rw [sRot_rot_bw, hS]
  · rw [sRot_rot_fw, hS]

/-! ### Type C -/

/-- Membership in `playersC n g` (type C: leaders step into their block) unpacked by robot index: `(x, y)` is a type C player exactly when some robot index `j < kk n g` is a leader (`leader n g j = true`), sits at node `x` (`pj n g j = x`), and has inward neighbour `y` (`inward n g j = y`). -/
theorem sRot_mem_playersC (n : ℕ) (g : ℕ → ℕ) (x y : ℕ) :
    (x, y) ∈ playersC n g ↔ ∃ j < kk n g, leader n g j = true ∧ pj n g j = x ∧ inward n g j = y := by
  simp only [playersC, robots, List.mem_map, List.mem_filter, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨j, ⟨hj, hl⟩, h1, h2⟩; exact ⟨j, hj, hl, h1, h2⟩
  · rintro ⟨j, hj, hl, h1, h2⟩; exact ⟨j, ⟨hj, hl⟩, h1, h2⟩

/-- Type C players commute with rotation: under the rotation `fun z => g (fw n r z)`, `(x, y)` is a type C player of the rotated configuration exactly when `(fw n r x, fw n r y)` is a type C player of `g`. The hypotheses `hn` and `hk` give `0 < n` and `0 < kk n g`; `hK` says rotation preserves the number of occupied nodes; `hS` shifts robot indices by `s` via `fw n r`; `hx` and `hy` keep `x` and `y` inside the ring so `fw n r` is applied to genuine nodes. -/
theorem setupRot_C' (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (hn : 0 < n) (hk : 0 < kk n g)
    (hK : kk n (fun z => g (fw n r z)) = kk n g) (s : ℕ)
    (hS : ∀ j, fw n r (pj n (fun z => g (fw n r z)) j) = pj n g (j + s)) (x y : ℕ) (hx : x < n) (hy : y < n) :
    (x, y) ∈ playersC n (fun z => g (fw n r z)) ↔ (fw n r x, fw n r y) ∈ playersC n g := by
  have : NeZero n := ⟨by omega⟩
  rw [sRot_mem_playersC, sRot_mem_playersC, hK]
  apply sRot_transfer _ s hk
  · intro j _
    rw [setupRot_leader n g r hn hk hK s hS, ← hS, ← sRot_inward_rot n g r hn hk hK s hS,
      sRot_fw_iff n r _ _ (sRot_pj_lt n g r hn hk hK s hS j) hx, sRot_fw_iff n r _ _ (sRot_inward_lt n _ j) hy]
  · intro a b h
    rw [sRot_leader_congr n g a b h, exc_pj_congr n g a b h, sRot_inward_congr n g a b h]

/-! ### Type A -/

/-- The neighbouring blocks of all isolated robots (type A). -/
def sRotAllA (n : ℕ) (g : ℕ → ℕ) : List (ℕ × ℕ × ℕ) :=
  ((robots n g).filter (isolated n g)).flatMap (nbIso n g)

/-- The largest neighbouring block size (type A). -/
def sRotSA (n : ℕ) (g : ℕ → ℕ) : ℕ := ((sRotAllA n g).map (·.1)).foldr max 0

/-- The least distance to a largest neighbouring block (type A). -/
def sRotMA (n : ℕ) (g : ℕ → ℕ) : ℕ :=
  (((sRotAllA n g).filter fun q => q.1 == sRotSA n g).map (·.2.1)).foldr min n

/-- Membership in `playersA n g` (type A: an isolated robot steps to a neighbouring block) unpacked by robot index: `(x, y)` is a type A player exactly when some isolated robot index `j < kk n g` sits at `x` (`pj n g j = x`) and some tuple `q` in `nbIso n g j` has maximal neighbouring-block size `q.1 = sRotSA n g`, minimal distance `q.2.1 = sRotMA n g`, and destination `q.2.2 = y`. -/
theorem sRot_mem_playersA (n : ℕ) (g : ℕ → ℕ) (x y : ℕ) :
    (x, y) ∈ playersA n g ↔ ∃ j < kk n g, isolated n g j = true ∧
      ∃ q ∈ nbIso n g j, q.1 = sRotSA n g ∧ q.2.1 = sRotMA n g ∧ pj n g j = x ∧ q.2.2 = y := by
  show (x, y) ∈ ((robots n g).filter (isolated n g)).flatMap (fun j =>
    ((nbIso n g j).filter fun q => q.1 == sRotSA n g && q.2.1 == sRotMA n g).map
      fun q => (pj n g j, q.2.2)) ↔ _
  simp only [robots, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map,
    Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨j, ⟨hj, hi⟩, q, ⟨hq, h1, h2⟩, h3, h4⟩; exact ⟨j, hj, hi, q, hq, h1, h2, h3, h4⟩
  · rintro ⟨j, hj, hi, q, hq, h1, h2, h3, h4⟩; exact ⟨j, ⟨hj, hi⟩, q, ⟨hq, h1, h2⟩, h3, h4⟩

/-- Membership in `sRotAllA n g` (all neighbouring-block tuples of isolated robots) unpacked by robot index: `q` occurs exactly when some isolated robot index `j < kk n g` has `q ∈ nbIso n g j`. -/
theorem sRot_mem_allA (n : ℕ) (g : ℕ → ℕ) (q : ℕ × ℕ × ℕ) :
    q ∈ sRotAllA n g ↔ ∃ j < kk n g, isolated n g j = true ∧ q ∈ nbIso n g j := by
  simp only [sRotAllA, robots, List.mem_flatMap, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨j, ⟨hj, hi⟩, hq⟩; exact ⟨j, hj, hi, hq⟩
  · rintro ⟨j, hj, hi, hq⟩; exact ⟨j, ⟨hj, hi⟩, hq⟩

/-- The neighbouring-block list `nbIso n g` depends only on the robot index modulo `kk n g`, the number of occupied nodes: indices `a` and `b` with the same residue have the same neighbouring blocks. -/
theorem sRot_nbIso_congr (n : ℕ) (g : ℕ → ℕ) (a b : ℕ) (h : a % kk n g = b % kk n g) :
    nbIso n g a = nbIso n g b := by
  rcases Nat.eq_zero_or_pos (kk n g) with h0 | h0
  · rw [h0, Nat.mod_zero, Nat.mod_zero] at h; rw [h]
  have h1 : (a + 1) % kk n g = (b + 1) % kk n g := Nat.ModEq.add_right 1 h
  have h2 : (a + kk n g - 1) % kk n g = (b + kk n g - 1) % kk n g := by
    rw [show a + kk n g - 1 = a + (kk n g - 1) by omega,
      show b + kk n g - 1 = b + (kk n g - 1) by omega]
    exact Nat.ModEq.add_right _ h
  unfold nbIso
  rw [sRot_isolated_congr n g _ _ h1, sRot_bsize_congr n g _ _ h1, sRot_gap_congr n g _ _ h,
    exc_pj_congr n g _ _ h, sRot_isolated_congr n g _ _ h2, sRot_bsize_congr n g _ _ h2,
    sRot_gap_congr n g _ _ h2]

/-- The destination of a neighbouring-block tuple is a genuine ring node: for `q ∈ nbIso n g j`, its third component `q.2.2` (a forward or backward neighbour of robot `j`) is `< n`. -/
theorem sRot_nbIso_lt (n : ℕ) [NeZero n] (g : ℕ → ℕ) (j : ℕ) (q : ℕ × ℕ × ℕ) (hq : q ∈ nbIso n g j) :
    q.2.2 < n := by
  unfold nbIso at hq
  simp only [List.mem_append] at hq
  rcases hq with hq | hq <;> split at hq <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hq <;>
    subst hq
  · exact sRot_fw_lt n _ _
  · exact sRot_bw_lt n _ _

/-- Neighbouring blocks commute with rotation: mapping each tuple of `nbIso` for the rotated configuration `fun z => g (fw n r z)` at index `j` by keeping its size and distance and applying `fw n r` to its destination gives `nbIso n g (j + s)`. The hypotheses `hn`, `hk`, `hK` and `hS` are as for `setupRot_C'`: rotation preserves `kk`, and robot indices shift by `s`. -/
theorem sRot_nbIso_rot (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (hn : 0 < n) (hk : 0 < kk n g)
    (hK : kk n (fun z => g (fw n r z)) = kk n g) (s : ℕ)
    (hS : ∀ j, fw n r (pj n (fun z => g (fw n r z)) j) = pj n g (j + s)) (j : ℕ) :
    (nbIso n (fun z => g (fw n r z)) j).map (fun q => (q.1, q.2.1, fw n r q.2.2)) = nbIso n g (j + s) := by
  have : NeZero n := ⟨by omega⟩
  unfold nbIso
  rw [hK, setupRot_isolated n g r hn hk hK s hS, setupRot_isolated n g r hn hk hK s hS, setupRot_bsize n g r hn hk hK s hS,
    setupRot_bsize n g r hn hk hK s hS, setupRot_gap n g r hn hk hK s hS, setupRot_gap n g r hn hk hK s hS,
    show j + 1 + s = j + s + 1 by omega, show j + kk n g - 1 + s = j + s + kk n g - 1 by omega]
  simp only [List.map_append]
  congr 1 <;> split <;> simp [sRot_rot_fw, sRot_rot_bw, hS]

/-- Membership form of `sRot_nbIso_rot`: `q` is a neighbouring-block tuple of robot `j + s` in `g` exactly when it is obtained, by keeping size and distance and applying `fw n r` to the destination, from some tuple `q'` of robot `j` in the rotated configuration `fun z => g (fw n r z)`. Hypotheses as for `sRot_nbIso_rot`. -/
theorem sRot_mem_nbIso_rot (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (hn : 0 < n) (hk : 0 < kk n g)
    (hK : kk n (fun z => g (fw n r z)) = kk n g) (s : ℕ)
    (hS : ∀ j, fw n r (pj n (fun z => g (fw n r z)) j) = pj n g (j + s)) (j : ℕ) (q : ℕ × ℕ × ℕ) :
    q ∈ nbIso n g (j + s) ↔ ∃ q' ∈ nbIso n (fun z => g (fw n r z)) j, (q'.1, q'.2.1, fw n r q'.2.2) = q := by
  rw [← sRot_nbIso_rot n g r hn hk hK s hS, List.mem_map]

/-- The largest neighbouring-block size `sRotSA` is invariant under rotation: for the rotated configuration `fun z => g (fw n r z)` it equals `sRotSA n g`. Hypotheses `hn`, `hk`, `hK` and `hS` are as for `setupRot_C'`. -/
theorem sRot_SA_rot (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (hn : 0 < n) (hk : 0 < kk n g)
    (hK : kk n (fun z => g (fw n r z)) = kk n g) (s : ℕ)
    (hS : ∀ j, fw n r (pj n (fun z => g (fw n r z)) j) = pj n g (j + s)) : sRotSA n (fun z => g (fw n r z)) = sRotSA n g := by
  unfold sRotSA
  apply sRot_foldr_max_eq
  intro a
  simp only [List.mem_map, sRot_mem_allA, hK]
  constructor
  · rintro ⟨q, ⟨j, hj, hi, hq⟩, rfl⟩
    refine ⟨(q.1, q.2.1, fw n r q.2.2), ⟨(j + s) % kk n g, Nat.mod_lt _ hk, ?_, ?_⟩, rfl⟩
    · rw [sRot_isolated_congr n g _ (j + s) (Nat.mod_mod _ _), ← setupRot_isolated n g r hn hk hK s hS]; exact hi
    · rw [sRot_nbIso_congr n g _ (j + s) (Nat.mod_mod _ _), ← sRot_nbIso_rot n g r hn hk hK s hS]
      exact List.mem_map_of_mem (f := fun q => (q.1, q.2.1, fw n r q.2.2)) hq
  · rintro ⟨q, ⟨j, hj, hi, hq⟩, rfl⟩
    obtain ⟨j', hj', e⟩ := sRot_shift_surj _ s j hk hj
    have e' : j % kk n g = (j' + s) % kk n g := by rw [e, Nat.mod_eq_of_lt hj]
    rw [sRot_nbIso_congr n g _ _ e', sRot_mem_nbIso_rot n g r hn hk hK s hS] at hq
    obtain ⟨q', hq', rfl⟩ := hq
    refine ⟨q', ⟨j', hj', ?_, hq'⟩, rfl⟩
    rw [setupRot_isolated n g r hn hk hK s hS, ← sRot_isolated_congr n g _ _ e']; exact hi

/-- The least distance to a largest neighbouring block, `sRotMA`, is invariant under rotation: for the rotated configuration `fun z => g (fw n r z)` it equals `sRotMA n g`. Hypotheses `hn`, `hk`, `hK` and `hS` are as for `setupRot_C'`. -/
theorem sRot_MA_rot (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (hn : 0 < n) (hk : 0 < kk n g)
    (hK : kk n (fun z => g (fw n r z)) = kk n g) (s : ℕ)
    (hS : ∀ j, fw n r (pj n (fun z => g (fw n r z)) j) = pj n g (j + s)) : sRotMA n (fun z => g (fw n r z)) = sRotMA n g := by
  unfold sRotMA
  rw [sRot_SA_rot n g r hn hk hK s hS]
  apply sRot_foldr_min_eq
  intro a
  simp only [List.mem_map, List.mem_filter, sRot_mem_allA, hK, beq_iff_eq]
  constructor
  · rintro ⟨q, ⟨⟨j, hj, hi, hq⟩, hS1⟩, rfl⟩
    refine ⟨(q.1, q.2.1, fw n r q.2.2), ⟨⟨(j + s) % kk n g, Nat.mod_lt _ hk, ?_, ?_⟩, hS1⟩, rfl⟩
    · rw [sRot_isolated_congr n g _ (j + s) (Nat.mod_mod _ _), ← setupRot_isolated n g r hn hk hK s hS]; exact hi
    · rw [sRot_nbIso_congr n g _ (j + s) (Nat.mod_mod _ _), ← sRot_nbIso_rot n g r hn hk hK s hS]
      exact List.mem_map_of_mem (f := fun q => (q.1, q.2.1, fw n r q.2.2)) hq
  · rintro ⟨q, ⟨⟨j, hj, hi, hq⟩, hS1⟩, rfl⟩
    obtain ⟨j', hj', e⟩ := sRot_shift_surj _ s j hk hj
    have e' : j % kk n g = (j' + s) % kk n g := by rw [e, Nat.mod_eq_of_lt hj]
    rw [sRot_nbIso_congr n g _ _ e', sRot_mem_nbIso_rot n g r hn hk hK s hS] at hq
    obtain ⟨q', hq', rfl⟩ := hq
    refine ⟨q', ⟨⟨j', hj', ?_, hq'⟩, hS1⟩, rfl⟩
    rw [setupRot_isolated n g r hn hk hK s hS, ← sRot_isolated_congr n g _ _ e']; exact hi

/-- Type A players commute with rotation: under the rotation `fun z => g (fw n r z)`, `(x, y)` is a type A player of the rotated configuration exactly when `(fw n r x, fw n r y)` is a type A player of `g`. The hypotheses `hn` and `hk` give `0 < n` and `0 < kk n g`; `hK` says rotation preserves the number of occupied nodes; `hS` shifts robot indices by `s` via `fw n r`; `hx` and `hy` keep `x` and `y` inside the ring. -/
theorem setupRot_A' (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (hn : 0 < n) (hk : 0 < kk n g)
    (hK : kk n (fun z => g (fw n r z)) = kk n g) (s : ℕ)
    (hS : ∀ j, fw n r (pj n (fun z => g (fw n r z)) j) = pj n g (j + s)) (x y : ℕ) (hx : x < n) (hy : y < n) :
    (x, y) ∈ playersA n (fun z => g (fw n r z)) ↔ (fw n r x, fw n r y) ∈ playersA n g := by
  have : NeZero n := ⟨by omega⟩
  rw [sRot_mem_playersA, sRot_mem_playersA, hK, sRot_SA_rot n g r hn hk hK s hS, sRot_MA_rot n g r hn hk hK s hS]
  apply sRot_transfer _ s hk
  · intro j _
    rw [setupRot_isolated n g r hn hk hK s hS, ← hS, sRot_fw_iff n r _ _ (sRot_pj_lt n g r hn hk hK s hS j) hx]
    apply and_congr_right; intro _
    constructor
    · rintro ⟨q, hq, h1, h2, h3, h4⟩
      exact ⟨_, (sRot_mem_nbIso_rot n g r hn hk hK s hS j _).2 ⟨q, hq, rfl⟩, h1, h2, h3, by rw [h4]⟩
    · rintro ⟨q, hq, h1, h2, h3, h4⟩
      obtain ⟨q', hq', rfl⟩ := (sRot_mem_nbIso_rot n g r hn hk hK s hS j _).1 hq
      exact ⟨q', hq', h1, h2, h3, (sRot_fw_iff n r _ _ (sRot_nbIso_lt n _ j q' hq') hy).1 h4⟩
  · intro a b h
    rw [sRot_isolated_congr n g a b h, sRot_nbIso_congr n g a b h, exc_pj_congr n g a b h]


/-! ### Type B2 -/

/-- Existential membership over a mapped list: some element of `l.map f` satisfies `P` exactly when some element `a` of `l` satisfies `P` at its image `f a`. -/
theorem sRot_ex_map {α β : Type} (f : α → β) (l : List α) (P : β → Prop) :
    (∃ b ∈ l.map f, P b) ↔ ∃ a ∈ l, P (f a) := by simp

/-- The least block size (type B2). -/
def sRotB2s (n : ℕ) (g : ℕ → ℕ) : ℕ := ((robots n g).map (bsize n g)).foldr min n

/-- The largest neighbouring block size of a smallest block (type B2). -/
def sRotB2S (n : ℕ) (g : ℕ → ℕ) : ℕ :=
  ((((robots n g).filter fun j => bsize n g j == sRotB2s n g).flatMap (nbBlk n g)).map (·.1)).foldr max 0

/-- The candidate moves (type B2). -/
def sRotB2T (n : ℕ) (g : ℕ → ℕ) : List (ℕ × ℕ × ℕ) :=
  ((robots n g).filter fun j => bsize n g j == sRotB2s n g).flatMap fun j =>
    ((nbBlk n g j).filter fun q => q.1 == sRotB2S n g).map fun q => (j, q.2)

/-- The least distance of a candidate move (type B2). -/
def sRotB2dm (n : ℕ) (g : ℕ → ℕ) : ℕ := ((sRotB2T n g).map (·.2.1)).foldr min n

/-- Robot `j` has a view at least that of every robot with a candidate move (type B2). -/
def sRotB2W (n : ℕ) (g : ℕ → ℕ) (j : ℕ) : Prop :=
  ∀ j2 < kk n g, ∀ q2 ∈ nbBlk n g j2, bsize n g j2 = sRotB2s n g → q2.1 = sRotB2S n g →
    q2.2.1 = sRotB2dm n g → lexLe (rview n g j2) (rview n g j) = true

/-- Membership in the candidate moves `sRotB2T n g` (type B2): `e ∈ sRotB2T n g` iff `e.1 < kk n g`, the block of `e.1` has least size `bsize n g e.1 = sRotB2s n g`, and some neighbouring-block entry `q ∈ nbBlk n g e.1` has largest size `q.1 = sRotB2S n g` and distance-destination pair `q.2 = e.2`. -/
theorem sRot_mem_B2T (n : ℕ) (g : ℕ → ℕ) (e : ℕ × ℕ × ℕ) :
    e ∈ sRotB2T n g ↔ e.1 < kk n g ∧ bsize n g e.1 = sRotB2s n g ∧
      ∃ q ∈ nbBlk n g e.1, q.1 = sRotB2S n g ∧ q.2 = e.2 := by
  simp only [sRotB2T, robots, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map,
    beq_iff_eq]
  constructor
  · rintro ⟨j, ⟨hj, hb⟩, q, ⟨hq, hqS⟩, rfl⟩; exact ⟨hj, hb, q, hq, hqS, rfl⟩
  · rintro ⟨hj, hb, q, hq, hqS, he⟩
    exact ⟨e.1, ⟨hj, hb⟩, q, ⟨hq, hqS⟩, by rw [he]⟩

/-- Membership in the type-B2 players `playersB2 n g`: `(x, y) ∈ playersB2 n g` iff some robot `j < kk n g` has a least-size block (`bsize n g j = sRotB2s n g`), satisfies the view-maximality condition `sRotB2W n g j`, and has a neighbouring-block entry `q ∈ nbBlk n g j` with `q.1 = sRotB2S n g` and least distance `q.2.1 = sRotB2dm n g`, starting at node `pj n g j = x` and moving to node `q.2.2 = y`. -/
theorem sRot_mem_playersB2 (n : ℕ) (g : ℕ → ℕ) (x y : ℕ) :
    (x, y) ∈ playersB2 n g ↔ ∃ j < kk n g, bsize n g j = sRotB2s n g ∧ sRotB2W n g j ∧
      ∃ q ∈ nbBlk n g j, q.1 = sRotB2S n g ∧ q.2.1 = sRotB2dm n g ∧ pj n g j = x ∧ q.2.2 = y := by
  show (x, y) ∈ ((((sRotB2T n g).filter fun q => q.2.1 == sRotB2dm n g).filter fun q =>
    ((sRotB2T n g).filter fun q => q.2.1 == sRotB2dm n g).all fun q' =>
      lexLe (rview n g q'.1) (rview n g q.1)).map fun q => (pj n g q.1, q.2.2)) ↔ _
  simp only [List.mem_map, List.mem_filter, List.all_eq_true, beq_iff_eq, Prod.mk.injEq,
    and_imp]
  constructor
  · rintro ⟨e, ⟨⟨heT, hed⟩, hall⟩, h1, h2⟩
    obtain ⟨hj, hb, q, hq, hqS, hq2⟩ := (sRot_mem_B2T n g e).1 heT
    refine ⟨e.1, hj, hb, ?_, q, hq, hqS, by rw [hq2]; exact hed, h1, by rw [hq2]; exact h2⟩
    intro j2 hj2 q2 hq2' hb2 hS2 hd2
    exact hall (j2, q2.2) ((sRot_mem_B2T n g _).2 ⟨hj2, hb2, q2, hq2', hS2, rfl⟩) hd2
  · rintro ⟨j, hj, hb, hW, q, hq, hqS, hqd, h1, h2⟩
    refine ⟨(j, q.2), ⟨⟨(sRot_mem_B2T n g _).2 ⟨hj, hb, q, hq, hqS, rfl⟩, hqd⟩, ?_⟩, h1, h2⟩
    intro e heT hed
    obtain ⟨hj2, hb2, q2, hq2, hqS2, he2⟩ := (sRot_mem_B2T n g e).1 heT
    exact hW e.1 hj2 q2 hq2 hb2 hqS2 (by rw [he2]; exact hed)

/-- The neighbouring-block list `nbBlk n g a` depends only on `a` modulo `kk n g`: if `a % kk n g = b % kk n g`, then `nbBlk n g a = nbBlk n g b`, because `lastOf`, `firstOf`, `bsize`, `gap` and `pj` are all periodic mod `kk n g`. -/
theorem sRot_nbBlk_congr (n : ℕ) (g : ℕ → ℕ) (a b : ℕ) (h : a % kk n g = b % kk n g) :
    nbBlk n g a = nbBlk n g b := by
  rcases Nat.eq_zero_or_pos (kk n g) with h0 | h0
  · rw [h0, Nat.mod_zero, Nat.mod_zero] at h; rw [h]
  have h1 : (a + 1) % kk n g = (b + 1) % kk n g := Nat.ModEq.add_right 1 h
  have h2 : (a + kk n g - 1) % kk n g = (b + kk n g - 1) % kk n g := by
    rw [show a + kk n g - 1 = a + (kk n g - 1) by omega,
      show b + kk n g - 1 = b + (kk n g - 1) by omega]
    exact Nat.ModEq.add_right _ h
  unfold nbBlk
  rw [sRot_lastOf_congr n g a b h, sRot_firstOf_congr n g a b h, h, sRot_bsize_congr n g _ _ h1,
    sRot_gap_congr n g _ _ h, exc_pj_congr n g _ _ h, sRot_bsize_congr n g _ _ h2,
    sRot_gap_congr n g _ _ h2]

/-- The destination of a neighbouring-block entry is a genuine node: if `q ∈ nbBlk n g j`, then `q.2.2 < n`. The `NeZero n` hypothesis ensures that the forward step `fw` and backward step `bw` occurring in `nbBlk` land below `n`. -/
theorem sRot_nbBlk_lt (n : ℕ) [NeZero n] (g : ℕ → ℕ) (j : ℕ) (q : ℕ × ℕ × ℕ) (hq : q ∈ nbBlk n g j) :
    q.2.2 < n := by
  unfold nbBlk at hq
  simp only [List.mem_append] at hq
  rcases hq with hq | hq <;> split at hq <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hq <;>
    subst hq
  · exact sRot_fw_lt n _ _
  · exact sRot_bw_lt n _ _

/-- The test whether `j` is the last robot of its block transfers under rotation: for the rotated occupancy `fun z => g (fw n r z)`, the Boolean `lastOf n (fun z => g (fw n r z)) j == j % kk n (fun z => g (fw n r z))` equals `lastOf n g (j + s) == (j + s) % kk n g`. Here `hn` and `hk` say that the ring has a node and a robot and `hK` preserves `kk`, while `hS` says robot `j` of the rotated occupancy is robot `j + s` of `g`. -/
theorem sRot_lastOf_test (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (hn : 0 < n) (hk : 0 < kk n g)
    (hK : kk n (fun z => g (fw n r z)) = kk n g) (s : ℕ)
    (hS : ∀ j, fw n r (pj n (fun z => g (fw n r z)) j) = pj n g (j + s)) (j : ℕ) :
    (lastOf n (fun z => g (fw n r z)) j == j % kk n (fun z => g (fw n r z))) = (lastOf n g (j + s) == (j + s) % kk n g) := by
  rw [hK, ← setupRot_lastOf n g r hn hk hK s hS]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  have h1 : lastOf n (fun z => g (fw n r z)) j < kk n g := by rw [← hK]; exact Nat.mod_lt _ (hK ▸ hk)
  constructor
  · intro h; rw [h, Nat.mod_add_mod]
  · intro h
    rw [← Nat.mod_add_mod j] at h
    exact sRot_mod_inj _ s _ _ h1 (Nat.mod_lt _ hk) h

/-- The test whether `j` is the first robot of its block transfers under rotation: for the rotated occupancy `fun z => g (fw n r z)`, the Boolean `firstOf n (fun z => g (fw n r z)) j == j % kk n (fun z => g (fw n r z))` equals `firstOf n g (j + s) == (j + s) % kk n g`. Here `hn` and `hk` say that the ring has a node and a robot and `hK` preserves `kk`, while `hS` says robot `j` of the rotated occupancy is robot `j + s` of `g`. -/
theorem sRot_firstOf_test (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (hn : 0 < n) (hk : 0 < kk n g)
    (hK : kk n (fun z => g (fw n r z)) = kk n g) (s : ℕ)
    (hS : ∀ j, fw n r (pj n (fun z => g (fw n r z)) j) = pj n g (j + s)) (j : ℕ) :
    (firstOf n (fun z => g (fw n r z)) j == j % kk n (fun z => g (fw n r z))) = (firstOf n g (j + s) == (j + s) % kk n g) := by
  rw [hK, ← setupRot_firstOf n g r hn hk hK s hS]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  have h1 : firstOf n (fun z => g (fw n r z)) j < kk n g := setupRot_firstOf_lt n g r hn hk hK s hS j
  constructor
  · intro h; rw [h, Nat.mod_add_mod]
  · intro h
    rw [← Nat.mod_add_mod j] at h
    exact sRot_mod_inj _ s _ _ h1 (Nat.mod_lt _ hk) h

/-- Neighbouring blocks transfer under rotation, with destinations rotated: mapping each entry `q` of `nbBlk n (fun z => g (fw n r z)) j` to `(q.1, q.2.1, fw n r q.2.2)` gives `nbBlk n g (j + s)`. The hypotheses `hn` and `hk` say that the ring has a node and a robot, `hK` preserves `kk`, and `hS` says robot `j` of the rotated occupancy is robot `j + s` of `g`; sizes and distances are unchanged and only destinations move by `fw n r`. -/
theorem sRot_nbBlk_rot (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (hn : 0 < n) (hk : 0 < kk n g)
    (hK : kk n (fun z => g (fw n r z)) = kk n g) (s : ℕ)
    (hS : ∀ j, fw n r (pj n (fun z => g (fw n r z)) j) = pj n g (j + s)) (j : ℕ) :
    (nbBlk n (fun z => g (fw n r z)) j).map (fun q => (q.1, q.2.1, fw n r q.2.2)) = nbBlk n g (j + s) := by
  have : NeZero n := ⟨by omega⟩
  unfold nbBlk
  rw [sRot_lastOf_test n g r hn hk hK s hS, sRot_firstOf_test n g r hn hk hK s hS, hK, setupRot_bsize n g r hn hk hK s hS,
    setupRot_bsize n g r hn hk hK s hS, setupRot_gap n g r hn hk hK s hS, setupRot_gap n g r hn hk hK s hS,
    show j + 1 + s = j + s + 1 by omega, show j + kk n g - 1 + s = j + s + kk n g - 1 by omega]
  simp only [List.map_append]
  congr 1 <;> split <;> simp [sRot_rot_fw, sRot_rot_bw, hS]

/-- Membership form of `sRot_nbBlk_rot`: `q ∈ nbBlk n g (j + s)` iff some entry `q'` of `nbBlk n (fun z => g (fw n r z)) j` maps to `q` under `(q'.1, q'.2.1, fw n r q'.2.2)`. The hypotheses `hn` and `hk` say that the ring has a node and a robot, `hK` preserves `kk`, and `hS` says robot `j` of the rotated occupancy is robot `j + s` of `g`. -/
theorem sRot_mem_nbBlk_rot (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (hn : 0 < n) (hk : 0 < kk n g)
    (hK : kk n (fun z => g (fw n r z)) = kk n g) (s : ℕ)
    (hS : ∀ j, fw n r (pj n (fun z => g (fw n r z)) j) = pj n g (j + s)) (j : ℕ) (q : ℕ × ℕ × ℕ) :
    q ∈ nbBlk n g (j + s) ↔ ∃ q' ∈ nbBlk n (fun z => g (fw n r z)) j, (q'.1, q'.2.1, fw n r q'.2.2) = q := by
  rw [← sRot_nbBlk_rot n g r hn hk hK s hS, List.mem_map]

/-- Existential form of `sRot_nbBlk_rot`: there is `q ∈ nbBlk n g (j + s)` with `P q` iff there is `q' ∈ nbBlk n (fun z => g (fw n r z)) j` with `P (q'.1, q'.2.1, fw n r q'.2.2)`, for any predicate `P`. The hypotheses `hn` and `hk` say that the ring has a node and a robot, `hK` preserves `kk`, and `hS` says robot `j` of the rotated occupancy is robot `j + s` of `g`. -/
theorem sRot_ex_nbBlk_rot (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (hn : 0 < n) (hk : 0 < kk n g)
    (hK : kk n (fun z => g (fw n r z)) = kk n g) (s : ℕ)
    (hS : ∀ j, fw n r (pj n (fun z => g (fw n r z)) j) = pj n g (j + s)) (j : ℕ) (P : ℕ × ℕ × ℕ → Prop) :
    (∃ q ∈ nbBlk n g (j + s), P q) ↔ ∃ q ∈ nbBlk n (fun z => g (fw n r z)) j, P (q.1, q.2.1, fw n r q.2.2) := by
  rw [← sRot_nbBlk_rot n g r hn hk hK s hS, sRot_ex_map]

/-- The least block size `sRotB2s` is invariant under rotation: `sRotB2s n (fun z => g (fw n r z)) = sRotB2s n g`. The hypotheses `hn` and `hk` say that the ring has a node and a robot, `hK` preserves `kk`, and `hS` shifts every block size by the same index shift `s`, so the fold of `min` is taken over the same set of block sizes. -/
theorem sRot_B2s_rot (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (hn : 0 < n) (hk : 0 < kk n g)
    (hK : kk n (fun z => g (fw n r z)) = kk n g) (s : ℕ)
    (hS : ∀ j, fw n r (pj n (fun z => g (fw n r z)) j) = pj n g (j + s)) : sRotB2s n (fun z => g (fw n r z)) = sRotB2s n g := by
  unfold sRotB2s robots
  apply sRot_foldr_min_eq
  intro a
  simp only [List.mem_map, List.mem_range, hK, setupRot_bsize n g r hn hk hK s hS]
  exact sRot_ex_shift _ s hk (fun j => bsize n g j = a) (fun a b h => by rw [sRot_bsize_congr n g a b h])

/-- The largest neighbouring-block size of a least-size block, `sRotB2S`, is invariant under rotation: `sRotB2S n (fun z => g (fw n r z)) = sRotB2S n g`. The hypotheses `hn` and `hk` say that the ring has a node and a robot, `hK` preserves `kk`, and `hS` shifts robots by `s`; least-size blocks and their neighbouring blocks transfer, so the fold of `max` is taken over the same set of sizes. -/
theorem sRot_B2S_rot (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (hn : 0 < n) (hk : 0 < kk n g)
    (hK : kk n (fun z => g (fw n r z)) = kk n g) (s : ℕ)
    (hS : ∀ j, fw n r (pj n (fun z => g (fw n r z)) j) = pj n g (j + s)) : sRotB2S n (fun z => g (fw n r z)) = sRotB2S n g := by
  unfold sRotB2S
  apply sRot_foldr_max_eq
  intro a
  simp only [List.mem_map, List.mem_flatMap, List.mem_filter, robots, List.mem_range, beq_iff_eq,
    hK, sRot_B2s_rot n g r hn hk hK s hS]
  have e : ∀ (K : ℕ) (P : ℕ → Prop) (L : ℕ → List (ℕ × ℕ × ℕ)),
      (∃ q, (∃ j, (j < K ∧ P j) ∧ q ∈ L j) ∧ q.1 = a) ↔ ∃ j < K, P j ∧ ∃ q ∈ L j, q.1 = a := by
    intro K P L
    constructor
    · rintro ⟨q, ⟨j, ⟨hj, hP⟩, hq⟩, rfl⟩; exact ⟨j, hj, hP, q, hq, rfl⟩
    · rintro ⟨j, hj, hP, q, hq, rfl⟩; exact ⟨q, ⟨j, ⟨hj, hP⟩, hq⟩, rfl⟩
  rw [e, e]
  apply sRot_transfer _ s hk
  · intro j _
    rw [setupRot_bsize n g r hn hk hK s hS, sRot_ex_nbBlk_rot n g r hn hk hK s hS]
  · intro a b h
    rw [sRot_bsize_congr n g a b h, sRot_nbBlk_congr n g a b h]

/-- The distance components occurring in the candidate moves `sRotB2T n g` are characterised directly: `a ∈ (sRotB2T n g).map (·.2.1)` iff some robot `j < kk n g` has a least-size block (`bsize n g j = sRotB2s n g`) and a neighbouring-block entry `q ∈ nbBlk n g j` with `q.1 = sRotB2S n g` and distance `q.2.1 = a`. -/
theorem sRot_mem_B2dm_set (n : ℕ) (g : ℕ → ℕ) (a : ℕ) :
    a ∈ (sRotB2T n g).map (·.2.1) ↔ ∃ j < kk n g, bsize n g j = sRotB2s n g ∧
      ∃ q ∈ nbBlk n g j, q.1 = sRotB2S n g ∧ q.2.1 = a := by
  rw [List.mem_map]
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨hj, hb, q, hq, hqS, hq2⟩ := (sRot_mem_B2T n g e).1 he
    exact ⟨e.1, hj, hb, q, hq, hqS, by rw [hq2]⟩
  · rintro ⟨j, hj, hb, q, hq, hqS, rfl⟩
    exact ⟨(j, q.2), (sRot_mem_B2T n g _).2 ⟨hj, hb, q, hq, hqS, rfl⟩, rfl⟩

/-- The least candidate-move distance `sRotB2dm` is unchanged by rotating the occupancy by `r`. The rotation preserves `kk` (`hK`) and shifts robot indices by `s` (`hS`), so the candidate moves and their distances are the same up to reindexing, and the fold of `min` over them agrees. Requires `0 < n` and `0 < kk n g` so that the robot indices and gaps are meaningful. -/
theorem sRot_B2dm_rot (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (hn : 0 < n) (hk : 0 < kk n g)
    (hK : kk n (fun z => g (fw n r z)) = kk n g) (s : ℕ)
    (hS : ∀ j, fw n r (pj n (fun z => g (fw n r z)) j) = pj n g (j + s)) : sRotB2dm n (fun z => g (fw n r z)) = sRotB2dm n g := by
  unfold sRotB2dm
  apply sRot_foldr_min_eq
  intro a
  rw [sRot_mem_B2dm_set, sRot_mem_B2dm_set, hK, sRot_B2s_rot n g r hn hk hK s hS, sRot_B2S_rot n g r hn hk hK s hS]
  apply sRot_transfer _ s hk
  · intro j _
    rw [setupRot_bsize n g r hn hk hK s hS, sRot_ex_nbBlk_rot n g r hn hk hK s hS]
  · intro a b h
    rw [sRot_bsize_congr n g a b h, sRot_nbBlk_congr n g a b h]

/-- Type B2 players commute with a rotation: `(x, y)` is a player of the rotated occupancy `fun z => g (fw n r z)` exactly when `(fw n r x, fw n r y)` is a player of `g`. The rotation preserves `kk` (`hK`) and shifts robot indices by `s` (`hS`), so the least block size, largest neighbouring size, least candidate distance, views and candidate moves all transfer, with nodes moved by `fw n r`. Requires `0 < n` and `0 < kk n g`, and `x < n`, `y < n` so that `fw n r x` and `fw n r y` are genuine nodes. -/
theorem setupRot_B2' (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (hn : 0 < n) (hk : 0 < kk n g)
    (hK : kk n (fun z => g (fw n r z)) = kk n g) (s : ℕ)
    (hS : ∀ j, fw n r (pj n (fun z => g (fw n r z)) j) = pj n g (j + s)) (x y : ℕ) (hx : x < n) (hy : y < n) :
    (x, y) ∈ playersB2 n (fun z => g (fw n r z)) ↔ (fw n r x, fw n r y) ∈ playersB2 n g := by
  have : NeZero n := ⟨by omega⟩
  rw [sRot_mem_playersB2, sRot_mem_playersB2, hK]
  have hW : ∀ j, sRotB2W n (fun z => g (fw n r z)) j ↔ sRotB2W n g (j + s) := by
    intro j
    unfold sRotB2W
    rw [hK, sRot_B2s_rot n g r hn hk hK s hS, sRot_B2S_rot n g r hn hk hK s hS, sRot_B2dm_rot n g r hn hk hK s hS]
    apply sRot_all_transfer _ s hk
    · intro j2 _
      rw [setupRot_bsize n g r hn hk hK s hS, setupRot_rview n g r hn hk hK s hS, setupRot_rview n g r hn hk hK s hS]
      constructor
      · intro h q hq hb hq1 hq2
        obtain ⟨q', hq', rfl⟩ := (sRot_mem_nbBlk_rot n g r hn hk hK s hS j2 q).1 hq
        exact h q' hq' hb hq1 hq2
      · intro h q' hq' hb hq1 hq2
        exact h _ ((sRot_mem_nbBlk_rot n g r hn hk hK s hS j2 _).2 ⟨q', hq', rfl⟩) hb hq1 hq2
    · intro a b h
      rw [sRot_bsize_congr n g a b h, sRot_nbBlk_congr n g a b h, sRot_rview_congr n g a b h]
  rw [sRot_B2s_rot n g r hn hk hK s hS, sRot_B2S_rot n g r hn hk hK s hS, sRot_B2dm_rot n g r hn hk hK s hS]
  apply sRot_transfer _ s hk
  · intro j _
    rw [setupRot_bsize n g r hn hk hK s hS, hW, sRot_ex_nbBlk_rot n g r hn hk hK s hS, ← hS,
      sRot_fw_iff n r _ _ (sRot_pj_lt n g r hn hk hK s hS j) hx]
    apply and_congr_right; intro _; apply and_congr_right; intro _
    constructor
    · rintro ⟨q, hq, h1, h2, h3, h4⟩; exact ⟨q, hq, h1, h2, h3, by rw [h4]⟩
    · rintro ⟨q, hq, h1, h2, h3, h4⟩
      exact ⟨q, hq, h1, h2, h3, (sRot_fw_iff n r _ _ (sRot_nbBlk_lt n _ j q hq) hy).1 h4⟩
  · intro a b h
    unfold sRotB2W
    rw [sRot_bsize_congr n g a b h, sRot_nbBlk_congr n g a b h, exc_pj_congr n g a b h,
      sRot_rview_congr n g a b h]


/-! ### Type D (Tower-Creation players) -/

/-- The Tower-Creation players of one block `b`. -/
def sRotTC (n : ℕ) (g : ℕ → ℕ) (b : List ℕ) : List (ℕ × ℕ) :=
  let m := b.length
  if m % 2 = 1 then
    let c := b.getD (m / 2) 0
    let l := b.getD (m / 2 - 1) 0
    let r := b.getD (m / 2 + 1) 0
    (if lexLe (viewAt n g r) (viewAt n g l) then [(c, l)] else []) ++
      (if lexLe (viewAt n g l) (viewAt n g r) then [(c, r)] else [])
  else
    [(b.getD (m / 2 - 1) 0, b.getD (m / 2 - 2) 0), (b.getD (m / 2) 0, b.getD (m / 2 + 1) 0)]

/-- Membership in the Tower-Creation players `tcPlayers n g`: `(x, y)` is a player exactly when some first robot `f < kk n g` (so `firstOf n g f = f % kk n g`, i.e. `f` is the first robot of its block) has `(x, y)` in `sRotTC n g (blockNodes n g f)`, the Tower-Creation moves read off the nodes of `f`'s block. -/
theorem sRot_mem_tcPlayers (n : ℕ) (g : ℕ → ℕ) (x y : ℕ) :
    (x, y) ∈ tcPlayers n g ↔ ∃ f < kk n g, firstOf n g f = f % kk n g ∧
      (x, y) ∈ sRotTC n g (blockNodes n g f) := by
  show (x, y) ∈ (firsts n g).flatMap (fun f => sRotTC n g (blockNodes n g f)) ↔ _
  simp only [List.mem_flatMap, firsts, robots, List.mem_filter, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨f, ⟨hf, h1⟩, h2⟩; exact ⟨f, hf, by rw [Nat.mod_eq_of_lt hf]; exact h1, h2⟩
  · rintro ⟨f, hf, h1, h2⟩; exact ⟨f, ⟨hf, by rw [h1, Nat.mod_eq_of_lt hf]⟩, h2⟩

/-- Looking up index `i` in `l.map f` (defaulting to `0`) applies `f` to the `i`-th entry of `l` (defaulting to `0`): `(l.map f).getD i 0 = f (l.getD i 0)`. Requires `i < l.length` so that `i` is a genuine index. -/
theorem sRot_getD_map (l : List ℕ) (f : ℕ → ℕ) (i : ℕ) (hi : i < l.length) :
    (l.map f).getD i 0 = f (l.getD i 0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi]
  rfl

/-- The Tower-Creation moves `sRotTC` of a block `b` commute with a rotation: mapping each pair of `sRotTC n (fun z => g (fw n r z)) b` by `fw n r` gives `sRotTC n g (b.map (fw n r))`, the moves for the block whose nodes are moved by `fw n r`. The view comparisons at the central nodes transfer by `setupRot_viewAt`. Requires `0 < n` and `3 ≤ b.length` so that the central indices read by `sRotTC` are genuine. -/
theorem sRot_TC_rot (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (hn : 0 < n) (b : List ℕ) (hb : 3 ≤ b.length) :
    (sRotTC n (fun z => g (fw n r z)) b).map (fun p => (fw n r p.1, fw n r p.2)) = sRotTC n g (b.map (fw n r)) := by
  unfold sRotTC
  simp only [List.length_map]
  split
  · rw [sRot_getD_map _ _ _ (by omega), sRot_getD_map _ _ _ (by omega), sRot_getD_map _ _ _ (by omega),
      ← setupRot_viewAt n g r _ hn, ← setupRot_viewAt n g r _ hn]
    simp only [List.map_append]
    congr 1 <;> split <;> rfl
  · rw [sRot_getD_map _ _ _ (by omega), sRot_getD_map _ _ _ (by omega), sRot_getD_map _ _ _ (by omega),
      sRot_getD_map _ _ _ (by omega)]
    rfl

/-- Every Tower-Creation move `p ∈ sRotTC n g b` stays on genuine nodes of the ring: `p.1 < n` and `p.2 < n`. Each component of `p` is a `getD` entry of `b`, hence either an entry of `b` (below `n` by `hb`) or the default `0` (below `n` by `hn`). -/
theorem sRot_TC_lt (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (b : List ℕ) (hb : ∀ z ∈ b, z < n)
    (p : ℕ × ℕ) (hp : p ∈ sRotTC n g b) : p.1 < n ∧ p.2 < n := by
  have hg : ∀ i, b.getD i 0 < n := by
    intro i
    rw [List.getD_eq_getElem?_getD]
    rcases h : b[i]? with _ | z
    · simpa using hn
    · simpa using hb z (List.mem_of_getElem? h)
  unfold sRotTC at hp
  dsimp only at hp
  split at hp
  · simp only [List.mem_append] at hp
    rcases hp with hp | hp <;> split at hp <;> simp at hp <;> subst hp <;> exact ⟨hg _, hg _⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact ⟨hg _, hg _⟩

/-- The nodes of a block depend only on the starting robot modulo `kk n g`: if `a % kk n g = b % kk n g`, then `blockNodes n g a = blockNodes n g b`, because the block size and the successive robot positions `pj n g` are periodic mod `kk n g`. -/
theorem sRot_blockNodes_congr (n : ℕ) (g : ℕ → ℕ) (a b : ℕ) (h : a % kk n g = b % kk n g) :
    blockNodes n g a = blockNodes n g b := by
  unfold blockNodes
  rw [sRot_bsize_congr n g a b h]
  apply List.map_congr_left
  intro t _
  exact exc_pj_congr n g _ _ (Nat.ModEq.add_right t h)

/-- The nodes of a block commute with a rotation: mapping the nodes of block `f` of the rotated occupancy `fun z => g (fw n r z)` by `fw n r` gives the nodes of block `f + s` of `g`. The rotation preserves `kk` (`hK`) and shifts robot indices by `s` (`hS`), and block sizes transfer with the shift. Requires `0 < n` and `0 < kk n g`. -/
theorem sRot_blockNodes_rot (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (hn : 0 < n) (hk : 0 < kk n g)
    (hK : kk n (fun z => g (fw n r z)) = kk n g) (s : ℕ)
    (hS : ∀ j, fw n r (pj n (fun z => g (fw n r z)) j) = pj n g (j + s)) (f : ℕ) :
    (blockNodes n (fun z => g (fw n r z)) f).map (fw n r) = blockNodes n g (f + s) := by
  unfold blockNodes
  rw [List.map_map, setupRot_bsize n g r hn hk hK s hS]
  apply List.map_congr_left
  intro t _
  simp only [Function.comp, hS]
  congr 1; omega

/-- Type D (Tower-Creation) players commute with a rotation: `(x, y)` is a player of the rotated occupancy `fun z => g (fw n r z)` exactly when `(fw n r x, fw n r y)` is a player of `g`. The rotation preserves `kk` (`hK`) and shifts robot indices by `s` (`hS`); `hbig` says every first robot of a block of `g` has block size at least `3`, so the central indices read by `sRotTC` are genuine after the shift. Requires `0 < n` and `0 < kk n g`, and `x < n`, `y < n` so that `fw n r x` and `fw n r y` are genuine nodes. -/
theorem setupRot_D' (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (hn : 0 < n) (hk : 0 < kk n g)
    (hK : kk n (fun z => g (fw n r z)) = kk n g) (s : ℕ)
    (hS : ∀ j, fw n r (pj n (fun z => g (fw n r z)) j) = pj n g (j + s)) (hbig : ∀ f ∈ firsts n g, 3 ≤ bsize n g f)
    (x y : ℕ) (hx : x < n) (hy : y < n) :
    (x, y) ∈ tcPlayers n (fun z => g (fw n r z)) ↔ (fw n r x, fw n r y) ∈ tcPlayers n g := by
  have : NeZero n := ⟨by omega⟩
  rw [sRot_mem_tcPlayers, sRot_mem_tcPlayers, hK]
  apply sRot_transfer _ s hk
  · intro f hf
    have e1 : firstOf n (fun z => g (fw n r z)) f = f % kk n g ↔ firstOf n g (f + s) = (f + s) % kk n g := by
      rw [← setupRot_firstOf n g r hn hk hK s hS, Nat.mod_eq_of_lt hf]
      exact ⟨fun h => by rw [h], fun h => sRot_mod_inj _ s _ _ (setupRot_firstOf_lt n g r hn hk hK s hS f) hf h⟩
    rw [e1]
    apply and_congr_right
    intro hfirst
    have hb3 : 3 ≤ bsize n g (f + s) := by
      rw [sRot_bsize_congr n g _ _ (Nat.mod_mod (f + s) (kk n g)).symm]
      apply hbig
      simp only [firsts, robots, List.mem_filter, List.mem_range, beq_iff_eq]
      exact ⟨Nat.mod_lt _ hk, by rw [sRot_firstOf_congr n g _ (f + s) (Nat.mod_mod _ _), hfirst]⟩
    have hlen : 3 ≤ (blockNodes n (fun z => g (fw n r z)) f).length := by
      unfold blockNodes; rw [List.length_map, List.length_range, setupRot_bsize n g r hn hk hK s hS]; exact hb3
    rw [← sRot_blockNodes_rot n g r hn hk hK s hS, ← sRot_TC_rot n g r hn _ hlen, List.mem_map]
    constructor
    · intro h; exact ⟨_, h, rfl⟩
    · rintro ⟨p, hp, hpe⟩
      have hlt := sRot_TC_lt n _ hn _ (fun z hz => by
        unfold blockNodes at hz
        obtain ⟨t, -, rfl⟩ := List.mem_map.mp hz
        exact sRot_pj_lt n g r hn hk hK s hS _) p hp
      simp only [Prod.mk.injEq] at hpe
      have e1 := sRot_fw_inj n r _ _ hlt.1 hx hpe.1
      have e2 := sRot_fw_inj n r _ _ hlt.2 hy hpe.2
      rw [← e1, ← e2]; exact hp
  · intro a b h
    rw [sRot_firstOf_congr n g a b h, sRot_blockNodes_congr n g a b h, h]


/-! ### Type B1: leaders, symmetry, the axis and the mirror -/

/-- Lexicographic `≤` on lists of naturals is transitive: if `lexLe l m = true` and `lexLe m p = true`, then `lexLe l p = true`. -/
theorem sRot_lexLe_trans : ∀ (l m p : List ℕ), lexLe l m = true → lexLe m p = true → lexLe l p = true
  | [], _, _, _, _ => by simp [lexLe]
  | _ :: _, [], _, h, _ => by simp [lexLe] at h
  | _ :: _, _ :: _, [], _, h => by simp [lexLe] at h
  | a :: l, b :: m, c :: p, h1, h2 => by
    simp only [lexLe, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h1 h2 ⊢
    rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
    · left; omega
    · left; exact h1
    · left; exact h2
    · right; exact ⟨rfl, sRot_lexLe_trans l m p h1 h2⟩

/-- Among any finite initial range of list-valued data, some index is maximal: for every `m` there is `j ≤ m` with `lexLe (v j') (v j) = true` for all `j' ≤ m`, using transitivity and totality of `lexLe`. -/
theorem sRot_exists_max (v : ℕ → List ℕ) : ∀ m : ℕ, ∃ j ≤ m, ∀ j' ≤ m, lexLe (v j') (v j) = true
  | 0 => ⟨0, le_rfl, fun j' hj' => by rw [Nat.le_zero.mp hj']; exact lexLe_refl _⟩
  | m + 1 => by
    obtain ⟨j, hj, hmax⟩ := sRot_exists_max v m
    by_cases h : lexLe (v j) (v (m + 1)) = true
    · refine ⟨m + 1, le_rfl, fun j' hj' => ?_⟩
      rcases Nat.lt_or_ge j' (m + 1) with h' | h'
      · exact sRot_lexLe_trans _ _ _ (hmax j' (by omega)) h
      · rw [show j' = m + 1 by omega]; exact lexLe_refl _
    · refine ⟨j, by omega, fun j' hj' => ?_⟩
      rcases Nat.lt_or_ge j' (m + 1) with h' | h'
      · exact hmax j' (by omega)
      · rw [show j' = m + 1 by omega]; exact fb_lexLe_total _ _ (by simpa using h)

/-- Some robot is a leader: when `0 < kk n g`, there is `j < kk n g` with `leader n g j = true`, i.e. whose view `rview n g j` is lexicographically maximal (`lexLe`) among the views of all `kk n g` robots. -/
theorem sRot_leader_exists (n : ℕ) (g : ℕ → ℕ) (hk : 0 < kk n g) : ∃ j < kk n g, leader n g j = true := by
  obtain ⟨j, hj, hmax⟩ := sRot_exists_max (rview n g) (kk n g - 1)
  refine ⟨j, by omega, ?_⟩
  unfold leader
  rw [List.all_eq_true]
  intro j' hj'
  exact hmax j' (by have := List.mem_range.mp hj'; omega)

theorem sRot_len_one (K : ℕ) (p : ℕ → Bool) :
    ((List.range K).filter p).length = 1 ↔ ∃ j < K, p j = true ∧ ∀ j' < K, p j' = true → j' = j := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h
    have hm : a ∈ (List.range K).filter p := by rw [ha]; exact List.mem_singleton_self a
    rw [List.mem_filter, List.mem_range] at hm
    refine ⟨a, hm.1, hm.2, fun j' hj' hp => ?_⟩
    have : j' ∈ (List.range K).filter p := List.mem_filter.mpr ⟨List.mem_range.mpr hj', hp⟩
    rw [ha] at this
    exact List.mem_singleton.mp this
  · rintro ⟨j, hj, hp, huniq⟩
    have hnd : ((List.range K).filter p).Nodup := List.nodup_range.filter _
    have hrep : (List.range K).filter p = List.replicate ((List.range K).filter p).length j := by
      rw [List.eq_replicate_iff]
      refine ⟨rfl, fun b hb => ?_⟩
      rw [List.mem_filter, List.mem_range] at hb
      exact huniq b hb.1 hb.2
    rw [hrep, List.nodup_replicate] at hnd
    have hmem : j ∈ (List.range K).filter p := List.mem_filter.mpr ⟨List.mem_range.mpr hj, hp⟩
    have := List.length_pos_of_mem hmem
    omega

theorem sRot_leaders_one (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (hn : 0 < n) (hk : 0 < kk n g)
    (hK : kk n (fun z => g (fw n r z)) = kk n g) (s : ℕ)
    (hS : ∀ j, fw n r (pj n (fun z => g (fw n r z)) j) = pj n g (j + s)) :
    ((robots n (fun z => g (fw n r z))).filter (leader n (fun z => g (fw n r z)))).length = 1 ↔
      ((robots n g).filter (leader n g)).length = 1 := by
  unfold robots
  rw [hK, sRot_len_one, sRot_len_one]
  simp only [setupRot_leader n g r hn hk hK s hS]
  constructor
  · rintro ⟨j, hj, hl, hu⟩
    refine ⟨(j + s) % kk n g, Nat.mod_lt _ hk, by rw [sRot_leader_congr n g _ _ (Nat.mod_mod _ _)]; exact hl, ?_⟩
    intro j'' hj'' hl''
    obtain ⟨j', hj', e⟩ := sRot_shift_surj _ s j'' hk hj''
    rw [← e, hu j' hj' (by rw [sRot_leader_congr n g _ ((j' + s) % kk n g) (Nat.mod_mod _ _).symm, e]; exact hl'')]
  · rintro ⟨j, hj, hl, hu⟩
    obtain ⟨j', hj', e⟩ := sRot_shift_surj _ s j hk hj
    refine ⟨j', hj', by rw [sRot_leader_congr n g _ ((j' + s) % kk n g) (Nat.mod_mod _ _).symm, e]; exact hl, ?_⟩
    intro j'' hj'' hl''
    have := hu _ (Nat.mod_lt _ hk) (by rw [sRot_leader_congr n g _ _ (Nat.mod_mod _ _)]; exact hl'')
    rw [← e] at this
    exact sRot_mod_inj _ s _ _ hj'' hj' this

theorem sRot_kind_B1 (n : ℕ) (g : ℕ → ℕ) (h : kind n g = .B1) :
    ∀ j < kk n g, bsize n g j = bsize n g 0 := by
  unfold kind at h
  by_cases h1 : (robots n g).any (isolated n g) = true
  · simp only [h1, ↓reduceIte] at h; exact absurd h (by decide)
  simp only [h1, ↓reduceIte, Bool.false_eq_true] at h
  by_cases h2 : (robots n g).any (fun j => !leading n g j) = true
  · simp only [h2, ↓reduceIte] at h
    by_cases h3 : (robots n g).all (fun j => bsize n g j == bsize n g 0) = true
    · intro j hj
      have := List.all_eq_true.mp h3 j (List.mem_range.mpr hj)
      simpa using this
    · simp only [h3, ↓reduceIte, Bool.false_eq_true] at h; exact absurd h (by decide)
  · simp only [h2, ↓reduceIte, Bool.false_eq_true] at h; split_ifs at h

/-- The configuration is symmetric about the node `a`. -/
def sRotSym (n : ℕ) (g : ℕ → ℕ) (a : ℕ) : Prop := ∀ x < n, g (bw n a x) = g x

theorem sRot_sym_zmod (n : ℕ) [NeZero n] (g : ℕ → ℕ) (a : ℕ) :
    sRotSym n g a ↔ ∀ z : ZMod n, g ((a : ZMod n) - z).val = g z.val := by
  constructor
  · intro h z
    have := h z.val (ZMod.val_lt z)
    rwa [fb_bw_cast n a _ (ZMod.val_lt z), ZMod.natCast_zmod_val] at this
  · intro h x hx
    have := h (x : ZMod n)
    rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hx, ← fb_bw_cast n a x hx] at this

theorem sRot_axis_spec (n : ℕ) (g : ℕ → ℕ) (h : ∃ a < n, sRotSym n g a) :
    axis n g < n ∧ sRotSym n g (axis n g) := by
  obtain ⟨a0, ha0, hs0⟩ := h
  unfold axis
  rcases hf : (List.range n).find? (fun a => (List.range n).all fun x => g (bw n a x) == g x)
    with _ | a
  · exfalso
    have := List.find?_eq_none.mp hf a0 (List.mem_range.mpr ha0)
    apply this
    rw [List.all_eq_true]
    intro x hx
    simpa using hs0 x (List.mem_range.mp hx)
  · have h1 := List.find?_some hf
    have h2 := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    refine ⟨h2, fun x hx => ?_⟩
    have := List.all_eq_true.mp h1 x (List.mem_range.mpr hx)
    simpa using this

theorem sRot_sym_unique {n k : ℕ} [NeZero n] (hc : Nat.Coprime n k) (g : ℕ → ℕ)
    (hs : ∑ z : ZMod n, g z.val = k) (a b : ℕ) (ha : a < n) (hb : b < n)
    (hsa : sRotSym n g a) (hsb : sRotSym n g b) : a = b :=
  eq_of_cast_eq ha hb (reflection_unique hc (fun w => g w.val) hs _ _
    ((sRot_sym_zmod n g a).1 hsa) ((sRot_sym_zmod n g b).1 hsb))

theorem sRot_sym_rot (n : ℕ) [NeZero n] (g : ℕ → ℕ) (r b : ℕ) :
    sRotSym n (fun z => g (fw n r z)) b ↔ sRotSym n g ((b : ZMod n) + 2 * r).val := by
  rw [sRot_sym_zmod, sRot_sym_zmod, ZMod.natCast_zmod_val]
  have e : ∀ w : ZMod n, g (fw n r w.val) = g ((r : ZMod n) + w).val := by
    intro w; rw [fb_fw_cast, ZMod.natCast_zmod_val]
  simp only [e]
  constructor
  · intro h w
    have := h (w - r)
    rw [show (r : ZMod n) + (b - (w - r)) = b + 2 * r - w by ring,
      show (r : ZMod n) + (w - r) = w by ring] at this
    exact this
  · intro h z
    have := h (r + z)
    rw [show (b : ZMod n) + 2 * r - (r + z) = r + (b - z) by ring] at this
    exact this

theorem sRot_sym_of_leaders {n k : ℕ} [NeZero n] (hc : Nat.Coprime n k) (g : ℕ → ℕ)
    (hD : ∀ x < n, g x ≤ 1) (hs : ∑ z : ZMod n, g z.val = k) (hk : 0 < kk n g)
    (a b : ℕ) (ha : a < kk n g) (hb : b < kk n g) (hab : a ≠ b)
    (hla : leader n g a = true) (hlb : leader n g b = true) : ∃ c < n, sRotSym n g c := by
  have hpa := (pj_occupied n g hk a).1
  have hpb := (pj_occupied n g hk b).1
  have hne : pj n g a ≠ pj n g b := fun e => hab (fb_pj_inj n g hk a b ha hb e)
  have hv := fb_view_refl hc g hD hs _ _ hpa hpb hne (fb_leader_view n g a b ha hb hla hlb)
  refine ⟨(((pj n g a : ℕ) : ZMod n) + (pj n g b : ℕ)).val, ZMod.val_lt _, ?_⟩
  rw [sRot_sym_zmod, ZMod.natCast_zmod_val]
  exact hv

theorem sRot_mirror_spec (n : ℕ) (g : ℕ → ℕ) (hk : 0 < kk n g) (hax : sRotSym n g (axis n g)) (j : ℕ) :
    mirror n g j < kk n g ∧ pj n g (mirror n g j) = bw n (axis n g) (pj n g j) := by
  have hn : 0 < n := by have := (pj_occupied n g hk 0).1; omega
  have hp := pj_occupied n g hk j
  have hw : bw n (axis n g) (pj n g j) ∈ occ n g := by
    rw [mem_occ]; exact ⟨Nat.mod_lt _ hn, by rw [hax _ hp.1]; exact hp.2⟩
  have hlt : mirror n g j < kk n g := List.idxOf_lt_length_iff.mpr hw
  refine ⟨hlt, ?_⟩
  show (occ n g).getD (mirror n g j % kk n g) 0 = _
  rw [Nat.mod_eq_of_lt hlt]
  show (occ n g).getD ((occ n g).idxOf (bw n (axis n g) (pj n g j))) 0 = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr hw),
    Option.getD_some]
  exact List.getElem_idxOf _

theorem sRot_mirror_congr (n : ℕ) (g : ℕ → ℕ) (a b : ℕ) (h : a % kk n g = b % kk n g) :
    mirror n g a = mirror n g b := by unfold mirror; rw [exc_pj_congr n g a b h]

theorem sRot_pj_mod_inj (n : ℕ) (g : ℕ → ℕ) (hk : 0 < kk n g) (a b : ℕ) (h : pj n g a = pj n g b) :
    a % kk n g = b % kk n g := by
  rw [exc_pj_congr n g a (a % kk n g) (Nat.mod_mod _ _).symm,
    exc_pj_congr n g b (b % kk n g) (Nat.mod_mod _ _).symm] at h
  exact fb_pj_inj n g hk _ _ (Nat.mod_lt _ hk) (Nat.mod_lt _ hk) h

/-- Under a rotation of a symmetric configuration the mirror robots shift. -/
theorem sRot_mirror_rot (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (hn : 0 < n) (hk : 0 < kk n g)
    (hK : kk n (fun z => g (fw n r z)) = kk n g) (s : ℕ)
    (hS : ∀ j, fw n r (pj n (fun z => g (fw n r z)) j) = pj n g (j + s)) {k : ℕ} (hc : Nat.Coprime n k)
    (hsum : ∑ z ∈ Finset.range n, g z = k) (hsym : ∃ c < n, sRotSym n g c) (j : ℕ) :
    (mirror n (fun z => g (fw n r z)) j + s) % kk n g = mirror n g (j + s) := by
  have : NeZero n := ⟨by omega⟩
  have hs := fb_sum_zmod n k g hsum
  obtain ⟨c, hc', hsc⟩ := hsym
  have hax := sRot_axis_spec n g ⟨c, hc', hsc⟩
  have hsym' : ∃ c < n, sRotSym n (fun z => g (fw n r z)) c := by
    refine ⟨(((axis n g : ℕ) : ZMod n) - 2 * r).val, ZMod.val_lt _, ?_⟩
    rw [sRot_sym_rot, ZMod.natCast_zmod_val, sub_add_cancel, ZMod.val_natCast,
      Nat.mod_eq_of_lt hax.1]
    exact hax.2
  have hax' := sRot_axis_spec n (fun z => g (fw n r z)) hsym'
  have hrel : axis n g = (((axis n (fun z => g (fw n r z)) : ℕ) : ZMod n) + 2 * r).val :=
    sRot_sym_unique hc g hs _ _ hax.1 (ZMod.val_lt _) hax.2 ((sRot_sym_rot n g r _).1 hax'.2)
  have hk' : 0 < kk n (fun z => g (fw n r z)) := hK ▸ hk
  obtain ⟨hm', hpm'⟩ := sRot_mirror_spec n (fun z => g (fw n r z)) hk' hax'.2 j
  obtain ⟨hm, hpm⟩ := sRot_mirror_spec n g hk hax.2 (j + s)
  have key : pj n g (mirror n (fun z => g (fw n r z)) j + s) = pj n g (mirror n g (j + s)) := by
    rw [← hS, hpm', hpm, ← hS]
    apply eq_of_cast_eq (sRot_fw_lt n _ _) (sRot_bw_lt n _ _)
    rw [sRot_fw_cast, sRot_bw_cast, sRot_bw_cast, sRot_fw_cast, hrel, ZMod.natCast_zmod_val]
    ring
  rw [sRot_pj_mod_inj n g hk _ _ key, Nat.mod_eq_of_lt hm]


/-! ### Type B1: the three branches -/

/-- The candidates of type B1 with blocks of size 2. -/
def sRotB1Qb (n : ℕ) (g : ℕ → ℕ) (j : ℕ) : Bool :=
  firstOf n g (mirror n g j) != firstOf n g j &&
    decide (3 ≤ blocksBetween n g j (mirror n g j)) &&
      decide (3 ≤ blocksBetween n g (mirror n g j) j)

/-- The candidates of type B1 with larger blocks. -/
def sRotB1Cb (n : ℕ) (g : ℕ → ℕ) (j : ℕ) : Bool :=
  (link n g j != link n g (j + kk n g - 1)) && (mirror n g j != j) &&
    ((mirror n g j + kk n g - j) % kk n g != 1) &&
      ((mirror n g j + kk n g - j) % kk n g != kk n g - 1)

/-- The distance from robot `j` to its mirror robot. -/
def sRotB1dist (n : ℕ) (g : ℕ → ℕ) (j : ℕ) : ℕ :=
  min ((pj n g (mirror n g j) + n - pj n g j) % n) ((pj n g j + n - pj n g (mirror n g j)) % n)

/-- The least such distance over the candidates. -/
def sRotB1dm (n : ℕ) (g : ℕ → ℕ) : ℕ :=
  (((robots n g).filter (sRotB1Cb n g)).map (sRotB1dist n g)).foldr min n

theorem sRot_mem_B1_one (n : ℕ) (g : ℕ → ℕ) (x y : ℕ)
    (h : ((robots n g).filter (leader n g)).length = 1) :
    (x, y) ∈ playersB1 n g ↔ ∃ j < kk n g, leader n g j = true ∧ pj n g j = x ∧ outward n g j = y := by
  unfold playersB1
  dsimp only
  simp only [h, ↓reduceIte]
  simp only [robots, List.mem_map, List.mem_filter, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨j, ⟨hj, hl⟩, h1, h2⟩; exact ⟨j, hj, hl, h1, h2⟩
  · rintro ⟨j, hj, hl, h1, h2⟩; exact ⟨j, ⟨hj, hl⟩, h1, h2⟩

theorem sRot_mem_B1_two (n : ℕ) (g : ℕ → ℕ) (x y : ℕ)
    (h : ¬ ((robots n g).filter (leader n g)).length = 1) (h2 : bsize n g 0 = 2) :
    (x, y) ∈ playersB1 n g ↔ ∃ j < kk n g, sRotB1Qb n g j = true ∧
      (∀ j' < kk n g, sRotB1Qb n g j' = true → lexLe (rview n g j) (rview n g j') = true) ∧
        pj n g j = x ∧ outward n g j = y := by
  unfold playersB1
  dsimp only
  simp only [h, h2, ↓reduceIte]
  show (x, y) ∈ (((robots n g).filter (sRotB1Qb n g)).filter fun j =>
    ((robots n g).filter (sRotB1Qb n g)).all fun j' => lexLe (rview n g j) (rview n g j')).map
      (fun j => (pj n g j, outward n g j)) ↔ _
  simp only [robots, List.mem_map, List.mem_filter, List.mem_range, Prod.mk.injEq,
    List.all_eq_true, and_imp]
  constructor
  · rintro ⟨j, ⟨⟨hj, hq⟩, hall⟩, h1, h2⟩; exact ⟨j, hj, hq, hall, h1, h2⟩
  · rintro ⟨j, hj, hq, hall, h1, h2⟩; exact ⟨j, ⟨⟨hj, hq⟩, hall⟩, h1, h2⟩

theorem sRot_mem_B1_three (n : ℕ) (g : ℕ → ℕ) (x y : ℕ)
    (h : ¬ ((robots n g).filter (leader n g)).length = 1) (h2 : ¬ bsize n g 0 = 2) :
    (x, y) ∈ playersB1 n g ↔ ∃ j < kk n g, sRotB1Cb n g j = true ∧
      sRotB1dist n g j = sRotB1dm n g ∧ pj n g j = x ∧ outward n g j = y := by
  unfold playersB1
  dsimp only
  simp only [h, h2, ↓reduceIte]
  show (x, y) ∈ (((robots n g).filter (sRotB1Cb n g)).filter fun j =>
    sRotB1dist n g j == sRotB1dm n g).map (fun j => (pj n g j, outward n g j)) ↔ _
  simp only [robots, List.mem_map, List.mem_filter, List.mem_range, Prod.mk.injEq, beq_iff_eq]
  constructor
  · rintro ⟨j, ⟨⟨hj, hq⟩, hd⟩, h1, h2⟩; exact ⟨j, hj, hq, hd, h1, h2⟩
  · rintro ⟨j, hj, hq, hd, h1, h2⟩; exact ⟨j, ⟨⟨hj, hq⟩, hd⟩, h1, h2⟩

theorem sRot_diff_mod (K s F L : ℕ) (hF : F < K) (hL : L < K) :
    ((F + s) % K + K - (L + s) % K) % K = (F + K - L) % K := by
  have hK : 0 < K := by omega
  have hs := Nat.mod_lt s hK
  have e : ∀ X, X < K → (X + s) % K = if X + s % K < K then X + s % K else X + s % K - K := by
    intro X hX
    rw [Nat.add_mod, Nat.mod_eq_of_lt hX]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [sub_mod_eq K _ _ (Nat.mod_lt _ hK) (Nat.mod_lt _ hK), sub_mod_eq K _ _ hL hF, e F hF, e L hL]
  split_ifs <;> omega

theorem sRot_blocksBetween_congr (n : ℕ) (g : ℕ → ℕ) (a a' b b' : ℕ) (ha : a % kk n g = a' % kk n g)
    (hb : b % kk n g = b' % kk n g) : blocksBetween n g a b = blocksBetween n g a' b' := by
  unfold blocksBetween
  rw [sRot_lastOf_congr n g a a' ha, sRot_firstOf_congr n g b b' hb]

theorem sRot_blocksBetween_rot (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (hn : 0 < n) (hk : 0 < kk n g)
    (hK : kk n (fun z => g (fw n r z)) = kk n g) (s : ℕ)
    (hS : ∀ j, fw n r (pj n (fun z => g (fw n r z)) j) = pj n g (j + s)) (a b : ℕ) :
    blocksBetween n (fun z => g (fw n r z)) a b = blocksBetween n g (a + s) (b + s) := by
  unfold blocksBetween
  rw [hK, ← setupRot_firstOf n g r hn hk hK s hS b, ← setupRot_lastOf n g r hn hk hK s hS a,
    sRot_diff_mod _ s _ _ (setupRot_firstOf_lt n g r hn hk hK s hS b) (by rw [← hK]; exact Nat.mod_lt _ (hK ▸ hk))]
  congr 1
  apply List.filter_congr
  intro t _
  congr 1
  have hL : lastOf n (fun z => g (fw n r z)) a < kk n g := by rw [← hK]; exact Nat.mod_lt _ (hK ▸ hk)
  have e1 : firstOf n g ((lastOf n (fun z => g (fw n r z)) a + s) % kk n g + t) =
      (firstOf n (fun z => g (fw n r z)) (lastOf n (fun z => g (fw n r z)) a + t) + s) % kk n g := by
    rw [setupRot_firstOf n g r hn hk hK s hS]
    apply sRot_firstOf_congr
    rw [Nat.mod_add_mod, show lastOf n (fun z => g (fw n r z)) a + s + t = lastOf n (fun z => g (fw n r z)) a + t + s by omega]
  have e2 : ((lastOf n (fun z => g (fw n r z)) a + s) % kk n g + t) % kk n g = ((lastOf n (fun z => g (fw n r z)) a + t) % kk n g + s) % kk n g := by
    rw [Nat.mod_add_mod, Nat.mod_add_mod, show lastOf n (fun z => g (fw n r z)) a + s + t = lastOf n (fun z => g (fw n r z)) a + t + s by omega]
  rw [e1, e2]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact ⟨fun h => by rw [h], fun h => sRot_mod_inj _ s _ _ (setupRot_firstOf_lt n g r hn hk hK s hS _)
    (Nat.mod_lt _ hk) h⟩

theorem sRot_dist_rot (n : ℕ) [NeZero n] (r a b : ℕ) (hb : b < n) :
    (fw n r a + n - fw n r b) % n = (a + n - b) % n := by
  rw [sRot_dist_cast n _ _ (sRot_fw_lt n _ _), sRot_dist_cast n _ _ hb, sRot_fw_cast, sRot_fw_cast]
  ring_nf

theorem setupRot_B1' (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (hn : 0 < n) (hk : 0 < kk n g)
    (hK : kk n (fun z => g (fw n r z)) = kk n g) (s : ℕ)
    (hS : ∀ j, fw n r (pj n (fun z => g (fw n r z)) j) = pj n g (j + s)) {k : ℕ} (hc : Nat.Coprime n k)
    (hsum : ∑ z ∈ Finset.range n, g z = k) (hfree : ∀ z < n, g z ≤ 1) (hB1 : kind n g = .B1)
    (x y : ℕ) (hx : x < n) (hy : y < n) :
    (x, y) ∈ playersB1 n (fun z => g (fw n r z)) ↔ (fw n r x, fw n r y) ∈ playersB1 n g := by
  have : NeZero n := ⟨by omega⟩
  have hs := fb_sum_zmod n k g hsum
  by_cases h1 : ((robots n g).filter (leader n g)).length = 1
  · rw [sRot_mem_B1_one _ _ _ _ ((sRot_leaders_one n g r hn hk hK s hS).2 h1), sRot_mem_B1_one _ _ _ _ h1, hK]
    apply sRot_transfer _ s hk
    · intro j _
      rw [setupRot_leader n g r hn hk hK s hS, ← hS, ← sRot_outward_rot n g r hn hk hK s hS,
        sRot_fw_iff n r _ _ (sRot_pj_lt n g r hn hk hK s hS j) hx, sRot_fw_iff n r _ _ (sRot_outward_lt n _ j) hy]
    · intro a b h
      rw [sRot_leader_congr n g a b h, exc_pj_congr n g a b h, sRot_outward_congr n g a b h]
  have h1' : ¬ ((robots n (fun z => g (fw n r z))).filter (leader n (fun z => g (fw n r z)))).length = 1 :=
    fun h => h1 ((sRot_leaders_one n g r hn hk hK s hS).1 h)
  have hsym : ∃ c < n, sRotSym n g c := by
    obtain ⟨a, ha, hla⟩ := sRot_leader_exists n g hk
    have : ∃ b < kk n g, leader n g b = true ∧ b ≠ a := by
      by_contra hcon
      apply h1
      unfold robots
      rw [sRot_len_one]
      exact ⟨a, ha, hla, fun j' hj' hl => by
        by_contra hne
        exact hcon ⟨j', hj', hl, hne⟩⟩
    obtain ⟨b, hb, hlb, hba⟩ := this
    exact sRot_sym_of_leaders hc g hfree hs hk a b ha hb (Ne.symm hba) hla hlb
  have hmir := sRot_mirror_rot n g r hn hk hK s hS hc hsum hsym
  have hmg : ∀ j, mirror n g j < kk n g :=
    fun j => (sRot_mirror_spec n g hk (sRot_axis_spec n g hsym).2 j).1
  have hmod : ∀ j, (mirror n (fun z => g (fw n r z)) j + s) % kk n g = mirror n g (j + s) % kk n g := by
    intro j; rw [hmir, Nat.mod_eq_of_lt (hmg _)]
  have hml : ∀ j, mirror n (fun z => g (fw n r z)) j < kk n g := by
    intro j
    obtain ⟨c, hc', hsc⟩ := hsym
    have hsym' : ∃ c < n, sRotSym n (fun z => g (fw n r z)) c := by
      refine ⟨(((c : ℕ) : ZMod n) - 2 * r).val, ZMod.val_lt _, ?_⟩
      rw [sRot_sym_rot, ZMod.natCast_zmod_val, sub_add_cancel, ZMod.val_natCast, Nat.mod_eq_of_lt hc']
      exact hsc
    rw [← hK]
    exact (sRot_mirror_spec n (fun z => g (fw n r z)) (hK ▸ hk) (sRot_axis_spec n (fun z => g (fw n r z)) hsym').2 j).1
  have hb0 : bsize n (fun z => g (fw n r z)) 0 = bsize n g 0 := by
    rw [setupRot_bsize n g r hn hk hK s hS, Nat.zero_add, sRot_bsize_congr n g s (s % kk n g) (Nat.mod_mod _ _).symm,
      sRot_kind_B1 n g hB1 _ (Nat.mod_lt _ hk)]
  by_cases h2 : bsize n g 0 = 2
  · rw [sRot_mem_B1_two _ _ _ _ h1' (hb0 ▸ h2), sRot_mem_B1_two _ _ _ _ h1 h2, hK]
    have hQ : ∀ j, sRotB1Qb n (fun z => g (fw n r z)) j = sRotB1Qb n g (j + s) := by
      intro j
      unfold sRotB1Qb
      rw [sRot_blocksBetween_rot n g r hn hk hK s hS, sRot_blocksBetween_rot n g r hn hk hK s hS,
        sRot_blocksBetween_congr n g (j + s) (j + s) _ (mirror n g (j + s)) rfl
          (hmod j),
        sRot_blocksBetween_congr n g _ (mirror n g (j + s)) (j + s) (j + s)
          (hmod j) rfl]
      congr 2
      apply Bool.eq_iff_iff.mpr
      simp only [bne_iff_ne, ne_eq]
      apply not_congr
      rw [← sRot_firstOf_congr n g _ _ (hmod j), ← setupRot_firstOf n g r hn hk hK s hS, ← setupRot_firstOf n g r hn hk hK s hS]
      exact ⟨fun h => by rw [h], fun h => sRot_mod_inj _ s _ _ (setupRot_firstOf_lt n g r hn hk hK s hS _)
        (setupRot_firstOf_lt n g r hn hk hK s hS _) h⟩
    have hQper : ∀ a b, a % kk n g = b % kk n g → sRotB1Qb n g a = sRotB1Qb n g b := by
      intro a b h
      unfold sRotB1Qb
      rw [sRot_mirror_congr n g a b h, sRot_firstOf_congr n g a b h,
        sRot_blocksBetween_congr n g a b _ _ h rfl, sRot_blocksBetween_congr n g _ _ a b rfl h]
    apply sRot_transfer _ s hk
    · intro j _
      rw [hQ, ← hS, ← sRot_outward_rot n g r hn hk hK s hS, sRot_fw_iff n r _ _ (sRot_pj_lt n g r hn hk hK s hS j) hx,
        sRot_fw_iff n r _ _ (sRot_outward_lt n _ j) hy]
      apply and_congr_right; intro _; apply and_congr_left; intro _
      apply sRot_all_transfer _ s hk
      · intro j' _
        rw [hQ, setupRot_rview n g r hn hk hK s hS, setupRot_rview n g r hn hk hK s hS]
      · intro a b h
        rw [hQper a b h, sRot_rview_congr n g a b h]
    · intro a b h
      rw [hQper a b h, sRot_rview_congr n g a b h, exc_pj_congr n g a b h, sRot_outward_congr n g a b h]
  · rw [sRot_mem_B1_three _ _ _ _ h1' (hb0 ▸ h2), sRot_mem_B1_three _ _ _ _ h1 h2, hK]
    have hC : ∀ j < kk n g, sRotB1Cb n (fun z => g (fw n r z)) j = sRotB1Cb n g ((j + s) % kk n g) := by
      intro j hj
      have hm0 : mirror n g ((j + s) % kk n g) = (mirror n (fun z => g (fw n r z)) j + s) % kk n g := by
        rw [hmir]; exact sRot_mirror_congr n g _ _ (Nat.mod_mod _ _)
      unfold sRotB1Cb
      rw [hK, hm0, sRot_diff_mod _ s _ _ (hml j) hj, setupRot_link n g r hn hk hK s hS, setupRot_link n g r hn hk hK s hS,
        exc_link_congr n g (j + s) ((j + s) % kk n g) (Nat.mod_mod _ _).symm,
        exc_link_congr n g (j + kk n g - 1 + s) ((j + s) % kk n g + kk n g - 1) (by
          rw [show j + kk n g - 1 + s = (j + s) + (kk n g - 1) by omega,
            show (j + s) % kk n g + kk n g - 1 = (j + s) % kk n g + (kk n g - 1) by omega]
          exact Nat.ModEq.add_right _ (Nat.mod_mod _ _).symm)]
      congr 3
      apply Bool.eq_iff_iff.mpr
      simp only [bne_iff_ne, ne_eq]
      exact not_congr ⟨fun h => by rw [h], fun h => sRot_mod_inj _ s _ _ (hml j) hj h⟩
    have hD : ∀ j < kk n g, sRotB1dist n (fun z => g (fw n r z)) j = sRotB1dist n g ((j + s) % kk n g) := by
      intro j hj
      have hp1 : pj n g (mirror n g ((j + s) % kk n g)) = fw n r (pj n (fun z => g (fw n r z)) (mirror n (fun z => g (fw n r z)) j)) := by
        rw [hS]; apply exc_pj_congr
        rw [sRot_mirror_congr n g _ (j + s) (Nat.mod_mod _ _), ← hmir, Nat.mod_mod]
      have hp2 : pj n g ((j + s) % kk n g) = fw n r (pj n (fun z => g (fw n r z)) j) := by
        rw [hS]; exact exc_pj_congr n g _ _ (Nat.mod_mod _ _)
      unfold sRotB1dist
      rw [hp1, hp2, sRot_dist_rot n r _ _ (sRot_pj_lt n g r hn hk hK s hS _), sRot_dist_rot n r _ _ (sRot_pj_lt n g r hn hk hK s hS _)]
    have hdm : sRotB1dm n (fun z => g (fw n r z)) = sRotB1dm n g := by
      unfold sRotB1dm robots
      apply sRot_foldr_min_eq
      intro a
      simp only [List.mem_map, List.mem_filter, List.mem_range, hK]
      have e : ∀ (K : ℕ) (P : ℕ → Bool) (d : ℕ → ℕ),
          (∃ j, (j < K ∧ P j = true) ∧ d j = a) ↔ ∃ j < K, P j = true ∧ d j = a := by
        intro K P d
        exact ⟨fun ⟨j, ⟨hj, hp⟩, hd⟩ => ⟨j, hj, hp, hd⟩, fun ⟨j, hj, hp, hd⟩ => ⟨j, ⟨hj, hp⟩, hd⟩⟩
      rw [e, e]
      have := sRot_transfer _ s hk (fun j => sRotB1Cb n (fun z => g (fw n r z)) j = true ∧ sRotB1dist n (fun z => g (fw n r z)) j = a)
        (fun j => sRotB1Cb n g (j % kk n g) = true ∧ sRotB1dist n g (j % kk n g) = a)
        (fun j hj => by rw [hC j hj, hD j hj])
        (fun a b h => by rw [h])
      rw [this]
      exact ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, by rwa [Nat.mod_eq_of_lt hj] at h⟩,
        fun ⟨j, hj, h⟩ => ⟨j, hj, by rwa [Nat.mod_eq_of_lt hj]⟩⟩
    rw [hdm]
    have := sRot_transfer _ s hk
      (fun j => sRotB1Cb n (fun z => g (fw n r z)) j = true ∧ sRotB1dist n (fun z => g (fw n r z)) j = sRotB1dm n g ∧ pj n (fun z => g (fw n r z)) j = x ∧ outward n (fun z => g (fw n r z)) j = y)
      (fun j => sRotB1Cb n g (j % kk n g) = true ∧ sRotB1dist n g (j % kk n g) = sRotB1dm n g ∧
        pj n g (j % kk n g) = fw n r x ∧ outward n g (j % kk n g) = fw n r y)
      (fun j hj => by
        rw [hC j hj, hD j hj, exc_pj_congr n g _ (j + s) (Nat.mod_mod _ _), ← hS,
          sRot_outward_congr n g _ (j + s) (Nat.mod_mod _ _), ← sRot_outward_rot n g r hn hk hK s hS,
          sRot_fw_iff n r _ _ (sRot_pj_lt n g r hn hk hK s hS j) hx, sRot_fw_iff n r _ _ (sRot_outward_lt n _ j) hy])
      (fun a b h => by rw [h])
    rw [this]
    exact ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, by rwa [Nat.mod_eq_of_lt hj] at h⟩,
      fun ⟨j, hj, h⟩ => ⟨j, hj, by rwa [Nat.mod_eq_of_lt hj]⟩⟩

theorem setupPlayers_rot (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (g : ℕ → ℕ) (hsum : ∑ z ∈ Finset.range n, g z = k) (hfree : ∀ z < n, g z ≤ 1)
    (r x y : ℕ) (hx : x < n) (hy : y < n) :
    (x, y) ∈ setupPlayers n (fun z => g (fw n r z)) ↔
      (fw n r x, fw n r y) ∈ setupPlayers n g := by
  have hn : 0 < n := by omega
  have hkk : kk n g = k := by
    show (occ n g).length = k
    unfold occ
    exact (filter_length_eq_sum g n hfree).trans hsum
  have hk0 : 0 < kk n g := by omega
  obtain ⟨hK, s, hS⟩ := setupRot_shift n g r hn hk0
  have hkind := setupRot_kind n g r hn hk0 hK s hS
  unfold setupPlayers
  rw [hkind]
  cases h : kind n g with
  | A => exact setupRot_A' n g r hn hk0 hK s hS x y hx hy
  | B1 => exact setupRot_B1' n g r hn hk0 hK s hS hc hsum hfree h x y hx hy
  | B2 => exact setupRot_B2' n g r hn hk0 hK s hS x y hx hy
  | C => exact setupRot_C' n g r hn hk0 hK s hS x y hx hy
  | D =>
    have hfb := (final_blocks n k hk hkn hc g hsum ⟨hfree, h⟩).2.2.2.2.1
    exact setupRot_D' n g r hn hk0 hK s hS (fun f hf => by have := hfb f hf; omega) x y hx hy

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
