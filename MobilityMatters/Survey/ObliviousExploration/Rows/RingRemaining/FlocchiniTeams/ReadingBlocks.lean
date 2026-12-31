module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpOcc
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ExploreCover
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Aperiodic

@[expose] public section

/-!
# the blocks of a no-towers-final configuration

Subtask of hub task 2394 (FlocchiniTeams/Reading.lean, `moveOf_spec`). See the brief.
[Flocchini2013Ring] Algorithmica 65(3) 2013, type D (no-towers-final) p.9, Tower-Creation p.15.

Proof.  At most one robot per node, so `kk n D = k` (`filter_length_eq_sum`).  Type D gives every
block a leader and `dmin < 2`; `k ≥ 2` distinct nodes give `dmin ≥ 1`.  Not every link holds (else
the `k < n` robots would close the ring on consecutive nodes), so a block starts after every broken
link (`firsts` nonempty).  Two distinct nodes with one view make `D` invariant under a rotation
(impossible, `rotation_eq_zero`) or under the reflection `z ↦ x + y - z` (`fb_view_refl`); the axis
is unique (`reflection_unique`), so three leaders on distinct nodes cannot exist (`fb_three`), and
leaders of distinct blocks are on distinct nodes: at most two blocks.  Block sizes: the view of a
robot of a block of `r + 1` robots has a `0` at a position `≤ r + 1` (`fb_view_zero`), while the
view of the first robot of a block of `r' + 1 ≥ 2` robots starts with `r' + 1` ones (`fb_ones`); a
leader's view is the largest, so the two blocks of a two-block configuration have equal size
(`fb_not_shorter`), and their sizes add up to `k` (the next block after each block is the other one):
`k` is even and each block has `k / 2` robots.  One block has all `k` robots.

| Item | Lean | Status | `#print axioms` |
|---|---|---|---|
| the blocks of a no-towers-final configuration | `final_blocks` | PROVED | propext, Classical.choice, Quot.sound |
| two nodes with one view: a reflection fixes `D` | `fb_view_refl` | PROVED | propext, Classical.choice, Quot.sound |
| no three nodes share one view | `fb_three` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-! ### Lexicographic order -/

/-- `vmax l m` is one of its arguments: it is `m` when `lexLe l m` holds and `l` otherwise. -/
theorem fb_vmax_cases (l m : List ℕ) : vmax l m = l ∨ vmax l m = m := by
  unfold vmax; split_ifs <;> simp

/-- A sequence whose entries `0, …, p` are `1` is not below a `0/1` sequence with a `0` at `p`. -/
theorem fb_lex_ones : ∀ (A W : List ℕ) (p : ℕ), lexLe A W = true → (∀ t ≤ p, A.getD t 0 = 1) →
    W.getD p 0 = 0 → (∀ t, W.getD t 0 ≤ 1) → False
  | [], _, _, _, hA, _, _ => by have := hA 0 (Nat.zero_le _); simp at this
  | _ :: _, [], _, h, _, _, _ => by simp [lexLe] at h
  | a :: A, b :: W, p, h, hA, hW, hW1 => by
    have ha : a = 1 := by simpa using hA 0 (Nat.zero_le _)
    have hb : b ≤ 1 := by simpa using hW1 0
    simp only [lexLe, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with h | ⟨h, h'⟩
    · omega
    · cases p with
      | zero => simp at hW; omega
      | succ p =>
        exact fb_lex_ones A W p h' (fun t ht => by simpa using hA (t + 1) (by omega))
          (by simpa using hW) (fun t => by simpa using hW1 (t + 1))

/-! ### Sequences and their entries -/

/-- The `t`-th entry of the forward sequence `seqF n g x`, for `t < n`, is the occupancy `g` at the node `fw n x t` forward from `x`, capped at `2`. -/
theorem fb_seqF_getD (n : ℕ) (g : ℕ → ℕ) (x t : ℕ) (ht : t < n) :
    (seqF n g x).getD t 0 = min (g (fw n x t)) 2 := by
  simp [seqF, List.getD_eq_getElem?_getD, ht]

/-- The `t`-th entry of the backward sequence `seqB n g x`, for `t < n`, is the occupancy `g` at the node `bw n x t` backward from `x`, capped at `2`. -/
theorem fb_seqB_getD (n : ℕ) (g : ℕ → ℕ) (x t : ℕ) (ht : t < n) :
    (seqB n g x).getD t 0 = min (g (bw n x t)) 2 := by
  simp [seqB, List.getD_eq_getElem?_getD, ht]

/-- If every node `x < n` has occupancy `g x ≤ 1`, then every entry of `seqF n g x` (with default `0` outside its range) is at most `1`. -/
theorem fb_seqF_le (n : ℕ) (g : ℕ → ℕ) (hg : ∀ x < n, g x ≤ 1) (x t : ℕ) :
    (seqF n g x).getD t 0 ≤ 1 := by
  rcases Nat.lt_or_ge t n with ht | ht
  · rw [fb_seqF_getD n g x t ht]
    have := hg _ (Nat.mod_lt (x + t) (by omega))
    unfold fw; omega
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none
      (by simp only [seqF, List.length_map, List.length_range]; omega)]
    simp

/-- If every node `x < n` has occupancy `g x ≤ 1`, then every entry of `seqB n g x` (with default `0` outside its range) is at most `1`. -/
theorem fb_seqB_le (n : ℕ) (g : ℕ → ℕ) (hg : ∀ x < n, g x ≤ 1) (x t : ℕ) :
    (seqB n g x).getD t 0 ≤ 1 := by
  rcases Nat.lt_or_ge t n with ht | ht
  · rw [fb_seqB_getD n g x t ht]
    have := hg _ (Nat.mod_lt (x + n - t % n) (by omega))
    unfold bw; omega
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none
      (by simp only [seqB, List.length_map, List.length_range]; omega)]
    simp

/-- If every node `x < n` has occupancy `g x ≤ 1`, then every entry of the view `viewAt n g x` (with default `0` outside its range) is at most `1`, since the view is one of the two sequences `seqF n g x` and `seqB n g x`. -/
theorem fb_view_le (n : ℕ) (g : ℕ → ℕ) (hg : ∀ x < n, g x ≤ 1) (x t : ℕ) :
    (viewAt n g x).getD t 0 ≤ 1 := by
  unfold viewAt
  rcases fb_vmax_cases (seqF n g x) (seqB n g x) with h | h <;> rw [h]
  · exact fb_seqF_le n g hg x t
  · exact fb_seqB_le n g hg x t

/-- If `D` is at most `1` on every node `x < n` and `a t`, `b t` stay below `n`, then equality of the capped occupancy lists along `a` and `b` over `List.range n` forces `D (a t) = D (b t)` for every `t < n`: the cap `min · 2` is injective on values at most `1`. -/
theorem fb_map_pt (n : ℕ) (D : ℕ → ℕ) (hD : ∀ x < n, D x ≤ 1) (a b : ℕ → ℕ)
    (ha : ∀ t, a t < n) (hb : ∀ t, b t < n)
    (h : (List.range n).map (fun t => min (D (a t)) 2) =
      (List.range n).map (fun t => min (D (b t)) 2)) :
    ∀ t < n, D (a t) = D (b t) := by
  intro t ht
  have h1 := List.map_inj_left.mp h t (List.mem_range.mpr ht)
  have := hD _ (ha t)
  have := hD _ (hb t)
  omega

/-! ### Nodes as elements of `ZMod n` -/

/-- The forward node `fw n x t` is the representative in `ZMod n` of `(x : ZMod n) + (t : ZMod n)`. -/
theorem fb_fw_cast (n x t : ℕ) : fw n x t = ((x : ZMod n) + (t : ZMod n)).val := by
  rw [← Nat.cast_add, ZMod.val_natCast]; rfl

/-- For `t < n`, the backward node `bw n x t` is the representative in `ZMod n` of `(x : ZMod n) - (t : ZMod n)`. -/
theorem fb_bw_cast (n x t : ℕ) (ht : t < n) : bw n x t = ((x : ZMod n) - (t : ZMod n)).val := by
  have e : ((x : ZMod n) - (t : ZMod n)) = ((x + n - t % n : ℕ) : ZMod n) := by
    rw [Nat.mod_eq_of_lt ht, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]; ring
  rw [e, ZMod.val_natCast]; rfl

/-- Old name of `eq_of_cast_eq`, for files outside the scope of hub task 4638. -/
alias fb_cast_inj := eq_of_cast_eq

/-- For `n` nonzero, the total `∑ z : ZMod n, D z.val` of `D` over the representatives of `ZMod n` equals the total `∑ z ∈ Finset.range n, D z`, hence equals `k` under `hsum`. -/
theorem fb_sum_zmod (n k : ℕ) [NeZero n] (D : ℕ → ℕ) (hsum : ∑ z ∈ Finset.range n, D z = k) :
    ∑ z : ZMod n, D z.val = k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := NeZero.ne n; omega⟩
  rw [← hsum]
  exact Fin.sum_univ_eq_sum_range (fun i => D i) (m + 1)

/-- Two distinct nodes with the same view: the configuration is symmetric about `x + y`. -/
theorem fb_view_refl {n k : ℕ} [NeZero n] (hc : Nat.Coprime n k) (D : ℕ → ℕ)
    (hD : ∀ x < n, D x ≤ 1) (hs : ∑ z : ZMod n, D z.val = k) (x y : ℕ) (hx : x < n)
    (hy : y < n) (hxy : x ≠ y) (h : viewAt n D x = viewAt n D y) :
    ∀ z : ZMod n, D (((x : ZMod n) + y) - z).val = D z.val := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hne : (x : ZMod n) ≠ y := fun e => hxy (eq_of_cast_eq hx hy e)
  have rot : ∀ r : ZMod n, (∀ z : ZMod n, D (z + r).val = D z.val) → r = 0 :=
    fun r hr => rotation_eq_zero hc (fun z => D z.val) hs r hr
  have fwF : ∀ a : ℕ, ∀ t, fw n a t < n := fun a t => Nat.mod_lt _ hn
  have bwB : ∀ a : ℕ, ∀ t, bw n a t < n := fun a t => Nat.mod_lt _ hn
  have cF : ∀ a : ℕ, ∀ w : ZMod n, fw n a w.val = ((a : ZMod n) + w).val := by
    intro a w; rw [fb_fw_cast, ZMod.natCast_zmod_val]
  have cB : ∀ a : ℕ, ∀ w : ZMod n, bw n a w.val = ((a : ZMod n) - w).val := by
    intro a w; rw [fb_bw_cast n a w.val (ZMod.val_lt w), ZMod.natCast_zmod_val]
  unfold viewAt at h
  rcases fb_vmax_cases (seqF n D x) (seqB n D x) with h1 | h1 <;>
    rcases fb_vmax_cases (seqF n D y) (seqB n D y) with h2 | h2 <;> rw [h1, h2] at h
  · have e := fb_map_pt n D hD (fw n x) (fw n y) (fwF x) (fwF y) h
    exfalso; apply hne
    have hr := rot ((y : ZMod n) - x) (fun z => by
      have := e (z - x).val (ZMod.val_lt _)
      rw [cF, cF, show (x : ZMod n) + (z - x) = z by ring,
        show (y : ZMod n) + (z - x) = z + (y - x) by ring] at this
      exact this.symm)
    exact (sub_eq_zero.mp hr).symm
  · have e := fb_map_pt n D hD (fw n x) (bw n y) (fwF x) (bwB y) h
    intro z
    have := e (z - x).val (ZMod.val_lt _)
    rw [cF, cB, show (x : ZMod n) + (z - x) = z by ring,
      show (y : ZMod n) - (z - x) = x + y - z by ring] at this
    exact this.symm
  · have e := fb_map_pt n D hD (bw n x) (fw n y) (bwB x) (fwF y) h
    intro z
    have := e (x - z).val (ZMod.val_lt _)
    rw [cB, cF, show (x : ZMod n) - (x - z) = z by ring,
      show (y : ZMod n) + (x - z) = x + y - z by ring] at this
    exact this.symm
  · have e := fb_map_pt n D hD (bw n x) (bw n y) (bwB x) (bwB y) h
    exfalso; apply hne
    have hr := rot ((y : ZMod n) - x) (fun z => by
      have := e (x - z).val (ZMod.val_lt _)
      rw [cB, cB, show (x : ZMod n) - (x - z) = z by ring,
        show (y : ZMod n) - (x - z) = z + (y - x) by ring] at this
      exact this.symm)
    exact (sub_eq_zero.mp hr).symm

/-- Three distinct nodes never share one view. -/
theorem fb_three {n k : ℕ} [NeZero n] (hc : Nat.Coprime n k) (D : ℕ → ℕ)
    (hD : ∀ x < n, D x ≤ 1) (hs : ∑ z : ZMod n, D z.val = k) (x y z : ℕ) (hx : x < n)
    (hy : y < n) (hz : z < n) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h1 : viewAt n D x = viewAt n D y) (h2 : viewAt n D x = viewAt n D z) : False := by
  have r1 := fb_view_refl hc D hD hs x y hx hy hxy h1
  have r2 := fb_view_refl hc D hD hs x z hx hz hxz h2
  have := reflection_unique hc (fun w => D w.val) hs _ _ r1 r2
  exact hyz (eq_of_cast_eq hy hz (add_left_cancel this))

/-! ### Type D -/

/-- A configuration of type `.D` has no isolated robot (so every robot's block is `leading`) and interdistance `dmin n g < 2`. -/
theorem fb_kind (n : ℕ) (g : ℕ → ℕ) (h : kind n g = .D) :
    (∀ j ∈ robots n g, leading n g j = true) ∧ dmin n g < 2 := by
  unfold kind at h
  by_cases h1 : (robots n g).any (isolated n g) = true
  · simp only [h1, ↓reduceIte] at h; exact absurd h (by decide)
  simp only [h1, ↓reduceIte, Bool.false_eq_true] at h
  by_cases h2 : (robots n g).any (fun j => !leading n g j) = true
  · simp only [h2, ↓reduceIte] at h; split_ifs at h
  simp only [h2, ↓reduceIte, Bool.false_eq_true] at h
  by_cases h3 : 2 ≤ dmin n g
  · simp only [h3, ↓reduceIte] at h; exact absurd h (by decide)
  refine ⟨?_, by omega⟩
  intro j hj
  by_contra hc
  exact h2 (List.any_eq_true.mpr ⟨j, hj, by simpa using hc⟩)

/-- If `c ≤ n` and every entry of `l` is at least `c`, then the fold `l.foldr min n` — the minimum of the entries, with default `n` for the empty list — is at least `c`. -/
theorem fb_foldr_min_ge (c n : ℕ) (hn : c ≤ n) :
    ∀ l : List ℕ, (∀ x ∈ l, c ≤ x) → c ≤ l.foldr min n
  | [], _ => hn
  | a :: l, h => by
    simp only [List.foldr_cons]
    exact le_min (h a (by simp)) (fb_foldr_min_ge c n hn l (fun x hx => h x (by simp [hx])))

theorem fb_dmin_pos (n : ℕ) (D : ℕ → ℕ) (hn : 0 < n) (hK : 2 ≤ kk n D) : 1 ≤ dmin n D := by
  unfold dmin
  apply fb_foldr_min_ge 1 n hn
  intro x hx
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
  exact gap_pos n D hK j

theorem fb_exists_false (n : ℕ) (D : ℕ → ℕ) (hK : 2 ≤ kk n D) (hKn : kk n D < n)
    (hd : dmin n D = 1) : ∃ m, link n D m = false := by
  by_contra hno
  have hall : ∀ t < kk n D, link n D (0 + t) = true := by
    intro t _
    by_contra h
    exact hno ⟨0 + t, by simpa using h⟩
  have h1 := exc_run_pos n D hK (by omega) 0 (kk n D) hall (kk n D) le_rfl
  have h2 : pj n D (0 + kk n D) = pj n D 0 := exc_pj_congr n D _ _ (by simp)
  rw [h2] at h1
  have hp := (pj_occupied n D (by omega) 0).1
  unfold fw at h1
  have := exc_mod2 (pj n D 0 + kk n D) n (by omega)
  omega

theorem fb_gap_two (n : ℕ) (D : ℕ → ℕ) (hK : 2 ≤ kk n D) (hd : dmin n D = 1) (j : ℕ)
    (h : link n D j = false) : 2 ≤ gap n D j := by
  have := gap_pos n D hK j
  by_contra hlt
  have e : gap n D j = 1 := by omega
  have : link n D j = true := by unfold link; rw [e, hd]; rfl
  rw [this] at h; simp at h

/-! ### Blocks -/

theorem fb_first_data (n : ℕ) (D : ℕ → ℕ) (hK : 2 ≤ kk n D) (m0 : ℕ) (hm : link n D m0 = false)
    (f : ℕ) (hf : f ∈ firsts n D) :
    f < kk n D ∧ link n D (f + kk n D - 1) = false ∧
    ∃ r < kk n D, bsize n D f = r + 1 ∧ (∀ t < r, link n D (f + t) = true) ∧
      link n D (f + r) = false := by
  obtain ⟨hfK, hfl⟩ := exc_of_mem_firsts n D m0 hm f hf
  obtain ⟨r, hr, hlen, hall, hfalse⟩ :=
    exc_tw_range (fun t => link n D (f + t)) (kk n D) (exc_wit_fwd n D f m0 hfK hm)
  refine ⟨hfK, hfl, r, hr, ?_, hall, hfalse⟩
  have e1 : fwdRun n D f = r := hlen
  have e2 := exc_bwd_zero n D f (by omega) hfl
  unfold bsize; omega

theorem fb_pos_cast (n : ℕ) (D : ℕ → ℕ) (hK : 2 ≤ kk n D) (hd : dmin n D ≤ 1) (f r : ℕ)
    (h : ∀ t < r, link n D (f + t) = true) (t : ℕ) (ht : t ≤ r) :
    ((pj n D (f + t) : ℕ) : ZMod n) = (pj n D f : ZMod n) + t := by
  rw [exc_run_pos n D hK hd f r h t ht]; unfold fw; rw [ZMod.natCast_mod, Nat.cast_add]

theorem fb_after_empty (n : ℕ) (D : ℕ → ℕ) (hK : 2 ≤ kk n D) (hd : dmin n D = 1) (f r : ℕ)
    (hall : ∀ t < r, link n D (f + t) = true) (hfalse : link n D (f + r) = false) :
    D ((pj n D f : ZMod n) + r + 1).val = 0 := by
  have hg := fb_gap_two n D hK hd (f + r) hfalse
  have e := between_empty n D (f + r) 1 (by omega) (by omega)
  have key : ((pj n D f : ZMod n) + r + 1) = ((pj n D (f + r) + 1 : ℕ) : ZMod n) := by
    rw [Nat.cast_add, Nat.cast_one, fb_pos_cast n D hK (by omega) f r hall r le_rfl]
  rw [key, ZMod.val_natCast]
  exact e

theorem fb_before_empty (n : ℕ) (D : ℕ → ℕ) (hK : 2 ≤ kk n D) (hd : dmin n D = 1) (f : ℕ)
    (hfl : link n D (f + kk n D - 1) = false) : D ((pj n D f : ZMod n) - 1).val = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, j = f + kk n D - 1 := ⟨_, rfl⟩
  rw [← hj] at hfl
  have hg := fb_gap_two n D hK hd j hfl
  have e := between_empty n D j (gap n D j - 1) (by omega) (by omega)
  have hfg := exc_fw_gap n D (by omega) j
  have hj1 : pj n D (j + 1) = pj n D f :=
    exc_pj_congr n D _ _ (by rw [show j + 1 = f + kk n D by omega, Nat.add_mod_right])
  have c1 : ((fw n (pj n D j) (gap n D j) : ℕ) : ZMod n) =
      (pj n D j : ZMod n) + (gap n D j : ZMod n) := by
    unfold fw; rw [ZMod.natCast_mod, Nat.cast_add]
  rw [hfg, hj1] at c1
  have key : ((pj n D f : ZMod n) - 1) = ((pj n D j + (gap n D j - 1) : ℕ) : ZMod n) := by
    rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one, c1]; ring
  rw [key, ZMod.val_natCast]
  exact e

/-- A robot whose block starts at `f` sits at offset `b ≤ r` in it. -/
theorem fb_in_block (n : ℕ) (D : ℕ → ℕ) (hK : 2 ≤ kk n D) (m0 : ℕ) (hm : link n D m0 = false)
    (f r : ℕ) (hr : r < kk n D) (hf : f < kk n D) (hfalse : link n D (f + r) = false)
    (j : ℕ) (hj : j < kk n D) (hjf : firstOf n D j = f) :
    ∃ b ≤ r, pj n D j = pj n D (f + b) := by
  obtain ⟨b, hb, hlen, hall, _⟩ :=
    exc_tw_range (fun t => link n D (j + kk n D - 1 - t)) (kk n D) (exc_wit_bwd n D j m0 hj hm)
  have e : bwdRun n D j = b := hlen
  have hfirst : (j + kk n D - b) % kk n D = f := by
    unfold firstOf at hjf; rw [e] at hjf; exact hjf
  have hm2 := exc_mod2 (j + kk n D - b) (kk n D) (by omega)
  refine ⟨b, ?_, ?_⟩
  · by_contra hrb
    have h1 := hall (b - 1 - r) (by omega)
    have e2 : link n D (j + kk n D - 1 - (b - 1 - r)) = link n D (f + r) := by
      apply exc_link_congr
      have hm3 := exc_mod2 (f + r) (kk n D) (by omega)
      have hm4 := exc_mod2 (j + kk n D - 1 - (b - 1 - r)) (kk n D) (by omega)
      omega
    rw [e2, hfalse] at h1; simp at h1
  · apply exc_pj_congr
    have hm3 := exc_mod2 (f + b) (kk n D) (by omega)
    rw [Nat.mod_eq_of_lt hj]; omega

/-- The view of a robot of the block of size `r + 1` starting at `f` has a `0` at some
position `≤ r + 1`. -/
theorem fb_view_zero (n : ℕ) (D : ℕ → ℕ) (hK : 2 ≤ kk n D) (hKn : kk n D < n)
    (hd : dmin n D = 1) (f r : ℕ) (hr : r < kk n D) (hall : ∀ t < r, link n D (f + t) = true)
    (hfalse : link n D (f + r) = false) (hfl : link n D (f + kk n D - 1) = false) (b : ℕ)
    (hb : b ≤ r) : ∃ p ≤ r + 1, (viewAt n D (pj n D (f + b))).getD p 0 = 0 := by
  have hx := fb_pos_cast n D hK (by omega) f r hall b hb
  have A := fb_after_empty n D hK hd f r hall hfalse
  have B := fb_before_empty n D hK hd f hfl
  unfold viewAt
  rcases fb_vmax_cases (seqF n D (pj n D (f + b))) (seqB n D (pj n D (f + b))) with h | h <;>
    rw [h]
  · refine ⟨r + 1 - b, by omega, ?_⟩
    have key : ((pj n D (f + b) : ZMod n) + ((r + 1 - b : ℕ) : ZMod n)) =
        (pj n D f : ZMod n) + r + 1 := by
      rw [hx, Nat.cast_sub (by omega)]; push_cast; ring
    rw [fb_seqF_getD n D _ _ (by omega), fb_fw_cast, key, A]
    all_goals simp
  · refine ⟨b + 1, by omega, ?_⟩
    have key : ((pj n D (f + b) : ZMod n) - ((b + 1 : ℕ) : ZMod n)) = (pj n D f : ZMod n) - 1 := by
      rw [hx]; push_cast; ring
    rw [fb_seqB_getD n D _ _ (by omega), fb_bw_cast n _ _ (by omega), key, B]
    all_goals simp

/-- The view of the first robot of a block of size `r + 1 ≥ 2` starts with `r + 1` ones. -/
theorem fb_ones (n : ℕ) (D : ℕ → ℕ) (hD : ∀ x < n, D x ≤ 1) (hK : 2 ≤ kk n D)
    (hKn : kk n D < n) (hd : dmin n D = 1) (f r : ℕ) (hr1 : 1 ≤ r) (hr : r < kk n D)
    (hall : ∀ t < r, link n D (f + t) = true) (hfl : link n D (f + kk n D - 1) = false) :
    ∀ t ≤ r, (viewAt n D (pj n D f)).getD t 0 = 1 := by
  have hF : ∀ t ≤ r, (seqF n D (pj n D f)).getD t 0 = 1 := by
    intro t ht
    rw [fb_seqF_getD n D _ _ (by omega), ← exc_run_pos n D hK (by omega) f r hall t ht]
    have h1 := pj_occupied n D (by omega) (f + t)
    have := hD _ h1.1
    omega
  have hB := fb_before_empty n D hK hd f hfl
  have hB1 : (seqB n D (pj n D f)).getD 1 0 = 0 := by
    rw [fb_seqB_getD n D _ _ (by omega), fb_bw_cast n _ 1 (by omega), Nat.cast_one, hB]
    all_goals simp
  have hv : viewAt n D (pj n D f) = seqF n D (pj n D f) := by
    unfold viewAt vmax
    split_ifs with h
    · exact (fb_lex_ones _ _ 1 h (fun t ht => hF t (by omega)) hB1
        (fb_seqB_le n D hD _)).elim
    · rfl
  rw [hv]; exact hF

theorem fb_leader_of_first (n : ℕ) (D : ℕ → ℕ) (hlead : ∀ j ∈ robots n D, leading n D j = true)
    (f : ℕ) (hf : f ∈ firsts n D) : ∃ j < kk n D, firstOf n D j = f ∧ leader n D j = true := by
  unfold firsts at hf
  rw [List.mem_filter] at hf
  have hff : firstOf n D f = f := by simpa using hf.2
  have := hlead f hf.1
  unfold leading at this
  rw [List.any_eq_true] at this
  obtain ⟨j, hj, hc⟩ := this
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  exact ⟨j, List.mem_range.mp hj, hc.1.1.trans hff, hc.2⟩

theorem fb_leader_view (n : ℕ) (D : ℕ → ℕ) (j j' : ℕ) (hj : j < kk n D) (hj' : j' < kk n D)
    (h1 : leader n D j = true) (h2 : leader n D j' = true) : rview n D j = rview n D j' := by
  unfold leader at h1 h2
  rw [List.all_eq_true] at h1 h2
  exact fb_lexLe_antisymm _ _ (h2 j (List.mem_range.mpr hj)) (h1 j' (List.mem_range.mpr hj'))

theorem fb_pj_inj (n : ℕ) (g : ℕ → ℕ) (hk : 0 < kk n g) (j j' : ℕ) (hj : j < kk n g)
    (hj' : j' < kk n g) (h : pj n g j = pj n g j') : j = j' := by
  rw [pj_eq n g hk j, pj_eq n g hk j'] at h
  have := (List.Nodup.getElem_inj_iff (occ_pairwise n g).nodup).mp h
  rwa [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at this

/-- Two blocks: the one starting at `f₁` is not shorter than the one starting at `f₂`
(both contain a leader, and leaders have one view). -/
theorem fb_not_shorter (n : ℕ) (D : ℕ → ℕ) (hD : ∀ x < n, D x ≤ 1) (hK : 2 ≤ kk n D)
    (hKn : kk n D < n) (hd : dmin n D = 1) (m0 : ℕ) (hm : link n D m0 = false)
    (hlead : ∀ j ∈ robots n D, leading n D j = true) (f1 f2 r1 r2 : ℕ)
    (hf1 : f1 ∈ firsts n D) (hf2 : f2 ∈ firsts n D)
    (hr1 : r1 < kk n D) (hall1 : ∀ t < r1, link n D (f1 + t) = true)
    (hfalse1 : link n D (f1 + r1) = false)
    (hr2 : r2 < kk n D) (hall2 : ∀ t < r2, link n D (f2 + t) = true) : ¬ r1 < r2 := by
  intro hlt
  obtain ⟨hf1K, hfl1⟩ := exc_of_mem_firsts n D m0 hm f1 hf1
  obtain ⟨hf2K, hfl2⟩ := exc_of_mem_firsts n D m0 hm f2 hf2
  obtain ⟨j1, hj1, hj1f, hj1l⟩ := fb_leader_of_first n D hlead f1 hf1
  obtain ⟨b1, hb1, hpj1⟩ := fb_in_block n D hK m0 hm f1 r1 hr1 hf1K hfalse1 j1 hj1 hj1f
  obtain ⟨p, hp, hp0⟩ := fb_view_zero n D hK hKn hd f1 r1 hr1 hall1 hfalse1 hfl1 b1 hb1
  have hones := fb_ones n D hD hK hKn hd f2 r2 (by omega) hr2 hall2 hfl2
  have hge : lexLe (rview n D f2) (rview n D j1) = true := by
    unfold leader at hj1l; rw [List.all_eq_true] at hj1l
    exact hj1l f2 (List.mem_range.mpr hf2K)
  unfold rview at hge
  rw [hpj1] at hge
  exact fb_lex_ones _ _ p hge (fun t ht => hones t (by omega)) hp0 (fb_view_le n D hD _)

/-- **The blocks of a no-towers-final configuration** ([Flocchini2013Ring] type D, p.9; Lemma
3.6 p.15): `k` robots, interdistance `1`, one or two blocks, each of at least `k / 2` robots, one
block when `k` is odd. -/
theorem final_blocks (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (D : ℕ → ℕ) (hsum : ∑ z ∈ Finset.range n, D z = k) (hD : IsFinal n D) :
    kk n D = k ∧ dmin n D = 1 ∧ 1 ≤ (firsts n D).length ∧ (firsts n D).length ≤ 2 ∧
      (∀ f ∈ firsts n D, k ≤ 2 * bsize n D f) ∧
      (k % 2 = 1 → (firsts n D).length = 1) := by
  have hn : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hfree, hkind⟩ := hD
  have hKk : kk n D = k := by
    show (occ n D).length = k
    unfold occ
    exact (filter_length_eq_sum D n hfree).trans hsum
  obtain ⟨hlead, hd2⟩ := fb_kind n D hkind
  have hK : 2 ≤ kk n D := by omega
  have hK0 : 0 < kk n D := by omega
  have hKn : kk n D < n := by omega
  have hd : dmin n D = 1 := by
    have := fb_dmin_pos n D hn hK; omega
  have hs : ∑ z : ZMod n, D z.val = k := fb_sum_zmod n k D hsum
  obtain ⟨m0, hm0⟩ := fb_exists_false n D hK hKn hd
  have hpw : (firsts n D).Pairwise (· < ·) := by
    unfold firsts robots; exact List.pairwise_lt_range.filter _
  generalize hl : firsts n D = l
  match l, hl with
  | [], hl =>
    have := exc_next_first n D m0 hK0 hm0
    rw [hl] at this; simp at this
  | [f], hl =>
    have hf : f ∈ firsts n D := by rw [hl]; simp
    obtain ⟨hfK, hfl, r, hr, hbs, hall, hfalse⟩ := fb_first_data n D hK m0 hm0 f hf
    have hnx : (f + r + 1) % kk n D = f := by
      have := exc_next_first n D (f + r) hK0 hfalse; rw [hl] at this; simpa using this
    have hm1 := exc_mod2 (f + r + 1) (kk n D) (by omega)
    refine ⟨hKk, hd, by simp, by simp, ?_, fun _ => rfl⟩
    intro g hg
    simp at hg; subst hg; omega
  | [f1, f2], hl =>
    have hf1 : f1 ∈ firsts n D := by rw [hl]; simp
    have hf2 : f2 ∈ firsts n D := by rw [hl]; simp
    have h12 : f1 < f2 := by have := hpw; rw [hl] at this; simpa using this
    obtain ⟨hf1K, hfl1, r1, hr1, hbs1, hall1, hfalse1⟩ := fb_first_data n D hK m0 hm0 f1 hf1
    obtain ⟨hf2K, hfl2, r2, hr2, hbs2, hall2, hfalse2⟩ := fb_first_data n D hK m0 hm0 f2 hf2
    have hn1 : (f1 + r1 + 1) % kk n D = f1 ∨ (f1 + r1 + 1) % kk n D = f2 := by
      have := exc_next_first n D (f1 + r1) hK0 hfalse1; rw [hl] at this; simpa using this
    have hn2 : (f2 + r2 + 1) % kk n D = f1 ∨ (f2 + r2 + 1) % kk n D = f2 := by
      have := exc_next_first n D (f2 + r2) hK0 hfalse2; rw [hl] at this; simpa using this
    have hm1 := exc_mod2 (f1 + r1 + 1) (kk n D) (by omega)
    have hm2 := exc_mod2 (f2 + r2 + 1) (kk n D) (by omega)
    have hne1 : (f1 + r1 + 1) % kk n D ≠ f1 := by
      intro h
      have h1 := hall1 (f2 - 1 - f1) (by omega)
      have e : link n D (f1 + (f2 - 1 - f1)) = link n D (f2 + kk n D - 1) := by
        apply exc_link_congr
        have := exc_mod2 (f1 + (f2 - 1 - f1)) (kk n D) (by omega)
        have := exc_mod2 (f2 + kk n D - 1) (kk n D) (by omega)
        omega
      rw [e, hfl2] at h1; simp at h1
    have hne2 : (f2 + r2 + 1) % kk n D ≠ f2 := by
      intro h
      have h1 := hall2 (f1 + kk n D - 1 - f2) (by omega)
      have e : f2 + (f1 + kk n D - 1 - f2) = f1 + kk n D - 1 := by omega
      rw [e, hfl1] at h1; simp at h1
    have hsum2 : r1 + r2 + 2 = kk n D := by omega
    have a := fb_not_shorter n D hfree hK hKn hd m0 hm0 hlead f1 f2 r1 r2 hf1 hf2 hr1 hall1
      hfalse1 hr2 hall2
    have b := fb_not_shorter n D hfree hK hKn hd m0 hm0 hlead f2 f1 r2 r1 hf2 hf1 hr2 hall2
      hfalse2 hr1 hall1
    refine ⟨hKk, hd, by simp, by simp, ?_, ?_⟩
    · intro g hg
      simp at hg
      rcases hg with rfl | rfl <;> omega
    · intro hodd; exfalso; omega
  | f1 :: f2 :: f3 :: rest, hl =>
    exfalso
    have hf1 : f1 ∈ firsts n D := by rw [hl]; simp
    have hf2 : f2 ∈ firsts n D := by rw [hl]; simp
    have hf3 : f3 ∈ firsts n D := by rw [hl]; simp
    have hp := hpw
    rw [hl] at hp
    have h12 : f1 < f2 := (List.pairwise_cons.mp hp).1 f2 (by simp)
    have h13 : f1 < f3 := (List.pairwise_cons.mp hp).1 f3 (by simp)
    have h23 : f2 < f3 := (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 f3 (by simp)
    obtain ⟨j1, hj1, hj1f, hL1⟩ := fb_leader_of_first n D hlead f1 hf1
    obtain ⟨j2, hj2, hj2f, hL2⟩ := fb_leader_of_first n D hlead f2 hf2
    obtain ⟨j3, hj3, hj3f, hL3⟩ := fb_leader_of_first n D hlead f3 hf3
    have ne : ∀ a b, a < kk n D → b < kk n D → firstOf n D a ≠ firstOf n D b →
        pj n D a ≠ pj n D b := fun a b ha hb h e => h (by rw [fb_pj_inj n D hK0 a b ha hb e])
    exact fb_three hc D hfree hs (pj n D j1) (pj n D j2) (pj n D j3)
      (pj_occupied n D hK0 j1).1 (pj_occupied n D hK0 j2).1 (pj_occupied n D hK0 j3).1
      (ne j1 j2 hj1 hj2 (by rw [hj1f, hj2f]; omega)) (ne j1 j3 hj1 hj3 (by rw [hj1f, hj3f]; omega))
      (ne j2 j3 hj2 hj3 (by rw [hj2f, hj3f]; omega))
      (fb_leader_view n D j1 j2 hj1 hj2 hL1 hL2) (fb_leader_view n D j1 j3 hj1 hj3 hL1 hL3)

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

