module

public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHQ3Facts
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

/-!
# Algorithm `A_H` on `Q_3`, step 3c: the facts of Task T1 on occupied sets (13 Nov 2026)

The facts of `HypercubeAHQ3Facts.lean` (checked by `decide` on masks), read back into the moves
`ahFlips` / `ahNext` of the corrected algorithm on `Q_3`:

* `rank_step`: a move either leaves the occupied set unchanged or lowers `rankQ3`;
  `rankQ3_eq_zero`: rank `0` means gathered;
* `mover_lands`: when `|S| ≠ 2`, a robot that moves onto an occupied node lands where nobody
  moves (false for `|S| = 2`: class 2.1, `ahNext_P2`);
* `exists_mover`: for `2 ≤ |S| ≤ 7` some robot moves;
* `ahNext_P2`, `ahNext_P3`, `ahNext_dist2`: the moves in classes 2.1, 3.3 and 2.2.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH

/-! ## The facts on masks, unpacked from the checks -/

/-- For a mask `m < 256`, an occupied node `p < 8` with `m.testBit p = true`, and a move direction `j < 3` whose bit is set in `movesN m p`, applying `stepN` from `p` to `p ^^^ 2 ^ j` with either value of `keep` either leaves the mask unchanged or strictly lowers `rankN`. Hypotheses `hm`, `hp`, `hb`, `hj` and `hmv` place the mask, node and direction in the ranges checked and say that `p` is occupied and `j` is a move of `p`. -/
theorem factRank {m : ℕ} (hm : m < 256) {p : ℕ} (hp : p < 8) (hb : m.testBit p = true)
    {j : ℕ} (hj : j < 3) (hmv : (movesN m p).testBit j = true) (keep : Bool) :
    stepN m p (p ^^^ 2 ^ j) keep = m ∨ rankN (stepN m p (p ^^^ 2 ^ j) keep) < rankN m := by
  have h := (allLt_iff _ _).1 chkRank_eq m hm
  have h := (allLt_iff _ _).1 h p hp
  rw [hb, Bool.not_true, Bool.false_or] at h
  have h := (allLt_iff _ _).1 h j hj
  rw [hmv, Bool.not_true, Bool.false_or] at h
  cases keep <;> simp_all

/-- For a mask `m < 256`, an occupied node `p < 8` and a move direction `j < 3` with bit set in `movesN m p`, if the target `p ^^^ 2 ^ j` is also occupied (`hq`), then the robot at that target has no move (`movesN m (p ^^^ 2 ^ j) = 0`), unless the mask consists exactly of the two nodes `p` and `p ^^^ 2 ^ j` (the two-node exception). -/
theorem factLand {m : ℕ} (hm : m < 256) {p : ℕ} (hp : p < 8) (hb : m.testBit p = true)
    {j : ℕ} (hj : j < 3) (hmv : (movesN m p).testBit j = true)
    (hq : m.testBit (p ^^^ 2 ^ j) = true) :
    movesN m (p ^^^ 2 ^ j) = 0 ∨ m = (2 ^ p ||| 2 ^ (p ^^^ 2 ^ j)) := by
  have h := (allLt_iff _ _).1 chkLand_eq m hm
  have h := (allLt_iff _ _).1 h p hp
  rw [hb, Bool.not_true, Bool.false_or] at h
  have h := (allLt_iff _ _).1 h j hj
  rw [hmv, hq] at h
  simpa using h

/-- In a mask `m < 256` with `cardN m = 2`, if `p < 8` is occupied (`hb`) and the neighbouring node `p ^^^ 2 ^ j` is occupied (`hq`) for `j < 3`, then `movesN m p` is exactly `2 ^ j`: the robot at `p` moves only along coordinate `j`, towards the other occupied node. -/
theorem factP2 {m : ℕ} (hm : m < 256) (h2 : cardN m = 2) {p : ℕ} (hp : p < 8)
    (hb : m.testBit p = true) {j : ℕ} (hj : j < 3) (hq : m.testBit (p ^^^ 2 ^ j) = true) :
    movesN m p = 2 ^ j := by
  have h := (allLt_iff _ _).1 chkP2_eq m hm
  rw [h2] at h
  have h := (allLt_iff _ _).1 (by simpa using h) p hp
  rw [hb, Bool.not_true, Bool.false_or] at h
  have h := (allLt_iff _ _).1 h j hj
  rw [hq] at h
  simpa using h

/-- In a mask `m < 256` with `cardN m = 3`, if `c < 8` is occupied (`hc`) and two distinct neighbours `c ^^^ 2 ^ i` and `c ^^^ 2 ^ k` (`hi`, `hk`, with `i ≠ k`, both indices below `3`) are also occupied, then the centre has no move (`movesN m c = 0`) and the end at `c ^^^ 2 ^ i` moves only along coordinate `i` (`movesN m (c ^^^ 2 ^ i) = 2 ^ i`). -/
theorem factP3 {m : ℕ} (hm : m < 256) (h3 : cardN m = 3) {c : ℕ} (hc8 : c < 8)
    (hc : m.testBit c = true) {i k : ℕ} (hi3 : i < 3) (hk3 : k < 3) (hik : i ≠ k)
    (hi : m.testBit (c ^^^ 2 ^ i) = true) (hk : m.testBit (c ^^^ 2 ^ k) = true) :
    movesN m c = 0 ∧ movesN m (c ^^^ 2 ^ i) = 2 ^ i := by
  have h := (allLt_iff _ _).1 chkP3_eq m hm
  rw [h3] at h
  have h := (allLt_iff _ _).1 (by simpa using h) c hc8
  rw [hc, Bool.not_true, Bool.false_or] at h
  have h := (allLt_iff _ _).1 ((allLt_iff _ _).1 h i hi3) k hk3
  rw [hi, hk] at h
  simpa [hik] using h

/-- In a mask `m < 256` with `cardN m = 2`, if `p < 8` is occupied (`hb`) and some other occupied node is at distance two from `p`, namely `(p ^^^ 2 ^ a) ^^^ 2 ^ b` with distinct `a, b < 3` (`hd`), then every move direction `j < 3` of `p` (`hmv`) has a partner direction `k < 3`, `k ≠ j`, such that `(p ^^^ 2 ^ j) ^^^ 2 ^ k` is also occupied: a move from `p` goes to a common neighbour of the two occupied nodes. -/
theorem factDist2 {m : ℕ} (hm : m < 256) (h2 : cardN m = 2) {p : ℕ} (hp : p < 8)
    (hb : m.testBit p = true) {a b : ℕ} (ha : a < 3) (hb3 : b < 3) (hab : a ≠ b)
    (hd : m.testBit ((p ^^^ 2 ^ a) ^^^ 2 ^ b) = true) {j : ℕ}
    (hj : j < 3) (hmv : (movesN m p).testBit j = true) :
    ∃ k < 3, k ≠ j ∧ m.testBit ((p ^^^ 2 ^ j) ^^^ 2 ^ k) = true := by
  have h := (allLt_iff _ _).1 chkDist2_eq m hm
  rw [h2] at h
  have h := (allLt_iff _ _).1 (by simpa using h) p hp
  have hd2 : dist2N m p = true :=
    (anyLt_iff _ _).2 ⟨a, ha, (anyLt_iff _ _).2 ⟨b, hb3, by simp [hab, hd]⟩⟩
  rw [hb, hd2, Bool.not_true, Bool.false_or, Bool.false_or] at h
  have h := (allLt_iff _ _).1 h j hj
  rw [hmv, Bool.not_true, Bool.false_or] at h
  obtain ⟨k, hk, hk'⟩ := (anyLt_iff _ _).1 h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hk'
  exact ⟨k, hk, hk'.1, hk'.2⟩

/-- For a mask `m < 256`, an occupied node `p < 8` and a move direction `j < 3` with bit set in `movesN m p`, suppose `stepN m p (p ^^^ 2 ^ j) keep ≠ m`, i.e. the step actually changes the mask. Then: if the resulting mask satisfies `isP3N`, the original mask had two nodes at distance two from `p` (`cardN m = 2` and `dist2N m p = true`) and the target `p ^^^ 2 ^ j` was unoccupied; and if the resulting mask satisfies `isP2N`, either the same distance-two, unoccupied-target situation holds for the original mask, or the original mask already satisfied `isP3N` and the target was occupied. -/
theorem factEntry {m : ℕ} (hm : m < 256) {p : ℕ} (hp : p < 8) (hb : m.testBit p = true)
    {j : ℕ} (hj : j < 3) (hmv : (movesN m p).testBit j = true) (keep : Bool)
    (hne : stepN m p (p ^^^ 2 ^ j) keep ≠ m) :
    (isP3N (stepN m p (p ^^^ 2 ^ j) keep) = true →
        cardN m = 2 ∧ dist2N m p = true ∧ m.testBit (p ^^^ 2 ^ j) = false) ∧
      (isP2N (stepN m p (p ^^^ 2 ^ j) keep) = true →
        (cardN m = 2 ∧ dist2N m p = true ∧ m.testBit (p ^^^ 2 ^ j) = false) ∨
          (isP3N m = true ∧ m.testBit (p ^^^ 2 ^ j) = true)) := by
  have h := (allLt_iff _ _).1 chkEntry_eq m hm
  have h := (allLt_iff _ _).1 h p hp
  rw [hb, Bool.not_true, Bool.false_or] at h
  have h := (allLt_iff _ _).1 h j hj
  rw [hmv, Bool.not_true, Bool.false_or] at h
  have h : (stepN m p (p ^^^ 2 ^ j) keep == m ||
        ((!isP3N (stepN m p (p ^^^ 2 ^ j) keep) ||
            (cardN m == 2 && dist2N m p && !m.testBit (p ^^^ 2 ^ j))) &&
         (!isP2N (stepN m p (p ^^^ 2 ^ j) keep) ||
            (cardN m == 2 && dist2N m p && !m.testBit (p ^^^ 2 ^ j)) ||
            (isP3N m && m.testBit (p ^^^ 2 ^ j))))) = true := by
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
    cases keep
    · exact h.2
    · exact h.1
  have hne' : (stepN m p (p ^^^ 2 ^ j) keep == m) = false := by simpa using hne
  rw [hne', Bool.false_or, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun h3 => ?_, fun h3 => ?_⟩
  · rw [h3] at h1; simpa [and_assoc] using h1
  · rw [h3] at h2; simpa [and_assoc] using h2


/-! ## Masks of modified sets -/

/-- The mask determines the occupied set: if `maskOf S = maskOf T` for occupied sets `S T : Finset (W 3)`, then `S = T`, since membership of a node `x` in a set is exactly the setting of bit `enc3 x` in its mask. -/
theorem maskOf_injective {S T : Finset (W 3)} (h : maskOf S = maskOf T) : S = T := by
  ext x; rw [mem_iff_testBit_maskOf, mem_iff_testBit_maskOf, h]

/-- For `n < 8` and a node `q : W 3`, decoding `n` gives `q` exactly when the encoding of `q` is `n`: `dec3 n = q ↔ enc3 q = n`. The hypothesis `hn` keeps `n` within the three bits used by `enc3` and `dec3`. -/
theorem dec3_eq_iff {n : ℕ} (hn : n < 8) (q : W 3) : dec3 n = q ↔ enc3 q = n := by
  constructor
  · rintro rfl; exact enc3_dec3 n hn
  · rintro rfl; exact dec3_enc3 q

/-- Inserting a node `q : W 3` into an occupied set `S` sets the bit `enc3 q` in the mask: `maskOf (insert q S) = maskOf S ||| 2 ^ enc3 q`. This holds whether or not `q` was already in `S`, since `|||` is idempotent on an already-set bit. -/
theorem maskOf_insert (S : Finset (W 3)) (q : W 3) :
    maskOf (insert q S) = maskOf S ||| 2 ^ enc3 q := by
  apply Nat.eq_of_testBit_eq
  intro n
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hn : n < 8
  · rw [Bool.eq_iff_iff, testBit_maskOf, Bool.or_eq_true, testBit_maskOf, decide_eq_true_eq,
      Finset.mem_insert, dec3_eq_iff hn]
    constructor
    · rintro ⟨_, h | h⟩
      · exact Or.inr h
      · exact Or.inl ⟨hn, h⟩
    · rintro (⟨_, h⟩ | h)
      · exact ⟨hn, Or.inr h⟩
      · exact ⟨hn, Or.inl h⟩
  · rw [testBit_eq_false_of_lt (maskOf_lt _) hn, testBit_eq_false_of_lt (maskOf_lt _) hn]
    have : enc3 q ≠ n := fun h => hn (h ▸ enc3_lt q)
    simp [this]

/-- The empty occupied set has mask `0`: no bit of `maskOf ∅` is set. -/
theorem maskOf_empty : maskOf ∅ = 0 :=
  Nat.eq_of_testBit_eq (fun n => by
    rw [Nat.zero_testBit, Bool.eq_false_iff]; intro h; rw [testBit_maskOf] at h; simp at h)

/-- The mask of the two-element occupied set `{p, q}` is the bitwise OR of the bits for `p` and `q`: `maskOf {p, q} = 2 ^ enc3 p ||| 2 ^ enc3 q`. If `p = q` this is just the single bit `2 ^ enc3 p`. -/
theorem maskOf_pair (p q : W 3) : maskOf {p, q} = 2 ^ enc3 p ||| 2 ^ enc3 q := by
  rw [show ({p, q} : Finset (W 3)) = insert p (insert q ∅) from rfl, maskOf_insert,
    maskOf_insert, maskOf_empty, Nat.zero_or, Nat.lor_comm]

/-- Erasing a node `p` that is in `S` (`hp : p ∈ S`) toggles off its bit: `maskOf (S.erase p) = maskOf S ^^^ 2 ^ enc3 p`. The hypothesis `hp` is needed because XOR only removes the bit when it was set in `maskOf S`. -/
theorem maskOf_erase {S : Finset (W 3)} {p : W 3} (hp : p ∈ S) :
    maskOf (S.erase p) = maskOf S ^^^ 2 ^ enc3 p := by
  apply Nat.eq_of_testBit_eq
  intro n
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hn : n < 8
  · by_cases he : enc3 p = n
    · have hpn : dec3 n = p := (dec3_eq_iff hn p).2 he
      have h1 : (maskOf (S.erase p)).testBit n = false := by
        rw [Bool.eq_false_iff]; intro h
        rw [testBit_maskOf] at h
        exact (Finset.mem_erase.1 h.2).1 hpn
      have h2 : (maskOf S).testBit n = true := (testBit_maskOf S n).2 ⟨hn, hpn ▸ hp⟩
      rw [h1, h2]; simp [he]
    · have hpn : dec3 n ≠ p := fun h => he ((dec3_eq_iff hn p).1 h)
      rw [Bool.eq_iff_iff]
      simp only [he, decide_false, Bool.xor_false]
      rw [testBit_maskOf, testBit_maskOf, Finset.mem_erase]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hpn, h.2⟩⟩
  · rw [testBit_eq_false_of_lt (maskOf_lt _) hn, testBit_eq_false_of_lt (maskOf_lt _) hn]
    have : enc3 p ≠ n := fun h => hn (h ▸ enc3_lt p)
    simp [this]

theorem maskOf_step_keep (S : Finset (W 3)) (p q : W 3) :
    maskOf (insert q S) = stepN (maskOf S) (enc3 p) (enc3 q) true := by
  rw [maskOf_insert]; rfl

theorem maskOf_step_leave {S : Finset (W 3)} {p : W 3} (hp : p ∈ S) (q : W 3) :
    maskOf (insert q (S.erase p)) = stepN (maskOf S) (enc3 p) (enc3 q) false := by
  rw [maskOf_insert, maskOf_erase hp]; rfl

/-! ## From `ahFlips` to the copy and back -/

theorem testBit_movesN_lt (m p : ℕ) {j : ℕ} (hj : ¬ j < 3) : (movesN m p).testBit j = false := by
  rw [movesN, Nat.testBit_mod_two_pow]; simp [hj]

/-- No move in the copy, no move. -/
theorem ahFlips_eq_empty_of_movesN {S : Finset (W 3)} {p : W 3}
    (h : movesN (maskOf S) (enc3 p) = 0) : ahFlips S p = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro j hj
  have := movesN_of_mem_ahFlips hj
  rw [h, Nat.zero_testBit] at this
  exact Bool.false_ne_true this

/-- One move in the copy, exactly that move. -/
theorem ahFlips_eq_single_of_movesN {S : Finset (W 3)} (h1 : ¬ S.card ≤ 1) (h8 : S.card ≠ 8)
    {p : W 3} {j : Fin 3} (h : movesN (maskOf S) (enc3 p) = 2 ^ j.val) : ahFlips S p = {j} := by
  ext i
  rw [mem_ahFlips_iff_movesN h1 h8, h, Nat.testBit_two_pow, Finset.mem_singleton]
  simp only [decide_eq_true_eq]
  exact ⟨fun e => Fin.ext e.symm, fun e => by rw [e]⟩

/-- The rank of an occupied set of `Q_3`. -/
def rankQ3 (S : Finset (W 3)) : ℕ := rankN (maskOf S)

/-! ## The facts -/

/-- **The class DAG**: a move from `p` to `q` either leaves the occupied set unchanged or lowers
its rank, whether another robot stays on `p` (`insert q S`) or not (`insert q (S.erase p)`). -/
theorem rank_step {S : Finset (W 3)} {p q : W 3} (hp : p ∈ S) (hq : q ∈ ahNext S p) :
    (insert q S = S ∨ rankQ3 (insert q S) < rankQ3 S) ∧
      (insert q (S.erase p) = S ∨ rankQ3 (insert q (S.erase p)) < rankQ3 S) := by
  rcases mem_ahNext hq with ⟨_, rfl⟩ | ⟨j, hj, rfl⟩
  · exact ⟨Or.inl (Finset.insert_eq_of_mem hp), Or.inl (Finset.insert_erase hp)⟩
  have hb : (maskOf S).testBit (enc3 p) = true := (mem_iff_testBit_maskOf S p).1 hp
  have hmv := movesN_of_mem_ahFlips hj
  have key := fun keep => factRank (maskOf_lt S) (enc3_lt p) hb j.isLt hmv keep
  rw [← enc3_flip] at key
  unfold rankQ3
  refine ⟨?_, ?_⟩
  · rw [maskOf_step_keep S p]
    rcases key true with h | h
    · left; apply maskOf_injective; rw [maskOf_step_keep S p]; exact h
    · exact Or.inr h
  · rw [maskOf_step_leave hp]
    rcases key false with h | h
    · left; apply maskOf_injective; rw [maskOf_step_leave hp]; exact h
    · exact Or.inr h

/-- **Rank `0` is gathered.** -/
theorem rankQ3_eq_zero {S : Finset (W 3)} (h : rankQ3 S = 0) : S.card ≤ 1 := by
  rw [card_eq_cardN]; exact factRankZero _ (maskOf_lt S) h

/-- **A mover never lands on a mover node**, unless the occupied nodes are exactly the two
adjacent nodes `p, q` (class 2.1). -/
theorem mover_lands {S : Finset (W 3)} {p q : W 3} (hp : p ∈ S)
    (hf : ahFlips S p ≠ ∅) (hq : q ∈ ahNext S p) (hqS : q ∈ S) :
    ahFlips S q = ∅ ∨ S = {p, q} := by
  rcases mem_ahNext hq with ⟨he, _⟩ | ⟨j, hj, rfl⟩
  · exact absurd he hf
  have hb := (mem_iff_testBit_maskOf S p).1 hp
  have hqb := (mem_iff_testBit_maskOf S _).1 hqS
  rw [enc3_flip] at hqb
  rcases factLand (maskOf_lt S) (enc3_lt p) hb j.isLt (movesN_of_mem_ahFlips hj) hqb with h | h
  · left; apply ahFlips_eq_empty_of_movesN; rw [enc3_flip]; exact h
  · right; apply maskOf_injective
    rw [h, maskOf_pair, enc3_flip]

/-- **Some robot moves** when `2 ≤ |S| ≤ 7`. -/
theorem exists_mover {S : Finset (W 3)} (h2 : 2 ≤ S.card) (h7 : S.card ≤ 7) :
    ∃ p ∈ S, ahFlips S p ≠ ∅ := by
  rw [card_eq_cardN] at h2 h7
  obtain ⟨n, hn, hb, j, hj, hmv⟩ := factMover _ (maskOf_lt S) h2 h7
  refine ⟨dec3 n, (testBit_maskOf S n).1 hb |>.2, ?_⟩
  rw [← card_eq_cardN] at h2 h7
  have h1 : ¬ S.card ≤ 1 := by omega
  have h8 : S.card ≠ 8 := by omega
  intro he
  have : (⟨j, hj⟩ : Fin 3) ∈ ahFlips S (dec3 n) := by
    rw [mem_ahFlips_iff_movesN h1 h8, enc3_dec3 n hn]; exact hmv
  rw [he] at this; simp at this

/-- **Class 2.1** (two adjacent occupied nodes): each robot's only move is onto the other node. -/
theorem ahNext_P2 {S : Finset (W 3)} (h2 : S.card = 2) {p : W 3} (hp : p ∈ S) {j : Fin 3}
    (hq : flip p j ∈ S) : ahNext S p = {flip p j} := by
  have hb := (mem_iff_testBit_maskOf S p).1 hp
  have hqb := (mem_iff_testBit_maskOf S _).1 hq
  rw [enc3_flip] at hqb
  have hm := factP2 (maskOf_lt S) (by rw [← card_eq_cardN]; exact h2) (enc3_lt p) hb j.isLt hqb
  have hf : ahFlips S p = {j} := ahFlips_eq_single_of_movesN (by omega) (by omega) hm
  unfold ahNext; rw [hf]; simp

/-- **Class 3.3** (a path `flip c i – c – flip c k`): the centre stays, an end moves onto the
centre. -/
theorem ahNext_P3 {S : Finset (W 3)} (h3 : S.card = 3) {c : W 3} {i k : Fin 3} (hik : i ≠ k)
    (hc : c ∈ S) (hi : flip c i ∈ S) (hk : flip c k ∈ S) :
    ahNext S c = {c} ∧ ahNext S (flip c i) = {c} := by
  have hb := (mem_iff_testBit_maskOf S c).1 hc
  have hib := (mem_iff_testBit_maskOf S _).1 hi
  have hkb := (mem_iff_testBit_maskOf S _).1 hk
  rw [enc3_flip] at hib hkb
  have hik' : i.val ≠ k.val := fun e => hik (Fin.ext e)
  obtain ⟨hm0, hm1⟩ := factP3 (maskOf_lt S) (by rw [← card_eq_cardN]; exact h3) (enc3_lt c) hb
    i.isLt k.isLt hik' hib hkb
  refine ⟨?_, ?_⟩
  · unfold ahNext; rw [ahFlips_eq_empty_of_movesN hm0]; simp
  · rw [← enc3_flip] at hm1
    have hf : ahFlips S (flip c i) = {i} := ahFlips_eq_single_of_movesN (by omega) (by omega) hm1
    unfold ahNext; rw [hf]; simp

/-- **Class 2.2** (two nodes at distance two): a robot that moves goes to a common neighbour. -/
theorem ahNext_dist2 {S : Finset (W 3)} (h2 : S.card = 2) {p : W 3} (hp : p ∈ S) {a b : Fin 3}
    (hab : a ≠ b) (hd : flip (flip p a) b ∈ S) {q : W 3} (hq : q ∈ ahNext S p) :
    q = p ∨ ∃ j k : Fin 3, k ≠ j ∧ q = flip p j ∧ flip (flip p j) k ∈ S := by
  rcases mem_ahNext hq with ⟨_, rfl⟩ | ⟨j, hj, rfl⟩
  · exact Or.inl rfl
  right
  have hb := (mem_iff_testBit_maskOf S p).1 hp
  have hdb := (mem_iff_testBit_maskOf S _).1 hd
  rw [enc3_flip, enc3_flip] at hdb
  have hab' : a.val ≠ b.val := fun e => hab (Fin.ext e)
  obtain ⟨k, hk, hkj, hkb⟩ := factDist2 (maskOf_lt S) (by rw [← card_eq_cardN]; exact h2)
    (enc3_lt p) hb a.isLt b.isLt hab' hdb j.isLt (movesN_of_mem_ahFlips hj)
  refine ⟨j, ⟨k, hk⟩, fun e => hkj (by rw [← e]), rfl, ?_⟩
  rw [mem_iff_testBit_maskOf, enc3_flip, enc3_flip]
  exact hkb

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH
