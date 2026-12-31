module

public import MobilityMatters.Survey.TreasureHunt.Advice.Scheme

@[expose] public section

/-!
# Encoding the shared index and path colors

Part of the shared coloring proof for hub task #3180.

The advice is a sequence of numbers, each in a field of `w` bits preceded by `w` in unary
(`packNat`): the depth `D` (field `D`), the scale `m` (field `L + 2`, `L = log₂ log₂ e`), the
width `b` (field `b`), the index `s` (field `b + L + 3`), then the `D` path colours (field `b + 3`
each).  The decoder (`packDec`) reads them back (`readNat_pack`, `readList_pack`); its length is
`D(2 log₂(e/C) + 19) + 4 log₂(e/C) + 4L + 34` bits (`packEnc_length`, `pack_len_arith`).

| Source | Lean | Status |
|---|---|---|
| [Miller2015Tradeoffs] Thm 4.1 p.14, alternative argument | `pack_colors` | PROVED |
| self-delimiting fields and their decoder | `packNat`, `readNat`, `readList`, `packEnc`, `packDec` | DEFINED |
| decoding the encoding; its length | `readNat_pack`, `readList_pack`, `packDec_enc`, `packEnc_length` | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.AdviceTreeCore

/-- A number in a field of `w` bits, with the width `w` in unary first. -/
def packNat (w n : ℕ) : List Bool :=
  List.replicate w true ++ false :: AdviceEncoding.bitsOf w n

/-- Read one field: the unary width, then that many bits; return the number and the rest. -/
def readNat (l : List Bool) : ℕ × List Bool :=
  (AdviceEncoding.bitsVal ((l.drop ((l.takeWhile id).length + 1)).take (l.takeWhile id).length),
    (l.drop ((l.takeWhile id).length + 1)).drop (l.takeWhile id).length)

/-- Read `k` fields. -/
def readList : ℕ → List Bool → List ℕ
  | 0, _ => []
  | k + 1, l => (readNat l).1 :: readList k (readNat l).2

/-- A field of `packNat` is `2 * w + 1` bits long: the `w` unary width bits, the `false`
terminator, and the `w` payload bits. The value `n` does not enter, so the length is fixed by the
width alone (a value not fitting `w` bits is truncated by `bitsOf`). This is the width used by
`flatMap_pack_length` and `packEnc_length`, and the one bounded in `pack_len_arith`. -/
theorem packNat_length (w n : ℕ) : (packNat w n).length = 2 * w + 1 := by
  simp [packNat, AdviceEncoding.bitsOf_length]
  omega

/-- The unary width of a field is the initial run of `true`s: the `false` terminator stops the
`takeWhile`, so the scan reads exactly the `w` bits of `List.replicate w true` and never reaches
the payload `t`. This is what lets `readNat` recover `w` from `packNat` in `readNat_pack`. -/
theorem takeWhile_rep (w : ℕ) (t : List Bool) :
    (List.replicate w true ++ false :: t).takeWhile id = List.replicate w true := by
  induction w with
  | zero => simp
  | succ w ih => simp [List.replicate_succ, ih]

/-- One field round-trips on a longer string: reading `packNat w n ++ r` returns the value `n` and
the untouched rest `r`. The only side condition is `hn : n < 2 ^ w`, which makes the truncated
`bitsOf w n` read back as `n` (via `bitsVal_bitsOf` and `Nat.mod_eq_of_lt`). It is the step lemma
of `readList_pack` and hence of `packDec_enc`. -/
theorem readNat_pack (w n : ℕ) (r : List Bool) (hn : n < 2 ^ w) :
    readNat (packNat w n ++ r) = (n, r) := by
  have he : packNat w n ++ r =
      (List.replicate w true ++ [false]) ++ (AdviceEncoding.bitsOf w n ++ r) := by
    simp [packNat]
  have ht : ((packNat w n ++ r).takeWhile id).length = w := by
    rw [he, show (List.replicate w true ++ [false]) ++ (AdviceEncoding.bitsOf w n ++ r)
      = List.replicate w true ++ false :: (AdviceEncoding.bitsOf w n ++ r) by simp,
      takeWhile_rep, List.length_replicate]
  have hd : (packNat w n ++ r).drop (w + 1) = AdviceEncoding.bitsOf w n ++ r := by
    rw [he]; exact List.drop_left' (by simp)
  unfold readNat
  rw [ht, hd, List.take_left' (AdviceEncoding.bitsOf_length w n),
    List.drop_left' (AdviceEncoding.bitsOf_length w n), AdviceEncoding.bitsVal_bitsOf,
    Nat.mod_eq_of_lt hn]

/-- A list of `cs.length` fields round-trips: reading `cs.length` fields from the concatenation
`cs.flatMap (packNat w) ++ r` returns the list `cs` itself, leaving `r` unread. The hypothesis
`hc` says every entry fits its `w`-bit field, which is exactly what `readNat_pack` needs for each
step. This is the list-level half of the decoder correctness in `packDec_enc`. -/
theorem readList_pack (w : ℕ) (cs : List ℕ) (r : List Bool) (hc : ∀ c ∈ cs, c < 2 ^ w) :
    readList cs.length (cs.flatMap (packNat w) ++ r) = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.length_cons, List.flatMap_cons, List.append_assoc, readList,
      readNat_pack w c _ (hc c (by simp))]
    simp only [ih (fun x hx => hc x (by simp [hx]))]

/-- The packed width of a list of colours: `cs.length` fields of `packNat` occupy
`cs.length * (2 * w + 1)` bits in total. This is the `cs`-part of `packEnc_length` and the
`D * (2 * (b + 3) + 1)` term of the bound in `pack_colors`. -/
theorem flatMap_pack_length (w : ℕ) (cs : List ℕ) :
    (cs.flatMap (packNat w)).length = cs.length * (2 * w + 1) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.length_append, packNat_length, ih, List.length_cons]
    ring

/-- The advice: `D`, `m` in `wm` bits, `b`, `s` in `ws` bits, the colours in `b + 3` bits. -/
def packEnc (D wm m b ws s : ℕ) (cs : List ℕ) : List Bool :=
  packNat D D ++ (packNat wm m ++ (packNat b b ++ (packNat ws s ++
    (cs.flatMap (packNat (b + 3)) ++ []))))

/-- The decoder: the depth, and the test "port `x` has the colour of level `i`". -/
def packDec (h : ℕ → ℕ → ℕ → ℕ → ℕ) (l : List Bool) : ℕ × (ℕ → ℕ → Bool) :=
  ((readNat l).1, fun i x => decide (h (readNat (readNat l).2).1
    (readNat (readNat (readNat l).2).2).1 (readNat (readNat (readNat (readNat l).2).2).2).1 x =
    (readList (readNat l).1 (readNat (readNat (readNat (readNat l).2).2).2).2).getD i 0))

/-- The exact bit length of the advice produced by `packEnc`: the four header fields
(`2 * D + 1`, `2 * wm + 1`, `2 * b + 1`, `2 * ws + 1`) plus `cs.length` colour fields of
`2 * (b + 3) + 1` bits. It is the left-hand side that `pack_len_arith` bounds and that
`pack_colors` evaluates at `wm = L + 2`, `b = k + 5`, `ws = k + 5 + L + 3`. -/
theorem packEnc_length (D wm m b ws s : ℕ) (cs : List ℕ) :
    (packEnc D wm m b ws s cs).length =
      (2 * D + 1) + ((2 * wm + 1) + ((2 * b + 1) + ((2 * ws + 1) +
        cs.length * (2 * (b + 3) + 1)))) := by
  simp only [packEnc, List.length_append, packNat_length, flatMap_pack_length, List.length_nil,
    Nat.add_zero]

/-- The decoder inverts the encoder on a well-fitting advice string: on
`packEnc cs.length wm m b ws s cs` it returns the depth `cs.length` and the port test
`fun i x => decide (h m b s x = cs.getD i 0)`. The three hypotheses are exactly the field bounds
`m < 2 ^ wm`, `s < 2 ^ ws` and `∀ c ∈ cs, c < 2 ^ (b + 3)` that make each field round-trip
(`readNat_pack`, `readList_pack`); the depth and width fields fit by
`Nat.lt_two_pow_self`. This is the correctness of `packDec` used by `pack_colors`. -/
theorem packDec_enc (h : ℕ → ℕ → ℕ → ℕ → ℕ) (wm m b ws s : ℕ) (cs : List ℕ)
    (hm : m < 2 ^ wm) (hs : s < 2 ^ ws) (hc : ∀ c ∈ cs, c < 2 ^ (b + 3)) :
    packDec h (packEnc cs.length wm m b ws s cs) =
      (cs.length, fun i x => decide (h m b s x = cs.getD i 0)) := by
  unfold packDec packEnc
  rw [readNat_pack _ _ _ (Nat.lt_two_pow_self), readNat_pack _ _ _ hm,
    readNat_pack _ _ _ (Nat.lt_two_pow_self), readNat_pack _ _ _ hs, readList_pack _ _ _ hc]

/-- The arithmetic step of the length bound: at `wm = L + 2`, `b = k + 5`,
`ws = k + 5 + L + 3` and colour width `b + 3`, the length of `packEnc_length` is at most
`64 * (D * (k + 1) + L) + 64`. The only assumption is the depth bound `hD : 3 ≤ D` of
Thm 4.1, which is used to absorb the `D`-many colour fields; the constant `64` is slack. -/
theorem pack_len_arith (D k L : ℕ) (hD : 3 ≤ D) :
    (2 * D + 1) + ((2 * (L + 2) + 1) + ((2 * (k + 5) + 1) + ((2 * (k + 5 + L + 3) + 1) +
      D * (2 * (k + 5 + 3) + 1)))) ≤ 64 * (D * (k + 1) + L) + 64 := by
  nlinarith [Nat.mul_le_mul_right k hD]

/-- A decoder for the depth and the port tests. On the encoded string it uses the same
row at every depth. The oracle supplies the path ports, which the decoder cannot see. -/
theorem pack_colors (h : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hq : ∀ m b s x, h m b s x < 2 ^ (b + 3)) :
    ∃ dec : List Bool → ℕ × (ℕ → ℕ → Bool),
      ∀ D e C : ℕ, 3 ≤ D → D ≤ C → C ≤ e →
      let m := Nat.log 2 e + 2
      let b := Nat.log 2 (e / C) + 5
      ∀ s : ℕ, s < 2 ^ b * (2 * m + 1) → ∀ p : ℕ → ℕ,
        ∃ l : List Bool,
          l.length ≤ 64 * (D * (Nat.log 2 (e / C) + 1) + Nat.log 2 (Nat.log 2 e)) + 64 ∧
          (dec l).1 = D ∧
          ∀ i < D, ∀ x, (dec l).2 i x = decide (h m b s x = h m b s (p i)) := by
  refine ⟨packDec h, ?_⟩
  intro D e C hD _ _
  have key : ∀ s, s < 2 ^ (Nat.log 2 (e / C) + 5) * (2 * (Nat.log 2 e + 2) + 1) →
      ∀ p : ℕ → ℕ, ∃ l : List Bool,
        l.length ≤ 64 * (D * (Nat.log 2 (e / C) + 1) + Nat.log 2 (Nat.log 2 e)) + 64 ∧
        (packDec h l).1 = D ∧
        ∀ i < D, ∀ x, (packDec h l).2 i x =
          decide (h (Nat.log 2 e + 2) (Nat.log 2 (e / C) + 5) s x =
            h (Nat.log 2 e + 2) (Nat.log 2 (e / C) + 5) s (p i)) := by
    intro s hs p
    set k := Nat.log 2 (e / C)
    set L := Nat.log 2 (Nat.log 2 e)
    have hn : Nat.log 2 e < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 : 2 ≤ 2 ^ (L + 1) :=
      le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 1 ≤ L + 1 by omega))
    have hp2 : 2 ^ (L + 2) = 2 ^ (L + 1) * 2 := pow_succ _ _
    have hp3 : 2 ^ (L + 3) = 2 ^ (L + 2) * 2 := pow_succ _ _
    have hm : Nat.log 2 e + 2 < 2 ^ (L + 2) := by omega
    have hs' : s < 2 ^ (k + 5 + L + 3) := by
      rw [show k + 5 + L + 3 = (k + 5) + (L + 3) by ring, pow_add]
      exact lt_of_lt_of_le hs (Nat.mul_le_mul_left _ (by omega))
    set cs := (List.range D).map
      (fun i => h (Nat.log 2 e + 2) (k + 5) s (p i)) with hcs
    have hlen : cs.length = D := by simp [hcs]
    have hc : ∀ c ∈ cs, c < 2 ^ (k + 5 + 3) := by
      intro c hc
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hc
      exact hq _ _ _ _
    refine ⟨packEnc cs.length (L + 2) (Nat.log 2 e + 2) (k + 5) (k + 5 + L + 3) s cs, ?_, ?_, ?_⟩
    · rw [packEnc_length, hlen]
      exact pack_len_arith D k L hD
    · rw [packDec_enc h _ _ _ _ _ cs hm hs' hc, hlen]
    · intro i hi x
      rw [packDec_enc h _ _ _ _ _ cs hm hs' hc]
      simp [hcs, List.getD_eq_getElem?_getD, hi]
  exact key

end MobilityMatters.Survey.TreasureHunt.AdviceTreeCore
