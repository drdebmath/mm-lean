module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import Mathlib.Data.List.Range
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# shared helpers on the reading of a ring configuration by the rules of Flocchini et al.

One copy of ten small facts that several files of `RingRemaining/FlocchiniTeams` proved under different
names (hub task 4638). They are about the definitions of `Rules.lean` only: steps `fw`, `bw`,
`stepFrom`, positions `pj`, links `link`, blocks `blockNodes` and the order `lexLe` on views. No survey
row is stated here. `FlocchiniTeams/SetUpOcc.lean` imports this file, so every file that uses the
occupied nodes has these facts.

| Item | Lean | Status |
|---|---|---|
| a forward or backward step, read in `ZMod n` | `cast_fw`, `cast_bw` | PROVED |
| nodes `< n` equal in `ZMod n` are equal | `eq_of_cast_eq` | PROVED |
| a step ends on a node `< n` | `stepFrom_lt` | PROVED |
| `pj` and `link` depend only on the index modulo `kk n g` | `exc_pj_congr`, `exc_link_congr` | PROVED |
| the nodes of a block | `exc_block_getD` | PROVED |
| `lexLe` is reflexive, antisymmetric, total | `lexLe_refl`, `fb_lexLe_antisymm`, `fb_lexLe_total` | PROVED |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

/-- A forward step read in the ring: `fw n x t` is `x + t` in `ZMod n`. -/
theorem cast_fw (n x t : ℕ) : ((fw n x t : ℕ) : ZMod n) = x + t := by
  unfold fw
  rw [ZMod.natCast_mod, Nat.cast_add]

/-- A backward step read in the ring, for `0 < n`: `bw n x t` is `x - t` in `ZMod n`. -/
theorem cast_bw (n x t : ℕ) (hn : 0 < n) : ((bw n x t : ℕ) : ZMod n) = x - t := by
  unfold bw
  have := Nat.mod_lt t hn
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_mod,
    ZMod.natCast_self, add_zero]

/-- Two nodes `< n` that are equal in `ZMod n` are equal. -/
theorem eq_of_cast_eq {n a b : ℕ} (ha : a < n) (hb : b < n) (h : (a : ZMod n) = b) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

/-- For `0 < n` a step in either direction ends on a node `< n`. -/
theorem stepFrom_lt (n x t : ℕ) (b : Bool) (hn : 0 < n) : stepFrom n x t b < n := by
  cases b <;> exact Nat.mod_lt _ hn

/-- The position `pj n g a` of a robot depends only on its index modulo `kk n g`. -/
theorem exc_pj_congr (n : ℕ) (g : ℕ → ℕ) (a b : ℕ) (h : a % kk n g = b % kk n g) :
    pj n g a = pj n g b := by
  unfold pj; rw [h]

/-- Whether robot `a` is linked to the next robot depends only on its index modulo `kk n g`. -/
theorem exc_link_congr (n : ℕ) (g : ℕ → ℕ) (a b : ℕ) (h : a % kk n g = b % kk n g) :
    link n g a = link n g b := by
  unfold link gap
  rw [exc_pj_congr n g a b h, exc_pj_congr n g (a + 1) (b + 1) (Nat.ModEq.add_right 1 h)]

/-- The `i`-th node of the block that starts at robot `f` is the position of robot `f + i`. -/
theorem exc_block_getD (n : ℕ) (g : ℕ → ℕ) (f i : ℕ) (hi : i < bsize n g f) :
    (blockNodes n g f).getD i 0 = pj n g (f + i) := by
  unfold blockNodes
  have hl : i < (List.map (fun t => pj n g (f + t)) (List.range (bsize n g f))).length := by
    simpa using hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
  simp

/-- `lexLe` is reflexive. -/
theorem lexLe_refl : ∀ l : List ℕ, lexLe l l = true
  | [] => rfl
  | a :: l => by simp [lexLe, lexLe_refl l]

/-- `lexLe` is antisymmetric. -/
theorem fb_lexLe_antisymm : ∀ l m : List ℕ, lexLe l m = true → lexLe m l = true → l = m
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [lexLe] at h
  | _ :: _, [], h, _ => by simp [lexLe] at h
  | a :: l, b :: m, h1, h2 => by
    simp only [lexLe, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h1 h2
    rcases h1 with h1 | ⟨rfl, h1⟩
    · rcases h2 with h2 | ⟨h2, _⟩ <;> omega
    · rcases h2 with h2 | ⟨_, h2⟩
      · omega
      · rw [fb_lexLe_antisymm l m h1 h2]

/-- `lexLe` is total: if `lexLe l m` fails then `lexLe m l` holds. -/
theorem fb_lexLe_total : ∀ l m : List ℕ, lexLe l m = false → lexLe m l = true
  | [], _, h => by simp [lexLe] at h
  | _ :: _, [], _ => rfl
  | a :: l, b :: m, h => by
    have ih := fb_lexLe_total l m
    simp only [lexLe] at h ⊢
    by_cases hab : a < b
    · simp [hab] at h
    · by_cases hba : b < a
      · simp [hba]
      · have e : a = b := by omega
        subst e
        simp at h ⊢
        exact ih h

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
