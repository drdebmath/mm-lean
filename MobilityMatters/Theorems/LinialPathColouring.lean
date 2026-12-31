module

public import MobilityMatters.Assemble.GraphAgents.NodeLabelledView
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Iterate

@[expose] public section

/-!
# Linial's lower bound: 3-colouring a labelled path takes about `log* n / 2` rounds (task #6888)

Shared mathematics on the LOCAL model, without agents and without a survey row.

**Windows.** A `t`-round rule on a path is a function of the `2t + 1` labels within distance `t`.
A rule for windows of length `k + 2` with colour set `C` gives one for windows of length `k + 1` with
colour set `Finset C` (the colours that can still follow); a rule for windows of length `1` is
injective on the labels. Only increasing sequences are used, so all windows consist of distinct labels.

**Ends of the path.** The view of radius `t` (`view`) is `none` beyond an end of the path, and every
visible node also shows whether it has a left and a right neighbour. The rule therefore knows the
orientation and the degrees of the visible nodes, which is at least what `t` rounds of the LOCAL
model give (labels only, or no orientation, is a special case). It may depend on `n`, `t` and `I`.
[Miller2025Fast] (p. 7) lets the first `i` rounds depend on the `(i - 1)`-neighbourhood; here `i`
rounds may depend on radius `i`, so the lower bound covers that convention as well.

**log\*.** `paperLogStar` is the function of [Miller2025Fast], p. 3, with the real `log₂`. The engine's
`logStar` uses the rounded-down `Nat.log 2` and can be smaller by one (`n = 3`: 1 against 2). Both bounds are
given; the constant of Proposition 2.2 is the paper's.

## Table (source → Lean name → status)

| Source | Lean name | Status, hypotheses |
|---|---|---|
| [Miller2025Fast] p. 3, log* | `paperLogStar`, `paperLogStar_of_le_one`, `paperLogStar_of_one_lt` | DEFINED / PROVED |
| Linial's step, as in the simplified proof that [Miller2025Fast] p. 7 cites (its ref. [27]; not itself consulted) | `card_le_of_increasing` | PROVED; `hF`: the two windows of every increasing sequence of `k + 2` labels of `I` get different colours |
| Window form of [Miller2025Fast] Prop. 2.2, p. 7 | `linial_windows`, `linial_windows_paperLogStar` | PROVED; `hF`: the same for every sequence of `2t + 2` distinct labels of `I` |
| [Miller2025Fast] Prop. 2.2, p. 7, for `t`-round rules | `exists_bad_path`, `exists_bad_path_logStar` | PROVED; `hI`: `I` has `n` labels; `ht`: `2t + 2 < log* n` (engine's log*: `2t + 1 < logStar n`) |
| [Miller2025Fast] Prop. 2.2, p. 7, with a running time per node | `proposition_2_2` | PROVED; `hn`: `n ≥ 1`; `hI`: `I` has `n` labels; `hA`: `A` properly 3-colours every path labelled from `I`. An algorithm is a `PathAlgorithm`: the colour of a node is fixed by its view of radius its running time |
| Prop. 2.2 is not vacuous | `exists_proper_algorithm` | PROVED |
| LOCAL-model message passing (rounds, messages, states) | — | NOT FORMALISED: replaced by views, as the paper does on p. 7 |
-/

namespace MobilityMatters.Theorems.LinialPathColouring

open MobilityMatters.Assemble.GraphAgents.NodeLabelledView

/-! ## Towers and log* -/

/-- The tower of twos: `1, 2, 4, 16, 65536, …`. -/
def tower (k : ℕ) : ℕ := (fun m => 2 ^ m)^[k] 1

theorem tower_succ (k : ℕ) : tower (k + 1) = 2 ^ tower k := by
  simp only [tower, Function.iterate_succ_apply']

/-- `k + 4 ≤ tower (k + 2)`. -/
theorem add_four_le_tower (k : ℕ) : k + 4 ≤ tower (k + 2) := by
  induction k with
  | zero => simp [tower]
  | succ k ih =>
    have h := Nat.lt_two_pow_self (n := tower (k + 2))
    rw [show k + 1 + 2 = (k + 2) + 1 from rfl, tower_succ]
    omega

/-- `k` exponentials on top of three colours stay below the tower of height `k + 2`. -/
theorem iterate_three_lt_tower (k : ℕ) : (fun m => 2 ^ m)^[k] 3 < tower (k + 2) := by
  have hE : StrictMono (fun m : ℕ => 2 ^ m) := fun a b h => Nat.pow_lt_pow_right (by norm_num) h
  have h := hE.iterate k (show 3 < 4 by norm_num)
  simpa [tower, Function.iterate_add_apply] using h

/-- The engine's `logStar` (rounded-down logarithms) below a tower. -/
theorem logStar_le_of_lt_tower (k : ℕ) : ∀ n : ℕ, n < tower (k + 1) → logStar n ≤ k := by
  induction k with
  | zero =>
    intro n hn
    have : n < 2 := by simpa [tower] using hn
    rw [logStar_of_le_one (by omega)]
  | succ k ih =>
    intro n hn
    by_cases h1 : n ≤ 1
    · rw [logStar_of_le_one h1]; omega
    · rw [logStar_of_one_lt (by omega)]
      rw [tower_succ] at hn
      exact Nat.succ_le_succ (ih _ (Nat.log_lt_of_lt_pow (by omega) hn))

/-- **log\*** of [Miller2025Fast], p. 3: how often the real `log₂` is applied until the value is at
most `1`. The recursion of the paper is `paperLogStar_of_le_one` and `paperLogStar_of_one_lt`. -/
noncomputable def paperLogStar (x : ℝ) : ℕ := sInf {k | (Real.logb 2)^[k] x ≤ 1}

theorem exists_iterate_le_one (k : ℕ) :
    ∀ x : ℝ, x ≤ tower k → ∃ j ≤ k, (Real.logb 2)^[j] x ≤ 1 := by
  induction k with
  | zero => exact fun x hx => ⟨0, le_rfl, by simpa [tower] using hx⟩
  | succ k ih =>
    intro x hx
    by_cases h1 : x ≤ 1
    · exact ⟨0, Nat.zero_le _, by simpa using h1⟩
    · have hlog : Real.logb 2 x ≤ tower k := by
        rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith), Real.rpow_natCast]
        rw [tower_succ] at hx
        exact_mod_cast hx
      obtain ⟨j, hj, h⟩ := ih _ hlog
      exact ⟨j + 1, by omega, by rwa [Function.iterate_succ_apply]⟩

/-- `log* x ≤ k` for `x` at most the tower of height `k`. -/
theorem paperLogStar_le_of_le_tower {k : ℕ} {x : ℝ} (hx : x ≤ tower k) : paperLogStar x ≤ k := by
  obtain ⟨j, hj, h⟩ := exists_iterate_le_one k x hx
  exact (Nat.sInf_le h).trans hj

theorem paperLogStar_of_le_one {x : ℝ} (hx : x ≤ 1) : paperLogStar x = 0 :=
  Nat.sInf_eq_zero.2 (Or.inl (by simpa using hx))

theorem paperLogStar_of_one_lt {x : ℝ} (hx : 1 < x) :
    paperLogStar x = 1 + paperLogStar (Real.logb 2 x) := by
  have hne : ∀ y : ℝ, {k | (Real.logb 2)^[k] y ≤ 1}.Nonempty := by
    intro y
    obtain ⟨m, hm⟩ := exists_nat_ge y
    have h4 := add_four_le_tower m
    have h5 : (m : ℝ) ≤ tower (m + 2) := by exact_mod_cast (by omega : m ≤ tower (m + 2))
    obtain ⟨j, -, h⟩ := exists_iterate_le_one (m + 2) y (hm.trans h5)
    exact ⟨j, h⟩
  apply le_antisymm
  · have h : (Real.logb 2)^[paperLogStar (Real.logb 2 x)] (Real.logb 2 x) ≤ 1 :=
      Nat.sInf_mem (hne (Real.logb 2 x))
    rw [add_comm]
    exact Nat.sInf_le (by simpa only [Set.mem_ofPred_eq, Function.iterate_succ_apply] using h)
  · have h : (Real.logb 2)^[paperLogStar x] x ≤ 1 := Nat.sInf_mem (hne x)
    rcases Nat.eq_zero_or_eq_succ_pred (paperLogStar x) with h0 | hj
    · rw [h0] at h
      exact absurd h (by simpa using hx)
    · rw [hj, Function.iterate_succ_apply] at h
      have := Nat.sInf_le (s := {k | (Real.logb 2)^[k] (Real.logb 2 x) ≤ 1}) h
      change paperLogStar (Real.logb 2 x) ≤ _ at this
      omega

/-! ## Rules on windows -/

section Windows

variable {α : Type*} [LinearOrder α]

/-- A strictly increasing sequence stays so when a larger last element is added. -/
theorem strictMono_snoc {k : ℕ} {s : Fin (k + 1) → α} (hs : StrictMono s) {y : α}
    (hy : s (Fin.last k) < y) : StrictMono (Fin.snoc s y : Fin (k + 2) → α) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  induction i using Fin.lastCases with
  | last => rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]; exact hy
  | cast i =>
    rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
    exact hs (Fin.castSucc_lt_succ)

/-- **Linial's elimination.** If a rule on windows of `k + 1` labels gives different colours to the
two windows of every increasing sequence of `k + 2` labels of `I`, then `I` has at most
`2^(2^(…^|C|))` labels, with `k` exponentials. -/
theorem card_le_of_increasing (I : Finset α) (k : ℕ) :
    ∀ (C : Type) [Fintype C] (F : (Fin (k + 1) → α) → C),
      (∀ s : Fin (k + 2) → α, StrictMono s → (∀ i, s i ∈ I) →
        F (fun i => s i.castSucc) ≠ F (fun i => s i.succ)) →
      I.card ≤ (fun m => 2 ^ m)^[k] (Fintype.card C) := by
  classical
  induction k with
  | zero =>
    intro C _ F hF
    have key : ∀ x ∈ I, ∀ y ∈ I, x < y → F (fun _ => x) ≠ F (fun _ => y) := by
      intro x hx y hy hxy
      have h := hF ![x, y] (by
        rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i; simpa using hxy) (by
        intro i; fin_cases i <;> simp [hx, hy])
      have e1 : (fun i : Fin 1 => ![x, y] i.castSucc) = fun _ => x := by
        funext i; fin_cases i; rfl
      have e2 : (fun i : Fin 1 => ![x, y] i.succ) = fun _ => y := by
        funext i; fin_cases i; rfl
      rwa [e1, e2] at h
    refine Finset.card_le_card_of_injOn (t := Finset.univ) (fun x => F fun _ => x)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
    intro x hx y hy hxy
    rcases lt_trichotomy x y with h | h | h
    · exact absurd hxy (key x hx y hy h)
    · exact h
    · exact absurd hxy.symm (key y hy x hx h)
  | succ k ih =>
    intro C _ F hF
    let G : (Fin (k + 1) → α) → Finset C := fun w =>
      Finset.univ.filter fun c =>
        ∃ y ∈ I, w (Fin.last k) < y ∧ F (Fin.snoc w y : Fin (k + 2) → α) = c
    have h := ih (Finset C) G (by
      intro s hs hI heq
      have h1 : F s ∈ G (fun i => s i.castSucc) := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, s (Fin.last _), hI _,
          hs (Fin.castSucc_lt_last _), congrArg F ?_⟩
        exact Fin.snoc_init_self (α := fun _ => α) s
      rw [heq] at h1
      obtain ⟨-, y, hy, hlt, hc⟩ := Finset.mem_filter.1 h1
      have hlt' : s (Fin.last _) < y := by simpa using hlt
      refine hF (Fin.snoc s y : Fin (k + 3) → α) (strictMono_snoc hs hlt') ?_ ?_
      · intro i
        induction i using Fin.lastCases with
        | last => rw [Fin.snoc_last]; exact hy
        | cast i => rw [Fin.snoc_castSucc]; exact hI i
      · have e1 : (fun i : Fin (k + 2) => (Fin.snoc s y : Fin (k + 3) → α) i.castSucc) = s := by
          funext i; rw [Fin.snoc_castSucc]
        have e2 : (fun i : Fin (k + 2) => (Fin.snoc s y : Fin (k + 3) → α) i.succ)
            = (Fin.snoc (fun i : Fin (k + 1) => s i.succ) y : Fin (k + 2) → α) := by
          funext i
          induction i using Fin.lastCases with
          | last => rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
          | cast i => rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        rw [e1, e2, hc])
    rwa [Fintype.card_finset] at h

/-- Three colours, windows of `2t + 1` labels, increasing sequences only: fewer labels than the
tower of height `2t + 2`. -/
theorem card_lt_tower (I : Finset α) (t : ℕ) (F : (Fin (2 * t + 1) → α) → Fin 3)
    (hF : ∀ s : Fin (2 * t + 2) → α, StrictMono s → (∀ i, s i ∈ I) →
      F (fun i => s i.castSucc) ≠ F (fun i => s i.succ)) :
    I.card < tower (2 * t + 2) := by
  have h := card_le_of_increasing I (2 * t) (Fin 3) F hF
  rw [Fintype.card_fin] at h
  exact h.trans_lt (iterate_three_lt_tower _)

/-- **Linial's lower bound over windows.** If a rule on windows of `2t + 1` labels gives different
colours, out of three, to the two windows of every sequence of `2t + 2` distinct labels of `I`,
then `log* |I| ≤ 2t + 1`, for the engine's `logStar`. -/
theorem linial_windows (I : Finset α) (t : ℕ) (F : (Fin (2 * t + 1) → α) → Fin 3)
    (hF : ∀ s : Fin (2 * t + 2) → α, Function.Injective s → (∀ i, s i ∈ I) →
      F (fun i => s i.castSucc) ≠ F (fun i => s i.succ)) :
    logStar I.card ≤ 2 * t + 1 :=
  logStar_le_of_lt_tower _ _ (card_lt_tower I t F fun s hs => hF s hs.injective)

/-- `linial_windows` for the log* of [Miller2025Fast]: `log* |I| ≤ 2t + 2`. -/
theorem linial_windows_paperLogStar (I : Finset α) (t : ℕ) (F : (Fin (2 * t + 1) → α) → Fin 3)
    (hF : ∀ s : Fin (2 * t + 2) → α, Function.Injective s → (∀ i, s i ∈ I) →
      F (fun i => s i.castSucc) ≠ F (fun i => s i.succ)) :
    paperLogStar I.card ≤ 2 * t + 2 :=
  paperLogStar_le_of_le_tower
    (by exact_mod_cast (card_lt_tower I t F fun s hs => hF s hs.injective).le)

end Windows

/-! ## Labelled paths and views -/

section Paths

variable {α : Type*} {n : ℕ}

/-- The path with node labels `ℓ` (node `i` is adjacent to node `i + 1`) is labelled injectively
from `I`. -/
def LabelledFrom (I : Finset α) (ℓ : Fin n → α) : Prop := Function.Injective ℓ ∧ ∀ v, ℓ v ∈ I

/-- Adjacent nodes of the path have different colours. -/
def ProperOnPath {C : Type*} (col : Fin n → C) : Prop :=
  ∀ u v : Fin n, (u : ℕ) + 1 = v → col u ≠ col v

/-- What is seen at position `i`: `none` outside the path; at a node, its label and whether it has
a left and a right neighbour. -/
def nodeInfo (ℓ : Fin n → α) (i : ℤ) : Option (α × Bool × Bool) :=
  if h : 0 ≤ i ∧ i < n then
    some (ℓ ⟨i.toNat, by omega⟩, decide (0 < i), decide (i + 1 < n))
  else none

/-- The view of radius `t` of node `v`: at offset `d`, `|d| ≤ t`, the node `v + d`; `none` beyond
an end of the path and outside the radius. -/
def view (t : ℕ) (ℓ : Fin n → α) (v : Fin n) : ℤ → Option (α × Bool × Bool) :=
  fun d => if -(t : ℤ) ≤ d ∧ d ≤ t then nodeInfo ℓ (v + d) else none

/-- The view of radius `t` with labels `w` when no end of the path is visible. -/
def interiorView (t : ℕ) (w : Fin (2 * t + 1) → α) : ℤ → Option (α × Bool × Bool) :=
  fun d => if h : -(t : ℤ) ≤ d ∧ d ≤ t then some (w ⟨(d + t).toNat, by omega⟩, true, true) else none

/-- A node at distance more than `t` from both ends has the interior view of its window. -/
theorem view_eq_interiorView {t : ℕ} {ℓ : Fin n → α} {w : Fin (2 * t + 1) → α} {p : ℕ}
    (hp : t + 1 ≤ p) (hpn : p + t + 1 < n)
    (hw : ∀ i : Fin (2 * t + 1), ℓ ⟨p - t + i, by omega⟩ = w i) :
    view t ℓ ⟨p, by omega⟩ = interiorView t w := by
  funext d
  unfold view interiorView nodeInfo
  by_cases h : -(t : ℤ) ≤ d ∧ d ≤ t
  · have h' : 0 ≤ (p : ℤ) + d ∧ (p : ℤ) + d < n := by omega
    rw [ite_eq_left h, dite_eq_left h, dite_eq_left h', ← hw]
    have e : ((p : ℤ) + d).toNat = p - t + (d + t).toNat := by omega
    have e1 : 0 < (p : ℤ) + d := by omega
    have e2 : (p : ℤ) + d + 1 < n := by omega
    simp only [e, e1, e2, decide_true]
  · rw [ite_eq_right h, dite_eq_right h]

/-- A larger radius shows at least as much. -/
theorem view_eq_of_le {r t : ℕ} (hrt : r ≤ t) {ℓ ℓ' : Fin n → α} {v v' : Fin n}
    (h : view t ℓ v = view t ℓ' v') : view r ℓ v = view r ℓ' v' := by
  funext d
  have hd := congrFun h d
  unfold view at hd ⊢
  by_cases hr : -(r : ℤ) ≤ d ∧ d ≤ r
  · rw [ite_eq_left (by omega), ite_eq_left (by omega)] at hd
    rw [ite_eq_left hr, ite_eq_left hr, hd]
  · rw [ite_eq_right hr, ite_eq_right hr]

/-- If `m + 2 ≤ n`, then `m` distinct labels of `I` can be placed at the nodes `1, …, m` of a path on
`n = |I|` nodes labelled from `I`. -/
theorem exists_path_through [DecidableEq α] {I : Finset α} (hI : I.card = n) {m : ℕ} (hm : m + 2 ≤ n)
    {s : Fin m → α} (hs : Function.Injective s) (hsI : ∀ i, s i ∈ I) :
    ∃ ℓ : Fin n → α, LabelledFrom I ℓ ∧ ∀ i : Fin m, ℓ ⟨1 + i, by omega⟩ = s i := by
  let e : Fin m → Fin n := fun i => ⟨1 + i, by omega⟩
  have he : Function.Injective e := by
    intro i j h
    have := congrArg Fin.val h
    simp only [e] at this
    exact Fin.ext (by omega)
  by_cases hm0 : m = 0
  · subst hm0
    obtain ⟨g⟩ : Nonempty (Fin n ≃ I) := ⟨(Fintype.equivFinOfCardEq (by simpa using hI)).symm⟩
    exact ⟨fun v => g v, ⟨Subtype.val_injective.comp g.injective, fun v => (g v).2⟩,
      fun i => i.elim0⟩
  · have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    have hinv : ∀ i, s (Function.invFun e (e i)) = s i := fun i => by
      rw [Function.leftInverse_invFun he i]
    obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (α := Fin n) (t := I)
      (by simpa using hI.symm) (s := Finset.univ.image e) (f := fun v => s (Function.invFun e v))
      (by
        intro x hx
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
        exact hsI _)
      (by
        intro u hu v hv huv
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
        have h : s i = s j := by simpa only [hinv] using huv
        rw [hs h])
    refine ⟨fun v => g v, ⟨Subtype.val_injective.comp g.injective, fun v => (g v).2⟩, fun i => ?_⟩
    exact (hg (e i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))).trans (hinv i)

/-- A `t`-round rule that properly 3-colours every path on `n = |I|` nodes labelled from `I` forces
`n` to be below the tower of height `2t + 2`. -/
theorem lt_tower_of_proper [LinearOrder α] {I : Finset α} (hI : I.card = n) (t : ℕ)
    (F : (ℤ → Option (α × Bool × Bool)) → Fin 3)
    (hF : ∀ ℓ : Fin n → α, LabelledFrom I ℓ → ProperOnPath fun v => F (view t ℓ v)) :
    n < tower (2 * t + 2) := by
  by_cases hn : 2 * t + 4 ≤ n
  · rw [← hI]
    refine card_lt_tower I t (fun w => F (interiorView t w)) fun s hs hsI => ?_
    obtain ⟨ℓ, hℓ, hs'⟩ := exists_path_through hI (m := 2 * t + 2) hn hs.injective hsI
    have h := hF ℓ hℓ ⟨t + 1, by omega⟩ ⟨t + 2, by omega⟩ rfl
    have h1 : view t ℓ ⟨t + 1, by omega⟩ = interiorView t fun i => s i.castSucc := by
      refine view_eq_interiorView le_rfl (by omega) fun i => ?_
      rw [← hs' i.castSucc]
      congr 1
      exact Fin.ext (by simp)
    have h2 : view t ℓ ⟨t + 2, by omega⟩ = interiorView t fun i => s i.succ := by
      refine view_eq_interiorView (by omega) (by omega) fun i => ?_
      rw [← hs' i.succ]
      congr 1
      exact Fin.ext (by simp only [Fin.val_succ]; omega)
    simpa only [h1, h2] using h
  · have := add_four_le_tower (2 * t)
    omega

/-- **Proposition 2.2 of [Miller2025Fast] for `t`-round rules.** Let `I` be a set of `n` labels and
`2t + 2 < log* n`. For every rule on views of radius `t` there is a path on `n` nodes, labelled
injectively from `I`, with two adjacent nodes of the same colour. -/
theorem exists_bad_path [LinearOrder α] {I : Finset α} (hI : I.card = n) {t : ℕ}
    (ht : 2 * t + 2 < paperLogStar n) (F : (ℤ → Option (α × Bool × Bool)) → Fin 3) :
    ∃ ℓ : Fin n → α, LabelledFrom I ℓ ∧
      ∃ u v : Fin n, (u : ℕ) + 1 = v ∧ F (view t ℓ u) = F (view t ℓ v) := by
  by_contra hcon
  push Not at hcon
  have h := lt_tower_of_proper hI t F fun ℓ hℓ u v huv => hcon ℓ hℓ u v huv
  have h' : paperLogStar n ≤ 2 * t + 2 := paperLogStar_le_of_le_tower (by exact_mod_cast h.le)
  omega

/-- `exists_bad_path` for the engine's `logStar`: it applies when `2t + 1 < logStar n`. -/
theorem exists_bad_path_logStar [LinearOrder α] {I : Finset α} (hI : I.card = n) {t : ℕ}
    (ht : 2 * t + 1 < logStar n) (F : (ℤ → Option (α × Bool × Bool)) → Fin 3) :
    ∃ ℓ : Fin n → α, LabelledFrom I ℓ ∧
      ∃ u v : Fin n, (u : ℕ) + 1 = v ∧ F (view t ℓ u) = F (view t ℓ v) := by
  by_contra hcon
  push Not at hcon
  have h := lt_tower_of_proper hI t F fun ℓ hℓ u v huv => hcon ℓ hℓ u v huv
  have h' := logStar_le_of_lt_tower _ _ h
  omega

/-- A deterministic colouring algorithm for the paths on `n` nodes labelled from `I`, given by the
colour and the running time of every node of every such path. The colour of a node is determined
by its view of radius its running time. Nodes may stop at different times. -/
structure PathAlgorithm (I : Finset α) (n : ℕ) (C : Type*) where
  /-- The colour that node `v` of the path `ℓ` adopts. -/
  colour : (Fin n → α) → Fin n → C
  /-- The number of rounds after which node `v` of the path `ℓ` has its colour. -/
  time : (Fin n → α) → Fin n → ℕ
  /-- Nodes that see the same up to the running time adopt the same colour. -/
  colour_eq_of_view : ∀ ℓ ℓ' : Fin n → α, LabelledFrom I ℓ → LabelledFrom I ℓ' → ∀ v v' : Fin n,
    view (time ℓ v) ℓ v = view (time ℓ v) ℓ' v' → colour ℓ v = colour ℓ' v'

/-- The algorithm properly colours every path on `n` nodes labelled injectively from `I`. -/
def PathAlgorithm.Proper {I : Finset α} {C : Type*} (A : PathAlgorithm I n C) : Prop :=
  ∀ ℓ, LabelledFrom I ℓ → ProperOnPath (A.colour ℓ)

/-- **[Miller2025Fast], Proposition 2.2 (p. 7), Linial's lower bound.** For every positive `n`, every
set `I` of `n` labels and every deterministic algorithm that 3-colours every path on `n` nodes with
distinct labels from `I`, there are such a path and a node of it at which the algorithm takes
at least `log*(n) / 2 - 1` rounds. -/
theorem proposition_2_2 [LinearOrder α] (hn : 0 < n) {I : Finset α} (hI : I.card = n)
    (A : PathAlgorithm I n (Fin 3)) (hA : A.Proper) :
    ∃ ℓ : Fin n → α, LabelledFrom I ℓ ∧
      ∃ v : Fin n, (1 / 2 : ℝ) * paperLogStar n - 1 ≤ A.time ℓ v := by
  by_contra hcon
  push Not at hcon
  have hlt : ∀ ℓ, LabelledFrom I ℓ → ∀ v, 2 * A.time ℓ v + 2 < paperLogStar n := by
    intro ℓ hℓ v
    have h := hcon ℓ hℓ v
    have h' : 2 * (A.time ℓ v : ℝ) + 2 < paperLogStar n := by linarith
    exact_mod_cast h'
  obtain ⟨g⟩ : Nonempty (Fin n ≃ I) := ⟨(Fintype.equivFinOfCardEq (by simpa using hI)).symm⟩
  have h0 := hlt (fun v => g v)
    ⟨Subtype.val_injective.comp g.injective, fun v => (g v).2⟩ ⟨0, hn⟩
  obtain ⟨t, ht, hmax⟩ : ∃ t, 2 * t + 2 < paperLogStar n ∧
      ∀ ℓ, LabelledFrom I ℓ → ∀ v, A.time ℓ v ≤ t :=
    ⟨(paperLogStar n - 3) / 2, by omega, fun ℓ hℓ v => by have := hlt ℓ hℓ v; omega⟩
  classical
  let F : (ℤ → Option (α × Bool × Bool)) → Fin 3 := fun V =>
    if h : ∃ q : (Fin n → α) × Fin n, LabelledFrom I q.1 ∧ view t q.1 q.2 = V then
      A.colour h.choose.1 h.choose.2 else 0
  have hFA : ∀ ℓ, LabelledFrom I ℓ → ∀ v, F (view t ℓ v) = A.colour ℓ v := by
    intro ℓ hℓ v
    have h : ∃ q : (Fin n → α) × Fin n, LabelledFrom I q.1 ∧ view t q.1 q.2 = view t ℓ v :=
      ⟨(ℓ, v), hℓ, rfl⟩
    simp only [F, dite_eq_left h]
    exact A.colour_eq_of_view _ _ h.choose_spec.1 hℓ _ _
      (view_eq_of_le (hmax _ h.choose_spec.1 _) h.choose_spec.2)
  obtain ⟨ℓ, hℓ, u, v, huv, h⟩ := exists_bad_path hI ht F
  rw [hFA ℓ hℓ, hFA ℓ hℓ] at h
  exact hA ℓ hℓ u v huv h

/-- The hypotheses of `proposition_2_2` can be met: in `n` rounds a node sees the whole path, and
the parity of its position is a proper colour. -/
theorem exists_proper_algorithm (I : Finset α) (n : ℕ) :
    ∃ A : PathAlgorithm I n (Fin 3), A.Proper ∧ ∀ ℓ v, A.time ℓ v = n := by
  have key : ∀ (ℓ ℓ' : Fin n → α) (v v' : Fin n), view n ℓ v = view n ℓ' v' → (v : ℕ) ≤ v' := by
    intro ℓ ℓ' v v' h
    have hd := congrFun h (-(v : ℤ))
    unfold view nodeInfo at hd
    by_contra hlt
    rw [ite_eq_left (by omega), ite_eq_left (by omega), dite_eq_left (by omega), dite_eq_right (by omega)] at hd
    exact absurd hd (by simp)
  refine ⟨⟨fun _ v => ⟨(v : ℕ) % 2, by omega⟩, fun _ _ => n, ?_⟩, ?_, fun _ _ => rfl⟩
  · intro ℓ ℓ' _ _ v v' h
    have : (v : ℕ) = v' := le_antisymm (key _ _ _ _ h) (key _ _ _ _ h.symm)
    simp only [this]
  · intro ℓ _ u v huv h
    have := congrArg Fin.val h
    simp only at this
    omega

end Paths

end MobilityMatters.Theorems.LinialPathColouring
