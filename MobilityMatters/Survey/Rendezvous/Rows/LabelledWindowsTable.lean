module

public import MobilityMatters.Survey.Rendezvous.Shared.WindowSchedule

@[expose] public section

/-!
# Explorations for a degree bound, and frame tables (hub task #7305)

The two tables of rows of Algorithm Windows, [Pattanayak2026Rendezvous] §5.4 (PDF p.25-31), over the
codes of port-labelled graphs and the lazy Metropolis walk of `LabelledMetropolis.lean`.

| Source | Lean name | Status |
|---|---|---|
| sequences for `n ≤ 2^g` and degrees `≤ 2^j`, of length `O(2^(3g+j) g)` (p.26-27, Lemma 5.9) | `exists_explore` | PROVED |
| closed exploration: the rows, then their moves undone (p.27) | `Xop`, `Xop_closed` | PROVED |
| the schedule with explorations inserted at summable rates (p.27) | `lv`, `frame` | DEFINED: rate `2^(j-g-2)` for level `g` |
| Lemma 5.10 (i): windows of a frame | `frame_window` | PROVED |
| Lemma 5.11: frame tables | `exists_frames` | PROVED |

A slot is two rounds. An instruction of a slot is a transition of the walk, with or without a record
of the node left, or the return to the last recorded node.
-/

namespace MobilityMatters.Survey.Rendezvous.Rows.Windows

open MobilityMatters.Survey.Rendezvous.Rows.Metropolis
open MobilityMatters.Survey.Rendezvous.Shared.WindowSchedule

variable {n : ℕ}

/-! ## Rows that hit a target -/

/-- The sequence of rows `rs`, then rows that stay. -/
def extRow {M T : ℕ} (rs : Fin T → RowM M) (t : ℕ) : Row :=
  if h : t < T then toRow (rs ⟨t, h⟩) else (true, 0, 0)

theorem extRow_hit {M T : ℕ} (hT : 0 < T) (rs : Fin T → RowM M) (c : Code n) (y : ℕ → Fin n)
    (x : Fin n) (h : ¬ Miss (stepM c M) T rs y x) :
    ∃ t ≤ T, run (act c) (extRow rs) x t = y t := by
  obtain ⟨t, ht, he⟩ := hit_of_not_miss (stepM c M) T rs y x
    (fun t => if h : t < T then rs ⟨t, h⟩ else rs ⟨0, hT⟩) (fun t => by simp) h
  refine ⟨t, ht, ?_⟩
  rw [← he]
  have : ∀ t ≤ T, run (act c) (extRow rs) x t =
      run (stepM c M) (fun t => if h : t < T then rs ⟨t, h⟩ else rs ⟨0, hT⟩) x t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      rw [run, run, ih (by omega)]
      unfold extRow
      rw [dite_eq_left (show t < T by omega), dite_eq_left (show t < T by omega)]
      rfl
  exact this t ht

/-! ## Explorations for a degree bound -/

/-- The number of rows of the exploration for at most `2^g` nodes and degrees at most `2^j`. -/
def len (g j : ℕ) : ℕ := 2 ^ (9 + 3 * g + j + Nat.size g)

theorem len_pos (g j : ℕ) : 0 < len g j := Nat.two_pow_pos _

/-- The part of a code that a walk in a graph of degrees at most `D` reads. -/
def norm (D : ℕ) (c : Code n) : (Fin n → Fin n) × (Fin n → Fin D → Fin n) :=
  (c.1, fun v p => if h : p.val < n then c.2 v ⟨p.val, h⟩ else v)

theorem act_congr {D : ℕ} {c c' : Code n} (hc : ∀ v, (c.1 v).val ≤ D)
    (h : norm D c = norm D c') : act c = act c' := by
  obtain ⟨d, f⟩ := c
  obtain ⟨d', f'⟩ := c'
  obtain rfl : d = d' := congrArg Prod.fst h
  have h2 : ∀ v (p : Fin n), p.val < D → f v p = f' v p := by
    intro v p hp
    have h3 := congrFun (congrFun (congrArg Prod.snd h) v) ⟨p.val, hp⟩
    change (if h : p.val < n then f v ⟨p.val, h⟩ else v) =
      (if h : p.val < n then f' v ⟨p.val, h⟩ else v) at h3
    rwa [dite_eq_left p.isLt, dite_eq_left p.isLt] at h3
  have hm : ∀ ρ v, mid (d, f) ρ v = mid (d, f') ρ v := by
    intro ρ v
    unfold mid
    by_cases hh : ρ.1 = false ∧ 0 < (d v).val
    · rw [dite_eq_left hh, dite_eq_left hh]
      exact h2 v _ ((Nat.mod_lt _ hh.2).trans_le (hc v))
    · rw [dite_eq_right hh, dite_eq_right hh]
  funext ρ v
  unfold act
  rw [hm]

/-- The union bound over the graphs of `n` nodes with degrees at most `D`. -/
theorem explore_count {n D Q : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D) (hQ : 8 * (n * D * lg n) ≤ Q) :
    Fintype.card (((Fin n → Fin n) × (Fin n → Fin D → Fin n)) × Fin n × Fin n) *
      2 ^ lg n * 2 ^ (n + 1) ≤ 2 ^ Q := by
  set L := lg n with hL
  have hL1 : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
  have hnL : n ≤ 2 ^ L := (lt_two_pow_lg n).le
  have h1 : n ≤ n * D := Nat.le_mul_of_pos_right _ hD
  have h2 : n * D ≤ n * D * L := Nat.le_mul_of_pos_right _ hL1
  have h3 : L * n ≤ n * D * L := by rw [mul_comm]; exact Nat.mul_le_mul_right _ h1
  have h4 : L ≤ n * D * L := Nat.le_mul_of_pos_left _ (by positivity)
  have e2 : n ^ n ≤ 2 ^ (L * n) := by rw [pow_mul]; exact Nat.pow_le_pow_left hnL n
  have e3 : (n ^ D) ^ n ≤ 2 ^ (n * D * L) := by
    calc (n ^ D) ^ n ≤ ((2 ^ L) ^ D) ^ n :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_left hnL _) _
      _ = 2 ^ (n * D * L) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
  have hcard : Fintype.card (((Fin n → Fin n) × (Fin n → Fin D → Fin n)) × Fin n × Fin n) =
      (n ^ n * (n ^ D) ^ n) * (n * n) := by
    simp [Fintype.card_prod]
  rw [hcard]
  calc _ ≤ (2 ^ (L * n) * 2 ^ (n * D * L)) * (2 ^ L * 2 ^ L) * 2 ^ L * 2 ^ (n + 1) := by
        gcongr
    _ = 2 ^ (L * n + n * D * L + (L + L) + L + (n + 1)) := by
        simp only [pow_add, pow_one]
    _ ≤ 2 ^ Q := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **The explorations**: `len g j` rows with which a walk visits all nodes of every graph of at
most `2^g` nodes and degrees at most `2^j`, from every start. -/
theorem exists_explore (g j : ℕ) : ∃ e : ℕ → Row, ∀ (n : ℕ) (c : Code n)
    (H : SimpleGraph (Fin n)), Good c H → n ≤ 2 ^ g → (∀ v, (c.1 v).val ≤ 2 ^ j) →
      ∀ x y : Fin n, ∃ t ≤ len g j, run (act c) e x t = y := by
  classical
  obtain ⟨T, hTdef⟩ : ∃ T, T = len g j := ⟨_, rfl⟩
  have hT0 : 0 < T := hTdef ▸ len_pos g j
  have : NeZero T.factorial := ⟨(Nat.factorial_pos T).ne'⟩
  let Ω := Fin T → RowM T.factorial
  let P (n : ℕ) (c : Code n) : Prop := (∃ H, Good c H) ∧ ∀ v, (c.1 v).val ≤ 2 ^ j
  let Bad (n : ℕ) : Finset Ω := Finset.univ.filter fun rs => ∃ (c : Code n) (x y : Fin n),
      P n c ∧ n ≤ 2 ^ g ∧ Miss (stepM c T.factorial) T rs (fun _ => y) x
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hbad : ∀ n, ((Bad n).card : ℝ) ≤ Fintype.card Ω * (1 / 2 : ℝ) ^ (n + 1) := by
    intro n
    by_cases hex : 1 ≤ n ∧ n ≤ 2 ^ g
    · obtain ⟨hn, hng⟩ := hex
      set Q := T / (48 * n ^ 2) with hQ
      have hpos : 0 < 48 * n ^ 2 := by positivity
      have hlg : lg n ≤ 2 ^ Nat.size g := by
        have h1 : Nat.log2 n ≤ g := by
          by_contra h
          have h2 : 2 ^ (g + 1) ≤ n := (Nat.le_log2 (by omega)).1 (by omega)
          have h3 : 2 ^ (g + 1) = 2 * 2 ^ g := by ring
          have := Nat.two_pow_pos g
          omega
        have h2 : g < 2 ^ Nat.size g := Nat.lt_size_self g
        unfold lg; omega
      have hT : 384 * (n ^ 3 * 2 ^ j * lg n) ≤ T := by
        calc 384 * (n ^ 3 * 2 ^ j * lg n) ≤ 2 ^ 9 * ((2 ^ g) ^ 3 * 2 ^ j * 2 ^ Nat.size g) := by
              gcongr
              norm_num
          _ = T := by rw [hTdef]; unfold len; rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
                      congr 1; ring
      have h8 : 8 * (n * 2 ^ j * lg n) ≤ Q := by
        rw [hQ, Nat.le_div_iff_mul_le hpos]
        calc 8 * (n * 2 ^ j * lg n) * (48 * n ^ 2) = 384 * (n ^ 3 * 2 ^ j * lg n) := by ring
          _ ≤ T := hT
      have hnT : n ≤ T := by
        refine le_trans ?_ hT
        have h1 : 1 ≤ lg n := Nat.succ_le_succ (Nat.zero_le _)
        have h2 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        calc n = n * 1 * 1 := by ring
          _ ≤ n ^ 3 * 2 ^ j * lg n := by
              gcongr
              exact Nat.le_self_pow (by norm_num) n
          _ ≤ _ := Nat.le_mul_of_pos_left _ (by norm_num)
      let K := ((Fin n → Fin n) × (Fin n → Fin (2 ^ j) → Fin n)) × Fin n × Fin n
      let S (k : K) : Finset Ω := if h : ∃ c, P n c ∧ norm (2 ^ j) c = k.1 then
        Finset.univ.filter fun rs => Miss (stepM h.choose T.factorial) T rs
          (fun _ => k.2.2) k.2.1 else ∅
      have hsub : Bad n ⊆ Finset.univ.biUnion S := by
        intro rs hrs
        obtain ⟨c, x, y, hP, -, hmiss⟩ := (Finset.mem_filter.1 hrs).2
        refine Finset.mem_biUnion.2 ⟨(norm (2 ^ j) c, x, y), Finset.mem_univ _, ?_⟩
        have hk : ∃ c', P n c' ∧ norm (2 ^ j) c' = norm (2 ^ j) c := ⟨c, hP, rfl⟩
        show rs ∈ (if h : ∃ c', P n c' ∧ norm (2 ^ j) c' = norm (2 ^ j) c then _ else _)
        rw [dite_eq_left hk]
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        have hac := act_congr hk.choose_spec.1.2 hk.choose_spec.2
        have hst : stepM hk.choose T.factorial = stepM c T.factorial := by
          funext r v
          show act hk.choose (toRow r) v = act c (toRow r) v
          rw [hac]
        rw [hst]; exact hmiss
      have hS : ∀ k, ((S k).card : ℝ) ≤ Fintype.card Ω * 2 ^ lg n / 2 ^ Q := by
        intro k
        rw [le_div_iff₀ (by positivity)]
        by_cases hk : ∃ c, P n c ∧ norm (2 ^ j) c = k.1
        · obtain ⟨H, hg⟩ := hk.choose_spec.1.1
          have := miss_count hn hnT hg (fun _ => k.2.2) k.2.1
          simp only [S, dite_eq_left hk]
          exact this
        · simp only [S, dite_eq_right hk, Finset.card_empty, Nat.cast_zero, zero_mul]
          positivity
      have hcfg : (Fintype.card K : ℝ) * 2 ^ lg n * 2 ^ (n + 1) ≤ 2 ^ Q := by
        exact_mod_cast explore_count hn Nat.one_le_two_pow h8
      calc ((Bad n).card : ℝ) ≤ ((Finset.univ.biUnion S).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ ≤ ∑ k, ((S k).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _k : K, (Fintype.card Ω * 2 ^ lg n / 2 ^ Q : ℝ) := Finset.sum_le_sum fun k _ => hS k
        _ = Fintype.card Ω * ((Fintype.card K : ℝ) * 2 ^ lg n / 2 ^ Q) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        _ ≤ Fintype.card Ω * (1 / 2 : ℝ) ^ (n + 1) := by
            refine mul_le_mul_of_nonneg_left ?_ hΩ.le
            rw [div_le_iff₀ (by positivity), one_div, inv_pow, inv_mul_eq_div,
              le_div_iff₀ (by positivity)]
            exact hcfg
    · have : Bad n = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro rs - ⟨c, x, y, -, hng, -⟩
        exact hex ⟨Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by rintro rfl; exact x.elim0)), hng⟩
      rw [this]; simp
  have hgeo : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1) = 1 - (1 / 2) ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have htot : (((Finset.range (2 ^ g + 1)).biUnion Bad).card : ℝ) < Fintype.card Ω := by
    calc (((Finset.range (2 ^ g + 1)).biUnion Bad).card : ℝ)
        ≤ ∑ n ∈ Finset.range (2 ^ g + 1), ((Bad n).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ n ∈ Finset.range (2 ^ g + 1), Fintype.card Ω * (1 / 2 : ℝ) ^ (n + 1) :=
          Finset.sum_le_sum fun n _ => hbad n
      _ = Fintype.card Ω * (1 - (1 / 2) ^ (2 ^ g + 1)) := by rw [← Finset.mul_sum, hgeo]
      _ < Fintype.card Ω := by
          have : (0 : ℝ) < (1 / 2) ^ (2 ^ g + 1) := by positivity
          nlinarith
  obtain ⟨rs, hrs⟩ : ∃ rs, rs ∉ (Finset.range (2 ^ g + 1)).biUnion Bad := by
    by_contra hcon
    push Not at hcon
    rw [Finset.eq_univ_iff_forall.2 hcon, Finset.card_univ] at htot
    exact lt_irrefl _ htot
  refine ⟨extRow rs, fun n c H hgood hng hdeg x y => ?_⟩
  rw [← hTdef]
  refine extRow_hit hT0 rs c (fun _ => y) x fun hmiss => hrs ?_
  exact Finset.mem_biUnion.2 ⟨n, Finset.mem_range.2 (by omega), Finset.mem_filter.2
    ⟨Finset.mem_univ _, c, x, y, ⟨⟨H, hgood⟩, hdeg⟩, hng, hmiss⟩⟩

/-! ## The instructions of a slot -/

/-- The instruction of a slot: `some (b, ρ)` is a transition with the row `ρ`, which records the
node it leaves if `b` and forgets the records if not `b`; `none` returns to the last recorded node. -/
abbrev Op : Type := Option (Bool × Row)

/-- Stay for a slot. -/
def wait : Op := some (false, true, 0, 0)

/-- The node and the recorded nodes after a slot. -/
def astep (c : Code n) : Op → Fin n × List (Fin n) → Fin n × List (Fin n)
  | none, (v, []) => (v, [])
  | none, (_, u :: l) => (u, l)
  | some (b, ρ), (v, l) => (act c ρ v, if b then v :: l else [])

/-- The node after the first round of a slot. -/
def amid (c : Code n) : Op → Fin n × List (Fin n) → Fin n
  | none, x => (astep c none x).1
  | some (_, ρ), x => mid c ρ x.1

/-- The node after `r` rounds of the schedule `Z`. -/
def rpos (c : Code n) (Z : ℕ → Op) (x : Fin n × List (Fin n)) (r : ℕ) : Fin n :=
  if r % 2 = 0 then (run (astep c) Z x (r / 2)).1
  else amid c (Z (r / 2)) (run (astep c) Z x (r / 2))

theorem act_stay (c : Code n) (v : Fin n) : act c (true, 0, 0) v = v := by
  unfold act mid
  rw [dite_eq_right (by simp)]
  split_ifs <;> rfl

theorem mid_stay (c : Code n) (v : Fin n) : mid c (true, 0, 0) v = v := by
  unfold mid
  exact dite_eq_right (by simp)

theorem astep_wait (c : Code n) (x : Fin n × List (Fin n)) : (astep c wait x).1 = x.1 :=
  act_stay c x.1

/-- Transitions without a record are the walk of their rows. -/
theorem run_main (c : Code n) {Z : ℕ → Op} {σ : ℕ → Row} (v : Fin n) (t : ℕ)
    (h : ∀ j < t, Z j = some (false, σ j)) :
    run (astep c) Z (v, []) t = (run (act c) σ v t, []) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run, ih fun j hj => h j (by omega), h t (by omega)]; rfl

/-- **A closed exploration** (p.27): the `T` rows `e` with records, then `T` returns. -/
def Xop (e : ℕ → Row) (T r : ℕ) : Op := if r < T then some (true, e r) else none

/-- The nodes recorded by `t` transitions, the last one first. -/
def hist (c : Code n) (e : ℕ → Row) (v : Fin n) : ℕ → List (Fin n)
  | 0 => []
  | t + 1 => run (act c) e v t :: hist c e v t

theorem Xop_fwd (c : Code n) (e : ℕ → Row) (T : ℕ) (v : Fin n) (l : List (Fin n)) (t : ℕ)
    (ht : t ≤ T) :
    run (astep c) (Xop e T) (v, l) t = (run (act c) e v t, hist c e v t ++ l) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run, ih (by omega), show Xop e T t = some (true, e t) from ite_eq_left (by omega)]
    rfl

theorem Xop_back (c : Code n) (e : ℕ → Row) (T : ℕ) (v : Fin n) (l : List (Fin n)) (k : ℕ)
    (hk : k ≤ T) :
    run (astep c) (Xop e T) (v, l) (T + k) =
      (run (act c) e v (T - k), hist c e v (T - k) ++ l) := by
  induction k with
  | zero => exact Xop_fwd c e T v l T le_rfl
  | succ k ih =>
    rw [← Nat.add_assoc, run, ih (by omega),
      show Xop e T (T + k) = none from ite_eq_right (by omega),
      show T - k = (T - (k + 1)) + 1 by omega]
    rfl

/-- A closed exploration ends at its start, with the records it found (Lemma 5.9 (i)). -/
theorem Xop_closed (c : Code n) (e : ℕ → Row) (T : ℕ) (x : Fin n × List (Fin n)) :
    run (astep c) (Xop e T) x (2 * T) = x := by
  obtain ⟨v, l⟩ := x
  rw [two_mul, Xop_back c e T v l T le_rfl, Nat.sub_self]
  rfl

/-! ## The levels -/

/-- The length of the blocks that contain an exploration of level `g`, in slots. -/
def be (g : ℕ) : ℕ := 2 ^ (12 + 4 * g + Nat.size g)

theorem be_pos (g : ℕ) : 0 < be g := Nat.two_pow_pos _

theorem size_succ_le (g : ℕ) : Nat.size g ≤ Nat.size (g + 1) ∧
    Nat.size (g + 1) ≤ Nat.size g + 1 := by
  refine ⟨Nat.size_le_size (Nat.le_succ g), Nat.size_le.2 ?_⟩
  have := Nat.lt_size_self g
  rw [pow_succ]; omega

theorem be_succ (g : ℕ) : 16 * be g ≤ be (g + 1) ∧ be (g + 1) ≤ 32 * be g := by
  obtain ⟨h1, h2⟩ := size_succ_le g
  unfold be
  constructor
  · rw [show 16 = 2 ^ 4 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · rw [show 32 = 2 ^ 5 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem be_mono {g h : ℕ} (hgh : g ≤ h) : be g ≤ be h :=
  Nat.pow_le_pow_right (by norm_num) (by have := Nat.size_le_size hgh; omega)

/-- The levels for the degree bound `2^j`: level `g ≥ j` has the exploration for `2^g` nodes, in a
fraction `2^(j - g - 2)` of the slots; the levels below `j` have none. -/
def lv (e : ℕ → ℕ → ℕ → Row) (j : ℕ) : Levels Op where
  b0 := 2 ^ 8
  sc g := 2 ^ (4 + Nat.size g - Nat.size (g - 1))
  ex g := if j ≤ g then 2 * len g j else 0
  X g := Xop (e g j) (len g j)

variable (e : ℕ → ℕ → ℕ → Row) (j : ℕ)

theorem lv_bl (g : ℕ) : (lv e j).bl (g + 1) = be g := by
  induction g with
  | zero => show 2 ^ (4 + Nat.size 0 - Nat.size 0) * 2 ^ 8 = 2 ^ (12 + 4 * 0 + Nat.size 0)
            simp
  | succ g ih =>
    show 2 ^ (4 + Nat.size (g + 1) - Nat.size g) * (lv e j).bl (g + 1) = _
    rw [ih]
    unfold be
    rw [← pow_add]
    congr 1
    have := (size_succ_le g).1
    omega

theorem lv_ex (k : ℕ) : 2 ^ (k + 2) * (lv e j).ex (j + k) = be (j + k) := by
  show 2 ^ (k + 2) * (if j ≤ j + k then 2 * len (j + k) j else 0) = _
  rw [ite_eq_left (by omega)]
  unfold len be
  rw [← pow_succ', ← pow_add]
  congr 1
  omega

theorem lv_low (g : ℕ) (hg : g ≤ j) : (lv e j).cp g = (lv e j).bl g := by
  induction g with
  | zero => rfl
  | succ g ih =>
    show (lv e j).sc g * (lv e j).cp g - (if j ≤ g then 2 * len g j else 0) =
      (lv e j).sc g * (lv e j).bl g
    rw [ite_eq_right (by omega), ih (by omega), Nat.sub_zero]

theorem lv_high (k : ℕ) :
    (2 ^ k + 1) * (lv e j).bl (j + k) ≤ 2 ^ (k + 1) * (lv e j).cp (j + k) := by
  induction k with
  | zero =>
    show (2 ^ 0 + 1) * (lv e j).bl j ≤ 2 ^ (0 + 1) * (lv e j).cp j
    rw [lv_low e j j le_rfl]; norm_num
  | succ k ih =>
    have h1 := lv_ex e j k
    rw [← lv_bl e j] at h1
    have hb : (lv e j).bl (j + k + 1) = (lv e j).sc (j + k) * (lv e j).bl (j + k) := rfl
    show (2 ^ (k + 1) + 1) * (lv e j).bl (j + k + 1) ≤
      2 ^ (k + 2) * ((lv e j).sc (j + k) * (lv e j).cp (j + k) - (lv e j).ex (j + k))
    rw [Nat.mul_sub, h1]
    have h2 : 2 * ((2 ^ k + 1) * (lv e j).bl (j + k + 1)) ≤
        2 ^ (k + 2) * ((lv e j).sc (j + k) * (lv e j).cp (j + k)) := by
      rw [hb]
      calc _ = 2 * (lv e j).sc (j + k) * ((2 ^ k + 1) * (lv e j).bl (j + k)) := by ring
        _ ≤ 2 * (lv e j).sc (j + k) * (2 ^ (k + 1) * (lv e j).cp (j + k)) :=
            Nat.mul_le_mul_left _ ih
        _ = _ := by ring
    have h3 : 2 * ((2 ^ k + 1) * (lv e j).bl (j + k + 1)) =
        (2 ^ (k + 1) + 1) * (lv e j).bl (j + k + 1) + (lv e j).bl (j + k + 1) := by ring
    omega

/-- At least half of the slots remain free. -/
theorem lv_cp (g : ℕ) : (lv e j).bl g ≤ 2 * (lv e j).cp g := by
  rcases Nat.le_total g j with h | h
  · rw [lv_low e j g h]; omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 := lv_high e j k
    have h2 : 2 ^ k * (lv e j).bl (j + k) ≤ 2 ^ k * (2 * (lv e j).cp (j + k)) := by
      calc _ ≤ (2 ^ k + 1) * (lv e j).bl (j + k) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := h1
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left h2 (Nat.two_pow_pos k)

theorem lv_ex_lt (g : ℕ) : (lv e j).ex g < (lv e j).sc g * (lv e j).cp g := by
  have hb : (lv e j).bl (g + 1) = (lv e j).sc g * (lv e j).bl g := rfl
  have h1 := be_pos g
  rw [← lv_bl e j, hb] at h1
  have h2 := Nat.mul_le_mul_left ((lv e j).sc g) (lv_cp e j g)
  have h3 : (lv e j).sc g * (2 * (lv e j).cp g) = 2 * ((lv e j).sc g * (lv e j).cp g) := by ring
  rcases Nat.lt_or_ge g j with h | h
  · have : (lv e j).ex g = 0 := ite_eq_right (by omega)
    omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have h4 := lv_ex e j k
    rw [← lv_bl e j, hb] at h4
    have h5 : 4 * (lv e j).ex (j + k) ≤ 2 ^ (k + 2) * (lv e j).ex (j + k) := by
      refine Nat.mul_le_mul_right _ ?_
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

theorem lv_closed (c : Code n) (g : ℕ) (x : Fin n × List (Fin n)) :
    run (astep c) ((lv e j).X g) x ((lv e j).ex g) = x := by
  show run (astep c) (Xop (e g j) (len g j)) x (if j ≤ g then 2 * len g j else 0) = x
  split_ifs
  · exact Xop_closed c _ _ x
  · rfl

/-! ## The frames -/

/-- What an agent executes in the free slots of stage `i`: the closed exploration for `2^i` nodes
and any degree, the `be i` rows `σ` twice, then nothing. -/
def content (i : ℕ) (σ : ℕ → Row) (u : ℕ) : Op :=
  if u < 2 * len i i then Xop (e i i) (len i i) u
  else some (false,
    if u < 2 * len i i + be i then σ (u - 2 * len i i)
    else if u < 2 * len i i + be i + be i then σ (u - (2 * len i i + be i))
    else (true, 0, 0))

/-- The schedule of the active period of stage `i` for the degree bound `2^j`. -/
def frame (i : ℕ) (σ : ℕ → Row) : ℕ → Op := (lv e j).fill (i + 1) (content e i σ)

/-- The slot of the frame that executes the free slot `u`. -/
def ft (i u : ℕ) : ℕ := (lv e j).tm (i + 1) u

theorem four_len (i : ℕ) : 4 * (2 * len i i) = be i := by
  have := lv_ex (fun _ _ => (fun _ => (true, 0, 0))) i 0
  have h : (lv (fun _ _ => (fun _ => (true, 0, 0))) i).ex (i + 0) = 2 * len i i :=
    ite_eq_left le_rfl
  rw [h] at this
  simpa using this

theorem ft_le (i u : ℕ) : ft e j i u ≤ 2 * u + be i := by
  have h1 := (Levels.tm_block (L := lv e j) (Nat.two_pow_pos 8) (lv_ex_lt e j) (i + 1) u).2
  have h2 := lv_cp e j (i + 1)
  have h3 := Nat.div_mul_le_self u ((lv e j).cp (i + 1))
  have h4 := Nat.mul_le_mul_left (u / (lv e j).cp (i + 1)) h2
  have h5 : u / (lv e j).cp (i + 1) * (2 * (lv e j).cp (i + 1)) =
      2 * (u / (lv e j).cp (i + 1) * (lv e j).cp (i + 1)) := by ring
  rw [Nat.add_one_mul, lv_bl] at h1
  rw [lv_bl] at h4
  unfold ft
  omega

theorem le_ft (i u : ℕ) : u ≤ ft e j i u := Levels.le_tm (i + 1) u

theorem frame_run (c : Code n) (i : ℕ) (σ : ℕ → Row) (x : Fin n × List (Fin n)) (u : ℕ) :
    run (astep c) (frame e j i σ) x (ft e j i u) = run (astep c) (content e i σ) x u :=
  Levels.run_tm (lv_ex_lt e j) (lv_closed e j c) (i + 1) _ x u

theorem content_explore (c : Code n) (i : ℕ) (σ : ℕ → Row) (v : Fin n) (l : List (Fin n)) (t : ℕ)
    (ht : t ≤ len i i) :
    (run (astep c) (content e i σ) (v, l) t).1 = run (act c) (e i i) v t := by
  rw [run_congr (astep c) (σ := content e i σ) (σ' := Xop (e i i) (len i i)) (v, l) t
    fun j hj => ite_eq_left (by omega), Xop_fwd c _ _ v l t ht]

theorem content_first (c : Code n) (i : ℕ) (σ : ℕ → Row) (v : Fin n) (t : ℕ)
    (ht : t ≤ be i) :
    run (astep c) (content e i σ) (v, []) (2 * len i i + t) = (run (act c) σ v t, []) := by
  rw [run_add, run_congr (astep c) (σ := content e i σ) (σ' := Xop (e i i) (len i i)) (v, []) _
    fun j hj => ite_eq_left hj, Xop_closed]
  refine run_main c v t fun j hj => ?_
  unfold content
  rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem content_second (c : Code n) (i : ℕ) (σ : ℕ → Row) (v : Fin n) (t : ℕ)
    (ht : t ≤ be i) :
    run (astep c) (content e i σ) (v, []) (2 * len i i + be i + t) =
      (run (act c) σ (run (act c) σ v (be i)) t, []) := by
  rw [run_add, content_first e c i σ v _ le_rfl]
  refine run_main c _ t fun j hj => ?_
  unfold content
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left]

/-- The property of the exploration sequences. -/
def Explores (e : ℕ → ℕ → ℕ → Row) : Prop :=
  ∀ (g j n : ℕ) (c : Code n) (H : SimpleGraph (Fin n)), Good c H → n ≤ 2 ^ g →
    (∀ v, (c.1 v).val ≤ 2 ^ j) → ∀ x y : Fin n, ∃ t ≤ len g j, run (act c) (e g j) x t = y

theorem exists_explores : ∃ e, Explores e := by
  choose e he using exists_explore
  exact ⟨e, he⟩

variable {e j}

/-- **Every aligned block of `be g` slots of a frame visits all nodes** of a graph of at most `2^g`
nodes and degrees at most `2^j` ([Pattanayak2026Rendezvous] Lemma 5.10 (i)). -/
theorem frame_window (he : Explores e) {c : Code n} {H : SimpleGraph (Fin n)} (hg : Good c H)
    {g i : ℕ} (hjg : j ≤ g) (hgi : g ≤ i) (hn : n ≤ 2 ^ g) (hdeg : ∀ v, (c.1 v).val ≤ 2 ^ j)
    (σ : ℕ → Row) (x : Fin n × List (Fin n)) (b : ℕ) (y : Fin n) :
    ∃ t, b * be g ≤ t ∧ t < (b + 1) * be g ∧ (run (astep c) (frame e j i σ) x t).1 = y := by
  obtain ⟨⟨v, l⟩, hw⟩ := Levels.window (L := lv e j) (step := astep c) (Nat.two_pow_pos 8)
    (lv_ex_lt e j) (lv_closed e j c) (show g < i + 1 by omega) (content e i σ) x b
  obtain ⟨k, hk, hy⟩ := he g j n c H hg hn hdeg v y
  have hex : (lv e j).ex g = 2 * len g j := ite_eq_left hjg
  have := len_pos g j
  obtain ⟨t, h1, h2, h3⟩ := hw k (by rw [hex]; omega)
  rw [lv_bl] at h1 h2
  refine ⟨t, h1, h2, ?_⟩
  show (run (astep c) ((lv e j).fill (i + 1) (content e i σ)) x t).1 = y
  rw [h3]
  show (run (astep c) (Xop (e g j) (len g j)) (v, l) k).1 = y
  rw [Xop_fwd c _ _ v l k hk]
  exact hy

/-- **The frame tables** ([Pattanayak2026Rendezvous] Lemma 5.11, PDF p.28-29): rows `ρ l i j` for
every label `l`, stage `i` and degree bound `2^j`. Against every smaller label `m` that is short
enough for the stage, whatever the graph, the starts and the delay `τ ≤ be i`, the walk of `l` meets
the agent of `m`: in the first pass if `m` started earlier (`o = true`), in the second pass if `m`
started later. -/
theorem exists_frames (e : ℕ → ℕ → ℕ → Row) : ∃ ρ : ℕ → ℕ → ℕ → ℕ → Row, ∀ l m, m < l →
    ∀ (i j n : ℕ) (c : Code n) (H : SimpleGraph (Fin n)), Good c H → Elig n m (be i) →
      ∀ (a s : Fin n) (τ : ℕ), τ ≤ be i → ∀ o : Bool, ∃ t ≤ be i,
        run (act c) (ρ l i j) a t = rpos c (frame e j i (ρ m i j)) (s, [])
          (if o then 2 * ft e j i (2 * len i i + t) + τ
            else 2 * ft e j i (2 * len i i + be i + t) - τ) := by
  refine exists_tableOf (B := fun (σ σ' : ℕ → ℕ → ℕ → Row) (m : ℕ) =>
    ∀ (i j n : ℕ) (c : Code n) (H : SimpleGraph (Fin n)), Good c H → Elig n m (be i) →
      ∀ (a s : Fin n) (τ : ℕ), τ ≤ be i → ∀ o : Bool, ∃ t ≤ be i,
        run (act c) (σ i j) a t = rpos c (frame e j i (σ' i j)) (s, [])
          (if o then 2 * ft e j i (2 * len i i + t) + τ
            else 2 * ft e j i (2 * len i i + be i + t) - τ)) fun P => ?_
  choose rs hrs using fun i j : ℕ => exists_rows (be i) (fun n c m s τ o t =>
    rpos c (frame e j i (P m i j)) (s, [])
      (if o then 2 * ft e j i (2 * len i i + t) + τ
        else 2 * ft e j i (2 * len i i + be i + t) - τ))
  exact ⟨fun i j => extRow (rs i j), fun m i j n c H hg hel a s τ hτ o =>
    extRow_hit (be_pos i) (rs i j) c _ a (hrs i j n c H m s τ o a hg hel hτ)⟩

end MobilityMatters.Survey.Rendezvous.Rows.Windows
