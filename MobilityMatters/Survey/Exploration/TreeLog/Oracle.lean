module

public import MobilityMatters.Survey.Exploration.TreeLog.Shift

@[expose] public section

/-!
# The oracle: guessing the pairing from observations

The agent can read `ans k b m`: the observation (degree, port) of the dart reached by walking `k`
steps of the tour from the start, turning back (`b ≠ 0`: the dart of the same node by the port
entered by), and walking `m` more steps.  The **candidates** for the partner of step `k` are the
steps `j ∈ [1, q]` whose walk agrees with the walk from the reverse dart of step `k` for `q` steps
(`agr`).  The oracle `muO` takes the unique candidate, or, when there are two, the one on the same
side as `k` of the chord `(τ, τ')`, `τ` the first step that is its own candidate.

**Exactness** (`muO_eq`): on a tree, at `q = L` (the tour length), `muO = μT` on `[1, L]`.  The
candidates of `k` are `μT k` and, when the tour has the observation period `L/2`, `μT k ± L/2`
(`cand_iff`, by `per_cases`); the chord `(τ, μT τ)` separates them (`side_pres`).
-/

namespace MobilityMatters.Survey.Exploration.TreeLog

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Exploration.ChooseNextTree
open MobilityMatters.Survey.Exploration.TreePolylog

/-! ## The oracle on answers -/

/-- Answers of queries: `ans k b m`. -/
abbrev Ans : Type := ℕ → ℕ → ℕ → ℕ × ℕ

/-- Agreement of the walk back from step `k` with the walk from step `j`, for `t` steps. -/
def agrUp (ans : Ans) (k j : ℕ) : ℕ → Bool
  | 0 => true
  | t + 1 => agrUp ans k j t && decide (ans k 1 t = ans (j + t - 1) 0 0)

/-- Unfolding `agrUp`: agreement for `t` steps means that, for every `u < t`, the answer `ans k 1 u` (walking back from step `k`) equals the answer `ans (j + u - 1) 0 0` (starting at step `j`). -/
theorem agrUp_iff (ans : Ans) (k j : ℕ) : ∀ t, agrUp ans k j t = true ↔
    ∀ u < t, ans k 1 u = ans (j + u - 1) 0 0 := by
  intro t
  induction t with
  | zero => simp [agrUp]
  | succ t ih =>
    simp only [agrUp, Bool.and_eq_true, ih, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩ u hu
      rcases Nat.lt_succ_iff_lt_or_eq.1 hu with h | rfl
      · exact h1 u h
      · exact h2
    · intro h; exact ⟨fun u hu => h u (by omega), h t (by omega)⟩

/-- `j` is a candidate for the partner of `k`. -/
def agr (ans : Ans) (q k j : ℕ) : Bool := agrUp ans k j q

/-- Count, first and second of the indices `≤ i` satisfying `P`. -/
def scan (P : ℕ → Bool) : ℕ → ℕ × ℕ × ℕ
  | 0 => (0, 0, 0)
  | i + 1 =>
    if P (i + 1) then
      ((scan P i).1 + 1, if (scan P i).1 = 0 then i + 1 else (scan P i).2.1,
        if (scan P i).1 = 1 then i + 1 else (scan P i).2.2)
    else scan P i

/-- The first index `≤ i` satisfying `P` (`0` if none). -/
def firstOf (P : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if firstOf P i = 0 ∧ P (i + 1) = true then i + 1 else firstOf P i

/-- `x` is strictly inside the chord `(a, b)`. -/
def side (a b x : ℕ) : Bool := decide (min a b < x ∧ x < max a b)

/-- The first step that is its own candidate. -/
def tauO (ans : Ans) (q : ℕ) : ℕ := firstOf (fun i => agr ans q i i) q

/-- Its other candidate. -/
def tau'O (ans : Ans) (q : ℕ) : ℕ :=
  firstOf (fun j => agr ans q (tauO ans q) j && decide (j ≠ tauO ans q)) q

/-- The choice among the candidates. -/
def muSel (k τ τ' : ℕ) (r : ℕ × ℕ × ℕ) : ℕ :=
  if r.1 = 1 then r.2.1
  else if r.1 = 2 then
    (if k = τ then τ' else if k = τ' then τ
     else if side τ τ' r.2.1 = side τ τ' k then r.2.1 else r.2.2)
  else 0

/-- **The oracle.** -/
def muO (ans : Ans) (q k : ℕ) : ℕ :=
  muSel k (tauO ans q) (tau'O ans q) (scan (fun j => agr ans q k j) q)

/-! ## Scans -/

theorem scan_zero (P : ℕ → Bool) : ∀ i, (∀ j, 1 ≤ j → j ≤ i → P j = false) → scan P i = (0, 0, 0) := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro h
    simp only [scan, h (i + 1) (by omega) le_rfl, ih (fun j h1 h2 => h j h1 (by omega))]
    rfl

/-- If `x` is the only index in `[1, i]` satisfying `P`, and `x ≤ i`, then `scan P i` reports the count `1`, first index `x`, and no second index `0`. -/
theorem scan_one (P : ℕ → Bool) (x : ℕ) (hx : 1 ≤ x) : ∀ i, x ≤ i →
    (∀ j, 1 ≤ j → j ≤ i → (P j = true ↔ j = x)) → scan P i = (1, x, 0) := by
  intro i
  induction i with
  | zero => intro h; omega
  | succ i ih =>
    intro hxi h
    rcases Nat.lt_or_ge x (i + 1) with hlt | hge
    · have hP : P (i + 1) = false := by
        cases hp : P (i + 1)
        · rfl
        · have := (h (i + 1) (by omega) le_rfl).1 hp; omega
      simp only [scan, hP, ih (by omega) (fun j h1 h2 => h j h1 (by omega))]
      rfl
    · have hxe : x = i + 1 := by omega
      subst hxe
      have hP : P (i + 1) = true := (h (i + 1) (by omega) le_rfl).2 rfl
      have h0 := scan_zero P i (fun j h1 h2 => by
        cases hp : P j
        · rfl
        · have := (h j h1 (by omega)).1 hp; omega)
      simp only [scan, hP, h0, ite_true]
      simp

/-- If `x < y` are the only indices in `[1, i]` satisfying `P`, and `y ≤ i`, then `scan P i` reports the count `2` and the first two indices in order, `x` and `y`. -/
theorem scan_two (P : ℕ → Bool) (x y : ℕ) (hx : 1 ≤ x) (hxy : x < y) : ∀ i, y ≤ i →
    (∀ j, 1 ≤ j → j ≤ i → (P j = true ↔ j = x ∨ j = y)) → scan P i = (2, x, y) := by
  intro i
  induction i with
  | zero => intro h; omega
  | succ i ih =>
    intro hyi h
    rcases Nat.lt_or_ge y (i + 1) with hlt | hge
    · have hP : P (i + 1) = false := by
        cases hp : P (i + 1)
        · rfl
        · have := (h (i + 1) (by omega) le_rfl).1 hp; omega
      simp only [scan, hP, ih (by omega) (fun j h1 h2 => h j h1 (by omega))]
      rfl
    · have hye : y = i + 1 := by omega
      subst hye
      have hP : P (i + 1) = true := (h (i + 1) (by omega) le_rfl).2 (Or.inr rfl)
      have h1 := scan_one P x hx i (by omega) (fun j h1 h2 => by
        rw [h j h1 (by omega)]; omega)
      simp only [scan, hP, h1, ite_true]
      rfl

/-- If no index in `[1, i]` satisfies `P`, then `firstOf P i` returns the default `0`. -/
theorem firstOf_zero (P : ℕ → Bool) : ∀ i, (∀ j, 1 ≤ j → j ≤ i → P j = false) → firstOf P i = 0 := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro h
    simp only [firstOf, h (i + 1) (by omega) le_rfl, ih (fun j h1 h2 => h j h1 (by omega))]
    simp

/-- If `P x` holds and no index `j` with `1 ≤ j < x` satisfies `P`, then `firstOf P i = x` for every `i ≥ x`: the first satisfying index is `x`. -/
theorem firstOf_eq (P : ℕ → Bool) (x : ℕ) (hx : 1 ≤ x) (hPx : P x = true)
    (hmin : ∀ j, 1 ≤ j → j < x → P j = false) : ∀ i, x ≤ i → firstOf P i = x := by
  intro i
  induction i with
  | zero => intro h; omega
  | succ i ih =>
    intro hxi
    rcases Nat.lt_or_ge x (i + 1) with hlt | hge
    · have := ih (by omega)
      simp only [firstOf, this]
      rw [if_neg (by omega)]
    · have hxe : x = i + 1 := by omega
      subst hxe
      have h0 := firstOf_zero P i (fun j h1 h2 => hmin j h1 (by omega))
      simp only [firstOf, h0, hPx, and_self, ite_true]

/-! ## Answers on a port graph -/

section graph

variable {V : Type*} {D : ℕ} {G : PortGraph V D}

/-- The dart of the same node by the port before. -/
def adjD (d : Dart G) : Dart G :=
  ⟨(d.1.1, ⟨(d.1.2.val + G.degree d.1.1 - 1) % G.degree d.1.1,
     lt_of_lt_of_le (Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) d.2)) (G.degree_le _)⟩),
   Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) d.2)⟩

/-- **The answers of the queries** from the dart `δ`. -/
def ansG (G : PortGraph V D) (δ : Dart G) : Ans := fun k b m =>
  obs ((next G)^[m] (if b = 0 then wk G δ k else adjD (wk G δ k)))

/-- The dart `adjD (wk G δ k)` — the dart of the same node as the `k`-th dart on the walk from `δ`, entered by the port before it — is the reverse dart `revD (wk G δ (k - 1))` of the previous dart on the walk, for `1 ≤ k`. -/
theorem adjD_wk (δ : Dart G) (k : ℕ) (hk : 1 ≤ k) : adjD (wk G δ k) = revD (wk G δ (k - 1)) := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  apply Subtype.ext
  show (nd G δ (i + 1), _) = (G.nbr (nd G δ i) (pd G δ i), G.rev (nd G δ i) (pd G δ i))
  refine Prod.ext (nd_succ δ i) (Fin.ext ?_)
  show ((pd G δ (i + 1)).val + G.degree (nd G δ (i + 1)) - 1) % G.degree (nd G δ (i + 1)) =
    (ar G δ (i + 1)).val
  rw [ar_val_eq]

/-- The answer `ansG G δ i 0 0` is the observation `obs` of the `i`-th dart `wk G δ i` on the walk from `δ` (no turn back, no further steps). -/
theorem ansG_zero (δ : Dart G) (i : ℕ) : ansG G δ i 0 0 = obs (wk G δ i) := rfl

/-- Turning back (`b = 1`) from step `k` reaches the reverse dart of step `k - 1`, so `ansG G δ k 1 t` is the observation of the dart reached after `t` further `next` steps from `revD (wk G δ (k - 1))`, for `1 ≤ k`. -/
theorem ansG_one (δ : Dart G) (k : ℕ) (hk : 1 ≤ k) (t : ℕ) :
    ansG G δ k 1 t = obs ((next G)^[t] (revD (wk G δ (k - 1)))) := by
  show obs ((next G)^[t] (if (1 : ℕ) = 0 then wk G δ k else adjD (wk G δ k))) = _
  rw [if_neg (by omega), adjD_wk δ k hk]

end graph

/-! ## Exactness on a tree -/

section exact

variable {V : Type*} {D : ℕ} {G : PortGraph V D}
variable [Fintype V] [DecidableEq V] (s : V) (h0 : 0 < G.degree s)
variable {H : SimpleGraph V} (ht : H.IsTree)
  (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)

/-- Observation at a time. -/
def Ob (i : ℕ) : ℕ × ℕ := obs (wk G (dart0 s h0) i)

/-- The observation `Ob s h0 i` at time `i` repeats one tour length later: `Ob s h0 (i + tourLen s h0) = Ob s h0 i`. -/
theorem Ob_add (i : ℕ) : Ob s h0 (i + tourLen s h0) = Ob s h0 i := by
  unfold Ob; rw [wk_periodic]

/-- The observation `Ob s h0 i` depends only on `i` modulo the tour length: `Ob s h0 (i % tourLen s h0) = Ob s h0 i`. -/
theorem Ob_mod (i : ℕ) : Ob s h0 (i % tourLen s h0) = Ob s h0 i := by
  unfold Ob; rw [wk_mod]

/-- The difference of two times, modulo the tour length. -/
def hd (L a b : ℕ) : ℕ := if a ≤ b then b - a else b + L - a

/-- `Per s h0 h` holds exactly when shifting every observation by `h` leaves it unchanged: `∀ i, Ob s h0 i = Ob s h0 (i + h)`. -/
theorem Per_iff_Ob (h : ℕ) : Per s h0 h ↔ ∀ i, Ob s h0 i = Ob s h0 (i + h) := Iff.rfl

/-- **Agreement for a period is an observation period.** -/
theorem agree_iff_per (a b : ℕ) (ha : a < tourLen s h0) (hb : b < tourLen s h0) :
    (∀ u < tourLen s h0, Ob s h0 (a + u) = Ob s h0 (b + u)) ↔
      Per s h0 (hd (tourLen s h0) a b) := by
  set L := tourLen s h0
  rw [Per_iff_Ob]
  unfold hd
  constructor
  · intro hag
    -- reduce to residues
    have hres : ∀ r < L, Ob s h0 r = Ob s h0 (r + (if a ≤ b then b - a else b + L - a)) := by
      intro r hr
      split_ifs with hab
      · rcases Nat.lt_or_ge r a with hra | hra
        · have := hag (r + L - a) (by omega)
          rw [show a + (r + L - a) = r + L by omega, Ob_add] at this
          rw [this, show b + (r + L - a) = r + (b - a) + L by omega, Ob_add]
        · have := hag (r - a) (by omega)
          rw [show a + (r - a) = r by omega] at this
          rw [this, show b + (r - a) = r + (b - a) by omega]
      · rcases Nat.lt_or_ge r a with hra | hra
        · have := hag (r + L - a) (by omega)
          rw [show a + (r + L - a) = r + L by omega, Ob_add] at this
          rw [this, show b + (r + L - a) = r + (b + L - a) by omega]
        · have := hag (r - a) (by omega)
          rw [show a + (r - a) = r by omega] at this
          rw [this, show r + (b + L - a) = b + (r - a) + L by omega, Ob_add]
    intro i
    have hL := tourLen_pos s h0
    have e2 : ∀ h, Ob s h0 (i + h) = Ob s h0 (i % L + h) := by
      intro h
      rw [← Ob_mod s h0 (i + h), ← Ob_mod s h0 (i % L + h), Nat.mod_add_mod]
    rw [e2, ← Ob_mod s h0 i]
    exact hres _ (Nat.mod_lt _ hL)
  · intro hP u hu
    rw [hP (a + u)]
    split_ifs with hab
    · rw [show a + u + (b - a) = b + u by omega]
    · rw [show a + u + (b + L - a) = b + u + L by omega, Ob_add]

/-- The symmetric case: the tour has the observation period `L / 2`. -/
def Sym : Prop := 0 < tourLen s h0 / 2 ∧ 2 * (tourLen s h0 / 2) = tourLen s h0 ∧
  Per s h0 (tourLen s h0 / 2)

/-- The other candidate. -/
def oth (L x : ℕ) : ℕ := if x + L / 2 ≤ L then x + L / 2 else x - L / 2

include ht compat in
/-- **The candidates of a step.** -/
theorem cand_iff (k j : ℕ) (hk : 1 ≤ k) (hkL : k ≤ tourLen s h0) (hj : 1 ≤ j)
    (hjL : j ≤ tourLen s h0) :
    agr (ansG G (dart0 s h0)) (tourLen s h0) k j = true ↔
      j = μT s h0 k ∨ (Sym s h0 ∧ j = oth (tourLen s h0) (μT s h0 k)) := by
  set L := tourLen s h0 with hL
  have hμ := μT_le s h0 ht compat k
  have hag : agr (ansG G (dart0 s h0)) L k j = true ↔
      ∀ u < L, Ob s h0 (μT s h0 k - 1 + u) = Ob s h0 (j - 1 + u) := by
    unfold agr
    rw [agrUp_iff]
    refine forall_congr' (fun u => imp_congr_right (fun _ => ?_))
    rw [ansG_one _ k hk, ← wk_μT s h0 ht compat k, ansG_zero]
    unfold Ob
    rw [show j + u - 1 = j - 1 + u by omega]
    show obs (wk G (wk G (dart0 s h0) (μT s h0 k - 1)) u) = _ ↔ _
    rw [wk_shift, add_comm u]
  rw [hag, agree_iff_per s h0 _ _ (by omega) (by omega)]
  unfold hd oth Sym
  constructor
  · intro hP
    by_cases h0' : (if μT s h0 k - 1 ≤ j - 1 then j - 1 - (μT s h0 k - 1)
        else j - 1 + L - (μT s h0 k - 1)) = 0
    · left
      split_ifs at h0' with hh <;> omega
    · right
      have hlt : (if μT s h0 k - 1 ≤ j - 1 then j - 1 - (μT s h0 k - 1)
          else j - 1 + L - (μT s h0 k - 1)) < L := by split_ifs <;> omega
      obtain ⟨h2, -⟩ := per_cases s h0 ht compat hP (Nat.pos_of_ne_zero h0') hlt
      rw [← hL] at h2
      have hhalf : (if μT s h0 k - 1 ≤ j - 1 then j - 1 - (μT s h0 k - 1)
          else j - 1 + L - (μT s h0 k - 1)) = L / 2 := by omega
      rw [hhalf] at hP
      refine ⟨⟨by omega, by omega, hP⟩, ?_⟩
      split_ifs at hhalf ⊢ <;> omega
  · rintro (rfl | ⟨⟨hpos, h2, hP⟩, rfl⟩)
    · rw [if_pos le_rfl, Nat.sub_self]
      intro i; rfl
    · have : (if μT s h0 k - 1 ≤ oth L (μT s h0 k) - 1 then oth L (μT s h0 k) - 1 - (μT s h0 k - 1)
          else oth L (μT s h0 k) - 1 + L - (μT s h0 k - 1)) = L / 2 := by
        unfold oth; split_ifs <;> omega
      unfold oth at this
      rw [this]; exact hP

/-- **Non-crossing pairings keep sides of a chord.** -/
theorem side_pres {q : ℕ} {μ : ℕ → ℕ} (hp : Pairing q μ) (a k : ℕ) (ha : 1 ≤ a) (haq : a ≤ q)
    (hk : 1 ≤ k) (hkq : k ≤ q) (hka : k ≠ a) (hkb : k ≠ μ a) :
    (min a (μ a) < k ∧ k < max a (μ a)) ↔ (min a (μ a) < μ k ∧ μ k < max a (μ a)) := by
  -- reduce to `a < μ a`
  have key : ∀ a, 1 ≤ a → a ≤ q → a < μ a → ∀ k, 1 ≤ k → k ≤ q → k ≠ a → k ≠ μ a →
      (a < k ∧ k < μ a → a < μ k ∧ μ k < μ a) := by
    intro a ha haq hab k hk hkq hka hkb ⟨h1, h2⟩
    have hr := hp.range k hk hkq
    have hra := hp.range a ha haq
    have hia := hp.invol a ha haq
    have hik := hp.invol k hk hkq
    have hμka : μ k ≠ a := fun h => hkb (by rw [← h, hik])
    have hμkb : μ k ≠ μ a := fun h => hka (by rw [← hik, h, hia])
    refine ⟨?_, ?_⟩
    · by_contra hc
      have : μ k < a := by omega
      exact hp.noncross (μ k) a hr.1 haq this (by rw [hik]; exact h1) (by rw [hik]; exact h2)
    · by_contra hc
      have : μ a < μ k := by omega
      exact hp.noncross a k ha hkq h1 h2 this
  have hr := hp.range a ha haq
  have hia := hp.invol a ha haq
  have hne := hp.ne a ha haq
  have hrk := hp.range k hk hkq
  have hik := hp.invol k hk hkq
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · -- `μ a < a`: use the chord from `μ a`
    have hb := key (μ a) hr.1 hr.2 (by rw [hia]; exact hlt)
    rw [hia] at hb
    rw [min_eq_right hlt.le, max_eq_left hlt.le]
    constructor
    · exact hb k hk hkq hkb hka
    · intro h
      have hμk := hp.range k hk hkq
      have hne1 : μ k ≠ μ a := fun e => hka (by rw [← hik, e, hia])
      have hne2 : μ k ≠ a := fun e => hkb (by rw [← e, hik])
      have := hb (μ k) hμk.1 hμk.2 hne1 hne2 h
      rw [hik] at this; exact this
  · rw [min_eq_left hgt.le, max_eq_right hgt.le]
    constructor
    · exact key a ha haq hgt k hk hkq hka hkb
    · intro h
      have hne1 : μ k ≠ a := fun e => hkb (by rw [← e, hik])
      have hne2 : μ k ≠ μ a := fun e => hka (by rw [← hik, e, hia])
      have := key a ha haq hgt (μ k) hrk.1 hrk.2 hne1 hne2 h
      rw [hik] at this; exact this

/-- With two candidates given in increasing order as `(2, min x o, max x o)`, distinct (`x ≠ o`), and `k` different from both `τ` and `τ'`, `muSel` selects the candidate on the same side of the chord `(τ, τ')` as `k`: it returns `x` when `side τ τ' x = side τ τ' k` and `side τ τ' o ≠ side τ τ' k`. -/
theorem muSel_two (k τ τ' x o : ℕ) (hxo : x ≠ o) (hkτ : k ≠ τ) (hkτ' : k ≠ τ')
    (hx : side τ τ' x = side τ τ' k) (ho : side τ τ' o ≠ side τ τ' k) :
    muSel k τ τ' (2, min x o, max x o) = x := by
  unfold muSel
  simp only [show (2 : ℕ) ≠ 1 by omega, ite_false, ite_true, hkτ, hkτ']
  rcases Nat.lt_or_gt_of_ne hxo with h | h
  · rw [min_eq_left h.le, max_eq_right h.le, if_pos hx]
  · rw [min_eq_right h.le, max_eq_left h.le, if_neg ho]

include ht compat in
/-- **The oracle is exact on a tree**, at the tour length. -/
theorem muO_eq (k : ℕ) (hk : 1 ≤ k) (hkL : k ≤ tourLen s h0) :
    muO (ansG G (dart0 s h0)) (tourLen s h0) k = μT s h0 k := by
  set L := tourLen s h0 with hL
  set A := ansG G (dart0 s h0)
  have hp := μT_pairing s h0 ht compat
  have hμ := μT_le s h0 ht compat k
  by_cases hS : Sym s h0
  · obtain ⟨hpos, h2, hP⟩ := hS
    have hS : Sym s h0 := ⟨hpos, h2, hP⟩
    rw [← hL] at h2 hpos hP
    -- the self-candidates
    have hself : ∀ i, 1 ≤ i → i ≤ L → (agr A L i i = true ↔ i = oth L (μT s h0 i)) := by
      intro i hi hiL
      rw [cand_iff s h0 ht compat i i hi hiL hi hiL]
      have := hp.ne i hi hiL
      constructor
      · rintro (h | ⟨-, h⟩)
        · exact absurd h.symm this
        · exact h
      · intro h; exact Or.inr ⟨hS, h⟩
    have hex : ∃ i, 1 ≤ i ∧ i ≤ L ∧ agr A L i i = true := by
      obtain ⟨-, j0, hj0, hw⟩ := per_cases s h0 ht compat hP (by omega) (by omega)
      set m := if j0 + L / 2 < L then j0 + L / 2 else j0 + L / 2 - L with hm
      have hmL : m < L := by rw [hm]; split_ifs <;> omega
      have hwm : wk G (dart0 s h0) m = revD (wk G (dart0 s h0) j0) := by
        rw [← hw, hm]
        split_ifs with hlt
        · rfl
        · conv_rhs => rw [show j0 + L / 2 = j0 + L / 2 - L + L by omega]
          rw [wk_periodic]
      have hμi : μT s h0 (j0 + 1) = m + 1 := by
        unfold μT
        rw [Nat.add_sub_cancel, ← hwm, idx_eq s h0 ht compat hmL rfl]
      refine ⟨j0 + 1, by omega, by omega, (hself _ (by omega) (by omega)).2 ?_⟩
      rw [hμi]; unfold oth
      rw [hm]; split_ifs <;> omega
    classical
    set τ := Nat.find hex with hτ
    obtain ⟨hτ1, hτL, hτP⟩ := Nat.find_spec hex
    have hτmin : ∀ j, 1 ≤ j → j < τ → agr A L j j = false := by
      intro j hj hjτ
      cases hc : agr A L j j
      · rfl
      · exact absurd ⟨hj, by omega, hc⟩ (Nat.find_min hex hjτ)
    have htau : tauO A L = τ := firstOf_eq (fun i => agr A L i i) τ hτ1 hτP hτmin L hτL
    have hτo : τ = oth L (μT s h0 τ) := (hself τ hτ1 hτL).1 hτP
    have hμτ := μT_le s h0 ht compat τ
    have hμτne := hp.ne τ hτ1 hτL
    -- its partner
    have hQ : ∀ j, 1 ≤ j → j ≤ L →
        ((agr A L τ j && decide (j ≠ τ)) = true ↔ j = μT s h0 τ) := by
      intro j hj hjL
      rw [Bool.and_eq_true, cand_iff s h0 ht compat τ j hτ1 hτL hj hjL, decide_eq_true_eq]
      constructor
      · rintro ⟨h | ⟨-, h⟩, hne⟩
        · exact h
        · exact absurd (h.trans hτo.symm) hne
      · rintro rfl; exact ⟨Or.inl rfl, hμτne⟩
    have htau' : tau'O A L = μT s h0 τ := by
      unfold tau'O
      rw [htau]
      refine firstOf_eq _ _ hμτ.1 ((hQ _ hμτ.1 hμτ.2).2 rfl) (fun j hj hjx => ?_) L hμτ.2
      cases hc : (agr A L τ j && decide (j ≠ τ))
      · rfl
      · have := (hQ j hj (by omega)).1 hc; omega
    -- the scan of `k`
    set x := μT s h0 k
    set o := oth L x
    have hxo : x ≠ o := by unfold o oth; split_ifs <;> omega
    have hoL : 1 ≤ o ∧ o ≤ L := by unfold o oth; split_ifs <;> omega
    have hscan : scan (fun j => agr A L k j) L = (2, min x o, max x o) := by
      refine scan_two _ _ _ (by omega) (by omega) L (by omega) (fun j hj hjL => ?_)
      show agr A L k j = true ↔ _
      rw [cand_iff s h0 ht compat k j hk hkL hj hjL]
      constructor
      · rintro (h | ⟨-, h⟩)
        · rcases Nat.lt_or_gt_of_ne hxo with hh | hh
          · left; rw [h, min_eq_left hh.le]
          · right; rw [h, max_eq_left hh.le]
        · rcases Nat.lt_or_gt_of_ne hxo with hh | hh
          · right; rw [h, max_eq_right hh.le]
          · left; rw [h, min_eq_right hh.le]
      · intro h
        rcases Nat.lt_or_gt_of_ne hxo with hh | hh
        · rw [min_eq_left hh.le, max_eq_right hh.le] at h
          rcases h with h | h
          · exact Or.inl h
          · exact Or.inr ⟨hS, h⟩
        · rw [min_eq_right hh.le, max_eq_left hh.le] at h
          rcases h with h | h
          · exact Or.inr ⟨hS, h⟩
          · exact Or.inl h
    unfold muO
    rw [htau, htau', hscan]
    by_cases hkτ : k = τ
    · unfold muSel
      rw [if_neg (by omega), if_pos rfl, if_pos hkτ]
      show μT s h0 τ = μT s h0 k
      rw [hkτ]
    by_cases hkτ' : k = μT s h0 τ
    · unfold muSel
      rw [if_neg (by omega), if_pos rfl, if_neg hkτ, if_pos hkτ']
      show τ = μT s h0 k
      rw [hkτ', μT_invol s h0 ht compat τ hτ1 hτL]
    have hside := side_pres hp τ k hτ1 hτL hk hkL hkτ hkτ'
    refine muSel_two k τ (μT s h0 τ) x o hxo hkτ hkτ' ?_ ?_
    · unfold side
      exact decide_eq_decide.2 hside.symm
    · have hxτ : x ≠ τ := fun h => hkτ' (by
        rw [← μT_invol s h0 ht compat k hk hkL]; exact congrArg (μT s h0) h)
      have hxτ' : x ≠ μT s h0 τ := fun h => hkτ (by
        rw [← μT_invol s h0 ht compat k hk hkL, ← μT_invol s h0 ht compat τ hτ1 hτL]
        exact congrArg (μT s h0) h)
      have hiff : (min τ (μT s h0 τ) < o ∧ o < max τ (μT s h0 τ)) ↔
          ¬ (min τ (μT s h0 τ) < x ∧ x < max τ (μT s h0 τ)) := by
        have hx1 := hμ
        have hτo' := hτo
        unfold o oth
        unfold oth at hτo'
        rcases Nat.lt_or_ge τ (μT s h0 τ) with hlt | hge
        · rw [min_eq_left hlt.le, max_eq_right hlt.le]
          constructor
          · intro h1 h3; split_ifs at h1 hτo' <;> omega
          · intro h1; split_ifs at hτo' ⊢ <;> omega
        · rw [min_eq_right hge, max_eq_left hge]
          constructor
          · intro h1 h3; split_ifs at h1 hτo' <;> omega
          · intro h1; split_ifs at hτo' ⊢ <;> omega
      unfold side
      intro heq
      have h1 := decide_eq_decide.1 heq
      tauto
  · -- one candidate
    have hscan : scan (fun j => agr A L k j) L = (1, μT s h0 k, 0) := by
      refine scan_one _ _ hμ.1 L hμ.2 (fun j hj hjL => ?_)
      show agr A L k j = true ↔ _
      rw [cand_iff s h0 ht compat k j hk hkL hj hjL]
      constructor
      · rintro (h | ⟨h, -⟩)
        · exact h
        · exact absurd h hS
      · exact Or.inl
    unfold muO
    rw [hscan]
    rfl

/-- The checks only see the pairing on `[1, q]`. -/
theorem checks_congr {V : Type*} {D : ℕ} {G : PortGraph V D} {δ : Dart G} {q : ℕ}
    {μ μ' : ℕ → ℕ} (he : ∀ k, 1 ≤ k → k ≤ q → μ k = μ' k) (hc : Checks G δ q μ) :
    Checks G δ q μ' := by
  obtain ⟨⟨hr, hne, hinv, hnc⟩, c2, c3, c4, c5⟩ := hc
  have hr' : ∀ k, 1 ≤ k → k ≤ q → 1 ≤ μ' k ∧ μ' k ≤ q := fun k h1 h2 => by
    rw [← he k h1 h2]; exact hr k h1 h2
  refine ⟨⟨hr', fun k h1 h2 => by rw [← he k h1 h2]; exact hne k h1 h2,
    fun k h1 h2 => ?_, fun k k' h1 h2 h3 h4 h5 => ?_⟩, fun k h1 h2 h3 => ?_,
    fun k c h1 h2 hE h3 => ?_, fun c h1 h2 h3 hN => ?_, c5⟩
  · have := hinv k h1 h2
    rw [he k h1 h2, he _ (hr' k h1 h2).1 (hr' k h1 h2).2] at this
    exact this
  · have hk := he k h1 (by omega)
    have hk' := he k' (by omega) h2
    exact hnc k k' h1 h2 h3 (by rw [hk]; exact h4) (by rw [hk, hk']; exact h5)
  · rw [← he k h1 h2] at h3 ⊢; exact c2 k h1 h2 h3
  · obtain ⟨hkc, hcμ, hin⟩ := hE
    have hk := he k h1 (by omega)
    have hc := he c (by omega) h2
    refine c3 k c h1 h2 ⟨hkc, by rw [hk]; exact hcμ, fun i hi1 hi2 hi3 => ?_⟩ (by rw [hc]; exact h3)
    rw [he i (by omega) (by omega)] at hi3 ⊢
    exact hin i hi1 hi2 hi3
  · have hc := he c (by omega) h2
    refine c4 c h1 h2 (by rw [hc]; exact h3) (fun k hk1 hk2 hk3 => ?_)
    rw [he k hk1 (by omega)] at hk3 ⊢
    exact hN k hk1 hk2 hk3

include ht compat in
/-- **The oracle's pairing passes the checks at the tour length.** -/
theorem checks_muO :
    Checks G (dart0 s h0) (tourLen s h0) (muO (ansG G (dart0 s h0)) (tourLen s h0)) :=
  checks_congr (fun k h1 h2 => (muO_eq s h0 ht compat k h1 h2).symm) (checks_true s h0 ht compat)

end exact

end MobilityMatters.Survey.Exploration.TreeLog
