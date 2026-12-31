module

public import MobilityMatters.Survey.Exploration.TreePolylog.NBCount

@[expose] public section

/-!
# The basic walk from a dart, and balanced pairings of its steps

`wk δ i` is the `i`-th dart of the CHOOSE-NEXT walk from `δ`; `nd δ i` its node, `pt δ i` its
port (the port step `i + 1` leaves by), `ar δ k` the port step `k` enters `nd δ k` by.

A pairing `μ` of steps is **balanced** on `[a, b)` (`Bal μ a b`) when the steps `a, …, b − 1`
are a concatenation of pairs `(c, μ c)` each enclosing a balanced interval.  A non-crossing
fixed-point-free involution of `[1, q]` is balanced on `[1, q + 1)` (`bal_of_match`).
-/

namespace MobilityMatters.Survey.Exploration.TreeLog

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Exploration.ChooseNextTree
open MobilityMatters.Survey.Exploration.TreePolylog

variable {V : Type*} {D : ℕ} (G : PortGraph V D)

/-- The walk from a dart. -/
def wk (δ : Dart G) (i : ℕ) : Dart G := (next G)^[i] δ

/-- The node at time `i`. -/
def nd (δ : Dart G) (i : ℕ) : V := (wk G δ i).1.1

/-- The port left by at time `i`. -/
def pd (δ : Dart G) (i : ℕ) : Fin D := (wk G δ i).1.2

/-- The port step `k` enters its node by. -/
def ar (δ : Dart G) (k : ℕ) : Fin D := G.rev (nd G δ (k - 1)) (pd G δ (k - 1))

variable {G}

/-- One more step of the walk from `δ`: `wk G δ (i + 1)` is `next G` applied to `wk G δ i`. -/
theorem wk_succ (δ : Dart G) (i : ℕ) : wk G δ (i + 1) = next G (wk G δ i) :=
  Function.iterate_succ_apply' _ _ _

/-- The port `pd G δ i` left by at time `i` is a valid port of the node `nd G δ i` at that time: its value is below `G.degree (nd G δ i)`. This is the validity component of the dart `wk G δ i`. -/
theorem pd_valid (δ : Dart G) (i : ℕ) : (pd G δ i).val < G.degree (nd G δ i) := (wk G δ i).2

/-- The node after one step: `nd G δ (i + 1)` is the neighbour of `nd G δ i` reached by the port `pd G δ i`. -/
theorem nd_succ (δ : Dart G) (i : ℕ) : nd G δ (i + 1) = G.nbr (nd G δ i) (pd G δ i) := by
  unfold nd pd; rw [wk_succ]; rfl

/-- The port step `i + 1` enters its node by is the reverse, at `nd G δ i`, of the port `pd G δ i` step `i` left by. -/
theorem ar_succ (δ : Dart G) (i : ℕ) : ar G δ (i + 1) = G.rev (nd G δ i) (pd G δ i) := rfl

/-- **The walk rule**: leave by the port after the one entered by. -/
theorem pd_succ (δ : Dart G) (i : ℕ) :
    (pd G δ (i + 1)).val = ((ar G δ (i + 1)).val + 1) % G.degree (nd G δ (i + 1)) := by
  unfold pd ar nd; rw [wk_succ]; rfl

/-- The arrival port `ar G δ (i + 1)` is a valid port of the node `nd G δ (i + 1)` entered at time `i + 1`: its value is below `G.degree (nd G δ (i + 1))`. -/
theorem ar_valid (δ : Dart G) (i : ℕ) : (ar G δ (i + 1)).val < G.degree (nd G δ (i + 1)) := by
  rw [ar_succ, nd_succ]; exact G.rev_valid _ _ (pd_valid δ i)

/-- Every node reached by the walk has positive degree: `0 < G.degree (nd G δ i)`, since the valid port `pd G δ i` has a value below that degree. -/
theorem deg_pos (δ : Dart G) (i : ℕ) : 0 < G.degree (nd G δ i) :=
  lt_of_le_of_lt (Nat.zero_le _) (pd_valid δ i)

/-- The port `x mod deg y` of a node with a port. -/
def fport (G : PortGraph V D) (y : V) (hy : 0 < G.degree y) (x : ℕ) : Fin D :=
  ⟨x % G.degree y, lt_of_lt_of_le (Nat.mod_lt _ hy) (G.degree_le y)⟩

/-- The value of the port `fport G y hy x` is `x % G.degree y`, by the definition of `fport`; `hy : 0 < G.degree y` is what makes the modulus positive. -/
theorem fport_val (y : V) (hy : 0 < G.degree y) (x : ℕ) : (fport G y hy x).val = x % G.degree y :=
  rfl

/-- The port `fport G y hy x` lies within the degree of `y`: its value `x % G.degree y` is below `G.degree y`, using `hy : 0 < G.degree y`. -/
theorem fport_valid (y : V) (hy : 0 < G.degree y) (x : ℕ) : (fport G y hy x).val < G.degree y :=
  Nat.mod_lt _ hy

/-! ## Modular arithmetic of the ports -/

/-- For `e < d` and `t < d`, reducing `e + 1 + t` modulo `d` leaves the number itself when it is below `d`, and otherwise subtracts `d` once (the hypotheses bound `e + 1 + t` below `2 * d`, so one subtraction suffices). -/
theorem mod_shift (e t d : ℕ) (he : e < d) (ht : t < d) :
    (e + 1 + t) % d = if e + 1 + t < d then e + 1 + t else e + 1 + t - d := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- **The ports other than `e`, in the order the walk leaves by them.** -/
theorem sum_oports_shift (y : V) (e : Fin D) (he : e.val < G.degree y) (f : Fin D → ℕ∞) :
    ∑ x ∈ oports G y e, f x = ∑ t ∈ Finset.range (G.degree y - 1),
      f (fport G y (lt_of_le_of_lt (Nat.zero_le _) he) (e.val + 1 + t)) := by
  set d := G.degree y
  have hy : 0 < d := lt_of_le_of_lt (Nat.zero_le _) he
  symm
  apply Finset.sum_bij (fun t _ => fport G y hy (e.val + 1 + t))
  · intro t ht
    rw [Finset.mem_range] at ht
    simp only [oports, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fport_valid y hy _, fun h => ?_⟩
    have := congrArg Fin.val h
    rw [fport_val, mod_shift _ _ _ he (by omega)] at this
    split_ifs at this <;> omega
  · intro t₁ h₁ t₂ h₂ h
    rw [Finset.mem_range] at h₁ h₂
    have := congrArg Fin.val h
    rw [fport_val, fport_val, mod_shift _ _ _ he (by omega), mod_shift _ _ _ he (by omega)] at this
    split_ifs at this <;> omega
  · intro x hx
    simp only [oports, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hne : x.val ≠ e.val := fun h => hx.2 (Fin.ext h)
    refine ⟨if e.val < x.val then x.val - e.val - 1 else x.val + d - e.val - 1, ?_, ?_⟩
    · rw [Finset.mem_range]; split_ifs <;> omega
    · apply Fin.ext
      rw [fport_val]
      split_ifs with h
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · intro _ _; rfl

/-- Case analysis on `InBr G u c v`: either `v` is the neighbour reached directly by port `c` from `u`, or `v` lies in the branch from that neighbour through some other port `q` in `oports G (G.nbr u c) (G.rev u c)`, that is, a port other than the one entered by. -/
theorem inBr_cases' {u : V} {c : Fin D} {v : V} (h : InBr G u c v) :
    v = G.nbr u c ∨ ∃ q ∈ oports G (G.nbr u c) (G.rev u c), InBr G (G.nbr u c) q v := by
  cases h with
  | here => left; rfl
  | there _ _ q _ hq hin => right; exact ⟨q, hq, hin⟩

/-! ## Sizes and branches through port numbers -/

/-- The size of the branch through the port number `x` (`0` off the valid ports). -/
noncomputable def szP (G : PortGraph V D) (y : V) (x : ℕ) : ℕ∞ :=
  if h : x < G.degree y then sz (G := G) y ⟨x, lt_of_lt_of_le h (G.degree_le y)⟩ else 0

/-- `v` is in the branch through the port number `x`. -/
def InBrP (G : PortGraph V D) (y : V) (x : ℕ) (v : V) : Prop :=
  ∃ h : x < G.degree y, InBr G y ⟨x, lt_of_lt_of_le h (G.degree_le y)⟩ v

/-- When `hc : c.val < G.degree y`, the branch size `szP G y c.val` at the port number `c.val` is the branch size `sz (G := G) y c` at the port `c` itself. -/
theorem szP_fin (y : V) (c : Fin D) (hc : c.val < G.degree y) : szP G y c.val = sz (G := G) y c := by
  unfold szP; rw [dif_pos hc]

/-- With `hc : c.val < G.degree y`, membership `InBrP G y c.val v` in the branch through the port number `c.val` is equivalent to `InBr G y c v` in the branch through the port `c`. -/
theorem inBrP_fin {y : V} {c : Fin D} (hc : c.val < G.degree y) {v : V} :
    InBrP G y c.val v ↔ InBr G y c v :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨hc, h⟩⟩

theorem sum_oports_shiftP (y : V) (e : Fin D) (he : e.val < G.degree y) :
    ∑ x ∈ oports G y e, sz (G := G) y x =
      ∑ t ∈ Finset.range (G.degree y - 1), szP G y ((e.val + 1 + t) % G.degree y) := by
  rw [sum_oports_shift y e he]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← fport_val y (lt_of_le_of_lt (Nat.zero_le _) he), szP_fin _ _ (fport_valid _ _ _)]

theorem oports_shift_surjP (y : V) (e : Fin D) (he : e.val < G.degree y) (x : Fin D)
    (hx : x ∈ oports G y e) : ∃ t < G.degree y - 1, x.val = (e.val + 1 + t) % G.degree y := by
  set d := G.degree y
  simp only [oports, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  have hne : x.val ≠ e.val := fun h => hx.2 (Fin.ext h)
  refine ⟨if e.val < x.val then x.val - e.val - 1 else x.val + d - e.val - 1, ?_, ?_⟩
  · split_ifs <;> omega
  · split_ifs with h
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-! ## Balanced pairings -/

/-- `Bal μ a b`: the steps `a, …, b − 1` are a concatenation of pairs `(c, μ c)`, each enclosing a
balanced interval. -/
inductive Bal (μ : ℕ → ℕ) : ℕ → ℕ → Prop
  | nil (a : ℕ) : Bal μ a a
  | cons (a b : ℕ) : a < μ a → Bal μ (a + 1) (μ a) → Bal μ (μ a + 1) b → Bal μ a b

theorem Bal.le {μ : ℕ → ℕ} {a b : ℕ} (h : Bal μ a b) : a ≤ b := by
  induction h with
  | nil => exact le_rfl
  | cons a b h1 _ _ _ ih2 => omega

theorem Bal.even {μ : ℕ → ℕ} {a b : ℕ} (h : Bal μ a b) : Even (b - a) := by
  induction h with
  | nil => simp
  | cons a b h1 h2 h3 ih1 ih2 =>
    have l1 := h2.le; have l2 := h3.le
    obtain ⟨x, hx⟩ := ih1; obtain ⟨y, hy⟩ := ih2
    exact ⟨x + y + 1, by omega⟩

/-- **A pairing**: an involution of `[1, q]` without fixed points, non-crossing. -/
structure Pairing (q : ℕ) (μ : ℕ → ℕ) : Prop where
  range : ∀ k, 1 ≤ k → k ≤ q → 1 ≤ μ k ∧ μ k ≤ q
  ne : ∀ k, 1 ≤ k → k ≤ q → μ k ≠ k
  invol : ∀ k, 1 ≤ k → k ≤ q → μ (μ k) = k
  noncross : ∀ k k', 1 ≤ k → k' ≤ q → k < k' → k' < μ k → μ k < μ k' → False

theorem bal_of_pairing {q : ℕ} {μ : ℕ → ℕ} (hp : Pairing q μ) :
    ∀ n a b, b - a = n → 1 ≤ a → a ≤ b → b ≤ q + 1 →
      (∀ i, a ≤ i → i < b → a ≤ μ i ∧ μ i < b) → Bal μ a b := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b hn ha hab hb hcl
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · exact Bal.nil a
  set c := μ a with hc
  have hca := hcl a le_rfl hlt
  have hne := hp.ne a ha (by omega)
  have hac : a < c := by omega
  have hμc : μ c = a := hp.invol a ha (by omega)
  refine Bal.cons a b hac ?_ ?_
  · apply ih (c - (a + 1)) (by omega) (a + 1) c rfl (by omega) (by omega) (by omega)
    intro i hi1 hi2
    have h1 := hcl i (by omega) (by omega)
    have h2 : μ i ≠ a := fun h => by
      have := hp.invol i (by omega) (by omega); rw [h] at this; omega
    have h3 : μ i ≠ c := fun h => by
      have := hp.invol i (by omega) (by omega); rw [h, hμc] at this; omega
    refine ⟨by omega, ?_⟩
    by_contra h4
    exact hp.noncross a i ha (by omega) (by omega) (by omega) (by omega)
  · apply ih (b - (c + 1)) (by omega) (c + 1) b rfl (by omega) (by omega) hb
    intro i hi1 hi2
    have h1 := hcl i (by omega) (by omega)
    have h2 : μ i ≠ a := fun h => by
      have := hp.invol i (by omega) (by omega); rw [h] at this; omega
    have h3 : μ i ≠ c := fun h => by
      have := hp.invol i (by omega) (by omega); rw [h, hμc] at this; omega
    refine ⟨?_, h1.2⟩
    by_contra h4
    -- `μ i` would be inside `(a, c)`, and then `i = μ (μ i)` too
    have hin : a < μ i ∧ μ i < c := ⟨by omega, by omega⟩
    have hmi := hp.invol i (by omega) (by omega)
    -- the pair `(μ i, i)` crosses `(a, c)`
    exact hp.noncross a (μ i) ha (by omega) hin.1 hin.2 (by rw [hmi]; omega)

theorem bal_full {q : ℕ} {μ : ℕ → ℕ} (hp : Pairing q μ) : Bal μ 1 (q + 1) :=
  bal_of_pairing hp _ 1 (q + 1) rfl le_rfl (by omega) le_rfl
    (fun i h1 h2 => ⟨(hp.range i h1 (by omega)).1, by have := (hp.range i h1 (by omega)).2; omega⟩)

/-- A balanced interval is closed under an involution. -/
theorem Bal.closed {μ : ℕ → ℕ} (hinv : ∀ k, μ (μ k) = k ∨ True) {a b : ℕ} (h : Bal μ a b)
    (hμ : ∀ k, a ≤ k → k < b → μ (μ k) = k) : ∀ i, a ≤ i → i < b → a ≤ μ i ∧ μ i < b := by
  induction h with
  | nil => intro i h1 h2; omega
  | cons a b h1 h2 h3 ih1 ih2 =>
    intro i hi1 hi2
    have l1 := h2.le; have l2 := h3.le
    rcases Nat.lt_trichotomy i a with h | rfl | h
    · omega
    · omega
    · by_cases hic : i < μ a
      · have := ih1 (fun k hk1 hk2 => hμ k (by omega) (by omega)) i (by omega) hic
        omega
      · by_cases hie : i = μ a
        · subst hie; rw [hμ a le_rfl (by omega)]; omega
        · have := ih2 (fun k hk1 hk2 => hμ k (by omega) (by omega)) i (by omega) hi2
          omega

end MobilityMatters.Survey.Exploration.TreeLog
