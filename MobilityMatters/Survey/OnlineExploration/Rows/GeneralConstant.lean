module

public import MobilityMatters.Survey.OnlineExploration.Constant.Replay
public import MobilityMatters.Formalization.Bound.OnlineExploration.General
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Online exploration of general weighted graphs with a constant ratio (hub task #6286)

The rows of the variant `general` that follow from [Baligacs2026Constant] (arXiv 2612.00170),
Theorem 1, over `Common.model_general`: a deterministic online algorithm, which knows neither `n` nor
anything outside its view, explores every connected weighted graph (weights `≥ 0`) with
`OPT > 0`, returns to the start and travels at most `148736 · OPT`.

## The argument

* `Constant/Lightness.lean`: separated families of edges are light (Theorem 9).
* `Constant/Traverse.lean`: the clusters of one scale and their invariant (Algorithm 2, Lemma 8).
* `Constant/Replay.lean`: the traversal as a machine, its correctness and its cost (Algorithm 1).
* Here: `rnd` rounds weights up to powers of two (factor 2); `traverse` replays the machine on the
  walk so far, which needs the view only (`seenBy_view`); `traverse_main` is the theorem.

## Table

| Source | Lean name | Status |
|---|---|---|
| [Baligacs2026Constant] Theorem 1, p. 2 | `traverse_main`, `obligation_Baligacs2026Constant_general_0` | PROVED |
| survey optimality `tight`, upper half | `obligation_optimal_time_general_upper` | PROVED |
| [Baligacs2026Sublogarithmic] Theorem 2, p. 3 (Theorem 9, p. 10): ratio `O(log n / log log n)` | `obligation_Baligacs2026Sublogarithmic_general_1` | PROVED (from the constant ratio) |
| [Klimm2026Sublogarithmic] Theorem 11(b), p. 10, order form | `obligation_Klimm2026Sublogarithmic_general_2` | PROVED (from the constant ratio) |

## Declared deviations

* The last two rows are bounds of the form "some algorithm has ratio `O(log n / log log n)`".
  They are proved with the better algorithm `traverse`; the algorithms of those two papers
  (Adaptive-hDFS, hDFS*) are NOT FORMALISED, and neither are Klimm's leading constants.
* Constants: `α = 132`, `δ = 663`, ratio `2 · (2 δ + 2) · 56 = 148736`.  The paper allows `α ≥ 64`,
  which gives `72576`; that value is not proved here.
* `Common.model_general` admits only instances with `OPT > 0` and simple graphs (audit #2494,
  D1 and D2).  The rows keep only the order of the ratio, not its constant (D3).
* The algorithm is a variant of the paper's; the differences are listed in the files above.
-/

namespace MobilityMatters.Survey.OnlineExploration.Rows.GeneralConstant

open Classical
open MobilityMatters.Formalization
open MobilityMatters.Assemble.OnlineExploration.WeightedCycles
open MobilityMatters.Survey.OnlineExploration.Constant
open MobilityMatters.Survey.OnlineExploration.Common

/-! ## Rounding -/

/-- **A weight rounded up to a power of two**; weight `0` stays `0`. -/
noncomputable def rnd (x : ℝ) : ℝ := if x ≤ 0 then 0 else 2 ^ Int.clog 2 x

/-- For any real `x`, `rnd x` is either `0` (when `x ≤ 0`) or a power of two `2 ^ i` for some integer `i` (when `x > 0`). -/
theorem rnd_cases (x : ℝ) : rnd x = 0 ∨ ∃ i : ℤ, rnd x = 2 ^ i := by
  unfold rnd
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr ⟨_, rfl⟩

/-- The rounding `rnd` never gives a negative value: `0 ≤ rnd x` for any real `x`. -/
theorem rnd_nonneg (x : ℝ) : 0 ≤ rnd x := by
  unfold rnd; split_ifs <;> positivity

/-- Rounding up does not decrease a weight: `x ≤ rnd x` for any real `x` (for `x ≤ 0` this uses `rnd x = 0`). -/
theorem le_rnd (x : ℝ) : x ≤ rnd x := by
  unfold rnd
  split_ifs with h
  · exact h
  · have := Int.self_le_zpow_clog (b := 2) (by norm_num) x
    exact_mod_cast this

/-- For a non-negative weight `x` (`0 ≤ x`), rounding up to a power of two increases it by at most a factor of two: `rnd x ≤ 2 * x`. -/
theorem rnd_le {x : ℝ} (hx : 0 ≤ x) : rnd x ≤ 2 * x := by
  unfold rnd
  split_ifs with h
  · linarith
  · have h1 := Int.zpow_pred_clog_lt_self (b := 2) (r := x) (by norm_num) (not_le.1 h)
    have h2 : (2 : ℝ) ^ (Int.clog 2 x - 1) < x := by exact_mod_cast h1
    have h3 : (2 : ℝ) ^ Int.clog 2 x = 2 * 2 ^ (Int.clog 2 x - 1) := by
      rw [zpow_sub_one₀ (by norm_num)]; ring
    linarith

/-! ## The algorithm -/

/-- The revealed edges, on labels. -/
def VA (v : View) (a b : ℕ) : Prop := (v.known a b).isSome = true

/-- The rounded revealed weights, on labels. -/
noncomputable def Vw (v : View) (a b : ℕ) : ℝ := rnd ((v.known a b).getD 0)

/-- What the agent saw after the part `h` of its walk. -/
noncomputable def seenBy (v : View) (h : List ℕ) : Loc ℕ := loc (VA v) (Vw v) {a | a ∈ h}

/-- **The traversal** `Traverse` with `α = 132`, `δ = 663` ([Baligacs2026Constant] Algorithms 1 and 2),
as an online algorithm: the machine is replayed on the walk so far, up to the first step that
goes beyond it, and the next node of that step is chosen.  It uses the view only. -/
noncomputable def traverse : Algorithm where
  next v :=
    if h : ∃ k, v.walk.length < (mach (seenBy v) (v.walk.headD 0) k).1.length then
      (mach (seenBy v) (v.walk.headD 0) (Nat.find h)).1[v.walk.length]?
    else none

/-! ## The labelled graph of an instance -/

section Inst

variable (I : Instance)

/-- The view when everything is visited. -/
noncomputable def full : View := I.view (List.finRange I.n)

variable {I}

/-- If at least one endpoint is among the visited nodes, i.e. `a ∈ H.map I.label ∨ b ∈ H.map I.label`, then the knowledge `(I.view H).known a b` about the pair `a, b` already agrees with the full view `(full I).known a b`. -/
theorem known_eq {H : List (Fin I.n)} {a b : ℕ} (h : a ∈ H.map I.label ∨ b ∈ H.map I.label) :
    (I.view H).known a b = (full I).known a b := by
  unfold full
  cases ha : I.node a with
  | none => simp [Instance.view, ha]
  | some u =>
    cases hb : I.node b with
    | none => simp [Instance.view, ha, hb]
    | some v =>
      rw [Instance.node_eq_some] at ha hb
      subst ha hb
      rw [Instance.view_known_label, Instance.view_known_label]
      rw [List.mem_map_of_injective I.label_inj, List.mem_map_of_injective I.label_inj] at h
      simp [h, List.mem_finRange]

/-- In the full view, the knowledge about the labels of `u` and `v` records the weight `I.w s(u, v)` when `I.G.Adj u v`, and is `none` otherwise. -/
theorem full_known (u v : Fin I.n) : (full I).known (I.label u) (I.label v) =
    if I.G.Adj u v then some (I.w s(u, v)) else none := by
  unfold full
  rw [Instance.view_known_label]
  simp [List.mem_finRange]

/-- In the full view, `VA (full I) a b` holds exactly when `a` and `b` are the labels of nodes `u` and `v` of `I` that are adjacent in `I.G`. -/
theorem VA_full {a b : ℕ} : VA (full I) a b ↔ ∃ u v, I.label u = a ∧ I.label v = b ∧ I.G.Adj u v := by
  constructor
  · intro h
    unfold VA full at h
    cases ha : I.node a with
    | none => simp [Instance.view, ha] at h
    | some u =>
      cases hb : I.node b with
      | none => simp [Instance.view, ha, hb] at h
      | some v =>
        rw [Instance.node_eq_some] at ha hb
        subst ha hb
        refine ⟨u, v, rfl, rfl, ?_⟩
        by_contra hn
        rw [Instance.view_known_label, ite_eq_right (fun h => hn h.2)] at h
        exact absurd h (by simp)
  · rintro ⟨u, v, rfl, rfl, h⟩
    unfold VA
    rw [full_known, ite_eq_left h]; rfl

/-- For adjacent nodes `u` and `v` (`I.G.Adj u v`), the rounded revealed weight in the full view is the rounding of the instance weight: `Vw (full I) (I.label u) (I.label v) = rnd (I.w s(u, v))`. -/
theorem Vw_full {u v : Fin I.n} (h : I.G.Adj u v) :
    Vw (full I) (I.label u) (I.label v) = rnd (I.w s(u, v)) := by
  unfold Vw
  rw [full_known, ite_eq_left h]; rfl

/-- Adjacency in the full view is symmetric: `VA (full I) a b` implies `VA (full I) b a`. -/
theorem VA_symm (a b : ℕ) (h : VA (full I) a b) : VA (full I) b a := by
  obtain ⟨u, v, h1, h2, h3⟩ := VA_full.1 h
  exact VA_full.2 ⟨v, u, h2, h1, h3.symm⟩

/-- The rounded revealed weights in the full view are symmetric in the two endpoints: `Vw (full I) a b = Vw (full I) b a` for all labels `a` and `b`. -/
theorem Vw_symm (a b : ℕ) : Vw (full I) a b = Vw (full I) b a := by
  by_cases h : VA (full I) a b
  · obtain ⟨u, v, rfl, rfl, h3⟩ := VA_full.1 h
    rw [Vw_full h3, Vw_full h3.symm, Sym2.eq_swap]
  · have h' : ¬ VA (full I) b a := fun h' => h (VA_symm _ _ h')
    unfold VA at h h'
    unfold Vw
    rw [Option.not_isSome_iff_eq_none.1 h, Option.not_isSome_iff_eq_none.1 h']

/-- **The local picture is the same from the view and from the graph.** -/
theorem seenBy_view {H : List (Fin I.n)} {h : List ℕ} (hh : ∀ a ∈ h, a ∈ H.map I.label) :
    seenBy (I.view H) h = loc (VA (full I)) (Vw (full I)) {a | a ∈ h} := by
  have e1 : ∀ a b, (a ∈ h ∨ b ∈ h) → (VA (I.view H) a b ↔ VA (full I) a b) ∧
      Vw (I.view H) a b = Vw (full I) a b := by
    intro a b hab
    have := known_eq (hab.imp (hh a) (hh b))
    unfold VA Vw
    rw [this]
    exact ⟨Iff.rfl, rfl⟩
  unfold seenBy loc
  congr 1
  · funext x y r
    apply propext
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, (e1 x y (Or.inl h1)).1.1 h3, (e1 x y (Or.inl h1)).2 ▸ h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, (e1 x y (Or.inl h1)).1.2 h3, (e1 x y (Or.inl h1)).2.symm ▸ h4⟩
  · funext u l v r
    apply propext
    constructor
    · exact Pth.imp fun a b hab => ⟨⟨hab.1, hab.2.1, (e1 a b (Or.inl hab.1)).1.1 hab.2.2⟩,
        (e1 a b (Or.inl hab.1)).2.ge⟩
    · exact Pth.imp fun a b hab => ⟨⟨hab.1, hab.2.1, (e1 a b (Or.inl hab.1)).1.2 hab.2.2⟩,
        (e1 a b (Or.inl hab.1)).2.le⟩

/-- Consecutive nodes of a walk are adjacent. -/
theorem pth_adj {V : Type} {R : V → V → Prop} {c : V → V → ℝ} : ∀ {l : List V} {u v : V} {r : ℝ},
    Pth R c u l v r → ∀ (m : ℕ) (x y : V), (u :: l)[m]? = some x → (u :: l)[m + 1]? = some y → R x y
  | [], _, _, _, _, m, x, y, _, h2 => by simp at h2
  | a :: l, u, v, r, h, 0, x, y, h1, h2 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, zero_add, List.getElem?_cons_succ] at h1 h2
    rw [← h1, ← h2]; exact h.1
  | a :: l, u, v, r, h, m + 1, x, y, h1, h2 => by
    rw [List.getElem?_cons_succ] at h1 h2
    exact pth_adj h.2 m x y h1 h2

/-- A part of a walk weighs at most the bound of the walk, also with the original weights. -/
theorem weight_le : ∀ (l : List ℕ) (u v : ℕ) (r : ℝ), Pth (VA (full I)) (Vw (full I)) u l v r →
    ∀ H : List (Fin I.n), H.map I.label <+: u :: l → walkWeight I.w H ≤ r := by
  have h0 : ∀ a b, VA (full I) a b → 0 ≤ Vw (full I) a b := fun _ _ _ => rnd_nonneg _
  intro l
  induction l with
  | nil =>
    intro u v r h H hH
    match H, hH with
    | [], _ => exact h.2
    | [_], _ => exact h.2
    | _ :: _ :: _, hH => have := hH.length_le; simp at this
  | cons a l ih =>
    intro u v r h H hH
    match H, hH with
    | [], _ => exact h.nonneg h0
    | [_], _ => exact h.nonneg h0
    | x :: y :: H, hH =>
      rw [List.map_cons, List.cons_prefix_cons] at hH
      obtain ⟨hx, hH⟩ := hH
      have hy : I.label y = a := by
        rw [List.map_cons, List.cons_prefix_cons] at hH; exact hH.1
      have h1 := ih a v _ h.2 (y :: H) hH
      obtain ⟨x', y', e1, e2, e3⟩ := VA_full.1 h.1
      have hx' : x' = x := I.label_inj (e1.trans hx.symm)
      have hy' : y' = y := I.label_inj (e2.trans hy.symm)
      subst hx' hy'
      have h2 : Vw (full I) u a = rnd (I.w s(x', y')) := by rw [← e1, ← e2]; exact Vw_full e3
      have h3 := le_rnd (I.w s(x', y'))
      simp only [walkWeight]
      linarith

/-- A tour as a walk on labels, with rounded weights. -/
theorem tour_pth : ∀ (P : List (Fin I.n)) (u : Fin I.n), (u :: P).IsChain I.G.Adj →
    ∃ v, Pth (VA (full I)) (Vw (full I)) (I.label u) (P.map I.label) v
      (2 * walkWeight I.w (u :: P))
  | [], u, _ => ⟨I.label u, rfl, by simp [walkWeight]⟩
  | a :: P, u, h => by
    rw [List.isChain_cons_cons] at h
    obtain ⟨v, hv⟩ := tour_pth P a h.2
    refine ⟨v, VA_full.2 ⟨u, a, rfl, rfl, h.1⟩, hv.mono_r ?_⟩
    rw [Vw_full h.1]
    have := rnd_le (I.w_nonneg s(u, a))
    simp only [walkWeight]
    linarith

/-! ## The run follows the machine -/

/-- **The traversal is constant-competitive**: it explores every instance and its walk weighs at
most `148736` times the optimum. -/
theorem traverse_main (I : Instance) :
    Explores traverse I ∧ travelled traverse I ≤ 148736 * opt I := by
  set A := VA (full I) with hA
  set w := Vw (full I) with hw
  set s := I.label I.s with hs
  obtain ⟨K, t, c, hK, hcov, hP, hopt⟩ := machine_main (A := A) (w := w)
    (X := Finset.univ.image I.label) (s := s) VA_symm Vw_symm (fun _ _ => rnd_nonneg _)
    (fun a b h => by
      obtain ⟨u, v, rfl, rfl, -⟩ := VA_full.1 h
      exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
        Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
    (fun _ _ _ => rnd_cases _) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    (fun S h0 hS x hx => by
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨p⟩ := I.connected.preconnected I.s v
      have : ∀ {u v : Fin I.n}, I.G.Walk u v → I.label u ∈ S → I.label v ∈ S := by
        intro u v p
        induction p with
        | nil => exact id
        | cons h p ih => exact fun hu => ih (hS _ _ hu (VA_full.2 ⟨_, _, rfl, rfl, h⟩))
      exact this p h0)
  set F : List ℕ → Loc ℕ := fun h => loc A w {a | a ∈ h} with hF
  set Λ := s :: t with hΛ
  have hpre : ∀ j ≤ K, (mach F s j).1 <+: Λ := fun j hj => hK ▸ mach_prefix F s hj
  -- the run and the walk of the machine
  have hrun : ∀ m, m < Λ.length → (∀ j < m, ¬ Done I (run traverse I j)) →
      (run traverse I m).map I.label = Λ.take (m + 1) := by
    intro m
    induction m with
    | zero => intro _ _; simp [run, hΛ, hs]
    | succ m ih =>
      intro hm hnd
      have ihm := ih (by omega) fun j hj => hnd j (by omega)
      have hdone := hnd m (Nat.lt_succ_self m)
      set H := run traverse I m with hH
      have hlen : H.length = m + 1 := by
        have := congrArg List.length ihm
        rw [List.length_map, List.length_take] at this
        omega
      have hwalk : (I.view H).walk = Λ.take (m + 1) := ihm
      have hwl : (I.view H).walk.length = m + 1 := by
        rw [hwalk, List.length_take]; omega
      have hhd : (I.view H).walk.headD 0 = s := by rw [hwalk, hΛ]; rfl
      -- the machine on the view agrees with the machine on the graph
      have hexF : ∃ k, m + 1 < (mach F s k).1.length := ⟨K, by rw [hK]; exact hm⟩
      have hagree : ∀ k ≤ Nat.find hexF, mach (seenBy (I.view H)) s k = mach F s k := by
        intro k hk
        refine mach_congr fun j hj => ?_
        refine (seenBy_view fun a ha => ?_).symm
        have hjk : j < Nat.find hexF := lt_of_lt_of_le hj hk
        have h1 : (mach F s j).1.length ≤ m + 1 := not_lt.1 (Nat.find_min hexF hjk)
        have h2 : j ≤ K := hjk.le.trans (Nat.find_min' hexF (by rw [hK]; exact hm))
        rw [ihm]
        exact ((List.prefix_take_iff).2 ⟨hpre j h2, h1⟩).subset ha
      have hk0K : Nat.find hexF ≤ K := Nat.find_min' hexF (by rw [hK]; exact hm)
      have hex : ∃ k, (I.view H).walk.length <
          (mach (seenBy (I.view H)) ((I.view H).walk.headD 0) k).1.length := by
        refine ⟨Nat.find hexF, ?_⟩
        rw [hwl, hhd, hagree _ le_rfl]
        exact Nat.find_spec hexF
      have hfind : Nat.find hex = Nat.find hexF := by
        rw [Nat.find_eq_iff]
        refine ⟨?_, fun k hk => ?_⟩
        · rw [hwl, hhd, hagree _ le_rfl]; exact Nat.find_spec hexF
        · rw [hwl, hhd, hagree _ hk.le]; exact Nat.find_min hexF hk
      have hnext : traverse.next (I.view H) = Λ[m + 1]? := by
        have h1 : traverse.next (I.view H) = (mach (seenBy (I.view H)) ((I.view H).walk.headD 0)
            (Nat.find hex)).1[(I.view H).walk.length]? := dite_eq_left hex
        rw [h1, hfind, hhd, hagree _ le_rfl, hwl]
        obtain ⟨u, hu⟩ := hpre _ hk0K
        rw [← hu, List.getElem?_append_left (Nat.find_spec hexF)]
      -- the move
      have hb : Λ[m + 1]? = some Λ[m + 1] := List.getElem?_eq_getElem hm
      have ha : Λ[m]? = some Λ[m] := List.getElem?_eq_getElem (by omega)
      obtain ⟨u, v, e1, e2, e3⟩ := VA_full.1 (pth_adj hP m _ _ ha hb)
      have hlast : H.getLastD I.s = u := by
        apply I.label_inj
        rw [e1]
        have h1 : H ≠ [] := fun h => by rw [h] at hlen; simp at hlen
        have h2 : (H.map I.label).getLast? = some (I.label (H.getLastD I.s)) := by
          rw [List.getLast?_map, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h1]; rfl
        rw [ihm, List.getLast?_eq_getElem?, List.length_take,
          List.getElem?_take_of_lt (by omega)] at h2
        rw [show min (m + 1) Λ.length - 1 = m by omega, ha] at h2
        exact (Option.some.inj h2).symm
      have hstep : run traverse I (m + 1) = H ++ [v] := by
        show move I (traverse.next (I.view H)) H = _
        unfold move
        rw [ite_eq_right hdone, hnext, hb, ← e2]
        simp only [Option.bind_some, Instance.node_label]
        rw [hlast, ite_eq_left e3]
      rw [hstep, List.map_append, ihm, List.map_cons, List.map_nil, e2,
        List.take_add_one (i := m + 1), hb]
      rfl
  -- the end
  have hΛlen : 0 < Λ.length := by rw [hΛ]; simp
  have hex : ∃ m < Λ.length, Done I (run traverse I m) := by
    by_contra hno
    push Not at hno
    have h1 := hrun (Λ.length - 1) (by omega) fun j hj => hno j (by omega)
    rw [show Λ.length - 1 + 1 = Λ.length by omega, List.take_length] at h1
    refine hno (Λ.length - 1) (by omega) ⟨?_, fun v => ?_⟩
    · apply I.label_inj
      have h2 : run traverse I (Λ.length - 1) ≠ [] := fun h => by
        rw [h] at h1; simp [hΛ] at h1
      have h3 : ((run traverse I (Λ.length - 1)).map I.label).getLast? =
          some (I.label ((run traverse I (Λ.length - 1)).getLastD I.s)) := by
        rw [List.getLast?_map, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h2]; rfl
      rw [h1] at h3
      have h4 : ∀ {l : List ℕ} {u v : ℕ} {r : ℝ}, Pth A w u l v r → (u :: l).getLast? = some v := by
        intro l
        induction l with
        | nil => intro u v r h; rw [h.1]; rfl
        | cons a l ih => intro u v r h; rw [List.getLast?_cons_cons]; exact ih h.2
      rw [h4 hP] at h3
      exact (Option.some.inj h3).symm
    · have := hcov (I.label v) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      rw [← h1, List.mem_map_of_injective I.label_inj] at this
      exact this
  obtain ⟨m, hm, hd⟩ := hex
  have hE : Explores traverse I := ⟨m, hd⟩
  refine ⟨hE, ?_⟩
  have h1 := hrun (Nat.find hE) (lt_of_le_of_lt (Nat.find_min' hE hd) hm)
    fun j hj => Nat.find_min hE hj
  have h2 : travelled traverse I ≤ c := by
    unfold travelled
    rw [dite_eq_left hE]
    exact weight_le t s s c hP _ (by rw [h1]; exact List.take_prefix _ _)
  have h3 : c / 148736 ≤ opt I := by
    refine le_csInf ?_ ?_
    · obtain ⟨P, hP⟩ := exists_tour I
      exact ⟨_, P, hP, rfl⟩
    · rintro _ ⟨P, ⟨p1, -, p3, p4⟩, rfl⟩
      match P, p1 with
      | u :: P, p1 =>
        have hu : u = I.s := Option.some.inj p1
        subst hu
        obtain ⟨v, hv⟩ := tour_pth P _ p3
        have := hopt _ _ _ hv fun x hx => by
          obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
          rw [hs, ← List.map_cons]
          exact List.mem_map_of_mem (p4 y)
        linarith
  linarith

end Inst

/-! ## The rows -/

/-- The time of the model, the ratio rounded up, is at most `148736`. -/
theorem time_le (I : Instance) : model_general.time traverse I ≤ 148736 := by
  show ⌈familyCost generalClass traverse I⌉₊ ≤ 148736
  refine Nat.ceil_le.2 ?_
  by_cases h : Adm generalClass I
  · have := (familyCost_le_iff h traverse 148736).2 (traverse_main I).2
    exact_mod_cast this
  · have h0 : familyCost generalClass traverse I = 0 := by simp [familyCost, h]
    rw [h0]; positivity

/-- **[Baligacs2026Constant] Theorem 1, p. 2**: some deterministic online algorithm has a constant
competitive ratio on all weighted graphs. -/
theorem obligation_Baligacs2026Constant_general_0 :
    Claims.online_exploration.obligation_Baligacs2026Constant_general_0_at_model := by
  refine ⟨traverse, 148736, ?_, trivial, trivial, ⟨⟨148736, fun I _ => ?_⟩, fun _ _ => trivial⟩,
    fun I _ => (traverse_main I).1⟩
  · obtain ⟨I, hI⟩ := general_nonvacuous traverse
    exact ⟨I, hI, trivial⟩
  · exact (time_le I).trans (by norm_num)

/-- **The upper half of the survey's optimality**: the same proposition. -/
theorem obligation_optimal_time_general_upper :
    Claims.online_exploration.obligation_optimal_time_general_upper_at_model :=
  obligation_Baligacs2026Constant_general_0

/-- The iterated-logarithm factor is non-negative: `0 ≤ Real.log ((max 3 n : ℕ) : ℝ) / Real.log (Real.log ((max 3 n : ℕ) : ℝ))`. The bound `max 3 n` ensures the inner logarithm is at least `1`, so both the numerator and the denominator are non-negative. -/
theorem loglog_nonneg (n : ℕ) :
    0 ≤ Real.log ((max 3 n : ℕ) : ℝ) / Real.log (Real.log ((max 3 n : ℕ) : ℝ)) := by
  have h3 : (3 : ℝ) ≤ ((max 3 n : ℕ) : ℝ) := by exact_mod_cast le_max_left 3 n
  have h1 : 1 ≤ Real.log ((max 3 n : ℕ) : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  exact div_nonneg (by linarith) (Real.log_nonneg h1)

/-- **[Baligacs2026Sublogarithmic] Theorem 2, p. 3**, from the constant ratio. -/
theorem obligation_Baligacs2026Sublogarithmic_general_1 :
    Claims.online_exploration.obligation_Baligacs2026Sublogarithmic_general_1_at_model := by
  refine ⟨traverse, 148736, by norm_num, ⟨general_nonvacuous traverse, trivial, trivial, trivial,
    fun I _ => (traverse_main I).1⟩, fun I _ => ⟨trivial, ?_⟩⟩
  have h1 : ((model_general.time traverse I : ℕ) : ℝ) ≤ 148736 := by exact_mod_cast time_le I
  have h2 := loglog_nonneg (model_general.size I)
  show ((model_general.time traverse I : ℕ) : ℝ) ≤ 148736 * _ + 148736
  linarith

/-- **[Klimm2026Sublogarithmic] Theorem 11(b), p. 10**, order form, from the constant ratio. -/
theorem obligation_Klimm2026Sublogarithmic_general_2 :
    Claims.online_exploration.obligation_Klimm2026Sublogarithmic_general_2_at_model :=
  obligation_Baligacs2026Sublogarithmic_general_1

end MobilityMatters.Survey.OnlineExploration.Rows.GeneralConstant
