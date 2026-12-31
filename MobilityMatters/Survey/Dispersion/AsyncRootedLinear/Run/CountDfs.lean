module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.GroupSize
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.DfsMacro
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.DfsStep

@[expose] public section

/-!
# Runs of `rootedRule`: `O(k)` DFS barriers (hub task 3447 split)

A DFS barrier is entered after a forward move, a backtrack or a re-probe batch; forward moves and backtracks are at most `k - 1` each, and the re-probe batches at a node `x` are at most (visited ports of `x`) / (group size) + (arrivals at `x`) + 1.

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Thm 2 p. 19 (counting of probe batches), for `rootedRule` | `rootedRule_dfsEntries_le` | PROVED here (`C = 24`) from `rootedRule_group_large` (Run/GroupSize, #3507), `dfsBarrier_bounds` (Run/DfsMacro, #3607) and `dfsBarrier_step` (Run/DfsStep, #3608), all sorry-free at the 21 Dec build; graphs without self-loops (`hloop`, source p. 5 "simple ... graph"; coordinator rulings 16-17 Dec on #3507/#3508; without it `rootedRule_group_large` fails, `Run/ChargeWitness.lean`) |
| (helper) potential gain of one macro-step; filter and sum arithmetic | `pot_step`, `filter_Ico_eq`, `card_filter_Ico_succ`, `ptrWeight_le`, `unsettledCount_le`, `final_arith`, `dfsBarrier_init` | PROVED |

Proof (potential): with `N = max 1 ((k - 3)/2) ≤ G` (group size at a DFS barrier, `k ≤ 2G + 3`)
and `A(t) = ptrWeight + 2N(k - #unsettled)`, every DFS entry raises `A` by `N` net of `N·dep`
(forward: `+2N`, depth `+1`; backtrack: depth `-1`; batch: `ptrWeight + G`), so
`N · #entries ≤ A ≤ k(3k + 4) + 2Nk`, hence `#entries ≤ 24k + 24`.

Model: fair SSYNC atomic LCM (finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- A DFS barrier is entered at the end of round `u`. -/
def DfsEntry {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (u : ℕ) : Prop :=
  ¬ Barrier R u ∧ DfsBarrier R (u + 1)

theorem pot_step {N j d1 d2 U1 U2 p1 p2 G k : ℕ} (hG : N ≤ G) (hU : U1 ≤ k)
    (hA : N * j + N * d1 ≤ p1 + 2 * N * (k - U1))
    (h : (U2 + 1 = U1 ∧ d2 = d1 + 1 ∧ p1 ≤ p2) ∨ (U2 = U1 ∧ d2 + 1 = d1 ∧ p1 ≤ p2) ∨
      (U2 = U1 ∧ d2 = d1 ∧ p1 + G ≤ p2)) :
    N * (j + 1) + N * d2 ≤ p2 + 2 * N * (k - U2) := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · subst h2
    rw [show k - U2 = (k - U1) + 1 by omega]
    simp only [mul_add_one] at hA ⊢
    omega
  · subst h2 h1
    simp only [mul_add_one] at hA ⊢
    omega
  · subst h2 h1
    simp only [mul_add_one] at hA ⊢
    omega

theorem filter_Ico_eq {P : ℕ → Prop} [DecidablePred P] {a b c : ℕ} (hb : b ≤ c)
    (h : ∀ w, a ≤ w → w < c → P w → w < b) :
    (Finset.Ico a b).filter P = (Finset.Ico a c).filter P := by
  ext w
  simp only [Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h w h1 h2 h3⟩, h3⟩

theorem card_filter_Ico_succ {P : ℕ → Prop} [DecidablePred P] {a u : ℕ} (ha : a ≤ u)
    (hu : P u) :
    ((Finset.Ico a (u + 1)).filter P).card = ((Finset.Ico a u).filter P).card + 1 := by
  rw [← Finset.Ico_union_Ico_eq_Ico ha (Nat.le_succ u), Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
      (Finset.Ico_disjoint_Ico_consecutive a u (u + 1))), Nat.Ico_succ_singleton,
    Finset.filter_singleton]
  simp [hu]

theorem ptrWeight_le {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (h : ∀ i, (decode (R.lt t i).reg).ptr ≤ k + 1 ∧ (decode (R.lt t i).reg).loop0 ≤ 1) :
    ptrWeight R t ≤ k * (3 * k + 4) := by
  unfold ptrWeight
  calc _ ≤ Finset.univ.sum (fun _ : Fin k => 3 * k + 4) := by
        apply Finset.sum_le_sum
        intro i _
        have h1 := (h i).1
        have h2 : (2 * k + 3) * (decode (R.lt t i).reg).loop0 ≤ (2 * k + 3) * 1 :=
          Nat.mul_le_mul_left _ (h i).2
        omega
    _ = k * (3 * k + 4) := by simp

theorem unsettledCount_le {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) :
    unsettledCount R t ≤ k := by
  classical
  unfold unsettledCount
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem final_arith {N m k : ℕ} (hN : 1 ≤ N) (hk : k ≤ 2 * N + 4)
    (h : N * m ≤ k * (3 * k + 4) + 2 * N * k) : m ≤ 24 * k + 24 := by
  have h1 : k * (3 * k + 4) ≤ N * (22 * k) := by
    nlinarith [Nat.mul_le_mul_left (3 * k) hk, Nat.mul_le_mul_left (16 * k) hN]
  have h2 : N * m ≤ N * (24 * k) := by nlinarith
  have := Nat.le_of_mul_le_mul_left h2 (by omega)
  omega

theorem dfsBarrier_init {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0)
    {u : ℕ} (hu : t0 ≤ u) (hb : DfsBarrier R u) : DfsBarrier R t0 := by
  rcases barrier_init R hroot hinit with hs | hb0
  · exfalso
    obtain ⟨⟨⟨i, hi⟩, -⟩, -⟩ := hb
    have h1 := (allSettled_stable R hs u hu).1 i
    unfold IsMember at hi
    omega
  · refine ⟨hb0, ?_⟩
    obtain ⟨⟨i, hi⟩, -⟩ := hb0
    refine ⟨i, hi, ?_⟩
    have hm : (decode (R.lt t0 i).reg).mode = (viewOf (R.lt t0 i)).r.mode := rfl
    rw [hm, hinit.2 i]
    split_ifs <;> rfl

open Classical in
/-- **Batch charge**: at most `C·k + C` barriers with a DFS-mode member (mode `0`) are entered
after the start phase. -/
theorem rootedRule_dfsEntries_le : ∃ C : ℕ, ∀ (n D k : ℕ) (R : ARun rootedDs rootedRule rootedInit n D k),
    (∀ x (p : Fin D), p.val < R.G.degree x → R.G.nbr x p ≠ x) →
    (∀ i j, R.pos 0 i = R.pos 0 j) → ∀ t0, InitState R t0 → ∀ t, t0 ≤ t →
      ((Finset.Ico t0 t).filter (fun u => ¬ Barrier R u ∧ Barrier R (u + 1) ∧
        ∃ i, IsMember R (u + 1) i ∧ (decode (R.lt (u + 1) i).reg).mode = 0)).card ≤ C * k + C := by
  refine ⟨24, fun n D k R hloop hroot t0 hinit t _ => ?_⟩
  have hEq : (Finset.Ico t0 t).filter (fun u => ¬ Barrier R u ∧ Barrier R (u + 1) ∧
        ∃ i, IsMember R (u + 1) i ∧ (decode (R.lt (u + 1) i).reg).mode = 0) =
      (Finset.Ico t0 t).filter (DfsEntry R) := by
    ext u; simp only [Finset.mem_filter, DfsEntry, DfsBarrier]
  rw [hEq]
  obtain ⟨dep, hdep0, hstep⟩ := dfsBarrier_step R hroot hinit
  obtain ⟨N, hN1, hNk, hNG⟩ : ∃ N : ℕ, 1 ≤ N ∧ k ≤ 2 * N + 4 ∧
      ∀ s, t0 ≤ s → DfsBarrier R s → N ≤ memberCount R s := by
    refine ⟨max 1 ((k - 3) / 2), le_max_left _ _, ?_, fun s hs hb => ?_⟩
    · have := le_max_right 1 ((k - 3) / 2); omega
    · have hl := rootedRule_group_large R hloop hroot hinit s hs hb.1
        (dfsBarrier_bounds R hroot hinit s hs hb).1
      have hpos : 1 ≤ memberCount R s := by
        obtain ⟨⟨i, hi⟩, -⟩ := hb.1
        unfold memberCount
        exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      unfold memberCount at hpos
      refine max_le (by unfold memberCount; omega) ?_
      unfold memberCount; omega
  have key : ∀ u, t0 ≤ u → DfsEntry R u →
      N * ((Finset.Ico t0 (u + 1)).filter (DfsEntry R)).card + N * dep (u + 1) ≤
        ptrWeight R (u + 1) + 2 * N * (k - unsettledCount R (u + 1)) := by
    intro u
    induction u using Nat.strong_induction_on with
    | _ u ih =>
      intro hu hP
      rw [card_filter_Ico_succ hu hP]
      by_cases hS : ((Finset.Ico t0 u).filter (DfsEntry R)).Nonempty
      · set v := ((Finset.Ico t0 u).filter (DfsEntry R)).max' hS with hv
        have hvS := Finset.max'_mem _ hS
        rw [← hv, Finset.mem_filter, Finset.mem_Ico] at hvS
        have hmax : ∀ w ∈ (Finset.Ico t0 u).filter (DfsEntry R), w ≤ v :=
          fun w hw => Finset.le_max' _ w hw
        have hIH := ih v hvS.1.2 hvS.1.1 hvS.2
        rw [filter_Ico_eq (show v + 1 ≤ u by omega) (fun w h1 h2 h3 => by
          have := hmax w (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, h2⟩, h3⟩); omega)] at hIH
        have hs := hstep (v + 1) (u + 1) (by omega) (by omega) hvS.2.2 hP.2
          (by simpa using hP.1) (fun w h1 h2 hw => by
            have := hmax w (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hw⟩)
            omega)
        exact pot_step (hNG (v + 1) (by omega) hvS.2.2) (unsettledCount_le R _) hIH hs
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        rw [hS, Finset.card_empty]
        have h0 := dfsBarrier_init R hroot hinit (by omega : t0 ≤ u + 1) hP.2
        have hs := hstep t0 (u + 1) le_rfl (by omega) h0 hP.2 (by simpa using hP.1)
          (fun w h1 h2 hw => by
            have : w ∈ (Finset.Ico t0 u).filter (DfsEntry R) :=
              Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, by omega⟩, hw⟩
            rw [hS] at this; simp at this)
        refine pot_step (hNG t0 le_rfl h0) (unsettledCount_le R _) ?_ hs
        rw [hdep0]; simp
  by_cases hE : ((Finset.Ico t0 t).filter (DfsEntry R)).Nonempty
  · set u := ((Finset.Ico t0 t).filter (DfsEntry R)).max' hE with hu
    have huE := Finset.max'_mem _ hE
    rw [← hu, Finset.mem_filter, Finset.mem_Ico] at huE
    have hk := key u huE.1.1 huE.2
    rw [filter_Ico_eq (show u + 1 ≤ t by omega) (fun w h1 h2 h3 => by
      have := Finset.le_max' _ w (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, h2⟩, h3⟩)
      rw [← hu] at this; omega)] at hk
    have hpw := ptrWeight_le R (u + 1) (dfsBarrier_bounds R hroot hinit (u + 1) (by omega) huE.2.2).2
    have h2 : 2 * N * (k - unsettledCount R (u + 1)) ≤ 2 * N * k :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    exact final_arith hN1 hNk (by
      generalize ((Finset.Ico t0 t).filter (DfsEntry R)).card = m at hk ⊢
      generalize N * dep (u + 1) = x at hk
      omega)
  · rw [Finset.not_nonempty_iff_eq_empty] at hE
    rw [hE]; simp

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
