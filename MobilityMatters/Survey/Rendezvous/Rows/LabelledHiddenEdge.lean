module

public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Assemble.GraphAgents.Delay
public import MobilityMatters.Survey.Rendezvous.Models.Assumptions.Labelled
public import MobilityMatters.Survey.Rendezvous.Rows.HiddenEdgeCover
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section

/-!
# Covers of the clique on which two labelled agents do not meet (hub task #6150)

| Source | Lean name | Status |
|---|---|---|
| [Pattanayak2026Rendezvous] Lemma 2.2 (PDF p.10): agents execute fixed words | `sync_solo` | PROVED, on covers of the clique with cyclic ports |
| Lemma 3.1 (PDF p.10): the hidden edge, over `F₂` | `exists_signing`, `exists_light_edge` | PROVED |
| Lemma 3.2 (PDF p.11), connectivity only, inside the four-sheet cover | `g4_conn` | PROVED; the diameter is NOT FORMALISED |
| Corollary 3.4 (PDF p.13): any two labels, `T < s β / 2` | `lower_any_labels` | PROVED |
| Theorem 1.2 (PDF p.4, proof §3.5), with `(T + 1)^k` for the number of sets of rounds | `lower_label_length` | PROVED |

A cover of `K_{d+1}` is given by its fibre `F` and voltages `g x y : F → F`; port `p` of a node
over `x` leads to the fibre over `x + p + 1`, and its reverse port is `d - 1 - p`. A lone agent
sees the same view at every node of every cover, so its projection to the clique (`X`) depends
on its label only, and its fibre (`fib`) is computed from that projection.

The covers, the solo runs and the hidden edge are in `Rows/HiddenEdgeCover.lean` (moved there by
hub task #6247, same names); this file keeps what reads `model_labelled`.
-/

namespace MobilityMatters.Survey.Rendezvous.Rows.HiddenEdge

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Schedule

/-! ## 1. The instances and the time at `model_labelled` -/

section cover

variable {d : ℕ} {F : Type} {N : ℕ} (g : Fin (d + 1) → Fin (d + 1) → F → F)
  (hg : ∀ x y f, g y x (g x y f) = f) (e : F × Fin (d + 1) ≃ Fin N)

/-- The instance is admitted when the labels are distinct and positive and the cover is connected. -/
theorem cinst_ok (k : ℕ) (hk : 1 ≤ k) (st : Fin k → F) (lab : Fin k → ℕ)
    (hinj : Function.Injective lab) (hpos : ∀ i, 0 < lab i) (hc : (coverG g hg e).Connected) :
    (partsOf Models.axes_labelled Models.familyGoal).arbitraryInstanceOk
      Models.axes_labelled (cinst g hg e k hk st lab) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, partsOf_graphSize_ok _ _ _, rfl,
    LabelSpaceOk.of_zero _ _ rfl⟩
  · exact hk
  · exact hinj
  · exact hpos
  · exact ⟨hk, le_rfl, fun _ => rfl⟩
  · trivial
  · exact hc
  · intro _; exact hc
  · intro _ u v huv; exact huv.symm
  · exact hk

end cover

section sync

variable {d : ℕ} {F : Type} {N : ℕ} (g : Fin (d + 1) → Fin (d + 1) → F → F)
  (hg : ∀ x y f, g y x (g x y f) = f) (e : F × Fin (d + 1) ≃ Fin N)
  (k : ℕ) (hk : 1 ≤ k) (st : Fin k → F) (lab : Fin k → ℕ)
  (p : GraphAgentProgram) (h : p.agents = (cinst g hg e k hk st lab).team)

/-- **The time on a cover**: the lifted solo runs are apart for `T` rounds, so the time at
`model_labelled` exceeds `T` or is unbounded. -/
theorem time_gt (alg : Models.model_labelled.Algo) (T : ℕ)
    (hne : ∀ t ≤ T, ∀ i j : Fin k, i ≠ j →
      (fib g (X d alg.1.program (lab i)) (st i) t, X d alg.1.program (lab i) t) ≠
        (fib g (X d alg.1.program (lab j)) (st j) t, X d alg.1.program (lab j) t)) :
    ¬ Models.model_labelled.timeBounded alg (cinst g hg e k hk st lab) ∨
      T < Models.model_labelled.time alg (cinst g hg e k hk st lab) := by
  set w := cinst g hg e k hk st lab with hw
  by_cases hb : Models.model_labelled.timeBounded alg w
  · right
    obtain ⟨hteam, t, ht⟩ : ∃ h : alg.1.program.agents = w.team, ∃ t,
        (partsOf Models.axes_labelled Models.familyGoal).TimeBoundD Models.axes_labelled
          alg.1 w h t := hb
    have hspec : (partsOf Models.axes_labelled Models.familyGoal).TimeBoundD Models.axes_labelled
        alg.1 w hteam ((partsOf Models.axes_labelled Models.familyGoal).instanceTimeD
          Models.axes_labelled alg.1 w) := by
      classical
      unfold Parts.instanceTimeD
      rw [dite_eq_left hteam, dite_eq_left ⟨t, ht⟩]
      exact Nat.find_spec (⟨t, ht⟩ : ∃ t, (partsOf Models.axes_labelled
        Models.familyGoal).TimeBoundD Models.axes_labelled alg.1 w hteam t)
    show T < (partsOf Models.axes_labelled Models.familyGoal).instanceTimeD
      Models.axes_labelled alg.1 w
    let E : Common.RelaxedExecution (graphAgentSystem w alg.1.program)
        (alg.1.program.toAlgorithm w) :=
      { conf := syncConf g hg e k hk st lab alg.1.program hteam
        sched := fun _ => Set.univ
        adv := fun _ => env0 g hg e k hk st lab alg.1.program }
    have hfs : IsFSync E.sched := fun _ => rfl
    obtain ⟨r, hr, hmeet⟩ := hspec E
      (Assemble.GraphAgentsDelay.isDelayedFSync_of_FSync hfs) rfl
      ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun hs => absurd hs (by decide),
        fun hf => absurd hf (by decide)⟩
    rw [execDelay_of_FSync E hfs, zero_add] at hr
    obtain ⟨i, j, -, -, hij, hpos⟩ := hmeet
    by_contra hlt
    exact sync_apart g hg e k hk st lab alg.1.program hteam T hne r (by omega) i j hij hpos
  · left; exact hb

end sync

/-- **A solver has two agents.** -/
theorem agents_two (alg : Models.model_labelled.Algo)
    (hsol : ∀ w, Models.model_labelled.admits alg w → Models.model_labelled.Solves alg w) :
    alg.1.program.agents = 2 := by
  have hk : 1 ≤ alg.1.program.agents := alg.1.program.hagents
  let g : Fin (2 + 1) → Fin (2 + 1) → Unit → Unit := fun _ _ f => f
  let e : Unit × Fin (2 + 1) ≃ Fin 3 := Equiv.punitProd _
  have hc : (coverG g (fun _ _ _ => rfl) e).Connected := by
    have : Nonempty (Fin 3) := ⟨0⟩
    refine ⟨fun u w => ?_⟩
    by_cases huw : u = w
    · rw [huw]
    · exact (cover_link g (fun _ _ _ => rfl) e (show u ≠ w from huw) ()).reachable
  have hS := hsol (cinst g (fun _ _ _ => rfl) e _ hk (fun _ => ()) (fun i => i.val + 1))
    ⟨rfl, cinst_ok g _ e _ hk _ _ (fun i j hij => Fin.ext (Nat.succ_injective hij))
      (fun _ => Nat.succ_pos _) hc⟩
  exact hS.2.2.2.1 rfl

/-- The smallest label of a two-agent instance. -/
theorem cinst_minLabel {d : ℕ} {F : Type} {N : ℕ} (g : Fin (d + 1) → Fin (d + 1) → F → F)
    (hg : ∀ x y f, g y x (g x y f) = f) (e : F × Fin (d + 1) ≃ Fin N) (st : Fin 2 → F)
    (lab : Fin 2 → ℕ) :
    Models.model_labelled.minLabel (cinst g hg e 2 (by norm_num) st lab) =
      min (lab 0) (lab 1) := by
  show Assemble.GraphAgentsArbitraryLabels.minLabel (cinst g hg e 2 (by norm_num) st lab) = _
  obtain ⟨i, hi⟩ := Assemble.GraphAgentsArbitraryLabels.minLabel_attained
    (cinst g hg e 2 (by norm_num) st lab)
  have h0 := Assemble.GraphAgentsArbitraryLabels.minLabel_le
    (cinst g hg e 2 (by norm_num) st lab) (0 : Fin 2)
  have h1 := Assemble.GraphAgentsArbitraryLabels.minLabel_le
    (cinst g hg e 2 (by norm_num) st lab) (1 : Fin 2)
  have e0 : ∀ i : Fin 2, (cinst g hg e 2 (by norm_num) st lab).labels i = lab i := fun _ => rfl
  rw [e0] at h0 h1
  have hi' : lab i = _ := hi
  have : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases this i with h | h <;> rw [h] at hi' <;> omega

/-! ## 2. The quartic bound -/

/-- **[Pattanayak2026Rendezvous] Corollary 3.4 (Theorem 1.1 up to a factor two in the bound)**:
for every algorithm for two agents, any two distinct positive labels and every `q ≥ 3`, there is a
connected cover of `K_q` with `4 q` nodes on which the agents, started simultaneously, do not meet
in the first `T` rounds, `2 T < |E| (|E| - (q - 1))`, `|E| = q (q - 1) / 2`. -/
theorem lower_any_labels (alg : Models.model_labelled.Algo) (hal : alg.1.program.agents = 2)
    {q : ℕ} (hq : 3 ≤ q) {la lb : ℕ} (hla : 0 < la) (hlb : 0 < lb) (hab : la ≠ lb) (T : ℕ)
    (hT : 2 * T < (edges q).card * ((edges q).card - (q - 1))) :
    ∃ w, Models.model_labelled.admits alg w ∧ Models.model_labelled.size w = 4 * q ∧
      Models.model_labelled.minLabel w = min la lb ∧
      (¬ Models.model_labelled.timeBounded alg w ∨ T < Models.model_labelled.time alg w) := by
  obtain ⟨d, rfl⟩ : ∃ d, q = d + 1 := ⟨q - 1, by omega⟩
  obtain ⟨g, hinv, e, hc, f0, f1⟩ :=
    exists_hard_cover alg.1.program (show 2 ≤ d by omega) la lb T hT
  let st : Fin 2 → Bool × ZMod 2 := fun i => if i = 0 then (false, 0) else (true, 0)
  let lab : Fin 2 → ℕ := fun i => if i = 0 then la else lb
  have dich : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  refine ⟨cinst g hinv e 2 (by norm_num) st lab,
    ⟨hal.symm, cinst_ok _ hinv e 2 _ st lab ?_ ?_ hc⟩, rfl, ?_, ?_⟩
  · intro i j hij
    rcases dich i with rfl | rfl <;> rcases dich j with rfl | rfl <;> simp_all [lab]
  · intro i
    rcases dich i with rfl | rfl <;> simp [lab, hla, hlb]
  · rw [cinst_minLabel]; simp [lab]
  · refine time_gt _ hinv e 2 (by norm_num) st lab alg T ?_
    intro t ht i j hij heq
    have h1 := congrArg (fun z => z.1.1) heq
    rcases dich i with rfl | rfl <;> rcases dich j with rfl | rfl
    · exact hij rfl
    · exact Bool.false_ne_true ((f0 t ht).symm.trans (h1.trans (f1 t ht)))
    · exact Bool.false_ne_true ((f0 t ht).symm.trans (h1.symm.trans (f1 t ht)))
    · exact hij rfl

/-! ## 3. The length of the labels ([Pattanayak2026Rendezvous] Theorem 1.2) -/

section two

variable {d : ℕ} (a : Sym2 (Fin (d + 1)))

/-- The two-sheet cover whose signing is `1` on `a` only. -/
def g2 (x y : Fin (d + 1)) (s : ZMod 2) : ZMod 2 := s + if s(x, y) = a then 1 else 0

/-- The voltages of the two-sheet cover are inverse along an edge and its reverse. -/
theorem g2_inv (x y : Fin (d + 1)) (s : ZMod 2) : g2 a y x (g2 a x y s) = s := by
  have dbl : ∀ z w : ZMod 2, z + w + w = z := by decide
  unfold g2
  rw [show s(y, x) = s(x, y) from Sym2.eq_swap, dbl]

/-- The two-sheet cover is connected. -/
theorem g2_conn {N : ℕ} (e : ZMod 2 × Fin (d + 1) ≃ Fin N) (hd : 2 ≤ d)
    (ha : a ∈ edges (d + 1)) : (coverG (g2 a) (g2_inv a) e).Connected := by
  let R (z w : ZMod 2 × Fin (d + 1)) : Prop := (coverG (g2 a) (g2_inv a) e).Reachable (e z) (e w)
  have link : ∀ x y s, x ≠ y → R (s, x) (g2 a x y s, y) := fun x y f hxy =>
    (cover_link (g2 a) (g2_inv a) e hxy f).reachable
  have flat : ∀ x y s, x ≠ y → s(x, y) ≠ a → R (s, x) (s, y) := by
    intro x y s hxy hne
    have := link x y s hxy
    unfold g2 at this
    rwa [ite_eq_right hne, add_zero] at this
  have sheet : ∀ s x y, R (s, x) (s, y) := by
    intro s x y
    by_cases hxy : x = y
    · rw [hxy]
    by_cases hne : s(x, y) = a
    · obtain ⟨w, hw⟩ : ∃ w : Fin (d + 1), w ∉ ({x, y} : Finset (Fin (d + 1))) := by
        by_contra hcon
        push Not at hcon
        have := Finset.card_le_card (fun z (_ : z ∈ (Finset.univ : Finset (Fin (d + 1)))) => hcon z)
        rw [Finset.card_univ, Fintype.card_fin] at this
        have := Finset.card_le_two (a := x) (b := y)
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      refine (flat x w s (Ne.symm hw.1) ?_).trans (flat w y s hw.2 ?_)
      · intro h
        rcases Sym2.eq_iff.1 (h.trans hne.symm) with ⟨_, h⟩ | ⟨h, _⟩
        · exact hw.2 h
        · exact hxy h
      · intro h
        rcases Sym2.eq_iff.1 (h.trans hne.symm) with ⟨h, _⟩ | ⟨h, _⟩
        · exact hw.1 h
        · exact hw.2 h
    · exact flat x y s hxy hne
  have two : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hroot : ∀ z, R (0, 0) z := by
    rintro ⟨s, x⟩
    rcases two s with rfl | rfl
    · exact sheet 0 0 x
    · induction a with
      | _ u v =>
        have huv : u ≠ v := by simpa using ha
        have := link u v 0 huv
        unfold g2 at this
        rw [ite_eq_left rfl, zero_add] at this
        exact ((sheet 0 0 u).trans this).trans (sheet 1 v x)
  have : Nonempty (Fin N) := ⟨e (0, 0)⟩
  refine ⟨fun z w => ?_⟩
  have h1 := hroot (e.symm z)
  have h2 := hroot (e.symm w)
  simp only [R, Equiv.apply_symm_apply] at h1 h2
  exact h1.symm.trans h2

/-- Two agents that traverse `a` in the same rounds stay in different sheets. -/
theorem g2_fib (ha : a ∈ edges (d + 1)) (x y : ℕ → Fin (d + 1)) (T : ℕ)
    (hxy : ∀ t < T, tr x t = a ↔ tr y t = a) (t : ℕ) (ht : t ≤ T) :
    fib (g2 a) y 1 t = fib (g2 a) x 0 t + 1 := by
  have step : ∀ (z : ℕ → Fin (d + 1)) (s : ZMod 2) (t : ℕ), fib (g2 a) z s (t + 1) =
      fib (g2 a) z s t + if tr z t = a then 1 else 0 := by
    intro z s t
    rw [fib]
    split_ifs with h1 h2 h2
    · exfalso
      rw [← h2] at ha
      unfold tr at ha
      rw [h1] at ha
      simp at ha
    · rw [add_zero]
    · exact congrArg _ (ite_eq_left h2)
    · exact congrArg _ (ite_eq_right h2)
  induction t with
  | zero => show (1 : ZMod 2) = 0 + 1; decide
  | succ t ih =>
    rw [step, step, ih (by omega)]
    simp only [hxy t (by omega)]
    ring

end two

/-- At most `(T + 1)^k` sets of at most `k` rounds among the first `T`. -/
theorem card_small_sets (T k : ℕ) :
    ((Finset.range T).powerset.filter fun S => S.card ≤ k).card ≤ (T + 1) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, Finset.card_le_one]
    intro A hA B hB
    have h1 := (Finset.mem_filter.1 hA).2
    have h2 := (Finset.mem_filter.1 hB).2
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 h1), Finset.card_eq_zero.1 (Nat.le_zero.1 h2)]
  | succ k ih =>
    have hsub : ((Finset.range T).powerset.filter fun S => S.card ≤ k + 1) ⊆
        ((Finset.range (T + 1)) ×ˢ ((Finset.range T).powerset.filter fun S => S.card ≤ k)).image
          (fun z => if z.1 = T then z.2 else insert z.1 z.2) := by
      intro S hS
      obtain ⟨hS1, hS2⟩ := Finset.mem_filter.1 hS
      rw [Finset.mem_powerset] at hS1
      rw [Finset.mem_image]
      by_cases hk : S.card ≤ k
      · refine ⟨(T, S), ?_, by simp⟩
        simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_powerset]
        exact ⟨by omega, hS1, hk⟩
      · obtain ⟨b, hb⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
        have hbT := Finset.mem_range.1 (hS1 hb)
        refine ⟨(b, S.erase b), ?_, ?_⟩
        · simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_powerset]
          refine ⟨by omega, (Finset.erase_subset _ _).trans hS1, ?_⟩
          rw [Finset.card_erase_of_mem hb]; omega
        · simp only [show b ≠ T by omega, ite_false]
          exact Finset.insert_erase hb
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_product, Finset.card_range, pow_succ, mul_comm]
    exact Nat.mul_le_mul_right _ ih

/-- **Two labels traverse a common edge in the same rounds.** -/
theorem exists_same_rounds {q : ℕ} (x : ℕ → ℕ → Fin q) (T k : ℕ)
    (hT : 2 * T < (k + 1) * (edges q).card) (Λ : Finset ℕ) (hΛ : 2 * (T + 1) ^ k < Λ.card) :
    ∃ a ∈ edges q, ∃ l ∈ Λ, ∃ m ∈ Λ, l ≠ m ∧ ∀ t < T, tr (x l) t = a ↔ tr (x m) t = a := by
  classical
  set s := (edges q).card with hs
  let Li (l : ℕ) := (edges q).filter fun a => cnt (x l) T a ≤ k
  have hlight : ∀ l, s ≤ 2 * (Li l).card := by
    intro l
    have h1 : (k + 1) * ((edges q).filter fun a => ¬ cnt (x l) T a ≤ k).card ≤ T := by
      refine le_trans ?_ (sum_cnt_le (x l) T)
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      refine le_trans (Finset.sum_le_sum fun a ha => ?_)
        (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
      have := (Finset.mem_filter.1 ha).2
      omega
    have h2 := Finset.card_filter_add_card_filter_not (s := edges q)
      (fun a => cnt (x l) T a ≤ k)
    have h3 : 2 * ((edges q).filter fun a => ¬ cnt (x l) T a ≤ k).card < s := by
      by_contra hcon
      have := Nat.mul_le_mul_left (k + 1) (not_lt.1 hcon)
      rw [Nat.mul_left_comm] at this
      omega
    show s ≤ 2 * ((edges q).filter fun a => cnt (x l) T a ≤ k).card
    omega
  obtain ⟨a, ha, hacard⟩ : ∃ a ∈ edges q,
      Λ.card ≤ 2 * (Λ.filter fun l => cnt (x l) T a ≤ k).card := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ l ∈ Λ, (Li l).card = ∑ a ∈ edges q, (Λ.filter fun l => cnt (x l) T a ≤ k).card := by
      simp only [Li, Finset.card_filter]
      exact Finset.sum_comm
    have h2 : Λ.card * s ≤ 2 * ∑ l ∈ Λ, (Li l).card := by
      rw [Finset.mul_sum, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun l _ => hlight l
    have hne : (edges q).Nonempty := Finset.card_pos.1 (by
      rcases Nat.eq_zero_or_pos s with h | h
      · rw [h] at hT; omega
      · exact h)
    have h3 : 2 * ∑ a ∈ edges q, (Λ.filter fun l => cnt (x l) T a ≤ k).card < s * Λ.card := by
      rw [Finset.mul_sum, ← smul_eq_mul s, ← Finset.sum_const]
      exact Finset.sum_lt_sum_of_nonempty hne hcon
    rw [h1] at h2
    linarith [mul_comm Λ.card s]
  have hlt : ((Finset.range T).powerset.filter fun S => S.card ≤ k).card <
      (Λ.filter fun l => cnt (x l) T a ≤ k).card := by
    have := card_small_sets T k; omega
  obtain ⟨l, hl, m, hm, hlm, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
    (f := fun l => (Finset.range T).filter fun t => tr (x l) t = a) (fun l hl => by
      exact Finset.mem_coe.2 (Finset.mem_filter.2
        ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), (Finset.mem_filter.1 hl).2⟩))
  refine ⟨a, ha, l, (Finset.mem_filter.1 hl).1, m, (Finset.mem_filter.1 hm).1, hlm, ?_⟩
  intro t ht
  have := congrArg (fun S => t ∈ S) heq
  simpa [ht] using this

/-- **[Pattanayak2026Rendezvous] Theorem 1.2**, with the count `(T + 1)^k` of the sets of rounds:
for every `q ≥ 3` and every set `Λ` of more than `2 (T + 1)^k` positive labels,
`2 T < (k + 1) q (q - 1) / 2`, some two labels of `Λ` do not meet in the first `T` rounds on a
connected two-sheet cover of `K_q`, with a simultaneous start. -/
theorem lower_label_length (alg : Models.model_labelled.Algo) (hal : alg.1.program.agents = 2)
    {q : ℕ} (hq : 3 ≤ q) (T k : ℕ) (hT : 2 * T < (k + 1) * (edges q).card) (Λ : Finset ℕ)
    (hpos : ∀ l ∈ Λ, 0 < l) (hΛ : 2 * (T + 1) ^ k < Λ.card) :
    ∃ w, ∃ l ∈ Λ, ∃ m ∈ Λ, l ≠ m ∧ Models.model_labelled.admits alg w ∧
      Models.model_labelled.size w = 2 * q ∧ Models.model_labelled.minLabel w = min l m ∧
      (¬ Models.model_labelled.timeBounded alg w ∨ T < Models.model_labelled.time alg w) := by
  obtain ⟨d, rfl⟩ : ∃ d, q = d + 1 := ⟨q - 1, by omega⟩
  obtain ⟨a, ha, l, hl, m, hm, hlm, hsame⟩ :=
    exists_same_rounds (fun l => X d alg.1.program l) T k hT Λ hΛ
  let e : ZMod 2 × Fin (d + 1) ≃ Fin (2 * (d + 1)) :=
    Fintype.equivFinOfCardEq (by simp [ZMod.card])
  let st : Fin 2 → ZMod 2 := fun i => if i = 0 then 0 else 1
  let lab : Fin 2 → ℕ := fun i => if i = 0 then l else m
  have dich : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  refine ⟨cinst (g2 a) (g2_inv a) e 2 (by norm_num) st lab, l, hl, m, hm, hlm,
    ⟨hal.symm, cinst_ok _ (g2_inv a) e 2 _ st lab ?_ ?_ (g2_conn a e (by omega) ha)⟩, rfl, ?_, ?_⟩
  · intro i j hij
    rcases dich i with rfl | rfl <;> rcases dich j with rfl | rfl <;> simp_all [lab]
  · intro i
    rcases dich i with rfl | rfl <;> simp [lab, hpos l hl, hpos m hm]
  · rw [cinst_minLabel]; simp [lab]
  · refine time_gt _ (g2_inv a) e 2 (by norm_num) st lab alg T ?_
    have f := g2_fib a ha (X d alg.1.program l) (X d alg.1.program m) T hsame
    have ne1 : ∀ z : ZMod 2, z ≠ z + 1 := by decide
    intro t ht i j hij heq
    have h1 := congrArg Prod.fst heq
    rcases dich i with rfl | rfl <;> rcases dich j with rfl | rfl
    · exact hij rfl
    · simp only [st, lab, ite_true, Fin.isValue, one_ne_zero, ite_false, f t ht] at h1
      exact ne1 _ h1
    · simp only [st, lab, ite_true, Fin.isValue, one_ne_zero, ite_false, f t ht] at h1
      exact ne1 _ h1.symm
    · exact hij rfl

end MobilityMatters.Survey.Rendezvous.Rows.HiddenEdge
