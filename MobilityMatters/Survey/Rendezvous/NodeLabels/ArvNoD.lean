module

public import MobilityMatters.Survey.Rendezvous.NodeLabels.ArvSchedule
public import MobilityMatters.Survey.Rendezvous.NodeLabels.ArvWindows
public import MobilityMatters.Survey.Rendezvous.NodeLabels.LocalColouring
public import MobilityMatters.Survey.Rendezvous.NodeLabels.RingReduction
public import MobilityMatters.Formalization.Bound.Rendezvous.NodeLabelsPaths

@[expose] public section

/-!
# Algorithm Arv-noD of [Miller2025Fast], on the line and on rings (hub task #6890)

Two anonymous agents on a labelled line or ring, which do not know their distance `D`, meet under every
delay.  Source: [Miller2025Fast] (arXiv v1), section 5: the algorithm, section 5.1, p. 36-37; Theorem
5.31, p. 62; the form for finite cycles, section 1.3, p. 5.  Contract and ruling: notes of 24 Dec 2026 on
#6890.  By the ruling on #6842 the row is booked from Miller and Pelc's algorithm, not from
`millerUpper_of_bourreauUpper`; nothing of Bourreau's algorithm is used here.

| source ([Miller2025Fast]) | Lean name | status |
|---|---|---|
| section 5.1, p. 36-37, Arv-noD | `arvPos 0` | DEFINED (deviation 1) |
| the 3-colouring of Stage 1, p. 37 | `colour`, `colour_lt`, `colour_local`, `colour_ne` | PROVED for the colour rule of `LocalColouring.lean` (deviation 1) |
| the moves depend only on the labels read | `arv_walk` | PROVED |
| Theorem 5.31, p. 62, on the infinite line, `O(D² (log* ℓ)³)`, unknown `D`, every delay | `arv_line_meets` with `σ = 0` | PROVED (deviation 1) |
| the same for our ring form | `arv_line_meets` with `σ = 1` | PROVED |
| section 1.3, p. 5, on rings, `O(min(n, D² (log* ℓ)³))` for "a slightly modified version" | `millerUpper_holds` | PROVED for our ring form `arvPos 1` (deviations 1 and 2) |
| survey row 0 | `obligation_Miller2025Fast_node_labels_paths_0` | PROVED, from `millerUpper_holds` |
| section 1.3, p. 5, on finite paths | none | NOT FORMALISED (the model has rings only) |
| section 5.1 read literally on rings (not a claim of the paper) | `arv_source_not_ring` | PROVED: no bound `O(min(n, …))` |

No theorem has an open hypothesis.  Those of `arv_line_meets` are: `σ ≤ 1` (which of the two forms),
distinct node labels, and orientations `ε, ε' = ±1`.  `D = 0` is included.  The label `0` is allowed.

## Deviations

1. **The colour rule.**  Stage 1 of the source calls `EarlyStopCV` (section 6).  Here the colour comes
   from `LocalColouring.listColour` (#6855) on the path of the nodes at multiples of `g`, with the
   colours `0, 1, 2`.  It has the two properties that the source uses: the colour depends only on the
   labels within `κ log* ℓ(v)` steps on that path, and neighbours have different colours.  The constant is
   `κ = localConst 2`.
2. **The excursions are OURS, not the paper's.**  The paper says that "a slightly modified version" of
   Arv-noD has the bound with `min(n, …)` on finite cycles, and neither describes nor proves it.  Our
   ring form `σ = 1` adds excursions "right `R`, back", `R = 3 a 4^j`, before phase 1 and once in each
   epoch (`ArvSchedule.lean`); `RingReduction.ringAlgo` then stops the run at the first repeated label
   and goes to the smallest label.  With `σ = 0` there are no excursions.

`log*` is `logStar1 = max 1 log*`; the source assumes labels larger than `1` instead (p. 36).

## The proof

The idea is the source's: one agent rests in Stage 0 while the other one searches; only if their clocks
nearly agree do the colours of phase `D` decide.  Let `2^(d-1) ≤ D < 2^d`, let `a`, `b` be the units and
`τ` the delay.

* P1: `τ` is at least the start of epoch `d + 1` of the first agent, which finds the other one asleep
  (Lemma 5.13).  In `sched_meet`.
* P2: `a = b`, `τ ≤ 4 · 2^d`: phase `D`, different colours (Lemma 5.14).  In `equal_units`.
* P3, P4: `a = b`, larger `τ`.  In `equal_units`.
* P5, P6: `a ≠ b`.  `unequal_units`, with the arithmetic of `ArvWindows.lean`.

P3 to P6 are a shorter case analysis than Lemmas 5.15 to 5.30 (approved in the ruling).  Remark: Lemmas
5.20, 5.24 and 5.26 to 5.29, p. 49-61, use epoch indices that are in general not integers and give no
rounding; we do not claim that one of them is false.
-/

namespace MobilityMatters.Survey.Rendezvous.NodeLabels.ArvNoD

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.NodeLabelledView
open MobilityMatters.Assemble.GraphAgentsArbitraryLabels
open MobilityMatters.Survey.Rendezvous.Models
open LocalColouring RingReduction

/-! ## 1. The colours and the algorithm -/

/-- Stage 1 of phase `g`: the colour of the start node `0` in a 3-colouring of the path formed by the
nodes at multiples of `g` from the start. -/
noncomputable def colour (l : ℤ → ℕ) (g : ℕ) : ℕ :=
  listColour 2 (linePower g {x | (g : ℤ) ∣ x}) l (fun _ => Finset.range 3) 0

/-- The unit `κ log* ℓ` of the agent, from the label `ℓ` of its start node. -/
def unit (l : ℤ → ℕ) : ℕ := localConst 2 * logStar1 (l 0)

/-- **Arv-noD** on the integer line: `σ = 0` is the algorithm of [Miller2025Fast], section 5.1,
`σ = 1` the ring form, with our excursions. -/
noncomputable def arvPos (σ : ℕ) (l : ℤ → ℕ) (t : ℕ) : ℤ := schedPos σ (unit l) (colour l) t

theorem localConst_pos : 1 ≤ localConst 2 := by unfold localConst; omega

theorem unit_pos (l : ℤ → ℕ) : 1 ≤ unit l := Nat.mul_pos localConst_pos (one_le_logStar1 _)

/-- The coloured graph is a path: a node has at most two neighbours. -/
theorem line_degree {g : ℕ} {S : Set ℤ} (hg : 1 ≤ g) (hS : ∀ x ∈ S, ∀ y ∈ S, (g : ℤ) ∣ x - y) (v : ℤ) :
    ((linePower g S).neighborSet v).encard ≤ (2 : ℕ) := by
  have hsub : (linePower g S).neighborSet v ⊆ {v - g, v + g} := by
    intro y hy
    obtain ⟨h1, h2, h3, h4⟩ : v ∈ S ∧ y ∈ S ∧ v ≠ y ∧ |v - y| ≤ g := hy
    obtain ⟨k, hk⟩ := hS v h1 y h2
    have hg' : (1 : ℤ) ≤ g := by exact_mod_cast hg
    rw [abs_le] at h4
    have k1 : k ≤ 1 := by by_contra h; nlinarith
    have k2 : -1 ≤ k := by by_contra h; nlinarith
    have k3 : k ≠ 0 := by rintro rfl; apply h3; linarith
    rcases (by omega : k = 1 ∨ k = -1) with rfl | rfl
    · left; linarith
    · right; show y = v + g; linarith
  refine (Set.encard_le_encard hsub).trans ((Set.encard_insert_le _ _).trans ?_)
  rw [Set.encard_singleton]
  exact one_add_one_eq_two.le

theorem line_degree_lt {g : ℕ} {S : Set ℤ} (hg : 1 ≤ g) (hS : ∀ x ∈ S, ∀ y ∈ S, (g : ℤ) ∣ x - y)
    (v : ℤ) : ((linePower g S).neighborSet v).encard < (Finset.range 3).card :=
  (line_degree hg hS v).trans_lt (by rw [Finset.card_range]; exact_mod_cast (by norm_num : 2 < 3))

/-- There are three colours. -/
theorem colour_lt (l : ℤ → ℕ) {g : ℕ} (hg : 1 ≤ g) : colour l g < 3 :=
  Finset.mem_range.1 (listColour_mem (Δ := 2) (G := linePower g {x | (g : ℤ) ∣ x}) (ℓ := l)
    (ψ := fun _ => Finset.range 3) (v := 0) (line_degree_lt hg (fun _ hx _ hy => dvd_sub hx hy) 0))

/-- The colour of phase `g` depends only on the labels within distance `g κ log* ℓ`. -/
theorem colour_local (l l' : ℤ → ℕ) (g : ℕ)
    (h : ∀ x : ℤ, |x| ≤ (g * unit l : ℕ) → l' x = l x) : colour l' g = colour l g := by
  refine listColour_line 2 (Equiv.refl ℤ) (v := 0) (fun _ _ => rfl) (fun x hx => h x ?_)
    (fun _ _ _ => Iff.rfl) (fun _ _ _ => rfl)
  rw [sub_zero] at hx
  exact_mod_cast hx

/-- An agent's coordinates on the line. -/
def lineFrame (s ε : ℤ) (hε : ε = 1 ∨ ε = -1) : ℤ ≃ ℤ where
  toFun i := s + ε * i
  invFun x := ε * (x - s)
  left_inv i := by rcases hε with rfl | rfl <;> ring
  right_inv x := by rcases hε with rfl | rfl <;> ring

/-- The colour that an agent computes is the colour of its start node on the line. -/
theorem colour_frame (l : ℤ → ℕ) (s ε : ℤ) (hε : ε = 1 ∨ ε = -1) (g : ℕ) :
    colour (fun i => l (s + ε * i)) g =
      listColour 2 (linePower g {x | (g : ℤ) ∣ x - s}) l (fun _ => Finset.range 3) s := by
  have h := listColour_line (R := g) (S := {x | (g : ℤ) ∣ x}) (S' := {x | (g : ℤ) ∣ x - s})
    (ℓ := fun i => l (s + ε * i)) (ℓ' := l) 2 (lineFrame s ε hε) (v := 0)
    (ψ := fun _ => Finset.range 3) (ψ' := fun _ => Finset.range 3)
    (fun x y => by
      show |s + ε * x - (s + ε * y)| = _
      rcases hε with rfl | rfl
      · congr 1; ring
      · rw [show s + -1 * x - (s + -1 * y) = -(x - y) by ring, abs_neg])
    (fun _ _ => rfl)
    (fun x _ _ => by
      show (g : ℤ) ∣ s + ε * x - s ↔ (g : ℤ) ∣ x
      rw [add_sub_cancel_left]
      rcases hε with rfl | rfl
      · rw [one_mul]
      · rw [neg_one_mul, dvd_neg])
    (fun _ _ _ => rfl)
  rw [show lineFrame s ε hε 0 = s by show s + ε * 0 = s; ring] at h
  exact h.symm

/-- **Two agents at distance `D` have different colours in phase `D`**, whatever their orientations. -/
theorem colour_ne (l : ℤ → ℕ) (hl : Function.Injective l) (a b ε ε' : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hε' : ε' = 1 ∨ ε' = -1) (hab : a ≠ b) :
    colour (fun i => l (a + ε * i)) (a - b).natAbs ≠
      colour (fun i => l (b + ε' * i)) (a - b).natAbs := by
  rw [colour_frame l a ε hε, colour_frame l b ε' hε']
  have hD : 1 ≤ (a - b).natAbs := by omega
  have hd : (((a - b).natAbs : ℕ) : ℤ) ∣ a - b := Int.natAbs_dvd.2 dvd_rfl
  have hS : {x : ℤ | (((a - b).natAbs : ℕ) : ℤ) ∣ x - b} = {x | (((a - b).natAbs : ℕ) : ℤ) ∣ x - a} := by
    ext x
    show _ ∣ x - b ↔ _ ∣ x - a
    rw [show x - b = (x - a) + (a - b) by ring]
    exact dvd_add_left hd
  rw [hS]
  have hdvd : ∀ x ∈ {x : ℤ | (((a - b).natAbs : ℕ) : ℤ) ∣ x - a},
      ∀ y ∈ {x : ℤ | (((a - b).natAbs : ℕ) : ℤ) ∣ x - a}, (((a - b).natAbs : ℕ) : ℤ) ∣ x - y := by
    intro x hx y hy
    have := dvd_sub (show _ ∣ x - a from hx) (show _ ∣ y - a from hy)
    rwa [sub_sub_sub_cancel_right] at this
  refine listColour_ne (line_degree hD hdvd) (fun u w h => hl.ne h.2.2.1) (line_degree_lt hD hdvd) ?_
  refine ⟨?_, ?_, hab, ?_⟩
  · show _ ∣ a - a; rw [sub_self]; exact dvd_zero _
  · have := (dvd_neg).2 hd
    rwa [neg_sub] at this
  · rw [Int.abs_eq_natAbs]

/-- Arv-noD is a walk on the labelled line whose moves depend on the labels read so far. -/
theorem arv_walk (σ : ℕ) : LineWalk (arvPos σ) where
  zero l _ := sched_zero σ _ (unit_pos l)
  step l _ t := sched_step σ _ (unit_pos l) t
  causal l l' _ _ t h := by
    have h0 := h 0 (Nat.zero_le _)
    rw [show arvPos σ l 0 = 0 from sched_zero σ _ (unit_pos l)] at h0
    unfold arvPos at h ⊢
    rw [show unit l' = unit l by unfold unit; rw [h0]]
    refine sched_online σ (colour l) (unit_pos l) (colour l') t fun g _ hv => ?_
    refine colour_local l l' g fun x hx => ?_
    obtain ⟨s, hs, rfl⟩ := hv x hx
    exact (h s hs).symm

/-- The ring form also explores: distance `m` within `80 m + 80` rounds. -/
theorem arv_explore : LineExplore (arvPos 1) 80 where
  toLineWalk := arv_walk 1
  explore l _ m := sched_explore (unit_pos l) (colour l) m

/-! ## 2. One agent rests, the other one searches -/

theorem phaseStart_cast (σ a M : ℕ) : (phaseStart σ a (2 ^ M) : ℤ) = epochT σ a (2 ^ M) :=
  phaseStart_two_pow σ M

theorem epochT_le {s a q : ℤ} (hs : s = 0 ∨ s = 1) (ha : 0 ≤ a) (hq : 0 ≤ q) :
    epochT s a q ≤ a * (50 + 8 * s) * q ^ 2 := by
  have : 0 ≤ a * q := mul_nonneg ha hq
  unfold epochT; rcases hs with rfl | rfl <;> nlinarith

theorem searchT_nonneg {s a q : ℤ} (hs : s = 0 ∨ s = 1) (ha : 0 ≤ a) (hq : 1 ≤ q) :
    0 ≤ searchT s a q := by
  have h1 : a ≤ a * q := by nlinarith
  have h2 : 0 ≤ a * q ^ 2 := by positivity
  unfold searchT epochT; rcases hs with rfl | rfl <;> nlinarith

/-- **A window**: the agent with the unit `r` wakes in round `wr` and rests in Stage 0 of phase `g`;
the one with the unit `q` wakes in round `ws`, and round `u` of its clock is the start of that rest.
If `u` is good for epoch `M + 1` and the rest is long enough, the second agent visits the node `ζ`
during the rest. -/
theorem window {σ r q g M wr ws : ℕ} {u ζ : ℤ} (cr cq : ℕ → ℕ) (hσ : (σ : ℤ) = 0 ∨ (σ : ℤ) = 1)
    (hr : 1 ≤ r) (hq : 1 ≤ q) (hg : 1 ≤ g)
    (h0 : (ws : ℤ) + u = wr + phaseStart σ r g) (hG : Good σ q M u)
    (hlen : 88 * q * 2 ^ M ≤ 36 * 2 ^ ep g * r) (hζ : |ζ| ≤ (2 ^ M : ℕ)) :
    ∃ t ≤ wr + phaseStart σ r g + 36 * 2 ^ ep g * r,
      schedPos σ r cr (t - wr) = 0 ∧ schedPos σ q cq (t - ws) = ζ := by
  obtain ⟨h1, h2⟩ := hG
  have hu : 0 ≤ u := (searchT_nonneg hσ (by omega) (one_le_pow₀ (by norm_num))).trans h1
  obtain ⟨u, rfl⟩ := Int.eq_ofNat_of_zero_le hu
  obtain ⟨s, hs1, hs2, hs⟩ := sched_search σ cq hq (M := M) (u := u) hζ (by
      unfold searchT at h1
      rw [← phaseStart_cast] at h1
      have h4 : (4 : ℤ) ^ M = (2 ^ M) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      zify; rw [h4]; linarith) (by
      rw [show (2 : ℤ) * 2 ^ M = 2 ^ (M + 1) by rw [pow_succ]; ring, ← phaseStart_cast] at h2
      exact_mod_cast h2)
  refine ⟨s + ws, by omega, ?_, by rw [Nat.add_sub_cancel]; exact hs⟩
  rw [show s + ws - wr = phaseStart σ r g + (s - u) by omega]
  exact sched_rest σ cr hr hg (by omega)

/-! ## 3. Different units: the cases P5 and P6 -/

/-- The time of case P5: `x = 2^d`, `y < 2 q`. -/
theorem fast_time_bound {s κ p q x y w E t : ℤ} (hs : s = 0 ∨ s = 1) (hκ : 0 ≤ κ) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hpq : p ≤ q) (hx : 2 ≤ x) (hy : 4 ≤ y) (hyq : y ≤ 2 * q)
    (hw : w ≤ 58 * (κ * q ^ 3 * x ^ 2)) (hE : E ≤ κ * p * (50 + 8 * s) * (x * y) ^ 2)
    (ht : t ≤ w + E + 36 * (x * y * 2) * (κ * p)) : t ≤ 7000 * (κ * q ^ 3 * x ^ 2) := by
  have h4 : (x * y) ^ 2 ≤ 4 * (q ^ 2 * x ^ 2) := by
    have : y ^ 2 ≤ (2 * q) ^ 2 := pow_le_pow_left₀ (by linarith) hyq 2
    have := mul_le_mul_of_nonneg_left this (sq_nonneg x)
    linarith [mul_pow x y 2, mul_pow 2 q 2]
  have h1 : 1 ≤ x * y := by nlinarith
  have h5 : x * y ≤ (x * y) ^ 2 := le_self_pow₀ h1 (by norm_num)
  have h0 : 0 ≤ κ * p := mul_nonneg hκ hp
  have h6 : κ * p * (x * y) ^ 2 ≤ κ * q * (4 * (q ^ 2 * x ^ 2)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hpq hκ) h4 (by positivity) (mul_nonneg hκ hq)
  have h7 := mul_le_mul_of_nonneg_left h5 h0
  have h8 : κ * q * (4 * (q ^ 2 * x ^ 2)) = 4 * (κ * q ^ 3 * x ^ 2) := by ring
  have h9 : 0 ≤ κ * p * (x * y) ^ 2 := mul_nonneg h0 (sq_nonneg _)
  have h10 : κ * p * (50 + 8 * s) * (x * y) ^ 2 ≤ 58 * (κ * p * (x * y) ^ 2) := by
    rcases hs with h | h <;> rw [h] <;> linarith
  linarith

theorem gapT_le {s b x : ℤ} (hs : s = 0 ∨ s = 1) (hb : 0 ≤ b) (hx : 2 ≤ x) :
    gapT s b x ≤ 2722 * (b * x ^ 2) ∧ 0 ≤ gapT s b x := by
  have h1 : 0 ≤ b * x := mul_nonneg hb (by linarith)
  have h2 : b * x ≤ b * x ^ 2 := mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith) (by norm_num)) hb
  unfold gapT
  rcases hs with rfl | rfl <;> constructor <;> linarith

/-- The time of case P6: `b = κ q`, `x = 2^d`, `B = κ q³ x²`. -/
theorem slow_time_bound {s b x B w E G P t : ℤ} (hs : s = 0 ∨ s = 1) (hb : 0 ≤ b) (hx : 2 ≤ x)
    (hB : b * x ^ 2 ≤ B) (hw : w ≤ 58 * B) (hE : E ≤ b * (50 + 8 * s) * (8 * x) ^ 2)
    (hG : G ≤ 2722 * (b * x ^ 2)) (hP : P ≤ E + G) (ht : t ≤ w + P + 36 * (16 * x) * b) :
    t ≤ 7000 * B := by
  have h2 : b * (2 * x) ≤ b * x ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hb
  have h3 : 0 ≤ b * x ^ 2 := by positivity
  have h4 : b * (50 + 8 * s) * (8 * x) ^ 2 ≤ 3712 * (b * x ^ 2) := by
    rcases hs with rfl | rfl <;> linarith
  linarith

/-- The time of case P4: `x = 2^d`. -/
theorem same_time_bound {s a x E t : ℤ} (hs : s = 0 ∨ s = 1) (ha : 0 ≤ a) (hx : 2 ≤ x)
    (hE : E ≤ a * (50 + 8 * s) * (2 * x) ^ 2) (ht : t ≤ E + 36 * (2 * x * 2) * a) :
    t ≤ 7000 * (a * x ^ 2) := by
  have h2 : a * (2 * x) ≤ a * x ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) ha
  have h3 : 0 ≤ a * x ^ 2 := by positivity
  have h4 : a * (50 + 8 * s) * (2 * x) ^ 2 ≤ 232 * (a * x ^ 2) := by
    rcases hs with rfl | rfl <;> linarith
  linarith

/-- Two agents with the units `κ p < κ q`, awake from the rounds `wf` and `ws`: in some round one of
them is at its start node and the other one at the given node at distance `D < 2^d`. -/
theorem unequal_units {σ κ p q d wf ws : ℕ} {ζf ζs : ℤ} (cf cs : ℕ → ℕ)
    (hσ : (σ : ℤ) = 0 ∨ (σ : ℤ) = 1) (hκ : 1 ≤ κ) (hp : 1 ≤ p) (hpq : p < q) (hd : 1 ≤ d)
    (hf : |ζf| ≤ (2 ^ d : ℕ)) (hs : |ζs| ≤ (2 ^ d : ℕ))
    (hwf : (wf : ℤ) ≤ κ * q * (50 + 8 * σ) * (2 ^ d) ^ 2)
    (hws : (ws : ℤ) ≤ κ * q * (50 + 8 * σ) * (2 ^ d) ^ 2) :
    ∃ t : ℕ, (t : ℤ) ≤ 7000 * (κ * q ^ 3 * (2 ^ d) ^ 2) ∧
      ((schedPos σ (κ * p) cf (t - wf) = 0 ∧ schedPos σ (κ * q) cs (t - ws) = ζs) ∨
        (schedPos σ (κ * p) cf (t - wf) = ζf ∧ schedPos σ (κ * q) cs (t - ws) = 0)) := by
  have hx : (2 : ℤ) ≤ 2 ^ d := by
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
  have ha : 1 ≤ κ * p := Nat.mul_pos hκ hp
  have hb : 1 ≤ κ * q := Nat.mul_pos hκ (by omega)
  have hκ' : (1 : ℤ) ≤ κ := by exact_mod_cast hκ
  have hq' : (1 : ℤ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hpq' : (p : ℤ) + 1 ≤ q := by exact_mod_cast hpq
  have hab : (κ : ℤ) * p + κ ≤ κ * q := by nlinarith
  have hq3 : (q : ℤ) ≤ q ^ 3 := le_self_pow₀ hq' (by norm_num)
  have hb3 : (κ : ℤ) * q * (2 ^ d) ^ 2 ≤ κ * q ^ 3 * (2 ^ d) ^ 2 := by gcongr
  have hW : (κ : ℤ) * q * (50 + 8 * σ) * (2 ^ d) ^ 2 ≤ 58 * (κ * q ^ 3 * (2 ^ d) ^ 2) := by
    have : (0 : ℤ) ≤ κ * q * (2 ^ d) ^ 2 := by positivity
    rcases hσ with h | h <;> rw [h] <;> nlinarith
  have hwf0 : (0 : ℤ) ≤ wf := by positivity
  have hws0 : (0 : ℤ) ≤ ws := by positivity
  by_cases h58 : 5 * (κ * q) ≤ 8 * (κ * p)
  · -- P5: the fast agent rests
    have h58' : 5 * q ≤ 8 * p := by
      by_contra h
      have := Nat.mul_lt_mul_of_pos_left (not_le.1 h) hκ
      nlinarith
    have hq3' : 3 ≤ q := by omega
    have hy1 := Nat.le_pow_clog (show 1 < 2 by omega) q
    have hy2 := Nat.pow_pred_clog_lt_self (show 1 < 2 by omega) (show 1 < q by omega)
    obtain ⟨c, hc⟩ : ∃ c, Nat.clog 2 q = c + 2 := by
      have h2 : ¬ Nat.clog 2 q ≤ 1 := fun h => by
        have : 2 ^ Nat.clog 2 q ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) h
        omega
      exact ⟨Nat.clog 2 q - 2, by omega⟩
    rw [hc] at hy1 hy2
    rw [show (c + 2).pred = c + 1 from rfl] at hy2
    have hy4 : (4 : ℤ) ≤ 2 ^ (c + 2) := by
      have : (1 : ℤ) ≤ 2 ^ c := one_le_pow₀ (by norm_num)
      rw [pow_add]; linarith
    have hyq : (2 : ℤ) ^ (c + 2) ≤ 2 * q := by
      have : (2 : ℤ) ^ (c + 1) < q := by exact_mod_cast hy2
      rw [pow_succ]; linarith
    have hG := fast_rest_window (s := σ) (a := (κ * p : ℕ)) (b := (κ * q : ℕ)) (κ := κ) (L := q)
      (x := 2 ^ d) (y := 2 ^ (c + 2)) (q := 2 ^ (d + c + 1)) (δ := (wf : ℤ) - ws) hσ hκ'
      (by exact_mod_cast ha) (by push_cast; exact hab) (by push_cast; ring) (by exact_mod_cast h58)
      (by exact_mod_cast hy1) hy4 hx (by rw [← pow_add, ← pow_succ']; congr 1)
      (by rw [abs_le]; push_cast; constructor <;> linarith)
    have hg : 1 ≤ 2 ^ (d + c + 2) := Nat.one_le_two_pow
    have he : ep (2 ^ (d + c + 2)) = d + c + 3 := ep_eq le_rfl (Nat.pow_lt_pow_right (by omega) (by omega))
    have h2g : (2 : ℤ) * 2 ^ (d + c + 1) = 2 ^ (d + c + 2) := by rw [pow_succ _ (d + c + 1)]; ring
    obtain ⟨t, ht, h1, h2⟩ := window (σ := σ) (r := κ * p) (q := κ * q) (g := 2 ^ (d + c + 2))
      (M := d + c + 1) (wr := wf) (ws := ws)
      (u := epochT σ (κ * p : ℕ) (2 * 2 ^ (d + c + 1)) + ((wf : ℤ) - ws)) cf cs hσ ha hb hg
      (by rw [phaseStart_cast, h2g]; ring) hG
      (by rw [he, show 2 ^ (d + c + 3) = 4 * 2 ^ (d + c + 1) by rw [pow_succ, pow_succ]; ring]
          nlinarith [Nat.mul_le_mul_right (2 ^ (d + c + 1)) h58])
      (hs.trans (by exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)))
    refine ⟨t, ?_, Or.inl ⟨h1, h2⟩⟩
    have hp0 : (0 : ℤ) ≤ p := by positivity
    have ht' : (t : ℤ) ≤ wf + epochT σ (κ * p : ℕ) (2 ^ (d + c + 2)) + 36 * 2 ^ (d + c + 3) * (κ * p) := by
      rw [← phaseStart_cast, ← he]; exact_mod_cast ht
    have h3 := epochT_le (s := σ) (a := (κ * p : ℕ)) (q := 2 ^ (d + c + 2)) hσ (by positivity) (by positivity)
    have hX : (2 : ℤ) ^ (d + c + 2) = 2 ^ d * 2 ^ (c + 2) := by rw [← pow_add, add_assoc]
    rw [pow_succ _ (d + c + 2)] at ht'
    rw [hX] at h3 ht'
    push_cast at h3 ht'
    exact fast_time_bound hσ (by linarith) hp0 (by linarith) (by linarith) hx hy4 hyq
      (hwf.trans hW) h3 (by linarith)
  · -- P6: the slow agent rests
    have h58' : (8 : ℤ) * (κ * p : ℕ) ≤ 5 * (κ * q : ℕ) := by exact_mod_cast (not_le.1 h58).le
    obtain ⟨M, hM, hlen, hG⟩ := slow_rest_window (s := σ) (a := (κ * p : ℕ)) (b := (κ * q : ℕ))
      (x := 2 ^ d) (δ := (ws : ℤ) - wf) hσ (by exact_mod_cast ha) h58' hx
      (by rw [abs_le]; push_cast; constructor <;> linarith) rfl
    have h8 : (8 : ℤ) * 2 ^ d = 2 ^ (d + 3) := by rw [pow_add]; ring
    have hdp : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have h8' : 2 ^ (d + 3) = 8 * 2 ^ d := by rw [pow_add]; ring
    have h16 : 2 ^ (d + 3 + 1) = 16 * 2 ^ d := by rw [pow_succ, h8']; ring
    have hE : (phaseStart σ (κ * q) (2 ^ (d + 3)) : ℤ) = epochT σ (κ * q : ℕ) (8 * 2 ^ d) := by
      rw [h8, phaseStart_cast]
    have hE' : (phaseStart σ (κ * q) (2 ^ (d + 3) + 2 ^ d) : ℤ) =
        epochT σ (κ * q : ℕ) (8 * 2 ^ d) + gapT σ (κ * q : ℕ) (2 ^ d) := by
      rw [phaseStart_epoch σ (d + 3) (2 ^ d) hdp (by omega), hE]
      have h4 : (4 : ℤ) ^ (d + 3) = 64 * (2 ^ d) ^ 2 := by
        rw [pow_add, ← pow_mul, mul_comm d 2, pow_mul]; norm_num; ring
      rw [h4, ← h8]; unfold gapT; push_cast; ring
    have hle := epochT_le (s := σ) (a := (κ * q : ℕ)) (q := 8 * 2 ^ d) hσ (by positivity) (by positivity)
    have hgap : gapT σ (κ * q : ℕ) (2 ^ d) ≤ 2722 * (κ * q * (2 ^ d) ^ 2) ∧
        0 ≤ gapT σ (κ * q : ℕ) (2 ^ d) := by
      have := gapT_le (s := σ) (b := (κ * q : ℕ)) (x := 2 ^ d) hσ (by positivity) hx
      rw [Nat.cast_mul] at this ⊢
      exact this
    -- both rests are in epoch `d + 4`
    have key : ∀ g u, 2 ^ (d + 3) ≤ g → g < 2 ^ (d + 3 + 1) → Good σ (κ * p : ℕ) M u →
        (wf : ℤ) + u = ws + phaseStart σ (κ * q) g →
        (phaseStart σ (κ * q) g : ℤ) ≤ epochT σ (κ * q : ℕ) (8 * 2 ^ d) + gapT σ (κ * q : ℕ) (2 ^ d) →
        ∃ t : ℕ, (t : ℤ) ≤ 7000 * (κ * q ^ 3 * (2 ^ d) ^ 2) ∧
          (schedPos σ (κ * p) cf (t - wf) = ζf ∧ schedPos σ (κ * q) cs (t - ws) = 0) := by
      intro g u hg1 hg2 hG hu hle'
      have he : ep g = d + 3 + 1 := ep_eq hg1 hg2
      obtain ⟨t, ht, h1, h2⟩ := window (σ := σ) (r := κ * q) (q := κ * p) (g := g) (M := M)
        (wr := ws) (ws := wf) (u := u) cs cf hσ hb ha (by omega) hu hG
        (by
          rw [he, h16]; zify; push_cast at hlen
          have e : (36 : ℤ) * (16 * 2 ^ d) * (κ * q) = 576 * (κ * q) * 2 ^ d := by ring
          rw [e]; exact hlen)
        (hf.trans (by exact_mod_cast Nat.pow_le_pow_right (by omega) hM))
      refine ⟨t, ?_, h2, h1⟩
      rw [he, h16] at ht
      have ht' : (t : ℤ) ≤ ws + phaseStart σ (κ * q) g + 36 * (16 * 2 ^ d) * (κ * q) := by
        exact_mod_cast ht
      rw [Nat.cast_mul] at hle hle' hgap
      exact slow_time_bound hσ (by positivity) hx hb3 (hws.trans hW) hle hgap.1 hle' ht'
    rcases hG with hG | hG
    · obtain ⟨t, ht, h⟩ := key (2 ^ (d + 3)) _ le_rfl (by omega) hG (by rw [hE]; ring)
        (by rw [hE]; linarith [hgap.2])
      exact ⟨t, ht, Or.inr h⟩
    · obtain ⟨t, ht, h⟩ := key (2 ^ (d + 3) + 2 ^ d) _ (by omega) (by omega) hG (by rw [hE']; ring)
        hE'.le
      exact ⟨t, ht, Or.inr h⟩

/-! ## 4. Equal units: the cases P2, P3 and P4 -/

/-- Two different colours give a search block of one agent next to two rest blocks of the other. -/
theorem searches_differ : ∀ c < 3, ∀ c' < 3, c ≠ c' → ∃ i < 9, 1 ≤ i ∧ searches c i = true ∧
    searches c' i = false ∧ searches c' (i - 1) = false := by decide

/-- Two agents with the same unit `a`; the second one wakes `τ` rounds later, before the first one
starts epoch `d + 1`.  In phase `D` they have different colours. -/
theorem equal_units {σ a D d τ : ℕ} {ζ ζ' : ℤ} (c c' : ℕ → ℕ) (hσ : (σ : ℤ) = 0 ∨ (σ : ℤ) = 1)
    (ha : 1 ≤ a) (hd : 1 ≤ d) (hD1 : 2 ^ (d - 1) ≤ D) (hD2 : D < 2 ^ d) (hc : c D < 3) (hc' : c' D < 3)
    (hne : c D ≠ c' D) (hζ : |ζ| ≤ D) (hζ' : |ζ'| ≤ D) (hτ : τ ≤ phaseStart σ a (2 ^ d)) :
    ∃ t : ℕ, (t : ℤ) ≤ 7000 * (a * (2 ^ d) ^ 2) ∧
      ((schedPos σ a c t = ζ ∧ schedPos σ a c' (t - τ) = 0) ∨
        (schedPos σ a c t = 0 ∧ schedPos σ a c' (t - τ) = ζ')) := by
  have hx : (2 : ℤ) ≤ 2 ^ d := by
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
  have ha' : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have h2d : 2 ^ d = 2 * 2 ^ (d - 1) := by rw [← pow_succ']; congr 1; omega
  have hD : 1 ≤ D := by have : 0 < 2 ^ (d - 1) := by positivity
                        omega
  have hDz : ((D : ℕ) : ℤ) ≤ (2 ^ d : ℕ) := by exact_mod_cast hD2.le
  have hE := phaseStart_cast σ a d
  have hE2 := epochT_le (s := σ) (a := a) (q := 2 ^ d) hσ (by positivity) (by positivity)
  have hax : 2 * ((a : ℤ) * 2 ^ d) ≤ a * (2 ^ d) ^ 2 := by nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ a) (by nlinarith : (0 : ℤ) ≤ (2 ^ d) ^ 2 - 2 * 2 ^ d)]
  have hxa : (2 : ℤ) ^ d ≤ a * 2 ^ d := by nlinarith
  have hax0 : (0 : ℤ) ≤ a * (2 ^ d) ^ 2 := by positivity
  have hW : (phaseStart σ a (2 ^ d) : ℤ) ≤ 58 * (a * (2 ^ d) ^ 2) := by
    rw [hE]; refine hE2.trans ?_
    rcases hσ with h | h <;> rw [h] <;> nlinarith
  by_cases h1 : τ ≤ 4 * 2 ^ d
  · -- P2: phase `D`
    have he : ep D = d := by
      have := ep_eq hD1 (show D < 2 ^ (d - 1 + 1) by rwa [show d - 1 + 1 = d by omega])
      omega
    obtain ⟨i, hi9, hi1, s1, s2, s3⟩ := searches_differ _ hc _ hc' hne
    obtain ⟨v, hv, hz⟩ := LineSchedule.zwalk_cover (2 ^ d) ζ (hζ.trans hDz)
    have hA := sched_block σ c ha hD (k := i) (v := v) (by omega) (by rw [he]; omega)
    rw [Nat.mod_eq_of_lt hi9, ite_eq_left s1, he, hz] at hA
    have hprev : (i - 1) * (4 * 2 ^ d) + 4 * 2 ^ d = i * (4 * 2 ^ d) := by
      rw [← Nat.succ_mul]; congr 1; omega
    refine ⟨phaseStart σ a D + (stage2 σ a D + (i * (4 * 2 ^ d) + v)), ?_, Or.inl ⟨hA, ?_⟩⟩
    · have hnext : phaseStart σ a (D + 1) = phaseStart σ a D + phaseLen σ a D := rfl
      have hm := phaseStart_mono (a := a) σ (show D + 1 ≤ 2 ^ d by omega)
      rw [hnext, phaseLen_eq σ a hD, he] at hm
      have : (i + 1) * (4 * 2 ^ d) ≤ 9 * a * (4 * 2 ^ d) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at this
      have : phaseStart σ a D + (stage2 σ a D + (i * (4 * 2 ^ d) + v)) ≤ phaseStart σ a (2 ^ d) := by omega
      have : ((phaseStart σ a D + (stage2 σ a D + (i * (4 * 2 ^ d) + v)) : ℕ) : ℤ) ≤
        phaseStart σ a (2 ^ d) := by exact_mod_cast this
      linarith
    · rcases Nat.lt_or_ge v τ with h | h
      · have hB := sched_block σ c' ha hD (k := i - 1) (v := 4 * 2 ^ d + v - τ) (by omega)
          (by rw [he]; omega)
        rw [Nat.mod_eq_of_lt (by omega), s3, he] at hB
        rw [show phaseStart σ a D + (stage2 σ a D + (i * (4 * 2 ^ d) + v)) - τ =
          phaseStart σ a D + (stage2 σ a D + ((i - 1) * (4 * 2 ^ d) + (4 * 2 ^ d + v - τ))) by omega, hB]
        simp
      · have hB := sched_block σ c' ha hD (k := i) (v := v - τ) (by omega) (by rw [he]; omega)
        rw [Nat.mod_eq_of_lt hi9, s2, he] at hB
        rw [show phaseStart σ a D + (stage2 σ a D + (i * (4 * 2 ^ d) + v)) - τ =
          phaseStart σ a D + (stage2 σ a D + (i * (4 * 2 ^ d) + (v - τ))) by omega, hB]
        simp
  have hg : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hep : ep (2 ^ d) = d + 1 := ep_eq le_rfl (Nat.pow_lt_pow_right (by omega) (by omega))
  by_cases h2 : τ ≤ 72 * a * 2 ^ d
  · -- P3: the last block of epoch `d` of the second agent
    have h1d : 1 ≤ 2 ^ d - 1 := by
      have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
      omega
    have he : ep (2 ^ d - 1) = d := by
      have := ep_eq (M := d - 1) (g := 2 ^ d - 1) (by omega) (by rw [show d - 1 + 1 = d by omega]; omega)
      omega
    obtain ⟨s, hs1, hs2, hs⟩ := sched_tail σ c' ha h1d (z := ζ') (by rw [he]; exact hζ'.trans hDz)
    rw [he, show 2 ^ d - 1 + 1 = 2 ^ d by omega] at hs1
    rw [show 2 ^ d - 1 + 1 = 2 ^ d by omega] at hs2
    refine ⟨s + τ, ?_, Or.inr ⟨?_, by rw [Nat.add_sub_cancel]; exact hs⟩⟩
    · have : ((s + τ : ℕ) : ℤ) ≤ phaseStart σ a (2 ^ d) + 72 * (a * 2 ^ d) := by
        have : s + τ ≤ phaseStart σ a (2 ^ d) + 72 * a * 2 ^ d := by omega
        rw [← mul_assoc]; exact_mod_cast this
      linarith
    · rw [show s + τ = phaseStart σ a (2 ^ d) + (s + τ - phaseStart σ a (2 ^ d)) by omega]
      refine sched_rest σ c ha hg ?_
      rw [hep, pow_succ, show 36 * (2 ^ d * 2) * a = 72 * a * 2 ^ d by ring]
      omega
  · -- P4: the first agent rests at the start of epoch `d + 2`
    have h2' : (72 : ℤ) * a * 2 ^ d ≤ τ := by exact_mod_cast (not_le.1 h2).le
    have hG := same_window (s := σ) (a := a) (x := 2 ^ d) (τ := τ) hσ ha' hx h2'
      ((show (τ : ℤ) ≤ phaseStart σ a (2 ^ d) by exact_mod_cast hτ).trans (hE.le.trans hE2))
    have he : ep (2 ^ (d + 1)) = d + 1 + 1 := ep_eq le_rfl (Nat.pow_lt_pow_right (by omega) (by omega))
    have h2x : (2 : ℤ) * 2 ^ d = 2 ^ (d + 1) := by rw [pow_succ]; ring
    obtain ⟨t, ht, e1, e2⟩ := window (σ := σ) (r := a) (q := a) (g := 2 ^ (d + 1)) (M := d) (wr := 0)
      (ws := τ) (u := epochT σ a (2 * 2 ^ d) - τ) c c' hσ ha ha Nat.one_le_two_pow
      (by rw [phaseStart_cast, h2x]; push_cast; ring) hG
      (by rw [he, pow_succ, pow_succ]; nlinarith [Nat.zero_le (a * 2 ^ d)]) (hζ'.trans hDz)
    refine ⟨t, ?_, Or.inr ⟨e1, e2⟩⟩
    have h3 := epochT_le (s := σ) (a := a) (q := 2 ^ (d + 1)) hσ (by positivity) (by positivity)
    rw [he, zero_add] at ht
    have ht' : (t : ℤ) ≤ epochT σ a (2 ^ (d + 1)) + 36 * 2 ^ (d + 1 + 1) * a := by
      rw [← phaseStart_cast]; exact_mod_cast ht
    rw [pow_succ _ (d + 1)] at ht'
    rw [← h2x] at h3 ht'
    exact same_time_bound hσ (by linarith) hx h3 ht'

/-! ## 5. Theorem 5.31 on the line -/

/-- All cases together, on schedules: the first agent has the unit `κ p`, the second one, which wakes
`τ` rounds later, the unit `κ q`. -/
theorem sched_meet {σ κ p q D τ : ℕ} {ζ ζ' : ℤ} (c c' : ℕ → ℕ) (hσ : σ ≤ 1) (hκ : 1 ≤ κ) (hp : 1 ≤ p)
    (hq : 1 ≤ q) (hD : 1 ≤ D) (hc : c D < 3) (hc' : c' D < 3) (hne : c D ≠ c' D) (hζ : |ζ| ≤ D)
    (hζ' : |ζ'| ≤ D) : ∃ t ≤ 28000 * κ * (D ^ 2 * max p q ^ 3),
      (schedPos σ (κ * p) c t = ζ ∧ schedPos σ (κ * q) c' (t - τ) = 0) ∨
        (schedPos σ (κ * p) c t = 0 ∧ schedPos σ (κ * q) c' (t - τ) = ζ') := by
  have hσ' : (σ : ℤ) = 0 ∨ (σ : ℤ) = 1 := by omega
  obtain ⟨d, hd, hD1, hD2⟩ : ∃ d, 1 ≤ d ∧ 2 ^ (d - 1) ≤ D ∧ D < 2 ^ d :=
    ⟨Nat.log 2 D + 1, by omega, Nat.pow_log_le_self 2 (by omega),
      Nat.lt_pow_succ_log_self (by omega) D⟩
  have h2d : 2 ^ d = 2 * 2 ^ (d - 1) := by rw [← pow_succ']; congr 1; omega
  have hDz : ((D : ℕ) : ℤ) ≤ (2 ^ d : ℕ) := by exact_mod_cast hD2.le
  have ha : 1 ≤ κ * p := Nat.mul_pos hκ hp
  have hb : 1 ≤ κ * q := Nat.mul_pos hκ hq
  set m := max p q with hm
  have hm1 : 1 ≤ m := hp.trans (le_max_left _ _)
  have hm3 : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  -- it is enough to bound `t` by `7000 κ m³ (2^d)²`
  suffices H : ∃ t : ℕ, (t : ℤ) ≤ 7000 * (κ * m ^ 3 * (2 ^ d) ^ 2) ∧
      ((schedPos σ (κ * p) c t = ζ ∧ schedPos σ (κ * q) c' (t - τ) = 0) ∨
        (schedPos σ (κ * p) c t = 0 ∧ schedPos σ (κ * q) c' (t - τ) = ζ')) by
    obtain ⟨t, ht, h⟩ := H
    refine ⟨t, ?_, h⟩
    have ht' : t ≤ 7000 * (κ * m ^ 3 * (2 ^ d) ^ 2) := by exact_mod_cast ht
    refine ht'.trans ?_
    have h4 : (2 ^ d) ^ 2 ≤ 4 * D ^ 2 := by
      have : (2 ^ d) ^ 2 ≤ (2 * D) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      linarith [mul_pow 2 D 2]
    calc 7000 * (κ * m ^ 3 * (2 ^ d) ^ 2) ≤ 7000 * (κ * m ^ 3 * (4 * D ^ 2)) := by gcongr
      _ = _ := by ring
  have hE := phaseStart_cast σ (κ * p) d
  have hE2 := epochT_le (s := σ) (a := (κ * p : ℕ)) (q := 2 ^ d) hσ' (by positivity) (by positivity)
  have hW : (phaseStart σ (κ * p) (2 ^ d) : ℤ) ≤ κ * m * (50 + 8 * σ) * (2 ^ d) ^ 2 := by
    rw [hE]; refine hE2.trans ?_
    push_cast
    have : (p : ℤ) ≤ m := by exact_mod_cast le_max_left p q
    gcongr
  have hmb : (κ : ℤ) * m * (2 ^ d) ^ 2 ≤ κ * m ^ 3 * (2 ^ d) ^ 2 := by
    have : (m : ℤ) ≤ m ^ 3 := by exact_mod_cast hm3
    gcongr
  have h0 : (0 : ℤ) ≤ κ * m * (2 ^ d) ^ 2 := by positivity
  rcases Nat.lt_or_ge τ (phaseStart σ (κ * p) (2 ^ d)) with hτ | hτ
  · have hτ' : (τ : ℤ) ≤ κ * m * (50 + 8 * σ) * (2 ^ d) ^ 2 :=
      le_trans (by exact_mod_cast hτ.le) hW
    have hz0 : ((0 : ℕ) : ℤ) ≤ κ * m * (50 + 8 * σ) * (2 ^ d) ^ 2 := by push_cast; positivity
    rcases lt_trichotomy p q with h | h | h
    · rw [show m = q by omega] at hτ' hz0 ⊢
      obtain ⟨t, ht, H⟩ := unequal_units (wf := 0) (ws := τ) (ζf := ζ) (ζs := ζ') c c' hσ' hκ hp h hd
        (hζ.trans hDz) (hζ'.trans hDz) hz0 hτ'
      exact ⟨t, ht, H.symm⟩
    · subst h
      obtain ⟨t, ht, H⟩ := equal_units c c' hσ' ha hd hD1 hD2 hc hc' hne hζ hζ' hτ.le
      refine ⟨t, ht.trans ?_, H⟩
      rw [show m = p by omega] at hmb ⊢
      push_cast; linarith
    · rw [show m = p by omega] at hτ' hz0 ⊢
      obtain ⟨t, ht, H⟩ := unequal_units (wf := τ) (ws := 0) (ζf := ζ') (ζs := ζ) c' c hσ' hκ hq h hd
        (hζ'.trans hDz) (hζ.trans hDz) hτ' hz0
      exact ⟨t, ht, H.imp And.symm And.symm⟩
  · -- P1: the second agent still sleeps at the end of epoch `d` of the first one
    have h1d : 1 ≤ 2 ^ d - 1 := by
      have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
      omega
    have he : ep (2 ^ d - 1) = d := by
      have := ep_eq (M := d - 1) (g := 2 ^ d - 1) (by omega) (by rw [show d - 1 + 1 = d by omega]; omega)
      omega
    obtain ⟨s, -, hs2, hs⟩ := sched_tail σ c ha h1d (z := ζ) (by rw [he]; exact hζ.trans hDz)
    rw [show 2 ^ d - 1 + 1 = 2 ^ d by omega] at hs2
    refine ⟨s, ?_, Or.inl ⟨hs, by rw [show s - τ = 0 by omega]; exact sched_zero σ c' hb⟩⟩
    have : (s : ℤ) ≤ phaseStart σ (κ * p) (2 ^ d) := by exact_mod_cast hs2
    rcases hσ' with h | h <;> rw [h] at hW <;> nlinarith

/-- **[Miller2025Fast] Theorem 5.31, p. 62, on the integer line** (`σ = 0`: the algorithm of section
5.1; `σ = 1`: the ring form).  Two agents that do not know their distance `D` meet at a node, for all
orientations and delays, within `O(D² (log* ℓ)³)` rounds from the earlier wake-up, where `ℓ` is the
larger label of the two start nodes. -/
theorem arv_line_meets (σ : ℕ) (hσ : σ ≤ 1) : ∃ C : ℕ, ∀ l : ℤ → ℕ, Function.Injective l →
    ∀ a b ε ε' : ℤ, (ε = 1 ∨ ε = -1) → (ε' = 1 ∨ ε' = -1) → ∀ τ : ℕ,
      ∃ t ≤ C * ((a - b).natAbs ^ 2 * logStar1 (max (l a) (l b)) ^ 3),
        linePos (arvPos σ) l a ε t = linePos (arvPos σ) l b ε' (t - τ) := by
  refine ⟨28000 * localConst 2, fun l hl a b ε ε' hε hε' τ => ?_⟩
  have hu : ∀ s η : ℤ, unit (fun i => l (s + η * i)) = localConst 2 * logStar1 (l s) := by
    intro s η; unfold unit; simp
  unfold linePos arvPos
  rw [hu, hu, logStar1_mono.map_max]
  by_cases hab : a = b
  · subst hab
    refine ⟨0, Nat.zero_le _, ?_⟩
    rw [Nat.zero_sub, sched_zero σ _ (Nat.mul_pos localConst_pos (one_le_logStar1 _)),
      sched_zero σ _ (Nat.mul_pos localConst_pos (one_le_logStar1 _)), mul_zero, mul_zero]
  have hD : 1 ≤ (a - b).natAbs := by omega
  obtain ⟨t, ht, h⟩ := sched_meet (σ := σ) (κ := localConst 2) (p := logStar1 (l a))
    (q := logStar1 (l b)) (D := (a - b).natAbs) (τ := τ) (ζ := ε * (b - a)) (ζ' := ε' * (a - b))
    (colour fun i => l (a + ε * i)) (colour fun i => l (b + ε' * i)) hσ localConst_pos
    (one_le_logStar1 _) (one_le_logStar1 _) hD (colour_lt _ hD) (colour_lt _ hD)
    (colour_ne l hl a b ε ε' hε hε' hab)
    (by rcases hε with rfl | rfl <;> rw [abs_le] <;> constructor <;> omega)
    (by rcases hε' with rfl | rfl <;> rw [abs_le] <;> constructor <;> omega)
  refine ⟨t, ht, ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · rcases hε with rfl | rfl <;> ring
  · rcases hε' with rfl | rfl <;> ring

/-! ## 6. Rings, and row 0 -/

/-- **The bound of [Miller2025Fast] on rings** (Theorem 5.31, p. 62, in the form of section 1.3, p. 5),
for the ring form `σ = 1` of Arv-noD: one algorithm meets on every ring, under every delay, within
`O(min(n, d² (log* σ_max)³))` rounds.  The excursions of the ring form are ours. -/
theorem millerUpper_holds : millerUpper := by
  obtain ⟨C, hC⟩ := arv_line_meets 1 le_rfl
  obtain ⟨c, hc⟩ := ring_meets_by (C := C) (fun D m => D ^ 2 * logStar1 m ^ 3)
    (fun D m hD => (Nat.le_self_pow two_ne_zero D).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (one_le_logStar1 m)))) arv_explore hC
  refine ⟨ringAlgo (arvPos 1), trivial, trivial, trivial,
    ⟨⟨c, fun w => ?_⟩, fun w _ => ⟨_, hc w⟩⟩, ⟨triWorld, trivial⟩, fun w _ => ?_⟩
  · classical
    show nlTime _ w.1 ≤ _
    unfold nlTime
    rw [dite_eq_left ⟨_, hc w⟩]
    exact Nat.find_min' _ (hc w)
  · intro wake hwake
    obtain ⟨t, -, ht⟩ := hc w wake hwake
    exact ⟨t, ht⟩

/-- **Survey row 0 of `rendezvous/node-labels-paths`**, from `millerUpper_holds`. -/
theorem obligation_Miller2025Fast_node_labels_paths_0 :
    Claims.rendezvous.obligation_Miller2025Fast_node_labels_paths_0_at_model :=
  millerUpper_holds

/-! ## 7. The schedule of section 5.1 on rings -/

/-- The labelled triangle whose node `v` has the label `N + v`. -/
def farTri (N : ℕ) : GraphAgentInstance :=
  { triInst with nodeLabel := ⟨fun v => N + v.val, fun u v h => Fin.ext (by simpa using h)⟩ }

/-- `farTri N` as a world of the model. -/
def farWorld (N : ℕ) : NLWorld := ⟨farTri N, triInst_ok.1, rfl, rfl⟩

/-- With the schedule of section 5.1 an agent on `farTri N` rests in the first `log* N` rounds. -/
theorem source_rests (N : ℕ) (s : Fin (farTri N).n) (t : ℕ) (ht : t ≤ logStar N) :
    (nlRun (ringAlgo (arvPos 0)) (farTri N) s t).1 = s := by
  have hdeg : ∀ v, (farTri N).G.degree v = 2 := fun _ => rfl
  set l := extend {0} fun _ => (farTri N).nodeLabel s with hl
  have hli : Function.Injective l := extend_injective (by simp)
  have hl0 : l 0 = (farTri N).nodeLabel s := extend_of_mem (by simp)
  have hrest : ∀ r ≤ logStar N, arvPos 0 l r = 0 := by
    intro r hr
    have hu : logStar N ≤ unit l := by
      unfold unit; rw [hl0]
      have h1 : N ≤ (farTri N).nodeLabel s := Nat.le_add_right N s.val
      exact ((logStar_mono h1).trans (logStar_le_logStar1 _)).trans
        (Nat.le_mul_of_pos_left _ localConst_pos)
    have h := sched_rest 0 (colour l) (unit_pos l) (g := 1) (u := r) le_rfl (by
      have : ep 1 = 1 := by simp [ep]
      rw [this]; omega)
    rwa [show phaseStart 0 (unit l) 1 = 0 by simp [phaseStart, phaseLen, sweep], zero_add] at h
  obtain ⟨e, b, h, -⟩ := line_run (farTri N) hdeg (arv_walk 0) s hli t (fun r hr => by
    rw [hrest r (by omega), node_zero, hl0]) t le_rfl
  rw [h, hrest t ht]
  exact node_zero (farTri N) hdeg s

/-- **The schedule of section 5.1, read literally, does not give the ring bound**: with simultaneous
start both agents rest for more than `log* ℓ` rounds, also on a triangle, where `min(n, …) ≤ 3`.  This is
a statement about our reading of section 5.1 on rings with `ringAlgo`; the paper claims the ring bound
only for "a slightly modified version" (p. 5), so it is not an error of the paper. -/
theorem arv_source_not_ring : ¬ ∃ c : ℕ, ∀ w : NLWorld, NLMeetsBy (ringAlgo (arvPos 0)) w.1
    (c * min w.1.n (startDistance w.1 ^ 2 * logStar1 (sigmaMax w.1) ^ 3) + c) := by
  rintro ⟨c, h⟩
  have hN : 4 * c ≤ logStar (tower (4 * c)) := by
    by_contra hlt
    exact lt_irrefl _ (lt_tower_of_logStar_le (4 * c) _ (not_le.1 hlt).le)
  obtain ⟨t, ht, hm⟩ := h (farWorld (tower (4 * c))) (fun _ => 0) ⟨(0 : Fin 2), rfl⟩
  have ht4 : t ≤ 4 * c := by
    refine ht.trans ?_
    have := Nat.mul_le_mul_left c (min_le_left (farWorld (tower (4 * c))).1.n
      (startDistance (farWorld (tower (4 * c))).1 ^ 2 *
        logStar1 (sigmaMax (farWorld (tower (4 * c))).1) ^ 3))
    rw [show (farWorld (tower (4 * c))).1.n = 3 from rfl] at this ⊢
    omega
  have h01 := hm (0 : Fin 2) (1 : Fin 2)
  have e : ∀ i : Fin 2, nlPos (ringAlgo (arvPos 0)) (farTri (tower (4 * c))) (fun _ => 0) t i =
      (farTri (tower (4 * c))).start i := fun i => source_rests _ _ _ (ht4.trans hN)
  have := (e 0).symm.trans (h01.trans (e 1))
  exact absurd (show (0 : Fin 3) = 1 from this) (by decide)

end MobilityMatters.Survey.Rendezvous.NodeLabels.ArvNoD
