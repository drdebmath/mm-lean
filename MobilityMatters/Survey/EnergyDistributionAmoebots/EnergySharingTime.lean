module

public import MobilityMatters.Survey.EnergyDistributionAmoebots.EnergySharingModel

@[expose] public section

/-!
# Theorem 8: Energy-Sharing solves energy distribution in `O(n)` rounds (hub task #7088)

HAND-WRITTEN proof over `EnergySharingModel.lean` (#7068). Pages are PDF pages of
[Daymude2021Energy]. The constant is `C = 2 ⌈κ/α⌉ + 4`: it depends on `κ` and `α` only through
`⌈κ/α⌉`, and the theorem needs `α ≤ κ` (`pair_fails` in the model file).

| Source | Lean name | Status |
|---|---|---|
| Theorem 8 (p. 12), constant after `κ`, `α`, and `α ≤ κ` | `daymudeTheorem8` | PROVED |
| the same as a family of claims, one class for each `(κ, α)` | `daymudeTheorem8Indexed` | PROVED |
| the survey's row, which is this family since 25 Dec 2026 | `Rows/UnfairEnergySharing.lean` | PROVED there |
| trees of parent pointers (p. 6) | `Time.forest_exists` | PROVED |
| Lemma 1 (p. 6), from any start time | `Time.joined_from` | PROVED |
| Lemma 2 (p. 7) with `2n` rounds in place of `2d` | `Time.tree_inhibited` | PROVED in this weaker form, which is enough here |
| recharge to the full `κ`, in place of Lemmas 3, 5, 6 (pp. 7-11) | `Time.recharge`, `Time.full` | PROVED, the proof is ours |
| Lemma 7 (p. 11), as the clause `ActsEvery` | `Time.acts_every` | PROVED |
| stress clause of "solves" (p. 5) | `Time.stress_clause` | PROVED |
| Lemmas 3, 4, 5, 6 as printed (pp. 7-11) | none | NOT STATED: not used |

**Hypotheses.** `daymudeTheorem8`: `α ≤ κ` and `Admitted`, both in the statement of `DaymudeTheorem8`.
`Time.full`: `α ≤ κ`, all particles have joined, `T` is a union of trees, and no particle of `T`
acts in the window. `Time.tree_inhibited`: `P` is stressed through the whole window.
`Time.recharge`: every activation is a `Time.TokStep`, which `Time.tokStep` proves for the algorithm.

**The recharge (ours).** The tokens of `v` are `⌈(κ - bat v)/α⌉`. A harvest or a received transfer
removes exactly one token, sending adds at most one. `G H` counts the tokens at depth at least `H`.
A parent without tokens holds `κ ≥ α`, so it must send if a child is not full; this is the only use
of `α ≤ κ`. By induction on `r`: after `r` rounds, `G H + i ≤ S` whenever `D + 2i + 1 ≤ H + r` and
`i ≤ S`, with `D` the largest depth and `S` a bound on the tokens at the start. So all are full
after `D + 2S + 1` rounds.
* One activation may harvest and send: `TokStep.mono` shows that no `G H` grows over the whole
  activation; `TokStep.climb` and `TokStep.harvest` are the two cases in which it drops.
* The window starts at any time: batteries and flags are arbitrary there. `tree_inhibited` sets the
  stress flags upwards, then the inhibit flags downwards. In `acts_every` the stress flags clear
  from the deepest layer up; the inhibit flag of a root is recomputed when it is activated.
* `n = 1` and `D = 0` are not special cases.

`Time.toLocal_toGlobal` and `Time.dirVec_inj` repeat one-line facts of `Assemble/Matter/SelfStabRuntime`
and `BazziStationaryRuntime`, whose imports are too large for this file.

**Rounds.** Stress clause: `n` (join) `+ 2n` (inhibit) `+ (2⌈κ/α⌉ + 1) n` (recharge). Action clause:
`n + (2⌈κ/α⌉ + 1) n + n + 1`. With `T = (2⌈κ/α⌉ + 4) n` both fit in `T + 1`.

**Gaps of the printed proof** (none refutes the theorem for `α ≤ κ`; none is used here).
* g1: Lemmas 5 and 6 (pp. 9-11) recharge a particle only to `κ - α`, Theorem 8 (p. 12) needs `κ`;
  for `α = κ` they give nothing.
* g2 (p. 7): rounding `κ` up to a multiple of `α` changes the instance.
* g3 (p. 7): "empty batteries can only make recharging slower" is asserted without proof.
* g4 (p. 7): Lemma 3 reduces trees to paths; the proof here works on trees directly.
* g5 (p. 11): Lemma 7 speaks of the moment at which the last stressed particle is charged; the
  clause for every window is proved here by contradiction.
-/

namespace MobilityMatters.Survey.EnergyDistributionAmoebots.EnergySharing

namespace Time

open MobilityMatters.Matter (Node lattice dirVec LocalOrientation dirVec_add_three)
open MobilityMatters.Matter.Energy

section Recharge

variable {n : ℕ}

/-- One activation of `p` seen on the tokens `c v = ⌈(κ - b v)/α⌉` of the particles in `T`. -/
inductive TokStep (T : Finset (Fin n)) (root : Fin n → Prop) (par : Fin n → Fin n → Prop)
    (c c' : Fin n → ℕ) (p : Fin n) : Prop
  | out (hp : p ∉ T) (h : ∀ v ∈ T, c' v = c v)
  | stay (hp : p ∈ T) (h : ∀ v ∈ T, v ≠ p → c' v = c v) (h1 : ¬ root p → c' p = c p)
      (h2 : root p → c' p ≤ c p) (h3 : root p → 1 ≤ c p → c' p + 1 ≤ c p)
      (h4 : c p = 0 → ∀ q ∈ T, par q p → c q = 0)
  | pull (hp : p ∈ T) (q) (hq : q ∈ T) (hqp : par q p) (h : ∀ v ∈ T, v ≠ p → v ≠ q → c' v = c v)
      (h0 : c' q + 1 = c q) (h1 : ¬ root p → c p ≤ c' p) (h2 : c' p ≤ c p + 1)
      (h3 : root p → 1 ≤ c p → c' p ≤ c p)

/-- The tokens at depth at least `H`. -/
def G (T : Finset (Fin n)) (dep : Fin n → ℕ) (c : Fin n → ℕ) (H : ℕ) : ℕ :=
  ∑ v ∈ T, if H ≤ dep v then c v else 0

theorem G_anti (T : Finset (Fin n)) (dep c) {H H' : ℕ} (h : H ≤ H') : G T dep c H' ≤ G T dep c H :=
  Finset.sum_le_sum fun v _ => by split_ifs <;> omega

theorem G_layer {T : Finset (Fin n)} {dep c} {H : ℕ} (h : G T dep c H ≤ G T dep c (H + 1))
    {v} (hv : v ∈ T) (hd : dep v = H) : c v = 0 := by
  by_contra hc
  refine absurd h (not_le.2 (Finset.sum_lt_sum (fun u _ => by split_ifs <;> omega) ⟨v, hv, ?_⟩))
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega

theorem G_layer' {T : Finset (Fin n)} {dep c} {H : ℕ} (h : G T dep c (H + 1) < G T dep c H) :
    ∃ v ∈ T, dep v = H ∧ 1 ≤ c v := by
  by_contra hn
  push Not at hn
  refine absurd h (not_lt.2 (Finset.sum_le_sum fun v hv => ?_))
  have := hn v hv
  by_cases hd : dep v = H
  · have := this hd; split_ifs <;> omega
  · split_ifs <;> omega

theorem sum_two {T : Finset (Fin n)} {f g : Fin n → ℕ} {p q} (hp : p ∈ T) (hq : q ∈ T) (hpq : q ≠ p)
    (h : ∀ v ∈ T, v ≠ p → v ≠ q → f v = g v) :
    ∑ v ∈ T, f v + (g p + g q) = ∑ v ∈ T, g v + (f p + f q) := by
  have hq' : q ∈ T.erase p := Finset.mem_erase.2 ⟨hpq, hq⟩
  have e : ∑ v ∈ (T.erase p).erase q, f v = ∑ v ∈ (T.erase p).erase q, g v :=
    Finset.sum_congr rfl fun v hv => h v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv))
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv)) (Finset.ne_of_mem_erase hv)
  rw [← Finset.add_sum_erase T f hp, ← Finset.add_sum_erase T g hp,
    ← Finset.add_sum_erase _ f hq', ← Finset.add_sum_erase _ g hq', e]
  ring

theorem sum_one {T : Finset (Fin n)} {f g : Fin n → ℕ} {p} (hp : p ∈ T)
    (h : ∀ v ∈ T, v ≠ p → f v = g v) : ∑ v ∈ T, f v + g p = ∑ v ∈ T, g v + f p := by
  have e : ∑ v ∈ T.erase p, f v = ∑ v ∈ T.erase p, g v :=
    Finset.sum_congr rfl fun v hv => h v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv)
  rw [← Finset.add_sum_erase T f hp, ← Finset.add_sum_erase T g hp, e]
  ring

section
variable {T : Finset (Fin n)} {root : Fin n → Prop} {par : Fin n → Fin n → Prop} {dep : Fin n → ℕ}
  (hdr : ∀ v ∈ T, (root v ↔ dep v = 0))
  (hdp : ∀ v p, par v p → dep v = dep p + 1)

include hdp in
theorem TokStep.mono {c c' p} (h : TokStep T root par c c' p) (H : ℕ) :
    G T dep c' H ≤ G T dep c H := by
  cases h with
  | out hp h => exact (Finset.sum_congr rfl fun v hv => by rw [h v hv]).le
  | stay hp h h1 h2 h3 h4 =>
    refine Finset.sum_le_sum fun v hv => ?_
    by_cases hvp : v = p
    · subst hvp
      have : c' v ≤ c v := by by_cases hr : root v; exacts [h2 hr, (h1 hr).le]
      split_ifs <;> omega
    · rw [h v hv hvp]
  | pull hp q hq hqp h h0 h1 h2 h3 =>
    have hd := hdp q p hqp
    have := sum_two (f := fun v => if H ≤ dep v then c' v else 0)
      (g := fun v => if H ≤ dep v then c v else 0) hp hq (by rintro rfl; omega)
      fun v hv a b => by simp only [h v hv a b]
    unfold G
    split_ifs at this <;> omega

include hdp in
/-- An empty parent with a non-full child pulls a token out of the child's layer. -/
theorem TokStep.climb {c c' p v} (h : TokStep T root par c c' p) (hp : p ∈ T) (hv : v ∈ T)
    (hvp : par v p) (h0 : c p = 0) (hc : 1 ≤ c v) :
    G T dep c' (dep v) + 1 ≤ G T dep c (dep v) := by
  cases h with
  | out hp' => exact (hp' hp).elim
  | stay _ _ _ _ _ h4 => have := h4 h0 v hv hvp; omega
  | pull _ q hq hqp h h0' h1 h2 h3 =>
    have hd := hdp q p hqp
    have hd' := hdp v p hvp
    have := sum_two (f := fun u => if dep v ≤ dep u then c' u else 0)
      (g := fun u => if dep v ≤ dep u then c u else 0) hp hq (by rintro rfl; omega)
      fun v hv a b => by simp only [h v hv a b]
    unfold G
    split_ifs at this <;> omega

include hdp in
/-- A non-full root harvests a token. -/
theorem TokStep.harvest {c c' p} (h : TokStep T root par c c' p) (hp : p ∈ T) (hr : root p)
    (hc : 1 ≤ c p) : G T dep c' 0 + 1 ≤ G T dep c 0 := by
  cases h with
  | out hp' => exact (hp' hp).elim
  | stay _ h _ _ h3 _ =>
    have := sum_one (f := c') (g := c) hp h
    have := h3 hr hc
    simp only [G, Nat.zero_le, ite_true]; omega
  | pull _ q hq hqp h h0' h1 h2 h3 =>
    have hd := hdp q p hqp
    have := sum_two (f := c') (g := c) hp hq (by rintro rfl; omega) h
    have := h3 hr hc
    simp only [G, Nat.zero_le, ite_true]; omega

/-- Only its parent, or for a root itself, lowers the tokens of a particle. -/
theorem TokStep.keep {c c' p v} (h : TokStep T root par c c' p) (hv : v ∈ T)
    (h1 : root v → v ≠ p) (h2 : ¬ par v p) : c v ≤ c' v := by
  cases h with
  | out _ h => exact (h v hv).ge
  | stay _ h h3 =>
    by_cases hvp : v = p
    · subst hvp; exact (h3 fun hr => h1 hr rfl).ge
    · exact (h v hv hvp).ge
  | pull _ q hq hqp h h0' h3 =>
    by_cases hvp : v = p
    · subst hvp; exact h3 fun hr => h1 hr rfl
    · exact (h v hv hvp (by rintro rfl; exact h2 hqp)).ge

variable {r : ℕ → Activation n} {c : ℕ → Fin n → ℕ} {lo hi : ℕ}
  (hs : ∀ s, lo ≤ s → s < hi → TokStep T root par (c s) (c (s + 1)) (r s).active)
  (hpar : ∀ v ∈ T, ¬ root v → ∃ p ∈ T, par v p)
  (huniq : ∀ v p p', par v p → par v p' → p = p')

include hs hdp in
theorem G_mono {s t : ℕ} (h1 : lo ≤ s) (h2 : s ≤ t) (h3 : t ≤ hi) (H : ℕ) :
    G T dep (c t) H ≤ G T dep (c s) H := by
  induction t, h2 using Nat.le_induction with
  | base => exact le_rfl
  | succ t ht ih => exact ((hs t (by omega) (by omega)).mono hdp H).trans (ih (by omega))

include hs in
/-- Until `u` is first activated, the tokens of `v` stay, `u` the parent of `v` or the root `v`. -/
theorem first {t m : ℕ} (h1 : lo ≤ t) (h3 : m ≤ hi) {v u : Fin n} (hv : v ∈ T)
    (hu : ∀ p, (root v ∧ v = p) ∨ par v p → p = u) (hc : 1 ≤ c t v)
    (hcov : CoversRound r t m) : ∃ s, t ≤ s ∧ s < m ∧ (r s).active = u ∧ 1 ≤ c s v := by
  classical
  have hex : ∃ s, t ≤ s ∧ s < m ∧ (r s).active = u := hcov u
  obtain ⟨a, b, e⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, a, b, e, ?_⟩
  have key : ∀ s, t ≤ s → s ≤ Nat.find hex → 1 ≤ c s v := by
    intro s hts
    induction s, hts using Nat.le_induction with
    | base => exact fun _ => hc
    | succ s hs' ih =>
      intro hle
      have hne : (r s).active ≠ u := fun h => Nat.find_min hex (by omega : s < _) ⟨hs', by omega, h⟩
      exact (ih (by omega)).trans ((hs s (by omega) (by omega)).keep hv
        (fun hr h => hne (hu _ (.inl ⟨hr, h⟩))) fun h => hne (hu _ (.inr h)))
  exact key _ a le_rfl

include hs hdp hdr hpar huniq in
theorem round_up {t m H N : ℕ} (h1 : lo ≤ t) (h2 : t ≤ m) (h3 : m ≤ hi) (hcov : CoversRound r t m)
    (hN : G T dep (c t) H ≤ N) (hN' : G T dep (c t) (H + 2) < N) : G T dep (c m) (H + 1) < N := by
  by_contra hcon
  push Not at hcon
  have hm := fun s (a : t ≤ s) (b : s ≤ m) => G_mono hdp hs (h1.trans a) b h3 (H + 1)
  have hm0 := fun s (a : t ≤ s) (b : s ≤ m) => G_mono hdp hs h1 a (b.trans h3) H
  obtain ⟨v, hv, hd, hc⟩ := G_layer' (H := H + 1) (hN'.trans_le (hcon.trans (hm t le_rfl h2)))
  have hnr : ¬ root v := fun h => by have := (hdr v hv).1 h; omega
  obtain ⟨p, hp, hvp⟩ := hpar v hv hnr
  obtain ⟨s, a, b, e, hcs⟩ := first hs h1 h3 hv
    (fun q hq => huniq v q p (hq.resolve_left fun h => hnr h.1) hvp) hc hcov
  have hdv := hdp v p hvp
  have hst := hs s (by omega) (by omega)
  rw [e] at hst
  have h0 : c s p = 0 := G_layer (dep := dep) (H := H)
    (((hm0 s a b.le).trans hN).trans (hcon.trans (hm s a b.le))) hp (by omega)
  have := hst.climb hdp hp hv hvp h0 hcs
  rw [hd] at this
  have := hm (s + 1) (by omega) b
  have := hm0 s a b.le
  have := G_anti T dep (c s) (Nat.le_add_right H 1)
  omega

include hs hdp hdr in
theorem round_root {t m N : ℕ} (h1 : lo ≤ t) (h2 : t ≤ m) (h3 : m ≤ hi) (hcov : CoversRound r t m)
    (hN : G T dep (c t) 0 ≤ N) (hN' : G T dep (c t) 1 < N) : G T dep (c m) 0 < N := by
  by_contra hcon
  push Not at hcon
  have hm := fun s (a : t ≤ s) (b : s ≤ m) => G_mono hdp hs (h1.trans a) b h3 0
  have hm0 := fun s (a : t ≤ s) (b : s ≤ m) => G_mono hdp hs h1 a (b.trans h3) 0
  obtain ⟨v, hv, hd, hc⟩ := G_layer' (H := 0) (hN'.trans_le (hcon.trans (hm t le_rfl h2)))
  have hr := (hdr v hv).2 hd
  obtain ⟨s, a, b, e, hcs⟩ := first (u := v) hs h1 h3 hv
    (fun q hq => by
      rcases hq with h | h
      · exact h.2.symm
      · have := hdp _ _ h; omega) hc hcov
  have hst := hs s (by omega) (by omega)
  rw [e] at hst
  have := hst.harvest hdp hv hr hcs
  have := hm (s + 1) (by omega) b
  have := hm0 s a b.le
  omega

/-- The invariant after `k` rounds. -/
def Inv (T : Finset (Fin n)) (dep : Fin n → ℕ) (D S : ℕ) (c : Fin n → ℕ) (k : ℕ) : Prop :=
  ∀ H i, i ≤ S → D + 2 * i + 1 ≤ H + k → G T dep c H + i ≤ S

include hs hdp hdr hpar huniq in
theorem inv_round {D S k t m : ℕ} (h1 : lo ≤ t) (h2 : t ≤ m) (h3 : m ≤ hi)
    (hcov : CoversRound r t m) (hS : G T dep (c t) 0 ≤ S) (hI : Inv T dep D S (c t) k) :
    Inv T dep D S (c m) (k + 1) := by
  intro H i hi' hle
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · exact ((G_mono hdp hs h1 h2 h3 H).trans (G_anti T dep _ (Nat.zero_le H))).trans hS
  have hup := hI (H + 1) i hi' (by omega)
  cases H with
  | zero =>
    have hup : G T dep (c t) 1 + i ≤ S := hup
    have := hI 0 (i - 1) (by omega) (by omega)
    have := round_root hdr hdp hs h1 h2 h3 hcov (N := S - i + 1) (by omega) (by omega)
    omega
  | succ H =>
    have hup : G T dep (c t) (H + 2) + i ≤ S := hup
    have := hI H (i - 1) (by omega) (by omega)
    have := round_up (H := H) hdr hdp hs hpar huniq h1 h2 h3 hcov (N := S - i + 1) (by omega) (by omega)
    omega

include hs hdp hdr hpar huniq in
theorem inv_rounds (hn : 0 < n) {D S : ℕ} : ∀ (j k t : ℕ), lo ≤ t → RoundsIn r j t hi →
    G T dep (c t) 0 ≤ S → Inv T dep D S (c t) k → ∃ m, lo ≤ m ∧ m ≤ hi ∧ Inv T dep D S (c m) (k + j)
  | 0, k, t, h1, h, _, hI => ⟨t, h1, h, hI⟩
  | j + 1, k, t, h1, ⟨m, hcov, h⟩, hS, hI => by
    have hmh := RoundsIn.le hn j m hi h
    have htm : t ≤ m := by obtain ⟨s, a, b, -⟩ := hcov ⟨0, hn⟩; omega
    obtain ⟨m', a, b, hI'⟩ := inv_rounds hn j (k + 1) m (h1.trans htm) h
      ((G_mono hdp hs h1 htm (by omega) 0).trans hS)
      (inv_round hdr hdp hs hpar huniq h1 htm (by omega) hcov hS hI)
    exact ⟨m', a, b, by rwa [show k + (j + 1) = k + 1 + j by omega]⟩

include hs hdp hdr hpar huniq in
/-- **The recharge.** With at most `S` tokens at depths at most `D`, no token is left after
`D + 2 S + 1` rounds, so every battery in `T` holds the full `κ`. -/
theorem recharge (hn : 0 < n) {D S : ℕ} (hD : ∀ v ∈ T, dep v ≤ D) (hS : ∑ v ∈ T, c lo v ≤ S)
    (h : RoundsIn r (D + 2 * S + 1) lo hi) : ∀ v ∈ T, c hi v = 0 := by
  have h0 : G T dep (c lo) 0 ≤ S := by simpa [G] using hS
  have hI : Inv T dep D S (c lo) 0 := by
    intro H i hi' hle
    have : G T dep (c lo) H = 0 := Finset.sum_eq_zero fun v hv => by
      have := hD v hv; exact ite_eq_right (by omega)
    omega
  obtain ⟨m, a, b, hI'⟩ := inv_rounds hdr hdp hs hpar huniq hn _ 0 lo le_rfl h h0 hI
  have h1 := hI' 0 S le_rfl (by omega)
  have h2 := G_mono hdp hs a b le_rfl 0
  have h3 : ∑ v ∈ T, c hi v = 0 := by
    have : G T dep (c hi) 0 = ∑ v ∈ T, c hi v := by simp [G]
    omega
  exact fun v hv => (Finset.sum_eq_zero_iff.1 h3) v hv

end

/-- The tokens of a battery `b`. -/
noncomputable def tok (P : EnergyParams) (b : ℝ) : ℕ := ⌈(P.kappa - b) / P.alpha⌉₊

theorem tok_eq_zero {P : EnergyParams} {b : ℝ} : tok P b = 0 ↔ P.kappa ≤ b := by
  unfold tok
  rw [Nat.ceil_eq_zero, div_nonpos_iff]
  have := P.alpha_pos
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith
  · exact fun h => .inr ⟨by linarith, this.le⟩

theorem tok_le {P : EnergyParams} {b : ℝ} (hb : 0 ≤ b) : tok P b ≤ ⌈P.kappa / P.alpha⌉₊ :=
  Nat.ceil_le_ceil (div_le_div_of_nonneg_right (by linarith) P.alpha_pos.le)

/-- Receiving (or harvesting) `min α (κ - b)` removes exactly one token. -/
theorem tok_fill {P : EnergyParams} {b : ℝ} (hb : b < P.kappa) :
    tok P (b + min P.alpha (P.kappa - b)) + 1 = tok P b := by
  have hα := P.alpha_pos
  rcases le_total P.alpha (P.kappa - b) with h | h
  · rw [min_eq_left h]
    unfold tok
    rw [show (P.kappa - (b + P.alpha)) / P.alpha = (P.kappa - b) / P.alpha - 1 by field_simp; ring,
      Nat.ceil_sub_one]
    have : 0 < ⌈(P.kappa - b) / P.alpha⌉₊ := Nat.ceil_pos.2 (div_pos (by linarith) hα)
    omega
  · rw [min_eq_right h, tok_eq_zero.2 (by linarith)]
    unfold tok
    symm
    rw [zero_add, Nat.ceil_eq_iff one_ne_zero]
    constructor
    · simpa using div_pos (by linarith) hα
    · simpa using (div_le_one hα).2 h

/-- Sending at most `α` adds at most one token. -/
theorem tok_send {P : EnergyParams} {b y : ℝ} (hy : y ≤ P.alpha) (hb : b ≤ P.kappa) :
    tok P (b - y) ≤ tok P b + 1 := by
  have hα := P.alpha_pos
  unfold tok
  rw [← Nat.ceil_add_one (div_nonneg (by linarith) hα.le)]
  refine Nat.ceil_le_ceil ?_
  rw [div_add_one hα.ne']
  exact div_le_div_of_nonneg_right (by linarith) hα.le

theorem tok_anti {P : EnergyParams} {b b' : ℝ} (h : b ≤ b') : tok P b' ≤ tok P b :=
  Nat.ceil_le_ceil (div_le_div_of_nonneg_right (by linarith) P.alpha_pos.le)

end Recharge

/-! ## Rounds -/

section Rounds

variable {n : ℕ} {r : ℕ → Activation n}

theorem rounds_split : ∀ a b t t', RoundsIn r (a + b) t t' → ∃ m, RoundsIn r a t m ∧ RoundsIn r b m t'
  | 0, b, t, t', h => ⟨t, le_refl t, by rwa [Nat.zero_add] at h⟩
  | a + 1, b, t, t', h => by
    rw [show a + 1 + b = a + b + 1 by omega] at h
    obtain ⟨m, hc, h⟩ := h
    obtain ⟨m', h1, h2⟩ := rounds_split a b m t' h
    exact ⟨m', ⟨m, hc, h1⟩, h2⟩

theorem rounds_right : ∀ k t m m', m ≤ m' → RoundsIn r k t m → RoundsIn r k t m'
  | 0, _, _, _, hm, h => le_trans (show _ ≤ _ from h) hm
  | k + 1, _, m, m', hm, ⟨u, hc, h⟩ => ⟨u, hc, rounds_right k u m m' hm h⟩

theorem rounds_anti (hn : 0 < n) {j k t t' : ℕ} (hj : j ≤ k) (h : RoundsIn r k t t') :
    RoundsIn r j t t' := by
  obtain ⟨m, h1, h2⟩ := rounds_split j (k - j) t t' (by rwa [Nat.add_sub_cancel' hj])
  exact rounds_right j t m t' (by have := RoundsIn.le hn _ _ _ h2; omega) h1

/-- A property set by every activation of `u` and kept by the others holds after one round. -/
theorem latch {φ : ℕ → Prop} {t m hi : ℕ} {u : Fin n} (hc : CoversRound r t m)
    (hact : ∀ s, t ≤ s → s < hi → (r s).active = u → φ (s + 1))
    (hkeep : ∀ s, t ≤ s → s < hi → (r s).active ≠ u → φ s → φ (s + 1)) :
    ∀ s, m ≤ s → s ≤ hi → φ s := by
  obtain ⟨a, h1, h2, h3⟩ := hc u
  have key : ∀ s, a + 1 ≤ s → s ≤ hi → φ s := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => exact fun h => hact a h1 (by omega) h3
    | succ s hs ih =>
      intro h
      by_cases hu : (r s).active = u
      · exact hact s (by omega) (by omega) hu
      · exact hkeep s (by omega) (by omega) hu (ih (by omega))
  exact fun s hs => key s (by omega)

/-- If each round takes stage `k` to stage `k + 1`, then `j` rounds take stage `k` to `k + j`. -/
theorem layers (hn : 0 < n) {hi lo : ℕ} {Φ : ℕ → ℕ → Prop}
    (hstep : ∀ k t m, lo ≤ t → m ≤ hi → CoversRound r t m → (∀ s, t ≤ s → s ≤ hi → Φ k s) →
      ∀ s, m ≤ s → s ≤ hi → Φ (k + 1) s) :
    ∀ j k t m, lo ≤ t → m ≤ hi → RoundsIn r j t m → (∀ s, t ≤ s → s ≤ hi → Φ k s) →
      ∀ s, m ≤ s → s ≤ hi → Φ (k + j) s
  | 0, _, _, _, _, _, h, hΦ => fun s a b => hΦ s (le_trans (show _ ≤ _ from h) a) b
  | j + 1, k, t, m, h1, h2, ⟨u, hc, h⟩, hΦ => by
    have hum := RoundsIn.le hn _ _ _ h
    have htu : t ≤ u := by obtain ⟨s, a, b, -⟩ := hc ⟨0, hn⟩; omega
    have := layers hn hstep j (k + 1) u m (by omega) h2 h (hstep k t u h1 (by omega) hc hΦ)
    rwa [show k + (j + 1) = k + 1 + j by omega]

end Rounds

/-! ## Ports and parents -/

theorem dirVec_inj : ∀ a b : ZMod 6, dirVec a = dirVec b → a = b := by decide

theorem toLocal_toGlobal (o : LocalOrientation) (q : ZMod 6) : toLocal o (o.toGlobal q) = q := by
  unfold LocalOrientation.toGlobal toLocal
  cases o.flip <;> simp

theorem nbrAt_of_pos {w : SharingWorld} (hw : w.Admitted) {i j : Fin w.n} {p : ZMod 6}
    (h : w.pos j = w.pos i + dirVec ((w.orient i).toGlobal p)) : w.nbrAt i p = some j := by
  have hx : ∃ j, w.pos j = w.pos i + dirVec ((w.orient i).toGlobal p) := ⟨j, h⟩
  unfold SharingWorld.nbrAt
  rw [dite_eq_left hx]
  congr 1
  apply hw.inj
  rw [hx.choose_spec, h]

/-- A configuration of Energy-Sharing. -/
abbrev ESConf (w : SharingWorld) := SConf w (Fintype.card PState)

/-- The parent pointer of `v` leads to `p`. -/
def Par {w : SharingWorld} (c : ESConf w) (v p : Fin w.n) : Prop :=
  ∃ q, (dec (c.st v)).parent = some q ∧ w.nbrAt v q = some p

section Ports

variable {w : SharingWorld}

theorem Par.unique {c : ESConf w} {v p p' : Fin w.n} (h : Par c v p) (h' : Par c v p') : p = p' := by
  obtain ⟨q, h1, h2⟩ := h
  obtain ⟨q', h1', h2'⟩ := h'
  rw [h1] at h1'
  obtain rfl := Option.some.inj h1'
  exact Option.some.inj (h2.symm.trans h2')

theorem Par.congr {c c' : ESConf w} {v p : Fin w.n}
    (h : (dec (c'.st v)).parent = (dec (c.st v)).parent) : Par c' v p ↔ Par c v p := by
  unfold Par; rw [h]

/-- The neighbour behind port `q` points back exactly when it is a child. -/
theorem back_iff (hw : w.Admitted) {c : ESConf w} {i j : Fin w.n} {q : ZMod 6}
    (h : w.nbrAt i q = some j) :
    (dec (c.st j)).parent = some (toLocal (w.orient j) ((w.orient i).toGlobal q + 3)) ↔
      Par c j i := by
  have hp := nbrAt_pos h
  constructor
  · intro h'
    refine ⟨_, h', nbrAt_of_pos hw ?_⟩
    rw [toGlobal_toLocal, dirVec_add_three, hp]; abel
  · rintro ⟨q', h1, h2⟩
    have hp' := nbrAt_pos h2
    have h3 : dirVec ((w.orient j).toGlobal q') = dirVec ((w.orient i).toGlobal q + 3) := by
      rw [dirVec_add_three]
      rw [hp, add_assoc] at hp'
      exact eq_neg_of_add_eq_zero_right (left_eq_add.1 hp')
    rw [h1, ← dirVec_inj _ _ h3, toLocal_toGlobal]

theorem par_of_isChild (hw : w.Admitted) {c : ESConf w} {i : Fin w.n} {q b}
    (h : IsChild (view c i) q b) :
    ∃ j, w.nbrAt i q = some j ∧ Par c j i ∧ b.bat = c.bat j ∧ b.state = c.st j := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h1
  exact ⟨j, hj, (back_iff hw hj).1 h2, rfl, rfl⟩

theorem isChild_of_par (hw : w.Admitted) {c : ESConf w} {i j : Fin w.n} (h : Par c j i) :
    ∃ q b, IsChild (view c i) q b ∧ b.bat = c.bat j ∧ b.state = c.st j := by
  obtain ⟨q', -, h2⟩ := id h
  obtain ⟨q, hq⟩ := exists_port hw (nbrAt_adj h2).symm
  exact ⟨q, _, ⟨Option.map_eq_some_iff.2 ⟨j, hq, rfl⟩, (back_iff hw hq).2 h⟩, rfl, rfl⟩

theorem needs_iff (hw : w.Admitted) {c : ESConf w} {i : Fin w.n} :
    Needs (view c i) ↔ c.bat i < w.inst.demand i (c.cnt i) ∨
      ∃ j, Par c j i ∧ (dec (c.st j)).stress = true := by
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨q, b, hc, hs⟩
    obtain ⟨j, -, hj, -, hst⟩ := par_of_isChild hw hc
    exact ⟨j, hj, hst ▸ hs⟩
  · rintro ⟨j, hj, hs⟩
    obtain ⟨q, b, hc, -, hst⟩ := isChild_of_par hw hj
    exact ⟨q, b, hc, hst.symm ▸ hs⟩

theorem parentInhibits_of_par {c : ESConf w} {v p : Fin w.n} (h : Par c v p)
    (hp : (dec (c.st p)).inhibit = true) : ParentInhibits (view c v) := by
  obtain ⟨q, h1, h2⟩ := h
  exact ⟨q, _, h1, Option.map_eq_some_iff.2 ⟨p, h2, rfl⟩, hp⟩

end Ports

/-! ## One activation of a particle that has joined -/

section Work

variable {w : SharingWorld} (R : SharingRun energySharing w)

theorem work_out {s : ℕ} (hJ : Joined R s (R.order s)) :
    ∃ sh, Shares w.inst.params (view (R.conf s) (R.order s)) sh ∧
      R.out s = ⟨enc (commState (view (R.conf s) (R.order s))),
        harvestOf w.inst.params (view (R.conf s) (R.order s)), sh,
        (view (R.conf s) (R.order s)).demand ≤ (view (R.conf s) (R.order s)).bat +
          harvestOf w.inst.params (view (R.conf s) (R.order s)) - ∑ p, sh p ∧
          ¬ Inhibited (view (R.conf s) (R.order s))⟩ := by
  have ho : ESRule w.inst.params (view (R.conf s) (R.order s)) (R.out s) := R.allowed s
  generalize R.out s = o at ho ⊢
  have hf : ¬ (view (R.conf s) (R.order s)).isRoot →
      (dec (view (R.conf s) (R.order s)).state).active = false → False := by
    intro hr ha
    rcases hJ with h | h
    · exact hr h
    · exact Bool.false_ne_true (ha.symm.trans h)
  cases ho with
  | join hr ha => exact (hf hr ha).elim
  | wait hr ha => exact (hf hr ha).elim
  | work h sh hs => exact ⟨sh, hs, rfl⟩

theorem dec_succ {s : ℕ} (hJ : Joined R s (R.order s)) :
    dec ((R.conf (s + 1)).st (R.order s)) = commState (view (R.conf s) (R.order s)) := by
  obtain ⟨sh, -, ho⟩ := work_out R hJ
  rw [st_succ_self, ho]
  exact Equiv.symm_apply_apply _ _

theorem parent_succ {s : ℕ} {v : Fin w.n} (hJ : Joined R s v) :
    (dec ((R.conf (s + 1)).st v)).parent = (dec ((R.conf s).st v)).parent := by
  by_cases h : v = R.order s
  · subst h; rw [dec_succ R hJ]; rfl
  · rw [st_succ_of_ne R h]

theorem stress_succ {s : ℕ} (hJ : Joined R s (R.order s)) (hr : R.order s ∉ w.inst.sources) :
    (dec ((R.conf (s + 1)).st (R.order s))).stress = true ↔
      Needs (view (R.conf s) (R.order s)) := by
  have hr' : ¬ (view (R.conf s) (R.order s)).isRoot := hr
  rw [dec_succ R hJ]
  show (commState _).2.2.1 = true ↔ _
  simp [commState, hr']

theorem inhibit_succ {s : ℕ} (hJ : Joined R s (R.order s)) :
    (dec ((R.conf (s + 1)).st (R.order s))).inhibit = true ↔
      Inhibited (view (R.conf s) (R.order s)) := by
  rw [dec_succ R hJ]
  show (commState _).2.2.2 = true ↔ _
  simp [commState]

theorem no_act {s : ℕ} (hJ : Joined R s (R.order s))
    (h : Inhibited (view (R.conf s) (R.order s))) : (R.acts s).use = none := by
  obtain ⟨sh, -, ho⟩ := work_out R hJ
  simp only [SharingRun.acts, toAct]
  rw [ho]
  exact ite_eq_right fun h' => h'.2 h

/-! ## The forest of parent pointers -/

/-- The parent pointers before activation `t` form a forest: `dep` is the depth and `rt` the root. -/
structure Forest (t : ℕ) (dep : Fin w.n → ℕ) (rt : Fin w.n → Fin w.n) : Prop where
  root : ∀ v, v ∈ w.inst.sources →
    (dec ((R.conf t).st v)).parent = none ∧ dep v = 0 ∧ rt v = v
  par : ∀ v, v ∉ w.inst.sources → Joined R t v →
    ∃ p, Par (R.conf t) v p ∧ Joined R t p ∧ dep v = dep p + 1 ∧ rt v = rt p

/-- **The forest invariant.** -/
theorem forest_exists : ∀ t, ∃ dep rt, Forest R t dep rt
  | 0 => by
    have h0 : ∀ v, dec ((R.conf 0).st v) = (false, none, false, false) := fun v =>
      Equiv.symm_apply_apply _ _
    refine ⟨fun _ => 0, id, fun v _ => ⟨by rw [h0], rfl, rfl⟩, fun v hv hj => ?_⟩
    rcases hj with h | h
    · exact (hv h).elim
    · rw [h0] at h; exact (Bool.false_ne_true h).elim
  | t + 1 => by
    obtain ⟨dep, rt, F⟩ := forest_exists t
    by_cases hK : ∀ v, Joined R (t + 1) v → Joined R t v
    · refine ⟨dep, rt, fun v hv => ⟨?_, (F.root v hv).2⟩, fun v hv hj => ?_⟩
      · rw [parent_succ R (.inl hv)]; exact (F.root v hv).1
      · obtain ⟨p, h1, h2, h3⟩ := F.par v hv (hK v hj)
        exact ⟨p, (Par.congr (parent_succ R (hK v hj))).2 h1, h2.succ R, h3⟩
    · push Not at hK
      obtain ⟨i, hi1, hi⟩ := hK
      have hio : i = R.order t := by
        by_contra hne
        apply hi
        unfold Joined at hi1 ⊢
        rwa [st_succ_of_ne R hne] at hi1
      have hst : (R.conf (t + 1)).st i = (R.out t).state := by rw [hio]; exact st_succ_self R t
      have ho : ESRule w.inst.params (view (R.conf t) i) (R.out t) := by rw [hio]; exact R.allowed t
      obtain ⟨q, j, hq, hj, hs⟩ : ∃ q j, w.nbrAt i q = some j ∧ Joined R t j ∧
          (dec ((R.conf (t + 1)).st i)).parent = some q := by
        rw [hst]
        unfold Joined at hi1
        rw [hst] at hi1
        generalize R.out t = o at ho hi1 ⊢
        cases ho with
        | join hr ha q b hb =>
          obtain ⟨h1, h2⟩ := hb
          obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h1
          exact ⟨q, j, hj, h2, by simp [dec]⟩
        | wait => exact (hi hi1).elim
        | work h => exact (hi h).elim
      have hij : ∀ p, Joined R t p → p ≠ i := fun p hp h => hi (h ▸ hp)
      refine ⟨Function.update dep i (dep j + 1), Function.update rt i (rt j), fun v hv => ?_,
        fun v hv hjv => ?_⟩
      · have hvi := hij v (.inl hv)
        rw [Function.update_of_ne hvi, Function.update_of_ne hvi, parent_succ R (.inl hv)]
        exact F.root v hv
      · by_cases hvi : v = i
        · subst hvi
          refine ⟨j, ⟨q, hs, hq⟩, hj.succ R, ?_⟩
          rw [Function.update_self, Function.update_self, Function.update_of_ne (hij j hj),
            Function.update_of_ne (hij j hj)]
          exact ⟨rfl, rfl⟩
        · have hvt : Joined R t v := by
            unfold Joined at hjv ⊢
            rwa [st_succ_of_ne R (fun h => hvi (h.trans hio.symm))] at hjv
          obtain ⟨p, h1, h2, h3⟩ := F.par v hv hvt
          refine ⟨p, (Par.congr (parent_succ R hvt)).2 h1, h2.succ R, ?_⟩
          rw [Function.update_of_ne hvi, Function.update_of_ne hvi,
            Function.update_of_ne (hij p h2), Function.update_of_ne (hij p h2)]
          exact h3

/-- **Lemma 1** (p. 6) from any start time: after `n` rounds every particle has joined. -/
theorem joined_from (hw : w.Admitted) {t t' : ℕ} (h : RoundsIn R.acts w.n t t') :
    ∀ i, Joined R t' i := by
  rcases rounds_join R hw w.n t t' h with h1 | h1
  · obtain ⟨r, hr⟩ := w.inst.sources_nonempty
    have h0 : 0 < (joinedSet R t).card :=
      Finset.card_pos.2 ⟨r, (mem_joinedSet R).2 (Or.inl hr)⟩
    have h2 := Finset.card_le_univ (joinedSet R t')
    rw [Fintype.card_fin] at h2
    omega
  · exact h1

end Work

/-! ## After all particles have joined -/

section After

variable {w : SharingWorld} {R : SharingRun energySharing w} {t₀ : ℕ} {dep : Fin w.n → ℕ}
  {rt : Fin w.n → Fin w.n}

/-- The pointers do not change any more. -/
theorem par_const (hJ : ∀ i, Joined R t₀ i) {s : ℕ} (hs : t₀ ≤ s) {v p : Fin w.n} :
    Par (R.conf s) v p ↔ Par (R.conf t₀) v p := by
  apply Par.congr
  induction s, hs using Nat.le_induction with
  | base => rfl
  | succ s hs ih => exact (parent_succ R ((hJ v).mono R hs)).trans ih

theorem dep_of_par (F : Forest R t₀ dep rt) (hJ : ∀ i, Joined R t₀ i) {v p : Fin w.n}
    (h : Par (R.conf t₀) v p) : v ∉ w.inst.sources ∧ dep v = dep p + 1 ∧ rt v = rt p := by
  have hv : v ∉ w.inst.sources := fun hv => by
    obtain ⟨q, h1, -⟩ := h
    rw [(F.root v hv).1] at h1; cases h1
  obtain ⟨p', h1, -, h2⟩ := F.par v hv (hJ v)
  exact ⟨hv, by rwa [h.unique h1]⟩

theorem source_iff (F : Forest R t₀ dep rt) (hJ : ∀ i, Joined R t₀ i) (v : Fin w.n) :
    v ∈ w.inst.sources ↔ dep v = 0 := by
  refine ⟨fun h => (F.root v h).2.1, fun h => ?_⟩
  by_contra hv
  obtain ⟨p, -, -, h2, -⟩ := F.par v hv (hJ v)
  omega

/-- Every smaller depth occurs, so depths are less than `n`. -/
theorem dep_lt (F : Forest R t₀ dep rt) (hJ : ∀ i, Joined R t₀ i) (v : Fin w.n) : dep v < w.n := by
  have key : ∀ d v, dep v = d → ∀ k ≤ d, ∃ u, dep u = k := by
    intro d
    induction d with
    | zero => exact fun v hv k hk => ⟨v, by omega⟩
    | succ d ih =>
      intro v hv k hk
      rcases Nat.lt_or_eq_of_le hk with h | h
      · obtain ⟨p, -, -, h2, -⟩ := F.par v (fun h => by
          have := (F.root v h).2.1; omega) (hJ v)
        exact ih p (by omega) k (by omega)
      · exact ⟨v, by omega⟩
  have h1 : Finset.range (dep v + 1) ⊆ Finset.univ.image dep := fun k hk => by
    obtain ⟨u, hu⟩ := key _ v rfl k (by have := Finset.mem_range.1 hk; omega)
    exact Finset.mem_image.2 ⟨u, Finset.mem_univ _, hu⟩
  have h2 := (Finset.card_le_card h1).trans Finset.card_image_le
  rw [Finset.card_range, Finset.card_univ, Fintype.card_fin] at h2
  omega

/-- The tokens of the particles before activation `s`. -/
noncomputable def toks (R : SharingRun energySharing w) (s : ℕ) (v : Fin w.n) : ℕ :=
  tok w.inst.params ((R.conf s).bat v)

/-- **One activation is a step on the tokens**, for a union `T` of trees in which nobody acts. -/
theorem tokStep (hw : w.Admitted) (hακ : w.inst.params.alpha ≤ w.inst.params.kappa)
    (F : Forest R t₀ dep rt) (hJ : ∀ i, Joined R t₀ i) {T : Finset (Fin w.n)}
    (hT : ∀ v p, Par (R.conf t₀) v p → (v ∈ T ↔ p ∈ T)) {s : ℕ} (hs : t₀ ≤ s)
    (hu : R.order s ∈ T → (R.acts s).use = none) :
    TokStep T (· ∈ w.inst.sources) (Par (R.conf t₀)) (toks R s) (toks R (s + 1)) (R.order s) := by
  obtain ⟨sh, hsh, ho⟩ := work_out R ((hJ (R.order s)).mono R hs)
  have hb := (energySharing_bounded_legal hw R s).1
  have hα := w.inst.params.alpha_pos
  obtain ⟨b1, b2, b3⟩ := harvestOf_bounds (P := w.inst.params)
    (v := view (R.conf s) (R.order s)) (hb (R.order s)).2
  have hbat : ∀ v, (R.conf (s + 1)).bat v = (R.conf s).bat v + (R.acts s).out v +
      if v = R.order s then (R.out s).harvest - ∑ k, (R.acts s).out k - spent w.inst (R.acts s)
        else 0 := fun v => rfl
  have hsp : R.order s ∈ T → spent w.inst (R.acts s) = 0 := fun h => by
    unfold spent; rw [hu h]; rfl
  have hhar : (R.out s).harvest = harvestOf w.inst.params (view (R.conf s) (R.order s)) := by rw [ho]
  have hnr : R.order s ∉ w.inst.sources →
      harvestOf w.inst.params (view (R.conf s) (R.order s)) = 0 := fun h => ite_eq_right h
  have hrt : R.order s ∈ w.inst.sources →
      harvestOf w.inst.params (view (R.conf s) (R.order s)) =
        min w.inst.params.alpha (w.inst.params.kappa - (R.conf s).bat (R.order s)) :=
    fun h => ite_eq_left h
  rw [hhar] at hbat
  replace b3 : (R.conf s).bat (R.order s) +
    harvestOf w.inst.params (view (R.conf s) (R.order s)) ≤ w.inst.params.kappa := b3
  have hvb : (view (R.conf s) (R.order s)).bat = (R.conf s).bat (R.order s) := rfl
  generalize harvestOf w.inst.params (view (R.conf s) (R.order s)) = H at *
  -- a root that is not full harvests one token
  have hfill : R.order s ∈ w.inst.sources → 1 ≤ toks R s (R.order s) →
      tok w.inst.params ((R.conf s).bat (R.order s) + H) + 1 = toks R s (R.order s) := by
    intro h h1
    rw [hrt h]
    refine tok_fill (not_le.1 fun h2 => ?_)
    have : toks R s (R.order s) = 0 := tok_eq_zero.2 h2
    omega
  cases hsh with
  | none hno =>
    have hout : (R.acts s).out = 0 := by
      show (toAct (R.conf s) (R.order s) (R.out s)).out = 0
      rw [ho]; exact toAct_out_zero _ _ _ _ _
    simp only [hout, Pi.zero_apply, Finset.sum_const_zero, add_zero, sub_zero] at hbat
    have hne : ∀ v, v ≠ R.order s → toks R (s + 1) v = toks R s v := fun v hv => by
      unfold toks; rw [hbat v, ite_eq_right hv, add_zero]
    by_cases hi : R.order s ∈ T
    · have hbi : (R.conf (s + 1)).bat (R.order s) = (R.conf s).bat (R.order s) + H := by
        rw [hbat, ite_eq_left rfl, hsp hi, sub_zero]
      refine .stay hi (fun v _ hv => hne v hv) (fun h => ?_) (fun h => ?_) (fun h h1 => ?_) ?_
      · unfold toks; rw [hbi, hnr h, add_zero]
      · unfold toks; rw [hbi]; exact tok_anti (by linarith)
      · have := hfill h h1
        rw [← hbi] at this
        exact this.le
      · intro h0 q _ hq
        have h0' := tok_eq_zero.1 h0
        by_contra hc
        obtain ⟨p, b, h1, h2, -⟩ := isChild_of_par hw ((par_const hJ hs).2 hq)
        have hH := (harvestOf_bounds (P := w.inst.params) (v := view (R.conf s) (R.order s))
          (hb (R.order s)).2).1
        refine hno ⟨by rw [hvb]; linarith, p, b, h1, ?_⟩
        rw [h2]
        exact not_le.1 fun h => hc (tok_eq_zero.2 h)
    · exact .out hi fun v hv => hne v fun h => hi (h ▸ hv)
  | send q b hch hbκ he =>
    obtain ⟨j, hj, hpar, hbb, -⟩ := par_of_isChild hw hch
    rw [hbb] at hbκ ho
    have hpar' := (par_const hJ hs).1 hpar
    have hji : j ≠ R.order s := fun h => by
      have := (dep_of_par F hJ hpar').2.1
      rw [h] at this; omega
    have hfj := tok_fill hbκ
    have hyα := min_le_left w.inst.params.alpha (w.inst.params.kappa - (R.conf s).bat j)
    have hy0 : 0 ≤ min w.inst.params.alpha (w.inst.params.kappa - (R.conf s).bat j) :=
      le_min hα.le (by linarith)
    generalize min w.inst.params.alpha (w.inst.params.kappa - (R.conf s).bat j) = y at *
    have hout : (R.acts s).out = Pi.single j y := by
      show (toAct (R.conf s) (R.order s) (R.out s)).out = _
      rw [ho]; exact toAct_out_single _ hj _ _ _ _
    have hsum : ∑ k, (Pi.single j y : Fin w.n → ℝ) k = y := by simp
    simp only [hout, hsum] at hbat
    have hne : ∀ v, v ≠ R.order s → v ≠ j → toks R (s + 1) v = toks R s v := fun v hv hvj => by
      unfold toks; rw [hbat v, ite_eq_right hv, add_zero, Pi.single_eq_of_ne hvj, add_zero]
    by_cases hi : R.order s ∈ T
    · have hbi : (R.conf (s + 1)).bat (R.order s) = (R.conf s).bat (R.order s) + H - y := by
        rw [hbat, ite_eq_left rfl, hsp hi, Pi.single_eq_of_ne hji.symm]; ring
      have hbj : (R.conf (s + 1)).bat j = (R.conf s).bat j + y := by
        rw [hbat, ite_eq_right hji, Pi.single_eq_same, add_zero]
      have hsend := tok_send (P := w.inst.params) hyα b3
      rw [← hbi] at hsend
      refine .pull hi j ((hT _ _ hpar').2 hi) hpar' (fun v _ => hne v) ?_ (fun h => ?_) ?_
        (fun h h1 => ?_)
      · unfold toks; rw [hbj]; exact hfj
      · unfold toks; rw [hbi, hnr h]; exact tok_anti (by linarith)
      · exact hsend.trans (Nat.add_le_add_right (tok_anti (by linarith)) 1)
      · exact hsend.trans (hfill h h1).le
    · exact .out hi fun v hv => hne v (fun h => hi (h ▸ hv)) fun h =>
        hi ((hT _ _ hpar').1 (h ▸ hv))

/-- **The recharge to the full `κ`**: a union `T` of trees in which nobody acts is full after
`(2 ⌈κ/α⌉ + 1) n` rounds, whatever the batteries at the start. -/
theorem full (hw : w.Admitted) (hακ : w.inst.params.alpha ≤ w.inst.params.kappa)
    (F : Forest R t₀ dep rt) (hJ : ∀ i, Joined R t₀ i) {T : Finset (Fin w.n)}
    (hT : ∀ v p, Par (R.conf t₀) v p → (v ∈ T ↔ p ∈ T)) {lo hi : ℕ} (hlo : t₀ ≤ lo)
    (hu : ∀ s, lo ≤ s → s < hi → R.order s ∈ T → (R.acts s).use = none)
    (h : RoundsIn R.acts
      (w.n + 2 * (w.n * ⌈w.inst.params.kappa / w.inst.params.alpha⌉₊)) lo hi) :
    ∀ v ∈ T, w.inst.params.kappa ≤ (R.conf hi).bat v := by
  have hn : 0 < w.n := (w.inst.sources_nonempty.choose).pos
  have hS : ∑ v ∈ T, toks R lo v ≤ w.n * ⌈w.inst.params.kappa / w.inst.params.alpha⌉₊ := by
    refine (Finset.sum_le_card_nsmul T _ _ fun v _ =>
      tok_le ((energySharing_bounded_legal hw R lo).1 v).1).trans ?_
    rw [smul_eq_mul]
    refine Nat.mul_le_mul_right _ ((Finset.card_le_univ T).trans ?_)
    rw [Fintype.card_fin]
  intro v hv
  refine tok_eq_zero.1 (recharge (T := T) (root := (· ∈ w.inst.sources))
    (par := Par (R.conf t₀)) (dep := dep) (r := R.acts) (c := toks R) (lo := lo) (hi := hi)
    (fun v _ => source_iff F hJ v) (fun v p h => (dep_of_par F hJ h).2.1)
    (fun s h1 h2 => tokStep hw hακ F hJ hT (hlo.trans h1) (hu s h1 h2))
    (fun v hv hr => ?_) (fun _ _ _ h h' => h.unique h') hn (D := w.n - 1)
    (fun v _ => by have := dep_lt F hJ v; omega) hS (rounds_anti hn (by omega) h) v hv)
  obtain ⟨p, h1, -⟩ := F.par v hr (hJ v)
  exact ⟨p, (hT _ _ h1).1 hv, h1⟩

/-- The path of parent pointers from `P` reaches a root. -/
theorem reaches_root (F : Forest R t₀ dep rt) (hJ : ∀ i, Joined R t₀ i) :
    ∀ d P, dep P = d → ∃ ρ, ρ ∈ w.inst.sources ∧
      Relation.ReflTransGen (Par (R.conf t₀)) P ρ ∧ rt P = ρ
  | 0, P, h => by
    have hs := (source_iff F hJ P).2 h
    exact ⟨P, hs, .refl, (F.root P hs).2.2⟩
  | d + 1, P, h => by
    obtain ⟨p, h1, -, h2, h3⟩ := F.par P (fun hs => by have := (F.root P hs).2.1; omega) (hJ P)
    obtain ⟨ρ, a, b, c⟩ := reaches_root F hJ d p (by omega)
    exact ⟨ρ, a, .head h1 b, h3.trans c⟩

/-- **Lemma 2** (p. 7): if `P` is stressed through the window, then after `2 n` rounds no particle
of its tree acts. -/
theorem tree_inhibited (hw : w.Admitted) (F : Forest R t₀ dep rt) (hJ : ∀ i, Joined R t₀ i)
    {P : Fin w.n} {m hi : ℕ}
    (hst : ∀ s, t₀ ≤ s → s ≤ hi → (R.conf s).bat P < w.inst.demand P ((R.conf s).cnt P))
    (hm : m ≤ hi) (h : RoundsIn R.acts (w.n + w.n) t₀ m) :
    ∀ s, m ≤ s → s < hi → rt (R.order s) = rt P → (R.acts s).use = none := by
  have hn : 0 < w.n := P.pos
  obtain ⟨m₁, h1, h2⟩ := rounds_split _ _ _ _ h
  have h01 := RoundsIn.le hn _ _ _ h1
  have h12 := RoundsIn.le hn _ _ _ h2
  -- the stress flags are set upwards from `P`
  have hneed : ∀ k s, t₀ ≤ s → s ≤ hi →
      (∀ u, Relation.ReflTransGen (Par (R.conf t₀)) P u → u ∉ w.inst.sources →
        dep P + 1 ≤ dep u + k → (dec ((R.conf s).st u)).stress = true) →
      ∀ u, Relation.ReflTransGen (Par (R.conf t₀)) P u → dep P + 1 ≤ dep u + (k + 1) →
        Needs (view (R.conf s) u) := by
    intro k s hs hs' hk u hu hd
    rw [needs_iff hw]
    rcases Relation.ReflTransGen.cases_tail hu with e | ⟨c, hc, hcu⟩
    · rw [e]; exact .inl (hst s hs hs')
    · obtain ⟨a, b, -⟩ := dep_of_par F hJ hcu
      exact .inr ⟨c, (par_const hJ hs).2 hcu, hk c hc a (by omega)⟩
  have up := layers hn (r := R.acts) (hi := hi) (lo := t₀)
    (Φ := fun k s => ∀ u, Relation.ReflTransGen (Par (R.conf t₀)) P u → u ∉ w.inst.sources →
        dep P + 1 ≤ dep u + k → (dec ((R.conf s).st u)).stress = true)
    (by
      intro k t m' ht hm' hc hk s hs hs' u hu hur hd
      refine latch (u := u) (φ := fun s => (dec ((R.conf s).st u)).stress = true) (hi := hi) hc ?_ ?_ s hs hs'
      · intro s a b e
        have e' : R.order s = u := e
        subst e'
        exact (stress_succ R ((hJ _).mono R (ht.trans a)) hur).2
          (hneed k s (ht.trans a) b.le (hk s a b.le) _ hu hd)
      · intro s a b e h
        have e' : u ≠ R.order s := fun h => e h.symm
        show (dec ((R.conf (s + 1)).st u)).stress = true
        rw [st_succ_of_ne R e']; exact h)
    w.n 0 t₀ m₁ le_rfl (by omega) h1 (by
      intro s _ _ u hu hur hd
      have : dep u ≤ dep P := by
        clear hd hur
        induction hu with
        | refl => exact le_rfl
        | tail _ h ih => have := (dep_of_par F hJ h).2.1; omega
      omega)
  obtain ⟨ρ, hρ, hPρ, hrρ⟩ := reaches_root F hJ _ P rfl
  have hroot : ∀ s, m₁ ≤ s → s ≤ hi → ∀ v, v ∈ w.inst.sources → rt v = rt P →
      Inhibited (view (R.conf s) v) := by
    intro s a b v hv hvP
    have hvρ : v = ρ := by rw [← (F.root v hv).2.2, hvP, hrρ]
    subst hvρ
    refine .inl ⟨hv, hneed (0 + w.n) s (by omega) b (up s a b) v hPρ ?_⟩
    have := dep_lt F hJ P; omega
  -- the inhibit flags are set downwards from the root
  have hinh : ∀ k s, m₁ ≤ s → s ≤ hi →
      (∀ v, rt v = rt P → dep v < k → (dec ((R.conf s).st v)).inhibit = true) →
      ∀ v, rt v = rt P → dep v < k + 1 → Inhibited (view (R.conf s) v) := by
    intro k s a b hk v hv hd
    by_cases hvr : v ∈ w.inst.sources
    · exact hroot s a b v hvr hv
    · obtain ⟨p, h1, -, h3, h4⟩ := F.par v hvr (hJ v)
      exact .inr ⟨hvr, parentInhibits_of_par ((par_const hJ (by omega)).2 h1)
        (hk p (h4.symm.trans hv) (by omega))⟩
  have down := layers hn (r := R.acts) (hi := hi) (lo := m₁)
    (Φ := fun k s => ∀ v, rt v = rt P → dep v < k → (dec ((R.conf s).st v)).inhibit = true)
    (by
      intro k t m' ht hm' hc hk s hs hs' u hu hd
      refine latch (u := u) (φ := fun s => (dec ((R.conf s).st u)).inhibit = true) (hi := hi) hc ?_ ?_ s hs hs'
      · intro s a b e
        have e' : R.order s = u := e
        subst e'
        exact (inhibit_succ R ((hJ _).mono R (by omega))).2
          (hinh k s (ht.trans a) b.le (hk s a b.le) _ hu hd)
      · intro s a b e h
        have e' : u ≠ R.order s := fun h => e h.symm
        show (dec ((R.conf (s + 1)).st u)).inhibit = true
        rw [st_succ_of_ne R e']; exact h)
    w.n 0 m₁ m le_rfl hm h2 (fun _ _ _ _ _ hd => absurd hd (Nat.not_lt_zero _))
  intro s a b hv
  refine no_act R ((hJ _).mono R (by omega)) (hinh (0 + w.n) s (by omega) b.le (down s a b.le) _ hv ?_)
  have := dep_lt F hJ (R.order s); omega

end After

/-! ## The two clauses -/

section Clauses

variable {w : SharingWorld} (R : SharingRun energySharing w)

/-- The stress clause (p. 5): nobody is stressed for more than `(2 ⌈κ/α⌉ + 4) n` rounds. -/
theorem stress_clause (hw : w.Admitted) (hακ : w.inst.params.alpha ≤ w.inst.params.kappa) :
    SolvesIn w.inst (fun _ => 0) R.acts R.nextAct
      ((2 * ⌈w.inst.params.kappa / w.inst.params.alpha⌉₊ + 4) * w.n) := by
  classical
  intro P t₁ t₂ h
  by_contra hcon
  push Not at hcon
  have hn : 0 < w.n := P.pos
  have hst : ∀ s, t₁ ≤ s → s ≤ t₂ →
      (R.conf s).bat P < w.inst.demand P ((R.conf s).cnt P) := fun s a b => by
    have := hcon s a b
    unfold Stressed at this
    rwa [← R.bat_eq] at this
  have hK : (2 * ⌈w.inst.params.kappa / w.inst.params.alpha⌉₊ + 4) * w.n =
      2 * (w.n * ⌈w.inst.params.kappa / w.inst.params.alpha⌉₊) + 4 * w.n := by ring
  obtain ⟨t₀, h1, h2⟩ := rounds_split w.n ((w.n + w.n) +
    (w.n + 2 * (w.n * ⌈w.inst.params.kappa / w.inst.params.alpha⌉₊))) _ _
    (rounds_anti hn (by rw [hK]; omega) h)
  obtain ⟨m, h3, h4⟩ := rounds_split _ _ _ _ h2
  have l1 := RoundsIn.le hn _ _ _ h1
  have l3 := RoundsIn.le hn _ _ _ h3
  have l4 := RoundsIn.le hn _ _ _ h4
  have hJ := joined_from R hw h1
  obtain ⟨dep, rt, F⟩ := forest_exists R t₀
  have hinh := tree_inhibited hw F hJ (P := P) (hi := t₂) (fun s a b => hst s (by omega) b)
    (by omega) h3
  have hfull := full hw hακ F hJ (T := Finset.univ.filter fun v => rt v = rt P)
    (fun v p hp => by simp [(dep_of_par F hJ hp).2.2]) (by omega : t₀ ≤ m)
    (fun s a b hs => hinh s a b (Finset.mem_filter.1 hs).2) h4 P (by simp)
  have h5 := hst t₂ (by omega) le_rfl
  have h6 := w.inst.demand_le P ((R.conf t₂).cnt P)
  linarith

/-- The action clause (Lemma 7, p. 11): every `(2 ⌈κ/α⌉ + 4) n + 1` rounds hold an action. -/
theorem acts_every (hw : w.Admitted) (hακ : w.inst.params.alpha ≤ w.inst.params.kappa) :
    ActsEvery R.acts ((2 * ⌈w.inst.params.kappa / w.inst.params.alpha⌉₊ + 4) * w.n) := by
  intro t₁ t₂ h
  by_contra hcon
  push Not at hcon
  obtain ⟨ρ, hρ⟩ := w.inst.sources_nonempty
  have hn : 0 < w.n := ρ.pos
  have hK : (2 * ⌈w.inst.params.kappa / w.inst.params.alpha⌉₊ + 4) * w.n =
      2 * (w.n * ⌈w.inst.params.kappa / w.inst.params.alpha⌉₊) + 4 * w.n := by ring
  obtain ⟨t₀, h1, h2⟩ := rounds_split w.n
    ((w.n + 2 * (w.n * ⌈w.inst.params.kappa / w.inst.params.alpha⌉₊)) + (w.n + 1)) _ _
    (rounds_anti hn (by rw [hK]; omega) h)
  obtain ⟨m, h3, h4⟩ := rounds_split _ _ _ _ h2
  obtain ⟨m', h5, h6⟩ := rounds_split _ _ _ _ h4
  have l1 := RoundsIn.le hn _ _ _ h1
  have l3 := RoundsIn.le hn _ _ _ h3
  have l5 := RoundsIn.le hn _ _ _ h5
  have hJ := joined_from R hw h1
  obtain ⟨dep, rt, F⟩ := forest_exists R t₀
  -- from `m` on every battery is full
  have hfull : ∀ s, m ≤ s → s ≤ t₂ → ∀ v, w.inst.params.kappa ≤ (R.conf s).bat v :=
    fun s a b v => full hw hακ F hJ (T := Finset.univ) (fun _ _ _ => by simp) le_rfl
      (fun s' c d _ => hcon s' (by omega) (by omega)) (rounds_right _ _ _ _ a h3) v
      (Finset.mem_univ v)
  have hneed : ∀ k s, m ≤ s → s ≤ t₂ →
      (∀ u, u ∉ w.inst.sources → w.n ≤ dep u + k → ¬ (dec ((R.conf s).st u)).stress = true) →
      ∀ u, w.n ≤ dep u + (k + 1) → ¬ Needs (view (R.conf s) u) := by
    intro k s a b hk u hd
    rw [needs_iff hw]
    rintro (h | ⟨j, hj, hjs⟩)
    · have := hfull s a b u
      have := w.inst.demand_le u ((R.conf s).cnt u)
      linarith
    · obtain ⟨c, d, -⟩ := dep_of_par F hJ ((par_const hJ (by omega)).1 hj)
      exact hk j c (by omega) hjs
  have clear := layers hn (r := R.acts) (hi := t₂) (lo := m)
    (Φ := fun k s => ∀ u, u ∉ w.inst.sources → w.n ≤ dep u + k →
      ¬ (dec ((R.conf s).st u)).stress = true)
    (by
      intro k t m'' ht hm' hc hk s hs hs' u hur hd
      refine latch (u := u) (φ := fun s => ¬ (dec ((R.conf s).st u)).stress = true) (hi := t₂) hc ?_ ?_ s hs hs'
      · intro s a b e
        have e' : R.order s = u := e
        subst e'
        exact fun h => hneed k s (ht.trans a) b.le (hk s a b.le) _ hd
          ((stress_succ R ((hJ _).mono R (by omega)) hur).1 h)
      · intro s a b e h
        have e' : u ≠ R.order s := fun h => e h.symm
        show ¬ (dec ((R.conf (s + 1)).st u)).stress = true
        rw [st_succ_of_ne R e']; exact h)
    w.n 0 m m' le_rfl (by have := RoundsIn.le hn _ _ _ h6; omega) h5
    (fun s _ _ u _ hd => by have := dep_lt F hJ u; omega)
  -- the next activation of a root is an action
  obtain ⟨m₂, hc, h7⟩ := h6
  have l7 : m₂ ≤ t₂ := h7
  obtain ⟨s, a, b, e⟩ := hc ρ
  have e' : R.order s = ρ := e
  subst e'
  have hnone := hcon s (by omega) (by omega)
  have hni : ¬ Inhibited (view (R.conf s) (R.order s)) := by
    rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact hneed (0 + w.n) s (by omega) (by omega) (clear s a (by omega)) _ (by omega) h
    · exact h hρ
  obtain ⟨sh, hsh, ho⟩ := work_out R ((hJ (R.order s)).mono R (by omega))
  have hbi := hfull s (by omega) (by omega) (R.order s)
  have hH := (harvestOf_bounds (P := w.inst.params) (v := view (R.conf s) (R.order s))
    ((energySharing_bounded_legal hw R s).1 _).2).1
  have hdem := w.inst.demand_le (R.order s) ((R.conf s).cnt (R.order s))
  have hsum : ∑ p, sh p = 0 := by
    cases hsh with
    | none _ => simp
    | send q b' hch hb' _ =>
      obtain ⟨j, -, -, hbb, -⟩ := par_of_isChild hw hch
      have := hfull s (by omega) (by omega) j
      rw [hbb] at hb'
      linarith
  have hact : (R.out s).act := by
    rw [ho]
    refine ⟨?_, hni⟩
    rw [hsum, sub_zero]
    show w.inst.demand (R.order s) ((R.conf s).cnt (R.order s)) ≤ (R.conf s).bat (R.order s) + _
    linarith
  have : (R.acts s).use = some ((R.conf s).cnt (R.order s)) := ite_eq_left hact
  rw [hnone] at this
  cases this

end Clauses

end Time

/-- **Theorem 8** (p. 12): for `α ≤ κ`, Energy-Sharing solves the energy distribution problem in
`(2 ⌈κ/α⌉ + 4) n` asynchronous rounds. -/
theorem daymudeTheorem8 : DaymudeTheorem8 := by
  intro P hP
  refine ⟨2 * ⌈P.kappa / P.alpha⌉₊ + 4, fun w hw e => ?_⟩
  subst e
  exact ⟨_, le_rfl, fun R =>
    ⟨energySharing_legalRun hw R, Time.stress_clause R hw hP, Time.acts_every R hw hP⟩⟩

/-- Theorem 8 as a family of claims, one class for each `(κ, α)` with `0 < α ≤ κ`. -/
theorem daymudeTheorem8Indexed : DaymudeTheorem8Indexed := indexed_of_theorem8 daymudeTheorem8

end MobilityMatters.Survey.EnergyDistributionAmoebots.EnergySharing
