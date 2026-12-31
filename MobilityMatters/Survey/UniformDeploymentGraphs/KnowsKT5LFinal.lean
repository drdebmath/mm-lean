module

public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LProtocol
public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LWalk
public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LSep
public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LGath

@[expose] public section

/-!
# Theorem 5 of [Shibata2022Almost], selection phase: Final (hub task #3436 split)

For the learner `KnowsKT5LProtocol.lAlg G C` from a gathered-phase protocol with `GOk G C`:
the read-out: soundness (walk and gathered states read `none`, done states carry `n`); at `Tsw`, case (a) by `sep_final`, `tok_known`, `DynamicSolver.token_dest`, `image_place_eq`, `Places.place_injOn`; case (b) by `gath_run` (common base `x`, distinct ranks, `Places.offs_strict`, `offs_lt`). Use the case split `KnowsKT5LWalk.walk_dichotomy` with `walk_inv`, `KnowsKT5LSep.sep_final`
and `KnowsKT5LGath.gath_run`.

| Source | Lean name | Status |
| --- | --- | --- |
| [Shibata2022Almost] §4.1, Lemma 3, proof of Theorem 5 (pp. 12-15) | `learner_final` | PROVED (via `final_aux`: case split `walk_dichotomy`; case (a) `sep_final` + `tok_known` + `token_dest` + `image_place_eq` + `place_injOn`; case (b) `gath_run` + `offs_add_inj`) |
| helper: the read-out of an encoded state | `lOut_enc`, `lOut_doneSt`, `out_sound` | PROVED |
| helper: distinct offsets from a common base | `offs_add_inj` | PROVED |
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LFinal

open MobilityMatters.Assemble.UniformDeployment
open MobilityMatters.Survey.UniformDeploymentGraphs.Models
open MobilityMatters.Survey.UniformDeploymentGraphs.Places
open MobilityMatters.Survey.UniformDeploymentGraphs.DynamicSolver
open MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5Gathered
open MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LProtocol

/-- **The read-out of an encoded state.** Decoding `s.enc` gives back `s` (`dec_enc`), so `lOut`
reports the four read-out fields `on`, `oδ`, `oβ`, `oρ` in the done phase (`ph = 2`) and `none` in
the walk (`ph = 0`) and gathered (`ph = 1`) phases. `lOut` ignores its ring-size argument: the done
state carries the reported ring size in `on`. -/
theorem lOut_enc (k : ℕ) (s : LSt) :
    lOut k s.enc = if s.ph = 2 then some (s.on, s.oδ, s.oβ, s.oρ) else none := by
  unfold lOut
  rw [dec_enc]

/-- **The read-out of a done state.** A state built by `doneSt a b c d` has phase `2` and read-out
fields `on = a`, `oδ = b`, `oβ = c`, `oρ = d`, so its encoded form reports exactly `some (a, b, c, d)`;
any ring size `k` may be passed, as `lOut` does not use it. `final_aux` uses this to read the tuple
`I i` of every agent off the done states it produces: `(n, offset from the home, base, rank)` in
case (a) (`decideOf`) and, in case (b), the ring size `w.n` with the gathered-phase offset, base and
rank. -/
theorem lOut_doneSt (k a b c d : ℕ) : lOut k (doneSt a b c d).enc = some (a, b, c, d) := by
  rw [lOut_enc]
  simp [doneSt]

/-- A state that is not done, or done with `n`, reports only `n`. -/
theorem out_sound {n k : ℕ} (s : LSt) (h : s.ph ≠ 2 ∨ s.on = n) (I : ℕ × ℕ × ℕ × ℕ)
    (hI : lOut k s.enc = some I) : I.1 = n := by
  rw [lOut_enc] at hI
  by_cases hph : s.ph = 2
  · simp only [hph, ↓reduceIte] at hI
    obtain rfl := Option.some.inj hI
    exact h.resolve_left (not_not.mpr hph)
  · simp [hph] at hI

/-- Distinct ranks below `k` give distinct places from a common base. -/
theorem offs_add_inj {n k : ℕ} [NeZero n] (hk : 0 < k) (hkn : k ≤ n) (x : ZMod n) {a b : ℕ}
    (ha : a < k) (hb : b < k)
    (h : x + ((offs n k a : ℕ) : ZMod n) = x + ((offs n k b : ℕ) : ZMod n)) : a = b := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have h1 := add_left_cancel h
  have h2 : offs n k a = offs n k b := by
    have := congrArg ZMod.val h1
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (offs_lt n k hk hn ha),
      Nat.mod_eq_of_lt (offs_lt n k hk hn hb)] at this
  have hd : 1 ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
  rcases lt_trichotomy a b with hab | hab | hab
  · have := offs_strict n k hkn hk hab
    omega
  · exact hab
  · have := offs_strict n k hkn hk hab
    omega

/-- **`learner_final` over the run `rN`.** The read-out conclusion of `learner_final`, stated for the
synchronous run `rN G C w sch adv` (`hsync`: every agent moves in every round), where `G` is a
gathered-phase protocol that works for `C` (`GOk G C`), `w` is a well-formed instance (`InstanceOk w`),
`w.k ≥ 4` and `adv` is a `KAdversary`. The proof splits on `walk_dichotomy`: if all agents are on one node
in a round `g ≤ 3n`, `gath_run` gives the conclusion through the embedded gathered phase (case (b));
otherwise `sep_final` gives the decision taken after the clockwise tour (case (a)). -/
theorem final_aux (G : GProto) (C : ℕ) (hG : GOk G C) (w : UInstance) (hw : InstanceOk w)
    (hk : 4 ≤ w.k) (sch : USchedule w.k) (adv : KAdversary w.n w.k)
    (hsync : ∀ t i, sch t i = true) :
    (∀ t ≤ Tsw C w.n, ∀ i (I : ℕ × ℕ × ℕ × ℕ),
      lOut w.k ((rN G C w sch adv t).st i) = some I → I.1 = w.n) ∧
    ∃ I : Fin w.k → ℕ × ℕ × ℕ × ℕ,
      (∀ i, lOut w.k ((rN G C w sch adv (Tsw C w.n)).st i) = some (I i)) ∧
      (∀ i, (((I i).2.1 : ℕ) : ZMod w.n) = (rN G C w sch adv (Tsw C w.n)).pos i - w.start i) ∧
      (∀ i, (I i).2.2.2 < w.k) ∧
      (∀ i j, Uset w.n w.k (w.start i + ((I i).2.2.1 : ZMod w.n)) =
        Uset w.n w.k (w.start j + ((I j).2.2.1 : ZMod w.n))) ∧
      Function.Injective fun i =>
        w.start i + ((I i).2.2.1 : ZMod w.n) + ((offs w.n w.k (I i).2.2.2 : ℕ) : ZMod w.n) := by
  have hn3 : 3 ≤ w.n := hw.1
  have : NeZero w.n := ⟨by omega⟩
  have hTsw : 3 * w.n + 2 ≤ Tsw C w.n := by unfold Tsw; omega
  rcases KnowsKT5LWalk.walk_dichotomy G C w hw hk sch adv hsync with
    ⟨g, hg, hgg, hfirst⟩ | ⟨hsep, hprog⟩
  · -- case (b): all agents on one node in round `g ≤ 3n`
    obtain ⟨x, hst, -, hrun, -, hdone⟩ :=
      KnowsKT5LGath.gath_run G C hG w hw hk sch adv hsync g hg hgg hfirst
    obtain ⟨-, -, hkn, -, hRinj, hRlt, hxm, -⟩ := hst
    have hxm' : ∀ i, w.start i + (DynamicSelection.progress (edN G C w sch adv) (w.start i) g : ZMod w.n) = x :=
      hxm
    refine ⟨?_, ?_⟩
    · intro t ht i I hI
      rcases le_or_gt t g with htg | htg
      · obtain ⟨hs, -⟩ := KnowsKT5LWalk.walk_inv G C w hw hk sch adv hsync t (by omega)
          (fun t' h' => hfirst t' (by omega)) i
        rw [hs] at hI
        exact out_sound _ (Or.inl (by simp [wSt])) I hI
      · rcases Nat.lt_or_ge t (Tsw C w.n) with htT | htT
        · obtain ⟨s, rfl⟩ : ∃ s, t = g + 1 + s := ⟨t - g - 1, by omega⟩
          obtain ⟨-, zc, zcc, pd, -, -, -, hs⟩ := hrun s (by omega) i
          rw [hs] at hI
          exact out_sound _ (Or.inl (by simp [gSt])) I hI
        · obtain ⟨δ, -, -, hs⟩ := hdone t htT i
          rw [hs] at hI
          exact out_sound _ (Or.inr rfl) I hI
    · have hD := fun i => hdone (Tsw C w.n) le_rfl i
      choose δ hδlt hδ hδst using hD
      refine ⟨fun i => (w.n, δ i, DynamicSelection.progress (edN G C w sch adv) (w.start i) g,
        rkOf w i (DynamicSelection.progress (edN G C w sch adv) (w.start i) g)), ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        rw [hδst i, lOut_doneSt]
      · intro i
        exact hδ i
      · intro i
        exact hRlt i
      · intro i j
        show Uset w.n w.k (w.start i + (DynamicSelection.progress (edN G C w sch adv) (w.start i) g : ZMod w.n)) =
          Uset w.n w.k (w.start j + (DynamicSelection.progress (edN G C w sch adv) (w.start j) g : ZMod w.n))
        rw [hxm' i, hxm' j]
      · intro i j hij
        have hij' : x + ((offs w.n w.k (rkOf w i (DynamicSelection.progress (edN G C w sch adv) (w.start i) g)) :
            ℕ) : ZMod w.n) = x + ((offs w.n w.k (rkOf w j (DynamicSelection.progress (edN G C w sch adv)
              (w.start j) g)) : ℕ) : ZMod w.n) := by
          have h3 : w.start i + (DynamicSelection.progress (edN G C w sch adv) (w.start i) g :
              ZMod w.n) + ((offs w.n w.k (rkOf w i (DynamicSelection.progress (edN G C w sch adv)
                (w.start i) g)) : ℕ) : ZMod w.n) =
              w.start j + (DynamicSelection.progress (edN G C w sch adv) (w.start j) g :
              ZMod w.n) + ((offs w.n w.k (rkOf w j (DynamicSelection.progress (edN G C w sch adv)
                (w.start j) g)) : ℕ) : ZMod w.n) := hij
          rw [hxm' i, hxm' j] at h3
          exact h3
        exact hRinj (offs_add_inj (by omega) hkn x (hRlt i) (hRlt j) hij')
  · -- case (a): never all on one node up to round `3n`
    have hfin := KnowsKT5LSep.sep_final G C w hw hk sch adv hsync hsep
    set H := HsN w with hH
    have hcard : H.card = w.k := KnowsKT5LWalk.HsN_card w hw
    have hHpos : 0 < H.card := by rw [hcard]; omega
    have hmem : ∀ i, w.start i ∈ H := KnowsKT5LWalk.start_mem w
    have hkn := fun i => tok_known H (w.start i) hn3 hcard (hmem i) _ (hprog i)
    refine ⟨?_, ?_⟩
    · intro t ht i I hI
      rcases le_or_gt t (3 * w.n) with ht3 | ht3
      · obtain ⟨hs, -⟩ := KnowsKT5LWalk.walk_inv G C w hw hk sch adv hsync t ht3
          (fun t' h' => hsep t' (by omega)) i
        rw [hs] at hI
        exact out_sound _ (Or.inl (by simp [wSt])) I hI
      · rw [(hfin t (by omega) i).1] at hI
        exact out_sound _ (Or.inr rfl) I hI
    · have hU : ∀ i, Uset w.n w.k (w.start i + chooseBase (rot (w.start i) H)) =
          Uset w.n w.k (chooseBase H) := by
        intro i
        have e1 := image_place_eq H (w.start i + chooseBase (rot (w.start i) H))
        have e2 := image_place_eq H (chooseBase H)
        rw [hcard] at e1 e2
        rw [← e1, ← e2]
        apply Finset.image_congr
        intro y _
        exact (token_dest H hHpos (w.start i)).2 y
      have hdest : ∀ i, w.start i + (((chooseBase (rot (w.start i) H)).val : ℕ) : ZMod w.n) +
          ((offs w.n w.k (rank (rot (w.start i) H) (chooseBase (rot (w.start i) H)) 0) : ℕ) :
            ZMod w.n) = place H (chooseBase H) (w.start i) := by
        intro i
        have e := (token_dest H hHpos (w.start i)).1
        rw [hcard] at e
        rw [ZMod.natCast_zmod_val, add_assoc]
        exact e
      refine ⟨fun i => (w.n, DynamicSelection.progress (edN G C w sch adv) (w.start i) (3 * w.n) % w.n,
        (chooseBase (rot (w.start i) H)).val,
        rank (rot (w.start i) H) (chooseBase (rot (w.start i) H)) 0), ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        rw [(hfin _ (by omega) i).1, decideOf, lOut_doneSt, (hkn i).2]
      · intro i
        show ((DynamicSelection.progress (edN G C w sch adv) (w.start i) (3 * w.n) % w.n : ℕ) : ZMod w.n) = _
        rw [(hfin _ (by omega) i).2, DynamicSolver.walk_eq_add, ZMod.natCast_mod,
          add_sub_cancel_left]
      · intro i
        have h0 : (0 : ZMod w.n) ∈ rot (w.start i) H :=
          Finset.mem_image.mpr ⟨w.start i, hmem i, sub_self _⟩
        have h1 := rank_lt_card (b := chooseBase (rot (w.start i) H)) h0
        have h2 : (rot (w.start i) H).card ≤ H.card := Finset.card_image_le
        show rank (rot (w.start i) H) (chooseBase (rot (w.start i) H)) 0 < w.k
        omega
      · intro i j
        show Uset w.n w.k (w.start i + (((chooseBase (rot (w.start i) H)).val : ℕ) : ZMod w.n)) =
          Uset w.n w.k (w.start j + (((chooseBase (rot (w.start j) H)).val : ℕ) : ZMod w.n))
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hU i, hU j]
      · intro i j hij
        have hij' : place H (chooseBase H) (w.start i) = place H (chooseBase H) (w.start j) := by
          rw [← hdest i, ← hdest j]
          exact hij
        exact hw.2.2.2 (place_injOn H (by rw [hcard]; exact hw.2.2.1) _ (hmem i) (hmem j) hij')

/-- **The read-out**: every reported ring size is `n`, and at the switch round every agent
reports its node minus its home, a common evenly spread set and distinct destinations. -/
theorem learner_final (G : GProto) (C : ℕ) (hG : GOk G C) (w : UInstance) (hw : InstanceOk w)
    (hk : 4 ≤ w.k) (sch : USchedule w.k) (adv : KAdversary w.n w.k)
    (hsch : SchedOk axes_dynamic_ring_almost sch) (hadv : AdvOkN axes_dynamic_ring_almost adv) :
    (∀ t ≤ Tsw C w.n, ∀ i (I : ℕ × ℕ × ℕ × ℕ),
      lOut w.k ((runN (lAlg G C) axes_dynamic_ring_almost.direction w sch adv t).st i) = some I →
        I.1 = w.n) ∧
    ∃ I : Fin w.k → ℕ × ℕ × ℕ × ℕ,
      (∀ i, lOut w.k ((runN (lAlg G C) axes_dynamic_ring_almost.direction w sch adv
        (Tsw C w.n)).st i) = some (I i)) ∧
      (∀ i, (((I i).2.1 : ℕ) : ZMod w.n) =
        (runN (lAlg G C) axes_dynamic_ring_almost.direction w sch adv (Tsw C w.n)).pos i -
          w.start i) ∧
      (∀ i, (I i).2.2.2 < w.k) ∧
      (∀ i j, Uset w.n w.k (w.start i + ((I i).2.2.1 : ZMod w.n)) =
        Uset w.n w.k (w.start j + ((I j).2.2.1 : ZMod w.n))) ∧
      Function.Injective fun i =>
        w.start i + ((I i).2.2.1 : ZMod w.n) + ((offs w.n w.k (I i).2.2.2 : ℕ) : ZMod w.n) := by
  have hsync : ∀ t i, sch t i = true := hsch
  exact final_aux G C hG w hw hk sch adv hsync

end MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LFinal
