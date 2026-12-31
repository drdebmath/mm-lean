module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.ChargeCnt
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHistFwdFreshAnchor
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.ChargeQ3S
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.ChargeBPrime

@[expose] public section

/-!
# Runs of `rootedRule`: clause Q3 (Can-Vacate) after one round (hub task 4095 split)

One-round preservation for the joint charge invariant `CI.Joint` (`Run/ChargeCnt.lean`), used by
`CI.inv_all_of_step` and `rootedRule_chargeOk` in `Run/ChargeInv.lean`. Hypotheses: a graph without
self-loops (`hloop`; with `TC.Loop0Ok` it gives `loop0 = 0`), the traversal certificate `TC.Cert` and the
helper chains `FF.ChainOk` at `t`, the whole joint invariant at `t`, and an unsettled agent at `t` and at
`t + 1`, and the ghost homes of helpers are their homes at `t` (`FF.LfQ`, carried by the caller with `FF.lf_q_succ`). Restub of 17 Dec (coordinator ruling on the #4443 finding): use `CI.q3s_all` (`Run/ChargeQ3S.lean`: port-`0` neighbours of the homes of depth-2 helpers are visited) for a designee that settles on an unvisited node (`TC.HomesOk`, last clause), and `BP.aux_all` (`Run/ChargeBPrime.lean`, proved) for the dfs-group facts. Plan of #4443: a vacating owner has `dep = 0` and a parent and is the only one (`CI.CntA`), and no member executes in its round (`FF.AckS`); otherwise helpers keep `fLab` (`FF.ch_cls`, `FF.ch_ackU`), an old settled `y` keeps `par` and `dep`, and `TC.nextHome` keeps the homes of helpers. Hand argument (notes of #4095, part 1 (5b)): a helper of `f`-depth `2` had `opn` covering every `R0` port at index at least its forward index (`probeOrder`, Alg. 4); earlier ones were visited and departed, so they vacated with depth `1`.

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Thm 2 p. 19 (cf. Lemma 7 p. 18, Alg. 5): Q3 after one round | `CI.q3_succ` | PROVED |

Model: fair SSYNC atomic LCM (finding A1), co-located lights only. Graphs: no self-loops
([Pattanayak2025OptimalAsync] p. 5 "simple graph").
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- **Q3 after one round**, for the next ghost homes `TC.nextHome`. -/
theorem CI.q3_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hloop : ∀ x (p : Fin D), p.val < R.G.degree x → R.G.nbr x p ≠ x)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (hC : FF.ChainOk R t)
    (hJ : CI.Joint R t home) (hq : FF.LfQ R t home) (hu : CI.Uns R t) (hu' : CI.Uns R (t + 1)) :
    CI.Q3 R (t + 1) (TC.nextHome R (t + 1) home) := by
  intro y a b p hy1 hypar hydep ha3 hb3 hfl hp0 hpd heq
  have hA := (BP.aux_all R hroot hinit hloop t ht).2
  have hS := (CI.q3s_all R hloop hroot hinit t ht hu).1
  have back : ∀ c, (R.lt (t + 1) c).mem.data.val = 3 →
      ((R.lt t c).mem.data.val = 3 ∧
        (decode (R.lt (t + 1) c).reg).fLab = (decode (R.lt t c).reg).fLab) ∨
      ((R.lt t c).mem.data.val = 1 ∧ ∃ w d, BP.Ack R t c w d) := by
    intro c hc
    rcases FF.ch_cls R hroot hinit ht h hC.1 c (Or.inr hc) with ⟨_, hf, h3⟩ | ⟨h1, _⟩
    · exact Or.inl ⟨h3 hc, hf⟩
    · rcases BP.ack R h c h1 with ⟨h1', _⟩ | ⟨w, d, hk⟩
      · omega
      · exact Or.inr ⟨h1, w, d, hk⟩
  have hY : BP.Y R (t + 1) y := ⟨hy1, hypar, hydep⟩
  rcases BP.Yback R hroot hinit ht hloop h y hY with ⟨hYt, _⟩ | ⟨hF, _, hAck⟩
  · have noV : ∀ c, (R.lt (t + 1) c).mem.data.val = 3 → (R.lt t c).mem.data.val = 3 ∧
        (decode (R.lt (t + 1) c).reg).fLab = (decode (R.lt t c).reg).fLab := by
      intro c hc
      rcases back c hc with h' | ⟨_, w, d, hk⟩
      · exact h'
      · exfalso
        have e := BP.ack_Y R hA.at_ hk hYt
        subst e
        omega
    obtain ⟨ha3t, hfa⟩ := noV a ha3
    obtain ⟨hb3t, _⟩ := noV b hb3
    have hpos : R.pos (t + 1) y = R.pos t y := by
      rcases Q.ack2 R h y hYt.1 with ⟨_, _, hp⟩ | ⟨_, _, _, hp, _⟩ <;> exact hp
    have hna : TC.nextHome R (t + 1) home a = home a :=
      (TC.tree_keep R hroot hinit ht h a (Or.inr (Or.inl ha3t))).2.2.2.2.2.2.1
    exact hJ.2.2.2.1 y a b p hYt.1 hYt.2.1 hYt.2.2 ha3t hb3t (by rw [← hfa]; exact hfl) hp0
      (by rw [← hpos]; exact hpd) (by rw [← hpos, heq, hna])
  · have noV : ∀ c, (R.lt (t + 1) c).mem.data.val = 3 → (R.lt t c).mem.data.val = 3 ∧
        (decode (R.lt (t + 1) c).reg).fLab = (decode (R.lt t c).reg).fLab := by
      intro c hc
      rcases back c hc with h' | ⟨_, w, d, hk⟩
      · exact h'
      · exact absurd hAck (hk.all y hF.1.1).2.2.2.2
    obtain ⟨ha3t, hfa⟩ := noV a ha3
    obtain ⟨hb3t, _⟩ := noV b hb3
    have hna : TC.nextHome R (t + 1) home a = home a :=
      (TC.tree_keep R hroot hinit ht h a (Or.inr (Or.inl ha3t))).2.2.2.2.2.2.1
    have hny : TC.nextHome R (t + 1) home y = home y :=
      (TC.tree_keep R hroot hinit ht h y (Or.inr (Or.inr hF.1))).2.2.2.2.2.2.1
    have hposy : R.pos (t + 1) y = home y := by
      rw [← hny]; unfold TC.nextHome; simp [hy1]
    have hv := hS a b (home a) (R.pos (t + 1) y) p (hq a ha3t).1 hb3t
      (by rw [← hfa]; exact hfl) hp0 hpd (by rw [heq, hna])
    rw [hposy] at hv
    exact h.homes.2.2.2 y hF.1 hv

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
