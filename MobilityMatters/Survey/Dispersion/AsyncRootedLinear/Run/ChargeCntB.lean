module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.ChargeCnt
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHistFwdFreshAnchor
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.ChargeBPrime

@[expose] public section

/-!
# Runs of `rootedRule`: count (B) after one round (hub task 4095 split)

One-round preservation for the joint charge invariant `CI.Joint` (`Run/ChargeCnt.lean`), used by
`CI.inv_all_of_step` and `rootedRule_chargeOk` in `Run/ChargeInv.lean`. Hypotheses: a graph without
self-loops (`hloop`; with `TC.Loop0Ok` it gives `loop0 = 0`), the traversal certificate `TC.Cert` and the
helper chains `FF.ChainOk` at `t`, the whole joint invariant at `t`, and an unsettled agent at `t` and at
`t + 1`. Restub of 17 Dec (coordinator ruling on the #4444 finding; statement unchanged): the missing clauses are proved run invariants of `BP.aux_all` (`Run/ChargeBPrime.lean`, #4442, done), available at every round `t ≥ t0` from `hroot hinit hloop`: (D0) a pending forward designee has `dep = 0` (`BP.Aux.des`); (UM/UM2) while a member is in Retrace mode every unsettled agent is a forward designee, and a `dmode ≠ 0` forward record in `DEC` names the unsettled agent (`BP.Aux.ret`); the dfs group is with the dep-0 owner (`BP.Aux.at_`). Plan of the #4444 finding: each (B) agent at `t + 1` is (B) at `t` or the unique acknowledger of round `t` (`FF.ch_ackU`); the mixed case via the (B') witness, `CI.CntA` clause 3 and the vacating test without anchored helpers (`BP.vac_false`). Route: a settled agent turns `dep = 1` without an anchored helper only when it stays at its first decision; by the vacating test without anchored helpers (`vacOK`, l.433; depth `1 + depthL + opn > 2`), (B') and Q3, that happens only with `opn = 1` and `f`-depth `1`, and the previous (B) agent then gets its child anchored (helpers stay helpers in mode `0`, `fLab` kept, `FF.ch_cls`).

Proof as written. No helper settles in round `t` while an agent is unsettled at `t + 1` (`BP.h_settle`,
`BP.Aux.ret`), and an unsettled agent settles with `dep = 0` (`BP.Aux.des`). So a (B) agent at `t + 1` is
either (B) at `t` (`CB.cls`, first case) or a settled dep-`0` owner acknowledging its group in round `t`
(second case). Two of the first kind: `CI.CntB` at `t`. Two acknowledgers: `BP.ack_Y`. One of each
(`CB.mix`): take the (B') witness `x` of the (B) agent `c'`. If `x` is settled it is the acknowledger
(`BP.ack_Y`), and `BP.keep` keeps its `dep = 0`, contradicting `dep = 1` at `t + 1`. If `x` is the
pending forward designee, the acknowledgement names `x` as a member with head `lab c`, so its parent
record (`TC.RecOk`) gives `par x = lab c + 1 = lab c' + 1`, hence `c = c'`.

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Thm 2 p. 19 (cf. Lemma 7 p. 18, Alg. 5): count (B) after one round | `CI.cntB_succ` | PROVED (rests on `TC.Cert`, `FF.ChainOk`, `CI.Joint` at `t`, hypotheses of the stub) |
| (helper) a (B) agent at `t + 1` was (B) at `t` or acknowledges with `dep = 0` | `CB.cls` | PROVED |
| (helper) an acknowledger and a (B) agent of round `t` that are both (B) at `t + 1` coincide | `CB.mix` | PROVED |

Model: fair SSYNC atomic LCM (finding A1), co-located lights only. Graphs: no self-loops
([Pattanayak2025OptimalAsync] p. 5 "simple graph").
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- A (B) agent at `t + 1` was (B) at `t`, or it is a settled dep-`0` owner that acknowledges its group
in round `t`. -/
theorem CB.cls {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (hC : FF.ChainOk R t)
    (hA : BP.Aux R t)
    (hH : ∀ g, (R.lt t g).mem.data.val = 3 → (R.lt (t + 1) g).mem.data.val ≠ 1)
    (c : Fin k) (hc1 : (R.lt (t + 1) c).mem.data.val = 1)
    (hcp : 0 < (decode (R.lt (t + 1) c).reg).par)
    (hcd : (decode (R.lt (t + 1) c).reg).dep = 1) (hN' : CI.NoAnch R (t + 1) c) :
    ((R.lt t c).mem.data.val = 1 ∧ 0 < (decode (R.lt t c).reg).par ∧
      (decode (R.lt t c).reg).dep = 1 ∧ CI.NoAnch R t c) ∨
    (BP.Y R t c ∧ ∃ w d, BP.Ack R t c w d) := by
  have hT := FF.ch_tree_t R hroot hinit ht h c (Or.inl hc1)
  have hcpt : 0 < (decode (R.lt t c).reg).par := by
    rw [← (TC.tree_keep R hroot hinit ht h c hT).2.2.1]; exact hcp
  have hN : CI.NoAnch R t c := by
    intro g g3 hg
    have g3' : (R.lt (t + 1) g).mem.data.val = 3 := by
      rcases (TC.tree_keep R hroot hinit ht h g (Or.inr (Or.inl g3))).2.1 (Or.inr g3) with e | e
      · exact absurd e (hH g g3)
      · exact e
    apply hN' g g3'
    rcases FF.ch_cls R hroot hinit ht h hC.1 g (Or.inr g3') with ⟨-, e, -⟩ | ⟨e, -⟩
    · rw [e, hg]
    · omega
  rcases BP.role h c with hc | hc | hc
  · by_cases hd1 : (decode (R.lt t c).reg).dep = 1
    · exact Or.inl ⟨hc, hcpt, hd1, hN⟩
    · have hd0 : (decode (R.lt t c).reg).dep = 0 := by have := hA.dep1 c hc; omega
      rcases BP.ack R h c hc with ⟨-, er⟩ | ⟨w, d, hk⟩
      · rw [er] at hcd; omega
      · exact Or.inr ⟨⟨hc, hcpt, hd0⟩, w, d, hk⟩
  · exfalso
    have hF := (BP.settle2 R h c hc hc1).1
    have := (BP.settle R h c (Or.inl hc) hc1).2.2.2.1
    rw [(hA.des c ⟨hF, hc⟩).1] at this
    omega
  · exact absurd hc1 (hH c hc)

/-- The mixed case: an acknowledger `c` of round `t` that is (B) at `t + 1`, and an agent `c'` that is
(B) at `t` and at `t + 1`, coincide (through the (B') witness of `c'`). -/
theorem CB.mix {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hloop : ∀ x (p : Fin D), p.val < R.G.degree x → R.G.nbr x p ≠ x)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (hC : FF.ChainOk R t)
    (hJ : CI.Joint R t home) (hA : BP.Aux R t) (hu : CI.Uns R t) (c c' : Fin k)
    (hk : ∃ w d, BP.Ack R t c w d) (hcd : (decode (R.lt (t + 1) c).reg).dep = 1)
    (hc'1 : (R.lt t c').mem.data.val = 1) (hc'p : 0 < (decode (R.lt t c').reg).par)
    (hc'd : (decode (R.lt t c').reg).dep = 1) (hN : CI.NoAnch R t c')
    (hN' : CI.NoAnch R (t + 1) c') : c = c' := by
  obtain ⟨w, d, hk⟩ := hk
  obtain ⟨x, hp, hf, hd, hx⟩ := hJ.2.2.1 c' hc'1 hc'p hc'd hN
  rcases hx with hx | ⟨x2, x4, -, xk, xn⟩
  · have hxY : BP.Y R t x := ⟨hx, by omega, hd⟩
    have e := BP.ack_Y R hA.at_ hk hxY
    have hk0 := (BP.keep R hloop hroot hinit ht h hC hJ.2.2.2.1 hA hu c' x hc'1 hN' hp hf hd
      (Or.inl hx)).2.2.1
    rw [← e] at hk0
    omega
  · have hxm : IsMember R t x := Or.inl x2
    have hF : TC.DesigF R t x := ⟨hxm, x4, xk, xn⟩
    obtain ⟨-, -, -, xh, -⟩ := hk.all x hxm
    have p1 := (h.recd.1 x hF).1
    rw [xh, hp] at p1
    exact R.hlab (by omega)

/-- **Count (B) after one round**: at most one settled agent with a parent, `dep = 1` and no anchored helper. -/
theorem CI.cntB_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hloop : ∀ x (p : Fin D), p.val < R.G.degree x → R.G.nbr x p ≠ x)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (hC : FF.ChainOk R t)
    (hJ : CI.Joint R t home) (hu : CI.Uns R t) (hu' : CI.Uns R (t + 1)) :
    CI.CntB R (t + 1) := by
  have hA := (BP.aux_all R hroot hinit hloop t ht).2
  obtain ⟨u1, hu1⟩ := hu'
  have hu1t := FF.ch_role2 R h u1 hu1
  have hH : ∀ g, (R.lt t g).mem.data.val = 3 → (R.lt (t + 1) g).mem.data.val ≠ 1 := by
    intro g g3 g1
    obtain ⟨g4, gm, -⟩ := BP.h_settle R h g g3 g1
    have hF := hA.ret.1 g u1 (Or.inr g3) gm hu1t
    have hm := h.dsync.1 u1 hF.1 hF.2.1 (Or.inr (Or.inl hF.2.2.1))
    exact gm ((h.group.2.1 g u1 (Or.inr g3) hF.1 g4 hF.2.1).2.1.trans hm)
  intro c c' hc1 hc'1 hcp hc'p hcd hc'd hN hN'
  rcases CB.cls R hroot hinit ht h hC hA hH c hc1 hcp hcd hN with ⟨a1, a2, a3, a4⟩ | ⟨aY, ak⟩ <;>
    rcases CB.cls R hroot hinit ht h hC hA hH c' hc'1 hc'p hc'd hN' with
      ⟨b1, b2, b3, b4⟩ | ⟨bY, bk⟩
  · exact hJ.2.1 c c' a1 b1 a2 b2 a3 b3 a4 b4
  · exact (CB.mix R hloop hroot hinit ht h hC hJ hA hu c' c bk hc'd a1 a2 a3 a4 hN).symm
  · exact CB.mix R hloop hroot hinit ht h hC hJ hA hu c c' ak hcd b1 b2 b3 b4 hN'
  · obtain ⟨w, d, hk⟩ := ak
    exact BP.ack_Y R hA.at_ hk bY

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
