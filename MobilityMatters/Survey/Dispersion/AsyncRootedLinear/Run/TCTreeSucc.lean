module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificateDefs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCTreeStep
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCTreeAck

@[expose] public section

/-!
# Runs of `rootedRule`: the traversal certificate, clauses `OwnTree`, `ParPortOk`, `RecOk` after one round (hub task 3722 split)

[Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: the tree records I1-I5, the parent ports (#3680) and the records M1/M2.  Part of the round preservation
`TC.cert_succ` of the joint certificate `TC.Cert` (`Run/TraversalCertificateDefs.lean`, 28 fields
after the restub rulings of 14 Dec on #3722; the hypothesis `h` carries all of them).
Restub 14 Dec (after the first #3739 block): `TC.RecOk` M1 now also records `last = 0` for a designated
forward member (`(h.recd.1 c hc).2.2.2`), so a DesigF member settling with `homeOnly` has no child
and I4 is kept at `t + 1`.
Restub 14 Dec (after the second #3739 block, ruling 17:42): `TC.Cert` has clause 17
`h.root : TC.RootOk` (the agent of label `0` is settled, `data = 1`, with `par = 0`).  The #3741
fragment (a helper of label `0` designating itself) violates it, so every designated forward member
differs from the owner `o` that designates it, and I3 for the designee goes through.

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `OwnTree` holds at round `t + 1` | `TC.tree_succ` | PROVED (from `TC.tree_keep`/`TC.tree_fresh` of #3841 and `TC.tree_last` of #3842) |
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `ParPortOk` holds at round `t + 1` | `TC.port_succ` | PROVED (from #3841) |
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `RecOk` holds at round `t + 1` | `TC.rec_succ` | PROVED (from #3841 and #3842) |
| (helpers) `nextHome` of a pending agent; one move and back; owner is tree agent | `TC.ts_nh_pend`, `TC.ts_back`, `TC.ts_tree_of_owner` | PROVED |

Proof: I1 and I2 hold by the definition of `TC.nextHome`.  A tree agent at `t + 1` was one at `t`
with the same `par/pAt/pPort/sib` and home (`TC.tree_keep`, then I3, I5, `ParPortOk` and M1 at `t`
carry over, the parent being an owner whose home is kept), or it is a fresh forward designee
(`TC.tree_fresh`: its parent is the owner `o` of its head, of home its node; `pAt = dport` is a valid
port and `pPort` the reverse port; its sibling record is the last child of `o`, I4 at `t`).  I4 and M2
at `t + 1` are `TC.tree_last` and `TC.rec_m2` (the acknowledgement).

Model: fair SSYNC atomic LCM (engine finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- The updated home of a pending designated agent is its target. -/
theorem TC.ts_nh_pend {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t' : ℕ)
    (home : Fin k → Fin n) (c : Fin k) (hp : TC.Pending R t' c) :
    TC.nextHome R t' home c = TC.mvP R.G (R.pos t' c) (decode (R.lt t' c).reg).dport := by
  have hne : ¬ (R.lt t' c).mem.data.val = 1 := by
    rcases hp.1 with h | h <;> omega
  unfold TC.nextHome
  rw [ite_eq_right hne, ite_eq_left hp]

/-- One move through a valid port and back through the reverse port. -/
theorem TC.ts_back {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (v : Fin n) (q : ℕ)
    (hq : q < R.G.degree v) :
    TC.mvP R.G (TC.mvP R.G v q) (sh_revOf (R.G.rev v) q) = v := by
  have hd := lt_of_lt_of_le hq (R.G.degree_le v)
  let p : Fin D := ⟨q, hd⟩
  simp only [TC.mvP, toAct, sh_revOf, dite_eq_left hd, stepTo]
  rw [dite_eq_left (R.G.rev v p).isLt]
  exact R.G.rev_spec v p hq

theorem TC.ts_tree_of_owner {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (a : Fin k) (h : (R.lt t a).mem.data.val = 1 ∨ (R.lt t a).mem.data.val = 3) :
    TC.TreeAg R t a :=
  h.elim Or.inl (fun h3 => Or.inr (Or.inl h3))

/-- **`OwnTree` after one round**: from the certificate at round `t` (after the start phase), the
clause holds at `t + 1` with the updated homes `TC.nextHome` and stamps `TC.nextDisc`. -/
theorem TC.tree_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.OwnTree R (t + 1) (TC.nextHome R (t + 1) home) := by
  refine ⟨?_, ?_, ?_, TC.tree_last R hroot hinit ht h (fun c hc =>
    ⟨(TC.tree_keep R hroot hinit ht h c hc).1, (TC.tree_keep R hroot hinit ht h c hc).2.2.1,
      (TC.tree_keep R hroot hinit ht h c hc).2.2.2.1⟩), ?_⟩
  · intro c hc
    unfold TC.nextHome
    rw [ite_eq_left hc]
  · intro c hp
    exact TC.ts_nh_pend R (t + 1) home c hp
  · intro c hc hp
    by_cases hT : TC.TreeAg R t c
    · obtain ⟨-, -, hpar, hpAt, hpPort, -, hhome, -⟩ := TC.tree_keep R hroot hinit ht h c hT
      rw [hpar] at hp ⊢
      rw [hpAt, hpPort, hhome]
      obtain ⟨a, hla, hra, h1, h2⟩ := h.tree.2.2.1 c hT hp
      obtain ⟨-, hrolea, -, -, -, -, hha, -⟩ :=
        TC.tree_keep R hroot hinit ht h a (TC.ts_tree_of_owner R t a hra)
      exact ⟨a, hla, hrolea hra, by rw [hha]; exact h1, by rw [hha]; exact h2⟩
    · obtain ⟨hD, hpos, o, -, hro, hho, hpar, hpAt, hlt, hpP, -, -⟩ :=
        TC.tree_fresh R hroot hinit ht h c hc hT
      obtain ⟨-, hroleo, -, -, -, -, hho', -⟩ :=
        TC.tree_keep R hroot hinit ht h o (TC.ts_tree_of_owner R t o hro)
      have hP : TC.Pending R (t + 1) c := ⟨hD.1, hD.2.1, hD.2.2.2, Or.inl hD.2.2.1⟩
      refine ⟨o, hpar.symm, hroleo hro, ?_, ?_⟩
      · rw [TC.ts_nh_pend R (t + 1) home c hP, hho', hpos, hpAt, hho]
      · rw [TC.ts_nh_pend R (t + 1) home c hP, hho', hpos, hpP, hho]
        exact (TC.ts_back R _ _ hlt).symm
  · intro c hc hs
    by_cases hT : TC.TreeAg R t c
    · obtain ⟨-, -, hpar, -, -, hsib, -, -⟩ := TC.tree_keep R hroot hinit ht h c hT
      rw [hsib] at hs ⊢
      rw [hpar]
      obtain ⟨c'', hT'', hp'', hq''⟩ := h.tree.2.2.2.2 c hT hs
      obtain ⟨hT2, -, hpar2, hpAt2, -⟩ := TC.tree_keep R hroot hinit ht h c'' hT''
      exact ⟨c'', hT2, hpar2.trans hp'', by rw [hpAt2]; exact hq''⟩
    · obtain ⟨-, -, o, -, hro, -, hpar, -, -, -, hsib, -⟩ :=
        TC.tree_fresh R hroot hinit ht h c hc hT
      rw [hsib] at hs ⊢
      rw [hpar]
      obtain ⟨c'', hT'', hp'', hq''⟩ := h.tree.2.2.2.1 o hro hs
      obtain ⟨hT2, -, hpar2, hpAt2, -⟩ := TC.tree_keep R hroot hinit ht h c'' hT''
      exact ⟨c'', hT2, hpar2.trans hp'', by rw [hpAt2]; exact hq''⟩

/-- **`ParPortOk` after one round**: from the certificate at round `t` (after the start phase), the
clause holds at `t + 1` with the updated homes `TC.nextHome` and stamps `TC.nextDisc`. -/
theorem TC.port_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.ParPortOk R (t + 1) (TC.nextHome R (t + 1) home) := by
  intro c a hc hp hla
  by_cases hT : TC.TreeAg R t c
  · obtain ⟨-, -, hpar, hpAt, hpPort, -, -, -⟩ := TC.tree_keep R hroot hinit ht h c hT
    rw [hpar] at hp hla
    rw [hpAt, hpPort]
    obtain ⟨a0, hla0, hra0, -, -⟩ := h.tree.2.2.1 c hT hp
    have ha : a = a0 := R.hlab (by omega)
    have hTa : TC.TreeAg R t a := by
      rw [ha]; exact TC.ts_tree_of_owner R t a0 hra0
    obtain ⟨-, -, -, -, -, -, hha, -⟩ := TC.tree_keep R hroot hinit ht h a hTa
    rw [hha]
    exact h.port c a hT hp hla
  · obtain ⟨-, -, o, -, hro, hho, hpar, hpAt, hlt, hpP, -, -⟩ :=
      TC.tree_fresh R hroot hinit ht h c hc hT
    have ha : a = o := R.hlab (by omega)
    obtain ⟨-, -, -, -, -, -, hho', -⟩ :=
      TC.tree_keep R hroot hinit ht h o (TC.ts_tree_of_owner R t o hro)
    rw [ha, hho', hho, hpP, hpAt]
    have hD : (decode (R.lt (t + 1) c).reg).dport < D := lt_of_lt_of_le hlt (R.G.degree_le _)
    refine ⟨hD, hlt, ?_⟩
    simp only [sh_revOf, dite_eq_left hD]

/-- **`RecOk` after one round** (M1 incl. `last = 0`, M2): from the certificate at round `t`
(after the start phase), the clause holds at `t + 1`. -/
theorem TC.rec_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.RecOk R (t + 1) := by
  refine ⟨?_, TC.rec_m2 R hroot hinit ht h⟩
  intro c hc
  have hT1 : TC.TreeAg R (t + 1) c := Or.inr (Or.inr hc)
  by_cases hT : TC.TreeAg R t c
  · obtain ⟨-, -, -, -, -, -, -, hdes⟩ := TC.tree_keep R hroot hinit ht h c hT
    obtain ⟨hDt, hpos, hreg⟩ := hdes hc
    rw [hreg, hpos]
    exact h.recd.1 c hDt
  · obtain ⟨-, hpos, o, hlo, -, -, hpar, hpAt, -, hpP, -, hlast⟩ :=
      TC.tree_fresh R hroot hinit ht h c hT1 hT
    exact ⟨by rw [hpar, hlo], hpAt, by rw [hpos]; exact hpP, hlast⟩

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
