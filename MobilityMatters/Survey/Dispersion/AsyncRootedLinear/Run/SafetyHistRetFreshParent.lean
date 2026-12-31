module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHistFwdFreshDefs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificate

@[expose] public section

/-!
# Runs of `rootedRule`: parent records are exact (hub task 3551 split)

Piece of `ret_fresh` (hub task 3551, `Run/SafetyHistRetFresh.lean`): a fresh retrace decision targets
a node with no settled agent.  `ret_fresh` is assembled (compiled) from `RF.ret_fresh_source`,
`RF.parent_exact`, `RF.no_settle_home` and `FF.locFacts` (#3655): the target of `i` is its home `x`
(`FF.HomeAt`), and nobody is settled on `x` at round `t + 1`.  Model: fair SSYNC atomic LCM (finding A1).

Proof (route of `FF.lf_main`, #3655): before the end of the start phase (`Inv`) nobody is a helper,
so both claims are vacuous.  From the end of the start phase on, the traversal certificate `TC.Cert`
(#3722) holds with ghost homes `home`, and `FF.LfQ` identifies the ghost home of a helper with its
`FF.HomeAt` home.  `OwnTree` I1 puts a settled agent on its ghost home, and `OwnTree` I3 gives the
parent `a` (unique by label injectivity) with `home c = mvP (home a) pAt` and
`home a = mvP (home c) pPort`.

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 5/6 for `rootedRule`: the parent records `par`/`pAt`/`pPort` written at a forward move stay exact (a settled agent stands on its home) | `RF.parent_exact` | PROVED |
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- Both claims from the certificate at round `t` and the ghost-home identification `FF.LfQ`. -/
theorem RF.pe_of_cert {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (hq : FF.LfQ R t home) :
    (∀ h x o, FF.HomeAt R t h x → (R.lt t o).mem.data.val = 1 →
      (decode (R.lt t h).reg).par = R.lab o + 1 →
      FF.nbrN R.G (R.pos t o) (decode (R.lt t h).reg).pAt = x) ∧
    (∀ h x o, FF.HomeAt R t h x → (R.lt t o).mem.data.val = 1 →
      (decode (R.lt t o).reg).par = R.lab h + 1 →
      FF.nbrN R.G (R.pos t o) (decode (R.lt t o).reg).pPort = x) := by
  have hx : ∀ j x, FF.HomeAt R t j x → x = home j := by
    intro j x hj
    obtain ⟨h3, s, hs, hsx, hno⟩ := hj
    exact (hq j h3).2 s x hs hsx hno
  refine ⟨fun c x o hc ho hpar => ?_, fun c x o hc ho hpar => ?_⟩
  · have hxc := hx c x hc
    obtain ⟨a, hla, -, hca, -⟩ :=
      h.tree.2.2.1 c (Or.inr (Or.inl hc.1)) (by rw [hpar]; omega)
    have hao : a = o := R.hlab (by omega)
    subst hao
    have hpo : R.pos t a = home a := h.tree.1 a ho
    show TC.mvP R.G (R.pos t a) (decode (R.lt t c).reg).pAt = x
    rw [hpo, ← hca, hxc]
  · have hxc := hx c x hc
    obtain ⟨a, hla, -, -, hac⟩ :=
      h.tree.2.2.1 o (Or.inl ho) (by rw [hpar]; omega)
    have hac' : a = c := R.hlab (by omega)
    subst hac'
    have hpo : R.pos t o = home o := h.tree.1 o ho
    show TC.mvP R.G (R.pos t o) (decode (R.lt t o).reg).pPort = x
    rw [hpo, ← hac, hxc]

/-- **Parent records are exact**: (1) if the helper `h` has home `x` and records `par = lab o + 1` for a
settled agent `o`, then port `pAt` of `o`'s node leads to `x`; (2) if a settled agent `o` records
`par = lab h + 1` for a helper `h` with home `x`, then port `pPort` of `o`'s node leads to `x`. -/
theorem RF.parent_exact {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) (t : ℕ) (hgood : ∀ s ≤ t, Good R s) :
    (∀ h x o, FF.HomeAt R t h x → (R.lt t o).mem.data.val = 1 →
      (decode (R.lt t h).reg).par = R.lab o + 1 →
      FF.nbrN R.G (R.pos t o) (decode (R.lt t h).reg).pAt = x) ∧
    (∀ h x o, FF.HomeAt R t h x → (R.lt t o).mem.data.val = 1 →
      (decode (R.lt t o).reg).par = R.lab h + 1 →
      FF.nbrN R.G (R.pos t o) (decode (R.lt t o).reg).pPort = x) := by
  classical
  clear hgood
  obtain ⟨t1, h1, -⟩ := rootedRule_init R hroot
  have hex : ∃ t, ∀ i, (R.lt t i).mem.data.val ≠ 0 := by
    refine ⟨t1, fun i h0 => ?_⟩
    have hr := congrArg View.role (h1.2 i)
    have hv : (viewOf (R.lt t1 i)).role = (R.lt t1 i).mem.data.val := rfl
    rw [hv, h0] at hr
    split_ifs at hr
  have hbefore : ∀ s < Nat.find hex, ∃ j, (R.lt s j).mem.data.val = 0 := by
    intro s hs
    have := Nat.find_min hex hs
    push Not at this
    exact this
  have hpre : ∀ s ≤ Nat.find hex, Inv R s := fun s hs =>
    (inv_run R hroot s (fun u hu => hbefore u (by omega))).1
  have hinit : InitState R (Nat.find hex) := by
    refine ⟨(hpre _ le_rfl).1, fun i => ?_⟩
    rcases (hpre _ le_rfl).2 i with h | h
    · exact absurd (congrArg View.role h) (Nat.find_spec hex i)
    · rw [h]; rfl
  by_cases htt : Nat.find hex ≤ t
  · obtain ⟨home, disc, h, hq⟩ := FF.lf_after R hroot hpre hinit t htt
    exact RF.pe_of_cert R t h hq
  · have hno3 : ∀ j, (R.lt t j).mem.data.val ≠ 3 := by
      intro j e
      rcases FF.lf_inv_role R (hpre t (by omega)) j with h' | ⟨h', -⟩ | h' <;> omega
    exact ⟨fun c _ _ hc => absurd hc.1 (hno3 c), fun c _ _ hc => absurd hc.1 (hno3 c)⟩

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
