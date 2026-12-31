module

public import MobilityMatters.Survey.BlackHoleSearch.TokensFMovesInv
public import MobilityMatters.Survey.BlackHoleSearch.TokensFGood

@[expose] public section

/-!
# `dobrevProtocolF`, Lemma 9 invariant through `execF`, R4 and the guard (hub #3364 split)

Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013): computational step (p. 31), R4
trigger (p. 35), Lemma 9's proof (p. 40). Protocol `TokensProtocolFaithful.dobrevProtocolF`.
Repairs the cancelled #3216 file `TokensMovesSafeExec` (not imported): R4 is applied only at a
step boundary, where `abort = false` (`AgOKB`), and `execF` stops before its fuel runs out
(`ExecStopsF`, from the grammar of `TokensFGood`), so every `.act` result is a boundary memory.

| source | Lean name | status |
|---|---|---|
| p. 31: control frames until an atomic step keep the invariant | `execF_resOK` | PROVED (from the frame hypothesis `hall`) |
| R4 trigger (p. 35) at a step boundary | `r4autoF_agOKB` | PROVED |
| the reply of `dobrevProtocolF` at an invariant point | `RuleOKF`, `rule_okF` | DEFINED; PROVED (from the frame hypothesis `hall`) |
| helpers: `step1F`/`execF` keep `trace` and `pending`; `execF` that stops is not `.ctl` | `step1F_tp`, `execF_tp`, `execF_not_ctl`, `r4autoF_tp` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensFExec
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation TokensProtocolTraceSound TokensProtocolFaithful
open TokensInterpreterGoodIni TokensFMovesInv TokensFGood

/-- `step1F` keeps `trace` and `pending` (R-A changes only the storeroom flags). -/
theorem step1F_tp (N Δ : ℕ) (v : NView) (m : Mem) (f : Fr) : SR m (step1F N Δ v m f) := by
  unfold step1F
  split
  · dsimp only
    split_ifs <;> exact ⟨rfl, rfl⟩
  · split_ifs <;> exact ⟨rfl, rfl⟩
  · exact step1_tp N Δ v m _

/-- `execF` keeps `trace` and `pending`. -/
theorem execF_tp (N Δ : ℕ) (v : NView) : ∀ (f : ℕ) (m : Mem), SR m (execF N Δ v f m)
  | 0, m => ⟨rfl, rfl⟩
  | f + 1, m => by
    rcases hs : m.stk with _ | ⟨fr, rest⟩
    · simp only [execF, hs]
      exact ⟨rfl, rfl⟩
    · have key := step1F_tp N Δ v { m with stk := rest } fr
      simp only [execF, hs]
      rcases hr : step1F N Δ v { m with stk := rest } fr with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
      · rw [hr] at key; exact key
      · rw [hr] at key
        exact SR_trans _ (execF_tp N Δ v f m') key.1 key.2
      · rw [hr] at key; exact key

/-- An `execF` run that stops before its fuel runs out does not end on a control result. -/
theorem execF_not_ctl (N Δ : ℕ) (v : NView) :
    ∀ (f : ℕ) (m m' : Mem), ExecStopsF N Δ v f m → execF N Δ v f m ≠ .ctl m'
  | 0, _, _, h => h.elim
  | f + 1, m, m', h => by
    rcases hs : m.stk with _ | ⟨fr, rest⟩
    · simp only [execF, hs]
      exact Res.noConfusion
    · simp only [ExecStopsF, hs] at h
      simp only [execF, hs]
      rcases hr : step1F N Δ v { m with stk := rest } fr with ⟨o, a, wf, m1⟩ | m1 | ⟨g, m1⟩
      · exact Res.noConfusion
      · rw [hr] at h
        exact execF_not_ctl N Δ v f m1 m' h
      · exact Res.noConfusion

/-- R4 keeps `trace` and `pending`. -/
theorem r4autoF_tp (u : NView) (m : Mem) :
    (r4autoF u m).trace = m.trace ∧ (r4autoF u m).pending = m.pending := by
  unfold r4autoF
  split <;> exact ⟨rfl, rfl⟩

/-- `execF` from an invariant memory that stops gives an invariant result, given every frame
keeps the invariant. -/
theorem execF_resOK (w : GraphInst) (b : Fin w.n) (N Δ : ℕ) (hall : ∀ f, StepPresF w b N Δ f)
    (v : NView) : ∀ (fuel : ℕ) (z : Fin w.n) (e : Option ℕ) (m : Mem),
      AgOK w b z e m → TraceBack w b z m.trace → v.degree = w.G.degree z → v.entry = e →
      ExecStopsF N Δ v fuel m → ResOK w b z e (execF N Δ v fuel m) := by
  intro fuel
  induction fuel with
  | zero =>
    intro z e m _ _ _ _ hst
    exact hst.elim
  | succ f ih =>
    intro z e m hA hT hd he hst
    rcases hs : m.stk with _ | ⟨fr, rest⟩
    · exact absurd hs (stk_ne_nil_of_agOK hA)
    · have hR := hall fr z e m rest v hA hT hs hd he
      have hS := step1F_tp N Δ v { m with stk := rest } fr
      simp only [ExecStopsF, hs] at hst
      simp only [execF, hs]
      rcases hr : step1F N Δ v { m with stk := rest } fr with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
      · rw [hr] at hR; exact hR
      · rw [hr] at hR hS hst
        exact ih z e m' hR (by rw [hS.1]; exact hT) hd he hst
      · rw [hr] at hR; exact hR

/-- The automatic R4 trigger of `dobrevProtocolF` keeps the boundary invariant (with
`sr1 = sr2 = false` and `abort = false`, `KnowsSr` puts `ini0`, `cs0 _ true`, `cs1` or `cs2` on
the stack, so `inhibitF` holds). -/
theorem r4autoF_agOKB (w : GraphInst) (b : Fin w.n) (z : Fin w.n) (e : Option ℕ) (m : Mem)
    (v : NView) (h : AgOKB w b z e m) : AgOKB w b z e (r4autoF v m) := by
  unfold r4autoF
  split
  · rename_i hc
    obtain ⟨⟨hz, hE, hne, hK, _, φ, hTS, _, _⟩, hab⟩ := h
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
    obtain ⟨⟨⟨⟨_, _⟩, hsr1⟩, _⟩, hinh⟩ := hc
    refine ⟨⟨hz, hE, by simp [TokensInterpreterGoodIni.Good, TokensInterpreterGoodIni.Ctx], ?_, ?_, φ, hTS, ?_, ?_⟩, hab⟩
    · intro h1 h2
      exfalso
      obtain ⟨hall, hini1⟩ := hK h1 h2
      rcases hst : m.stk with _ | ⟨f, rest⟩
      · simp [hst, TokensInterpreterGoodIni.Good] at hne
      · have hf := hall f (by rw [hst]; exact List.mem_cons_self ..)
        have hinh' : inhibitF (f :: rest) = false := hst ▸ hinh
        cases f <;> simp [iniFr] at hf
        case ini1 x => rw [hini1 x rest hst] at hab; exact absurd hab (by simp)
        all_goals subst_vars; simp [inhibitF] at hinh'
    · intro h1; rw [hab] at h1; exact absurd h1 (by simp)
    · simp [StkOK, FPre, FExit]
    · simp [TopCtx]
  · exact h

/-- What the reply of an agent at an invariant point guarantees: a move is valid and is the
cautious step, a `SafeStep` of the new memory, or Grab-Token l. 4; after a move into a node
other than Bh, and after a wait, the new state is invariant at the next computation point. -/
def RuleOKF (w : GraphInst) (b : Fin w.n) (z : Fin w.n) (e : Option ℕ)
    (r : TokenPlaces.Reply w) : Prop :=
  (∀ p : Fin w.D, r.action = .go p → p.val < w.G.degree z ∧
    (r.operation = some (true, some p) ∨
      ∃ m', Encodable.decode (α := Mem) r.state = some m' ∧
        (SafeStep w b m' z p.val ∨
          (z = w.h ∧ p.val = 1 - primP m' ∧ m'.stk.head? = some .grab3))) ∧
    (w.G.nbr z p ≠ b → ∃ m', Encodable.decode (α := Mem) r.state = some m' ∧
      m'.pending = some p.val ∧
      AgOKB w b (w.G.nbr z p) (some (w.G.rev z p).val) (arriveE (some (w.G.rev z p).val) m'))) ∧
  (r.action = .wait → ∃ m', Encodable.decode (α := Mem) r.state = some m' ∧
    AgOKB w b z e (arriveE e m'))

/-- `RuleOKF` of a reply built from a generic reply only reads its operation, state and action. -/
theorem ruleOKF_of (w : GraphInst) (b : Fin w.n) (z : Fin w.n) (e : Option ℕ)
    (g : GReply w.D)
    (hgo : ∀ p : Fin w.D, g.action = .go p → p.val < w.G.degree z ∧
      (g.operation = some (true, some p) ∨
        ∃ m', Encodable.decode (α := Mem) g.state = some m' ∧
          (SafeStep w b m' z p.val ∨
            (z = w.h ∧ p.val = 1 - primP m' ∧ m'.stk.head? = some .grab3))) ∧
      (w.G.nbr z p ≠ b → ∃ m', Encodable.decode (α := Mem) g.state = some m' ∧
        m'.pending = some p.val ∧
        AgOKB w b (w.G.nbr z p) (some (w.G.rev z p).val) (arriveE (some (w.G.rev z p).val) m')))
    (hw : g.action = .wait → ∃ m', Encodable.decode (α := Mem) g.state = some m' ∧
      AgOKB w b z e (arriveE e m')) (o : Option (MapOutput w)) :
    RuleOKF w b z e ⟨g.operation, g.state, g.action, g.waitFor, o⟩ := ⟨hgo, hw⟩

/-- **The reply of `dobrevProtocolF`** at an invariant point with a good stack satisfies
`RuleOKF`. -/
theorem rule_okF (w : GraphInst) (b : Fin w.n) (hall : ∀ f, StepPresF w b w.n (delta w) f)
    (s : ℕ) (m0 : Mem) (hs : Encodable.decode (α := Mem) s = some m0) (z : Fin w.n)
    (e : Option ℕ) (v : LocalView w.D) (hv : v.degree = w.G.degree z)
    (he : v.entry.map Fin.val = e) (hA : AgOKB w b z e (arriveE e m0))
    (hT : TraceBack w b z (arriveE e m0).trace) (hg : Good m0.stk) :
    RuleOKF w b z e ((dobrevProtocolF w).rule s v) := by
  set u := forget v with hu
  have hue : u.entry = e := he
  have hud : u.degree = w.G.degree z := hv
  have harr : arrive u m0 = arriveE e m0 := by rw [arrive_eq_arriveE, hue]
  set M := r4autoF u (arrive u m0) with hM
  have hAM : AgOKB w b z e M := by rw [hM, harr]; exact r4autoF_agOKB w b z e _ u hA
  have hTM : TraceBack w b z M.trace := by rw [hM, (r4autoF_tp u _).1, harr]; exact hT
  have hPM : M.pending = none := by rw [hM, (r4autoF_tp u _).2]; exact arrive_pending u m0
  have hGM : Good M.stk := goodF_r4auto u _ (by rw [arrive_stk]; exact hg)
  have hstop := execF_stops_of_good w.n (delta w) u M hGM
  have hR := execF_resOK w b w.n (delta w) hall u 256 z e M hAM.1 hTM hud hue hstop
  have hSR := execF_tp w.n (delta w) u 256 M
  have hnc := execF_not_ctl w.n (delta w) u 256 M
  have hcore : coreRuleF w.n (delta w) s u =
      (match execF w.n (delta w) u 256 M with
      | .act o a wf m' =>
        match a with
        | .wait => ⟨o, Encodable.encode m', .wait, wf, none⟩
        | .go p =>
          if p < u.degree then ⟨o, Encodable.encode { m' with pending := some p }, .go p, wf, none⟩
          else ⟨o, Encodable.encode m', .wait, wf, none⟩
      | .fin g m' => ⟨none, Encodable.encode m', .stop, [], some g⟩
      | .ctl m' => ⟨none, Encodable.encode m', .wait, [], none⟩ : CReply) := by
    unfold coreRuleF
    rw [hs]
    rfl
  show RuleOKF w b z e ⟨_, _, _, _, _⟩
  apply ruleOKF_of
  · -- moves
    intro q hq
    simp only [genRuleF, TokensProtocolImplementation.guard] at hq ⊢
    split_ifs at hq ⊢ with hok
    · rw [hcore] at hq hok ⊢
      rcases hx : execF w.n (delta w) u 256 M with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
      · rw [hx] at hR hSR hq hok
        cases a with
        | wait => simp [decorate] at hq
        | go p =>
          obtain ⟨hpd, hop, hnext⟩ := hR.2 p rfl
          have hpu : p < u.degree := by rw [hud]; exact hpd
          have hD : p < w.D := lt_of_lt_of_le hpd (w.G.degree_le z)
          simp only [hpu, ite_true] at hq hok ⊢
          simp only [decorate, hD, dite_true] at hq ⊢
          have hqp : q = ⟨p, hD⟩ := (Action.go.inj hq).symm
          subst hqp
          have hnb : nb w z p = w.G.nbr z ⟨p, hD⟩ := dite_eq_left_of_eq_true (eq_true hD)
          have hrv : rv w z p = (w.G.rev z ⟨p, hD⟩).val := dite_eq_left_of_eq_true (eq_true hD)
          refine ⟨hpd, ?_, ?_⟩
          · rcases hop with hop | hop | hop
            · left; subst hop; simp [convOp, convPlace, hD]
            · right; exact ⟨_, Encodable.encodek _, Or.inl hop⟩
            · right; exact ⟨_, Encodable.encodek _, Or.inr hop⟩
          · intro hb
            rw [← hnb] at hb
            have := hnext hb
            rw [hnb, hrv] at this
            exact ⟨_, Encodable.encodek _, rfl, this⟩
      · exact absurd hx (hnc m' hstop)
      · rw [hx] at hq
        simp [decorate] at hq
    · simp [holdReply] at hq
  · -- waits
    intro hq
    simp only [genRuleF, TokensProtocolImplementation.guard] at hq ⊢
    split_ifs at hq ⊢ with hok
    · rw [hcore] at hq hok ⊢
      rcases hx : execF w.n (delta w) u 256 M with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
      · rw [hx] at hR hSR hq hok
        cases a with
        | wait =>
          have hp' : m'.pending = none := hSR.2.trans hPM
          refine ⟨m', Encodable.encodek _, ?_⟩
          rw [arriveE_of_pending_none e m' hp']
          exact hR.1 rfl
        | go p =>
          obtain ⟨hpd, -, -⟩ := hR.2 p rfl
          have hpu : p < u.degree := by rw [hud]; exact hpd
          have hD : p < w.D := lt_of_lt_of_le hpd (w.G.degree_le z)
          simp [hpu, decorate, hD] at hq
      · exact absurd hx (hnc m' hstop)
      · rw [hx] at hq
        simp [decorate] at hq
    · exact ⟨m0, hs, hA⟩

end MobilityMatters.Survey.BlackHoleSearch.TokensFExec
