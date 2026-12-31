module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFaithful
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolStoreIni0
public import MobilityMatters.Survey.BlackHoleSearch.TokensFTrace
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFPortTokenStays

@[expose] public section

/-!
# R4's automatic trigger reads a sound danger flag for `dobrevProtocolF` (hub #3365 split, S1)

Source: Dobrev, Flocchini, Královič, Santoro, *Exploring an unknown dangerous graph using tokens*,
TCS 472 (2013) 28–45: Alg. 2 (Initialize, p. 33: `dang1` is set when port 0 of H carries a token),
R1 and Lemma 9 (pp. 32, 40: a token on a port into Bh is never removed), R4 (p. 35: `r4fin`
clears `dang1`). Protocol `TokensProtocolFaithful.dobrevProtocolF` (accepted #3354).

If an agent's memory has `dang1` and port 0 of H leads to the black hole, that port carries a
token. Used by #3365 (`dobrevF_home_flag_move_safe`): when `r4autoF` fires (port 0 of H empty),
port 0 of H is safe. Intended proof: induction on `Reachable`; `dang1` is set only in `ini0`
when port 0 of H is tokened, `r4fin` clears it, and
`TokensProtocolFPortTokenStays.dobrevF_bh_port_token_stays` (accepted #3363) keeps the token.

| source | Lean name | status |
|---|---|---|
| Alg. 2 p. 33, R1 + Lemma 9 pp. 32, 40, R4 p. 35 | `dobrevF_dang1_port0` | PROVED |
| Alg. 2 p. 33: `ini0` runs only with an empty trace (the invariant `TokensProtocolStoreIni0.JI` of #3350, re-proved for `step1F`/`execF`/`r4autoF`) | `step1F_JI`, `execF_JI`, `r4autoF_JI`, `rule_JIF`, `inv_stepIF`, `inv_reachableIF` | PROVED |
| Alg. 2 p. 33, R4 p. 35: only `ini0` sets `dang1` (and only when port 0 of the agent's node carries a token), `r4fin` clears it, every other frame keeps it | `step1_dang1_keep`, `step1F_dang1_keep`, `step1F_dang1`, `execF_dang1`, `rule_dang1F` | PROVED |
| Alg. 2 p. 33: `dang1` sound on every reachable configuration | `DangOK`, `step_dangOK`, `reachable_dangOK` | PROVED |

Proof: the invariant `DangOK` (every agent with `dang1` sees a token on port 0 of H, if that port
leads to Bh) holds initially (`dang1 = false`). In a step, an agent's new `dang1` is either its old
one, or set by `ini0` from a view with a token on port 0 of its node; by `JI` the trace is then
empty, so by trace soundness (`TokensFTrace.dobrevF_trace_sound`, accepted #3368) the node is H.
So before the step port 0 of H carries a token, and by
`TokensProtocolFPortTokenStays.dobrevF_bh_port_token_stays` it still does after it.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFDang1
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation TokensProtocolFaithful

/-! ## The Initialize invariant `JI` of #3350 for `step1F`, `execF`, `r4autoF` -/

open TokensProtocolStoreIni0 in
set_option maxHeartbeats 1000000 in
/-- One frame of `step1F` keeps the Initialize invariant `JI` of #3350: if `JI` holds for the
memory with `fr` put back on top of its stack, the result satisfies `SRI` (its memory satisfies
`JI`, and `FreeI` when the frame moves). The R-A frames `grab3` and `r4go` are checked here; every
other frame is `TokensProtocolStoreIni0.step1_JI`. Used by `execF_JI` and `execF_dang1`. -/
theorem step1F_JI (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr)
    (h : JI { m with stk := fr :: m.stk }) : SRI (step1F N Δ v m fr) := by
  cases fr
  case grab3 =>
    rcases h with h | ⟨h1, -, h3⟩
    · simp only [List.any_cons, Bool.or_eq_false_iff] at h
      apply SRI_of_any
      simp only [step1F]
      (repeat' split) <;> simp_all [resMI, push, iniF]
    · simp only [ph, isIni0, isCs0, ph1, isIni1, midF] at h1
      have ha' : m.abort = false := by
        cases hh : m.abort
        · rfl
        · have := (h3 hh).1; simp [aTop, isIni1] at this
      have hr := free_of_ph1 m (by simpa using h1) ha'
      simp only [step1F]
      (repeat' split) <;>
        simp_all [SRI, JI, FreeI, push, ph, ph1, tTop, aTop, isIni0, isIni1, isCs0, iniF, midF]
  case r4go wake =>
    rcases h with h | ⟨h1, -, -⟩
    · simp only [List.any_cons, Bool.or_eq_false_iff] at h
      apply SRI_of_any
      simp only [step1F]
      (repeat' split) <;> simp_all [resMI, push, iniF]
    · simp [ph, isIni0, isCs0, ph1, isIni1, midF] at h1
  all_goals exact step1_JI N Δ v m _ h

open TokensProtocolStoreIni0 in
/-- `execF` from a memory satisfying `JI` returns a result satisfying `SRI`, for every fuel `f`
(induction on the fuel, `step1F_JI` on each frame). Used by `rule_JIF`. -/
theorem execF_JI (N Δ : ℕ) (v : NView) : ∀ (f : ℕ) (m : Mem), JI m → SRI (execF N Δ v f m)
  | 0, m, h => by
    simp only [execF, SRI]
    exact ⟨h, fun p hp => by cases hp⟩
  | f + 1, m, h => by
    simp only [execF]
    rcases hs : m.stk with _ | ⟨fr, rest⟩
    · exact ⟨h, fun p hp => by cases hp⟩
    · have key := step1F_JI N Δ v { m with stk := rest } fr (JI_rest h hs)
      dsimp only
      rcases h1 : step1F N Δ v { m with stk := rest } fr with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
      · rw [h1] at key; exact key
      · rw [h1] at key; exact execF_JI N Δ v f m' key
      · trivial

open TokensProtocolStoreIni0 in
/-- `r4autoF` keeps `JI`: when R4 fires, the new stack `[r4go _, r4fin]` has no Initialize frame;
otherwise the memory is unchanged. Used by `rule_JIF` and `rule_dang1F`. -/
theorem r4autoF_JI (u : NView) (m : Mem) (h : JI m) : JI (r4autoF u m) := by
  unfold r4autoF
  split
  · exact Or.inl (by simp [iniF])
  · exact h

open TokensProtocolStoreIni0 in
/-- One reply of `dobrevProtocolF` at node `x` keeps the per-agent invariant `AJ`: from
`AJ .here s` and a view `v` whose degree is that of `x`, the reply's state satisfies `AJ` for the
status after the reply's action (`afterAct`). Both outcomes of the guard are covered (an illegal
operation keeps the state). The `dobrevProtocolF` version of `TokensProtocolStoreIni0.rule_JI`;
used by `inv_stepIF`. -/
theorem rule_JIF (w : GraphInst) (s : ℕ) (x : Fin w.n) (v : LocalView w.D)
    (hdeg : v.degree = w.G.degree x) (h : AJ (D := w.D) .here s) :
    AJ (afterAct (net w.G) x ((dobrevProtocolF w).rule s v).action)
      ((dobrevProtocolF w).rule s v).state := by
  obtain ⟨m0, hdec, hsok, hpend⟩ := h
  simp only [dobrevProtocolF, ofGeneric, genRuleF]
  by_cases hg : opOK v (decorate w.D (coreRuleF w.n (delta w) s (forget v))).operation = true
  · rw [guard_passes _ _ _ hg]
    have ha3 := arrive_JI (forget v) m0 hsok hpend
    have ha1 := TokensProtocolTraceSound.arrive_pending (forget v) m0
    have hb3 := r4autoF_JI (forget v) _ ha3
    have hb2 := (TokensFTrace.r4autoF_tp (forget v) (arrive (forget v) m0)).2
    have hfd : (forget v).degree = w.G.degree x := by simp [forget, hdeg]
    unfold coreRuleF
    rw [hdec]
    simp only
    generalize r4autoF (forget v) (arrive (forget v) m0) = m1 at hb2 hb3
    have hpd1 : m1.pending = none := hb2.trans ha1
    have hE := execF_JI w.n (delta w) (forget v) 256 m1 hb3
    have hpE := TokensFTrace.execF_tp w.n (delta w) (forget v) 256 m1
    rcases hx : execF w.n (delta w) (forget v) 256 m1 with ⟨op, a, wf, m'⟩ | m' | ⟨g, m'⟩
    · rw [hx] at hE hpE
      obtain ⟨hsok', hgo⟩ := hE
      obtain ⟨_, hpp⟩ := hpE
      have hpd' : m'.pending = none := hpp.trans hpd1
      cases a with
      | wait =>
        simp only [decorate, afterAct, AJ]
        exact ⟨m', Encodable.encodek m', hsok', fun h => absurd hpd' h⟩
      | go p =>
        by_cases hp : p < (forget v).degree
        · have hpD : p < w.D := lt_of_lt_of_le (hfd ▸ hp) (w.G.degree_le x)
          have hpx : p < w.G.degree x := hfd ▸ hp
          simp only [hp, ite_true, decorate, hpD, dite_true, afterAct, net, hpx, AJ]
          exact ⟨_, Encodable.encodek _, free_pending m' p (hgo p rfl)⟩
        · simp only [hp, ite_false, decorate, afterAct, AJ]
          exact ⟨m', Encodable.encodek m', hsok', fun h => absurd hpd' h⟩
    · rw [hx] at hE hpE
      obtain ⟨_, hpp⟩ := hpE
      have hpd' : m'.pending = none := hpp.trans hpd1
      simp only [decorate, afterAct, AJ]
      exact ⟨m', Encodable.encodek m', hE, fun h => absurd hpd' h⟩
    · simp only [decorate, afterAct, AJ]
  · have hg' : opOK v (decorate w.D (coreRuleF w.n (delta w) s (forget v))).operation = false := by
      simpa using hg
    obtain ⟨hs, _, hact⟩ := guard_fires_keeps_state s v _ hg'
    rw [hs, hact]
    simp only [afterAct, AJ]
    exact ⟨m0, hdec, hsok, hpend⟩

open TokensProtocolStoreIni0 in
/-- One `Step` of `dobrevProtocolF` keeps `InvI` (every agent satisfies `AJ`): a delay changes
nothing; node and arrival steps use `rule_JIF` (arrivals after `inv_deliveredI`); a death sets the
agent's status to `.dead`, where `AJ` is `True`. The `dobrevProtocolF` version of
`TokensProtocolStoreIni0.inv_stepI`. -/
theorem inv_stepIF (w : GraphInst) (b : Fin w.n) {k : ℕ} {c d : Configuration w k} {i : Fin k}
    {death : Bool} (hs : Step b (dobrevProtocolF w) c d i death) (hc : InvI c) : InvI d := by
  cases hs with
  | delay => exact hc
  | node _ r en _ _ =>
    apply inv_computeI c i r _ hc
    have hi := hc i
    rw [en.1] at hi
    exact rule_JIF w _ _ (localView c i) rfl hi
  | arrival _ p tail transit _ safe r _ _ =>
    have hd := inv_deliveredI c b i p safe transit hc
    obtain ⟨-, -, hst, -⟩ := TokensProtocolWaitsHome.delivered_fields c b i p safe
    apply inv_computeI _ i r _ hd
    have hi := hd i
    rw [hst, Function.update_self] at hi
    exact rule_JIF w _ _ (localView (delivered c b i p) i) rfl hi
  | death _ p tail transit _ black =>
    intro j
    by_cases hj : j = i
    · subst hj
      have : (destroy c b j p).agents.status j = .dead := by
        simp [destroy, delivered, arriveStep, net, black]
      rw [this]
      simp only [AJ]
    · have e1 : (destroy c b i p).agents = { c.agents with
          status := Function.update c.agents.status i .dead } := by
        simp [destroy, delivered, arriveStep, net, black]
      rw [e1]
      simp only [Function.update_of_ne hj]
      exact hc j

open TokensProtocolStoreIni0 in
/-- `InvI` holds on every configuration reachable under `dobrevProtocolF` (initial memory
`mem0`, then `inv_stepIF`). It supplies the hypothesis `hI` of `step_dangOK` in
`reachable_dangOK`. -/
theorem inv_reachableIF (w : GraphInst) (b : Fin w.n) {k : ℕ} {c : Configuration w k}
    (h : Reachable b (dobrevProtocolF w) c) : InvI c := by
  induction h with
  | initial =>
    intro j
    simp only [initial, AJ, dobrevProtocolF, ofGeneric]
    refine ⟨mem0, Encodable.encodek mem0, Or.inr ⟨by decide, fun _ => rfl, fun h => ?_⟩,
      fun h => absurd rfl h⟩
    exact absurd h (by decide)
  | next _ hs ih => exact inv_stepIF w b hs ih

/-! ## Only `ini0` sets `dang1` -/

open TokensProtocolStoreIni0 in
set_option maxHeartbeats 1000000 in
/-- Every frame of the accepted `step1` other than `ini0` and `r4fin` leaves `dang1` of the
result memory (`resMI`) equal to the old one. Used by `step1F_dang1_keep`. -/
theorem step1_dang1_keep (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) (h1 : fr ≠ .ini0)
    (h2 : fr ≠ .r4fin) : (resMI (step1 N Δ v m fr)).dang1 = m.dang1 := by
  cases fr
  case ini0 => exact absurd rfl h1
  case r4fin => exact absurd rfl h2
  case scan x here prog =>
    cases here <;> cases prog <;> simp only [step1] <;> (repeat' split) <;>
      simp_all [resMI, push]
  all_goals (simp only [step1]; (repeat' split) <;> simp_all [resMI, push, addNode, addQuasi])

open TokensProtocolStoreIni0 in
/-- The same for `step1F`: the R-A frames `grab3` and `r4go` are checked here, the other
frames are `step1_dang1_keep`. Used by `step1F_dang1`. -/
theorem step1F_dang1_keep (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) (h1 : fr ≠ .ini0)
    (h2 : fr ≠ .r4fin) : (resMI (step1F N Δ v m fr)).dang1 = m.dang1 := by
  cases fr
  case grab3 =>
    simp only [step1F]
    (repeat' split) <;> simp_all [resMI, push]
  case r4go wake =>
    simp only [step1F]
    (repeat' split) <;> simp_all [resMI, push]
  all_goals exact step1_dang1_keep N Δ v m _ h1 h2

open TokensProtocolStoreIni0 in
/-- If `dang1` is true after one frame of `step1F`, it was already true, or the frame is `ini0`
and port 0 of the view carries a token (`0 < tok v (some 0)`); the frame `r4fin` never yields
`dang1 = true`. Used by `execF_dang1`. -/
theorem step1F_dang1 (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr)
    (h : (resMI (step1F N Δ v m fr)).dang1 = true) :
    m.dang1 = true ∨ (fr = .ini0 ∧ 0 < tok v (some 0)) := by
  by_cases h1 : fr = .ini0
  · subst h1
    by_cases h0 : tok v (some 0) = 0
    · left
      simp only [step1F, step1, h0] at h
      (repeat' split at h) <;> simp_all [resMI, push]
    · exact Or.inr ⟨rfl, Nat.pos_of_ne_zero h0⟩
  · by_cases h2 : fr = .r4fin
    · subst h2
      simp [step1F, step1, resMI] at h
    · rw [step1F_dang1_keep N Δ v m fr h1 h2] at h
      exact Or.inl h

/-- What `execF` guarantees about `dang1`: kept, or set from a view with a token on port 0
while the trace is empty. -/
def DOK (v : NView) (m : Mem) (r : Res) : Prop :=
  (TokensProtocolStoreIni0.resMI r).dang1 = true →
    m.dang1 = true ∨ (m.trace = [] ∧ 0 < tok v (some 0))

open TokensProtocolStoreIni0 in
/-- `execF` satisfies `DOK` from every memory with `JI`, for every fuel `f`: a `dang1` in the
result was already in `m`, or was set by `ini0` from a view with a token on port 0 while
`m.trace = []` (by `JI`, `ini0` runs only with an empty trace, and `step1F` keeps the trace,
`TokensFTrace.step1F_tp`). Used by `rule_dang1F`. -/
theorem execF_dang1 (N Δ : ℕ) (v : NView) :
    ∀ (f : ℕ) (m : Mem), JI m → DOK v m (execF N Δ v f m)
  | 0, m, _ => fun h => Or.inl h
  | f + 1, m, hj => by
    simp only [execF]
    rcases hs : m.stk with _ | ⟨fr, rest⟩
    · exact fun h => Or.inl h
    · have key := step1F_JI N Δ v { m with stk := rest } fr (JI_rest hj hs)
      have htp := TokensFTrace.step1F_tp N Δ v { m with stk := rest } fr
      have hd := step1F_dang1 N Δ v { m with stk := rest } fr
      have hini : fr = .ini0 → m.trace = [] := by
        intro hf
        subst hf
        rcases hj with hj | ⟨_, ht, _⟩
        · rw [hs] at hj; simp [iniF] at hj
        · rw [hs] at ht; exact ht (by simp [tTop, isIni0])
      have fin : ∀ m' : Mem, (resMI (step1F N Δ v { m with stk := rest } fr)).dang1 = m'.dang1 →
          m'.dang1 = true → m.dang1 = true ∨ (m.trace = [] ∧ 0 < tok v (some 0)) := by
        intro m' he h
        rcases hd (he.trans h) with h' | ⟨hf, ht⟩
        · exact Or.inl h'
        · exact Or.inr ⟨hini hf, ht⟩
      dsimp only
      rcases h1 : step1F N Δ v { m with stk := rest } fr with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
      · exact fin m' (by rw [h1]; rfl)
      · intro h
        rw [h1] at key htp
        rcases execF_dang1 N Δ v f m' key h with h2 | ⟨h2, ht⟩
        · exact fin m' (by rw [h1]; rfl) h2
        · exact Or.inr ⟨htp.1.symm.trans h2, ht⟩
      · exact fin m' (by rw [h1]; rfl)

open TokensProtocolStoreIni0 in
/-- One reply of `dobrevProtocolF`: a `dang1` in the new state was already in the old one, or
was set from a view with a token on port 0 while the trace after the arrival was empty. -/
theorem rule_dang1F (w : GraphInst) (s : ℕ) (v : LocalView w.D) (m0 : Mem)
    (hdec : Encodable.decode (α := Mem) s = some m0) (hj : JI m0)
    (hpend : m0.pending ≠ none → FreeI m0) (m' : Mem)
    (hm' : Encodable.decode (α := Mem) ((dobrevProtocolF w).rule s v).state = some m')
    (hd : m'.dang1 = true) :
    m0.dang1 = true ∨ ((arrive (forget v) m0).trace = [] ∧ 0 < tok (forget v) (some 0)) := by
  simp only [dobrevProtocolF, ofGeneric, genRuleF] at hm'
  by_cases hg : opOK v (decorate w.D (coreRuleF w.n (delta w) s (forget v))).operation = true
  · rw [guard_passes _ _ _ hg] at hm'
    have ha3 := arrive_JI (forget v) m0 hj hpend
    have hb3 := r4autoF_JI (forget v) _ ha3
    have htr := (TokensFTrace.r4autoF_tp (forget v) (arrive (forget v) m0)).1
    have hdr : (r4autoF (forget v) (arrive (forget v) m0)).dang1 = m0.dang1 := by
      have ha : (arrive (forget v) m0).dang1 = m0.dang1 := by
        unfold arrive; split
        · rfl
        · split <;> rfl
      unfold r4autoF; split <;> exact ha
    have hE := execF_dang1 w.n (delta w) (forget v) 256 _ hb3
    unfold coreRuleF at hm'
    rw [hdec] at hm'
    simp only at hm'
    generalize r4autoF (forget v) (arrive (forget v) m0) = m1 at hb3 htr hdr hE hm'
    have key : ∀ m'' : Mem, (resMI (execF w.n (delta w) (forget v) 256 m1)).dang1 = m''.dang1 →
        m''.dang1 = true →
        m0.dang1 = true ∨ ((arrive (forget v) m0).trace = [] ∧ 0 < tok (forget v) (some 0)) := by
      intro m'' he h
      rcases hE (he.trans h) with h' | ⟨h', ht⟩
      · exact Or.inl (hdr ▸ h')
      · exact Or.inr ⟨htr ▸ h', ht⟩
    rcases hx : execF w.n (delta w) (forget v) 256 m1 with ⟨op, a, wf, m''⟩ | m'' | ⟨g, m''⟩ <;>
      rw [hx] at hm' key
    · cases a with
      | wait =>
        simp [decorate, Encodable.encodek] at hm'
        subst hm'
        exact key _ rfl hd
      | go p =>
        by_cases hp : p < (forget v).degree
        · simp [hp, decorate, Encodable.encodek] at hm'
          subst hm'
          exact key m'' rfl hd
        · simp [hp, decorate, Encodable.encodek] at hm'
          subst hm'
          exact key _ rfl hd
    · simp [decorate, Encodable.encodek] at hm'
      subst hm'
      exact key _ rfl hd
    · simp [decorate, Encodable.encodek] at hm'
      subst hm'
      exact key _ rfl hd
  · have hg' : opOK v (decorate w.D (coreRuleF w.n (delta w) s (forget v))).operation = false := by
      simpa using hg
    obtain ⟨hs, _, _⟩ := guard_fires_keeps_state s v _ hg'
    rw [hs, hdec, Option.some.injEq] at hm'
    subst hm'
    exact Or.inl hd

/-! ## The invariant on reachable configurations -/

/-- Port 0 of the view of `v`, read at the port `q` with number 0. -/
theorem tok_forget0 {D : ℕ} (v : LocalView D) (q : Fin D) (hq : q.val = 0) :
    tok (forget v) (some 0) = v.tokens (some q) := by
  have hD : 0 < D := hq ▸ q.isLt
  have he : (⟨0, hD⟩ : Fin D) = q := Fin.ext hq.symm
  simp only [tok, forget, tokL, hD, ↓reduceDIte, he]


/-- H has a port (`TwoConnected`). -/
theorem pos_degree_home (w : GraphInst) : 0 < w.G.degree w.h := by
  obtain ⟨a, ha, -⟩ := exists_ne_ne w w.h w.h
  obtain ⟨x, hxa, hxh⟩ := exists_ne_ne w a w.h
  have hr := w.twoConnected.2 a w.h x (Ne.symm ha) hxa
  rcases hr.cases_head with h | ⟨c, ⟨_, _, p, hp, _⟩, _⟩
  · exact absurd h.symm hxh
  · omega

/-- Soundness of `dang1` on one configuration. -/
def DangOK (w : GraphInst) (b : Fin w.n) {k : ℕ} (c : Configuration w k) : Prop :=
  ∀ j m, Encodable.decode (α := Mem) (c.agents.state j) = some m → m.dang1 = true →
    ∀ q : Fin w.D, q.val = 0 → w.G.nbr w.h q = b → 0 < c.resources.places (w.h, some q)

open TokensProtocolStoreIni0 TokensProtocolTraceSound in
/-- One `Step` of `dobrevProtocolF` keeps `DangOK`, for a black hole `b ≠ H`, from a
configuration `c` that is reachable (`hc`), satisfies `InvI` (`hI`, giving `JI` of the stepping
agent's memory) and `DangOK` (`hD`). The token on port 0 of H is found in `c`: for an old `dang1`
by `hD`; for a `dang1` set in this step by `rule_dang1F`, where the empty trace places the agent at
H (`TokensFTrace.dobrevF_trace_sound`, and `arrive_ok` for arrivals). It is then kept in `d` by
`TokensProtocolFPortTokenStays.dobrevF_bh_port_token_stays`, which also needs `hc`. -/
theorem step_dangOK (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) {k : ℕ}
    {c d : Configuration w k} {i : Fin k} {death : Bool}
    (hc : Reachable b (dobrevProtocolF w) c) (hI : InvI c) (hD : DangOK w b c)
    (hs : Step b (dobrevProtocolF w) c d i death) : DangOK w b d := by
  intro j m hm hd q hq h0
  have hp : q.val < w.G.degree w.h := hq ▸ pos_degree_home w
  refine TokensProtocolFPortTokenStays.dobrevF_bh_port_token_stays w b hb hc hs hp h0 ?_
  cases hs with
  | delay => exact hD j m hm hd q hq h0
  | node _ r en _ _ =>
    obtain ⟨h1, -, -, -⟩ := compute_fields c i r ((dobrevProtocolF w).rule (c.agents.state i)
      (localView c i))
    rw [h1] at hm
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self] at hm
      have hi := hI j
      rw [en.1] at hi
      obtain ⟨m0, hdec, hjm, hpend⟩ := hi
      rcases rule_dang1F w _ (localView c j) m0 hdec hjm hpend m hm hd with h' | ⟨htr, ht⟩
      · exact hD j m0 hdec h' q hq h0
      · have htb := ((TokensFTrace.dobrevF_trace_sound w b hb hc j m0 hdec).1 en.1)
        rw [htr] at htb
        have hpos : c.agents.pos j = w.h := htb
        rw [tok_forget0 _ q hq] at ht
        simpa [localView, hpos] using ht
    · rw [Function.update_of_ne hj] at hm
      exact hD j m hm hd q hq h0
  | arrival _ p tail transit _ safe r _ _ =>
    obtain ⟨hpos', hent', _, hsta'⟩ := TokensProtocolWaitsHome.delivered_fields c b i p safe
    obtain ⟨h1, -, -, -⟩ := compute_fields (delivered c b i p) i r
      ((dobrevProtocolF w).rule ((delivered c b i p).agents.state i)
        (localView (delivered c b i p) i))
    rw [h1, hsta'] at hm
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self] at hm
      have hdl := inv_deliveredI c b j p safe transit hI
      have hi := hdl j
      obtain ⟨-, -, hst, -⟩ := TokensProtocolWaitsHome.delivered_fields c b j p safe
      rw [hst, Function.update_self, hsta'] at hi
      obtain ⟨m0, hdec, hjm, hpend⟩ := hi
      rcases rule_dang1F w _ (localView (delivered c b j p) j) m0 hdec hjm hpend m hm hd with
        h' | ⟨htr, ht⟩
      · exact hD j m0 hdec h' q hq h0
      · obtain ⟨hlt, hxb, hpd, htb⟩ :=
          (TokensFTrace.dobrevF_trace_sound w b hb hc j m0 hdec).2 p transit
        have hhere : HereOK w b m0 (w.G.nbr (c.agents.pos j) p)
            (some (w.G.rev (c.agents.pos j) p)) := by
          unfold HereOK
          rw [hpd]
          exact ⟨c.agents.pos j, p, rfl, hlt, hxb, htb, rfl, rfl⟩
        have hentv : (localView (delivered c b j p) j).entry =
            some (w.G.rev (c.agents.pos j) p) := by
          simp [localView, hent']
        have htb' := arrive_ok w b m0 _ _ (localView (delivered c b j p) j) hentv hhere
        rw [htr] at htb'
        have hpos : w.G.nbr (c.agents.pos j) p = w.h := htb'
        rw [tok_forget0 _ q hq] at ht
        have : (delivered c b j p).resources = c.resources := rfl
        simpa [localView, hpos', hpos, this] using ht
    · rw [Function.update_of_ne hj] at hm
      exact hD j m hm hd q hq h0
  | death _ p tail transit _ black =>
    have e1 : (destroy c b i p).agents.state = c.agents.state := by
      simp [destroy, delivered, arriveStep, net, black]
    rw [e1] at hm
    exact hD j m hm hd q hq h0

/-- `DangOK` holds on every configuration reachable under `dobrevProtocolF`, for a black hole
`b ≠ H`: initially every agent has the memory `mem0`, whose `dang1` is false; each step uses
`step_dangOK` with `inv_reachableIF`. Restated per agent as `dobrevF_dang1_port0`. -/
theorem reachable_dangOK (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) {k : ℕ}
    {c : Configuration w k} (hc : Reachable b (dobrevProtocolF w) c) : DangOK w b c := by
  induction hc with
  | initial =>
    intro j m hm hd
    have hs : (initial w k (dobrevProtocolF w)).agents.state j = Encodable.encode mem0 := rfl
    rw [hs, Encodable.encodek, Option.some.injEq] at hm
    subst hm
    simp [mem0] at hd
  | next hr hs ih =>
    exact step_dangOK w b hb hr (inv_reachableIF w b hr) ih hs

/-- **`dang1` is sound**: on a reachable configuration of `dobrevProtocolF`, if an agent's
memory has `dang1 = true` and port 0 of H leads to the black hole, port 0 of H holds a token. -/
theorem dobrevF_dang1_port0 (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) {k : ℕ}
    {c : Configuration w k} (hc : Reachable b (dobrevProtocolF w) c) (i : Fin k) (m : Mem)
    (hm : Encodable.decode (α := Mem) (c.agents.state i) = some m) (hd : m.dang1 = true)
    (q : Fin w.D) (hq : q.val = 0) (h0 : w.G.nbr w.h q = b) :
    0 < c.resources.places (w.h, some q) := by
  exact reachable_dangOK w b hb hc i m hm hd q hq h0

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFDang1
