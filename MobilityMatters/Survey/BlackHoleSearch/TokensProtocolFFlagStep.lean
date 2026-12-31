module

public import MobilityMatters.Survey.BlackHoleSearch.TokensFMovesInv
public import MobilityMatters.Survey.BlackHoleSearch.TokensFReach
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFDang1
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFTokDebt

@[expose] public section

/-!
# Storeroom flags stay sound through one step of `dobrevProtocolF` (hub #3365 split, S3a)

Source: Dobrev, Flocchini, Královič, Santoro, *Exploring an unknown dangerous graph using tokens*,
TCS 472 (2013) 28–45: Alg. 2 (p. 33: a storeroom is known after the agent's safe return through
it, `cs2 l true`), R4 (p. 35) with R-A of `TokensProtocolFaithful` (`r4go` and the R4 entry of
`grab3` set `sr1 := true, sr2 := true`; `r4fin` sets them again), Alg. 5 l. 4 (p. 36).
Protocol `TokensProtocolFaithful.dobrevProtocolF` (accepted #3354).

`FlagOK w b m`: the memory's storeroom knowledge is sound (`sr1` → port 0 of H is not into Bh,
`sr2` → port 1 of H is not into Bh) and, while R4 runs (`r4fin` on the stack), both storerooms
are safe. One step of the protocol keeps `FlagOK` for every agent. Intended proof, by the frames
that touch the flags or push `r4fin`:
* `cs2 l true` runs at H after the agent's round trip to `nb w w.h l` (`TokensFReach.movesInvF_reachable`,
  #3377, typing `cs1`/`cs2`, and the trace, `TokensFTrace`);
* `r4autoF` fires at H with `dang1`, `sr1 = false` and port 0 empty: port 0 is safe by
  `TokensProtocolFDang1.dobrevF_dang1_port0` (sibling S1); `sr2 = true` already (`KnowsSr`, R4 is
  inhibited inside Initialize);
* the Verify trigger (`vBack 0` with an empty centre): the primary storeroom is the agent's
  (live) node, the other one is safe by `TokensProtocolFTokDebt.dobrevF_verify_token_safe` (S2);
* the R4 entry of `grab3`: the agent stands, alive, at the other storeroom (`OtherAt`), the
  primary one is known;
* `r4go`, `r4fin`: `r4fin` is on the stack.

| source | Lean name | status |
|---|---|---|
| definition | `FlagOK` | DEFINED |
| Alg. 2 p. 33, R4 (R-A) p. 35, Alg. 5 l. 4 p. 36 | `dobrevF_flagOK_step` | PROVED here; rests on the open siblings #3381 (`TokensProtocolFTokDebt.dobrevF_verify_token_safe`, itself split) and #3377 (`TokensFReach.movesInvF_reachable`) |
| one frame of `step1F` (cs2 at H, grab3 R-A entry at the other storeroom, r4go/r4fin under r4fin, vBack 0 trigger) | `frame_flag`, `cs2_home`, `step1_plain` | PROVED |
| `execF`, R4 trigger (dang1 + `KnowsSr`), core rule and guard | `execF_flag`, `r4autoF_flag`, `coreRuleF_flag`, `rule_flag` | PROVED |
| tokens of the view feed S1 / S2 | `dang_view`, `verify_view` | PROVED (from `dobrevF_dang1_port0`, `dobrevF_verify_token_safe`) |
| helpers: Verify frames on the stack, plain frames, flag transfer | `isV`, `hasV`, `plainF` (DEFINED); `hasV_nil`, `hasV_cons`, `hasV_append`, `hasV_exists`, `flag_of`, `step1F_eq`, `both_of`, `frame_q`, `arriveE_fields` | PROVED |

Import closure: 54 files (raw, inside `MobilityMatters`).
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFFlagStep
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation TokensProtocolFaithful TokensFMovesInv

/-- Sound storeroom knowledge of one memory: `sr1`/`sr2` name safe ports of H, and while R4 runs
(`r4fin` on the stack) both storerooms are safe. -/
def FlagOK (w : GraphInst) (b : Fin w.n) (m : Mem) : Prop :=
  (m.sr1 = true → nb w w.h 0 ≠ b) ∧ (m.sr2 = true → nb w w.h 1 ≠ b) ∧
    (Fr.r4fin ∈ m.stk → nb w w.h 0 ≠ b ∧ nb w w.h 1 ≠ b)

/-! ## Helpers -/

/-- Verify frames that walk β (`vFwd`, `vBack`). -/
def isV : Fr → Bool
  | .vFwd _ | .vBack _ => true
  | _ => false

/-- The stack holds a `vFwd` or `vBack` frame. -/
def hasV (s : List Fr) : Bool := s.any isV

/-- The empty stack has no `vFwd`/`vBack` frame (`rfl`). A `simp` lemma for the stack results
of `step1_plain`, `frame_q` and `r4autoF_flag`. -/
theorem hasV_nil : hasV [] = false := rfl
/-- `hasV` of `f :: s` is `isV f || hasV s` (`rfl`). A `simp` lemma in `step1_plain`, `frame_q`,
`execF_flag` and `r4autoF_flag`. -/
theorem hasV_cons (f : Fr) (s : List Fr) : hasV (f :: s) = (isV f || hasV s) := rfl
/-- `hasV` of `s ++ t` is `hasV s || hasV t`. A `simp` lemma in `step1_plain`, where a frame
pushes a list of frames onto the rest of the stack. -/
theorem hasV_append (s t : List Fr) : hasV (s ++ t) = (hasV s || hasV t) := by
  simp [hasV, List.any_append]

/-- A stack with `hasV s = true` contains `vFwd j` or `vBack j` for some `j`. `verify_view` uses
it to turn `hasV m0.stk = true` into the frame-membership hypothesis of
`TokensProtocolFTokDebt.dobrevF_verify_token_safe`. -/
theorem hasV_exists {s : List Fr} (h : hasV s = true) :
    ∃ j, Fr.vFwd j ∈ s ∨ Fr.vBack j ∈ s := by
  simp only [hasV, List.any_eq_true] at h
  obtain ⟨x, hx, hv⟩ := h
  cases x <;> simp [isV] at hv
  case vFwd j => exact ⟨j, Or.inl hx⟩
  case vBack j => exact ⟨j, Or.inr hx⟩

/-- Frames that leave the storeroom flags and the `r4fin` frames alone. -/
def plainF : Fr → Bool
  | .cs2 _ _ | .grab3 | .r4go _ | .r4fin | .vBack _ => false
  | _ => true

/-- `FlagOK w b m` passes to `m'` when `m'` has the same `sr1` and `sr2` as `m` and every `r4fin`
on the stack of `m'` was on the stack of `m`. Used by `frame_flag` for frames that leave the
flags alone, and by `rule_flag` across `arriveE` (`arriveE_fields`). -/
theorem flag_of {w : GraphInst} {b : Fin w.n} {m m' : Mem} (hF : FlagOK w b m)
    (h1 : m'.sr1 = m.sr1) (h2 : m'.sr2 = m.sr2) (h3 : Fr.r4fin ∈ m'.stk → Fr.r4fin ∈ m.stk) :
    FlagOK w b m' :=
  ⟨fun h => hF.1 (h1 ▸ h), fun h => hF.2.1 (h2 ▸ h), fun h => hF.2.2 (h3 h)⟩

/-- On a frame with `plainF f = true`, `step1F` is the accepted `step1`: `step1F` differs from
`step1` only at `grab3` and `r4go`, which `plainF` excludes. Used by `frame_flag` and `frame_q`. -/
theorem step1F_eq (N Δ : ℕ) (v : NView) (m : Mem) (f : Fr) (hf : plainF f = true) :
    step1F N Δ v m f = step1 N Δ v m f := by
  cases f <;> first | rfl | simp [plainF] at hf

/-- On a frame with `plainF f = true`, the result memory of `step1 N Δ v m f` (`resMem`) has the
same `sr1` and `sr2` as `m`, has `r4fin` on its stack only if `m.stk` has it, and a control
result `.ctl m'` with `hasV m'.stk = true` comes from a stack `f :: m.stk` with `hasV`. The first
three conjuncts feed `frame_flag` (through `flag_of`), the last one `frame_q`. -/
theorem step1_plain (N Δ : ℕ) (v : NView) (m : Mem) (f : Fr) (hf : plainF f = true) :
    (TokensInterpreterGoodIni.resMem (step1 N Δ v m f)).sr1 = m.sr1 ∧
    (TokensInterpreterGoodIni.resMem (step1 N Δ v m f)).sr2 = m.sr2 ∧
    (Fr.r4fin ∈ (TokensInterpreterGoodIni.resMem (step1 N Δ v m f)).stk → Fr.r4fin ∈ m.stk) ∧
    (∀ m', step1 N Δ v m f = .ctl m' → hasV m'.stk = true → hasV (f :: m.stk) = true) := by
  cases f <;> simp only [plainF] at hf <;> (try exact absurd hf (by decide)) <;>
    simp only [step1] <;> (repeat' split) <;>
    simp [TokensInterpreterGoodIni.resMem, push, hasV_nil, hasV_cons, hasV_append, isV, addNode,
      addQuasi]

/-- Both storerooms from the primary and the other one. -/
theorem both_of {w : GraphInst} {b : Fin w.n} (M : Mem) (h1 : nb w w.h (primP M) ≠ b)
    (h2 : nb w w.h (1 - primP M) ≠ b) : nb w w.h 0 ≠ b ∧ nb w w.h 1 ≠ b := by
  unfold primP at h1 h2
  cases h : M.sr1 <;> simp_all

/-- `cs2 l true` runs at H, with `l ≤ 1` and port `l` of H not into Bh (Alg. 2, p. 33). -/
theorem cs2_home {w : GraphInst} {b z : Fin w.n} {e : Option ℕ} {M : Mem} {l : ℕ}
    {rest : List Fr} (hA : AgOK w b z e M) (hs : M.stk = .cs2 l true :: rest) :
    l ≤ 1 ∧ nb w w.h l ≠ b := by
  obtain ⟨_, _, hg, _, hab, φ, _, hstk, _⟩ := hA
  have hab' : M.abort = false := TokensFStepIni.abort_false hab hs rfl
  rw [hs] at hg hstk
  simp only [TokensInterpreterGoodIni.Good, TokensInterpreterGoodIni.Ctx,
    TokensInterpreterGoodIni.IsCi] at hg
  rcases hg with ⟨-, x, rfl⟩ | ⟨h, -⟩
  · simp only [StkOK, FPre, FExit] at hstk
    obtain ⟨⟨hl, hnb⟩, hk⟩ := hstk
    obtain ⟨⟨hx1, -, hx⟩, -⟩ := hk ⟨nb w z l, some (rv w z l), []⟩ ⟨rfl, rfl⟩
    obtain ⟨h1, h2⟩ := hx hab'
    simp only [Option.some.injEq] at h1 h2
    have h2h := two_le_degree_home w
    have hxd : x < w.G.degree w.h := by omega
    have hz : z = w.h := by
      have e1 := TokensFStepIni.nb_nb_rv hl
      rw [h1, h2, TokensFStepIni.nb_nb_rv hxd] at e1
      exact e1.symm
    subst hz
    have hlx : l = x := by
      by_contra hne
      have := w.G.nbr_inj w.h ⟨l, TokensFStepIni.lt_D hl⟩ ⟨x, TokensFStepIni.lt_D hxd⟩ hl hxd
        (fun h => hne (congrArg Fin.val h))
      rw [← TokensFStepIni.nb_of_lt hl, ← TokensFStepIni.nb_of_lt hxd] at this
      exact this h1
    subst hlx
    exact ⟨hx1, hnb⟩
  · exact absurd h (by decide)

/-- **One frame keeps `FlagOK`.** -/
theorem frame_flag (w : GraphInst) (b : Fin w.n) (N Δ : ℕ) (v : NView) (z : Fin w.n)
    (e : Option ℕ) (M : Mem) (f : Fr) (rest : List Fr) (hA : AgOK w b z e M)
    (hs : M.stk = f :: rest) (hF : FlagOK w b M)
    (hV : f = .vBack 0 → tok v none = 0 → z = nb w w.h (primP M) →
      nb w w.h (1 - primP M) ≠ b) :
    FlagOK w b (TokensInterpreterGoodIni.resMem (step1F N Δ v { M with stk := rest } f)) := by
  have hsub : Fr.r4fin ∈ rest → Fr.r4fin ∈ M.stk := fun h => hs ▸ List.mem_cons_of_mem _ h
  cases hpf : plainF f
  · cases f <;> simp only [plainF] at hpf <;> (try exact absurd hpf (by decide))
    case cs2 l ini =>
      cases ini
      · simp only [step1F, step1, TokensInterpreterGoodIni.resMem, push, Bool.false_eq_true,
          ite_false]
        exact flag_of hF rfl rfl (fun h => hsub (by simpa using h))
      · obtain ⟨hl1, hnb⟩ := cs2_home hA hs
        simp only [step1F, step1, TokensInterpreterGoodIni.resMem, push]
        refine ⟨?_, ?_, ?_⟩
        · split_ifs with h0
          · intro _; rw [h0] at hnb; exact hnb
          · exact hF.1
        · split_ifs with h0
          · exact hF.2.1
          · intro _
            have : l = 1 := by omega
            rw [this] at hnb; exact hnb
        · intro h
          simp only [List.cons_append, List.nil_append, List.mem_cons, reduceCtorEq,
            false_or] at h
          refine hF.2.2 (hsub ?_)
          split_ifs at h <;> exact h
    case grab3 =>
      obtain ⟨hz, -, -, hK, -, φ, -, hstk, -⟩ := hA
      rw [hs] at hstk
      have hO : z = nb w w.h (1 - primP M) := hstk.1.1
      have hboth : nb w w.h 0 ≠ b ∧ nb w w.h 1 ≠ b := by
        cases hsr : M.sr1
        · have h2' : M.sr2 = true := by
            rcases TokensFStepIni.sr_of_knows hK (hs ▸ List.mem_cons_self ..) rfl with h | h
            · rw [hsr] at h; exact absurd h (by decide)
            · exact h
          refine ⟨?_, hF.2.1 h2'⟩
          have : primP M = 1 := by simp [primP, hsr]
          rw [this] at hO
          exact hO ▸ hz
        · refine ⟨hF.1 hsr, ?_⟩
          have : primP M = 0 := by simp [primP, hsr]
          rw [this] at hO
          exact hO ▸ hz
      simp only [step1F]
      split_ifs <;> first
        | exact flag_of hF rfl rfl
            (fun h => hsub (by simpa [TokensInterpreterGoodIni.resMem, push] using h))
        | exact ⟨fun _ => hboth.1, fun _ => hboth.2, fun _ => hboth⟩
    case r4go wake =>
      have hg := TokensFMovesInv.good_of_agOK hA
      rw [hs] at hg
      have hr : rest = [.r4fin] := hg
      have hboth := hF.2.2 (by rw [hs, hr]; simp)
      simp only [step1F]
      split_ifs <;> exact ⟨fun _ => hboth.1, fun _ => hboth.2, fun _ => hboth⟩
    case r4fin =>
      have hboth := hF.2.2 (by rw [hs]; simp)
      simp only [step1F, step1, TokensInterpreterGoodIni.resMem]
      exact ⟨fun _ => hboth.1, fun _ => hboth.2, fun _ => hboth⟩
    case vBack j =>
      obtain ⟨hz, -, -, -, -, φ, -, hstk, -⟩ := hA
      rw [hs] at hstk
      have hzj : z = βnode w M j := hstk.1.2.2
      simp only [step1F, step1]
      split_ifs with h0 h1 h2
      · subst h0
        have hzs : z = nb w w.h (primP M) := by
          rw [hzj]; simp [βnode, walkN, srL]
        have hboth := both_of M (hzs ▸ hz) (hV rfl h1 hzs)
        exact ⟨fun h => hF.1 h, fun h => hF.2.1 h, fun _ => hboth⟩
      · exact flag_of hF rfl rfl (fun h => hsub (by simpa [TokensInterpreterGoodIni.resMem, push] using h))
      · exact flag_of hF rfl rfl hsub
      · exact flag_of hF rfl rfl (fun h => hsub (by simpa [TokensInterpreterGoodIni.resMem, push] using h))
  · rw [step1F_eq N Δ v _ f hpf]
    obtain ⟨h1, h2, h3, -⟩ := step1_plain N Δ v { M with stk := rest } f hpf
    exact flag_of hF h1 h2 (fun h => hsub (h3 h))

/-- A control result with `vFwd`/`vBack` on its stack had one before, with the same `sr1`. -/
theorem frame_q (N Δ : ℕ) (v : NView) (M : Mem) (f : Fr) (rest : List Fr)
    (hs : M.stk = f :: rest) (hg : TokensInterpreterGoodIni.Good M.stk) (m' : Mem)
    (h : step1F N Δ v { M with stk := rest } f = .ctl m') (hv : hasV m'.stk = true) :
    hasV M.stk = true ∧ m'.sr1 = M.sr1 := by
  cases hpf : plainF f
  · cases f <;> simp only [plainF] at hpf <;> (try exact absurd hpf (by decide))
    case cs2 l ini => simp [step1F, step1] at h
    case grab3 => simp only [step1F] at h; split_ifs at h
    case r4go wake =>
      rw [hs] at hg
      have hr : rest = [.r4fin] := hg
      subst hr
      simp only [step1F] at h
      split_ifs at h <;> (cases h; simp [push, hasV_cons, hasV_nil, isV] at hv)
    case r4fin =>
      simp only [step1F, step1, Res.ctl.injEq] at h
      subst h; simp [hasV_cons, hasV_nil, isV] at hv
    case vBack j =>
      refine ⟨by rw [hs]; simp [hasV_cons, isV], ?_⟩
      simp only [step1F, step1] at h
      split_ifs at h <;> (cases h; rfl)
  · rw [step1F_eq N Δ v _ f hpf] at h
    obtain ⟨h1, -, -, h4⟩ := step1_plain N Δ v { M with stk := rest } f hpf
    rw [h] at h1
    exact ⟨by rw [hs]; exact h4 m' h hv, h1⟩

/-- **`execF` keeps `FlagOK`** from an invariant memory, given the Verify trigger's other
storeroom is safe (`hV`, read on the step's starting memory `M0`). -/
theorem execF_flag (w : GraphInst) (b : Fin w.n) (N Δ : ℕ) (hall : ∀ f, StepPresF w b N Δ f)
    (v : NView) (z : Fin w.n) (e : Option ℕ) (hd : v.degree = w.G.degree z) (he : v.entry = e)
    (M0 : Mem)
    (hV : hasV M0.stk = true → tok v none = 0 → z = nb w w.h (primP M0) →
      nb w w.h (1 - primP M0) ≠ b) :
    ∀ (fuel : ℕ) (m : Mem), AgOK w b z e m →
      TokensProtocolTraceSound.TraceBack w b z m.trace → FlagOK w b m →
      (hasV m.stk = true → hasV M0.stk = true ∧ m.sr1 = M0.sr1) →
      TokensFGood.ExecStopsF N Δ v fuel m →
      FlagOK w b (TokensInterpreterGoodIni.resMem (execF N Δ v fuel m)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro m _ _ _ _ hst
    exact hst.elim
  | succ f ih =>
    intro m hA hT hF hQ hst
    rcases hs : m.stk with _ | ⟨fr, rest⟩
    · exact absurd hs (stk_ne_nil_of_agOK hA)
    · have hV' : fr = .vBack 0 → tok v none = 0 → z = nb w w.h (primP m) →
          nb w w.h (1 - primP m) ≠ b := by
        intro hfr h0 hz
        subst hfr
        obtain ⟨h1, h2⟩ := hQ (by rw [hs]; simp [hasV_cons, isV])
        have hp : primP m = primP M0 := by simp [primP, h2]
        rw [hp] at hz ⊢
        exact hV h1 h0 hz
      have hFr := frame_flag w b N Δ v z e m fr rest hA hs hF hV'
      have hR := hall fr z e m rest v hA hT hs hd he
      have hS := TokensFExec.step1F_tp N Δ v { m with stk := rest } fr
      simp only [TokensFGood.ExecStopsF, hs] at hst
      simp only [execF, hs]
      rcases hr : step1F N Δ v { m with stk := rest } fr with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
      · rw [hr] at hFr; exact hFr
      · rw [hr] at hR hS hst hFr
        have hq := frame_q N Δ v m fr rest hs (TokensFMovesInv.good_of_agOK hA) m' hr
        refine ih m' hR (by rw [hS.1]; exact hT) hFr ?_ hst
        intro hv
        obtain ⟨h1, h2⟩ := hq hv
        obtain ⟨h3, h4⟩ := hQ h1
        exact ⟨h3, h2.trans h4⟩
      · rw [hr] at hFr; exact hFr

/-- `arriveE e m` has the same `sr1`, `sr2`, stack and `dang1` as `m`. `rule_flag` uses it to move
`FlagOK` and the danger-flag hypothesis `hD` from `m0` to `arriveE e m0`. -/
theorem arriveE_fields (e : Option ℕ) (m : Mem) :
    (arriveE e m).sr1 = m.sr1 ∧ (arriveE e m).sr2 = m.sr2 ∧ (arriveE e m).stk = m.stk ∧
      (arriveE e m).dang1 = m.dang1 := by
  unfold arriveE arrive
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- **R4's automatic trigger keeps `FlagOK`** (port 0 of H is safe by the danger flag `hD`,
port 1 is known, `sr2`, since R4 is inhibited inside Initialize). -/
theorem r4autoF_flag (w : GraphInst) (b : Fin w.n) (z : Fin w.n) (e : Option ℕ) (u : NView)
    (m : Mem) (hA : AgOKB w b z e m) (hT : TokensProtocolTraceSound.TraceBack w b z m.trace)
    (hF : FlagOK w b m)
    (hD : m.dang1 = true → z = w.h → tok u (some 0) = 0 → nb w w.h 0 ≠ b) :
    FlagOK w b (r4autoF u m) ∧
      (hasV (r4autoF u m).stk = true → hasV m.stk = true ∧ (r4autoF u m).sr1 = m.sr1) := by
  unfold r4autoF
  split
  · rename_i hc
    obtain ⟨⟨_, _, hne, hK, _, _⟩, hab⟩ := hA
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
    obtain ⟨⟨⟨⟨htr, hd⟩, hsr1⟩, h0⟩, hinh⟩ := hc
    have htr' : m.trace = [] := List.isEmpty_iff.mp htr
    rw [htr'] at hT
    have hz : z = w.h := hT
    have hsr2 : m.sr2 = true := by
      by_contra h2
      have h2 : m.sr2 = false := by simpa using h2
      obtain ⟨hall, hini1⟩ := hK hsr1 h2
      rcases hst : m.stk with _ | ⟨f, rest⟩
      · simp [hst, TokensInterpreterGoodIni.Good] at hne
      · have hf := hall f (by rw [hst]; exact List.mem_cons_self ..)
        have hinh' : inhibitF (f :: rest) = false := hst ▸ hinh
        cases f <;> simp [iniFr] at hf
        case ini1 x => rw [hini1 x rest hst] at hab; exact absurd hab (by simp)
        all_goals subst_vars; simp [inhibitF] at hinh'
    have hboth : nb w w.h 0 ≠ b ∧ nb w w.h 1 ≠ b :=
      ⟨hD hd hz (by simpa using h0), hF.2.1 hsr2⟩
    refine ⟨⟨fun h => hF.1 h, fun h => hF.2.1 h, fun _ => hboth⟩, ?_⟩
    intro hv
    simp [hasV_cons, hasV_nil, isV] at hv
  · exact ⟨hF, fun hv => ⟨hv, rfl⟩⟩

/-- The state of the core rule decodes to the memory of the `execF` result (or that memory with
a pending move). -/
theorem coreRuleF_flag (w : GraphInst) (b : Fin w.n) (N Δ s : ℕ) (u : NView) (m0 : Mem)
    (hs : Encodable.decode (α := Mem) s = some m0)
    (h : FlagOK w b (TokensInterpreterGoodIni.resMem
      (execF N Δ u 256 (r4autoF u (arrive u m0))))) :
    ∀ m, Encodable.decode (α := Mem) (coreRuleF N Δ s u).state = some m → FlagOK w b m := by
  intro m hm
  unfold coreRuleF at hm
  rw [hs] at hm
  simp only at hm
  rcases hx : execF N Δ u 256 (r4autoF u (arrive u m0)) with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩ <;>
    rw [hx] at hm h <;> simp only [TokensInterpreterGoodIni.resMem] at h
  · cases a with
    | wait =>
      simp only [Encodable.encodek, Option.some.injEq] at hm
      subst hm; exact h
    | go p =>
      simp only at hm
      split_ifs at hm <;> (simp only [Encodable.encodek, Option.some.injEq] at hm; subst hm; exact h)
  · simp only [Encodable.encodek, Option.some.injEq] at hm
    subst hm; exact h
  · simp only [Encodable.encodek, Option.some.injEq] at hm
    subst hm; exact h

/-- **The reply of `dobrevProtocolF`** of an agent at an invariant point keeps `FlagOK`. -/
theorem rule_flag (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) (s : ℕ) (m0 : Mem)
    (hs : Encodable.decode (α := Mem) s = some m0) (z : Fin w.n) (e : Option ℕ)
    (v : LocalView w.D) (hv : v.degree = w.G.degree z) (he : v.entry.map Fin.val = e)
    (hA : AgOKB w b z e (arriveE e m0))
    (hT : TokensProtocolTraceSound.TraceBack w b z (arriveE e m0).trace) (hF : FlagOK w b m0)
    (hD : m0.dang1 = true → z = w.h → tok (forget v) (some 0) = 0 → nb w w.h 0 ≠ b)
    (hV : hasV m0.stk = true → tok (forget v) none = 0 → z = nb w w.h (primP m0) →
      nb w w.h (1 - primP m0) ≠ b) :
    ∀ m, Encodable.decode (α := Mem) ((dobrevProtocolF w).rule s v).state = some m →
      FlagOK w b m := by
  set u := forget v with hu
  have hue : u.entry = e := he
  have hud : u.degree = w.G.degree z := hv
  have harr : arrive u m0 = arriveE e m0 := by rw [arrive_eq_arriveE, hue]
  obtain ⟨a1, a2, a3, a4⟩ := arriveE_fields e m0
  have hFa : FlagOK w b (arriveE e m0) := flag_of hF a1 a2 (fun h => by rw [a3] at h; exact h)
  obtain ⟨hFM, hQM⟩ := r4autoF_flag w b z e u (arriveE e m0) hA hT hFa
    (fun hd hz h0 => hD (a4 ▸ hd) hz h0)
  set M := r4autoF u (arrive u m0) with hM
  rw [← harr] at hFM hQM hA hT
  have hAM : AgOKB w b z e M := by rw [hM]; exact TokensFExec.r4autoF_agOKB w b z e _ u hA
  have hTM : TokensProtocolTraceSound.TraceBack w b z M.trace := by
    rw [hM, (TokensFExec.r4autoF_tp u _).1]; exact hT
  have hGM : TokensInterpreterGoodIni.Good M.stk := TokensFMovesInv.good_of_agOK hAM.1
  have hstop := TokensFGood.execF_stops_of_good w.n (delta w) u M hGM
  have hQ : hasV M.stk = true → hasV m0.stk = true ∧ M.sr1 = m0.sr1 := by
    intro h
    obtain ⟨h1, h2⟩ := hQM h
    have e1 : (arrive u m0).stk = m0.stk := by rw [harr]; exact a3
    have e2 : (arrive u m0).sr1 = m0.sr1 := by rw [harr]; exact a1
    exact ⟨e1 ▸ h1, h2.trans e2⟩
  have hX := execF_flag w b w.n (delta w) (TokensFReach.stepPresF_all w b hb) u z e hud hue m0
    hV 256 M hAM.1 hTM hFM hQ hstop
  intro m hm
  have hst : ((dobrevProtocolF w).rule s v).state =
      (genRuleF w.n (delta w) w.D s v).state := rfl
  rw [hst] at hm
  unfold genRuleF TokensProtocolImplementation.guard at hm
  split_ifs at hm
  · exact coreRuleF_flag w b w.n (delta w) s u m0 hs hX m hm
  · simp only [holdReply] at hm
    rw [hs, Option.some.injEq] at hm
    subst hm; exact hF

/-- The danger flag at the view of an agent at H: an empty port 0 is not into Bh
(`TokensProtocolFDang1.dobrevF_dang1_port0`). -/
theorem dang_view (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) {k : ℕ}
    {c : Configuration w k} (hc : Reachable b (dobrevProtocolF w) c) (i : Fin k) (m0 : Mem)
    (hdec : Encodable.decode (α := Mem) (c.agents.state i) = some m0) (x : Fin w.n)
    (v : LocalView w.D) (hvt : ∀ p, v.tokens p = c.resources.places (x, p)) :
    m0.dang1 = true → x = w.h → tok (forget v) (some 0) = 0 → nb w w.h 0 ≠ b := by
  intro hd hx h0 hnb
  have hD0 : 0 < w.D :=
    lt_of_lt_of_le (TokensProtocolFDang1.pos_degree_home w) (w.G.degree_le w.h)
  set q : Fin w.D := ⟨0, hD0⟩
  have hq : w.G.nbr w.h q = b := by rw [← TokensFStepIni.nb_val]; exact hnb
  have hpos := TokensProtocolFDang1.dobrevF_dang1_port0 w b hb hc i m0 hdec hd q rfl hq
  rw [TokensProtocolFDang1.tok_forget0 v q rfl, hvt, hx] at h0
  omega

/-- The Verify trigger at the view of an agent: an empty primary storeroom means the other one
is not Bh (`TokensProtocolFTokDebt.dobrevF_verify_token_safe`). -/
theorem verify_view (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) {k : ℕ}
    {c : Configuration w k} (hc : Reachable b (dobrevProtocolF w) c) (i : Fin k) (m0 : Mem)
    (hdec : Encodable.decode (α := Mem) (c.agents.state i) = some m0)
    (hlive : c.agents.status i ≠ .dead) (x : Fin w.n)
    (v : LocalView w.D) (hvt : ∀ p, v.tokens p = c.resources.places (x, p)) :
    hasV m0.stk = true → tok (forget v) none = 0 → x = nb w w.h (primP m0) →
      nb w w.h (1 - primP m0) ≠ b := by
  intro hv h0 hx
  refine TokensProtocolFTokDebt.dobrevF_verify_token_safe w b hb hc i m0 hdec hlive
    (hasV_exists hv) ?_
  have : tok (forget v) none = v.tokens none := rfl
  rw [this, hvt, hx] at h0
  exact h0

/-- **One step keeps `FlagOK`** for every agent of a reachable configuration of
`dobrevProtocolF`. -/
theorem dobrevF_flagOK_step (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) {k : ℕ}
    {c d : Configuration w k} {i : Fin k} {death : Bool}
    (hc : Reachable b (dobrevProtocolF w) c)
    (hf : ∀ j m, Encodable.decode (α := Mem) (c.agents.state j) = some m → FlagOK w b m)
    (hs : Step b (dobrevProtocolF w) c d i death) :
    ∀ j m, Encodable.decode (α := Mem) (d.agents.state j) = some m → FlagOK w b m := by
  intro j m hm
  cases hs with
  | delay => exact hf j m hm
  | node _ r en _ _ =>
    obtain ⟨h1, -, -, -⟩ := TokensProtocolTraceSound.compute_fields c i r
      ((dobrevProtocolF w).rule (c.agents.state i) (localView c i))
    rw [h1] at hm
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self] at hm
      have hi := TokensFTrace.invF_reachable w b hb hc j
      rw [en.1] at hi
      obtain ⟨-, m0, hdec, -⟩ := hi
      have hA := TokensFReach.movesInvF_reachable w b hb hc j (c.agents.pos j)
        ((c.agents.entry j).map Fin.val) (arriveE ((c.agents.entry j).map Fin.val) m0)
        ⟨m0, hdec, Or.inl ⟨en.1, rfl, rfl, rfl⟩⟩
      have hT := (TokensFTrace.dobrevF_trace_sound w b hb hc j m0 hdec).1 en.1
      rw [arrive_eq_arriveE] at hT
      have hvt : ∀ p, (localView c j).tokens p = c.resources.places (c.agents.pos j, p) :=
        fun _ => rfl
      have hlive : c.agents.status j ≠ .dead := by rw [en.1]; simp
      exact rule_flag w b hb _ m0 hdec _ _ (localView c j) rfl rfl hA hT (hf j m0 hdec)
        (dang_view w b hb hc j m0 hdec _ _ hvt) (verify_view w b hb hc j m0 hdec hlive _ _ hvt)
        m hm
    · rw [Function.update_of_ne hj] at hm
      exact hf j m hm
  | arrival _ p tail transit _ safe r _ _ =>
    obtain ⟨hpos, hent, hstu, hsta⟩ := TokensProtocolWaitsHome.delivered_fields c b i p safe
    obtain ⟨h1, -, -, -⟩ := TokensProtocolTraceSound.compute_fields (delivered c b i p) i r
      ((dobrevProtocolF w).rule ((delivered c b i p).agents.state i)
        (localView (delivered c b i p) i))
    rw [h1, hsta] at hm
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self] at hm
      have hi := TokensFTrace.invF_reachable w b hb hc j
      rw [transit] at hi
      obtain ⟨hxb, hlt, m0, hdec, hpd, hw⟩ := hi
      have hA := TokensFReach.movesInvF_reachable w b hb hc j (w.G.nbr (c.agents.pos j) p)
        (some (w.G.rev (c.agents.pos j) p).val)
        (arriveE (some (w.G.rev (c.agents.pos j) p).val) m0)
        ⟨m0, hdec, Or.inr ⟨p, transit, hlt, rfl, safe, rfl, rfl⟩⟩
      have hp1 : (delivered c b j p).agents.pos j = w.G.nbr (c.agents.pos j) p := by
        rw [hpos, Function.update_self]
      have hp2 : ((delivered c b j p).agents.entry j).map Fin.val =
          some (w.G.rev (c.agents.pos j) p).val := by
        rw [hent, Function.update_self]
        rfl
      have hp2' : (localView (delivered c b j p) j).entry =
          some (w.G.rev (c.agents.pos j) p) := by
        show (delivered c b j p).agents.entry j = _
        rw [hent, Function.update_self]
      have hhere : TokensProtocolTraceSound.HereOK w b m0 (w.G.nbr (c.agents.pos j) p)
          (some (w.G.rev (c.agents.pos j) p)) := by
        unfold TokensProtocolTraceSound.HereOK
        rw [hpd]
        exact ⟨c.agents.pos j, p, rfl, hlt, hxb, hw, rfl, rfl⟩
      have hT := TokensProtocolTraceSound.arrive_ok w b m0 _ _
        (localView (delivered c b j p) j) hp2' hhere
      rw [arrive_eq_arriveE] at hT
      have he : (forget (localView (delivered c b j p) j)).entry =
          some (w.G.rev (c.agents.pos j) p).val := hp2
      rw [he] at hT
      have hv : (localView (delivered c b j p) j).degree =
          w.G.degree (w.G.nbr (c.agents.pos j) p) := by
        show w.G.degree _ = _
        rw [hp1]
      have hvt : ∀ q, (localView (delivered c b j p) j).tokens q =
          c.resources.places (w.G.nbr (c.agents.pos j) p, q) := by
        intro q
        show (delivered c b j p).resources.places ((delivered c b j p).agents.pos j, q) = _
        rw [hp1]
        rfl
      have hlive : c.agents.status j ≠ .dead := by rw [transit]; simp
      exact rule_flag w b hb _ m0 hdec _ _ (localView (delivered c b j p) j) hv hp2 hA hT
        (hf j m0 hdec) (dang_view w b hb hc j m0 hdec _ _ hvt)
        (verify_view w b hb hc j m0 hdec hlive _ _ hvt) m hm
    · rw [Function.update_of_ne hj] at hm
      exact hf j m hm
  | death _ p tail transit _ black =>
    have e1 : (destroy c b i p).agents.state = c.agents.state := by
      simp [destroy, delivered, arriveStep, net, black]
    rw [e1] at hm
    exact hf j m hm


end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFFlagStep
