module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolWaitsHome
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolStoreCs2
public import MobilityMatters.Survey.BlackHoleSearch.TokensPortsInv

@[expose] public section

/-!
# Dobrev token protocol: Grab-Token line 4 stands at the other storeroom, the primary one known (hub #3341 split)

Source: Dobrev, Flocchini, Královič, Santoro, *Exploring an unknown dangerous graph using tokens*,
TCS 472 (2013): Alg. 5 Grab-Token (p. 36: start in H; line 2 primary storeroom, line 3 back to H, line 4 the
other storeroom); `primP m = if m.sr1 then 0 else 1`.
`RunsInReply` (TokensProtocolWaitsHome): in a node or arrival reply of agent `i` on a reachable
configuration, the frame interpreter runs frame `fr` on memory `m1`.

| source | Lean name | status |
|---|---|---|
| p. 36: at `grab3` the agent stands at `Sr_(1 - primP)` (safe) and knows its primary storeroom | `dobrev_grab3_other_safe` | PROVED |
| (helper) frames run only at H (`grab0`, `r4grab`, `sus0`, `sus3`, `sus4`, `scan _ false _`) lie directly below `home` (or `sus3` below `scan _ _ true`), or on top with the trace empty | `isNE`, `cls`, `al`, `okS`, `SOK2`, `okS_01`, `okS_02`, `okS_21` | PROVED |
| (helper) frames run right after a move (`grab1`–`grab3`, `sus1`, `sus2`) only on top, with their trace (`grab3`: `[(1 - primP, e)]`) | `isP`, `noP`, `PT`, `pf`, `pf_of_noP` | PROVED |
| (helper) knowledge: `sr1` or `sr2`, or one of the five Initialize stacks | `IS`, `K`, `flags_mono`, `step1_K` | PROVED |
| (helper) running-memory invariant through a frame, `exec`, `Runs`, the R4 trigger | `RI`, `FRes`, `step1_stk`, `frame_ri`, `exec_ri`, `runs_grab3`, `runs_trace_eq`, `r4auto_ri` | PROVED |
| (helper) stored memories after every arrival (`arrE`), on every reachable configuration | `arrE`, `SI`, `ctx_arrE`, `rule_si3`, `Inv3`, `inv3_reachable`, `inv3_ctx` | PROVED |

Proof: the flags only grow (`cs2 _ true`, `r4fin`); before the first one is set the stack is one of the
Initialize stacks (`IS`), so whenever a Grab-Token frame is on the stack `sr1` or `sr2` holds (`K`).
Positionally: `grab0` runs with the trace empty (it is pushed below `home` by Wake-Up and R4, or on top
at H by Suspend, `r4grab`, or after the return move of `grab3`); its move to `Sr_primP` leaves the trace
`[(primP, e)]` at `grab1`; the move back through the entry port cancels it (`arrive`), so `grab2` runs
with the trace empty; its move through port `1 - primP` leaves the trace `[(1 - primP, e)]` at `grab3`.
Every move of these frames is through a port below the degree (degree ≥ 2, `TokensPortsInv.degree_two_le`;
the back port by `TraceBack`). Reading that trace back (`TokensProtocolTraceSound.TraceBack`) gives
`nbr H (1 - primP) = ` the agent's node, which is not Bh (`TokensProtocolStoreCs2.ctx_here`).
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolStoreGrab3
open MobilityMatters.Assemble.BlackHole
open TokenPlaces TokensProtocolImplementation TokensProtocolWaitsHome

/-! ## Stack shape: frames that run at H -/

/-- Frames that run only with the trace empty. -/
def isNE : Fr → Bool
  | .grab0 => true
  | .r4grab _ => true
  | .sus0 => true
  | .sus3 => true
  | .sus4 => true
  | .scan _ false _ => true
  | _ => false

/-- The class of a frame for the frame below it: `1` (`home`) allows every frame, `2`
(`scan _ _ true`) allows `sus3`, `0` allows none. -/
def cls : Fr → ℕ
  | .home => 1
  | .scan _ _ true => 2
  | _ => 0

/-- The frame `sus3` (Alg. 6, p. 37), the only frame running at H that `cls 2`
(`scan _ _ true` directly above) allows. -/
def isSus3 : Fr → Bool
  | .sus3 => true
  | _ => false

/-- `al k f`: a frame of class `k` (`cls`) directly above allows `f` at the head of the rest:
class `1` allows every frame, class `2` only `sus3`, class `0` none. -/
def al (k : ℕ) (f : Fr) : Bool := k == 1 || (k == 2 && isSus3 f)

/-- Every frame running only at H lies directly below a frame that allows it. -/
def okS : ℕ → List Fr → Bool
  | _, [] => true
  | k, f :: rest => (!isNE f || al k f) && okS (cls f) rest

/-- Weakening of the class of the frame above: class `0` (allows nothing) to class `1`
(allows everything). Only the head reads the class. -/
theorem okS_01 (l : List Fr) (h : okS 0 l = true) : okS 1 l = true := by
  cases l with
  | nil => rfl
  | cons f r =>
    simp only [okS, Bool.and_eq_true] at h ⊢
    exact ⟨by simp [al], h.2⟩

/-- Weakening of the class of the frame above: class `2` (allows `sus3`) to class `1`. -/
theorem okS_21 (l : List Fr) (h : okS 2 l = true) : okS 1 l = true := by
  cases l with
  | nil => rfl
  | cons f r =>
    simp only [okS, Bool.and_eq_true] at h ⊢
    exact ⟨by simp [al], h.2⟩

/-- Weakening of the class of the frame above: class `0` (allows nothing) to class `2`
(allows `sus3`). -/
theorem okS_02 (l : List Fr) (h : okS 0 l = true) : okS 2 l = true := by
  cases l with
  | nil => rfl
  | cons f r =>
    simp only [okS, Bool.and_eq_true] at h ⊢
    refine ⟨?_, h.2⟩
    have h1 := h.1
    simp only [al, Bool.or_eq_true, Bool.not_eq_true'] at h1 ⊢
    rcases h1 with h1 | h1
    · exact Or.inl h1
    · simp at h1

/-- The stack shape: nothing that runs at H is exposed, or the trace is empty. -/
def SOK2 (m : Mem) : Prop := okS 0 m.stk = true ∨ (m.trace = [] ∧ okS 1 m.stk = true)

/-! ## Frames run right after a move -/

/-- Frames run right after a move of Grab-Token (Alg. 5, p. 36: `grab1`–`grab3`) or Suspend
(Alg. 6, p. 37: `sus1`, `sus2`); they may lie only on top of the stack. -/
def isP : Fr → Bool
  | .grab1 => true
  | .grab2 => true
  | .grab3 => true
  | .sus1 => true
  | .sus2 => true
  | _ => false

/-- No frame of the list is run right after a move (`isP`). -/
def noP : List Fr → Bool
  | [] => true
  | f :: r => !isP f && noP r

/-- The trace with which a frame run right after a move starts. -/
def PT : Fr → Mem → Prop
  | .grab1, m => ∃ s, m.trace = [s]
  | .sus1, m => ∃ s, m.trace = [s]
  | .grab2, m => m.trace = []
  | .sus2, m => m.trace = []
  | .grab3, m => ∃ e, m.trace = [(1 - primP m, e)]
  | _, _ => True

/-- The stack condition for frames run right after a move: the top frame has its starting
trace (`PT`) for the memory `m`, and no other frame of the stack is such a frame (`noP`). -/
def pf : List Fr → Mem → Prop
  | [], _ => True
  | f :: r, m => PT f m ∧ noP r = true

/-- Unfolding `pf` on the empty stack. -/
theorem pf_nil (m : Mem) : pf [] m = True := rfl

/-- Unfolding `pf` on a nonempty stack. -/
theorem pf_cons (f : Fr) (r : List Fr) (m : Mem) : pf (f :: r) m = (PT f m ∧ noP r = true) := rfl

/-- A frame not run right after a move (`isP f = false`) puts no condition on the trace. -/
theorem PT_of_notP {f : Fr} (m : Mem) (h : isP f = false) : PT f m := by
  cases f <;> simp_all [isP, PT]

/-- A stack holding no frame run right after a move satisfies `pf` for every memory. -/
theorem pf_of_noP {l : List Fr} (m : Mem) (h : noP l = true) : pf l m := by
  cases l with
  | nil => trivial
  | cons f r =>
    simp only [noP, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨PT_of_notP m h.1, h.2⟩

/-- `PT` does not read the stack: it survives replacing the stack of the memory. -/
theorem PT_stk {fr : Fr} {M : Mem} {l : List Fr} (h : PT fr M) : PT fr { M with stk := l } := by
  cases fr <;> exact h

/-- Unfolding of the primary storeroom port `primP` (p. 36: port `0` if `sr1`, else `1`). -/
theorem primP_def (m : Mem) : primP m = if m.sr1 = true then 0 else 1 := rfl

/-- The port `primP` (unfolded) is below `2`; used by `simp` in `step1_stk`. -/
theorem ite01_lt (c : Bool) : (if c = true then (0 : ℕ) else 1) < 2 := by
  cases c <;> decide

/-- The other storeroom port `1 - primP` (unfolded) is below `2`; used by `simp` in `step1_stk`. -/
theorem one_sub_ite01_lt (c : Bool) : 1 - (if c = true then (0 : ℕ) else 1) < 2 := by
  cases c <;> decide

/-- The port `primP` (unfolded) is at most `1`; used by `simp` in `step1_stk`. -/
theorem ite01_le (c : Bool) : (if c = true then (0 : ℕ) else 1) ≤ 1 := by
  cases c <;> decide

/-- The other storeroom port `1 - primP` (unfolded) is at most `1`; used by `simp` in `step1_stk`. -/
theorem one_sub_ite01_le (c : Bool) : 1 - (if c = true then (0 : ℕ) else 1) ≤ 1 := by
  cases c <;> decide

/-- Arrival bookkeeping with entry port `e`. -/
def arrE (e : ℕ) (m : Mem) : Mem :=
  match m.pending with
  | none => m
  | some p =>
    { m with pending := none,
             trace := match m.trace with
               | s :: t => if p = s.2 then t else (p, e) :: m.trace
               | [] => [(p, e)] }

/-- With no pending move, `arrE e` changes nothing. -/
theorem arrE_none {e : ℕ} {m : Mem} (h : m.pending = none) : arrE e m = m := by
  unfold arrE
  rw [h]

/-- `arrive u m` is `arrE e m` when no move is pending or the view's entry port is `some e`
(`arrive` reads only the entry port of the view). -/
theorem arrive_eq_arrE (u : NView) (m : Mem) (e : ℕ) (h : m.pending = none ∨ u.entry = some e) :
    arrive u m = arrE e m := by
  unfold arrive arrE
  rcases hp : m.pending with _ | p
  · rfl
  · rcases h with h | h
    · rw [hp] at h
      cases h
    · simp only [h]
      rfl

/-- The stack part of the running-memory invariant: the shape `SOK2` and the trace condition
`pf` for frames run right after a move. -/
def StkRI (m : Mem) : Prop := SOK2 m ∧ pf m.stk m

/-- What one frame guarantees for the stack shape. -/
def FS : Res → Prop
  | .act _ .wait _ m' => StkRI m'
  | .act _ (.go p) _ m' =>
      (∀ e, StkRI (arrE e { m' with pending := some p })) ∧ (StkRI m' ∨ p < 2 ∨ p = backP m')
  | .ctl m' => StkRI m'
  | .fin _ m' => StkRI m'

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
/-- **One frame keeps the stack shape.** Let `m` be the memory with `fr` already popped (as
`exec` calls `step1`). If the rest of the stack fits under `fr` (`okS (cls fr)`), `fr` runs with
the trace empty when it runs only at H (`isNE`), the rest holds no frame run right after a move
(`noP`), and `fr` has its starting trace (`PT fr m`), then the result satisfies `FS`. Proof: case
analysis on every frame and branch of `step1`. -/
theorem step1_stk (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr)
    (hS : okS (cls fr) m.stk = true) (hN : isNE fr = true → m.trace = [])
    (hP : noP m.stk = true) (hT : PT fr m) : FS (step1 N Δ v m fr) := by
  cases fr
  case grab1 =>
    obtain ⟨s, hs⟩ := hT
    simp only [step1]
    split <;> simp_all [FS, StkRI, SOK2, pf_nil, pf_cons, PT, push, okS, cls, isNE, al, isSus3, isP, noP,
      arrE, backP, pf_of_noP]
  case sus1 =>
    obtain ⟨s, hs⟩ := hT
    simp only [step1]
    simp_all [FS, StkRI, SOK2, pf_nil, pf_cons, PT, push, okS, cls, isNE, al, isSus3, isP, noP,
      arrE, backP, pf_of_noP]
  case grab3 =>
    obtain ⟨e0, hs⟩ := hT
    simp only [step1]
    (repeat' split) <;> simp_all [FS, StkRI, SOK2, pf_nil, pf_cons, PT, push, okS, cls, isNE, al, isSus3, isP,
      noP, arrE, backP, pf_of_noP]
  case scan x here prog =>
    cases here <;> cases prog <;> simp only [step1] <;> (repeat' split) <;>
      simp_all [FS, StkRI, SOK2, pf_nil, pf_cons, PT, push, okS, cls, isNE, al, isSus3, isP, noP, arrE,
        pf_of_noP, okS_01, okS_02, okS_21]
  all_goals (simp only [step1]; (repeat' split) <;>
    simp_all [FS, StkRI, SOK2, pf_nil, pf_cons, PT, push, okS, cls, isNE, al, isSus3, isP, noP, arrE,
      pf_of_noP, okS_01, okS_02, okS_21, addNode, addQuasi, primP_def, ite01_lt,
      one_sub_ite01_lt, ite01_le, one_sub_ite01_le])

/-! ## Knowledge of a storeroom -/

/-- The Initialize stacks (before a storeroom is known). -/
def IS (l : List Fr) (ab : Bool) : Prop :=
  (l = [.ini0] ∧ ab = false) ∨ (∃ x, l = [.cs0 x true, .ini1 x] ∧ ab = false) ∨
    (∃ x, l = [.ini1 x] ∧ ab = true) ∨ (∃ x, l = [.cs1 x true, .ini1 x] ∧ ab = false) ∨
    (∃ x, l = [.cs2 x true, .ini1 x])

/-- The agent knows a storeroom, or runs Initialize. -/
def K (m : Mem) : Prop := m.sr1 = true ∨ m.sr2 = true ∨ IS m.stk m.abort

/-- The memory of a frame result. -/
def rm : Res → Mem
  | .act _ _ _ m => m
  | .ctl m => m
  | .fin _ m => m

set_option maxHeartbeats 4000000 in
/-- The storeroom flags only grow: no frame resets `sr1` or `sr2`. -/
theorem flags_mono (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) :
    (m.sr1 = true → (rm (step1 N Δ v m fr)).sr1 = true) ∧
      (m.sr2 = true → (rm (step1 N Δ v m fr)).sr2 = true) := by
  cases fr
  case scan x here prog =>
    cases here <;> cases prog <;> simp only [step1] <;> (repeat' split) <;>
      simp_all [rm, push]
  all_goals (simp only [step1]; (repeat' split) <;> simp_all [rm, push, addNode, addQuasi])

/-- **One frame keeps `K`.** If a flag is set, it stays set (`flags_mono`); if the stack
`fr :: m.stk` is an Initialize stack (`IS`), the result is again an Initialize stack or sets a
flag (case analysis on the five shapes). -/
theorem step1_K (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr)
    (hK : m.sr1 = true ∨ m.sr2 = true ∨ IS (fr :: m.stk) m.abort) :
    K (rm (step1 N Δ v m fr)) := by
  rcases hK with h | h | hI
  · exact Or.inl ((flags_mono N Δ v m fr).1 h)
  · exact Or.inr (Or.inl ((flags_mono N Δ v m fr).2 h))
  · rcases hI with ⟨h1, h2⟩ | ⟨x, h1, h2⟩ | ⟨x, h1, h2⟩ | ⟨x, h1, h2⟩ | ⟨x, h1⟩ <;>
      obtain ⟨rfl, hst⟩ := List.cons.inj h1 <;> simp only [step1] <;> (repeat' split) <;>
      simp_all [K, IS, rm, push]

/-- `K` does not read `pending`. -/
theorem K_pend {m : Mem} (q : Option ℕ) (h : K m) : K { m with pending := q } := h

/-- `K` survives the arrival bookkeeping `arrE` (it changes only `pending` and `trace`). -/
theorem K_arrE {m : Mem} (e : ℕ) (h : K m) : K (arrE e m) := by
  unfold arrE
  split
  · exact h
  · exact h

/-! ## The running-memory invariant -/

/-- **The running-memory invariant**: a storeroom is known or Initialize runs (`K`), the stack
shape (`SOK2`), and the trace condition for frames run right after a move (`pf`). -/
def RI (m : Mem) : Prop := K m ∧ SOK2 m ∧ pf m.stk m

/-- What one frame (or `exec`) guarantees for `RI`: a wait, a control step or a termination
leaves `RI`; a move `go p` leaves `RI` after the arrival bookkeeping for every entry port, and,
for the memory kept when the port is invalid, `RI` or `p < 2` or `p = backP m'` (ports that are
valid, as every degree is at least `2`). -/
def FRes : Res → Prop
  | .act _ .wait _ m' => RI m'
  | .act _ (.go p) _ m' =>
      (∀ e, RI (arrE e { m' with pending := some p })) ∧ (RI m' ∨ p < 2 ∨ p = backP m')
  | .ctl m' => RI m'
  | .fin _ m' => RI m'

/-- **One frame keeps `RI`.** From a memory `M` with `RI M` and stack `fr :: rest`, running `fr`
on the popped memory gives `FRes`: `step1_stk` for the shape and `step1_K` for the knowledge. -/
theorem frame_ri (N Δ : ℕ) (v : NView) {M : Mem} {fr : Fr} {rest : List Fr}
    (hM : RI M) (hs : M.stk = fr :: rest) : FRes (step1 N Δ v { M with stk := rest } fr) := by
  obtain ⟨hK, hS, hpf⟩ := hM
  rw [hs] at hpf
  obtain ⟨hT, hP⟩ := hpf
  have hS' : okS (cls fr) rest = true ∧ (isNE fr = true → M.trace = []) := by
    rcases hS with h | ⟨ht, h⟩ <;> rw [hs] at h <;> simp only [okS, Bool.and_eq_true] at h
    · refine ⟨h.2, fun hn => ?_⟩
      have h1 := h.1
      simp [hn, al] at h1
    · exact ⟨h.2, fun _ => ht⟩
  have hF := step1_stk N Δ v { M with stk := rest } fr hS'.1 hS'.2 hP (PT_stk hT)
  have hKF := step1_K N Δ v { M with stk := rest } fr (by
    rcases hK with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rw [hs] at h
      exact Or.inr (Or.inr h))
  rcases hr : step1 N Δ v { M with stk := rest } fr with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩ <;>
    rw [hr] at hF hKF
  · cases a with
    | wait => exact ⟨hKF, hF⟩
    | go p =>
      refine ⟨fun e => ⟨K_arrE e (K_pend (some p) hKF), (hF.1 e).1, (hF.1 e).2⟩, ?_⟩
      rcases hF.2 with h | h | h
      · exact Or.inl ⟨hKF, h⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  · exact ⟨hKF, hF⟩
  · exact ⟨hKF, hF⟩

/-- **`exec` keeps `RI`**: for any fuel, `exec` from an `RI` memory returns `FRes` (induction on
the fuel, `frame_ri` for each frame, the induction hypothesis after a control step). -/
theorem exec_ri (N Δ : ℕ) (v : NView) : ∀ (f : ℕ) (M : Mem), RI M → FRes (exec N Δ v f M)
  | 0, M, h => by
    simp only [exec]
    exact h
  | f + 1, M, h => by
    simp only [exec]
    rcases hs : M.stk with _ | ⟨fr, rest⟩
    · exact h
    · have key := frame_ri N Δ v h hs
      dsimp only
      rcases h1 : step1 N Δ v { M with stk := rest } fr with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
      · dsimp only
        rw [h1] at key
        exact key
      · dsimp only
        rw [h1] at key
        exact exec_ri N Δ v f m' key
      · dsimp only
        rw [h1] at key
        exact key

/-- When `Runs` reaches `grab3`, a storeroom is known and the trace is `[(1 - primP, e)]`. -/
theorem runs_grab3 {N Δ : ℕ} {v : NView} {f : ℕ} {M m1 : Mem}
    (h : Runs N Δ v f M m1 .grab3) : RI M →
    (m1.sr1 = true ∨ m1.sr2 = true) ∧ ∃ e, m1.trace = [(1 - primP m1, e)] := by
  generalize hfr : Fr.grab3 = fr at h
  induction h with
  | @top f M fr rest hs =>
    intro hM
    subst hfr
    obtain ⟨hK, -, hpf⟩ := hM
    rw [hs] at hpf
    obtain ⟨hT, -⟩ := hpf
    refine ⟨?_, hT⟩
    rcases hK with h | h | hI
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      rw [hs] at hI
      simp [IS] at hI
  | @ctl f M M' m1 fr0 fr1 rest hs hc hr ih =>
    intro hM
    have key := frame_ri N Δ v hM hs
    rw [hc] at key
    exact ih hfr key

/-- `Runs` does not change the trace: the frames passed are control steps, which keep it
(`TokensProtocolTraceSound.step1_tp`). -/
theorem runs_trace_eq {N Δ : ℕ} {v : NView} {f : ℕ} {M m1 : Mem} {fr : Fr}
    (h : Runs N Δ v f M m1 fr) : m1.trace = M.trace := by
  induction h with
  | top hs => rfl
  | @ctl f m m' m1 fr fr1 rest hs hc hr ih =>
    have key := TokensProtocolTraceSound.step1_tp N Δ v { m with stk := rest } fr
    rw [hc] at key
    exact ih.trans key.1

/-- **The R4 trigger keeps `RI`** (R4, p. 35). If `r4auto` fires, the new stack
`[r4go _, r4fin]` has the shape and no frame run right after a move, and the knowledge part holds
because the trigger is inhibited on every Initialize stack (`inhibit`); otherwise the memory is
unchanged. -/
theorem r4auto_ri (u : NView) (M : Mem) (h : RI M) : RI (r4auto u M) := by
  unfold r4auto
  split
  · rename_i hc
    refine ⟨?_, Or.inl (by simp [okS, isNE, cls, al]), by simp [pf_cons, PT, noP, isP]⟩
    obtain ⟨hK, -, -⟩ := h
    rcases hK with h1 | h2 | hI
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exfalso
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
      rcases hI with ⟨h1, -⟩ | ⟨x, h1, -⟩ | ⟨x, h1, -⟩ | ⟨x, h1, -⟩ | ⟨x, h1⟩ <;>
        rw [h1] at hc <;> simp [inhibit] at hc
  · exact h

/-! ## Stored memories on reachable configurations -/

/-- A stored memory: after the arrival bookkeeping with any entry port, `RI` holds. -/
def SI (m : Mem) : Prop := ∀ e, RI (arrE e m)

/-- If the trace reads back from node `x` (`TraceBack`), the back port `backP m` is a port of
`x`: `0` for an empty trace (degree ≥ 2, `TokensPortsInv.degree_two_le`), otherwise the entry port
of the last move, a reverse port of `x`. -/
theorem backP_lt_deg (w : GraphInst) (b x : Fin w.n) (m : Mem)
    (htr : TokensProtocolTraceSound.TraceBack w b x m.trace) : backP m < w.G.degree x := by
  rcases htm : m.trace with _ | ⟨s, t⟩
  · simp only [backP, htm]
    have := TokensPortsInv.degree_two_le w x
    omega
  · simp only [backP, htm]
    rw [htm] at htr
    obtain ⟨y, o, -, ho, hnb, hrv, -, -⟩ := htr
    have := w.G.rev_valid y o ho
    rw [hnb] at this
    omega

/-- In a reply context, `arrive` is `arrE` for the entry port of the view. -/
theorem ctx_arrE (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    {c' : Configuration w (delta w + 1)} {i : Fin (delta w + 1)} (hctx : ReplyCtx w b c' i)
    {m : Mem} (hm : Encodable.decode (α := Mem) (c'.agents.state i) = some m) :
    ∃ e, arrive (forget (localView c' i)) m = arrE e m := by
  obtain ⟨-, hH⟩ := TokensProtocolStoreCs2.ctx_here w b hb hctx
  have hh := hH m hm
  unfold TokensProtocolTraceSound.HereOK at hh
  rcases hp : m.pending with _ | p
  · exact ⟨0, arrive_eq_arrE _ _ _ (Or.inl hp)⟩
  · rw [hp] at hh
    obtain ⟨y, q, -, -, -, -, -, hent⟩ := hh
    refine ⟨(w.G.rev y q).val, arrive_eq_arrE _ _ _ (Or.inr ?_)⟩
    simp [forget, localView, hent]

/-- One reply keeps `SI`. -/
theorem rule_si3 (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    {c' : Configuration w (delta w + 1)} {i : Fin (delta w + 1)} (hctx : ReplyCtx w b c' i)
    {m0 : Mem} (hdec : Encodable.decode (α := Mem) (c'.agents.state i) = some m0)
    (hsi : SI m0) :
    ∃ m, Encodable.decode (α := Mem)
      ((dobrevProtocol w).rule (c'.agents.state i) (localView c' i)).state = some m ∧
      SI m := by
  obtain ⟨-, -, htb⟩ := ctx_facts w b hb hctx
  have htr := htb m0 hdec
  obtain ⟨e, harr⟩ := ctx_arrE w b hb hctx hdec
  have hM : RI (r4auto (forget (localView c' i)) (arrive (forget (localView c' i)) m0)) := by
    rw [harr]
    exact r4auto_ri _ _ (hsi e)
  have hpd := (TokensProtocolTraceSound.r4auto_tp (forget (localView c' i))
    (arrive (forget (localView c' i)) m0)).2.trans
      (TokensProtocolTraceSound.arrive_pending (forget (localView c' i)) m0)
  rw [← (TokensProtocolTraceSound.r4auto_tp (forget (localView c' i))
    (arrive (forget (localView c' i)) m0)).1] at htr
  have hdeg : (forget (localView c' i)).degree = w.G.degree (c'.agents.pos i) := rfl
  have h2 := TokensPortsInv.degree_two_le w (c'.agents.pos i)
  simp only [dobrevProtocol, ofGeneric, genRule]
  by_cases hg : opOK (localView c' i) (decorate w.D (coreRule w.n (delta w) (c'.agents.state i)
      (forget (localView c' i)))).operation = true
  · rw [guard_passes _ _ _ hg]
    unfold coreRule
    rw [hdec]
    simp only
    generalize r4auto (forget (localView c' i)) (arrive (forget (localView c' i)) m0) = M
      at hM hpd htr
    have hE := exec_ri w.n (delta w) (forget (localView c' i)) 256 M hM
    have hTP := TokensProtocolTraceSound.exec_tp w.n (delta w) (forget (localView c' i)) 256 M
    rcases hx : exec w.n (delta w) (forget (localView c' i)) 256 M with
      ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
    · rw [hx] at hE hTP
      obtain ⟨ht', hp'⟩ := hTP
      have hpn : m'.pending = none := hp'.trans hpd
      cases a with
      | wait =>
        simp only [decorate]
        exact ⟨m', Encodable.encodek m', fun e => by rw [arrE_none hpn]; exact hE⟩
      | go p =>
        by_cases hp : p < (forget (localView c' i)).degree
        · simp only [hp, ite_true, decorate]
          exact ⟨_, Encodable.encodek _, hE.1⟩
        · simp only [hp, ite_false, decorate]
          refine ⟨m', Encodable.encodek m', fun e => ?_⟩
          rw [arrE_none hpn]
          rw [hdeg] at hp
          rcases hE.2 with h | h | h
          · exact h
          · exfalso
            omega
          · exfalso
            have := backP_lt_deg w b _ m' (by rw [ht']; exact htr)
            omega
    · rw [hx] at hE hTP
      simp only [decorate]
      exact ⟨m', Encodable.encodek m', fun e => by rw [arrE_none (hTP.2.trans hpd)]; exact hE⟩
    · rw [hx] at hE hTP
      simp only [decorate]
      exact ⟨m', Encodable.encodek m', fun e => by rw [arrE_none (hTP.2.trans hpd)]; exact hE⟩
  · have hg' : opOK (localView c' i) (decorate w.D (coreRule w.n (delta w) (c'.agents.state i)
        (forget (localView c' i)))).operation = false := by simpa using hg
    obtain ⟨hs, -, -⟩ := guard_fires_keeps_state _ _ _ hg'
    rw [hs]
    exact ⟨m0, hdec, hsi⟩

/-- Every agent's state decodes to a memory satisfying `SI`. -/
def Inv3 (w : GraphInst) (c : Configuration w (delta w + 1)) : Prop :=
  ∀ j, ∃ m, Encodable.decode (α := Mem) (c.agents.state j) = some m ∧ SI m

open MobilityMatters.Papers.BlackHoleModel hiding Protocol in
/-- **One step keeps `Inv3`.** From a reachable configuration, a delay or a death changes no
state; a node step or an arrival on a safe link changes only the state of the agent that replies,
which keeps `SI` by `rule_si3`. -/
theorem inv3_step (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    {c d : Configuration w (delta w + 1)} {i : Fin (delta w + 1)} {death : Bool}
    (hr : Reachable b (dobrevProtocol w) c) (hs : Step b (dobrevProtocol w) c d i death)
    (hc : Inv3 w c) : Inv3 w d := by
  cases hs with
  | delay => exact hc
  | node _ r en _ _ =>
    intro j
    rw [compute_state]
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      obtain ⟨m, hm, hsi⟩ := hc j
      exact rule_si3 w b hb ⟨c, hr, Or.inl ⟨rfl, en⟩⟩ hm hsi
    · rw [Function.update_of_ne hj]
      exact hc j
  | arrival _ p tail transit fifo safe r _ _ =>
    intro j
    rw [compute_state]
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      obtain ⟨m, hm, hsi⟩ := hc j
      have hm' : Encodable.decode (α := Mem) ((delivered c b j p).agents.state j) = some m := by
        rw [delivered_state]
        exact hm
      exact rule_si3 w b hb ⟨c, hr, Or.inr ⟨p, tail, transit, fifo, safe, rfl⟩⟩ hm' hsi
    · rw [Function.update_of_ne hj, delivered_state]
      exact hc j
  | death _ p tail transit _ black =>
    have e1 : (destroy c b i p).agents.state = c.agents.state := by
      simp [destroy, delivered, arriveStep, net, black]
    intro j
    rw [e1]
    exact hc j

/-- **`Inv3` on every reachable configuration** (`b ≠ H`). Initially every agent stores `mem0`
(stack `[ini0]`, an Initialize stack, empty trace, no pending move); then `inv3_step`. -/
theorem inv3_reachable (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    {c : Configuration w (delta w + 1)} (h : Reachable b (dobrevProtocol w) c) : Inv3 w c := by
  induction h with
  | initial =>
    intro j
    simp only [initial, dobrevProtocol, ofGeneric]
    refine ⟨mem0, Encodable.encodek mem0, fun e => ?_⟩
    rw [arrE_none rfl]
    exact ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), Or.inl rfl, trivial, rfl⟩
  | next hr hs ih => exact inv3_step w b hb hr hs ih

/-- `Inv3` on the configuration of a reply context: a reachable configuration, or the delivery
of an agent, which changes no state. -/
theorem inv3_ctx (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    {c' : Configuration w (delta w + 1)} {i : Fin (delta w + 1)} (h : ReplyCtx w b c' i) :
    Inv3 w c' := by
  obtain ⟨c, hc, ⟨rfl, -⟩ | ⟨q, tail, -, -, -, rfl⟩⟩ := h
  · exact inv3_reachable w b hb hc
  · intro j
    rw [delivered_state]
    exact inv3_reachable w b hb hc j

/-- **Grab-Token line 4 (p. 36).** When `grab3` runs in a reply, the agent knows `sr1`, or not `sr1`
but `sr2`; and the other storeroom (port `1 - primP`) leads to a node other than Bh. -/
theorem dobrev_grab3_other_safe (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    {c' : Configuration w (delta w + 1)} {i : Fin (delta w + 1)} {m1 : Mem}
    (h : RunsInReply w b c' i m1 .grab3) :
    (m1.sr1 = true ∧ ∃ hq : 1 < w.D, w.G.nbr w.h ⟨1, hq⟩ ≠ b) ∨
      (m1.sr1 = false ∧ m1.sr2 = true ∧ ∃ hq : 0 < w.D, w.G.nbr w.h ⟨0, hq⟩ ≠ b) := by
  obtain ⟨hctx, m0, hdec, hruns⟩ := h
  obtain ⟨-, -, htb⟩ := ctx_facts w b hb hctx
  obtain ⟨hxb, -⟩ := TokensProtocolStoreCs2.ctx_here w b hb hctx
  obtain ⟨m, hm, hsi⟩ := inv3_ctx w b hb hctx i
  have hmm : m = m0 := Option.some.inj (hm.symm.trans hdec)
  subst hmm
  obtain ⟨e, harr⟩ := ctx_arrE w b hb hctx hm
  have hM : RI (r4auto (forget (localView c' i)) (arrive (forget (localView c' i)) m)) := by
    rw [harr]
    exact r4auto_ri _ _ (hsi e)
  obtain ⟨hk, e1, he1⟩ := runs_grab3 hruns hM
  have htr := htb m hm
  rw [← (TokensProtocolTraceSound.r4auto_tp (forget (localView c' i))
    (arrive (forget (localView c' i)) m)).1, ← runs_trace_eq hruns, he1] at htr
  obtain ⟨y, o, ho1, -, hnb, -, -, hy⟩ := htr
  have hy' : y = w.h := hy
  subst hy'
  have hne : w.G.nbr w.h o ≠ b := by
    rw [hnb]
    exact hxb
  cases h1 : m1.sr1
  · have h2 : m1.sr2 = true := by
      rcases hk with h | h
      · rw [h1] at h
        cases h
      · exact h
    have ho0 : o.val = 0 := by
      rw [ho1]
      simp [primP, h1]
    have hq : 0 < w.D := by
      have := o.isLt
      omega
    have hoe : (⟨0, hq⟩ : Fin w.D) = o := Fin.ext ho0.symm
    exact Or.inr ⟨rfl, h2, hq, by rw [hoe]; exact hne⟩
  · have ho0 : o.val = 1 := by
      rw [ho1]
      simp [primP, h1]
    have hq : 1 < w.D := by
      have := o.isLt
      omega
    have hoe : (⟨1, hq⟩ : Fin w.D) = o := Fin.ext ho0.symm
    exact Or.inl ⟨rfl, hq, by rw [hoe]; exact hne⟩

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolStoreGrab3
