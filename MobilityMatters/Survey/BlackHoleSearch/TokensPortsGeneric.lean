module

public import MobilityMatters.Survey.BlackHoleSearch.TokensPortsInv
public import MobilityMatters.Survey.BlackHoleSearch.TokensPortsScan

@[expose] public section

/-!
# Positional invariant of the Dobrev frames: Wake-Up, Grab-Token, Suspend and R4 (hub #3182 split)

Each frame keeps `TokensPortsInv.AgentInv` and requests moves only through ports below the
degree (`TokensPortsInv.FrameOK`). Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013),
Alg. 5 Grab-Token (p. 36), Alg. 6 Suspend (p. 37), Alg. 7 Wake-Up (p. 37), R4 (p. 35); protocol `TokensProtocolImplementation.step1` (hub #16 as repaired by #3112).

| source | Lean name | status |
|---|---|---|
| Alg. 5 Grab-Token (p. 36), Alg. 6 Suspend (p. 37), Alg. 7 Wake-Up (p. 37), R4 (p. 35) | `frameOK_wk0` | PROVED |
| Alg. 5 Grab-Token (p. 36), Alg. 6 Suspend (p. 37), Alg. 7 Wake-Up (p. 37), R4 (p. 35) | `frameOK_wk1` | PROVED |
| Alg. 5 Grab-Token (p. 36), Alg. 6 Suspend (p. 37), Alg. 7 Wake-Up (p. 37), R4 (p. 35) | `frameOK_grab0` | PROVED |
| Alg. 5 Grab-Token (p. 36), Alg. 6 Suspend (p. 37), Alg. 7 Wake-Up (p. 37), R4 (p. 35) | `frameOK_grab1` | PROVED |
| Alg. 5 Grab-Token (p. 36), Alg. 6 Suspend (p. 37), Alg. 7 Wake-Up (p. 37), R4 (p. 35) | `frameOK_grab2` | PROVED |
| Alg. 5 Grab-Token (p. 36), Alg. 6 Suspend (p. 37), Alg. 7 Wake-Up (p. 37), R4 (p. 35) | `frameOK_grab3` | PROVED |
| Alg. 5 Grab-Token (p. 36), Alg. 6 Suspend (p. 37), Alg. 7 Wake-Up (p. 37), R4 (p. 35) | `frameOK_sus0` | PROVED |
| Alg. 5 Grab-Token (p. 36), Alg. 6 Suspend (p. 37), Alg. 7 Wake-Up (p. 37), R4 (p. 35) | `frameOK_sus1` | PROVED |
| Alg. 5 Grab-Token (p. 36), Alg. 6 Suspend (p. 37), Alg. 7 Wake-Up (p. 37), R4 (p. 35) | `frameOK_sus2` | PROVED |
| Alg. 5 Grab-Token (p. 36), Alg. 6 Suspend (p. 37), Alg. 7 Wake-Up (p. 37), R4 (p. 35) | `frameOK_sus3` | PROVED |
| Alg. 5 Grab-Token (p. 36), Alg. 6 Suspend (p. 37), Alg. 7 Wake-Up (p. 37), R4 (p. 35) | `frameOK_sus4` | PROVED |
| Alg. 5 Grab-Token (p. 36), Alg. 6 Suspend (p. 37), Alg. 7 Wake-Up (p. 37), R4 (p. 35) | `frameOK_sus5` | PROVED |
| Alg. 5 Grab-Token (p. 36), Alg. 6 Suspend (p. 37), Alg. 7 Wake-Up (p. 37), R4 (p. 35) | `frameOK_r4go` | PROVED |
| Alg. 5 Grab-Token (p. 36), Alg. 6 Suspend (p. 37), Alg. 7 Wake-Up (p. 37), R4 (p. 35) | `frameOK_r4take` | PROVED |
| Alg. 5 Grab-Token (p. 36), Alg. 6 Suspend (p. 37), Alg. 7 Wake-Up (p. 37), R4 (p. 35) | `frameOK_r4grab` | PROVED |
| Alg. 5 Grab-Token (p. 36), Alg. 6 Suspend (p. 37), Alg. 7 Wake-Up (p. 37), R4 (p. 35) | `frameOK_r4wake` | PROVED |
| Alg. 5 Grab-Token (p. 36), Alg. 6 Suspend (p. 37), Alg. 7 Wake-Up (p. 37), R4 (p. 35) | `frameOK_r4fin` | PROVED |

Helpers (PROVED): `GenFr`/`ok_gen`/`ok_gen_inv` (frames read with an unknown context),
`ok_home`, `ok_route_small` (routes over ports `#1`, `#2`), `primP_lt`, `one_sub_primP_lt`,
`backP_lt` (the trace head port is below the degree, by `TraceBack`), `abort_stale`,
`post_go_tr` (a move with a known arrival trace, for Suspend), `mapF_reset` (R4 item 4 keeps
`MapF`: node 0 keeps the degree of H). Uses `TokensPortsScan.ok_tr`, `abort_push`, `post_go`.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensPortsGeneric
open MobilityMatters.Assemble.BlackHole
open TokensProtocolImplementation TokensPortsInv

/-- The frames whose stack condition is that of their tail in an unknown context: Wake-Up
(`wk0`, `wk1`), Grab-Token (`grab0`–`grab3`), Suspend `sus3`–`sus5` and the R4 frames other than
`r4fin`. For these `OK` falls to its last clause, `OK w f m (anyC w) T`, whatever the context. -/
def GenFr : Fr → Prop
  | .wk0 | .wk1 | .grab0 | .grab1 | .grab2 | .grab3 | .sus3 | .sus4 | .sus5
  | .r4go _ | .r4take | .r4grab _ | .r4wake _ => True
  | _ => False

/-- Pushing a `GenFr` frame `F` on a tail `T` that satisfies the stack condition in the unknown
context `anyC w` gives a stack satisfying `OK` in every context `c` (the condition of `F :: T` is
by definition that of `T` in `anyC w`). Used to establish `OK` after every push of a generic
frame. -/
theorem ok_gen (w : GraphInst) (f : ℕ → Fin w.n) (m : Mem) (F : Fr) (hF : GenFr F)
    (T : List Fr) (h : OK w f m (anyC w) T) (c : PCtx w) : OK w f m c (F :: T) := by
  cases F <;> simp only [GenFr] at hF <;> exact h

/-- Converse of `ok_gen`: if `F :: T` satisfies `OK` in some context `c` and `F` is a `GenFr`
frame, then the tail `T` satisfies `OK` in the unknown context. Used at the start of each generic
frame lemma to recover the tail's condition. -/
theorem ok_gen_inv (w : GraphInst) (f : ℕ → Fin w.n) (m : Mem) (F : Fr) (hF : GenFr F)
    (T : List Fr) (c : PCtx w) (h : OK w f m c (F :: T)) : OK w f m (anyC w) T := by
  cases F <;> simp only [GenFr] at hF <;> exact h

/-- A stack condition that holds in the unknown context holds in every context (`ok_mono` with
all three fields of `anyC w` equal to `none`). -/
theorem ok_any (w : GraphInst) (f : ℕ → Fin w.n) (m : Mem) (T : List Fr)
    (h : OK w f m (anyC w) T) (c : PCtx w) : OK w f m c T :=
  ok_mono w f m (anyC w) c (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) T h

/-- The `home` frame: if the tail holds in the context `homeC w` (at H with an empty trace),
then `.home :: T` holds in every context, by the `home` clause of `OK`. -/
theorem ok_home (w : GraphInst) (f : ℕ → Fin w.n) (m : Mem) (T : List Fr)
    (h : OK w f m (homeC w) T) (c : PCtx w) : OK w f m c (.home :: T) := h

/-- A `route ps` frame whose ports are all `#1` or `#2` (numbers `< 2`), above a tail that holds
in the unknown context, holds in every context: with an unknown position this is the `none`
clause of `OK`, with a known position `x` the walk exists by `walkTo_small` (every node has
degree `≥ 2`, `degree_two_le`). Used for `route [primP m]` (Wake-Up) and `route [1]` (R4). -/
theorem ok_route_small (w : GraphInst) (f : ℕ → Fin w.n) (m : Mem) (ps : List ℕ)
    (hps : ∀ q ∈ ps, q < 2) (T : List Fr) (h : OK w f m (anyC w) T) (c : PCtx w) :
    OK w f m c (.route ps :: T) := by
  obtain ⟨pos, ent, tr⟩ := c
  cases ps with
  | nil =>
    show OK w f m ⟨pos, ent, tr⟩ T
    exact ok_any w f m T h _
  | cons q qs =>
    cases pos with
    | none => exact ⟨hps, h⟩
    | some x =>
      obtain ⟨y, e, hw⟩ := walkTo_small w (q :: qs) hps x none
      exact ⟨y, e, hw, ok_any w f m T h _⟩

/-- The port of H to the primary storeroom, `primP m`, is `0` or `1` (`#1` or `#2`). -/
theorem primP_lt2 (m : Mem) : primP m < 2 := by
  unfold primP; split <;> omega

/-- `primP m` is below the degree of every node `x`, since every degree is at least 2
(`degree_two_le`, p. 30 model). -/
theorem primP_lt (w : GraphInst) (x : Fin w.n) (m : Mem) : primP m < w.G.degree x := by
  have := degree_two_le w x
  have := primP_lt2 m
  omega

/-- The port of H to the other storeroom, `1 - primP m`, is below the degree of every node `x`
(Alg. 5 Grab-Token, the move to the other storeroom). -/
theorem one_sub_primP_lt (w : GraphInst) (x : Fin w.n) (m : Mem) :
    1 - primP m < w.G.degree x := by
  have := degree_two_le w x
  omega

/-- The back port `backP m` (the entry port recorded at the head of the trace, or `0` for an
empty trace) is below the degree of the current node `x` whenever the trace reads back from `x`
(`TraceBack w b x m.trace`): for a nonempty trace it is the reverse of a real port
(`revN_lt`), for the empty trace `0 < 2 ≤ degree`. -/
theorem backP_lt (w : GraphInst) (b x : Fin w.n) (m : Mem)
    (htr : TokensProtocolTraceSound.TraceBack w b x m.trace) : backP m < w.G.degree x := by
  rcases htm : m.trace with _ | ⟨s, t⟩
  · simp only [backP, htm]
    have := degree_two_le w x
    omega
  · simp only [backP, htm]
    rw [htm] at htr
    obtain ⟨y, o, -, ho, hnb, hrv, -, -⟩ := htr
    have := revN_lt w y o.val ho
    rwa [nbrN_val, revN_val, hnb, hrv] at this

/-- `AbortOK` holds for any memory whose stack consists of `StaleFr` frames only (the third
disjunct of `AbortOK`). Used after the R4 trigger of `grab3` and after `r4fin`. -/
theorem abort_stale (M : Mem) (h : ∀ G ∈ M.stk, StaleFr G) : AbortOK M :=
  fun _ => Or.inr (Or.inr h)

/-- A move through a port below the degree whose arrival trace is known. -/
theorem post_go_tr (w : GraphInst) (b x : Fin w.n) (ent : Option ℕ)
    (o : Option (Bool × Option ℕ)) (wf : List (Option ℕ)) (q : ℕ) (m' : Mem)
    (hq : q < w.G.degree x) (hxb : x ≠ b)
    (htr : TokensProtocolTraceSound.TraceBack w b x m'.trace) (hab : AbortOK m')
    (f : ℕ → Fin w.n) (hf : MapF w f m'.map) (tr' : List (ℕ × ℕ))
    (htr' : (arriveE (some (revN w x q)) { m' with pending := some q }).trace = tr')
    (hok : OK w f m' ⟨some (nbrN w x q), some (some (revN w x q)), some tr'⟩ m'.stk) :
    StepPost w b x ent (.act o (.go q) wf m') := by
  refine ⟨hq, fun hnb => ⟨hnb, rfl, TokensPortsScan.tb_arrive w b x q m' hq hxb htr, ?_, hab,
    f, hf, ?_⟩⟩
  · intro e he
    cases he
    exact revN_lt w x q hq
  · rw [htr']
    exact TokensPortsScan.ok_tr w f hok rfl rfl rfl rfl

/-- R4 item 4 (p. 35): the reset map keeps only H, with its degree. -/
theorem mapF_reset (w : GraphInst) (f : ℕ → Fin w.n) (mp : List NodeRec) (hf : MapF w f mp) :
    MapF w f (resetMap mp) := by
  obtain ⟨h0, hdeg, -⟩ := hf
  refine ⟨h0, fun hne => ?_, fun y hy hy' => ?_⟩
  · cases mp with
    | nil => exact absurd rfl hne
    | cons nd rest =>
      have := hdeg (List.cons_ne_nil _ _)
      simpa [resetMap, nodeAt] using this
  · exfalso
    cases mp with
    | nil => simp [resetMap] at hy'
    | cons nd rest =>
      simp only [resetMap, List.length_cons, List.length_nil] at hy'
      omega

/-- Alg. 7 Wake-Up (p. 37), frame `wk0`: with no centre token the frame pops; otherwise the agent
moves through `primP m` (below the degree, `primP_lt`) and pushes `wk1`. -/
theorem frameOK_wk0 (w : GraphInst) : FrameOK w .wk0 := by
  intro b N Δ z ent m T v hb hdeg hent ⟨hzb, hpe, htr, hen, hab, f, hf, hok⟩
  have hT := ok_gen_inv w f _ .wk0 trivial T _ hok
  simp only [step1]
  split_ifs
  · exact ⟨hzb, hpe, htr, hen, TokensPortsScan.abort_push m .wk0 [] T (by simp)
      (fun _ h => by cases h) (fun _ h => by cases h) _ rfl rfl hab, f, hf,
      ok_any w f _ T (TokensPortsScan.ok_tr w f hT (by rfl) (by rfl) (by rfl) (by rfl)) _⟩
  · refine TokensPortsScan.post_go w b z ent _ _ _ _ (primP_lt w z _) hzb htr
      (TokensPortsScan.abort_push m .wk0 [.wk1] T (by simp [StaleFr])
        (fun _ h => by cases h) (fun _ h => by cases h) _ rfl rfl hab) f hf ?_
    exact ok_gen w f _ .wk1 trivial T (TokensPortsScan.ok_tr w f hT (by rfl) (by rfl) (by rfl) (by rfl)) _

/-- Alg. 7 Wake-Up (p. 37), frame `wk1`: with a centre token the frame pops; otherwise the agent
puts a centre token, moves back along its trace through `backP m` (below the degree,
`backP_lt`) and pushes `route [primP m]`, `home`, `grab0` (`ok_route_small`, `ok_home`,
`ok_gen`). -/
theorem frameOK_wk1 (w : GraphInst) : FrameOK w .wk1 := by
  intro b N Δ z ent m T v hb hdeg hent ⟨hzb, hpe, htr, hen, hab, f, hf, hok⟩
  have hT := ok_gen_inv w f _ .wk1 trivial T _ hok
  simp only [step1]
  split_ifs
  · exact ⟨hzb, hpe, htr, hen, TokensPortsScan.abort_push m .wk1 [] T (by simp)
      (fun _ h => by cases h) (fun _ h => by cases h) _ rfl rfl hab, f, hf,
      ok_any w f _ T (TokensPortsScan.ok_tr w f hT (by rfl) (by rfl) (by rfl) (by rfl)) _⟩
  · refine TokensPortsScan.post_go w b z ent _ _ _ _ (backP_lt w b z _ htr) hzb htr
      (TokensPortsScan.abort_push m .wk1 [.route [primP { m with stk := T }], .home, .grab0] T
        (by simp [StaleFr]) (fun _ h => by cases h) (fun _ h => by cases h) _ rfl rfl hab)
      f hf ?_
    exact ok_route_small w f _ _
      (fun q hq => by rw [List.mem_singleton.mp hq]; exact primP_lt2 _) _
      (ok_home w f _ _ (ok_gen w f _ .grab0 trivial T
        (TokensPortsScan.ok_tr w f hT (by rfl) (by rfl) (by rfl) (by rfl)) _) _) _

/-- Alg. 5 Grab-Token (p. 36), frame `grab0`: an agent carrying a token pops; with a centre token
it takes it and pops; otherwise it moves through `primP m` (`primP_lt`) and pushes `grab1`. -/
theorem frameOK_grab0 (w : GraphInst) : FrameOK w .grab0 := by
  intro b N Δ z ent m T v hb hdeg hent ⟨hzb, hpe, htr, hen, hab, f, hf, hok⟩
  have hT := ok_gen_inv w f _ .grab0 trivial T _ hok
  have hstay : AgentInv w b z ent { m with stk := T } :=
    ⟨hzb, hpe, htr, hen, TokensPortsScan.abort_push m .grab0 [] T (by simp)
      (fun _ h => by cases h) (fun _ h => by cases h) _ rfl rfl hab, f, hf,
      ok_any w f _ T (TokensPortsScan.ok_tr w f hT (by rfl) (by rfl) (by rfl) (by rfl)) _⟩
  simp only [step1]
  split_ifs
  · exact hstay
  · exact hstay
  · refine TokensPortsScan.post_go w b z ent _ _ _ _ (primP_lt w z _) hzb htr
      (TokensPortsScan.abort_push m .grab0 [.grab1] T (by simp [StaleFr])
        (fun _ h => by cases h) (fun _ h => by cases h) _ rfl rfl hab) f hf ?_
    exact ok_gen w f _ .grab1 trivial T (TokensPortsScan.ok_tr w f hT (by rfl) (by rfl) (by rfl) (by rfl)) _

/-- Alg. 5 Grab-Token (p. 36), frame `grab1`: with a centre token the agent takes it and pops;
otherwise it moves back through `backP m` (`backP_lt`) and pushes `grab2`. -/
theorem frameOK_grab1 (w : GraphInst) : FrameOK w .grab1 := by
  intro b N Δ z ent m T v hb hdeg hent ⟨hzb, hpe, htr, hen, hab, f, hf, hok⟩
  have hT := ok_gen_inv w f _ .grab1 trivial T _ hok
  have hstay : AgentInv w b z ent { m with stk := T } :=
    ⟨hzb, hpe, htr, hen, TokensPortsScan.abort_push m .grab1 [] T (by simp)
      (fun _ h => by cases h) (fun _ h => by cases h) _ rfl rfl hab, f, hf,
      ok_any w f _ T (TokensPortsScan.ok_tr w f hT (by rfl) (by rfl) (by rfl) (by rfl)) _⟩
  simp only [step1]
  split_ifs
  · exact hstay
  · refine TokensPortsScan.post_go w b z ent _ _ _ _ (backP_lt w b z _ htr) hzb htr
      (TokensPortsScan.abort_push m .grab1 [.grab2] T (by simp [StaleFr])
        (fun _ h => by cases h) (fun _ h => by cases h) _ rfl rfl hab) f hf ?_
    exact ok_gen w f _ .grab2 trivial T (TokensPortsScan.ok_tr w f hT (by rfl) (by rfl) (by rfl) (by rfl)) _

/-- Alg. 5 Grab-Token (p. 36), frame `grab2`: with a centre token the agent takes it and pops;
otherwise it moves through the other storeroom port `1 - primP m` (`one_sub_primP_lt`) and
pushes `grab3`. -/
theorem frameOK_grab2 (w : GraphInst) : FrameOK w .grab2 := by
  intro b N Δ z ent m T v hb hdeg hent ⟨hzb, hpe, htr, hen, hab, f, hf, hok⟩
  have hT := ok_gen_inv w f _ .grab2 trivial T _ hok
  have hstay : AgentInv w b z ent { m with stk := T } :=
    ⟨hzb, hpe, htr, hen, TokensPortsScan.abort_push m .grab2 [] T (by simp)
      (fun _ h => by cases h) (fun _ h => by cases h) _ rfl rfl hab, f, hf,
      ok_any w f _ T (TokensPortsScan.ok_tr w f hT (by rfl) (by rfl) (by rfl) (by rfl)) _⟩
  simp only [step1]
  split_ifs
  · exact hstay
  · refine TokensPortsScan.post_go w b z ent _ _ _ _ (one_sub_primP_lt w z _) hzb htr
      (TokensPortsScan.abort_push m .grab2 [.grab3] T (by simp [StaleFr])
        (fun _ h => by cases h) (fun _ h => by cases h) _ rfl rfl hab) f hf ?_
    exact ok_gen w f _ .grab3 trivial T (TokensPortsScan.ok_tr w f hT (by rfl) (by rfl) (by rfl) (by rfl)) _

/-- Alg. 5 Grab-Token (p. 36) with the R4 trigger (p. 35), frame `grab3`: with a centre token the
agent takes it, and either pops (the other storeroom is known safe, or `r4fin` is already on the
stack) or replaces the whole stack by `[r4wake (hasWake …), r4fin]` (stale frames,
`abort_stale`); otherwise it moves back through `backP m` (`backP_lt`) and pushes `grab0`. -/
theorem frameOK_grab3 (w : GraphInst) : FrameOK w .grab3 := by
  intro b N Δ z ent m T v hb hdeg hent ⟨hzb, hpe, htr, hen, hab, f, hf, hok⟩
  have hT := ok_gen_inv w f _ .grab3 trivial T _ hok
  have hstay : AgentInv w b z ent { m with stk := T } :=
    ⟨hzb, hpe, htr, hen, TokensPortsScan.abort_push m .grab3 [] T (by simp)
      (fun _ h => by cases h) (fun _ h => by cases h) _ rfl rfl hab, f, hf,
      ok_any w f _ T (TokensPortsScan.ok_tr w f hT (by rfl) (by rfl) (by rfl) (by rfl)) _⟩
  have hreset : ∀ wake : Bool,
      AgentInv w b z ent { { m with stk := T } with stk := [.r4wake wake, .r4fin] } :=
    fun wake => ⟨hzb, hpe, htr, hen, abort_stale _ (by simp [StaleFr]), f, hf,
      ok_gen w f _ (.r4wake wake) trivial _ (by show ([] : List Fr) = []; rfl) _⟩
  have hgo : StepPost w b z ent (.act none (.go (backP { m with stk := T })) []
      (push { m with stk := T } [.grab0])) := by
    refine TokensPortsScan.post_go w b z ent _ _ _ _ (backP_lt w b z _ htr) hzb htr
      (TokensPortsScan.abort_push m .grab3 [.grab0] T (by simp [StaleFr])
        (fun _ h => by cases h) (fun _ h => by cases h) _ rfl rfl hab) f hf ?_
    exact ok_gen w f _ .grab0 trivial T
      (TokensPortsScan.ok_tr w f hT (by rfl) (by rfl) (by rfl) (by rfl)) _
  simp only [step1]
  split_ifs <;> first | exact hstay | exact hreset _ | exact hgo

/-- Alg. 6 Suspend (p. 37), frame `sus0`, which the stack condition places at H with an empty
trace: with a centre token or a token on a known-safe port of H the agent waits and keeps
`sus0`; otherwise it puts a centre token, moves through `primP m` (`primP_lt`) and pushes
`sus1`, arriving with the one-record trace `[(primP m, revN w z (primP m))]` that `sus1` needs
(`post_go_tr`). -/
theorem frameOK_sus0 (w : GraphInst) : FrameOK w .sus0 := by
  intro b N Δ z ent m T v hb hdeg hent ⟨hzb, hpe, htr, hen, hab, f, hf, hok⟩
  obtain ⟨hpos, htrc, hT⟩ : some z = some w.h ∧ some m.trace = some [] ∧
      OK w f { m with stk := .sus0 :: T } (anyC w) T := hok
  have htm : m.trace = [] := Option.some.inj htrc
  have hstay : AgentInv w b z ent (push { m with stk := T } [.sus0]) :=
    ⟨hzb, hpe, htr, hen, TokensPortsScan.abort_push m .sus0 [.sus0] T (by simp [StaleFr])
      (fun _ h => by cases h) (fun _ h => by cases h) _ rfl rfl hab, f, hf,
      (⟨hpos, htrc, TokensPortsScan.ok_tr w f hT rfl rfl rfl rfl⟩ :
        OK w f (push { m with stk := T } [.sus0]) ⟨some z, some ent, some m.trace⟩ (.sus0 :: T))⟩
  simp only [step1]
  split_ifs
  · exact hstay
  · split
    · exact hstay
    · refine post_go_tr w b z ent _ _ _ _ (primP_lt w z _) hzb htr
        (TokensPortsScan.abort_push m .sus0 [.sus1] T (by simp [StaleFr])
          (fun _ h => by cases h) (fun _ h => by cases h) _ rfl rfl hab) f hf
        [(primP m, revN w z (primP m))] (by simp [arriveE, arrive, push, htm, primP]) ?_
      exact (⟨⟨revN w z (primP m), rfl⟩, TokensPortsScan.ok_tr w f hT rfl rfl rfl rfl⟩ :
        (∃ e, some [(primP m, revN w z (primP m))] =
          some [(primP (push { m with stk := T } [.sus1]), e)]) ∧
          OK w f (push { m with stk := T } [.sus1]) (anyC w) T)

/-- Alg. 6 Suspend (p. 37), frame `sus1`, whose trace is one record `(primP m, e)`: the agent
records whether a centre token is present in `flag`, moves back through `e = backP m` (below
the degree by the trace) and arrives at H with an empty trace, as `sus2` requires
(`post_go_tr`, with `nbrN w z e = w.h` from `nbrN_revN`). -/
theorem frameOK_sus1 (w : GraphInst) : FrameOK w .sus1 := by
  intro b N Δ z ent m T v hb hdeg hent ⟨hzb, hpe, htr, hen, hab, f, hf, hok⟩
  obtain ⟨⟨e, hte⟩, hT⟩ : (∃ e, some m.trace = some [(primP m, e)]) ∧
      OK w f { m with stk := .sus1 :: T } (anyC w) T := hok
  have htm : m.trace = [(primP m, e)] := Option.some.inj hte
  have htr0 : TokensProtocolTraceSound.TraceBack w b z m.trace := htr
  rw [htm] at htr0
  obtain ⟨y, o, -, ho, hnb, hrv, -, hy⟩ := htr0
  have hrv' : (w.G.rev y o).val = e := hrv
  have hyH : y = w.h := hy
  have he : e < w.G.degree z := by
    have := revN_lt w y o.val ho
    rwa [nbrN_val, revN_val, hnb, hrv'] at this
  have hH : nbrN w z e = w.h := by
    have key := nbrN_revN w y o.val ho
    rw [nbrN_val, revN_val, hnb, hrv'] at key
    rw [key, hyH]
  have hbp : backP { m with stk := T } = e := by simp [backP, htm]
  simp only [step1, hbp]
  refine post_go_tr w b z ent _ _ e _ he hzb htr
    (TokensPortsScan.abort_push m .sus1 [.sus2] T (by simp [StaleFr])
      (fun _ h => by cases h) (fun _ h => by cases h) _ rfl rfl hab) f hf
    [] (by simp [arriveE, arrive, push, htm]) ?_
  rw [hH]
  exact (⟨rfl, rfl, TokensPortsScan.ok_tr w f hT rfl rfl rfl rfl⟩ :
    some w.h = some w.h ∧ some ([] : List (ℕ × ℕ)) = some [] ∧
      OK w f (push { { m with stk := T } with flag := decide (0 < tok v none) } [.sus2])
        (anyC w) T)

/-- Alg. 6 Suspend (p. 37), frame `sus2`, at H with an empty trace: with no centre token it pushes
`grab0`; with `flag` false it pushes `scan 0 false true`, `sus3` (the scan from H, whose `OK`
clause needs the position H); otherwise it takes a token, moves through `primP m` (`primP_lt`)
and pushes `sus5`. -/
theorem frameOK_sus2 (w : GraphInst) : FrameOK w .sus2 := by
  intro b N Δ z ent m T v hb hdeg hent ⟨hzb, hpe, htr, hen, hab, f, hf, hok⟩
  obtain ⟨hpos, htrc, hT⟩ : some z = some w.h ∧ some m.trace = some [] ∧
      OK w f { m with stk := .sus2 :: T } (anyC w) T := hok
  simp only [step1]
  split_ifs
  · exact ⟨hzb, hpe, htr, hen, TokensPortsScan.abort_push m .sus2 [.grab0] T
      (by simp [StaleFr]) (fun _ h => by cases h) (fun _ h => by cases h) _ rfl rfl hab, f, hf,
      ok_gen w f _ .grab0 trivial T (TokensPortsScan.ok_tr w f hT (by rfl) (by rfl) (by rfl) (by rfl)) _⟩
  · refine ⟨hzb, hpe, htr, hen, TokensPortsScan.abort_push m .sus2 [.scan 0 false true, .sus3] T
      (by simp [StaleFr]) (fun _ h => by cases h) (fun _ h => by cases h) _ rfl rfl hab, f, hf,
      ?_⟩
    refine ⟨fun h => absurd h (by simp), ?_, hpos⟩
    exact ok_gen w f _ .sus3 trivial T
      (TokensPortsScan.ok_tr w f hT (by rfl) (by rfl) (by rfl) (by rfl)) _
  · refine TokensPortsScan.post_go w b z ent _ _ _ _ (primP_lt w z _) hzb htr
      (TokensPortsScan.abort_push m .sus2 [.sus5] T (by simp [StaleFr])
        (fun _ h => by cases h) (fun _ h => by cases h) _ rfl rfl hab) f hf ?_
    exact ok_gen w f _ .sus5 trivial T (TokensPortsScan.ok_tr w f hT (by rfl) (by rfl) (by rfl) (by rfl)) _

/-- Alg. 6 Suspend (p. 37), frame `sus3`: a control step that pushes `grab0` if `flag` is set and
`sus4` otherwise. -/
theorem frameOK_sus3 (w : GraphInst) : FrameOK w .sus3 := by
  intro b N Δ z ent m T v hb hdeg hent ⟨hzb, hpe, htr, hen, hab, f, hf, hok⟩
  have hT := ok_gen_inv w f _ .sus3 trivial T _ hok
  simp only [step1]
  split_ifs
  · exact ⟨hzb, hpe, htr, hen, TokensPortsScan.abort_push m .sus3 [.grab0] T
      (by simp [StaleFr]) (fun _ h => by cases h) (fun _ h => by cases h) _ rfl rfl hab, f, hf,
      ok_gen w f _ .grab0 trivial T (TokensPortsScan.ok_tr w f hT (by rfl) (by rfl) (by rfl) (by rfl)) _⟩
  · exact ⟨hzb, hpe, htr, hen, TokensPortsScan.abort_push m .sus3 [.sus4] T
      (by simp [StaleFr]) (fun _ h => by cases h) (fun _ h => by cases h) _ rfl rfl hab, f, hf,
      ok_gen w f _ .sus4 trivial T (TokensPortsScan.ok_tr w f hT (by rfl) (by rfl) (by rfl) (by rfl)) _⟩

/-- Alg. 6 Suspend (p. 37), frame `sus4`: with no centre token it pushes `grab0`; otherwise the
agent waits (on the centre, and on port `#1` in the case of `dang1`) and keeps `sus4`. -/
theorem frameOK_sus4 (w : GraphInst) : FrameOK w .sus4 := by
  intro b N Δ z ent m T v hb hdeg hent ⟨hzb, hpe, htr, hen, hab, f, hf, hok⟩
  have hT := ok_gen_inv w f _ .sus4 trivial T _ hok
  have hA : AgentInv w b z ent (push { m with stk := T } [.grab0]) :=
    ⟨hzb, hpe, htr, hen, TokensPortsScan.abort_push m .sus4 [.grab0] T
      (by simp [StaleFr]) (fun _ h => by cases h) (fun _ h => by cases h) _ rfl rfl hab, f, hf,
      ok_gen w f _ .grab0 trivial T
        (TokensPortsScan.ok_tr w f hT (by rfl) (by rfl) (by rfl) (by rfl)) _⟩
  have hB : AgentInv w b z ent (push { m with stk := T } [.sus4]) :=
    ⟨hzb, hpe, htr, hen, TokensPortsScan.abort_push m .sus4 [.sus4] T
      (by simp [StaleFr]) (fun _ h => by cases h) (fun _ h => by cases h) _ rfl rfl hab, f, hf,
      ok_gen w f _ .sus4 trivial T
        (TokensPortsScan.ok_tr w f hT (by rfl) (by rfl) (by rfl) (by rfl)) _⟩
  simp only [step1]
  split_ifs <;> first | exact hA | exact hB

/-- Alg. 6 Suspend (p. 37), frame `sus5`: with a centre token the agent waits and keeps `sus5`;
otherwise the frame pops. -/
theorem frameOK_sus5 (w : GraphInst) : FrameOK w .sus5 := by
  intro b N Δ z ent m T v hb hdeg hent ⟨hzb, hpe, htr, hen, hab, f, hf, hok⟩
  have hT := ok_gen_inv w f _ .sus5 trivial T _ hok
  simp only [step1]
  split_ifs
  · exact ⟨hzb, hpe, htr, hen, TokensPortsScan.abort_push m .sus5 [.sus5] T
      (by simp [StaleFr]) (fun _ h => by cases h) (fun _ h => by cases h) _ rfl rfl hab, f, hf,
      ok_gen w f _ .sus5 trivial T (TokensPortsScan.ok_tr w f hT (by rfl) (by rfl) (by rfl) (by rfl)) _⟩
  · exact ⟨hzb, hpe, htr, hen, TokensPortsScan.abort_push m .sus5 [] T (by simp)
      (fun _ h => by cases h) (fun _ h => by cases h) _ rfl rfl hab, f, hf,
      ok_any w f _ T (TokensPortsScan.ok_tr w f hT (by rfl) (by rfl) (by rfl) (by rfl)) _⟩

/-- R4 (p. 35), frame `r4go wake`: an empty-handed agent with `sr1 = false` pushes `home`,
`route [1]`, `r4take`, `home`, `r4grab wake`; otherwise it pushes `home`, `r4grab wake`. A
control step: `route [1]` is covered by `ok_route_small`, the `home` frames by `ok_home`. -/
theorem frameOK_r4go (w : GraphInst) (wake : Bool) : FrameOK w (.r4go wake) := by
  intro b N Δ z ent m T v hb hdeg hent ⟨hzb, hpe, htr, hen, hab, f, hf, hok⟩
  have hT := ok_gen_inv w f _ (.r4go wake) trivial T _ hok
  have hG := ok_gen w f { m with stk := .r4go wake :: T } (.r4grab wake) trivial T hT (homeC w)
  simp only [step1]
  split_ifs
  · exact ⟨hzb, hpe, htr, hen, TokensPortsScan.abort_push m (.r4go wake)
      [.home, .route [1], .r4take, .home, .r4grab wake] T
      (by simp [StaleFr]) (fun _ h => by cases h) (fun _ h => by cases h) _ rfl rfl hab, f, hf,
      ok_home w f _ _ (ok_route_small w f _ [1] (by simp) _
        (ok_gen w f _ .r4take trivial _
          (ok_home w f _ _ (TokensPortsScan.ok_tr w f hG (by rfl) (by rfl) (by rfl) (by rfl)) _) _) _) _⟩
  · exact ⟨hzb, hpe, htr, hen, TokensPortsScan.abort_push m (.r4go wake)
      [.home, .r4grab wake] T
      (by simp [StaleFr]) (fun _ h => by cases h) (fun _ h => by cases h) _ rfl rfl hab, f, hf,
      ok_home w f _ _ (TokensPortsScan.ok_tr w f hG (by rfl) (by rfl) (by rfl) (by rfl)) _⟩

/-- R4 (p. 35), frame `r4take`: an empty-handed agent seeing a centre token takes it; in every
case the frame pops. -/
theorem frameOK_r4take (w : GraphInst) : FrameOK w .r4take := by
  intro b N Δ z ent m T v hb hdeg hent ⟨hzb, hpe, htr, hen, hab, f, hf, hok⟩
  have hT := ok_gen_inv w f _ .r4take trivial T _ hok
  have hstay : AgentInv w b z ent { m with stk := T } :=
    ⟨hzb, hpe, htr, hen, TokensPortsScan.abort_push m .r4take [] T (by simp)
      (fun _ h => by cases h) (fun _ h => by cases h) _ rfl rfl hab, f, hf,
      ok_any w f _ T (TokensPortsScan.ok_tr w f hT (by rfl) (by rfl) (by rfl) (by rfl)) _⟩
  simp only [step1]
  split_ifs
  · exact hstay
  · exact hstay

/-- R4 (p. 35), frame `r4grab wake`: an empty-handed agent pushes `grab0`, `r4wake wake`;
otherwise it pushes `r4wake wake`. A control step. -/
theorem frameOK_r4grab (w : GraphInst) (wake : Bool) : FrameOK w (.r4grab wake) := by
  intro b N Δ z ent m T v hb hdeg hent ⟨hzb, hpe, htr, hen, hab, f, hf, hok⟩
  have hT := ok_gen_inv w f _ (.r4grab wake) trivial T _ hok
  simp only [step1]
  split_ifs
  · exact ⟨hzb, hpe, htr, hen, TokensPortsScan.abort_push m (.r4grab wake)
      [.grab0, .r4wake wake] T
      (by simp [StaleFr]) (fun _ h => by cases h) (fun _ h => by cases h) _ rfl rfl hab, f, hf,
      ok_gen w f _ .grab0 trivial _ (ok_gen w f _ (.r4wake wake) trivial T
        (TokensPortsScan.ok_tr w f hT (by rfl) (by rfl) (by rfl) (by rfl)) _) _⟩
  · exact ⟨hzb, hpe, htr, hen, TokensPortsScan.abort_push m (.r4grab wake) [.r4wake wake] T
      (by simp [StaleFr]) (fun _ h => by cases h) (fun _ h => by cases h) _ rfl rfl hab, f, hf,
      ok_gen w f _ (.r4wake wake) trivial T (TokensPortsScan.ok_tr w f hT (by rfl) (by rfl) (by rfl) (by rfl)) _⟩

/-- R4 (p. 35), frame `r4wake wake`: if `wake` it pushes `home`, `wk0` (Wake-Up from H);
otherwise the frame pops. A control step. -/
theorem frameOK_r4wake (w : GraphInst) (wake : Bool) : FrameOK w (.r4wake wake) := by
  intro b N Δ z ent m T v hb hdeg hent ⟨hzb, hpe, htr, hen, hab, f, hf, hok⟩
  have hT := ok_gen_inv w f _ (.r4wake wake) trivial T _ hok
  simp only [step1]
  split_ifs
  · exact ⟨hzb, hpe, htr, hen, TokensPortsScan.abort_push m (.r4wake wake) [.home, .wk0] T
      (by simp [StaleFr]) (fun _ h => by cases h) (fun _ h => by cases h) _ rfl rfl hab, f, hf,
      ok_home w f _ _ (ok_gen w f _ .wk0 trivial T
        (TokensPortsScan.ok_tr w f hT (by rfl) (by rfl) (by rfl) (by rfl)) _) _⟩
  · exact ⟨hzb, hpe, htr, hen, TokensPortsScan.abort_push m (.r4wake wake) [] T (by simp)
      (fun _ h => by cases h) (fun _ h => by cases h) _ rfl rfl hab, f, hf,
      ok_any w f _ T (TokensPortsScan.ok_tr w f hT (by rfl) (by rfl) (by rfl) (by rfl)) _⟩

/-- R4 item 4 (p. 35), frame `r4fin`: the map is reset to H with its degree (`mapF_reset`),
`sr1`, `sr2` are set, `dang1` is cleared and the stack becomes `[mainLoop]`; a stale abort flag
is allowed (`abort_stale`). A control step. -/
theorem frameOK_r4fin (w : GraphInst) : FrameOK w .r4fin := by
  intro b N Δ z ent m T v hb hdeg hent ⟨hzb, hpe, htr, hen, hab, f, hf, hok⟩
  simp only [step1]
  exact ⟨hzb, hpe, htr, hen, abort_stale _ (by simp [StaleFr]), f, mapF_reset w f _ hf,
    (by show ([] : List Fr) = []; rfl)⟩

end MobilityMatters.Survey.BlackHoleSearch.TokensPortsGeneric
