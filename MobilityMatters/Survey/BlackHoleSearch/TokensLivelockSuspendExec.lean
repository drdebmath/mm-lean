module

public import MobilityMatters.Survey.BlackHoleSearch.TokensLivelockCentreMemReach

@[expose] public section

/-!
# Dobrev et al. (2013), Lemma 12 (pp. 41–43): the Suspend rank through one core step

Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013) 28–45 [Dobrev2013Tokens], Alg. 1
(p. 32), Alg. 6 Suspend (p. 37), Lemma 12 (pp. 41–43). Hub #3254 split.

`rankF St Cl stk` counts, in a control stack, the pending `Fr.sus0` frames, the main-traversal
frames `scan x false false` with `St x` (position-free: "map nodes `x, x+1, …` are stale"), and
the main-traversal checks `scan x true false` with `Cl ps x ∧ St (x+1)`, where `ps` is the
remaining route above the check (`route ps` directly above it, `[]` if the check is on top) and
`Cl ps x` reads "the node reached from the agent's current node by `ps` shows map node `x`
without an unmarked unexplored port". The configuration-level reading (`walk`, `NodeClear`,
`Stale` of `TokensLivelockSuspendFresh`) is in `TokensLivelockSuspendRank`.

The lemma: through one application of the core rule that leaves the local map unchanged, the
rank does not increase (before: `Cl` at the node of the view; after: `Cl'` at the node after the
step's move), and it drops when the step puts a token on the centre and the stack did not start
at `vSr` or `wk1` (the storeroom puts; then the put is the one of `sus0`). Hypotheses: `¬ St 0`
for a nonempty map (a fresh traversal from `mainLoop`, `TokensLivelockSuspendFresh`; an empty
map belongs to a memory still at `ini0`, whose step changes the map); `St x` past the end of the map
when the map fails the termination test; the view shows `Cl [] x` when it shows map node `x`
clean (`hview`); at H (empty trace) `Cl` along the safe-tree path of `x` and `St (x+1)` give
`St x` (`hpath`); ports at or beyond the degree are skipped (`hskip`); `Cl'` is `Cl` shifted by
the move (`hnext`).

Proof plan: frame by frame through `exec` with stack-shape invariants of `MemReach` memories
(`IS`/`RX` of `TokensLivelockCentreMemReach`: `vSr`/`wk1` are never reached inside one `exec`;
to add: `scan _ false _` runs only right after `home` with an empty trace, `scan x true _` sits
only on top or directly below `route`; `TokensInterpreterHalts` for the fuel). Only `mainLoop`
(`scan 0 false false`, `¬ St 0`; `mainLoop` never runs on the empty map), `scan` (to the check: `hpath`; check without find: `hview`
keeps the count for `scan (x+1)`; at the end it trades the counted frame for `sus0`: `hend`), the
`route` moves (`hnext`, `hskip`) and `sus0` (re-push, or the put that pops it) touch counted
frames; `r4auto`, `vBack 0`, `grab3`, `r4fin` replace the stack by uncounted frames. If the map
changed earlier in the same `exec` (`ini0`, `addNode`, `addQuasi`, `r4fin`), it is not changed
back before the step ends, which `hmap` excludes.

| Source | Lean name | Status |
|---|---|---|
| Alg. 1, Alg. 6, Lemma 12 (pp. 32, 37, 41–43): rank through one core step | `coreRule_suspend_rank` | PROVED |
| stack shape of `MemReach` memories: `scan _ false false` only directly under `home` (and run with an empty trace), `scan _ true false` only on top or directly under `route`, Explore/scan frames directly above `mainLoop`; an empty map only at `ini0` | `HS`, `TS`, `BM`, `ShI`, `SInv`, `step1_shape`, `exec_shape`, `memReach_SInv` | PROVED |
| the rank through one frame (counted frames: `mainLoop`, `scan`, `route`, `sus0`) | `step1_rank` | PROVED |
| after a map change (`addNode`, `addQuasi`, `r4fin`) the stack is in the main-loop region, which keeps the map to the end of `exec` | `RG`, `step1_region`, `exec_region` | PROVED |
| the rank through `exec` | `exec_rank` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensLivelockSuspendExec
open TokensProtocolImplementation TokensLivelockCentreMemReach

/-- Pending `sus0` frames, main-traversal frames `scan x false false` with `St x`, and
main-traversal checks `scan x true false` (on top, or directly below the `route ps` leading to
them) with `Cl ps x ∧ St (x + 1)`. -/
noncomputable def rankF (St : ℕ → Prop) (Cl : List ℕ → ℕ → Prop) : List Fr → ℕ
  | [] => 0
  | .sus0 :: l => rankF St Cl l + 1
  | .scan x false false :: l => rankF St Cl l + @ite _ (St x) (Classical.dec _) 1 0
  | .scan x true false :: l => rankF St Cl l + @ite _ (Cl [] x ∧ St (x + 1)) (Classical.dec _) 1 0
  | .route ps :: .scan x true false :: l =>
      rankF St Cl l + @ite _ (Cl ps x ∧ St (x + 1)) (Classical.dec _) 1 0
  | _ :: l => rankF St Cl l

/-- `true` exactly for a main-traversal check frame `scan _ true false`, and `false` for every other frame. Used to state that no check frame occurs in a stack (`NST`), up to the one position allowed below a `route` frame (`TS`). -/
def isST : Fr → Bool
  | .scan _ true false => true
  | _ => false
/-- `true` exactly for a main-traversal frame `scan _ false false`, and `false` for every other frame. This is the frame kind tested by `SFtop`. -/
def isSF : Fr → Bool
  | .scan _ false false => true
  | _ => false
/-- `true` exactly for a `route _` frame, and `false` for every other frame. Used in `TS` to exempt only the frame directly below a `route` from the no-check-frame condition. -/
def isRoute : Fr → Bool
  | .route _ => true
  | _ => false
/-- `true` for `scan _ _ false`, `exStart _ _`, `exCand`, `exBeta`, `bGo _ _`, `bChk _` and `exAfter`, and `false` for every other frame. In `BM`, such a frame must be directly above `.mainLoop`. -/
def isBM : Fr → Bool
  | .scan _ _ false | .exStart _ _ | .exCand | .exBeta | .bGo _ _ | .bChk _ | .exAfter => true
  | _ => false
/-- Frames that the rank skips. -/
abbrev isPlain : Fr → Bool
  | .sus0 | .route _ | .scan _ _ false => false
  | _ => true

/-- `true` exactly when the stack is nonempty with head a main-traversal check `scan _ true false`, and `false` for the empty stack and for every other head. It is the head test used by `rk_route` and by the case split in `sttop_cases`. -/
abbrev STtop : List Fr → Bool
  | .scan _ true false :: _ => true
  | _ => false
/-- `true` exactly when the stack is nonempty with head `scan _ false false`; `false` for the empty stack and for every other head. `HS` uses this on the tail to require `.home` directly above such a frame, and `ShI` requires an empty trace when it holds of the whole stack. -/
def SFtop : List Fr → Bool
  | .scan _ false false :: _ => true
  | _ => false

/-- No frame in `l` is a main-traversal check: for every `f ∈ l`, `isST f = false`. The empty stack satisfies it. -/
def NST (l : List Fr) : Prop := ∀ f ∈ l, isST f = false

/-- Recursive home-above-scan shape: the empty stack satisfies it, and for `a :: l` it requires that if the tail `l` is headed by a `scan _ false false` frame (`SFtop l = true`) then `a = .home`, together with `HS l`. Thus every `scan _ false false` frame except possibly a top one sits directly below `.home`. -/
def HS : List Fr → Prop
  | [] => True
  | a :: l => (SFtop l = true → a = .home) ∧ HS l

/-- Recursive check-position shape: the empty stack satisfies it, and for `a :: l` it requires `NST l.tail` when `a` is a `route` frame and `NST l` when it is not, together with `TS l`. Hence a `scan _ true false` frame can occur only on top of the stack or directly below a `route` frame. -/
def TS : List Fr → Prop
  | [] => True
  | a :: l => (isRoute a = true → NST l.tail) ∧ (isRoute a = false → NST l)

/-- Recursive main-loop-above shape: the empty stack satisfies it, and for `a :: l` it requires that if `a` is a `BM` frame (`isBM a = true`) then the next frame is `.mainLoop` (`l.head? = some .mainLoop`), together with `BM l`. -/
def BM : List Fr → Prop
  | [] => True
  | a :: l => (isBM a = true → l.head? = some .mainLoop) ∧ BM l

/-- Shape invariant of an exec-time memory. -/
def ShI (m : Mem) : Prop := HS m.stk ∧ TS m.stk ∧ BM m.stk ∧ (SFtop m.stk = true → m.trace = [])

/-- The rank of the empty stack is `0` for every choice of `St` and `Cl`; there are no hypotheses. -/
theorem rk_nil (St Cl) : rankF St Cl [] = 0 := rfl
/-- Pushing a pending `sus0` frame increases `rankF St Cl` by exactly `1` over the rank of the tail `l`, for every `St`, `Cl` and `l`; there are no hypotheses. -/
theorem rk_sus0 (St Cl l) : rankF St Cl (.sus0 :: l) = rankF St Cl l + 1 := rfl
/-- Pushing `scan x false false` adds `1` to `rankF St Cl l` when `St x` holds and `0` otherwise (the `@ite` with `Classical.dec`), for every `St`, `Cl`, `x` and `l`; there are no hypotheses. -/
theorem rk_sf (St Cl x l) : rankF St Cl (.scan x false false :: l) =
    rankF St Cl l + @ite _ (St x) (Classical.dec _) 1 0 := rfl
/-- Pushing a main-traversal check `scan x true false` onto `l` adds `1` to `rankF St Cl l` when `Cl [] x ∧ St (x + 1)` holds and `0` otherwise (the `@ite` with `Classical.dec`); the empty route `[]` is used because the check is on top. No hypotheses. -/
theorem rk_st (St Cl x l) : rankF St Cl (.scan x true false :: l) =
    rankF St Cl l + @ite _ (Cl [] x ∧ St (x + 1)) (Classical.dec _) 1 0 := rfl
/-- Pushing `route ps` directly above a main-traversal check `scan x true false` onto `l` adds `1` to `rankF St Cl l` when `Cl ps x ∧ St (x + 1)` holds and `0` otherwise (the `@ite` with `Classical.dec`); `ps` is the remaining route above the check. No hypotheses. -/
theorem rk_rst (St Cl ps x l) : rankF St Cl (.route ps :: .scan x true false :: l) =
    rankF St Cl l + @ite _ (Cl ps x ∧ St (x + 1)) (Classical.dec _) 1 0 := rfl
/-- A frame `a` with `isPlain a = true` — neither `sus0`, nor a `route`, nor a `scan _ _ false` frame — is skipped by `rankF St Cl`: pushing it onto `l` leaves the rank unchanged. The hypothesis `h` excludes exactly the frame kinds that can contribute to the rank. -/
theorem rk_plain (St Cl) (a : Fr) (l : List Fr) (h : isPlain a = true) :
    rankF St Cl (a :: l) = rankF St Cl l := by
  cases a <;> simp [isPlain] at h <;> try rfl
  case scan x here prog => cases here <;> cases prog <;> first | rfl | simp at h
/-- A `scan x here true` frame (progress flag `true`) never contributes to `rankF St Cl`, whatever `here` is: pushing it onto `l` leaves the rank unchanged. No hypotheses. -/
theorem rk_prog (St Cl x here) (l : List Fr) :
    rankF St Cl (.scan x here true :: l) = rankF St Cl l := by
  cases here <;> rfl
/-- Pushing `route ps` onto `l` leaves `rankF St Cl l` unchanged when `l` is not headed by a main-traversal check (`STtop l = false`): a lone `route` frame contributes only together with the `scan _ true false` directly below it (`rk_rst`). -/
theorem rk_route (St Cl ps) (l : List Fr) (h : STtop l = false) :
    rankF St Cl (.route ps :: l) = rankF St Cl l := by
  rcases l with _ | ⟨b, l⟩
  · rfl
  · cases b <;> try rfl
    case scan x here prog => cases here <;> cases prog <;> first | rfl | simp [STtop] at h

/-- Shift a clearance predicate `Cl` by one step of the action `a`: after `go p`, the route `ps` is viewed from the node reached by port `p`, so `shift (.go p) Cl ps x = Cl (p :: ps) x`; after `wait` the agent has not moved, so `shift .wait Cl = Cl`. This is the `Cl` used for the post-step rank in `RB`/`EQ`. -/
def shift : GAct → (List ℕ → ℕ → Prop) → (List ℕ → ℕ → Prop)
  | .go p, Cl => fun ps x => Cl (p :: ps) x
  | .wait, Cl => Cl

/-- On a stack with no main-traversal check frame (`NST l`, i.e. every frame has `isST = false`), the rank does not depend on the clearance predicate: `rankF St Cl' l = rankF St Cl l` for every `St`, `Cl`, `Cl'` and `l`. The only `Cl`-dependent counted frames are the checks, and `NST` excludes them. -/
theorem rk_indep (St : ℕ → Prop) (Cl Cl' : List ℕ → ℕ → Prop) :
    ∀ l : List Fr, NST l → rankF St Cl' l = rankF St Cl l
  | [] , _ => rfl
  | a :: l, h => by
    have hl : NST l := fun f hf => h f (List.mem_cons_of_mem _ hf)
    have ha : isST a = false := h a List.mem_cons_self
    have ih := rk_indep St Cl Cl' l hl
    have htop : STtop l = false := by
      rcases l with _ | ⟨b, l⟩
      · rfl
      · have := hl b List.mem_cons_self
        cases b <;> try rfl
        case scan x here prog => cases here <;> cases prog <;> simp_all [isST, STtop]
    cases a
    case sus0 => simp only [rk_sus0, ih]
    case route ps => rw [rk_route _ _ _ _ htop, rk_route _ _ _ _ htop, ih]
    case scan x here prog =>
      cases here <;> cases prog
      · rw [rk_sf, rk_sf, ih]
      · rw [rk_plain _ _ _ _ rfl, rk_plain _ _ _ _ rfl, ih]
      · simp [isST] at ha
      · rw [rk_plain _ _ _ _ rfl, rk_plain _ _ _ _ rfl, ih]
    all_goals rw [rk_plain _ _ _ _ rfl, rk_plain _ _ _ _ rfl, ih]


/-- `NST` of a cons stack splits at the head: `a :: l` has no main-traversal check frame iff `a` itself is not a check (`isST a = false`) and the tail `l` has none. -/
theorem nst_cons (a : Fr) (l : List Fr) : NST (a :: l) ↔ isST a = false ∧ NST l := by
  simp [NST]
/-- The empty stack has no main-traversal check frame, so `NST []` holds. -/
theorem nst_nil : NST [] := by simp [NST]
/-- Dropping the head preserves `NST`: if `l` has no main-traversal check frame, neither does its tail `l.tail`. -/
theorem nst_tail {l : List Fr} (h : NST l) : NST l.tail := by
  cases l with
  | nil => exact h
  | cons a l => exact ((nst_cons a l).1 h).2
/-- `NST l.tail` suffices for `TS l`: for `l = a :: l'` the hypothesis is `NST l'`; if `a` is a `route` frame the required `NST l'.tail` follows from it via `nst_tail`, and if it is not, the required `NST l'` is exactly the hypothesis. -/
theorem ts_of_nst_tail {l : List Fr} (h : NST l.tail) : TS l := by
  cases l with
  | nil => trivial
  | cons a l => exact ⟨fun _ => nst_tail h, fun _ => h⟩

/-- The shape property `step1` preserves for a `Res` whose resulting memory must stay in `ShI` shape. For a control step (`.ctl M'` or `.fin _ M'`) it is exactly `ShI M'`; for an action step (`.act _ _ _ M'`) it is the three stack-shape parts of `ShI` (`HS`, `TS`, `BM`) plus `SFtop M'.stk = false` — no `scan _ false false` frame is on top, so the empty-trace requirement of `ShI` does not apply. -/
def RA : Res → Prop
  | .act _ _ _ M' => HS M'.stk ∧ TS M'.stk ∧ BM M'.stk ∧ SFtop M'.stk = false
  | .ctl M' => ShI M'
  | .fin _ M' => ShI M'

/-- One `step1` preserves the shape invariant on the part of `ShI` that the step can keep: from a memory `M` with stack `F :: R` satisfying `ShI`, running frame `F` against the rest of the stack `R` (with `M`'s other fields unchanged) yields a result satisfying `RA`, i.e. a control or final result stays in `ShI`, while an action result keeps `HS`, `TS` and `BM` and has no `scan _ false false` frame on top. The hypotheses are exactly the stack decomposition `hM : M.stk = F :: R` and the shape `hI : ShI M`. -/
theorem step1_shape (N Δ : ℕ) (v : NView) (M : Mem) (F : Fr) (R : List Fr)
    (hM : M.stk = F :: R) (hI : ShI M) : RA (step1 N Δ v { M with stk := R } F) := by
  obtain ⟨hHS, hTS, hBM, hTop⟩ := hI
  rw [hM] at hHS hTS hBM hTop
  obtain ⟨hHS1, hHSR⟩ := hHS
  obtain ⟨hTS1, hTS2⟩ := hTS
  obtain ⟨hBM1, hBMR⟩ := hBM
  have hN2 : NST R.tail := by
    cases hr : isRoute F
    · exact nst_tail (hTS2 hr)
    · exact hTS1 hr
  have hTSR : TS R := ts_of_nst_tail hN2
  clear hM
  cases F
  case scan x here prog =>
    cases here <;> cases prog <;> simp only [step1] <;> (repeat' split) <;>
      simp_all [RA, ShI, HS, TS, BM, SFtop, isST, isBM, isRoute, push, nst_cons]
  all_goals (simp only [step1]; (repeat' split) <;>
    simp_all [RA, ShI, HS, TS, BM, SFtop, isST, isBM, isRoute, push, addNode, addQuasi, nst_cons, nst_nil])

/-- `NST R` follows from `NST R.tail` together with `STtop R = false`: the tail has no main-traversal check frame by `h1`, and `h2` rules out a check frame at the head of `R` itself. Used to promote `NST R.tail` (obtained from `TS` of the original stack) to `NST R` in `rk_route_go`. -/
theorem nst_of_top {R : List Fr} (h1 : NST R.tail) (h2 : STtop R = false) : NST R := by
  rcases R with _ | ⟨b, R⟩
  · exact nst_nil
  · refine (nst_cons b R).2 ⟨?_, h1⟩
    cases b <;> try rfl
    case scan x here prog => cases here <;> cases prog <;> simp_all [STtop, isST]

/-- Case split on the head of `R`: either `STtop R = false` (the empty stack, or a head that is not a main-traversal check), or `R` is headed by a check `scan x true false` for some `x` and tail `R'`. No hypotheses. -/
theorem sttop_cases (R : List Fr) : STtop R = false ∨ ∃ x R', R = .scan x true false :: R' := by
  rcases R with _ | ⟨b, R⟩
  · exact Or.inl rfl
  · cases b <;> try exact Or.inl rfl
    case scan x here prog =>
      cases here <;> cases prog <;> first | exact Or.inl rfl | exact Or.inr ⟨x, R, rfl⟩

/-- A `route []` frame on top of `R` never contributes to `rankF St Cl`: if `R` is not headed by a check the frame is skipped by `rk_route`, and if it is headed by a check `scan x true false` the two `rk_rst`/`rk_st` contributions cancel, since the check is then counted with route `[]`. No hypotheses. -/
theorem rk_route_nil (St Cl) (R : List Fr) :
    rankF St Cl (.route [] :: R) = rankF St Cl R := by
  rcases sttop_cases R with h | ⟨x, R', rfl⟩
  · exact rk_route _ _ _ _ h
  · rw [rk_rst, rk_st]

/-- Moving along port `p` shifts the clearance predicate: the rank of `route ps :: R` under the shifted predicate `fun ps x => Cl (p :: ps) x` equals the rank of `route (p :: ps) :: R` under `Cl`. The hypothesis `h : NST R.tail` says the tail below the head of `R` has no check frame, which is what lets `rk_indep` ignore the predicate shift on `R` when `R` is not headed by a check. -/
theorem rk_route_go (St Cl p ps) (R : List Fr) (h : NST R.tail) :
    rankF St (fun ps x => Cl (p :: ps) x) (.route ps :: R) = rankF St Cl (.route (p :: ps) :: R) := by
  rcases sttop_cases R with h2 | ⟨x, R', rfl⟩
  · rw [rk_route _ _ _ _ h2, rk_route _ _ _ _ h2, rk_indep _ _ _ _ (nst_of_top h h2)]
  · rw [rk_rst, rk_rst, rk_indep _ _ _ R' h]

/-- The rank bound `step1_rank` proves for one `step1` result. For an action result `.act o a _ M'` with clearance predicate shifted by the action `a`, the rank of `M'.stk` under `shift a Cl` is at most `K`; and when the action puts a token on the centre (`o = some (true, none)`) and the frame `F` was neither `.vSr` nor `.wk1`, the rank is strictly below `K`. For a control result `.ctl M'`, the rank under `Cl` is at most `K` when the map is unchanged (`M'.map = mp`), and when the map changed the stack is headed by `.mainLoop`; a final result `.fin _ M'` always has rank at most `K`. Here `K` is the rank of the stack before the step. -/
def RB (St : ℕ → Prop) (Cl : List ℕ → ℕ → Prop) (mp : List NodeRec) (F : Fr) (K : ℕ) : Res → Prop
  | .act o a _ M' => rankF St (shift a Cl) M'.stk ≤ K ∧
      (o = some (true, none) → F ≠ .vSr → F ≠ .wk1 → rankF St (shift a Cl) M'.stk < K)
  | .ctl M' => (M'.map = mp → rankF St Cl M'.stk ≤ K) ∧ (M'.map ≠ mp → M'.stk.head? = some .mainLoop)
  | .fin _ M' => rankF St Cl M'.stk ≤ K

/-- The Suspend rank through one `step1` (Lemma 12, one frame): from a memory `M` with stack `F :: R` in shape `ShI` and map `mp`, running `F` yields a result satisfying `RB St Cl mp F (rankF St Cl M.stk)`. The hypotheses fix the current map (`hmp : M.map = mp`), that it is nonempty (`hne`), the staleness facts used by `scan` (`h0 : ¬ St 0` for the fresh `mainLoop` traversal, `hend` giving `St x` past the end of the map when the termination test fails, and `hpath` propagating staleness back along the safe-tree path when the trace is empty), and `hview`, which says a view showing every unmarked port of node `x` occupied by a token gives `Cl [] x`. -/
theorem step1_rank (N Δ : ℕ) (v : NView) (M : Mem) (F : Fr) (R : List Fr)
    (hM : M.stk = F :: R) (hI : ShI M) (St : ℕ → Prop) (Cl : List ℕ → ℕ → Prop)
    (mp : List NodeRec) (hmp : M.map = mp) (hne : mp ≠ []) (h0 : ¬ St 0)
    (hend : ∀ x, mp.length ≤ x → ¬ (mp.length + 1 = N ∧ count0 mp ≤ Δ) → St x)
    (hview : ∀ x, (∀ p, p < (nodeAt mp x).deg → portTag mp x p = 0 → 0 < tok v (some p)) → Cl [] x)
    (hpath : M.trace = [] → ∀ x,
      Cl ((pathSteps mp mp.length x).map Prod.fst) x → St (x + 1) → St x) :
    RB St Cl mp F (rankF St Cl M.stk) (step1 N Δ v { M with stk := R } F) := by
  obtain ⟨hHS, hTS, hBM, hTop⟩ := hI
  rw [hM] at hHS hTS hBM hTop ⊢
  obtain ⟨hHS1, hHSR⟩ := hHS
  obtain ⟨hTS1, hTS2⟩ := hTS
  obtain ⟨hBM1, hBMR⟩ := hBM
  have hN2 : NST R.tail := by
    cases hr : isRoute F
    · exact nst_tail (hTS2 hr)
    · exact hTS1 hr
  have hSTR : isRoute F = false → STtop R = false := fun hr => by
    rcases sttop_cases R with h | ⟨x, R', rfl⟩
    · exact h
    · have := (nst_cons _ _).1 (hTS2 hr); simp [isST] at this
  have hInd : isRoute F = false → ∀ p, rankF St (fun ps x => Cl (p :: ps) x) R = rankF St Cl R :=
    fun hr p => rk_indep _ _ _ _ (hTS2 hr)
  have hne' : M.map.isEmpty = false := by rw [hmp]; cases mp <;> simp_all
  subst hmp
  clear hM hTS1 hTS2
  cases F
  case scan x here prog =>
    cases here <;> cases prog
    · -- scan x false false
      have htr : M.trace = [] := hTop rfl
      simp only [step1, Bool.not_false, ite_true]
      by_cases h1 : M.map.length ≤ x
      · simp only [h1, ↓reduceIte, Bool.false_eq_true]
        by_cases h2 : M.map.length + 1 = N ∧ count0 M.map ≤ Δ
        · simp only [h2]
          simp only [RB, rk_sf]
          exact Nat.le_add_right _ _
        · simp only [h2, ↓reduceIte]
          have hx : St x := hend x h1 h2
          refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
          simp only [push, List.cons_append, List.nil_append,
            rk_plain _ _ _ _ (rfl : isPlain .home = true), rk_sus0, rk_sf]
          simp [hx]
      · simp only [h1, ↓reduceIte]
        refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
        simp only [push, List.cons_append, List.nil_append, rk_rst, rk_sf]
        by_cases hx : St x
        · simp only [hx, ite_true]
          split_ifs <;> omega
        · have : ¬ (Cl ((pathSteps M.map M.map.length x).map Prod.fst) x ∧ St (x + 1)) :=
            fun h => hx (hpath htr x h.1 h.2)
          simp [hx, this]
    · simp only [step1]; (repeat' split) <;>
        (simp only [RB, push, List.cons_append, List.nil_append];
         simp (disch := first | with_reducible rfl | rfl | assumption) only [rk_plain, rk_route, rk_sus0];
         simp_all)
    · -- scan x true false
      simp only [step1, Bool.not_true]
      simp only [Bool.false_eq_true, ite_false]
      split
      · simp only [RB, rk_st]
        refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
        simp only [push, List.cons_append, List.nil_append, rk_plain _ _ _ _ (rfl : isPlain (.cs0 _ _) = true),
          rk_plain _ _ _ _ (rfl : isPlain (.exStart _ _) = true)]
        exact Nat.le_add_right _ _
      · rename_i hf
        have hcl : Cl [] x := hview x (fun p hp h0' => by
          have := List.find?_eq_none.1 hf p (List.mem_range.2 hp)
          simp only [decide_eq_true_eq, not_and] at this
          exact Nat.pos_of_ne_zero (this h0'))
        simp only [RB, rk_st]
        refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
        simp only [push, List.cons_append, List.nil_append, rk_plain _ _ _ _ (rfl : isPlain .home = true), rk_sf]
        by_cases hx : St (x + 1) <;> simp [hx, hcl]
    · simp only [step1]; (repeat' split) <;>
        (simp only [RB, push, List.cons_append, List.nil_append];
         simp (disch := first | with_reducible rfl | rfl | assumption) only [rk_plain, rk_route, rk_sus0];
         simp_all)
  case route ps =>
    cases ps with
    | nil =>
      simp only [step1]
      exact ⟨fun _ => (rk_route_nil St Cl R).ge, fun h => absurd rfl h⟩
    | cons p ps =>
      simp only [step1, RB, push, List.cons_append, List.nil_append, shift]
      refine ⟨(rk_route_go St Cl p ps R hN2).le, by simp⟩
  all_goals simp only [isRoute, isBM, forall_const, Bool.false_eq_true,
    false_implies] at hInd hSTR hBM1 hHS1
  all_goals (simp only [step1]; (repeat' split) <;>
    (simp only [RB, push, shift, List.cons_append, List.nil_append];
     try simp (disch := first | with_reducible rfl | rfl | assumption) only [rk_plain, rk_route, rk_sus0, hInd, rk_nil, rk_sf, h0]))
  all_goals (first | (simp; done) | (simp_all; done) | simp_all [addNode, addQuasi])

/-- The memory of a frame result. -/
def resM : Res → Mem
  | .act _ _ _ m => m
  | .ctl m => m
  | .fin _ m => m

/-- The main-loop region: from here `exec` runs only `mainLoop`, `home`, `scan`, `route`, an
aborted cautious step and `sus0`, none of which changes the map. -/
def RG (M : Mem) : Prop :=
  (∃ l, M.stk = .mainLoop :: l) ∨
  (∃ x l, M.stk = .home :: .scan x false false :: .mainLoop :: l) ∨
  (∃ x l, M.stk = .scan x false false :: .mainLoop :: l) ∨
  (∃ ps x l, M.stk = .route ps :: .scan x true false :: .mainLoop :: l) ∨
  (∃ x l, M.stk = .scan x true false :: .mainLoop :: l) ∨
  (∃ p x q l, M.stk = .cs0 p false :: .exStart x q :: .mainLoop :: l) ∨
  (∃ x q l, M.stk = .exStart x q :: .mainLoop :: l ∧ M.abort = true) ∨
  (∃ l, M.stk = .home :: .sus0 :: .mainLoop :: l) ∨
  (∃ l, M.stk = .sus0 :: .mainLoop :: l)

/-- The main-loop-region property a `step1` result must satisfy when the current memory `M` is in `RG`. An action result keeps the map (`M'.map = M.map`); a control result also keeps the map and lands in `RG`; a final result keeps the map. This is what `step1_region` proves frame by frame and `exec_region` iterates to the end of `exec`. -/
def RS (M : Mem) : Res → Prop
  | .act _ _ _ M' => M'.map = M.map
  | .ctl M' => RG M' ∧ M'.map = M.map
  | .fin _ M' => M'.map = M.map

/-- From a memory `M` in the main-loop region `RG`, the head frame `F` of `M.stk` (with tail `R`) is a frame that `step1` runs while keeping the map and staying in the region: the result satisfies `RS M`, so an action keeps the map, a control result keeps the map and is again in `RG`, and a final result keeps the map. The only hypothesis is `h : RG M`. -/
theorem step1_region (N Δ : ℕ) (v : NView) (M : Mem) (h : RG M) :
    ∃ F R, M.stk = F :: R ∧ RS M (step1 N Δ v { M with stk := R } F) := by
  rcases h with ⟨l, hl⟩ | ⟨x, l, hl⟩ | ⟨x, l, hl⟩ | ⟨ps, x, l, hl⟩ | ⟨x, l, hl⟩ |
      ⟨p, x, q, l, hl⟩ | ⟨x, q, l, hl, ha⟩ | ⟨l, hl⟩ | ⟨l, hl⟩ <;> refine ⟨_, _, hl, ?_⟩
  · simp only [step1, RS]
    exact ⟨Or.inr (Or.inl ⟨0, l, rfl⟩), rfl⟩
  · simp only [step1]
    split
    · exact ⟨Or.inr (Or.inr (Or.inl ⟨x, l, rfl⟩)), rfl⟩
    · exact rfl
  · simp only [step1, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
    split_ifs
    · exact rfl
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩))))))), rfl⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨_, x, l, rfl⟩))), rfl⟩
  · cases ps with
    | nil =>
      simp only [step1]
      exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, l, rfl⟩)))), rfl⟩
    | cons p ps => exact rfl
  · simp only [step1, Bool.not_true, Bool.false_eq_true, ite_false]
    split
    · rename_i p _
      exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, x, p, l, rfl⟩))))), rfl⟩
    · exact ⟨Or.inr (Or.inl ⟨x + 1, l, rfl⟩), rfl⟩
  · simp only [step1]
    split_ifs
    · exact rfl
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, q, l, rfl, rfl⟩)))))), rfl⟩
    · exact rfl
  · simp only [step1, ha, ite_true]
    exact ⟨Or.inl ⟨l, rfl⟩, rfl⟩
  · simp only [step1]
    split
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩))))))), rfl⟩
    · exact rfl
  · simp only [step1]
    (repeat' split) <;> exact rfl

/-- Iterating `step1_region`: starting from a memory `M` in the main-loop region `RG`, `exec` with any fuel `f` and view `v` leaves the map unchanged, `(resM (exec N Δ v f M)).map = M.map`. No other hypothesis is needed; the region is preserved at every control step, so induction on `f` suffices. -/
theorem exec_region (N Δ : ℕ) (v : NView) :
    ∀ (f : ℕ) (M : Mem), RG M → (resM (exec N Δ v f M)).map = M.map
  | 0, M, _ => rfl
  | f + 1, M, h => by
    obtain ⟨F, R, hs, hr⟩ := step1_region N Δ v M h
    simp only [exec, hs]
    rcases h1 : step1 N Δ v { M with stk := R } F with ⟨o, a, wf, M'⟩ | M' | ⟨g, M'⟩ <;>
      rw [h1] at hr
    · exact hr
    · exact (exec_region N Δ v f M' hr.1).trans hr.2
    · exact hr

/-- The shape property `exec_shape` proves for an `exec` result. For an action result `.act _ a _ M'`, the stack keeps `HS`, `TS` and `BM`, and if a `scan _ false false` frame is on top (`SFtop M'.stk = true`) then the trace is empty and the action was `.wait` (the agent did not move onto that frame). Control and final results are in `ShI`. This strengthens the action case of `RA` (`step1_shape`) by recording the action needed to restore the empty-trace part of `ShI`. -/
def RX2 : Res → Prop
  | .act _ a _ M' => HS M'.stk ∧ TS M'.stk ∧ BM M'.stk ∧
      (SFtop M'.stk = true → M'.trace = [] ∧ a = .wait)
  | .ctl M' => ShI M'
  | .fin _ M' => ShI M'

theorem exec_shape (N Δ : ℕ) (v : NView) :
    ∀ (f : ℕ) (M : Mem), ShI M → RX2 (exec N Δ v f M)
  | 0, M, h => ⟨h.1, h.2.1, h.2.2.1, fun hh => ⟨h.2.2.2 hh, rfl⟩⟩
  | f + 1, M, h => by
    simp only [exec]
    rcases hs : M.stk with _ | ⟨F, R⟩
    · exact ⟨h.1, h.2.1, h.2.2.1, fun hh => ⟨h.2.2.2 hh, rfl⟩⟩
    · dsimp only
      have hr := step1_shape N Δ v M F R hs h
      rcases h1 : step1 N Δ v { M with stk := R } F with ⟨o, a, wf, M'⟩ | M' | ⟨g, M'⟩ <;>
        rw [h1] at hr
      · exact ⟨hr.1, hr.2.1, hr.2.2.1, fun hh => by simp [hr.2.2.2] at hh⟩
      · exact exec_shape N Δ v f M' hr
      · exact hr

theorem step1_novw (N Δ : ℕ) (v : NView) (M : Mem) (F : Fr) (R : List Fr)
    (h1 : Fr.vSr ∉ F :: R) (h2 : Fr.wk1 ∉ F :: R) :
    ∀ M', step1 N Δ v { M with stk := R } F = .ctl M' → Fr.vSr ∉ M'.stk ∧ Fr.wk1 ∉ M'.stk := by
  intro M' h
  simp only [List.mem_cons, not_or] at h1 h2
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  cases F
  case scan x here prog =>
    cases here <;> cases prog <;> simp only [step1] at h <;> (repeat' split at h) <;>
      first | (simp at h; done) | (simp only [Res.ctl.injEq] at h; subst h; simp_all [push])
  all_goals (simp only [step1] at h; (repeat' split at h) <;>
    first | (simp at h; done) | (simp only [Res.ctl.injEq] at h; subst h; simp_all [push, addNode, addQuasi]))

def EQ (St : ℕ → Prop) (Cl : List ℕ → ℕ → Prop) (mp : List NodeRec) (K : ℕ) (nv : Prop) : Res → Prop
  | .act o a _ M' => M'.map = mp → rankF St (shift a Cl) M'.stk ≤ K ∧
      (o = some (true, none) → nv → rankF St (shift a Cl) M'.stk < K)
  | .ctl M' => M'.map = mp → rankF St Cl M'.stk ≤ K
  | .fin _ M' => M'.map = mp → rankF St Cl M'.stk ≤ K

theorem exec_rank (N Δ : ℕ) (v : NView) (St : ℕ → Prop) (Cl : List ℕ → ℕ → Prop)
    (mp : List NodeRec) (T : List (ℕ × ℕ)) (hne : mp ≠ []) (h0 : ¬ St 0)
    (hend : ∀ x, mp.length ≤ x → ¬ (mp.length + 1 = N ∧ count0 mp ≤ Δ) → St x)
    (hview : ∀ x, (∀ p, p < (nodeAt mp x).deg → portTag mp x p = 0 → 0 < tok v (some p)) → Cl [] x)
    (hpath : T = [] → ∀ x,
      Cl ((pathSteps mp mp.length x).map Prod.fst) x → St (x + 1) → St x) :
    ∀ (f : ℕ) (M : Mem) (K : ℕ), ShI M → M.map = mp → M.trace = T → rankF St Cl M.stk ≤ K →
      EQ St Cl mp K (Fr.vSr ∉ M.stk ∧ Fr.wk1 ∉ M.stk) (exec N Δ v f M)
  | 0, M, K, _, _, _, hK => by
    simp only [exec, EQ, shift]
    exact fun _ => ⟨hK, fun h => by cases h⟩
  | f + 1, M, K, hI, hmp, hT, hK => by
    simp only [exec]
    rcases hs : M.stk with _ | ⟨F, R⟩
    · dsimp only
      simp only [EQ, shift]
      exact fun _ => ⟨hK, fun h => by cases h⟩
    · dsimp only
      have hA := step1_shape N Δ v M F R hs hI
      have hB := step1_rank N Δ v M F R hs hI St Cl mp hmp hne h0 hend hview
        (fun h => hpath (hT ▸ h))
      have hC := step1_novw N Δ v M F R
      have hD := TokensProtocolTraceSound.step1_tp N Δ v { M with stk := R } F
      rw [hs] at hB hK
      rcases h1 : step1 N Δ v { M with stk := R } F with ⟨o, a, wf, M'⟩ | M' | ⟨g, M'⟩ <;>
        rw [h1] at hA hB hD
      · simp only [EQ]
        intro _
        refine ⟨le_trans hB.1 hK, fun ho hnv => lt_of_lt_of_le (hB.2 ho ?_ ?_) hK⟩
        · intro hF; subst hF; exact hnv.1 List.mem_cons_self
        · intro hF; subst hF; exact hnv.2 List.mem_cons_self
      · dsimp only
        by_cases hm' : M'.map = mp
        · have ih := exec_rank N Δ v St Cl mp T hne h0 hend hview hpath f M' K hA hm'
            (hD.1.trans hT) (le_trans (hB.1 hm') hK)
          rcases h2 : exec N Δ v f M' with ⟨o', a', wf', M''⟩ | M'' | ⟨g', M''⟩ <;>
            rw [h2] at ih
          · exact fun hh => ⟨(ih hh).1, fun ho hnv =>
              (ih hh).2 ho (hC hnv.1 hnv.2 M' h1)⟩
          · exact ih
          · exact ih
        · have hR : RG M' := by
            have := hB.2 hm'
            rcases hq : M'.stk with _ | ⟨G, l⟩
            · rw [hq] at this; cases this
            · rw [hq] at this
              simp only [List.head?_cons, Option.some.injEq] at this
              subst this
              exact Or.inl ⟨l, hq⟩
          have hreg := exec_region N Δ v f M' hR
          rcases h2 : exec N Δ v f M' with ⟨o', a', wf', M''⟩ | M'' | ⟨g', M''⟩ <;>
            rw [h2] at hreg <;> simp only [resM] at hreg <;>
            exact fun hh => absurd (hreg.symm.trans hh) hm'
      · simp only [EQ]
        exact fun _ => le_trans hB hK

/-! ## The map stays nonempty once `ini0` has run -/

theorem setPort_ne (mp : List NodeRec) (x p : ℕ) (val : ℕ × ℕ × ℕ) (h : mp ≠ []) :
    setPort mp x p val ≠ [] := by
  unfold setPort
  intro h'
  have := congrArg List.length h'
  rw [List.length_set] at this
  exact h (List.length_eq_zero_iff.1 this)

theorem resetMap_ne (mp : List NodeRec) (h : mp ≠ []) : resetMap mp ≠ [] := by
  cases mp with
  | nil => exact absurd rfl h
  | cons nd l => simp [resetMap]

theorem step1_map_ne (N Δ : ℕ) (v : NView) (M : Mem) (F : Fr) (h : M.map ≠ []) :
    (resM (step1 N Δ v M F)).map ≠ [] := by
  cases F
  case scan x here prog =>
    cases here <;> cases prog <;> simp only [step1] <;> (repeat' split) <;> simp_all [resM, push]
  all_goals (simp only [step1]; (repeat' split) <;>
    simp_all [resM, push, addNode, addQuasi, setPort_ne, resetMap_ne])

theorem step1_ini0_ne (N Δ : ℕ) (v : NView) (M : Mem) :
    (resM (step1 N Δ v M .ini0)).map ≠ [] := by
  simp only [step1]
  by_cases he : M.map.isEmpty = true
  · simp only [he, ite_true]
    split <;> simp [resM, push]
  · have hne : M.map ≠ [] := by intro h; rw [h] at he; exact he rfl
    simp only [he, Bool.false_eq_true, ite_false]
    split <;> simp [resM, push, hne]

theorem exec_map_ne (N Δ : ℕ) (v : NView) :
    ∀ (f : ℕ) (M : Mem), M.map ≠ [] → (resM (exec N Δ v f M)).map ≠ []
  | 0, M, h => h
  | f + 1, M, h => by
    simp only [exec]
    rcases hs : M.stk with _ | ⟨F, R⟩
    · exact h
    · dsimp only
      have hr := step1_map_ne N Δ v { M with stk := R } F h
      rcases h1 : step1 N Δ v { M with stk := R } F with ⟨o, a, wf, M'⟩ | M' | ⟨g, M'⟩ <;>
        rw [h1] at hr
      · exact hr
      · exact exec_map_ne N Δ v f M' hr
      · exact hr

theorem exec_ini0_ne (N Δ : ℕ) (v : NView) (f : ℕ) (M : Mem) (hs : M.stk = [.ini0]) :
    (resM (exec N Δ v (f + 1) M)).map ≠ [] := by
  simp only [exec, hs]
  have hr := step1_ini0_ne N Δ v { M with stk := [] }
  rcases h1 : step1 N Δ v { M with stk := [] } .ini0 with ⟨o, a, wf, M'⟩ | M' | ⟨g, M'⟩ <;>
    rw [h1] at hr
  · exact hr
  · exact exec_map_ne N Δ v f M' hr
  · exact hr

/-! ## The core rule through `exec` -/

theorem coreRule_cases (N Δ s : ℕ) (u : NView) (m : Mem)
    (hs : Encodable.decode (α := Mem) s = some m) :
    (∃ o a wf M', exec N Δ u 256 (r4auto u (arrive u m)) = .act o a wf M' ∧
      ((a = .wait ∧ coreRule N Δ s u = ⟨o, Encodable.encode M', .wait, wf, none⟩) ∨
       (∃ p, a = .go p ∧ p < u.degree ∧
          coreRule N Δ s u = ⟨o, Encodable.encode { M' with pending := some p }, .go p, wf, none⟩) ∨
       (∃ p, a = .go p ∧ ¬ p < u.degree ∧
          coreRule N Δ s u = ⟨o, Encodable.encode M', .wait, wf, none⟩))) ∨
    (∃ M', exec N Δ u 256 (r4auto u (arrive u m)) = .ctl M' ∧
      coreRule N Δ s u = ⟨none, Encodable.encode M', .wait, [], none⟩) ∨
    (∃ g M', exec N Δ u 256 (r4auto u (arrive u m)) = .fin g M' ∧
      coreRule N Δ s u = ⟨none, Encodable.encode M', .stop, [], some g⟩) := by
  unfold coreRule
  rw [hs]
  simp only
  rcases hx : exec N Δ u 256 (r4auto u (arrive u m)) with ⟨o, a, wf, M'⟩ | M' | ⟨g, M'⟩
  · left
    cases a with
    | wait => exact ⟨o, .wait, wf, M', rfl, Or.inl ⟨rfl, rfl⟩⟩
    | go p =>
      by_cases hp : p < u.degree
      · exact ⟨o, .go p, wf, M', rfl, Or.inr (Or.inl ⟨p, rfl, hp, by simp [hp]⟩)⟩
      · exact ⟨o, .go p, wf, M', rfl, Or.inr (Or.inr ⟨p, rfl, hp, by simp [hp]⟩)⟩
  · exact Or.inr (Or.inl ⟨M', rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨g, M', rfl, rfl⟩)

theorem arrive_dang1 (u : NView) (m : Mem) : (arrive u m).dang1 = m.dang1 := by
  unfold arrive; split <;> (try split) <;> rfl
theorem r4auto_map (u : NView) (m : Mem) : (r4auto u m).map = m.map := by
  unfold r4auto; split <;> rfl
theorem r4auto_stk (u : NView) (m : Mem) :
    (r4auto u m).stk = m.stk ∨ ∃ b, (r4auto u m).stk = [.r4go b, .r4fin] := by
  unfold r4auto; split
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl
theorem r4auto_id (u : NView) (m : Mem) (h : m.dang1 = false) : r4auto u m = m := by
  unfold r4auto; simp [h]

/-! ## The shape invariant on `MemReach` memories -/

/-- Invariant of a stored memory. -/
def SInv (m : Mem) : Prop :=
  HS m.stk ∧ TS m.stk ∧ BM m.stk ∧ (SFtop m.stk = true → m.trace = [] ∧ m.pending = none) ∧
  (m.map = [] → m.stk = [.ini0] ∧ m.dang1 = false)

theorem pre_shape (u : NView) (m : Mem) (h : SInv m) : ShI (r4auto u (arrive u m)) := by
  obtain ⟨h1, h2, h3, h4, _⟩ := h
  unfold r4auto
  split
  · simp [ShI, HS, TS, BM, SFtop, NST, isST, isBM, isRoute]
  · refine ⟨?_, ?_, ?_, fun hh => ?_⟩
    · rw [arrive_stk]; exact h1
    · rw [arrive_stk]; exact h2
    · rw [arrive_stk]; exact h3
    rw [arrive_stk] at hh
    rw [arrive_none u m (h4 hh).2]
    exact (h4 hh).1

theorem pre_map_ne (N Δ : ℕ) (u : NView) (m : Mem) (h : SInv m) :
    (resM (exec N Δ u 256 (r4auto u (arrive u m)))).map ≠ [] := by
  by_cases hm : m.map = []
  · obtain ⟨hs, hd⟩ := h.2.2.2.2 hm
    rw [r4auto_id u _ (by rw [arrive_dang1]; exact hd)]
    exact exec_ini0_ne N Δ u 255 _ (by rw [arrive_stk]; exact hs)
  · exact exec_map_ne N Δ u 256 _ (by rw [r4auto_map, arrive_map]; exact hm)

theorem memReach_SInv {N Δ : ℕ} {m : Mem} (hm : MemReach N Δ m) : SInv m := by
  induction hm with
  | init => simp [SInv, mem0, HS, TS, BM, SFtop, NST, isST, isBM, isRoute]
  | @step m m' s u _ hs hent hdeg hport hm' ih =>
    have hS := pre_shape u m ih
    have hR := exec_shape N Δ u 256 _ hS
    have hT := TokensProtocolTraceSound.exec_tp N Δ u 256 (r4auto u (arrive u m))
    have hpx : (r4auto u (arrive u m)).pending = none :=
      (TokensProtocolTraceSound.r4auto_tp u _).2.trans (TokensProtocolTraceSound.arrive_pending u m)
    have hne := pre_map_ne N Δ u m ih
    rcases coreRule_cases N Δ s u m hs with
      ⟨o, a, wf, M', hx, ⟨rfl, hc⟩ | ⟨p, rfl, hp, hc⟩ | ⟨p, rfl, hp, hc⟩⟩ | ⟨M', hx, hc⟩ |
        ⟨g, M', hx, hc⟩ <;>
      rw [hc] at hm' <;> simp only [Encodable.encodek, Option.some.injEq] at hm' <;> subst hm' <;>
      rw [hx] at hR hT hne <;> simp only [resM] at hne
    · obtain ⟨c1, c2, c3, c4⟩ := hR
      exact ⟨c1, c2, c3, fun hh => ⟨(c4 hh).1, hT.2.trans hpx⟩, fun hh => absurd hh hne⟩
    · obtain ⟨c1, c2, c3, c4⟩ := hR
      refine ⟨c1, c2, c3, fun hh => ?_, fun hh => absurd hh hne⟩
      have := (c4 hh).2
      simp at this
    · obtain ⟨c1, c2, c3, c4⟩ := hR
      refine ⟨c1, c2, c3, fun hh => ?_, fun hh => absurd hh hne⟩
      have := (c4 hh).2
      simp at this
    · obtain ⟨c1, c2, c3, c4⟩ := hR
      exact ⟨c1, c2, c3, fun hh => ⟨c4 hh, hT.2.trans hpx⟩, fun hh => absurd hh hne⟩
    · obtain ⟨c1, c2, c3, c4⟩ := hR
      exact ⟨c1, c2, c3, fun hh => ⟨c4 hh, hT.2.trans hpx⟩, fun hh => absurd hh hne⟩

/-- **The Suspend rank through one core step** (Alg. 1, Alg. 6, Lemma 12). -/
theorem coreRule_suspend_rank (N Δ s : ℕ) (u : NView) (m : Mem) (St : ℕ → Prop)
    (Cl Cl' : List ℕ → ℕ → Prop)
    (hm : MemReach N Δ m) (hs : Encodable.decode (α := Mem) s = some m)
    (hent : ∀ p, m.pending = some p → u.entry ≠ none)
    (h0 : m.map ≠ [] → ¬ St 0)
    (hend : ∀ x, m.map.length ≤ x → ¬ (m.map.length + 1 = N ∧ count0 m.map ≤ Δ) → St x)
    (hview : ∀ x, (∀ p, p < (nodeAt m.map x).deg → portTag m.map x p = 0 →
      0 < tok u (some p)) → Cl [] x)
    (hpath : (arrive u m).trace = [] → ∀ x,
      Cl ((pathSteps m.map m.map.length x).map Prod.fst) x → St (x + 1) → St x)
    (hskip : ∀ p ps x, u.degree ≤ p → (Cl (p :: ps) x ↔ Cl ps x))
    (hnext : ∀ ps x, Cl' ps x ↔
      (match (coreRule N Δ s u).act with
       | .go p => Cl (p :: ps) x
       | _ => Cl ps x))
    (m' : Mem)
    (hd : Encodable.decode (α := Mem) (coreRule N Δ s u).state = some m')
    (hmap : m'.map = m.map) :
    rankF St Cl' m'.stk ≤ rankF St Cl m.stk ∧
    ((coreRule N Δ s u).op = some (true, none) → m.stk.head? ≠ some Fr.vSr →
      m.stk.head? ≠ some Fr.wk1 → rankF St Cl' m'.stk < rankF St Cl m.stk) := by
  have hSI := memReach_SInv hm
  have hS := pre_shape u m hSI
  have hne := pre_map_ne N Δ u m hSI
  have hmap0 : (r4auto u (arrive u m)).map = m.map := by rw [r4auto_map, arrive_map]
  have htr0 : (r4auto u (arrive u m)).trace = (arrive u m).trace :=
    (TokensProtocolTraceSound.r4auto_tp u _).1
  by_cases hme : m.map = []
  · exfalso
    rcases coreRule_cases N Δ s u m hs with
      ⟨o, a, wf, M', hx, ⟨rfl, hc⟩ | ⟨p, rfl, hp, hc⟩ | ⟨p, rfl, hp, hc⟩⟩ | ⟨M', hx, hc⟩ |
        ⟨g, M', hx, hc⟩ <;>
      rw [hc] at hd <;> simp only [Encodable.encodek, Option.some.injEq] at hd <;> subst hd <;>
      rw [hx] at hne <;> simp only [resM] at hne <;> exact hne (hmap.trans hme)
  have hK0 : rankF St Cl (r4auto u (arrive u m)).stk ≤ rankF St Cl m.stk := by
    rcases r4auto_stk u (arrive u m) with h | ⟨b, h⟩
    · rw [h, arrive_stk]
    · rw [h, rk_plain _ _ _ _ rfl, rk_plain _ _ _ _ rfl, rk_nil]
      exact Nat.zero_le _
  have hE := exec_rank N Δ u St Cl m.map (arrive u m).trace hme (h0 hme) hend hview hpath 256
    _ _ hS hmap0 htr0 hK0
  have hnv : m.stk.head? ≠ some Fr.vSr → m.stk.head? ≠ some Fr.wk1 →
      Fr.vSr ∉ (r4auto u (arrive u m)).stk ∧ Fr.wk1 ∉ (r4auto u (arrive u m)).stk := by
    intro h1 h2
    have hnt := (memReach_SI hm).2.1
    rcases r4auto_stk u (arrive u m) with h | ⟨b, h⟩
    · rw [h, arrive_stk]
      rcases hq : m.stk with _ | ⟨g, l⟩
      · simp
      · rw [hq] at h1 h2 hnt
        simp only [List.mem_cons, not_or]
        exact ⟨⟨fun e => h1 (by rw [← e]; rfl), hnt.1⟩, ⟨fun e => h2 (by rw [← e]; rfl), hnt.2.1⟩⟩
    · rw [h]; simp
  rcases coreRule_cases N Δ s u m hs with
    ⟨o, a, wf, M', hx, ⟨rfl, hc⟩ | ⟨p, rfl, hp, hc⟩ | ⟨p, rfl, hp, hc⟩⟩ | ⟨M', hx, hc⟩ |
      ⟨g, M', hx, hc⟩ <;>
    rw [hc] at hd hnext ⊢ <;> simp only [Encodable.encodek, Option.some.injEq] at hd <;>
    subst hd <;> rw [hx] at hE <;> simp only [EQ] at hE <;> dsimp only at hnext ⊢
  · have hCl : Cl' = Cl := funext fun ps => funext fun x => propext (hnext ps x)
    subst hCl
    exact ⟨(hE hmap).1, fun ho h1 h2 => (hE hmap).2 ho (hnv h1 h2)⟩
  · have hCl : Cl' = shift (.go p) Cl := funext fun ps => funext fun x => propext (hnext ps x)
    subst hCl
    exact ⟨(hE hmap).1, fun ho h1 h2 => (hE hmap).2 ho (hnv h1 h2)⟩
  · have hCl : Cl' = shift (.go p) Cl := funext fun ps => funext fun x =>
      propext ((hnext ps x).trans (hskip p ps x (Nat.le_of_not_lt hp)).symm)
    subst hCl
    exact ⟨(hE hmap).1, fun ho h1 h2 => (hE hmap).2 ho (hnv h1 h2)⟩
  · have hCl : Cl' = Cl := funext fun ps => funext fun x => propext (hnext ps x)
    subst hCl
    exact ⟨hE hmap, fun ho => by cases ho⟩
  · have hCl : Cl' = Cl := funext fun ps => funext fun x => propext (hnext ps x)
    subst hCl
    exact ⟨hE hmap, fun ho => by cases ho⟩


end MobilityMatters.Survey.BlackHoleSearch.TokensLivelockSuspendExec
