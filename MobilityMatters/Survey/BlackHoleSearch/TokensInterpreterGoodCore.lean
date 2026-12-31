module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation

@[expose] public section

/-!
# Shared definitions of the two stack grammars of the Dobrev token interpreter (cleanup, hub #6431)

One copy of the declarations that `TokensInterpreterHalts` and `TokensInterpreterGoodIni` stated
word for word: the stop predicate `ExecStops`, `resMem`, the frame-shape predicates `IsC`, `IsT`,
`IsW`, `IsX`, `HomeCtx`, `RouteCtx`, and the frame groups `grp`. Both files re-export them under
their old names. The grammars `Ctx` and `Good` differ (`IsCi` below `cs0`–`cs2` in `GoodIni`), so
they and everything proved from them stay in the two files.
Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013) §3, pp. 32–37 (helper only).

| source | Lean name | status |
|---|---|---|
| helper (no survey claim) | `ExecStops`, `resMem`, `IsC`, `IsT`, `IsW`, `IsX`, `HomeCtx`, `RouteCtx`, `grp` | DEFINED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensInterpreterGoodCore
open MobilityMatters.Assemble.BlackHole
open TokenPlaces TokensProtocolImplementation

/-- `exec` reaches a non-control frame result from a nonempty stack within `fuel` frames. -/
def ExecStops (N Δ : ℕ) (v : NView) : ℕ → Mem → Prop
  | 0, _ => False
  | f + 1, m =>
    match m.stk with
    | [] => False
    | fr :: rest =>
      match step1 N Δ v { m with stk := rest } fr with
      | .ctl m' => ExecStops N Δ v f m'
      | _ => True

/-- The memory of a frame result. -/
def resMem : Res → Mem
  | .act _ _ _ m => m
  | .ctl m => m
  | .fin _ m => m

/-- Frames below a cautious step (`cs0`–`cs3`, or `cs3` and the return tail only in `GoodIni`). -/
def IsC (r : List Fr) : Prop :=
  (∃ x, r = [.ini1 x]) ∨ (∃ u l, r = [.exStart u l, .mainLoop]) ∨ (∃ j, r = [.bChk j, .mainLoop])

/-- The return tail pushed by `cs2` below Wake-Up. -/
def IsT (r : List Fr) : Prop := ∃ ps l c, r = .home :: .route ps :: .cs3 l :: c ∧ IsC c

/-- Frames below Wake-Up. -/
def IsW (r : List Fr) : Prop := IsT r ∨ r = [.r4fin]

/-- Frames below Grab-Token. -/
def IsX (r : List Fr) : Prop := IsW r ∨ (∃ w, r = [.r4wake w, .r4fin]) ∨ r = [.mainLoop]

/-- The stacks allowed below `home` (the walk back along the trace). In order: the return to the
link of a cautious step; Wake-Up; Grab-Token after Wake-Up; the next node of the main `scan`; the
suspension frames `sus0` and `sus3`; the next node of the `scan` made while suspended; the route
to the start of β; three shapes of Verify (`vH`, the route to `vOther`, `vH13`); and two of R4
(the route to `r4take`, and `r4grab`). -/
def HomeCtx (r : List Fr) : Prop :=
  (∃ ps l c, r = .route ps :: .cs3 l :: c ∧ IsC c) ∨
  (∃ w, r = .wk0 :: w ∧ IsW w) ∨
  (∃ w, r = .grab0 :: w ∧ IsW w) ∨
  (∃ x, r = [.scan x false false, .mainLoop]) ∨
  r = [.sus0, .mainLoop] ∨ r = [.sus3, .mainLoop] ∨
  (∃ x, r = [.scan x false true, .sus3, .mainLoop]) ∨
  (∃ ps, r = [.route ps, .exBeta, .mainLoop]) ∨
  r = [.vH, .exAfter, .mainLoop] ∨
  (∃ ps, r = [.route ps, .vOther, .home, .vH13, .exAfter, .mainLoop]) ∨
  r = [.vH13, .exAfter, .mainLoop] ∨
  (∃ ps w, r = [.route ps, .r4take, .home, .r4grab w, .r4fin]) ∨
  (∃ w, r = [.r4grab w, .r4fin])

/-- The stacks allowed below `route` (a walk along given ports). In order: the link of a cautious
step (`cs3`); the way home to Grab-Token after Wake-Up; the node of the main `scan`; the node of
the `scan` made while suspended; the start of β; `vLoop` and `vOther` of Verify; `r4take` of R4. -/
def RouteCtx (r : List Fr) : Prop :=
  (∃ l c, r = .cs3 l :: c ∧ IsC c) ∨
  (∃ w, r = .home :: .grab0 :: w ∧ IsW w) ∨
  (∃ x, r = [.scan x true false, .mainLoop]) ∨
  (∃ x, r = [.scan x true true, .sus3, .mainLoop]) ∨
  r = [.exBeta, .mainLoop] ∨
  r = [.vLoop, .exAfter, .mainLoop] ∨
  r = [.vOther, .home, .vH13, .exAfter, .mainLoop] ∨
  (∃ w, r = [.r4take, .home, .r4grab w, .r4fin])

/-- Frame groups (only to keep each preservation proof small). -/
def grp : Fr → ℕ
  | .home | .route _ => 0
  | .grab0 | .grab1 | .grab2 | .grab3 | .wk0 | .wk1 => 1
  | .cs0 _ _ | .cs1 _ _ | .cs2 _ _ | .cs3 _ | .scan _ _ _ | .ini0 | .ini1 _ | .mainLoop | .r4fin
  | .exStart _ _ | .bChk _ => 2
  | _ => 3

end MobilityMatters.Survey.BlackHoleSearch.TokensInterpreterGoodCore
