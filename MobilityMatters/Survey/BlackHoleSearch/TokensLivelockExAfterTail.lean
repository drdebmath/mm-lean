module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation
public import MobilityMatters.Survey.BlackHoleSearch.TokensPortsInv

@[expose] public section

/-!
# Dobrev et al. (2013), Lemma 13 (p. 43): after the port places freeze, an agent starts only finitely many new Verify continuations of Explore (`exAfter` pushed)

Piece of hub #3211 (`dobrev_explore_tail`, Lemmas 13–14, p. 43, TCS 472 (2013) 28–45
[Dobrev2013Tokens]), per agent; #3211 takes the maximum over the finitely many agents.

| Source | Lean name | Status |
|---|---|---|
| Lemma 13 (p. 43): after the port places freeze, an agent starts only finitely many new Verify continuations of Explore (`exAfter` pushed) | `dobrev_exAfter_tail_agent` | PROVED |
| (helper) stack shape, `k < |β|`, port bounds on every reachable memory | `XI`, `step1_xi`, `exec_good`, `rule_good`, `reach_xi` | PROVED |
| (helper) the potential `phi` does not increase after the freeze and drops at each new `exAfter` | `phi`, `step1_phi`, `step1_exAfter`, `step1_strict`, `step_phi` | PROVED |

Protocol `TokensProtocolImplementation.dobrevProtocol w` (hub #16 as repaired by #3112), native
semantics of `TokenPlaces.lean`. Standard axioms only.

## How the proof goes

`exAfter` enters the control stack only through `bGo j` with `j ≥ |β|` (Alg. 3 l. 16–17,
`step1_exAfter`). The potential `phi m` counts the candidate-test frames that can still reach
that branch without a new cautious step: `bGo j` with `|β| ≤ j` and `bChk j` with `|β| ≤ j + 1`
(on top of the stack only if the abort flag is clear), not counting frames below a pending
cautious step (`cs0`, `cs1`, `cs2`, R1 p. 32). On every reachable memory (`reach_xi`) the
invariant `XI` holds: below a frame that is not of a cautious step, a walk, Wake-Up, Grab-Token
or a β cycle there is no candidate-test frame; `cs0` sits right on `bChk`, `exStart` or `ini1`;
`k < |β|` and a checked step lies in β; the ports of cautious steps, of β and of the local map
are below `D` (this uses `TokensPortsInv.degree_two_le`). Under `XI`, every frame other than
`cs2` (the take of a cautious step) does not increase `phi` (`step1_phi`), and the `bGo`
branch that pushes `exAfter` decreases it (`step1_strict`). After the freeze (`hother`) the
take of `cs2` on a port would change a port place (`chosen_change`), so it is never performed:
from the freeze on, `phi` of agent `i` never increases and drops at each new `exAfter`
(`step_phi`); a non-increasing natural sequence is eventually constant (`eventually_const`), so
from some time on no step pushes `exAfter` anew. No assumption that Verify returns is used.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensLivelockExAfterTail
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

/-! ## Stack shape, numeric and port invariants -/

/-- The memory carried by a frame result. -/
def resM : Res → Mem
  | .act _ _ _ m => m
  | .ctl m => m
  | .fin _ m => m

/-- Frames that may sit above a candidate-test frame (`bGo`, `bChk`). -/
def AboveFr : Fr → Bool
  | .cs0 _ _ | .cs1 _ _ | .cs2 _ _ | .cs3 _ | .home | .route _ | .wk0 | .wk1
  | .grab0 | .grab1 | .grab2 | .grab3 | .cyc _ _ _ | .bWait _ => true
  | _ => false

/-- The frames of a candidate test that can lead to `exAfter` (Alg. 3 l. 4–17). -/
def IsB : Fr → Bool
  | .bGo _ _ | .bChk _ => true
  | _ => false

/-- The frames of a cautious step before its token is taken back (R1, p. 32). -/
def Blk : Fr → Bool
  | .cs0 _ _ | .cs1 _ _ | .cs2 _ _ => true
  | _ => false

/-- Whether a frame is a `cs0` cautious-step frame, with any port and initialisation flag. Returns `true` exactly for `.cs0 _ _` and `false` for every other frame. -/
def IsCs0 : Fr → Bool
  | .cs0 _ _ => true
  | _ => false

/-- The frame right below `cs0`. -/
def CsNext : List Fr → Bool
  | .bChk _ :: _ => true
  | .exStart _ _ :: _ => true
  | .ini1 _ :: _ => true
  | _ => false

/-- No candidate-test frame in a list. -/
def NoB (R : List Fr) : Prop := ∀ G ∈ R, IsB G = false

/-- The empty frame list has no candidate-test frame: `NoB []` holds vacuously, since there is no member `G` for which `IsB G = false` could fail. -/
@[simp] theorem noB_nil : NoB [] := fun _ h => absurd h List.not_mem_nil
/-- Decomposition of `NoB` at the head of a list: `NoB (F :: R)` holds exactly when the head `F` is not a candidate-test frame (`IsB F = false`) and the tail `R` itself has no candidate-test frame. -/
@[simp] theorem noB_cons (F : Fr) (R : List Fr) : NoB (F :: R) ↔ IsB F = false ∧ NoB R := by
  simp [NoB]

/-- Stack shape: below a frame that is not in `AboveFr` there is no candidate-test frame, and
`cs0` sits right on `bChk`, `exStart` or `ini1`. -/
def Sh : List Fr → Prop
  | [] => True
  | F :: R => (AboveFr F = true ∨ NoB R) ∧ (IsCs0 F = true → CsNext R = true) ∧ Sh R

/-- Numeric facts of a candidate test: `k < |β|`, and a checked step is a step of β. -/
def NIF (n k : ℕ) : Fr → Prop
  | .bGo _ _ => k < n
  | .bChk j => k < n ∧ j < n
  | _ => True

/-- Ports of cautious steps are below the port bound. -/
def PortOK (D : ℕ) : Fr → Prop
  | .cs0 l _ | .cs1 l _ | .cs2 l _ | .exStart _ l => l < D
  | _ => True

/-- The numeric invariant for a frame list relative to a bound `n` (in use, `|β|`) and an index `k`: every frame `G` in `R` satisfies `NIF n k G`, so a `bGo` frame requires `k < n`, a `bChk j` frame requires `k < n` and `j < n`, and every other frame is unconstrained. -/
def NIR (n k : ℕ) (R : List Fr) : Prop := ∀ G ∈ R, NIF n k G

/-- The empty frame list satisfies `NIR n k []` vacuously for any `n` and `k`, since there is no member frame to check against `NIF n k`. -/
@[simp] theorem nir_nil (n k : ℕ) : NIR n k [] := fun _ h => absurd h List.not_mem_nil
/-- Decomposition of `NIR n k` at the head of a list: `NIR n k (F :: R)` holds exactly when the head satisfies `NIF n k F` and the tail satisfies `NIR n k R`. -/
@[simp] theorem nir_cons (n k : ℕ) (F : Fr) (R : List Fr) :
    NIR n k (F :: R) ↔ NIF n k F ∧ NIR n k R := by
  simp [NIR]

/-- The port-bound predicate for a frame list relative to the port bound `D`: every frame `G` in `R` satisfies `PortOK D G`, so the port of a `cs0`, `cs1` or `cs2` frame and the port carried by an `exStart` frame are below `D`, and every other frame is unconstrained. -/
def PS (D : ℕ) (R : List Fr) : Prop := ∀ G ∈ R, PortOK D G

/-- The empty frame list satisfies `PS D []` vacuously for any port bound `D`, since there is no member frame to check against `PortOK D`. -/
@[simp] theorem ps_nil (D : ℕ) : PS D [] := fun _ h => absurd h List.not_mem_nil
/-- Decomposition of `PS D` at the head of a list: `PS D (F :: R)` holds exactly when the head satisfies `PortOK D F` and the tail satisfies `PS D R`. -/
@[simp] theorem ps_cons (D : ℕ) (F : Fr) (R : List Fr) :
    PS D (F :: R) ↔ PortOK D F ∧ PS D R := by
  simp [PS]

/-- Whether a local-map node record `nd` respects the port bound `D`: its degree satisfies `nd.deg ≤ D` and both components of `nd.par.2` are below `D`. -/
def NodeOK (D : ℕ) (nd : NodeRec) : Prop := nd.deg ≤ D ∧ nd.par.2.1 < D ∧ nd.par.2.2 < D

/-- Whether every node record `nd` occurring in the local map `mp` satisfies `NodeOK D nd` for the port bound `D`. -/
def MapOK (D : ℕ) (mp : List NodeRec) : Prop := ∀ nd ∈ mp, NodeOK D nd

/-- Whether every step pair `s` in `b` has its first component below the port bound `D` (`s.1 < D`); the second component is not constrained by this predicate. -/
def BetaOK (D : ℕ) (b : List (ℕ × ℕ)) : Prop := ∀ s ∈ b, s.1 < D

/-- The port-bound invariant of a memory `m` relative to the bound `D`: every node record
in `m.map` satisfies `NodeOK D`, the two `ex` ports `m.ex.l1` and `m.ex.l2` are below `D`,
`m.ex.dv ≤ D`, and every step of `m.ex.beta` has first component below `D` (`BetaOK D`). -/
def PM (D : ℕ) (m : Mem) : Prop :=
  MapOK D m.map ∧ m.ex.l1 < D ∧ m.ex.l2 < D ∧ m.ex.dv ≤ D ∧ BetaOK D m.ex.beta

/-- **The invariant** of a decoded agent memory. -/
def XI (D : ℕ) (m : Mem) : Prop :=
  Sh m.stk ∧ NIR m.ex.beta.length m.ex.k m.stk ∧ PM D m ∧ PS D m.stk

/-! ## The potential: armed candidate-test frames not behind a pending cautious step -/

/-- Whether a frame is armed unconditionally for the bound `n`: a `bGo j _` frame contributes
`1` when `n ≤ j` and a `bChk j` frame contributes `1` when `n ≤ j + 1`; every other frame
contributes `0`. No abort flag is consulted. -/
def armR (n : ℕ) : Fr → ℕ
  | .bGo j _ => if n ≤ j then 1 else 0
  | .bChk j => if n ≤ j + 1 then 1 else 0
  | _ => 0

/-- Whether a frame is armed for the bound `n` under the abort flag `ab`: a `bGo j _` frame
contributes `1` when `n ≤ j`, and a `bChk j` frame contributes `1` when `n ≤ j + 1` and
`ab = false`; every other frame contributes `0`. -/
def armT (n : ℕ) (ab : Bool) : Fr → ℕ
  | .bGo j _ => if n ≤ j then 1 else 0
  | .bChk j => if n ≤ j + 1 ∧ ab = false then 1 else 0
  | _ => 0

/-- The unconditional potential of a frame list for the bound `n`: scanning from the head,
add `armR n F` for each frame `F` until the first blocked frame (`Blk F = true`, a cautious-step
frame `cs0`, `cs1` or `cs2`), where the scan stops: the blocked frame and every frame after it
add nothing, while the arms already added from earlier frames are kept; the empty list has
potential `0`. -/
def phiR (n : ℕ) : List Fr → ℕ
  | [] => 0
  | F :: R => if Blk F = true then 0 else armR n F + phiR n R

/-- The abort-aware potential of a frame list for the bound `n` and abort flag `ab`: like
`phiR`, except that only the head frame is counted with `armT n ab` (so its `bChk` case also
requires `ab = false`), and the tail is counted with the unconditional `phiR`. A blocked head
frame (`Blk F = true`) makes the whole potential `0`; the empty list has potential `0`. -/
def phiT (n : ℕ) (ab : Bool) : List Fr → ℕ
  | [] => 0
  | F :: R => if Blk F = true then 0 else armT n ab F + phiR n R

/-- Number of candidate-test frames that can still push `exAfter` without a new cautious step. -/
def phi (m : Mem) : ℕ := phiT m.ex.beta.length m.abort m.stk

/-- The abort-aware potential of the empty frame list is `0`, for any bound `n` and abort
flag `ab`. -/
@[simp] theorem phiT_nil (n : ℕ) (ab : Bool) : phiT n ab [] = 0 := rfl
/-- Unfolding `phiT` at the head of a list: if the head `F` is blocked (`Blk F = true`) the
potential is `0`, otherwise it is `armT n ab F + phiR n R`, with the tail counted
unconditionally. -/
@[simp] theorem phiT_cons (n : ℕ) (ab : Bool) (F : Fr) (R : List Fr) :
    phiT n ab (F :: R) = if Blk F = true then 0 else armT n ab F + phiR n R := rfl
/-- The unconditional potential of the empty frame list is `0`, for any bound `n`. -/
@[simp] theorem phiR_nil (n : ℕ) : phiR n [] = 0 := rfl
/-- Unfolding `phiR` at the head of a list: if the head `F` is blocked (`Blk F = true`) the
potential is `0`, otherwise it is `armR n F + phiR n R`. -/
@[simp] theorem phiR_cons (n : ℕ) (F : Fr) (R : List Fr) :
    phiR n (F :: R) = if Blk F = true then 0 else armR n F + phiR n R := rfl

/-- The abort-aware arming of a frame never exceeds its unconditional arming: the two agree
except that a `bChk` frame counts in `armT` only when `ab = false`. -/
theorem armT_le (n : ℕ) (ab : Bool) (F : Fr) : armT n ab F ≤ armR n F := by
  cases F <;> simp only [armT, armR] <;> (try split_ifs) <;> omega

/-- The abort-aware potential of a frame list never exceeds its unconditional potential:
the heads differ only by the extra `ab = false` requirement in `armT`, and the tails are
counted identically by `phiR`; a blocked head makes both potentials `0`. -/
theorem phiT_le_phiR (n : ℕ) (ab : Bool) (R : List Fr) : phiT n ab R ≤ phiR n R := by
  cases R with
  | nil => simp
  | cons F R =>
    simp only [phiT_cons, phiR_cons]
    split_ifs
    · exact le_rfl
    · have := armT_le n ab F; omega

/-- If a frame list contains no candidate-test frame (`NoB R`, i.e. no `bGo` or `bChk`
frame), its unconditional potential is `0` for any bound `n`: every unblocked head contributes
`0` through `armR`, a blocked head gives `0`, and the tail vanishes by induction. -/
theorem phiR_noB (n : ℕ) : ∀ (R : List Fr), NoB R → phiR n R = 0
  | [], _ => rfl
  | F :: R, h => by
    have hF := ((noB_cons F R).1 h).1
    have hR := phiR_noB n R ((noB_cons F R).1 h).2
    simp only [phiR_cons, hR]
    split_ifs
    · rfl
    · cases F <;> simp_all [armR, IsB]

/-- If a frame list `R` contains no candidate-test frame (`NoB R`, i.e. no `bGo` or `bChk` frame), its abort-aware potential `phiT n ab R` is `0` for any bound `n` and abort flag `ab`. The proof squeezes `phiT` between `0` and the unconditional potential `phiR n R`, which `phiR_noB` already shows is `0` under `NoB R`. -/
theorem phiT_noB (n : ℕ) (ab : Bool) (R : List Fr) (h : NoB R) :
    phiT n ab R = 0 := by
  have := phiT_le_phiR n ab R
  rw [phiR_noB n R h] at this
  omega

/-! ## Port bounds of the map and of β -/

/-- Looking up index `x` in a list `l` with `List.getD` and default `d` either lands inside the list, so the result is a member of `l`, or it falls back to `d`. This is the only way `getD` can behave, for any type `α`, list, index and default. -/
theorem getD_mem_or {α : Type*} (l : List α) (x : ℕ) (d : α) : l.getD x d ∈ l ∨ l.getD x d = d := by
  induction l generalizing x with
  | nil => right; simp
  | cons a l ih =>
    cases x with
    | zero => left; simp
    | succ x =>
      simp only [List.getD_cons_succ]
      rcases ih x with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr h

/-- Reading the record at index `x` from a local map `mp` whose entries all satisfy `NodeOK D` (degree at most `D`, both parent port components below `D`) yields a record satisfying `NodeOK D`, provided `0 < D`. An in-range read returns an entry covered by `h`; an out-of-range read returns `default`, whose degree `0` and parent `(0, 0, 0)` satisfy the bounds because `D` is positive. -/
theorem nodeAt_ok {D : ℕ} (hD : 0 < D) (mp : List NodeRec) (h : ∀ nd ∈ mp, NodeOK D nd)
    (x : ℕ) : NodeOK D (nodeAt mp x) := by
  unfold nodeAt
  rcases getD_mem_or mp x default with hx | hx
  · exact h _ hx
  · rw [hx]; exact ⟨Nat.zero_le _, hD, hD⟩

/-- Replacing port `p` of node `x` in a local map `mp` whose entries all satisfy `NodeOK D` by `val` preserves `NodeOK D` for every entry of the result, provided `0 < D`. Entries other than the one at `x` are unchanged, and the entry at `x` is `nodeAt mp x` with only its port list replaced, so its degree and parent triple — the fields `NodeOK` checks — are unchanged. -/
theorem setPort_ok {D : ℕ} (hD : 0 < D) (mp : List NodeRec) (h : ∀ nd ∈ mp, NodeOK D nd)
    (x p : ℕ) (val : ℕ × ℕ × ℕ) : ∀ nd ∈ setPort mp x p val, NodeOK D nd := by
  intro nd hnd
  unfold setPort at hnd
  rcases List.mem_or_eq_of_mem_set hnd with h1 | h1
  · exact h nd h1
  · subst h1; exact nodeAt_ok hD mp h x

/-- Every step of the safe-tree path `pathSteps mp f x` (fuel `f`, target `x`) has both port components below the bound `D`, provided `0 < D` and every entry of `mp` satisfies `NodeOK D`. Each appended step is the parent pair `(par.2.1, par.2.2)` of a record read through `nodeAt`, whose components `NodeOK D` bounds by `D`. -/
theorem pathSteps_ok {D : ℕ} (hD : 0 < D) (mp : List NodeRec) (h : ∀ nd ∈ mp, NodeOK D nd) :
    ∀ f x, ∀ s ∈ pathSteps mp f x, s.1 < D ∧ s.2 < D
  | 0, x => by simp [pathSteps]
  | f + 1, x => by
    simp only [pathSteps]
    split
    · simp
    · intro s hs
      rcases List.mem_append.1 hs with hs | hs
      · exact pathSteps_ok hD mp h f _ s hs
      · simp only [List.mem_singleton] at hs
        subst hs
        have := nodeAt_ok hD mp h x
        exact ⟨this.2.1, this.2.2⟩

/-- Every step of `mkBeta mp prim e u l1 l2 w` has first component below `D`, provided `0 < D`, every entry of `mp` satisfies `NodeOK D`, and `prim`, `e` and `l1` are below `D`. The three singleton steps contribute `e`, `l1` and `prim`; the `pathSteps` parts contribute steps whose first (or, after the reversal and swap, second) components are bounded by `pathSteps_ok`. The remaining arguments `u`, `l2` and `w` need no separate bound. -/
theorem mkBeta_ok {D : ℕ} (hD : 0 < D) (mp : List NodeRec) (h : ∀ nd ∈ mp, NodeOK D nd)
    (prim e u l1 l2 w : ℕ) (hp : prim < D) (he : e < D) (hl : l1 < D) :
    ∀ s ∈ mkBeta mp prim e u l1 l2 w, s.1 < D := by
  intro s hs
  have hu := pathSteps_ok hD mp h mp.length u
  have hw := pathSteps_ok hD mp h mp.length w
  simp only [mkBeta, List.mem_append, List.mem_singleton, List.mem_map, List.mem_reverse] at hs
  rcases hs with (((hs | hs) | hs) | hs) | hs
  · subst hs; exact he
  · exact (hu s hs).1
  · subst hs; exact hl
  · obtain ⟨t, ht, rfl⟩ := hs; exact (hw t ht).2
  · subst hs; exact hp

/-- The length of `mkBeta mp prim e u l1 l2 w` is the length of `pathSteps mp mp.length u`, plus the length of `pathSteps mp mp.length w`, plus `3` — one for each of the three singleton steps `[(e, prim)]`, `[(l1, l2)]` and `[(prim, e)]` in its definition. Reversing and swapping the `w` path does not change its length. -/
theorem mkBeta_length (mp : List NodeRec) (prim e u l1 l2 w : ℕ) :
    (mkBeta mp prim e u l1 l2 w).length =
      (pathSteps mp mp.length u).length + (pathSteps mp mp.length w).length + 3 := by
  simp [mkBeta]; omega

/-- Recording a newly discovered node with `addNode m` preserves the map part of the port-bound invariant `PM D m`: the resulting map satisfies `MapOK D`. The old entries go through `setPort`, preserving `NodeOK D` by `setPort_ok`, and the appended record has degree `m.ex.dv ≤ D` and parent `(m.ex.u, m.ex.l1, m.ex.l2)`, whose port components `m.ex.l1` and `m.ex.l2` are below `D` by `PM D m`. Requires `0 < D`. -/
theorem addNode_ok {D : ℕ} (hD : 0 < D) (m : Mem) (h : PM D m) :
    MapOK D (addNode m).map := by
  intro nd hnd
  simp only [addNode, List.mem_append, List.mem_singleton] at hnd
  rcases hnd with hnd | hnd
  · exact setPort_ok hD m.map h.1 _ _ _ nd hnd
  · subst hnd; exact ⟨h.2.2.2.1, h.2.1, h.2.2.1⟩

/-- Marking an edge quasi-safe with `addQuasi m` preserves the map part of the port-bound invariant `PM D m`: the resulting map satisfies `MapOK D`. Both directions are written with `setPort` (the second on the map produced by the first), and `setPort_ok` preserves `NodeOK D` at each update. Requires `0 < D`. -/
theorem addQuasi_ok {D : ℕ} (hD : 0 < D) (m : Mem) (h : PM D m) :
    MapOK D (addQuasi m).map := by
  simp only [addQuasi]
  exact setPort_ok hD _ (setPort_ok hD m.map h.1 _ _ _) _ _ _

/-- Resetting a local map `mp` with `resetMap` preserves `MapOK D`, provided `0 < D` and every entry of `mp` satisfies `NodeOK D`. The empty map stays empty; otherwise only the first entry's degree is kept, its ports and parent triple are cleared to zeros, and `0 < D` makes the cleared parent components satisfy `NodeOK D`. -/
theorem resetMap_ok {D : ℕ} (hD : 0 < D) (mp : List NodeRec) (h : MapOK D mp) :
    MapOK D (resetMap mp) := by
  unfold MapOK at h ⊢
  cases mp with
  | nil => simp [resetMap]
  | cons a l =>
    simp only [resetMap, List.mem_singleton]
    rintro nd rfl
    exact ⟨(h a List.mem_cons_self).1, hD, hD⟩

/-- `addNode` leaves the control stack of a memory unchanged: it only rewrites the local map, appending a record for a newly discovered node. -/
@[simp] theorem addNode_stk (m : Mem) : (addNode m).stk = m.stk := rfl
/-- `addNode` leaves the Explore registers `ex` of a memory unchanged: it only rewrites the local map, using `m.ex` to build the appended record. -/
@[simp] theorem addNode_ex (m : Mem) : (addNode m).ex = m.ex := rfl
@[simp] theorem addNode_abort (m : Mem) : (addNode m).abort = m.abort := rfl
@[simp] theorem addQuasi_stk (m : Mem) : (addQuasi m).stk = m.stk := rfl
@[simp] theorem addQuasi_ex (m : Mem) : (addQuasi m).ex = m.ex := rfl
@[simp] theorem addQuasi_abort (m : Mem) : (addQuasi m).abort = m.abort := rfl


/-! ## One frame -/

/-- One `step1` step preserves the stack-shape predicate `Sh`: given `hM : M.stk = F :: R` and `h : Sh M.stk`, the stack of the result memory `resM (step1 N Δ v { M with stk := R } F)` — the step applied with the head frame `F` popped, leaving `R` — again satisfies `Sh`. -/
theorem step1_sh (N Δ : ℕ) (v : NView) (M : Mem) (F : Fr) (R : List Fr) (hM : M.stk = F :: R)
    (h : Sh M.stk) : Sh (resM (step1 N Δ v { M with stk := R } F)).stk := by
  rw [hM] at h
  cases F <;> simp only [step1] <;> (repeat' split) <;>
    simp_all [resM, push, Sh, AboveFr, IsB, IsCs0, CsNext]

/-- One `step1` step preserves the numeric invariant `NIR`: given `hM : M.stk = F :: R`, `hs : Sh M.stk` and `h : NIR M.ex.beta.length M.ex.k M.stk`, the result memory `resM (step1 N Δ v { M with stk := R } F)` satisfies `NIR` for its own `ex.beta.length`, `ex.k` and stack. -/
theorem step1_ni (N Δ : ℕ) (v : NView) (M : Mem) (F : Fr) (R : List Fr) (hM : M.stk = F :: R)
    (hs : Sh M.stk) (h : NIR M.ex.beta.length M.ex.k M.stk) :
    NIR (resM (step1 N Δ v { M with stk := R } F)).ex.beta.length
      (resM (step1 N Δ v { M with stk := R } F)).ex.k
      (resM (step1 N Δ v { M with stk := R } F)).stk := by
  rw [hM] at hs h
  cases F
  case exBeta =>
    simp only [Sh, AboveFr, IsCs0, Bool.false_eq_true, false_or, false_implies, true_and] at hs
    have hR : ∀ G ∈ R, NIF 0 0 G ∨ IsB G = false := fun G hG => Or.inr (hs.1 G hG)
    simp only [step1, resM, push, List.cons_append, List.nil_append, nir_cons, NIF,
      mkBeta_length]
    refine ⟨by omega, fun G hG => ?_⟩
    have := hs.1 G hG
    cases G <;> simp_all [NIF, IsB]
  all_goals (simp only [step1]; (repeat' split) <;>
    simp_all [resM, push, Sh, AboveFr, IsCs0, NIF])

/-- One `step1` step preserves the port-bound invariants: given `2 ≤ D`, `v.degree ≤ D` and `entryN v < D`, `hM : M.stk = F :: R`, `hm : PM D M` and `hp : PS D M.stk`, the result memory `resM (step1 N Δ v { M with stk := R } F)` satisfies both `PM D` and `PS D` on its stack. -/
theorem step1_pm (N Δ D : ℕ) (v : NView) (hD : 2 ≤ D) (hvd : v.degree ≤ D) (hve : entryN v < D)
    (M : Mem) (F : Fr) (R : List Fr) (hM : M.stk = F :: R) (hm : PM D M) (hp : PS D M.stk) :
    PM D (resM (step1 N Δ v { M with stk := R } F)) ∧
      PS D (resM (step1 N Δ v { M with stk := R } F)).stk := by
  rw [hM, ps_cons] at hp
  obtain ⟨hpF, hpR⟩ := hp
  have hD0 : 0 < D := by omega
  have hm' := hm
  obtain ⟨hm1, hm2, hm3, hm4, hm5⟩ := hm'
  cases F
  case scan x here prog =>
    simp only [step1]
    split
    · (repeat' split) <;> simp_all [resM, push, PM, PortOK]
    · split
      · rename_i p hf
        have hp : p < D := by
          have := List.mem_range.1 (List.mem_of_find?_eq_some hf)
          have := (nodeAt_ok hD0 M.map hm.1 x).1
          omega
        split <;> simp_all [resM, push, PM, PortOK]
      · simp_all [resM, push, PM, PortOK]
  case ini0 =>
    simp only [step1]
    (repeat' split) <;> simp_all [resM, push, PM, PortOK, MapOK, NodeOK] <;> omega
  case exCand =>
    have hA := addNode_ok hD0 { M with stk := R } hm
    simp only [step1]
    split <;> simp_all [resM, push, PM, PortOK]
  case exAfter =>
    have hQ := addQuasi_ok hD0 { M with stk := R } hm
    simp only [step1]
    split <;> simp_all [resM, push, PM, PortOK]
  case r4fin =>
    have hRs := resetMap_ok hD0 M.map hm.1
    simp_all [step1, resM, PM, PortOK]
  case exBeta =>
    have hB := mkBeta_ok hD0 M.map hm.1 (primP { M with stk := R }) (entryN v) M.ex.u M.ex.l1
      M.ex.l2 M.ex.w (by unfold primP; split <;> omega) hve hm.2.1
    simp only [step1, resM, push, PM, List.cons_append, List.nil_append, ps_cons]
    exact ⟨⟨hm1, hm2, hm3, hm4, hB⟩, trivial, hpR⟩
  case bGo j lp =>
    have hget : (M.ex.beta.getD j (0, 0)).1 < D := by
      rcases getD_mem_or M.ex.beta j (0, 0) with h1 | h1
      · exact hm5 _ h1
      · rw [h1]; exact hD0
    simp only [step1]
    (repeat' split) <;> simp_all [resM, push, PM, PortOK]
  all_goals (simp only [step1]; (repeat' split) <;> simp_all [resM, push, PM, PortOK])

/-- One `step1` step preserves the full invariant `XI`: given `2 ≤ D`, `v.degree ≤ D`, `entryN v < D`, `hM : M.stk = F :: R` and `h : XI D M`, the result memory `resM (step1 N Δ v { M with stk := R } F)` satisfies `XI D`. Combines `step1_sh`, `step1_ni` and `step1_pm`. -/
theorem step1_xi (N Δ D : ℕ) (v : NView) (hD : 2 ≤ D) (hvd : v.degree ≤ D) (hve : entryN v < D)
    (M : Mem) (F : Fr) (R : List Fr) (hM : M.stk = F :: R) (h : XI D M) :
    XI D (resM (step1 N Δ v { M with stk := R } F)) := by
  obtain ⟨hs, hn, hm, hp⟩ := h
  have hpm := step1_pm N Δ D v hD hvd hve M F R hM hm hp
  exact ⟨step1_sh N Δ v M F R hM hs, step1_ni N Δ v M F R hM hs hn, hpm.1, hpm.2⟩

/-- **One frame does not increase the potential**, except the take of a cautious step (`cs2`). -/
theorem step1_phi (N Δ : ℕ) (v : NView) (M : Mem) (F : Fr) (R : List Fr) (hM : M.stk = F :: R)
    (hs : Sh M.stk) (h : NIR M.ex.beta.length M.ex.k M.stk) (hF : ∀ l ini, F ≠ .cs2 l ini) :
    phi (resM (step1 N Δ v { M with stk := R } F)) ≤ phi M := by
  unfold phi
  rw [hM] at hs h ⊢
  cases F
  case cs2 l ini => exact absurd rfl (hF l ini)
  case cs0 l ini =>
    simp only [Sh, IsCs0, AboveFr, true_or, true_and, forall_const] at hs
    obtain ⟨hc, hsR⟩ := hs
    simp only [step1]
    split
    · simp [resM, push, Blk]
    · split
      · simp only [resM, phiT_cons, Blk, ite_true]
        rcases R with _ | ⟨G, R'⟩
        · simp
        · simp only [Sh] at hsR
          cases G <;> simp_all [CsNext, AboveFr, IsCs0, armT, Blk, phiR_noB]
      · simp [resM, push, Blk]
  all_goals (simp only [step1]; (repeat' split) <;>
    simp_all [resM, push, armT, armR, Blk, Sh, AboveFr, IsB, IsCs0, NIF, phiR_noB, phiT_noB,
      mkBeta_length] <;>
    first
      | exact phiT_le_phiR _ _ _
      | omega
      | (split_ifs <;> omega))

/-- `exAfter` enters the stack only through `bGo j` with `j ≥ |β|` (Alg. 3 l. 16–17). -/
theorem step1_exAfter (N Δ : ℕ) (v : NView) (M : Mem) (F : Fr) (R : List Fr)
    (hx : Fr.exAfter ∉ F :: R) (hy : Fr.exAfter ∈ (resM (step1 N Δ v { M with stk := R } F)).stk) :
    ∃ j lp, F = .bGo j lp ∧ M.ex.beta.length ≤ j := by
  cases F <;> simp only [step1] at hy <;> (repeat' split at hy) <;> simp_all [resM, push]

/-- A `bGo j lp` step at or past the end of `β` strictly decreases the potential `phi`: given `hM : M.stk = .bGo j lp :: R` and `hn : M.ex.beta.length ≤ j`, `phi (resM (step1 N Δ v { M with stk := R } (.bGo j lp))) < phi M`. -/
theorem step1_strict (N Δ : ℕ) (v : NView) (M : Mem) (j lp : ℕ) (R : List Fr)
    (hM : M.stk = .bGo j lp :: R) (hn : M.ex.beta.length ≤ j) :
    phi (resM (step1 N Δ v { M with stk := R } (.bGo j lp))) < phi M := by
  unfold phi
  rw [hM]
  simp [step1, hn, resM, push, armT, armR, Blk]

/-! ## The frame interpreter, the core rule, the guarded rule -/

/-- A token operation on a port. -/
def PortOp (D : ℕ) : Res → Prop
  | .act (some (_, some l)) _ _ _ => l < D
  | _ => False

/-- A result satisfying `PortOp D` is an atomic action whose port option carries a port below `D`: from `h : PortOp D (.act o a wf m)` it follows that `o = some (bb, some l)` for some `bb` and `l` with `l < D`. The action `a`, the write list `wf` and the memory `m` are unconstrained. -/
theorem portOp_act {D : ℕ} {o : Option (Bool × Option ℕ)} {a : GAct} {wf : List (Option ℕ)}
    {m : Mem} (h : PortOp D (.act o a wf m)) : ∃ bb l, l < D ∧ o = some (bb, some l) := by
  rcases o with _ | ⟨bb, _ | l⟩
  · simp [PortOp] at h
  · simp [PortOp] at h
  · exact ⟨bb, l, h, rfl⟩

/-- Whether a result `r` from memory `m` is good for the bound `D`: the result memory `resM r` satisfies the invariant `XI D`, and either `r` is a port operation (`PortOp D r`), or the potential does not rise, `phi (resM r) ≤ phi m`, and it strictly drops whenever `Fr.exAfter` newly enters the stack, i.e. `Fr.exAfter ∉ m.stk → Fr.exAfter ∈ (resM r).stk → phi (resM r) < phi m`. -/
def Good (D : ℕ) (m : Mem) (r : Res) : Prop :=
  XI D (resM r) ∧ (PortOp D r ∨ (phi (resM r) ≤ phi m ∧
    (Fr.exAfter ∉ m.stk → Fr.exAfter ∈ (resM r).stk → phi (resM r) < phi m)))

/-- The identity result is good: if `h : XI D m` and `hr : resM r = m`, then `Good D m r`. The potential comparison is reflexive, and the strict-drop clause is vacuous since `Fr.exAfter ∈ (resM r).stk` and `Fr.exAfter ∉ m.stk` cannot both hold when `resM r = m`. -/
theorem good_refl (D : ℕ) (m : Mem) (h : XI D m) (r : Res) (hr : resM r = m) : Good D m r := by
  rw [Good, hr]; exact ⟨h, Or.inr ⟨le_rfl, fun h1 h2 => absurd h2 h1⟩⟩

/-- Goodness composes along a control continuation: if `h1 : Good D m (.ctl m')` and `h2 : Good D m' r`, then `Good D m r`. The `PortOp` alternative of `h2` is inherited, and in the potential case the non-increases chain and a strict drop at either step gives a strict drop from `m` to `r` when `Fr.exAfter` newly enters. -/
theorem good_trans {D : ℕ} {m m' : Mem} {r : Res} (h1 : Good D m (.ctl m')) (h2 : Good D m' r) :
    Good D m r := by
  obtain ⟨-, hp1⟩ := h1
  rcases hp1 with hp1 | ⟨hle1, hs1⟩
  · exact absurd hp1 (by simp [PortOp])
  obtain ⟨hX, hp2⟩ := h2
  refine ⟨hX, ?_⟩
  rcases hp2 with hp2 | ⟨hle2, hs2⟩
  · exact Or.inl hp2
  refine Or.inr ⟨le_trans hle2 hle1, fun hx hy => ?_⟩
  by_cases hm' : Fr.exAfter ∈ m'.stk
  · exact lt_of_le_of_lt hle2 (hs1 hx hm')
  · exact lt_of_lt_of_le (hs2 hm' hy) hle1

/-- One frame step from an invariant memory is good: given `2 ≤ D`, `v.degree ≤ D`, `entryN v < D`, `hst : m.stk = fr :: rest` and `h : XI D m`, `Good D m (step1 N Δ v { m with stk := rest } fr)` holds. A `cs2` frame gives the `PortOp` alternative from its port bound in `PS`; every other frame gives the potential alternative via `step1_phi` and `step1_strict`. -/
theorem frame_good (N Δ D : ℕ) (v : NView) (hD : 2 ≤ D) (hvd : v.degree ≤ D)
    (hve : entryN v < D) (m : Mem) (fr : Fr) (rest : List Fr) (hst : m.stk = fr :: rest)
    (h : XI D m) : Good D m (step1 N Δ v { m with stk := rest } fr) := by
  refine ⟨step1_xi N Δ D v hD hvd hve m fr rest hst h, ?_⟩
  by_cases hc : ∃ l ini, fr = .cs2 l ini
  · obtain ⟨l, ini, rfl⟩ := hc
    left
    have hp := h.2.2.2
    rw [hst, ps_cons] at hp
    have hl : l < D := hp.1
    simp [step1, PortOp, hl]
  · push Not at hc
    right
    refine ⟨step1_phi N Δ v m fr rest hst h.1 h.2.1 hc, fun hx hy => ?_⟩
    rw [hst] at hx
    obtain ⟨j, lp, rfl, hn⟩ := step1_exAfter N Δ v m fr rest hx hy
    exact step1_strict N Δ v m j lp rest hst hn

/-- Running control frames preserves goodness: for every fuel `f` and memory `m` with `h : XI D m`, `Good D m (exec N Δ v f m)` holds, given `2 ≤ D`, `v.degree ≤ D` and `entryN v < D`. Control results compose through `frame_good` and `good_trans`; exhausted fuel or an empty stack leaves the memory unchanged, covered by `good_refl`. -/
theorem exec_good (N Δ D : ℕ) (v : NView) (hD : 2 ≤ D) (hvd : v.degree ≤ D)
    (hve : entryN v < D) : ∀ f m, XI D m → Good D m (exec N Δ v f m) := by
  intro f
  induction f with
  | zero => intro m h; exact good_refl D m h _ rfl
  | succ f ih =>
    intro m h
    simp only [exec]
    split
    · exact good_refl D m h _ rfl
    · rename_i fr rest hst
      have hG := frame_good N Δ D v hD hvd hve m fr rest hst h
      cases hr : step1 N Δ v { m with stk := rest } fr with
      | ctl m' =>
        rw [hr] at hG
        exact good_trans hG (ih m' hG.1)
      | act o a wf m' => rw [hr] at hG; exact hG
      | fin g m' => rw [hr] at hG; exact hG

/-- `arrive` changes only the arrival bookkeeping (`pending` and `trace`): for every view `u` and memory `m`, `(arrive u m).stk = m.stk`, `(arrive u m).ex = m.ex`, `(arrive u m).map = m.map` and `(arrive u m).abort = m.abort`. -/
theorem arrive_eqs (u : NView) (m : Mem) : (arrive u m).stk = m.stk ∧ (arrive u m).ex = m.ex ∧
    (arrive u m).map = m.map ∧ (arrive u m).abort = m.abort := by
  unfold arrive
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem xi_congr {D : ℕ} {m m' : Mem} (h1 : m'.stk = m.stk) (h2 : m'.ex = m.ex)
    (h3 : m'.map = m.map) (h : XI D m) : XI D m' := by
  unfold XI PM at *; rw [h1, h2, h3]; exact h

theorem phi_congr {m m' : Mem} (h1 : m'.stk = m.stk) (h2 : m'.ex = m.ex)
    (h4 : m'.abort = m.abort) : phi m' = phi m := by
  unfold phi; rw [h1, h2, h4]

theorem pre_good (D : ℕ) (u : NView) (m : Mem) (h : XI D m) :
    XI D (r4auto u (arrive u m)) ∧ phi (r4auto u (arrive u m)) ≤ phi m ∧
      (Fr.exAfter ∈ (r4auto u (arrive u m)).stk → Fr.exAfter ∈ m.stk) := by
  obtain ⟨e1, e2, e3, e4⟩ := arrive_eqs u m
  have hX := xi_congr e1 e2 e3 h
  have hP := phi_congr e1 e2 e4
  unfold r4auto
  split
  · refine ⟨?_, ?_, ?_⟩
    · obtain ⟨_, _, hpm, _⟩ := hX
      exact ⟨by simp [Sh, AboveFr, IsB, IsCs0], by simp [NIF], hpm, by simp [PortOK]⟩
    · simp [phi, Blk, armT, armR]
    · simp
  · exact ⟨hX, le_of_eq hP, fun hx => e1 ▸ hx⟩

theorem core_good (N Δ D s : ℕ) (u : NView) (hD : 2 ≤ D) (hvd : u.degree ≤ D)
    (hve : entryN u < D) (m0 : Mem) (hm0 : Encodable.decode (α := Mem) s = some m0)
    (hX : XI D m0) :
    ∃ m2, Encodable.decode (α := Mem) (coreRule N Δ s u).state = some m2 ∧ XI D m2 ∧
      ((∃ bb l, l < D ∧ (coreRule N Δ s u).op = some (bb, some l)) ∨
        (phi m2 ≤ phi m0 ∧ (Fr.exAfter ∉ m0.stk → Fr.exAfter ∈ m2.stk → phi m2 < phi m0))) := by
  obtain ⟨hX1, hP1, hE1⟩ := pre_good D u m0 hX
  have hG := exec_good N Δ D u hD hvd hve 256 _ hX1
  have key : ∀ r : Res, Good D (r4auto u (arrive u m0)) r →
      XI D (resM r) ∧ (PortOp D r ∨ (phi (resM r) ≤ phi m0 ∧
        (Fr.exAfter ∉ m0.stk → Fr.exAfter ∈ (resM r).stk → phi (resM r) < phi m0))) := by
    rintro r ⟨hx, hp⟩
    refine ⟨hx, ?_⟩
    rcases hp with hp | ⟨h1, h2⟩
    · exact Or.inl hp
    · exact Or.inr ⟨le_trans h1 hP1, fun a b => lt_of_lt_of_le (h2 (fun c => a (hE1 c)) b) hP1⟩
  have hK := key _ hG
  unfold coreRule
  rw [hm0]
  dsimp only
  obtain ⟨hXr, hPr⟩ := hK
  split
  · rename_i o a wf m' hr
    rw [hr] at hXr hPr
    have hop : (∃ bb l, l < D ∧ o = some (bb, some l)) ∨
        (phi m' ≤ phi m0 ∧ (Fr.exAfter ∉ m0.stk → Fr.exAfter ∈ m'.stk → phi m' < phi m0)) := by
      rcases hPr with hp | hp
      · exact Or.inl (portOp_act hp)
      · exact Or.inr hp
    cases a with
    | wait =>
      dsimp only
      refine ⟨m', Encodable.encodek _, hXr, ?_⟩
      rcases hop with ⟨bb, l, hl, rfl⟩ | hp
      · exact Or.inl ⟨bb, l, hl, rfl⟩
      · exact Or.inr hp
    | go p =>
      dsimp only
      split
      · refine ⟨{ m' with pending := some p }, Encodable.encodek _, hXr, ?_⟩
        rcases hop with ⟨bb, l, hl, rfl⟩ | hp
        · exact Or.inl ⟨bb, l, hl, rfl⟩
        · exact Or.inr hp
      · refine ⟨m', Encodable.encodek _, hXr, ?_⟩
        rcases hop with ⟨bb, l, hl, rfl⟩ | hp
        · exact Or.inl ⟨bb, l, hl, rfl⟩
        · exact Or.inr hp
  · rename_i g m' hr
    rw [hr] at hXr hPr
    refine ⟨m', Encodable.encodek _, hXr, ?_⟩
    rcases hPr with hp | hp
    · exact absurd hp (by simp [PortOp])
    · exact Or.inr hp
  · rename_i m' hr
    rw [hr] at hXr hPr
    refine ⟨m', Encodable.encodek _, hXr, ?_⟩
    rcases hPr with hp | hp
    · exact absurd hp (by simp [PortOp])
    · exact Or.inr hp

theorem two_le_D (w : GraphInst) : 2 ≤ w.D :=
  le_trans (TokensPortsInv.degree_two_le w w.h) (w.G.degree_le w.h)

theorem rule_good (w : GraphInst) (s : ℕ) (v : LocalView w.D) (hvd : v.degree ≤ w.D) (m0 : Mem)
    (hm0 : Encodable.decode (α := Mem) s = some m0) (hX : XI w.D m0) :
    ∃ m2, Encodable.decode (α := Mem) ((dobrevProtocol w).rule s v).state = some m2 ∧
      XI w.D m2 ∧
      ((∃ (bb : Bool) (q : Fin w.D), ((dobrevProtocol w).rule s v).operation = some (bb, some q)) ∨
        (phi m2 ≤ phi m0 ∧ (Fr.exAfter ∉ m0.stk → Fr.exAfter ∈ m2.stk → phi m2 < phi m0))) := by
  have hD := two_le_D w
  have hve : entryN (forget v) < w.D := by
    unfold entryN forget
    cases he : v.entry with
    | none => simp only [Option.map_none]; omega
    | some e => simp only [Option.map_some]; exact e.isLt
  change ∃ m2, Encodable.decode (α := Mem) (genRule w.n (delta w) w.D s v).state = some m2 ∧
      XI w.D m2 ∧
      ((∃ (bb : Bool) (q : Fin w.D), (genRule w.n (delta w) w.D s v).operation = some (bb, some q)) ∨
        (phi m2 ≤ phi m0 ∧ (Fr.exAfter ∉ m0.stk → Fr.exAfter ∈ m2.stk → phi m2 < phi m0)))
  unfold genRule TokensProtocolImplementation.guard
  split
  · obtain ⟨m2, h1, h2, h3⟩ := core_good w.n (delta w) w.D s (forget v) hD hvd hve m0 hm0 hX
    refine ⟨m2, h1, h2, ?_⟩
    rcases h3 with ⟨bb, l, hl, ho⟩ | h3
    · left
      refine ⟨bb, ⟨l, hl⟩, ?_⟩
      show convOp w.D (coreRule w.n (delta w) s (forget v)).op = _
      rw [ho]; simp [convOp, convPlace, hl]
    · exact Or.inr h3
  · exact ⟨m0, hm0, hX, Or.inr ⟨le_rfl, fun h1 h2 => absurd h2 h1⟩⟩

/-! ## Reachable configurations and the frozen tail -/

theorem xi_mem0 (D : ℕ) (hD : 0 < D) : XI D mem0 := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp [mem0, Sh, AboveFr, IsCs0, NIF, PortOK, MapOK, BetaOK] <;> omega

theorem reach_xi (w : GraphInst) (b : Fin w.n) {c : Configuration w (delta w + 1)}
    (h : Reachable b (dobrevProtocol w) c) :
    ∀ i (m : Mem), Encodable.decode (α := Mem) (c.agents.state i) = some m → XI w.D m := by
  have hD := two_le_D w
  induction h with
  | initial =>
    intro i m hm
    have h0 : Encodable.decode (α := Mem) (Encodable.encode mem0) = some m := hm
    rw [Encodable.encodek] at h0
    cases h0
    exact xi_mem0 w.D (by omega)
  | @next c _ i _ hR hs ih =>
    have hcod : ∀ j, ∃ m0, Encodable.decode (α := Mem) (c.agents.state j) = some m0 := by
      intro j
      obtain ⟨m0, hm0⟩ := dobrev_states_coded w b hR j
      exact ⟨m0, by rw [hm0, Encodable.encodek]⟩
    cases hs with
    | delay => exact ih
    | node _ r en hc ht =>
      intro j m hm
      rw [compute_state] at hm
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self] at hm
        obtain ⟨m0, hm0⟩ := hcod j
        obtain ⟨m2, h1, h2, -⟩ :=
          rule_good w _ (localView c j) (localView_degree_le c j) m0 hm0 (ih j m0 hm0)
        rw [h1] at hm; cases hm; exact h2
      · rw [Function.update_of_ne hj] at hm; exact ih j m hm
    | arrival _ p tail transit fifo safe r hc ht =>
      intro j m hm
      rw [compute_state] at hm
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self] at hm
        obtain ⟨m0, hm0⟩ := hcod j
        have hm0' : Encodable.decode (α := Mem) ((delivered c b j p).agents.state j) = some m0 := by
          rw [delivered_state]; exact hm0
        obtain ⟨m2, h1, h2, -⟩ := rule_good w _ (localView (delivered c b j p) j)
          (localView_degree_le _ j) m0 hm0' (ih j m0 hm0)
        rw [h1] at hm; cases hm; exact h2
      · rw [Function.update_of_ne hj, delivered_state] at hm; exact ih j m hm
    | death i p tail transit fifo black =>
      intro j m hm
      have hm' : Encodable.decode (α := Mem) ((delivered c b i p).agents.state j) = some m := hm
      rw [delivered_state] at hm'
      exact ih j m hm'

theorem chosen_change {w : GraphInst} {k : ℕ} {r0 r : Resources w k} {i : Fin k} {x : Fin w.n}
    {bb : Bool} {q : Fin w.D} (hc : Chosen r0 r i x (some (bb, some q)))
    (hz : r.places (x, some q) = r0.places (x, some q)) : False := by
  cases bb with
  | true =>
    simp only [Chosen] at hc
    obtain ⟨_, _, rfl⟩ := hc
    simp [replace] at hz
  | false =>
    simp only [Chosen] at hc
    obtain ⟨_, _, hpos, rfl⟩ := hc
    simp [replace] at hz
    omega

/-- **One step after the freeze**: the potential of agent `i` does not increase, and it drops
when `exAfter` is newly pushed. -/
theorem step_phi (w : GraphInst) (b : Fin w.n) {c d : Configuration w (delta w + 1)}
    {j : Fin (delta w + 1)} {dth : Bool} (hR : Reachable b (dobrevProtocol w) c)
    (hst : Step b (dobrevProtocol w) c d j dth)
    (hfz : ∀ z : Fin w.n × Place w.D, z ≠ (w.h, none) →
      d.resources.places z = c.resources.places z)
    (i : Fin (delta w + 1)) (m0 : Mem)
    (hm0 : Encodable.decode (α := Mem) (c.agents.state i) = some m0) :
    ∃ m2, Encodable.decode (α := Mem) (d.agents.state i) = some m2 ∧ phi m2 ≤ phi m0 ∧
      (Fr.exAfter ∉ m0.stk → Fr.exAfter ∈ m2.stk → phi m2 < phi m0) := by
  have hX := reach_xi w b hR i m0 hm0
  cases hst with
  | delay => exact ⟨m0, hm0, le_rfl, fun h1 h2 => absurd h2 h1⟩
  | node _ r en hc ht =>
    rw [compute_state]
    by_cases hj : i = j
    · subst hj
      rw [Function.update_self]
      obtain ⟨m2, h1, -, h3⟩ := rule_good w _ (localView c i) (localView_degree_le c i) m0 hm0 hX
      refine ⟨m2, h1, ?_⟩
      rcases h3 with ⟨bb, q, hop⟩ | h3
      · exfalso
        rw [hop] at hc
        have hz := hfz (c.agents.pos i, some q) (by simp)
        rw [compute_resources] at hz
        exact chosen_change hc hz
      · exact h3
    · rw [Function.update_of_ne hj]; exact ⟨m0, hm0, le_rfl, fun h1 h2 => absurd h2 h1⟩
  | arrival _ p tail transit fifo safe r hc ht =>
    rw [compute_state]
    by_cases hj : i = j
    · subst hj
      rw [Function.update_self]
      have hm0' : Encodable.decode (α := Mem) ((delivered c b i p).agents.state i) = some m0 := by
        rw [delivered_state]; exact hm0
      obtain ⟨m2, h1, -, h3⟩ := rule_good w _ (localView (delivered c b i p) i)
        (localView_degree_le _ i) m0 hm0' hX
      refine ⟨m2, h1, ?_⟩
      rcases h3 with ⟨bb, q, hop⟩ | h3
      · exfalso
        rw [hop] at hc
        have hz := hfz (w.G.nbr (c.agents.pos i) p, some q) (by simp)
        rw [compute_resources] at hz
        exact chosen_change hc hz
      · exact h3
    · rw [Function.update_of_ne hj, delivered_state]
      exact ⟨m0, hm0, le_rfl, fun h1 h2 => absurd h2 h1⟩
  | death _ p tail transit fifo black =>
    refine ⟨m0, ?_, le_rfl, fun h1 h2 => absurd h2 h1⟩
    show Encodable.decode (α := Mem) ((delivered c b j p).agents.state i) = some m0
    rw [delivered_state]; exact hm0

theorem mono_le (Φ : ℕ → ℕ) (T : ℕ) (h : ∀ t, T ≤ t → Φ (t + 1) ≤ Φ t) :
    ∀ s, T ≤ s → Φ s ≤ Φ T := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => exact le_rfl
  | succ s hs ih => exact le_trans (h s hs) ih

theorem eventually_const (Φ : ℕ → ℕ) : ∀ n T, Φ T ≤ n → (∀ t, T ≤ t → Φ (t + 1) ≤ Φ t) →
    ∃ T', T ≤ T' ∧ ∀ t, T' ≤ t → Φ (t + 1) = Φ t := by
  intro n
  induction n with
  | zero =>
    intro T hT h
    refine ⟨T, le_rfl, fun t ht => ?_⟩
    have h1 := mono_le Φ T h (t + 1) (by omega)
    have h2 := mono_le Φ T h t ht
    omega
  | succ n ih =>
    intro T hT h
    by_cases hc : ∀ t, T ≤ t → Φ (t + 1) = Φ t
    · exact ⟨T, le_rfl, hc⟩
    · push Not at hc
      obtain ⟨t, ht, hne⟩ := hc
      have h1 := h t ht
      have h2 := mono_le Φ T h t ht
      obtain ⟨T', hT', hc'⟩ := ih (t + 1) (by omega) (fun s hs => h s (by omega))
      exact ⟨T', by omega, hc'⟩

theorem dobrev_exAfter_tail_agent (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    (e : Execution w (delta w + 1) b (dobrevProtocol w)) (hs : Scheduler e)
    (hother : ∃ T, ∀ t, T ≤ t → ∀ z : Fin w.n × Place w.D, z ≠ (w.h, none) →
      (e.config (t+1)).resources.places z = (e.config t).resources.places z)
    (i : Fin (delta w + 1)) :
    ∃ T, ∀ t, T ≤ t → ∀ m,
      Encodable.decode (α := Mem) ((e.config (t+1)).agents.state i) = some m →
      Fr.exAfter ∈ m.stk →
      ∃ m₀ : Mem, Encodable.decode (α := Mem) ((e.config t).agents.state i) = some m₀ ∧
        Fr.exAfter ∈ m₀.stk := by
  obtain ⟨T, hT⟩ := hother
  have hcod : ∀ t, ∃ m, Encodable.decode (α := Mem) ((e.config t).agents.state i) = some m := by
    intro t
    obtain ⟨m, hm⟩ := dobrev_states_coded w b (execution_reachable e t) i
    exact ⟨m, by rw [hm, Encodable.encodek]⟩
  let Φ : ℕ → ℕ := fun t =>
    match Encodable.decode (α := Mem) ((e.config t).agents.state i) with
    | some m => phi m
    | none => 0
  have hΦ : ∀ t m, Encodable.decode (α := Mem) ((e.config t).agents.state i) = some m →
      Φ t = phi m := fun t m h => by simp only [Φ, h]
  have hstep := fun t (ht : T ≤ t) m0 hm0 =>
    step_phi w b (execution_reachable e t) (e.next t) (hT t ht) i m0 hm0
  have hmono : ∀ t, T ≤ t → Φ (t + 1) ≤ Φ t := by
    intro t ht
    obtain ⟨m0, hm0⟩ := hcod t
    obtain ⟨m2, hm2, hle, -⟩ := hstep t ht m0 hm0
    rw [hΦ t m0 hm0, hΦ (t + 1) m2 hm2]; exact hle
  obtain ⟨T', hT', hc⟩ := eventually_const Φ (Φ T) T le_rfl hmono
  refine ⟨T', fun t ht m hm hx => ?_⟩
  obtain ⟨m0, hm0⟩ := hcod t
  refine ⟨m0, hm0, ?_⟩
  by_contra hn
  obtain ⟨m2, hm2, -, hlt⟩ := hstep t (by omega) m0 hm0
  have h1 := hc t ht
  rw [hΦ t m0 hm0, hΦ (t + 1) m2 hm2] at h1
  rw [hm2] at hm
  cases hm
  have := hlt hn hx
  omega

end MobilityMatters.Survey.BlackHoleSearch.TokensLivelockExAfterTail
