module

public import MobilityMatters.Survey.BlackHoleSearch.Shared.Helpers15
public import MobilityMatters.Survey.BlackHoleSearch.Shared.ConvopPut

@[expose] public section

/-!
# Alg. 7 Wake-Up and R1 (pp. 32, 37): each wk1 put of an agent is charged to an earlier cs2 link take of that agent

Source: Dobrev, Flocchini, Královič and Santoro, TCS 472 (2013) 28–45.

| Source | Lean name | Status |
|---|---|---|
| Alg. 7 (Wake-Up) p. 37, R1 p. 32, R4 p. 35 | `dobrev_agent_wake_put_charge` | STATED ONLY (stub) |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolWakePutCharge
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation
open scoped Classical

/-! ## Status (hub #3244)

| Source | Lean name | Status |
|---|---|---|
| Alg. 7 (Wake-Up) p. 37, R1 p. 32, R4 p. 35 | `dobrev_agent_wake_put_charge` | PROVED (standard axioms only; no livelock, map-correctness or guard assumption) |
| the stub table row above | (stub line kept verbatim as required) | superseded by this row |

Proof. Potential `Phi` of agent `i`'s state: the number of `wk0`/`wk1` frames plus the
`r4go`/`r4grab`/`r4wake` frames with `wake = true` in its stack (`phi`, `frW`); `Phi` of the
initial state `[ini0]` is `0`. One frame (`step1_ok`), the interpreter (`exec_ok`), the arrival
bookkeeping, the R4 trigger (`r4auto_ok`, `hasWake_le`), the core rule (`core_ok`) and the guard
(`rule_ok`) never raise `Phi`, except `cs2 l`, which raises it by one and requests the take
`(false, some l)`; a wk1 put (`(true, none)` with post-stack `route [primP] :: home :: grab0 :: _`)
lowers it by one. If the guard fires the state is kept (`Phi` unchanged). The take of `cs2 l` is a
real link removal only if `l < D` (a port `≥ D` is dropped by `decorate` while the state still
advances); so the proof carries a port invariant `PInv` (map degrees and tree ports, Explore
registers, β, and the ports of `cs0`/`cs1`/`cs2`/`exStart` frames are `< D`), preserved by every
frame, using `1 < w.D` (`one_lt_D`, from 2-connectivity and simplicity). Events of other agents,
delays and deaths keep `i`'s state (`step_charge`); summing over `t < T` gives the statement
(`charge_aux`).
-/

/-! ## The potential: wake frames and wake-carrying R4 frames -/

/-- Weight of a frame: `wk0`, `wk1`, and the R4 frames that carry `wake = true`. -/
def frW : Fr → ℕ
  | .wk0 => 1
  | .wk1 => 1
  | .r4go w => w.toNat
  | .r4grab w => w.toNat
  | .r4wake w => w.toNat
  | _ => 0

/-- The potential of a stack. -/
def phi : List Fr → ℕ
  | [] => 0
  | f :: l => frW f + phi l

/-- `phi` is additive over concatenation: the potential of `a ++ b` is `phi a + phi b`. No hypotheses are needed, since `phi` is defined by recursion on the first list. -/
theorem phi_append (a b : List Fr) : phi (a ++ b) = phi a + phi b := by
  induction a with
  | nil => simp [phi]
  | cons f l ih => simp only [List.cons_append, phi, ih]; omega

/-- A stack containing a `wk0` frame has positive potential: `hasWake l` is `l.contains Fr.wk0`, and a `wk0` frame contributes `1` to `phi l` via `frW`, while every other frame contributes a natural number. Hence `(hasWake l).toNat ≤ phi l`. -/
theorem hasWake_le (l : List Fr) : (hasWake l).toNat ≤ phi l := by
  induction l with
  | nil => simp [hasWake]
  | cons f l ih =>
    cases f <;> simp [hasWake, phi, frW] at ih ⊢ <;> omega

/-! ## Port validity of the cautious-step frames -/

/-- Port validity of a single frame, relative to the degree bound `D`. For `cs0 l _`, `cs1 l _` and `cs2 l _` the port `l` must satisfy `l < D`; for `exStart _ l1` the port `l1` must satisfy `l1 < D`. Every other frame satisfies `FrOK D` vacuously (`True`). -/
def FrOK (D : ℕ) : Fr → Prop
  | .cs0 l _ => l < D
  | .cs1 l _ => l < D
  | .cs2 l _ => l < D
  | .exStart _ l1 => l1 < D
  | _ => True

/-- Port validity of a map `mp` of node records, relative to the degree bound `D`: every node record `nd ∈ mp` has `nd.deg ≤ D` and both parent ports `nd.par.2.1` and `nd.par.2.2` below `D`. The first component of `nd.par` is not bounded by this predicate. -/
def MapOK (D : ℕ) (mp : List NodeRec) : Prop :=
  ∀ nd ∈ mp, nd.deg ≤ D ∧ nd.par.2.1 < D ∧ nd.par.2.2 < D

/-- Port validity of a β list `l` of port pairs, relative to the degree bound `D`: the first component of every pair `s ∈ l` satisfies `s.1 < D`. The second components are not bounded by this predicate. -/
def BetaOK (D : ℕ) (l : List (ℕ × ℕ)) : Prop := ∀ s ∈ l, s.1 < D

/-- Port validity of a stack `l`, relative to the degree bound `D`: every frame `f ∈ l` satisfies `FrOK D f`. -/
def StkOK (D : ℕ) (l : List Fr) : Prop := ∀ f ∈ l, FrOK D f

/-- The empty stack is vacuously port-valid: `StkOK D []` holds exactly as `True`, for every bound `D`. -/
theorem stkOK_nil (D : ℕ) : StkOK D [] ↔ True := by simp [StkOK]

/-- Port validity of a stack decomposes at the head: `StkOK D (a :: l)` holds exactly when the head frame satisfies `FrOK D a` and the tail `l` satisfies `StkOK D l`. -/
theorem stkOK_cons (D : ℕ) (a : Fr) (l : List Fr) : StkOK D (a :: l) ↔ FrOK D a ∧ StkOK D l := by
  simp [StkOK]

/-- Port validity of a concatenated stack decomposes into the two parts: `StkOK D (a ++ l)` holds exactly when `StkOK D a` and `StkOK D l` both hold. -/
theorem stkOK_append (D : ℕ) (a l : List Fr) : StkOK D (a ++ l) ↔ StkOK D a ∧ StkOK D l := by
  simp only [StkOK, List.mem_append]
  constructor
  · intro h; exact ⟨fun f hf => h f (Or.inl hf), fun f hf => h f (Or.inr hf)⟩
  · rintro ⟨h1, h2⟩ f (hf | hf)
    · exact h1 f hf
    · exact h2 f hf

/-- The port invariant: every port the frames may later use for a cautious step is `< D`. -/
def PInv (D : ℕ) (m : Mem) : Prop :=
  MapOK D m.map ∧ m.ex.dv ≤ D ∧ m.ex.l1 < D ∧ m.ex.l2 < D ∧ BetaOK D m.ex.beta ∧
    StkOK D m.stk

/-- Looking up a node preserves the map bounds. Given `0 < D` (needed for the default record returned when `x` is out of range, whose degree and parent ports are `0`) and `h : MapOK D mp`, the record `nodeAt mp x` — the entry at index `x`, or the default record if there is none — satisfies `(nodeAt mp x).deg ≤ D` and both parent ports `(nodeAt mp x).par.2.1` and `(nodeAt mp x).par.2.2` below `D`. -/
theorem nodeAt_ok {D : ℕ} (hD : 0 < D) {mp : List NodeRec} (h : MapOK D mp) (x : ℕ) :
    (nodeAt mp x).deg ≤ D ∧ (nodeAt mp x).par.2.1 < D ∧ (nodeAt mp x).par.2.2 < D := by
  unfold nodeAt
  rw [List.getD_eq_getElem?_getD]
  cases hx : mp[x]? with
  | none => exact ⟨Nat.zero_le _, hD, hD⟩
  | some nd => exact h nd (List.mem_of_getElem? hx)

/-- Updating one port of one node preserves map validity. Given `0 < D` and `h : MapOK D mp`, the map `setPort mp x p val` — which only replaces the `p`-th entry of the `ports` list of the record at index `x`, leaving its `deg` and `par` unchanged — still satisfies `MapOK D`. The new value `val` plays no role in the bounds. -/
theorem setPort_ok {D : ℕ} (hD : 0 < D) {mp : List NodeRec} (h : MapOK D mp) (x p : ℕ)
    (val : ℕ × ℕ × ℕ) : MapOK D (setPort mp x p val) := by
  intro nd hnd
  unfold setPort at hnd
  rcases List.mem_or_eq_of_mem_set hnd with h1 | h1
  · exact h nd h1
  · subst h1; exact nodeAt_ok hD h x

/-- Adding a node preserves map validity. Given `0 < D` and `h : MapOK D m.map`, together with the bounds on the Explore registers of `m` — `hdv : m.ex.dv ≤ D`, `hl1 : m.ex.l1 < D` and `hl2 : m.ex.l2 < D` — the map of `addNode m` satisfies `MapOK D`: it is `setPort m.map m.ex.u m.ex.l1 (1, m.map.length, m.ex.l2)` with a new record appended, whose `deg` is `m.ex.dv` and whose parent ports are `m.ex.l1` and `m.ex.l2`. -/
theorem addNode_ok {D : ℕ} (hD : 0 < D) (m : Mem) (h : MapOK D m.map) (hdv : m.ex.dv ≤ D)
    (hl1 : m.ex.l1 < D) (hl2 : m.ex.l2 < D) : MapOK D (addNode m).map := by
  intro nd hnd
  simp only [addNode, List.mem_append, List.mem_singleton] at hnd
  rcases hnd with h1 | h1
  · exact setPort_ok hD h _ _ _ nd h1
  · subst h1; exact ⟨hdv, hl1, hl2⟩

/-- Marking an edge quasi-safe preserves map validity. Given `0 < D` and `h : MapOK D m.map`, the map of `addQuasi m` satisfies `MapOK D`: it is two successive `setPort` updates (on `m.ex.u` at port `m.ex.l1`, then on `m.ex.w` at port `m.ex.l2`), which leave every record's degree and parent triple unchanged, so the bounds are preserved by `setPort_ok` and the new port values play no role. -/
theorem addQuasi_ok {D : ℕ} (hD : 0 < D) (m : Mem) (h : MapOK D m.map) :
    MapOK D (addQuasi m).map :=
  setPort_ok hD (setPort_ok hD h _ _ _) _ _ _

/-- Resetting a map preserves map validity. Given `0 < D` and `h : MapOK D mp`, `resetMap mp` satisfies `MapOK D`: the empty map stays empty, and `nd :: _` becomes the single record keeping `nd.deg` (bounded by `h`) with all port entries cleared and parent triple `(0, 0, 0)` (bounded by `hD`). -/
theorem resetMap_ok {D : ℕ} (hD : 0 < D) (mp : List NodeRec) (h : MapOK D mp) :
    MapOK D (resetMap mp) := by
  cases mp with
  | nil => intro nd hnd; simp [resetMap] at hnd
  | cons a l =>
    intro nd hnd
    simp only [resetMap, List.mem_singleton] at hnd
    subst hnd
    exact ⟨(h a (by simp)).1, hD, hD⟩

/-- Every port pair on a safe-tree path is below `D`. Given `0 < D` and `h : MapOK D mp`, for every fuel `f` and target `x`, each pair `s ∈ pathSteps mp f x` satisfies `s.1 < D ∧ s.2 < D`: the pairs are parent-port pairs of records reached through `nodeAt`, bounded by `h` via `nodeAt_ok` (and by `hD` for the default record when an index is out of range). -/
theorem pathSteps_ok {D : ℕ} (hD : 0 < D) {mp : List NodeRec} (h : MapOK D mp) :
    ∀ f x, ∀ s ∈ pathSteps mp f x, s.1 < D ∧ s.2 < D := by
  intro f
  induction f with
  | zero => intro x s hs; simp [pathSteps] at hs
  | succ f ih =>
    intro x s hs
    simp only [pathSteps] at hs
    split_ifs at hs
    · simp at hs
    · simp only [List.mem_append, List.mem_singleton] at hs
      rcases hs with hs | hs
      · exact ih _ s hs
      · subst hs; exact ⟨(nodeAt_ok hD h x).2.1, (nodeAt_ok hD h x).2.2⟩

/-- Every first component of `mkBeta` is below `D`. Given `0 < D` and `h : MapOK D mp`, together with `hprim : prim < D`, `he : e < D` and `hl1 : l1 < D`, every pair `s ∈ mkBeta mp prim e u l1 l2 w` satisfies `s.1 < D`. The first components come from `e`, from the first components of `pathSteps mp mp.length u`, from `l1`, from the second components of `pathSteps mp mp.length w` (reversed and swapped), and from `prim`; the path components are bounded by `pathSteps_ok`. The arguments `u`, `l2` and `w` need no separate bound beyond `h`. -/
theorem mkBeta_ok {D : ℕ} (hD : 0 < D) {mp : List NodeRec} (h : MapOK D mp)
    (prim e u l1 l2 w : ℕ) (hprim : prim < D) (he : e < D) (hl1 : l1 < D) :
    ∀ s ∈ mkBeta mp prim e u l1 l2 w, s.1 < D := by
  intro s hs
  have hp := pathSteps_ok hD h mp.length
  simp only [mkBeta, List.mem_append, List.mem_singleton, List.mem_map, List.mem_reverse] at hs
  rcases hs with (((h1 | h1) | h1) | h1) | h1
  · subst h1; exact he
  · exact (hp u s h1).1
  · subst h1; exact hl1
  · obtain ⟨a, ha, rfl⟩ := h1; exact (hp w a ha).2
  · subst h1; exact hprim

/-- Looking up a β list preserves the first-component bound. Given `0 < D` and `h : BetaOK D l`, for every index `j` the first component of `l.getD j (0, 0)` is below `D`: either the entry at `j` is present and bounded by `h`, or the default `(0, 0)` is used and `0 < D`. -/
theorem getD_ok {D : ℕ} (hD : 0 < D) {l : List (ℕ × ℕ)} (h : BetaOK D l) (j : ℕ) :
    (l.getD j (0, 0)).1 < D := by
  rw [List.getD_eq_getElem?_getD]
  cases hj : l[j]? with
  | none => exact hD
  | some s => exact h s (List.mem_of_getElem? hj)

/-- The primary-storeroom port is at most `1`: `primP m` is `0` when `m.sr1` holds and `1` otherwise, so no hypothesis on `m` is needed. -/
theorem primP_le (m : Mem) : primP m ≤ 1 := by
  unfold primP; split <;> omega

/-! ## One frame -/

/-- The `wk1`-put indicator for one frame result. `putI o m` is `1` exactly when `o = some (true, none)` (a put with no port) and the memory stack has the shape `Fr.route [primP m] :: Fr.home :: Fr.grab0 :: rest`; it is `0` otherwise. -/
noncomputable def putI (o : Option (Bool × Option ℕ)) (m : Mem) : ℕ :=
  if o = some (true, none) ∧ ∃ rest, m.stk = Fr.route [primP m] :: Fr.home :: Fr.grab0 :: rest
  then 1 else 0

/-- The link-take indicator for one frame result. `takeI D o` is `1` exactly when `o = some (false, some l)` for some port `l < D` (a take on a port below the degree bound `D`); it is `0` otherwise, including takes on ports `≥ D`. -/
noncomputable def takeI (D : ℕ) (o : Option (Bool × Option ℕ)) : ℕ :=
  if ∃ l, l < D ∧ o = some (false, some l) then 1 else 0

/-- A one-frame result is acceptable relative to the baseline potential `p0`. For `.act o _ _ m'`, `ResOK D p0` requires the port invariant `PInv D m'` and `phi m'.stk + putI o m' ≤ p0 + takeI D o` (the potential may rise by a put only to the extent a take is requested); for `.ctl m'` and `.fin _ m'` it requires `PInv D m'` and `phi m'.stk ≤ p0`. -/
def ResOK (D p0 : ℕ) : Res → Prop
  | .act o _ _ m' => PInv D m' ∧ phi m'.stk + putI o m' ≤ p0 + takeI D o
  | .ctl m' => PInv D m' ∧ phi m'.stk ≤ p0
  | .fin _ m' => PInv D m' ∧ phi m'.stk ≤ p0

/-- Widening the baseline preserves acceptability: if `h : p ≤ q`, then every result `r` with `ResOK D p r` also satisfies `ResOK D q r`, since the `PInv` condition is unchanged and every potential bound is monotone in the baseline. -/
theorem ResOK_mono {D p q : ℕ} (h : p ≤ q) : ∀ r, ResOK D p r → ResOK D q r
  | .act .., ⟨h1, h2⟩ => ⟨h1, by omega⟩
  | .ctl _, ⟨h1, h2⟩ => ⟨h1, by omega⟩
  | .fin .., ⟨h1, h2⟩ => ⟨h1, by omega⟩

/-- Adding a node leaves the Explore registers unchanged: `addNode` modifies only the map, so `(addNode m).ex = m.ex` definitionally. -/
theorem addNode_ex (m : Mem) : (addNode m).ex = m.ex := rfl
/-- Adding a node leaves the control stack unchanged: `addNode` modifies only the map, so `(addNode m).stk = m.stk` definitionally. -/
theorem addNode_stk (m : Mem) : (addNode m).stk = m.stk := rfl
/-- Marking an edge quasi-safe leaves the Explore registers unchanged: `addQuasi` modifies only the map, so `(addQuasi m).ex = m.ex` definitionally. -/
theorem addQuasi_ex (m : Mem) : (addQuasi m).ex = m.ex := rfl
/-- Marking an edge quasi-safe leaves the control stack unchanged: `addQuasi` modifies only the map, so `(addQuasi m).stk = m.stk` definitionally. -/
theorem addQuasi_stk (m : Mem) : (addQuasi m).stk = m.stk := rfl

/-- Replacing the control stack does not change the primary-storeroom port: `primP` depends only on `m.sr1`, which `{ m with stk := s }` leaves unchanged, so `primP { m with stk := s } = primP m` definitionally. -/
theorem primP_with (m : Mem) (s : List Fr) : primP { m with stk := s } = primP m := rfl

/-- One frame step preserves the port invariant and does not raise the potential beyond the frame itself. Given `hD : 1 < D`, `hvd : v.degree ≤ D` and `hve : entryN v < D` for the view `v`, and `hmap`, `hdv`, `hl1`, `hl2`, `hbeta` giving the `PInv` components of `m` except the stack, together with `hfr : FrOK D fr` and `hstk : StkOK D m.stk` for the frame `fr` and the remaining stack `m.stk`, the result `step1 N Δ v m fr` satisfies `ResOK D (phi (fr :: m.stk))`: its final memory satisfies `PInv D`, and its potential plus any `wk1` put it requests is at most the baseline `phi (fr :: m.stk)` plus any link take below `D` it requests. -/
theorem step1_ok (N Δ D : ℕ) (hD : 1 < D) (v : NView) (hvd : v.degree ≤ D)
    (hve : entryN v < D) (m : Mem) (fr : Fr) (hmap : MapOK D m.map) (hdv : m.ex.dv ≤ D)
    (hl1 : m.ex.l1 < D) (hl2 : m.ex.l2 < D) (hbeta : BetaOK D m.ex.beta)
    (hfr : FrOK D fr) (hstk : StkOK D m.stk) :
    ResOK D (phi (fr :: m.stk)) (step1 N Δ v m fr) := by
  have hD0 : 0 < D := by omega
  have hprim : primP m < D := lt_of_le_of_lt (primP_le m) hD
  have hAN := addNode_ok hD0 m hmap hdv hl1 hl2
  have hAQ := addQuasi_ok hD0 m hmap
  have hRS := resetMap_ok hD0 m.map hmap
  have hIni : MapOK D [⟨v.degree, List.replicate v.degree (0, 0, 0), (0, 0, 0)⟩] := by
    intro nd hnd; simp only [List.mem_singleton] at hnd; subst hnd; exact ⟨hvd, hD0, hD0⟩
  have hBeta := mkBeta_ok hD0 hmap (primP m) (entryN v) m.ex.u m.ex.l1 m.ex.l2 m.ex.w hprim hve hl1
  have hget := getD_ok hD0 hbeta
  have hget2 : ∀ j (h : j < m.ex.beta.length), m.ex.beta[j].1 < D :=
    fun j h => hbeta _ (List.getElem_mem h)
  have hwake := hasWake_le m.stk
  cases fr
  case scan x here prog =>
    cases here
    · cases prog <;> simp only [step1] <;> (repeat' split) <;>
        simp_all [ResOK, PInv, push, phi, frW, FrOK, stkOK_cons]
    · simp only [step1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i p hp
        have hpD : p < D := lt_of_lt_of_le
          (List.mem_range.mp (List.mem_of_find?_eq_some hp)) (nodeAt_ok hD0 hmap x).1
        cases prog <;> simp_all [ResOK, PInv, push, phi, frW, FrOK, stkOK_cons]
      · cases prog <;> simp_all [ResOK, PInv, push, phi, frW, FrOK, stkOK_cons]
  case exBeta =>
    simp only [step1, ResOK]
    refine ⟨⟨hmap, hdv, hl1, hl2, hBeta, ?_⟩, ?_⟩
    · show StkOK D (Fr.bGo 0 0 :: m.stk)
      exact (stkOK_cons D _ _).2 ⟨trivial, hstk⟩
    · show frW (Fr.bGo 0 0) + phi m.stk ≤ frW Fr.exBeta + phi m.stk
      simp [frW]
  all_goals (simp only [step1]; (repeat' split) <;>
    simp_all [ResOK, PInv, push, phi, frW, putI, takeI, FrOK, stkOK_cons, stkOK_nil,
      primP_with, addNode_ex, addNode_stk,
      addQuasi_ex, addQuasi_stk] <;> omega)

/-! ## The interpreter, arrival bookkeeping, R4 trigger, core rule -/

/-- Running the interpreter for `f` steps preserves the port invariant and does not raise the potential. Given `hD : 1 < D`, `hvd : v.degree ≤ D` and `hve : entryN v < D` for the view `v`, and `h : PInv D m`, the result `exec N Δ v f m` satisfies `ResOK D (phi m.stk)`: its final memory satisfies `PInv D`, and its potential plus any `wk1` put it requests is at most the baseline `phi m.stk` plus any link take below `D` it requests (the zero-fuel and empty-stack cases return `m` unchanged). -/
theorem exec_ok (N Δ D : ℕ) (hD : 1 < D) (v : NView) (hvd : v.degree ≤ D)
    (hve : entryN v < D) : ∀ (f : ℕ) (m : Mem), PInv D m → ResOK D (phi m.stk) (exec N Δ v f m)
  | 0, m, h => by
    simp only [exec]
    exact ⟨h, by simp [putI, takeI]⟩
  | f + 1, m, h => by
    simp only [exec]
    obtain ⟨hmap, hdv, hl1, hl2, hbeta, hstk⟩ := h
    rcases hs : m.stk with _ | ⟨fr, rest⟩
    · exact ⟨⟨hmap, hdv, hl1, hl2, hbeta, hstk⟩, by simp [putI, takeI, hs]⟩
    · rw [hs] at hstk
      rw [stkOK_cons] at hstk
      have h1 := step1_ok N Δ D hD v hvd hve { m with stk := rest } fr hmap hdv hl1 hl2 hbeta
        hstk.1 hstk.2
      dsimp only
      rcases hr : step1 N Δ v { m with stk := rest } fr with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
      · rw [hr] at h1; exact h1
      · rw [hr] at h1
        dsimp only
        exact ResOK_mono h1.2 _ (exec_ok N Δ D hD v hvd hve f m' h1.1)
      · rw [hr] at h1; exact h1

/-- Arrival bookkeeping changes only `pending` and `trace`: whatever the view `u` and memory `m`, `(arrive u m).map = m.map`, `(arrive u m).ex = m.ex` and `(arrive u m).stk = m.stk`, so the map, Explore registers and stack of `m` are unchanged. -/
theorem arrive_fields (u : NView) (m : Mem) :
    (arrive u m).map = m.map ∧ (arrive u m).ex = m.ex ∧ (arrive u m).stk = m.stk := by
  unfold arrive
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl⟩

/-- The R4 automatic trigger preserves the port invariant and does not raise the potential. Given `h : PInv D m`, the memory `r4auto u m` still satisfies `PInv D`, and `phi (r4auto u m).stk ≤ phi m.stk`: when the trigger fires the stack becomes `[.r4go (hasWake m.stk), .r4fin]`, whose potential is `(hasWake m.stk).toNat`, bounded by `phi m.stk` via `hasWake_le`; otherwise `r4auto u m = m`. -/
theorem r4auto_ok (D : ℕ) (u : NView) (m : Mem) (h : PInv D m) :
    PInv D (r4auto u m) ∧ phi (r4auto u m).stk ≤ phi m.stk := by
  unfold r4auto
  split
  · refine ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ?_⟩, ?_⟩
    · simp [FrOK, stkOK_cons, stkOK_nil]
    · have := hasWake_le m.stk
      simp only [phi, frW]
      omega
  · exact ⟨h, le_rfl⟩

/-- Invariant on protocol states: every decoded memory satisfies `PInv`. -/
def SInv (D s : ℕ) : Prop := ∀ m : Mem, Encodable.decode (α := Mem) s = some m → PInv D m

/-- The potential of a protocol state. -/
noncomputable def Phi (s : ℕ) : ℕ :=
  match Encodable.decode (α := Mem) s with
  | some m => phi m.stk
  | none => 0

/-- The wk1 post-stack shape of a protocol state (as in the statement). -/
def ShapeS (s : ℕ) : Prop :=
  ∃ m : Mem, Encodable.decode (α := Mem) s = some m ∧
    ∃ rest, m.stk = Fr.route [primP m] :: Fr.home :: Fr.grab0 :: rest

/-- The potential of an encoded memory is the potential of its stack: `Phi (Encodable.encode m) = phi m.stk`, since decoding the encoding of `m` returns `some m`. -/
theorem Phi_encode (m : Mem) : Phi (Encodable.encode m) = phi m.stk := by
  simp [Phi, Encodable.encodek]

/-- The port invariant on an encoded memory is equivalent to the port invariant of the memory itself: `SInv D (Encodable.encode m)` holds exactly when `PInv D m`, since decoding the encoding of `m` returns `some m` and no other memory decodes to that value. -/
theorem SInv_encode (D : ℕ) (m : Mem) : SInv D (Encodable.encode m) ↔ PInv D m := by
  simp [SInv, Encodable.encodek]

/-- The `wk1` post-stack shape of an encoded memory is equivalent to the same shape on the memory itself: `ShapeS (Encodable.encode m)` holds exactly when the stack `m.stk` is `Fr.route [primP m] :: Fr.home :: Fr.grab0 :: rest` for some `rest`, since decoding the encoding of `m` returns `some m`. -/
theorem ShapeS_encode (m : Mem) : ShapeS (Encodable.encode m) ↔
    ∃ rest, m.stk = Fr.route [primP m] :: Fr.home :: Fr.grab0 :: rest := by
  simp [ShapeS, Encodable.encodek]

/-- A leaf result of the core rule satisfies the state invariant and the potential bound. Given `hP : PInv D m` and `hle : phi m.stk + putI o m ≤ p0 + takeI D o` for the output `o` and the final memory `m`, the encoded state satisfies `SInv D (Encodable.encode m)`, and `Phi (Encodable.encode m)` plus `1` when `o = some (true, none)` and the encoded state has the `wk1` post-stack shape `ShapeS` is at most `p0 + takeI D o` (the indicator equals `putI o m` via `ShapeS_encode`). -/
theorem leaf (D p0 : ℕ) (o : Option (Bool × Option ℕ)) (m : Mem) (hP : PInv D m)
    (hle : phi m.stk + putI o m ≤ p0 + takeI D o) :
    SInv D (Encodable.encode m) ∧
      Phi (Encodable.encode m) +
        (if o = some (true, none) ∧ ShapeS (Encodable.encode m) then 1 else 0) ≤
      p0 + takeI D o := by
  refine ⟨(SInv_encode D m).2 hP, ?_⟩
  rw [Phi_encode]
  have : (if o = some (true, none) ∧ ShapeS (Encodable.encode m) then 1 else 0) = putI o m := by
    unfold putI
    rw [ShapeS_encode]
  omega

/-- When the state `s` does not decode to a memory, the core rule waits and leaves the state unchanged: given `hd : Encodable.decode (α := Mem) s = none`, `coreRule N Δ s u = ⟨none, s, .wait, [], none⟩`, with no operation requested. -/
theorem core_none (N Δ s : ℕ) (u : NView) (hd : Encodable.decode (α := Mem) s = none) :
    coreRule N Δ s u = ⟨none, s, .wait, [], none⟩ := by
  simp only [coreRule, hd]

theorem core_ok (N Δ D : ℕ) (hD : 1 < D) (u : NView) (hvd : u.degree ≤ D) (hve : entryN u < D)
    (s : ℕ) (hs : SInv D s) :
    SInv D (coreRule N Δ s u).state ∧
    Phi (coreRule N Δ s u).state +
      (if (coreRule N Δ s u).op = some (true, none) ∧ ShapeS (coreRule N Δ s u).state
        then 1 else 0) ≤ Phi s + takeI D (coreRule N Δ s u).op := by
  rcases hd : Encodable.decode (α := Mem) s with _ | m0
  · rw [core_none N Δ s u hd]
    exact ⟨hs, by simp [takeI]⟩
  · rw [coreRule_of_decode N Δ s u m0 hd]
    have hm0 := hs m0 hd
    have hP0 : Phi s = phi m0.stk := by simp [Phi, hd]
    rw [hP0]
    obtain ⟨hA1, hA2, hA3⟩ := arrive_fields u m0
    have hPa : PInv D (arrive u m0) := by unfold PInv; rw [hA1, hA2, hA3]; exact hm0
    obtain ⟨hPr, hphr⟩ := r4auto_ok D u _ hPa
    rw [hA3] at hphr
    have he := ResOK_mono hphr _ (exec_ok N Δ D hD u hvd hve 256 _ hPr)
    rcases h1 : exec N Δ u 256 (r4auto u (arrive u m0)) with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
    · rw [h1] at he
      obtain ⟨hP', hle⟩ := he
      cases a with
      | wait => exact leaf D _ o m' hP' hle
      | go p =>
        dsimp only
        split
        · exact leaf D _ o { m' with pending := some p } hP' hle
        · exact leaf D _ o m' hP' hle
    · rw [h1] at he
      exact leaf D _ none m' he.1 (by simp [putI, takeI]; exact he.2)
    · rw [h1] at he
      exact leaf D _ none m' he.1 (by simp [putI, takeI]; exact he.2)

theorem convOp_put (D : ℕ) (o : Option (Bool × Option ℕ)) (h : convOp D o = some (true, none)) :
    o = some (true, none) :=
  MobilityMatters.Survey.BlackHoleSearch.Shared.ConvopPut.convOp_put_shared D o h

theorem entryN_forget_lt {D : ℕ} (hD : 0 < D) (v : LocalView D) : entryN (forget v) < D := by
  unfold entryN forget
  cases h : v.entry with
  | none => simpa using hD
  | some e => simp

/-! ## The graph has at least two ports -/

theorem no_two (w : GraphInst) (a z : Fin w.n) (haz : a ≠ z)
    (hadj : ∀ c, Adj w.G a c → c = z) : False := by
  obtain ⟨h3, hconn⟩ := w.twoConnected
  have hn : 3 ≤ w.n := by simpa using h3
  obtain ⟨y, hya, hyz⟩ : ∃ y : Fin w.n, y ≠ a ∧ y ≠ z := by
    by_cases h0 : (⟨0, by omega⟩ : Fin w.n) ≠ a ∧ (⟨0, by omega⟩ : Fin w.n) ≠ z
    · exact ⟨_, h0⟩
    by_cases h1 : (⟨1, by omega⟩ : Fin w.n) ≠ a ∧ (⟨1, by omega⟩ : Fin w.n) ≠ z
    · exact ⟨_, h1⟩
    refine ⟨⟨2, by omega⟩, ?_, ?_⟩ <;> intro h2 <;>
      simp only [Fin.ext_iff, ne_eq, not_and_or, not_not] at h0 h1 h2 <;> omega
  rcases (hconn z a y haz hyz).cases_head with h | ⟨c, ⟨-, hcz, hac⟩, -⟩
  · exact hya h.symm
  · exact hcz (hadj c hac)

theorem one_lt_D (w : GraphInst) : 1 < w.D := by
  by_contra hcon
  have hle : w.D ≤ 1 := by omega
  have hn : 3 ≤ w.n := by simpa using w.twoConnected.1
  by_cases hp : ∃ p : Fin w.D, p.val < w.G.degree w.h
  · obtain ⟨p, hp⟩ := hp
    refine no_two w w.h (w.G.nbr w.h p) (Ne.symm (w.noLoops w.h p hp)) ?_
    rintro c ⟨p', _, hc⟩
    have : p' = p := Fin.ext (by have := p.isLt; have := p'.isLt; omega)
    subst this
    exact hc.symm
  · refine no_two w w.h (if (⟨0, by omega⟩ : Fin w.n) = w.h then ⟨1, by omega⟩ else ⟨0, by omega⟩)
      ?_ ?_
    · split_ifs with h0
      · intro h1; rw [h1, Fin.ext_iff] at h0; simp at h0
      · exact fun h1 => h0 h1.symm
    · rintro c ⟨p', hp', _⟩
      exact absurd ⟨p', hp'⟩ hp

/-! ## One event -/

theorem arith2 (A A' B : Prop) (iA : Decidable A) (iA' : Decidable A') (iB iB2 : Decidable B)
    (P P' T : ℕ) (himp : A → A') (h2 : P' + @ite _ A' iA' 1 0 ≤ P + T)
    (ht : T ≤ @ite _ B iB 1 0) : P' + @ite _ A iA 1 0 ≤ P + @ite _ B iB2 1 0 := by
  cases iA <;> cases iA' <;> cases iB <;> cases iB2 <;> simp_all <;> omega

theorem rule_ok (w : GraphInst) (s : ℕ) (v : LocalView w.D) (hv : v.degree ≤ w.D)
    (hs : SInv w.D s) :
    SInv w.D ((dobrevProtocol w).rule s v).state ∧
    Phi ((dobrevProtocol w).rule s v).state +
      (if ((dobrevProtocol w).rule s v).operation = some (true, none) ∧
        ShapeS ((dobrevProtocol w).rule s v).state then 1 else 0) ≤
    Phi s + (if ∃ q, ((dobrevProtocol w).rule s v).operation = some (false, some q)
      then 1 else 0) := by
  have hD := one_lt_D w
  change SInv w.D (genRule w.n (delta w) w.D s v).state ∧
    Phi (genRule w.n (delta w) w.D s v).state +
      (if (genRule w.n (delta w) w.D s v).operation = some (true, none) ∧
        ShapeS (genRule w.n (delta w) w.D s v).state then 1 else 0) ≤
    Phi s + (if ∃ q, (genRule w.n (delta w) w.D s v).operation = some (false, some q)
      then 1 else 0)
  have hc := core_ok w.n (delta w) w.D hD (forget v) hv (entryN_forget_lt (by omega) v) s hs
  unfold genRule TokensProtocolImplementation.guard
  split
  · simp only [decorate]
    obtain ⟨h1, h2⟩ := hc
    refine ⟨h1, ?_⟩
    have htake : takeI w.D (coreRule w.n (delta w) s (forget v)).op ≤
        (if ∃ q, convOp w.D (coreRule w.n (delta w) s (forget v)).op = some (false, some q)
          then 1 else 0) := by
      unfold takeI
      split_ifs with ha hb
      · exact le_rfl
      · obtain ⟨l, hl, ho⟩ := ha
        exact absurd ⟨⟨l, hl⟩, by rw [ho]; simp [convOp, convPlace, hl]⟩ hb
      · exact Nat.zero_le _
      · exact le_rfl
    exact arith2 _ _ _ _ _ _ _ _ _ _ (fun h => ⟨convOp_put _ _ h.1, h.2⟩) h2 htake
  · simp only [holdReply]
    exact ⟨hs, by simp⟩

theorem chosen_inc {w : GraphInst} {k : ℕ} {r0 r : Resources w k} {i : Fin k} {x : Fin w.n}
    {o : Option (Bool × Place w.D)} (hc : Chosen r0 r i x o)
    (h : ∃ y : Fin w.n, r0.places (y, none) < r.places (y, none)) : o = some (true, none) := by
  obtain ⟨y, hy⟩ := h
  rcases o with _ | ⟨_ | _, p⟩
  · have hr : r = r0 := hc
    subst hr; exact absurd hy (lt_irrefl _)
  · obtain ⟨_, _, _, rfl⟩ := hc
    exfalso
    simp only [replace, Function.update_apply] at hy
    split_ifs at hy with hz
    · rw [hz] at hy; omega
    · omega
  · obtain ⟨_, _, rfl⟩ := hc
    simp only [replace, Function.update_apply] at hy
    split_ifs at hy with hz
    · rw [(Prod.mk.inj hz).2.symm]
    · omega

theorem chosen_dec {w : GraphInst} {k : ℕ} {r0 r : Resources w k} {i : Fin k} {x : Fin w.n}
    {o : Option (Bool × Place w.D)} (hc : Chosen r0 r i x o) {q : Fin w.D}
    (h : o = some (false, some q)) :
    ∃ (y : Fin w.n) (q' : Fin w.D), r.places (y, some q') < r0.places (y, some q') := by
  subst h
  obtain ⟨_, _, hp, rfl⟩ := hc
  exact ⟨x, q, by simp only [replace, Function.update_self]; omega⟩

/-- The selected agent's computation: the charge inequality for one node or arrival step. -/
theorem compute_charge (w : GraphInst) {k : ℕ} (c : Configuration w k) (i : Fin k)
    (r : Resources w k) (x : Fin w.n)
    (hc : Chosen c.resources r i x
      ((dobrevProtocol w).rule (c.agents.state i) (localView c i)).operation)
    (hs : SInv w.D (c.agents.state i)) (r0 : Resources w k) (hr0 : r0 = c.resources) :
    SInv w.D ((compute c i r ((dobrevProtocol w).rule (c.agents.state i)
        (localView c i))).agents.state i) ∧
    Phi ((compute c i r ((dobrevProtocol w).rule (c.agents.state i)
        (localView c i))).agents.state i) +
      (if (∃ y : Fin w.n, r0.places (y, none) < r.places (y, none)) ∧
        ShapeS ((compute c i r ((dobrevProtocol w).rule (c.agents.state i)
          (localView c i))).agents.state i) then 1 else 0) ≤
    Phi (c.agents.state i) + (if ∃ (y : Fin w.n) (q : Fin w.D),
      r.places (y, some q) < r0.places (y, some q) then 1 else 0) := by
  subst hr0
  rw [compute_state, Function.update_self]
  obtain ⟨h1, h2⟩ := rule_ok w (c.agents.state i) (localView c i) (localView_degree_le c i) hs
  refine ⟨h1, ?_⟩
  have hL : ((∃ y : Fin w.n, c.resources.places (y, none) < r.places (y, none)) ∧
      ShapeS ((dobrevProtocol w).rule (c.agents.state i) (localView c i)).state) →
      ((dobrevProtocol w).rule (c.agents.state i) (localView c i)).operation = some (true, none) ∧
      ShapeS ((dobrevProtocol w).rule (c.agents.state i) (localView c i)).state :=
    fun h => ⟨chosen_inc hc h.1, h.2⟩
  have hR : (∃ q, ((dobrevProtocol w).rule (c.agents.state i) (localView c i)).operation =
      some (false, some q)) → ∃ (y : Fin w.n) (q : Fin w.D),
        r.places (y, some q) < c.resources.places (y, some q) :=
    fun ⟨q, hq⟩ => chosen_dec hc hq
  by_cases hB : ∃ q, ((dobrevProtocol w).rule (c.agents.state i) (localView c i)).operation =
      some (false, some q)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hB)] at h2
    rw [ite_eq_left_of_eq_true _ _ (eq_true (hR hB))]
    split_ifs with hA <;> (try rw [ite_eq_left_of_eq_true _ _ (eq_true (hL hA))] at h2) <;>
      (try split_ifs at h2) <;> omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hB)] at h2
    split_ifs with hA hC <;> (try rw [ite_eq_left_of_eq_true _ _ (eq_true (hL hA))] at h2) <;>
      (try split_ifs at h2) <;> omega

theorem step_charge (w : GraphInst) {k : ℕ} (b : Fin w.n) (i : Fin k)
    {c d : Configuration w k} {j : Fin k} {dth : Bool}
    (hs : Step b (dobrevProtocol w) c d j dth) (hinv : SInv w.D (c.agents.state i)) :
    SInv w.D (d.agents.state i) ∧
    Phi (d.agents.state i) + (if j = i ∧ (∃ x : Fin w.n, c.resources.places (x, none) <
        d.resources.places (x, none)) ∧ ShapeS (d.agents.state i) then 1 else 0) ≤
    Phi (c.agents.state i) + (if j = i ∧ ∃ (x : Fin w.n) (q : Fin w.D),
        d.resources.places (x, some q) < c.resources.places (x, some q) then 1 else 0) := by
  cases hs with
  | delay => exact ⟨hinv, by simp⟩
  | node _ r en hc ht =>
    by_cases hji : j = i
    · subst hji
      have := compute_charge w c j r _ hc hinv c.resources rfl
      simp only [compute_resources, true_and]
      exact this
    · have hst : (compute c j r ((dobrevProtocol w).rule (c.agents.state j)
          (localView c j))).agents.state i = c.agents.state i := by
        rw [compute_state, Function.update_of_ne (Ne.symm hji)]
      rw [hst]
      exact ⟨hinv, by simp [hji]⟩
  | arrival _ p tail transit fifo safe r hc ht =>
    have hds := delivered_state c b j p
    by_cases hji : j = i
    · subst hji
      have hinv' : SInv w.D ((delivered c b j p).agents.state j) := by rw [hds]; exact hinv
      have := compute_charge w (delivered c b j p) j r _ hc hinv' c.resources rfl
      have e1 : Phi ((delivered c b j p).agents.state j) = Phi (c.agents.state j) := by rw [hds]
      rw [e1] at this
      simp only [compute_resources, true_and]
      exact this
    · have hst : (compute (delivered c b j p) j r ((dobrevProtocol w).rule
          ((delivered c b j p).agents.state j) (localView (delivered c b j p) j))).agents.state i
          = c.agents.state i := by
        rw [compute_state, Function.update_of_ne (Ne.symm hji), hds]
      rw [hst]
      exact ⟨hinv, by simp [hji]⟩
  | death _ p tail transit fifo black =>
    have hds : (destroy c b j p).agents.state = c.agents.state := delivered_state c b j p
    have hpl : (destroy c b j p).resources.places = c.resources.places := rfl
    rw [hds, hpl]
    exact ⟨hinv, by simp⟩

theorem key_arith (P Q : Prop) (i1 i2 : Decidable P) (j1 j2 : Decidable Q) (a a' L R : ℕ)
    (h2 : a' + @ite _ P i1 1 0 ≤ a + @ite _ Q j1 1 0) (h3 : a + L ≤ R) :
    a' + (L + @ite _ P i2 1 0) ≤ R + @ite _ Q j2 1 0 := by
  cases i1 <;> cases i2 <;> cases j1 <;> cases j2 <;> simp_all <;> omega

theorem charge_aux (w : GraphInst) {k : ℕ} (b : Fin w.n)
    (e : Execution w k b (dobrevProtocol w)) (i : Fin k) : ∀ T : ℕ,
    SInv w.D ((e.config T).agents.state i) ∧
    Phi ((e.config T).agents.state i) +
    ((Finset.range T).filter (fun t => e.selected t = i ∧
      (∃ x : Fin w.n, (e.config t).resources.places (x, none) <
        (e.config (t+1)).resources.places (x, none)) ∧
      ∃ m : Mem, Encodable.decode (α := Mem) ((e.config (t+1)).agents.state i) = some m ∧
        ∃ rest, m.stk = Fr.route [primP m] :: Fr.home :: Fr.grab0 :: rest)).card ≤
    ((Finset.range T).filter (fun t => e.selected t = i ∧ ∃ (x : Fin w.n) (q : Fin w.D),
      (e.config (t+1)).resources.places (x, some q) <
        (e.config t).resources.places (x, some q))).card := by
  intro T
  induction T with
  | zero =>
    have h0 : (e.config 0).agents.state i = Encodable.encode mem0 := by rw [e.starts]; rfl
    rw [h0, SInv_encode, Phi_encode]
    refine ⟨⟨by simp [MapOK, mem0], by simp [mem0], by simp [mem0]; have := one_lt_D w; omega,
      by simp [mem0]; have := one_lt_D w; omega, by simp [mem0, BetaOK], by simp [mem0, FrOK, StkOK]⟩, ?_⟩
    simp [mem0, phi, frW]
  | succ T ih =>
    have hst := step_charge w b i (e.next T) ih.1
    refine ⟨hst.1, ?_⟩
    have h2 := hst.2
    have h3 := ih.2
    simp only [Finset.card_filter, Finset.sum_range_succ] at h3 ⊢
    exact key_arith _ _ _ _ _ _ _ _ _ _ h2 h3

theorem dobrev_agent_wake_put_charge (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    (e : Execution w (delta w + 1) b (dobrevProtocol w)) (T : ℕ) (i : Fin (delta w + 1)) :
    ((Finset.range T).filter (fun t => e.selected t = i ∧
      (∃ x : Fin w.n, (e.config t).resources.places (x, none) <
        (e.config (t+1)).resources.places (x, none)) ∧
      ∃ m : Mem, Encodable.decode (α := Mem) ((e.config (t+1)).agents.state i) = some m ∧
        ∃ rest, m.stk = Fr.route [primP m] :: Fr.home :: Fr.grab0 :: rest)).card ≤
    ((Finset.range T).filter (fun t => e.selected t = i ∧ ∃ (x : Fin w.n) (q : Fin w.D),
      (e.config (t+1)).resources.places (x, some q) <
        (e.config t).resources.places (x, some q))).card := by
  have := (charge_aux w b e i T).2
  omega

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolWakePutCharge
