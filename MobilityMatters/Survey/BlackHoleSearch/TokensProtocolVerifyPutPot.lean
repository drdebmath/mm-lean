module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolVerifyPutInv
public import MobilityMatters.Survey.BlackHoleSearch.Shared.ConvopPut

@[expose] public section

/-!
# Alg. 3–4 (pp. 34–36), R4 (p. 35): a potential of one agent that every vSr put lowers

Source: Dobrev, Flocchini, Královič and Santoro, TCS 472 (2013) 28–45. Split of hub #3245.

`vpPot N Δ m` = reserve `(NΔ+1)N` for the second epoch (dropped once `sr1 = sr2 = true`)
+ `N·(NΔ − tagged − #anchors)` + `N` + frame weights (remaining candidates on the Explore anchor,
`+1` for the candidate under test before Verify, `1` on each of `vStart vH vSr vSrWait`);
during R4 (`r4fin` in the stack) it is `(NΔ+1)N`, its value right after `r4fin`. Initial value
`2(NΔ+1)N`. Route for `vpPot_rule`: frame by frame under `VPInv` (`step1_inv`); a fresh
`exStart` only runs as the first frame of a step (`step1_ctl_top`), where the map is the stored
one (`hlen`, `hsh`: `|cands| ≤ len < N` and the untagged slot `(x,p)` gives `tagged < NΔ`);
`addNode`/`addQuasi` tag the untagged `(u,l1)` (`VPInv.anchor`, `VPInv.shape`); `vBack 0` only runs
first (`step1_ctl_top`), so its R4 trigger with `sr1 = sr2 = true` is excluded by `hvb`; the other
triggers (`r4auto`, `grab3`) need `sr1 = false` or `sr2 = false`; the vSr put removes the weight
of `vSr` (the only frame whose put `(true, none)` leaves `route _ :: vLoop :: _`); the guard keeps
the state.

| Source | Lean name | Status |
|---|---|---|
| initial memory | `vpPot_mem0` | PROVED |
| Alg. 3–4, R4: one step never raises the potential, a vSr put lowers it | `vpPot_rule` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolVerifyPutPot
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation TokensProtocolVerifyPutInv
open scoped Classical

/-- Number of tagged (safe or quasi-safe) ports of a local map. -/
def tagged (mp : List NodeRec) : ℕ :=
  (mp.map (fun nd => (nd.ports.filter (fun t => t.1 ≠ 0)).length)).sum

/-- Weight of a frame, `c` = number of remaining candidates of the running Explore: an anchor
carries the remaining candidates (plus one for the candidate under test before Verify), and the
Verify frames before the storeroom put carry that put. -/
def anW (c : ℕ) : Fr → ℕ
  | .exCand => c
  | .exAfter => c
  | .exBeta => c + 1
  | .bGo _ _ => c + 1
  | .bChk _ => c + 1
  | .vStart => 1
  | .vH => 1
  | .vSr => 1
  | .vSrWait => 1
  | _ => 0

/-- Total frame weight of a stack `l`, with `c` the number of remaining Explore candidates: the sum of `anW c` over the frames of `l`. This is the frame-weight summand of `vpPot`. -/
def stkW (c : ℕ) (l : List Fr) : ℕ := (l.map (anW c)).sum

/-- Number of anchor frames in a stack `l`, counted by `isAnchor`. In `vpPot` each anchor reduces the untagged-slot term, matching the tagged port it will add. -/
def nAnc (l : List Fr) : ℕ := l.countP isAnchor

/-- The potential: a reserve for the second epoch (until both storerooms are known or R4 has
run), `N` per untagged port slot of the at most `N·Δ` slots, one Explore's worth `N`, and the
frame weights. During R4 (stack holding `r4fin`) it is the value right after `r4fin`. -/
def vpPot (N Δ : ℕ) (m : Mem) : ℕ :=
  if Fr.r4fin ∈ m.stk then (N * Δ + 1) * N
  else (if m.sr1 = true ∧ m.sr2 = true then 0 else (N * Δ + 1) * N) +
    N * (N * Δ - (tagged m.map + nAnc m.stk)) + N + stkW m.ex.cands.length m.stk

/-- The potential of the initial memory `mem0` is twice the reserve `(N * Δ + 1) * N`, for every `N` and `Δ`. -/
theorem vpPot_mem0 (N Δ : ℕ) : vpPot N Δ mem0 = 2 * (N * Δ + 1) * N := by
  simp [vpPot, mem0, tagged, nAnc, stkW, anW, isAnchor]
  ring

/-! ## Bookkeeping of the potential -/

/-- Indicator of a storeroom put leaving `route _ :: vLoop :: _` (the vSr put). -/
noncomputable def ind (o : Option (Bool × Option ℕ)) (m' : Mem) : ℕ :=
  if o = some (true, none) ∧ ∃ q rest, m'.stk = Fr.route q :: Fr.vLoop :: rest then 1 else 0

/-- A frame result does not raise the potential `P`, and a vSr put lowers it. -/
def Good (N Δ P : ℕ) : Res → Prop
  | .act o _ _ m' => vpPot N Δ m' + ind o m' ≤ P
  | .ctl m' => vpPot N Δ m' ≤ P
  | .fin _ m' => vpPot N Δ m' ≤ P

/-- The stored map is small enough for a fresh Explore (`hlen`, `hsh` of `vpPot_rule`). -/
def Fresh (N Δ : ℕ) (m : Mem) : Prop :=
  m.map.length < N ∧ ∀ nd ∈ m.map, nd.ports.length = nd.deg ∧ nd.deg ≤ Δ

/-- The vSr-put indicator is `0` when the action output is `none`, since a vSr put has output `some (true, none)`. -/
theorem ind_none (m : Mem) : ind none m = 0 := by simp [ind]

/-- Widening the potential bound: a result that is `Good` against `P` is also `Good` against any `P'` with `P ≤ P'`. -/
theorem Good_mono {N Δ P P' : ℕ} {r : Res} (h : Good N Δ P r) (hp : P ≤ P') : Good N Δ P' r := by
  cases r <;> exact le_trans h hp

/-- A control result `.ctl m'` is `Good` against `P` as soon as the resulting potential `vpPot N Δ m'` does not exceed `P` (the hypothesis is written with a vacuous `+ 0`). -/
theorem g_ctl {N Δ P : ℕ} {m' : Mem} (h : vpPot N Δ m' + 0 ≤ P) : Good N Δ P (.ctl m') := by
  rw [Nat.add_zero] at h; exact h

/-- A finishing result `.fin g m'` is `Good` against `P` as soon as the resulting potential `vpPot N Δ m'` does not exceed `P`; the produced map `g` does not enter the bound. -/
theorem g_fin {N Δ P : ℕ} {g : GMap} {m' : Mem} (h : vpPot N Δ m' + 0 ≤ P) :
    Good N Δ P (.fin g m') := by
  rw [Nat.add_zero] at h; exact h

/-- An action result `.act o a wf m'` is `Good` against `P` when the potential does not exceed `P` and `hi` says the result is not the vSr put: the output is not `some (true, none)` leaving `route _ :: vLoop :: _`, so the indicator `ind` contributes `0`. -/
theorem g_act0 {N Δ P : ℕ} {o : Option (Bool × Option ℕ)} {a : GAct} {wf : List (Option ℕ)}
    {m' : Mem} (h : vpPot N Δ m' + 0 ≤ P)
    (hi : ¬(o = some (true, none) ∧ ∃ q rest, m'.stk = Fr.route q :: Fr.vLoop :: rest)) :
    Good N Δ P (.act o a wf m') := by
  show vpPot N Δ m' + ind o m' ≤ P
  unfold ind; rw [ite_eq_right hi]; exact h

/-- An action result `.act o a wf m'` is `Good` against `P` whenever `vpPot N Δ m' + 1 ≤ P`: the extra `1` covers the indicator `ind` in either case, whether or not the result is a vSr put. -/
theorem g_act1 {N Δ P : ℕ} {o : Option (Bool × Option ℕ)} {a : GAct} {wf : List (Option ℕ)}
    {m' : Mem} (h : vpPot N Δ m' + 1 ≤ P) : Good N Δ P (.act o a wf m') := by
  show vpPot N Δ m' + ind o m' ≤ P
  unfold ind; split <;> omega

/-- The anchor count of a cons stack splits into the anchor count of the singleton head stack plus the anchor count of the tail. -/
theorem nAnc_cons' (f : Fr) (l : List Fr) : nAnc (f :: l) = nAnc [f] + nAnc l := by
  simp [nAnc, List.countP_cons]; omega

/-- The frame weight of a cons stack splits into the weight of the singleton head stack plus the weight of the tail, at the same candidate count `c`. -/
theorem stkW_cons' (c : ℕ) (f : Fr) (l : List Fr) : stkW c (f :: l) = stkW c [f] + stkW c l := by
  simp [stkW]

/-- The anchor count is additive over concatenation of stacks. -/
theorem nAnc_append (a b : List Fr) : nAnc (a ++ b) = nAnc a + nAnc b := List.countP_append

/-- The frame weight of a concatenated stack is the sum of the frame weights of its parts, at the same number `c` of remaining Explore candidates. -/
theorem stkW_append (c : ℕ) (a b : List Fr) : stkW c (a ++ b) = stkW c a + stkW c b := by
  simp [stkW]

/-- A non-anchor frame has frame weight constant in `c` (0 or 1): `h` says `f` is not an Explore anchor, and `anW` gives weight `1` to `vStart`, `vH`, `vSr` and `vSrWait` and weight `0` to every other non-anchor frame, so `anW c f = anW c' f` for all `c` and `c'`. -/
theorem anW_indep {f : Fr} (h : isAnchor f = false) (c c' : ℕ) : anW c f = anW c' f := by
  cases f <;> simp_all [isAnchor, anW]

/-- If a stack has no anchor frames (`nAnc l = 0`), its total frame weight does not depend on the candidate count: each frame is non-anchor, so `anW_indep` applies frame by frame. -/
theorem stkW_noAnc (l : List Fr) (h : nAnc l = 0) (c c' : ℕ) : stkW c l = stkW c' l := by
  unfold stkW
  congr 1
  apply List.map_congr_left
  intro f hf
  apply anW_indep
  have := (List.countP_eq_zero.1 h) f hf
  simpa using this

/-- Filtering a stack to its level frames does not change the anchor count: every anchor frame (`exCand`, `exBeta`, `bGo`, `bChk`, `exAfter`) is a level frame, so `isLevel` drops no anchor. -/
theorem nAnc_filter (l : List Fr) : nAnc (l.filter isLevel) = nAnc l := by
  unfold nAnc
  rw [List.countP_filter]
  congr 1
  funext a
  cases a <;> rfl

/-- If the stack `fr :: m.stk` satisfies `VPInv` and the top frame `fr` is a mid frame (`isMid fr = true`), then the stack below it has no anchor frames: `rest_levels` leaves only `[mainLoop]` after filtering by `isLevel`, and `mainLoop` is not an anchor. -/
theorem nAnc_rest {m : Mem} {fr : Fr} (H : VPInv { m with stk := fr :: m.stk })
    (hm : isMid fr = true) : nAnc m.stk = 0 := by
  have := rest_levels H.levels hm
  rw [← nAnc_filter, this]; rfl

/-- If `fr :: m.stk` satisfies `VPInv` and the top frame is not an R4 frame (`isR4 fr = false`), then `Fr.r4fin` is not in the stack below: the `VPInv.r4` clause would otherwise require every frame, including `fr`, to be an R4 frame. -/
theorem noR4 {m : Mem} {fr : Fr} (H : VPInv { m with stk := fr :: m.stk }) (hf : isR4 fr = false) :
    Fr.r4fin ∉ m.stk := fun h => by
  have := H.r4 (List.mem_cons_of_mem _ h) fr List.mem_cons_self
  rw [hf] at this; exact absurd this (by decide)

/-- While R4 is running, i.e. `Fr.r4fin ∈ m.stk`, the potential is the reserve `(N * Δ + 1) * N`, regardless of the map, stack weights or storeroom flags. -/
theorem pot_R {N Δ : ℕ} {m : Mem} (h : Fr.r4fin ∈ m.stk) : vpPot N Δ m = (N * Δ + 1) * N := by
  unfold vpPot; rw [ite_eq_left h]

/-- If both storerooms are not yet known (`¬(m.sr1 = true ∧ m.sr2 = true)`), the potential is at least the reserve `(N * Δ + 1) * N`: either R4 is running, in which case `pot_R` applies, or the reserve term is present alongside the other (nonnegative) terms. -/
theorem pot_ge {N Δ : ℕ} {m : Mem} (h : ¬(m.sr1 = true ∧ m.sr2 = true)) :
    (N * Δ + 1) * N ≤ vpPot N Δ m := by
  unfold vpPot
  split
  · exact le_rfl
  · omega

/-- Entering a memory `m'` whose stack contains `Fr.r4fin` does not raise the potential above that of `m` with `fr` pushed: the new potential is the reserve by `pot_R`, and, since `hs` says the storerooms of `m` (unchanged by pushing `fr`) are not both known, `pot_ge` bounds the pushed potential below by the same reserve. -/
theorem potEnter {N Δ : ℕ} {m m' : Mem} {fr : Fr} (hr : Fr.r4fin ∈ m'.stk)
    (hs : ¬(m.sr1 = true ∧ m.sr2 = true)) :
    vpPot N Δ m' + 0 ≤ vpPot N Δ { m with stk := fr :: m.stk } := by
  rw [pot_R hr, Nat.add_zero]
  exact pot_ge (m := { m with stk := fr :: m.stk }) hs

/-- The general step: the new stack is `fs` on the stack below the frame `fr`. -/
theorem potPush {N Δ : ℕ} {m m' : Mem} {fr : Fr} {fs : List Fr} {d : ℕ}
    (hs : m'.stk = fs ++ m.stk)
    (hA : tagged m.map + nAnc [fr] ≤ tagged m'.map + nAnc fs)
    (hrest : stkW m'.ex.cands.length m.stk = stkW m.ex.cands.length m.stk)
    (hsr : m.sr1 = true ∧ m.sr2 = true → m'.sr1 = true ∧ m'.sr2 = true)
    (hfs : Fr.r4fin ∉ fs) (hfr : fr ≠ Fr.r4fin)
    (hw : stkW m'.ex.cands.length fs + d ≤ stkW m.ex.cands.length [fr])
    (hd : 0 < d → Fr.r4fin ∉ m.stk) :
    vpPot N Δ m' + d ≤ vpPot N Δ { m with stk := fr :: m.stk } := by
  by_cases hr : Fr.r4fin ∈ m.stk
  · have h1 : Fr.r4fin ∈ m'.stk := by rw [hs]; exact List.mem_append_right _ hr
    have h2 : Fr.r4fin ∈ ({ m with stk := fr :: m.stk } : Mem).stk := List.mem_cons_of_mem _ hr
    rw [pot_R h1, pot_R h2]
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · rw [h0, Nat.add_zero]
    · exact absurd hr (hd h0)
  · have h1 : Fr.r4fin ∉ m'.stk := by
      rw [hs]; simp only [List.mem_append, not_or]; exact ⟨hfs, hr⟩
    have h2 : Fr.r4fin ∉ ({ m with stk := fr :: m.stk } : Mem).stk := by
      simp only [List.mem_cons, not_or]; exact ⟨fun h => hfr h.symm, hr⟩
    have e1 : (if m'.sr1 = true ∧ m'.sr2 = true then 0 else (N * Δ + 1) * N) ≤
        (if m.sr1 = true ∧ m.sr2 = true then 0 else (N * Δ + 1) * N) := by
      by_cases hxy : m.sr1 = true ∧ m.sr2 = true
      · rw [ite_eq_left (hsr hxy), ite_eq_left hxy]
      · rw [ite_eq_right hxy]; split <;> omega
    unfold vpPot
    rw [ite_eq_right h1, ite_eq_right h2]
    dsimp only
    rw [hs, nAnc_append, stkW_append, nAnc_cons' fr m.stk, stkW_cons' _ fr m.stk, hrest]
    have e2 : N * (N * Δ - (tagged m'.map + (nAnc fs + nAnc m.stk))) ≤
        N * (N * Δ - (tagged m.map + (nAnc [fr] + nAnc m.stk))) :=
      Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (by omega) _)
    omega

/-! ## Tagged ports under `setPort`, `addNode`, `addQuasi`, `resetMap` -/

/-- Replacing the entry at index `x` (with `x < l.length`, so `l.getD x d` is the old entry) changes the sum of `f` over the list only by the new entry: the sum after the replacement plus `f` of the old entry equals the sum before plus `f a`. The default `d` is used only for the out-of-range case excluded by the hypothesis. -/
theorem sum_set_add {α : Type} (f : α → ℕ) (d : α) :
    ∀ (l : List α) (x : ℕ) (a : α), x < l.length →
      ((l.set x a).map f).sum + f (l.getD x d) = (l.map f).sum + f a
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | b :: l, 0, a, _ => by simp; omega
  | b :: l, x + 1, a, h => by
    have ih := sum_set_add f d l x a (by simpa using h)
    simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getD_cons_succ]
    omega

/-- Replacing the entry at index `p` (with `p < l.length`, so `l.getD p d` is the old entry) changes the length of the filtered list only by whether the new entry passes `q`: the filtered length after the replacement plus `1` if the old entry passes `q` equals the filtered length before plus `1` if `a` passes `q`. The default `d` is used only for the out-of-range case excluded by the hypothesis. -/
theorem flen_set {α : Type} (q : α → Bool) (d : α) :
    ∀ (l : List α) (p : ℕ) (a : α), p < l.length →
      ((l.set p a).filter q).length + (if q (l.getD p d) then 1 else 0) =
        (l.filter q).length + (if q a then 1 else 0)
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | b :: l, 0, a, _ => by
    simp only [List.set_cons_zero, List.getD_cons_zero, List.filter_cons]
    rcases ha : q a with _ | _ <;> rcases hb : q b with _ | _ <;> simp
  | b :: l, p + 1, a, h => by
    have ih := flen_set q d l p a (by simpa using h)
    simp only [List.set_cons_succ, List.getD_cons_succ, List.filter_cons]
    split <;> (try simp only [List.length_cons]) <;> omega

/-- Number of tagged ports of one node. -/
def tg (nd : NodeRec) : ℕ := (nd.ports.filter (fun t => t.1 ≠ 0)).length

/-- `tagged` counts tagged ports node by node: it is the sum over the map of `tg`, the number of ports with a nonzero first component. -/
theorem tagged_eq (mp : List NodeRec) : tagged mp = (mp.map tg).sum := rfl

/-- Replacing the entry at index `p` by the tagged value `val` (whose first component is nonzero, by `hv`) never decreases the number of tagged ports of `nd`: the old entry is either untagged, in which case the count rises by one, or already tagged, in which case it is unchanged. The second component says the count rises by exactly one when `p` is in range and the old entry at `p` is untagged, i.e. its first component is `0`. -/
theorem tg_set (nd : NodeRec) (p : ℕ) (val : ℕ × ℕ × ℕ) (hv : val.1 ≠ 0) :
    tg nd ≤ tg { nd with ports := nd.ports.set p val } ∧
    (p < nd.ports.length → (nd.ports.getD p (0, 0, 0)).1 = 0 →
      tg { nd with ports := nd.ports.set p val } = tg nd + 1) := by
  by_cases hp : p < nd.ports.length
  · have h := flen_set (fun t : ℕ × ℕ × ℕ => decide (t.1 ≠ 0)) (0, 0, 0) nd.ports p val hp
    simp only [tg]
    refine ⟨?_, fun _ h0 => ?_⟩
    · split at h <;> simp_all
    · simp_all
  · rw [List.set_eq_of_length_le (by omega)]
    exact ⟨le_rfl, fun h => absurd h hp⟩

/-- Writing a tagged value `val` (first component nonzero, by `hv`) at node `x`, port `p` of the map does not decrease the total number of tagged ports: `setPort` changes only node `x`, and `tg_set` shows that node's tagged count does not decrease. If `x` is out of range, `setPort` leaves the map unchanged. -/
theorem tagged_setPort_ge (mp : List NodeRec) (x p : ℕ) (val : ℕ × ℕ × ℕ) (hv : val.1 ≠ 0) :
    tagged mp ≤ tagged (setPort mp x p val) := by
  unfold setPort
  by_cases hx : x < mp.length
  · have h := sum_set_add tg default mp x { nodeAt mp x with ports := (nodeAt mp x).ports.set p val } hx
    have h2 := (tg_set (nodeAt mp x) p val hv).1
    dsimp only at h h2 ⊢
    rw [tagged_eq, tagged_eq]
    have : mp.getD x default = nodeAt mp x := rfl
    rw [this] at h
    omega
  · rw [List.set_eq_of_length_le (by omega)]

/-- Writing a tagged value `val` (first component nonzero, by `hv`) at node `x`, port `p` increases the total number of tagged ports by exactly one: `hx` puts `x` in range, `hp` puts `p` in range for that node, and `ht` says the old entry at `(x, p)` is untagged (`portTag` is its first component), so `tg_set` raises that node's count by one and every other node is unchanged. -/
theorem tagged_setPort_succ (mp : List NodeRec) (x p : ℕ) (val : ℕ × ℕ × ℕ) (hv : val.1 ≠ 0)
    (hx : x < mp.length) (hp : p < (nodeAt mp x).ports.length) (ht : portTag mp x p = 0) :
    tagged (setPort mp x p val) = tagged mp + 1 := by
  unfold setPort
  have h := sum_set_add tg default mp x { nodeAt mp x with ports := (nodeAt mp x).ports.set p val } hx
  have h2 := (tg_set (nodeAt mp x) p val hv).2 hp ht
  dsimp only at h h2 ⊢
  rw [tagged_eq, tagged_eq]
  have : mp.getD x default = nodeAt mp x := rfl
  rw [this] at h
  omega

/-- The number of tagged ports of a concatenated map is the sum of the numbers for the two parts, since `tagged` counts node by node. -/
theorem tagged_append (a b : List NodeRec) : tagged (a ++ b) = tagged a + tagged b := by
  simp [tagged]

/-- If the stack `fr :: m.stk` satisfies `VPInv` and its top frame `fr` is an anchor frame (`hfr`), then the memory's Explore state points at an untagged port: the `anchor` clause of `VPInv` gives `m.ex.u < m.map.length` and `portTag m.map m.ex.u m.ex.l1 = 0`, and the `shape` clause converts its bound by `deg` into the bound by `ports.length` used here. -/
theorem anchor_facts {m : Mem} {fr : Fr} (H : VPInv { m with stk := fr :: m.stk })
    (hfr : isAnchor fr = true) :
    m.ex.u < m.map.length ∧ m.ex.l1 < (nodeAt m.map m.ex.u).ports.length ∧
      portTag m.map m.ex.u m.ex.l1 = 0 := by
  obtain ⟨h1, h2, h3⟩ := H.anchor ⟨fr, List.mem_cons_self, hfr⟩
  refine ⟨h1, ?_, h3⟩
  rw [nodeAt_shape H.shape]; exact h2

/-- Adding a node (`addNode`) tags the Explore state's untagged port `(m.ex.u, m.ex.l1)` with first component `1` and appends a fresh node, so `tagged` rises by exactly one. Since the anchor frame `fr` contributes `nAnc [fr] = 1` on the left and the empty stack contributes `0` on the right, `tagged m.map + nAnc [fr] ≤ tagged (addNode m).map + nAnc []` follows. The hypotheses are the `VPInv` of `fr :: m.stk` and that `fr` is an anchor, which supply the in-range and untagged facts via `anchor_facts`. -/
theorem tag_addNode {m : Mem} {fr : Fr} (H : VPInv { m with stk := fr :: m.stk })
    (hfr : isAnchor fr = true) :
    tagged m.map + nAnc [fr] ≤ tagged (addNode m).map + nAnc ([] : List Fr) := by
  obtain ⟨h1, h2, h3⟩ := anchor_facts H hfr
  have e := tagged_setPort_succ m.map m.ex.u m.ex.l1 (1, m.map.length, m.ex.l2) (by simp) h1 h2 h3
  have hn : nAnc [fr] = 1 := by simp [nAnc, hfr]
  simp only [addNode, tagged_append, hn]
  simp only [nAnc, List.countP_nil]
  omega

/-- Making the quasi-safe port (`addQuasi`) tags the Explore state's untagged port `(m.ex.u, m.ex.l1)` with first component `2` and then writes a tagged value at `(m.ex.w, m.ex.l2)`. The first write already raises `tagged` by exactly one (by `tagged_setPort_succ`, using `anchor_facts`), and the second cannot decrease it (by `tagged_setPort_ge`), so `tagged m.map + nAnc [fr] ≤ tagged (addQuasi m).map + nAnc []`, where `nAnc [fr] = 1` for the anchor frame `fr` and `nAnc [] = 0`. -/
theorem tag_addQuasi {m : Mem} {fr : Fr} (H : VPInv { m with stk := fr :: m.stk })
    (hfr : isAnchor fr = true) :
    tagged m.map + nAnc [fr] ≤ tagged (addQuasi m).map + nAnc ([] : List Fr) := by
  obtain ⟨h1, h2, h3⟩ := anchor_facts H hfr
  have e := tagged_setPort_succ m.map m.ex.u m.ex.l1 (2, m.ex.w, m.ex.l2) (by simp) h1 h2 h3
  have e2 := tagged_setPort_ge (setPort m.map m.ex.u m.ex.l1 (2, m.ex.w, m.ex.l2)) m.ex.w m.ex.l2
    (2, m.ex.u, m.ex.l1) (by simp)
  have hn : nAnc [fr] = 1 := by simp [nAnc, hfr]
  simp only [addQuasi, hn]
  simp only [nAnc, List.countP_nil]
  omega

/-- Resetting the map (`resetMap`) leaves a single node whose ports are all `(0, 0, 0)`, hence untagged, or the empty map; in either case the number of tagged ports is `0`. -/
theorem tagged_reset (mp : List NodeRec) : tagged (resetMap mp) = 0 := by
  cases mp with
  | nil => rfl
  | cons nd t =>
    simp only [resetMap, tagged]
    have : ∀ n : ℕ, ((List.replicate n ((0 : ℕ), (0 : ℕ), (0 : ℕ))).filter
        (fun t => decide (t.1 ≠ 0))).length = 0 := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, List.filter_cons]
    simp [this]

/-- If every node of `mp` has `ports.length = deg` and `deg ≤ Δ`, then each node has at most `Δ` tagged ports (a filtered list is no longer than the list), so `tagged mp ≤ mp.length * Δ`. -/
theorem tagged_le (Δ : ℕ) : ∀ (mp : List NodeRec),
    (∀ nd ∈ mp, nd.ports.length = nd.deg ∧ nd.deg ≤ Δ) → tagged mp ≤ mp.length * Δ
  | [], _ => by simp [tagged]
  | nd :: t, h => by
    have ih := tagged_le Δ t (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have h1 := h nd List.mem_cons_self
    have h2 : tg nd ≤ nd.ports.length := List.length_filter_le _ _
    rw [tagged_eq] at ih ⊢
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Under the degree bound on every node of `mp`, together with `x < mp.length`, `p < (nodeAt mp x).deg` and `portTag mp x p = 0`, the count is strict: the in-range port `(x, p)` is untagged, so node `x` has at most `deg - 1 ≤ Δ - 1` tagged ports, one fewer than the `Δ` per node allowed by `tagged_le`. -/
theorem tagged_lt (Δ : ℕ) : ∀ (mp : List NodeRec) (x p : ℕ),
    (∀ nd ∈ mp, nd.ports.length = nd.deg ∧ nd.deg ≤ Δ) → x < mp.length →
      p < (nodeAt mp x).deg → portTag mp x p = 0 → tagged mp < mp.length * Δ
  | [], _, _, _, hx, _, _ => absurd hx (Nat.not_lt_zero _)
  | nd :: t, 0, p, h, _, hp, ht => by
    have h0 := tagged_le Δ t (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have h1 := h nd List.mem_cons_self
    have hnd : nodeAt (nd :: t) 0 = nd := rfl
    rw [hnd] at hp
    have hpt : portTag (nd :: t) 0 p = (nd.ports.getD p (0, 0, 0)).1 := rfl
    rw [hpt] at ht
    have h2 := (tg_set nd p (1, 0, 0) (by decide)).2 (by omega) ht
    have h3 : tg { nd with ports := nd.ports.set p (1, 0, 0) } ≤ nd.ports.length := by
      unfold tg; exact (List.length_filter_le _ _).trans (by simp)
    rw [tagged_eq] at h0 ⊢
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega
  | nd :: t, x + 1, p, h, hx, hp, ht => by
    have ih := tagged_lt Δ t x p (fun x hx => h x (List.mem_cons_of_mem _ hx))
      (by simpa using hx) hp ht
    have h1 := h nd List.mem_cons_self
    have h2 : tg nd ≤ nd.ports.length := List.length_filter_le _ _
    rw [tagged_eq] at ih ⊢
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- A fresh Explore: the anchor `exCand` with its `c' < N` candidates replaces `N` of the
untagged-slot term. -/
theorem potFresh {N Δ : ℕ} {m m' : Mem} {u l1 : ℕ}
    (H : VPInv { m with stk := Fr.exStart u l1 :: m.stk })
    (hs : m'.stk = Fr.exCand :: m.stk) (hmap : m'.map = m.map)
    (hsr : m'.sr1 = m.sr1 ∧ m'.sr2 = m.sr2) (hc : m'.ex.cands.length < N)
    (htg : tagged m.map < N * Δ) :
    vpPot N Δ m' + 0 ≤ vpPot N Δ { m with stk := Fr.exStart u l1 :: m.stk } := by
  have hr : Fr.r4fin ∉ m.stk := noR4 H rfl
  have h0 : nAnc m.stk = 0 := nAnc_rest H rfl
  have h1 : Fr.r4fin ∉ m'.stk := by rw [hs]; simp [hr]
  have h2 : Fr.r4fin ∉ ({ m with stk := Fr.exStart u l1 :: m.stk } : Mem).stk := by simp [hr]
  unfold vpPot
  rw [ite_eq_right h1, ite_eq_right h2, hs, hmap, hsr.1, hsr.2]
  dsimp only
  rw [nAnc_cons' Fr.exCand m.stk, nAnc_cons' (Fr.exStart u l1) m.stk, h0,
    stkW_cons' _ Fr.exCand m.stk, stkW_cons' _ (Fr.exStart u l1) m.stk,
    stkW_noAnc m.stk h0 m'.ex.cands.length m.ex.cands.length]
  have hn1 : nAnc [Fr.exCand] = 1 := rfl
  have hn2 : nAnc [Fr.exStart u l1] = 0 := rfl
  have hw1 : stkW m'.ex.cands.length [Fr.exCand] = m'.ex.cands.length := by simp [stkW, anW]
  have hw2 : stkW m.ex.cands.length [Fr.exStart u l1] = 0 := rfl
  simp only [hn1, hn2, hw1, hw2, Nat.add_zero, Nat.zero_add]
  have e : N * (N * Δ - tagged m.map) = N * (N * Δ - (tagged m.map + 1)) + N := by
    rw [show N * Δ - tagged m.map = N * Δ - (tagged m.map + 1) + 1 by omega, Nat.mul_add,
      Nat.mul_one]
  omega

/-! ## One frame -/

/-- One step of the `mainLoop` frame, from a memory whose stack is `Fr.mainLoop :: m.stk` satisfying `VPInv` (the hypothesis `_H`), is `Good` with respect to the potential of that pushed memory: every branch of `step1` for `mainLoop` is discharged by `potPush`, so the resulting potential (plus the `ind` term for an action result) does not exceed `vpPot N Δ { m with stk := Fr.mainLoop :: m.stk }`. -/
theorem p_mainLoop (N Δ : ℕ) (v : NView) (m : Mem) 
    (_H : VPInv { m with stk := Fr.mainLoop :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := Fr.mainLoop :: m.stk }) (step1 N Δ v m Fr.mainLoop) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))

/-- One step of the `home` frame, from a memory whose stack is `Fr.home :: m.stk` satisfying `VPInv` (the hypothesis `_H`), is `Good` with respect to the potential of that pushed memory: every branch of `step1` for `home` is discharged by `potPush`, so the resulting potential (plus the `ind` term for an action result) does not exceed `vpPot N Δ { m with stk := Fr.home :: m.stk }`. -/
theorem p_home (N Δ : ℕ) (v : NView) (m : Mem) 
    (_H : VPInv { m with stk := Fr.home :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := Fr.home :: m.stk }) (step1 N Δ v m Fr.home) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))

/-- One step of the `route` frame, from a memory whose stack is `(Fr.route ps) :: m.stk` satisfying `VPInv` (the hypothesis `_H`), is `Good` with respect to the potential of that pushed memory: every branch of `step1` for `route` is discharged by `potPush`, so the resulting potential (plus the `ind` term for an action result) does not exceed `vpPot N Δ { m with stk := (Fr.route ps) :: m.stk }`. `ps` is the remaining route list carried by the frame. -/
theorem p_route (N Δ : ℕ) (v : NView) (m : Mem) (ps : List ℕ)
    (_H : VPInv { m with stk := (Fr.route ps) :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := (Fr.route ps) :: m.stk }) (step1 N Δ v m (Fr.route ps)) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))

/-- One step of the `scan` frame, from a memory whose stack is `(Fr.scan x here prog) :: m.stk` satisfying `VPInv` (the hypothesis `_H`), is `Good` with respect to the potential of that pushed memory: every branch of `step1` for `scan` is discharged by `potPush`, so the resulting potential (plus the `ind` term for an action result) does not exceed `vpPot N Δ { m with stk := (Fr.scan x here prog) :: m.stk }`. `x` is the scan index, and `here`/`prog` record whether the agent is at the target node and whether it is in progress. -/
theorem p_scan (N Δ : ℕ) (v : NView) (m : Mem) (x : ℕ) (here prog : Bool)
    (_H : VPInv { m with stk := (Fr.scan x here prog) :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := (Fr.scan x here prog) :: m.stk }) (step1 N Δ v m (Fr.scan x here prog)) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))

/-- One step of the `ini0` frame, from a memory whose stack is `Fr.ini0 :: m.stk` satisfying `VPInv` (the hypothesis `_H`), is `Good` with respect to the potential of that pushed memory: every branch of `step1` for `ini0` is discharged by `potPush`, so the resulting potential (plus the `ind` term for an action result) does not exceed `vpPot N Δ { m with stk := Fr.ini0 :: m.stk }`. -/
theorem p_ini0 (N Δ : ℕ) (v : NView) (m : Mem) 
    (_H : VPInv { m with stk := Fr.ini0 :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := Fr.ini0 :: m.stk }) (step1 N Δ v m Fr.ini0) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done) | (have h0 := List.isEmpty_iff.1 ‹m.map.isEmpty = true›; simp [push, nAnc, isAnchor, h0, tagged]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done) | (have h0 := List.isEmpty_iff.1 ‹m.map.isEmpty = true›; simp [push, nAnc, isAnchor, h0, tagged]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done) | (have h0 := List.isEmpty_iff.1 ‹m.map.isEmpty = true›; simp [push, nAnc, isAnchor, h0, tagged]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done) | (have h0 := List.isEmpty_iff.1 ‹m.map.isEmpty = true›; simp [push, nAnc, isAnchor, h0, tagged]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done) | (have h0 := List.isEmpty_iff.1 ‹m.map.isEmpty = true›; simp [push, nAnc, isAnchor, h0, tagged]; done)))

/-- One step of the `ini1` frame, from a memory whose stack is `(Fr.ini1 x) :: m.stk` satisfying `VPInv` (the hypothesis `_H`), is `Good` with respect to the potential of that pushed memory: every branch of `step1` for `ini1` is discharged by `potPush`, so the resulting potential (plus the `ind` term for an action result) does not exceed `vpPot N Δ { m with stk := (Fr.ini1 x) :: m.stk }`. `x` is the node index carried by the frame. -/
theorem p_ini1 (N Δ : ℕ) (v : NView) (m : Mem) (x : ℕ)
    (_H : VPInv { m with stk := (Fr.ini1 x) :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := (Fr.ini1 x) :: m.stk }) (step1 N Δ v m (Fr.ini1 x)) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))

/-- One step of the `cs0` frame, from a memory whose stack is `(Fr.cs0 l ini) :: m.stk` satisfying `VPInv` (the hypothesis `_H`), is `Good` with respect to the potential of that pushed memory: every branch of `step1` for `cs0` is discharged by `potPush`, so the resulting potential (plus the `ind` term for an action result) does not exceed `vpPot N Δ { m with stk := (Fr.cs0 l ini) :: m.stk }`. `l` is the length parameter, and `ini` records whether this is the initial check. -/
theorem p_cs0 (N Δ : ℕ) (v : NView) (m : Mem) (l : ℕ) (ini : Bool)
    (_H : VPInv { m with stk := (Fr.cs0 l ini) :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := (Fr.cs0 l ini) :: m.stk }) (step1 N Δ v m (Fr.cs0 l ini)) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))

/-- One step of the `cs1` frame, from a memory whose stack is `(Fr.cs1 l ini) :: m.stk` satisfying `VPInv` (the hypothesis `_H`), is `Good` with respect to the potential of that pushed memory: every branch of `step1` for `cs1` is discharged by `potPush`, so the resulting potential (plus the `ind` term for an action result) does not exceed `vpPot N Δ { m with stk := (Fr.cs1 l ini) :: m.stk }`. `l` is the length parameter, and `ini` records whether this is the initial check. -/
theorem p_cs1 (N Δ : ℕ) (v : NView) (m : Mem) (l : ℕ) (ini : Bool)
    (_H : VPInv { m with stk := (Fr.cs1 l ini) :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := (Fr.cs1 l ini) :: m.stk }) (step1 N Δ v m (Fr.cs1 l ini)) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))

/-- One step of the `cs2` frame, from a memory whose stack is `(Fr.cs2 l ini) :: m.stk` satisfying `VPInv` (the hypothesis `_H`), is `Good` with respect to the potential of that pushed memory: every branch of `step1` for `cs2` is discharged by `potPush`, so the resulting potential (plus the `ind` term for an action result) does not exceed `vpPot N Δ { m with stk := (Fr.cs2 l ini) :: m.stk }`. `l` is the length parameter, and `ini` records whether this is the initial check. -/
theorem p_cs2 (N Δ : ℕ) (v : NView) (m : Mem) (l : ℕ) (ini : Bool)
    (_H : VPInv { m with stk := (Fr.cs2 l ini) :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := (Fr.cs2 l ini) :: m.stk }) (step1 N Δ v m (Fr.cs2 l ini)) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))

/-- One step of the `cs3` frame, from a memory whose stack is `(Fr.cs3 l) :: m.stk` satisfying `VPInv` (the hypothesis `_H`), is `Good` with respect to the potential of that pushed memory: every branch of `step1` for `cs3` is discharged by `potPush`, so the resulting potential (plus the `ind` term for an action result) does not exceed `vpPot N Δ { m with stk := (Fr.cs3 l) :: m.stk }`. `l` is the length parameter carried by the frame. -/
theorem p_cs3 (N Δ : ℕ) (v : NView) (m : Mem) (l : ℕ)
    (_H : VPInv { m with stk := (Fr.cs3 l) :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := (Fr.cs3 l) :: m.stk }) (step1 N Δ v m (Fr.cs3 l)) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))

/-- One step of the `exBeta` frame, from a memory whose stack is `Fr.exBeta :: m.stk` satisfying `VPInv` (the hypothesis `_H`), is `Good` with respect to the potential of that pushed memory: every branch of `step1` for `exBeta` is discharged by `potPush`, so the resulting potential (plus the `ind` term for an action result) does not exceed `vpPot N Δ { m with stk := Fr.exBeta :: m.stk }`. -/
theorem p_exBeta (N Δ : ℕ) (v : NView) (m : Mem) 
    (_H : VPInv { m with stk := Fr.exBeta :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := Fr.exBeta :: m.stk }) (step1 N Δ v m Fr.exBeta) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))

/-- One step of the `bGo` frame, from a memory whose stack is `(Fr.bGo j lp) :: m.stk` satisfying `VPInv` (the hypothesis `_H`), is `Good` with respect to the potential of that pushed memory: every branch of `step1` for `bGo` is discharged by `potPush`, so the resulting potential (plus the `ind` term for an action result) does not exceed `vpPot N Δ { m with stk := (Fr.bGo j lp) :: m.stk }`. `j` and `lp` are the index and last-port parameters carried by the frame. -/
theorem p_bGo (N Δ : ℕ) (v : NView) (m : Mem) (j lp : ℕ)
    (_H : VPInv { m with stk := (Fr.bGo j lp) :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := (Fr.bGo j lp) :: m.stk }) (step1 N Δ v m (Fr.bGo j lp)) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))

/-- One step of the `bChk` frame, from a memory whose stack is `(Fr.bChk j) :: m.stk` satisfying `VPInv` (the hypothesis `_H`), is `Good` with respect to the potential of that pushed memory: every branch of `step1` for `bChk` is discharged by `potPush`, so the resulting potential (plus the `ind` term for an action result) does not exceed `vpPot N Δ { m with stk := (Fr.bChk j) :: m.stk }`. `j` is the index carried by the frame. -/
theorem p_bChk (N Δ : ℕ) (v : NView) (m : Mem) (j : ℕ)
    (_H : VPInv { m with stk := (Fr.bChk j) :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := (Fr.bChk j) :: m.stk }) (step1 N Δ v m (Fr.bChk j)) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))

/-- One step of the `cyc` frame, from a memory whose stack is `(Fr.cyc fwd j left) :: m.stk` satisfying `VPInv` (the hypothesis `_H`), is `Good` with respect to the potential of that pushed memory: every branch of `step1` for `cyc` is discharged by `potPush`, so the resulting potential (plus the `ind` term for an action result) does not exceed `vpPot N Δ { m with stk := (Fr.cyc fwd j left) :: m.stk }`. `fwd` records the direction, `j` is the index, and `left` counts the remaining steps. -/
theorem p_cyc (N Δ : ℕ) (v : NView) (m : Mem) (fwd : Bool) (j left : ℕ)
    (_H : VPInv { m with stk := (Fr.cyc fwd j left) :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := (Fr.cyc fwd j left) :: m.stk }) (step1 N Δ v m (Fr.cyc fwd j left)) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))

/-- One step of the ``Fr.bWait o`` frame, from a memory whose stack is the frame consed onto `m.stk` and satisfies `VPInv` (the hypothesis `_H`), is `Good` with respect to the potential of that pushed memory: the resulting potential (plus the `ind` term for an action result) does not exceed `vpPot N Δ` of the pushed memory. `o` is the natural parameter carried by the frame; `anW` gives this frame weight `0`.--/
theorem p_bWait (N Δ : ℕ) (v : NView) (m : Mem) (o : ℕ)
    (_H : VPInv { m with stk := (Fr.bWait o) :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := (Fr.bWait o) :: m.stk }) (step1 N Δ v m (Fr.bWait o)) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))

/-- One step of the ``Fr.bBack`` frame, from a memory whose stack is the frame consed onto `m.stk` and satisfies `VPInv` (the hypothesis `_H`), is `Good` with respect to the potential of that pushed memory: the resulting potential (plus the `ind` term for an action result) does not exceed `vpPot N Δ` of the pushed memory. `anW` gives this frame weight `0`.--/
theorem p_bBack (N Δ : ℕ) (v : NView) (m : Mem) 
    (_H : VPInv { m with stk := Fr.bBack :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := Fr.bBack :: m.stk }) (step1 N Δ v m Fr.bBack) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))

/-- One step of the ``Fr.exAfter`` frame, from a memory whose stack is the frame consed onto `m.stk` and satisfies `VPInv` (the hypothesis `_H`), is `Good` with respect to the potential of that pushed memory: the resulting potential (plus the `ind` term for an action result) does not exceed `vpPot N Δ` of the pushed memory. `exAfter` is an Explore anchor: `anW` gives it the remaining candidate count `m.ex.cands.length`, and the hypothesis `H` supplies the `VPInv` facts used when `addQuasi` tags the anchor port.--/
theorem p_exAfter (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.exAfter :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := Fr.exAfter :: m.stk }) (step1 N Δ v m Fr.exAfter) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl (tag_addQuasi H rfl) rfl (fun h => h) ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [stkW, anW]; done)))

/-- One step of the ``Fr.vStart`` frame, from a memory whose stack is the frame consed onto `m.stk` and satisfies `VPInv` (the hypothesis `_H`), is `Good` with respect to the potential of that pushed memory: the resulting potential (plus the `ind` term for an action result) does not exceed `vpPot N Δ` of the pushed memory. `anW` gives this Verify frame weight `1`.--/
theorem p_vStart (N Δ : ℕ) (v : NView) (m : Mem) 
    (_H : VPInv { m with stk := Fr.vStart :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := Fr.vStart :: m.stk }) (step1 N Δ v m Fr.vStart) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))

/-- One step of the ``Fr.vH`` frame, from a memory whose stack is the frame consed onto `m.stk` and satisfies `VPInv` (the hypothesis `_H`), is `Good` with respect to the potential of that pushed memory: the resulting potential (plus the `ind` term for an action result) does not exceed `vpPot N Δ` of the pushed memory. `anW` gives this Verify frame weight `1`.--/
theorem p_vH (N Δ : ℕ) (v : NView) (m : Mem) 
    (_H : VPInv { m with stk := Fr.vH :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := Fr.vH :: m.stk }) (step1 N Δ v m Fr.vH) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))

/-- One step of the ``Fr.vSr`` frame, from a memory whose stack is the frame consed onto `m.stk` and satisfies `VPInv` (the hypothesis `_H`), is `Good` with respect to the potential of that pushed memory: the resulting potential (plus the `ind` term for an action result) does not exceed `vpPot N Δ` of the pushed memory. `anW` gives this Verify frame weight `1`; this is the frame whose storeroom put is detected by `ind`, so the proof allows the extra `1` of slack via `g_act1` (with `noR4` for the hypothesis `H`).--/
theorem p_vSr (N Δ : ℕ) (v : NView) (m : Mem) 
    (H : VPInv { m with stk := Fr.vSr :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := Fr.vSr :: m.stk }) (step1 N Δ v m Fr.vSr) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act1 (potPush (d := 1) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun _ => noR4 H rfl)) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))

/-- One step of the ``Fr.vSrWait`` frame, from a memory whose stack is the frame consed onto `m.stk` and satisfies `VPInv` (the hypothesis `_H`), is `Good` with respect to the potential of that pushed memory: the resulting potential (plus the `ind` term for an action result) does not exceed `vpPot N Δ` of the pushed memory. `anW` gives this Verify frame weight `1`.--/
theorem p_vSrWait (N Δ : ℕ) (v : NView) (m : Mem) 
    (_H : VPInv { m with stk := Fr.vSrWait :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := Fr.vSrWait :: m.stk }) (step1 N Δ v m Fr.vSrWait) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))

/-- One step of the ``Fr.vLoop`` frame, from a memory whose stack is the frame consed onto `m.stk` and satisfies `VPInv` (the hypothesis `_H`), is `Good` with respect to the potential of that pushed memory: the resulting potential (plus the `ind` term for an action result) does not exceed `vpPot N Δ` of the pushed memory. `anW` gives this Verify frame weight `0`.--/
theorem p_vLoop (N Δ : ℕ) (v : NView) (m : Mem) 
    (_H : VPInv { m with stk := Fr.vLoop :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := Fr.vLoop :: m.stk }) (step1 N Δ v m Fr.vLoop) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))

/-- One step of the ``Fr.vOther`` frame, from a memory whose stack is the frame consed onto `m.stk` and satisfies `VPInv` (the hypothesis `_H`), is `Good` with respect to the potential of that pushed memory: the resulting potential (plus the `ind` term for an action result) does not exceed `vpPot N Δ` of the pushed memory. `anW` gives this Verify frame weight `0`.--/
theorem p_vOther (N Δ : ℕ) (v : NView) (m : Mem) 
    (_H : VPInv { m with stk := Fr.vOther :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := Fr.vOther :: m.stk }) (step1 N Δ v m Fr.vOther) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))

/-- One step of the ``Fr.vH13`` frame, from a memory whose stack is the frame consed onto `m.stk` and satisfies `VPInv` (the hypothesis `_H`), is `Good` with respect to the potential of that pushed memory: the resulting potential (plus the `ind` term for an action result) does not exceed `vpPot N Δ` of the pushed memory. `anW` gives this Verify frame weight `0`.--/
theorem p_vH13 (N Δ : ℕ) (v : NView) (m : Mem) 
    (_H : VPInv { m with stk := Fr.vH13 :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := Fr.vH13 :: m.stk }) (step1 N Δ v m Fr.vH13) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))

/-- One step of the ``(Fr.vFwd j)`` frame, from a memory whose stack is the frame consed onto `m.stk` and satisfies `VPInv` (the hypothesis `_H`), is `Good` with respect to the potential of that pushed memory: the resulting potential (plus the `ind` term for an action result) does not exceed `vpPot N Δ` of the pushed memory. `j` is the natural parameter carried by the frame; `anW` gives this frame weight `0`.--/
theorem p_vFwd (N Δ : ℕ) (v : NView) (m : Mem) (j : ℕ)
    (_H : VPInv { m with stk := (Fr.vFwd j) :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := (Fr.vFwd j) :: m.stk }) (step1 N Δ v m (Fr.vFwd j)) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))

/-- One step of the ``(Fr.vBack j)`` frame, from a memory whose stack is the frame consed onto `m.stk` and satisfies `VPInv` (the hypothesis `_H`), is `Good` with respect to the potential of that pushed memory: the resulting potential (plus the `ind` term for an action result) does not exceed `vpPot N Δ` of the pushed memory. `j` is the natural parameter carried by the frame. The extra hypothesis `hb` guards the `j = 0` case: when both storerooms are known (`m.sr1` and `m.sr2` are `true`), the view has a token at the centre (`tok v none > 0`), ruling out the no-centre-token branch that would enter R4.--/
theorem p_vBack (N Δ : ℕ) (v : NView) (m : Mem) (j : ℕ)
    (_H : VPInv { m with stk := (Fr.vBack j) :: m.stk })
    (hb : j = 0 → m.sr1 = true → m.sr2 = true → 0 < tok v none) :
    Good N Δ (vpPot N Δ { m with stk := (Fr.vBack j) :: m.stk }) (step1 N Δ v m (Fr.vBack j)) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potEnter ?_ (fun h => absurd (hb ‹j = 0› h.1 h.2) ?_)) <;> (first | (simp; done) | omega))

/-- One step of the ``Fr.grab0`` frame, from a memory whose stack is the frame consed onto `m.stk` and satisfies `VPInv` (the hypothesis `_H`), is `Good` with respect to the potential of that pushed memory: the resulting potential (plus the `ind` term for an action result) does not exceed `vpPot N Δ` of the pushed memory. `anW` gives this frame weight `0`. -/
theorem p_grab0 (N Δ : ℕ) (v : NView) (m : Mem) 
    (_H : VPInv { m with stk := Fr.grab0 :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := Fr.grab0 :: m.stk }) (step1 N Δ v m Fr.grab0) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))

/-- One step of the ``Fr.grab1`` frame, from a memory whose stack is the frame consed onto `m.stk` and satisfies `VPInv` (the hypothesis `_H`), is `Good` with respect to the potential of that pushed memory: the resulting potential (plus the `ind` term for an action result) does not exceed `vpPot N Δ` of the pushed memory. `anW` gives this frame weight `0`. -/
theorem p_grab1 (N Δ : ℕ) (v : NView) (m : Mem) 
    (_H : VPInv { m with stk := Fr.grab1 :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := Fr.grab1 :: m.stk }) (step1 N Δ v m Fr.grab1) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))

/-- One step of the ``Fr.grab2`` frame, from a memory whose stack is the frame consed onto `m.stk` and satisfies `VPInv` (the hypothesis `_H`), is `Good` with respect to the potential of that pushed memory: the resulting potential (plus the `ind` term for an action result) does not exceed `vpPot N Δ` of the pushed memory. `anW` gives this frame weight `0`. -/
theorem p_grab2 (N Δ : ℕ) (v : NView) (m : Mem) 
    (_H : VPInv { m with stk := Fr.grab2 :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := Fr.grab2 :: m.stk }) (step1 N Δ v m Fr.grab2) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))

/-- One step of the ``Fr.grab3`` frame, from a memory whose stack is the frame consed onto `m.stk` and satisfies `VPInv` (the hypothesis `_H`), is `Good` with respect to the potential of that pushed memory: the resulting potential (plus the `ind` term for an action result) does not exceed `vpPot N Δ` of the pushed memory. `anW` gives this frame weight `0`. -/
theorem p_grab3 (N Δ : ℕ) (v : NView) (m : Mem) 
    (_H : VPInv { m with stk := Fr.grab3 :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := Fr.grab3 :: m.stk }) (step1 N Δ v m Fr.grab3) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potEnter ?_ (fun h => ?_)) ?_ <;> (first | (simp; done) | (simp_all; done)))

/-- One step of the ``Fr.sus0`` frame, from a memory whose stack is the frame consed onto `m.stk` and satisfies `VPInv` (the hypothesis `_H`), is `Good` with respect to the potential of that pushed memory: the resulting potential (plus the `ind` term for an action result) does not exceed `vpPot N Δ` of the pushed memory. `anW` gives this frame weight `0`. -/
theorem p_sus0 (N Δ : ℕ) (v : NView) (m : Mem) 
    (_H : VPInv { m with stk := Fr.sus0 :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := Fr.sus0 :: m.stk }) (step1 N Δ v m Fr.sus0) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))

/-- One step of the ``Fr.sus1`` frame, from a memory whose stack is the frame consed onto `m.stk` and satisfies `VPInv` (the hypothesis `_H`), is `Good` with respect to the potential of that pushed memory: the resulting potential (plus the `ind` term for an action result) does not exceed `vpPot N Δ` of the pushed memory. `anW` gives this frame weight `0`. -/
theorem p_sus1 (N Δ : ℕ) (v : NView) (m : Mem) 
    (_H : VPInv { m with stk := Fr.sus1 :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := Fr.sus1 :: m.stk }) (step1 N Δ v m Fr.sus1) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))

/-- One step of the ``Fr.sus2`` frame, from a memory whose stack is the frame consed onto `m.stk` and satisfies `VPInv` (the hypothesis `_H`), is `Good` with respect to the potential of that pushed memory: the resulting potential (plus the `ind` term for an action result) does not exceed `vpPot N Δ` of the pushed memory. `anW` gives this frame weight `0`. -/
theorem p_sus2 (N Δ : ℕ) (v : NView) (m : Mem) 
    (_H : VPInv { m with stk := Fr.sus2 :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := Fr.sus2 :: m.stk }) (step1 N Δ v m Fr.sus2) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))

/-- One step of the ``Fr.sus3`` frame, from a memory whose stack is the frame consed onto `m.stk` and satisfies `VPInv` (the hypothesis `_H`), is `Good` with respect to the potential of that pushed memory: the resulting potential (plus the `ind` term for an action result) does not exceed `vpPot N Δ` of the pushed memory. `anW` gives this frame weight `0`. -/
theorem p_sus3 (N Δ : ℕ) (v : NView) (m : Mem) 
    (_H : VPInv { m with stk := Fr.sus3 :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := Fr.sus3 :: m.stk }) (step1 N Δ v m Fr.sus3) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))

/-- One step of the ``Fr.sus4`` frame, from a memory whose stack is the frame consed onto `m.stk` and satisfies `VPInv` (the hypothesis `_H`), is `Good` with respect to the potential of that pushed memory: the resulting potential (plus the `ind` term for an action result) does not exceed `vpPot N Δ` of the pushed memory. `anW` gives this frame weight `0`. -/
theorem p_sus4 (N Δ : ℕ) (v : NView) (m : Mem) 
    (_H : VPInv { m with stk := Fr.sus4 :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := Fr.sus4 :: m.stk }) (step1 N Δ v m Fr.sus4) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))

/-- One step of the ``Fr.sus5`` frame, from a memory whose stack is the frame consed onto `m.stk` and satisfies `VPInv` (the hypothesis `_H`), is `Good` with respect to the potential of that pushed memory: the resulting potential (plus the `ind` term for an action result) does not exceed `vpPot N Δ` of the pushed memory. `anW` gives this frame weight `0`. -/
theorem p_sus5 (N Δ : ℕ) (v : NView) (m : Mem) 
    (_H : VPInv { m with stk := Fr.sus5 :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := Fr.sus5 :: m.stk }) (step1 N Δ v m Fr.sus5) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))

/-- One step of the ``Fr.wk0`` frame, from a memory whose stack is the frame consed onto `m.stk` and satisfies `VPInv` (the hypothesis `_H`), is `Good` with respect to the potential of that pushed memory: the resulting potential (plus the `ind` term for an action result) does not exceed `vpPot N Δ` of the pushed memory. `anW` gives this frame weight `0`. -/
theorem p_wk0 (N Δ : ℕ) (v : NView) (m : Mem) 
    (_H : VPInv { m with stk := Fr.wk0 :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := Fr.wk0 :: m.stk }) (step1 N Δ v m Fr.wk0) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))

/-- One step of the ``Fr.wk1`` frame, from a memory whose stack is the frame consed onto `m.stk` and satisfies `VPInv` (the hypothesis `_H`), is `Good` with respect to the potential of that pushed memory: the resulting potential (plus the `ind` term for an action result) does not exceed `vpPot N Δ` of the pushed memory. `anW` gives this frame weight `0`. -/
theorem p_wk1 (N Δ : ℕ) (v : NView) (m : Mem) 
    (_H : VPInv { m with stk := Fr.wk1 :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := Fr.wk1 :: m.stk }) (step1 N Δ v m Fr.wk1) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))

theorem p_r4go (N Δ : ℕ) (v : NView) (m : Mem) (wake : Bool)
    (_H : VPInv { m with stk := (Fr.r4go wake) :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := (Fr.r4go wake) :: m.stk }) (step1 N Δ v m (Fr.r4go wake)) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))

theorem p_r4take (N Δ : ℕ) (v : NView) (m : Mem) 
    (_H : VPInv { m with stk := Fr.r4take :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := Fr.r4take :: m.stk }) (step1 N Δ v m Fr.r4take) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))

theorem p_r4grab (N Δ : ℕ) (v : NView) (m : Mem) (wake : Bool)
    (_H : VPInv { m with stk := (Fr.r4grab wake) :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := (Fr.r4grab wake) :: m.stk }) (step1 N Δ v m (Fr.r4grab wake)) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))

theorem p_r4wake (N Δ : ℕ) (v : NView) (m : Mem) (wake : Bool)
    (_H : VPInv { m with stk := (Fr.r4wake wake) :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := (Fr.r4wake wake) :: m.stk }) (step1 N Δ v m (Fr.r4wake wake)) := by
  simp only [step1]
  (repeat' split) <;> first
    | (refine g_ctl (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_ctl (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_fin (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
    | (refine g_act0 (potPush (fs := []) rfl ?_ rfl ?_ ?_ ?_ ?_ (fun h => absurd h (Nat.lt_irrefl 0))) ?_ <;> (first | (simp [push, nAnc, isAnchor, stkW, anW]; done) | (simp [push, nAnc, isAnchor, stkW, anW]; omega) | (intro h; simp [push, h.1, h.2]; done)))
theorem p_exStart (N Δ : ℕ) (v : NView) (m : Mem) (u l1 : ℕ)
    (H : VPInv { m with stk := (Fr.exStart u l1) :: m.stk })
    (hx : m.abort = false → Fresh N Δ m) :
    Good N Δ (vpPot N Δ { m with stk := (Fr.exStart u l1) :: m.stk })
      (step1 N Δ v m (Fr.exStart u l1)) := by
  simp only [step1]
  split
  next ha =>
    exact g_ctl (potPush (fs := []) rfl (by simp [nAnc, isAnchor]) rfl (fun h => h) (by simp)
      (by simp) (by simp [stkW, anW]) (fun h => absurd h (Nat.lt_irrefl 0)))
  next ha =>
    have hab : m.abort = false := by simpa using ha
    obtain ⟨hlen, hsh⟩ := hx hab
    obtain ⟨hu, hp, ht⟩ := H.exStart u l1 List.mem_cons_self
    have htg : tagged m.map < N * Δ :=
      lt_of_lt_of_le (tagged_lt Δ m.map u l1 hsh hu hp ht) (Nat.mul_le_mul_right _ hlen.le)
    refine g_ctl (potFresh H rfl rfl ⟨rfl, rfl⟩ ?_ htg)
    show ((List.range m.map.length).filter _).length < N
    exact lt_of_le_of_lt (List.length_filter_le _ _) (by simpa using hlen)

theorem p_exCand (N Δ : ℕ) (v : NView) (m : Mem)
    (H : VPInv { m with stk := Fr.exCand :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := Fr.exCand :: m.stk }) (step1 N Δ v m Fr.exCand) := by
  simp only [step1]
  split
  next h =>
    exact g_ctl (potPush (fs := []) rfl (tag_addNode H rfl) rfl (fun h => h) (by simp) (by simp)
      (by simp [stkW, anW]) (fun h => absurd h (Nat.lt_irrefl 0)))
  next x rest h =>
    exact g_ctl (potPush rfl (by simp [push, nAnc, isAnchor]) (stkW_noAnc _ (nAnc_rest H rfl) _ _)
      (by intro h; simp [push, h.1, h.2]) (by simp) (by simp) (by simp [push, stkW, anW, h])
      (fun h => absurd h (Nat.lt_irrefl 0)))

theorem p_r4fin (N Δ : ℕ) (v : NView) (m : Mem)
    (_H : VPInv { m with stk := Fr.r4fin :: m.stk }) :
    Good N Δ (vpPot N Δ { m with stk := Fr.r4fin :: m.stk }) (step1 N Δ v m Fr.r4fin) := by
  simp only [step1]
  refine g_ctl (le_of_eq ?_)
  rw [pot_R (m := { m with stk := Fr.r4fin :: m.stk }) List.mem_cons_self]
  unfold vpPot
  simp [tagged_reset, nAnc, stkW, anW, isAnchor]
  ring

theorem step1_pot (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr)
    (H : VPInv { m with stk := fr :: m.stk })
    (hx : ∀ u l1, fr = Fr.exStart u l1 → m.abort = false → Fresh N Δ m)
    (hb : fr = Fr.vBack 0 → m.sr1 = true → m.sr2 = true → 0 < tok v none) :
    Good N Δ (vpPot N Δ { m with stk := fr :: m.stk }) (step1 N Δ v m fr) := by
  cases fr
  case mainLoop  => exact p_mainLoop N Δ v m H
  case home  => exact p_home N Δ v m H
  case route ps => exact p_route N Δ v m ps H
  case scan x here prog => exact p_scan N Δ v m x here prog H
  case ini0  => exact p_ini0 N Δ v m H
  case ini1 x => exact p_ini1 N Δ v m x H
  case cs0 l ini => exact p_cs0 N Δ v m l ini H
  case cs1 l ini => exact p_cs1 N Δ v m l ini H
  case cs2 l ini => exact p_cs2 N Δ v m l ini H
  case cs3 l => exact p_cs3 N Δ v m l H
  case exBeta  => exact p_exBeta N Δ v m H
  case bGo j lp => exact p_bGo N Δ v m j lp H
  case bChk j => exact p_bChk N Δ v m j H
  case cyc fwd j left => exact p_cyc N Δ v m fwd j left H
  case bWait o => exact p_bWait N Δ v m o H
  case bBack  => exact p_bBack N Δ v m H
  case exAfter  => exact p_exAfter N Δ v m H
  case vStart  => exact p_vStart N Δ v m H
  case vH  => exact p_vH N Δ v m H
  case vSr  => exact p_vSr N Δ v m H
  case vSrWait  => exact p_vSrWait N Δ v m H
  case vLoop  => exact p_vLoop N Δ v m H
  case vOther  => exact p_vOther N Δ v m H
  case vH13  => exact p_vH13 N Δ v m H
  case vFwd j => exact p_vFwd N Δ v m j H
  case vBack j => exact p_vBack N Δ v m j H (fun hj => by subst hj; exact hb rfl)
  case grab0  => exact p_grab0 N Δ v m H
  case grab1  => exact p_grab1 N Δ v m H
  case grab2  => exact p_grab2 N Δ v m H
  case grab3  => exact p_grab3 N Δ v m H
  case sus0  => exact p_sus0 N Δ v m H
  case sus1  => exact p_sus1 N Δ v m H
  case sus2  => exact p_sus2 N Δ v m H
  case sus3  => exact p_sus3 N Δ v m H
  case sus4  => exact p_sus4 N Δ v m H
  case sus5  => exact p_sus5 N Δ v m H
  case wk0  => exact p_wk0 N Δ v m H
  case wk1  => exact p_wk1 N Δ v m H
  case r4go wake => exact p_r4go N Δ v m wake H
  case r4take  => exact p_r4take N Δ v m H
  case r4grab wake => exact p_r4grab N Δ v m wake H
  case r4wake wake => exact p_r4wake N Δ v m wake H
  case exStart u l1 => exact p_exStart N Δ v m u l1 H (hx u l1 rfl)
  case exCand  => exact p_exCand N Δ v m H
  case r4fin  => exact p_r4fin N Δ v m H

/-! ## The interpreter, the core rule and the guard -/

theorem exec_pot (N Δ : ℕ) (v : NView) :
    ∀ (f : ℕ) (m : Mem), VPInv m →
      (∀ x p rest, m.stk = Fr.exStart x p :: rest → m.abort = false → Fresh N Δ m) →
      (∀ rest, m.stk = Fr.vBack 0 :: rest → m.sr1 = true → m.sr2 = true → 0 < tok v none) →
      Good N Δ (vpPot N Δ m) (exec N Δ v f m)
  | 0, m, _, _, _ => by
    simp only [exec]
    exact g_act0 (Nat.le_of_eq (Nat.add_zero _)) (by simp)
  | f + 1, m, h, hx, hb => by
    simp only [exec]
    rcases hs : m.stk with _ | ⟨fr, rest⟩
    · exact g_act0 (Nat.le_of_eq (Nat.add_zero _)) (by simp)
    · have heq : ({ ({ m with stk := rest } : Mem) with stk := fr :: rest } : Mem) = m := by
        rw [← hs]
      have H : VPInv { ({ m with stk := rest } : Mem) with stk := fr :: rest } := by
        rw [heq]; exact h
      have hP : vpPot N Δ { ({ m with stk := rest } : Mem) with stk := fr :: rest } =
          vpPot N Δ m := by rw [heq]
      have h1 := step1_pot N Δ v { m with stk := rest } fr H
        (fun u l1 hf ha => hx u l1 rest (by rw [hs, hf]) ha)
        (fun hf h1 h2 => hb rest (by rw [hs, hf]) h1 h2)
      rw [hP] at h1
      have h2 := step1_inv N Δ v { m with stk := rest } fr H
      have h3 := step1_ctl_top N Δ v { m with stk := rest } fr H
      dsimp only
      rcases hr : step1 N Δ v { m with stk := rest } fr with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
      · rw [hr] at h1; exact h1
      · rw [hr] at h1 h2
        have ct := h3 m' hr
        refine Good_mono (exec_pot N Δ v f m' h2 (fun x p r hst ha => ?_)
          (fun r hst => absurd hst (ct.2 r))) h1
        have := ct.1 x p r hst
        rw [ha] at this; exact absurd this (by decide)
      · rw [hr] at h1; exact h1

theorem arrive_fields' (u : NView) (m : Mem) :
    (arrive u m).map = m.map ∧ (arrive u m).stk = m.stk ∧ (arrive u m).sr1 = m.sr1 ∧
      (arrive u m).sr2 = m.sr2 ∧ (arrive u m).ex = m.ex := by
  unfold arrive
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem pre_pot (N Δ : ℕ) (u : NView) (m : Mem)
    (hvb : m.sr1 = true → m.sr2 = true → (∃ rest, m.stk = Fr.vBack 0 :: rest) → 0 < tok u none) :
    (r4auto u (arrive u m)).map = m.map ∧
      vpPot N Δ (r4auto u (arrive u m)) ≤ vpPot N Δ m ∧
      ∀ rest, (r4auto u (arrive u m)).stk = Fr.vBack 0 :: rest → (r4auto u (arrive u m)).sr1 = true →
        (r4auto u (arrive u m)).sr2 = true → 0 < tok u none := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := arrive_fields' u m
  have hpa : vpPot N Δ (arrive u m) = vpPot N Δ m := by
    unfold vpPot; rw [a1, a2, a3, a4, a5]
  unfold r4auto
  split
  next hc =>
    refine ⟨a1, ?_, fun rest hst => by simp at hst⟩
    have hs1 : (arrive u m).sr1 = false := by
      rcases hsr : (arrive u m).sr1 with _ | _
      · rfl
      · rw [hsr] at hc; simp at hc
    rw [pot_R (by simp)]
    exact pot_ge (by rw [← a3, hs1]; simp)
  next =>
    refine ⟨a1, le_of_eq hpa, fun rest hst h1 h2 => ?_⟩
    rw [a2] at hst; rw [a3] at h1; rw [a4] at h2
    exact hvb h1 h2 ⟨rest, hst⟩

theorem core_pot (N Δ s : ℕ) (u : NView) (m : Mem)
    (hm : Encodable.decode (α := Mem) s = some m) (hI : VPInv m) (hF : Fresh N Δ m)
    (hvb : m.sr1 = true → m.sr2 = true → (∃ rest, m.stk = Fr.vBack 0 :: rest) → 0 < tok u none)
    (m' : Mem) (hm' : Encodable.decode (α := Mem) (coreRule N Δ s u).state = some m') :
    vpPot N Δ m' + ind (coreRule N Δ s u).op m' ≤ vpPot N Δ m := by
  obtain ⟨hmap1, hle1, hb1⟩ := pre_pot N Δ u m hvb
  have hI1 : VPInv (r4auto u (arrive u m)) := r4auto_inv u _ (arrive_inv u m hI)
  have hE := Good_mono (exec_pot N Δ u 256 _ hI1
    (fun _ _ _ _ _ => by unfold Fresh; rw [hmap1]; exact hF) hb1) hle1
  rw [coreRule_of_decode N Δ s u m hm] at hm' ⊢
  rcases h1 : exec N Δ u 256 (r4auto u (arrive u m)) with ⟨o, a, wf, m''⟩ | m'' | ⟨g, m''⟩
  · rw [h1] at hm' hE
    cases a with
    | wait =>
      dsimp only at hm' ⊢
      rw [Encodable.encodek] at hm'; cases hm'
      exact hE
    | go p =>
      dsimp only at hm' ⊢
      split at hm'
      · rw [Encodable.encodek] at hm'; cases hm'
        rw [ite_eq_left ‹_›]
        exact hE
      · rw [Encodable.encodek] at hm'; cases hm'
        rw [ite_eq_right ‹_›]
        exact hE
  · rw [h1] at hm' hE
    dsimp only at hm' ⊢
    rw [Encodable.encodek] at hm'; cases hm'
    rw [ind_none, Nat.add_zero]; exact hE
  · rw [h1] at hm' hE
    dsimp only at hm' ⊢
    rw [Encodable.encodek] at hm'; cases hm'
    rw [ind_none, Nat.add_zero]; exact hE

theorem convOp_put' (D : ℕ) (o : Option (Bool × Option ℕ)) (h : convOp D o = some (true, none)) :
    o = some (true, none) :=
  MobilityMatters.Survey.BlackHoleSearch.Shared.ConvopPut.convOp_put_shared D o h

theorem ite_le_ind {A B C : Prop} [Decidable (A ∧ B)] [Decidable (C ∧ B)] (h : A → C) :
    (if A ∧ B then 1 else 0 : ℕ) ≤ (if C ∧ B then 1 else 0) := by
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd ⟨h h1.1, h1.2⟩ h2
  · exact Nat.zero_le _
  · exact le_rfl

theorem vpPot_rule (w : GraphInst) (s : ℕ) (v : LocalView w.D) (m m' : Mem)
    (hm : Encodable.decode (α := Mem) s = some m) (hI : VPInv m)
    (hlen : m.map.length < w.n)
    (hsh : ∀ nd ∈ m.map, nd.ports.length = nd.deg ∧ nd.deg ≤ delta w)
    (hvb : m.sr1 = true → m.sr2 = true → (∃ rest, m.stk = Fr.vBack 0 :: rest) →
      0 < v.tokens none)
    (hm' : Encodable.decode (α := Mem) ((dobrevProtocol w).rule s v).state = some m') :
    vpPot w.n (delta w) m' +
      (if ((dobrevProtocol w).rule s v).operation = some (true, none) ∧
          ∃ q rest, m'.stk = Fr.route q :: Fr.vLoop :: rest then 1 else 0) ≤
      vpPot w.n (delta w) m := by
  have hst : ((dobrevProtocol w).rule s v).state = (genRule w.n (delta w) w.D s v).state := rfl
  have hop : ((dobrevProtocol w).rule s v).operation =
      (genRule w.n (delta w) w.D s v).operation := rfl
  rw [hst] at hm'
  unfold genRule TokensProtocolImplementation.guard at hm' hop
  by_cases hg : opOK v (decorate w.D (coreRule w.n (delta w) s (forget v))).operation = true
  · rw [ite_eq_left hg] at hm' hop
    have hc := core_pot w.n (delta w) s (forget v) m hm hI ⟨hlen, hsh⟩ hvb m' hm'
    refine le_trans (Nat.add_le_add_left (ite_le_ind (fun h => ?_)) _) hc
    rw [hop] at h
    exact convOp_put' _ _ h
  · rw [ite_eq_right hg] at hm' hop
    simp only [holdReply] at hm' hop
    rw [hm] at hm'; cases hm'
    simp [hop]

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolVerifyPutPot
