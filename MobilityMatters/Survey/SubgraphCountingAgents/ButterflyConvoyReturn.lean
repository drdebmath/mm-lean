module

public import MobilityMatters.Survey.SubgraphCountingAgents.ButterflyConvoyRule
public import MobilityMatters.Survey.SubgraphCountingAgents.ButterflyConvoyMask

@[expose] public section

/-!
# The convoy: return home (hub task #2427 split)

Rounds from `7 + 4(n-1)` on: the second tour drops each agent at its home at its first-visit step; at round `9 + 8(n-1)` every agent is home and reports `bflyPairs`; registers stay bounded forever (all lights frozen at the end).

The run is computed explicitly (hub task #2490). With `T0 = 7 + 4(n-1)`, round `T0 + 2s` is the
think round of step `s` (`thS`) and `T0 + 2s + 1` its move round (`mvS`); the walker is at
`(tourX s).1` with `cnt = s`, an agent whose home has `firstVisit < s` has been dropped at home
(role `0`, frozen), the others ride with the walker (`psD`). The provider at a non-root node is
the agent living there (dropped, or being dropped now); at the root there is none. At
`s = 2(n-1)` all non-root agents are home (`euler_tour`), the walker stops and enters stage `7`
(`enS`); from round `9 + 8(n-1)` every light is frozen.

| source | Lean name | status |
|---|---|---|
| The convoy: return home | `return_phase` | PROVED |
| one think round / one move round / the stop | `th_to_mv`, `mv_to_th`, `mv_to_end` | PROVED |
| all lights frozen after the stop | `end_frozen` | PROVED |
| register sizes | `state_bound`, `thS_size`, `mvS_size`, `enS_size` | PROVED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.ButterflyConvoyReturn

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.ButterflyPhases
open MobilityMatters.Survey.SubgraphCountingAgents.ButterflyConvoyRule

/-- Frozen states are fixed by `convoyRule`: under `h : 7 ≤ s.stage ∨ (s.stage = 6 ∧ s.role = 0)` (the walker done, or a dropped resident in stage `6`), applying the rule to the started light `mkC hD label s` returns that same light and the action `.stay`, whatever `deg`, `rev` and `others` are. `hD` is needed for `mkC`. -/
theorem rule_frozen {D : ℕ} (hD : 0 < D) (deg : ℕ) (rev : Fin D → Fin D) (label : Option ℕ)
    (others : Multiset (TMem 1 D)) (s : CS) (h : 7 ≤ s.stage ∨ (s.stage = 6 ∧ s.role = 0)) :
    convoyRule D deg rev (mkC hD label s) others = (mkC hD label s, .stay) := by
  unfold convoyRule; rw [dite_eq_left hD, stOf_mkC]; exact ite_eq_left h

/-- A stage-`6` agent with `hr : s.role ≠ 0` is not frozen, so `convoyRule` on the started light `mkC hD label s` falls through to `tourStep D hD rev label others s`. The hypothesis `h6 : s.stage = 6` together with `hr` is exactly the negation of the frozen condition of `convoyRule`. -/
theorem rule_tour {D : ℕ} (hD : 0 < D) (deg : ℕ) (rev : Fin D → Fin D) (label : Option ℕ)
    (others : Multiset (TMem 1 D)) (s : CS) (h6 : s.stage = 6) (hr : s.role ≠ 0) :
    convoyRule D deg rev (mkC hD label s) others = tourStep D hD rev label others s := by
  unfold convoyRule; rw [dite_eq_left hD, stOf_mkC, ite_eq_right (by omega)]
  simp [convoyStep, h6, mkC]

/-- The walker's think round with no provider: `s.role = 2`, `s.pend = 0` and `hpv : provInfo s.stage s.cnt others = 0`. The walker keeps its own `s.mask` and reads its parent port from its own `s.code` (the nested `Nat.unpair` value, `none` when it is `0`), stores `pendCode` of the resulting `tourMove` at threshold `s.lo`, and stays; all other fields of `s` are unchanged. -/
theorem walker_think0 {D : ℕ} (hD : 0 < D) (rev : Fin D → Fin D) (label : Option ℕ)
    (others : Multiset (TMem 1 D)) (s : CS) (h2 : s.role = 2) (hp : s.pend = 0)
    (hpv : provInfo s.stage s.cnt others = 0) :
    tourStep D hD rev label others s =
      (mkC hD label { s with pend := pendCode (tourMove (maskSet s.mask)
        (if (Nat.unpair (Nat.unpair s.code).1).1 = 0 then none
          else some ((Nat.unpair (Nat.unpair s.code).1).1 - 1)) s.lo) }, .stay) := by
  simp [tourStep, h2, hp, hpv]

/-- The walker's think round with a provider: `s.role = 2`, `s.pend = 0` and `hpv : provInfo s.stage s.cnt others = Nat.pair a b + 1`. The provider supplies mask `a` and parent code `b` (parent port `none` when `b = 0`, else `some (b - 1)`); the walker stores `pendCode` of the resulting `tourMove` at threshold `s.lo` and stays, keeping its other fields. -/
theorem walker_think1 {D : ℕ} (hD : 0 < D) (rev : Fin D → Fin D) (label : Option ℕ)
    (others : Multiset (TMem 1 D)) (s : CS) (h2 : s.role = 2) (hp : s.pend = 0) {a b : ℕ}
    (hpv : provInfo s.stage s.cnt others = Nat.pair a b + 1) :
    tourStep D hD rev label others s =
      (mkC hD label { s with pend := pendCode (tourMove (maskSet a)
        (if b = 0 then none else some (b - 1)) s.lo) }, .stay) := by
  simp [tourStep, h2, hp, hpv]

/-- `pendCode` never returns `0`: it is `1` for `.stop`, `2 * c + 2` for `.down c` and `2 * q + 3` for `.up q`. Thus `0` remains reserved for "no pending move" in `CS.pend`. -/
theorem pendCode_ne (m : TMove) : pendCode m ≠ 0 := by cases m <;> simp [pendCode]

/-- The walker's move round for a pending `.down c`: `s.role = 2` and `hp : s.pend = pendCode (.down c)`. The pending move is consumed (`pend := 0`), `cnt` increases by one, `lo` resets to `0`, and the walker leaves through `pt hD c`. -/
theorem walker_down {D : ℕ} (hD : 0 < D) (rev : Fin D → Fin D) (label : Option ℕ)
    (others : Multiset (TMem 1 D)) (s : CS) (h2 : s.role = 2) {c : ℕ}
    (hp : s.pend = pendCode (.down c)) :
    tourStep D hD rev label others s =
      (mkC hD label { s with pend := 0, cnt := s.cnt + 1, lo := 0 }, .leave (pt hD c)) := by
  have := pendCode_ne (.down c)
  simp [tourStep, h2, hp, decMove_pendCode, this]

/-- The walker's move round for a pending `.up q`: `s.role = 2` and `hp : s.pend = pendCode (.up q)`. The pending move is consumed (`pend := 0`), `cnt` increases by one, `lo` is set past the reverse port `(rev (pt hD q)).val + 1`, and the walker leaves through `pt hD q`. -/
theorem walker_up {D : ℕ} (hD : 0 < D) (rev : Fin D → Fin D) (label : Option ℕ)
    (others : Multiset (TMem 1 D)) (s : CS) (h2 : s.role = 2) {q : ℕ}
    (hp : s.pend = pendCode (.up q)) :
    tourStep D hD rev label others s =
      (mkC hD label { s with pend := 0, cnt := s.cnt + 1, lo := (rev (pt hD q)).val + 1 },
        .leave (pt hD q)) := by
  have := pendCode_ne (.up q)
  simp [tourStep, h2, hp, decMove_pendCode, this]

/-- The walker's stop at the end of the stage-`6` (return) tour: `s.role = 2`, `h6 : s.stage = 6` and `hp : s.pend = pendCode .stop`. The walker enters stage `7` with `pend := 0` and stays; its other fields are unchanged. -/
theorem walker_stop {D : ℕ} (hD : 0 < D) (rev : Fin D → Fin D) (label : Option ℕ)
    (others : Multiset (TMem 1 D)) (s : CS) (h2 : s.role = 2) (h6 : s.stage = 6)
    (hp : s.pend = pendCode .stop) :
    tourStep D hD rev label others s = (mkC hD label { s with stage := 7, pend := 0 }, .stay) := by
  have := pendCode_ne .stop
  simp [tourStep, h2, hp, decMove_pendCode, this, h6]

/-- A convoy member in a think round of the return tour: `s.role = 1`, `h6 : s.stage = 6` and `hwi : walkInfo others = Nat.pair 0 c + 1`, so the co-located walker has no pending move and counter `c`. The member is dropped, `role := 0`, exactly when its first-visit record satisfies `s.first = c + 1`; otherwise its state is unchanged. In either case it stays. -/
theorem member_think {D : ℕ} (hD : 0 < D) (rev : Fin D → Fin D) (label : Option ℕ)
    (others : Multiset (TMem 1 D)) (s : CS) (h1 : s.role = 1) (h6 : s.stage = 6) {c : ℕ}
    (hwi : walkInfo others = Nat.pair 0 c + 1) :
    tourStep D hD rev label others s =
      (mkC hD label (if s.first = c + 1 then { s with role := 0 } else s), .stay) := by
  simp [tourStep, h1, hwi, h6]
  split_ifs <;> rfl

/-- A convoy member following a pending `.down p`: `s.role = 1` and `hwi : walkInfo others = Nat.pair (pendCode (.down p)) c + 1`, where `c` is the walker's counter. The member leaves through `pt hD p` with its own state `s` unchanged. -/
theorem member_down {D : ℕ} (hD : 0 < D) (rev : Fin D → Fin D) (label : Option ℕ)
    (others : Multiset (TMem 1 D)) (s : CS) (h1 : s.role = 1) {p c : ℕ}
    (hwi : walkInfo others = Nat.pair (pendCode (.down p)) c + 1) :
    tourStep D hD rev label others s = (mkC hD label s, .leave (pt hD p)) := by
  have := pendCode_ne (.down p)
  simp [tourStep, h1, hwi, decMove_pendCode, this]

/-- A convoy member following a pending `.up p`: `s.role = 1` and `hwi : walkInfo others = Nat.pair (pendCode (.up p)) c + 1`, where `c` is the walker's counter. The member leaves through `pt hD p` with its own state `s` unchanged. -/
theorem member_up {D : ℕ} (hD : 0 < D) (rev : Fin D → Fin D) (label : Option ℕ)
    (others : Multiset (TMem 1 D)) (s : CS) (h1 : s.role = 1) {p c : ℕ}
    (hwi : walkInfo others = Nat.pair (pendCode (.up p)) c + 1) :
    tourStep D hD rev label others s = (mkC hD label s, .leave (pt hD p)) := by
  have := pendCode_ne (.up p)
  simp [tourStep, h1, hwi, decMove_pendCode, this]

/-- The supremum of `f` over the co-located lights `(tCoLights P L i).map f` (the lights `L a` of the agents `a ≠ i` with `P a = P i`) is the `Finset.sup` of `f ∘ L` over that same filter of `Finset.univ`. -/
theorem sup_colights {n k D : ℕ} (P : Fin k → Fin n) (L : Fin k → TMem 1 D) (i : Fin k)
    (f : TMem 1 D → ℕ) :
    ((tCoLights P L i).map f).sup =
      (Finset.univ.filter fun a => a ≠ i ∧ P a = P i).sup (fun a => f (L a)) := by
  unfold tCoLights; rw [Multiset.map_map, Finset.sup_def]; rfl

/-- The supremum of `g` over `F` is `g a0` when `a0 ∈ F` (`ha0`) and every other member of `F` has value `0` (`h`). The supremum is therefore attained at `a0`, whatever `g a0` is; no condition on `g a0` is needed. -/
theorem sup_single {k : ℕ} (F : Finset (Fin k)) (g : Fin k → ℕ) (a0 : Fin k) (ha0 : a0 ∈ F)
    (h : ∀ a ∈ F, a ≠ a0 → g a = 0) : F.sup g = g a0 := by
  refine le_antisymm (Finset.sup_le fun a ha => ?_) (Finset.le_sup ha0)
  by_cases hh : a = a0
  · rw [hh]
  · rw [h a ha hh]; exact Nat.zero_le _

/-- If `g` vanishes on every member of `F` (`h`), then `F.sup g = 0`. The hypothesis is vacuous when `F` is empty, where the supremum is `0` by definition. -/
theorem sup_zero {k : ℕ} (F : Finset (Fin k)) (g : Fin k → ℕ) (h : ∀ a ∈ F, g a = 0) :
    F.sup g = 0 :=
  le_antisymm (Finset.sup_le fun a ha => (h a ha).le) (Nat.zero_le _)

/-- Decoding the parent-port component of `codeF w home lab par side i` recovers `(par i).map Fin.val`: the first `Nat.unpair` strips the neighbour-label code, the second strips the side code, leaving `0` when `par i = none` and `q.val + 1` when `par i = some q`. The decoder subtracts `1` from that component, so the result is `none` exactly for a parentless agent and `some q.val` when `par i = some q`. The `home` and `lab` arguments affect only the neighbour-label part, not this component. -/
theorem ppc_codeF (w : GraphAgentInstance) {k : ℕ} (home : Fin k → Fin w.n)
    (lab : Fin k → ℕ) (par : Fin k → Option (Fin w.D)) (side : Fin k → Bool) (i : Fin k) :
    (if (Nat.unpair (Nat.unpair (codeF w home lab par side i)).1).1 = 0 then none
      else some ((Nat.unpair (Nat.unpair (codeF w home lab par side i)).1).1 - 1)) =
      (par i).map Fin.val := by
  unfold codeF sideCode
  rw [Nat.unpair_pair, Nat.unpair_pair]
  rcases par i with _ | q <;> simp



/-- The return-start state. -/
noncomputable def M (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (side : Fin k → Bool) (hD : 0 < w.D) (rt : Fin k) (lab : Fin k → ℕ) (i : Fin k) : CS := midS w e par hD rt (codeF w e lab par side) lab i

/-- The first-visit step of the home of `i`. -/
noncomputable def fvA (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k) (i : Fin k) : ℕ := firstVisit w e par hD rt (e i)

/-- The state before the think round of step `s`. -/
noncomputable def thS (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (side : Fin k → Bool) (hD : 0 < w.D) (rt : Fin k) (lab : Fin k → ℕ) (s : ℕ) (i : Fin k) : CS :=
  if par i = none then
    { (M w e par side hD rt lab i) with cnt := s, lo := (tourX w e par hD rt s).2 }
  else if fvA w e par hD rt i < s then { (M w e par side hD rt lab i) with role := 0 }
  else M w e par side hD rt lab i

/-- The state before the move round of step `s`. -/
noncomputable def mvS (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (side : Fin k → Bool) (hD : 0 < w.D) (rt : Fin k) (lab : Fin k → ℕ) (s : ℕ) (i : Fin k) : CS :=
  if par i = none then
    { (M w e par side hD rt lab i) with cnt := s, lo := (tourX w e par hD rt s).2, pend := pendCode (tourMv w e par (tourX w e par hD rt s)) }
  else if fvA w e par hD rt i < s + 1 then { (M w e par side hD rt lab i) with role := 0 }
  else M w e par side hD rt lab i

/-- The final state. -/
noncomputable def enS (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (side : Fin k → Bool) (hD : 0 < w.D) (rt : Fin k) (lab : Fin k → ℕ) (i : Fin k) : CS :=
  if par i = none then
    { (M w e par side hD rt lab i) with stage := 7, cnt := 2 * (w.n - 1), lo := (tourX w e par hD rt (2 * (w.n - 1))).2 }
  else { (M w e par side hD rt lab i) with role := 0 }

/-- The positions: dropped agents at home, the others at `x`. -/
noncomputable def psD (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k) (d : ℕ) (x : Fin w.n) (i : Fin k) : Fin w.n :=
  if par i ≠ none ∧ fvA w e par hD rt i < d then e i else x

/-- For a non-root agent, `hi : par i ≠ none`, its return-start state `M w e par side hD rt lab i` is in stage `6` with `role = 1` (a convoy member) and `first = fvA w e par hD rt i + 1`, one past the first-visit step of its home `e i` under `firstVisit` along the tour from `rt`. The `+ 1` is the drop threshold used by `thS` and `mvS`. -/
theorem M_nonroot (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (side : Fin k → Bool) (hD : 0 < w.D) (rt : Fin k) (lab : Fin k → ℕ) {i : Fin k} (hi : par i ≠ none) :
    (M w e par side hD rt lab i).stage = 6 ∧ (M w e par side hD rt lab i).role = 1 ∧
      (M w e par side hD rt lab i).first = fvA w e par hD rt i + 1 := by
  simp [M, midS, hi, fvA]

/-- For a parentless agent, `hi : par i = none`, its return-start state `M w e par side hD rt lab i` is in stage `6` with `role = 2` (the walker) and starts with no pending move and zeroed counters: `pend = 0`, `cnt = 0` and `lo = 0`. -/
theorem M_root (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (side : Fin k → Bool) (hD : 0 < w.D) (rt : Fin k) (lab : Fin k → ℕ) {i : Fin k} (hi : par i = none) :
    (M w e par side hD rt lab i).stage = 6 ∧ (M w e par side hD rt lab i).role = 2 ∧
      (M w e par side hD rt lab i).pend = 0 ∧ (M w e par side hD rt lab i).cnt = 0 ∧
      (M w e par side hD rt lab i).lo = 0 := by
  simp [M, midS, hi]

/-- The `mask` of the return-start state `M w e par side hD rt lab i` is the child-port bitmask `∑ c ∈ childPorts w e par (e i), 2 ^ c`: the bit `c` is set exactly when `c` is a child port of the agent's home `e i`. -/
theorem M_mask (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (side : Fin k → Bool) (hD : 0 < w.D) (rt : Fin k) (lab : Fin k → ℕ) (i : Fin k) :
    (M w e par side hD rt lab i).mask = ∑ c ∈ childPorts w e par (e i), 2 ^ c := by
  simp [M, midS]

/-- Decoding the parent-port component of `(M w e par side hD rt lab i).code` recovers `(par i).map Fin.val`, as in `ppc_codeF`, since `M` is `midS` with the code `codeF w e lab par side`. The decoded value is `none` exactly when `par i = none` and `some q.val` when `par i = some q`. -/
theorem ppc_M (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (side : Fin k → Bool) (hD : 0 < w.D) (rt : Fin k) (lab : Fin k → ℕ) (i : Fin k) :
    (if (Nat.unpair (Nat.unpair (M w e par side hD rt lab i).code).1).1 = 0 then none
      else some ((Nat.unpair (Nat.unpair (M w e par side hD rt lab i).code).1).1 - 1)) =
      (par i).map Fin.val := by
  have := ppc_codeF w e lab par side i
  simp only [M, midS]
  exact this

/-- The think-round state `thS w e par side hD rt lab s i` keeps the `mask` and `code` of the return-start state `M w e par side hD rt lab i` for every step `s` and agent `i`. `thS` only updates `cnt` and `lo` for the root agent or sets `role := 0` for an already-dropped non-root agent; it never touches `mask` or `code`. -/
theorem thS_mask (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (side : Fin k → Bool) (hD : 0 < w.D) (rt : Fin k) (lab : Fin k → ℕ) (s : ℕ) (i : Fin k) :
    (thS w e par side hD rt lab s i).mask = (M w e par side hD rt lab i).mask ∧
    (thS w e par side hD rt lab s i).code = (M w e par side hD rt lab i).code := by
  unfold thS; split_ifs <;> exact ⟨rfl, rfl⟩

/-- If `h` says agent `i` is not dropped at depth `d` — i.e. it is not the case that `par i ≠ none` and `fvA w e par hD rt i < d` (it is the root agent, or its home's first-visit step is still `≥ d`) — then `psD w e par hD rt d x i = x`: it is at the supplied tour position `x`, not at its home `e i`. -/
theorem psD_self (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (hD : 0 < w.D) (rt : Fin k) (d : ℕ) (i : Fin k) (h : ¬ (par i ≠ none ∧ fvA w e par hD rt i < d))
    (x : Fin w.n) : psD w e par hD rt d x i = x := by
  unfold psD; rw [ite_eq_right h]

/-- Providers at the think round of step `s` sit at their homes. -/
theorem prov_home (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (par : Fin k → Option (Fin w.D)) (side : Fin k → Bool) (hD : 0 < w.D) (rt : Fin k) (lab : Fin k → ℕ) (s : ℕ) {a : Fin k} (ha : par a ≠ none)
    (hspec : (tourX w e par hD rt (fvA w e par hD rt a)).1 = e a)
    (hP : psD w e par hD rt s (tourX w e par hD rt s).1 a = (tourX w e par hD rt s).1)
    (hprov : isProv 6 s (thS w e par side hD rt lab s a) = true) :
    e a = (tourX w e par hD rt s).1 := by
  obtain ⟨h6, h1, hf⟩ := M_nonroot w e par side hD rt lab ha
  unfold psD at hP
  unfold thS at hprov
  rw [ite_eq_right ha] at hprov
  by_cases hd : fvA w e par hD rt a < s
  · rw [ite_eq_left ⟨ha, hd⟩] at hP; exact hP
  · rw [ite_eq_right hd] at hprov
    simp [isProv, h6, h1, hf] at hprov
    rw [← hprov, hspec]



/-- One think round of the return tour in a run `R` of `convoyRule`. Given `hrt : par rt = none` (the walker `rt` is parentless), `hroot` (no other agent is parentless), `hspec` (at step `fvA w e par hD rt a` the tour is at `e a` for `a ≠ rt`) and `hle` (visiting `e a` at step `s` implies `fvA w e par hD rt a ≤ s`), and given that round `t` already matches the step-`s` model — positions `hP : R.pos t = psD w e par hD rt s (tourX w e par hD rt s).1` and lights `hL` built from `thS w e par side hD rt R.lab s` — then round `t + 1` stays at the same tour node (a think round) with positions `psD w e par hD rt (s + 1) (tourX w e par hD rt s).1` and lights built from `mvS w e par side hD rt R.lab s`. -/
theorem th_to_mv {w : GraphAgentInstance} {k : ℕ} {e : Fin k ≃ Fin w.n} {par : Fin k → Option (Fin w.D)} {side : Fin k → Bool} {hD : 0 < w.D} {rt : Fin k} (R : PhaseRun convoyRule w k) (hrt : par rt = none)
    (hroot : ∀ a, par a = none → a = rt)
    (hspec : ∀ a, a ≠ rt → (tourX w e par hD rt (fvA w e par hD rt a)).1 = e a)
    (hle : ∀ a s, (tourX w e par hD rt s).1 = e a → fvA w e par hD rt a ≤ s) (t s : ℕ)
    (hP : R.pos t = psD w e par hD rt s (tourX w e par hD rt s).1)
    (hL : R.lt t = fun i => mkC hD (some (R.lab i)) (thS w e par side hD rt R.lab s i)) (i : Fin k) :
    R.pos (t + 1) i = psD w e par hD rt (s + 1) (tourX w e par hD rt s).1 i ∧
      R.lt (t + 1) i = mkC hD (some (R.lab i)) (mvS w e par side hD rt R.lab s i) := by
  obtain ⟨hp, hl⟩ := R.hstep t i
  rw [hp, hl, hP, hL]
  beta_reduce
  have hnr : ∀ a, a ≠ rt → par a ≠ none := fun a ha h => ha (hroot a h)
  set v := (tourX w e par hD rt s).1 with hv
  by_cases hi : i = rt
  · subst hi
    obtain ⟨h6, h2, hp0, hc0, hl0⟩ := M_root w e par side hD i R.lab hrt
    have hth : thS w e par side hD i R.lab s i =
        { (M w e par side hD i R.lab i) with cnt := s, lo := (tourX w e par hD i s).2 } := by
      simp [thS, hrt]
    have hPi : psD w e par hD i s v i = v := psD_self w e par hD i s i (by simp [hrt]) v
    have hPi' : psD w e par hD i (s + 1) v i = v := psD_self w e par hD i (s+1) i (by simp [hrt]) v
    rw [hth, rule_tour hD _ _ _ _ _ (by simp [h6]) (by simp [h2])]
    -- provider value
    have hmv : tourMv w e par (tourX w e par hD i s) = tourMove (childPorts w e par v)
        (parN w e par v) (tourX w e par hD i s).2 := rfl
    have hgoal : ∀ (m : TMove), m = tourMv w e par (tourX w e par hD i s) →
        tStepTo w.G (psD w e par hD i s v i)
          (mkC hD (some (R.lab i)) { (M w e par side hD i R.lab i) with cnt := s, lo := (tourX w e par hD i s).2, pend := pendCode m }, @MobilityMatters.Graphs.AgentsRound.AgentAct.stay (Fin w.D)).2 =
          psD w e par hD i (s + 1) v i ∧
        { (mkC hD (some (R.lab i)) { (M w e par side hD i R.lab i) with cnt := s, lo := (tourX w e par hD i s).2, pend := pendCode m }, @MobilityMatters.Graphs.AgentsRound.AgentAct.stay (Fin w.D)).1 with
            label := (mkC hD (some (R.lab i)) (thS w e par side hD i R.lab s i)).label } =
          mkC hD (some (R.lab i)) (mvS w e par side hD i R.lab s i) := by
      rintro m rfl
      refine ⟨by simp [tStepTo, hPi, hPi'], ?_⟩
      simp [mvS, hrt, mkC]
    rw [hth] at hgoal
    by_cases hvr : v = e i
    · rw [walker_think0 hD _ _ _ _ (by simp [h2]) (by simp [hp0])]
      · apply hgoal
        simp only [M, midS, hrt, ppc_codeF, maskSet_sum]
        rw [hmv, hvr, parN_e, hrt]
      · unfold provInfo
        rw [sup_colights]
        apply sup_zero
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        simp only [stOf_mkC]
        split_ifs with hpr
        · exfalso
          have hea := prov_home w e par side hD i R.lab s (hnr a ha.1) (hspec a ha.1)
            (by rw [ha.2, hPi]) (by simpa [h6] using hpr)
          rw [← hv, hvr] at hea
          exact ha.1 (e.injective hea)
        · rfl
    · set a0 := e.symm v with ha0
      have hea0 : e a0 = v := by simp [ha0]
      have ha0r : a0 ≠ i := fun h => hvr (by rw [← hea0, h])
      have hPa0 : psD w e par hD i s v a0 = v := by
        unfold psD; split_ifs <;> simp [hea0]
      have hfa0 : fvA w e par hD i a0 ≤ s := hle a0 s (by rw [hea0])
      have hprov0 : isProv 6 s (thS w e par side hD i R.lab s a0) = true := by
        obtain ⟨h6', h1', hf'⟩ := M_nonroot w e par side hD i R.lab (hnr a0 ha0r)
        unfold thS; rw [ite_eq_right (hnr a0 ha0r)]
        split_ifs with hd
        · simp [isProv, h6']
        · simp [isProv, h6', h1', hf']; omega
      obtain ⟨hmk, hco⟩ := thS_mask w e par side hD i R.lab s a0
      rw [walker_think1 hD _ _ _ _ (by simp [h2]) (by simp [hp0])
        (a := (M w e par side hD i R.lab a0).mask)
        (b := (Nat.unpair (Nat.unpair (M w e par side hD i R.lab a0).code).1).1)]
      · apply hgoal
        rw [M_mask, maskSet_sum, ppc_M, hmv, hea0]
        simp only [parN, ← ha0]
      · unfold provInfo
        rw [sup_colights]
        simp only [h6]
        rw [sup_single _ _ a0 (by simp [ha0r, hPa0, hPi])]
        · simp only [stOf_mkC, hprov0, ite_true, hmk, hco]
        · intro a ha hne
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          simp only [stOf_mkC]
          split_ifs with hpr
          · exfalso
            have hea := prov_home w e par side hD i R.lab s (hnr a ha.1) (hspec a ha.1)
              (by rw [ha.2, hPi]) hpr
            rw [← hv, ← hea0] at hea
            exact hne (e.injective hea)
          · rfl
  · have hpi := hnr i hi
    obtain ⟨h6, h1, hf⟩ := M_nonroot w e par side hD rt R.lab hpi
    by_cases hd : fvA w e par hD rt i < s
    · have hth : thS w e par side hD rt R.lab s i = { (M w e par side hD rt R.lab i) with role := 0 } := by
        simp [thS, hpi, hd]
      rw [hth, rule_frozen hD _ _ _ _ _ (by simp [h6])]
      refine ⟨by simp [tStepTo, psD, hpi, hd, show fvA w e par hD rt i < s + 1 by omega], ?_⟩
      simp [mvS, hpi, show fvA w e par hD rt i < s + 1 by omega, mkC]
    · have hth : thS w e par side hD rt R.lab s i = M w e par side hD rt R.lab i := by
        simp [thS, hpi, hd]
      have hPi : psD w e par hD rt s v i = v := psD_self w e par hD rt s i (by simp [hd]) v
      rw [hth, rule_tour hD _ _ _ _ _ h6 (by simp [h1])]
      have hwi : walkInfo (tCoLights (psD w e par hD rt s v)
          (fun i => mkC hD (some (R.lab i)) (thS w e par side hD rt R.lab s i)) i) =
          Nat.pair 0 s + 1 := by
        unfold walkInfo
        rw [sup_colights, sup_single _ _ rt]
        · obtain ⟨h6r, h2r, hp0, hc0, hl0⟩ := M_root w e par side hD rt R.lab hrt
          simp [stOf_mkC, thS, hrt, h2r, hp0]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun h => hi h.symm, ?_⟩
          rw [hPi, psD_self w e par hD rt s rt (by simp [hrt]) v]
        · intro a ha hne
          have hr : (thS w e par side hD rt R.lab s a).role ≠ 2 := by
            obtain ⟨-, h1a, -⟩ := M_nonroot w e par side hD rt R.lab (hnr a hne)
            unfold thS; rw [ite_eq_right (hnr a hne)]; split_ifs <;> simp [h1a]
          simp [stOf_mkC, hr]
      rw [member_think hD _ _ _ _ h1 h6 hwi]
      by_cases hfs : fvA w e par hD rt i = s
      · have hval : v = e i := by rw [hv, ← hfs]; exact hspec i hi
        simp only [hf, hfs, ite_true]
        refine ⟨?_, ?_⟩
        · simp only [tStepTo]
          rw [hPi, hval]
          unfold psD; simp
        · simp [mvS, hpi, mkC, hfs, hf]
      · have hf' : ¬ (fvA w e par hD rt i + 1 = s + 1) := by omega
        simp only [hf, hf', ite_false]
        refine ⟨?_, ?_⟩
        · simp only [tStepTo, hPi]
          exact (psD_self w e par hD rt (s + 1) i (fun h => absurd h.2 (by omega)) v).symm
        · simp [mvS, hpi, mkC, show ¬ fvA w e par hD rt i < s + 1 by omega]


/-- One step of the tour: `tourX w e par hD rt (s + 1)` is `tourNext w e par hD` applied to `tourX w e par hD rt s`. This is the unfolding of `tourX` as the `s`-fold iterate of `tourNext` from `(e rt, 0)`; `hD : 0 < w.D` is the degree bound used by `tourNext`. -/
theorem tourX_succ {w : GraphAgentInstance} {k : ℕ} {e : Fin k ≃ Fin w.n} {par : Fin k → Option (Fin w.D)} {hD : 0 < w.D} {rt : Fin k} (s : ℕ) :
    tourX w e par hD rt (s + 1) = tourNext w e par hD (tourX w e par hD rt s) := by
  unfold tourX; rw [Function.iterate_succ_apply']

/-- One move round of the return tour in a run `R` of `convoyRule`. Given `hrt : par rt = none`, `hroot` (no other agent is parentless) and `hns` (the tour move `tourMv w e par (tourX w e par hD rt s)` is not `.stop`, so the tour continues), and given that round `t` already matches the step-`s` model — positions `hP : R.pos t = psD w e par hD rt (s + 1) (tourX w e par hD rt s).1` and lights `hL` built from `mvS w e par side hD rt R.lab s` — then round `t + 1` is at the next tour node, with positions `psD w e par hD rt (s + 1) (tourX w e par hD rt (s + 1)).1` and lights built from `thS w e par side hD rt R.lab (s + 1)`. -/
theorem mv_to_th {w : GraphAgentInstance} {k : ℕ} {e : Fin k ≃ Fin w.n} {par : Fin k → Option (Fin w.D)} {side : Fin k → Bool} {hD : 0 < w.D} {rt : Fin k} (R : PhaseRun convoyRule w k) (hrt : par rt = none)
    (hroot : ∀ a, par a = none → a = rt) (t s : ℕ)
    (hns : tourMv w e par (tourX w e par hD rt s) ≠ .stop)
    (hP : R.pos t = psD w e par hD rt (s + 1) (tourX w e par hD rt s).1)
    (hL : R.lt t = fun i => mkC hD (some (R.lab i)) (mvS w e par side hD rt R.lab s i)) (i : Fin k) :
    R.pos (t + 1) i = psD w e par hD rt (s + 1) (tourX w e par hD rt (s + 1)).1 i ∧
      R.lt (t + 1) i = mkC hD (some (R.lab i)) (thS w e par side hD rt R.lab (s + 1) i) := by
  obtain ⟨hp, hl⟩ := R.hstep t i
  rw [hp, hl, hP, hL]
  beta_reduce
  have hnr : ∀ a, a ≠ rt → par a ≠ none := fun a ha h => ha (hroot a h)
  set v := (tourX w e par hD rt s).1 with hv
  have hX := tourX_succ (w := w) (e := e) (par := par) (hD := hD) (rt := rt) s
  have hPr : ∀ d x, psD w e par hD rt d x rt = x := fun d x => psD_self w e par hD rt d rt (by simp [hrt]) x
  obtain ⟨h6r, h2r, hp0, hc0, hl0⟩ := M_root w e par side hD rt R.lab hrt
  by_cases hi : i = rt
  · subst hi
    have hmv : mvS w e par side hD i R.lab s i = { (M w e par side hD i R.lab i) with cnt := s, lo := (tourX w e par hD i s).2, pend := pendCode (tourMv w e par (tourX w e par hD i s)) } := by
      simp [mvS, hrt]
    rw [hmv, rule_tour hD _ _ _ _ _ (by simp [h6r]) (by simp [h2r]), hPr, hPr]
    rcases hm : tourMv w e par (tourX w e par hD i s) with c | q
    · rw [walker_down hD _ _ _ _ (by simp [h2r]) (c := c) rfl]
      have hX' : tourX w e par hD i (s + 1) = (w.G.nbr v (pt hD c), 0) := by
        rw [hX]; unfold tourNext; rw [hm]
      refine ⟨by simp [tStepTo, hX'], ?_⟩
      simp [thS, hrt, mkC, hX', hp0]
    · rw [walker_up hD _ _ _ _ (by simp [h2r]) (q := q) rfl]
      have hX' : tourX w e par hD i (s + 1) =
          (w.G.nbr v (pt hD q), (w.G.rev v (pt hD q)).val + 1) := by
        rw [hX]; unfold tourNext; rw [hm]
      refine ⟨by simp [tStepTo, hX'], ?_⟩
      simp [thS, hrt, mkC, hX', hp0]
    · exact absurd hm hns
  · have hpi := hnr i hi
    obtain ⟨h6, h1, hf⟩ := M_nonroot w e par side hD rt R.lab hpi
    by_cases hd : fvA w e par hD rt i < s + 1
    · have hmv : mvS w e par side hD rt R.lab s i = { (M w e par side hD rt R.lab i) with role := 0 } := by
        simp [mvS, hpi, hd]
      rw [hmv, rule_frozen hD _ _ _ _ _ (by simp [h6])]
      refine ⟨by simp [tStepTo, psD, hpi, hd], ?_⟩
      simp [thS, hpi, hd, mkC]
    · have hmv : mvS w e par side hD rt R.lab s i = M w e par side hD rt R.lab i := by
        simp [mvS, hpi, hd]
      have hPi : psD w e par hD rt (s + 1) v i = v :=
        psD_self w e par hD rt (s + 1) i (fun h => hd h.2) v
      have hPi' : ∀ x, psD w e par hD rt (s + 1) x i = x :=
        fun x => psD_self w e par hD rt (s + 1) i (fun h => hd h.2) x
      rw [hmv, rule_tour hD _ _ _ _ _ h6 (by simp [h1]), hPi, hPi']
      have hth : thS w e par side hD rt R.lab (s + 1) i = M w e par side hD rt R.lab i := by
        simp [thS, hpi, hd]
      rw [hth]
      have hwi : walkInfo (tCoLights (psD w e par hD rt (s + 1) v)
          (fun i => mkC hD (some (R.lab i)) (mvS w e par side hD rt R.lab s i)) i) =
          Nat.pair (pendCode (tourMv w e par (tourX w e par hD rt s))) s + 1 := by
        unfold walkInfo
        rw [sup_colights, sup_single _ _ rt]
        · simp [stOf_mkC, mvS, hrt, h2r]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => hi h.symm, by rw [hPi, hPr]⟩
        · intro a ha hne
          have hr : (mvS w e par side hD rt R.lab s a).role ≠ 2 := by
            obtain ⟨-, h1a, -⟩ := M_nonroot w e par side hD rt R.lab (hnr a hne)
            unfold mvS; rw [ite_eq_right (hnr a hne)]; split_ifs <;> simp [h1a]
          simp [stOf_mkC, hr]
      rcases hm : tourMv w e par (tourX w e par hD rt s) with c | q
      · rw [hm] at hwi
        rw [member_down hD _ _ _ _ h1 hwi]
        have hX' : tourX w e par hD rt (s + 1) = (w.G.nbr v (pt hD c), 0) := by
          rw [hX]; unfold tourNext; rw [hm]
        exact ⟨by simp [tStepTo, hX'], by simp [mkC]⟩
      · rw [hm] at hwi
        rw [member_up hD _ _ _ _ h1 hwi]
        have hX' : tourX w e par hD rt (s + 1) =
            (w.G.nbr v (pt hD q), (w.G.rev v (pt hD q)).val + 1) := by
          rw [hX]; unfold tourNext; rw [hm]
        exact ⟨by simp [tStepTo, hX'], by simp [mkC]⟩
      · exact absurd hm hns

theorem mv_to_end {w : GraphAgentInstance} {k : ℕ} {e : Fin k ≃ Fin w.n} {par : Fin k → Option (Fin w.D)} {side : Fin k → Bool} {hD : 0 < w.D} {rt : Fin k} (R : PhaseRun convoyRule w k) (hrt : par rt = none)
    (hroot : ∀ a, par a = none → a = rt) (t : ℕ)
    (hst : tourMv w e par (tourX w e par hD rt (2 * (w.n - 1))) = .stop)
    (hall : ∀ a, a ≠ rt → fvA w e par hD rt a < 2 * (w.n - 1) + 1)
    (hP : R.pos t = psD w e par hD rt (2 * (w.n - 1) + 1) (tourX w e par hD rt (2 * (w.n - 1))).1)
    (hL : R.lt t = fun i => mkC hD (some (R.lab i)) (mvS w e par side hD rt R.lab (2 * (w.n - 1)) i))
    (i : Fin k) :
    R.pos (t + 1) i = psD w e par hD rt (2 * (w.n - 1) + 1) (tourX w e par hD rt (2 * (w.n - 1))).1 i ∧
      R.lt (t + 1) i = mkC hD (some (R.lab i)) (enS w e par side hD rt R.lab i) := by
  obtain ⟨hp, hl⟩ := R.hstep t i
  rw [hp, hl, hP, hL]
  beta_reduce
  have hnr : ∀ a, a ≠ rt → par a ≠ none := fun a ha h => ha (hroot a h)
  obtain ⟨h6r, h2r, hp0, hc0, hl0⟩ := M_root w e par side hD rt R.lab hrt
  by_cases hi : i = rt
  · subst hi
    have hmv : mvS w e par side hD i R.lab (2 * (w.n - 1)) i = { (M w e par side hD i R.lab i) with cnt := 2 * (w.n - 1), lo := (tourX w e par hD i (2 * (w.n - 1))).2, pend := pendCode .stop } := by
      simp [mvS, hrt, hst]
    rw [hmv, rule_tour hD _ _ _ _ _ (by simp [h6r]) (by simp [h2r]),
      walker_stop hD _ _ _ _ (by simp [h2r]) (by simp [h6r]) rfl]
    refine ⟨by simp [tStepTo], ?_⟩
    simp [enS, hrt, mkC, hp0]
  · have hpi := hnr i hi
    obtain ⟨h6, h1, hf⟩ := M_nonroot w e par side hD rt R.lab hpi
    have hmv : mvS w e par side hD rt R.lab (2 * (w.n - 1)) i = { (M w e par side hD rt R.lab i) with role := 0 } := by
      simp [mvS, hpi, hall i hi]
    rw [hmv, rule_frozen hD _ _ _ _ _ (by simp [h6])]
    refine ⟨by simp [tStepTo], ?_⟩
    simp [enS, hpi, mkC]

theorem end_frozen {w : GraphAgentInstance} {k : ℕ} {e : Fin k ≃ Fin w.n} {par : Fin k → Option (Fin w.D)} {side : Fin k → Bool} {hD : 0 < w.D} {rt : Fin k} (R : PhaseRun convoyRule w k) (_hrt : par rt = none) (T : ℕ) (P : Fin k → Fin w.n)
    (hP : R.pos T = P)
    (hL : R.lt T = fun i => mkC hD (some (R.lab i)) (enS w e par side hD rt R.lab i)) :
    ∀ t, T ≤ t → R.pos t = P ∧
      R.lt t = fun i => mkC hD (some (R.lab i)) (enS w e par side hD rt R.lab i) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact ⟨hP, hL⟩
  | succ t _ ih =>
    obtain ⟨ihP, ihL⟩ := ih
    have key : ∀ i, R.pos (t + 1) i = P i ∧
        R.lt (t + 1) i = mkC hD (some (R.lab i)) (enS w e par side hD rt R.lab i) := by
      intro i
      obtain ⟨hp, hl⟩ := R.hstep t i
      rw [hp, hl, ihP, ihL]
      beta_reduce
      have hfr : 7 ≤ (enS w e par side hD rt R.lab i).stage ∨
          ((enS w e par side hD rt R.lab i).stage = 6 ∧ (enS w e par side hD rt R.lab i).role = 0) := by
        unfold enS
        split_ifs with h
        · left; simp
        · right; simp [M, midS, h]
      rw [rule_frozen hD _ _ _ _ _ hfr]
      exact ⟨by simp [tStepTo], by simp [mkC]⟩
    exact ⟨funext fun i => (key i).1, funext fun i => (key i).2⟩


theorem lo_le {w : GraphAgentInstance} {k : ℕ} {e : Fin k ≃ Fin w.n} {par : Fin k → Option (Fin w.D)} {hD : 0 < w.D} {rt : Fin k} (s : ℕ) : (tourX w e par hD rt s).2 ≤ w.D := by
  induction s with
  | zero => simp [tourX]
  | succ s ih =>
    rw [tourX_succ]; unfold tourNext
    split
    · simp
    · exact Fin.isLt _
    · exact ih

theorem childPorts_lt {w : GraphAgentInstance} {k : ℕ} {e : Fin k ≃ Fin w.n} {par : Fin k → Option (Fin w.D)} {v : Fin w.n} {c : ℕ} (hc : c ∈ childPorts w e par v) : c < w.D := by
  simp only [childPorts, Finset.mem_biUnion, Finset.mem_univ, true_and] at hc
  obtain ⟨j, hj⟩ := hc
  rcases hpj : par j with _ | q
  · rw [hpj] at hj; simp at hj
  · rw [hpj] at hj
    simp only at hj
    split_ifs at hj
    · rw [Finset.mem_singleton] at hj; rw [hj]; exact Fin.isLt _
    · simp at hj

theorem pend_le {w : GraphAgentInstance} {k : ℕ} {e : Fin k ≃ Fin w.n} {par : Fin k → Option (Fin w.D)} (x : Fin w.n × ℕ) : pendCode (tourMv w e par x) ≤ 2 * w.D + 3 := by
  unfold tourMv tourMove
  rcases hn : nextChild (childPorts w e par x.1) x.2 with _ | c
  · rcases hp : parN w e par x.1 with _ | q
    · simp [pendCode]
    · have hq : q < w.D := by
        rcases hpp : par (e.symm x.1) with _ | a
        · simp [parN, hpp] at hp
        · simp [parN, hpp] at hp; rw [← hp]; exact a.isLt
      simp [pendCode]; omega
  · have := childPorts_lt (nextChild_some hn).1
    simp [pendCode]; omega

theorem nbr_card {w : GraphAgentInstance} {k : ℕ} {e : Fin k ≃ Fin w.n} (lab : Fin k → ℕ) (i : Fin k) : (neighbourLabels w e lab i).card ≤ w.D := by
  calc (neighbourLabels w e lab i).card
      ≤ ((Finset.univ : Finset (Fin w.D)).image
          fun p => lab (e.symm (w.G.nbr (e i) p))).card := by
        apply Finset.card_le_card
        intro x hx
        simp only [neighbourLabels, homeNeighbours, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and] at hx
        obtain ⟨j, hadj, rfl⟩ := hx
        obtain ⟨p, -, hp⟩ := (w.compat _ _).1 hadj
        exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, by rw [hp, Equiv.symm_apply_apply]⟩
    _ ≤ (Finset.univ : Finset (Fin w.D)).card := Finset.card_image_le
    _ = w.D := by simp

theorem bfly_le {w : GraphAgentInstance} {k : ℕ} {e : Fin k ≃ Fin w.n} (lab : Fin k → ℕ) (i : Fin k) : bflyPairs w e lab i ≤ k * (w.D * w.D) := by
  unfold bflyPairs
  have hterm : ∀ j ∈ Finset.univ.erase i,
      ((neighbourLabels w e lab i ∩ neighbourLabels w e lab j).card).choose 2 ≤ w.D * w.D := by
    intro j _
    have h1 : (neighbourLabels w e lab i ∩ neighbourLabels w e lab j).card ≤ w.D :=
      (Finset.card_le_card Finset.inter_subset_left).trans (nbr_card lab i)
    generalize (neighbourLabels w e lab i ∩ neighbourLabels w e lab j).card = m at h1
    rw [Nat.choose_two_right]
    calc m * (m - 1) / 2 ≤ m * (m - 1) := Nat.div_le_self _ _
      _ ≤ m * m := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ ≤ w.D * w.D := Nat.mul_le_mul h1 h1
  calc _ ≤ (Finset.univ.erase i).card • (w.D * w.D) := Finset.sum_le_card_nsmul _ _ _ hterm
    _ ≤ k * (w.D * w.D) := by
      rw [smul_eq_mul]
      apply Nat.mul_le_mul_right
      calc (Finset.univ.erase i).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_erase_le
        _ = k := by simp

theorem state_bound {w : GraphAgentInstance} {k : ℕ} {e : Fin k ≃ Fin w.n} {par : Fin k → Option (Fin w.D)} {side : Fin k → Bool} (hD0 : 0 < w.D) (hn : 2 ≤ w.n) (hkn : k = w.n) (lab : Fin k → ℕ)
    (hlabn : ∀ j, lab j < w.n + w.n ^ 2) (i : Fin k) (st : CS)
    (h1 : st.stage ≤ 7) (h2 : st.code = codeF w e lab par side i) (h3 : st.mask < 2 ^ w.D)
    (h4 : st.back = 0) (h5 : st.role ≤ 2) (h6 : st.first ≤ 2 * w.n) (h7 : st.cnt ≤ 2 * w.n)
    (h8 : st.pend ≤ 2 * w.D + 3) (h9 : st.lo ≤ w.D) (h10 : st.res = bflyPairs w e lab i) :
    Nat.size (enc st) ≤ 20480 * (w.D * Nat.log2 w.n) + 20480 := by
  have hlog : 1 ≤ Nat.log2 w.n := by
    have h := (Nat.lt_log2_self (n := w.n))
    rcases Nat.eq_zero_or_pos (Nat.log2 w.n) with h0 | h0
    · rw [h0] at h; omega
    · exact h0
  have hDL : w.D ≤ w.D * Nat.log2 w.n := Nat.le_mul_of_pos_right _ hlog
  have hLD : Nat.log2 w.n ≤ w.D * Nat.log2 w.n := Nat.le_mul_of_pos_left _ hD0
  have hnl : w.n < 2 ^ (Nat.log2 w.n + 1) := Nat.lt_log2_self
  have hDp : w.D < 2 ^ w.D := Nat.lt_two_pow_self
  have hcs := ButterflyConvoyMask.code_size w e lab par side hD0 hn hlabn i
  have h2n : ∀ x, x ≤ 2 * w.n → Nat.size x ≤ Nat.log2 w.n + 2 := by
    intro x hx
    apply Nat.size_le.mpr
    rw [pow_succ]; omega
  have hD2 : ∀ x, x ≤ w.D → Nat.size x ≤ w.D := fun x hx => Nat.size_le.mpr (by omega)
  have hres : Nat.size st.res ≤ Nat.log2 w.n + 1 + w.D + w.D := by
    apply Nat.size_le.mpr
    rw [h10, pow_add, pow_add]
    calc bflyPairs w e lab i ≤ k * (w.D * w.D) := bfly_le lab i
      _ = w.n * (w.D * w.D) := by rw [hkn]
      _ < 2 ^ (Nat.log2 w.n + 1) * (2 ^ w.D * 2 ^ w.D) :=
        Nat.mul_lt_mul'' hnl (Nat.mul_lt_mul'' hDp hDp)
      _ = 2 ^ (Nat.log2 w.n + 1) * 2 ^ w.D * 2 ^ w.D := by ring
  have hpend : Nat.size st.pend ≤ w.D + 2 := by
    apply Nat.size_le.mpr
    rw [pow_succ, pow_succ]; omega
  have := ButterflyConvoyMask.enc_size st (40 * (w.D * Nat.log2 w.n) + 40)
    (by have : Nat.size st.stage ≤ 3 := Nat.size_le.mpr (by norm_num; omega)
        omega)
    (by rw [h2]; omega)
    (by have := Nat.size_le.mpr h3; omega)
    (by rw [h4]; simp)
    (by have : Nat.size st.role ≤ 2 := Nat.size_le.mpr (by norm_num; omega)
        omega)
    (by have := h2n _ h6; omega)
    (by have := h2n _ h7; omega)
    (by omega)
    (by have := hD2 _ h9; omega)
    (by omega)
  omega

theorem M_fields {w : GraphAgentInstance} {k : ℕ} {e : Fin k ≃ Fin w.n} {par : Fin k → Option (Fin w.D)} {side : Fin k → Bool} {hD : 0 < w.D} {rt : Fin k} (lab : Fin k → ℕ) (i : Fin k)
    (hlt : par i ≠ none → fvA w e par hD rt i < 2 * (w.n - 1)) :
    (M w e par side hD rt lab i).stage = 6 ∧
    (M w e par side hD rt lab i).code = codeF w e lab par side i ∧
    (M w e par side hD rt lab i).mask < 2 ^ w.D ∧ (M w e par side hD rt lab i).back = 0 ∧
    (M w e par side hD rt lab i).role ≤ 2 ∧ (M w e par side hD rt lab i).first ≤ 2 * w.n ∧
    (M w e par side hD rt lab i).cnt = 0 ∧ (M w e par side hD rt lab i).pend = 0 ∧
    (M w e par side hD rt lab i).lo = 0 ∧
    (M w e par side hD rt lab i).res = bflyPairs w e lab i := by
  have hm : (M w e par side hD rt lab i).mask < 2 ^ w.D := by
    rw [M_mask]; exact ButterflyConvoyMask.cmask_lt w e par i
  refine ⟨by simp [M, midS], by simp [M, midS], hm, by simp [M, midS], ?_, ?_,
    by simp [M, midS], by simp [M, midS], by simp [M, midS], by simp [M, midS]⟩
  · simp only [M, midS]; split_ifs <;> omega
  · simp only [M, midS]
    split_ifs with h
    · omega
    · have := hlt h; unfold fvA at this; omega

theorem thS_size {w : GraphAgentInstance} {k : ℕ} {e : Fin k ≃ Fin w.n} {par : Fin k → Option (Fin w.D)} {side : Fin k → Bool} {hD : 0 < w.D} {rt : Fin k} (hn : 2 ≤ w.n) (hkn : k = w.n) (lab : Fin k → ℕ)
    (hlabn : ∀ j, lab j < w.n + w.n ^ 2) (hlt : ∀ i, par i ≠ none → fvA w e par hD rt i < 2 * (w.n - 1))
    (s : ℕ) (hs : s ≤ 2 * (w.n - 1)) (i : Fin k) :
    Nat.size (enc (thS w e par side hD rt lab s i)) ≤ 20480 * (w.D * Nat.log2 w.n) + 20480 := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := M_fields (side := side) lab i (hlt i)
  have hlo := lo_le (w := w) (e := e) (par := par) (hD := hD) (rt := rt) s
  unfold thS
  split_ifs <;>
  refine state_bound (e := e) (par := par) (side := side) hD hn hkn lab hlabn i _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (try dsimp only) <;>
  first | assumption | omega

theorem mvS_size {w : GraphAgentInstance} {k : ℕ} {e : Fin k ≃ Fin w.n} {par : Fin k → Option (Fin w.D)} {side : Fin k → Bool} {hD : 0 < w.D} {rt : Fin k} (hn : 2 ≤ w.n) (hkn : k = w.n) (lab : Fin k → ℕ)
    (hlabn : ∀ j, lab j < w.n + w.n ^ 2) (hlt : ∀ i, par i ≠ none → fvA w e par hD rt i < 2 * (w.n - 1))
    (s : ℕ) (hs : s ≤ 2 * (w.n - 1)) (i : Fin k) :
    Nat.size (enc (mvS w e par side hD rt lab s i)) ≤ 20480 * (w.D * Nat.log2 w.n) + 20480 := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := M_fields (side := side) lab i (hlt i)
  have hlo := lo_le (w := w) (e := e) (par := par) (hD := hD) (rt := rt) s
  have hpe := pend_le (w := w) (e := e) (par := par) (tourX w e par hD rt s)
  unfold mvS
  split_ifs <;>
  refine state_bound (e := e) (par := par) (side := side) hD hn hkn lab hlabn i _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (try dsimp only) <;>
  first | assumption | omega

theorem enS_size {w : GraphAgentInstance} {k : ℕ} {e : Fin k ≃ Fin w.n} {par : Fin k → Option (Fin w.D)} {side : Fin k → Bool} {hD : 0 < w.D} {rt : Fin k} (hn : 2 ≤ w.n) (hkn : k = w.n) (lab : Fin k → ℕ)
    (hlabn : ∀ j, lab j < w.n + w.n ^ 2) (hlt : ∀ i, par i ≠ none → fvA w e par hD rt i < 2 * (w.n - 1))
    (i : Fin k) :
    Nat.size (enc (enS w e par side hD rt lab i)) ≤ 20480 * (w.D * Nat.log2 w.n) + 20480 := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := M_fields (side := side) lab i (hlt i)
  have hlo := lo_le (w := w) (e := e) (par := par) (hD := hD) (rt := rt) (2 * (w.n - 1))
  unfold enS
  split_ifs <;>
  refine state_bound (e := e) (par := par) (side := side) hD hn hkn lab hlabn i _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (try dsimp only) <;>
  first | assumption | omega

theorem thS_zero {w : GraphAgentInstance} {k : ℕ} {e : Fin k ≃ Fin w.n} {par : Fin k → Option (Fin w.D)} {side : Fin k → Bool} {hD : 0 < w.D} {rt : Fin k} (lab : Fin k → ℕ) (i : Fin k) :
    thS w e par side hD rt lab 0 i = M w e par side hD rt lab i := by
  unfold thS
  split_ifs with h h'
  · simp [M, midS, h, tourX]
  · omega
  · rfl


theorem reg_mkC {D : ℕ} (hD : 0 < D) (l : Option ℕ) (s : CS) : (mkC hD l s).reg = enc s := rfl

theorem return_phase : ∃ C : ℕ, ∀ (w : GraphAgentInstance) (k : ℕ) (R : PhaseRun convoyRule w k)
    (par : Fin k → Option (Fin w.D)) (side : Fin k → Bool) (e : Fin k ≃ Fin w.n) (hD : 0 < w.D)
    (rt : Fin k), 2 ≤ w.n → (∀ i, R.pos 0 i = e i) → SideTree w e par side → par rt = none →
    (∀ i, R.pos (7 + 4 * (w.n - 1)) i = e rt ∧
      R.lt (7 + 4 * (w.n - 1)) i =
        mkC hD (some (R.lab i)) (midS w e par hD rt (codeF w e R.lab par side) R.lab i)) →
    (∀ t, 7 + 4 * (w.n - 1) ≤ t → ∀ i,
      Nat.size (R.lt t i).reg ≤ C * (w.D * Nat.log2 w.n) + C) ∧
    ∀ i, R.pos (9 + 8 * (w.n - 1)) i = e i ∧
      convoyOut w.D (R.lt (9 + 8 * (w.n - 1)) i) = some (bflyPairs w e R.lab i) := by
  refine ⟨20480, ?_⟩
  intro w k R par side e hD rt hn _ htree hrt hmid
  obtain ⟨hXN, hstopN, hnstop, -, hvis⟩ := euler_tour w e par side hD htree rt hrt
  have hroot : ∀ a, par a = none → a = rt := fun a ha => htree.2.unique ha hrt
  have hnr : ∀ a, a ≠ rt → par a ≠ none := fun a ha h => ha (hroot a h)
  have hle : ∀ a s, (tourX w e par hD rt s).1 = e a → fvA w e par hD rt a ≤ s := by
    intro a s h
    unfold fvA firstVisit
    rw [dite_eq_left ⟨s, h⟩]
    exact Nat.find_min' _ h
  have hspec : ∀ a, a ≠ rt → (tourX w e par hD rt (fvA w e par hD rt a)).1 = e a := by
    intro a ha
    obtain ⟨s, -, hs, -⟩ := hvis a ha
    unfold fvA firstVisit
    rw [dite_eq_left ⟨s, hs⟩]
    exact Nat.find_spec (⟨s, hs⟩ : ∃ s, (tourX w e par hD rt s).1 = e a)
  have hlt : ∀ a, a ≠ rt → fvA w e par hD rt a < 2 * (w.n - 1) := by
    intro a ha
    obtain ⟨s, hsN, hs, -⟩ := hvis a ha
    exact lt_of_le_of_lt (hle a s hs) hsN
  have hlt' : ∀ a, par a ≠ none → fvA w e par hD rt a < 2 * (w.n - 1) :=
    fun a ha => hlt a (fun h => ha (h ▸ hrt))
  have hlabn : ∀ j, R.lab j < w.n + w.n ^ 2 := fun j =>
    calc R.lab j < k + k ^ 2 := R.hlabk j
      _ = w.n + w.n ^ 2 := by rw [R.hkn]
  -- the think and move rounds
  have TH : ∀ s, s ≤ 2 * (w.n - 1) →
      R.pos (7 + 4 * (w.n - 1) + 2 * s) = psD w e par hD rt s (tourX w e par hD rt s).1 ∧
      R.lt (7 + 4 * (w.n - 1) + 2 * s) =
        fun i => mkC hD (some (R.lab i)) (thS w e par side hD rt R.lab s i) := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨funext fun i => ?_, funext fun i => ?_⟩
      · rw [Nat.mul_zero, Nat.add_zero, (hmid i).1,
          psD_self w e par hD rt 0 i (fun h => absurd h.2 (Nat.not_lt_zero _))]
        rfl
      · rw [Nat.mul_zero, Nat.add_zero, (hmid i).2, thS_zero]
        rfl
    | succ s ih =>
      intro hs
      obtain ⟨hP, hL⟩ := ih (by omega)
      have hm := th_to_mv R hrt hroot hspec hle _ s hP hL
      have hm2 := mv_to_th R hrt hroot _ s (hnstop s (by omega))
        (funext fun i => (hm i).1) (funext fun i => (hm i).2)
      rw [show 7 + 4 * (w.n - 1) + 2 * (s + 1) = 7 + 4 * (w.n - 1) + 2 * s + 1 + 1 by omega]
      exact ⟨funext fun i => (hm2 i).1, funext fun i => (hm2 i).2⟩
  have MV : ∀ s, s ≤ 2 * (w.n - 1) →
      R.pos (7 + 4 * (w.n - 1) + 2 * s + 1) =
        psD w e par hD rt (s + 1) (tourX w e par hD rt s).1 ∧
      R.lt (7 + 4 * (w.n - 1) + 2 * s + 1) =
        fun i => mkC hD (some (R.lab i)) (mvS w e par side hD rt R.lab s i) := by
    intro s hs
    obtain ⟨hP, hL⟩ := TH s hs
    have hm := th_to_mv R hrt hroot hspec hle _ s hP hL
    exact ⟨funext fun i => (hm i).1, funext fun i => (hm i).2⟩
  -- the stop
  have EN : R.pos (9 + 8 * (w.n - 1)) =
        psD w e par hD rt (2 * (w.n - 1) + 1) (tourX w e par hD rt (2 * (w.n - 1))).1 ∧
      R.lt (9 + 8 * (w.n - 1)) =
        fun i => mkC hD (some (R.lab i)) (enS w e par side hD rt R.lab i) := by
    obtain ⟨hP, hL⟩ := MV (2 * (w.n - 1)) le_rfl
    have hm := mv_to_end R hrt hroot _ hstopN (fun a ha => by have := hlt a ha; omega) hP hL
    rw [show 9 + 8 * (w.n - 1) = 7 + 4 * (w.n - 1) + 2 * (2 * (w.n - 1)) + 1 + 1 by omega]
    exact ⟨funext fun i => (hm i).1, funext fun i => (hm i).2⟩
  have FR := end_frozen R hrt _ _ EN.1 EN.2
  refine ⟨?_, fun i => ⟨?_, ?_⟩⟩
  · intro t ht i
    obtain ⟨j, rfl⟩ : ∃ j, t = 7 + 4 * (w.n - 1) + j := ⟨t - (7 + 4 * (w.n - 1)), by omega⟩
    rcases Nat.even_or_odd' j with ⟨s, rfl | rfl⟩
    · by_cases hs : s ≤ 2 * (w.n - 1)
      · rw [(TH s hs).2, reg_mkC]
        exact thS_size (e := e) (par := par) (side := side) (hD := hD) (rt := rt) hn R.hkn R.lab hlabn hlt' s hs i
      · rw [(FR _ (by omega)).2, reg_mkC]
        exact enS_size (e := e) (par := par) (side := side) (hD := hD) (rt := rt) hn R.hkn R.lab hlabn hlt' i
    · by_cases hs : s ≤ 2 * (w.n - 1)
      · rw [← Nat.add_assoc, (MV s hs).2, reg_mkC]
        exact mvS_size (e := e) (par := par) (side := side) (hD := hD) (rt := rt) hn R.hkn R.lab hlabn hlt' s hs i
      · rw [(FR _ (by omega)).2, reg_mkC]
        exact enS_size (e := e) (par := par) (side := side) (hD := hD) (rt := rt) hn R.hkn R.lab hlabn hlt' i
  · rw [EN.1]
    unfold psD
    split_ifs with h
    · rfl
    · by_cases hi : i = rt
      · rw [hXN, hi]
      · exact absurd ⟨hnr i hi, by have := hlt i hi; omega⟩ h
  · rw [EN.2]
    obtain ⟨f1, -, -, -, -, -, -, -, -, f10⟩ := M_fields (side := side) (hD := hD) (rt := rt)
      (e := e) R.lab i (hlt' i)
    unfold convoyOut
    rw [stOf_mkC]
    unfold enS
    split_ifs <;> simp_all

end MobilityMatters.Survey.SubgraphCountingAgents.ButterflyConvoyReturn
