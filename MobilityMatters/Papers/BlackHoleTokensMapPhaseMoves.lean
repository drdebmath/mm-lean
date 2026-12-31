module

public import MobilityMatters.Papers.BlackHoleTokensMapProto
public import MobilityMatters.Assemble.BlackHole

@[expose] public section

/-!
# The moves of one agent per adopted phase (hub task 452, piece 5b)

[Flocchini2012PingPong] §4 Theorems 3-4, on [Dobrev2006Searching] §5.  Structural count, for
every graph position of the black hole and every schedule: while an agent of
`BlackHoleTokensMapProto.proto` keeps the same history it makes at most `20 n + 20` moves, and
every adoption lengthens its history.  So its moves before `T` are at most
`(|hist| + 1) · (20 n + 20)`, `hist` its history at `T`.

**The measure** `rho` (a bound on the moves left in the current phase, `L`, `L'` the lengths of
the agent's and the other route, `X = 2 n + 1 + L'`): start `3 L + X`; walk from the marker
position `a` with next new step `j` (stage `stg`, offset `off`) `cyc stg off (j - a) +
3 (L - j - 1) + X` (a cautious cycle costs `3 (j - a) + 3`), with no new step left `(L - a) + X`;
fetch `detRem + 3 L + X`; tail `(L - a) + X`; recyc `detRem + L'`; chase `L' - a`; `detRem` the
moves left on a detour (`≤ 2 |dpath| + 1`).  Every action that keeps the history lowers `rho`,
by one at least for a move (`res_plan`); an adoption (`begin`) makes no move and either stops
or starts a phase whose routes have at most `2 n + 1` nodes (`jh_of`: `NextOKT.big`, as
`U.card ≥ 2`), the fetch path `seg` at most `2 n + 2` nodes, the (D2) path `ePath` at most `n`
(`ePath_len`), so its `rho ≤ 14 n + 10 ≤ 20 n + 20`.  The invariant `Inv` (moves `+ rho ≤
(|hist| + 1)(20 n + 20)` for an agent at a node or in transit) follows by induction on the
instant.  No safety argument is used: the hypotheses `NoLoops`, `TwoConnected` are not needed.

| source | Lean | status |
|---|---|---|
| moves of agent `i` | `movesOf` | definition |
| the measure, its bounds | `rho`, `Jh`, `jh_of`, `ePath_len`, `rho_fresh_walk` | proved |
| one action lowers it or adopts | `res_plan` (per mode: `res_start` ... `res_chase`, `res_begin`) | proved |
| the count along the run | `Inv`, `inv_zero`, `inv_succ` | proved |
| per phase `≤ 20 n + 20` | `moves_agent_le` | proved |
-/

namespace MobilityMatters.Papers.BlackHoleTokensMapPhaseMoves

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Papers.BlackHoleTokensMapProto

variable {V : Type} [Fintype V] [DecidableEq V] {D : ℕ}

/-- The number of moves of the agent `i` before the instant `T`. -/
noncomputable def movesOf (G : PortGraph V D) (h b : V) (σ : ℕ → Fin 2 × Bool) (i : Fin 2)
    (T : ℕ) : ℕ := by
  classical
  exact ((Finset.range T).filter (fun t => (σ t).1 = i ∧
    Assemble.BlackHole.IsMove (run (net G) b h (proto G h) σ t)
      (run (net G) b h (proto G h) σ (t + 1)) i)).card

/-! ### Fields kept by the token operations -/

@[simp] lemma setM1_id {W : Type} [DecidableEq W] (s : St W) (c : ℕ) : (setM1 s c).id = s.id := by
  unfold setM1; split_ifs <;> rfl

@[simp] lemma setM1_hist {W : Type} [DecidableEq W] (s : St W) (c : ℕ) : (setM1 s c).hist = s.hist := by
  unfold setM1; split_ifs <;> rfl

@[simp] lemma setM1_mode {W : Type} [DecidableEq W] (s : St W) (c : ℕ) : (setM1 s c).mode = s.mode := by
  unfold setM1; split_ifs <;> rfl

@[simp] lemma setM1_a {W : Type} [DecidableEq W] (s : St W) (c : ℕ) : (setM1 s c).a = s.a := by
  unfold setM1; split_ifs <;> rfl

@[simp] lemma setM1_stg {W : Type} [DecidableEq W] (s : St W) (c : ℕ) : (setM1 s c).stg = s.stg := by
  unfold setM1; split_ifs <;> rfl

@[simp] lemma setM1_off {W : Type} [DecidableEq W] (s : St W) (c : ℕ) : (setM1 s c).off = s.off := by
  unfold setM1; split_ifs <;> rfl

@[simp] lemma setM1_dpath {W : Type} [DecidableEq W] (s : St W) (c : ℕ) : (setM1 s c).dpath = s.dpath := by
  unfold setM1; split_ifs <;> rfl

@[simp] lemma setM2_id {W : Type} [DecidableEq W] (s : St W) (c : ℕ) : (setM2 s c).id = s.id := by
  unfold setM2; split_ifs <;> rfl

@[simp] lemma setM2_hist {W : Type} [DecidableEq W] (s : St W) (c : ℕ) : (setM2 s c).hist = s.hist := by
  unfold setM2; split_ifs <;> rfl

@[simp] lemma setM2_mode {W : Type} [DecidableEq W] (s : St W) (c : ℕ) : (setM2 s c).mode = s.mode := by
  unfold setM2; split_ifs <;> rfl

@[simp] lemma setM2_a {W : Type} [DecidableEq W] (s : St W) (c : ℕ) : (setM2 s c).a = s.a := by
  unfold setM2; split_ifs <;> rfl

@[simp] lemma setM2_stg {W : Type} [DecidableEq W] (s : St W) (c : ℕ) : (setM2 s c).stg = s.stg := by
  unfold setM2; split_ifs <;> rfl

@[simp] lemma setM2_off {W : Type} [DecidableEq W] (s : St W) (c : ℕ) : (setM2 s c).off = s.off := by
  unfold setM2; split_ifs <;> rfl

@[simp] lemma setM2_dpath {W : Type} [DecidableEq W] (s : St W) (c : ℕ) : (setM2 s c).dpath = s.dpath := by
  unfold setM2; split_ifs <;> rfl

@[simp] lemma setBat_id {W : Type} [DecidableEq W] (s : St W) (c : ℕ) : (setBat s c).id = s.id := by
  unfold setBat; split_ifs <;> rfl

@[simp] lemma setBat_hist {W : Type} [DecidableEq W] (s : St W) (c : ℕ) : (setBat s c).hist = s.hist := by
  unfold setBat; split_ifs <;> rfl

@[simp] lemma setBat_mode {W : Type} [DecidableEq W] (s : St W) (c : ℕ) : (setBat s c).mode = s.mode := by
  unfold setBat; split_ifs <;> rfl

@[simp] lemma setBat_a {W : Type} [DecidableEq W] (s : St W) (c : ℕ) : (setBat s c).a = s.a := by
  unfold setBat; split_ifs <;> rfl

@[simp] lemma setBat_stg {W : Type} [DecidableEq W] (s : St W) (c : ℕ) : (setBat s c).stg = s.stg := by
  unfold setBat; split_ifs <;> rfl

@[simp] lemma setBat_off {W : Type} [DecidableEq W] (s : St W) (c : ℕ) : (setBat s c).off = s.off := by
  unfold setBat; split_ifs <;> rfl

@[simp] lemma setBat_dpath {W : Type} [DecidableEq W] (s : St W) (c : ℕ) : (setBat s c).dpath = s.dpath := by
  unfold setBat; split_ifs <;> rfl

@[simp] lemma dropM1_id {W : Type} [DecidableEq W] (s : St W) : (dropM1 s).id = s.id := by
  unfold dropM1; split_ifs <;> rfl

@[simp] lemma dropM1_hist {W : Type} [DecidableEq W] (s : St W) : (dropM1 s).hist = s.hist := by
  unfold dropM1; split_ifs <;> rfl

@[simp] lemma dropM1_mode {W : Type} [DecidableEq W] (s : St W) : (dropM1 s).mode = s.mode := by
  unfold dropM1; split_ifs <;> rfl

@[simp] lemma dropM1_a {W : Type} [DecidableEq W] (s : St W) : (dropM1 s).a = s.a := by
  unfold dropM1; split_ifs <;> rfl

@[simp] lemma dropM1_stg {W : Type} [DecidableEq W] (s : St W) : (dropM1 s).stg = s.stg := by
  unfold dropM1; split_ifs <;> rfl

@[simp] lemma dropM1_off {W : Type} [DecidableEq W] (s : St W) : (dropM1 s).off = s.off := by
  unfold dropM1; split_ifs <;> rfl

@[simp] lemma dropM1_dpath {W : Type} [DecidableEq W] (s : St W) : (dropM1 s).dpath = s.dpath := by
  unfold dropM1; split_ifs <;> rfl

@[simp] lemma dropM2_id {W : Type} [DecidableEq W] (s : St W) : (dropM2 s).id = s.id := by
  unfold dropM2; split_ifs <;> rfl

@[simp] lemma dropM2_hist {W : Type} [DecidableEq W] (s : St W) : (dropM2 s).hist = s.hist := by
  unfold dropM2; split_ifs <;> rfl

@[simp] lemma dropM2_mode {W : Type} [DecidableEq W] (s : St W) : (dropM2 s).mode = s.mode := by
  unfold dropM2; split_ifs <;> rfl

@[simp] lemma dropM2_a {W : Type} [DecidableEq W] (s : St W) : (dropM2 s).a = s.a := by
  unfold dropM2; split_ifs <;> rfl

@[simp] lemma dropM2_stg {W : Type} [DecidableEq W] (s : St W) : (dropM2 s).stg = s.stg := by
  unfold dropM2; split_ifs <;> rfl

@[simp] lemma dropM2_off {W : Type} [DecidableEq W] (s : St W) : (dropM2 s).off = s.off := by
  unfold dropM2; split_ifs <;> rfl

@[simp] lemma dropM2_dpath {W : Type} [DecidableEq W] (s : St W) : (dropM2 s).dpath = s.dpath := by
  unfold dropM2; split_ifs <;> rfl

@[simp] lemma dropBat_id {W : Type} [DecidableEq W] (s : St W) : (dropBat s).id = s.id := by
  unfold dropBat; split_ifs <;> rfl

@[simp] lemma dropBat_hist {W : Type} [DecidableEq W] (s : St W) : (dropBat s).hist = s.hist := by
  unfold dropBat; split_ifs <;> rfl

@[simp] lemma dropBat_mode {W : Type} [DecidableEq W] (s : St W) : (dropBat s).mode = s.mode := by
  unfold dropBat; split_ifs <;> rfl

@[simp] lemma dropBat_a {W : Type} [DecidableEq W] (s : St W) : (dropBat s).a = s.a := by
  unfold dropBat; split_ifs <;> rfl

@[simp] lemma dropBat_stg {W : Type} [DecidableEq W] (s : St W) : (dropBat s).stg = s.stg := by
  unfold dropBat; split_ifs <;> rfl

@[simp] lemma dropBat_off {W : Type} [DecidableEq W] (s : St W) : (dropBat s).off = s.off := by
  unfold dropBat; split_ifs <;> rfl

@[simp] lemma dropBat_dpath {W : Type} [DecidableEq W] (s : St W) : (dropBat s).dpath = s.dpath := by
  unfold dropBat; split_ifs <;> rfl

@[simp] lemma putS_id {W : Type} [DecidableEq W] (h : W) (s : St W) : (putS h s).id = s.id := by
  unfold putS; split_ifs <;> rfl

@[simp] lemma putS_hist {W : Type} [DecidableEq W] (h : W) (s : St W) : (putS h s).hist = s.hist := by
  unfold putS; split_ifs <;> rfl

@[simp] lemma putS_mode {W : Type} [DecidableEq W] (h : W) (s : St W) : (putS h s).mode = s.mode := by
  unfold putS; split_ifs <;> rfl

@[simp] lemma putS_a {W : Type} [DecidableEq W] (h : W) (s : St W) : (putS h s).a = s.a := by
  unfold putS; split_ifs <;> rfl

@[simp] lemma putS_stg {W : Type} [DecidableEq W] (h : W) (s : St W) : (putS h s).stg = s.stg := by
  unfold putS; split_ifs <;> rfl

@[simp] lemma putS_off {W : Type} [DecidableEq W] (h : W) (s : St W) : (putS h s).off = s.off := by
  unfold putS; split_ifs <;> rfl

@[simp] lemma putS_dpath {W : Type} [DecidableEq W] (h : W) (s : St W) : (putS h s).dpath = s.dpath := by
  unfold putS; split_ifs <;> rfl

@[simp] lemma promote_id {W : Type} [DecidableEq W] (s : St W) : (promote s).id = s.id := by
  unfold promote; split_ifs <;> rfl

@[simp] lemma promote_hist {W : Type} [DecidableEq W] (s : St W) : (promote s).hist = s.hist := by
  unfold promote; split_ifs <;> rfl

@[simp] lemma promote_mode {W : Type} [DecidableEq W] (s : St W) : (promote s).mode = s.mode := by
  unfold promote; split_ifs <;> rfl

@[simp] lemma promote_a {W : Type} [DecidableEq W] (s : St W) : (promote s).a = s.a := by
  unfold promote; split_ifs <;> rfl

@[simp] lemma promote_stg {W : Type} [DecidableEq W] (s : St W) : (promote s).stg = s.stg := by
  unfold promote; split_ifs <;> rfl

@[simp] lemma promote_off {W : Type} [DecidableEq W] (s : St W) : (promote s).off = s.off := by
  unfold promote; split_ifs <;> rfl

@[simp] lemma promote_dpath {W : Type} [DecidableEq W] (s : St W) : (promote s).dpath = s.dpath := by
  unfold promote; split_ifs <;> rfl

/-! ### The measure of the progress inside a phase -/

/-- The remaining moves of a cautious cycle in stage `stg` at offset `off`, `c = j - a`. -/
def cyc (stg off c : ℕ) : ℕ :=
  if stg = 0 then (c - off) + 2 * c + 3 else if stg = 1 then 2 * c + 2
  else if stg = 2 then off + c + 1 else (c - off) + 1

/-- The remaining moves of the walk (and after it). -/
def wRho (L X a stg off : ℕ) : Option ℕ → ℕ
  | none => (L - a) + X
  | some j => cyc stg off (j - a) + 3 * (L - (j + 1)) + X

/-- The remaining moves of a detour. -/
def detRem (s : St V) : ℕ :=
  if s.stg = 0 then (s.dpath.length - s.off) + s.dpath.length + (s.off - s.dpath.length) + 1
  else s.off


/-- The length of the agent's route. -/
noncomputable def rL (G : PortGraph V D) (h : V) (s : St V) : ℕ := ((phs G h s.hist).route s.id).length
/-- The length of the other route. -/
noncomputable def rLo (G : PortGraph V D) (h : V) (s : St V) : ℕ := ((phs G h s.hist).route (BlackHoleRingTwoAgents.oth s.id)).length
/-- The moves after the tail: a detour (D2) and the chase. -/
noncomputable def rX (G : PortGraph V D) (h : V) (s : St V) : ℕ := 2 * Fintype.card V + 1 + rLo G h s

/-- **The measure**: a bound on the moves the agent still makes in its current phase. -/
noncomputable def rho (G : PortGraph V D) (h : V) (s : St V) : ℕ :=
  match s.mode with
  | .start => 3 * rL G h s + rX G h s
  | .walk => wRho (rL G h s) (rX G h s) s.a s.stg s.off
      (nextNew h ((phs G h s.hist).route s.id) ((phs G h s.hist).part s.id) s.a)
  | .fetch => detRem s + 3 * rL G h s + rX G h s
  | .tail => (rL G h s - s.a) + rX G h s
  | .recyc => detRem s + rLo G h s
  | .chase => rLo G h s - s.a

/-- The routes of a history's phase have at most `2 n + 1` nodes. -/
def Jh (G : PortGraph V D) (h : V) (H : List (Fin 2 × ℕ)) : Prop :=
  ∀ i, ((phs G h H).route i).length ≤ 2 * Fintype.card V + 1

/-- Every move counts `1`. -/
def mv : Action D → ℕ
  | .go _ => 1
  | _ => 0

lemma jh_of (G : PortGraph V D) (h : V) (H : List (Fin 2 × ℕ)) (hH : H = [] ∨ 2 ≤ (phs G h H).U.card) : Jh G h H := by
  intro i
  rcases List.eq_nil_or_concat H with rfl | ⟨H0, e, rfl⟩
  · show ((BlackHoleMapLogMoves.pd0 G h).route i).length ≤ _
    unfold BlackHoleMapLogMoves.pd0
    split_ifs with hq
    · exact ((Classical.choose_spec hq).ok.route i).len
    · simp
  · simp only [List.concat_eq_append] at hH ⊢
    have hU : 2 ≤ (phs G h (H0 ++ [e])).U.card := by
      rcases hH with hH | hH
      · simp at hH
      · exact hH
    unfold phs at hU ⊢
    rw [BlackHoleTokensMapPhases.pdT_snoc] at hU ⊢
    simp only [BlackHoleTokensMapPhases.nextT] at hU ⊢
    unfold BlackHoleTokensMapPhases.nextPDT at hU ⊢
    split_ifs at hU ⊢ with hq
    · have spec := Classical.choose_spec hq
      rw [spec.hU] at hU
      exact ((spec.big hU).1.route i).len
    · simp

lemma nextNew_spec (h : V) {r : List V} {Pt : Finset V} {a j : ℕ} (hj : nextNew h r Pt a = some j) :
    a ≤ j ∧ BlackHoleMapLogMoves.IsNew h r Pt j := by
  unfold nextNew at hj
  have hm := List.mem_of_mem_head? hj
  simp only [List.mem_filter, decide_eq_true_eq] at hm
  exact hm.2

lemma ePath_len (G : PortGraph V D) (h : V) (X : Finset V) (x y : V) : (ePath G h X x y).length ≤ Fintype.card V := by
  unfold ePath
  split_ifs with hp
  · exact (Classical.choose_spec hp).len
  · show 1 ≤ _
    exact Fintype.card_pos_iff.mpr ⟨x⟩

lemma rho_cur (G : PortGraph V D) (h : V) (t : St V) (y : V) : rho G h { t with cur := y } = rho G h t := rfl

lemma rho_fresh_walk (G : PortGraph V D) (h : V) (t : St V) (hm : t.mode = .walk) (hs : t.stg = 0) (ho : t.off = 0) :
    rho G h t ≤ 3 * (rL G h t - t.a) + rX G h t := by
  simp only [rho, hm]
  rcases hn : nextNew h ((phs G h t.hist).route t.id) ((phs G h t.hist).part t.id) t.a with _ | j
  · simp only [wRho]; omega
  · obtain ⟨haj, hnew⟩ := nextNew_spec h hn
    have := hnew.1
    simp only [wRho, cyc, hs, ho, rL, ite_true] at this ⊢
    all_goals omega

/-- The result of an action keeps the history and lowers the measure (by one per move). -/
def Ares (G : PortGraph V D) (h : V) (s : St V) (r : St V × Action D) : Prop :=
  r.1.hist = s.hist ∧ rho G h r.1 + mv r.2 ≤ rho G h s

/-- The result of an adoption: a longer history, no move, and a stop or a fresh phase. -/
def Bres (G : PortGraph V D) (h : V) (s : St V) (r : St V × Action D) : Prop :=
  s.hist.length < r.1.hist.length ∧ mv r.2 = 0 ∧
    ((∃ l, r.2 = .stop l) ∨ (Jh G h r.1.hist ∧ rho G h r.1 ≤ 20 * Fintype.card V + 20))

/-- The possible results of an action. -/
def Res (G : PortGraph V D) (h : V) (s : St V) (r : St V × Action D) : Prop := Ares G h s r ∨ Bres G h s r

lemma res_goto (G : PortGraph V D) (h : V) {s t : St V} (y : V) (hh : t.hist = s.hist) (hr : rho G h t + 1 ≤ rho G h s) :
    Res G h s (goto G t y) := by
  left
  unfold goto
  split
  · refine ⟨hh, ?_⟩
    show rho G h { t with cur := y } + 1 ≤ _
    rw [rho_cur]
    exact hr
  · refine ⟨hh, ?_⟩
    show rho G h t + 0 ≤ _
    all_goals omega

lemma res_wait (G : PortGraph V D) (h : V) {s t : St V} (hh : t.hist = s.hist) (hr : rho G h t ≤ rho G h s) :
    Res G h s (t, .wait) := by
  left
  refine ⟨hh, ?_⟩
  show rho G h t + 0 ≤ _
  all_goals omega

lemma fresh_le (G : PortGraph V D) (h : V) {s t : St V} (hm : t.mode = .walk) (hs : t.stg = 0) (ho : t.off = 0) (k : ℕ)
    (hb : 3 * (rL G h t - t.a) + rX G h t + k ≤ rho G h s) : rho G h t + k ≤ rho G h s := by
  have := rho_fresh_walk G h t hm hs ho
  all_goals omega

lemma res_begin (G : PortGraph V D) (h : V) (s t : St V) (H' : List (Fin 2 × ℕ)) (fp : Option (List V))
    (hlen : s.hist.length < H'.length)
    (hfp : ∀ p, fp = some p → p.length ≤ 2 * Fintype.card V + 2) :
    Res G h s (begin G h t H' fp) := by
  right
  unfold begin
  split_ifs with hc
  · exact ⟨by simpa using hlen, rfl, Or.inl ⟨_, rfl⟩⟩
  · have h2 : 2 ≤ (phs G h H').U.card := by omega
    have hJ := jh_of G h H' (Or.inr h2)
    have hL := hJ t.id
    have hLo := hJ (BlackHoleRingTwoAgents.oth t.id)
    rcases fp with _ | p
    · refine ⟨by simpa using hlen, rfl, Or.inr ⟨by simpa using hJ, ?_⟩⟩
      have hf := rho_fresh_walk G h
        { setM1 { t with hist := H' } (code H'.length) with
          mode := .walk, a := 0, stg := 0, off := 0 } rfl rfl rfl
      refine le_trans hf ?_
      simp only [rL, rX, rLo, setM1_hist, setM1_id]
      all_goals omega
    · have hp := hfp p rfl
      refine ⟨by simpa using hlen, rfl, Or.inr ⟨by simpa using hJ, ?_⟩⟩
      simp only [rho, detRem, rL, rX, rLo, setM1_hist, setM1_id, ite_true]
      all_goals omega

lemma res_readAdopt (G : PortGraph V D) (h : V) (s t : St V) (hh : t.hist = s.hist) (oc : ℕ) (fp : Option (List V))
    (hfp : ∀ p, fp = some p → p.length ≤ 2 * Fintype.card V + 2) :
    Res G h s (readAdopt G h t oc fp) := by
  unfold readAdopt
  dsimp only
  apply res_begin G h s _ _ fp _ hfp
  split_ifs <;> simp [hh]

lemma res_postNew (G : PortGraph V D) (h : V) (s : St V) (e : Fin 2 × ℕ) : Res G h s (postNew G h s e) := by
  unfold postNew
  exact res_begin G h s _ _ none (by simp) (by simp)

lemma res_postChain (G : PortGraph V D) (h : V) (s : St V) (e : Fin 2 × ℕ) : Res G h s (postChain G h s e) := by
  unfold postChain
  exact res_begin G h s _ _ none (by simp) (by simp)

lemma res_start (G : PortGraph V D) (h : V) (s : St V) (hm : s.mode = .start) (oc : ℕ) : Res G h s (startAct G h s oc) := by
  unfold startAct
  split_ifs
  · exact res_readAdopt G h s _ (by simp) oc none (by simp)
  · apply res_wait G h (by simp)
    rw [← Nat.add_zero (rho G h _)]
    apply fresh_le G h rfl rfl rfl
    simp [rho, hm, rL, rX, rLo]

lemma res_walk (G : PortGraph V D) (h : V) (s : St V) (hm : s.mode = .walk) (hJ : Jh G h s.hist) (oc : ℕ) :
    Res G h s (walkAct G h s oc) := by
  have hL := hJ s.id
  unfold walkAct
  dsimp only
  split
  · rename_i hn
    split_ifs
    · exact res_readAdopt G h s s rfl oc none (by simp)
    · apply res_wait G h (by simp)
      simp [rho, hm, hn, wRho, rL, rLo, rX]
  · rename_i j hn
    obtain ⟨haj, hnew⟩ := nextNew_spec h hn
    have hj1 := hnew.1
    have hr : rho G h s = cyc s.stg s.off (j - s.a) +
        3 * (((phs G h s.hist).route s.id).length - (j + 1)) + rX G h s := by
      simp only [rho, hm, hn, wRho, rL]
    split_ifs
    all_goals first
      | exact res_readAdopt G h s s rfl oc none (by simp)
      | (refine res_readAdopt G h s s rfl oc _ ?_
         intro p hp
         simp only [Option.some.injEq] at hp
         subst hp
         simp only [seg, List.length_map, List.length_range]
         omega)
      | (apply res_goto G h _ (by simp)
         first
           | (rw [hr]; simp [rho, wRho, cyc, rL, rLo, rX, *] <;> omega)
           | (apply fresh_le G h (by simp [hm]) rfl rfl
              rw [hr]
              simp [cyc, rL, rLo, rX, *] <;> omega))

lemma res_fetch (G : PortGraph V D) (h : V) (s : St V) (hm : s.mode = .fetch) :
    Res G h s (detourAct G h s dropM2
      (fun t => { t with mode := .walk, a := 0, stg := 0, off := 0 })) := by
  unfold detourAct
  split_ifs with c1 c2 c3
  · apply res_goto G h _ (by simp)
    simp [rho, hm, detRem, c1, rL, rLo, rX]
    all_goals omega
  · apply res_goto G h _ (by simp)
    simp [rho, hm, detRem, c1, rL, rLo, rX]
    all_goals omega
  · apply res_goto G h _ (by simp)
    simp [rho, hm, detRem, c1, rL, rLo, rX]
    all_goals omega
  · apply res_wait G h (by simp)
    rw [← Nat.add_zero (rho G h _)]
    apply fresh_le G h rfl rfl rfl
    simp [rho, hm, detRem, c1, rL, rX, rLo]

lemma res_recyc (G : PortGraph V D) (h : V) (s : St V) (hm : s.mode = .recyc) :
    Res G h s (detourAct G h s dropBat (fun t => { t with mode := .chase, a := 0 })) := by
  unfold detourAct
  split_ifs with c1 c2 c3
  · apply res_goto G h _ (by simp)
    simp [rho, hm, detRem, c1, rLo]
    all_goals omega
  · apply res_goto G h _ (by simp)
    simp [rho, hm, detRem, c1, rLo]
    all_goals omega
  · apply res_goto G h _ (by simp)
    simp [rho, hm, detRem, c1, rLo]
    all_goals omega
  · apply res_wait G h (by simp)
    simp [rho, hm, detRem, c1, rLo]

lemma res_tail (G : PortGraph V D) (h : V) (s : St V) (hm : s.mode = .tail) (oc : ℕ) : Res G h s (tailAct G h s oc) := by
  unfold tailAct
  split_ifs with c1
  · apply res_goto G h _ (by simp)
    simp [rho, hm, rL, rLo, rX]
    all_goals omega
  · unfold preChase
    split
    · apply res_wait G h (by simp)
      simp [rho, hm, rL, rLo, rX]
      all_goals omega
    · rename_i L1 g hb
      have hp := ePath_len G h (phs G h s.hist).E s.cur L1
      split_ifs
      · exact res_postChain G h s _
      · apply res_wait G h (by simp)
        simp [rho, hm, rL, rLo, rX]
        all_goals omega
      · apply res_wait G h (by simp)
        simp [rho, hm, rL, rLo, rX]
        all_goals omega
      · apply res_wait G h (by simp)
        simp [rho, hm, detRem, rL, rLo, rX]
        all_goals omega

lemma res_chase (G : PortGraph V D) (h : V) (s : St V) (hm : s.mode = .chase) (oc : ℕ) : Res G h s (chaseAct G h s oc) := by
  unfold chaseAct
  dsimp only
  split
  · split_ifs
    · exact res_postNew G h s _
    · apply res_goto G h _ (by simp)
      simp [rho, hm, rLo]
      all_goals omega
    · exact res_wait G h rfl le_rfl
  · split_ifs
    · apply res_goto G h _ (by simp)
      simp [rho, hm, rLo]
      all_goals omega
    · exact res_wait G h rfl le_rfl

/-- **Every action** keeps the history and lowers the measure, or adopts. -/
lemma res_plan (G : PortGraph V D) (h : V) (s : St V) (hJ : Jh G h s.hist) (oc : ℕ) : Res G h s (plan G h s oc) := by
  unfold plan
  split
  · rename_i hm; exact res_start G h s hm oc
  · rename_i hm; exact res_walk G h s hm hJ oc
  · rename_i hm; exact res_fetch G h s hm
  · rename_i hm; exact res_tail G h s hm oc
  · rename_i hm; exact res_recyc G h s hm
  · rename_i hm; exact res_chase G h s hm oc

lemma rho_start_le (G : PortGraph V D) (h : V) (t : St V) (hm : t.mode = .start) (hJ : Jh G h t.hist) :
    rho G h t ≤ 20 * Fintype.card V + 20 := by
  have h1 := hJ t.id
  have h2 := hJ (BlackHoleRingTwoAgents.oth t.id)
  simp only [rho, hm, rL, rX, rLo]
  all_goals omega


/-! ### The count along the execution -/


lemma movesOf_zero {G : PortGraph V D} {h b : V} {σ : ℕ → Fin 2 × Bool} {i : Fin 2} : movesOf G h b σ i 0 = 0 := by
  simp [movesOf]

lemma movesOf_succ_of_not {G : PortGraph V D} {h b : V} {σ : ℕ → Fin 2 × Bool} {i : Fin 2} {t : ℕ}
    (hn : ¬((σ t).1 = i ∧ Assemble.BlackHole.IsMove (run (net G) b h (proto G h) σ t)
      (run (net G) b h (proto G h) σ (t + 1)) i)) :
    movesOf G h b σ i (t + 1) = movesOf G h b σ i t := by
  unfold movesOf
  rw [Finset.range_add_one, Finset.filter_insert, ite_cond_eq_false _ _ (eq_false hn)]

lemma movesOf_succ_le {G : PortGraph V D} {h b : V} {σ : ℕ → Fin 2 × Bool} {i : Fin 2} (t : ℕ) : movesOf G h b σ i (t + 1) ≤ movesOf G h b σ i t + 1 := by
  unfold movesOf
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs
  · exact Finset.card_insert_le _ _
  · omega

lemma not_move_of {G : PortGraph V D} {h b : V} {σ : ℕ → Fin 2 × Bool} {i : Fin 2} {t : ℕ} (hs : (run (net G) b h (proto G h) σ t).status i ≠ .here) :
    movesOf G h b σ i (t + 1) = movesOf G h b σ i t :=
  movesOf_succ_of_not (fun hc => hs hc.2.1)

/-- The invariant of the count. -/
def Inv (G : PortGraph V D) (h b : V) (σ : ℕ → Fin 2 × Bool) (i : Fin 2) (t : ℕ) : Prop :=
  movesOf G h b σ i t ≤
      (((run (net G) b h (proto G h) σ t).state i).hist.length + 1) * (20 * Fintype.card V + 20) ∧
    (((run (net G) b h (proto G h) σ t).status i = .here ∨
        ∃ p, (run (net G) b h (proto G h) σ t).status i = .transit p) →
      Jh G h ((run (net G) b h (proto G h) σ t).state i).hist ∧
      movesOf G h b σ i t + rho G h ((run (net G) b h (proto G h) σ t).state i) ≤
        (((run (net G) b h (proto G h) σ t).state i).hist.length + 1) *
          (20 * Fintype.card V + 20))

lemma inv_zero {G : PortGraph V D} {h b : V} {σ : ℕ → Fin 2 × Bool} {i : Fin 2} : Inv G h b σ i 0 := by
  have hJ0 : Jh G h ([] : List (Fin 2 × ℕ)) := jh_of G h [] (Or.inl rfl)
  have hr := rho_start_le G h ((run (net G) b h (proto G h) σ 0).state i) rfl hJ0
  refine ⟨by simp [movesOf_zero], fun _ => ⟨hJ0, ?_⟩⟩
  rw [movesOf_zero]
  show 0 + rho G h ((run (net G) b h (proto G h) σ 0).state i) ≤ (0 + 1) * _
  all_goals omega

lemma inv_succ {G : PortGraph V D} {h b : V} {σ : ℕ → Fin 2 × Bool} {i : Fin 2} (t : ℕ) (ih : Inv G h b σ i t) : Inv G h b σ i (t + 1) := by
  have hc : run (net G) b h (proto G h) σ (t + 1) =
      step (net G) b (proto G h) (run (net G) b h (proto G h) σ t) (σ t) := rfl
  rcases hσ : σ t with ⟨j, x⟩
  rw [hσ] at hc
  cases x with
  | false =>
    rw [step_false] at hc
    have hm : movesOf G h b σ i (t + 1) = movesOf G h b σ i t := by
      apply movesOf_succ_of_not
      rintro ⟨-, h1, p, h2⟩
      rw [hc, h1] at h2
      cases h2
    unfold Inv
    rw [hm, hc]
    exact ih
  | true =>
    by_cases hji : i = j
    · subst hji
      cases hs : (run (net G) b h (proto G h) σ t).status i with
      | here =>
        obtain ⟨hJ, hb⟩ := ih.2 (Or.inl hs)
        set c := run (net G) b h (proto G h) σ t with hcdef
        set s := c.state i with hsdef
        set r := plan G h s (c.board (c.pos i) - own h s s.cur) with hrdef
        rw [step_here (net G) b (proto G h) c i hs] at hc
        have hst : (run (net G) b h (proto G h) σ (t + 1)).state i = r.1 := by
          rw [hc]; simp [actStep, proto, BlackHoleTokensMapProto.actF, viewOf, hrdef, hsdef]
        have hsu : (run (net G) b h (proto G h) σ (t + 1)).status i =
            afterAct (net G) (c.pos i) r.2 := by
          rw [hc]; simp [actStep, proto, BlackHoleTokensMapProto.actF, viewOf, hrdef, hsdef]
        have hmv : movesOf G h b σ i (t + 1) ≤ movesOf G h b σ i t + mv r.2 := by
          rcases hr2 : r.2 with _ | p | l
          · rw [movesOf_succ_of_not]
            · simp [mv]
            · rintro ⟨-, -, p, h2⟩
              rw [hsu, hr2] at h2
              simp [afterAct] at h2
          · exact movesOf_succ_le t
          · rw [movesOf_succ_of_not]
            · simp [mv]
            · rintro ⟨-, -, p, h2⟩
              rw [hsu, hr2] at h2
              simp [afterAct] at h2
        have hres := res_plan G h s hJ (c.board (c.pos i) - own h s s.cur)
        rw [← hrdef] at hres
        unfold Inv
        rw [hst, hsu]
        rcases hres with ⟨hh, hrho⟩ | ⟨hlen, hm0, hstop⟩
        · rw [hh]
          exact ⟨by omega, fun _ => ⟨hJ, by omega⟩⟩
        · have hK : (s.hist.length + 1) * (20 * Fintype.card V + 20) + (20 * Fintype.card V + 20)
              ≤ (r.1.hist.length + 1) * (20 * Fintype.card V + 20) := by
            rw [show (s.hist.length + 1) * (20 * Fintype.card V + 20) + (20 * Fintype.card V + 20)
              = (s.hist.length + 2) * (20 * Fintype.card V + 20) by ring]
            exact Nat.mul_le_mul_right _ (by omega)
          refine ⟨by omega, fun hact => ?_⟩
          rcases hstop with ⟨l, hl⟩ | ⟨hJ', hr'⟩
          · rw [hl] at hact
            simp [afterAct] at hact
          · exact ⟨hJ', by omega⟩
      | transit p =>
        rw [step_transit (net G) b (proto G h) _ i p hs] at hc
        have hst : (run (net G) b h (proto G h) σ (t + 1)).state i =
            (run (net G) b h (proto G h) σ t).state i := by
          rw [hc]; unfold arriveStep; split_ifs <;> rfl
        have hm := not_move_of (G := G) (h := h) (b := b) (σ := σ) (i := i) (t := t)
          (by rw [hs]; simp)
        obtain ⟨h1, h2⟩ := ih
        unfold Inv
        rw [hm, hst]
        exact ⟨h1, fun _ => h2 (Or.inr ⟨p, hs⟩)⟩
      | dead =>
        rw [step_dead (net G) b (proto G h) _ i hs] at hc
        have hm := not_move_of (G := G) (h := h) (b := b) (σ := σ) (i := i) (t := t)
          (by rw [hs]; simp)
        unfold Inv
        rw [hm, hc]
        exact ih
      | done l =>
        rw [step_done (net G) b (proto G h) _ i l hs] at hc
        have hm := not_move_of (G := G) (h := h) (b := b) (σ := σ) (i := i) (t := t)
          (by rw [hs]; simp)
        unfold Inv
        rw [hm, hc]
        exact ih
    · have ho := step_other (net G) b (proto G h) (run (net G) b h (proto G h) σ t) (j, true) i hji
      rw [← hc] at ho
      have hm : movesOf G h b σ i (t + 1) = movesOf G h b σ i t := by
        apply movesOf_succ_of_not
        rintro ⟨h1, -⟩
        rw [hσ] at h1
        exact hji h1.symm
      unfold Inv
      rw [hm, ho.2.2.2, ho.2.1]
      exact ih


/-- **The moves of one agent**: at most `20 n + 20` per adopted phase. -/
theorem moves_agent_le (G : PortGraph V D) (h b : V) (hG : NoLoops G) (h2 : TwoConnected G)
    (σ : ℕ → Fin 2 × Bool) (T : ℕ) (i : Fin 2) :
    movesOf G h b σ i T ≤
      (((run (net G) b h (proto G h) σ T).state i).hist.length + 1) *
        (20 * Fintype.card V + 20) := by
  have key : ∀ t, Inv G h b σ i t := by
    intro t
    induction t with
    | zero => exact inv_zero
    | succ t ih => exact inv_succ t ih
  exact (key T).1

end MobilityMatters.Papers.BlackHoleTokensMapPhaseMoves
