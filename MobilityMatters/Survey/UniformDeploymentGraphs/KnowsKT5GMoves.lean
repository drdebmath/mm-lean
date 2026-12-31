module

public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GProtocol
public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GTokens
public import MobilityMatters.Survey.UniformDeploymentGraphs.Shared.RkPresStep

@[expose] public section

/-!
# Theorem 5 of [Shibata2022Almost], gathered phase: moves (hub task #3435 split)

The agents of `KnowsKT5GProtocol` make at most `60 n² + 60` moves in all, given soundness and
completeness: the minor moves at most once per round and not from round `DW n` on (it is then
informed with value `n` and stops, or receives/is done); each major moves at most `2n - 2` times
uninformed (the `(k+1)`-st token sighting comes by `2n - 1` clockwise moves,
`KnowsKT5GTokens.tok_period`), at most `Ttell n` times informed and at most `3` times in TellN;
with `k ≤ n` the total is at most `DW n + n (12 n + 13) ≤ 60 n² + 60`.

| Source | Lean name | Status |
| --- | --- | --- |
| [Shibata2022Almost] §4.1, Algorithms 4-6, proof of Theorem 5 (moves) | `protocol_moves` | PROVED (CONDITIONAL: soundness and completeness of the gathered-phase protocol variant) |
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GMoves

open MobilityMatters.Assemble.UniformDeployment
open MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GProtocol

/-- The number of moves made in one step of the position function `p` : `0` when `p (t + 1) = p t`, and `1` when the position changes. -/
def gmDelta {n : ℕ} (p : ℕ → ZMod n) (t : ℕ) : ℕ :=
  if p (t + 1) = p t then 0 else 1

/-- The total number of moves made in the first `t` steps of the position function `p`, summed as `gmDelta p a` over `a ∈ Finset.range t`. -/
def gmMoves {n : ℕ} (p : ℕ → ZMod n) (t : ℕ) : ℕ :=
  ∑ a ∈ Finset.range t, gmDelta p a

/-- Extending the horizon from `t` to `t + 1` adds exactly the move count `gmDelta p t` of the new step to `gmMoves p t`. -/
private theorem gm_moves_succ {n : ℕ} (p : ℕ → ZMod n) (t : ℕ) :
    gmMoves p (t + 1) = gmMoves p t + gmDelta p t := by
  exact Finset.sum_range_succ (gmDelta p) t

/-- A single step contributes at most one move: `gmDelta p t` is either `0` or `1`. -/
private theorem gm_delta_le {n : ℕ} (p : ℕ → ZMod n) (t : ℕ) :
    gmDelta p t ≤ 1 := by
  unfold gmDelta
  split <;> decide

/-- If the next position is obtained from `p t` by the move `a` through `moveResult .undirected e (p t) a` and `a = .stay`, then the position is unchanged and `gmDelta p t = 0`. -/
private theorem gm_delta_stay {n t : ℕ} {p : ℕ → ZMod n} {e : Option (ZMod n)}
    {a : Move} (hp : p (t + 1) = moveResult .undirected e (p t) a)
    (ha : a = .stay) : gmDelta p t = 0 := by
  have he : p (t + 1) = p t := by simpa only [ha, moveResult] using hp
  simp [gmDelta, he]

/-- The offsets `a < d` at which a token is met when walking from `x`: the set of `a ∈ Finset.range d` for which some agent `j` has `home j = x + (a : ZMod n)`. -/
def gmTokens {n k : ℕ} (home : Fin k → ZMod n) (x : ZMod n) (d : ℕ) :
    Finset ℕ :=
  (Finset.range d).filter fun a => ∃ j, home j = x + (a : ZMod n)

/-- Extending the window from `d` to `d + 1` increases the cardinality of `gmTokens home x d` by `1` exactly when the new offset `d` is a token position, i.e. when `decide (∃ j, home j = x + (d : ZMod n))` holds, and leaves it unchanged otherwise. -/
private theorem gm_tokens_succ {n k : ℕ} (home : Fin k → ZMod n) (x : ZMod n)
    (d : ℕ) :
    (gmTokens home x (d + 1)).card =
      (gmTokens home x d).card + (if decide (∃ j, home j = x + (d : ZMod n)) then 1 else 0) := by
  classical
  by_cases h : ∃ j, home j = x + (d : ZMod n)
  · have he : gmTokens home x (d + 1) = insert d (gmTokens home x d) := by
      ext a
      by_cases ha : a = d
      · subst a
        simp [gmTokens, h]
      · have hlt : a < d + 1 ↔ a < d := by omega
        simp [gmTokens, ha, hlt]
    have hd : d ∉ gmTokens home x d := by simp [gmTokens]
    simp [he, hd, h]
  · have he : gmTokens home x (d + 1) = gmTokens home x d := by
      ext a
      by_cases ha : a = d
      · subst a
        simp [gmTokens, h]
      · have hlt : a < d + 1 ↔ a < d := by omega
        simp [gmTokens, hlt]
    simp [he, h]

open MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GTokens in
/-- With `n` nonzero, `home` injective and `2 ≤ k`, a window that contains at most `k` token offsets, `(gmTokens home x d).card ≤ k`, must be shorter than `2 * n - 1`; hence `d < 2 * n - 1`. -/
private theorem gm_tokens_window {n k : ℕ} [NeZero n] {home : Fin k → ZMod n}
    (hh : Function.Injective home) (hk : 2 ≤ k) (x : ZMod n) (d : ℕ)
    (hd : (gmTokens home x d).card ≤ k) : d < 2 * n - 1 := by
  classical
  by_contra h
  have hcard : (gmTokens home x n).card = k := by
    simpa only [gmTokens, zero_add, one_mul] using
      tok_period home hh x (1 : ZMod n) (Or.inl rfl) 0
  have hn : n ≠ 0 := NeZero.ne n
  obtain ⟨a, ha, haLast⟩ : ∃ a ∈ gmTokens home x n, a ≠ n - 1 := by
    by_contra! h
    have hsub : gmTokens home x n ⊆ {n - 1} := fun a ha => Finset.mem_singleton.mpr (h a ha)
    have hle := Finset.card_le_card hsub
    rw [hcard, Finset.card_singleton] at hle
    omega
  have ha' : a < n ∧ ∃ j, home j = x + (a : ZMod n) := by
    simpa only [gmTokens, Finset.mem_filter, Finset.mem_range] using ha
  have hnot : a + n ∉ gmTokens home x n := by
    simp only [gmTokens, Finset.mem_filter, Finset.mem_range]
    omega
  have hsub : insert (a + n) (gmTokens home x n) ⊆ gmTokens home x d := by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · obtain ⟨j, hj⟩ := ha'.2
      simp only [gmTokens, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, ⟨j, by simpa [Nat.cast_add, ZMod.natCast_self] using hj⟩⟩
    · simp only [gmTokens, Finset.mem_filter, Finset.mem_range] at hb ⊢
      exact ⟨by omega, hb.2⟩
  have hi : (insert (a + n) (gmTokens home x n)).card = k + 1 := by
    rw [Finset.card_insert_of_notMem hnot, hcard]
  have hle := Finset.card_le_card hsub
  omega

/-- The token-sweep part of one `mStep` for a major in mode `0`: it advances `t` by one and updates `mlp` from `v.agents = k`, then applies `tokStart v.token` when `s.t = 0`, leaves the advanced state unchanged when `v.blocked`, and applies `tokMove k v.token` otherwise. -/
def gmMajorTok (k : ℕ) (s : PSt) (v : View) : PSt :=
  let s1 := { s with t := s.t + 1, mlp := decide (v.agents = k) && !s.mlp }
  if s.t = 0 then tokStart v.token s1
  else if v.blocked then s1 else tokMove k v.token s1

/-- From a major state `s` with `s.mode = 0`, writing `q` for `mStep k s v` and `a` for `gmMajorTok k s v`, the rank is preserved; if `q.1.mode = 0` the move is `.cw` and `q.1.D`, `q.1.f` and `q.1.c` agree with `a` while `a.nv = 0`; if `q.1.mode = 1` then `q.1.s = s.t` and `q.1.nv ≠ 0`; if `q.1.mode = 2` then `q.1.lm = s.t`. -/
private theorem gm_major_zero {k : ℕ} {s : PSt} {v : View} (hm : s.mode = 0) :
    let q := mStep k s v
    let a := gmMajorTok k s v
    q.1.rk = s.rk ∧
      (q.1.mode = 0 → q.2 = .cw ∧ q.1.D = a.D ∧ q.1.f = a.f ∧ q.1.c = a.c ∧ a.nv = 0) ∧
      (q.1.mode = 1 → q.1.s = s.t ∧ q.1.nv ≠ 0) ∧
      (q.1.mode = 2 → q.1.lm = s.t) := by
  let ml : Bool := decide (v.agents = k) && !s.mlp
  let ab : Bool := s.ab && (decide (s.t = 0) || v.blocked)
  let a := gmMajorTok k s v
  let nt := if ml = true ∧ s.hl = true ∧ ab = true ∧ 2 < s.t - s.lm then
    (s.t - s.lm) / 2 else 0
  let nv := if a.nv ≠ 0 then a.nv else nt
  let b := if ml then { a with lm := s.t, hl := true, ab := true, nv := nv }
    else { a with ab := ab, nv := nv }
  have hq : mStep k s v =
      (if nv = 0 then (b, .cw)
       else if ml then tellStart b s.t else ({ b with mode := 1, s := s.t }, .cw)) := by
    simp only [mStep, hm, gmMajorTok, ml, ab, a, nt, nv, b]
  have ha : a.rk = s.rk ∧ a.mode = 0 := by
    dsimp only [a, gmMajorTok]
    split
    · simp [tokStart, hm]
    · split <;> simp [tokMove, hm]
  dsimp only
  rw [hq]
  by_cases hn : nv = 0
  · have han : (gmMajorTok k s v).nv = 0 := by
      by_contra h
      have he : nv = (gmMajorTok k s v).nv := by
        change (if (gmMajorTok k s v).nv ≠ 0 then (gmMajorTok k s v).nv else nt) = _
        rw [ite_eq_left h]
      exact h (he.symm.trans hn)
    cases hl : ml <;> simp [hn, hl, b, ha.1, ha.2, han] <;> exact ⟨rfl, rfl, rfl⟩
  · cases hl : ml <;> simp [hn, hl, b, tellStart, ha.1]

/-- When `s.t ≠ 0`, `s.f ≤ s.D` and `s.c ≤ k`, and the token sweep `a = gmMajorTok k s v` produces no new value, `a.nv = 0`: then `a.f ≤ a.D` and `a.c ≤ k` are preserved, `a.D` grows by `1` unless `v.blocked`, and `a.c` grows by `1` exactly when `v.blocked` is false and `v.token` is true. -/
private theorem gm_major_tok_update {k : ℕ} {s : PSt} {v : View}
    (ht : s.t ≠ 0) (hf : s.f ≤ s.D) (hc : s.c ≤ k) (hn : (gmMajorTok k s v).nv = 0) :
    let a := gmMajorTok k s v
    a.f ≤ a.D ∧ a.c ≤ k ∧
      a.D = s.D + (if v.blocked then 0 else 1) ∧
      a.c = s.c + (if v.blocked then 0 else if v.token then 1 else 0) := by
  cases hb : v.blocked
  · cases htok : v.token <;>
      simp [gmMajorTok, ht, hb, htok, tokMove] at hn ⊢ <;>
      (try split_ifs at hn ⊢) <;> omega
  · simp [gmMajorTok, ht, hb, hf, hc]

/-- From a major state `s` with `s.mode = 1`, writing `q` for `mStep k s v`, the rank is preserved and the mode does not decrease below `1`; if `q.1.mode = 1` then `q.1.s = s.s` and `q.1.nv = s.nv`, and any move other than `.stay` satisfies `s.t < s.s + Ttell s.nv`; if `q.1.mode = 2` then `q.1.lm = s.t`. -/
private theorem gm_major_one {k : ℕ} {s : PSt} {v : View} (hm : s.mode = 1) :
    let q := mStep k s v
    q.1.rk = s.rk ∧ 1 ≤ q.1.mode ∧
      (q.1.mode = 1 → q.1.s = s.s ∧ q.1.nv = s.nv ∧
        (q.2 ≠ .stay → s.t < s.s + Ttell s.nv)) ∧
      (q.1.mode = 2 → q.1.lm = s.t) := by
  simp only [mStep, hm]
  split
  · simp [tellStart]
  · split <;> simp_all

def gmReturn (s : PSt) (v : View) : Bool :=
  if s.rk = 1 ∨ s.rk = 2 then
    if s.t = s.lm + 1 then !v.blocked else s.aw && v.blocked
  else false

private theorem gm_major_two {k : ℕ} {s : PSt} {v : View} (hm : s.mode = 2) :
    let q := mStep k s v
    q.1.rk = s.rk ∧ 2 ≤ q.1.mode ∧
      (q.1.mode = 2 → q.1.lm = s.lm ∧ (gmReturn s v = false → q.2 = .stay) ∧
        ∀ v' : View, s.lm < s.t →
          (gmReturn s v = false ∨ v'.blocked = false) → gmReturn q.1 v' = false) := by
  simp only [mStep, hm, tellStep]
  by_cases hr : s.rk = 1 ∨ s.rk = 2
  · simp only [hr, ↓reduceIte]
    split
    · refine ⟨rfl, Nat.le_refl 2, fun _ => ⟨rfl, ?_, ?_⟩⟩
      · intro h
        simp only [gmReturn, hr, ↓reduceIte] at h
        simp [h]
      · intro v' ht h
        have htime : s.t ≠ s.lm := Nat.ne_of_gt ht
        rcases h with ha | hb
        · simp only [gmReturn, hr, ↓reduceIte] at ha
          simp [gmReturn, hr, htime, ha]
        · simp [gmReturn, hr, htime, hb]
    · rename_i hlate
      have htime : s.t ≠ s.lm + 1 := by omega
      simp only [htime, ↓reduceIte]
      split <;> simp
  · simp only [hr, ↓reduceIte]
    split
    · simp
    · split <;> simp [gmReturn, hr]

private theorem gm_major_done {k : ℕ} {s : PSt} {v : View} (hm : 3 ≤ s.mode) :
    mStep k s v =
      ({ s with t := s.t + 1, mlp := decide (v.agents = k) && !s.mlp }, .stay) := by
  simp only [mStep]
  split <;> first | rfl | omega

private theorem gm_step_rank (k : ℕ) (s : PSt) (v : View) :
    (pStepS k s v).1.rk = s.rk := by
  exact Shared.RkPresStep.pStepS_rk k s v

private theorem gm_minor_stop {k : ℕ} {s : PSt} {v : View}
    (hn : s.nv ≠ 0) (ht : DW s.nv ≤ s.t) : (wStep k s v).2 = .stay := by
  by_cases hm : s.mode ≤ 2
  · simp [wStep, hn, ht, hm]
  · have h : ¬ (s.nv ≠ 0 ∧ DW s.nv ≤ s.t ∧ s.mode ≤ 2) := fun hh => hm hh.2.2
    simp only [wStep, h, ↓reduceIte]
    split <;> first | omega | rfl | (split <;> rfl)

structure GMPath (n k : ℕ) (home : Fin k → ZMod n) (x : ZMod n) (r : ℕ) where
  state : ℕ → PSt
  pos : ℕ → ZMod n
  view : ℕ → View
  edge : ℕ → Option (ZMod n)
  init : state 0 = ⟨r, 0, if r = 0 then 1 else 0, 0, 0, 0, false, 0, false, false, 0, 0, false, 0⟩
  initPos : pos 0 = x
  clock : ∀ t, (state t).t = t
  token : ∀ t, (view t).token = decide (∃ j, home j = pos t)
  next : ∀ t, let q := pStepS k (state t) (view t)
    state (t + 1) = q.1 ∧
      pos (t + 1) = moveResult .undirected (edge t) (pos t) q.2 ∧
      (view (t + 1)).blocked = decide (q.2 ≠ .stay ∧ pos (t + 1) = pos t)

def gmRunPath {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)}
    {c : ℕ → Conf n k ℕ} (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c)
    (i : Fin k) : GMPath n k home x (rk i) := by
  refine
    { state := fun t => PSt.dec ((c t).st i)
      pos := fun t => (c t).pos i
      view := fun t => viewOf home (c t) i
      edge := e
      init := ?_
      initPos := ?_
      clock := ?_
      token := ?_
      next := ?_ }
  · rw [hc.1]
    simp only [pInit, dec_enc]
  · rw [hc.1]
  · intro t
    obtain ⟨s, he, ht, _⟩ := run_inv hs hc t i
    rw [he, dec_enc, ht]
  · intro t
    rfl
  · intro t
    let q := pStepS k (PSt.dec ((c t).st i)) (viewOf home (c t) i)
    have hp : (c (t + 1)).pos i = moveResult .undirected (e t) ((c t).pos i) q.2 := by
      rw [hc.2 t]
      simp [Conf.nextN, pK, pStep, q]
    refine ⟨?_, hp, ?_⟩
    · rw [hc.2 t]
      simp [Conf.nextN, pK, pStep, dec_enc]
    · change (c (t + 1)).blocked i = decide (q.2 ≠ .stay ∧ (c (t + 1)).pos i = (c t).pos i)
      rw [hp, hc.2 t]
      simp only [Conf.nextN, pK, Bool.not_false, Bool.and_self, ↓reduceIte, pStep, q]
      have sameDecide (p : Prop) (a b : Decidable p) : @decide p a = @decide p b :=
        congrArg (fun choice => @decide p choice) (Subsingleton.elim a b)
      exact sameDecide _ _ _

private theorem gm_path_rank {n k r : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    (P : GMPath n k home x r) : ∀ t, (P.state t).rk = r
  | 0 => by rw [P.init]
  | t + 1 => by rw [(P.next t).1, gm_step_rank, gm_path_rank P t]

private theorem gm_major_next {n k r : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    (P : GMPath n k home x r) (hr : r ≠ 0) (t : ℕ) :
    let q := mStep k (P.state t) (P.view t)
    P.state (t + 1) = q.1 ∧
      P.pos (t + 1) = moveResult .undirected (P.edge t) (P.pos t) q.2 ∧
      (P.view (t + 1)).blocked = decide (q.2 ≠ .stay ∧ P.pos (t + 1) = P.pos t) := by
  simpa only [pStepS, gm_path_rank P t, hr, ↓reduceIte] using P.next t

private theorem gm_major_mono {n k r : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    (P : GMPath n k home x r) (hr : r ≠ 0) (t : ℕ) :
    (P.state t).mode ≤ (P.state (t + 1)).mode := by
  rw [(gm_major_next P hr t).1]
  obtain hm | hm | hm | hm :
      (P.state t).mode = 0 ∨ (P.state t).mode = 1 ∨
        (P.state t).mode = 2 ∨ 3 ≤ (P.state t).mode := by omega
  · rw [hm]
    exact Nat.zero_le _
  · rw [hm]
    exact (gm_major_one (k := k) (v := P.view t) hm).2.1
  · rw [hm]
    exact (gm_major_two (k := k) (v := P.view t) hm).2.1
  · rw [gm_major_done hm]

private theorem gm_path_cw {n k r : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    (P : GMPath n k home x r) (hr : r ≠ 0) (t : ℕ)
    (ha : (mStep k (P.state t) (P.view t)).2 = .cw) :
    P.pos (t + 1) = P.pos t + (gmDelta P.pos t : ZMod n) ∧
      gmDelta P.pos t = (if (P.view (t + 1)).blocked then 0 else 1) := by
  obtain ⟨_, hp, hb⟩ := gm_major_next P hr t
  rw [ha] at hp hb
  by_cases he : P.pos (t + 1) = P.pos t
  · simp [gmDelta, he, hb]
  · refine ⟨?_, by simp [gmDelta, he, hb]⟩
    simp only [gmDelta, he, ↓reduceIte, Nat.cast_one]
    simp only [moveResult] at hp
    split at hp
    · exact False.elim (he hp)
    · exact hp

/-- The counters at the next round describe moves through the current node. -/
private theorem gm_zero_window {n k r : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    (P : GMPath n k home x r) (hr : r ≠ 0) (hk : 0 < k) :
    ∀ t, (P.state (t + 1)).mode = 0 →
      (P.state (t + 1)).D = gmMoves P.pos t ∧
      P.pos t = x + (gmMoves P.pos t : ZMod n) ∧
      (P.state (t + 1)).c = (gmTokens home x (gmMoves P.pos t + 1)).card ∧
      (P.state (t + 1)).f ≤ (P.state (t + 1)).D ∧ (P.state (t + 1)).c ≤ k
  | 0 => by
    intro hm
    have hm0 : (P.state 0).mode = 0 := by simp [P.init, hr]
    have hz := gm_major_zero (k := k) (v := P.view 0) hm0
    dsimp only at hz
    rw [← (gm_major_next P hr 0).1] at hz
    obtain ⟨_, hD, hf, hC, _⟩ := hz.2.1 hm
    simp [gmMajorTok, P.clock, tokStart] at hD hf hC
    refine ⟨by simpa [gmMoves] using hD, by simp [gmMoves, P.initPos], ?_, ?_, ?_⟩
    · rw [hC, P.token, P.initPos]
      have hcard := gm_tokens_succ home x 0
      have hzero : (gmTokens home x 0).card = 0 := by simp [gmTokens]
      simpa [gmMoves, hzero] using hcard.symm
    · rw [hf, hD]
    · rw [hC]
      split <;> omega
  | t + 1 => by
    intro hm
    have hm1 : (P.state (t + 1)).mode = 0 := by
      have hh := gm_major_mono P hr (t + 1)
      omega
    have hm0 : (P.state t).mode = 0 := by
      have hh := gm_major_mono P hr t
      omega
    obtain ⟨hD, hp, hC, hf, hc⟩ := gm_zero_window P hr hk t hm1
    have hz0 := gm_major_zero (k := k) (v := P.view t) hm0
    dsimp only at hz0
    have hcw := (hz0.2.1 (by rw [← (gm_major_next P hr t).1, hm1])).1
    obtain ⟨hpos, hdelta⟩ := gm_path_cw P hr t hcw
    have hz := gm_major_zero (k := k) (v := P.view (t + 1)) hm1
    dsimp only at hz
    rw [← (gm_major_next P hr (t + 1)).1] at hz
    obtain ⟨_, hD', hf', hC', hn⟩ := hz.2.1 hm
    have ht : (P.state (t + 1)).t ≠ 0 := by simp [P.clock]
    obtain ⟨hfa, hca, hDa, hCa⟩ := gm_major_tok_update ht hf hc hn
    have hp' : P.pos (t + 1) = x + (gmMoves P.pos (t + 1) : ZMod n) := by
      rw [hpos, hp, gm_moves_succ, Nat.cast_add, add_assoc]
    refine ⟨?_, hp', ?_, ?_, hC'.trans_le hca⟩
    · rw [hD', hDa, gm_moves_succ, hD, hdelta]
    · rw [hC', hCa, hC, gm_moves_succ, hdelta]
      cases hb : (P.view (t + 1)).blocked
      · have htok := P.token (t + 1)
        rw [hp', gm_moves_succ, hdelta] at htok
        simp [hb, htok, gm_tokens_succ]
      · simp
    · rw [hf', hD']
      exact hfa

private theorem gm_uninformed_moves {n k r : ℕ} [NeZero n]
    {home : Fin k → ZMod n} {x : ZMod n} (P : GMPath n k home x r)
    (hr : r ≠ 0) (hh : Function.Injective home) (hk : 2 ≤ k) :
    ∀ t, (P.state t).mode = 0 → gmMoves P.pos t ≤ 2 * n - 2
  | 0, _ => by simp [gmMoves]
  | t + 1, hm => by
    obtain ⟨_, _, hc, _, hle⟩ := gm_zero_window P hr (by omega) t hm
    have hw := gm_tokens_window hh hk x (gmMoves P.pos t + 1) (hc ▸ hle)
    have hd := gm_delta_le P.pos t
    rw [gm_moves_succ]
    omega

/-- Charge TellN's first move on entry, then at most one return and one final pulse. -/
def gmMajorBound {n k r : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    (P : GMPath n k home x r) (t : ℕ) : Prop :=
  let a := P.state t
  (a.mode = 1 → a.nv = n ∧ a.s < t ∧
    gmMoves P.pos t ≤ 2 * n + min (Ttell n) (t - (a.s + 1))) ∧
  (a.mode = 2 → a.lm < t ∧
    gmMoves P.pos t ≤ 2 * n + Ttell n + 1 + (if gmReturn a (P.view t) then 0 else 1)) ∧
  (3 ≤ a.mode → gmMoves P.pos t ≤ 2 * n + Ttell n + 3)

private theorem gm_major_budget {n k r : ℕ} [NeZero n]
    {home : Fin k → ZMod n} {x : ZMod n} (P : GMPath n k home x r)
    (hr : r ≠ 0) (hh : Function.Injective home) (hk : 2 ≤ k)
    (hsound : ∀ t, (P.state t).nv ≠ 0 → (P.state t).nv = n) :
    ∀ t, gmMajorBound P t := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  intro t
  induction t with
  | zero => simp [gmMajorBound, P.init, hr]
  | succ t ih =>
    obtain ⟨hq, hp, hb⟩ := gm_major_next P hr t
    have hd := gm_delta_le P.pos t
    dsimp only [gmMajorBound] at ih ⊢
    obtain hm | hm | hm | hm :
        (P.state t).mode = 0 ∨ (P.state t).mode = 1 ∨
          (P.state t).mode = 2 ∨ 3 ≤ (P.state t).mode := by omega
    · have hbefore := gm_uninformed_moves P hr hh hk t hm
      have hz := gm_major_zero (k := k) (v := P.view t) hm
      dsimp only at hz
      rw [← hq] at hz
      refine ⟨?_, ?_, ?_⟩
      · intro h
        obtain ⟨hs, hn⟩ := hz.2.2.1 h
        refine ⟨hsound _ hn, ?_, ?_⟩
        · rw [hs, P.clock]
          omega
        · have hentry : (P.state (t + 1)).s = t := hs.trans (P.clock t)
          have hcap : gmMoves P.pos t + gmDelta P.pos t ≤ 2 * n := by omega
          rw [gm_moves_succ, hentry, Nat.sub_self, Nat.min_zero, Nat.add_zero]
          exact hcap
      · intro h
        refine ⟨?_, ?_⟩
        · rw [hz.2.2.2 h, P.clock]
          omega
        · rw [gm_moves_succ]
          split <;> omega
      · intro _
        rw [gm_moves_succ]
        omega
    · obtain ⟨hn, hstart, hbefore⟩ := ih.1 hm
      have ho := gm_major_one (k := k) (v := P.view t) hm
      dsimp only at ho
      rw [← hq] at ho
      have hcap : gmMoves P.pos t ≤ 2 * n + Ttell n :=
        hbefore.trans (Nat.add_le_add_left (min_le_left _ _) _)
      refine ⟨?_, ?_, ?_⟩
      · intro h
        obtain ⟨hs, hn', htry⟩ := ho.2.2.1 h
        refine ⟨hn'.trans hn, by omega, ?_⟩
        rw [gm_moves_succ, hs]
        by_cases ha : (mStep k (P.state t) (P.view t)).2 = .stay
        · rw [gm_delta_stay hp ha]
          omega
        · have ht := htry ha
          rw [P.clock, hn] at ht
          omega
      · intro h
        refine ⟨?_, ?_⟩
        · rw [ho.2.2.2 h, P.clock]
          omega
        · rw [gm_moves_succ]
          split <;> omega
      · intro _
        rw [gm_moves_succ]
        omega
    · obtain ⟨hlm, hbefore⟩ := ih.2.1 hm
      have ht : (P.state t).lm < (P.state t).t := by rwa [P.clock]
      have htell := gm_major_two (k := k) (v := P.view t) hm
      dsimp only at htell
      rw [← hq] at htell
      refine ⟨?_, ?_, ?_⟩
      · intro h
        have hle := htell.2.1
        omega
      · intro h
        obtain ⟨hlm', hstay, hreturn⟩ := htell.2.2 h
        refine ⟨by omega, ?_⟩
        cases ha : gmReturn (P.state t) (P.view t)
        · have ha' := hreturn (P.view (t + 1)) ht (Or.inl ha)
          rw [gm_moves_succ, gm_delta_stay hp (hstay ha)]
          simpa [ha, ha'] using hbefore
        · simp [ha] at hbefore
          rw [gm_moves_succ]
          by_cases he : P.pos (t + 1) = P.pos t
          · simp only [gmDelta, he, ↓reduceIte, add_zero]
            split <;> omega
          · have hblocked : (P.view (t + 1)).blocked = false := by simp [hb, he]
            have ha' := hreturn (P.view (t + 1)) ht (Or.inr hblocked)
            simp [ha']
            omega
      · intro _
        rw [gm_moves_succ]
        split at hbefore <;> omega
    · have hdone := gm_major_done (k := k) (v := P.view t) hm
      have hm' : (P.state (t + 1)).mode = (P.state t).mode := by rw [hq, hdone]
      have ha : (mStep k (P.state t) (P.view t)).2 = .stay := by rw [hdone]
      refine ⟨?_, ?_, fun _ => ?_⟩
      · intro h
        omega
      · intro h
        omega
      · simpa only [gm_moves_succ, gm_delta_stay hp ha, Nat.add_zero] using ih.2.2 hm

private theorem gm_major_moves {n k r : ℕ} [NeZero n]
    {home : Fin k → ZMod n} {x : ZMod n} (P : GMPath n k home x r)
    (hr : r ≠ 0) (hh : Function.Injective home) (hk : 2 ≤ k)
    (hsound : ∀ t, (P.state t).nv ≠ 0 → (P.state t).nv = n) (t : ℕ) :
    gmMoves P.pos t ≤ 2 * n + Ttell n + 3 := by
  have h := gm_major_budget P hr hh hk hsound t
  dsimp only [gmMajorBound] at h
  obtain hm | hm | hm | hm :
      (P.state t).mode = 0 ∨ (P.state t).mode = 1 ∨
        (P.state t).mode = 2 ∨ 3 ≤ (P.state t).mode := by omega
  · have hle := gm_uninformed_moves P hr hh hk t hm
    omega
  · have hle := (h.1 hm).2.2
    have hmin := min_le_left (Ttell n) (t - ((P.state t).s + 1))
    omega
  · have hle := (h.2.1 hm).2
    split at hle <;> omega
  · exact h.2.2 hm

private theorem gm_minor_moves {n k r : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    (P : GMPath n k home x r) (hr : r = 0) (hn : 0 < n)
    (hout : ∀ t, DW n ≤ t → (P.state t).nv = n) :
    ∀ t, gmMoves P.pos t ≤ min t (DW n) := by
  intro t
  induction t with
  | zero => simp [gmMoves]
  | succ t ih =>
    rw [gm_moves_succ]
    by_cases ht : t < DW n
    · have hd := gm_delta_le P.pos t
      omega
    · have hnv := hout t (by omega)
      have hstop : DW (P.state t).nv ≤ (P.state t).t := by
        rw [hnv, P.clock]
        omega
      have ha := gm_minor_stop (k := k) (v := P.view t) (by omega) hstop
      have hp := (P.next t).2.1
      simp only [pStepS, gm_path_rank P t, hr, ↓reduceIte] at hp
      rw [gm_delta_stay hp ha]
      omega

/-- **Moves**: at most `60 n² + 60` moves in all, at every round. -/
theorem protocol_moves {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c)
    (hsound : ∀ t i v, pOut k ((c t).st i) = some v → v = n)
    (hcompl : ∀ t, 16 * n ^ 2 + 40 * n + 19 ≤ t → ∀ i, pOut k ((c t).st i) ≠ none) :
    ∀ t, (∑ s ∈ Finset.range t, ∑ i : Fin k,
      if (c (s + 1)).pos i = (c s).pos i then 0 else 1) ≤ 60 * n ^ 2 + 60 := by
  classical
  intro t
  have hkn := hs.2.2.1
  have hk : 0 < k := lt_of_lt_of_le (by decide : 0 < 4) hs.2.1
  have hn : 4 ≤ n := hs.2.1.trans hkn
  let _ : NeZero n := ⟨by omega⟩
  let rank (i : Fin k) : Fin k := ⟨rk i, hs.2.2.2.2.2 i⟩
  have hrank : Function.Injective rank :=
    fun _ _ he => hs.2.2.2.2.1 (congrArg Fin.val he)
  obtain ⟨minor, hminor⟩ := Finite.surjective_of_injective hrank ⟨0, hk⟩
  have hminorRank : rk minor = 0 := congrArg Fin.val hminor
  let majorBound := 2 * n + Ttell n + 3
  have hcost : ∀ i : Fin k, gmMoves (fun u => (c u).pos i) t ≤
      if i = minor then DW n else majorBound := by
    intro i
    let P := gmRunPath hs hc i
    change gmMoves P.pos t ≤ if i = minor then DW n else majorBound
    have hout : ∀ u, (P.state u).nv ≠ 0 → (P.state u).nv = n := by
      intro u h
      change (PSt.dec ((c u).st i)).nv ≠ 0 at h
      change (PSt.dec ((c u).st i)).nv = n
      exact hsound u i _ (by simp only [pOut, h, ↓reduceIte])
    by_cases hi : i = minor
    · have hiRank : rk i = 0 := (congrArg rk hi).trans hminorRank
      have hcomplete : ∀ u, DW n ≤ u → (P.state u).nv = n := by
        intro u hu
        apply hout u
        intro hz
        have htime : 16 * n ^ 2 + 40 * n + 19 ≤ u := by unfold DW at hu; omega
        apply hcompl u htime i
        change (PSt.dec ((c u).st i)).nv = 0 at hz
        simp only [pOut, hz, ↓reduceIte]
      simpa only [hi, ↓reduceIte] using
        (gm_minor_moves P hiRank (by omega) hcomplete t).trans (min_le_right t (DW n))
    · have hiRank : rk i ≠ 0 := fun he => hi (hs.2.2.2.2.1 (he.trans hminorRank.symm))
      have hk2 : 2 ≤ k := Nat.le_trans (by decide) hs.2.1
      simpa only [hi, ↓reduceIte] using
        gm_major_moves P hiRank hs.2.2.2.1 hk2 hout t
  rw [Finset.sum_comm]
  change (∑ i : Fin k, gmMoves (fun u => (c u).pos i) t) ≤ _
  calc
    _ ≤ ∑ i : Fin k, if i = minor then DW n else majorBound :=
      Finset.sum_le_sum fun i _ => hcost i
    _ = DW n + (k - 1) * majorBound := by
      have hmem : minor ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ minor
      rw [← Finset.sum_erase_add _ _ hmem]
      have hsum :
          (∑ i ∈ Finset.univ.erase minor, if i = minor then DW n else majorBound) =
            ∑ _i ∈ Finset.univ.erase minor, majorBound := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [Finset.ne_of_mem_erase hi]
      rw [hsum]
      simp [Finset.card_erase_of_mem hmem, Nat.add_comm]
    _ ≤ DW n + n * majorBound :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    _ ≤ 60 * n ^ 2 + 60 := by
      unfold majorBound DW Ttell
      have hnn : 4 * n ≤ n * n := Nat.mul_le_mul_right n hn
      nlinarith

end MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GMoves
