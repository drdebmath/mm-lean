module

public import MobilityMatters.Survey.Rendezvous.Rows.AsyncAnonymousRouteDefs
public import MobilityMatters.Survey.Rendezvous.Rows.AsyncAnonymousTunnel
public import MobilityMatters.Survey.Rendezvous.Rows.AsyncAnonymousViews
public import Mathlib.Logic.Encodable.Basic

@[expose] public section

/-!
# A universal route strategy by finite prefix extension

Hub task #3162, part of #2390. Each stage extends a strategy prefix to produce a
tunnel for one coded finite instance. The limit strategy uses classical choice.

| Source | Lean | Status |
|---|---|---|
| Guilbault–Pelc (2011), Lemma 1 and Theorem 1, sufficiency, pp. 429–431 | `exists_universal` | PROVED (existence in the fair atomic D1 route model) |
| Guilbault–Pelc (2011), Section 3, Algorithm Deterministic-RV, pp. 428–429 | — | NOT FORMALISED |
-/

namespace MobilityMatters.Survey.Rendezvous.AsyncAnonymousRoutes

abbrev GPGraph (V : Type*) (D : ℕ) := MobilityMatters.Graphs.AgentsRound.PortGraph V D

/-- `τ` agrees with `σ` on every history of length at most `N`: for such a history `h`, `τ h = σ h`. -/
def gpAgree (σ τ : Strategy) (N : ℕ) : Prop :=
  ∀ h, h.length ≤ N → τ h = σ h

/-- The history recorded by the solo run of `σ` from `u` after `k` moves has length `k + 1`: one initial observation plus one new observation per move. -/
theorem gpHistoryLength {V : Type*} {D : ℕ} (G : GPGraph V D)
    (σ : Strategy) (u : V) (k : ℕ) : (soloRun G σ u k).2.length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [soloRun, ih]

/-- Taking a prefix of length `j` from an appended list `xs ++ ys` sees only `xs`, provided `j ≤ xs.length`. -/
theorem gpTakeAppend {α : Type*} (xs ys : List α) (j : ℕ) (h : j ≤ xs.length) :
    (xs ++ ys).take j = xs.take j := by
  induction xs generalizing j with
  | nil =>
    have hj : j = 0 := by simpa using h
    subst j
    rfl
  | cons x xs ih =>
    cases j with
    | zero => rfl
    | succ j =>
      have hj : j ≤ xs.length := by simpa using h
      change x :: (xs ++ ys).take j = x :: xs.take j
      rw [ih j hj]

/-- When `i ≤ j`, the first `i + 1` entries of the history of the solo run after `j` moves are exactly the history after `i` moves. -/
theorem gpHistoryTake {V : Type*} {D : ℕ} (G : GPGraph V D) (σ : Strategy) (u : V)
    {i j : ℕ} (h : i ≤ j) :
    (soloRun G σ u j).2.take (i + 1) = (soloRun G σ u i).2 := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    rfl
  | succ j ih =>
    rcases eq_or_lt_of_le h with he | hlt
    · subst i
      rw [← gpHistoryLength G σ u (j + 1)]
      simp
    · change ((soloRun G σ u j).2 ++ [_]).take (i + 1) = _
      rw [gpTakeAppend _ _ _ (by rw [gpHistoryLength]; omega)]
      exact ih (by omega)

/-- If `τ` agrees with `σ` on histories of length at most `N`, then their solo runs from `u` coincide at every step `k ≤ N` (both position and recorded history). -/
theorem gpSoloAgree {V : Type*} {D : ℕ} (G : GPGraph V D) (u : V)
    {σ τ : Strategy} {N k : ℕ} (ha : gpAgree σ τ N) (hk : k ≤ N) :
    soloRun G τ u k = soloRun G σ u k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hr := ih (by omega)
    have hh := ha (soloRun G σ u k).2 (by rw [gpHistoryLength]; omega)
    simp only [soloRun, hr, hh]

/-- The last element of a list, or the default `z` when the list is empty. The recursion keeps the most recent element seen so far as the default for the tail. -/
def gpLast {α : Type*} (z : α) : List α → α
  | [] => z
  | x :: xs => gpLast x xs

/-- Appending a singleton `[x]` makes `x` the last element, regardless of the preceding list `xs` or the default `z`. -/
theorem gpLastAppend {α : Type*} (xs : List α) (z x : α) :
    gpLast z (xs ++ [x]) = x := by
  induction xs generalizing z with
  | nil => rfl
  | cons y ys ih => exact ih y

/-- The entry (arrival) port at the node reached after `k` moves of the solo run of `σ` from `u`. It is `0` by convention at `k = 0`; for `k + 1` it is the second component of the step taken from the position after `k` moves, using `σ`'s action on the history after `k` moves. -/
def gpEntry {V : Type*} {D : ℕ} (G : GPGraph V D) (σ : Strategy) (u : V) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (stepNode G (soloPos G σ u k) (σ (soloRun G σ u k).2)).2

/-- The last recorded observation of the solo run after `k` moves is the pair of the degree of the current position and the entry port `gpEntry G σ u k` (with default `(0, 0)` for the empty-list case, which does not occur here). -/
theorem gpLastObservation {V : Type*} {D : ℕ}
    (G : GPGraph V D) (σ : Strategy) (u : V) (k : ℕ) :
    gpLast (0, 0) (soloRun G σ u k).2 =
      (G.degree (soloPos G σ u k), gpEntry G σ u k) := by
  cases k with
  | zero => rfl
  | succ k => simp only [soloPos, soloRun, gpLastAppend, gpEntry]

/-- For a valid port `p` at `x`, i.e. `p.val < G.degree x`, stepping from `x` by `p` goes to the neighbour `G.nbr x p` and returns the reverse port `(G.rev x p).val` at that neighbour, with no modular reduction. -/
theorem gpStepValid {V : Type*} {D : ℕ} (G : GPGraph V D) {x : V} {p : Fin D}
    (hp : p.val < G.degree x) :
    stepNode G x p.val = (G.nbr x p, (G.rev x p).val) := by
  have hx : 0 < G.degree x := by omega
  obtain ⟨q, hq, he⟩ := stepNode_of_degree_pos G (x := x) p.val hx
  have hqp : q = p := Fin.ext (hq.trans (Nat.mod_eq_of_lt hp))
  simpa only [hqp] using he

/-- Stepping from `x` by `p` and then stepping back from the reached node by the returned port brings the run back to `x`. This holds also when `x` has degree `0`, where both steps stay at `x`. -/
theorem gpStepBack {V : Type*} {D : ℕ} (G : GPGraph V D) (x : V) (p : ℕ) :
    (stepNode G (stepNode G x p).1 (stepNode G x p).2).1 = x := by
  rcases Nat.eq_zero_or_pos (G.degree x) with hz | hp
  · rw [stepNode_of_degree_zero G p hz]
    exact congrArg Prod.fst (stepNode_of_degree_zero G 0 hz)
  · obtain ⟨q, hq, he⟩ := stepNode_of_degree_pos G p hp
    have hq' : q.val < G.degree x := by rw [hq]; exact Nat.mod_lt _ hp
    rw [he]
    change (stepNode G (G.nbr x q) (G.rev x q).val).1 = x
    rw [gpStepValid G (G.rev_valid x q hq')]
    exact G.rev_spec x q hq'

/-- If a relation `R` preserves degrees (`hd`) and is closed under every port step (`hm`: related nodes return the same second component and their successors remain related), then `R x y` implies `x` and `y` have the same view in `G`, i.e. `SameView G x y`. -/
theorem gpViewRelation {V : Type*} {D : ℕ} (G : GPGraph V D) (R : V → V → Prop)
    (hd : ∀ {x y}, R x y → G.degree x = G.degree y)
    (hm : ∀ {x y}, R x y → ∀ p,
      (stepNode G x p).2 = (stepNode G y p).2 ∧ R (stepNode G x p).1 (stepNode G y p).1)
    {x y : V} (hxy : R x y) : SameView G x y := by
  intro ps
  induction ps generalizing x y with
  | nil =>
    change [G.degree x] = [G.degree y]
    rw [hd hxy]
  | cons p ps ih =>
    have he := hd hxy
    by_cases hp : p.val < G.degree x
    · have hq : p.val < G.degree y := by omega
      have hs := hm hxy p.val
      rw [gpStepValid G hp, gpStepValid G hq] at hs
      change (G.rev x p).val = (G.rev y p).val ∧ R (G.nbr x p) (G.nbr y p) at hs
      have ht := ih hs.2
      simp only [viewTrace, if_pos hp, if_pos hq]
      rw [he, hs.1, ht]
    · have hq : ¬ p.val < G.degree y := by omega
      simp only [viewTrace, if_neg hp, if_neg hq, he]

/-- If the solo runs of `σ` from `u` and from `v` record the same history after `k` moves (`hh`), and the positions reached after those `k` moves have the same view in `G` (`hv`), then the starting nodes `u` and `v` themselves have the same view. The proof steps back one move at a time, using the common entry port recorded in the last observation. -/
theorem gpViewOfEndView {V : Type*} {D : ℕ} (G : GPGraph V D)
    (σ : Strategy) (u v : V) (k : ℕ)
    (hh : (soloRun G σ u k).2 = (soloRun G σ v k).2)
    (hv : SameView G (soloPos G σ u k) (soloPos G σ v k)) : SameView G u v := by
  induction k with
  | zero => exact hv
  | succ k ih =>
    have hprev : (soloRun G σ u k).2 = (soloRun G σ v k).2 := by
      rw [← gpHistoryTake G σ u (Nat.le_succ k), ← gpHistoryTake G σ v (Nat.le_succ k), hh]
    have he : gpEntry G σ u (k + 1) = gpEntry G σ v (k + 1) := by
      have e := congrArg (gpLast (0, 0)) hh
      simp only [gpLastObservation, Prod.mk.injEq] at e
      exact e.2
    have back (x : V) :
        (stepNode G (soloPos G σ x (k + 1)) (gpEntry G σ x (k + 1))).1 =
          soloPos G σ x k := by
      rw [soloPos_succ, gpEntry]
      exact gpStepBack G (soloPos G σ x k) (σ (soloRun G σ x k).2)
    have hs := (sameView_stepNode (G := G) hv (gpEntry G σ u (k + 1))).1
    rw [back u, he, back v] at hs
    exact ih hprev hs

/-- If no extension distinguished the histories, the pairs reached by extensions
would form a relation closed under every next port. -/
theorem gpDistinguish {V : Type*} {D : ℕ} (G : GPGraph V D) (σ : Strategy)
    (u v : V) (N : ℕ) (hv : ¬ SameView G u v) :
    ∃ τ k, N ≤ k ∧ gpAgree σ τ N ∧
      (soloRun G τ u k).2 ≠ (soloRun G τ v k).2 := by
  classical
  by_contra h
  have hall (τ : Strategy) (k : ℕ) (hk : N ≤ k) (ha : gpAgree σ τ N) :
      (soloRun G τ u k).2 = (soloRun G τ v k).2 := by
    by_contra he
    exact h ⟨τ, k, hk, ha, he⟩
  let R : V → V → Prop := fun x y =>
    ∃ τ k, N ≤ k ∧ gpAgree σ τ N ∧ soloPos G τ u k = x ∧ soloPos G τ v k = y
  have hdegree : ∀ {x y}, R x y → G.degree x = G.degree y := by
    intro x y hxy
    rcases hxy with ⟨τ, k, hk, ha, rfl, rfl⟩
    have e := congrArg (gpLast (0, 0)) (hall τ k hk ha)
    simp only [gpLastObservation, Prod.mk.injEq] at e
    exact e.1
  have hmove : ∀ {x y}, R x y → ∀ p,
      (stepNode G x p).2 = (stepNode G y p).2 ∧ R (stepNode G x p).1 (stepNode G y p).1 := by
    intro x y hxy p
    rcases hxy with ⟨τ, k, hk, ha, rfl, rfl⟩
    let τ' : Strategy := fun s => if s.length = k + 1 then p else τ s
    have he : gpAgree τ τ' k := by
      intro s hs
      simp [τ', show s.length ≠ k + 1 by omega]
    have ha' : gpAgree σ τ' N := fun s hs => (he s (hs.trans hk)).trans (ha s hs)
    have hn (z : V) :
        soloPos G τ' z (k + 1) = (stepNode G (soloPos G τ z k) p).1 ∧
        gpEntry G τ' z (k + 1) = (stepNode G (soloPos G τ z k) p).2 := by
      have hr := gpSoloAgree G z he (le_refl k)
      have hp : τ' (soloRun G τ' z k).2 = p := by
        change (if (soloRun G τ' z k).2.length = k + 1 then p
          else τ (soloRun G τ' z k).2) = p
        rw [gpHistoryLength G τ' z k, if_pos rfl]
      have hz : soloPos G τ' z k = soloPos G τ z k := congrArg Prod.fst hr
      constructor
      · rw [soloPos_succ, hp, hz]
      · rw [gpEntry, hp, hz]
    have e := congrArg (gpLast (0, 0)) (hall τ' (k + 1) (by omega) ha')
    simp only [gpLastObservation, Prod.mk.injEq] at e
    have hentry : gpEntry G τ' u (k + 1) = gpEntry G τ' v (k + 1) := e.2
    refine ⟨(hn u).2.symm.trans (hentry.trans (hn v).2), ?_⟩
    exact ⟨τ', k + 1, by omega, ha', (hn u).1, (hn v).1⟩
  have ha : gpAgree σ σ N := fun _ _ => rfl
  have hreach : R (soloPos G σ u N) (soloPos G σ v N) :=
    ⟨σ, N, le_refl N, ha, rfl, rfl⟩
  exact hv (gpViewOfEndView G σ u v N (hall σ N (le_refl N) ha)
    (gpViewRelation G R hdegree hmove hreach))

structure GPWalk {V : Type*} {D : ℕ} (G : GPGraph V D) (m : ℕ) where
  pos : ℕ → V
  act : ℕ → ℕ
  next : ∀ k < m, (stepNode G (pos k) (act k)).1 = pos (k + 1)

/-- The length-`n` walk traced by the solo run of `σ` from `u`: `pos k` is `soloPos G σ u k` and `act k` is the port `σ` chooses on the history after `k` moves. The walk condition is `soloPos_succ`. -/
def gpPrefix {V : Type*} {D : ℕ} (G : GPGraph V D)
    (σ : Strategy) (u : V) (n : ℕ) : GPWalk G n :=
  ⟨soloPos G σ u, fun k => σ (soloRun G σ u k).2, fun k _ => (soloPos_succ G σ u k).symm⟩

/-- The walk `a` traversed backwards. Its position at `k` is `a.pos (n - k)`, and for `k < n` its action is the return (second) port of the step of `a` at index `n - (k + 1)`, so stepping forward in the reversed walk retraces `a` using `gpStepBack`. -/
def gpReverse {V : Type*} {D n : ℕ} {G : GPGraph V D}
    (a : GPWalk G n) : GPWalk G n where
  pos k := a.pos (n - k)
  act k := (stepNode G (a.pos (n - (k + 1))) (a.act (n - (k + 1)))).2
  next k hk := by
    let j := n - (k + 1)
    have hj : j < n := by dsimp [j]; omega
    have hj' : j + 1 = n - k := by dsimp [j]; omega
    change (stepNode G (a.pos (n - k)) (stepNode G (a.pos j) (a.act j)).2).1 = a.pos j
    have h := gpStepBack G (a.pos j) (a.act j)
    rw [a.next j hj, hj'] at h
    exact h

/-- The concatenation of walk `a` of length `n` with walk `b` of length `m`, requiring that `a` ends where `b` starts (`h : a.pos n = b.pos 0`). Positions and actions follow `a` for `k < n` and follow `b`, shifted by `n`, for `k ≥ n`; the result has length `n + m`. -/
def gpJoin {V : Type*} {D n m : ℕ} {G : GPGraph V D}
    (a : GPWalk G n) (b : GPWalk G m) (h : a.pos n = b.pos 0) : GPWalk G (n + m) where
  pos k := if k < n then a.pos k else b.pos (k - n)
  act k := if k < n then a.act k else b.act (k - n)
  next k hk := by
    by_cases hkn : k < n
    · simp only [if_pos hkn]
      by_cases hs : k + 1 < n
      · rw [if_pos hs]
        exact a.next k hkn
      · have he : k + 1 = n := by omega
        rw [if_neg hs, show k + 1 - n = 0 by omega, ← h]
        simpa only [he] using a.next k hkn
    · have hs : ¬ k + 1 < n := by omega
      simp only [if_neg hkn, if_neg hs]
      have he : k - n + 1 = k + 1 - n := by omega
      rw [← he]
      exact b.next (k - n) (by omega)

/-- For `k ≤ n`, the position of `gpJoin a b h` at `k` is `a.pos k`; at `k = n` this uses the gluing hypothesis `h : a.pos n = b.pos 0`. -/
theorem gpJoinLeft {V : Type*} {D n m : ℕ} {G : GPGraph V D}
    (a : GPWalk G n) (b : GPWalk G m) (h : a.pos n = b.pos 0)
    {k : ℕ} (hk : k ≤ n) : (gpJoin a b h).pos k = a.pos k := by
  rcases eq_or_lt_of_le hk with rfl | hl
  · simp [gpJoin, h]
  · simp [gpJoin, hl]

/-- For `n ≤ k`, the position of `gpJoin a b h` at `k` is `b.pos (k - n)`, the corresponding position in the second walk. -/
theorem gpJoinRight {V : Type*} {D n m : ℕ} {G : GPGraph V D}
    (a : GPWalk G n) (b : GPWalk G m) (h : a.pos n = b.pos 0)
    {k : ℕ} (hk : n ≤ k) : (gpJoin a b h).pos k = b.pos (k - n) := by
  simp [gpJoin, show ¬ k < n by omega]

/-- The walk `a` followed by its reversal `gpReverse a`, of length `n + n`. The gluing condition for the join holds by definition of `gpReverse`, since the reversed walk starts at `a.pos n`. -/
def gpRoundTrip {V : Type*} {D n : ℕ} {G : GPGraph V D} (a : GPWalk G n) :
    GPWalk G (n + n) :=
  gpJoin a (gpReverse a) (by simp [gpReverse])

/-- The first `n` positions of the round trip of `a` are those of `a` itself: for `k ≤ n`, `(gpRoundTrip a).pos k = a.pos k`. -/
theorem gpRoundTripInitial {V : Type*} {D n : ℕ} {G : GPGraph V D}
    (a : GPWalk G n) {k : ℕ} (hk : k ≤ n) : (gpRoundTrip a).pos k = a.pos k :=
  gpJoinLeft _ _ _ hk

/-- The round trip of `a` ends where it started: its position at `n + n` is `a.pos 0`. -/
theorem gpRoundTripLast {V : Type*} {D n : ℕ} {G : GPGraph V D}
    (a : GPWalk G n) : (gpRoundTrip a).pos (n + n) = a.pos 0 := by
  unfold gpRoundTrip
  rw [gpJoinRight _ _ _ (show n ≤ n + n by omega)]
  change a.pos (n - (n + n - n)) = a.pos 0
  rw [show n - (n + n - n) = 0 by omega]

/-- If the starting nodes `a.pos 0` and `b.pos 0` have the same view (`hs`) and `a` and `b` choose the same actions at every `k < n` (`ha`), then their reversals choose the same actions at every `k < n`. The same view propagates along the common actions, so the return ports used by `gpReverse` agree. -/
theorem gpReverseActs {V : Type*} {D n : ℕ} {G : GPGraph V D}
    (a b : GPWalk G n) (hs : SameView G (a.pos 0) (b.pos 0))
    (ha : ∀ k < n, a.act k = b.act k) :
    ∀ k < n, (gpReverse a).act k = (gpReverse b).act k := by
  have hv (j : ℕ) (hj : j ≤ n) : SameView G (a.pos j) (b.pos j) := by
    induction j with
    | zero => exact hs
    | succ j ih =>
      have hlt : j < n := by omega
      rw [← a.next j hlt, ← b.next j hlt, ← ha j hlt]
      exact (sameView_stepNode (ih hlt.le) (a.act j)).1
  intro k hk
  let j := n - (k + 1)
  have hj : j < n := by dsimp [j]; omega
  change (stepNode G (a.pos j) (a.act j)).2 = (stepNode G (b.pos j) (b.act j)).2
  rw [← ha j hj]
  exact (sameView_stepNode (hv j hj.le) (a.act j)).2

/-- If the starting nodes `a.pos 0` and `b.pos 0` have the same view (`hs`) and `a` and `b` choose the same actions at every `k < n` (`ha`), then their round trips choose the same actions at every `k < n + n`: on the first half by `ha`, and on the second half by `gpReverseActs`. -/
theorem gpRoundTripActs {V : Type*} {D n : ℕ} {G : GPGraph V D}
    (a b : GPWalk G n) (hs : SameView G (a.pos 0) (b.pos 0))
    (ha : ∀ k < n, a.act k = b.act k) :
    ∀ k < n + n, (gpRoundTrip a).act k = (gpRoundTrip b).act k := by
  intro k hk
  by_cases hl : k < n
  · simpa only [gpRoundTrip, gpJoin, if_pos hl] using ha k hl
  · have hr := gpReverseActs a b hs ha (k - n) (by omega)
    simpa only [gpRoundTrip, gpJoin, if_neg hl] using hr

/-- The node reached by following the first `k` ports of `ps` from `u`, where each port `p` moves from a node `x` to `G.nbr x p`. At `k = 0` this is `u`; once `ps` is exhausted, further steps stay at the node reached. -/
def gpWordPos {V : Type*} {D : ℕ} (G : GPGraph V D) : V → List (Fin D) → ℕ → V
  | u, _, 0 => u
  | u, [], _ + 1 => u
  | u, p :: ps, k + 1 => gpWordPos G (G.nbr u p) ps k

/-- The port taken at step `k` of the word `ps`: the value of the `k`-th port of `ps`, or `0` when `k` is past the end of `ps`. -/
def gpWordAct {D : ℕ} (ps : List (Fin D)) (k : ℕ) : ℕ :=
  ((ps[k]?).map Fin.val).getD 0

/-- Stepping from the node reached after `k` ports of `ps` by the `k`-th action `gpWordAct ps k` reaches the node after `k + 1` ports. This uses `h`, which says `ps` is a valid port path from `u` ending at `v` (so every port, in particular the `k`-th, is in range at the node where it is taken), and `hk : k < ps.length`, so the `k`-th port exists. -/
theorem gpWordNext {V : Type*} {D : ℕ} (G : GPGraph V D)
    {u v : V} {ps : List (Fin D)} {tr : List ℕ}
    (h : portPath G u ps = some (v, tr)) {k : ℕ} (hk : k < ps.length) :
    (stepNode G (gpWordPos G u ps k) (gpWordAct ps k)).1 = gpWordPos G u ps (k + 1) := by
  induction ps generalizing u tr k with
  | nil => simp at hk
  | cons p ps ih =>
    obtain ⟨hp, r, hr, _⟩ := portPath_cons_eq_some h
    cases k with
    | zero =>
      have hfirst : gpWordPos G (G.nbr u p) ps 0 = G.nbr u p := by
        cases ps <;> rfl
      change (stepNode G u p.val).1 = gpWordPos G (G.nbr u p) ps 0
      rw [hfirst, gpStepValid G hp]
    | succ k =>
      have hk' : k < ps.length := by simpa using hk
      change (stepNode G (gpWordPos G (G.nbr u p) ps k) (gpWordAct ps k)).1 =
        gpWordPos G (G.nbr u p) ps (k + 1)
      exact ih hr hk'

/-- The walk of length `ps.length` traced by the valid port path `h : portPath G u ps = some (v, tr)`: its position is `gpWordPos G u ps` and its action is `gpWordAct ps`, with the step condition supplied by `gpWordNext`. -/
def gpWord {V : Type*} {D : ℕ} (G : GPGraph V D)
    {u v : V} {ps : List (Fin D)} {tr : List ℕ}
    (h : portPath G u ps = some (v, tr)) : GPWalk G ps.length :=
  ⟨gpWordPos G u ps, gpWordAct ps, fun _ hk => gpWordNext G h hk⟩

/-- The walk `gpWord G h` for a valid port path `h` from `u` starts at `u`: its position at `0` is `u`. -/
theorem gpWordFirst {V : Type*} {D : ℕ} (G : GPGraph V D)
    {u v : V} {ps : List (Fin D)} {tr : List ℕ}
    (h : portPath G u ps = some (v, tr)) : (gpWord G h).pos 0 = u := by
  change gpWordPos G u ps 0 = u
  cases ps <;> rfl

/-- The walk `gpWord G h` for a valid port path `h` from `u` ending at `v` ends at `v`: its position at `ps.length` is `v`. -/
theorem gpWordLast {V : Type*} {D : ℕ} (G : GPGraph V D)
    {u v : V} {ps : List (Fin D)} {tr : List ℕ}
    (h : portPath G u ps = some (v, tr)) : (gpWord G h).pos ps.length = v := by
  change gpWordPos G u ps ps.length = v
  induction ps generalizing u tr with
  | nil =>
    simp only [portPath, Option.some.injEq, Prod.mk.injEq] at h
    exact h.1
  | cons p ps ih =>
    obtain ⟨_, r, hr, _⟩ := portPath_cons_eq_some h
    exact ih hr

/-- The list of nodes met by following `ps` from `u`, `walkNodes G u ps`, has one more entry than `ps`: the start `u` plus one node per port. -/
theorem gpNodesLength {V : Type*} {D : ℕ} (G : GPGraph V D)
    (u : V) (ps : List (Fin D)) : (walkNodes G u ps).length = ps.length + 1 := by
  induction ps generalizing u with
  | nil => rfl
  | cons p ps ih => simp [walkNodes, ih]

/-- For `k ≤ ps.length`, the `k`-th entry of `walkNodes G u ps` is the node reached after `k` ports of `ps`, i.e. `gpWordPos G u ps k`. -/
theorem gpNodesLookup {V : Type*} {D : ℕ} (G : GPGraph V D)
    (u : V) (ps : List (Fin D)) {k : ℕ} (hk : k ≤ ps.length) :
    (walkNodes G u ps)[k]? = some (gpWordPos G u ps k) := by
  induction ps generalizing u k with
  | nil =>
    have h : k = 0 := by simpa using hk
    subst k
    rfl
  | cons p ps ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have hk' : k ≤ ps.length := by simpa using hk
      change (walkNodes G (G.nbr u p) ps)[k]? =
        some (gpWordPos G (G.nbr u p) ps k)
      exact ih (G.nbr u p) hk'

/-- If the nodes met by following `ps` from `v` are the reverse of those met from `u` (`h : walkNodes G v ps = (walkNodes G u ps).reverse`), then the positions are mirror images: for `k ≤ ps.length`, `gpWordPos G u ps k = gpWordPos G v ps (ps.length - k)`. -/
theorem gpWordMirror {V : Type*} {D : ℕ} (G : GPGraph V D)
    {u v : V} {ps : List (Fin D)}
    (h : walkNodes G v ps = (walkNodes G u ps).reverse) :
    ∀ k ≤ ps.length, gpWordPos G u ps k = gpWordPos G v ps (ps.length - k) := by
  intro k hk
  have hl := gpNodesLength G u ps
  have h₁ : k < (walkNodes G u ps).length := by omega
  have h₂ : ps.length - k < (walkNodes G u ps).reverse.length := by
    rw [List.length_reverse]
    omega
  have he : (walkNodes G u ps).reverse[ps.length - k]? = (walkNodes G u ps)[k]? := by
    rw [List.getElem?_eq_getElem h₂, List.getElem?_eq_getElem h₁, List.getElem_reverse]
    congr 2 <;> omega
  have e := congrArg (fun l : List V => l[ps.length - k]?) h
  change (walkNodes G v ps)[ps.length - k]? = (walkNodes G u ps).reverse[ps.length - k]? at e
  rw [he, gpNodesLookup G u ps hk, gpNodesLookup G v ps (Nat.sub_le _ _)] at e
  exact (Option.some.inj e).symm

/-- Retain the first prefix, traverse the connector, and reverse the other prefix. -/
def gpWrap {V : Type*} {D n m : ℕ} {G : GPGraph V D}
    (a b : GPWalk G n) (c : GPWalk G m)
    (ha : a.pos n = c.pos 0) (hb : c.pos m = b.pos n) : GPWalk G (n + (m + n)) :=
  gpJoin a (gpJoin c (gpReverse b) (by simpa only [gpReverse, Nat.sub_zero] using hb)) (by
    rw [gpJoinLeft _ _ _ (Nat.zero_le m)]
    exact ha)

/-- In `gpWrap a b c ha hb` (the join of `a`, the connector `c`, and `gpReverse b`, glued by `ha : a.pos n = c.pos 0` and `hb : c.pos m = b.pos n`), the first segment is `a` itself: for `k ≤ n`, the wrapped position at `k` is `a.pos k`. -/
theorem gpWrapLeft {V : Type*} {D n m : ℕ} {G : GPGraph V D}
    (a b : GPWalk G n) (c : GPWalk G m) (ha : a.pos n = c.pos 0) (hb : c.pos m = b.pos n)
    {k : ℕ} (hk : k ≤ n) : (gpWrap a b c ha hb).pos k = a.pos k :=
  gpJoinLeft _ _ _ hk

/-- In `gpWrap a b c ha hb`, the middle segment is the connector `c`: for `n ≤ k ≤ n + m`, the wrapped position at `k` is `c.pos (k - n)`, with `ha` and `hb` gluing the wrap together. -/
theorem gpWrapMiddle {V : Type*} {D n m : ℕ} {G : GPGraph V D}
    (a b : GPWalk G n) (c : GPWalk G m) (ha : a.pos n = c.pos 0) (hb : c.pos m = b.pos n)
    {k : ℕ} (hk : n ≤ k) (hl : k ≤ n + m) :
    (gpWrap a b c ha hb).pos k = c.pos (k - n) := by
  rw [gpWrap, gpJoinRight _ _ _ hk, gpJoinLeft _ _ _ (show k - n ≤ m by omega)]

/-- In `gpWrap a b c ha hb`, the last segment is `b` traversed backwards via `gpReverse b`: for `n + m ≤ k`, the wrapped position at `k` is `b.pos (n - (k - n - m))`, the corresponding position in `b` read in reverse. The hypotheses `ha` and `hb` glue the wrap together. -/
theorem gpWrapRight {V : Type*} {D n m : ℕ} {G : GPGraph V D}
    (a b : GPWalk G n) (c : GPWalk G m) (ha : a.pos n = c.pos 0) (hb : c.pos m = b.pos n)
    {k : ℕ} (hk : n + m ≤ k) :
    (gpWrap a b c ha hb).pos k = b.pos (n - (k - n - m)) := by
  rw [gpWrap, gpJoinRight _ _ _ (show n ≤ k by omega),
    gpJoinRight _ _ _ (show m ≤ k - n by omega)] <;> rfl

/-- The two wraps `gpWrap a b c ha hb` and `gpWrap b a d hc hd` are mirror images when their connectors are: given the gluing hypotheses `ha`, `hb`, `hc`, `hd` and `h : ∀ k ≤ m, c.pos k = d.pos (m - k)`, every position `k` of the first wrap of total length `n + (m + n)` equals the position at the mirrored index `n + (m + n) - k` of the second wrap. -/
theorem gpWrapMirror {V : Type*} {D n m : ℕ} {G : GPGraph V D}
    {a b : GPWalk G n} {c d : GPWalk G m}
    {ha : a.pos n = c.pos 0} {hb : c.pos m = b.pos n}
    {hc : b.pos n = d.pos 0} {hd : d.pos m = a.pos n}
    (h : ∀ k ≤ m, c.pos k = d.pos (m - k)) :
    ∀ k ≤ n + (m + n),
      (gpWrap a b c ha hb).pos k = (gpWrap b a d hc hd).pos (n + (m + n) - k) := by
  intro k hk
  let j := n + (m + n) - k
  change (gpWrap a b c ha hb).pos k = (gpWrap b a d hc hd).pos j
  by_cases hl : k ≤ n
  · have hj : n + m ≤ j := by dsimp [j]; omega
    rw [gpWrapLeft a b c ha hb hl, gpWrapRight b a d hc hd hj]
    rw [show n - (j - n - m) = k by dsimp [j]; omega]
  · by_cases hr : n + m ≤ k
    · have hj : j ≤ n := by dsimp [j]; omega
      rw [gpWrapRight a b c ha hb hr, gpWrapLeft b a d hc hd hj]
      rw [show n - (k - n - m) = j by dsimp [j]; omega]
    · have hj₁ : n ≤ j := by dsimp [j]; omega
      have hj₂ : j ≤ n + m := by dsimp [j]; omega
      rw [gpWrapMiddle a b c ha hb (show n ≤ k by omega) (show k ≤ n + m by omega),
        gpWrapMiddle b a d hc hd hj₁ hj₂]
      have e := h (k - n) (by omega)
      rwa [show m - (k - n) = j - n by dsimp [j]; omega] at e

theorem gpWrapActs {V : Type*} {D n m : ℕ} {G : GPGraph V D}
    {a b : GPWalk G n} {c d : GPWalk G m}
    {ha : a.pos n = c.pos 0} {hb : c.pos m = b.pos n}
    {hc : b.pos n = d.pos 0} {hd : d.pos m = a.pos n}
    (h₁ : ∀ k < n, a.act k = b.act k) (h₂ : ∀ k < m, c.act k = d.act k)
    (h₃ : ∀ k < n, (gpReverse b).act k = (gpReverse a).act k) :
    ∀ k < n + (m + n), (gpWrap a b c ha hb).act k = (gpWrap b a d hc hd).act k := by
  intro k hk
  by_cases hl : k < n
  · simpa only [gpWrap, gpJoin, if_pos hl] using h₁ k hl
  · by_cases hr : k - n < m
    · simpa only [gpWrap, gpJoin, if_neg hl, if_pos hr] using h₂ (k - n) hr
    · simpa only [gpWrap, gpJoin, if_neg hl, if_neg hr] using h₃ (k - n - m) (by omega)

def gpTunnel {V : Type*} {D : ℕ} (G : GPGraph V D)
    (σ : Strategy) (u v : V) (m : ℕ) : Prop :=
  ∀ k ≤ m, soloPos G σ u k = soloPos G σ v (m - k)

theorem gpFollowWalk {V : Type*} {D N m : ℕ} {G : GPGraph V D}
    (σ : Strategy) (u : V) (a : GPWalk G m)
    (hp : ∀ k ≤ N, soloPos G σ u k = a.pos k)
    (ha : ∀ k, N ≤ k → k < m → σ (soloRun G σ u k).2 = a.act k) :
    ∀ k ≤ m, soloPos G σ u k = a.pos k := by
  intro k hk
  induction k with
  | zero => exact hp 0 (Nat.zero_le _)
  | succ k ih =>
    by_cases h : k + 1 ≤ N
    · exact hp (k + 1) h
    · have hpos := ih (by omega)
      rw [soloPos_succ, ha k (by omega) (by omega), hpos]
      exact a.next k (by omega)

/-- The histories either distinguish the starts or prescribe a common continuation. -/
theorem gpInstall {V : Type*} {D N m : ℕ} {G : GPGraph V D}
    (σ : Strategy) (u v : V) (a b : GPWalk G m)
    (hu : ∀ k ≤ N, a.pos k = soloPos G σ u k)
    (hv : ∀ k ≤ N, b.pos k = soloPos G σ v k)
    (hact : (soloRun G σ u N).2 ≠ (soloRun G σ v N).2 ∨
      ∀ k < m, a.act k = b.act k)
    (hmirror : ∀ k ≤ m, a.pos k = b.pos (m - k)) :
    ∃ τ, gpAgree σ τ N ∧ gpTunnel G τ u v m := by
  classical
  let τ : Strategy := fun s =>
    if s.length ≤ N then σ s
    else if s.take (N + 1) = (soloRun G σ u N).2 then a.act (s.length - 1)
    else b.act (s.length - 1)
  have he : gpAgree σ τ N := by
    intro s hs
    simp [τ, hs]
  have hp (z : V) (k : ℕ) (hk : k ≤ N) :
      soloPos G τ z k = soloPos G σ z k := congrArg Prod.fst (gpSoloAgree G z he hk)
  have ht (z : V) (k : ℕ) (hk : N ≤ k) :
      (soloRun G τ z k).2.take (N + 1) = (soloRun G σ z N).2 :=
    (gpHistoryTake G τ z hk).trans (congrArg Prod.snd (gpSoloAgree G z he (le_refl N)))
  have hτ (z : V) (k : ℕ) (hk : N ≤ k) :
      τ (soloRun G τ z k).2 =
        if (soloRun G σ z N).2 = (soloRun G σ u N).2 then a.act k else b.act k := by
    have hlen := gpHistoryLength G τ z k
    have hlarge : ¬ k + 1 ≤ N := by omega
    have hindex : k + 1 - 1 = k := by omega
    change (if (soloRun G τ z k).2.length ≤ N then σ (soloRun G τ z k).2
      else if (soloRun G τ z k).2.take (N + 1) = (soloRun G σ u N).2 then
        a.act ((soloRun G τ z k).2.length - 1)
      else b.act ((soloRun G τ z k).2.length - 1)) = _
    simp only [hlen, if_neg hlarge, ht z k hk, hindex]
  have hA : ∀ k ≤ m, soloPos G τ u k = a.pos k := by
    apply gpFollowWalk (N := N) τ u a
    · exact fun k hk => (hp u k hk).trans (hu k hk).symm
    · intro k hk _
      rw [hτ u k hk, if_pos rfl]
  have hB : ∀ k ≤ m, soloPos G τ v k = b.pos k := by
    apply gpFollowWalk (N := N) τ v b
    · exact fun k hk => (hp v k hk).trans (hv k hk).symm
    · intro k hk hm
      rw [hτ v k hk]
      by_cases hh : (soloRun G σ v N).2 = (soloRun G σ u N).2
      · rw [if_pos hh]
        rcases hact with hn | ha
        · exact (hn hh.symm).elim
        · exact ha k hm
      · rw [if_neg hh]
  exact ⟨τ, he, fun k hk => (hA k hk).trans ((hmirror k hk).trans (hB _ (Nat.sub_le m k)).symm)⟩

/-- Extend a finite strategy to create a tunnel for a specified feasible pair. -/
theorem gpExtend {V : Type*} {D : ℕ} (G : GPGraph V D) (σ : Strategy)
    (u v : V) (N : ℕ) (hc : PortConnected G) (hf : AsyncAnonFeasible G u v) :
    ∃ τ m, gpAgree σ τ N ∧ gpTunnel G τ u v m := by
  classical
  by_cases hs : SameView G u v
  · have hpal : PalindromePath G u v := Or.resolve_left hf (fun hn => hn hs)
    obtain ⟨ps, tr, hp, ht⟩ := hpal
    obtain ⟨hq, hnodes⟩ := palindrome_reverse hp ht
    let a₀ := gpPrefix G σ u N
    let b₀ := gpPrefix G σ v N
    let a := gpRoundTrip a₀
    let b := gpRoundTrip b₀
    let c := gpWord G hp
    let d := gpWord G hq
    have ha : a.pos (N + N) = c.pos 0 :=
      (gpRoundTripLast a₀).trans (gpWordFirst G hp).symm
    have hb : c.pos ps.length = b.pos (N + N) :=
      (gpWordLast G hp).trans (gpRoundTripLast b₀).symm
    have hc' : b.pos (N + N) = d.pos 0 :=
      (gpRoundTripLast b₀).trans (gpWordFirst G hq).symm
    have hd : d.pos ps.length = a.pos (N + N) :=
      (gpWordLast G hq).trans (gpRoundTripLast a₀).symm
    have h₀ : ∀ k < N, a₀.act k = b₀.act k := by
      intro k _
      change σ (soloRun G σ u k).2 = σ (soloRun G σ v k).2
      rw [soloRun_snd_eq_of_sameView σ hs k]
    have hab : ∀ k < N + N, a.act k = b.act k := gpRoundTripActs a₀ b₀ hs h₀
    have hstartA : a.pos 0 = u := gpRoundTripInitial a₀ (Nat.zero_le N)
    have hstartB : b.pos 0 = v := gpRoundTripInitial b₀ (Nat.zero_le N)
    have hview : SameView G (a.pos 0) (b.pos 0) := by
      rw [hstartA, hstartB]
      exact hs
    have hmidActs : ∀ k < ps.length, c.act k = d.act k := fun _ _ => rfl
    have hacts : ∀ k < (N + N) + (ps.length + (N + N)),
        (gpWrap a b c ha hb).act k = (gpWrap b a d hc' hd).act k :=
      gpWrapActs (ha := ha) (hb := hb) (hc := hc') (hd := hd)
        hab hmidActs (fun k hk => (gpReverseActs a b hview hab k hk).symm)
    have hu (k : ℕ) (hk : k ≤ N) :
        (gpWrap a b c ha hb).pos k = soloPos G σ u k :=
      (gpWrapLeft a b c ha hb (hk.trans (by omega))).trans (gpRoundTripInitial a₀ hk)
    have hv (k : ℕ) (hk : k ≤ N) :
        (gpWrap b a d hc' hd).pos k = soloPos G σ v k :=
      (gpWrapLeft b a d hc' hd (hk.trans (by omega))).trans (gpRoundTripInitial b₀ hk)
    have hmid : ∀ k ≤ ps.length, c.pos k = d.pos (ps.length - k) :=
      gpWordMirror G hnodes
    obtain ⟨τ, he, hm⟩ := gpInstall σ u v (gpWrap a b c ha hb) (gpWrap b a d hc' hd)
      hu hv (Or.inr hacts) (gpWrapMirror (ha := ha) (hb := hb) (hc := hc') (hd := hd) hmid)
    exact ⟨τ, _, he, hm⟩
  · obtain ⟨τ, K, hK, he, hh⟩ := gpDistinguish G σ u v N hs
    let a := gpPrefix G τ u K
    let b := gpPrefix G τ v K
    obtain ⟨ps, tr, hp⟩ := hc (a.pos K) (b.pos K)
    let c := gpWord G hp
    let d := gpReverse c
    have ha : a.pos K = c.pos 0 := (gpWordFirst G hp).symm
    have hb : c.pos ps.length = b.pos K := gpWordLast G hp
    have hc' : b.pos K = d.pos 0 := by
      change b.pos K = c.pos (ps.length - 0)
      simpa only [Nat.sub_zero] using hb.symm
    have hd : d.pos ps.length = a.pos K := by
      change c.pos (ps.length - ps.length) = a.pos K
      simpa only [Nat.sub_self] using ha.symm
    have hm : ∀ k ≤ ps.length, c.pos k = d.pos (ps.length - k) := by
      intro k hk
      change c.pos k = c.pos (ps.length - (ps.length - k))
      rw [show ps.length - (ps.length - k) = k by omega]
    obtain ⟨ρ, hρ, hmeet⟩ := gpInstall (N := K) τ u v
      (gpWrap a b c ha hb) (gpWrap b a d hc' hd)
      (fun k hk => gpWrapLeft a b c ha hb hk) (fun k hk => gpWrapLeft b a d hc' hd hk)
      (Or.inl hh) (gpWrapMirror (ha := ha) (hb := hb) (hc := hc') (hd := hd) hm)
    exact ⟨ρ, _, fun s hs' => (hρ s (hs'.trans hK)).trans (he s hs'), hmeet⟩

structure GPInstance where
  n : ℕ
  D : ℕ
  graph : GPGraph (Fin n) D
  u : Fin n
  v : Fin n
  connected : PortConnected graph
  feasible : AsyncAnonFeasible graph u v

def gpData (I : GPInstance) : ℕ × ℕ × ℕ × ℕ × List (ℕ × List (ℕ × ℕ)) :=
  (I.n, I.D, I.u.val, I.v.val,
    List.ofFn (fun x : Fin I.n => (I.graph.degree x,
      List.ofFn (fun p : Fin I.D => ((I.graph.nbr x p).val, (I.graph.rev x p).val)))))

def gpCode (I : GPInstance) : ℕ := Encodable.encode (gpData I)

theorem gpOfFnAt {α : Type*} {n : ℕ} {f g : Fin n → α}
    (h : List.ofFn f = List.ofFn g) (i : Fin n) : f i = g i := by
  have e := congrArg (fun l : List α => l[i.val]?) h
  change (List.ofFn f)[i.val]? = (List.ofFn g)[i.val]? at e
  have hf : i.val < (List.ofFn f).length := by simpa using i.isLt
  have hg : i.val < (List.ofFn g).length := by simpa using i.isLt
  simpa only [List.getElem?_eq_getElem hf, List.getElem?_eq_getElem hg,
    List.getElem_ofFn, Option.some.injEq] using e

theorem gpCodeTunnel {I J : GPInstance} (h : gpCode I = gpCode J) (σ : Strategy) (m : ℕ) :
    gpTunnel I.graph σ I.u I.v m ↔ gpTunnel J.graph σ J.u J.v m := by
  have hcode : Encodable.encode (gpData I) = Encodable.encode (gpData J) := h
  have e : gpData I = gpData J := Encodable.encode_injective hcode
  rcases I with ⟨n, D, G, u, v, hG, fG⟩
  rcases J with ⟨n', D', G', u', v', hG', fG'⟩
  change (n, D, u.val, v.val, List.ofFn (fun x : Fin n =>
    (G.degree x, List.ofFn (fun p : Fin D => ((G.nbr x p).val, (G.rev x p).val))))) =
    (n', D', u'.val, v'.val, List.ofFn (fun x : Fin n' =>
    (G'.degree x, List.ofFn (fun p : Fin D' => ((G'.nbr x p).val, (G'.rev x p).val))))) at e
  simp only [Prod.mk.injEq] at e
  obtain ⟨hn, hD, hu, hv, htable⟩ := e
  subst n'
  subst D'
  have heu : u = u' := Fin.ext hu
  have hev : v = v' := Fin.ext hv
  subst u'
  subst v'
  have hdegree (x : Fin n) : G.degree x = G'.degree x :=
    congrArg Prod.fst (gpOfFnAt htable x)
  have hports (x : Fin n) (p : Fin D) :
      ((G.nbr x p).val, (G.rev x p).val) = ((G'.nbr x p).val, (G'.rev x p).val) :=
    gpOfFnAt (congrArg Prod.snd (gpOfFnAt htable x)) p
  have hstep (x : Fin n) (p : ℕ) : stepNode G x p = stepNode G' x p := by
    have hd := hdegree x
    rcases Nat.eq_zero_or_pos (G.degree x) with hz | hp
    · have hz' : G'.degree x = 0 := hd.symm.trans hz
      rw [stepNode_of_degree_zero G p hz, stepNode_of_degree_zero G' p hz']
    · have hp' : 0 < G'.degree x := by omega
      obtain ⟨q, hq, eq⟩ := stepNode_of_degree_pos G p hp
      obtain ⟨q', hq', eq'⟩ := stepNode_of_degree_pos G' p hp'
      have he : q = q' := Fin.ext (by rw [hq, hq', hd])
      subst q'
      rw [eq, eq']
      have hnbr := congrArg (fun ports : ℕ × ℕ => ports.1) (hports x q)
      have hrev := congrArg (fun ports : ℕ × ℕ => ports.2) (hports x q)
      exact Prod.ext (Fin.ext hnbr) hrev
  have hrun (z : Fin n) (k : ℕ) : soloRun G σ z k = soloRun G' σ z k := by
    induction k with
    | zero => simp [soloRun, hdegree]
    | succ k ih => simp only [soloRun, ih, hstep, hdegree]
  have hpos (z : Fin n) (k : ℕ) : soloPos G σ z k = soloPos G' σ z k :=
    congrArg Prod.fst (hrun z k)
  change gpTunnel G σ u v m ↔ gpTunnel G' σ u v m
  simp only [gpTunnel, hpos]

structure GPStage where
  strategy : Strategy
  depth : ℕ

theorem gpExtendStage (i : ℕ) (s : GPStage) :
    ∃ t : GPStage, s.depth < t.depth ∧ gpAgree s.strategy t.strategy s.depth ∧
      ∀ I : GPInstance, gpCode I = i → ∃ m ≤ t.depth, gpTunnel I.graph t.strategy I.u I.v m := by
  classical
  by_cases h : ∃ I : GPInstance, gpCode I = i
  · obtain ⟨I, hi⟩ := h
    obtain ⟨τ, m, he, hm⟩ :=
      gpExtend I.graph s.strategy I.u I.v s.depth I.connected I.feasible
    refine ⟨⟨τ, max (s.depth + 1) m⟩, lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _),
      he, ?_⟩
    intro J hj
    exact ⟨m, le_max_right _ _, (gpCodeTunnel (hi.trans hj.symm) τ m).mp hm⟩
  · exact ⟨⟨s.strategy, s.depth + 1⟩, Nat.lt_succ_self _, fun _ _ => rfl,
      fun I hi => (h ⟨I, hi⟩).elim⟩

noncomputable def gpStages : ℕ → GPStage
  | 0 => ⟨fun _ => 0, 0⟩
  | i + 1 => Classical.choose (gpExtendStage i (gpStages i))

theorem gpStageStep (i : ℕ) :
    (gpStages i).depth < (gpStages (i + 1)).depth ∧
    gpAgree (gpStages i).strategy (gpStages (i + 1)).strategy (gpStages i).depth ∧
    ∀ I : GPInstance, gpCode I = i →
      ∃ m ≤ (gpStages (i + 1)).depth, gpTunnel I.graph (gpStages (i + 1)).strategy I.u I.v m :=
  Classical.choose_spec (gpExtendStage i (gpStages i))

theorem gpStageMono : Monotone (fun i => (gpStages i).depth) :=
  monotone_nat_of_le_succ fun i => (gpStageStep i).1.le

theorem gpStageDepth (i : ℕ) : i ≤ (gpStages i).depth := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (gpStageStep i).1)

theorem gpStageAgreement (i j : ℕ) (hij : i ≤ j) (s : List (ℕ × ℕ))
    (hs : s.length ≤ (gpStages i).depth) :
    (gpStages j).strategy s = (gpStages i).strategy s := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    rfl
  | succ j ih =>
    rcases eq_or_lt_of_le hij with he | hl
    · subst i
      rfl
    · have hij' : i ≤ j := by omega
      have hj : s.length ≤ (gpStages j).depth := hs.trans (gpStageMono hij')
      exact ((gpStageStep j).2.1 s hj).trans (ih hij')

noncomputable def gpLimit : Strategy := fun h => (gpStages h.length).strategy h

theorem gpLimitAgreement (i : ℕ) : gpAgree (gpStages i).strategy gpLimit (gpStages i).depth := by
  intro s hs
  change (gpStages s.length).strategy s = (gpStages i).strategy s
  rcases le_total i s.length with hij | hji
  · exact gpStageAgreement i s.length hij s hs
  · exact (gpStageAgreement s.length i hji s (gpStageDepth s.length)).symm

/-- Classical route-strategy existence for the sufficiency criterion of Guilbault–Pelc (2011).
From every pair of feasible starts on a finite connected port graph, the runs meet
under every fair scheduler. -/
theorem exists_universal : ∃ σ : Strategy, Universal σ := by
  refine ⟨gpLimit, ?_⟩
  intro n D G u v hc _ hf f g hF hG
  let I : GPInstance := ⟨n, D, G, u, v, hc, hf⟩
  let i := gpCode I
  obtain ⟨m, hm, ht⟩ := (gpStageStep i).2.2 I rfl
  have hTunnel : gpTunnel G gpLimit u v m := by
    intro k hk
    have he := gpLimitAgreement (i + 1)
    have hu : soloPos G gpLimit u k = soloPos G (gpStages (i + 1)).strategy u k :=
      congrArg Prod.fst (gpSoloAgree G u he (hk.trans hm))
    have hv : soloPos G gpLimit v (m - k) = soloPos G (gpStages (i + 1)).strategy v (m - k) :=
      congrArg Prod.fst (gpSoloAgree G v he ((Nat.sub_le m k).trans hm))
    exact hu.trans ((ht k hk).trans hv.symm)
  obtain ⟨t, ht'⟩ := hF.2.2 m
  have hseg : ∀ k ≤ m, soloPos G gpLimit u (0 + k) = soloPos G gpLimit v (0 + (m - k)) := by
    intro k hk
    simpa only [Nat.zero_add] using hTunnel k hk
  have hfirst : f 0 - 0 + (g 0 - 0) ≤ m := by simp [hF.1, hG.1]
  have hlast : m ≤ f t - 0 + (g t - 0) := by omega
  exact meet_of_reverse (α := soloPos G gpLimit u) (β := soloPos G gpLimit v)
    (f := f) (g := g) hF.2.1 hG.2.1 (i₀ := 0) (j₀ := 0) (m := m) (t₁ := 0) (t₂ := t)
    hseg (Nat.zero_le (f 0)) (Nat.zero_le (g 0)) hfirst hlast

end MobilityMatters.Survey.Rendezvous.AsyncAnonymousRoutes
