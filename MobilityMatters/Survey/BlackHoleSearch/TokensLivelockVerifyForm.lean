module

public import MobilityMatters.Survey.BlackHoleSearch.TokensLivelockVerifyShape

@[expose] public section

/-!
# Dobrev et al. (2013), Alg. 4 (p. 36): the exact Verify segments of the control stack

Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013) 28–45 [Dobrev2013Tokens], Alg. 3
l. 16–17 (p. 34, Verify called from the candidate test) and Alg. 4 (p. 36). On every reachable
configuration a stack carrying the Verify continuation `Fr.exAfter` is `V ++ exAfter :: mainLoop :: R`
with `V` one of the fifteen segments `VForm` that the frames of Verify produce, and no second
`exAfter` in `R`. Used by `TokensLivelockVerifyRank.dobrev_verify_rank` (Lemma 11, p. 41).

| Source | Lean name | Status |
|---|---|---|
| Alg. 3–4 (pp. 34, 36), Verify segments of the stack | `VForm`, `VShape` | DEFINED |
| Alg. 3–4 (pp. 34, 36), stack shape on reachable configurations | `dobrev_verify_form` | PROVED |

Proof: the stack invariant `FInv` = `MLB` (Alg. 1 l. 2 and Alg. 3: `mainLoop` lies directly below
every `scan _ _ false`, `exStart`, `exCand`, `exBeta`, `bGo`, `bChk`, `exAfter` frame, and
`exCand :: mainLoop` below `bBack`) together with `VShape` whenever `exAfter` is on the stack. It holds
for `[ini0]` and is preserved by every frame (`step1_fInv`), hence by `exec`, `arrive`, `r4auto`,
`coreRule`, the guard and every event (`reachable_fInv`), as in `TokensLivelockVerifyShape`.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensLivelockVerifyForm
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

/-- **The Verify segments** (Dobrev2013Tokens, Alg. 4, p. 36): the fifteen exact lists of frames
that can stand above the Verify continuation `exAfter` (Alg. 3 l. 18, p. 34). `bGo` pushes
`[vStart, exAfter]` at the end of β (Alg. 3 l. 16–17), and each Verify frame of `step1` then
replaces its own frame by one of these lists:
* `[]`: `exAfter` on top (Verify returned: `vBack 0` takes the centre token with `pos` or `neg`
  at `Kb N Δ`, l. 20–27);
* `[vStart]` (l. 1–2), then `[home, vH]` / `[vH]` (walk to H, wait for an empty centre, l. 3–10);
* `[vSr]`, `[vSrWait]` (at the primary storeroom: put the token, or wait and retry, l. 3–10);
* `[route ps, vLoop]`, `[vLoop]` (the walk `vSr` pushes after its put, then the loop head,
  l. 11–12);
* `[home, route ps, vOther, home, vH13]`, `[route ps, vOther, home, vH13]`,
  `[vOther, home, vH13]` (both storerooms known: go through port 1 of H and wait for an empty
  centre, l. 11–12), and `[home, vH13]`, `[vH13]` (l. 13: wait at H until no token is on the
  centre or on a known safe port);
* `[vFwd j]`, `[vBack j]` (the traversal of β and back, l. 14–27; each pushes only its successor,
  `vFwd n` pushes `vBack n`, `vBack 0` pushes `vLoop`).
Every `route` argument `ps` is allowed, since `home`/`route` pop one port per move. -/
def VForm : List Fr → Prop
  | [] | [.vStart] | [.home, .vH] | [.vH] | [.vSr] | [.vSrWait] | [.route _, .vLoop] | [.vLoop]
  | [.home, .route _, .vOther, .home, .vH13] | [.route _, .vOther, .home, .vH13]
  | [.vOther, .home, .vH13] | [.home, .vH13] | [.vH13] | [.vFwd _] | [.vBack _] => True
  | _ => False

/-- **Stack shape with a Verify continuation**: the stack is a Verify segment `V` (`VForm`) above
`exAfter`, which stands directly on `mainLoop` (Alg. 1 l. 2, p. 32: Explore is called from the
main loop), and the rest `R` below `mainLoop` holds no second `exAfter` (Verify is not
re-entered). This is the conclusion of `dobrev_verify_form`. -/
def VShape (s : List Fr) : Prop :=
  ∃ V R, s = V ++ Fr.exAfter :: Fr.mainLoop :: R ∧ VForm V ∧ Fr.exAfter ∉ R

/-- What must lie directly below a frame (Alg. 1 l. 2, Alg. 3): `mainLoop` below `exStart`,
`exCand`, `exBeta`, `bGo`, `bChk`, `exAfter` and below a non-progress `scan _ _ false` (frames of the
main loop's scan and of Explore, Alg. 1 and 3, pp. 32–34), and `exCand :: mainLoop` below `bBack` (the failed
candidate test returns to the next candidate, Alg. 3 l. 14–15). Other frames: no condition. -/
def okF : Fr → List Fr → Prop
  | .scan _ _ prog, s => prog = false → s.head? = some Fr.mainLoop
  | .exStart _ _, s | .exCand, s | .exBeta, s | .bGo _ _, s | .bChk _, s | .exAfter, s =>
    s.head? = some Fr.mainLoop
  | .bBack, s => s.head? = some Fr.exCand ∧ s.tail.head? = some Fr.mainLoop
  | _, _ => True

/-- Every frame of the stack has what it needs directly below it (`okF` at every position).
This is what puts `mainLoop` directly under `exAfter` in `VShape`. -/
def MLB : List Fr → Prop
  | [] => True
  | f :: s => okF f s ∧ MLB s

/-- The stack invariant: `MLB`, and `VShape` whenever an `exAfter` frame is on the stack. It holds
for the initial stack `[ini0]` and is preserved by every frame (`step1_fInv`). -/
def FInv (s : List Fr) : Prop := MLB s ∧ (Fr.exAfter ∈ s → VShape s)

/-- Case split on a Verify segment: `VForm V` means `V` is one of the fifteen lists of `VForm`
(with arbitrary `route` arguments `ps` and β indices `j`). Used to enumerate the top of a stack
carrying `exAfter` in `step1_fInv` and in `TokensLivelockVerifyStepRank`. -/
theorem vForm_cases {V : List Fr} (h : VForm V) :
    V = [] ∨ V = [.vStart] ∨ V = [.home, .vH] ∨ V = [.vH] ∨ V = [.vSr] ∨ V = [.vSrWait] ∨
    (∃ ps, V = [.route ps, .vLoop]) ∨ V = [.vLoop] ∨
    (∃ ps, V = [.home, .route ps, .vOther, .home, .vH13]) ∨
    (∃ ps, V = [.route ps, .vOther, .home, .vH13]) ∨ V = [.vOther, .home, .vH13] ∨
    V = [.home, .vH13] ∨ V = [.vH13] ∨ (∃ j, V = [.vFwd j]) ∨ ∃ j, V = [.vBack j] := by
  unfold VForm at h
  split at h <;> first | exact h.elim | simp

/-- Constructor for `VShape`: a Verify segment `V` above `exAfter :: mainLoop :: R`, with no
`exAfter` in `R`, is a stack of the shape. The segment is the explicit list pushed by the frame
(`vmk [.home, .vH] trivial hR` and so on; `VForm` reduces to `True` by `trivial`). -/
theorem vmk (V : List Fr) {R : List Fr} (hV : VForm V) (hR : Fr.exAfter ∉ R) :
    VShape (V ++ Fr.exAfter :: Fr.mainLoop :: R) := ⟨V, R, rfl, hV, hR⟩

/-- A list whose head is `a` is `a :: R` for some `R`. Used in `step1_fInv` to expose the
`mainLoop` that `okF` puts below `bGo` before `bGo` pushes `[vStart, exAfter]`. -/
theorem eq_cons_of_head {s : List Fr} {a : Fr} (h : s.head? = some a) : ∃ R, s = a :: R := by
  cases s with
  | nil => simp at h
  | cons b R => simp only [List.head?_cons, Option.some.injEq] at h; exact ⟨R, by rw [h]⟩

open TokensLivelockVerifyShape in
/-- **One frame preserves the invariant.** If the stack `fr :: m.stk` satisfies `FInv`, so does
the stack of the result of `step1 N Δ v m fr`. With `exAfter` on the stack the top is one of the
`VForm` segments and each Verify, home or route frame pushes a successor segment, `exAfter`
pops itself or replaces itself by `exCand` (leaving no `exAfter`, as `R` has none), and `vBack 0`'s R4 trigger replaces the stack
by `[r4go _, r4fin]`. Without `exAfter`, the only push of `exAfter` is `bGo`'s `[vStart, exAfter]`
at the end of β, which lands directly on the `mainLoop` that `okF` requires below `bGo`. -/
theorem step1_fInv (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) (h : FInv (fr :: m.stk)) :
    FInv (resMem (step1 N Δ v m fr)).stk := by
  obtain ⟨hM, hV⟩ := h
  by_cases hx : Fr.exAfter ∈ fr :: m.stk
  · obtain ⟨V, R, hs, hVf, hR⟩ := hV hx
    rw [hs] at hM
    rcases vForm_cases hVf with rfl | rfl | rfl | rfl | rfl | rfl | ⟨ps, rfl⟩ | rfl | ⟨ps, rfl⟩ |
      ⟨ps, rfl⟩ | rfl | rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at hs <;>
    obtain ⟨rfl, hst⟩ := hs <;>
    simp only [MLB, okF, List.cons_append, List.nil_append, List.head?_cons, true_and] at hM <;>
    simp only [step1] <;> (repeat' split) <;>
    simp only [resMem, push, addQuasi, hst, List.cons_append, List.nil_append] <;>
    refine ⟨?_, fun hx' => ?_⟩ <;>
    first
      | simp [MLB, okF, hM]
      | (simp [hR] at hx'; done)
      | exact vmk [] trivial hR
      | exact vmk [.vStart] trivial hR
      | exact vmk [.home, .vH] trivial hR
      | exact vmk [.vH] trivial hR
      | exact vmk [.vSr] trivial hR
      | exact vmk [.vSrWait] trivial hR
      | exact vmk [.route _, .vLoop] trivial hR
      | exact vmk [.vLoop] trivial hR
      | exact vmk [.home, .route _, .vOther, .home, .vH13] trivial hR
      | exact vmk [.route _, .vOther, .home, .vH13] trivial hR
      | exact vmk [.vOther, .home, .vH13] trivial hR
      | exact vmk [.home, .vH13] trivial hR
      | exact vmk [.vH13] trivial hR
      | exact vmk [.vFwd _] trivial hR
      | exact vmk [.vBack _] trivial hR
  · have hx' : Fr.exAfter ∉ m.stk := fun h => hx (List.mem_cons_of_mem _ h)
    have hfe : fr ≠ Fr.exAfter := fun h => hx (h ▸ List.mem_cons_self)
    obtain ⟨hok, hM⟩ := hM
    cases fr <;> (try exact absurd rfl hfe) <;> simp only [okF] at hok <;>
      simp only [step1] <;> (repeat' split) <;>
      simp only [resMem, push, addNode] <;>
      first
        | (simp [FInv, MLB, okF, hx', hM, hok]; done)
        | (simp_all [FInv, MLB, okF]; done)
        | (obtain ⟨R, hR⟩ := eq_cons_of_head hok
           rw [hR] at hM hx' ⊢
           refine ⟨by simp [MLB, okF] at hM ⊢; exact hM, fun _ => ?_⟩
           exact vmk [.vStart] trivial (by simpa using hx'))

open TokensLivelockVerifyShape in
/-- **The frame interpreter preserves the invariant**: `exec` with any fuel `f` runs `step1` on
the top frame until an action or a final map; each frame keeps `FInv` by `step1_fInv`. -/
theorem exec_fInv (N Δ : ℕ) (v : NView) :
    ∀ (f : ℕ) (m : Mem), FInv m.stk → FInv (resMem (exec N Δ v f m)).stk
  | 0, m, h => by simp only [exec, resMem]; exact h
  | f + 1, m, h => by
    simp only [exec]
    split
    · simp only [resMem]; exact h
    · rename_i fr rest hst
      have h1 : FInv (fr :: ({ m with stk := rest } : Mem).stk) := by
        rw [hst] at h; exact h
      have h2 := step1_fInv N Δ v _ fr h1
      generalize step1 N Δ v { m with stk := rest } fr = r at h2 ⊢
      cases r with
      | ctl m' => exact exec_fInv N Δ v f m' h2
      | act o a wf m' => exact h2
      | fin g m' => exact h2

/-- The automatic R4 trigger (p. 35) keeps the invariant: it leaves the memory unchanged or
replaces the stack by `[r4go _, r4fin]`, which satisfies `MLB` and has no `exAfter`. -/
theorem r4auto_fInv (v : NView) (m : Mem) (h : FInv m.stk) : FInv (r4auto v m).stk := by
  unfold r4auto
  split
  · exact ⟨by simp [MLB, okF], fun hx => by simp at hx⟩
  · exact h

open TokensLivelockVerifyShape in
/-- **The core rule preserves the invariant** of every memory decoded from the state: if every
memory decoded from `s` satisfies `FInv`, so does every memory decoded from the new state of
`coreRule N Δ s u` (arrival bookkeeping keeps the stack, `arrive_stk`; then `r4auto` and
`exec` with fuel 256; a pending move port does not change the stack). -/
theorem coreRule_fInv (N Δ s : ℕ) (u : NView)
    (hs : ∀ m : Mem, Encodable.decode (α := Mem) s = some m → FInv m.stk) :
    ∀ m : Mem, Encodable.decode (α := Mem) (coreRule N Δ s u).state = some m → FInv m.stk := by
  unfold coreRule
  split
  · exact hs
  · rename_i m0 h0
    have hg := exec_fInv N Δ u 256 (r4auto u (arrive u m0))
      (r4auto_fInv u _ (by rw [arrive_stk]; exact hs m0 h0))
    split
    · rename_i o a wf m' he
      rw [he] at hg
      split
      · intro m hm
        simp only [Encodable.encodek, Option.some.injEq] at hm
        subst hm; exact hg
      · split
        · intro m hm
          simp only [Encodable.encodek, Option.some.injEq] at hm
          subst hm; exact hg
        · intro m hm
          simp only [Encodable.encodek, Option.some.injEq] at hm
          subst hm; exact hg
    · rename_i g m' he
      rw [he] at hg
      intro m hm
      simp only [Encodable.encodek, Option.some.injEq] at hm
      subst hm; exact hg
    · rename_i m' he
      rw [he] at hg
      intro m hm
      simp only [Encodable.encodek, Option.some.injEq] at hm
      subst hm; exact hg

/-- **The guarded rule preserves the invariant** (the guard keeps the state): the rule of
`dobrevProtocol w` is `genRule` on the forgotten view; a passing guard returns the core state,
a firing guard the old state `s`. -/
theorem rule_fInv (w : GraphInst) (s : ℕ) (v : LocalView w.D)
    (hs : ∀ m : Mem, Encodable.decode (α := Mem) s = some m → FInv m.stk) :
    ∀ m : Mem, Encodable.decode (α := Mem) ((dobrevProtocol w).rule s v).state = some m →
      FInv m.stk := by
  change ∀ m : Mem, Encodable.decode (α := Mem) (genRule w.n (delta w) w.D s v).state = some m →
    FInv m.stk
  unfold genRule TokensProtocolImplementation.guard
  split
  · exact coreRule_fInv w.n (delta w) s (forget v) hs
  · exact hs

/-- **On every reachable configuration** every decoded agent memory satisfies the invariant.
Induction on `Reachable b (dobrevProtocol w) c`: the initial state codes `mem0` with stack
`[ini0]`; a node or arrival step of agent `i` applies `rule_fInv` to `i`'s state and keeps the
other agents' states; a delay or a death in the black hole keeps every state. -/
theorem reachable_fInv (w : GraphInst) (b : Fin w.n) {k : ℕ} {c : Configuration w k}
    (h : Reachable b (dobrevProtocol w) c) :
    ∀ i (m : Mem), Encodable.decode (α := Mem) (c.agents.state i) = some m → FInv m.stk := by
  induction h with
  | initial =>
    intro i m hm
    have h0 : Encodable.decode (α := Mem) (Encodable.encode mem0) = some m := hm
    rw [Encodable.encodek] at h0
    cases h0
    exact ⟨by simp [mem0, MLB, okF], fun hx => by simp [mem0] at hx⟩
  | @next c _ i _ _ hs ih =>
    cases hs with
    | delay => exact ih
    | node _ r en hc ht =>
      intro j
      rw [compute_state]
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact rule_fInv w _ _ (ih j)
      · rw [Function.update_of_ne hj]; exact ih j
    | arrival _ p tail transit fifo safe r hc ht =>
      intro j
      rw [compute_state]
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]
        exact rule_fInv w _ _ (by rw [delivered_state]; exact ih j)
      · rw [Function.update_of_ne hj, delivered_state]; exact ih j
    | death i p tail transit fifo black =>
      intro j
      show ∀ m : Mem, Encodable.decode (α := Mem) ((delivered c b i p).agents.state j) = some m →
        FInv m.stk
      rw [delivered_state]; exact ih j

/-- **Exact Verify segments of the stack** (Dobrev2013Tokens, Alg. 3 l. 16–17, p. 34, and Alg. 4,
p. 36). On every configuration reachable under `dobrevProtocol w` with the black hole at `b`, if
agent `i`'s state decodes to the memory `m` and `m.stk` contains `exAfter`, then
`m.stk = V ++ exAfter :: mainLoop :: R` with `V` one of the fifteen `VForm` segments and no
`exAfter` in `R` (`VShape`). The second half of `reachable_fInv`. Used by
`TokensLivelockVerifyRank.dobrev_verify_rank` (Lemma 11, p. 41). -/
theorem dobrev_verify_form (w : GraphInst) (b : Fin w.n) {k : ℕ} {c : Configuration w k}
    (hc : Reachable b (dobrevProtocol w) c) (i : Fin k) (m : Mem)
    (hm : Encodable.decode (α := Mem) (c.agents.state i) = some m) (hx : Fr.exAfter ∈ m.stk) :
    VShape m.stk := by
  exact (reachable_fInv w b hc i m hm).2 hx

end MobilityMatters.Survey.BlackHoleSearch.TokensLivelockVerifyForm
