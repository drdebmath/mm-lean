module

public import MobilityMatters.Survey.BlackHoleSearch.Shared.Helpers15

@[expose] public section

/-!
# Dobrev et al. (2013), Alg. 4 (p. 36): shape of a stack carrying a Verify continuation

Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013) 28–45 [Dobrev2013Tokens], Alg. 3
l. 16–17 (Verify called from the candidate test, p. 34) and Alg. 4 (p. 36). In the implementation
the only push of `Fr.exAfter` is `bGo`'s `[.vStart, .exAfter]`; above it only Verify frames and
the home/route walks they call can stand, and no second `exAfter` lies below it.

| Source | Lean name | Status |
|---|---|---|
| Alg. 3–4 (pp. 34, 36), stack shape during Verify | `dobrev_exAfter_shape` | PROVED |

Proof: the stack predicate `ExShape` (the conclusion as an implication) holds for `[ini0]`, is
preserved by every frame (`step1_exShape`: a Verify/home/route frame pushes only such frames or
replaces the stack by R4's `[r4go _, r4fin]`; `exAfter` pops itself; every other frame stands only
on a stack without `exAfter` and pushes none, except `bGo`'s `[vStart, exAfter]`), hence by
`exec`, `arrive`, `r4auto`, `coreRule` and the guard (which keeps the state), and by induction on
`Reachable` (other agents' states are unchanged by an event).
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensLivelockVerifyShape
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

/-- Frames of procedure Verify (Alg. 4) and the home/route walks it calls. -/
def VerFr : Fr → Prop
  | .vStart | .home | .route _ | .vH | .vSr | .vSrWait | .vLoop | .vOther | .vH13
  | .vFwd _ | .vBack _ => True
  | _ => False

/-- The stack shape of `dobrev_exAfter_shape`, as a predicate on stacks. -/
def ExShape (s : List Fr) : Prop :=
  Fr.exAfter ∈ s → ∃ V R, s = V ++ Fr.exAfter :: R ∧ (∀ F ∈ V, VerFr F) ∧ Fr.exAfter ∉ R

/-- A stack without an `exAfter` frame has the shape `ExShape` vacuously (its premise
`Fr.exAfter ∈ s` fails). Used for every stack that Alg. 1–3 and R4 build with no Verify
continuation (`[ini0]`, R4's `[r4go _, r4fin]`, the stack left after `exAfter` pops itself). -/
theorem exShape_of_not_mem {s : List Fr} (h : Fr.exAfter ∉ s) : ExShape s :=
  fun hx => absurd hx h

/-- Pushing a Verify frame (`VerFr`: a frame of Alg. 4, p. 36, or the home/route walk it calls)
onto a stack with the shape keeps the shape: the new frame joins the Verify segment `V` above
the single `exAfter`. -/
theorem exShape_cons_ver {f : Fr} {s : List Fr} (hg : ExShape s) (hf : VerFr f) :
    ExShape (f :: s) := by
  intro hx
  have hne : f ≠ Fr.exAfter := by rintro rfl; simp [VerFr] at hf
  have hs : Fr.exAfter ∈ s := by
    rcases List.mem_cons.1 hx with h | h
    · exact absurd h.symm hne
    · exact h
  obtain ⟨V, R, rfl, hV, hR⟩ := hg hs
  refine ⟨f :: V, R, rfl, ?_, hR⟩
  intro F hF
  rcases List.mem_cons.1 hF with rfl | hF
  · exact hf
  · exact hV F hF

/-- Popping the top frame keeps the shape: either the popped frame was the `exAfter` itself (then
the rest `R` has no `exAfter`) or it was the first frame of the Verify segment `V`. -/
theorem exShape_tail {f : Fr} {s : List Fr} (h : ExShape (f :: s)) : ExShape s := by
  intro hx
  obtain ⟨V, R, he, hV, hR⟩ := h (List.mem_cons_of_mem _ hx)
  cases V with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact absurd hx hR
  | cons g V =>
    simp only [List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨V, R, rfl, fun F hF => hV F (List.mem_cons_of_mem _ hF), hR⟩

/-- If a stack with the shape has on top a frame that is neither a Verify frame nor `exAfter`,
then no `exAfter` lies below it: such frames (main loop, Explore, Suspend, Grab-Token, Wake-Up,
R4) stand only on stacks without a Verify continuation. -/
theorem exShape_nonver {f : Fr} {s : List Fr} (h : ExShape (f :: s)) (hv : ¬ VerFr f)
    (hf : f ≠ Fr.exAfter) : Fr.exAfter ∉ s := by
  intro hx
  obtain ⟨V, R, he, hV, hR⟩ := h (List.mem_cons_of_mem _ hx)
  cases V with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at he
    exact hf he.1
  | cons g V =>
    simp only [List.cons_append, List.cons.injEq] at he
    rw [he.1] at hv
    exact hv (hV g List.mem_cons_self)

/-- If `exAfter` is on top of a stack with the shape, no second `exAfter` lies below it (Alg. 3
l. 18–21 runs once per Verify call). -/
theorem exShape_exAfter {s : List Fr} (h : ExShape (Fr.exAfter :: s)) : Fr.exAfter ∉ s := by
  intro hx
  obtain ⟨V, R, he, hV, hR⟩ := h List.mem_cons_self
  cases V with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at he
    exact hR (he.2 ▸ hx)
  | cons g V =>
    simp only [List.cons_append, List.cons.injEq] at he
    have := hV g List.mem_cons_self
    rw [← he.1] at this
    simp [VerFr] at this

/-- `bGo`'s push at the end of β (Alg. 3 l. 16–17, p. 34: call Verify, then continue at
l. 18) creates the shape: `[vStart, exAfter]` on a stack `s` without `exAfter` has the Verify
segment `[vStart]` and the rest `s`. This is the only push of `exAfter` in the implementation. -/
theorem exShape_bGo {s : List Fr} (hr : Fr.exAfter ∉ s) :
    ExShape ([Fr.vStart, Fr.exAfter] ++ s) :=
  fun _ => ⟨[Fr.vStart], s, rfl, by simp [VerFr], hr⟩

/-- The memory carried by a frame result. -/
def resMem : Res → Mem
  | .act _ _ _ m => m
  | .ctl m => m
  | .fin _ m => m

/-- **One frame preserves the shape.** -/
theorem step1_exShape (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) (h : ExShape (fr :: m.stk)) :
    ExShape (resMem (step1 N Δ v m fr)).stk := by
  by_cases hfe : fr = Fr.exAfter
  · subst hfe
    have hr := exShape_exAfter h
    simp only [step1]
    split <;> simp only [resMem, addQuasi, push] <;> exact exShape_of_not_mem (by simp [hr])
  by_cases hv : VerFr fr
  · have hg := exShape_tail h
    cases fr <;> simp only [VerFr] at hv <;> simp only [step1] <;> (repeat' split) <;>
      simp only [resMem, push, List.cons_append, List.nil_append] <;>
      first
        | exact hg
        | (apply exShape_of_not_mem; simp; done)
        | ((repeat' apply exShape_cons_ver) <;> first | exact hg | simp [VerFr])
  · have hr := exShape_nonver h hv hfe
    cases fr <;> simp only [VerFr, not_true_eq_false, not_false_eq_true] at hv <;>
      (try exact absurd rfl hfe) <;> simp only [step1] <;> (repeat' split) <;>
      simp only [resMem, push, addNode] <;>
      first
        | exact exShape_bGo hr
        | exact exShape_of_not_mem (by simp [hr])

/-- **The frame interpreter preserves the shape.** -/
theorem exec_exShape (N Δ : ℕ) (v : NView) :
    ∀ (f : ℕ) (m : Mem), ExShape m.stk → ExShape (resMem (exec N Δ v f m)).stk
  | 0, m, h => by simp only [exec, resMem]; exact h
  | f + 1, m, h => by
    simp only [exec]
    split
    · simp only [resMem]; exact h
    · rename_i fr rest hst
      have h1 : ExShape (fr :: ({ m with stk := rest } : Mem).stk) := by
        rw [hst] at h; exact h
      have h2 := step1_exShape N Δ v _ fr h1
      generalize step1 N Δ v { m with stk := rest } fr = r at h2 ⊢
      cases r with
      | ctl m' => exact exec_exShape N Δ v f m' h2
      | act o a wf m' => exact h2
      | fin g m' => exact h2

/-- The automatic R4 trigger (p. 35) keeps the shape: it either leaves the memory unchanged or
replaces the stack by `[r4go _, r4fin]`, which has no `exAfter`. -/
theorem r4auto_exShape (v : NView) (m : Mem) (h : ExShape m.stk) : ExShape (r4auto v m).stk := by
  unfold r4auto
  split
  · exact exShape_of_not_mem (by simp)
  · exact h

/-- **The core rule preserves the shape** of every memory decoded from the state. -/
theorem coreRule_exShape (N Δ s : ℕ) (u : NView)
    (hs : ∀ m : Mem, Encodable.decode (α := Mem) s = some m → ExShape m.stk) :
    ∀ m : Mem, Encodable.decode (α := Mem) (coreRule N Δ s u).state = some m → ExShape m.stk := by
  unfold coreRule
  split
  · exact hs
  · rename_i m0 h0
    have hg := exec_exShape N Δ u 256 (r4auto u (arrive u m0))
      (r4auto_exShape u _ (by rw [arrive_stk]; exact hs m0 h0))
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

/-- **The guarded rule preserves the shape** (the guard keeps the state). -/
theorem rule_exShape (w : GraphInst) (s : ℕ) (v : LocalView w.D)
    (hs : ∀ m : Mem, Encodable.decode (α := Mem) s = some m → ExShape m.stk) :
    ∀ m : Mem, Encodable.decode (α := Mem) ((dobrevProtocol w).rule s v).state = some m →
      ExShape m.stk := by
  change ∀ m : Mem, Encodable.decode (α := Mem) (genRule w.n (delta w) w.D s v).state = some m →
    ExShape m.stk
  unfold genRule TokensProtocolImplementation.guard
  split
  · exact coreRule_exShape w.n (delta w) s (forget v) hs
  · exact hs

/-- **On every reachable configuration** every decoded agent memory has the shape. -/
theorem reachable_exShape (w : GraphInst) (b : Fin w.n) {k : ℕ} {c : Configuration w k}
    (h : Reachable b (dobrevProtocol w) c) :
    ∀ i (m : Mem), Encodable.decode (α := Mem) (c.agents.state i) = some m → ExShape m.stk := by
  induction h with
  | initial =>
    intro i m hm
    have h0 : Encodable.decode (α := Mem) (Encodable.encode mem0) = some m := hm
    rw [Encodable.encodek] at h0
    cases h0
    exact exShape_of_not_mem (by simp [mem0])
  | @next c _ i _ _ hs ih =>
    cases hs with
    | delay => exact ih
    | node _ r en hc ht =>
      intro j
      rw [compute_state]
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact rule_exShape w _ _ (ih j)
      · rw [Function.update_of_ne hj]; exact ih j
    | arrival _ p tail transit fifo safe r hc ht =>
      intro j
      rw [compute_state]
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]
        exact rule_exShape w _ _ (by rw [delivered_state]; exact ih j)
      · rw [Function.update_of_ne hj, delivered_state]; exact ih j
    | death i p tail transit fifo black =>
      intro j
      show ∀ m : Mem, Encodable.decode (α := Mem) ((delivered c b i p).agents.state j) = some m →
        ExShape m.stk
      rw [delivered_state]; exact ih j

/-- **Stack shape during Verify** (Dobrev2013Tokens, Alg. 3 l. 16–17, p. 34, and Alg. 4, p. 36).
On every configuration reachable under `dobrevProtocol w` with the black hole at `b`, if agent
`i`'s state decodes to the memory `m` and `m.stk` contains an `exAfter` frame, then
`m.stk = V ++ exAfter :: R` where every frame of `V` is a Verify frame (`VerFr`) and `R` has
no `exAfter`. The statement `ExShape` unfolded; it follows from `reachable_exShape`. -/
theorem dobrev_exAfter_shape (w : GraphInst) (b : Fin w.n) {k : ℕ} {c : Configuration w k}
    (hc : Reachable b (dobrevProtocol w) c) (i : Fin k) (m : Mem)
    (hm : Encodable.decode (α := Mem) (c.agents.state i) = some m) (hx : Fr.exAfter ∈ m.stk) :
    ∃ V R, m.stk = V ++ Fr.exAfter :: R ∧ (∀ F ∈ V, VerFr F) ∧ Fr.exAfter ∉ R :=
  reachable_exShape w b hc i m hm hx

end MobilityMatters.Survey.BlackHoleSearch.TokensLivelockVerifyShape
