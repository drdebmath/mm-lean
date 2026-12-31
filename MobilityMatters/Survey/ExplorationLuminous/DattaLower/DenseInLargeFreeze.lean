module

public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.FairRuns
public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseSwap
public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseThree

@[expose] public section

/-!
# Datta et al. (2013), Theorem 3.1, border robots only step in, five or more robots: first missing inward move at x, no outward move, k ≥ 2x+2, the inner border singletons move neither way

Subtask of hub task 78 (`DenseInLarge.lean`).  Case of the written proof
`proof/datta2013-dense-in-large.md`, §1 third paragraph (freeze).  Notation of that proof: `B(b)` an inward move of an
end `b`-tower next to a singleton, `A(b)` an outward one, `G(b)` / `D(b)` a singleton next to a `b`-tower
moving towards / away from it.  Start with one block on nodes `0 … k-1`; node `k` is never visited.

Proof.  The inward rules `B(1), …, B(x-1)` (`hlow`) compress the block, round by round, through
the patterns `S_b = (b, 1^(k-2b), b)` on the nodes `b-1, …, k-b` (`sPos`, `inward_round`,
`compress_to`); every intermediate configuration lies in `[0, k-1]`.  At `S_x` (at least two
singletons, since `k ≥ 2x+2`) every robot, oriented ahead, reads a `none` view: the end towers
`(0,x,1)` / `(1,x,0)` (neither `B(x)` nor `A(x)`), the inner border singletons `(x,1,1)` /
`(1,1,x)` (neither `G(x)` nor `D(x)`), the other singletons `(1,1,1)` (`hM`).  Activating every
robot for ever is a freeze (`DenseThree.defeats_of_frozen`) with node `k` unvisited.  `hX`, `hY`
are not used: `B(1)` is the case `b = 1` of `hlow`; `n < 2k` is not used.

| source | Lean name | status |
|---|---|---|
| [Datta2013Local] Lemmas 3.5-3.8 (repaired), this case | `freeze` | PROVED |
| compression `S_1 → S_m` by inward tower moves | `compress_to` | PROVED (helper) |
-/

namespace MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseInLargeFreeze

open MobilityMatters.Survey.ExplorationLuminous.DattaLower.FairRuns

/-- The node of robot `j` in the pattern `S_b`. -/
def clampNode (k b j : ℕ) : ℕ := if j < b then b - 1 else if k - b ≤ j then k - b else j

/-- In the pattern `S_b` with `1 ≤ b` and `2b+1 ≤ k`, every robot index `j < k` sits on a node
`clampNode k b j < k`, so the pattern stays inside the block `[0, k-1]` and never reaches node `k`.
Used in `cnt_sPos`, `view_sPos`, `freeze` (node `k` stays unvisited) and
`DenseInLargeOneSingleton.oneSingleton`. -/
theorem clampNode_lt (k b j : ℕ) (hb : 1 ≤ b) (hbk : 2 * b + 1 ≤ k) (hj : j < k) :
    clampNode k b j < k := by
  unfold clampNode; split_ifs <;> omega

/-- The labelled pattern `S_b`. -/
def sPos (n k b : ℕ) (j : Fin k) : ZMod n := ((clampNode k b j.val : ℕ) : ZMod n)

/-- Robot count of `S_b = (b, 1^(k-2b), b)` at a node `v < n` of the `n`-ring (`k < n`,
`1 ≤ b`, `2b+1 ≤ k`): `b` robots on the left end tower `b-1`, `b` on the right end tower `k-b`,
one on each node strictly between, none elsewhere (this is the formula `cntS k b v`).  Used in
`view_sPos` and `DenseInLargePeelTowards.fc_clamp`. -/
theorem cnt_sPos {n k : ℕ} (hk : k < n) (b : ℕ) (hb : 1 ≤ b) (hbk : 2 * b + 1 ≤ k)
    (v : ℕ) (hv : v < n) :
    DenseSwap.cnt (sPos n k b) (v : ZMod n) =
      if v = b - 1 then b else if v = k - b then b else if b ≤ v ∧ v + b < k then 1 else 0 := by
  classical
  have e : DenseSwap.cnt (sPos n k b) (v : ZMod n) =
      ((Finset.range k).filter (fun j => clampNode k b j = v)).card := by
    unfold DenseSwap.cnt
    apply Finset.card_bij (fun i _ => i.val)
    · intro i hi
      rw [Finset.mem_filter] at hi
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨i.isLt, DenseSwap.natCast_inj_of_lt
        (by have := clampNode_lt k b i.val hb hbk i.isLt; omega) hv hi.2⟩
    · intro i _ j _ h
      exact Fin.ext h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      refine ⟨⟨j, hj.1⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, show ((clampNode k b j : ℕ) : ZMod n) = v by rw [hj.2]⟩
  rw [e]
  split_ifs with h1 h2 h3
  · have : (Finset.range k).filter (fun j => clampNode k b j = v) = Finset.range b := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; unfold clampNode; split_ifs <;> omega
    rw [this, Finset.card_range]
  · have : (Finset.range k).filter (fun j => clampNode k b j = v) = Finset.Ico (k - b) k := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      unfold clampNode; split_ifs <;> omega
    rw [this, Nat.card_Ico]; omega
  · rw [Finset.card_eq_one]
    refine ⟨v, ?_⟩
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    unfold clampNode; split_ifs <;> omega
  · rw [Finset.card_eq_zero]
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
    unfold clampNode; split_ifs <;> omega

/-- The count formula of `S_b`. -/
def cntS (k b v : ℕ) : ℕ :=
  if v = b - 1 then b else if v = k - b then b else if b ≤ v ∧ v + b < k then 1 else 0

/-- The three-node view of robot `j` in `S_b` (`k < n`, `1 ≤ b`, `2b+1 ≤ k`): the counts on the
node before it, its own node and the node after it are `cntS k b` at `c-1` (or `0` when `c = 0`,
the predecessor then being node `n-1`, outside the block), `c` and `c+1`, where
`c = clampNode k b j`.  Used in `inward_round`, `freeze`, `DenseInLargePeelTowards.some_case`,
`DenseInLargeOneSingleton.view_single` and `DenseInLargeOutward.view_left`, `view_right`,
`view_mid`. -/
theorem view_sPos {n k : ℕ} (hk : k < n) (b : ℕ) (hb : 1 ≤ b) (hbk : 2 * b + 1 ≤ k)
    (j : Fin k) :
    DenseSwap.cnt (sPos n k b) (sPos n k b j - 1) =
        (if clampNode k b j.val = 0 then 0 else cntS k b (clampNode k b j.val - 1)) ∧
      DenseSwap.cnt (sPos n k b) (sPos n k b j) = cntS k b (clampNode k b j.val) ∧
      DenseSwap.cnt (sPos n k b) (sPos n k b j + 1) = cntS k b (clampNode k b j.val + 1) := by
  have hc := clampNode_lt k b j.val hb hbk j.isLt
  refine ⟨?_, ?_, ?_⟩
  · split_ifs with h0
    · have e : sPos n k b j - 1 = ((n - 1 : ℕ) : ZMod n) := by
        simp only [sPos, h0, Nat.cast_zero, Nat.cast_sub (show 1 ≤ n by omega), ZMod.natCast_self]
        simp
      rw [e, cnt_sPos hk b hb hbk _ (by omega)]
      split_ifs <;> omega
    · have e : sPos n k b j - 1 = ((clampNode k b j.val - 1 : ℕ) : ZMod n) := by
        simp only [sPos, Nat.cast_sub (show 1 ≤ clampNode k b j.val by omega), Nat.cast_one]
      rw [e, cnt_sPos hk b hb hbk _ (by omega)]; rfl
  · exact cnt_sPos hk b hb hbk _ (by omega)
  · have e : sPos n k b j + 1 = ((clampNode k b j.val + 1 : ℕ) : ZMod n) := by
      simp [sPos]
    rw [e, cnt_sPos hk b hb hbk _ (by omega)]; rfl

/-- One inward round of both end towers: `S_b` to `S_(b+1)`. -/
theorem inward_round {n k : ℕ} (hk : k < n) (R : ℕ → ℕ → ℕ → Option Bool) (b : ℕ) (hb : 1 ≤ b)
    (hbk : 2 * b + 1 ≤ k) (hB : R 0 b 1 = some true ∨ R 1 b 0 = some false) :
    ∃ s : Finset (Fin k) × (Fin k → Bool), ringNext R (sPos n k b) s.1 s.2 = sPos n k (b + 1) := by
  classical
  -- left orientation `d`, right orientation `!d`
  obtain ⟨d, hd⟩ : ∃ d : Bool, (d = true ∧ R 0 b 1 = some true) ∨ (d = false ∧ R 1 b 0 = some false) := by
    rcases hB with h | h
    · exact ⟨true, Or.inl ⟨rfl, h⟩⟩
    · exact ⟨false, Or.inr ⟨rfl, h⟩⟩
  refine ⟨DenseThree.rnd (fun j => if j.val < b then some d else if k - b ≤ j.val then some (!d)
    else none), ?_⟩
  apply DenseThree.round_eq
  intro j
  obtain ⟨hl, hc, hr⟩ := view_sPos hk b hb hbk j
  have hj := j.isLt
  by_cases h1 : j.val < b
  · have hcl : clampNode k b j.val = b - 1 := by unfold clampNode; simp [h1]
    rw [hcl] at hl hc hr
    have e1 : cntS k b (b - 1) = b := by unfold cntS; simp
    have e2 : (if b - 1 = 0 then 0 else cntS k b (b - 1 - 1)) = 0 := by
      unfold cntS; split_ifs <;> omega
    have e3 : cntS k b (b - 1 + 1) = 1 := by unfold cntS; split_ifs <;> omega
    rw [e1] at hc; rw [e2] at hl; rw [e3] at hr
    have hpos : sPos n k b j = ((b - 1 : ℕ) : ZMod n) := by simp only [sPos, hcl]
    have htgt : sPos n k (b + 1) j = sPos n k b j + 1 := by
      have : clampNode k (b + 1) j.val = b := by unfold clampNode; split_ifs <;> omega
      simp only [hpos]; simp only [sPos, this]
      rw [Nat.cast_sub hb]; ring
    simp only [h1, ite_true]
    rw [htgt]
    rcases hd with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · rw [DenseSwap.rdest_true, hl, hc, hr, h]
    · rw [DenseSwap.rdest_false, hl, hc, hr, h]
  by_cases h2 : k - b ≤ j.val
  · have hcl : clampNode k b j.val = k - b := by unfold clampNode; simp [h1, h2]
    rw [hcl] at hl hc hr
    have e1 : cntS k b (k - b) = b := by unfold cntS; split_ifs <;> omega
    have e2 : (if k - b = 0 then 0 else cntS k b (k - b - 1)) = 1 := by
      unfold cntS; split_ifs <;> omega
    have e3 : cntS k b (k - b + 1) = 0 := by unfold cntS; split_ifs <;> omega
    rw [e1] at hc; rw [e2] at hl; rw [e3] at hr
    have hpos : sPos n k b j = ((k - b : ℕ) : ZMod n) := by simp only [sPos, hcl]
    have htgt : sPos n k (b + 1) j = sPos n k b j - 1 := by
      have : clampNode k (b + 1) j.val = k - b - 1 := by unfold clampNode; split_ifs <;> omega
      simp only [hpos]; simp only [sPos, this]
      rw [Nat.cast_sub (show 1 ≤ k - b by omega)]; ring
    simp only [h1, h2, ite_true, ite_false]
    rw [htgt]
    rcases hd with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · rw [Bool.not_true, DenseSwap.rdest_false, hl, hc, hr, h]
    · rw [Bool.not_false, DenseSwap.rdest_true, hl, hc, hr, h]
  · simp only [h1, h2, ite_false]
    have : clampNode k (b + 1) j.val = clampNode k b j.val := by
      unfold clampNode; split_ifs <;> omega
    simp only [sPos, this]

/-- The block start is `S_1`. -/
theorem sPos_one {n k : ℕ} : sPos n k 1 = fun j : Fin k => ((j.val : ℕ) : ZMod n) := by
  funext j
  have : clampNode k 1 j.val = j.val := by
    have := j.isLt; unfold clampNode; split_ifs <;> omega
  simp only [sPos, this]

/-- Compression `S_1 → S_m` through `B(1), …, B(m-1)`; every prefix ends at some `S_b`. -/
theorem compress_to {n k : ℕ} (hk : k < n) (R : ℕ → ℕ → ℕ → Option Bool) (m : ℕ)
    (hm : 1 ≤ m) (hmk : 2 * m + 1 ≤ k)
    (hlow : ∀ b : ℕ, 1 ≤ b → b < m → (R 0 b 1 = some true ∨ R 1 b 0 = some false)) :
    ∃ l : List (Finset (Fin k) × (Fin k → Bool)),
      exec (ringNext R) (sPos n k 1) l = sPos n k m ∧
      ∀ t, ∃ b, 1 ≤ b ∧ b ≤ m ∧ exec (ringNext R) (sPos n k 1) (l.take t) = sPos n k b := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨[], rfl, fun t => ⟨1, le_refl _, le_refl _, by simp [exec]⟩⟩
  | succ m hm ih =>
    obtain ⟨l, hl, hpre⟩ := ih (by omega) (fun b h1 h2 => hlow b h1 (by omega))
    obtain ⟨s, hs⟩ := inward_round hk R m hm (by omega) (hlow m hm (by omega))
    refine ⟨l ++ [s], ?_, ?_⟩
    · rw [exec_append, hl]; exact hs
    · intro t
      by_cases ht : t ≤ l.length
      · obtain ⟨b, hb1, hb2, hb⟩ := hpre t
        refine ⟨b, hb1, by omega, ?_⟩
        rw [List.take_append_of_le_length ht]; exact hb
      · refine ⟨m + 1, by omega, le_refl _, ?_⟩
        rw [List.take_of_length_le (by simp; omega), exec_append, hl]; exact hs

/-- A rule output `o : Option Bool` that is neither `some true` nor `some false` is `none`: a
view on which the rule neither moves one way nor the other keeps the robot still.  Used in
`freeze` (the end towers and inner border singletons of `S_x` stay),
`DenseInLargePeelTowards.peelTowards`, `DenseInLargePeelAway.peelAway` and
`DenseInLargeOneSingleton.oneSingleton`. -/
theorem opt_none (o : Option Bool) (h1 : o ≠ some true) (h2 : o ≠ some false) : o = none := by
  rcases DenseThree.opt_cases o with h | h | h
  · exact h
  · exact absurd h h2
  · exact absurd h h1

/-- **First missing inward move at x, no outward move, k ≥ 2x+2, the inner border singletons move neither way: freeze**: the scheduler defeats the rule. -/
theorem freeze (n k : ℕ) (hk : k < n) (hd : n < 2 * k) (h5 : 5 ≤ k)
    (R : ℕ → ℕ → ℕ → Option Bool) (hX : R 1 1 0 = some false) (hY : R 0 1 1 = some true)
    (hM : R 1 1 1 = none)
    (x : ℕ) (hx2 : 2 ≤ x) (hxk : 2 * x + 1 ≤ k)
    (hlow : ∀ b : ℕ, 1 ≤ b → b < x → (R 0 b 1 = some true ∨ R 1 b 0 = some false))
    (hBx : ¬ (R 0 x 1 = some true ∨ R 1 x 0 = some false))
    (hAx : ¬ (R 0 x 1 = some false ∨ R 1 x 0 = some true)) (hk2 : 2 * x + 2 ≤ k)
    (hGx : ¬ (R x 1 1 = some false ∨ R 1 1 x = some true)) (hDx : ¬ (R x 1 1 = some true ∨ R 1 1 x = some false)) :
    Defeats n k R := by
  -- `n < 2k`, `B(1)` via `hX`, `hY` are not needed (`B(1)` is `hlow 1`)
  have _unused := And.intro hd (And.intro hX hY)
  have hL : R 0 x 1 = none := opt_none _ (fun h => hBx (Or.inl h)) (fun h => hAx (Or.inl h))
  have hR : R 1 x 0 = none := opt_none _ (fun h => hAx (Or.inr h)) (fun h => hBx (Or.inr h))
  have hGl : R x 1 1 = none := opt_none _ (fun h => hDx (Or.inl h)) (fun h => hGx (Or.inl h))
  have hGr : R 1 1 x = none := opt_none _ (fun h => hGx (Or.inr h)) (fun h => hDx (Or.inr h))
  obtain ⟨l, hl, hpre⟩ := compress_to (n := n) (k := k) hk R x (by omega) hxk hlow
  refine DenseThree.defeats_of_frozen R (sPos n k 1) ?_ l (fun _ => true) ?_ (k : ZMod n) ?_
  · intro i j h
    rw [sPos_one] at h
    exact Fin.ext (DenseSwap.natCast_inj_of_lt (by omega) (by omega) h)
  · rw [hl]
    funext j
    rw [DenseSwap.ringNext_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [DenseSwap.rdest_true]
    obtain ⟨h1, h2, h3⟩ := view_sPos hk x (by omega) hxk j
    rw [h1, h2, h3]
    have hj := j.isLt
    have hc := clampNode_lt k x j.val (by omega) hxk hj
    have hlo : x - 1 ≤ clampNode k x j.val := by unfold clampNode; split_ifs <;> omega
    have hhi : clampNode k x j.val ≤ k - x := by unfold clampNode; split_ifs <;> omega
    generalize clampNode k x j.val = c at hc hlo hhi ⊢
    have ev : ∀ v, cntS k x v = if v = x - 1 then x else if v = k - x then x
        else if x ≤ v ∧ v + x < k then 1 else 0 := fun v => rfl
    by_cases c1 : c = x - 1
    · have a1 : (if c = 0 then 0 else cntS k x (c - 1)) = 0 := by
        rw [ev]; split_ifs <;> omega
      have a2 : cntS k x c = x := by rw [ev]; split_ifs; omega
      have a3 : cntS k x (c + 1) = 1 := by rw [ev]; split_ifs <;> omega
      rw [a1, a2, a3, hL]
    by_cases c2 : c = k - x
    · have a1 : (if c = 0 then 0 else cntS k x (c - 1)) = 1 := by
        rw [ev]; split_ifs <;> omega
      have a2 : cntS k x c = x := by rw [ev]; split_ifs; omega
      have a3 : cntS k x (c + 1) = 0 := by rw [ev]; split_ifs <;> omega
      rw [a1, a2, a3, hR]
    by_cases c3 : c = x
    · have a1 : (if c = 0 then 0 else cntS k x (c - 1)) = x := by
        rw [ev]; split_ifs <;> omega
      have a2 : cntS k x c = 1 := by rw [ev]; split_ifs <;> omega
      have a3 : cntS k x (c + 1) = 1 := by rw [ev]; split_ifs <;> omega
      rw [a1, a2, a3, hGl]
    by_cases c4 : c = k - x - 1
    · have a1 : (if c = 0 then 0 else cntS k x (c - 1)) = 1 := by
        rw [ev]; split_ifs <;> omega
      have a2 : cntS k x c = 1 := by rw [ev]; split_ifs <;> omega
      have a3 : cntS k x (c + 1) = x := by rw [ev]; split_ifs <;> omega
      rw [a1, a2, a3, hGr]
    · have a1 : (if c = 0 then 0 else cntS k x (c - 1)) = 1 := by
        rw [ev]; split_ifs <;> omega
      have a2 : cntS k x c = 1 := by rw [ev]; split_ifs <;> omega
      have a3 : cntS k x (c + 1) = 1 := by rw [ev]; split_ifs <;> omega
      rw [a1, a2, a3, hM]
  · intro t i
    obtain ⟨b, hb1, hb2, hb⟩ := hpre t
    rw [hb]
    intro h
    have := DenseSwap.natCast_inj_of_lt (n := n)
      (by have := clampNode_lt k b i.val hb1 (by omega) i.isLt; omega) (show k < n from hk) h
    have := clampNode_lt k b i.val hb1 (by omega) i.isLt
    omega

end MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseInLargeFreeze
