module

public import MobilityMatters.Survey.ConsensusAmoebots.MajorityQtmcElect

@[expose] public section

/-!
# Majority consensus by silent particles: the row, by a repaired algorithm QTMC

Hub task 6819.  Source: [DiLuna2026Consensus] (`DiLuna2026Consensus.pdf`), Theorem 16 and Lemma 15 (p. 31).

**The row is proved by a repaired algorithm of ours, `qtmc repaired`; Theorem 16 is false for QTMC as printed**
(`qtmc_printed_fails` in `MajorityQtmc.lean`: three particles in a line).  The row asks for some algorithm with at most
23 colours; the repaired rule has the same 23 colours.

| Source | Lean name | Status |
|---|---|---|
| Row `DiLuna2026Consensus_majority_0` (Theorem 16, p. 31) | `obligation_DiLuna2026Consensus_majority_0_at_model` | PROVED, for the repaired rule |
| Theorem 16, correctness and quiescent termination | `repaired_solves` | PROVED for the repaired rule; FALSE for the printed one |
| Theorem 16, time `O(k^2 d)` | `repaired_time_k2d` | PROVED for the repaired rule: at most `64 n^2 d` epochs, `d` = `longest w`, the edges of a longest simple path of the start |
| The same without the factor `d` (ours) | `repaired_time` | PROVED for the repaired rule: at most `24 n^2 + 78 n + 3` epochs |
| All measures at one algorithm | `repaired_theorem16` | PROVED for the repaired rule |
| Lemma 15 (p. 31): the verdict reaches all, and all stop | `spread_ends` | PROVED for the repaired rule |
| Subtree and leader phases of a run, one step | `live_step`, `live_act` | PROVED for the repaired rule |
| One admitted instance, one solver, one failing algorithm | `repaired_sanity`, `const_fails` | PROVED |

In Lemma 14 (p. 30) `d` is the largest depth of the election trees, which is at most the length of a longest simple path
(p. 17).  `repaired_time` gives `O(k^2 d)` in that reading too, whenever the depth is at least 1.

## The changes to the printed algorithm

| | Printed line | Change |
|---|---|---|
| (a) | Alg. 3, line 5 | only if exactly two leaders are seen, both `cl,e` (prose, p. 17) |
| (b) | Alg. 5, lines 33-36 | an expanded leader waits while its child is `cS,c` |
| (c) | Alg. 5, lines 8-15 | a leader waits while another visible leader is `cl,e` |
| (d) | p. 24 | when another particle coloured `cC,c` counts as a leader: next to exactly two leader colours, adjacent to each other, one expanded toward it, and the observer is contracted |
| (e) | Alg. 4, line 16 | a particle with a value ends only below a father that passes this value (prose, p. 21) |
| (f) | Alg. 4, line 5 | the partner of an ended cancellation is chosen by the value of the grandfather |

## The parts of the proof

`MajorityQtmcElect.lean` (the election ends in trees), `MajorityQtmcRun.lean` (the rule on views does what the rules on
the trees say), `MajorityQtmcTree.lean` (invariant, sum and potential on the trees), and this file (the verdict spreads;
assembly).
-/

namespace MobilityMatters.Survey.ConsensusAmoebots.Qtmc

open MobilityMatters MobilityMatters.Matter
open MobilityMatters.Assemble.Matter MobilityMatters.Assemble.Matter.Silbot
open Survey.LeaderElectionAmoebots.SilbotLesc
open scoped Classical

/-! ## The last phase: the verdict spreads -/

section Spread
variable {n : ℕ} {σ : CState (Fin n) 23} {t : Hue}

/-- All neighbours of `i` have decided. -/
def AllT (σ : CState (Fin n) 23) (t : Hue) (i : Fin n) : Prop :=
  hc σ i = t ∧ ∀ j, lattice.Adj (σ.shape i).head (σ.shape j).head → hc σ j = t

/-- The decisions that can be pending while the verdict `t` spreads. -/
def PendT (σ : CState (Fin n) 23) (t : Hue) (i : Fin n) (p : Act 23 Node) : Prop :=
  p = ⟨none, .stay, false⟩ ∨ (p = ⟨some (enc t), .stay, false⟩ ∧ (σ.shape i).tail = none) ∨
    p = ⟨some (enc t), .back, false⟩ ∨ (p = ⟨none, .stay, true⟩ ∧ AllT σ t i)

/-- The invariant of the last phase. -/
structure Spread (σ : CState (Fin n) 23) (t : Hue) : Prop where
  isT : t.isT = true
  snd : Sound σ
  ex : ∃ i, hc σ i = t
  aim : ∀ i y, (σ.shape i).tail = some y → ∃ j, (σ.shape j).head = y ∧ (hc σ j = t ∨ (hc σ j).isEnd = true)
  col : ∀ i, (hc σ i = t ∧ (σ.shape i).tail = none) ∨ (hc σ i).isEnd = true ∨
    ((hc σ i).isLead = true ∧ (hc σ i).isLe = false ∧ (σ.shape i).tail = none ∧
      ∃ j, lattice.Adj (σ.shape i).head (σ.shape j).head ∧ hc σ j = t)
  pend : ∀ i p, σ.pending i = some p → PendT σ t i p
  done : ∀ i, σ.done i = true → AllT σ t i

/-- **The rule in the last phase.** -/
theorem Spread.look (h : Spread σ t) (i : Fin n) (o : LocalOrientation) :
    let a := rule repaired (view σ i o)
    (hc σ i = t → AllT σ t i → a = ⟨none, .stay, true⟩) ∧ (hc σ i = t → ¬ AllT σ t i → a = nop) ∧
    (hc σ i ≠ t → (∃ j, lattice.Adj (σ.shape i).head (σ.shape j).head ∧ hc σ j = t) →
      a = if (σ.shape i).tail = none then take t else ⟨some t, .back, false⟩) ∧
    (hc σ i ≠ t → (¬ ∃ j, lattice.Adj (σ.shape i).head (σ.shape j).head ∧ hc σ j = t) → a = nop) := by
  intro a
  have hs := h.snd
  set m := view σ i o with hm
  have h0 : m 0 = some (cellOf σ i o i) := view_self hs
  have hcon : con m 0 = decide ((σ.shape i).tail = none) := con_self hs
  -- colours that are possible
  have hcol : ∀ j, hc σ j = t ∨ (hc σ j).isT = false := by
    intro j
    rcases h.col j with h1 | h1 | h1
    · exact Or.inl h1.1
    · right; cases hx : hc σ j <;> rw [hx] at h1 <;> first | rfl | cases h1
    · right; have := h1.1; cases hx : hc σ j <;> rw [hx] at this <;> first | rfl | cases this
  have hnord : (hc σ i).isOrd = false ∧ (hc σ i).isLe = false := by
    rcases h.col i with h1 | h1 | h1
    · have := h.isT; rw [← h1.1] at this
      cases hx : hc σ i <;> rw [hx] at this <;> first | exact ⟨rfl, rfl⟩ | cases this
    · cases hx : hc σ i <;> rw [hx] at h1 <;> first | exact ⟨rfl, rfl⟩ | cases h1
    · refine ⟨?_, h1.2.1⟩
      have := h1.1; cases hx : hc σ i <;> rw [hx] at this <;> first | rfl | cases this
  -- the neighbours with a verdict
  have hfind : ((nb m 0).filterMap (hue m)).find? Hue.isT =
      if ∃ j, lattice.Adj (σ.shape i).head (σ.shape j).head ∧ hc σ j = t then some t else none := by
    have hmem : ∀ x, x ∈ (nb m 0).filterMap (hue m) ↔
        ∃ j, lattice.Adj (σ.shape i).head (σ.shape j).head ∧ hc σ j = x := by
      intro x
      simp only [List.mem_filterMap]
      constructor
      · rintro ⟨y, h1, h2⟩
        obtain ⟨j, h3, -, h5⟩ := (nb_zero hs).1 h1
        refine ⟨j, h3, ?_⟩
        simp only [hue, hm, h5, Option.map_some, Option.some.injEq] at h2
        exact h2
      · rintro ⟨j, h1, rfl⟩
        obtain ⟨d, hd⟩ := adj_loc h1 o
        have h2 := view_at hs (one_ball d) hd
        exact ⟨_, (nb_zero hs).2 ⟨j, h1, hd, h2⟩, by simp only [hue, hm, h2]; rfl⟩
    split
    · next hj =>
      cases e : ((nb m 0).filterMap (hue m)).find? Hue.isT with
      | none =>
        have := List.find?_eq_none.1 e t ((hmem t).2 hj)
        exact absurd h.isT this
      | some x =>
        obtain ⟨j, -, hj2⟩ := (hmem x).1 (List.mem_of_find?_eq_some e)
        have hx := List.find?_some e
        rcases hcol j with h1 | h1
        · rw [← hj2, h1]
        · rw [hj2, hx] at h1; cases h1
    · next hj =>
      refine List.find?_eq_none.2 fun x hx hT => ?_
      obtain ⟨j, h1, h2⟩ := (hmem x).1 hx
      rcases hcol j with h3 | h3
      · exact hj ⟨j, h1, h3⟩
      · rw [h2, hT] at h3; cases h3
  have hall : (nb m 0).all (hueB m (· == t)) = true ↔
      ∀ j, lattice.Adj (σ.shape i).head (σ.shape j).head → hc σ j = t := by
    rw [List.all_eq_true]
    constructor
    · intro h1 j hj
      obtain ⟨d, hd⟩ := adj_loc hj o
      have h2 := view_at hs (one_ball d) hd
      have := h1 _ ((nb_zero hs).2 ⟨j, hj, hd, h2⟩)
      simpa [hueB, hm, h2, cellOf] using this
    · intro h1 y hy
      obtain ⟨j, h3, -, h5⟩ := (nb_zero hs).1 hy
      have := h1 j h3
      simpa [hueB, hm, h5, cellOf] using this
  -- the first lines of the rule do not apply
  have hmain : a = main.other repaired m (hc σ i) ((others m).filter (leader repaired m)) ((others m).filter (con m)) := by
    change (match m 0 with | some c => main repaired m c.hue | none => nop) = _
    rw [h0]
    change main repaired m (hc σ i) = _
    unfold main
    simp only [hnord.1, hnord.2, Bool.false_and, Bool.and_false, repaired, Bool.not_true, Bool.false_or,
      Bool.false_eq_true, ite_false]
  have hoth : ∀ L K, main.other repaired m (hc σ i) L K =
      match (if (hc σ i).isT then some (hc σ i) else ((nb m 0).filterMap (hue m)).find? Hue.isT) with
      | some t =>
        if hc σ i = t ∧ (nb m 0).all (hueB m (· == t)) then ⟨none, .stay, true⟩
        else if con m 0 then (if hc σ i = t then nop else take t)
        else ⟨some t, .back, false⟩
      | none => if leader repaired m 0 then ld repaired m (hc σ i) else nl repaired m (hc σ i) := by
    intro L K
    unfold main.other
    cases hx : hc σ i <;> first | rfl | (have := hnord.2; rw [hx] at this; cases this)
  have hta : hc σ i = t → (σ.shape i).tail = none := by
    intro e
    rcases h.col i with h1 | h1 | h1
    · exact h1.2
    · have := h.isT; rw [← e] at this
      cases hx : hc σ i <;> rw [hx] at h1 this <;> simp [Hue.isT, Hue.isEnd] at h1 this
    · exact h1.2.2.1
  have hT1 : hc σ i = t → (hc σ i).isT = true := fun e => by rw [e]; exact h.isT
  have hT2 : hc σ i ≠ t → (hc σ i).isT = false := fun e => (hcol i).resolve_left e
  refine ⟨fun e hA => ?_, fun e hA => ?_, fun e hj => ?_, fun e hj => ?_⟩
  · rw [hmain, hoth, hT1 e]
    simp only [ite_true]
    rw [ite_eq_left ⟨trivial, by rw [e]; exact hall.2 hA.2⟩]
  · rw [hmain, hoth, hT1 e]
    simp only [ite_true]
    rw [ite_eq_right (fun h' => hA ⟨e, hall.1 (by rw [← e]; exact h'.2)⟩), hcon]
    simp [hta e]
  · rw [hmain, hoth, hT2 e, hfind, ite_eq_left hj]
    simp only [Bool.false_eq_true, ite_false]
    rw [ite_eq_right (fun h' => e h'.1), hcon]
    simp [e]
  · rw [hmain, hoth, hT2 e, hfind, ite_eq_right hj]
    simp only [Bool.false_eq_true, ite_false]
    -- the particle has ended
    have hend : (hc σ i).isEnd = true := by
      rcases h.col i with h1 | h1 | h1
      · exact absurd h1.1 e
      · exact h1
      · exact absurd h1.2.2.2 hj
    have hl0 : ∀ y c, m y = some c → c.hue.isEnd = true → leader repaired m y = false := by
      intro y c h1 h2
      have h3 : c.hue.isLead = false ∧ (c.hue == .Cc) = false := by
        cases hx : c.hue <;> rw [hx] at h2 <;> first | exact ⟨rfl, rfl⟩ | cases h2
      simp only [leader, hueB, h1, h3.1, h3.2, Bool.false_and, Bool.or_false]
    rw [hl0 0 _ h0 hend]
    simp only [Bool.false_eq_true, ite_false]
    unfold nl
    simp only [hnord.1, Bool.false_eq_true, false_and, ite_false, h0, Option.bind_some]
    cases hx : (cellOf σ i o i).ext with
    | none =>
      simp only
      split
      · rfl
      · have : ((nb m 0).find? fun x => leader repaired m x && tgt m x == some 0) = none := by
          refine List.find?_eq_none.2 fun y hy h' => ?_
          obtain ⟨j, h3, h4, h5⟩ := (nb_zero hs).1 hy
          simp only [Bool.and_eq_true, beq_iff_eq] at h'
          rcases h.col j with h1 | h1 | h1
          · exact hj ⟨j, h3, h1.1⟩
          · rw [hl0 y _ h5 h1] at h'; cases h'.1
          · have : tgt m y = none := by
              simp only [tgt, hm, h5, cellOf, h1.2.2.1]; rfl
            rw [this] at h'; cases h'.2
        rw [this]
    | some q =>
      cases q with
      | none => rfl
      | some y =>
        -- the target has ended
        simp only [cellOf, Option.map_eq_some_iff] at hx
        obtain ⟨x, hx1, hx2⟩ := hx
        have hy := List.find?_some hx2
        simp only [decide_eq_true_eq] at hy
        obtain ⟨j, hj1, hj2⟩ := h.aim i x hx1
        have hyb := List.mem_of_find?_eq_some hx2
        have hyj := view_at hs hyb (hj1.trans hy.symm)
        have hadj : lattice.Adj (σ.shape i).head (σ.shape j).head := by
          obtain ⟨d, hd⟩ := hs.adj i x hx1
          exact ⟨d, hj1.trans hd⟩
        have hje : (hc σ j).isEnd = true := hj2.resolve_left fun e => hj ⟨j, hadj, e⟩
        simp only
        rw [hl0 y _ hyj hje]
        simp only [Bool.false_eq_true, ite_false]
        split
        · rfl
        split
        · rfl
        · next hEn =>
          split
          · obtain ⟨b, hb⟩ : ∃ b, hc σ i = .E b := by
              cases hx : hc σ i <;> rw [hx] at hend hEn <;> simp_all [Hue.isEnd]
            unfold nlCore
            have : hue m y = some (hc σ j) := by simp only [hue, hm, hyj]; rfl
            rw [this]
            simp only
            rw [hb, chk_end_rest _ (mem_hues _) hje b _ (mem_summs _)]
          · rfl

/-- What the rule decides fits. -/
theorem Spread.pendT (h : Spread σ t) (o : Fin n → LocalOrientation) (i : Fin n) :
    PendT σ t i (chosen (qtmc repaired) true o σ i) ∧
    (hc σ i = t → AllT σ t i → chosen (qtmc repaired) true o σ i = ⟨none, .stay, true⟩) ∧
    (hc σ i ≠ t → (∃ j, lattice.Adj (σ.shape i).head (σ.shape j).head ∧ hc σ j = t) →
      (chosen (qtmc repaired) true o σ i).recolour = some (enc t)) := by
  have hch : ∀ a, rule repaired (view σ i (o i)) = a → chosen (qtmc repaired) true o σ i =
      ⟨a.re.map enc, resolveMv (σ.shape i) (o i) (toAct a).mv, a.halt⟩ := by rintro _ rfl; rfl
  obtain ⟨h1, h2, h3, h4⟩ := h.look i (o i)
  refine ⟨?_, fun e hA => by rw [hch _ (h1 e hA)]; rfl, fun e hj => ?_⟩
  · by_cases e : hc σ i = t
    · by_cases hA : AllT σ t i
      · rw [hch _ (h1 e hA)]; exact Or.inr (Or.inr (Or.inr ⟨rfl, hA⟩))
      · rw [hch _ (h2 e hA)]; exact Or.inl rfl
    · by_cases hj : ∃ j, lattice.Adj (σ.shape i).head (σ.shape j).head ∧ hc σ j = t
      · by_cases ht : (σ.shape i).tail = none
        · rw [hch _ ((h3 e hj).trans (ite_eq_left ht))]; exact Or.inr (Or.inl ⟨rfl, ht⟩)
        · rw [hch _ ((h3 e hj).trans (ite_eq_right ht))]; exact Or.inr (Or.inr (Or.inl rfl))
      · rw [hch _ (h4 e hj)]; exact Or.inl rfl
  · rw [hch _ (h3 e hj)]; split <;> rfl

/-- The last phase goes on when each particle keeps its state or takes the verdict and contracts. -/
theorem Spread.next {σ' : CState (Fin n) 23} (h : Spread σ t)
    (hh : ∀ j, (σ'.shape j).head = (σ.shape j).head)
    (hj : ∀ j, (hc σ' j = hc σ j ∧ (σ'.shape j).tail = (σ.shape j).tail) ∨ (hc σ' j = t ∧ (σ'.shape j).tail = none))
    (hd : ∀ j, σ'.done j = true → σ.done j = true ∨ AllT σ t j)
    (hp : ∀ j p, σ'.pending j = some p → PendT σ t j p) : Spread σ' t := by
  have hT : ∀ j, hc σ j = t → hc σ' j = t := fun j e => by
    rcases hj j with h1 | h1
    · exact h1.1.trans e
    · exact h1.1
  have hA : ∀ j, AllT σ t j → AllT σ' t j := fun j hA =>
    ⟨hT j hA.1, fun k hk => hT k (hA.2 k (by rwa [hh, hh] at hk))⟩
  have htl : ∀ j, (σ.shape j).tail = none → (σ'.shape j).tail = none := fun j e => by
    rcases hj j with h1 | h1
    · exact h1.2.trans e
    · exact h1.2
  refine ⟨h.isT, ⟨fun i j e => h.snd.inj i j (by rwa [hh, hh] at e), fun i y e => ?_⟩, ?_, fun i y e => ?_, fun i => ?_,
    fun i p e => ?_, fun i e => ?_⟩
  · rcases hj i with h1 | h1
    · rw [hh]; exact h.snd.adj i y (h1.2.symm.trans e)
    · rw [h1.2] at e; cases e
  · obtain ⟨i, hi⟩ := h.ex; exact ⟨i, hT i hi⟩
  · rcases hj i with h1 | h1
    · obtain ⟨j, h2, h3⟩ := h.aim i y (h1.2.symm.trans e)
      refine ⟨j, (hh j).trans h2, ?_⟩
      rcases hj j with h4 | h4
      · rw [h4.1]; exact h3
      · exact Or.inl h4.1
    · rw [h1.2] at e; cases e
  · rcases hj i with h1 | h1
    · rw [h1.1, h1.2, hh]
      rcases h.col i with h2 | h2 | ⟨h2, h3, h4, j, h5, h6⟩
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨h2, h3, h4, j, by rwa [hh], hT j h6⟩)
    · exact Or.inl h1
  · rcases hp i p e with h1 | ⟨h1, h2⟩ | h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨h1, htl i h2⟩)
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, hA i h2⟩))
  · rcases hd i e with h1 | h1
    · exact hA i (h.done i h1)
    · exact hA i h1

theorem Spread.cont (h : Spread σ t) {i : Fin n} (e : hc σ i = t) : (σ.shape i).tail = none := by
  rcases h.col i with h1 | h1 | h1
  · exact h1.2
  · have := h.isT; rw [← e] at this
    cases hx : hc σ i <;> rw [hx] at h1 this <;> simp [Hue.isT, Hue.isEnd] at h1 this
  · exact h1.2.2.1

/-- The work that is left. -/
noncomputable def left (σ : CState (Fin n) 23) (t : Hue) : ℕ :=
  ∑ i, ((if hc σ i = t then 0 else 1) + if σ.done i = true then 0 else 1)

end Spread

section SpreadRun
variable {w : MatterInstance} {r : Silbot.Run (Fin w.n)} {t : Hue}

/-- The run of the repaired algorithm. -/
noncomputable abbrev Sq (w : MatterInstance) (r : Silbot.Run (Fin w.n)) (s : ℕ) : CState (Fin w.n) 23 :=
  St majorityKind (qtmc repaired) w r s

/-- One step in the last phase. -/
theorem spread_step (hr : Adm majorityKind (qtmc repaired) w r) {s : ℕ} (h : Spread (Sq w r s) t) :
    Spread (Sq w r (s + 1)) t ∧ (∀ i, hc (Sq w r s) i = t → hc (Sq w r (s + 1)) i = t) ∧
    (∀ i, ((Sq w r (s + 1)).shape i).head = ((Sq w r s).shape i).head) ∧
    ((Same majorityKind (qtmc repaired) w r s ∧ left (Sq w r (s + 1)) t ≤ left (Sq w r s) t) ∨
      left (Sq w r (s + 1)) t < left (Sq w r s) t) := by
  have key : ∀ j, ((Sq w r (s + 1)).shape j).head = ((Sq w r s).shape j).head ∧
      ((hc (Sq w r (s + 1)) j = hc (Sq w r s) j ∧ ((Sq w r (s + 1)).shape j).tail = ((Sq w r s).shape j).tail) ∨
        (hc (Sq w r (s + 1)) j = t ∧ ((Sq w r (s + 1)).shape j).tail = none)) ∧
      ((Sq w r (s + 1)).done j = true → (Sq w r s).done j = true ∨ AllT (Sq w r s) t j) ∧
      (∀ p, (Sq w r (s + 1)).pending j = some p → PendT (Sq w r s) t j p) ∧
      (Kept majorityKind (qtmc repaired) w r s j ∨
        ((if hc (Sq w r (s + 1)) j = t then 0 else 1) + if (Sq w r (s + 1)).done j = true then 0 else 1) <
          (if hc (Sq w r s) j = t then 0 else 1) + if (Sq w r s).done j = true then 0 else 1) := by
    intro j
    have hk : Kept majorityKind (qtmc repaired) w r s j → ((Sq w r (s + 1)).shape j).head = ((Sq w r s).shape j).head ∧
        ((hc (Sq w r (s + 1)) j = hc (Sq w r s) j ∧ ((Sq w r (s + 1)).shape j).tail = ((Sq w r s).shape j).tail) ∨
          (hc (Sq w r (s + 1)) j = t ∧ ((Sq w r (s + 1)).shape j).tail = none)) ∧
        ((Sq w r (s + 1)).done j = true → (Sq w r s).done j = true ∨ AllT (Sq w r s) t j) := fun hk =>
      ⟨by rw [hk.1], Or.inl ⟨congrArg hueOf hk.2.1, by rw [hk.1]⟩, fun h => Or.inl (hk.2.2 ▸ h)⟩
    rcases step_cases hr s j with ⟨-, -, h1, h2⟩ | ⟨-, -, h1, h2⟩ | ⟨-, p, h1, h2, h3⟩
    · obtain ⟨a1, a2, a3⟩ := hk h1
      exact ⟨a1, a2, a3, fun p hp => h.pend j p (h2 ▸ hp), Or.inl h1⟩
    · obtain ⟨a1, a2, a3⟩ := hk h1
      refine ⟨a1, a2, a3, fun p hp => ?_, Or.inl h1⟩
      rw [h2] at hp; cases hp
      exact (h.pendT r.orient j).1
    · have hpn : ∀ p, (Sq w r (s + 1)).pending j = some p → PendT (Sq w r s) t j p := fun p hp => by
        rw [h2] at hp; cases hp
      rcases h3 with ⟨-, h3⟩ | ⟨x, h3, h4, h5, h6⟩
      · obtain ⟨a1, a2, a3⟩ := hk h3
        exact ⟨a1, a2, a3, hpn, Or.inl h3⟩
      · have hst : nextShape (Sq w r s).shape j (.stay : Mv Node) = some ((Sq w r s).shape j) := by
          unfold nextShape
          cases hy : ((Sq w r s).shape j).tail with
          | none => rfl
          | some y =>
            obtain ⟨k, hk, -⟩ := h.aim j y hy
            exact congrArg some (ite_eq_left ⟨k, hk⟩)
        rcases h.pend j p h1 with rfl | ⟨rfl, hte⟩ | rfl | ⟨rfl, hA⟩
        · rw [hst] at h3; cases h3
          have : Kept majorityKind (qtmc repaired) w r s j := ⟨h4, h5, by rw [h6, Bool.or_false]⟩
          obtain ⟨a1, a2, a3⟩ := hk this
          exact ⟨a1, a2, a3, hpn, Or.inl this⟩
        · rw [hst] at h3; cases h3
          have hct : hc (Sq w r (s + 1)) j = t := (congrArg hueOf h5).trans (hueOf_enc t)
          have hd : (Sq w r (s + 1)).done j = (Sq w r s).done j := h6.trans (Bool.or_false _)
          refine ⟨by rw [h4], Or.inr ⟨hct, by rw [h4]; exact hte⟩, fun e => Or.inl (hd ▸ e), hpn, ?_⟩
          by_cases e : hc (Sq w r s) j = t
          · exact Or.inl ⟨h4, h5.trans (by rw [← e]; exact enc_hueOf _), hd⟩
          · right; rw [ite_eq_left hct, ite_eq_right e, hd]; omega
        · have hx : x = ⟨((Sq w r s).shape j).head, none⟩ := by
            unfold nextShape at h3
            cases hy : ((Sq w r s).shape j).tail with
            | none =>
              rw [hy] at h3; cases h3
              cases hz : (Sq w r s).shape j with
              | mk a b => rw [hz] at hy; cases hy; rfl
            | some y => rw [hy] at h3; cases h3; rfl
          have hct : hc (Sq w r (s + 1)) j = t := (congrArg hueOf h5).trans (hueOf_enc t)
          have hd : (Sq w r (s + 1)).done j = (Sq w r s).done j := h6.trans (Bool.or_false _)
          refine ⟨by rw [h4, hx], Or.inr ⟨hct, by rw [h4, hx]⟩, fun e => Or.inl (hd ▸ e), hpn, ?_⟩
          by_cases e : hc (Sq w r s) j = t
          · refine Or.inl ⟨?_, h5.trans (by rw [← e]; exact enc_hueOf _), hd⟩
            rw [h4, hx]
            have := h.cont e
            cases hz : (Sq w r s).shape j with
            | mk a b => rw [hz] at this; cases this; rfl
          · right; rw [ite_eq_left hct, ite_eq_right e, hd]; omega
        · rw [hst] at h3; cases h3
          have hd : (Sq w r (s + 1)).done j = true := h6.trans (Bool.or_true _)
          have hcc : hc (Sq w r (s + 1)) j = hc (Sq w r s) j := congrArg hueOf h5
          refine ⟨by rw [h4], Or.inl ⟨hcc, by rw [h4]⟩, fun _ => Or.inr hA, hpn, ?_⟩
          by_cases e : (Sq w r s).done j = true
          · exact Or.inl ⟨h4, h5, hd.trans e.symm⟩
          · right; rw [hcc, ite_eq_left hd, ite_eq_right e]; omega
  have hle : ∀ j, ((if hc (Sq w r (s + 1)) j = t then 0 else 1) + if (Sq w r (s + 1)).done j = true then 0 else 1) ≤
      (if hc (Sq w r s) j = t then 0 else 1) + if (Sq w r s).done j = true then 0 else 1 := by
    intro j
    rcases (key j).2.2.2.2 with h1 | h1
    · rw [show hc (Sq w r (s + 1)) j = hc (Sq w r s) j from congrArg hueOf h1.2.1, h1.2.2]
    · exact h1.le
  refine ⟨h.next (fun j => (key j).1) (fun j => (key j).2.1) (fun j => (key j).2.2.1) (fun j => (key j).2.2.2.1),
    fun i e => ?_, fun j => (key j).1, ?_⟩
  · rcases (key i).2.1 with h1 | h1
    · exact h1.1.trans e
    · exact h1.1
  · by_cases hS : Same majorityKind (qtmc repaired) w r s
    · exact Or.inl ⟨hS, Finset.sum_le_sum fun j _ => hle j⟩
    · right
      unfold Same at hS
      push Not at hS
      obtain ⟨j, hj⟩ := hS
      exact Finset.sum_lt_sum (fun j _ => hle j) ⟨j, Finset.mem_univ j, (key j).2.2.2.2.resolve_left hj⟩

/-- A property that holds for some particles and not for all changes along an edge. -/
theorem crossing' (hw : CAdmits w) {P : Fin w.n → Prop} {i j : Fin w.n} (hi : P i) (hj : ¬ P j) :
    ∃ a b, P a ∧ ¬ P b ∧ lattice.Adj (w.init a).head (w.init b).head := by
  have hinj : ∀ a b, (w.init a).head = (w.init b).head → a = b := fun a b e => by
    by_contra hab; exact (hw.2.1.2 a b hab).1 e
  have hocc : ∀ a, (w.init a).head ∈ w.occupied := fun a => ⟨a, Amp.mem_occupied_head _⟩
  by_contra hno
  push Not at hno
  have := sf_closed hw.2.2.2.1 (K := {x | ∃ a, (w.init a).head = x ∧ P a}) (hocc i) ⟨i, rfl, hi⟩ (by
      rintro x y - ⟨b, hb⟩ ⟨a, rfl, ha⟩ hxy
      rw [Amp.occupied_of_contracted _ (hw.2.2.1 b), Finset.mem_singleton] at hb
      subst hb
      refine ⟨b, rfl, ?_⟩
      by_contra hb
      exact hno a b ha hb hxy)
  obtain ⟨a, h1, h2⟩ := this (hocc j)
  rw [hinj _ _ h1] at h2
  exact hj h2

/-- While not all have declared, some decision is effective. -/
theorem spread_act (hw : CAdmits w) {s : ℕ} (h : Spread (Sq w r s) t)
    (hh : ∀ i, ((Sq w r s).shape i).head = (w.init i).head) (hd : ¬ ∀ i, (Sq w r s).done i = true) :
    ∃ i, Effective (Sq w r s) i (ch majorityKind (qtmc repaired) w r s i) := by
  have hne : ∀ i, PendT (Sq w r s) t i (ch majorityKind (qtmc repaired) w r s i) →
      ∃ x, nextShape (Sq w r s).shape i (ch majorityKind (qtmc repaired) w r s i).mv = some x := by
    intro i hp
    have : ∀ m : Mv Node, m = .stay ∨ m = .back → ∃ x, nextShape (Sq w r s).shape i m = some x := by
      intro m hm
      unfold nextShape
      cases ((Sq w r s).shape i).tail <;> rcases hm with rfl | rfl <;> exact ⟨_, rfl⟩
    rcases hp with h1 | ⟨h1, -⟩ | h1 | ⟨h1, -⟩ <;> rw [h1] <;> exact this _ (by simp)
  by_cases hT : ∀ i, hc (Sq w r s) i = t
  · push Not at hd
    obtain ⟨i, hi⟩ := hd
    obtain ⟨h1, h2, -⟩ := h.pendT r.orient i
    obtain ⟨x, hx⟩ := hne i h1
    refine ⟨i, x, hx, fun h3 => hi ?_⟩
    have h4 := h3.2.2
    rw [show ch majorityKind (qtmc repaired) w r s i = _ from h2 (hT i) ⟨hT i, fun j _ => hT j⟩] at h4
    rw [← h4]; exact Bool.or_true _
  · push Not at hT
    obtain ⟨j, hj⟩ := hT
    obtain ⟨i, hi⟩ := h.ex
    obtain ⟨a, b, ha, hb, hab⟩ := crossing' hw (P := fun k => hc (Sq w r s) k = t) hi hj
    obtain ⟨h1, -, h2⟩ := h.pendT r.orient b
    obtain ⟨x, hx⟩ := hne b h1
    refine ⟨b, x, hx, fun h3 => hb ?_⟩
    have h4 := h3.2.1
    rw [show (ch majorityKind (qtmc repaired) w r s b).recolour = _ from h2 hb ⟨a, by rw [hh, hh]; exact hab.symm, ha⟩] at h4
    unfold hc
    rw [← h4]; exact hueOf_enc t

/-- **The last phase** (P9): from a configuration in which the verdict has appeared, everything stays quiet
around a particle that has declared, and all have declared within `2 n + 1` more epochs. -/
theorem spread_ends (hw : CAdmits w) (hr : Adm majorityKind (qtmc repaired) w r) {t0 k0 u0 : ℕ}
    (h : Spread (Sq w r t0) t) (hh : ∀ i, ((Sq w r t0).shape i).head = (w.init i).head) (h0 : t0 ≤ u0)
    (hu : Epochs r k0 u0) :
    (∀ s i, t0 ≤ s → (Sq w r s).done i = true → ∀ j, (j = i ∨ Nbr (Sq w r s).shape i j) → ∀ u ≥ s,
      (Sq w r u).shape j = (Sq w r s).shape j ∧ (Sq w r u).colour j = (Sq w r s).colour j) ∧
    ∃ s, t0 ≤ s ∧ (∀ i, (Sq w r s).done i = true ∧ ((Sq w r s).shape i).contracted ∧ hc (Sq w r s) i = t) ∧
      ∃ k ≤ k0 + 2 * w.n + 1, ∃ u ≥ s, Epochs r k u := by
  have all : ∀ m, Spread (Sq w r (t0 + m)) t ∧ (∀ i, ((Sq w r (t0 + m)).shape i).head = (w.init i).head) := by
    intro m
    induction m with
    | zero => exact ⟨h, hh⟩
    | succ m ih =>
      obtain ⟨h1, -, h2, -⟩ := spread_step hr ih.1
      exact ⟨h1, fun i => (h2 i).trans (ih.2 i)⟩
  have all' : ∀ s, t0 ≤ s → Spread (Sq w r s) t ∧ (∀ i, ((Sq w r s).shape i).head = (w.init i).head) := by
    intro s hs; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs; exact all m
  have keep : ∀ s, t0 ≤ s → ∀ i, hc (Sq w r s) i = t → ∀ u ≥ s, hc (Sq w r u) i = t := by
    intro s hs i e u hu
    induction u, hu using Nat.le_induction with
    | base => exact e
    | succ u hu ih => exact (spread_step hr (all' u (by omega)).1).2.1 i ih
  constructor
  · intro s i hs hd j hj u hu
    have hs' := all' s hs
    have hA := hs'.1.done i hd
    have e : hc (Sq w r s) j = t := by
      rcases hj with rfl | hj
      · exact hA.1
      · exact hA.2 j hj.2
    have e' := keep s hs j e u hu
    have hu' := all' u (by omega)
    constructor
    · have a1 := hs'.1.cont e; have a2 := hu'.1.cont e'
      have a3 := (hu'.2 j).trans (hs'.2 j).symm
      cases h1 : (Sq w r u).shape j; cases h2 : (Sq w r s).shape j
      rw [h1, h2] at a3; rw [h1] at a2; rw [h2] at a1
      cases a1; cases a2; cases a3; rfl
    · exact (enc_hueOf _).symm.trans ((congrArg enc (e'.trans e.symm)).trans (enc_hueOf _))
  · obtain ⟨s, h1, h2, k, h3, h4⟩ := reaches hr (P := fun s => ∀ i, (Sq w r s).done i = true)
      (fun s => left (Sq w r s) t) h0 hu (fun s hs _ => Or.inr (spread_step hr (all' s hs).1).2.2.2)
      (fun s hs hP => spread_act hw (all' s hs).1 (all' s hs).2 hP)
    have hl : left (Sq w r t0) t ≤ 2 * w.n := by
      unfold left
      refine (Finset.sum_le_card_nsmul _ _ 2 fun i _ => ?_).trans (by simp [mul_comm])
      split <;> split <;> omega
    refine ⟨s, h1, fun i => ?_, k, by omega, h4⟩
    have := (all' s h1).1
    have hA := (this.done i (h2 i)).1
    exact ⟨h2 i, this.cont hA, hA⟩

end SpreadRun

end MobilityMatters.Survey.ConsensusAmoebots.Qtmc

namespace MobilityMatters.Survey.ConsensusAmoebots.Qtmc

open MobilityMatters MobilityMatters.Matter Formalization
open MobilityMatters.Assemble.Matter MobilityMatters.Assemble.Matter.Silbot
open Survey.LeaderElectionAmoebots.SilbotLesc
open scoped Classical

section Starts
variable {n : ℕ} {G : Geo (Fin n)} {σ σ' : CState (Fin n) 23} {i : Fin n}

/-- **The first leader decides.** -/
theorem spread_starts (hF : Fit G σ) (hG : G.Good (abs G σ)) {t : Hue} (h : G.Final (abs G σ) t) (hr : G.par i = none)
    (hs : ∀ j, σ'.shape j = σ.shape j) (hci : σ'.colour i = enc t) (hcj : ∀ j, j ≠ i → σ'.colour j = σ.colour j)
    (hp : ∀ j p, σ'.pending j = some p → Pend G σ j p) (hd : ∀ j, σ'.done j = false) : Spread σ' t := by
  have hti : hc σ' i = t := (congrArg hueOf hci).trans (hueOf_enc t)
  have hct : ∀ j, j ≠ i → hc σ' j = (abs G σ).col j := fun j hj => congrArg hueOf (hcj j hj)
  have hrt : ∀ x, G.par x = none → (σ.shape x).tail = none := fun x hx => root_tail hF hx (h.ptr x)
  have hne : ∀ v f, G.par v = some f → v ≠ i := by rintro v f hv rfl; rw [hr] at hv; cases hv
  refine ⟨?_, ⟨fun a b e => hF.snd.inj a b (by rwa [hs, hs] at e), fun j y e => ?_⟩, ⟨i, hti⟩, fun v y e => ?_, fun v => ?_,
    fun j p e => ?_, fun j e => ?_⟩
  · rcases h.dec with ⟨b, rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
  · rw [hs] at e ⊢; exact hF.snd.adj j y e
  · rw [hs] at e
    cases hv : G.par v with
    | none => rw [hrt v hv] at e; cases e
    | some f =>
      cases hf : G.par f with
      | none => rw [kid_tail hv hf (h.quiet.out v)] at e; cases e
      | some g =>
        refine ⟨f, by rw [hs]; exact Option.some.inj ((hF.pf v f g hv hf).symm.trans e), Or.inr ?_⟩
        rw [hct f (hne f g hf)]; exact h.quiet.fin f g hf
  · by_cases hv : v = i
    · subst hv; exact Or.inl ⟨hti, by rw [hs]; exact hrt v hr⟩
    · right
      cases hpv : G.par v with
      | some f => left; rw [hct v hv]; exact h.quiet.fin v f hpv
      | none =>
        right
        refine ⟨?_, ?_, by rw [hs]; exact hrt v hpv, i, by rw [hs, hs]; exact hF.rr v i hpv hr hv, hti⟩
        · rw [hct v hv]
          rcases h.dec with ⟨b, -, -, h1⟩ | ⟨-, h1⟩
          · rcases h1 v hpv with h2 | h2 <;> rw [h2] <;> rfl
          · rw [h1 v hpv]; rfl
        · rw [hct v hv]; exact h.quiet.le v hpv
  · obtain ⟨ε, h1, rfl, -⟩ := hp j p e
    cases h1 with
    | nop => exact Or.inl rfl
    | ok h2 => exact absurd h2 (final_no_ok hG h)
    | void x a b hr hp hx hu => rw [h.ptr] at hp; cases hp
    | stuck y a b ht hr hy hu => rw [h.quiet.out] at hy; cases hy
    | fin t' hr' h2 =>
      obtain rfl := final_unique h h2
      exact Or.inr (Or.inl ⟨rfl, by rw [hs]; exact hrt j hr'⟩)
  · rw [hd] at e; cases e

end Starts

end MobilityMatters.Survey.ConsensusAmoebots.Qtmc

namespace MobilityMatters.Survey.ConsensusAmoebots.Qtmc

open MobilityMatters MobilityMatters.Matter Formalization
open MobilityMatters.Assemble.Matter MobilityMatters.Assemble.Matter.Silbot
open Survey.LeaderElectionAmoebots.SilbotLesc
open scoped Classical

/-! ## The subtree and leader phases of a run -/

section Phase
variable {w : MatterInstance} {r : Silbot.Run (Fin w.n)} {G : Geo (Fin w.n)}

/-- The invariant of the subtree and leader phases of a run. -/
structure Live (w : MatterInstance) (r : Silbot.Run (Fin w.n)) (G : Geo (Fin w.n)) (s : ℕ) : Prop where
  fit : Fit G (Sq w r s)
  good : G.Good (abs G (Sq w r s))
  pend : ∀ i p, (Sq w r s).pending i = some p → Pend G (Sq w r s) i p
  pos : ∀ i, ((Sq w r s).shape i).head = (w.init i).head

/-- The step in which `i` carries out `p`: the new configuration. -/
theorem same_state {s : ℕ} (h : Same majorityKind (qtmc repaired) w r s) :
    (Sq w r (s + 1)).shape = (Sq w r s).shape ∧ (Sq w r (s + 1)).colour = (Sq w r s).colour ∧
      (Sq w r (s + 1)).done = (Sq w r s).done :=
  ⟨funext fun i => (h i).1, funext fun i => (h i).2.1, funext fun i => (h i).2.2⟩

theorem abs_congr {n : ℕ} {G : Geo (Fin n)} {σ σ' : CState (Fin n) 23} (h1 : σ'.shape = σ.shape)
    (h2 : σ'.colour = σ.colour) : abs G σ' = abs G σ := by
  cases σ; cases σ'; cases h1; cases h2; rfl

theorem Fit.congr {n : ℕ} {G : Geo (Fin n)} {σ σ' : CState (Fin n) 23} (hF : Fit G σ) (h1 : σ'.shape = σ.shape)
    (h2 : σ'.colour = σ.colour) : Fit G σ' := by
  cases σ; cases σ'; cases h1; cases h2
  exact ⟨⟨hF.snd.inj, hF.snd.adj⟩, hF.rt, hF.rr, hF.af, hF.pf, hF.kt, hF.cw, hF.ord, hF.nle⟩

theorem Pend.congr {n : ℕ} {G : Geo (Fin n)} {σ σ' : CState (Fin n) 23} {i : Fin n} {p : Act 23 Node}
    (hp : Pend G σ i p) (h1 : σ'.shape = σ.shape) (h2 : σ'.colour = σ.colour) : Pend G σ' i p := by
  obtain ⟨δ, a, b, c⟩ := hp
  refine ⟨δ, by rw [abs_congr h1 h2]; exact a, ?_, ?_⟩
  · unfold denote; rw [h1]; exact b
  · rw [h1, h2]; exact c

/-- **One step of the subtree and leader phases.** -/
theorem live_step (hV : ViewsAreTrees) (hr : Adm majorityKind (qtmc repaired) w r) {s : ℕ} (h : Live w r G s)
    (hd : ∀ i, (Sq w r s).done i = false) :
    ((∀ i, (Sq w r (s + 1)).done i = false) ∧ ((Live w r G (s + 1) ∧
      ((Same majorityKind (qtmc repaired) w r s ∧ abs G (Sq w r (s + 1)) = abs G (Sq w r s)) ∨
        ∃ i δ, G.Ok (abs G (Sq w r s)) i δ ∧ abs G (Sq w r (s + 1)) = (abs G (Sq w r s)).exec i δ)) ∨
    ∃ t, G.Final (abs G (Sq w r s)) t ∧ Spread (Sq w r (s + 1)) t ∧
      ∀ i, ((Sq w r (s + 1)).shape i).head = (w.init i).head)) := by
  obtain ⟨hF, hG, hP, hpos⟩ := h
  -- nothing changes, and the pending decisions are good
  have still : Same majorityKind (qtmc repaired) w r s →
      (∀ i p, (Sq w r (s + 1)).pending i = some p → Pend G (Sq w r s) i p) →
      (∀ i, (Sq w r (s + 1)).done i = false) ∧ Live w r G (s + 1) ∧ abs G (Sq w r (s + 1)) = abs G (Sq w r s) := by
    intro hS hp
    obtain ⟨h1, h2, h3⟩ := same_state hS
    refine ⟨fun i => by rw [h3]; exact hd i, ⟨hF.congr h1 h2, by rw [abs_congr h1 h2]; exact hG,
      fun i p e => (hp i p e).congr h1 h2, fun i => by rw [h1]; exact hpos i⟩, abs_congr h1 h2⟩
  cases hev : r.ev s with
  | idle =>
    have hk : ∀ i, Kept majorityKind (qtmc repaired) w r s i ∧ (Sq w r (s + 1)).pending i = (Sq w r s).pending i := by
      intro i
      rcases step_cases hr s i with ⟨-, -, h1, h2⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
      · exact ⟨h1, h2⟩
      · rw [hev] at h1; cases h1
      · rw [hev] at h1; cases h1
    obtain ⟨a1, a2, a3⟩ := still (fun i => (hk i).1) fun i p e => hP i p ((hk i).2 ▸ e)
    exact ⟨a1, Or.inl ⟨a2, Or.inl ⟨fun i => (hk i).1, a3⟩⟩⟩
  | look u =>
    have hk : ∀ i, Kept majorityKind (qtmc repaired) w r s i ∧
        ∀ p, (Sq w r (s + 1)).pending i = some p → Pend G (Sq w r s) i p := by
      intro i
      rcases step_cases hr s i with ⟨-, -, h1, h2⟩ | ⟨-, -, h1, h2⟩ | ⟨h1, -⟩
      · exact ⟨h1, fun p e => hP i p (h2 ▸ e)⟩
      · refine ⟨h1, fun p e => ?_⟩
        rw [h2] at e; cases e
        exact (hV _ G _ r.orient hr.1 hF hG).1 i
      · rw [hev] at h1; cases h1
    obtain ⟨a1, a2, a3⟩ := still (fun i => (hk i).1) fun i => (hk i).2
    exact ⟨a1, Or.inl ⟨a2, Or.inl ⟨fun i => (hk i).1, a3⟩⟩⟩
  | move u =>
    have hoth : ∀ j, j ≠ u → Kept majorityKind (qtmc repaired) w r s j ∧
        (Sq w r (s + 1)).pending j = (Sq w r s).pending j := by
      intro j hj
      rcases step_cases hr s j with ⟨-, -, h1, h2⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
      · exact ⟨h1, h2⟩
      · rw [hev] at h1; cases h1
      · rw [hev] at h1; cases h1; exact absurd rfl hj
    rcases step_cases hr s u with ⟨-, h1, -⟩ | ⟨h1, -⟩ | ⟨-, p, h1, h2, h3⟩
    · exact absurd hev h1
    · rw [hev] at h1; cases h1
    have hpend' : ∀ i p, (Sq w r (s + 1)).pending i = some p → i ≠ u ∧ Pend G (Sq w r s) i p := by
      intro i p e
      have hi : i ≠ u := by rintro rfl; rw [h2] at e; cases e
      exact ⟨hi, hP i p ((hoth i hi).2 ▸ e)⟩
    -- the mover changes nothing
    have quiet : Kept majorityKind (qtmc repaired) w r s u → (∀ i, (Sq w r (s + 1)).done i = false) ∧ ((Live w r G (s + 1) ∧
      ((Same majorityKind (qtmc repaired) w r s ∧ abs G (Sq w r (s + 1)) = abs G (Sq w r s)) ∨
        ∃ i δ, G.Ok (abs G (Sq w r s)) i δ ∧ abs G (Sq w r (s + 1)) = (abs G (Sq w r s)).exec i δ)) ∨
      ∃ t, G.Final (abs G (Sq w r s)) t ∧ Spread (Sq w r (s + 1)) t ∧
        ∀ i, ((Sq w r (s + 1)).shape i).head = (w.init i).head) := by
      intro hk
      have hS : Same majorityKind (qtmc repaired) w r s := fun i => by
        by_cases hi : i = u
        · rw [hi]; exact hk
        · exact (hoth i hi).1
      obtain ⟨a1, a2, a3⟩ := still hS fun i p e => (hpend' i p e).2
      exact ⟨a1, Or.inl ⟨a2, Or.inl ⟨hS, a3⟩⟩⟩
    obtain ⟨δ, hδ, rfl, hb⟩ := hP u p h1
    have hdone : ∀ x, nextShape (Sq w r s).shape u (denote (Sq w r s) δ).mv = some x →
        ((Sq w r (s + 1)).shape u = x ∧ (Sq w r (s + 1)).colour u =
          (δ.re.map enc).getD ((Sq w r s).colour u) ∧ (Sq w r (s + 1)).done u = false) := by
      intro x hx
      rcases h3 with ⟨h3, -⟩ | ⟨x', h3, h4, h5, h6⟩
      · rw [hx] at h3; cases h3
      · rw [hx] at h3; cases h3
        exact ⟨h4, h5, by rw [h6, hd u]; rfl⟩
    have hdn : (Sq w r (s + 1)).done u = false → ∀ i, (Sq w r (s + 1)).done i = false := fun h i => by
      by_cases hi : i = u
      · rw [hi]; exact h
      · rw [(hoth i hi).1.2.2]; exact hd i
    by_cases hok : G.Ok (abs G (Sq w r s)) u δ
    · obtain ⟨a1, a2, a3⟩ := hdone _ (ok_next hF hok)
      have hD : Done (Sq w r s) (Sq w r (s + 1)) u δ := by
        constructor
        · intro j; by_cases hj : j = u
          · rw [ite_eq_left hj, hj]; exact a1
          · rw [ite_eq_right hj]; exact (hoth j hj).1.1
        · intro j; by_cases hj : j = u
          · rw [ite_eq_left hj, hj]; exact a2
          · rw [ite_eq_right hj]; exact (hoth j hj).1.2.1
      have hF' := hD.fit hF hok hb
      have he := hD.abs_eq hF hF'.snd hok
      exact ⟨hdn a3, Or.inl ⟨⟨hF', by rw [he]; exact hG.step hok,
        fun i p e => hD.pend hF hF' hG hok (hpend' i p e).1 (hpend' i p e).2, fun i => (hD.head i).trans (hpos i)⟩,
        Or.inr ⟨u, δ, hok, he⟩⟩⟩
    by_cases hfin : ∃ t, G.par u = none ∧ G.Final (abs G (Sq w r s)) t ∧ δ = ⟨some t, .stay⟩
    · obtain ⟨t, hru, ht, rfl⟩ := hfin
      obtain ⟨a1, a2, a3⟩ := hdone _ (next_stay hF u)
      have hs' : ∀ j, (Sq w r (s + 1)).shape j = (Sq w r s).shape j := fun j => by
        by_cases hj : j = u
        · rw [hj]; exact a1
        · exact (hoth j hj).1.1
      refine ⟨hdn a3, Or.inr ⟨t, ht, spread_starts hF hG ht hru hs' a2 (fun j hj => (hoth j hj).1.2.1)
        (fun j p e => (hpend' j p e).2) (hdn a3), fun i => by rw [hs']; exact hpos i⟩⟩
    · refine quiet ?_
      rcases idle_next hF hG hδ hok hfin with h4 | ⟨h4, h5⟩
      · rcases h3 with ⟨-, h3⟩ | ⟨x, h3, -⟩
        · exact h3
        · exact absurd (h4.symm.trans h3) (by simp)
      · obtain ⟨a1, a2, a3⟩ := hdone _ h4
        exact ⟨a1, by rw [show (St majorityKind (qtmc repaired) w r (s + 1)).colour u = _ from a2, h5]; rfl,
          (show (St majorityKind (qtmc repaired) w r (s + 1)).done u = _ from a3).trans (hd u).symm⟩

/-- **Somebody has an effective decision** in the subtree and leader phases. -/
theorem live_act (hV : ViewsAreTrees) (hr : Adm majorityKind (qtmc repaired) w r) {D : ℕ} (hD : ∀ v, G.depth v ≤ D)
    {s : ℕ} (h : Live w r G s) :
    ∃ i, Effective (Sq w r s) i (ch majorityKind (qtmc repaired) w r s i) := by
  obtain ⟨-, h2, h3⟩ := hV _ G _ r.orient hr.1 h.fit h.good
  rcases progress hD h.good with ⟨t, ht⟩ | ⟨u, hu⟩
  · obtain ⟨i, hi⟩ := h3 t ht
    refine ⟨i, (Sq w r s).shape i, ?_, fun hx => ?_⟩
    · rw [show ch majorityKind (qtmc repaired) w r s i = _ from hi]; exact next_stay h.fit i
    · have h4 := hx.2.1
      rw [show ch majorityKind (qtmc repaired) w r s i = _ from hi] at h4
      have h5 : hueOf ((Sq w r s).colour i) = t := by rw [← h4]; exact hueOf_enc t
      have hT : t.isT = true := by rcases ht.dec with ⟨b, rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
      have h6 : ((abs G (Sq w r s)).col i).isT = false := by
        cases hp : G.par i with
        | none =>
          rcases ht.dec with ⟨b, -, -, h7⟩ | ⟨-, h7⟩
          · rcases h7 i hp with h8 | h8 <;> rw [h8] <;> rfl
          · rw [h7 i hp]; rfl
        | some f =>
          have := ht.quiet.fin i f hp
          cases hc : (abs G (Sq w r s)).col i <;> rw [hc] at this <;> first | rfl | cases this
      rw [abs_col, h5, hT] at h6; cases h6
  · obtain ⟨δ, ho, hc⟩ := h2 u hu
    refine ⟨u, _, by rw [show ch majorityKind (qtmc repaired) w r s u = _ from hc]; exact ok_next h.fit ho, fun hx => ?_⟩
    rw [show ch majorityKind (qtmc repaired) w r s u = _ from hc] at hx
    have hD' : Done (Sq w r s) (Sq w r s) u δ := by
      constructor
      · intro j; by_cases hj : j = u
        · rw [ite_eq_left hj, hj]; exact hx.1.symm
        · rw [ite_eq_right hj]
      · intro j; by_cases hj : j = u
        · rw [ite_eq_left hj, hj]; exact hx.2.1.symm
        · rw [ite_eq_right hj]
    have h4 := pot_ok hD h.good ho
    rw [← hD'.abs_eq h.fit h.fit.snd ho] at h4
    exact absurd h4 (lt_irrefl _)

end Phase

/-! ## The start of the subtree phase -/

section Start
variable {w : MatterInstance} {G : Geo (Fin w.n)} {σ : CState (Fin w.n) 23}

theorem ready_good (h : Ready w G σ) : G.Good (abs G σ) := by
  have hc : ∀ v, (abs G σ).col v = if G.par v = none then .le (w.colour v) else .c (w.colour v) := h.col
  have h1 : ∀ v, G.par v = none → (abs G σ).col v = .le (w.colour v) := fun v e => (hc v).trans (ite_eq_left e)
  have h2 : ∀ v f, G.par v = some f → (abs G σ).col v = .c (w.colour v) := fun v f e =>
    (hc v).trans (ite_eq_right (by rw [e]; simp))
  have h3 : ∀ v, (abs G σ).col v = .le (w.colour v) ∨ (abs G σ).col v = .c (w.colour v) := fun v => by
    rw [hc]; split <;> simp
  have hp : ∀ x, (abs G σ).ptr x = none := by
    intro x
    cases e : (abs G σ).ptr x with
    | none => rfl
    | some q =>
      have := (ptr_iff h.fit.snd).1 e
      rw [h.cont x this.1] at this; cases this.2
  refine ⟨⟨fun v f e => by rw [h2 v f e]; rfl, fun v b e => ?_, fun v f _ e => ?_, fun v f _ e => ?_, fun v f g hv _ _ e => ?_⟩,
    fun v f hv _ => ?_, fun v f _ => hp v, fun x hx => Or.inl (by rw [h1 x hx]; rfl),
    fun v f hv _ _ => Or.inr (by rw [h2 v f hv]; rfl), fun v e => ?_, fun v b e => ?_, fun x hx _ => ?_, fun x q e => ?_,
    fun x q e => ?_, fun x hx e => ?_, fun v e => ?_⟩
  · rcases h3 v with h | h <;> rw [h] at e <;> cases e
  · rcases h3 v with h | h <;> rw [h] at e <;> cases e
  · rcases h3 v with h | h <;> rw [h] at e <;> cases e
  · rw [h2 v f hv] at e; cases e
  · rw [h2 v f hv]; exact legal_ord _ rfl
  · rcases h3 v with h | h <;> rw [h] at e <;> cases e
  · rcases h3 v with h | h <;> rw [h] at e <;> cases e
  · rw [h1 x hx]; exact ⟨by simp, by simp⟩
  · rw [hp] at e; cases e
  · rw [hp] at e; cases e
  · rw [h1 x hx] at e; cases e
  · obtain ⟨⟨f, h4, h5⟩, -⟩ := out_iff.1 e
    exact ⟨⟨f, h4, h5⟩, by rw [h2 v f h4]; rfl⟩

theorem sum_sgn (w : MatterInstance) : ∑ i, sgn (w.colour i) = (ones w : ℤ) - zeros w := by
  unfold ones zeros
  rw [Finset.card_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases w.colour i <;> simp [sgn]

theorem ready_total (h : Ready w G σ) : G.total (abs G σ) = (ones w : ℤ) - zeros w := by
  rw [← sum_sgn]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : (abs G σ).col i = _ := h.col i
  unfold Geo.wt Geo.svG
  rw [hc]
  split <;> simp [sv, Hue.ic]

/-- The verdict is correct when the sum is right. -/
theorem verdict_ok {t : Hue} {T : ℤ} (hT : T = (ones w : ℤ) - zeros w)
    (h : (∃ b, t = .T b ∧ 0 < sgn b * T) ∨ (t = .Tn ∧ T = 0)) : majorityOk w (verdict t) := by
  subst hT
  unfold majorityOk
  rcases h with ⟨b, rfl, h⟩ | ⟨rfl, h⟩
  · cases b <;> simp only [sgn, Bool.false_eq_true, ite_true, ite_false] at h <;>
      refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro h' <;> first | rfl | omega | cases h'
  · refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro h' <;> first | rfl | omega | cases h'

end Start

/-! ## Theorem 16 for the repaired rule -/

section Main
variable {w : MatterInstance}

/-- The number of epochs. -/
def epochs (n : ℕ) : ℕ := n * (24 * (n + 1) + 49) + 5 * n + 3

theorem run_ends (hw : CAdmits w) {r : Silbot.Run (Fin w.n)}
    (hr : Adm majorityKind (qtmc repaired) w r) :
    QuietAfter (crun (qtmc repaired) true w r) ∧
      ∃ t, DecidedAt majorityKind (qtmc repaired) w (crun (qtmc repaired) true w r t) ∧
        ∃ k ≤ epochs w.n, ∃ u ≥ t, Epochs r k u := by
  obtain ⟨t0, G, hR, hD, hd0, k0, hk0, u0, hu0, hE0⟩ := electionEnds w hw r hr
  have hL0 : Live w r G t0 := ⟨hR.fit, ready_good hR, hR.pend, hR.pos⟩
  -- the first time with a verdict
  let P : ℕ → Prop := fun s => ∃ s' ≤ s, t0 ≤ s' ∧ ∃ t, Spread (Sq w r s') t ∧ majorityOk w (verdict t) ∧
    (∀ i, ((Sq w r s').shape i).head = (w.init i).head) ∧ ∀ u ≤ s', ∀ i, (Sq w r u).done i = false
  let Q : ℕ → Prop := fun s => Live w r G s ∧ G.total (abs G (Sq w r s)) = (ones w : ℤ) - zeros w ∧
    ∀ u ≤ s, ∀ i, (Sq w r u).done i = false
  have hstep : ∀ s, t0 ≤ s → Q s → P (s + 1) ∨ (Q (s + 1) ∧
      ((Same majorityKind (qtmc repaired) w r s ∧ abs G (Sq w r (s + 1)) = abs G (Sq w r s)) ∨
        ∃ i δ, G.Ok (abs G (Sq w r s)) i δ ∧ abs G (Sq w r (s + 1)) = (abs G (Sq w r s)).exec i δ)) := by
    rintro s hs ⟨h1, h2, h3⟩
    obtain ⟨h4, h5⟩ := live_step viewsAreTrees hr h1 (h3 s le_rfl)
    have hdd : ∀ u ≤ s + 1, ∀ i, (Sq w r u).done i = false := by
      intro u hu
      rcases Nat.le_succ_iff.1 hu with h | rfl
      · exact h3 u h
      · exact h4
    rcases h5 with ⟨h5, h6⟩ | ⟨t, h5, h6, h7⟩
    · refine Or.inr ⟨⟨h5, ?_, hdd⟩, h6⟩
      rcases h6 with ⟨-, h6⟩ | ⟨i, δ, h6, h7⟩
      · rw [h6]; exact h2
      · rw [h7, total_ok h1.good h6]; exact h2
    · exact Or.inl ⟨s + 1, le_rfl, by omega, t, h6, verdict_ok h2 (final_total h1.good h5), h7, hdd⟩
  have hPmono : ∀ s, P s → P (s + 1) := fun s ⟨s', h1, h2⟩ => ⟨s', by omega, h2⟩
  have hPQ : ∀ m, P (t0 + m) ∨ Q (t0 + m) := by
    intro m
    induction m with
    | zero => exact Or.inr ⟨hL0, ready_total hR, hd0⟩
    | succ m ih =>
      rcases ih with h | h
      · exact Or.inl (hPmono _ h)
      · exact (hstep _ (by omega) h).imp id And.left
  have hQ : ∀ s, t0 ≤ s → ¬ P s → Q s := by
    intro s hs hP
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs
    exact (hPQ m).resolve_left hP
  have hpos := fun s : ℕ => (pot_bounds hD (abs G (Sq w r s))).1
  obtain ⟨s1, hs1, ⟨s2, h21, h22, t, hS, hok, hh, hdn⟩, k1, hk1, u1, hu1, hE1⟩ :=
    reaches hr (P := P) (fun s => (G.pot w.n (abs G (Sq w r s))).toNat) hu0 hE0 (fun s hs hP => by
      rcases hstep s hs (hQ s hs hP) with h | ⟨-, ⟨h1, h2⟩ | ⟨i, δ, h1, h2⟩⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h1, by simp only [h2]; exact le_rfl⟩)
      · right; right
        have h3 := pot_ok hD (hQ s hs hP).1.good h1
        rw [← h2] at h3
        have h4 := hpos s; have h5 := hpos (s + 1)
        exact (Int.toNat_lt_toNat (h5.trans_lt h3)).2 h3)
      (fun s hs hP => live_act viewsAreTrees hr hD (hQ s hs hP).1)
  obtain ⟨hq, s3, h3, h4, k2, hk2, u2, hu2, hE2⟩ := spread_ends hw hr hS hh (h21.trans hu1) hE1
  refine ⟨fun s i hdi j hj u hu => ?_, s3, ⟨fun i => ⟨(h4 i).1, (h4 i).2.1⟩, enc t, fun i => ?_, ?_⟩, k2, ?_, u2, hu2, hE2⟩
  · refine hq s i ?_ hdi j hj u hu
    by_contra hlt
    exact absurd (hdi.symm.trans (hdn s (by omega) i)) (by simp)
  · exact (enc_hueOf _).symm.trans (congrArg enc (h4 i).2.2)
  · change majorityOk w (verdict (hueOf (enc t))); rw [hueOf_enc]; exact hok
  · have hb := (pot_bounds hD (abs G (Sq w r t0))).2
    rw [Fintype.card_fin] at hb
    have : (G.pot w.n (abs G (Sq w r t0))).toNat ≤ w.n * (24 * (w.n + 1) + 49) := by
      rw [Int.toNat_le]; push_cast; exact hb
    unfold epochs; omega

/-- An admitted run exists on every admitted instance. -/
theorem run_exists (hw : CAdmits w) : ∃ r, Adm majorityKind (qtmc repaired) w r := by
  have hn : 0 < w.n := by have := hw.1; omega
  refine ⟨atomicRun (fun j => ⟨j % w.n, Nat.mod_lt _ hn⟩), atomicRun_adm _ _ w _ (fun _ => rfl) ?_⟩
  intro i t
  refine ⟨w.n * t + i.val, ?_, Fin.ext ?_⟩
  · have := Nat.le_mul_of_pos_left t hn
    omega
  · change (w.n * t + i.val) % w.n = i.val
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]

/-- **Theorem 16 (p. 31), correctness, for the repaired rule**: on every admitted instance it solves majority
consensus and terminates quiescently. Proved by a repaired algorithm of ours; Theorem 16 is false for QTMC as
printed (`qtmc_printed_fails`). -/
theorem repaired_solves (hw : CAdmits w) :
    CSolves majorityKind (qtmc repaired) w :=
  ⟨run_exists hw, fun _ hr => by
    obtain ⟨h1, t, h2, -⟩ := run_ends hw hr
    exact ⟨h1, t, h2⟩⟩

/-- **Time of the repaired rule**: every admitted run has decided within `24 n^2 + 78 n + 3` epochs. -/
theorem repaired_bound (hw : CAdmits w) :
    CBound majorityKind (qtmc repaired) w (epochs w.n) :=
  ⟨run_exists hw, fun _ hr => by
    obtain ⟨-, t, h2, h3⟩ := run_ends hw hr
    exact ⟨t, h2, Or.inr h3⟩⟩

theorem epochs_eq (n : ℕ) : epochs n = 24 * n ^ 2 + 78 * n + 3 := by unfold epochs; ring

theorem repaired_timeBounded (hw : CAdmits w) :
    model_majority.timeBounded (qtmc repaired) w := ⟨_, repaired_bound hw⟩

/-- The time measure of the model. -/
theorem repaired_time (hw : CAdmits w) :
    model_majority.time (qtmc repaired) w ≤ 24 * w.n ^ 2 + 78 * w.n + 3 := by
  have h : ∃ b, CBound majorityKind (qtmc repaired) w b := ⟨_, repaired_bound hw⟩
  change (if h : ∃ b, CBound majorityKind (qtmc repaired) w b then Nat.find h else 0) ≤ _
  rw [dite_eq_left h, ← epochs_eq]
  exact Nat.find_min' h (repaired_bound hw)

theorem pathLengths_bdd (w : MatterInstance) : BddAbove (pathLengths w) := by
  refine ⟨w.n, ?_⟩
  rintro k ⟨u, v, p, hp, rfl⟩
  have := hp.length_lt
  rw [Fintype.card_fin] at this
  exact this.le

/-- The start has an edge. -/
theorem one_path (hw : CAdmits w) : 1 ∈ pathLengths w := by
  have hn := hw.1
  let a : Fin w.n := ⟨0, by omega⟩
  let b : Fin w.n := ⟨1, by omega⟩
  have hinit : ∀ i, (w.init i).tail = none := fun i => hw.2.2.1 i
  have hab : (w.init a).head ≠ (w.init b).head := (hw.2.1.2 a b (by simp [a, b])).1
  by_contra h
  have hocc : ∀ i, (w.init i).head ∈ w.occupied := fun i => ⟨i, Amp.mem_occupied_head _⟩
  have h1 := sf_singleton hw.2.2.2.1 (hocc a) fun y hy hadj => by
    obtain ⟨i, hi⟩ := hy
    rw [Amp.occupied_of_contracted _ (hinit i), Finset.mem_singleton] at hi
    subst hi
    have hai : (startGraph w).Adj a i := hadj
    exact h ⟨a, i, .cons hai .nil, by simp [SimpleGraph.Walk.isPath_def, hai.ne], rfl⟩
  have h2 := hocc b
  rw [h1, Set.mem_singleton_iff] at h2
  exact hab h2.symm

/-- `longest w` is the length of some simple path, and none is longer. -/
theorem longest_spec (hw : CAdmits w) : IsGreatest (pathLengths w) (longest w) :=
  ⟨Nat.sSup_mem ⟨1, one_path hw⟩ (pathLengths_bdd w), fun _ h => le_csSup (pathLengths_bdd w) h⟩

/-- **Theorem 16 (p. 31), time `O(k^2 d)`, for the repaired rule**: at most `64 n^2 d` epochs, with `d` the number of
edges of a longest simple path of the start. `repaired_time` is stronger: it has no factor `d`. -/
theorem repaired_time_k2d (hw : CAdmits w) :
    model_majority.time (qtmc repaired) w ≤ 64 * w.n ^ 2 * longest w := by
  have h1 : 1 ≤ longest w := (longest_spec hw).2 (one_path hw)
  have h2 := repaired_time hw
  have h3 : 2 ≤ w.n := hw.1
  have h4 : 2 * w.n ≤ w.n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ h3
  calc _ ≤ 64 * w.n ^ 2 * 1 := by omega
    _ ≤ _ := Nat.mul_le_mul_left _ h1

/-- **Theorem 16 (p. 31) at one algorithm**, the repaired rule (ours, not the source's): on every admitted instance it
solves the problem with 23 colours and no memory, within a bounded number of epochs, at most `64 n^2 d`. -/
theorem repaired_theorem16 : ∀ w, model_majority.admits (qtmc repaired) w →
    model_majority.Solves (qtmc repaired) w ∧ model_majority.colours (qtmc repaired) = 23 ∧
      model_majority.bits (qtmc repaired) w = 0 ∧ model_majority.timeBounded (qtmc repaired) w ∧
      model_majority.time (qtmc repaired) w ≤ 64 * model_majority.size w ^ 2 * longest w :=
  fun _ hw => ⟨repaired_solves hw, rfl, rfl, repaired_timeBounded hw, repaired_time_k2d hw⟩

/-- `constAlgo`, which always announces 0, fails on two particles of colour `c1`. -/
theorem const_fails : ¬ CSolves majorityKind constAlgo (lineWorld 2 0) := by
  rintro ⟨⟨r, hr⟩, h⟩
  obtain ⟨_, t, _, col, _, hok⟩ := h r hr
  have := hok.2.1.2 (by decide)
  cases this

/-- One admitted instance; the repaired rule solves it and `constAlgo` fails on it. -/
theorem repaired_sanity : model_majority.admits (qtmc repaired) (lineWorld 2 0) ∧
    model_majority.Solves (qtmc repaired) (lineWorld 2 0) ∧ ¬ model_majority.Solves constAlgo (lineWorld 2 0) :=
  ⟨lineWorld_admits 2 0 le_rfl, repaired_solves (lineWorld_admits 2 0 le_rfl), const_fails⟩

/-- **Row `DiLuna2026Consensus_majority_0`** (Theorem 16, p. 31). Proved by a repaired algorithm of ours, with the same
23 colours; Theorem 16 is false for QTMC as printed (`qtmc_printed_fails`). The changes (a) to (f) are listed in the
docstring of this file. The time of the row is `O(n² d)` since 27 Dec 2026 (`repaired_time_k2d`, with the constant 64); `repaired_time` has no factor `d`. -/
theorem obligation_DiLuna2026Consensus_majority_0_at_model :
    Claims.consensus_amoebots.obligation_DiLuna2026Consensus_majority_0
      model_majority model_majority_assumptions longest :=
  ⟨64, qtmc repaired, le_refl 23, ⟨_, lineWorld_admits 2 0 le_rfl⟩, fun w hw =>
    ⟨repaired_solves hw, repaired_timeBounded hw, (repaired_time_k2d hw).trans_eq (Nat.mul_assoc _ _ _)⟩⟩

end Main

end MobilityMatters.Survey.ConsensusAmoebots.Qtmc

