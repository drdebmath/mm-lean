module

public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleCastSlot

@[expose] public section

/-!
# Descending verify gather schedule

| Source | Lean name | Status |
|---|---|---|
| [Chand2026Triangle] §IV | `cast_gather_run` | PROVED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleCastGather

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetupPhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochParts
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleVerifyParts
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleCastSlot

/-- Membership in `castChildren w home dat i` unfolds: `a` is a child of `i` exactly when `castPar (dat a)` gives a port `q` and traversing `q` from `home a` lands at `home i`. -/
private theorem castGather_mem {w : GraphAgentInstance} {k : ℕ}
    {home : Fin k → Fin w.n} {dat : Fin k → EpData w.D} {i a : Fin k} :
    a ∈ castChildren w home dat i ↔
      ∃ q, castPar (dat a) = some q ∧ w.G.nbr (home a) q = home i := by
  simp only [castChildren, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The child set `castChildren w home dat i` is a subset of the finite type `Fin k`, so its cardinality is at most `k`. -/
private theorem castGather_card (w : GraphAgentInstance) {k : ℕ}
    (home : Fin k → Fin w.n) (dat : Fin k → EpData w.D) (i : Fin k) :
    (castChildren w home dat i).card ≤ k := by
  calc
    (castChildren w home dat i).card ≤ (Finset.univ : Finset (Fin k)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = k := by simp

/-- Under injectivity of `home` and the epoch invariant `hinv`, a child `a` of an agent `i` whose `castDepth (dat i)` is `some d` has depth `some (d + 1)`: children sit exactly one level below their parent. -/
private theorem castGather_child_depth {w : GraphAgentInstance} {k d : ℕ}
    {home : Fin k → Fin w.n} {lab : Fin k → ℕ} {dat : Fin k → EpData w.D}
    (hinj : Function.Injective home) (hinv : EpInv w home lab dat) {i a : Fin k}
    (hi : castDepth (dat i) = some d) (ha : a ∈ castChildren w home dat i) :
    castDepth (dat a) = some (d + 1) := by
  obtain ⟨q, hq, hhome⟩ := castGather_mem.mp ha
  rcases hdat : dat a with _ | ⟨L, e, p⟩
  · simp [castPar, hdat] at hq
  · have hp : p = some q := by simpa [castPar, hdat] using hq
    obtain ⟨hr, -, hpar⟩ := hinv a L e p hdat
    obtain ⟨-, b, hb, p', hb'⟩ := hpar q hp
    have hbi : b = i := hinj (hb.trans hhome)
    rw [hbi] at hb'
    have hd : e - 1 = d := by simpa [castDepth, hb'] using hi
    have he : e ≠ 0 := by
      intro hz
      rw [hr.mpr hz] at hp
      cases hp
    have hed : e = d + 1 := by omega
    simp [castDepth, hdat, hed]

/-- Shifting the depth recorded in `dat` by one: the mapped depth `(castDepth dat).map (· + 1)` equals `some (c + 1)` exactly when the unshifted depth is `some c`. -/
private theorem castGather_map_depth {D c : ℕ} {dat : EpData D} :
    (castDepth dat).map (· + 1) = some (c + 1) ↔ castDepth dat = some c := by
  cases h : castDepth dat with
  | none => simp [h]
  | some d =>
    change some (d + 1) = some (c + 1) ↔ some d = some c
    simp only [Option.some.injEq] <;> omega

/-- The Boolean conjunction `(b && decide P)` is `true` exactly when `b` is `true` and the proposition `P` holds. -/
private theorem castGather_and_decide {b : Bool} {P : Prop} [Decidable P] :
    (b && decide P) = true ↔ b = true ∧ P := by
  cases b <;> simp

/-- Progress of the descending gather at cutoff depth `c` with bound `N`: `valid` bounds every `count` by `k`, keeps `ok` false, and requires a true `acc` to come from a true `flag`; `untouched` keeps `acc` equal to `flag` for depths below `c` or at least `N`; `complete` records, for `c ≤ d < N`, that `acc` is true exactly when `flag i` is true and every child in `castChildren w home dat i` has `acc` true, and that `count` is the number of such children. -/
structure CastGatherProgress (w : GraphAgentInstance) {k : ℕ}
    (home : Fin k → Fin w.n) (dat : Fin k → EpData w.D) (flag : Fin k → Bool)
    (N c : ℕ) (s : Fin k → CastState) : Prop where
  valid : ∀ i, (s i).count ≤ k ∧ (s i).ok = false ∧ ((s i).acc = true → flag i = true)
  untouched : ∀ i, (∀ d, castDepth (dat i) = some d → d < c ∨ N ≤ d) →
    (s i).acc = flag i
  complete : ∀ i d, castDepth (dat i) = some d → c ≤ d → d < N →
    ((s i).acc = true ↔ flag i = true ∧
      ∀ a ∈ castChildren w home dat i, (s a).acc = true) ∧
    (s i).count = (castChildren w home dat i).card

/-- One descending step: from `CastGatherProgress` at cutoff `c + 1` (with `c < N`, `home` injective, and `hinv`), updating the state by `castUp w home dat (c + 1) s` gives `CastGatherProgress` at cutoff `c`, folding in the agents at depth `c`. -/
private theorem castGather_advance {w : GraphAgentInstance} {k N c : ℕ}
    {home : Fin k → Fin w.n} {lab : Fin k → ℕ} {dat : Fin k → EpData w.D}
    {flag : Fin k → Bool} {s : Fin k → CastState}
    (hinj : Function.Injective home) (hinv : EpInv w home lab dat) (hc : c < N)
    (hs : CastGatherProgress w home dat flag N (c + 1) s) :
    CastGatherProgress w home dat flag N c (castUp w home dat (c + 1) s) := by
  let s' := castUp w home dat (c + 1) s
  change CastGatherProgress w home dat flag N c s'
  have hsame (i : Fin k) (hi : castDepth (dat i) ≠ some c) : s' i = s i := by
    simp only [s', castUp, if_neg (fun h => hi (castGather_map_depth.mp h))]
  have hchange (i : Fin k) (hi : castDepth (dat i) = some c) :
      s' i =
        {s i with
          acc := (s i).acc && decide (∀ a ∈ castChildren w home dat i, (s a).acc = true)
          count := (castChildren w home dat i).card} := by
    simp only [s', castUp, if_pos (castGather_map_depth.mpr hi)]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    by_cases hi : castDepth (dat i) = some c
    · rw [hchange i hi]
      refine ⟨castGather_card w home dat i, (hs.valid i).2.1, ?_⟩
      intro ha
      exact (hs.valid i).2.2 (castGather_and_decide.mp ha).1
    · rw [hsame i hi]
      exact hs.valid i
  · intro i hu
    have hi : castDepth (dat i) ≠ some c := by
      intro he
      rcases hu c he with h | h <;> omega
    rw [hsame i hi]
    apply hs.untouched i
    intro d hd
    rcases hu d hd with h | h
    · exact Or.inl (by omega)
    · exact Or.inr h
  · intro i d hi hcd hdN
    have hchild (a : Fin k) (ha : a ∈ castChildren w home dat i) : s' a = s a := by
      apply hsame
      intro he
      have hdep := castGather_child_depth hinj hinv hi ha
      have heq : d + 1 = c := Option.some.inj (hdep.symm.trans he)
      omega
    have hchildren :
        (∀ a ∈ castChildren w home dat i, (s a).acc = true) ↔
          ∀ a ∈ castChildren w home dat i, (s' a).acc = true := by
      constructor
      · intro h a ha
        rw [hchild a ha]
        exact h a ha
      · intro h a ha
        simpa only [hchild a ha] using h a ha
    by_cases hdc : d = c
    · subst d
      have hflag : (s i).acc = flag i := by
        apply hs.untouched i
        intro e he
        have heq : e = c := Option.some.inj (he.symm.trans hi)
        exact Or.inl (by omega)
      rw [hchange i hi]
      refine ⟨?_, rfl⟩
      change ((s i).acc && decide (∀ a ∈ castChildren w home dat i, (s a).acc = true)) =
        true ↔ _
      rw [castGather_and_decide, hflag, hchildren]
    · have hne : castDepth (dat i) ≠ some c := by
        intro he
        exact hdc (Option.some.inj (hi.symm.trans he))
      rw [hsame i hne]
      obtain ⟨hacc, hcount⟩ := hs.complete i d hi (by omega) hdN
      exact ⟨hacc.trans (and_congr Iff.rfl hchildren), hcount⟩

/-- For `r < 2 ^ j`, tick `2 * r` is a `send` round and tick `2 * r + 1` is a `gather` round, both at depth `2 ^ j - r`, so each pair of ticks handles one depth in descending order. -/
private theorem castGather_ticks {j r : ℕ} (hr : r < 2 ^ j) :
    castRound j (2 * r) = .send (2 ^ j - r) ∧
    castRound j (2 * r + 1) = .gather (2 ^ j - r) := by
  have h₀ : 2 * r < 2 * 2 ^ j := by omega
  have h₁ : 2 * r + 1 < 2 * 2 ^ j := by omega
  have hm₀ : (2 * r) % 2 = 0 := by omega
  have hm₁ : (2 * r + 1) % 2 ≠ 0 := by omega
  have hd₀ : (2 * r) / 2 = r := by omega
  have hd₁ : (2 * r + 1) / 2 = r := by omega
  constructor
  · simp only [castRound, if_pos h₀, if_pos hm₀, hd₀]
  · simp only [castRound, if_pos h₁, if_neg hm₁, hd₁]

/-- Runs the descending gather for `castRule j` from the initial frame `h0`, with `R.pos 0` bijective and `hinv` holding for `dat`. The result gives a final state `s` and frames at every `t ≤ 2 * 2 ^ j`, returns positions to `R.pos 0` at `t = 2 * 2 ^ j`, and, for each agent whose `dat i` is `some (L, d, p)` with `d < 2 ^ j`, makes `acc` true exactly when `flag i` is true and every agent `a` whose parent port leads from `R.pos 0 a` to `R.pos 0 i` has `acc` true, with `count` equal to the cardinality of `castChildren w (R.pos 0) dat i`. -/
theorem cast_gather_run {w : GraphAgentInstance} {k j : ℕ}
    (R : PhaseRun (castRule j) w k) (dat : Fin k → EpData w.D) (flag : Fin k → Bool)
    (hbij : Function.Bijective (R.pos 0)) (hinv : EpInv w (R.pos 0) R.lab dat)
    (h0 : ∀ i, R.lt 0 i = phaseLight w.D (chkCode (dat i) (flag i)) (some (R.lab i))) :
    ∃ (s : Fin k → CastState),
      (∀ t ≤ 2 * 2 ^ j, ∃ (m : Fin k → CastState) (e : Fin k → Option (Fin w.D)),
        CastFrame R dat t m e ∧ ∀ i, (m i).count ≤ k) ∧
      R.pos (2 * 2 ^ j) = R.pos 0 ∧
      CastFrame R dat (2 * 2 ^ j) s (fun _ => none) ∧
      (∀ i, (s i).count ≤ k ∧ (s i).ok = false ∧ ((s i).acc = true → flag i = true)) ∧
      (∀ i L d p, dat i = some (L, d, p) → d < 2 ^ j →
        ((s i).acc = true ↔ flag i = true ∧
          ∀ a q, castPar (dat a) = some q →
            w.G.nbr (R.pos 0 a) q = R.pos 0 i → (s a).acc = true) ∧
        (s i).count = (castChildren w (R.pos 0) dat i).card) := by
  have hrun : ∀ r ≤ 2 ^ j, ∃ s : Fin k → CastState,
      (∀ t ≤ 2 * r, ∃ (m : Fin k → CastState) (e : Fin k → Option (Fin w.D)),
        CastFrame R dat t m e ∧ ∀ i, (m i).count ≤ k) ∧
      R.pos (2 * r) = R.pos 0 ∧
      CastFrame R dat (2 * r) s (fun _ => none) ∧
      CastGatherProgress w (R.pos 0) dat flag (2 ^ j) (2 ^ j - r) s := by
    intro r
    induction r with
    | zero =>
      intro _
      let s : Fin k → CastState := fun i => ⟨flag i, 0, false⟩
      have hs : CastFrame R dat 0 s (fun _ => none) := by
        intro i
        exact (h0 i).trans (cast_initial_light (dat i) (flag i) (R.lab i)).symm
      refine ⟨s, ?_, rfl, hs, ?_⟩
      · intro t ht
        have ht0 : t = 0 := by omega
        subst t
        exact ⟨s, fun _ => none, hs, fun _ => Nat.zero_le _⟩
      · refine ⟨?_, ?_, ?_⟩
        · intro i
          exact ⟨Nat.zero_le _, rfl, id⟩
        · intro i _
          rfl
        · intro i d _ hnd hdN
          simp only [Nat.sub_zero] at hnd
          omega
    | succ r ih =>
      intro hr
      have hr' : r < 2 ^ j := by omega
      obtain ⟨s, hframes, hhome, hs, hprog⟩ := ih (by omega)
      obtain ⟨hsend, hgather⟩ := castGather_ticks (j := j) hr'
      have hpos : 0 < 2 ^ j - r := by omega
      obtain ⟨⟨e, hmid⟩, hnextHome, hnextFrame⟩ :=
        cast_gather_slot R dat s hbij hinv hhome hs hpos hsend hgather
      let c := 2 ^ j - r.succ
      have hc : c < 2 ^ j := by
        dsimp [c]
        omega
      have hcut : 2 ^ j - r = c + 1 := by
        dsimp [c]
        omega
      have htick : 2 * r.succ = 2 * r + 2 := by omega
      rw [hcut] at hprog hnextFrame
      have hnextProg := castGather_advance hbij.1 hinv hc hprog
      rw [htick]
      refine ⟨_, ?_, hnextHome, hnextFrame, hnextProg⟩
      intro t ht
      by_cases hprev : t ≤ 2 * r
      · exact hframes t hprev
      · have ht' : t = 2 * r + 1 ∨ t = 2 * r + 2 := by omega
        rcases ht' with he | he
        · subst t
          exact ⟨s, e, hmid, fun i => (hprog.valid i).1⟩
        · subst t
          exact ⟨_, fun _ => none, hnextFrame, fun i => (hnextProg.valid i).1⟩
  obtain ⟨s, hframes, hhome, hs, hprog⟩ := hrun (2 ^ j) le_rfl
  refine ⟨s, hframes, hhome, hs, hprog.valid, ?_⟩
  intro i L d p hi hd
  have hdepth : castDepth (dat i) = some d := by simp [castDepth, hi]
  obtain ⟨hacc, hcount⟩ := hprog.complete i d hdepth (by simp) hd
  refine ⟨hacc.trans (and_congr Iff.rfl ?_), hcount⟩
  constructor
  · intro h a q hq hpos
    exact h a (castGather_mem.mpr ⟨q, hq, hpos⟩)
  · intro h a ha
    obtain ⟨q, hq, hpos⟩ := castGather_mem.mp ha
    exact h a q hq hpos

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleCastGather
