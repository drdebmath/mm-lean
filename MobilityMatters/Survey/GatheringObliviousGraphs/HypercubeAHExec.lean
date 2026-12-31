module

public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHRun

@[expose] public section

/-!
# Algorithm `A_H`: from the engine's executions to abstract runs (13 Nov 2026, session 3)

For every dimension `d`:

* **`exec_isRun`**: every execution of `ahRule` in the variant `hypercube-rr` (engine
  `Assemble/ObliviousHypercubeGathering.lean`) is an abstract run `IsRun e.pos (rrAct π hk)`
  for the adversary's cyclic order `π`, and its schedule is `t ↦ {rrAct π hk t}`;
* **`hEpochTime_le`**: under a sequential schedule, if the robots are on one node from round `T`
  on, the execution takes at most `T / k` epochs (`epochsFit_mul_le`: `m` epochs need `m k`
  rounds);
* the starts of `U_H`: a `P₂`, a `P₃`, or the full cube in the sense of `IsP2`, `IsP3`, `occ`
  are `hypercubeRRUnsolvable` (`unsolvable_of_P2`, `unsolvable_of_P3`, `unsolvable_of_full`).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Schedule

variable {d k : ℕ}

/-! ## Executions are runs -/

theorem instK_pos (w : HInstance) : 0 < w.k := w.one_le

/-- **Every execution of `ahRule` is a round-robin run.** -/
theorem exec_isRun {w : HInstance} (e : HExecution Models.axes_hypercube_rr w ahRule) :
    ∃ π : Equiv.Perm (Fin w.k), IsRun e.pos (rrAct π (instK_pos w)) ∧
      ∀ t, e.active t = {rrAct π (instK_pos w) t} := by
  have hs : IsSequential e.active ∧ RoundRobin e.active := e.sched
  obtain ⟨π, hπ⟩ := hs.2
  have hact : ∀ t, e.active t = {rrAct π (instK_pos w) t} := fun t => hπ t _ rfl
  refine ⟨π, ⟨fun t => ?_, fun t r hr => ?_⟩, hact⟩
  · have hmem : rrAct π (instK_pos w) t ∈ e.active t := by rw [hact]; rfl
    rw [e.step_active t _ hmem]
    exact ahRule_dest (e.pos t) (e.pos t (rrAct π (instK_pos w) t)) (e.frame t (rrAct π (instK_pos w) t))
  · apply e.step_idle t r
    rw [hact]
    exact hr

/-! ## Epochs of a sequential schedule -/

/-- Under a sequential schedule an epoch `[s, e)` has at least `k` rounds. -/
theorem covers_len {σ : RoundSchedule (Fin k)} (hseq : ∀ t, ∃ a, σ t = {a}) {s e : ℕ}
    (hc : Covers σ s e) : k ≤ e - s := by
  classical
  choose f hf1 hf2 hf3 using hc
  have hinj : Function.Injective f := fun a a' h => by
    obtain ⟨x, hx⟩ := hseq (f a)
    have h1 := hf3 a
    have h2 := hf3 a'
    rw [← h] at h2
    rw [hx] at h1 h2
    exact h1.trans h2.symm
  have hsub : Finset.univ.image f ⊆ Finset.Ico s e := by
    intro t ht
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 ht
    exact Finset.mem_Ico.2 ⟨hf1 a, hf2 a⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
    Nat.card_Ico] at this
  exact this

/-- `m` epochs need `m k` rounds. -/
theorem epochsFit_mul_le {σ : RoundSchedule (Fin k)} (hseq : ∀ t, ∃ a, σ t = {a}) {m T : ℕ}
    (h : EpochsFit σ m T) : m * k ≤ T := by
  obtain ⟨b, hb0, hb, hbm⟩ := h
  have : ∀ i ≤ m, i * k ≤ b i := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := covers_len hseq (hb i (by omega)).2
      have h2 := ih (by omega)
      have h3 := (hb i (by omega)).1
      rw [Nat.succ_mul]
      omega
  exact (this m le_rfl).trans hbm

theorem epochsWithin_le_div {σ : RoundSchedule (Fin k)} (hseq : ∀ t, ∃ a, σ t = {a}) (T : ℕ) :
    epochsWithin σ T ≤ T / k := by
  apply csSup_le'
  intro m hm
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    obtain ⟨b, hb0, hb, _⟩ := hm
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · simp [hm0]
    · exfalso
      have := covers_len hseq (hb 0 hm0).2
      obtain ⟨a, _⟩ := hseq 0
      exact a.elim0
  · exact (Nat.le_div_iff_mul_le hk).2 (epochsFit_mul_le hseq hm)

/-- **The epochs of an execution**: if the robots are on `x` from round `T` on, the execution
takes at most `T / k` epochs. -/
theorem hEpochTime_le {axes : GatherAxes} {w : HInstance} {u : HRule} (e : HExecution axes w u)
    (hseq : ∀ t, ∃ a, e.active t = {a}) {T : ℕ} {x : W w.d}
    (hx : ∀ t, T ≤ t → ∀ j, e.pos t j = x) : hEpochTime e ≤ T / w.k := by
  have hG : hGatherRound e.pos ≤ T := Nat.sInf_le ⟨x, hx⟩
  exact (epochsWithin_le_div hseq _).trans (Nat.div_le_div_right hG)

/-! ## The starts of `U_H` -/

theorem cubeAdj_flip (x : W d) (j : Fin d) : Models.cubeAdj x (flip x j) := by
  unfold Models.cubeAdj
  rw [Finset.card_eq_one]
  refine ⟨j, ?_⟩
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · exact flip_diff
  · rintro rfl; rw [flip_apply_self]; cases x i <;> simp

theorem cubeAdj_flip' (x : W d) (j : Fin d) : Models.cubeAdj (flip x j) x := by
  have h := cubeAdj_flip x j
  unfold Models.cubeAdj at h ⊢
  simpa only [ne_comm] using h

theorem unsolvable_of_P2 (c : Fin k → W d) (h : IsP2 (occ c)) :
    Models.hypercubeRRUnsolvable c := by
  obtain ⟨x, j, hx⟩ := h
  have hm : ∀ z, z ∈ occ c ↔ z = x ∨ z = flip x j := fun z => by rw [hx]; simp
  refine Or.inl ⟨x, flip x j, cubeAdj_flip x j, fun r => (hm _).1 ((mem_occ _ _).2 ⟨r, rfl⟩),
    (mem_occ _ _).1 ((hm _).2 (Or.inl rfl)), (mem_occ _ _).1 ((hm _).2 (Or.inr rfl))⟩

theorem unsolvable_of_P3 (c : Fin k → W d) (h : IsP3 (occ c)) :
    Models.hypercubeRRUnsolvable c := by
  obtain ⟨y, i, j, hij, hy⟩ := h
  have hm : ∀ z, z ∈ occ c ↔ z = y ∨ z = flip y i ∨ z = flip y j := fun z => by rw [hy]; simp
  refine Or.inr (Or.inl ⟨flip y i, y, flip y j, cubeAdj_flip' y i, cubeAdj_flip y j,
    fun e => hij (flip_injective y e), fun r => ?_, (mem_occ _ _).1 ((hm _).2 (by simp)),
    (mem_occ _ _).1 ((hm _).2 (by simp)), (mem_occ _ _).1 ((hm _).2 (by simp))⟩)
  rcases (hm _).1 ((mem_occ _ _).2 ⟨r, rfl⟩) with e | e | e
  · exact Or.inr (Or.inl e)
  · exact Or.inl e
  · exact Or.inr (Or.inr e)

theorem unsolvable_of_full (c : Fin k → W d) (h : occ c = Finset.univ) :
    Models.hypercubeRRUnsolvable c :=
  Or.inr (Or.inr (fun x => (mem_occ _ _).1 (by rw [h]; exact Finset.mem_univ x)))

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH
