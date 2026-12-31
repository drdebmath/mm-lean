module

public import MobilityMatters.Survey.BfsAgents.Dispersed.DegBfsCoreDefs

@[expose] public section

/-!
# bfs-agents / dispersed: the invariant at every phase boundary (subtask of hub task 3046)

`db_inv0` is the invariant at round `0` (the input records read by `dbInit`: level `1` for the
unique leader, `0` else; `mx = 0`; no stop); `db_invAll` follows by induction on `k` from the
three one-phase pieces `DbStepLev`, `DbStepMx`, `DbStepStop`.

| source | Lean name | status |
|---|---|---|
| [Chand2025Trees] §5 after [8], the invariant at every phase boundary | `db_invAll` | PROVED (from `DbStepLev`, `DbStepMx`, `DbStepStop`) |
| the invariant at round `0` | `db_inv0` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- Round `0` holds the input records, read by `dbInit`. -/
theorem db_st0 (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (i : Fin w.team) :
    dbSt w info 0 i = dbInit (encInfo (info i)) :=
  dbView_encInfo (info i)

/-- **The invariant at round `0`.** -/
theorem db_inv0 (w : GraphAgentInstance) (hw : Admitted w) (info : Fin w.team → LeaderInfo)
    (hpost : LeaderPost w info) (i₀ : Fin w.team) (hlead : (info i₀).leader = true) :
    DbInv w info i₀ 0 := by
  obtain ⟨⟨-, -, -, -, hinj, hc, -⟩, -⟩ := hw
  obtain ⟨j, -, huniq⟩ := hpost.1
  have hlead_iff : ∀ i, (info i).leader = true ↔ i = i₀ := by
    intro i
    constructor
    · intro h; rw [huniq i h, huniq i₀ hlead]
    · rintro rfl; exact hlead
  have hdist : ∀ i, dbDist w i₀ i = 0 ↔ i = i₀ := by
    intro i
    unfold dbDist
    rw [(hc.preconnected (w.start i₀) (w.start i)).dist_eq_zero_iff]
    constructor
    · intro h; exact (hinj h).symm
    · rintro rfl; rfl
  have hlev : ∀ i, (dbSt w info 0 i).lev = if (info i).leader = true then 1 else 0 := by
    intro i
    rw [db_st0]
    simp only [dbInit, encInfo, Nat.unpair_pair]
    cases (info i).leader <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · intro i
    refine ⟨?_, fun h1 h2 => by omega⟩
    simp only [Nat.zero_mul]
    rw [hlev i]
    by_cases hi : i = i₀
    · subst hi
      have : dbDist w i i = 0 := (hdist i).2 rfl
      simp [hlead, this]
    · have h1 : (info i).leader ≠ true := fun h => hi ((hlead_iff i).1 h)
      have h2 : dbDist w i₀ i ≠ 0 := fun h => hi ((hdist i).1 h)
      have h3 : ¬ dbDist w i₀ i ≤ 0 := by omega
      simp [h1, h3]
  · refine ⟨fun i => ?_, fun x a h1 h2 h3 => ?_⟩
    · simp only [Nat.zero_mul, db_st0, dbInit]
      exact Nat.zero_le _
    · omega
  · intro i
    simp only [Nat.zero_mul, db_st0, dbInit]
    symm
    simp

/-- **The invariant at every phase boundary up to the cutoff**, by induction from the three
one-phase pieces. -/
theorem db_invAll (hL : DbStepLev) (hM : DbStepMx) (hT : DbStepStop) : DbInvAll := by
  intro w hw info hpost i₀ hlead k
  induction k with
  | zero => intro _; exact db_inv0 w hw info hpost i₀ hlead
  | succ k ih =>
    intro hk
    have hk' : k * dbLam (info i₀) ≤ dbR (info i₀) :=
      le_trans (Nat.mul_le_mul_right _ (Nat.le_succ k)) hk
    have hI := ih hk'
    have hLv := hL w hw info hpost i₀ hlead k hk hI
    have hMx := hM w hw info hpost i₀ hlead k hk hI hLv
    exact ⟨hLv, hMx, hT w hw info hpost i₀ hlead k hk hI hLv hMx⟩

end MobilityMatters.Survey.BfsAgents.DispersedAbs
