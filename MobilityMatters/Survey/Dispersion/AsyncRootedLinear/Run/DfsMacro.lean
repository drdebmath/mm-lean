module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.DfsMacroUnsettled
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.DfsMacroPtr

@[expose] public section

/-!
# Runs of `rootedRule`: DFS barriers and their bounds (hub task 3508 split)

A *DFS barrier* is a barrier (`Run/Barrier.lean`) with a member in mode `0`. The potential of the
DFS count (`Run/CountDfs.lean`) reads three quantities of a round: the number of unsettled agents
(role `2`), the number of group members, and the pointer weight `Σ_i (ptr_i + (2k+3)·loop0_i)`.
At a DFS barrier after the start phase an unsettled agent exists (the decision that settles the
last one switches the group to Retrace, `mode' := 1`, `decideDfs`), and every pointer is at most
`k + 1`: the probe order of a node lists distinct ports, every entry before the owner's `ptr`
leads to a node that is some agent's home (a forward move sets `ptr := i + 1` after the probed
entries `< i` resolved to visited nodes; a batch sets `ptr := ptr + G` after all `G` probed
entries resolved to visited nodes; `loopFound` sets `ptr := 1` after port `0` was seen to be a
loop), distinct ports lead to distinct neighbours (`PortGraph.nbr_inj`), and there are at most `k`
homes. `loop0` is a flag (`0`/`1`).

| source | Lean name | status |
|---|---|---|
| (definition) DFS barrier, unsettled count, member count, pointer weight | `DfsBarrier`, `unsettledCount`, `memberCount`, `ptrWeight` | DEFINED |
| [Pattanayak2025OptimalAsync] Alg. 4-5 (probe soundness, DFS), Thm 2 p. 19, for `rootedRule` | `dfsBarrier_bounds` | PROVED here (from hub subtasks #3667 `dfsBarrier_unsettled` and #3668 `dfsBarrier_ptr_le`, both sorry-free at the 21 Dec build) |
| (helper) every activation writes `loop0 ∈ {old, 0, 1}`; `loop0 ≤ 1` at every round | `clamp_loop0`, `setS_loop0`, `decideDfs_loop0`, `walk_loop0`, `execute_loop0`, `step_loop0`, `loop0_le_one` | PROVED |

Checked by simulation before the split (scratch simulator of `rootedRule`, 400 runs, `k ≤ 15`,
loop trees, random graphs with loops, complete graphs; FSYNC, one-at-a-time, random-subset
schedules; 5426 DFS barriers): an unsettled agent always present, `ptr ≤ k - 1`, `loop0 ≤ 1`.

Model: fair SSYNC atomic LCM (finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- A **DFS barrier**: a barrier with a member in mode `0`. -/
def DfsBarrier {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  Barrier R t ∧ ∃ i, IsMember R t i ∧ (decode (R.lt t i).reg).mode = 0

open Classical in
/-- The number of unsettled agents (role `2`) at round `t`. -/
noncomputable def unsettledCount {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (t : ℕ) : ℕ :=
  (Finset.univ.filter (fun i => (R.lt t i).mem.data.val = 2)).card

open Classical in
/-- The number of group members (role `2` or `3`) at round `t`. -/
noncomputable def memberCount {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (t : ℕ) : ℕ :=
  (Finset.univ.filter (fun i => IsMember R t i)).card

/-- The pointer weight `Σ_i (ptr_i + (2k+3)·loop0_i)` at round `t`. -/
def ptrWeight {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : ℕ :=
  Finset.univ.sum (fun i : Fin k =>
    (decode (R.lt t i).reg).ptr + (2 * k + 3) * (decode (R.lt t i).reg).loop0)

theorem clamp_loop0 (B : ℕ) (r : Reg) : (Reg.clamp B r).loop0 = min r.loop0 B := by
  cases r; simp [Reg.clamp, Reg.ofList, Reg.toList]

theorem setS_loop0 (r : Reg) (i q : ℕ) : (setS r i q).loop0 = r.loop0 := by
  unfold setS; split <;> rfl

theorem decideDfs_loop0 (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).oreg.loop0 ≤ max o.r.loop0 1 := by
  unfold decideDfs
  dsimp only
  split
  · split <;> simp
  · split
    · split
      · split <;> simp
      · simp
    · simp

theorem walk_loop0 (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (walk deg revN me os).reg.loop0 = me.r.loop0 := by
  unfold walk
  dsimp only
  repeat' split
  all_goals simp [push, setS_loop0]

theorem execute_loop0 (me : View) : (execute me).reg.loop0 = me.r.loop0 := by
  unfold execute
  dsimp only
  split_ifs <;> rfl

theorem step_loop0 (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (step deg revN me os).reg.loop0 ≤ max me.r.loop0 1 := by
  have hm : ∀ me : View, (stepMember deg revN me os).reg.loop0 ≤ max me.r.loop0 1 := by
    intro me
    unfold stepMember
    dsimp only
    split
    · rw [walk_loop0]; omega
    split
    · split
      all_goals (repeat' split)
      all_goals first
        | (rw [execute_loop0]; omega)
        | exact decideDfs_loop0 _ _ _ _ _
        | (simp only [withDec, clearScout, push, setS_loop0]; omega)
    · split
      · simp
      · split
        all_goals (repeat' split)
        all_goals first
          | (rw [execute_loop0]; omega)
          | (simp only [withDec]; omega)
  unfold step
  split
  · unfold stepInit; dsimp only; split <;> simp
  · unfold stepSettled
    dsimp only
    split
    · simp
    · split
      · split
        · simp only [withDec, clearScout]; exact decideDfs_loop0 _ _ _ _ _
        · exact decideDfs_loop0 _ _ _ _ _
      · simp
  · exact hm me
  · exact hm me
  · simp

theorem loop0_le_one {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) :
    ∀ t i, (decode (R.lt t i).reg).loop0 ≤ 1
  | 0, i => by rw [R.hlt0 i]; simp [rootedInit, decode_encode]
  | t + 1, i => by
    have ih := loop0_le_one R t i
    by_cases h : i ∈ R.act t
    · rw [(R.hact t i h).2]
      simp only [rootedRule, decode_encode, finish, clamp_loop0]
      have := step_loop0 (R.G.degree (R.pos t i))
        (fun q => if h : q < D then (R.G.rev (R.pos t i) ⟨q, h⟩).val else 0)
        (viewOf (R.lt t i)) (((coLights (R.pos t) (R.lt t) i).map toKey).sort (· ≤ ·) |>.map fromKey)
      have h2 : (viewOf (R.lt t i)).r.loop0 ≤ 1 := ih
      omega
    · rw [(R.hidle t i h).2]; exact ih

/-- **Bounds at a DFS barrier**: an unsettled agent exists, every pointer is at most `k + 1` and
every `loop0` flag is at most `1`. -/
theorem dfsBarrier_bounds {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0) :
    ∀ t, t0 ≤ t → DfsBarrier R t → (∃ i, (R.lt t i).mem.data.val = 2) ∧
      ∀ i, (decode (R.lt t i).reg).ptr ≤ k + 1 ∧ (decode (R.lt t i).reg).loop0 ≤ 1 := by
  intro t ht hb
  exact ⟨dfsBarrier_unsettled R hroot hinit t ht hb.1 hb.2,
    fun i => ⟨dfsBarrier_ptr_le R hroot hinit t ht hb.1 hb.2 i, loop0_le_one R t i⟩⟩

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
