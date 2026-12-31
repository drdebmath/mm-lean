module

public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleCastSlot

@[expose] public section

/-!
# Ascending verify broadcast schedule

| Source | Lean name | Status |
|---|---|---|
| [Chand2026Triangle] §IV | `cast_broadcast_run` | PROVED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleCastBroadcast

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetupPhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochParts
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleVerifyParts
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleCastSlot

/-- Robot `i` is covered by the broadcast through depth `level`: its epoch data is `(L, d, p)` with `d ≤ level`, and some robot `a` of the same tree label `L` is a root (depth `0`, no parent) whose state has `acc = true`. -/
def broadcastAcceptsThrough {D k : ℕ} (dat : Fin k → EpData D)
    (s : Fin k → CastState) (level : ℕ) (i : Fin k) : Prop :=
  ∃ L d p a, dat i = some (L, d, p) ∧ d ≤ level ∧
    dat a = some (L, 0, none) ∧ (s a).acc = true

/-- If `dat i = some (L, d, p)`, then `broadcastAcceptsThrough dat s level i` is equivalent to `d ≤ level` together with the existence of an accepting root `a` of label `L`, so the existentials over `L, d, p` are eliminated. -/
private theorem broadcastAcceptsThrough_data {D k L d level : ℕ}
    {dat : Fin k → EpData D} {s : Fin k → CastState} {i : Fin k}
    {p : Option (Fin D)} (hi : dat i = some (L, d, p)) :
    broadcastAcceptsThrough dat s level i ↔
      d ≤ level ∧ ∃ a, dat a = some (L, 0, none) ∧ (s a).acc = true := by
  unfold broadcastAcceptsThrough
  constructor
  · rintro ⟨L', d', p', a, he, hd, ha, hacc⟩
    rw [hi] at he
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    rcases he with ⟨rfl, rfl, rfl⟩
    exact ⟨hd, a, ha, hacc⟩
  · rintro ⟨hd, a, ha, hacc⟩
    exact ⟨L, d, p, a, hi, hd, ha, hacc⟩

/-- Under the epoch invariant `EpInv`, a robot whose data is `some (L, 0, none)` (a root of tree `L`) has label `lab i = L`. -/
private theorem broadcastRootLabel {w : GraphAgentInstance} {k L : ℕ}
    {home : Fin k → Fin w.n} {lab : Fin k → ℕ} {dat : Fin k → EpData w.D}
    (hinv : EpInv w home lab dat) {i : Fin k} (hi : dat i = some (L, 0, none)) :
    lab i = L := by
  have h := (hinv i L 0 none hi).2.1
  first
  | exact h
  | exact h.symm
  | simp at h <;> omega
  | omega
  | aesop

/-- Initial step of the broadcast: if every `ok` flag of `s` is `false`, the labels are injective and `EpInv` holds, then after `castRoot` robot `i` has `ok = true` exactly when it is covered by the broadcast through depth `0`, i.e. it is an accepting root. -/
private theorem broadcastRootAccepts {w : GraphAgentInstance} {k : ℕ}
    {home : Fin k → Fin w.n} {lab : Fin k → ℕ} {dat : Fin k → EpData w.D}
    {s : Fin k → CastState} (hinv : EpInv w home lab dat)
    (hlab : Function.Injective lab) (hok : ∀ i, (s i).ok = false) (i : Fin k) :
    (castRoot dat s i).ok = true ↔ broadcastAcceptsThrough dat s 0 i := by
  rcases hi : dat i with _ | ⟨L, d, p⟩
  · simp [castRoot, castDepth, broadcastAcceptsThrough, hi, hok i]
  · rw [broadcastAcceptsThrough_data hi]
    cases d with
    | zero =>
      have hp : p = none := (hinv i L 0 p hi).1.mpr rfl
      subst p
      have hroot : (castRoot dat s i).ok = (s i).acc := by
        simp [castRoot, castDepth, hi]
      rw [hroot]
      constructor
      · intro hacc
        exact ⟨le_rfl, i, hi, hacc⟩
      · rintro ⟨_, a, ha, hacc⟩
        have he : a = i := hlab
          ((broadcastRootLabel hinv ha).trans (broadcastRootLabel hinv hi).symm)
        simpa only [he] using hacc
    | succ d =>
      simp [castRoot, castDepth, hi, hok i]

/-- Inductive step of the broadcast: if the `ok` flags `m` mean coverage through depth `r`, then after `castDown` at depth `r + 1` they mean coverage through depth `r + 1`. It needs injective homes and `EpInv`: a robot at depth `r + 1` reads the flag of its parent, and other robots keep their flag. -/
private theorem broadcastDownAccepts {w : GraphAgentInstance} {k r : ℕ}
    {home : Fin k → Fin w.n} {lab : Fin k → ℕ} {dat : Fin k → EpData w.D}
    {s m : Fin k → CastState} (hhome : Function.Injective home)
    (hinv : EpInv w home lab dat)
    (h : ∀ i, (m i).ok = true ↔ broadcastAcceptsThrough dat s r i) (i : Fin k) :
    (castDown w home dat (r + 1) m i).ok = true ↔
      broadcastAcceptsThrough dat s (r + 1) i := by
  rcases hi : dat i with _ | ⟨L, d, p⟩
  · have hkeep : castDown w home dat (r + 1) m i = m i := by
      simp [castDown, castDepth, hi]
    rw [hkeep, h i]
    simp [broadcastAcceptsThrough, hi]
  · have hbefore : (m i).ok = true ↔
        d ≤ r ∧ ∃ a, dat a = some (L, 0, none) ∧ (s a).acc = true :=
      (h i).trans (broadcastAcceptsThrough_data hi)
    rw [broadcastAcceptsThrough_data hi]
    by_cases he : d = r + 1
    · subst d
      obtain ⟨hroot, -, hparent⟩ := hinv i L (r + 1) p hi
      cases p with
      | none =>
        have hz := hroot.mp rfl
        omega
      | some q =>
        obtain ⟨-, a, ha, pa, hda⟩ := hparent q rfl
        have hpred : r + 1 - 1 = r := by omega
        have hdata : dat a = some (L, r, pa) := by
          simpa only [hpred] using hda
        have hread : (castDown w home dat (r + 1) m i).ok = true ↔
            ∃ b, home b = w.G.nbr (home i) q ∧ (m b).ok = true := by
          simp [castDown, castDepth, castPar, hi]
        have haok : (m a).ok = true ↔
            ∃ b, dat b = some (L, 0, none) ∧ (s b).acc = true := by
          rw [h a, broadcastAcceptsThrough_data hdata]
          simp
        rw [hread]
        constructor
        · rintro ⟨b, hb, hok⟩
          have hba : b = a := hhome (hb.trans ha.symm)
          subst b
          exact ⟨le_rfl, haok.mp hok⟩
        · rintro ⟨_, hacc⟩
          exact ⟨a, ha, haok.mpr hacc⟩
    · have hle : d ≤ r + 1 ↔ d ≤ r := by omega
      have hkeep : castDown w home dat (r + 1) m i = m i := by
        simp [castDown, castDepth, hi, he]
      rw [hkeep, hbefore, hle]

/-- Timing of the ascending broadcast: for `r < 2 ^ j`, the round at time `2 * 2 ^ j + 1 + 2 * r` of `castRound j` is `send (r + 1)` and the next round is `receive (r + 1)`. -/
private theorem broadcastSlotClock (j r : ℕ) (hr : r < 2 ^ j) :
    castRound j (2 * 2 ^ j + 1 + 2 * r) = .send (r + 1) ∧
      castRound j (2 * 2 ^ j + 1 + 2 * r + 1) = .receive (r + 1) := by
  have htime (u : ℕ) (hu : u < 2 * 2 ^ j) :
      castRound j (2 * 2 ^ j + 1 + u) =
        if u % 2 = 0 then .send (u / 2 + 1) else .receive (u / 2 + 1) := by
    have hlo : ¬ 2 * 2 ^ j + 1 + u < 2 * 2 ^ j := by omega
    have hne : 2 * 2 ^ j + 1 + u ≠ 2 * 2 ^ j := by omega
    have hhi : 2 * 2 ^ j + 1 + u < castLen j := by
      unfold castLen
      omega
    have hsub : 2 * 2 ^ j + 1 + u - (2 * 2 ^ j + 1) = u := by omega
    simp only [castRound, if_neg hlo, if_neg hne, if_pos hhi, hsub]
  constructor
  · have hm : (2 * r) % 2 = 0 := by omega
    have hq : (2 * r) / 2 = r := by omega
    rw [htime (2 * r) (by omega), if_pos hm, hq]
  · have ht : 2 * 2 ^ j + 1 + 2 * r + 1 = 2 * 2 ^ j + 1 + (2 * r + 1) := by
      omega
    have hm : (2 * r + 1) % 2 ≠ 0 := by omega
    have hq : (2 * r + 1) / 2 = r := by omega
    rw [ht, htime (2 * r + 1) (by omega), if_neg hm, hq]

/-- The verify broadcast phase of the cast schedule ([Chand2026Triangle] §IV). Starting from a `CastFrame` at time `2 * 2 ^ j` with all `ok` flags `false`, robots at their home nodes and `EpInv` holding, the run to `castLen j` keeps every intermediate frame, returns robots home, preserves all counts, and ends with `final i` having `ok = true` iff robot `i` has depth `d ≤ 2 ^ j` in a tree whose root has `acc = true`. -/
theorem cast_broadcast_run {w : GraphAgentInstance} {k j : ℕ}
    (R : PhaseRun (castRule j) w k) (dat : Fin k → EpData w.D) (s : Fin k → CastState)
    (hbij : Function.Bijective (R.pos 0)) (hinv : EpInv w (R.pos 0) R.lab dat)
    (hh : R.pos (2 * 2 ^ j) = R.pos 0)
    (hs : CastFrame R dat (2 * 2 ^ j) s (fun _ => none))
    (hok : ∀ i, (s i).ok = false) :
    ∃ (final : Fin k → CastState),
      (∀ t, 2 * 2 ^ j < t → t ≤ castLen j →
        ∃ (m : Fin k → CastState) (e : Fin k → Option (Fin w.D)),
          CastFrame R dat t m e ∧ ∀ i, (m i).count = (s i).count) ∧
      R.pos (castLen j) = R.pos 0 ∧
      CastFrame R dat (castLen j) final (fun _ => none) ∧
      (∀ i, (final i).count = (s i).count) ∧
      (∀ i, (final i).ok = true ↔
        ∃ L d p r, dat i = some (L, d, p) ∧ d ≤ 2 ^ j ∧
          dat r = some (L, 0, none) ∧ (s r).acc = true) := by
  let tick (r : ℕ) := 2 * 2 ^ j + 1 + 2 * r
  have hbase : tick 0 = 2 * 2 ^ j + 1 := by simp [tick]
  have hlast : tick (2 ^ j) = castLen j := by
    dsimp [tick, castLen]
    omega
  have hrootFields (i : Fin k) :
      (castRoot dat s i).acc = (s i).acc ∧ (castRoot dat s i).count = (s i).count := by
    by_cases hd : castDepth (dat i) = some 0 <;> simp [castRoot, hd]
  have hdownFields (d : ℕ) (m : Fin k → CastState) (i : Fin k) :
      (castDown w (R.pos 0) dat d m i).acc = (m i).acc ∧
        (castDown w (R.pos 0) dat d m i).count = (m i).count := by
    by_cases hd : castDepth (dat i) = some d
    · cases hp : castPar (dat i) <;> simp [castDown, hd, hp]
    · simp [castDown, hd]
  have hrun : ∀ r ≤ 2 ^ j, ∃ m : Fin k → CastState,
      R.pos (tick r) = R.pos 0 ∧
      CastFrame R dat (tick r) m (fun _ => none) ∧
      (∀ i, (m i).acc = (s i).acc ∧ (m i).count = (s i).count) ∧
      (∀ i, (m i).ok = true ↔ broadcastAcceptsThrough dat s r i) ∧
      (∀ t, 2 * 2 ^ j < t → t ≤ tick r →
        ∃ (m' : Fin k → CastState) (e : Fin k → Option (Fin w.D)),
          CastFrame R dat t m' e ∧
            ∀ i, (m' i).acc = (s i).acc ∧ (m' i).count = (s i).count) := by
    intro r
    induction r with
    | zero =>
      intro _
      obtain ⟨hp, hf⟩ := cast_root_step R dat s hh hs
      rw [hbase]
      refine ⟨castRoot dat s, hp, hf, hrootFields, broadcastRootAccepts hinv R.hlab hok, ?_⟩
      intro t ht hle
      have he : t = 2 * 2 ^ j + 1 := by omega
      subst t
      exact ⟨castRoot dat s, _, hf, hrootFields⟩
    | succ r ih =>
      intro hr
      obtain ⟨m, hp, hf, hfields, hokm, hframes⟩ := ih (by omega)
      obtain ⟨hstart, hfinish⟩ := broadcastSlotClock j r (by omega)
      obtain ⟨⟨e, hmid⟩, hp', hf'⟩ :=
        cast_broadcast_slot (t := tick r) (d := r + 1) R dat m hbij hinv hp hf
          (by omega) hstart hfinish
      let next := castDown w (R.pos 0) dat (r + 1) m
      have htick : tick (r + 1) = tick r + 2 := by
        dsimp [tick]
        omega
      have hfields' (i : Fin k) :
          (next i).acc = (s i).acc ∧ (next i).count = (s i).count := by
        obtain ⟨hacc, hcount⟩ := hdownFields (r + 1) m i
        exact ⟨hacc.trans (hfields i).1, hcount.trans (hfields i).2⟩
      rw [htick]
      refine ⟨next, hp', hf', hfields', broadcastDownAccepts hbij.1 hinv hokm, ?_⟩
      intro t ht hle
      by_cases hold : t ≤ tick r
      · exact hframes t ht hold
      · by_cases he : t = tick r + 1
        · subst t
          exact ⟨m, e, hmid, hfields⟩
        · have he' : t = tick r + 2 := by omega
          subst t
          exact ⟨next, _, hf', hfields'⟩
  obtain ⟨final, hp, hf, hfields, hval, hframes⟩ := hrun (2 ^ j) le_rfl
  rw [hlast] at hp hf hframes
  refine ⟨final, ?_, hp, hf, fun i => (hfields i).2, ?_⟩
  · intro t ht hle
    obtain ⟨m, e, hm, hpreserved⟩ := hframes t ht hle
    exact ⟨m, e, hm, fun i => (hpreserved i).2⟩
  · intro i
    simpa only [broadcastAcceptsThrough] using hval i

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleCastBroadcast
