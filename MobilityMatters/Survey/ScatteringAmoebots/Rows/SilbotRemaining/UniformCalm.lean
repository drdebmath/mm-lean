module

public import MobilityMatters.Survey.ScatteringAmoebots.Models.Silbot
public import MobilityMatters.Survey.ScatteringAmoebots.Rows.SilbotRemaining.UniformGeometry

@[expose] public section

/-!
# The uniform SILBOT candidate: a calm configuration is a scattered end (hub #3147 piece)

| Source | Lean | Status |
| --- | --- | --- |
| Navarra2025Scattering Def. 4 (p. 2), the candidate of #2017 | `calm_success` | PROVED |

A configuration is **calm** (`Calm`) when every particle is contracted and the heads are
pairwise non-adjacent; a state is **quiet** (`Quiet`) when its configuration is calm and no
particle holds a pending expansion. Under the candidate `SilbotUniformGeometry.program`, a
quiet state stays quiet with the same shapes after every event (`quiet_step`): a Look sees
six empty cells, so the program decides `stay`; a Move of a pending `stay` of a contracted
particle keeps its shape. A calm configuration that stays constant is a scattered end
(`scatterAt_of_const`).
-/

namespace MobilityMatters.Survey.ScatteringAmoebots.RowsSilbotRemaining.UniformCert
open MobilityMatters.Formalization MobilityMatters.Assemble.Matter MobilityMatters.Matter
open MobilityMatters.Survey.ScatteringAmoebots.Models

/-- A **calm** configuration: every particle is contracted and the heads of distinct
particles are non-adjacent. -/
def Calm {ι : Type} (c : ι → Silbot.Shape) : Prop :=
  (∀ i, (c i).contracted) ∧ ∀ i j, i ≠ j → ¬ lattice.Adj (c i).head (c j).head

/-- A **quiet** state: a calm configuration, and every pending decision is `stay`. -/
def Quiet {ι : Type} (s : Silbot.State ι) : Prop :=
  Calm s.shape ∧ ∀ i, s.pending i = none ∨ s.pending i = some .stay

/-- In a calm configuration every neighbouring node of a particle reads `.empty`. -/
theorem calm_cell_empty {ι : Type} (c : ι → Silbot.Shape) (hc : Calm c) (i : ι)
    (o : LocalOrientation) (d : ZMod 6) :
    Silbot.cell Silbot.scatteringReading.sensing c ((c i).neighbour o d) = .empty := by
  have hno : ¬ Silbot.occupiedAt c ((c i).neighbour o d) := by
    rintro ⟨j, hj⟩
    have hadj := Amp.neighbour_adj (c i) o d
    rw [← hj] at hadj
    by_cases hij : i = j
    · subst hij
      exact lattice.irrefl hadj
    · exact hc.2 i j hij hadj
  exact (Silbot.empty_readings c _ hno false).1

/-- The candidate stays when it sees no head on its six neighbours. -/
theorem program_of_empty (v : Silbot.View) (hv : ∀ d, v.near d = .empty) :
    SilbotUniformGeometry.program v = .stay := by
  obtain ⟨near, far, ne, fe⟩ := v
  have h : near = fun _ => .empty := funext hv
  subst h
  rfl

/-- A quiet state stays quiet, with the same shapes, after any event. -/
theorem quiet_step {ι : Type} [DecidableEq ι] (s : Silbot.State ι) (hs : Quiet s)
    (o : ι → LocalOrientation) (e : Silbot.Event ι) :
    (s.step SilbotUniformGeometry.program Silbot.scatteringReading.sensing o e).shape = s.shape ∧
    Quiet (s.step SilbotUniformGeometry.program Silbot.scatteringReading.sensing o e) := by
  have key : ∀ s' : Silbot.State ι, s'.shape = s.shape →
      (∀ i, s'.pending i = none ∨ s'.pending i = some .stay) →
      s'.shape = s.shape ∧ Quiet s' := fun s' h1 h2 => ⟨h1, h1 ▸ hs.1, h2⟩
  cases e with
  | idle => exact key _ rfl hs.2
  | look i =>
    simp only [Silbot.State.step]
    split_ifs with h
    · refine key _ rfl ?_
      intro j
      simp only [Function.update_apply]
      split_ifs with hj
      · subst hj
        right
        rw [program_of_empty]
        · rfl
        · intro d
          exact calm_cell_empty _ hs.1 _ _ _
      · exact hs.2 j
    · exact key _ rfl hs.2
  | move i =>
    rcases hs.2 i with h | h
    · simp only [Silbot.State.step, h]
      exact ⟨trivial, hs⟩
    · have ht : (s.shape i).tail = none := hs.1.1 i
      have hm : Silbot.moveShape s.shape i .stay = s.shape i := by
        simp [Silbot.moveShape, ht]
      simp only [Silbot.State.step, h]
      refine key ⟨_, _⟩ ?_ ?_
      · show Function.update s.shape i (Silbot.moveShape s.shape i .stay) = s.shape
        rw [hm, Function.update_eq_self]
      · intro j
        show Function.update s.pending i none j = none ∨
          Function.update s.pending i none j = some .stay
        rw [Function.update_apply]
        split_ifs
        · exact Or.inl rfl
        · exact hs.2 j

/-- A calm configuration that stays constant from `t` on is scattered at `t`. -/
theorem scatterAt_of_const {ι : Type} (c : ℕ → ι → Silbot.Shape) (t : ℕ) (hcalm : Calm (c t))
    (hconst : ∀ u ≥ t, c u = c t) : Silbot.scatterAt c t := by
  unfold Silbot.scatterAt
  refine ⟨fun x hx y hy => ?_, fun u hu => by rw [hconst u hu]⟩
  rw [Silbot.support_eq_occupiedNodes] at hx hy
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  rw [Amp.occupied_of_contracted _ (hcalm.1 i), Finset.mem_singleton] at hi
  rw [Amp.occupied_of_contracted _ (hcalm.1 j), Finset.mem_singleton] at hj
  subst hi hj
  by_cases hij : i = j
  · subst hij
    exact lattice.irrefl
  · exact hcalm.2 i j hij

/-- **Calm is final**: if at time `t` every particle is contracted, the heads are pairwise
non-adjacent and no particle holds a pending expansion, then the run of the candidate has
scattered at `t` (nobody sees a neighbour, so every later Look decides `stay`). -/
theorem calm_success (w : MatterInstance) (r : Silbot.Run (Fin w.n)) (t : ℕ)
    (hc : ∀ i, ((r.state SilbotUniformGeometry.program Silbot.scatteringReading.sensing
      w.init t).shape i).contracted)
    (hadj : ∀ i j, i ≠ j → ¬ lattice.Adj
      ((r.state SilbotUniformGeometry.program Silbot.scatteringReading.sensing w.init t).shape i).head
      ((r.state SilbotUniformGeometry.program Silbot.scatteringReading.sensing w.init t).shape j).head)
    (hp : ∀ i, (r.state SilbotUniformGeometry.program Silbot.scatteringReading.sensing
      w.init t).pending i = none ∨
      (r.state SilbotUniformGeometry.program Silbot.scatteringReading.sensing
      w.init t).pending i = some .stay) :
    Silbot.successAt Silbot.scatteringReading w (fun u =>
      (r.state SilbotUniformGeometry.program Silbot.scatteringReading.sensing w.init u).shape) t := by
  have inv : ∀ k,
      (r.state SilbotUniformGeometry.program Silbot.scatteringReading.sensing w.init (t+k)).shape =
        (r.state SilbotUniformGeometry.program Silbot.scatteringReading.sensing w.init t).shape ∧
      Quiet (r.state SilbotUniformGeometry.program Silbot.scatteringReading.sensing w.init (t+k)) := by
    intro k
    induction k with
    | zero => exact ⟨rfl, ⟨hc, hadj⟩, hp⟩
    | succ k ih =>
      have h := quiet_step _ ih.2 r.orient (r.ev (t+k))
      exact ⟨h.1.trans ih.1, h.2⟩
  have hconst : ∀ u ≥ t,
      (r.state SilbotUniformGeometry.program Silbot.scatteringReading.sensing w.init u).shape =
        (r.state SilbotUniformGeometry.program Silbot.scatteringReading.sensing w.init t).shape := by
    intro u hu
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hu
    exact (inv k).1
  unfold Silbot.successAt
  exact ⟨scatterAt_of_const _ t ⟨hc, hadj⟩ hconst, trivial⟩

end MobilityMatters.Survey.ScatteringAmoebots.RowsSilbotRemaining.UniformCert
