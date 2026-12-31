module

public import MobilityMatters.Survey.ScatteringAmoebots.Models.Silbot
public import MobilityMatters.Survey.ScatteringAmoebots.Rows.SilbotRemaining.UniformGeometry
public import MobilityMatters.Survey.ScatteringAmoebots.Rows.SilbotRemaining.UniformCalm
public import MobilityMatters.Survey.ScatteringAmoebots.Rows.SilbotRemaining.UniformAbsGraph
public import MobilityMatters.Survey.ScatteringAmoebots.Rows.SilbotRemaining.UniformAbsFair

@[expose] public section

/-!
# The uniform SILBOT candidate: every interacting 3-particle start scatters (hub #3147 piece)

| Source | Lean | Status |
| --- | --- | --- |
| #2005 route (notes 11222/11223), candidate of #2017 | `interacting_scatters` | PROVED (from the sorry-free subtask files #3155 `UniformAbstract`, #3156 `UniformAbsGraph`, #3157 `UniformAbsFair`) |

Proof (hub #3150). The reservation abstraction `UniformAbs.absOf` keeps the heads and the
reserved node of each particle (tail of an expanded particle, target of a pending expansion
of a contracted one). Every event is a no-op or one abstract Reserve/Commit step
(`UniformAbs.abs_step`, #3155), so the abstraction of the run stays in the abstract graph
reachable from the start, whose states are good and carry a strict rank, and whose sinks are
settled (`UniformAbs.reach_good`, `reach_rank`, `reach_sink_settled`, #3156). The rank never
rises and drops at every change, so the abstraction is constant from its minimum time `T` on;
on a fair phased run a constant abstraction is a sink (`UniformAbs.stable_is_sink`, #3157).
A settled sink has every particle contracted at pairwise non-adjacent heads, the shapes are
constant from `T`, and `UniformCert.scatterAt_of_const` (#3148) gives success at `T`.
-/

namespace MobilityMatters.Survey.ScatteringAmoebots.RowsSilbotRemaining.UniformCert
open MobilityMatters.Formalization MobilityMatters.Assemble.Matter MobilityMatters.Matter
open MobilityMatters.Survey.ScatteringAmoebots.Models

theorem interacting_scatters (w : MatterInstance) (hn : w.n = 3)
    (hw : model_silbot.admits SilbotUniformGeometry.program w)
    (hnear : ∀ i j k : Fin w.n, i ≠ j → k ≠ i → k ≠ j →
      lattice.Adj (w.init i).head (w.init j).head →
      ∃ x ∈ [(w.init i).head, (w.init j).head], lattice.Adj (w.init k).head x ∨
        ∃ z, lattice.Adj (w.init k).head z ∧ lattice.Adj z x)
    (r : Silbot.Run (Fin w.n))
    (hr : Silbot.Admissible Silbot.scatteringReading SilbotUniformGeometry.program w r) :
    ∃ t, Silbot.successAt Silbot.scatteringReading w (fun u =>
      (r.state SilbotUniformGeometry.program Silbot.scatteringReading.sensing w.init u).shape) t := by
  classical
  have hvalid : Silbot.Valid w.init := hw.2.2.1
  have hcon : ∀ i, (w.init i).tail = none := hw.2.2.2
  set S := fun u => r.state SilbotUniformGeometry.program Silbot.scatteringReading.sensing
    w.init u with hS
  set h0 : Fin w.n → Node := fun i => (w.init i).head with hh0
  have hdist : ∀ i j, i ≠ j → h0 i ≠ h0 j := fun i j hij => (hvalid.2 i j hij).1
  have habs0 : UniformAbs.absOf (S 0) = ⟨h0, fun _ => none⟩ := by
    simp only [hS, Silbot.Run.state, UniformAbs.absOf, hh0]
    congr 1
    funext i
    rw [hcon i]
  have hreach : ∀ t, Relation.ReflTransGen (UniformAbs.AStep r.orient) ⟨h0, fun _ => none⟩
      (UniformAbs.absOf (S t)) := by
    intro t
    induction t with
    | zero => rw [habs0]
    | succ t ih =>
      have hg := UniformAbs.reach_good w.n hn r.orient h0 hdist hnear _ ih
      rcases UniformAbs.abs_step (S t) r.orient (r.ev t) hg with h | h
      · have : UniformAbs.absOf (S (t+1)) = UniformAbs.absOf (S t) := h
        rw [this]; exact ih
      · exact ih.tail h
  have hgood : ∀ t, UniformAbs.Good (UniformAbs.absOf (S t)) := fun t =>
    UniformAbs.reach_good w.n hn r.orient h0 hdist hnear _ (hreach t)
  obtain ⟨rank, hrank⟩ := UniformAbs.reach_rank w.n hn r.orient h0 hdist hnear
  -- the rank never increases and drops at every change of the abstraction
  have hmono : ∀ t, rank (UniformAbs.absOf (S (t+1))) ≤ rank (UniformAbs.absOf (S t)) ∧
      (UniformAbs.absOf (S (t+1)) ≠ UniformAbs.absOf (S t) →
        rank (UniformAbs.absOf (S (t+1))) < rank (UniformAbs.absOf (S t))) := by
    intro t
    rcases UniformAbs.abs_step (S t) r.orient (r.ev t) (hgood t) with h | h
    · have : UniformAbs.absOf (S (t+1)) = UniformAbs.absOf (S t) := h
      exact ⟨this ▸ le_rfl, fun hne => absurd this hne⟩
    · have := hrank _ _ (hreach t) h
      exact ⟨this.le, fun _ => this⟩
  have hex : ∃ k, ∃ t, rank (UniformAbs.absOf (S t)) = k := ⟨_, 0, rfl⟩
  obtain ⟨T, hT⟩ := Nat.find_spec hex
  have hmin : ∀ t, Nat.find hex ≤ rank (UniformAbs.absOf (S t)) :=
    fun t => Nat.find_min' hex ⟨t, rfl⟩
  have hconst : ∀ t ≥ T, UniformAbs.absOf (S t) = UniformAbs.absOf (S T) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t _ ih =>
      by_contra hne
      have hne' : UniformAbs.absOf (S (t+1)) ≠ UniformAbs.absOf (S t) := by
        rw [ih]; exact hne
      have h1 := (hmono t).2 hne'
      rw [ih, hT] at h1
      exact absurd (hmin (t+1)) (not_le.mpr h1)
  have hsink := UniformAbs.stable_is_sink w r hr hgood T hconst
  have hset := UniformAbs.reach_sink_settled w.n hn r.orient h0 hdist hnear _ (hreach T) hsink
  refine ⟨T, ?_⟩
  -- the shapes are the settled heads, contracted, from `T` on
  have hshape : ∀ t ≥ T, (S t).shape = (S T).shape := by
    intro t ht
    funext i
    have hc := congrArg UniformAbs.AState.head (hconst t ht)
    have hd := congrArg UniformAbs.AState.target (hconst t ht)
    have hhead : ((S t).shape i).head = ((S T).shape i).head := congrFun hc i
    have htT : ∀ u, UniformAbs.AState.target (UniformAbs.absOf (S u)) i = none →
        ((S u).shape i).tail = none := by
      intro u hu
      simp only [UniformAbs.absOf] at hu
      split at hu <;> simp_all
    have h1 := htT T (hset.1 i)
    have h2 := htT t (by rw [hd]; exact hset.1 i)
    cases hs : (S t).shape i
    cases hs' : (S T).shape i
    simp only [hs, hs'] at hhead h1 h2
    simp [hhead, h1, h2]
  refine ⟨UniformCert.scatterAt_of_const (fun u => (S u).shape) T ⟨fun i => ?_, fun i j _ => ?_⟩
    hshape, trivial⟩
  · have := hset.1 i
    simp only [UniformAbs.absOf] at this
    show ((S T).shape i).tail = none
    split at this <;> simp_all
  · exact hset.2 i j

end MobilityMatters.Survey.ScatteringAmoebots.RowsSilbotRemaining.UniformCert
