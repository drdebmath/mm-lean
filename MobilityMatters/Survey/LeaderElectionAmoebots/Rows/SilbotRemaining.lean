module

public import MobilityMatters.Theorems.SilbotLesc.Safety
public import MobilityMatters.Theorems.SilbotLesc.Exists
public import MobilityMatters.Theorems.SilbotLesc.Engine
public import MobilityMatters.Formalization.Bound.LeaderElectionAmoebots.Silbot

@[expose] public section

/-!
# leader-election-amoebots / silbot: Algorithm LESC over the SILBOT engine

Hub task #940.  The row `obligation_DAngelo2020Silent_silbot_0` (`O(n)` rounds), as its bound
statement `Claims.leader_election_amoebots.obligation_DAngelo2020Silent_silbot_0_at_model` over
`model_silbot` (`Silbot.model _ Silbot.leaderReading`, hub task 145, coordinator 2b of
29 Nov 2026, Lean d6704b531).

Source: [DAngelo2020Silent] Algorithm 1 LESC and Theorem 1 (p. 207624: "Starting from a deeply
simply connected configuration, Algorithm LESC terminates after O(n) rounds in a configuration
in 5"), Definition 1 (p. 207623), model pp. 207621-207623.

The algorithm is the SILBOT program `lesc` (`Theorems/SilbotLesc/Defs.lean`).  Under LESC no particle
ever contracts, so the heads are fixed and the occupied nodes stay the start's (connected); the
contracted nodes shrink one particle at a time.  The proof is assembled here from the split
pieces (hub tasks 1985-1988):

| piece | statement | status |
|---|---|---|
| #1985 `Defs` | `lesc`, `targets`, `Good`, `Final`, `StaleTrace`; `lesc_decision` (view bridge) | PROVED (#1985) |
| #1986 `Safety` | `stale_safe` (P2: a stale-view trace keeps the contracted nodes good) | PROVED (#1986) |
| #1987 `Exists` | `exists_target` (P1: a good configuration not in `5` has a target) | PROVED (#1987, with #1989 `exists_good_node`) |
| #1988 `Engine` | `heads_const`, `support_const`, `Cof_zero`, `stale_trace`, `epoch_progress` | PROVED (#1988) |
| here | `rrRun`, `rr_admitted_any` (round-robin run phased and fair for every program) | PROVED |
| here | `epoch_exists`, `rounds_exist` (greedy rounds exist on a fair run) | PROVED |
| here | `clique_card_le` (pairwise adjacent nodes: at most three) | PROVED |
| here | `run_success` (after `n` rounds the contracted particles are in `5`, for good) | PROVED from the pieces |
| row | `obligation_DAngelo2020Silent_silbot_0_proved` (`time ≤ size + 1`, `C = 1`) | PROVED from the pieces |

Measure: every epoch that starts outside `5` removes a contracted particle (`exists_target`,
`epoch_progress`), so after `n` greedy rounds the contracted set is in `5`; it stays there since
it only shrinks and stays nonempty (`stale_safe`).  The size of an admitted start is `n`.
-/

namespace MobilityMatters.Survey.LeaderElectionAmoebots.SilbotLesc

open MobilityMatters MobilityMatters.Matter MobilityMatters.Assemble.Matter
open MobilityMatters.Formalization
open MobilityMatters.Survey.LeaderElectionAmoebots.Models
open scoped Classical
noncomputable section

/-! ## The round-robin run -/

/-- The **round-robin run** of `L ≥ 1` particles: the particle `k % L` looks at the step `2k`
and moves at the step `2k + 1`; a common orientation. -/
def rrRun (L : ℕ) (hL : 0 < L) : Silbot.Run (Fin L) :=
  ⟨fun t => if t % 2 = 0 then .look ⟨(t / 2) % L, Nat.mod_lt _ hL⟩
    else .move ⟨(t / 2) % L, Nat.mod_lt _ hL⟩, fun _ => ⟨0, false⟩⟩

/-- At the even step `2k` the round-robin run looks with particle `k % L`. -/
theorem rr_even (L : ℕ) (hL : 0 < L) (k : ℕ) :
    (rrRun L hL).ev (2 * k) = .look ⟨k % L, Nat.mod_lt _ hL⟩ := by
  simp [rrRun]

/-- At the odd step `2k + 1` the round-robin run moves particle `k % L`. -/
theorem rr_odd (L : ℕ) (hL : 0 < L) (k : ℕ) :
    (rrRun L hL).ev (2 * k + 1) = .move ⟨k % L, Nat.mod_lt _ hL⟩ := by
  have h1 : (2 * k + 1) % 2 ≠ 0 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp only [rrRun, h1, ite_false, h2]

/-- Under any program the round-robin run holds no decision at even steps. -/
theorem rr_ready_any (L : ℕ) (hL : 0 < L) (P : Silbot.Program) (sig : Silbot.Sensing)
    (init : Fin L → Amp) (k : ℕ) :
    ((rrRun L hL).state P sig init (2 * k)).pending = fun _ => none := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
    simp only [Silbot.Run.state, rr_even, rr_odd, Silbot.State.step, ih,
      ite_true, Function.update_self]
    funext j
    by_cases hj : j = ⟨k % L, Nat.mod_lt _ hL⟩
    · subst hj; simp
    · simp [Function.update_of_ne hj]

/-- The round-robin run is phased and fair under every program. -/
theorem rr_admitted_any (L : ℕ) (hL : 0 < L) (P : Silbot.Program) (sig : Silbot.Sensing)
    (init : Fin L → Amp) :
    Silbot.Phased (rrRun L hL) ((rrRun L hL).state P sig init) ∧ Silbot.Fair (rrRun L hL) := by
  constructor
  · intro t i
    obtain ⟨k, ht | ht⟩ : ∃ k, t = 2 * k ∨ t = 2 * k + 1 := ⟨t / 2, by omega⟩
    all_goals subst t
    · refine ⟨fun _ => by rw [rr_ready_any], fun h => ?_⟩
      rw [rr_even] at h; cases h
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [rr_odd] at h; cases h
      · rw [rr_odd] at h
        cases h
        simp [Silbot.Run.state, rr_even, Silbot.State.step, rr_ready_any]
  · intro i t
    have hi : (L * t + i.val) % L = i.val := by
      rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt i.isLt
    have hge : t ≤ L * t + i.val := le_add_right (Nat.le_mul_of_pos_left t hL)
    refine ⟨⟨2 * (L * t + i.val), by omega, ?_⟩, ⟨2 * (L * t + i.val) + 1, by omega, ?_⟩⟩
    · rw [rr_even]; congr 1; exact Fin.ext hi
    · rw [rr_odd]; congr 1; exact Fin.ext hi

/-- LESC has an admitted run on every instance with a particle. -/
theorem rr_admissible (w : MatterInstance) (hn : 0 < w.n) :
    Silbot.Admissible Silbot.leaderReading lesc w (rrRun w.n hn) :=
  ⟨trivial, rr_admitted_any w.n hn lesc _ _⟩

/-! ## Greedy rounds on a fair run -/

/-- On a fair run an epoch starts at every step. -/
theorem epoch_exists {n : ℕ} {r : Silbot.Run (Fin n)} (hf : Silbot.Fair r) (a : ℕ) :
    ∃ b, Silbot.Epoch r a b := by
  have h : ∀ i : Fin n, ∃ m, ∃ l, l ≥ a ∧ l < m ∧ r.ev l = .look i ∧ r.ev m = .move i := by
    intro i
    obtain ⟨l, hl, hle⟩ := (hf i a).1
    obtain ⟨m, hm, hme⟩ := (hf i (l + 1)).2
    exact ⟨m, l, hl, by omega, hle, hme⟩
  choose m hm using h
  refine ⟨a + 1 + Finset.univ.sup m, by omega, fun i => ?_⟩
  obtain ⟨l, hl, hlm, hle, hme⟩ := hm i
  have hle' : m i ≤ Finset.univ.sup m := Finset.le_sup (Finset.mem_univ i)
  exact ⟨l, hl, m i, hlm, by omega, hle, hme⟩

/-- On a fair run the greedy round boundaries exist for every number of rounds. -/
theorem rounds_exist {n : ℕ} {r : Silbot.Run (Fin n)} (hf : Silbot.Fair r) :
    ∀ k, ∃ u, Silbot.Rounds (Silbot.Epoch r) k u := by
  intro k
  induction k with
  | zero => exact ⟨0, .zero⟩
  | succ k ih =>
    obtain ⟨a, ha⟩ := ih
    have he : ∃ b, Silbot.Epoch r a b := epoch_exists hf a
    exact ⟨Nat.find he, .next ha (Nat.find_spec he) (fun u hu => Nat.find_min he hu)⟩

/-! ## Pairwise adjacent nodes -/

/-- If the unit vector of `d2` is that of `d1` plus the unit vector of some direction `e`, then `d2` is a neighbouring direction of `d1` (`d1 ± 1` in `ZMod 6`). Checked by `decide`. -/
theorem dir_diff : ∀ d1 d2 e : ZMod 6, dirVec d2 = dirVec d1 + dirVec e →
    d2 = d1 + 1 ∨ d2 = d1 - 1 := by
  decide

/-- If `d2` and `d3` are both neighbouring directions of `d1`, and `d3` is a neighbouring direction of `d2`, then `d2 = d3`. Checked by `decide`. -/
theorem three_dirs : ∀ d1 d2 d3 : ZMod 6, (d2 = d1 + 1 ∨ d2 = d1 - 1) →
    (d3 = d1 + 1 ∨ d3 = d1 - 1) → (d3 = d2 + 1 ∨ d3 = d2 - 1) → d2 = d3 := by
  decide

/-- **At most three pairwise adjacent nodes** on the triangular lattice. -/
theorem clique_card_le (s : Finset Node) (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → lattice.Adj x y) :
    s.card ≤ 3 := by
  by_contra hc
  push_neg at hc
  obtain ⟨a, ha⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
  have h3 : 2 < (s.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb, c, hc', d, hd, hbc, hbd, hcd⟩ := Finset.two_lt_card.mp h3
  obtain ⟨hba, hbs⟩ := Finset.mem_erase.mp hb
  obtain ⟨hca, hcs⟩ := Finset.mem_erase.mp hc'
  obtain ⟨hda, hds⟩ := Finset.mem_erase.mp hd
  obtain ⟨d1, rfl⟩ := h a ha b hbs (Ne.symm hba)
  obtain ⟨d2, rfl⟩ := h a ha c hcs (Ne.symm hca)
  obtain ⟨d3, rfl⟩ := h a ha d hds (Ne.symm hda)
  obtain ⟨e12, h12⟩ := h _ hbs _ hcs hbc
  obtain ⟨e13, h13⟩ := h _ hbs _ hds hbd
  obtain ⟨e23, h23⟩ := h _ hcs _ hds hcd
  rw [add_assoc] at h12 h13 h23
  have k12 := dir_diff d1 d2 e12 (add_left_cancel h12)
  have k13 := dir_diff d1 d3 e13 (add_left_cancel h13)
  have k23 := dir_diff d2 d3 e23 (add_left_cancel h23)
  exact hcd (by rw [three_dirs d1 d2 d3 k12 k13 k23])

/-! ## Every admitted run of LESC succeeds within `n` rounds -/

/-- The contracted particles of a run, as a finite set of particles. -/
def contractedParticles (w : MatterInstance) (r : Silbot.Run (Fin w.n)) (t : ℕ) :
    Finset (Fin w.n) :=
  Finset.univ.filter (fun i => (shapes w r t i).contracted)

/-- For an admitted start and a phased run, particle `i` is contracted at step `t` iff its (constant) head lies in the contracted-node set `Cof w r t`. -/
theorem contracted_iff {w : MatterInstance} (hw : Start w) (r : Silbot.Run (Fin w.n))
    (hph : Silbot.Phased r (r.state lesc Silbot.leaderReading.sensing w.init)) (t : ℕ)
    (i : Fin w.n) : (shapes w r t i).contracted ↔ (w.init i).head ∈ Cof w r t := by
  constructor
  · intro h
    exact ⟨i, heads_const hw r hph t i, h⟩
  · rintro ⟨j, hj, hc⟩
    rw [heads_const hw r hph t j] at hj
    by_cases hij : j = i
    · subst hij; exact hc
    · exact absurd hj (hw.2.2.1.2 j i hij).1

/-- For an admitted start and a phased run of LESC, the contracted-node set `Cof w r` only shrinks over time. -/
theorem Cof_antitone {w : MatterInstance} (hw : Start w) (r : Silbot.Run (Fin w.n))
    (hph : Silbot.Phased r (r.state lesc Silbot.leaderReading.sensing w.init)) :
    Antitone (Cof w r) := by
  obtain ⟨T, htr⟩ := stale_trace hw r hph
  apply antitone_nat_of_succ_le
  intro t
  rcases htr t with h | ⟨p, q, s, -, -, h, -⟩
  · exact h.le
  · rw [h]; exact Set.diff_subset

/-- For an admitted start, the initial contracted-node set `Cof w r 0` is `Good`: finite, nonempty and satisfying the start's connectivity condition. -/
theorem good_zero {w : MatterInstance} (hw : Start w) (r : Silbot.Run (Fin w.n)) :
    Good (Cof w r 0) := by
  rw [Cof_zero hw r]
  refine ⟨?_, ⟨(w.init ⟨0, hw.1⟩).head, ⟨⟨0, hw.1⟩, Amp.mem_occupied_head _⟩⟩, hw.2.1⟩
  refine (Set.finite_iUnion fun i => (w.init i).occupied.finite_toSet).subset ?_
  rintro x ⟨i, hi⟩
  exact Set.mem_iUnion.mpr ⟨i, hi⟩

/-- `Final` passes to nonempty subsets: a nonempty `D ⊆ C` with `C` final is final. -/
theorem final_mono {C D : Set Node} (hC : Final C) (hDC : D ⊆ C) (hD : D.Nonempty) : Final D :=
  ⟨hD, fun x hx y hy hxy => hC.2 x (hDC hx) y (hDC hy) hxy⟩

/-- **Every admitted run of LESC is in `5` after `n` greedy rounds, for good**, with the occupied
nodes connected throughout. -/
theorem run_success {w : MatterInstance} (hw : Start w) (r : Silbot.Run (Fin w.n))
    (hadm : Silbot.Admissible Silbot.leaderReading lesc w r) :
    ∃ u, Silbot.Rounds (Silbot.Epoch r) w.n u ∧
      Silbot.successAt Silbot.leaderReading w (shapes w r) u := by
  have hph : Silbot.Phased r (r.state lesc Silbot.leaderReading.sensing w.init) := hadm.2.1
  have hf : Silbot.Fair r := hadm.2.2
  obtain ⟨T, htr⟩ := stale_trace hw r hph
  have hgood : ∀ t, Good (Cof w r t) := stale_safe (good_zero hw r) htr
  have anti := Cof_antitone hw r hph
  have hcard : ∀ t, 0 < (contractedParticles w r t).card := by
    intro t
    obtain ⟨x, j, hj, hc⟩ := (hgood t).2.1
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
  have key : ∀ k u, Silbot.Rounds (Silbot.Epoch r) k u →
      Final (Cof w r u) ∨ (contractedParticles w r u).card + k ≤ w.n := by
    intro k u hku
    induction hku with
    | zero =>
      right
      have h1 := Finset.card_filter_le (Finset.univ : Finset (Fin w.n))
        (fun i => (shapes w r 0 i).contracted)
      rw [Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    | @next k a b _ he _ ih =>
      by_cases hfa : Final (Cof w r a)
      · exact Or.inl (final_mono hfa (anti he.1.le) (hgood b).2.1)
      · right
        have ih' := ih.resolve_left hfa
        have hss := epoch_progress hw r hph he (exists_target (hgood a) hfa)
        obtain ⟨x, hxa, hxb⟩ := Set.exists_of_ssubset hss
        obtain ⟨i, hi, hci⟩ := hxa
        have hsub1 : contractedParticles w r b ⊆ contractedParticles w r a := by
          intro j hj
          have hj' := (Finset.mem_filter.mp hj).2
          rw [contracted_iff hw r hph] at hj'
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (contracted_iff hw r hph a j).2 (subset_of_ssubset hss hj')⟩
        have hia : i ∈ contractedParticles w r a :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩
        have hnib : i ∉ contractedParticles w r b := by
          intro hib'
          have hib := (Finset.mem_filter.mp hib').2
          rw [contracted_iff hw r hph, ← heads_const hw r hph a i, hi] at hib
          exact hxb hib
        have hsub := (Finset.ssubset_iff_of_subset hsub1).mpr ⟨i, hia, hnib⟩
        have := Finset.card_lt_card hsub
        omega
  obtain ⟨u, hu⟩ := rounds_exist hf w.n
  have hfin : Final (Cof w r u) := by
    rcases key _ _ hu with h | h
    · exact h
    · have := hcard u; omega
  have hfinal : ∀ t ≥ u, Final (Cof w r t) :=
    fun t ht => final_mono hfin (anti ht) (hgood t).2.1
  have hconn : StaysConnected (fun t => Silbot.support (shapes w r t)) := by
    intro t
    show ConnectedShape (Silbot.support (shapes w r t))
    rw [support_const hw r hph t]; exact hw.2.1.1
  refine ⟨u, hu, ?_⟩
  show ((∀ t ≥ u, ∃ L : Finset (Fin w.n), 0 < L.card ∧ L.card ≤ 3 ∧
      ∀ p, (shapes w r t p).contracted ↔ p ∈ L) ∧
    (∀ t ≥ u, LeadersAdjacent (Silbot.electionRun (shapes w r)) t) ∧
    StaysConnected (fun t => Silbot.support (shapes w r t))) ∧
    StaysConnected (fun t => Silbot.support (shapes w r t))
  refine ⟨⟨fun t ht => ?_, fun t ht => ?_, hconn⟩, hconn⟩
  · refine ⟨contractedParticles w r t, hcard t, ?_, fun p => ?_⟩
    · have himg : ((contractedParticles w r t).image (fun i => (w.init i).head)).card =
          (contractedParticles w r t).card := by
        apply Finset.card_image_of_injOn
        intro i _ j _ hij
        by_contra hne
        exact (hw.2.2.1.2 i j hne).1 hij
      rw [← himg]
      apply clique_card_le
      intro x hx y hy hxy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      exact (hfinal t ht).2 _ ((contracted_iff hw r hph t i).1 (Finset.mem_filter.mp hi).2)
        _ ((contracted_iff hw r hph t j).1 (Finset.mem_filter.mp hj).2) hxy
    · simp [contractedParticles]
  · intro p q hpq hp hq
    have hp' : (shapes w r t p).contracted := hp
    have hq' : (shapes w r t q).contracted := hq
    show lattice.Adj (shapes w r t p).head (shapes w r t q).head
    rw [heads_const hw r hph t p, heads_const hw r hph t q]
    exact (hfinal t ht).2 _ ((contracted_iff hw r hph t p).1 hp') _
      ((contracted_iff hw r hph t q).1 hq') (hw.2.2.1.2 p q hpq).1

/-- The size of an admitted start (its occupied nodes) is the number of particles. -/
theorem config_card (w : MatterInstance) (hw : Start w) : w.config.card = w.n := by
  obtain ⟨-, -, hv, hc⟩ := hw
  have hc' : ∀ i, (w.init i).tail = none := hc
  have h1 : w.config = Finset.univ.image (fun i => (w.init i).head) := by
    unfold MatterInstance.config
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Amp.occupied_of_contracted _ (hc' _), Finset.mem_singleton]
    exact ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩
  rw [h1, Finset.card_image_of_injective _ (fun i j h => ?_), Finset.card_univ,
    Fintype.card_fin]
  by_contra hij
  exact (hv.2 i j hij).1 h

/-- LESC succeeds on every admitted run of an admitted start within `n` rounds. -/
theorem uniform_bound (w : MatterInstance) (hw : Start w) :
    Silbot.UniformBound Silbot.leaderReading lesc w false w.n := by
  refine ⟨⟨_, rr_admissible w hw.1⟩, fun r hr => ?_⟩
  obtain ⟨u, hu, hs⟩ := run_success hw r hr
  refine ⟨u, hs, ?_⟩
  show u = 0 ∨ ∃ k ≤ w.n, ∃ v ≥ u, Silbot.Rounds (Silbot.Epoch r) k v
  exact Or.inr ⟨w.n, le_rfl, u, le_rfl, hu⟩

/-- The time of LESC on an admitted start is bounded, by `n`. -/
theorem time_le (w : MatterInstance) (hw : Start w) :
    model_silbot.timeBounded lesc w ∧ model_silbot.time lesc w ≤ w.n := by
  have hub := uniform_bound w hw
  have hb : ∃ b, Silbot.UniformBound Silbot.leaderReading lesc w false b := ⟨_, hub⟩
  refine ⟨hb, ?_⟩
  show (if h : ∃ b, Silbot.UniformBound Silbot.leaderReading lesc w false b then Nat.find h
    else 0) ≤ _
  rw [dite_eq_left hb]
  exact Nat.find_min' hb hub

/-- **Row `obligation_DAngelo2020Silent_silbot_0`** ([DAngelo2020Silent], Algorithm 1 LESC and
Theorem 1, p. 207624): LESC elects one, two or three mutually adjacent contracted leaders, every
other particle expanded, the configuration connected throughout, from every admitted (simply
connected, contracted) start under every fair asynchronous SILBOT run, within `n` rounds, over
`model_silbot`. -/
theorem obligation_DAngelo2020Silent_silbot_0_proved :
    Claims.leader_election_amoebots.obligation_DAngelo2020Silent_silbot_0_at_model := by
  have hcov : ∀ w, Covers model_silbot Bound.finite 0 lesc w → Start w :=
    fun w h => (Covers_finite _ _ _ _).1 h
  show ClaimT model_silbot Bound.finite Bound.finite Bound.finite
    (Bound.bigO (fun w => model_silbot.size w))
  unfold ClaimT MeetsOn
  refine ⟨lesc, 0, ⟨Silbot.singletonWorld, (Covers_finite _ _ _ _).2
      (Silbot.singleton_admitted _ false false lesc)⟩, trivial, trivial, ?_, ?_⟩
  · show (∃ C : ℕ, ∀ w, _ → _ ≤ C * _ + C) ∧ ∀ w, _ → _
    refine ⟨⟨1, fun w hw => ?_⟩, fun w hw => (time_le w (hcov w hw)).1⟩
    have h := (time_le w (hcov w hw)).2
    show model_silbot.time lesc w ≤ 1 * w.config.card + 1
    rw [config_card w (hcov w hw)]
    omega
  · intro w hw
    exact ⟨⟨_, rr_admissible w (hcov w hw).1⟩, fun r hr =>
      (run_success (hcov w hw) r hr).elim fun u h => ⟨u, h.2⟩⟩

end

end MobilityMatters.Survey.LeaderElectionAmoebots.SilbotLesc
