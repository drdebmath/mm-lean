module

public import MobilityMatters.Survey.BfsAgents.Dispersed.Phases
public import MobilityMatters.Survey.BfsAgents.Dispersed.Shared.Helpers21

@[expose] public section

/-!
# bfs-agents / dispersed: sequential composition and the assembly of `exists_absSpec`

Piece (e) of hub task 2989: `seqStep` runs as its first phase until the common switch round, then as
its second phase; the three algorithmic pieces, taken as hypotheses, give `AbsSpec`.

| source | Lean name | status |
|---|---|---|
| composition before the switch | `seq_before` | PROVED |
| composition after the switch | `seq_after` | PROVED |
| size of a paired record | `size_pair_le` | PROVED (Shared/Helpers21.lean) |
| [Chand2025Trees] Alg. 8, Thm 5.4 (assembly from pieces (b)-(d)) | `absSpec_of_pieces` | PROVED (pieces as hypotheses) |

Construction: `seqStep step_b done_b (Nat.pair 0 ∘ encInfo ∘ info_b) (seqStep step_c done_c back step_d)`.
In the success branch of `DegBfsExists` the inner composition never switches; in the cutoff branch the
level-propagation time `C m log n` is bounded by `(C+1)·min(diam·D, m log n) + C`. Records nest two
pairs, so they have at most `4B + 12` bits for the pieces' bound `B = O(log n)`.
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- One more round of `runFrom` applies `absNext` to the configuration after the previous rounds (definitional unfolding). -/
theorem asm_runFrom_succ (step : Step) (w : GraphAgentInstance) (c : Fin w.team → Fin w.n × ℕ)
    (n : ℕ) (i : Fin w.team) : runFrom step w c (n + 1) i = absNext step w (runFrom step w c n) i :=
  rfl

/-- If `c'` has the same node positions as `c` and mapping the records of `c'` by `f` gives those of `c`, then the observation of robot `i` in `c'`, with its records mapped by `f`, is its observation in `c`. -/
theorem asm_absObs_map (w : GraphAgentInstance) (c c' : Fin w.team → Fin w.n × ℕ) (f : ℕ → ℕ)
    (hpos : ∀ j, (c' j).1 = (c j).1) (hrec : ∀ j, f (c' j).2 = (c j).2) (i : Fin w.team) :
    (absObs w c' i).map (fun p => (p.1, f p.2)) = absObs w c i := by
  unfold absObs
  rw [Multiset.map_map]
  simp only [hpos]
  apply Multiset.map_congr rfl
  intro j _
  simp [hrec j]

/-- A record `Nat.pair 0 x` whose first-phase part is not done (`done₁ x = false`) has `seqView` `(0, x)`: still in the first phase. -/
theorem asm_seqView_zero (done₁ : ℕ → Bool) (conv : ℕ → ℕ) (x : ℕ) (h : done₁ x = false) :
    seqView done₁ conv (Nat.pair 0 x) = (0, x) := by
  simp [seqView, Nat.unpair_pair, h]

/-- A record `Nat.pair 0 x` whose first-phase part is done (`done₁ x = true`) has `seqView` `(1, conv x)`: it has switched to the second phase with the record converted by `conv`. -/
theorem asm_seqView_zero_done (done₁ : ℕ → Bool) (conv : ℕ → ℕ) (x : ℕ) (h : done₁ x = true) :
    seqView done₁ conv (Nat.pair 0 x) = (1, conv x) := by
  simp [seqView, Nat.unpair_pair, h]

/-- A record `Nat.pair 1 x` has `seqView` `(1, x)`: records tagged `1` are already in the second phase and unchanged. -/
theorem asm_seqView_one (done₁ : ℕ → Bool) (conv : ℕ → ℕ) (x : ℕ) :
    seqView done₁ conv (Nat.pair 1 x) = (1, x) := by
  simp [seqView, Nat.unpair_pair]

/-- If `c'` has the positions of `c` and every record of `c'` views as `(0, ·)` of the record of `c`, then one `seqStep` round from `c'` is one round of `step₁` from `c`, with the new record tagged `0`. -/
theorem asm_absNext_seq_first (step₁ : Step) (done₁ : ℕ → Bool) (conv : ℕ → ℕ) (step₂ : Step)
    (w : GraphAgentInstance) (c c' : Fin w.team → Fin w.n × ℕ)
    (hpos : ∀ j, (c' j).1 = (c j).1) (hv : ∀ j, seqView done₁ conv (c' j).2 = (0, (c j).2))
    (i : Fin w.team) :
    absNext (seqStep step₁ done₁ conv step₂) w c' i =
      ((absNext step₁ w c i).1, Nat.pair 0 (absNext step₁ w c i).2) := by
  have hobs := asm_absObs_map w c c' (fun r => (seqView done₁ conv r).2) hpos
    (fun j => by rw [hv j]) i
  have hvi := hv i
  have hpi := hpos i
  unfold absNext seqStep
  simp only [hvi, hpi, hobs]
  simp

theorem asm_absNext_seq_second (step₁ : Step) (done₁ : ℕ → Bool) (conv : ℕ → ℕ) (step₂ : Step)
    (w : GraphAgentInstance) (c c' : Fin w.team → Fin w.n × ℕ)
    (hpos : ∀ j, (c' j).1 = (c j).1) (hv : ∀ j, seqView done₁ conv (c' j).2 = (1, (c j).2))
    (i : Fin w.team) :
    absNext (seqStep step₁ done₁ conv step₂) w c' i =
      ((absNext step₂ w c i).1, Nat.pair 1 (absNext step₂ w c i).2) := by
  have hobs := asm_absObs_map w c c' (fun r => (seqView done₁ conv r).2) hpos
    (fun j => by rw [hv j]) i
  have hvi := hv i
  have hpi := hpos i
  unfold absNext seqStep
  simp only [hvi, hpi, hobs]
  simp

/-- Before the switch the composed run is the first phase, tagged `0`. -/
theorem seq_before (step₁ : Step) (done₁ : ℕ → Bool) (conv : ℕ → ℕ) (step₂ : Step)
    (w : GraphAgentInstance) (c₀ : Fin w.team → Fin w.n × ℕ) (T : ℕ)
    (h : ∀ t < T, ∀ i, done₁ (runFrom step₁ w c₀ t i).2 = false) :
    ∀ t ≤ T, ∀ i, runFrom (seqStep step₁ done₁ conv step₂) w
        (fun j => ((c₀ j).1, Nat.pair 0 (c₀ j).2)) t i =
      ((runFrom step₁ w c₀ t i).1, Nat.pair 0 (runFrom step₁ w c₀ t i).2) := by
  intro t
  induction t with
  | zero => intro _ i; rfl
  | succ t ih =>
    intro ht i
    have ih' := ih (by omega)
    show absNext _ w _ i = ((absNext step₁ w _ i).1, Nat.pair 0 (absNext step₁ w _ i).2)
    apply asm_absNext_seq_first
    · intro j; rw [ih' j]
    · intro j; rw [ih' j]; exact asm_seqView_zero _ _ _ (h t (by omega) j)

/-- From the switch round `T` on, the composed run is the second phase started from the first
phase's configuration in round `T` with the records converted by `conv`. -/
theorem seq_after (step₁ : Step) (done₁ : ℕ → Bool) (conv : ℕ → ℕ) (step₂ : Step)
    (w : GraphAgentInstance) (c₀ : Fin w.team → Fin w.n × ℕ) (T : ℕ)
    (h : PhaseEnds step₁ done₁ w c₀ T) :
    ∀ t i,
      (runFrom (seqStep step₁ done₁ conv step₂) w (fun j => ((c₀ j).1, Nat.pair 0 (c₀ j).2))
          (T + t) i).1 =
        (runFrom step₂ w (fun j => ((runFrom step₁ w c₀ T j).1,
          conv (runFrom step₁ w c₀ T j).2)) t i).1 ∧
      seqView done₁ conv (runFrom (seqStep step₁ done₁ conv step₂) w
          (fun j => ((c₀ j).1, Nat.pair 0 (c₀ j).2)) (T + t) i).2 =
        (1, (runFrom step₂ w (fun j => ((runFrom step₁ w c₀ T j).1,
          conv (runFrom step₁ w c₀ T j).2)) t i).2) := by
  intro t
  induction t with
  | zero =>
    intro i
    have hb := seq_before step₁ done₁ conv step₂ w c₀ T h.1 T le_rfl i
    simp only [Nat.add_zero, hb]
    exact ⟨rfl, asm_seqView_zero_done _ _ _ (h.2 i)⟩
  | succ t ih =>
    intro i
    rw [show T + (t + 1) = T + t + 1 from rfl, asm_runFrom_succ, asm_runFrom_succ,
      asm_absNext_seq_second step₁ done₁ conv step₂ w _ _ (fun j => (ih j).1)
      (fun j => (ih j).2) i]
    exact ⟨rfl, asm_seqView_one _ _ _⟩

/-- The first phase's starting configuration with the records tagged `0`. -/
def asmTag0 (w : GraphAgentInstance) (c₀ : Fin w.team → Fin w.n × ℕ) :
    Fin w.team → Fin w.n × ℕ :=
  fun j => ((c₀ j).1, Nat.pair 0 (c₀ j).2)

/-- The second phase's starting configuration (`seq_after`). -/
def asmConv (step₁ : Step) (conv : ℕ → ℕ) (w : GraphAgentInstance)
    (c₀ : Fin w.team → Fin w.n × ℕ) (T : ℕ) : Fin w.team → Fin w.n × ℕ :=
  fun j => ((runFrom step₁ w c₀ T j).1, conv (runFrom step₁ w c₀ T j).2)

theorem asm_seq_after (step₁ : Step) (done₁ : ℕ → Bool) (conv : ℕ → ℕ) (step₂ : Step)
    (w : GraphAgentInstance) (c₀ : Fin w.team → Fin w.n × ℕ) (T : ℕ)
    (h : PhaseEnds step₁ done₁ w c₀ T) (t : ℕ) (i : Fin w.team) :
    (runFrom (seqStep step₁ done₁ conv step₂) w (asmTag0 w c₀) (T + t) i).1 =
        (runFrom step₂ w (asmConv step₁ conv w c₀ T) t i).1 ∧
      seqView done₁ conv (runFrom (seqStep step₁ done₁ conv step₂) w (asmTag0 w c₀) (T + t) i).2 =
        (1, (runFrom step₂ w (asmConv step₁ conv w c₀ T) t i).2) :=
  seq_after step₁ done₁ conv step₂ w c₀ T h t i

theorem asm_seq_before (step₁ : Step) (done₁ : ℕ → Bool) (conv : ℕ → ℕ) (step₂ : Step)
    (w : GraphAgentInstance) (c₀ : Fin w.team → Fin w.n × ℕ) (T : ℕ)
    (h : ∀ t < T, ∀ i, done₁ (runFrom step₁ w c₀ t i).2 = false) (t : ℕ) (ht : t ≤ T)
    (i : Fin w.team) :
    runFrom (seqStep step₁ done₁ conv step₂) w (asmTag0 w c₀) t i =
      ((runFrom step₁ w c₀ t i).1, Nat.pair 0 (runFrom step₁ w c₀ t i).2) :=
  seq_before step₁ done₁ conv step₂ w c₀ T h t ht i

theorem asm_rec_after (step₁ : Step) (done₁ : ℕ → Bool) (conv : ℕ → ℕ) (step₂ : Step)
    (w : GraphAgentInstance) (c₀ : Fin w.team → Fin w.n × ℕ) (T : ℕ)
    (h : PhaseEnds step₁ done₁ w c₀ T) (t : ℕ) (i : Fin w.team) :
    (runFrom (seqStep step₁ done₁ conv step₂) w (asmTag0 w c₀) (T + t + 1) i).2 =
      Nat.pair 1 (runFrom step₂ w (asmConv step₁ conv w c₀ T) (t + 1) i).2 := by
  have ha := asm_seq_after step₁ done₁ conv step₂ w c₀ T h
  rw [asm_runFrom_succ, asm_absNext_seq_second step₁ done₁ conv step₂ w _ _ (fun j => (ha t j).1)
    (fun j => (ha t j).2) i]
  rfl

theorem asm_never (step₁ : Step) (done₁ : ℕ → Bool) (conv : ℕ → ℕ) (step₂ : Step)
    (w : GraphAgentInstance) (c₀ : Fin w.team → Fin w.n × ℕ)
    (hn : ∀ t i, done₁ (runFrom step₁ w c₀ t i).2 = false) (t : ℕ) (i : Fin w.team) :
    runFrom (seqStep step₁ done₁ conv step₂) w (asmTag0 w c₀) t i =
      ((runFrom step₁ w c₀ t i).1, Nat.pair 0 (runFrom step₁ w c₀ t i).2) :=
  asm_seq_before step₁ done₁ conv step₂ w c₀ (t + 1) (fun s _ => hn s) t (by omega) i

theorem asm_bfs_after (step₁ : Step) (done₁ : ℕ → Bool) (conv : ℕ → ℕ) (step₂ : Step)
    (out₁ out₂ : Out) (w : GraphAgentInstance) (c₀ : Fin w.team → Fin w.n × ℕ) (T T₂ : ℕ)
    (h : PhaseEnds step₁ done₁ w c₀ T) (hb : BfsFrom step₂ out₂ w (asmConv step₁ conv w c₀ T) T₂) :
    BfsFrom (seqStep step₁ done₁ conv step₂) (seqOut done₁ conv out₁ out₂) w (asmTag0 w c₀)
      (T + T₂) := by
  obtain ⟨r, parent, htree, hp⟩ := hb
  refine ⟨r, parent, htree, fun t ht => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s, t = T + s := ⟨t - T, by omega⟩
  have ha := asm_seq_after step₁ done₁ conv step₂ w c₀ T h s
  have e1 : (fun i => (runFrom (seqStep step₁ done₁ conv step₂) w (asmTag0 w c₀) (T + s) i).1) =
      fun i => (runFrom step₂ w (asmConv step₁ conv w c₀ T) s i).1 := funext fun i => (ha i).1
  have e2 : outOf (seqOut done₁ conv out₁ out₂) w
        (runFrom (seqStep step₁ done₁ conv step₂) w (asmTag0 w c₀) (T + s)) =
      outOf out₂ w (runFrom step₂ w (asmConv step₁ conv w c₀ T) s) := by
    funext i
    have h1 := (ha i).1
    have h2 := (ha i).2
    unfold outOf seqOut
    rw [h1, h2]
    rfl
  rw [e1, e2]
  exact hp s (by omega)

theorem asm_bfs_never (step₁ : Step) (done₁ : ℕ → Bool) (conv : ℕ → ℕ) (step₂ : Step)
    (out₁ out₂ : Out) (w : GraphAgentInstance) (c₀ : Fin w.team → Fin w.n × ℕ) (T : ℕ)
    (hn : ∀ t i, done₁ (runFrom step₁ w c₀ t i).2 = false) (hb : BfsFrom step₁ out₁ w c₀ T) :
    BfsFrom (seqStep step₁ done₁ conv step₂) (seqOut done₁ conv out₁ out₂) w (asmTag0 w c₀) T := by
  obtain ⟨r, parent, htree, hp⟩ := hb
  refine ⟨r, parent, htree, fun t ht => ?_⟩
  have ha := asm_never step₁ done₁ conv step₂ w c₀ hn t
  have e1 : (fun i => (runFrom (seqStep step₁ done₁ conv step₂) w (asmTag0 w c₀) t i).1) =
      fun i => (runFrom step₁ w c₀ t i).1 := funext fun i => by rw [ha i]
  have e2 : outOf (seqOut done₁ conv out₁ out₂) w
        (runFrom (seqStep step₁ done₁ conv step₂) w (asmTag0 w c₀) t) =
      outOf out₁ w (runFrom step₁ w c₀ t) := by
    funext i
    unfold outOf seqOut
    rw [ha i]
    simp only [asm_seqView_zero _ _ _ (hn t i)]
    rfl
  rw [e1, e2]
  exact hp t ht

theorem asm_size_tag (a x B : ℕ) (ha : a ≤ 1) (hx : Nat.size x ≤ B) :
    Nat.size (Nat.pair a x) ≤ 2 * B + 4 := by
  have h1 := size_pair_le a x
  have h2 : Nat.size a ≤ 1 := by
    rw [Nat.size_le]; omega
  omega

theorem asm_rec_bound_after (step₁ : Step) (done₁ : ℕ → Bool) (conv : ℕ → ℕ) (step₂ : Step)
    (w : GraphAgentInstance) (c₀ : Fin w.team → Fin w.n × ℕ) (T B : ℕ)
    (h : PhaseEnds step₁ done₁ w c₀ T) (h1 : RecBound step₁ w c₀ T B)
    (h2 : RecBoundAll step₂ w (asmConv step₁ conv w c₀ T) B) :
    RecBoundAll (seqStep step₁ done₁ conv step₂) w (asmTag0 w c₀) (2 * B + 4) := by
  intro t i
  by_cases ht : t ≤ T
  · rw [asm_seq_before step₁ done₁ conv step₂ w c₀ T h.1 t ht i]
    exact asm_size_tag 0 _ B (by omega) (h1 t ht i)
  · obtain ⟨s, rfl⟩ : ∃ s, t = T + s + 1 := ⟨t - T - 1, by omega⟩
    rw [asm_rec_after step₁ done₁ conv step₂ w c₀ T h s i]
    exact asm_size_tag 1 _ B le_rfl (h2 _ i)

theorem asm_rec_bound_never (step₁ : Step) (done₁ : ℕ → Bool) (conv : ℕ → ℕ) (step₂ : Step)
    (w : GraphAgentInstance) (c₀ : Fin w.team → Fin w.n × ℕ) (B : ℕ)
    (hn : ∀ t i, done₁ (runFrom step₁ w c₀ t i).2 = false) (h1 : RecBoundAll step₁ w c₀ B) :
    RecBoundAll (seqStep step₁ done₁ conv step₂) w (asmTag0 w c₀) (2 * B + 4) := by
  intro t i
  rw [asm_never step₁ done₁ conv step₂ w c₀ hn t i]
  exact asm_size_tag 0 _ B (by omega) (h1 t i)

theorem asm_recBound_mono {step : Step} {w : GraphAgentInstance} {c₀ : Fin w.team → Fin w.n × ℕ}
    {T B B' : ℕ} (h : RecBound step w c₀ T B) (hB : B ≤ B') : RecBound step w c₀ T B' :=
  fun t ht i => le_trans (h t ht i) hB

theorem asm_recBoundAll_mono {step : Step} {w : GraphAgentInstance}
    {c₀ : Fin w.team → Fin w.n × ℕ} {B B' : ℕ} (h : RecBoundAll step w c₀ B) (hB : B ≤ B') :
    RecBoundAll step w c₀ B' :=
  fun t i => le_trans (h t i) hB

theorem asm_lin_le (C E L : ℕ) (h : C ≤ E) : C * L + C ≤ E * L + E := by
  have := Nat.mul_le_mul_right L h
  omega

/-- **Assembly** ([Chand2025Trees] Alg. 8, Thm 5.4): leader election, then the O(diam·Δ) BFS with
the cutoff, then (on the cutoff) level propagation, composed by `seqStep`, meet `AbsSpec`. -/
theorem absSpec_of_pieces (hb : LeaderPhaseExists) (hc : DegBfsExists) (hd : LevelBfsExists) :
    ∃ step : Step, ∃ out : Out, ∃ C : ℕ, AbsSpec step out C := by
  obtain ⟨sb, db, ib, Cb, hB⟩ := hb
  obtain ⟨sc, oc, dc, bc, Cc, hC⟩ := hc
  obtain ⟨sd, od, Cd, hD⟩ := hd
  let conv : ℕ → ℕ := fun r => Nat.pair 0 (encInfo (ib r))
  obtain ⟨E, hE⟩ : ∃ E, E = Cb + Cc + Cd := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = Cd * (Cc + 1) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = Cb + Cc + P + 4 * E + 12 := ⟨_, rfl⟩
  refine ⟨seqStep sb db conv (seqStep sc dc bc sd),
    seqOut db conv (fun _ _ _ => none) (seqOut dc bc oc od), K, ?_⟩
  intro w hw
  let c0 : Fin w.team → Fin w.n × ℕ := homeConf w fun _ => 0
  obtain ⟨Tb, hTb, hPb, hposb, hpost, hrecb⟩ := hB w hw
  let info : Fin w.team → LeaderInfo := fun i => ib (runFrom sb w c0 Tb i).2
  let ci : Fin w.team → Fin w.n × ℕ := homeConf w fun i => encInfo (info i)
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.log2 w.n := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B', B' = E * L + E := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M,
      min (graphDiameter w.H * w.D) (instanceEdges w * Nat.log2 (instanceSize w)) = M :=
    ⟨_, rfl⟩
  have hBle : ∀ C', C' ≤ E → C' * Nat.log2 w.n + C' ≤ B' := by
    intro C' hC'
    rw [hB', hL]
    exact asm_lin_le _ _ _ hC'
  -- the inner composition (the two BFS strategies)
  have hinner : ∃ T₂, T₂ ≤ Cc * M + Cc + (P * M + P) ∧
      BfsFrom (seqStep sc dc bc sd) (seqOut dc bc oc od) w (asmTag0 w ci) T₂ ∧
      RecBoundAll (seqStep sc dc bc sd) w (asmTag0 w ci) (2 * B' + 4) := by
    obtain ⟨Tc, hTc, hcases⟩ := hC w hw info hpost
    rw [hM] at hTc
    rcases hcases with ⟨hn, hbfs, hrec⟩ | ⟨hPc, hposc, hback, hcut, hrecc⟩
    · refine ⟨Tc, by omega, asm_bfs_never sc dc bc sd oc od w ci Tc hn hbfs, ?_⟩
      exact asm_rec_bound_never sc dc bc sd w ci B' hn
        (asm_recBoundAll_mono hrec (hBle _ (by omega)))
    · obtain ⟨Td, hTd, hbfsd, hrecd⟩ := hD w hw info hpost
      have hci : asmConv sc bc w ci Tc = ci := by
        funext j
        simp only [asmConv, hposc j, hback j, ci, homeConf]
      have hX : instanceEdges w * Nat.log2 (instanceSize w) ≤ (Cc + 1) * M + Cc := by
        rw [← hM]
        rcases min_choice (graphDiameter w.H * w.D)
            (instanceEdges w * Nat.log2 (instanceSize w)) with hm | hm <;>
          rw [hm, Nat.add_mul, Nat.one_mul] <;> omega
      have hTd' : Td ≤ P * M + P := by
        have h1 := Nat.mul_le_mul_left Cd hX
        have h2 : Cd * ((Cc + 1) * M + Cc) + Cd = P * M + P := by
          rw [hP]; ring
        omega
      refine ⟨Tc + Td, by omega, ?_, ?_⟩
      · exact asm_bfs_after sc dc bc sd oc od w ci Tc Td hPc (by rw [hci]; exact hbfsd)
      · refine asm_rec_bound_after sc dc bc sd w ci Tc B' hPc
          (asm_recBound_mono hrecc (hBle _ (by omega))) ?_
        rw [hci]
        exact asm_recBoundAll_mono hrecd (hBle _ (by omega))
  obtain ⟨T₂, hT₂, hbfs₂, hrec₂⟩ := hinner
  have hconv : asmConv sb conv w c0 Tb = asmTag0 w ci := by
    funext j
    simp only [asmConv, asmTag0, hposb j, ci, homeConf, conv, info, c0]
  have hrun : ∀ t, absRun (seqStep sb db conv (seqStep sc dc bc sd)) w t =
      runFrom (seqStep sb db conv (seqStep sc dc bc sd)) w (asmTag0 w c0) t := by
    intro t
    rw [absRun_eq_runFrom]
    rfl
  have hbfs := asm_bfs_after sb db conv (seqStep sc dc bc sd) (fun _ _ _ => none)
    (seqOut dc bc oc od) w c0 Tb T₂ hPb (by rw [hconv]; exact hbfs₂)
  have hrec := asm_rec_bound_after sb db conv (seqStep sc dc bc sd) w c0 Tb (2 * B' + 4) hPb
    (asm_recBound_mono hrecb (by have := hBle Cb (by omega); omega))
    (by rw [hconv]; exact hrec₂)
  refine ⟨?_, ?_⟩
  · obtain ⟨r, parent, htree, hp⟩ := hbfs
    refine ⟨Tb + T₂, ?_, r, parent, htree, fun t ht => ?_⟩
    · have htb : timeBound w = M + instanceSize w * Nat.log2 (instanceSize w) +
          w.D * Nat.log2 (instanceSize w) ^ 2 := by rw [← hM]; rfl
      have h1 := Nat.mul_le_mul_left Cb (show instanceSize w * Nat.log2 (instanceSize w) +
          w.D * Nat.log2 (instanceSize w) ^ 2 ≤ timeBound w by omega)
      have h2 := Nat.mul_le_mul_left Cc (show M ≤ timeBound w by omega)
      have h3 := Nat.mul_le_mul_left P (show M ≤ timeBound w by omega)
      have h4 : K * timeBound w = Cb * timeBound w + Cc * timeBound w + P * timeBound w +
          (4 * E + 12) * timeBound w := by rw [hK]; ring
      omega
    · have e : absOut (seqStep sb db conv (seqStep sc dc bc sd))
          (seqOut db conv (fun _ _ _ => none) (seqOut dc bc oc od)) w t =
          outOf (seqOut db conv (fun _ _ _ => none) (seqOut dc bc oc od)) w
            (runFrom (seqStep sb db conv (seqStep sc dc bc sd)) w (asmTag0 w c0) t) := by
        funext i
        simp only [absOut, outOf, hrun]
      rw [e, hrun]
      exact hp t ht
  · intro t i
    rw [hrun]
    refine le_trans (hrec t i) ?_
    have h1 := Nat.mul_le_mul_right (Nat.log2 w.n) (show 4 * E ≤ K by omega)
    have h2 : 4 * E * Nat.log2 w.n = 4 * (E * Nat.log2 w.n) := by ring
    rw [hB', hL]
    omega

end MobilityMatters.Survey.BfsAgents.DispersedAbs
