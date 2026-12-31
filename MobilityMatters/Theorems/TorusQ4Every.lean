module

public import MobilityMatters.Theorems.TorusQ4Torus
public import MobilityMatters.Assemble.LuminousTorus.TorusFsyncPerpetualPhi2
public import MobilityMatters.Assemble.LuminousTorus.TorusFsyncPerpetualChiralityPhi2

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# Four oblivious robots explore every torus with `φ = 2`, without chirality

**Linkage to the survey (artifact audit, hub task 331).**  Class: a proof of generated rows.
`result_torus_fsync_perpetual_phi2` and `result_torus_fsync_perpetual_chirality_phi2` state the rows
`obligation_Darwich2023Torus_torus_fsync_perpetual_phi2_1` and
`obligation_Darwich2023Torus_torus_fsync_perpetual_chirality_phi2_1` (used as such by
`Survey/ExplorationLuminous/GeneratedTorus.lean`), and `open_torus_fsync_perpetual_phi2_refuted`
answers the open question
`exploration-luminous/torus-fsync-perpetual-phi2/open/content-bd3e8624036ebc2db32b6eb4956273a73e714483dedaf40ef4f57157ca31187f`
(`GeneratedTorus.open_phi2_answered`); `q4_solves` also gives the non-vacuity witnesses of
`GeneratedTorusLower.lean` and `GeneratedTorusOneColour.lean`.  Reachable (root import).

The algorithm **Q4** of the report `proof/torus-four-oblivious-phi2.md` (four oblivious robots,
`φ = 2`) **explores every `C × R` torus with `C, R ≥ 9` perpetually**, with exclusivity, under
every admissible scheduler of the torus model of `Assemble/LuminousTorus.lean`, without chirality
(the eight frames) and with chirality (the four rotations): `q4_solves`.

This replaces the machine check of one torus (`Theorems/TorusFourObliviousPhi2.lean`, the
`9 × 9` torus) by a proof for every torus.  The proof follows Section 4.3 of the report:

* **exclusivity** (`phase_all`, `phase_inj`, `phase_step`): every configuration of the run is
  in a meeting (one of the enumerated plane configurations) or travelling;
* **Lemmas 1–3** (travel, meetings, the window): `travel_run`, `meeting_run` (the four meetings
  are enumerated on the plane by `decide`, `meetOK_all`), `half_cycle`;
* **Lemma 4** (full laps): `full_cycle`, from the check `lapOK_A`;
* **the macro automaton** (`cycle`): from an approach state `A` or `A'` with the landmark at
  `L`, the next approach state of type `A` or `A'` has its landmark at `L + Δ`, `Δ` one of
  `(-3, 0)`, `(-2, 1)`, `(0, 3)`, `(-1, 2)`, after a full lap of three lines;
* **the drift and the two sweeps** (`sweep`): the row index `ρ` and the column index `κ` of the
  report; their total progress is at least two per cycle, so the rows or the columns are swept
  completely, again and again (`q4_explores`).
-/

namespace MobilityMatters.Theorems.TorusQ4Every

open MobilityMatters.Assemble.LuminousTorus MobilityMatters.Theorems.TorusQ4Local
  MobilityMatters.Theorems.TorusQ4Torus

variable {C R : ℕ}

/-- The side of the torus along the direction of travel, as a natural number. -/
def trackN (m : Mac) (C R : ℕ) : ℕ :=
  match m with
  | .A => C
  | .B => C
  | .A' => R
  | .B' => R

lemma trackN_eq (m : Mac) : (trackN m C R : ℤ) = m.track C R := by cases m <;> rfl

lemma trackN_ge (hC : 9 ≤ C) (hR : 9 ≤ R) (m : Mac) : 9 ≤ trackN m C R := by
  cases m <;> simp [trackN] <;> omega

lemma proj_lap_mul (m : Mac) (w : ℤ) :
    proj C R (w * (m.lap C R).1, w * (m.lap C R).2) = 0 := by
  cases m <;> simp [Mac.lap, Mac.track, Mac.dir, proj]

section run

variable (C R) (F : List (Fin 8)) (hF : F = allFrames ∨ F = rotFrames) (hC : 9 ≤ C) (hR : 9 ≤ R)
  (σ : ℕ → Fin 4 → Fin 8) (hσ : AdmissibleT F q4Algo C R σ)

/-- The run of Q4 under the scheduler `σ`. -/
abbrev run (t : ℕ) : TConfig C R 1 4 := runT F q4Algo C R σ t

lemma run_succ (t : ℕ) : run C R F σ (t + 1) = qstep F (σ t) (run C R F σ t) := rfl

include hσ in
lemma adm (t : ℕ) : Adm F (run C R F σ t) (σ t) := fun i => hσ t i

include hF hC hR hσ in
/-- **Every configuration of the run is in a phase.** -/
theorem phase_all : ∀ t, Phase C R (run C R F σ t)
  | 0 => ⟨((C : ℤ) - 4, 2), Or.inr ⟨.A, (C : ℤ) - 4, by omega, by simp only [Mac.track]; omega,
      start_real hC⟩⟩
  | t + 1 => (phase_step F hF hC hR (σ t) (adm C R F σ hσ t) (phase_all t)).1

/-- The node `q` is visited between the rounds `t0` and `t1`. -/
def VisIn (t0 t1 : ℕ) (q : Pos C R) : Prop := ∃ t, t0 ≤ t ∧ t ≤ t1 ∧ ∃ i, (run C R F σ t i).pos = q

lemma VisIn.mono {t0 t1 t0' t1' : ℕ} {q : Pos C R} (h : VisIn C R F σ t0 t1 q) (h0 : t0' ≤ t0)
    (h1 : t1 ≤ t1') : VisIn C R F σ t0' t1' q := by
  obtain ⟨t, ha, hb, hv⟩ := h
  exact ⟨t, by omega, by omega, hv⟩

lemma visIn_of_real {t : ℕ} {L : P} {S : List P} (h : RealAt (run C R F σ t) L S) {v : P}
    (hv : v ∈ S) : VisIn C R F σ t t (proj C R (L + v)) := by
  obtain ⟨rel, hc, hinj, himg⟩ := h
  obtain ⟨i, rfl⟩ := (himg v).mp hv
  exact ⟨t, le_refl _, le_refl _, i, hc i⟩

include hF hC hR hσ in
/-- **A meeting, round by round** (Lemma 2 of the report): from the approach state `m`, at every
round `j ≤ E` the configuration is one of the enumerated configurations of level `j`, and the
nodes it records as visited were visited. -/
theorem meeting_run (m : Mac) (t0 : ℕ) (L : P) (h0 : RealAt (run C R F σ t0) L m.app) :
    ∀ j ≤ m.E, ∃ n ∈ levels m j, RealAt (run C R F σ (t0 + j)) L n.1 ∧
      ∀ v ∈ n.2, VisIn C R F σ t0 (t0 + j) (proj C R (L + v)) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨(m.app, m.app), app_mem m, h0, fun v hv => visIn_of_real C R F σ h0 hv⟩
  | succ j ih =>
    intro hj
    obtain ⟨n, hn, hreal, hvis⟩ := ih (by omega)
    obtain ⟨hok, hbox⟩ := meet_step_ok m j (by omega) n hn
    obtain ⟨⟨S', hS', hreal'⟩, -⟩ := step_safe F hF (σ (t0 + j)) (adm C R F σ hσ (t0 + j)) hreal hok
      (faithful_box hC hR _ hbox)
    have hreal'' : RealAt (run C R F σ (t0 + (j + 1))) L S' := hreal'
    refine ⟨_, levels_succ m j n hn S' hS', hreal'', fun v hv => ?_⟩
    rw [mem_sortP, List.mem_append] at hv
    rcases hv with hv | hv
    · exact (hvis v hv).mono C R F σ (le_refl _) (by omega)
    · exact (visIn_of_real C R F σ hreal'' hv).mono C R F σ (by omega) (le_refl _)

include hF hC hR hσ in
/-- **Travel** (Lemma 1 of the report): the triple moves one node per round towards the
landmark, until it is four steps before it. -/
theorem travel_run (m : Mac) (t0 : ℕ) (L : P) (k : ℤ) (hk : 4 ≤ k) (hk' : k ≤ m.track C R - 3)
    (h : RealAt (run C R F σ t0) L (travelSet m 0 k)) :
    ∀ s : ℕ, (s : ℤ) ≤ k - 4 → RealAt (run C R F σ (t0 + s)) L (travelSet m 0 (k - s)) := by
  intro s
  induction s with
  | zero => intro _; simpa using h
  | succ s ih =>
    intro hs
    have := (step_travel F hF hC hR (σ (t0 + s)) (adm C R F σ hσ (t0 + s)) m (k - s)
      (by push_cast at hs; omega) (by omega) (ih (by push_cast at hs; omega))).1
    have e : k - (s : ℤ) - 1 = k - ((s + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e] at this
    exact this

include hF hC hR hσ in
/-- **Half a cycle**: a meeting `m`, its exit `x`, and the travel to the next approach state
`x.1`, with the landmark at the next copy of the new landmark.  The nodes the meeting records
were visited, and so were the nodes of the travel. -/
theorem half_cycle (m : Mac) (t0 : ℕ) (L : P) (h0 : RealAt (run C R F σ t0) L m.app) :
    ∃ n ∈ levels m m.E, ∃ x ∈ m.exits, sameSet n.1 (travelSet x.1 x.2 (-3)) = true ∧
      (∀ v ∈ n.2, VisIn C R F σ t0 (t0 + m.E) (proj C R (L + v))) ∧
      RealAt (run C R F σ (t0 + m.E + (trackN x.1 C R - 7))) (L + x.2 + x.1.lap C R) x.1.app ∧
      ∀ k : ℤ, 4 ≤ k → k ≤ x.1.track C R - 3 → ∀ o ∈ x.1.shape,
        VisIn C R F σ (t0 + m.E) (t0 + m.E + (trackN x.1 C R - 7))
          (proj C R (L + x.2 + x.1.lap C R + (x.1.base + o - (k * x.1.dir.1, k * x.1.dir.2)))) := by
  obtain ⟨n, hn, hreal, hvis⟩ := meeting_run C R F hF hC hR σ hσ m t0 L h0 m.E (le_refl _)
  obtain ⟨x, hx, hsame⟩ := meet_exit m n hn
  have hrel := relift_exit hC hR (realAt_congr hreal (sameSet_iff hsame))
  have hT := trackN_ge hC hR x.1 (R := R)
  have hT' := trackN_eq x.1 (C := C) (R := R)
  have hrun := travel_run C R F hF hC hR σ hσ x.1 (t0 + m.E) _ (x.1.track C R - 3) (by omega)
    (le_refl _) hrel
  refine ⟨n, hn, x, hx, hsame, hvis, ?_, ?_⟩
  · have := hrun (trackN x.1 C R - 7) (by push_cast [Nat.cast_sub (by omega : 7 ≤ trackN x.1 C R)]; omega)
    have e : x.1.track C R - 3 - ((trackN x.1 C R - 7 : ℕ) : ℤ) = 4 := by
      push_cast [Nat.cast_sub (by omega : 7 ≤ trackN x.1 C R)]; omega
    rw [e] at this
    exact realAt_congr this (fun q => by simp only [Mac.app, mem_sortP])
  · intro k hk hk' o ho
    have hs : ((x.1.track C R - 3 - k).toNat : ℤ) = x.1.track C R - 3 - k := by
      rw [Int.toNat_of_nonneg (by omega)]
    have := hrun (x.1.track C R - 3 - k).toNat (by omega)
    rw [hs, show x.1.track C R - 3 - (x.1.track C R - 3 - k) = k by ring] at this
    have hv := visIn_of_real C R F σ this (v := x.1.base - (k * x.1.dir.1, k * x.1.dir.2) + o)
      (by rw [mem_travelSet]; exact Or.inr ⟨o, ho, by rw [zero_add]⟩)
    have e : x.1.base - (k * x.1.dir.1, k * x.1.dir.2) + o =
        x.1.base + o - (k * x.1.dir.1, k * x.1.dir.2) := by abel
    rw [e] at hv
    refine hv.mono C R F σ (by omega) ?_
    have : (x.1.track C R - 3 - k).toNat ≤ trackN x.1 C R - 7 := by omega
    omega


lemma lapOK_m (m : Mac) (hm : m = .A ∨ m = .A') :
    ∀ n ∈ levels m m.E, ∀ x ∈ m.exits, sameSet n.1 (travelSet x.1 x.2 (-3)) = true →
      ∀ q ∈ missing x.1, q + x.2 ∈ n.2 ∨ ∀ n' ∈ levels x.1 x.1.E, q ∈ n'.2 := by
  have h : lapOK m = true := by rcases hm with rfl | rfl; exacts [lapOK_A.1, lapOK_A.2]
  simp only [lapOK, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  intro n hn x hx hs q hq
  rcases h n hn x hx with h | h
  · rw [hs] at h; exact absurd h (by simp)
  · exact h q hq

lemma mem_missing (m : Mac) (o : P) (ho : o ∈ m.shape) (k : ℤ) (hk1 : -2 ≤ k) (hk2 : k ≤ 3) :
    m.base + o - (k * m.dir.1, k * m.dir.2) ∈ missing m := by
  unfold missing
  rw [List.mem_flatMap]
  refine ⟨o, ho, List.mem_map.mpr ⟨k, ?_, rfl⟩⟩
  have : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with h | h | h | h | h | h <;> simp [h]

include hF hC hR hσ in
/-- **Lemma 4 of the report (full laps), and the macro step**: from an approach state `A` or
`A'` with the landmark at `L`, the meeting exits by `x`, the next meeting (type `B`) exits by
`x'`, and the robots reach the next approach state (type `A` or `A'`) with the landmark at
`L + x.2 + x'.2`; meanwhile every node of the three lines of the lap after the first meeting
was visited. -/
theorem full_cycle (m : Mac) (hm : m = .A ∨ m = .A') (t0 : ℕ) (L : P)
    (h0 : RealAt (run C R F σ t0) L m.app) :
    ∃ x ∈ m.exits, ∃ x' ∈ x.1.exits, ∃ t' : ℕ, t0 < t' ∧
      RealAt (run C R F σ t') (L + x.2 + x'.2) x'.1.app ∧
      ∀ z : ℤ, ∀ o ∈ x.1.shape, VisIn C R F σ t0 t'
        (proj C R (L + x.2 + (x.1.base + o - (z * x.1.dir.1, z * x.1.dir.2)))) := by
  obtain ⟨n, hn, x, hx, hsame, hvis, hreal2, htrav⟩ := half_cycle C R F hF hC hR σ hσ m t0 L h0
  obtain ⟨n', hn', x', hx', -, hvis', hreal4, -⟩ :=
    half_cycle C R F hF hC hR σ hσ x.1 _ _ hreal2
  have hE := E_pos m
  refine ⟨x, hx, x', hx', t0 + m.E + (trackN x.1 C R - 7) + x.1.E + (trackN x'.1 C R - 7),
    by omega, ?_, ?_⟩
  · refine realAt_proj hreal4 ?_
    simp only [proj_add, proj_lap, add_zero]
  · intro z o ho
    set T := x.1.track C R with hTdef
    have hT : 9 ≤ T := track_ge hC hR x.1
    set k' := (z + 2) % T - 2 with hk'
    set w := (z + 2) / T with hw
    have hdiv : (z + 2) % T + T * w = z + 2 := Int.emod_add_mul_ediv _ _
    have hk1 : -2 ≤ k' := by have := Int.emod_nonneg (z + 2) (by omega : T ≠ 0); omega
    have hk2 : k' ≤ T - 3 := by have := Int.emod_lt_of_pos (z + 2) (by omega : 0 < T); omega
    -- reduce `z` to `k'`
    have hred : proj C R (L + x.2 + (x.1.base + o - (z * x.1.dir.1, z * x.1.dir.2))) =
        proj C R (L + x.2 + (x.1.base + o - (k' * x.1.dir.1, k' * x.1.dir.2))) := by
      have e : L + x.2 + (x.1.base + o - (z * x.1.dir.1, z * x.1.dir.2)) =
          L + x.2 + (x.1.base + o - (k' * x.1.dir.1, k' * x.1.dir.2)) +
            ((-w) * (x.1.lap C R).1, (-w) * (x.1.lap C R).2) := by
        have hz : z = k' + T * w := by omega
        ext <;> simp [Mac.lap, hz, hTdef] <;> ring
      rw [e, proj_add, proj_lap_mul, add_zero]
    rw [hred]
    have hlapL : ∀ q : P, proj C R (L + x.2 + x.1.lap C R + q) = proj C R (L + x.2 + q) := by
      intro q
      rw [add_assoc, add_comm (x.1.lap C R) q, ← add_assoc, proj_add (L + x.2 + q), proj_lap,
        add_zero]
    by_cases h4 : 4 ≤ k'
    · have := htrav k' h4 hk2 o ho
      rw [hlapL] at this
      exact this.mono C R F σ (by omega) (by omega)
    · have hq := mem_missing x.1 o ho k' hk1 (by omega)
      rcases lapOK_m m hm n hn x hx hsame _ hq with h | h
      · have := hvis _ h
        rw [show L + (x.1.base + o - (k' * x.1.dir.1, k' * x.1.dir.2) + x.2) =
          L + x.2 + (x.1.base + o - (k' * x.1.dir.1, k' * x.1.dir.2)) by abel] at this
        exact this.mono C R F σ (le_refl _) (by omega)
      · have := hvis' _ (h n' hn')
        rw [hlapL] at this
        exact this.mono C R F σ (by omega) (by omega)

/-- Every node of the row `r` was visited between the rounds `t0` and `t1`. -/
def FullRow (t0 t1 : ℕ) (r : ℤ) : Prop := ∀ x : ℤ, VisIn C R F σ t0 t1 (proj C R (x, r))

/-- Every node of the column `col` was visited between the rounds `t0` and `t1`. -/
def FullCol (t0 t1 : ℕ) (col : ℤ) : Prop := ∀ y : ℤ, VisIn C R F σ t0 t1 (proj C R (col, y))

lemma FullRow.mono {t0 t1 t0' t1' : ℕ} {r : ℤ} (h : FullRow C R F σ t0 t1 r) (h0 : t0' ≤ t0)
    (h1 : t1 ≤ t1') : FullRow C R F σ t0' t1' r := fun x => (h x).mono C R F σ h0 h1

lemma FullCol.mono {t0 t1 t0' t1' : ℕ} {col : ℤ} (h : FullCol C R F σ t0 t1 col) (h0 : t0' ≤ t0)
    (h1 : t1 ≤ t1') : FullCol C R F σ t0' t1' col := fun y => (h y).mono C R F σ h0 h1

/-- **The four macro steps** of the report (Lemma 2, the table of the transitions between the
approach states of type `A`), with the lines of the full lap of each. -/
def CycleSpec (m m' : Mac) (Δ L : P) (t0 t1 : ℕ) : Prop :=
  (m = .A ∧ m' = .A ∧ Δ = (-3, 0) ∧ ∀ i : ℤ, -1 ≤ i → i ≤ 1 → FullCol C R F σ t0 t1 (L.1 + i)) ∨
  (m = .A ∧ m' = .A' ∧ Δ = (-2, 1) ∧ ∀ i : ℤ, -3 ≤ i → i ≤ -1 → FullRow C R F σ t0 t1 (L.2 + i)) ∨
  (m = .A' ∧ m' = .A' ∧ Δ = (0, 3) ∧ ∀ i : ℤ, -1 ≤ i → i ≤ 1 → FullRow C R F σ t0 t1 (L.2 + i)) ∨
  (m = .A' ∧ m' = .A ∧ Δ = (-1, 2) ∧ ∀ i : ℤ, 1 ≤ i → i ≤ 3 → FullCol C R F σ t0 t1 (L.1 + i))

include hF hC hR hσ in
/-- **The macro automaton**: from an approach state of type `A` the robots reach the next
approach state of type `A`, with one of the four displacements of the landmark, after a full
lap. -/
theorem cycle (m : Mac) (hm : m = .A ∨ m = .A') (t0 : ℕ) (L : P)
    (h0 : RealAt (run C R F σ t0) L m.app) :
    ∃ t' : ℕ, t0 < t' ∧ ∃ m' Δ, (m' = .A ∨ m' = .A') ∧ RealAt (run C R F σ t') (L + Δ) m'.app ∧
      CycleSpec C R F σ m m' Δ L t0 t' := by
  obtain ⟨x, hx, x', hx', t', ht', hreal, hcov⟩ := full_cycle C R F hF hC hR σ hσ m hm t0 L h0
  refine ⟨t', ht', x'.1, x.2 + x'.2, ?_, by rw [← add_assoc]; exact hreal, ?_⟩
  · rcases hm with rfl | rfl <;>
    · simp only [Mac.exits, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;>
      · simp only [Mac.exits, List.mem_cons, List.not_mem_nil, or_false] at hx'
        subst hx'; simp
  · unfold CycleSpec
    rcases hm with rfl | rfl <;>
    · simp only [Mac.exits, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;>
      · simp only [Mac.exits, List.mem_cons, List.not_mem_nil, or_false] at hx'
        subst hx'
        simp only [Mac.shape, Mac.base, Mac.dir, List.mem_cons, List.not_mem_nil, or_false] at hcov
        first
        | (left; refine ⟨rfl, rfl, by simp, fun i hi1 hi2 y => ?_⟩
           have hi : i = -1 ∨ i = 0 ∨ i = 1 := by omega
           rcases hi with rfl | rfl | rfl
           · have := hcov (y - L.2) (0, 0) (Or.inl rfl)
             convert this using 2; ext <;> simp <;> ring
           · have := hcov (y - L.2 + 1) (1, -1) (Or.inr (Or.inr rfl))
             convert this using 2; ext <;> simp <;> ring
           · have := hcov (y - L.2) (2, 0) (Or.inr (Or.inl rfl))
             convert this using 2; ext <;> simp <;> ring)
        | (right; left; refine ⟨rfl, rfl, by simp, fun i hi1 hi2 y => ?_⟩
           have hi : i = -3 ∨ i = -2 ∨ i = -1 := by omega
           rcases hi with rfl | rfl | rfl
           · have := hcov (L.1 - 2 - y) (0, 0) (Or.inl rfl)
             convert this using 2; ext <;> simp <;> ring
           · have := hcov (L.1 - 2 + 1 - y) (1, 1) (Or.inr (Or.inr rfl))
             convert this using 2; ext <;> simp <;> ring
           · have := hcov (L.1 - 2 - y) (0, 2) (Or.inr (Or.inl rfl))
             convert this using 2; ext <;> simp <;> ring)
        | (right; right; left; refine ⟨rfl, rfl, by simp, fun i hi1 hi2 y => ?_⟩
           have hi : i = -1 ∨ i = 0 ∨ i = 1 := by omega
           rcases hi with rfl | rfl | rfl
           · have := hcov (L.1 - y) (0, 0) (Or.inl rfl)
             convert this using 2; ext <;> simp <;> ring
           · have := hcov (L.1 + 1 - y) (1, 1) (Or.inr (Or.inr rfl))
             convert this using 2; ext <;> simp <;> ring
           · have := hcov (L.1 - y) (0, 2) (Or.inr (Or.inl rfl))
             convert this using 2; ext <;> simp <;> ring)
        | (right; right; right; refine ⟨rfl, rfl, by simp, fun i hi1 hi2 y => ?_⟩
           have hi : i = 1 ∨ i = 2 ∨ i = 3 := by omega
           rcases hi with rfl | rfl | rfl
           · have := hcov (y - L.2 - 2) (0, 0) (Or.inl rfl)
             convert this using 2; ext <;> simp <;> ring
           · have := hcov (y - L.2 - 2 + 1) (1, -1) (Or.inr (Or.inr rfl))
             convert this using 2; ext <;> simp <;> ring
           · have := hcov (y - L.2 - 2) (2, 0) (Or.inr (Or.inl rfl))
             convert this using 2; ext <;> simp <;> ring)


/-! ## The drift and the two sweeps -/

/-- The row index `ρ` of an approach state (`b` in state `A`, `b + 1` in state `A'`). -/
def rho (m : Mac) (L : P) : ℤ := if m = .A then L.2 else L.2 + 1

/-- The rows `[ρ₀, ρ - offR]` have had a full lap. -/
def offR (m : Mac) : ℤ := if m = .A then 4 else 3

/-- The columns `[κ + offC, κ₀]` have had a full lap. -/
def offC (m : Mac) : ℤ := if m = .A then 2 else 4

include hF hC hR hσ in
/-- **The sweep** (Section 4.3 of the report): after `n` macro steps from an approach state, the
row index has grown and the column index has decreased by at least `2n` in total; every row
from the first row index to the current one (less `offR`), and every column from the current
column index (plus `offC`) to the first one, has had a full lap. -/
theorem sweep (n : ℕ) : ∀ (t : ℕ) (m : Mac) (L : P), (m = .A ∨ m = .A') →
    RealAt (run C R F σ t) L m.app →
    ∃ t' : ℕ, t ≤ t' ∧ ∃ m' L', (m' = .A ∨ m' = .A') ∧ RealAt (run C R F σ t') L' m'.app ∧
      2 * (n : ℤ) ≤ (rho m' L' - rho m L) + (L.1 - L'.1) ∧
      (∀ r, rho m L ≤ r → r ≤ rho m' L' - offR m' → FullRow C R F σ t t' r) ∧
      (∀ col, L'.1 + offC m' ≤ col → col ≤ L.1 → FullCol C R F σ t t' col) := by
  induction n with
  | zero =>
    intro t m L hm h
    refine ⟨t, le_refl _, m, L, hm, h, by simp, fun r h1 h2 => ?_, fun col h1 h2 => ?_⟩ <;>
    · exfalso; rcases hm with rfl | rfl <;> simp [rho, offR, offC] at h1 h2 <;> omega
  | succ n ih =>
    intro t m L hm h
    obtain ⟨t1, ht1, m1, L1, hm1, h1, hsum, hrows, hcols⟩ := ih t m L hm h
    obtain ⟨t2, ht2, m2, Δ, hm2, h2, hspec⟩ := cycle C R F hF hC hR σ hσ m1 hm1 t1 L1 h1
    refine ⟨t2, by omega, m2, L1 + Δ, hm2, h2, ?_⟩
    generalize rho m L = ρ0 at hsum hrows ⊢
    rcases hspec with ⟨rfl, rfl, rfl, hlap⟩ | ⟨rfl, rfl, rfl, hlap⟩ | ⟨rfl, rfl, rfl, hlap⟩ |
        ⟨rfl, rfl, rfl, hlap⟩ <;>
      simp only [rho, offR, offC, ite_true, reduceCtorEq, ite_false, Prod.fst_add, Prod.snd_add]
        at hsum hrows hcols ⊢ <;>
      refine ⟨by push_cast; omega, fun r hr1 hr2 => ?_, fun col hc1 hc2 => ?_⟩
    -- A → A
    · exact (hrows r hr1 (by omega)).mono C R F σ (le_refl _) (by omega)
    · by_cases hc : L1.1 + 2 ≤ col
      · exact (hcols col hc hc2).mono C R F σ (le_refl _) (by omega)
      · have := hlap (col - L1.1) (by omega) (by omega)
        rw [show L1.1 + (col - L1.1) = col by ring] at this
        exact this.mono C R F σ ht1 (le_refl _)
    -- A → A'
    · by_cases hr : r ≤ L1.2 - 4
      · exact (hrows r hr1 hr).mono C R F σ (le_refl _) (by omega)
      · have := hlap (r - L1.2) (by omega) (by omega)
        rw [show L1.2 + (r - L1.2) = r by ring] at this
        exact this.mono C R F σ ht1 (le_refl _)
    · exact (hcols col (by omega) hc2).mono C R F σ (le_refl _) (by omega)
    -- A' → A'
    · by_cases hr : r ≤ L1.2 + 1 - 3
      · exact (hrows r hr1 hr).mono C R F σ (le_refl _) (by omega)
      · have := hlap (r - L1.2) (by omega) (by omega)
        rw [show L1.2 + (r - L1.2) = r by ring] at this
        exact this.mono C R F σ ht1 (le_refl _)
    · exact (hcols col (by omega) hc2).mono C R F σ (le_refl _) (by omega)
    -- A' → A
    · exact (hrows r hr1 (by omega)).mono C R F σ (le_refl _) (by omega)
    · by_cases hc : L1.1 + 4 ≤ col
      · exact (hcols col hc hc2).mono C R F σ (le_refl _) (by omega)
      · have := hlap (col - L1.1) (by omega) (by omega)
        rw [show L1.1 + (col - L1.1) = col by ring] at this
        exact this.mono C R F σ ht1 (le_refl _)

include hF hC hR hσ in
/-- The robots reach an approach state of type `A` at arbitrarily late rounds. -/
theorem approach_late : ∀ T : ℕ, ∃ t, T ≤ t ∧ ∃ (m : Mac) (L : P), (m = .A ∨ m = .A') ∧
    RealAt (run C R F σ t) L m.app := by
  intro T
  induction T with
  | zero =>
    have h0 : RealAt (run C R F σ 0) ((C : ℤ) - 4, 2) (travelSet .A 0 ((C : ℤ) - 4)) :=
      start_real hC
    have := travel_run C R F hF hC hR σ hσ .A 0 _ ((C : ℤ) - 4) (by omega)
      (by simp only [Mac.track]; omega) h0 (C - 8) (by push_cast [Nat.cast_sub (by omega : 8 ≤ C)]; omega)
    rw [show (C : ℤ) - 4 - ((C - 8 : ℕ) : ℤ) = 4 by push_cast [Nat.cast_sub (by omega : 8 ≤ C)]; ring]
      at this
    exact ⟨0 + (C - 8), by omega, .A, _, Or.inl rfl,
      realAt_congr this (fun q => by simp only [Mac.app, mem_sortP])⟩
  | succ T ih =>
    obtain ⟨t, ht, m, L, hm, h⟩ := ih
    obtain ⟨t', ht', m', Δ, hm', h', -⟩ := cycle C R F hF hC hR σ hσ m hm t L h
    exact ⟨t', by omega, m', L + Δ, hm', h'⟩

include hF hC hR hσ in
/-- **Perpetual exploration**: every node of the torus is visited at arbitrarily late rounds. -/
theorem q4_explores : ∀ v : Pos C R, ∀ T : ℕ, ∃ t, T ≤ t ∧ ∃ i, (run C R F σ t i).pos = v := by
  intro v T
  have : NeZero C := ⟨by omega⟩
  have : NeZero R := ⟨by omega⟩
  obtain ⟨t, hT, m, L, hm, h⟩ := approach_late C R F hF hC hR σ hσ T
  obtain ⟨t', ht', m', L', hm', -, hsum, hrows, hcols⟩ :=
    sweep C R F hF hC hR σ hσ (C + R + 8) t m L hm h
  have hoR : offR m' ≤ 4 := by unfold offR; split <;> norm_num
  have hoC : offC m' ≤ 4 := by unfold offC; split <;> norm_num
  have hx : ((((v.1.val : ℕ) : ℤ)) : ZMod C) = v.1 := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hy : ((((v.2.val : ℕ) : ℤ)) : ZMod R) = v.2 := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  by_cases hrow : (R : ℤ) + 4 ≤ rho m' L' - rho m L
  · set y : ℤ := (v.2.val : ℤ)
    set r := rho m L + (y - rho m L) % R with hr
    have h1 := Int.emod_nonneg (y - rho m L) (by omega : (R : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (y - rho m L) (by omega : (0 : ℤ) < R)
    obtain ⟨t'', ha, hb, i, hi⟩ := hrows r (by omega) (by omega) (v.1.val : ℤ)
    refine ⟨t'', by omega, i, ?_⟩
    rw [hi]
    have hdiv := Int.emod_add_mul_ediv (y - rho m L) R
    ext
    · exact hx
    · show ((r : ℤ) : ZMod R) = v.2
      rw [← hy, ZMod.intCast_eq_intCast_iff_dvd_sub]
      exact ⟨(y - rho m L) / R, by omega⟩
  · have hcol : (C : ℤ) + 4 ≤ L.1 - L'.1 := by push_cast at hsum; omega
    set x : ℤ := (v.1.val : ℤ)
    set col := L.1 - (L.1 - x) % C with hc
    have h1 := Int.emod_nonneg (L.1 - x) (by omega : (C : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (L.1 - x) (by omega : (0 : ℤ) < C)
    obtain ⟨t'', ha, hb, i, hi⟩ := hcols col (by omega) (by omega) (v.2.val : ℤ)
    refine ⟨t'', by omega, i, ?_⟩
    rw [hi]
    have hdiv := Int.emod_add_mul_ediv (L.1 - x) C
    ext
    · show ((col : ℤ) : ZMod C) = v.1
      rw [← hx, ZMod.intCast_eq_intCast_iff_dvd_sub]
      exact ⟨-((L.1 - x) / C), by rw [hc]; linarith⟩
    · exact hy

end run

/-- **Q4 solves perpetual exploration with exclusivity on every torus with sides at least
nine**, without chirality (`F = allFrames`) and with chirality (`F = rotFrames`). -/
theorem q4_solves (F : List (Fin 8)) (hF : F = allFrames ∨ F = rotFrames) (C R : ℕ)
    (hC : 9 ≤ C) (hR : 9 ≤ R) : SolvesTorus F q4Algo C R := by
  refine ⟨fun i j h => ?_, fun σ hσ => ⟨fun t i j h => ?_, fun t i j hij => ?_, ?_⟩⟩
  · obtain ⟨rel, hc, hinj, himg⟩ := start_real (R := R) hC
    exact pos_inj hc hinj himg (faithful_travel hC hR .A ((C : ℤ) - 4) (by omega)
      (by simp only [Mac.track]; omega)) i j h
  · exact phase_inj hC hR (phase_all C R F hF hC hR σ hσ t) i j h
  · exact (phase_step F hF hC hR (σ t) (adm C R F σ hσ t) (phase_all C R F hF hC hR σ hσ t)).2
      i j hij
  · exact q4_explores C R F hF hC hR σ hσ


/-! ## The survey's claims, in the torus model -/

lemma q4_admitted {C R : ℕ} (h : 2 * q4Algo.robots + 1 ≤ C ∧ 2 * q4Algo.robots + 1 ≤ R) :
    9 ≤ C ∧ 9 ≤ R := h

/-- **[Darwich2023Torus], `torus-fsync-perpetual-phi2`: at most five oblivious robots explore
every torus perpetually, without chirality, with `φ = 2`** (the paper's algorithm `A₄`) — in the
torus model (`Assemble.LuminousTorus.assemble`): four robots suffice, Q4, on every admitted
torus (sides at least `2 · 4 + 1 = 9`). -/
theorem result_torus_fsync_perpetual_phi2 :
    Claims.exploration_luminous.obligation_Darwich2023Torus_torus_fsync_perpetual_phi2_1
      MobilityMatters.Assemble.LuminousTorus.assemble rfl := by
  refine ⟨q4Algo, fun _ => by show 4 ≤ 5; norm_num, fun _ => le_refl 1, trivial, trivial, ⟨⟨(9, 9), by norm_num, by norm_num⟩, ⟨le_rfl, le_rfl⟩⟩, ?_⟩
  intro w hw
  exact q4_solves allFrames (Or.inl rfl) w.1.1 w.1.2 (q4_admitted hw).1 (q4_admitted hw).2

/-- **[Darwich2023Torus], `torus-fsync-perpetual-chirality-phi2`: four oblivious robots explore
every torus perpetually, with chirality, with `φ = 2`** (the paper's algorithm `A₃`) — in the
torus model with chirality (`Assemble.LuminousTorus.assembleChirality`): Q4.  The frames of the
adversary are the four rotations, a subset of the eight; every move the adversary can force is
one of the moves of the table (`pmTab_spec`), so the proof without chirality applies. -/
theorem result_torus_fsync_perpetual_chirality_phi2 :
    Claims.exploration_luminous.obligation_Darwich2023Torus_torus_fsync_perpetual_chirality_phi2_1
      MobilityMatters.Assemble.LuminousTorus.assembleChirality rfl := by
  refine ⟨q4Algo, fun _ => le_refl 4, fun _ => le_refl 1, trivial, trivial, ⟨⟨(9, 9), by norm_num, by norm_num⟩, ⟨le_rfl, le_rfl⟩⟩, ?_⟩
  intro w hw
  exact q4_solves rotFrames (Or.inr rfl) w.1.1 w.1.2 (q4_admitted hw).1 (q4_admitted hw).2

/-- **The survey's open question of `torus-fsync-perpetual-phi2`** ("Can four oblivious robots
with `φ = 2` explore a torus perpetually without chirality?") is answered **yes** in the torus
model: its formal statement (`Question`: no algorithm with at most four robots and one colour meets the goal in
every admitted torus) is refuted by Q4. -/
theorem open_torus_fsync_perpetual_phi2_refuted :
    ¬ Claims.exploration_luminous.open_torus_fsync_perpetual_phi2_exploration_luminous_0
      MobilityMatters.Assemble.LuminousTorus.assemble rfl := by
  intro h
  apply h
  refine ⟨q4Algo, fun _ => le_refl 4, fun _ => le_refl 1, trivial, trivial, ⟨⟨(9, 9), by norm_num, by norm_num⟩, ⟨le_rfl, le_rfl⟩⟩, ?_⟩
  intro w hw
  exact q4_solves allFrames (Or.inl rfl) w.1.1 w.1.2 (q4_admitted hw).1 (q4_admitted hw).2

end MobilityMatters.Theorems.TorusQ4Every

#print axioms MobilityMatters.Theorems.TorusQ4Every.q4_solves
#print axioms MobilityMatters.Theorems.TorusQ4Every.result_torus_fsync_perpetual_phi2
#print axioms MobilityMatters.Theorems.TorusQ4Every.result_torus_fsync_perpetual_chirality_phi2
#print axioms MobilityMatters.Theorems.TorusQ4Every.open_torus_fsync_perpetual_phi2_refuted
