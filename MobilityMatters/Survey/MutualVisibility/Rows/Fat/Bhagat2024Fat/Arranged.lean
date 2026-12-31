module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Pivots
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.ArrangedInv
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertArranged

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): the arranged-configuration invariant (S3-S4)

Piece of hub task #3401 (S3/S4/S8 of #3395, plan of #924), [Bhagat2024Fat] §3.4-3.5,
Lemmas 3.6-3.15 (pp. 89-93).  The invariant shared by the pieces `Place` (S3), `Expand` (S4),
`Count` (S8) and `FinalRun` (S7 in the run).  From the time `t₀` at which the pivots `a`, `b` are
ready (`Pivots.PivotsReady`), at every later time: the pivots keep a pivot colour and the pivotal
line `L_p` (height `Y`, the height of `a` at `t₀`); they stay at least `10` apart (radius of
`S(t)` at least `5`, so FreeSpaceChecking can succeed on an empty arc: `FreeS` needs
`5 ≤ rad`; with a smaller radius and no `vertex` robot the expansion of `expRule` does not move
the pivots, `vcX`/`vRad` degenerate); no other robot shows a pivot colour (Lemma 3.1); every
`off`, `mid` or aligning robot is below `L_p`; every placed robot (`vertex`, `expand moving`) is
on or above `L_p`; and while both pivots show `pivot` or `free`, every `vertex` robot lies on the
circle `S(t)` through the pivots (centre on `L_p` midway between them).  The number of placed
robots never decreases (`placed_mono`).

Facts used for `placed_mono`: the colour of a robot changes only at
its *Compute*, by `gRule σ` (`Bridge.compute_gRule`); a pivot's moves are horizontal
(`expRule`); `vertex` robots move only horizontally to the doubled circle (`vertexRule`), and
pivots follow to `vcX ± vRad`.  `FatConfig` at every time is `Stmts.SafetyStmt` (hub task #3398).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.4-3.5 (the arranged configuration) | `vertFam`, `fullView`, `placed`, `FreeAt`, `ArrangedAt` | DEFINED |
| (coordinator rulings 11 and 12 Dec 2026, #3416) readiness for the invariant | `ArrangedReady` | DEFINED |
| [Bhagat2024Fat] Lemmas 3.1, 3.6-3.15 (invariant) | `arranged_holds`, `arranged_holds_of_ready` | PROVED (from the phase certificate, #6198, #6239) |
| (colours) `vertex` / `expand moving` are never left | `placed_mono` | PROVED |

Status (hub task #3416, 12 Dec 2026): `placed_mono` PROVED (helpers `ar_col_step`: only the
*Compute* of a looked robot changes its colour; `ar_snap`: the snapshot of a looked robot holds
its current colour; `ar_vert_rule`: `bRule` maps `vertex`/`expand moving` into `vertFam`; with
`Bridge.compute_gRule`).  `arranged_holds` and `arranged_holds_of_ready` PROVED since
22 Dec 2026 (#6239) from `PhaseCertArranged.arranged_holds_cert`: `ArrangedReady` is
`ArrangedInv.ReadyAt` unfolded (`ar_ready`), and the auxiliary invariant `ArrangedInv.ArrInv` holds from
every `ReadyAt` time (`PhaseCertArranged.arrInv_of_ready`, from the phase certificate #3721);
`ArrInv → ArrangedAt` is `ar_of_inv` (PROVED).  The one-step pieces `ArrangedStep*` are no longer
imported.  `arranged_init` (PROVED) is kept.  No `sorry` in the import chain.
Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Arranged

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

/-- The colours of a placed robot: `vertex` and `expand moving`. -/
def vertFam : Finset Col := {cVertex, cEmove}

/-- The whole configuration at time `t`, as a global view (positions and colours). -/
noncomputable def fullView {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ) :
    Finset (P × Col) :=
  Finset.univ.image (fun l => (r.posAt t l, colAt r t l))

/-- The number of placed robots at time `t`. -/
noncomputable def placed {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ) : ℕ :=
  (Finset.univ.filter (fun l => colAt r t l ∈ vertFam)).card

/-- FreeSpaceChecking (§3.7) succeeds on some side of `S(t)`, read on the whole configuration. -/
def FreeAt {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ) : Prop :=
  FreeS (fullView r t) 1 ∨ FreeS (fullView r t) (-1)

/-- **The arranged configuration** at time `t`, for the pivots `a`, `b` ready at `t₀`. -/
def ArrangedAt {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t₀ t : ℕ) : Prop :=
  t₀ ≤ t ∧ colAt r t a ∈ pivFam ∧ colAt r t b ∈ pivFam ∧
  r.posAt t a 1 = r.posAt t₀ a 1 ∧ r.posAt t b 1 = r.posAt t₀ a 1 ∧
  10 ≤ |r.posAt t a 0 - r.posAt t b 0| ∧
  (∀ l, l ≠ a → l ≠ b → colAt r t l ∉ pivFam) ∧
  (∀ l, (colAt r t l = cOff ∨ colAt r t l = cMid ∨ colAt r t l = cAlign1 ∨
      colAt r t l = cAlign2 ∨ colAt r t l = cAlign1o) → r.posAt t l 1 < r.posAt t₀ a 1) ∧
  (∀ l, colAt r t l ∈ vertFam → r.posAt t₀ a 1 ≤ r.posAt t l 1) ∧
  ((colAt r t a = cPivot ∨ colAt r t a = cPrefree ∨ colAt r t a = cFree) →
    (colAt r t b = cPivot ∨ colAt r t b = cPrefree ∨ colAt r t b = cFree) →
    ∀ l, colAt r t l = cVertex →
      dist (r.posAt t l) !₂[(r.posAt t a 0 + r.posAt t b 0) / 2, r.posAt t₀ a 1] =
        |r.posAt t a 0 - r.posAt t b 0| / 2)

/-- **The pivots are ready for the arranged invariant**: `PhaseCertificate.ReadyW`, i.e.
`Pivots.PivotsReady` at `t₀`; the pivots at least `14` apart (clause (f′), radius at least `7`);
(a) every snapshot held at `t₀` is of the ready form, or its *Compute* moves nobody and keeps `pivot`,
resp. `off`/`mid`; (b) a pending move of `a` or `b` targets its position at `t₀`.  Coordinator ruling of
22 Dec 2026 on hub task #6242: the earlier clause (a) "no stale *Look*" (kept as `ArrangedInv.ReadyAt`)
can fail at every time of an admitted run (`PivotsArrangedReady.not_pivots_arranged_ready`).
Delivered within `4 k + 20` epochs by `PivotsArrangedReady.pivots_arranged_ready_weak`. -/
def ArrangedReady {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t₀ : ℕ) : Prop :=
  PhaseCertificate.ReadyW r a b t₀

/-- Helper: `pivot` is not placed, not `vertex`, not an intermediate colour. -/
theorem ar_piv_ne : cPivot ∉ vertFam ∧ cPivot ≠ cVertex ∧
    ¬ (cPivot = cOff ∨ cPivot = cMid ∨ cPivot = cAlign1 ∨ cPivot = cAlign2 ∨
      cPivot = cAlign1o) := by
  decide

/-- Helper: `off` and `mid` are not placed, not `vertex`, not a pivot colour. -/
theorem ar_om (c : Col) (h : c = cOff ∨ c = cMid) : c ∉ vertFam ∧ c ≠ cVertex ∧ c ∉ pivFam := by
  rcases h with rfl | rfl <;> decide

/-- **The ready time is arranged.** -/
theorem arranged_init {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (a b : Fin k) (t₀ : ℕ) (hR : ArrangedReady r a b t₀) : ArrangedAt r a b t₀ t₀ := by
  obtain ⟨⟨_, ha, hb, hy, hoth⟩, hgap14, -, -⟩ := hR
  have hgap : (10 : ℝ) ≤ |r.posAt t₀ a 0 - r.posAt t₀ b 0| := le_trans (by norm_num) hgap14
  have hc : ∀ l, colAt r t₀ l = cPivot ∨ colAt r t₀ l = cOff ∨ colAt r t₀ l = cMid := by
    intro l
    by_cases hla : l = a
    · exact Or.inl (hla ▸ ha)
    by_cases hlb : l = b
    · exact Or.inl (hlb ▸ hb)
    exact Or.inr (hoth l hla hlb).1
  refine ⟨le_rfl, ha ▸ Pivots.cPivot_mem, hb ▸ Pivots.cPivot_mem, rfl, hy.symm, hgap, ?_, ?_, ?_,
    ?_⟩
  · intro l hla hlb; exact (ar_om _ (hoth l hla hlb).1).2.2
  · intro l hl
    by_cases hla : l = a
    · rw [hla, ha] at hl; exact absurd hl ar_piv_ne.2.2
    by_cases hlb : l = b
    · rw [hlb, hb] at hl; exact absurd hl ar_piv_ne.2.2
    have := (hoth l hla hlb).2; linarith
  · intro l hl
    exfalso
    rcases hc l with h | h | h
    · rw [h] at hl; exact ar_piv_ne.1 hl
    · exact (ar_om _ (Or.inl h)).1 (h ▸ hl)
    · exact (ar_om _ (Or.inr h)).1 (h ▸ hl)
  · intro _ _ l hl
    exfalso
    rcases hc l with h | h | h
    · rw [h] at hl; exact ar_piv_ne.2.1 hl
    · exact (ar_om _ (Or.inl h)).2.1 (h ▸ hl)
    · exact (ar_om _ (Or.inr h)).2.1 (h ▸ hl)

/-- Helper: a colour of `ArrangedInv.restFam` is not a pivot colour. -/
theorem ar_rest_np : ∀ c : Col, c ∈ ArrangedInv.restFam → c ∉ pivFam := by
  unfold ArrangedInv.restFam pivFam; decide

/-- Helper: `ArrangedReady` is `ArrangedInv.ReadyAt` (`Pivots.PivotsReady` unfolded). -/
theorem ar_ready {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (a b : Fin k) (t₀ : ℕ) (hR : ArrangedReady r a b t₀) : PhaseCertificate.ReadyW r a b t₀ := hR

/-- **The auxiliary invariant gives the arranged configuration.** -/
theorem ar_of_inv {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (a b : Fin k) (t₀ t : ℕ) (h : ArrangedInv.ArrInv r a b t₀ t) : ArrangedAt r a b t₀ t := by
  obtain ⟨h0, ⟨p1, p2, p3, p4, -, p6, -, -⟩, ⟨q1, q2, q3, q4⟩, -⟩ := h
  exact ⟨h0, p1, p2, p3, p4, le_trans (by norm_num) p6,
    fun l hla hlb => ar_rest_np _ (q1 l hla hlb), q2, q3, q4⟩

/-- **The invariant holds from a ready time on** (`arranged_holds` with `ArrangedReady` in place
of `Pivots.PivotsReady`, as ruled on hub task #3416), from the phase certificate
(`PhaseCertArranged.arranged_holds_cert`, #6198). -/
theorem arranged_holds_of_ready
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (hU : ∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b)
    (t₀ : ℕ) (hR : ArrangedReady r a b t₀) :
    ∀ t, t₀ ≤ t → ArrangedAt r a b t₀ t := by
  exact PhaseCertArranged.arranged_holds_cert k inst hk hinj hfat r d hadm a b hU t₀ hR

/-- **The invariant holds from the ready time on** ([Bhagat2024Fat] Lemmas 3.1, 3.6-3.15). -/
theorem arranged_holds
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (hU : ∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b)
    (t₀ : ℕ) (hR : ArrangedReady r a b t₀) :
    ∀ t, t₀ ≤ t → ArrangedAt r a b t₀ t := by
  exact arranged_holds_of_ready k inst hk hinj hfat r d hadm a b hU t₀ hR

/-- Helper: an event changes the colour of robot `i` only if it is the *Compute* of `i` from a
looked phase. -/
theorem ar_col_step {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
    {alg : MobilityMatters.Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (s : Assemble.PlaneEvents.EState sys S) (adv : sys.Adv)
    (e : Assemble.PlaneEvents.Ev n sys.Pos) (i : Fin n) :
    ((s.run alg paths adv e).conf i).1.2 = (s.conf i).1.2 ∨
      (e = .compute i ∧ ∃ a cf, s.phase i = .looked a cf) := by
  cases e with
  | idle => exact Or.inl rfl
  | look j =>
    left
    rcases hj : s.phase j with _ | ⟨a0, cf0⟩ | y <;>
      simp only [Assemble.PlaneEvents.EState.run, hj]
  | compute j =>
    rcases hj : s.phase j with _ | ⟨a0, cf0⟩ | y
    · left; simp only [Assemble.PlaneEvents.EState.run, hj]
    · by_cases hij : i = j
      · subst hij; exact Or.inr ⟨rfl, a0, cf0, hj⟩
      · left
        simp only [Assemble.PlaneEvents.EState.run, hj]
        exact congrArg (fun x : (sys.Pos × sys.Light) × S => x.1.2) (Function.update_of_ne hij _ _)
    · left; simp only [Assemble.PlaneEvents.EState.run, hj]
  | progress j q =>
    left
    rcases hj : s.phase j with _ | ⟨a0, cf0⟩ | y
    · simp only [Assemble.PlaneEvents.EState.run, hj]
    · simp only [Assemble.PlaneEvents.EState.run, hj]
    · simp only [Assemble.PlaneEvents.EState.run, hj]
      split_ifs
      · by_cases hij : i = j
        · subst hij
          simp [Function.update]
        · exact congrArg (fun x : (sys.Pos × sys.Light) × S => x.1.2) (Function.update_of_ne hij _ _)
      · rfl
  | arrive j =>
    left
    rcases hj : s.phase j with _ | ⟨a0, cf0⟩ | y
    · simp only [Assemble.PlaneEvents.EState.run, hj]
    · simp only [Assemble.PlaneEvents.EState.run, hj]
    · simp only [Assemble.PlaneEvents.EState.run, hj]
      by_cases hij : i = j
      · subst hij
        simp [Function.update]
      · exact congrArg (fun x : (sys.Pos × sys.Light) × S => x.1.2) (Function.update_of_ne hij _ _)

/-- Helper: the snapshot of a looked robot holds its own current colour. -/
theorem ar_snap_step {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
    {alg : MobilityMatters.Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (s : Assemble.PlaneEvents.EState sys S) (adv : sys.Adv)
    (e : Assemble.PlaneEvents.Ev n sys.Pos)
    (H : ∀ i a cf, s.phase i = .looked a cf → (cf i).2 = (s.conf i).1.2) :
    ∀ i a cf, (s.run alg paths adv e).phase i = .looked a cf →
      (cf i).2 = ((s.run alg paths adv e).conf i).1.2 := by
  intro i a cf h
  have hph : s.phase i = .looked a cf ∨ cf = s.seen := by
    cases e with
    | idle => exact Or.inl h
    | look j =>
      rcases hj : s.phase j with _ | ⟨a0, cf0⟩ | y
      · simp only [Assemble.PlaneEvents.EState.run, hj] at h
        by_cases hij : i = j
        · subst hij
          rw [Function.update_self] at h
          cases h
          exact Or.inr rfl
        · rw [Function.update_of_ne hij] at h; exact Or.inl h
      · simp only [Assemble.PlaneEvents.EState.run, hj] at h; exact Or.inl h
      · simp only [Assemble.PlaneEvents.EState.run, hj] at h; exact Or.inl h
    | compute j =>
      rcases hj : s.phase j with _ | ⟨a0, cf0⟩ | y
      · simp only [Assemble.PlaneEvents.EState.run, hj] at h; exact Or.inl h
      · simp only [Assemble.PlaneEvents.EState.run, hj] at h
        by_cases hij : i = j
        · subst hij; rw [Function.update_self] at h; cases h
        · rw [Function.update_of_ne hij] at h; exact Or.inl h
      · simp only [Assemble.PlaneEvents.EState.run, hj] at h; exact Or.inl h
    | progress j q =>
      rcases hj : s.phase j with _ | ⟨a0, cf0⟩ | y
      · simp only [Assemble.PlaneEvents.EState.run, hj] at h; exact Or.inl h
      · simp only [Assemble.PlaneEvents.EState.run, hj] at h; exact Or.inl h
      · simp only [Assemble.PlaneEvents.EState.run, hj] at h
        split_ifs at h <;> exact Or.inl h
    | arrive j =>
      rcases hj : s.phase j with _ | ⟨a0, cf0⟩ | y
      · simp only [Assemble.PlaneEvents.EState.run, hj] at h; exact Or.inl h
      · simp only [Assemble.PlaneEvents.EState.run, hj] at h; exact Or.inl h
      · simp only [Assemble.PlaneEvents.EState.run, hj] at h
        by_cases hij : i = j
        · subst hij; rw [Function.update_self] at h; cases h
        · rw [Function.update_of_ne hij] at h; exact Or.inl h
  have hold : (cf i).2 = (s.conf i).1.2 := by
    rcases hph with hph | rfl
    · exact H i a cf hph
    · rfl
  rcases ar_col_step (alg := alg) (paths := paths) s adv e i with hc | ⟨rfl, a', cf', hl⟩
  · rw [hc]; exact hold
  · exfalso
    simp only [Assemble.PlaneEvents.EState.run, hl, Function.update_self] at h
    cases h

/-- Helper: in a run, the snapshot of a looked robot holds its own current colour. -/
theorem ar_snap {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
    {alg : MobilityMatters.Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (r : Assemble.PlaneEvents.ERun sys alg paths) :
    ∀ t i a cf, (r.state t).phase i = .looked a cf → (cf i).2 = ((r.state t).conf i).1.2 := by
  intro t
  induction t with
  | zero =>
    intro i a cf h
    simp [Assemble.PlaneEvents.ERun.state] at h
  | succ t ih => exact ar_snap_step (r.state t) (r.adv t) (r.ev t) ih

/-- Helper: the rule keeps a placed colour placed. -/
theorem ar_vert_rule (p : P) (col : Col) (O : Finset (P × Col)) (h : col ∈ vertFam) :
    (bRule p col O).1 ∈ vertFam := by
  simp only [vertFam, Finset.mem_insert, Finset.mem_singleton] at h ⊢
  rcases h with rfl | rfl
  · have : bRule p cVertex O = vertexRule p O := by
      simp (config := {decide := true}) only [bRule, ↓reduceIte]
    rw [this, vertexRule]
    split_ifs <;> simp
  · have : bRule p cEmove O = (cVertex, p) := by
      simp (config := {decide := true}) only [bRule, cVertex, ↓reduceIte]
    rw [this]; simp

theorem ar_placed_step {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (t : ℕ) (l : Fin k)
    (h : colAt r t l ∈ vertFam) : colAt r (t + 1) l ∈ vertFam := by
  rcases ar_col_step (alg := PlaneAlgo.algorithm axes_fat ((bhagatProg.run k).at inst.pattern))
      (paths := Assemble.PlaneEvents.planePaths axes_fat ((bhagatProg.run k).at inst.pattern))
      (r.state t) (r.adv t) (r.ev t) l with hc | ⟨hev, a, cf, hl⟩
  · show ((r.state (t + 1)).conf l).1.2 ∈ vertFam
    exact hc ▸ h
  · obtain ⟨-, σ, -, hcol, -⟩ := Bridge.compute_gRule inst r d hadm t l a cf hev hl
    have hs : (cf l).2 = colAt r t l := ar_snap r t l a cf hl
    show ((r.state (t + 1)).conf l).1.2 ∈ vertFam
    rw [hcol, gRule, hs]
    exact ar_vert_rule _ _ _ h

/-- **Placed robots stay placed**: `vertex` and `expand moving` are never left. -/
theorem placed_mono {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) :
    ∀ t t', t ≤ t' → placed r t ≤ placed r t' := by
  intro t t' htt
  induction t', htt using Nat.le_induction with
  | base => exact le_rfl
  | succ t' _ ih =>
    refine ih.trans (Finset.card_le_card fun l hl => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    exact ar_placed_step r d hadm t' l hl

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Arranged
