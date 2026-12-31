module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.UpAngleFeas
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Shared.DupDgRstep
public import MobilityMatters.Survey.MutualVisibility.Shared.DgSinceCommon
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PrefreeWindow

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertArrLook (piece of #3797)

[Bhagat2024Fat] §3.3–3.5, Lemma 3.1. Piece of #3797 (`arr_step : ArrStepObl r a b`, PhaseCertArrStep.lean). **To prove** `arr_look`: on every admitted run from a legal start, for pivots x, y weakly ready at t₀ ≤ t (`ArrInvW r x y t₀ s` for every s ∈ [t₀, t]), `Inv` up to t+1 and the entrant clause `Entrants r {x, y} (t + 1)`, the alignment-Look clause `LookPart` ((g), (h)) holds at t + 1. Cases of the step: stale Looks (ReadyW clause (a): ready form, or quiet Compute via `pivot_quiet`/`select_quiet`), Compute, progress, arrive. Former #3626 under the ReadyW migration. The hypotheses on t+1 are supplied by the sibling pieces; `SnapPart` at t+1 is `snap_since`. Import only PhaseCertificateCore (and Mathlib modules / small leaves), never PhaseCertificate, Safety, the Entrants*/Arranged* consumers or a sibling piece. Keep the stub statement exactly.

| source | Lean name | status |
|---|---|---|
| (geometry) on either side, the least depressed robot at or below `i` is in sight | `al_sight`, `al_line` | PROVED |
| (geometry) the upward move `upDest` turns away from every robot at or below `i` | `al_dot` | PROVED |
| (run level) a robot with an upward target started at a selecting *Look*; it is still there or higher | `al_held`, `al_mov` | PROVED |
| (run level) reservations of the others at an aligning *Look* | `al_class`, `al_farpt` | PROVED |
| [Bhagat2024Fat] §3.3–3.5, Lemma 3.1 | `arr_look` | PROVED (from the window `ArrInvW` + `Win`, `Inv`, `Entrants` and the sibling clauses at `t + 1`, as stated) |

Proof of (h).  By `al_selF` (which uses the window invariants `AlInv`, `FreeInv`, `NoHBFree`) the looking robot `i` was `off`/`mid` on all of
`[t₀, t]`, so it is more than `8` below `L_p` (`OffStill`, `ReadyW`).  By `sees_up_of_above` no robot
has its height in `(y_i, L_p - 2]`.  A robot at rest at or below `i` is not ahead of the move: the
angle of `upDest` is a quarter of the least depression on the leaning side, and the robot of least
depression is in sight.  A robot with an upward target started on the highest `off`/`mid` line
(`AlignHist`), so it is still on the line of `i`; the selections of both robots put it at distance
at least the radius.  `al_rstep` and `al_pair`, shared with `PhaseCertArrDodge` (a sibling piece, not
importable here), are thin applications of `Shared.DupDgRstep`.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertArrLook

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeGeo

/-- Clause (g) of `LookPart`: at an alignment *Look* at `s` of an `off`/`mid` robot, the
pivotal line is more than `5` above the secondary line. -/
theorem look_gap {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (x y : Fin k) (t₀ s : ℕ) (hA : ArrInv r x y t₀ s) (hent : Entrants r {x, y} s)
    (i : Fin k) (σ : ℝ) (hc : colAt r s i = cOff ∨ colAt r s i = cMid)
    (hT : TwoPiv (((gviewF (r.state s).seen i).image (fun x => (flipX σ x.1, x.2)))))
    (hsec : (flipX σ (r.posAt s i)) 1 =
      secY ((gviewF (r.state s).seen i).image (fun x => (flipX σ x.1, x.2)))) :
    5 < pY ((gviewF (r.state s).seen i).image (fun x => (flipX σ x.1, x.2))) -
      secY ((gviewF (r.state s).seen i).image (fun x => (flipX σ x.1, x.2))) := by
  set O := (gviewF (r.state s).seen i).image (fun x => (flipX σ x.1, x.2)) with hO
  obtain ⟨_, hpiv, _, hdodge, _⟩ := hA
  obtain ⟨_, _, hxY, hyY, _⟩ := hpiv
  have hlow : r.posAt s i 1 + 5 < lpY r x t₀ := by
    rcases hdodge.1 i hc with h | ⟨h, _⟩ <;> linarith
  have hne : (pivs O).Nonempty := by
    rw [← Finset.card_pos, hT.1]; norm_num
  obtain ⟨z, hz⟩ := hne
  have hzO : z ∈ O := (Finset.mem_filter.1 hz).1
  have hzc : z.2 ∈ pivFam := (Finset.mem_filter.1 hz).2
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hzO
  obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hw
  have hl : l = x ∨ l = y := by
    by_contra hn
    push Not at hn
    have hnot : l ∉ ({x, y} : Finset (Fin k)) := by simp [hn.1, hn.2]
    exact hent s le_rfl l hnot (Finset.mem_union_right _ hzc)
  have hzY : (flipX σ ((r.state s).seen l).1) 1 = lpY r x t₀ := by
    refine (flip_apply1 σ _).trans ?_
    change r.posAt s l 1 = _
    rcases hl with rfl | rfl
    · exact hxY
    · exact hyY
  have hle : (flipX σ ((r.state s).seen l).1) 1 ≤ pY O := by
    unfold pY
    rw [dif_pos ⟨_, hz⟩]
    exact Finset.le_sup' (fun x : P × Col => x.1 1) hz
  rw [← hsec]
  have h1 := flip_apply1 σ (r.posAt s i)
  linarith

/-! ## Geometry -/

/-! ## The upward move -/

/-! ## Rule level -/

/-- The colours whose rule outputs never move the robot. -/
def alFix : Finset Col := {cOff, cMid, cPivot, cPrefree, cFree, cExpanded, cVertex}

/-- The colours between the selecting *Look* and the third halting point. -/
def alFam : Finset Col := {cAlign1, cAlign2, cMv1, cMv2, cAlign1o}

/-- Every colour in `alFam` is in `dodgeFam`: the alignment/dodge colours between the selecting *Look* and the third halting point are all dodge-family colours. -/
theorem al_fam_dodge : ∀ c : Col, c ∈ alFam → c ∈ dodgeFam := by decide

/-- A pivot-family colour outside `expFam` is one of `cPivot`, `cPrefree` or `cFree`. The hypothesis `c ∉ expFam` excludes the expansion colours, which are the only other members of `pivFam`. -/
theorem al_piv_cases : ∀ c : Col, c ∈ pivFam → c ∉ expFam → c = cPivot ∨ c = cPrefree ∨ c = cFree := by decide

/-- If `bRule` at position `p`, colour `col` and view `O` outputs a colour in `alFix`, then its destination is `p` itself: a rule output in `alFix` never moves the robot. -/
theorem al_fix_rule (p : P) (col : Col) (O : Finset (P × Col))
    (h : (bRule p col O).1 ∈ alFix) : (bRule p col O).2 = p := by
  fin_cases col <;>
    simp (config := {decide := true}) only [bRule, mvRule, ite_true, ite_false] at h ⊢
  all_goals first
    | rfl
    | exact absurd h (by decide)
    | (unfold offRule at h ⊢
       split_ifs at h ⊢ <;> (try unfold selectRule at h ⊢) <;> (try unfold interRule at h ⊢) <;>
         (try split_ifs at h ⊢) <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold candRule at h ⊢; split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold hmoveRule at h ⊢; split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold pivotRule at h ⊢; split_ifs at h ⊢ <;> rfl)
    | (unfold prefreeRule at h ⊢; split_ifs at h ⊢ <;> rfl)
    | (unfold freeRule at h ⊢; split_ifs at h ⊢ <;> rfl)
    | (unfold expRule at h ⊢; split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold expandedRule at h ⊢; split_ifs at h ⊢ <;> rfl)
    | (unfold vertexRule at h ⊢; split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))

/-- The flipped variant of `al_fix_rule`: for `σ = 1` or `σ = -1`, if `gRule σ p col O` outputs a colour in `alFix`, then its destination is `p` itself. -/
theorem al_fix_grule {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (col : Col) (O : Finset (P × Col))
    (h : (gRule σ p col O).1 ∈ alFix) : (gRule σ p col O).2 = p := by
  unfold gRule at h ⊢
  rw [al_fix_rule _ _ _ h]
  exact Bridge.fb_flip_flip hσ p

/-! ## Run level: steps (`al_rstep` and `al_pair` apply `Shared.DupDgRstep`) -/

/-- Both pivots show `pivot` or `free`. -/
abbrev AlPF {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (s : ℕ) : Prop :=
  (colAt r s a = cPivot ∨ colAt r s a = cPrefree ∨ colAt r s a = cFree) ∧ (colAt r s b = cPivot ∨ colAt r s b = cPrefree ∨ colAt r s b = cFree)

/-- From `hP : PivPart r a b t₀ s`, the colours of `a` and `b` at `s` lie in `pivFam`. Excluding `expFam` for both (`h`) and applying `al_piv_cases` refines each to `cPivot`, `cPrefree` or `cFree`, which is `AlPF r a b s`. -/
theorem al_pf_of {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {a b : Fin k}
    {t₀ s : ℕ} (hP : PivPart r a b t₀ s)
    (h : ¬ (colAt r s a ∈ expFam ∨ colAt r s b ∈ expFam)) : AlPF r a b s :=
  ⟨al_piv_cases _ hP.1 fun hx => h (Or.inl hx), al_piv_cases _ hP.2.1 fun hx => h (Or.inr hx)⟩

/-- One step of one robot: unchanged, *Look*, *Compute*, progress or arrival. -/
theorem al_rstep {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (s : ℕ) (l : Fin k) :
    (r.posAt (s + 1) l = r.posAt s l ∧ colAt r (s + 1) l = colAt r s l ∧
        (r.state (s + 1)).phase l = (r.state s).phase l) ∨
    (r.ev s = .look l ∧ (r.state s).phase l = .idle ∧ r.posAt (s + 1) l = r.posAt s l ∧
        colAt r (s + 1) l = colAt r s l ∧
        (r.state (s + 1)).phase l = .looked (r.adv s) (r.state s).seen) ∨
    (r.ev s = .compute l ∧ ∃ (a : PlaneAdv k) (cf : Fin k → P × Col),
        (r.state s).phase l = .looked a cf ∧
        r.posAt (s + 1) l = r.posAt s l ∧ (cf l).1 = r.posAt s l ∧ (cf l).2 = colAt r s l ∧
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          colAt r (s + 1) l = (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 ∧
          (r.state (s + 1)).phase l = .moving (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).2) ∨
    (∃ (y : P) (q : P), r.ev s = .progress l q ∧ (r.state s).phase l = .moving y ∧
        r.posAt (s + 1) l ∈ segment ℝ (r.posAt s l) y ∧ colAt r (s + 1) l = colAt r s l ∧
        (r.state (s + 1)).phase l = .moving y) ∨
    (∃ y : P, r.ev s = .arrive l ∧ (r.state s).phase l = .moving y ∧ r.posAt (s + 1) l = y ∧
        colAt r (s + 1) l = colAt r s l ∧ (r.state (s + 1)).phase l = .idle) :=
  MobilityMatters.Survey.MutualVisibility.Shared.DupDgRstep.dup_rstep inst r d hadm s l

/-- A robot whose colour at `t` is in `alFix` and whose phase is `.moving y` has target `y = r.posAt t l`: an `alFix` robot can never be pending a genuine move, since `al_fix_grule` gives it its own position as target at every *Compute* whose output colour is in `alFix`. -/
theorem al_fix_pending {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) :
    ∀ t l (y : P), colAt r t l ∈ alFix → (r.state t).phase l = .moving y → y = r.posAt t l := by
  intro t
  induction t with
  | zero =>
    intro l y _ h
    simp [Assemble.PlaneEvents.ERun.state] at h
  | succ t ih =>
    intro l y hc hph
    rcases al_rstep inst r d hadm t l with ⟨hp, hcc, hp1⟩ | ⟨-, -, -, -, hp1⟩ |
      ⟨-, a, cf, -, hp, hcf, -, σ, hσ, hcn, hpn⟩ | ⟨y', q, -, hph0, hon, hcc, hp1⟩ |
        ⟨y', -, -, -, -, hp1⟩
    · rw [hp]; exact ih l y (hcc ▸ hc) (hp1 ▸ hph)
    · rw [hp1] at hph; cases hph
    · rw [hpn] at hph; cases hph
      rw [al_fix_grule hσ _ _ _ (hcn ▸ hc), hcf, hp]
    · rw [hp1] at hph; cases hph
      have hy := ih l y (hcc ▸ hc) hph0
      rw [← hy, segment_same] at hon
      rw [Set.mem_singleton_iff.1 hon]
    · rw [hp1] at hph; cases hph

/-- If robot `l` has colour in `alFix` at `s + 1`, then `r.posAt (s + 1) l = r.posAt s l`: no step kind moves such a robot (a *progress* step would have to stay on the segment from its position to a target equal to its position, by `al_fix_pending`). -/
theorem al_still {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (s : ℕ) (l : Fin k)
    (hc : colAt r (s + 1) l ∈ alFix) : r.posAt (s + 1) l = r.posAt s l := by
  rcases al_rstep inst r d hadm s l with ⟨hp, -, -⟩ | ⟨-, -, hp, -, -⟩ | ⟨-, a, cf, -, hp, -⟩ |
    ⟨y, q, -, hph0, hon, hcc, -⟩ | ⟨y, -, hph0, hp, hcc, -⟩
  · exact hp
  · exact hp
  · exact hp
  · rw [al_fix_pending inst r d hadm s l y (hcc ▸ hc) hph0, segment_same] at hon
    exact Set.mem_singleton_iff.1 hon
  · rw [hp]; exact al_fix_pending inst r d hadm s l y (hcc ▸ hc) hph0

/-- The window centre `cxAt r a b s` and radius `radAt r a b s` depend only on the positions of `a` and `b`. Hence, if `r.posAt s a = r.posAt m a` and `r.posAt s b = r.posAt m b`, both quantities agree at `s` and at `m`. -/
theorem al_cx {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    {s m : ℕ} (ha : r.posAt s a = r.posAt m a) (hb : r.posAt s b = r.posAt m b) :
    cxAt r a b s = cxAt r a b m ∧ radAt r a b s = radAt r a b m := by
  unfold cxAt radAt
  rw [ha, hb]
  exact ⟨rfl, rfl⟩

/-- One step of the pivot pair: if `AlPF r a b (s + 1)` holds, then both `cPivot`/`cPrefree`/`cFree` colours are in `alFix`, so by `al_still` neither `a` nor `b` moved from `s` to `s + 1`. -/
theorem al_pf_step {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) {a b : Fin k} {s : ℕ}
    (h : AlPF r a b (s + 1)) :
    r.posAt (s + 1) a = r.posAt s a ∧ r.posAt (s + 1) b = r.posAt s b := by
  obtain ⟨ha, hb⟩ := h
  have ha' : colAt r (s + 1) a ∈ alFix := by rcases ha with e | e | e <;> rw [e] <;> decide
  have hb' : colAt r (s + 1) b ∈ alFix := by rcases hb with e | e | e <;> rw [e] <;> decide
  exact ⟨al_still inst r d hadm s a ha', al_still inst r d hadm s b hb'⟩

/-- The pivots stay put over an interval: if `AlPF r a b u` holds for every `u` with `m < u ≤ s` (and `m ≤ s`), then `r.posAt s a = r.posAt m a` and `r.posAt s b = r.posAt m b`, by induction on `s` with `al_pf_step` at each step. -/
theorem al_static {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (m s : ℕ)
    (hms : m ≤ s) : (∀ u, m < u → u ≤ s → AlPF r a b u) →
      r.posAt s a = r.posAt m a ∧ r.posAt s b = r.posAt m b := by
  induction s, hms using Nat.le_induction with
  | base => exact fun _ => ⟨rfl, rfl⟩
  | succ s hs ih =>
    intro h
    obtain ⟨h1, h2⟩ := ih fun u hu hu' => h u hu (by omega)
    obtain ⟨h3, h4⟩ := al_pf_step inst r d hadm (h (s + 1) (by omega) le_rfl)
    exact ⟨h3.trans h1, h4.trans h2⟩

/-- A *Look* persists until a *Compute*: if robot `l` is `.looked a' cf` at `m`, and `r.ev v ≠ .compute l` for every `v` with `m ≤ v < s`, then at `s` the phase is still `.looked a' cf` and the position and colour of `l` are unchanged from `m`. -/
theorem al_persist {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (l : Fin k)
    (a' : PlaneAdv k) (cf : Fin k → P × Col) (m : ℕ) (h0 : (r.state m).phase l = .looked a' cf)
    (s : ℕ) (hms : m ≤ s) : (∀ v, m ≤ v → v < s → r.ev v ≠ .compute l) →
      (r.state s).phase l = .looked a' cf ∧ r.posAt s l = r.posAt m l ∧
        colAt r s l = colAt r m l :=
  MobilityMatters.Survey.MutualVisibility.Shared.DgSinceCommon.dup_persist inst r d hadm l a' cf m h0 s hms

/-- The state following a *Look*: if `r.ev m = .look l` and `l` is idle at `m`, then for every `u` with `m < u ≤ s` and no `r.ev v = .compute l` with `m < v < s`, `l` remains `.looked (r.adv m) (r.state m).seen` at `u`, with the same position and colour as at `m`. The first step is the *Look* itself, the rest follow from `al_persist`. -/
theorem al_since {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (l : Fin k) (m : ℕ)
    (hev : r.ev m = .look l) (hid : (r.state m).phase l = .idle) (s : ℕ)
    (hnc : ∀ v, m < v → v < s → r.ev v ≠ .compute l) :
    ∀ u, m < u → u ≤ s → (r.state u).phase l = .looked (r.adv m) (r.state m).seen ∧
      r.posAt u l = r.posAt m l ∧ colAt r u l = colAt r m l :=
  MobilityMatters.Survey.MutualVisibility.Shared.DgSinceCommon.dup_since inst r d hadm l m hev hid s hnc

/-! ## Views and the window -/

/-- A seen robot (or the robot itself) is in the view. -/
theorem al_mem {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (m : ℕ)
    (i : Fin k) (σ : ℝ) (j : Fin k) (h : j = i ∨ SeesFatBoundary (r.posAt m) i j) :
    (flipX σ (r.posAt m j), colAt r m j) ∈ flipO σ (viewAt r m i) := by
  refine Finset.mem_image_of_mem (fun x : P × Col => (flipX σ x.1, x.2))
    ((Bridge.fb_mem_gviewF _ _ _).2 ⟨j, ?_, rfl⟩)
  by_cases hj : j = i
  · exact Or.inl hj
  · exact Or.inr ⟨hj, h.resolve_left hj⟩

theorem al_view_cases {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {m : ℕ} {i : Fin k} {σ : ℝ} {x : P × Col} (hx : x ∈ flipO σ (viewAt r m i)) :
    ∃ j, x = (flipX σ (r.posAt m j), colAt r m j) := by
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨j, -, rfl⟩ := (Bridge.fb_mem_gviewF _ _ _).1 hz
  exact ⟨j, rfl⟩

theorem al_pair (O : Finset (P × Col)) (A B : P × Col) (hAB : pivs O = {A, B})
    (hY : A.1 1 = B.1 1) :
    pY O = A.1 1 ∧ cx O = (A.1 0 + B.1 0) / 2 ∧ rad O = |A.1 0 - B.1 0| / 2 :=
  MobilityMatters.Survey.MutualVisibility.Shared.DupDgRstep.dup_pair O A B hAB hY

/-- The data of the arranged window, with clause 8 of `DodgePart` up to `t + 1`. -/
structure AlW {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (a b : Fin k) (t₀ t : ℕ) : Prop where
  adm : RunAdmitted bhagatProg inst r d
  arr : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r a b t₀ s
  win : ∀ s, t₀ ≤ s → s ≤ t → Win r a b t₀ s
  ent : Entrants r {a, b} (t + 1)
  h8 : ∀ s, t₀ ≤ s → s ≤ t + 1 → (∃ l, colAt r s l ∈ dodgeFam) → AlPF r a b s
  sep : ∀ s ≤ t, ∀ u v, u ≠ v → 2 ≤ dist (r.posAt s u) (r.posAt s v)
  inv : ∀ s ≤ t, Inv r s
  al : ∀ s, t₀ ≤ s → s ≤ t → PrefreeSel.AlInv r a b t₀ s ∧ PrefreeInv.FreeInv r a b t₀ s ∧
    PrefreeWindow.NoHBFree r a b t₀ s

/-- The window data from the hypotheses of the arranged step (`al` by `PrefreeWindow`). -/
theorem al_mk {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {a b : Fin k} {t₀ t : ℕ} (hadm : RunAdmitted bhagatProg inst r d)
    (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r a b t₀ s) (hW : ∀ s, t₀ ≤ s → s ≤ t → Win r a b t₀ s)
    (hent : Entrants r {a, b} (t + 1))
    (h8 : ∀ s, t₀ ≤ s → s ≤ t + 1 → (∃ l, colAt r s l ∈ dodgeFam) → AlPF r a b s)
    (hinv : ∀ s ≤ t, Inv r s) : AlW inst r d a b t₀ t :=
  ⟨hadm, hH, hW, hent, h8, fun s hs => sep_of_inv r s (hinv s hs), hinv, fun s h1 h2 => by
    obtain ⟨i1, i2, -, -, i5⟩ := PrefreeWindow.al_window_inv inst r d hadm a b t₀ t hH hW hinv
      (fun u hu => hent u (by omega)) s h1 h2
    exact ⟨i1, i2, i5⟩⟩

theorem al_E {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {a b : Fin k} {t₀ t : ℕ} (W : AlW inst r d a b t₀ t) (s : ℕ)
    (hs : s ≤ t) : ∀ l, colAt r s l ∈ pivFam → l = a ∨ l = b := by
  intro l hl
  by_contra hn
  exact W.ent s (by omega) l (by simpa using hn) (Finset.mem_union_right _ hl)

theorem al_piv {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {a b : Fin k} {t₀ t : ℕ} (W : AlW inst r d a b t₀ t) (s : ℕ)
    (h0 : t₀ ≤ s) (hs : s ≤ t) : PivPart r a b t₀ s := by
  obtain ⟨-, -, hP, -⟩ := W.arr s h0 hs
  exact hP

theorem al_rad {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {a b : Fin k} {t₀ t : ℕ} (W : AlW inst r d a b t₀ t) (s : ℕ)
    (h0 : t₀ ≤ s) (hs : s ≤ t) : 7 ≤ radAt r a b s := by
  obtain ⟨-, -, -, -, -, hg, -⟩ := al_piv W s h0 hs
  unfold radAt
  linarith

theorem al_view {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {a b : Fin k} {t₀ t : ℕ} (W : AlW inst r d a b t₀ t) (m : ℕ)
    (h0 : t₀ ≤ m) (hm : m ≤ t) (i : Fin k) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hT : TwoPiv (flipO σ (viewAt r m i))) :
    pY (flipO σ (viewAt r m i)) = lpY r a t₀ ∧
      cx (flipO σ (viewAt r m i)) = σ * cxAt r a b m ∧
      rad (flipO σ (viewAt r m i)) = radAt r a b m := by
  obtain ⟨-, -, hya, hyb, -, hg, -⟩ := al_piv W m h0 hm
  set A : P × Col := (flipX σ (r.posAt m a), colAt r m a) with hAdef
  set B : P × Col := (flipX σ (r.posAt m b), colAt r m b) with hBdef
  have hsub : pivs (flipO σ (viewAt r m i)) ⊆ {A, B} := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
    obtain ⟨j, rfl⟩ := al_view_cases hx1
    by_cases hja : j = a
    · rw [hja]; exact Finset.mem_insert_self _ _
    by_cases hjb : j = b
    · rw [hjb]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exfalso
    have hn : j ∉ ({a, b} : Finset (Fin k)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hja, hjb⟩
    exact W.ent m (by omega) j hn (Finset.mem_union_right _ hx2)
  have heq : pivs (flipO σ (viewAt r m i)) = {A, B} :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hT.1]; exact Finset.card_le_two)
  have hy' : A.1 1 = B.1 1 := by
    simp only [hAdef, hBdef, flip_apply1]; rw [hya, hyb]
  obtain ⟨h1, h3, h4⟩ := al_pair _ A B heq hy'
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; simp only [hAdef, flip_apply1]; exact hya
  · rw [h3]; simp only [hAdef, hBdef, flip_apply0]; unfold cxAt; ring
  · rw [h4]; simp only [hAdef, hBdef, flip_apply0]; unfold radAt
    rw [← mul_sub, abs_mul]
    rcases hσ with rfl | rfl <;> norm_num

/-- The line seen in the snapshot of an aligning or dodging robot. -/
theorem al_dsnap {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {a b : Fin k} {t₀ t : ℕ} (W : AlW inst r d a b t₀ t) (s : ℕ)
    (h0 : t₀ ≤ s) (hs : s ≤ t) (l : Fin k) (a' : PlaneAdv k) (cf : Fin k → P × Col)
    (hph : (r.state s).phase l = .looked a' cf) (hc : colAt r s l ∈ dodgeFam) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hT : TwoPiv (flipO σ (gviewF cf l))) :
    pY (flipO σ (gviewF cf l)) = lpY r a t₀ := by
  obtain ⟨hRW, -, -, -, -, -, hSn, -⟩ := W.arr s h0 hs
  rcases hSn l a' cf hph with ⟨m, h1, h2, hev, hid, hcf, hnc⟩ | ⟨h0', hnc⟩
  · have hO : gviewF cf l = viewAt r m l := by rw [hcf]; rfl
    rw [hO] at hT ⊢
    exact (al_view W m h1 (by omega) l hσ hT).1
  · exfalso
    obtain ⟨-, -, g3⟩ := al_persist inst r d W.adm l a' cf t₀ h0' s h0 hnc
    rw [g3] at hc
    rcases readyW_cols hRW l with e | e | e <;> rw [e] at hc <;> exact absurd hc (by decide)

theorem al_secY {O : Finset (P × Col)} {x : P × Col} (hx : x ∈ O) (hl : x.1 1 < pY O) :
    x.1 1 ≤ secY O := by
  have h : x ∈ lowS O := Finset.mem_filter.2 ⟨hx, hl⟩
  unfold secY
  rw [dite_eq_left ⟨x, h⟩]
  exact Finset.le_sup' (fun x : P × Col => x.1 1) h

/-- **No robot slightly higher**: from a two-pivot view with `i` on its secondary line, no robot has
its height in `(y_i, L_p - 2]`, hidden or not. -/
theorem al_low {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (s : ℕ)
    (h0 : t₀ ≤ s) (hs : s ≤ t) (i : Fin k) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hT : TwoPiv (flipO σ (viewAt r s i)))
    (hsec : flipX σ (r.posAt s i) 1 = secY (flipO σ (viewAt r s i))) (l : Fin k) :
    r.posAt s l 1 ≤ r.posAt s i 1 ∨ lpY r x t₀ - 2 < r.posAt s l 1 := by
  by_contra hc
  push Not at hc
  obtain ⟨c1, c2⟩ := hc
  have hl : l ≠ i := by
    rintro rfl
    exact lt_irrefl _ c1
  obtain ⟨f, hfi, f1, f2, -, hsee⟩ := sees_up_of_above (r.posAt s) (W.sep s hs) i l hl c1
  have hpY := (al_view W s h0 hs i hσ hT).1
  have h1 : flipX σ (r.posAt s f) 1 ≤ secY (flipO σ (viewAt r s i)) :=
    al_secY (x := (flipX σ (r.posAt s f), colAt r s f)) (al_mem r s i σ f (Or.inr hsee)) (by
      show flipX σ (r.posAt s f) 1 < _
      rw [flip_apply1, hpY]
      linarith)
  rw [← hsec, flip_apply1, flip_apply1] at h1
  linarith

/-- **What `AlignSel` says about the seen line mates**, in global coordinates. -/
theorem al_sel {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (m : ℕ)
    (h0 : t₀ ≤ m) (hm : m ≤ t) (i : Fin k) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hT : TwoPiv (flipO σ (viewAt r m i)))
    (hlow : flipX σ (r.posAt m i) 1 < pY (flipO σ (viewAt r m i)))
    (hsec : flipX σ (r.posAt m i) 1 = secY (flipO σ (viewAt r m i)))
    (hS : AlignSel (flipX σ (r.posAt m i)) (flipO σ (viewAt r m i))) :
    (∀ f, (f = i ∨ SeesFatBoundary (r.posAt m) i f) → r.posAt m f 1 = r.posAt m i 1 →
      ∀ e : ℝ, (e = 1 ∨ e = -1) → PrefreeSel.Low r x y t₀ m e →
        ¬ (0 < e * (r.posAt m f 0 - cxAt r x y m) ∧
          e * (r.posAt m f 0 - cxAt r x y m) < radAt r x y m)) ∧
    (r.posAt m i 0 = cxAt r x y m ∨
      ∀ f, (f = i ∨ SeesFatBoundary (r.posAt m) i f) → r.posAt m f 1 = r.posAt m i 1 →
        r.posAt m f 0 ≠ cxAt r x y m ∧ ∀ s : ℝ, (s = 1 ∨ s = -1) →
          0 < s * (r.posAt m i 0 - cxAt r x y m) → 0 < s * (r.posAt m f 0 - cxAt r x y m) →
            s * (r.posAt m i 0 - cxAt r x y m) ≤ s * (r.posAt m f 0 - cxAt r x y m)) := by
  have hss := sq_sigma hσ
  obtain ⟨-, hcx, hrad⟩ := al_view W m h0 hm i hσ hT
  have hmem : ∀ f, (f = i ∨ SeesFatBoundary (r.posAt m) i f) → r.posAt m f 1 = r.posAt m i 1 →
      (flipX σ (r.posAt m f), colAt r m f) ∈ onSec (flipO σ (viewAt r m i)) := by
    intro f hf hy
    have hfl : flipX σ (r.posAt m f) 1 = flipX σ (r.posAt m i) 1 := by
      rw [flip_apply1, flip_apply1, hy]
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨al_mem r m i σ f hf, ?_⟩, ?_⟩
    · show flipX σ (r.posAt m f) 1 < _
      rw [hfl]; exact hlow
    · show flipX σ (r.posAt m f) 1 = _
      rw [hfl]; exact hsec
  have hid : ∀ s a : ℝ, σ * s * (σ * a - σ * cxAt r x y m) = s * (a - cxAt r x y m) := by
    intro s a
    linear_combination (s * a - s * cxAt r x y m) * hss
  obtain ⟨-, -, -, -, hg⟩ := id hS
  constructor
  · rintro f hf hy e he hL ⟨g1, g2⟩
    have hE := al_E W m hm
    have hA := W.arr m h0 hm
    obtain ⟨hI, hF, hNB⟩ := W.al m h0 hm
    have hfs := PrefreeSel.fs_of_pivCol hA hE i hσ hT
      (PrefreeSel.als_free (flipX σ (r.posAt m i)) _ hS.2.1)
    have hsd := al_pm hσ (al_align_pm (flipX σ (r.posAt m i)) (flipO σ (viewAt r m i)))
    obtain ⟨hnd, hpf, -⟩ := PrefreeSel.fs_free hF hsd hfs
    have hlo : r.posAt m i 1 < lpY r x t₀ := by
      have := (PrefreeSel.vw hA hE i hσ hT).2.2
      rwa [this, flip_apply1] at hlow
    have hwt : ∀ l, r.posAt m l 1 = r.posAt m i 1 → colAt r m l ∈ waitingCol := by
      intro l hl
      rcases PrefreeSel.cls hA (W.win m h0 hm) hpf hnd l with ⟨-, h⟩ | ⟨-, h⟩ | h
      · linarith
      · linarith
      · exact h
    have hom : PrefreeSel.Om r m i := by
      have hc : ∀ c : Col, (c = cAlign1 ∨ c = cAlign1o) ∨ c = cAlign2 → c ∈ movingS := by decide
      exact (PrefreeSel.wait_cases _ (hwt i rfl)).resolve_right fun h =>
        hS.1 _ (al_mem r m i σ i (Or.inl rfl)) (hc _ h)
    exact PrefreeWindow.line_clear hI hNB hom (PrefreeWindow.selR_never hA hE hI hom hσ hT hS)
      ⟨_, hfs⟩ (fun u hu => PrefreeSel.top_of hA (W.inv m hm) hE i hσ hT hsec u
        (by linarith [PrefreeSel.wait5 hA hu])) (hwt f hy) hy he hL ⟨g1, g2⟩
  · rcases hg with h | ⟨hg, hcl, -⟩
    · left
      rw [flip_apply0, hcx] at h
      rcases hσ with h' | h' <;> rw [h'] at h <;> linarith
    · right
      intro f hf hy
      refine ⟨fun hx => ?_, fun s hs h1 h2 => ?_⟩
      · have hin : (flipX σ (r.posAt m f), colAt r m f) ∈ gRob (flipO σ (viewAt r m i)) := by
          refine Finset.mem_filter.2 ⟨hmem f hf hy, ?_⟩
          show flipX σ (r.posAt m f) 0 = _
          rw [flip_apply0, hcx, hx]
        rw [hg] at hin
        simp at hin
      · have hsg : sgn (flipX σ (r.posAt m i) 0 - cx (flipO σ (viewAt r m i))) = σ * s := by
          rw [flip_apply0, hcx]; exact al_sgn hσ hs h1
        rw [hsg] at hcl
        have h3 : σ * s * (flipX σ (r.posAt m i) 0 - cx (flipO σ (viewAt r m i))) ≤
            σ * s * (flipX σ (r.posAt m f) 0 - cx (flipO σ (viewAt r m i))) :=
          hcl _ (hmem f hf hy) (by
            show 0 < σ * s * (flipX σ (r.posAt m f) 0 - cx (flipO σ (viewAt r m i)))
            rw [flip_apply0, hcx, hid]; exact h2)
        simp only [flip_apply0, hcx, hid] at h3
        exact h3

/-- **What a selecting alignment *Look* shows** (`PrefreeSel.SelF`), from the view and the window invariants `AlInv`, `FreeInv` and
`NoHBFree` of `AlW` (through `PrefreeWindow.selF`). -/
theorem al_selF {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (m : ℕ)
    (h0 : t₀ ≤ m) (hm : m ≤ t) (i : Fin k) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hom : colAt r m i = cOff ∨ colAt r m i = cMid) (hT : TwoPiv (flipO σ (viewAt r m i)))
    (hlow : flipX σ (r.posAt m i) 1 < pY (flipO σ (viewAt r m i)))
    (hsec : flipX σ (r.posAt m i) 1 = secY (flipO σ (viewAt r m i)))
    (hnb : ¬ BothPivot (flipO σ (viewAt r m i)))
    (hS : AlignSel (flipX σ (r.posAt m i)) (flipO σ (viewAt r m i))) :
    ∃ e c z, PrefreeSel.AlC c ∧ PrefreeSel.SelF r x y t₀ m i e c z := by
  have hA := W.arr m h0 hm
  have hE := al_E W m hm
  obtain ⟨hI, hF, hNB⟩ := W.al m h0 hm
  have hsd := al_align_pm (flipX σ (r.posAt m i)) (flipO σ (viewAt r m i))
  have h1 := PrefreeSel.fs_of_pivCol hA hE i hσ hT
    (PrefreeSel.als_free (flipX σ (r.posAt m i)) _ hS.2.1)
  have h2 := (PrefreeSel.fs_free hF (al_pm hσ hsd) h1).2.2
  have h3 := PrefreeSel.freeS_of hA hE i hσ (al_pm hσ hsd) hT h2
  rw [← mul_assoc, sq_sigma hσ, one_mul] at h3
  have hc : PrefreeSel.AlC (bRule (flipX σ (r.posAt m i)) (colAt r m i) (flipO σ (viewAt r m i))).1 := by
    rw [al_bOff _ _ _ hom]
    unfold offRule interRule
    rw [if_pos ⟨hT, hlow⟩, if_neg (not_not.2 hsec), if_neg hnb, if_pos ⟨hS, h3⟩]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  obtain ⟨e, he⟩ := PrefreeWindow.selF hA (W.win m h0 hm) (W.inv m hm) hE hF hI hNB i hom _ _
    ⟨σ, hσ, rfl, rfl⟩ hc
  exact ⟨e, _, _, hc, he⟩

/-- **A selecting robot has shown only `off`/`mid` since `t₀`**, at one point. -/
theorem al_never {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (m : ℕ)
    (h0 : t₀ ≤ m) (hm : m ≤ t) (i : Fin k)
    (hom : colAt r m i = cOff ∨ colAt r m i = cMid) {e : ℝ} {c : Col} {z : P}
    (S : PrefreeSel.SelF r x y t₀ m i e c z) : ∀ u, t₀ ≤ u → u ≤ m →
      (colAt r u i = cOff ∨ colAt r u i = cMid) ∧ r.posAt u i = r.posAt m i := by
  obtain ⟨⟨q, hq, -⟩, -⟩ := (W.al m h0 hm).1
  have hN := PrefreeStep.sel_never h0 (W.arr m h0 hm) hom (fun h => (hq i h).2) S
  have h1 : r.posAt m i = r.posAt t₀ i := by
    obtain ⟨-, -, -, -, -, -, -, -, hOS, -⟩ := W.win m h0 hm
    exact hOS i hN
  intro u hu hum
  obtain ⟨-, -, -, -, -, -, -, -, hOS, -⟩ := W.win u hu (by omega)
  exact ⟨hN u hu hum, (hOS i fun s s0 s1 => hN s s0 (by omega)).trans h1.symm⟩

/-- **Two selectors on one line**: from a selecting *Look* of `i` at `m`, another selected and not
yet placed robot `l` at the height of `i` is on the other side of the window, both a radius out. -/
theorem al_two {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (m : ℕ)
    (h0 : t₀ ≤ m) (hm : m ≤ t) (i l : Fin k) (hl : l ≠ i)
    (hom : colAt r m i = cOff ∨ colAt r m i = cMid) {e : ℝ} {c : Col} {z : P}
    (S : PrefreeSel.SelF r x y t₀ m i e c z) (hAl : PrefreeSel.Act r t₀ m l) :
    r.posAt m l 1 = r.posAt m i 1 ∧ radAt r x y m ≤ e * (r.posAt m i 0 - cxAt r x y m) ∧
      radAt r x y m ≤ -e * (r.posAt m l 0 - cxAt r x y m) := by
  obtain ⟨⟨q, hq, -⟩, -⟩ := (W.al m h0 hm).1
  have hN := PrefreeStep.sel_never h0 (W.arr m h0 hm) hom (fun h => (hq i h).2) S
  obtain ⟨B, K⟩ := hq l hAl
  have hv := W.inv m hm
  obtain ⟨h1, h2, s, hs, h3, h4, h5⟩ := PrefreeStep.pair hl hAl B hN hv S
  rcases K with K | K
  swap
  · exact (PrefreeStep.pair_kb hl hAl B K hN hv S).elim
  have hne := PrefreeStep.pair_ka hl hAl B K hN hv S
  have hse : e = -s := by
    rcases S.he with rfl | rfl <;> rcases hs with rfl | rfl <;> first | rfl | (norm_num; done) |
      (exfalso; linarith)
  have hqe : (q l).1 = s := by
    have h6 := K.he
    rcases hs with rfl | rfl <;> rcases h6 with h6 | h6 <;> rw [h6] at hne ⊢ <;>
      first | rfl | (exfalso; apply hne; simp [hse])
  refine ⟨by rw [h1, h2], ?_, ?_⟩
  · by_contra! h
    exact S.s0 e S.he S.low ⟨h5, h⟩
  · rw [h1, hse, neg_neg]
    by_contra! h
    exact B.s0 s hs (hqe ▸ K.low) ⟨h3, h⟩

/-- **`DodgeSel`**: the robot is strictly inside the window. -/
theorem al_dsel {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (m : ℕ)
    (h0 : t₀ ≤ m) (hm : m ≤ t) (i : Fin k) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hT : TwoPiv (flipO σ (viewAt r m i)))
    (hS : DodgeSel (flipX σ (r.posAt m i)) (flipO σ (viewAt r m i))) :
    |r.posAt m i 0 - cxAt r x y m| < radAt r x y m := by
  have hss := sq_sigma hσ
  obtain ⟨-, hcx, hrad⟩ := al_view W m h0 hm i hσ hT
  obtain ⟨hne, hlt, -⟩ := hS
  have hp0 : flipX σ (r.posAt m i) 0 - cx (flipO σ (viewAt r m i)) =
      σ * r.posAt m i 0 - σ * cxAt r x y m := by rw [flip_apply0, hcx]
  rw [hp0] at hne hlt
  have hxc : r.posAt m i 0 ≠ cxAt r x y m := by
    intro h
    apply hne
    rw [h, sub_self]
    simp [sgn]
  obtain ⟨e, he, hex⟩ := al_side hxc
  rw [al_sgn hσ he hex, flip_apply0] at hlt
  have hpx := al_pivX (flipO σ (viewAt r m i)) (al_pm hσ he)
  rw [hcx, hrad] at hpx
  have h1 : σ * e * (σ * r.posAt m i 0 - pivX (flipO σ (viewAt r m i)) (σ * e)) =
      e * (r.posAt m i 0 - cxAt r x y m) - radAt r x y m := by
    rw [← hpx]
    linear_combination (e * r.posAt m i 0 - e * cxAt r x y m) * hss
  rw [h1] at hlt
  rw [al_abs he hex]
  linarith

/-! ## Robots with an upward target -/

/-- A selecting *Look* of robot `j` at `m`: `off`/`mid`, no `off`/`mid` robot higher, and the view
selects the alignment or the dodge. -/
structure AlStart {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (m : ℕ)
    (j : Fin k) : Prop where
  om : colAt r m j = cOff ∨ colAt r m j = cMid
  hi : ∀ l, (colAt r m l = cOff ∨ colAt r m l = cMid) → r.posAt m l 1 ≤ r.posAt m j 1
  sel : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ TwoPiv (flipO σ (viewAt r m j)) ∧
    flipX σ (r.posAt m j) 1 < pY (flipO σ (viewAt r m j)) ∧
    flipX σ (r.posAt m j) 1 = secY (flipO σ (viewAt r m j)) ∧
    (DodgeSel (flipX σ (r.posAt m j)) (flipO σ (viewAt r m j)) ∨
      AlignSel (flipX σ (r.posAt m j)) (flipO σ (viewAt r m j)))

theorem al_start_lt {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (m : ℕ)
    (h0 : t₀ ≤ m) (hm : m ≤ t) (j : Fin k) (h : AlStart r m j) :
    r.posAt m j 1 < lpY r x t₀ := by
  obtain ⟨σ, hσ, hT, hlow, -⟩ := h.sel
  rw [(al_view W m h0 hm j hσ hT).1, flip_apply1] at hlow
  exact hlow

/-- **The *Look* behind a held `align1`/`move1` output.** -/
theorem al_held {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (s : ℕ)
    (h0 : t₀ ≤ s) (hs : s ≤ t) (l : Fin k) (a' : PlaneAdv k) (cf : Fin k → P × Col)
    (hph : (r.state s).phase l = .looked a' cf) (hom : colAt r s l = cOff ∨ colAt r s l = cMid)
    (hp1 : (cf l).1 = r.posAt s l) (hc1 : (cf l).2 = colAt r s l) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1)
    (hnc : (bRule (flipX σ (r.posAt s l)) (colAt r s l) (flipO σ (gviewF cf l))).1 ∈ dodgeFam) :
    ∃ m, t₀ ≤ m ∧ m < s ∧ AlStart r m l ∧ r.posAt s l = r.posAt m l ∧
      r.posAt s x = r.posAt m x ∧ r.posAt s y = r.posAt m y ∧
      flipX σ (bRule (flipX σ (r.posAt s l)) (colAt r s l) (flipO σ (gviewF cf l))).2 1 =
        r.posAt s l 1 + 3 ∧
      |flipX σ (bRule (flipX σ (r.posAt s l)) (colAt r s l) (flipO σ (gviewF cf l))).2 0 -
        r.posAt s l 0| ≤ 5 / 4 := by
  obtain ⟨hT, hlow, hsec, hsel⟩ := al_off _ _ _ hom hnc
  have hout : (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 ∈
      ({cAlign1, cMv1, cAlign1o} : Finset Col) := by
    rw [hp1, hc1, gRule_eq]
    rcases hsel with ⟨-, hb⟩ | ⟨-, -, hb | hb⟩
    · rw [hb]; show cMv1 ∈ ({cAlign1, cMv1, cAlign1o} : Finset Col); decide
    · rw [hb]; show cAlign1 ∈ ({cAlign1, cMv1, cAlign1o} : Finset Col); decide
    · rw [hb]; show cAlign1o ∈ ({cAlign1, cMv1, cAlign1o} : Finset Col); decide
  have hz : ∃ T : ℝ, (T = 1 ∨ T = -1) ∧
      (bRule (flipX σ (r.posAt s l)) (colAt r s l) (flipO σ (gviewF cf l))).2 1 =
        flipX σ (r.posAt s l) 1 + 3 ∧
      0 ≤ T * ((bRule (flipX σ (r.posAt s l)) (colAt r s l) (flipO σ (gviewF cf l))).2 0 -
        flipX σ (r.posAt s l) 0) ∧
      T * ((bRule (flipX σ (r.posAt s l)) (colAt r s l) (flipO σ (gviewF cf l))).2 0 -
        flipX σ (r.posAt s l) 0) < 5 / 4 := by
    rcases hsel with ⟨hD, hb⟩ | ⟨-, -, hb | hb⟩
    · exact ⟨_, al_sgn_pm hD.1, by rw [hb]; exact UpAngleFeas.upDest'_y _ _ _ (by norm_num),
        by rw [hb]; exact UpAngleFeas.upDest'_shift _ _ (al_sgn_pm hD.1)⟩
    · exact ⟨_, al_align_pm _ _, by rw [hb]; exact al_up1 _ _ _,
        by rw [hb]; exact al_up _ _ _ (al_align_pm _ _)⟩
    · exact ⟨_, al_align_pm _ _, by rw [hb]; exact al_up1 _ _ _,
        by rw [hb]; exact al_up _ _ _ (al_align_pm _ _)⟩
  obtain ⟨T, hT1, hz, u1, u2⟩ := hz
  obtain ⟨-, -, -, -, -, hAH, -⟩ := W.win s h0 hs
  obtain ⟨m, h1, h2, hev, hid, hcf, hnc', hhi, -⟩ := hAH.2 l a' cf hph hom ⟨σ, hσ, hout⟩
  have hsince := al_since inst r d W.adm l m hev hid s hnc'
  obtain ⟨-, hpl, hcl⟩ := hsince s h2 le_rfl
  have hcm : colAt r m l = cOff ∨ colAt r m l = cMid := by rw [← hcl]; exact hom
  have hPF : ∀ u, m < u → u ≤ s → AlPF r x y u := by
    intro u hu hus
    refine al_pf_of (al_piv W u (by omega) (by omega)) fun hx => ?_
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hEN, -⟩ := W.win u (by omega) (by omega)
    obtain ⟨g1, -, g3⟩ := hsince u hu hus
    have := (hEN hx l).2 _ _ g1 (by rw [g3]; exact hcm) σ hσ
    rw [hcf] at hout
    exact this hout
  obtain ⟨hpa, hpb⟩ := al_static inst r d W.adm x y m s h2.le hPF
  refine ⟨m, h1, h2, ?_, hpl, hpa, hpb, ?_, ?_⟩
  · have hO : gviewF cf l = viewAt r m l := by rw [hcf]; rfl
    rw [hO] at hT hlow hsec hsel
    rw [hpl] at hlow hsec hsel
    exact ⟨hcm, hhi, σ, hσ, hT, hlow, hsec, hsel.imp (fun h => h.1) fun h => h.1⟩
  · rw [flip_apply1, hz, flip_apply1]
  · rw [flip_apply0]
    rw [flip_apply0] at u1 u2
    exact al_shift hσ hT1 u1 u2

/-- **A robot showing `align1`, `align2`, `move1` or `move2`** started at a selecting *Look* `m`;
the pivots have not moved since; it is higher than it was then, or it has not moved yet and goes up
by `3` (window induction). -/
theorem al_mov {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (s : ℕ)
    (h0 : t₀ ≤ s) : s ≤ t → ∀ j, colAt r s j ∈ alFam → ∃ m, t₀ ≤ m ∧ m < s ∧ AlStart r m j ∧
      r.posAt s x = r.posAt m x ∧ r.posAt s y = r.posAt m y ∧
      (∀ z : P, (r.state s).phase j = .moving z → r.posAt m j 1 < z 1) ∧
      (r.posAt m j 1 < r.posAt s j 1 ∨ (r.posAt s j = r.posAt m j ∧
        ∃ z : P, (r.state s).phase j = .moving z ∧ z 1 = r.posAt m j 1 + 3 ∧
          |z 0 - r.posAt m j 0| ≤ 5 / 4)) := by
  induction s, h0 using Nat.le_induction with
  | base =>
    intro hs j hc
    exfalso
    rcases readyW_cols (W.arr t₀ le_rfl hs).1 j with h | h | h <;> rw [h] at hc <;>
      exact absurd hc (by decide)
  | succ s h0 ih =>
    intro hs j hc
    obtain ⟨hx, hy⟩ := al_pf_step inst r d W.adm
      (W.h8 (s + 1) (by omega) (by omega) ⟨j, al_fam_dodge _ hc⟩)
    rcases al_rstep inst r d W.adm s j with ⟨hp, hcc, hph⟩ | ⟨-, hid, hp, hcc, hph⟩ |
      ⟨-, a, cf, hph, hp, hc1, hc2, σ, hσ, hcn, hpn⟩ | ⟨z, q, -, hph, hon, hcc, hph'⟩ |
      ⟨z, -, hph, hp, hcc, hph'⟩
    · obtain ⟨m, m0, m1, hst, mx, my, mz, md⟩ := ih (by omega) j (by rw [← hcc]; exact hc)
      exact ⟨m, m0, by omega, hst, hx.trans mx, hy.trans my, by rw [hph]; exact mz,
        by rw [hp, hph]; exact md⟩
    · obtain ⟨m, m0, m1, hst, mx, my, mz, md⟩ := ih (by omega) j (by rw [← hcc]; exact hc)
      refine ⟨m, m0, by omega, hst, hx.trans mx, hy.trans my, fun z hz => ?_, Or.inl ?_⟩
      · rw [hph] at hz; cases hz
      · rw [hp]
        rcases md with h | ⟨-, z, hz, -⟩
        · exact h
        · rw [hid] at hz; cases hz
    · rw [hc1, hc2] at hcn hpn
      have hcn' : colAt r (s + 1) j = (bRule (flipX σ (r.posAt s j)) (colAt r s j)
        (flipO σ (gviewF cf j))).1 := hcn
      have hpn' : (r.state (s + 1)).phase j = .moving (flipX σ (bRule (flipX σ (r.posAt s j))
        (colAt r s j) (flipO σ (gviewF cf j))).2) := hpn
      have hdf : (bRule (flipX σ (r.posAt s j)) (colAt r s j) (flipO σ (gviewF cf j))).1 ∈
          dodgeFam := by rw [← hcn']; exact al_fam_dodge _ hc
      -- an aligning or dodging robot that computes
      have cont : colAt r s j ∈ alFam → (∀ m, t₀ ≤ m → m < s → AlStart r m j →
          r.posAt m j 1 < r.posAt s j 1 → r.posAt m j 1 < flipX σ (bRule (flipX σ (r.posAt s j))
            (colAt r s j) (flipO σ (gviewF cf j))).2 1) →
          ∃ m, t₀ ≤ m ∧ m < s + 1 ∧ AlStart r m j ∧
            r.posAt (s + 1) x = r.posAt m x ∧ r.posAt (s + 1) y = r.posAt m y ∧
            (∀ z : P, (r.state (s + 1)).phase j = .moving z → r.posAt m j 1 < z 1) ∧
            (r.posAt m j 1 < r.posAt (s + 1) j 1 ∨ (r.posAt (s + 1) j = r.posAt m j ∧
              ∃ z : P, (r.state (s + 1)).phase j = .moving z ∧ z 1 = r.posAt m j 1 + 3 ∧
                |z 0 - r.posAt m j 0| ≤ 5 / 4)) := by
        intro hca htg
        obtain ⟨m, m0, m1, hst, mx, my, mz, md⟩ := ih (by omega) j hca
        have hlt : r.posAt m j 1 < r.posAt s j 1 := by
          rcases md with h | ⟨-, z, hz, -⟩
          · exact h
          · rw [hph] at hz; cases hz
        refine ⟨m, m0, by omega, hst, hx.trans mx, hy.trans my, fun z hz => ?_,
          Or.inl (by rw [hp]; exact hlt)⟩
        rw [hpn'] at hz
        cases hz
        exact htg m m0 m1 hst hlt
      have hbad : ∀ c : Col, colAt r (s + 1) j = c → c ∉ alFam → False := fun c h1 h2 =>
        h2 (by rw [← h1]; exact hc)
      rcases al_src _ _ _ hdf with h | h | h | h | h | h
      · obtain ⟨m, m0, m1, hst, hpl, mx, my, z1, z2⟩ := al_held W s h0 (by omega) j a cf hph
          (Or.inl h) hc1 hc2 σ hσ hdf
        rw [hpl] at z1 z2
        refine ⟨m, m0, by omega, hst, hx.trans mx, hy.trans my, fun z hz => ?_,
          Or.inr ⟨hp.trans hpl, _, hpn', ?_, ?_⟩⟩
        · rw [hpn'] at hz
          cases hz
          rw [hpl, z1]; linarith
        · rw [hpl]; exact z1
        · rw [hpl]; exact z2
      · obtain ⟨m, m0, m1, hst, hpl, mx, my, z1, z2⟩ := al_held W s h0 (by omega) j a cf hph
          (Or.inr h) hc1 hc2 σ hσ hdf
        rw [hpl] at z1 z2
        refine ⟨m, m0, by omega, hst, hx.trans mx, hy.trans my, fun z hz => ?_,
          Or.inr ⟨hp.trans hpl, _, hpn', ?_, ?_⟩⟩
        · rw [hpn'] at hz
          cases hz
          rw [hpl, z1]; linarith
        · rw [hpl]; exact z1
        · rw [hpl]; exact z2
      · refine cont (by rcases h with h | h <;> rw [h] <;> decide) fun m m0 m1 hst hlt => ?_
        rcases al_al1 (flipX σ (r.posAt s j)) _ h (flipO σ (gviewF cf j)) with ⟨-, hb⟩ | hb
        · rw [hb]
          show _ < flipX σ !₂[_, flipX σ (r.posAt s j) 1] 1
          rw [flip_apply1, al_v1, flip_apply1]; exact hlt
        · rw [hb]
          show _ < flipX σ (flipX σ (r.posAt s j)) 1
          rw [flip_apply1, flip_apply1]; exact hlt
      · refine cont (by rw [h]; decide) fun m m0 m1 hst hlt => ?_
        rw [h]
        rcases al_mv1 (flipX σ (r.posAt s j)) (flipO σ (gviewF cf j)) with ⟨hT, hb⟩ | hb
        · rw [hb]
          show _ < flipX σ !₂[_, _] 1
          rw [flip_apply1, al_v1,
            al_dsnap W s h0 (by omega) j a cf hph (by rw [h]; decide) hσ hT]
          linarith [al_start_lt W m m0 (by omega) j hst]
        · rw [hb]
          show _ < flipX σ (flipX σ (r.posAt s j)) 1
          rw [flip_apply1, flip_apply1]; exact hlt
      · rcases al_mv2 (flipX σ (r.posAt s j)) (flipO σ (gviewF cf j)) with ⟨-, hb⟩ | hb
        · rw [h, hb] at hcn'
          exact (hbad cMv3 hcn' (by decide)).elim
        · refine cont (by rw [h]; decide) fun m m0 m1 hst hlt => ?_
          rw [h, hb]
          show _ < flipX σ (flipX σ (r.posAt s j)) 1
          rw [flip_apply1, flip_apply1]; exact hlt
      · rcases al_mv3 (flipX σ (r.posAt s j)) (flipO σ (gviewF cf j)) with ⟨-, hb⟩ | hb
        · rw [h, hb] at hcn'
          exact (hbad cMv4 hcn' (by decide)).elim
        · rw [h, hb] at hcn'
          exact (hbad cMv3 hcn' (by decide)).elim
    · obtain ⟨m, m0, m1, hst, mx, my, mz, md⟩ := ih (by omega) j (by rw [← hcc]; exact hc)
      have hz1 := mz z hph
      obtain ⟨u, ⟨u0, u1⟩, hu⟩ := pc_segment_parameter _ _ _ hon
      refine ⟨m, m0, by omega, hst, hx.trans mx, hy.trans my, fun z' hz' => ?_, ?_⟩
      · rw [hph'] at hz'
        cases hz'
        exact hz1
      · rcases md with hlt | ⟨hpe, z', hz', g1, g2⟩
        · left
          rw [hu, al_par]
          have k1 := mul_nonneg u0 (sub_nonneg.2 hz1.le)
          rcases u0.eq_or_lt with h | h
          · rw [← h]; linarith
          · have k2 := mul_pos h (sub_pos.2 hz1)
            have k3 := mul_nonneg (sub_nonneg.2 u1) (sub_nonneg.2 hlt.le)
            nlinarith only [k2, k3]
        · rw [hph] at hz'
          cases hz'
          rcases u0.eq_or_lt with h | h
          · right
            refine ⟨?_, z, hph', g1, g2⟩
            rw [hu, ← h, zero_smul, add_zero]; exact hpe
          · left
            have k2 := mul_pos h (sub_pos.2 hz1)
            rw [hu, al_par, hpe]
            linarith
    · obtain ⟨m, m0, m1, hst, mx, my, mz, md⟩ := ih (by omega) j (by rw [← hcc]; exact hc)
      refine ⟨m, m0, by omega, hst, hx.trans mx, hy.trans my, fun z' hz' => ?_, Or.inl ?_⟩
      · rw [hph'] at hz'; cases hz'
      · rw [hp]; exact mz z hph

/-! ## The other robots at the aligning *Look* -/

/-- The target of a robot by its phase. -/
theorem al_tgt {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} (hadm : RunAdmitted bhagatProg inst r d) (s : ℕ) (l : Fin k) :
    tgt r s l = r.posAt s l ∨ (∃ z, (r.state s).phase l = .moving z ∧ tgt r s l = z) ∨
      ∃ (a : PlaneAdv k) (cf : Fin k → P × Col) (σ : ℝ), (r.state s).phase l = .looked a cf ∧
        (σ = 1 ∨ σ = -1) ∧ (cf l).1 = r.posAt s l ∧ (cf l).2 = colAt r s l ∧
        tgt r s l = flipX σ (bRule (flipX σ (r.posAt s l)) (colAt r s l)
          (flipO σ (gviewF cf l))).2 := by
  cases hph : (r.state s).phase l with
  | idle => left; simp [tgt, hph]
  | moving z =>
    right; left
    refine ⟨z, ?_, ?_⟩
    · rfl
    · unfold tgt; rw [hph]
  | looked a cf =>
    right; right
    obtain ⟨h1, h2, σ, hσ, h⟩ := tgt_looked inst r d hadm s l a cf hph
    refine ⟨a, cf, σ, ?_, hσ, h1, h2, ?_⟩
    · rfl
    · rw [h, h1, h2]; rfl

/-- **The robots of the upper part stay there**: their targets are above `L_p - 2`. -/
theorem al_high {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (s : ℕ)
    (h0 : t₀ ≤ s) (hs : s ≤ t) (l : Fin k)
    (hc : colAt r s l = cMv2 ∨ colAt r s l = cMv3 ∨ colAt r s l = cMv4 ∨ colAt r s l = cVertex ∨
      colAt r s l = cEmove) (hy : lpY r x t₀ - 2 < r.posAt s l 1) :
    lpY r x t₀ - 2 < tgt r s l 1 := by
  obtain ⟨-, -, -, -, hD, -⟩ := W.arr s h0 hs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hVH⟩ := W.win s h0 hs
  rcases al_tgt W.adm s l with ht | ⟨z, hz, ht⟩ | ⟨a, cf, σ, hph, hσ, -, -, ht⟩
  · rw [ht]; exact hy
  · rw [ht]
    rcases hc with h | h | h | h | h
    · obtain ⟨e, -, -, g, -⟩ := hD.2.2.2.2.1 l h
      rw [g z hz, al_v1]; linarith
    · linarith [((hD.2.2.2.2.2.1 l h).2.2 z hz).1]
    · linarith [((hD.2.2.2.2.2.2.1 l h).2.2.1 z hz).1]
    · linarith [(hVH.1 l (by rw [h]; decide)).2 z hz]
    · linarith [(hVH.1 l (by rw [h]; decide)).2 z hz]
  · have stay : lpY r x t₀ - 2 < flipX σ (flipX σ (r.posAt s l)) 1 := by
      rw [flip_apply1, flip_apply1]; exact hy
    rw [ht]
    rcases hc with h | h | h | h | h
    · rw [h]
      rcases al_mv2 (flipX σ (r.posAt s l)) (flipO σ (gviewF cf l)) with ⟨hT, hb⟩ | hb
      · have h1 := al_dsnap W s h0 hs l a cf hph (by rw [h]; decide) hσ hT
        rw [hb]
        show _ < flipX σ !₂[_, _] 1
        rw [flip_apply1, al_v1]
        have h2 := (al_topY (flipO σ (gviewF cf l))
          (sgn (flipX σ (r.posAt s l) 0 - cx (flipO σ (gviewF cf l))))).trans
          (le_max_left _ (pY (flipO σ (gviewF cf l)) + 1))
        change _ ≤ h3Y _ _ at h2
        linarith
      · rw [hb]; exact stay
    · rw [h]
      rcases al_mv3 (flipX σ (r.posAt s l)) (flipO σ (gviewF cf l)) with ⟨hT, hb⟩ | hb
      · have h1 := al_dsnap W s h0 hs l a cf hph (by rw [h]; decide) hσ hT
        rw [hb]
        show _ < flipX σ !₂[_, _] 1
        rw [flip_apply1, al_v1]
        have h2 := al_topY (flipO σ (gviewF cf l))
          (sgn (flipX σ (r.posAt s l) 0 - cx (flipO σ (gviewF cf l))))
        linarith
      · rw [hb]; exact stay
    · rw [h, al_mv4]; exact stay
    · rw [h, flip_apply1, al_vertex, flip_apply1]; exact hy
    · rw [h, al_emove]; exact stay

/-- **The reservations of the others at an aligning *Look* at `t`**: at rest at or below `i`, or
more than `6` higher, or on an upward leg from a selecting *Look* on the line of `i`. -/
theorem al_class {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (ht0 : t₀ ≤ t)
    (i : Fin k)
    (hio : ∀ m, t₀ ≤ m → m ≤ t → (colAt r m i = cOff ∨ colAt r m i = cMid) ∧
      r.posAt m i = r.posAt t i)
    (hno : ∀ l, r.posAt t l 1 ≤ r.posAt t i 1 ∨ lpY r x t₀ - 2 < r.posAt t l 1) (l : Fin k)
    (q : P) (hq : q ∈ res r t l) (hqY : q 1 < lpY r x t₀) :
    (q = r.posAt t l ∧ r.posAt t l 1 ≤ r.posAt t i 1) ∨ lpY r x t₀ - 2 < q 1 ∨
      ∃ (m : ℕ) (z : P), t₀ ≤ m ∧ m < t ∧ AlStart r m l ∧ r.posAt t l = r.posAt m l ∧
        r.posAt t x = r.posAt m x ∧ r.posAt t y = r.posAt m y ∧
        r.posAt t l 1 = r.posAt t i 1 ∧ q ∈ segment ℝ (r.posAt t l) z ∧
        z 1 = r.posAt t l 1 + 3 ∧ |z 0 - r.posAt t l 0| ≤ 5 / 4 ∧
        (PrefreeSel.Act r t₀ t l ∨ PrefreeInv.Dodger r t l) := by
  obtain ⟨-, -, hP, hRe, hD, -⟩ := W.arr t ht0 le_rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hHeld, -, -, hVH⟩ := W.win t ht0 le_rfl
  have hq' : q ∈ segment ℝ (r.posAt t l) (tgt r t l) := hq
  have up : ∀ c : ℝ, c ≤ r.posAt t l 1 → c ≤ tgt r t l 1 → c ≤ q 1 := by
    intro c h1 h2
    obtain ⟨u, ⟨u0, u1⟩, hu⟩ := pc_segment_parameter _ _ _ hq'
    rw [hu, al_par]
    have k1 := mul_nonneg u0 (sub_nonneg.2 h2)
    have k2 := mul_nonneg (sub_nonneg.2 u1) (sub_nonneg.2 h1)
    nlinarith only [k1, k2]
  have high : (colAt r t l = cMv2 ∨ colAt r t l = cMv3 ∨ colAt r t l = cMv4 ∨
      colAt r t l = cVertex ∨ colAt r t l = cEmove) → lpY r x t₀ - 2 < r.posAt t l 1 →
      lpY r x t₀ - 2 < q 1 := by
    intro hc hy
    have h1 := al_high W t ht0 le_rfl l hc hy
    exact lt_of_lt_of_le (lt_min hy h1) (up _ (min_le_left _ _) (min_le_right _ _))
  have still : tgt r t l = r.posAt t l → q = r.posAt t l := fun h => by
    rw [h, segment_same] at hq'
    exact Set.mem_singleton_iff.1 hq'
  by_cases hxy : l = x ∨ l = y
  · exfalso
    have h1 : lpY r x t₀ ≤ q 1 := by
      rcases hxy with h | h <;> rw [h] at up
      · exact up _ hP.2.2.1.ge hP.2.2.2.2.2.2.1.ge
      · exact up _ hP.2.2.2.1.ge hP.2.2.2.2.2.2.2.ge
    linarith
  push Not at hxy
  -- a robot that started at a selecting *Look*
  have hst_hi : ∀ m, t₀ ≤ m → m ≤ t → AlStart r m l → r.posAt t i 1 ≤ r.posAt m l 1 := by
    intro m m0 m1 hst
    obtain ⟨g1, g2⟩ := hio m m0 m1
    rw [← g2]
    exact hst.hi i g1
  have mover : colAt r t l ∈ alFam → r.posAt t l 1 ≤ r.posAt t i 1 →
      ∃ (m : ℕ) (z : P), t₀ ≤ m ∧ m < t ∧ AlStart r m l ∧ r.posAt t l = r.posAt m l ∧
        r.posAt t x = r.posAt m x ∧ r.posAt t y = r.posAt m y ∧
        r.posAt t l 1 = r.posAt t i 1 ∧ q ∈ segment ℝ (r.posAt t l) z ∧
        z 1 = r.posAt t l 1 + 3 ∧ |z 0 - r.posAt t l 0| ≤ 5 / 4 ∧
        (PrefreeSel.Act r t₀ t l ∨ PrefreeInv.Dodger r t l) := by
    intro hc hle
    obtain ⟨m, m0, m1, hst, mx, my, -, md⟩ := al_mov W t ht0 le_rfl l hc
    have h1 := hst_hi m m0 m1.le hst
    rcases md with h | ⟨hpe, z, hz, g1, g2⟩
    · exact absurd h (by linarith)
    · have htz : tgt r t l = z := by unfold tgt; rw [hz]
      rw [htz] at hq'
      refine ⟨m, z, m0, m1, hst, hpe, mx, my, le_antisymm hle (by rw [hpe]; exact h1), hq', ?_, ?_, ?_⟩
      · rw [hpe]; exact g1
      · rw [hpe]; exact g2
      · have hcl : ∀ c : Col, c ∈ alFam → ((c = cAlign1 ∨ c = cAlign1o) ∨ c = cAlign2) ∨
            c ∈ mvFam := by decide
        rcases hcl _ hc with h | h
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inr (Or.inl h)
  have hcls : ∀ c : Col, c ∈ restFam → (c = cOff ∨ c = cMid) ∨
      (c = cAlign1 ∨ c = cAlign2 ∨ c = cAlign1o) ∨ c = cMv1 ∨ c = cMv2 ∨ c = cMv3 ∨ c = cMv4 ∨ c = cVertex ∨ c = cEmove := by decide
  rcases hcls _ (hRe.1 l hxy.1 hxy.2) with hom | h | h | h | h | h | h | h
  · -- `off`/`mid`
    have hle : r.posAt t l 1 ≤ r.posAt t i 1 := by
      rcases hno l with h | h
      · exact h
      · rcases hD.1 l hom with h' | ⟨h', -⟩ <;> linarith
    rcases al_tgt W.adm t l with ht | ⟨z, hz, ht⟩ | ⟨a, cf, σ, hph, hσ, hc1, hc2, ht⟩
    · exact Or.inl ⟨still ht, hle⟩
    · exact Or.inl ⟨still (by rw [ht]; exact offmid_pending inst r d W.adm t l z hom hz), hle⟩
    · by_cases hnc : (bRule (flipX σ (r.posAt t l)) (colAt r t l) (flipO σ (gviewF cf l))).1 ∈
          dodgeFam
      · obtain ⟨m, m0, m1, hst, hpl, mx, my, z1, z2⟩ := al_held W t ht0 le_rfl l a cf hph hom
          hc1 hc2 σ hσ hnc
        rw [← ht] at z1 z2
        have h1 := hst_hi m m0 m1.le hst
        rw [← hpl] at h1
        refine Or.inr (Or.inr ⟨m, _, m0, m1, hst, hpl, mx, my, le_antisymm hle h1, hq', z1, z2, ?_⟩)
        have hge : gRule σ (cf l).1 (cf l).2 (gviewF cf l) =
            ((bRule (flipX σ (r.posAt t l)) (colAt r t l) (flipO σ (gviewF cf l))).1,
              flipX σ (bRule (flipX σ (r.posAt t l)) (colAt r t l) (flipO σ (gviewF cf l))).2) := by
          rw [gRule_eq, hc1, hc2]
        rcases (al_off _ _ _ hom hnc).2.2.2 with ⟨-, hb⟩ | ⟨-, -, hb | hb⟩
        · exact Or.inr (Or.inr ⟨a, cf, hph, hom, σ, hσ, by rw [hge, hb]⟩)
        · exact Or.inl (Or.inl ⟨hom, _, _, ⟨a, cf, σ, hph, hσ, rfl, rfl⟩,
            by rw [hge, hb]; exact Or.inl rfl⟩)
        · exact Or.inl (Or.inl ⟨hom, _, _, ⟨a, cf, σ, hph, hσ, rfl, rfl⟩,
            by rw [hge, hb]; exact Or.inr rfl⟩)
      · left
        refine ⟨still ?_, hle⟩
        have hout := al_off_out (flipX σ (r.posAt t l)) (colAt r t l) (flipO σ (gviewF cf l)) hom
        have g1 := hHeld l a cf hph hom σ hσ
        rw [hc1, hc2] at g1
        have hcls' : ∀ c : Col, c ∈ ({cOff, cMid, cAlign1, cMv1, cAlign1o} : Finset Col) ∪ candFam ∪ pivFam →
            c ∉ candFam ∪ pivFam → c ∉ dodgeFam → c = cOff ∨ c = cMid := by decide
        have g3 : flipX σ (bRule (flipX σ (r.posAt t l)) (colAt r t l)
            (flipO σ (gviewF cf l))).2 = r.posAt t l :=
          offmid_grule_tgt hσ (r.posAt t l) (colAt r t l) (gviewF cf l) (hcls' _ hout g1 hnc)
        rw [ht, g3]
  · -- `align1`, `align2`
    have h5 := (hD.2.1 l h).1
    have hle : r.posAt t l 1 ≤ r.posAt t i 1 := by
      rcases hno l with h' | h'
      · exact h'
      · linarith
    exact Or.inr (Or.inr (mover (by rcases h with h | h | h <;> rw [h] <;> decide) hle))
  · -- `move1`
    have h5 : r.posAt t l 1 + 2 < lpY r x t₀ := by
      rcases (hD.2.2.2.1 l h).1.2 with ⟨h', -⟩ | ⟨h', -⟩ <;> linarith
    have hle : r.posAt t l 1 ≤ r.posAt t i 1 := by
      rcases hno l with h' | h'
      · exact h'
      · linarith
    exact Or.inr (Or.inr (mover (by rw [h]; decide) hle))
  · -- `move2`
    rcases hno l with h' | h'
    · exact Or.inr (Or.inr (mover (by rw [h]; decide) h'))
    · exact Or.inr (Or.inl (high (Or.inl h) h'))
  · exact Or.inr (Or.inl (high (Or.inr (Or.inl h)) (by linarith [(hD.2.2.2.2.2.1 l h).1])))
  · exact Or.inr (Or.inl (high (Or.inr (Or.inr (Or.inl h)))
      (by linarith [(hD.2.2.2.2.2.2.1 l h).1])))
  · exact Or.inr (Or.inl (high (Or.inr (Or.inr (Or.inr (Or.inl h))))
      (by linarith [(hVH.1 l (by rw [h]; decide)).1])))
  · exact Or.inr (Or.inl (high (Or.inr (Or.inr (Or.inr (Or.inr h))))
      (by linarith [(hVH.1 l (by rw [h]; decide)).1])))

/-- **The alignment *Look* at `t`**: clauses (g) and (h). -/
theorem al_main {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (ht0 : t₀ ≤ t)
    (i : Fin k) (hev : r.ev t = .look i) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hom : colAt r t i = cOff ∨ colAt r t i = cMid) (hT : TwoPiv (flipO σ (viewAt r t i)))
    (hlow : flipX σ (r.posAt t i) 1 < pY (flipO σ (viewAt r t i)))
    (hsec : flipX σ (r.posAt t i) 1 = secY (flipO σ (viewAt r t i)))
    (hnb : ¬ BothPivot (flipO σ (viewAt r t i)))
    (hS : AlignSel (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i))) (j : Fin k) (hj : j ≠ i)
    (q : P) (hq : q ∈ res r (t + 1) j) (hqY : flipX σ q 1 < pY (flipO σ (viewAt r t i))) :
    (upDest (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i))
          (alignSide (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i))) 3 0 -
        flipX σ (r.posAt t i) 0) * (flipX σ q 0 - flipX σ (r.posAt t i) 0) +
      (upDest (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i))
          (alignSide (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i))) 3 1 -
        flipX σ (r.posAt t i) 1) * (flipX σ q 1 - flipX σ (r.posAt t i) 1) ≤ 0 ∨
      6 < dist (flipX σ q) (flipX σ (r.posAt t i)) := by
  have hnl : ¬ (r.ev t = .look j ∧ (r.state t).phase j = .idle) := by
    intro h
    have h1 := h.1
    rw [hev] at h1
    cases h1
    exact hj rfl
  have hqt := (si_res_step r t j hnl).1 hq
  have hR := al_rad W t ht0 le_rfl
  obtain ⟨hpY, -, -⟩ := al_view W t ht0 le_rfl i hσ hT
  rw [hpY, flip_apply1] at hqY
  obtain ⟨hRW, -, hP, -⟩ := W.arr t ht0 le_rfl
  obtain ⟨e, c, z0, hcA, SF⟩ := al_selF W t ht0 le_rfl i hσ hom hT hlow hsec hnb hS
  have hio := al_never W t ht0 le_rfl i hom SF
  have hpos : r.posAt t i = r.posAt t₀ i := (hio t₀ le_rfl ht0).2.symm
  have hnp : colAt r t i ∉ pivFam := by rcases hom with h | h <;> rw [h] <;> decide
  have hh : r.posAt t i 1 + 8 < lpY r x t₀ := by
    rw [hpos]
    exact (hRW.1.2.2.2.2 i (fun h => hnp (by rw [h]; exact hP.1))
      (fun h => hnp (by rw [h]; exact hP.2.1))).2
  have hno := al_low W t ht0 le_rfl i hσ hT hsec
  rcases al_class W ht0 i hio hno j q hqt hqY with ⟨hqe, hle⟩ | h |
    ⟨m, z, m0, m1, hst, hpl, hpx, hpy, hy, hqs, hz1, hz0, hAD⟩
  · -- at rest, at or below `i`
    left
    rw [hqe]
    refine al_dot _ _ _ (al_align_pm _ _) _ (by rw [flip_apply1, flip_apply1]; exact hle) ?_
    intro hside
    have hTp := al_align_pm (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i))
    generalize alignSide (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) = T at hside hTp ⊢
    have hid : ∀ a : ℝ, T * σ * (a - r.posAt t i 0) = T * (σ * a - σ * r.posAt t i 0) := by
      intro a; ring
    rw [flip_apply0, flip_apply0, ← hid] at hside
    obtain ⟨f, f1, f2, f3, f4, f5, -⟩ := al_sight (r.posAt t) (W.sep t le_rfl) i (al_pm hTp hσ)
      (fun l' => (hno l').imp id fun h => by linarith) j hj hside.le hle
    refine ⟨(flipX σ (r.posAt t f), colAt r t f), ?_, ?_⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_filter.2
        ⟨al_mem r t i σ f (Or.inr f4), ?_⟩, ?_⟩, ?_⟩
      · show flipX σ (r.posAt t f) ≠ flipX σ (r.posAt t i)
        intro h
        have h1 := W.sep t le_rfl f i f1
        rw [flip_inj hσ h, dist_self] at h1
        norm_num at h1
      · show -T * (flipX σ (r.posAt t f) 0 - flipX σ (r.posAt t i) 0) ≤ 0
        rw [hid] at f2
        rw [flip_apply0, flip_apply0]
        linarith
      · show flipX σ (r.posAt t f) 1 ≤ flipX σ (r.posAt t i) 1
        rw [flip_apply1, flip_apply1]
        exact f3
    · show (flipX σ (r.posAt t j) 1 - flipX σ (r.posAt t i) 1) /
          dist (flipX σ (r.posAt t j)) (flipX σ (r.posAt t i)) ≤
        (flipX σ (r.posAt t f) 1 - flipX σ (r.posAt t i) 1) /
          dist (flipX σ (r.posAt t f)) (flipX σ (r.posAt t i))
      rw [flip_dist hσ, flip_dist hσ, flip_apply1, flip_apply1, flip_apply1]
      exact f5
  · right
    rw [flip_dist hσ]
    have := al_dy q (r.posAt t i)
    linarith
  · right
    rw [flip_dist hσ]
    obtain ⟨-, f1, f2⟩ := al_two W t ht0 le_rfl i j hj hom SF (hAD.resolve_right (SF.nd j))
    refine al_farpt hy ?_ hz1 hz0 hqs
    rcases SF.he with rfl | rfl
    · exact le_trans (by linarith) (neg_le_abs _)
    · exact le_trans (by linarith) (le_abs_self _)

/-- **#3797 piece**: the alignment-Look clause `LookPart` ((g), (h)) is kept by one step from a weak ready cut. -/
theorem arr_look (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (x y : Fin k) (t₀ t : ℕ) (ht : t₀ ≤ t)
    (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hWin : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) (hinv : ∀ s ≤ t + 1, Inv r s)
    (hent : Entrants r {x, y} (t + 1))
    (hpiv : PivPart r x y t₀ (t + 1))
    (hrest : RestPart r x y t₀ (t + 1))
    (hdodge : DodgePart r x y t₀ (t + 1))
    (hexp : ExpPart r x y t₀ (t + 1)) :
    LookPart r t₀ (t + 1) := by
  have _hk := hk
  have _hinj := hinj
  have _hfat := hfat
  have _hpiv := hpiv
  have _hrest := hrest
  have _hexp := hexp
  have W : AlW inst r d x y t₀ t := by
    refine al_mk hadm hH hWin hent (fun s h0 hs hex => ?_) (fun s hs => hinv s (by omega))
    rcases Nat.lt_or_ge t s with h | h
    · obtain rfl : s = t + 1 := by omega
      exact hdodge.2.2.2.2.2.2.2 hex
    · obtain ⟨-, -, -, -, hD, -⟩ := hH s h0 h
      exact hD.2.2.2.2.2.2.2 hex
  intro s i _ hst hev hid a' cf hph σ hσ p O hp hO hom hlow hsec hnb hS
  have hs : s = t := by omega
  rw [hs] at hev hid hp hom
  obtain ⟨g, -, -⟩ := al_since inst r d hadm i t hev hid (t + 1)
    (fun v h1 h2 => absurd h1 (by omega)) (t + 1) (by omega) le_rfl
  rw [g] at hph
  cases hph
  have hV : O = flipO σ (viewAt r t i) := hO
  rw [hV, hp] at hlow hsec hS ⊢
  rw [hV] at hnb
  refine ⟨?_, fun j hj q hq hqY => ?_⟩
  · exact look_gap r x y t₀ t (hH t ht le_rfl).2 (fun s hs => hent s (by omega)) i σ hom hlow.1 hsec
  · exact al_main W ht i hev hσ hom hlow.1 hlow.2 hsec hnb hS j hj q hq hqY

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertArrLook
