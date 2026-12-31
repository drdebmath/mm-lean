module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.SafetyInv
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.EntrantsS2SeesAbove

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): while every robot is `off`, no robot below the top has a pending move (vt_quiet_tgt)

Piece of hub task #3539 (`SafetyOffVdestTgt.vdest_tgt_low`).  **To prove** `vt_quiet_tgt`: if every
robot shows `off` at every time `s ≤ t` and every robot other than `i` is strictly below `i` at
`t`, then every robot `j ≠ i` that is not idle at `t` has its target at its position.  Route (engine
and rule only): (1) a *Compute* that yields `off` yields a stay: `(bRule p cOff O).1 = cOff →
(bRule p cOff O).2 = p` (`offRule`: `interRule` moves only with `cMv1`/`cAlign1`; `selectRule` moves
only with `cVmove`), so by induction on `s ≤ t` (`SafetyInv.si_cases`, `Bridge.compute_gRule`) a
`moving y` robot has `y` at its position and no robot moves: positions at `s ≤ t` are those at `t`;
(2) a `looked` robot `j` holds the snapshot of a time `s < t` (`EntrantsS2Look.el_inv`,
`SafetyInv.tgt_looked`), the configuration at `s` = at `t`, where `j` is below `i`, so it sees a
robot above it (`SeesAbove.sees_above`, separation from `Inv`); every seen colour is `off`, so
`TwoPiv` fails and `selectRule` takes none of its moving branches (branch 1 needs nothing above,
branch 2 a `moverS1` robot above, branch 3 a `pivot`): the target is the position (`Bridge.fb_flip_flip`).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.2 (S2), Lemma 3.1 (piece) | `vt_quiet_tgt` | PROVED (hub task #3678) |

Status (hub task #3678): PROVED.  Rule helpers: `vq_stay` (an `off` robot whose new colour is
`off` stays), `vq_gstay` (the same for `gRule`), `vq_quiet` (an `off` robot that sees a robot above
it in an all-`off` view keeps colour and position).  Run part: by induction on `s ≤ t`, every
`moving y` robot has `y` at its position and every snapshot held by a `looked` robot is the
configuration at `s`, all `off` (`si_cases`, `si_pos_mem`, `Bridge.compute_gRule`); no robot moves
before `t`.  At `t`, a looked `j ≠ i` sees a robot above it (`SeesAbove.sees_above`), so
`tgt_looked` and `vq_quiet` give target = position.  Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyOffVdestTgtQuiet

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv

/-- `flipX` keeps the `y` coordinate. -/
theorem vq_flip1 (σ : ℝ) (x : P) : flipX σ x 1 = x 1 := by simp [flipX]

/-- An `off` robot whose new colour is `off` stays where it is. -/
theorem vq_stay (p : P) (O : Finset (P × Col)) (h : (bRule p cOff O).1 = cOff) :
    (bRule p cOff O).2 = p := by
  unfold bRule at h ⊢
  rw [if_pos (Or.inl rfl)] at h ⊢
  unfold offRule interRule selectRule at h ⊢
  split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)) | (dsimp only at h; exact absurd h (alignCol_ne _ _ (by decide) (by decide)))

/-- `vq_stay` for the rule in global coordinates. -/
theorem vq_gstay {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col))
    (h : (gRule σ p cOff O).1 = cOff) : (gRule σ p cOff O).2 = p := by
  unfold gRule at h ⊢
  dsimp only at h ⊢
  rw [vq_stay _ _ h, Bridge.fb_flip_flip hσ]

/-- An `off` robot that sees a robot above it, in a view where every robot is `off`, keeps its
colour and its position. -/
theorem vq_quiet (p : P) (O : Finset (P × Col)) (hne : (aboveS p O).Nonempty)
    (hc : ∀ x ∈ O, x.2 = cOff) : bRule p cOff O = (cOff, p) := by
  obtain ⟨x0, hx0⟩ := hne
  have hx0O : x0 ∈ O := (Finset.mem_filter.1 (Finset.mem_filter.1 hx0).1).1
  have hx0c := hc x0 hx0O
  have hnp : ¬ TwoPiv O := by
    intro h
    have h0 : pivs O = ∅ := by
      unfold pivs
      rw [Finset.filter_eq_empty_iff]
      intro x hx
      rw [hc x hx]
      decide
    have h1 := h.1
    rw [h0, Finset.card_empty] at h1
    norm_num at h1
  unfold bRule
  rw [if_pos (Or.inl rfl)]
  unfold offRule
  rw [if_neg (fun h => hnp h.1)]
  unfold selectRule
  rw [if_neg (not_not.2 rfl),
    if_neg (fun h => by rw [h.1] at hx0; exact Finset.notMem_empty _ hx0),
    if_neg (fun h => by have h2 := h.2.1 x0 hx0; rw [hx0c] at h2; exact absurd h2 (by decide)),
    if_neg (fun h => by have h2 := h.2.1 x0 hx0; rw [hx0c] at h2; exact absurd h2 (by decide))]

/-- `vq_quiet` for the rule in global coordinates: the target is the own point. -/
theorem vq_gquiet {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col))
    (hne : (aboveS (flipX σ p) (O.image (fun x => (flipX σ x.1, x.2)))).Nonempty)
    (hc : ∀ x ∈ O, x.2 = cOff) : (gRule σ p cOff O).2 = p := by
  have hc' : ∀ x ∈ O.image (fun x => (flipX σ x.1, x.2)), x.2 = cOff := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact hc y hy
  unfold gRule
  dsimp only
  rw [vq_quiet _ _ hne hc']
  exact Bridge.fb_flip_flip hσ p

set_option maxHeartbeats 1000000 in
/-- The *looked* case at `t`: a looked robot below `i` whose snapshot is the configuration at
`t`, all `off`, has its target at its position. -/
theorem vq_looked {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (t : ℕ) (i : Fin k)
    (hinv : Inv r t) (hlow : ∀ j, j ≠ i → r.posAt t j 1 < r.posAt t i 1)
    (j : Fin k) (hji : j ≠ i) (a : PlaneAdv k) (cf : Fin k → P × Col)
    (hph : (r.state t).phase j = .looked a cf) (hcf : ∀ m, cf m = (r.posAt t m, cOff)) :
    tgt r t j = r.posAt t j := by
  obtain ⟨-, -, σ, hσ, htg⟩ := tgt_looked inst r d hadm t j a cf hph
  rw [htg]
  have hsep : ∀ a b, a ≠ b → 2 ≤ dist ((fun l => (cf l).1) a) ((fun l => (cf l).1) b) := by
    intro a b hab
    show 2 ≤ dist (cf a).1 (cf b).1
    rw [hcf a, hcf b]
    exact (hinv a b hab (r.posAt t a) (left_mem_segment ℝ _ _) (r.posAt t b)
      (left_mem_segment ℝ _ _)).1
  have hji' : (cf j).1 1 < (cf i).1 1 := by rw [hcf j, hcf i]; exact hlow j hji
  obtain ⟨e, hej, hup, hsee⟩ := SeesAbove.sees_above (fun l => (cf l).1) hsep j ⟨i, hji'⟩
  have hup' : (cf j).1 1 < (cf e).1 1 := hup
  have hmem : cf e ∈ gviewF cf j :=
    (Bridge.fb_mem_gviewF cf j (cf e)).2 ⟨e, Or.inr ⟨hej, hsee⟩, rfl⟩
  have hin : (flipX σ (cf e).1, (cf e).2) ∈ (gviewF cf j).image (fun x => (flipX σ x.1, x.2)) :=
    Finset.mem_image_of_mem (fun x => (flipX σ x.1, x.2)) hmem
  have hneq : flipX σ (cf e).1 ≠ flipX σ (cf j).1 := by
    intro heq
    have h3 : (flipX σ (cf e).1) 1 = (flipX σ (cf j).1) 1 := by rw [heq]
    rw [vq_flip1, vq_flip1] at h3
    linarith
  have hgt : (flipX σ (cf j).1) 1 < (flipX σ (cf e).1) 1 := by
    rw [vq_flip1, vq_flip1]; exact hup'
  have hne : (aboveS (flipX σ (cf j).1)
      ((gviewF cf j).image (fun x => (flipX σ x.1, x.2)))).Nonempty :=
    ⟨_, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hin, hneq⟩, hgt⟩⟩
  have hall : ∀ x ∈ gviewF cf j, x.2 = cOff := by
    intro x hx
    obtain ⟨m, -, rfl⟩ := (Bridge.fb_mem_gviewF cf j x).1 hx
    rw [hcf m]
  have hj2 : (cf j).2 = cOff := by rw [hcf j]
  rw [hj2, vq_gquiet hσ _ _ hne hall, hcf j]

/-- **No pending move below the top while every robot is `off`** (see the module docstring). -/
theorem vt_quiet_tgt (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (t : ℕ) (i : Fin k) (hinv : ∀ s ≤ t, Inv r s)
    (hoff : ∀ s ≤ t, ∀ l, colAt r s l = cOff)
    (hlow : ∀ j, j ≠ i → r.posAt t j 1 < r.posAt t i 1) :
    ∀ j, j ≠ i → (r.state t).phase j ≠ .idle → tgt r t j = r.posAt t j := by
  have key : ∀ s, s ≤ t →
      (∀ l y, (r.state s).phase l = .moving y → y = r.posAt s l) ∧
      (∀ l (a' : PlaneAdv k) (cf : Fin k → P × Col), (r.state s).phase l = .looked a' cf →
        ∀ m, cf m = (r.posAt s m, cOff)) := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨fun l y h => ?_, fun l a' cf h => ?_⟩ <;>
        simp [Assemble.PlaneEvents.ERun.state] at h
    | succ s ih =>
      intro hs
      obtain ⟨hmv, hlk⟩ := ih (by omega)
      have hpos : ∀ m, r.posAt (s + 1) m = r.posAt s m := by
        intro m
        rcases si_cases (r.state s) (r.adv s) (r.ev s) m (r.state (s + 1)) rfl with
          ⟨hc, -⟩ | ⟨-, -, hc, -⟩ | ⟨-, -, -, -, hc, -⟩ | ⟨y, -, -, hm, -, -, -⟩ |
            ⟨y, -, hm, -, -⟩
        · show ((r.state (s + 1)).conf m).1.1 = ((r.state s).conf m).1.1
          rw [hc]
        · show ((r.state (s + 1)).conf m).1.1 = ((r.state s).conf m).1.1
          rw [hc]
        · exact hc
        all_goals
          have hy := hmv m y hm
          have htg : tgt r s m = r.posAt s m := by simp only [tgt, hm]; exact hy
          have hmem := si_pos_mem r s m
          unfold res at hmem
          rw [htg, segment_same] at hmem
          exact Set.mem_singleton_iff.1 hmem
      refine ⟨fun l y h => ?_, fun l a' cf h m => ?_⟩
      · rcases si_cases (r.state s) (r.adv s) (r.ev s) l (r.state (s + 1)) rfl with
          ⟨-, hp⟩ | ⟨-, -, -, hp⟩ | ⟨hev, a, cf, hl, -, -⟩ | ⟨y', -, -, hm, -, -, hp⟩ |
            ⟨y', -, -, -, hp⟩
        · rw [hp] at h; rw [hpos]; exact hmv l y h
        · rw [hp] at h; cases h
        · obtain ⟨hcf1, σ, hσ, hcol, hph'⟩ := Bridge.compute_gRule inst r d hadm s l a cf hev hl
          rw [hph'] at h
          cases h
          have hcl : (cf l).2 = cOff := by rw [hlk l a cf hl l]
          have hc1 : (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 = cOff := by
            rw [← hcol]; exact hoff (s + 1) hs l
          rw [hcl] at hc1 ⊢
          rw [vq_gstay hσ _ _ hc1, hcf1, hpos]
        · rw [hp] at h; cases h; rw [hpos]; exact hmv l _ hm
        · rw [hp] at h; cases h
      · rcases si_cases (r.state s) (r.adv s) (r.ev s) l (r.state (s + 1)) rfl with
          ⟨-, hp⟩ | ⟨-, -, -, hp⟩ | ⟨-, a0, cf0, -, -, hp⟩ | ⟨y0, q0, -, -, -, -, hp⟩ |
            ⟨y0, -, -, -, hp⟩
        · rw [hp] at h; rw [hlk l a' cf h m, hpos]
        · rw [hp] at h
          cases h
          show ((r.state s).conf m).1 = (r.posAt (s + 1) m, cOff)
          rw [hpos]
          exact Prod.ext rfl (hoff s (by omega) m)
        · rw [hp] at h; cases h
        · rw [hp] at h; cases h
        · rw [hp] at h; cases h
  obtain ⟨hmv, hlk⟩ := key t le_rfl
  intro j hji hnid
  rcases hph : (r.state t).phase j with _ | ⟨a, cf0⟩ | y
  · exact absurd hph hnid
  · exact vq_looked inst r d hadm t i (hinv t le_rfl) hlow j hji a cf0 hph (hlk j a cf0 hph)
  · have hy := hmv j y hph
    simp only [tgt, hph]
    exact hy

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyOffVdestTgtQuiet
