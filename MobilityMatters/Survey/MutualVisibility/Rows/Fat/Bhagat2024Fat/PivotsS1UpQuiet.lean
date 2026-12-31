module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Bridge
public import MobilityMatters.Survey.MutualVisibility.Shared.DupAqLookCompute
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PivotsS1UpLeft
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PivotsS1UpRule
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PivotsS1UpVmove

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): case S1, an epoch without progress on the topmost line is impossible (up_quiet)

Piece of hub task #3501 (`PivotsS1Up.corners_up`, case S1 of `ready_s1`, #3405), [Bhagat2024Fat]
§3.2 case S1 and §3.3 (pp. 87-89).  Common hypotheses (where present): the S1 start of `ready_s1`
(`i ≠ j` on the topmost line `Y = start i 1`) and its two ends `a ≠ b` (least and largest `x` on the
topmost start line).  "No ready time up to `u`": no time `≤ u` has two robots `pivot` on one
horizontal line with every other robot `off`/`mid` and more than 8 below.
**Statement** of `up_quiet`: let `[s, u)` be an epoch with no ready time up to `u`, no end showing
`vertical move` at `s`, and no robot of the topmost start line changing its progress class
(`off` / `cand` / `vertical move` / the rest) during `[s, u]`; then every robot of the topmost
start line is past `vertical move` at `s` (inner robots `mid`, ends `horizontal move`,
`horizontal alignment move` or `pivot`).  Route ([Bhagat2024Fat] §3.2 S1): otherwise (a) if every
robot of the line is `off`, nothing is above the line and the first Look of a robot of the line
gives branch 1 of `selectRule`; (b) if some robot of the line still on it is marked and some is
`off`, take two adjacent ones (an `off` robot `l` next to a marked `n`): `l` sees `n`
(`PivotsS1UpSight.up_sight`: the departed ends are more than 8 above, the others on or below the
line), every robot above `l` is a departed end (colour in `moverS1`), so branch 1 or 2 marks `l`
(`PivotsS1UpRule.up_rule_off`; `¬ TwoPiv` before a ready time, `PivotsS1Inv.iv_notTwo`); (c) if no
robot still on the line is marked but an end departed, `PivotsS1UpLeft.up_left` gives a contradiction;
(d) if every robot of the line is marked, an end still `cand` sees only marked robots on its line and
`candRule` sends it to `vertical move` (`up_rule_cand`).  In each case a robot changes class before
`u`, a contradiction.  May import `PivotsS1Inv` and the sibling pieces.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.2-3.3, case S1 (piece of #3501) | `up_quiet` | PROVED (hub task #3612; from the phase certificate, #6199, #6239) |

Status (hub task #3612): proved here.  Before a ready time the invariant `PivotsS1Inv.G` holds
(`iv_all`); with no end in `vertical move` every robot is low and `off` at its start, on the
topmost line at its start with its colour of time `s` (`off`/`cand`/`mid`), or a departed end more
than 8 above (`hmove`/`amove`/`pivot`).  Each robot looks at `a' ≥ s` and computes on that
snapshot before `u` (`DupAqLookCompute.look_compute`, `Bridge.compute_gRule`).  Cases (a)-(d) as above, with an
adjacent `off`/marked pair chosen by least horizontal gap.  No `sorry` in the
import chain.  Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS1UpQuiet

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

/-! Helpers (hub task #3612). -/

/-- Helper: the *Look* of an idle robot is followed, before the end of its cycle, by a *Compute*
holding the snapshot of that *Look* (shared proof in `DupAqLookCompute.look_compute`). -/
theorem uq_look_compute {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
    {alg : MobilityMatters.Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (r : Assemble.PlaneEvents.ERun sys alg paths) {a b : ℕ} {l : Fin n}
    (hev : r.ev a = .look l) (hidle : (r.state a).phase l = .idle) (hab : a ≤ b) {y : sys.Pos}
    (hy : (r.state b).phase l = .moving y) :
    ∃ c, a < c ∧ c < b ∧ r.ev c = .compute l ∧
      (r.state c).phase l = .looked (r.adv a) (r.state a).seen :=
  DupAqLookCompute.look_compute r hev hidle hab hy

/-- Helper: `flipX 1` is the identity (shared proof in `DupAqLookCompute.flip1`). -/
theorem uq_flip1 (x : P) : flipX 1 x = x := DupAqLookCompute.flip1 x

/-- Helper: the view reflected by `flipX 1` is the view. -/
theorem uq_img1 (O : Finset (P × Col)) : O.image (fun x : P × Col => (flipX 1 x.1, x.2)) = O := by
  simp [uq_flip1]

/-- Helper: a point strictly between two others is nearer to each of them (shared proof in
`DupAqLookCompute.betw`). -/
theorem uq_betw {x y z : ℝ} (h1 : min x y < z) (h2 : z < max x y) :
    |z - y| < |x - y| ∧ |x - z| < |x - y| := DupAqLookCompute.betw h1 h2

/-- **No quiet epoch**: an epoch in which no robot of the topmost start line changes its progress
class, and no end shows `vertical move`, only happens once every robot of that line is past
`vertical move`. -/
theorem up_quiet (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i j : Fin k) (hij : i ≠ j) (hy : inst.start i 1 = inst.start j 1)
    (htop : ∀ l, inst.start l 1 ≤ inst.start i 1)
    (a b : Fin k) (hab : a ≠ b) (ha : inst.start a 1 = inst.start i 1)
    (hb : inst.start b 1 = inst.start i 1)
    (hend : ∀ l, inst.start l 1 = inst.start i 1 →
      inst.start a 0 ≤ inst.start l 0 ∧ inst.start l 0 ≤ inst.start b 0) :
    ∀ s u, r.EpochOn d.crashedᶜ s u → (∀ t' ≤ u, ¬ (∃ x y : Fin k, x ≠ y ∧ colAt r t' x = cPivot ∧ colAt r t' y = cPivot ∧
        r.posAt t' x 1 = r.posAt t' y 1 ∧
        ∀ l, l ≠ x → l ≠ y → (colAt r t' l = cOff ∨ colAt r t' l = cMid) ∧
          r.posAt t' l 1 + 8 < r.posAt t' x 1)) →
      (∀ c, (c = a ∨ c = b) → colAt r s c ≠ cVmove) →
      (∀ τ, s ≤ τ → τ ≤ u → ∀ l, inst.start l 1 = inst.start i 1 →
        (colAt r τ l = cOff ↔ colAt r s l = cOff) ∧ (colAt r τ l = cCand ↔ colAt r s l = cCand) ∧
          (colAt r τ l = cVmove ↔ colAt r s l = cVmove)) →
      ∀ l, inst.start l 1 = inst.start i 1 →
        colAt r s l ∉ ({cOff, cCand, cVmove} : Finset Col) := by
  classical
  intro s u hep NR hv hcl
  -- no robot crashes
  have hcr : d.crashed = ∅ := by
    obtain ⟨-, -, ⟨hfin, hcard⟩, -, -⟩ := hadm
    have hc : d.crashed.ncard ≤ 0 := hcard
    exact (Set.ncard_eq_zero hfin).1 (Nat.le_zero.1 hc)
  -- the invariant of `inv_s1` up to `u`
  have hG : ∀ t, t ≤ u → PivotsS1Inv.G inst r (inst.start i 1) a b t := fun t ht =>
    PivotsS1Inv.iv_all k inst hk hinj hfat r d hadm i j hij hy htop a b hab ha hb hend t
      (fun t' h' => NR t' (by omega))
  have hsu : s ≤ u := hep.1
  -- classification at a time of the epoch
  have hcls : ∀ t, s ≤ t → t ≤ u → ∀ m,
      (inst.start m 1 < inst.start i 1 ∧ r.posAt t m = inst.start m ∧ colAt r t m = cOff) ∨
      (inst.start m 1 = inst.start i 1 ∧ r.posAt t m = inst.start m ∧
        (colAt r t m = cOff ∨ colAt r t m = cCand ∨ colAt r t m = cMid)) ∨
      ((m = a ∨ m = b) ∧ (colAt r t m = cHmove ∨ colAt r t m = cAmove ∨ colAt r t m = cPivot) ∧
        inst.start i 1 + 8 < r.posAt t m 1) := by
    intro t hst htu m
    have hGt := hG t htu
    by_cases hm : m = a ∨ m = b
    · have hmY : inst.start m 1 = inst.start i 1 := by
        rcases hm with rfl | rfl
        exacts [ha, hb]
      rcases (hGt m).2 hm with ⟨hc, hp, -⟩ | ⟨hc, -⟩ | ⟨hc, hp, -⟩
      · right; left
        exact ⟨hmY, hp, by rcases hc with hc | hc <;> simp [hc]⟩
      · exfalso
        exact hv m hm ((hcl t hst htu m hmY).2.2.1 hc)
      · right; right; exact ⟨hm, hc, hp⟩
    · push Not at hm
      obtain ⟨hc, hp, hlow, -⟩ := (hGt m).1 hm.1 hm.2
      rcases lt_or_eq_of_le (htop m) with h | h
      · left; exact ⟨h, hp, hlow h⟩
      · right; left
        exact ⟨h, hp, by rcases hc with hc | hc <;> simp [hc]⟩
  -- the same classification, read against the colours at `s`
  have hview : ∀ t, s ≤ t → t ≤ u → ∀ e,
      (inst.start e 1 < inst.start i 1 ∧ r.posAt t e = inst.start e ∧ colAt r t e = cOff) ∨
      (inst.start e 1 = inst.start i 1 ∧ r.posAt t e = inst.start e ∧ colAt r t e = colAt r s e ∧
        (colAt r s e = cOff ∨ colAt r s e = cCand ∨ colAt r s e = cMid)) ∨
      (inst.start e 1 = inst.start i 1 ∧ (e = a ∨ e = b) ∧ colAt r s e ≠ cOff ∧
        colAt r s e ≠ cCand ∧ colAt r s e ≠ cMid ∧ inst.start i 1 + 8 < r.posAt t e 1 ∧
        (colAt r t e = cHmove ∨ colAt r t e = cAmove ∨ colAt r t e = cPivot)) := by
    intro t hst htu e
    rcases hcls t hst htu e with hlow | ⟨hY, hp, hc⟩ | ⟨hab', hc, hp⟩
    · exact Or.inl hlow
    · right; left
      have hq' := hcl t hst htu e hY
      rcases hc with hc | hc | hc
      · have h2 : colAt r s e = cOff := hq'.1.1 hc
        exact ⟨hY, hp, hc.trans h2.symm, Or.inl h2⟩
      · have h2 : colAt r s e = cCand := hq'.2.1.1 hc
        exact ⟨hY, hp, hc.trans h2.symm, Or.inr (Or.inl h2)⟩
      · have hne : ¬ (e = a ∨ e = b) := PivotsS1Inv.iv_mid_at (hG t htu) e hc
        have h1 : colAt r s e ≠ cOff := fun h => by
          have h' := hq'.1.2 h
          rw [hc] at h'
          exact absurd h' (by decide)
        push Not at hne
        obtain ⟨h3, -, -, -⟩ := (hG s hsu e).1 hne.1 hne.2
        have h4 : colAt r s e = cMid := by
          rcases h3 with h3 | h3
          · exact absurd h3 h1
          · exact h3
        exact ⟨hY, hp, hc.trans h4.symm, Or.inr (Or.inr h4)⟩
    · right; right
      have hY : inst.start e 1 = inst.start i 1 := by
        rcases hab' with rfl | rfl
        exacts [ha, hb]
      have hq' := hcl t hst htu e hY
      refine ⟨hY, hab', fun h => ?_, fun h => ?_,
        fun h => PivotsS1Inv.iv_mid_at (hG s hsu) e h hab', hp, hc⟩
      · have h' := hq'.1.2 h
        rcases hc with hc | hc | hc <;> rw [hc] at h' <;> exact absurd h' (by decide)
      · have h' := hq'.2.1.2 h
        rcases hc with hc | hc | hc <;> rw [hc] at h' <;> exact absurd h' (by decide)
  -- every robot computes, in the epoch, on a snapshot taken in the epoch
  have hstep : ∀ l, ∃ a' c, s ≤ a' ∧ a' < c ∧ c < u ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      colAt r (c + 1) l = (gRule σ (r.posAt a' l) (colAt r a' l)
        (gviewF (PivotsS1Inv.sn r a') l)).1 := by
    intro l
    have hl : l ∈ d.crashedᶜ := by simp [hcr]
    obtain ⟨a', b', hsa, hab', hbu, hLk, hC⟩ : ∃ a b, s ≤ a ∧ a ≤ b ∧ b < u ∧
        r.Looks a l ∧ r.Completes b l := by
      rcases hep.2 l hl with ⟨t, -, hH⟩ | h
      · exact absurd hH.1 (by rw [show axes_fat.terminate = false from rfl]; decide)
      · exact h
    obtain ⟨y, hy'⟩ := hC.2
    obtain ⟨c, hac, hcb, hev, hph⟩ := uq_look_compute r hLk.1 hLk.2 hab' hy'
    obtain ⟨-, σ, hσ, hcol, -⟩ := Bridge.compute_gRule inst r d hadm c l _ _ hev hph
    exact ⟨a', c, hsa, hac, by omega, σ, hσ, hcol⟩
  -- an `off` robot of the line that, at every Look of the epoch, sees nothing above its line
  -- or a marked line-mate, leaves `off`: impossible in the epoch
  have hoffrule : ∀ x, inst.start x 1 = inst.start i 1 → colAt r s x = cOff →
      (∀ t, s ≤ t → t ≤ u →
        (∀ w ∈ gviewF (PivotsS1Inv.sn r t) x, w.1 1 ≤ r.posAt t x 1) ∨
        ∃ w ∈ gviewF (PivotsS1Inv.sn r t) x, w.1 ≠ r.posAt t x ∧ w.1 1 = r.posAt t x 1 ∧
          (w.2 = cCand ∨ w.2 = cMid)) → False := by
    intro x hxY hxoff hline
    obtain ⟨a', c, hsa, hac, hcu, σ, hσ, hcol⟩ := hstep x
    have hxp : r.posAt a' x = inst.start x := by
      rcases hview a' hsa (by omega) x with ⟨h, -⟩ | ⟨-, hp, -⟩ | ⟨-, -, h, -⟩
      · linarith
      · exact hp
      · exact absurd hxoff h
    have hxc : colAt r a' x = cOff := (hcl a' hsa (by omega) x hxY).1.2 hxoff
    have hT0 := PivotsS1Inv.iv_notTwo htop (hG a' (by omega)) (fun h => NR a' (by omega) h) x 1
    rw [uq_img1] at hT0
    have habove : ∀ w ∈ gviewF (PivotsS1Inv.sn r a') x, r.posAt a' x 1 < w.1 1 →
        w.2 ∈ moverS1 := by
      intro w hw hlt
      obtain ⟨e, -, rfl⟩ := (Bridge.fb_mem_gviewF _ x w).1 hw
      change r.posAt a' x 1 < r.posAt a' e 1 at hlt
      show colAt r a' e ∈ moverS1
      rw [hxp, hxY] at hlt
      rcases hview a' hsa (by omega) e with ⟨h1, hp, -⟩ | ⟨h1, hp, -⟩ | ⟨-, -, -, -, -, -, hc⟩
      · rw [hp] at hlt; linarith
      · rw [hp] at hlt; linarith
      · rcases hc with hc | hc | hc <;> rw [hc] <;> decide
    have hlow : ∀ w ∈ gviewF (PivotsS1Inv.sn r a') x, w.1 1 ≤ r.posAt a' x 1 →
        w.2 = cOff ∨ w.2 = cCand ∨ w.2 = cMid := by
      intro w hw hle
      obtain ⟨e, -, rfl⟩ := (Bridge.fb_mem_gviewF _ x w).1 hw
      change r.posAt a' e 1 ≤ r.posAt a' x 1 at hle
      show colAt r a' e = cOff ∨ colAt r a' e = cCand ∨ colAt r a' e = cMid
      rw [hxp, hxY] at hle
      rcases hview a' hsa (by omega) e with ⟨-, -, hc⟩ | ⟨-, -, hc, hc'⟩ | ⟨-, -, -, -, -, hp, -⟩
      · exact Or.inl hc
      · rw [hc]; exact hc'
      · linarith
    have hne := PivotsS1UpRule.up_rule_off σ hσ (r.posAt a' x) (gviewF (PivotsS1Inv.sn r a') x)
      hT0 habove hlow (hline a' hsa (by omega))
    have hc1 : colAt r (c + 1) x = cOff :=
      (hcl (c + 1) (by omega) (by omega) x hxY).1.2 hxoff
    rw [hxc] at hcol
    exact hne (hcol.symm.trans hc1)
  intro l hlY hcon
  have hcon' : colAt r s l = cOff ∨ colAt r s l = cCand ∨ colAt r s l = cVmove := by
    simpa using hcon
  have hl0 : colAt r s l = cOff ∨ colAt r s l = cCand := by
    rcases hcon' with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      rcases hcls s le_rfl hsu l with ⟨h1, -⟩ | ⟨-, -, h2⟩ | ⟨-, h2, -⟩
      · linarith
      · rw [h] at h2; rcases h2 with h2 | h2 | h2 <;> exact absurd h2 (by decide)
      · rw [h] at h2; rcases h2 with h2 | h2 | h2 <;> exact absurd h2 (by decide)
  by_cases hA : ∃ m, inst.start m 1 = inst.start i 1 ∧ colAt r s m = cOff
  · obtain ⟨m0, hm0Y, hm0⟩ := hA
    by_cases hA1 : ∃ n, inst.start n 1 = inst.start i 1 ∧
        (colAt r s n = cCand ∨ colAt r s n = cMid)
    · -- (b) an `off` robot next to a marked one
      obtain ⟨n1, hn1Y, hn1⟩ := hA1
      set PS := (Finset.univ : Finset (Fin k × Fin k)).filter (fun q =>
        inst.start q.1 1 = inst.start i 1 ∧ colAt r s q.1 = cOff ∧
          inst.start q.2 1 = inst.start i 1 ∧ (colAt r s q.2 = cCand ∨ colAt r s q.2 = cMid))
        with hPS
      have hPSne : PS.Nonempty :=
        ⟨(m0, n1), Finset.mem_filter.2 ⟨Finset.mem_univ _, hm0Y, hm0, hn1Y, hn1⟩⟩
      obtain ⟨q, hqm, hqmin⟩ :=
        PS.exists_min_image (fun q => |inst.start q.1 0 - inst.start q.2 0|) hPSne
      obtain ⟨-, hl0Y, hl0c, hn0Y, hn0c⟩ := Finset.mem_filter.1 hqm
      obtain ⟨l0, n0⟩ := q
      dsimp only at hl0Y hl0c hn0Y hn0c hqmin
      have hln : l0 ≠ n0 := by
        rintro rfl
        rw [hl0c] at hn0c
        rcases hn0c with h | h <;> exact absurd h (by decide)
      refine hoffrule l0 hl0Y hl0c (fun t hst htu => Or.inr ?_)
      have hon : ∀ e, inst.start e 1 = inst.start i 1 →
          (colAt r s e = cOff ∨ colAt r s e = cCand ∨ colAt r s e = cMid) →
          r.posAt t e = inst.start e ∧ colAt r t e = colAt r s e := by
        intro e heY hec
        rcases hview t hst htu e with ⟨h, -⟩ | ⟨-, hp, hc, -⟩ | ⟨-, -, h1, h2, h3, -⟩
        · linarith
        · exact ⟨hp, hc⟩
        · rcases hec with h | h | h
          · exact absurd h h1
          · exact absurd h h2
          · exact absurd h h3
      obtain ⟨hpl, -⟩ := hon l0 hl0Y (Or.inl hl0c)
      obtain ⟨hpn, hcn⟩ := hon n0 hn0Y (Or.inr hn0c)
      have hsees : SeesFatBoundary (r.posAt t) l0 n0 := by
        refine PivotsS1UpSight.up_sight (r.posAt t)
          (PhaseCertUseS1.sep_all_cert k inst hk hinj hfat r d hadm t) l0 n0 hln (inst.start i 1)
          (by rw [hpl, hl0Y]) (by rw [hpn, hn0Y]) (fun m hml hmn hmY => ?_) (fun m _ _ => ?_)
        · rintro ⟨h1, h2⟩
          rw [hpl, hpn] at h1 h2
          rcases hview t hst htu m with ⟨h, hp, -⟩ | ⟨hY, hp, -, hc⟩ | ⟨-, -, -, -, -, hp, -⟩
          · rw [hp] at hmY; linarith
          · rw [hp] at h1 h2
            obtain ⟨b1, b2⟩ := uq_betw h1 h2
            rcases hc with hc | hc
            · have := hqmin (m, n0) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hY, hc, hn0Y, hn0c⟩)
              dsimp only at this
              linarith
            · have := hqmin (l0, m) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hl0Y, hl0c, hY, hc⟩)
              dsimp only at this
              linarith
          · linarith
        · rcases hview t hst htu m with ⟨-, hp, -⟩ | ⟨-, hp, -⟩ | ⟨-, -, -, -, -, hp, -⟩
          · left; rw [hp]; exact htop m
          · left; rw [hp]; exact htop m
          · right; linarith
      refine ⟨PivotsS1Inv.sn r t n0, (Bridge.fb_mem_gviewF _ l0 _).2
        ⟨n0, Or.inr ⟨hln.symm, hsees⟩, rfl⟩, ?_, ?_, ?_⟩
      · show r.posAt t n0 ≠ r.posAt t l0
        rw [hpl, hpn]
        exact fun h => hln (hinj h).symm
      · show r.posAt t n0 1 = r.posAt t l0 1
        rw [hpl, hpn, hl0Y, hn0Y]
      · show colAt r t n0 = cCand ∨ colAt r t n0 = cMid
        rw [hcn]; exact hn0c
    · push Not at hA1
      by_cases hdep : ∃ c, inst.start c 1 = inst.start i 1 ∧ colAt r s c ≠ cOff
      · -- (c) an end departed, no robot of the line is marked
        obtain ⟨c, hcY, hcoff⟩ := hdep
        have hcc : colAt r s c ≠ cCand := fun h => (hA1 c hcY).1 h
        have hcab : c = a ∨ c = b := by
          rcases hview s le_rfl hsu c with ⟨h, -⟩ | ⟨-, -, -, h⟩ | ⟨-, h, -⟩
          · linarith
          · rcases h with h | h | h
            · exact absurd h hcoff
            · exact absurd h hcc
            · exact absurd h (hA1 c hcY).2
          · exact h
        set SS := (Finset.univ : Finset (Fin k)).filter (fun n =>
          inst.start n 1 = inst.start i 1 ∧ n ≠ c) with hSS
        have hSSne : SS.Nonempty := by
          by_cases hic : i = c
          · exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy.symm, fun h => hij (hic.trans h.symm)⟩⟩
          · exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, hic⟩⟩
        obtain ⟨n, hnm, hnmin⟩ :=
          SS.exists_min_image (fun n => |inst.start n 0 - inst.start c 0|) hSSne
        obtain ⟨-, hnY, hnc⟩ := Finset.mem_filter.1 hnm
        have hnoff := PivotsS1UpLeft.up_left k inst hk hinj hfat r d hadm i j hij hy htop a b hab
          ha hb hend s (fun t' h' => NR t' (by omega)) c hcab
          (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hcoff, hcc⟩)
          n hnY hnc (fun m hmY hmc => hnmin m (Finset.mem_filter.2 ⟨Finset.mem_univ _, hmY, hmc⟩))
        have hnab : n = a ∨ n = b := by
          rcases hview s le_rfl hsu n with ⟨h, -⟩ | ⟨-, -, -, h⟩ | ⟨-, h, -⟩
          · linarith
          · rcases h with h | h | h
            · exact absurd h hnoff
            · exact absurd h (hA1 n hnY).1
            · exact absurd h (hA1 n hnY).2
          · exact h
        have hm0c : m0 ≠ c := fun h => hcoff (h ▸ hm0)
        have hm0n : m0 ≠ n := fun h => hnoff (h ▸ hm0)
        have hx : ∀ e, inst.start e 1 = inst.start i 1 → e ≠ a → e ≠ b →
            inst.start a 0 < inst.start e 0 ∧ inst.start e 0 < inst.start b 0 := by
          intro e heY hea heb
          obtain ⟨h1, h2⟩ := hend e heY
          refine ⟨lt_of_le_of_ne h1 (fun h => hea (hinj ?_)), lt_of_le_of_ne h2 (fun h => heb (hinj ?_))⟩
          · exact (PivotsS1Inv.iv_pt_eq h (ha.trans heY.symm)).symm
          · exact PivotsS1Inv.iv_pt_eq h (heY.trans hb.symm)
        have hmin := hnmin m0 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hm0Y, hm0c⟩)
        dsimp only at hmin
        rcases hcab with rfl | rfl <;> rcases hnab with rfl | rfl
        · exact hnc rfl
        · obtain ⟨h1, h2⟩ := hx m0 hm0Y hm0c hm0n
          rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at hmin
          linarith
        · obtain ⟨h1, h2⟩ := hx m0 hm0Y hm0n hm0c
          rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at hmin
          linarith
        · exact hnc rfl
      · -- (a) every robot of the line is `off`: nothing above the line
        push Not at hdep
        refine hoffrule m0 hm0Y hm0 (fun t hst htu => Or.inl ?_)
        have hp0 : r.posAt t m0 = inst.start m0 := by
          rcases hview t hst htu m0 with ⟨h, -⟩ | ⟨-, hp, -⟩ | ⟨-, -, h, -⟩
          · linarith
          · exact hp
          · exact absurd hm0 h
        intro w hw
        obtain ⟨e, -, rfl⟩ := (Bridge.fb_mem_gviewF _ m0 w).1 hw
        show r.posAt t e 1 ≤ r.posAt t m0 1
        rw [hp0, hm0Y]
        rcases hview t hst htu e with ⟨-, hp, -⟩ | ⟨-, hp, -⟩ | ⟨heY, -, h, -⟩
        · rw [hp]; exact htop e
        · rw [hp]; exact htop e
        · exact absurd (hdep e heY) h
  · -- (d) no robot of the line is `off`: a `cand` end turns `vertical move`
    push Not at hA
    have hlc : colAt r s l = cCand := by
      rcases hl0 with h | h
      · exact absurd h (hA l hlY)
      · exact h
    obtain ⟨a', c, hsa, hac, hcu, σ, hσ, hcol⟩ := hstep l
    obtain ⟨hlp, hlc'⟩ : r.posAt a' l = inst.start l ∧ colAt r a' l = cCand := by
      rcases hview a' hsa (by omega) l with ⟨h, -⟩ | ⟨-, hp, hc, -⟩ | ⟨-, -, -, h, -⟩
      · linarith
      · exact ⟨hp, hc.trans hlc⟩
      · exact absurd hlc h
    have hline : ∀ w ∈ gviewF (PivotsS1Inv.sn r a') l, w.1 ≠ r.posAt a' l →
        w.1 1 = r.posAt a' l 1 → w.2 = cCand ∨ w.2 = cMid := by
      intro w hw hne hh
      obtain ⟨e, -, rfl⟩ := (Bridge.fb_mem_gviewF _ l w).1 hw
      change r.posAt a' e 1 = r.posAt a' l 1 at hh
      show colAt r a' e = cCand ∨ colAt r a' e = cMid
      rw [hlp, hlY] at hh
      rcases hview a' hsa (by omega) e with ⟨h, hp, -⟩ | ⟨heY, -, hc, hc'⟩ |
          ⟨-, -, -, -, -, hp, -⟩
      · rw [hp] at hh; linarith
      · rw [hc]
        rcases hc' with hc' | hc' | hc'
        · exact absurd hc' (hA e heY)
        · exact Or.inl hc'
        · exact Or.inr hc'
      · linarith
    have hv1 := PivotsS1UpRule.up_rule_cand σ hσ (r.posAt a' l) (gviewF (PivotsS1Inv.sn r a') l)
      hline
    rw [hlc', hv1] at hcol
    have := (hcl (c + 1) (by omega) (by omega) l hlY).2.2.1 hcol
    rw [hlc] at this
    exact absurd this (by decide)

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS1UpQuiet
