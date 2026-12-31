module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PrefreeStep

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): the aligner invariant on the window (PrefreeWindow, #3721)

`AlInv` holds on the whole arranged window (`al_window_inv`), hence `AlignLow` and `BandOut`
(`al_window`), hence at `t + 1` `free` implies no dodger, `ExpNoFree` and `ExpNoDodge`
(`window_all`), under the hypotheses of `PhaseCertificate.ArrStepObl` only.
The second pivot *Look* is our addition to [Bhagat2024Fat] §3.4 (p. 90 claims the property, that no
robot moves when an expansion starts, without a mechanism).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.4 (auxiliary; no robot of the highest line on a half window with free space while a pivot is `free`) | `HB`, `NoHBFree`, `noHBFree_step`, `line_clear` | DEFINED, PROVED |
| [Bhagat2024Fat] §3.4 (auxiliary; what a selecting alignment *Look* shows) | `selF`, `selFR` | PROVED |
| [Bhagat2024Fat] §3.4–3.5 (auxiliary; the invariant on the window) | `alInv_step`, `al_window_inv`, `al_window` | PROVED |
| [Bhagat2024Fat] §3.4–3.5 (auxiliary; `AlignLow` at `t + 1`, a premise of `win_dodge`, #3998) | `alignLow_next` | PROVED |
| [Bhagat2024Fat] §3.4–3.5 (auxiliary; `ExpNoFree`, `ExpNoDodge` at `t + 1`) | `window_all` | PROVED |

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeWindow

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertArrStepExpND
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeGeo
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeSel
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeStep

section

variable {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {d : PlaneEventCrash r}
  {x y : Fin k} {t₀ t : ℕ}

/-- A dodger at `t` forces the pivots off the expanding family. From `hW : Win r x y t₀ t`, its `ExpNoDodge` component says that while either pivot shows an `expFam` colour no robot shows a `dodgeFam` colour or holds a dodge or alignment output, so `h : Dodger r t l` rules out `colAt r t x ∈ expFam` and `colAt r t y ∈ expFam`, i.e. `PF r x y t`. -/
theorem dodger_pf (hW : Win r x y t₀ t) {l : Fin k} (h : Dodger r t l) : PF r x y t := by
  have hX : ExpNoDodge r x y t := hW.2.2.2.2.2.2.2.2.2.2.2.1
  by_contra hn
  have hexp : colAt r t x ∈ expFam ∨ colAt r t y ∈ expFam := by
    by_contra h'; exact hn (not_or.1 h')
  obtain ⟨a1, a2⟩ := hX hexp l
  rcases h with g | ⟨a', cf, hph, hc, σ, hσ, hout⟩
  · exact a1 ((by decide : ∀ c : Col, c ∈ mvFam → c ∈ dodgeFam) _ g)
  · exact a2 a' cf hph hc σ hσ (by rw [hout]; decide)

/-- A robot that has stayed `off`/`mid` since `t₀` stays low. Given `hA : ArrInvW r x y t₀ t`, `hW : Win r x y t₀ t`, `hE` saying every `pivFam` colour at `t` belongs to `x` or `y`, `h : Never r t₀ t l` and `ht : t₀ ≤ t`, the height of `l` at `t` is more than `8` below `lpY r x t₀`. (The proof uses that `l` has not moved since `t₀`.) -/
theorem never_low (hA : ArrInvW r x y t₀ t) (hW : Win r x y t₀ t) {l : Fin k}
    (hE : ∀ l, colAt r t l ∈ pivFam → l = x ∨ l = y) (h : Never r t₀ t l) (ht : t₀ ≤ t) :
    r.posAt t l 1 + 8 < lpY r x t₀ := by
  have hS : OffStill r t₀ t := hW.2.2.2.2.2.2.2.2.1
  rw [hS l h]
  obtain ⟨-, hpx, hpy, -⟩ := hA.2.2.1
  have hom := never_om ht h
  obtain ⟨⟨-, -, -, -, h5⟩, -⟩ := hA.1
  refine (h5 l ?_ ?_).2
  · rintro rfl
    rcases hom with g | g <;> exact absurd hA.2.2.1.1 (by rw [g]; decide)
  · rintro rfl
    rcases hom with g | g <;> exact absurd hA.2.2.1.2.1 (by rw [g]; decide)

/-- Builds two `CD` facts from one starting point `p` and a point `z` three units above it. `hR : 7 ≤ R` bounds the radius, `h0` places `p` strictly to side `e` of centre `C`, `h1` gives either a strict height and radius bound at `p` or a height bound with the signed offset exactly `R / 2`, and `h2`, `h3` place `z` at least on the same side of `p` and within `5 / 4` in signed offset. With `c ≠ cMv3` and `c ≠ cMv4`, this yields `CD C R Y e c p` and `CD C R Y e cMv1 z`. -/
theorem cd_new {C R Y e : ℝ} (hR : 7 ≤ R) {p z : P} (h0 : 0 < e * (p 0 - C))
    (h1 : (p 1 + 8 < Y ∧ e * (p 0 - C) < R) ∨ (p 1 + 5 < Y ∧ 2 * (e * (p 0 - C)) = R))
    (hz : z 1 = p 1 + 3) (h2 : 0 ≤ e * (z 0 - p 0)) (h3 : e * (z 0 - p 0) < 5 / 4) {c : Col}
    (hc3 : c ≠ cMv3) (hc4 : c ≠ cMv4) : CD C R Y e c p ∧ CD C R Y e cMv1 z := by
  have ez : e * (z 0 - C) = e * (z 0 - p 0) + e * (p 0 - C) := by ring
  constructor
  · refine ⟨fun _ _ => ⟨h0, ?_, ?_⟩, fun h => (h.elim hc3 hc4).elim⟩
    · rcases h1 with h | h <;> linarith
    · rcases h1 with h | h <;> nlinarith
  · refine ⟨fun _ _ => ⟨by rw [ez]; linarith, ?_, ?_⟩, fun h => absurd h (by decide)⟩
    · rw [ez, hz]; rcases h1 with h | h <;> linarith
    · rw [ez, hz]; rcases h1 with h | h <;> nlinarith

/-- `CD` is convex along a segment for a fixed colour. If `hp : CD C R Y e c p` and `hq : CD C R Y e c q`, then every `z` in the segment from `p` to `q` satisfies `CD C R Y e c z`, since its signed offset and height are convex combinations of those of `p` and `q`. -/
theorem cd_seg {C R Y e : ℝ} {c : Col} {p q z : P} (hp : CD C R Y e c p) (hq : CD C R Y e c q)
    (hz : z ∈ segment ℝ p q) : CD C R Y e c z := by
  obtain ⟨τ, τ0, τ1, hτ⟩ := sg_seg hz
  have e0 : e * (z 0 - C) = (1 - τ) * (e * (p 0 - C)) + τ * (e * (q 0 - C)) := by rw [hτ 0]; ring
  have e1 : z 1 = (1 - τ) * p 1 + τ * q 1 := by rw [hτ 1]; ring
  have t1 : 0 ≤ 1 - τ := by linarith
  refine ⟨fun h3 h4 => ?_, fun h => ?_⟩
  · obtain ⟨a1, a2, a3⟩ := hp.1 h3 h4
    obtain ⟨b1, b2, b3⟩ := hq.1 h3 h4
    rw [e0, e1]
    refine ⟨?_, ?_, ?_⟩
    · rcases τ1.lt_or_eq with g | g
      · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) a1) (mul_nonneg τ0 b1.le)
      · rw [g]; linarith
    · have := mul_le_mul_of_nonneg_left a2 t1
      have := mul_le_mul_of_nonneg_left b2 τ0
      linarith
    · have := mul_le_mul_of_nonneg_left a3 t1
      have := mul_le_mul_of_nonneg_left b3 τ0
      linarith
  · have a := mul_le_mul_of_nonneg_left (hp.2 h) t1
    have b := mul_le_mul_of_nonneg_left (hq.2 h) τ0
    rw [e0]; linarith

/-- The off-pivot height of a landed robot, from its record. -/
theorem band_step (H : Cx inst r d x y t₀ t) (hB : Band r x y t₀ t)
    (hK : ∀ l, Om r t l → ¬ Never r t₀ t l → colAt r t x = cPivot ∧ colAt r t y = cPivot →
      2 * |r.posAt t l 0 - cxAt r x y t| = radAt r x y t) : Band r x y t₀ (t + 1) := by
  have hA := H.A t H.ht (by omega)
  have hW := H.W t H.ht (by omega)
  have hE := cx_E H t (by omega)
  have hR := r7 hA
  have h34 : ∀ c : Col, c ∈ mvFam → c = cMv1 ∨ c = cMv2 ∨ c = cMv3 ∨ c = cMv4 := by decide
  intro l hl
  rcases dodger_new H hl with h | ⟨⟨-, -, h1, h2, h3, h4, -⟩, hom, z0, hf⟩
  · -- a dodger of time `t`
    have hX := dodger_pf hW h
    obtain ⟨-, hcx, hrad⟩ := frame H hX
    obtain ⟨e, he, b1, b2, b3⟩ := hB l h
    refine ⟨e, he, ?_⟩
    rw [hcx, hrad]
    rcases rob_step inst r d H.adm t l with ⟨h1, h2, h3, h4⟩ | ⟨-, -, h1, h2, h3, h4, -, hn⟩ |
        ⟨-, c, z, hh, h2, h1, h4, h5, h3⟩ | ⟨-, z, hz, hs, h2, h4, h5, hn, h3⟩
    · rw [h1, h2]
      exact ⟨b1, fun hm z hz => b2 hm z ((h4 z).1 hz), fun c z hh => b3 c z ((h3 c z).1 hh)⟩
    · have hm : colAt r t l ∈ mvFam := by
        rcases dodger_iff.1 h with g | ⟨-, z, g⟩
        · exact g
        · exact absurd g (hn _ z)
      rw [h1, h2]
      exact ⟨b1, fun _ z hz => absurd hz (h4 z), fun c z hh hc =>
        mvF hA hW hE l he hm (cd_side b1) b1 c z ((h3 c z).1 hh) hc⟩
    · have hcm : c ∈ mvFam := by
        rcases dodger_iff.1 hl with g | ⟨-, z, g⟩
        · rw [← h2]; exact g
        · exact absurd g (h3 _ z)
      have b4 := b3 c z hh hcm
      have hsrc : Om r t l ∨ colAt r t l ∈ mvFam := by
        rcases dodger_iff.1 h with g | ⟨g, -⟩
        · exact Or.inr g
        · exact Or.inl g
      obtain ⟨σ, O, hc⟩ := held_src hh
      obtain ⟨o3, o4⟩ := out_mv34 (flipX σ (r.posAt t l)) (colAt r t l) O hsrc
      rw [← hc] at o3 o4
      rw [h1, h2]
      refine ⟨?_, fun _ y hy => by rw [(h4 y).1 hy]; exact b4, fun c z hh => absurd hh (h3 c z)⟩
      refine ⟨fun g3 g4 => ?_, fun g => ?_⟩
      · have k3 : colAt r t l ≠ cMv3 := by
          intro g; rw [g] at hc
          rcases al_mv3 (flipX σ (r.posAt t l)) O with ⟨-, g'⟩ | g' <;> rw [g'] at hc
          · exact g4 hc
          · exact g3 hc
        have k4 : colAt r t l ≠ cMv4 := by
          intro g; rw [g, al_mv4] at hc; dsimp only at hc; rw [hc] at hcm; exact absurd hcm (by decide)
        exact b1.1 k3 k4
      · have k : colAt r t l = cMv2 ∨ colAt r t l = cMv3 := by
          rcases g with g | g
          · exact o3 g
          · exact Or.inr (o4 g)
        rcases k with g' | g'
        · obtain ⟨-, -, -, ⟨-, -, -, -, m2, -⟩, -⟩ := hA.2
          obtain ⟨e', he', i1, -, i2⟩ := m2 l g'
          have := same_side he' he i1 (cd_side b1)
          rw [i2 h5, al_v0, this]
          have := sq_sigma he
          nlinarith
        · exact b1.2 (Or.inl g')
    · have hm : colAt r t l ∈ mvFam := by
        rcases dodger_iff.1 h with g | ⟨-, z, g⟩
        · exact g
        · exact absurd g (hn _ z)
      rw [h2]
      exact ⟨cd_seg b1 (b2 hm z hz) hs, fun _ y hy => by rw [h4 y hy]; exact b2 hm z hz,
        fun c z hh => absurd hh (h3 c z)⟩
  · -- a selecting dodge *Look*
    obtain ⟨hpv, -, e, he, g1, g2, -⟩ := mv1F hA H.inv hE l hom z0 hf
    have hX : PF r x y t := by constructor <;> [rw [hpv.1]; rw [hpv.2]] <;> decide
    obtain ⟨-, hcx, hrad⟩ := frame H hX
    have hh : (r.posAt t l 1 + 8 < lpY r x t₀ ∧ e * (r.posAt t l 0 - cxAt r x y t) < radAt r x y t) ∨
        (r.posAt t l 1 + 5 < lpY r x t₀ ∧ 2 * (e * (r.posAt t l 0 - cxAt r x y t)) = radAt r x y t) := by
      by_cases hN : Never r t₀ t l
      · exact Or.inl ⟨never_low hA hW hE hN H.ht, g2⟩
      · refine Or.inr ⟨wait5 hA (om_wait hom), ?_⟩
        rw [← al_abs he g1]; exact hK l hom hN hpv
    have h3c : colAt r t l ≠ cMv3 := by rcases hom with g | g <;> rw [g] <;> decide
    have h4c : colAt r t l ≠ cMv4 := by rcases hom with g | g <;> rw [g] <;> decide
    have hnm : colAt r t l ∉ mvFam := by rcases hom with g | g <;> rw [g] <;> decide
    refine ⟨e, he, ?_⟩
    rw [hcx, hrad, h1, h2]
    obtain ⟨-, -, e', he', g1', -, g3, g4, g5⟩ := mv1F hA H.inv hE l hom z0 hf
    obtain rfl := same_side he he' g1 g1'
    refine ⟨(cd_new hR g1 hh g3 g4 g5 h3c h4c).1, fun hm => absurd hm hnm, fun c z hhz hcm => ?_⟩
    have hc : c = cMv1 := by
      have hfr := (h3 c z).1 hhz
      obtain ⟨σ, -, hc, -⟩ := hfr
      have ho := al_off_out (flipX σ (r.posAt t l)) (colAt r t l) (flipO σ (viewAt r t l)) hom
      have hc' : c = (bRule (flipX σ (r.posAt t l)) (colAt r t l) (flipO σ (viewAt r t l))).1 := hc
      rw [← hc'] at ho
      revert ho hcm; clear * -; revert c; decide
    subst hc
    obtain ⟨-, -, e', he', g1', -, g3, g4, g5⟩ := mv1F hA H.inv hE l hom z ((h3 _ z).1 hhz)
    obtain rfl := same_side he he' g1 g1'
    exact (cd_new hR g1 hh g3 g4 g5 h3c h4c).2

/-- **The band clause of `sight_obl`** from the band invariant. -/
theorem bandOut_of (hA : ArrInvW r x y t₀ t) (hB : Band r x y t₀ t) : BandOut r x y t₀ t := by
  intro l hl hb
  have hR := r7 hA
  obtain ⟨e, he, h1, -, -⟩ := hB l (Or.inl hl)
  obtain ⟨-, -, -, ⟨-, -, -, m1, m2, m3, m4, -⟩, -⟩ := hA.2
  have hee := sq_sigma he
  have h34 : ∀ c : Col, c ∈ mvFam → c = cMv1 ∨ c = cMv2 ∨ c = cMv3 ∨ c = cMv4 := by decide
  have hds : ∀ {D : ℝ}, dist (r.posAt t l) !₂[cxAt r x y t, lpY r x t₀] ≤ D →
      (r.posAt t l 0 - cxAt r x y t) ^ 2 + (r.posAt t l 1 - lpY r x t₀) ^ 2 ≤ D ^ 2 := by
    intro D h
    have h2 := pc_dist_sq (r.posAt t l) !₂[cxAt r x y t, lpY r x t₀]
    rw [al_v0, al_v1] at h2
    rw [← h2]; exact pow_le_pow_left₀ dist_nonneg h 2
  rcases h34 _ hl with g | g | g | g
  · exfalso
    rcases (m1 l g).1.2 with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
  · obtain ⟨a1, a2, a3⟩ := h1.1 (by rw [g]; decide) (by rw [g]; decide)
    have hup : r.posAt t l 1 ≤ lpY r x t₀ + 1 := by
      by_contra hc
      have hc := not_le.1 hc
      nlinarith
    refine ⟨?_, e, he, by linarith⟩
    have e1 : (r.posAt t l 0 - cxAt r x y t) ^ 2 = (e * (r.posAt t l 0 - cxAt r x y t)) ^ 2 := by
      linear_combination -((r.posAt t l 0 - cxAt r x y t) ^ 2) * hee
    rw [e1]
    generalize e * (r.posAt t l 0 - cxAt r x y t) = X at *
    have b1 : X ≤ radAt r x y t / 2 + 17 / 8 := by nlinarith
    have b2 : X ^ 2 ≤ (radAt r x y t / 2 + 17 / 8) ^ 2 := pow_le_pow_left₀ a1.le b1 2
    have b3 : (r.posAt t l 1 - lpY r x t₀) ^ 2 ≤ 4 := by nlinarith
    nlinarith
  · exact ⟨hds (m3 l g).2.1.le, e, he, by linarith [h1.2 (Or.inl g)]⟩
  · exact ⟨hds (m4 l g).2.1, e, he, by linarith [h1.2 (Or.inr g)]⟩

end

section

variable {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {d : PlaneEventCrash r}
  {x y : Fin k} {t₀ t : ℕ}

/-- A `KA` robot that shows `cOff` or `cMid` (`Om`) and is not `Never` has landed: its signed offset from the centre is half of `radAt`. From `hom : Om r t l`, `hN : ¬ Never r t₀ t l` and `K : KA r x y t₀ t l Q e`, the only possible state of `K` is the landed one, so `2 * (e * (r.posAt t l 0 - cxAt r x y t)) = radAt r x y t`. -/
theorem ka_landed (hA : ArrInvW r x y t₀ t) {l : Fin k} (hom : Om r t l) (hN : ¬ Never r t₀ t l)
    {Q : P} {e : ℝ} (K : KA r x y t₀ t l Q e) :
    2 * (e * (r.posAt t l 0 - cxAt r x y t)) = radAt r x y t := by
  rcases K.st with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, -, h, -⟩
  · exact absurd h hN
  · exact absurd (Or.inl h) (om_not_al hom)
  · exact absurd (Or.inr h) (om_not_al hom)
  · exact h

/-- No `KB` robot shows `cOff` or `cMid` (`Om`) without being `Never`. Given `hom : Om r t l` and `hN : ¬ Never r t₀ t l`, the `st` state of a supposed `K : KB r x y t₀ t l Q` would force either `Never r t₀ t l` or an alignment colour, contradicting `hN` or `hom`. -/
theorem kb_landed {l : Fin k} (hom : Om r t l) (hN : ¬ Never r t₀ t l) {Q : P} :
    ¬ KB r x y t₀ t l Q := by
  intro K
  rcases K.st with ⟨-, h, -⟩ | ⟨h, -⟩
  · exact hN h
  · exact om_not_al hom (Or.inl h)

/-- `HBlock` of the whole configuration, in run coordinates: side `s` has free space, and a robot of
the highest waiting line lies strictly inside the half window of side `s`. -/
def HB {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x y : Fin k) (T t : ℕ)
    (s : ℝ) : Prop :=
  Low r x y T t s ∧ ∃ m, colAt r t m ∈ waitingCol ∧
    (∀ w, colAt r t w ∈ waitingCol → r.posAt t w 1 ≤ r.posAt t m 1) ∧
    0 < s * (r.posAt t m 0 - cxAt r x y t) ∧ s * (r.posAt t m 0 - cxAt r x y t) < radAt r x y t

/-! ### The premise -/

/-- **The premise that replaces `¬ HBlock` on both sides in the selection**: while a pivot is `free`,
or `prefree` and about to turn `free`, and every waiting robot has shown only `off`/`mid` since `t₀`, no
half window of a side with free space holds a robot of the highest waiting line. Once a robot is
selected the clause is empty, and `PrefreeSel.AlInv` (the record `Bas` of the selected robot) takes
over. -/
def NoHBFree (r : Stmts.Run bhagatProg k inst) (x y : Fin k) (t₀ t : ℕ) : Prop :=
  (∃ p, (p = x ∨ p = y) ∧ Trig r t p) → (∀ l, colAt r t l ∈ waitingCol → Never r t₀ t l) →
    ∀ s : ℝ, (s = 1 ∨ s = -1) → ¬ HB r x y t₀ t s

/-- The premise holds at the ready time, where both pivots show `pivot`. -/
theorem noHBFree_init (hA : ArrInvW r x y t₀ t₀) : NoHBFree r x y t₀ t₀ := by
  rintro ⟨p, hp, hT⟩
  exfalso
  obtain ⟨⟨-, h1, h2, -⟩, -⟩ := hA.1
  have : colAt r t₀ p = cPivot := by rcases hp with rfl | rfl <;> assumption
  have hc := trig_col hT
  rw [this] at hc; exact absurd hc (by decide)

/-- **The guard `FreeOk` of a pivot excludes `HB`**, when no robot dodges and no pivot is in an
expansion: the pivot sees the highest waiting line. No condition on the aligning colours. -/
theorem look_noHB (hA : ArrInvW r x y t₀ t) (hW : Win r x y t₀ t) (hinv : Inv r t)
    (hE : ∀ l, colAt r t l ∈ pivFam → l = x ∨ l = y) (hnd : ∀ l, ¬ Dodger r t l) (hX : PF r x y t)
    {p : Fin k} (hp : p = x ∨ p = y) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hT : TwoPiv (flipO σ (viewAt r t p)))
    (ho : FreeOk (flipX σ (r.posAt t p)) (flipO σ (viewAt r t p))) :
    ∀ s : ℝ, (s = 1 ∨ s = -1) → ¬ HB r x y t₀ t s := by
  rintro s hs ⟨hL, m, hm, hmy, h0, h1⟩
  obtain ⟨hcx, hrad, hpY⟩ := vw hA hE p hσ hT
  have hc := cls hA hW hX hnd
  obtain ⟨-, ⟨-, -, hyx, hyy, -⟩, -⟩ := id hA.2
  have hpy : r.posAt t p 1 = lpY r x t₀ := by rcases hp with rfl | rfl <;> assumption
  have hsee : SeesFatBoundary (r.posAt t) p m := by
    refine top_sees (r.posAt t) (sep_of_inv r t hinv) p m _ (cxAt r x y t) hpy
      (by linarith [wait5 hA hm]) fun l _ _ => ?_
    rcases hc l with ⟨-, h⟩ | ⟨-, h⟩ | h
    · exact Or.inl h.ge
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (hmy l h))
  have hb : HBlock (flipO σ (viewAt r t p)) (σ * s) := by
    refine hblock_of _ (r.posAt t m 1) (radAt r x y t) (σ * s) hrad (r7 hA) (al_pm hσ hs) _
      (mem_vw p m σ (Or.inr hsee)) (flip_apply1 _ _) (by rw [hpY]; linarith [wait5 hA hm]) ?_ ?_ ?_ ?_
    · intro w hw hwl
      obtain ⟨j, -, rfl⟩ := vw_sees p σ hw
      dsimp only at hwl ⊢
      rw [flip_apply1] at hwl ⊢
      rw [hpY] at hwl
      rcases hc j with ⟨-, h⟩ | ⟨-, h⟩ | h
      · linarith
      · linarith
      · exact hmy j h
    · dsimp only; rw [hcx, fl_side hσ]; exact h0
    · dsimp only; rw [hcx, fl_side hσ]; exact h1
    · intro w hw hwc hws
      obtain ⟨j, -, rfl⟩ := vw_sees p σ hw
      dsimp only at hwc hws ⊢
      rw [hcx, fl_side hσ] at hws
      rw [flip_apply1, hpY]; exact hL j hwc hws
  obtain ⟨-, -, g1, g2, -⟩ := ho
  rcases al_pm hσ hs with g | g <;> rw [g] at hb
  · exact g1 hb
  · exact g2 hb

/-- A waiting robot is waiting or dodging after one step. -/
theorem wait_step (H : Cx inst r d x y t₀ t) {l : Fin k} (hl : colAt r t l ∈ waitingCol) :
    colAt r (t + 1) l ∈ waitingCol ∨ Dodger r (t + 1) l := by
  have hnp : ∀ c : Col, c ∈ waitingCol → c ∉ pivFam := by decide
  have hA := H.A t H.ht (by omega)
  have hlx : l ≠ x := fun g => hnp _ hl (g ▸ hA.2.2.1.1)
  have hly : l ≠ y := fun g => hnp _ hl (g ▸ hA.2.2.1.2.1)
  have hr1 : colAt r (t + 1) l ∈ restFam :=
    (H.A (t + 1) (by have := H.ht; omega) le_rfl).2.2.2.1.1 l hlx hly
  rcases rob_step inst r d H.adm t l with ⟨-, h2, -⟩ | ⟨-, -, -, h2, -⟩ | ⟨-, c, z, hh, h2, -⟩ |
    ⟨-, _, -, -, h2, -⟩
  · exact Or.inl (h2 ▸ hl)
  · exact Or.inl (h2 ▸ hl)
  · obtain ⟨σ, -, O, hc, -⟩ := held_iff_looked hh
    by_cases hw : colAt r (t + 1) l ∈ waitingCol
    · exact Or.inl hw
    right; left
    rw [h2, hc] at hr1 hw ⊢
    have := waiting_exit _ _ _ hl hr1 hw
    show (bRule _ _ _).1 ∈ mvFam
    rw [this]; decide
  · exact Or.inl (h2 ▸ hl)

/-- **The premise is kept by one step**, from the facts `PrefreeSel.Cx` that `alInv_step` has. The
proof reads the pivot rules and never unfolds `AlignSel`; it uses no `SelF`. -/
theorem noHBFree_step (H : Cx inst r d x y t₀ t) (ih : NoHBFree r x y t₀ t) :
    NoHBFree r x y t₀ (t + 1) := by
  rintro ⟨p, hp, hT⟩ hN s hs hB
  have ht := H.ht
  obtain ⟨hD1, hX1, -⟩ := H.F1 p hp hT
  have hw1 : ∀ l, colAt r t l ∈ waitingCol → colAt r (t + 1) l ∈ waitingCol := fun l hl =>
    (wait_step H hl).resolve_right (hD1 l)
  have hN0 : ∀ l, colAt r t l ∈ waitingCol → Never r t₀ t l := fun l hl =>
    (never_fw H (hN l (hw1 l hl))).1
  have hps : ∀ l, colAt r t l ∈ waitingCol → r.posAt (t + 1) l = r.posAt t l := fun l hl =>
    (never_fw H (hN l (hw1 l hl))).2
  have back : PF r x y t → HB r x y t₀ t s := by
    intro hX
    obtain ⟨hL, m, hm, hmy, h0, h1⟩ := hB
    obtain ⟨-, hcx, hrad⟩ := frame H hX
    have hm0 : colAt r t m ∈ waitingCol := om_wait ((hN m hm) t ht (by omega))
    refine ⟨low_bw H hX hX1 hL, m, hm0, fun w hw => ?_, ?_, ?_⟩
    · rw [← hps w hw, ← hps m hm0]; exact hmy w (hw1 w hw)
    · rw [← hps m hm0, ← hcx]; exact h0
    · rw [← hps m hm0, ← hcx, ← hrad]; exact h1
  rcases trig_back inst r d H.adm t p hT with g | ⟨g1, -, g3, σ, hσ, hTw, -, hok⟩
  · exact ih ⟨p, hp, g⟩ hN0 s hs (back (H.F p hp g).2.1)
  · -- the second *Look* of a `prefree` pivot
    have hcp : colAt r (t + 1) p = colAt r t p := by
      rcases rob_step inst r d H.adm t p with g | g | ⟨g, -⟩ | ⟨g | ⟨q, g⟩, -⟩
      · exact g.2.1
      · exact g.2.2.2.1
      all_goals rw [g1] at g; cases g
    have hcol : ∀ l, colAt r (t + 1) l = colAt r t l := by
      intro l
      by_cases hl : l = p
      · rw [hl]; exact hcp
      · exact (sn_of_look H.adm g1 hl).2.1
    have hX : PF r x y t := by rw [PF, ← hcol x, ← hcol y]; exact hX1
    have hnd : ∀ l, ¬ Dodger r t l := by
      intro l hl
      by_cases hlp : l = p
      · rw [hlp, dodger_iff, g3] at hl
        rcases hl with h | ⟨h | h, -⟩ <;> revert h <;> (try rw [g3]) <;> decide
      · refine hD1 l (dodger_iff.2 ?_)
        obtain ⟨-, h2, h3, -⟩ := sn_of_look H.adm g1 hlp
        rcases dodger_iff.1 hl with h | ⟨h, z, h'⟩
        · exact Or.inl (h2 ▸ h)
        · exact Or.inr ⟨by unfold Om; rw [h2]; exact h, z, (h3 _ z).2 h'⟩
    exact look_noHB (H.A t ht (by omega)) (H.W t ht le_rfl) H.inv (cx_E H t (by omega)) hnd hX hp hσ
      hTw hok s hs (back hX)

/-! ### Field `s1` for every line mate -/

/-- A robot selected by the repaired rule never left `off`/`mid`: a landed robot is in the half window
of a side with free space, which (R2) excludes. -/
theorem selR_never (hA : ArrInvW r x y t₀ t) (hE : ∀ l, colAt r t l ∈ pivFam → l = x ∨ l = y)
    (hI : AlInv r x y t₀ t) {i : Fin k} (hom : Om r t i) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hT : TwoPiv (flipO σ (viewAt r t i)))
    (hS : AlignSel (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i))) : Never r t₀ t i := by
  by_contra hn
  have hR := r7 hA
  obtain ⟨⟨q, hq, -⟩, -⟩ := hI
  rcases (hq i (Or.inr (Or.inr ⟨hom, hn⟩))).2 with K | K
  · have h := ka_landed hA hom hn K
    exact selR_s0 hA hE i hσ hT hS K.he K.low ⟨by linarith, by linarith⟩
  · exact kb_landed hom hn K

/-- At a *Look* of a highest waiting robot `i` that never left `off`/`mid`, every selected robot `m` is
still at the point `Q` of its selection, on the line of `i`. -/
theorem act_still {i m : Fin k} (hom : Om r t i) (hN : Never r t₀ t i)
    (htop : ∀ u, colAt r t u ∈ waitingCol → r.posAt t u 1 ≤ r.posAt t i 1) (hm : Act r t₀ t m) {Q : P}
    {e : ℝ} (B : Bas r x y t₀ t m Q) (K : KA r x y t₀ t m Q e ∨ KB r x y t₀ t m Q) :
    r.posAt t m = Q ∧ r.posAt t i 1 = Q 1 := by
  by_cases hmi : i = m
  · subst hmi
    have : r.posAt t i = Q := by
      rcases K with K | K
      · rcases K.st with ⟨-, -, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩
        · exact h
        · exact absurd (Or.inl h) (om_not_al hom)
        · exact absurd (Or.inr h) (om_not_al hom)
        · exact absurd hN h
      · rcases K.st with ⟨-, -, h, -⟩ | ⟨h, -⟩
        · exact h
        · exact absurd (Or.inl h) (om_not_al hom)
    exact ⟨this, by rw [this]⟩
  · have h1 := B.top i hN hmi
    have h2 := htop m (act_wait hm)
    have h3 : r.posAt t m = Q := B.po.resolve_right (fun h => by linarith)
    exact ⟨h3, le_antisymm h1 (by rw [← h3]; exact h2)⟩

/-- **Field `s1` of `SelF`, both sides, seen or unseen mates, before and after the first aligner**: at a
*Look* of a highest waiting robot `i` that never left `off`/`mid`, with a `free` pivot, no waiting robot of
its line is in the half window of a side with free space. If some robot is selected, its record `Bas`
gives this (`s0` for the selected robots, `s1` for the others); if none is, `NoHBFree` does. -/
theorem line_clear (hI : AlInv r x y t₀ t) (hNB : NoHBFree r x y t₀ t) {i : Fin k} (hom : Om r t i)
    (hN : Never r t₀ t i) (hfs : ∃ e : ℝ, FS r x y t e)
    (htop : ∀ u, colAt r t u ∈ waitingCol → r.posAt t u 1 ≤ r.posAt t i 1) {o : Fin k}
    (ho : colAt r t o ∈ waitingCol) (hoy : r.posAt t o 1 = r.posAt t i 1) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (hL : Low r x y t₀ t s) :
    ¬ (0 < s * (r.posAt t o 0 - cxAt r x y t) ∧
      s * (r.posAt t o 0 - cxAt r x y t) < radAt r x y t) := by
  obtain ⟨⟨q, hq, -⟩, -⟩ := hI
  have act_of : ∀ l, colAt r t l ∈ waitingCol → ¬ Never r t₀ t l → Act r t₀ t l := fun l hl hn =>
    (wait_cases _ hl).elim (fun h => Or.inr (Or.inr ⟨h, hn⟩)) (fun h => Or.inr (Or.inl h))
  by_cases hoA : Act r t₀ t o
  · obtain ⟨B, K⟩ := hq o hoA
    rw [(act_still hom hN htop hoA B K).1]
    exact B.s0 s hs hL
  have hoN : Never r t₀ t o := by
    by_contra hn; exact hoA (act_of o ho hn)
  by_cases hac : ∃ m, Act r t₀ t m
  · obtain ⟨m, hm⟩ := hac
    obtain ⟨B, K⟩ := hq m hm
    exact B.s1 o hoN (fun h => hoA (h ▸ hm)) (hoy.trans (act_still hom hN htop hm B K).2) s hs hL
  · obtain ⟨e, p, hp, hpc, -⟩ := hfs
    intro hw
    refine hNB ⟨p, hp, Or.inl hpc⟩ (fun l hl => ?_) s hs
      ⟨hL, o, ho, fun w hw => by rw [hoy]; exact htop w hw, hw.1, hw.2⟩
    by_contra hn; exact hac ⟨l, act_of l hl hn⟩

/-! ### What a selecting alignment *Look* shows -/

/-- **What a selection by `AlignSel` shows**: every field of `SelF`, with `s1` for all mates and both sides.
`AlignSel` tests `HBlock` on the target side only; the other side is from `AlInv` and `NoHBFree`. -/
theorem selFR (hA : ArrInvW r x y t₀ t) (hW : Win r x y t₀ t) (hinv : Inv r t)
    (hE : ∀ l, colAt r t l ∈ pivFam → l = x ∨ l = y) (hF : FreeInv r x y t₀ t)
    (hI : AlInv r x y t₀ t) (hNB : NoHBFree r x y t₀ t) (i : Fin k) (hom : Om r t i) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hT : TwoPiv (flipO σ (viewAt r t i)))
    (hsec : flipX σ (r.posAt t i) 1 = secY (flipO σ (viewAt r t i)))
    (hAS : AlignSel (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i))) (c : Col) (z : P)
    (hc : c = alignCol (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)))
    (hz' : z = flipX σ (upDest (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i))
      (alignSide (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i))) 3)) :
    ∃ e, SelF r x y t₀ t i e c z := by
  have hal : AlC c := by
    rw [hc]; exact alignCol_cases _ _
  have hcol : c = cAlign1o ↔ sgn (upDest (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i))
      (alignSide (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i))) 3 0 - cx (flipO σ (viewAt r t i))) =
      - alignSide (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) := by
    have hne : cAlign1 ≠ cAlign1o := by decide
    rw [hc]; unfold alignCol
    split_ifs with g
    · exact ⟨fun _ => g, fun _ => rfl⟩
    · exact ⟨fun h => absurd h hne, fun h => absurd h g⟩
  have hNi := selR_never hA hE hI hom hσ hT hAS
  have hs0 := fun (s : ℝ) (hs : s = 1 ∨ s = -1) (hL : Low r x y t₀ t s) =>
    selR_s0 hA hE i hσ hT hAS hs hL
  obtain ⟨hcx, hrad, hpY⟩ := vw hA hE i hσ hT
  have hss := sq_sigma hσ
  set a := alignSide (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) with ha
  have ha1 : a = 1 ∨ a = -1 := al_align_pm _ _
  have he : σ * a = 1 ∨ σ * a = -1 := al_pm hσ ha1
  have hσe : σ * (σ * a) = a := by rw [← mul_assoc, hss, one_mul]
  obtain ⟨-, hfree, -, -, hgeo⟩ := hAS
  have hfs : FS r x y t (σ * a) := fs_of_pivCol hA hE i hσ hT (als_free _ _ hfree)
  obtain ⟨hnd, hpf, hL⟩ := fs_free hF he hfs
  have hR := r7 hA
  have hwi : colAt r t i ∈ waitingCol := om_wait hom
  have h5 := wait5 hA hwi
  have hlow : flipX σ (r.posAt t i) 1 < pY (flipO σ (viewAt r t i)) := by
    rw [flip_apply1, hpY]; linarith
  have htop : ∀ u, colAt r t u ∈ waitingCol → r.posAt t u 1 ≤ r.posAt t i 1 := fun u hu =>
    top_of hA hinv hE i hσ hT hsec u (by linarith [wait5 hA hu])
  have hno : ∀ l, r.posAt t l 1 ≤ r.posAt t i 1 ∨ r.posAt t i 1 + 2 < r.posAt t l 1 := by
    intro l
    rcases cls hA hW hpf hnd l with ⟨-, h⟩ | ⟨-, h⟩ | h
    · right; rw [h]; linarith
    · right; linarith
    · exact Or.inl (htop l h)
  have hsecm : ∀ f, (f = i ∨ SeesFatBoundary (r.posAt t) i f) → r.posAt t f 1 = r.posAt t i 1 →
      (flipX σ (r.posAt t f), colAt r t f) ∈ onSec (flipO σ (viewAt r t i)) := by
    intro f hf hfy
    have e1 : flipX σ (r.posAt t f) 1 = flipX σ (r.posAt t i) 1 := by
      rw [flip_apply1, flip_apply1, hfy]
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨mem_vw i f σ hf, ?_⟩, ?_⟩
    · show flipX σ (r.posAt t f) 1 < _
      rw [e1]; exact hlow
    · show flipX σ (r.posAt t f) 1 = _
      rw [e1]; exact hsec
  -- every line mate, seen or not
  have V1 : ∀ f, r.posAt t f 1 = r.posAt t i 1 →
      ∀ s : ℝ, (s = 1 ∨ s = -1) → Low r x y t₀ t s →
      ¬ (0 < s * (r.posAt t f 0 - cxAt r x y t) ∧
        s * (r.posAt t f 0 - cxAt r x y t) < radAt r x y t) := by
    intro f hfy s hs hLs
    refine line_clear hI hNB hom hNi ⟨_, hfs⟩ htop ?_ hfy hs hLs
    rcases cls hA hW hpf hnd f with ⟨-, h⟩ | ⟨-, h⟩ | h
    · linarith
    · linarith
    · exact h
  have e0 : flipX σ (r.posAt t i) 0 - cx (flipO σ (viewAt r t i)) =
      σ * (r.posAt t i 0 - cxAt r x y t) := by rw [hcx, flip_apply0]; ring
  have V2 : ∀ f, (f = i ∨ SeesFatBoundary (r.posAt t) i f) → r.posAt t f 1 = r.posAt t i 1 →
      r.posAt t i 0 - cxAt r x y t = 0 ∨ (r.posAt t f 0 - cxAt r x y t ≠ 0 ∧
      (∀ s : ℝ, (s = 1 ∨ s = -1) → 0 < s * (r.posAt t i 0 - cxAt r x y t) →
        0 < s * (r.posAt t f 0 - cxAt r x y t) →
        s * (r.posAt t i 0 - cxAt r x y t) ≤ s * (r.posAt t f 0 - cxAt r x y t)) ∧
      (0 < σ * a * (r.posAt t i 0 - cxAt r x y t) ∨
        ¬ 0 < σ * a * (r.posAt t f 0 - cxAt r x y t))) := by
    intro f hf hfy
    rcases hgeo with h | ⟨h1, h2, h3⟩
    · left
      have : σ * (r.posAt t i 0 - cxAt r x y t) = 0 := by rw [← e0, h, sub_self]
      rcases mul_eq_zero.1 this with h' | h'
      · rcases hσ with rfl | rfl <;> norm_num at h'
      · exact h'
    · by_cases hi0 : r.posAt t i 0 - cxAt r x y t = 0
      · exact Or.inl hi0
      right
      have hm := hsecm f hf hfy
      obtain ⟨s', hs', hpos⟩ := al_side (sub_ne_zero.1 hi0)
      have hsg : sgn (flipX σ (r.posAt t i) 0 - cx (flipO σ (viewAt r t i))) = σ * s' := by
        rw [e0, mul_sub]; exact al_sgn hσ hs' hpos
      refine ⟨fun h0 => ?_, fun s hs g1 g2 => ?_, ?_⟩
      · have : (flipX σ (r.posAt t f), colAt r t f) ∈ gRob (flipO σ (viewAt r t i)) := by
          refine Finset.mem_filter.2 ⟨hm, ?_⟩
          show flipX σ (r.posAt t f) 0 = _
          rw [hcx, flip_apply0, sub_eq_zero.1 h0]
        rw [h1] at this; exact absurd this (Finset.notMem_empty _)
      · have hse : s = s' := by
          rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> first | rfl | (exfalso; linarith)
        subst hse
        have h' := h2 _ hm
        rw [hsg, hcx] at h'
        dsimp only at h'
        rw [fl_side hσ, fl_side hσ] at h'
        exact h' g2
      · rcases h3 with h3 | h3
        · left
          rw [hsg] at h3
          have h3' : a = σ * s' := h3
          rw [h3', ← mul_assoc, hss, one_mul]
          exact hpos
        · right
          have h' := h3 _ hm
          rw [hcx] at h'
          dsimp only at h'
          have e2 := fl_side hσ (σ * a) (cxAt r x y t) (r.posAt t f)
          rw [hσe] at e2
          rw [← e2]; exact h'
  have ext : ∀ o, o ≠ i → r.posAt t o 1 = r.posAt t i 1 →
      (∀ s : ℝ, (s = 1 ∨ s = -1) → Low r x y t₀ t s → ¬ (0 < s * (r.posAt t o 0 - cxAt r x y t) ∧
        s * (r.posAt t o 0 - cxAt r x y t) < radAt r x y t)) ∧
      (r.posAt t i 0 - cxAt r x y t = 0 ∨ (r.posAt t o 0 - cxAt r x y t ≠ 0 ∧
      (∀ s : ℝ, (s = 1 ∨ s = -1) → 0 < s * (r.posAt t i 0 - cxAt r x y t) →
        0 < s * (r.posAt t o 0 - cxAt r x y t) →
        s * (r.posAt t i 0 - cxAt r x y t) ≤ s * (r.posAt t o 0 - cxAt r x y t)) ∧
      (0 < σ * a * (r.posAt t i 0 - cxAt r x y t) ∨
        ¬ 0 < σ * a * (r.posAt t o 0 - cxAt r x y t)))) := by
    intro o ho hoy
    have hx0 : r.posAt t o 0 ≠ r.posAt t i 0 := by
      intro h
      have := sep_of_inv r t hinv o i ho
      rw [al_ext h hoy, dist_self] at this; norm_num at this
    obtain ⟨δ, hδ, hδ0⟩ := al_side hx0
    obtain ⟨f, hfi, hsee, hfy, hf0, hf1⟩ := al_line (r.posAt t) (sep_of_inv r t hinv) i hδ hno o ho hoy hδ0
    exact oned (R := radAt r x y t) hδ he (b := r.posAt t f 0 - cxAt r x y t)
      (by rw [sub_sub_sub_cancel_right]; exact hf0)
      (by rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]; exact hf1) _
      (V1 f hfy) (V2 f (Or.inr hsee) hfy)
  refine ⟨σ * a, he, hfs, ?_, ?_, hnd, hpf, hL, htop, hs0,
    fun o h1 h2 => (ext o h1 h2).1, fun o h1 h2 => (ext o h1 h2).2⟩
  · -- the landing point
    obtain ⟨u1, -⟩ := al_up (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) a ha1
    have hz0 : z 0 = σ * upDest (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) a 3 0 := by
      rw [hz', flip_apply0]
    have ez : ∀ w : ℝ, σ * a * (z 0 - σ * w) =
        a * (upDest (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) a 3 0 - w) := by
      intro w; rw [hz0]; linear_combination (a * (upDest (flipX σ (r.posAt t i))
        (flipO σ (viewAt r t i)) a 3 0 - w)) * hss
    have eC : σ * a * (z 0 - cxAt r x y t) =
        a * (upDest (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) a 3 0 -
          cx (flipO σ (viewAt r t i))) := by
      rw [← ez, hcx, ← mul_assoc, hss, one_mul]
    refine ⟨?_, ?_, ?_⟩
    · rw [hz', flip_apply1, al_up1, flip_apply1]
    · have := ez (flipX σ (r.posAt t i) 0)
      rw [flip_apply0, ← mul_assoc, hss, one_mul] at this
      rw [this, ← flip_apply0]; exact u1
    · generalize hD : upDest (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) a 3 0 -
        cx (flipO σ (viewAt r t i)) = D at *
      rcases hal with h | h
      · refine Or.inl ⟨h, ?_⟩
        have hn : ¬ sgn D = -a := fun g => by
          have := hcol.2 g; rw [h] at this; exact absurd this (by decide)
        have hge : 0 ≤ a * D := by
          by_contra hlt
          have hlt := not_le.1 hlt
          apply hn
          rcases ha1 with g | g <;> rw [g] at hlt ⊢ <;> unfold sgn
          · rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
          · rw [ite_eq_left (by linarith)]; norm_num
        rcases hge.lt_or_eq with g | g
        · right; rw [eC]; exact g
        · left
          have h0 : σ * a * (z 0 - cxAt r x y t) = 0 := by rw [eC]; exact g.symm
          rcases mul_eq_zero.1 h0 with g' | g'
          · rcases he with g2 | g2 <;> rw [g2] at g' <;> norm_num at g'
          · exact sub_eq_zero.1 g'
      · refine Or.inr ⟨h, ?_⟩
        have hs := hcol.1 h
        rw [neg_mul, eC]
        unfold sgn at hs
        rcases ha1 with g | g <;> rw [g] at hs ⊢ <;> split_ifs at hs with g1 g2 <;>
          linarith
  · -- the side
    by_cases hi0 : r.posAt t i 0 - cxAt r x y t = 0
    · exact Or.inl (sub_eq_zero.1 hi0)
    right
    obtain ⟨s', hs', hpos⟩ := al_side (sub_ne_zero.1 hi0)
    have hsg : sgn (flipX σ (r.posAt t i) 0 - cx (flipO σ (viewAt r t i))) = σ * s' := by
      rw [e0, mul_sub]; exact al_sgn hσ hs' hpos
    have hσs : σ * (σ * s') = s' := by rw [← mul_assoc, hss, one_mul]
    rcases al_eq_or ha1 (al_pm hσ hs') with g | g
    · left; rw [g, hσs]; exact hpos
    · right
      have g2 : -(σ * a) = s' := by rw [g]; linear_combination hσs
      rw [g2]
      refine ⟨hpos, fun hfs' => ?_⟩
      have hpc := pivCol_of_fs hA hE i hσ hT hfs'
      have : a = σ * s' := by
        rw [ha]; unfold alignSide
        rw [hsg, ite_eq_left ⟨by rcases al_pm hσ hs' with h | h <;> rw [h] <;> norm_num, hpc⟩]
      rw [this] at g
      rcases al_pm hσ hs' with h | h <;> rw [h] at g <;> norm_num at g

/-- **What a selecting alignment *Look* shows**, for the output of the rule. -/
theorem selF (hA : ArrInvW r x y t₀ t) (hW : Win r x y t₀ t) (hinv : Inv r t)
    (hE : ∀ l, colAt r t l ∈ pivFam → l = x ∨ l = y) (hF : FreeInv r x y t₀ t)
    (hI : AlInv r x y t₀ t) (hNB : NoHBFree r x y t₀ t) (i : Fin k)
    (hom : Om r t i) (c : Col) (z : P) (hf : Fresh r t i c z) (hal : AlC c) :
    ∃ e, SelF r x y t₀ t i e c z := by
  obtain ⟨σ, hσ, hc, hz⟩ := hf
  have hc' : c = (bRule (flipX σ (r.posAt t i)) (colAt r t i) (flipO σ (viewAt r t i))).1 := hc
  have hz' : z = flipX σ (bRule (flipX σ (r.posAt t i)) (colAt r t i) (flipO σ (viewAt r t i))).2 := hz
  obtain ⟨hT, -, hsec, hsel⟩ := al_off _ _ _ hom (by rw [← hc']; rcases hal with rfl | rfl <;> decide)
  have hcol := al_colour _ _ (flipO σ (viewAt r t i)) hom (by rw [← hc']; exact hal)
  rw [← hc'] at hcol
  have hC : c = alignCol (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) := by
    unfold alignCol
    split_ifs with g
    · exact hcol.2 g
    · exact hal.resolve_right (fun h => g (hcol.1 h))
  rcases hsel with ⟨-, g⟩ | ⟨hS, -, g | g⟩
  · rw [g] at hc'; dsimp only at hc'; rw [hc'] at hal; exact absurd hal (by unfold AlC; decide)
  · exact selFR hA hW hinv hE hF hI hNB i hom hσ hT hsec hS c z hC (by rw [hz', g])
  · exact selFR hA hW hinv hE hF hI hNB i hom hσ hT hsec hS c z hC (by rw [hz', g])

/-- **`AlignLow` from the aligner invariant.** -/
theorem alignLow_of (hA : ArrInvW r x y t₀ t) (hF : FreeInv r x y t₀ t) (hI : AlInv r x y t₀ t) :
    AlignLow r x y t₀ t := by
  obtain ⟨⟨q, hq, -⟩, -⟩ := hI
  have hR := r7 hA
  constructor
  · intro h
    have hact : ∃ l, Act r t₀ t l := by
      rcases h with ⟨l, h | h | h⟩ | ⟨l, a, cf, hph, hc, σ, hσ, h⟩
      · exact ⟨l, Or.inr (Or.inl (Or.inl (Or.inl h)))⟩
      · exact ⟨l, Or.inr (Or.inl (Or.inr h))⟩
      · exact ⟨l, Or.inr (Or.inl (Or.inl (Or.inr h)))⟩
      · refine ⟨l, Or.inl ⟨hc, _, _, ⟨a, cf, σ, hph, hσ, rfl, rfl⟩, ?_⟩⟩
        rcases Finset.mem_insert.1 h with h | h
        · exact Or.inl h
        · exact Or.inr (Finset.mem_singleton.1 h)
    obtain ⟨l, hl⟩ := hact
    rcases (hq l hl).2 with K | K
    · exact ⟨_, K.he, K.low⟩
    · obtain ⟨e, he, h⟩ := K.fr; exact ⟨e, he, (fs_free hF he h).2.2⟩
  · intro u hu hN v hv hs
    rcases (hq u (Or.inr (Or.inr ⟨hu, hN⟩))).2 with K | K
    · have h1 := ka_landed hA hu hN K
      refine K.low v hv ?_
      have h2 : 0 < (q u).1 * (r.posAt t u 0 - cxAt r x y t) := by linarith
      have hee := sq_sigma K.he
      have h3 := mul_pos hs h2
      by_contra hn
      have h4 := mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) (sq_nonneg (r.posAt t u 0 - cxAt r x y t))
      nlinarith
    · exact absurd K (kb_landed hu hN)

/-- The aligner invariant at the cut. From `hA : ArrInvW r x y t₀ t₀` and `hW : Win r x y t₀ t₀`, no robot is `Act` at `t₀`, no robot is a dodger and no pivot shows `cFree`, so `AlInv r x y t₀ t₀` holds; the target assignment is an arbitrary constant, since its clauses only concern `Act` robots. -/
theorem alInv_init (hA : ArrInvW r x y t₀ t₀) (hW : Win r x y t₀ t₀) : AlInv r x y t₀ t₀ := by
  have hna : ∀ l, ¬ Act r t₀ t₀ l := by
    intro l h
    have hcol := readyW_cols hA.1 l
    rcases h with ⟨hom, c, z, ⟨a, cf, σ, hph, hσ, h1, -⟩, hc⟩ | h | ⟨hom, h⟩
    · obtain ⟨-, -, -, -, -, hAH, -⟩ := hW
      obtain ⟨s, h2, h3, -⟩ := hAH.2 l a cf hph hom ⟨σ, hσ, by
        rw [← h1]; rcases hc with rfl | rfl <;> decide⟩
      omega
    · revert h; rcases hcol with g | g | g <;> rw [g] <;> unfold AlC <;> decide
    · apply h; intro s h1 h2
      obtain rfl : s = t₀ := by omega
      exact hom
  obtain ⟨⟨-, hpx, hpy, -⟩, -⟩ := hA.1
  refine ⟨⟨fun _ => (1, 0), fun l hl => absurd hl (hna l), fun l _ _ hl => absurd hl (hna l)⟩,
    fun ⟨l, hl⟩ => absurd hl (hna l), ?_, fun l hl => absurd hl (no_dodger_cut hA hW l)⟩
  intro p hp hc
  have : colAt r t₀ p = cPivot := by rcases hp with rfl | rfl <;> assumption
  rw [this] at hc; exact absurd hc (by decide)

/-- Data of a blocking robot at `t`. -/
def Blk (r : Stmts.Run bhagatProg k inst) (x y : Fin k) (t₀ t : ℕ) : Prop :=
  (∀ w, colAt r t w ∉ waitingCol) ∨ ∃ (u : Fin k) (e : ℝ), Om r t u ∧ (e = 1 ∨ e = -1) ∧
      Low r x y t₀ t e ∧ 0 < e * (r.posAt t u 0 - cxAt r x y t) ∧
      e * (r.posAt t u 0 - cxAt r x y t) < radAt r x y t ∧
      ∀ w, Never r t₀ t w → r.posAt t w 1 ≤ r.posAt t u 1

/-- A blocker persists across one step. Given the step context `H : Cx inst r d x y t₀ t`, `hI : AlInv r x y t₀ t`, a pivot `p = x ∨ p = y` with `hc : colAt r t p = cFree`, and `h : Blk r x y t₀ t`, the blocking configuration at `t` still blocks at `t + 1`: either no robot is in `waitingCol` at `t + 1`, or the same robot `u` with the same side `e` still shows `cOff` or `cMid` (`Om`), side `e` still has room (`Low`), the signed offset of `u` is strictly between `0` and `radAt`, and `u` is at least as high as every `Never` robot. -/
theorem blk_step (H : Cx inst r d x y t₀ t) (hI : AlInv r x y t₀ t) {p : Fin k} (hp : p = x ∨ p = y)
    (hc : colAt r t p = cFree) (h : Blk r x y t₀ t) : Blk r x y t₀ (t + 1) := by
  obtain ⟨hnd, hX, -⟩ := H.F p hp (Or.inl hc)
  obtain ⟨-, hcx, hrad⟩ := frame H hX
  have hA := H.A t H.ht (by omega)
  rcases h with h | ⟨u, e, hu, he, hL, h1, h2, h3⟩
  · left
    intro w hw
    rcases rob_step inst r d H.adm t w with ⟨-, h2, -⟩ | ⟨-, -, -, h2, -⟩ | ⟨-, c, z, hh, h2, -⟩ |
        ⟨-, z, -, -, h2, -⟩
    · exact h w (h2 ▸ hw)
    · exact h w (h2 ▸ hw)
    · obtain ⟨σ, O, hc⟩ := held_src hh
      rw [h2, hc] at hw; exact h w (src_wait _ _ _ hw)
    · exact h w (h2 ▸ hw)
  · right
    have hup := om_still H hu
    refine ⟨u, e, ?_, he, low_fw H hX hL fun v hv => absurd (Or.inl (by rw [hv]; decide)) (hnd v),
      by rw [hup, hcx]; exact h1, by rw [hup, hcx, hrad]; exact h2, fun w hw => ?_⟩
    · rcases rob_step inst r d H.adm t u with ⟨-, g, -⟩ | ⟨-, -, -, g, -⟩ | ⟨-, c, z, hh, g, -⟩ |
          ⟨-, z, -, -, g, -⟩
      · unfold Om; rw [g]; exact hu
      · unfold Om; rw [g]; exact hu
      · obtain ⟨σ, O, hcc⟩ := held_src hh
        have ho := al_off_out (flipX σ (r.posAt t u)) (colAt r t u) O hu
        rw [← hcc] at ho
        have hcs : ∀ c : Col, c ∈ ({cOff, cMid, cAlign1, cMv1, cAlign1o} : Finset Col) ∪ candFam ∪ pivFam →
            (c = cOff ∨ c = cMid) ∨ AlC c ∨ c = cMv1 ∨ c ∈ candFam ∪ pivFam := by unfold AlC; decide
        rcases hcs c ho with h' | h' | h' | h'
        · unfold Om; rw [g]; exact h'
        · exfalso
          have hact : Act r t₀ t u := Or.inl ⟨hu, c, z, hh, h'⟩
          obtain ⟨⟨q, hq, -⟩, -⟩ := hI
          obtain ⟨B, K⟩ := hq u hact
          have hQ : r.posAt t u = (q u).2 := by
            rcases K with K | K
            · rcases K.st with ⟨-, -, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, -, -, h⟩
              · exact h
              · exact absurd (Or.inl h) (om_not_al hu)
              · exact absurd (Or.inr h) (om_not_al hu)
              · exact absurd h' (h c z hh)
            · rcases K.st with ⟨-, -, h, -⟩ | ⟨h, -⟩
              · exact h
              · exact absurd (Or.inl h) (om_not_al hu)
          rw [hQ] at h1 h2
          exact B.s0 e he hL ⟨h1, h2⟩
        · exact absurd (dodger_iff.2 (Or.inr ⟨hu, z, h' ▸ hh⟩)) (hnd u)
        · exfalso
          by_cases hux : u = x ∨ u = y
          · have : colAt r t u ∈ pivFam := by
              rcases hux with rfl | rfl
              exacts [hA.2.2.1.1, hA.2.2.1.2.1]
            rcases hu with g' | g' <;> rw [g'] at this <;> exact absurd this (by decide)
          · refine H.ent (t + 1) le_rfl u ?_ (by rw [g]; exact h')
            simpa using hux
      · unfold Om; rw [g]; exact hu
    · obtain ⟨g1, g2⟩ := never_fw H hw
      rw [g2, hup]; exact h3 w g1

/-- The stale-output part of the aligner invariant advances one step. Given `H : Cx inst r d x y t₀ t` and `hI : AlInv r x y t₀ t`, every `free` pivot `p = x ∨ p = y` at `t + 1` holding a non-`free` output is blocked as in `Stale r x y t₀ (t + 1)`: no robot shows a waiting colour, or for some side `e` with room (`Low`) an `Om` robot has signed offset strictly between `0` and `radAt` and is at least as high as every `Never` robot. -/
theorem stale_step (H : Cx inst r d x y t₀ t) (hI : AlInv r x y t₀ t) : Stale r x y t₀ (t + 1) := by
  intro p hp hc c z hh hne
  have key : ∀ (h : colAt r t p = cFree), Blk r x y t₀ t → Blk r x y t₀ (t + 1) := fun h =>
    blk_step H hI hp h
  rcases rob_step inst r d H.adm t p with ⟨-, h2, h3, -⟩ | ⟨-, -, -, h2, h3, -⟩ | ⟨-, _, _, -, -, -, -, -, h3⟩ |
      ⟨-, _, -, -, -, -, -, -, h3⟩
  · exact key (h2 ▸ hc) (hI.2.2.1 p hp (h2 ▸ hc) c z ((h3 c z).1 hh) hne)
  · refine key (h2 ▸ hc) ?_
    rcases pivF (H.A t H.ht (by omega)) (H.W t H.ht (by omega)) H.inv (cx_E H t (by omega)) H.F p hp
      (h2 ▸ hc) c z ((h3 c z).1 hh) hne with h | ⟨u, e, a1, a2, a3, a4, a5, a6⟩
    · exact Or.inl h
    · exact Or.inr ⟨u, e, a1, a2, a3, a4, a5, fun w hw => (a6 w (om_wait (never_om H.ht hw))).1⟩
  · exact absurd hh (h3 c z)
  · exact absurd hh (h3 c z)

/-- **A new selector.** -/
theorem new_sel (H : Cx inst r d x y t₀ t) (hI : AlInv r x y t₀ t) (hNB : NoHBFree r x y t₀ t)
    {i : Fin k} (hL : SL r t i)
    (hom : Om r t i) (hN : Never r t₀ t i) {c : Col} {z : P} {e : ℝ} (S : SelF r x y t₀ t i e c z) :
    PF r x y (t + 1) ∧ Bas r x y t₀ (t + 1) i (r.posAt t i) ∧
      ((∃ e', KA r x y t₀ (t + 1) i (r.posAt t i) e' ∧
          ∃ c z, SelF r x y t₀ t i e' c z) ∨
        ((r.posAt t i 0 = cxAt r x y t ∨ ∃ e' c z, SelF r x y t₀ t i e' c z ∧ z 0 = cxAt r x y t) ∧
          ((∀ d, d ≠ i → ¬ Act r t₀ (t + 1) d) → KB r x y t₀ (t + 1) i (r.posAt t i)))) := by
  have hA := H.A t H.ht (by omega)
  have hW := H.W t H.ht (by omega)
  have hE := cx_E H t (by omega)
  obtain ⟨hev, -, h1, h2, h3, h4, -, -⟩ := id hL
  have hX := S.pf
  obtain ⟨hps, hcx, hrad⟩ := frame H hX
  have hoth : ∀ l, l ≠ i → SN r t l := fun l hl => sn_of_look H.adm hev hl
  have hcol : ∀ l, colAt r (t + 1) l = colAt r t l := by
    intro l; by_cases h : l = i
    · rw [h]; exact h2
    · exact (hoth l h).2.1
  have hpos : ∀ l, r.posAt (t + 1) l = r.posAt t l := by
    intro l; by_cases h : l = i
    · rw [h]; exact h1
    · exact (hoth l h).1
  have hX' : PF r x y (t + 1) := by unfold PF; rw [hcol, hcol]; exact hX
  have hlow : ∀ s, Low r x y t₀ (t + 1) s ↔ Low r x y t₀ t s := by
    intro s; unfold Low; rw [hcx, hrad]
    simp only [hcol, hpos]
  have hfs : ∀ s, FS r x y t s → FS r x y (t + 1) s := by
    intro s h; unfold FS; rw [hcx]; simp only [hcol, hpos]; exact h
  have hom' : Om r (t + 1) i := by unfold Om; rw [h2]; exact hom
  have hN' := never_succ hN hom'
  have hnev : ∀ u, Never r t₀ (t + 1) u → colAt r t u ∈ waitingCol := fun u hu =>
    om_wait (never_om H.ht (never_of hu))
  have hB : Bas r x y t₀ (t + 1) i (r.posAt t i) := by
    refine ⟨fun u hu _ => ?_, Or.inl h1, fun s hs hl => ?_, fun u hu hui huy s hs hl => ?_,
      fun u hu hui huy => ?_⟩
    · rw [hpos]; exact S.top u (hnev u hu)
    · rw [hcx, hrad]; exact S.s0 s hs ((hlow s).1 hl)
    · rw [hpos] at huy ⊢; rw [hcx, hrad]; exact S.s1 u hui huy s hs ((hlow s).1 hl)
    · rw [hpos] at huy ⊢; rw [hcx]
      rcases S.s2 u hui huy with h | ⟨h, h', -⟩
      · exact Or.inl (sub_eq_zero.1 h)
      · exact Or.inr ⟨fun g => h (by rw [g, sub_self]), h'⟩
  have hS3 : ∀ {e' c z}, SelF r x y t₀ t i e' c z → S3 r x y t₀ (t + 1) i (r.posAt t i) e' := by
    intro e' c z S' u _ hui huy
    rw [hpos] at huy ⊢; rw [hcx]
    rcases S'.s2 u hui huy with h | ⟨-, -, h⟩
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr h
  have hsel : ∀ c z, Held r (t + 1) i c z → AlC c → ∃ e', SelF r x y t₀ t i e' c z :=
    fun c z hh hc => selF hA hW H.inv hE H.F hI hNB i hom c z ((h3 c z).1 hh) hc
  refine ⟨hX', hB, ?_⟩
  by_cases hC : r.posAt t i 0 = cxAt r x y t ∨ ∃ e' c z, SelF r x y t₀ t i e' c z ∧ z 0 = cxAt r x y t
  · -- at or landing on the centre line
    right
    refine ⟨hC, fun huq => ⟨huq, ?_, ⟨e, S.he, hfs e S.fs⟩, ?_, Or.inl ⟨hom', hN', h1, ?_⟩⟩⟩
    · rw [hcx]
      rcases hC with h | ⟨e', c', z', S', h⟩
      · exact Or.inl h
      · exact Or.inr ⟨e', z', S'.he, hS3 S', S'.land.2.1, h⟩
    · intro p hp hc c' z' hh
      have hpi : p ≠ i := by
        rintro rfl; rw [hcol] at hc; rcases hom with g | g <;> rw [g] at hc <;> exact absurd hc (by decide)
      by_contra hne
      rw [hcol] at hc
      rcases hI.2.2.1 p hp hc c' z' (((hoth p hpi).2.2.1 c' z').1 hh) hne with h | ⟨u, s, g1, g2, g3, g4, g5, g6⟩
      · exact h i (om_wait hom)
      · have a1 := g6 i hN
        have a2 := S.top u (om_wait g1)
        by_cases hui : u = i
        · rw [hui] at g4 g5; exact S.s0 s g2 g3 ⟨g4, g5⟩
        · exact S.s1 u hui (le_antisymm a2 a1) s g2 g3 ⟨g4, g5⟩
    · intro c' z' hh hc
      obtain ⟨e', S'⟩ := hsel c' z' hh hc
      rw [hcx]; exact ⟨e', S'.he, hfs e' S'.fs, S'.land⟩
  · left
    have hi0 : r.posAt t i 0 ≠ cxAt r x y t := fun h => hC (Or.inl h)
    refine ⟨e, ⟨S.he, (hlow e).2 S.low, fun u _ hu => ?_, fun _ => hS3 S, Or.inl ⟨hom', hN', h1, ?_⟩⟩,
      c, z, S⟩
    · obtain ⟨p, hp, hcp, -⟩ := S.fs
      rcases dodger_new H hu with h | ⟨-, homu, z', hf⟩
      · exact absurd h (S.nd u)
      · have := (mv1F hA H.inv hE u homu z' hf).1
        have h' : colAt r t p = cPivot := by rcases hp with rfl | rfl; exacts [this.1, this.2]
        rw [hcp] at h'; exact absurd h' (by decide)
    · intro c' z' hh hc
      obtain ⟨e', S'⟩ := hsel c' z' hh hc
      have hee : e' = e := by
        have a1 := S.s4.resolve_left hi0
        have a2 := S'.s4.resolve_left hi0
        rcases a1 with a1 | ⟨a1, b1⟩ <;> rcases a2 with a2 | ⟨a2, b2⟩
        · exact same_side S'.he S.he a2 a1
        · have := same_side (by rcases S'.he with h | h <;> rw [h] <;> norm_num) S.he a2 a1
          rw [this] at b2; exact absurd S.fs b2
        · have := same_side (by rcases S.he with h | h <;> rw [h] <;> norm_num) S'.he a1 a2
          rw [this] at b1; exact absurd S'.fs b1
        · have := same_side (by rcases S'.he with h | h <;> rw [h] <;> norm_num)
            (by rcases S.he with h | h <;> rw [h] <;> norm_num) a2 a1
          linarith
      rw [hee] at S'
      rw [hcx]; exact ⟨S'.land, fun h => hC (Or.inr ⟨e, c', z', S', h⟩)⟩

/-- **The step of the aligner invariant.** -/
theorem alInv_step (H : Cx inst r d x y t₀ t) (hI : AlInv r x y t₀ t) (hNB : NoHBFree r x y t₀ t) :
    AlInv r x y t₀ (t + 1) := by
  have hA := H.A t H.ht (by omega)
  have hW := H.W t H.ht (by omega)
  have hE := cx_E H t (by omega)
  have hst := stale_step H hI
  obtain ⟨⟨q, hq, hdis⟩, hpf, -, hB⟩ := id hI
  have hband : Band r x y t₀ (t + 1) := by
    refine band_step H hB fun l hom hN hpv => ?_
    rcases (hq l (Or.inr (Or.inr ⟨hom, hN⟩))).2 with K | K
    · have h := ka_landed hA hom hN K
      have hR := r7 hA
      rw [al_abs K.he (by linarith)]; exact h
    · exact absurd K (kb_landed hom hN)
  -- a new selector
  have hnew : ∀ i, Act r t₀ (t + 1) i → ¬ Act r t₀ t i → SL r t i ∧ Om r t i ∧ Never r t₀ t i ∧
      ∃ e c z, SelF r x y t₀ t i e c z := by
    intro i h1 h2
    obtain ⟨g1, g2, c, z, g3, g4⟩ := (act_back H h1).resolve_left h2
    obtain ⟨e, S⟩ := selF hA hW H.inv hE H.F hI hNB i g2 c z g3 g4
    refine ⟨g1, g2, ?_, e, c, z, S⟩
    by_contra hn; exact h2 (Or.inr (Or.inr ⟨g2, hn⟩))
  -- pivots
  have hold : ∀ l, Act r t₀ t l → PF r x y t ∧ PF r x y (t + 1) := by
    intro l hl
    have h1 := hpf ⟨l, hl⟩
    refine ⟨h1, ?_⟩
    rcases (hq l hl).2 with K | K
    · exact pf_fw H h1 K.he K.low
    · obtain ⟨e, he, h⟩ := K.fr
      exact pf_fw H h1 he (fs_free H.F he h).2.2
  have hpf' : (∃ l, Act r t₀ (t + 1) l) → PF r x y (t + 1) := by
    rintro ⟨l, hl⟩
    by_cases h : Act r t₀ t l
    · exact (hold l h).2
    · obtain ⟨g1, g2, g3, e, c, z, S⟩ := hnew l hl h
      exact (new_sel H hI hNB g1 g2 g3 S).1
  refine ⟨?_, hpf', hst, hband⟩
  -- the records
  have claim : ∀ l, Act r t₀ (t + 1) l → ∃ q' : ℝ × P, Bas r x y t₀ (t + 1) l q'.2 ∧
      (KA r x y t₀ (t + 1) l q'.2 q'.1 ∨ KB r x y t₀ (t + 1) l q'.2) ∧
      (Act r t₀ t l → KA r x y t₀ t l (q l).2 (q l).1 → q'.1 = (q l).1) ∧
      (¬ Act r t₀ t l → KA r x y t₀ (t + 1) l q'.2 q'.1 →
        (∃ c z, SelF r x y t₀ t l q'.1 c z) ∨ KB r x y t₀ (t + 1) l q'.2) := by
    intro l hl
    by_cases h : Act r t₀ t l
    · obtain ⟨hX, hX'⟩ := hold l h
      obtain ⟨-, hcx, -⟩ := frame H hX
      obtain ⟨B, K⟩ := hq l h
      by_cases hKA : KA r x y t₀ t l (q l).2 (q l).1
      · obtain ⟨B', K'⟩ := ka_step H hX hX' h hl B hKA (by
          intro u hu hud
          rcases dodger_new H hud with g | ⟨g1, g2, z, g3⟩
          · obtain ⟨s, hs, a1, a2⟩ := dodger_side H hB g
            have hs' := opp_side hs hKA.he a1 (hKA.nd u hu g)
            rw [hs']; intro h'; linarith
          · rw [g1.2.2.1]
            refine dodge_new H (Ne.symm hu) h B hKA g2 (fun hau => ?_) g3
            rcases (hq u hau).2 with Ku | Ku
            · exact ⟨_, _, Ku, hdis u l hu hau h Ku hKA⟩
            · exact absurd h (Ku.uq l (Ne.symm hu)))
        exact ⟨q l, B', Or.inl K', fun _ _ => rfl, fun g => absurd h g⟩
      · have K := K.resolve_left hKA
        obtain ⟨B', K'⟩ := kb_step H hX hX' h hl B K (by
          intro u hu hau
          by_cases g : Act r t₀ t u
          · exact K.uq u hu g
          · obtain ⟨g1, g2, g3, e, c, z, S⟩ := hnew u hau g
            exact pair_kb (Ne.symm hu) h B K g3 H.inv S)
        rcases K' with ⟨e, K'⟩ | K'
        · exact ⟨(e, (q l).2), B', Or.inl K', fun _ g => absurd g hKA, fun g => absurd h g⟩
        · exact ⟨(1, (q l).2), B', Or.inr K', fun _ g => absurd g hKA, fun g => absurd h g⟩
    · obtain ⟨g1, g2, g3, e, c, z, S⟩ := hnew l hl h
      obtain ⟨-, B, hK⟩ := new_sel H hI hNB g1 g2 g3 S
      rcases hK with ⟨e', K, hS⟩ | ⟨hC, hK⟩
      · exact ⟨(e', r.posAt t l), B, Or.inl K, fun g => absurd g h, fun _ _ => Or.inl hS⟩
      · have K := hK (by
          intro u hu hau
          by_cases g : Act r t₀ t u
          · obtain ⟨Bu, Ku⟩ := hq u g
            rcases hC with hC | ⟨e', c', z', S', hC⟩
            · obtain ⟨-, -, -, -, -, -, a⟩ := pair hu g Bu g3 H.inv S
              rw [hC, sub_self, mul_zero] at a; exact lt_irrefl _ a
            · obtain ⟨-, -, -, -, -, -, a⟩ := pair hu g Bu g3 H.inv S'
              have b := S'.land.2.1
              rw [hC] at b
              have : e' * (cxAt r x y t - r.posAt t l 0) = -(e' * (r.posAt t l 0 - cxAt r x y t)) := by
                ring
              linarith
          · obtain ⟨a1, -⟩ := hnew u hau g
            have b1 := g1.1
            rw [a1.1] at b1; injection b1 with b1; exact hu b1)
        exact ⟨(1, r.posAt t l), B, Or.inr K, fun g => absurd g h, fun _ _ => Or.inr K⟩
  choose! q' h1 h2 h3 h4 using claim
  refine ⟨q', fun l hl => ⟨h1 l hl, h2 l hl⟩, fun l u hne hl hu Kl Ku => ?_⟩
  by_cases al : Act r t₀ t l <;> by_cases au : Act r t₀ t u
  · obtain ⟨Bl, K1⟩ := hq l al
    obtain ⟨Bu, K2⟩ := hq u au
    rcases K1 with K1 | K1
    · rcases K2 with K2 | K2
      · rw [h3 l hl al K1, h3 u hu au K2]; exact hdis l u hne al au K1 K2
      · exact absurd al (K2.uq l hne)
    · exact absurd au (K1.uq u (Ne.symm hne))
  · obtain ⟨Bl, K1⟩ := hq l al
    obtain ⟨-, -, gN, -, -, -, S0⟩ := hnew u hu au
    rcases h4 u hu au Ku with ⟨c, z, S⟩ | K
    · rcases K1 with K1 | K1
      · rw [h3 l hl al K1]; exact pair_ka hne al Bl K1 gN H.inv S
      · exact (pair_kb hne al Bl K1 gN H.inv S).elim
    · exact absurd hl (K.uq l hne)
  · obtain ⟨Bu, K1⟩ := hq u au
    obtain ⟨-, -, gN, -, -, -, S0⟩ := hnew l hl al
    rcases h4 l hl al Kl with ⟨c, z, S⟩ | K
    · rcases K1 with K1 | K1
      · rw [h3 u hu au K1]; exact (pair_ka (Ne.symm hne) au Bu K1 gN H.inv S).symm
      · exact (pair_kb (Ne.symm hne) au Bu K1 gN H.inv S).elim
    · exact absurd hu (K.uq u (Ne.symm hne))
  · obtain ⟨a1, -⟩ := hnew l hl al
    obtain ⟨b1, -⟩ := hnew u hu au
    have c1 := a1.1
    rw [b1.1] at c1; injection c1 with c1; exact absurd c1.symm hne

/-- **The aligner invariant on the window**, from the certificate alone. -/
theorem al_window_inv (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (x y : Fin k) (t₀ t : ℕ)
    (hA : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s) (hW : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s)
    (hinv : ∀ s ≤ t, Inv r s) (hEnt : Entrants r {x, y} t) :
    ∀ s, t₀ ≤ s → s ≤ t → AlInv r x y t₀ s ∧ FreeInv r x y t₀ s ∧ DodgeTop' r t₀ s ∧
      HeldIn r x y s ∧ NoHBFree r x y t₀ s := by
  have hE : ∀ s ≤ t, ∀ l, colAt r s l ∈ pivFam → l = x ∨ l = y := by
    intro s hs l hl
    by_contra hn
    exact hEnt s hs l (by simpa using hn) (Finset.mem_union_right _ hl)
  intro s hs
  induction s, hs using Nat.le_induction with
  | base =>
    intro h
    have hn := no_dodger_cut (hA t₀ le_rfl h) (hW t₀ le_rfl h)
    refine ⟨alInv_init (hA t₀ le_rfl h) (hW t₀ le_rfl h), ?_, fun l hl => absurd hl (hn l),
      fun l _ hl => absurd hl (hn l), noHBFree_init (hA t₀ le_rfl h)⟩
    intro p hp hT
    obtain ⟨⟨-, h1, h2, -⟩, -⟩ := (hA t₀ le_rfl h).1
    have : colAt r t₀ p = cPivot := by rcases hp with rfl | rfl <;> assumption
    have hc := trig_col hT
    rw [this] at hc; exact absurd hc (by decide)
  | succ s hs ih =>
    intro hst
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (by omega)
    have hAs := hA s hs (by omega)
    have hWs := hW s hs (by omega)
    have hAL := alignLow_of hAs i2 i1
    have hF1 := freeInv_step inst r d hadm x y t₀ s hs (fun u a b => hA u a (by omega))
      (fun u a b => hW u a (by omega)) (fun u hu => hEnt u (by omega)) (hinv s (by omega))
      (sight_obl hAs hWs (hinv s (by omega)) (hE s (by omega))
        (fun l hl u hu => (i3 l hl u hu).1) i4 hAL.2 (bandOut_of hAs i1.2.2.2)) i2
    have HC : Cx inst r d x y t₀ s := ⟨hs, hadm, fun u a b => hA u a (by omega), fun u a b => hW u a (by omega),
        (hW (s + 1) (by omega) hst).2.2.2.2.2.2.2.2.1, (hW (s + 1) (by omega) hst).1,
        hinv s (by omega), fun u hu => hEnt u (by omega), i2, hF1, i4⟩
    exact ⟨alInv_step HC i1 i5, hF1,
      dodgeTop_step inst r d hadm x y t₀ s hs hAs (hA (s + 1) (by omega) hst).2
        hWs (hinv s (by omega)) (hE s (by omega)) i3,
      heldIn_step inst r d hadm x y t₀ s hAs hWs.2.2.2.2.2.2.2.2.2.2.2.1
        (hinv s (by omega)) (hE s (by omega)) i4, noHBFree_step HC i5⟩

/-- **`AlignLow` and `BandOut` on the window**, from the certificate alone. -/
theorem al_window (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (x y : Fin k) (t₀ t : ℕ)
    (hA : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s) (hW : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s)
    (hinv : ∀ s ≤ t, Inv r s) (hEnt : Entrants r {x, y} t) :
    ∀ s, t₀ ≤ s → s ≤ t → AlignLow r x y t₀ s ∧ BandOut r x y t₀ s := by
  intro s h1 h2
  obtain ⟨i1, i2, -⟩ := al_window_inv inst r d hadm x y t₀ t hA hW hinv hEnt s h1 h2
  exact ⟨alignLow_of (hA s h1 h2) i2 i1, bandOut_of (hA s h1 h2) i1.2.2.2⟩

/-- **`AlignLow` at the successor**, from the window on `[t₀, t]`, `ArrInv` and `FreeInv` at `t + 1`,
and the stale `vertex` *Compute* (`EmoveEntryObl`); `Win` at `t + 1` is not used. -/
theorem alignLow_next (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (x y : Fin k) (t₀ t : ℕ)
    (ht : t₀ ≤ t) (hA : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hW : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) (hinv : ∀ s ≤ t, Inv r s)
    (hEnt : Entrants r {x, y} (t + 1)) (hA1 : ArrInv r x y t₀ (t + 1))
    (hEE : EmoveEntryObl r x y t) (hF : FreeInv r x y t₀ (t + 1)) :
    AlignLow r x y t₀ (t + 1) := by
  obtain ⟨i1, i2, -, i4, i5⟩ := al_window_inv inst r d hadm x y t₀ t hA hW hinv
    (fun u hu => hEnt u (by omega)) t ht le_rfl
  have hAt := hA t ht le_rfl
  have hWt := hW t ht le_rfl
  have hA1' : ArrInvW r x y t₀ (t + 1) := ⟨hAt.1, hA1⟩
  refine alignLow_of hA1' hF (alInv_step (d := d) ⟨ht, hadm, fun s h0 hs => ?_, hW,
    offStill_step inst r d hadm t₀ t ht hWt.2.2.2.2.2.2.2.2.1,
    emoveExp_step inst r d hadm x y t₀ t hAt.2.2.2.2.2.1 hWt.1 hEE,
    hinv t le_rfl, hEnt, i2, hF, i4⟩ i1 i5)
  rcases Nat.lt_or_eq_of_le hs with h | rfl
  · exact hA s h0 (by omega)
  · exact hA1'

/-- **The window, without further hypotheses**: with the hypotheses of `ArrStepObl`, at `t + 1`:
`free` implies no dodger, `ExpNoFree` and `ExpNoDodge`. -/
theorem window_all (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (x y : Fin k) (t₀ t : ℕ) (ht : t₀ ≤ t)
    (hA : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s) (hW : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s)
    (hinv : ∀ s ≤ t + 1, Inv r s) (hEnt : Entrants r {x, y} (t + 1))
    (hno : NoEntryRule r {x, y} t) :
    (∀ p, (p = x ∨ p = y) → colAt r (t + 1) p = cFree → ∀ l, ¬ Dodger r (t + 1) l) ∧
      ExpNoFree r x y (t + 1) ∧ ExpNoDodge r x y (t + 1) ∧ FreeInv r x y t₀ (t + 1) := by
  have h := al_window inst r d hadm x y t₀ t hA hW (fun s hs => hinv s (by omega))
    (fun u hu => hEnt u (by omega))
  exact window inst hk hinj hfat r d hadm x y t₀ t ht hA hW hinv hEnt hno
    (fun s h1 h2 => (h s h1 h2).1) (fun s h1 h2 => (h s h1 h2).2)

end

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeWindow

