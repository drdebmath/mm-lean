module

public import MobilityMatters.Survey.Separation.Async.SixRun
public import MobilityMatters.Survey.Separation.Async.SixCommit

@[expose] public section

/-!
# Sixth revision for `separation/async`: a stretch without a sound *Look* of one leader can last for ever

Piece of hub task 7102 (hub task 7111).  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious
Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189.  **The program is our own revised (sixth)
program** (`Async/RevisedSix.lean`), never the algorithm as printed.  No survey row is booked.

## Status

| source | Lean | status |
|---|---|---|
| ours, on pp. 187-189: fair run without a sound *Look* of leader `3`, never `Over` | `bad_quiet_run` | PROVED |
| ours, on pp. 187-189: rule C and the break, in time | `not_quietEnds : ¬ QuietEnds` | PROVED |

## The run

On the `n = 6`, three-colour, `δ = 1/8` world of `Async/SixPotential.lean` and `Async/SixCommit.lean` (`α = 1`, `c = 0`,
`colW = ![2, 1, 0, 2, 0, 1]`, initial heights `![1/4, 1, 1, 0, 2, 1]`, leaders `2, 3` on bases `-5/2, 5/2`, all idle):

1. **Prefix**: follower `0` looks (target height `0`); leader `3` breaks down, stopped at `-15/4`, and arrives;
   leader `2` breaks down, stopped at `-15/4`, and arrives.  This enters `QRound (1/4) 0`.
2. **Round `(A, B)`** (`B + 1/8 ≤ A ≤ B + 4 - 1/8`, `A ≤ 1/4`, follower `0` at height `A` with pending target `B`,
   leaders `2, 3` at height `A - 4` with offsets `< 1/2`):
   - followers `1, 4, 5` each complete a full Look-Compute-Arrive cycle staying at heights `1, 2, 1` (`dest_foll`, gate
     closed by `followerStep_low` since leader `2` is at height `≤ -3`);
   - leader `2` looks sideways to offset `1/2`, leader `3` looks sideways and arrives at offset `1/2`;
   - follower `0` arrives at height `B`;
   - leader `3` breaks down, stopped at height `B - 4` (pending);
   - leader `2` arrives at offset `1/2` (`Broken` holds, so the break is transiently complete, but leader `3` already has
     pending target `B - 4 ≠ A - 4`, so `Complete` fails);
   - follower `0` looks under rule E (`Sink`) and takes target height `A - 4`;
   - leader `3` arrives at height `B - 4`;
   - leader `2` breaks down, stopped at height `B - 4`, and arrives.
   This reaches `QRound B (A - 4)`.

Every two rounds lower `(A, B)` by `4` and complete a full Look-Compute-Arrive cycle for all six robots (one epoch).
Leader `3` never sees a sound view (`noSees3_low`), and `Over` never holds (`RowPhase` fails since `y 1 = 1 ≠ 2 = y 4`,
`Clean` fails by `no_clean_start`/`no_sound_low`, `Deep` fails via follower `0`'s height or pending target, and
`Complete` fails since either some leader has offset `< 1/2` or leader `3` has a lower pending target).
-/

namespace MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Length

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

abbrev calg := Chain.alg
abbrev cways := Chain.ways

/-! ## Followers 1, 4, 5 stay put when leader 2 is at height ≤ -3 -/

theorem foll_5 : Dodge.IsFoll 5 := ⟨by decide, by decide⟩

theorem dest_foll {s s' a z z' : ℝ} (hs : Dodge.Ok s) (hs' : Dodge.Ok s') (hh' : ¬ (s = 1 / 2 ∧ s' = 1 / 2))
    (hz : z ≤ -3) {j : Fin 6} (hj : j = 1 ∨ j = 4 ∨ j = 5) :
    worldDest 1 (cexPos (Dodge.spotX s s') (Chain.hh a z z') j) (Chain.seesW (Dodge.spotX s s') (Chain.hh a z z') j) =
      pt (Dodge.spotX s s' j) (Chain.hh a z z' j) := by
  refine Chain.dest_grid hs hs' (Chain.hh a z z') j (Chain.hy a z z') hh' hs hs' fun Q t hQ hg => ?_
  have hFoll : Dodge.IsFoll j := by
    rcases hj with rfl | rfl | rfl
    · exact Chain.foll_1
    · exact Chain.foll_4
    · exact foll_5
  have hIn : Inner 6 (Dodge.foldX s s' j) := Chain.inner_foll hFoll s s'
  rcases hg with ⟨-, hF⟩ | ⟨hnot, -⟩
  · have h2ne : (2 : Fin 6) ≠ j := by rcases hj with rfl | rfl | rfl <;> decide
    have hlow : (Chain.hh a z z' 2 - Chain.hh a z z' j) + ((Finset.univ : Finset (Fin 3)).card : ℝ) + 1 ≤ 0 := by
      rw [Caller.card_three]
      rcases hj with rfl | rfl | rfl
      · change z - 1 + ((3 : ℕ) : ℝ) + 1 ≤ 0; push_cast; linarith
      · change z - 2 + ((3 : ℕ) : ℝ) + 1 ≤ 0; push_cast; linarith
      · change z - 1 + ((3 : ℕ) : ℝ) + 1 ≤ 0; push_cast; linarith
    have h0 := followerStep_low hIn (hQ.mem h2ne) Caller.base_l (Chain.at_l hs s') hlow hF
    rw [h0]
    refine Prod.ext rfl ?_
    ring
  · exact absurd hIn hnot

/-! ## `¬ Over` and `¬ Sees` on states -/

def BadState (S : Chain.CState) : Prop :=
  ¬ ((Clean 1 0 (Chain.plcOf S) (Two.aimBy program S) Caller.colW ∨ RowPhase (Chain.plcOf S) (Two.aimBy program S)) ∨
    Deep (palette Caller.colW).card (shape 6 1 0 (Chain.plcOf S)) (shape 6 1 0 (Two.aimBy program S)) ∨
    Complete (shape 6 1 0 (Chain.plcOf S)) (shape 6 1 0 (Two.aimBy program S)))

theorem not_over_of_bad {r : Chain.CRun} {u : ℕ} (h : BadState (r.state u)) : ¬ Over r 1 0 u := h

def NoSees3 (S : Chain.CState) : Prop :=
  ¬ ∃ a ∈ palette Caller.colW, Sound 6 (palette Caller.colW)
    (Finset.univ.image fun i => (shape 6 1 0 (Chain.plcOf S) i, if i = (3 : Fin 6) then a else Caller.colW i))

theorem not_sees3_of {r : Chain.CRun} {t : ℕ} (h : NoSees3 (r.state t)) : ¬ Sees r 1 0 t (3 : Fin 6) := h

theorem aim_stW {x y : Fin 6 → ℝ} {t : Fin 6 → Option P} (i : Fin 6) :
    Two.aimBy program (Chain.stW x y t) i = match t i with | none => cexPos x y i | some q => q := by
  unfold Two.aimBy Chain.stW
  cases h : t i <;> simp [h, Chain.phaseW]

theorem no_sound_low {s s' a z z' : ℝ} (hs : Dodge.Ok s) (hs' : Dodge.Ok s') (hlow : z ≤ -2 ∨ z' ≤ -2)
    (c' : Fin 6 → Fin 3) :
    ¬ Sound 6 (palette Caller.colW) (Finset.univ.image fun i => (shape 6 1 0 (cexPos (Dodge.spotX s s') (Chain.hh a z z')) i, c' i)) := by
  intro hS
  rw [Caller.pal_univ] at hS
  have ex : shape 6 1 0 (cexPos (Dodge.spotX s s') (Chain.hh a z z')) = fun j => (Dodge.foldX s s' j, Chain.hh a z z' j) :=
    funext (Dodge.shape_at hs hs' _)
  rw [ex] at hS
  have h4 : ((Dodge.foldX s s' 4, Chain.hh a z z' 4), c' 4) ∈
      Finset.univ.image (fun i => ((Dodge.foldX s s' i, Chain.hh a z z' i), c' i)) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ 4)
  rcases hlow with hz | hz'
  · have h2 : ((Dodge.foldX s s' 2, Chain.hh a z z' 2), c' 2) ∈
        Finset.univ.image (fun i => ((Dodge.foldX s s' i, Chain.hh a z z' i), c' i)) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ 2)
    have h1 := sound_low hS Caller.base_l h2 (Chain.at_l hs s') h4 (Chain.inner_foll Chain.foll_4 s s')
    rw [Caller.card_three] at h1
    change (2 : ℝ) < z + ((3 : ℕ) : ℝ) + 1 at h1
    push_cast at h1; linarith
  · have h3 : ((Dodge.foldX s s' 3, Chain.hh a z z' 3), c' 3) ∈
        Finset.univ.image (fun i => ((Dodge.foldX s s' i, Chain.hh a z z' i), c' i)) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ 3)
    have h1 := sound_low hS Caller.base_r h3 (Chain.at_r s hs') h4 (Chain.inner_foll Chain.foll_4 s s')
    rw [Caller.card_three] at h1
    change (2 : ℝ) < z' + ((3 : ℕ) : ℝ) + 1 at h1
    push_cast at h1; linarith

theorem noSees3_low {s s' a z z' : ℝ} {t : Fin 6 → Option P} (hs : Dodge.Ok s) (hs' : Dodge.Ok s')
    (hlow : z ≤ -2 ∨ z' ≤ -2) : NoSees3 (Chain.stW (Dodge.spotX s s') (Chain.hh a z z') t) := by
  rintro ⟨c, -, hS⟩
  exact no_sound_low hs hs' hlow (fun i => if i = 3 then c else Caller.colW i) hS

theorem no_clean_start {t : Fin 6 → Option P} :
    ¬ Clean 1 0 (Chain.plcOf (Chain.stW (Dodge.spotX 0 0) (Chain.hh (1 / 4) 1 0) t))
      (Two.aimBy program (Chain.stW (Dodge.spotX 0 0) (Chain.hh (1 / 4) 1 0) t)) Caller.colW := by
  intro hC
  have eplc : Chain.plcOf (Chain.stW (Dodge.spotX 0 0) (Chain.hh (1 / 4) 1 0) t) = cexPos (Dodge.spotX 0 0) (Chain.hh (1 / 4) 1 0) := rfl
  have hS := hC.2 (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩)
  rw [eplc, Caller.pal_univ] at hS
  have hS' : Sound 6 Finset.univ (Finset.univ.image fun i => ((Dodge.foldX 0 0 i, Chain.hh (1 / 4) 1 0 i - 0), Caller.colW i)) := by
    refine Eq.mp (congrArg (Sound 6 Finset.univ) ?_) hS
    ext q
    simp only [Finset.mem_image, Finset.mem_univ, true_and, zero_mul, add_zero, sub_zero]
    constructor <;> rintro ⟨i, rfl⟩ <;> refine ⟨i, ?_⟩
    · exact Prod.ext (Dodge.shape_at Dodge.in_zero.ok Dodge.in_zero.ok _ i).symm rfl
    · exact Prod.ext (Dodge.shape_at Dodge.in_zero.ok Dodge.in_zero.ok _ i) rfl
  let Q : GridView 3 := (Finset.univ.erase (3 : Fin 6)).image fun j => ((Dodge.foldX 0 0 j, Chain.hh (1 / 4) 1 0 j - 0), Caller.colW j)
  have hQ : Sight (fun j => (Dodge.foldX 0 0 j, Chain.hh (1 / 4) 1 0 j - 0)) Caller.colW 3 Q := by
    intro q
    simp only [Q, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨a, h1, h2⟩ => ⟨a, h1, h2.symm⟩, fun ⟨a, h1, h2⟩ => ⟨a, h1, h2.symm⟩⟩
  have hEq : insert ((Dodge.foldX 0 0 3, (0 : ℝ)), Caller.colW 3) Q =
      Finset.univ.image fun i => ((Dodge.foldX 0 0 i, Chain.hh (1 / 4) 1 0 i - 0), Caller.colW i) := by
    ext q
    simp only [Q, Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
    constructor
    · rintro (rfl | ⟨j, -, rfl⟩)
      · exact ⟨3, by show ((Dodge.foldX 0 0 3, (0 : ℝ) - 0), Caller.colW 3) = _; norm_num⟩
      · exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      by_cases hj : j = 3
      · subst hj; left; show ((Dodge.foldX 0 0 3, (0 : ℝ) - 0), Caller.colW 3) = _; norm_num
      · right; exact ⟨j, hj, rfl⟩
  rw [← hEq] at hS'
  exact Chain.start_unsound Q hQ ⟨Caller.colW 3, Finset.mem_univ _, hS'⟩

theorem bad_of {s s' a z z' : ℝ} {t : Fin 6 → Option P} (hs : Dodge.Ok s) (hs' : Dodge.Ok s')
    (hclean : (z ≤ -2 ∨ z' ≤ -2) ∨ (s = 0 ∧ s' = 0 ∧ a = 1 / 4 ∧ z = 1 ∧ z' = 0))
    (hdeep2 : a < z + 4 ∨ ∃ q, t 0 = some q ∧ q 1 < z + 4)
    (hdeep3 : a < z' + 4 ∨ ∃ q, t 0 = some q ∧ q 1 < z' + 4)
    (hcomp : (s < 1 / 2 ∨ s' < 1 / 2) ∨ ∃ q, t 3 = some q ∧ q 1 ≠ z') :
    BadState (Chain.stW (Dodge.spotX s s') (Chain.hh a z z') t) := by
  rintro ((hC | hR) | hD | hK)
  · -- Clean
    rcases hclean with hlow | ⟨rfl, rfl, rfl, rfl, rfl⟩
    · have hS := hC.2 (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩)
      have hS' : Sound 6 (palette Caller.colW)
          (Finset.univ.image fun i => (shape 6 1 0 (cexPos (Dodge.spotX s s') (Chain.hh a z z')) i, Caller.colW i)) := by
        refine Eq.mp (congrArg (Sound 6 (palette Caller.colW)) ?_) hS
        ext q
        simp only [Finset.mem_image, Finset.mem_univ, true_and, zero_mul, add_zero]
        rfl
      exact no_sound_low hs hs' hlow Caller.colW hS'
    · exact no_clean_start hC
  · -- RowPhase
    obtain ⟨_, _, _, hrow⟩ := hR
    have e := hrow.row (1 : Fin 6) (4 : Fin 6)
    change pt _ (1 : ℝ) 1 = pt _ (2 : ℝ) 1 at e
    rw [pt_one, pt_one] at e
    norm_num at e
  · -- Deep
    obtain ⟨b, l, hl, hf⟩ := hD
    have eplc : Chain.plcOf (Chain.stW (Dodge.spotX s s') (Chain.hh a z z') t) = cexPos (Dodge.spotX s s') (Chain.hh a z z') := rfl
    have ex : shape 6 1 0 (cexPos (Dodge.spotX s s') (Chain.hh a z z')) = fun j => (Dodge.foldX s s' j, Chain.hh a z z' j) :=
      funext (Dodge.shape_at hs hs' _)
    rw [eplc, ex] at hl hf
    have h0 := hf 0 (Chain.inner_foll Chain.foll_0 s s')
    rw [Caller.pal_univ, Caller.card_three] at h0
    have ha0 : (shape 6 1 0 (Two.aimBy program (Chain.stW (Dodge.spotX s s') (Chain.hh a z z') t)) 0).2 =
        (Two.aimBy program (Chain.stW (Dodge.spotX s s') (Chain.hh a z z') t) 0) 1 := by
      show ((Two.aimBy program (Chain.stW (Dodge.spotX s s') (Chain.hh a z z') t) 0) 1 - 0) / 1 = _
      ring
    rw [ha0, aim_stW 0] at h0
    rcases Chain.lead_at hs hs' hl.1 hl.2 with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩
    · rcases hdeep2 with h1 | ⟨q, hq, h1⟩
      · have := h0.1.1; change z + ((3 : ℕ) : ℝ) + 1 ≤ a at this; push_cast at this; linarith
      · have := h0.1.2; rw [hq] at this; change z + ((3 : ℕ) : ℝ) + 1 ≤ q 1 at this; push_cast at this; linarith
    · rcases hdeep3 with h1 | ⟨q, hq, h1⟩
      · have := h0.1.1; change z' + ((3 : ℕ) : ℝ) + 1 ≤ a at this; push_cast at this; linarith
      · have := h0.1.2; rw [hq] at this; change z' + ((3 : ℕ) : ℝ) + 1 ≤ q 1 at this; push_cast at this; linarith
  · -- Complete
    obtain ⟨h, hL, -⟩ := hK
    have eplc : Chain.plcOf (Chain.stW (Dodge.spotX s s') (Chain.hh a z z') t) = cexPos (Dodge.spotX s s') (Chain.hh a z z') := rfl
    have ex : shape 6 1 0 (cexPos (Dodge.spotX s s') (Chain.hh a z z')) = fun j => (Dodge.foldX s s' j, Chain.hh a z z' j) :=
      funext (Dodge.shape_at hs hs' _)
    rw [eplc, ex] at hL
    have hhalf : s = 1 / 2 ∧ s' = 1 / 2 := Chain.half_of hs hs' fun j b hb hw => (hL b j ⟨hb, hw⟩).1
    rcases hcomp with (h1 | h1) | ⟨q, hq, h1⟩
    · linarith [hhalf.1]
    · linarith [hhalf.2]
    · have hy3 := congrArg Prod.snd (hL (5 / 2) 3 ⟨Caller.base_r, Chain.at_r s hs'⟩).2.2
      have ha3 : (shape 6 1 0 (Two.aimBy program (Chain.stW (Dodge.spotX s s') (Chain.hh a z z') t)) 3).2 =
          (Two.aimBy program (Chain.stW (Dodge.spotX s s') (Chain.hh a z z') t) 3) 1 := by
        show ((Two.aimBy program (Chain.stW (Dodge.spotX s s') (Chain.hh a z z') t) 3) 1 - 0) / 1 = _
        ring
      rw [ha3, aim_stW 3, hq] at hy3
      exact h1 hy3

/-! ## Stepping runs while tracking `¬ Over`, `¬ Sees`, and epoch witnesses -/

theorem glue_looks {r : Chain.CRun} {N : ℕ} {e : ℕ → Ev 6 P} {a : ℕ → PlaneAdv 6} {t : ℕ} {i : Fin 6}
    (ht : t < N) :
    (glue (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r N e a).Looks t i ↔
      r.Looks t i := by
  have hev : (glue (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r N e a).ev t = r.ev t :=
    ite_eq_left ht
  have hst : (glue (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r N e a).state t = r.state t :=
    glue_state (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r N e a t ht.le
  unfold ERun.Looks
  rw [hev, hst]
  exact Iff.rfl

theorem glue_completes {r : Chain.CRun} {N : ℕ} {e : ℕ → Ev 6 P} {a : ℕ → PlaneAdv 6} {t : ℕ} {i : Fin 6}
    (ht : t < N) :
    (glue (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r N e a).Completes t i ↔
      r.Completes t i := by
  have hev : (glue (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r N e a).ev t = r.ev t :=
    ite_eq_left ht
  have hst : (glue (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r N e a).state t = r.state t :=
    glue_state (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r N e a t ht.le
  unfold ERun.Completes
  rw [hev, hst]
  exact Iff.rfl

theorem glue_epochs {r : Chain.CRun} {N : ℕ} {e : ℕ → Ev 6 P} {a : ℕ → PlaneAdv 6} :
    ∀ {E s u : ℕ}, u ≤ N → r.EpochsBetween E s u →
      (glue (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r N e a).EpochsBetween E s u
  | 0, _, _, _, h => h
  | E + 1, s, u, hu, ⟨v, ⟨h1, h2⟩, h3⟩ =>
    have hv : v ≤ u := epochs_le h3
    ⟨v, ⟨h1, fun i => by
      obtain ⟨x, y, hx, hxy, Chain.hy, hl, hc⟩ := h2 i
      exact ⟨x, y, hx, hxy, Chain.hy,
        (glue_looks (lt_of_lt_of_le (lt_of_le_of_lt hxy Chain.hy) (hv.trans hu))).2 hl,
        (glue_completes (lt_of_lt_of_le Chain.hy (hv.trans hu))).2 hc⟩⟩,
      glue_epochs hu h3⟩

theorem glue_over {r : Chain.CRun} {N : ℕ} {e : ℕ → Ev 6 P} {a : ℕ → PlaneAdv 6} {u : ℕ} (hu : u ≤ N) :
    Over (δ := 1 / 8) (w := Caller.tw)
      (glue (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r N e a) 1 0 u ↔
      Over r 1 0 u :=
  iff_of_eq (congrArg (fun S : Chain.CState =>
    (Clean 1 0 (Chain.plcOf S) (Two.aimBy program S) Caller.colW ∨ RowPhase (Chain.plcOf S) (Two.aimBy program S)) ∨
      Deep (palette Caller.colW).card (shape 6 1 0 (Chain.plcOf S)) (shape 6 1 0 (Two.aimBy program S)) ∨
      Complete (shape 6 1 0 (Chain.plcOf S)) (shape 6 1 0 (Two.aimBy program S)))
    (glue_state (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r N e a u hu))

theorem glue_sees {r : Chain.CRun} {N : ℕ} {e : ℕ → Ev 6 P} {a : ℕ → PlaneAdv 6} {t : ℕ} (ht : t ≤ N) :
    Sees (δ := 1 / 8) (w := Caller.tw)
      (glue (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r N e a) 1 0 t (3 : Fin 6) ↔
      Sees r 1 0 t (3 : Fin 6) :=
  iff_of_eq (congrArg (fun S : Chain.CState =>
    ∃ c ∈ palette Caller.colW, Sound 6 (palette Caller.colW) (Finset.univ.image fun i =>
      (shape 6 1 0 (Chain.plcOf S) i, if i = (3 : Fin 6) then c else Caller.colW i)))
    (glue_state (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r N e a t ht))

/-- Prefix step (when `s = N` moves along with `N`, so `NoSees3` is vacuous). -/
def PreReach (S : Chain.CState) : Prop :=
  ∃ (r : Chain.CRun) (N : ℕ), r.c₀ = startConf (axesAt (1 / 8)) Caller.team ∧
    (∀ t, FramesOk (framesValue (axesAt (1 / 8)).frames) (r.adv t)) ∧
    r.state N = S ∧ (∀ u ≤ N, ¬ Over r 1 0 u)

theorem PreReach.start : PreReach (Chain.stW (Dodge.spotX 0 0) (Chain.hh (1 / 4) 1 0) fun _ => none) := by
  obtain ⟨r, hr⟩ := exists_admitted (axesAt (1 / 8)) program Caller.team Caller.tw.junk (by decide)
  have hst : r.state 0 = Chain.stW (Dodge.spotX 0 0) (Chain.hh (1 / 4) 1 0) fun _ => none := by
    show (⟨r.c₀, fun _ => .idle⟩ : Chain.CState) = _; rw [hr.1]; rfl
  refine ⟨r, 0, hr.1, hr.2.2, hst, fun u hu => ?_⟩
  rw [Nat.le_zero.1 hu]
  exact not_over_of_bad (hst.symm ▸ bad_of Dodge.in_zero.ok Dodge.in_zero.ok (.inr ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (.inl (by norm_num)) (.inl (by norm_num)) (.inl (.inl (by norm_num))))

theorem PreReach.step {S : Chain.CState} (h : PreReach S) (τ : ℝ) (e : Ev 6 P)
    (hbad : BadState (S.run calg cways (stopAdv τ) e)) :
    PreReach (S.run calg cways (stopAdv τ) e) := by
  obtain ⟨r, N, h0, hf, hst, hover⟩ := h
  let r' := glue (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r N
    (fun _ => e) (fun _ => stopAdv τ)
  have hst' : r'.state (N + 1) = S.run calg cways (stopAdv τ) e := by
    rw [← hst]; exact glue_succ (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r N e (stopAdv τ)
  refine ⟨r', N + 1, h0,
    glue_adv (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r N _ _ _ hf
      fun _ => stopAdv_ok (1 / 8) τ,
    hst', fun u hu => ?_⟩
  rcases Nat.lt_or_eq_of_le hu with hlt | rfl
  · rw [glue_over (Nat.lt_succ_iff.1 hlt)]; exact hover u (Nat.lt_succ_iff.1 hlt)
  · exact not_over_of_bad (hst'.symm ▸ hbad)

theorem PreReach.congr {S S' : Chain.CState} (h : PreReach S) (e : S' = S) : PreReach S' := e ▸ h

/-- After `.look i`, `Chain.plcOf` and `aimBy` equal those after `.compute i`! -/
theorem bad_after_look {x y : Fin 6 → ℝ} {t : Fin 6 → Option P} (i : Fin 6) (hi : t i = none) (τ : ℝ) {D q : P}
    (hD : worldDest 1 (cexPos x y i) (Chain.seesW x y i) = D)
    (hq : q = D ∧ τ = 1 ∨ 0 ≤ τ ∧ τ < 1 ∧ 1 / 8 ≤ τ * dist (cexPos x y i) D ∧
      q = cexPos x y i + τ • (D - cexPos x y i))
    (hbad : BadState (Chain.stW x y (Function.update t i (some q)))) :
    BadState ((Chain.stW x y t).run calg cways (stopAdv τ) (.look i)) := by
  have hp : (Chain.stW x y t).phase i = .idle := by show Chain.phaseW (t i) = _; rw [hi]; rfl
  have hl := program_look (1 / 8) (stopAdv τ) (fun j => (cexPos x y j, Caller.colW j)) i (stopAdv_ok (1 / 8) τ)
  have hR : ((stopAdv τ).frames i).R 0 0 = 1 := by simp [stopAdv, compassFrame]
  rw [hR] at hl
  have hlook := run_look (alg := calg) (paths := cways) (Chain.stW x y t) (stopAdv τ) i hp
  have eplc : Chain.plcOf ((Chain.stW x y t).run calg cways (stopAdv τ) (.look i)) =
      Chain.plcOf (Chain.stW x y (Function.update t i (some q))) := by
    rw [hlook]; rfl
  have eaim : Two.aimBy program ((Chain.stW x y t).run calg cways (stopAdv τ) (.look i)) =
      Two.aimBy program (Chain.stW x y (Function.update t i (some q))) := by
    rw [hlook]
    funext j
    unfold Two.aimBy
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, Chain.stW, Chain.phaseW]
      rw [← stop_eq hq, ← hD, ← hl]; rfl
    · simp only [Function.update_of_ne hj, Chain.stW]
  unfold BadState at hbad ⊢
  rw [eplc, eaim]
  exact hbad

theorem PreReach.look {x y : Fin 6 → ℝ} {t t' : Fin 6 → Option P} (h : PreReach (Chain.stW x y t))
    (i : Fin 6) (hi : t i = none) (τ : ℝ) {D q : P}
    (hD : worldDest 1 (cexPos x y i) (Chain.seesW x y i) = D)
    (hq : q = D ∧ τ = 1 ∨ 0 ≤ τ ∧ τ < 1 ∧ 1 / 8 ≤ τ * dist (cexPos x y i) D ∧
      q = cexPos x y i + τ • (D - cexPos x y i))
    (ht : t' = Function.update t i (some q))
    (hbad : BadState (Chain.stW x y t')) : PreReach (Chain.stW x y t') := by
  subst ht
  have hp : (Chain.stW x y t).phase i = .idle := by show Chain.phaseW (t i) = _; rw [hi]; rfl
  have hl := program_look (1 / 8) (stopAdv τ) (fun j => (cexPos x y j, Caller.colW j)) i (stopAdv_ok (1 / 8) τ)
  have hR : ((stopAdv τ).frames i).R 0 0 = 1 := by simp [stopAdv, compassFrame]
  rw [hR] at hl
  have e := run_look_compute (alg := calg) (paths := cways) (Chain.stW x y t) (stopAdv τ) (stopAdv τ) i hp
  have eS : Chain.stW x y (Function.update t i (some q)) =
      ((Chain.stW x y t).run calg cways (stopAdv τ) (.look i)).run calg cways (stopAdv τ) (.compute i) := by
    refine (EState.ext' (update_ext rfl fun _ _ => rfl) (update_ext ?_ fun j hj => ?_)).trans e.symm
    · show Chain.phaseW (Function.update t i (some q) i) = _
      rw [Function.update_self]
      refine congrArg Phase.moving ?_
      rw [← stop_eq hq, ← hD, ← hl]; rfl
    · show Chain.phaseW (Function.update t i (some q) j) = Chain.phaseW (t j)
      rw [Function.update_of_ne hj]
  exact ((h.step τ (.look i) (bad_after_look i hi τ hD hq hbad)).step τ (.compute i) (eS ▸ hbad)).congr eS

theorem PreReach.arrive {x y x' y' : Fin 6 → ℝ} {t t' : Fin 6 → Option P} (h : PreReach (Chain.stW x y t))
    (i : Fin 6) (a b : ℝ) (hi : t i = some (pt a b))
    (hx : x' = Function.update x i a) (hy : y' = Function.update y i b) (ht : t' = Function.update t i none)
    (hbad : BadState (Chain.stW x' y' t')) : PreReach (Chain.stW x' y' t') := by
  subst hx hy ht
  have hp : (Chain.stW x y t).phase i = .moving (pt a b) := by show Chain.phaseW (t i) = _; rw [hi]; rfl
  have e := run_arrive (alg := calg) (paths := cways) (Chain.stW x y t) (stopAdv 1) i (pt a b) hp
  have eS : Chain.stW (Function.update x i a) (Function.update y i b) (Function.update t i none) =
      (Chain.stW x y t).run calg cways (stopAdv 1) (.arrive i) := by
    refine (EState.ext' (update_ext ?_ fun j hj => ?_) (update_ext ?_ fun j hj => ?_)).trans e.symm
    · show ((pt (Function.update x i a i) (Function.update y i b i), Caller.colW i), Caller.colW i) = _
      rw [Function.update_self, Function.update_self]; rfl
    · show ((pt (Function.update x i a j) (Function.update y i b j), Caller.colW j), Caller.colW j) = _
      rw [Function.update_of_ne hj, Function.update_of_ne hj]; rfl
    · show Chain.phaseW (Function.update t i none i) = _; rw [Function.update_self]; rfl
    · show Chain.phaseW (Function.update t i none j) = Chain.phaseW (t j); rw [Function.update_of_ne hj]
  exact (h.step 1 (.arrive i) (eS ▸ hbad)).congr eS

/-! ## Epoch tracking inside `Reach` -/

/-- Robots in `done` have completed a Look-Complete cycle in `[M, N)`, and if `look0` is true
then robot `0` has looked at some `a ∈ [M, N)`. -/
def Track (M : ℕ) (done : Fin 6 → Prop) (look0 : Prop) (r : Chain.CRun) (N : ℕ) : Prop :=
  M ≤ N ∧
  (∀ i, done i → ∃ a b, M ≤ a ∧ a < b ∧ b < N ∧ r.Looks a i ∧ r.Completes b i) ∧
  (look0 → ∃ a, M ≤ a ∧ a < N ∧ r.Looks a (0 : Fin 6))

theorem track_mono {M N : ℕ} {done : Fin 6 → Prop} {look0 : Prop} {r : Chain.CRun} {e : Ev 6 P} {a : PlaneAdv 6}
    (h : Track M done look0 r N) :
    Track M done look0
      (glue (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r N (fun _ => e) (fun _ => a))
      (N + 1) := by
  obtain ⟨hMN, hdone, hl0⟩ := h
  refine ⟨by omega, fun i hi => ?_, fun h0 => ?_⟩
  · obtain ⟨x, y, h1, h2, h3, h4, h5⟩ := hdone i hi
    exact ⟨x, y, h1, h2, by omega, (glue_looks (h2.trans h3)).2 h4, (glue_completes h3).2 h5⟩
  · obtain ⟨x, h1, h2, h3⟩ := hl0 h0
    exact ⟨x, h1, by omega, (glue_looks h2).2 h3⟩

/-- `Reach` with a `Track` whose starting point `M` is fixed for the current epoch. -/
def EReach (E : ℕ) (done : Fin 6 → Prop) (look0 : Prop) (S : Chain.CState) : Prop :=
  ∃ (r : Chain.CRun) (s M N : ℕ), r.c₀ = startConf (axesAt (1 / 8)) Caller.team ∧
    (∀ t, FramesOk (framesValue (axesAt (1 / 8)).frames) (r.adv t)) ∧
    r.state N = S ∧ s ≤ M ∧ r.EpochsBetween E s M ∧
    (∀ u ≤ N, ¬ Over r 1 0 u) ∧
    (∀ t, s ≤ t → t < N → ¬ Sees r 1 0 t (3 : Fin 6)) ∧
    Track M done look0 r N

theorem EReach.congr {E : ℕ} {done : Fin 6 → Prop} {look0 : Prop} {S S' : Chain.CState}
    (h : EReach E done look0 S) (e : S' = S) : EReach E done look0 S' := e ▸ h

theorem EReach.step {E : ℕ} {done done' : Fin 6 → Prop} {look0 look0' : Prop} {S : Chain.CState}
    (h : EReach E done look0 S) (τ : ℝ) (e : Ev 6 P)
    (hbad : BadState (S.run calg cways (stopAdv τ) e))
    (hns : NoSees3 S)
    (hT : ∀ r M N, r.state N = S → Track M done look0 r N →
      Track M done' look0'
        (glue (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r N
          (fun _ => e) (fun _ => stopAdv τ)) (N + 1)) :
    EReach E done' look0' (S.run calg cways (stopAdv τ) e) := by
  obtain ⟨r, s, M, N, h0, hf, hst, hsM, hE, hover, hsees, htr⟩ := h
  let r' := glue (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r N
    (fun _ => e) (fun _ => stopAdv τ)
  have hst' : r'.state (N + 1) = S.run calg cways (stopAdv τ) e := by
    rw [← hst]; exact glue_succ (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r N e (stopAdv τ)
  refine ⟨r', s, M, N + 1, h0,
    glue_adv (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r N _ _ _ hf
      fun _ => stopAdv_ok (1 / 8) τ,
    hst', hsM, glue_epochs htr.1 hE, ?_, ?_, hT r M N hst htr⟩
  · intro u hu
    rcases Nat.lt_or_eq_of_le hu with hlt | rfl
    · rw [glue_over (Nat.lt_succ_iff.1 hlt)]; exact hover u (Nat.lt_succ_iff.1 hlt)
    · exact not_over_of_bad (hst'.symm ▸ hbad)
  · intro t h1 h2
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 h2) with hlt | rfl
    · rw [glue_sees hlt.le]; exact hsees t h1 hlt
    · rw [glue_sees le_rfl]; exact not_sees3_of (hst.symm ▸ hns)

/-- Close an epoch when all 6 robots are in `done`. -/
theorem EReach.finish_epoch {E : ℕ} {done : Fin 6 → Prop} {look0 : Prop} {S : Chain.CState}
    (h : EReach E done look0 S) (hall : ∀ i, done i) :
    EReach (E + 1) (fun _ => False) False S := by
  obtain ⟨r, s, M, N, h0, hf, hst, hsM, hE, hover, hsees, hMN, hdone, -⟩ := h
  refine ⟨r, s, N, N, h0, hf, hst, hsM.trans hMN,
    epochs_snoc (t := M) ⟨hMN, fun i => by
      obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := hdone i (hall i)
      exact ⟨a, b, h1, h2.le, h3, h4, h5⟩⟩ hE, hover, hsees,
    le_rfl, fun _ h => h.elim, fun h => h.elim⟩

theorem EReach.look {E : ℕ} {done : Fin 6 → Prop} {look0 : Prop}
    {x y : Fin 6 → ℝ} {t t' : Fin 6 → Option P}
    (h : EReach E done look0 (Chain.stW x y t))
    (i : Fin 6) (hi : t i = none) (τ : ℝ) {D q : P}
    (hD : worldDest 1 (cexPos x y i) (Chain.seesW x y i) = D)
    (hq : q = D ∧ τ = 1 ∨ 0 ≤ τ ∧ τ < 1 ∧ 1 / 8 ≤ τ * dist (cexPos x y i) D ∧
      q = cexPos x y i + τ • (D - cexPos x y i))
    (ht : t' = Function.update t i (some q))
    (hbad : BadState (Chain.stW x y t')) (hns : NoSees3 (Chain.stW x y t)) :
    EReach E done (look0 ∨ i = 0) (Chain.stW x y t') := by
  subst ht
  have hp : (Chain.stW x y t).phase i = .idle := by show Chain.phaseW (t i) = _; rw [hi]; rfl
  have hl := program_look (1 / 8) (stopAdv τ) (fun j => (cexPos x y j, Caller.colW j)) i (stopAdv_ok (1 / 8) τ)
  have hR : ((stopAdv τ).frames i).R 0 0 = 1 := by simp [stopAdv, compassFrame]
  rw [hR] at hl
  have hns_look : NoSees3 ((Chain.stW x y t).run calg cways (stopAdv τ) (.look i)) := by
    have e1 := run_look (alg := calg) (paths := cways) (Chain.stW x y t) (stopAdv τ) i hp
    unfold NoSees3 at hns ⊢
    rw [e1]; exact hns
  have e := run_look_compute (alg := calg) (paths := cways) (Chain.stW x y t) (stopAdv τ) (stopAdv τ) i hp
  have eS : Chain.stW x y (Function.update t i (some q)) =
      ((Chain.stW x y t).run calg cways (stopAdv τ) (.look i)).run calg cways (stopAdv τ) (.compute i) := by
    refine (EState.ext' (update_ext rfl fun _ _ => rfl) (update_ext ?_ fun j hj => ?_)).trans e.symm
    · show Chain.phaseW (Function.update t i (some q) i) = _
      rw [Function.update_self]
      refine congrArg Phase.moving ?_
      rw [← stop_eq hq, ← hD, ← hl]; rfl
    · show Chain.phaseW (Function.update t i (some q) j) = Chain.phaseW (t j)
      rw [Function.update_of_ne hj]
  have h1 := h.step (done' := done) (look0' := look0 ∨ i = 0) τ (.look i) (bad_after_look i hi τ hD hq hbad) hns
    (fun r M N hst htr => by
    have hm := track_mono (e := .look i) (a := stopAdv τ) htr
    refine ⟨hm.1, hm.2.1, ?_⟩
    rintro (h0 | rfl)
    · exact hm.2.2 h0
    · refine ⟨N, htr.1, Nat.lt_succ_self N, ?_, ?_⟩
      · exact glue_ev (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r N _ _ 0
      · exact (congrArg (fun S : Chain.CState => S.phase 0)
          ((glue_state (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r N _ _ N le_rfl).trans hst)).trans hp)
  have h2 := h1.step τ (.compute i) (eS ▸ hbad) hns_look (fun r M N _ htr => track_mono htr)
  exact h2.congr eS

/-- A full Look-Compute-Arrive cycle of robot `i` (adds `i` to `done`!). -/
theorem EReach.cycle_self {E : ℕ} {done : Fin 6 → Prop} {look0 : Prop}
    {x y : Fin 6 → ℝ} {t : Fin 6 → Option P}
    (h : EReach E done look0 (Chain.stW x y t))
    (i : Fin 6) (hi : t i = none)
    (hD : worldDest 1 (cexPos x y i) (Chain.seesW x y i) = cexPos x y i)
    (hbad : BadState (Chain.stW x y t)) (hns : NoSees3 (Chain.stW x y t)) :
    EReach E (fun j => done j ∨ j = i) look0 (Chain.stW x y t) := by
  have hp : (Chain.stW x y t).phase i = .idle := by show Chain.phaseW (t i) = _; rw [hi]; rfl
  have hl := program_look (1 / 8) (stopAdv 1) (fun j => (cexPos x y j, Caller.colW j)) i (stopAdv_ok (1 / 8) 1)
  have hR : ((stopAdv 1).frames i).R 0 0 = 1 := by simp [stopAdv, compassFrame]
  rw [hR] at hl
  have ht_same : Two.aimBy program (Chain.stW x y (Function.update t i (some (cexPos x y i)))) =
      Two.aimBy program (Chain.stW x y t) := by
    funext j
    rw [aim_stW, aim_stW]
    by_cases hj : j = i
    · subst hj; rw [Function.update_self, hi]
    · rw [Function.update_of_ne hj]
  have hbad' : BadState (Chain.stW x y (Function.update t i (some (cexPos x y i)))) := by
    unfold BadState at hbad ⊢; rw [ht_same]; exact hbad
  have hns' : NoSees3 (Chain.stW x y (Function.update t i (some (cexPos x y i)))) := hns
  have hns_look : NoSees3 ((Chain.stW x y t).run calg cways (stopAdv 1) (.look i)) := by
    have e1 := run_look (alg := calg) (paths := cways) (Chain.stW x y t) (stopAdv 1) i hp
    unfold NoSees3 at hns ⊢; rw [e1]; exact hns
  have e := run_look_compute (alg := calg) (paths := cways) (Chain.stW x y t) (stopAdv 1) (stopAdv 1) i hp
  have eS : Chain.stW x y (Function.update t i (some (cexPos x y i))) =
      ((Chain.stW x y t).run calg cways (stopAdv 1) (.look i)).run calg cways (stopAdv 1) (.compute i) := by
    refine (EState.ext' (update_ext rfl fun _ _ => rfl) (update_ext ?_ fun j hj => ?_)).trans e.symm
    · show Chain.phaseW (Function.update t i (some (cexPos x y i)) i) = _
      rw [Function.update_self]
      refine congrArg Phase.moving ?_
      have hst_eq : cexPos x y i = stopPoint (cexPos x y i) (worldDest 1 (cexPos x y i) (Chain.seesW x y i)) 1 (1 / 8) := by
        rw [hD]; exact (stop_eq (δ := 1 / 8) (p := cexPos x y i) (D := cexPos x y i) (.inl ⟨rfl, rfl⟩)).symm
      rw [hst_eq, ← hl]; rfl
    · show Chain.phaseW (Function.update t i (some (cexPos x y i)) j) = Chain.phaseW (t j)
      rw [Function.update_of_ne hj]
  have hp' : (Chain.stW x y (Function.update t i (some (cexPos x y i)))).phase i = .moving (cexPos x y i) := by
    show Chain.phaseW (Function.update t i (some (cexPos x y i)) i) = _; rw [Function.update_self]; rfl
  have eA := run_arrive (alg := calg) (paths := cways) (Chain.stW x y (Function.update t i (some (cexPos x y i))))
    (stopAdv 1) i (cexPos x y i) hp'
  have eBack : Chain.stW x y t =
      (Chain.stW x y (Function.update t i (some (cexPos x y i)))).run calg cways (stopAdv 1) (.arrive i) := by
    refine (EState.ext' (update_ext rfl fun _ _ => rfl) (update_ext ?_ fun j hj => ?_)).trans eA.symm
    · show Chain.phaseW (t i) = _; rw [hi]; rfl
    · show Chain.phaseW (t j) = Chain.phaseW (Function.update t i (some (cexPos x y i)) j); rw [Function.update_of_ne hj]
  -- Do look, compute, arrive directly on the existential!
  obtain ⟨r, s, M, N, h0, hf, hst, hsM, hE, hover, hsees, hMN, hdone, hl0⟩ := h
  let r1 : Chain.CRun := glue (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r N
    (fun _ => .look i) (fun _ => stopAdv 1)
  have hst1 : r1.state (N + 1) = (Chain.stW x y t).run calg cways (stopAdv 1) (.look i) := by
    rw [← hst]; exact glue_succ (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r N _ _
  let r2 : Chain.CRun := glue (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r1 (N + 1)
    (fun _ => .compute i) (fun _ => stopAdv 1)
  have hst2 : r2.state (N + 2) = Chain.stW x y (Function.update t i (some (cexPos x y i))) := by
    rw [eS, ← hst1]; exact glue_succ (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r1 (N + 1) _ _
  let r3 : Chain.CRun := glue (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r2 (N + 2)
    (fun _ => .arrive i) (fun _ => stopAdv 1)
  have hst3 : r3.state (N + 3) = Chain.stW x y t := by
    rw [eBack, ← hst2]; exact glue_succ (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r2 (N + 2) _ _
  have hf1 : ∀ t', FramesOk (framesValue (axesAt (1 / 8)).frames) (r1.adv t') :=
    glue_adv (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r N _ _ _ hf
      fun _ => stopAdv_ok (1 / 8) 1
  have hf2 : ∀ t', FramesOk (framesValue (axesAt (1 / 8)).frames) (r2.adv t') :=
    glue_adv (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r1 (N + 1) _ _ _ hf1
      fun _ => stopAdv_ok (1 / 8) 1
  have hf3 : ∀ t', FramesOk (framesValue (axesAt (1 / 8)).frames) (r3.adv t') :=
    glue_adv (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r2 (N + 2) _ _ _ hf2
      fun _ => stopAdv_ok (1 / 8) 1
  have hlookN : r3.Looks N i :=
    (glue_looks (r := r2) (by omega)).2 ((glue_looks (r := r1) (by omega)).2
      ⟨glue_ev (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r N _ _ 0,
        (congrArg (fun S : Chain.CState => S.phase i)
          ((glue_state (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r N _ _ N le_rfl).trans hst)).trans hp⟩)
  have hcompN2 : r3.Completes (N + 2) i :=
    ⟨glue_ev (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r2 (N + 2) _ _ 0,
      ⟨cexPos x y i, (congrArg (fun S : Chain.CState => S.phase i)
        ((glue_state (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r2 (N + 2) _ _ (N + 2) le_rfl).trans hst2)).trans hp'⟩⟩
  have hbad1 : BadState (r1.state (N + 1)) := hst1.symm ▸ bad_after_look i hi 1 hD (.inl ⟨rfl, rfl⟩) hbad'
  refine ⟨r3, s, M, N + 3, h0, hf3, hst3, hsM,
    glue_epochs (by omega) (glue_epochs (by omega) (glue_epochs hMN hE)), ?_, ?_, by omega, ?_, ?_⟩
  · intro u hu
    rcases (show u ≤ N ∨ u = N + 1 ∨ u = N + 2 ∨ u = N + 3 by omega) with hle | rfl | rfl | rfl
    · exact (glue_over (r := r2) (by omega)).not.2 ((glue_over (r := r1) (by omega)).not.2 ((glue_over (r := r) hle).not.2 (hover u hle)))
    · exact (glue_over (r := r2) (by omega)).not.2 ((glue_over (r := r1) le_rfl).not.2 (not_over_of_bad hbad1))
    · exact (glue_over (r := r2) le_rfl).not.2 (not_over_of_bad (hst2.symm ▸ hbad'))
    · exact not_over_of_bad (hst3.symm ▸ hbad)
  · intro t' h1 h2
    rcases (show t' < N ∨ t' = N ∨ t' = N + 1 ∨ t' = N + 2 by omega) with hlt | rfl | rfl | rfl
    · exact (glue_sees (r := r2) (by omega)).not.2 ((glue_sees (r := r1) (by omega)).not.2 ((glue_sees (r := r) hlt.le).not.2 (hsees t' h1 hlt)))
    · exact (glue_sees (r := r2) (by omega)).not.2 ((glue_sees (r := r1) (by omega)).not.2 ((glue_sees (r := r) le_rfl).not.2 (not_sees3_of (hst.symm ▸ hns))))
    · exact (glue_sees (r := r2) (by omega)).not.2 ((glue_sees (r := r1) le_rfl).not.2 (not_sees3_of (hst1.symm ▸ hns_look)))
    · exact (glue_sees (r := r2) le_rfl).not.2 (not_sees3_of (hst2.symm ▸ hns'))
  · intro j hj
    rcases hj with hj | rfl
    · obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := hdone j hj
      exact ⟨a, b, h1, h2, by omega,
        (glue_looks (by omega)).2 ((glue_looks (by omega)).2 ((glue_looks (h2.trans h3)).2 h4)),
        (glue_completes (by omega)).2 ((glue_completes (by omega)).2 ((glue_completes h3).2 h5))⟩
    · exact ⟨N, N + 2, hMN, by omega, by omega, hlookN, hcompN2⟩
  · intro h0'
    obtain ⟨a, h1, h2, h3⟩ := hl0 h0'
    exact ⟨a, h1, by omega, (glue_looks (by omega)).2 ((glue_looks (by omega)).2 ((glue_looks h2).2 h3))⟩

theorem EReach.arrive {E : ℕ} {done : Fin 6 → Prop} {look0 : Prop}
    {x y x' y' : Fin 6 → ℝ} {t t' : Fin 6 → Option P}
    (h : EReach E done look0 (Chain.stW x y t))
    (i : Fin 6) (a b : ℝ) (hi : t i = some (pt a b))
    (hx : x' = Function.update x i a) (hy : y' = Function.update y i b) (ht : t' = Function.update t i none)
    (hbad : BadState (Chain.stW x' y' t')) (hns : NoSees3 (Chain.stW x y t)) :
    EReach E (fun j => done j ∨ (j = 0 ∧ i = 0 ∧ look0)) look0 (Chain.stW x' y' t') := by
  subst hx hy ht
  have hp : (Chain.stW x y t).phase i = .moving (pt a b) := by show Chain.phaseW (t i) = _; rw [hi]; rfl
  have e := run_arrive (alg := calg) (paths := cways) (Chain.stW x y t) (stopAdv 1) i (pt a b) hp
  have eS : Chain.stW (Function.update x i a) (Function.update y i b) (Function.update t i none) =
      (Chain.stW x y t).run calg cways (stopAdv 1) (.arrive i) := by
    refine (EState.ext' (update_ext ?_ fun j hj => ?_) (update_ext ?_ fun j hj => ?_)).trans e.symm
    · show ((pt (Function.update x i a i) (Function.update y i b i), Caller.colW i), Caller.colW i) = _
      rw [Function.update_self, Function.update_self]; rfl
    · show ((pt (Function.update x i a j) (Function.update y i b j), Caller.colW j), Caller.colW j) = _
      rw [Function.update_of_ne hj, Function.update_of_ne hj]; rfl
    · show Chain.phaseW (Function.update t i none i) = _; rw [Function.update_self]; rfl
    · show Chain.phaseW (Function.update t i none j) = Chain.phaseW (t j); rw [Function.update_of_ne hj]
  refine (h.step 1 (.arrive i) (eS ▸ hbad) hns (fun r M N hst htr => ?_)).congr eS
  have hm := track_mono (e := .arrive i) (a := stopAdv 1) htr
  refine ⟨hm.1, ?_, hm.2.2⟩
  intro j hj
  rcases hj with hj | ⟨rfl, rfl, h0⟩
  · exact hm.2.1 j hj
  · obtain ⟨a', ha1, ha2, ha3⟩ := htr.2.2 h0
    refine ⟨a', N, ha1, ha2, Nat.lt_succ_self N, (glue_looks ha2).2 ha3, ?_, ?_⟩
    · exact glue_ev (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r N _ _ 0
    · exact ⟨pt a b, (congrArg (fun S : Chain.CState => S.phase 0)
        ((glue_state (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r N _ _ N le_rfl).trans hst)).trans hp⟩

/-- A full Look-Compute-Arrive cycle of robot `i` to a destination `q` (adds `i` to `done`!). -/
theorem EReach.look_arrive {E : ℕ} {done : Fin 6 → Prop} {look0 : Prop}
    {x y x' y' : Fin 6 → ℝ} {t : Fin 6 → Option P}
    (h : EReach E done look0 (Chain.stW x y t))
    (i : Fin 6) (hi : t i = none) (τ : ℝ) {D : P} {a b : ℝ}
    (hD : worldDest 1 (cexPos x y i) (Chain.seesW x y i) = D)
    (hq : pt a b = D ∧ τ = 1 ∨ 0 ≤ τ ∧ τ < 1 ∧ 1 / 8 ≤ τ * dist (cexPos x y i) D ∧
      pt a b = cexPos x y i + τ • (D - cexPos x y i))
    (hx : x' = Function.update x i a) (hy : y' = Function.update y i b)
    (hbad1 : BadState (Chain.stW x y (Function.update t i (some (pt a b)))))
    (hbad2 : BadState (Chain.stW x' y' t))
    (hns : NoSees3 (Chain.stW x y t)) :
    EReach E (fun j => done j ∨ j = i) look0 (Chain.stW x' y' t) := by
  subst hx hy
  have hp : (Chain.stW x y t).phase i = .idle := by show Chain.phaseW (t i) = _; rw [hi]; rfl
  have hl := program_look (1 / 8) (stopAdv τ) (fun j => (cexPos x y j, Caller.colW j)) i (stopAdv_ok (1 / 8) τ)
  have hR : ((stopAdv τ).frames i).R 0 0 = 1 := by simp [stopAdv, compassFrame]
  rw [hR] at hl
  have hns_look : NoSees3 ((Chain.stW x y t).run calg cways (stopAdv τ) (.look i)) := by
    have e1 := run_look (alg := calg) (paths := cways) (Chain.stW x y t) (stopAdv τ) i hp
    unfold NoSees3 at hns ⊢; rw [e1]; exact hns
  have e := run_look_compute (alg := calg) (paths := cways) (Chain.stW x y t) (stopAdv τ) (stopAdv τ) i hp
  have eS : Chain.stW x y (Function.update t i (some (pt a b))) =
      ((Chain.stW x y t).run calg cways (stopAdv τ) (.look i)).run calg cways (stopAdv τ) (.compute i) := by
    refine (EState.ext' (update_ext rfl fun _ _ => rfl) (update_ext ?_ fun j hj => ?_)).trans e.symm
    · show Chain.phaseW (Function.update t i (some (pt a b)) i) = _
      rw [Function.update_self]
      refine congrArg Phase.moving ?_
      rw [← stop_eq hq, ← hD, ← hl]; rfl
    · show Chain.phaseW (Function.update t i (some (pt a b)) j) = Chain.phaseW (t j)
      rw [Function.update_of_ne hj]
  have hp' : (Chain.stW x y (Function.update t i (some (pt a b)))).phase i = .moving (pt a b) := by
    show Chain.phaseW (Function.update t i (some (pt a b)) i) = _; rw [Function.update_self]; rfl
  have eA := run_arrive (alg := calg) (paths := cways) (Chain.stW x y (Function.update t i (some (pt a b))))
    (stopAdv 1) i (pt a b) hp'
  have eBack : Chain.stW (Function.update x i a) (Function.update y i b) t =
      (Chain.stW x y (Function.update t i (some (pt a b)))).run calg cways (stopAdv 1) (.arrive i) := by
    refine (EState.ext' (update_ext ?_ fun j hj => ?_) (update_ext ?_ fun j hj => ?_)).trans eA.symm
    · show ((pt (Function.update x i a i) (Function.update y i b i), Caller.colW i), Caller.colW i) = _
      rw [Function.update_self, Function.update_self]; rfl
    · show ((pt (Function.update x i a j) (Function.update y i b j), Caller.colW j), Caller.colW j) = _
      rw [Function.update_of_ne hj, Function.update_of_ne hj]; rfl
    · show Chain.phaseW (t i) = _; rw [hi]; rfl
    · show Chain.phaseW (t j) = Chain.phaseW (Function.update t i (some (pt a b)) j); rw [Function.update_of_ne hj]
  obtain ⟨r, s, M, N, h0, hf, hst, hsM, hE, hover, hsees, hMN, hdone, hl0⟩ := h
  let r1 : Chain.CRun := glue (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r N
    (fun _ => .look i) (fun _ => stopAdv τ)
  have hst1 : r1.state (N + 1) = (Chain.stW x y t).run calg cways (stopAdv τ) (.look i) := by
    rw [← hst]; exact glue_succ (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r N _ _
  let r2 : Chain.CRun := glue (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r1 (N + 1)
    (fun _ => .compute i) (fun _ => stopAdv τ)
  have hst2 : r2.state (N + 2) = Chain.stW x y (Function.update t i (some (pt a b))) := by
    rw [eS, ← hst1]; exact glue_succ (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r1 (N + 1) _ _
  let r3 : Chain.CRun := glue (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r2 (N + 2)
    (fun _ => .arrive i) (fun _ => stopAdv 1)
  have hst3 : r3.state (N + 3) = Chain.stW (Function.update x i a) (Function.update y i b) t := by
    rw [eBack, ← hst2]; exact glue_succ (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r2 (N + 2) _ _
  have hf1 : ∀ t', FramesOk (framesValue (axesAt (1 / 8)).frames) (r1.adv t') :=
    glue_adv (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r N _ _ _ hf
      fun _ => stopAdv_ok (1 / 8) τ
  have hf2 : ∀ t', FramesOk (framesValue (axesAt (1 / 8)).frames) (r2.adv t') :=
    glue_adv (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r1 (N + 1) _ _ _ hf1
      fun _ => stopAdv_ok (1 / 8) τ
  have hf3 : ∀ t', FramesOk (framesValue (axesAt (1 / 8)).frames) (r3.adv t') :=
    glue_adv (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r2 (N + 2) _ _ _ hf2
      fun _ => stopAdv_ok (1 / 8) 1
  have hlookN : r3.Looks N i :=
    (glue_looks (r := r2) (by omega)).2 ((glue_looks (r := r1) (by omega)).2
      ⟨glue_ev (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r N _ _ 0,
        (congrArg (fun S : Chain.CState => S.phase i)
          ((glue_state (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r N _ _ N le_rfl).trans hst)).trans hp⟩)
  have hcompN2 : r3.Completes (N + 2) i :=
    ⟨glue_ev (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r2 (N + 2) _ _ 0,
      ⟨pt a b, (congrArg (fun S : Chain.CState => S.phase i)
        ((glue_state (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r2 (N + 2) _ _ (N + 2) le_rfl).trans hst2)).trans hp'⟩⟩
  have hbad_look : BadState (r1.state (N + 1)) := hst1.symm ▸ bad_after_look i hi τ hD hq hbad1
  refine ⟨r3, s, M, N + 3, h0, hf3, hst3, hsM,
    glue_epochs (by omega) (glue_epochs (by omega) (glue_epochs hMN hE)), ?_, ?_, by omega, ?_, ?_⟩
  · intro u hu
    rcases (show u ≤ N ∨ u = N + 1 ∨ u = N + 2 ∨ u = N + 3 by omega) with hle | rfl | rfl | rfl
    · exact (glue_over (r := r2) (by omega)).not.2 ((glue_over (r := r1) (by omega)).not.2 ((glue_over (r := r) hle).not.2 (hover u hle)))
    · exact (glue_over (r := r2) (by omega)).not.2 ((glue_over (r := r1) le_rfl).not.2 (not_over_of_bad hbad_look))
    · exact (glue_over (r := r2) le_rfl).not.2 (not_over_of_bad (hst2.symm ▸ hbad1))
    · exact not_over_of_bad (hst3.symm ▸ hbad2)
  · intro t' h1 h2
    rcases (show t' < N ∨ t' = N ∨ t' = N + 1 ∨ t' = N + 2 by omega) with hlt | rfl | rfl | rfl
    · exact (glue_sees (r := r2) (by omega)).not.2 ((glue_sees (r := r1) (by omega)).not.2 ((glue_sees (r := r) hlt.le).not.2 (hsees t' h1 hlt)))
    · exact (glue_sees (r := r2) (by omega)).not.2 ((glue_sees (r := r1) (by omega)).not.2 ((glue_sees (r := r) le_rfl).not.2 (not_sees3_of (hst.symm ▸ hns))))
    · exact (glue_sees (r := r2) (by omega)).not.2 ((glue_sees (r := r1) le_rfl).not.2 (not_sees3_of (hst1.symm ▸ hns_look)))
    · exact (glue_sees (r := r2) le_rfl).not.2 (not_sees3_of (hst2.symm ▸ hns))
  · intro j hj
    rcases hj with hj | rfl
    · obtain ⟨a', b', h1, h2, h3, h4, h5⟩ := hdone j hj
      exact ⟨a', b', h1, h2, by omega,
        (glue_looks (by omega)).2 ((glue_looks (by omega)).2 ((glue_looks (h2.trans h3)).2 h4)),
        (glue_completes (by omega)).2 ((glue_completes (by omega)).2 ((glue_completes h3).2 h5))⟩
    · exact ⟨N, N + 2, hMN, by omega, by omega, hlookN, hcompN2⟩
  · intro h0'
    obtain ⟨a', h1, h2, h3⟩ := hl0 h0'
    exact ⟨a', h1, by omega, (glue_looks (by omega)).2 ((glue_looks (by omega)).2 ((glue_looks h2).2 h3))⟩

theorem EReach.mono {E : ℕ} {done done' : Fin 6 → Prop} {look0 look0' : Prop} {S : Chain.CState}
    (h : EReach E done look0 S) (hd : ∀ i, done' i → done i) (hl : look0' → look0) :
    EReach E done' look0' S := by
  obtain ⟨r, s, M, N, h0, hf, hst, hsM, hE, hover, hsees, hMN, hdone, hl0⟩ := h
  exact ⟨r, s, M, N, h0, hf, hst, hsM, hE, hover, hsees, hMN, fun i hi => hdone i (hd i hi), fun h0' => hl0 (hl h0')⟩

/-! ## The prefix and the fair rounds -/

def QRound (E : ℕ) (done : Fin 6 → Prop) (look0 : Prop) (A B : ℝ) : Prop :=
  (B + 1 / 8 ≤ A ∧ A + 1 / 8 ≤ B + 4 ∧ A ≤ 1 / 4) ∧
  ∃ s s', (Dodge.Ok s ∧ s < 1 / 2) ∧ (Dodge.Ok s' ∧ s' < 1 / 2) ∧
    EReach E done look0 (Chain.stW (Dodge.spotX s s') (Chain.hh A (A - 4) (A - 4)) (Chain.pd (some (pt (-(5 / 2)) B)) none none))

/-- Prefix: reaches `QRound 0 (fun _ => False) False (1/4) 0`. -/
theorem qround_first : QRound 0 (fun _ => False) False (1 / 4) 0 := by
  have h := PreReach.start
  rw [Chain.pd_none] at h
  -- 0 looks: target (-(5/2), 0)
  have h := h.look 0 rfl 1 (t' := Chain.pd (some (pt (-(5 / 2)) 0)) none none) Caller.dest_0 (.inl ⟨rfl, rfl⟩) (Chain.pd_0 _)
    (bad_of Dodge.in_zero.ok Dodge.in_zero.ok (.inr ⟨rfl, rfl, rfl, rfl, rfl⟩) (.inl (by norm_num)) (.inl (by norm_num))
      (.inl (.inl (by norm_num))))
  -- 3 looks: down, stopped at 1/4 - 4
  obtain ⟨τ3, t30, t31, h31, h32⟩ := Chain.stop_down (x₀ := Dodge.spotX 0 0 3) (x₁ := Dodge.spotX 0 (2 / 5) 3)
    (h := 0) (h' := 1 / 4 - 15) (e := 1 / 4 - 4) (by norm_num) (by norm_num)
  obtain ⟨k31, k32⟩ := Chain.stop_ok Dodge.in_zero.ok t30 t31
  set r' := 0 + τ3 * (2 / 5 - 0)
  have hq3 : pt (Dodge.spotX 0 r' 3) (1 / 4 - 4) =
      cexPos (Dodge.spotX 0 0) (Chain.hh (1 / 4) 1 0) 3 + τ3 • (pt (Dodge.spotX 0 (2 / 5) 3) (1 / 4 - 15) - cexPos (Dodge.spotX 0 0) (Chain.hh (1 / 4) 1 0) 3) := by
    refine Eq.trans ?_ h32
    congr 1; show 1 / 2 + (0 + τ3 * (2 / 5 - 0)) = 1 / 2 + 0 + τ3 * (1 / 2 + 2 / 5 - (1 / 2 + 0)); ring
  have h := h.look 3 rfl τ3 (Chain.dest_down_3 Dodge.in_zero.ok Dodge.in_zero.ok (fun h => by norm_num at h) (by norm_num) Chain.start_unsound (by norm_num))
    (.inr ⟨t30.le, t31, h31, hq3⟩) (Chain.pd_3 _)
    (bad_of Dodge.in_zero.ok Dodge.in_zero.ok (.inr ⟨rfl, rfl, rfl, rfl, rfl⟩) (.inl (by norm_num)) (.inl (by norm_num))
      (.inl (.inl (by norm_num))))
  -- 3 arrives at 1/4 - 4
  have h := h.arrive 3 (Dodge.spotX 0 r' 3) (1 / 4 - 4) rfl
    (update_ext rfl fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)
    (update_ext rfl fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj) (Chain.pd_3 _)
    (bad_of Dodge.in_zero.ok k31 (.inl (.inr (by norm_num))) (.inl (by norm_num))
      (.inr ⟨pt (-(5 / 2)) 0, rfl, by rw [pt_one]; norm_num⟩) (.inl (.inl (by norm_num))))
  -- 2 looks: down, stopped at 1/4 - 4
  obtain ⟨τ2, t20, t21, h21, h22⟩ := Chain.stop_down (x₀ := Dodge.spotX 0 r' 2) (x₁ := Dodge.spotX (2 / 5) r' 2)
    (h := 1) (h' := 1 / 4 - 15) (e := 1 / 4 - 4) (by norm_num) (by norm_num)
  obtain ⟨k21, k22⟩ := Chain.stop_ok Dodge.in_zero.ok t20 t21
  set r := 0 + τ2 * (2 / 5 - 0)
  have hq2 : pt (Dodge.spotX r r' 2) (1 / 4 - 4) =
      cexPos (Dodge.spotX 0 r') (Chain.hh (1 / 4) 1 (1 / 4 - 4)) 2 + τ2 • (pt (Dodge.spotX (2 / 5) r' 2) (1 / 4 - 15) - cexPos (Dodge.spotX 0 r') (Chain.hh (1 / 4) 1 (1 / 4 - 4)) 2) := by
    refine Eq.trans ?_ h22
    congr 1; show -(1 / 2) - (0 + τ2 * (2 / 5 - 0)) = -(1 / 2) - 0 + τ2 * (-(1 / 2) - 2 / 5 - (-(1 / 2) - 0)); ring
  have h := h.look 2 rfl τ2 (Chain.dest_down_2 Dodge.in_zero.ok k31 (fun h => by norm_num at h) (by norm_num) (.inr (by norm_num)) (by norm_num))
    (.inr ⟨t20.le, t21, h21, hq2⟩) (Chain.pd_2 _)
    (bad_of Dodge.in_zero.ok k31 (.inl (.inr (by norm_num))) (.inl (by norm_num))
      (.inr ⟨pt (-(5 / 2)) 0, rfl, by rw [pt_one]; norm_num⟩) (.inl (.inl (by norm_num))))
  -- 2 arrives at 1/4 - 4
  have h := h.arrive 2 (Dodge.spotX r r' 2) (1 / 4 - 4) rfl
    (update_ext rfl fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)
    (update_ext rfl fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj) (Chain.pd_2 _)
    (bad_of k21 k31 (.inl (.inr (by norm_num)))
      (.inr ⟨pt (-(5 / 2)) 0, rfl, by rw [pt_one]; norm_num⟩)
      (.inr ⟨pt (-(5 / 2)) 0, rfl, by rw [pt_one]; norm_num⟩) (.inl (.inl k22)))
  obtain ⟨run, N, h0, hf, hst, hover⟩ := h
  exact ⟨by norm_num, r, r', ⟨k21, k22⟩, ⟨k31, k32⟩,
    ⟨run, N, N, N, h0, hf, hst, le_rfl, le_rfl, hover, fun _ h1 h2 => absurd h1 (not_le.2 h2),
      le_rfl, fun _ h => h.elim, fun h => h.elim⟩⟩

/-- One round: advances `(A, B) → (B, A - 4)`, gives full cycles for `1, 4, 5, 2, 3`,
completes `0` (so if `look0` was true, `0` is now `done`!), and gives `0` a new `Look` (`look0' = True`)! -/
theorem qround_next {E : ℕ} {done : Fin 6 → Prop} {look0 : Prop} {A B : ℝ}
    (h : QRound E done look0 A B) :
    QRound E (fun j => done j ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ (j = 0 ∧ look0)) True B (A - 4) := by
  obtain ⟨⟨h1, h2, h3⟩, s, s', ⟨k1, k2⟩, ⟨k3, k4⟩, h⟩ := h
  have hB : B ≤ 1 / 4 := by linarith
  have hA1 : A ≤ 1 := by linarith
  have hB1 : B ≤ 1 := by linarith
  have hA3 : A - 4 ≤ -3 := by linarith
  have hA2 : A - 4 ≤ -2 := by linarith
  have hbad0 : BadState (Chain.stW (Dodge.spotX s s') (Chain.hh A (A - 4) (A - 4)) (Chain.pd (some (pt (-(5 / 2)) B)) none none)) :=
    bad_of k1 k3 (.inl (.inl hA2))
      (.inr ⟨pt (-(5 / 2)) B, rfl, by rw [pt_one]; linarith⟩)
      (.inr ⟨pt (-(5 / 2)) B, rfl, by rw [pt_one]; linarith⟩) (.inl (.inl k2))
  have hns0 : NoSees3 (Chain.stW (Dodge.spotX s s') (Chain.hh A (A - 4) (A - 4)) (Chain.pd (some (pt (-(5 / 2)) B)) none none)) :=
    noSees3_low k1 k3 (.inl hA2)
  -- Followers 1, 4, 5 each do a full Look-Compute-Arrive cycle (staying put)
  have h := h.cycle_self 1 rfl (dest_foll k1 k3 (fun h => k2.ne h.1) hA3 (.inl rfl)) hbad0 hns0
  have h := h.cycle_self 4 rfl (dest_foll k1 k3 (fun h => k2.ne h.1) hA3 (.inr (.inl rfl))) hbad0 hns0
  have h := h.cycle_self 5 rfl (dest_foll k1 k3 (fun h => k2.ne h.1) hA3 (.inr (.inr rfl))) hbad0 hns0
  -- Leader 2 looks (sideways to 1/2)
  have h := h.look 2 rfl 1 (Chain.dest_side_2 k1 k3 k2.ne hA1 hA2 (by linarith)) (.inl ⟨rfl, rfl⟩) (Chain.pd_2 _)
    (bad_of k1 k3 (.inl (.inl hA2))
      (.inr ⟨pt (-(5 / 2)) B, rfl, by rw [pt_one]; linarith⟩)
      (.inr ⟨pt (-(5 / 2)) B, rfl, by rw [pt_one]; linarith⟩) (.inl (.inl k2))) hns0
  -- Leader 3 looks and arrives at (1/2, A - 4) (full cycle for 3!)
  have h := h.look_arrive 3 rfl 1 (a := Dodge.spotX s (1 / 2) 3) (b := A - 4)
    (Chain.dest_side_3 k1 k3 k4.ne hA1 hA2 (by linarith)) (.inl ⟨rfl, rfl⟩)
    (update_ext rfl fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)
    (update_ext rfl fun _ _ => rfl)
    (bad_of k1 k3 (.inl (.inl hA2))
      (.inr ⟨pt (-(5 / 2)) B, rfl, by rw [pt_one]; linarith⟩)
      (.inr ⟨pt (-(5 / 2)) B, rfl, by rw [pt_one]; linarith⟩) (.inl (.inl k2)))
    (bad_of k1 Chain.ok_half (.inl (.inl hA2))
      (.inr ⟨pt (-(5 / 2)) B, rfl, by rw [pt_one]; linarith⟩)
      (.inr ⟨pt (-(5 / 2)) B, rfl, by rw [pt_one]; linarith⟩) (.inl (.inl k2)))
    (noSees3_low k1 k3 (.inl hA2))
  -- Follower 0 arrives at B (completes its move from previous round!)
  have h := h.arrive 0 (-(5 / 2)) B rfl
    (update_ext rfl fun _ _ => rfl)
    (update_ext rfl fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj) (Chain.pd_0 _)
    (bad_of k1 Chain.ok_half (.inl (.inl hA2)) (.inl (by linarith)) (.inl (by linarith)) (.inl (.inl k2)))
    (noSees3_low k1 Chain.ok_half (.inl hA2))
  -- Leader 3 looks (down, stopped at B - 4)
  obtain ⟨τ3, t30, t31, h31, h32⟩ := Chain.stop_down (x₀ := Dodge.spotX s (1 / 2) 3) (x₁ := Dodge.spotX s (2 / 5) 3)
    (h := A - 4) (h' := B - 15) (e := B - 4) (by linarith) (by linarith)
  obtain ⟨j1, j2⟩ := Chain.stop_ok Chain.ok_half t30 t31
  set r' := (1 / 2 : ℝ) + τ3 * (2 / 5 - 1 / 2)
  have hq3 : pt (Dodge.spotX s r' 3) (B - 4) =
      cexPos (Dodge.spotX s (1 / 2)) (Chain.hh B (A - 4) (A - 4)) 3 +
        τ3 • (pt (Dodge.spotX s (2 / 5) 3) (B - 15) - cexPos (Dodge.spotX s (1 / 2)) (Chain.hh B (A - 4) (A - 4)) 3) := by
    refine Eq.trans ?_ h32
    congr 1; show 1 / 2 + (1 / 2 + τ3 * (2 / 5 - 1 / 2)) = 1 / 2 + 1 / 2 + τ3 * (1 / 2 + 2 / 5 - (1 / 2 + 1 / 2)); ring
  have h := h.look 3 rfl τ3 (Chain.dest_down_3 k1 Chain.ok_half (fun h => k2.ne h.1) hB1 (Chain.low_3 Chain.ok_half hA2) (by linarith))
    (.inr ⟨t30.le, t31, h31, hq3⟩) (Chain.pd_3 _)
    (bad_of k1 Chain.ok_half (.inl (.inl hA2)) (.inl (by linarith)) (.inl (by linarith)) (.inl (.inl k2)))
    (noSees3_low k1 Chain.ok_half (.inl hA2))
  -- Leader 2 arrives at (1/2, A - 4): transient complete break, but 3 has target B - 4 ≠ A - 4
  have h := h.arrive 2 (Dodge.spotX (1 / 2) (1 / 2) 2) (A - 4) rfl
    (update_ext rfl fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)
    (update_ext rfl fun _ _ => rfl) (Chain.pd_2 _)
    (bad_of Chain.ok_half Chain.ok_half (.inl (.inl hA2)) (.inl (by linarith)) (.inl (by linarith))
      (.inr ⟨pt (Dodge.spotX s r' 3) (B - 4), rfl, by rw [pt_one]; linarith⟩))
    (noSees3_low k1 Chain.ok_half (.inl hA2))
  -- Follower 0 looks (Sink: target A - 4)! Sets look0 = True!
  have hD0 := Chain.dest_sink (Chain.hh B (A - 4) (A - 4)) 0 (Chain.hy _ _ _) rfl fun j => by
    fin_cases j
    · show A - 4 ≤ B; linarith
    · show A - 4 ≤ 1; linarith
    · exact le_rfl
    · exact le_rfl
    · show A - 4 ≤ 2; linarith
    · show A - 4 ≤ 1; linarith
  have h := h.look 0 rfl 1 (t' := Chain.pd (some (pt (-(5 / 2)) (A - 4))) none (some (pt (Dodge.spotX s r' 3) (B - 4)))) hD0
    (.inl ⟨rfl, rfl⟩) (Chain.pd_0 _)
    (bad_of Chain.ok_half Chain.ok_half (.inl (.inl hA2)) (.inl (by linarith)) (.inl (by linarith))
      (.inr ⟨pt (Dodge.spotX s r' 3) (B - 4), rfl, by rw [pt_one]; linarith⟩))
    (noSees3_low Chain.ok_half Chain.ok_half (.inl hA2))
  -- Leader 3 arrives at (r', B - 4)
  have h := h.arrive 3 (Dodge.spotX (1 / 2) r' 3) (B - 4) rfl
    (update_ext rfl fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)
    (update_ext rfl fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj) (Chain.pd_3 _)
    (bad_of Chain.ok_half j1 (.inl (.inl hA2)) (.inl (by linarith))
      (.inr ⟨pt (-(5 / 2)) (A - 4), rfl, by rw [pt_one]; linarith⟩) (.inl (.inr j2)))
    (noSees3_low Chain.ok_half Chain.ok_half (.inl hA2))
  -- Leader 2 looks and arrives at (r, B - 4) (full cycle for 2!)
  obtain ⟨τ2, t20, t21, h21, h22⟩ := Chain.stop_down (x₀ := Dodge.spotX (1 / 2) r' 2) (x₁ := Dodge.spotX (2 / 5) r' 2)
    (h := A - 4) (h' := B - 15) (e := B - 4) (by linarith) (by linarith)
  obtain ⟨j3, j4⟩ := Chain.stop_ok Chain.ok_half t20 t21
  set r := (1 / 2 : ℝ) + τ2 * (2 / 5 - 1 / 2)
  have hq2 : pt (Dodge.spotX r r' 2) (B - 4) =
      cexPos (Dodge.spotX (1 / 2) r') (Chain.hh B (A - 4) (B - 4)) 2 +
        τ2 • (pt (Dodge.spotX (2 / 5) r' 2) (B - 15) - cexPos (Dodge.spotX (1 / 2) r') (Chain.hh B (A - 4) (B - 4)) 2) := by
    refine Eq.trans ?_ h22
    congr 1; show -(1 / 2) - (1 / 2 + τ2 * (2 / 5 - 1 / 2)) = -(1 / 2) - 1 / 2 + τ2 * (-(1 / 2) - 2 / 5 - (-(1 / 2) - 1 / 2)); ring
  have h := h.look_arrive 2 rfl τ2 (a := Dodge.spotX r r' 2) (b := B - 4)
    (Chain.dest_down_2 Chain.ok_half j1 (fun h => j2.ne h.2) hB1 (.inl hA2) (by linarith))
    (.inr ⟨t20.le, t21, h21, hq2⟩)
    (update_ext rfl fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)
    (update_ext rfl fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)
    (bad_of Chain.ok_half j1 (.inl (.inl hA2)) (.inl (by linarith))
      (.inr ⟨pt (-(5 / 2)) (A - 4), rfl, by rw [pt_one]; linarith⟩) (.inl (.inr j2)))
    (bad_of j3 j1 (.inl (.inl (by linarith)))
      (.inr ⟨pt (-(5 / 2)) (A - 4), rfl, by rw [pt_one]; linarith⟩)
      (.inr ⟨pt (-(5 / 2)) (A - 4), rfl, by rw [pt_one]; linarith⟩) (.inl (.inl j4)))
    (noSees3_low Chain.ok_half j1 (.inl hA2))
  refine ⟨⟨by linarith, by linarith, hB⟩, r, r', ⟨j3, j4⟩, ⟨j1, j2⟩, h.mono ?_ ?_⟩
  · intro j hj
    rcases hj with hj | rfl | rfl | rfl | rfl | rfl | ⟨rfl, h0⟩
    · left; left; left; left; left; left; left; left; exact hj
    · left; left; left; left; left; left; left; right; rfl
    · right; rfl
    · left; left; left; left; right; rfl
    · left; left; left; left; left; left; right; rfl
    · left; left; left; left; left; right; rfl
    · left; left; left; right; exact ⟨rfl, rfl, .inl h0⟩
  · intro _; right; rfl

/-- Two rounds give 1 full epoch! -/
theorem qround_epoch {E : ℕ} {A B : ℝ} (h : QRound E (fun _ => False) False A B) :
    QRound (E + 1) (fun _ => False) False (A - 4) (B - 4) := by
  have h1 := qround_next (qround_next h)
  obtain ⟨hAB, s, s', ks, ks', hr⟩ := h1
  refine ⟨hAB, s, s', ks, ks', hr.finish_epoch ?_⟩
  intro j
  fin_cases j
  · right; right; right; right; right; right; exact ⟨rfl, trivial⟩
  · right; left; rfl
  · right; right; left; rfl
  · right; right; right; left; rfl
  · right; right; right; right; left; rfl
  · right; right; right; right; right; left; rfl

theorem qrounds : ∀ E : ℕ, QRound E (fun _ => False) False (1 / 4 - 4 * E) (0 - 4 * E)
  | 0 => by simpa using qround_first
  | E + 1 => by
    have h := qround_epoch (qrounds E)
    have e1 : (1 / 4 : ℝ) - 4 * E - 4 = 1 / 4 - 4 * ((E + 1 : ℕ) : ℝ) := by push_cast; ring
    have e2 : (0 : ℝ) - 4 * E - 4 = 0 - 4 * ((E + 1 : ℕ) : ℝ) := by push_cast; ring
    rwa [e1, e2] at h

/-- **Bad fair run for `QuietEnds`**: for every `E`, an admitted run from the idle frame,
with `E` epochs in `[s, T]`, no sound Look of leader `3` in `[s, T)`, and `¬ Over` for all `u ≤ T`. -/
theorem bad_quiet_run (E : ℕ) : ∃ r : Chain.CRun, EAdmitted (axesAt (1 / 8)) Caller.tw.1 r ∧ ∃ s T,
    r.EpochsBetween E s T ∧
    (∀ t, s ≤ t → t < T → LeadLooks r 1 0 t (3 : Fin 6) → ¬ Sees r 1 0 t (3 : Fin 6)) ∧
    ∀ u ≤ T, ¬ Over r 1 0 u := by
  obtain ⟨-, o, o', -, -, r, s, M, T, h0, hf, -, hsM, hE, hover, hsees, hMT, -⟩ := qrounds E
  let r' : Chain.CRun := glue (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r T tailEv fun _ => stopAdv 0
  have hE' : r'.EpochsBetween E s M := glue_epochs hMT hE
  refine ⟨r', ⟨h0, glue_fair (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r T _,
    glue_adv (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := calg) (paths := cways) r T _ _ _ hf
      fun _ => stopAdv_ok (1 / 8) 0⟩, s, T,
    epochs_later hE' hMT,
    fun t h1 h2 _ => (glue_sees (r := r) h2.le).not.2 (hsees t h1 h2),
    fun u hu => (glue_over (r := r) hu).not.2 (hover u hu)⟩


/-- **`QuietEnds` is false**: no bound `C (⌈h/δ⌉ + ⌈w/δ⌉)` holds for a stretch without a sound *Look* of one leader. -/
theorem not_quietEnds : ¬ QuietEnds := by
  rintro ⟨C, h⟩
  obtain ⟨r, hr, s, T, hE, hno, hover⟩ := bad_quiet_run (C * pace (1 / 8) Caller.tw.1)
  have hlead3 : ∃ b, Leads (shape 6 1 0 Caller.tw.1.start) b (3 : Fin 6) := by
    refine ⟨5 / 2, Caller.base_r, ?_⟩
    show Wide (shape 6 1 0 (cexPos (Dodge.spotX 0 0) (Chain.hh (1 / 4) 1 0)) (3 : Fin 6)).1 (5 / 2)
    rw [Dodge.shape_at Dodge.in_zero.ok Dodge.in_zero.ok]
    exact Dodge.wide_r Dodge.in_zero.ok
  obtain ⟨u, hu, hO⟩ := h (1 / 8) (by norm_num) Caller.tw (by show 5 ≤ 6; norm_num)
    ⟨(0 : Fin 6), (2 : Fin 6), by decide⟩ r hr 1 0 (Dodge.frame_at Dodge.in_zero.ok Dodge.in_zero.ok _)
    (3 : Fin 6) hlead3 s T hE hno
  exact hover u hu hO

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Length
