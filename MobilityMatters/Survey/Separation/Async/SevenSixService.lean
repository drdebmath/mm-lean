module

public import MobilityMatters.Survey.Separation.Async.SevenSeenService
public import MobilityMatters.Survey.Separation.Async.SevenSeenSix

@[expose] public section

/-!
# Seventh revision for `separation/async`: stretches in which a leader sees a service, `n = 6`

Hub task 7223, which continues 7210 (`Async/SevenSeenSix.lean`) and 7209 (`Async/SevenSeenService.lean`).  Source:
[Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof,
pp. 186-189; the signals and the final phase are on pp. 187-188, LAST SIGNAL on p. 188.  **The program is our own seventh
revision** (`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that the paper is right or wrong.
No survey row is booked.

**`SevenSeen.InsideEnds` stays OPEN**, also for `n = 6`.  Proved is its conclusion for `n = 6`, two followers in each half, and
stretches in which the services come before the final phase (`ServiceFirst`), with `69 · size` epochs and any number of
services.  The proof is for all even `n ≥ 6`.

| source | Lean | status |
|---|---|---|
| ours: `SevenSeen.InsideEnds`, on pp. 187-188 | `SevenSeen.InsideEnds` | **OPEN** |
| ours: the same for even `n ≥ 6`, so also `n = 6`, services first | `SevenSixService.over_of_serviceFirst_six` | PROVED (CONDITIONAL: `n ≥ 6`, `n` even, `ServiceFirst`, and the hypotheses `Seen`, `Inside` of `InsideEnds`) |
| ours: the same for even `n ≥ 6`, every view is a final phase, `44 · size` epochs | `SevenSixService.over_of_final_six` | PROVED (CONDITIONAL: `n ≥ 6`, `n` even, every leader that looks sees a final phase, `Seen`, `Inside`) |

Both theorems have the standing hypotheses of `InsideEnds`: `0 < δ`, two colours, an admitted run
(`EAdmitted`), a start that is a frame (`IsFrame`).  The other hypotheses are about the stretch from `s` to `T`; none of them is
proved to hold in a run:

* `SevenStartEnds.Seen`, for all leaders: each *Look* of a leader is in a sound view or a homecoming (or the break is complete).
* `SevenSeen.Inside`, for all leaders: neither place nor target is outside the base.
* `SevenSeenService.ServiceFirst`: after a *Look* of a leader that sees a final phase, and after a last signal that moves a
  follower, every leader that looks sees a final phase.

## Which steps used three followers, and what replaces them

`SevenSeenService.lean` asked for three followers `H` of one leader `q` only through `Geo.other` (a follower besides **two**
given ones), at two places.  Task 7223 changed them there, so that two followers are enough (`Geo.two`).

1. **One reading in a service** (`InHalf.rest`, used by `InHalf.reading` and `Sys.half_step`).  The third follower was one that
   waits, besides the one that looks and the one that is called.  Now: if `q` is **at** a signal point under `Ξ`, it is at distance
   `1/3` from `(b, Ξ)`, so every signal is read under `Ξ` (`Geo.at_point`); if not, all followers wait.
2. **A signal read under a wrong `Ξ'`** (`Sys.wrong_next`).  All other followers of the half are then far below `Ξ`.  With two of
   them, one is on its row at the next *Look*, because `q` cannot be at two signal points.  With only one, `c`, it can be between
   `Ξ` and its row while `q` is at the signal point of `c` under some `Y`.  Now: then `q` holds this point (`View.held`,
   `Sys.held_step`), and all signals and views are read under `Y`, until `c` is seen on its row; so within four epochs `c` is
   seen on its row, or the half is in a service.

The other steps need one follower besides a given one.  The constants grow: services only give a clean state after 25 epochs
(`Busy.clean`, before: 19).

## What is left for `InsideEnds` with `n = 6`

1. `ServiceFirst` fails: a final phase or a last signal, and later a service that is not a final phase.  **`ServiceFirst` does not
   follow from `Seen` and `Inside` alone**, as far as the search below shows: it finds such services for `n = 6`, all of them
   after a trigger in the first epoch of a stretch, when old targets are pending.  It is enough to show `ServiceFirst` from some
   multiple of `size` epochs on.

## Search, before the proof: evidence, not used by it

Own C++ transcription of the rules, **exact arithmetic**: coordinates in the real field of the signal angles, with rational
coefficients; equality is equality of coefficients, signs are taken with an error bound and none was undecided.  About 19
CPU-minutes, random runs, not exhaustive; `n = 6` with two and three colours.  Stops exactly on `Ξ`, rows, rows `± 1/4`, rays and
signal abscissas; old targets for leaders and followers; starts: planted views, level idle starts, `SevenPhi.bad_run` and
its neighbours.  Found: no stretch of good *Looks* that is not clean at the end of its third epoch, and no service after a final
phase or a last signal that came after the first epoch.  Controls: the same program finds the transient homecoming of task
7160, and services after a final phase in the first epoch.  Not covered: four or more colours, slow drifts of the stops; most
planted runs end early, since a leader has only bad views.
-/

namespace MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

namespace SevenSixService

open SevenSpan (plc tgt)
open SevenSeenInside (NoSignal FinalViews)
open SevenSeenService (SeesFinal ServiceFirst stretch over_or_final)

/-- **`SevenSeen.InsideEnds` for even `n ≥ 6` and stretches in which every leader that looks sees a final phase**, whether or
not it is also a service: `44 · size` epochs. -/
theorem over_of_final_six {δ : ℝ} (hδ : 0 < δ) {w : SepWorld} (hn : 6 ≤ w.1.n) (ho : ¬ Odd w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {r : SepERun (axesAt δ) program w.1 w.junk} (hr : EAdmitted (axesAt δ) w.1 r)
    {α c : ℝ} (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {s T : ℕ}
    (hE : r.EpochsBetween (44 * SevenStartEnds.size δ w.1) s T) (hS : ∀ l, SevenStartEnds.Seen r α c s T l)
    (hI : ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t)
    (hV : ∀ t, s ≤ t → t < T → ∀ β p, Leads (plc r α c t) β p → r.Looks t p → SeesFinal r α c t p) :
    ∃ u ≤ T, Over r α c u := by
  obtain ⟨e, b, b', l, l', D, hN, hQ, -⟩ := stretch hδ hr hn ho h2 hF hS hI
  have C : SevenSeenOver.Calm r α c e b b' l l' s T := ⟨D, hn, hN, hQ, hV⟩
  have hs := SevenSeenOver.size_steps hδ hr (by omega) h2 (D.stay 0).1 hF
  have hp := SevenSeen.size_pos hδ w
  obtain ⟨v, E₁, E₂⟩ := epochs_add (SevenStartEnds.size δ w.1) (b := 43) (epochs_fewer hE (by omega))
  obtain ⟨v', E₂, E₃⟩ := epochs_add 5 (b := 38) E₂
  have h3 := epochs_le E₃
  have hv := epochs_le E₂
  have A := C.arrives hs E₁
  have A' := C.symm.arrives hs E₁
  have hB : NoSignal r α c v T := fun t h1 h2 g _ _ β p hp => by
    rcases C.duo.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (A t h1 h2.le).1
    · exact (A' t h1 h2.le).1
  have hW : FinalViews r α c v T := fun t h1 h2 β p hp hl => by
    obtain ⟨a, -, Ξ, hI⟩ := C.view t ((epochs_le E₁).trans h1) h2 β p hp hl
    exact ⟨a, Ξ, hI⟩
  obtain ⟨t₁, F₁, t₂, F₂, t₃, F₃, t₄, F₄, t₅, F₅, h5⟩ := E₂
  have h5 : t₅ ≤ v' := h5
  obtain ⟨Ξ, hnear, hview, hrest⟩ := SevenSeenSix.one_xi_six C.duo hn hB hW F₁ F₂ F₃ F₄ F₅ (h5.trans h3)
  exact (C.stage_of (Ξ := Ξ) (epochs_le E₁) hv A A' fun _ _ => ⟨fun t h1 h2 => hnear t (h5.trans h1) h2,
    fun t h1 h2 => hview t (h5.trans h1) h2, fun g hg hk t h1 h2 => hrest g hg hk t (h5.trans h1) h2⟩).ends E₃ le_rfl

/-- **`SevenSeen.InsideEnds` for even `n ≥ 6` and stretches in which services come first**: `69 · size` epochs contain a time at
which the start is over.  New against `SevenSeenService.over_of_serviceFirst` is `n = 6`, two followers in each half; new
against `SevenSeenSix.over_of_noService_six` are the services, whose number is not restricted. -/
theorem over_of_serviceFirst_six : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 6 ≤ w.1.n → ¬ Odd w.1.n →
    (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s T, r.EpochsBetween (C * SevenStartEnds.size δ w.1) s T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
    ServiceFirst r α c s T → ∃ u ≤ T, Over r α c u := by
  refine ⟨69, fun δ hδ w hn ho h2 r hr α c hF s T hE ⟨hS, hI⟩ hO => ?_⟩
  have hp := SevenSeen.size_pos hδ w
  obtain ⟨m, E₁, E₂⟩ := epochs_add 25 (b := 44 * SevenStartEnds.size δ w.1) (epochs_fewer hE (by omega))
  have sm := epochs_le E₁
  rcases over_or_final hδ hr hn ho h2 hF hS hI hO E₁ (epochs_le E₂) with h | hx
  · exact h
  · exact over_of_final_six hδ hn ho h2 hr hF E₂ (fun l t h1 => hS l t (sm.trans h1))
      (fun t h1 h3 => hI t (sm.trans h1) h3) hx

end SevenSixService

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
