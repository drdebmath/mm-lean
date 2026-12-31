module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Place
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Expand

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): every robot placed within `61 k + 20` epochs (S8)

Piece S8 of hub task #3401 (plan of #3395/#924), [Bhagat2024Fat] Lemmas 3.15, 3.17 (p. 93).
**Proved** `count_all`: after the pivots are ready at `t₀`, within `61 k + 20` epochs there is
a time at which every robot other than the pivots is placed (`vertex` or `expand moving`).
Route: while `placed r t < k - 2`, `Place.place_step` (free space, 41 epochs) or
`Expand.expand_step` (no free space, 20 epochs, then free space or a placement) raise `placed`
within `61` epochs; `Arranged.placed_mono` keeps it; `placed ≤ k - 2` since the pivots show a
pivot colour (`Arranged.arranged_holds`), and `placed = k - 2` places every other robot.
`(k - 2) * 61 ≤ 61 k + 20`.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemmas 3.15, 3.17 (O(n) rounds) | `count_all` | PROVED (for `bhagatProg`, within `61 k + 20` epochs) |

Status (hub task #3419, 23 Dec 2026): `count_all` PROVED here by induction on blocks of `61`
epochs (`ct_block`): at the start `u` of a block, either `k - 2` robots are placed, or
`Place.place_step` (free space; 41 of the 61 epochs) or `Expand.expand_step` (20 epochs) followed
by `Place.place_step` (41 epochs, shifted to the earlier start by `ct_ep_shift`) raises `placed`.
Then `placed ≥ k - 2` and the two pivots (pivot colours, disjoint from `vertFam`, `ct_disj`) leave
no robot other than `a`, `b` unplaced (a card count).
No `sorry` in the import chain (`place_step`, `expand_step` and `arranged_holds` are proved).
No survey row is stated here.  Import closure over 60 files: waived on 22 Dec 2026 for importers of
`PhaseCertificate`.  Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Count

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Arranged

/-- Helper: epochs from `s` are also epochs from any earlier `s'`. -/
theorem ct_ep_shift {k : ℕ} {axes : PlaneAxes} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (C : Set (Fin k)) :
    ∀ (m s' s t : ℕ), s' ≤ s → r.EpochsOn C m s t → r.EpochsOn C m s' t
  | 0, _, _, _, h, h' => h.trans h'
  | _ + 1, _, _, _, h, ⟨u, ⟨hsu, hC⟩, hr⟩ =>
    ⟨u, ⟨h.trans hsu, fun i hi => (hC i hi).imp id
      (fun ⟨a, b, h1, h2⟩ => ⟨a, b, h.trans h1, h2⟩)⟩, hr⟩

/-- Helper: a placed colour is not a pivot colour. -/
theorem ct_disj : ∀ c : Col, c ∈ vertFam → c ∉ pivFam := by decide

/-- Helper: after `61 j` epochs from the ready time, at least `min j (k - 2)` robots are placed. -/
theorem ct_block
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (hU : ∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b)
    (t₀ : ℕ) (hR : Arranged.ArrangedReady r a b t₀) :
    ∀ j T, r.EpochsOn d.crashedᶜ (61 * j) t₀ T →
      ∃ t, t₀ ≤ t ∧ t ≤ T ∧ min j (k - 2) ≤ placed r t := by
  intro j
  induction j with
  | zero =>
    intro T hT
    exact ⟨t₀, le_rfl, Place.pl_ep_le r _ 0 t₀ T hT, by simp⟩
  | succ j ih =>
    intro T hT
    have hT' : r.EpochsOn d.crashedᶜ (61 * j + 61) t₀ T := by
      rwa [show 61 * (j + 1) = 61 * j + 61 by omega] at hT
    obtain ⟨u, hju, h61⟩ := Place.pl_ep_split r _ (61 * j) 61 t₀ T hT'
    obtain ⟨t, ht₀, htu, hpt⟩ := ih u hju
    have hmu := placed_mono r d hadm t u htu
    have ht₀u : t₀ ≤ u := ht₀.trans htu
    have huT := Place.pl_ep_le r _ 61 u T h61
    by_cases hge : k - 2 ≤ placed r u
    · exact ⟨u, ht₀u, huT, by omega⟩
    have hlt : placed r u < k - 2 := by omega
    by_cases hfree : FreeAt r u
    · obtain ⟨t', h1, h2, h3⟩ := Place.place_step k inst hk hinj hfat r d hadm a b hU t₀ hR u
        ht₀u hlt hfree T (h61.mono (by omega))
      exact ⟨t', ht₀u.trans h1, h2, by omega⟩
    · have h61' : r.EpochsOn d.crashedᶜ (20 + 41) u T := by simpa using h61
      obtain ⟨v, h20, h41⟩ := Place.pl_ep_split r _ 20 41 u T h61'
      have hvT := Place.pl_ep_le r _ 41 v T h41
      obtain ⟨u', hu1, hu2, hu3⟩ := Expand.expand_step k inst hk hinj hfat r d hadm a b hU t₀ hR
        u ht₀u hlt hfree v h20
      rcases hu3 with hp | hf
      · exact ⟨u', ht₀u.trans hu1, hu2.trans hvT, by omega⟩
      · have hmu' := placed_mono r d hadm u u' hu1
        by_cases hge' : k - 2 ≤ placed r u'
        · exact ⟨u', ht₀u.trans hu1, hu2.trans hvT, by omega⟩
        obtain ⟨t', h1, h2, h3⟩ := Place.place_step k inst hk hinj hfat r d hadm a b hU t₀ hR u'
          (ht₀u.trans hu1) (by omega) hf T (ct_ep_shift r _ 41 u' v T hu2 h41)
        exact ⟨t', (ht₀u.trans hu1).trans h1, h2, by omega⟩

/-- **Every robot placed within `61 k + 20` epochs of the ready time** ([Bhagat2024Fat]
Lemma 3.17). -/
theorem count_all
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (hU : ∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b)
    (t₀ : ℕ) (hR : Arranged.ArrangedReady r a b t₀) :
    ∀ T, r.EpochsOn d.crashedᶜ (61 * k + 20) t₀ T →
      ∃ t, t₀ ≤ t ∧ t ≤ T ∧ ∀ l, l ≠ a → l ≠ b → colAt r t l ∈ vertFam := by
  intro T hT
  obtain ⟨t, ht₀, htT, hpl⟩ := ct_block k inst hk hinj hfat r d hadm a b hU t₀ hR (k - 2) T
    (hT.mono (by omega))
  refine ⟨t, ht₀, htT, ?_⟩
  have hA := arranged_holds k inst hk hinj hfat r d hadm a b hU t₀ hR t ht₀
  have hba : b ≠ a := by
    intro h
    have hd := hA.2.2.2.2.2.1
    rw [h, sub_self, abs_zero] at hd
    norm_num at hd
  intro l hla hlb
  by_contra hl
  have hsub : Finset.univ.filter (fun x => colAt r t x ∈ vertFam) ⊆
      ((Finset.univ.erase a).erase b).erase l := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl; exact hl hx
    · rintro rfl; exact ct_disj _ hx hA.2.2.1
    · rintro rfl; exact ct_disj _ hx hA.2.1
  have hc := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (by simp [hla, hlb]), Finset.card_erase_of_mem (by simp [hba]),
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin] at hc
  have : placed r t = (Finset.univ.filter (fun x => colAt r t x ∈ vertFam)).card := rfl
  omega

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Count
