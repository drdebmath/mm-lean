module

public import MobilityMatters.Survey.Separation.Async.SevenGoodViews
public import MobilityMatters.Survey.Separation.Async.SevenSeenService

@[expose] public section

/-!
# Open starts on the rows end: over, or the followers near their rows (our revised program, seventh revision)

Hub task 7338, after task 7328.  This is about **our** seventh revision (`RevisedSeven.lean`) of the program for
[Flocchini2025Separation], Theorem 2 (pp. 186-189), never about the printed program.  `SevenGoodViews.good_stretch` left three ends for an
`OnRows` start; the third was a stretch of `2 N + 3` epochs in which all views of both leaders are good.  Here that case ends, and the bound is
counted from the frame, without a low follower.

## Results (even `n`, runs from a frame)

* `lead_ray` (item 1): a good view of a leader before the rows are reached is a view of the service, never of the final phase.  The leader is on
  the ray from `(b, Ξ)` to the signal point of one follower `f` of its half and its new target is on the same ray: farther out only while `f` is
  above its row, back only if `f` is on it.  The nearer followers are on their rows.  A follower between `Ξ` and its row is the one that is called.
* `half_serves` (item 1): after four epochs of good views each leader and its target are on such a ray, each follower of the half is on `Ξ`, on
  its row, or between them with the leader at its signal point, and each follower stays or goes down, not below its own row.
* `good_clean` (item 2): so **after four epochs** in which all views of both leaders are good the state is `Clean`, and the start is over.
* `Open.no_home_after`, `no_home_late` (item 3): one epoch after the first homecoming, and later than `2 N + 4` epochs after the frame, there is
  no homecoming in an open start.
* `over_or_close_low` (items 2 and 3): within `(2 n - 3) (2 N + 3)` epochs after a time at which some follower is below `Ξ`, by any distance, the
  start is over or the followers are `Close`.
* `over_or_close` (item 3): the same within `2 N + 4 + (2 n - 3) (2 N + 3)` epochs **from the frame**, and no follower has to be low.
* `rests_or_pending` (item 3, a part): with `SevenRowsNear.rests_from_frame`, counted from the frame: over, or `Rests`, or at some time all
  places are `Close` but a target is not.

## Why

If a final phase is seen the followers are `Close`; so before that a good view is one of the service, and its leader glides on one ray.  In each
epoch each robot looks, so all old targets are replaced: first those of the leaders, then those of the followers, and so once more.

A homecoming needs all followers on `Ξ` and both leaders on their home lines, one of them above `Ξ`.  Up to it no follower was below `Ξ`, as such
a follower never comes back, and that leader was above `Ξ`, so nobody had a good view.  A leader that leaves its home line is then below it or
outside `2/5` for good (`Lost`).  So all times from the first homecoming to a later one are homecomings, and after one epoch of them no old target
is left: the start is over.

## What was checked, and what is assumed

| Statement | Status |
|---|---|
| All statements named above | proved here |
| Even `n` and an admitted run (`Even`), `IsFrame`, `Full` teams, an `OnRows` start | hypotheses, by name, of the last four results |
| `hH`: at time `0` the heights differ by at most `H`; `hN`: `N` steps of `δ / α` cover the height stated there; `hE`: the epochs | hypotheses, by name |
| `hlow`: a follower below `Ξ` at the time `s` | hypothesis of `over_or_close_low` only |
| The two leaders (`Duo`), `Stretch` of both, and that all their views in it are good | hypotheses of `good_clean`; `half_serves` for one leader |
| `SevenRowsNear.Reads` (only `Ξ` can be read; it follows from `Fixed`), no `Close` | hypotheses of `lead_ray`; `Stretch` and `Open` contain them (`open_of`) |
| The third case of `rests_or_pending` (places `Close`, a target not) does not occur, or ends | not proved |
| `Over` alone, from `Close` or from `Rests` | not treated |
| Starts that are not `OnRows` for any `Ξ`; teams that are not `Full`; odd `n` | not treated |

An exact search came first, with a scheduler that refuses bad views, for `n = 6, 8` with two colours and `n = 8` with three (these teams are not
`Full`).  Idle `OnRows` starts and states reached from them (about 33000 stretches): no stretch of good views lasted one full epoch.  With old
targets planted by hand (13490 stretches, not shown to be reached): 203 lasted one epoch, none longer.  Without a low follower, 330027 idle
starts: all over within 6 epochs, at most one homecoming each.  The control, the false homecomings of #7160, was found.  The theorems do not use
the search.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program), of which this is a revision.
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

namespace SevenGoodForever

open Settle (Cells le_mix mix_le)
open SevenReturns (offs_mix)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts part_fst part_snd Looking)
open SevenMixed (Turn Snd Duo)
open SevenCalls (Even)
open SevenRowGroups (colOf Fol Close Shows fol_iff at_col on_col sig_shift col_inj dist_inj shows_gate foll_far fol_of sg sg_point quiet_ray
  offs_base ne_zero)
open SevenCalledBack (duo_of)
open SevenRowsNear (Reads OnRows foll_of row_low aims_start)
open SevenRowsReach (fixed_at)
open SevenSeenInside (seenBy)
open SevenSeenService (serve_of lead_look serve_notLow)
open SevenGoodViews (Half away cross cross_far cross_swap cross_self cross_ray close_of_pattern close_of_final near_mix Stretch GoodLook BadLook)

/-! ## One *Look* in a stretch of good views -/

section looks

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {col : Fin n → Fin m} {σ b Ξ ρ τ : ℝ} {i p f g : Fin n}
  {Q : GridView m} {s z : ℝ × ℝ} {a : Fin m}

/-- **One *Look* of a follower before the rows are reached**: it stays; or its leader stands at a signal point of the follower and calls it down;
or both leaders are exactly on their base columns, and the follower is near a row that is not its own and stays near it. -/
theorem foll_three (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (hA : Reads e col Ξ x) (hK : ¬ Close e col Ξ x) (hi : Fol e i)
    (hW : ¬ ∃ h, WaitX x h) (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s) :
    s.2 + (x i).2 = (x i).2 ∨
      (∃ b l k, Leads x b l ∧ Own b (colOf e i) ∧ (1 ≤ k ∧ k ≤ (palette col).card) ∧
        x l = sig n (palette col).card b Ξ (colOf e i) k ∧ s.2 + (x i).2 = row Ξ k ∧ row Ξ k ≤ (x i).2) ∨
      (∀ b l, Leads x b l → (x l).1 = b) ∧
        ∃ k, k ≠ rk (palette col) (col i) ∧ |(x i).2 - row Ξ k| ≤ 1 / 4 ∧ |s.2 + (x i).2 - row Ξ k| ≤ 1 / 4 := by
  have hv := view_pts hQ
  have hu : Inner n (x i).1 := (fol_iff hn hc).1 hi
  have eu := at_col hn hc hi
  have stay : s = ((x i).1, 0) → s.2 + (x i).2 = (x i).2 := fun h => by rw [h]; exact zero_add _
  rcases hs with ⟨-, H, -, ⟨-, h⟩ | ⟨h, -⟩⟩ | ⟨-, ⟨-, h, hW', -⟩ | ⟨-, ⟨-, hs⟩ | ⟨h, -⟩⟩⟩
  · exact .inl (stay h)
  · exact absurd hu h
  · exact absurd ⟨_, (waitAt_iff hv).1 hW'⟩ hW
  swap
  · exact absurd hu h
  rcases hs with ⟨hg, ht⟩ | ⟨-, h⟩
  swap
  · exact .inl (stay h)
  obtain ⟨S, hV, hS⟩ := shows_gate hQ hg
  have hT : tidy n Q = Q := tidy_eq fun q hq b hb hw => by
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    obtain ⟨c, hcS, -⟩ := hV.all j
    exact (hS.1 b hb _ hcS hw).1
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ⟨-, b, hb, q, hqQ, hnq, X, k, ⟨hs1, k1, k2, ho, -, hgood⟩, hk0, -, h⟩ | ⟨-, h⟩⟩ |
    ⟨-, ⟨-, h⟩ | ⟨hno, ⟨-, c, hcK, X, hRd, hRp⟩ | ⟨-, h⟩⟩⟩
  · obtain ⟨l, -, rfl⟩ := (hQ q).1 hqQ
    have hs2 : ((x l).1, (x l).2 - (x i).2) = sig n (palette col).card b X (x i).1 k := hs1
    have hp := SevenRowGroups.sig_point (Ξ := X) hn hodd hb (on_col i) (by rw [← eu]; exact ho) (foll_far hi hb) k1 k2
    rw [← eu] at hp
    obtain rfl : X = Ξ - (x i).2 := hA.own hb (fun _ => ⟨l, ⟨hb, wide_of_near hnq⟩, by
      have h1 : (x l).1 = (sig n (palette col).card b X (x i).1 k).1 := (Prod.mk.inj hs2).1
      have h2 : (x l).2 - (x i).2 = (sig n (palette col).card b X (x i).1 k).2 := congrArg Prod.snd hs2
      rw [h1, h2]; exact ⟨hp.1, hp.2.2.1, hp.2.1⟩⟩) fun g hgi hg _ h2 =>
      hgood _ (hQ.mem hgi) (foll_of hn hc hg) h2 fun h => hgi (by
        have h : (x g).1 = (x i).1 := (Prod.mk.inj h).1
        rw [at_col hn hc hg, eu] at h
        exact col_inj h)
    have ho : Own b (x i).1 := ho
    have hs1 : ((x l).1, (x l).2 - (x i).2) = sig n (palette col).card b (Ξ - (x i).2) (x i).1 k := hs1
    rw [eu] at ho hs1
    rw [sig_shift] at hs1
    have hr : row (Ξ - (x i).2) k + (x i).2 = row Ξ k := by unfold row; ring
    refine .inr (.inl ⟨b, l, k, ⟨hb, wide_of_near hnq⟩, ho, ⟨k1, k2⟩, Prod.ext (Prod.mk.inj hs1).1 ?_, by rw [h]; exact hr, by linarith⟩)
    have h : (x l).2 - (x i).2 = (sig n (palette col).card b Ξ (colOf e i) k).2 - (x i).2 := congrArg Prod.snd hs1
    linarith
  · exact .inl (stay h)
  · exact .inl (stay h)
  · have base : ∀ b l, Leads x b l → (x l).1 = b := fun b l hl => by
      by_contra hne
      exact hno ⟨b, hl.1, _, hQ.mem fun e' => hu b hl.1 (e' ▸ hl.2), hl.2, hne⟩
    obtain rfl := hA.pattern (fun g hgi => Finset.mem_insert_of_mem (hQ.mem hgi)) hRd.1
    have hci : c ≠ col i := by
      rintro rfl
      refine hK (close_of_pattern hn hc (fun f hf => ?_) hRd.1)
      by_cases hfi : f = i
      · subst hfi; rw [sub_self]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hQ.mem hfi)
    have h1 : |0 - row (Ξ - (x i).2) (rk (palette col) c)| ≤ 1 / 4 := (hRd.1.1.2.1 _ (Finset.mem_insert_self _ _) hu.foll).1
    have hr : row (Ξ - (x i).2) (rk (palette col) c) = row Ξ (rk (palette col) c) - (x i).2 := by unfold row; ring
    have fin := fun (h : |s.2 + (x i).2 - row Ξ (rk (palette col) c)| ≤ 1 / 4) =>
      (⟨base, rk (palette col) c, fun h' => hci (rk_inj hcK (mem_palette col i) h'), by rw [hr] at h1; convert h1 using 2; ring, h⟩ :
        (∀ b l, Leads x b l → (x l).1 = b) ∧
          ∃ k, k ≠ rk (palette col) (col i) ∧ |(x i).2 - row Ξ k| ≤ 1 / 4 ∧ |s.2 + (x i).2 - row Ξ k| ≤ 1 / 4)
    rcases hRp with ⟨-, h⟩ | ⟨-, ⟨-, ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩ | ⟨-, h⟩⟩ | ⟨-, h⟩⟩
    · exact .inl (stay h)
    · refine .inr (.inr (fin ?_))
      rw [h, hr, abs_le]
      simp only
      constructor <;> linarith
    · refine .inr (.inr (fin ?_))
      rw [h, hr, abs_le]
      simp only
      constructor <;> linarith
    · exact .inl (stay h)
    · refine .inr (.inr (fin ?_))
      rw [h, hr, abs_le]
      simp only
      constructor <;> linarith
  · exact .inl (stay h)

/-- What a leader sees, whatever own colour it takes. -/
theorem shows_seen : Shows col x p 0 (seenBy col x p a) := by
  refine ⟨fun q hq => ?_, fun j => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨j, by simp only [sub_zero], fun _ h => ite_eq_right h⟩
  · refine ⟨if j = p then a else col j, ?_, fun _ h => ite_eq_right h⟩
    simp only [sub_zero]
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩

/-- **Before the rows are reached no leader sees a final phase.** -/
theorem no_final (hn : 5 ≤ n) (hc : Cells x e) (hA : Reads e col Ξ x) (hK : ¬ Close e col Ξ x) (hl : Leads x b p) {X : ℝ}
    (h : InFinal n (palette col) (seenBy col x p a) X) : False := by
  obtain rfl := hA.xi shows_seen (.inr h)
  exact hK (close_of_final hn hc hl shows_seen h)

theorem signal_sg (hn : 5 ≤ n) (hc : Cells x e) (hf : Fol e f) : signalFor col x b Ξ f = sg e col b Ξ f := by
  unfold signalFor sg; rw [at_col hn hc hf]

/-- **One good view of a leader before the rows are reached is a view of the service.**  Every follower of its half is on `Ξ`, on its row, or
between them, and then the leader stands at its signal point.  The leader is on the ray of one follower `f` and stays on it: outwards only while
`f` is above its row, inwards only if `f` is on it; and the nearer followers are on their rows. -/
theorem lead_ray (hn : 5 ≤ n) (hc : Cells x e) (h2 : ∃ i j, col i ≠ col j) (h3 : ∀ i, ∃ j, j ≠ i ∧ col j = col i)
    (hA : Reads e col Ξ x) (hK : ¬ Close e col Ξ x) (hl : Leads x b p) (hG : Snd col x p) (hT : Turn col x p ρ z) :
    Team x col e ∧
    (∀ g, Half e b g → (x g).2 = Ξ ∨ (x g).2 = rowOf col Ξ g ∨
      ((rowOf col Ξ g < (x g).2 ∧ (x g).2 < Ξ) ∧ x p = sg e col b Ξ g)) ∧
    ∃ f σ σ', Half e b f ∧ (0 ≤ σ ∧ σ ≤ 1) ∧ (0 ≤ σ' ∧ σ' ≤ 1) ∧ x p = partWay (b, Ξ) (sg e col b Ξ f) σ ∧
      z = partWay (b, Ξ) (sg e col b Ξ f) σ' ∧ (σ < σ' → rowOf col Ξ f < (x f).2) ∧ (σ' < σ → (x f).2 ≤ rowOf col Ξ f) ∧
      (0 < σ ∨ 0 < σ' → ∀ g, Half e b g → away e b g < away e b f → (x g).2 ≤ rowOf col Ξ g) := by
  obtain ⟨a, -, hS⟩ := hG
  have near : ∀ β q, Leads x β q → Near (x q).1 β := fun β q hq => by
    obtain ⟨c, h, -⟩ := (shows_seen (x := x) (col := col) (p := p) (a := a)).all q
    exact (hS.1 β hq.1 _ h hq.2).1
  have hTm : Team x col e := ⟨hn, fun j => by
    rcases hc j with ⟨hb, hw⟩ | h
    · exact .inl ⟨hb, near _ j ⟨hb, hw⟩⟩
    · exact .inr h, h2, h3⟩
  have hno : ¬ ∃ a ∈ palette col, ∃ X, InFinal n (palette col) (seenBy col x p a) X := fun ⟨_, _, _, h⟩ => no_final hn hc hA hK hl h
  obtain ⟨X, hX⟩ := hS.2
  have hI : InService n (palette col) (seenBy col x p a) X := hX.resolve_right fun h => no_final hn hc hA hK hl h
  obtain rfl : X = Ξ := by rw [hA.xi shows_seen (.inl hI), sub_zero]
  obtain ⟨S, O⟩ := serve_of hTm hl hI
  obtain ⟨S', O'⟩ := lead_look hTm hl hT hI hno
  have fo : ∀ {f}, Half e b f → Foll n (x f).1 ∧ Own b (x f).1 := fun {f} hf => ⟨foll_of hn hc hf.1, by rw [at_col hn hc hf.1]; exact hf.2⟩
  have pl : ∀ g, Half e b g → (x g).2 = X ∨ (x g).2 = rowOf col X g ∨
      ((rowOf col X g < (x g).2 ∧ (x g).2 < X) ∧ x p = sg e col b X g) := fun g hg => by
    rcases (S.foll g (fo hg).1).2 with ⟨-, h | h⟩ | ⟨h1, -, h2, β, q, hq, ho, h3, -⟩
    · exact .inl h
    · exact .inr (.inl h)
    · rcases eq_or_lt_of_le h2 with h2 | h2
      · exact .inl h2
      rcases eq_or_lt_of_le h1 with h1 | h1
      · exact .inr (.inl h1.symm)
      rw [at_col hn hc hg.1] at ho
      obtain rfl := own_unique hq.1 hl.1 (on_col g) ho hg.2
      obtain rfl := Settle.lead_one hn hc hq hl
      exact .inr (.inr ⟨⟨h1, h2⟩, by rw [h3, signal_sg hn hc hg.1]⟩)
  refine ⟨hTm, pl, ?_⟩
  obtain ⟨f, hf, ho, σ, σ', s0, s1, s0', s1', e1, e2, c1, c2⟩ := S'.lead b p hl
  rw [Function.update_self] at e2
  have hF : Fol e f := by
    refine (fol_iff hn hc).2 ((Settle.inner_or hn hc f).resolve_right ?_)
    rintro ⟨β, h⟩
    exact hTm.not_foll h hf
  have hH : Half e b f := ⟨hF, by rw [← at_col hn hc hF]; exact ho⟩
  have clear : 0 < σ ∨ 0 < σ' → ∀ g, Half e b g → away e b g < away e b f → (x g).2 ≤ rowOf col X g := fun h g hg hlt => by
    have hC : Clear col x b X f := by
      rcases h with h | h
      · exact (O b p hl).1 f hf ho σ h s1 e1
      · have := (O' b p hl).2
        rw [Function.update_self] at this
        exact this f hf ho σ' h s1' e2
    exact (hC g (fo hg).1 (fo hg).2 (by rw [at_col hn hc hg.1, at_col hn hc hF]; exact hlt)).le
  rw [signal_sg hn hc hF] at e1 e2
  refine ⟨f, σ, σ', hH, ⟨s0, s1⟩, ⟨s0', s1'⟩, e1, e2, fun h => ?_, fun h => (c2 h).le, clear⟩
  rcases pl f hH with h' | h' | h'
  · have := row_low (col := col) (Ξ := X) f
    rw [h']; linarith
  · exact absurd h' (c1 h)
  · exact h'.1.1

/-- **The end of a ray belongs to one follower.** -/
theorem ray_end (hn : 5 ≤ n) (hodd : ¬ Odd n) (hb : Base n b) (hf : Half e b f) (hg : Half e b g) (t0 : 0 ≤ τ) (t1 : τ ≤ 1)
    (h : partWay (b, Ξ) (sg e col b Ξ f) τ = sg e col b Ξ g) : τ = 1 ∧ f = g := by
  have hb0 := ne_zero hn hodd hb
  have h1 := (quiet_ray (col := col) (Ξ := Ξ) hn hodd hb hf.1 hf.2 t0 t1).2
  rw [h, (sg_point (col := col) (Ξ := Ξ) hn hodd hb hg.1 hg.2).2.2.2] at h1
  have e1 : τ = 1 := by nlinarith
  refine ⟨e1, ?_⟩
  have h2 : cross e col b Ξ g (sg e col b Ξ f) = 0 := by
    have := cross_ray (e := e) (col := col) (Ξ := Ξ) (f := g) (g := f) hb0 τ
    rw [h, cross_self, e1, one_mul] at this
    exact this.symm
  have h3 : cross e col b Ξ f (sg e col b Ξ g) = 0 := by rw [cross_swap, h2, neg_zero]
  refine dist_inj (e := e) hn hodd hb (le_antisymm (not_lt.1 fun h4 => ?_) (not_lt.1 fun h4 => ?_))
  · have := cross_far (col := col) (Ξ := Ξ) hn hodd hb hg hf h4
    linarith
  · have := cross_far (col := col) (Ξ := Ξ) hn hodd hb hf hg h4
    linarith

/-- A place near a row that is not the own one is neither on `Ξ` nor on the own row, and above the own row it stays so. -/
theorem near_wrong {h h' : ℝ} {k : ℕ} (hk : k ≠ rk (palette col) (col g)) (h1 : |h - row Ξ k| ≤ 1 / 4) (h2 : |h' - row Ξ k| ≤ 1 / 4) :
    h ≠ Ξ ∧ h ≠ rowOf col Ξ g ∧ (rowOf col Ξ g < h → rowOf col Ξ g < h' ∧ h' < Ξ) := by
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨a3, a4⟩ := abs_le.1 h2
  unfold rowOf
  unfold row at *
  rcases lt_or_gt_of_ne hk with h | h
  · have : (k : ℝ) + 1 ≤ rk (palette col) (col g) := by exact_mod_cast h
    exact ⟨by intro h; linarith, by intro h; linarith, fun _ => ⟨by linarith, by linarith⟩⟩
  · have : (rk (palette col) (col g) : ℝ) + 1 ≤ k := by exact_mod_cast h
    exact ⟨by intro h; linarith, by intro h; linarith, fun _ => by exfalso; linarith⟩

end looks

/-! ## A half in a stretch of good views -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {Ξ H : ℝ}
  {b b' : ℝ} {l l' : Fin w.1.n} {s t T : ℕ} {P J : Prop} {g : Fin w.1.n}

/-- **The leader is on the ray of one follower `f`**, place and target; if `P` holds, it goes outwards only while `f` is above its row; it goes
inwards only if `f` is not above it; and off the base the nearer followers are not above their rows. -/
def Leg (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (Ξ b : ℝ) (l : Fin w.1.n) (P : Prop) (t : ℕ) : Prop :=
  ∃ f σ σ', Half e b f ∧ (0 ≤ σ ∧ σ ≤ 1) ∧ (0 ≤ σ' ∧ σ' ≤ 1) ∧
    placesAt r α c t l = partWay (b, Ξ) (sg e w.1.col b Ξ f) σ ∧ aimsAt r α c t l = partWay (b, Ξ) (sg e w.1.col b Ξ f) σ' ∧
    (P → σ < σ' → rowOf w.1.col Ξ f < (placesAt r α c t f).2) ∧ (σ' < σ → (placesAt r α c t f).2 ≤ rowOf w.1.col Ξ f) ∧
    (0 < σ ∨ 0 < σ' → ∀ g, Half e b g → away e b g < away e b f → (placesAt r α c t g).2 ≤ rowOf w.1.col Ξ g)

/-- The leader rests at the signal point of `g`. -/
def Holds (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (Ξ b : ℝ) (l g : Fin w.1.n) (t : ℕ) : Prop :=
  placesAt r α c t l = sg e w.1.col b Ξ g ∧ aimsAt r α c t l = sg e w.1.col b Ξ g

/-- **What the target of the follower `g` can be**: it rests; or it goes down to its row and the leader holds its signal; or, if `J` holds, it is
near a row that is not its own. -/
def Kind (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (Ξ b : ℝ) (l : Fin w.1.n) (J : Prop) (t : ℕ)
    (g : Fin w.1.n) : Prop :=
  (aimsAt r α c t g).2 = (placesAt r α c t g).2 ∨
  ((rowOf w.1.col Ξ g ≤ (aimsAt r α c t g).2 ∧ (aimsAt r α c t g).2 ≤ (placesAt r α c t g).2) ∧ Holds r α c e Ξ b l g t) ∨
  (J ∧ ∃ k, k ≠ rk (palette w.1.col) (w.1.col g) ∧ |(placesAt r α c t g).2 - row Ξ k| ≤ 1 / 4 ∧ |(aimsAt r α c t g).2 - row Ξ k| ≤ 1 / 4)

/-- **The places of the followers of a half are those of the service.** -/
def Spots (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (Ξ b : ℝ) (l : Fin w.1.n) (t : ℕ) : Prop :=
  ∀ g, Half e b g → (placesAt r α c t g).2 = Ξ ∨ (placesAt r α c t g).2 = rowOf w.1.col Ξ g ∨
    ((rowOf w.1.col Ξ g < (placesAt r α c t g).2 ∧ (placesAt r α c t g).2 < Ξ) ∧ Holds r α c e Ξ b l g t)

/-- Without a *Look* a robot goes on. -/
theorem glide (D : Even r α c e) {i : Fin w.1.n} (h : ¬ r.Looks t i) : ∃ β, (0 ≤ β ∧ β ≤ 1) ∧
    placesAt r α c (t + 1) i = partWay (placesAt r α c t i) (aimsAt r α c t i) β ∧ aimsAt r α c (t + 1) i = aimsAt r α c t i := by
  have h' : aimsAt r α c (t + 1) i = aimsAt r α c t i := by
    have : aimAt r (t + 1) i = aimAt r t i := by_contra fun h' => h (SevenMixed.looks_of_change D.adm h')
    unfold aimsAt shape
    rw [this]
  rcases D.event t i with ⟨β, b0, b1, e1, -⟩ | hL
  · exact ⟨β, ⟨b0, b1⟩, e1, h'⟩
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_, h'⟩
    rw [hL.1]; exact (SevenRowGroups.part_zero).symm

theorem looking (D : Even r α c e) {i : Fin w.1.n} (h : r.Looks t i) : Looking r α c t i :=
  (SevenOver.unit_event D.pos D.adm D.n5 D.two (D.stay t).framed).2.2 i h

theorem part_same {p : ℝ × ℝ} {β : ℝ} : partWay p p β = p :=
  Prod.ext (by rw [part_fst]; ring) (by rw [part_snd]; ring)

theorem mix_eq {β p q : ℝ} (h : q = p) : p + β * (q - p) = p := by rw [h]; ring

section half

variable (O : Stretch r α c e Ξ b l s T)

include O

theorem not_lead (hg : Fol e g) : g ≠ l := fun h => by
  rw [h] at hg
  exact (fol_iff O.even.n5 (O.even.cells 0)).1 hg b (O.lead 0).1 (O.lead 0).2

/-- **A good view of the leader.** -/
theorem lead_leg (h2 : t < T) (h : GoodLook r α c t l) : placesAt r α c (t + 1) = placesAt r α c t ∧
    Team (placesAt r α c t) w.1.col e ∧ Spots r α c e Ξ b l t ∧ Leg r α c e Ξ b l True (t + 1) := by
  obtain ⟨b₁, l₁, DD⟩ := duo_of O.even (O.lead 0)
  obtain ⟨e2, e1, hT⟩ := DD.look h.1
  have e1 : placesAt r α c (t + 1) = placesAt r α c t := e1
  have e2 : aimsAt r α c t l = placesAt r α c t l := e2
  obtain ⟨a1, a2, f, σ, σ', a3, a4, a5, a6, a7, a8, a9, a10⟩ := lead_ray O.even.n5 (O.even.cells t) O.even.two w.2.2.2 (O.fix t h2.le)
    (O.noClose t h2.le) (O.lead t) h.2 hT
  refine ⟨e1, a1, fun g hg => (a2 g hg).imp_right (Or.imp_right fun h => ⟨h.1, h.2, e2.trans h.2⟩), f, σ, σ', a3, a4, a5, ?_, a7, ?_, ?_, ?_⟩
  · rw [e1]; exact a6
  · rw [e1]; exact fun _ => a8
  · rw [e1]; exact a9
  · rw [e1]; exact a10

/-- A leader on its leg that is at the signal point of `g` stays there, or `g` is not above its row. -/
theorem holds_or (hg : Half e b g) (L : Leg r α c e Ξ b l P t) (h : placesAt r α c t l = sg e w.1.col b Ξ g) :
    Holds r α c e Ξ b l g t ∨ (placesAt r α c t g).2 ≤ rowOf w.1.col Ξ g := by
  obtain ⟨f, σ, σ', hf, ⟨s0, s1⟩, ⟨s0', s1'⟩, e1, e2, -, c2, -⟩ := L
  obtain ⟨rfl, rfl⟩ := ray_end O.even.n5 O.even.even O.base hf hg s0 s1 (e1.symm.trans h)
  rcases eq_or_lt_of_le s1' with h' | h'
  · refine .inl ⟨h, ?_⟩
    rw [e2, h']; exact Prod.ext (by rw [part_fst]; ring) (by rw [part_snd]; ring)
  · exact .inr (c2 h')

theorem kind_look (h2 : t < T) (hg : Half e b g) (h : r.Looks t g) (L : Leg r α c e Ξ b l False t) (hJ : J ∨ Spots r α c e Ξ b l t) :
    Kind r α c e Ξ b l J (t + 1) g := by
  have hn := O.even.n5
  have hb0 := O.even.ne0 O.base
  obtain ⟨e1, e2, e3, Q, σ, d, hQ, hd, β, b0, b1, hz, -⟩ := looking O.even h
  have ez : (aimsAt r α c (t + 1) g).2 = (placesAt r α c t g).2 + β * (d.2 + (placesAt r α c t g).2 - (placesAt r α c t g).2) := by
    rw [hz, part_snd]
  have el := e3 l (not_lead O hg.1).symm
  unfold Kind Holds
  rw [e1, ez, el]
  rcases foll_three hn O.even.even (O.even.cells t) (O.fix t h2.le) (O.noClose t h2.le) hg.1 (O.noWait t h2.le) hQ hd with
    h1 | ⟨b₁, l₁, k, hl, ho, ⟨k1, k2⟩, hx, hr, hle⟩ | ⟨h1, k, k1, h3, h4⟩
  · exact .inl (mix_eq h1)
  · obtain rfl := own_unique hl.1 O.base (on_col g) ho hg.2
    obtain rfl := Settle.lead_one hn (O.even.cells t) hl (O.lead t)
    have hk : k = rk (palette w.1.col) (w.1.col g) := by
      obtain ⟨f, τ, -, hf, ⟨s0, s1⟩, -, x1, -⟩ := L
      refine SevenRowGroups.Quiet.right (Ξ := Ξ) hn O.even.even O.base hg.1 hg.2 k1 k2 ?_
      rw [← hx, x1]
      exact (quiet_ray hn O.even.even O.base hf.1 hf.2 s0 s1).1
    subst hk
    have hr : d.2 + (placesAt r α c t g).2 = rowOf w.1.col Ξ g := hr
    have hle : rowOf w.1.col Ξ g ≤ (placesAt r α c t g).2 := hle
    rw [hr]
    rcases holds_or O hg L hx with h' | h'
    · exact .inr (.inl ⟨⟨le_mix b0 b1 hle le_rfl, mix_le b0 b1 le_rfl hle⟩, h'⟩)
    · exact .inl (mix_eq (le_antisymm hle h'))
  · rcases hJ with hJ | hS
    · exact .inr (.inr ⟨hJ, k, k1, h3, near_mix b0 b1 h3 h4⟩)
    · exfalso
      obtain ⟨n1, n2, -⟩ := near_wrong k1 h3 h3
      rcases hS g hg with h' | h' | ⟨-, h', -⟩
      · exact n1 h'
      · exact n2 h'
      · have h5 := h1 b l (O.lead t)
        have := (sg_point (col := w.1.col) (Ξ := Ξ) hn O.even.even O.base hg.1 hg.2).1
        rw [← h', h5, offs_base hb0] at this
        exact lt_irrefl _ this

variable (hG : ∀ t, s ≤ t → t < T → r.Looks t l → Snd w.1.col (placesAt r α c t) l)

include hG

/-- What the leader holds it holds on, or the follower is not above its row. -/
theorem holds_step (h1 : s ≤ t) (h2 : t < T) (hg : Half e b g) (h : Holds r α c e Ξ b l g t) :
    Holds r α c e Ξ b l g (t + 1) ∨ (placesAt r α c t g).2 ≤ rowOf w.1.col Ξ g := by
  by_cases hk : r.Looks t l
  · obtain ⟨e1, -, -, L⟩ := lead_leg O h2 ⟨hk, hG t h1 h2 hk⟩
    have := holds_or O hg L (by rw [e1]; exact h.1)
    rwa [e1] at this
  · obtain ⟨β, -, e1, e2⟩ := glide O.even hk
    refine .inl ⟨?_, e2.trans h.2⟩
    rw [e1, h.1, h.2, part_same]

theorem kind_step (h1 : s ≤ t) (h2 : t < T) (hg : Half e b g) (L : Leg r α c e Ξ b l False t) (hJ : J ∨ Spots r α c e Ξ b l t)
    (K : Kind r α c e Ξ b l J t g) : Kind r α c e Ξ b l J (t + 1) g := by
  by_cases hk : r.Looks t g
  · exact kind_look O h2 hg hk L hJ
  obtain ⟨β, ⟨b0, b1⟩, e1, e2⟩ := glide O.even hk
  have ex : (placesAt r α c (t + 1) g).2 = (placesAt r α c t g).2 + β * ((aimsAt r α c t g).2 - (placesAt r α c t g).2) := by rw [e1, part_snd]
  rcases K with h | ⟨⟨h3, h4⟩, h⟩ | ⟨h, k, k1, h3, h4⟩
  · left; rw [e2, ex, h]; ring
  · rcases holds_step O hG h1 h2 hg h with h5 | h5
    · refine .inr (.inl ⟨⟨by rw [e2]; exact h3, ?_⟩, h5⟩)
      rw [e2, ex]; exact le_mix b0 b1 h4 le_rfl
    · left
      have h6 : (aimsAt r α c t g).2 = (placesAt r α c t g).2 := by linarith
      rw [e2, ex, h6]; ring
  · refine .inr (.inr ⟨h, k, k1, ?_, by rw [e2]; exact h4⟩)
    rw [ex]; exact near_mix b0 b1 h3 h4

theorem spots_step (h1 : s ≤ t) (h2 : t < T) (S : Spots r α c e Ξ b l t) (K : ∀ g, Half e b g → Kind r α c e Ξ b l True t g) :
    Spots r α c e Ξ b l (t + 1) := by
  intro g hg
  have hrow := row_low (col := w.1.col) (Ξ := Ξ) g
  have keep : placesAt r α c (t + 1) g = placesAt r α c t g → (placesAt r α c (t + 1) g).2 = Ξ ∨
      (placesAt r α c (t + 1) g).2 = rowOf w.1.col Ξ g ∨ ((rowOf w.1.col Ξ g < (placesAt r α c (t + 1) g).2 ∧
        (placesAt r α c (t + 1) g).2 < Ξ) ∧ Holds r α c e Ξ b l g (t + 1)) := fun h => by
    rw [h]
    rcases S g hg with h | h | ⟨h, h'⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨h, (holds_step O hG h1 h2 hg h').resolve_right (not_le.2 h.1)⟩)
  by_cases hk : r.Looks t g
  · exact keep (by rw [(looking O.even hk).1])
  obtain ⟨β, ⟨b0, b1⟩, e1, e2⟩ := glide O.even hk
  have ex : (placesAt r α c (t + 1) g).2 = (placesAt r α c t g).2 + β * ((aimsAt r α c t g).2 - (placesAt r α c t g).2) := by rw [e1, part_snd]
  have hle : (placesAt r α c t g).2 ≤ Ξ := by
    rcases S g hg with h | h | ⟨h, -⟩ <;> linarith
  rcases K g hg with h | ⟨⟨h3, h4⟩, h⟩ | ⟨-, k, k1, h3, h4⟩
  · refine keep ?_
    rw [e1]
    refine Prod.ext ?_ (by rw [part_snd]; exact mix_eq h)
    rw [← e1, at_col O.even.n5 (O.even.cells _) hg.1, at_col O.even.n5 (O.even.cells _) hg.1]
  · have k1 : rowOf w.1.col Ξ g ≤ (placesAt r α c (t + 1) g).2 := by rw [ex]; exact le_mix b0 b1 (h3.trans h4) h3
    have k2 : (placesAt r α c (t + 1) g).2 ≤ (placesAt r α c t g).2 := by rw [ex]; exact mix_le b0 b1 le_rfl h4
    rcases eq_or_lt_of_le k1 with k1 | k1
    · exact .inr (.inl k1.symm)
    rcases eq_or_lt_of_le (k2.trans hle) with k3 | k3
    · exact .inl k3
    · exact .inr (.inr ⟨⟨k1, k3⟩, (holds_step O hG h1 h2 hg h).resolve_right (not_le.2 (k1.trans_le k2))⟩)
  · obtain ⟨n1, n2, n3⟩ := near_wrong k1 h3 (near_mix b0 b1 h3 h4)
    rcases S g hg with h | h | ⟨h, h'⟩
    · exact absurd h n1
    · exact absurd h n2
    · refine .inr (.inr ⟨by rw [ex]; exact n3 h.1, (holds_step O hG h1 h2 hg h').resolve_right (not_le.2 h.1)⟩)

theorem leg_step (h1 : s ≤ t) (h2 : t < T) (L : Leg r α c e Ξ b l P t) (K : P → ∀ g, Half e b g → Kind r α c e Ξ b l True t g) :
    Leg r α c e Ξ b l P (t + 1) := by
  by_cases hk : r.Looks t l
  · obtain ⟨-, -, -, f, σ, σ', a1, a2, a3, a4, a5, a6, a7⟩ := lead_leg O h2 ⟨hk, hG t h1 h2 hk⟩
    exact ⟨f, σ, σ', a1, a2, a3, a4, a5, fun _ => a6 trivial, a7⟩
  obtain ⟨β, ⟨b0, b1⟩, e1, e2⟩ := glide O.even hk
  obtain ⟨f, σ, σ', a1, ⟨s0, s1⟩, ⟨s0', s1'⟩, a4, a5, a6, a7, a8⟩ := L
  refine ⟨f, σ + β * (σ' - σ), σ', a1, ⟨le_mix b0 b1 s0 s0', mix_le b0 b1 s1 s1'⟩, ⟨s0', s1'⟩, ?_, e2.trans a5, fun hP h => ?_, fun h => ?_,
    fun h g hg hlt => O.low_step h2 hg.1 (a8 ?_ g hg hlt)⟩
  · rw [e1, a4, a5]
    exact Prod.ext (by simp only [part_fst]; ring) (by simp only [part_snd]; ring)
  · have hlt : σ < σ' := by
      by_contra hno
      have := le_mix b0 b1 (not_lt.1 hno) le_rfl
      linarith
    have h3 := a6 hP hlt
    by_cases hf : r.Looks t f
    · rw [(looking O.even hf).1]; exact h3
    obtain ⟨γ, ⟨c0, c1⟩, e3, e4⟩ := glide O.even hf
    rw [e3, part_snd]
    rcases K hP f a1 with h' | ⟨-, h', -⟩ | ⟨-, k, k1, h4, h5⟩
    · rw [mix_eq h']; exact h3
    · have := (ray_end O.even.n5 O.even.even O.base a1 a1 s0 s1 (a4.symm.trans h')).1
      linarith
    · exact ((near_wrong k1 h4 (near_mix c0 c1 h4 h5)).2.2 h3).1
  · refine O.low_step h2 a1.1 (a7 ?_)
    by_contra hno
    have := mix_le b0 b1 (not_lt.1 hno) le_rfl
    linarith
  · rcases h with h | h
    · by_contra hno
      rw [not_or] at hno
      have := mix_le b0 b1 (not_lt.1 hno.1) (not_lt.1 hno.2)
      linarith
    · exact .inr h

/-- **Four epochs of good views** bring a half into the service, places and targets. -/
theorem half_serves (hE : r.EpochsBetween 4 s T) : Leg r α c e Ξ b l True T ∧ Spots r α c e Ξ b l T ∧
    ∀ g, Half e b g → Kind r α c e Ξ b l False T g := by
  obtain ⟨m₁, E1, hE, -⟩ := SevenSeenService.Sys.split_epoch hE
  obtain ⟨m₂, E2, hE, -⟩ := SevenSeenService.Sys.split_epoch hE
  obtain ⟨m₃, E3, hE, -⟩ := SevenSeenService.Sys.split_epoch hE
  obtain ⟨m₄, E4, -, hm⟩ := SevenSeenService.Sys.split_epoch hE
  obtain ⟨u, u1, u2, u3⟩ := SevenSeenService.Sys.look_in E1 l
  have q1 := E1.1
  have q2 := E2.1
  have q3 := E3.1
  have q4 := E4.1
  have A : ∀ t, u + 1 ≤ t → t ≤ T → Leg r α c e Ξ b l False t := fun t ht => by
    induction t, ht using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨-, -, -, f, σ, σ', a1, a2, a3, a4, a5, a6, a7⟩ := lead_leg O (by omega) ⟨u3, hG u u1 (by omega) u3⟩
      exact ⟨f, σ, σ', a1, a2, a3, a4, a5, fun h => h.elim, a7⟩
    | succ t ht ih => exact fun h => leg_step O hG (by omega) (by omega) (ih (by omega)) fun h => h.elim
  have B : ∀ g, Half e b g → ∀ t, m₂ ≤ t → t ≤ T → Kind r α c e Ξ b l True t g := fun g hg => by
    obtain ⟨v, v1, v2, v3⟩ := SevenSeenService.Sys.look_in E2 g
    have : ∀ t, v + 1 ≤ t → t ≤ T → Kind r α c e Ξ b l True t g := fun t ht => by
      induction t, ht using Nat.le_induction with
      | base => exact fun _ => kind_look O (by omega) hg v3 (A v (by omega) (by omega)) (.inl trivial)
      | succ t ht ih =>
        exact fun h => kind_step O hG (by omega) (by omega) hg (A t (by omega) (by omega)) (.inl trivial) (ih (by omega))
    exact fun t h1 h2 => this t (by omega) h2
  obtain ⟨v, v1, v2, v3⟩ := SevenSeenService.Sys.look_in E3 l
  obtain ⟨-, -, S, L⟩ := lead_leg O (by omega) ⟨v3, hG v (by omega) (by omega) v3⟩
  have C : ∀ t, v ≤ t → t ≤ T → Spots r α c e Ξ b l t := fun t ht => by
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => S
    | succ t ht ih => exact fun h => spots_step O hG (by omega) (by omega) (ih (by omega)) fun g hg => B g hg t (by omega) (by omega)
  have A' : ∀ t, v + 1 ≤ t → t ≤ T → Leg r α c e Ξ b l True t := fun t ht => by
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => L
    | succ t ht ih => exact fun h => leg_step O hG (by omega) (by omega) (ih (by omega)) fun _ g hg => B g hg t (by omega) (by omega)
  refine ⟨A' T (by omega) le_rfl, C T (by omega) le_rfl, fun g hg => ?_⟩
  obtain ⟨a, a1, a2, a3⟩ := SevenSeenService.Sys.look_in E4 g
  have : ∀ t, a + 1 ≤ t → t ≤ T → Kind r α c e Ξ b l False t g := fun t ht => by
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => kind_look O (by omega) hg a3 (A a (by omega) (by omega)) (.inr (C a (by omega) (by omega)))
    | succ t ht ih =>
      exact fun h => kind_step O hG (by omega) (by omega) hg (A t (by omega) (by omega)) (.inr (C t (by omega) (by omega))) (ih (by omega))
  exact this T (by omega) le_rfl

end half

theorem leg_near (O : Stretch r α c e Ξ b l s T) (L : Leg r α c e Ξ b l P t) : Near (placesAt r α c t l).1 b := by
  have hb0 := O.even.ne0 O.base
  obtain ⟨f, σ, -, hf, ⟨s0, s1⟩, -, h, -⟩ := L
  have h1 := (quiet_ray (col := w.1.col) (Ξ := Ξ) O.even.n5 O.even.even O.base hf.1 hf.2 s0 s1).2
  have h2 := (sg_point (col := w.1.col) (Ξ := Ξ) O.even.n5 O.even.even O.base hf.1 hf.2).2.1
  rw [← h] at h1
  have e1 : (offs b (placesAt r α c t l).1) ^ 2 = ((placesAt r α c t l).1 - b) ^ 2 := by
    rw [SevenReturns.offs_end hb0]
    linear_combination ((placesAt r α c t l).1 - b) ^ 2 * SevenReturns.sign_sq hb0
  rw [e1] at h1
  have h3 : ((placesAt r α c t l).1 - b) ^ 2 < (1 / 3) ^ 2 := by
    rcases eq_or_lt_of_le s0 with h0 | h0
    · rw [← h0] at h1
      nlinarith [sq_nonneg (Ξ - (placesAt r α c t l).2)]
    · have h4 : Ξ - (placesAt r α c t l).2 = σ * (Ξ - (sg e w.1.col b Ξ f).2) := by rw [h, part_snd]; ring
      have h5 : 0 < Ξ - (placesAt r α c t l).2 := by rw [h4]; exact mul_pos h0 (by linarith)
      have h6 := pow_pos h5 2
      nlinarith
  exact abs_lt_of_sq_lt_sq h3 (by norm_num)

/-- **The third case of `SevenGoodViews.good_stretch` ends in a clean state.**  In an open stretch in which all views of both leaders are good the
state is clean after four epochs. -/
theorem good_clean (D : Duo r α c e b b' l l') (O : Stretch r α c e Ξ b l s T) (O' : Stretch r α c e Ξ b' l' s T)
    (hG : ∀ t, s ≤ t → t < T → ∀ β j, Leads (placesAt r α c t) β j → r.Looks t j → Snd w.1.col (placesAt r α c t) j)
    (hE : r.EpochsBetween 4 s T) : Clean α c (r.posAt T) (aimAt r T) w.1.col := by
  have hn := O.even.n5
  have hc := O.even.cells T
  obtain ⟨L, S, K⟩ := half_serves O (fun t h1 h2 hl => hG t h1 h2 b l (O.lead t) hl) hE
  obtain ⟨L', S', K'⟩ := half_serves O' (fun t h1 h2 hl => hG t h1 h2 b' l' (O'.lead t) hl) hE
  have third : ∀ {β j}, Leads (placesAt r α c T) β j → (β = b ∧ j = l) ∨ (β = b' ∧ j = l') := fun h => D.third h
  have near : ∀ β j, Leads (placesAt r α c T) β j → Near (placesAt r α c T j).1 β := fun β j hj => by
    rcases third hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact leg_near O L
    · exact leg_near O' L'
  have hT : Team (placesAt r α c T) w.1.col e := ⟨hn, fun j => by
    rcases hc j with ⟨hb, hw⟩ | h
    · exact .inl ⟨hb, near _ j ⟨hb, hw⟩⟩
    · exact .inr h, O.even.two, w.2.2.2⟩
  have hy : ∀ f, Fol e f → (aimsAt r α c T f).1 = (placesAt r α c T f).1 := fun f hf => by
    have hc' : Cells (aimsAt r α c T) e := fun j => ((O.even.stay T).2 j).2
    rw [at_col hn hc' hf, at_col hn hc hf]
  have fol : ∀ {f}, Foll w.1.n (placesAt r α c T f).1 → Fol e f := fun {f} hf => by
    refine (fol_iff hn hc).2 ((Settle.inner_or hn hc f).resolve_right ?_)
    rintro ⟨β, h⟩
    exact hT.not_foll h hf
  -- one half
  have foll : ∀ {β j}, Leads (placesAt r α c T) β j → Spots r α c e Ξ β j T → (∀ g, Half e β g → Kind r α c e Ξ β j False T g) →
      ∀ f, Half e β f → (aimsAt r α c T f = placesAt r α c T f ∧
        ((placesAt r α c T f).2 = Ξ ∨ (placesAt r α c T f).2 = rowOf w.1.col Ξ f)) ∨
      (rowOf w.1.col Ξ f ≤ (aimsAt r α c T f).2 ∧ (aimsAt r α c T f).2 ≤ (placesAt r α c T f).2 ∧ (placesAt r α c T f).2 ≤ Ξ ∧
        ∃ b l, Leads (placesAt r α c T) b l ∧ Own b (placesAt r α c T f).1 ∧
          placesAt r α c T l = signalFor w.1.col (placesAt r α c T) b Ξ f ∧ aimsAt r α c T l = placesAt r α c T l) := fun {β j} hj S K f hf => by
    have hrow := row_low (col := w.1.col) (Ξ := Ξ) f
    have ho : Own β (placesAt r α c T f).1 := by rw [at_col hn hc hf.1]; exact hf.2
    have down : ∀ {y : ℝ}, (aimsAt r α c T f).2 = y → rowOf w.1.col Ξ f ≤ y → y ≤ (placesAt r α c T f).2 → (placesAt r α c T f).2 ≤ Ξ →
        Holds r α c e Ξ β j f T → _ := fun e1 h1 h2 h3 h4 => Or.inr (a := aimsAt r α c T f = placesAt r α c T f ∧
        ((placesAt r α c T f).2 = Ξ ∨ (placesAt r α c T f).2 = rowOf w.1.col Ξ f)) (show rowOf w.1.col Ξ f ≤ (aimsAt r α c T f).2 ∧
          (aimsAt r α c T f).2 ≤ (placesAt r α c T f).2 ∧ (placesAt r α c T f).2 ≤ Ξ ∧
        ∃ b l, Leads (placesAt r α c T) b l ∧ Own b (placesAt r α c T f).1 ∧
          placesAt r α c T l = signalFor w.1.col (placesAt r α c T) b Ξ f ∧ aimsAt r α c T l = placesAt r α c T l from
        ⟨e1 ▸ h1, e1 ▸ h2, h3, β, j, hj, ho, by rw [signal_sg hn hc hf.1]; exact h4.1, h4.2.trans h4.1.symm⟩)
    have top : (placesAt r α c T f).2 ≤ Ξ := by rcases S f hf with h | h | ⟨h, -⟩ <;> linarith
    rcases K f hf with h | ⟨⟨h1, h2⟩, h⟩ | ⟨h, -⟩
    · rcases S f hf with h' | h' | ⟨h1, h2⟩
      · exact .inl ⟨Prod.ext (hy f hf.1) h, .inl h'⟩
      · exact .inl ⟨Prod.ext (hy f hf.1) h, .inr h'⟩
      · exact down h h1.1.le le_rfl top h2
    · exact down rfl h1 h2 top h
    · exact h.elim
  have lead : ∀ {β j}, Leads (placesAt r α c T) β j → Spots r α c e Ξ β j T → Leg r α c e Ξ β j True T →
      (∃ f, Foll w.1.n (placesAt r α c T f).1 ∧ Own β (placesAt r α c T f).1 ∧ ∃ σ σ' : ℝ, 0 ≤ σ ∧ σ ≤ 1 ∧ 0 ≤ σ' ∧ σ' ≤ 1 ∧
        placesAt r α c T j = onWay β Ξ (signalFor w.1.col (placesAt r α c T) β Ξ f) σ ∧
        aimsAt r α c T j = onWay β Ξ (signalFor w.1.col (placesAt r α c T) β Ξ f) σ' ∧
        (σ < σ' → (placesAt r α c T f).2 ≠ rowOf w.1.col Ξ f) ∧ (σ' < σ → (placesAt r α c T f).2 = rowOf w.1.col Ξ f)) ∧
      OrdAt w.1.col (placesAt r α c T) β Ξ (placesAt r α c T j) ∧ OrdAt w.1.col (placesAt r α c T) β Ξ (aimsAt r α c T j) :=
    fun {β j} hj S L => by
    have eq : ∀ g, Half e β g → (placesAt r α c T g).2 ≤ rowOf w.1.col Ξ g → (placesAt r α c T g).2 = rowOf w.1.col Ξ g := fun g hg h => by
      have hrow := row_low (col := w.1.col) (Ξ := Ξ) g
      rcases S g hg with h' | h' | ⟨h', -⟩
      · linarith
      · exact h'
      · linarith
    obtain ⟨f, σ, σ', hf, ⟨s0, s1⟩, ⟨s0', s1'⟩, e1, e2, c1, c2, c3⟩ := L
    have hF := foll_of hn hc hf.1
    have ho : Own β (placesAt r α c T f).1 := by rw [at_col hn hc hf.1]; exact hf.2
    rw [← signal_sg hn hc hf.1] at e1 e2
    have clear : 0 < σ ∨ 0 < σ' → Clear w.1.col (placesAt r α c T) β Ξ f := fun h g hg hgo hlt => by
      have hg' := fol hg
      rw [at_col hn hc hg'] at hgo hlt
      rw [at_col hn hc hf.1] at hlt
      exact eq g ⟨hg', hgo⟩ (c3 h g ⟨hg', hgo⟩ hlt)
    refine ⟨⟨f, hF, ho, σ, σ', s0, s1, s0', s1', e1, e2, fun h => (c1 trivial h).ne', fun h => eq f hf (c2 h)⟩, ?_, ?_⟩
    · rw [e1]; exact ordAt_ray hT hj.1 hF ho s0 s1 fun h => clear (.inl h)
    · rw [e2]; exact ordAt_ray hT hj.1 hF ho s0' s1' fun h => clear (.inr h)
  have P := lead (O.lead T) S L
  have P' := lead (O'.lead T) S' L'
  have hS : Serve w.1.col (placesAt r α c T) (aimsAt r α c T) Ξ := by
    refine ⟨?_, fun f hf => ⟨hy f (fol hf), ?_⟩, fun β j hj => ?_⟩
    · obtain ⟨g, g', -, hne, h1, h2⟩ := O.rich.two O.base l
      exact ⟨g, g', foll_of hn hc h1.1.1, foll_of hn hc h2.1.1, hne⟩
    · by_cases ho : Own b (colOf e f)
      · exact foll (O.lead T) S K f ⟨fol hf, ho⟩
      · refine foll (O'.lead T) S' K' f ⟨fol hf, ?_⟩
        by_contra ho'
        exact D.ne (not_own_one O.base O'.base ho ho')
    · rcases third hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact P.1
      · exact P'.1
  have hO : Ord w.1.col (placesAt r α c T) (aimsAt r α c T) Ξ := fun β j hj => by
    rcases third hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact P.2
    · exact P'.2
  exact (Service.clean_iff hn O.even.two w.2.2.2).2 ⟨(O.even.stay T).framed, near, Ξ, .inl ⟨hS, hO⟩, serve_notLow hT hS⟩


end runs

/-! ## Homecomings end soon after the frame -/

section home

/-- **One *Look* in a homecoming**: a leader goes home, a follower stays. -/
theorem turn_home {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {b ρ : ℝ} {i : Fin n} {z : ℝ × ℝ} (hn : 5 ≤ n)
    (hT : Turn col x i ρ z) (hH : ∃ H, HomeX x H) :
    ∃ H, HomeX x H ∧ (Leads x b i → ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ z = partWay (x i) (b, H) β) ∧ (Inner n (x i).1 → z = x i) := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  rcases hs with ⟨-, H, hH', h⟩ | ⟨hno, -⟩
  · refine ⟨_, (homeAt_iff hA).1 hH', fun hl => ?_, fun hi => ?_⟩
    · rcases h with ⟨hu, -⟩ | ⟨-, b', hb', hw', rfl⟩
      · exact absurd hl.2 (hu b hl.1)
      · obtain rfl := wide_unique hn hb' hl.1 hw' hl.2
        exact ⟨β, b0, b1, hz⟩
    · rcases h with ⟨-, h⟩ | ⟨hu, -⟩
      · rw [hz, h]; exact SevenSpan.way_self (x i) β
      · exact absurd hi hu
  · obtain ⟨H, h⟩ := hH
    exact absurd ⟨H - (x i).2, (homeAt_iff hA).2 (by rwa [sub_add_cancel])⟩ hno

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {Ξ H b b' : ℝ}
  {l l' f g : Fin w.1.n} {s t u T N : ℕ}

/-- **Open up to `T`**: the start is not over, the followers are not `Close`, and they are not above `Ξ`. -/
structure Open (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (Ξ : ℝ) (T : ℕ) : Prop where
  even : Even r α c e
  rich : SevenRowGroups.Varied e w.1.col
  fix : ∀ t ≤ T, Reads e w.1.col Ξ (placesAt r α c t)
  noWait : ∀ t ≤ T, ¬ ∃ h, WaitX (placesAt r α c t) h
  noClose : ∀ t ≤ T, ¬ Close e w.1.col Ξ (placesAt r α c t)
  noOver : ∀ t ≤ T, ¬ Over r α c t
  held : ∀ t ≤ T, ∀ f, Fol e f → (placesAt r α c t f).2 ≤ Ξ ∧
    ((aimsAt r α c t f).2 ≤ (placesAt r α c t f).2 ∨ (aimsAt r α c t f).2 ≤ Ξ - 5 / 4)

theorem open_of (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hF : SevenRowCalm.Full e w.1.col)
    (h0 : OnRows e w.1.col Ξ (placesAt r α c 0)) (hOv : ∀ t ≤ T, ¬ Over r α c t)
    (hK : ∀ t ≤ T, ¬ Close e w.1.col Ξ (placesAt r α c t)) : Open r α c e Ξ T :=
  ⟨D, hF.rich, fun t ht => (fixed_at D hFr hF hOv h0 ht).reads D.n5 (D.cells t), fun _ => SevenRowGroups.no_wait D.pos D.adm D.n5 D.two hFr hOv, hK, hOv, fun t ht f hf => by
    obtain ⟨h1, -, h2⟩ := (SevenRowsNear.states D hFr hF hOv h0 (aims_start D) t ht).1 f hf
    exact ⟨h1.2, h2⟩⟩

namespace Open

variable (O : Open r α c e Ξ T)

include O

/-- A follower below `Ξ` never comes back to `Ξ`. -/
theorem below (hf : Fol e f) (hlow : (placesAt r α c s f).2 < Ξ) (hst : s ≤ t) : t ≤ T → (placesAt r α c t f).2 < Ξ := by
  induction t, hst using Nat.le_induction with
  | base => exact fun _ => hlow
  | succ t ht ih =>
    intro h1
    have h2 := ih (by omega)
    rcases O.even.event t f with ⟨β, b0, b1, e1, -⟩ | hL
    · rw [e1, part_snd]
      refine (mix_le b0 b1 (le_max_left _ (Ξ - 5 / 4)) ?_).trans_lt (max_lt h2 (by linarith))
      exact (O.held t (by omega) f hf).2.elim (fun h => h.trans (le_max_left _ _)) fun h => h.trans (le_max_right _ _)
    · rw [hL.1]; exact h2

/-- Up to a homecoming all followers rest on `Ξ`. -/
theorem level (hH : HomeX (placesAt r α c t) H) (ht : t ≤ T) (hu : u ≤ t) (hf : Fol e f) : (placesAt r α c u f).2 = Ξ := by
  refine le_antisymm (O.held u (hu.trans ht) f hf).1 (not_lt.1 fun h => ?_)
  have h1 := O.below hf h hu ht
  rw [hH.1 f ((fol_iff O.even.n5 (O.even.cells t)).1 hf), (O.fix t ht).home hH] at h1
  exact lt_irrefl _ h1

/-- In sound places no leader is above `Ξ`. -/
theorem good_low (ht : t ≤ T) (hl : Leads (placesAt r α c t) b l) (hG : Snd w.1.col (placesAt r α c t) l) {β : ℝ} {j : Fin w.1.n}
    (hj : Leads (placesAt r α c t) β j) : (placesAt r α c t j).2 ≤ Ξ := by
  have hn := O.even.n5
  have hc := O.even.cells t
  obtain ⟨a, -, hS⟩ := hG
  have near : ∀ β q, Leads (placesAt r α c t) β q → Near (placesAt r α c t q).1 β := fun β q hq => by
    obtain ⟨c, h, -⟩ := (shows_seen (x := placesAt r α c t) (col := w.1.col) (p := l) (a := a)).all q
    exact (hS.1 β hq.1 _ h hq.2).1
  have hTm : Team (placesAt r α c t) w.1.col e := ⟨hn, fun j => by
    rcases hc j with ⟨hb, hw⟩ | h
    · exact .inl ⟨hb, near _ j ⟨hb, hw⟩⟩
    · exact .inr h, O.even.two, w.2.2.2⟩
  obtain ⟨X, hX⟩ := hS.2
  have hI := hX.resolve_right fun h => no_final hn hc (O.fix t ht) (O.noClose t ht) hl h
  obtain rfl : X = Ξ := by rw [(O.fix t ht).xi shows_seen (.inl hI), sub_zero]
  obtain ⟨S, -⟩ := serve_of hTm hl hI
  obtain ⟨f, hf, ho, σ, -, s0, s1, -, -, e1, -⟩ := S.lead β j hj
  have hF : Fol e f := by
    refine (fol_iff hn hc).2 ((Settle.inner_or hn hc f).resolve_right ?_)
    rintro ⟨β, h⟩
    exact hTm.not_foll h hf
  rw [at_col hn hc hF] at ho
  have := (sg_point (col := w.1.col) (Ξ := X) hn O.even.even hj.1 hF ho).2.1
  rw [e1, signal_sg hn hc hF]
  show X + σ * (_ - X) ≤ X
  nlinarith

/-- **A leader that is not above `Ξ`, place and target, stays so.** -/
theorem low_next (DD : Duo r α c e b b' l l') (ht : t < T) (h : (placesAt r α c t l).2 ≤ Ξ ∧ (aimsAt r α c t l).2 ≤ Ξ) :
    (placesAt r α c (t + 1) l).2 ≤ Ξ ∧ (aimsAt r α c (t + 1) l).2 ≤ Ξ := by
  have hn := O.even.n5
  rcases DD.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hk, e1, e2, hT⟩
  · have e1 : placesAt r α c (t + 1) l = partWay (placesAt r α c t l) (aimsAt r α c t l) β := e1
    have e2 : aimsAt r α c (t + 1) l = aimsAt r α c t l := e2
    rw [e1, e2, part_snd]
    exact ⟨mix_le b0 b1 h.1 h.2, h.2⟩
  · have e2 : placesAt r α c (t + 1) = placesAt r α c t := e2
    rw [e2]
    refine ⟨h.1, ?_⟩
    by_cases hH : ∃ H, HomeX (placesAt r α c t) H
    · obtain ⟨H, h1, h2, -⟩ := turn_home (b := b) hn hT hH
      obtain rfl := (O.fix t ht.le).home h1
      obtain ⟨β, b0, b1, h3⟩ := h2 (DD.lead t)
      have h3 : aimsAt r α c (t + 1) l = partWay (placesAt r α c t l) (b, H) β := h3
      rw [h3, part_snd]
      exact mix_le b0 b1 h.1 le_rfl
    by_cases hG : Snd w.1.col (placesAt r α c t) l
    · obtain ⟨-, -, f, σ, σ', hf, -, ⟨s0, -⟩, -, e3, -⟩ := lead_ray hn (O.even.cells t) O.even.two w.2.2.2 (O.fix t ht.le) (O.noClose t ht.le)
        (DD.lead t) hG hT
      have e3 : aimsAt r α c (t + 1) l = _ := e3
      have := (sg_point (col := w.1.col) (Ξ := Ξ) hn O.even.even (DD.lead t).1 hf.1 hf.2).2.1
      rw [e3, part_snd]
      show Ξ + σ' * (_ - Ξ) ≤ Ξ
      nlinarith
    · exact (DD.symm.bad_mono hk ⟨hH, hG⟩).2.trans h.1

/-- **The leader that comes home was above `Ξ` all the time.** -/
theorem above (DD : Duo r α c e b b' l l') (ht : t ≤ T) (h : Ξ < (placesAt r α c t l).2) : ∀ u ≤ t, Ξ < (placesAt r α c u l).2 := by
  have low : ∀ u, ((placesAt r α c u l).2 ≤ Ξ ∧ (aimsAt r α c u l).2 ≤ Ξ) → ∀ v, u ≤ v → v ≤ t →
      (placesAt r α c v l).2 ≤ Ξ ∧ (aimsAt r α c v l).2 ≤ Ξ := fun u hu v huv => by
    induction v, huv using Nat.le_induction with
    | base => exact fun _ => hu
    | succ v _ ih => exact fun hv => O.low_next DD (by omega) (ih (by omega))
  have never : ∀ u ≤ t, ¬ ((placesAt r α c u l).2 ≤ Ξ ∧ (aimsAt r α c u l).2 ≤ Ξ) := fun u hu h' =>
    absurd (low u h' t hu le_rfl).1 (not_le.2 h)
  have down : ∀ u ≤ t, (aimsAt r α c u l).2 ≤ (placesAt r α c u l).2 := fun u => by
    induction u with
    | zero => intro _; rw [aims_start O.even]
    | succ u ih =>
      intro hu
      have h1 := ih (by omega)
      have hx : Ξ < (placesAt r α c u l).2 := not_le.1 fun h' => never u (by omega) ⟨h', h1.trans h'⟩
      rcases DD.one u l with ⟨β, b0, b1, e1, e2⟩ | ⟨hk, e1, e2, hT⟩
      · have e1 : placesAt r α c (u + 1) l = partWay (placesAt r α c u l) (aimsAt r α c u l) β := e1
        have e2 : aimsAt r α c (u + 1) l = aimsAt r α c u l := e2
        rw [e1, e2, part_snd]
        exact le_mix b0 b1 h1 le_rfl
      · have e2 : placesAt r α c (u + 1) = placesAt r α c u := e2
        rw [e2]
        by_cases hH : ∃ H, HomeX (placesAt r α c u) H
        · obtain ⟨H, h1, h2, -⟩ := turn_home (b := b) O.even.n5 hT hH
          obtain rfl := (O.fix u (by omega)).home h1
          obtain ⟨β, b0, b1, h3⟩ := h2 (DD.lead u)
          have h3 : aimsAt r α c (u + 1) l = partWay (placesAt r α c u l) (b, H) β := h3
          rw [h3, part_snd]
          exact mix_le b0 b1 le_rfl hx.le
        by_cases hG : Snd w.1.col (placesAt r α c u) l
        · exact absurd (O.good_low (by omega) (DD.lead u) hG (DD.lead u)) (not_le.2 hx)
        · exact (DD.symm.bad_mono hk ⟨hH, hG⟩).2
  exact fun u hu => not_le.1 fun h' => never u hu ⟨h', (down u hu).trans h'⟩

end Open

theorem mix_lt {a z β y : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (h1 : a < y) (h2 : z < y) : a + β * (z - a) < y :=
  (mix_le b0 b1 (le_max_left a z) (le_max_right a z)).trans_lt (max_lt h1 h2)

theorem lt_mix {a z β y : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (h1 : y < a) (h2 : y < z) : y < a + β * (z - a) :=
  (lt_min h1 h2).trans_le (le_mix b0 b1 (min_le_left a z) (min_le_right a z))

/-- Strictly below the home line of `b` to `Ξ`, and less than `1/10` above `Ξ`. -/
def Under (b Ξ : ℝ) (p : ℝ × ℝ) : Prop := p.2 < Ξ + offs b p.1 / 4 ∧ p.2 < Ξ + 1 / 10

/-- **Place and target of a leader that will not be on its home line any more**: below the line, or outside `2/5`. -/
def Lost (b Ξ : ℝ) (p q : ℝ × ℝ) : Prop := (Under b Ξ p ∧ Under b Ξ q) ∨ (2 / 5 < offs b p.1 ∧ 2 / 5 < offs b q.1)

/-- The target is not further inside than the place or than `2/5`, and not higher. -/
def Onward (b : ℝ) (p q : ℝ × ℝ) : Prop := min (2 / 5) (offs b p.1) ≤ offs b q.1 ∧ q.2 ≤ p.2

/-- The target is on the home line, and not further outside than the place. -/
def Inward (b Ξ : ℝ) (p q : ℝ × ℝ) : Prop := SevenMixed.Line b Ξ q ∧ offs b q.1 ≤ offs b p.1

theorem Lost.not_line {p q : ℝ × ℝ} (h : Lost b Ξ p q) : ¬ SevenMixed.Line b Ξ p := fun ⟨⟨_, h2⟩, h3⟩ => by
  rcases h with ⟨⟨h4, -⟩, -⟩ | ⟨h4, -⟩ <;> linarith

theorem Under.mix (hb : b ≠ 0) {p q : ℝ × ℝ} {β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (h : Under b Ξ p) (h' : Under b Ξ q) :
    Under b Ξ (partWay p q β) := by
  refine ⟨?_, ?_⟩
  · rw [part_snd, part_fst, offs_mix hb]
    have := mix_lt (y := 0) b0 b1 (by linarith [h.1] : p.2 - Ξ - offs b p.1 / 4 < 0) (by linarith [h'.1] : q.2 - Ξ - offs b q.1 / 4 < 0)
    linarith
  · rw [part_snd]; exact mix_lt b0 b1 h.2 h'.2

/-- **A leader that leaves the home line is lost.** -/
theorem onward_move (hb : b ≠ 0) {p q : ℝ × ℝ} {β : ℝ} (b0 : 0 ≤ β) (hp : SevenMixed.Line b Ξ p) (h : Onward b p q) :
    partWay p q β = p ∨ Lost b Ξ (partWay p q β) q := by
  obtain ⟨⟨p0, p1⟩, p2⟩ := hp
  obtain ⟨h1, h2⟩ := h
  rw [min_eq_right p1] at h1
  rcases eq_or_lt_of_le b0 with hβ | hβ
  · left; rw [← hβ]; exact Prod.ext (by rw [part_fst]; ring) (by rw [part_snd]; ring)
  by_cases hsame : offs b q.1 = offs b p.1 ∧ q.2 = p.2
  · left
    have e1 : q.1 = p.1 := by
      have a1 := hsame.1
      rw [SevenReturns.offs_end hb, SevenReturns.offs_end hb] at a1
      have a2 := SevenReturns.sign_sq hb
      have a3 := congrArg (fun y => b.sign * y) a1
      linear_combination a3 - (q.1 - p.1) * a2
    refine Prod.ext ?_ ?_
    · rw [part_fst, e1]; ring
    · rw [part_snd, hsame.2]; ring
  right
  by_cases hout : offs b p.1 = 2 / 5 ∧ q.2 = p.2
  · right
    have h4 : 2 / 5 < offs b q.1 := lt_of_le_of_ne (hout.1 ▸ h1) fun h => hsame ⟨by rw [← h, hout.1], hout.2⟩
    refine ⟨?_, h4⟩
    rw [part_fst, offs_mix hb, hout.1]
    nlinarith
  left
  have key : (q.2 < p.2 ∨ (offs b p.1 < offs b q.1 ∧ offs b p.1 < 2 / 5)) := by
    rcases h2.lt_or_eq with h | h
    · exact .inl h
    · exact .inr ⟨lt_of_le_of_ne h1 fun h' => hsame ⟨h'.symm, h⟩, lt_of_le_of_ne p1 fun h' => hout ⟨h', h⟩⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [part_snd, part_fst, offs_mix hb]
    have : 0 < β * ((p.2 - q.2) + (offs b q.1 - offs b p.1) / 4) := mul_pos hβ (by rcases key with h | ⟨h, -⟩ <;> linarith)
    nlinarith
  · rw [part_snd]
    rcases key with h | ⟨-, h⟩
    · nlinarith
    · nlinarith
  · rcases key with h | ⟨h, -⟩ <;> linarith
  · rcases key with h | ⟨-, h⟩ <;> linarith

/-- A leader that is not on its base in a homecoming is above the row. -/
theorem home_high {n : ℕ} {x : Fin n → ℝ × ℝ} {i : Fin n} (hH : HomeX x H) (hl : Leads x b i) (hb : b ≠ 0) (hne : (x i).1 ≠ b) :
    H < (x i).2 := by
  obtain ⟨⟨h1, -⟩, h2⟩ := hH.2.1 b i hl
  have := lt_of_le_of_ne h1 fun h => hne (by
    have h := h.symm
    rw [SevenReturns.offs_end hb] at h
    have a2 := SevenReturns.sign_sq hb
    have a3 := congrArg (fun y => b.sign * y) h
    linear_combination a3 - ((x i).1 - b) * a2)
  linarith

namespace Open

variable (O : Open r α c e Ξ T)

include O

/-- A lost leader stays lost, as long as all followers rest on `Ξ` and nobody has a good view. -/
theorem lost_next (DD : Duo r α c e b b' l l') (ht : t < T) (hlev : ∀ f, Fol e f → (placesAt r α c t f).2 = Ξ)
    (hG : ¬ Snd w.1.col (placesAt r α c t) l) (h : Lost b Ξ (placesAt r α c t l) (aimsAt r α c t l)) :
    Lost b Ξ (placesAt r α c (t + 1) l) (aimsAt r α c (t + 1) l) := by
  have hn := O.even.n5
  have hb := DD.b0
  rcases DD.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hk, e1, e2, hT⟩
  · have e1 : placesAt r α c (t + 1) l = partWay (placesAt r α c t l) (aimsAt r α c t l) β := e1
    have e2 : aimsAt r α c (t + 1) l = aimsAt r α c t l := e2
    rw [e1, e2]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨h1.mix hb b0 b1 h2, h2⟩
    · refine .inr ⟨?_, h2⟩
      rw [part_fst, offs_mix hb]; exact lt_mix b0 b1 h1 h2
  · have e2 : placesAt r α c (t + 1) = placesAt r α c t := e2
    rw [e2]
    have hH : ¬ ∃ H, HomeX (placesAt r α c t) H := fun ⟨H, hH⟩ => by
      obtain rfl := (O.fix t ht.le).home hH
      exact h.not_line (hH.2.1 b l (DD.lead t))
    obtain ⟨g, -, -, -, hg, -⟩ := O.rich.two (DD.lead t).1 l
    have hgF : Fol e g := hg.1.1
    obtain ⟨o₁, h₁, β, b0, b1, hA, z1, z2, -⟩ := SevenCalledBack.rule_break (W := Ξ) hn (DD.lead t) hb hT hH (O.noWait t ht.le) hG
      ⟨g, (fol_iff hn (O.even.cells t)).1 hgF, hlev g hgF⟩ fun f hf => (hlev f ((fol_iff hn (O.even.cells t)).2 hf)).ge
    have z1 : offs b (aimsAt r α c (t + 1) l).1 = offs b (placesAt r α c t l).1 + β * (o₁ - offs b (placesAt r α c t l).1) := z1
    have z2 : (aimsAt r α c (t + 1) l).2 = (placesAt r α c t l).2 + β * (h₁ - (placesAt r α c t l).2) := z2
    have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
    rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
    · refine .inl ⟨h1, ?_⟩
      obtain ⟨m1, m2⟩ := DD.symm.bad_mono hk ⟨hH, hG⟩
      have m1 : min (2 / 5) (offs b (placesAt r α c t l).1) ≤ offs b (aimsAt r α c (t + 1) l).1 := m1
      have m2 : (aimsAt r α c (t + 1) l).2 ≤ (placesAt r α c t l).2 := m2
      refine ⟨?_, m2.trans_lt h1.2⟩
      rcases min_le_iff.1 m1 with h | h
      · linarith [h1.2]
      · linarith [h1.1]
    · have hA : SevenCalledBack.Aim (Ξ - 2 * (palette w.1.col).card - 2) Ξ (offs b (placesAt r α c t l).1) (placesAt r α c t l).2 o₁ h₁ := hA
      rcases hA with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h2, h3, h4⟩ | ⟨-, -, h3, -⟩
      · linarith
      · linarith
      · have h5 : 2 / 5 ≤ offs b (aimsAt r α c (t + 1) l).1 := by rw [z1, h3]; exact le_mix b0 b1 h1.le le_rfl
        have h6 : (aimsAt r α c (t + 1) l).2 = (placesAt r α c t l).2 := by rw [z2, h4]; ring
        exact .inl ⟨⟨by linarith, by linarith⟩, by rw [h6]; linarith, by rw [h6]; linarith⟩
      · exact .inr ⟨h1, by rw [z1, h3]; linarith⟩

/-- Before the first homecoming the target of a leader is ahead of it. -/
theorem onward (DD : Duo r α c e b b' l l') (ht : t ≤ T) (hH : ∀ u < t, ¬ ∃ H, HomeX (placesAt r α c u) H)
    (hG : ∀ u < t, ¬ Snd w.1.col (placesAt r α c u) l) : Onward b (placesAt r α c t l) (aimsAt r α c t l) := by
  induction t with
  | zero => rw [aims_start O.even]; exact ⟨min_le_right _ _, le_rfl⟩
  | succ t ih =>
    obtain ⟨i1, i2⟩ := ih (by omega) (fun u hu => hH u (by omega)) fun u hu => hG u (by omega)
    rcases DD.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hk, e1, e2, hT⟩
    · have e1 : placesAt r α c (t + 1) l = partWay (placesAt r α c t l) (aimsAt r α c t l) β := e1
      have e2 : aimsAt r α c (t + 1) l = aimsAt r α c t l := e2
      rw [e1, e2]
      refine ⟨?_, by rw [part_snd]; exact le_mix b0 b1 i2 le_rfl⟩
      rw [part_fst, offs_mix DD.b0]
      rcases le_or_gt (2 / 5) (offs b (aimsAt r α c t l).1) with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (mix_le b0 b1 ((min_le_iff.1 i1).resolve_left (not_le.2 h)) le_rfl)
    · have e2 : placesAt r α c (t + 1) = placesAt r α c t := e2
      rw [e2]
      exact DD.symm.bad_mono hk ⟨hH t (by omega), hG t (by omega)⟩

/-- **One event of a leader in a homecoming**: it stays on its home line, or it is lost. -/
theorem home_step (DD : Duo r α c e b b' l l') (ht : t < T) (hH : HomeX (placesAt r α c t) Ξ)
    (hL : ¬ Lost b Ξ (placesAt r α c (t + 1) l) (aimsAt r α c (t + 1) l))
    (h : Onward b (placesAt r α c t l) (aimsAt r α c t l) ∨ Inward b Ξ (placesAt r α c t l) (aimsAt r α c t l)) :
    SevenMixed.Line b Ξ (placesAt r α c (t + 1) l) ∧
      (Onward b (placesAt r α c (t + 1) l) (aimsAt r α c (t + 1) l) ∨ Inward b Ξ (placesAt r α c (t + 1) l) (aimsAt r α c (t + 1) l)) ∧
      (r.Looks t l ∨ Inward b Ξ (placesAt r α c t l) (aimsAt r α c t l) →
        Inward b Ξ (placesAt r α c (t + 1) l) (aimsAt r α c (t + 1) l)) := by
  have hn := O.even.n5
  have hb := DD.b0
  have hx : SevenMixed.Line b Ξ (placesAt r α c t l) := hH.2.1 b l (DD.lead t)
  rcases DD.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hk, e1, e2, hT⟩
  · have e1 : placesAt r α c (t + 1) l = partWay (placesAt r α c t l) (aimsAt r α c t l) β := e1
    have e2 : aimsAt r α c (t + 1) l = aimsAt r α c t l := e2
    have inw : Inward b Ξ (placesAt r α c t l) (aimsAt r α c t l) → SevenMixed.Line b Ξ (placesAt r α c (t + 1) l) ∧
        Inward b Ξ (placesAt r α c (t + 1) l) (aimsAt r α c (t + 1) l) := fun ⟨h1, h2⟩ => by
      rw [e1, e2]
      refine ⟨hx.mix hb h1 b0 b1, h1, ?_⟩
      rw [part_fst, offs_mix hb]; exact le_mix b0 b1 h2 le_rfl
    by_cases hI : Inward b Ξ (placesAt r α c t l) (aimsAt r α c t l)
    · obtain ⟨h1, h2⟩ := inw hI
      exact ⟨h1, .inr h2, fun _ => h2⟩
    have hO := h.resolve_right hI
    rw [e1, e2] at hL ⊢
    have e3 := (onward_move hb b0 hx hO).resolve_right hL
    rw [e3]
    refine ⟨hx, .inl hO, fun hk => ?_⟩
    rcases hk with hk | hk
    · obtain ⟨a1, a2, hT⟩ := DD.look hk
      have a1 : aimsAt r α c t l = placesAt r α c t l := a1
      rw [a1]; exact ⟨hx, le_rfl⟩
    · exact hk
  · have e2 : placesAt r α c (t + 1) = placesAt r α c t := e2
    obtain ⟨H, h1, h2, -⟩ := turn_home (b := b) hn hT ⟨Ξ, hH⟩
    obtain rfl := (O.fix t ht.le).home h1
    obtain ⟨β, b0, b1, h3⟩ := h2 (DD.lead t)
    have h3 : aimsAt r α c (t + 1) l = partWay (placesAt r α c t l) (b, H) β := h3
    have key : Inward b H (placesAt r α c (t + 1) l) (aimsAt r α c (t + 1) l) := by
      rw [e2, h3]
      refine ⟨hx.mix hb (SevenMixed.Line.base b H) b0 b1, ?_⟩
      rw [part_fst, offs_mix hb]
      exact mix_le b0 b1 le_rfl (by simp only [SevenOver.offs_self]; exact hx.1.1)
    exact ⟨by rw [e2]; exact hx, .inr key, fun _ => key⟩

/-- **One epoch after the first homecoming there is no homecoming any more.** -/
theorem no_home_after {t₀ m : ℕ} (h0 : ∃ H, HomeX (placesAt r α c t₀) H) (hm : t₀ ≤ m) (hE : r.EpochsBetween 1 m s) (hst : s ≤ t)
    (ht : t ≤ T) : ¬ ∃ H, HomeX (placesAt r α c t) H := by
  rintro ⟨H, hH⟩
  have hn := O.even.n5
  have hms := epochs_le hE
  obtain rfl := (O.fix t ht).home hH
  obtain ⟨b, l, hl, hne⟩ := hH.2.2
  obtain ⟨b', l', DD'⟩ := duo_of O.even hl
  have DD := DD'.symm
  have up := home_high hH hl DD.b0 hne
  have hab := O.above DD ht up
  have lev : ∀ u ≤ t, ∀ f, Fol e f → (placesAt r α c u f).2 = H := fun u hu f hf => O.level hH ht hu hf
  have noG : ∀ u ≤ t, ¬ Snd w.1.col (placesAt r α c u) l ∧ ¬ Snd w.1.col (placesAt r α c u) l' := fun u hu =>
    ⟨fun h => absurd (O.good_low (hu.trans ht) (DD.lead u) h (DD.lead u)) (not_le.2 (hab u hu)),
      fun h => absurd (O.good_low (hu.trans ht) (DD.lead' u) h (DD.lead u)) (not_le.2 (hab u hu))⟩
  have lost : ∀ {b b' l l'}, Duo r α c e b b' l l' → (∀ u ≤ t, ¬ Snd w.1.col (placesAt r α c u) l) → ∀ u ≤ t,
      ¬ Lost b H (placesAt r α c u l) (aimsAt r α c u l) := fun {b b' l l'} DD hG u hu h => by
    have run : ∀ v, u ≤ v → v ≤ t → Lost b H (placesAt r α c v l) (aimsAt r α c v l) := fun v huv => by
      induction v, huv using Nat.le_induction with
      | base => exact fun _ => h
      | succ v _ ih => exact fun hv => O.lost_next DD (by omega) (lev v (by omega)) (hG v (by omega)) (ih (by omega))
    exact (run t hu le_rfl).not_line (hH.2.1 b l (DD.lead t))
  -- the first homecoming
  obtain ⟨t₁, h1, hmin⟩ : ∃ t₁, (∃ H, HomeX (placesAt r α c t₁) H) ∧ ∀ u < t₁, ¬ ∃ H, HomeX (placesAt r α c u) H :=
    by
    have hex : ∃ t₁, ∃ H, HomeX (placesAt r α c t₁) H := ⟨t₀, h0⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun u hu => Nat.find_min hex hu⟩
  have h10 : t₁ ≤ t₀ := not_lt.1 fun h => hmin t₀ h h0
  have way : ∀ u, t₁ ≤ u → u ≤ t → HomeX (placesAt r α c u) H ∧
      (Onward b (placesAt r α c u l) (aimsAt r α c u l) ∨ Inward b H (placesAt r α c u l) (aimsAt r α c u l)) ∧
      (Onward b' (placesAt r α c u l') (aimsAt r α c u l') ∨ Inward b' H (placesAt r α c u l') (aimsAt r α c u l')) := fun u hu => by
    induction u, hu using Nat.le_induction with
    | base =>
      intro hu
      obtain ⟨H', h1⟩ := h1
      obtain rfl := (O.fix t₁ (hu.trans ht)).home h1
      exact ⟨h1, .inl (O.onward DD (hu.trans ht) hmin fun v hv => (noG v (by omega)).1),
        .inl (O.onward DD' (hu.trans ht) hmin fun v hv => (noG v (by omega)).2)⟩
    | succ u _ ih =>
      intro hu
      obtain ⟨i1, i2, i3⟩ := ih (by omega)
      obtain ⟨j1, j2, -⟩ := O.home_step DD (by omega) i1 (lost DD (fun v hv => (noG v hv).1) (u + 1) hu) i2
      obtain ⟨k1, k2, -⟩ := O.home_step DD' (by omega) i1 (lost DD' (fun v hv => (noG v hv).2) (u + 1) hu) i3
      refine ⟨⟨fun f hf => lev (u + 1) hu f ((fol_iff hn (O.even.cells _)).2 hf), fun β j hj => ?_, b, l, DD.lead (u + 1), fun h => ?_⟩, j2, k2⟩
      · rcases DD.third hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact j1
        · exact k1
      · have h3 := hab (u + 1) hu
        have h4 := j1.2
        rw [h, SevenOver.offs_self] at h4
        linarith
  -- one epoch
  obtain ⟨v, E, hv⟩ := hE
  have hv : v ≤ s := epochs_le (a := 0) hv
  have done : ∀ {b b' l l'}, Duo r α c e b b' l l' → (∀ u ≤ t, ¬ Snd w.1.col (placesAt r α c u) l) →
      (∀ u, t₁ ≤ u → u ≤ t → Onward b (placesAt r α c u l) (aimsAt r α c u l) ∨ Inward b H (placesAt r α c u l) (aimsAt r α c u l)) →
      Inward b H (placesAt r α c t l) (aimsAt r α c t l) := fun {b b' l l'} DD hG hw => by
    obtain ⟨a, d, a1, a2, a3, a4, -⟩ := E.2 l
    have st := fun u (h1 : t₁ ≤ u) (h2 : u < t) => (O.home_step DD (h2.trans_le ht) (way u h1 h2.le).1 (lost DD hG (u + 1) h2) (hw u h1 h2.le)).2.2
    have run : ∀ u, a + 1 ≤ u → u ≤ t → Inward b H (placesAt r α c u l) (aimsAt r α c u l) := fun u hu => by
      induction u, hu using Nat.le_induction with
      | base => exact fun _ => st a (by omega) (by omega) (.inl a4)
      | succ u hu ih => exact fun h => st u (by omega) (by omega) (.inr (ih (by omega)))
    exact run t (by omega) le_rfl
  have dl := done DD (fun v hv => (noG v hv).1) fun u h1 h2 => (way u h1 h2).2.1
  have dl' := done DD' (fun v hv => (noG v hv).2) fun u h1 h2 => (way u h1 h2).2.2
  have df : ∀ f, Fol e f → (aimsAt r α c t f).2 = H := fun f hf => by
    obtain ⟨a, d, a1, a2, a3, a4, -⟩ := E.2 f
    have st : ∀ u, t₁ ≤ u → u < t → (r.Looks u f ∨ (aimsAt r α c u f).2 = H) → (aimsAt r α c (u + 1) f).2 = H := fun u h1 h2 h => by
      by_cases hk : r.Looks u f
      · obtain ⟨-, -, hT⟩ := DD.look hk
        obtain ⟨-, -, -, h3⟩ := turn_home (b := b) hn hT ⟨H, (way u h1 h2.le).1⟩
        have h3 : aimsAt r α c (u + 1) f = placesAt r α c u f := h3 ((fol_iff hn (O.even.cells u)).1 hf)
        rw [h3]; exact lev u h2.le f hf
      · rcases DD.one u f with ⟨-, -, -, -, e2⟩ | ⟨h3, -⟩
        · have e2 : aimsAt r α c (u + 1) f = aimsAt r α c u f := e2
          rw [e2]; exact h.resolve_left hk
        · exact absurd h3 hk
    have run : ∀ u, a + 1 ≤ u → u ≤ t → (aimsAt r α c u f).2 = H := fun u hu => by
      induction u, hu using Nat.le_induction with
      | base => exact fun _ => st a (by omega) (by omega) (.inl a4)
      | succ u hu ih => exact fun h => st u (by omega) (by omega) (.inr (ih (by omega)))
    exact run t (by omega) le_rfl
  refine O.noOver t ht (.inr (.inr ⟨H, ?_, fun f hf => df f ((fol_iff hn (O.even.cells t)).2 hf), fun β j hj => ?_⟩))
  · exact (homeAt_iff (n := w.1.n) (H := H) (v := 0) (SevenSpan.image_iff (placesAt r α c t))).2 (by rwa [add_zero])
  · rcases DD.third hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨dl.1.1.1, dl.2⟩, dl.1.2⟩
    · exact ⟨⟨dl'.1.1.1, dl'.2⟩, dl'.1.2⟩

end Open

end home

/-! ## Over or `Close`, with a number from the frame -/

section ends

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {Ξ H b : ℝ}
  {l f : Fin w.1.n} {s t T N : ℕ}

/-- **No homecoming later than `2 N + 4` epochs after the frame**, from an `OnRows` start, as long as it is open. -/
theorem no_home_late (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hF : SevenRowCalm.Full e w.1.col)
    (h0 : OnRows e w.1.col Ξ (placesAt r α c 0)) (hH : ∀ i j, |(placesAt r α c 0 i).2 - (placesAt r α c 0 j).2| ≤ H)
    (hN : 2 * (H + 4 * (palette w.1.col).card + 4) + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween ((N + (N + 2) + 1) + 1) 0 s) (hOv : ∀ t ≤ T, ¬ Over r α c t)
    (hK : ∀ t ≤ T, ¬ Close e w.1.col Ξ (placesAt r α c t)) : ∀ t, s ≤ t → t ≤ T → ¬ ∃ H, HomeX (placesAt r α c t) H := by
  intro t hst ht hX
  have O := open_of D hFr hF h0 hOv hK
  obtain ⟨m, E₁, E₂⟩ := epochs_add (N + (N + 2) + 1) hE
  have hms := epochs_le E₂
  obtain ⟨b, l, hl⟩ := Settle.lead_ex D.n5 (D.cells 0)
  obtain ⟨b', l', DD⟩ := duo_of D hl
  obtain ⟨H', hX'⟩ := id hX
  obtain rfl := (O.fix t ht).home hX'
  rcases SevenRowsReach.view_or_over D hFr hF h0 hH hN E₁ hl with ⟨t, h1, h2⟩ | ⟨t₀, -, h1, h2⟩ | ⟨u, -, h1, -, h2⟩
  · exact hOv t (by omega) h2
  · exact O.no_home_after ⟨_, h2⟩ h1 E₂ hst ht hX
  · obtain ⟨β, j, hj, hne⟩ := hX'.2.2
    obtain ⟨_, _, D₂⟩ := duo_of D hj
    exact absurd (O.good_low (by omega) (D.lead u hl) h2 (D.lead u hj)) (not_le.2 (O.above D₂.symm ht (home_high hX' hj D₂.b0' hne) u (by omega)))

/-- **Items (2) and (3) without a homecoming.**  If from `s` on there is no homecoming while the start is open, then within
`(2 n - 3) (2 N + 3)` epochs after `s` the start is over or the followers are `Close`. -/
theorem ends_of (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hF : SevenRowCalm.Full e w.1.col)
    (h0 : OnRows e w.1.col Ξ (placesAt r α c 0)) (hH : ∀ i j, |(placesAt r α c 0 i).2 - (placesAt r α c 0 j).2| ≤ H)
    (hN : 2 * (H + 4 * (palette w.1.col).card + 4) + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (hX : (∀ t ≤ T, ¬ Over r α c t) → (∀ t ≤ T, ¬ Close e w.1.col Ξ (placesAt r α c t)) →
      ∀ t, s ≤ t → t ≤ T → ¬ ∃ H, HomeX (placesAt r α c t) H)
    (hE : r.EpochsBetween ((2 * w.1.n - 3) * (N + (N + 2) + 1)) s T) :
    (∃ t ≤ T, Over r α c t) ∨ ∃ t ≤ T, Close e w.1.col Ξ (placesAt r α c t) := by
  by_contra hno
  obtain ⟨h1, h2⟩ := not_or.1 hno
  have hOv : ∀ t ≤ T, ¬ Over r α c t := fun t h h' => h1 ⟨t, h, h'⟩
  have hK : ∀ t ≤ T, ¬ Close e w.1.col Ξ (placesAt r α c t) := fun t h h' => h2 ⟨t, h, h'⟩
  have noH := hX hOv hK
  have hsT := epochs_le hE
  obtain ⟨b, l, hl⟩ := Settle.lead_ex D.n5 (D.cells s)
  obtain ⟨b', l', DD⟩ := duo_of D hl
  have st : ∀ {b l}, Leads (placesAt r α c s) b l → ∀ s' T', s ≤ s' → T' ≤ T → Stretch r α c e Ξ b l s' T' := fun {b l} hl s' T' h1 h2 =>
    ⟨D, hF.rich, fun t ht => (fixed_at D hFr hF hOv h0 (ht.trans h2)).reads D.n5 (D.cells t), fun t ht => SevenRowGroups.no_wait D.pos D.adm D.n5 D.two hFr hOv (ht.trans h2),
      fun t ht => hK t (ht.trans h2), fun t a1 a2 => noH t (h1.trans a1) (a2.trans h2), fun t => D.lead t hl⟩
  obtain ⟨τ, t0, t1, t2⟩ := SevenGoodViews.blocks _ hE
  have step : ∀ j < 2 * w.1.n - 3, τ j ≤ τ (j + 1) := fun j hj => epochs_le (t1 j hj)
  have mono : ∀ i j, i ≤ j → j ≤ 2 * w.1.n - 3 → τ i ≤ τ j := fun i j hij => by
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun h => (ih (by omega)).trans (step j (by omega))
  have count : ∀ {b l}, Leads (placesAt r α c s) b l →
      ((Finset.range (2 * w.1.n - 3)).filter fun j => ∃ t, τ j ≤ t ∧ t < τ (j + 1) ∧ BadLook r α c t l).card + 2 ≤ w.1.n := fun {b l} hl => by
    refine (st hl s T le_rfl le_rfl).bad_blocks (M := 2 * w.1.n - 3) (τ := τ) t0.ge step t2
      (fun j hj => ?_) fun j hj => ⟨Finset.mem_range.1 (Finset.mem_filter.1 hj).1, (Finset.mem_filter.1 hj).2⟩
    have hs : s ≤ τ j := t0.ge.trans (mono 0 j (Nat.zero_le _) hj.le)
    have hT : τ (j + 1) ≤ T := (mono (j + 1) _ hj le_rfl).trans t2
    rcases SevenRowsReach.view_or_over D hFr hF h0 hH hN (t1 j hj) (D.lead _ hl) with ⟨t, h, h'⟩ | ⟨t, a1, a2, a3⟩ | ⟨t, a1, a2, a3, a4⟩
    · exact absurd h' (hOv t (h.trans hT))
    · exact absurd ⟨_, a3⟩ (noH t (hs.trans a1) (a2.trans hT))
    · exact ⟨t, a1, a2, a3, a4⟩
  have c1 := count hl
  have c2 := count (DD.lead s)
  have hN2 : 2 ≤ N := by
    have hρ : 0 < δ / α := DD.step_pos
    have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
    have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH l l)
    have : (2 : ℝ) ≤ N := by
      by_contra h
      have := mul_lt_mul_of_pos_right (not_le.1 h) hρ
      linarith
    exact_mod_cast this
  have hsub : Finset.range (2 * w.1.n - 3) ⊆
      ((Finset.range (2 * w.1.n - 3)).filter fun j => ∃ t, τ j ≤ t ∧ t < τ (j + 1) ∧ BadLook r α c t l) ∪
      ((Finset.range (2 * w.1.n - 3)).filter fun j => ∃ t, τ j ≤ t ∧ t < τ (j + 1) ∧ BadLook r α c t l') := fun j hj => by
    have hj' := Finset.mem_range.1 hj
    by_contra hcon
    rw [Finset.mem_union, not_or, Finset.mem_filter, Finset.mem_filter] at hcon
    have hs : s ≤ τ j := t0.ge.trans (mono 0 j (Nat.zero_le _) hj'.le)
    have hT : τ (j + 1) ≤ T := (mono (j + 1) _ hj' le_rfl).trans t2
    refine hOv _ hT (.inl (good_clean DD.symm (st hl _ _ hs hT) (st (DD.lead s) _ _ hs hT) (fun t a1 a2 β i hi hk => ?_)
      (epochs_fewer (t1 j hj') (by omega))))
    by_contra hS
    rcases DD.third hi with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hcon.2 ⟨hj, t, a1, a2, hk, hS⟩
    · exact hcon.1 ⟨hj, t, a1, a2, hk, hS⟩
  have h4 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at h4
  have := D.n5
  omega

/-- **Items (2) and (3), with a follower below `Ξ`** at the time `s`, by any distance: `SevenGoodViews.good_stretch` without its third case. -/
theorem over_or_close_low (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hF : SevenRowCalm.Full e w.1.col)
    (h0 : OnRows e w.1.col Ξ (placesAt r α c 0)) (hH : ∀ i j, |(placesAt r α c 0 i).2 - (placesAt r α c 0 j).2| ≤ H)
    (hN : 2 * (H + 4 * (palette w.1.col).card + 4) + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (hlow : ∃ f, Fol e f ∧ (placesAt r α c s f).2 < Ξ)
    (hE : r.EpochsBetween ((2 * w.1.n - 3) * (N + (N + 2) + 1)) s T) :
    (∃ t ≤ T, Over r α c t) ∨ ∃ t ≤ T, Close e w.1.col Ξ (placesAt r α c t) :=
  ends_of D hFr hF h0 hH hN (fun hOv hK t h1 h2 ⟨H', h⟩ => by
    obtain ⟨f, hf, hlt⟩ := hlow
    exact absurd ((open_of D hFr hF h0 hOv hK).level h h2 h1 hf) hlt.ne) hE

/-- **Item (3).**  Even `n`, a `Full` team, an admitted run from a frame, an `OnRows` start: within `2 N + 4 + (2 n - 3) (2 N + 3)` epochs
**from the frame** the start is over or the followers are `Close`.  No follower has to be low. -/
theorem over_or_close (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hF : SevenRowCalm.Full e w.1.col)
    (h0 : OnRows e w.1.col Ξ (placesAt r α c 0)) (hH : ∀ i j, |(placesAt r α c 0 i).2 - (placesAt r α c 0 j).2| ≤ H)
    (hN : 2 * (H + 4 * (palette w.1.col).card + 4) + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (((N + (N + 2) + 1) + 1) + (2 * w.1.n - 3) * (N + (N + 2) + 1)) 0 T) :
    (∃ t ≤ T, Over r α c t) ∨ ∃ t ≤ T, Close e w.1.col Ξ (placesAt r α c t) := by
  obtain ⟨m, E₁, E₂⟩ := epochs_add _ hE
  exact ends_of D hFr hF h0 hH hN (no_home_late D hFr hF h0 hH hN E₁) E₂

/-- **Item (3) with `SevenRowsNear.rests_from_frame`, a part.**  All epochs are counted **from the frame**: the start is over, or `Rests` holds
from `T₁` on as long as the start is open, or at some time all places are `Close` while an old target of a follower is not.  The last case is not
excluded here. -/
theorem rests_or_pending (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hF : SevenRowCalm.Full e w.1.col)
    (h0 : OnRows e w.1.col Ξ (placesAt r α c 0)) (hH : ∀ i j, |(placesAt r α c 0 i).2 - (placesAt r α c 0 j).2| ≤ H)
    (hN : 2 * (H + 4 * (palette w.1.col).card + 4) + 8 * (palette w.1.col).card + 10 + 2 * (δ / α) ≤ N * (δ / α)) {T₁ : ℕ}
    (hE : r.EpochsBetween ((((N + (N + 2) + 1) + 1) + (2 * w.1.n - 3) * (N + (N + 2) + 1)) + ((2 * N + 3) + ((2 * N + 3) + 1))) 0 T₁)
    (hT : T₁ ≤ T) :
    (∃ t ≤ T, Over r α c t) ∨ (∀ t, T₁ ≤ t → t ≤ T → SevenRowGroups.Rests r α c e Ξ t) ∨
      ∃ s ≤ T₁, Close e w.1.col Ξ (placesAt r α c s) ∧ ¬ Close e w.1.col Ξ (aimsAt r α c s) := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨m, E₁, E₂⟩ := epochs_add _ hE
  have hm := epochs_le E₂
  rcases over_or_close D hFr hF h0 hH (by linarith) E₁ with ⟨t, h1, h2⟩ | ⟨s, h1, h2⟩
  · exact .inl ⟨t, by omega, h2⟩
  by_cases h3 : Close e w.1.col Ξ (aimsAt r α c s)
  · exact (SevenRowsNear.rests_from_frame D hFr hF hH (by linarith) h2 h3 (epochs_earlier h1 E₂) hT).imp_right .inl
  · exact .inr (.inr ⟨s, h1.trans hm, h2, h3⟩)

end ends
end SevenGoodForever

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
