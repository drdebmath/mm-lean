module

public import MobilityMatters.Survey.Separation.Async.SevenSeenService

@[expose] public section

/-!
# Seventh revision for `separation/async`: late signals are right, except after two events, even `n ≥ 8`

Hub task 7230, which continues 7222 (`Async/SevenServiceFirst.lean`) and 7209 (`Async/SevenSeenService.lean`).  Source:
[Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof,
pp. 186-189; the signals and the final phase are on pp. 187-188, LAST SIGNAL on p. 188.  **The program is our own seventh
revision** (`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that the paper is right or wrong.
No survey row is booked.

**`SevenSeen.InsideEnds` stays OPEN**, also for even `n ≥ 8`.  Proved is that a follower obeys, four epochs after the start of a
stretch, only signals that are right, unless in the stretch before it one of two events happened in the same half: its leader saw
a final phase from its base column, or a follower of the half obeyed a last signal.

| source | Lean | status |
|---|---|---|
| ours: `SevenSeen.InsideEnds`, on pp. 187-188 | `SevenSeen.InsideEnds` | **OPEN** |
| ours: from `C` epochs on, services come first | `SevenLateSignals.LateServiceFirst` | **OPEN**, STATED ONLY |
| ours: from `C` epochs on, every signal given while a leader is off its base column is right | `SevenLateSignals.LateRight` | **OPEN**, STATED ONLY |
| ours: the conclusion of `InsideEnds` for even `n ≥ 8` | `SevenLateSignals.over_of_late` | PROVED (CONDITIONAL: `LateServiceFirst`, which is open) |
| pp. 187-188: one *Look* that moves a follower, both halves fit one `Ξ` | `SevenLateSignals.gate_both` | PROVED, one *Look* (CONDITIONAL: `n ≥ 6`, `n` even, no waiting view and no homecoming, a leader off its base column) |
| ours: a signal is read under the `Ξ` of the last view of its leader, after 3 epochs | `SevenLateSignals.same_reading` | PROVED (CONDITIONAL: `Sys` with three followers or more) |
| pp. 187-188: a final phase seen from off the base column is like a service | `SevenLateSignals.final_view` | PROVED, one *Look* |
| ours: every signal of a leader is right after 4 epochs | `SevenLateSignals.Plain.right` | PROVED (CONDITIONAL: `Plain`, so even `n ≥ 8`) |
| ours: after 4 epochs a signal is right, or one of the two events came before it | `SevenLateSignals.right_or_last` | PROVED (CONDITIONAL: `n ≥ 8`, `n` even, two colours or more, `Seen`, `Inside`) |

The hypotheses are about the stretch from `s` to `T`; none of them is proved to hold in a run:

* `SevenStartEnds.Seen`, for all leaders: each *Look* of a leader is in a sound view or a homecoming (or the break is complete).
* `SevenSeen.Inside`, for all leaders: neither place nor target is outside the base.
* `Plain` (only used inside this file): every view of the leader `l` is a service or a final phase, a final phase is seen only
  from off its base column, and no follower of `l` obeys a last signal.  Nothing is asked of the views of the other leader.  Also both
  leaders stay within `1/3` of their base columns and not outside, and there is no waiting state and no homecoming.
* `SevenSeenService.Sys`: the events of one half in numbers.  `Plain.sys` proves it from `Plain`.

`RightSignal` says what "right" is: the `Ξ` that the follower reads is one that its leader can read in the view of its last *Look* (`LeadReads`), the rank is
the one of the true colour of the follower, its new target is not below its row, and the leader stays at the signal point until
its next *Look*.  The signals meant are those of a leader off its base column (`hoff`); a move while all leaders are on their base
columns is a last signal, and nothing is said about what it decodes.

## Why

1. **The gate** (`gate_both`).  A follower moves only if one `Ξ` fits all other followers: each is on `Ξ` or on its row, except one
   follower of the other half that may be on its way down (`Reads`).  Two leaders give two circles; `two_circles` compares them.
2. **One reading** (`same_reading`).  Between two *Looks* the leader is on a ray below `(b, X)`.  A signal read under `Y ≠ X`
   needs all other followers of the half far below `X`.  After an epoch no target of a follower is above its place, so each of
   them waited on `X` at the last *Look* of the leader and came down since, on an older target.  With three followers there are two
   of these, and the older signals that sent them down contradict each other (`order`).
3. **The rank** (`Plain.right`).  With `Y = X` the leader is at the signal point of the follower on its ray, so the rank is right.
4. **Final phases.**  Seen from off the base column, all followers are exactly on their rows and the leader goes to `(b, Ξ)`, so
   the view has all that the argument asks of a service (`final_view`).

## What is left (a flat list)

1. `LateRight`: signals after a last signal of the same half.  A last signal can lift a follower, so heights do not only
   fall, and the argument for `same_reading` breaks.
2. `LateRight`: signals after the leader of the half saw a final phase from its base column.  It can then go down
   a row, and `final_view` does not hold.
3. From `LateRight` to `LateServiceFirst`: a follower on its way from a signal is held by its leader until it arrives.  Proved is
   only that the leader stays until its next *Look*.
4. `n = 6` and odd `n`: not treated here (two followers in a half, or one leader on the middle column).

## Search for items 1 and 2: evidence, not a proof

Exact arithmetic, `(n, colours) = (8, 2), (8, 3), (10, 2)`, 12 runs of 40 to 45 seconds from planted starts with last signals and
final views allowed.  No signal with a wrong rank, or read under another `Ξ` than the last view of its leader, among 768,828
signals obeyed after the first epoch; in the first epoch there are some.  Only the 6 directed runs (353,166 of these signals) find
the case of another `Ξ` in the first epoch at all, so only they count for that question.  Limits: random, not exhaustive; 4 colours
were not run; late epochs are often already clean.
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

namespace SevenLateSignals

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenNoSink (looks_same)
open SevenSeenInside (seenBy)
open SevenSeenService

/-! ## One half as numbers: when is a signal read under another `Ξ` than the leader's? -/

section half

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {H : Finset (Fin w.1.n)} {q : Fin w.1.n}
  {a d ρ κ : Fin w.1.n → ℝ} {h z : ℕ → Fin w.1.n → ℝ} {p v p' v' : ℕ → ℝ} {s T : ℕ} {Q : Fin w.1.n → Prop} {Ξ : ℝ}

variable (S : Sys r H q a d ρ κ h z p v p' v' s T)

include S

omit S in
/-- The last *Look* of `q` before the time `k`, if there is one from the time `u₀` on. -/
theorem last_look {u₀ k : ℕ} (hex : ∃ u, u₀ ≤ u ∧ u < k ∧ r.Looks u q) :
    ∃ u, u₀ ≤ u ∧ u < k ∧ r.Looks u q ∧ ∀ j, u < j → j < k → ¬ r.Looks j q := by
  obtain ⟨u, u1, u2, u3⟩ := hex
  induction k, (show u + 1 ≤ k from u2) using Nat.le_induction with
  | base => exact ⟨u, u1, u2, u3, fun j j1 j2 => by omega⟩
  | succ k k1 ih =>
    by_cases hk : r.Looks k q
    · exact ⟨k, by omega, by omega, hk, fun j j1 j2 => by omega⟩
    · obtain ⟨v, v1, v2, v3, v4⟩ := ih (by omega)
      refine ⟨v, v1, by omega, v3, fun j j1 j2 => ?_⟩
      rcases (Nat.lt_succ_iff.1 j2).eq_or_lt with rfl | j2
      · exact hk
      · exact v4 j j1 j2

/-- Between two *Looks* of the leader its leg goes on, and no follower rises. -/
theorem leg_on {u t : ℕ} (hu : s ≤ u) (ut : u ≤ t) (ht : t ≤ T) (hd : ∀ k, u ≤ k → k ≤ T → ∀ g ∈ H, z k g ≤ h k g)
    (hn : ∀ k, u ≤ k → k < t → ¬ r.Looks k q) (L : OnLeg H a d ρ Q (h u) (p u) (v u) (p' u) (v' u) Ξ) :
    OnLeg H a d ρ Q (h t) (p t) (v t) (p' t) (v' t) Ξ ∧ ∀ g ∈ H, h t g ≤ h u g := by
  induction t, ut using Nat.le_induction with
  | base => exact ⟨L, fun _ _ => le_rfl⟩
  | succ t ut ih =>
    obtain ⟨i1, i2⟩ := ih (by omega) fun k h1 h2 => hn k h1 (by omega)
    have hdt := hd t ut (by omega)
    exact ⟨S.leg_step (by omega) (by omega) hdt (hn t ut (by omega)) i1,
      fun g hg => (S.low (by omega) (by omega) hdt g hg).trans (i2 g hg)⟩

/-- A leader whose place is its target stays there until its next *Look*. -/
theorem stands {u t : ℕ} {A D : ℝ} (hu : s ≤ u) (ut : u ≤ t) (ht : t ≤ T) (hn : ∀ k, u ≤ k → k < t → ¬ r.Looks k q)
    (h1 : On A D Ξ 1 (p u) (v u)) (h2 : On A D Ξ 1 (p' u) (v' u)) :
    On A D Ξ 1 (p t) (v t) ∧ On A D Ξ 1 (p' t) (v' t) := by
  induction t, ut using Nat.le_induction with
  | base => exact ⟨h1, h2⟩
  | succ t ut ih =>
    obtain ⟨i1, i2⟩ := ih (by omega) fun k a1 a2 => hn k a1 (by omega)
    rcases S.step t (by omega) (by omega) with ⟨hq, -⟩ | ⟨-, f, -, -, d1, d2, d3, d4, -⟩ | ⟨-, -, ⟨β, -, -, d1, d2, d3, d4⟩, -⟩
    · exact absurd hq (hn t ut (by omega))
    · rw [d1, d2, d3, d4]; exact ⟨i1, i2⟩
    · have p1 : p (t + 1) = p t := by rw [d1, i1.1, i2.1]; ring
      have p2 : v (t + 1) = v t := by rw [d2, i1.2, i2.2]; ring
      rw [p1, p2, d3, d4]; exact ⟨i1, i2⟩

/-- **Who is far below the reading once never waits again**: at every later *Look* of the leader it is lower than the reading. -/
theorem stays_low {c : Fin w.1.n} (hc : c ∈ H) {u t : ℕ} (hu : s ≤ u) (ut : u ≤ t) (ht : t < T)
    (hd : ∀ k, u ≤ k → k ≤ T → ∀ g ∈ H, z k g ≤ h k g) (L : OnLeg H a d ρ Q (h u) (p u) (v u) (p' u) (v' u) Ξ)
    (hl : h u c ≤ Ξ - 7 / 6) {X : ℝ}
    (V : View H a d ρ κ (h t) X (p t) (v t) (p' (t + 1)) (v' (t + 1))) : h t c < X := by
  have G := S.geo
  have R := G.row c hc
  have inv : ∀ k, u ≤ k → k ≤ t → (∃ Y, OnLeg H a d ρ (fun _ => True) (h k) (p k) (v k) (p' k) (v' k) Y ∧ h k c ≤ Y - 7 / 6) ∨
      ∃ Y, Held a d (h k) c Y (p k) (v k) (p' k) (v' k) := by
    refine Sys.run (.inl ⟨Ξ, L.any, hl⟩) fun k k1 k2 hP => ?_
    have hdk := hd k k1 (by omega)
    have low := S.low (by omega) (by omega) hdk c hc
    by_cases hqk : r.Looks k q
    · obtain ⟨Y, V⟩ := S.view_ex (by omega) (by omega) hqk
      obtain ⟨L', hh⟩ := S.view_leg (Q := fun _ => True) (by omega) (by omega) hqk V fun _ _ _ => trivial
      by_cases hr : h k c = Y - ρ c
      · exact .inl ⟨Y, L', by rw [hh c hc]; linarith⟩
      right
      rcases hP with ⟨Y', L₀, l0⟩ | ⟨Y', I⟩
      · have g1 := L₀.gap' G V
        have hY : On (a c) (d c) Y 1 (p k) (v k) := by
          rcases V.1 c hc with h | h | h
          · linarith [g1.1]
          · exact absurd h hr
          · exact h.2.2
        have hlo : h k c ≤ Y - 5 / 6 := by linarith [g1.1]
        have e2 := (V.held G hc hY hlo hr).2
        rcases S.step k (by omega) (by omega) with ⟨-, d1, d2, -, -⟩ | ⟨hq'', -⟩ | ⟨hq'', -⟩
        · exact ⟨Y, by rw [d1, d2]; exact hY, e2, low.trans hlo⟩
        · exact absurd hqk hq''
        · exact absurd hqk hq''
      · obtain ⟨e1, e2⟩ := V.held G hc I.1 I.2.2 hr
        subst e1
        refine ⟨Y, S.held_step hc (by omega) (by omega) hdk I fun _ Y'' V'' h'' => ?_⟩
        by_cases hx : h k c = Y'' - ρ c
        · -- read in two ways: the reading at a signal point is one
          rcases V''.1 c hc with h3 | h3 | h3
          · linarith
          · obtain ⟨-, g, hg, σ, -, s0, s1, -, -, e3, -⟩ := V''
            have b1 := G.band hg s0 s1 e3
            have b2 := G.band hc zero_le_one le_rfl I.1
            have b3 := (V.1 c hc).resolve_left (by linarith [I.2.2])
            have b3 := b3.resolve_left hr
            have b4 := (G.circle hg s0 s1 e3 (G.pos c hc) (G.norm c hc) (by rw [I.1.1, one_mul]) (by rw [I.1.2, one_mul])).1
            linarith [b3.1]
          · linarith [h3.1]
        · exact hx h''
    · rcases hP with ⟨Y, L₀, l0⟩ | ⟨Y, I⟩
      · exact .inl ⟨Y, S.leg_step (by omega) (by omega) hdk hqk L₀, low.trans l0⟩
      · exact .inr ⟨Y, S.held_step hc (by omega) (by omega) hdk I fun h => absurd h hqk⟩
  rcases inv t ut le_rfl with ⟨Y, L₀, l0⟩ | ⟨Y, I⟩
  · linarith [(L₀.gap' G V).1]
  · by_cases hr : h t c = X - ρ c
    · linarith
    · have := (V.held G hc I.1 I.2.2 hr).1
      linarith [I.2.2]

/-- **A follower whose *Looks* change nothing for an epoch does not change its height any more.** -/
theorem same_height {c : Fin w.1.n} (hc : c ∈ H) {u u' t : ℕ} (hu : s ≤ u) (E : r.Epoch u u') (h1 : u' ≤ t) (ht : t ≤ T)
    (hn : ∀ k, u ≤ k → k < t → r.Looks k c → z (k + 1) c = h k c) : ∀ k, u' ≤ k → k ≤ t → h k c = h u' c := by
  have uu := E.1
  have rest : ∀ k, u' ≤ k → k ≤ t → z k c = h k c := by
    refine SevenSeenOver.settle E c h1 fun k a1 a2 hP => ?_
    rcases S.step k (by omega) (by omega) with ⟨hq, -, -, hh, -⟩ | ⟨-, f, hf, hl, -, -, -, -, hh, -⟩ | ⟨-, hn', -, hh⟩
    · rw [(hh c hc).1, (hh c hc).2]
      exact hP.resolve_right fun hx => S.out (looks_same hx hq ▸ hc)
    · rw [(hh c hc).1]
      by_cases hcf : c = f
      · subst hcf; exact hn k a1 a2 hl
      · rw [((hh c hc).2 hcf).2]; exact hP.resolve_right ((hh c hc).2 hcf).1
    · obtain ⟨β, -, -, e1, e2⟩ := hh c hc
      rw [e1, e2, hP.resolve_right (hn' c hc)]; ring
  refine Sys.run rfl fun k a1 a2 hP => ?_
  rcases S.step k (by omega) (by omega) with ⟨-, -, -, hh, -⟩ | ⟨-, f, -, -, -, -, -, -, hh, -⟩ | ⟨-, -, -, hh⟩
  · rw [(hh c hc).1]; exact hP
  · rw [(hh c hc).1]; exact hP
  · obtain ⟨β, -, -, e1, -⟩ := hh c hc
    rw [e1, rest k a1 (by omega), hP]; ring

/-- **A signal that moves `c`**, seen from the leader's last *Look* at the time `u` before: if `c` waits at a later *Look* of the
leader, every follower that is closer than `c` was on its row at the time `u`; and any other follower that waits at that later
*Look* is not closer than `c`. -/
theorem order {c c' : Fin w.1.n} (hc : c ∈ H) (hc' : c' ∈ H) (hne : c' ≠ c) {u k t : ℕ} (hu : s ≤ u) (uk : u < k) (kt : k ≤ t)
    (ht : t < T) (hd : ∀ k, u ≤ k → k ≤ T → ∀ g ∈ H, z k g ≤ h k g) (hq : r.Looks u q)
    (hn : ∀ j, u < j → j < k → ¬ r.Looks j q) {Y x : ℝ} (O : Obeyed H a d ρ (h k) c Y (p k) (v k) x)
    {X : ℝ} (V : View H a d ρ κ (h t) X (p t) (v t) (p' (t + 1)) (v' (t + 1))) (hw : h t c' = X) : κ c < κ c' := by
  have G := S.geo
  obtain ⟨X₀, V₀⟩ := S.view_ex hu (by omega) hq
  obtain ⟨L₀, hh⟩ := S.view_leg (Q := fun g => ∀ g' ∈ H, κ g' < κ g → h u g' = X₀ - ρ g') hu (by omega) hq V₀ fun g _ hx => hx
  have hd' : ∀ j, u + 1 ≤ j → j ≤ T → ∀ g ∈ H, z j g ≤ h j g := fun j j1 j2 => hd j (by omega) j2
  obtain ⟨L, -⟩ := leg_on S (by omega) uk (by omega) hd' (fun j j1 j2 => hn j (by omega) j2) L₀
  by_cases hY : Y = X₀
  · subst hY
    have hQ := (L.right G O).1
    by_contra hlt
    have hlt : κ c' < κ c := lt_of_le_of_ne (not_lt.1 hlt) fun e => hne (G.key c' hc' c hc e)
    have h1 := hQ c' hc' hlt
    have := G.row c' hc'
    have := stays_low S hc' (by omega) (show u + 1 ≤ t by omega) ht hd' L₀ (by rw [hh c' hc', h1]; linarith) V
    linarith
  · have h1 := ((L.wrong G O).2 hY c' hc' hne).1
    have := stays_low S hc' (by omega) kt ht (fun j j1 j2 => hd j (by omega) j2) L h1 V
    linarith

/-- **After three epochs every signal is read under the leader's own `Ξ`**, for three or more followers of the leader: `a₀` is
the leader's last *Look*, `X` its reading there, and the signal is obeyed at the time `t`. -/
theorem same_reading (h3 : 3 ≤ H.card) {s₁ s₂ s₃ : ℕ} (E₁ : r.Epoch s s₁) (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) {a₀ : ℕ}
    (h₀ : s₃ ≤ a₀) (hq : r.Looks a₀ q) {X : ℝ}
    (V : View H a d ρ κ (h a₀) X (p a₀) (v a₀) (p' (a₀ + 1)) (v' (a₀ + 1))) :
    ∀ t, a₀ < t → t < T → (∀ k, a₀ < k → k < t → ¬ r.Looks k q) → ∀ f ∈ H, ∀ Ξ' x, r.Looks t f →
      Obeyed H a d ρ (h t) f Ξ' (p t) (v t) x → Ξ' = X := by
  have G := S.geo
  have e1 := E₁.1
  have e2 := E₂.1
  have e3 := E₃.1
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro at' tT hn f hf Ξ' x hlf O
  by_contra hne
  have hd := S.down E₁ (by omega)
  obtain ⟨L₀, hh⟩ := S.view_leg (Q := fun _ => True) (by omega) (by omega) hq V fun _ _ _ => trivial
  have hn' : ∀ k, a₀ + 1 ≤ k → k < t → ¬ r.Looks k q := fun k k1 k2 => hn k (by omega) k2
  have hd' : ∀ k, a₀ + 1 ≤ k → k ≤ T → ∀ g ∈ H, z k g ≤ h k g := fun k k1 k2 => hd k (by omega) k2
  obtain ⟨L, low⟩ := leg_on S (by omega) at' tT.le hd' hn' L₀
  have W := (L.wrong G O).2 hne
  -- the leader is not at a signal point under `X`, place and target
  have no : ∀ c ∈ H, ∀ k, a₀ + 1 ≤ k → k ≤ t → On (a c) (d c) X 1 (p k) (v k) → On (a c) (d c) X 1 (p' k) (v' k) → False := by
    intro c hc k k1 k2 o1 o2
    obtain ⟨A, D, W', hD, hN, hp, hv, -⟩ := O
    exact hne (G.at_point hc (stands S (by omega) k2 tT.le (fun j j1 j2 => hn' j (by omega) j2) o1 o2).1 hD hN hp hv)
  -- every other follower waits at the leader's last *Look*, and gets a lower target before it
  have waits : ∀ c ∈ H, c ≠ f → h a₀ c = X := by
    intro c hc hcf
    obtain ⟨w1, w2⟩ := W c hc hcf
    have lt := (L.wrong G O).1
    have lc := low c hc
    rw [hh c hc] at lc
    rcases V.1 c hc with h1 | h1 | ⟨h1, -, h2⟩
    · exact h1
    · exact absurd (le_antisymm (by linarith) lt) hne
    · exfalso
      obtain ⟨-, g, hg, σ, σ', s0, s1, s0', s1', o1, o2, -, c2, -⟩ := id V
      obtain ⟨es, rfl⟩ := G.ray hc hg one_pos s0 h2 o1
      subst es
      have : σ' = 1 := by
        by_contra hx
        exact h1.ne' (c2 (lt_of_le_of_ne s1' hx))
      subst this
      rcases S.step a₀ (by omega) (by omega) with ⟨-, d1, d2, -, -⟩ | ⟨hq'', -⟩ | ⟨hq'', -⟩
      · exact no c hc _ le_rfl at' (by rw [d1, d2]; exact h2) o2
      · exact absurd hq hq''
      · exact absurd hq hq''
  have early : ∀ c ∈ H, c ≠ f → ∃ k Y y, s₂ ≤ k ∧ k < a₀ ∧ Obeyed H a d ρ (h k) c Y (p k) (v k) y := by
    intro c hc hcf
    by_contra hno
    push Not at hno
    have still : ∀ k, s₂ ≤ k → k < t → r.Looks k c → z (k + 1) c = h k c := by
      intro k k1 k2 hl
      rcases S.step k (by omega) (by omega) with ⟨hq', -⟩ | ⟨-, f', hf', hl', -, -, -, -, -, hz⟩ | ⟨-, hn'', -⟩
      · exact absurd (looks_same hl hq' ▸ hc) S.out
      · obtain rfl := looks_same hl hl'
        rcases hz with hz | ⟨Y, O'⟩
        · exact hz
        exfalso
        rcases Nat.lt_trichotomy k a₀ with h4 | rfl | h4
        · exact hno k Y _ k1 h4 O'
        · exact S.out (looks_same hl hq ▸ hc)
        · obtain rfl := ih k k2 h4 (by omega) (fun j j1 j2 => hn j j1 (by omega)) c hc Y _ hl O'
          obtain ⟨Lk, -⟩ := leg_on S (by omega) h4 (by omega) hd' (fun j j1 j2 => hn' j j1 (by omega)) L₀
          rcases (Lk.right G O').2.2.2.2 with h5 | ⟨h5, h6⟩
          · -- the target is the place: then the leader is there as well, or the follower is on its row
            obtain ⟨-, g, hg, σ, σ', s0, s1, s0', s1', o1, o2, c2, -⟩ := Lk
            obtain ⟨A, D, W', hD, hN, hp, hv, -, hdec, -⟩ := O'
            obtain ⟨hs, ha, hd1⟩ := (G.circle hg s0 s1 o1 hD hN hp hv).2.2 rfl
            obtain ⟨rfl, -⟩ := hdec g hg ha hd1
            subst hs
            have : σ' < 1 := lt_of_le_of_ne s1' fun hx => by
              subst hx; exact no g hg k h4 k2.le o1 o2
            have r1 := c2 this
            have r2 := (W g hg hcf).2
            have r3 := (L.wrong G O).1
            have r4 := (leg_on S (by omega) k2.le tT.le (fun j j1 j2 => hd j (by omega) j2)
              (fun j j1 j2 => hn j (by omega) j2) (leg_on S (by omega) h4 (by omega) hd' (fun j j1 j2 => hn' j j1 (by omega)) L₀).1).2 g hg
            exact hne (le_antisymm (by linarith) r3)
          · exact no c hc k h4 k2.le h5 h6
      · exact absurd hl (hn'' c hc)
    have eq := same_height S hc (by omega) E₃ (show s₃ ≤ t by omega) tT.le still
    have h5 := eq a₀ h₀ at'.le
    have h6 := eq t (by omega) le_rfl
    have := (W c hc hcf).1
    linarith [waits c hc hcf]
  obtain ⟨c, hc, c', hc', hcc⟩ := Finset.one_lt_card.1 (show 1 < (H.erase f).card by
    have := Finset.pred_card_le_card_erase (s := H) (a := f); omega)
  rw [Finset.mem_erase] at hc hc'
  have less : ∀ {c c'}, c ∈ H → c ≠ f → c' ∈ H → c' ≠ f → c' ≠ c → κ c < κ c' := by
    intro c c' hc hcf hc' hcf' hne'
    obtain ⟨k, Y, y, k1, k2, O'⟩ := early c hc hcf
    obtain ⟨u₀, v1, v2, v3⟩ := Sys.look_in E₂ q
    obtain ⟨u, u1, u2, u3, u4⟩ := last_look (k := k) ⟨u₀, v1, by omega, v3⟩
    exact order S hc hc' hne' (by omega) u2 k2.le (by omega) (fun j j1 j2 => hd j (by omega) j2) u3 u4 O' V
      (waits c' hc' hcf')
  exact lt_asymm (less hc.2 hc.1 hc'.2 hc'.1 (Ne.symm hcc)) (less hc'.2 hc'.1 hc.2 hc.1 hcc)

end half


/-! ## The gate: who obeys a signal knows all followers of both halves -/

section gate

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i l : Fin n} {b Ξ ρ : ℝ} {z : ℝ × ℝ} {k : ℕ}

/-- **The follower `i` reads at the leader `l` the signal of rank `k` under `Ξ`.**  All other followers of its half are on `Ξ` or
on their rows, the closer ones on their rows; in the other half all but one are, and this one is on its way down while its leader
is at its signal point.  The other leader is on a ray under the same `Ξ`, or on its base column while all others are on their rows. -/
structure Reads (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (b Ξ : ℝ) (l i : Fin n) (k : ℕ) : Prop where
  lead : Leads x b l
  own : Own b (x i).1
  k1 : 1 ≤ k
  k2 : k ≤ (palette col).card
  point : x l = sig n (palette col).card b Ξ (x i).1 k
  top : (x i).2 ≤ Ξ
  half : ∀ g, Foll n (x g).1 → Own b (x g).1 → g ≠ i → (x g).2 = Ξ ∨ (x g).2 = rowOf col Ξ g
  clear : ∀ g, Foll n (x g).1 → Own b (x g).1 → |(x g).1 - b| < |(x i).1 - b| → (x g).2 = rowOf col Ξ g
  other : ∀ g, Foll n (x g).1 → g ≠ i → ((x g).2 = Ξ ∨ (x g).2 = rowOf col Ξ g) ∨ (rowOf col Ξ g < (x g).2 ∧ (x g).2 < Ξ ∧
    ∃ β p, Leads x β p ∧ Own β (x g).1 ∧ β ≠ b ∧ x p = signalFor col x β Ξ g)
  leads : ∀ β p, Leads x β p → β ≠ b → (∃ f, Foll n (x f).1 ∧ Own β (x f).1 ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
      x p = onWay β Ξ (signalFor col x β Ξ f) s) ∨ ((x p).1 = β ∧ ∀ g, Foll n (x g).1 → g ≠ i → (x g).2 = rowOf col Ξ g)

/-- Two points at distance `1/3` from their centres `(0, Ξ)` and `(0, Ξ')`, the second one scaled by `s`. -/
theorem two_circles {A D A' D' s Ξ Ξ' : ℝ} (hD : 0 < D) (hD' : 0 < D') (hN : A ^ 2 + D ^ 2 = 1 / 9) (hN' : A' ^ 2 + D' ^ 2 = 1 / 9)
    (s0 : 0 ≤ s) (s1 : s ≤ 1) (h1 : A = s * A') (h2 : Ξ - D = Ξ' - s * D') : Ξ' ≤ Ξ ∧ Ξ ≤ Ξ' + 1 / 3 := by
  have k1 : (s * D') ^ 2 ≤ D ^ 2 := by
    have : D ^ 2 = 1 / 9 - s ^ 2 * A' ^ 2 := by rw [← hN, h1]; ring
    rw [this]; nlinarith
  have k2 : s * D' ≤ D := by nlinarith [mul_nonneg s0 hD'.le]
  have k3 : D ≤ 1 / 3 := by nlinarith [sq_nonneg A]
  have := mul_nonneg s0 hD'.le
  constructor <;> linarith

/-- **One *Look* that moves a follower while a leader is off its base column**: the signal is read as `Reads` says, by all followers
of both halves, and the new target is between the place and the row of rank `k`. -/
theorem gate_both (h : Team x col e) (hn : 6 ≤ n) (hn2 : ¬ Odd n) (hW : ¬ ∃ H, SevenOver.WaitX x H) (hH : ¬ ∃ H, SevenOver.HomeX x H)
    (hi : Foll n (x i).1) (hT : SevenMixed.Turn col x i ρ z) (hz : z ≠ x i) (hoff : ∃ β p, Leads x β p ∧ (x p).1 ≠ β) :
    ∃ b l Ξ k, Reads col x b Ξ l i k ∧ row Ξ k ≤ z.2 ∧ z.2 ≤ (x i).2 := by
  obtain ⟨Q, σ, β, t, -, hQ, hs, b0, b1, hz', -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have inn : ∀ {g}, Foll n (x g).1 → Inner n (x g).1 := fun hg b hb hw => h.not_foll ⟨hb, hw⟩ hg
  have hu := inn hi
  have stay : t ≠ ((x i).1, 0) := fun h => hz (by rw [hz', h]; exact SevenSpan.way_self (x i) β)
  rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨-, H, hW', -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hu', -⟩⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ hH
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hW
  swap
  · exact absurd hu hu'
  rcases hs with ⟨⟨c₀, hc₀, fc, -, hS⟩, ht⟩ | ⟨-, ht⟩
  swap
  · exact absurd ht stay
  have h' : Team (lower (x i).2 x) col e := Service.team_shift h _
  have hT : tidy n Q = Q := tidy_eq (h'.sees_near hQ)
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ⟨-, b, hb, q, hq, hnear, Ξ, k, ⟨hs1, k1, k2, ho, -, hg⟩, r1, r2, rfl⟩ | ⟨-, ht⟩⟩ | ⟨-, ⟨-, ht⟩ | ⟨hno, -⟩⟩
  · obtain ⟨l, -, rfl⟩ := (hQ q).1 hq
    have hl : Leads x b l := ⟨hb, wide_of_near hnear⟩
    have li : l ≠ i := fun e' => hu b hb (e' ▸ hl.2)
    -- the painted view
    obtain ⟨P, hP⟩ : ∃ P, P = Paint n fc (insert (((x i).1, (0 : ℝ)), c₀) Q) := ⟨_, rfl⟩
    rw [← hP] at hS
    have mF : ∀ {g}, Foll n (x g).1 → g ≠ i → (((x g).1, (x g).2 - (x i).2), col g) ∈ P := fun {g} hg hgi => by
      rw [hP]
      refine Finset.mem_image.2 ⟨_, Finset.mem_insert_of_mem (hQ.mem hgi), ?_⟩
      have : Inner n ((lower (x i).2 x g, col g) : (ℝ × ℝ) × Fin m).1.1 := inn hg
      rw [ite_eq_left this]; rfl
    have mL : ∀ {β p}, Leads x β p → ∃ a, (((x p).1, (x p).2 - (x i).2), a) ∈ P := fun {β p} hp => by
      rw [hP]
      exact ⟨_, Finset.mem_image.2 ⟨_, Finset.mem_insert_of_mem (hQ.mem fun e' => hu β hp.1 (e' ▸ hp.2)), rfl⟩⟩
    have all : ∀ q ∈ P, q = (((x i).1, (0 : ℝ)), if Inner n (x i).1 then c₀ else fc ((x i).1, 0)) ∨
        ∃ j, j ≠ i ∧ q = (((x j).1, (x j).2 - (x i).2), if Inner n (x j).1 then col j else fc ((x j).1, (x j).2 - (x i).2)) := by
      intro q hq
      rw [hP] at hq
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
      rcases Finset.mem_insert.1 hq' with rfl | hq'
      · exact .inl rfl
      · obtain ⟨j, hj, rfl⟩ := (hQ q').1 hq'
        exact .inr ⟨j, hj, rfl⟩
    have s1 : (x l).1 = (sig n (palette col).card b Ξ (x i).1 k).1 := by have h9 := congrArg Prod.fst hs1; exact h9
    have s2 : (x l).2 - (x i).2 = (sig n (palette col).card b Ξ (x i).1 k).2 := by have h9 := congrArg Prod.snd hs1; exact h9
    obtain ⟨σ, A, D, hσ, hA0, hD, hN, -, F⟩ := sig_form hb (h.onCol hi) ho hi k1 k2
    rw [F Ξ] at s1 s2
    simp only at s1 s2
    have sq : ∀ {σ : ℝ}, (σ = 1 ∨ σ = -1) → ∀ y : ℝ, (σ * y) ^ 2 = y ^ 2 := by
      rintro σ (rfl | rfl) y <;> ring
    have hx : (x l).1 ≠ b := by rw [s1]; rcases hσ with rfl | rfl <;> intro h9 <;> linarith
    -- another follower of the same half
    obtain ⟨g, hgm, hgi⟩ := Finset.exists_mem_ne (show 1 < (halfOf x b).card by have := half_two h hn2 hn hb; omega) i
    obtain ⟨hgf, hgo⟩ := mem_half.1 hgm
    have good : ∀ g, Foll n (x g).1 → Own b (x g).1 → g ≠ i → (x g).2 - (x i).2 = Ξ ∨ (x g).2 - (x i).2 = rowOf col Ξ g :=
      fun g hgf hgo hgi => hg _ (hQ.mem hgi) hgf hgo fun e' => hgi (h.foll_inj hgf hi (by have := congrArg Prod.fst e'; exact this))
    -- what the gate says, with its own reading
    obtain ⟨hSn, Ξ₀, hSr⟩ := hS
    obtain ⟨hR, hF, hO⟩ : Reach n (palette col) P b Ξ₀ ((x l).1, (x l).2 - (x i).2) ∧
        (∀ g, Foll n (x g).1 → g ≠ i → ((x g).2 - (x i).2 = Ξ₀ ∨ (x g).2 - (x i).2 = rowOf col Ξ₀ g) ∨
          Descends n (palette col) P Ξ₀ (((x g).1, (x g).2 - (x i).2), col g)) ∧
        ∀ β p, Leads x β p → Reach n (palette col) P β Ξ₀ ((x p).1, (x p).2 - (x i).2) ∨
          ((x p).1 = β ∧ ∀ g, Foll n (x g).1 → g ≠ i → (x g).2 - (x i).2 = rowOf col Ξ₀ g) := by
      obtain ⟨al, hal⟩ := mL hl
      rcases hSr with ⟨-, I2, I3⟩ | ⟨I1, I2⟩
      · exact ⟨I3 b hb _ hal hl.2, fun g hgf hgi => I2 _ (mF hgf hgi) hgf, fun β p hp => by
          obtain ⟨ap, hap⟩ := mL hp
          exact .inl (I3 β hp.1 _ hap hp.2)⟩
      · obtain ⟨hr, hR⟩ : (∀ q ∈ P, Foll n q.1.1 → Right (palette col) Ξ₀ q) ∧
            Reach n (palette col) P b Ξ₀ ((x l).1, (x l).2 - (x i).2) := by
          rcases I2 b hb _ hal hl.2 with ⟨-, h1, -⟩ | h1 | ⟨h1, -⟩ | ⟨hr, h1 | ⟨-, h1, -⟩⟩
          · exact absurd h1 hx
          · exact absurd (congrArg Prod.fst h1) hx
          · exact absurd h1 hx
          · exact ⟨hr, h1⟩
          · exact absurd h1 hx
        have hr' : ∀ g, Foll n (x g).1 → g ≠ i → (x g).2 - (x i).2 = rowOf col Ξ₀ g := fun g hgf hgi => hr _ (mF hgf hgi) hgf
        refine ⟨hR, fun g hgf hgi => .inl (.inr (hr' g hgf hgi)), fun β p hp => ?_⟩
        obtain ⟨ap, hap⟩ := mL hp
        rcases I2 β hp.1 _ hap hp.2 with ⟨-, h1, -⟩ | h1 | ⟨h1, -⟩ | ⟨-, h1 | ⟨-, h1, -⟩⟩
        · exact .inr ⟨h1, hr'⟩
        · exact .inl (.inl h1)
        · exact .inr ⟨h1, hr'⟩
        · exact .inl h1
        · exact .inr ⟨h1, hr'⟩
    -- the leader is on the circle about `(b, Ξ)`, so a signal under `Ξ₀` for a third one gives `Ξ = Ξ₀`
    have atp : ∀ {g β p}, Foll n (x g).1 → Leads x β p → Own β (x g).1 → β = b →
        ((x p).1, (x p).2 - (x i).2) = signalFor col x β Ξ₀ g → Ξ₀ = Ξ := by
      intro g β p hgf hp hgo' hβ hpt
      subst hβ
      obtain rfl := h.lead_one hp hl
      obtain ⟨σ', A', D', hσ', -, hD', hN', -, F'⟩ := h.signal_form (col := col) hb hgf hgo'
      rw [F' Ξ₀] at hpt
      have a1 : (x p).1 = β + σ' * A' := congrArg Prod.fst hpt
      have a2 : (x p).2 - (x i).2 = Ξ₀ - D' := congrArg Prod.snd hpt
      have a3 : A ^ 2 = A' ^ 2 := by rw [← sq hσ A, ← sq hσ' A']; congr 1; linarith
      have a4 : (D - D') * (D + D') = 0 := by linear_combination hN - hN' - a3
      rcases mul_eq_zero.1 a4 with a5 | a5 <;> linarith
    have desc : ∀ {g}, Foll n (x g).1 → g ≠ i → Descends n (palette col) P Ξ₀ (((x g).1, (x g).2 - (x i).2), col g) →
        rowOf col Ξ₀ g < (x g).2 - (x i).2 ∧ (x g).2 - (x i).2 < Ξ₀ ∧ ∃ β p, Leads x β p ∧ Own β (x g).1 ∧
          ((x p).1, (x p).2 - (x i).2) = signalFor col x β Ξ₀ g := by
      rintro g hgf hgi ⟨β, hβ, ho', ⟨h1, h2⟩, q, hq, hw, h3⟩
      rcases all q hq with rfl | ⟨p, -, rfl⟩
      · exact absurd hw (hu β hβ)
      · exact ⟨h1, h2, β, p, ⟨hβ, hw⟩, ho', h3⟩
    -- the ray of the leader under `Ξ₀`
    obtain ⟨q, hqP, hqf, hqo, ⟨s, s0, s1', a1, a2⟩, hcl⟩ := hR.resolve_left fun h1 => hx (congrArg Prod.fst h1)
    have hqc : OnCol n q.1.1 ∧ q.2 ∈ palette col := by
      rcases all q hqP with rfl | ⟨j, -, rfl⟩
      · exact ⟨h.onCol hi, by simp only [hu, ite_true]; exact hc₀⟩
      · have hj : Foll n (x j).1 := hqf
        exact ⟨h.onCol hj, by simp only [inn hj, ite_true]; exact mem_palette col j⟩
    obtain ⟨σ', A', D', hσ', -, hD', hN', -, F'⟩ := sig_form hb hqc.1 hqo hqf (rk_pos hqc.2) (rk_le (palette col) q.2)
    unfold sigOf at a1 a2
    rw [F' Ξ₀] at a1 a2
    simp only at a1 a2
    obtain ⟨c1, c2⟩ := two_circles (Ξ := Ξ) (Ξ' := Ξ₀) (A := σ * A) (A' := σ' * A') hD hD' (by rw [sq hσ, hN]) (by rw [sq hσ', hN'])
      s0 s1' (by linarith) (by linarith)
    obtain rfl : Ξ₀ = Ξ := by
      have hr := rowOf_le col 0 g
      have hr1 : ∀ Y, rowOf col Y g = Y + rowOf col 0 g := fun Y => by unfold rowOf row; ring
      rcases hF g hgf hgi with h1 | h1
      · rcases good g hgf hgo hgi with h2 | h2 <;> rcases h1 with h1 | h1 <;> rw [hr1] at * <;> linarith
      · obtain ⟨-, -, β, p, hp, ho', h3⟩ := desc hgf hgi h1
        exact atp hgf hp ho' (own_unique hp.1 hb (h.onCol hgf) ho' hgo) h3
    -- the ray is that of the follower that looks
    have hqi : q.1.1 = (x i).1 := by
      rcases all q hqP with rfl | ⟨j, hj, rfl⟩
      · rfl
      · exfalso
        have hjf : Foll n (x j).1 := hqf
        refine hj (h.way_decode (Ξ := Ξ₀) (s := s) (k := k) hb hjf hqo hi ho s0 s1' k1 k2 ?_).2.1
        have hc : (if Inner n (x j).1 then col j else fc ((x j).1, (x j).2 - (x i).2)) = col j := ite_eq_left (inn hjf)
        simp only [hc] at F'
        show onWay b Ξ₀ (sig n (palette col).card b Ξ₀ (x j).1 (rk (palette col) (col j))) s = _
        rw [F' Ξ₀, F Ξ₀]
        refine Prod.ext ?_ ?_
        · show b + s * (b + σ' * A' - b) = b + σ * A; linarith
        · show Ξ₀ + s * (Ξ₀ - D' - Ξ₀) = Ξ₀ - D; linarith
    have up : ∀ g, rowOf col (Ξ₀ + (x i).2) g = rowOf col Ξ₀ g + (x i).2 := fun g => by unfold rowOf row; ring
    have sup : ∀ {β : ℝ} {g : Fin n} {p : ℝ × ℝ}, (p.1, p.2 - (x i).2) = signalFor col x β Ξ₀ g →
        p = signalFor col x β (Ξ₀ + (x i).2) g := fun {β g p} h1 => by
      have a1 := congrArg Prod.fst h1
      have a2 := congrArg Prod.snd h1
      unfold signalFor sig at a1 a2 ⊢
      simp only at a1 a2 ⊢
      exact Prod.ext a1 (by simp only; linarith)
    have ez : z.2 = (x i).2 + β * row Ξ₀ k := by rw [hz']; unfold partWay; simp only; ring
    have er : row (Ξ₀ + (x i).2) k = row Ξ₀ k + (x i).2 := by unfold row; ring
    refine ⟨b, l, Ξ₀ + (x i).2, k, ⟨hl, ho, k1, k2, ?_, by linarith, fun g hgf hgo hgi => ?_, fun g hgf hgo hlt => ?_,
      fun g hgf hgi => ?_, fun β p hp hβ => ?_⟩, by rw [er, ez]; nlinarith, by rw [ez]; nlinarith⟩
    · rw [F]; exact Prod.ext s1 (by simp only; linarith)
    · rw [up]; exact (good g hgf hgo hgi).imp (fun h1 => by linarith) fun h1 => by linarith
    · have hgi : g ≠ i := fun e' => by rw [e'] at hlt; exact lt_irrefl _ hlt
      have : (x g).2 - (x i).2 = rowOf col Ξ₀ g := hcl _ (mF hgf hgi) hgf hgo (by rw [hqi]; exact hlt)
      rw [up]; linarith
    · rw [up]
      rcases hF g hgf hgi with h1 | h1
      · exact .inl (h1.imp (fun h1 => by linarith) fun h1 => by linarith)
      · by_cases hgo : Own b (x g).1
        · exact .inl ((good g hgf hgo hgi).imp (fun h1 => by linarith) fun h1 => by linarith)
        · obtain ⟨h2, h3, β, p, hp, ho', h4⟩ := desc hgf hgi h1
          exact .inr ⟨by linarith, by linarith, β, p, hp, ho', fun e' => hgo (e' ▸ ho'), sup h4⟩
    · rcases hO β p hp with h1 | ⟨h1, h2⟩
      swap
      · exact .inr ⟨h1, fun g hgf hgi => by rw [up]; linarith [h2 g hgf hgi]⟩
      left
      rcases h1 with h1 | ⟨q', hq', hqf', hqo', ⟨s', t0, t1, d1, d2⟩, -⟩
      · obtain ⟨f, hff, hfo, -⟩ := h.served_ne hp.1 i
        have e1 : (x p).1 = β := congrArg Prod.fst h1
        have e2 : (x p).2 - (x i).2 = Ξ₀ := congrArg Prod.snd h1
        exact ⟨f, hff, hfo, 0, le_rfl, zero_le_one, by rw [onWay_zero]; exact Prod.ext e1 (by simp only; linarith)⟩
      · rcases all q' hq' with rfl | ⟨j, -, rfl⟩
        · exact absurd (own_unique hp.1 hb (h.onCol hi) hqo' ho) hβ
        · have hj : Foll n (x j).1 := hqf'
          have hc : (if Inner n (x j).1 then col j else fc ((x j).1, (x j).2 - (x i).2)) = col j := ite_eq_left (inn hj)
          unfold sigOf at d1 d2
          simp only [hc] at d1 d2
          refine ⟨j, hj, hqo', s', t0, t1, ?_⟩
          unfold onWay signalFor
          refine Prod.ext ?_ ?_
          · show (x p).1 = β + s' * ((sig n (palette col).card β (Ξ₀ + (x i).2) (x j).1 (rk (palette col) (col j))).1 - β)
            unfold sig at d1 ⊢
            simp only at d1 ⊢
            linarith
          · show (x p).2 = Ξ₀ + (x i).2 + s' * ((sig n (palette col).card β (Ξ₀ + (x i).2) (x j).1
              (rk (palette col) (col j))).2 - (Ξ₀ + (x i).2))
            unfold sig at d2 ⊢
            simp only at d2 ⊢
            linear_combination d2
  · exact absurd ht stay
  · exact absurd ht stay
  · obtain ⟨β, p, hp, hne⟩ := hoff
    exact absurd ⟨β, hp.1, _, hQ.mem fun e' => hu β hp.1 (e' ▸ hp.2), hp.2, hne⟩ hno

end gate


/-! ## From places to numbers -/

section numbers

variable {n m : ℕ} {x x₀ : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i l : Fin n} {b Ξ ρ : ℝ} {z : ℝ × ℝ} {k : ℕ}

/-- For even `n ≥ 8` every leader has three followers. -/
theorem half_three (h : Team x col e) (ho : ¬ Odd n) (hn : 8 ≤ n) (hb : Base n b) : 3 ≤ (halfOf x b).card := by
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  have hr : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have key : ∃ g : Fin 3 → ℕ, Function.Injective g ∧ ∀ j, g j < n ∧ ¬ Base n ((g j : ℝ) - half n) ∧ Own b ((g j : ℝ) - half n) := by
    rcases (base_even ho).1 hb with rfl | rfl
    · refine ⟨fun j => n - 4 + j, fun j j' h1 => Fin.ext (by simp only at h1; omega), fun j => ?_⟩
      obtain ⟨y, hy⟩ : ∃ y, y = n - 4 + (j : ℕ) := ⟨_, rfl⟩
      have hj := j.isLt
      have a1 : n ≤ y + 4 := by omega
      have a2 : y + 2 ≤ n := by omega
      have a1 : (n : ℝ) ≤ y + 4 := by exact_mod_cast a1
      have a2 : (y : ℝ) + 2 ≤ n := by exact_mod_cast a2
      simp only [← hy]
      refine ⟨by omega, ?_, ?_⟩
      · rw [base_even ho, hh]; rintro (e | e) <;> linarith
      · unfold Own; rw [hh]; exact mul_nonneg (by linarith) (by linarith)
    · refine ⟨fun j => 1 + j, fun j j' h1 => Fin.ext (by simp only at h1; omega), fun j => ?_⟩
      obtain ⟨y, hy⟩ : ∃ y, y = 1 + (j : ℕ) := ⟨_, rfl⟩
      have hj := j.isLt
      have a1 : 1 ≤ y := by omega
      have a2 : y ≤ 3 := by omega
      have a1 : (1 : ℝ) ≤ y := by exact_mod_cast a1
      have a2 : (y : ℝ) ≤ 3 := by exact_mod_cast a2
      simp only [← hy]
      refine ⟨by omega, ?_, ?_⟩
      · rw [base_even ho, hh]; rintro (e | e) <;> linarith
      · unfold Own; rw [hh]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  obtain ⟨g, hg, hi⟩ := key
  choose f hf ef using fun j => h.foll_at (hi j).1 (hi j).2.1
  have inj : Function.Injective f := fun j j' h1 => hg (by
    have := (ef j).symm.trans ((congrArg (fun y => (x y).1) h1).trans (ef j'))
    exact_mod_cast (by linarith : (g j : ℝ) = g j'))
  have := Finset.card_le_card (show Finset.univ.image f ⊆ halfOf x b from fun y hy => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    exact mem_half.2 ⟨hf j, by rw [ef j]; exact (hi j).2.2⟩)
  rwa [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin] at this

/-- `Reads` in the numbers of the half of `b`. -/
theorem obeyed_of (h₀ : Team x₀ col e) (h : Team x col e) (hi : Foll n (x i).1) (R : Reads col x b Ξ l i k) {y : ℝ}
    (h1 : row Ξ k ≤ y) (h2 : y ≤ (x i).2) : Obeyed (halfOf x₀ b) (sigA col x₀ b) (sigD col x₀ b) (below col) (fun g => (x g).2) i Ξ
      ((x l).1 - b) (x l).2 y := by
  obtain ⟨σ, a, d, hσ, ha, hd, hn, -, hs⟩ := sig_form R.lead.1 (h.onCol hi) R.own hi R.k1 R.k2
  have hs' := R.point.trans (hs Ξ)
  refine ⟨σ * a, d, k + 1 / 2, hd, ?_, by simp only [hs']; ring, by simp only [hs'], fun g hg hgf => ?_, fun g hg h9 h10 => ?_,
    R.top, h1, h2⟩
  · have : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rw [mul_pow, this, one_mul, hn]
  · obtain ⟨a1, a2⟩ := (same_half h₀ h).1 hg
    exact R.half g a1 a2 hgf
  · obtain ⟨a1, a2⟩ := (same_half h₀ h).1 hg
    obtain ⟨-, e1, e2⟩ := h.way_decode (Ξ := Ξ) R.lead.1 a1 a2 hi R.own zero_le_one le_rfl R.k1 R.k2 (by
      rw [onWay_one, h₀.same_signal h (mem_half.1 hg).1, signal_at, h9, h10, hs Ξ])
    subst e1
    exact ⟨rfl, by unfold below; rw [e2]⟩

/-- The leader `l` can read `Ξ` in its view: as a service or as a final phase, for some own colour. -/
def LeadReads (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l : Fin n) (Ξ : ℝ) : Prop :=
  (∃ a, InService n (palette col) (seenBy col x l a) Ξ) ∨ ∃ a ∈ palette col, InFinal n (palette col) (seenBy col x l a) Ξ

/-- **A final phase seen from off the base column** is a view of a service whose followers are all on their rows, and the leader
goes inwards on its ray. -/
theorem final_view (h₀ : Team x₀ col e) (h : Team x col e) (ho : ¬ Odd n) (hl : Leads x b l) (hT : SevenMixed.Turn col x l ρ z)
    (hH : ¬ ∃ H, SevenOver.HomeX x H) (hW : ¬ ∃ H, SevenOver.WaitX x H) (hin : ∀ b l, Leads x b l → ¬ Outside b (x l).1)
    {a : Fin m} (ha : a ∈ palette col) (hI : InFinal n (palette col) (seenBy col x l a) Ξ) (hx : (x l).1 ≠ b) :
    View (halfOf x₀ b) (sigA col x₀ b) (sigD col x₀ b) (below col) (far x₀ b) (fun g => (x g).2) Ξ
      ((x l).1 - b) (x l).2 (z.1 - b) z.2 := by
  obtain ⟨h3, f, hf, hfo, s, s0, s1, e1⟩ := SevenSeenOver.off_ray hI (fun f hf e' => h.not_foll hl (e' ▸ hf)) hl hx
  obtain ⟨zt, β, b0, b1, hz, -, hc⟩ := SevenSeenOver.lead_go h ho hl hT hH hW hin ha hI ⟨f, hf, h3 f hf⟩
  have hzt : zt = (b, Ξ) := by
    rcases hc with ⟨-, h1⟩ | ⟨h1, -⟩
    · exact h1
    · exact absurd h1 hx
  have rows : ∀ g, Foll n (x g).1 → (x g).2 = Ξ - below col g := fun g hg => by
    have := h3 g hg
    unfold gap at this
    rw [row_at] at this; linarith
  have hm := (same_half (b := b) h₀ h).2 ⟨hf, hfo⟩
  have sg : signalFor col x₀ b Ξ f = signalFor col x b Ξ f := (h₀.same_signal h (mem_half.1 hm).1).symm
  have e2 : z = onWay b Ξ (signalFor col x b Ξ f) ((1 - β) * s) := by
    rw [hz, hzt]
    conv_lhs => rw [e1]
    rw [← onWay_zero b Ξ (signalFor col x b Ξ f), mix_onWay]
    congr 1; ring
  refine ⟨fun g hg => .inr (.inl (rows g ((same_half h₀ h).1 hg).1)), f, hm, s, (1 - β) * s, s0, s1,
    mul_nonneg (sub_nonneg.2 b1) s0, by nlinarith, on_iff.2 (by rw [sg]; exact e1), on_iff.2 (by rw [sg]; exact e2),
    fun hlt => by nlinarith, fun _ => rows f hf, fun _ g hg _ => rows g ((same_half h₀ h).1 hg).1⟩

end numbers

/-! ## Signals in a run -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' : ℝ} {l l' : Fin w.1.n} {s T : ℕ}

/-- **The signal that `f` obeys at the time `t` is right**, and `l` is the leader that gives it: it is read under a `Ξ` that `l`
can read in the view of its last *Look*, at the time `u` (`LeadReads`, for some own colour); it has the rank of the true colour of `f`; the new target of `f` is not below its row;
and `l` stays at the signal point at least until its next *Look*. -/
def RightSignal (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l : Fin w.1.n) (t : ℕ) (f : Fin w.1.n) : Prop :=
  ∃ Ξ u, u < t ∧ r.Looks u l ∧ (∀ k, u < k → k < t → ¬ r.Looks k l) ∧ LeadReads w.1.col (plc r α c u) l Ξ ∧
    Reads w.1.col (plc r α c t) b Ξ l f (rk (palette w.1.col) (w.1.col f)) ∧ rowOf w.1.col Ξ f ≤ (tgt r α c (t + 1) f).2 ∧
    ∀ t', t ≤ t' → (∀ k, t ≤ k → k < t' → ¬ r.Looks k l) → plc r α c t' l = signalFor w.1.col (plc r α c t) b Ξ f

/-- **A stretch that is plain for the leader `l`**: each of its views is a service, or a final phase seen from off its base column;
and none of its own followers obeys a last signal.  Nothing is asked of the views of the other leader.  Also asked: `n ≥ 8`, the two
leaders (`Duo`), both leaders within `1/3` of their base columns and not outside (`near`), and no waiting state and no homecoming
at any time of the stretch (`quiet`). -/
structure Plain (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ)
    (l l' : Fin w.1.n) (s T : ℕ) : Prop where
  duo : Duo r α c e b b' l l'
  n8 : 8 ≤ w.1.n
  near : ∀ t, s ≤ t → t ≤ T → ∀ β p, Leads (plc r α c t) β p →
    (|(plc r α c t p).1 - β| < 1 / 3 ∧ |(tgt r α c t p).1 - β| < 1 / 3) ∧ ¬ Outside β (plc r α c t p).1
  quiet : ∀ t, s ≤ t → t ≤ T → (¬ ∃ H, SevenOver.WaitX (plc r α c t) H) ∧ ¬ ∃ H, SevenOver.HomeX (plc r α c t) H
  view : ∀ t, s ≤ t → t < T → r.Looks t l →
    (∃ a Ξ, InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l a) Ξ) ∨ SeesFinal r α c t l
  column : ∀ t, s ≤ t → t < T → r.Looks t l → SeesFinal r α c t l → (plc r α c t l).1 ≠ b
  sign : ∀ t, s ≤ t → t < T → ∀ g, Own b (plc r α c t g).1 → ¬ LastSignal r α c t g

namespace Plain

variable (B : Plain r α c e b b' l l' s T)

include B

theorem team {t : ℕ} (h1 : s ≤ t) (h2 : t ≤ T) : Team (plc r α c t) w.1.col e := by
  refine ⟨B.duo.n5, fun j => ?_, B.duo.two, w.2.2.2⟩
  rcases B.duo.cells t j with ⟨hb, hw⟩ | h
  · exact .inl ⟨hb, (B.near t h1 h2 _ j ⟨hb, hw⟩).1.1⟩
  · exact .inr h

/-- One *Look* of the leader, in the numbers of its half. -/
theorem look {t : ℕ} (h1 : s ≤ t) (h2 : t < T) (hq : r.Looks t l) : ∃ Ξ, LeadReads w.1.col (plc r α c t) l Ξ ∧
    View (halfOf (plc r α c s) b) (sigA w.1.col (plc r α c s) b) (sigD w.1.col (plc r α c s) b) (below w.1.col)
      (far (plc r α c s) b) (fun g => (plc r α c t g).2) Ξ ((plc r α c t l).1 - b) (plc r α c t l).2
      ((tgt r α c (t + 1) l).1 - b) (tgt r α c (t + 1) l).2 := by
  have D := B.duo
  have h₀ := B.team le_rfl (h1.trans h2.le)
  have h := B.team h1 h2.le
  obtain ⟨-, -, hT⟩ := D.look hq
  obtain ⟨q1, q2⟩ := B.quiet t h1 h2.le
  by_cases hF : SeesFinal r α c t l
  · obtain ⟨a, ha, Ξ, hI⟩ := id hF
    exact ⟨Ξ, .inr ⟨a, ha, hI⟩, final_view h₀ h D.even (D.lead t) hT q2 q1 (fun β p hp => (B.near t h1 h2.le β p hp).2) ha hI
      (B.column t h1 h2 hq hF)⟩
  · obtain ⟨a, Ξ, hI⟩ := (B.view t h1 h2 hq).resolve_right hF
    obtain ⟨S, O⟩ := lead_look h (D.lead t) hT hI hF
    have V := view_of h₀ h (D.lead t) S O fun j hj => Function.update_of_ne hj _ _
    rw [Function.update_self] at V
    exact ⟨Ξ, .inl ⟨a, hI⟩, V⟩

/-- **The events of the half of `l`** are those of `Sys`. -/
theorem sys (hsT : s ≤ T) : Sys r (halfOf (plc r α c s) b) l (sigA w.1.col (plc r α c s) b) (sigD w.1.col (plc r α c s) b)
    (below w.1.col) (far (plc r α c s) b) (fun t g => (plc r α c t g).2) (fun t g => (tgt r α c t g).2)
    (fun t => (plc r α c t l).1 - b) (fun t => (plc r α c t l).2) (fun t => (tgt r α c t l).1 - b) (fun t => (tgt r α c t l).2)
    s T := by
  have D := B.duo
  have h₀ := B.team le_rfl hsT
  have hn := B.n8
  refine ⟨geo_of h₀ D.even (by omega) (D.lead s).1, fun hm => h₀.not_foll (D.lead s) (mem_half.1 hm).1, fun t h1 h2 => ?_⟩
  have h := B.team h1 h2.le
  have keep : ∀ i, ¬ r.Looks t i → tgt r α c (t + 1) i = tgt r α c t i := fun i hi => by
    rcases D.one t i with ⟨β, -, -, -, h2⟩ | h'
    · exact h2
    · exact absurd h'.1 hi
  by_cases hq : r.Looks t l
  · obtain ⟨-, x2, -⟩ := D.look hq
    obtain ⟨Ξ, -, V⟩ := B.look h1 h2 hq
    refine .inl ⟨hq, by simp only [x2], by simp only [x2], fun g hg => ⟨by simp only [x2], ?_⟩, Ξ, V⟩
    show (tgt r α c (t + 1) g).2 = (tgt r α c t g).2
    rw [keep g fun hx => h₀.not_foll (D.lead s) (looks_same hx hq ▸ (mem_half.1 hg).1)]
  by_cases hf : ∃ f ∈ halfOf (plc r α c s) b, r.Looks t f
  · obtain ⟨f, hf, hlf⟩ := hf
    obtain ⟨-, x2, hT⟩ := D.look hlf
    obtain ⟨hff, hfo⟩ := (same_half h₀ h).1 hf
    refine .inr (.inl ⟨hq, f, hf, hlf, by simp only [x2], by simp only [x2], by simp only [keep l hq], by simp only [keep l hq],
      fun g hg => ⟨by simp only [x2], fun hgf => ?_⟩, ?_⟩)
    · have hx : ¬ r.Looks t g := fun hx => hgf (looks_same hx hlf)
      exact ⟨hx, by simp only [keep g hx]⟩
    by_cases hm : tgt r α c (t + 1) f = plc r α c t f
    · exact .inl (by simp only [hm])
    obtain ⟨q1, q2⟩ := B.quiet t h1 h2.le
    have hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β := by
      by_contra hno
      push Not at hno
      exact B.sign t h1 h2 f hfo ⟨hff, ⟨hlf, hm⟩, hno⟩
    obtain ⟨b₁, l₁, Ξ, k, R, r1, r2⟩ := gate_both h (by omega) D.even q1 q2 hff hT hm hoff
    obtain rfl := own_unique (D.lead t).1 R.lead.1 (h.onCol hff) hfo R.own
    obtain rfl := h.lead_one (D.lead t) R.lead
    exact .inr ⟨Ξ, obeyed_of h₀ h hff R r1 r2⟩
  · push Not at hf
    refine .inr (.inr ⟨hq, hf, ?_, fun g hg => ?_⟩)
    · rcases D.one t l with ⟨β, b0, b1, x1, x2⟩ | h'
      · refine ⟨β, b0, b1, ?_, ?_, by simp only [x2], by simp only [x2]⟩
        · simp only [x1]; unfold partWay; simp only; ring
        · simp only [x1]; unfold partWay; simp only
      · exact absurd h'.1 hq
    · rcases D.one t g with ⟨β, b0, b1, x1, x2⟩ | h'
      · refine ⟨β, b0, b1, ?_, by simp only [x2]⟩
        simp only [x1]; unfold partWay; simp only
      · exact absurd h'.1 (hf g hg)

/-- **In a plain stretch every signal of `l` is right after four epochs.** -/
theorem right {m t : ℕ} {f : Fin w.1.n} (hE : r.EpochsBetween 4 s m) (h1 : m ≤ t) (h2 : t < T)
    (hf : Foll w.1.n (plc r α c t f).1) (ho : Own b (plc r α c t f).1) (hM : SevenNoSink.Moves r α c t f)
    (hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) : RightSignal r α c b l t f := by
  have D := B.duo
  have hn := B.n8
  obtain ⟨s₁, E₁, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨s₂, E₂, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨s₃, E₃, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨s₄, E₄, hE, l4⟩ := Sys.split_epoch hE
  have e1 := E₁.1
  have e2 := E₂.1
  have e3 := E₃.1
  have e4 := E₄.1
  have h₀ := B.team le_rfl (show s ≤ T by omega)
  have h := B.team (show s ≤ t by omega) h2.le
  have S := B.sys (show s ≤ T by omega)
  obtain ⟨u₀, v1, v2, v3⟩ := Sys.look_in E₄ l
  obtain ⟨u, u1, u2, u3, u4⟩ := last_look (k := t) ⟨u₀, v1, by omega, v3⟩
  obtain ⟨X, hX, V⟩ := B.look (show s ≤ u by omega) (show u < T by omega) u3
  obtain ⟨-, x2, hT⟩ := D.look hM.1
  obtain ⟨q1, q2⟩ := B.quiet t (by omega) h2.le
  obtain ⟨b₁, l₁, Ξ, k, R, r1, r2⟩ := gate_both h (by omega) D.even q1 q2 hf hT hM.2 hoff
  obtain rfl := own_unique (D.lead t).1 R.lead.1 (h.onCol hf) ho R.own
  obtain rfl := h.lead_one (D.lead t) R.lead
  have O := obeyed_of h₀ h hf R r1 r2
  have hm := (same_half (b := b) h₀ h).2 ⟨hf, ho⟩
  obtain rfl := same_reading S (half_three h₀ D.even hn (D.lead s).1) E₁ E₂ E₃ u1 u3 V t u2 h2 u4 f hm Ξ _ hM.1 O
  obtain ⟨L₀, -⟩ := S.view_leg (Q := fun _ => True) (by omega) (by omega) u3 V fun _ _ _ => trivial
  obtain ⟨L, -⟩ := leg_on S (by omega) u2 h2.le (fun k k1 k2 => S.down E₁ (by omega) k (by omega) k2)
    (fun k k1 k2 => u4 k (by omega) k2) L₀
  obtain ⟨-, r3, -, -, r5⟩ := L.right S.geo O
  -- the target is not the place, and both are in one column
  have hcol : (tgt r α c (t + 1) f).1 = (plc r α c t f).1 := by
    have hi : Inner w.1.n (plc r α c t f).1 := fun β hb hw => h.not_foll ⟨hb, hw⟩ hf
    have hc : Cells (tgt r α c (t + 1)) e := fun j => ((D.stay (t + 1)).2 j).2
    rw [Settle.inner_at D.n5 hc (Settle.same_inner D.n5 (D.cells t) hc hi), Settle.inner_at D.n5 (D.cells t) hi]
  obtain ⟨o1, o2⟩ := r5.resolve_left fun hx => hM.2 (Prod.ext hcol hx)
  have p1 := on_iff.1 o1
  have p2 := on_iff.1 o2
  rw [onWay_one, ← h₀.same_signal h (mem_half.1 hm).1] at p1 p2
  have hk : k = rk (palette w.1.col) (w.1.col f) := (h.way_decode (Ξ := Ξ) (D.lead t).1 hf ho hf ho zero_le_one le_rfl R.k1 R.k2 (by
    rw [onWay_one, ← p1]; exact R.point)).2.2
  subst hk
  refine ⟨Ξ, u, u2, u3, u4, hX, R, r1, fun t' t1 hn' => ?_⟩
  have stand : plc r α c t' l = signalFor w.1.col (plc r α c t) b Ξ f ∧ tgt r α c t' l = signalFor w.1.col (plc r α c t) b Ξ f := by
    induction t', t1 using Nat.le_induction with
    | base => exact ⟨p1, p2⟩
    | succ t' t1 ih =>
      obtain ⟨i1, i2⟩ := ih fun k k1 k2 => hn' k k1 (by omega)
      obtain ⟨β, -, -, x3, x4⟩ := (D.one t' l).resolve_right fun hx => hn' t' t1 (by omega) hx.1
      exact ⟨by rw [x3, i1, i2, SevenSeenInside.way_rest], by rw [x4, i2]⟩
  exact stand.1

end Plain

/-- **After four epochs a signal is right, or something other than a service happened in the same half before it**, even `n ≥ 8`,
under the hypotheses `Seen` and `Inside` of `InsideEnds`.  A follower `f` obeys at the time `t` while a leader is off its base
column.  Then the leader `l` of its half gives the signal, and the signal is right, or since the time `s` the leader `l` has seen a
final phase from its base column, or since the time `s` a follower of `l` has obeyed a last signal.  The start `s` of the window
is any time four epochs before `t`. -/
theorem right_or_last (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 8 ≤ w.1.n) (ho : ¬ Odd w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (hS : ∀ l, SevenStartEnds.Seen r α c s T l)
    (hI : ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t)
    {m t : ℕ} (hE : r.EpochsBetween 4 s m) (h1 : m ≤ t) (h3 : t < T) {f : Fin w.1.n} (hf : Foll w.1.n (plc r α c t f).1)
    (hM : SevenNoSink.Moves r α c t f) (hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) :
    ∃ b l, Leads (plc r α c t) b l ∧ Own b (plc r α c t f).1 ∧ (RightSignal r α c b l t f ∨
      (∃ u, s ≤ u ∧ u < t ∧ r.Looks u l ∧ SeesFinal r α c u l ∧ (plc r α c u l).1 = b) ∨
      ∃ u g, s ≤ u ∧ u < t ∧ Own b (plc r α c u g).1 ∧ LastSignal r α c u g) := by
  have sm := epochs_le hE
  obtain ⟨e, b, b', l, l', D, hN, hQ, hV⟩ := stretch hδ hr (by omega) ho h2 hF hS hI
  -- the leader of the half of `f`
  have main : ∀ {b b' l l'}, Duo r α c e b b' l l' → Own b (plc r α c t f).1 → ∃ b l, Leads (plc r α c t) b l ∧
      Own b (plc r α c t f).1 ∧ (RightSignal r α c b l t f ∨
        (∃ u, s ≤ u ∧ u < t ∧ r.Looks u l ∧ SeesFinal r α c u l ∧ (plc r α c u l).1 = b) ∨
        ∃ u g, s ≤ u ∧ u < t ∧ Own b (plc r α c u g).1 ∧ LastSignal r α c u g) := by
    intro b b' l l' D hfo
    refine ⟨b, l, D.lead t, hfo, ?_⟩
    by_cases c1 : ∃ u, s ≤ u ∧ u < t ∧ r.Looks u l ∧ SeesFinal r α c u l ∧ (plc r α c u l).1 = b
    · exact .inr (.inl c1)
    by_cases c2 : ∃ u g, s ≤ u ∧ u < t ∧ Own b (plc r α c u g).1 ∧ LastSignal r α c u g
    · exact .inr (.inr c2)
    left
    have B : Plain r α c e b b' l l' s (t + 1) := by
      refine ⟨D, hn, fun u a1 a2 => hN u a1 (by omega), fun u a1 a2 => hQ u a1 (by omega),
        fun u a1 a2 hl => hV u a1 (by omega) b l (D.lead u) hl, fun u a1 a2 hl hF hx => ?_, fun u a1 a2 g hg hL => ?_⟩
      · rcases (Nat.lt_succ_iff.1 a2).eq_or_lt with rfl | a2
        · exact hf b (D.lead u).1 (by
            have := (hN u a1 h3.le b l (D.lead u)).1.1
            rw [looks_same hM.1 hl]; exact this)
        · exact c1 ⟨u, a1, a2, hl, hF, hx⟩
      · rcases (Nat.lt_succ_iff.1 a2).eq_or_lt with rfl | a2
        · obtain ⟨β, p, hp, hne⟩ := hoff
          exact hne (hL.2.2 β p hp)
        · exact c2 ⟨u, g, a1, a2, hg, hL⟩
    exact B.right hE h1 (Nat.lt_succ_self t) hf hfo hM hoff
  by_cases hfo : Own b (plc r α c t f).1
  · exact main D hfo
  · refine main D.symm ?_
    by_contra hfo'
    exact D.ne (not_own_one (D.lead t).1 (D.lead' t).1 hfo hfo')

/-- **No signal is decoded wrongly after a fixed number of epochs**, even `n ≥ 8`: STATED, OPEN.  There is a number `C` such that in
every stretch from `s` to `T` with the hypotheses `Seen` and `Inside` of `SevenSeen.InsideEnds`, every signal that moves a
follower at least `C` epochs after `s`, while some leader is off its base column, is right.  Nothing is said about last signals. -/
def LateRight : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
  ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
    ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
  ∀ t f, m ≤ t → t < T → Foll w.1.n (plc r α c t f).1 → SevenNoSink.Moves r α c t f →
    (∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) →
    ∃ b l, Leads (plc r α c t) b l ∧ Own b (plc r α c t f).1 ∧ RightSignal r α c b l t f

/-- **Services come first after a fixed number of epochs**, even `n ≥ 8`: STATED, OPEN.  The number `C` is chosen before the team,
the run and the stretch; `ServiceFirst` is asked only for the part of the stretch from the time `m` on, `C` epochs after `s`. -/
def LateServiceFirst : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
  ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
    ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) → ServiceFirst r α c m T

/-- **The conclusion of `SevenSeen.InsideEnds` for even `n ≥ 8` follows from `LateServiceFirst`.** -/
theorem over_of_late (hL : LateServiceFirst) : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
    (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s T, r.EpochsBetween (C * SevenStartEnds.size δ w.1) s T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) → ∃ u ≤ T, Over r α c u := by
  obtain ⟨C, hL⟩ := hL
  obtain ⟨C', hO⟩ := over_of_serviceFirst
  refine ⟨C + C', fun δ hδ w hn ho h2 r hr α c hF s T hE hyp => ?_⟩
  have hp := SevenSeen.size_pos hδ w
  obtain ⟨m, E₁, E₂⟩ := epochs_add C (b := C' * SevenStartEnds.size δ w.1) (epochs_fewer hE (by
    rw [Nat.add_mul]; exact Nat.add_le_add_right (Nat.le_mul_of_pos_right C hp) _))
  have sm := epochs_le E₁
  exact hO δ hδ w hn ho h2 r hr α c hF m T E₂ ⟨fun l t h1 => hyp.1 l t (sm.trans h1), fun t h1 => hyp.2 t (sm.trans h1)⟩
    (hL δ hδ w hn ho h2 r hr α c hF s m T E₁ (epochs_le E₂) hyp)

end runs

end SevenLateSignals
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
