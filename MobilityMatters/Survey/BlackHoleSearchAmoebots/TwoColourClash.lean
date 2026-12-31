module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.TwoColourStayers

@[expose] public section

/-!
# Two-colour stayers and the exact goal: clashes that happen, and rules that recolour first

Hub task #7394 (continues #7387). Model: `ParticleModel.lean`, unchanged, with its declared restrictions
(three particles, no Δ start, "exact" means that every survivor names the black hole), and rotations fixed
for the run. Source: [DiLuna2026Proximity], arXiv 2611.12170v1; pages are PDF pages. A *stayer* is a rule
in which a particle that sees nobody and no boundary does not expand.

| Source | Lean name | Status |
|---|---|---|
| Theorem 4 (p. 6): 3 particles, 2 colours, exact goal | `thm4` (`Lower.lean`) | STATED ONLY |
| Theorem 4 for stayers | `twoColourExact_left_stay` (`TwoColourExact.lean`) | STATED ONLY; neither proved nor refuted here |
| row `obligation_lb_DiLuna2026Proximity_exact_1` | - | NOT PROVED here: it needs `thm4` |
| not in the source: the states that legal events reach are the states of the admissible runs | `TwoColourClash.reached_iff` | PROVED. Hypothesis: common chirality |
| not in the source: hasty stayers fail | `twoColourClash_hasty_fails` | PROVED (CONDITIONAL: stayer; `Hasty P`; `¬ ClashReached P`). `twoColourStayers_hasty_fails` with a weaker condition on clashes |
| not in the source: what a solver does on a straight start | `twoColourClash_line` | PROVED (CONDITIONAL: stayer; `¬ ClashReached P`; `P` solves every admitted instance) |
| not in the source: a class of stayers that may recolour first | `twoColourClash_recolour_fails` | PROVED (CONDITIONAL: stayer; `¬ ClashReached P`; for one rotation `f`, `¬ Opens P f a` for all colours `a`) |
| what is left of `twoColourExact_left_stay` | `twoColourClash_left_iff` | PROVED equivalence; its right side is open |
| the condition on clashes is really weaker | `quirk_stays`, `quirk_hasty`, `quirk_clashes`, `quirk_no_clash` | PROVED: `quirk` satisfies `Clashes` but not `ClashReached` |
| the class contains a rule that recolours first and is not hasty | `patient_stays`, `patient_no_clash`, `patient_opens`, `patient_not_hasty`, `patient_recolours` | PROVED |

The conditional theorems hold for any number of colours. **No survey row is proved here, and Theorem 4 is
not refuted here.** Stayers with a clash that happens are not treated at all.

## Clashes that happen

`Clashes P` of `TwoColourStayers.lean` speaks about all configurations, also those that no run reaches.
`ClashReached P` asks for an admissible run from an admitted start, and a state of it with exactly two
living particles, contracted, of equal colour, in opposite frames, without a pending decision, in which
one of them decides to expand toward the other one or toward the node in the middle. The mirror argument
of #7387 needs only this: the states in which it uses the condition are reached (`sym_false`).

## The straight start

The start is `(-1,0), (0,0), (1,0)`, with the hole far from the boundary. The rotations are `f`, `f` and
`f + 3`, and in each round all look and then all move. While nobody expands, the ends keep equal colours,
because the half-turn exchanges them; the colours after `n` rounds are `tint P f n`. A solver cannot
recolour or stay for ever, since two holes would give the same run. Look at the first round in which
somebody decides to expand:
* If the middle decides to go to a free node, the hole is put there. The ends have equal colours and
  opposite frames, so the mirror argument applies.
* If an end decides to go to a free node, the hole is put there. The middle and the other end have
  opposite frames too, so the same argument applies if their colours are equal.
What remains is `Opens`: an end expands while the middle and the other end differ in colour, or somebody
expands toward an occupied node. So a solver without a clash that happens breaks the tie between middle
and end by a colour, or by a blocked expansion, before anybody enters a new node from this start.

## Search (a guide, not a proof; no certificate was checked)

`ownscratch/lane6/t7394/s2.py` with `cadical`, about 8 CPU-minutes. Class: two colours, exact goal, one
table entry per view up to rotation (so no use of the compass; in a symmetric view the adversary chooses
the direction), at most one particle enabled in each reachable configuration, a particle that sees an
expanded one stays, and at most 64 configurations in a run before it rests.
* triangle with 6 nodes: a table exists for all starts and holes;
* rhombus with 9 nodes: no table;
* triangle with 10 nodes (240 s) and trapezoid with 11 nodes (50 s): not decided.
In these areas every node has the boundary within two hops, so they do not separate stayers from walkers.
The answer for the rhombus has a simple reason, not stated in Lean: on a straight start about the centre
of a centrally symmetric area the ends have the same view, so in this class only the middle can act, and
when it dies the two ends are stuck with a hole that is not their midpoint. So this class is too small to
say anything about Theorem 4. Rules that use the compass, or with two particles enabled at a time, were
not searched, and no area with an interior node was. **This is no evidence for the row.**
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

namespace TwoColourClash

open TwoColourExact TwoColourWalkers TwoColourStayers

/-! ## States that a run reaches -/

section Reach
variable {P : Algo} {w : World} {o : Fin 3 → LocalOrientation}

/-- The states that finitely many legal events reach from the start of `w`, with the rotations `o`. -/
inductive Reached (P : Algo) (w : World) (o : Fin 3 → LocalOrientation) : State (P.extra + 1) → Prop
  | start : Reached P w o (initial P w)
  | step {s : State (P.extra + 1)} {a : Silbot.Event (Fin 3)} :
      Reached P w o s → Legal s a → Reached P w o (stepS P w o s a)

/-- A fair and legal sequence of events from the state `s`. -/
def Plays (P : Algo) (w : World) (o : Fin 3 → LocalOrientation) (s : State (P.extra + 1))
    (e : ℕ → Silbot.Event (Fin 3)) : Prop :=
  (∀ n, Legal (go P w o e s n) (e n)) ∧
    ∀ x t, (∃ u ≥ t, e u = .look x) ∧ ∃ u ≥ t, e u = .move x

/-- First the event `a`, then the events `e`. -/
def cons (a : Silbot.Event (Fin 3)) (e : ℕ → Silbot.Event (Fin 3)) : ℕ → Silbot.Event (Fin 3)
  | 0 => a
  | n + 1 => e n

theorem go_cons (s : State (P.extra + 1)) (a : Silbot.Event (Fin 3)) (e : ℕ → Silbot.Event (Fin 3))
    (n : ℕ) : go P w o (cons a e) s (n + 1) = go P w o e (stepS P w o s a) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [go, ih]; rfl

theorem Plays.cons {s : State (P.extra + 1)} {a : Silbot.Event (Fin 3)} {e : ℕ → Silbot.Event (Fin 3)}
    (h : Plays P w o (stepS P w o s a) e) (ha : Legal s a) : Plays P w o s (cons a e) := by
  refine ⟨fun n => ?_, fun x t => ?_⟩
  · cases n with
    | zero => exact ha
    | succ n => rw [go_cons]; exact h.1 n
  · obtain ⟨⟨a, h1, h2⟩, b, h3, h4⟩ := h.2 x t
    exact ⟨⟨a + 1, by omega, h2⟩, b + 1, by omega, h4⟩

/-- The rounds of `TwoColourStayers.cyc` are legal and fair if no decision is pending. -/
theorem plays_cyc {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {s : State (P.extra + 1)}
    (h0 : ∀ x, s.cfg.alive x = true → s.pending x = none) : Plays P w o s (cyc i j k) := by
  refine ⟨fun n x hx => ?_, fun x t => ?_⟩
  · rw [Ne, cyc_pending hij hik hjk h0 n x hx]
    have h6 : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
    rcases h6 with h | h | h | h | h | h <;> rcases three hij hik hjk x with rfl | rfl | rfl <;>
      simp [cyc, h, hij, hik, hjk, hij.symm, hik.symm, hjk.symm]
  · have a0 : (6 * t) % 6 = 0 := by omega
    have a1 : (6 * t + 1) % 6 = 1 := by omega
    have a2 : (6 * t + 2) % 6 = 2 := by omega
    have a3 : (6 * t + 3) % 6 = 3 := by omega
    have a4 : (6 * t + 4) % 6 = 4 := by omega
    have a5 : (6 * t + 5) % 6 = 5 := by omega
    rcases three hij hik hjk x with rfl | rfl | rfl
    · exact ⟨⟨6 * t, by omega, by simp [cyc]⟩, 6 * t + 2, by omega, by simp [cyc, a2]⟩
    · exact ⟨⟨6 * t + 1, by omega, by simp [cyc, a1]⟩, 6 * t + 3, by omega, by simp [cyc, a3]⟩
    · exact ⟨⟨6 * t + 4, by omega, by simp [cyc, a4]⟩, 6 * t + 5, by omega, by simp [cyc, a5]⟩

/-- Every state can be continued by a fair and legal sequence of events. -/
theorem plays_exists (s : State (P.extra + 1)) : ∃ e, Plays P w o s e := by
  suffices H : ∀ (l : List (Fin 3)) (s : State (P.extra + 1)),
      (∀ x, s.cfg.alive x = true → s.pending x ≠ none → x ∈ l) → ∃ e, Plays P w o s e from
    H [0, 1, 2] s fun x _ _ => by fin_cases x <;> simp
  intro l
  induction l with
  | nil =>
    intro s h
    exact ⟨_, plays_cyc (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) fun x hx => by
      by_contra hp; exact absurd (h x hx hp) (by simp)⟩
  | cons i l ih =>
    intro s h
    by_cases hi : s.cfg.alive i = true ∧ s.pending i ≠ none
    · obtain ⟨e, he⟩ := ih (stepS P w o s (.move i)) fun x hx hp => by
        have hx' := alive_step hx
        rw [Ne, phase_step hx', not_or] at hp
        have hne : x ≠ i := fun he => hp.1 (by rw [he])
        have h1 : s.pending x ≠ none := fun h0 => hp.2 ⟨h0, nofun⟩
        exact (List.mem_cons.1 (h x hx' h1)).resolve_left hne
      refine ⟨_, he.cons fun x _ => ⟨nofun, fun hm => ?_⟩⟩
      obtain rfl := Silbot.Event.move.inj hm
      exact hi.2
    · refine ih s fun x hx hp => (List.mem_cons.1 (h x hx hp)).resolve_left ?_
      rintro rfl
      exact hi ⟨hx, hp⟩

theorem Reached.plays {s : State (P.extra + 1)} (h : Reached P w o s) {e : ℕ → Silbot.Event (Fin 3)}
    (he : Plays P w o s e) (n : ℕ) : Reached P w o (go P w o e s n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.step (he.1 n)

/-- A reached state lies on a fair and legal sequence of events from the start. -/
theorem Reached.extend {s : State (P.extra + 1)} (h : Reached P w o s) : ∀ e, Plays P w o s e →
    ∃ e' n, Plays P w o (initial P w) e' ∧ go P w o e' (initial P w) n = s ∧ ∀ m, e' (n + m) = e m := by
  induction h with
  | start => exact fun e he => ⟨e, 0, he, rfl, fun m => by rw [Nat.zero_add]⟩
  | @step s a _ ha ih =>
    intro e he
    obtain ⟨e', n, h1, h2, h3⟩ := ih _ (he.cons ha)
    refine ⟨e', n + 1, h1, ?_, fun m => ?_⟩
    · rw [go, h2, show e' n = a from h3 0]
    · rw [show n + 1 + m = n + (m + 1) by omega, h3]; rfl

theorem states_go (e : ℕ → Silbot.Event (Fin 3)) (n : ℕ) :
    states P w ⟨e, o⟩ n = go P w o e (initial P w) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [states_succ, ih]; rfl

theorem Plays.admissible (ho : CommonChirality o) {e : ℕ → Silbot.Event (Fin 3)}
    (h : Plays P w o (initial P w) e) : Admissible P w ⟨e, o⟩ :=
  ⟨ho, fun n x hx => by rw [states_go] at hx ⊢; exact h.1 n x hx, h.2⟩

/-- **The reached states are the states of the admissible runs.** -/
theorem reached_iff (ho : CommonChirality o) {s : State (P.extra + 1)} :
    Reached P w o s ↔ ∃ r t, Admissible P w r ∧ r.orient = o ∧ states P w r t = s := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := plays_exists (P := P) (w := w) (o := o) s
    obtain ⟨e', n, h1, h2, -⟩ := h.extend e he
    exact ⟨⟨e', o⟩, n, h1.admissible ho, rfl, by rw [states_go, h2]⟩
  · rintro ⟨r, t, hr, rfl, rfl⟩
    induction t with
    | zero => exact .start
    | succ t ih => rw [states_succ]; exact ih.step (hr.2.1 t)

theorem Reached.good (hS : Solves .exact P w) (ho : CommonChirality o) {s : State (P.extra + 1)}
    (h : Reached P w o s) : Good P w o s := by
  obtain ⟨r, t, hr, rfl, rfl⟩ := (reached_iff ho).1 h
  exact good_states hS hr t

theorem Reached.sound (hw : Function.Injective w.start) (ho : CommonChirality o)
    {s : State (P.extra + 1)} (h : Reached P w o s) : Sound s.cfg := by
  obtain ⟨r, t, -, rfl, rfl⟩ := (reached_iff ho).1 h
  exact sound_states hw r t

end Reach

/-- **A clash that happens**: some admissible run from an admitted start reaches a state with exactly two
living particles `i` and `j`, contracted, of equal colour, in opposite frames and without a pending
decision, in which `i` decides to expand toward the node of `j` or toward the node in the middle. -/
def ClashReached (P : Algo) : Prop := ∃ (w : World) (r : Silbot.Run (Fin 3)) (t : ℕ) (i j : Fin 3)
  (p q x : Node), w.Admitted ∧ Admissible P w r ∧
  (r.orient j).rot = (r.orient i).rot + 3 ∧ p ≠ q ∧
  (states P w r t).cfg.alive i = true ∧ (states P w r t).cfg.alive j = true ∧
  (∀ m, (states P w r t).cfg.alive m = true → m = i ∨ m = j) ∧
  (∀ m, (states P w r t).cfg.alive m = true → (states P w r t).pending m = none) ∧
  (states P w r t).cfg.shape i = ⟨p, none⟩ ∧ (states P w r t).cfg.shape j = ⟨q, none⟩ ∧
  (states P w r t).cfg.colour i = (states P w r t).cfg.colour j ∧
  (decision P w.area (states P w r t).cfg i (r.orient i)).2 = .toward x ∧ (x = q ∨ x + x = p + q)

/-- A clash that happens is a clash in the sense of `TwoColourStayers.lean`. -/
theorem ClashReached.clashes {P : Algo} (h : ClashReached P) : Clashes P := by
  obtain ⟨w, r, t, i, j, p, q, x, -, hr, -, hpq, hi, hj, hm, -, si, sj, hc, hd, hx⟩ := h
  refine ⟨w.area, _, i, j, (r.orient i).rot, p, q, x, hpq, hi, hj, hm, si, sj, hc, ?_, hx⟩
  rw [← hd, ← hr.1 i]

/-! ## The mirror lemma with the weaker condition -/

section Mirror
variable {P : Algo} {w : World} {o : Fin 3 → LocalOrientation} {i j k : Fin 3} {σ : Node}

/-- One round from a symmetric state, as `TwoColourStayers.Sym.round`, but only the decision of `i` in
this state must not be a clash. -/
theorem round (hP : (P.rule (seesNobody _)).2 = .stay)
    (hd : ∀ x, Fresh.Box 6 (x - w.hole) → w.area.Has x) (hA : ∀ x, w.area.Has (σ - x) ↔ w.area.Has x)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (oi : o i = ⟨(o i).rot, false⟩)
    (oj : o j = ⟨(o i).rot + 3, false⟩) {s : State (P.extra + 1)} (h : Sym P w o i j k σ s)
    (hC : ∀ p c x, s.cfg.shape i = ⟨p, none⟩ → decision P w.area s.cfg i (o i) = (c, .toward x) →
      x ≠ σ - p ∧ x + x ≠ σ) :
    Sym P w o i j k σ (stepS P w o (stepS P w o (stepS P w o (stepS P w o (stepS P w o (stepS P w o s
      (.look i)) (.look j)) (.move i)) (.move j)) (.look k)) (.move k)) := by
  obtain ⟨hg, hs, p, t, u, hD, h1, h2, h3, h4⟩ := h
  have hpq : p ≠ σ - p := fun he => h1 (eq_sub_iff_add_eq.1 he)
  have oj' : o j = ⟨(o j).rot, false⟩ := by rw [oj]
  have dk : ∀ {z : State (P.extra + 1)}, z.cfg.alive k = false →
      stepS P w o (stepS P w o z (.look k)) (.move k) = z := by
    intro z hz
    have : stepS P w o z (.look k) = z := by simp [stepS, hz]
    rw [this]; simp [stepS, hz]
  have hsnd : ∀ {z : State (P.extra + 1)}, Sound z.cfg → ∀ e, Sound (stepS P w o z e).cfg :=
    fun hz e => hz.step e
  have hde : decision P w.area s.cfg j (o j) = ((decision P w.area s.cfg i (o i)).1,
      (halfTurn σ i j).de (decision P w.area s.cfg i (o i)).2) := by
    have := decision_twin (g := halfTurn σ i j) hA hs hs (TwoColourStayers.Sym.twin hij hik hjk hD) hD.ai (o i).rot
    rw [← oi] at this
    rw [oj, ← this]
    congr 1
    exact (Equiv.swap_apply_left i j).symm
  obtain ⟨f1, d1⟩ := hD.look (w := w) (o := o) hij
  have g1 := hg.look hD.pi
  obtain ⟨-, d2⟩ := d1.swap.look (w := w) (o := o) hij.symm
  have g2 := g1.look d1.pj
  rw [f1, hde] at d2
  have d2 := d2.swap
  have s4 := hsnd (hsnd (hsnd (hsnd hs (.look i)) (.look j)) (.move i)) (.move j)
  obtain ⟨c, a, hca⟩ : ∃ c a, decision P w.area s.cfg i (o i) = (c, a) := ⟨_, _, rfl⟩
  rw [hca] at d2 hde
  cases t with
  | some x =>
    obtain ⟨⟨d, hx⟩, x1, x2, x3, x4⟩ := h4 x rfl
    have hc := hD.committed w.area (o i)
    rw [hca] at hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
    have px : p ≠ x := fun he => Fresh.dirVec_ne d (by rw [← he] at hx; simpa using hx.symm)
    have d3 := d2.move (w := w) (o := o) hij hik (d2.mv_in hij hik hjk px x4.symm _) x1
    have g3 := g2.move d2.pi
    have d4 := d3.swap.move (w := w) (o := o) hij.symm hjk
      (d3.swap.mv_in hij.symm hjk hik (fun he => px (sub_right_injective he))
        (fun he => x3 (eq_sub_iff_add_eq.1 he)) _) x2
    have g4 := g3.move d3.pj
    rw [dk d4.ak]
    exact ⟨g4, s4, x, none, u, d4.swap, x3, x1, x2, fun _ h => nomatch h⟩
  | none =>
    cases a with
    | stay =>
      have d3 := d2.move (w := w) (o := o) hij hik d2.mv_stay h2
      have g3 := g2.move d2.pi
      have d4 := d3.swap.move (w := w) (o := o) hij.symm hjk d3.swap.mv_stay h3
      have g4 := g3.move d3.pj
      rw [dk d4.ak]
      exact ⟨g4, s4, p, none, c.getD u, d4.swap, h1, h2, h3, fun _ h => nomatch h⟩
    | toward x =>
      have hde' : decision P w.area s.cfg j (o j) = (c, .toward (σ - x)) := hde
      have hx : ∃ d, x = p + dirVec d := by
        have := toward_next (congrArg Prod.snd hca); rwa [hD.si] at this
      have hx' : ∃ d, σ - x = σ - p + dirVec d := by
        have := toward_next (congrArg Prod.snd hde'); rwa [hD.sj] at this
      have hcl := hC p c x hD.si hca
      have clr : ∀ y, Fresh.Box 4 (y - w.hole) → Clear w.area y := by
        intro y hy v hv
        apply hd
        simp only [Fresh.Box, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at hy hv ⊢
        omega
      obtain ⟨d, hxd⟩ := hx
      obtain ⟨d', hxd'⟩ := hx'
      have bd := dirVec_box d
      have bd' := dirVec_box d'
      have x1 : x ≠ w.hole := by
        intro he
        have cp : Clear w.area p := clr p (by
          rw [← he, hxd]
          simp only [Fresh.Box, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at bd ⊢; omega)
        have hb := inN2_box (inN2_of_toward hP hij hik hjk hD oi cp hca)
        refine hD.no_test hP hij hik hjk oj' hg (he ▸ hca) hde' ⟨d, he ▸ hxd⟩ ⟨d', hxd'⟩ hpq h3
          (fun h' => hcl.2 ?_) (clr _ ?_) (clr _ ?_)
        · rw [← he] at h'; exact eq_sub_iff_add_eq.1 h'.symm
        · rw [← he, hxd]
          simp only [Fresh.Box, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at bd hb ⊢; omega
        · rw [hxd', ← he, hxd]
          simp only [Fresh.Box, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at bd bd' hb ⊢; omega
      have x2 : σ - x ≠ w.hole := by
        intro he
        have cq : Clear w.area (σ - p) := clr _ (by
          rw [← he, hxd']
          simp only [Fresh.Box, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at bd' ⊢; omega)
        have hb := inN2_box (inN2_of_toward hP hij.symm hjk hik hD.swap oj' cq hde')
        refine hD.swap.no_test hP hij.symm hjk hik oi hg (he ▸ hde') hca ⟨d', he ▸ hxd'⟩ ⟨d, hxd⟩ hpq.symm h2
          x1 (clr _ ?_) (clr _ ?_)
        · rw [← he, hxd']
          simp only [Fresh.Box, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at bd' hb ⊢; omega
        · rw [← he, hxd', hxd]
          simp only [Fresh.Box, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at bd bd' hb ⊢; omega
      have d3 := d2.move (w := w) (o := o) hij hik
        (d2.mv_go hij hik hjk ⟨d, hxd⟩ hpq (fun h => nomatch h.2)) h2
      have g3 := g2.move d2.pi
      have d4 := d3.swap.move (w := w) (o := o) hij.symm hjk
        (d3.swap.mv_go hij.symm hjk hik ⟨d', hxd'⟩ hpq.symm (fun h => hcl.1 (Option.some.inj h.2))) h3
      have g4 := g3.move d3.pj
      rw [dk d4.ak]
      exact ⟨g4, s4, p, some x, c.getD u, d4.swap, h1, h2, h3, fun y hy => by
        cases hy; exact ⟨⟨d, hxd⟩, x1, x2, hcl.2, hcl.1⟩⟩

/-- **From a reached symmetric state the algorithm does not win**, if no clash is ever reached. -/
theorem sym_false (hP : (P.rule (seesNobody _)).2 = .stay) (hC : ¬ ClashReached P) (hw : w.Admitted)
    (ho : CommonChirality o)
    (hd : ∀ x, Fresh.Box 6 (x - w.hole) → w.area.Has x) (hA : ∀ x, w.area.Has (σ - x) ↔ w.area.Has x)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (oj : (o j).rot = (o i).rot + 3) (hb : w.hole + w.hole ≠ σ)
    {s : State (P.extra + 1)} (hr : Reached P w o s) (h : Sym P w o i j k σ s) : False := by
  have oi : o i = ⟨(o i).rot, false⟩ := by rw [← ho i]
  have oj' : o j = ⟨(o i).rot + 3, false⟩ := by rw [← oj, ← ho j]
  have pen : ∀ {z : State (P.extra + 1)}, Sym P w o i j k σ z →
      ∀ x, z.cfg.alive x = true → z.pending x = none := by
    rintro z ⟨-, -, p, t, u, hD, -⟩ x hx
    rcases three hij hik hjk x with rfl | rfl | rfl
    · exact hD.pi
    · exact hD.pj
    · rw [hD.ak] at hx; exact nomatch hx
  have safe : ∀ {z : State (P.extra + 1)}, Reached P w o z → Sym P w o i j k σ z → ∀ p c x,
      z.cfg.shape i = ⟨p, none⟩ → decision P w.area z.cfg i (o i) = (c, .toward x) →
      x ≠ σ - p ∧ x + x ≠ σ := by
    intro z hz hs p c x hp hdx
    have h0 := pen hs
    obtain ⟨-, -, p', t, u, hD, h1, -⟩ := hs
    obtain ⟨rfl, rfl⟩ : p' = p ∧ t = none := by
      have := hD.si.symm.trans hp
      simpa using this
    refine not_or.1 fun hx => hC ?_
    obtain ⟨r, t, hrun, rfl, rfl⟩ := (reached_iff ho).1 hz
    exact ⟨w, r, t, i, j, p', σ - p', x, hw, hrun, oj, fun he => h1 (eq_sub_iff_add_eq.1 he), hD.ai, hD.aj,
      fun m hm => (three hij hik hjk m).imp id fun h => h.resolve_right
        (by rintro rfl; rw [hD.ak] at hm; exact nomatch hm), h0, hD.si, hD.sj, hD.ci.trans hD.cj.symm,
      by rw [hdx], by rw [add_sub_cancel]; exact hx⟩
  have hpl := plays_cyc (w := w) (o := o) hij hik hjk (pen h)
  obtain ⟨T, hT⟩ := h.good.cyc hij hik hjk (pen h)
  have hZ : ∀ m, Sym P w o i j k σ (go P w o (cyc i j k) s (6 * m)) := by
    intro m
    induction m with
    | zero => exact h
    | succ m ih =>
      have := round hP hd hA hij hik hjk oi oj' ih (safe (hr.plays hpl _) ih)
      have e0 : cyc i j k (6 * m) = .look i := by simp [cyc]
      have e1 : cyc i j k (6 * m + 1) = .look j := by simp [cyc, show (6 * m + 1) % 6 = 1 by omega]
      have e2 : cyc i j k (6 * m + 2) = .move i := by simp [cyc, show (6 * m + 2) % 6 = 2 by omega]
      have e3 : cyc i j k (6 * m + 3) = .move j := by simp [cyc, show (6 * m + 3) % 6 = 3 by omega]
      have e4 : cyc i j k (6 * m + 4) = .look k := by simp [cyc, show (6 * m + 4) % 6 = 4 by omega]
      have e5 : cyc i j k (6 * m + 5) = .move k := by simp [cyc, show (6 * m + 5) % 6 = 5 by omega]
      rw [← e0, ← e1, ← e2, ← e3, ← e4, ← e5] at this
      exact this
  have hN := hT (6 * T) (by omega)
  obtain ⟨-, hs, p, t, u, hD, -⟩ := hZ T
  generalize go P w o (cyc i j k) s (6 * T) = z at hN hs hD
  have n1 := hN.2 i hD.ai
  have n2 := hN.2 j hD.aj
  have := candidates_twin (P := P) (g := halfTurn σ i j) hA hs hs
    (TwoColourStayers.Sym.twin hij hik hjk hD) hD.ai (o i).rot
  rw [← oi, n1, Finset.image_singleton, show (halfTurn σ i j).π i = j from Equiv.swap_apply_left i j,
    show (halfTurn σ i j).τ = 3 from rfl, ← oj', n2] at this
  have : w.hole = σ - w.hole := Finset.singleton_injective this
  exact hb (eq_sub_iff_add_eq.1 this)

/-- **The first death.** Nobody has moved yet, but colours may have changed. The two others have equal
colours and opposite frames, and `i` decides to go to the hole. Then the algorithm does not win. -/
theorem first_step (hP : (P.rule (seesNobody _)).2 = .stay) (hC : ¬ ClashReached P) (hw : w.Admitted)
    (hS : Solves .exact P w) (ho : CommonChirality o)
    (hd : ∀ x, Fresh.Box 6 (x - w.hole) → w.area.Has x) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hA : ∀ x, w.area.Has (w.start j + w.start k - x) ↔ w.area.Has x) (ok : (o k).rot = (o j).rot + 3)
    {s : State (P.extra + 1)} (hr : Reached P w o s) (hal : ∀ m, s.cfg.alive m = true)
    (hsh : ∀ m, s.cfg.shape m = ⟨w.start m, none⟩) (hpe : ∀ m, s.pending m = none)
    (hc : s.cfg.colour j = s.cfg.colour k)
    (hdec : (decision P w.area s.cfg i (o i)).2 = .toward w.hole) : False := by
  obtain ⟨c, a, hca⟩ : ∃ c a, decision P w.area s.cfg i (o i) = (c, a) := ⟨_, _, rfl⟩
  have hx := toward_next hdec
  rw [hsh i] at hx
  rw [hca] at hdec
  obtain rfl : a = .toward w.hole := hdec
  -- `i` looks
  have r1 := hr.step (a := .look i) (by
    intro x _
    refine ⟨fun he => ?_, nofun⟩
    exact hpe x)
  have e1 : stepS P w o s (.look i) = ⟨s.cfg, Function.update s.pending i (some (c, .toward w.hole))⟩ := by
    simp only [stepS]; rw [ite_eq_left ⟨hal i, hpe i⟩, hca]
  rw [e1] at r1
  -- `i` expands toward the hole
  have r2 := r1.step (a := .move i) (by
    intro x _
    refine ⟨nofun, fun he => ?_⟩
    obtain rfl := Silbot.Event.move.inj he
    simp)
  have m1 : mvS s.cfg i (.toward w.hole) = ⟨w.start i, some w.hole⟩ := by
    have hu : ¬ Used s.cfg (w.start i) w.hole := by
      rintro ⟨m, -, h | h⟩ <;> rw [hsh m] at h <;> exact nomatch h.2
    unfold mvS
    simp only [hsh i]
    rw [ite_eq_left ⟨hx, hu⟩]
  have e2 : stepS P w o ⟨s.cfg, Function.update s.pending i (some (c, .toward w.hole))⟩ (.move i) =
      ⟨actS s.cfg w.hole i (c, .toward w.hole), s.pending⟩ := by
    simp only [stepS, hal i, ↓reduceIte, Function.update_self, State.mk.injEq, true_and,
      Function.update_idem]
    rw [← hpe i, Function.update_eq_self]
  rw [e2] at r2
  generalize hS2 : actS s.cfg w.hole i (c, .toward w.hole) = S at r2
  have a2 : S.shape i = ⟨w.start i, some w.hole⟩ := by
    rw [← hS2]; simp only [actS, m1, Function.update_self]
  have a1 : S.alive i = true := by
    rw [← hS2]; simp only [actS, m1, Function.update_self]; simpa using hw.start_safe i
  have a3 : ∀ m, m ≠ i → S.alive m = true ∧ S.shape m = ⟨w.start m, none⟩ ∧
      S.colour m = s.cfg.colour m := by
    intro m hm
    rw [← hS2]; simp only [actS, Function.update_of_ne hm]; exact ⟨hal m, hsh m, trivial⟩
  -- `i` looks again and enters the hole
  have r3 := r2.step (a := .look i) (by
    intro x _
    refine ⟨fun he => ?_, nofun⟩
    exact hpe x)
  have e3 : stepS P w o ⟨S, s.pending⟩ (.look i) =
      ⟨S, Function.update s.pending i (some (none, .stay))⟩ := by
    have : decision P w.area S i (o i) = (none, .stay) := by unfold decision; rw [a2]; simp
    simp only [stepS]; rw [ite_eq_left ⟨a1, hpe i⟩, this]
  rw [e3] at r3
  have r4 := r3.step (a := .move i) (by
    intro x _
    refine ⟨nofun, fun he => ?_⟩
    obtain rfl := Silbot.Event.move.inj he
    simp)
  have m2 : mvS S i .stay = ⟨w.hole, none⟩ := by
    have hn : ¬ Full S w.hole := by
      rintro ⟨m, -, h⟩
      by_cases hm : m = i
      · subst hm; rw [a2] at h; exact hw.start_safe m h
      · rw [(a3 m hm).2.1] at h; exact hw.start_safe m h
    unfold mvS
    rw [a2]
    simp only [hn, ↓reduceIte]
  have e4 : stepS P w o ⟨S, Function.update s.pending i (some (none, .stay))⟩ (.move i) =
      ⟨actS S w.hole i (none, .stay), s.pending⟩ := by
    simp only [stepS, a1, ↓reduceIte, Function.update_self, State.mk.injEq, true_and,
      Function.update_idem]
    rw [← hpe i, Function.update_eq_self]
  rw [e4] at r4
  have b1 : ∀ m, m ≠ i → (actS S w.hole i (none, .stay)).alive m = true ∧
      (actS S w.hole i (none, .stay)).shape m = ⟨w.start m, none⟩ ∧
      (actS S w.hole i (none, .stay)).colour m = s.cfg.colour m := by
    intro m hm
    simp only [actS, Function.update_of_ne hm]; exact a3 m hm
  have b2 : (actS S w.hole i (none, .stay)).alive i = false := by
    simp only [actS, m2, Function.update_self]; simp
  obtain ⟨j1, j2, j3⟩ := b1 j hij.symm
  obtain ⟨k1, k2, k3⟩ := b1 k hik.symm
  have hne : w.start j ≠ w.start k := fun he => hjk (hw.distinct he)
  refine sym_false (σ := w.start j + w.start k) hP hC hw ho hd hA hjk hij.symm hik.symm ok
    (no_midpoint hw.distinct hw.connected hij hik hjk (hw.start_safe i).symm) r4
    ⟨r4.good hS ho, r4.sound hw.distinct ho, w.start j, none, s.cfg.colour j,
      ⟨j1, k1, b2, j2, by rw [k2, add_sub_cancel_left]; rfl, j3, k3.trans hc.symm, hpe j, hpe k⟩,
      fun he => hne (add_left_cancel he), hw.start_safe j, by rw [add_sub_cancel_left]; exact hw.start_safe k,
      fun _ h => nomatch h⟩

end Mirror

/-! ## An area that is symmetric about the midpoint of two start nodes -/

theorem big_area (s : Fin 3 → Node) (j k : Fin 3) : ∃ A : Area, A.Proper ∧
    (∀ x, A.Has (s j + s k - x) ↔ A.Has x) ∧ ∀ m y, Fresh.Box 9 (y - s m) → A.Has y := by
  obtain ⟨m0, b0⟩ := in_box (s 0)
  obtain ⟨m1, b1⟩ := in_box (s 1)
  obtain ⟨m2, b2⟩ := in_box (s 2)
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ m, Fresh.Box M (s m) := by
    refine ⟨m0 + m1 + m2, fun m => ?_⟩
    fin_cases m
    · exact b0.mono (by push_cast; omega)
    · exact b1.mono (by push_cast; omega)
    · exact b2.mono (by push_cast; omega)
  have hσ : Fresh.Box (2 * M) (s j + s k) := by
    have h1 := hM j
    have h2 := hM k
    simp only [Fresh.Box, Prod.fst_add, Prod.snd_add] at h1 h2 ⊢
    omega
  refine ⟨OneColourFixedOpp.sy (6 * M + 40) (s j + s k), sy_proper (M := 2 * M) hσ (by omega),
    fun x => OneColourFixedOpp.sy_rot _ _ x, fun m y hy => ?_⟩
  have h1 := hM m
  simp only [Fresh.Box, Prod.fst_sub, Prod.snd_sub] at hy hσ h1
  simp only [Area.Has, OneColourFixedOpp.sy]
  omega

/-- The start `s` of an admitted world is admitted in every proper area that has room for it. -/
theorem moved_admitted {w : World} (hw : w.Admitted) {A : Area} (hA : A.Proper)
    (h9 : ∀ m y, Fresh.Box 9 (y - w.start m) → A.Has y) {i : Fin 3} {d : ZMod 6}
    (hf : ∀ m, w.start m ≠ w.start i + dirVec d) :
    (⟨A, w.start i + dirVec d, w.start⟩ : World).Admitted ∧
      ∀ x, Fresh.Box 6 (x - (w.start i + dirVec d)) → A.Has x := by
  have hd := dirVec_box d
  have h6 : ∀ x, Fresh.Box 6 (x - (w.start i + dirVec d)) → A.Has x := by
    intro x hx
    apply h9 i
    simp only [Fresh.Box, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at hx hd ⊢
    omega
  exact ⟨⟨hA, h6 _ (by simp [Fresh.Box]), fun m => h9 m _ (by simp [Fresh.Box]), hf, hw.distinct,
    hw.connected, hw.not_delta⟩, h6⟩

theorem clear_room {A : Area} {u : Node} (h9 : ∀ y, Fresh.Box 9 (y - u) → A.Has y) : Clear A u :=
  fun v hv => h9 _ (by rw [add_sub_cancel_left]; exact hv.mono (by norm_num))

/-! ## The straight start -/

section Line
variable (P : Algo) (f : ZMod 6)

/-- The straight line `(-1,0), (0,0), (1,0)`, contracted; the ends have colour `u`, the middle `c`. -/
def row (u c : Fin (P.extra + 1)) : Config (P.extra + 1) :=
  ⟨fun m => ⟨rowStart m, none⟩, ![u, c, u], fun _ => true⟩

/-- The decision of the end `(-1,0)` with rotation `f`. No boundary is in range. -/
def endDoes (u c : Fin (P.extra + 1)) : Decided (P.extra + 1) :=
  decision P Fresh.field (row P u c) 0 ⟨f, false⟩

/-- The decision of the middle particle with rotation `f`. No boundary is in range. -/
def midDoes (u c : Fin (P.extra + 1)) : Decided (P.extra + 1) :=
  decision P Fresh.field (row P u c) 1 ⟨f, false⟩

/-- The colours (ends, middle) after `n` rounds in which nobody expands, from colour 0. -/
def tint : ℕ → Fin (P.extra + 1) × Fin (P.extra + 1)
  | 0 => (0, 0)
  | n + 1 => ((endDoes P f (tint n).1 (tint n).2).1.getD (tint n).1,
      (midDoes P f (tint n).1 (tint n).2).1.getD (tint n).2)

/-- On the line with these colours neither the end nor the middle expands. -/
def Quiet (a : Fin (P.extra + 1) × Fin (P.extra + 1)) : Prop :=
  (endDoes P f a.1 a.2).2 = .stay ∧ (midDoes P f a.1 a.2).2 = .stay

/-- **The openings that are left**: an end expands while the middle and the other end differ in colour,
or an end expands toward the middle, or the middle toward an end. -/
def Opens (a : Fin (P.extra + 1) × Fin (P.extra + 1)) : Prop :=
  (∃ x, (endDoes P f a.1 a.2).2 = .toward x ∧ (a.1 ≠ a.2 ∨ x = (0, 0))) ∨
    ∃ x, (midDoes P f a.1 a.2).2 = .toward x ∧ (x = (-1, 0) ∨ x = (1, 0))

/-- The rotations: the first two particles have rotation `f`, the last one the opposite rotation. -/
def rots : Fin 3 → LocalOrientation := ![⟨f, false⟩, ⟨f, false⟩, ⟨f + 3, false⟩]

/-- One round: all look, then all move. -/
def syn (n : ℕ) : Silbot.Event (Fin 3) :=
  if n % 6 = 0 then .look 0 else if n % 6 = 1 then .look 1 else if n % 6 = 2 then .look 2
  else if n % 6 = 3 then .move 0 else if n % 6 = 4 then .move 1 else .move 2

variable {P f} {w : World}

theorem syn_plays {o : Fin 3 → LocalOrientation} {s : State (P.extra + 1)} (h0 : ∀ x, s.pending x = none) :
    Plays P w o s syn := by
  have key : ∀ n x, (go P w o syn s n).cfg.alive x = true →
      ((go P w o syn s n).pending x = none ↔ ¬ (x.val < n % 6 ∧ n % 6 ≤ x.val + 3)) := by
    intro n x
    induction n with
    | zero => intro _; change s.pending x = none ↔ _; simpa using h0 x
    | succ n ih =>
      intro hx
      have hb := alive_step hx
      rw [go, phase_step hb, ih hb]
      have h6 : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
      rcases h6 with h | h | h | h | h | h
      · have h1 : (n + 1) % 6 = 1 := by omega
        fin_cases x <;> simp [syn, h, h1]
      · have h1 : (n + 1) % 6 = 2 := by omega
        fin_cases x <;> simp [syn, h, h1]
      · have h1 : (n + 1) % 6 = 3 := by omega
        fin_cases x <;> simp [syn, h, h1]
      · have h1 : (n + 1) % 6 = 4 := by omega
        fin_cases x <;> simp [syn, h, h1]
      · have h1 : (n + 1) % 6 = 5 := by omega
        fin_cases x <;> simp [syn, h, h1]
      · have h1 : (n + 1) % 6 = 0 := by omega
        fin_cases x <;> simp [syn, h, h1]
  refine ⟨fun n x hx => ?_, fun x t => ?_⟩
  · rw [Ne, key n x hx]
    have h6 : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
    rcases h6 with h | h | h | h | h | h <;> fin_cases x <;> simp [syn, h]
  · have a0 : (6 * t) % 6 = 0 := by omega
    have a1 : (6 * t + 1) % 6 = 1 := by omega
    have a2 : (6 * t + 2) % 6 = 2 := by omega
    have a3 : (6 * t + 3) % 6 = 3 := by omega
    have a4 : (6 * t + 4) % 6 = 4 := by omega
    have a5 : (6 * t + 5) % 6 = 5 := by omega
    fin_cases x
    · exact ⟨⟨6 * t, by omega, by simp [syn]⟩, 6 * t + 3, by omega, by simp [syn, a3]⟩
    · exact ⟨⟨6 * t + 1, by omega, by simp [syn, a1]⟩, 6 * t + 4, by omega, by simp [syn, a4]⟩
    · exact ⟨⟨6 * t + 2, by omega, by simp [syn, a2]⟩, 6 * t + 5, by omega, by simp [syn, a5]⟩

theorem field_clear (m : Fin 3) : Clear Fresh.field (rowStart m) := by
  intro v hv
  simp only [Fresh.Box] at hv
  fin_cases m <;> simp only [Area.Has, Fresh.field, rowStart, Prod.fst_add, Prod.snd_add] <;> simp <;> omega

theorem row_sound (u c : Fin (P.extra + 1)) : Sound (row P u c) :=
  ⟨fun i j _ _ h => (by decide : Function.Injective rowStart) h, fun _ _ h => nomatch h⟩

/-- What the three particles decide on the line, in every area that has room. -/
theorem row_does {A : Area} (hA : ∀ m, Clear A (rowStart m)) (u c : Fin (P.extra + 1)) :
    decision P A (row P u c) 0 (rots f 0) = endDoes P f u c ∧
    decision P A (row P u c) 1 (rots f 1) = midDoes P f u c ∧
    decision P A (row P u c) 2 (rots f 2) =
      ((endDoes P f u c).1, (halfTurn 0 0 2).de (endDoes P f u c).2) := by
  refine ⟨decision_clear P (hA 0) (field_clear 0) _, decision_clear P (hA 1) (field_clear 1) _,
    (decision_clear P (hA 2) (field_clear 2) _).trans ?_⟩
  have hF : ∀ x, Fresh.field.Has (0 - x) ↔ Fresh.field.Has x := by
    intro x
    simp only [Area.Has, Fresh.field, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]
    omega
  have tw : TwinC (halfTurn 0 0 2) (row P u c) (row P u c) := by
    intro m
    refine ⟨rfl, fun _ => ?_⟩
    fin_cases m <;> exact ⟨by simp [row, halfTurn, Motion.sh, rowStart, Equiv.swap_apply_def], rfl⟩
  exact decision_twin (g := halfTurn 0 0 2) hF (row_sound u c) (row_sound u c) tw (i := 0) rfl f

theorem act_stay {c : ℕ} {s : Config c} {b : Node} {i : Fin 3} {p : Node} (hi : s.alive i = true)
    (hs : s.shape i = ⟨p, none⟩) (hp : p ≠ b) (a : Option (Fin c)) :
    actS s b i (a, .stay) = ⟨s.shape, Function.update s.colour i (a.getD (s.colour i)), s.alive⟩ := by
  have hm : mvS s i .stay = s.shape i := by unfold mvS; rw [hs]
  unfold actS
  simp only [hm, Function.update_eq_self, Config.mk.injEq, true_and]
  rw [hs]
  simp only [ne_eq, hp, not_false_eq_true, decide_true]
  rw [← hi, Function.update_eq_self]

/-- **One quiet round** changes the colours only. -/
theorem quiet_round (hw : w.start = rowStart) (hh : ∀ m, w.start m ≠ w.hole)
    (hA : ∀ m, Clear w.area (rowStart m)) {u c : Fin (P.extra + 1)} (hq : Quiet P f (u, c)) :
    stepS P w (rots f) (stepS P w (rots f) (stepS P w (rots f) (stepS P w (rots f) (stepS P w (rots f)
      (stepS P w (rots f) ⟨row P u c, fun _ => none⟩ (.look 0)) (.look 1)) (.look 2)) (.move 0)) (.move 1))
      (.move 2) = ⟨row P ((endDoes P f u c).1.getD u) ((midDoes P f u c).1.getD c), fun _ => none⟩ := by
  obtain ⟨d0, d1, d2⟩ := row_does (P := P) (f := f) hA u c
  obtain ⟨q0, q1⟩ := hq
  simp only at q0 q1
  obtain ⟨a, ha⟩ : ∃ a, endDoes P f u c = (a, .stay) := ⟨_, Prod.ext rfl q0⟩
  obtain ⟨b, hb⟩ : ∃ b, midDoes P f u c = (b, .stay) := ⟨_, Prod.ext rfl q1⟩
  rw [ha] at d0 d2
  rw [hb] at d1
  rw [hw] at hh
  have l : stepS P w (rots f) (stepS P w (rots f) (stepS P w (rots f) ⟨row P u c, fun _ => none⟩ (.look 0))
      (.look 1)) (.look 2) = ⟨row P u c, ![some (a, .stay), some (b, .stay), some (a, .stay)]⟩ := by
    have al : ∀ m, (row P u c).alive m = true := fun _ => rfl
    simp only [stepS, al, and_self, ↓reduceIte, d0, ne_eq, Fin.isValue, one_ne_zero, not_false_eq_true,
      Function.update_of_ne, d1, d2, Motion.de, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide, State.mk.injEq, true_and]
    funext m
    fin_cases m <;> simp [Function.update]
  rw [l, ha, hb]
  have hm : ∀ (s : State (P.extra + 1)) (i : Fin 3) (a : Option (Fin (P.extra + 1))),
      s.cfg.alive i = true → s.cfg.shape i = ⟨rowStart i, none⟩ → s.pending i = some (a, .stay) →
      stepS P w (rots f) s (.move i) = ⟨⟨s.cfg.shape, Function.update s.cfg.colour i
        (a.getD (s.cfg.colour i)), s.cfg.alive⟩, Function.update s.pending i none⟩ := by
    intro s i a h1 h2 h3
    simp only [stepS, h1, ↓reduceIte, h3, act_stay h1 h2 (hh i)]
  rw [hm _ 0 a rfl rfl rfl, hm _ 1 b rfl rfl (by simp), hm _ 2 a rfl rfl (by simp)]
  simp only [row, State.mk.injEq, Config.mk.injEq, true_and, and_true]
  constructor <;> funext m <;> fin_cases m <;> simp [Function.update]

/-- As long as the rounds are quiet, the line stays and the colours are `tint`. -/
theorem go_syn (hw : w.start = rowStart) (hh : ∀ m, w.start m ≠ w.hole)
    (hA : ∀ m, Clear w.area (rowStart m)) (n : ℕ) (hq : ∀ m < n, Quiet P f (tint P f m)) :
    go P w (rots f) syn (initial P w) (6 * n) =
      ⟨row P (tint P f n).1 (tint P f n).2, fun _ => none⟩ := by
  induction n with
  | zero =>
    change initial P w = _
    simp only [initial, row, tint, hw, State.mk.injEq, Config.mk.injEq, true_and, and_true]
    funext m
    fin_cases m <;> rfl
  | succ n ih =>
    have h := quiet_round hw hh hA (hq n (by omega))
    rw [← ih fun m hm => hq m (by omega)] at h
    have e0 : syn (6 * n) = .look 0 := by simp [syn]
    have e1 : syn (6 * n + 1) = .look 1 := by simp [syn, show (6 * n + 1) % 6 = 1 by omega]
    have e2 : syn (6 * n + 2) = .look 2 := by simp [syn, show (6 * n + 2) % 6 = 2 by omega]
    have e3 : syn (6 * n + 3) = .move 0 := by simp [syn, show (6 * n + 3) % 6 = 3 by omega]
    have e4 : syn (6 * n + 4) = .move 1 := by simp [syn, show (6 * n + 4) % 6 = 4 by omega]
    have e5 : syn (6 * n + 5) = .move 2 := by simp [syn, show (6 * n + 5) % 6 = 5 by omega]
    rw [← e0, ← e1, ← e2, ← e3, ← e4, ← e5] at h
    exact h

theorem rots_chirality : CommonChirality (rots f) := by
  intro m; fin_cases m <;> rfl

theorem line_has {b : Node} (hb : Fresh.Free b) (m : Fin 3) : rowStart m ≠ b :=
  (line_admitted hb).start_safe m

end Line

end TwoColourClash

/-! ## The results -/

/-- **Hasty stayers without a clash that happens fail**, with any number of colours. This is
`twoColourStayers_hasty_fails` with `Clashes` replaced by the stronger property `ClashReached`. -/
theorem twoColourClash_hasty_fails (P : Algo) (hP : (P.rule (TwoColourExact.seesNobody _)).2 = .stay)
    (hC : ¬ TwoColourClash.ClashReached P) (hH : TwoColourWalkers.Hasty P) :
    ∃ w : World, w.Admitted ∧ ¬ Solves .exact P w := by
  open TwoColourClash TwoColourStayers TwoColourWalkers TwoColourExact in
  by_contra hcon
  push Not at hcon
  obtain ⟨w, i, ρ, x, hw, hcl, hd, hf⟩ := hH
  obtain ⟨j, k, hjk, hij, hik⟩ : ∃ j k, j ≠ k ∧ i ≠ j ∧ i ≠ k := by
    clear * -
    revert i; decide
  obtain ⟨d, rfl⟩ := toward_next hd
  change ∀ j, w.start i + dirVec d ≠ w.start j at hf
  obtain ⟨A, hA, hsy, h9⟩ := big_area w.start j k
  obtain ⟨hw', h6⟩ := moved_admitted hw hA h9 fun m => (hf m).symm
  let o : Fin 3 → LocalOrientation := fun m =>
    if m = i then ⟨ρ, false⟩ else if m = k then ⟨3, false⟩ else ⟨0, false⟩
  have oi : o i = ⟨ρ, false⟩ := ite_eq_left rfl
  have oj : o j = ⟨0, false⟩ := by simp only [o, hij.symm, hjk, ↓reduceIte]
  have ok : o k = ⟨3, false⟩ := by simp only [o, hik.symm, ↓reduceIte]
  have ho : CommonChirality o := by
    intro m
    rcases three hij hik hjk m with rfl | rfl | rfl
    · rw [oi]
    · rw [oj]
    · rw [ok]
  refine first_step (o := o) hP hC hw' (hcon _ hw') ho h6 hij hik hjk hsy (by rw [ok, oj]; decide) .start
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl ?_
  rw [oi]
  exact (congrArg Prod.snd (decision_clear P (s := (initial P w).cfg) (clear_room (h9 i)) hcl _)).trans hd

/-- **What a stayer must do on a straight start** if no clash happens, with any number of colours. Give
the three particles the rotations `f`, `f`, `f + 3` and let them act in rounds. A solver of all admitted
instances reaches a round, after rounds that only recolour, in which an end expands while the middle and
the other end differ in colour, or somebody expands toward an occupied node. -/
theorem twoColourClash_line (P : Algo) (hP : (P.rule (TwoColourExact.seesNobody _)).2 = .stay)
    (hC : ¬ TwoColourClash.ClashReached P) (hS : ∀ w : World, w.Admitted → Solves .exact P w) (f : ZMod 6) :
    ∃ n, (∀ m < n, TwoColourClash.Quiet P f (TwoColourClash.tint P f m)) ∧
      TwoColourClash.Opens P f (TwoColourClash.tint P f n) := by
  open TwoColourClash TwoColourStayers TwoColourWalkers TwoColourExact in
  by_contra hno
  push Not at hno
  have h1 : Fresh.Free (0, 1) := by decide
  have h2 : Fresh.Free (0, 2) := by decide
  -- the state after `n` quiet rounds, in a world with a symmetric area
  have reach : ∀ {w : World}, w.start = rowStart → (∀ m, w.start m ≠ w.hole) →
      (∀ m, Clear w.area (rowStart m)) → ∀ n, (∀ m < n, Quiet P f (tint P f m)) →
      Reached P w (rots f) ⟨row P (tint P f n).1 (tint P f n).2, fun _ => none⟩ := by
    intro w hw hh hA n hq
    rw [← go_syn hw hh hA n hq]
    exact Reached.start.plays (syn_plays fun _ => rfl) _
  -- nobody expands from the line
  have fails : ∀ n, (∀ m < n, Quiet P f (tint P f m)) → ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k →
      (rots f k).rot = (rots f j).rot + 3 →
      (row P (tint P f n).1 (tint P f n).2).colour j = (row P (tint P f n).1 (tint P f n).2).colour k →
      ∀ x, (decision P Fresh.field (row P (tint P f n).1 (tint P f n).2) i (rots f i)).2 = .toward x →
      ∃ m, rowStart m = x := by
    intro n hq i j k hij hik hjk ho hc x hx
    by_contra hf
    push Not at hf
    obtain ⟨d, rfl⟩ := toward_next hx
    change ∀ m, rowStart m ≠ rowStart i + dirVec d at hf
    obtain ⟨A, hA, hsy, h9⟩ := big_area rowStart j k
    obtain ⟨hw', h6⟩ := moved_admitted (line_admitted h1) hA h9 hf
    have hcl : ∀ m, Clear A (rowStart m) := fun m => clear_room (h9 m)
    refine first_step (o := rots f) hP hC hw' (hS _ hw') rots_chirality h6 hij hik hjk hsy ho
      (reach rfl hf hcl n hq) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hc ?_
    exact (congrArg Prod.snd (decision_clear P (s := row P (tint P f n).1 (tint P f n).2) (hcl i)
      (field_clear i) _)).trans hx
  have quiet : ∀ n, ∀ m < n, Quiet P f (tint P f m) := by
    intro n
    induction n with
    | zero => exact fun m hm => absurd hm (Nat.not_lt_zero m)
    | succ n ih =>
      intro m hm
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
      · exact ih m hm
      have hO := hno m ih
      unfold Opens at hO
      push Not at hO
      obtain ⟨o1, o2⟩ := hO
      constructor
      · cases he : (endDoes P f (tint P f m).1 (tint P f m).2).2 with
        | stay => rfl
        | toward x =>
          exfalso
          obtain ⟨e1, e2⟩ := o1 x he
          obtain ⟨l, hl⟩ := fails m ih (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) rfl
            e1.symm x he
          obtain ⟨d, hd⟩ := toward_next he
          change x = (-1, 0) + dirVec d at hd
          clear * - hl hd e2
          subst hd
          revert l d
          decide
      · cases he : (midDoes P f (tint P f m).1 (tint P f m).2).2 with
        | stay => rfl
        | toward x =>
          exfalso
          obtain ⟨e1, e2⟩ := o2 x he
          obtain ⟨l, hl⟩ := fails m ih (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) rfl
            rfl x he
          obtain ⟨d, hd⟩ := toward_next he
          change x = (0, 0) + dirVec d at hd
          clear * - hl hd e1 e2
          subst hd
          revert l d
          decide
  -- nobody ever moves: two holes cannot be told apart
  have hg : ∀ b, Fresh.Free b → ∃ t, ∀ u ≥ t,
      Named P (Fresh.line b) (rots f) (go P (Fresh.line b) (rots f) syn (initial P _) u) := fun b hb =>
    have hp := syn_plays (P := P) (w := Fresh.line b) (o := rots f) (s := initial P _) fun _ => rfl
    (Reached.start.good (hS _ (line_admitted hb)) rots_chirality) _ hp.1 hp.2
  obtain ⟨t1, g1⟩ := hg _ h1
  obtain ⟨t2, g2⟩ := hg _ h2
  have n1 := g1 (6 * (t1 + t2)) (by omega)
  have n2 := g2 (6 * (t1 + t2)) (by omega)
  rw [go_syn (w := Fresh.line (0, 1)) rfl (line_has h1) field_clear _ (quiet _)] at n1
  rw [go_syn (w := Fresh.line (0, 2)) rfl (line_has h2) field_clear _ (quiet _)] at n2
  have c1 := n1.2 0 rfl
  have c2 := n2.2 0 rfl
  have := Finset.singleton_injective (c1.symm.trans c2)
  exact absurd this (by decide)

/-- **A class that fails, rules that recolour first included**, with any number of colours: stayers in
which no clash happens and which, for some rotation `f`, open no straight line in one of the ways of
`Opens`, whatever the colours of the ends and of the middle. -/
theorem twoColourClash_recolour_fails (P : Algo) (hP : (P.rule (TwoColourExact.seesNobody _)).2 = .stay)
    (hC : ¬ TwoColourClash.ClashReached P) (f : ZMod 6) (hf : ∀ a, ¬ TwoColourClash.Opens P f a) :
    ∃ w : World, w.Admitted ∧ ¬ Solves .exact P w := by
  by_contra hcon
  push Not at hcon
  obtain ⟨n, -, h⟩ := twoColourClash_line P hP hC hcon f
  exact hf _ h

/-- **What is left of `twoColourExact_left_stay`**: stayers with a clash that happens, and stayers that
are not hasty and open the straight line, in every rotation, in one of the ways of `Opens`. -/
theorem twoColourClash_left_iff : twoColourExact_left_stay ↔ ∀ P : Algo, P.colours = 2 →
    (P.rule (TwoColourExact.seesNobody _)).2 = .stay →
    (TwoColourClash.ClashReached P ∨ (¬ TwoColourWalkers.Hasty P ∧
      ∀ f, ∃ n, (∀ m < n, TwoColourClash.Quiet P f (TwoColourClash.tint P f m)) ∧
        TwoColourClash.Opens P f (TwoColourClash.tint P f n))) →
    ∃ w : World, w.Admitted ∧ ¬ Solves .exact P w := by
  refine ⟨fun h P h1 h2 _ => h P h1 h2, fun h P h1 h2 => ?_⟩
  by_cases hC : TwoColourClash.ClashReached P
  · exact h P h1 h2 (Or.inl hC)
  by_cases hH : TwoColourWalkers.Hasty P
  · exact twoColourClash_hasty_fails P h2 hC hH
  by_contra hcon
  exact hcon (h P h1 h2 (Or.inr ⟨hH, twoColourClash_line P h2 hC (by push Not at hcon; exact hcon)⟩))

/-! ## The new conditions are weaker, and the classes are not empty -/

namespace TwoColourClash

open TwoColourExact TwoColourWalkers TwoColourStayers

/-- `timid` of `TwoColourStayers.lean`, but a particle that sees colour 1 next to it, in direction 0,
goes for it. Nobody ever takes colour 1. -/
def quirkRule (v : View 2) : Option (Fin 2) × Silbot.Action :=
  if v.near 0 = .contracted 1 then (none, .expand 0) else timidRule v

/-- The algorithm with this rule. It names nothing. -/
abbrev quirk : Algo := ⟨1, quirkRule, fun _ => ∅⟩

theorem quirk_stays : (quirk.rule (seesNobody _)).2 = .stay := by
  simp [quirkRule, timidRule, seesNobody]

theorem quirk_clashes : Clashes quirk := by
  refine ⟨Fresh.field, ⟨![⟨(0, 0), none⟩, ⟨(0, 5), none⟩, ⟨(1, 0), none⟩], ![1, 0, 1], ![true, false, true]⟩,
    0, 2, 0, (0, 0), (1, 0), (1, 0), by decide, rfl, rfl, by decide, rfl, rfl, rfl, ?_, Or.inl rfl⟩
  decide +kernel

theorem quirk_hasty : Hasty quirk := by
  have hf : Fresh.Free ((0, 5) : Node) := by decide
  refine ⟨Fresh.line (0, 5), 1, 0, (0, 1), line_admitted hf, field_clear 1, ?_, ?_⟩
  · decide +kernel
  · decide

/-- What a particle reads as `contracted a` has colour `a`. -/
theorem cell_colour {c : ℕ} {A : Area} {s : Config c} {u x : Node} {o : LocalOrientation} {a : Fin c}
    (h : cell A s u o x = .contracted a) : ∃ m, s.colour m = a := by
  unfold cell at h
  split_ifs at h
  cases ha : s.at x with
  | none => rw [ha] at h; exact nomatch h
  | some m =>
    rw [ha] at h
    simp only at h
    split at h
    · exact ⟨m, Cell.contracted.inj h⟩
    · exact nomatch h

theorem quirk_colour (v : View 2) : (quirk.rule v).1 = none := by
  change (quirkRule v).1 = none
  unfold quirkRule timidRule
  split_ifs <;> rfl

/-- In every run all particles keep colour 0. -/
theorem quirk_zero {w : World} {o : Fin 3 → LocalOrientation} {s : State (quirk.extra + 1)}
    (h : Reached quirk w o s) :
    (∀ m, s.cfg.colour m = 0) ∧ ∀ m a, s.pending m = some a → a.1 = none := by
  induction h with
  | start => exact ⟨fun _ => rfl, fun _ _ h => nomatch h⟩
  | @step s e _ _ ih =>
    obtain ⟨h1, h2⟩ := ih
    cases e with
    | idle => exact ⟨h1, h2⟩
    | look i =>
      simp only [stepS]
      split_ifs
      · refine ⟨h1, fun m a ha => ?_⟩
        by_cases hm : m = i
        · subst hm
          simp only [Function.update_self, Option.some.injEq] at ha
          rw [← ha]
          unfold decision
          split_ifs
          · exact quirk_colour _
          · rfl
        · simp only [Function.update_of_ne hm] at ha
          exact h2 m a ha
      · exact ⟨h1, h2⟩
    | move i =>
      simp only [stepS]
      split_ifs
      · cases hp : s.pending i with
        | none => exact ⟨h1, h2⟩
        | some b =>
          refine ⟨fun m => ?_, fun m a ha => ?_⟩
          · by_cases hm : m = i
            · subst hm
              simp only [actS, Function.update_self, h2 _ _ hp, Option.getD_none]; exact h1 _
            · simp only [actS, Function.update_of_ne hm]; exact h1 m
          · by_cases hm : m = i
            · subst hm; simp at ha
            · simp only [Function.update_of_ne hm] at ha
              exact h2 m a ha
      · exact ⟨h1, h2⟩

/-- **`quirk` clashes only in states that no run reaches.** So `twoColourClash_hasty_fails` covers rules
that `twoColourStayers_hasty_fails` does not cover. -/
theorem quirk_no_clash : ¬ ClashReached quirk := by
  rintro ⟨w, r, t, i, j, p, q, x, -, hr, -, hpq, hi, hj, hm, -, si, sj, hc, hd, hx⟩
  have h0 := (quirk_zero ((reached_iff hr.1).2 ⟨r, t, hr, rfl, rfl⟩)).1
  refine timid_no_clash ⟨w.area, _, i, j, (r.orient i).rot, p, q, x, hpq, hi, hj, hm, si, sj, hc, ?_, hx⟩
  have hv : quirkRule (look w.area (states quirk w r t).cfg i (r.orient i)) =
      timidRule (look w.area (states quirk w r t).cfg i (r.orient i)) := by
    refine ite_eq_right fun h => ?_
    obtain ⟨m, h⟩ := cell_colour h
    rw [h0 m] at h
    exact absurd h (by decide)
  have : decision timid w.area (states quirk w r t).cfg i ⟨(r.orient i).rot, false⟩ =
      decision quirk w.area (states quirk w r t).cfg i (r.orient i) := by
    rw [show (⟨(r.orient i).rot, false⟩ : LocalOrientation) = r.orient i by rw [← hr.1 i]]
    unfold decision
    change _ = if _ then ((quirkRule _).1, resolve _ _ _ (quirkRule _).2) else _
    rw [hv]
  rw [this, hd]

/-- A rule that recolours first. A particle between two others of colour 0 takes colour 1. A particle that
sees colour 1 next to it, in direction 0 or 3, takes colour 1. A particle between two others of colour 1 expands. -/
def patientRule (v : View 2) : Option (Fin 2) × Silbot.Action :=
  if v.near 0 = .contracted 1 ∧ v.near 3 = .contracted 1 then (none, .expand 1)
  else if v.near 0 = .contracted 0 ∧ v.near 3 = .contracted 0 then (some 1, .stay)
  else if v.near 0 = .contracted 1 ∨ v.near 3 = .contracted 1 then (some 1, .stay)
  else (none, .stay)

/-- The algorithm with this rule. It names nothing. -/
abbrev patient : Algo := ⟨1, patientRule, fun _ => ∅⟩

theorem patient_stays : (patient.rule (seesNobody _)).2 = .stay := by
  simp [patientRule, seesNobody]

theorem patient_goes {v : View 2} (h : (patientRule v).2 ≠ .stay) :
    v.near 0 = .contracted 1 ∧ v.near 3 = .contracted 1 := by
  by_contra hn
  apply h
  unfold patientRule
  rw [ite_eq_right hn]
  split_ifs <;> rfl

theorem patient_toward {A : Area} {s : Config 2} {i : Fin 3} {o : LocalOrientation} {x : Node}
    (h : (decision patient A s i o).2 = .toward x) :
    (look A s i o).near 0 = .contracted 1 ∧ (look A s i o).near 3 = .contracted 1 := by
  refine patient_goes fun hs => ?_
  unfold decision at h
  split_ifs at h
  change resolve _ _ _ (patientRule _).2 = _ at h
  rw [hs] at h
  exact nomatch h

theorem patient_no_clash : ¬ Clashes patient := by
  rintro ⟨A, s, i, j, ρ, p, q, x, -, hi, hj, hm, si, sj, -, hd, -⟩
  obtain ⟨h1, h2⟩ := patient_toward hd
  obtain ⟨n1, m1, a1, e1⟩ := cell_contracted h1
  obtain ⟨n2, m2, a2, e2⟩ := cell_contracted h2
  have f1 : m1 = j := (hm m1 a1).resolve_left (by rintro rfl; exact n1 e1.symm)
  have f2 : m2 = j := (hm m2 a2).resolve_left (by rintro rfl; exact n2 e2.symm)
  rw [f1] at e1
  rw [f2, e1] at e2
  have := add_left_cancel e2
  simp only [LocalOrientation.toGlobal, Bool.false_eq_true, ↓reduceIte] at this
  clear * - this
  revert ρ; decide

/-- `patient` is not hasty, so the theorems about hasty rules say nothing about it. -/
theorem patient_not_hasty : ¬ Hasty patient := by
  rintro ⟨w, i, ρ, x, -, -, hd, -⟩
  obtain ⟨m, h⟩ := cell_colour (o := ⟨ρ, false⟩) (patient_toward hd).1
  exact absurd (show (0 : Fin 2) = 1 from h) (by decide)

theorem patient_opens : ∀ a, ¬ Opens patient 0 a := by
  have h1 : ∀ u c : Fin 2, (endDoes patient 0 u c).2 = .stay := by decide +kernel
  have h2 : ∀ u c : Fin 2, (midDoes patient 0 u c).2 = .stay ∨
      (midDoes patient 0 u c).2 = .toward (0, 1) := by decide +kernel
  rintro ⟨u, c⟩ (⟨x, h, -⟩ | ⟨x, h, hx⟩)
  · rw [h1 u c] at h; exact nomatch h
  · rcases h2 u c with h' | h' <;> rw [h'] at h
    · exact nomatch h
    · obtain rfl := Silbot.Decision.toward.inj h
      revert hx; decide

/-- On the straight line `patient` recolours for two rounds and then expands. -/
theorem patient_recolours : tint patient 0 1 = (0, 1) ∧ tint patient 0 2 = (1, 1) ∧
    (midDoes patient 0 1 1).2 = .toward (0, 1) := by decide +kernel

end TwoColourClash

end MobilityMatters.Survey.BlackHoleSearchAmoebots
