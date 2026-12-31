module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.ProximityAllAreas

@[expose] public section

/-!
# A linear time bound for the two-colour rule of `ProximityAllAreas.lean`: at most `12 N + 18` rounds

Hub task #7391 (continues #7379). Model: `model_proximity` of `ParticleModel.lean`, unchanged, with its
declared restrictions. Source: [DiLuna2026Proximity], arXiv 2611.12170v1; pages are PDF pages. `N` is the
number of nodes of the area (`Model.size`).

**The rule is ours (`proximityAll`) and not the source's algorithm OPBHS.** OPBHS as printed fails
(`theorem5_printed_false` in `ProximityOpbhs.lean`), so its time is not bounded here.

| Source | Lean name | Status |
|---|---|---|
| epoch: it "ends when all the particles have completed an activation at least once" (p. 4) | `Epoch`, `Silbot.Rounds`, `UniformBound`, `Model.time` of `ParticleModel.lean` | DEFINED there, used unchanged; comparison below |
| Theorem 5, "at most 18n epochs" (p. 22), for our rule and not for OPBHS | `uniform_eighteen`, `time_eighteen` | PROVED. Hypothesis: `w.Admitted` |
| at most `12 N + 18` rounds (ours) | `uniform_twelve`, `time_twelve` | PROVED. Hypothesis: `w.Admitted` |
| the hole-free walk of `fullTable` enters the hole within `6 N + 9` moves (ours) | `all_hits` | PROVED. Hypothesis: `w.Admitted` |
| a walk of at most `n` moves takes at most `2 n` rounds, for every table and every admissible run (ours) | `uniform_of_hitsIn`, `solved_in` | PROVED. Hypotheses: `w.Admitted`; `HitsIn`, the walk from the start enters the hole within `n` moves |
| pass, turn, sweeps, with their costs (ours) | `pass`, `turn`, `sweep`, `sweep_back`, `gait_total` | PROVED. Hypotheses as in `ProximityAllAreas.lean`, and a budget (`Bud`), which exists for every `Shape` (`bud_exists`) |
| row `obligation_DiLuna2026Proximity_proximity_0_at_model`: three particles, two colours, `O(N)` rounds, on the admitted instances | `row_proximity_0` | PROVED, with exactly that type (constant 18). No hypothesis. The witness is our rule, not OPBHS |
| the same as `Claim`, with `18 N` and `O(N)` | `Proposed`, `ProposedBigO`; `proposed`, `proposedBigO` | PROVED over `admittedModel` |
| lower bound `Ω(n)` (p. 22, one sentence) | - | not in this file: `ProximityTimeLower.row_lb_proximity_2` |

## What a round is

The first epoch of the source "starts when the first particle is activated, and ends when all the particles
have completed an activation at least once. Then, the subsequent activation of a particle starts the second
epoch" (p. 4). In the model an activation is a look and a later move. `Epoch r s a b` asks for a look and a
later move of every particle inside `[a, b)`, and `Silbot.Rounds` ends each round at the first such `b`, so
a round cannot be stretched. `Model.time` is the least number of rounds that is enough for every admissible
run. Two details are readings of ours: an activation that began before the round and ends in it does not
count for this round (the source starts the next epoch with a new activation), and a destroyed particle is
excused, since it is never activated again.

## The proof

* **Two rounds for each move.** While a particle has to move, the others do nothing. In every round it
  looks and then moves, so one round is enough for the expansion (or the new colour) and one more for the
  contraction (`in_epoch`). A stale decision to stay does not cost a round: a particle with a pending
  decision cannot look, so the look that counts comes after it.
* **The cost of a pass** is known exactly (`Q`).
* **The cost of a turn.** The checker of `ProximityAllAreas.lean` is run again with one more test
  (`turnB`): two for each move of the turn, and the cost of the next pass, are together at most three times
  the number of nodes of the two rows of that pass (`turnBL_ok`, `turnBR_ok`, kernel `decide`, no compiled
  code).
* **The sum.** In one direction each row is in at most two passes, which gives `6 N`. The rows are swept at
  most there and back, with one more pass at the last row.

## Why `Proposed` is over `admittedModel`

`TimeHolds` with a bound other than `finite` speaks of every world of the model, also of worlds which are
not admitted: areas that are not proper, or a start on the black hole. Nothing is claimed about them, here or
in the source. `admittedModel` is `model_proximity` with the admitted worlds only; every measure, the goal and
the time are the same. The generated row (restated on 27 Dec 2026) keeps `model_proximity` and asks for the
bound on the admitted worlds only.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

namespace ProximityLinear

open ProximityRepaired
open ProximityAllAreas hiding solved_of_hitsT hits_rho walk_iter step_of gait_step gait_end any_of turn_run
  turn_go turn start_run start_zero start_turned all_hits pass sweep sweep_back runF_sound

/-! ## Counted walks, and two epochs for each move -/

/-- **The walk enters `h` within `n` moves**, whatever the frames: `HitsT` of `ProximityAllAreas.lean` with
a counter. A move is a new colour or an expansion with its contraction. -/
inductive HitsIn (T : Tree) (A : Area) (h : Node) : ℕ → (Fin 3 → Pawn) → Prop
  | step (n : ℕ) (f : Fin 3 → Pawn) (m i j : Fin 3) (hmi : m ≠ i) (hmj : m ≠ j) (hij : i ≠ j)
      (good : GoodT T (hasB A) (f m) (f i) (f j))
      (next : ∀ p ∈ resT T (hasB A) (f m) (f i) (f j), p.1 ≠ h →
        HitsIn T A h n (Function.update f m p)) :
      HitsIn T A h (n + 1) f

section Epochs

variable {T : Tree}

/-- As `awaitT`: the first event `e` from `t` on, with the invariant at every time up to it. -/
theorem awaitIn {w : World} {r : Silbot.Run (Fin 3)} {e : Silbot.Event (Fin 3)} {I : State 2 → Prop}
    (hI : ∀ t, I (states (algoT T) w r t) → r.ev t ≠ e → I (states (algoT T) w r (t + 1))) :
    ∀ n t, I (states (algoT T) w r t) → r.ev (t + n) = e →
      ∃ v ≥ t, r.ev v = e ∧ (∀ u, t ≤ u → u < v → r.ev u ≠ e) ∧
        ∀ u, t ≤ u → u ≤ v → I (states (algoT T) w r u) := by
  have one : ∀ t, I (states (algoT T) w r t) → r.ev t = e →
      ∃ v ≥ t, r.ev v = e ∧ (∀ u, t ≤ u → u < v → r.ev u ≠ e) ∧
        ∀ u, t ≤ u → u ≤ v → I (states (algoT T) w r u) := fun t h he =>
    ⟨t, le_rfl, he, fun u h1 h2 => absurd h1 (by omega), fun u _ _ => by
      rw [show u = t by omega]; exact h⟩
  intro n
  induction n with
  | zero => exact fun t h he => one t h he
  | succ n ih =>
    intro t h he
    by_cases h' : r.ev t = e
    · exact one t h h'
    · obtain ⟨v, hv, h2, h3, h4⟩ := ih (t + 1) (hI t h h') (by rw [← he]; congr 1; omega)
      refine ⟨v, by omega, h2, fun u h5 h6 => ?_, fun u h5 h6 => ?_⟩
      · rcases Nat.eq_or_lt_of_le h5 with rfl | h7
        · exact h'
        · exact h3 u h7 h6
      · rcases Nat.eq_or_lt_of_le h5 with rfl | h7
        · exact h
        · exact h4 u h7 h6

/-- In a fair run every round is followed by a round. -/
theorem next_round {c : ℕ} {r : Silbot.Run (Fin 3)} {s : ℕ → State c} (hf : Silbot.Fair r) {k a : ℕ}
    (hR : Silbot.Rounds (Epoch r s) k a) : ∃ b, Epoch r s a b ∧ Silbot.Rounds (Epoch r s) (k + 1) b := by
  classical
  have ex : ∃ b, Epoch r s a b := by
    have key : ∀ i : Fin 3, ∃ l ≥ a, ∃ m > l, r.ev l = .look i ∧ r.ev m = .move i := by
      intro i
      obtain ⟨⟨l, hl, h1⟩, -⟩ := hf i a
      obtain ⟨-, m, hm, h2⟩ := hf i (l + 1)
      exact ⟨l, hl, m, hm, h1, h2⟩
    choose l hl m hm h1 h2 using key
    refine ⟨a + m 0 + m 1 + m 2 + 1, by omega, fun i => Or.inr ⟨l i, hl i, m i, hm i, ?_, h1 i, h2 i⟩⟩
    fin_cases i <;> simp <;> omega
  exact ⟨Nat.find ex, Nat.find_spec ex, .next hR (Nat.find_spec ex) fun u hu => Nat.find_min ex hu⟩

/-- **A whole activation within the epoch**: if `m` lives up to `t2`, its first look from `t` on is `t1` and
its first move after that is `t2`, then every epoch that begins at `t` or later ends after `t2`. -/
theorem in_epoch {c : ℕ} {r : Silbot.Run (Fin 3)} {s : ℕ → State c} {a b t t1 t2 : ℕ} {m : Fin 3}
    (hE : Epoch r s a b) (hta : t ≤ a) (_ : t ≤ t1) (_ : t1 + 1 ≤ t2)
    (F1 : ∀ u, t ≤ u → u < t1 → r.ev u ≠ .look m) (F2 : ∀ u, t1 + 1 ≤ u → u < t2 → r.ev u ≠ .move m)
    (ha : ∀ u, t ≤ u → u ≤ t2 → (s u).cfg.alive m = true) : t2 + 1 ≤ b := by
  obtain ⟨hab, hE⟩ := hE
  by_contra hcon
  rcases hE m with hd | ⟨l, hl, v, hv, hvb, e1, e2⟩
  · rw [ha b (by omega) (by omega)] at hd; exact nomatch hd
  · have : t1 ≤ l := by
      by_contra h'
      exact F1 l (by omega) (by omega) e1
    exact F2 v (by omega) (by omega) e2

/-- **Two epochs for each move**: if the walk enters the black hole within `n` moves from a configuration
that is reached by the end of round `k`, the run is solved by the end of round `k + 2 n`. -/
theorem solved_in {w : World} {r : Silbot.Run (Fin 3)} (hr : Admissible (algoT T) w r)
    {n : ℕ} {f : Fin 3 → Pawn} (H : HitsIn T w.area w.hole n f) :
    (∀ i, w.area.Has (f i).1 ∧ (f i).1 ≠ w.hole) →
    ∀ t k a, Silbot.Rounds (Epoch r (states (algoT T) w r)) k a → t ≤ a →
      (states (algoT T) w r t).cfg = cfgOf f →
      (∀ i d, (states (algoT T) w r t).pending i = some d → Null (f i).2 d) →
      ∃ t', SolvedFrom .proximity (algoT T) w r t' ∧ ∃ k' ≤ k + 2 * n, ∃ u ≥ t',
        Silbot.Rounds (Epoch r (states (algoT T) w r)) k' u := by
  obtain ⟨ho, hph, hf⟩ := hr
  induction H with
  | step n0 f m i j hmi hmj hij hG _ ih =>
  intro safe t k0 a0 hR0 hta ht hpt
  obtain ⟨b1, hE1, hR1⟩ := next_round hf hR0
  obtain ⟨⟨nmi, nmj, nij⟩, idi, idj, hne, hres⟩ := hG
  have hcases := three m i j hmi hmj hij
  have only : ∀ l, l ≠ m → l = i ∨ l = j := fun l hl => (hcases l).resolve_left hl
  have nullOf : ∀ (u : Pawn) (d : Decided 2), Does w.area u u d → Null u.2 d := by
    rintro u d ⟨h1, ⟨-, h2⟩ | ⟨h2, -⟩⟩
    · exact ⟨h2, h1⟩
    · exact absurd h2 (SimpleGraph.irrefl lattice)
  have nulli : ∀ q : ZMod 6, Null (f i).2 (decision (algoT T) w.area (cfgOf f) i ⟨q, false⟩) := by
    intro q
    rcases decision_restT (A := w.area) hmi.symm hij hmj nmi.symm nij nmj (safe m).1 (safe j).1 q with
      ⟨-, h⟩ | ⟨p, hp, h⟩
    · rw [h]; exact ⟨rfl, rfl⟩
    · rw [idi p hp] at h; exact nullOf _ _ h
  have nullj : ∀ q : ZMod 6, Null (f j).2 (decision (algoT T) w.area (cfgOf f) j ⟨q, false⟩) := by
    intro q
    rcases decision_restT (A := w.area) hmj.symm hij.symm hmi nmj.symm nij.symm nmi (safe m).1
      (safe i).1 q with ⟨-, h⟩ | ⟨p, hp, h⟩
    · rw [h]; exact ⟨rfl, rfl⟩
    · rw [idj p hp] at h; exact nullOf _ _ h
  -- the two others stay while nobody is expanded
  have by1 : BystandT T w.area w.hole (cfgOf f) m := by
    intro l hl
    refine ⟨rfl, rfl, (safe l).2, ?_⟩
    rcases only l hl with h | h
    · rw [h]; exact nulli
    · rw [h]; exact nullj
  -- 1. wait until the mover looks
  obtain ⟨⟨u, hu, hlook⟩, -⟩ := hf m t
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨t1, ht1, hl1, F1, J1⟩ := awaitIn (w := w) (r := r) (e := .look m)
    (I := Phase (cfgOf f) m fun o => ∀ d, o = some d → Null (f m).2 d)
    (fun t P he => by
      by_cases he' : r.ev t = .move m
      · show Phase _ _ _ (State.step (algoT T) w r.orient (states (algoT T) w r t) (r.ev t))
        rw [he']
        generalize states (algoT T) w r t = s at P
        obtain ⟨cfg, pend⟩ := s
        obtain ⟨hc, hQ, hrr⟩ := P
        change cfg = cfgOf f at hc
        subst hc
        cases hp : pend m with
        | none =>
          rw [step_move_idle (s := ⟨cfgOf f, pend⟩) (algoT T) w _ (Or.inr hp)]
          exact ⟨rfl, hQ, hrr⟩
        | some d =>
          rw [step_move (s := ⟨cfgOf f, pend⟩) (algoT T) w _ rfl hp,
            act_null (s := cfgOf f) rfl rfl (safe m).2 (hQ d hp)]
          refine ⟨rfl, ?_, fun l hl d hd => hrr l hl d ?_⟩
          · intro d hd
            change Function.update pend m none m = some d at hd
            rw [Function.update_self] at hd; exact nomatch hd
          · change Function.update pend m none l = some d at hd
            rwa [Function.update_of_ne hl] at hd
      · exact P.keepT ho by1 _ he he')
    n t ⟨ht, hpt m, fun l _ => hpt l⟩ hlook
  have P1 := J1 t1 ht1 le_rfl
  -- its decision
  obtain ⟨p, hp, hdoes⟩ : ∃ p ∈ resT T (hasB w.area) (f m) (f i) (f j),
      Does w.area (f m) p (decision (algoT T) w.area (cfgOf f) m (r.orient m)) := by
    rw [oriented (ho m)]
    rcases decision_restT (A := w.area) hmi hmj hij nmi nmj nij (safe i).1 (safe j).1
      (r.orient m).rot with ⟨h, -⟩ | h
    · exact absurd h hne
    · exact h
  obtain ⟨-, hpos⟩ := hres p hp
  generalize hdec : decision (algoT T) w.area (cfgOf f) m (r.orient m) = dec at hdoes
  have P2 : Phase (cfgOf f) m (fun o => o = some dec) (states (algoT T) w r (t1 + 1)) := by
    have hnone : (states (algoT T) w r t1).pending m = none :=
      (hph t1 m (by rw [P1.cfg]; rfl)).1 hl1
    show Phase _ _ _ (State.step (algoT T) w r.orient (states (algoT T) w r t1) (r.ev t1))
    rw [hl1, step_look (algoT T) w _ (by rw [P1.cfg]; rfl) hnone]
    refine ⟨P1.cfg, ?_, fun l hl d hd => P1.rest l hl d ?_⟩
    · show Function.update _ m _ m = _
      rw [Function.update_self, P1.cfg, hdec]
    · change Function.update (states (algoT T) w r t1).pending m _ l = some d at hd
      rwa [Function.update_of_ne hl] at hd
  -- 2. wait until it moves
  obtain ⟨-, ⟨u, hu, hmove⟩⟩ := hf m (t1 + 1)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨t2, ht2, hl2, F2, J2⟩ := awaitIn (w := w) (r := r) (e := .move m)
    (I := Phase (cfgOf f) m fun o => o = some dec)
    (fun t P he => by
      by_cases he' : r.ev t = .look m
      · show Phase _ _ _ (State.step (algoT T) w r.orient (states (algoT T) w r t) (r.ev t))
        rw [he', step_look_idle (algoT T) w _ fun h => nomatch P.mover.symm.trans h.2]
        exact P
      · exact P.keepT ho by1 _ he' he)
    n (t1 + 1) P2 hmove
  have P3 := J2 t2 ht2 le_rfl
  have hb1 : t2 + 1 ≤ b1 := in_epoch hE1 hta ht1 ht2 F1 F2 fun u h1 h2 => by
    rcases Nat.lt_or_ge t1 u with h3 | h3
    · rw [(J2 u h3 h2).cfg]; rfl
    · rw [(J1 u h1 h3).cfg]; rfl
  have pend_after : ∀ l d, Function.update (states (algoT T) w r t2).pending m none l = some d →
      l ≠ m ∧ Null (f l).2 d := by
    intro l d hd
    by_cases hl : l = m
    · rw [hl, Function.update_self] at hd; exact nomatch hd
    · rw [Function.update_of_ne hl] at hd; exact ⟨hl, P3.rest l hl d hd⟩
  have hstep : ∀ C, (∀ ha, (cfgOf f).act w.hole m ha dec = C) →
      states (algoT T) w r (t2 + 1) =
        ⟨C, Function.update (states (algoT T) w r t2).pending m none⟩ := by
    intro C hC
    show State.step (algoT T) w r.orient (states (algoT T) w r t2) (r.ev t2) = _
    have hcfg := P3.cfg
    have hmov := P3.mover
    rw [hl2]
    generalize states (algoT T) w r t2 = s at hcfg hmov
    obtain ⟨cfg, pend⟩ := s
    change cfg = cfgOf f at hcfg
    subst hcfg
    rw [step_move (s := ⟨cfgOf f, pend⟩) (algoT T) w _ rfl hmov]
    exact congrArg (fun c => State.mk c (Function.update pend m none)) (hC rfl)
  -- the next configuration of the walk is reached
  have goOn : p.1 ≠ w.hole → w.area.Has p.1 → ∀ t3 k3 a3,
      Silbot.Rounds (Epoch r (states (algoT T) w r)) k3 a3 → t3 ≤ a3 → k3 ≤ k0 + 2 →
      (states (algoT T) w r t3).cfg = cfgOf (Function.update f m p) →
      (∀ l d, (states (algoT T) w r t3).pending l = some d → l ≠ m ∧ Null (f l).2 d) →
      ∃ t', SolvedFrom .proximity (algoT T) w r t' ∧ ∃ k' ≤ k0 + 2 * (n0 + 1), ∃ u ≥ t',
        Silbot.Rounds (Epoch r (states (algoT T) w r)) k' u := by
    intro hpo hpA t3 k3 a3 hR3 hta3 hk3 hc hq
    have := ih p hp hpo ?_ t3 k3 a3 hR3 hta3 hc ?_
    · obtain ⟨t', h1, k', h2, h3⟩ := this
      exact ⟨t', h1, k', by omega, h3⟩
    · intro l
      by_cases hl : l = m
      · rw [hl, Function.update_self]; exact ⟨hpA, hpo⟩
      · rw [Function.update_of_ne hl]; exact safe l
    · intro l d hd
      obtain ⟨hl, hn⟩ := hq l d hd
      rw [Function.update_of_ne hl]; exact hn
  obtain ⟨hcol, ⟨hsame, hstay⟩ | ⟨hadj, hto⟩⟩ := hdoes
  · -- a new colour only
    have hh : p.1 ≠ w.hole := by rw [hsame]; exact (safe m).2
    have hs := hstep _ fun ha => act_colour ha hsame hstay hcol hh
    exact goOn hh (by rw [hsame]; exact (safe m).1) (t2 + 1) _ _ hR1 hb1 (by omega) (by rw [hs])
      (by rw [hs]; exact pend_after)
  · -- an expansion
    have hne' : p.1 ≠ (f m).1 := hadj.ne'
    obtain ⟨hA, npi, npj, hnext⟩ := hpos.resolve_left hne'
    have hpA : w.area.Has p.1 := by simpa [hasB] using hA
    rw [ite_eq_left hpA] at hto
    have hs := hstep _ fun ha => act_expand' ha hadj hto hcol (safe m).2
    have hfree : ∀ l ≠ m, (f l).1 ≠ p.1 := by
      intro l hl
      rcases only l hl with h | h
      · rw [h]; exact npi.1
      · rw [h]; exact npj.1
    have exp_tail : ((expd f m p).shape m).tail = some p.1 := by simp [expd]
    have exp_other : ∀ l ≠ m, (expd f m p).shape l = ⟨(f l).1, none⟩ := by
      intro l hl; simp [expd, Function.update_of_ne hl]
    have exp_col : ∀ l ≠ m, (expd f m p).colour l = (f l).2 := by
      intro l hl; simp [expd, Function.update_of_ne hl]
    -- the fellow of a bystander
    have fellow : ∀ l ≠ m, ∃ k, ∀ a, a ≠ m → a = l ∨ a = k := by
      intro l hl
      rcases only l hl with h | h
      · exact ⟨j, fun a ha => by rw [h]; exact only a ha⟩
      · exact ⟨i, fun a ha => by rw [h]; exact (only a ha).symm⟩
    have by2 : BystandT T w.area w.hole (expd f m p) m := by
      intro l hl
      refine ⟨rfl, by rw [exp_other l hl], by rw [exp_other l hl]; exact (safe l).2, fun q => ?_⟩
      obtain ⟨k, hk⟩ := fellow l hl
      rw [decision_nullT (k := k) (fun a _ hat => hk a fun h => by
        rw [h, exp_tail] at hat; exact nomatch hat)]
      exact ⟨rfl, rfl⟩
    have P4 : Phase (expd f m p) m (fun o => o = none) (states (algoT T) w r (t2 + 1)) := by
      rw [hs]
      refine ⟨rfl, Function.update_self .., fun l hl d hd => ?_⟩
      rw [exp_col l hl]; exact (pend_after l d hd).2
    obtain ⟨b2, hE2, hR2⟩ := next_round hf hR1
    -- 3. wait until it looks again
    obtain ⟨⟨u, hu, hlook⟩, -⟩ := hf m (t2 + 1)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hu
    obtain ⟨t3, ht3, hl3, F3, J3⟩ := awaitIn (w := w) (r := r) (e := .look m)
      (I := Phase (expd f m p) m fun o => o = none)
      (fun t P he => by
        by_cases he' : r.ev t = .move m
        · show Phase _ _ _ (State.step (algoT T) w r.orient (states (algoT T) w r t) (r.ev t))
          rw [he', step_move_idle (algoT T) w _ (Or.inr P.mover)]
          exact P
        · exact P.keepT ho by2 _ he he')
      n (t2 + 1) P4 hlook
    have P5 := J3 t3 ht3 le_rfl
    have P6 : Phase (expd f m p) m (fun o => o = some (none, .stay))
        (states (algoT T) w r (t3 + 1)) := by
      show Phase _ _ _ (State.step (algoT T) w r.orient (states (algoT T) w r t3) (r.ev t3))
      rw [hl3, step_look (algoT T) w _ (by rw [P5.cfg]; rfl) P5.mover]
      refine ⟨P5.cfg, ?_, fun l hl d hd => P5.rest l hl d ?_⟩
      · show Function.update _ m _ m = _
        rw [Function.update_self, P5.cfg]
        unfold decision
        rw [ite_eq_right (by rw [exp_tail]; exact fun h => nomatch h)]
      · change Function.update (states (algoT T) w r t3).pending m _ l = some d at hd
        rwa [Function.update_of_ne hl] at hd
    -- 4. wait until it contracts
    obtain ⟨-, ⟨u, hu, hmove⟩⟩ := hf m (t3 + 1)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hu
    obtain ⟨t4, ht4, hl4, F4, J4⟩ := awaitIn (w := w) (r := r) (e := .move m)
      (I := Phase (expd f m p) m fun o => o = some (none, .stay))
      (fun t P he => by
        by_cases he' : r.ev t = .look m
        · show Phase _ _ _ (State.step (algoT T) w r.orient (states (algoT T) w r t) (r.ev t))
          rw [he', step_look_idle (algoT T) w _ fun h => nomatch P.mover.symm.trans h.2]
          exact P
        · exact P.keepT ho by2 _ he' he)
      n (t3 + 1) P6 hmove
    have P7 := J4 t4 ht4 le_rfl
    have hb2 : t4 + 1 ≤ b2 := in_epoch hE2 hb1 ht3 ht4 F3 F4 fun u h1 h2 => by
      rcases Nat.lt_or_ge t3 u with h3 | h3
      · rw [(J4 u h3 h2).cfg]; rfl
      · rw [(J3 u h1 h3).cfg]; rfl
    have hs4 : states (algoT T) w r (t4 + 1) =
        ⟨if p.1 = w.hole then dead f m p else cfgOf (Function.update f m p),
          Function.update (states (algoT T) w r t4).pending m none⟩ := by
      show State.step (algoT T) w r.orient (states (algoT T) w r t4) (r.ev t4) = _
      have hcfg := P7.cfg
      have hmov := P7.mover
      rw [hl4]
      generalize states (algoT T) w r t4 = s at hcfg hmov
      obtain ⟨cfg, pend⟩ := s
      change cfg = expd f m p at hcfg
      subst hcfg
      rw [step_move (s := ⟨expd f m p, pend⟩) (algoT T) w _ rfl hmov, act_contract rfl hfree hne'.symm]
    have pend4 : ∀ l d, Function.update (states (algoT T) w r t4).pending m none l = some d →
        l ≠ m ∧ Null (f l).2 d := by
      intro l d hd
      by_cases hl : l = m
      · rw [hl, Function.update_self] at hd; exact nomatch hd
      · rw [Function.update_of_ne hl] at hd
        have := P7.rest l hl d hd
        rw [exp_col l hl] at this
        exact ⟨hl, this⟩
    by_cases hh : p.1 = w.hole
    · -- the mover is destroyed
      rw [ite_eq_left hh] at hs4
      have dead_m : (dead f m p).alive m = false := by simp [dead]
      have dead_alive : ∀ l ≠ m, (dead f m p).alive l = true := by
        intro l hl; simp [dead, Function.update_of_ne hl]
      have dead_shape : ∀ l ≠ m, (dead f m p).shape l = ⟨(f l).1, none⟩ := by
        intro l hl; simp [dead, Function.update_of_ne hl]
      have dead_ne : ∀ l, (dead f m p).alive l = true → l ≠ m := by
        intro l h h'; rw [h', dead_m] at h; exact nomatch h
      have by3 : BystandT T w.area w.hole (dead f m p) m := by
        intro l hl
        refine ⟨dead_alive l hl, by rw [dead_shape l hl], by rw [dead_shape l hl]; exact (safe l).2,
          fun q => ?_⟩
        obtain ⟨k, hk⟩ := fellow l hl
        rw [decision_nullT (k := k) (fun a haa _ => hk a (dead_ne a haa))]
        exact ⟨rfl, rfl⟩
      have P8 : ∀ n, Phase (dead f m p) m (fun _ => True) (states (algoT T) w r (t4 + 1 + n)) := by
        intro n
        induction n with
        | zero =>
          rw [Nat.add_zero, hs4]
          refine ⟨rfl, trivial, fun l hl d hd => ?_⟩
          have : (dead f m p).colour l = (f l).2 := by simp [dead, Function.update_of_ne hl]
          rw [this]; exact (pend4 l d hd).2
        | succ n ihn =>
          show Phase _ _ _ (State.step (algoT T) w r.orient (states (algoT T) w r (t4 + 1 + n))
            (r.ev (t4 + 1 + n)))
          have hd : (states (algoT T) w r (t4 + 1 + n)).cfg.alive m = false := by
            rw [ihn.cfg]; exact dead_m
          by_cases h1 : r.ev (t4 + 1 + n) = .look m
          · rw [h1, step_look_idle (algoT T) w _ fun h => by rw [hd] at h; exact nomatch h.1]
            exact ihn
          · by_cases h2 : r.ev (t4 + 1 + n) = .move m
            · rw [h2, step_move_idle (algoT T) w _ (Or.inl hd)]; exact ihn
            · exact ihn.keepT ho by3 _ h1 h2
      have h0 : (states (algoT T) w r (t4 + 1)).cfg = dead f m p := (P8 0).cfg
      have ai := dead_alive i hmi.symm
      have aj := dead_alive j hmj.symm
      have si := dead_shape i hmi.symm
      have sj := dead_shape j hmj.symm
      have gi : ∀ q, GoalAt (algoT T) w (dead f m p) i ⟨q, false⟩ .proximity := by
        refine goal_metT (k := j) ai aj (by rw [sj]) (fun a ha => only a (dead_ne a ha)) ?_ ?_ ?_ ?_
        · rw [si, sj]; exact nij
        · rw [sj]; exact (safe j).1
        · rw [si, ← hh]; exact npi.symm
        · rw [si, sj, ← hh]; exact hnext.imp N1.adj N1.adj
      have gj : ∀ q, GoalAt (algoT T) w (dead f m p) j ⟨q, false⟩ .proximity := by
        refine goal_metT (k := i) aj ai (by rw [si]) (fun a ha => (only a (dead_ne a ha)).symm)
          ?_ ?_ ?_ ?_
        · rw [si, sj]; exact nij.symm
        · rw [si]; exact (safe i).1
        · rw [sj, ← hh]; exact npj.symm
        · rw [si, sj, ← hh]; exact hnext.symm.imp N1.adj N1.adj
      refine ⟨t4 + 1, ⟨⟨i, by rw [h0]; exact ai⟩, fun u hu => ?_, fun l hl => ?_⟩,
        k0 + 1 + 1, by omega, b2, hb2, hR2⟩
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hu
        rw [(P8 n).cfg, h0]
      · rw [h0] at hl ⊢
        rw [oriented (ho l)]
        rcases only l (dead_ne l hl) with h | h
        · rw [h]; exact gi _
        · rw [h]; exact gj _
    · rw [ite_eq_right hh] at hs4
      exact goOn hh hpA (t4 + 1) _ _ hR2 hb2 (by omega) (by rw [hs4]) (by rw [hs4]; exact pend4)

/-- **Reduction** (ours), for every table: a walk of at most `n` moves gives the uniform bound of `2 n`
rounds, over all admissible runs. -/
theorem uniform_of_hitsIn {w : World} (hw : w.Admitted) {n : ℕ}
    (H : HitsIn T w.area w.hole n fun i => (w.start i, 0)) :
    UniformBound .proximity (algoT T) w (2 * n) := by
  intro r hr
  obtain ⟨t, h1, k, h2, h3⟩ := solved_in hr H (fun i => ⟨hw.start_mem i, hw.start_safe i⟩) 0 0 0 .zero le_rfl
    rfl fun i d hd => by simp [states, initial] at hd
  exact ⟨t, h1, Or.inr ⟨k, by omega, h3⟩⟩

end Epochs

/-! ## Walks with a budget

The budget is an integer and counts rounds: a move costs 2. -/

section Walks

variable {T : Tree} {A : Area} {h : Node} {K : ℤ}

/-- From the three pawns, in any order, the walk enters `h` within every number `n` of moves with
`K ≤ 2 n`. -/
def WB (T : Tree) (A : Area) (h : Node) (K : ℤ) (p q r : Pawn) : Prop :=
  ∀ n : ℕ, K ≤ 2 * n → ∀ f, Real f p q r → HitsIn T A h n f

theorem WB.mono {K' : ℤ} (hK : K ≤ K') {p q r : Pawn} (hW : WB T A h K p q r) : WB T A h K' p q r :=
  fun n hn => hW n (hK.trans hn)
theorem WB.rot {p q r : Pawn} (hW : WB T A h K q r p) : WB T A h K p q r :=
  fun n hn f hf => hW n hn f hf.rot
theorem WB.swap {p q r : Pawn} (hW : WB T A h K p r q) : WB T A h K p q r :=
  fun n hn f hf => hW n hn f hf.swap

theorem WB.step (hK : 1 ≤ K) {p q r : Pawn} (hG : GoodT T (hasB A) p q r)
    (next : ∀ x ∈ resT T (hasB A) p q r, x.1 ≠ h → WB T A h (K - 2) x q r) : WB T A h K p q r := by
  rintro n hn f ⟨m, i, j, h1, h2, h3, rfl, rfl, rfl⟩
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  refine .step n f m i j h1 h2 h3 hG fun x hx hh =>
    next x hx hh n (by push_cast at hn; omega) _ ⟨m, i, j, h1, h2, h3, ?_, ?_, ?_⟩
  · exact Function.update_self ..
  · exact Function.update_of_ne h1.symm ..
  · exact Function.update_of_ne h2.symm ..

/-- **The checked walk with a budget**: the list `S` grows by one with each move. -/
theorem runF_sound {B w : Win} {o : Node} (hA : Agree B w (hasB A) o) {b N : ℕ} (hK : 2 * (N : ℤ) ≤ K)
    {E : PN → PN → PN → List PN → Bool} (hE : ∀ p q r S, E p q r S = true →
      (∀ s ∈ p :: q :: r :: S, A.Has (dec o s.x s.y) ∧ dec o s.x s.y ≠ h) → b ≤ S.length →
      S.length ≤ b + N →
      WB T A h (K - 2 * ((S.length : ℤ) - b)) (decP o p) (decP o q) (decP o r)) :
    ∀ n p q r S, runF T B w E n p q r S = true →
      (∀ s ∈ p :: q :: r :: S, A.Has (dec o s.x s.y) ∧ dec o s.x s.y ≠ h) → b ≤ S.length →
      S.length + n ≤ b + N →
      WB T A h (K - 2 * ((S.length : ℤ) - b)) (decP o p) (decP o q) (decP o r) := by
  intro n
  induction n with
  | zero => exact fun p q r S h1 h2 h3 h4 => hE p q r S h1 h2 h3 (by omega)
  | succ n ih =>
    have key : ∀ p q r S, goodF T B w p q r = true →
        ((succF T w p q r).all fun x => runF T B w E n x q r (x :: S)) = true →
        (∀ s ∈ p :: q :: r :: S, A.Has (dec o s.x s.y) ∧ dec o s.x s.y ≠ h) → b ≤ S.length →
        S.length + (n + 1) ≤ b + N →
        WB T A h (K - 2 * ((S.length : ℤ) - b)) (decP o p) (decP o q) (decP o r) := by
      intro p q r S hg hs hS hb hN
      obtain ⟨hG, hres⟩ := goodF_sound hA hg
      refine .step (by omega) hG fun x hx hh => ?_
      have hx0 := hx
      rw [hres] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have hy1 : A.Has (dec o y.x y.y) := by
        rcases (hG.2.2.2.2 _ hx0).2 with h1 | h1
        · have := (hS p (by simp)).1
          change dec o y.x y.y = dec o p.x p.y at h1
          rwa [h1]
        · exact of_decide_eq_true h1.1
      refine WB.mono ?_ (ih y q r (y :: S) (List.all_eq_true.1 hs y hy) ?_ (by simp only [List.length_cons]; omega)
        (by simp only [List.length_cons]; omega))
      · simp only [List.length_cons]; push_cast; omega
      intro s hs'
      simp only [List.mem_cons] at hs' hS
      rcases hs' with rfl | rfl | rfl | rfl | h'
      · exact ⟨hy1, hh⟩
      · exact hS _ (by simp)
      · exact hS _ (by simp)
      · exact ⟨hy1, hh⟩
      · exact hS _ (by simp [h'])
    intro p q r S hr hS hb hN
    simp only [runF, Bool.or_eq_true] at hr
    rcases hr with hr | hr
    · exact hE p q r S hr hS hb (by omega)
    · simp only [List.mem_cons] at hS
      cases h1 : goodF T B w p q r with
      | true => rw [h1] at hr; exact key p q r S h1 hr (by simpa only [List.mem_cons] using hS) hb hN
      | false =>
        rw [h1] at hr
        cases h2 : goodF T B w q r p with
        | true =>
          rw [h2] at hr
          refine (key q r p S h2 hr (fun s hs => hS s ?_) hb hN).rot
          simp only [List.mem_cons] at hs; tauto
        | false =>
          rw [h2] at hr
          simp only [Bool.cond_false, Bool.and_eq_true] at hr
          refine (key r p q S hr.1 hr.2 (fun s hs => hS s ?_) hb hN).rot.rot
          simp only [List.mem_cons] at hs; tauto

theorem hits_rho {A : Area} {h : Node} {n : ℕ} {g : Fin 3 → Pawn} (hg : HitsIn T (rotA A) (rho h) n g) :
    ∀ f : Fin 3 → Pawn, (g = fun i => rhoP (f i)) → HitsIn T A h n f := by
  induction hg with
  | step n g m i j hmi hmj hij good _ ih =>
    rintro f rfl
    refine .step n f m i j hmi hmj hij (good_rho good) fun p hp hh => ?_
    refine ih (rhoP p) (res_rho hp) (fun h' => hh (rho_inj h')) _ ?_
    funext l
    by_cases hl : l = m
    · subst hl; simp
    · simp [Function.update_of_ne hl]

theorem WB.of_rho {p q r : Pawn}
    (hW : WB T (rotA A) (rho h) K (rhoP p) (rhoP q) (rhoP r)) : WB T A h K p q r := by
  rintro n hn f ⟨m, i, j, h1, h2, h3, rfl, rfl, rfl⟩
  exact hits_rho (hW n hn (fun i => rhoP (f i)) ⟨m, i, j, h1, h2, h3, rfl, rfl, rfl⟩) f rfl

end Walks

theorem walk_iter {K : ℤ} {T : Tree} {A : Area} {h : Node} (k : ℕ) {x y z : Node} {a b c : Fin 2}
    (hW : WB T (rotA^[k] A) (rho^[k] h) K (rho^[k] x, a) (rho^[k] y, b) (rho^[k] z, c)) :
    WB T A h K (x, a) (y, b) (z, c) := by
  induction k with
  | zero => exact hW
  | succ k ih =>
    refine ih ?_
    simp only [Function.iterate_succ_apply'] at hW
    exact WB.of_rho hW

theorem step_of {K : ℤ} (hK : 1 ≤ K) {T : Tree} {B w : Win} {A : Area} {h o : Node} (hA : Agree B w (hasB A) o) {p q r t : PN}
    (hg : goodF T B w p q r = true)
    (hall : ((succF T w p q r).all fun x => eqP x.x x.y t && Nat.beq (x.c % 2) (p.c % 2)) = true)
    (next : dec o t.x t.y ≠ h → WB T A h (K - 2) (dec o t.x t.y, (decP o p).2) (decP o q) (decP o r)) :
    WB T A h K (decP o p) (decP o q) (decP o r) := by
  obtain ⟨hG, hres⟩ := goodF_sound hA hg
  refine .step hK hG fun x hx hh => ?_
  rw [hres] at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  have := List.all_eq_true.1 hall y hy
  simp only [Bool.and_eq_true, eqP_iff, Nat.beq_eq] at this
  obtain ⟨⟨e1, e2⟩, e3⟩ := this
  have e : decP o y = (dec o t.x t.y, (decP o p).2) := by
    refine Prod.ext ?_ (Fin.ext e3)
    show dec o y.x y.y = _
    rw [e1, e2]
  rw [e] at hh ⊢
  exact next hh

/-! ## The gait along a row -/

/-- The gait in phase `ph` with rear `a` and colour `m` enters `h` within the budget `K`. -/
def GB (K : ℤ) (A : Area) (h : Node) (m : Fin 2) (ph : ℕ) (a : Node) : Prop :=
  WB fullTable A h K (a, m) (tpos ph a, 1 - m) (fpos ph a, m)

theorem gait_step {K : ℤ} (hK : 1 ≤ K) {A : Area} {h : Node} (hS : Shape A) {m : Fin 2} {ph : ℕ} (hph : ph ≤ 2) {a : Node}
    (hG : OnG A ph a) (hb : A.Has (a.1 - 1, a.2)) (ht : A.Has (mpos ph a))
    (next : mpos ph a ≠ h → GB (K - 2) A h m (if ph = 2 then 0 else ph + 1) (if ph = 2 then (a.1 + 1, a.2) else a)) :
    GB K A h m ph a := by
  have hA : Agree boxG (clampW boxG A a) (hasB A) a := agree_clamp hG.1
  have hc := check_at (List.all_eq_true.1 (List.all_eq_true.1 gait_ok m.val
    (by have := m.isLt; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)) ph
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))
    (by unfold BoxOK boxG; decide) hS hG.1
  generalize clampW boxG A a = w at hA hc
  obtain ⟨g1, g2, g3⟩ := hG
  have h78 : w.has 7 8 = true := has_of hA hb (by push_cast; ring) (by push_cast; ring) (by decide)
  have h88 : w.has 8 8 = true := has_of hA g1 (by push_cast; ring) (by push_cast; ring) (by decide)
  have w1 := flip_val m
  have w2 := self_val m
  have d88 : decP a ⟨8, 8, m.val⟩ = (a, m) := decP_eq (by push_cast; ring) (by push_cast; ring) w2
  have hp : ph = 0 ∨ ph = 1 ∨ ph = 2 := by omega
  rcases hp with rfl | rfl | rfl
  · have q1 : w.has 9 9 = true := has_of hA ht (by simp [mpos]; ring) (by simp [mpos]; ring) (by decide)
    have q2 : w.has 8 9 = true := has_of hA g2 (by simp [tpos]) (by simp [tpos]; ring) (by decide)
    have q3 : w.has 9 8 = true := has_of hA g3 (by simp [fpos]; ring) (by simp [fpos]) (by decide)
    have hf : fitF w m.val 0 = true := by simp only [fitF, pawnF, movF, h78, h88, q1, q2, q3]; rfl
    rw [hf] at hc
    have hc' : stepF fullTable boxG w m.val 0 = true := by simpa using hc
    simp only [stepF, Bool.and_eq_true] at hc'
    have W := step_of hK (h := h) (t := movF (pawnF m.val 0).1 0 0) hA hc'.1 (by simpa using hc'.2) (by
      intro hne
      have e : dec a (movF (pawnF m.val 0).1 0 0).x (movF (pawnF m.val 0).1 0 0).y = mpos 0 a :=
        dec_eq (by simp [mpos, pawnF, movF]; ring) (by simp [mpos, pawnF, movF]; ring)
      have e1 : (decP a (pawnF m.val 0).1).2 = 1 - m := Fin.ext w1
      have e2 : decP a (pawnF m.val 0).2.1 = (a, m) := d88
      have e3 : decP a (pawnF m.val 0).2.2 = (fpos 1 a, m) :=
        decP_eq (by simp [fpos]; ring) (by simp [fpos]) w2
      rw [e, e1, e2, e3]
      rw [e] at hne
      exact (next hne).rot.rot.swap)
    have e1 : decP a (pawnF m.val 0).1 = (tpos 0 a, 1 - m) :=
      decP_eq (by simp [tpos]) (by simp [tpos]; ring) w1
    have e2 : decP a (pawnF m.val 0).2.1 = (a, m) := d88
    have e3 : decP a (pawnF m.val 0).2.2 = (fpos 0 a, m) :=
      decP_eq (by simp [fpos]; ring) (by simp [fpos]) w2
    rw [e1, e2, e3] at W
    exact W.rot.rot.swap
  · have q1 : w.has 10 8 = true := has_of hA ht (by simp [mpos]; ring) (by simp [mpos]) (by decide)
    have q2 : w.has 9 9 = true := has_of hA g2 (by simp [tpos]; ring) (by simp [tpos]; ring) (by decide)
    have q3 : w.has 9 8 = true := has_of hA g3 (by simp [fpos]; ring) (by simp [fpos]) (by decide)
    have hf : fitF w m.val 1 = true := by simp only [fitF, pawnF, movF, h78, h88, q1, q2, q3]; rfl
    rw [hf] at hc
    have hc' : stepF fullTable boxG w m.val 1 = true := by simpa using hc
    simp only [stepF, Bool.and_eq_true] at hc'
    have W := step_of hK (h := h) (t := movF (pawnF m.val 1).1 0 0) hA hc'.1 (by simpa using hc'.2) (by
      intro hne
      have e : dec a (movF (pawnF m.val 1).1 0 0).x (movF (pawnF m.val 1).1 0 0).y = mpos 1 a :=
        dec_eq (by simp [mpos, pawnF, movF]; ring) (by simp [mpos, pawnF, movF])
      have e1 : (decP a (pawnF m.val 1).1).2 = m := Fin.ext w2
      have e2 : decP a (pawnF m.val 1).2.1 = (a, m) := d88
      have e3 : decP a (pawnF m.val 1).2.2 = (tpos 2 a, 1 - m) :=
        decP_eq (by simp [tpos]; ring) (by simp [tpos]; ring) w1
      rw [e, e1, e2, e3]
      rw [e] at hne
      exact (next hne).rot)
    have e1 : decP a (pawnF m.val 1).1 = (fpos 1 a, m) :=
      decP_eq (by simp [fpos]; ring) (by simp [fpos]) w2
    have e2 : decP a (pawnF m.val 1).2.1 = (a, m) := d88
    have e3 : decP a (pawnF m.val 1).2.2 = (tpos 1 a, 1 - m) :=
      decP_eq (by simp [tpos]; ring) (by simp [tpos]; ring) w1
    rw [e1, e2, e3] at W
    exact W.rot.rot
  · have q1 : w.has 9 8 = true := has_of hA ht (by simp [mpos]; ring) (by simp [mpos]) (by decide)
    have q2 : w.has 9 9 = true := has_of hA g2 (by simp [tpos]; ring) (by simp [tpos]; ring) (by decide)
    have q3 : w.has 10 8 = true := has_of hA g3 (by simp [fpos]; ring) (by simp [fpos]) (by decide)
    have hf : fitF w m.val 2 = true := by simp only [fitF, pawnF, movF, h78, h88, q1, q2, q3]; rfl
    rw [hf] at hc
    have hc' : stepF fullTable boxG w m.val 2 = true := by simpa using hc
    simp only [stepF, Bool.and_eq_true] at hc'
    have e2 : decP a (pawnF m.val 2).2.1 = (tpos 2 a, 1 - m) :=
      decP_eq (by simp [tpos]; ring) (by simp [tpos]; ring) w1
    have e3 : decP a (pawnF m.val 2).2.2 = (fpos 2 a, m) :=
      decP_eq (by simp [fpos]; ring) (by simp [fpos]) w2
    have W := step_of hK (h := h) (t := movF (pawnF m.val 2).1 0 0) hA hc'.1 (by simpa using hc'.2) (by
      intro hne
      have e : dec a (movF (pawnF m.val 2).1 0 0).x (movF (pawnF m.val 2).1 0 0).y = mpos 2 a :=
        dec_eq (by simp [mpos, pawnF, movF]; ring) (by simp [mpos, pawnF, movF])
      have e1 : (decP a (pawnF m.val 2).1).2 = m := Fin.ext w2
      rw [e, e1, e2, e3]
      rw [e] at hne
      have t1 : tpos 0 (a.1 + 1, a.2) = tpos 2 a := rfl
      have t2 : fpos 0 (a.1 + 1, a.2) = fpos 2 a := Prod.ext (by simp [fpos]; ring) rfl
      have := next hne
      unfold GB at this
      simp only [↓reduceIte] at this
      rw [t1, t2] at this
      exact this)
    have e1 : decP a (pawnF m.val 2).1 = (a, m) := d88
    rw [e1, e2, e3] at W
    exact W

/-- From the end of row `j`, with colour `m`, the walk enters `h` within the budget `K`. -/
def ArrB (K : ℤ) (A : Area) (h : Node) (j : ℤ) (m : Fin 2) : Prop :=
  OffG h (arrPh A j) (rowEnd A j - 1, j) → GB K A h m (arrPh A j) (rowEnd A j - 1, j)

/-- The exact cost of a pass, two for each move, from the gait to the end of its two rows. -/
def Q (A : Area) (ph : ℕ) (a : Node) : ℤ :=
  4 * (rowEnd A a.2 - a.1) + 2 * (rowEnd A (a.2 + 1) - a.1) - 4 - 2 * ph

/-- The number of nodes of row `y` of the area (`len_card`). -/
def Len (A : Area) (y : ℤ) : ℤ := min A.x1 (A.s1 - y) - max A.x0 (A.s0 - y) + 1

/-- **One pass with its cost.** -/
theorem pass {A : Area} {h : Node} (hS : Shape A) (hh : A.Has h) {m : Fin 2} : ∀ (n ph : ℕ) (a : Node),
    Ready A ph a → OffG h ph a → (3 * (rowEnd A a.2 - a.1) - ph).toNat ≤ n → ∀ c : ℤ, 0 ≤ c →
    (Ahead h ph a ∨ ArrB c A h a.2 m) → GB (Q A ph a + c) A h m ph a := by
  intro n
  induction n with
  | zero =>
    rintro ph a ⟨hph, ⟨g1, g2, g3⟩, -⟩ - hn
    exfalso
    have hp : ph = 0 ∨ ph = 1 ∨ ph = 2 := by omega
    rcases hp with rfl | rfl | rfl <;> simp [Area.Has, fpos, rowEnd] at g1 g3 hn <;> omega
  | succ n ih =>
    rintro ph a ⟨hph, hG, hb⟩ hO hn c hc hor
    by_cases ht : A.Has (mpos ph a)
    · have hb' := hb.resolve_right (not_not.2 ht)
      have hq : 2 ≤ Q A ph a := by
        obtain ⟨g1, g2, g3⟩ := hG
        have hp : ph = 0 ∨ ph = 1 ∨ ph = 2 := by omega
        rcases hp with rfl | rfl | rfl <;>
          simp [Area.Has, tpos, fpos, mpos, Q, rowEnd] at g1 g2 g3 ht ⊢ <;> omega
      refine gait_step (by omega) hS hph hG hb' ht fun hne => ?_
      obtain ⟨g1, g2, g3⟩ := hG
      obtain ⟨o1, o2, o3⟩ := hO
      have hp : ph = 0 ∨ ph = 1 ∨ ph = 2 := by omega
      rcases hp with rfl | rfl | rfl
      · refine WB.mono ?_ (ih 1 a ⟨by omega, ⟨g1, ht, g3⟩, Or.inl hb'⟩ ⟨o1, hne, o3⟩ (by omega) c hc
          (hor.imp ?_ id))
        · simp only [Q]; push_cast; omega
        rintro (h1 | ⟨h1, h2⟩)
        · exact Or.inl h1
        · right
          simp [node_ne, mpos, tpos] at hne h2 ⊢; omega
      · refine WB.mono ?_ (ih 2 a ⟨by omega, ⟨g1, g2, ht⟩, Or.inl hb'⟩ ⟨o1, o2, hne⟩ (by omega) c hc
          (hor.imp ?_ id))
        · simp only [Q]; push_cast; omega
        rintro (⟨h1, h2⟩ | h1)
        · left
          simp [node_ne, mpos, fpos] at hne h2 ⊢; omega
        · exact Or.inr h1
      · have t2 : fpos 0 (a.1 + 1, a.2) = fpos 2 a := Prod.ext (by simp [fpos]; ring) rfl
        refine WB.mono ?_ (ih 0 (a.1 + 1, a.2) ⟨by omega, ⟨ht, g2, by rw [t2]; exact g3⟩, Or.inl ?_⟩
          ⟨hne, o2, by rw [t2]; exact o3⟩ (by simp only; push_cast at hn ⊢; omega) c hc (hor.imp ?_ id))
        · simp only [Q]; push_cast; omega
        · show A.Has (a.1 + 1 - 1, a.2)
          rw [add_sub_cancel_right]; exact g1
        · unfold Ahead
          rw [t2]; exact id
    · obtain ⟨g1, g2, g3⟩ := hG
      have hp : ph = 0 ∨ ph = 1 ∨ ph = 2 := by omega
      have key : ((a = (rowEnd A a.2 - 1, a.2) ∧ arrPh A a.2 = ph) ∧ ¬ Ahead h ph a) ∧ 0 ≤ Q A ph a := by
        rcases hp with rfl | rfl | rfl
        · simp [Area.Has, tpos, fpos, mpos] at g1 g2 g3 ht hh
          have hr : rowEnd A a.2 = a.1 + 1 := by unfold rowEnd; omega
          refine ⟨⟨⟨Prod.ext (by simp only; omega) rfl, ?_⟩, ?_⟩, ?_⟩
          · unfold arrPh; rw [hr]
            refine ite_eq_right ?_
            simp only [Area.Has]; omega
          · simp [Ahead, fpos, tpos]; constructor <;> intro <;> omega
          · simp only [Q, rowEnd]; push_cast; omega
        · simp [Area.Has, tpos, fpos, mpos] at g1 g2 g3 ht hh
          have hr : rowEnd A a.2 = a.1 + 1 := by unfold rowEnd; omega
          refine ⟨⟨⟨Prod.ext (by simp only; omega) rfl, ?_⟩, ?_⟩, ?_⟩
          · unfold arrPh; rw [hr]
            refine ite_eq_left ?_
            simp only [Area.Has]; omega
          · simp [Ahead, fpos, tpos]; constructor <;> intro <;> omega
          · simp only [Q, rowEnd]; push_cast; omega
        · exfalso
          simp [Area.Has, tpos, fpos, mpos] at g1 g2 g3 ht; omega
      obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := key
      have hW := hor.resolve_left e3
      unfold ArrB at hW
      rw [e2, ← e1] at hW
      exact WB.mono (by omega) (hW hO)

theorem gait_end {K : ℤ} {B w : Win} {A : Area} {h o : Node} (hA : Agree B w (hasB A) o) (hB : 2 ≤ B.a ∧ 2 ≤ B.c)
    {r : ℕ} (hr : r < 6) {a t f : PN} (hg : gaitF B w r a t f = true)
    (hin : A.Has (dec o a.x a.y) ∧ A.Has (dec o t.x t.y) ∧ A.Has (dec o f.x f.y))
    (cont : ∀ ph x, x = rho^[(6 - r) % 6] (dec o a.x a.y) → tpos ph x = rho^[(6 - r) % 6] (dec o t.x t.y) →
      fpos ph x = rho^[(6 - r) % 6] (dec o f.x f.y) → Ready (rotA^[(6 - r) % 6] A) ph x →
      GB K (rotA^[(6 - r) % 6] A) (rho^[(6 - r) % 6] h) (decP o a).2 ph x) :
    WB fullTable A h K (decP o a) (decP o t) (decP o f) := by
  obtain ⟨hB1, hB2⟩ := hB
  simp only [gaitF, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    Nat.beq_eq, innF_iff, eqP_iff] at hg
  obtain ⟨⟨c1, c2⟩, ⟨i1, i2, i3⟩, hcase⟩ := hg
  have cf : (decP o f).2 = (decP o a).2 := Fin.ext c1.symm
  have ct : (decP o t).2 = 1 - (decP o a).2 := by
    have : ∀ x y : Fin 2, x ≠ y → y = 1 - x := by decide
    exact this _ _ fun h' => c2 (congrArg Fin.val h')
  have box : ∀ (p : PN) (d : ℕ), (B.a + 2 ≤ p.x ∧ p.x + 2 ≤ B.b ∧ B.c + 2 ≤ p.y ∧ p.y + 2 ≤ B.d ∧
      B.e + 2 ≤ p.x + p.y ∧ p.x + p.y + 2 ≤ B.f) →
      (w.has (movF p 0 d).x (movF p 0 d).y = true ↔ A.Has (dec o (movF p 0 d).x (movF p 0 d).y)) := by
    intro p d hp
    have : B.a ≤ (movF p 0 d).x ∧ (movF p 0 d).x ≤ B.b ∧ B.c ≤ (movF p 0 d).y ∧ (movF p 0 d).y ≤ B.d ∧
        B.e ≤ (movF p 0 d).x + (movF p 0 d).y ∧ (movF p 0 d).x + (movF p 0 d).y ≤ B.f := by
      unfold movF; split <;> dsimp only <;> omega
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := this
    rw [hA _ _ b1 b2 b3 b4 b5 b6, hasB_iff]
  rw [box a _ i1, box t _ i2, box f _ i3] at hcase
  have fin : ∀ ph, tpos ph (rho^[(6 - r) % 6] (dec o a.x a.y)) = rho^[(6 - r) % 6] (dec o t.x t.y) →
      fpos ph (rho^[(6 - r) % 6] (dec o a.x a.y)) = rho^[(6 - r) % 6] (dec o f.x f.y) →
      Ready (rotA^[(6 - r) % 6] A) ph (rho^[(6 - r) % 6] (dec o a.x a.y)) →
      WB fullTable A h K (decP o a) (decP o t) (decP o f) := by
    intro ph h1 h2 h3
    have := cont ph _ rfl h1 h2 h3
    unfold GB at this
    rw [h1, h2] at this
    have := walk_iter _ this
    have e1 : decP o t = (dec o t.x t.y, 1 - (decP o a).2) := Prod.ext rfl ct
    have e2 : decP o f = (dec o f.x f.y, (decP o a).2) := Prod.ext rfl cf
    rw [e1, e2]; exact this
  obtain ⟨u0, u1, u3⟩ := iter_unit ⟨r, hr⟩
  dsimp only at u0 u1 u3
  have mv0 : ∀ p : PN, 1 ≤ p.x → 1 ≤ p.y → rho^[(6 - r) % 6] (dec o (movF p 0 r).x (movF p 0 r).y) =
      rho^[(6 - r) % 6] (dec o p.x p.y) + (1, 0) := fun p h1 h2 => by
    rw [dec_mov o p r hr h1 h2, iter_add, u0]
  have mv1 : ∀ p : PN, 1 ≤ p.x → 1 ≤ p.y →
      rho^[(6 - r) % 6] (dec o (movF p 0 ((r + 1) % 6)).x (movF p 0 ((r + 1) % 6)).y) =
      rho^[(6 - r) % 6] (dec o p.x p.y) + (0, 1) := fun p h1 h2 => by
    rw [dec_mov o p _ (Nat.mod_lt _ (by decide)) h1 h2, iter_add, u1]
  have mv3 : ∀ p : PN, 1 ≤ p.x → 1 ≤ p.y →
      rho^[(6 - r) % 6] (dec o (movF p 0 ((r + 3) % 6)).x (movF p 0 ((r + 3) % 6)).y) =
      rho^[(6 - r) % 6] (dec o p.x p.y) + (-1, 0) := fun p h1 h2 => by
    rw [dec_mov o p _ (Nat.mod_lt _ (by decide)) h1 h2, iter_add, u3]
  have pos : 1 ≤ (movF a 0 r).x ∧ 1 ≤ (movF a 0 r).y := by
    unfold movF; split <;> dsimp only <;> omega
  rw [← iter_has ((6 - r) % 6), ← iter_has (A := A) (z := dec o (movF t 0 r).x _) ((6 - r) % 6),
    ← iter_has (A := A) (z := dec o (movF f 0 r).x _) ((6 - r) % 6), mv3 a (by omega) (by omega),
    mv0 t (by omega) (by omega), mv0 f (by omega) (by omega)] at hcase
  have n1 := (iter_has ((6 - r) % 6)).2 hin.1
  have n2 := (iter_has ((6 - r) % 6)).2 hin.2.1
  have n3 := (iter_has ((6 - r) % 6)).2 hin.2.2
  have bk : ∀ x : Node, x + (-1, 0) = (x.1 - 1, x.2) := fun x =>
    Prod.ext (by simp only [Prod.fst_add]; ring) (by simp only [Prod.snd_add]; ring)
  rw [bk] at hcase
  rcases hcase with ⟨⟨f1, f2⟩, ⟨⟨t1, t2⟩, hb⟩ | ⟨⟨t1, t2⟩, hb⟩⟩ | ⟨⟨f1, f2⟩, ⟨t1, t2⟩, hb⟩
  · have ht : tpos 0 (rho^[(6 - r) % 6] (dec o a.x a.y)) = rho^[(6 - r) % 6] (dec o t.x t.y) := by
      rw [t1, t2, mv1 a (by omega) (by omega)]
      exact Prod.ext (by simp [tpos]) (by simp [tpos])
    have hf : fpos 0 (rho^[(6 - r) % 6] (dec o a.x a.y)) = rho^[(6 - r) % 6] (dec o f.x f.y) := by
      rw [f1, f2, mv0 a (by omega) (by omega)]
      exact Prod.ext (by simp [fpos]) (by simp [fpos])
    have hm : mpos 0 (rho^[(6 - r) % 6] (dec o a.x a.y)) = rho^[(6 - r) % 6] (dec o t.x t.y) + (1, 0) := by
      rw [← ht]; exact Prod.ext (by simp [tpos, mpos]) (by simp [tpos, mpos])
    exact fin 0 ht hf ⟨by omega, ⟨n1, by rw [ht]; exact n2, by rw [hf]; exact n3⟩, by rw [hm]; exact hb⟩
  · have ht : tpos 1 (rho^[(6 - r) % 6] (dec o a.x a.y)) = rho^[(6 - r) % 6] (dec o t.x t.y) := by
      rw [t1, t2, mv1 _ pos.1 pos.2, mv0 a (by omega) (by omega)]
      exact Prod.ext (by simp [tpos]) (by simp [tpos])
    have hf : fpos 1 (rho^[(6 - r) % 6] (dec o a.x a.y)) = rho^[(6 - r) % 6] (dec o f.x f.y) := by
      rw [f1, f2, mv0 a (by omega) (by omega)]
      exact Prod.ext (by simp [fpos]) (by simp [fpos])
    have hm : mpos 1 (rho^[(6 - r) % 6] (dec o a.x a.y)) = rho^[(6 - r) % 6] (dec o f.x f.y) + (1, 0) := by
      rw [← hf]; exact Prod.ext (by simp [fpos, mpos]; ring) (by simp [fpos, mpos])
    exact fin 1 ht hf ⟨by omega, ⟨n1, by rw [ht]; exact n2, by rw [hf]; exact n3⟩, by rw [hm]; exact hb⟩
  · have ht : tpos 2 (rho^[(6 - r) % 6] (dec o a.x a.y)) = rho^[(6 - r) % 6] (dec o t.x t.y) := by
      rw [t1, t2, mv1 _ pos.1 pos.2, mv0 a (by omega) (by omega)]
      exact Prod.ext (by simp [tpos]) (by simp [tpos])
    have hf : fpos 2 (rho^[(6 - r) % 6] (dec o a.x a.y)) = rho^[(6 - r) % 6] (dec o f.x f.y) := by
      rw [f1, f2, mv0 _ pos.1 pos.2, mv0 a (by omega) (by omega)]
      exact Prod.ext (by simp [fpos]; ring) (by simp [fpos])
    exact fin 2 ht hf ⟨by omega, ⟨n1, by rw [ht]; exact n2, by rw [hf]; exact n3⟩, Or.inl hb⟩

theorem any_of {K : ℤ} {F : PN → PN → PN → Bool} {p q r : PN} (h : anyF F p q r = true) {T : Tree} {A : Area}
    {g o : Node} (H : ∀ a t f, (∀ s, s = a ∨ s = t ∨ s = f → s = p ∨ s = q ∨ s = r) → F a t f = true →
      WB T A g K (decP o a) (decP o t) (decP o f)) : WB T A g K (decP o p) (decP o q) (decP o r) := by
  simp only [anyF, Bool.or_eq_true] at h
  rcases h with h | h | h | h | h | h
  · exact H p q r (fun s => by tauto) h
  · exact (H p r q (fun s => by tauto) h).swap
  · exact (H q r p (fun s => by tauto) h).rot
  · exact (H q p r (fun s => by tauto) h).rot.rot.swap
  · exact (H r p q (fun s => by tauto) h).rot.rot
  · exact (H r q p (fun s => by tauto) h).rot.swap

/-! ## The turns, with their cost -/

/-- As `turnE`, with the cost: two for each move of the turn and the cost of the next pass are at most three
times the number of nodes of the two rows of that pass (`turn_run`). -/
def turnB (B w : Win) (Y m : ℕ) (C : List ℕ) (Z : ℕ) (p q r : PN) (S : List PN) : Bool :=
  anyF (fun a t f => Nat.ble (2 * (S.length - 3) + 2 * (a.x + (t.x + f.x)))
      (7 + 3 * (min w.b (w.f - Y) + min w.b (w.f - (Y - 1)))) &&
    (Nat.beq a.y Y && (Nat.beq (a.c % 2) m && (gaitF B w 3 a t f &&
    (Nat.ble 3 f.x && (Nat.ble 3 t.x &&
    ((!(C.any (Nat.beq Y)) || [0, 1, 2, 3, 4, 5].all fun i => seenF B w S (f.x + i) Y) &&
    ((!(C.any (Nat.beq (Y - 1))) || [0, 1, 2, 3, 4, 5].all fun i => seenF B w S (t.x + i) (Y - 1)) &&
    (Nat.beq Z 0 || S.any fun s => Nat.beq s.y Z))))))))) p q r

/-- As `goF`, with the cost and at most 9 moves. -/
def goB (T : Tree) (B w : Win) (m Y m' : ℕ) (C : List ℕ) (Z : ℕ) : Bool :=
  bif w.has 8 9 then runF T B w (turnB B w Y m' C Z) 9 ⟨7, 8, m⟩ ⟨8, 9, 1 - m⟩ ⟨8, 8, m⟩
    [⟨7, 8, 0⟩, ⟨8, 9, 0⟩, ⟨8, 8, 0⟩]
  else runF T B w (turnB B w Y m' C Z) 9 ⟨7, 8, m⟩ ⟨7, 9, 1 - m⟩ ⟨8, 8, m⟩
    [⟨7, 8, 0⟩, ⟨7, 9, 0⟩, ⟨8, 8, 0⟩]

/-- As `turnF`, with the cost. -/
def turnFB (T : Tree) (B w : Win) (m : ℕ) : Bool :=
  bif Nat.beq m 0 then
    (bif Nat.beq w.d 9 then
      (bif tipF w 9 then goB T B w m 8 0 [8] 9 else goB T B w m 9 0 [8, 9] 0)
    else bif Nat.beq w.d 10 && tipF w 10 then goB T B w m 9 0 [8, 9] 10 else goB T B w m 10 1 [9] 0)
  else bif Nat.beq w.c 8 then goB T B w m 9 1 [8, 9] 0 else goB T B w m 8 0 [8] 0

theorem turnBL_ok : allW boxL (fun w => !(endF w) || turnFB fullTable boxL w 0) = true := by
  decide +kernel

theorem turnBR_ok : allW boxR (fun w => !(endF w) || turnFB fullTable boxR w 1) = true := by
  decide +kernel

theorem turnB_left (T : Tree) (B w : Win) : turnFB T B w 0 =
    bif Nat.beq w.d 9 then
      (bif tipF w 9 then goB T B w 0 8 0 [8] 9 else goB T B w 0 9 0 [8, 9] 0)
    else bif Nat.beq w.d 10 && tipF w 10 then goB T B w 0 9 0 [8, 9] 10
      else goB T B w 0 10 1 [9] 0 := by
  unfold turnFB
  exact Bool.cond_true

theorem turnB_right (T : Tree) (B w : Win) : turnFB T B w 1 =
    bif Nat.beq w.c 8 then goB T B w 1 9 1 [8, 9] 0 else goB T B w 1 8 0 [8] 0 := by
  unfold turnFB
  exact Bool.cond_false

/-- `Nxt` without the hole: where the pass after a turn can be. -/
def Geo (A : Area) (j : ℤ) (m : Fin 2) (Y : ℤ) (m' : Fin 2) : Prop :=
  (m = 0 ∧ m' = 0 ∧ A.y1 = j + 1 ∧ j ≤ Y ∧ Y ≤ j + 1) ∨
  (m = 0 ∧ m' = 0 ∧ A.y1 = j + 2 ∧ Y = j + 1) ∨
  (m = 0 ∧ m' = 1 ∧ j + 2 ≤ A.y1 ∧ Y = j + 2) ∨
  (m = 1 ∧ m' = 1 ∧ j = A.y0 ∧ Y = j + 1) ∨
  (m = 1 ∧ m' = 0 ∧ A.y0 < j ∧ Y = j)

/-- The row ends that the window shows are not to the right of the true ones. -/
theorem win_end {A : Area} {j : ℤ} {b f : ℕ} (p q : ℤ)
    (hb : b = (min (A.x1 - rowEnd A j + 8) p).toNat)
    (hf : f = (min (A.s1 - rowEnd A j - j + 16) q).toNat) :
    ∀ y ≤ 16, ((min b (f - y) : ℕ) : ℤ) ≤ rowEnd A (j + y - 8) - rowEnd A j + 8 := by
  intro y hy
  have r1 : rowEnd A j ≤ A.x1 := min_le_left _ _
  have r2 : rowEnd A j ≤ A.s1 - j := min_le_right _ _
  generalize rowEnd A j = e at *
  unfold rowEnd
  omega

/-- The arithmetic of the cost: the window gives the ends of the two rows, `ax, tx, fx` are the columns of
the gait that ends the turn. -/
theorem turn_cost {A : Area} {ph : ℕ} {x : Node} {Y o ax tx fx q1 q2 σ : ℤ} (hph : ph ≤ 2) (x2 : x.2 = -Y)
    (x0 : x.1 = -(o + ax - 8)) (xt : (tpos ph x).1 = -(o + tx - 8)) (xf : (fpos ph x).1 = -(o + fx - 8))
    (w1 : q1 ≤ rowEnd A Y - o + 8) (w2 : q2 ≤ rowEnd A (Y - 1) - o + 8)
    (hc : σ + 2 * (ax + (tx + fx)) ≤ 7 + 3 * (q1 + q2)) :
    σ + Q (neg A) ph x ≤ 3 * (Len A Y + Len A (Y - 1)) := by
  have hs : (tpos ph x).1 + (fpos ph x).1 = 2 * x.1 + 1 + ph := by
    have hp : ph = 0 ∨ ph = 1 ∨ ph = 2 := by omega
    rcases hp with rfl | rfl | rfl <;> simp [tpos, fpos] <;> ring
  have e1 : rowEnd (neg A) (-Y) = -max A.x0 (A.s0 - Y) := by simp only [rowEnd, neg_eq]; omega
  have e2 : rowEnd (neg A) (-Y + 1) = -max A.x0 (A.s0 - (Y - 1)) := by simp only [rowEnd, neg_eq]; omega
  have e3 : max A.x0 (A.s0 - (Y - 1)) ≤ max A.x0 (A.s0 - Y) + 1 := by omega
  have l1 : Len A Y = rowEnd A Y - max A.x0 (A.s0 - Y) + 1 := rfl
  have l2 : Len A (Y - 1) = rowEnd A (Y - 1) - max A.x0 (A.s0 - (Y - 1)) + 1 := rfl
  unfold Q
  rw [x2, e1, e2, l1, l2]
  omega

theorem turn_run {K : ℤ} (hK : 18 ≤ K) {B w : Win} {A : Area} {h o : Node} (hA : Agree B w (hasB A) o) (hB : 2 ≤ B.a ∧ 2 ≤ B.c)
    (hh : A.Has h) (hr : o.2 ≤ h.2 → h.1 ≤ o.1) {Y : ℕ} {m' : Fin 2} {C : List ℕ} {Z : ℕ}
    (hC : ∀ c ∈ C, 8 ≤ c) (hY1 : 1 ≤ Y ∧ Y ≤ 16)
    (hwin : ∀ y ≤ 16, ((min w.b (w.f - y) : ℕ) : ℤ) ≤ rowEnd A (o.2 + y - 8) - o.1 + 8) {p q r : PN} {S : List PN} (hl : S.length = 3)
    (hS : ∀ s ∈ p :: q :: r :: S, A.Has (dec o s.x s.y) ∧ dec o s.x s.y ≠ h)
    (run : runF fullTable B w (turnB B w Y m'.val C Z) 9 p q r S = true)
    (cont : ∀ ph x (σ : ℤ), Ready (neg A) ph x → OffG (negN h) ph x → x.2 = -(o.2 + Y - 8) →
      σ + Q (neg A) ph x ≤ 3 * (Len A (o.2 + Y - 8) + Len A (o.2 + Y - 8 - 1)) →
      (∀ y ∈ C, (y = Y ∨ y = Y - 1) → h.2 = o.2 + y - 8 → Ahead (negN h) ph x) →
      (Z ≠ 0 → ∃ s : Node, A.Has s ∧ s ≠ h ∧ s.2 = o.2 + Z - 8) → GB (K - σ) (neg A) (negN h) m' ph x) :
    WB fullTable A h K (decP o p) (decP o q) (decP o r) := by
  have e0 : K - 2 * ((S.length : ℤ) - (3 : ℕ)) = K := by rw [hl]; norm_num
  rw [← e0]
  refine runF_sound (K := K) (b := 3) (N := 9) hA hK (fun p q r S hE hS hb hN => ?_) 9 p q r S run hS
    hl.ge (by rw [hl])
  refine any_of hE fun a t f hmem hF => ?_
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hF
  obtain ⟨hcost, hY, hm, hg, x1, x2, hc1, hc2, hz⟩ := hF
  rw [Bool.or_eq_true] at hc1 hc2 hz
  have hin : ∀ s, s = a ∨ s = t ∨ s = f → A.Has (dec o s.x s.y) ∧ dec o s.x s.y ≠ h := fun s hs =>
    hS s (by rcases hmem s hs with h' | h' | h' <;> simp [h'])
  have ia := hin a (Or.inl rfl)
  have it := hin t (Or.inr (Or.inl rfl))
  have iF := hin f (Or.inr (Or.inr rfl))
  have hS' : ∀ s ∈ S, A.Has (dec o s.x s.y) ∧ dec o s.x s.y ≠ h := fun s hs =>
    hS s (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs)))
  refine gait_end hA hB (by norm_num) hg ⟨ia.1, it.1, iF.1⟩ fun ph x e1 e2 e3 hR => ?_
  have hcol : (decP o a).2 = m' := Fin.ext hm
  rw [hcol]
  change x = negN _ at e1
  change tpos ph x = negN _ at e2
  change fpos ph x = negN _ at e3
  have off : OffG (negN h) ph x :=
    ⟨by rw [e1]; exact iter_ne ia.2 3, by rw [e2]; exact iter_ne it.2 3, by rw [e3]; exact iter_ne iF.2 3⟩
  have xy : x.2 = -(o.2 + Y - 8) := by rw [e1, negN_eq, ← hY]; rfl
  have fy : (f.y : ℤ) = Y := by
    have h1 : (fpos ph x).2 = x.2 := rfl
    rw [e3, negN_eq, xy] at h1
    simp only [dec] at h1; omega
  have ty : (t.y : ℤ) + 1 = Y := by
    have h1 : (tpos ph x).2 = x.2 + 1 := rfl
    rw [e2, negN_eq, xy] at h1
    simp only [dec] at h1; omega
  refine cont ph x _ hR off xy ?_ (fun y hy hyY hhy => ?_) fun hZ => ?_
  · have w1 := hwin Y (by omega)
    have w2 := hwin (Y - 1) (by omega)
    have x0 : x.1 = -(o.1 + a.x - 8) := by rw [e1, negN_eq]; rfl
    have xt : (tpos ph x).1 = -(o.1 + t.x - 8) := by rw [e2, negN_eq]; rfl
    have xf : (fpos ph x).1 = -(o.1 + f.x - 8) := by rw [e3, negN_eq]; rfl
    have ey : (o.2 : ℤ) + ((Y - 1 : ℕ) : ℤ) - 8 = o.2 + Y - 8 - 1 := by omega
    rw [ey] at w2
    refine turn_cost hR.1 xy x0 xt xf w1 w2 ?_
    omega
  · have h8 := hC y hy
    have hx := hr (by omega)
    unfold Ahead
    rw [e3, e2, negN_eq, negN_eq, negN_eq]
    simp only [dec]
    rcases hyY with rfl | rfl
    · left
      refine ⟨by rw [xy, hhy], ?_⟩
      by_contra hcon
      refine seen_ne hA hh (fun s hs => (hS' s hs).2) x1 hhy (by omega) hx (hc1.resolve_left ?_)
      intro h'
      have : C.any (Nat.beq y) = true := List.any_eq_true.2 ⟨y, hy, by simp⟩
      rw [this] at h'; exact nomatch h'
    · right
      refine ⟨by rw [xy, hhy]; omega, ?_⟩
      by_contra hcon
      refine seen_ne hA hh (fun s hs => (hS' s hs).2) x2 hhy (by omega) hx (hc2.resolve_left ?_)
      intro h'
      have : C.any (Nat.beq (Y - 1)) = true := List.any_eq_true.2 ⟨_, hy, by simp⟩
      rw [this] at h'; exact nomatch h'
  · rcases hz with hz | hz
    · exact absurd (Nat.eq_of_beq_eq_true hz) hZ
    · obtain ⟨s, hs, hsz⟩ := List.any_eq_true.1 hz
      have hsz := Nat.eq_of_beq_eq_true hsz
      exact ⟨_, (hS' s hs).1, (hS' s hs).2, by simp only [dec]; rw [hsz]⟩

theorem turn_go {K : ℤ} (hK : 18 ≤ K) {B w : Win} {A : Area} {h : Node} {j : ℤ} {m : Fin 2} (hfit : Fit A j)
    (hoff : OffG h (arrPh A j) (rowEnd A j - 1, j)) (hA : Agree B w (hasB A) (rowEnd A j, j))
    (hB : 2 ≤ B.a ∧ 2 ≤ B.c) (hB' : 8 ≤ B.b ∧ B.a ≤ 8 ∧ B.c ≤ 9 ∧ 9 ≤ B.d ∧ B.e ≤ 17 ∧ 17 ≤ B.f)
    (hh : A.Has h) {Y : ℕ} {m' : Fin 2} {C : List ℕ} {Z : ℕ} (hC : ∀ c ∈ C, 8 ≤ c) (hY1 : 1 ≤ Y ∧ Y ≤ 16)
    (hwin : ∀ y ≤ 16, ((min w.b (w.f - y) : ℕ) : ℤ) ≤ rowEnd A (j + y - 8) - rowEnd A j + 8)
    {n n' : ℕ} (hn : m.val = n) (hn' : m'.val = n') (run : goB fullTable B w n Y n' C Z = true)
    (cont : ∀ ph x (σ : ℤ), Ready (neg A) ph x → OffG (negN h) ph x → x.2 = -(j + Y - 8) →
      σ + Q (neg A) ph x ≤ 3 * (Len A (j + Y - 8) + Len A (j + Y - 8 - 1)) →
      (∀ y ∈ C, (y = Y ∨ y = Y - 1) → h.2 = j + y - 8 → Ahead (negN h) ph x) →
      (Z ≠ 0 → ∃ s : Node, A.Has s ∧ s ≠ h ∧ s.2 = j + Z - 8) → GB (K - σ) (neg A) (negN h) m' ph x) :
    GB K A h m (arrPh A j) (rowEnd A j - 1, j) := by
  subst hn hn'
  unfold goB at run
  obtain ⟨f1, f2, f3⟩ := hfit
  have hr : ((rowEnd A j, j) : Node).2 ≤ h.2 → h.1 ≤ ((rowEnd A j, j) : Node).1 := by
    intro h'
    simp only [Area.Has, rowEnd] at hh h' ⊢; omega
  have w1 := flip_val m
  have w2 := self_val m
  have h89 : w.has 8 9 = hasB A (rowEnd A j, j + 1) := by
    rw [hA 8 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    congr 1
    exact dec_eq (by push_cast; ring) (by push_cast; ring)
  have d1 : ∀ c, dec (rowEnd A j, j) (PN.mk 7 8 c).x (PN.mk 7 8 c).y = (rowEnd A j - 1, j) := fun c =>
    dec_eq (by push_cast; ring) (by push_cast; ring)
  have d2 : ∀ c, dec (rowEnd A j, j) (PN.mk 8 8 c).x (PN.mk 8 8 c).y = (rowEnd A j, j) := fun c =>
    dec_eq (by push_cast; ring) (by push_cast; ring)
  have d3 : ∀ c, dec (rowEnd A j, j) (PN.mk 8 9 c).x (PN.mk 8 9 c).y = (rowEnd A j, j + 1) := fun c =>
    dec_eq (by push_cast; ring) (by push_cast; ring)
  have d4 : ∀ c, dec (rowEnd A j, j) (PN.mk 7 9 c).x (PN.mk 7 9 c).y = (rowEnd A j - 1, j + 1) := fun c =>
    dec_eq (by push_cast; ring) (by push_cast; ring)
  obtain ⟨o1, o2, o3⟩ := hoff
  by_cases hq : A.Has (rowEnd A j, j + 1)
  · have ha : arrPh A j = 1 := ite_eq_left hq
    rw [ha] at o2 o3 ⊢
    have t1 : tpos 1 (rowEnd A j - 1, j) = (rowEnd A j, j + 1) := Prod.ext (by simp [tpos]) rfl
    have t2 : fpos 1 (rowEnd A j - 1, j) = (rowEnd A j, j) := Prod.ext (by simp [fpos]) rfl
    rw [t1] at o2; rw [t2] at o3
    rw [h89, hasB_iff.2 hq, Bool.cond_true] at run
    have := turn_run hK hA hB hh hr hC hY1 hwin rfl (by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [d1]; exact ⟨f1, o1⟩
      · rw [d3]; exact ⟨hq, o2⟩
      · rw [d2]; exact ⟨f2, o3⟩
      · rw [d1]; exact ⟨f1, o1⟩
      · rw [d3]; exact ⟨hq, o2⟩
      · rw [d2]; exact ⟨f2, o3⟩) run cont
    unfold GB
    rw [t1, t2]
    rw [show decP (rowEnd A j, j) ⟨7, 8, m.val⟩ = ((rowEnd A j - 1, j), m) from Prod.ext (d1 _) (Fin.ext w2),
      show decP (rowEnd A j, j) ⟨8, 9, 1 - m.val⟩ = ((rowEnd A j, j + 1), 1 - m) from
        Prod.ext (d3 _) (Fin.ext w1),
      show decP (rowEnd A j, j) ⟨8, 8, m.val⟩ = ((rowEnd A j, j), m) from Prod.ext (d2 _) (Fin.ext w2)] at this
    exact this
  · have ha : arrPh A j = 0 := ite_eq_right hq
    have f3 := f3.resolve_left hq
    rw [ha] at o2 o3 ⊢
    have t1 : tpos 0 (rowEnd A j - 1, j) = (rowEnd A j - 1, j + 1) := rfl
    have t2 : fpos 0 (rowEnd A j - 1, j) = (rowEnd A j, j) := Prod.ext (by simp [fpos]) rfl
    rw [t1] at o2; rw [t2] at o3
    have hq' : hasB A (rowEnd A j, j + 1) = false := by
      rw [← Bool.not_eq_true, hasB_iff]; exact hq
    rw [h89, hq', Bool.cond_false] at run
    have := turn_run hK hA hB hh hr hC hY1 hwin rfl (by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [d1]; exact ⟨f1, o1⟩
      · rw [d4]; exact ⟨f3, o2⟩
      · rw [d2]; exact ⟨f2, o3⟩
      · rw [d1]; exact ⟨f1, o1⟩
      · rw [d4]; exact ⟨f3, o2⟩
      · rw [d2]; exact ⟨f2, o3⟩) run cont
    unfold GB
    rw [t1, t2]
    rw [show decP (rowEnd A j, j) ⟨7, 8, m.val⟩ = ((rowEnd A j - 1, j), m) from Prod.ext (d1 _) (Fin.ext w2),
      show decP (rowEnd A j, j) ⟨7, 9, 1 - m.val⟩ = ((rowEnd A j - 1, j + 1), 1 - m) from
        Prod.ext (d4 _) (Fin.ext w1),
      show decP (rowEnd A j, j) ⟨8, 8, m.val⟩ = ((rowEnd A j, j), m) from Prod.ext (d2 _) (Fin.ext w2)] at this
    exact this

/-- **One turn with its cost**: the turn and the pass after it cost at most three times the number of nodes
of the two rows of that pass. -/
theorem turn {K : ℤ} (hK : 18 ≤ K) {A : Area} {h : Node} (hS : Shape A) (hh : A.Has h) {j : ℤ} {m : Fin 2}
    (hfit : Fit A j)
    (next : ∀ Y m', Fit (neg A) (-Y) → Geo A j m Y m' → (h.2 = Y ∨ h.2 = Y - 1 ∨ Nxt A j m h.2 Y m') →
      ∃ R : ℤ, 18 ≤ R ∧ R + 3 * (Len A Y + Len A (Y - 1)) ≤ K ∧
        (Nxt A j m h.2 Y m' → ArrB R (neg A) (negN h) (-Y) m')) :
    ArrB K A h j m := by
  intro hoff
  have hS' : Shape (neg A) := iter_shape hS 3
  have hh' : (neg A).Has (negN h) := (iter_has 3).2 hh
  have h2 : (negN h).2 = -h.2 := by rw [negN_eq]
  -- the pass after the turn
  have go : ∀ (Y : ℕ) (m' : Fin 2) (ph : ℕ) (x : Node) (σ : ℤ), Ready (neg A) ph x → OffG (negN h) ph x →
      x.2 = -(j + Y - 8) →
      σ + Q (neg A) ph x ≤ 3 * (Len A (j + Y - 8) + Len A (j + Y - 8 - 1)) →
      Geo A j m (j + Y - 8) m' → (Ahead (negN h) ph x ∨ Nxt A j m h.2 (j + Y - 8) m') →
      GB (K - σ) (neg A) (negN h) m' ph x := by
    intro Y m' ph x σ hR hO hx hσ hG hor
    have hF := hR.fit
    rw [hx] at hF
    obtain ⟨R, r1, r2, r3⟩ := next _ _ hF hG (by
      rcases hor with (⟨h1, -⟩ | ⟨h1, -⟩) | h1
      · left; rw [h2, hx] at h1; omega
      · right; left; rw [h2, hx] at h1; omega
      · exact Or.inr (Or.inr h1))
    refine WB.mono (show Q (neg A) ph x + R ≤ K - σ by omega)
      (pass hS' hh' _ ph x hR hO le_rfl R (by omega) (hor.imp id fun hN => ?_))
    rw [hx]
    exact r3 hN
  have hm : m = 0 ∨ m = 1 := (by decide : ∀ m : Fin 2, m = 0 ∨ m = 1) m
  have hf2 := hfit.2.1
  have hy : A.y0 ≤ h.2 ∧ h.2 ≤ A.y1 := hh.2.1
  rcases hm with rfl | rfl
  · have hA : Agree boxL (clampW boxL A (rowEnd A j, j)) (hasB A) (rowEnd A j, j) := agree_clamp hf2
    have hc := check_at turnBL_ok (by unfold BoxOK boxL; decide) hS hf2
    have hd : (clampW boxL A (rowEnd A j, j)).d = (min (A.y1 - j + 8) 12).toNat := rfl
    have hbd : (clampW boxL A (rowEnd A j, j)).b = (min (A.x1 - rowEnd A j + 8) 12).toNat ∧
        (clampW boxL A (rowEnd A j, j)).a = (max (A.x0 - rowEnd A j + 8) 2).toNat ∧
        (clampW boxL A (rowEnd A j, j)).e = (max (A.s0 - rowEnd A j - j + 16) 12).toNat ∧
        (clampW boxL A (rowEnd A j, j)).f = (min (A.s1 - rowEnd A j - j + 16) 19).toNat := ⟨rfl, rfl, rfl, rfl⟩
    rw [endF_of hfit hA (by unfold BoxOK boxL; decide) (by unfold boxL; decide)] at hc
    generalize clampW boxL A (rowEnd A j, j) = w at hA hc hd hbd
    obtain ⟨hb, ha, he, hf⟩ := hbd
    rw [Bool.not_true, Bool.false_or, turnB_left] at hc
    have hy1 : j + 1 ≤ A.y1 := by rcases hfit.2.2 with h | h <;> exact h.2.1.2
    have fx := hfit.1
    have tl : A.x0 ≤ A.s1 - A.y1 := (le_max_left _ _).trans (hS.hy1.1.trans (min_le_right _ _))
    have tr : A.s0 - A.y1 ≤ A.x1 := (le_max_right _ _).trans (hS.hy1.1.trans (min_le_left _ _))
    cases q1 : Nat.beq w.d 9 with
    | true =>
      have q1' := Nat.eq_of_beq_eq_true q1
      have ey : A.y1 = j + 1 := by omega
      rw [q1, Bool.cond_true] at hc
      cases q2 : tipF w 9 with
      | true =>
        rw [q2, Bool.cond_true] at hc
        refine turn_go hK (m := 0) (m' := 0) (n := 0) (n' := 0) hfit hoff hA (by unfold boxL; decide) (by unfold boxL; decide) hh
          (by decide) (by decide) (win_end 12 19 hb hf) rfl rfl hc fun ph x σ hR hO hx hσ hahead htip => go 8 0 ph x σ hR hO hx hσ ?_ ?_
        · exact Or.inl ⟨rfl, rfl, ey, by push_cast; omega, by push_cast; omega⟩
        by_cases c1 : h.2 = j
        · exact Or.inl (hahead 8 (by simp) (Or.inl rfl) (by push_cast; omega))
        · right; left
          refine ⟨rfl, rfl, ey, by push_cast; omega, by push_cast; omega, c1, fun c2 => ?_⟩
          obtain ⟨s, s1, s2, s3⟩ := htip (by decide)
          simp only [tipF, Nat.ble_eq] at q2
          have sy : s.2 = j + 1 := by push_cast at s3; omega
          exact s2 (Prod.ext (tip_one (i := 1) (Or.inl rfl) fx hb ha he hf q2 s1 hh sy c2 ⟨tl, tr, ey⟩)
            (sy.trans c2.symm))
      | false =>
        rw [q2, Bool.cond_false] at hc
        refine turn_go hK (m := 0) (m' := 0) (n := 0) (n' := 0) hfit hoff hA (by unfold boxL; decide) (by unfold boxL; decide) hh
          (by decide) (by decide) (win_end 12 19 hb hf) rfl rfl hc fun ph x σ hR hO hx hσ hahead _ => go 9 0 ph x σ hR hO hx hσ ?_ ?_
        · exact Or.inl ⟨rfl, rfl, ey, by push_cast; omega, by push_cast; omega⟩
        by_cases c1 : h.2 = j
        · exact Or.inl (hahead 8 (by simp) (Or.inr rfl) (by push_cast; omega))
        · by_cases c2 : h.2 = j + 1
          · exact Or.inl (hahead 9 (by simp) (Or.inl rfl) (by push_cast; omega))
          · right; left
            exact ⟨rfl, rfl, ey, by push_cast; omega, by push_cast; omega, c1, c2⟩
    | false =>
      have q1' : w.d ≠ 9 := fun h' => by rw [h'] at q1; exact nomatch q1
      have ey : j + 2 ≤ A.y1 := by omega
      rw [q1, Bool.cond_false] at hc
      cases q2 : (Nat.beq w.d 10 && tipF w 10) with
      | true =>
        rw [q2, Bool.cond_true] at hc
        rw [Bool.and_eq_true] at q2
        obtain ⟨q2, q3⟩ := q2
        have q2' := Nat.eq_of_beq_eq_true q2
        have ey : A.y1 = j + 2 := by omega
        refine turn_go hK (m := 0) (m' := 0) (n := 0) (n' := 0) hfit hoff hA (by unfold boxL; decide) (by unfold boxL; decide) hh
          (by decide) (by decide) (win_end 12 19 hb hf) rfl rfl hc fun ph x σ hR hO hx hσ hahead htip => go 9 0 ph x σ hR hO hx hσ ?_ ?_
        · exact Or.inr (Or.inl ⟨rfl, rfl, ey, by push_cast; omega⟩)
        by_cases c1 : h.2 = j
        · exact Or.inl (hahead 8 (by simp) (Or.inr rfl) (by push_cast; omega))
        · by_cases c2 : h.2 = j + 1
          · exact Or.inl (hahead 9 (by simp) (Or.inl rfl) (by push_cast; omega))
          · right; right; left
            refine ⟨rfl, rfl, ey, by push_cast; omega, c1, c2, fun c3 => ?_⟩
            obtain ⟨s, s1, s2, s3⟩ := htip (by decide)
            simp only [tipF, Nat.ble_eq] at q3
            have sy : s.2 = j + 2 := by push_cast at s3; omega
            exact s2 (Prod.ext (tip_one (i := 2) (Or.inr rfl) fx hb ha he hf q3 s1 hh sy c3 ⟨tl, tr, ey⟩)
              (sy.trans c3.symm))
      | false =>
        rw [q2, Bool.cond_false] at hc
        refine turn_go hK (m := 0) (m' := 1) (n := 0) (n' := 1) hfit hoff hA (by unfold boxL; decide) (by unfold boxL; decide) hh
          (by decide) (by decide) (win_end 12 19 hb hf) rfl rfl hc fun ph x σ hR hO hx hσ hahead _ => go 10 1 ph x σ hR hO hx hσ ?_ ?_
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ey, by push_cast; omega⟩))
        by_cases c1 : h.2 = j + 1
        · exact Or.inl (hahead 9 (by simp) (Or.inr rfl) (by push_cast; omega))
        · right; right; right; left
          exact ⟨rfl, rfl, ey, by push_cast; omega, c1⟩
  · have hA : Agree boxR (clampW boxR A (rowEnd A j, j)) (hasB A) (rowEnd A j, j) := agree_clamp hf2
    have hc := check_at turnBR_ok (by unfold BoxOK boxR; decide) hS hf2
    have hd : (clampW boxR A (rowEnd A j, j)).c = (max (A.y0 - j + 8) 5).toNat := rfl
    have hb : (clampW boxR A (rowEnd A j, j)).b = (min (A.x1 - rowEnd A j + 8) 10).toNat := rfl
    have hf : (clampW boxR A (rowEnd A j, j)).f = (min (A.s1 - rowEnd A j - j + 16) 19).toNat := rfl
    rw [endF_of hfit hA (by unfold BoxOK boxR; decide) (by unfold boxR; decide)] at hc
    generalize clampW boxR A (rowEnd A j, j) = w at hA hc hd hb hf
    rw [Bool.not_true, Bool.false_or, turnB_right] at hc
    have hj : A.y0 ≤ j := hf2.2.1.1
    cases q1 : Nat.beq w.c 8 with
    | true =>
      have q1' := Nat.eq_of_beq_eq_true q1
      have ey : j = A.y0 := by omega
      rw [q1, Bool.cond_true] at hc
      refine turn_go hK (m := 1) (m' := 1) (n := 1) (n' := 1) hfit hoff hA (by unfold boxR; decide) (by unfold boxR; decide) hh
        (by decide) (by decide) (win_end 10 19 hb hf) rfl rfl hc fun ph x σ hR hO hx hσ hahead _ => go 9 1 ph x σ hR hO hx hσ ?_ ?_
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ey, by push_cast; omega⟩)))
      by_cases c1 : h.2 = j
      · exact Or.inl (hahead 8 (by simp) (Or.inr rfl) (by push_cast; omega))
      · by_cases c2 : h.2 = j + 1
        · exact Or.inl (hahead 9 (by simp) (Or.inl rfl) (by push_cast; omega))
        · right; right; right; right; left
          exact ⟨rfl, rfl, ey, by push_cast; omega, c1, c2⟩
    | false =>
      have q1' : w.c ≠ 8 := fun h' => by rw [h'] at q1; exact nomatch q1
      have ey : A.y0 < j := by omega
      rw [q1, Bool.cond_false] at hc
      refine turn_go hK (m := 1) (m' := 0) (n := 1) (n' := 0) hfit hoff hA (by unfold boxR; decide) (by unfold boxR; decide) hh
        (by decide) (by decide) (win_end 10 19 hb hf) rfl rfl hc fun ph x σ hR hO hx hσ hahead _ => go 8 0 ph x σ hR hO hx hσ ?_ ?_
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ey, by push_cast; omega⟩)))
      by_cases c1 : h.2 = j
      · exact Or.inl (hahead 8 (by simp) (Or.inl rfl) (by push_cast; omega))
      · right; right; right; right; right
        exact ⟨rfl, rfl, ey, by push_cast; omega, c1⟩

/-! ## The budget of the rows -/

/-- `G` adds up the costs of the passes: from `G y` to `G (y + 1)` it grows by the cost of the pass over the
rows `y` and `y + 1`. `M` is enough for one more pass at the first or the last row. -/
structure Bud (A : Area) (G : ℤ → ℤ) (M : ℤ) : Prop where
  cum : ∀ y, A.y0 ≤ y → y < A.y1 → G (y + 1) - G y = 3 * (Len A y + Len A (y + 1))
  mono : ∀ y z, y ≤ z → G y ≤ G z
  bot : 3 * (Len A A.y0 + Len A (A.y0 + 1)) ≤ M
  top : 3 * (Len A (A.y1 - 1) + Len A A.y1) ≤ M

theorem len_neg (A : Area) (y : ℤ) : Len (neg A) y = Len A (-y) := by
  simp only [Len, neg_eq]; omega

theorem Bud.neg {A : Area} {G : ℤ → ℤ} {M : ℤ} (h : Bud A G M) : Bud (neg A) (fun z => -G (-z)) M := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun y y0 y1 => ?_, fun y z hyz => neg_le_neg (h2 _ _ (neg_le_neg hyz)), ?_, ?_⟩
  · rw [neg_eq] at y0 y1
    have := h1 (-(y + 1)) (by simp only at y1; omega) (by simp only at y0; omega)
    rw [show -(y + 1) + 1 = -y by ring] at this
    rw [len_neg, len_neg]; omega
  · rw [len_neg, len_neg, neg_eq]; dsimp only
    rw [neg_neg, show -(-A.y1 + 1) = A.y1 - 1 by ring]; omega
  · rw [len_neg, len_neg, neg_eq]; dsimp only
    rw [neg_neg, show -(-A.y0 - 1) = A.y0 + 1 by ring]; omega

/-- The cost of the passes on the side of the next turn. -/
def U (A : Area) (G : ℤ → ℤ) (j : ℤ) (m : Fin 2) : ℤ := if m = 0 then G A.y1 - G (j + 1) else G j - G A.y0

theorem U_neg0 (A : Area) (G : ℤ → ℤ) (Y : ℤ) : U (neg A) (fun z => -G (-z)) (-Y) 0 = G (Y - 1) - G A.y0 := by
  simp only [U, neg_eq, ↓reduceIte, neg_neg]
  rw [show -(-Y + 1) = Y - 1 by ring]; ring

theorem U_neg1 (A : Area) (G : ℤ → ℤ) (Y : ℤ) : U (neg A) (fun z => -G (-z)) (-Y) 1 = G A.y1 - G Y := by
  simp only [U, neg_eq, neg_neg]
  rw [ite_eq_right (by decide)]; ring

theorem fit_rows {A : Area} {j : ℤ} (h : Fit A j) : A.y0 ≤ j ∧ j + 1 ≤ A.y1 := by
  obtain ⟨h1, -, h2 | h2⟩ := h <;> exact ⟨h1.2.1.1, h2.2.1.2⟩

/-- The budget over one turn: at an inner turn the next pass is paid by the side of the turn, at the first
or the last row by the whole area. -/
theorem geo_cost {A : Area} {G : ℤ → ℤ} {M : ℤ} (hB : Bud A G M) {j Y : ℤ} {m m' : Fin 2} (hj : Fit A j)
    (hF : Fit (neg A) (-Y)) (hG : Geo A j m Y m') :
    (0 ≤ U A G j m ∧ 0 ≤ U (neg A) (fun z => -G (-z)) (-Y) m') ∧
    (m ≠ m' → U (neg A) (fun z => -G (-z)) (-Y) m' + 3 * (Len A Y + Len A (Y - 1)) = U A G j m) ∧
    U (neg A) (fun z => -G (-z)) (-Y) m' + 3 * (Len A Y + Len A (Y - 1)) ≤ G A.y1 - G A.y0 := by
  obtain ⟨r1, r2⟩ := fit_rows hF
  obtain ⟨q1, q2⟩ := fit_rows hj
  rw [neg_eq] at r1 r2
  dsimp only at r1 r2
  have c := hB.cum (Y - 1) (by omega) (by omega)
  rw [sub_add_cancel] at c
  have m1 := hB.mono Y A.y1 (by omega)
  have m2 := hB.mono A.y0 (Y - 1) (by omega)
  have m3 := hB.mono (j + 1) A.y1 (by omega)
  have m4 := hB.mono A.y0 j (by omega)
  have m5 := hB.mono A.y0 Y (by omega)
  rcases hG with ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩
  · rw [U_neg0]
    exact ⟨⟨by simp only [U, ↓reduceIte]; omega, by omega⟩, fun h => absurd rfl h, by omega⟩
  · rw [U_neg0]
    exact ⟨⟨by simp only [U, ↓reduceIte]; omega, by omega⟩, fun h => absurd rfl h, by omega⟩
  · rw [U_neg1]
    have e : j + 1 = Y - 1 := by omega
    refine ⟨⟨by simp only [U, ↓reduceIte]; omega, by omega⟩, fun _ => ?_, by omega⟩
    simp only [U, ↓reduceIte, e]; omega
  · rw [U_neg1]
    have e : U A G j 1 = G j - G A.y0 := ite_eq_right (by decide)
    rw [e]
    exact ⟨⟨by omega, by omega⟩, fun h => absurd rfl h, by omega⟩
  · rw [U_neg0]
    have e : U A G j 1 = G Y - G A.y0 := by rw [h1.2]; exact ite_eq_right (by decide)
    rw [e]
    exact ⟨⟨by omega, by omega⟩, fun _ => by omega, by omega⟩

theorem len_pos {A : Area} (hS : Shape A) {y : ℤ} (h0 : A.y0 ≤ y) (h1 : y ≤ A.y1) : 1 ≤ Len A y := by
  obtain ⟨a, b, c, ⟨d1, d2⟩, ⟨e1, e2⟩, ⟨f1, f2⟩, ⟨g1, g2⟩, ⟨i1, i2⟩, ⟨j1, j2⟩⟩ := hS
  clear d1 d2 e1 e2 f2 g2 i1 i2 j1 j2
  unfold Len; omega

theorem len_step (A : Area) (y : ℤ) : Len A y ≤ Len A (y + 1) + 1 ∧ Len A (y + 1) ≤ Len A y + 1 := by
  unfold Len; omega

theorem U_nonneg {A : Area} {G : ℤ → ℤ} {M : ℤ} (hB : Bud A G M) {j : ℤ} {m : Fin 2} (hj : Fit A j) :
    0 ≤ U A G j m := by
  obtain ⟨q1, q2⟩ := fit_rows hj
  have m3 := hB.mono (j + 1) A.y1 (by omega)
  have m4 := hB.mono A.y0 j (by omega)
  unfold U; split <;> omega

theorem Bud.nonneg {A : Area} {G : ℤ → ℤ} {M : ℤ} (hB : Bud A G M) (hS : Shape A) : 0 ≤ M := by
  have := hB.bot
  have h1 := len_pos hS le_rfl (by have := hS.wy; omega)
  have h2 := len_pos hS (y := A.y0 + 1) (by omega) (by have := hS.wy; omega)
  omega

/-- **The last turn**: with the hole on the side of the turn, the next pass is paid by the side or, at the
first or the last row, by `M`. -/
theorem last_cost {A : Area} {G : ℤ → ℤ} {M : ℤ} (hS : Shape A) (hB : Bud A G M) {j Y y : ℤ} {m m' : Fin 2}
    (hy : A.y0 ≤ y ∧ y ≤ A.y1)
    (hj : Fit A j) (hF : Fit (neg A) (-Y)) (hG : Geo A j m Y m') (hs : Side j m y)
    (hor : y = Y ∨ y = Y - 1 ∨ Nxt A j m y Y m') :
    3 * (Len A Y + Len A (Y - 1)) ≤ U A G j m + M := by
  have hc := geo_cost hB hj hF hG
  have m0 := hB.nonneg hS
  by_cases hne : m ≠ m'
  · have := hc.2.1 hne
    omega
  have u0 := hc.1.1
  obtain ⟨q1, q2⟩ := fit_rows hj
  have b := hB.bot
  have t := hB.top
  rcases hG with ⟨rfl, rfl, h1, h2, h3⟩ | ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1⟩
  · have hY : Y = A.y1 := by
      simp only [Side, ↓reduceIte] at hs
      rcases hor with h | h | h
      · omega
      · omega
      · rcases h with h | h | h | h | h <;> simp at h <;> omega
    rw [hY]; omega
  · have s1 := len_step A j
    have p := len_pos hS (y := A.y1) (by omega) le_rfl
    rw [show A.y1 - 1 = j + 1 by omega] at t
    rw [h2, add_sub_cancel_right]
    have c := hB.cum (j + 1) (by omega) (by omega)
    rw [show j + 1 + 1 = A.y1 by omega] at c
    have u : U A G j 0 = G A.y1 - G (j + 1) := ite_eq_left rfl
    have p2 := len_pos hS (y := j + 1) (by omega) (by omega)
    omega
  · exact absurd (by decide) hne
  · rw [show Y - 1 = A.y0 by omega, show Y = A.y0 + 1 by omega]; omega
  · exact absurd (by decide) hne

/-- **The hole is on the side of the next turn**: the cost is that of the passes on this side and of one more
at the last row. -/
theorem sweep : ∀ (n : ℕ) {A : Area} {h : Node} {j : ℤ} {m : Fin 2} {G : ℤ → ℤ} {M : ℤ}, Shape A →
    A.Has h → Fit A j → Bud A G M → Side j m h.2 → rem A j m ≤ n → ArrB (U A G j m + M + 18) A h j m := by
  intro n
  induction n with
  | zero =>
    intro A h j m G M hS hh hfit hB hs hr
    have u0 := U_nonneg hB (m := m) hfit
    have m0 := hB.nonneg hS
    refine turn (by omega) hS hh hfit fun Y m' hF hG hor => ?_
    have hy : A.y0 ≤ h.2 ∧ h.2 ≤ A.y1 := hh.2.1
    have hN : ¬ Nxt A j m h.2 Y m' := by
      intro hN
      rcases hN with ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ <;>
        simp [Side, rem] at hs hr <;> omega
    exact ⟨18, le_rfl, by have := last_cost hS hB hy hfit hF hG hs hor; omega, fun h' => absurd h' hN⟩
  | succ n ih =>
    intro A h j m G M hS hh hfit hB hs hr
    have u0 := U_nonneg hB (m := m) hfit
    have m0 := hB.nonneg hS
    refine turn (by omega) hS hh hfit fun Y m' hF hG hor => ?_
    have hy : A.y0 ≤ h.2 ∧ h.2 ≤ A.y1 := hh.2.1
    by_cases hN : Nxt A j m h.2 Y m'
    · have h2 : (negN h).2 = -h.2 := by rw [negN_eq]
      obtain ⟨⟨-, g1⟩, g2, -⟩ := geo_cost hB hfit hF hG
      have hne : m ≠ m' := by
        rcases hN with ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ <;>
          simp [Side] at hs ⊢ <;> omega
      have g2 := g2 hne
      refine ⟨_, ?_, ?_, fun _ => ih (iter_shape hS 3) ((iter_has 3).2 hh) hF hB.neg ?_ ?_⟩
      · omega
      · omega
      · rw [h2]
        rcases hN with ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ <;>
          simp [Side, rem] at hs hr ⊢ <;> omega
      · rw [neg_eq]
        rcases hN with ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ <;>
          simp [Side, rem] at hs hr ⊢ <;> omega
    · exact ⟨18, le_rfl, by have := last_cost hS hB hy hfit hF hG hs hor; omega, fun h' => absurd h' hN⟩

/-- **The hole is on the other side**: the walk goes on to the last row and comes back. -/
theorem sweep_back : ∀ (n : ℕ) {A : Area} {h : Node} {j : ℤ} {m : Fin 2} {G : ℤ → ℤ} {M : ℤ}, Shape A →
    A.Has h → Fit A j → Bud A G M → rem A j m ≤ n →
    ArrB (U A G j m + (G A.y1 - G A.y0) + M + 18) A h j m := by
  intro n
  induction n with
  | zero =>
    intro A h j m G M hS hh hfit hB hr
    have u0 := U_nonneg hB (m := m) hfit
    have m0 := hB.nonneg hS
    have w0 := hB.mono A.y0 A.y1 (by have := hS.wy; omega)
    by_cases hs : Side j m h.2
    · exact fun hO => WB.mono (by omega) (sweep 0 hS hh hfit hB hs hr hO)
    refine turn (by omega) hS hh hfit fun Y m' hF hG hor => ?_
    obtain ⟨⟨-, g1⟩, -, g3⟩ := geo_cost hB hfit hF hG
    refine ⟨U (neg A) (fun z => -G (-z)) (-Y) m' + M + 18, by omega, by omega, fun hN => ?_⟩
    have hy : A.y0 ≤ h.2 ∧ h.2 ≤ A.y1 := hh.2.1
    have h2 : (negN h).2 = -h.2 := by rw [negN_eq]
    refine sweep (rem (neg A) (-Y) m').toNat (iter_shape hS 3) ((iter_has 3).2 hh) hF hB.neg ?_
      (Int.self_le_toNat _)
    rw [h2]
    rcases hN with ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ <;>
      simp [Side, rem] at hs hr ⊢ <;> omega
  | succ n ih =>
    intro A h j m G M hS hh hfit hB hr
    have u0 := U_nonneg hB (m := m) hfit
    have m0 := hB.nonneg hS
    have w0 := hB.mono A.y0 A.y1 (by have := hS.wy; omega)
    by_cases hs : Side j m h.2
    · exact fun hO => WB.mono (by omega) (sweep (n + 1) hS hh hfit hB hs hr hO)
    refine turn (by omega) hS hh hfit fun Y m' hF hG hor => ?_
    obtain ⟨⟨-, g1⟩, g2, g3⟩ := geo_cost hB hfit hF hG
    have hy : A.y0 ≤ h.2 ∧ h.2 ≤ A.y1 := hh.2.1
    have h2 : (negN h).2 = -h.2 := by rw [negN_eq]
    by_cases hs' : Side (-Y) m' (negN h).2
    · exact ⟨U (neg A) (fun z => -G (-z)) (-Y) m' + M + 18, by omega, by omega, fun hN =>
        sweep (rem (neg A) (-Y) m').toNat (iter_shape hS 3) ((iter_has 3).2 hh) hF hB.neg hs'
          (Int.self_le_toNat _)⟩
    · by_cases hN : Nxt A j m h.2 Y m'
      · rw [h2] at hs'
        have hne : m ≠ m' := by
          rcases hN with ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ <;>
            simp [Side] at hs hs' ⊢ <;> omega
        have g2 := g2 hne
        have e : (fun z => -G (-z)) (neg A).y1 - (fun z => -G (-z)) (neg A).y0 = G A.y1 - G A.y0 := by
          rw [neg_eq]; simp only [neg_neg]; ring
        have := ih (iter_shape hS 3) ((iter_has 3).2 hh) hF hB.neg (m := m') (by
          change rem (neg A) _ _ ≤ _
          rw [neg_eq]
          rcases hN with ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ <;>
            simp [Side, rem] at hs hs' hr ⊢ <;> omega)
        change ArrB (U (neg A) _ _ _ + ((fun z => -G (-z)) (neg A).y1 - (fun z => -G (-z)) (neg A).y0) + M + 18)
          (neg A) (negN h) (-Y) m' at this
        rw [e] at this
        exact ⟨_, by omega, by omega, fun _ => this⟩
      · exact ⟨18, le_rfl, by omega, fun h' => absurd h' hN⟩

/-! ## The number of nodes -/

theorem row_card {A : Area} (hS : Shape A) {y : ℤ} (h0 : A.y0 ≤ y) (h1 : y ≤ A.y1) :
    ((A.nodes.filter fun v => v.2 = y).card : ℤ) = Len A y := by
  have e : (A.nodes.filter fun v => v.2 = y) =
      (Finset.Icc (max A.x0 (A.s0 - y)) (min A.x1 (A.s1 - y))).image fun x : ℤ => ((x, y) : Node) := by
    ext ⟨x, z⟩
    simp only [Finset.mem_filter, Area.mem_nodes, Area.Has, Finset.mem_image, Finset.mem_Icc,
      Prod.mk.injEq]
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨x, by omega, rfl, rfl⟩
    · rintro ⟨u, h, rfl, rfl⟩; exact ⟨by omega, rfl⟩
  have hp := len_pos hS h0 h1
  rw [e, Finset.card_image_of_injective _ fun a b hab => congrArg Prod.fst hab, Int.card_Icc]
  unfold Len at hp ⊢; omega

/-- The number of nodes below row `y`. -/
def below (A : Area) (y : ℤ) : ℤ := ((A.nodes.filter fun v => v.2 < y).card : ℤ)

theorem below_step {A : Area} (hS : Shape A) {y : ℤ} (h0 : A.y0 ≤ y) (h1 : y ≤ A.y1) :
    below A (y + 1) = below A y + Len A y := by
  rw [← row_card hS h0 h1]
  unfold below
  have : (A.nodes.filter fun v => v.2 < y + 1) =
      (A.nodes.filter fun v => v.2 < y) ∪ A.nodes.filter fun v => v.2 = y := by
    ext v; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨h, h'⟩
      rcases lt_or_eq_of_le (Int.lt_add_one_iff.1 h') with h2 | h2
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr ⟨h, h2⟩
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · exact ⟨h, by omega⟩
      · exact ⟨h, by omega⟩
  rw [this, Finset.card_union_of_disjoint, Nat.cast_add]
  rw [Finset.disjoint_filter]
  intro v _ h; omega

theorem below_mono (A : Area) {y z : ℤ} (h : y ≤ z) : below A y ≤ below A z := by
  unfold below
  exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ fun v _ hv => lt_of_lt_of_le hv h)

theorem below_bot (A : Area) : below A A.y0 = 0 := by
  unfold below
  rw [Finset.filter_false_of_mem, Finset.card_empty]; · rfl
  intro v hv; have := (Area.mem_nodes.1 hv).2.1.1; omega

theorem below_top (A : Area) : below A (A.y1 + 1) = A.nodes.card := by
  unfold below
  rw [Finset.filter_true_of_mem]
  intro v hv; have := (Area.mem_nodes.1 hv).2.1.2; omega

/-- **The budget exists**, and twice the passes over the whole area with the extra pass cost at most
`12 N - 3`. -/
theorem bud_exists {A : Area} (hS : Shape A) : ∃ G M, Bud A G M ∧
    2 * (G A.y1 - G A.y0) + M ≤ 12 * A.nodes.card - 3 := by
  have hw := hS.wy
  have l0 := len_pos hS (y := A.y0) le_rfl (by omega)
  have l1 := len_pos hS (y := A.y1) (by omega) le_rfl
  have b0 := below_step hS (y := A.y0) le_rfl (by omega)
  have b1 := below_step hS (y := A.y1) (by omega) le_rfl
  rw [below_bot] at b0
  rw [below_top] at b1
  have s0 := len_step A A.y0
  have s1 := len_step A (A.y1 - 1)
  rw [sub_add_cancel] at s1
  refine ⟨fun y => 3 * (below A y + below A (y + 1)), 6 * max (Len A A.y0) (Len A A.y1) + 3,
    ⟨fun y h0 h1 => ?_, fun y z h => ?_, by omega, by omega⟩, ?_⟩
  · have a1 := below_step hS h0 h1.le
    have a2 := below_step hS (y := y + 1) (by omega) (by omega)
    omega
  · have a1 := below_mono A h
    have a2 := below_mono A (show y + 1 ≤ z + 1 by omega)
    omega
  · dsimp only
    rw [below_bot, below_top]; omega

theorem rot_card (A : Area) : (rotA A).nodes.card = A.nodes.card := by
  have e : (rotA A).nodes = A.nodes.image rho := by
    ext v
    rw [Area.mem_nodes, Finset.mem_image]
    constructor
    · intro h
      have hv : rho (v.1 + v.2, -v.1) = v := Prod.ext (by simp [rho]) (by simp [rho])
      exact ⟨_, Area.mem_nodes.2 (rotA_has.1 (by rw [hv]; exact h)), hv⟩
    · rintro ⟨u, h, rfl⟩
      exact rotA_has.2 (Area.mem_nodes.1 h)
  rw [e, Finset.card_image_of_injective _ fun a b h => rho_inj h]

theorem iter_card (A : Area) (k : ℕ) : (rotA^[k] A).nodes.card = A.nodes.card := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', rot_card, ih]

/-- **From every gait the walk enters every node within `6 N + 3` moves.** -/
theorem gait_total {A : Area} {h : Node} (hS : Shape A) (hh : A.Has h) {m : Fin 2} {ph : ℕ} {a : Node}
    (hR : Ready A ph a) (hO : OffG h ph a) : GB (12 * A.nodes.card + 6) A h m ph a := by
  obtain ⟨G, M, hB, hG⟩ := bud_exists hS
  have hF := hR.fit
  have u0 := U_nonneg hB (m := m) hF
  have m0 := hB.nonneg hS
  obtain ⟨q1, q2⟩ := fit_rows hF
  have w0 := hB.mono A.y0 A.y1 (by omega)
  refine WB.mono ?_ (pass hS hh _ ph a hR hO le_rfl _ (by omega)
    (Or.inr (sweep_back (rem A a.2 m).toNat hS hh hF hB (Int.self_le_toNat _))))
  have c := hB.cum a.2 q1 (by omega)
  have m3 := hB.mono (a.2 + 1) A.y1 (by omega)
  have m4 := hB.mono A.y0 a.2 (by omega)
  have hu : U A G a.2 m + (G (a.2 + 1) - G a.2) ≤ G A.y1 - G A.y0 := by
    unfold U; split <;> omega
  have hq : Q A ph a + 9 ≤ 3 * (Len A a.2 + Len A (a.2 + 1)) := by
    obtain ⟨hph, ⟨g1, g2, g3⟩, -⟩ := hR
    clear hu c m3 m4 w0 hG hB u0 hO
    simp only [Area.Has] at g1
    simp only [Q, Len, rowEnd]
    omega
  omega

/-! ## The starts -/

theorem start_run {B w : Win} {A : Area} {h o : Node} (hA : Agree B w (hasB A) o) (hB : 2 ≤ B.a ∧ 2 ≤ B.c)
    (hS : Shape A) (hh : A.Has h) {p q r : PN}
    (hs : ∀ s ∈ [p, q, r], A.Has (dec o s.x s.y) ∧ dec o s.x s.y ≠ h)
    (run : runF fullTable B w (startE B w) 6 p q r [] = true) :
    WB fullTable A h (12 * A.nodes.card + 18) (decP o p) (decP o q) (decP o r) := by
  have := runF_sound (K := 12 * A.nodes.card + 18) (b := 0) (N := 6) hA (by omega)
    (fun p q r S hE hS' hb hN => ?_) 6 p q r [] run hs (by simp) (by simp)
  · simpa using this
  refine any_of hE fun a t f hmem hF => ?_
  obtain ⟨d, hd, hg⟩ := List.any_eq_true.1 hF
  have hd6 : d < 6 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega
  have hin : ∀ s, s = a ∨ s = t ∨ s = f → A.Has (dec o s.x s.y) ∧ dec o s.x s.y ≠ h := fun s hs =>
    hS' s (by simp only [List.mem_cons]; have := hmem s hs; tauto)
  have ia := hin a (Or.inl rfl)
  have it := hin t (Or.inr (Or.inl rfl))
  have iF := hin f (Or.inr (Or.inr rfl))
  refine gait_end hA hB hd6 hg ⟨ia.1, it.1, iF.1⟩ fun ph x e1 e2 e3 hR => ?_
  rw [← iter_card A ((6 - d) % 6)]
  refine WB.mono ?_ (gait_total (iter_shape hS _) ((iter_has _).2 hh) hR
    ⟨by rw [e1]; exact iter_ne ia.2 _, by rw [e2]; exact iter_ne it.2 _, by rw [e3]; exact iter_ne iF.2 _⟩)
  push_cast at hN ⊢; omega

theorem start_zero {A : Area} {h v z : Node} (hS : Shape A) (hh : A.Has h)
    (hz : z = (v.1 - 1, v.2 + 1) ∨ z = (v.1 - 1, v.2)) (h1 : A.Has v ∧ v ≠ h)
    (h2 : A.Has (v.1 + 1, v.2) ∧ ((v.1 + 1, v.2) : Node) ≠ h) (h3 : A.Has z ∧ z ≠ h) :
    WB fullTable A h (12 * A.nodes.card + 18) (v, 0) ((v.1 + 1, v.2), 0) (z, 0) := by
  have d1 : dec v 8 8 = v := dec_eq (by push_cast; ring) (by push_cast; ring)
  have d2 : dec v 9 8 = (v.1 + 1, v.2) := dec_eq (by push_cast; ring) (by push_cast; ring)
  rcases hz with rfl | rfl
  · have hA : Agree boxB (clampW boxB A v) (hasB A) v := agree_clamp h1.1
    have hc := check_at startB_ok (by unfold BoxOK boxB; decide) hS h1.1
    generalize clampW boxB A v = w at hA hc
    have d3 : dec v 7 9 = (v.1 - 1, v.2 + 1) := dec_eq (by push_cast; ring) (by push_cast; ring)
    rw [has_of hA h1.1 (x := 8) (y := 8) (by push_cast; ring) (by push_cast; ring) (by decide),
      has_of hA h2.1 (x := 9) (y := 8) (by push_cast; ring) (by push_cast; ring) (by decide),
      has_of hA h3.1 (x := 7) (y := 9) (by push_cast; ring) (by push_cast; ring) (by decide)] at hc
    have hc : startF fullTable boxB w 2 = true := by simpa using hc
    have := start_run hA (by unfold boxB; decide) hS hh (p := ⟨8, 8, 0⟩) (q := ⟨9, 8, 0⟩) (r := ⟨7, 9, 0⟩) (by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · rw [d1]; exact h1
      · rw [d2]; exact h2
      · rw [d3]; exact h3) hc
    rwa [show decP v ⟨8, 8, 0⟩ = (v, 0) from Prod.ext d1 rfl,
      show decP v ⟨9, 8, 0⟩ = ((v.1 + 1, v.2), 0) from Prod.ext d2 rfl,
      show decP v ⟨7, 9, 0⟩ = ((v.1 - 1, v.2 + 1), 0) from Prod.ext d3 rfl] at this
  · have hA : Agree boxS (clampW boxS A v) (hasB A) v := agree_clamp h1.1
    have hc := check_at startS_ok (by unfold BoxOK boxS; decide) hS h1.1
    generalize clampW boxS A v = w at hA hc
    have d3 : dec v 7 8 = (v.1 - 1, v.2) := dec_eq (by push_cast; ring) (by push_cast; ring)
    rw [has_of hA h1.1 (x := 8) (y := 8) (by push_cast; ring) (by push_cast; ring) (by decide),
      has_of hA h2.1 (x := 9) (y := 8) (by push_cast; ring) (by push_cast; ring) (by decide),
      has_of hA h3.1 (x := 7) (y := 8) (by push_cast; ring) (by push_cast; ring) (by decide)] at hc
    have hc : startF fullTable boxS w 3 = true := by simpa using hc
    have := start_run hA (by unfold boxS; decide) hS hh (p := ⟨8, 8, 0⟩) (q := ⟨9, 8, 0⟩) (r := ⟨7, 8, 0⟩) (by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · rw [d1]; exact h1
      · rw [d2]; exact h2
      · rw [d3]; exact h3) hc
    rwa [show decP v ⟨8, 8, 0⟩ = (v, 0) from Prod.ext d1 rfl,
      show decP v ⟨9, 8, 0⟩ = ((v.1 + 1, v.2), 0) from Prod.ext d2 rfl,
      show decP v ⟨7, 8, 0⟩ = ((v.1 - 1, v.2), 0) from Prod.ext d3 rfl] at this

theorem start_turned {A : Area} {h v : Node} (hS : Shape A) (hh : A.Has h) {x y : Node} (k : ℕ)
    (hx : rho^[k] x = (1, 0)) (hy : rho^[k] y = (-1, 1) ∨ rho^[k] y = (-1, 0)) (h1 : A.Has v ∧ v ≠ h)
    (h2 : A.Has (v + x) ∧ v + x ≠ h) (h3 : A.Has (v + y) ∧ v + y ≠ h) :
    WB fullTable A h (12 * A.nodes.card + 18) (v, 0) (v + x, 0) (v + y, 0) := by
  rw [← iter_card A k]
  refine walk_iter k ?_
  have e1 : rho^[k] (v + x) = ((rho^[k] v).1 + 1, (rho^[k] v).2) := by
    rw [iter_add, hx]; exact Prod.ext rfl (add_zero _)
  have e2 : rho^[k] (v + y) = ((rho^[k] v).1 - 1, (rho^[k] v).2 + 1) ∨
      rho^[k] (v + y) = ((rho^[k] v).1 - 1, (rho^[k] v).2) := by
    rw [iter_add]
    rcases hy with hy | hy <;> rw [hy]
    · exact Or.inl (Prod.ext rfl rfl)
    · exact Or.inr (Prod.ext rfl (add_zero _))
  have g2 := (iter_has k).2 h2.1
  have n2 := iter_ne h2.2 k
  rw [e1] at g2 n2 ⊢
  exact start_zero (iter_shape hS k) ((iter_has k).2 hh) e2 ⟨(iter_has k).2 h1.1, iter_ne h1.2 k⟩ ⟨g2, n2⟩
    ⟨(iter_has k).2 h3.1, iter_ne h3.2 k⟩

/-! ## The bounds -/

/-- **At most `6 N + 9` moves** (ours): in every admitted world the hole-free walk of `fullTable` enters the
black hole within `6 N + 9` moves, `N` the number of nodes of the area. -/
theorem all_hits {w : World} (hw : w.Admitted) :
    HitsIn fullTable w.area w.hole (6 * w.area.nodes.card + 9) fun i => (w.start i, 0) := by
  have hS := shape_of_proper hw.proper
  obtain ⟨m, i, j, hmi, hmj, hij, a1, a2⟩ := centre hw.distinct hw.connected
  obtain ⟨d, hd⟩ := id a1
  obtain ⟨e, he⟩ := id a2
  have hde : d ≠ e := by
    intro h
    rw [h] at hd
    exact hij (hw.distinct (hd.trans he.symm))
  have s1 : w.area.Has (w.start m) ∧ w.start m ≠ w.hole := ⟨hw.start_mem m, hw.start_safe m⟩
  have s2 : w.area.Has (w.start m + dirVec d) ∧ w.start m + dirVec d ≠ w.hole := by
    rw [← hd]; exact ⟨hw.start_mem i, hw.start_safe i⟩
  have s3 : w.area.Has (w.start m + dirVec e) ∧ w.start m + dirVec e ≠ w.hole := by
    rw [← he]; exact ⟨hw.start_mem j, hw.start_safe j⟩
  have fin : WB fullTable w.area w.hole (12 * w.area.nodes.card + 18) (w.start m, 0) (w.start i, 0) (w.start j, 0) →
      HitsIn fullTable w.area w.hole (6 * w.area.nodes.card + 9) fun i => (w.start i, 0) := fun W =>
    W _ (by push_cast; omega) _ ⟨m, i, j, hmi, hmj, hij, rfl, rfl, rfl⟩
  rcases arms d e hde with h | ⟨k, hx, hy⟩ | ⟨k, hx, hy⟩
  · exfalso
    obtain ⟨g, hg⟩ := h
    have a3 : lattice.Adj (w.start i) (w.start j) := ⟨g, by rw [hd, he, hg, add_assoc]⟩
    refine hw.not_delta fun a b hab => ?_
    have cover := three m i j hmi hmj hij
    rcases cover a with ea | ea | ea <;> rcases cover b with eb | eb | eb <;> rw [ea, eb]
    · exact absurd (ea.trans eb.symm) hab
    · exact a1
    · exact a2
    · exact a1.symm
    · exact absurd (ea.trans eb.symm) hab
    · exact a3
    · exact a2.symm
    · exact a3.symm
    · exact absurd (ea.trans eb.symm) hab
  · refine fin ?_
    rw [hd, he]
    exact start_turned hS hw.hole_mem k.val hx hy s1 s2 s3
  · refine fin ?_
    rw [hd, he]
    exact (start_turned hS hw.hole_mem k.val hx hy s1 s3 s2).swap

/-- **At most `12 N + 18` rounds** (ours), in every admitted world and every admissible run. -/
theorem uniform_twelve {w : World} (hw : w.Admitted) :
    UniformBound .proximity proximityAll w (12 * w.area.nodes.card + 18) := by
  have := uniform_of_hitsIn hw (all_hits hw)
  rwa [show 2 * (6 * w.area.nodes.card + 9) = 12 * w.area.nodes.card + 18 by ring] at this

/-- The three particles start on three nodes. -/
theorem three_le {w : World} (hw : w.Admitted) : 3 ≤ w.area.nodes.card := by
  have := Finset.card_le_card (s := Finset.univ.image w.start) (t := w.area.nodes) fun v hv => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    exact Area.mem_nodes.2 (hw.start_mem i)
  rwa [Finset.card_image_of_injective _ hw.distinct, Finset.card_univ, Fintype.card_fin] at this

/-- **At most `18 N` rounds**, the bound of [DiLuna2026Proximity] (Theorem 5, p. 22), here for the rule of
`ProximityAllAreas.lean` and not for OPBHS. -/
theorem uniform_eighteen {w : World} (hw : w.Admitted) :
    UniformBound .proximity proximityAll w (18 * w.area.nodes.card) := by
  intro r hr
  obtain ⟨t, h1, h2⟩ := uniform_twelve hw r hr
  have := three_le hw
  exact ⟨t, h1, h2.imp id fun ⟨k, hk, h3⟩ => ⟨k, by omega, h3⟩⟩

theorem time_twelve {w : World} (hw : w.Admitted) :
    model_proximity.time proximityAll w ≤ 12 * model_proximity.size w + 18 := by
  classical
  have h : ∃ b, UniformBound .proximity proximityAll w b := ⟨_, uniform_twelve hw⟩
  show (if h : ∃ b, UniformBound .proximity proximityAll w b then Nat.find h else 0) ≤ _
  rw [dite_eq_left h]
  exact Nat.find_min' h (uniform_twelve hw)

theorem time_eighteen {w : World} (hw : w.Admitted) :
    model_proximity.time proximityAll w ≤ 18 * model_proximity.size w := by
  have h1 := time_twelve hw
  have h2 : 3 ≤ model_proximity.size w := three_le hw
  omega

/-! ## The row with its time bound -/

/-- **`model_proximity` with the admitted worlds only.** `Bound.holds` speaks of every world of a model,
also of worlds that no algorithm admits (areas that are not proper, starts on the black hole); there the
time of an algorithm says nothing about the problem. All measures, the goal and the time are those of
`model_proximity`. -/
noncomputable def admittedModel : Model where
  assumptions := model_proximity.assumptions
  World := {w : World // w.Admitted}
  Algo := Algo
  goal P w := model_proximity.goal P w.1
  Solves P w := model_proximity.Solves P w.1
  admits P w := model_proximity.admits P w.1
  team w := model_proximity.team w.1
  size w := model_proximity.size w.1
  edges w := model_proximity.edges w.1
  degree w := model_proximity.degree w.1
  agents P := model_proximity.agents P
  colours P := model_proximity.colours P
  bits P w := model_proximity.bits P w.1
  time P w := model_proximity.time P w.1
  timeBounded P w := model_proximity.timeBounded P w.1

/-- The row `obligation_DiLuna2026Proximity_proximity_0` in the form `Claim`, with `Bound.atMost (18 N)`. -/
def Proposed : Prop :=
  Claim admittedModel Bound.finite (Bound.atMost fun _ => 2) Bound.finite
    (Bound.atMost fun w => 18 * admittedModel.size w)

/-- The same with `O(N)`. -/
def ProposedBigO : Prop :=
  Claim admittedModel Bound.finite (Bound.atMost fun _ => 2) Bound.finite
    (Bound.bigO fun w => admittedModel.size w)

/-- The time bound of `proximityAll` in the library's form. -/
theorem timeHolds : TimeHolds admittedModel (Bound.atMost fun w => 18 * admittedModel.size w) proximityAll :=
  ⟨fun w => time_eighteen w.2, fun w _ => ⟨_, uniform_eighteen w.2⟩⟩

theorem proposed : Proposed :=
  ⟨proximityAll, trivial, fun _ => le_rfl, trivial, timeHolds, ⟨⟨near, near_admitted⟩, near_admitted⟩,
    fun w _ => proximityAll_solves w.2⟩

theorem proposedBigO : ProposedBigO :=
  ⟨proximityAll, trivial, fun _ => le_rfl, trivial,
    ⟨⟨18, fun w => (time_eighteen w.2).trans (Nat.le_add_right _ _)⟩, timeHolds.2⟩,
    ⟨⟨near, near_admitted⟩, near_admitted⟩, fun w _ => proximityAll_solves w.2⟩

/-- **The row** `obligation_DiLuna2026Proximity_proximity_0`, at the model of the variant: three particles
with two colours solve proximity black hole search in every admitted instance within `18 N` rounds. The
witness is `proximityAll`, not the algorithm OPBHS of the source. -/
theorem row_proximity_0 : Claims.black_hole_search_amoebots.obligation_DiLuna2026Proximity_proximity_0_at_model :=
  ⟨18, proximityAll, le_rfl, le_rfl, ⟨near, near_admitted⟩, fun w hw =>
    ⟨proximityAll_solves hw, ⟨_, uniform_eighteen hw⟩, time_eighteen hw⟩⟩

end ProximityLinear

end MobilityMatters.Survey.BlackHoleSearchAmoebots
