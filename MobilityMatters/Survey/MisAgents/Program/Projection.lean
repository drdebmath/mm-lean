module

public import MobilityMatters.Survey.MisAgents.Program.Defs
public import MobilityMatters.Techniques.GraphDFS.IDDFSInv

@[expose] public section

/-!
# The program `disperseMIS`: the dispersion layer (hub task 2007, piece P4)

The rounds of slot 0 of a run `DRun` simulate a run of the ID-DFS walker `MobilityMatters.Survey.Dispersion.IDDFS.IRun`.  The
labels of a `DRun` lie below `k + k²`, while `IRun` asks for labels below `k`; the walker only
compares labels and stores them as bits of `vis`, so we relabel by rank (`rk`, an
order-preserving injection into `[0, k)`) and relate the records through `Rel` (equal fields,
`vis` bits remapped).  The relabelled walker run `toIRun` is defined by iterating the rule; by
induction (`sim`) its round `t` is the round `3 t` of the `DRun`:

* the slot of every agent in round `t` is `t % 3` (`slot_eq`);
* in slot 0 an agent applies `MobilityMatters.Survey.Dispersion.IDDFS.rule` to the walker parts (`rule_zero`); in slot 1 it stays,
  or (settled and undecided) leaves by a port `p < deg` with `back = rv G v p` (`rule_one`); in
  slot 2 it stays, or returns by `back` (`rule_two`, `MobilityMatters.Survey.Dispersion.IDDFS.nb_back`); the walker record changes
  only in slot 0 (`rule_dd`).

Then `IRun.settled_by` and `IRun.uniq` with `B = ∑ deg + k` (`IRun.sum_bound_deg`) give the
round `3 (3 + 4 (B + 1)) ≤ 12 (∑ deg + k) + 30`.
-/

namespace MobilityMatters.Survey.MisAgents.Program

open MobilityMatters.Survey.Dispersion.IDDFS (St nb rv mv)
open MobilityMatters.Survey.Dispersion.UniformRotor (PAdj)

variable {n D k : ℕ}

/-! ## The parts of the rule -/

/-- `tick` leaves the `slot` field of the record unchanged. -/
theorem P4.tick_slot (s : MSt) : (tick s).slot = s.slot := by unfold tick; split_ifs <;> rfl
/-- `tick` leaves the walker part `dd` of the record `s` unchanged; only the schedule fields (`ph`, `rb`, `rj`) may move. -/
theorem P4.tick_dd (s : MSt) : (tick s).dd = s.dd := by unfold tick; split_ifs <;> rfl
/-- `tick` leaves the `away` flag of the record `s` unchanged; only the schedule fields (`ph`, `rb`, `rj`) may move. -/
theorem P4.tick_away (s : MSt) : (tick s).away = s.away := by unfold tick; split_ifs <;> rfl

/-- `seeOwner` leaves the `slot` and the walker part `dd` of the record unchanged, whatever owner observation `o` it is given. -/
theorem P4.seeOwner_slot (x : ℕ) (s : MSt) (o : Option (ℕ × MSt)) :
    (seeOwner x s o).slot = s.slot ∧ (seeOwner x s o).dd = s.dd := by
  rcases o with _ | ⟨y, o⟩
  · exact ⟨rfl, rfl⟩
  · simp only [seeOwner]; split_ifs <;> exact ⟨rfl, rfl⟩

/-- The record returned by `goOut` keeps the `slot` and the walker part `dd` of its input. -/
theorem P4.goOut_slot (deg : ℕ) (arr : ℕ → ℕ) (x : ℕ) (s : MSt) :
    (goOut deg arr x s).1.slot = s.slot ∧ (goOut deg arr x s).1.dd = s.dd := by
  unfold goOut
  split_ifs
  · exact ⟨rfl, rfl⟩
  · rcases target deg s with _ | p <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- If the head of the filtered list `(List.range deg).filter f` is `some p`, then `p < deg`. -/
theorem P4.head_filter_lt {deg p : ℕ} {f : ℕ → Bool}
    (h : ((List.range deg).filter f).head? = some p) : p < deg :=
  List.mem_range.1 (List.mem_of_mem_filter (List.mem_of_mem_head? h))

/-- A port `p` chosen by `target deg s` is a valid port: `p < deg`. -/
theorem P4.target_lt {deg p : ℕ} {s : MSt} (h : target deg s = some p) : p < deg := by
  unfold target at h
  rcases hf : firstClear deg s.known with _ | q
  · rw [hf] at h
    unfold nextPending at h
    rcases hq : ((List.range deg).filter
        (fun p => decide (s.ptr < p) && pending s p)).head? with _ | q
    · simp only [hq] at h; exact head_filter_lt h
    · simp only [hq, Option.some.injEq] at h; subst h; exact head_filter_lt hq
  · rw [hf] at h; cases h; exact head_filter_lt hf

/-- For a record `s` that is not away, `goOut` either stays (and the record is still not away), or leaves by a port `p < deg`, marking the record away with `back = arr p` and the colour `col` unchanged. -/
theorem P4.goOut_cases (deg : ℕ) (arr : ℕ → ℕ) (x : ℕ) (s : MSt) (ha : s.away = false) :
    ((goOut deg arr x s).2 = .stay ∧ (goOut deg arr x s).1.away = false) ∨
    (∃ p, p < deg ∧ (goOut deg arr x s).2 = .leave p ∧ (goOut deg arr x s).1.away = true ∧
      (goOut deg arr x s).1.back = arr p ∧ (goOut deg arr x s).1.col = s.col) := by
  unfold goOut
  split_ifs
  · exact Or.inl ⟨rfl, ha⟩
  · rcases ht : target deg s with _ | p
    · exact Or.inl ⟨rfl, ha⟩
    · exact Or.inr ⟨p, target_lt ht, rfl, rfl, rfl, rfl⟩
  · exact Or.inl ⟨rfl, ha⟩

/-! ## The rule, slot by slot -/

theorem P4.rule_slot {deg : ℕ} {arr : ℕ → ℕ} {me : ℕ × MSt} {O : Multiset (ℕ × MSt)}
    : (rule deg arr me O).1.slot = nextSlot me.2.slot := by
  unfold rule
  dsimp only
  split_ifs
  · rfl
  · rw [tick_slot]
  · rfl
  · rfl
  · rw [(goOut_slot _ _ _ _).1]
  · rw [tick_slot]; exact (seeOwner_slot _ _ _).1
  · rw [tick_slot]; rfl

/-- When the agent's slot `me.2.slot` is not `0`, one step of `rule deg arr me O` leaves the walker part `dd` of `me.2` unchanged: slots `1` and `2` (and the unsettled, decided and probing cases they cover) do not run the walker's rule. -/
theorem P4.rule_dd {deg : ℕ} {arr : ℕ → ℕ} {me : ℕ × MSt} {O : Multiset (ℕ × MSt)}
    (h : me.2.slot ≠ 0) : (rule deg arr me O).1.dd = me.2.dd := by
  unfold rule
  dsimp only
  split_ifs
  · exact absurd ‹_› h
  · rw [tick_dd]
  · rfl
  · rfl
  · rw [(goOut_slot _ _ _ _).2]
  · rw [tick_dd]; exact (seeOwner_slot _ _ _).2
  · rw [tick_dd]; rfl

/-- When `me.2.slot = 0`, one step of `rule deg arr me O` applies the ID-DFS walker's rule to the walker parts: the action and the new `dd` are exactly those of `MobilityMatters.Survey.Dispersion.IDDFS.rule deg arr (me.1, me.2.dd) (O.map fun a => (a.1, a.2.dd))`, and the `away` flag of `me.2` is unchanged. -/
theorem P4.rule_zero {deg : ℕ} {arr : ℕ → ℕ} {me : ℕ × MSt} {O : Multiset (ℕ × MSt)}
    (h : me.2.slot = 0) :
    (rule deg arr me O).2 = (MobilityMatters.Survey.Dispersion.IDDFS.rule deg arr (me.1, me.2.dd) (O.map fun a => (a.1, a.2.dd))).2 ∧
    (rule deg arr me O).1.dd = (MobilityMatters.Survey.Dispersion.IDDFS.rule deg arr (me.1, me.2.dd) (O.map fun a => (a.1, a.2.dd))).1 ∧
    (rule deg arr me O).1.away = me.2.away := by
  unfold rule
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact ⟨rfl, rfl, rfl⟩

/-- When `me.2.slot = 1` and `me.2.away = false`, one step of `rule deg arr me O` either stays and leaves `away` false, or leaves by a port `p < deg`, sets `away` to true with `back = arr p`, keeps the colour `.undec`, and comes from a walker part with `me.2.dd.set = true`. -/
theorem P4.rule_one {deg : ℕ} {arr : ℕ → ℕ} {me : ℕ × MSt} {O : Multiset (ℕ × MSt)}
    (h : me.2.slot = 1) (ha : me.2.away = false) :
    ((rule deg arr me O).2 = .stay ∧ (rule deg arr me O).1.away = false) ∨
    (∃ p, p < deg ∧ (rule deg arr me O).2 = .leave p ∧ (rule deg arr me O).1.away = true ∧
      (rule deg arr me O).1.back = arr p ∧ (rule deg arr me O).1.col = .undec ∧
      me.2.dd.set = true) := by
  have h0 : ¬ me.2.slot = 0 := by omega
  have h2 : ¬ me.2.slot = 2 := by omega
  unfold rule
  dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
  by_cases hs : me.2.dd.set = false
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs), ite_eq_right_of_eq_false _ _ (eq_false h2)]
    exact Or.inl ⟨rfl, ha⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
  by_cases hc : me.2.col ≠ .undec
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    exact Or.inl ⟨rfl, ha⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_left_of_eq_true _ _ (eq_true h)]
  rcases goOut_cases deg arr me.1 { me.2 with slot := nextSlot me.2.slot } ha with h4 | h4
  · exact Or.inl h4
  · obtain ⟨p, hp, h5, h6, h7, h8⟩ := h4
    refine Or.inr ⟨p, hp, h5, h6, h7, ?_, ?_⟩
    · rw [h8]; simpa using hc
    · simpa using hs

/-- When `me.2.slot = 2`, one step of `rule deg arr me O` behaves in two cases. If `me.2.away = false` it stays and leaves `away` false. If `me.2.away = true`, `me.2.dd.set = true` and `me.2.col = .undec`, it leaves by `me.2.back` and sets `away` to false. -/
theorem P4.rule_two {deg : ℕ} {arr : ℕ → ℕ} {me : ℕ × MSt} {O : Multiset (ℕ × MSt)}
    (h : me.2.slot = 2) :
    (me.2.away = false → (rule deg arr me O).2 = .stay ∧ (rule deg arr me O).1.away = false) ∧
    (me.2.away = true → me.2.dd.set = true → me.2.col = .undec →
      (rule deg arr me O).2 = .leave me.2.back ∧ (rule deg arr me O).1.away = false) := by
  have h0 : ¬ me.2.slot = 0 := by omega
  have h1 : ¬ me.2.slot = 1 := by omega
  unfold rule
  dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
  constructor
  · intro ha
    by_cases hs : me.2.dd.set = false
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hs), ite_eq_left_of_eq_true _ _ (eq_true h)]
      exact ⟨rfl, by rw [tick_away]; exact ha⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
    by_cases hc : me.2.col ≠ .undec
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
      exact ⟨rfl, ha⟩
    have ha' : ¬ me.2.away = true := by simp [ha]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false h1),
      ite_eq_right_of_eq_false _ _ (eq_false ha')]
    exact ⟨rfl, by rw [tick_away]; exact ha⟩
  · intro ha hs hc
    have hs' : ¬ me.2.dd.set = false := by simp [hs]
    have hc' : ¬ me.2.col ≠ .undec := by simp [hc]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hs'), ite_eq_right_of_eq_false _ _ (eq_false hc'),
      ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true ha)]
    exact ⟨rfl, by rw [tick_away]⟩

/-! ## Relabelling by rank -/

/-- The rank of the label of `a` among the labels. -/
noncomputable def P4.rk (lab : Fin k → ℕ) (a : Fin k) : ℕ :=
  (Finset.univ.filter (fun b => lab b < lab a)).card

/-- The rank `rk lab` is strictly monotone in the label: if `lab a < lab b`, then `rk lab a < rk lab b`. No injectivity hypothesis is needed. -/
theorem P4.rk_lt_rk {lab : Fin k → ℕ} {a b : Fin k} (h : lab a < lab b) : rk lab a < rk lab b := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (fun c hc => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; omega)]
  exact ⟨a, by simp [h], by simp⟩

/-- If `lab` is injective, the rank order is exactly the label order: `rk lab a < rk lab b` if and only if `lab a < lab b`. -/
theorem P4.rk_lt_iff {lab : Fin k → ℕ} (hl : Function.Injective lab) {a b : Fin k} :
    rk lab a < rk lab b ↔ lab a < lab b := by
  refine ⟨fun h => ?_, rk_lt_rk⟩
  by_contra hn
  rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hn) with h2 | h2
  · exact absurd (rk_lt_rk h2) (by omega)
  · rw [hl h2] at h; exact lt_irrefl _ h

/-- If `lab` is injective and `rk lab a = rk lab b`, then `a = b`; in particular, equal ranks force equal labels and then equal agents. -/
theorem P4.rk_inj {lab : Fin k → ℕ} (hl : Function.Injective lab) {a b : Fin k}
    (h : rk lab a = rk lab b) : a = b := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (fun e => hne (hl e)) with h2 | h2
  · exact absurd (rk_lt_rk h2) (by omega)
  · exact absurd (rk_lt_rk h2) (by omega)

/-- The rank of every agent is below the number of agents: `rk lab a < k` for every `lab : Fin k → ℕ` and `a : Fin k`. -/
theorem P4.rk_lt_k (lab : Fin k → ℕ) (a : Fin k) : rk lab a < k := by
  have : rk lab a < (Finset.univ : Finset (Fin k)).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
    exact ⟨a, Finset.mem_univ _, by simp⟩
  simpa using this

/-- Two walker records that agree up to the relabelling of the `vis` bits. -/
structure P4.Rel (lab : Fin k → ℕ) (s s' : St) : Prop where
  set : s'.set = s.set
  par : s'.par = s.par
  md : s'.md = s.md
  rp : s'.rp = s.rp
  nx : s'.nx = s.nx
  stk : s'.stk = s.stk
  vis : ∀ a, s'.vis.testBit (rk lab a) = s.vis.testBit (lab a)

/-- `Rel lab` is preserved by flipping the parity of both walker records: if `Rel lab s s'` holds, then `Rel lab (MobilityMatters.Survey.Dispersion.IDDFS.flip s) (MobilityMatters.Survey.Dispersion.IDDFS.flip s')` holds, since `flip` toggles only `par` and leaves `set`, `md`, `rp`, `nx`, `stk` and `vis` unchanged. -/
theorem P4.rel_flip {lab : Fin k → ℕ} {s s' : St} (hr : Rel lab s s') :
    Rel lab (MobilityMatters.Survey.Dispersion.IDDFS.flip s) (MobilityMatters.Survey.Dispersion.IDDFS.flip s') :=
  ⟨hr.set, by simp [MobilityMatters.Survey.Dispersion.IDDFS.flip, hr.par], hr.md, hr.rp, hr.nx, hr.stk, hr.vis⟩

/-- **The walker's rule commutes with the relabelling**, when at most one co-located agent is
settled. -/
theorem P4.rule_rel {deg : ℕ} {arr : ℕ → ℕ} {lab : Fin k → ℕ} (hl : Function.Injective lab) {i : Fin k} {s s' : St}
    (hr : Rel lab s s') (A : Finset (Fin k)) (st st' : Fin k → St)
    (hA : ∀ a ∈ A, Rel lab (st a) (st' a))
    (hu : ∀ a ∈ A, ∀ b ∈ A, (st a).set = true → (st b).set = true → a = b) :
    Rel lab (MobilityMatters.Survey.Dispersion.IDDFS.rule deg arr (lab i, s) (A.val.map fun a => (lab a, st a))).1
      (MobilityMatters.Survey.Dispersion.IDDFS.rule deg arr (rk lab i, s') (A.val.map fun a => (rk lab a, st' a))).1 ∧
    (MobilityMatters.Survey.Dispersion.IDDFS.rule deg arr (rk lab i, s') (A.val.map fun a => (rk lab a, st' a))).2 =
      (MobilityMatters.Survey.Dispersion.IDDFS.rule deg arr (lab i, s) (A.val.map fun a => (lab a, st a))).2 := by
  by_cases hset : s.set = true
  · rw [MobilityMatters.Survey.Dispersion.IDDFS.rule_settled (me := (lab i, s)) hset,
      MobilityMatters.Survey.Dispersion.IDDFS.rule_settled (me := (rk lab i, s')) (hr.set.trans hset)]
    exact ⟨rel_flip hr, rfl⟩
  have hs : s.set = false := by simpa using hset
  have hs' : s'.set = false := hr.set.trans hs
  by_cases hex : ∃ c ∈ A, (st c).set = true
  · obtain ⟨c, hc, hcs⟩ := hex
    have h1 : MobilityMatters.Survey.Dispersion.IDDFS.sLab (A.val.map fun a => (lab a, st a)) = some (lab c) := by
      refine MobilityMatters.Survey.Dispersion.IDDFS.sLab_some ⟨(lab c, st c), Multiset.mem_map.2 ⟨c, hc, rfl⟩, hcs⟩ ?_
      intro m hm hms
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hm
      rw [hu b hb c hc hms hcs]
    have h2 : MobilityMatters.Survey.Dispersion.IDDFS.sLab (A.val.map fun a => (rk lab a, st' a)) = some (rk lab c) := by
      refine MobilityMatters.Survey.Dispersion.IDDFS.sLab_some ⟨(rk lab c, st' c), Multiset.mem_map.2 ⟨c, hc, rfl⟩,
        (hA c hc).set.trans hcs⟩ ?_
      intro m hm hms
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hm
      rw [hu b hb c hc ((hA b hb).set.symm.trans hms) hcs]
    by_cases hm : s.md = true
    · have hm' : s'.md = true := hr.md.trans hm
      by_cases hn : s.nx < deg
      · have hn' : s'.nx < deg := by rw [hr.nx]; exact hn
        rw [MobilityMatters.Survey.Dispersion.IDDFS.rule_probe (me := (lab i, s)) hs h1 hm hn,
          MobilityMatters.Survey.Dispersion.IDDFS.rule_probe (me := (rk lab i, s')) hs' h2 hm' hn']
        refine ⟨⟨hr.set, by simp [MobilityMatters.Survey.Dispersion.IDDFS.flip, hr.par], rfl, by simp [hr.nx], by simp [hr.nx],
          hr.stk, hr.vis⟩, by simp [hr.nx]⟩
      · have hn' : ¬ s'.nx < deg := by rw [hr.nx]; exact hn
        rcases hst : s.stk with _ | ⟨p, rest⟩
        · rw [MobilityMatters.Survey.Dispersion.IDDFS.rule_root (me := (lab i, s)) hs h1 hm hn hst,
            MobilityMatters.Survey.Dispersion.IDDFS.rule_root (me := (rk lab i, s')) hs' h2 hm' hn' (hr.stk.trans hst)]
          exact ⟨rel_flip hr, rfl⟩
        · rw [MobilityMatters.Survey.Dispersion.IDDFS.rule_pop (me := (lab i, s)) hs h1 hm hn hst,
            MobilityMatters.Survey.Dispersion.IDDFS.rule_pop (me := (rk lab i, s')) hs' h2 hm' hn' (hr.stk.trans hst)]
          exact ⟨⟨hr.set, by simp [MobilityMatters.Survey.Dispersion.IDDFS.flip, hr.par], hr.md, hr.rp, rfl, rfl, hr.vis⟩, rfl⟩
    · have hmf : s.md = false := by simpa using hm
      have hm' : s'.md = false := hr.md.trans hmf
      by_cases hv : s.vis.testBit (lab c) = true
      · have hv' : s'.vis.testBit (rk lab c) = true := (hr.vis c).trans hv
        rcases hrp : s.rp with _ | p
        · rw [MobilityMatters.Survey.Dispersion.IDDFS.rule_back_none (me := (lab i, s)) hs h1 hmf hv hrp,
            MobilityMatters.Survey.Dispersion.IDDFS.rule_back_none (me := (rk lab i, s')) hs' h2 hm' hv' (hr.rp.trans hrp)]
          exact ⟨rel_flip hr, rfl⟩
        · rw [MobilityMatters.Survey.Dispersion.IDDFS.rule_back (me := (lab i, s)) hs h1 hmf hv hrp,
            MobilityMatters.Survey.Dispersion.IDDFS.rule_back (me := (rk lab i, s')) hs' h2 hm' hv' (hr.rp.trans hrp)]
          exact ⟨⟨hr.set, by simp [MobilityMatters.Survey.Dispersion.IDDFS.flip, hr.par], rfl, hr.rp, hr.nx, hr.stk, hr.vis⟩, rfl⟩
      · have hvf : s.vis.testBit (lab c) = false := by simpa using hv
        have hv' : s'.vis.testBit (rk lab c) = false := (hr.vis c).trans hvf
        rw [MobilityMatters.Survey.Dispersion.IDDFS.rule_new (me := (lab i, s)) hs h1 hmf hvf,
          MobilityMatters.Survey.Dispersion.IDDFS.rule_new (me := (rk lab i, s')) hs' h2 hm' hv']
        refine ⟨⟨hr.set, by simp [MobilityMatters.Survey.Dispersion.IDDFS.newRec, MobilityMatters.Survey.Dispersion.IDDFS.flip, hr.par], rfl, hr.rp, rfl,
          by simp [MobilityMatters.Survey.Dispersion.IDDFS.newRec, hr.rp, hr.stk], fun a => ?_⟩, rfl⟩
        simp only [MobilityMatters.Survey.Dispersion.IDDFS.newRec, MobilityMatters.Survey.Dispersion.IDDFS.flip, MobilityMatters.Survey.Dispersion.IDDFS.testBit_or_pow, hr.vis a]
        congr 1
        exact decide_eq_decide.2 ⟨fun e => by rw [rk_inj hl e], fun e => by rw [hl e]⟩
  · have hex' : ¬ ∃ m ∈ A.val.map (fun a => (lab a, st a)), m.2.set = true := by
      rintro ⟨m, hm, hms⟩
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hm
      exact hex ⟨b, hb, hms⟩
    have hex2 : ¬ ∃ m ∈ A.val.map (fun a => (rk lab a, st' a)), m.2.set = true := by
      rintro ⟨m, hm, hms⟩
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hm
      exact hex ⟨b, hb, (hA b hb).set.symm.trans hms⟩
    have h1 := MobilityMatters.Survey.Dispersion.IDDFS.sLab_none hex'
    have h2 := MobilityMatters.Survey.Dispersion.IDDFS.sLab_none hex2
    have hiff : (∀ m ∈ A.val.map (fun a => (lab a, st a)), m.2.par = s.par → lab i < m.1) ↔
        (∀ m ∈ A.val.map (fun a => (rk lab a, st' a)), m.2.par = s'.par → rk lab i < m.1) := by
      simp only [Multiset.mem_map, Finset.mem_val, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂, rk_lt_iff hl]
      constructor
      · intro H a ha hp; exact H a ha (by rw [← (hA a ha).par, hp, hr.par])
      · intro H a ha hp; exact H a ha (by rw [(hA a ha).par, hp, ← hr.par])
    by_cases hc : ∀ m ∈ A.val.map (fun a => (lab a, st a)), m.2.par = s.par → lab i < m.1
    · rw [MobilityMatters.Survey.Dispersion.IDDFS.rule_settle (me := (lab i, s)) hs h1 hc,
        MobilityMatters.Survey.Dispersion.IDDFS.rule_settle (me := (rk lab i, s')) hs' h2 (hiff.1 hc)]
      exact ⟨⟨rfl, by simp [MobilityMatters.Survey.Dispersion.IDDFS.flip, hr.par], hr.md, hr.rp, hr.nx, hr.stk, hr.vis⟩, rfl⟩
    · rw [MobilityMatters.Survey.Dispersion.IDDFS.rule_wait (me := (lab i, s)) hs h1 hc,
        MobilityMatters.Survey.Dispersion.IDDFS.rule_wait (me := (rk lab i, s')) hs' h2 (fun h => hc (hiff.2 h))]
      exact ⟨rel_flip hr, rfl⟩

/-! ## The relabelled walker run -/

/-- The walker run with rank labels, from the start of the `DRun`. -/
noncomputable def P4.xs (R : DRun n D k) : ℕ → (Fin k → Fin n) × (Fin k → St)
  | 0 => (R.pos 0, fun _ => {})
  | t + 1 =>
    ((fun i => mv R.G ((xs R t).1 i)
        (MobilityMatters.Survey.Dispersion.IDDFS.out R.G (rk R.lab) (xs R t).1 (xs R t).2 i).2),
     (fun i => (MobilityMatters.Survey.Dispersion.IDDFS.out R.G (rk R.lab) (xs R t).1 (xs R t).2 i).1))

/-- **The relabelled walker run**, an `MobilityMatters.Survey.Dispersion.IDDFS.IRun` with no crash. -/
noncomputable def P4.toIRun (R : DRun n D k) : MobilityMatters.Survey.Dispersion.IDDFS.IRun n D k where
  G := R.G
  pos t := (xs R t).1
  rc t := (xs R t).2
  lab := rk R.lab
  hlab := fun _ _ h => rk_inj R.hlab h
  hlabk := rk_lt_k R.lab
  crashed := ∅
  hsub := Set.subsingleton_empty
  tc := fun _ => 0
  hstep := fun _ _ _ => ⟨rfl, rfl⟩
  hfrozen := fun _ _ hi => by simp at hi
  hinit := fun _ => rfl
  hkn := R.hkn
  hconn := R.hconn

/-! ## The run, round by round -/

theorem P4.slot_eq (R : DRun n D k) : ∀ t a, (R.rc t a).slot = t % 3 := by
  intro t
  induction t with
  | zero => intro a; rw [R.hinit a]
  | succ t ih =>
    intro a
    rw [(R.hstep t a).2]
    unfold mout
    rw [rule_slot]
    show (nextSlot (R.rc t a).slot) = _
    rw [ih a]; unfold nextSlot; omega

/-- **One cycle**: from a round `3 t` with no agent away, the agents apply the walker's rule
and are back home, with no agent away, in round `3 t + 3`. -/
theorem P4.cycle (R : DRun n D k) (t : ℕ) (ha : ∀ a, (R.rc (3 * t) a).away = false) (i : Fin k) :
    R.pos (3 * t + 3) i = mv R.G (R.pos (3 * t) i)
      (MobilityMatters.Survey.Dispersion.IDDFS.rule (R.G.degree (R.pos (3 * t) i)) (rv R.G (R.pos (3 * t) i))
        (R.lab i, (R.rc (3 * t) i).dd)
        ((mobs R.lab (R.pos (3 * t)) (R.rc (3 * t)) i).map fun a => (a.1, a.2.dd))).2 ∧
    (R.rc (3 * t + 3) i).dd =
      (MobilityMatters.Survey.Dispersion.IDDFS.rule (R.G.degree (R.pos (3 * t) i)) (rv R.G (R.pos (3 * t) i))
        (R.lab i, (R.rc (3 * t) i).dd)
        ((mobs R.lab (R.pos (3 * t)) (R.rc (3 * t)) i).map fun a => (a.1, a.2.dd))).1 ∧
    (R.rc (3 * t + 3) i).away = false := by
  have hs0 : (R.rc (3 * t) i).slot = 0 := by rw [slot_eq]; omega
  have hs1 : (R.rc (3 * t + 1) i).slot = 1 := by rw [slot_eq]; omega
  have hs2 : (R.rc (3 * t + 2) i).slot = 2 := by rw [slot_eq]; omega
  obtain ⟨z1, z2, z3⟩ := rule_zero (deg := R.G.degree (R.pos (3 * t) i))
    (arr := rv R.G (R.pos (3 * t) i)) (O := mobs R.lab (R.pos (3 * t)) (R.rc (3 * t)) i)
    (me := (R.lab i, R.rc (3 * t) i)) hs0
  have p1 : R.pos (3 * t + 1) i = mv R.G (R.pos (3 * t) i) _ := (R.hstep (3 * t) i).1
  have r1 : R.rc (3 * t + 1) i = _ := (R.hstep (3 * t) i).2
  have p2 : R.pos (3 * t + 2) i = _ := (R.hstep (3 * t + 1) i).1
  have r2 : R.rc (3 * t + 2) i = _ := (R.hstep (3 * t + 1) i).2
  have p3 : R.pos (3 * t + 3) i = _ := (R.hstep (3 * t + 2) i).1
  have r3 : R.rc (3 * t + 3) i = _ := (R.hstep (3 * t + 2) i).2
  unfold mout at p1 r1 p2 r2 p3 r3
  have a1 : (R.rc (3 * t + 1) i).away = false := by rw [r1, z3]; exact ha i
  have d2 : (R.rc (3 * t + 2) i).dd = (R.rc (3 * t + 1) i).dd := by
    rw [r2]; exact rule_dd (by simp [hs1])
  have d3 : (R.rc (3 * t + 3) i).dd = (R.rc (3 * t + 2) i).dd := by
    rw [r3]; exact rule_dd (by simp [hs2])
  have home : R.pos (3 * t + 3) i = R.pos (3 * t + 1) i ∧ (R.rc (3 * t + 3) i).away = false := by
    rcases rule_one (deg := R.G.degree (R.pos (3 * t + 1) i)) (arr := rv R.G (R.pos (3 * t + 1) i))
      (O := mobs R.lab (R.pos (3 * t + 1)) (R.rc (3 * t + 1)) i) (me := (R.lab i, R.rc (3 * t + 1) i))
      hs1 a1 with ⟨q1, q2⟩ | ⟨p, hp, q1, q2, q3, q4, q5⟩
    · have e2 : R.pos (3 * t + 2) i = R.pos (3 * t + 1) i := by rw [p2, q1]; rfl
      have a2 : (R.rc (3 * t + 2) i).away = false := by rw [r2]; exact q2
      obtain ⟨w1, w2⟩ := (rule_two (deg := R.G.degree (R.pos (3 * t + 2) i))
        (arr := rv R.G (R.pos (3 * t + 2) i)) (O := mobs R.lab (R.pos (3 * t + 2)) (R.rc (3 * t + 2)) i)
        (me := (R.lab i, R.rc (3 * t + 2) i)) hs2).1 a2
      refine ⟨?_, by rw [r3]; exact w2⟩
      rw [p3, w1, ← e2]; rfl
    · have e2 : R.pos (3 * t + 2) i = nb R.G (R.pos (3 * t + 1) i) p := by rw [p2, q1]; rfl
      have a2 : (R.rc (3 * t + 2) i).away = true := by rw [r2]; exact q2
      have b2 : (R.rc (3 * t + 2) i).back = rv R.G (R.pos (3 * t + 1) i) p := by rw [r2]; exact q3
      have c2 : (R.rc (3 * t + 2) i).col = .undec := by rw [r2]; exact q4
      have s2 : (R.rc (3 * t + 2) i).dd.set = true := by rw [d2]; exact q5
      obtain ⟨w1, w2⟩ := (rule_two (deg := R.G.degree (R.pos (3 * t + 2) i))
        (arr := rv R.G (R.pos (3 * t + 2) i)) (O := mobs R.lab (R.pos (3 * t + 2)) (R.rc (3 * t + 2)) i)
        (me := (R.lab i, R.rc (3 * t + 2) i)) hs2).2 a2 s2 c2
      refine ⟨?_, by rw [r3]; exact w2⟩
      rw [p3, w1]
      show nb R.G (R.pos (3 * t + 2) i) (R.rc (3 * t + 2) i).back = _
      rw [b2, e2]
      exact (MobilityMatters.Survey.Dispersion.IDDFS.nb_back R.G _ hp).1
  refine ⟨?_, ?_, home.2⟩
  · rw [home.1, p1, z1]
  · rw [d3, d2, r1, z2]

/-- **The simulation**: round `t` of the relabelled walker run is round `3 t` of the `DRun`. -/
theorem P4.sim (R : DRun n D k) : ∀ t,
    (∀ a, R.pos (3 * t) a = (toIRun R).pos t a ∧ Rel R.lab (R.rc (3 * t) a).dd ((toIRun R).rc t a)) ∧
    ∀ a, (R.rc (3 * t) a).away = false := by
  intro t
  induction t with
  | zero =>
    refine ⟨fun a => ⟨rfl, ?_⟩, fun a => by rw [R.hinit a]⟩
    show Rel R.lab (R.rc 0 a).dd {}
    rw [R.hinit a]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => by simp⟩
  | succ t ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hp : (toIRun R).pos t = R.pos (3 * t) := funext fun a => (ih1 a).1.symm
    have e3 : 3 * (t + 1) = 3 * t + 3 := by ring
    rw [e3]
    have key : ∀ i, R.pos (3 * t + 3) i = (toIRun R).pos (t + 1) i ∧
        Rel R.lab (R.rc (3 * t + 3) i).dd ((toIRun R).rc (t + 1) i) := by
      intro i
      obtain ⟨c1, c2, -⟩ := cycle R t ih2 i
      obtain ⟨x1, x2⟩ := (toIRun R).hstep t i (Or.inl (by simp [toIRun]))
      have hm : (mobs R.lab (R.pos (3 * t)) (R.rc (3 * t)) i).map (fun a => (a.1, a.2.dd)) =
          (Finset.univ.filter (fun a => a ≠ i ∧ R.pos (3 * t) a = R.pos (3 * t) i)).val.map
            (fun a => (R.lab a, (R.rc (3 * t) a).dd)) := by
        unfold mobs; rw [Multiset.map_map]; rfl
      have hu : ∀ a ∈ Finset.univ.filter (fun a => a ≠ i ∧ R.pos (3 * t) a = R.pos (3 * t) i),
          ∀ b ∈ Finset.univ.filter (fun a => a ≠ i ∧ R.pos (3 * t) a = R.pos (3 * t) i),
          (R.rc (3 * t) a).dd.set = true → (R.rc (3 * t) b).dd.set = true → a = b := by
        intro a ha b hb hsa hsb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        refine (toIRun R).uniq t a b ((ih1 a).2.set.trans hsa) ((ih1 b).2.set.trans hsb) ?_
        rw [← (ih1 a).1, ← (ih1 b).1, ha.2, hb.2]
      obtain ⟨y1, y2⟩ := rule_rel (deg := R.G.degree (R.pos (3 * t) i))
        (arr := rv R.G (R.pos (3 * t) i)) R.hlab (i := i) (ih1 i).2
        (Finset.univ.filter (fun a => a ≠ i ∧ R.pos (3 * t) a = R.pos (3 * t) i))
        (fun a => (R.rc (3 * t) a).dd) ((toIRun R).rc t) (fun a _ => (ih1 a).2) hu
      rw [hm] at c1 c2
      have hout : MobilityMatters.Survey.Dispersion.IDDFS.out (toIRun R).G (toIRun R).lab ((toIRun R).pos t) ((toIRun R).rc t) i =
          MobilityMatters.Survey.Dispersion.IDDFS.rule (R.G.degree (R.pos (3 * t) i)) (rv R.G (R.pos (3 * t) i))
            (rk R.lab i, (toIRun R).rc t i)
            ((Finset.univ.filter (fun a => a ≠ i ∧ R.pos (3 * t) a = R.pos (3 * t) i)).val.map
              (fun a => (rk R.lab a, (toIRun R).rc t a))) := by
        unfold MobilityMatters.Survey.Dispersion.IDDFS.out MobilityMatters.Survey.Dispersion.IDDFS.obs; rw [hp]; rfl
      rw [hout] at x1 x2
      refine ⟨?_, ?_⟩
      · rw [c1, x1, y2, hp]; rfl
      · rw [c2, x2]; exact y1
    refine ⟨key, fun a => (cycle R t ih2 a).2.2⟩

/-- **The agents disperse**: in some round `T0 ≤ 12 (∑ deg + k) + 30` of slot 0 every agent is
settled, on distinct nodes. -/
theorem DRun.dispersed (R : DRun n D k) :
    ∃ T0, T0 ≤ 12 * (∑ v, R.G.degree v + k) + 30 ∧ R.Dispersed T0 := by
  set X := P4.toIRun R with hX
  set B := ∑ v, R.G.degree v + k with hB
  have hBX : ∀ i t rest VS V sc, X.EInv i t rest VS V sc → ∑ v, sc v ≤ B :=
    fun _ _ _ _ _ _ hI => X.sum_bound_deg hI
  have hset : ∀ a, X.IsSet (3 + 4 * (B + 1)) a :=
    fun a => X.settled_by (by simp [X, P4.toIRun]) B (hBX a)
  refine ⟨3 * (3 + 4 * (B + 1)), by omega, by omega, fun a => ?_, fun a b hab => ?_⟩
  · exact ((P4.sim R _).1 a).2.set.symm.trans (hset a)
  · refine X.uniq _ a b (hset a) (hset b) ?_
    rw [← ((P4.sim R _).1 a).1, ← ((P4.sim R _).1 b).1, hab]

end MobilityMatters.Survey.MisAgents.Program
