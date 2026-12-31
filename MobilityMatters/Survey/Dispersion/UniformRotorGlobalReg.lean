module

public import MobilityMatters.Survey.Dispersion.UniformRotorGlobal

@[expose] public section

/-!
# The register of the global-view rotor program stays bounded (hub task 1648, stub)

Every register value of a `GRun` is at most the code of the record (clock `5k`, tag the largest label, count `k`, port `D`, both flags up): the bound behind `RegBoundedOn`.
-/

/-!
Hub task 3105.  Proof: by induction on the round, every register is the code `GReg.enc g` of a
record with `g.clock ≤ 5k`, `g.tag ≤ univ.sup lab`, `g.cnt ≤ k`, `g.ret ≤ D` (`GRun.reg_inv`):
one step of `gcore` writes the next clock of the team `vteam = k` (`card_gview_others`), the
number of agents at the node as count, a tag that is an own label, an old tag, or a sup of the
other agents' labels or tags, and the old return port or a port `< D` (`gcore_clock`,
`gcore_cnt`, `gcore_tag`, `gcore_ret`).  `GReg.enc` is monotone in every field (`pair_mono`).

| Source | Lean | Status |
|---|---|---|
| register bound of the program `globalRotor` (library lemma of hub task 1648, no paper statement) | `GRun.reg_le` | PROVED |
| helpers | `pair_mono`, `GReg.enc_le`, `nextClock_le`, `gcore_clock`, `gcore_cnt`, `gcore_ret`, `gcore_tag`, `card_gview_others`, `GRun.reg_inv` | PROVED |
-/

namespace MobilityMatters.Survey.Dispersion.UniformRotorGlobal

open Classical
open MobilityMatters.Common
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.UniformRotor

/-- `Nat.pair` is monotone in both arguments. -/
theorem pair_mono {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    Nat.pair a b ≤ Nat.pair a' b' := by
  have h1 : Nat.pair a b ≤ Nat.pair a b' := by
    rcases hb.lt_or_eq with h | h
    · exact (Nat.pair_lt_pair_right a h).le
    · rw [h]
  have h2 : Nat.pair a b' ≤ Nat.pair a' b' := by
    rcases ha.lt_or_eq with h | h
    · exact (Nat.pair_lt_pair_left b' h).le
    · rw [h]
  exact h1.trans h2

/-- Every Boolean is at most `true` once cast to `ℕ`; used to bound the two flag fields of a register by `1` in `GReg.enc_le`. -/
theorem toNat_le_true (b : Bool) : b.toNat ≤ true.toNat := by cases b <;> simp

/-- The code of a register is monotone in its fields. -/
theorem GReg.enc_le {g : GReg} {c s m r : ℕ} (hc : g.clock ≤ c) (hs : g.tag ≤ s)
    (hm : g.cnt ≤ m) (hr : g.ret ≤ r) :
    g.enc ≤ GReg.enc ⟨c, s, m, r, true, true⟩ := by
  unfold GReg.enc
  exact pair_mono hc (pair_mono hs (pair_mono hm (pair_mono hr
    (pair_mono (toNat_le_true _) (toNat_le_true _)))))

/-- The next clock value of a team of size `k'` is at most `5 * k` whenever `k' ≤ k`; this keeps the clock field under `5k` in `GRun.reg_inv`. -/
theorem nextClock_le {k k' c : ℕ} (hk : k' ≤ k) : nextClock k' c ≤ 5 * k := by
  unfold nextClock
  split_ifs <;> omega

/-- The clock written by one step of `gcore` is `nextClock` of the team size `vteam v` applied to the agent's own current clock; with `nextClock_le` it bounds the clock field. -/
theorem gcore_clock (D : ℕ) (v : GView D) :
    (gcore D v).2.1.clock = nextClock (vteam v) (rg v.own).clock := by
  unfold gcore
  dsimp only
  split_ifs <;> (try split) <;> rfl

/-- The count written by one step of `gcore` is the number of agents at the node, `v.extra`; `GRun.reg_inv` bounds it by `k`. -/
theorem gcore_cnt (D : ℕ) (v : GView D) : (gcore D v).2.1.cnt = v.extra := by
  unfold gcore
  dsimp only
  split_ifs <;> (try split) <;> rfl

theorem gcore_ret (D : ℕ) (v : GView D) :
    (gcore D v).2.1.ret = (rg v.own).ret ∨ (gcore D v).2.1.ret < D := by
  unfold gcore
  dsimp only
  split_ifs <;> (try split) <;> first | with_reducible exact Or.inl rfl | exact Or.inr (Fin.isLt _)

theorem gcore_tag (D : ℕ) (v : GView D) (S : ℕ) (hown : (rg v.own).tag ≤ S)
    (hkey : gkey v.own ≤ S) (hoth : ∀ l ∈ v.others, gkey l ≤ S ∧ (rg l).tag ≤ S) :
    (gcore D v).2.1.tag ≤ S := by
  have hmv : mvKey v ≤ S := by
    unfold mvKey
    refine Multiset.sup_le.2 fun b hb => ?_
    obtain ⟨l, hl, rfl⟩ := Multiset.mem_map.1 hb
    exact (hoth l (Multiset.mem_of_mem_filter hl)).1
  have hj : ((v.others.filter fun l => (rg l).joined = true).map fun l => (rg l).tag).sup ≤ S := by
    refine Multiset.sup_le.2 fun b hb => ?_
    obtain ⟨l, hl, rfl⟩ := Multiset.mem_map.1 hb
    exact (hoth l (Multiset.mem_of_mem_filter hl)).2
  have ht : ((v.others.filter fun l => (rg l).tag = (rg v.own).tag ∧ (rg l).mv = false).map
      gkey).sup ≤ S := by
    refine Multiset.sup_le.2 fun b hb => ?_
    obtain ⟨l, hl, rfl⟩ := Multiset.mem_map.1 hb
    exact (hoth l (Multiset.mem_of_mem_filter hl)).1
  unfold gcore
  dsimp only
  split_ifs <;> (try split) <;>
    first | with_reducible exact hown | with_reducible exact hkey | with_reducible exact max_le hown hmv | with_reducible exact max_le hj hkey | with_reducible exact max_le ht hkey

theorem card_gview_others {n D k : ℕ} (G : PortGraph (Fin n) D) (pos : Fin k → Fin n)
    (lt : Fin k → GMem D) (i : Fin k) :
    Multiset.card (gview G pos lt i).others = k - 1 := by
  have key : ∀ s : Multiset (Fin k), Multiset.card ((s.map fun a =>
      @ite _ (a = i) (Classical.propDecidable _) none (some (lt a))).filterMap id) =
      Multiset.card (s.filter fun a => a ≠ i) := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      by_cases h : a = i
      · rw [Multiset.map_cons, Multiset.filterMap_cons_none _ _ (by simp [h]),
          Multiset.filter_cons_of_neg _ (by simp [h])]
        exact ih
      · rw [Multiset.map_cons, Multiset.filterMap_cons_some (b := lt a) _ _ _ (by simp [h]),
          Multiset.filter_cons_of_pos _ (by simp [h]), Multiset.card_cons, Multiset.card_cons, ih]
  show Multiset.card ((Finset.univ.val.map fun a =>
      @ite _ (a = i) (Classical.propDecidable _) none (some (lt a))).filterMap id) = k - 1
  rw [key]
  have : Multiset.card ((Finset.univ : Finset (Fin k)).val.filter fun a => a ≠ i) =
      ((Finset.univ : Finset (Fin k)).filter fun a => a ≠ i).card := rfl
  rw [this, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin]

namespace GRun

variable {n D k : ℕ} (R : GRun n D k)

/-- The invariant: every register is the code of a record with clock at most `5k`, tag at most
the largest label, count at most `k` and return port at most `D`. -/
theorem reg_inv (t : ℕ) : ∀ i : Fin k, ∃ g : GReg, (R.lt t i).reg = g.enc ∧
    g.clock ≤ 5 * k ∧ g.tag ≤ Finset.univ.sup R.lab ∧ g.cnt ≤ k ∧ g.ret ≤ D := by
  induction t with
  | zero =>
    intro i
    refine ⟨GReg.init, by rw [R.hlt0], ?_⟩
    simp [GReg.init]
  | succ t ih =>
    intro i
    choose g hg using ih
    have hrg : ∀ a, rg (R.lt t a) = g a := by
      intro a
      unfold rg
      rw [(hg a).1, GReg.dec_enc]
    have hkey : ∀ a, gkey (R.lt t a) ≤ Finset.univ.sup R.lab := by
      intro a
      unfold gkey
      rw [R.label_eq]
      exact Finset.le_sup (f := R.lab) (Finset.mem_univ a)
    have htag : ∀ a, (rg (R.lt t a)).tag ≤ Finset.univ.sup R.lab := by
      intro a
      rw [hrg]
      exact (hg a).2.2.1
    set v := gview R.G (R.pos t) (R.lt t) i with hv
    have hown : v.own = R.lt t i := rfl
    have hoth : ∀ l ∈ v.others, gkey l ≤ Finset.univ.sup R.lab ∧
        (rg l).tag ≤ Finset.univ.sup R.lab := by
      intro l hl
      obtain ⟨a, -, rfl⟩ := (mem_gview_others _ _ _ _ _).1 hl
      exact ⟨hkey a, htag a⟩
    have hteam : vteam v = k := by
      unfold vteam
      rw [hv, card_gview_others]
      have := R.hk
      omega
    refine ⟨(gcore D v).2.1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [(R.hstep t i).2]
      rfl
    · rw [gcore_clock]
      exact nextClock_le hteam.le
    · exact gcore_tag D v _ (hown ▸ htag i) (hown ▸ hkey i) hoth
    · rw [gcore_cnt]
      show (Finset.univ.filter fun a => R.pos t a = R.pos t i).card ≤ k
      exact (Finset.card_filter_le _ _).trans (by simp)
    · rcases gcore_ret D v with h | h
      · rw [h, hown, hrg]
        exact (hg i).2.2.2.2
      · exact h.le

theorem reg_le (t : ℕ) (i : Fin k) :
    (R.lt t i).reg ≤ GReg.enc ⟨5 * k, Finset.univ.sup R.lab, k, D, true, true⟩ := by
  obtain ⟨g, hg, hc, hs, hm, hr⟩ := R.reg_inv t i
  rw [hg]
  exact GReg.enc_le hc hs hm hr

end GRun

end MobilityMatters.Survey.Dispersion.UniformRotorGlobal
