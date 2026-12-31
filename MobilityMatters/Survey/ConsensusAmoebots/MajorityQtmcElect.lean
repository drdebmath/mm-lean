module

public import MobilityMatters.Survey.ConsensusAmoebots.MajorityQtmcRun
public import MobilityMatters.Theorems.SilbotLesc.Exists
public import MobilityMatters.Theorems.SilbotLesc.Safety

@[expose] public section

/-!
# The repaired algorithm QTMC: the leader election ends

Hub task 6819.  Source: [DiLuna2026Consensus] (`DiLuna2026Consensus.pdf`), Lemma 11 (p. 25), Algorithm 1 (p. 11) and
lines 1-14 of Algorithm 3 (p. 24), for the REPAIRED rule `qtmc repaired` of `MajorityQtmc.lean`.  The algorithm as
printed fails: Theorem 16 is false for it (`qtmc_printed_fails`).  The changes (a) to (f) listed in that file are ours,
not the source's; the election phase uses only (a).

| Source | Lean name | Status |
|---|---|---|
| Lemma 11 (p. 25): the election ends with one leader or three, all `cl,e`, and all others in trees | `electionEnds` (the statement `ElectionEnds` of `MajorityQtmcRun.lean`) | PROVED for the repaired rule, within `3 n + 1` epochs |
| Algorithm 1 (p. 11) on a view is the global rule `targets` of the leader election | `le_spec` | PROVED |
| What the rule decides on a view during the election | `EDec`, `young_dec` | PROVED for the repaired rule |
| The contracted particles stay simply connected with Look and Move separate (the source argues without old decisions) | `stale`, `ph_step` | PROVED, from `stale_safe` of the row [DAngelo2020Silent] |
| The expansions form trees (pp. 17-18; the source takes this from its [6]) | `next_target`, `Lands`, `build` | PROVED |
| Decisions still pending when the election ends | `over_pend` | PROVED |

## The argument

A particle takes `cl,e` only when it sees a clique of contracted particles, and then this clique is everything that is
contracted (`final_of_loc`).  Before that all moves are moves of Algorithm 1 on possibly old views, so `stale_safe`
applies.  Two leaders alone are the only case in which a leader moves: the first of the two moves leaves one leader and
ends the election (`duel_over`); the decision of the other one, if it is pending, is prevented (`over_pend`).  When
a particle expands toward a node that has itself expanded, that node has expanded toward a particle that is still
contracted (`next_target`), so no cycle arises.  The measure `mu` counts 3 for a contracted particle and 2 for one with
`cl,e`.
-/

namespace MobilityMatters.Survey.ConsensusAmoebots.Qtmc

open MobilityMatters MobilityMatters.Matter
open MobilityMatters.Assemble.Matter MobilityMatters.Assemble.Matter.Silbot
open Survey.LeaderElectionAmoebots.SilbotLesc
open scoped Classical

/-! ## What the repaired rule decides during the election -/

/-- **A configuration of the election phase**: first colours, and `cl,e` on contracted particles only. -/
structure Young {n : ℕ} (σ : CState (Fin n) 23) : Prop where
  snd : Sound σ
  tgt : ∀ i y, (σ.shape i).tail = some y → ∃ q, (σ.shape q).head = y
  col : ∀ i, (hc σ i).isOrd = true ∨ ((σ.shape i).tail = none ∧ (hc σ i).isLe = true)

theorem near2_zero : ∀ z ∈ ball, near2 z 0 = true := by decide +kernel

theorem mem_ball2 (o : LocalOrientation) {p x : Node} : x ∈ Ball2 p ↔ ∃ z ∈ ball, x = p + vbPsi o z := by
  constructor
  · rintro (rfl | ⟨e, rfl⟩ | ⟨y, ⟨e, rfl⟩, ⟨e', rfl⟩⟩)
    · exact ⟨0, zero_ball, by rw [vbPsi_zero, add_zero]⟩
    · obtain ⟨d, rfl⟩ := vb_toGlobal_surj o e
      exact ⟨_, one_ball d, by rw [vbPsi_dirVec]⟩
    · obtain ⟨d, rfl⟩ := vb_toGlobal_surj o e
      obtain ⟨d', rfl⟩ := vb_toGlobal_surj o e'
      exact ⟨_, two_ball d d', by rw [vbPsi_add, vbPsi_dirVec, vbPsi_dirVec, add_assoc]⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨d, e, rfl⟩ := ball_two z hz
    rw [vbPsi_add, vbPsi_dirVec, vbPsi_dirVec, ← add_assoc]
    exact Or.inr (Or.inr ⟨_, ⟨_, rfl⟩, ⟨_, rfl⟩⟩)

/-- Ordinary fathers and children are at rest. -/
theorem chk_ord : ∀ fc ∈ hues, fc.isOrd = true → ∀ c ∈ hues, c.isOrd = true → ∀ s ∈ summs,
    coreH repaired fc c s = none := by decide +kernel

section EView
variable {n : ℕ} {σ : CState (Fin n) 23} {i : Fin n} {o : LocalOrientation}

theorem mem_C (hs : Sound σ) {j : Fin n} : (σ.shape j).head ∈ contractedSet σ.shape ↔ (σ.shape j).tail = none :=
  ⟨fun ⟨k, h1, h2⟩ => by rw [← hs.inj _ _ h1]; exact h2, fun h => ⟨j, rfl, h⟩⟩

variable (hY : Young σ)
include hY

theorem hueB_iff {P : Hue → Bool} {z : Node} : hueB (view σ i o) P z = true ↔
    z ∈ ball ∧ ∃ j, (σ.shape j).head = (σ.shape i).head + vbPsi o z ∧ P (hc σ j) = true := by
  constructor
  · intro h
    unfold hueB at h
    split at h
    · next c hcc =>
      obtain ⟨h1, j, h2, rfl⟩ := (lmap_iff hY.snd z c).1 hcc
      exact ⟨h1, j, h2, h⟩
    · cases h
  · rintro ⟨h1, j, h2, h3⟩
    unfold hueB
    rw [view_at hY.snd h1 h2]; exact h3

theorem con_iff {z : Node} : con (view σ i o) z = true ↔
    z ∈ ball ∧ (σ.shape i).head + vbPsi o z ∈ contractedSet σ.shape := by
  constructor
  · intro h
    unfold con at h
    split at h
    · next c hcc =>
      obtain ⟨h1, j, h2, rfl⟩ := (lmap_iff hY.snd z c).1 hcc
      have h3 : (σ.shape j).tail = none := by simpa [cellOf] using h
      exact ⟨h1, j, h2, h3⟩
    · cases h
  · rintro ⟨h1, j, h2, h3⟩
    unfold con
    rw [view_at hY.snd h1 h2]
    simp [cellOf, show (σ.shape j).tail = none from h3]

theorem leader_e {z : Node} : leader repaired (view σ i o) z = hueB (view σ i o) Hue.isLe z := by
  have h1 : hueB (view σ i o) (· == .Cc) z = false := by
    rw [← Bool.not_eq_true, hueB_iff hY]
    rintro ⟨-, j, -, h⟩
    rcases hY.col j with h1 | ⟨-, h1⟩ <;> cases hx : hc σ j <;> simp_all [Hue.isOrd, Hue.isLe]
  have h2 : hueB (view σ i o) Hue.isLead z = hueB (view σ i o) Hue.isLe z := by
    rw [Bool.eq_iff_iff, hueB_iff hY, hueB_iff hY]
    refine and_congr_right fun _ => exists_congr fun j => and_congr_right fun _ => ?_
    rcases hY.col j with h1 | ⟨-, h1⟩ <;> cases hx : hc σ j <;> simp_all [Hue.isOrd, Hue.isLe, Hue.isLead]
  unfold leader
  rw [h1, h2, Bool.false_and, Bool.or_false]

theorem elected_iff : elected (view σ i o) = true ↔
    (σ.shape i).tail = none ∧ LocFinal (contractedSet σ.shape) (σ.shape i).head := by
  unfold elected
  rw [Bool.and_eq_true, con_self hY.snd, decide_eq_true_eq]
  refine and_congr_right fun _ => ?_
  simp only [clique, List.all_eq_true, List.mem_filter, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, vis]
  have hm : ∀ z, ((z ∈ ball ∧ ((view σ i o) z).isSome = true) ∧ con (view σ i o) z = true ∧ near2 z 0 = true) ↔
      (z ∈ ball ∧ (σ.shape i).head + vbPsi o z ∈ contractedSet σ.shape) := by
    intro z
    rw [con_iff hY]
    constructor
    · rintro ⟨-, h, -⟩; exact h
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, ?_⟩, ⟨h1, h2⟩, near2_zero z h1⟩
      obtain ⟨j, h3, -⟩ := h2
      rw [view_at hY.snd h1 h3]; rfl
  constructor
  · rintro h x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ hxy
    obtain ⟨a, ha, rfl⟩ := (mem_ball2 o).1 hx'
    obtain ⟨b, hb, rfl⟩ := (mem_ball2 o).1 hy'
    rcases h a ((hm a).2 ⟨ha, hx⟩) b ((hm b).2 ⟨hb, hy⟩) with h | h
    · exact absurd (by rw [h]) hxy
    · exact (vbPsi_adj_iff o _ _ _).2 (adjB_iff.1 h)
  · intro h a ha b hb
    obtain ⟨ha1, ha2⟩ := (hm a).1 ha
    obtain ⟨hb1, hb2⟩ := (hm b).1 hb
    by_cases e : a = b
    · exact Or.inl e
    · refine Or.inr (adjB_iff.2 ((vbPsi_adj_iff o _ _ _).1 (h _ ⟨ha2, (mem_ball2 o).2 ⟨a, ha1, rfl⟩⟩ _
        ⟨hb2, (mem_ball2 o).2 ⟨b, hb1, rfl⟩⟩ fun h' => e (psi_cancel o _ h'))))

/-- **Algorithm 1 on the view is the global rule** of the leader election. -/
theorem le_spec (ho : o.flip = false) (hi : (σ.shape i).tail = none)
    (hL : ¬ LocFinal (contractedSet σ.shape) (σ.shape i).head) :
    (le (view σ i o) = nop ∧ targets (contractedSet σ.shape) (σ.shape i).head = ∅) ∨
      ∃ d, le (view σ i o) = ⟨none, .go (dirVec d), false⟩ ∧
        (σ.shape i).head + vbPsi o (dirVec d) ∈ targets (contractedSet σ.shape) (σ.shape i).head := by
  have hg : ∀ d, vbPsi o (dirVec d) = dirVec (o.rot + d) := fun d => by
    rw [vbPsi_dirVec]; simp [LocalOrientation.toGlobal, ho]
  generalize hp : (σ.shape i).head = p at *
  generalize hCC : contractedSet σ.shape = C at *
  have hpC : p ∈ C := by rw [← hp, ← hCC]; exact (mem_C hY.snd).2 hi
  have hel : elected (view σ i o) = false := by
    rw [← Bool.not_eq_true, elected_iff hY, hp, hCC]; exact fun h => hL h.2
  have hT : ∀ d, d ∈ dirs.filter (fun d => con (view σ i o) (dirVec d)) ↔ p + dirVec (o.rot + d) ∈ C := by
    intro d
    rw [List.mem_filter, con_iff hY, hp, hCC, hg]
    exact ⟨fun h => h.2.2, fun h => ⟨mem_dirs d, one_ball d, h⟩⟩
  have hdeg : ∀ d, degC (view σ i o) d = deg C (p + dirVec (o.rot + d)) := by
    intro d
    have h1 : ∀ e, con (view σ i o) (dirVec d + dirVec e) = true ↔ p + dirVec (o.rot + d) + dirVec (o.rot + e) ∈ C := by
      intro e
      rw [con_iff hY, hp, hCC, vbPsi_add, hg, hg, add_assoc]
      exact ⟨fun h => h.2, fun h => ⟨two_ball d e, h⟩⟩
    unfold degC deg
    rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ (by decide))]
    refine Finset.card_bij (fun e _ => o.rot + e) ?_ ?_ ?_
    · intro e he
      rw [List.mem_toFinset, List.mem_filter] at he
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (h1 e).1 he.2⟩
    · intro a _ b _ h; exact add_left_cancel h
    · intro e he
      refine ⟨e - o.rot, ?_, by abel⟩
      rw [List.mem_toFinset, List.mem_filter]
      refine ⟨mem_dirs _, (h1 _).2 ?_⟩
      rw [show o.rot + (e - o.rot) = e by abel]; exact (Finset.mem_filter.1 he).2
  have hN : ∀ x, x ∈ N1 C p ↔ ∃ d, x = p + dirVec (o.rot + d) ∧ p + dirVec (o.rot + d) ∈ C := by
    intro x
    rw [vb_mem_N1]
    constructor
    · rintro ⟨h1, e, rfl⟩
      exact ⟨e - o.rot, by rw [show o.rot + (e - o.rot) = e by abel], by rw [show o.rot + (e - o.rot) = e by abel]; exact h1⟩
    · rintro ⟨d, rfl, h⟩; exact ⟨h, ⟨_, rfl⟩⟩
  have hinj : ∀ a b : ZMod 6, p + dirVec (o.rot + a) = p + dirVec (o.rot + b) → a = b := fun a b h =>
    add_left_cancel (vb_dirVec_inj _ _ (add_left_cancel h))
  unfold le
  rw [ite_eq_right (by rw [hel]; simp)]
  generalize hTT : (dirs.filter fun d => con (view σ i o) (dirVec d)) = T at *
  simp only
  split
  · next d hd =>
    have h1 := List.find?_some hd
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
    refine Or.inr ⟨d, rfl, hpC, hL, Or.inl ⟨o.rot + d, ?_, ?_⟩⟩
    · by_cases h2 : d + 1 ∈ T
      · right
        ext x
        rw [hN, Set.mem_insert_iff, Set.mem_singleton_iff, add_assoc]
        constructor
        · rintro ⟨e, rfl, he⟩
          rcases h1.1 e ((hT e).2 he) with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨d, rfl, (hT d).1 h1.2⟩
          · exact ⟨d + 1, rfl, (hT _).1 h2⟩
      · left
        ext x
        rw [hN, Set.mem_singleton_iff]
        constructor
        · rintro ⟨e, rfl, he⟩
          rcases h1.1 e ((hT e).2 he) with rfl | rfl
          · rfl
          · exact absurd ((hT _).2 he) h2
        · rintro rfl; exact ⟨d, rfl, (hT d).1 h1.2⟩
    · rw [hg]; exact (hN _).2 ⟨d, rfl, (hT d).1 h1.2⟩
  · next hn1 =>
    split
    · next d hd =>
      have h1 := List.find?_some hd
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, hdeg] at h1
      obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩ := h1
      refine Or.inr ⟨d, rfl, hpC, hL, Or.inr ⟨o.rot + d, ?_, by rw [hg], ?_, by rw [hg]; exact h6, ?_⟩⟩
      · ext x
        rw [hN, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff, add_assoc, add_sub_assoc]
        constructor
        · rintro ⟨e, rfl, he⟩
          rcases h1 e ((hT e).2 he) with (rfl | rfl) | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact ⟨_, rfl, (hT _).1 h2⟩
          · exact ⟨_, rfl, (hT _).1 h3⟩
          · exact ⟨_, rfl, (hT _).1 h4⟩
      · rw [add_sub_assoc]; exact h5
      · rw [add_assoc]; exact h7
    · next hn2 =>
      refine Or.inl ⟨rfl, ?_⟩
      rw [List.find?_eq_none] at hn1 hn2
      rw [Set.eq_empty_iff_forall_notMem]
      have key : ∀ e S, N1 C p = S → (p + dirVec e ∈ S ↔ e - o.rot ∈ T) := by
        rintro e S rfl
        rw [hT, show o.rot + (e - o.rot) = e by abel, vb_mem_N1]
        exact ⟨fun h => h.1, fun h => ⟨h, ⟨_, rfl⟩⟩⟩
      have hsub : ∀ a e : ZMod 6, p + dirVec (o.rot + a) = p + dirVec e → a = e - o.rot := by
        intro a e h; rw [← vb_dirVec_inj _ _ (add_left_cancel h)]; abel
      rintro q ⟨-, -, ⟨e, h | h, -⟩ | ⟨e, h, rfl, h5, h6, h7⟩⟩
      · apply hn1 (e - o.rot) (mem_dirs _)
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
        refine ⟨fun a ha => ?_, (key e _ h).1 rfl⟩
        have := (hN _).2 ⟨a, rfl, (hT a).1 ha⟩
        rw [h, Set.mem_singleton_iff] at this
        exact Or.inl (hsub _ _ this)
      · apply hn1 (e - o.rot) (mem_dirs _)
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
        refine ⟨fun a ha => ?_, (key e _ h).1 (Or.inl rfl)⟩
        have := (hN _).2 ⟨a, rfl, (hT a).1 ha⟩
        rw [h, Set.mem_insert_iff, Set.mem_singleton_iff] at this
        rcases this with this | this
        · exact Or.inl (hsub _ _ this)
        · exact Or.inr ((hsub _ _ this).trans (by abel))
      · apply hn2 (e - o.rot) (mem_dirs _)
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, hdeg]
        have e1 : e - o.rot - 1 = e - 1 - o.rot := by abel
        have e2 : e - o.rot + 1 = e + 1 - o.rot := by abel
        rw [e1, e2, show o.rot + (e - 1 - o.rot) = e - 1 by abel, show o.rot + (e - o.rot) = e by abel,
          show o.rot + (e + 1 - o.rot) = e + 1 by abel]
        refine ⟨⟨fun a ha => ?_, (key _ _ h).1 (by simp), (key _ _ h).1 (by simp), (key _ _ h).1 (by simp)⟩, h5, h6, h7⟩
        have := (hN _).2 ⟨a, rfl, (hT a).1 ha⟩
        rw [h, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at this
        rcases this with this | this | this
        · exact Or.inl (Or.inl (hsub _ _ this))
        · exact Or.inl (Or.inr (hsub _ _ this))
        · exact Or.inr (hsub _ _ this)

end EView

end MobilityMatters.Survey.ConsensusAmoebots.Qtmc

namespace MobilityMatters.Survey.ConsensusAmoebots.Qtmc

open MobilityMatters MobilityMatters.Matter
open MobilityMatters.Assemble.Matter MobilityMatters.Assemble.Matter.Silbot
open Survey.LeaderElectionAmoebots.SilbotLesc
open scoped Classical

/-- `j` is another particle within two hops of `i`. -/
def Vs {n : ℕ} (σ : CState (Fin n) 23) (i j : Fin n) : Prop := j ≠ i ∧ (σ.shape j).head ∈ Ball2 (σ.shape i).head

/-- **The decisions of the election phase.** -/
inductive EDec {n : ℕ} (σ : CState (Fin n) 23) (i : Fin n) : Act 23 Node → Prop
  /-- an expanded particle waits -/
  | exp (h : (σ.shape i).tail ≠ none) : EDec σ i ⟨none, .stay, false⟩
  /-- no target, or a leader next to it -/
  | rest (h : (σ.shape i).tail = none) (hk : (hc σ i).isOrd = true)
      (hL : ¬ LocFinal (contractedSet σ.shape) (σ.shape i).head)
      (hr : targets (contractedSet σ.shape) (σ.shape i).head = ∅ ∨ ∃ j, (hc σ j).isLe = true) : EDec σ i ⟨none, .stay, false⟩
  /-- a leader waits -/
  | wait (hk : (hc σ i).isLe = true)
      (hq : ∀ q, Vs σ i q → (hc σ q).isLe = true → ∃ j, Vs σ i j ∧ j ≠ q ∧ (σ.shape j).tail = none) : EDec σ i ⟨none, .stay, false⟩
  /-- elected -/
  | lead (b : Bool) (h : (σ.shape i).tail = none) (hk : hc σ i = .c b)
      (hL : LocFinal (contractedSet σ.shape) (σ.shape i).head) : EDec σ i ⟨some (enc (.le b)), .stay, false⟩
  /-- Algorithm 1 -/
  | go (q : Fin n) (h : (σ.shape i).tail = none) (hk : (hc σ i).isOrd = true)
      (hq : (σ.shape q).head ∈ targets (contractedSet σ.shape) (σ.shape i).head) : EDec σ i ⟨none, .expand (σ.shape q).head, false⟩
  /-- two leaders -/
  | duel (q : Fin n) (b : Bool) (hk : hc σ i = .le b) (hv : Vs σ i q) (hq : (hc σ q).isLe = true)
      (ho : ∀ j, Vs σ i j → (σ.shape j).tail = none → j = q) : EDec σ i ⟨some (enc (.c b)), .expand (σ.shape q).head, false⟩
  /-- one leader or three -/
  | up (b : Bool) (hk : hc σ i = .le b)
      (h : (∃ x y, x ≠ y ∧ Vs σ i x ∧ Vs σ i y ∧ (hc σ x).isLe = true ∧ (hc σ y).isLe = true) ∨
        ∀ j, Vs σ i j → (σ.shape j).tail ≠ none) : EDec σ i ⟨some (enc (.l b)), .stay, false⟩

section EDecs
variable {n : ℕ} {σ : CState (Fin n) 23} {i : Fin n} {o : LocalOrientation} (hY : Young σ)
include hY

theorem oth_mem {z : Node} : z ∈ others (view σ i o) ↔ z ∈ ball ∧ ∃ j, (σ.shape j).head = (σ.shape i).head + vbPsi o z ∧ j ≠ i := by
  simp only [others, vis, List.mem_filter, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨c, hcc⟩ := Option.isSome_iff_exists.1 h2
    obtain ⟨-, j, h4, -⟩ := (lmap_iff hY.snd z c).1 hcc
    refine ⟨h1, j, h4, ?_⟩
    rintro rfl
    exact h3 (vbPsi_injective o (by rw [vbPsi_zero]; exact left_eq_add.1 h4))
  · rintro ⟨h1, j, h2, h3⟩
    refine ⟨⟨h1, by rw [view_at hY.snd h1 h2]; rfl⟩, ?_⟩
    rintro rfl
    rw [vbPsi_zero, add_zero] at h2
    exact h3 (hY.snd.inj _ _ h2)

theorem L_mem {z : Node} : z ∈ (others (view σ i o)).filter (leader repaired (view σ i o)) ↔
    ∃ j, Vs σ i j ∧ (σ.shape j).head = (σ.shape i).head + vbPsi o z ∧ (hc σ j).isLe = true := by
  rw [List.mem_filter, oth_mem hY, leader_e hY, hueB_iff hY]
  constructor
  · rintro ⟨⟨h1, j, h2, h3⟩, -, k, h4, h5⟩
    obtain rfl := hY.snd.inj _ _ (h2.trans h4.symm)
    exact ⟨j, ⟨h3, (mem_ball2 o).2 ⟨z, h1, h2⟩⟩, h2, h5⟩
  · rintro ⟨j, ⟨h1, h2⟩, h3, h4⟩
    obtain ⟨z', h5, h6⟩ := (mem_ball2 o).1 h2
    obtain rfl := psi_cancel o _ (h3.symm.trans h6)
    exact ⟨⟨h5, j, h3, h1⟩, h5, j, h3, h4⟩

theorem K_mem {z : Node} : z ∈ (others (view σ i o)).filter (con (view σ i o)) ↔
    ∃ j, Vs σ i j ∧ (σ.shape j).head = (σ.shape i).head + vbPsi o z ∧ (σ.shape j).tail = none := by
  rw [List.mem_filter, oth_mem hY, con_iff hY]
  constructor
  · rintro ⟨⟨h1, j, h2, h3⟩, -, h5⟩
    rw [← h2, mem_C hY.snd] at h5
    exact ⟨j, ⟨h3, (mem_ball2 o).2 ⟨z, h1, h2⟩⟩, h2, h5⟩
  · rintro ⟨j, ⟨h1, h2⟩, h3, h4⟩
    obtain ⟨z', h5, h6⟩ := (mem_ball2 o).1 h2
    obtain rfl := psi_cancel o _ (h3.symm.trans h6)
    exact ⟨⟨h5, j, h3, h1⟩, h5, by rw [← h3, mem_C hY.snd]; exact h4⟩

omit hY in
theorem vs_loc {j : Fin n} (h : Vs σ i j) (o : LocalOrientation) : ∃ z, (σ.shape j).head = (σ.shape i).head + vbPsi o z := by
  obtain ⟨z, -, h⟩ := (mem_ball2 o).1 h.2; exact ⟨z, h⟩

theorem le_con {j : Fin n} (h : (hc σ j).isLe = true) : (σ.shape j).tail = none := by
  rcases hY.col j with h1 | h1
  · cases hx : hc σ j <;> simp_all [Hue.isOrd, Hue.isLe]
  · exact h1.1

/-- The rule of a leader. -/
theorem main_le (hA : ∀ x y, (hc σ x).isLe = true → (hc σ y).isLe = true → x ≠ y → lattice.Adj (σ.shape x).head (σ.shape y).head)
    {b : Bool} (hcc : hc σ i = .le b) {a : LAct} (ha : main repaired (view σ i o) (.le b) = a) :
    EDec σ i ⟨a.re.map enc, resolveMv (σ.shape i) o (toAct a).mv, a.halt⟩ := by
  have hil : (hc σ i).isLe = true := by rw [hcc]; rfl
  have hi := le_con hY (j := i) hil
  have h0 : con (view σ i o) 0 = true := by rw [con_self hY.snd, hi]; rfl
  have hl0 : leader repaired (view σ i o) 0 = true := by
    rw [leader_e hY, hueB_iff hY]
    exact ⟨zero_ball, i, by rw [vbPsi_zero, add_zero], hil⟩
  have hLm := fun z => L_mem hY (i := i) (o := o) (z := z)
  have hKm := fun z => K_mem hY (i := i) (o := o) (z := z)
  have hLn : ((others (view σ i o)).filter (leader repaired (view σ i o))).Nodup :=
    List.Nodup.filter _ (List.Nodup.filter _ vis_nodup)
  have hKn : ((others (view σ i o)).filter (con (view σ i o))).Nodup :=
    List.Nodup.filter _ (List.Nodup.filter _ vis_nodup)
  have hdir : ∀ z q, Vs σ i q → (σ.shape q).head = (σ.shape i).head + vbPsi o z → lattice.Adj (σ.shape i).head (σ.shape q).head →
      (σ.shape i).neighbour o (dirTo 0 z) = (σ.shape q).head := by
    intro z q _ h2 h3
    obtain ⟨d, hd⟩ := adj_loc h3 o
    obtain rfl := psi_cancel o _ (h2.symm.trans hd)
    rw [show dirTo 0 (dirVec d) = d by rw [← zero_add (dirVec d), dirTo_add], h2, vbPsi_dirVec]; rfl
  have hqL : ∀ z, (leader repaired (view σ i o) z = true) → hueB (view σ i o) Hue.isLe z = true := fun z h => by
    rwa [leader_e hY] at h
  have hother : ∀ a, main.other repaired (view σ i o) (.le b) ((others (view σ i o)).filter (leader repaired (view σ i o)))
      ((others (view σ i o)).filter (con (view σ i o))) = a →
      (∀ q, Vs σ i q → (hc σ q).isLe = true → ∃ j, Vs σ i j ∧ j ≠ q ∧ (σ.shape j).tail = none) →
      EDec σ i ⟨a.re.map enc, resolveMv (σ.shape i) o (toAct a).mv, a.halt⟩ := by
    intro a ha hw
    unfold main.other at ha
    simp only at ha
    split at ha
    · next h =>
      subst ha
      refine .up b hcc ?_
      rcases h with h | ⟨-, h⟩
      · left
        obtain ⟨x, y, hxy⟩ := List.length_eq_two.1 h
        rw [hxy] at hLm hLn
        obtain ⟨j, h1, h2, h3⟩ := (hLm x).1 (by simp)
        obtain ⟨k, h4, h5, h6⟩ := (hLm y).1 (by simp)
        refine ⟨j, k, ?_, h1, h4, h3, h6⟩
        rintro rfl
        have := psi_cancel o _ (h2.symm.trans h5)
        subst this
        simp at hLn
      · right
        intro j hj ht
        obtain ⟨z, hz⟩ := vs_loc hj o
        have := (hKm z).2 ⟨j, hj, hz, ht⟩
        rw [h] at this; cases this
    · subst ha
      exact .wait hil hw
  unfold main at ha
  simp only [Hue.isOrd, Bool.false_and, h0, hl0, show repaired.prose5 = true from rfl, Bool.true_and, Bool.not_true, Bool.false_or, Hue.isLe, Bool.and_true,
    Bool.false_eq_true, ite_false] at ha
  change (match (if (((others (view σ i o)).filter (leader repaired (view σ i o))).length == 1) = true
    then (others (view σ i o)).filter (con (view σ i o)) else []) with
    | q :: rest => if rest = [] ∧ leader repaired (view σ i o) q = true ∧ (True → hueB (view σ i o) Hue.isLe q = true) then
        (⟨some (.c b), .go q, false⟩ : LAct)
        else main.other repaired (view σ i o) (.le b) ((others (view σ i o)).filter (leader repaired (view σ i o)))
          ((others (view σ i o)).filter (con (view σ i o)))
    | [] => main.other repaired (view σ i o) (.le b) ((others (view σ i o)).filter (leader repaired (view σ i o)))
          ((others (view σ i o)).filter (con (view σ i o)))) = a at ha
  -- a second leader that is the only contracted particle in sight
  have hone : ∀ q, Vs σ i q → (hc σ q).isLe = true → (∀ j, Vs σ i j → (σ.shape j).tail = none → j = q) →
      ∃ z, (σ.shape q).head = (σ.shape i).head + vbPsi o z ∧ (others (view σ i o)).filter (con (view σ i o)) = [z] ∧
        (others (view σ i o)).filter (leader repaired (view σ i o)) = [z] := by
    intro q hq hql h
    obtain ⟨z, hz⟩ := vs_loc hq o
    have single : ∀ l : List Node, l.Nodup → (∀ x, x ∈ l ↔ x = z) → l = [z] := by
      intro l hl hx
      match l, hl, hx with
      | [], _, hx => exact absurd ((hx z).2 rfl) (by simp)
      | [x], _, hx => rw [(hx x).1 (by simp)]
      | x :: y :: l, hl, hx =>
        have h1 := (hx x).1 (by simp); have h2 := (hx y).1 (by simp)
        rw [h1, h2] at hl; simp at hl
    refine ⟨z, hz, single _ hKn fun x => ?_, single _ hLn fun x => ?_⟩
    · rw [hKm]
      constructor
      · rintro ⟨j, h1, h2, h3⟩
        rw [h j h1 h3] at h2; exact psi_cancel o _ (h2.symm.trans hz)
      · rintro rfl; exact ⟨q, hq, hz, le_con hY hql⟩
    · rw [hLm]
      constructor
      · rintro ⟨j, h1, h2, h3⟩
        rw [h j h1 (le_con hY h3)] at h2; exact psi_cancel o _ (h2.symm.trans hz)
      · rintro rfl; exact ⟨q, hq, hz, hql⟩
  by_cases hw : ∀ q, Vs σ i q → (hc σ q).isLe = true → ∃ j, Vs σ i j ∧ j ≠ q ∧ (σ.shape j).tail = none
  · split at ha
    · next q rest hq =>
      split at ha
      · next h =>
        exfalso
        obtain ⟨rfl, h1, -⟩ := h
        split at hq
        · have : q ∈ (others (view σ i o)).filter (leader repaired (view σ i o)) := by
            rw [List.mem_filter]
            exact ⟨(List.mem_filter.1 (by rw [hq]; simp : q ∈ (others (view σ i o)).filter (con (view σ i o)))).1, h1⟩
          obtain ⟨k, h2, h3, h4⟩ := (hLm q).1 this
          obtain ⟨j, h5, h6, h7⟩ := hw k h2 h4
          obtain ⟨z, hz⟩ := vs_loc h5 o
          have h8 := (hKm z).2 ⟨j, h5, hz, h7⟩
          rw [hq, List.mem_singleton] at h8
          subst h8
          exact h6 (hY.snd.inj _ _ (hz.trans h3.symm))
        · cases hq
      · exact hother a ha hw
    · exact hother a ha hw
  · push Not at hw
    obtain ⟨q, h1, h2, h3⟩ := hw
    have h3 : ∀ j, Vs σ i j → (σ.shape j).tail = none → j = q := fun j h4 h5 => by
      by_contra h6; exact h3 j h4 h6 h5
    obtain ⟨z, h4, h5, h6⟩ := hone q h1 h2 h3
    have h7 : leader repaired (view σ i o) z = true := (List.mem_filter.1 (by rw [h6]; simp :
      z ∈ (others (view σ i o)).filter (leader repaired (view σ i o)))).2
    rw [h5, h6] at ha
    simp only [List.length_singleton, beq_self_eq_true, ite_true, h7, hqL z h7, and_self, implies_true] at ha
    subst ha
    have := hdir z q h1 h4 (hA i q hil h2 h1.1.symm)
    change EDec σ i ⟨some (enc (.c b)), .expand ((σ.shape i).neighbour o (dirTo 0 z)), false⟩
    rw [this]
    exact .duel q b hcc h1 h2 h3

/-- The rule of a particle with its first colour. -/
theorem main_ord (ho : o.flip = false) (hcc : (hc σ i).isOrd = true) {a : LAct}
    (ha : main repaired (view σ i o) (hc σ i) = a) :
    EDec σ i ⟨a.re.map enc, resolveMv (σ.shape i) o (toAct a).mv, a.halt⟩ := by
  obtain ⟨b, hb⟩ : ∃ b, hc σ i = .c b := by cases hx : hc σ i <;> simp_all [Hue.isOrd]
  have hno : ∀ j, (hc σ j).isT = false := fun j => by
    rcases hY.col j with h1 | ⟨-, h1⟩ <;> cases hx : hc σ j <;> simp_all [Hue.isOrd, Hue.isLe, Hue.isT]
  have hh : ∀ {z h}, hue (view σ i o) z = some h → ∃ j, (σ.shape j).head = (σ.shape i).head + vbPsi o z ∧ h = hc σ j := by
    intro z h e
    simp only [hue, Option.map_eq_some_iff] at e
    obtain ⟨c, h1, rfl⟩ := e
    obtain ⟨j, h2, rfl⟩ := view_some hY.snd h1
    exact ⟨j, h2, rfl⟩
  have hT : ((nb (view σ i o) 0).filterMap (hue (view σ i o))).find? Hue.isT = none := by
    refine List.find?_eq_none.2 fun x hx hT => ?_
    obtain ⟨y, -, h2⟩ := List.mem_filterMap.1 hx
    obtain ⟨j, -, rfl⟩ := hh h2
    rw [hno j] at hT; cases hT
  have hl0 : leader repaired (view σ i o) 0 = false := by
    rw [← Bool.not_eq_true, leader_e hY, hueB_iff hY]
    rintro ⟨-, j, h1, h2⟩
    rw [vbPsi_zero, add_zero] at h1
    rw [hY.snd.inj _ _ h1, hb] at h2; cases h2
  have hall : ((others (view σ i o)).filter (leader repaired (view σ i o))).all (hueB (view σ i o) Hue.isLe) = true := by
    rw [List.all_eq_true]
    intro x hx
    rw [← leader_e hY]; exact (List.mem_filter.1 hx).2
  unfold main at ha
  dsimp only at ha
  rw [hall, hl0, hcc] at ha
  by_cases hel : elected (view σ i o) = true
  · obtain ⟨h1, h2⟩ := (elected_iff hY).1 hel
    rw [hel, hb] at ha
    subst ha
    exact .lead b h1 hb h2
  rw [Bool.not_eq_true] at hel
  rw [hel] at ha
  simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false] at ha
  have hnl : nl repaired (view σ i o) (hc σ i) = a := by
    rw [← ha]
    unfold main.other
    rw [hT, hl0, hb]
    rfl
  clear ha
  have hC : hc σ i ≠ .En := by rw [hb]; simp
  unfold nl at hnl
  have h0 : (view σ i o) 0 = some (cellOf σ i o i) := view_self hY.snd
  split at hnl
  · next h =>
    obtain ⟨-, h1, h2⟩ := h
    rw [con_self hY.snd, decide_eq_true_eq] at h1
    have hLF : ¬ LocFinal (contractedSet σ.shape) (σ.shape i).head := fun h => by
      have := (elected_iff hY (o := o)).2 ⟨h1, h⟩; rw [hel] at this; cases this
    rcases le_spec hY ho h1 hLF with ⟨h3, h4⟩ | ⟨d, h3, h4⟩
    · rw [h3] at hnl; subst hnl
      exact .rest h1 hcc hLF (Or.inl h4)
    · rw [h3] at hnl; subst hnl
      obtain ⟨⟨q, h5, h6⟩, h7⟩ := sf_target_mem h4
      have h8 : (σ.shape i).neighbour o (dirTo 0 (dirVec d)) = (σ.shape q).head := by
        rw [show dirTo 0 (dirVec d) = d by rw [← zero_add (dirVec d), dirTo_add], h5, vbPsi_dirVec]; rfl
      change EDec σ i ⟨none, .expand ((σ.shape i).neighbour o (dirTo 0 (dirVec d))), false⟩
      rw [h8]
      exact .go q h1 hcc (by rw [h5]; exact h4)
  · next h =>
    have hquiet : a = nop → EDec σ i ⟨a.re.map enc, resolveMv (σ.shape i) o (toAct a).mv, a.halt⟩ := by
      rintro rfl
      by_cases h1 : (σ.shape i).tail = none
      · have hLF : ¬ LocFinal (contractedSet σ.shape) (σ.shape i).head := fun h => by
          have := (elected_iff hY (o := o)).2 ⟨h1, h⟩; rw [hel] at this; cases this
        refine .rest h1 hcc hLF (Or.inr ?_)
        by_contra h2
        refine h ⟨hcc, by rw [con_self hY.snd, h1]; rfl, ?_⟩
        rw [List.any_eq_true]
        rintro ⟨x, -, h3⟩
        rw [leader_e hY, hueB_iff hY] at h3
        obtain ⟨-, j, -, h4⟩ := h3
        exact h2 ⟨j, h4⟩
      · exact .exp h1
    apply hquiet
    rw [h0] at hnl
    simp only [Option.bind_some, cellOf] at hnl
    cases ht : (σ.shape i).tail with
    | none =>
      rw [ht] at hnl
      simp only [Option.map_none] at hnl
      split at hnl
      · next x hx =>
        exfalso
        have h1 := List.find?_some hx
        rw [Bool.and_eq_true, leader_e hY, hueB_iff hY, beq_iff_eq] at h1
        obtain ⟨⟨h2, j, h3, h4⟩, h5⟩ := h1
        unfold tgt at h5
        rw [view_at hY.snd h2 h3] at h5
        simp [cellOf, le_con hY h4] at h5
      · exact hnl.symm
    | some y =>
      rw [ht] at hnl
      simp only [Option.map_some] at hnl
      split at hnl
      · exact hnl.symm
      · next t e =>
        rw [Option.some.injEq] at e
        have h1 : (σ.shape i).head + vbPsi o t = y := by
          have := List.find?_some e; exact of_decide_eq_true this
        have h2 := List.mem_of_find?_eq_some e
        obtain ⟨q, rfl⟩ := hY.tgt i y ht
        have h3 := view_at (i := i) hY.snd h2 h1.symm
        split at hnl
        · next hl =>
          rw [leader_e hY] at hl
          rw [ite_eq_left hl] at hnl; exact hnl.symm
        · next hl =>
          split at hnl
          · exact hnl.symm
          · split at hnl
            · have hqo : (hc σ q).isOrd = true := by
                rcases hY.col q with h4 | ⟨-, h4⟩
                · exact h4
                · refine absurd ?_ hl
                  rw [leader_e hY, hueB_iff hY]; exact ⟨h2, q, h1.symm, h4⟩
              unfold nlCore at hnl
              have : hue (view σ i o) t = some (hc σ q) := by unfold hue; rw [h3]; rfl
              rw [this] at hnl
              simp only at hnl
              rw [chk_ord _ (mem_hues _) hqo _ (mem_hues _) hcc _ (mem_summs _)] at hnl
              exact hnl.symm
            · exact hnl.symm
      · next e => cases e

/-- **What the repaired rule decides during the election.** -/
theorem young_dec (hA : ∀ x y, (hc σ x).isLe = true → (hc σ y).isLe = true → x ≠ y → lattice.Adj (σ.shape x).head (σ.shape y).head)
    {o : Fin n → LocalOrientation} (ho : (o i).flip = false) : EDec σ i (chosen (qtmc repaired) true o σ i) := by
  have h : chosen (qtmc repaired) true o σ i = ⟨(rule repaired (view σ i (o i))).re.map enc,
      resolveMv (σ.shape i) (o i) (toAct (rule repaired (view σ i (o i)))).mv, (rule repaired (view σ i (o i))).halt⟩ := rfl
  have h1 : rule repaired (view σ i (o i)) = main repaired (view σ i (o i)) (hc σ i) := by
    unfold rule; rw [view_self hY.snd]; rfl
  rw [h, h1]
  rcases hY.col i with h2 | ⟨-, h2⟩
  · exact main_ord hY ho h2 rfl
  · obtain ⟨b, hb⟩ : ∃ b, hc σ i = .le b := by cases hx : hc σ i <;> simp_all [Hue.isLe]
    rw [hb]; exact main_le hY hA hb rfl

end EDecs

end MobilityMatters.Survey.ConsensusAmoebots.Qtmc

namespace MobilityMatters.Survey.ConsensusAmoebots.Qtmc

open MobilityMatters MobilityMatters.Matter
open MobilityMatters.Assemble.Matter MobilityMatters.Assemble.Matter.Silbot
open Survey.LeaderElectionAmoebots.SilbotLesc
open scoped Classical

/-! ## The election phase as a sequence of steps -/

section Steps
variable {n : ℕ}

/-- The nodes of the contracted particles. -/
abbrev Cs (σ : CState (Fin n) 23) : Set Node := contractedSet σ.shape

/-- From `v` one reaches a contracted particle after `k` expansion targets. -/
inductive Lands (σ : CState (Fin n) 23) : Fin n → ℕ → Prop
  | root {v : Fin n} (h : (σ.shape v).tail = none) : Lands σ v 0
  | up {v q : Fin n} {k : ℕ} (h : (σ.shape v).tail = some (σ.shape q).head) (hq : Lands σ q k) : Lands σ v (k + 1)

/-- **The invariant of the election phase.** -/
structure Ph (w : MatterInstance) (σ : CState (Fin w.n) 23) : Prop where
  young : Young σ
  pos : ∀ i, (σ.shape i).head = (w.init i).head
  col : ∀ i, hc σ i = .c (w.colour i) ∨ hc σ i = .le (w.colour i)
  don : ∀ i, σ.done i = false
  clq : ∀ i, (hc σ i).isLe = true → Final (Cs σ)
  good : Good (Cs σ)
  lands : ∀ v, ∃ k, Lands σ v k

/-- **The end of the election**: all contracted particles are `cl,e`, and there are not exactly two. -/
def Over (σ : CState (Fin n) 23) : Prop :=
  (∀ i, (σ.shape i).tail = none → (hc σ i).isLe = true) ∧
    ¬ ∃ x y, x ≠ y ∧ ∀ j, (σ.shape j).tail = none ↔ j = x ∨ j = y

/-- The steps of the election phase. -/
inductive Stp (S : ℕ → CState (Fin n) 23) (t : ℕ) : Prop
  | same (h : ∀ j, (S (t + 1)).shape j = (S t).shape j ∧ (S (t + 1)).colour j = (S t).colour j)
  | lead (i : Fin n) (b : Bool) (hi : ((S t).shape i).tail = none) (hk : hc (S t) i = .c b) (hF : Final (Cs (S t)))
      (hs : ∀ j, (S (t + 1)).shape j = (S t).shape j) (hk' : hc (S (t + 1)) i = .le b)
      (ho : ∀ j, j ≠ i → (S (t + 1)).colour j = (S t).colour j)
  | go (i q : Fin n) (l : ℕ) (hl : l ≤ t) (hi : ((S t).shape i).tail = none) (hk : (hc (S t) i).isOrd = true)
      (hq : ((S t).shape q).head ∈ targets (Cs (S l)) ((S t).shape i).head)
      (hb : ((S t).shape q).tail ≠ some ((S t).shape i).head)
      (hs : (S (t + 1)).shape i = ⟨((S t).shape i).head, some ((S t).shape q).head⟩)
      (ho : ∀ j, j ≠ i → (S (t + 1)).shape j = (S t).shape j) (hk' : ∀ j, (S (t + 1)).colour j = (S t).colour j)
  | duel (i q : Fin n) (b : Bool) (hiq : i ≠ q) (hk : hc (S t) i = .le b) (hq : (hc (S t) q).isLe = true)
      (hC : ∀ j, ((S t).shape j).tail = none ↔ j = i ∨ j = q)
      (hs : (S (t + 1)).shape i = ⟨((S t).shape i).head, some ((S t).shape q).head⟩) (hk' : hc (S (t + 1)) i = .c b)
      (ho : ∀ j, j ≠ i → (S (t + 1)).shape j = (S t).shape j ∧ (S (t + 1)).colour j = (S t).colour j)

variable {S : ℕ → CState (Fin n) 23} {t : ℕ}

theorem Stp.head (h : Stp S t) (j : Fin n) : ((S (t + 1)).shape j).head = ((S t).shape j).head := by
  cases h with
  | same h => rw [(h j).1]
  | lead i b hi hk hF hs hk' ho => rw [hs]
  | go i q l hl hi hk hq hb hs ho hk' =>
    by_cases hj : j = i
    · rw [hj, hs]
    · rw [ho j hj]
  | duel i q b hiq hk hq hC hs hk' ho =>
    by_cases hj : j = i
    · rw [hj, hs]
    · rw [(ho j hj).1]

/-- Expanded particles stay as they are. -/
theorem Stp.tail (h : Stp S t) {j : Fin n} (hj : ((S t).shape j).tail ≠ none) : (S (t + 1)).shape j = (S t).shape j := by
  cases h with
  | same h => exact (h j).1
  | lead i b hi hk hF hs hk' ho => exact hs j
  | go i q l hl hi hk hq hb hs ho hk' => exact ho j fun e => hj (by rw [e]; exact hi)
  | duel i q b hiq hk hq hC hs hk' ho => exact (ho j fun e => hj ((hC j).2 (Or.inl e))).1

theorem mem_Cs {σ : CState (Fin n) 23} (hs : Sound σ) {j : Fin n} : (σ.shape j).head ∈ Cs σ ↔ (σ.shape j).tail = none := mem_C hs

theorem Stp.sub (h : Stp S t) : Cs (S (t + 1)) ⊆ Cs (S t) := by
  rintro x ⟨j, rfl, hj⟩
  refine ⟨j, (h.head j).symm, ?_⟩
  by_contra e
  have := h.tail e
  have hj : ((S (t + 1)).shape j).tail = none := hj
  rw [this] at hj; exact e hj

/-- After a duel the election is over. -/
theorem duel_over {i q : Fin n} (hiq : i ≠ q) (hq : (hc (S t) q).isLe = true)
    (hC : ∀ j, ((S t).shape j).tail = none ↔ j = i ∨ j = q)
    (hs : (S (t + 1)).shape i = ⟨((S t).shape i).head, some ((S t).shape q).head⟩)
    (ho : ∀ j, j ≠ i → (S (t + 1)).shape j = (S t).shape j ∧ (S (t + 1)).colour j = (S t).colour j) :
    (∀ j, ((S (t + 1)).shape j).tail = none ↔ j = q) ∧ Over (S (t + 1)) := by
  have h1 : ∀ j, ((S (t + 1)).shape j).tail = none ↔ j = q := by
    intro j
    by_cases hj : j = i
    · subst hj; rw [hs]; simp [hiq]
    · rw [(ho j hj).1, hC]; simp [hj]
  refine ⟨h1, fun j hj => ?_, ?_⟩
  · rw [(h1 j).1 hj]; unfold hc; rw [(ho q hiq.symm).2]; exact hq
  · rintro ⟨x, y, hxy, h2⟩
    exact hxy (((h1 x).1 ((h2 x).2 (Or.inl rfl))).trans ((h1 y).1 ((h2 y).2 (Or.inr rfl))).symm)

/-- A `cl,e` particle stays so as long as the election is not over. -/
theorem Stp.le (h : Stp S t) (hR : ¬ Over (S (t + 1))) {j : Fin n} (hj : (hc (S t) j).isLe = true) :
    (S (t + 1)).colour j = (S t).colour j := by
  cases h with
  | same h => exact (h j).2
  | lead i b hi hk hF hs hk' ho => exact ho j fun e => by rw [e, hk] at hj; cases hj
  | go i q l hl hi hk hq hb hs ho hk' => exact hk' j
  | duel i q b hiq hk hq hC hs hk' ho => exact absurd (duel_over hiq hq hC hs ho).2 hR

theorem final_sub {A B : Set Node} (h : Final A) (hs : B ⊆ A) (hB : B.Nonempty) : Final B :=
  ⟨hB, fun x hx y hy => h.2 x (hs hx) y (hs hy)⟩

/-- A set of contracted particles in which a member sees a clique is a clique. -/
theorem final_of_loc {C : Set Node} (hC : Good C) {p : Node} (hp : p ∈ C) (h : LocFinal C p) : Final C := by
  by_contra hF
  exact ex_not_locFinal hC.2.2.1 hF hp h

/-- Two steps of the chain of targets: the argument of [DAngelo2020Silent] P2 (`sf_step`) for the target. -/
theorem next_target {C : ℕ → Set Node} {T : Node → Option Node} (hC : StaleTrace C T) {t s : ℕ}
    (IH : ∀ k ≤ t, Good (C k)) (hst : s ≤ t) {p q : Node} (hpt : p ∈ C t) (hq : q ∈ targets (C s) p) (hqt : q ∉ C t)
    (hTq : T q ≠ some p) : ∃ z ∈ C t, z ≠ p ∧ T q = some z := by
  obtain ⟨-, -, hconn, -⟩ := IH t le_rfl
  have hsub : C t ⊆ C s := sf_anti hC hst
  obtain ⟨hqs, hpq⟩ := sf_target_mem hq
  by_cases hN : ∃ y ∈ C t, lattice.Adj p y
  · obtain ⟨y1, hy1, hpy1⟩ := hN
    obtain ⟨k, z, sq, -, hk2, hsq, -, hTqz, hz, -⟩ := sf_removed hC hst hqs hqt
    have hzp : z ≠ p := fun h' => hTq (by rw [hTqz, h'])
    have hsq' : C t ⊆ C sq := sf_anti hC (by omega)
    obtain ⟨-, hqz⟩ := sf_target_mem hz
    have hzpadj : lattice.Adj z p := by
      rcases sf_arc hz ((vb_mem_N1 _ _ _).2 ⟨hsq' hpt, hpq.symm⟩) with h' | h'
      · exact absurd h'.symm hzp
      · exact h'
    have hyz : y1 = z := by
      have hqy : lattice.Adj q y1 := by
        rcases sf_arc hq ((vb_mem_N1 _ _ _).2 ⟨hsub hy1, hpy1⟩) with h' | h'
        · exact (hqt (by rw [← h']; exact hy1)).elim
        · exact h'
      rcases sf_arc hz ((vb_mem_N1 _ _ _).2 ⟨hsq' hy1, hqy⟩) with h' | h'
      · exact h'
      · exact (sf_no_k4 hpq hzpadj.symm hqz hpy1 hqy h').elim
    exact ⟨z, by rw [← hyz]; exact hy1, hzp, hTqz⟩
  · exact (sf_no_last hC IH hst (sf_singleton hconn hpt fun y hy hpy => hN ⟨y, hy, hpy⟩) hq hTq).elim

/-- The targets at the end of a stretch of the run. -/
noncomputable def Tg (σ : CState (Fin n) 23) (x : Node) : Option Node :=
  if h : ∃ i, (σ.shape i).head = x then (σ.shape h.choose).tail else none

theorem Tg_eq {σ : CState (Fin n) 23} (hs : Sound σ) (i : Fin n) : Tg σ (σ.shape i).head = (σ.shape i).tail := by
  have h : ∃ j, (σ.shape j).head = (σ.shape i).head := ⟨i, rfl⟩
  unfold Tg
  rw [dite_eq_left h, hs.inj _ _ h.choose_spec]

/-- **The contracted particles form a trace of stale leader election decisions** until a duel. -/
theorem stale {m : ℕ} (hS : ∀ s ≤ m, Sound (S s)) (hst : ∀ s < m, Stp S s)
    (hnd : ∀ s < m, (∃ i q l, l ≤ s ∧ ((S s).shape i).tail = none ∧ ((S s).shape q).head ∈ targets (Cs (S l)) ((S s).shape i).head ∧
      ((S s).shape q).tail ≠ some ((S s).shape i).head ∧
      (S (s + 1)).shape i = ⟨((S s).shape i).head, some ((S s).shape q).head⟩ ∧
      ∀ j, j ≠ i → (S (s + 1)).shape j = (S s).shape j) ∨ ∀ j, (S (s + 1)).shape j = (S s).shape j) :
    StaleTrace (fun a => Cs (S (min a m))) (Tg (S m)) := by
  have hhd : ∀ s k, s + k ≤ m → ∀ j, ((S (s + k)).shape j).head = ((S s).shape j).head := by
    intro s k
    induction k with
    | zero => exact fun _ _ => rfl
    | succ k ih => exact fun h j => ((hst (s + k) (by omega)).head j).trans (ih (by omega) j)
  have htl : ∀ s k, s + k ≤ m → ∀ j, ((S s).shape j).tail ≠ none → (S (s + k)).shape j = (S s).shape j := by
    intro s k
    induction k with
    | zero => exact fun _ _ _ => rfl
    | succ k ih =>
      intro h j hj
      have h1 := ih (by omega) j hj
      exact ((hst (s + k) (by omega)).tail (by rw [h1]; exact hj)).trans h1
  intro a
  beta_reduce
  rcases Nat.lt_or_ge a m with ha | ha
  · rw [Nat.min_eq_left (show a + 1 ≤ m from ha), Nat.min_eq_left ha.le]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show a + 1 ≤ m from ha)
    obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le ha.le
    rcases hnd a ha with ⟨i, q, l, h1, h2, h3, h4, h5, h6⟩ | h
    · refine Or.inr ⟨((S a).shape i).head, ((S a).shape q).head, l, h1, (mem_Cs (hS a ha.le)).2 h2, ?_, ?_,
        by rw [Nat.min_eq_left (by omega)]; exact h3, ?_⟩
      · ext x
        constructor
        · rintro ⟨j, rfl, hj⟩
          have hj : ((S (a + 1)).shape j).tail = none := hj
          have hji : j ≠ i := by rintro rfl; rw [h5] at hj; cases hj
          rw [h6 j hji] at hj ⊢
          exact ⟨⟨j, rfl, hj⟩, fun e => hji ((hS a ha.le).inj _ _ e)⟩
        · rintro ⟨⟨j, rfl, hj⟩, hne⟩
          have hji : j ≠ i := by rintro rfl; exact hne rfl
          exact ⟨j, by rw [h6 j hji], by rw [h6 j hji]; exact hj⟩
      · have e1 : ((S a).shape i).head = ((S m).shape i).head := by rw [hk', hhd a k' (by omega)]
        rw [e1, Tg_eq (hS m le_rfl)]
        have := htl (a + 1) k (by omega) i (by rw [h5]; simp)
        rw [← hk] at this
        rw [this, h5]
      · rintro ⟨h7, h8⟩
        rw [mem_Cs (hS a ha.le)] at h7
        have e1 : ((S a).shape q).head = ((S m).shape q).head := by rw [hk', hhd a k' (by omega)]
        rw [e1, Tg_eq (hS m le_rfl)] at h8
        have := htl a k' (by omega) q h7
        rw [← hk'] at this
        rw [this] at h8
        exact h4 h8
    · left
      ext x
      constructor
      · rintro ⟨j, h1, h2⟩; rw [h] at h1 h2; exact ⟨j, h1, h2⟩
      · rintro ⟨j, h1, h2⟩; exact ⟨j, by rw [h]; exact h1, by rw [h]; exact h2⟩
  · left
    rw [Nat.min_eq_right (by omega), Nat.min_eq_right ha]

end Steps

section Inv
variable {w : MatterInstance} {S : ℕ → CState (Fin w.n) 23} {t : ℕ}

/-- **The invariant is kept** until the election is over, and at its end. -/
theorem ph_step (hP : ∀ s ≤ t, Ph w (S s)) (hst : ∀ s ≤ t, Stp S s) (hR : ∀ s ≤ t, ¬ Over (S s))
    (hd : ∀ i, (S (t + 1)).done i = (S t).done i) : Ph w (S (t + 1)) := by
  have hPt := hP t le_rfl
  have hs := hst t le_rfl
  have hY := hPt.young
  have hpos : ∀ i, ((S (t + 1)).shape i).head = (w.init i).head := fun i => (hs.head i).trans (hPt.pos i)
  have hinj : ∀ i j, ((S (t + 1)).shape i).head = ((S (t + 1)).shape j).head → i = j := fun i j e =>
    hY.snd.inj i j (by rwa [hs.head, hs.head] at e)
  have hdon : ∀ i, (S (t + 1)).done i = false := fun i => (hd i).trans (hPt.don i)
  -- a step that keeps the shapes
  have hkeep : (∀ j, (S (t + 1)).shape j = (S t).shape j) →
      (∀ i, hc (S (t + 1)) i = .c (w.colour i) ∨ (((S t).shape i).tail = none ∧ hc (S (t + 1)) i = .le (w.colour i))) →
      ((∃ i, (hc (S (t + 1)) i).isLe = true) → Final (Cs (S t))) → Ph w (S (t + 1)) := by
    intro h1 h2 h3
    have hC : (S (t + 1)).shape = (S t).shape := funext h1
    have hL : ∀ v k, Lands (S t) v k → Lands (S (t + 1)) v k := by
      intro v k h
      induction h with
      | root h => exact .root (by rw [h1]; exact h)
      | up h _ ih => exact .up (by rw [h1, h1]; exact h) ih
    refine ⟨⟨⟨hinj, fun i y h => ?_⟩, fun i y h => ?_, fun i => ?_⟩, hpos, fun i => (h2 i).imp id And.right, hdon, fun i h => ?_, ?_,
      fun v => ?_⟩
    · rw [h1] at h ⊢; exact hY.snd.adj i y h
    · rw [h1] at h; obtain ⟨q, hq⟩ := hY.tgt i y h; exact ⟨q, by rw [h1]; exact hq⟩
    · rw [h1]
      rcases h2 i with h | ⟨h, h'⟩
      · left; rw [h]; rfl
      · right; exact ⟨h, by rw [h']; rfl⟩
    · unfold Cs; rw [hC]; exact h3 ⟨i, h⟩
    · unfold Cs; rw [hC]; exact hPt.good
    · obtain ⟨k, hk⟩ := hPt.lands v; exact ⟨k, hL v k hk⟩
  -- a step in which `i` expands toward `q`
  have hexp : ∀ i q, ((S t).shape i).tail = none → lattice.Adj ((S t).shape i).head ((S t).shape q).head →
      (S (t + 1)).shape i = ⟨((S t).shape i).head, some ((S t).shape q).head⟩ →
      (∀ j, j ≠ i → (S (t + 1)).shape j = (S t).shape j) → hc (S (t + 1)) i = .c (w.colour i) →
      (∀ j, j ≠ i → (S (t + 1)).colour j = (S t).colour j) →
      (((S t).shape q).tail = none ∨ ∃ z, z ≠ i ∧ ((S t).shape z).tail = none ∧ ((S t).shape q).tail = some ((S t).shape z).head) →
      Good (Cs (S (t + 1))) → Ph w (S (t + 1)) := by
    intro i q hi ha h1 h2 h3 h4 h5 h6
    have hqi : q ≠ i := by rintro rfl; exact ha.ne rfl
    have hh := hs.head
    have hLq : ∃ k, Lands (S (t + 1)) q k := by
      rcases h5 with h5 | ⟨z, h5, h7, h8⟩
      · exact ⟨0, .root (by rw [h2 q hqi]; exact h5)⟩
      · exact ⟨1, .up (q := z) (by rw [h2 q hqi, hh]; exact h8) (.root (by rw [h2 z h5]; exact h7))⟩
    have hL : ∀ v k, Lands (S t) v k → ∃ k', Lands (S (t + 1)) v k' := by
      intro v k h
      induction h with
      | @root v h =>
        by_cases hv : v = i
        · subst hv
          obtain ⟨k, hk⟩ := hLq
          exact ⟨k + 1, .up (q := q) (by rw [h1, hh]) hk⟩
        · exact ⟨0, .root (by rw [h2 v hv]; exact h)⟩
      | @up v q' k h _ ih =>
        obtain ⟨k', hk'⟩ := ih
        have hv : v ≠ i := by rintro rfl; rw [hi] at h; cases h
        exact ⟨k' + 1, .up (q := q') (by rw [h2 v hv, hh]; exact h) hk'⟩
    have hc' : ∀ j, j ≠ i → hc (S (t + 1)) j = hc (S t) j := fun j hj => by unfold hc; rw [h4 j hj]
    refine ⟨⟨⟨hinj, fun j y h => ?_⟩, fun j y h => ?_, fun j => ?_⟩, hpos, fun j => ?_, hdon, fun j h => ?_, h6,
      fun v => ?_⟩
    · by_cases hj : j = i
      · subst hj; rw [h1] at h ⊢; cases h; exact ha
      · rw [h2 j hj] at h ⊢; exact hY.snd.adj j y h
    · by_cases hj : j = i
      · subst hj; rw [h1] at h; cases h; exact ⟨q, hh q⟩
      · rw [h2 j hj] at h; obtain ⟨q', hq⟩ := hY.tgt j y h; exact ⟨q', (hh q').trans hq⟩
    · by_cases hj : j = i
      · subst hj; left; rw [h3]; rfl
      · rw [h2 j hj, hc' j hj]; exact hY.col j
    · by_cases hj : j = i
      · subst hj; exact Or.inl h3
      · rw [hc' j hj]; exact hPt.col j
    · by_cases hj : j = i
      · subst hj; rw [h3] at h; cases h
      · rw [hc' j hj] at h
        exact final_sub (hPt.clq j h) hs.sub h6.2.1
    · obtain ⟨k, hk⟩ := hPt.lands v; exact hL v k hk
  have hle : ∀ i, (hc (S t) i).isLe = true → ((S t).shape i).tail = none := fun i h => le_con hY h
  have hcol : ∀ i, hc (S t) i = .c (w.colour i) ∨ (((S t).shape i).tail = none ∧ hc (S t) i = .le (w.colour i)) := fun i =>
    (hPt.col i).imp id fun h => ⟨hle i (by rw [h]; rfl), h⟩
  cases hcs : hs with
  | same h =>
    have h' : ∀ i, hc (S (t + 1)) i = hc (S t) i := fun i => by unfold hc; rw [(h i).2]
    refine hkeep (fun j => (h j).1) (fun i => by rw [h']; exact hcol i) ?_
    rintro ⟨i, hi⟩; rw [h'] at hi; exact hPt.clq i hi
  | lead i b hi hk hF hs hk' ho =>
    refine hkeep hs (fun j => ?_) fun _ => hF
    by_cases hj : j = i
    · subst hj
      right
      refine ⟨hi, ?_⟩
      rw [hk']
      rcases hPt.col j with h | h <;> rw [hk] at h <;> cases h; rfl
    · unfold hc; rw [ho j hj]; exact hcol j
  | duel i q b hiq hk hq hC hs' hk' ho =>
    have hi := hle i (by rw [hk]; rfl)
    have hqc := hle q hq
    have hF := hPt.clq q hq
    have h1 := (duel_over hiq hq hC hs' ho).1
    have hS : Cs (S (t + 1)) = {((S t).shape q).head} := by
      ext x
      rw [Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, rfl, hj⟩; rw [(h1 j).1 hj, hs.head]
      · rintro rfl; exact ⟨q, hs.head q, (h1 q).2 rfl⟩
    refine hexp i q hi (hF.2 _ ((mem_Cs hY.snd).2 hi) _ ((mem_Cs hY.snd).2 hqc) fun e => hiq (hY.snd.inj _ _ e)) hs'
      (fun j hj => (ho j hj).1) ?_ (fun j hj => (ho j hj).2) (Or.inl hqc) ?_
    · rw [hk']
      rcases hPt.col i with h | h <;> rw [hk] at h <;> cases h; rfl
    · -- the last step of LESC that leaves one node keeps the shape simply connected
      have hN : ∀ y ∈ Cs (S t), lattice.Adj ((S t).shape i).head y → y = ((S t).shape q).head ∨ lattice.Adj ((S t).shape q).head y := by
        rintro y ⟨j, rfl, hj⟩ ha
        rcases (hC j).1 hj with rfl | rfl
        · exact absurd rfl ha.ne
        · exact Or.inl rfl
      have hrem : Cs (S (t + 1)) = Cs (S t) \ {((S t).shape i).head} := by
        rw [hS]
        ext x
        rw [Set.mem_singleton_iff]
        constructor
        · rintro rfl; exact ⟨(mem_Cs hY.snd).2 hqc, fun e => hiq (hY.snd.inj _ _ e).symm⟩
        · rintro ⟨⟨j, rfl, hj⟩, h⟩
          rcases (hC j).1 hj with rfl | rfl
          · exact absurd rfl h
          · rfl
      obtain ⟨d, hd⟩ := hF.2 _ ((mem_Cs hY.snd).2 hi) _ ((mem_Cs hY.snd).2 hqc) fun e => hiq (hY.snd.inj _ _ e)
      have hho : ((S t).shape i).head + dirVec (d + 3) ∉ Cs (S t) := by
        rintro ⟨j, h2, hj⟩
        rcases (hC j).1 hj with rfl | rfl
        · exact sf_dir_ne_zero _ (left_eq_add.1 h2)
        · exact sf_dir_opp_ne d (add_left_cancel (h2.symm.trans hd))
      rw [hrem]
      refine ⟨hPt.good.1.subset fun y hy => hy.1, ?_, sf_conn_remove hPt.good.2.2.1 ((mem_Cs hY.snd).2 hqc)
        (fun e => hiq (hY.snd.inj _ _ e).symm) hN, sf_holes_remove hPt.good.2.2.2 ⟨d + 3, rfl⟩ hho⟩
      rw [← hrem, hS]; exact ⟨_, rfl⟩
  | go i q l hl hi hk hq hb hs' ho hk' =>
    have hnd : ∀ s < t + 1, (∃ i q l, l ≤ s ∧ ((S s).shape i).tail = none ∧
        ((S s).shape q).head ∈ targets (Cs (S l)) ((S s).shape i).head ∧ ((S s).shape q).tail ≠ some ((S s).shape i).head ∧
        (S (s + 1)).shape i = ⟨((S s).shape i).head, some ((S s).shape q).head⟩ ∧
        ∀ j, j ≠ i → (S (s + 1)).shape j = (S s).shape j) ∨ ∀ j, (S (s + 1)).shape j = (S s).shape j := by
      intro s hs2
      rcases Nat.lt_or_ge s t with hlt | hge
      · cases hst s hlt.le with
        | same h => exact Or.inr fun j => (h j).1
        | lead i b hi hk hF hs hk' ho => exact Or.inr hs
        | go i q l hl hi hk hq hb hs ho hk' => exact Or.inl ⟨i, q, l, hl, hi, hq, hb, hs, ho⟩
        | duel i q b hiq hk hq hC hs hk' ho => exact absurd (duel_over hiq hq hC hs ho).2 (hR (s + 1) hlt)
      · obtain rfl : s = t := by omega
        exact Or.inl ⟨i, q, l, hl, hi, hq, hb, hs', ho⟩
    have ha := (sf_target_mem hq).2
    have hSnd : Sound (S (t + 1)) := by
      refine ⟨hinj, fun j y h => ?_⟩
      by_cases hj : j = i
      · subst hj; rw [hs'] at h ⊢; cases h; exact ha
      · rw [ho j hj] at h ⊢; exact hY.snd.adj j y h
    have hG0 : Good (Cs (S 0)) := (hP 0 (Nat.zero_le _)).good
    refine hexp i q hi ha hs' ho ?_ (fun j _ => hk' j) ?_ ?_
    · unfold hc; rw [hk' i]
      rcases hPt.col i with h | h
      · exact h
      · rw [h] at hk; cases hk
    · by_cases hqc : ((S t).shape q).tail = none
      · exact Or.inl hqc
      right
      have hT := stale (m := t) (fun s hs => (hP s hs).young.snd) (fun s hs => hst s hs.le) fun s hs => hnd s (by omega)
      obtain ⟨z, h1, h2, h3⟩ := next_target hT (t := t) (s := l) (p := ((S t).shape i).head) (q := ((S t).shape q).head)
        (fun k hk => by rw [Nat.min_eq_left hk]; exact (hP k hk).good) hl
        (by rw [Nat.min_self]; exact (mem_Cs hY.snd).2 hi)
        (by rw [Nat.min_eq_left hl]; exact hq)
        (by rw [Nat.min_self, mem_Cs hY.snd]; exact hqc)
        (by rw [Tg_eq hY.snd]; exact hb)
      rw [Nat.min_self] at h1
      obtain ⟨j, rfl, hj⟩ := h1
      rw [Tg_eq hY.snd] at h3
      exact ⟨j, fun e => h2 (by rw [e]), hj, h3⟩
    · have hT := stale (m := t + 1) (fun s hs => by
        rcases Nat.lt_or_ge s (t + 1) with h | h
        · exact (hP s (by omega)).young.snd
        · obtain rfl : s = t + 1 := by omega
          exact hSnd) (fun s hs => hst s (by omega)) hnd
      have := stale_safe (by simpa using hG0) hT (t + 1)
      simpa using this

end Inv

end MobilityMatters.Survey.ConsensusAmoebots.Qtmc

namespace MobilityMatters.Survey.ConsensusAmoebots.Qtmc

open MobilityMatters MobilityMatters.Matter
open MobilityMatters.Assemble.Matter MobilityMatters.Assemble.Matter.Silbot
open Survey.LeaderElectionAmoebots.SilbotLesc
open scoped Classical

/-! ## The election trees -/

section Chain
variable {n : ℕ} {σ : CState (Fin n) 23}

theorem Lands.uniq (hs : Sound σ) {v : Fin n} {k k' : ℕ} (h : Lands σ v k) (h' : Lands σ v k') : k = k' := by
  induction h generalizing k' with
  | root h =>
    cases h' with
    | root => rfl
    | up h1 => rw [h] at h1; cases h1
  | @up v q k h _ ih =>
    cases h' with
    | root h1 => rw [h] at h1; cases h1
    | @up _ q' k' h1 h2 =>
      rw [h, Option.some.injEq] at h1
      obtain rfl := hs.inj _ _ h1
      rw [ih h2]

theorem Lands.lower {v : Fin n} {k : ℕ} (h : Lands σ v k) : ∀ j ≤ k, ∃ u, Lands σ u j := by
  induction h with
  | root h => intro j hj; rw [Nat.le_zero.1 hj]; exact ⟨_, .root h⟩
  | @up v q k h hq ih =>
    intro j hj
    rcases Nat.le_succ_iff.1 hj with hj | rfl
    · exact ih j hj
    · exact ⟨v, .up h hq⟩

theorem Lands.le (hs : Sound σ) {v : Fin n} {k : ℕ} (h : Lands σ v k) : k ≤ n := by
  choose f hf using fun j : Fin (k + 1) => h.lower j.val (by omega)
  have hi : Function.Injective f := fun a b e => Fin.ext ((hf a).uniq hs (by rw [e]; exact hf b))
  have := Fintype.card_le_of_injective f hi
  simp only [Fintype.card_fin] at this
  omega

theorem geo5 : ∀ d e g : ZMod 6, dirVec d + dirVec g = dirVec e →
    (d - e).val < (d + 3 - g).val ∨ (d + 3 - g).val < (d - e).val := by decide

theorem opp0 : ∀ d : ZMod 6, dirVec d + dirVec (d + 3) = 0 := by decide

/-- `v` is nearer to `a` than to `b`, by the rule of p. 18. -/
def Nearer (a b v : Node) : Prop := (dirTo a b - dirTo a v).val < (dirTo b a - dirTo b v).val

theorem nearer_or {a b v : Node} (h1 : lattice.Adj a b) (h2 : lattice.Adj a v) (h3 : lattice.Adj b v) :
    Nearer a b v ∨ Nearer b a v := by
  obtain ⟨d, rfl⟩ := h1; obtain ⟨e, rfl⟩ := h2; obtain ⟨g, hg⟩ := h3
  unfold Nearer
  have e1 : dirTo (a + dirVec d) a = d + 3 := by
    have := dirTo_add (a + dirVec d) (d + 3)
    rwa [add_assoc, opp0 d, add_zero] at this
  have e2 : dirTo (a + dirVec d) (a + dirVec e) = g := by rw [hg, dirTo_add]
  rw [e1, e2, dirTo_add, dirTo_add]
  rw [add_assoc] at hg
  exact geo5 d e g (add_left_cancel hg).symm

end Chain

section Build
variable {w : MatterInstance} {σ : CState (Fin w.n) 23}

theorem filterMap_filter {α β : Type} (h : β → α) (g : α → Option β) (p : α → Bool) (L : List α)
    (h1 : ∀ y, p y = true → ∃ q, g y = some q ∧ h q = y) (h2 : ∀ y, p y = false → g y = none) :
    (L.filterMap g).map h = L.filter p := by
  induction L with
  | nil => rfl
  | cons y L ih =>
    cases hp : p y with
    | true =>
      obtain ⟨q, h3, h4⟩ := h1 y hp
      rw [List.filterMap_cons_some h3, List.map_cons, ih, h4, List.filter_cons_of_pos hp]
    | false => rw [List.filterMap_cons_none (h2 y hp), ih, List.filter_cons_of_neg (by rw [hp]; simp)]

/-- One leader or three. -/
theorem three_roots (hP : Ph w σ) (hR : Over σ) : ∃ (top : Fin w.n) (tri : Bool) (nx : Fin w.n → Fin w.n),
    (∀ y, (σ.shape y).tail = none ↔ y = top ∨ (tri = true ∧ (y = nx top ∨ y = nx (nx top)))) ∧
      (tri = true → nx (nx (nx top)) = top ∧ nx top ≠ top ∧ nx (nx top) ≠ top ∧ nx (nx top) ≠ nx top) := by
  have hs := hP.young.snd
  obtain ⟨_, a, -, ha⟩ := hP.good.2.1
  have ha : (σ.shape a).tail = none := ha
  by_cases h1 : ∀ y, (σ.shape y).tail = none → y = a
  · exact ⟨a, false, id, fun y => ⟨fun h => Or.inl (h1 y h), by rintro (rfl | ⟨h, -⟩); exacts [ha, by cases h]⟩, by simp⟩
  push Not at h1
  obtain ⟨b, hb, hba⟩ := h1
  have h2 : ∃ c, (σ.shape c).tail = none ∧ c ≠ a ∧ c ≠ b := by
    by_contra h2
    push Not at h2
    refine hR.2 ⟨a, b, hba.symm, fun j => ⟨fun h => ?_, ?_⟩⟩
    · by_cases hj : j = a
      · exact Or.inl hj
      · exact Or.inr (h2 j h hj)
    · rintro (rfl | rfl) <;> assumption
  obtain ⟨c, hc, hca, hcb⟩ := h2
  have hF := hP.clq a (hR.1 a ha)
  have hadj : ∀ x y, (σ.shape x).tail = none → (σ.shape y).tail = none → x ≠ y → lattice.Adj (σ.shape x).head (σ.shape y).head :=
    fun x y hx hy hxy => hF.2 _ ((mem_Cs hs).2 hx) _ ((mem_Cs hs).2 hy) fun e => hxy (hs.inj _ _ e)
  refine ⟨a, true, fun x => if x = a then b else if x = b then c else a, fun y => ?_, fun _ => ?_⟩
  · simp only [ite_true, hba, ite_false, true_and]
    constructor
    · intro hy
      by_contra h
      push Not at h
      exact no_three (hadj y a hy ha h.1) (hadj y b hy hb h.2.1) (hadj y c hy hc h.2.2) (hadj a b ha hb hba.symm)
        (hadj a c ha hc hca.symm) (hadj b c hb hc hcb.symm)
    · rintro (rfl | rfl | rfl) <;> assumption
  · simp only [ite_true, hba, hca, hcb, ite_false]
    exact ⟨trivial, hba, hca, hcb⟩

/-- **The forest at the end of the election.** -/
theorem build (hP : Ph w σ) (hR : Over σ) (hpend : ∀ i p, σ.pending i = some p → p = ⟨none, .stay, false⟩ ∨
      ((∀ j, (σ.shape j).tail = none ↔ j = i) ∧ ∃ q a, (σ.shape q).tail = some (σ.shape i).head ∧
        p = ⟨Option.map enc a, .expand (σ.shape q).head, false⟩)) :
    ∃ G, Ready w G σ ∧ ∀ v, G.depth v ≤ w.n := by
  have hY := hP.young
  have hs := hY.snd
  have hadj : ∀ x y, (σ.shape x).tail = none → (σ.shape y).tail = none → x ≠ y → lattice.Adj (σ.shape x).head (σ.shape y).head :=
    fun x y hx hy hxy => (hP.clq x (hR.1 x hx)).2 _ ((mem_Cs hs).2 hx) _ ((mem_Cs hs).2 hy) fun e => hxy (hs.inj _ _ e)
  -- the father of an expanded particle
  have hfa : ∀ v, (σ.shape v).tail ≠ none → ∃ f, lattice.Adj (σ.shape v).head (σ.shape f).head ∧
      ((((σ.shape f).tail = none ∧ ∃ q, (σ.shape q).tail = none ∧ (σ.shape v).tail = some (σ.shape q).head) ∧
          ∀ x, (σ.shape x).tail = none → f ≠ x → lattice.Adj (σ.shape v).head (σ.shape x).head →
            Nearer (σ.shape f).head (σ.shape x).head (σ.shape v).head) ∨
        ((σ.shape f).tail ≠ none ∧ (σ.shape v).tail = some (σ.shape f).head)) := by
    intro v hv
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hv
    obtain ⟨q, rfl⟩ := hY.tgt v y hy
    have hvq : lattice.Adj (σ.shape v).head (σ.shape q).head := hs.adj v _ hy
    by_cases hq : (σ.shape q).tail = none
    · by_cases hn : ∀ x, (σ.shape x).tail = none → q ≠ x → lattice.Adj (σ.shape v).head (σ.shape x).head →
          Nearer (σ.shape q).head (σ.shape x).head (σ.shape v).head
      · exact ⟨q, hvq, Or.inl ⟨⟨hq, q, hq, hy⟩, hn⟩⟩
      · push Not at hn
        obtain ⟨x, h1, h2, h3, h4⟩ := hn
        refine ⟨x, h3, Or.inl ⟨⟨h1, q, hq, hy⟩, fun z h5 h6 h7 => ?_⟩⟩
        by_cases hz : z = q
        · subst hz
          exact (nearer_or (hadj z x hq h1 h2) hvq.symm h3.symm).resolve_left h4
        · exact (no_three hvq h3 h7 (hadj q x hq h1 h2) (hadj q z hq h5 (Ne.symm hz)) (hadj x z h1 h5 h6)).elim
    · exact ⟨q, hvq, Or.inr ⟨hq, hy⟩⟩
  choose fa hfa using hfa
  let par : Fin w.n → Option (Fin w.n) := fun v => if h : (σ.shape v).tail ≠ none then some (fa v h) else none
  have hpar0 : ∀ v, par v = none ↔ (σ.shape v).tail = none := by
    intro v
    change (if h : (σ.shape v).tail ≠ none then some (fa v h) else none) = none ↔ _
    split
    · next h => simp [h]
    · next h => simp only [true_iff]; exact not_not.1 h
  have hpar : ∀ v f, par v = some f → ∃ h : (σ.shape v).tail ≠ none, f = fa v h := by
    intro v f h
    change (if h : (σ.shape v).tail ≠ none then some (fa v h) else none) = some f at h
    split at h
    · next h1 => exact ⟨h1, (Option.some.inj h).symm⟩
    · cases h
  have hafa : ∀ v f, par v = some f → lattice.Adj (σ.shape v).head (σ.shape f).head := by
    intro v f h; obtain ⟨h1, rfl⟩ := hpar v f h; exact (hfa v h1).1
  choose dep hdep using hP.lands
  have hd0 : ∀ v, (σ.shape v).tail = none → dep v = 0 := fun v h => (hdep v).uniq hs (.root h)
  have hdlt : ∀ f q, par q = some f → dep q = dep f + 1 := by
    intro f q h
    obtain ⟨h1, rfl⟩ := hpar q f h
    rcases (hfa q h1).2 with ⟨⟨h2, z, h3, h4⟩, -⟩ | ⟨h2, h3⟩
    · rw [hd0 _ h2]; exact (hdep q).uniq hs (.up h4 (.root h3))
    · exact (hdep q).uniq hs (.up h3 (hdep _))
  let bs : Fin w.n → ZMod 6 := fun v => match par v with | some f => dirTo (σ.shape v).head (σ.shape f).head | none => 0
  let g : Fin w.n → Node → Option (Fin w.n) := fun v y =>
    if h : ∃ q, (σ.shape q).head = y ∧ par q = some v then some h.choose else none
  have hg : ∀ v y q, g v y = some q ↔ (σ.shape q).head = y ∧ par q = some v := by
    intro v y q
    change (if h : ∃ q, (σ.shape q).head = y ∧ par q = some v then some h.choose else none) = some q ↔ _
    split
    · next h =>
      have h1 := h.choose_spec
      rw [Option.some.injEq]
      constructor
      · rintro rfl; exact h1
      · rintro ⟨h2, -⟩; exact hs.inj _ _ (h1.1.trans h2.symm)
    · next h => simp only [reduceCtorEq, false_iff]; exact fun h1 => h ⟨q, h1⟩
  let kids : Fin w.n → List (Fin w.n) := fun v => (dirs.map fun k => (σ.shape v).head + dirVec (bs v - k)).filterMap (g v)
  have hkids : ∀ f q, q ∈ kids f ↔ par q = some f := by
    intro f q
    change q ∈ (dirs.map fun k => (σ.shape f).head + dirVec (bs f - k)).filterMap (g f) ↔ _
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨y, -, h⟩; exact ((hg f y q).1 h).2
    · intro h
      obtain ⟨d, hd⟩ := (hafa q f h).symm
      refine ⟨_, List.mem_map.2 ⟨bs f - d, mem_dirs _, rfl⟩, (hg _ _ _).2 ⟨?_, h⟩⟩
      rw [sub_sub_cancel]; exact hd
  obtain ⟨top, tri, nx, hroots, hcyc⟩ := three_roots hP hR
  let G : Geo (Fin w.n) := 
    ⟨⟨par, kids, hkids, dep, hdlt⟩, top, tri, nx, fun y => (hpar0 y).trans (hroots y), hcyc⟩
  have hG0 : ∀ v, G.par v = none ↔ (σ.shape v).tail = none := hpar0
  have hGs : ∀ v f, G.par v = some f → ∃ h : (σ.shape v).tail ≠ none, f = fa v h := hpar
  have hFit : Fit G σ := by
    refine ⟨hs, fun x y hx e => ?_, fun x y hx hy => hadj x y ((hG0 x).1 hx) ((hG0 y).1 hy), hafa, fun v f g' hv hf => ?_,
      fun v f y hv hf e => ?_, fun v f x hv hf hx hfx ha => ?_, fun v f hv => ?_, fun v f hv hf e => ?_⟩
    · rw [(hG0 x).1 hx] at e; cases e
    · obtain ⟨h1, rfl⟩ := hGs v f hv
      rcases (hfa v h1).2 with ⟨⟨h2, -⟩, -⟩ | ⟨-, h2⟩
      · rw [(hG0 _).2 h2] at hf; cases hf
      · exact h2
    · obtain ⟨h1, rfl⟩ := hGs v f hv
      rcases (hfa v h1).2 with ⟨⟨-, q, h2, h3⟩, -⟩ | ⟨h2, -⟩
      · rw [h3] at e; cases e; exact ⟨q, (hG0 q).2 h2, rfl⟩
      · exact absurd ((hG0 _).1 hf) h2
    · obtain ⟨h1, rfl⟩ := hGs v f hv
      rcases (hfa v h1).2 with ⟨-, h2⟩ | ⟨h2, -⟩
      · exact h2 x ((hG0 x).1 hx) hfx ha
      · exact absurd ((hG0 _).1 hf) h2
    · have hb : bs v = dirTo (σ.shape v).head (σ.shape f).head := by
        change (match par v with | some f => dirTo (σ.shape v).head (σ.shape f).head | none => 0) = _
        rw [show par v = some f from hv]
      rw [← hb]
      refine filterMap_filter _ (g v) _ _ (fun y hy => ?_) fun y hy => ?_
      · obtain ⟨q, h1, h2⟩ := of_decide_eq_true hy
        exact ⟨q, (hg _ _ _).2 ⟨h2, (hkids v q).1 h1⟩, h2⟩
      · cases e : g v y with
        | none => rfl
        | some q => exact absurd ⟨q, (hkids v q).2 ((hg _ _ _).1 e).2, ((hg _ _ _).1 e).1⟩ (of_decide_eq_false hy)
    · rw [(hG0 v).2 e] at hv; cases hv
  refine ⟨G, ⟨hFit, hP.pos, fun x h => (hG0 x).1 h, fun v h e => h ((hG0 v).2 e), fun i => ?_, fun i p hp => ?_⟩, fun v => (hdep v).le hs⟩
  · split
    · next h =>
      have := hR.1 i ((hG0 i).1 h)
      rcases hP.col i with h1 | h1
      · rw [h1] at this; cases this
      · exact h1
    · next h =>
      rcases hP.col i with h1 | h1
      · exact h1
      · exact absurd ((hG0 i).2 (le_con hY (by rw [h1]; rfl))) h
  · rcases hpend i p hp with rfl | ⟨h1, q, a, h2, rfl⟩
    · exact ⟨⟨none, .stay⟩, .nop, rfl, fun h => by cases h⟩
    · have hi := (h1 i).2 rfl
      have hqe : (σ.shape q).tail ≠ none := by rw [h2]; simp
      obtain ⟨b, hb⟩ : ∃ b, hc σ i = .le b := by
        have := hR.1 i hi
        rcases hP.col i with h3 | h3
        · rw [h3] at this; cases this
        · exact ⟨_, h3⟩
      refine ⟨⟨a, .go q⟩, .stuck q a b ?_ ((hG0 i).2 hi) ?_ hb, rfl, fun h => by cases h⟩
      · by_contra ht
        rw [Bool.not_eq_false] at ht
        have h3 := (h1 _).1 ((hroots top).2 (Or.inl rfl))
        have h4 := (h1 _).1 ((hroots (nx top)).2 (Or.inr ⟨ht, Or.inl rfl⟩))
        exact (hcyc ht).2.1 (h4.trans h3.symm)
      · rw [out_iff]
        refine ⟨⟨fa q hqe, ?_, ?_⟩, hqe⟩
        · change (if h : (σ.shape q).tail ≠ none then some (fa q h) else none) = _
          rw [dite_eq_left hqe]
        · rw [hG0]
          rcases (hfa q hqe).2 with ⟨⟨h3, -⟩, -⟩ | ⟨h3, h4⟩
          · exact h3
          · rw [h2, Option.some.injEq] at h4
            rw [← hs.inj _ _ h4] at h3 ⊢; exact hi

end Build

end MobilityMatters.Survey.ConsensusAmoebots.Qtmc

namespace MobilityMatters.Survey.ConsensusAmoebots.Qtmc

open MobilityMatters MobilityMatters.Matter
open MobilityMatters.Assemble.Matter MobilityMatters.Assemble.Matter.Silbot
open Survey.LeaderElectionAmoebots.SilbotLesc
open scoped Classical

/-! ## The election phase of a run -/

section Runs
variable {w : MatterInstance} {σ : CState (Fin w.n) 23} {i : Fin w.n}

theorem ph_le (hP : Ph w σ) {j : Fin w.n} (h : (hc σ j).isLe = true) : hc σ j = .le (w.colour j) := by
  rcases hP.col j with h1 | h1
  · rw [h1] at h; cases h
  · exact h1

theorem ph_ord (hP : Ph w σ) {j : Fin w.n} (h : ¬ (hc σ j).isLe = true) : hc σ j = .c (w.colour j) :=
  (hP.col j).resolve_right fun h1 => h (by rw [h1]; rfl)

theorem ph_adj (hP : Ph w σ) (x y : Fin w.n) (hx : (hc σ x).isLe = true) (hy : (hc σ y).isLe = true) (hxy : x ≠ y) :
    lattice.Adj (σ.shape x).head (σ.shape y).head :=
  (hP.clq x hx).2 _ ((mem_Cs hP.young.snd).2 (le_con hP.young hx)) _ ((mem_Cs hP.young.snd).2 (le_con hP.young hy))
    fun e => hxy (hP.young.snd.inj _ _ e)

/-- When there is a `cl,e` particle, all contracted particles see each other. -/
theorem ph_vis (hP : Ph w σ) (hl : (hc σ i).isLe = true) {j : Fin w.n} (hj : (σ.shape j).tail = none) (hji : j ≠ i) : Vs σ i j :=
  ⟨hji, Or.inr (Or.inl ((hP.clq i hl).2 _ ((mem_Cs hP.young.snd).2 (le_con hP.young hl)) _ ((mem_Cs hP.young.snd).2 hj)
    fun e => hji (hP.young.snd.inj _ _ e).symm))⟩

/-- A leader leaves `cl,e` only after the election. -/
theorem up_over (hP : Ph w σ) (hl : (hc σ i).isLe = true)
    (h : (∃ x y, x ≠ y ∧ Vs σ i x ∧ Vs σ i y ∧ (hc σ x).isLe = true ∧ (hc σ y).isLe = true) ∨
      ∀ j, Vs σ i j → (σ.shape j).tail ≠ none) : Over σ := by
  have hi := le_con hP.young hl
  rcases h with ⟨x, y, hxy, h1, h2, h3, h4⟩ | h
  · have hall : ∀ j, (σ.shape j).tail = none → j = i ∨ j = x ∨ j = y := by
      intro j hj
      by_contra hn
      push Not at hn
      have hF := hP.clq i hl
      have ha : ∀ z, (hc σ z).isLe = true → j ≠ z → lattice.Adj (σ.shape j).head (σ.shape z).head := fun z hz hjz =>
        hF.2 _ ((mem_Cs hP.young.snd).2 hj) _ ((mem_Cs hP.young.snd).2 (le_con hP.young hz)) fun e => hjz (hP.young.snd.inj _ _ e)
      exact no_three (ha i hl hn.1) (ha x h3 hn.2.1) (ha y h4 hn.2.2) (ph_adj hP i x hl h3 h1.1.symm)
        (ph_adj hP i y hl h4 h2.1.symm) (ph_adj hP x y h3 h4 hxy)
    refine ⟨fun j hj => ?_, ?_⟩
    · rcases hall j hj with rfl | rfl | rfl <;> assumption
    · rintro ⟨a, b, -, hab⟩
      have e1 := (hab i).1 hi
      have e2 := (hab x).1 (le_con hP.young h3)
      have e3 := (hab y).1 (le_con hP.young h4)
      have n1 := h1.1; have n2 := h2.1
      rcases e1 with rfl | rfl <;> rcases e2 with rfl | rfl <;> rcases e3 with rfl | rfl <;>
        first | exact n1 rfl | exact n2 rfl | exact hxy rfl
  · have hall : ∀ j, (σ.shape j).tail = none → j = i := fun j hj => by
      by_contra hji; exact h j (ph_vis hP hl hj hji) hj
    refine ⟨fun j hj => by rw [hall j hj]; exact hl, ?_⟩
    rintro ⟨a, b, hab, h1⟩
    exact hab ((hall a ((h1 a).2 (Or.inl rfl))).trans (hall b ((h1 b).2 (Or.inr rfl))).symm)

theorem young_stay (hY : Young σ) (i : Fin w.n) : nextShape σ.shape i (.stay : Mv Node) = some (σ.shape i) := by
  unfold nextShape
  cases h : (σ.shape i).tail with
  | none => rfl
  | some y => exact congrArg some (ite_eq_left (hY.tgt i y h))

/-- **Somebody can act** as long as the election is not over. -/
theorem ph_act (hP : Ph w σ) (hR : ¬ Over σ) {o : Fin w.n → LocalOrientation} (ho : CommonChirality o) :
    ∃ i, Effective σ i (chosen (qtmc repaired) true o σ i) := by
  have hY := hP.young
  have hdec := fun i => young_dec hY (ph_adj hP) (i := i) (o := o) (ho i)
  have hgo : ∀ i q a, (σ.shape i).tail = none → (σ.shape q).tail = none → lattice.Adj (σ.shape i).head (σ.shape q).head →
      Effective σ i ⟨a, .expand (σ.shape q).head, false⟩ := fun i q a h1 h2 h3 =>
    ⟨_, next_go hY.snd h1 h2 h3, fun h => by have := congrArg Amp.tail h.1; rw [h1] at this; cases this⟩
  by_cases hF : Final (Cs σ)
  · by_cases hl : ∀ i, (σ.shape i).tail = none → (hc σ i).isLe = true
    · obtain ⟨x, y, hxy, h1⟩ : ∃ x y, x ≠ y ∧ ∀ j, (σ.shape j).tail = none ↔ j = x ∨ j = y := by
        by_contra h; exact hR ⟨hl, h⟩
      have hx := (h1 x).2 (Or.inl rfl)
      have hy := (h1 y).2 (Or.inr rfl)
      have hxl := hl x hx
      refine ⟨x, ?_⟩
      generalize hp : chosen (qtmc repaired) true o σ x = p
      have hd := hdec x
      rw [hp] at hd
      cases hd with
      | exp h => exact absurd hx h
      | rest h hk hL hr => rw [ph_le hP hxl] at hk; cases hk
      | wait hk hq =>
        obtain ⟨j, h2, h3, h4⟩ := hq y (ph_vis hP hxl hy hxy.symm) (hl y hy)
        rcases (h1 j).1 h4 with rfl | rfl
        · exact absurd rfl h2.1
        · exact absurd rfl h3
      | lead b h hk hL => rw [hk] at hxl; cases hxl
      | go q h hk hq => rw [ph_le hP hxl] at hk; cases hk
      | duel q b hk hv hq ho => exact hgo x q _ hx (le_con hY hq) (ph_adj hP x q hxl hq hv.1.symm)
      | up b hk h => exact absurd (up_over hP hxl h) hR
    · push Not at hl
      obtain ⟨i, hi, hil⟩ := hl
      have hLF : LocFinal (Cs σ) (σ.shape i).head := fun x hx y hy hxy => hF.2 x hx.1 y hy.1 hxy
      refine ⟨i, ?_⟩
      generalize hp : chosen (qtmc repaired) true o σ i = p
      have hd := hdec i
      rw [hp] at hd
      cases hd with
      | exp h => exact absurd hi h
      | rest h hk hL hr => exact absurd hLF hL
      | wait hk hq => exact absurd hk hil
      | lead b h hk hL =>
        refine ⟨_, young_stay hY i, fun h => ?_⟩
        have h2 : enc (.le b) = σ.colour i := h.2.1
        have h3 : hc σ i = .le b := by unfold hc; rw [← h2, hueOf_enc]
        rw [hk] at h3; cases h3
      | go q h hk hq => exact absurd hLF (sf_target_not_final hq)
      | duel q b hk hv hq ho => rw [hk] at hil; exact absurd rfl hil
      | up b hk h => rw [hk] at hil; exact absurd rfl hil
  · obtain ⟨p, q, hpq⟩ := exists_target hP.good hF
    obtain ⟨i, rfl, hi⟩ := hpq.1
    have hi : (σ.shape i).tail = none := hi
    have hnl : ∀ j, ¬ (hc σ j).isLe = true := fun j h => hF (hP.clq j h)
    refine ⟨i, ?_⟩
    generalize hp : chosen (qtmc repaired) true o σ i = p
    have hd := hdec i
    rw [hp] at hd
    cases hd with
    | exp h => exact absurd hi h
    | rest h hk hL hr =>
      rcases hr with hr | ⟨j, hj⟩
      · rw [hr] at hpq; cases hpq
      · exact absurd hj (hnl j)
    | wait hk hq => exact absurd hk (hnl i)
    | lead b h hk hL => exact absurd hL hpq.2.1
    | go q' h hk hq => exact hgo i q' _ hi ((mem_Cs hY.snd).1 (sf_target_mem hq).1) (sf_target_mem hq).2
    | duel q b hk hv hq ho => exact absurd (by rw [hk]; rfl) (hnl i)
    | up b hk h => exact absurd (by rw [hk]; rfl) (hnl i)

/-- The measure of the election: 3 for a contracted particle, 2 when it is `cl,e`. -/
noncomputable def mu (σ : CState (Fin w.n) 23) : ℕ :=
  ∑ i, if (σ.shape i).tail = none then (if (hc σ i).isLe = true then 2 else 3) else 0

variable {r : Silbot.Run (Fin w.n)}

local notation "S" => St majorityKind (qtmc repaired) w r

/-- What is pending was decided on an earlier configuration of the election. -/
theorem ph_pend (hr : Adm majorityKind (qtmc repaired) w r) {t : ℕ} (hP : ∀ s < t, Ph w (S s)) {i : Fin w.n} {p : Act 23 Node}
    (h : (S t).pending i = some p) : ∃ l < t, EDec (S l) i p ∧ (S t).shape i = (S l).shape i ∧ (S t).colour i = (S l).colour i := by
  obtain ⟨l, hl, -, rfl, h1, h2⟩ := pend_look hr h
  exact ⟨l, hl, young_dec (hP l hl).young (ph_adj (hP l hl)) (hr.1 i), h1, h2⟩

theorem stp_sub {A : ℕ → CState (Fin w.n) 23} (l k : ℕ) (h : ∀ s < l + k, Stp A s) : Cs (A (l + k)) ⊆ Cs (A l) := by
  induction k with
  | zero => exact subset_rfl
  | succ k ih => exact (h (l + k) (by omega)).sub.trans (ih fun s hs => h s (by omega))

theorem stp_le {A : ℕ → CState (Fin w.n) 23} {j : Fin w.n} (l k : ℕ) (h : ∀ s < l + k, Stp A s) (hR : ∀ s ≤ l + k, ¬ Over (A s))
    (hj : (hc (A l) j).isLe = true) : (hc (A (l + k)) j).isLe = true := by
  induction k with
  | zero => exact hj
  | succ k ih =>
    have h1 := ih (fun s hs => h s (by omega)) fun s hs => hR s (by omega)
    have h2 := (h (l + k) (by omega)).le (hR _ (by omega)) h1
    unfold hc at h1 ⊢
    rw [← Nat.add_assoc, h2]; exact h1

/-- **Every step of a run is a step of the election phase** until the election is over. -/
theorem run_stp (hr : Adm majorityKind (qtmc repaired) w r) {t : ℕ} (hP : ∀ s ≤ t, Ph w (S s)) (hst : ∀ s < t, Stp S s)
    (hR : ∀ s ≤ t, ¬ Over (S s)) : Stp S t ∧ (∀ j, (S (t + 1)).done j = (S t).done j) ∧
      (mu (S (t + 1)) < mu (S t) ∨ Same majorityKind (qtmc repaired) w r t) := by
  have hPt := hP t le_rfl
  have hY := hPt.young
  have quiet : Same majorityKind (qtmc repaired) w r t → Stp S t ∧ (∀ j, (S (t + 1)).done j = (S t).done j) ∧
      (mu (S (t + 1)) < mu (S t) ∨ Same majorityKind (qtmc repaired) w r t) := fun h =>
    ⟨.same fun j => ⟨(h j).1, (h j).2.1⟩, fun j => (h j).2.2, Or.inr h⟩
  by_cases hm : ∃ i, r.ev t = .move i
  swap
  · refine quiet fun j => ?_
    rcases step_cases hr t j with ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩ | ⟨h, -⟩
    · exact h
    · exact h
    · exact absurd ⟨j, h⟩ hm
  obtain ⟨i, hi⟩ := hm
  have hoth : ∀ j, j ≠ i → Kept majorityKind (qtmc repaired) w r t j := by
    intro j hj
    rcases step_cases hr t j with ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩ | ⟨h, -⟩
    · exact h
    · exact h
    · rw [hi] at h; injection h with h; exact absurd h.symm hj
  have hself : Kept majorityKind (qtmc repaired) w r t i → Same majorityKind (qtmc repaired) w r t := fun h j => by
    by_cases hj : j = i
    · rw [hj]; exact h
    · exact hoth j hj
  -- the measure drops when `i` loses weight
  have hmu : ∀ a b : ℕ, (if ((S (t + 1)).shape i).tail = none then (if (hc (S (t + 1)) i).isLe = true then 2 else 3) else 0) = a →
      (if ((S t).shape i).tail = none then (if (hc (S t) i).isLe = true then 2 else 3) else 0) = b → a < b → mu (S (t + 1)) < mu (S t) := by
    intro a b h1 h2 h3
    unfold mu
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, by rw [h1, h2]; exact h3⟩
    by_cases hj : j = i
    · subst hj; rw [h1, h2]; exact h3.le
    · unfold hc; rw [(hoth j hj).1, (hoth j hj).2.1]
  rcases step_cases hr t i with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, p, hp, -, ⟨-, h⟩ | ⟨x, h1, h2, h3, h4⟩⟩
  · exact absurd hi h
  · rw [hi] at h; cases h
  · exact quiet (hself h)
  obtain ⟨l, hl, hd, e1, e2⟩ := ph_pend hr (fun s hs => hP s hs.le) hp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl.le
  have hcl : hc (S (l + k)) i = hc (S l) i := by unfold hc; rw [e2]
  have hhd : ∀ j, ((S l).shape j).head = ((S (l + k)).shape j).head := fun j =>
    ((hP l (by omega)).pos j).trans (hPt.pos j).symm
  have hsub := stp_sub l k hst
  have hdone : p.halt = false → ∀ j, (S (l + k + 1)).done j = (S (l + k)).done j := by
    intro h j
    by_cases hj : j = i
    · rw [hj, h4, h, Bool.or_false]
    · exact (hoth j hj).2.2
  have hstay : p.mv = .stay → x = (S (l + k)).shape i := by
    intro h; rw [h, young_stay hY i] at h1; exact (Option.some.inj h1).symm
  have hnop : p = ⟨none, .stay, false⟩ → Stp S (l + k) ∧ (∀ j, (S (l + k + 1)).done j = (S (l + k)).done j) ∧
      (mu (S (l + k + 1)) < mu (S (l + k)) ∨ Same majorityKind (qtmc repaired) w r (l + k)) := by
    rintro rfl
    exact quiet (hself ⟨h2.trans (hstay rfl), h3, by rw [h4]; exact Bool.or_false _⟩)
  have hexp : ∀ q, p.mv = .expand ((S l).shape q).head → ((S (l + k)).shape i).tail = none →
      x = ⟨((S (l + k)).shape i).head, some ((S (l + k)).shape q).head⟩ ∧
        ((S (l + k)).shape q).tail ≠ some ((S (l + k)).shape i).head := by
    intro q h hc'
    rw [h, hhd q] at h1
    unfold nextShape at h1
    rw [hc'] at h1
    simp only at h1
    split at h1
    · next hh =>
      exact ⟨(Option.some.inj h1).symm, fun e => hh.2 ⟨q, Or.inr ⟨rfl, e⟩⟩⟩
    · cases h1
  cases hd with
  | exp h => exact hnop rfl
  | rest h hk hL hr => exact hnop rfl
  | wait hk hq => exact hnop rfl
  | lead b h hk hL =>
    have hx := h2.trans (hstay rfl)
    have hi0 : ((S (l + k)).shape i).tail = none := by rw [e1]; exact h
    have hkt : hc (S (l + k + 1)) i = .le b := by
      unfold hc; rw [h3]; exact hueOf_enc (.le b)
    have hF : Final (Cs (S (l + k))) := final_sub (final_of_loc (hP l (by omega)).good
      ((mem_Cs (hP l (by omega)).young.snd).2 h) hL) hsub hPt.good.2.1
    refine ⟨.lead i b hi0 (hcl.trans hk) hF (fun j => ?_) hkt fun j hj => (hoth j hj).2.1, hdone rfl, Or.inl (hmu 2 3 ?_ ?_ (by omega))⟩
    · by_cases hj : j = i
      · rw [hj]; exact hx
      · exact (hoth j hj).1
    · rw [hx, ite_eq_left hi0, hkt]; rfl
    · rw [ite_eq_left hi0, hcl, hk]; rfl
  | go q h hk hq =>
    have hi0 : ((S (l + k)).shape i).tail = none := by rw [e1]; exact h
    obtain ⟨rfl, hb⟩ := hexp q rfl hi0
    refine ⟨.go i q l (by omega) hi0 (by rw [hcl]; exact hk) (by rw [← hhd q, ← hhd i]; exact hq) hb h2 (fun j hj => (hoth j hj).1)
      fun j => ?_, hdone rfl, Or.inl (hmu 0 _ ?_ rfl ?_)⟩
    · by_cases hj : j = i
      · rw [hj]; exact h3
      · exact (hoth j hj).2.1
    · rw [h2]; rfl
    · rw [ite_eq_left hi0]; split <;> omega
  | duel q b hk hv hq ho =>
    have hil : (hc (S l) i).isLe = true := by rw [hk]; rfl
    have hPl := hP l (by omega)
    have hi0 : ((S (l + k)).shape i).tail = none := by rw [e1]; exact le_con hPl.young hil
    have hql := stp_le l k hst hR hq
    have hq0 := le_con hY hql
    obtain ⟨rfl, hb⟩ := hexp q rfl hi0
    have hkt : hc (S (l + k + 1)) i = .c b := by
      unfold hc; rw [h3]; exact hueOf_enc (.c b)
    refine ⟨.duel i q b hv.1.symm (hcl.trans hk) hql (fun j => ⟨fun hj => ?_, ?_⟩) h2 hkt fun j hj => ⟨(hoth j hj).1, (hoth j hj).2.1⟩,
      hdone rfl, Or.inl (hmu 0 _ ?_ rfl ?_)⟩
    · by_cases hji : j = i
      · exact Or.inl hji
      · right
        have := hsub ((mem_Cs hY.snd).2 hj)
        rw [← hhd j, mem_Cs hPl.young.snd] at this
        exact ho j (ph_vis hPl hil this hji) this
    · rintro (rfl | rfl) <;> assumption
    · rw [h2]; rfl
    · rw [ite_eq_left hi0]; split <;> omega
  | up b hk h => exact absurd (up_over (hP l (by omega)) (by rw [hk]; rfl) h) (hR l (by omega))

theorem ph_zero (hw : CAdmits w) : Ph w (S 0) := by
  have hc0 : ∀ i, (w.init i).tail = none := fun i => hw.2.2.1 i
  have hcol : ∀ i, hc (S 0) i = .c (w.colour i) := by
    intro i
    change hueOf (if w.colour i then enc (.c true) else enc (.c false)) = _
    cases w.colour i <;> simp
  have hocc : Cs (S 0) = w.occupied := by
    ext x
    constructor
    · rintro ⟨i, rfl, -⟩; exact ⟨i, Amp.mem_occupied_head _⟩
    · rintro ⟨i, hi⟩
      rw [Amp.occupied_of_contracted _ (hc0 i), Finset.mem_singleton] at hi
      exact ⟨i, hi.symm, hc0 i⟩
  refine ⟨⟨⟨fun i j h => ?_, fun i y h => ?_⟩, fun i y h => ?_, fun i => Or.inl (by rw [hcol]; rfl)⟩, fun i => rfl,
    fun i => Or.inl (hcol i), fun i => rfl, fun i h => ?_, ?_, fun v => ⟨0, .root (hc0 v)⟩⟩
  · by_contra hne; exact (hw.2.1.2 i j hne).1 h
  · have h : (w.init i).tail = some y := h
    rw [hc0 i] at h; cases h
  · have h : (w.init i).tail = some y := h
    rw [hc0 i] at h; cases h
  · rw [hcol] at h; cases h
  · refine ⟨(Set.finite_range fun i => (w.init i).head).subset ?_, ?_, by rw [hocc]; exact hw.2.2.2⟩
    · rintro x ⟨i, h, -⟩; exact ⟨i, h⟩
    · exact ⟨_, ⟨0, by have := hw.1; omega⟩, rfl, hc0 _⟩

theorem ph_all (hw : CAdmits w) (hr : Adm majorityKind (qtmc repaired) w r) (t : ℕ) (hR : ∀ s < t, ¬ Over (S s)) :
    (∀ s ≤ t, Ph w (S s)) ∧ ∀ s < t, Stp S s := by
  induction t with
  | zero => exact ⟨fun s hs => by rw [Nat.le_zero.1 hs]; exact ph_zero hw, fun s hs => by omega⟩
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih fun s hs => hR s (by omega)
    obtain ⟨h3, h4, -⟩ := run_stp hr h1 h2 fun s hs => hR s (by omega)
    have h5 : ∀ s ≤ t, Stp S s := fun s hs => by
      rcases Nat.lt_or_ge s t with h | h
      · exact h2 s h
      · rw [le_antisymm hs h]; exact h3
    refine ⟨fun s hs => ?_, fun s hs => h5 s (by omega)⟩
    rcases Nat.le_succ_iff.1 hs with h | rfl
    · exact h1 s h
    · exact ph_step h1 h5 (fun s hs => hR s (by omega)) h4

/-- **What is pending when the election ends**: nothing, or the void expansion of a single leader. -/
theorem over_pend (hr : Adm majorityKind (qtmc repaired) w r) {t : ℕ} (hP : ∀ s ≤ t, Ph w (S s)) (hst : ∀ s < t, Stp S s)
    (hR : ∀ s < t, ¬ Over (S s)) (hO : Over (S t)) {i : Fin w.n} {p : Act 23 Node} (hp : (S t).pending i = some p) :
    p = ⟨none, .stay, false⟩ ∨ ((∀ j, ((S t).shape j).tail = none ↔ j = i) ∧ ∃ q a,
      ((S t).shape q).tail = some ((S t).shape i).head ∧ p = ⟨Option.map enc a, .expand ((S t).shape q).head, false⟩) := by
  obtain ⟨l, hl, hd, e1, e2⟩ := ph_pend hr (fun s hs => hP s hs.le) hp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl.le
  have hcl : hc (S (l + k)) i = hc (S l) i := by unfold hc; rw [e2]
  have hPl := hP l (by omega)
  have hPt := hP _ le_rfl
  have hhd : ∀ s ≤ l + k, ∀ j, ((S s).shape j).head = ((S (l + k)).shape j).head := fun s hs j =>
    ((hP s hs).pos j).trans (hPt.pos j).symm
  have hord : ((S l).shape i).tail = none → ¬ (hc (S l) i).isOrd = true := fun h h' => by
    have := hO.1 i (by rw [e1]; exact h)
    rw [hcl] at this
    cases hx : hc (S l) i <;> simp_all [Hue.isLe, Hue.isOrd]
  cases hd with
  | exp h => exact Or.inl rfl
  | rest h hk hL hr => exact Or.inl rfl
  | wait hk hq => exact Or.inl rfl
  | lead b h hk hL => exact absurd (by rw [hk]; rfl) (hord h)
  | go q h hk hq => exact absurd hk (hord h)
  | up b hk h => exact absurd (up_over hPl (by rw [hk]; rfl) h) (hR l (by omega))
  | duel q b hk hv hq ho =>
    right
    have hil : (hc (S l) i).isLe = true := by rw [hk]; rfl
    have hi0 : ((S (l + k)).shape i).tail = none := by rw [e1]; exact le_con hPl.young hil
    have hC : ∀ j, ((S (l + k)).shape j).tail = none → j = i ∨ j = q := by
      intro j hj
      by_cases hji : j = i
      · exact Or.inl hji
      · right
        have := stp_sub l k hst ((mem_Cs hPt.young.snd).2 hj)
        rw [← hhd l (by omega) j, mem_Cs hPl.young.snd] at this
        exact ho j (ph_vis hPl hil this hji) this
    have hqt : ((S (l + k)).shape q).tail ≠ none := fun h => hO.2 ⟨i, q, hv.1.symm, fun j => ⟨hC j, by rintro (rfl | rfl) <;> assumption⟩⟩
    refine ⟨fun j => ⟨fun hj => (hC j hj).resolve_right fun e => hqt (by rw [← e]; exact hj), by rintro rfl; exact hi0⟩,
      q, some (.c b), ?_, by rw [← hhd l (by omega) q]; rfl⟩
    -- the step in which `q` has expanded
    have key : ∀ m ≤ k, ((S (l + m)).shape q).tail = none ∨ ((S (l + m)).shape q).tail = some ((S (l + k)).shape i).head := by
      intro m
      induction m with
      | zero => exact fun _ => Or.inl (le_con hPl.young hq)
      | succ m ih =>
        intro hm
        have hs := hst (l + m) (by omega)
        rcases ih (by omega) with h | h
        · by_cases hn : ((S (l + (m + 1))).shape q).tail = none
          · exact Or.inl hn
          right
          have hqm := stp_le l m (fun s hs => hst s (by omega)) (fun s hs => hR s (by omega)) hq
          have him : ((S (l + m)).shape i).tail = none := by
            obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ k by omega)
            have := stp_sub (l + m) m' (fun s hs => hst s (by omega)) (by rw [Nat.add_assoc]; exact (mem_Cs hPt.young.snd).2 hi0)
            rwa [← hhd (l + m) (by omega) i, mem_Cs (hP _ (by omega)).young.snd] at this
          cases hs with
          | same h' => rw [← Nat.add_assoc, (h' q).1] at hn; exact absurd h hn
          | lead i' b hi hk hF hs hk' ho => rw [← Nat.add_assoc, hs q] at hn; exact absurd h hn
          | go i' q' l' hl hi hk hq' hb hs ho hk' =>
            by_cases e : q = i'
            · subst e
              cases hx : hc (S (l + m)) q <;> rw [hx] at hk hqm <;> simp [Hue.isLe, Hue.isOrd] at hk hqm
            · rw [← Nat.add_assoc, ho q e] at hn; exact absurd h hn
          | duel i' q' b' hiq hk hq' hC' hs hk' ho =>
            by_cases e : q = i'
            · subst e
              rw [← Nat.add_assoc, hs]
              rcases (hC' i).1 him with e | e
              · exact absurd e.symm hv.1
              · rw [e, hhd _ (by omega) q']
            · rw [← Nat.add_assoc, (ho q e).1] at hn; exact absurd h hn
        · right
          rw [← Nat.add_assoc, hs.tail (by rw [h]; simp)]; exact h
    exact (key k le_rfl).resolve_left hqt

/-- **P2: the leader election ends** (Lemma 11, p. 25, for the repaired rule). -/
theorem electionEnds : ElectionEnds := by
  intro w hw r hr
  have hall := fun t => ph_all hw hr t
  obtain ⟨t, -, ⟨s, hs, hO⟩, k, hk, u, hu, hE⟩ := reaches hr (P := fun t => ∃ s ≤ t, Over (St majorityKind (qtmc repaired) w r s))
    (fun t => mu (St majorityKind (qtmc repaired) w r t)) (t0 := 0) (k0 := 0) (u0 := 0) le_rfl .zero
    (fun t _ hn => by
      push Not at hn
      obtain ⟨h1, h2⟩ := hall t fun s hs => hn s hs.le
      rcases (run_stp hr h1 h2 hn).2.2 with h | h
      · exact Or.inr (Or.inr h)
      · refine Or.inr (Or.inl ⟨h, le_of_eq ?_⟩)
        unfold mu hc
        exact Finset.sum_congr rfl fun j _ => by rw [(h j).1, (h j).2.1])
    (fun t _ hn => by
      push Not at hn
      exact ph_act ((hall t fun s hs => hn s hs.le).1 t le_rfl) (hn t le_rfl) hr.1)
  have hex : ∃ s, Over (St majorityKind (qtmc repaired) w r s) := ⟨s, hO⟩
  obtain ⟨h1, h2⟩ := hall (Nat.find hex) fun s hs => Nat.find_min hex hs
  obtain ⟨G, hG, hD⟩ := build (h1 _ le_rfl) (Nat.find_spec hex) fun i p hp =>
    over_pend hr h1 h2 (fun s hs => Nat.find_min hex hs) (Nat.find_spec hex) hp
  refine ⟨Nat.find hex, G, hG, hD, fun s hs i => (h1 s hs).don i, k, ?_, u, ((Nat.find_min' hex hO).trans hs).trans hu, hE⟩
  have : mu (St majorityKind (qtmc repaired) w r 0) ≤ 3 * w.n := by
    unfold mu
    refine (Finset.sum_le_card_nsmul Finset.univ _ 3 fun j _ => ?_).trans ?_
    · split
      · split <;> omega
      · omega
    · simp [Nat.mul_comm]
  omega

end Runs

end MobilityMatters.Survey.ConsensusAmoebots.Qtmc

