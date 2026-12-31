module

public import MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainProto
public import MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainFront
public import MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainBack
public import MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainLemmas

@[expose] public section

/-!
# Four agents and the cautious chain movement: one step (hub task 449, part B2)

[Kaur2026Black] §3.2, Theorem 3.1 (pp. 23-26: the case analysis by sub-round), for the protocol
`EmergingSyncChainProto.chainProto` (two pairs, each a prober and a watcher; steps of six rounds
starting at `tau i`): the invariant `Inv` at the start of a step holds at the start of the next
one, wherever and whenever the black hole appears.

| source | Lean name | status |
|---|---|---|
| [Kaur2026Black] Theorem 3.1 (the cases of pp. 23-26, for this protocol) | `inv_step` | PROVED (from the subtask lemmas `EmergingSyncChainFront.front_pair` (hub task 472) and `EmergingSyncChainBack.back_pair` (hub task 473), both proved) |
| deaths only after the appearance; no active agent on the black hole | `dead_le`, `here_ne` | PROVED |
| a gone pair stays gone | `gone_stable` | PROVED |
| the walk: consecutive nodes differ; a forward step does not return | `wk_ne_succ`, `wk_fwd_ne` | PROVED |
| the two pairs are never both wiped out in one step | `WipeF`, `WipeB`, `wipe_disj` | PROVED |

The two pairs evolve independently (a watcher's `find?` matches only its own prober, every active
agent carrying its identifier), so the step is the run of one pair (`front_pair`, `back_pair`:
intact again with the role `F xor (p_i = e_i)`, or gone, and wiped out only under `WipeF` /
`WipeB`), plus the facts above: some agent survives (a wiped-out pair needs `tau i < t₀`, while a
dead agent at `tau i` gives `t₀ ≤ tau i`; and `WipeF`, `WipeB` exclude each other), deaths imply
`t₀ ≤ tau (i + 1)`, and no active agent is on `u`.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainStep

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Papers.BlackHoleSyncModel MobilityMatters.Papers.BlackHoleEmerging
open MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainProto


/-- An agent is dead only after the black hole has appeared. -/
theorem dead_le {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (h u : V)
    (L : List ℕ) (t₀ : ℕ) : ∀ T (j : Fin 4),
      (erun (k := 4) (net G) u t₀ h (chainProto L D) T).status j = .dead → t₀ ≤ T := by
  intro T
  induction T with
  | zero => intro j hj; simp [erun, brun, MobilityMatters.Papers.BlackHoleSyncModel.init] at hj
  | succ T ih =>
    intro j hj
    by_cases hT : t₀ ≤ T + 1
    · exact hT
    · exfalso
      have hn : hole u t₀ (T + 1) = none := by simp [hole]; omega
      have e : erun (k := 4) (net G) u t₀ h (chainProto L D) (T + 1) =
          eround (net G) none (chainProto L D) (erun (k := 4) (net G) u t₀ h (chainProto L D) T) := by
        rw [erun, brun_succ, hn]
      rw [e] at hj
      by_cases hh : (erun (k := 4) (net G) u t₀ h (chainProto L D) T).status j = .here
      · rw [eround_here _ _ _ _ j hh] at hj
        simp only [reduceCtorEq, ite_false] at hj
        simp only [pmove, hh, ite_true] at hj
        exact afterN_status _ _ _ _ hj
      · rw [(eround_not_here _ _ _ _ j hh).1] at hj
        have := ih j hj; omega

/-- Once the black hole has appeared, no active agent is on it. -/
theorem here_ne {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (h u : V)
    (L : List ℕ) (t₀ : ℕ) (T : ℕ) (j : Fin 4) (hT : t₀ ≤ T + 1)
    (hj : (erun (k := 4) (net G) u t₀ h (chainProto L D) (T + 1)).status j = .here) :
    (erun (k := 4) (net G) u t₀ h (chainProto L D) (T + 1)).pos j ≠ u := by
  have hs : hole u t₀ (T + 1) = some u := by simp [hole]; omega
  have e : erun (k := 4) (net G) u t₀ h (chainProto L D) (T + 1) =
      eround (net G) (some u) (chainProto L D) (erun (k := 4) (net G) u t₀ h (chainProto L D) T) := by
    rw [erun, brun_succ, hs]
  rw [e] at hj ⊢
  have hh := here_of_eround _ _ _ _ j hj
  intro hp
  have := eround_kill _ _ u _ j hh (by simpa [eround] using hp)
  rw [this] at hj; exact absurd hj (by simp)

/-- A gone pair stays gone. -/
theorem gone_stable {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (h u : V)
    (L : List ℕ) (t₀ T T' : ℕ) (hTT : T ≤ T') (a b : Fin 4)
    (hg : Gone G u (erun (k := 4) (net G) u t₀ h (chainProto L D) T) a b) :
    Gone G u (erun (k := 4) (net G) u t₀ h (chainProto L D) T') a b := by
  obtain ⟨ha, hb⟩ := hg
  refine ⟨brun_dead_stable _ _ _ _ hTT a ha, ?_⟩
  rcases hb with hb | ⟨out, hb, hf⟩
  · exact Or.inl (brun_dead_stable _ _ _ _ hTT b hb)
  · have hst := brun_not_here_stable (net G) (chainProto L D) (hole u t₀) h hTT b
      (by show (erun (k := 4) (net G) u t₀ h (chainProto L D) T).status b ≠ _; rw [hb]; simp)
    exact Or.inr ⟨out, hst.1.trans hb, by
      show follow (net G) ((brun (net G) (hole u t₀) h (chainProto L D) T').pos b) out = some u
      rw [hst.2]; exact hf⟩


/-! ### The walk

The walk lemmas below keep their names and statements; their proofs are the shared copies in
`EmergingSyncChainLemmas` (hub task 489). -/

/-- One step of the walk. -/
theorem wk_succ' {V : Type*} {D : ℕ} (G : PortGraph V D) (hdeg : ∀ x, 0 < G.degree x) (h : V)
    (L : List ℕ) (j : ℕ) (hD : pw G h L j < D) :
    wk G h L (j + 1) = (G.nbr (wk G h L j).1 ⟨pw G h L j, hD⟩,
      (G.rev (wk G h L j).1 ⟨pw G h L j, hD⟩).val) :=
  EmergingSyncChainLemmas.wk_succ_eq G hdeg h L j hD

/-- The port `pw j` is a port of `v_j`. -/
theorem wk_pw_lt {V : Type*} {D : ℕ} (G : PortGraph V D) (hdeg : ∀ x, 0 < G.degree x) (h : V)
    (L : List ℕ) (j : ℕ) : pw G h L j < G.degree (wk G h L j).1 :=
  EmergingSyncChainLemmas.pw_lt G hdeg h L j

/-- The port `pw j` is below the bound `D`. -/
theorem wk_pw_ltD {V : Type*} {D : ℕ} (G : PortGraph V D) (hdeg : ∀ x, 0 < G.degree x) (h : V)
    (L : List ℕ) (j : ℕ) : pw G h L j < D := EmergingSyncChainLemmas.pw_ltD G hdeg h L j

/-- The entry port `e_{j+1}` is a port of `v_{j+1}`. -/
theorem wk_entry_lt {V : Type*} {D : ℕ} (G : PortGraph V D) (hdeg : ∀ x, 0 < G.degree x) (h : V)
    (L : List ℕ) (j : ℕ) : (wk G h L (j + 1)).2 < G.degree (wk G h L (j + 1)).1 :=
  EmergingSyncChainLemmas.entry_lt G hdeg h L j

/-- The port `pw j` leads from `v_j` to `v_{j+1}`. -/
theorem wk_nbr_pw {V : Type*} {D : ℕ} (G : PortGraph V D) (hdeg : ∀ x, 0 < G.degree x) (h : V)
    (L : List ℕ) (j : ℕ) (hD : pw G h L j < D) :
    G.nbr (wk G h L j).1 ⟨pw G h L j, hD⟩ = (wk G h L (j + 1)).1 :=
  EmergingSyncChainLemmas.nbr_pw G hdeg h L j hD

/-- The entry port of `v_{j+1}` leads back to `v_j`. -/
theorem wk_nbr_entry {V : Type*} {D : ℕ} (G : PortGraph V D) (hdeg : ∀ x, 0 < G.degree x)
    (h : V) (L : List ℕ) (j : ℕ) (hD : (wk G h L (j + 1)).2 < D) :
    G.nbr (wk G h L (j + 1)).1 ⟨(wk G h L (j + 1)).2, hD⟩ = (wk G h L j).1 :=
  EmergingSyncChainLemmas.nbr_entry' G hdeg h L j hD

/-- Consecutive nodes of the walk differ. -/
theorem wk_ne_succ {V : Type*} {D : ℕ} (G : PortGraph V D) (hG : NoLoops G)
    (hdeg : ∀ x, 0 < G.degree x) (h : V) (L : List ℕ) (j : ℕ) :
    (wk G h L j).1 ≠ (wk G h L (j + 1)).1 := by
  rw [← wk_nbr_pw G hdeg h L j (wk_pw_ltD G hdeg h L j)]
  exact (hG _ _ (wk_pw_lt G hdeg h L j)).symm

/-- On a forward step (`p_j ≠ e_j`) the walk does not return to `v_{j-1}`. -/
theorem wk_fwd_ne {V : Type*} {D : ℕ} (G : PortGraph V D) (hdeg : ∀ x, 0 < G.degree x) (h : V)
    (L : List ℕ) (j : ℕ) (hf : pw G h L (j + 1) ≠ (wk G h L (j + 1)).2) :
    (wk G h L (j + 2)).1 ≠ (wk G h L j).1 := by
  have hD := wk_pw_ltD G hdeg h L (j + 1)
  have heD : (wk G h L (j + 1)).2 < D :=
    lt_of_lt_of_le (wk_entry_lt G hdeg h L j) (G.degree_le _)
  rw [← wk_nbr_pw G hdeg h L (j + 1) hD, ← wk_nbr_entry G hdeg h L j heD]
  apply G.nbr_inj _ _ _ (wk_pw_lt G hdeg h L (j + 1)) (wk_entry_lt G hdeg h L j)
  intro e; exact hf (congrArg Fin.val e)

/-- The condition under which an intact pair can be wiped out in the step `i` (front pair). -/
def WipeF {V : Type*} {D : ℕ} (G : PortGraph V D) (h : V) (L : List ℕ) (u : V) (t₀ i : ℕ) :
    Prop :=
  tau i < t₀ ∧
    ((wk G h L i).1 = u ∧ (pw G h L i ≠ (wk G h L i).2 → t₀ ≤ tau i + 4) ∨
      (wk G h L (i + 1)).1 = u ∧ pw G h L i ≠ (wk G h L i).2 ∧ tau i + 4 ≤ t₀)

/-- The condition under which an intact pair can be wiped out in the step `i` (back pair). -/
def WipeB {V : Type*} {D : ℕ} (G : PortGraph V D) (h : V) (L : List ℕ) (u : V) (t₀ i : ℕ) :
    Prop :=
  tau i < t₀ ∧
    ((wk G h L (i - 1)).1 = u ∧ (pw G h L i ≠ (wk G h L i).2 → t₀ ≤ tau i + 5) ∨
      (wk G h L i).1 = u ∧ pw G h L i ≠ (wk G h L i).2 ∧ tau i + 5 ≤ t₀)

/-- The two pairs are never both wiped out in one step. -/
theorem wipe_disj {V : Type*} {D : ℕ} (G : PortGraph V D) (hG : NoLoops G)
    (hdeg : ∀ x, 0 < G.degree x) (h u : V) (L : List ℕ) (t₀ i : ℕ) (hi : 1 ≤ i)
    (hf : WipeF G h L u t₀ i) (hb : WipeB G h L u t₀ i) : False := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  simp only [WipeF, WipeB, Nat.add_sub_cancel] at hf hb
  have hxy := wk_ne_succ G hG hdeg h L j
  have hyz := wk_ne_succ G hG hdeg h L (j + 1)
  rcases hf with ⟨-, ⟨hy, hfy⟩ | ⟨hz, hfw, ht⟩⟩ <;> rcases hb with ⟨-, ⟨hx, hbx⟩ | ⟨hy', hbw, ht'⟩⟩
  · exact hxy (hx.trans hy.symm)
  · have := hfy hbw; omega
  · exact wk_fwd_ne G hdeg h L j hfw (hz.trans hx.symm)
  · exact hyz (hy'.trans hz.symm)

/-- **One step preserves the invariant** ([Kaur2026Black] Theorem 3.1, the case analysis of
pp. 23-26 for the protocol `chainProto`): if the invariant holds at the start of the step `i`,
it holds at the start of the step `i + 1`, wherever and whenever the black hole appears. -/
theorem inv_step {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (hG : NoLoops G)
    (hdeg : ∀ x, 0 < G.degree x) (h u : V) (L : List ℕ) (t₀ i : ℕ) (hi : 1 ≤ i)
    (hc : Inv G h L u t₀ i (erun (k := 4) (net G) u t₀ h (chainProto L D) (tau i))) :
    Inv G h L u t₀ (i + 1) (erun (k := 4) (net G) u t₀ h (chainProto L D) (tau (i + 1))) := by
  obtain ⟨halive, hdead, hnotu, F, h01, h23⟩ := hc
  have hT : tau (i + 1) = tau i + 6 := by unfold tau; omega
  have hT1 : 1 ≤ tau i := by unfold tau; omega
  have hle : tau i ≤ tau (i + 1) := by omega
  set R := erun (k := 4) (net G) u t₀ h (chainProto L D) with hR
  set bw := decide (pw G h L i = (wk G h L i).2) with hbw
  -- the outcome of one pair
  have pair : ∀ (a b : Fin 4) (fr : Bool), a.val % 2 = 0 → b.val = a.val + 1 →
      (PairOK G h L (R (tau i)) i a b fr ∨ Gone G u (R (tau i)) a b) →
      (PairOK G h L (R (tau (i + 1))) (i + 1) a b (fr ^^ bw) ∨ Gone G u (R (tau (i + 1))) a b) ∧
      ((R (tau (i + 1))).status a = .dead → (R (tau (i + 1))).status b = .dead →
        (if fr = true then WipeF G h L u t₀ i else WipeB G h L u t₀ i) ∨
          ((R (tau i)).status a = .dead ∧ (R (tau i)).status b = .dead)) := by
    intro a b fr ha hb hab
    rcases hab with hp | hg
    · cases fr with
      | true =>
        have hy : t₀ ≤ tau i → (wk G h L i).1 ≠ u := by
          intro ht
          have h1 := hnotu a hp.1.1 ht
          obtain ⟨s, -, -, -, -, hpos⟩ := hp.1.2
          simp only [ite_true] at hpos
          rw [← hpos.1]; exact h1
        obtain ⟨h1, h2⟩ := EmergingSyncChainFront.front_pair G hG hdeg h u L t₀ i hi a b ha hb hp hy
        refine ⟨by simpa using h1, fun da db => Or.inl ?_⟩
        simpa [WipeF] using h2 da db
      | false =>
        have hx : t₀ ≤ tau i → (wk G h L (i - 1)).1 ≠ u := by
          intro ht
          have h1 := hnotu a hp.1.1 ht
          obtain ⟨s, -, -, -, -, hpos⟩ := hp.1.2
          simp only [Bool.false_eq_true, ite_false] at hpos
          rw [← hpos.1]; exact h1
        obtain ⟨h1, h2⟩ := EmergingSyncChainBack.back_pair G hG hdeg h u L t₀ i hi a b ha hb hp hx
        refine ⟨by simpa using h1, fun da db => Or.inl ?_⟩
        simpa [WipeB] using h2 da db
    · refine ⟨Or.inr (gone_stable G h u L t₀ _ _ hle a b hg), fun _ db => Or.inr ⟨hg.1, ?_⟩⟩
      rcases hg.2 with hd | ⟨out, hd, -⟩
      · exact hd
      · have hst := brun_not_here_stable (net G) (chainProto L D) (hole u t₀) h hle b
          (by show (R (tau i)).status b ≠ _; rw [hd]; simp)
        have : (R (tau (i + 1))).status b = (R (tau i)).status b := hst.1
        rw [db] at this; exact this.symm
  obtain ⟨p01, w01⟩ := pair 0 1 (!F) rfl rfl h01
  obtain ⟨p23, w23⟩ := pair 2 3 F rfl rfl h23
  refine ⟨?_, fun _ => ?_, fun j hj ht => ?_, F ^^ bw, ?_, p23⟩
  · by_contra hall
    simp only [not_exists, ne_eq, not_not] at hall
    have c01 := w01 (hall 0) (hall 1)
    have c23 := w23 (hall 2) (hall 3)
    have key : ∀ fr : Bool, (if fr = true then WipeF G h L u t₀ i else WipeB G h L u t₀ i) →
        tau i < t₀ := by
      intro fr; cases fr
      · intro hw; simp only [Bool.false_eq_true, ite_false] at hw; exact hw.1
      · intro hw; simp only [ite_true] at hw; exact hw.1
    rcases c01 with c01 | c01 <;> rcases c23 with c23 | c23
    · cases F
      · simp only [Bool.not_false, ite_true] at c01
        simp only [Bool.false_eq_true, ite_false] at c23
        exact wipe_disj G hG hdeg h u L t₀ i hi c01 c23
      · simp only [Bool.not_true, Bool.false_eq_true, ite_false] at c01
        simp only [ite_true] at c23
        exact wipe_disj G hG hdeg h u L t₀ i hi c23 c01
    · have := hdead ⟨2, c23.1⟩; have := key _ c01; omega
    · have := hdead ⟨0, c01.1⟩; have := key _ c23; omega
    · obtain ⟨j, hj⟩ := halive
      fin_cases j
      · exact hj c01.1
      · exact hj c01.2
      · exact hj c23.1
      · exact hj c23.2
  · have ⟨j, hj⟩ := ‹∃ j, (R (tau (i + 1))).status j = .dead›
    exact dead_le G h u L t₀ _ j hj
  · rw [hT] at hj ht ⊢
    exact here_ne G h u L t₀ (tau i + 5) j ht hj
  · simpa using p01

end MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainStep
