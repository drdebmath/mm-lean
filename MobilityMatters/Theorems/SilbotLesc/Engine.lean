module

public import MobilityMatters.Theorems.SilbotLesc.Defs

@[expose] public section

/-!
# LESC over SILBOT: the engine runs of LESC

Hub task #940 (leader-election-amoebots / silbot), split piece "Engine".

Facts about every run of the SILBOT engine (`Assemble/Matter/Silbot.lean`, hub task 145) under
the program `lesc` from an admitted start (`Start`), using the view bridge `lesc_decision`:

* `heads_const`: no particle ever changes its head. LESC only decides expansions toward
  contracted (hence occupied) nodes, an expansion keeps the head, and a contraction needs the
  tail free of heads (`Silbot.contract_forced`/`contract_blocked`), which never happens since
  every tail is the head of another particle.
* `support_const`: the occupied and semi-occupied nodes are the start's occupied nodes.
* `Cof_zero`: at the start every particle is contracted.
* `stale_trace`: the contracted sets form a `StaleTrace` (`Defs.lean`): a Move of `p` with a
  decision taken at its last Look `s` (`Silbot.State.step`, decisions fixed at the Look) removes
  `p` exactly when its decision is an expansion toward `q ∈ targets (Cof s) p` and the edge is
  free, i.e. `q` has not expanded toward `p`.
* `epoch_progress`: an epoch (`Silbot.Epoch`: every particle Looks and then Moves) that starts
  where some particle has a target removes at least one contracted node.

Sources: [DAngelo2020Silent] pp. 207621-207623 (model: committed expansion, forced contraction,
stale decisions), Algorithm 1 (p. 207624, "no contractions are induced by Algorithm 1").
-/

namespace MobilityMatters.Survey.LeaderElectionAmoebots.SilbotLesc

open MobilityMatters MobilityMatters.Matter MobilityMatters.Assemble.Matter
open scoped Classical
noncomputable section

/-! ## Helpers (proofs of the engine facts) -/

/-- The state of a run of LESC at step `t`. -/
def st (w : MatterInstance) (r : Silbot.Run (Fin w.n)) (t : ℕ) : Silbot.State (Fin w.n) :=
  r.state lesc Silbot.leaderReading.sensing w.init t

/-- The state `st w r` at step `t + 1` is obtained from the state at step `t` by one `Silbot.State.step` under `lesc`, with sensing `Silbot.leaderReading.sensing`, orientation `r.orient` and event `r.ev t`. -/
theorem st_succ (w : MatterInstance) (r : Silbot.Run (Fin w.n)) (t : ℕ) :
    st w r (t + 1) = (st w r t).step lesc Silbot.leaderReading.sensing r.orient (r.ev t) := rfl

/-- A target is a contracted neighbour. -/
theorem target_mem {C : Set Node} {p q : Node} (hq : q ∈ targets C p) : q ∈ C ∧ lattice.Adj p q := by
  rcases hq with ⟨-, -, ⟨d, -, hqN⟩ | ⟨d, hN, rfl, -⟩⟩
  · exact hqN
  · have h : p + dirVec d ∈ N1 C p := by rw [hN]; simp
    exact h

/-- The run invariant: heads fixed, tails on heads, and every decision toward `q` held by a
contracted particle points to a head and was a target in some earlier view. -/
def InvS (w : MatterInstance) (r : Silbot.Run (Fin w.n)) (S : Silbot.State (Fin w.n)) (t : ℕ) :
    Prop :=
  (∀ i, (S.shape i).head = (w.init i).head) ∧
  (∀ i q, (S.shape i).tail = some q → ∃ j, (w.init j).head = q) ∧
  (∀ i q, (S.shape i).contracted → S.pending i = some (Silbot.Decision.toward q) →
    (∃ j, (w.init j).head = q) ∧ ∃ s ≤ t, q ∈ targets (Cof w r s) (w.init i).head)

/-- The invariant `InvS w r S t` persists when the time bound is loosened from `t` to any later `u` with `t ≤ u`: only the third component mentions time, and its witness `s ≤ t` still satisfies `s ≤ u`; the head and tail conditions do not mention time. -/
theorem InvS.mono {w : MatterInstance} {r : Silbot.Run (Fin w.n)} {S : Silbot.State (Fin w.n)}
    {t u : ℕ} (h : InvS w r S t) (htu : t ≤ u) : InvS w r S u := by
  refine ⟨h.1, h.2.1, fun i q hc hp => ?_⟩
  obtain ⟨h1, s, hs, hq⟩ := h.2.2 i q hc hp
  exact ⟨h1, s, le_trans hs htu, hq⟩

/-- A move either leaves the particle's shape alone or is an expansion along a free edge. -/
theorem move_cases {n : ℕ} (c : Fin n → Silbot.Shape) (j : Fin n) (a : Silbot.Decision)
    (hocc : ∀ q, (c j).tail = some q → Silbot.occupiedAt c q) :
    Silbot.moveShape c j a = c j ∨
      ((c j).contracted ∧ ∃ q, a = Silbot.Decision.toward q ∧ lattice.Adj (c j).head q ∧
        ¬ Silbot.edgeOccupied c (c j).head q ∧
        Silbot.moveShape c j a = ⟨(c j).head, some q⟩) := by
  cases ht : (c j).tail with
  | some q => exact Or.inl (Silbot.contract_blocked c j q a ht (hocc q ht))
  | none =>
    cases a with
    | stay => left; simp only [Silbot.moveShape, ht]
    | toward q =>
      by_cases he : lattice.Adj (c j).head q ∧ ¬ Silbot.edgeOccupied c (c j).head q
      · exact Or.inr ⟨ht, q, rfl, he.1, he.2, Silbot.expand_on_free_edge c j q ht he.1 he.2⟩
      · left
        unfold Silbot.moveShape
        rw [ht]
        exact if_neg he

/-- One step preserves the invariant: if `InvS w r (st w r t) t` holds, then `InvS` holds for `(st w r t).step lesc Silbot.leaderReading.sensing r.orient e` at time `t + 1`, for any event `e` (idle, look or move). -/
theorem inv_step {w : MatterInstance} (r : Silbot.Run (Fin w.n)) (t : ℕ)
    (h : InvS w r (st w r t) t) (e : Silbot.Event (Fin w.n)) :
    InvS w r ((st w r t).step lesc Silbot.leaderReading.sensing r.orient e) (t + 1) := by
  have hm := h.mono (Nat.le_succ t)
  obtain ⟨ha, hb, hc⟩ := h
  cases e with
  | idle => exact hm
  | look j =>
    by_cases hp : (st w r t).pending j = none
    · simp only [Silbot.State.step]
      rw [if_pos hp]
      refine ⟨ha, hb, fun i q hci hpi => ?_⟩
      dsimp only at hci hpi
      by_cases hij : i = j
      · subst j
        rw [Function.update_self] at hpi
        have hq := (lesc_decision (st w r t).shape i (r.orient i) hci).2 q (Option.some.inj hpi)
        rw [ha i] at hq
        refine ⟨?_, t, Nat.le_succ t, hq⟩
        obtain ⟨⟨k, hk, -⟩, -⟩ := target_mem hq
        exact ⟨k, by rw [← ha k]; exact hk⟩
      · rw [Function.update_of_ne hij] at hpi
        exact hm.2.2 i q hci hpi
    · simp only [Silbot.State.step]
      rw [if_neg hp]
      exact hm
  | move j =>
    rcases hpj : (st w r t).pending j with _ | a
    · simp only [Silbot.State.step, hpj]
      exact hm
    · simp only [Silbot.State.step, hpj]
      have hocc : ∀ q, ((st w r t).shape j).tail = some q →
          Silbot.occupiedAt (st w r t).shape q := by
        intro q hq
        obtain ⟨k, hk⟩ := hb j q hq
        exact ⟨k, by rw [ha k]; exact hk⟩
      rcases move_cases (st w r t).shape j a hocc with hmv | ⟨hcj, q, rfl, -, -, hmv⟩
      · rw [hmv, Function.update_eq_self]
        refine ⟨ha, hb, fun i q hci hpi => ?_⟩
        dsimp only at hci hpi
        by_cases hij : i = j
        · rw [hij, Function.update_self] at hpi; cases hpi
        · rw [Function.update_of_ne hij] at hpi
          exact hm.2.2 i q hci hpi
      · rw [hmv]
        refine ⟨fun i => ?_, fun i q' hq' => ?_, fun i q' hci hpi => ?_⟩
        · dsimp only
          by_cases hij : i = j
          · rw [hij, Function.update_self]; exact ha j
          · rw [Function.update_of_ne hij]; exact ha i
        · dsimp only at hq'
          by_cases hij : i = j
          · rw [hij, Function.update_self] at hq'
            have e : q = q' := by simpa using hq'
            rw [← e]
            exact (hc j q hcj hpj).1
          · rw [Function.update_of_ne hij] at hq'; exact hb i q' hq'
        · dsimp only at hci hpi
          by_cases hij : i = j
          · rw [hij, Function.update_self] at hpi; cases hpi
          · rw [Function.update_of_ne hij] at hci
            rw [Function.update_of_ne hij] at hpi
            exact hm.2.2 i q' hci hpi

/-- For an admitted start `hw : Start w`, the invariant `InvS w r (st w r t) t` holds at every step `t` of the run `r`. -/
theorem inv_all {w : MatterInstance} (hw : Start w) (r : Silbot.Run (Fin w.n)) :
    ∀ t, InvS w r (st w r t) t := by
  intro t
  induction t with
  | zero =>
    refine ⟨fun i => rfl, fun i q hq => ?_, fun i q _ hp => ?_⟩
    · have h0 : (w.init i).tail = none := hw.2.2.2 i
      change (w.init i).tail = some q at hq
      rw [h0] at hq; cases hq
    · change (none : Option Silbot.Decision) = _ at hp
      cases hp
  | succ t ih => exact inv_step r t ih (r.ev t)

/-- One step: either nothing changes, or one contracted particle expands along a free edge
toward the node of its decision. -/
theorem step_shape {w : MatterInstance} (hw : Start w) (r : Silbot.Run (Fin w.n)) (t : ℕ) :
    (st w r (t + 1)).shape = (st w r t).shape ∨
    ∃ j q, ((st w r t).shape j).contracted ∧
      (st w r t).pending j = some (Silbot.Decision.toward q) ∧
      lattice.Adj ((st w r t).shape j).head q ∧
      ¬ Silbot.edgeOccupied (st w r t).shape ((st w r t).shape j).head q ∧
      (st w r (t + 1)).shape =
        Function.update (st w r t).shape j ⟨((st w r t).shape j).head, some q⟩ := by
  obtain ⟨ha, hb, -⟩ := inv_all hw r t
  rw [st_succ]
  cases r.ev t with
  | idle => exact Or.inl rfl
  | look j =>
    left
    simp only [Silbot.State.step]
    split <;> rfl
  | move j =>
    rcases hpj : (st w r t).pending j with _ | a
    · left; simp only [Silbot.State.step, hpj]
    · simp only [Silbot.State.step, hpj]
      have hocc : ∀ q, ((st w r t).shape j).tail = some q →
          Silbot.occupiedAt (st w r t).shape q := by
        intro q hq
        obtain ⟨k, hk⟩ := hb j q hq
        exact ⟨k, by rw [ha k]; exact hk⟩
      rcases move_cases (st w r t).shape j a hocc with hmv | ⟨hcj, q, rfl, hadj, hfree, hmv⟩
      · left; rw [hmv, Function.update_eq_self]
      · right; exact ⟨j, q, hcj, hpj, hadj, hfree, by rw [hmv]⟩

/-- An expanded particle never changes again. -/
theorem frozen_step {w : MatterInstance} (hw : Start w) (r : Silbot.Run (Fin w.n)) (t : ℕ)
    (i : Fin w.n) (hi : ¬ ((st w r t).shape i).contracted) :
    (st w r (t + 1)).shape i = (st w r t).shape i := by
  rcases step_shape hw r t with h | ⟨j, q, hcj, -, -, -, h⟩
  · rw [h]
  · have hij : i ≠ j := by rintro rfl; exact hi hcj
    rw [h, Function.update_of_ne hij]

/-- An expanded particle never changes again: if `hw : Start w` and the shape of particle `i` at step `t` is not contracted, then `(st w r u).shape i = (st w r t).shape i` for every later step `u` with `t ≤ u`. -/
theorem frozen {w : MatterInstance} (hw : Start w) (r : Silbot.Run (Fin w.n)) (t : ℕ)
    (i : Fin w.n) (hi : ¬ ((st w r t).shape i).contracted) :
    ∀ u, t ≤ u → (st w r u).shape i = (st w r t).shape i := by
  intro u htu
  induction u, htu using Nat.le_induction with
  | base => rfl
  | succ u _ ih =>
    rw [frozen_step hw r u i (by rw [ih]; exact hi), ih]

/-- A particle contracted later was contracted before. -/
theorem contracted_back {w : MatterInstance} (hw : Start w) (r : Silbot.Run (Fin w.n))
    (i : Fin w.n) {t u : ℕ} (htu : t ≤ u) (hu : ((st w r u).shape i).contracted) :
    ((st w r t).shape i).contracted := by
  by_contra hc
  rw [frozen hw r t i hc u htu] at hu
  exact hc hu

/-- Starting heads are distinct: under `hw : Start w`, if particles `i` and `j` have the same initial head `(w.init i).head = (w.init j).head`, then `i = j`. -/
theorem head_inj {w : MatterInstance} (hw : Start w) {i j : Fin w.n}
    (h : (w.init i).head = (w.init j).head) : i = j := by
  by_contra hij
  exact (hw.2.2.1.2 i j hij).1 h

/-- A contracted node at step `t` is the node of the same particle as at the start. -/
theorem contracted_of_mem {w : MatterInstance} (hw : Start w) (r : Silbot.Run (Fin w.n))
    (t : ℕ) (i : Fin w.n) (h : (w.init i).head ∈ Cof w r t) : ((st w r t).shape i).contracted := by
  obtain ⟨j, hj, hc⟩ := h
  have hj' : ((st w r t).shape j).head = (w.init i).head := hj
  rw [(inv_all hw r t).1 j] at hj'
  rw [← head_inj hw hj']
  exact hc

/-- A contracted particle contributes its starting head to the contracted set: if `hw : Start w` and `((st w r t).shape i).contracted`, then `(w.init i).head ∈ Cof w r t`, using that heads never change (`inv_all`). -/
theorem mem_of_contracted {w : MatterInstance} (hw : Start w) (r : Silbot.Run (Fin w.n))
    (t : ℕ) (i : Fin w.n) (h : ((st w r t).shape i).contracted) : (w.init i).head ∈ Cof w r t :=
  ⟨i, (inv_all hw r t).1 i, h⟩

/-- The target of the particle at `x`, once it has expanded. -/
def tgt (w : MatterInstance) (r : Silbot.Run (Fin w.n)) (x : Node) : Option Node :=
  if h : ∃ q, ∃ t i, (st w r t).shape i = ⟨x, some q⟩ then some h.choose else none

/-- The expansion target of a head is unique: under `hw : Start w`, if particle `i` is expanded as `⟨x, some q⟩` at step `t` and particle `i'` is expanded as `⟨x, some q'⟩` at step `t'`, both with head `x`, then `q = q'`. -/
theorem tgt_unique {w : MatterInstance} (hw : Start w) (r : Silbot.Run (Fin w.n)) {x q q' : Node}
    {t t' : ℕ} {i i' : Fin w.n} (h : (st w r t).shape i = ⟨x, some q⟩)
    (h' : (st w r t').shape i' = ⟨x, some q'⟩) : q = q' := by
  have hx : (w.init i).head = (w.init i').head := by
    rw [← (inv_all hw r t).1 i, ← (inv_all hw r t').1 i', h, h']
  have hii := head_inj hw hx
  rw [← hii] at h'
  have hn : ∀ {u} {y}, (st w r u).shape i = ⟨x, some y⟩ → ¬ ((st w r u).shape i).contracted := by
    intro u y hu hc
    rw [hu] at hc
    cases hc
  have e1 := frozen hw r t i (hn h) (max t t') (le_max_left _ _)
  have e2 := frozen hw r t' i (hn h') (max t t') (le_max_right _ _)
  rw [h] at e1
  rw [h', e1] at e2
  simpa using e2

/-- The target record `tgt w r x` agrees with an observed expansion: under `hw : Start w`, if `(st w r t).shape i = ⟨x, some q⟩`, then `tgt w r x = some q`. -/
theorem tgt_eq {w : MatterInstance} (hw : Start w) (r : Silbot.Run (Fin w.n)) {x q : Node} {t : ℕ}
    {i : Fin w.n} (h : (st w r t).shape i = ⟨x, some q⟩) : tgt w r x = some q := by
  have hex : ∃ q, ∃ t i, (st w r t).shape i = ⟨x, some q⟩ := ⟨q, t, i, h⟩
  unfold tgt
  rw [dif_pos hex]
  obtain ⟨t', i', h'⟩ := hex.choose_spec
  rw [tgt_unique hw r h' h]

/-- `tgt w r x` is only `some y` when that expansion actually occurs: if `tgt w r x = some y`, then some particle `i` is in shape `⟨x, some y⟩` at some step `t`. -/
theorem tgt_some {w : MatterInstance} (r : Silbot.Run (Fin w.n)) {x y : Node}
    (h : tgt w r x = some y) : ∃ t i, (st w r t).shape i = ⟨x, some y⟩ := by
  unfold tgt at h
  by_cases hex : ∃ q, ∃ t i, (st w r t).shape i = ⟨x, some q⟩
  · rw [dif_pos hex] at h
    rw [← Option.some.inj h]
    exact hex.choose_spec
  · rw [dif_neg hex] at h
    cases h

/-- Under LESC no particle ever changes its head. -/
theorem heads_const {w : MatterInstance} (hw : Start w) (r : Silbot.Run (Fin w.n))
    (hph : Silbot.Phased r (r.state lesc Silbot.leaderReading.sensing w.init))
    (t : ℕ) (i : Fin w.n) : (shapes w r t i).head = (w.init i).head := by
  exact (inv_all hw r t).1 i

/-- Under LESC the occupied and semi-occupied nodes are always the start's occupied nodes. -/
theorem support_const {w : MatterInstance} (hw : Start w) (r : Silbot.Run (Fin w.n))
    (hph : Silbot.Phased r (r.state lesc Silbot.leaderReading.sensing w.init))
    (t : ℕ) : Silbot.support (shapes w r t) = w.occupied := by
  rw [Silbot.support_eq_occupiedNodes]
  obtain ⟨ha, hb, -⟩ := inv_all hw r t
  ext x
  constructor
  · rintro ⟨i, hi⟩
    change x ∈ ((st w r t).shape i).occupied at hi
    cases ht : ((st w r t).shape i).tail with
    | none =>
      rw [Amp.occupied_of_contracted _ ht, Finset.mem_singleton, ha i] at hi
      subst hi
      exact ⟨i, Amp.mem_occupied_head _⟩
    | some q =>
      rw [Amp.occupied_of_expanded _ q ht, Finset.mem_insert, Finset.mem_singleton, ha i] at hi
      rcases hi with h | h
      · exact ⟨i, by rw [h]; exact Amp.mem_occupied_head _⟩
      · obtain ⟨k, hk⟩ := hb i q ht
        exact ⟨k, by rw [h, ← hk]; exact Amp.mem_occupied_head _⟩
  · rintro ⟨i, hi⟩
    rw [Amp.occupied_of_contracted _ (hw.2.2.2 i), Finset.mem_singleton] at hi
    subst hi
    refine ⟨i, ?_⟩
    change (w.init i).head ∈ ((st w r t).shape i).occupied
    rw [← ha i]
    exact Amp.mem_occupied_head _

/-- At the start every particle is contracted. -/
theorem Cof_zero {w : MatterInstance} (hw : Start w) (r : Silbot.Run (Fin w.n)) :
    Cof w r 0 = w.occupied := by
  ext x
  constructor
  · rintro ⟨i, rfl, -⟩
    exact ⟨i, Amp.mem_occupied_head _⟩
  · rintro ⟨i, hi⟩
    rw [Amp.occupied_of_contracted _ (hw.2.2.2 i), Finset.mem_singleton] at hi
    exact ⟨i, hi.symm, hw.2.2.2 i⟩

/-- The contracted sets of a run of LESC form a stale-view trace. -/
theorem stale_trace {w : MatterInstance} (hw : Start w) (r : Silbot.Run (Fin w.n))
    (hph : Silbot.Phased r (r.state lesc Silbot.leaderReading.sensing w.init)) :
    ∃ T, StaleTrace (Cof w r) T := by
  refine ⟨tgt w r, fun t => ?_⟩
  obtain ⟨ha, -, hc⟩ := inv_all hw r t
  rcases step_shape hw r t with h | ⟨j, q, hcj, hpj, hadj, hfree, h⟩
  · left
    show contractedSet (st w r (t + 1)).shape = contractedSet (st w r t).shape
    rw [h]
  · right
    obtain ⟨-, s, hs, hq⟩ := hc j q hcj hpj
    have hjs : (st w r (t + 1)).shape j = ⟨(w.init j).head, some q⟩ := by
      rw [h, Function.update_self, ha j]
    refine ⟨(w.init j).head, q, s, hs, mem_of_contracted hw r t j hcj, ?_, tgt_eq hw r hjs,
      hq, ?_⟩
    · ext x
      constructor
      · rintro ⟨i, hi, hci⟩
        change ((st w r (t + 1)).shape i).head = x at hi
        change ((st w r (t + 1)).shape i).contracted at hci
        have hij : i ≠ j := by
          intro hij; rw [hij, hjs] at hci; cases hci
        have hi' : (st w r (t + 1)).shape i = (st w r t).shape i := by
          rw [h, Function.update_of_ne hij]
        rw [hi'] at hi hci
        refine ⟨⟨i, hi, hci⟩, ?_⟩
        rintro hx
        rw [Set.mem_singleton_iff, ← hi, ha i] at hx
        exact hij (head_inj hw hx)
      · rintro ⟨⟨i, hi, hci⟩, hx⟩
        change ((st w r t).shape i).head = x at hi
        change ((st w r t).shape i).contracted at hci
        have hij : i ≠ j := by
          intro hij
          apply hx
          rw [Set.mem_singleton_iff, ← hi, ha i, hij]
        have hi' : (st w r (t + 1)).shape i = (st w r t).shape i := by
          rw [h, Function.update_of_ne hij]
        refine ⟨i, ?_, ?_⟩
        · change ((st w r (t + 1)).shape i).head = x
          rw [hi']; exact hi
        · change ((st w r (t + 1)).shape i).contracted
          rw [hi']; exact hci
    · rintro ⟨hqC, hT⟩
      obtain ⟨t', k, hk⟩ := tgt_some r hT
      have hkq : (w.init k).head = q := by
        rw [← (inv_all hw r t').1 k, hk]
      have hkc : ¬ ((st w r t).shape k).contracted := by
        intro hkc
        apply hqC
        rw [← hkq]
        exact mem_of_contracted hw r t k hkc
      obtain ⟨y, hy⟩ : ∃ y, ((st w r t).shape k).tail = some y := by
        cases hty : ((st w r t).shape k).tail with
        | none => exact absurd hty hkc
        | some y => exact ⟨y, rfl⟩
      have hk' : (st w r t).shape k = ⟨q, some y⟩ := by
        rw [← hkq, ← ha k, ← hy]
      have hyp : y = (w.init j).head := tgt_unique hw r hk' hk
      apply hfree
      refine ⟨k, Or.inr ⟨?_, ?_⟩⟩
      · rw [hk']
      · rw [hk', ha j, hyp]

/-- An epoch that starts where some particle has a target removes a contracted node. -/
theorem epoch_progress {w : MatterInstance} (hw : Start w) (r : Silbot.Run (Fin w.n))
    (hph : Silbot.Phased r (r.state lesc Silbot.leaderReading.sensing w.init))
    {a b : ℕ} (he : Silbot.Epoch r a b) (hp : ∃ p q, q ∈ targets (Cof w r a) p) :
    Cof w r b ⊂ Cof w r a := by
  have anti : Antitone (Cof w r) := by
    obtain ⟨T, htr⟩ := stale_trace hw r hph
    apply antitone_nat_of_succ_le
    intro t
    rcases htr t with h | ⟨p, q, s, -, -, h, -⟩
    · exact h.le
    · rw [h]; exact Set.diff_subset
  have hsub : Cof w r b ⊆ Cof w r a := anti he.1.le
  refine Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => ?_⟩
  have hconst : ∀ u, a ≤ u → u ≤ b → Cof w r u = Cof w r a := by
    intro u hau hub
    apply Set.Subset.antisymm (anti hau)
    rw [← heq]; exact anti hub
  obtain ⟨p, q0, hq0⟩ := hp
  obtain ⟨j, hjp, hjc⟩ := hq0.1
  have hjp' : (w.init j).head = p := by
    rw [← (inv_all hw r a).1 j]; exact hjp
  subst hjp'
  obtain ⟨l, hl, m, hlm, hmb, hlook, hmove⟩ := he.2 j
  have hpl : (st w r l).pending j = none := (hph l j).1 hlook
  have hCl := hconst l hl (by omega)
  have hcl : ((st w r l).shape j).contracted :=
    contracted_of_mem hw r l j (by rw [hCl]; exact hq0.1)
  have hhl : ((st w r l).shape j).head = (w.init j).head := (inv_all hw r l).1 j
  have hdec := lesc_decision (st w r l).shape j (r.orient j) hcl
  have hCl' : contractedSet (st w r l).shape = Cof w r a := hCl
  rw [hCl', hhl] at hdec
  obtain ⟨q, hdq, hq⟩ : ∃ q, Silbot.resolve ((st w r l).shape j) (r.orient j)
      (lesc (Silbot.look Silbot.leaderReading.sensing (st w r l).shape j (r.orient j))) =
        Silbot.Decision.toward q ∧ q ∈ targets (Cof w r a) (w.init j).head := by
    cases hd : Silbot.resolve ((st w r l).shape j) (r.orient j)
        (lesc (Silbot.look Silbot.leaderReading.sensing (st w r l).shape j (r.orient j))) with
    | stay =>
      have h0 := hdec.1.mp hd
      rw [h0] at hq0
      exact absurd hq0 (Set.notMem_empty _)
    | toward q => exact ⟨q, rfl, hdec.2 q hd⟩
  have hpl1 : (st w r (l + 1)).pending j = some (Silbot.Decision.toward q) := by
    rw [st_succ, hlook]
    simp only [Silbot.State.step]
    rw [if_pos hpl]
    dsimp only
    rw [Function.update_self, hdq]
  have hex : ∃ u, l < u ∧ r.ev u = .move j := ⟨m, hlm, hmove⟩
  have hm1 : l < Nat.find hex := (Nat.find_spec hex).1
  have hm2 : r.ev (Nat.find hex) = .move j := (Nat.find_spec hex).2
  have hm3 : Nat.find hex ≤ m := Nat.find_min' hex ⟨hlm, hmove⟩
  have hpers : ∀ u, l + 1 ≤ u → u ≤ Nat.find hex →
      (st w r u).pending j = some (Silbot.Decision.toward q) := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => exact fun _ => hpl1
    | succ u hlu ih =>
      intro hu'
      have ihu := ih (by omega)
      have hne : r.ev u ≠ .move j := fun hev =>
        Nat.find_min hex (show u < Nat.find hex by omega) ⟨by omega, hev⟩
      rw [st_succ]
      cases hev : r.ev u with
      | idle => exact ihu
      | look k =>
        simp only [Silbot.State.step]
        split
        · next hk =>
          dsimp only
          by_cases hkj : j = k
          · rw [← hkj, ihu] at hk; cases hk
          · rw [Function.update_of_ne hkj]; exact ihu
        · exact ihu
      | move k =>
        have hkj : j ≠ k := by rintro rfl; exact hne hev
        rcases hpk : (st w r u).pending k with _ | a'
        · simp only [Silbot.State.step, hpk]; exact ihu
        · simp only [Silbot.State.step, hpk]
          rw [Function.update_of_ne hkj]; exact ihu
  set m' := Nat.find hex with hm'
  have hpm := hpers m' (by omega) le_rfl
  have hCm := hconst m' (by omega) (by omega)
  have hcm : ((st w r m').shape j).contracted :=
    contracted_of_mem hw r m' j (by rw [hCm]; exact hq0.1)
  have hhm : ((st w r m').shape j).head = (w.init j).head := (inv_all hw r m').1 j
  obtain ⟨hqC, hadj⟩ := target_mem hq
  have hfree : ¬ Silbot.edgeOccupied (st w r m').shape ((st w r m').shape j).head q := by
    rintro ⟨k, hk | hk⟩
    · have hkj : k = j := head_inj hw (by
        rw [← (inv_all hw r m').1 k, ← (inv_all hw r m').1 j, hk.1])
      rw [hkj] at hk
      have h1 : ((st w r m').shape j).tail = none := hcm
      rw [h1] at hk
      exact absurd hk.2 (by simp)
    · rw [← hCm] at hqC
      obtain ⟨k', hk', hkc'⟩ := hqC
      have hkk : k' = k := head_inj hw (by
        rw [← (inv_all hw r m').1 k, ← (inv_all hw r m').1 k']
        exact hk'.trans hk.1.symm)
      rw [hkk] at hkc'
      have h1 : ((st w r m').shape k).tail = none := hkc'
      rw [h1] at hk
      exact absurd hk.2 (by simp)
  have hnext : (st w r (m' + 1)).shape j = ⟨(w.init j).head, some q⟩ := by
    rw [st_succ, hm2]
    simp only [Silbot.State.step, hpm, Function.update_self]
    rw [Silbot.expand_on_free_edge _ j q hcm (by rw [hhm]; exact hadj) hfree, hhm]
  have hCn := hconst (m' + 1) (by omega) (by omega)
  have hcn : ((st w r (m' + 1)).shape j).contracted :=
    contracted_of_mem hw r (m' + 1) j (by rw [hCn]; exact hq0.1)
  rw [hnext] at hcn
  cases hcn

end

end MobilityMatters.Survey.LeaderElectionAmoebots.SilbotLesc
