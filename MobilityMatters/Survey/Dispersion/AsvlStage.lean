module

public import MobilityMatters.Survey.Dispersion.AsvlMove

@[expose] public section

/-!
# Asvl: the chase along routes (paper Lemmas 6–7, stage 3) — 12 Nov 2026

* `route_progress`: a pure lemma on routes — if every node before the first target keeps its
  pointer or becomes a target, and the old first target (or the node its new pointer names) is a
  target, the new route from any old route node meets a target no later than before.
* A leaderless group moves only along its node's pointer, surely at slot 2 (`noamax_move`); a
  node without a strongest leader keeps its pointer (`ptr_keep`).
* Stage 3: under **H3** (every strongest leader that is not alone reaches level `≥ i + 1` in the
  round), the targets `Tgt3` (a settled agent of level `≥ i + 1`, or a strongest leader) persist
  (`tgt3_step`), and a non-settled agent reaches a target node within `4 k` rounds (`chase3`).
-/

namespace MobilityMatters.Survey.Dispersion.Asvl

open Classical
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Dispersion.IDDFS (nb rv)

/-- At slot 2 a leaderless group whose non-settled agents are not stronger than the settled agent
leaves by the settled agent's pointer. -/
theorem zombieMove_slot2 (s : Rec) (all : Multiset (ℕ × Rec))
    (hle : ∀ z ∈ all, z.2.mode ≠ .S → z.2.lv ≤ s.lv) (hs : s.slot % 4 = 2) :
    zombieMove s all = some s.last := by
  unfold zombieMove
  by_cases h : ∀ z ∈ all, z.2.mode ≠ .S → z.2.lv < s.lv
  · rw [if_pos ⟨h, Or.inl hs⟩]
  · rw [if_neg (fun h' => h h'.1)]
    push_neg at h
    obtain ⟨z, hz, hzS, hzl⟩ := h
    rw [if_pos ⟨⟨z, hz, hzS, le_antisymm (hle z hz hzS) hzl⟩, hs⟩]

namespace ARun

variable {n D k : ℕ} {R : ARun n D k}

/-- The route of length `1` from a node is its pointer at that round. Used in `route_progress` and
`near_step` to turn one step along the route into one move along the pointer. -/
theorem route_one (t : ℕ) (x : Fin n) : R.route t x 1 = R.ptr t x := rfl

/-- **Progress along a route** (pure). -/
theorem route_progress {s s' : ℕ} {x : Fin n} {d e : ℕ} (T : Fin n → Prop)
    (hpre : ∀ j, j < d → T (R.route s x j) ∨
      R.ptr s' (R.route s x j) = R.ptr s (R.route s x j))
    (hend : ∃ j0, j0 ≤ e ∧ T (R.route s' (R.route s x d) j0)) :
    ∀ m, m ≤ d → ∃ j, j ≤ d - m + e ∧ T (R.route s' (R.route s x m) j) := by
  have key : ∀ q m, d - m = q → m ≤ d → ∃ j, j ≤ d - m + e ∧ T (R.route s' (R.route s x m) j) := by
    intro q
    induction q with
    | zero =>
      intro m hq hm
      have : m = d := by omega
      subst this
      obtain ⟨j0, hj0, hT⟩ := hend
      exact ⟨j0, by omega, hT⟩
    | succ q ih =>
      intro m hq hm
      rcases hpre m (by omega) with hT | hp
      · exact ⟨0, Nat.zero_le _, hT⟩
      · obtain ⟨j, hj, hT⟩ := ih (m + 1) (by omega) (by omega)
        refine ⟨j + 1, by omega, ?_⟩
        rw [show j + 1 = 1 + j by omega, route_add, route_one, hp, ← route_succ]
        exact hT
  exact fun m hm => key _ m rfl hm

/-- A non-settled agent on a node without a strongest leader shares it with a settled agent. -/
theorem set_of_noA (hn : 2 ≤ n) {t : ℕ} {a : Fin k} (ha : ¬ R.IsSet t a)
    (hno : amaxL (R.nodeE t (R.pos t a)) = none) : R.SetN t (R.pos t a) := by
  by_contra hns
  have hno' : ∀ c, R.pos t c = R.pos t a → ¬ R.IsSet t c := fun c hc hcs => hns ⟨c, hcs, hc⟩
  cases hm : (R.rc t a).mode with
  | S => exact ha hm
  | L =>
    obtain ⟨l, hl⟩ := R.v1 (R.core_all hn t).c2 rfl hm hno'
    rw [hno] at hl; cases hl
  | Z =>
    obtain ⟨b, hbp, hbZ, -⟩ := (R.core_all hn t).c2 a hm
    cases hbm : (R.rc t b).mode with
    | Z => exact hbZ hbm
    | S => exact hno' b hbp hbm
    | L =>
      obtain ⟨l, hl⟩ := R.v1 (R.core_all hn t).c2 hbp hbm hno'
      rw [hno] at hl; cases hl

/-- **A leaderless group moves only along its node's pointer, and surely at slot 2.** -/
theorem noamax_move (hn : 2 ≤ n) {t : ℕ} {a : Fin k} (ha : ¬ R.IsSet t a)
    (hno : amaxL (R.nodeE t (R.pos t a)) = none) :
    (R.pos (t + 1) a = R.pos t a ∨ R.pos (t + 1) a = R.ptr t (R.pos t a)) ∧
      (t % 4 = 2 → R.pos (t + 1) a = R.ptr t (R.pos t a)) := by
  obtain ⟨s, hs, hsp⟩ := set_of_noA hn ha hno
  have hso : settledOf (R.nodeE t (R.pos t a)) = some (R.rc t s) := by
    rw [← hsp]; exact R.settledOf_node hs
  have hmv : R.pos (t + 1) a = mvA R.G (R.pos t a)
      (moveOf (R.G.degree (R.pos t a)) (R.nodeE t (R.pos t a))) := by
    rw [(R.hstep t a).1, R.move_eq ha]
  have hptr : R.ptr t (R.pos t a) = nb R.G (R.pos t a) (R.rc t s).last := by
    rw [← hsp]; exact ptr_eq hs
  refine ⟨?_, ?_⟩
  · rcases moveOf_noamax_S hno hso with h | h <;> rw [hmv, h]
    · left; rfl
    · right; rw [hptr]; rfl
  · intro h2
    have hsa : s ≠ a := fun e => by subst e; exact ha hs
    have hcard := R.card_nodeE hsa hsp rfl
    have hmax := R.settled_max (R.core_all hn t).c2 hs (by rw [hsp]; exact hno)
    have hle : ∀ z ∈ R.nodeE t (R.pos t a), z.2.mode ≠ .S → z.2.lv ≤ (R.rc t s).lv := by
      intro z hz _
      obtain ⟨y, hy, rfl⟩ := R.mem_nodeE_sig.mp hz
      have := lv_le_of_strLe (hmax y (by rw [hy, hsp]))
      rw [R.sig_settled hs] at this
      exact this
    have hzm : zombieMove (R.rc t s) (R.nodeE t (R.pos t a)) = some (R.rc t s).last :=
      zombieMove_slot2 _ _ hle (by rw [R.slot_eq]; omega)
    have : moveOf (R.G.degree (R.pos t a)) (R.nodeE t (R.pos t a)) = some (R.rc t s).last := by
      unfold moveOf; rw [hno, hso]; simp only; rw [if_pos hcard, hzm]
    rw [hmv, this, hptr]; rfl

/-- A settled node without a strongest leader keeps its pointer. -/
theorem ptr_keep {t : ℕ} {v : Fin n} (hv : R.SetN t v)
    (hno : amaxL (R.nodeE t v) = none) : R.ptr (t + 1) v = R.ptr t v := by
  obtain ⟨c, hc, hcp⟩ := hv
  subst hcp
  have hcS' : (eff (R.lab c, R.rc t c)).2.mode = .S := by rw [eff_mode]; exact hc
  have he := eff_settled (x := (R.lab c, R.rc t c)) hc
  obtain ⟨-, -, c3⟩ := ruleCore_settled_plain (deg := R.G.degree (R.pos t c))
    (arr := rv R.G (R.pos t c)) (O := (obsA R.lab (R.pos t) (R.rc t) c).map eff) hcS'
    (Or.inl (by rw [R.allE_node]; exact hno))
  rw [← R.rc_succ, he] at c3
  have h1 := R.set_step hc
  rw [← h1.2, ptr_eq h1.1, h1.2, c3, ptr_eq hc]

/-! ## Stage 3 -/

variable (R)

/-- Stage-3 target: a settled agent of level `≥ i + 1`, or a strongest leader. -/
def Tgt3 (i s : ℕ) (v : Fin n) : Prop :=
  (∃ c, R.IsSet s c ∧ R.pos s c = v ∧ i + 1 ≤ (R.rc s c).lv) ∨ R.HasA s v

/-- **H3**: every strongest leader that is not alone reaches level `≥ i + 1` in the round. -/
def H3 (i s : ℕ) : Prop :=
  ∀ b, amaxL (R.nodeE s (R.pos s b)) = some (R.lab b, R.sig s b) → ¬ R.Alone s b →
    i + 1 ≤ (R.rc (s + 1) b).lv

variable {R}

/-- **Stage-3 targets persist.** -/
theorem tgt3_step (hn : 2 ≤ n) {i s : ℕ} (hH : R.H3 i s) {v : Fin n} (hT : R.Tgt3 i s v) :
    R.Tgt3 i (s + 1) v := by
  rcases hT with ⟨c, hc, hcp, hcl⟩ | ⟨l, hl⟩
  · left
    exact ⟨c, (R.set_step hc).1, (R.set_step hc).2.trans hcp, hcl.trans (lv_succ_ge (R := R) s c)⟩
  · obtain ⟨X, hXp, rfl, hXm, -⟩ := R.amax_agent hl
    have hl' : amaxL (R.nodeE s (R.pos s X)) = some (R.lab X, R.sig s X) := by rw [hXp]; exact hl
    by_cases hA : R.Alone s X
    · have hXS : ¬ R.IsSet s X := by unfold IsSet; rw [hXm]; decide
      obtain ⟨hst, hm1, -⟩ := alone_stays hn hXS hA
      right
      refine R.v1 (R.core_all hn (s + 1)).c2 (by rw [hst, hXp]) hm1 ?_
      intro c hcp hcs
      have h0 := R.set_pos hcs
      have h1 : R.pos s c = R.pos s X := by rw [← h0, hcp, hXp]
      have := hA c h1
      subst this
      unfold IsSet at hcs; rw [hm1] at hcs; cases hcs
    · have hlv := hH X hl' hA
      obtain ⟨f1, f2, -⟩ := R.amax_facts hl'
      left
      by_cases hset : ∃ c, R.IsSet s c ∧ R.pos s c = R.pos s X
      · obtain ⟨c, hc, hcp⟩ := hset
        have hcX : c ≠ X := fun e => by subst e; unfold IsSet at hc; rw [hXm] at hc; cases hc
        obtain ⟨e1, -⟩ := R.set_next hc (by rw [hcp]; exact hl') (by
          rw [hcp]; exact R.card_nodeE hcX hcp rfl)
        refine ⟨c, (R.set_step hc).1, by rw [(R.set_step hc).2, hcp, hXp], ?_⟩
        rw [e1, hcp, ← f2, R.sig_lv]; exact hlv
      · push_neg at hset
        unfold Alone at hA; push_neg at hA
        obtain ⟨a, hap, haX⟩ := hA
        obtain ⟨c, -, hc1, hce, -, hcp1⟩ := settle_exists hn
          (⟨hXm, f1, rfl⟩ : R.SurvW X (R.rc (s + 1) X).lv s) hset ⟨a, haX, hap⟩
        exact ⟨c, hc1, by rw [hcp1, hXp], by rw [hce.1]; exact hlv⟩

/-- The route from a node without a target, up to its first target, runs through settled nodes
without a strongest leader. -/
theorem route_prefix (hn : 2 ≤ n) {i s : ℕ} {x : Fin n} (hx : R.SetN s x) {d : ℕ}
    (hd : ∀ j, j < d → ¬ R.Tgt3 i s (R.route s x j)) :
    ∀ j, j < d → R.SetN s (R.route s x j) ∧ amaxL (R.nodeE s (R.route s x j)) = none := by
  have noA : ∀ j, j < d → amaxL (R.nodeE s (R.route s x j)) = none := by
    intro j hj
    cases h : amaxL (R.nodeE s (R.route s x j)) with
    | none => rfl
    | some l => exact absurd (Or.inr ⟨l, h⟩) (hd j hj)
  intro j
  induction j with
  | zero => intro hj; exact ⟨hx, noA 0 hj⟩
  | succ j ih =>
    intro hj
    obtain ⟨⟨c, hc, hcp⟩, -⟩ := ih (by omega)
    have hA1 : ∀ m, m < d → ¬ R.HasA s (R.route s x m) := fun m hm ⟨l, hl⟩ => by
      rw [noA m hm] at hl; cases hl
    obtain ⟨c', hc', hc'p, -⟩ := route_stepA hn hc (by rw [hcp]; exact hA1 j (by omega))
      (by rw [hcp, ← route_succ]; exact hA1 (j + 1) hj)
    exact ⟨⟨c', hc', by rw [hc'p, hcp, route_succ]⟩, noA (j + 1) hj⟩

variable (R) in
/-- A target within `D` steps on the route from `z`'s node. -/
def Near (i s D : ℕ) (z : Fin k) : Prop := ∃ j, j ≤ D ∧ R.Tgt3 i s (R.route s (R.pos s z) j)

/-- **One round of the stage-3 chase.** -/
theorem near_step (hn : 2 ≤ n) {i s D : ℕ} (hH : R.H3 i s) {z : Fin k} (hz : ¬ R.IsSet s z)
    (hzT : ¬ R.Tgt3 i s (R.pos s z)) (hN : R.Near i s D z) :
    R.Near i (s + 1) D z ∧ (s % 4 = 2 → R.Near i (s + 1) (D - 1) z) := by
  classical
  have hex : ∃ j, R.Tgt3 i s (R.route s (R.pos s z) j) := by
    obtain ⟨j, -, hj⟩ := hN; exact ⟨j, hj⟩
  set d := Nat.find hex with hd
  have hdT : R.Tgt3 i s (R.route s (R.pos s z) d) := Nat.find_spec hex
  have hdD : d ≤ D := by
    obtain ⟨j, hjD, hj⟩ := hN; exact (Nat.find_min' hex hj).trans hjD
  have hmin : ∀ j, j < d → ¬ R.Tgt3 i s (R.route s (R.pos s z) j) := fun j hj =>
    Nat.find_min hex hj
  have hd1 : 1 ≤ d := by
    by_contra h0
    have : d = 0 := by omega
    rw [this] at hdT; exact hzT hdT
  have hnoA : amaxL (R.nodeE s (R.pos s z)) = none := by
    cases h : amaxL (R.nodeE s (R.pos s z)) with
    | none => rfl
    | some l => exact absurd (Or.inr ⟨l, h⟩) hzT
  have hpre := route_prefix hn (set_of_noA hn hz hnoA) hmin
  have hprog := route_progress (s := s) (s' := s + 1) (x := R.pos s z) (d := d) (e := 0)
    (R.Tgt3 i (s + 1)) (fun j hj => Or.inr (ptr_keep (hpre j hj).1 (hpre j hj).2))
    ⟨0, le_rfl, tgt3_step hn hH hdT⟩
  obtain ⟨hmv, hmv2⟩ := noamax_move hn hz hnoA
  have h0 : R.Near i (s + 1) d z ∨ (R.pos (s + 1) z = R.ptr s (R.pos s z) ∧
      R.Near i (s + 1) (d - 1) z) := by
    rcases hmv with h | h
    · left
      obtain ⟨j, hj, hT⟩ := hprog 0 (Nat.zero_le _)
      exact ⟨j, by omega, by rw [h]; exact hT⟩
    · right
      refine ⟨h, ?_⟩
      obtain ⟨j, hj, hT⟩ := hprog 1 hd1
      exact ⟨j, by omega, by rw [h, ← route_one]; exact hT⟩
  refine ⟨?_, fun h2 => ?_⟩
  · rcases h0 with ⟨j, hj, hT⟩ | ⟨-, j, hj, hT⟩
    · exact ⟨j, by omega, hT⟩
    · exact ⟨j, by omega, hT⟩
  · obtain ⟨j, hj, hT⟩ := hprog 1 hd1
    exact ⟨j, by omega, by rw [hmv2 h2, ← route_one]; exact hT⟩

/-- **The stage-3 chase**: under H3, a non-settled agent reaches, within `4 k + 3` rounds, a
round in which it is settled or stands on a target node. -/
theorem chase3 (hn : 2 ≤ n) {i t : ℕ} (hH : ∀ s, t ≤ s → R.H3 i s) (z : Fin k) :
    ∃ s, t ≤ s ∧ s ≤ t + 4 * k + 3 ∧ (R.IsSet s z ∨ R.Tgt3 i s (R.pos s z)) := by
  by_contra hcon
  push_neg at hcon
  have hc : ∀ s, t ≤ s → s ≤ t + 4 * k + 3 → ¬ R.IsSet s z ∧ ¬ R.Tgt3 i s (R.pos s z) := by
    intro s h1 h2
    have := hcon s h1 h2
    exact ⟨fun h => this.1 h, fun h => this.2 h⟩
  -- the start: a target within `k` steps
  have hN0 : R.Near i t k z := by
    obtain ⟨hz0, hT0⟩ := hc t le_rfl (by omega)
    have hnoA : amaxL (R.nodeE t (R.pos t z)) = none := by
      cases h : amaxL (R.nodeE t (R.pos t z)) with
      | none => rfl
      | some l => exact absurd (Or.inr ⟨l, h⟩) hT0
    obtain ⟨j, hj, hA⟩ := route_amax hn t (Or.inl (set_of_noA hn hz0 hnoA))
    exact ⟨j, hj, Or.inr hA⟩
  -- four rounds: one step closer
  have h4 : ∀ q, q ≤ k → R.Near i (t + 4 * q) (k - q) z := by
    intro q
    induction q with
    | zero => intro _; simpa using hN0
    | succ q ih =>
      intro hq
      have hN := ih (by omega)
      have st : ∀ r, r < 4 → ∀ D, R.Near i (t + 4 * q + r) D z →
          R.Near i (t + 4 * q + r + 1) D z ∧
            ((t + 4 * q + r) % 4 = 2 → R.Near i (t + 4 * q + r + 1) (D - 1) z) := by
        intro r hr D hD
        obtain ⟨hzs, hzt⟩ := hc (t + 4 * q + r) (by omega) (by omega)
        exact near_step hn (hH _ (by omega)) hzs hzt hD
      have e4 : t + 4 * (q + 1) = t + 4 * q + 3 + 1 := by ring
      rw [e4]
      have a0 := st 0 (by omega) _ (by simpa using hN)
      have a1 := st 1 (by omega) _ (by simpa using a0.1)
      have a2 := st 2 (by omega) _ (by simpa using a1.1)
      have a3 := st 3 (by omega) _ (by simpa using a2.1)
      have hmod : (t + 4 * q) % 4 = 0 ∨ (t + 4 * q) % 4 = 1 ∨ (t + 4 * q) % 4 = 2 ∨
          (t + 4 * q) % 4 = 3 := by omega
      rcases hmod with h | h | h | h
      · -- slot 2 at r = 2
        have b2 := a2.2 (by omega)
        have b3 := (st 3 (by omega) _ (by simpa using b2)).1
        simpa [show k - (q + 1) = k - q - 1 by omega] using b3
      · have b1 := a1.2 (by omega)
        have b2 := (st 2 (by omega) _ (by simpa using b1)).1
        have b3 := (st 3 (by omega) _ (by simpa using b2)).1
        simpa [show k - (q + 1) = k - q - 1 by omega] using b3
      · have b0 := a0.2 (by omega)
        have b1 := (st 1 (by omega) _ (by simpa using b0)).1
        have b2 := (st 2 (by omega) _ (by simpa using b1)).1
        have b3 := (st 3 (by omega) _ (by simpa using b2)).1
        simpa [show k - (q + 1) = k - q - 1 by omega] using b3
      · have b3 := a3.2 (by omega)
        simpa [show k - (q + 1) = k - q - 1 by omega] using b3
  obtain ⟨j, hj, hT⟩ := h4 k le_rfl
  have hj0 : j = 0 := by omega
  rw [hj0] at hT
  exact (hc (t + 4 * k) (by omega) (by omega)).2 hT

/-! ## From the chase to the next phase -/

/-- Settled or virtual level `≥ X`: kept forever. -/
theorem ok_step (hn : 2 ≤ n) {X s : ℕ} {a : Fin k} (h : R.IsSet s a ∨ R.VLge X s a) :
    R.IsSet (s + 1) a ∨ R.VLge X (s + 1) a := by
  by_cases hs : R.IsSet s a
  · exact Or.inl (R.set_step hs).1
  · rcases h with h | h
    · exact absurd h hs
    · exact Or.inr (R.vl_mono (R.core_all hn s) hs h)

/-- The "settled or virtual level `≥ X`" property persists for all later rounds: iterating `ok_step`
by induction on the round. Used in `stage3_good` to carry the property up to the final round. -/
theorem ok_mono (hn : 2 ≤ n) {X s : ℕ} {a : Fin k} (h : R.IsSet s a ∨ R.VLge X s a) :
    ∀ s', s ≤ s' → R.IsSet s' a ∨ R.VLge X s' a := by
  intro s' hs'
  induction s', hs' using Nat.le_induction with
  | base => exact h
  | succ s' _ ih => exact ok_step hn ih

/-- A strongest leader that is not alone, and the agents with it, have virtual level `≥ i + 1`
in the next round (H3 and cohesion). -/
theorem amax_next_vl (hn : 2 ≤ n) {i s : ℕ} (hH : R.H3 i s) {K a : Fin k}
    (hl : amaxL (R.nodeE s (R.pos s K)) = some (R.lab K, R.sig s K)) (hK : ¬ R.Alone s K)
    (ha : ¬ R.IsSet s a) (hap : R.pos s a = R.pos s K) :
    R.IsSet (s + 1) a ∨ R.VLge (i + 1) (s + 1) a := by
  have hlv := hH K hl hK
  have hKm := (R.amax_facts hl).1
  have hKS : ¬ R.IsSet s K := by
    unfold IsSet; rw [← R.sig_mode, (amaxL_spec hl).2.1]; decide
  by_cases ha1 : R.IsSet (s + 1) a
  · exact Or.inl ha1
  · right
    exact ⟨K, (R.cohesion hKS ha hap.symm), hlv⟩

/-- **On a stage-3 target**, a non-settled agent is settled or has virtual level `≥ i + 1` in the
next round, unless it is alone (a waiting leader). -/
theorem after_target (hn : 2 ≤ n) {i s : ℕ} (hH : R.H3 i s) {z : Fin k} (hz : ¬ R.IsSet s z)
    (hT : R.Tgt3 i s (R.pos s z)) :
    R.Alone s z ∨ R.IsSet (s + 1) z ∨ R.VLge (i + 1) (s + 1) z := by
  rcases hT with ⟨c, hc, hcp, hcl⟩ | ⟨l, hl⟩
  · right; exact ok_step hn (Or.inr ⟨c, hcp, hcl⟩)
  · obtain ⟨K, hKp, rfl, -, -⟩ := R.amax_agent hl
    have hl' : amaxL (R.nodeE s (R.pos s K)) = some (R.lab K, R.sig s K) := by rw [hKp]; exact hl
    by_cases hK : R.Alone s K
    · left
      have hzK : z = K := hK z hKp.symm
      subst hzK; exact hK
    · right; exact amax_next_vl hn hH hl' hK hz hKp.symm

/-- **A waiting leader that gets company** stays where it is in that round and is settled or has
virtual level `≥ i + 1` in the next. -/
theorem woken (hn : 2 ≤ n) {i s : ℕ} (hH : R.H3 i (s + 1)) {a : Fin k} (ha : ¬ R.IsSet s a)
    (hA : R.Alone s a) (hA1 : ¬ R.Alone (s + 1) a) :
    R.pos (s + 2) a = R.pos (s + 1) a ∧ (R.IsSet (s + 2) a ∨ R.VLge (i + 1) (s + 2) a) := by
  obtain ⟨hst, hm1, -⟩ := alone_stays hn ha hA
  have hno : ∀ c, R.pos (s + 1) c = R.pos (s + 1) a → ¬ R.IsSet (s + 1) c := by
    intro c hcp hcs
    have h0 := R.set_pos hcs
    have : c = a := hA c (by rw [← h0, hcp, hst])
    subst this
    unfold IsSet at hcs; rw [hm1] at hcs; cases hcs
  obtain ⟨l, hl⟩ := R.v1 (R.core_all hn (s + 1)).c2 rfl hm1 hno
  obtain ⟨K, hKp, rfl, hKm, -⟩ := R.amax_agent hl
  have hl' : amaxL (R.nodeE (s + 1) (R.pos (s + 1) K)) =
      some (R.lab K, R.sig (s + 1) K) := by rw [hKp]; exact hl
  have ha1 : ¬ R.IsSet (s + 1) a := by unfold IsSet; rw [hm1]; decide
  have hmove : R.pos (s + 2) a = R.pos (s + 1) a := by
    rw [(R.hstep (s + 1) a).1, R.move_eq ha1, moveOf_amax_noS hl
      (R.settledOf_node_none (fun c hc hcs => hno c hc hcs))]
    rfl
  refine ⟨hmove, ?_⟩
  have hK : ¬ R.Alone (s + 1) K := by
    intro hKA
    apply hA1
    intro b hb
    have h1 := hKA b (hb.trans hKp.symm)
    have h2 := hKA a hKp.symm
    rw [h1, h2]
  exact amax_next_vl hn hH hl' hK ha1 hKp.symm

/-- An agent that moves in a round was neither settled nor alone. -/
theorem moved_not (hn : 2 ≤ n) {s : ℕ} {b : Fin k} (hb : R.pos (s + 1) b ≠ R.pos s b) :
    ¬ R.IsSet s b ∧ ¬ R.Alone s b := by
  refine ⟨fun h => hb (R.set_step h).2, fun hA => ?_⟩
  have hbS : ¬ R.IsSet s b := fun h => hb (R.set_step h).2
  exact hb (alone_stays hn hbS hA).1

/-- **Stage 3 ends the phase**: under H3 from `t` on, `Good (i + 1)` holds at `t + 4 k + 6`. -/
theorem stage3_good (hn : 2 ≤ n) {i t : ℕ} (hH : ∀ s, t ≤ s → R.H3 i s) :
    R.Good (i + 1) (t + 4 * k + 5 + 1) := by
  set T' := t + 4 * k + 5 with hT'
  -- every agent is OK by `T'`, or alone at some round of the chase window
  have hstat : ∀ a, (R.IsSet T' a ∨ R.VLge (i + 1) T' a) ∨
      ∃ s, t ≤ s ∧ s ≤ t + 4 * k + 3 ∧ ¬ R.IsSet s a ∧ R.Alone s a := by
    intro a
    obtain ⟨s, hs1, hs2, hsa⟩ := chase3 hn hH a
    rcases hsa with hset | htg
    · left; exact ok_mono hn (Or.inl hset) T' (by omega)
    · by_cases hset : R.IsSet s a
      · left; exact ok_mono hn (Or.inl hset) T' (by omega)
      · rcases after_target hn (hH s hs1) hset htg with hA | hok
        · right; exact ⟨s, hs1, hs2, hset, hA⟩
        · left; exact ok_mono hn hok T' (by omega)
  -- a waiting leader at `s` that is not alone at `u > s` was woken at some round `w + 1 ≤ u`,
  -- did not move in that round, and is OK at `w + 2`
  have hwake : ∀ a s, t ≤ s → ¬ R.IsSet s a → R.Alone s a → ∀ u, s ≤ u → ¬ R.Alone u a →
      ∃ w, s ≤ w ∧ w < u ∧ R.pos (w + 2) a = R.pos (w + 1) a ∧
        (R.IsSet (w + 2) a ∨ R.VLge (i + 1) (w + 2) a) ∧ ∀ v, s ≤ v → v ≤ w → R.Alone v a := by
    intro a s hs ha hA u hsu hu
    have hex : ∃ m, ¬ R.Alone (s + m) a :=
      ⟨u - s, by rw [show s + (u - s) = u by omega]; exact hu⟩
    have hm0 : Nat.find hex ≠ 0 := by
      intro h0; have := Nat.find_spec hex; rw [h0, add_zero] at this; exact this hA
    have hmin : ∀ m', m' < Nat.find hex → R.Alone (s + m') a := fun m' h => by
      have := Nat.find_min hex h; push_neg at this; exact this
    have hmu : s + Nat.find hex ≤ u := by
      have := Nat.find_min' hex (show ¬ R.Alone (s + (u - s)) a by
        rw [show s + (u - s) = u by omega]; exact hu)
      omega
    have hnS : ∀ m', m' < Nat.find hex → ¬ R.IsSet (s + m') a := by
      intro m' hm'
      induction m' with
      | zero => simpa using ha
      | succ m' ih =>
        have h1 := alone_stays hn (ih (by omega)) (hmin m' (by omega))
        unfold IsSet; rw [show s + (m' + 1) = s + m' + 1 by omega, h1.2.1]; decide
    obtain ⟨hmv, hok⟩ := woken hn (hH (s + (Nat.find hex - 1) + 1) (by omega))
      (hnS (Nat.find hex - 1) (by omega)) (hmin (Nat.find hex - 1) (by omega))
      (by rw [show s + (Nat.find hex - 1) + 1 = s + Nat.find hex by omega]
          exact Nat.find_spec hex)
    refine ⟨s + (Nat.find hex - 1), by omega, by omega, hmv, hok, fun v hv1 hv2 => ?_⟩
    have := hmin (v - s) (by omega)
    rwa [show s + (v - s) = v by omega] at this
  intro a haT
  by_cases hAT : R.Alone (T' + 1) a
  · exact Or.inl hAT
  right
  rcases hstat a with hok | ⟨s, hs1, hs2, has, hA⟩
  · rcases ok_step hn hok with h | h
    · exact absurd h haT
    · exact h
  · obtain ⟨w, hw1, hw2, hwm, hwok, hwal⟩ := hwake a s hs1 has hA (T' + 1) (by omega) hAT
    by_cases hwT : w + 2 ≤ T' + 1
    · rcases ok_mono hn hwok (T' + 1) hwT with h | h
      · exact absurd h haT
      · exact h
    · -- woken at `T' + 1`: the waker came from elsewhere
      have hal : R.Alone T' a := hwal T' (by omega) (by omega)
      have haS : ¬ R.IsSet T' a := fun h => haT (R.set_step h).1
      have hst := (alone_stays hn haS hal).1
      obtain ⟨b, hbp, hba⟩ : ∃ b, R.pos (T' + 1) b = R.pos (T' + 1) a ∧ b ≠ a := by
        unfold Alone at hAT; push_neg at hAT; exact hAT
      have hbmv : R.pos (T' + 1) b ≠ R.pos T' b := by
        intro h
        exact hba (hal b (by rw [← h, hbp, hst]))
      obtain ⟨hbS, hbA⟩ := moved_not hn hbmv
      have hbok : R.IsSet T' b ∨ R.VLge (i + 1) T' b := by
        rcases hstat b with h | ⟨s', hs'1, hs'2, hbs', hbA'⟩
        · exact h
        · obtain ⟨w', hw'1, hw'2, hw'm, hw'ok, -⟩ := hwake b s' hs'1 hbs' hbA' T' (by omega) hbA
          by_cases hw'T : w' + 2 ≤ T'
          · exact ok_mono hn hw'ok T' hw'T
          · exfalso
            have hw'e : w' + 1 = T' := by omega
            apply hbmv
            rw [← hw'e, hw'm]
      rcases hbok with h | h
      · exact absurd h hbS
      · obtain ⟨c, hcp, hcl⟩ := R.vl_mono (R.core_all hn T') hbS h
        exact ⟨c, by rw [hcp, hbp], hcl⟩

/-! ## Stage 2 -/

variable (R)

/-- **No weak leaderless group of virtual level `i`** (no β2 agent): on a node without a
strongest leader, a non-settled agent not alone and of virtual level `≤ i` shares the node with a
non-settled agent of level `≥ i`. -/
def NoB2 (i s : ℕ) : Prop :=
  ∀ a, ¬ R.IsSet s a → amaxL (R.nodeE s (R.pos s a)) = none → ¬ R.VLge (i + 1) s a →
    ¬ R.Alone s a → ∃ z, R.pos s z = R.pos s a ∧ ¬ R.IsSet s z ∧ i ≤ (R.rc s z).lv

/-- The phase bound of one leader at one level. -/
def Bnd : ℕ := 5 * min (∑ u, R.G.degree u) (min (k * D) (k * k)) + 5

variable {R}

/-- If a leader `L` survives at level `i` during `T` consecutive rounds from `t₀`, it is active in at
most `Bnd` of them. This repackages `active_bound` (three bounds) into the minimum that defines
`Bnd`. Used in `stage2`. -/
theorem act_le_Bnd (hn : 2 ≤ n) {L : Fin k} {i t₀ T : ℕ}
    (hsv : ∀ j, j < T → R.Surv L i (t₀ + j)) :
    ((Finset.range T).filter (fun j => R.Act L (t₀ + j))).card ≤ R.Bnd := by
  obtain ⟨h1, h2, h3⟩ := active_bound hn hsv
  unfold Bnd
  rcases min_cases (∑ u, R.G.degree u) (min (k * D) (k * k)) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
  · exact h1
  · rcases min_cases (k * D) (k * k) with ⟨e', -⟩ | ⟨e', -⟩ <;> rw [e'] <;> assumption

/-- A strongest leader that is not alone has level `≥ i` under `Good i`. -/
theorem lv_ge_of_amax {i s : ℕ} (hG : R.Good i s) {b : Fin k}
    (hl : amaxL (R.nodeE s (R.pos s b)) = some (R.lab b, R.sig s b)) (hA : ¬ R.Alone s b) :
    i ≤ (R.rc s b).lv := by
  have hbL : (R.rc s b).mode = .L := by rw [← R.sig_mode]; exact (amaxL_spec hl).2.1
  have hbS : ¬ R.IsSet s b := by unfold IsSet; rw [hbL]; decide
  rcases hG b hbS with h | ⟨c, hcp, hcl⟩
  · exact absurd h hA
  · obtain ⟨M, hMp, hMe, -, hmax⟩ := R.amax_agent hl
    have : M = b := R.hlab (congrArg Prod.fst hMe).symm
    subst this
    have := lv_le_of_strLe (hmax c hcp)
    rw [R.sig_lv, R.sig_lv] at this
    omega

/-- **A wake-up after stage 1**: a waiting leader of level `≤ i` that gets company does not stay
a leader of level `≤ i` (the company brings a non-settled agent of level `≥ i`). -/
theorem wake_rise (hn : 2 ≤ n) {i s : ℕ} (hG : R.Good i s) (hB : R.NoB2 i s) {b : Fin k}
    (hbS : ¬ R.IsSet s b) (hA : R.Alone s b) (hA1 : ¬ R.Alone (s + 1) b)
    (hlv : (R.rc s b).lv ≤ i) :
    ¬ ((R.rc (s + 2) b).mode = .L ∧ (R.rc (s + 2) b).lv ≤ i) := by
  obtain ⟨hst, hm1, hlv1⟩ := alone_stays hn hbS hA
  obtain ⟨a, hap, hab⟩ : ∃ a, R.pos (s + 1) a = R.pos (s + 1) b ∧ a ≠ b := by
    unfold Alone at hA1; push_neg at hA1; exact hA1
  have hamv : R.pos (s + 1) a ≠ R.pos s a := fun h => hab (hA a (by rw [← h, hap, hst]))
  obtain ⟨haS, haA⟩ := moved_not hn hamv
  -- a non-settled agent `X ≠ b` of level `≥ i` arrives with `a`
  have hX : ∃ X, X ≠ b ∧ R.pos (s + 1) X = R.pos (s + 1) b ∧ ¬ R.IsSet (s + 1) X ∧
      i ≤ (R.rc (s + 1) X).lv := by
    -- no settled agent on `b`'s node at `s + 1`
    have hnoS : ∀ c, R.pos (s + 1) c = R.pos (s + 1) b → ¬ R.IsSet (s + 1) c := by
      intro c hcp hcs
      have h0 := R.set_pos hcs
      have : c = b := hA c (by rw [← h0, hcp, hst])
      subst this
      unfold IsSet at hcs; rw [hm1] at hcs; cases hcs
    have hXof : ∀ X, R.pos s X = R.pos s a → ¬ R.IsSet s X → i ≤ (R.rc s X).lv →
        ∃ X, X ≠ b ∧ R.pos (s + 1) X = R.pos (s + 1) b ∧ ¬ R.IsSet (s + 1) X ∧
          i ≤ (R.rc (s + 1) X).lv := by
      intro X hXp hXS hXl
      have hXp1 : R.pos (s + 1) X = R.pos (s + 1) b := by rw [R.cohesion hXS haS hXp, hap]
      refine ⟨X, fun e => ?_, hXp1, fun h => hnoS X hXp1 h, hXl.trans (lv_succ_ge (R := R) s X)⟩
      subst e; exact hamv (by rw [← R.cohesion hXS haS hXp, hst, hXp])
    rcases hl : amaxL (R.nodeE s (R.pos s a)) with _ | l
    · by_cases hV : R.VLge (i + 1) s a
      · obtain ⟨c, hcp, hcl⟩ := R.vl_mono (R.core_all hn s) haS hV
        refine ⟨c, fun e => ?_, by rw [hcp, hap], fun h => hnoS c (by rw [hcp, hap]) h, by omega⟩
        subst e
        have := lv_succ_ge (R := R) s c
        rw [hlv1] at hcl; omega
      · obtain ⟨z, hzp, hzS, hzl⟩ := hB a haS hl hV haA
        exact hXof z hzp hzS hzl
    · obtain ⟨A, hAp, rfl, hAm, hAmax⟩ := R.amax_agent hl
      have hAS : ¬ R.IsSet s A := by unfold IsSet; rw [hAm]; decide
      rcases hG a haS with h | ⟨c, hcp, hcl⟩
      · exact absurd h haA
      · have := lv_le_of_strLe (hAmax c hcp)
        rw [R.sig_lv, R.sig_lv] at this
        exact hXof A hAp hAS (by omega)
  obtain ⟨X, hXb, hXp, hXS, hXl⟩ := hX
  rintro ⟨hm2, hlv2⟩
  have hl1 := R.L_amax (R.core_all hn (s + 1)).c2 hm2
  obtain ⟨-, f2, -⟩ := R.amax_facts hl1
  obtain ⟨M, hMp, hMe, -, hmax⟩ := R.amax_agent hl1
  have : M = b := R.hlab (congrArg Prod.fst hMe).symm
  subst this
  have hXle := lv_le_of_strLe (hmax X hXp)
  rw [R.sig_lv, R.sig_lv] at hXle
  have hbl : (R.rc (s + 1) M).lv = i := by
    have := lv_succ_ge (R := R) (s + 1) M; omega
  rcases newLv_cases (R.lab M, R.sig (s + 1) M) (R.nodeE (s + 1) (R.pos (s + 1) M)) with h | ⟨h, -⟩
  · have hz : newLv (R.lab M, R.sig (s + 1) M) (R.nodeE (s + 1) (R.pos (s + 1) M)) ≠
        (R.lab M, R.sig (s + 1) M).2.lv := by
      unfold newLv
      rw [if_pos ⟨(R.lab X, R.sig (s + 1) X), R.mem_nodeE_sig.mpr ⟨X, hXp, rfl⟩,
        fun e => hXb (R.hlab e), by rw [R.sig_mode]; exact hXS, by
          show (R.sig (s + 1) X).lv = (R.sig (s + 1) M).lv
          rw [R.sig_lv, R.sig_lv]; omega⟩]
      omega
    exact hz h
  · have : (R.rc (s + 2) M).lv = (R.rc (s + 1) M).lv + 1 := by
      rw [← R.sig_lv, f2, h, R.sig_lv]
    omega

/-- **Stage 2**: once β2 is empty and `Good i` holds from `t₁` on, H3 holds from
`t₁ + Bnd` on. -/
theorem stage2 (hn : 2 ≤ n) {i t₁ : ℕ} (hG : ∀ s, t₁ ≤ s → R.Good i s)
    (hB : ∀ s, t₁ ≤ s → R.NoB2 i s) : ∀ s, t₁ + R.Bnd ≤ s → R.H3 i s := by
  intro s hs b hl hA
  by_contra hlt
  push_neg at hlt
  have hbL : (R.rc s b).mode = .L := by rw [← R.sig_mode]; exact (amaxL_spec hl).2.1
  obtain ⟨f1, f2, -⟩ := R.amax_facts hl
  have hi : i ≤ (R.rc s b).lv := lv_ge_of_amax (hG s (by omega)) hl hA
  have hs1 : (R.rc (s + 1) b).lv = i := by have := lv_succ_ge (R := R) s b; omega
  -- backwards: a surviving, never alone leader of level `i` since `t₁`
  have back : ∀ m, m ≤ s - t₁ →
      R.Surv b i (s - m) ∧ ¬ R.Alone (s - m) b := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      exact ⟨⟨hbL, f1, by have := lv_succ_ge (R := R) s b; omega, hs1⟩, hA⟩
    | succ m ih =>
      intro hm
      obtain ⟨⟨g0, g1, g2, g3⟩, gA⟩ := ih (by omega)
      have er : s - m = s - (m + 1) + 1 := by omega
      rw [er] at g0 g1 g2 g3 gA
      have h0 : (R.rc (s - (m + 1)) b).mode = .L := (R.L_step g0).1
      have hbS0 : ¬ R.IsSet (s - (m + 1)) b := by unfold IsSet; rw [h0]; decide
      have hA0 : ¬ R.Alone (s - (m + 1)) b := by
        intro hA0
        have hlv0 : (R.rc (s - (m + 1)) b).lv ≤ i := by
          have := lv_succ_ge (R := R) (s - (m + 1)) b; omega
        exact wake_rise hn (hG _ (by omega)) (hB _ (by omega)) hbS0 hA0 gA hlv0
          ⟨g1, by rw [g3]⟩
      have hl0 := R.L_amax (R.core_all hn _).c2 g0
      have hi0 := lv_ge_of_amax (hG _ (by omega)) hl0 hA0
      have := lv_succ_ge (R := R) (s - (m + 1)) b
      exact ⟨⟨h0, g0, by omega, g2⟩, hA0⟩
  have hsv : ∀ j, j < s + 1 - t₁ → R.Surv b i (t₁ + j) := by
    intro j hj
    have := (back (s - (t₁ + j)) (by omega)).1
    rwa [show s - (s - (t₁ + j)) = t₁ + j by omega] at this
  have hcnt := act_le_Bnd hn hsv
  have hall : (Finset.range (s + 1 - t₁)).filter (fun j => R.Act b (t₁ + j)) =
      Finset.range (s + 1 - t₁) := by
    apply Finset.filter_true_of_mem
    intro j hj
    rw [Finset.mem_range] at hj
    have := (back (s - (t₁ + j)) (by omega)).2
    rw [show s - (s - (t₁ + j)) = t₁ + j by omega] at this
    unfold Alone at this; push_neg at this
    obtain ⟨c, hcp, hcb⟩ := this
    exact ⟨c, hcb, hcp⟩
  rw [hall, Finset.card_range] at hcnt
  omega

/-! ## Stage 1 frame and the phase step -/

variable (R)

/-- `a` is in a weak leaderless group of virtual level `≤ i` (the paper's `R_γ`). -/
def B2 (i s : ℕ) (a : Fin k) : Prop :=
  ¬ R.IsSet s a ∧ amaxL (R.nodeE s (R.pos s a)) = none ∧ ¬ R.VLge (i + 1) s a ∧
    ¬ R.Alone s a ∧ ∀ z, R.pos s z = R.pos s a → ¬ R.IsSet s z → (R.rc s z).lv < i

variable {R}

/-- If no agent satisfies `B2 i s`, then `NoB2 i s` holds: the negation of the last clause of `B2`
is the existence of a non-settled agent of level `≥ i` on the node. Used in `phase_step`. -/
theorem noB2_of {i s : ℕ} (h : ∀ a, ¬ R.B2 i s a) : R.NoB2 i s := by
  intro a ha hl hV hA
  by_contra hno
  push_neg at hno
  exact h a ⟨ha, hl, hV, hA, fun z hz hzS => hno z hz hzS⟩

/-- **No agent enters `R_γ`** while `Good i` holds. -/
theorem b2_back (hn : 2 ≤ n) {i s : ℕ} (hG : R.Good i s) {a : Fin k} (h : R.B2 i (s + 1) a) :
    R.B2 i s a := by
  obtain ⟨ha1, hl1, hV1, hA1, hlow⟩ := h
  have ha0 : ¬ R.IsSet s a := R.notS_of_succ ha1
  have hV0 : ¬ R.VLge (i + 1) s a := fun hV => hV1 (R.vl_mono (R.core_all hn s) ha0 hV)
  have hA0 : ¬ R.Alone s a := by
    intro hA
    obtain ⟨hst, hm1, -⟩ := alone_stays hn ha0 hA
    have hno : ∀ c, R.pos (s + 1) c = R.pos (s + 1) a → ¬ R.IsSet (s + 1) c := by
      intro c hcp hcs
      have h0 := R.set_pos hcs
      have : c = a := hA c (by rw [← h0, hcp, hst])
      subst this; exact ha1 hcs
    obtain ⟨l, hl⟩ := R.v1 (R.core_all hn (s + 1)).c2 rfl hm1 hno
    rw [hl1] at hl; cases hl
  -- every non-settled agent of `a`'s node moves with it and keeps its level
  have hwith : ∀ z, R.pos s z = R.pos s a → ¬ R.IsSet s z → (R.rc s z).lv < i := by
    intro z hz hzS
    have hz1 : R.pos (s + 1) z = R.pos (s + 1) a := R.cohesion hzS ha0 hz
    by_cases hzS1 : R.IsSet (s + 1) z
    · -- `z` settled in this round: there was a strongest leader on the node
      obtain ⟨l, hl, -⟩ := R.settles hzS hzS1
      rw [R.allE_eq, hz] at hl
      obtain ⟨A, hAp, rfl, hAm, -⟩ := R.amax_agent hl
      have hAS : ¬ R.IsSet s A := by unfold IsSet; rw [hAm]; decide
      have hl' : amaxL (R.nodeE s (R.pos s A)) = some (R.lab A, R.sig s A) := by rw [hAp]; exact hl
      have hA1' := (R.amax_facts hl').1
      have hAp1 : R.pos (s + 1) A = R.pos (s + 1) a := R.cohesion hAS ha0 hAp
      exfalso
      obtain ⟨l', hl'1⟩ := R.amaxL_of_leader (t := s + 1) hAp1 hA1' (fun y hy => by
        -- nothing on the node is stronger than `A` after the round would contradict `hlow`
        by_contra hy'
        exact absurd hy' (fun _ => by
          have := hlow A hAp1 (by unfold IsSet; rw [hA1']; decide)
          have h2 := lv_ge_of_amax hG hl' (fun hAl => hA0 (fun b hb => by
            rw [hAl b (hb.trans hAp.symm), hAl a hAp.symm]))
          have := lv_succ_ge (R := R) s A
          omega))
      rw [hl1] at hl'1; cases hl'1
    · have := hlow z hz1 hzS1
      have := lv_succ_ge (R := R) s z
      omega
  refine ⟨ha0, ?_, hV0, hA0, hwith⟩
  cases hl : amaxL (R.nodeE s (R.pos s a)) with
  | none => rfl
  | some l =>
    exfalso
    obtain ⟨A, hAp, rfl, hAm, -⟩ := R.amax_agent hl
    have hAS : ¬ R.IsSet s A := by unfold IsSet; rw [hAm]; decide
    have hl' : amaxL (R.nodeE s (R.pos s A)) = some (R.lab A, R.sig s A) := by rw [hAp]; exact hl
    have h2 := lv_ge_of_amax hG hl' (fun hAl => hA0 (fun b hb => by
      rw [hAl b (hb.trans hAp.symm), hAl a hAp.symm]))
    have := hwith A hAp hAS
    omega

/-- **The phase step**, given the stage-1 chase bound `W` (no agent stays in `R_γ` during
`W + 1` consecutive rounds). -/
theorem phase_step (hn : 2 ≤ n) {W : ℕ}
    (hchase : ∀ i t₀, (∀ s, t₀ ≤ s → R.Good i s) → ∀ s a,
      t₀ ≤ s → ¬ ∀ r, r ≤ W → R.B2 i (s + r) a)
    {i t₀ : ℕ} (hG0 : R.Good i t₀) :
    R.Good (i + 1) (t₀ + W + R.Bnd + 4 * k + 5 + 1) := by
  have hG : ∀ s, t₀ ≤ s → R.Good i s := good_mono hn hG0
  -- stage 1: no `R_γ` agent from `t₀ + W` on
  have hB : ∀ s, t₀ + W ≤ s → R.NoB2 i s := by
    intro s hs
    apply noB2_of
    intro a ha
    apply hchase i t₀ hG (s - W) a (by omega)
    intro r hr
    -- back from `s` to `s - W + r`
    have back : ∀ q, q ≤ W - r → R.B2 i (s - q) a := by
      intro q
      induction q with
      | zero => intro _; simpa using ha
      | succ q ih =>
        intro hq
        have h1 := ih (by omega)
        rw [show s - q = s - (q + 1) + 1 by omega] at h1
        exact b2_back hn (hG _ (by omega)) h1
    have := back (W - r) le_rfl
    rwa [show s - (W - r) = s - W + r by omega] at this
  have hH := stage2 hn (fun s hs => hG s (by omega)) hB
  have := stage3_good hn (t := t₀ + W + R.Bnd) (fun s hs => hH s hs)
  exact this

/-- **The dispersion time**, given the stage-1 chase bound `W`: dispersed from
`(Nat.log 2 k + 1) (W + Bnd + 4 k + 6)` on. -/
theorem disp_time (hn : 2 ≤ n) {W : ℕ}
    (hchase : ∀ i t₀, (∀ s, t₀ ≤ s → R.Good i s) → ∀ s a,
      t₀ ≤ s → ¬ ∀ r, r ≤ W → R.B2 i (s + r) a) :
    ∀ t, (Nat.log 2 k + 1) * (W + R.Bnd + 4 * k + 6) ≤ t →
      ∀ a b, a ≠ b → R.pos t a ≠ R.pos t b := by
  apply disp_of_phase hn
  intro i t hG
  have := phase_step hn hchase hG
  rwa [show t + W + R.Bnd + 4 * k + 5 + 1 = t + (W + R.Bnd + 4 * k + 6) by ring] at this

end ARun

end MobilityMatters.Survey.Dispersion.Asvl
