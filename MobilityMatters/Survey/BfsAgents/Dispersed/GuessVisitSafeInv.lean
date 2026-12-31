module

public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitDefs

@[expose] public section

/-!
# bfs-agents / dispersed: run invariants of gvProg (GuessVisitSafeInv.lean, gv_inv) (piece of hub task 3176)

Along the macro run `gvRun w L B` of `gvProg` (GuessVisitDefs.lean): every state read keeps the
guess `L` and the budget `B`; a fitting agent without the flag reads the clock `k` in macro
round `k`; a decision `2` always comes with the flag (S4 sets both together, and only S4 changes
`dec`); and, when the stages fit, a fitting agent without the flag carries a decision stamp at
most `k / Φ`, or `k / Φ + 1` only after the start `gvE3` of the broadcast of its phase (only S4,
at offsets `[gvE3, gvE4)`, writes `dst`, and writes the current `k / Φ + 1`). Induction on `k`,
unfolding `vNext`, `gvUpd`, `gvStage`, `gvS1`-`gvS6`.

| source | Lean name | status |
|---|---|---|
| run invariants of Alg. 2-6 (clock, decision, stamp of the decision) | `gv_inv` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- A stage keeps the guess, the budget, the decision, its stamp and the flag. -/
def GvKeep (x y : GvState) : Prop :=
  y.L = x.L ∧ y.B = x.B ∧ y.dec = x.dec ∧ y.dst = x.dst ∧ y.ok = x.ok

/-- What a stage may change: a decision `2` only with the flag, the stamp only to `st`. -/
def GvStg (x y : GvState) (st : ℕ) : Prop :=
  y.L = x.L ∧ y.B = x.B ∧ (x.dec ≠ 2 → y.dec = 2 → y.ok = true) ∧ (y.dst = x.dst ∨ y.dst = st)

/-- S1 (fragment identity) keeps the guess, the budget, the decision, its stamp and the flag. Supplies the S1 case of gvStage_spec. -/
theorem gvS1_keep (d l : ℕ) (x : GvState) (st : ℕ) (me : Option ℕ)
    (obs : Multiset (ℕ × ℕ × Option ℕ)) : GvKeep x (gvS1 d l x st me obs) := by
  unfold gvS1
  repeat' first | (split_ifs) | split
  all_goals simp [GvKeep]

/-- S2 (slot `p` of Meeting with Neighbor: opening the agent and keeping its lightest leaving edge `lbest`/`lport`) keeps the guess `L`, the budget `B`, the decision `dec`, its stamp `dst` and the flag `ok`. Supplies the S2 case of `gvStage_spec`. -/
theorem gvS2_keep (d l : ℕ) (x : GvState) (st p : ℕ) (me : Option ℕ)
    (obs : Multiset (ℕ × ℕ × Option ℕ)) : GvKeep x (gvS2 d l x st p me obs) := by
  unfold gvS2
  repeat' first | (split_ifs) | split
  all_goals simp [GvKeep]

/-- S3 (one convergecast round at the agent, when all visiting children `kids` are `done`, recording the completed subtree and its lightest leaving edge) keeps the guess `L`, the budget `B`, the decision `dec`, its stamp `dst` and the flag `ok`. Supplies the S3 case of `gvStage_spec`. -/
theorem gvS3_keep (d l : ℕ) (x : GvState) (kids : Multiset (WithTop ℕ × GvState)) :
    GvKeep x (gvS3 d l x kids) := by
  unfold gvS3
  split_ifs <;> simp [GvKeep]

/-- S5 (mutual check: a merge endpoint marks `mtl` when the host chose the same edge) keeps the guess `L`, the budget `B`, the decision `dec`, its stamp `dst` and the flag `ok`. Supplies the S5 case of `gvStage_spec`. -/
theorem gvS5_keep (x : GvState) (st : ℕ) (me : Option ℕ)
    (obs : Multiset (ℕ × ℕ × Option ℕ)) : GvKeep x (gvS5 x st me obs) := by
  unfold gvS5
  repeat' first | (split_ifs) | split
  all_goals simp [GvKeep]

theorem gvS6_keep (l : ℕ) (x : GvState) (st : ℕ) : GvKeep x (gvS6 l x st) := by
  unfold gvS6
  split_ifs <;> simp [GvKeep]

theorem gvS4_stg (x : GvState) (st : ℕ) (me : Option ℕ)
    (obs : Multiset (ℕ × ℕ × Option ℕ)) : GvStg x (gvS4 x st me obs) st := by
  unfold gvS4
  repeat' first | (split_ifs) | split
  all_goals simp_all [GvStg]

theorem gvKeep_stg {x y : GvState} (st : ℕ) (h : GvKeep x y) : GvStg x y st := by
  obtain ⟨h1, h2, h3, h4, _⟩ := h
  exact ⟨h1, h2, fun hx hy => absurd (h3 ▸ hy) hx, Or.inl h4⟩

/-- The conclusion of the stage update. -/
def GvStgOk (x y : GvState) : Prop :=
  y.L = x.L ∧ y.B = x.B ∧ (x.dec ≠ 2 → y.dec = 2 → y.ok = true) ∧
    (y.dst = x.dst ∨ (y.dst = x.clk / gvPhi x.B + 1 ∧
      gvE3 x.L x.B ≤ x.clk % gvPhi x.B ∧ x.clk % gvPhi x.B < gvE4 x.L x.B))

theorem gvKeep_stgOk {x y : GvState} (h : GvKeep x y) : GvStgOk x y := by
  obtain ⟨a, b, c, _⟩ := gvKeep_stg 0 h
  exact ⟨a, b, c, Or.inl h.2.2.2.1⟩

theorem gvKeep_refl (x : GvState) : GvKeep x x := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The stage update: only `S4` writes the stamp, to `clk / Φ + 1`, at offsets `[E3, E4)`. -/
theorem gvStage_spec (d l : ℕ) (x : GvState) (me : Option ℕ)
    (obs : Multiset (ℕ × ℕ × Option ℕ)) : GvStgOk x (gvStage d l x me obs) := by
  unfold gvStage
  split_ifs with h1 h2 h3 h3' h4 h5 h6
  · exact (gvKeep_stgOk (gvS1_keep _ _ _ _ _ _))
  · exact (gvKeep_stgOk (gvS2_keep _ _ _ _ _ _ _))
  · exact (gvKeep_stgOk (gvS3_keep _ _ _ _))
  · exact (gvKeep_stgOk (gvKeep_refl x))
  · obtain ⟨a, b, c, e⟩ := gvS4_stg x (x.clk / gvPhi x.B + 1) me obs
    exact ⟨a, b, c, e.imp_right fun e => ⟨e, Nat.le_of_not_lt h3, h4⟩⟩
  · exact (gvKeep_stgOk (gvS5_keep _ _ _ _))
  · exact (gvKeep_stgOk (gvS6_keep _ _ _))
  · exact (gvKeep_stgOk (gvKeep_refl x))

/-- The next macro round: same quotient and offset `+ 1`, or the next phase at offset `0`. -/
theorem gv_succ_div {Φ : ℕ} (k : ℕ) (hΦ : 0 < Φ) :
    ((k + 1) / Φ = k / Φ ∧ (k + 1) % Φ = k % Φ + 1) ∨
      ((k + 1) / Φ = k / Φ + 1 ∧ (k + 1) % Φ = 0 ∧ k % Φ + 1 = Φ) := by
  have hk := Nat.mod_add_div k Φ
  have hr := Nat.mod_lt k hΦ
  rcases Nat.lt_or_ge (k % Φ + 1) Φ with h | h
  · left
    have := (Nat.div_mod_unique hΦ).2 ⟨(show k % Φ + 1 + Φ * (k / Φ) = k + 1 by omega), h⟩
    exact ⟨this.1, this.2⟩
  · right
    have := (Nat.div_mod_unique hΦ).2
      ⟨(show 0 + Φ * (k / Φ + 1) = k + 1 by rw [Nat.mul_succ]; omega), hΦ⟩
    exact ⟨this.1, this.2, by omega⟩

/-- The stamp bound passes to the next macro round. -/
theorem gv_dst_succ {Φ E d k : ℕ} (hΦ : 0 < Φ) (h : d ≤ k / Φ ∨ (d = k / Φ + 1 ∧ E < k % Φ)) :
    d ≤ (k + 1) / Φ ∨ (d = (k + 1) / Φ + 1 ∧ E < (k + 1) % Φ) := by
  rcases gv_succ_div k hΦ with ⟨h1, h2⟩ | ⟨h1, h2, _⟩ <;> rw [h1, h2] <;> omega

/-- The invariant of one agent with label `l` in macro round `k`. -/
def GvInv (L B l k : ℕ) (x : GvState) : Prop :=
  x.L = L ∧ x.B = B ∧ (l < 2 ^ L → x.ok = false → x.clk = k) ∧ (x.dec = 2 → x.ok = true) ∧
    (gvFit L B → l < 2 ^ L → x.ok = false →
      x.dst ≤ k / gvPhi B ∨ (x.dst = k / gvPhi B + 1 ∧ gvE3 L B < k % gvPhi B))

/-- One macro round keeps the invariant. -/
theorem gvInv_step {L B l k d s : ℕ} {me : Option ℕ} {obs : Multiset (ℕ × ℕ × Option ℕ)}
    (h : GvInv L B l k (gvView s)) :
    GvInv L B l (k + 1) (gvView (gvUpd d l s me obs)) := by
  obtain ⟨hL, hB, hc, hd, he⟩ := h
  unfold gvUpd
  by_cases hf : l < 2 ^ (gvView s).L ∧ (gvView s).ok = false
  · simp only [hf, and_self, ↓reduceIte]
    obtain ⟨hl, hok⟩ := hf
    rw [hL] at hl
    have hk := hc hl hok
    have hd2 : (gvView s).dec ≠ 2 := fun h2 => by simp [hd h2] at hok
    by_cases hon : gvOn (gvView s) = true
    · simp only [hon, ↓reduceIte, gvView_gvCode]
      obtain ⟨sL, sB, sd, sdst⟩ := gvStage_spec d l (gvView s) me obs
      refine ⟨sL.trans hL, sB.trans hB, fun _ _ => by simp [hk], sd hd2, ?_⟩
      intro hfit _ hok'
      have hΦ : 0 < gvPhi B := by unfold gvFit at hfit; omega
      rcases sdst with h1 | ⟨h1, h2, h3⟩
      · show (gvStage d l (gvView s) me obs).dst ≤ _ ∨ _
        rw [h1]
        exact gv_dst_succ hΦ (he hfit hl hok)
      · show (gvStage d l (gvView s) me obs).dst ≤ (k + 1) / gvPhi B ∨
          ((gvStage d l (gvView s) me obs).dst = (k + 1) / gvPhi B + 1 ∧
            gvE3 L B < (k + 1) % gvPhi B)
        simp only [hk, hL, hB] at h1 h2 h3
        have h5 : gvE4 L B + 2 * L = gvE5 L B := rfl
        unfold gvFit at hfit
        rcases gv_succ_div k hΦ with ⟨q1, q2⟩ | ⟨_, _, q3⟩
        · right
          rw [q1, q2]
          exact ⟨h1, by omega⟩
        · omega
    · simp only [hon, Bool.false_eq_true, ↓reduceIte, gvView_gvCode]
      refine ⟨hL, hB, fun _ _ => by simp [hk], fun h2 => absurd h2 hd2, ?_⟩
      intro hfit _ _
      have hΦ : 0 < gvPhi B := by unfold gvFit at hfit; omega
      exact gv_dst_succ hΦ (he hfit hl hok)
  · simp only [hf, ↓reduceIte]
    refine ⟨hL, hB, fun hl hok => absurd ⟨hL ▸ hl, hok⟩ hf, hd, fun _ hl hok => absurd ⟨hL ▸ hl, hok⟩ hf⟩

/-- Run invariants of `gvProg`: guess, budget, clock, decision `2` with the flag, decision stamp. -/
theorem gv_inv : ∀ (w : GraphAgentInstance) (L B : ℕ), 0 < L → ∀ (k : ℕ) (i : Fin w.team),
      (gvSt w L B k i).L = L ∧ (gvSt w L B k i).B = B ∧
      (w.labels i < 2 ^ L → (gvSt w L B k i).ok = false → (gvSt w L B k i).clk = k) ∧
      ((gvSt w L B k i).dec = 2 → (gvSt w L B k i).ok = true) ∧
      (gvFit L B → w.labels i < 2 ^ L → (gvSt w L B k i).ok = false →
        (gvSt w L B k i).dst ≤ k / gvPhi B ∨
        ((gvSt w L B k i).dst = k / gvPhi B + 1 ∧ gvE3 L B < k % gvPhi B)) := by
  intro w L B hL k i
  have key : ∀ k, GvInv L B (w.labels i) k (gvSt w L B k i) := by
    intro k
    induction k with
    | zero =>
      show GvInv L B (w.labels i) 0 (gvView (encGuess L B))
      rw [gvView_encGuess B hL]
      exact ⟨rfl, rfl, fun _ _ => rfl, fun h => by simp [gvInit] at h,
        fun _ _ _ => Or.inl (Nat.zero_le _)⟩
    | succ k ih =>
      have e : gvSt w L B (k + 1) i =
          gvView (gvUpd (w.G.degree (w.start i)) (w.labels i) (gvRun w L B k i)
            (vArr gvProg w (gvRun w L B k) i) (vObs gvProg w (gvRun w L B k) i)) := by
        simp only [gvSt, gvRun, vRun]
        rfl
      rw [e]
      exact gvInv_step (s := gvRun w L B k i) ih
  exact key k

end MobilityMatters.Survey.BfsAgents.DispersedAbs
