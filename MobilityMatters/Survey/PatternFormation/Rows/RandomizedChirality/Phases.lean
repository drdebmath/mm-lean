module

public import MobilityMatters.Survey.PatternFormation.ProbabilisticRows

@[expose] public section

/-!
# Randomized pattern formation with chirality: the two phases and the restart lemma (#931 piece)

[Yamauchi2014Randomized] Thm 5 (§4 p.151): `ψ_PF` runs the randomised symmetry breaking `ψ_SB`
(§3) and, "from a static terminal configuration of `ψ_SB`" (pp.149–151), a deterministic
pattern-formation phase.  This file fixes the interface of that composition over the adaptive
ASYNC coin runs of `Assemble/Plane/AsyncCoinRuns.lean`:

* `Settled A S`: every pending action of state `S` is harmless for a restart at the current
  positions (idle; looked at the current positions; looked at older positions with a program
  output that does not move the robot; moving with the rest of its curve at its position).
* `Dispatch`: the class of configurations on which the deterministic phase runs, read from a
  right-handed view (its design is the gated deterministic-phase piece, #1712/#1732).
* `comb Δ B D F`: the combined program (deterministic phase `D F` on `Δ`-views, else `B`).
* `SBPhase Δ B`, `DetPhase Δ D`: what each phase must deliver.
* `restart_settled` (the work of this piece): the suffix of an admitted run from a settled state
  is, after finitely many inserted *Look* events, an admitted fresh run from the current positions.
  Proof (#3109): `m = k` inserted *Looks* replay the looks at the current positions with their
  recorded right-handed frames; afterwards the fresh adversary `advR` reads the drawn tapes off the
  fresh history (`hatω`), rebuilds the original run with the merged coins (`merge`: the original
  draws below the per-robot offset `offR`, the fresh ones above), and plays the original event,
  replaced by `idle` for a robot whose pending action is harmless (`mapEv`).  The simulation
  relation `Rel` (`rel_step`) gives equal positions; fairness, non-rigidity, chirality and strict
  progress transfer from the original run with merged coins (`crun_past`).

| source | Lean | status |
|---|---|---|
| p.149–151 composition at a static terminal configuration | `restart_settled` | PROVED (#3109; helpers `Rel`, `rel_step`, `advR`, `main_rel`) |
-/

namespace MobilityMatters.Survey.PatternFormation.RandomizedChiralityPhases

open MeasureTheory
open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Specs
open MobilityMatters.Assemble.Plane.AsyncCoinRuns
open MobilityMatters.Assemble.Plane.CoinRuns (Coin CoinOutcome coinLaw ProbOne)
open MobilityMatters.Survey.PatternFormation.ProbabilisticRows

noncomputable section

/-- **Settled state** for program `A`: every robot is idle; or has looked, either at the current
positions or at positions from which `A` (for every tape) does not move it; or is moving with the
rest of its curve at its current position. -/
def Settled (A : CurveProgram .none) {k : ℕ} (S : CState k) : Prop :=
  ∀ i : Fin k,
    S.phase i = .idle ∨
    (∃ fr seen, S.phase i = .looked fr seen ∧
      (seen = S.pos ∨ ∀ τ : Coin, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        fr.toGlobal ((A (cview .none fr seen i) τ).1 x) = S.pos i)) ∨
    (∃ st fr γ s τ, S.phase i = .moving st fr γ s τ ∧
      ∀ x ∈ Set.Icc s 1, fr.toGlobal (γ.1 x) = S.pos i)

/-- A class of configurations (depending on the pattern `F`) on which the deterministic phase
runs, decided from every right-handed view centred at the robot. -/
structure Dispatch where
  onView : Multiset P → Plane.View .none → Prop
  onConf : Multiset P → (k : ℕ) → Config k → Prop
  reads : ∀ (F : Multiset P) (k : ℕ) (c : Config k) (i : Fin k) (fr : Frame),
    0 < fr.R.det → fr.origin = c i → (onView F (cview .none fr c i) ↔ onConf F k c)

open Classical in
/-- The combined program: the deterministic phase on `Δ`-views, the symmetry breaking elsewhere. -/
def comb (Δ : Dispatch) (B : CurveProgram .none) (D : Multiset P → CurveProgram .none)
    (F : Multiset P) : CurveProgram .none :=
  fun v τ => if Δ.onView F v then D F v τ else B v τ

/-- **The symmetry-breaking phase** (`ψ_SB`, §3, Thm 3): whatever a program agreeing with `B`
off `Δ`-views does on `Δ`-views, with probability one some event time has a settled state at a
`Δ`-configuration. -/
def SBPhase (Δ : Dispatch) (B : CurveProgram .none) : Prop :=
  ∀ (F : Multiset P) (k : ℕ) (s : Config k) (δ : ℝ), StartY k s F →
    ∀ A' : CurveProgram .none, (∀ v τ, ¬ Δ.onView F v → A' v τ = B v τ) →
    ∀ adv : CAdv k, AdmYamauchi k A' s δ adv →
      ProbOne (coinLaw k) (fun ω => ∃ T, Settled A' (crun A' adv s ω T) ∧
        Δ.onConf F k (posRun A' adv s ω T))

/-- **The deterministic phase**: from every `Δ`-configuration, any program agreeing with `D F`
on `Δ`-views forms `F` up to a direct similarity, surely, against every admitted adversary. -/
def DetPhase (Δ : Dispatch) (D : Multiset P → CurveProgram .none) : Prop :=
  ∀ (F : Multiset P) (k : ℕ) (c : Config k) (δ : ℝ), 5 ≤ k → F.Nodup → F.card = k →
    Δ.onConf F k c →
    ∀ A' : CurveProgram .none, (∀ v τ, Δ.onView F v → A' v τ = D F v τ) →
    ∀ adv : CAdv k, AdmYamauchi k A' c δ adv → ∀ ω, GoalDirect (posRun A' adv c ω) F





/-! ## Proof of `restart_settled`

The original run is compared with the fresh run through a simulation relation `Rel`: positions
agree; every robot is either *synchronised* (same phase, *Compute* counts shifted by `off`) or
*pending* (idle in the fresh run, a harmless pending action in the original run).  The fresh
adversary `advR` first replays the *Looks* at the current positions, then reconstructs the
original history from the tapes recorded in the fresh history (`hatω`) and maps the original
event (`mapEv`: events of pending robots become `idle`). -/



/-- The phase is idle. -/
def PIdle {k : ℕ} : CPhase k → Prop
  | .idle => True
  | _ => False

/-- A pending action of robot `j` that keeps it at `p`, with its *Compute* count `c` against the
offset `o`. -/
def Pend (A : CurveProgram .none) {k : ℕ} (j : Fin k) (p : P) (c o : ℕ) : CPhase k → Prop
  | .idle => False
  | .looked fr seen => c + 1 = o ∧ ∀ τ : Coin, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      fr.toGlobal ((A (cview .none fr seen j) τ).1 x) = p
  | .moving _ fr γ s _ => c = o ∧ ∀ x ∈ Set.Icc s 1, fr.toGlobal (γ.1 x) = p

/-- Robot `j` is synchronised (original `O`, fresh `F`). -/
abbrev SyncR {k : ℕ} (off : Fin k → ℕ) (O F : CState k) (j : Fin k) : Prop :=
  F.phase j = O.phase j ∧ O.cnt j = F.cnt j + off j

/-- Robot `j` is pending. -/
abbrev PendR (A : CurveProgram .none) {k : ℕ} (off : Fin k → ℕ) (O F : CState k) (j : Fin k) : Prop :=
  F.phase j = .idle ∧ F.cnt j = 0 ∧ Pend A j (O.pos j) (O.cnt j) (off j) (O.phase j)

/-- The simulation relation. -/
abbrev Rel (A : CurveProgram .none) {k : ℕ} (off : Fin k → ℕ) (O F : CState k) : Prop :=
  O.pos = F.pos ∧ ∀ j, SyncR off O F j ∨ PendR A off O F j

/-- The events of robot `j` are blocked (pending robot). -/
abbrev Blk {k : ℕ} (O F : CState k) (j : Fin k) : Prop := PIdle (F.phase j) ∧ ¬ PIdle (O.phase j)

open Classical in
/-- The fresh event for the original event. -/
def mapEv {k : ℕ} (O F : CState k) : CEv k → CEv k
  | .idle => .idle
  | .look j fr => if Blk O F j then .idle else .look j fr
  | .compute j => if Blk O F j then .idle else .compute j
  | .progress j s => if Blk O F j then .idle else .progress j s
  | .arrive j => if Blk O F j then .idle else .arrive j

/-- The original coins below the offset, the fresh coins (shifted) above. -/
def merge {k : ℕ} (off : Fin k → ℕ) (ω ω'' : CoinOutcome k) : CoinOutcome k :=
  fun x => if x.1 < off x.2.1 then ω x else ω'' (x.1 - off x.2.1, x.2.1, x.2.2)

/-- The `idle` event changes nothing: stepping the state `S` under program `A` and coins `ω`
with event `.idle` returns `S` itself. -/
theorem cstep_idle' (A : CurveProgram .none) {k : ℕ}
    (ω : CoinOutcome k) (S : CState k) : cstep A ω S .idle = S := rfl

/-- `PIdle p` holds exactly when the phase `p` is `.idle`. -/
theorem pIdle_iff {k : ℕ} (p : CPhase k) : PIdle p ↔ p = .idle := by
  cases p <;> simp [PIdle]

/-- A synchronised robot `j` (in states `O` and `F` under offsets `off`) is not blocked:
its phases agree, so `F.phase j` is idle exactly when `O.phase j` is. -/
theorem not_blk_of_sync {k : ℕ}
    {off : Fin k → ℕ} {O F : CState k} {j : Fin k} (h : SyncR off O F j) :
    ¬ Blk O F j := by
  rintro ⟨h1, h2⟩; rw [h.1] at h1; exact h2 h1

/-- A pending robot `j` is blocked: by `PendR`, its fresh phase `F.phase j` is `.idle`
while its pending action in `O` is not idle. -/
theorem blk_of_pend (A : CurveProgram .none) {k : ℕ}
    {off : Fin k → ℕ} {O F : CState k} {j : Fin k} (h : PendR A off O F j) :
    Blk O F j := by
  refine ⟨by rw [h.1]; trivial, fun hi => ?_⟩
  have hp := h.2.2
  cases hO : O.phase j with
  | idle => rw [hO] at hp; exact hp
  | looked fr seen => rw [hO] at hi; exact hi
  | moving st fr γ s τ => rw [hO] at hi; exact hi

/-- A pending robot `j` is not synchronised: it is blocked (`blk_of_pend`), whereas a
synchronised robot never is (`not_blk_of_sync`). -/
theorem pend_not_sync (A : CurveProgram .none) {k : ℕ}
    {off : Fin k → ℕ} {O F : CState k} {j : Fin k} (h : PendR A off O F j) :
    ¬ SyncR off O F j := fun hs => not_blk_of_sync hs (blk_of_pend A h)

/-- Under the relation `Rel A off O F`, every robot `i` satisfies `O.cnt i ≤ F.cnt i + off i`:
equality holds when `i` is synchronised, and the bound follows from the offset condition
in `Pend` when `i` is pending (a `.looked` phase has `cnt + 1 = off i`, a `.moving` phase
has `cnt = off i`; a pending `.idle` phase is impossible). -/
theorem cnt_le_of_rel (A : CurveProgram .none) {k : ℕ}
    {off : Fin k → ℕ} {O F : CState k} (h : Rel A off O F) (i : Fin k) :
    O.cnt i ≤ F.cnt i + off i := by
  rcases h.2 i with h | ⟨-, h0, hp⟩
  · exact h.2.le
  · rw [h0, zero_add]
    cases hO : O.phase i with
    | idle => rw [hO] at hp; exact (hp : False).elim
    | looked fr seen =>
      rw [hO] at hp; simp only [Pend] at hp; have := hp.1; omega
    | moving st fr γ s τ =>
      rw [hO] at hp; simp only [Pend] at hp; exact hp.1.le

/-- Under `Rel A off O F`, a robot `i` whose fresh phase `F.phase i` is not idle is
synchronised: a pending robot would have fresh phase `.idle`, contradicting the hypothesis. -/
theorem sync_of_notIdle (A : CurveProgram .none) {k : ℕ}
    {off : Fin k → ℕ} {O F : CState k} {i : Fin k} (hR : Rel A off O F)
    (h : ¬ PIdle (F.phase i)) : SyncR off O F i := by
  rcases hR.2 i with hs | hp
  · exact hs
  · exact (h (by rw [hp.1]; trivial)).elim

/-- If robot `i` is not blocked and its fresh phase `F.phase i` is `.idle`, then its
original phase `O.phase i` is also `.idle`; otherwise `F` idle together with `O` not idle
would make `i` blocked. -/
theorem idle_of_notBlk {k : ℕ} {O F : CState k} {i : Fin k} (hb : ¬ Blk O F i)
    (hF : F.phase i = .idle) : O.phase i = .idle := by
  by_contra hne
  exact hb ⟨(pIdle_iff _).2 hF, fun h => hne ((pIdle_iff _).1 h)⟩

/-- Dichotomy for the mapped event: either `mapEv O F e` is `.idle` (the event was `.idle`,
or it targeted a blocked robot), or it equals `e` and every robot `j` that `e` acts on
is not blocked. -/
theorem mapEv_cases {k : ℕ} (O F : CState k) (e : CEv k) :
    mapEv O F e = .idle ∨ (mapEv O F e = e ∧ ∀ j, (∃ fr, e = .look j fr) ∨ e = .compute j ∨
      (∃ s, e = .progress j s) ∨ e = .arrive j → ¬ Blk O F j) := by
  cases e with
  | idle => exact Or.inl rfl
  | look j fr =>
    by_cases hb : Blk O F j
    · exact Or.inl (ite_eq_left hb)
    · refine Or.inr ⟨ite_eq_right hb, fun j' h => ?_⟩
      rcases h with ⟨fr', h⟩ | h | ⟨_, h⟩ | h <;> cases h; exact hb
  | compute j =>
    by_cases hb : Blk O F j
    · exact Or.inl (ite_eq_left hb)
    · refine Or.inr ⟨ite_eq_right hb, fun j' h => ?_⟩
      rcases h with ⟨fr', h⟩ | h | ⟨_, h⟩ | h <;> cases h; exact hb
  | progress j s =>
    by_cases hb : Blk O F j
    · exact Or.inl (ite_eq_left hb)
    · refine Or.inr ⟨ite_eq_right hb, fun j' h => ?_⟩
      rcases h with ⟨fr', h⟩ | h | ⟨_, h⟩ | h <;> cases h; exact hb
  | arrive j =>
    by_cases hb : Blk O F j
    · exact Or.inl (ite_eq_left hb)
    · refine Or.inr ⟨ite_eq_right hb, fun j' h => ?_⟩
      rcases h with ⟨fr', h⟩ | h | ⟨_, h⟩ | h <;> cases h; exact hb

/-- If `mapEv O F e` is `.arrive i`, then `e` itself was `.arrive i`: the mapped event
can only be `.idle` or unchanged, never a different `arrive`. -/
theorem mapEv_arrive {k : ℕ}
    {O F : CState k} {e : CEv k} {i : Fin k} (h : mapEv O F e = .arrive i) :
    e = .arrive i := by
  rcases mapEv_cases O F e with h' | ⟨h', -⟩
  · rw [h'] at h; cases h
  · rw [h'] at h; exact h

/-- If `mapEv O F e` is `.look i fr`, then `e` was `.look i fr` and robot `i` is not
blocked (a blocked robot's events are replaced by `.idle`). -/
theorem mapEv_look {k : ℕ} {O F : CState k} {e : CEv k} {i : Fin k} {fr : Frame}
    (h : mapEv O F e = .look i fr) : e = .look i fr ∧ ¬ Blk O F i := by
  rcases mapEv_cases O F e with h' | ⟨h', hb⟩
  · rw [h'] at h; cases h
  · rw [h'] at h; exact ⟨h, hb i (Or.inl ⟨fr, h⟩)⟩

/-- The relation is kept when only robot `i` changes. -/
theorem rel_upd (A : CurveProgram .none) {k : ℕ}
    {off : Fin k → ℕ} {O F O' F' : CState k} (i : Fin k) (hR : Rel A off O F)
    (hpos : O'.pos = F'.pos)
    (hO : ∀ j, j ≠ i → O'.phase j = O.phase j ∧ O'.cnt j = O.cnt j ∧ O'.pos j = O.pos j)
    (hF : ∀ j, j ≠ i → F'.phase j = F.phase j ∧ F'.cnt j = F.cnt j)
    (hi : SyncR off O' F' i ∨ (PendR A off O' F' i ∧ ¬ SyncR off O F i)) :
    Rel A off O' F' ∧ ∀ j, SyncR off O F j → SyncR off O' F' j := by
  refine ⟨⟨hpos, fun j => ?_⟩, fun j hj => ?_⟩
  · by_cases hji : j = i
    · subst hji; exact hi.imp id (fun h => h.1)
    · obtain ⟨h1, h2, h3⟩ := hO j hji
      obtain ⟨h4, h5⟩ := hF j hji
      rcases hR.2 j with h | h
      · left; unfold SyncR at h ⊢; rw [h1, h2, h4, h5]; exact h
      · right; unfold PendR at h ⊢; rw [h1, h2, h3, h4, h5]; exact h
  · by_cases hji : j = i
    · subst hji
      rcases hi with h | h
      · exact h
      · exact absurd hj h.2
    · obtain ⟨h1, h2, -⟩ := hO j hji
      obtain ⟨h4, h5⟩ := hF j hji
      unfold SyncR at hj ⊢; rw [h1, h2, h4, h5]; exact hj

/-- **One step of the simulation.** -/
theorem rel_step (A : CurveProgram .none) {k : ℕ}
    (off : Fin k → ℕ) (ω ω'' : CoinOutcome k) {O F : CState k}
    (hR : Rel A off O F) (e : CEv k) :
    Rel A off (cstep A (merge off ω ω'') O e) (cstep A ω'' F (mapEv O F e)) ∧
      ∀ j, SyncR off O F j →
        SyncR off (cstep A (merge off ω ω'') O e) (cstep A ω'' F (mapEv O F e)) j := by
  have triv : Rel A off O F ∧ ∀ j, SyncR off O F j → SyncR off O F j := ⟨hR, fun _ h => h⟩
  cases e with
  | idle => exact triv
  | look i fr =>
    rcases hR.2 i with hs | hp
    · rw [show mapEv O F (.look i fr) = .look i fr by simp [mapEv, not_blk_of_sync hs]]
      cases hO : O.phase i with
      | idle =>
        have hF : F.phase i = .idle := hs.1.trans hO
        rw [cstep_look_idle _ _ _ fr hO, cstep_look_idle _ _ _ fr hF]
        exact rel_upd A i hR hR.1 (fun j hj => by simp [Function.update_of_ne hj])
          (fun j hj => by simp [Function.update_of_ne hj]) (Or.inl ⟨by simp [hR.1], hs.2⟩)
      | looked fr' seen =>
        have hF := hs.1.trans hO
        have e1 : cstep A (merge off ω ω'') O (.look i fr) = O := by simp only [cstep, hO]
        have e2 : cstep A ω'' F (.look i fr) = F := by simp only [cstep, hF]
        rw [e1, e2]; exact triv
      | moving st fr' γ s₀ τ =>
        have hF := hs.1.trans hO
        have e1 : cstep A (merge off ω ω'') O (.look i fr) = O := by simp only [cstep, hO]
        have e2 : cstep A ω'' F (.look i fr) = F := by simp only [cstep, hF]
        rw [e1, e2]; exact triv
    · rw [show mapEv O F (.look i fr) = .idle by simp [mapEv, blk_of_pend A hp], cstep_idle']
      cases hO : O.phase i with
      | idle => have h3 := hp.2.2; rw [hO] at h3; exact (h3 : False).elim
      | looked fr' seen =>
        have e1 : cstep A (merge off ω ω'') O (.look i fr) = O := by simp only [cstep, hO]
        rw [e1]; exact triv
      | moving st fr' γ s₀ τ =>
        have e1 : cstep A (merge off ω ω'') O (.look i fr) = O := by simp only [cstep, hO]
        rw [e1]; exact triv
  | compute i =>
    rcases hR.2 i with hs | hp
    · rw [show mapEv O F (.compute i) = .compute i by simp [mapEv, not_blk_of_sync hs]]
      cases hO : O.phase i with
      | looked fr seen =>
        have hF : F.phase i = .looked fr seen := hs.1.trans hO
        rw [cstep_compute_looked _ _ _ hO, cstep_compute_looked _ _ _ hF]
        have htape : (fun b => merge off ω ω'' (O.cnt i, i, b)) =
            (fun b => ω'' (F.cnt i, i, b)) := by
          funext b
          have h1 : ¬ O.cnt i < off i := by rw [hs.2]; omega
          show (if O.cnt i < off i then ω (O.cnt i, i, b) else ω'' (O.cnt i - off i, i, b)) = _
          rw [ite_eq_right h1, hs.2, Nat.add_sub_cancel]
        refine rel_upd A i hR hR.1 (fun j hj => by simp [Function.update_of_ne hj])
          (fun j hj => by simp [Function.update_of_ne hj]) (Or.inl ⟨?_, ?_⟩)
        · simp [htape, hR.1]
        · simp only [Function.update_self]; have := hs.2; omega
      | idle =>
        have hF := hs.1.trans hO
        have e1 : cstep A (merge off ω ω'') O (.compute i) = O := by simp only [cstep, hO]
        have e2 : cstep A ω'' F (.compute i) = F := by simp only [cstep, hF]
        rw [e1, e2]; exact triv
      | moving st fr' γ s₀ τ =>
        have hF := hs.1.trans hO
        have e1 : cstep A (merge off ω ω'') O (.compute i) = O := by simp only [cstep, hO]
        have e2 : cstep A ω'' F (.compute i) = F := by simp only [cstep, hF]
        rw [e1, e2]; exact triv
    · rw [show mapEv O F (.compute i) = .idle by simp [mapEv, blk_of_pend A hp], cstep_idle']
      cases hO : O.phase i with
      | looked fr seen =>
        have hp2 := hp.2.2
        rw [hO] at hp2
        simp only [Pend] at hp2
        obtain ⟨hc, hnull⟩ := hp2
        rw [cstep_compute_looked _ _ _ hO]
        refine rel_upd A i hR hR.1 (fun j hj => by simp [Function.update_of_ne hj])
          (fun j _ => ⟨rfl, rfl⟩) (Or.inr ⟨⟨hp.1, hp.2.1, ?_⟩, pend_not_sync A hp⟩)
        simp only [Function.update_self, Pend]
        exact ⟨hc, fun x hx => hnull _ x hx⟩
      | idle => have h3 := hp.2.2; rw [hO] at h3; exact (h3 : False).elim
      | moving st fr' γ s₀ τ =>
        have e1 : cstep A (merge off ω ω'') O (.compute i) = O := by simp only [cstep, hO]
        rw [e1]; exact triv
  | progress i s' =>
    rcases hR.2 i with hs | hp
    · rw [show mapEv O F (.progress i s') = .progress i s' by
        simp [mapEv, not_blk_of_sync hs]]
      cases hO : O.phase i with
      | moving st fr γ s₀ τ =>
        have hF : F.phase i = .moving st fr γ s₀ τ := hs.1.trans hO
        by_cases hc : s₀ ≤ s' ∧ s' ≤ 1
        · rw [cstep_progress_moving _ _ _ s' hO hc.1 hc.2,
            cstep_progress_moving _ _ _ s' hF hc.1 hc.2]
          exact rel_upd A i hR (by simp [hR.1]) (fun j hj => by simp [Function.update_of_ne hj])
            (fun j hj => by simp [Function.update_of_ne hj]) (Or.inl ⟨by simp, hs.2⟩)
        · have e1 : cstep A (merge off ω ω'') O (.progress i s') = O := by
            simp only [cstep, hO, hc, ↓reduceIte]
          have e2 : cstep A ω'' F (.progress i s') = F := by
            simp only [cstep, hF, hc, ↓reduceIte]
          rw [e1, e2]; exact triv
      | idle =>
        have hF := hs.1.trans hO
        have e1 : cstep A (merge off ω ω'') O (.progress i s') = O := by simp only [cstep, hO]
        have e2 : cstep A ω'' F (.progress i s') = F := by simp only [cstep, hF]
        rw [e1, e2]; exact triv
      | looked fr seen =>
        have hF := hs.1.trans hO
        have e1 : cstep A (merge off ω ω'') O (.progress i s') = O := by simp only [cstep, hO]
        have e2 : cstep A ω'' F (.progress i s') = F := by simp only [cstep, hF]
        rw [e1, e2]; exact triv
    · rw [show mapEv O F (.progress i s') = .idle by simp [mapEv, blk_of_pend A hp], cstep_idle']
      cases hO : O.phase i with
      | moving st fr γ s₀ τ =>
        have hp2 := hp.2.2
        rw [hO] at hp2
        simp only [Pend] at hp2
        obtain ⟨hc0, hconst⟩ := hp2
        by_cases hc : s₀ ≤ s' ∧ s' ≤ 1
        · have hpt : fr.toGlobal (γ.1 s') = O.pos i := hconst s' ⟨hc.1, hc.2⟩
          rw [cstep_progress_moving _ _ _ s' hO hc.1 hc.2]
          refine rel_upd A i hR (by simp [hpt, hR.1])
            (fun j hj => by simp [Function.update_of_ne hj])
            (fun j _ => ⟨rfl, rfl⟩) (Or.inr ⟨⟨hp.1, hp.2.1, ?_⟩, pend_not_sync A hp⟩)
          simp only [Function.update_self, hpt, Pend]
          exact ⟨hc0, fun x hx => hconst x ⟨hc.1.trans hx.1, hx.2⟩⟩
        · have e1 : cstep A (merge off ω ω'') O (.progress i s') = O := by
            simp only [cstep, hO, hc, ↓reduceIte]
          rw [e1]; exact triv
      | idle => have h3 := hp.2.2; rw [hO] at h3; exact (h3 : False).elim
      | looked fr seen =>
        have e1 : cstep A (merge off ω ω'') O (.progress i s') = O := by simp only [cstep, hO]
        rw [e1]; exact triv
  | arrive i =>
    rcases hR.2 i with hs | hp
    · rw [show mapEv O F (.arrive i) = .arrive i by simp [mapEv, not_blk_of_sync hs]]
      cases hO : O.phase i with
      | moving st fr γ s₀ τ =>
        have hF : F.phase i = .moving st fr γ s₀ τ := hs.1.trans hO
        rw [cstep_arrive_moving _ _ _ hO, cstep_arrive_moving _ _ _ hF]
        exact rel_upd A i hR hR.1 (fun j hj => by simp [Function.update_of_ne hj])
          (fun j hj => by simp [Function.update_of_ne hj]) (Or.inl ⟨by simp, hs.2⟩)
      | idle =>
        have hF := hs.1.trans hO
        have e1 : cstep A (merge off ω ω'') O (.arrive i) = O := by simp only [cstep, hO]
        have e2 : cstep A ω'' F (.arrive i) = F := by simp only [cstep, hF]
        rw [e1, e2]; exact triv
      | looked fr seen =>
        have hF := hs.1.trans hO
        have e1 : cstep A (merge off ω ω'') O (.arrive i) = O := by simp only [cstep, hO]
        have e2 : cstep A ω'' F (.arrive i) = F := by simp only [cstep, hF]
        rw [e1, e2]; exact triv
    · rw [show mapEv O F (.arrive i) = .idle by simp [mapEv, blk_of_pend A hp], cstep_idle']
      cases hO : O.phase i with
      | moving st fr γ s₀ τ =>
        have hp2 := hp.2.2
        rw [hO] at hp2
        simp only [Pend] at hp2
        rw [cstep_arrive_moving _ _ _ hO]
        refine rel_upd A i hR hR.1 (fun j hj => by simp [Function.update_of_ne hj])
          (fun j _ => ⟨rfl, rfl⟩) (Or.inl ⟨by simp [hp.1], ?_⟩)
        show O.cnt i = F.cnt i + off i
        have := hp.2.1; have := hp2.1; omega
      | idle => have h3 := hp.2.2; rw [hO] at h3; exact (h3 : False).elim
      | looked fr seen =>
        have e1 : cstep A (merge off ω ω'') O (.arrive i) = O := by simp only [cstep, hO]
        rw [e1]; exact triv

/-- What one event does to robot `j`. -/
theorem cstep_shape (A : CurveProgram .none) {k : ℕ}
    (ω : CoinOutcome k) (S : CState k) (e : CEv k) (j : Fin k) :
    ((cstep A ω S e).phase j = S.phase j ∧ (cstep A ω S e).cnt j = S.cnt j) ∨
    (∃ fr, e = .look j fr ∧ S.phase j = .idle ∧
      (cstep A ω S e).phase j = .looked { fr with origin := S.pos j } S.pos ∧
      (cstep A ω S e).cnt j = S.cnt j) ∨
    (∃ fr seen, S.phase j = .looked fr seen ∧
      (cstep A ω S e).phase j = .moving (S.pos j) fr
        (A (cview .none fr seen j) (fun b => ω (S.cnt j, j, b))) 0 (fun b => ω (S.cnt j, j, b)) ∧
      (cstep A ω S e).cnt j = S.cnt j + 1) ∨
    (∃ st fr γ s₀ τ s', S.phase j = .moving st fr γ s₀ τ ∧
      (cstep A ω S e).phase j = .moving st fr γ s' τ ∧ (cstep A ω S e).cnt j = S.cnt j) ∨
    ((cstep A ω S e).phase j = .idle ∧ (cstep A ω S e).cnt j = S.cnt j) := by
  cases e with
  | idle => exact Or.inl ⟨rfl, rfl⟩
  | look i fr =>
    by_cases hji : j = i
    · subst hji
      cases h : S.phase j with
      | idle =>
        rw [cstep_look_idle _ _ _ fr h]
        exact Or.inr (Or.inl ⟨fr, rfl, rfl, by simp, rfl⟩)
      | looked fr' seen => exact Or.inl (by simp [cstep, h])
      | moving st fr' γ s₀ τ => exact Or.inl (by simp [cstep, h])
    · refine Or.inl ?_
      cases h : S.phase i <;> simp [cstep, h, Function.update_of_ne hji]
  | compute i =>
    by_cases hji : j = i
    · subst hji
      cases h : S.phase j with
      | looked fr seen =>
        rw [cstep_compute_looked _ _ _ h]
        exact Or.inr (Or.inr (Or.inl ⟨fr, seen, rfl, by simp, by simp⟩))
      | idle => exact Or.inl (by simp [cstep, h])
      | moving st fr γ s₀ τ => exact Or.inl (by simp [cstep, h])
    · refine Or.inl ?_
      cases h : S.phase i <;> simp [cstep, h, Function.update_of_ne hji]
  | progress i s' =>
    by_cases hji : j = i
    · subst hji
      cases h : S.phase j with
      | moving st fr γ s₀ τ =>
        by_cases hc : s₀ ≤ s' ∧ s' ≤ 1
        · rw [cstep_progress_moving _ _ _ s' h hc.1 hc.2]
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨st, fr, γ, s₀, τ, s', rfl, by simp, rfl⟩)))
        · have e1 : cstep A ω S (.progress j s') = S := by simp only [cstep, h, hc, ↓reduceIte]
          rw [e1]; exact Or.inl ⟨h, rfl⟩
      | idle => exact Or.inl (by simp [cstep, h])
      | looked fr seen => exact Or.inl (by simp [cstep, h])
    · refine Or.inl ?_
      cases h : S.phase i with
      | moving st fr γ s₀ τ =>
        by_cases hc : s₀ ≤ s' ∧ s' ≤ 1
        · rw [cstep_progress_moving _ _ _ s' h hc.1 hc.2]; simp [Function.update_of_ne hji]
        · have e1 : cstep A ω S (.progress i s') = S := by simp only [cstep, h, hc, ↓reduceIte]
          rw [e1]; exact ⟨rfl, rfl⟩
      | idle => simp [cstep, h]
      | looked fr seen => simp [cstep, h]
  | arrive i =>
    by_cases hji : j = i
    · subst hji
      cases h : S.phase j with
      | moving st fr γ s₀ τ =>
        rw [cstep_arrive_moving _ _ _ h]
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp, rfl⟩)))
      | idle => exact Or.inl (by simp [cstep, h])
      | looked fr seen => exact Or.inl (by simp [cstep, h])
    · refine Or.inl ?_
      cases h : S.phase i <;> simp [cstep, h, Function.update_of_ne hji]


/-- Run invariants: looked frames are centred at the robot's seen position; a moving robot
carries the tape of its last draw. -/
theorem run_inv (A : CurveProgram .none) {k : ℕ} (adv : CAdv k) (s : Config k)
    (ω : CoinOutcome k) (t : ℕ) :
    (∀ j fr seen, (crun A adv s ω t).phase j = .looked fr seen → fr.origin = seen j) ∧
    (∀ j st fr γ s₀ τ, (crun A adv s ω t).phase j = .moving st fr γ s₀ τ →
      τ = fun b => ω ((crun A adv s ω t).cnt j - 1, j, b)) := by
  induction t with
  | zero =>
    refine ⟨fun j fr seen h => ?_, fun j st fr γ s₀ τ h => ?_⟩ <;> simp [cstart] at h
  | succ t ih =>
    rw [crun_succ]
    refine ⟨fun j fr seen h => ?_, fun j st fr γ s₀ τ h => ?_⟩
    · rcases cstep_shape A ω (crun A adv s ω t) (evAt A adv s ω t) j with
        ⟨hp, -⟩ | ⟨fr', -, -, hp, -⟩ | ⟨fr', seen', -, hp, -⟩ |
          ⟨st, fr', γ, s₀, τ, s', -, hp, -⟩ | ⟨hp, -⟩ <;> rw [hp] at h
      · exact ih.1 j fr seen h
      · cases h; rfl
      all_goals cases h
    · rcases cstep_shape A ω (crun A adv s ω t) (evAt A adv s ω t) j with
        ⟨hp, hc⟩ | ⟨fr', -, -, hp, -⟩ | ⟨fr', seen', -, hp, hc⟩ |
          ⟨st', fr', γ', s₀', τ', s', hm, hp, hc⟩ | ⟨hp, -⟩ <;> rw [hp] at h
      · rw [hc]; exact ih.2 j st fr γ s₀ τ h
      · cases h
      · cases h; rw [hc]; simp
      · cases h; rw [hc]; exact ih.2 j _ _ _ _ _ hm
      · cases h

/-- Right-handed looked frames. -/
theorem rh_inv (A : CurveProgram .none) {k : ℕ} (adv : CAdv k) (s : Config k)
    (ω : CoinOutcome k) (hrh : RightHanded A s adv) (t : ℕ) :
    ∀ j fr seen, (crun A adv s ω t).phase j = .looked fr seen → 0 < fr.R.det := by
  induction t with
  | zero => intro j fr seen h; simp [cstart] at h
  | succ t ih =>
    intro j fr seen h
    rw [crun_succ] at h
    rcases cstep_shape A ω (crun A adv s ω t) (evAt A adv s ω t) j with
      ⟨hp, -⟩ | ⟨fr', he, hi, hp, -⟩ | ⟨_, _, -, hp, -⟩ | ⟨_, _, _, _, _, _, -, hp, -⟩ | ⟨hp, -⟩ <;>
      rw [hp] at h
    · exact ih j fr seen h
    · cases h; exact hrh ω t j fr' he hi
    all_goals cases h

/-- Every draw is recorded in some state of the history. -/
theorem run_rec (A : CurveProgram .none) {k : ℕ} (adv : CAdv k) (s : Config k)
    (ω : CoinOutcome k) (t : ℕ) (j : Fin k) (c : ℕ)
    (hc : c < (crun A adv s ω t).cnt j) :
    ∃ t' ≤ t, ((crun A adv s ω t').phase j).IsMoving ∧ (crun A adv s ω t').cnt j = c + 1 := by
  induction t with
  | zero => simp [cstart] at hc
  | succ t ih =>
    rw [crun_succ] at hc
    rcases cstep_shape A ω (crun A adv s ω t) (evAt A adv s ω t) j with
      ⟨-, h⟩ | ⟨-, -, -, -, h⟩ | ⟨fr, seen, -, hp, h⟩ | ⟨-, -, -, -, -, -, -, -, h⟩ | ⟨-, h⟩
    · rw [h] at hc; obtain ⟨t', ht', h'⟩ := ih hc; exact ⟨t', ht'.trans (Nat.le_succ t), h'⟩
    · rw [h] at hc; obtain ⟨t', ht', h'⟩ := ih hc; exact ⟨t', ht'.trans (Nat.le_succ t), h'⟩
    · rw [h] at hc
      rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | heq
      · obtain ⟨t', ht', h'⟩ := ih hlt; exact ⟨t', ht'.trans (Nat.le_succ t), h'⟩
      · refine ⟨t + 1, le_rfl, ?_, ?_⟩
        · rw [crun_succ, hp]; trivial
        · rw [crun_succ, h]; omega
    · rw [h] at hc; obtain ⟨t', ht', h'⟩ := ih hc; exact ⟨t', ht'.trans (Nat.le_succ t), h'⟩
    · rw [h] at hc; obtain ⟨t', ht', h'⟩ := ih hc; exact ⟨t', ht'.trans (Nat.le_succ t), h'⟩

/-- The state `crun A adv s ω t'` at an earlier time `t' ≤ t` occurs in the history
`chist A adv s ω t` (the states at times `t, t-1, …, 0`). -/
theorem crun_mem_chist (A : CurveProgram .none) {k : ℕ} (adv : CAdv k) (s : Config k)
    (ω : CoinOutcome k) {t' t : ℕ} (h : t' ≤ t) :
    crun A adv s ω t' ∈ chist A adv s ω t := by
  induction h with
  | refl => cases t' <;> simp [crun, chist]
  | step _ ih => exact List.mem_cons_of_mem _ ih

theorem mem_chist (A : CurveProgram .none) {k : ℕ} (adv : CAdv k) (s : Config k)
    (ω : CoinOutcome k) (t : ℕ) (S' : CState k) (h : S' ∈ chist A adv s ω t) :
    ∃ t' ≤ t, crun A adv s ω t' = S' := by
  induction t with
  | zero =>
    simp only [chist, List.mem_singleton] at h
    exact ⟨0, le_rfl, by rw [h]; rfl⟩
  | succ t ih =>
    simp only [chist, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨t + 1, le_rfl, h.symm⟩
    · obtain ⟨t', ht', h'⟩ := ih h; exact ⟨t', ht'.trans (Nat.le_succ t), h'⟩

/-- The tape of a moving phase. -/
def tapeOf {k : ℕ} : CPhase k → Coin
  | .moving _ _ _ _ τ => τ
  | _ => fun _ => false

open Classical in
/-- The coins read off a history (the drawn tapes are recorded). -/
def hatω {k : ℕ} (h : List (CState k)) : CoinOutcome k := fun x =>
  if hx : ∃ S' ∈ h, (S'.phase x.2.1).IsMoving ∧ S'.cnt x.2.1 = x.1 + 1 then
    tapeOf ((Classical.choose hx).phase x.2.1) x.2.2 else false

theorem hatω_spec (A : CurveProgram .none) {k : ℕ} (adv : CAdv k) (s : Config k)
    (ω : CoinOutcome k) (t : ℕ) (j : Fin k) (c b : ℕ)
    (hc : c < (crun A adv s ω t).cnt j) : hatω (chist A adv s ω t) (c, j, b) = ω (c, j, b) := by
  obtain ⟨t', ht', hm, hcnt⟩ := run_rec A adv s ω t j c hc
  have hx : ∃ S' ∈ chist A adv s ω t, (S'.phase j).IsMoving ∧ S'.cnt j = c + 1 :=
    ⟨_, crun_mem_chist A adv s ω ht', hm, hcnt⟩
  unfold hatω
  dsimp only
  rw [dite_eq_left hx]
  obtain ⟨hmem, hm', hc'⟩ := Classical.choose_spec hx
  obtain ⟨t'', -, heq⟩ := mem_chist A adv s ω t _ hmem
  rw [← heq] at hm' hc' ⊢
  cases hph : (crun A adv s ω t'').phase j with
  | moving st fr γ s₀ τ =>
    have h2 := (run_inv A adv s ω t'').2 j st fr γ s₀ τ hph
    show τ b = _
    rw [h2, hc']
    simp
  | idle => rw [hph] at hm'; exact (hm' : False).elim
  | looked fr seen => rw [hph] at hm'; exact (hm' : False).elim

/-! ### The fresh adversary -/

/-- Robots synchronised from the restart: idle, or looked at the current positions. -/
def Sync0 {k : ℕ} (S : CState k) (j : Fin k) : Prop :=
  S.phase j = .idle ∨ ∃ fr, S.phase j = .looked fr S.pos

open Classical in
/-- The coin offset of robot `j` (one more for a stale looked robot, whose draw is skipped). -/
def offR {k : ℕ} (S : CState k) (j : Fin k) : ℕ :=
  S.cnt j + if (∃ fr seen, S.phase j = .looked fr seen) ∧ ¬ Sync0 S j then 1 else 0

open Classical in
/-- The phase after the inserted *Looks*. -/
def ph0 {k : ℕ} (S : CState k) (j : Fin k) : CPhase k :=
  if h : ∃ fr, S.phase j = .looked fr S.pos then .looked (Classical.choose h) S.pos else .idle

open Classical in
/-- The inserted *Looks*: robot `t` looks with its recorded frame if it looked at the current
positions. -/
def preEv {k : ℕ} (S : CState k) (t : ℕ) : CEv k :=
  if ht : t < k then
    (if h : ∃ fr, S.phase ⟨t, ht⟩ = .looked fr S.pos then .look ⟨t, ht⟩ (Classical.choose h)
      else .idle)
  else .idle

/-- The fresh state during the inserted *Looks*. -/
def preSt {k : ℕ} (S : CState k) (t : ℕ) : CState k :=
  ⟨S.pos, fun j => if (j : ℕ) < t then ph0 S j else .idle, fun _ => 0⟩

/-- The fresh adversary. -/
def advR (A : CurveProgram .none) {k : ℕ} (adv : CAdv k) (s : Config k) (ω : CoinOutcome k) (T : ℕ) : CAdv k := fun t h =>
  if t < k then preEv (crun A adv s ω T) t else
    mapEv (crun A adv s (merge (offR (crun A adv s ω T)) ω (hatω h)) (T + (t - k)))
      (h.headD (cstart (crun A adv s ω T).pos))
      (adv (T + (t - k)) (chist A adv s (merge (offR (crun A adv s ω T)) ω (hatω h)) (T + (t - k))))

theorem frame_with_origin (fr : Frame) (p : P) (h : fr.origin = p) :
    { fr with origin := p } = fr := by
  subst h; rfl

theorem cstate_ext {k : ℕ} {S S' : CState k} (h1 : S.pos = S'.pos) (h2 : S.phase = S'.phase)
    (h3 : S.cnt = S'.cnt) : S = S' := by
  obtain ⟨p, ph, c⟩ := S
  obtain ⟨p', ph', c'⟩ := S'
  simp only at h1 h2 h3
  subst h1 h2 h3
  rfl

theorem preEv_cases {k : ℕ} (S : CState k) (t : ℕ) :
    preEv S t = .idle ∨ ∃ j fr, preEv S t = .look j fr ∧ S.phase j = .looked fr S.pos := by
  unfold preEv
  split_ifs with h1 h2
  · exact Or.inr ⟨_, _, rfl, Classical.choose_spec h2⟩
  · exact Or.inl rfl
  · exact Or.inl rfl

theorem preSt_not_moving {k : ℕ} (S : CState k) (t : ℕ) (i : Fin k) :
    ¬ ((preSt S t).phase i).IsMoving := by
  simp only [preSt]
  split_ifs
  · unfold ph0; split_ifs <;> exact fun h => h
  · exact fun h => h

theorem pre_run (A : CurveProgram .none) {k : ℕ} (S : CState k)
    (hor : ∀ j fr seen, S.phase j = .looked fr seen → fr.origin = seen j)
    (adv' : CAdv k) (hadv' : ∀ t, t < k → ∀ h, adv' t h = preEv S t) (ω'' : CoinOutcome k) :
    ∀ t, t ≤ k → crun A adv' S.pos ω'' t = preSt S t := by
  intro t
  induction t with
  | zero =>
    intro _
    apply cstate_ext <;> simp [preSt, cstart]
  | succ t ih =>
    intro ht
    have ht' : t < k := ht
    rw [crun_succ, ih ht'.le, show evAt A adv' S.pos ω'' t = preEv S t from hadv' t ht' _]
    by_cases h : ∃ fr, S.phase ⟨t, ht'⟩ = .looked fr S.pos
    · have he : preEv S t = .look ⟨t, ht'⟩ (Classical.choose h) := by
        simp only [preEv, dite_eq_left ht', dite_eq_left h]
      have hidle : (preSt S t).phase ⟨t, ht'⟩ = .idle := by simp [preSt]
      rw [he, cstep_look_idle _ _ _ _ hidle]
      have ho : (Classical.choose h).origin = S.pos ⟨t, ht'⟩ :=
        hor _ _ _ (Classical.choose_spec h)
      refine cstate_ext rfl ?_ rfl
      funext j
      by_cases hj : j = ⟨t, ht'⟩
      · subst hj
        simp [preSt, ph0, h, frame_with_origin _ _ ho]
      · have hj' : (j : ℕ) ≠ t := fun e => hj (Fin.ext e)
        simp only [Function.update_of_ne hj]
        show (if (j : ℕ) < t then ph0 S j else .idle) = (if (j : ℕ) < t + 1 then ph0 S j else .idle)
        by_cases hlt : (j : ℕ) < t
        · rw [ite_eq_left hlt, ite_eq_left (by omega)]
        · rw [ite_eq_right hlt, ite_eq_right (by omega)]
    · have he : preEv S t = .idle := by simp only [preEv, dite_eq_left ht', dite_eq_right h]
      rw [he, cstep_idle']
      refine cstate_ext rfl ?_ rfl
      funext j
      by_cases hj : j = ⟨t, ht'⟩
      · subst hj; simp [preSt, ph0, h]
      · have hj' : (j : ℕ) ≠ t := fun e => hj (Fin.ext e)
        show (if (j : ℕ) < t then ph0 S j else .idle) = (if (j : ℕ) < t + 1 then ph0 S j else .idle)
        by_cases hlt : (j : ℕ) < t
        · rw [ite_eq_left hlt, ite_eq_left (by omega)]
        · rw [ite_eq_right hlt, ite_eq_right (by omega)]

/-- The relation holds after the inserted *Looks*. -/
theorem base_rel (A : CurveProgram .none) {k : ℕ}
    (S : CState k) (hT : Settled A S) : Rel A (offR S) S (preSt S k) := by
  refine ⟨rfl, fun j => ?_⟩
  by_cases h0 : Sync0 S j
  · left
    refine ⟨?_, ?_⟩
    · simp only [preSt, j.isLt, ↓reduceIte, ph0]
      rcases h0 with h | h
      · have hne : ¬ ∃ fr, S.phase j = .looked fr S.pos := by
          rintro ⟨fr, hf⟩; rw [h] at hf; cases hf
        rw [dite_eq_right hne]; exact h.symm
      · rw [dite_eq_left h]; exact (Classical.choose_spec h).symm
    · simp [preSt, offR, h0]
  · right
    have hn : ¬ ∃ fr, S.phase j = .looked fr S.pos := fun h => h0 (Or.inr h)
    refine ⟨by simp [preSt, ph0, hn], rfl, ?_⟩
    rcases hT j with h | ⟨fr, seen, h, hs | hnull⟩ | ⟨st, fr, γ, s₀, τ, h, hc⟩
    · exact absurd (Or.inl h) h0
    · exact absurd (Or.inr ⟨fr, by rw [h, hs]⟩) h0
    · rw [h]
      simp only [Pend]
      refine ⟨?_, hnull⟩
      unfold offR
      rw [ite_eq_left ⟨⟨fr, seen, h⟩, h0⟩]
    · rw [h]
      simp only [Pend]
      refine ⟨?_, hc⟩
      unfold offR
      rw [ite_eq_right]
      · rfl
      · rintro ⟨⟨fr', seen', h'⟩, -⟩; rw [h] at h'; cases h'



theorem advR_lt (A : CurveProgram .none) {k : ℕ} (adv : CAdv k) (s : Config k) (ω : CoinOutcome k) (T : ℕ)
    
    {t : ℕ} (ht : t < k) (h : List (CState k)) :
    advR A adv s ω T t h = preEv (crun A adv s ω T) t := by
  simp only [advR, ite_eq_left ht]

theorem advR_ge (A : CurveProgram .none) {k : ℕ} (adv : CAdv k) (s : Config k) (ω : CoinOutcome k) (T : ℕ)
    
    (u : ℕ) (h : List (CState k)) :
    advR A adv s ω T (k + u) h =
      mapEv (crun A adv s (merge (offR (crun A adv s ω T)) ω (hatω h)) (T + u))
        (h.headD (cstart (crun A adv s ω T).pos))
        (adv (T + u) (chist A adv s (merge (offR (crun A adv s ω T)) ω (hatω h)) (T + u))) := by
  simp only [advR]
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem fresh_pre (A : CurveProgram .none) {k : ℕ} (adv : CAdv k) (s : Config k) (ω : CoinOutcome k) (T : ℕ)
    
    (ω'' : CoinOutcome k) (t : ℕ) (ht : t ≤ k) :
    crun A (advR A adv s ω T) (posRun A adv s ω T) ω'' t = preSt (crun A adv s ω T) t :=
  pre_run A (crun A adv s ω T) (run_inv A adv s ω T).1 (advR A adv s ω T)
    (fun _ ht h => advR_lt A adv s ω T ht h) ω'' t ht

theorem ev_eq (A : CurveProgram .none) {k : ℕ} (adv : CAdv k) (s : Config k) (ω : CoinOutcome k) (T : ℕ)
    
    (ω'' : CoinOutcome k) (u : ℕ)
    (hR : Rel A (offR (crun A adv s ω T))
      (crun A adv s (merge (offR (crun A adv s ω T)) ω ω'') (T + u))
      (crun A (advR A adv s ω T) (posRun A adv s ω T) ω'' (k + u))) :
    evAt A (advR A adv s ω T) (posRun A adv s ω T) ω'' (k + u) =
      mapEv (crun A adv s (merge (offR (crun A adv s ω T)) ω ω'') (T + u))
        (crun A (advR A adv s ω T) (posRun A adv s ω T) ω'' (k + u))
        (evAt A adv s (merge (offR (crun A adv s ω T)) ω ω'') (T + u)) := by
  have hle := cnt_le_of_rel A hR
  have hp := crun_past A adv s (merge (offR (crun A adv s ω T)) ω ω'')
    (merge (offR (crun A adv s ω T)) ω
      (hatω (chist A (advR A adv s ω T) (posRun A adv s ω T) ω'' (k + u)))) (T + u) ?_ le_rfl
  · rw [hp.1, hp.2]
    exact advR_ge A adv s ω T u _
  · intro c i b hc
    simp only [merge]
    split_ifs with h1
    · rfl
    · exact (hatω_spec A (advR A adv s ω T) (posRun A adv s ω T) ω'' (k + u) i
        (c - offR (crun A adv s ω T) i) b (by have := hle i; omega)).symm

theorem main_rel (A : CurveProgram .none) {k : ℕ} (adv : CAdv k) (s : Config k) (ω : CoinOutcome k) (T : ℕ)
    
    (hT : Settled A (crun A adv s ω T)) (ω'' : CoinOutcome k) (u : ℕ) :
    Rel A (offR (crun A adv s ω T))
      (crun A adv s (merge (offR (crun A adv s ω T)) ω ω'') (T + u))
      (crun A (advR A adv s ω T) (posRun A adv s ω T) ω'' (k + u)) := by
  induction u with
  | zero =>
    have h1 : crun A adv s (merge (offR (crun A adv s ω T)) ω ω'') T = crun A adv s ω T := by
      refine (crun_past A adv s ω _ T (fun c i b hc => ?_) le_rfl).1.symm
      have hle : (crun A adv s ω T).cnt i ≤ offR (crun A adv s ω T) i := Nat.le_add_right _ _
      simp only [merge]
      rw [ite_eq_left (lt_of_lt_of_le hc hle)]
    rw [Nat.add_zero, Nat.add_zero, h1, fresh_pre A adv s ω T ω'' k le_rfl]
    exact base_rel A _ hT
  | succ u ih =>
    rw [show T + (u + 1) = T + u + 1 by omega, show k + (u + 1) = k + u + 1 by omega,
      crun_succ, crun_succ, ev_eq A adv s ω T ω'' u ih]
    exact (rel_step A _ ω ω'' ih _).1

theorem sync_persist (A : CurveProgram .none) {k : ℕ} (adv : CAdv k) (s : Config k) (ω : CoinOutcome k) (T : ℕ)
    
    (hT : Settled A (crun A adv s ω T)) (ω'' : CoinOutcome k) (u : ℕ)
    (j : Fin k)
    (h : SyncR (offR (crun A adv s ω T))
      (crun A adv s (merge (offR (crun A adv s ω T)) ω ω'') (T + u))
      (crun A (advR A adv s ω T) (posRun A adv s ω T) ω'' (k + u)) j) (v : ℕ) :
    SyncR (offR (crun A adv s ω T))
      (crun A adv s (merge (offR (crun A adv s ω T)) ω ω'') (T + (u + v)))
      (crun A (advR A adv s ω T) (posRun A adv s ω T) ω'' (k + (u + v))) j := by
  induction v with
  | zero => exact h
  | succ v ih =>
    have hR := main_rel A adv s ω T hT ω'' (u + v)
    rw [show T + (u + (v + 1)) = T + (u + v) + 1 by omega,
      show k + (u + (v + 1)) = k + (u + v) + 1 by omega,
      crun_succ, crun_succ, ev_eq A adv s ω T ω'' (u + v) hR]
    exact (rel_step A _ ω ω'' hR _).2 j ih

theorem looks_orig (A : CurveProgram .none) {k : ℕ} (adv : CAdv k) (s : Config k) (ω : CoinOutcome k) (T : ℕ)
    
    (hT : Settled A (crun A adv s ω T)) (ω'' : CoinOutcome k) (u : ℕ)
    (h : Looks A (posRun A adv s ω T) (advR A adv s ω T) ω'' (k + u)) :
    Looks A s adv (merge (offR (crun A adv s ω T)) ω ω'') (T + u) := by
  obtain ⟨j, fr, he, hidle⟩ := h
  have hR := main_rel A adv s ω T hT ω'' u
  rw [ev_eq A adv s ω T ω'' u hR] at he
  obtain ⟨he', hnb⟩ := mapEv_look he
  exact ⟨j, fr, he', idle_of_notBlk hnb hidle⟩


theorem fair_R {A : CurveProgram .none} {k : ℕ} {adv : CAdv k} {s : Config k} (ω : CoinOutcome k) (T : ℕ)
    
    {δ : ℝ} (hadv : AdmYamauchi k A s δ adv) (hT : Settled A (crun A adv s ω T)) :
    Fair A (posRun A adv s ω T) (advR A adv s ω T) := by
  intro ω'' i T'
  obtain ⟨t1, ht1, he1, hm1⟩ := hadv.2.1 (merge (offR (crun A adv s ω T)) ω ω'') i (T + T')
  obtain ⟨t2, ht2, he2, hm2⟩ := hadv.2.1 (merge (offR (crun A adv s ω T)) ω ω'') i (t1 + 1)
  obtain ⟨u1, rfl⟩ : ∃ u1, t1 = T + u1 := ⟨t1 - T, by omega⟩
  obtain ⟨u2, rfl⟩ : ∃ u2, t2 = T + u2 := ⟨t2 - T, by omega⟩
  have hsync1 : SyncR (offR (crun A adv s ω T))
      (crun A adv s (merge (offR (crun A adv s ω T)) ω ω'') (T + (u1 + 1)))
      (crun A (advR A adv s ω T) (posRun A adv s ω T) ω'' (k + (u1 + 1))) i := by
    rcases (main_rel A adv s ω T hT ω'' (u1 + 1)).2 i with h | h
    · exact h
    · exfalso
      have h3 := h.2.2
      have hid : (crun A adv s (merge (offR (crun A adv s ω T)) ω ω'') (T + (u1 + 1))).phase i
          = .idle := by
        rw [show T + (u1 + 1) = T + u1 + 1 by omega, crun_succ, he1]
        cases hph : (crun A adv s (merge (offR (crun A adv s ω T)) ω ω'') (T + u1)).phase i with
        | moving st fr γ s₀ τ => rw [cstep_arrive_moving _ _ _ hph]; simp
        | idle => rw [hph] at hm1; exact (hm1 : False).elim
        | looked fr seen => rw [hph] at hm1; exact (hm1 : False).elim
      rw [hid] at h3; exact h3
  have hsync2 := sync_persist A adv s ω T hT ω'' (u1 + 1) i hsync1 (u2 - (u1 + 1))
  rw [show u1 + 1 + (u2 - (u1 + 1)) = u2 by omega] at hsync2
  refine ⟨k + u2, by omega, ?_, ?_⟩
  · rw [ev_eq A adv s ω T ω'' u2 (main_rel A adv s ω T hT ω'' u2), he2]
    simp [mapEv, not_blk_of_sync hsync2]
  · rw [hsync2.1]; exact hm2

theorem nonRigid_R {A : CurveProgram .none} {k : ℕ} {adv : CAdv k} {s : Config k} (ω : CoinOutcome k) (T : ℕ)
    
    {δ : ℝ} (hadv : AdmYamauchi k A s δ adv)
    (hT : Settled A (crun A adv s ω T)) :
    NonRigid A (posRun A adv s ω T) δ (advR A adv s ω T) := by
  intro ω'' t i he st fr γ s₀ τ hph
  by_cases ht : t < k
  · exfalso
    have h0 : evAt A (advR A adv s ω T) (posRun A adv s ω T) ω'' t = preEv (crun A adv s ω T) t :=
      advR_lt A adv s ω T ht _
    rw [h0] at he
    rcases preEv_cases (crun A adv s ω T) t with h | ⟨j, fr', h, -⟩ <;> rw [h] at he <;> cases he
  · obtain ⟨u, rfl⟩ : ∃ u, t = k + u := ⟨t - k, by omega⟩
    have hR := main_rel A adv s ω T hT ω'' u
    rw [ev_eq A adv s ω T ω'' u hR] at he
    have he' := mapEv_arrive he
    have hs := sync_of_notIdle A hR (i := i) (by rw [hph]; exact fun h => h)
    exact hadv.2.2.1 _ (T + u) i he' st fr γ s₀ τ (hs.1.symm.trans hph)

theorem rightHanded_R {A : CurveProgram .none} {k : ℕ} {adv : CAdv k} {s : Config k} (ω : CoinOutcome k) (T : ℕ)
    
    {δ : ℝ} (hadv : AdmYamauchi k A s δ adv)
    (hT : Settled A (crun A adv s ω T)) :
    RightHanded A (posRun A adv s ω T) (advR A adv s ω T) := by
  intro ω'' t i fr he hidle
  by_cases ht : t < k
  · have h0 : evAt A (advR A adv s ω T) (posRun A adv s ω T) ω'' t = preEv (crun A adv s ω T) t :=
      advR_lt A adv s ω T ht _
    rw [h0] at he
    rcases preEv_cases (crun A adv s ω T) t with h | ⟨j, fr', h, hl⟩ <;> rw [h] at he
    · cases he
    · cases he
      exact rh_inv A adv s ω hadv.2.2.2.1 T _ _ _ hl
  · obtain ⟨u, rfl⟩ : ∃ u, t = k + u := ⟨t - k, by omega⟩
    have hR := main_rel A adv s ω T hT ω'' u
    rw [ev_eq A adv s ω T ω'' u hR] at he
    obtain ⟨he', hnb⟩ := mapEv_look he
    exact hadv.2.2.2.1 _ (T + u) i fr he' (idle_of_notBlk hnb hidle)

theorem strictProgress_R {A : CurveProgram .none} {k : ℕ} {adv : CAdv k} {s : Config k} (ω : CoinOutcome k) (T : ℕ)
    
    {δ : ℝ} (hadv : AdmYamauchi k A s δ adv)
    (hT : Settled A (crun A adv s ω T)) :
    StrictProgress A (posRun A adv s ω T) (advR A adv s ω T) := by
  intro ω'' i t₁ t₂ hlt hL1 hL2 hcnt st fr γ s₁ τ st' fr' γ' s₂ τ' h1 h2
  have hk1 : k ≤ t₁ := by
    by_contra hk
    have hn := preSt_not_moving (crun A adv s ω T) t₁ i
    rw [← fresh_pre A adv s ω T ω'' t₁ (by omega), h1] at hn
    exact hn trivial
  obtain ⟨u1, rfl⟩ : ∃ u, t₁ = k + u := ⟨t₁ - k, by omega⟩
  obtain ⟨u2, rfl⟩ : ∃ u, t₂ = k + u := ⟨t₂ - k, by omega⟩
  have hR1 := main_rel A adv s ω T hT ω'' u1
  have hR2 := main_rel A adv s ω T hT ω'' u2
  have hs1 := sync_of_notIdle A hR1 (i := i) (by rw [h1]; exact fun h => h)
  have hs2 := sync_of_notIdle A hR2 (i := i) (by rw [h2]; exact fun h => h)
  have hc1 := hs1.2
  have hc2 := hs2.2
  exact hadv.2.2.2.2 _ i (T + u1) (T + u2) (by omega) (looks_orig A adv s ω T hT ω'' u1 hL1)
    (looks_orig A adv s ω T hT ω'' u2 hL2) (by omega) st fr γ s₁ τ st' fr' γ' s₂ τ'
    (hs1.1.symm.trans h1) (hs2.1.symm.trans h2)



/-- **Restart from a settled state.**  The suffix of an admitted run from a settled state at time
`T` is, after `m` inserted events that keep the positions, a fresh run from the positions at `T`
under an adversary admitted in Yamauchi's class. -/
theorem restart_settled {A : CurveProgram .none} {k : ℕ} {s : Config k} {δ : ℝ} {adv : CAdv k}
    (hadv : AdmYamauchi k A s δ adv) (ω : CoinOutcome k) (T : ℕ)
    (hT : Settled A (crun A adv s ω T)) :
    ∃ (adv' : CAdv k) (ω' : CoinOutcome k) (m : ℕ),
      AdmYamauchi k A (posRun A adv s ω T) δ adv' ∧
      ∀ t, posRun A adv' (posRun A adv s ω T) ω' (m + t) = posRun A adv s ω (T + t) := by
  refine ⟨advR A adv s ω T, fun x => ω (x.1 + offR (crun A adv s ω T) x.2.1, x.2.1, x.2.2), k,
    ⟨hadv.1, fair_R ω T hadv hT, nonRigid_R ω T hadv hT, rightHanded_R ω T hadv hT,
      strictProgress_R ω T hadv hT⟩, fun t => ?_⟩
  have hm : merge (offR (crun A adv s ω T)) ω
      (fun x => ω (x.1 + offR (crun A adv s ω T) x.2.1, x.2.1, x.2.2)) = ω := by
    funext x
    obtain ⟨c, j, b⟩ := x
    simp only [merge]
    split_ifs with h
    · rfl
    · rw [Nat.sub_add_cancel (Nat.le_of_not_lt h)]
  have := (main_rel A adv s ω T hT
    (fun x => ω (x.1 + offR (crun A adv s ω T) x.2.1, x.2.1, x.2.2)) t).1
  rw [hm] at this
  exact this.symm

end

end MobilityMatters.Survey.PatternFormation.RandomizedChiralityPhases
