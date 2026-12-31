module

public import MobilityMatters.Survey.Dispersion.CrashRotor

@[expose] public section

/-!
# The parity rotor-router disperses despite one crash: the abstract run

`CrashRun` is a **synchronous** run of the rule `CrashRotor.crule` on a port-labelled graph,
with at most one crashed agent: every agent that has not crashed follows the rule in every
round, and the crashed agent (if any) follows it until its crash round `tc` and is frozen
afterwards -- same node, same memory, still visible.  The theorem `CrashRun.disperses` says
that the **correct** agents eventually occupy pairwise distinct nodes and stay there (a
correct agent may share its node with the crashed one).  The engine runs of the generated
crash models are such runs (`CrashRotorSolver.lean`).

The proof:
* the parity bit of an agent that has followed the rule up to round `t` is `t mod 2`
  (`par_eq`); the crashed agent shows the bit of its crash round forever (`ghost_par`);
* at most one correct settled agent per node (`uniqS`), and correct settled agents never move;
* once the set of correct settled agents is stable, a node visited by a correct walker has a
  correct settled agent (`empty_no_walker`): a walker spends two rounds at a node, and in one of
  them the crashed agent looks dead, so the walker of smallest label settles;
* on such a node the rounds where the crashed agent looks live are idle, and the other rounds
  are exact rotor-router rounds (`rot_step`, `adv_dep`), so a node visited infinitely often
  sends correct walkers through each of its ports infinitely often (`propagate`);
* the graph is connected and `k ≤ n`: a correct walker that never settles would reach a node
  without a correct settled agent.
-/

namespace MobilityMatters.Survey.Dispersion.CrashRotor

open Classical
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Dispersion.UniformRotor (toPort moveTo PAdj)

/-- **A synchronous run of the rule with at most one crash.** -/
structure CrashRun (n D k : ℕ) where
  G : PortGraph (Fin n) D
  pos : ℕ → Fin k → Fin n
  lt : ℕ → Fin k → CMem D
  O : ℕ → Fin k → Multiset (CMem D)
  hO : ∀ t i m, m ∈ O t i ↔ ∃ a, a ≠ i ∧ pos t a = pos t i ∧ lt t a = m
  crashed : Set (Fin k)
  hsub : crashed.Subsingleton
  tc : Fin k → ℕ
  hstep : ∀ t i, (i ∉ crashed ∨ t < tc i) →
    pos (t + 1) i = moveTo G (pos t i) (crule D (G.degree (pos t i)) (lt t i) (O t i)).2 ∧
    lt (t + 1) i = (crule D (G.degree (pos t i)) (lt t i) (O t i)).1
  hfrozen : ∀ t i, i ∈ crashed → tc i ≤ t → pos (t + 1) i = pos t i ∧ lt (t + 1) i = lt t i
  lab : Fin k → ℕ
  hlab : Function.Injective lab
  hlab0 : ∀ i, (lt 0 i).label = some (lab i)
  hinit : ∀ i, crole (lt 0 i) = .walker false false
  hkn : k ≤ n
  hconn : ∀ u v, Relation.ReflTransGen (PAdj G) u v

namespace CrashRun

variable {n D k : ℕ} (R : CrashRun n D k)

/-! ## Labels, parity, the crashed agent -/

theorem fol_or_frozen (t : ℕ) (i : Fin k) :
    (i ∉ R.crashed ∨ t < R.tc i) ∨ (i ∈ R.crashed ∧ R.tc i ≤ t) := by
  by_cases h : i ∈ R.crashed
  · by_cases h2 : t < R.tc i
    · exact Or.inl (Or.inr h2)
    · exact Or.inr ⟨h, by omega⟩
  · exact Or.inl (Or.inl h)

theorem label_eq (t : ℕ) (i : Fin k) : (R.lt t i).label = some (R.lab i) := by
  induction t with
  | zero => exact R.hlab0 i
  | succ t ih =>
    rcases R.fol_or_frozen t i with h | h
    · rw [(R.hstep t i h).2, crule_label, ih]
    · rw [(R.hfrozen t i h.1 h.2).2, ih]

theorem key_eq (t : ℕ) (i : Fin k) : ckey (R.lt t i) = R.lab i := by
  simp [ckey, R.label_eq]

/-- **The parity bit** of an agent that has followed the rule up to round `t` is `t mod 2`. -/
theorem par_eq : ∀ t i, (i ∉ R.crashed ∨ t ≤ R.tc i) → (crole (R.lt t i)).par = Nat.bodd t := by
  intro t
  induction t with
  | zero => intro i _; rw [R.hinit i]; rfl
  | succ t ih =>
    intro i h
    have hf : i ∉ R.crashed ∨ t < R.tc i := h.imp id (fun h => by omega)
    rw [(R.hstep t i hf).2, crule_par, ih i (h.imp id (fun h => by omega)), Nat.bodd_succ]

theorem frozen_eq {i : Fin k} (hi : i ∈ R.crashed) :
    ∀ j, R.pos (R.tc i + j) i = R.pos (R.tc i) i ∧ R.lt (R.tc i + j) i = R.lt (R.tc i) i := by
  intro j
  induction j with
  | zero => exact ⟨rfl, rfl⟩
  | succ j ih =>
    obtain ⟨h1, h2⟩ := R.hfrozen (R.tc i + j) i hi (by omega)
    rw [← Nat.add_assoc, h1, h2]; exact ih

theorem frozen_le {i : Fin k} (hi : i ∈ R.crashed) {t : ℕ} (ht : R.tc i ≤ t) :
    R.pos t i = R.pos (R.tc i) i ∧ R.lt t i = R.lt (R.tc i) i := by
  have := R.frozen_eq hi (t - R.tc i)
  rwa [Nat.add_sub_cancel' ht] at this

/-- The crashed agent shows the parity bit of its crash round forever. -/
theorem ghost_par {i : Fin k} (hi : i ∈ R.crashed) {t : ℕ} (ht : R.tc i ≤ t) :
    (crole (R.lt t i)).par = Nat.bodd (R.tc i) := by
  rw [(R.frozen_le hi ht).2]; exact R.par_eq _ i (Or.inr le_rfl)

/-- An agent with the wrong parity bit has crashed before. -/
theorem crashed_of_par {t : ℕ} {a : Fin k} (h : (crole (R.lt t a)).par ≠ Nat.bodd t) :
    a ∈ R.crashed ∧ R.tc a < t := by
  by_contra hc
  apply h
  apply R.par_eq
  by_cases ha : a ∈ R.crashed
  · right; by_contra h2; exact hc ⟨ha, by omega⟩
  · left; exact ha

theorem exists_Tc : ∃ Tc, ∀ g ∈ R.crashed, R.tc g < Tc := by
  by_cases h : ∃ g, g ∈ R.crashed
  · obtain ⟨g, hg⟩ := h
    exact ⟨R.tc g + 1, fun g' hg' => by rw [R.hsub hg' hg]; omega⟩
  · push Not at h
    exact ⟨0, fun g hg => absurd hg (h g)⟩

/-- The crashed agent stands on `v` and looks live in round `t`. -/
def Ghost (t : ℕ) (v : Fin n) : Prop :=
  ∃ g ∈ R.crashed, R.pos (R.tc g) g = v ∧ Nat.bodd (R.tc g) = Nat.bodd t

/-- The crashed agent stands on `v`. -/
def GhostAt (v : Fin n) : Prop := ∃ g ∈ R.crashed, R.pos (R.tc g) g = v

theorem ghostAt_of_ghost {t : ℕ} {v : Fin n} (h : R.Ghost t v) : R.GhostAt v :=
  let ⟨g, hg, hv, _⟩ := h; ⟨g, hg, hv⟩

theorem ghost_alt {t : ℕ} {v : Fin n} (h : R.Ghost t v) : ¬ R.Ghost (t + 1) v := by
  rintro ⟨g', hg', -, h2'⟩
  obtain ⟨g, hg, -, h2⟩ := h
  rw [R.hsub hg' hg, h2, Nat.bodd_succ] at h2'
  cases Nat.bodd t <;> simp at h2'

/-! ## The co-located agents -/

theorem forall_O {t : ℕ} {i : Fin k} {P : CMem D → Prop} :
    (∀ m ∈ R.O t i, P m) ↔ ∀ a, a ≠ i → R.pos t a = R.pos t i → P (R.lt t a) := by
  constructor
  · intro h a ha hp
    exact h _ ((R.hO t i _).2 ⟨a, ha, hp, rfl⟩)
  · intro h m hm
    obtain ⟨a, ha, hp, rfl⟩ := (R.hO t i m).1 hm
    exact h a ha hp

theorem exists_O {t : ℕ} {i : Fin k} {P : CMem D → Prop} :
    (∃ m ∈ R.O t i, P m) ↔ ∃ a, a ≠ i ∧ R.pos t a = R.pos t i ∧ P (R.lt t a) := by
  constructor
  · rintro ⟨m, hm, hp⟩
    obtain ⟨a, ha, hpa, rfl⟩ := (R.hO t i m).1 hm
    exact ⟨a, ha, hpa, hp⟩
  · rintro ⟨a, ha, hp, hP⟩
    exact ⟨_, (R.hO t i _).2 ⟨a, ha, hp, rfl⟩, hP⟩

/-- A live-looking agent on a node where the crashed agent does not look live is correct. -/
theorem live_correct {Tc : ℕ} (hTc : ∀ g ∈ R.crashed, R.tc g < Tc) {t : ℕ} (ht : Tc ≤ t)
    {a : Fin k} (hg : ¬ R.Ghost t (R.pos t a)) (hp : (crole (R.lt t a)).par = Nat.bodd t) :
    a ∉ R.crashed := by
  intro ha
  have hle : R.tc a ≤ t := by have := hTc a ha; omega
  apply hg
  refine ⟨a, ha, (R.frozen_le ha hle).1.symm, ?_⟩
  rw [← R.ghost_par ha hle, hp]

/-- A dead agent seen by a correct agent is the crashed agent, at the node. -/
theorem dd_ghostAt {t : ℕ} {i : Fin k} (hd : Dd (R.lt t i) (R.O t i)) (hi : i ∉ R.crashed) :
    R.GhostAt (R.pos t i) := by
  obtain ⟨a, -, hpa, hne⟩ := R.exists_O.1 hd
  rw [R.par_eq t i (Or.inl hi)] at hne
  obtain ⟨ha, htc⟩ := R.crashed_of_par hne
  exact ⟨a, ha, by rw [← (R.frozen_le ha htc.le).1, hpa]⟩

/-- For a correct agent after every crash, a dead agent is visible exactly when the crashed
agent stands on the node and looks dead. -/
theorem dd_iff {Tc : ℕ} (hTc : ∀ g ∈ R.crashed, R.tc g < Tc) {t : ℕ} (ht : Tc ≤ t)
    {i : Fin k} (hi : i ∉ R.crashed) :
    Dd (R.lt t i) (R.O t i) ↔ R.GhostAt (R.pos t i) ∧ ¬ R.Ghost t (R.pos t i) := by
  constructor
  · intro hd
    refine ⟨R.dd_ghostAt hd hi, ?_⟩
    rintro ⟨g, hg, -, hgp⟩
    obtain ⟨a, -, -, hne⟩ := R.exists_O.1 hd
    rw [R.par_eq t i (Or.inl hi)] at hne
    obtain ⟨ha, htc⟩ := R.crashed_of_par hne
    rw [R.ghost_par ha htc.le, R.hsub ha hg, hgp] at hne
    exact hne rfl
  · rintro ⟨⟨g, hg, hgv⟩, hng⟩
    have hle : R.tc g ≤ t := by have := hTc g hg; omega
    refine R.exists_O.2 ⟨g, fun e => hi (e ▸ hg), by rw [(R.frozen_le hg hle).1, hgv], ?_⟩
    rw [R.ghost_par hg hle, R.par_eq t i (Or.inl hi)]
    intro e
    exact hng ⟨g, hg, hgv, e⟩

/-! ## The steps -/

/-- An agent is settled. -/
def IsS (t : ℕ) (i : Fin k) : Prop := (crole (R.lt t i)).isS = true

theorem isS_iff {t : ℕ} {i : Fin k} : R.IsS t i ↔ ∃ g p, crole (R.lt t i) = .settled g p := by
  unfold IsS
  rcases crole (R.lt t i) with ⟨r, p⟩ | ⟨g, p⟩ <;> simp [CRole.isS]

theorem walker_of_not_isS {t : ℕ} {i : Fin k} (h : ¬ R.IsS t i) :
    ∃ r p, crole (R.lt t i) = .walker r p := by
  unfold IsS at h
  rcases hr : crole (R.lt t i) with ⟨r, p⟩ | ⟨g, p⟩
  · exact ⟨r, p, rfl⟩
  · rw [hr] at h; simp [CRole.isS] at h

/-- The step of a settled agent that follows the rule. -/
theorem settled_step {t : ℕ} {i : Fin k} {g p : Bool} (hf : i ∉ R.crashed ∨ t < R.tc i)
    (h : crole (R.lt t i) = .settled g p) :
    R.pos (t + 1) i = R.pos t i ∧
      R.lt (t + 1) i = mkC D (.settled (g || decide (Dd (R.lt t i) (R.O t i))) (!p))
        (if ¬ Idle (R.lt t i) (R.O t i) ∧ RW (R.lt t i) (R.O t i) then
          (crot (R.lt t i) + 1) % R.G.degree (R.pos t i) else crot (R.lt t i))
        (R.lt t i).label := by
  obtain ⟨hp, hl⟩ := R.hstep t i hf
  rw [crule_settled h] at hp hl
  exact ⟨hp, hl⟩

/-- **A settled agent stays settled and never moves.** -/
theorem isS_succ {t : ℕ} {i : Fin k} (h : R.IsS t i) :
    R.IsS (t + 1) i ∧ R.pos (t + 1) i = R.pos t i := by
  rcases R.fol_or_frozen t i with hf | hf
  · obtain ⟨g, p, hgp⟩ := R.isS_iff.1 h
    obtain ⟨hp, hl⟩ := R.settled_step hf hgp
    refine ⟨?_, hp⟩
    unfold IsS; rw [hl, crole_mkC]; rfl
  · obtain ⟨hp, hl⟩ := R.hfrozen t i hf.1 hf.2
    exact ⟨by unfold IsS; rw [hl]; exact h, hp⟩

theorem isS_le {t s : ℕ} (hts : t ≤ s) {i : Fin k} (h : R.IsS t i) :
    R.IsS s i ∧ R.pos s i = R.pos t i := by
  induction s, hts using Nat.le_induction with
  | base => exact ⟨h, rfl⟩
  | succ s _ ih =>
    obtain ⟨h1, h2⟩ := R.isS_succ ih.1
    exact ⟨h1, h2.trans ih.2⟩

/-- **The step of a walker** that follows the rule: it stays (and is ready), or it leaves
through the rotor read on its node, or it settles. -/
theorem walker_step {t : ℕ} {i : Fin k} {r p : Bool} (hf : i ∉ R.crashed ∨ t < R.tc i)
    (h : crole (R.lt t i) = .walker r p) :
    (R.pos (t + 1) i = R.pos t i ∧ crole (R.lt (t + 1) i) = .walker true (!p)) ∨
    (r = true ∧ ¬ Idle (R.lt t i) (R.O t i) ∧ LS (R.lt t i) (R.O t i) ∧
      MinR (R.lt t i) (R.O t i) ∧ ∃ q, toPort D (sRot (R.lt t i) (R.O t i)) = some q ∧
      R.pos (t + 1) i = R.G.nbr (R.pos t i) q ∧ crole (R.lt (t + 1) i) = .walker false (!p)) ∨
    (¬ Idle (R.lt t i) (R.O t i) ∧ ¬ LS (R.lt t i) (R.O t i) ∧ MinW (R.lt t i) (R.O t i) ∧
      R.pos (t + 1) i = R.pos t i ∧
      R.lt (t + 1) i = mkC D (.settled (decide (Dd (R.lt t i) (R.O t i))) (!p)) 0
        (R.lt t i).label) := by
  obtain ⟨hp, hl⟩ := R.hstep t i hf
  rcases crule_walker_cases (deg := R.G.degree (R.pos t i)) (O := R.O t i) h with
    he | ⟨hr, hi, hs, hm, q, hq, he⟩ | ⟨hi, hs, hm, he⟩
  · left; rw [he] at hp hl; exact ⟨hp, by rw [hl, crole_mkC]⟩
  · right; left
    rw [he] at hp hl
    exact ⟨hr, hi, hs, hm, q, hq, hp, by rw [hl, crole_mkC]⟩
  · right; right
    rw [he] at hp hl
    exact ⟨hi, hs, hm, hp, hl⟩

/-- A ready correct walker stood on the same node in the previous round. -/
theorem ready_prev {t : ℕ} {x : Fin k} (hx : x ∉ R.crashed)
    (h : (crole (R.lt (t + 1) x)).isR = true) : R.pos (t + 1) x = R.pos t x ∧ ¬ R.IsS t x := by
  have hns : ¬ R.IsS t x := by
    intro hs
    have := (R.isS_succ hs).1
    obtain ⟨g, p, hgp⟩ := R.isS_iff.1 this
    rw [hgp] at h; simp [CRole.isR] at h
  refine ⟨?_, hns⟩
  obtain ⟨r, p, hrp⟩ := R.walker_of_not_isS hns
  rcases R.walker_step (Or.inl hx) hrp with ⟨hp, -⟩ | ⟨-, -, -, -, q, -, -, hw⟩ |
    ⟨-, -, -, -, hl⟩
  · exact hp
  · rw [hw] at h; simp [CRole.isR] at h
  · rw [hl, crole_mkC] at h; simp [CRole.isR] at h

/-! ## At most one correct settled agent per node -/

theorem uniqS : ∀ t a b, a ∉ R.crashed → b ∉ R.crashed → R.IsS t a → R.IsS t b →
    R.pos t a = R.pos t b → a = b := by
  intro t
  induction t with
  | zero =>
    intro a _ _ _ ha
    exfalso; unfold IsS at ha; rw [R.hinit a] at ha; simp [CRole.isS] at ha
  | succ t ih =>
    -- a walker that becomes settled settles in place, with `MinW` and without `LS`
    have became : ∀ x, x ∉ R.crashed → ¬ R.IsS t x → R.IsS (t + 1) x →
        R.pos (t + 1) x = R.pos t x ∧ ¬ LS (R.lt t x) (R.O t x) ∧ MinW (R.lt t x) (R.O t x) := by
      intro x hx hn hs
      obtain ⟨r, p, hrp⟩ := R.walker_of_not_isS hn
      rcases R.walker_step (Or.inl hx) hrp with ⟨-, hw⟩ | ⟨-, -, -, -, q, -, -, hw⟩ |
        ⟨-, hls, hm, hp, -⟩
      · unfold IsS at hs; rw [hw] at hs; simp [CRole.isS] at hs
      · unfold IsS at hs; rw [hw] at hs; simp [CRole.isS] at hs
      · exact ⟨hp, hls, hm⟩
    -- a settled agent at the node of a settling walker contradicts `¬ LS`
    have blocks : ∀ a x, a ∉ R.crashed → x ∉ R.crashed → R.IsS t a → ¬ R.IsS t x →
        R.pos t a = R.pos t x → LS (R.lt t x) (R.O t x) := by
      intro a x ha hx hsa hnx hp
      refine R.exists_O.2 ⟨a, fun e => hnx (e ▸ hsa), hp, ?_, hsa⟩
      rw [R.par_eq t a (Or.inl ha), R.par_eq t x (Or.inl hx)]
    intro a b ha hb hsa hsb hab
    by_cases hta : R.IsS t a <;> by_cases htb : R.IsS t b
    · apply ih a b ha hb hta htb
      rw [← (R.isS_succ hta).2, ← (R.isS_succ htb).2, hab]
    · obtain ⟨hpb, hls, -⟩ := became b hb htb hsb
      exact absurd (blocks a b ha hb hta htb (by rw [← (R.isS_succ hta).2, hab, hpb])) hls
    · obtain ⟨hpa, hls, -⟩ := became a ha hta hsa
      exact absurd (blocks b a hb ha htb hta (by rw [← (R.isS_succ htb).2, ← hab, hpa])) hls
    · obtain ⟨hpa, -, hma⟩ := became a ha hta hsa
      obtain ⟨hpb, -, hmb⟩ := became b hb htb hsb
      by_contra hne
      have hp : R.pos t a = R.pos t b := by rw [← hpa, ← hpb, hab]
      have parab : (crole (R.lt t b)).par = (crole (R.lt t a)).par := by
        rw [R.par_eq t a (Or.inl ha), R.par_eq t b (Or.inl hb)]
      have h1 := (R.forall_O.1 hma) b (Ne.symm hne) hp.symm parab (by simpa [IsS] using htb)
      have h2 := (R.forall_O.1 hmb) a hne hp parab.symm (by simpa [IsS] using hta)
      rw [R.key_eq, R.key_eq] at h1 h2
      omega

/-! ## The flag and the rotor of a correct settled agent -/

/-- **A correct settled agent with the flag stands on the node of the crashed agent.** -/
theorem flag_inv : ∀ t S, S ∉ R.crashed → R.IsS t S → (crole (R.lt t S)).flag = true →
    R.GhostAt (R.pos t S) := by
  intro t
  induction t with
  | zero =>
    intro S _ hs; exfalso; unfold IsS at hs; rw [R.hinit S] at hs; simp [CRole.isS] at hs
  | succ t ih =>
    intro S hS hs hfl
    by_cases hst : R.IsS t S
    · obtain ⟨g, p, hgp⟩ := R.isS_iff.1 hst
      obtain ⟨hp, hl⟩ := R.settled_step (Or.inl hS) hgp
      rw [hl, crole_mkC] at hfl
      simp only [CRole.flag, Bool.or_eq_true, decide_eq_true_eq] at hfl
      rw [hp]
      rcases hfl with hg | hd
      · exact ih S hS hst (by rw [hgp]; exact hg)
      · exact R.dd_ghostAt hd hS
    · obtain ⟨r, p, hrp⟩ := R.walker_of_not_isS hst
      rcases R.walker_step (Or.inl hS) hrp with ⟨-, hw⟩ | ⟨-, -, -, -, q, -, -, hw⟩ |
        ⟨-, -, -, hp, hl⟩
      · unfold IsS at hs; rw [hw] at hs; simp [CRole.isS] at hs
      · unfold IsS at hs; rw [hw] at hs; simp [CRole.isS] at hs
      · rw [hl, crole_mkC] at hfl
        simp only [CRole.flag, decide_eq_true_eq] at hfl
        rw [hp]; exact R.dd_ghostAt hfl hS

/-- **The rotor of a correct settled agent is a port of its node** (when the node has one). -/
theorem rot_inv : ∀ t S, S ∉ R.crashed → R.IsS t S →
    R.G.degree (R.pos t S) = 0 ∨ crot (R.lt t S) < R.G.degree (R.pos t S) := by
  intro t
  induction t with
  | zero =>
    intro S _ hs; exfalso; unfold IsS at hs; rw [R.hinit S] at hs; simp [CRole.isS] at hs
  | succ t ih =>
    intro S hS hs
    by_cases hst : R.IsS t S
    · obtain ⟨g, p, hgp⟩ := R.isS_iff.1 hst
      obtain ⟨hp, hl⟩ := R.settled_step (Or.inl hS) hgp
      rw [hp, hl]
      rcases Nat.eq_zero_or_pos (R.G.degree (R.pos t S)) with h0 | hpos
      · exact Or.inl h0
      right
      split_ifs
      · rw [crot_mkC_of_lt _ _ (lt_of_lt_of_le (Nat.mod_lt _ hpos) (R.G.degree_le _))]
        exact Nat.mod_lt _ hpos
      · rw [crot_mkC_crot]
        rcases ih S hS hst with h | h
        · omega
        · exact h
    · obtain ⟨r, p, hrp⟩ := R.walker_of_not_isS hst
      rcases R.walker_step (Or.inl hS) hrp with ⟨-, hw⟩ | ⟨-, -, -, -, q, -, -, hw⟩ |
        ⟨-, -, -, hp, hl⟩
      · unfold IsS at hs; rw [hw] at hs; simp [CRole.isS] at hs
      · unfold IsS at hs; rw [hw] at hs; simp [CRole.isS] at hs
      · rw [hp, hl, crot_mkC_zero]; omega

/-! ## Generic facts -/

theorem pigeon {m : ℕ} (f : ℕ → Fin m) : ∃ v, ∀ t, ∃ s, t ≤ s ∧ f s = v :=
  UniformRotor.RotorRun.pigeon f

/-- **A cyclic counter** that advances by one (mod `d`) exactly at the rounds of `A`, and `A`
holds infinitely often: every value below `d` is taken at infinitely many rounds of `A`. -/
theorem counter_cycle (r : ℕ → ℕ) (A : ℕ → Prop) (T1 d : ℕ)
    (hlt : ∀ s, T1 ≤ s → r s < d)
    (hadv : ∀ s, T1 ≤ s → A s → r (s + 1) = (r s + 1) % d)
    (hstay : ∀ s, T1 ≤ s → ¬ A s → r (s + 1) = r s)
    (hio : ∀ t, ∃ s, t ≤ s ∧ A s) :
    ∀ p, p < d → ∀ t, ∃ s, t ≤ s ∧ A s ∧ r s = p := by
  have first : ∀ s, T1 ≤ s → ∃ a, s ≤ a ∧ A a ∧ r a = r s := by
    intro s hs
    have hex : ∃ a, s ≤ a ∧ A a := hio s
    obtain ⟨hsa, hA⟩ := Nat.find_spec hex
    refine ⟨_, hsa, hA, ?_⟩
    have : ∀ j, s + j ≤ Nat.find hex → r (s + j) = r s := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj
        have hna : ¬ A (s + j) := fun h => Nat.find_min hex (show s + j < Nat.find hex by
          omega) ⟨by omega, h⟩
        rw [← Nat.add_assoc, hstay (s + j) (by omega) hna]
        exact ih (by omega)
    have h := this (Nat.find hex - s) (by omega)
    rwa [Nat.add_sub_cancel' hsa] at h
  have reach : ∀ j t, T1 ≤ t → ∃ s, t ≤ s ∧ r s = (r t + j) % d := by
    intro j
    induction j with
    | zero => intro t ht; exact ⟨t, le_rfl, by rw [Nat.add_zero, Nat.mod_eq_of_lt (hlt t ht)]⟩
    | succ j ih =>
      intro t ht
      obtain ⟨s, hts, hs⟩ := ih t ht
      obtain ⟨a, hsa, hA, ha⟩ := first s (by omega)
      refine ⟨a + 1, by omega, ?_⟩
      rw [hadv a (by omega) hA, ha, hs, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        Nat.add_assoc]
  intro p hp t
  set t' := max t T1
  have ht'r := hlt t' (le_max_right _ _)
  obtain ⟨s, hs, hsr⟩ := reach (p + d - r t') t' (le_max_right _ _)
  have : (r t' + (p + d - r t')) % d = p := by
    rw [show r t' + (p + d - r t') = p + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hp]
  rw [this] at hsr
  obtain ⟨a, hsa, hA, ha⟩ := first s (by omega)
  exact ⟨a, by omega, hA, ha.trans hsr⟩

/-! ## Liveness -/

/-- The set of correct settled agents no longer grows after `T0`. -/
def Stable (T0 : ℕ) : Prop :=
  ∀ s, T0 ≤ s → ∀ i, i ∉ R.crashed → R.IsS (s + 1) i → R.IsS s i

theorem stable_back {T0 : ℕ} (hT : R.Stable T0) {t s : ℕ} (h0 : T0 ≤ t) (hts : t ≤ s)
    {i : Fin k} (hi : i ∉ R.crashed) (h : R.IsS s i) : R.IsS t i := by
  induction s, hts using Nat.le_induction with
  | base => exact h
  | succ s hs ih => exact ih (hT s (by omega) i hi h)

/-- A correct walker on a node where the crashed agent does not look live, with no correct
settled agent there, after every crash: the walker of smallest label settles. -/
theorem clear_settles {Tc : ℕ} (hTc : ∀ g ∈ R.crashed, R.tc g < Tc) {t : ℕ} (ht : Tc ≤ t)
    {x : Fin k} (hx : x ∉ R.crashed) (hg : ¬ R.Ghost t (R.pos t x))
    (hno : ∀ S, S ∉ R.crashed → R.IsS t S → R.pos t S ≠ R.pos t x) :
    ∃ y, y ∉ R.crashed ∧ ¬ R.IsS t y ∧ R.IsS (t + 1) y := by
  set v := R.pos t x
  let W : Finset (Fin k) := Finset.univ.filter fun y => y ∉ R.crashed ∧ R.pos t y = v
  have hW : W.Nonempty := ⟨x, by simp [W, hx, v]⟩
  obtain ⟨y, hyW, hymin⟩ := W.exists_min_image R.lab hW
  simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hyW
  obtain ⟨hy, hyv⟩ := hyW
  have hys : ¬ R.IsS t y := fun h => hno y hy h hyv
  refine ⟨y, hy, hys, ?_⟩
  obtain ⟨r, p, hrp⟩ := R.walker_of_not_isS hys
  have hpy : (crole (R.lt t y)).par = Nat.bodd t := R.par_eq t y (Or.inl hy)
  -- the live-looking co-located agents are correct
  have hlive : ∀ a, a ≠ y → R.pos t a = R.pos t y →
      (crole (R.lt t a)).par = (crole (R.lt t y)).par → a ∉ R.crashed := by
    intro a _ hpa hpar
    rw [hpy] at hpar
    exact R.live_correct hTc ht (by rw [hpa, hyv]; exact hg) hpar
  have hnLS : ¬ LS (R.lt t y) (R.O t y) := by
    intro h
    obtain ⟨a, hay, hpa, hpar, hsa⟩ := R.exists_O.1 h
    exact hno a (hlive a hay hpa hpar) hsa (hpa.trans hyv)
  have hnI : ¬ Idle (R.lt t y) (R.O t y) := by
    rintro ⟨hLG | ⟨m, hm, hpar, hs, -⟩, -⟩
    · exact hys hLG.1
    · exact hnLS ⟨m, hm, hpar, hs⟩
  have hMW : MinW (R.lt t y) (R.O t y) := by
    refine R.forall_O.2 fun a hay hpa hpar _ => ?_
    have ha := hlive a hay hpa hpar
    have hle := hymin a (by simp [W, ha, hpa.trans hyv])
    have hne : R.lab y ≠ R.lab a := fun e => hay (R.hlab e).symm
    rw [R.key_eq, R.key_eq]; omega
  rcases R.walker_step (Or.inl hy) hrp with ⟨-, hw⟩ | ⟨-, hI, hL, -⟩ | ⟨-, -, -, -, hl⟩
  · -- the stay outcome is impossible: the rule settles
    exfalso
    obtain ⟨-, hl⟩ := R.hstep t y (Or.inl hy)
    rw [hl, crule_walker_settle hrp hnI hnLS hMW, crole_mkC] at hw
    cases hw
  · exact absurd hL hnLS
  · unfold IsS; rw [hl, crole_mkC]; rfl

/-- **A node visited by a correct walker has a correct settled agent**, once the set of
correct settled agents is stable and every crash has happened. -/
theorem empty_no_walker {Tc : ℕ} (hTc : ∀ g ∈ R.crashed, R.tc g < Tc) {T0 : ℕ}
    (hT : R.Stable T0) {t : ℕ} (ht : max T0 Tc + 1 ≤ t) {x : Fin k} (hx : x ∉ R.crashed)
    (hxs : ¬ R.IsS t x) : ∃ S, S ∉ R.crashed ∧ R.IsS t S ∧ R.pos t S = R.pos t x := by
  by_contra hno
  push Not at hno
  set v := R.pos t x
  have nost : ∀ s, T0 ≤ s → s ≤ t + 1 → ∀ S, S ∉ R.crashed → R.IsS s S → R.pos s S ≠ v := by
    intro s hs hst S hS hss hp
    by_cases hle : s ≤ t
    · obtain ⟨h1, h2⟩ := R.isS_le hle hss
      exact hno S hS h1 (h2.trans hp)
    · have hs' : s = t + 1 := by omega
      subst hs'
      have h0 := hT t (by omega) S hS hss
      exact hno S hS h0 ((R.isS_succ h0).2.symm.trans hp)
  -- a contradiction at a clear round with a correct walker on `v`
  have clear : ∀ s, T0 ≤ s → Tc ≤ s → s ≤ t + 1 → ¬ R.Ghost s v → ∀ y, y ∉ R.crashed →
      ¬ R.IsS s y → R.pos s y = v → False := by
    intro s hs hsc hst hg y hy hys hyv
    obtain ⟨z, hz, hzs, hzs1⟩ := R.clear_settles hTc hsc hy (by rw [hyv]; exact hg)
      (fun S hS hSs => by rw [hyv]; exact nost s hs hst S hS hSs)
    exact hzs (hT s hs z hz hzs1)
  by_cases hg : R.Ghost t v
  · obtain ⟨r, p, hrp⟩ := R.walker_of_not_isS hxs
    cases r with
    | true =>
      -- `x` is ready: it stood on `v` in the previous round, which is clear
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      have hR : (crole (R.lt (t' + 1) x)).isR = true := by rw [hrp]; rfl
      obtain ⟨hp, hns⟩ := R.ready_prev hx hR
      have hg' : ¬ R.Ghost t' v := by
        intro h; exact R.ghost_alt h hg
      exact clear t' (by omega) (by omega) (by omega) hg' x hx hns hp.symm
    | false =>
      -- `x` is not ready: it stays on `v`, and the next round is clear
      rcases R.walker_step (Or.inl hx) hrp with ⟨hp, hw⟩ | ⟨hr, -⟩ | ⟨-, -, -, -, hl⟩
      · refine clear (t + 1) (by omega) (by omega) le_rfl (R.ghost_alt hg) x hx ?_ hp
        unfold IsS; rw [hw]; simp [CRole.isS]
      · cases hr
      · have hs1 : R.IsS (t + 1) x := by unfold IsS; rw [hl, crole_mkC]; rfl
        exact hxs (hT t (by omega) x hx hs1)
  · exact clear t (by omega) (by omega) (by omega) hg x hx hxs rfl

/-! ## A node with a correct settled agent -/

section node

variable {Tc : ℕ} (hTc : ∀ g ∈ R.crashed, R.tc g < Tc)
include hTc

/-- In a round where the crashed agent looks live on the node of a correct settled agent with
the flag, every correct agent of the node is idle. -/
theorem idle_of_ghost {t : ℕ} (ht : Tc ≤ t) {S i : Fin k} (hS : S ∉ R.crashed) (hi : i ∉ R.crashed)
    (hsS : R.IsS t S) (hfl : (crole (R.lt t S)).flag = true) (hp : R.pos t i = R.pos t S)
    (hg : R.Ghost t (R.pos t S)) : Idle (R.lt t i) (R.O t i) := by
  refine ⟨?_, ?_⟩
  · by_cases hiS : i = S
    · subst hiS; exact Or.inl ⟨hsS, hfl⟩
    · right
      refine R.exists_O.2 ⟨S, Ne.symm hiS, hp.symm, ?_, hsS, hfl⟩
      rw [R.par_eq t S (Or.inl hS), R.par_eq t i (Or.inl hi)]
  · rw [R.dd_iff hTc ht hi, hp]
    exact fun h => h.2 hg

/-- In a round where the crashed agent does not look live on a node, no correct agent of the
node is idle. -/
theorem not_idle {t : ℕ} (ht : Tc ≤ t) {i : Fin k} (hi : i ∉ R.crashed)
    (hg : ¬ R.Ghost t (R.pos t i)) : ¬ Idle (R.lt t i) (R.O t i) := by
  rintro ⟨hLG, hnd⟩
  rw [R.dd_iff hTc ht hi] at hnd
  have hnga : ¬ R.GhostAt (R.pos t i) := fun h => hnd ⟨h, hg⟩
  rcases hLG with ⟨hs, hf⟩ | hex
  · exact hnga (R.flag_inv t i hi hs hf)
  · obtain ⟨a, hai, hpa, hpar, hs, hf⟩ := R.exists_O.1 hex
    rw [R.par_eq t i (Or.inl hi)] at hpar
    have ha := R.live_correct hTc ht (by rw [hpa]; exact hg) hpar
    exact hnga (by rw [← hpa]; exact R.flag_inv t a ha hs hf)

/-- An **advance** of the correct settled agent `S`: the crashed agent does not look live on
its node and a correct ready walker is there. -/
def Adv (t : ℕ) (S : Fin k) : Prop :=
  ¬ R.Ghost t (R.pos t S) ∧
    ∃ x, x ∉ R.crashed ∧ R.pos t x = R.pos t S ∧ (crole (R.lt t x)).isR = true

omit hTc in
theorem isR_not_isS {t : ℕ} {x : Fin k} (h : (crole (R.lt t x)).isR = true) : ¬ R.IsS t x := by
  intro hs
  obtain ⟨g, p, hgp⟩ := R.isS_iff.1 hs
  rw [hgp] at h; simp [CRole.isR] at h

/-- **The rotor of `S`** advances by one exactly at its advances (the flag is set when the
crashed agent stands on the node). -/
theorem rot_step {t : ℕ} (ht : Tc ≤ t) {S : Fin k} (hS : S ∉ R.crashed) (hsS : R.IsS t S)
    (hdeg : 0 < R.G.degree (R.pos t S)) (hfl : R.GhostAt (R.pos t S) → (crole (R.lt t S)).flag = true) :
    crot (R.lt (t + 1) S) = if R.Adv t S then
      (crot (R.lt t S) + 1) % R.G.degree (R.pos t S) else crot (R.lt t S) := by
  obtain ⟨g, p, hgp⟩ := R.isS_iff.1 hsS
  obtain ⟨-, hl⟩ := R.settled_step (Or.inl hS) hgp
  rw [hl]
  by_cases hgh : R.Ghost t (R.pos t S)
  · have hI := R.idle_of_ghost hTc ht hS hS hsS (hfl (R.ghostAt_of_ghost hgh)) rfl hgh
    have hnA : ¬ R.Adv t S := fun h => h.1 hgh
    rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => h.1 hI)), ite_eq_right_of_eq_false _ _ (eq_false hnA), crot_mkC_crot]
  · have hnI := R.not_idle hTc ht hS hgh
    have hRW : RW (R.lt t S) (R.O t S) ↔ R.Adv t S := by
      constructor
      · intro h
        obtain ⟨a, haS, hpa, hpar, hr⟩ := R.exists_O.1 h
        rw [R.par_eq t S (Or.inl hS)] at hpar
        exact ⟨hgh, a, R.live_correct hTc ht (by rw [hpa]; exact hgh) hpar, hpa, hr⟩
      · rintro ⟨-, a, ha, hpa, hr⟩
        refine R.exists_O.2 ⟨a, fun e => R.isR_not_isS (e ▸ hr) hsS, hpa, ?_, hr⟩
        rw [R.par_eq t S (Or.inl hS), R.par_eq t a (Or.inl ha)]
    by_cases hA : R.Adv t S
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hnI, hRW.2 hA⟩), ite_eq_left_of_eq_true _ _ (eq_true hA)]
      exact crot_mkC_of_lt _ _ (lt_of_lt_of_le (Nat.mod_lt _ hdeg) (R.G.degree_le _))
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hA (hRW.1 h.2))), ite_eq_right_of_eq_false _ _ (eq_false hA), crot_mkC_crot]

/-- **At an advance, the smallest correct ready walker leaves through the rotor.** -/
theorem adv_dep {t : ℕ} (ht : Tc ≤ t) {S : Fin k} (hS : S ∉ R.crashed) (hsS : R.IsS t S)
    (hdeg : 0 < R.G.degree (R.pos t S)) (hA : R.Adv t S) :
    ∃ x, x ∉ R.crashed ∧ ¬ R.IsS (t + 1) x ∧ ∃ q : Fin D, q.val = crot (R.lt t S) ∧
      R.pos (t + 1) x = R.G.nbr (R.pos t S) q := by
  have hgh := hA.1
  set v := R.pos t S
  let X : Finset (Fin k) := Finset.univ.filter fun y =>
    y ∉ R.crashed ∧ R.pos t y = v ∧ (crole (R.lt t y)).isR = true
  have hX : X.Nonempty := by
    obtain ⟨-, x, hx, hpx, hr⟩ := hA
    exact ⟨x, by simp [X, hx, hpx, hr, v]⟩
  obtain ⟨x, hxX, hxmin⟩ := X.exists_min_image R.lab hX
  simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hxX
  obtain ⟨hx, hxv, hxr⟩ := hxX
  have hxS : x ≠ S := fun e => R.isR_not_isS (e ▸ hxr) hsS
  obtain ⟨r, p, hrp⟩ := R.walker_of_not_isS (R.isR_not_isS hxr)
  have hr : r = true := by rw [hrp] at hxr; exact hxr
  have hpx : (crole (R.lt t x)).par = Nat.bodd t := R.par_eq t x (Or.inl hx)
  have hlive : ∀ a, a ≠ x → R.pos t a = R.pos t x →
      (crole (R.lt t a)).par = (crole (R.lt t x)).par → a ∉ R.crashed := by
    intro a _ hpa hpar
    rw [hpx] at hpar
    exact R.live_correct hTc ht (by rw [hpa, hxv]; exact hgh) hpar
  have hnI : ¬ Idle (R.lt t x) (R.O t x) := R.not_idle hTc ht hx (by rw [hxv]; exact hgh)
  have hLS : LS (R.lt t x) (R.O t x) := by
    refine R.exists_O.2 ⟨S, Ne.symm hxS, hxv.symm, ?_, hsS⟩
    rw [R.par_eq t S (Or.inl hS), hpx]
  have hMR : MinR (R.lt t x) (R.O t x) := by
    refine R.forall_O.2 fun a hax hpa hpar har => ?_
    have ha := hlive a hax hpa hpar
    have hle := hxmin a (by simp [X, ha, hpa.trans hxv, har])
    have hne : R.lab x ≠ R.lab a := fun e => hax (R.hlab e).symm
    rw [R.key_eq, R.key_eq]; omega
  have hsRot : sRot (R.lt t x) (R.O t x) = crot (R.lt t S) := by
    refine sRot_eq hLS (R.forall_O.2 fun a hax hpa hpar hsa => ?_)
    have ha := hlive a hax hpa hpar
    rw [R.uniqS t a S ha hS hsa hsS (hpa.trans hxv)]
  have hrl : crot (R.lt t S) < R.G.degree v :=
    (R.rot_inv t S hS hsS).resolve_left (Nat.pos_iff_ne_zero.1 hdeg)
  have hrD : crot (R.lt t S) < D := lt_of_lt_of_le hrl (R.G.degree_le _)
  have hq : toPort D (sRot (R.lt t x) (R.O t x)) = some ⟨crot (R.lt t S), hrD⟩ := by
    rw [hsRot]; simp [toPort, hrD]
  obtain ⟨hp1, hl1⟩ := R.hstep t x (Or.inl hx)
  rw [crule_walker_leave hrp hnI hLS hr hMR hq] at hp1 hl1
  refine ⟨x, hx, ?_, ⟨crot (R.lt t S), hrD⟩, rfl, ?_⟩
  · unfold IsS; rw [hl1, crole_mkC]; simp [CRole.isS]
  · rw [hp1, ← hxv]; rfl

/-- Without an advance, a correct walker of the node stays there and is ready. -/
theorem stay_ready {t : ℕ} (ht : Tc ≤ t) {S x : Fin k} (hS : S ∉ R.crashed) (hsS : R.IsS t S)
    (hfl : R.GhostAt (R.pos t S) → (crole (R.lt t S)).flag = true) (hx : x ∉ R.crashed)
    (hxs : ¬ R.IsS t x) (hpx : R.pos t x = R.pos t S) (hnA : ¬ R.Adv t S) :
    R.pos (t + 1) x = R.pos t S ∧ (crole (R.lt (t + 1) x)).isR = true := by
  obtain ⟨r, p, hrp⟩ := R.walker_of_not_isS hxs
  by_cases hgh : R.Ghost t (R.pos t S)
  · have hI := R.idle_of_ghost hTc ht hS hx hsS (hfl (R.ghostAt_of_ghost hgh)) hpx hgh
    obtain ⟨hp, hl⟩ := R.hstep t x (Or.inl hx)
    rw [crule_walker_idle hrp hI] at hp hl
    exact ⟨hp.trans hpx, by rw [hl, crole_mkC]; rfl⟩
  · have hr : r = false := by
      cases r
      · rfl
      · exact absurd ⟨hgh, x, hx, hpx, by rw [hrp]; rfl⟩ hnA
    subst hr
    have hLS : LS (R.lt t x) (R.O t x) := by
      refine R.exists_O.2 ⟨S, fun e => hxs (e ▸ hsS), hpx.symm, ?_, hsS⟩
      rw [R.par_eq t S (Or.inl hS), R.par_eq t x (Or.inl hx)]
    rcases R.walker_step (Or.inl hx) hrp with ⟨hp, hw⟩ | ⟨hr, -⟩ | ⟨-, hn, -⟩
    · exact ⟨hp.trans hpx, by rw [hw]; rfl⟩
    · cases hr
    · exact absurd hLS hn

end node

/-- The node `v` is visited by a correct walker infinitely often. -/
def VisIO (v : Fin n) : Prop :=
  ∀ t, ∃ s, t ≤ s ∧ ∃ x, x ∉ R.crashed ∧ ¬ R.IsS s x ∧ R.pos s x = v

/-- **A node visited infinitely often makes its neighbours visited infinitely often.** -/
theorem propagate {Tc : ℕ} (hTc : ∀ g ∈ R.crashed, R.tc g < Tc) {T0 : ℕ} (hT : R.Stable T0)
    {v u : Fin n} (hv : R.VisIO v) (hadj : PAdj R.G v u) : R.VisIO u := by
  obtain ⟨q, hq, hnbr⟩ := hadj
  set Tb := max T0 Tc + 1 with hTb
  obtain ⟨s, hs, x, hx, hxs, hpx⟩ := hv Tb
  obtain ⟨S, hS, hSs, hpS⟩ := R.empty_no_walker hTc hT hs hx hxs
  have hS0 : R.IsS Tb S := R.stable_back hT (by omega) hs hS hSs
  have hpos : ∀ t, Tb ≤ t → R.IsS t S ∧ R.pos t S = v := by
    intro t ht
    obtain ⟨h1, h2⟩ := R.isS_le ht hS0
    refine ⟨h1, h2.trans ?_⟩
    rw [← (R.isS_le hs hS0).2, hpS, hpx]
  -- the flag is set two rounds after `Tb` when the crashed agent stands on `v`
  have hflag : ∀ t, Tb + 2 ≤ t → R.GhostAt (R.pos t S) → (crole (R.lt t S)).flag = true := by
    intro t ht hga
    have hga' : R.GhostAt v := by rwa [(hpos t (by omega)).2] at hga
    obtain ⟨g, hg, hgv⟩ := hga'
    -- the flag persists
    have persist : ∀ s, Tb ≤ s → (crole (R.lt s S)).flag = true →
        (crole (R.lt (s + 1) S)).flag = true := by
      intro s hs hf
      obtain ⟨g', p', hgp⟩ := R.isS_iff.1 (hpos s hs).1
      obtain ⟨-, hl⟩ := R.settled_step (Or.inl hS) hgp
      rw [hgp] at hf
      rw [hl, crole_mkC]; simp [CRole.flag] at hf ⊢; simp [hf]
    -- it is set at a round where the crashed agent looks dead
    have set_at : ∀ s, Tb ≤ s → Nat.bodd s ≠ Nat.bodd (R.tc g) →
        (crole (R.lt (s + 1) S)).flag = true := by
      intro s hs hne
      obtain ⟨g', p', hgp⟩ := R.isS_iff.1 (hpos s hs).1
      obtain ⟨-, hl⟩ := R.settled_step (Or.inl hS) hgp
      have hd : Dd (R.lt s S) (R.O s S) := by
        rw [R.dd_iff hTc (by omega) hS, (hpos s hs).2]
        refine ⟨⟨g, hg, hgv⟩, ?_⟩
        rintro ⟨g2, hg2, -, hb⟩
        rw [R.hsub hg2 hg] at hb; exact hne hb.symm
      rw [hl, crole_mkC]; simp [CRole.flag, hd]
    have hset : ∃ s, Tb ≤ s ∧ s + 1 ≤ Tb + 2 ∧ (crole (R.lt (s + 1) S)).flag = true := by
      by_cases hb : Nat.bodd Tb = Nat.bodd (R.tc g)
      · refine ⟨Tb + 1, by omega, le_rfl, set_at _ (by omega) ?_⟩
        rw [Nat.bodd_succ, hb]; cases Nat.bodd (R.tc g) <;> simp
      · exact ⟨Tb, le_rfl, by omega, set_at _ le_rfl hb⟩
    obtain ⟨s0, hs0, hs0', hf0⟩ := hset
    have hall : ∀ t', s0 + 1 ≤ t' → (crole (R.lt t' S)).flag = true := by
      intro t' ht'
      induction t', ht' using Nat.le_induction with
      | base => exact hf0
      | succ t' ht'' ih => exact persist t' (by omega) ih
    exact hall t (by omega)
  set T1 := Tb + 2
  have hdeg : 0 < R.G.degree v := lt_of_le_of_lt (Nat.zero_le _) hq
  have hD : 0 < D := Fin.pos q
  -- infinitely many advances
  have hio : ∀ t, ∃ s, t ≤ s ∧ R.Adv s S := by
    intro t
    obtain ⟨s, hs, y, hy, hys, hpy⟩ := hv (max t T1)
    have hs1 : T1 ≤ s := le_trans (le_max_right _ _) hs
    have hst : t ≤ s := le_trans (le_max_left _ _) hs
    have hS' := hpos s (by omega)
    by_cases hA0 : R.Adv s S
    · exact ⟨s, hst, hA0⟩
    obtain ⟨hp1, hr1⟩ := R.stay_ready hTc (by omega) hS hS'.1 (hflag s hs1) hy hys
      (hpy.trans hS'.2.symm) hA0
    have hS1 := hpos (s + 1) (by omega)
    by_cases hA1 : R.Adv (s + 1) S
    · exact ⟨s + 1, by omega, hA1⟩
    -- the round `s + 1` is idle, so the round `s + 2` is not
    have hgh1 : R.Ghost (s + 1) (R.pos (s + 1) S) := by
      by_contra hng
      exact hA1 ⟨hng, y, hy, hp1.trans (hS'.2.trans hS1.2.symm), hr1⟩
    obtain ⟨hp2, hr2⟩ := R.stay_ready hTc (by omega) hS hS1.1 (hflag (s + 1) (by omega)) hy
      (R.isR_not_isS hr1) (hp1.trans (hS'.2.trans hS1.2.symm)) hA1
    have hS2 := hpos (s + 2) (by omega)
    refine ⟨s + 2, by omega, ?_, y, hy, hp2.trans (hS1.2.trans hS2.2.symm), hr2⟩
    rw [hS2.2]; rw [hS1.2] at hgh1
    exact R.ghost_alt hgh1
  -- the rotor takes every port at infinitely many advances
  have hcyc := counter_cycle (fun s => crot (R.lt s S)) (fun s => R.Adv s S) T1
    (R.G.degree v)
    (fun s hs => by
      have := hpos s (by omega)
      rcases R.rot_inv s S hS this.1 with h | h
      · rw [this.2] at h; omega
      · rwa [this.2] at h)
    (fun s hs hA => by
      have := hpos s (by omega)
      rw [R.rot_step hTc (by omega) hS this.1 (by rw [this.2]; exact hdeg) (hflag s hs),
        ite_eq_left_of_eq_true _ _ (eq_true hA), this.2])
    (fun s hs hA => by
      have := hpos s (by omega)
      rw [R.rot_step hTc (by omega) hS this.1 (by rw [this.2]; exact hdeg) (hflag s hs),
        ite_eq_right_of_eq_false _ _ (eq_false hA)])
    hio q.val hq
  intro t
  obtain ⟨s1, hs1, hA, hrot⟩ := hcyc (max t T1)
  have hS1 := hpos s1 (by omega)
  obtain ⟨y, hy, hys, q', hq', hpy⟩ := R.adv_dep hTc (by omega) hS hS1.1
    (by rw [hS1.2]; exact hdeg) hA
  have : q' = q := Fin.ext (hq'.trans hrot)
  subst this
  exact ⟨s1 + 1, by omega, y, hy, hys, by rw [hpy, hS1.2, hnbr]⟩

/-! ## Dispersion -/

/-- **The parity rotor-router disperses despite one crash**: from some round on, the correct
agents occupy pairwise distinct nodes and never move again. -/
theorem disperses : ∃ T, (∀ a b, a ∉ R.crashed → b ∉ R.crashed → a ≠ b → R.pos T a ≠ R.pos T b) ∧
    ∀ t, T ≤ t → ∀ a, a ∉ R.crashed → R.pos t a = R.pos T a := by
  obtain ⟨Tc, hTc⟩ := R.exists_Tc
  let SS : ℕ → Finset (Fin k) := fun t => Finset.univ.filter fun i => i ∉ R.crashed ∧ R.IsS t i
  have hmono : ∀ s, 0 ≤ s → SS s ⊆ SS (s + 1) := by
    intro s _ i hi
    simp only [SS, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨hi.1, (R.isS_succ hi.2).1⟩
  obtain ⟨T0, -, hst⟩ := UniformRotor.RotorRun.finset_stab SS 0 hmono
  have hT : R.Stable T0 := by
    intro s hs i hi h
    have h1 : i ∈ SS (s + 1) := by simp [SS, hi, h]
    rw [hst (s + 1) (by omega), ← hst s hs] at h1
    simp only [SS, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    exact h1.2
  set Tb := max T0 Tc + 1
  by_cases hall : ∀ i, i ∉ R.crashed → R.IsS Tb i
  · refine ⟨Tb, ?_, fun t ht a ha => (R.isS_le ht (hall a ha)).2⟩
    intro a b ha hb hab hp
    exact hab (R.uniqS Tb a b ha hb (hall a ha) (hall b hb) hp)
  · exfalso
    push Not at hall
    obtain ⟨x, hx, hxT⟩ := hall
    have hxs : ∀ s, Tb ≤ s → ¬ R.IsS s x := fun s hs h =>
      hxT (R.stable_back hT (by omega) hs hx h)
    obtain ⟨v0, hv0⟩ := pigeon (fun s => R.pos (s + Tb) x)
    have hvis0 : R.VisIO v0 := by
      intro t
      obtain ⟨s, hs, hps⟩ := hv0 t
      exact ⟨s + Tb, by omega, x, hx, hxs (s + Tb) (by omega), hps⟩
    have hallv : ∀ u, R.VisIO u := by
      intro u
      induction R.hconn v0 u with
      | refl => exact hvis0
      | tail _ hab ih => exact R.propagate hTc hT ih hab
    -- a node without a correct settled agent
    let img := (SS Tb).image (R.pos Tb)
    have hcard : img.card < n := by
      have h1 : img.card = (SS Tb).card := by
        apply Finset.card_image_of_injOn
        intro a ha b hb hab
        simp only [SS, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
        exact R.uniqS Tb a b ha.1 hb.1 ha.2 hb.2 hab
      have h2 : (SS Tb).card < k := by
        have : SS Tb ⊂ Finset.univ := by
          refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, ?_⟩
          intro e
          have : x ∈ SS Tb := e ▸ Finset.mem_univ x
          simp only [SS, Finset.mem_filter, Finset.mem_univ, true_and] at this
          exact hxT this.2
        simpa using Finset.card_lt_card this
      have := R.hkn
      omega
    obtain ⟨u, hu⟩ : ∃ u, u ∉ img := by
      by_contra h
      push Not at h
      have : img = Finset.univ := Finset.eq_univ_iff_forall.2 h
      rw [this, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    obtain ⟨s, hs, y, hy, hys, hpy⟩ := hallv u Tb
    obtain ⟨S, hS, hSs, hpS⟩ := R.empty_no_walker hTc hT hs hy hys
    have hS0 : R.IsS Tb S := R.stable_back hT (by omega) hs hS hSs
    apply hu
    refine Finset.mem_image.2 ⟨S, by simp [SS, hS, hS0], ?_⟩
    rw [← (R.isS_le hs hS0).2, hpS, hpy]

end CrashRun

end MobilityMatters.Survey.Dispersion.CrashRotor
#print axioms MobilityMatters.Survey.Dispersion.CrashRotor.CrashRun.disperses
