module

public import MobilityMatters.Assemble.Matter.PersistentOrientation
public import MobilityMatters.Assemble.Matter.ObjectView
public import MobilityMatters.Survey.LeaderElectionAmoebots.VariantGoals
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# Self-stabilising leader election among amoebots: the source runtime (task #2984)

Opt-in source runtime adapter for `leader-election-amoebots / self-stabilising`
([Chalopin2025SelfStab]), over the accepted goal layer `VariantGoals.SelfStab` (#1376),
the object-aware view `Assemble/Matter/ObjectView.lean` (#144) and the persistent frames of
`Assemble/Matter/PersistentOrientation.lean` (#788). Step-1 contract approved by the
coordinator on 8 Dec 2026. No survey credit is claimed for Theorem 2.

## Model (Chalopin2025SelfStab §2 pp. 6–7, §3 pp. 10–11, Algorithm 1 p. 12, Thm. 2 p. 13)

* **World** (`World`): a nonempty finite support `S` of nodes of the triangular lattice whose
  occupied subgraph and whose lattice complement are both connected (§2: connected, no hole),
  one contracted stationary particle per node (indexed by `↥S`), and one private
  rotation/reflection `frame : ↥S → LocalOrientation` per particle, fixed for the whole run.
  Every frame tuple is admitted; `frameAllowed_none` checks it against the `#788` predicate
  `FrameAllowed` at orientation `none`.
* **Registers** (`Conf`): a finite register type `R`, chosen by the protocol and independent of
  `S`; a configuration is any function `↥S → R`. Starts are arbitrary: runs are quantified from
  every configuration (`admitted_conc`, `admitted_seq`), with no uniform initial state and no
  agreement imposed on the two bits of an occupied edge.
* **Observation** (`obs`): at its private port `d` a particle reads nothing if the neighbouring
  node is empty, and otherwise the reverse port number (the neighbour's private label of the
  opposite direction, `revPort`) together with the neighbour's register.
  `obs_snd_eq_objectView` shows the register entries are exactly the `#144` contracted
  head-slot memory read (`ObjectView.view` with no object). Coordinates, frames and particle
  indices stay internal: the rule is one uniform function `Rule R`.
* **Successors**: a particle is enabled iff its rule changes its own register (`Enabled`).
  `concStep` executes a nonempty set of enabled particles reading one pre-state snapshot and
  writing only their own registers (`concStep_local`); `seqStep` executes one enabled particle.
  A run (`IsRun`) takes a successor at every nonfinal configuration and pads by identity only
  at a final one.
* **Gouda fairness** (`GoudaFair`): every successor of a configuration that recurs infinitely
  often recurs infinitely often (full configurations, Remark 1 p. 7).
* **Goal** (`SolvesConc`, `SolvesSeq`): the run satisfies `VariantGoals.SelfStab.Goal` with the
  actual enabled predicate (`enabledAt`) and the link bits `mark`, read at each particle's
  private port and set to `false` at empty ports and off the support.

## Status table

| Source | Lean name | Status |
| --- | --- | --- |
| §2 pp. 6–7: support, one particle per node, private ports | `World`, `obs`, `revPort`, `revPort_back` | DEFINED |
| §2 p. 7: neighbour reads through the #144 view | `obs_snd_eq_objectView` | PROVED |
| §2 p. 7: #788 frames at orientation none | `frameAllowed_none` | PROVED |
| §2 p. 7: concurrent and sequential successors | `concStep`, `seqStep`, `concStep_local`, `seqStep_conc`, `final_conc_iff`, `final_seq_iff` | PROVED |
| Remark 1 p. 7: Gouda fairness | `GoudaFair`, `IsRun`, `Recurrent` | DEFINED |
| Remark 1 p. 7: finite-state transfer, sequential to concurrent | `transfer`, `reach_of_correct`, `solvesConc_of_solvesSeq` | PROVED |
| S1: Gouda-fair runs from every start (bottom component walk) | `exists_fair_run`, `admitted_conc`, `admitted_seq` | PROVED |
| S1: two-particle both-out start | `pair_bothOut_admitted`, `pair_bothOut_not_R1` | PROVED |
| S2: final padding, closure | `IsRun.const_of_final`, `IsRun.reach`, `concStep_local` | PROVED |
| S2: period 00,10,00,01 activates both, is not Gouda fair | `period_isRun_seq`, `period_isRun_conc`, `period_activates`, `period_not_goudaFair_seq`, `period_not_goudaFair_conc` | PROVED |
| S2: concurrent write 00 → 11 | `conc_00_11`, `not_seq_00_11` | PROVED |
| §3 p. 11 goal binding | `goalAt_iff`, `Valid` | PROVED |
| Thm. 2 p. 13 (concurrent Gouda reading) | `Thm2Reading` | STATED ONLY (no credit) |

**Not formalised.** Algorithm 1 itself and its triangle view (`view3`, §2 pp. 9–10, Lemma 2):
the runtime supplies the one-hop inputs; a binding of Algorithm 1 must realise the triangle
view through its own finite registers, from arbitrary auxiliary state, before Theorem 2 can be
read on it. Empty-port bits are ignored by `mark` (semantically incoming, p. 13).
-/

namespace MobilityMatters.Assemble.Matter.SelfStabRuntime

open MobilityMatters.Matter
open MobilityMatters.Matter.Ports
open MobilityMatters.Survey.LeaderElectionAmoebots.VariantGoals
open Relation

/-! ## Generic finite transition systems -/

section Generic

variable {α : Type*}

/-- A configuration is **final** for a successor relation when it has no successor. -/
def Final (r : α → α → Prop) (a : α) : Prop := ∀ b, ¬ r a b

/-- A **run**: a successor at every step, identity padding only at a final configuration. -/
def IsRun (r : α → α → Prop) (conf : ℕ → α) : Prop :=
  ∀ t, r (conf t) (conf (t + 1)) ∨ (Final r (conf t) ∧ conf (t + 1) = conf t)

/-- A configuration **recurs** in a run when it occurs at arbitrarily late times. -/
def Recurrent (conf : ℕ → α) (a : α) : Prop := ∀ T, ∃ t ≥ T, conf t = a

/-- **Gouda fairness** (Remark 1 p. 7): every successor of a recurrent configuration recurs. -/
def GoudaFair (r : α → α → Prop) (conf : ℕ → α) : Prop :=
  ∀ a b, Recurrent conf a → r a b → Recurrent conf b

/-- Final padding: once a run is at a final configuration it stays there. -/
theorem IsRun.const_of_final {r : α → α → Prop} {conf : ℕ → α} (h : IsRun r conf) {T : ℕ}
    (hT : Final r (conf T)) : ∀ t ≥ T, conf t = conf T := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ n _ ih =>
    rcases h n with h1 | ⟨_, h2⟩
    · rw [ih] at h1
      exact (hT _ h1).elim
    · rw [h2, ih]

/-- Every configuration of a run is reachable from its start. -/
theorem IsRun.reach {r : α → α → Prop} {conf : ℕ → α} (h : IsRun r conf) (t : ℕ) :
    ReflTransGen r (conf 0) (conf t) := by
  induction t with
  | zero => exact .refl
  | succ t ih =>
    rcases h t with h1 | ⟨_, h2⟩
    · exact ih.tail h1
    · rw [h2]; exact ih

/-- In a finite state space some configuration recurs. -/
theorem exists_recurrent [Finite α] (conf : ℕ → α) : ∃ a, Recurrent conf a := by
  obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber conf
  refine ⟨a, fun T => ?_⟩
  obtain ⟨t, ht, hlt⟩ := (Set.infinite_coe_iff.mp ha).exists_gt T
  exact ⟨t, hlt.le, ht⟩

/-- **Remark 1 transfer.** Assume every sequential step is a concurrent step, sequential
finality implies concurrent finality, and every configuration reaches a final configuration
with property `P` by sequential steps. Then every concurrent Gouda-fair run becomes constant at
a final configuration with property `P`. -/
theorem transfer [Finite α] {sq cc : α → α → Prop} {P : α → Prop}
    (hsub : ∀ a b, sq a b → cc a b) (hfin : ∀ a, Final sq a → Final cc a)
    (hreach : ∀ a, ∃ d, ReflTransGen sq a d ∧ Final sq d ∧ P d)
    {conf : ℕ → α} (hrun : IsRun cc conf) (hfair : GoudaFair cc conf) :
    ∃ T, (∀ t ≥ T, conf t = conf T) ∧ Final cc (conf T) ∧ P (conf T) := by
  obtain ⟨a, ha⟩ := exists_recurrent conf
  obtain ⟨d, had, hdf, hdP⟩ := hreach a
  have hd : Recurrent conf d := by
    clear hdf hdP
    induction had with
    | refl => exact ha
    | tail _ hbc ih => exact hfair _ _ ih (hsub _ _ hbc)
  obtain ⟨T, -, hT⟩ := hd 0
  have hcf : Final cc (conf T) := by rw [hT]; exact hfin d hdf
  exact ⟨T, hrun.const_of_final hcf, hcf, by rw [hT]; exact hdP⟩

/-- Correctness under a reading together with fair-run existence from every start gives the
reachability premise of `transfer`. -/
theorem reach_of_correct {r : α → α → Prop} {P : α → Prop}
    (hex : ∀ a, ∃ conf : ℕ → α, conf 0 = a ∧ IsRun r conf ∧ GoudaFair r conf)
    (hcor : ∀ conf : ℕ → α, IsRun r conf → GoudaFair r conf → ∃ T, Final r (conf T) ∧ P (conf T)) :
    ∀ a, ∃ d, ReflTransGen r a d ∧ Final r d ∧ P d := by
  intro a
  obtain ⟨conf, h0, hrun, hfair⟩ := hex a
  obtain ⟨T, hT, hP⟩ := hcor conf hrun hfair
  exact ⟨conf T, by rw [← h0]; exact hrun.reach T, hT, hP⟩

/-! ### Fair-run existence (S1): walks, distance, bottom component, pursuit -/

/-- Walks of a given length. -/
inductive WalkN (r : α → α → Prop) : ℕ → α → α → Prop
  | refl (a : α) : WalkN r 0 a a
  | cons {a b c : α} {n : ℕ} : r a b → WalkN r n b c → WalkN r (n + 1) a c

theorem WalkN.of_reach {r : α → α → Prop} {a c : α} (h : ReflTransGen r a c) :
    ∃ n, WalkN r n a c := by
  refine Relation.ReflTransGen.head_induction_on h ⟨0, .refl _⟩ ?_
  intro x y hxy _ ih
  obtain ⟨n, hn⟩ := ih
  exact ⟨n + 1, .cons hxy hn⟩

theorem WalkN.reach {r : α → α → Prop} {n : ℕ} {a c : α} (h : WalkN r n a c) :
    ReflTransGen r a c := by
  induction h with
  | refl => exact .refl
  | cons hab _ ih => exact .head hab ih

open Classical in
/-- Length of a shortest walk (`0` if there is none). -/
noncomputable def walkDist (r : α → α → Prop) (a c : α) : ℕ :=
  if h : ∃ n, WalkN r n a c then Nat.find h else 0

theorem walkDist_spec {r : α → α → Prop} {a c : α} (h : ∃ n, WalkN r n a c) :
    WalkN r (walkDist r a c) a c := by
  classical
  unfold walkDist
  rw [dite_eq_left h]
  exact Nat.find_spec h

theorem walkDist_le {r : α → α → Prop} {n : ℕ} {a c : α} (h : WalkN r n a c) :
    walkDist r a c ≤ n := by
  classical
  unfold walkDist
  rw [dite_eq_left ⟨n, h⟩]
  exact Nat.find_min' _ h

theorem exists_closer {r : α → α → Prop} {a c : α} (h : ReflTransGen r a c) (hne : a ≠ c) :
    ∃ b, r a b ∧ ReflTransGen r b c ∧ walkDist r b c < walkDist r a c := by
  obtain ⟨k, hk, hw⟩ : ∃ k, walkDist r a c = k ∧ WalkN r k a c :=
    ⟨_, rfl, walkDist_spec (WalkN.of_reach h)⟩
  cases hw with
  | refl => exact absurd rfl hne
  | cons hab hbc =>
    have := walkDist_le hbc
    exact ⟨_, hab, hbc.reach, by omega⟩

/-- A reachable **bottom** configuration: everything it reaches reaches it back. -/
theorem exists_bottom [Finite α] (r : α → α → Prop) (a0 : α) :
    ∃ b, ReflTransGen r a0 b ∧ ∀ c, ReflTransGen r b c → ReflTransGen r c b := by
  classical
  have := Fintype.ofFinite α
  let rs : α → Finset α := fun x => Finset.univ.filter (fun y => ReflTransGen r x y)
  have hex : ∃ n, ∃ b, ReflTransGen r a0 b ∧ (rs b).card = n := ⟨_, a0, .refl, rfl⟩
  obtain ⟨b, hb, hcard⟩ := Nat.find_spec hex
  refine ⟨b, hb, fun c hbc => ?_⟩
  have hsub : rs c ⊆ rs b := by
    intro y hy
    simp only [rs, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hbc.trans hy
  have hle : (rs b).card ≤ (rs c).card := by
    rw [hcard]
    exact Nat.find_min' hex ⟨c, hb.trans hbc, rfl⟩
  have heq := Finset.eq_of_subset_of_card_le hsub hle
  have hmem : b ∈ rs c := by
    rw [heq]
    simp only [rs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact .refl
  simpa [rs] using hmem

open Classical in
/-- One step of the pursuit: at the current target, take any step and move to the next
target; otherwise take a step that shortens the distance to the target; stay only when
final. -/
noncomputable def pursue (r : α → α → Prop) (tgt : ℕ → α) (p : α × ℕ) : α × ℕ :=
  if hf : ∃ c, r p.1 c then
    if p.1 = tgt p.2 then (Classical.choose hf, p.2 + 1)
    else if h : ∃ c, r p.1 c ∧ ReflTransGen r c (tgt p.2) ∧
        walkDist r c (tgt p.2) < walkDist r p.1 (tgt p.2) then
      (Classical.choose h, p.2)
    else (Classical.choose hf, p.2)
  else p

/-- The pursuit sequence from `a0`, starting at target index `0`. -/
noncomputable def pursuit (r : α → α → Prop) (tgt : ℕ → α) (a0 : α) : ℕ → α × ℕ
  | 0 => (a0, 0)
  | t + 1 => pursue r tgt (pursuit r tgt a0 t)

section Pursuit

variable {r : α → α → Prop} {tgt : ℕ → α} {b a0 : α}

theorem pursue_final {p : α × ℕ} (h : Final r p.1) : pursue r tgt p = p := by
  have hf : ¬ ∃ c, r p.1 c := fun ⟨c, hc⟩ => h c hc
  unfold pursue
  rw [dite_eq_right hf]

theorem pursue_step (p : α × ℕ) :
    r p.1 (pursue r tgt p).1 ∨ (Final r p.1 ∧ pursue r tgt p = p) := by
  by_cases hf : ∃ c, r p.1 c
  · left
    unfold pursue
    rw [dite_eq_left hf]
    split_ifs with h1 h2
    · exact Classical.choose_spec hf
    · exact (Classical.choose_spec h2).1
    · exact Classical.choose_spec hf
  · right
    have hF : Final r p.1 := fun c hc => hf ⟨c, hc⟩
    exact ⟨hF, pursue_final hF⟩

theorem pursue_at {p : α × ℕ} (heq : p.1 = tgt p.2) (hf : ∃ c, r p.1 c) :
    (pursue r tgt p).2 = p.2 + 1 ∧ r p.1 (pursue r tgt p).1 := by
  unfold pursue
  rw [dite_eq_left hf, ite_eq_left heq]
  exact ⟨rfl, Classical.choose_spec hf⟩

theorem pursue_toward {p : α × ℕ} (hreach : ReflTransGen r p.1 (tgt p.2))
    (hne : p.1 ≠ tgt p.2) :
    (pursue r tgt p).2 = p.2 ∧ ReflTransGen r (pursue r tgt p).1 (tgt p.2) ∧
      walkDist r (pursue r tgt p).1 (tgt p.2) < walkDist r p.1 (tgt p.2) ∧
      r p.1 (pursue r tgt p).1 := by
  obtain ⟨c, hc, hcr, hlt⟩ := exists_closer hreach hne
  have h : ∃ c, r p.1 c ∧ ReflTransGen r c (tgt p.2) ∧
      walkDist r c (tgt p.2) < walkDist r p.1 (tgt p.2) := ⟨c, hc, hcr, hlt⟩
  unfold pursue
  rw [dite_eq_left ⟨c, hc⟩, ite_eq_right hne, dite_eq_left h]
  obtain ⟨h1, h2, h3⟩ := Classical.choose_spec h
  exact ⟨rfl, h2, h3, h1⟩

theorem pursue_idx (p : α × ℕ) :
    (pursue r tgt p).2 = p.2 ∨ (pursue r tgt p).2 = p.2 + 1 := by
  unfold pursue
  split_ifs <;> simp

theorem pursuit_idx_le (t : ℕ) : (pursuit r tgt a0 t).2 ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    show (pursue r tgt (pursuit r tgt a0 t)).2 ≤ t + 1
    rcases pursue_idx (r := r) (tgt := tgt) (pursuit r tgt a0 t) with h | h <;> omega

theorem pursuit_idx_mono {t t' : ℕ} (h : t ≤ t') :
    (pursuit r tgt a0 t).2 ≤ (pursuit r tgt a0 t').2 := by
  induction t', h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    show (pursuit r tgt a0 t).2 ≤ (pursue r tgt (pursuit r tgt a0 n)).2
    rcases pursue_idx (r := r) (tgt := tgt) (pursuit r tgt a0 n) with h | h <;> omega

theorem pursuit_isRun : IsRun r (fun t => (pursuit r tgt a0 t).1) := by
  intro t
  rcases pursue_step (r := r) (tgt := tgt) (pursuit r tgt a0 t) with h | ⟨hF, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨hF, congrArg Prod.fst h⟩

/-- The pursuit invariant: the target is reachable, and after the first target the walk is
inside the bottom component of `b`. -/
def PInv (r : α → α → Prop) (tgt : ℕ → α) (b : α) (p : α × ℕ) : Prop :=
  ReflTransGen r p.1 (tgt p.2) ∧ (0 < p.2 → ReflTransGen r b p.1)

theorem pursue_inv (hbot : ∀ c, ReflTransGen r b c → ReflTransGen r c b)
    (htB : ∀ k, ReflTransGen r b (tgt k)) {p : α × ℕ} (hp : PInv r tgt b p) :
    PInv r tgt b (pursue r tgt p) := by
  by_cases hf : ∃ c, r p.1 c
  · by_cases heq : p.1 = tgt p.2
    · obtain ⟨hidx, hst⟩ := pursue_at heq hf
      have hc : ReflTransGen r b p.1 := by rw [heq]; exact htB p.2
      have hc' : ReflTransGen r b (pursue r tgt p).1 := hc.tail hst
      refine ⟨?_, fun _ => hc'⟩
      rw [hidx]
      exact (hbot _ hc').trans (htB _)
    · obtain ⟨hidx, hreach, -, hst⟩ := pursue_toward hp.1 heq
      refine ⟨by rw [hidx]; exact hreach, fun hk => ?_⟩
      rw [hidx] at hk
      exact (hp.2 hk).tail hst
  · rw [pursue_final (fun c hc => hf ⟨c, hc⟩)]
    exact hp

theorem pursuit_inv (hbot : ∀ c, ReflTransGen r b c → ReflTransGen r c b)
    (htB : ∀ k, ReflTransGen r b (tgt k)) (ht0 : tgt 0 = b) (hab : ReflTransGen r a0 b) :
    ∀ t, PInv r tgt b (pursuit r tgt a0 t) := by
  intro t
  induction t with
  | zero =>
    refine ⟨?_, fun h => absurd h (lt_irrefl 0)⟩
    show ReflTransGen r a0 (tgt 0)
    rw [ht0]
    exact hab
  | succ t ih => exact pursue_inv hbot htB ih

theorem pursuit_live (hinv : ∀ t, PInv r tgt b (pursuit r tgt a0 t)) (t : ℕ) :
    ∃ t' ≥ t, (pursuit r tgt a0 t').2 = (pursuit r tgt a0 t).2 ∧
      (pursuit r tgt a0 t').1 = tgt (pursuit r tgt a0 t).2 := by
  suffices h : ∀ m t, walkDist r (pursuit r tgt a0 t).1 (tgt (pursuit r tgt a0 t).2) = m →
      ∃ t' ≥ t, (pursuit r tgt a0 t').2 = (pursuit r tgt a0 t).2 ∧
        (pursuit r tgt a0 t').1 = tgt (pursuit r tgt a0 t).2 from h _ t rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t hm
    by_cases heq : (pursuit r tgt a0 t).1 = tgt (pursuit r tgt a0 t).2
    · exact ⟨t, le_rfl, rfl, heq⟩
    · obtain ⟨hidx, -, hlt, -⟩ := pursue_toward (hinv t).1 heq
      have hidx' : (pursuit r tgt a0 (t + 1)).2 = (pursuit r tgt a0 t).2 := hidx
      have hlt' : walkDist r (pursuit r tgt a0 (t + 1)).1 (tgt (pursuit r tgt a0 (t + 1)).2) < m := by
        rw [hidx', ← hm]
        exact hlt
      obtain ⟨t', ht', h1, h2⟩ := ih _ hlt' (t + 1) rfl
      exact ⟨t', by omega, h1.trans hidx', by rw [h2, hidx']⟩

theorem pursuit_hit (hinv : ∀ t, PInv r tgt b (pursuit r tgt a0 t))
    (hnf : ∀ k, ∃ c, r (tgt k) c) (k : ℕ) :
    ∃ t, (pursuit r tgt a0 t).2 = k ∧ (pursuit r tgt a0 t).1 = tgt k := by
  induction k with
  | zero =>
    obtain ⟨t', -, h1, h2⟩ := pursuit_live hinv 0
    exact ⟨t', h1, h2⟩
  | succ k ih =>
    obtain ⟨t, h1, h2⟩ := ih
    have hf : ∃ c, r (pursuit r tgt a0 t).1 c := by rw [h2]; exact hnf k
    have heq : (pursuit r tgt a0 t).1 = tgt (pursuit r tgt a0 t).2 := by rw [h1, h2]
    obtain ⟨hidx, -⟩ := pursue_at heq hf
    have hk : (pursuit r tgt a0 (t + 1)).2 = k + 1 := by
      show (pursue r tgt (pursuit r tgt a0 t)).2 = k + 1
      rw [hidx, h1]
    obtain ⟨t', -, h1', h2'⟩ := pursuit_live hinv (t + 1)
    exact ⟨t', h1'.trans hk, by rw [h2', hk]⟩

end Pursuit

/-- **S1, fair-run existence.** In a finite state space every configuration starts a run that
is Gouda fair: pursue a reachable bottom configuration, then visit every configuration of its
(closed, strongly connected) component infinitely often; pad only at a final singleton. -/
theorem exists_fair_run [Finite α] (r : α → α → Prop) (a0 : α) :
    ∃ conf : ℕ → α, conf 0 = a0 ∧ IsRun r conf ∧ GoudaFair r conf := by
  classical
  obtain ⟨b, hab, hbot⟩ := exists_bottom r a0
  have : Nonempty {x // ReflTransGen r b x} := ⟨⟨b, .refl⟩⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat {x // ReflTransGen r b x}
  obtain ⟨tgt, ht0, hts⟩ : ∃ tgt : ℕ → α, tgt 0 = b ∧ ∀ k, tgt (k + 1) = (f k.unpair.1).1 :=
    ⟨fun k => Nat.rec b (fun k _ => (f k.unpair.1).1) k, rfl, fun _ => rfl⟩
  have htB : ∀ k, ReflTransGen r b (tgt k) := by
    intro k
    cases k with
    | zero => rw [ht0]
    | succ k => rw [hts]; exact (f _).2
  have hinv := pursuit_inv (a0 := a0) hbot htB ht0 hab
  have hrun : IsRun r (fun t => (pursuit r tgt a0 t).1) := pursuit_isRun
  refine ⟨fun t => (pursuit r tgt a0 t).1, rfl, hrun, ?_⟩
  by_cases hbf : ∃ c, r b c
  · have hnf : ∀ k, ∃ c, r (tgt k) c := by
      intro k
      rcases (hbot _ (htB k)).cases_head with h | ⟨c, hc, -⟩
      · rw [h]; exact hbf
      · exact ⟨c, hc⟩
    have hhit := pursuit_hit hinv hnf
    intro a a' ha haa'
    obtain ⟨t1, ht1, -⟩ := hhit 1
    obtain ⟨t, htge, hta⟩ := ha t1
    have hta' : (pursuit r tgt a0 t).1 = a := hta
    have haB : ReflTransGen r b a := by
      rw [← hta']
      have := pursuit_idx_mono (r := r) (tgt := tgt) (a0 := a0) htge
      exact (hinv t).2 (by omega)
    have ha'B : ReflTransGen r b a' := haB.tail haa'
    intro T
    obtain ⟨n, hn⟩ := hf ⟨a', ha'B⟩
    obtain ⟨t, htk, hta⟩ := hhit (Nat.pair n T + 1)
    refine ⟨t, ?_, ?_⟩
    · have h1 := pursuit_idx_le (r := r) (tgt := tgt) (a0 := a0) t
      have h2 := Nat.right_le_pair n T
      omega
    · show (pursuit r tgt a0 t).1 = a'
      rw [hta, hts]
      simp only [Nat.unpair_pair]
      rw [hn]
  · have hbF : Final r b := fun c hc => hbf ⟨c, hc⟩
    obtain ⟨t0, -, -, ht0'⟩ := pursuit_live hinv 0
    have hT : Final r (pursuit r tgt a0 t0).1 := by
      rw [ht0']
      show Final r (tgt 0)
      rw [ht0]
      exact hbF
    have hconst := hrun.const_of_final (T := t0) hT
    intro a a' ha haa'
    obtain ⟨t, ht, hta⟩ := ha t0
    have hta' : (pursuit r tgt a0 t).1 = a := hta
    have : a = (pursuit r tgt a0 t0).1 := by rw [← hta']; exact hconst t ht
    exact (hT a' (this ▸ haa')).elim

end Generic

/-! ## The amoebot world -/

/-- The world of a run: support and private frames, frozen for the whole run. -/
structure World where
  /-- the occupied nodes, one contracted stationary particle each -/
  S : Finset Node
  nonempty : S.Nonempty
  /-- the occupied subgraph is connected -/
  connected : ConnectedShape (↑S : Set Node)
  /-- the lattice complement is connected: no hole (§2 p. 6) -/
  complConnected : ConnectedShape (↑S : Set Node)ᶜ
  /-- arbitrary private rotation/reflection of each particle -/
  frame : ↥S → LocalOrientation

/-- Every frame tuple of a world satisfies the `#788` predicate at orientation `none`. -/
theorem frameAllowed_none (w : World) {P : Amoebot.Parts}
    (hP : P.orientation = Assumptions.Model.Orientation.None.meaning) :
    PersistentOrientation.FrameAllowed P w.frame := by
  unfold PersistentOrientation.FrameAllowed
  rw [hP]
  exact trivial

/-- The local label of a global direction (inverse of `toGlobal`). -/
def toLocal (o : LocalOrientation) (g : ZMod 6) : ZMod 6 :=
  if o.flip then o.rot - g else g - o.rot

theorem toGlobal_toLocal (o : LocalOrientation) (g : ZMod 6) : o.toGlobal (toLocal o g) = g := by
  unfold toLocal LocalOrientation.toGlobal
  cases o.flip <;> simp

theorem toLocal_toGlobal (o : LocalOrientation) (i : ZMod 6) : toLocal o (o.toGlobal i) = i := by
  unfold toLocal LocalOrientation.toGlobal
  cases o.flip <;> simp

/-- The node behind private port `d` of particle `i`. -/
def nbr (w : World) (i : ↥w.S) (d : ZMod 6) : Node := i.1 + dirVec ((w.frame i).toGlobal d)

/-- The reverse port: the neighbour's private label of the edge back to `i`. -/
def revPort (w : World) (i : ↥w.S) (d : ZMod 6) (h : nbr w i d ∈ w.S) : ZMod 6 :=
  toLocal (w.frame ⟨_, h⟩) ((w.frame i).toGlobal d + 3)

theorem revPort_back (w : World) (i : ↥w.S) (d : ZMod 6) (h : nbr w i d ∈ w.S) :
    nbr w ⟨_, h⟩ (revPort w i d h) = i.1 := by
  simp [nbr, revPort, toGlobal_toLocal, dirVec_add_three]

/-- A rule: from its own register and the six port entries (reverse port and neighbour
register, `none` at an empty port) a particle computes its new register. -/
abbrev Rule (R : Type) := R → (ZMod 6 → Option (ZMod 6 × R)) → R

variable {R : Type}

/-- What particle `i` reads in configuration `C`. -/
def obs (w : World) (C : ↥w.S → R) (i : ↥w.S) (d : ZMod 6) : Option (ZMod 6 × R) :=
  if h : nbr w i d ∈ w.S then some (revPort w i d h, C ⟨_, h⟩) else none

/-! ### Agreement with the `#144` object-aware view -/

/-- The contracted bodies of a world. -/
def body (w : World) : ↥w.S → Amp := fun i => ⟨i.1, none⟩

/-- The `#144` engine configuration of a world with registers `C`. -/
def objConfig (w : World) (C : ↥w.S → R) : ObjectView.Config ↥w.S R := ⟨body w, C⟩

theorem body_exclusive (w : World) : Exclusive (body w) := by
  intro i j hij
  simp only [body, Amp.occupied, Finset.disjoint_singleton]
  exact fun h => hij (Subtype.ext h)

/-- The memory carried by a cell of the `#144` view. -/
def cellMem : ObjectView.Cell R → Option R
  | .particle _ _ m => some m
  | _ => none

theorem target_head (w : World) (i : ↥w.S) (d : ZMod 6) :
    target (body w i) (w.frame i) (false, d) = some (nbr w i d) := by
  simp [target, origin, body, nbr]

/-- The register entries of `obs` are exactly the memories of the `#144` head-slot view
(no object; every particle contracted). -/
theorem obs_snd_eq_objectView (w : World) (C : ↥w.S → R) (i : ↥w.S) (d : ZMod 6) :
    (obs w C i d).map Prod.snd =
      (ObjectView.view ∅ w.frame (objConfig w C) i (false, d)).bind cellMem := by
  by_cases h : nbr w i d ∈ w.S
  · have hx : nbr w i d ∈ ((objConfig w C).body ⟨_, h⟩).occupied := by
      simp [objConfig, body, Amp.occupied]
    rw [ObjectView.view_reads_memory (O := ∅) (c := objConfig w C) (body_exclusive w)
      (target_head w i d) hx]
    simp [obs, h, cellMem, objConfig]
  · have hnot : ∀ j : ↥w.S, nbr w i d ∉ ((objConfig w C).body j).occupied := by
      intro j hj
      simp only [objConfig, body, Amp.occupied, Finset.mem_singleton] at hj
      exact h (hj ▸ j.2)
    simp only [ObjectView.view]
    rw [show target ((objConfig w C).body i) (w.frame i) (false, d) = some (nbr w i d) from
      target_head w i d, Option.map_some,
      ObjectView.cellAt_empty i hnot (Set.notMem_empty _)]
    simp [obs, h, cellMem]

/-! ### Successors -/

/-- The register the rule proposes for particle `i`. -/
def propose (w : World) (rule : Rule R) (C : ↥w.S → R) (i : ↥w.S) : R := rule (C i) (obs w C i)

/-- A particle is enabled iff its rule changes its own register. -/
def Enabled (w : World) (rule : Rule R) (C : ↥w.S → R) (i : ↥w.S) : Prop :=
  propose w rule C i ≠ C i

/-- Commit the proposals `f` of the selected particles `A`. -/
def applySet {w : World} (C : ↥w.S → R) (A : Finset ↥w.S) (f : ↥w.S → R) : ↥w.S → R :=
  fun i => if i ∈ A then f i else C i

/-- The concurrent successor: a nonempty set of enabled particles reads the same pre-state and
writes its own registers together. -/
def concStep (w : World) (rule : Rule R) (C C' : ↥w.S → R) : Prop :=
  ∃ A : Finset ↥w.S, A.Nonempty ∧ (∀ i ∈ A, Enabled w rule C i) ∧
    C' = applySet C A (propose w rule C)

/-- The sequential successor: one enabled particle. -/
def seqStep (w : World) (rule : Rule R) (C C' : ↥w.S → R) : Prop :=
  ∃ i, Enabled w rule C i ∧ C' = applySet C {i} (propose w rule C)

theorem seqStep_conc {w : World} {rule : Rule R} (C C' : ↥w.S → R) (h : seqStep w rule C C') :
    concStep w rule C C' := by
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨{i}, Finset.singleton_nonempty i, by simpa using hi, rfl⟩

/-- Locality: selected particles write their rule's value on the snapshot, all others keep
their register. -/
theorem concStep_local {w : World} {rule : Rule R} {C C' : ↥w.S → R}
    (h : concStep w rule C C') :
    ∃ A : Finset ↥w.S, A.Nonempty ∧ ∀ i, (i ∈ A → C' i = rule (C i) (obs w C i)) ∧
      (i ∉ A → C' i = C i) := by
  obtain ⟨A, hA, -, rfl⟩ := h
  exact ⟨A, hA, fun i => ⟨fun hi => by simp [applySet, hi, propose],
    fun hi => by simp [applySet, hi]⟩⟩

theorem final_conc_iff {w : World} {rule : Rule R} (C : ↥w.S → R) :
    Final (concStep w rule) C ↔ ∀ i, ¬ Enabled w rule C i := by
  constructor
  · intro h i hi
    exact h _ ⟨{i}, Finset.singleton_nonempty i, by simpa using hi, rfl⟩
  · rintro h C' ⟨A, ⟨i, hi⟩, hen, -⟩
    exact h i (hen i hi)

theorem final_seq_iff {w : World} {rule : Rule R} (C : ↥w.S → R) :
    Final (seqStep w rule) C ↔ ∀ i, ¬ Enabled w rule C i := by
  constructor
  · intro h i hi
    exact h _ ⟨i, hi, rfl⟩
  · rintro h C' ⟨i, hi, -⟩
    exact h i hi

/-- **S1 for the concurrent reading**: every start admits a Gouda-fair concurrent run. -/
theorem admitted_conc [Finite R] (w : World) (rule : Rule R) (C₀ : ↥w.S → R) :
    ∃ conf : ℕ → ↥w.S → R, conf 0 = C₀ ∧ IsRun (concStep w rule) conf ∧
      GoudaFair (concStep w rule) conf :=
  exists_fair_run _ C₀

/-- **S1 for the sequential reading**. -/
theorem admitted_seq [Finite R] (w : World) (rule : Rule R) (C₀ : ↥w.S → R) :
    ∃ conf : ℕ → ↥w.S → R, conf 0 = C₀ ∧ IsRun (seqStep w rule) conf ∧
      GoudaFair (seqStep w rule) conf :=
  exists_fair_run _ C₀

/-! ### Goal binding -/

/-- The enabled predicate on nodes. -/
def enabledAt (w : World) (rule : Rule R) (C : ↥w.S → R) (x : Node) : Prop :=
  ∃ hx : x ∈ w.S, Enabled w rule C ⟨x, hx⟩

/-- The link bit of node `x` in global direction `d`: the bit of the occupied particle at its
private port for `d`; `false` at empty ports and off the support. -/
def mark (w : World) (bit : R → ZMod 6 → Bool) (C : ↥w.S → R) (x : Node) (d : ZMod 6) : Bool :=
  if hx : x ∈ w.S then
    (if x + dirVec d ∈ w.S then bit (C ⟨x, hx⟩) (toLocal (w.frame ⟨x, hx⟩) d) else false)
  else false

theorem mark_of_mem (w : World) (bit : R → ZMod 6 → Bool) (C : ↥w.S → R) {x : Node}
    {d : ZMod 6} (hx : x ∈ w.S) (hy : x + dirVec d ∈ w.S) :
    mark w bit C x d = bit (C ⟨x, hx⟩) (toLocal (w.frame ⟨x, hx⟩) d) := by
  simp [mark, hx, hy]

/-- The valid silent orientation with a unique sink (R1–R4, §3 p. 11). -/
def Valid (w : World) (bit : R → ZMod 6 → Bool) (C : ↥w.S → R) : Prop :=
  SelfStab.R1 (↑w.S : Set Node) (mark w bit C) ∧ SelfStab.R2 (↑w.S : Set Node) (mark w bit C) ∧
    SelfStab.R3 (↑w.S : Set Node) (mark w bit C) ∧ SelfStab.R4 (↑w.S : Set Node) (mark w bit C) ∧
    ∃! x, SelfStab.IsSink (↑w.S : Set Node) (mark w bit C) x

theorem goalAt_iff (w : World) (rule : Rule R) (bit : R → ZMod 6 → Bool)
    (conf : ℕ → ↥w.S → R) (T : ℕ) :
    SelfStab.GoalAt (↑w.S : Set Node) conf (mark w bit) (enabledAt w rule) T ↔
      Final (concStep w rule) (conf T) ∧ (∀ t ≥ T, conf t = conf T) ∧ Valid w bit (conf T) := by
  have h1 : (∀ x ∈ (↑w.S : Set Node), ¬ enabledAt w rule (conf T) x) ↔
      Final (concStep w rule) (conf T) := by
    rw [final_conc_iff]
    constructor
    · intro h i hi
      exact h i.1 i.2 ⟨i.2, hi⟩
    · rintro h x - ⟨hx, hen⟩
      exact h _ hen
  unfold SelfStab.GoalAt Valid
  exact and_congr h1 Iff.rfl

/-- Theorem 2 under the concurrent Gouda reading on one world. -/
def SolvesConc (w : World) (rule : Rule R) (bit : R → ZMod 6 → Bool) : Prop :=
  ∀ conf : ℕ → ↥w.S → R, IsRun (concStep w rule) conf → GoudaFair (concStep w rule) conf →
    SelfStab.Goal (↑w.S : Set Node) conf (mark w bit) (enabledAt w rule)

/-- Theorem 2 under the sequential Gouda reading on one world. -/
def SolvesSeq (w : World) (rule : Rule R) (bit : R → ZMod 6 → Bool) : Prop :=
  ∀ conf : ℕ → ↥w.S → R, IsRun (seqStep w rule) conf → GoudaFair (seqStep w rule) conf →
    SelfStab.Goal (↑w.S : Set Node) conf (mark w bit) (enabledAt w rule)

/-- **Remark 1 transfer** on the runtime: the sequential Gouda reading implies the concurrent
Gouda reading (finite registers). -/
theorem solvesConc_of_solvesSeq [Finite R] {w : World} {rule : Rule R}
    {bit : R → ZMod 6 → Bool} (h : SolvesSeq w rule bit) : SolvesConc w rule bit := by
  intro conf hrun hfair
  have hreach := reach_of_correct (P := Valid w bit) (admitted_seq w rule) (by
    intro c hcr hcf
    obtain ⟨T, hT⟩ := h c hcr hcf
    obtain ⟨hF, -, hV⟩ := (goalAt_iff w rule bit c T).mp hT
    exact ⟨T, (final_seq_iff _).mpr ((final_conc_iff _).mp hF), hV⟩)
  obtain ⟨T, hconst, hF, hV⟩ := transfer seqStep_conc
    (fun a ha => (final_conc_iff a).mpr ((final_seq_iff a).mp ha)) hreach hrun hfair
  exact ⟨T, (goalAt_iff w rule bit conf T).mpr ⟨hF, hconst, hV⟩⟩

/-- **Theorem 2, concurrent Gouda reading** (STATED ONLY, no credit): a finite-register
uniform rule and link-bit reading solving every world from every start. -/
def Thm2Reading : Prop :=
  ∃ (R : Type) (_ : Fintype R) (rule : Rule R) (bit : R → ZMod 6 → Bool),
    ∀ w : World, SolvesConc w rule bit

/-! ## Sanity checks on two particles -/

/-- The two-node support `{(0,0), (1,0)}`. -/
def pairSupport : Finset Node := {(0, 0), (1, 0)}

private theorem not_mem_pair_of_snd {x : Node} (h : x.2 ≠ 0) : x ∉ pairSupport := by
  intro hx
  simp only [pairSupport, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> simp at h

private theorem dirVec0 : dirVec 0 = (1, 0) := rfl
private theorem dirVec1 : dirVec 1 = (0, 1) := rfl
private theorem dirVec2 : dirVec 2 = (-1, 1) := rfl
private theorem dirVec3 : dirVec 3 = (-1, 0) := rfl
private theorem dirVec4 : dirVec 4 = (0, -1) := rfl

/-- Reachability in the complement of the pair. -/
def RC (x y : Node) : Prop :=
  ∀ (hx : x ∈ (↑pairSupport : Set Node)ᶜ) (hy : y ∈ (↑pairSupport : Set Node)ᶜ),
    (induced (↑pairSupport : Set Node)ᶜ).Reachable ⟨x, hx⟩ ⟨y, hy⟩

private theorem RC_refl (x : Node) : RC x x := fun _ _ => .refl _

private theorem RC_symm {x y : Node} (h : RC x y) : RC y x := fun hy hx => (h hx hy).symm

private theorem RC_trans {x y z : Node} (hy : y ∉ pairSupport) (h1 : RC x y) (h2 : RC y z) :
    RC x z := fun hx hz => (h1 hx hy).trans (h2 hy hz)

private theorem RC_of_eq {x y : Node} (d : ZMod 6) (h : y = x + dirVec d) : RC x y :=
  fun _ _ => SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr ⟨d, h⟩)

private theorem RC_row {b : ℤ} (hb : b ≠ 0) (a : ℤ) : RC (a, b) (0, b) := by
  have hstep : ∀ a : ℤ, RC (a, b) (a + 1, b) := fun a =>
    RC_of_eq 0 (by rw [dirVec0]; simp)
  induction a using Int.induction_on with
  | zero => exact RC_refl _
  | succ i ih =>
    exact RC_trans (not_mem_pair_of_snd hb) (RC_symm (hstep i)) ih
  | pred i ih =>
    have h := hstep (-(i : ℤ) - 1)
    rw [show -(i : ℤ) - 1 + 1 = -(i : ℤ) by ring] at h
    exact RC_trans (not_mem_pair_of_snd hb) h ih

private theorem RC_colUp (n : ℕ) : RC (0, (n : ℤ) + 1) (0, 1) := by
  induction n with
  | zero => simpa using RC_refl ((0 : ℤ), (1 : ℤ))
  | succ n ih =>
    refine RC_trans (y := (0, (n : ℤ) + 1)) (not_mem_pair_of_snd (by simp; omega)) ?_ ih
    exact RC_of_eq 4 (by rw [dirVec4]; push_cast; ext <;> simp)

private theorem RC_colDown (n : ℕ) : RC (0, -(n : ℤ) - 1) (0, -1) := by
  induction n with
  | zero => simpa using RC_refl ((0 : ℤ), (-1 : ℤ))
  | succ n ih =>
    refine RC_trans (y := (0, -(n : ℤ) - 1)) (not_mem_pair_of_snd (by simp; omega)) ?_ ih
    exact RC_of_eq 1 (by rw [dirVec1]; push_cast; ext <;> simp; ring)

private theorem RC_link : RC (0, -1) (0, 1) := by
  have h1 : ((-1, 0) : Node) ∉ pairSupport := by simp [pairSupport]
  have h2 : ((-1, 1) : Node) ∉ pairSupport := not_mem_pair_of_snd (by simp)
  refine RC_trans h1 (RC_of_eq 2 (by rw [dirVec2]; rfl)) ?_
  refine RC_trans h2 (RC_of_eq 1 (by rw [dirVec1]; rfl)) ?_
  exact RC_of_eq 0 (by rw [dirVec0]; rfl)

private theorem RC_base {x : Node} (hx : x ∉ pairSupport) : RC x (0, 1) := by
  obtain ⟨a, b⟩ := x
  have hb1 : ((0 : ℤ), (1 : ℤ)) ∉ pairSupport := not_mem_pair_of_snd (by simp)
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = -(n : ℤ) - 1 := ⟨(-b - 1).toNat, by omega⟩
    refine RC_trans (not_mem_pair_of_snd (by simp; omega)) (RC_row (by omega) a) ?_
    refine RC_trans (not_mem_pair_of_snd (by simp)) (RC_colDown n) RC_link
  · refine RC_trans (y := (a, 1)) (not_mem_pair_of_snd (by simp))
      (RC_of_eq 1 (by rw [dirVec1]; simp)) (RC_row (by simp) a)
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = (n : ℤ) + 1 := ⟨(b - 1).toNat, by omega⟩
    exact RC_trans (not_mem_pair_of_snd (by simp; omega)) (RC_row (by omega) a) (RC_colUp n)

theorem pair_connected : ConnectedShape (↑pairSupport : Set Node) := by
  have h0 : ((0, 0) : Node) ∈ (↑pairSupport : Set Node) := by simp [pairSupport]
  have h1 : ((1, 0) : Node) ∈ (↑pairSupport : Set Node) := by simp [pairSupport]
  have hadj : (induced (↑pairSupport : Set Node)).Adj ⟨_, h0⟩ ⟨_, h1⟩ :=
    SimpleGraph.induce_adj.mpr ⟨0, by rw [dirVec0]; rfl⟩
  have key : ∀ u : (↑pairSupport : Set Node), (induced _).Reachable u ⟨_, h0⟩ := by
    rintro ⟨x, hx⟩
    have hx' : x = (0, 0) ∨ x = (1, 0) := by simpa [pairSupport] using hx
    rcases hx' with rfl | rfl
    · exact .refl _
    · exact hadj.reachable.symm
  have : Nonempty (↑pairSupport : Set Node) := ⟨⟨_, h0⟩⟩
  exact ⟨fun u v => (key u).trans (key v).symm⟩

theorem pair_compl_connected : ConnectedShape (↑pairSupport : Set Node)ᶜ := by
  have hb : ((0, 1) : Node) ∈ (↑pairSupport : Set Node)ᶜ := not_mem_pair_of_snd (by simp)
  have : Nonempty ↥((↑pairSupport : Set Node)ᶜ) := ⟨⟨_, hb⟩⟩
  refine ⟨fun u v => ?_⟩
  obtain ⟨x, hx⟩ := u
  obtain ⟨y, hy⟩ := v
  exact (RC_base hx hx hb).trans (RC_base hy hy hb).symm

/-- The two-particle world with aligned frames. -/
def pairWorld : World where
  S := pairSupport
  nonempty := ⟨(0, 0), by simp [pairSupport]⟩
  connected := pair_connected
  complConnected := pair_compl_connected
  frame := fun _ => ⟨0, false⟩

/-- The west particle. -/
def pw : ↥pairWorld.S := ⟨(0, 0), by simp [pairWorld, pairSupport]⟩

/-- The east particle. -/
def pe : ↥pairWorld.S := ⟨(1, 0), by simp [pairWorld, pairSupport]⟩

theorem pw_ne_pe : pw ≠ pe := by
  intro h
  have := congrArg Subtype.val h
  simp [pw, pe] at this

theorem mem_pair (i : ↥pairWorld.S) : i = pw ∨ i = pe := by
  obtain ⟨x, hx⟩ := i
  have hx' : x = (0, 0) ∨ x = (1, 0) := by simpa [pairWorld, pairSupport] using hx
  rcases hx' with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ### S1: a both-out start is admitted -/

/-- Registers holding one link bit per private port, all set: both endpoints of the occupied
edge claim it as outgoing. -/
def bothOut : ↥pairWorld.S → (ZMod 6 → Bool) := fun _ _ => true

theorem pair_bothOut_admitted (rule : Rule (ZMod 6 → Bool)) :
    ∃ conf : ℕ → ↥pairWorld.S → (ZMod 6 → Bool), conf 0 = bothOut ∧
      IsRun (concStep pairWorld rule) conf ∧ GoudaFair (concStep pairWorld rule) conf :=
  admitted_conc pairWorld rule bothOut

theorem pair_bothOut_not_R1 :
    ¬ SelfStab.R1 (↑pairWorld.S : Set Node) (mark pairWorld (fun reg d => reg d) bothOut) := by
  intro h
  have hx : ((0, 0) : Node) ∈ pairWorld.S := by decide
  have hy : ((0, 0) : Node) + dirVec 0 ∈ pairWorld.S := by decide
  have hz : ((0, 0) : Node) + dirVec 0 + dirVec (0 + 3) ∈ pairWorld.S := by decide
  have := h _ hx 0 hy
  rw [mark_of_mem _ _ _ hx hy, mark_of_mem _ _ _ hy hz] at this
  simp [bothOut] at this

/-! ### S2: the toggle rule and the non-Gouda period 00, 10, 00, 01 -/

/-- Every particle flips its one-bit register, ignoring its neighbours. -/
def toggle : Rule Bool := fun b _ => !b

theorem toggle_enabled (w : World) (C : ↥w.S → Bool) (i : ↥w.S) : Enabled w toggle C i := by
  unfold Enabled propose toggle
  cases C i <;> decide

theorem toggle_seq (w : World) (C C' : ↥w.S → Bool) (i : ↥w.S)
    (h : ∀ j, C' j = if j = i then !C j else C j) : seqStep w toggle C C' := by
  refine ⟨i, toggle_enabled w C i, funext fun j => ?_⟩
  rw [h]
  simp [applySet, propose, toggle]

/-- Configuration `00`. -/
def c00 : ↥pairWorld.S → Bool := fun _ => false
/-- Configuration `11`. -/
def c11 : ↥pairWorld.S → Bool := fun _ => true
/-- Configuration `10`. -/
def c10 : ↥pairWorld.S → Bool := fun i => decide (i = pw)
/-- Configuration `01`. -/
def c01 : ↥pairWorld.S → Bool := fun i => decide (i = pe)

/-- The period `00, 10, 00, 01`. -/
def period (t : ℕ) : ↥pairWorld.S → Bool :=
  if t % 4 = 1 then c10 else if t % 4 = 3 then c01 else c00

theorem period_c00 {t : ℕ} (h : t % 4 = 0 ∨ t % 4 = 2) : period t = c00 := by
  unfold period
  rcases h with h | h <;> simp [h]

theorem period_c10 {t : ℕ} (h : t % 4 = 1) : period t = c10 := by
  simp [period, h]

theorem period_c01 {t : ℕ} (h : t % 4 = 3) : period t = c01 := by
  simp [period, h]

theorem seq_00_10 : seqStep pairWorld toggle c00 c10 :=
  toggle_seq _ _ _ pw (by
    intro j; rcases mem_pair j with rfl | rfl <;> simp [c00, c10, pw_ne_pe.symm])

theorem seq_10_00 : seqStep pairWorld toggle c10 c00 :=
  toggle_seq _ _ _ pw (by
    intro j; rcases mem_pair j with rfl | rfl <;> simp [c00, c10, pw_ne_pe.symm])

theorem seq_00_01 : seqStep pairWorld toggle c00 c01 :=
  toggle_seq _ _ _ pe (by
    intro j; rcases mem_pair j with rfl | rfl <;> simp [c00, c01, pw_ne_pe])

theorem seq_01_00 : seqStep pairWorld toggle c01 c00 :=
  toggle_seq _ _ _ pe (by
    intro j; rcases mem_pair j with rfl | rfl <;> simp [c00, c01, pw_ne_pe])

theorem seq_10_11 : seqStep pairWorld toggle c10 c11 :=
  toggle_seq _ _ _ pe (by
    intro j; rcases mem_pair j with rfl | rfl <;> simp [c10, c11, pw_ne_pe, pw_ne_pe.symm])

theorem period_step (t : ℕ) : seqStep pairWorld toggle (period t) (period (t + 1)) := by
  have h4 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases h4 with h | h | h | h
  · rw [period_c00 (Or.inl h), period_c10 (by omega)]; exact seq_00_10
  · rw [period_c10 h, period_c00 (Or.inr (by omega))]; exact seq_10_00
  · rw [period_c00 (Or.inr h), period_c01 (by omega)]; exact seq_00_01
  · rw [period_c01 h, period_c00 (Or.inl (by omega))]; exact seq_01_00

theorem period_isRun_seq : IsRun (seqStep pairWorld toggle) period :=
  fun t => Or.inl (period_step t)

theorem period_isRun_conc : IsRun (concStep pairWorld toggle) period :=
  fun t => Or.inl (seqStep_conc _ _ (period_step t))

/-- Both particles are activated (change their register) infinitely often. -/
theorem period_activates (i : ↥pairWorld.S) (T : ℕ) :
    ∃ t ≥ T, period (t + 1) i ≠ period t i := by
  rcases mem_pair i with rfl | rfl
  · refine ⟨4 * T, by omega, ?_⟩
    rw [period_c10 (by omega), period_c00 (Or.inl (by omega))]
    simp [c10, c00]
  · refine ⟨4 * T + 2, by omega, ?_⟩
    rw [period_c01 (by omega), period_c00 (Or.inr (by omega))]
    simp [c01, c00]

theorem period_rec_00 : Recurrent period c00 :=
  fun T => ⟨4 * T, by omega, period_c00 (Or.inl (by omega))⟩

theorem period_rec_10 : Recurrent period c10 :=
  fun T => ⟨4 * T + 1, by omega, period_c10 (by omega)⟩

theorem period_ne_11 (t : ℕ) : period t ≠ c11 := by
  intro h
  have h4 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases h4 with h' | h' | h' | h'
  · rw [period_c00 (Or.inl h')] at h; have := congrFun h pw; simp [c00, c11] at this
  · rw [period_c10 h'] at h; have := congrFun h pe; simp [c10, c11, pw_ne_pe.symm] at this
  · rw [period_c00 (Or.inr h')] at h; have := congrFun h pw; simp [c00, c11] at this
  · rw [period_c01 h'] at h; have := congrFun h pw; simp [c01, c11, pw_ne_pe] at this

/-- The legal concurrent write `00 → 11`. -/
theorem conc_00_11 : concStep pairWorld toggle c00 c11 := by
  refine ⟨Finset.univ, ⟨pw, Finset.mem_univ _⟩, fun i _ => toggle_enabled _ _ i, ?_⟩
  funext j
  simp [applySet, propose, toggle, c00, c11]

theorem not_seq_00_11 : ¬ seqStep pairWorld toggle c00 c11 := by
  rintro ⟨i, -, h⟩
  rcases mem_pair i with rfl | rfl
  · have := congrFun h pe
    simp [applySet, c00, c11, pw_ne_pe.symm] at this
  · have := congrFun h pw
    simp [applySet, c00, c11, pw_ne_pe] at this

/-- The period is not sequentially Gouda fair: `11` follows the recurrent `10` but never recurs. -/
theorem period_not_goudaFair_seq : ¬ GoudaFair (seqStep pairWorld toggle) period := by
  intro h
  obtain ⟨t, -, ht⟩ := h c10 c11 period_rec_10 seq_10_11 0
  exact period_ne_11 t ht

/-- The period is not concurrently Gouda fair: `11` follows the recurrent `00`. -/
theorem period_not_goudaFair_conc : ¬ GoudaFair (concStep pairWorld toggle) period := by
  intro h
  obtain ⟨t, -, ht⟩ := h c00 c11 period_rec_00 conc_00_11 0
  exact period_ne_11 t ht

end MobilityMatters.Assemble.Matter.SelfStabRuntime
