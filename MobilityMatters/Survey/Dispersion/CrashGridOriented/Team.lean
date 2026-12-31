module

public import MobilityMatters.Survey.Dispersion.CrashGridOriented.Tour
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Nat.Size
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.SquareGridOriented

@[expose] public section

/-!
# The team: crash-tolerant dispersion on oriented grids (hub task 6076)

`TRun G k` is a synchronous run of `k` agents with distinct labels below `k`; an agent follows the
program up to some round and is frozen afterwards.  **No bound on the number of crashes is used.**
A crashed agent stays visible: a crashed post keeps its corner, a crashed touring agent only adds
to the ranks of others, or is a touring light that nobody waits for.

Why the agents end apart.  At the stage `TT N` every live agent waits at a corner, and the
smallest one there becomes a post.  Every touring agent reads the same keys, so all go to the same
landmark and compute the same set of free places; the ranks at the landmark are distinct and below
the number of free places (`k ≤ (N + 1)²`), so the targets are distinct.

| Source | Lean name | Status |
|---|---|---|
| none (own lemma): three rounds are one stage | `mus3` | PROVED |
| none (own theorem): the live agents end on distinct nodes and stay | `TRun.disperses` | PROVED |
| none (own lemma): the time is `O(√n)` | `TF_le` | PROVED |
| none (own lemma): the memory is a register of `O(log n)` bits | `TRun.mem_le`, `TRun.size_le` | PROVED |
| [Banerjee2025OrientedGridsFT] p. 7 (local orientation), as the model reads it: coordinates and a table | `chart_of_ok` | PROVED |

The constants are finite but very large: `nT`, the number of tables `Fin 4 → Fin 4 → Fin 4`, enters
the time as a factor.  Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.Dispersion.CrashGridWalk

section

/-! ## The rounds: three per stage -/

/-- The whole memory of an agent: the registers, the round of the stage, the pending probe
(`0` none, `1` for a boundary neighbour, `2` for an interior one) and the entry port before it. -/
structure Wd where
  M : Rg
  mi : ℕ
  act : ℕ
  oq : ℕ

/-- **One round**: the new memory and the port the agent leaves by. -/
noncomputable def mu (deg : ℕ) (rv : ℕ → ℕ) (w : Wd) (o : Ob) : Wd × Option ℕ :=
  if w.mi = 0 then
    match rule deg (rv w.M.q) w.M o with
    | (M, .stay) => (⟨M, 1, 0, 0⟩, none)
    | (M, .go p) => (⟨{ M with q := rv p }, 1, 0, 0⟩, some p)
    | (M, .pr b) => (⟨{ M with q := rv (P1 M.q) }, 1, if b then 2 else 1, M.q⟩, some (P1 M.q))
  else if w.mi = 1 then
    if w.act = 0 ∨ (deg = 4 ↔ w.act = 2) then (⟨w.M, 2, 0, 0⟩, none)
    else (⟨w.M, 2, w.act, w.oq⟩, some w.M.q)
  else if w.act = 0 then (⟨w.M, 0, 0, 0⟩, none)
  else (⟨{ w.M with q := rv (P2 w.oq) }, 0, 0, 0⟩, some (P2 w.oq))

variable {V : Type*}

/-- One round of an agent on the graph. -/
noncomputable def mus (G : NG V) (o : Ob) (s : V × Wd) : V × Wd :=
  let r := mu (G.deg s.1) (G.rv s.1) s.2 o
  (match r.2 with | none => s.1 | some p => G.nb s.1 p, r.1)

/-- Leaving by a port and by its reverse port leads back. -/
theorem back (G : NG V) (v : V) (p : ℕ) : G.nb (G.nb v p) (G.rv v p) = v := by
  rcases Nat.lt_or_ge p (G.deg v) with h | h
  · exact G.rsp v p h
  · obtain ⟨h1, h2⟩ := G.out v p h
    rw [h1, h2, h1]

/-- **Three rounds are one stage.** -/
theorem mus3 (G : NG V) (o o1 o2 : Ob) (v : V) (M : Rg) :
    mus G o2 (mus G o1 (mus G o (v, ⟨M, 0, 0, 0⟩))) =
      ((mstep G o (v, M)).1, ⟨(mstep G o (v, M)).2, 0, 0, 0⟩) := by
  unfold mstep
  rcases hr : rule (G.deg v) (G.rv v M.q) M o with ⟨M', _ | p | b⟩
  · simp [mus, mu, hr, exec]
  · simp [mus, mu, hr, exec, go]
  · by_cases h4 : G.deg (G.nb v (P1 M'.q)) = 4
    · cases b <;> simp [mus, mu, hr, exec, pr, go, h4, back]
    · cases b <;> simp [mus, mu, hr, exec, pr, go, h4, back]

/-- The registers after the first round of a stage, up to the entry port. -/
theorem mus1_M (G : NG V) (o : Ob) (v : V) (M : Rg) :
    ∃ q, (mus G o (v, ⟨M, 0, 0, 0⟩)).2.M = { (mstep G o (v, M)).2 with q := q } := by
  unfold mstep
  rcases hr : rule (G.deg v) (G.rv v M.q) M o with ⟨M', _ | p | b⟩
  · exact ⟨M'.q, by simp [mus, mu, hr, exec]⟩
  · exact ⟨G.rv v p, by simp [mus, mu, hr, exec]⟩
  · exact ⟨G.rv v (P1 M'.q), by simp [mus, mu, hr, exec]⟩

/-- After the first round of a stage the round counter is one. -/
theorem mus1_mi (G : NG V) (o : Ob) (v : V) (M : Rg) :
    (mus G o (v, ⟨M, 0, 0, 0⟩)).2.mi = 1 := by
  rcases hr : rule (G.deg v) (G.rv v M.q) M o with ⟨M', _ | p | b⟩ <;> simp [mus, mu, hr]

/-- The second round of a stage keeps the registers. -/
theorem mus2_M (G : NG V) (o : Ob) (s : V × Wd) (h : s.2.mi = 1) : (mus G o s).2.M = s.2.M := by
  unfold mus mu
  simp only [h, one_ne_zero, ite_true, ite_false]
  split_ifs <;> rfl

open Classical in
/-- One more than the smallest number of the class `P`; `0` for the empty class. -/
noncomputable def fk (P : ℕ → Prop) : ℕ := if h : ∃ l, P l then Nat.find h + 1 else 0

/-- A key other than `0` is one more than a number of the class. -/
theorem fk_pos {P : ℕ → Prop} (h : fk P ≠ 0) : P (fk P - 1) := by
  classical
  unfold fk at h ⊢
  split_ifs at h ⊢ with h1
  · exact Nat.find_spec h1
  · exact absurd rfl h

/-- The key of an inhabited class is not `0`. -/
theorem fk_ne {P : ℕ → Prop} {l : ℕ} (h : P l) : fk P ≠ 0 := by
  classical
  unfold fk; rw [dite_eq_left ⟨l, h⟩]; omega

/-- What an agent of label `l` with clock `x` reads off the memories and labels it sees. -/
noncomputable def obO (x l : ℕ) (O : Multiset (Wd × ℕ)) : Ob := by
  classical
  exact
  { key := fk fun l' => ∃ m ∈ O, m.1.M.ph ≤ 3 ∧ m.2 = l'
    lm := fun l' => ∃ m ∈ O, m.1.M.ph ≤ 3 ∧ m.2 = l'
    mn := ∀ m ∈ O, m.1.M.ph = 2 ∧ m.1.M.x = x → l < m.2
    rk := (O.filter fun m => 4 ≤ m.1.M.ph ∧ m.2 < l).card }

/-! ### The agents at rest -/

/-- An agent at rest: a post, or an agent on its target. -/
def Rest (w : Wd) : Prop := (w.M.ph = 3 ∨ w.M.ph = 11) ∧ w.act = 0

/-- An agent at rest stays, with the same registers. -/
theorem rest_step (G : NG V) (o : Ob) (s : V × Wd) (h : Rest s.2) :
    (mus G o s).1 = s.1 ∧ (mus G o s).2.M = s.2.M ∧ (mus G o s).2.act = 0 := by
  obtain ⟨h1, h2⟩ := h
  unfold mus mu
  by_cases h3 : s.2.mi = 0
  · rcases h1 with h1 | h1 <;> simp [h3, rule, h1]
  · by_cases h4 : s.2.mi = 1 <;> simp [h4, h2, h3]

/-- An agent on tour stays on tour. -/
theorem ph_mono (G : NG V) (o : Ob) (s : V × Wd) (h : 4 ≤ s.2.M.ph) :
    4 ≤ (mus G o s).2.M.ph := by
  unfold mus mu
  by_cases h3 : s.2.mi = 0
  · rcases hr : rule (G.deg s.1) (G.rv s.1 s.2.M.q) s.2.M o with ⟨M', a⟩
    have : 4 ≤ M'.ph := by
      have e : M' = (rule (G.deg s.1) (G.rv s.1 s.2.M.q) s.2.M o).1 := by rw [hr]
      have hh : ∀ d r M, 4 ≤ M.ph → 4 ≤ (hstep d r M o).1.ph := by
        intro d r M h; unfold hstep; split_ifs <;> exact h
      have hc : ∀ k, (rcd s.2.M k).ph = s.2.M.ph := by
        intro k; unfold rcd; split_ifs <;> rfl
      rw [e]
      unfold rule
      split <;> first
        | omega
        | (split_ifs <;> first
            | exact hh _ _ _ h
            | (simp only [tstep, hc]; omega))
    cases a <;> simp [h3, this]
  · by_cases h4 : s.2.mi = 1
    · simp only [h4, one_ne_zero, ite_true, ite_false]; split_ifs <;> exact h
    · simp only [h3, h4, ite_false]; split_ifs <;> exact h

end

section

open Classical

/-- **A team run**: every agent follows the program until its crash and is frozen afterwards.
The number of crashes is not bounded. -/
structure TRun {V : Type*} (G : NG V) (k : ℕ) where
  pos : ℕ → Fin k → V
  mem : ℕ → Fin k → Wd
  lab : Fin k → ℕ
  hlab : Function.Injective lab
  hlk : ∀ i, lab i < k
  fol : ℕ → Fin k → Prop
  hfol : ∀ t i, fol (t + 1) i → fol t i
  hinit : ∀ i, mem 0 i = ⟨Rg0, 0, 0, 0⟩
  O : ℕ → Fin k → Multiset (Wd × ℕ)
  hO : ∀ t i, O t i = (Finset.univ.filter fun a => a ≠ i ∧ pos t a = pos t i).val.map
    fun a => (mem t a, lab a)
  hstep : ∀ t i, fol t i → (pos (t + 1) i, mem (t + 1) i) =
    mus G (obO (mem t i).M.x (lab i) (O t i)) (pos t i, mem t i)
  hfro : ∀ t i, ¬ fol t i → pos (t + 1) i = pos t i ∧ mem (t + 1) i = mem t i

namespace TRun

variable {V : Type*} {G : NG V} {k : ℕ} (R : TRun G k) {N : ℕ} {F : Tab} {φ : V → ℕ × ℕ}

/-- What an agent sees are the co-located agents. -/
theorem mem_O {t : ℕ} {i : Fin k} {P : Wd × ℕ → Prop} : (∃ m ∈ R.O t i, P m) ↔
    ∃ a, a ≠ i ∧ R.pos t a = R.pos t i ∧ P (R.mem t a, R.lab a) := by
  rw [R.hO]
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨m, ⟨a, ⟨h1, h2⟩, rfl⟩, h3⟩; exact ⟨a, h1, h2, h3⟩
  · rintro ⟨a, h1, h2, h3⟩; exact ⟨_, ⟨a, ⟨h1, h2⟩, rfl⟩, h3⟩

/-- An agent that follows the program in round `t` did so before. -/
theorem fol_le {t t' : ℕ} {i : Fin k} (h : R.fol t i) (ht : t' ≤ t) : R.fol t' i := by
  induction t with
  | zero => obtain rfl : t' = 0 := by omega
            exact h
  | succ t ih =>
    rcases Nat.lt_or_ge t' (t + 1) with h1 | h1
    · exact ih (R.hfol t i h) (by omega)
    · obtain rfl : t' = t + 1 := by omega
      exact h

/-- A crashed agent keeps its node and its memory. -/
theorem frozen {t : ℕ} {i : Fin k} (h : ¬ R.fol t i) (d : ℕ) :
    R.pos (t + d) i = R.pos t i ∧ R.mem (t + d) i = R.mem t i := by
  induction d with
  | zero => exact ⟨rfl, rfl⟩
  | succ d ih =>
    have := R.hfro (t + d) i fun h1 => h (R.fol_le h1 (by omega))
    exact ⟨this.1.trans ih.1, this.2.trans ih.2⟩

/-- The agent follows the program in every round before `t`. -/
def Al (t : ℕ) (i : Fin k) : Prop := ∀ t' < t, R.fol t' i

/-- What agent `i` reads at the stage `s`. -/
noncomputable def ob (s : ℕ) (i : Fin k) : Ob :=
  obO (R.mem (3 * s) i).M.x (R.lab i) (R.O (3 * s) i)

/-- The state of agent `i` at the stage `s`. -/
def sm (s : ℕ) (i : Fin k) : V × Rg := (R.pos (3 * s) i, (R.mem (3 * s) i).M)

/-- An agent alive up to the stage `s` made `s` stages. -/
theorem mac {s : ℕ} {i : Fin k} (h : R.Al (3 * s) i) :
    R.mem (3 * s) i = ⟨(R.sm s i).2, 0, 0, 0⟩ ∧
      ∀ s' < s, R.sm (s' + 1) i = mstep G (R.ob s' i) (R.sm s' i) := by
  induction s with
  | zero =>
    refine ⟨?_, fun s' h => absurd h (by omega)⟩
    show R.mem 0 i = ⟨(R.mem 0 i).M, 0, 0, 0⟩
    rw [R.hinit]
  | succ s ih =>
    obtain ⟨h1, h2⟩ := ih fun t' ht' => h t' (by omega)
    have e1 := R.hstep (3 * s) i (h _ (by omega))
    have e2 := R.hstep (3 * s + 1) i (h _ (by omega))
    have e3 := R.hstep (3 * s + 1 + 1) i (h _ (by omega))
    rw [h1] at e1
    rw [e1] at e2
    rw [e2] at e3
    rw [mus3] at e3
    have e4 : R.pos (3 * (s + 1)) i = _ := congrArg Prod.fst e3
    have e5 : R.mem (3 * (s + 1)) i = _ := congrArg Prod.snd e3
    have e6 : R.sm (s + 1) i = mstep G (R.ob s i) (R.sm s i) := by
      unfold sm; rw [e4, e5]; unfold ob; rw [h1]
    have e7 : R.mem (3 * (s + 1)) i = ⟨(R.mem (3 * (s + 1)) i).M, 0, 0, 0⟩ := by rw [e5]
    refine ⟨e7, fun s' hs' => ?_⟩
    rcases Nat.lt_or_ge s' s with h3 | h3
    · exact h2 s' h3
    · obtain rfl : s' = s := by omega
      exact e6

/-- An agent alive up to `s` has a full run that agrees with it up to `s`. -/
theorem ext {s : ℕ} {i : Fin k} (h : R.Al (3 * s) i) :
    ∃ st, Run G (fun s => R.ob s i) st ∧ ∀ s' ≤ s, st s' = R.sm s' i := by
  refine ⟨fun n => Nat.rec (R.sm 0 i) (fun n z => mstep G (R.ob n i) z) n, fun _ => rfl, ?_⟩
  intro s'
  induction s' with
  | zero => intro _; rfl
  | succ s' ih =>
    intro hs'
    have := ih (by omega)
    rw [(R.mac h).2 s' (by omega), ← this]

/-- The registers before the first stage. -/
theorem sm0 (i : Fin k) : (R.sm 0 i).2 = Rg0 := by
  show (R.mem (3 * 0) i).M = Rg0
  rw [Nat.mul_zero, R.hinit]

/-- **At the round of the choice** the agents that are alive wait at corners. -/
theorem at_TT (h : Chart G N F φ) (hN : 1 ≤ N) {i : Fin k} (hA : R.Al (3 * TT N) i) :
    G.deg (R.sm (TT N) i).1 = 2 ∧ (R.sm (TT N) i).2.ph = 2 ∧ (R.sm (TT N) i).2.N = N ∧
      (R.sm (TT N) i).2.x = TT N := by
  obtain ⟨st, hr, hst⟩ := R.ext hA
  obtain ⟨s1, h0, h1, h2, h3, h4, h5⟩ := phaseA h hN hr (by rw [hst 0 (by omega)]; exact R.sm0 i)
  have hx : (st s1).2.x = s1 := by
    obtain ⟨s2, rfl⟩ : ∃ s2, s1 = s2 + 1 := ⟨s1 - 1, by omega⟩
    have h6 := (phA_inv hr (by rw [hst 0 (by omega)]; exact R.sm0 i) h5).1
    have h7 := h5 s2 (by omega)
    simp only [Nat.add_sub_cancel] at h6
    rw [hr s2] at h3 ⊢
    rcases (by omega : (st s2).2.ph = 0 ∨ (st s2).2.ph = 1) with h8 | h8
    · by_cases d4 : G.deg (st s2).1 = 4
      · rw [ms0_4 h8 d4]; simp [h6]
      by_cases d3 : G.deg (st s2).1 = 3
      · rw [ms0_3 h8 d3]; simp [h6]
      by_cases d2 : G.deg (st s2).1 = 2
      · rw [ms0_2 h8 d2]; simp [h6]
      · simp [mstep, rule, h8, d4, d3, d2, exec, h6]
    · by_cases d2 : G.deg (st s2).1 = 2
      · rw [ms1_2 h8 d2]; simp [h6]
      · rw [ms1_3 h8 d2]; simp [h6]
  have hwait : ∀ d, s1 + d ≤ TT N → st (s1 + d) = ((st s1).1, { (st s1).2 with x := s1 + d }) := by
    intro d
    induction d with
    | zero =>
      intro _
      refine Prod.ext rfl ?_
      rcases hM : (st s1).2 with ⟨⟩
      rw [hM] at hx; simp only at hx; subst hx; simp
    | succ d ih =>
      intro hd
      have e := ih (by omega)
      have h6 : s1 + d < TT N := by omega
      rw [← Nat.add_assoc, hr (s1 + d), e]
      simp [mstep, rule, h3, h4, h6, exec]
  have e := hwait (TT N - s1) (by unfold TT; omega)
  rw [show s1 + (TT N - s1) = TT N by unfold TT; omega] at e
  rw [← hst _ le_rfl, e]
  exact ⟨h2, h3, h4, rfl⟩

/-- The first stage after the choice. -/
noncomputable abbrev S0 (N : ℕ) : ℕ := TT N + 1

/-- What the alive agents are after the choice: a post at its place, or on tour. -/
theorem at_S0 (h : Chart G N F φ) (hN : 1 ≤ N) {i : Fin k} (hA : R.Al (3 * S0 N) i) :
    (R.sm (S0 N) i).1 = (R.sm (TT N) i).1 ∧ (R.sm (S0 N) i).2.N = N ∧
    (((R.ob (TT N) i).mn ∧ (R.sm (S0 N) i).2.ph = 3) ∨
      (¬ (R.ob (TT N) i).mn ∧ (R.sm (S0 N) i).2.ph = 4 ∧ (R.sm (S0 N) i).2.x = 0 ∧
        (R.sm (S0 N) i).2.q = 1)) := by
  obtain ⟨h1, h2, h3, h4⟩ := R.at_TT h hN (i := i) fun t' ht' => hA t' (by unfold S0; omega)
  have e := (R.mac hA).2 (TT N) (by unfold S0; omega)
  rw [show S0 N = TT N + 1 from rfl, e]
  have h5 : ¬ (R.sm (TT N) i).2.x < TT (R.sm (TT N) i).2.N := by rw [h3, h4]; omega
  by_cases hm : (R.ob (TT N) i).mn
  · have : mstep G (R.ob (TT N) i) (R.sm (TT N) i) =
        ((R.sm (TT N) i).1, { (R.sm (TT N) i).2 with ph := 3 }) := by
      simp [mstep, rule, h2, h5, hm, exec]
    rw [this]; exact ⟨rfl, h3, Or.inl ⟨hm, rfl⟩⟩
  · have : mstep G (R.ob (TT N) i) (R.sm (TT N) i) =
        ((R.sm (TT N) i).1, { (R.sm (TT N) i).2 with ph := 4, x := 0, q := 1 }) := by
      simp [mstep, rule, h2, h5, hm, exec]
    rw [this]; exact ⟨rfl, h3, Or.inr ⟨hm, rfl, rfl, rfl⟩⟩

/-- An agent that crashed before round `t` keeps its node and its memory. -/
theorem not_al {t : ℕ} {i : Fin k} (h : ¬ R.Al t i) (d : ℕ) :
    R.pos (t + d) i = R.pos t i ∧ R.mem (t + d) i = R.mem t i := by
  unfold Al at h
  push Not at h
  obtain ⟨t', h1, h2⟩ := h
  have h3 := R.frozen h2 (t - t')
  have h4 := R.frozen h2 (t - t' + d)
  rw [show t' + (t - t') = t by omega] at h3
  rw [show t' + (t - t' + d) = t + d by omega] at h4
  exact ⟨h4.1.trans h3.1.symm, h4.2.trans h3.2.symm⟩

/-- An agent at rest stays at rest, crashed or not. -/
theorem rest_stay {t : ℕ} {i : Fin k} (h : Rest (R.mem t i)) (d : ℕ) :
    R.pos (t + d) i = R.pos t i ∧ (R.mem (t + d) i).M = (R.mem t i).M ∧ Rest (R.mem (t + d) i) := by
  induction d with
  | zero => exact ⟨rfl, rfl, h⟩
  | succ d ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    by_cases hf : R.fol (t + d) i
    · have e := R.hstep (t + d) i hf
      obtain ⟨k1, k2, k3⟩ := rest_step G (obO (R.mem (t + d) i).M.x (R.lab i) (R.O (t + d) i))
        (R.pos (t + d) i, R.mem (t + d) i) h3
      rw [← e] at k1 k2 k3
      simp only at k1 k2 k3
      refine ⟨k1.trans h1, k2.trans h2, ?_, k3⟩
      show (R.mem (t + d + 1) i).M.ph = 3 ∨ (R.mem (t + d + 1) i).M.ph = 11
      rw [k2]; exact h3.1
    · have := R.hfro (t + d) i hf
      refine ⟨this.1.trans h1, by rw [← Nat.add_assoc, this.2]; exact h2, ?_⟩
      rw [← Nat.add_assoc, this.2]; exact h3

/-- **The agents that do not tour** never change after the choice. -/
theorem stat (h : Chart G N F φ) (hN : 1 ≤ N) (a : Fin k) (d : ℕ) :
    ((R.mem (3 * S0 N + d) a).M.ph ≤ 3 ↔ (R.mem (3 * S0 N) a).M.ph ≤ 3) ∧
      ((R.mem (3 * S0 N) a).M.ph ≤ 3 → R.pos (3 * S0 N + d) a = R.pos (3 * S0 N) a) := by
  by_cases hA : R.Al (3 * S0 N) a
  · obtain ⟨-, -, ⟨-, h3⟩ | ⟨-, h4, -, -⟩⟩ := R.at_S0 h hN hA
    · have hm := (R.mac hA).1
      have := R.rest_stay (t := 3 * S0 N) (i := a) ⟨Or.inl h3, by rw [hm]⟩ d
      rw [this.2.1]; exact ⟨Iff.rfl, fun _ => this.1⟩
    · have h4' : (R.mem (3 * S0 N) a).M.ph = 4 := h4
      have h5 : ∀ d, 4 ≤ (R.mem (3 * S0 N + d) a).M.ph := by
        intro d
        induction d with
        | zero => exact h4'.ge
        | succ d ih =>
          by_cases hf : R.fol (3 * S0 N + d) a
          · have e := R.hstep (3 * S0 N + d) a hf
            have := ph_mono G (obO (R.mem (3 * S0 N + d) a).M.x (R.lab a) (R.O (3 * S0 N + d) a))
              (R.pos (3 * S0 N + d) a, R.mem (3 * S0 N + d) a) ih
            rw [← e] at this; exact this
          · rw [← Nat.add_assoc, (R.hfro _ a hf).2]; exact ih
      have := h5 d
      exact ⟨by omega, fun h6 => by omega⟩
  · have := R.not_al hA d
    rw [this.2]; exact ⟨Iff.rfl, fun _ => this.1⟩

end TRun

end

section

open Classical

namespace TRun

variable {V : Type*} {G : NG V} {k : ℕ} (R : TRun G k) {N : ℕ} {F : Tab} {φ : V → ℕ × ℕ}

/-- The key of a node: one more than the smallest label of an agent that does not tour there. -/
noncomputable def ka (N : ℕ) (v : V) : ℕ := fk fun l => ∃ a, (R.mem (3 * S0 N) a).M.ph ≤ 3 ∧
  R.pos (3 * S0 N) a = v ∧ R.lab a = l

/-- The agent `i` tours. -/
def Tr (N : ℕ) (i : Fin k) : Prop := 4 ≤ (R.mem (3 * S0 N) i).M.ph

/-- A touring agent stays on tour. -/
theorem tr_ph (h : Chart G N F φ) (hN : 1 ≤ N) {i : Fin k} (hi : R.Tr N i) (d : ℕ) :
    4 ≤ (R.mem (3 * S0 N + d) i).M.ph := by
  have := (R.stat h hN i d).1
  unfold Tr at hi; omega

/-- The non-touring agents a touring agent sees are those that stood at its node at the choice. -/
theorem ob_stat (h : Chart G N F φ) (hN : 1 ≤ N) {i : Fin k} (hi : R.Tr N i) (s l : ℕ) :
    (∃ m ∈ R.O (3 * (S0 N + s)) i, m.1.M.ph ≤ 3 ∧ m.2 = l) ↔
      ∃ a, (R.mem (3 * S0 N) a).M.ph ≤ 3 ∧
        R.pos (3 * S0 N) a = R.pos (3 * (S0 N + s)) i ∧ R.lab a = l := by
  rw [R.mem_O (P := fun m => m.1.M.ph ≤ 3 ∧ m.2 = l), Nat.mul_add]
  constructor
  · rintro ⟨a, h1, h2, h3, h4⟩
    obtain ⟨h5, h6⟩ := R.stat h hN a (3 * s)
    exact ⟨a, h5.1 h3, (h6 (h5.1 h3)).symm.trans h2, h4⟩
  · rintro ⟨a, h1, h2, h3⟩
    obtain ⟨h5, h6⟩ := R.stat h hN a (3 * s)
    refine ⟨a, ?_, (h6 h1).trans h2, h5.2 h1, h3⟩
    rintro rfl; unfold Tr at hi; omega

/-- The key a touring agent reads is the key of its node. -/
theorem ob_key (h : Chart G N F φ) (hN : 1 ≤ N) {i : Fin k} (hi : R.Tr N i) (s : ℕ) :
    (R.ob (S0 N + s) i).key = R.ka N (R.sm (S0 N + s) i).1 := by
  show fk _ = fk _
  congr 1
  funext l
  exact propext (R.ob_stat h hN hi s l)

/-- Posts of the same corner coincide. -/
theorem post_inj (h : Chart G N F φ) (hN : 1 ≤ N) {i j : Fin k} (hi : R.Al (3 * S0 N) i)
    (hj : R.Al (3 * S0 N) j) (hi3 : ¬ R.Tr N i) (hj3 : ¬ R.Tr N j)
    (hp : R.pos (3 * S0 N) i = R.pos (3 * S0 N) j) : i = j := by
  by_contra hij
  have hpost : ∀ a, R.Al (3 * S0 N) a → ¬ R.Tr N a → (R.ob (TT N) a).mn := by
    intro a ha ht
    obtain ⟨-, -, ⟨h1, -⟩ | ⟨-, h2, -⟩⟩ := R.at_S0 h hN ha
    · exact h1
    · exact absurd (show 4 ≤ (R.mem (3 * S0 N) a).M.ph from h2.ge) ht
  have hTT : ∀ a, R.Al (3 * S0 N) a → (R.mem (3 * TT N) a).M.ph = 2 ∧
      (R.mem (3 * TT N) a).M.x = TT N ∧ R.pos (3 * S0 N) a = R.pos (3 * TT N) a := by
    intro a ha
    have h1 := R.at_TT h hN (i := a) fun t' ht' => ha t' (by unfold S0; omega)
    exact ⟨h1.2.1, h1.2.2.2, (R.at_S0 h hN ha).1⟩
  obtain ⟨i1, i2, i3⟩ := hTT i hi
  obtain ⟨j1, j2, j3⟩ := hTT j hj
  have key : ∀ a b, a ≠ b → (R.ob (TT N) a).mn → R.pos (3 * TT N) b = R.pos (3 * TT N) a →
      (R.mem (3 * TT N) b).M.ph = 2 → (R.mem (3 * TT N) b).M.x = (R.mem (3 * TT N) a).M.x →
      R.lab a < R.lab b := by
    intro a b hab hm hpp h2 hx
    refine hm (R.mem (3 * TT N) b, R.lab b) ?_ ⟨h2, hx⟩
    rw [R.hO]
    exact Multiset.mem_map.2 ⟨b, by simp [hab.symm, hpp], rfl⟩
  have e : R.pos (3 * TT N) i = R.pos (3 * TT N) j := by rw [← i3, ← j3, hp]
  have l1 := key i j hij (hpost i hi hi3) e.symm j1 (by rw [i2, j2])
  have l2 := key j i (Ne.symm hij) (hpost j hj hj3) e i1 (by rw [i2, j2])
  omega

/-- Where an agent tours, some agent stays. -/
theorem stays (h : Chart G N F φ) (hN : 1 ≤ N) {i : Fin k} (hi : R.Al (3 * S0 N) i) :
    R.ka N (R.pos (3 * S0 N) i) ≠ 0 := by
  have hi' : R.Al (3 * TT N) i := fun t' ht' => hi t' (by unfold S0; omega)
  obtain ⟨-, i1, -, i2⟩ := R.at_TT h hN hi'
  have i3 := (R.at_S0 h hN hi).1
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun a =>
    R.pos (3 * TT N) a = R.pos (3 * TT N) i ∧ (R.mem (3 * TT N) a).M.ph = 2 ∧
      (R.mem (3 * TT N) a).M.x = TT N) R.lab ⟨i, by simp; exact ⟨i1, i2⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hmin
  obtain ⟨a1, a2, a3⟩ := ha
  have hgoal : (R.mem (3 * S0 N) a).M.ph ≤ 3 ∧ R.pos (3 * S0 N) a = R.pos (3 * TT N) a := by
    by_cases hf : R.fol (3 * TT N) a
    · have hA : R.Al (3 * TT N) a := fun t' ht' => R.fol_le hf ht'.le
      have hm := (R.mac hA).1
      have hN' : (R.mem (3 * TT N) a).M.N = N := (R.at_TT h hN hA).2.2.1
      have hmn : (obO (R.mem (3 * TT N) a).M.x (R.lab a) (R.O (3 * TT N) a)).mn := by
        intro m hm hph
        rw [R.hO] at hm
        obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hm
        simp only [Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        have h1 := hmin b ⟨hb.2.trans a1, hph.1, hph.2.trans a3⟩
        have h2 : R.lab a ≠ R.lab b := fun e => hb.1 (R.hlab e).symm
        show R.lab a < R.lab b
        omega
      have e := R.hstep (3 * TT N) a hf
      have hs : mus G (obO (R.mem (3 * TT N) a).M.x (R.lab a) (R.O (3 * TT N) a))
          (R.pos (3 * TT N) a, R.mem (3 * TT N) a) =
          (R.pos (3 * TT N) a, ⟨{ (R.mem (3 * TT N) a).M with ph := 3 }, 1, 0, 0⟩) := by
        have h5 : ¬ (R.mem (3 * TT N) a).M.x < TT (R.mem (3 * TT N) a).M.N := by
          rw [hN', a3]; omega
        have h6 : (R.mem (3 * TT N) a).mi = 0 := by rw [hm]
        simp only [mus, mu, h6, ite_true, rule, a2, h5, ite_false, hmn]
      rw [hs] at e
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only at e1 e2
      have := R.rest_stay (t := 3 * TT N + 1) (i := a) (by rw [e2]; exact ⟨Or.inl rfl, rfl⟩) 2
      rw [show 3 * S0 N = 3 * TT N + 1 + 2 by unfold S0; omega]
      refine ⟨?_, this.1.trans e1⟩
      rw [this.2.1, e2]
    · have := R.frozen hf 3
      rw [show 3 * S0 N = 3 * TT N + 3 by unfold S0; omega, this.1, this.2]
      exact ⟨by omega, rfl⟩
  exact fk_ne (l := R.lab a) ⟨a, hgoal.1, hgoal.2.trans (a1.trans i3.symm), rfl⟩

/-- The rank an agent reads: the touring agents at its node with a smaller label. -/
theorem rk_eq (s : ℕ) (i : Fin k) : (R.ob s i).rk = (Finset.univ.filter fun a =>
    (a ≠ i ∧ R.pos (3 * s) a = R.pos (3 * s) i) ∧
      (4 ≤ (R.mem (3 * s) a).M.ph ∧ R.lab a < R.lab i)).card := by
  show (Multiset.filter _ (R.O (3 * s) i)).card = _
  rw [R.hO, Multiset.filter_map, Multiset.card_map]
  have := Finset.filter_filter (fun a => a ≠ i ∧ R.pos (3 * s) a = R.pos (3 * s) i)
    (fun a => 4 ≤ (R.mem (3 * s) a).M.ph ∧ R.lab a < R.lab i) Finset.univ
  rw [← this]; rfl

/-- The free places are at least as many as the agents on tour. -/
theorem free_card {χ : V → ℕ × ℕ} (hk : k ≤ (N + 1) ^ 2) {c0 c1 c2 c3 : V}
    (h0 : χ c0 = (0, 0)) (h1 : χ c1 = (N, 0)) (h2 : χ c2 = (N, N)) (h3 : χ c3 = (0, N)) :
    (Finset.univ.filter fun a => R.Tr N a).card ≤
      (Fr N (R.ka N c0) (R.ka N c1) (R.ka N c2) (R.ka N c3)).card := by
  set S := Finset.univ.filter fun a => ¬ R.Tr N a with hS
  set I := S.image fun a => χ (R.pos (3 * S0 N) a) with hI
  set B := Finset.range (N + 1) ×ˢ Finset.range (N + 1) with hB
  have hocc : ∀ v, R.ka N v ≠ 0 → χ v ∈ I := by
    intro v hv
    obtain ⟨a, ha, hav, -⟩ := fk_pos hv
    rw [hI, Finset.mem_image]
    refine ⟨a, ?_, by rw [hav]⟩
    rw [hS, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun h => by unfold Tr at h; omega⟩
  have hsub : B \ I ⊆ Fr N (R.ka N c0) (R.ka N c1) (R.ka N c2) (R.ka N c3) := by
    intro p hp
    rw [Finset.mem_sdiff] at hp
    unfold Fr
    rw [Finset.mem_filter]
    refine ⟨hp.1, ?_⟩
    rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact hp.2 (h0 ▸ hocc _ h)
    · exact hp.2 (h1 ▸ hocc _ h)
    · exact hp.2 (h2 ▸ hocc _ h)
    · exact hp.2 (h3 ▸ hocc _ h)
  have c1' := Finset.card_le_card hsub
  have c2' := Finset.le_card_sdiff I B
  have c3' : I.card ≤ S.card := Finset.card_image_le
  have c4' : (Finset.univ.filter fun a => R.Tr N a).card + S.card = k := by
    rw [hS, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have c5' : B.card = (N + 1) ^ 2 := by
    rw [hB, Finset.card_product, Finset.card_range, sq]
  omega

/-- A free place is a place of the grid that is not a corner in use. -/
theorem fr_mem {N a b c d : ℕ} {p : ℕ × ℕ} (h : p ∈ Fr N a b c d) :
    p.1 ≤ N ∧ p.2 ≤ N ∧ ¬ Occ N a b c d p := by
  unfold Fr at h
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at h
  exact ⟨by omega, by omega, h.2⟩

/-- The number of rounds. -/
noncomputable def TF (N : ℕ) : ℕ := 3 * (S0 N + WW N + 1 + UU N)

/-- **The agents that never crash end on pairwise distinct nodes and stay there.** -/
theorem disperses (h : Chart G N F φ) (hN : 1 ≤ N) (hk : k ≤ (N + 1) ^ 2) :
    (∀ i j, (∀ t, R.fol t i) → (∀ t, R.fol t j) → i ≠ j → R.pos (TF N) i ≠ R.pos (TF N) j) ∧
      ∀ i, (∀ t, R.fol t i) → ∀ t, TF N ≤ t → R.pos t i = R.pos (TF N) i := by
  have hAl : ∀ i, (∀ t, R.fol t i) → ∀ t, R.Al t i := fun i hi t t' _ => hi t'
  -- the posts
  have hpost : ∀ i, (∀ t, R.fol t i) → ¬ R.Tr N i →
      ∀ t, 3 * S0 N ≤ t → R.pos t i = R.pos (3 * S0 N) i := by
    intro i hi ht t hle
    obtain ⟨d, rfl⟩ : ∃ d, t = 3 * S0 N + d := ⟨t - 3 * S0 N, by omega⟩
    exact (R.stat h hN i d).2 (by unfold Tr at ht; omega)
  have hT0 : 3 * S0 N ≤ TF N := by unfold TF; omega
  -- the agents on tour
  have htour : (∃ i, (∀ t, R.fol t i) ∧ R.Tr N i) → ∃ (χ : V → ℕ × ℕ) (Q : Finset (ℕ × ℕ))
      (rk : Fin k → ℕ), Function.Injective χ ∧
      (∀ v, G.deg v = 2 → R.ka N v ≠ 0 → χ v ∉ Q) ∧
      (∀ i, (∀ t, R.fol t i) → R.Tr N i → rk i < Q.card ∧
        χ (R.pos (TF N) i) = Q.toList.getD (rk i) (0, 0) ∧
        ∀ t, TF N ≤ t → R.pos t i = R.pos (TF N) i) ∧
      ∀ i j, (∀ t, R.fol t i) → (∀ t, R.fol t j) → R.Tr N i → R.Tr N j → rk i = rk j → i = j := by
    rintro ⟨i0, hi0, ht0⟩
    have hdeg : ∀ i, (∀ t, R.fol t i) → G.deg (R.sm (S0 N) i).1 = 2 := by
      intro i hi
      rw [(R.at_S0 h hN (hAl i hi _)).1]
      exact (R.at_TT h hN (hAl i hi _)).1
    have hexm : ∃ m, ∃ c, G.deg c = 2 ∧ R.ka N c ≠ 0 ∧ R.ka N c = m :=
      ⟨_, _, hdeg i0 hi0, R.stays h hN (hAl i0 hi0 _), rfl⟩
    obtain ⟨c, hc, hc0, hcm⟩ := Nat.find_spec hexm
    have hmin : ∀ v, G.deg v = 2 → R.ka N v ≠ 0 → R.ka N c ≤ R.ka N v := by
      intro v hv hv0
      rw [hcm]; exact Nat.find_min' hexm ⟨v, hv, hv0, rfl⟩
    obtain ⟨χ, hχ, hB⟩ := corner_chart h hN hc
    obtain ⟨c0, p0⟩ := hχ.surj 0 0 (by omega) (by omega)
    obtain ⟨c1, p1⟩ := hχ.surj N 0 le_rfl (by omega)
    obtain ⟨c2, p2⟩ := hχ.surj N N le_rfl le_rfl
    obtain ⟨c3, p3⟩ := hχ.surj 0 N (by omega) le_rfl
    set Q := Fr N (R.ka N c0) (R.ka N c1) (R.ka N c2) (R.ka N c3) with hQ
    obtain ⟨a0, ha0, hac, hal⟩ := fk_pos hc0
    have hrun : ∀ i, (∀ t, R.fol t i) → Run G (fun s => R.ob s i) (fun s => R.sm s i) :=
      fun i hi s => (R.mac (hAl i hi (3 * (s + 1)))).2 s (by omega)
    have hlm : ∀ i, R.Tr N i → ∀ s, (R.ob (S0 N + s) i).lm (R.ka N c - 1) ↔
        (R.sm (S0 N + s) i).1 = c := by
      intro i hi s
      refine (R.ob_stat h hN hi s _).trans ?_
      constructor
      · rintro ⟨a, h1, h2, h3⟩
        have : a = a0 := R.hlab (h3.trans hal.symm)
        rw [this, hac] at h2; exact h2.symm
      · intro h1
        exact ⟨a0, ha0, hac.trans h1.symm, hal⟩
    -- the tour of each agent
    have hW : ∀ i, (∀ t, R.fol t i) → R.Tr N i → ∃ M : Rg, R.sm (S0 N + WW N + 1) i = (c, M) ∧
        M.ph = 7 ∧ M.x = 0 ∧ M.q = 1 ∧ M.j = 0 ∧ M.N = N ∧ M.ky = R.ka N c - 1 ∧
        (R.sm (S0 N + WW N) i).1 = c ∧
        tgt M = Q.toList.getD (R.ob (S0 N + WW N) i).rk (0, 0) := by
      intro i hi ht
      obtain ⟨-, h1, ⟨-, h2⟩ | ⟨-, h2, h3, h4⟩⟩ := R.at_S0 h hN (hAl i hi _)
      · exact absurd (show (R.mem (3 * S0 N) i).M.ph = 3 from h2) (by unfold Tr at ht; omega)
      obtain ⟨M, e, m1, m2, m3, m4, m5, m6, m7, m8, -, d0, d1, d2, d3, q0, q1, q2, q3,
        k0, k1, k2, k3⟩ := tour h hN (hrun i hi) (s := S0 N) h2 h3 h4 h1 (hdeg i hi)
          (R.ob_key h hN ht) hc hmin hc0 (hlm i ht) hχ hB
      refine ⟨M, e, m1, m2, m3, m4, m5, m6, m8, ?_⟩
      obtain rfl := hχ.inj (q0.trans p0.symm)
      obtain rfl := hχ.inj (q1.trans p1.symm)
      obtain rfl := hχ.inj (q2.trans p2.symm)
      obtain rfl := hχ.inj (q3.trans p3.symm)
      unfold tgt
      rw [k0, k1, k2, k3, m5, m7]
    refine ⟨χ, Q, fun i => (R.ob (S0 N + WW N) i).rk, hχ.inj, ?_, ?_, ?_⟩
    · intro v hv hv0 hmem
      refine (fr_mem hmem).2.2 ?_
      rcases (corner_iff hχ hN).1 hv with e | e | e | e
      · obtain rfl := hχ.inj (e.trans p0.symm); exact Or.inl ⟨e, hv0⟩
      · obtain rfl := hχ.inj (e.trans p1.symm); exact Or.inr (Or.inl ⟨e, hv0⟩)
      · obtain rfl := hχ.inj (e.trans p2.symm); exact Or.inr (Or.inr (Or.inl ⟨e, hv0⟩))
      · obtain rfl := hχ.inj (e.trans p3.symm); exact Or.inr (Or.inr (Or.inr ⟨e, hv0⟩))
    · intro i hi ht
      obtain ⟨M, e, m1, m2, m3, m4, m5, m6, m8, m9⟩ := hW i hi ht
      have hrk : (R.ob (S0 N + WW N) i).rk < Q.card := by
        refine lt_of_lt_of_le ?_ (R.free_card hk p0 p1 p2 p3)
        rw [R.rk_eq]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨i, by simp [ht], by simp⟩
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          have := (R.stat h hN a (3 * WW N)).1
          rw [← Nat.mul_add] at this
          unfold Tr; omega
      have hmem : tgt M ∈ Q := by
        rw [m9, List.getD_eq_getElem _ _ (by rw [Finset.length_toList]; exact hrk)]
        exact Finset.mem_toList.1 (List.getElem_mem _)
      have hbox := fr_mem hmem
      have hend := to_target hχ hN (hrun i hi) (s := S0 N + WW N + 1) hB e m1 m2 m3 m5 m4
        hbox.1 hbox.2.1 (fun d => by
          rw [m6, show S0 N + WW N + 1 + d = S0 N + (WW N + 1 + d) by omega]
          exact hlm i ht _) (UU N) le_rfl
      refine ⟨hrk, hend.1.trans m9, ?_⟩
      intro t hle
      obtain ⟨d, rfl⟩ : ∃ d, t = TF N + d := ⟨t - TF N, by omega⟩
      refine (R.rest_stay (t := TF N) (i := i) ⟨Or.inr hend.2, ?_⟩ d).1
      have := (R.mac (hAl i hi (3 * (S0 N + WW N + 1 + UU N)))).1
      show (R.mem (3 * (S0 N + WW N + 1 + UU N)) i).act = 0
      rw [this]
    · intro i j hi hj hti htj hij
      obtain ⟨-, -, -, -, -, -, -, -, hci, -⟩ := hW i hi hti
      obtain ⟨-, -, -, -, -, -, -, -, hcj, -⟩ := hW j hj htj
      have hci' : R.pos (3 * (S0 N + WW N)) i = c := hci
      have hcj' : R.pos (3 * (S0 N + WW N)) j = c := hcj
      have hph : ∀ a, R.Tr N a → 4 ≤ (R.mem (3 * (S0 N + WW N)) a).M.ph := fun a ha => by
        rw [Nat.mul_add]; exact R.tr_ph h hN ha _
      have key : ∀ a b, R.pos (3 * (S0 N + WW N)) a = c → R.pos (3 * (S0 N + WW N)) b = c →
          R.Tr N a → R.lab a < R.lab b →
          (R.ob (S0 N + WW N) a).rk < (R.ob (S0 N + WW N) b).rk := by
        intro a b ha hb hta hlt
        rw [R.rk_eq, R.rk_eq]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨a, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨fun e => by rw [e] at hlt; omega, ha.trans hb.symm⟩, hph a hta, hlt⟩
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          refine ⟨⟨fun e => ?_, hx.1.2.trans (ha.trans hb.symm)⟩, hx.2.1, by omega⟩
          rw [e] at hx; omega
      rcases Nat.lt_trichotomy (R.lab i) (R.lab j) with hl | hl | hl
      · have := key i j hci' hcj' hti hl; simp only at hij; omega
      · exact R.hlab hl
      · have := key j i hcj' hci' htj hl; simp only at hij; omega
  constructor
  · intro i j hi hj hij he
    by_cases hti : R.Tr N i
    · obtain ⟨χ, Q, rk, hinj, hocc, hall, hrk⟩ := htour ⟨i, hi, hti⟩
      obtain ⟨i1, i2, -⟩ := hall i hi hti
      have imem : Q.toList.getD (rk i) (0, 0) ∈ Q := by
        rw [List.getD_eq_getElem _ _ (by rw [Finset.length_toList]; exact i1)]
        exact Finset.mem_toList.1 (List.getElem_mem _)
      by_cases htj : R.Tr N j
      · obtain ⟨j1, j2, -⟩ := hall j hj htj
        rw [he, j2, List.getD_eq_getElem _ _ (by rw [Finset.length_toList]; exact j1),
          List.getD_eq_getElem _ _ (by rw [Finset.length_toList]; exact i1)] at i2
        exact hij (hrk i j hi hj hti htj
          ((Q.nodup_toList.getElem_inj_iff).1 i2).symm)
      · rw [he, hpost j hj htj _ hT0] at i2
        refine hocc _ ?_ (R.stays h hN (hAl j hj _)) (i2 ▸ imem)
        have := (R.at_S0 h hN (hAl j hj _)).1
        show G.deg (R.sm (S0 N) j).1 = 2
        rw [this]; exact (R.at_TT h hN (hAl j hj _)).1
    · by_cases htj : R.Tr N j
      · obtain ⟨χ, Q, rk, hinj, hocc, hall, hrk⟩ := htour ⟨j, hj, htj⟩
        obtain ⟨j1, j2, -⟩ := hall j hj htj
        have jmem : Q.toList.getD (rk j) (0, 0) ∈ Q := by
          rw [List.getD_eq_getElem _ _ (by rw [Finset.length_toList]; exact j1)]
          exact Finset.mem_toList.1 (List.getElem_mem _)
        rw [← he, hpost i hi hti _ hT0] at j2
        refine hocc _ ?_ (R.stays h hN (hAl i hi _)) (j2 ▸ jmem)
        have := (R.at_S0 h hN (hAl i hi _)).1
        show G.deg (R.sm (S0 N) i).1 = 2
        rw [this]; exact (R.at_TT h hN (hAl i hi _)).1
      · rw [hpost i hi hti _ hT0, hpost j hj htj _ hT0] at he
        exact hij (R.post_inj h hN (hAl i hi _) (hAl j hj _) hti htj he)
  · intro i hi t ht
    by_cases hti : R.Tr N i
    · obtain ⟨χ, Q, rk, -, -, hall, -⟩ := htour ⟨i, hi, hti⟩
      exact (hall i hi hti).2.2 t ht
    · rw [hpost i hi hti _ hT0, hpost i hi hti _ (hT0.trans ht)]

end TRun

end

section

/-! ## The size of the memory -/

/-- The code of a list of numbers. -/
def enc : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.pair a (enc l)

/-- The code of a list of numbers of `e` bits has `e · 2 ^ length` bits. -/
theorem enc_lt {e Q : ℕ} (hQ : Q < 2 ^ e) : ∀ l : List ℕ, (∀ a ∈ l, a ≤ Q) →
    enc l < 2 ^ (e * 2 ^ l.length)
  | [], _ => by simp [enc]
  | a :: l, h => by
    have ih := enc_lt hQ l fun b hb => h b (List.mem_cons_of_mem _ hb)
    have ha : a < 2 ^ (e * 2 ^ l.length) :=
      lt_of_le_of_lt (h a List.mem_cons_self) (hQ.trans_le
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ (by positivity))))
    have h1 := Nat.pair_lt_max_add_one_sq a (enc l)
    have h2 : max a (enc l) + 1 ≤ 2 ^ (e * 2 ^ l.length) := by
      have := max_lt ha ih; omega
    have h3 := Nat.pow_le_pow_left h2 2
    have h4 : (2 ^ (e * 2 ^ l.length)) ^ 2 = 2 ^ (e * 2 ^ (a :: l).length) := by
      rw [← pow_mul, List.length_cons, pow_succ, Nat.mul_assoc]
    rw [← h4]
    exact h1.trans_le h3

/-- The memory as a list of numbers. -/
def Wd.toList (w : Wd) : List ℕ := [w.M.ph, w.M.x, w.M.N, w.M.c, w.M.fl, w.M.ky, w.M.rk, w.M.j,
  w.M.q, w.M.k0, w.M.k1, w.M.k2, w.M.k3, w.mi, w.act, w.oq]

/-- The register that holds the memory. -/
def Wd.code (w : Wd) : ℕ := enc w.toList

/-- The `i`-th number of a code. -/
def nth : ℕ → ℕ → ℕ
  | 0, c => (Nat.unpair c).1
  | i + 1, c => nth i (Nat.unpair c).2

/-- The memory a register holds. -/
def wdOf (c : ℕ) : Wd :=
  ⟨⟨nth 0 c, nth 1 c, nth 2 c, nth 3 c, nth 4 c, nth 5 c, nth 6 c, nth 7 c, nth 8 c, nth 9 c,
    nth 10 c, nth 11 c, nth 12 c⟩, nth 13 c, nth 14 c, nth 15 c⟩

/-- Decoding a code gives the memory back. -/
theorem wdOf_code (w : Wd) : wdOf w.code = w := by
  simp [wdOf, Wd.code, Wd.toList, enc, nth, Nat.unpair_pair]

/-- The bound on the counters. -/
noncomputable def XX (N : ℕ) : ℕ := TT N + HH N + 6 * N

/-- The registers are bounded (the entry port apart). -/
structure FB (N k : ℕ) (M : Rg) : Prop where
  ph : M.ph ≤ 11
  x : M.x ≤ XX N
  nn : M.N ≤ N
  c : M.c ≤ XX N
  fl : M.fl ≤ 1
  ky : M.ky ≤ k
  rk : M.rk ≤ k
  j : M.j ≤ nT
  k0 : M.k0 ≤ k
  k1 : M.k1 ≤ k
  k2 : M.k2 ≤ k
  k3 : M.k3 ≤ k

/-- The bounds do not concern the entry port. -/
theorem FB.q {N k : ℕ} {M : Rg} (h : FB N k M) (q : ℕ) : FB N k { M with q := q } :=
  ⟨h.ph, h.x, h.nn, h.c, h.fl, h.ky, h.rk, h.j, h.k0, h.k1, h.k2, h.k3⟩

/-- The invariant of the registers once the side is known. -/
structure B2 (N k : ℕ) (M : Rg) : Prop extends FB N k M where
  two : 2 ≤ M.ph
  side : M.N = N
  cx : M.ph = 5 ∨ M.ph = 9 → M.c ≤ M.x ∧ M.x ≤ HH N
  j7 : M.ph = 7 ∨ M.ph = 8 ∨ M.ph = 9 → M.j < nT

/-- The invariant does not concern the entry port. -/
theorem B2.q {N k : ℕ} {M : Rg} (h : B2 N k M) (q : ℕ) : B2 N k { M with q := q } :=
  ⟨h.toFB.q q, h.two, h.side, h.cx, h.j7⟩

/-- The target is a place of the grid. -/
theorem tgt_le (M : Rg) : (tgt M).1 ≤ M.N ∧ (tgt M).2 ≤ M.N := by
  unfold tgt
  rw [List.getD_eq_getElem?_getD]
  rcases h : (Fr M.N M.k0 M.k1 M.k2 M.k3).toList[M.rk]? with _ | p
  · simp
  · have := TRun.fr_mem (Finset.mem_toList.1 (List.mem_of_getElem? h))
    exact ⟨this.1, this.2.1⟩

/-- The place on the lap is at most `4 N`. -/
theorem dl_le {N : ℕ} {t : ℕ × ℕ} (h : t.1 ≤ N ∧ t.2 ≤ N) : dl N t ≤ 4 * N := by
  unfold dl; split_ifs <;> omega

/-- A step of a lap keeps the invariant. -/
theorem rcd_B2 {N k : ℕ} {M : Rg} {o : ℕ} (h : B2 N k M) (ho : o ≤ k) (hp : M.ph = 4 ∨ M.ph = 6)
    (hx : M.x + 1 ≤ XX N) : B2 N k { rcd M o with x := M.x + 1 } := by
  have h' := h.toFB
  have h2 := h.side
  unfold rcd
  split_ifs <;>
    exact ⟨⟨h'.ph, hx, h'.nn, h'.c, h'.fl, h'.ky, h'.rk, h'.j, by first | exact ho | exact h'.k0,
      by first | exact ho | exact h'.k1, by first | exact ho | exact h'.k2,
      by first | exact ho | exact h'.k3⟩, h.two, h2,
      fun hh => by simp only at hh; omega, fun hh => by simp only at hh; omega⟩

/-- A step of the way home keeps the invariant. -/
theorem hstep_B2 {N k d r : ℕ} {M : Rg} {o : Ob} (h : B2 N k M) (hp : M.ph = 5 ∨ M.ph = 9)
    (hx : M.x < HH N) : B2 N k (hstep d r M o).1 := by
  have h' := h.toFB
  have hc := (h.cx hp).1
  have hX : HH N ≤ XX N := by unfold XX; omega
  unfold hstep
  split_ifs
  · exact ⟨⟨h'.ph, by show M.x + 1 ≤ _; omega, h'.nn, h'.c, h'.fl, h'.ky, h'.rk, h'.j, h'.k0, h'.k1,
      h'.k2, h'.k3⟩, h.two, h.side, fun _ => ⟨by show M.c ≤ M.x + 1; omega, hx⟩, h.j7⟩
  · exact ⟨⟨h'.ph, by show M.x + 1 ≤ _; omega, h'.nn, h'.c, h'.fl, h'.ky, h'.rk, h'.j, h'.k0, h'.k1,
      h'.k2, h'.k3⟩, h.two, h.side, fun _ => ⟨by show M.c ≤ M.x + 1; omega, hx⟩, h.j7⟩
  · exact ⟨⟨h'.ph, by show M.x + 1 ≤ _; omega, h'.nn, by show M.c + 1 ≤ _; omega, h'.fl, h'.ky,
      h'.rk, h'.j, h'.k0, h'.k1, h'.k2, h'.k3⟩, h.two, h.side,
      fun _ => ⟨by show M.c + 1 ≤ M.x + 1; omega, hx⟩, h.j7⟩

/-- The smaller key is bounded like the two keys. -/
theorem mk2_le {a b k : ℕ} (ha : a ≤ k) (hb : b ≤ k) : mk2 a b ≤ k := by
  unfold mk2; split_ifs <;> omega

/-- The rule keeps the invariant. -/
theorem rule_B2 {N k d r : ℕ} {M : Rg} {o : Ob} (h : B2 N k M) (ho : o.key ≤ k) (hr : o.rk ≤ k) :
    B2 N k (rule d r M o).1 := by
  have h' := h.toFB
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12⟩ := id h'
  have hs := h.side
  have h2 := h.two
  have ht := tgt_le M
  have hdl := dl_le ht
  have hnT := nT_pos
  have hj := h.j7
  have X1 : TT N ≤ XX N := by unfold XX; omega
  have X2 : 4 * N + 1 ≤ XX N := by unfold XX TT; omega
  have X3 : 2 * N ≤ XX N := by omega
  rw [hs] at ht hdl
  have hky : mk2 (mk2 M.k0 M.k1) (mk2 M.k2 M.k3) - 1 ≤ k := by
    have := mk2_le (mk2_le p9 p10) (mk2_le p11 p12); omega
  obtain ⟨ph, x, N', c, fl, ky, rk, j, q, k0, k1, k2, k3⟩ := M
  simp only at p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 hs h2 ht hdl hky hj
  subst hs
  interval_cases ph
  · simp only [rule]
    split_ifs <;> refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
      simp only <;> omega
  · exact h
  · simp only [rule]
    split_ifs with h1
    · exact rcd_B2 h ho (Or.inl rfl) (by simp only; omega)
    · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
        simp only <;> omega
  · simp only [rule]
    split_ifs with h1
    · exact hstep_B2 h (Or.inl rfl) h1
    · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
        simp only <;> omega
  · simp only [rule]
    split_ifs with h1
    · exact rcd_B2 h ho (Or.inr rfl) (by simp only; omega)
    · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
        simp only <;> omega
  · simp only [rule]
    split_ifs <;> refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
      simp only <;> omega
  · simp only [rule, tstep]
    split_ifs <;> refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
      simp only <;> omega
  · simp only [rule]
    split_ifs with h1
    · exact hstep_B2 h (Or.inr rfl) h1
    all_goals
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
        simp only <;> omega
  · simp only [rule, tstep]
    split_ifs <;> refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
      simp only <;> omega
  · exact h

variable {V : Type*} {G : NG V} {N : ℕ} {F : Tab} {φ : V → ℕ × ℕ}

/-- An action changes no register besides the entry port. -/
theorem exec_M (v : V) (r : Rg × Ac) : ∃ q, (exec G v r).2 = { r.1 with q := q } := by
  obtain ⟨M, _ | p | b⟩ := r
  · exact ⟨M.q, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- A stage keeps the invariant. -/
theorem mstep_B2 {k : ℕ} {s : V × Rg} {o : Ob} (h : B2 N k s.2) (ho : o.key ≤ k) (hr : o.rk ≤ k) :
    B2 N k (mstep G o s).2 := by
  obtain ⟨q, hq⟩ := exec_M (G := G) s.1 (rule (G.deg s.1) (G.rv s.1 s.2.q) s.2 o)
  unfold mstep
  rw [hq]
  exact (rule_B2 h ho hr).q q

/-- The registers of phase A. -/
theorem phA_form {E : ℕ → Ob} {st : ℕ → V × Rg} (hr : Run G E st) (h0 : (st 0).2 = Rg0) {s : ℕ}
    (h : InA st s) : (∃ p c q, (st s).2 = { Rg0 with ph := p, x := s, c := c, q := q } ∧ c ≤ s ∧
      p ≤ 1) ∧ ∃ p c n q, (st (s + 1)).2 =
        { Rg0 with ph := p, x := s + 1, N := n, c := c, q := q } ∧ c ≤ s + 1 ∧ p ≤ 2 := by
  have main : ∀ s, (∃ p c q, (st s).2 = { Rg0 with ph := p, x := s, c := c, q := q } ∧ c ≤ s ∧
      p ≤ 1) → ∃ p c n q, (st (s + 1)).2 =
        { Rg0 with ph := p, x := s + 1, N := n, c := c, q := q } ∧ c ≤ s + 1 ∧ p ≤ 2 ∧
          (p ≤ 1 → n = 0) := by
    rintro s ⟨p, c, q, e, hc, hp⟩
    obtain ⟨q', hq'⟩ := exec_M (G := G) (st s).1
      (rule (G.deg (st s).1) (G.rv (st s).1 (st s).2.q) (st s).2 (E s))
    rw [hr s]
    unfold mstep
    rw [hq', e]
    interval_cases p
    · by_cases d4 : G.deg (st s).1 = 4
      · exact ⟨0, c, 0, q', by simp [rule, d4, Rg0], by omega, by omega, fun _ => rfl⟩
      by_cases d3 : G.deg (st s).1 = 3
      · exact ⟨0, c, 0, q', by simp [rule, d3, Rg0], by omega, by omega, fun _ => rfl⟩
      by_cases d2 : G.deg (st s).1 = 2
      · exact ⟨1, 1, 0, q', by simp [rule, d2, Rg0], by omega, by omega, fun _ => rfl⟩
      · exact ⟨2, c, 0, q', by simp [rule, d2, d3, d4, Rg0], by omega, by omega, fun _ => rfl⟩
    · by_cases d2 : G.deg (st s).1 = 2
      · exact ⟨2, c, c, q', by simp [rule, d2, Rg0], by omega, by omega, fun h => by omega⟩
      · exact ⟨1, c + 1, 0, q', by simp [rule, d2, Rg0], by omega, by omega, fun _ => rfl⟩
  have first : ∀ s, InA st s → ∃ p c q, (st s).2 = { Rg0 with ph := p, x := s, c := c, q := q } ∧
      c ≤ s ∧ p ≤ 1 := by
    intro s
    induction s with
    | zero => intro _; exact ⟨0, 0, 0, by rw [h0]; rfl, le_rfl, by omega⟩
    | succ s ih =>
      intro hA
      obtain ⟨p, c, n, q, e, h1, h2, h3⟩ := main s (ih fun s' hs' => hA s' (by omega))
      have h4 := hA (s + 1) le_rfl
      rw [e] at h4
      have h5 := h3 h4
      subst h5
      exact ⟨p, c, q, e, h1, h4⟩
  refine ⟨first s h, ?_⟩
  obtain ⟨p, c, n, q, e, h1, h2, -⟩ := main s (first s h)
  exact ⟨p, c, n, q, e, h1, h2⟩

/-- Phase A for every side, the one-node grid included. -/
theorem phaseA' (h : Chart G N F φ) {E : ℕ → Ob} {st : ℕ → V × Rg} (hr : Run G E st)
    (h0 : (st 0).2 = Rg0) : ∃ s1, 0 < s1 ∧ s1 ≤ TT N ∧ (st s1).2.ph = 2 ∧ (st s1).2.N = N ∧
      InA st (s1 - 1) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hd : G.deg (st 0).1 = 0 := by rw [h.deg_eq]; have := h.le (st 0).1; split_ifs <;> omega
    refine ⟨1, by omega, by unfold TT; omega, ?_, ?_, ?_⟩
    · rw [hr 0]; simp [mstep, rule, h0, Rg0, hd, exec]
    · rw [hr 0]; simp [mstep, rule, h0, Rg0, hd, exec]
    · intro s' hs'
      obtain rfl : s' = 0 := by omega
      rw [h0]; simp [Rg0]
  · obtain ⟨s1, h1, h2, -, h3, h4, h5⟩ := phaseA h hN hr h0
    exact ⟨s1, h1, by unfold TT; omega, h3, h4, h5⟩

/-- **The registers of a run are bounded.** -/
theorem run_FB (h : Chart G N F φ) {k : ℕ} {E : ℕ → Ob} {st : ℕ → V × Rg} (hr : Run G E st)
    (h0 : (st 0).2 = Rg0) (hE : ∀ s, (E s).key ≤ k ∧ (E s).rk ≤ k) (s : ℕ) : FB N k (st s).2 := by
  obtain ⟨s1, h1, h2, h3, h4, h5⟩ := phaseA' h hr h0
  have X1 : TT N ≤ XX N := by unfold XX; omega
  rcases Nat.lt_or_ge s s1 with hs | hs
  · obtain ⟨⟨p, c, q, e, hc, hp⟩, -⟩ := phA_form hr h0 (s := s) fun s' hs' => h5 s' (by omega)
    rw [e]
    constructor <;> simp only [Rg0] <;> omega
  · have hb : B2 N k (st s1).2 := by
      obtain ⟨s2, rfl⟩ : ∃ s2, s1 = s2 + 1 := ⟨s1 - 1, by omega⟩
      obtain ⟨-, p, c, n, q, e, hc, hp⟩ := phA_form hr h0 (s := s2) h5
      rw [e] at h3 h4 ⊢
      simp only at h3 h4
      subst h3; subst h4
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
        simp only [Rg0] <;> omega
    obtain ⟨d, rfl⟩ : ∃ d, s = s1 + d := ⟨s - s1, by omega⟩
    clear hs
    have : B2 N k (st (s1 + d)).2 := by
      induction d with
      | zero => exact hb
      | succ d ih => rw [← Nat.add_assoc, hr (s1 + d)]; exact mstep_B2 ih (hE _).1 (hE _).2
    exact this.toFB

end

section

open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Graphs.GridPortGraph
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology

/-! ## The small fields of the memory -/

/-- The ports of a register are below four. -/
theorem rule_q {d r : ℕ} {M : Rg} {o : Ob} (h : M.q ≤ 3) :
    (rule d r M o).1.q ≤ 3 ∧ ∀ p, (rule d r M o).2 = .go p → p ≤ 3 := by
  have ha : ∀ F q r, app F q r ≤ 3 := fun F q r => Nat.le_of_lt_succ (app_lt F q r)
  have hc : ∀ k, (rcd M k).q = M.q := by intro k; unfold rcd; split_ifs <;> rfl
  have hh : (hstep d r M o).1.q ≤ 3 ∧ ∀ p, (hstep d r M o).2 = .go p → p ≤ 3 := by
    unfold hstep
    split_ifs
    · exact ⟨h, fun p hp => by simp only [Ac.go.injEq] at hp; rw [← hp]; exact ha _ _ _⟩
    · exact ⟨h, fun p hp => by simp at hp⟩
    · exact ⟨h, fun p hp => by simp at hp⟩
  have ht : (tstep d r M).1.q ≤ 3 ∧ ∀ p, (tstep d r M).2 = .go p → p ≤ 3 := by
    unfold tstep
    refine ⟨h, fun p hp => ?_⟩
    split_ifs at hp
    · simp only [Ac.go.injEq] at hp; rw [← hp]; exact ha _ _ _
  unfold rule
  split <;> (try split_ifs) <;> first
    | exact hh
    | exact ht
    | exact ⟨by first | exact h | exact (hc _).le.trans h | (simp only; omega), fun p hp => by
        first
        | (simp only [Ac.go.injEq] at hp; rw [← hp]; exact ha _ _ _)
        | simp at hp⟩

/-- The fields of the memory besides the registers. -/
def Sml (w : Wd) : Prop := w.M.q ≤ 3 ∧ w.mi ≤ 2 ∧ w.act ≤ 2 ∧ w.oq ≤ 3

/-- A round keeps the small fields small. -/
theorem mus_Sml {V : Type*} (G : NG V) (hG : ∀ v, G.deg v ≤ 4) (o : Ob) (s : V × Wd)
    (h : Sml s.2) : Sml (mus G o s).2 := by
  have hr : ∀ v p, p ≤ 3 → G.rv v p ≤ 3 := by
    intro v p hp
    rcases Nat.lt_or_ge p (G.deg v) with h1 | h1
    · have := G.rval v p h1; have := hG (G.nb v p); omega
    · rw [(G.out v p h1).2]; exact hp
  have h1 : ∀ q, P1 q ≤ 3 := by intro q; unfold P1; split_ifs <;> omega
  have h2 : ∀ q, P2 q ≤ 3 := by intro q; unfold P2; split_ifs <;> omega
  obtain ⟨a, b, c, d⟩ := h
  unfold mus mu
  by_cases h3 : s.2.mi = 0
  · obtain ⟨r1, r2⟩ := rule_q (d := G.deg s.1) (r := G.rv s.1 s.2.M.q) (o := o) a
    rcases hr' : rule (G.deg s.1) (G.rv s.1 s.2.M.q) s.2.M o with ⟨M', _ | p | b⟩
    · rw [hr'] at r1; simp only [h3, ite_true, Sml]; exact ⟨r1, by omega, by omega, by omega⟩
    · rw [hr'] at r1 r2; simp only [h3, ite_true, Sml]
      exact ⟨hr _ _ (r2 p rfl), by omega, by omega, by omega⟩
    · rw [hr'] at r1; simp only [h3, ite_true, Sml]
      exact ⟨hr _ _ (h1 _), by omega, by split_ifs <;> omega, r1⟩
  · simp only [h3, ite_false]
    split_ifs <;> simp only [Sml]
    · exact ⟨a, by omega, by omega, by omega⟩
    · exact ⟨a, by omega, c, d⟩
    · exact ⟨a, by omega, by omega, by omega⟩
    · exact ⟨hr _ _ (h2 _), by omega, by omega, by omega⟩

/-- The key of a class of numbers below `k` is at most `k`. -/
theorem fk_le {P : ℕ → Prop} {k : ℕ} (h : ∀ l, P l → l < k) : fk P ≤ k := by
  classical
  unfold fk
  split_ifs with h1
  · exact h _ (Nat.find_spec h1)
  · omega

/-- The degree is at most four. -/
theorem Chart0.deg_le {V : Type*} {G : NG V} {N : ℕ} {φ : V → ℕ × ℕ} (h : Chart0 G N φ) (v : V) :
    G.deg v ≤ 4 := by
  rw [h.deg_eq]; split_ifs <;> omega

/-- The bound on every number of the memory. -/
noncomputable def QQ (N k : ℕ) : ℕ := XX N + k + nT + 11

namespace TRun

variable {V : Type*} {G : NG V} {k : ℕ} (R : TRun G k) {N : ℕ} {F : Tab} {φ : V → ℕ × ℕ}

/-- The key and the rank an agent reads are at most `k`. -/
theorem ob_le (s : ℕ) (i : Fin k) : (R.ob s i).key ≤ k ∧ (R.ob s i).rk ≤ k := by
  constructor
  · refine fk_le fun l hl => ?_
    obtain ⟨a, -, -, -, h⟩ := R.mem_O.1 hl
    rw [← h]; exact R.hlk a
  · rw [R.rk_eq]
    exact (Finset.card_le_univ _).trans (Fintype.card_fin k).le

/-- The memory of an agent is one it had while it followed the program. -/
theorem al_last (t : ℕ) (i : Fin k) : ∃ t', R.Al t' i ∧ R.mem t i = R.mem t' i := by
  induction t with
  | zero => exact ⟨0, fun t' h => absurd h (by omega), rfl⟩
  | succ t ih =>
    by_cases h : R.fol t i
    · exact ⟨t + 1, fun t' ht' => R.fol_le h (by omega), rfl⟩
    · obtain ⟨t', h1, h2⟩ := ih
      exact ⟨t', h1, ((R.hfro t i h).2).trans h2⟩

/-- **Every number of the memory is bounded.** -/
theorem mem_le (h : Chart G N F φ) (t : ℕ) (i : Fin k) : ∀ a ∈ (R.mem t i).toList, a ≤ QQ N k := by
  obtain ⟨t', hA, he⟩ := R.al_last t i
  rw [he]
  have hs : ∀ t', R.Al t' i → Sml (R.mem t' i) := by
    intro t'
    induction t' with
    | zero => intro _; rw [R.hinit]; exact ⟨by simp [Rg0], by simp, by simp, by simp⟩
    | succ t' ih =>
      intro hA
      have e : R.mem (t' + 1) i = _ := congrArg Prod.snd (R.hstep t' i (hA t' (by omega)))
      rw [e]
      exact mus_Sml G h.deg_le _ _ (ih fun u hu => hA u (by omega))
  have hf : FB N k (R.mem t' i).M := by
    have h3 : ∀ s, R.Al (3 * s) i → FB N k (R.sm s i).2 := by
      intro s hs
      obtain ⟨st, hr, hst⟩ := R.ext hs
      rw [← hst s le_rfl]
      exact run_FB h hr (by rw [hst 0 (by omega)]; exact R.sm0 i) (fun s => R.ob_le s i) s
    obtain ⟨s, r, hr, rfl⟩ : ∃ s r, r < 3 ∧ t' = 3 * s + r :=
      ⟨t' / 3, t' % 3, Nat.mod_lt _ (by omega), (Nat.div_add_mod t' 3).symm⟩
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · exact h3 s hA
    have hA0 : R.Al (3 * s) i := fun u hu => hA u (by omega)
    -- the registers after the step, from a run that goes on
    have key : FB N k (mstep G (R.ob s i) (R.sm s i)).2 := by
      obtain ⟨st, hr', hst⟩ := R.ext hA0
      have := run_FB h hr' (by rw [hst 0 (by omega)]; exact R.sm0 i) (fun s => R.ob_le s i) (s + 1)
      rw [hr' s, hst s le_rfl] at this
      exact this
    have e1 : R.mem (3 * s + 1) i = _ := congrArg Prod.snd (R.hstep (3 * s) i (hA _ (by omega)))
    have hm : (R.pos (3 * s) i, R.mem (3 * s) i) =
        (R.pos (3 * s) i, (⟨(R.sm s i).2, 0, 0, 0⟩ : Wd)) := by rw [(R.mac hA0).1]
    have h1 : FB N k (R.mem (3 * s + 1) i).M := by
      rw [e1, hm]
      obtain ⟨q, hq⟩ := mus1_M G (obO (R.mem (3 * s) i).M.x (R.lab i) (R.O (3 * s) i))
        (R.pos (3 * s) i) (R.sm s i).2
      rw [hq]
      exact key.q q
    rcases (by omega : r = 1 ∨ r = 2) with rfl | rfl
    · exact h1
    · have e2 : R.mem (3 * s + 1 + 1) i = _ :=
        congrArg Prod.snd (R.hstep (3 * s + 1) i (hA _ (by omega)))
      show FB N k (R.mem (3 * s + 1 + 1) i).M
      have e3 : (R.mem (3 * s + 1) i).mi = 1 := by rw [e1, hm]; exact mus1_mi _ _ _ _
      rw [e2, mus2_M _ _ _ e3]
      exact h1
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12⟩ := hf
  obtain ⟨s1, s2, s3, s4⟩ := hs t' hA
  have hN : N ≤ XX N := by unfold XX; omega
  intro a ha
  simp only [Wd.toList, List.mem_cons, List.not_mem_nil, or_false] at ha
  unfold QQ
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> omega

end TRun

/-- The constant of the bounds. -/
noncomputable def KK : ℕ := 9 * nT + 26

/-- The numbers of the memory are at most `KK · n`. -/
theorem QQ_le {N k : ℕ} (hk : k ≤ (N + 1) ^ 2) : QQ N k ≤ KK * (N + 1) ^ 2 := by
  have e : QQ N k = 8 * (nT * (N + 1)) + 12 * N + 3 + k + nT + 11 := by
    unfold QQ XX TT HH RR; ring
  have h1 : N + 1 ≤ (N + 1) ^ 2 := by nlinarith
  have h2 : nT * (N + 1) ≤ nT * (N + 1) ^ 2 := Nat.mul_le_mul_left _ h1
  have h3 : nT * 1 ≤ nT * (N + 1) ^ 2 := Nat.mul_le_mul_left _ (by omega)
  have e2 : KK * (N + 1) ^ 2 = 9 * (nT * (N + 1) ^ 2) + 26 * (N + 1) ^ 2 := by unfold KK; ring
  rw [e, e2]; omega

/-- The constant of the memory. -/
noncomputable def CM : ℕ := 65536 * (Nat.size KK + 1)

/-- The register has `O(log n)` bits. -/
theorem TRun.size_le {V : Type*} {G : NG V} {k : ℕ} (R : TRun G k) {N : ℕ} {F : Tab}
    {φ : V → ℕ × ℕ} (h : Chart G N F φ) (hk : k ≤ (N + 1) ^ 2) (t : ℕ) (i : Fin k) :
    Nat.size (R.mem t i).code ≤ CM * Nat.log 2 ((N + 1) ^ 2) + CM := by
  unfold CM
  set L := Nat.log 2 ((N + 1) ^ 2)
  have h1 : QQ N k < 2 ^ (Nat.size KK + (L + 1)) := by
    rw [pow_add]
    calc QQ N k ≤ KK * (N + 1) ^ 2 := QQ_le hk
      _ < 2 ^ Nat.size KK * 2 ^ (L + 1) := by
        have a := Nat.lt_size_self KK
        have b := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) ((N + 1) ^ 2)
        exact Nat.mul_lt_mul'' a b
  have h2 := enc_lt h1 _ (R.mem_le h t i)
  have h3 := Nat.size_le.2 h2
  have h4 : (R.mem t i).toList.length = 16 := rfl
  rw [h4] at h3
  refine h3.trans ?_
  have : (2 : ℕ) ^ 16 = 65536 := by norm_num
  rw [this]
  nlinarith [Nat.zero_le (Nat.size KK * L)]

/-- The constant of the time. -/
noncomputable def CT : ℕ := 3 * (12 * nT + 24 + nT * (4 * nT + 8))

/-- The time is at most `CT · √n`. -/
theorem TF_le (N : ℕ) : TRun.TF N ≤ CT * (N + 1) := by
  have e : TRun.TF N = 3 * (8 * (nT * (N + 1)) + 18 * N + 9 +
      nT * (4 * (nT * (N + 1)) + 6 * N + 2)) := by
    unfold TRun.TF TRun.S0 WW UU SL TT HH RR; ring
  have h1 : 4 * (nT * (N + 1)) + 6 * N + 2 ≤ (4 * nT + 8) * (N + 1) := by nlinarith
  have h2 := Nat.mul_le_mul_left nT h1
  have e2 : CT * (N + 1) = 3 * (12 * (nT * (N + 1)) + 24 * (N + 1) +
      nT * ((4 * nT + 8) * (N + 1))) := by
    unfold CT; ring
  rw [e, e2]; omega

/-! ## The graph and its coordinates -/

/-- A port graph, with the ports as numbers. -/
def ngOf {V : Type*} {D : ℕ} (G : PortGraph V D) : NG V where
  deg := G.degree
  nb := fun v p => if h : p < G.degree v then G.nbr v ⟨p, h.trans_le (G.degree_le v)⟩ else v
  rv := fun v p => if h : p < G.degree v then (G.rev v ⟨p, h.trans_le (G.degree_le v)⟩).val else p
  inj := fun v p q hp hq he => by
    simp only [hp, hq, dite_true] at he
    by_contra hne
    exact G.nbr_inj v _ _ hp hq (fun e => hne (congrArg Fin.val e)) he
  rval := fun v p hp => by
    simp only [hp, dite_true]
    exact G.rev_valid v _ hp
  rsp := fun v p hp => by
    have h := G.rev_valid v ⟨p, hp.trans_le (G.degree_le v)⟩ hp
    simp only [hp, dite_true, h]
    exact G.rev_spec v _ hp
  out := fun v p hp => by simp [Nat.not_lt.2 hp]

/-- The neighbour through a valid port. -/
theorem ngOf_nb {V : Type*} {D : ℕ} (G : PortGraph V D) {v : V} {p : ℕ} (hp : p < G.degree v) :
    (ngOf G).nb v p = G.nbr v ⟨p, hp.trans_le (G.degree_le v)⟩ := by simp [ngOf, hp]

/-- The reverse of a valid port. -/
theorem ngOf_rv {V : Type*} {D : ℕ} (G : PortGraph V D) {v : V} {p : ℕ} (hp : p < G.degree v) :
    (ngOf G).rv v p = (G.rev v ⟨p, hp.trans_le (G.degree_le v)⟩).val := by simp [ngOf, hp]

/-- A neighbour of an interior node lies in a direction whose opposite is free too. -/
theorem dir_exists {s : ℕ} {x u : Fin s × Fin s} (ha : (gridGraph s s).Adj x u)
    (h1 : 0 < x.1.val) (h2 : x.1.val + 1 < s) (h3 : 0 < x.2.val) (h4 : x.2.val + 1 < s) :
    ∃ d, inB x d ∧ u = stepDir x d ∧ inB x (opp d) ∧
      u.1.val + (stepDir x (opp d)).1.val = 2 * x.1.val ∧
      u.2.val + (stepDir x (opp d)).2.val = 2 * x.2.val := by
  have o1 : opp up = down := by decide
  have o2 : opp down = up := by decide
  have o3 : opp leftD = rightD := by decide
  have o4 : opp rightD = leftD := by decide
  rw [gridGraph_adj_iff] at ha
  rcases ha with ⟨e, he | he⟩ | ⟨e, he | he⟩
  · refine ⟨rightD, by simp [inB, h4], ?_, by rw [o4]; simp [inB, h3], ?_⟩
    · rw [stepDir_right x h4]; exact Prod.ext (Fin.ext e.symm) (Fin.ext he.symm)
    · rw [o4, stepDir_left x h3]; simp only; omega
  · refine ⟨leftD, by simp [inB, h3], ?_, by rw [o3]; simp [inB, h4], ?_⟩
    · rw [stepDir_left x h3]; exact Prod.ext (Fin.ext e.symm) (Fin.ext (by simp only; omega))
    · rw [o3, stepDir_right x h4]; simp only; omega
  · refine ⟨down, by simp [inB, h2], ?_, by rw [o2]; simp [inB, h1], ?_⟩
    · rw [stepDir_down x h2]; exact Prod.ext (Fin.ext he.symm) (Fin.ext e.symm)
    · rw [o2, stepDir_up x h1]; simp only; omega
  · refine ⟨up, by simp [inB, h1], ?_, by rw [o1]; simp [inB, h2], ?_⟩
    · rw [stepDir_up x h1]; exact Prod.ext (Fin.ext (by simp only; omega)) (Fin.ext e.symm)
    · rw [o1, stepDir_down x h2]; simp only; omega

/-- **The oriented square grid has coordinates.** -/
theorem chart_of_ok {w : GraphAgentInstance} (h : SquareGridOriented.meaning.ok w) :
    ∃ N F φ, Chart (ngOf w.G) N F φ ∧ w.n = (N + 1) ^ 2 := by
  obtain ⟨-, side, co, straight, hst⟩ := h
  have hs : 0 < side := (co (w.start ⟨0, w.hteam⟩)).1.pos
  obtain ⟨N, rfl⟩ : ∃ N, side = N + 1 := ⟨side - 1, by omega⟩
  have hn : w.n = (N + 1) ^ 2 := by
    have := Fintype.card_congr co.toEquiv
    simpa [sq] using this
  have hc : Chart0 (ngOf w.G) N fun v => ((co v).1.val, (co v).2.val) := by
    refine ⟨fun v => ⟨by have := (co v).1.isLt; simp only; omega,
      by have := (co v).2.isLt; simp only; omega⟩, ?_, ?_, ?_⟩
    · intro a b hab
      simp only [Prod.mk.injEq] at hab
      exact co.injective (Prod.ext (Fin.ext hab.1) (Fin.ext hab.2))
    · intro a b ha hb
      exact ⟨co.symm (⟨a, by omega⟩, ⟨b, by omega⟩), by simp⟩
    · intro v u
      have h1 : (∃ p, p < (ngOf w.G).deg v ∧ (ngOf w.G).nb v p = u) ↔ w.H.Adj v u := by
        rw [w.compat]
        constructor
        · rintro ⟨p, hp, he⟩
          exact ⟨⟨p, lt_of_lt_of_le hp (w.G.degree_le v)⟩, hp, by rw [← he, ngOf_nb w.G hp]⟩
        · rintro ⟨p, hp, he⟩
          exact ⟨p.val, hp, by rw [ngOf_nb w.G hp]; exact he⟩
      rw [h1, ← co.map_adj_iff, gridGraph_adj_iff]
      rfl
  refine ⟨N, fun a b => if h : 4 ≤ w.D then
      Fin.ofNat 4 (straight 4 ⟨a.val, by omega⟩ ⟨b.val, by omega⟩).val else 0, _,
    { toChart0 := hc, str := ?_ }, hn⟩
  intro v q hd hq
  have hd' : w.G.degree v = 4 := hd
  have hD : 4 ≤ w.D := hd' ▸ w.G.degree_le v
  have hqd : q < w.G.degree v := by omega
  have hint := hc.deg_eq v
  rw [hd] at hint
  simp only at hint
  have hi : (co v).1.val < N ∧ 0 < (co v).1.val ∧ (co v).2.val < N ∧ 0 < (co v).2.val := by
    split_ifs at hint <;> omega
  have hadj := co.map_adj_iff.2 ((w.compat v (w.G.nbr v ⟨q, by omega⟩)).2 ⟨_, hqd, rfl⟩)
  obtain ⟨d, d1, d2, d3, d4⟩ := dir_exists hadj hi.2.1 (by omega) hi.2.2.2 (by omega)
  have hS := hst v ⟨q, by omega⟩ d hqd d1 d2 d3
  simp only [hd'] at hS
  obtain ⟨s1, s2⟩ := hS
  have hr4 : (w.G.rev v ⟨q, by omega⟩).val < 4 := by
    have h1 := w.G.rev_valid v ⟨q, by omega⟩ hqd
    have h2 : w.G.degree (w.G.nbr v ⟨q, by omega⟩) ≤ 4 := hc.deg_le _
    omega
  have hF : app (fun a b => if h : 4 ≤ w.D then
      Fin.ofNat 4 (straight 4 ⟨a.val, by omega⟩ ⟨b.val, by omega⟩).val else 0) q
        ((ngOf w.G).rv v q) = (straight 4 ⟨q, by omega⟩ (w.G.rev v ⟨q, by omega⟩)).val := by
    rw [ngOf_rv w.G hqd]
    unfold app
    simp only [hD, dite_true, Fin.ofNat, Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hr4]
    exact Nat.mod_eq_of_lt s1
  rw [hF, ngOf_nb w.G hqd, ngOf_nb w.G (by omega)]
  have e2 : co (w.G.nbr v (straight 4 ⟨q, by omega⟩ (w.G.rev v ⟨q, by omega⟩))) =
      stepDir (co v) (opp d) := s2
  simp only [Fin.eta, e2]
  exact d4

end

end MobilityMatters.Survey.Dispersion.CrashGridWalk
