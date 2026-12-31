module

public import MobilityMatters.Formalization.Bound.Rendezvous.Async
public import MobilityMatters.Survey.Rendezvous.Rows.HiddenEdgeCover

@[expose] public section

/-!
# Asynchronous rendezvous of labelled agents: the rows of the variant `async` (hub task #6247)

| Source | Lean name | Status |
|---|---|---|
| [DeMarco2006Asynchronous] Theorem 4.1 (p. 324), a known bound on the size | `obligation_DeMarco2006Asynchronous_async_0_at_model` | PROVED at `model_async_known_bound`, by another algorithm (below); the ring cost `O(n log λ)` is NOT STATED |
| [Czyzowicz2012Everywhere] Theorem 3.1 (p. 5), no knowledge | `MobilityMatters.Survey.Rendezvous.RowsAsync.Part2.obligation_Czyzowicz2012Everywhere_async_1_at_model` (`Rows/Async/Part2.lean`, hub task #6687) | PROVED at `model_async` (feasibility on finite connected graphs; the cost is not stated) |
| [Dieudonne2015Polynomial] Theorem 3.1 (p. 16), no knowledge | `MobilityMatters.Survey.Rendezvous.RowsAsync.Part2.obligation_Dieudonne2015Polynomial_async_2_at_model` (`Rows/Async/Part2.lean`, hub task #6687) | PROVED at `model_async` (a meeting in finite time); its polynomial cost is not in the bound statement |
| no solver under the register bound `Parts.RegBoundedOn` | `no_solver` | PROVED at `model_async_bounded_registers`, the model of the variant until 23 Dec 2026 |
| [Pattanayak2026Rendezvous] Theorem 1.1(a) with Remark 3.7 (p. 15), for every algorithm for two agents, solver or not | `async_lower`, `async_lower_quartic` | PROVED at `model_async`, in epochs, constant `1/8192` |
| the same as the row, `Ω(n^4)` | `obligation_lb_Pattanayak2026Rendezvous_async_0_at_model` | PROVED; that a solver exists at `model_async` is not proved in this file: the two rows above, proved in `Rows/Async/Part2.lean` (`Part2.obligation_Czyzowicz2012Everywhere_async_1_at_model`, `Part2.obligation_Dieudonne2015Polynomial_async_2_at_model`), give it; the proof uses of the solver only that it has two agents |
| the same where a solver exists | `known_bound_lower` | PROVED at `model_async_known_bound`, not vacuous by the first row |

**Why the register bound was dropped.** With `Parts.RegBoundedOn` in `Solves`, on each instance
the register is bounded over all rounds of all admitted runs. The sources put no bound on the
memory ([Czyzowicz2012Everywhere] p. 2: Turing machines). On an oriented ring a lone agent sees
the same view everywhere, so its solo run does not depend on the size of the ring. Two labels that
move for ever can be kept off one node for ever (they may swap, which they do not notice), so the
register bound makes at least one of them periodic from some time on (`lin_or_lin`). Hence at most
one label does not drift linearly; among five labels two drift in the same direction, and a fair
schedule keeps these two apart, without a swap, on a long ring (`sign_ne`). This is the artefact
found for the variant `async-anonymous` by hub tasks #2390 and #2980. Since 23 Dec 2026 `model_async`
has no register bound (`Assemble/GraphAgents/RendezvousAsyncMemoryArbitrary.lean`).

**The known-bound algorithm** (not the source's). A walk of length `Λ` visits all nodes of every
connected graph with at most `N` nodes from every start (`exists_walk`, by choice). The label `ℓ`
repeats it `(Λ + 1)^ℓ` times and stops. The larger label makes more repetitions than the smaller
one makes moves, so the smaller one rests during one of them and is found at its node.

**Declared deviations.** Asynchrony is a fair schedule of atomic rounds, and a swap in one round
counts as a meeting (D1 of #309). Time is in epochs; the sources count edge traversals. The lower
bound uses the fully synchronous run, in which an epoch is a round.
-/

namespace MobilityMatters.Survey.Rendezvous.RowsAsync

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Schedule
open MobilityMatters.Survey.Rendezvous.Models
open MobilityMatters.Survey.Rendezvous.Rows.HiddenEdge

/-! ## 1. The covers as instances of `model_async` -/

section engine

variable {d : ℕ} {F : Type} {N : ℕ} (g : Fin (d + 1) → Fin (d + 1) → F → F)
  (hg : ∀ x y f, g y x (g x y f) = f) (e : F × Fin (d + 1) ≃ Fin N)
  (k : ℕ) (hk : 1 ≤ k) (st : Fin k → F) (lab : Fin k → ℕ)

/-- A connected cover with distinct positive labels is an admitted instance. -/
theorem cinst_ok_async (hinj : Function.Injective lab) (hpos : ∀ i, 0 < lab i)
    (hc : (coverG g hg e).Connected) :
    parts_async.arbitraryInstanceOk axes_async (cinst g hg e k hk st lab) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, LabelSpaceOk.of_zero _ _ rfl⟩
  · exact hk
  · exact hinj
  · exact hpos
  · exact ⟨hk, le_rfl, fun _ => rfl⟩
  · trivial
  · exact hc
  · intro _; exact hc
  · intro _ u v huv; exact huv.symm
  · exact hk
  · exact (inferInstance : Finite (Fin N))

variable (p : GraphAgentProgram) (h : p.agents = (cinst g hg e k hk st lab).team)

/-- The run under a schedule, as an execution. -/
noncomputable def schedExec (σ : RoundSchedule (Fin p.agents)) :
    Common.RelaxedExecution (graphAgentSystem (cinst g hg e k hk st lab) p)
      (p.toAlgorithm (cinst g hg e k hk st lab)) where
  conf := schedConf g hg e k hk st lab p h σ
  sched := σ
  adv := fun _ => env0 g hg e k hk st lab p

/-- The run under a schedule is admitted. -/
theorem schedExec_ok (σ : RoundSchedule (Fin p.agents)) :
    parts_async.execOk axes_async (cinst g hg e k hk st lab) h
      (schedExec g hg e k hk st lab p h σ) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun hs => absurd hs (by decide),
    fun hf => absurd hf (by decide)⟩

end engine

/-! ## 2. The ring `C_{3m}` as a cover of the triangle -/

section ring

/-- The voltages of the ring: the fibre changes on the edge between `2` and `0`. -/
def rg (m : ℕ) (x y : Fin (2 + 1)) (f : ZMod m) : ZMod m :=
  if x.val = 2 ∧ y.val = 0 then f + 1 else if x.val = 0 ∧ y.val = 2 then f - 1 else f

/-- The voltages are inverse along an edge and its reverse. -/
theorem rg_inv (m : ℕ) (x y : Fin (2 + 1)) (f : ZMod m) : rg m y x (rg m x y f) = f := by
  unfold rg
  split_ifs <;> first | (exfalso; omega) | simp

/-- The node of the ring at the integer `z`. -/
def node (m : ℕ) (z : ℤ) : ZMod m × Fin (2 + 1) :=
  (((z / 3 : ℤ) : ZMod m), ⟨(z % 3).toNat, by omega⟩)

/-- Two integers at the same node differ by a multiple of the size. -/
theorem node_inj {m : ℕ} {z z' : ℤ} (h : node m z = node m z') : (3 * m : ℤ) ∣ z - z' := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun q => q.2.val) h
  simp only [node] at h1 h2
  obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
  refine ⟨-c, ?_⟩
  have : z - z' = -(3 * (z' / 3 - z / 3)) := by omega
  rw [this, hc]; ring

/-- The displacement of an action. -/
def dl : AgentAct (Fin 2) → ℤ
  | .stay => 0
  | .leave q => if q.val = 0 then 1 else -1
  | .terminate => 0

/-- The displacement `dl a` of any action `a` is at most one in absolute value:
`dl` is `0` for `.stay` and `.terminate`, and `1` or `-1` for `.leave q`,
according as `q.val = 0` or not. No hypothesis on `a` is needed. -/
theorem abs_dl (a : AgentAct (Fin 2)) : |dl a| ≤ 1 := by
  cases a <;> simp only [dl] <;> (try split_ifs) <;> simp

/-- One move on the ring. -/
theorem node_step (m : ℕ) (z : ℤ) (a : AgentAct (Fin 2)) :
    ((if mvX 2 (node m z).2 a = (node m z).2 then (node m z).1
        else rg m (node m z).2 (mvX 2 (node m z).2 a) (node m z).1), mvX 2 (node m z).2 a) =
      node m (z + dl a) := by
  cases a with
  | stay => simp [mvX, dl]
  | terminate => simp [mvX, dl]
  | leave q =>
    have hq := q.isLt
    have hd : dl (.leave q) = if q.val = 0 then 1 else -1 := rfl
    have hv : (mvX 2 (node m z).2 (.leave q)).val =
        if (z % 3).toNat + q.val + 1 ≤ 2 then (z % 3).toNat + q.val + 1
        else (z % 3).toNat + q.val - 2 := rfl
    have hk : mvX 2 (node m z).2 (.leave q) = (node m (z + dl (.leave q))).2 := by
      apply Fin.ext
      rw [hv]
      show _ = ((z + dl (.leave q)) % 3).toNat
      rw [hd]
      rcases (show q.val = 0 ∨ q.val = 1 by omega) with h0 | h0
      · rw [h0, ite_eq_left (rfl : (0 : ℕ) = 0)]; split <;> omega
      · rw [h0, ite_eq_right (Nat.one_ne_zero)]; split <;> omega
    rw [ite_eq_right (show mvX 2 (node m z).2 (.leave q) ≠ (node m z).2 from kn_ne _ q), hk]
    refine Prod.ext ?_ rfl
    show (if (z % 3).toNat = 2 ∧ ((z + dl (.leave q)) % 3).toNat = 0
        then ((z / 3 : ℤ) : ZMod m) + 1
        else if (z % 3).toNat = 0 ∧ ((z + dl (.leave q)) % 3).toNat = 2
          then ((z / 3 : ℤ) : ZMod m) - 1 else ((z / 3 : ℤ) : ZMod m)) =
      (((z + dl (.leave q)) / 3 : ℤ) : ZMod m)
    have hdl : dl (.leave q) = 1 ∨ dl (.leave q) = -1 := by
      rw [hd]; split_ifs <;> simp
    generalize dl (.leave q) = w at hdl
    by_cases h1 : (z % 3).toNat = 2 ∧ ((z + w) % 3).toNat = 0
    · rw [ite_eq_left h1, show (z + w) / 3 = z / 3 + 1 by omega]; push_cast; ring
    · rw [ite_eq_right h1]
      by_cases h2 : (z % 3).toNat = 0 ∧ ((z + w) % 3).toNat = 2
      · rw [ite_eq_left h2, show (z + w) / 3 = z / 3 - 1 by omega]; push_cast; ring
      · rw [ite_eq_right h2, show (z + w) / 3 = z / 3 by omega]

/-- The numbering of the nodes of the ring. -/
noncomputable def re (m : ℕ) [NeZero m] : ZMod m × Fin (2 + 1) ≃ Fin (3 * m) :=
  Fintype.equivFinOfCardEq (by simp [ZMod.card, mul_comm])

/-- The ring is connected. -/
theorem ring_conn (m : ℕ) [NeZero m] : (coverG (rg m) (rg_inv m) (re m)).Connected := by
  have hs : ∀ z : ℤ, (coverG (rg m) (rg_inv m) (re m)).Reachable (re m (node m z))
      (re m (node m (z + 1))) := by
    intro z
    have hst := node_step m z (.leave 0)
    have hne : mvX 2 (node m z).2 (.leave 0) ≠ (node m z).2 := kn_ne (node m z).2 (0 : Fin 2)
    rw [ite_eq_right hne, show dl (.leave 0) = 1 from rfl] at hst
    rw [← hst]
    exact (cover_link (rg m) (rg_inv m) (re m) (Ne.symm hne) _).reachable
  have h0 : ∀ n : ℕ, (coverG (rg m) (rg_inv m) (re m)).Reachable (re m (node m 0))
      (re m (node m n)) := by
    intro n
    induction n with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ n ih => exact ih.trans (by push_cast; exact hs n)
  have hall : ∀ v, (coverG (rg m) (rg_inv m) (re m)).Reachable (re m (node m 0)) v := by
    intro v
    obtain ⟨⟨f, x⟩, rfl⟩ := (re m).surjective v
    have hx := x.isLt
    have := h0 (3 * f.val + x.val)
    have he : node m ((3 * f.val + x.val : ℕ) : ℤ) = (f, x) := by
      unfold node
      refine Prod.ext ?_ (Fin.ext ?_)
      · show ((((3 * f.val + x.val : ℕ) : ℤ) / 3 : ℤ) : ZMod m) = f
        rw [show ((3 * f.val + x.val : ℕ) : ℤ) / 3 = (f.val : ℤ) by push_cast; omega]
        simp
      · show (((3 * f.val + x.val : ℕ) : ℤ) % 3).toNat = x.val
        push_cast; omega
    rwa [he] at this
  have : Nonempty (Fin (3 * m)) := ⟨re m (node m 0)⟩
  exact ⟨fun u v => (hall u).symm.trans (hall v)⟩

variable (p : GraphAgentProgram)

/-- The displacement of the solo run of the label `ℓ` on every ring. -/
noncomputable def Z (ℓ : ℕ) : ℕ → ℤ
  | 0 => 0
  | t + 1 => Z ℓ t +
      dl (p.computeFixed 2 (solo 2 p ℓ t).1 (soloView 2 p (solo 2 p ℓ t).2.1)).2.2

/-- One step of the displacement `Z p ℓ` of the solo run of label `ℓ` under
program `p` changes it by at most one: by the definition of `Z`, the difference
`Z p ℓ (t + 1) - Z p ℓ t` is `dl` of the action computed by `p` at time `t`,
and `dl` is bounded in absolute value by `abs_dl`. No hypothesis on `ℓ`, `t`
or `p` is needed. -/
theorem abs_Z_succ (ℓ t : ℕ) : |Z p ℓ (t + 1) - Z p ℓ t| ≤ 1 := by
  rw [Z, add_sub_cancel_left]; exact abs_dl _

/-- The solo run on the ring is at the integer `3 s + Z`. -/
theorem lift_eq (m ℓ : ℕ) (s : ℤ) (t : ℕ) :
    (fib (rg m) (X 2 p ℓ) (s : ZMod m) t, X 2 p ℓ t) = node m (3 * s + Z p ℓ t) := by
  induction t with
  | zero =>
    show ((s : ZMod m), (0 : Fin (2 + 1))) = node m (3 * s + 0)
    unfold node
    refine Prod.ext ?_ (Fin.ext ?_)
    · show (s : ZMod m) = (((3 * s + 0) / 3 : ℤ) : ZMod m)
      rw [show (3 * s + 0) / 3 = s by omega]
    · show 0 = ((3 * s + 0) % 3).toNat
      omega
  | succ t ih =>
    have h1 := congrArg Prod.fst ih
    have h2 := congrArg Prod.snd ih
    simp only at h1 h2
    have hx : X 2 p ℓ (t + 1) = mvX 2 (X 2 p ℓ t)
      (p.computeFixed 2 (solo 2 p ℓ t).1 (soloView 2 p (solo 2 p ℓ t).2.1)).2.2 := rfl
    rw [fib, Z, ← add_assoc, ← node_step, hx, h1, h2]

/-- A clock: it starts at `0`, advances by at most one in a round and is unbounded. -/
def IsClock (c : ℕ → ℕ) : Prop :=
  c 0 = 0 ∧ (∀ t, c (t + 1) = c t ∨ c (t + 1) = c t + 1) ∧ ∀ n, ∃ t, n ≤ c t

/-- A clock `c` with `IsClock c` — starting at `c 0 = 0`, advancing by `0` or
`1` in each round (`c (t + 1) = c t ∨ c (t + 1) = c t + 1`), and unbounded —
is monotone: `s ≤ t` implies `c s ≤ c t`. Only the step condition is used. -/
theorem IsClock.mono {c : ℕ → ℕ} (h : IsClock c) : Monotone c :=
  monotone_nat_of_le_succ fun t => by rcases h.2.1 t with h | h <;> omega

/-- A clock `c` with `IsClock c` attains every value `n`: unboundedness gives
some `t` with `n ≤ c t`, and since `c` advances by at most one in a round, it
cannot jump over `n`, so the first such `t` (or `0`, when `n = 0`) satisfies
`c t = n`. -/
theorem IsClock.surj {c : ℕ → ℕ} (h : IsClock c) (n : ℕ) : ∃ t, c t = n := by
  classical
  have hex := h.2.2 n
  have h1 := Nat.find_spec hex
  rcases hf : Nat.find hex with _ | t
  · rw [hf, h.1] at h1; exact ⟨0, by rw [h.1]; omega⟩
  · have h2 := Nat.find_min hex (m := t) (by omega)
    rw [hf] at h1
    refine ⟨t + 1, ?_⟩
    rcases h.2.1 t with h3 | h3 <;> omega

/-- The activation counts of a fair schedule are clocks. -/
theorem isClock_clk {ι : Type} {σ : RoundSchedule ι} (hσ : σ.Fair) (i : ι) :
    IsClock (clk σ i) := by
  refine ⟨rfl, fun t => ?_, fun n => ?_⟩
  · by_cases h : i ∈ σ t
    · exact Or.inr (clk_succ_of_mem h)
    · exact Or.inl (clk_succ_of_notMem h)
  · have hm : Monotone (clk σ i) := monotone_nat_of_le_succ fun t => by
      by_cases h : i ∈ σ t
      · rw [clk_succ_of_mem h]; omega
      · rw [clk_succ_of_notMem h]
    induction n with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨t', ht', hi⟩ := hσ i t
      refine ⟨t' + 1, ?_⟩
      have := hm ht'
      rw [clk_succ_of_mem hi]; omega

/-- Every clock is the activation count of a fair schedule. -/
theorem sched_of_clocks {ι : Type} (c : ι → ℕ → ℕ) (hc : ∀ i, IsClock (c i)) :
    ∃ σ : RoundSchedule ι, σ.Fair ∧ ∀ i t, clk σ i t = c i t := by
  let σ : RoundSchedule ι := fun t => {i | c i (t + 1) = c i t + 1}
  refine ⟨σ, fun i t => ?_, fun i t => ?_⟩
  · by_contra hcon
    push Not at hcon
    have hst : ∀ n, c i (t + n) = c i t := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rcases (hc i).2.1 (t + n) with h | h
        · rw [← add_assoc, h, ih]
        · exact absurd h (hcon (t + n) (by omega))
    obtain ⟨s, hs⟩ := (hc i).2.2 (c i t + 1)
    have h1 := (hc i).mono (show s ≤ t + s by omega)
    rw [hst] at h1; omega
  · induction t with
    | zero => exact (hc i).1.symm
    | succ t ih =>
      by_cases h : i ∈ σ t
      · rw [clk_succ_of_mem h, ih]; exact h.symm
      · rw [clk_succ_of_notMem h, ih]
        rcases (hc i).2.1 t with h' | h'
        · exact h'.symm
        · exact absurd h' h

/-- The ring instance with two agents. -/
noncomputable abbrev ringW (m : ℕ) [NeZero m] (st : Fin 2 → ℤ) (lab : Fin 2 → ℕ) :
    GraphAgentInstance :=
  cinst (rg m) (rg_inv m) (re m) 2 (by norm_num) (fun i => ((st i : ℤ) : ZMod m)) lab

/-- **Two solo runs that are never at one node, read at two clocks, are a fair run.** -/
theorem ring_run (h : p.agents = 2) (m : ℕ) [NeZero m] (st : Fin 2 → ℤ) (lab : Fin 2 → ℕ)
    (c : Fin 2 → ℕ → ℕ) (hc : ∀ i, IsClock (c i))
    (hap : ∀ t, ¬ (3 * m : ℤ) ∣
      (3 * st 0 + Z p (lab 0) (c 0 t)) - (3 * st 1 + Z p (lab 1) (c 1 t))) :
    ∃ E : Common.RelaxedExecution (graphAgentSystem (ringW m st lab) p)
        (p.toAlgorithm (ringW m st lab)),
      E.sched.Fair ∧ E.conf 0 = parts_async.initialConf (ringW m st lab) p h ∧
      parts_async.execOk axes_async (ringW m st lab) h E ∧ (∀ t i, E.FollowsStep t i) ∧
      ∀ t (i : Fin p.agents),
        ((E.conf t i).1.1 : Fin (3 * m)) =
          re m (node m (3 * st (Fin.cast h i) +
            Z p (lab (Fin.cast h i)) (c (Fin.cast h i) t))) ∧
        ((E.conf t i).1.2 : p.Mem 2) =
          (solo 2 p (lab (Fin.cast h i)) (c (Fin.cast h i) t)).2.1 := by
  obtain ⟨σ, hσ, hclk⟩ := sched_of_clocks (fun i : Fin p.agents => c (Fin.cast h i))
    (fun i => hc _)
  have dich : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have hap2 : ∀ t (i j : Fin 2), i ≠ j → node m (3 * st i + Z p (lab i) (c i t)) ≠
      node m (3 * st j + Z p (lab j) (c j t)) := by
    intro t i j hij heq
    rcases dich i with rfl | rfl <;> rcases dich j with rfl | rfl
    · exact hij rfl
    · exact hap t (node_inj heq)
    · exact hap t (node_inj heq.symm)
    · exact hij rfl
  have hapart := fun T => sched_apart (rg m) (rg_inv m) (re m) 2 (by norm_num)
    (fun i => ((st i : ℤ) : ZMod m)) lab p h σ T (fun t _ i j hij => by
      rw [hclk, hclk, lift_eq, lift_eq]
      exact hap2 t _ _ fun hh => hij (Fin.cast_injective h hh))
  refine ⟨schedExec (rg m) (rg_inv m) (re m) 2 (by norm_num) _ lab p h σ, hσ, rfl,
    schedExec_ok _ _ _ _ _ _ _ _ _ _, fun _ _ => rfl, fun t i => ?_⟩
  have := sched_solo (rg m) (rg_inv m) (re m) 2 (by norm_num)
    (fun i => ((st i : ℤ) : ZMod m)) lab p h σ t (fun s _ => hapart s s le_rfl) i
  rw [hclk, lift_eq] at this
  exact ⟨this.1, this.2.1⟩

end ring

/-! ## 3. A bounded register makes the solo run on rings drift linearly -/

section drift

/-- A sequence that is periodic from some time on is bounded. -/
theorem bdd_of_periodic (f : ℕ → ℤ) (T P : ℕ) (hP : 0 < P)
    (hper : ∀ t, T ≤ t → f (t + P) = f t) : ∃ C, ∀ t, |f t| ≤ C := by
  refine ⟨∑ i ∈ Finset.range (T + P), |f i|, fun t => ?_⟩
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < T + P
    · exact Finset.single_le_sum (f := fun i => |f i|) (fun i _ => abs_nonneg _)
        (Finset.mem_range.2 ht)
    · have := hper (t - P) (by omega)
      rw [show t - P + P = t by omega] at this
      rw [this]
      exact ih _ (by omega)

variable (p : GraphAgentProgram)

/-- The displacement of the label `ℓ` is linear up to a bounded error, with slope `γ / P`. -/
def Lin (ℓ : ℕ) : Prop :=
  ∃ (P : ℕ) (γ C : ℤ), 0 < P ∧ ∀ t, |P * Z p ℓ t - γ * t| ≤ C

/-- A label that moves only finitely often drifts linearly. -/
theorem lin_of_stops (ℓ T : ℕ) (hT : ∀ t, T ≤ t → Z p ℓ (t + 1) = Z p ℓ t) : Lin p ℓ := by
  obtain ⟨C, hC⟩ := bdd_of_periodic (Z p ℓ) T 1 Nat.one_pos hT
  exact ⟨1, 0, C, Nat.one_pos, fun t => by simpa using hC t⟩

/-- The label of the solo run does not change. -/
theorem solo_label (ℓ t : ℕ) : (solo 2 p ℓ t).2.1.label = some ℓ := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

/-- **A label whose register stays bounded drifts linearly**: its solo run is a run of a finite
automaton, so it is periodic from some time on. -/
theorem lin_of_bounded (ℓ B : ℕ) (hB : ∀ t, p.regBits (solo 2 p ℓ t).2.1.reg ≤ B) : Lin p ℓ := by
  let code : ℕ → Fin p.states × Fin p.dataStates × Option (Fin 2) × Fin (2 ^ B) := fun t =>
    ((solo 2 p ℓ t).1, (solo 2 p ℓ t).2.1.mem.data, (solo 2 p ℓ t).2.1.mem.entry,
      ⟨regCode p.usesReg (solo 2 p ℓ t).2.1.reg, regCode_lt_of_regSize_le (hB t)⟩)
  obtain ⟨a, b, hab, hcode⟩ := Finite.exists_ne_map_eq_of_infinite code
  obtain ⟨T, P, hP, hTP⟩ : ∃ T P, 0 < P ∧ code (T + P) = code T := by
    rcases Nat.lt_or_ge a b with h | h
    · exact ⟨a, b - a, by omega, by rw [show a + (b - a) = b by omega]; exact hcode.symm⟩
    · exact ⟨b, a - b, by omega, by rw [show b + (a - b) = a by omega]; exact hcode⟩
  have hcore : ∀ n, (solo 2 p ℓ (T + P + n)).1 = (solo 2 p ℓ (T + n)).1 ∧
      (solo 2 p ℓ (T + P + n)).2.1 = (solo 2 p ℓ (T + n)).2.1 := by
    intro n
    induction n with
    | zero =>
      have h1 := congrArg (fun q => q.1) hTP
      have h2 := congrArg (fun q => q.2.1) hTP
      have h3 := congrArg (fun q => q.2.2.1) hTP
      have h4 := congrArg (fun q => q.2.2.2.val) hTP
      refine ⟨h1, ?_⟩
      have h5 := (solo_label p ℓ (T + P)).trans (solo_label p ℓ T).symm
      have h4 := regCode_injective _ h4
      simp only [code] at h2 h3
      show (solo 2 p ℓ (T + P)).2.1 = (solo 2 p ℓ T).2.1
      generalize (solo 2 p ℓ (T + P)).2.1 = x at h2 h3 h4 h5
      generalize (solo 2 p ℓ T).2.1 = y at h2 h3 h4 h5
      obtain ⟨⟨_, _⟩, _, _⟩ := x
      obtain ⟨⟨_, _⟩, _, _⟩ := y
      simp only at h2 h3 h4 h5
      subst h2 h3 h4 h5
      rfl
    | succ n ih =>
      constructor
      · show (p.computeFixed 2 (solo 2 p ℓ (T + P + n)).1
            (soloView 2 p (solo 2 p ℓ (T + P + n)).2.1)).1 =
          (p.computeFixed 2 (solo 2 p ℓ (T + n)).1 (soloView 2 p (solo 2 p ℓ (T + n)).2.1)).1
        rw [ih.1, ih.2]
      · show (p.computeFixed 2 (solo 2 p ℓ (T + P + n)).1
            (soloView 2 p (solo 2 p ℓ (T + P + n)).2.1)).2.1 =
          (p.computeFixed 2 (solo 2 p ℓ (T + n)).1
            (soloView 2 p (solo 2 p ℓ (T + n)).2.1)).2.1
        rw [ih.1, ih.2]
  set γ := Z p ℓ (T + P) - Z p ℓ T with hγ
  have hZ : ∀ n, Z p ℓ (T + P + n) = Z p ℓ (T + n) + γ := by
    intro n
    induction n with
    | zero => rw [add_zero, add_zero, hγ]; ring
    | succ n ih =>
      rw [← add_assoc, ← add_assoc, Z, Z, (hcore n).1, (hcore n).2, ih]; ring
  obtain ⟨C, hC⟩ := bdd_of_periodic (fun t => P * Z p ℓ t - γ * t) T P hP (fun t ht => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
    have := hZ n
    rw [show T + n + P = T + P + n by omega]
    simp only [this]
    push_cast; ring)
  exact ⟨P, γ, C, hP, hC⟩

end drift

/-! ## 4. Two schedules -/

section clocks

/-- **Two walkers that never stop for good can be kept off one node** (they may swap): move both
unless this makes them meet; else move the one whose own step is not in the way. -/
theorem avoid_clocks (x y : ℕ → ℤ) (n : ℤ) (hn : 2 ≤ n)
    (hx : ∀ t, |x (t + 1) - x t| ≤ 1) (hy : ∀ t, |y (t + 1) - y t| ≤ 1)
    (hxm : ∀ T, ∃ t, T ≤ t ∧ x (t + 1) ≠ x t) (hym : ∀ T, ∃ t, T ≤ t ∧ y (t + 1) ≠ y t)
    (h0 : ¬ n ∣ x 0 - y 0) :
    ∃ a b : ℕ → ℕ, IsClock a ∧ IsClock b ∧ ∀ t, ¬ n ∣ x (a t) - y (b t) := by
  classical
  let nxt : ℕ × ℕ → ℕ × ℕ := fun s =>
    if ¬ n ∣ x (s.1 + 1) - y (s.2 + 1) then (s.1 + 1, s.2 + 1)
    else if y (s.2 + 1) ≠ y s.2 then (s.1 + 1, s.2) else (s.1, s.2 + 1)
  let s : ℕ → ℕ × ℕ := fun t => nxt^[t] (0, 0)
  have hs : ∀ t, s (t + 1) = nxt (s t) := fun t => Function.iterate_succ_apply' _ _ _
  have small : ∀ z : ℤ, |z| ≤ 1 → z ≠ 0 → ¬ n ∣ z := by
    intro z hz hz0 hd
    have := Int.le_of_dvd (abs_pos.2 hz0) ((dvd_abs _ _).2 hd)
    omega
  have e1 : ∀ q : ℕ × ℕ, ¬ n ∣ x (q.1 + 1) - y (q.2 + 1) → nxt q = (q.1 + 1, q.2 + 1) :=
    fun q h => ite_eq_left h
  have e2 : ∀ q : ℕ × ℕ, n ∣ x (q.1 + 1) - y (q.2 + 1) → y (q.2 + 1) ≠ y q.2 →
      nxt q = (q.1 + 1, q.2) :=
    fun q h h' => (ite_eq_right (not_not.2 h)).trans (ite_eq_left h')
  have e3 : ∀ q : ℕ × ℕ, n ∣ x (q.1 + 1) - y (q.2 + 1) → y (q.2 + 1) = y q.2 →
      nxt q = (q.1, q.2 + 1) :=
    fun q h h' => (ite_eq_right (not_not.2 h)).trans (ite_eq_right (not_not.2 h'))
  have hap : ∀ t, ¬ n ∣ x (s t).1 - y (s t).2 := by
    intro t
    induction t with
    | zero => exact h0
    | succ t ih =>
      rw [hs]
      by_cases h1 : n ∣ x ((s t).1 + 1) - y ((s t).2 + 1)
      · by_cases h2 : y ((s t).2 + 1) = y (s t).2
        · rw [e3 _ h1 h2]; show ¬ n ∣ x (s t).1 - y ((s t).2 + 1); rwa [h2]
        · rw [e2 _ h1 h2]
          intro h3
          refine small _ (hy (s t).2) (sub_ne_zero.2 h2) ?_
          have := dvd_sub h3 h1
          rwa [show x ((s t).1 + 1) - y (s t).2 - (x ((s t).1 + 1) - y ((s t).2 + 1)) =
            y ((s t).2 + 1) - y (s t).2 by ring] at this
      · rw [e1 _ h1]; exact h1
  -- from every time on, both move in some round
  have step1 : ∀ t, y ((s t).2 + 1) ≠ y (s t).2 →
      ∃ t', t ≤ t' ∧ ¬ n ∣ x ((s t').1 + 1) - y ((s t').2 + 1) := by
    intro t hyt
    by_contra hcon
    push Not at hcon
    have hst : ∀ k, s (t + k) = ((s t).1 + k, (s t).2) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        have hd := hcon (t + k) (by omega)
        rw [← add_assoc, hs, e2 _ hd (by rw [ih]; exact hyt), ih]
        rfl
    obtain ⟨u, hu, hne⟩ := hxm ((s t).1 + 1)
    have d1 := hcon (t + (u - (s t).1)) (by omega)
    have d2 := hcon (t + (u - (s t).1 - 1)) (by omega)
    rw [hst] at d1 d2
    simp only at d1 d2
    rw [show (s t).1 + (u - (s t).1) + 1 = u + 1 by omega] at d1
    rw [show (s t).1 + (u - (s t).1 - 1) + 1 = u by omega] at d2
    refine small _ (hx u) (sub_ne_zero.2 hne) ?_
    have := dvd_sub d1 d2
    rwa [sub_sub_sub_cancel_right] at this
  have step2 : ∀ t, ∃ t', t ≤ t' ∧ ¬ n ∣ x ((s t').1 + 1) - y ((s t').2 + 1) := by
    intro t
    by_contra hcon
    push Not at hcon
    have hy0 : ∀ k, y ((s (t + k)).2 + 1) = y (s (t + k)).2 := by
      intro k
      by_contra hne
      obtain ⟨t', ht', hd⟩ := step1 (t + k) hne
      exact hd (hcon t' (by omega))
    have hst : ∀ k, (s (t + k)).2 = (s t).2 + k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [← add_assoc, hs, e3 _ (hcon (t + k) (by omega)) (hy0 k), ← add_assoc, ← ih]
    obtain ⟨u, hu, hne⟩ := hym (s t).2
    have := hy0 (u - (s t).2)
    rw [hst, show (s t).2 + (u - (s t).2) = u by omega] at this
    exact hne this
  have hstep : ∀ t, ((s (t + 1)).1 = (s t).1 ∨ (s (t + 1)).1 = (s t).1 + 1) ∧
      ((s (t + 1)).2 = (s t).2 ∨ (s (t + 1)).2 = (s t).2 + 1) := by
    intro t
    rw [hs]
    by_cases h1 : n ∣ x ((s t).1 + 1) - y ((s t).2 + 1)
    · by_cases h2 : y ((s t).2 + 1) = y (s t).2
      · rw [e3 _ h1 h2]; exact ⟨Or.inl rfl, Or.inr rfl⟩
      · rw [e2 _ h1 h2]; exact ⟨Or.inr rfl, Or.inl rfl⟩
    · rw [e1 _ h1]; exact ⟨Or.inr rfl, Or.inr rfl⟩
  have hm1 : Monotone fun t => (s t).1 := monotone_nat_of_le_succ fun t => by
    rcases (hstep t).1 with h | h <;> omega
  have hm2 : Monotone fun t => (s t).2 := monotone_nat_of_le_succ fun t => by
    rcases (hstep t).2 with h | h <;> omega
  have hub : ∀ N, ∃ t, N ≤ (s t).1 ∧ N ≤ (s t).2 := by
    intro N
    induction N with
    | zero => exact ⟨0, Nat.zero_le _, Nat.zero_le _⟩
    | succ N ih =>
      obtain ⟨t, h1, h2⟩ := ih
      obtain ⟨t', ht', hd⟩ := step2 t
      have h3 := hm1 ht'
      have h4 := hm2 ht'
      simp only at h3 h4
      refine ⟨t' + 1, ?_⟩
      rw [hs, e1 _ hd]
      exact ⟨by show N + 1 ≤ (s t').1 + 1; omega, by show N + 1 ≤ (s t').2 + 1; omega⟩
  exact ⟨fun t => (s t).1, fun t => (s t).2,
    ⟨rfl, fun t => (hstep t).1, fun N => (hub N).imp fun _ h => h.1⟩,
    ⟨rfl, fun t => (hstep t).2, fun N => (hub N).imp fun _ h => h.2⟩, hap⟩

/-- The clock `⌊t B / S⌋`. -/
theorem isClock_div (B S : ℕ) (hB : 0 < B) (hBS : B ≤ S) : IsClock fun t => t * B / S := by
  have hS : 0 < S := by omega
  refine ⟨by simp, fun t => ?_, fun n => ⟨n * S, ?_⟩⟩
  · have h1 : t * B / S ≤ (t + 1) * B / S := Nat.div_le_div_right (by nlinarith)
    have h2 : (t + 1) * B / S ≤ t * B / S + 1 := by
      rw [← Nat.add_div_right _ hS]
      exact Nat.div_le_div_right (by nlinarith)
    show (t + 1) * B / S = t * B / S ∨ (t + 1) * B / S = t * B / S + 1
    omega
  · show n ≤ n * S * B / S
    rw [Nat.le_div_iff_mul_le hS]
    nlinarith [Nat.zero_le (n * S)]

/-- **Two linear drifts of the same sign can be kept within a bounded distance.** -/
theorem close_clocks (x y : ℕ → ℤ) (P Q : ℕ) (α β C₁ C₂ : ℤ) (hP : 0 < P) (hQ : 0 < Q)
    (hx : ∀ t, |P * x t - α * t| ≤ C₁) (hy : ∀ t, |Q * y t - β * t| ≤ C₂)
    (hsg : SignType.sign α = SignType.sign β) :
    ∃ (a b : ℕ → ℕ) (M : ℕ), IsClock a ∧ IsClock b ∧ ∀ t, |x (a t) - y (b t)| ≤ M := by
  obtain ⟨A, B, hA, hB, hAB⟩ : ∃ A B : ℕ, 0 < A ∧ 0 < B ∧ α * Q * B = β * P * A := by
    rcases lt_trichotomy α 0 with h | h | h
    · have hb : β < 0 := by rw [sign_neg h] at hsg; exact sign_eq_neg_one_iff.1 hsg.symm
      refine ⟨α.natAbs * Q, β.natAbs * P, by have := Int.natAbs_pos.2 h.ne; positivity,
        by have := Int.natAbs_pos.2 hb.ne; positivity, ?_⟩
      push_cast
      rw [abs_of_neg h, abs_of_neg hb]; ring
    · have hb : β = 0 := by rw [h, sign_zero] at hsg; exact sign_eq_zero_iff.1 hsg.symm
      exact ⟨1, 1, one_pos, one_pos, by rw [h, hb]; ring⟩
    · have hb : 0 < β := by rw [sign_pos h] at hsg; exact sign_eq_one_iff.1 hsg.symm
      refine ⟨α.natAbs * Q, β.natAbs * P, by have := Int.natAbs_pos.2 h.ne'; positivity,
        by have := Int.natAbs_pos.2 hb.ne'; positivity, ?_⟩
      push_cast
      rw [abs_of_pos h, abs_of_pos hb]; ring
  set S := A + B with hS
  set K : ℤ := S * (Q * C₁ + P * C₂) + Q * |α| * S + P * |β| * S with hK
  refine ⟨fun t => t * B / S, fun t => t * A / S, K.toNat, isClock_div B S hB (by omega),
    isClock_div A S hA (by omega), fun t => ?_⟩
  refine le_trans ?_ (Int.self_le_toNat K)
  set u := t * B / S with hu
  set v := t * A / S with hv
  have r1 : (S * u + t * B % S : ℤ) = t * B := by
    have := Nat.div_add_mod (t * B) S; rw [← hu] at this; exact_mod_cast this
  have r2 : (S * v + t * A % S : ℤ) = t * A := by
    have := Nat.div_add_mod (t * A) S; rw [← hv] at this; exact_mod_cast this
  have hSp : (0 : ℤ) < S := by exact_mod_cast (show 0 < S by omega)
  have r1a := Int.emod_nonneg (t * B : ℤ) hSp.ne'
  have r1b := Int.emod_lt_of_pos (t * B : ℤ) hSp
  have r2a := Int.emod_nonneg (t * A : ℤ) hSp.ne'
  have r2b := Int.emod_lt_of_pos (t * A : ℤ) hSp
  generalize (t * B % S : ℤ) = r at r1 r1a r1b
  generalize (t * A % S : ℤ) = r' at r2 r2a r2b
  have hPz : (0 : ℤ) < P := by exact_mod_cast hP
  have hQz : (0 : ℤ) < Q := by exact_mod_cast hQ
  have key : (S : ℤ) * P * Q * (x u - y v) =
      S * (Q * (P * x u - α * u)) - S * (P * (Q * y v - β * v)) - Q * α * r + P * β * r' := by
    linear_combination (Q * α : ℤ) * r1 - (P * β : ℤ) * r2 + (t : ℤ) * hAB
  have b1 : |(S : ℤ) * (Q * (P * x u - α * u))| ≤ S * (Q * C₁) := by
    rw [abs_mul, abs_mul, abs_of_pos hSp, abs_of_pos hQz]
    have := hx u; gcongr
  have b2 : |(S : ℤ) * (P * (Q * y v - β * v))| ≤ S * (P * C₂) := by
    rw [abs_mul, abs_mul, abs_of_pos hSp, abs_of_pos hPz]
    have := hy v; gcongr
  have b3 : |(Q : ℤ) * α * r| ≤ Q * |α| * S := by
    rw [abs_mul, abs_mul, abs_of_pos hQz, abs_of_nonneg r1a]
    gcongr
  have b4 : |(P : ℤ) * β * r'| ≤ P * |β| * S := by
    rw [abs_mul, abs_mul, abs_of_pos hPz, abs_of_nonneg r2a]
    gcongr
  have b5 : |(S : ℤ) * P * Q * (x u - y v)| ≤ K := by
    rw [key, hK]
    rw [abs_le] at *
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]
  refine le_trans ?_ b5
  rw [abs_mul]
  have : (1 : ℤ) ≤ |(S : ℤ) * P * Q| := by
    have h3 := mul_pos (mul_pos hSp hPz) hQz
    rw [abs_of_pos h3]; exact h3
  exact le_mul_of_one_le_left (abs_nonneg _) this

end clocks

/-! ## 5. Under the register bound no algorithm solves every instance -/

/-- `model_async` **with the register bound** `Parts.RegBoundedOn` in its task: the same algorithms,
instances and measures. It was the model of the variant until 23 Dec 2026 (hub task #6247). -/
noncomputable def model_async_bounded_registers : Model :=
  Compose.composeArbitrary axes_async familyGoal true parts_async

/-- Success under the register bound is success at `model_async`. -/
theorem solves_of_bounded_registers (alg : model_async_bounded_registers.Algo)
    (w : GraphAgentInstance) (h : model_async_bounded_registers.Solves alg w) :
    model_async.Solves alg w :=
  ((RendezvousAsyncMemory.old_arbitrary_solves_iff axes_async familyGoal true parts_async rfl
    alg w).1 h).1

section refute

/-- **A solver has two agents.** -/
theorem agents_two_async (alg : model_async.Algo)
    (hsol : ∀ w, model_async.admits alg w → model_async.Solves alg w) :
    alg.1.program.agents = 2 := by
  have hk : 1 ≤ alg.1.program.agents := alg.1.program.hagents
  have hS : RendezvousAsyncMemory.task axes_async parts_async alg.1 _ :=
    hsol (cinst (rg 1) (rg_inv 1) (re 1) _ hk (fun _ => 0) (fun i => i.val + 1))
      ⟨rfl, cinst_ok_async (rg 1) _ (re 1) _ hk _ _
        (fun i j hij => Fin.ext (Nat.succ_injective hij)) (fun _ => Nat.succ_pos _) (ring_conn 1)⟩
  exact hS.2.2.2.1 rfl

variable (alg : model_async_bounded_registers.Algo)
  (hsol : ∀ w, model_async_bounded_registers.admits alg w →
    model_async_bounded_registers.Solves alg w)
include hsol

/-- What a solver does on a ring with two distinct positive labels. -/
theorem solves_ring (h : alg.1.program.agents = 2) (m : ℕ) [NeZero m] (st : Fin 2 → ℤ)
    (lab : Fin 2 → ℕ) (hinj : Function.Injective lab) (hpos : ∀ i, 0 < lab i) :
    parts_async.graphTask axes_async alg.1 (ringW m st lab)
      (fun e => parts_async.read alg.1 (ringW m st lab) e) :=
  hsol _ ⟨h.symm, cinst_ok_async _ _ _ _ _ _ _ hinj hpos (ring_conn m)⟩

/-- **At most one label does not drift linearly**: two labels that move for ever are kept off one
node, so the register bound of the instance covers their whole solo runs. -/
theorem lin_or_lin {la lb : ℕ} (hla : 0 < la) (hlb : 0 < lb) (hab : la ≠ lb) :
    Lin alg.1.program la ∨ Lin alg.1.program lb := by
  have h := agents_two_async alg fun w hw => solves_of_bounded_registers alg w (hsol w hw)
  set p := alg.1.program with hp
  by_contra hcon
  push Not at hcon
  have hmove : ∀ ℓ, ¬ Lin p ℓ → ∀ T, ∃ t, T ≤ t ∧ Z p ℓ (t + 1) ≠ Z p ℓ t := by
    intro ℓ hℓ T
    by_contra hc
    push Not at hc
    exact hℓ (lin_of_stops p ℓ T hc)
  let st : Fin 2 → ℤ := fun i => if i = 0 then 0 else 1
  let lab : Fin 2 → ℕ := fun i => if i = 0 then la else lb
  have dich : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have hinj : Function.Injective lab := by
    intro i j hij
    rcases dich i with rfl | rfl <;> rcases dich j with rfl | rfl <;> simp_all [lab]
  have hpos : ∀ i, 0 < lab i := by
    intro i
    rcases dich i with rfl | rfl <;> simp [lab, hla, hlb]
  obtain ⟨a, b, ha, hb, hap⟩ := avoid_clocks (fun t => 3 * 0 + Z p la t)
    (fun t => 3 * 1 + Z p lb t) (3 * (2 : ℕ)) (by norm_num)
    (fun t => by simpa using abs_Z_succ p la t) (fun t => by simpa using abs_Z_succ p lb t)
    (fun T => by simpa using hmove la hcon.1 T) (fun T => by simpa using hmove lb hcon.2 T)
    (by
      show ¬ (3 * (2 : ℕ) : ℤ) ∣ (3 * 0 + 0) - (3 * 1 + 0)
      norm_num)
  let c : Fin 2 → ℕ → ℕ := fun i => if i = 0 then a else b
  have hc : ∀ i, IsClock (c i) := by
    intro i
    rcases dich i with rfl | rfl
    · exact ha
    · exact hb
  obtain ⟨E, hf, h0, hok, hfol, hrun⟩ := ring_run p h 2 st lab c hc hap
  obtain ⟨-, ⟨-, B, hB⟩, -, -, -⟩ := solves_ring alg hsol h 2 st lab hinj hpos
  refine hcon.1 (lin_of_bounded p la B fun n => ?_)
  obtain ⟨t, ht⟩ := ha.surj n
  let i : Fin p.agents := Fin.cast h.symm 0
  have hr := (hrun t i).2
  have hr' : ((E.conf t i).1.2 : p.Mem 2) = (solo 2 p la n).2.1 := by
    rw [hr]
    show (solo 2 p la (a t)).2.1 = _
    rw [ht]
  refine hB ⟨(solo 2 p la n).2.1.reg, ⟨h, E, t, i, hf, h0, hok, fun s _ => hfol s i,
    fun hcov => absurd hcov.1 (by decide), ?_⟩, rfl⟩
  exact congrArg (fun l : p.Mem 2 => l.reg) hr'

/-- **Two labels do not drift in the same direction**: they would be kept apart on a long ring. -/
theorem sign_ne {la lb : ℕ} (hla : 0 < la) (hlb : 0 < lb) (hab : la ≠ lb) (P Q : ℕ)
    (α β C₁ C₂ : ℤ) (hP : 0 < P) (hQ : 0 < Q)
    (hx : ∀ t, |P * Z alg.1.program la t - α * t| ≤ C₁)
    (hy : ∀ t, |Q * Z alg.1.program lb t - β * t| ≤ C₂) :
    SignType.sign α ≠ SignType.sign β := by
  intro hsg
  have h := agents_two_async alg fun w hw => solves_of_bounded_registers alg w (hsol w hw)
  set p := alg.1.program with hp
  obtain ⟨a, b, M, ha, hb, hM⟩ := close_clocks _ _ P Q α β C₁ C₂ hP hQ hx hy hsg
  let st : Fin 2 → ℤ := fun i => if i = 0 then 0 else M + 2
  let lab : Fin 2 → ℕ := fun i => if i = 0 then la else lb
  let c : Fin 2 → ℕ → ℕ := fun i => if i = 0 then a else b
  have dich : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have hinj : Function.Injective lab := by
    intro i j hij
    rcases dich i with rfl | rfl <;> rcases dich j with rfl | rfl <;> simp_all [lab]
  have hpos : ∀ i, 0 < lab i := by
    intro i
    rcases dich i with rfl | rfl <;> simp [lab, hla, hlb]
  have hc : ∀ i, IsClock (c i) := by
    intro i
    rcases dich i with rfl | rfl
    · exact ha
    · exact hb
  have : NeZero (2 * (M + 2)) := ⟨by omega⟩
  -- the agents are apart, also from one round to the next
  have far : ∀ u v : ℤ, |u - v| ≤ M + 1 →
      ¬ (3 * (2 * (M + 2) : ℕ) : ℤ) ∣ (3 * 0 + u) - (3 * (M + 2) + v) := by
    intro u v huv hd
    rw [abs_le] at huv
    have h1 := Int.le_of_dvd (a := 3 * (2 * (M + 2) : ℕ))
      (b := -((3 * 0 + u) - (3 * (M + 2) + v))) (by omega) ((dvd_neg).2 hd)
    push_cast at h1
    omega
  have hb1 : ∀ t, |Z p la (a t) - Z p lb (b (t + 1))| ≤ M + 1 := by
    intro t
    have h1 := hM t
    rcases hb.2.1 t with h2 | h2
    · rw [h2]; linarith
    · have h3 := abs_Z_succ p lb (b t)
      rw [h2]
      rw [abs_le] at *
      constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]
  obtain ⟨E, hf, h0, hok, hfol, hrun⟩ := ring_run p h (2 * (M + 2)) st lab c hc
    (fun t => far (Z p la (a t)) (Z p lb (b t)) ((hM t).trans (by omega)))
  obtain ⟨-, -, -, -, hread⟩ := solves_ring alg hsol h (2 * (M + 2)) st lab hinj hpos
  obtain ⟨t, i, j, hij, hmeet⟩ := hread h E hf h0 hok
  -- agent `la` at round `t`, agent `lb` at round `t` or `t + 1`
  have hend : ∀ (i j : Fin p.agents) (t' : ℕ), Fin.cast h i = 0 → Fin.cast h j = 1 →
      (t' = t ∨ t' = t + 1) → ((E.conf t i).1.1 : Fin (3 * (2 * (M + 2)))) = (E.conf t' j).1.1 →
      False := by
    intro i j t' hi hj ht' heq
    have h1 := (hrun t i).1
    have h2 := (hrun t' j).1
    rw [hi] at h1
    rw [hj] at h2
    have h3 := node_inj ((re _).injective (h1.symm.trans (heq.trans h2)))
    refine far (Z p la (a t)) (Z p lb (b t')) ?_ h3
    rcases ht' with rfl | rfl
    · have := hM t'; linarith
    · exact hb1 t
  have hij' : Fin.cast h i ≠ Fin.cast h j := fun hh => hij (Fin.cast_injective h hh)
  rcases dich (Fin.cast h i) with hi | hi <;> rcases dich (Fin.cast h j) with hj | hj
  · exact hij' (hi.trans hj.symm)
  · rcases hmeet with hm | ⟨hm, -⟩
    · exact hend i j t hi hj (Or.inl rfl) hm
    · exact hend i j (t + 1) hi hj (Or.inr rfl) hm
  · rcases hmeet with hm | ⟨-, hm⟩
    · exact hend j i t hj hi (Or.inl rfl) hm.symm
    · exact hend j i (t + 1) hj hi (Or.inr rfl) hm
  · exact hij' (hi.trans hj.symm)

omit hsol in
/-- **Under the register bound no algorithm solves every instance it admits.** -/
theorem no_solver : ¬ ∀ w, model_async_bounded_registers.admits alg w →
    model_async_bounded_registers.Solves alg w := by
  classical
  intro hsol
  let cls : Fin 5 → Option SignType := fun i =>
    if h : Lin alg.1.program (i.val + 1) then some (SignType.sign h.choose_spec.choose) else none
  obtain ⟨i, j, hij, hcls⟩ := Fintype.exists_ne_map_eq_of_card_lt cls (by decide)
  have hne : i.val + 1 ≠ j.val + 1 := fun h => hij (Fin.ext (Nat.succ_injective h))
  by_cases hi : Lin alg.1.program (i.val + 1) <;> by_cases hj : Lin alg.1.program (j.val + 1)
  · have h1 : cls i = some _ := dite_eq_left hi
    have h2 : cls j = some _ := dite_eq_left hj
    rw [h1, h2] at hcls
    obtain ⟨C₁, hP, hx⟩ := hi.choose_spec.choose_spec
    obtain ⟨C₂, hQ, hy⟩ := hj.choose_spec.choose_spec
    exact sign_ne alg hsol (Nat.succ_pos _) (Nat.succ_pos _) hne _ _ _ _ C₁ C₂ hP hQ hx hy
      (Option.some.inj hcls)
  · have h1 : cls i = some _ := dite_eq_left hi
    have h2 : cls j = none := dite_eq_right hj
    rw [h1, h2] at hcls; exact absurd hcls (by simp)
  · have h1 : cls i = none := dite_eq_right hi
    have h2 : cls j = some _ := dite_eq_left hj
    rw [h1, h2] at hcls; exact absurd hcls (by simp)
  · exact (lin_or_lin alg hsol (Nat.succ_pos _) (Nat.succ_pos _) hne).elim hi hj

end refute

/-! ## 6. The quartic lower bound -/

section lower

/-- **[Pattanayak2026Rendezvous] Theorem 1.1(a) under fair atomic rounds**: for every algorithm
for two agents (a solver or not), any two distinct positive labels and every `q = d + 1 ≥ 3`, a
connected graph on `4 q` nodes on which the fully synchronous run, which is fair, has neither a
node meeting nor a swap before round `T`, `2 T < |E| (|E| - (q - 1))`, `|E| = q (q - 1) / 2`. -/
theorem async_lower (alg : model_async.Algo) (hal : alg.1.program.agents = 2) {d : ℕ}
    (hd : 2 ≤ d) {la lb : ℕ} (hla : 0 < la) (hlb : 0 < lb) (hab : la ≠ lb) (T : ℕ)
    (hT : 2 * T < (edges (d + 1)).card * ((edges (d + 1)).card - d)) :
    ∃ w, model_async.admits alg w ∧ model_async.size w = 4 * (d + 1) ∧
      (¬ model_async.timeBounded alg w ∨ T ≤ model_async.time alg w) := by
  obtain ⟨g, hinv, e, hconn, f0, f1⟩ := exists_hard_cover alg.1.program hd la lb T hT
  let st : Fin 2 → Bool × ZMod 2 := fun i => if i = 0 then (false, 0) else (true, 0)
  let lab : Fin 2 → ℕ := fun i => if i = 0 then la else lb
  have dich : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have hinj : Function.Injective lab := by
    intro i j hij
    rcases dich i with rfl | rfl <;> rcases dich j with rfl | rfl <;> simp_all [lab]
  have hpos : ∀ i, 0 < lab i := by
    intro i
    rcases dich i with rfl | rfl <;> simp [lab, hla, hlb]
  let w := cinst g hinv e 2 (by norm_num) st lab
  refine ⟨w, ⟨hal.symm, cinst_ok_async g hinv e 2 _ st lab hinj hpos hconn⟩, rfl, ?_⟩
  by_cases hb : model_async.timeBounded alg w
  swap
  · exact Or.inl hb
  right
  have hb' : ∃ h : alg.1.program.agents = w.team, ∃ t,
      parts_async.EpochTimeBound axes_async alg.1 w h t := hb
  obtain ⟨hteam, hex⟩ := hb'
  have hspec : parts_async.EpochTimeBound axes_async alg.1 w hteam
      (leastTime (parts_async.EpochTimeBound axes_async alg.1 w)) := by
    classical
    unfold leastTime
    rw [dite_eq_left hteam, dite_eq_left hex]
    exact @Nat.find_spec _ (fun _ => Classical.propDecidable _) hex
  show T ≤ leastTime (parts_async.EpochTimeBound axes_async alg.1 w)
  by_contra hlt
  generalize leastTime (parts_async.EpochTimeBound axes_async alg.1 w) = t0 at hspec hlt
  let p := alg.1.program
  have h2 : p.agents = 2 := hal
  have hne : Nonempty (Fin p.agents) := ⟨⟨0, p.hagents⟩⟩
  -- the half of the graph in which each agent stays
  have half : ∀ (i : Fin 2) (t : ℕ), t ≤ T →
      (fib g (X d p (lab i)) (st i) t).1 = decide (i = 1) := by
    intro i t ht
    rcases dich i with rfl | rfl
    · exact f0 t ht
    · exact f1 t ht
  have sepF : ∀ i j : Fin 2, decide (i = 1) = decide (j = 1) → i = j := by decide
  have hapart := sync_apart g hinv e 2 (by norm_num) st lab p hteam T (fun t ht i j hij heq =>
    hij (sepF i j (by
      rw [← half i t ht, ← half j t ht]; exact congrArg (fun z => z.1.1) heq)))
  have hside : ∀ t ≤ T, ∀ i : Fin p.agents,
      (e.symm (syncConf g hinv e 2 (by norm_num) st lab p hteam t i).1.1).1.1 =
        decide (Fin.cast h2 i = 1) := by
    intro t ht i
    have := (sync_solo g hinv e 2 (by norm_num) st lab p hteam t
      (fun s hs => hapart s (by omega)) i).1
    exact (congrArg (fun z => (e.symm z).1.1) this).trans
      ((congrArg (fun z => z.1.1) (e.symm_apply_apply _)).trans (half _ t ht))
  obtain ⟨r, hr, i, j, -, -, hij, hmeet⟩ := hspec
    (schedExec g hinv e 2 (by norm_num) st lab p hteam fun _ => Set.univ)
    (fun i t => ⟨t, le_rfl, Set.mem_univ i⟩) rfl
    (schedExec_ok g hinv e 2 (by norm_num) st lab p hteam _) t0
    ((epochsBy_fsync _ (fun _ => rfl) _ _).2 le_rfl)
  have hfin : ∀ t' ≤ T, ((syncConf g hinv e 2 (by norm_num) st lab p hteam r i).1.1 : Fin _) =
      (syncConf g hinv e 2 (by norm_num) st lab p hteam t' j).1.1 → False := by
    intro t' ht' heq
    have h1 := hside r (by omega) i
    have h2' := hside t' ht' j
    have h3 := congrArg (fun z => (e.symm z).1.1) heq
    exact hij (Fin.cast_injective h2 (sepF _ _ (h1.symm.trans (h3.trans h2'))))
  rcases hmeet with hm | ⟨hm, -⟩
  · exact hfin r (by omega) hm
  · exact hfin (r + 1) (by omega) hm

/-- The quartic bound for every algorithm for two agents, solver or not, on the sizes
`4 (N + 4)`, with the constant `8192`. -/
theorem async_lower_quartic (alg : model_async.Algo) (hal : alg.1.program.agents = 2) (N : ℕ) :
    ∃ w, model_async.admits alg w ∧ model_async.size w = 4 * (N + 4) ∧
      (¬ model_async.timeBounded alg w ∨
        model_async.size w ^ 4 ≤ 8192 * model_async.time alg w + 8192) := by
  have hE := card_edges (N + 4)
  set E := (edges (N + 4)).card with hEd
  have hE' : 2 * E = (N + 4) * (N + 3) := hE
  obtain ⟨β, hβ⟩ : ∃ β, E = β + (N + 3) := ⟨E - (N + 3), by
    have : (N + 3) * 2 ≤ 2 * E := by rw [hE']; nlinarith
    omega⟩
  have hβ2 : 2 * β = (N + 3) * (N + 2) := by
    have : 2 * β + 2 * (N + 3) = (N + 4) * (N + 3) := by rw [← hE', hβ]; ring
    nlinarith
  have hT : 2 * ((N + 4) ^ 4 / 32) < E * (E - (N + 3)) := by
    have h1 : 4 * (E * β) = (N + 4) * (N + 3) * ((N + 3) * (N + 2)) := by
      rw [← hE', ← hβ2]; ring
    have h2 : (N + 4) ^ 4 < 4 * ((N + 4) * (N + 3) * ((N + 3) * (N + 2))) := by
      ring_nf; nlinarith [Nat.zero_le N, Nat.zero_le (N ^ 2), Nat.zero_le (N ^ 3)]
    have h3 := Nat.div_mul_le_self ((N + 4) ^ 4) 32
    rw [show E - (N + 3) = β by omega]
    omega
  obtain ⟨w, hw, hsize, ht⟩ := async_lower alg hal (d := N + 3) (by omega) one_pos
    (show 0 < 2 by norm_num) (by norm_num) ((N + 4) ^ 4 / 32) hT
  refine ⟨w, hw, hsize, ht.imp id fun ht => ?_⟩
  rw [hsize, show (4 * (N + 3 + 1)) ^ 4 = 256 * (N + 4) ^ 4 by ring]
  have h3 := Nat.lt_div_mul_add (a := (N + 4) ^ 4) (show 0 < 32 by norm_num)
  omega

end lower

/-! ## 7. A walk that visits every node of every graph with at most `N` nodes -/

section universal

/-- The port tables on `n` nodes with degrees at most `N`: a finite type. -/
abbrev PT (n N : ℕ) : Type := (Fin n → Fin (N + 1)) × (Fin n → Fin (N + 1) → Fin n)

/-- One instruction `q`: leave by the port `q` modulo the degree. -/
def stp {n N : ℕ} (x : PT n N) (v : Fin n) (q : ℕ) : Fin n :=
  if h : q % (x.1 v).val < (x.1 v).val then
    x.2 v ⟨q % (x.1 v).val, h.trans (x.1 v).isLt⟩ else v

/-- The walk `L` from `s` visits `v`. -/
def Visits {n N : ℕ} (x : PT n N) (L : List ℕ) (s v : Fin n) : Prop :=
  ∃ j ≤ L.length, (L.take j).foldl (stp x) s = v

/-- Appending instructions cannot lose a visit: if `h : Visits x L s v`, then
the walk `L` starting at `s` reaches `v` after a prefix `L.take j` with
`j ≤ L.length`, and the same `j` and prefix witness `Visits x (L ++ L') s v`
for every list `L'`, since `j ≤ (L ++ L').length` and `(L ++ L').take j =
L.take j`. The list `L'` is unrestricted. -/
theorem Visits.append {n N : ℕ} {x : PT n N} {L : List ℕ} {s v : Fin n} (h : Visits x L s v)
    (L' : List ℕ) : Visits x (L ++ L') s v := by
  obtain ⟨j, hj, hv⟩ := h
  exact ⟨j, by rw [List.length_append]; omega, by rw [List.take_append_of_le_length hj]; exact hv⟩

/-- **A universal walk**: one non-empty list of instructions visits every node, from every start,
of every connected table with at most `N` nodes. -/
theorem exists_walk (N : ℕ) : ∃ L : List ℕ, 0 < L.length ∧ ∀ n ≤ N, ∀ x : PT n N,
    (∀ s v, ∃ l : List ℕ, l.foldl (stp x) s = v) → ∀ s v, Visits x L s v := by
  classical
  have key : ∀ S : Finset (Σ n : Fin (N + 1), PT n.val N × Fin n.val × Fin n.val),
      ∃ L : List ℕ, ∀ y ∈ S, (∀ s v, ∃ l : List ℕ, l.foldl (stp y.2.1) s = v) →
        Visits y.2.1 L y.2.2.1 y.2.2.2 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨[], fun y hy => absurd hy (Finset.notMem_empty _)⟩
    | insert y S _ ih =>
      obtain ⟨L, hL⟩ := ih
      by_cases hc : ∀ s v, ∃ l : List ℕ, l.foldl (stp y.2.1) s = v
      · obtain ⟨l, hl⟩ := hc (L.foldl (stp y.2.1) y.2.2.1) y.2.2.2
        refine ⟨L ++ l, fun z hz hcz => ?_⟩
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact ⟨(L ++ l).length, le_rfl, by rw [List.take_length, List.foldl_append, hl]⟩
        · exact (hL z hz hcz).append l
      · refine ⟨L, fun z hz hcz => ?_⟩
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact absurd hcz hc
        · exact hL z hz hcz
  obtain ⟨L, hL⟩ := key Finset.univ
  refine ⟨L ++ [0], by simp, fun n hn x hc s v => ?_⟩
  exact (hL ⟨⟨n, by omega⟩, x, s, v⟩ (Finset.mem_univ _) hc).append [0]

variable {n D : ℕ} (G : PortGraph (Fin n) D)

/-- One instruction on a port graph. -/
def go (v : Fin n) (q : ℕ) : Fin n :=
  if h : q % G.degree v < G.degree v then G.nbr v ⟨q % G.degree v, h.trans_le (G.degree_le v)⟩
  else v

/-- A node has at most `n` ports. -/
theorem degree_le_card (v : Fin n) : G.degree v ≤ n := by
  have := Fintype.card_le_of_injective
    (fun i : Fin (G.degree v) => G.nbr v ⟨i.val, i.isLt.trans_le (G.degree_le v)⟩) (by
      intro i j hij
      by_contra hne
      exact G.nbr_inj v _ _ i.isLt j.isLt
        (fun h => hne (by simpa [Fin.ext_iff] using h)) hij)
  simpa using this

/-- **The universal walk on a connected port graph.** -/
theorem walk_visits {N : ℕ} (hn : n ≤ N) {L : List ℕ}
    (hL : ∀ n ≤ N, ∀ x : PT n N, (∀ s v, ∃ l : List ℕ, l.foldl (stp x) s = v) →
      ∀ s v, Visits x L s v)
    (H : SimpleGraph (Fin n))
    (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)
    (hconn : H.Connected) (s v : Fin n) :
    ∃ j ≤ L.length, (L.take j).foldl (go G) s = v := by
  let x : PT n N :=
    (fun v => ⟨G.degree v, by have := degree_le_card G v; omega⟩,
      fun v q => if h : q.val < G.degree v then G.nbr v ⟨q.val, h.trans_le (G.degree_le v)⟩ else v)
  have hgo : stp x = go G := by
    funext v q
    unfold stp go
    by_cases h : q % G.degree v < G.degree v
    · refine (dite_eq_left (show q % (x.1 v).val < (x.1 v).val from h)).trans ?_
      refine (dite_eq_left (show q % G.degree v < G.degree v from h)).trans ?_
      rw [dite_eq_left h]
    · refine (dite_eq_right (show ¬ q % (x.1 v).val < (x.1 v).val from h)).trans ?_
      rw [dite_eq_right h]
  have hreach : ∀ s v, ∃ l : List ℕ, l.foldl (stp x) s = v := by
    rw [hgo]
    intro s v
    obtain ⟨wk⟩ := hconn.preconnected s v
    induction wk with
    | nil => exact ⟨[], rfl⟩
    | cons hadj _ ih =>
      obtain ⟨q, hq, hqb⟩ := (compat _ _).1 hadj
      obtain ⟨l, hl⟩ := ih
      refine ⟨q.val :: l, ?_⟩
      rw [List.foldl_cons, ← hl]
      congr 1
      unfold go
      have hm := Nat.mod_eq_of_lt hq
      rw [dite_eq_left (by rw [hm]; exact hq), ← hqb]
      congr 1
      exact Fin.ext hm
  have := hL n hn x hreach s v
  unfold Visits at this
  rwa [hgo] at this

end universal

/-! ## 8. The known-bound algorithm -/

section known

variable (L : List ℕ)

/-- The number of moves of the label `ℓ`: `(Λ + 1)^ℓ` rounds of the walk of length `Λ`. -/
def quota (ℓ : ℕ) : ℕ := L.length * (L.length + 1) ^ ℓ

/-- The action of the instruction `q` at a node of degree `δ`. -/
def act (δ D q : ℕ) : AgentAct (Fin D) :=
  if h : q % δ < δ ∧ q % δ < D then .leave ⟨q % δ, h.2⟩ else .stay

/-- **The program**: the label `ℓ` repeats the walk `L` for `quota ℓ` activations and then stays.
The register counts the activations. -/
def kbProgram : GraphAgentProgram where
  agents := 2
  hagents := by decide
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  usesReg := true
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, (0 : ℕ)⟩
  compute := fun D _ snap =>
    if snap.own.reg < quota L (snap.own.label.getD 0) then
      (0, { snap.own with reg := (snap.own.reg + 1 : ℕ) },
        act snap.degree D (L.getD (snap.own.reg % L.length) 0))
    else (0, snap.own, .stay)

/-- The program with an output channel that produces nothing. -/
def kbAlgorithm : GraphAgentAlgorithm where
  program := kbProgram L
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

/-- One activation of the label `ℓ`, on the node and the register. -/
def kbStep {n D : ℕ} (G : PortGraph (Fin n) D) (ℓ : ℕ) (x : Fin n × ℕ) : Fin n × ℕ :=
  if x.2 < quota L ℓ then (go G x.1 (L.getD (x.2 % L.length) 0), x.2 + 1) else x

variable {L} {w : GraphAgentInstance}

/-- The register of an agent. -/
def rv (c : Common.Configuration (graphAgentSystem w (kbProgram L)) (kbProgram L).stateType)
    (i : Fin (kbProgram L).agents) : ℕ := (c i).1.2.reg

/-- The node and the register of an agent. -/
def nr (c : Common.Configuration (graphAgentSystem w (kbProgram L)) (kbProgram L).stateType) (i : Fin (kbProgram L).agents) : Fin w.n × ℕ :=
  ((c i).1.1, rv c i)

/-- The engine moves an agent by one instruction. -/
theorem kb_move (adv : (graphAgentSystem w (kbProgram L)).Adv)
    (c : Fin (kbProgram L).agents → (graphAgentSystem w (kbProgram L)).Pos ×
      (graphAgentSystem w (kbProgram L)).Light) (i : Fin (kbProgram L).agents) (q : ℕ) :
    (graphAgentSystem w (kbProgram L)).move adv c i (act (w.G.degree (c i).1) w.D q) =
      go w.G (c i).1 q := by
  by_cases hd : q % w.G.degree (c i).1 < w.G.degree (c i).1
  · have h1 : act (w.G.degree (c i).1) w.D q =
        .leave ⟨q % w.G.degree (c i).1, hd.trans_le (w.G.degree_le _)⟩ :=
      dite_eq_left ⟨hd, hd.trans_le (w.G.degree_le _)⟩
    have h2 : go w.G (c i).1 q =
        w.G.nbr (c i).1 ⟨q % w.G.degree (c i).1, hd.trans_le (w.G.degree_le _)⟩ :=
      dite_eq_left hd
    rw [h1, h2]
    exact ite_eq_left hd
  · have h1 : act (w.G.degree (c i).1) w.D q = .stay := dite_eq_right fun h => hd h.1
    have h2 : go w.G (c i).1 q = (c i).1 := dite_eq_right hd
    rw [h1, h2]
    rfl

/-- **A run is the two solo walks, read at the activation counts**, wherever the agents are. -/
theorem kb_run (E : Common.RelaxedExecution (graphAgentSystem w (kbProgram L))
      ((kbProgram L).toAlgorithm w)) (hfol : ∀ t i, E.FollowsStep t i)
    (i : Fin (kbProgram L).agents) (ℓ : ℕ) (hl : (E.conf 0 i).1.2.label = some ℓ) (t : ℕ) :
    (E.conf t i).1.2.label = some ℓ ∧
      nr (E.conf t) i = (kbStep L w.G ℓ)^[clk E.sched i t] (nr (E.conf 0) i) := by
  induction t with
  | zero => exact ⟨hl, rfl⟩
  | succ t ih =>
    obtain ⟨ih1, ih2⟩ := ih
    by_cases hi : i ∈ E.sched t
    · rw [clk_succ_of_mem hi, Function.iterate_succ_apply', ← ih2]
      have hstep : E.conf (t + 1) i = Common.step (graphAgentSystem w (kbProgram L))
        ((kbProgram L).toAlgorithm w) (E.sched t) (E.adv t) (E.conf t) i := hfol t i
      have hpos := Common.step_active_position (graphAgentSystem w (kbProgram L))
        ((kbProgram L).toAlgorithm w) (E.sched t) (E.adv t) (E.conf t) hi
      have hlight := Common.step_active_light (graphAgentSystem w (kbProgram L))
        ((kbProgram L).toAlgorithm w) (E.sched t) (E.adv t) (E.conf t) hi
      rw [← hstep] at hpos hlight
      have hq : quota L ((E.conf t i).1.2.label.getD 0) = quota L ℓ := by rw [ih1]; rfl
      refine ⟨(congrArg (fun l => l.label) hlight).trans ih1, ?_⟩
      unfold nr kbStep
      by_cases hr : rv (E.conf t) i < quota L ℓ
      · have hc : ((kbProgram L).toAlgorithm w).compute (E.conf t i).2
            ((graphAgentSystem w (kbProgram L)).look (E.adv t) (fun j => (E.conf t j).1) i) =
            ((0 : Fin 1), { (E.conf t i).1.2 with reg := (rv (E.conf t) i + 1 : ℕ) },
              act (w.G.degree (E.conf t i).1.1) w.D
                (L.getD (rv (E.conf t) i % L.length) 0)) := by
          have h0 : (kbProgram L).compute w.D (E.conf t i).2
              ((graphAgentSystem w (kbProgram L)).look (E.adv t) (fun j => (E.conf t j).1) i) =
              _ := ite_eq_left (show rv (E.conf t) i <
                quota L ((E.conf t i).1.2.label.getD 0) by rw [hq]; exact hr)
          simp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed, h0]
          rfl
        rw [hc] at hpos hlight
        rw [ite_eq_left (show ((E.conf t i).1.1, rv (E.conf t) i).2 < quota L ℓ from hr)]
        refine Prod.ext ?_ (congrArg (fun l : (kbProgram L).Mem w.D => l.reg) hlight)
        refine hpos.trans ?_
        exact kb_move _ _ _ _
      · have hc : ((kbProgram L).toAlgorithm w).compute (E.conf t i).2
            ((graphAgentSystem w (kbProgram L)).look (E.adv t) (fun j => (E.conf t j).1) i) =
            ((0 : Fin 1), (E.conf t i).1.2, .stay) := by
          have h0 : (kbProgram L).compute w.D (E.conf t i).2
              ((graphAgentSystem w (kbProgram L)).look (E.adv t) (fun j => (E.conf t j).1) i) =
              _ := ite_eq_right (show ¬ rv (E.conf t) i <
                quota L ((E.conf t i).1.2.label.getD 0) by rw [hq]; exact hr)
          simp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed, h0]
          rfl
        rw [hc] at hpos hlight
        rw [ite_eq_right (show ¬ ((E.conf t i).1.1, rv (E.conf t) i).2 < quota L ℓ from hr)]
        exact Prod.ext hpos (congrArg (fun l : (kbProgram L).Mem w.D => l.reg) hlight)
    · have hst := Common.RelaxedExecution.inactive_unchanged (hfol t i) hi
      rw [clk_succ_of_notMem hi, ← ih2]
      exact ⟨by rw [hst]; exact ih1, by unfold nr rv; rw [hst]⟩

variable {n D : ℕ} (G : PortGraph (Fin n) D) (ℓ : ℕ) (s : Fin n)

/-- The register after `r` activations. -/
theorem kb_reg (r : ℕ) : ((kbStep L G ℓ)^[r] (s, 0)).2 = min r (quota L ℓ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', kbStep]
    split_ifs with h
    · show ((kbStep L G ℓ)^[r] (s, 0)).2 + 1 = _
      omega
    · omega

/-- After its quota the agent stays. -/
theorem kb_min (r : ℕ) : (kbStep L G ℓ)^[r] (s, 0) =
    (kbStep L G ℓ)^[min r (quota L ℓ)] (s, 0) := by
  induction r with
  | zero => simp
  | succ r ih =>
    by_cases h : r < quota L ℓ
    · rw [min_eq_left (show r + 1 ≤ quota L ℓ from h)]
    · rw [Function.iterate_succ_apply', kbStep, ite_eq_right (by rw [kb_reg]; omega), ih,
        min_eq_right (by omega), min_eq_right (by omega)]

/-- Within its quota the agent executes the walk again and again. -/
theorem kb_walk (k j : ℕ) (hj : j ≤ L.length) (hk : k * L.length + j ≤ quota L ℓ) :
    ((kbStep L G ℓ)^[k * L.length + j] (s, 0)).1 =
      (L.take j).foldl (go G) ((kbStep L G ℓ)^[k * L.length] (s, 0)).1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hr := kb_reg (L := L) G ℓ s (k * L.length + j)
    rw [min_eq_left (by omega)] at hr
    rw [← add_assoc, Function.iterate_succ_apply', kbStep, ite_eq_left (by rw [hr]; omega)]
    show go G _ _ = _
    rw [ih (by omega) (by omega), hr, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega),
      List.take_succ_eq_append_getElem (by omega), List.foldl_append, List.foldl_cons,
      List.foldl_nil, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

/-- **The agents meet at a node**: the agent of the larger label repeats the walk more often than
the other agent moves, so the other agent is at rest during one of the repetitions. -/
theorem kb_meet (hΛ : 0 < L.length)
    (hvis : ∀ s v, ∃ j ≤ L.length, (L.take j).foldl (go G) s = v) {la lb : ℕ} (hab : la < lb)
    (sa sb : Fin n) (a b : ℕ → ℕ) (ha : IsClock a) (hb : IsClock b) :
    ∃ t, ((kbStep L G la)^[a t] (sa, 0)).1 = ((kbStep L G lb)^[b t] (sb, 0)).1 := by
  set K := (L.length + 1) ^ lb with hK
  have hq : quota L la < K := by
    have h1 : (L.length + 1) ^ (la + 1) ≤ K := Nat.pow_le_pow_right (by omega) hab
    have h2 : 0 < (L.length + 1) ^ la := by positivity
    unfold quota
    rw [pow_succ] at h1
    nlinarith
  have hqb : quota L lb = K * L.length := Nat.mul_comm _ _
  choose τ hτ using fun k => hb.surj (k * L.length)
  have hτm : ∀ k, τ k ≤ τ (k + 1) := by
    intro k
    by_contra hlt
    have := hb.mono (show τ (k + 1) ≤ τ k by omega)
    rw [hτ, hτ, Nat.succ_mul] at this
    omega
  let φ : ℕ → ℕ := fun k => min (a (τ k)) (quota L la)
  have hφ : ∀ k, φ k ≤ φ (k + 1) := fun k => min_le_min_right _ (ha.mono (hτm k))
  obtain ⟨k, hk, hkφ⟩ : ∃ k < K, φ (k + 1) = φ k := by
    by_contra hcon
    push Not at hcon
    have : ∀ k ≤ K, k ≤ φ k := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have h1 := ih (by omega)
        have h2 := hcon k (by omega)
        have h3 := hφ k
        omega
    have h1 := this K le_rfl
    have h2 : φ K ≤ quota L la := min_le_right _ _
    omega
  obtain ⟨j, hj, hjv⟩ := hvis ((kbStep L G lb)^[k * L.length] (sb, 0)).1
    ((kbStep L G la)^[φ k] (sa, 0)).1
  obtain ⟨t0, ht0⟩ := hb.surj (k * L.length + j)
  obtain ⟨t, h1, h2, h3⟩ : ∃ t, τ k ≤ t ∧ t ≤ τ (k + 1) ∧ b t = k * L.length + j := by
    have hk1 := hτ (k + 1)
    rw [Nat.succ_mul] at hk1
    rcases Nat.lt_or_ge t0 (τ k) with h | h
    · have := hb.mono h.le
      rw [ht0, hτ] at this
      exact ⟨τ k, le_rfl, hτm k, by rw [hτ]; omega⟩
    · rcases Nat.lt_or_ge (τ (k + 1)) t0 with h' | h'
      · have := hb.mono h'.le
        rw [ht0, hk1] at this
        exact ⟨τ (k + 1), hτm k, le_rfl, by rw [hk1]; omega⟩
      · exact ⟨t0, h, h', ht0⟩
  refine ⟨t, ?_⟩
  have hφt : min (a t) (quota L la) = φ k := by
    have h4 : φ k ≤ min (a t) (quota L la) := min_le_min_right _ (ha.mono h1)
    have h5 : min (a t) (quota L la) ≤ φ (k + 1) := min_le_min_right _ (ha.mono h2)
    omega
  rw [kb_min, hφt, h3, kb_walk G lb sb k j hj ?_, hjv]
  rw [hqb]
  calc k * L.length + j ≤ k * L.length + L.length := by omega
    _ = (k + 1) * L.length := by ring
    _ ≤ K * L.length := Nat.mul_le_mul_right _ hk

end known

/-- The parts of the known-bound model. -/
noncomputable abbrev partsKB : Parts :=
  { parts_async with knowledge :=
      MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.BoundN.meaning }

/-- The axes of the known-bound model. -/
abbrev axesKB : GraphAgentAxes := { axes_async with knowledge := .boundN }

/-- The program solves every well-formed instance with two agents on which its walk visits every
node. -/
theorem kb_solves (L : List ℕ) (hΛ : 0 < L.length) (w : GraphAgentInstance) (hteam : w.team = 2)
    (hok : partsKB.arbitraryInstanceOk axesKB w)
    (hvis : ∀ s v, ∃ j ≤ L.length, (L.take j).foldl (go w.G) s = v) :
    partsKB.graphTask axesKB (kbAlgorithm L) w (fun e => partsKB.read (kbAlgorithm L) w e) := by
  have hinj : Function.Injective w.labels := hok.2.1
  have hrun : ∀ (h : (kbProgram L).agents = w.team)
      (E : Common.RelaxedExecution (graphAgentSystem w (kbProgram L))
        ((kbProgram L).toAlgorithm w)),
      E.conf 0 = partsKB.initialConf w (kbProgram L) h → partsKB.execOk axesKB w h E →
      ∀ t i, nr (E.conf t) i = (kbStep L w.G (w.labels (Fin.cast h i)))^[clk E.sched i t]
        (w.start (Fin.cast h i), 0) := by
    intro h E h0 hE t i
    have hr := (kb_run E hE.1 i (w.labels (Fin.cast h i)) (by rw [h0]; rfl) t).2
    rw [hr]
    congr 1
    unfold nr
    rw [h0]
    rfl
  refine ⟨hteam.symm, ⟨fun _ _ _ _ => rfl, ?_⟩, fun he => absurd he (by decide),
    fun _ => hteam, ?_⟩
  · refine ⟨Nat.size (Finset.univ.sup fun i => quota L (w.labels i)), ?_⟩
    rintro _ ⟨r, ⟨h, E, t, i, -, h0, hE, -, -, rfl⟩, rfl⟩
    refine Nat.size_le_size ?_
    have h1 := congrArg Prod.snd (hrun h E h0 hE t i)
    rw [kb_reg] at h1
    show (nr (E.conf t) i).2 ≤ _
    rw [h1]
    exact (min_le_right _ _).trans
      (Finset.le_sup (f := fun i => quota L (w.labels i)) (Finset.mem_univ (Fin.cast h i)))
  · intro h E hf h0 hE
    have meet : ∀ i j : Fin (kbProgram L).agents,
        w.labels (Fin.cast h i) < w.labels (Fin.cast h j) →
        ∃ t, (E.conf t i).1.1 = (E.conf t j).1.1 := by
      intro i j hlt
      obtain ⟨t, ht⟩ := kb_meet w.G hΛ hvis hlt (w.start (Fin.cast h i))
        (w.start (Fin.cast h j)) _ _ (isClock_clk hf i) (isClock_clk hf j)
      refine ⟨t, ?_⟩
      show (nr (E.conf t) i).1 = (nr (E.conf t) j).1
      rw [hrun h E h0 hE, hrun h E h0 hE]
      exact ht
    let i : Fin (kbProgram L).agents := (0 : Fin 2)
    let j : Fin (kbProgram L).agents := (1 : Fin 2)
    have hij : i ≠ j := by
      show (0 : Fin 2) ≠ 1
      decide
    have hlab : w.labels (Fin.cast h i) ≠ w.labels (Fin.cast h j) := fun hh =>
      hij (Fin.cast_injective h (hinj hh))
    rcases Nat.lt_or_gt_of_ne hlab with hlt | hlt
    · obtain ⟨t, ht⟩ := meet i j hlt
      exact ⟨t, i, j, hij, Or.inl ht⟩
    · obtain ⟨t, ht⟩ := meet j i hlt
      exact ⟨t, j, i, hij.symm, Or.inl ht⟩

/-- **[DeMarco2006Asynchronous] Theorem 4.1 at `model_async_known_bound`**: two agents with
distinct positive labels that know a bound on the number of nodes meet in every connected graph
under every fair schedule. -/
theorem obligation_DeMarco2006Asynchronous_async_0_at_model :
    Claims.rendezvous.obligation_DeMarco2006Asynchronous_async_0_at_model := by
  choose L hΛ hL using exists_walk
  let alg : model_async_known_bound.Algo :=
    ⟨fun N => ⟨kbAlgorithm (L N), fun _ _ _ _ => rfl⟩, fun _ => rfl⟩
  refine ⟨alg, trivial, trivial, trivial, trivial, ?_, ?_⟩
  · let w := ringW 1 (fun _ => 0) (fun i => i.val + 1)
    exact ⟨(w, w.n), le_rfl, rfl, cinst_ok_async _ _ _ _ _ _ _
      (fun i j hij => Fin.ext (Nat.succ_injective hij)) (fun _ => Nat.succ_pos _) (ring_conn 1)⟩
  · rintro ⟨w, N⟩ ⟨hN, hteam, hok⟩
    exact kb_solves (L N) (hΛ N) w hteam hok fun s v =>
      walk_visits w.G hN (hL N) w.H w.compat (hok.2.2.2.2.2.2.1 trivial) s v

/-! ## 9. The lower row, and the same bound where a solver exists -/

/-- **[Pattanayak2026Rendezvous] Theorem 1.1(a), Remark 3.7, at `model_async`.** The proof uses of the
solver only that it has two agents; `async_lower_quartic` is the bound without that premise. -/
theorem obligation_lb_Pattanayak2026Rendezvous_async_0_at_model :
    Claims.rendezvous.obligation_lb_Pattanayak2026Rendezvous_async_0_at_model := by
  intro alg hsol
  refine ⟨8192, by norm_num, fun N => ?_⟩
  obtain ⟨w, hw, hsize, ht⟩ := async_lower_quartic alg (agents_two_async alg hsol) N
  exact ⟨w, hw, by rw [hsize]; omega, ht⟩

/-- **The quartic lower bound holds also when the agents know the size**, at
`model_async_known_bound`, where `obligation_DeMarco2006Asynchronous_async_0_at_model` gives a
solver. -/
theorem known_bound_lower :
    NeedsOmegaTime model_async_known_bound fun w => model_async_known_bound.size w ^ 4 := by
  intro alg hsol
  have hal : ∀ N, (alg.1 N).1.program.agents = 2 := by
    have h0 : (alg.1 0).1.program.agents = 2 := by
      have hk : 1 ≤ (alg.1 0).1.program.agents := (alg.1 0).1.program.hagents
      let w := cinst (rg 1) (rg_inv 1) (re 1) _ hk (fun _ => 0) (fun i => i.val + 1)
      have hS : partsKB.graphTask axesKB (alg.1 (3 * 1)).1 _ _ :=
        hsol (w, 3 * 1) ⟨le_rfl, (alg.2 (3 * 1)).symm, cinst_ok_async (rg 1) _ (re 1) _ hk _ _
          (fun i j hij => Fin.ext (Nat.succ_injective hij)) (fun _ => Nat.succ_pos _)
          (ring_conn 1)⟩
      exact hS.2.2.2.1 rfl
    exact fun N => (alg.2 N).trans h0
  refine ⟨8192, by norm_num, fun N => ?_⟩
  obtain ⟨w, hw, hsize, ht⟩ := async_lower_quartic (alg.1 (4 * (N + 4))) (hal _) N
  refine ⟨(w, 4 * (N + 4)), ⟨hsize.le, hw⟩, by show N ≤ 4 * (N + 4); omega, ?_⟩
  rw [hsize] at ht
  exact ht

end MobilityMatters.Survey.Rendezvous.RowsAsync
