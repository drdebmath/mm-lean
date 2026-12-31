module

public import MobilityMatters.Survey.MisAgents.Program.Defs
public import MobilityMatters.Survey.MisAgents.Program.Record
public import MobilityMatters.Survey.Dispersion.IDDFSCodeFacts
public import MobilityMatters.Survey.MisAgents.Models.NoKnowledge
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Graphs.BoundedPortEncoding
public import MobilityMatters.Survey.MisAgents.Program.DisperseMIS
public import MobilityMatters.Techniques.GraphDFS.IDDFSEngine
public import MobilityMatters.Graphs.PortGraphMask

@[expose] public section

/-!
# The program `disperseMIS` in the model `model_no_knowledge` of mis-agents: the engine bridge (hub task 2007, piece P7)

The engine runs of `disperseMIS` on an admitted instance (synchronous, fault-free, labels
visible) are runs `DRun` of its rule (`toDRun`, as `IDDFSEngine.toIRun` does for the walker).
`DRun.final` (`Program/DisperseMIS.lean`) gives the round `T ≤ 10⁴ n (Δ + 1) + 10⁴` (`Δ` the true
maximum degree) from which the goal `Survey.MisAgents.GoalAt` holds: the black agents' nodes
are a maximal independent set (port adjacency is `w.H.Adj`, `w.compat`), every agent's flag says
whether it is black, and the agents stand still.

**Memory.** Every register is `enc` of the record (`light_inv`), and every record of a run has
bounded fields (`inv_all`): the walker's stack holds ports of the nodes of a chain of valid ports
(`ChainP`), so every port it stores is below the degree of a node, hence at most `n`; its visited
set holds labels of agents, at most `k` of them, and the stack is no longer than the visited set;
the probe port, the port back and the masks are below `n`, `n` and `2 ^ n`; the schedule block
`rb` grows by at most one a round and is frozen once the agent is decided (`rb_frozen`), so it is
at most the round `T`.  `IDDFSCode.size_stEnc_le` and `size_enc_le` then give
`64 · 64 (n + 1) (size (n + n + n² + 2) + 1)` bits, i.e. `O(n log n)`, with no degree bound `D`
(`bits_arith`).  The entry port of the light is always `none` (the program never writes it), so
the memory contents add no bits (`mem_card`).

| source | Lean name | status |
|---|---|---|
| [Kshemkalyani2024AgentLE] Thm 20, PDF p. 22, for `disperseMIS` in `model_no_knowledge` | `mis_bridge` | PROVED from `DRun.final` |
-/

namespace MobilityMatters.Survey.MisAgents.Program.Bridge

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.MisAgents.Models
open MobilityMatters.Survey.MisAgents.Program

/-- The uniform algorithm of the program for the variant `no_knowledge` (the program reads the
co-located agents; the communication of the variant is `local`). -/
noncomputable def misAlg : parts_no_knowledge.UniformAlgo :=
  ⟨disperseMIS, fun h => absurd h (by decide)⟩

/-! ## The walker's stack: a chain of valid ports -/

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- The ports of a stack, read from the node `v`: each is a port of the node it is read at, and
leads to the node the next one is read at. -/
def ChainP {n D : ℕ} (G : PortGraph (Fin n) D) : Fin n → List ℕ → Prop
  | _, [] => True
  | v, p :: ps => p < G.degree v ∧ ChainP G (Dispersion.IDDFS.nb G v p) ps

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- **The invariant of the walker's record** at the node `v`: bounded ports, visited labels in
`L`, a stack no longer than the visited set, and (unsettled) a stack that is a chain of valid
ports from the node, or from the node behind the port back. -/
structure WInv {D : ℕ} (n M : ℕ) (L : ℕ → Prop) (G : PortGraph (Fin n) D) (v : Fin n) (d : Dispersion.IDDFS.St) : Prop where
  stk : ∀ p ∈ d.stk, p ≤ n
  rp : ∀ p, d.rp = some p → p ≤ n
  nx : d.nx ≤ n + 1
  vis : ∀ x, d.vis.testBit x = true → L x
  len : d.stk.length ≤ Dispersion.IDDFS.nBits M d.vis
  chm : d.set = false → d.md = true → ChainP G v d.stk
  chr : d.set = false → d.md = false → ∀ r, d.rp = some r → r < G.degree v ∧ ChainP G (Dispersion.IDDFS.nb G v r) d.stk
  chn : d.set = false → d.md = false → d.rp = none → ChainP G v d.stk

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- A settled walker record keeps the invariant `WInv` when the node it is read at changes: the three chain clauses only concern unsettled records, so they are vacuous once `d.set = true`. -/
theorem WInv.move {n D M : ℕ} {L : ℕ → Prop} {G : PortGraph (Fin n) D} {v u : Fin n} {d : Dispersion.IDDFS.St}
    (hset : d.set = true) (h : WInv n M L G v d) : WInv n M L G u d :=
  ⟨h.stk, h.rp, h.nx, h.vis, h.len, fun hf => absurd (hset.symm.trans hf) (by decide),
    fun hf => absurd (hset.symm.trans hf) (by decide), fun hf => absurd (hset.symm.trans hf) (by decide)⟩

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- If `sLab O` returns a label `x`, then `x` is the label of some member of the observation multiset `O`. -/
theorem sLab_mem {O : Multiset (ℕ × Dispersion.IDDFS.St)} {x : ℕ} (h : Dispersion.IDDFS.sLab O = some x) :
    ∃ a ∈ O, a.1 = x := by
  unfold Dispersion.IDDFS.sLab at h
  split at h
  · rename_i hex
    cases h
    exact ⟨_, (Classical.choose_spec hex).1, rfl⟩
  · cases h

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- **One step of the walker keeps its invariant**, when the labels it reads are in `L`. -/
theorem walk_step {n D M : ℕ} {L : ℕ → Prop} {G : PortGraph (Fin n) D} (hdeg : ∀ v, G.degree v ≤ n)
    (hL : ∀ x, L x → x < M) {v : Fin n} {x : ℕ} {d : Dispersion.IDDFS.St} {O : Multiset (ℕ × Dispersion.IDDFS.St)}
    (hO : ∀ a ∈ O, L a.1) (h : WInv n M L G v d) :
    WInv n M L G (Dispersion.IDDFS.mv G v (Dispersion.IDDFS.rule (G.degree v) (Dispersion.IDDFS.rv G v) (x, d) O).2)
      (Dispersion.IDDFS.rule (G.degree v) (Dispersion.IDDFS.rv G v) (x, d) O).1 := by
  obtain ⟨h1, h2, h3, h4, h5, c1, c2, c3⟩ := h
  cases hset : d.set
  case true =>
    rw [Dispersion.IDDFS.rule_settled (me := (x, d)) hset]
    exact ⟨h1, h2, h3, h4, h5, fun hf => by simp [Dispersion.IDDFS.flip, hset] at hf,
      fun hf => by simp [Dispersion.IDDFS.flip, hset] at hf,
      fun hf => by simp [Dispersion.IDDFS.flip, hset] at hf⟩
  case false =>
  rcases hs : Dispersion.IDDFS.sLab O with _ | y
  · by_cases hc : ∀ a ∈ O, a.2.par = d.par → x < a.1
    · rw [Dispersion.IDDFS.rule_settle (me := (x, d)) hset hs hc]
      exact ⟨h1, h2, h3, h4, h5, fun hf => by simp at hf, fun hf => by simp at hf,
        fun hf => by simp at hf⟩
    · rw [Dispersion.IDDFS.rule_wait (me := (x, d)) hset hs hc]
      exact ⟨h1, h2, h3, h4, h5, c1, c2, c3⟩
  · have hyL : L y := by
      obtain ⟨a, ha, rfl⟩ := sLab_mem hs
      exact hO a ha
    cases hm : d.md
    case true =>
      by_cases hn : d.nx < G.degree v
      · rw [Dispersion.IDDFS.rule_probe (me := (x, d)) hset hs hm hn]
        obtain ⟨hb1, hb2⟩ := Dispersion.IDDFS.nb_back G v hn
        refine ⟨h1, ?_, by simp; have := hdeg v; omega, h4, h5, fun _ hm' => by simp at hm', ?_,
          fun _ _ hr => by simp at hr⟩
        · intro p hp
          simp only [Option.some.injEq] at hp
          subst hp
          have := hdeg (Dispersion.IDDFS.nb G v d.nx)
          omega
        · intro _ _ r hr
          simp only [Option.some.injEq] at hr
          subst hr
          refine ⟨hb2, ?_⟩
          change ChainP G (Dispersion.IDDFS.nb G (Dispersion.IDDFS.nb G v d.nx) (Dispersion.IDDFS.rv G v d.nx)) d.stk
          rw [hb1]
          exact c1 hset hm
      · rcases hst : d.stk with _ | ⟨p, rest⟩
        · rw [Dispersion.IDDFS.rule_root (me := (x, d)) hset hs hm hn hst]
          exact ⟨h1, h2, h3, h4, h5, c1, c2, c3⟩
        · rw [Dispersion.IDDFS.rule_pop (me := (x, d)) hset hs hm hn hst]
          have hc := c1 hset hm
          rw [hst] at hc
          obtain ⟨hp, hrest⟩ := hc
          have hb := (Dispersion.IDDFS.nb_back G v hp).2
          refine ⟨fun q hq => h1 q (by rw [hst]; exact List.mem_cons_of_mem _ hq), h2, ?_, h4, ?_,
            fun _ _ => hrest, fun _ hm' => by simp [Dispersion.IDDFS.flip, hm] at hm',
            fun _ hm' => by simp [Dispersion.IDDFS.flip, hm] at hm'⟩
          · have := hdeg (Dispersion.IDDFS.nb G v p)
            change Dispersion.IDDFS.rv G v p + 1 ≤ n + 1
            omega
          · have := h5
            rw [hst] at this
            change rest.length ≤ Dispersion.IDDFS.nBits M d.vis
            simp only [List.length_cons] at this
            omega
    case false =>
      cases hv : d.vis.testBit y
      case true =>
        rcases hr : d.rp with _ | p
        · rw [Dispersion.IDDFS.rule_back_none (me := (x, d)) hset hs hm hv hr]
          exact ⟨h1, h2, h3, h4, h5, c1, c2, c3⟩
        · rw [Dispersion.IDDFS.rule_back (me := (x, d)) hset hs hm hv hr]
          obtain ⟨hp, hch⟩ := c2 hset hm p hr
          exact ⟨h1, h2, h3, h4, h5, fun _ _ => hch, fun _ hm' => by simp at hm',
            fun _ hm' => by simp at hm'⟩
      case false =>
        rw [Dispersion.IDDFS.rule_new (me := (x, d)) hset hs hm hv]
        have hyM := hL y hyL
        refine ⟨?_, h2, by simp [Dispersion.IDDFS.newRec], ?_, ?_, ?_, fun _ hm' => by simp [Dispersion.IDDFS.newRec] at hm',
          fun _ hm' => by simp [Dispersion.IDDFS.newRec] at hm'⟩
        · intro q hq
          simp only [Dispersion.IDDFS.newRec] at hq
          cases hrp : d.rp with
          | none => simp only [hrp, Dispersion.IDDFS.push] at hq; exact h1 q hq
          | some p =>
            simp only [hrp, Dispersion.IDDFS.push, List.mem_cons] at hq
            rcases hq with rfl | hq
            · exact h2 _ hrp
            · exact h1 q hq
        · intro z hz
          simp only [Dispersion.IDDFS.newRec, Dispersion.IDDFS.flip] at hz
          rw [Dispersion.IDDFS.testBit_or_pow] at hz
          rcases Bool.or_eq_true_iff.mp hz with hz | hz
          · exact h4 z hz
          · have : y = z := of_decide_eq_true hz
            subst this
            exact hyL
        · simp only [Dispersion.IDDFS.newRec, Dispersion.IDDFS.flip]
          rw [Dispersion.IDDFS.nBits_or hyM hv]
          cases hrp : d.rp with
          | none => simp only [Dispersion.IDDFS.push]; omega
          | some p => simp only [Dispersion.IDDFS.push, List.length_cons]; omega
        · intro _ _
          simp only [Dispersion.IDDFS.newRec, Dispersion.IDDFS.flip]
          cases hrp : d.rp with
          | none => exact c3 hset hm hrp
          | some r =>
            obtain ⟨hr1, hr2⟩ := c2 hset hm r hrp
            exact ⟨hr1, hr2⟩

/-! ## The other fields of the record -/

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- The other fields of a record: the probe port, the port back and the masks are bounded, and
the bit of the schedule is at most its block. -/
structure Good (n : ℕ) (s : MSt) : Prop where
  ptr : s.ptr < n
  back : s.back ≤ n
  known : s.known < 2 ^ n
  ok : s.ok < 2 ^ n
  rj : s.rj ≤ s.rb

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- The schedule step `tick` leaves the probe port unchanged. -/
theorem tick_ptr (s : MSt) : (tick s).ptr = s.ptr := by unfold tick; split_ifs <;> rfl
open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- The schedule step `tick` leaves the port back unchanged. -/
theorem tick_back (s : MSt) : (tick s).back = s.back := by unfold tick; split_ifs <;> rfl
open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- The schedule step `tick` leaves the `known` mask unchanged. -/
theorem tick_known (s : MSt) : (tick s).known = s.known := by unfold tick; split_ifs <;> rfl
open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- The schedule step `tick` leaves the `ok` mask unchanged. -/
theorem tick_ok (s : MSt) : (tick s).ok = s.ok := by unfold tick; split_ifs <;> rfl
open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- The schedule step `tick` leaves the colour unchanged. -/
theorem tick_col (s : MSt) : (tick s).col = s.col := by unfold tick; split_ifs <;> rfl
open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- The schedule step `tick` raises the block `rb` by at most one. -/
theorem tick_rb (s : MSt) : (tick s).rb ≤ s.rb + 1 := by
  unfold tick; split_ifs <;> (try dsimp only) <;> omega
open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- If the bit `rj` of a record is at most its block `rb`, this still holds after `tick`. -/
theorem tick_rj (s : MSt) (h : s.rj ≤ s.rb) : (tick s).rj ≤ (tick s).rb := by
  unfold tick; split_ifs <;> (try dsimp only) <;> omega

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- The sum of `2 ^ p` over `p < d` is below `2 ^ d`. -/
theorem sum_pow_lt (d : ℕ) : ∑ p ∈ Finset.range d, 2 ^ p < 2 ^ d := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ, pow_succ]; omega

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- A mask of the ports `< deg` satisfying a predicate `P` is below `2 ^ deg`. -/
theorem maskOf_lt (deg : ℕ) (P : ℕ → Prop) : maskOf deg P < 2 ^ deg := by
  classical
  unfold maskOf
  exact lt_of_le_of_lt (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) (sum_pow_lt deg)

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- `seeOwner` keeps the probe port, the port back, the block and the bit, and keeps the masks `known` and `ok` below `2 ^ n`, given that the probe port is below `n` and both masks are below `2 ^ n`. -/
theorem seeOwner_f {n : ℕ} (x : ℕ) (s : MSt) (o : Option (ℕ × MSt)) (hp : s.ptr < n)
    (hk : s.known < 2 ^ n) (ho : s.ok < 2 ^ n) :
    (seeOwner x s o).ptr = s.ptr ∧ (seeOwner x s o).back = s.back ∧
    (seeOwner x s o).rb = s.rb ∧ (seeOwner x s o).rj = s.rj ∧
    (seeOwner x s o).known < 2 ^ n ∧ (seeOwner x s o).ok < 2 ^ n := by
  have h2 : 2 ^ s.ptr < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) hp
  rcases o with _ | ⟨y, o⟩
  · exact ⟨rfl, rfl, rfl, rfl, hk, ho⟩
  · simp only [seeOwner]
    split_ifs
    · exact ⟨rfl, rfl, rfl, rfl, hk, ho⟩
    · exact ⟨rfl, rfl, rfl, rfl, Nat.or_lt_two_pow hk h2, Nat.or_lt_two_pow ho h2⟩
    · exact ⟨rfl, rfl, rfl, rfl, Nat.or_lt_two_pow hk h2, ho⟩

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- For a graph whose degrees are at most `n`, `goOut` at a node `v` returns a record satisfying `Good n` from one satisfying `Good n`, and leaves the block `rb` unchanged. -/
theorem goOut_f {n D : ℕ} {G : PortGraph (Fin n) D} (hdeg : ∀ v, G.degree v ≤ n) (v : Fin n) (x : ℕ)
    (s : MSt) (hg : Good n s) :
    Good n (goOut (G.degree v) (Dispersion.IDDFS.rv G v) x s).1 ∧ (goOut (G.degree v) (Dispersion.IDDFS.rv G v) x s).1.rb = s.rb := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  unfold goOut
  split_ifs
  · exact ⟨⟨g1, g2, g3, g4, g5⟩, rfl⟩
  · split
    · rename_i p ht
      have hp := P4.target_lt ht
      have hb := (Dispersion.IDDFS.nb_back G v hp).2
      exact ⟨⟨lt_of_lt_of_le hp (hdeg v), le_of_lt (lt_of_lt_of_le hb (hdeg _)), g3, g4, g5⟩, rfl⟩
    · exact ⟨⟨g1, g2, g3, g4, g5⟩, rfl⟩
  · exact ⟨⟨g1, g2, g3, g4, g5⟩, rfl⟩

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- **One step of the rule keeps the other fields bounded**; the block grows by at most one,
not at all for a decided settled agent; an unsettled agent keeps its colour. -/
theorem rec_step {n D : ℕ} {G : PortGraph (Fin n) D} (hdeg : ∀ v, G.degree v ≤ n) (v : Fin n) (x : ℕ)
    (s : MSt) (O : Multiset (ℕ × MSt)) (hs : s.slot < 3) (hg : Good n s) :
    Good n (rule (G.degree v) (Dispersion.IDDFS.rv G v) (x, s) O).1 ∧
    (rule (G.degree v) (Dispersion.IDDFS.rv G v) (x, s) O).1.rb ≤ s.rb + 1 ∧
    (s.col ≠ .undec → s.dd.set = true → (rule (G.degree v) (Dispersion.IDDFS.rv G v) (x, s) O).1.rb = s.rb) ∧
    (s.dd.set = false → (rule (G.degree v) (Dispersion.IDDFS.rv G v) (x, s) O).1.col = s.col) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  rcases LearnAux.slot3 hs with h0 | h0 | h0
  · rw [LearnAux.rule_s0 (me := (x, s)) h0]
    exact ⟨⟨g1, g2, g3, g4, g5⟩, Nat.le_succ _, fun _ _ => rfl, fun _ => rfl⟩
  · rw [LearnAux.rule_s1 (me := (x, s)) h0]
    split_ifs with h1 h2
    · exact ⟨⟨g1, g2, g3, g4, g5⟩, Nat.le_succ _, fun _ _ => rfl, fun _ => rfl⟩
    · exact ⟨⟨g1, g2, g3, g4, g5⟩, Nat.le_succ _, fun _ _ => rfl, fun _ => rfl⟩
    · obtain ⟨hg', hrb⟩ := goOut_f (G := G) hdeg v x { s with slot := 2 } ⟨g1, g2, g3, g4, g5⟩
      exact ⟨hg', by rw [hrb]; exact Nat.le_succ _, fun hc => (h2 hc).elim,
        fun hf => (h1 hf).elim⟩
  · rw [LearnAux.rule_s2 (me := (x, s)) h0]
    split_ifs with h1 h2 h3
    · refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, tick_rb _, fun _ hs' => by simp_all, fun _ => tick_col _⟩
      · rw [tick_ptr]; exact g1
      · rw [tick_back]; exact g2
      · rw [tick_known]; exact g3
      · rw [tick_ok]; exact g4
      · exact tick_rj _ g5
    · exact ⟨⟨g1, g2, g3, g4, g5⟩, Nat.le_succ _, fun _ _ => rfl, fun _ => rfl⟩
    · obtain ⟨e1, e2, e3, e4, e5, e6⟩ :=
        seeOwner_f (n := n) (x, s).1 { (x, s).2 with slot := 0 } (owner O) g1 g3 g4
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, fun hc => (h2 hc).elim, fun hf => (h1 hf).elim⟩
      · rw [tick_ptr]; show (seeOwner _ _ _).ptr < n; rw [e1]; exact g1
      · rw [tick_back]; show (seeOwner _ _ _).back ≤ n; rw [e2]; exact g2
      · rw [tick_known]; exact e5
      · rw [tick_ok]; exact e6
      · apply tick_rj
        show (seeOwner _ _ _).rj ≤ (seeOwner _ _ _).rb
        rw [e3, e4]; exact g5
      · refine (tick_rb _).trans ?_
        show (seeOwner _ _ _).rb + 1 ≤ s.rb + 1
        rw [e3]
    · have hm : maskOf (G.degree v) (fun q => ∃ a ∈ O, IsVisitor a ∧ a.2.back = q) < 2 ^ n :=
        lt_of_lt_of_le (maskOf_lt _ _) (Nat.pow_le_pow_right (by norm_num) (hdeg v))
      have hm' : maskOf (G.degree v) (fun q => ∃ a ∈ O, IsVisitor a ∧ a.2.back = q ∧ a.1 < x)
          < 2 ^ n :=
        lt_of_lt_of_le (maskOf_lt _ _) (Nat.pow_le_pow_right (by norm_num) (hdeg v))
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, tick_rb _, fun hc => (h2 hc).elim, fun hf => (h1 hf).elim⟩
      · rw [tick_ptr]; exact g1
      · rw [tick_back]; exact g2
      · rw [tick_known]; exact Nat.or_lt_two_pow g3 hm
      · rw [tick_ok]; exact Nat.or_lt_two_pow g4 hm'
      · exact tick_rj _ g5

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- A record in slot 1 or 2 whose walker is unsettled (`dd.set = false`) makes the rule answer `.stay`. -/
theorem rule_stay_unset {deg : ℕ} {arr : ℕ → ℕ} {me : ℕ × MSt} {O : Multiset (ℕ × MSt)}
    (hs : me.2.slot < 3) (h0 : me.2.slot ≠ 0) (hset : me.2.dd.set = false) :
    (rule deg arr me O).2 = .stay := by
  rcases LearnAux.slot3 hs with h | h | h
  · exact absurd h h0
  · rw [LearnAux.rule_s1 h, ite_eq_left_of_eq_true _ _ (eq_true hset)]
  · rw [LearnAux.rule_s2 h, ite_eq_left_of_eq_true _ _ (eq_true hset)]

/-! ## The invariant of a run -/

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- In a run `R`, every node has degree at most `n`. -/
theorem hdeg {n D k : ℕ} (R : DRun n D k) : ∀ v, R.G.degree v ≤ n := fun v => by
  simpa using degree_le_card R.G v

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- The labels of the agents of a run. -/
def Lb {n D k : ℕ} (R : DRun n D k) (x : ℕ) : Prop := (∃ a, R.lab a = x) ∧ x < k + k ^ 2

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- **The invariant of a run.** -/
structure Inv {n D k : ℕ} (R : DRun n D k) (t : ℕ) (i : Fin k) : Prop where
  w : WInv n (k + k ^ 2) (Lb R) R.G (R.pos t i) (R.rc t i).dd
  g : Good n (R.rc t i)
  rb : (R.rc t i).rb ≤ t
  cs : (R.rc t i).col ≠ .undec → (R.rc t i).dd.set = true

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- Every labelled record in the observation `mobs` of an agent at round `t` carries a label satisfying `Lb R`. -/
theorem mobs_lab {n D k : ℕ} (R : DRun n D k) (t : ℕ) (i : Fin k) :
    ∀ b ∈ mobs R.lab (R.pos t) (R.rc t) i, Lb R b.1 := by
  intro b hb
  unfold mobs at hb
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_univ,
    true_and] at hb
  obtain ⟨c, -, rfl⟩ := hb
  exact ⟨⟨c, rfl⟩, R.hlabk c⟩

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- The invariant `Inv` holds for every agent `i` at every round `t` of a run `R`, by induction on `t`: the initial records are empty, and one step is covered by `walk_step`, `rec_step`, `rule_stay_unset` and `WInv.move`. -/
theorem inv_all {n D k : ℕ} (R : DRun n D k) : ∀ t i, Inv R t i := by
  intro t
  induction t with
  | zero =>
    intro i
    have hn : 0 < n := (R.pos 0 i).pos
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [R.hinit i]
      refine ⟨by simp, by simp, by simp, ?_, by simp, ?_, ?_, ?_⟩
      · intro x hx; simp at hx
      · intro _ hm; simp at hm
      · intro _ _ r hr; simp at hr
      · intro _ _ _; simp [ChainP]
    · rw [R.hinit i]
      exact ⟨hn, Nat.zero_le _, Nat.two_pow_pos n, Nat.two_pow_pos n, le_refl _⟩
    · rw [R.hinit i]
    · rw [R.hinit i]; intro h; exact absurd rfl h
  | succ t ih =>
    intro i
    obtain ⟨hw, hg, hrb, hcs⟩ := ih i
    have hsl := LearnAux.slot_lt R t i
    have hrc := LearnAux.rc_succ R t i
    have hps := LearnAux.pos_succ R t i
    obtain ⟨g', hrb', -, hcol⟩ :=
      rec_step (hdeg R) (R.pos t i) (R.lab i) (R.rc t i) (mobs R.lab (R.pos t) (R.rc t) i) hsl hg
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hrc, hps]
      by_cases h0 : (R.rc t i).slot = 0
      · obtain ⟨ha, hd, -⟩ := P4.rule_zero (deg := R.G.degree (R.pos t i))
          (arr := Dispersion.IDDFS.rv R.G (R.pos t i)) (me := (R.lab i, R.rc t i))
          (O := mobs R.lab (R.pos t) (R.rc t) i) h0
        rw [ha, hd]
        refine walk_step (hdeg R) (fun x hx => hx.2) ?_ hw
        intro a ha'
        rw [Multiset.mem_map] at ha'
        obtain ⟨b, hb, rfl⟩ := ha'
        exact mobs_lab R t i b hb
      · rw [P4.rule_dd (me := (R.lab i, R.rc t i)) h0]
        cases hset : (R.rc t i).dd.set
        · rw [rule_stay_unset (me := (R.lab i, R.rc t i)) hsl h0 hset]
          exact hw
        · exact WInv.move hset hw
    · rw [hrc]; exact g'
    · rw [hrc]; omega
    · intro hc
      rw [hrc] at hc ⊢
      cases hset : (R.rc t i).dd.set
      · rw [hcol hset] at hc
        have := hcs hc
        rw [hset] at this
        exact absurd this (by decide)
      · exact LearnAux.rule_set (me := (R.lab i, R.rc t i)) hsl hset

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- **The schedule is frozen once every agent is decided.** -/
theorem rb_frozen {n D k : ℕ} (R : DRun n D k) {T : ℕ} (hdec : ∀ a, (R.rc T a).col ≠ .undec) :
    ∀ t, T ≤ t → ∀ i, (R.rc t i).rb = (R.rc T i).rb := by
  intro t ht i
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    have hc := LearnAux.col_le R ht (hdec i)
    have hs := (inv_all R t i).cs hc
    have := (rec_step (hdeg R) (R.pos t i) (R.lab i) (R.rc t i)
      (mobs R.lab (R.pos t) (R.rc t) i) (LearnAux.slot_lt R t i) (inv_all R t i).g).2.2.1 hc hs
    rw [LearnAux.rc_succ, this, ih]

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- At most `k` labels are set in a mask of labels. -/
theorem card_bits_le {n D k : ℕ} (R : DRun n D k) (v : ℕ) (hv : ∀ x, v.testBit x = true → Lb R x) :
    v.bitIndices.length ≤ k ∧ ∀ M, Dispersion.IDDFS.nBits M v ≤ k := by
  classical
  have himg : ∀ x, v.testBit x = true → x ∈ Finset.univ.image R.lab := fun x hx => by
    obtain ⟨⟨a, rfl⟩, -⟩ := hv x hx
    exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
  have hcard : (Finset.univ.image R.lab).card ≤ k := Finset.card_image_le.trans (by simp)
  constructor
  · rw [← List.toFinset_card_of_nodup Nat.bitIndices_nodup]
    refine (Finset.card_le_card ?_).trans hcard
    intro x hx
    rw [List.mem_toFinset, Nat.mem_bitIndices] at hx
    exact himg x hx
  · intro M
    unfold Dispersion.IDDFS.nBits
    refine (Finset.card_le_card ?_).trans hcard
    intro x hx
    rw [Finset.mem_filter] at hx
    exact himg x hx.2

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- **Every register of a run with `k = n` has `O(n log n)` bits.** -/
theorem reg_le {n D k : ℕ} (R : DRun n D k) (hkn : k = n) (t : ℕ) (i : Fin k) :
    Nat.size (enc (R.rc t i)) ≤ 64 * (64 * ((n + 1) * (Nat.size (n + (n + n ^ 2) + 2) + 1))) := by
  subst hkn
  obtain ⟨hw, hg, -, -⟩ := inv_all R t i
  obtain ⟨T, hT, hF⟩ := R.final rfl
  have hrbT : (R.rc t i).rb ≤ T := by
    rcases le_total t T with h | h
    · exact ((inv_all R t i).rb).trans h
    · rw [rb_frozen R hF.2.1 t h i]; exact (inv_all R T i).rb
  have hcnt := card_bits_le R (R.rc t i).dd.vis hw.vis
  have hdd := Dispersion.IDDFSCode.size_stEnc_le (R.rc t i).dd k (k + k ^ 2) k hw.stk hw.rp hw.nx
      (fun x hx => (hw.vis x hx).2.le) hcnt.1 (hw.len.trans (hcnt.2 _))
  set m := k + (k + k ^ 2) + 2 with hm
  set Y := 64 * ((k + 1) * (Nat.size m + 1)) with hY
  have hms : m < 2 ^ Nat.size m := Nat.lt_size_self m
  have hz1 : Nat.size m + 1 ≤ (k + 1) * (Nat.size m + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hk1 : k + 1 ≤ (k + 1) * (Nat.size m + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hY2 : 2 ≤ Y := by omega
  have hnY : k ≤ Y := by omega
  have hpY : ∀ x, x ≤ Y → x < 2 ^ Y := fun x hx => lt_of_le_of_lt hx Nat.lt_two_pow_self
  have h2n : 2 ^ k ≤ 2 ^ Y := Nat.pow_le_pow_right (by norm_num) hnY
  have h4 : 4 ≤ 2 ^ Y := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ Y := Nat.pow_le_pow_right (by norm_num) hY2
  have hTY : T < 2 ^ Y := by
    have hΔ := R.maxDeg_le
    have e1 : k * (R.maxDeg + 1) ≤ k * (k + 1) := Nat.mul_le_mul_left _ (by omega)
    have e2 : k * (k + 1) + 1 ≤ m := by rw [hm]; nlinarith
    have e3 : 2 ^ (Nat.size m + 14) ≤ 2 ^ Y := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e4 : 2 ^ (Nat.size m + 14) = 2 ^ Nat.size m * 16384 := by rw [pow_add]; norm_num
    omega
  exact size_enc_le _ Y hY2 hdd (by have := LearnAux.slot_lt R t i; omega)
    (lt_of_le_of_lt hrbT hTY) (lt_of_le_of_lt (hg.rj.trans hrbT) hTY) (hpY _ (hg.back.trans hnY))
    (hpY _ (hg.ptr.le.trans hnY)) (lt_of_lt_of_le hg.known h2n) (lt_of_lt_of_le hg.ok h2n)

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- **The register bound in the form `O(n log n)`.** -/
theorem bits_arith (n : ℕ) :
    64 * (64 * ((n + 1) * (Nat.size (n + (n + n ^ 2) + 2) + 1))) ≤
      50000 * (n * (Nat.log2 n + 1)) + 50000 := by
  have h1 : n < 2 ^ (Nat.log2 n + 1) := by
    rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : n + 2 ≤ 2 ^ (Nat.log2 n + 2) := by
    have : 2 ^ (Nat.log2 n + 2) = 2 ^ (Nat.log2 n + 1) * 2 := by ring
    omega
  have h3 : (n + 2) ^ 2 ≤ 2 ^ (2 * Nat.log2 n + 4) := by
    calc (n + 2) ^ 2 ≤ (2 ^ (Nat.log2 n + 2)) ^ 2 := Nat.pow_le_pow_left h2 2
      _ = 2 ^ (2 * Nat.log2 n + 4) := by ring
  have h4 : n + (n + n ^ 2) + 2 < 2 ^ (2 * Nat.log2 n + 4) := by nlinarith
  have h5 : Nat.size (n + (n + n ^ 2) + 2) ≤ 2 * Nat.log2 n + 4 := Nat.size_le.mpr h4
  have h6 : Nat.log2 n + 1 ≤ n * (Nat.log2 n + 1) + 1 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp [Nat.log2_zero]
    · nlinarith
  have h7 : (n + 1) * (Nat.size (n + (n + n ^ 2) + 2) + 1) ≤ (n + 1) * (2 * Nat.log2 n + 5) :=
    Nat.mul_le_mul_left _ (by omega)
  have h8 : (n + 1) * (2 * Nat.log2 n + 5) ≤ 7 * (n * (Nat.log2 n + 1)) + 5 := by
    nlinarith [Nat.zero_le (n * Nat.log2 n)]
  omega

/-! ## The engine runs are runs of the rule -/

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- The program `disperseMIS` run with `k` agents, as a program of the graph-agent engine. -/
noncomputable abbrev PP (k : ℕ) := disperseMIS.runProgram k

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- The relaxed executions of the engine system of the program `PP k` on the instance `w`. -/
noncomputable abbrev Exec (w : GraphAgentInstance) (k : ℕ) :=
  RelaxedExecution (graphAgentSystem w (PP k)) ((PP k).toAlgorithm w)

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- The node of agent `i` at round `t` of the execution `e`. -/
noncomputable def ePos {w : GraphAgentInstance} {k : ℕ} (e : Exec w k) (t : ℕ) (i : Fin (PP k).agents) : Fin w.n := (e.conf t i).1.1
open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- The light (label, memory and register) of agent `i` at round `t` of the execution `e`. -/
noncomputable def eLight {w : GraphAgentInstance} {k : ℕ} (e : Exec w k) (t : ℕ) (i : Fin (PP k).agents) := (e.conf t i).1.2
open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- The record of agent `i` at round `t` of `e`: the decoding of the register of its light. -/
noncomputable def eRec {w : GraphAgentInstance} {k : ℕ} (e : Exec w k) (t : ℕ) (i : Fin (PP k).agents) : MSt := dec (eLight e t i).reg
open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- The engine view of agent `i` at round `t` of `e`, as given by the system's `look` for the adversary choice `e.adv t`. -/
noncomputable def eView {w : GraphAgentInstance} {k : ℕ} (e : Exec w k) (t : ℕ) (i : Fin (PP k).agents) :=
  (graphAgentSystem w (PP k)).look (e.adv t) (fun j => (e.conf t j).1) i
open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- The lights the agent `i` sees at the other agents of its node at round `t`, read from the collapsed view `eView`. -/
noncomputable def eOthers {w : GraphAgentInstance} {k : ℕ} (e : Exec w k) (t : ℕ) (i : Fin (PP k).agents) :=
  (collapseView (eView e t i)).others

/-- Adjacency in `w.H` is port adjacency in the masked graph `w.G.mask` (masking changes no
valid port). -/
private theorem compat_mask (w : GraphAgentInstance) (u v : Fin w.n) :
    w.H.Adj u v ↔ Dispersion.UniformRotor.PAdj (w.G.mask) u v := by
  rw [w.compat u v]
  exact (MobilityMatters.Graphs.AgentsRound.PortGraph.mask_adj_iff w.G u v).symm

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- One active engine step of an agent that follows the program. -/
theorem engine_step {w : GraphAgentInstance} {k : ℕ} (e : Exec w k) (t : ℕ) (i : Fin (PP k).agents)
    (hf : e.FollowsStep t i) (ha : i ∈ e.sched t) :
    ePos e (t+1) i = Dispersion.UniformRotor.moveTo (w.G.mask) (ePos e t i)
      (Dispersion.CoverDFS.toAct w.D (rule (w.G.degree (ePos e t i)) (Dispersion.CoverDFS.arrN w.D ((w.G.mask).rev (ePos e t i)))
        (Dispersion.CoverDFS.key (eLight e t i), eRec e t i)
        ((eOthers e t i).map (fun m => (Dispersion.CoverDFS.key m, dec m.reg)))).2) ∧
    (eLight e (t+1) i).reg = enc (rule (w.G.degree (ePos e t i))
        (Dispersion.CoverDFS.arrN w.D ((w.G.mask).rev (ePos e t i))) (Dispersion.CoverDFS.key (eLight e t i), eRec e t i)
        ((eOthers e t i).map (fun m => (Dispersion.CoverDFS.key m, dec m.reg)))).1 ∧
    (eLight e (t+1) i).label = (eLight e t i).label ∧
    (eLight e (t+1) i).mem.entry = none := by
  unfold RelaxedExecution.FollowsStep at hf
  unfold ePos eRec eLight
  rw [hf, Common.step]
  simp only [ha, ↓reduceIte]
  simp only [eOthers, eView, graphAgentSystem, labelledAgentSystem,
    PP, GraphUniformProgram.runProgram, GraphAgentProgram.toAlgorithm, disperseMIS,
    Dispersion.UniformRotor.moveTo, GraphAgentProgram.computeFixed, collapseView]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> trivial

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
set_option backward.isDefEq.respectTransparency false in
/-- The engine view is the multiset of co-located labelled records. -/
theorem others_eq_obs {w : GraphAgentInstance} {k : ℕ} (e : Exec w k) (t : ℕ) (i : Fin (PP k).agents)
    (lab : Fin (PP k).agents → ℕ)
    (hl : ∀ a, (eLight e t a).label = some (lab a)) :
    (eOthers e t i).map (fun m => (Dispersion.CoverDFS.key m, dec m.reg)) =
      mobs lab (ePos e t) (eRec e t) i := by
  unfold eOthers eView collapseView mobs graphAgentSystem labelledAgentSystem
  dsimp only
  rw [Multiset.map_filterMap, Multiset.filterMap_map]
  rw [Finset.filter_val, ← Multiset.filterMap_eq_map, Multiset.filterMap_filter]
  congr 1
  funext a
  by_cases ha : a = i
  · simp [ha]
  · by_cases hp : ePos e t a = ePos e t i
    · change (e.conf t a).1.1 = (e.conf t i).1.1 at hp
      have hl' := hl a
      change (e.conf t a).1.2.label = some (lab a) at hl'
      simp [ha, hp, ePos, eRec, eLight, Dispersion.CoverDFS.key, hl']
    · change (e.conf t a).1.1 ≠ (e.conf t i).1.1 at hp
      simp [ha, hp, ePos]

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- The labels of the agents. -/
noncomputable def labOf (w : GraphAgentInstance) (h : (PP w.team).agents = w.team) :
    Fin (PP w.team).agents → ℕ := fun i => w.labels (Fin.cast h i)

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- **The lights of an engine run**: the label, no entry port, and the register is the code of
the record. -/
theorem light_inv (w : GraphAgentInstance) (h : (PP w.team).agents = w.team) (e : Exec w w.team)
    (hs : ∀ t, e.sched t = Set.univ) (hnf : NoFaults e)
    (h0 : e.conf 0 = parts_no_knowledge.initialConf w (PP w.team) h) :
    ∀ t i, (eLight e t i).label = some (labOf w h i) ∧ (eLight e t i).mem.entry = none ∧
      (eLight e t i).reg = enc (eRec e t i) := by
  intro t
  induction t with
  | zero =>
    intro i
    refine ⟨?_, ?_, ?_⟩
    · show (e.conf 0 i).1.2.label = _
      rw [h0]; rfl
    · show (e.conf 0 i).1.2.mem.entry = _
      rw [h0]; rfl
    · unfold eRec eLight
      rw [h0]
      show enc ({} : MSt) = enc (dec (enc {}))
      rw [dec_enc]
  | succ t ih =>
    intro i
    have hstep := engine_step e t i (hnf t i) (by rw [hs t]; trivial)
    refine ⟨by rw [hstep.2.2.1]; exact (ih i).1, hstep.2.2.2, ?_⟩
    unfold eRec
    rw [hstep.2.1, dec_enc]

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- **The engine run is a `DRun`.** -/
noncomputable def toDRun (w : GraphAgentInstance)
    (hw : parts_no_knowledge.instanceOk axes_no_knowledge w)
    (h : (PP w.team).agents = w.team) (e : Exec w w.team)
    (hs : ∀ t, e.sched t = Set.univ) (hnf : NoFaults e)
    (h0 : e.conf 0 = parts_no_knowledge.initialConf w (PP w.team) h) :
    DRun w.n w.D (PP w.team).agents where
  G := w.G.mask
  pos := ePos e
  rc := eRec e
  lab := labOf w h
  hlab := by
    intro a b hab
    have hu : Function.Injective w.labels := hw.2.1
    exact Fin.cast_injective h (hu hab)
  hlabk := by
    intro a
    have h1 := hw.2.2.1 (Fin.cast h a)
    have h2 : w.labelBound ≤ w.team ^ 2 := hw.2.2.2.2.2.2.2.2.2.2.2
    rw [h]
    unfold labOf
    omega
  hstep := by
    intro t i
    have hinv := light_inv w h e hs hnf h0 t
    have hstep := engine_step e t i (hnf t i) (by rw [hs t]; trivial)
    have hl : ∀ a, (eLight e t a).label = some (labOf w h a) := fun a => (hinv a).1
    rw [others_eq_obs e t i (labOf w h) hl] at hstep
    have hk : Dispersion.CoverDFS.key (eLight e t i) = labOf w h i := by simp [Dispersion.CoverDFS.key, hl i]
    rw [hk] at hstep
    refine ⟨?_, ?_⟩
    · rw [hstep.1, Dispersion.IDDFSEngine.moveTo_toAct]; rfl
    · show eRec e (t + 1) i = _
      unfold eRec; rw [hstep.2.1, dec_enc]; rfl
  hinit := by
    intro i
    show dec (e.conf 0 i).1.2.reg = {}
    rw [h0]
    exact dec_enc {}
  hloop := by
    intro v q hq heq
    have hqD : q < w.D := lt_of_lt_of_le hq (w.G.degree_le v)
    rw [Dispersion.IDDFS.nb, dite_eq_left_of_eq_true (eq_true hqD)] at heq
    have hadj : w.H.Adj v v := (compat_mask w v v).2 ⟨⟨q, hqD⟩, hq, heq⟩
    exact hadj.ne rfl
  hkn := by
    have : (PP w.team).agents = w.team := h
    rw [this]; exact hw.1.2
  hconn := by
    intro u v
    obtain ⟨p⟩ := (hw.2.2.2.2.2.2.1 True.intro).preconnected u v
    induction p with
    | nil => exact .refl
    | cons ha _ ih => exact .head ((compat_mask w _ _).1 ha) ih

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- The flag of an agent says whether its record is black. -/
theorem flag_iff {w : GraphAgentInstance} {k : ℕ} (e : Exec w k) (t : ℕ) (i : Fin (PP k).agents) :
    flagOf (algorithmOutput (a := disperseMIS.runAlgorithm k) e t i) = true ↔
      (eRec e t i).col = .black := by
  simp [flagOf, algorithmOutput, GraphUniformProgram.runAlgorithm, disperseMIS, outOf, eRec,
    eLight, collapseView, graphAgentSystem, labelledAgentSystem]

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- An injective map `Fin a → Fin b` with `a = b` is surjective. -/
theorem fin_surjective {a b : ℕ} (h : a = b) {f : Fin a → Fin b}
    (hf : Function.Injective f) : Function.Surjective f := by
  subst b
  exact Finite.injective_iff_surjective.mp hf

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- **Every admitted run meets the goal** within `10⁴ n (Δ + 1) + 10⁴` rounds. -/
theorem run_goal (w : GraphAgentInstance) (hw : parts_no_knowledge.instanceOk axes_no_knowledge w)
    (hkn : w.team = w.n) (h : (PP w.team).agents = w.team)
    (e : GraphAgentExecution (disperseMIS.runAlgorithm w.team) w)
    (ht : parts_no_knowledge.timing.predicate e.sched)
    (h0 : e.conf 0 = parts_no_knowledge.initialConf w (PP w.team) h)
    (hok : parts_no_knowledge.execOk axes_no_knowledge w h e) :
    ∃ T ≤ 10000 * (w.n * (Finset.univ.sup (fun v => w.G.degree v) + 1)) + 10000,
      misAgentsHoldsAt (a := disperseMIS.runAlgorithm w.team) (w := w) e T := by
  have hs : ∀ t, e.sched t = Set.univ := ht
  let R := toDRun w hw h e hs hok.1 h0
  obtain ⟨T, hT, hfreeze, hdec, hdist, hblack, hwhite⟩ := R.final (h.trans hkn)
  refine ⟨T, hT, ?_⟩
  have hsur : Function.Surjective (R.pos T) :=
    fin_surjective (h.trans hkn) (fun a b hab => hdist a b hab)
  let S : Set (Fin w.n) := {v | ∃ a, R.pos T a = v ∧ (R.rc T a).col = .black}
  refine ⟨S, ⟨?_, ?_⟩, ?_⟩
  · rintro u ⟨a, rfl, ha⟩ v ⟨b, rfl, hb⟩ hab
    have hne : a ≠ b := fun he => hab.ne (congrArg (R.pos T) he)
    exact hblack a b hne ((compat_mask w _ _).1 hab) ha hb
  · intro v hv
    obtain ⟨a, rfl⟩ := hsur v
    cases hc : (R.rc T a).col with
    | undec => exact absurd hc (hdec a)
    | black => exact absurd ⟨a, rfl, hc⟩ hv
    | white =>
      obtain ⟨b, hab, hb⟩ := hwhite a hc
      exact ⟨R.pos T b, ⟨b, rfl, hb⟩, ((compat_mask w _ _).2 hab).symm⟩
  · intro t' ht'
    refine ⟨funext fun a => (hfreeze t' ht' a).1, ?_, ?_⟩
    · rintro v ⟨a, rfl, -⟩
      exact ⟨a, (hfreeze t' ht' a).1⟩
    · intro a
      show flagOf (algorithmOutput (a := disperseMIS.runAlgorithm w.team) e t' a) = true ↔
        R.pos t' a ∈ S
      refine (flag_iff (w := w) (k := w.team) e t' a).trans ?_
      change (R.rc t' a).col = .black ↔ R.pos t' a ∈ S
      rw [(hfreeze t' ht' a).1, (hfreeze t' ht' a).2]
      constructor
      · intro ha; exact ⟨a, rfl, ha⟩
      · rintro ⟨b, hb, hcb⟩
        rw [← hdist b a hb]; exact hcb

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- **Every register the agents hold has `O(n log n)` bits.** -/
theorem reg_size (w : GraphAgentInstance) (hw : parts_no_knowledge.instanceOk axes_no_knowledge w)
    (hkn : w.team = w.n) (r : (PP w.team).Reg)
    (hr : r ∈ parts_no_knowledge.usedRegs axes_no_knowledge w (PP w.team)) :
    (PP w.team).regBits r ≤ 64 * (64 * ((w.n + 1) * (Nat.size (w.n + (w.n + w.n ^ 2) + 2) + 1))) := by
  obtain ⟨h, e, t, i, htime, h0, hok, _, _, hr⟩ := hr
  have hs : ∀ t, e.sched t = Set.univ := htime
  have hnf : NoFaults e := hok.1
  have hb := reg_le (toDRun w hw h e hs hnf h0) (h.trans hkn) t i
  have hinv := (light_inv w h e hs hnf h0 t i).2.2
  change Nat.size r ≤ _
  rw [← hr]
  change Nat.size (eLight e t i).reg ≤ _
  rw [hinv]
  exact hb

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound in
/-- **The memory contents**: the entry port is never written, so there is one content. -/
theorem mem_card (w : GraphAgentInstance) :
    (parts_no_knowledge.usedMemory axes_no_knowledge w (PP w.team)).card ≤ 1 := by
  classical
  have hkey : ∀ z ∈ parts_no_knowledge.usedMemory axes_no_knowledge w (PP w.team),
      z.2.2 = none := by
    intro z hz
    simp only [Parts.usedMemory, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    obtain ⟨h, e, t, i, ht, h0, hok, _, he⟩ := hz
    have hs : ∀ t, e.sched t = Set.univ := ht
    have hm := (light_inv w h e hs hok.1 h0 t i).2.1
    rw [← he]
    exact hm
  apply Finset.card_le_one.2
  intro x hx y hy
  have a1 : x.1.val < 1 := x.1.isLt
  have a2 : y.1.val < 1 := y.1.isLt
  have b1 : x.2.1.val < 1 := x.2.1.isLt
  have b2 : y.2.1.val < 1 := y.2.1.isLt
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega))
    ((hkey x hx).trans (hkey y hy).symm))

/-- **The engine bridge**: on every admitted instance with `k = n`, the program solves the goal
of the family, within `K n (Δ + 1) + K` rounds in the true maximum degree `Δ`, and with
`K n (log₂ n + 1) + K` bits (the `composeU` measure, before the identifier charge). -/
theorem mis_bridge :
    ∃ K : ℕ,
      ∀ w : GraphAgentInstance,
        parts_no_knowledge.instanceOk axes_no_knowledge w → w.team = w.n →
        (composeU axes_no_knowledge familyGoal false parts_no_knowledge).Solves misAlg w ∧
        (composeU axes_no_knowledge familyGoal false parts_no_knowledge).time misAlg w ≤
          K * (w.n * (Finset.univ.sup (fun v => w.G.degree v) + 1)) + K ∧
        (composeU axes_no_knowledge familyGoal false parts_no_knowledge).timeBounded misAlg w ∧
        (composeU axes_no_knowledge familyGoal false parts_no_knowledge).bits misAlg w ≤
          K * (w.n * (Nat.log2 w.n + 1)) + K := by
  refine ⟨50000, ?_⟩
  intro w hw hkn
  have h : (PP w.team).agents = w.team := Nat.max_eq_right w.hteam
  have hB : parts_no_knowledge.TimeBound axes_no_knowledge (disperseMIS.runAlgorithm w.team) w h
      (10000 * (w.n * (Finset.univ.sup (fun v => w.G.degree v) + 1)) + 10000) := by
    intro e ht h0 hok
    obtain ⟨T, hT, hgoal⟩ := run_goal w hw hkn h e ht h0 hok
    exact ⟨T, le_trans hT (Nat.le_add_left _ _), hgoal⟩
  have hreg : parts_no_knowledge.RegBoundedOn axes_no_knowledge w (PP w.team) ∧
      parts_no_knowledge.registerBits axes_no_knowledge w (PP w.team) ≤
        64 * (64 * ((w.n + 1) * (Nat.size (w.n + (w.n + w.n ^ 2) + 2) + 1))) := by
    have hb : ∀ z ∈ (PP w.team).regBits '' parts_no_knowledge.usedRegs axes_no_knowledge w
        (PP w.team), z ≤ 64 * (64 * ((w.n + 1) * (Nat.size (w.n + (w.n + w.n ^ 2) + 2) + 1))) := by
      rintro _ ⟨r, hr, rfl⟩
      exact reg_size w hw hkn r hr
    exact ⟨⟨_, hb⟩, csSup_le' hb⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · change parts_no_knowledge.graphTask axes_no_knowledge (disperseMIS.runAlgorithm w.team) w
      (fun e => misAgentsRead (a := disperseMIS.runAlgorithm w.team) (w := w) e)
    refine ⟨h, ⟨?_, hreg.1⟩, ?_, ?_, ?_⟩
    · intro hn
      exact (Assumptions.Model.Communication.Local.isNone_iff.mp hn).elim
    · intro he
      change GraphAgentFamily.misAgents = .exploration at he
      cases he
    · intro he
      change GraphAgentFamily.misAgents = .rendezvous at he
      cases he
    · intro h' e ht h0 hok
      obtain ⟨T, _, hgoal⟩ := hB e ht h0 hok
      exact ⟨T, hgoal⟩
  · change leastTime (parts_no_knowledge.TimeBound axes_no_knowledge
      (disperseMIS.runAlgorithm w.team) w) ≤ _
    have := leastTime_le (B := parts_no_knowledge.TimeBound axes_no_knowledge
      (disperseMIS.runAlgorithm w.team) w) h _ hB
    omega
  · change ∃ h' : (disperseMIS.runAlgorithm w.team).program.agents = w.team, ∃ t,
      parts_no_knowledge.TimeBound axes_no_knowledge (disperseMIS.runAlgorithm w.team) w h' t
    exact ⟨h, _, hB⟩
  · change parts_no_knowledge.instanceBits axes_no_knowledge w (PP w.team) ≤ _
    unfold Parts.instanceBits
    change Nat.clog 2 (parts_no_knowledge.usedMemory axes_no_knowledge w (PP w.team)).card +
      parts_no_knowledge.registerBits axes_no_knowledge w (PP w.team) ≤ _
    have hc : Nat.clog 2 (parts_no_knowledge.usedMemory axes_no_knowledge w (PP w.team)).card ≤ 0 :=
      Nat.clog_le_of_le_pow (by simpa using mem_card w)
    have h1 := bits_arith w.n
    have h2 := hreg.2
    omega

end MobilityMatters.Survey.MisAgents.Program.Bridge
