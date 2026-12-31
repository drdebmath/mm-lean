module

public import MobilityMatters.Formalization.Bound.Rendezvous.Async
public import MobilityMatters.Survey.Rendezvous.Rows.AsyncAnonymousTunnel
public import MobilityMatters.Survey.Rendezvous.Rows.HiddenEdgeCover
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.Basic.Countable.Basic

@[expose] public section

/-!
# Asynchronous rendezvous of labelled agents without any knowledge (hub task #6687)

| Source | Lean name | Status |
|---|---|---|
| [Czyzowicz2012Everywhere] Theorem 3.1 (p. 5), finite graphs | `obligation_Czyzowicz2012Everywhere_async_1_at_model` | PROVED at `model_async`, by another algorithm, which also enumerates the configurations (below); countably infinite graphs and the cost are NOT STATED |
| [Dieudonne2015Polynomial] Theorem 3.1 (p. 16), feasibility only | `obligation_Dieudonne2015Polynomial_async_2_at_model` | PROVED at `model_async`, by the same algorithm, which is not the source's; the polynomial cost is NOT STATED in the row and is not proved here |
| a meeting can be forced in one given configuration, after any two finite port words | `force` | PROVED |
| one port sequence per label that works in every finite connected port graph | `exists_sequences` | PROVED |
| the model admits an instance (two agents on the two nodes of a single edge) | `edgeInstance_ok` | PROVED |

**The algorithm.** The label `ℓ` follows a fixed infinite sequence of ports `f ℓ`, each read modulo
the degree of the node; the register counts the activations. There are countably many
configurations (port graph, two starts, two labels). Stage `i` extends the finite words of the two
labels of configuration `i` such that the two agents meet in this configuration under every
schedule, whatever the later stages append. If the words so far lead agent 1 from `s₁` to `u₁`
and agent 2 from `s₂` to `u₂`, agent 1 then walks `Z`: back to `s₁`, on to `s₂`, and along the word of
agent 2 to `u₂`. Agent 2 walks `Z` backwards. When the first agent completes its word, the other one
either is on `Z`, and they have crossed (`meet_of_reverse`), or is still on its old word, which the
first agent has just walked from the start, and so has caught up with it (`meet_of_follow`).
The enumeration of the configurations is the idea of [Czyzowicz2012Everywhere] Sect. 3; the
construction in a stage is not taken from there. The sequences are obtained by choice; no
computability is claimed.

**Declared deviations.** Asynchrony is a fair schedule of atomic rounds, and a swap in one round
counts as a meeting (D1 of #309). The register is unbounded (`RendezvousAsyncMemory.task`); under a
register bound per instance the statement is false (`RowsAsync.no_solver`). The bounds of the rows
are `Bound.finite`, without a numeric condition on time or memory.
-/

namespace MobilityMatters.Survey.Rendezvous.RowsAsync.Part2

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Schedule
open MobilityMatters.Survey.Rendezvous.Models
open MobilityMatters.Survey.Rendezvous.AsyncAnonymousRoutes
open MobilityMatters.Survey.Rendezvous.Rows.HiddenEdge (clk clk_succ_of_mem clk_succ_of_notMem
  cinst coverG cover_link)

/-! ## 1. Port words on a port graph -/

section words

variable {V : Type*} {D : ℕ} (G : PortGraph V D)

/-- The node reached from `x` by the port word `ps`. -/
def run (x : V) (ps : List ℕ) : V := ps.foldl (fun y p => (stepNode G y p).1) x

/-- Every node is reached from every node by a port word. -/
def Reach : Prop := ∀ x y : V, ∃ ps, run G x ps = y

/-- A valid port leads to its neighbour. -/
theorem stepNode_port (x : V) (p : Fin D) (hp : p.val < G.degree x) :
    (stepNode G x p.val).1 = G.nbr x p := by
  have h : 0 < G.degree x := by omega
  simp [stepNode, portAt, h, Nat.mod_eq_of_lt hp]

/-- A move at a node with ports leads through the port `p` modulo the degree. -/
theorem stepNode_mod (x : V) (p : ℕ) (h : 0 < G.degree x) : (stepNode G x p).1 =
    G.nbr x ⟨p % G.degree x, (Nat.mod_lt p h).trans_le (G.degree_le x)⟩ := by
  simp [stepNode, portAt, h]

/-- At a node without ports a move stays. -/
theorem stepNode_none (x : V) (p : ℕ) (h : ¬ 0 < G.degree x) : (stepNode G x p).1 = x := by
  simp [stepNode, portAt, h]

/-- Every move can be undone by one move. -/
theorem stepNode_back (x : V) (p : ℕ) : ∃ q, (stepNode G (stepNode G x p).1 q).1 = x := by
  by_cases h : 0 < G.degree x
  · let r : Fin D := ⟨p % G.degree x, (Nat.mod_lt p h).trans_le (G.degree_le x)⟩
    have hr : r.val < G.degree x := Nat.mod_lt p h
    have e : (stepNode G x p).1 = G.nbr x r := stepNode_mod G x p h
    rw [e]
    exact ⟨(G.rev x r).val, by rw [stepNode_port G _ _ (G.rev_valid x r hr), G.rev_spec x r hr]⟩
  · exact ⟨0, by rw [stepNode_none G x p h, stepNode_none G x 0 h]⟩

/-- The word `l₁ ++ l₂` after `|l₁| + k` moves. -/
theorem run_add (x : V) (l₁ l₂ : List ℕ) (k : ℕ) :
    run G x ((l₁ ++ l₂).take (l₁.length + k)) = run G (run G x l₁) (l₂.take k) := by
  rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
  exact List.foldl_append ..

/-- A word can be walked backwards. -/
theorem exists_back (x : V) (ps : List ℕ) : ∃ rs : List ℕ, rs.length = ps.length ∧
    ∀ k ≤ ps.length, run G x (ps.take k) = run G (run G x ps) (rs.take (ps.length - k)) := by
  induction ps using List.reverseRecOn with
  | nil => exact ⟨[], rfl, fun k _ => by simp [run]⟩
  | append_singleton ps p ih =>
    obtain ⟨rs, hl, hrs⟩ := ih
    obtain ⟨q, hq⟩ := stepNode_back G (run G x ps) p
    have hend : run G x (ps ++ [p]) = (stepNode G (run G x ps) p).1 := by simp [run]
    refine ⟨q :: rs, by simp [hl], fun k hk => ?_⟩
    rw [List.length_append, List.length_singleton] at hk ⊢
    rcases Nat.lt_or_ge ps.length k with h | h
    · obtain rfl : k = ps.length + 1 := by omega
      rw [Nat.sub_self, List.take_of_length_le (by simp)]
      rfl
    · rw [List.take_append_of_le_length h, hrs k h,
        show ps.length + 1 - k = (ps.length - k) + 1 by omega, List.take_succ_cons, hend]
      show _ = run G (stepNode G _ q).1 _
      rw [hq]

end words

/-! ## 2. Forcing a meeting in one configuration -/

/-- The timing argument, when the first agent completes its word (`A + m` moves) no later than the
second one (`B + m` moves). The last `m` moves of the two are the same walk in opposite
directions, and the last `B` moves of the first agent are the first `B` moves of the second. -/
theorem meet_core {V : Type*} {α β : ℕ → V} {f g : ℕ → ℕ} (hf : Progress f) (hg : Progress g)
    {A B m I T : ℕ} (hrev : ∀ k ≤ m, α (A + k) = β (B + (m - k)))
    (hfol : ∀ k ≤ B, α (I + k) = β (0 + k)) (hI : I + B = A + m)
    (hT : f T = A + m) (hgT : g T ≤ B + m) : ∃ t, MeetAt α β f g t := by
  have mf := hf.2.1.monotone
  have mg := hg.2.1.monotone
  rcases Nat.lt_or_ge (g T) B with h | h
  · obtain ⟨t₁, h₁⟩ := hf.exists_eq I
    have h12 : t₁ ≤ T := by
      by_contra hc
      have := mf (show T ≤ t₁ by omega)
      omega
    obtain ⟨t, ht⟩ := meet_of_follow hf.2.1 hg.2.1 hfol h12 h₁.ge (Nat.zero_le _)
      (by omega) (by omega) (by omega)
    exact ⟨t, Or.inl ht⟩
  · obtain ⟨a, ha⟩ := hf.exists_eq A
    obtain ⟨b, hb⟩ := hg.exists_eq B
    obtain ⟨a', ha', haT⟩ : ∃ a', f a' = A ∧ a' ≤ T := by
      rcases le_total a T with h' | h'
      · exact ⟨a, ha, h'⟩
      · have := mf h'
        exact ⟨T, by omega, le_rfl⟩
    obtain ⟨b', hb', hbT⟩ : ∃ b', g b' = B ∧ b' ≤ T := by
      rcases le_total b T with h' | h'
      · exact ⟨b, hb, h'⟩
      · have := mg h'
        exact ⟨T, by omega, le_rfl⟩
    rcases le_total a' b' with h' | h'
    · have h1 := mf h'
      have h2 := mf hbT
      exact meet_of_reverse hf.2.1 hg.2.1 hrev (t₁ := b') (t₂ := T) (by omega) (by omega)
        (by omega) (by omega)
    · have h1 := mg h'
      have h2 := mg haT
      exact meet_of_reverse hf.2.1 hg.2.1 hrev (t₁ := a') (t₂ := T) (by omega) (by omega)
        (by omega) (by omega)

/-- The words `l₁` from `s₁` and `l₂` from `s₂` **force a meeting**: two agents whose routes start
with them meet under every pair of progress counters. -/
def Forced {V : Type*} {D : ℕ} (G : PortGraph V D) (s₁ s₂ : V) (l₁ l₂ : List ℕ) : Prop :=
  ∀ α β : ℕ → V, (∀ k ≤ l₁.length, α k = run G s₁ (l₁.take k)) →
    (∀ k ≤ l₂.length, β k = run G s₂ (l₂.take k)) →
    ∀ f g : ℕ → ℕ, Progress f → Progress g → ∃ t, MeetAt α β f g t

/-- **Any two words can be extended so that they force a meeting.** -/
theorem force {V : Type*} {D : ℕ} (G : PortGraph V D) (hG : Reach G) (s₁ s₂ : V)
    (p₁ p₂ : List ℕ) : ∃ e₁ e₂, Forced G s₁ s₂ (p₁ ++ e₁) (p₂ ++ e₂) := by
  obtain ⟨a, hal, ha⟩ := exists_back G s₁ p₁
  obtain ⟨c, hc⟩ := hG s₁ s₂
  have ha0 : run G (run G s₁ p₁) a = s₁ := by
    have := ha 0 (Nat.zero_le _)
    rw [Nat.sub_zero, ← hal, List.take_length, List.take_zero] at this
    exact this.symm
  have hac : run G (run G s₁ p₁) (a ++ c) = s₂ := by
    rw [← hc]
    conv_rhs => rw [← ha0]
    exact List.foldl_append ..
  obtain ⟨b, hbl, hb⟩ := exists_back G (run G s₁ p₁) ((a ++ c) ++ p₂)
  have hend : run G (run G s₁ p₁) ((a ++ c) ++ p₂) = run G s₂ p₂ := by
    conv_rhs => rw [← hac]
    exact List.foldl_append ..
  rw [hend] at hb
  have hm : ((a ++ c) ++ p₂).length = (a ++ c).length + p₂.length := List.length_append
  have hac' : (a ++ c).length = p₁.length + c.length := by rw [List.length_append, hal]
  refine ⟨(a ++ c) ++ p₂, b, fun α β hα hβ f g hf hg => ?_⟩
  rw [List.length_append] at hα hβ
  rw [hbl] at hβ
  have hα' : ∀ k ≤ ((a ++ c) ++ p₂).length, α (p₁.length + k) =
      run G (run G s₁ p₁) (((a ++ c) ++ p₂).take k) := fun k hk => by
    rw [hα _ (by omega), run_add]
  have hβ' : ∀ k ≤ ((a ++ c) ++ p₂).length, β (p₂.length + k) =
      run G (run G s₂ p₂) (b.take k) := fun k hk => by
    rw [hβ _ (by omega), run_add]
  have hα0 : ∀ k ≤ p₁.length, α k = run G s₁ (p₁.take k) := fun k hk => by
    rw [hα k (by omega), List.take_append_of_le_length hk]
  have hβ0 : ∀ k ≤ p₂.length, β k = run G s₂ (p₂.take k) := fun k hk => by
    rw [hβ k (by omega), List.take_append_of_le_length hk]
  generalize hM : ((a ++ c) ++ p₂).length = M at *
  have hrev : ∀ k ≤ M, α (p₁.length + k) = β (p₂.length + (M - k)) := fun k hk => by
    rw [hα' k hk, hβ' _ (Nat.sub_le _ _), hb k hk]
  have hrev' : ∀ k ≤ M, β (p₂.length + k) = α (p₁.length + (M - k)) := fun k hk => by
    rw [hrev _ (Nat.sub_le _ _), Nat.sub_sub_self hk]
  have hfol : ∀ k ≤ p₂.length, α (p₁.length + (a ++ c).length + k) = β (0 + k) := fun k hk => by
    rw [Nat.add_assoc, hα' _ (by omega), run_add, hac, Nat.zero_add, hβ0 k hk]
  have hfol' : ∀ k ≤ p₁.length, β (p₂.length + (M - p₁.length) + k) = α (0 + k) := fun k hk => by
    rw [Nat.add_assoc, hrev' _ (by omega), hα' _ (by omega),
      show M - (M - p₁.length + k) = p₁.length - k by omega, Nat.zero_add, hα0 k hk, ha k hk,
      List.append_assoc, List.take_append_of_le_length (by omega)]
  obtain ⟨T₁, h₁⟩ := hf.exists_eq (p₁.length + M)
  obtain ⟨T₂, h₂⟩ := hg.exists_eq (p₂.length + M)
  rcases le_total T₁ T₂ with h | h
  · exact meet_core hf hg hrev hfol (by omega) h₁ (h₂ ▸ hg.2.1.monotone h)
  · obtain ⟨t, ht⟩ := meet_core hg hf hrev' hfol' (by omega) h₂ (h₁ ▸ hf.2.1.monotone h)
    exact ⟨t, ht.symm⟩

/-! ## 3. The port sequences of all labels -/

/-- There are countably many port graphs on `Fin n` with ports below `D`. -/
theorem countable_portGraph (n D : ℕ) : Countable (PortGraph (Fin n) D) := by
  refine Function.Injective.countable (f := fun G : PortGraph (Fin n) D =>
    (G.degree, G.nbr, G.rev)) ?_
  rintro ⟨d, _, x, _, r, _, _⟩ ⟨d', _, x', _, r', _, _⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

/-- A **configuration**: a port graph, two starts and two labels. -/
structure Cfg where
  /-- the number of nodes -/
  n : ℕ
  /-- the bound on the degrees -/
  D : ℕ
  /-- the port graph -/
  G : PortGraph (Fin n) D
  /-- the start of the first agent -/
  s₁ : Fin n
  /-- the start of the second agent -/
  s₂ : Fin n
  /-- the label of the first agent -/
  a : ℕ
  /-- the label of the second agent -/
  b : ℕ

/-- There are countably many configurations. -/
theorem countable_cfg : Countable Cfg := by
  have := countable_portGraph
  refine Function.Injective.countable
    (β := Σ n : ℕ, Σ D : ℕ, PortGraph (Fin n) D × Fin n × Fin n × ℕ × ℕ)
    (f := fun x => ⟨x.n, x.D, x.G, x.s₁, x.s₂, x.a, x.b⟩) ?_
  rintro ⟨n, D, G, s, s', a, b⟩ ⟨n', D', G', r, r', a', b'⟩ h
  simp only [Sigma.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  have h := eq_of_heq h
  simp only [Sigma.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  have h := eq_of_heq h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- The words `W` of the labels force a meeting in the configuration `x`. -/
def Good (x : Cfg) (W : ℕ → List ℕ) : Prop :=
  Reach x.G → x.a ≠ x.b → Forced x.G x.s₁ x.s₂ (W x.a) (W x.b)

/-- One stage: the words are extended so that they force a meeting in the configuration `x`. -/
theorem exists_stage (x : Cfg) (W : ℕ → List ℕ) :
    ∃ W' : ℕ → List ℕ, (∀ ℓ, W ℓ <+: W' ℓ) ∧ Good x W' := by
  by_cases h : Reach x.G
  · obtain ⟨e₁, e₂, he⟩ := force x.G h x.s₁ x.s₂ (W x.a) (W x.b)
    refine ⟨fun ℓ => if ℓ = x.a then W ℓ ++ e₁ else if ℓ = x.b then W ℓ ++ e₂ else W ℓ,
      fun ℓ => ?_, fun _ hab => ?_⟩
    · dsimp only
      split_ifs
      · exact List.prefix_append _ _
      · exact List.prefix_append _ _
      · exact List.prefix_rfl
    · simpa [hab.symm] using he
  · exact ⟨W, fun _ => List.prefix_rfl, fun h' => absurd h' h⟩

/-- The route of a port sequence. -/
def pos {V : Type*} {D : ℕ} (G : PortGraph V D) (q : ℕ → ℕ) (s : V) : ℕ → V
  | 0 => s
  | k + 1 => (stepNode G (pos G q s k) (q k)).1

/-- The route of a sequence that starts with the word `l`. -/
theorem pos_eq_run {V : Type*} {D : ℕ} (G : PortGraph V D) (q : ℕ → ℕ) (s : V) (l : List ℕ)
    (hl : ∀ (k : ℕ) (h : k < l.length), l[k] = q k) (k : ℕ) (hk : k ≤ l.length) :
    pos G q s k = run G s (l.take k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.take_succ_eq_append_getElem (by omega), pos, ih (by omega), hl k (by omega)]
    simp [run]

/-- **One port sequence per label**, such that two agents with distinct labels meet in every
finite connected port graph, from every two starts, under every pair of progress counters. -/
theorem exists_sequences : ∃ q : ℕ → ℕ → ℕ, ∀ x : Cfg, Reach x.G → x.a ≠ x.b →
    ∀ f g : ℕ → ℕ, Progress f → Progress g →
      ∃ t, MeetAt (pos x.G (q x.a) x.s₁) (pos x.G (q x.b) x.s₂) f g t := by
  classical
  have := countable_cfg
  let _ : Encodable Cfg := Encodable.ofCountable Cfg
  choose F hF hgood using exists_stage
  let W : ℕ → ℕ → List ℕ := fun i => Nat.rec (fun _ => [])
    (fun i U => match (Encodable.decode i : Option Cfg) with
      | none => U
      | some x => F x U) i
  have hW : ∀ i, W (i + 1) = match (Encodable.decode i : Option Cfg) with
      | none => W i
      | some x => F x (W i) := fun _ => rfl
  have hstep : ∀ i ℓ, W i ℓ <+: W (i + 1) ℓ := by
    intro i ℓ
    rw [hW]
    cases (Encodable.decode i : Option Cfg) with
    | none => exact List.prefix_rfl
    | some x => exact hF x (W i) ℓ
  have hmono : ∀ ℓ i j, i ≤ j → W i ℓ <+: W j ℓ := by
    intro ℓ i j hij
    induction j, hij using Nat.le_induction with
    | base => exact List.prefix_rfl
    | succ j _ ih => exact ih.trans (hstep j ℓ)
  let q : ℕ → ℕ → ℕ := fun ℓ k =>
    if h : ∃ i, k < (W i ℓ).length then (W h.choose ℓ)[k]'h.choose_spec else 0
  have hq : ∀ i ℓ (k : ℕ) (h : k < (W i ℓ).length), (W i ℓ)[k] = q ℓ k := by
    intro i ℓ k h
    have hex : ∃ i, k < (W i ℓ).length := ⟨i, h⟩
    have e : q ℓ k = (W hex.choose ℓ)[k]'hex.choose_spec := dite_eq_left hex
    rw [e]
    rcases le_total i hex.choose with h' | h'
    · exact (hmono ℓ _ _ h').getElem h
    · exact ((hmono ℓ _ _ h').getElem hex.choose_spec).symm
  refine ⟨q, fun x hx hab => ?_⟩
  have hg : Good x (W (Encodable.encode x + 1)) := by
    rw [hW, Encodable.encodek]
    exact hgood x _
  exact hg hx hab _ _ (pos_eq_run _ _ _ _ (hq (Encodable.encode x + 1) x.a))
    (pos_eq_run _ _ _ _ (hq (Encodable.encode x + 1) x.b))

/-! ## 4. The program -/

/-- Leave by the port `p` modulo the degree `d`; stay at a node without ports. -/
def seqAct (d D p : ℕ) : AgentAct (Fin D) :=
  if h : 0 < d ∧ p % d < D then .leave ⟨p % d, h.2⟩ else .stay

/-- The program of the port sequences `q`: the register counts the activations, and activation
`k` of the label `ℓ` takes the port `q ℓ k` modulo the degree. -/
def seqProgram (q : ℕ → ℕ → ℕ) : GraphAgentProgram where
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
    (0, { snap.own with reg := (snap.own.reg + 1 : ℕ) },
      seqAct snap.degree D (q (snap.own.label.getD 0) snap.own.reg))

/-- The program with an output channel that produces nothing. -/
def seqAlgorithm (q : ℕ → ℕ → ℕ) : GraphAgentAlgorithm where
  program := seqProgram q
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

/-- The program does not read the co-located agents. -/
theorem seqProgram_silent (q : ℕ → ℕ → ℕ) : (seqProgram q).Silent := fun _ _ _ => rfl

/-- The activation counts of a fair schedule are progress counters. -/
theorem clk_progress {ι : Type} {σ : RoundSchedule ι} (hσ : σ.Fair) (i : ι) :
    Progress (clk σ i) := by
  have hs : Steps (clk σ i) := fun t => by
    by_cases h : i ∈ σ t
    · exact Or.inr (clk_succ_of_mem h)
    · exact Or.inl (clk_succ_of_notMem h)
  refine ⟨rfl, hs, fun K => ?_⟩
  induction K with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ K ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨t', ht', hi⟩ := hσ i t
    have := hs.monotone ht'
    exact ⟨t' + 1, by rw [clk_succ_of_mem hi]; omega⟩

/-- The engine moves an agent by `stepNode`. -/
theorem seq_move {q : ℕ → ℕ → ℕ} {w : GraphAgentInstance}
    (adv : (graphAgentSystem w (seqProgram q)).Adv)
    (c : Fin (seqProgram q).agents → (graphAgentSystem w (seqProgram q)).Pos ×
      (graphAgentSystem w (seqProgram q)).Light) (i : Fin (seqProgram q).agents) (p : ℕ) :
    (graphAgentSystem w (seqProgram q)).move adv c i
      (seqAct (w.G.degree (c i).1) w.D p) = (stepNode w.G (c i).1 p).1 := by
  by_cases hd : 0 < w.G.degree (c i).1
  · have hm := Nat.mod_lt p hd
    have h1 : seqAct (w.G.degree (c i).1) w.D p =
        .leave ⟨p % w.G.degree (c i).1, hm.trans_le (w.G.degree_le _)⟩ :=
      dite_eq_left ⟨hd, hm.trans_le (w.G.degree_le _)⟩
    have h2 : (stepNode w.G (c i).1 p).1 =
        w.G.nbr (c i).1 ⟨p % w.G.degree (c i).1, hm.trans_le (w.G.degree_le _)⟩ :=
      stepNode_mod w.G (c i).1 p hd
    rw [h1, h2]
    exact ite_eq_left hm
  · have h1 : seqAct (w.G.degree (c i).1) w.D p = .stay := dite_eq_right fun h => hd h.1
    have h2 : (stepNode w.G (c i).1 p).1 = (c i).1 := stepNode_none w.G (c i).1 p hd
    rw [h1, h2]
    rfl

/-- The register of an agent. -/
def regOf {q : ℕ → ℕ → ℕ} {w : GraphAgentInstance}
    (c : Common.Configuration (graphAgentSystem w (seqProgram q)) (seqProgram q).stateType)
    (i : Fin (seqProgram q).agents) : ℕ := (c i).1.2.reg

/-- **A run is the solo route, read at the activation count.** -/
theorem seq_run {q : ℕ → ℕ → ℕ} {w : GraphAgentInstance}
    (E : Common.RelaxedExecution (graphAgentSystem w (seqProgram q))
      ((seqProgram q).toAlgorithm w)) (hfol : ∀ t i, E.FollowsStep t i)
    (i : Fin (seqProgram q).agents) (ℓ : ℕ) (hl : (E.conf 0 i).1.2.label = some ℓ)
    (hr : regOf (E.conf 0) i = 0) (t : ℕ) :
    (E.conf t i).1.2.label = some ℓ ∧ regOf (E.conf t) i = clk E.sched i t ∧
      (E.conf t i).1.1 = pos w.G (q ℓ) (E.conf 0 i).1.1 (clk E.sched i t) := by
  induction t with
  | zero => exact ⟨hl, hr, rfl⟩
  | succ t ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    by_cases hi : i ∈ E.sched t
    · have hstep : E.conf (t + 1) i = Common.step (graphAgentSystem w (seqProgram q))
        ((seqProgram q).toAlgorithm w) (E.sched t) (E.adv t) (E.conf t) i := hfol t i
      have hpos := Common.step_active_position (graphAgentSystem w (seqProgram q))
        ((seqProgram q).toAlgorithm w) (E.sched t) (E.adv t) (E.conf t) hi
      have hlight := Common.step_active_light (graphAgentSystem w (seqProgram q))
        ((seqProgram q).toAlgorithm w) (E.sched t) (E.adv t) (E.conf t) hi
      rw [← hstep] at hpos hlight
      rw [clk_succ_of_mem hi]
      refine ⟨(congrArg (fun l => l.label) hlight).trans ih1, ?_, ?_⟩
      · have e : regOf (E.conf (t + 1)) i = regOf (E.conf t) i + 1 :=
          congrArg (fun l : (seqProgram q).Mem w.D => l.reg) hlight
        rw [e, ih2]
      · refine hpos.trans ((seq_move (E.adv t) (fun j => (E.conf t j).1) i
          (q ((E.conf t i).1.2.label.getD 0) (E.conf t i).1.2.reg)).trans ?_)
        have e : pos w.G (q ℓ) (E.conf 0 i).1.1 (clk E.sched i t + 1) =
            (stepNode w.G (pos w.G (q ℓ) (E.conf 0 i).1.1 (clk E.sched i t))
              (q ℓ (clk E.sched i t))).1 := rfl
        rw [e, ← ih3, ih1, ← ih2]
        rfl
    · rw [Common.RelaxedExecution.inactive_unchanged (hfol t i) hi, clk_succ_of_notMem hi]
      refine ⟨ih1, ?_, ih3⟩
      rw [← ih2]
      unfold regOf
      rw [Common.RelaxedExecution.inactive_unchanged (hfol t i) hi]

/-- A connected underlying graph gives port words between all nodes. -/
theorem reach_of_connected (w : GraphAgentInstance) (hc : w.H.Connected) : Reach w.G := by
  intro x y
  obtain ⟨wk⟩ := hc.preconnected x y
  induction wk with
  | nil => exact ⟨[], rfl⟩
  | cons hadj _ ih =>
    obtain ⟨p, hp, hpn⟩ := (w.compat _ _).1 hadj
    obtain ⟨ps, hps⟩ := ih
    refine ⟨p.val :: ps, ?_⟩
    show run w.G (stepNode w.G _ p.val).1 ps = _
    rw [stepNode_port w.G _ p hp, hpn, hps]

/-! ## 5. The rows -/

/-- The single edge, as the trivial cover of the clique on two nodes. -/
def edgeEquiv : Unit × Fin (1 + 1) ≃ Fin 2 := Equiv.punitProd _

/-- Two agents with the labels `1` and `2` on the two nodes of a single edge. -/
noncomputable def edgeInstance : GraphAgentInstance :=
  { cinst (d := 1) (fun _ _ f => f) (fun _ _ _ => rfl) edgeEquiv 2 (by decide)
      (fun _ => ()) (fun i => i.val + 1) with
    start := fun i => i }

/-- The single edge is connected. -/
theorem edge_connected :
    (coverG (d := 1) (fun _ _ f => f) (fun _ _ _ => rfl) edgeEquiv).Connected := by
  have : Nonempty (Fin 2) := ⟨0⟩
  refine SimpleGraph.Connected.mk fun u v => ?_
  obtain ⟨⟨⟨⟩, x⟩, rfl⟩ := edgeEquiv.surjective u
  obtain ⟨⟨⟨⟩, y⟩, rfl⟩ := edgeEquiv.surjective v
  by_cases h : x = y
  · rw [h]
  · exact (cover_link (d := 1) (fun _ _ f => f) (fun _ _ _ => rfl) edgeEquiv h ()).reachable

/-- The model admits this instance, so the claim is not vacuous. -/
theorem edgeInstance_ok : parts_async.arbitraryInstanceOk axes_async edgeInstance := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, LabelSpaceOk.of_zero _ _ rfl⟩
  · exact (by decide : 1 ≤ 2)
  · exact fun i j hij => Fin.ext (Nat.succ_injective hij)
  · exact fun _ => Nat.succ_pos _
  · exact ⟨(by decide : 1 ≤ 2), le_rfl, fun _ => rfl⟩
  · trivial
  · exact edge_connected
  · exact fun _ => edge_connected
  · exact fun _ _ _ huv => huv.symm
  · exact (by decide : 1 ≤ 2)
  · exact (inferInstance : Finite (Fin 2))

/-- **Two agents with distinct positive labels meet in every finite connected graph, without any
knowledge, under every fair schedule.** The common content of the two rows. -/
theorem claim_async :
    Claim model_async Bound.finite Bound.finite Bound.finite Bound.finite := by
  obtain ⟨q, hq⟩ := exists_sequences
  refine ⟨⟨seqAlgorithm q, fun _ => seqProgram_silent q⟩, trivial, trivial, trivial, trivial,
    ⟨edgeInstance, rfl, edgeInstance_ok⟩, ?_⟩
  rintro w ⟨hteam, hok⟩
  change RendezvousAsyncMemory.task axes_async parts_async (seqAlgorithm q) w
  refine ⟨hteam.symm, fun _ => seqProgram_silent q,
    fun h => absurd (h : GraphAgentFamily.rendezvous = .exploration) (by decide),
    fun _ => hteam, ?_⟩
  intro h E hf h0 hE
  have hinj : Function.Injective w.labels := hok.2.1
  have hconn : w.H.Connected := hok.2.2.2.2.2.2.1 trivial
  have hfair : E.sched.Fair := hf
  have hrun : ∀ i t, (E.conf t i).1.1 = pos w.G (q (w.labels (Fin.cast h i)))
      (w.start (Fin.cast h i)) (clk E.sched i t) := by
    intro i t
    have h1 := (seq_run (q := q) E hE.1 i (w.labels (Fin.cast h i)) (by rw [h0]; rfl)
      (by rw [h0]; rfl) t).2.2
    rw [h1, h0]
    rfl
  let i : Fin (seqProgram q).agents := (0 : Fin 2)
  let j : Fin (seqProgram q).agents := (1 : Fin 2)
  have hij : i ≠ j := by
    show (0 : Fin 2) ≠ 1
    decide
  have hlab : w.labels (Fin.cast h i) ≠ w.labels (Fin.cast h j) := fun hh =>
    hij (Fin.cast_injective h (hinj hh))
  obtain ⟨t, ht⟩ := hq ⟨w.n, w.D, w.G, w.start (Fin.cast h i), w.start (Fin.cast h j),
    w.labels (Fin.cast h i), w.labels (Fin.cast h j)⟩ (reach_of_connected w hconn) hlab
    _ _ (clk_progress hfair i) (clk_progress hfair j)
  refine ⟨t, i, j, hij, ?_⟩
  rw [hrun i t, hrun j t, hrun i (t + 1), hrun j (t + 1)]
  exact ht

/-- **[Czyzowicz2012Everywhere] Theorem 3.1 on finite graphs, at `model_async`**: rendezvous is
feasible in every finite connected graph without any knowledge. The cost is not stated. -/
theorem obligation_Czyzowicz2012Everywhere_async_1_at_model :
    Claims.rendezvous.obligation_Czyzowicz2012Everywhere_async_1_at_model := claim_async

/-- **[Dieudonne2015Polynomial] Theorem 3.1, feasibility, at `model_async`**: the row asks for a
meeting in finite time. The source's polynomial cost is not stated in the row. -/
theorem obligation_Dieudonne2015Polynomial_async_2_at_model :
    Claims.rendezvous.obligation_Dieudonne2015Polynomial_async_2_at_model := claim_async

end MobilityMatters.Survey.Rendezvous.RowsAsync.Part2
