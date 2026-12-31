module

public import MobilityMatters.Survey.Dispersion.RandomizedModel
public import MobilityMatters.Survey.Dispersion.Goal

@[expose] public section

/-!
# Randomized balanced dispersion with more robots than nodes

[Molla2019Randomness] §2 pp. 6–7 and §3 pp. 7–8 give anonymous robots on connected undirected
port graphs, local communication subrounds, private coins, and synchronous movement. The engine
hides inactive robots from communication. They still occupy their nodes. The memory allowance
charges the state and data types, stored light values and the coin block, and determines accessible
ports through the oblivious adversary. The same charge holds over every admitted placement.

| Source | Lean name | Status |
|---|---|---|
| §8 pp. 15–17, balance at cap ⌈k/n⌉ | `assemble_more_agents`, `balancedAt_iff_balancedDisperses` | DEFINED / PROVED |
| §8 pp. 16–17, rooted terminating sketch | `rootedUpper` | STATED ONLY |
| §8 p. 17, arbitrary-start sketch | `persistentUpper` | STATED ONLY (memory and almost-sure stabilization) |
| Thm. 7 pp. 17–18, hidden accessible port | `hidden_port_balanced`, `rooted_memory_lower` | PROVED (rooted class with Δ⌈k/n⌉ < k) |
| Hub #807, two nodes and three robots | `pathTwo_admits`, `election_solves`, `election_stable`, `stay_fails` | PROVED |

The cover-time bound with high probability and the auxiliary rooted time and memory bounds remain
text only. Memory optimality (gap), published time optimality (unknown) and the three open records
remain survey text. The deterministic open record concerns robots with identifiers.

The hidden-port argument traps the robots on at most Δ nodes. For balanced dispersion this forces
failure when those nodes have total capacity less than the team size. The claim uses a rooted
class with Δ⌈k/n⌉ < k, and the unrestricted graph reading remains text only.
-/

noncomputable section

namespace MobilityMatters.Survey.Dispersion.RandomizedBalanced

open MeasureTheory
open MobilityMatters.Formalization
open MobilityMatters.Common
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Randomized
open RandomizedModel

/-- A connected port graph and the placement of its robots. -/
structure BalancedWorld where
  world : World
  start : Fin world.k → Fin world.n

def BalancedWorld.Admitted (w : BalancedWorld) : Prop :=
  PortConnected w.world.G ∧ 1 ≤ w.world.n ∧ w.world.n < w.world.k

def Rooted (w : BalancedWorld) : Prop := ∀ a, w.start a = w.world.root

def rootedWorld (w : World) : BalancedWorld := ⟨w, fun _ => w.root⟩

/-- Storage at all times and subrounds, over every admitted placement and access adversary. -/
def Storage (p : GraphRandomizedSubroundProgram) (mem : World → ℕ) : Prop :=
  ∀ w : BalancedWorld, w.Admitted → ∀ acc : Access (Fin w.world.k) w.world.n w.world.D,
    AccessOk w.world.G acc (mem w.world) → ∀ (ω : Bits (Fin w.world.k)) (t j : ℕ) (a : Fin w.world.k),
      recordSize p (phase p (trajFrom p w.world.G acc ω (startAt p w.start) t)
        (stream ω t) j a).2 ≤ mem w.world

structure ChargedProgram where
  prog : GraphRandomizedSubroundProgram
  mem : World → ℕ
  r : ℕ
  coinCharged : CoinCharged prog r
  countCharged : CountCharged prog
  storage : Storage prog mem
  block_le : ∀ w : BalancedWorld, w.Admitted → r ≤ mem w.world

structure Algo where
  charged : ChargedProgram
  terminating : Bool

private theorem storage_of_light (p : GraphRandomizedSubroundProgram) (c : ℕ)
    (htalk : ∀ D j s (x : p.base.Mem D) o bits, lightSize p x ≤ c →
      lightSize p (p.talk D j s x o bits).2 ≤ c)
    (hmove : ∀ D s (v : p.base.View D) bits, lightSize p v.own ≤ c →
      lightSize p (p.move D s v bits).2.1 ≤ c)
    (hinit : ∀ D, lightSize p (p.base.initLight D) ≤ c) :
    Storage p (fun _ => Nat.clog 2 p.base.states + Nat.clog 2 p.base.dataStates + c) := by
  intro w _ acc _ ω t j a
  have h := phase_inv p (fun x => lightSize p x ≤ c) (htalk w.world.D) _
    (trajFrom_inv p (fun x => lightSize p x ≤ c) (htalk w.world.D) (hmove w.world.D)
      w.world.G acc ω (startAt p w.start) (fun _ => hinit _) t) (stream ω t) j a
  exact Nat.add_le_add_left h _

/-- Every node has at most ⌈k/n⌉ robots, including terminated robots. -/
def BalancedAt {p : GraphRandomizedSubroundProgram} {n D k : ℕ} (c : Conf p (Fin k) n D) : Prop :=
  ∀ v, (Finset.univ.filter fun a => (c a).node = v).card ≤ (k + n - 1) / n

theorem balancedAt_iff_balancedDisperses {p : GraphRandomizedSubroundProgram} {n D k : ℕ}
    (run : ℕ → Conf p (Fin k) n D) (t : ℕ) :
    BalancedAt (run t) ↔ BalancedDisperses (fun s a => (run s a).node) n t := by
  rw [balancedDisperses_iff_card]
  have h : ceilDiv k n = (k + n - 1) / n := by by_cases hn : n = 0 <;> simp [ceilDiv, hn]
  rw [h]
  rfl

def run (p : GraphRandomizedSubroundProgram) (w : BalancedWorld)
    (acc : Access (Fin w.world.k) w.world.n w.world.D) (ω : Bits (Fin w.world.k)) :
    ℕ → Conf p (Fin w.world.k) w.world.n w.world.D :=
  trajFrom p w.world.G acc ω (startAt p w.start)

theorem run_rooted (p : GraphRandomizedSubroundProgram) (w : BalancedWorld) (h : Rooted w)
    (acc : Access (Fin w.world.k) w.world.n w.world.D) (ω : Bits (Fin w.world.k)) :
    run p w acc ω = traj p w.world.G acc w.world.root ω := by
  unfold run
  rw [show w.start = fun _ => w.world.root from funext h, trajFrom_rooted]

def SucceedsBalancedBy (p : GraphRandomizedSubroundProgram) (w : BalancedWorld)
    (acc : Access (Fin w.world.k) w.world.n w.world.D) (ω : Bits (Fin w.world.k)) (T : ℕ) : Prop :=
  (∀ a, (run p w acc ω T a).active = false) ∧ BalancedAt (run p w acc ω T) ∧
    ∀ t < T, ¬ Stalls p (run p w acc ω t) (stream ω t)

def Stable (p : GraphRandomizedSubroundProgram) (w : BalancedWorld)
    (acc : Access (Fin w.world.k) w.world.n w.world.D) (ω : Bits (Fin w.world.k)) : Prop :=
  (∀ t, ¬ Stalls p (run p w acc ω t) (stream ω t)) ∧
    ∃ T, ∀ t ≥ T, BalancedAt (run p w acc ω t)

def StableAS (p : ChargedProgram) (w : BalancedWorld) : Prop :=
  ∀ acc : Access (Fin w.world.k) w.world.n w.world.D, AccessOk w.world.G acc (p.mem w.world) →
    bitLaw (Fin w.world.k) {ω | ¬ Stable p.prog w acc ω} = 0

def Solves (alg : Algo) (w : BalancedWorld) : Prop :=
  if alg.terminating then
    ∀ acc : Access (Fin w.world.k) w.world.n w.world.D,
      AccessOk w.world.G acc (alg.charged.mem w.world) →
      bitLaw (Fin w.world.k) {ω | ¬ ∃ T, SucceedsBalancedBy alg.charged.prog w acc ω T} = 0
  else StableAS alg.charged w

def AsBy (p : ChargedProgram) (w : BalancedWorld) (T : ℕ) : Prop :=
  ∀ acc : Access (Fin w.world.k) w.world.n w.world.D, AccessOk w.world.G acc (p.mem w.world) →
    bitLaw (Fin w.world.k) {ω | ¬ ∃ t ≤ T, SucceedsBalancedBy p.prog w acc ω t} = 0

def assemble_more_agents : Model where
  assumptions := [("algorithm", "randomized"), ("communication", "local"), ("count", "any"),
    ("direction", "undirected"), ("dynamics", "static"), ("faults", "none"),
    ("ids", "anonymous"), ("timing", "sync")]
  World := BalancedWorld
  Algo := Algo
  goal := Solves
  Solves := Solves
  team w := w.world.k
  size w := w.world.n
  edges w := edgesOf w.world
  degree w := maxDeg w.world
  agents _ := 0
  colours _ := 1
  bits alg w := alg.charged.mem w.world
  time alg w := if alg.terminating then sInf {T | AsBy alg.charged w T} else 0
  admits _ w := w.Admitted
  timeBounded alg w := alg.terminating = true ∧ ∃ T, AsBy alg.charged w T
  teamAt _ w := w.world.k
  diameter w := diam w.world

theorem timeBounded_terminating {alg : Algo} {w : BalancedWorld}
    (h : assemble_more_agents.timeBounded alg w) : alg.terminating = true := h.1

/-- §8 pp. 16–17, the rooted terminating sketch. The time bound pins the mode. -/
def rootedUpper : Prop :=
  ClaimTOn assemble_more_agents Rooted .finite .finite (.bigO assemble_more_agents.degree)
    (.bigO fun w => assemble_more_agents.edges w + assemble_more_agents.team w)

/-- §8 p. 17, the persistent-balance and memory part. Cover-time w.h.p. time half TEXT ONLY. -/
def persistentUpper : Prop :=
  ∀ κ : ℕ, 1 ≤ κ → ∃ alg : Algo, alg.terminating = false ∧ ∃ C : ℕ,
    ∀ w : BalancedWorld, w.Admitted → w.world.k ≤ maxDeg w.world ^ κ * w.world.n →
      assemble_more_agents.Solves alg w ∧ alg.charged.mem w.world ≤ C * Nat.log2 (maxDeg w.world) + C

private theorem stable_of_succeeds {p : GraphRandomizedSubroundProgram} {w : BalancedWorld}
    {acc : Access (Fin w.world.k) w.world.n w.world.D} {ω : Bits (Fin w.world.k)} {T : ℕ}
    (h : SucceedsBalancedBy p w acc ω T) : Stable p w acc ω := by
  have hf : ∀ s, run p w acc ω (T + s) = run p w acc ω T := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih =>
      funext a
      change step p w.world.G acc ω (T + s) (run p w acc ω (T + s)) a = run p w acc ω T a
      rw [step_inactive p _ _ _ _ _ _ (by rw [ih]; exact h.1 a), ih]
  have hf' : ∀ t ≥ T, run p w acc ω t = run p w acc ω T := by
    intro t ht
    simpa only [Nat.add_sub_of_le ht] using hf (t - T)
  refine ⟨fun t hs => ?_, ⟨T, fun t ht => by rw [hf' t ht]; exact h.2.1⟩⟩
  by_cases ht : t < T
  · exact h.2.2 t ht hs
  · apply hs
    exact ⟨0, fun a ha => by rw [hf' t (by omega), h.1 a] at ha; cases ha⟩

private theorem not_solves_of_never_balanced {alg : Algo} {w : BalancedWorld}
    {acc : Access (Fin w.world.k) w.world.n w.world.D}
    (ha : AccessOk w.world.G acc (alg.charged.mem w.world))
    (h : ∀ ω T, ¬ BalancedAt (run alg.charged.prog w acc ω T)) :
    ¬ assemble_more_agents.Solves alg w := by
  intro hs
  change Solves alg w at hs
  unfold Solves at hs
  split at hs
  · have hn := hs acc ha
    have he : {ω | ¬ ∃ T, SucceedsBalancedBy alg.charged.prog w acc ω T} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact fun ⟨T, hT⟩ => h ω T hT.2.1
    rw [he, measure_univ] at hn
    exact one_ne_zero hn
  · have hn := hs acc ha
    have he : {ω | ¬ Stable alg.charged.prog w acc ω} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact fun ⟨_, T, hT⟩ => h ω T (hT T le_rfl)
    rw [he, measure_univ] at hn
    exact one_ne_zero hn

/-! ## The hidden-port lower bound -/

/-- The rooted instances on which the capacity of Δ occupied nodes falls short. -/
def MemoryLowerClass (w : BalancedWorld) : Prop :=
  Rooted w ∧ maxDeg w.world * ceilDiv w.world.k w.world.n < w.world.k

/-- If the prefix adversary hides the cut port, the root and its accessible leaves have
insufficient capacity to balance the robots. -/
theorem hidden_port_balanced (b L n k : ℕ) (hL : 1 ≤ L) (hn : L + 2 ≤ n)
    (hb : 2 ^ b < L + 1) (hk : (L + 1) * ceilDiv k n < k)
    (p : GraphRandomizedSubroundProgram) (ω : Bits (Fin k)) (T : ℕ) :
    ¬ BalancedAt (traj p (spider L n hL hn) (prefixAccess (spider L n hL hn) b)
      ⟨0, by omega⟩ ω T) := by
  intro hbal
  let G := spider L n hL hn
  let c := traj p G (prefixAccess G b) ⟨0, by omega⟩ ω T
  let V := Finset.univ.filter (fun v : Fin n => v.val ≤ 2 ^ b)
  have hclosed : ∀ (t : ℕ) (a : Fin k) (v : Fin n) (q : Fin (L + 1)),
      v.val ≤ 2 ^ b → q ∈ prefixAccess G b t a v → (G.nbr v q).val ≤ 2 ^ b := by
    intro t a v q hv hq
    simp only [prefixAccess, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    change spiderNbrVal L n v.val q.val ≤ 2 ^ b
    change q.val < min (spiderDeg L n v.val) (2 ^ b) at hq
    unfold spiderNbrVal
    unfold spiderDeg at hq
    split_ifs at hq ⊢ <;> omega
  have hC := traj_closed p G (prefixAccess G b) ⟨0, by omega⟩ ω
    {v | v.val ≤ 2 ^ b} (by show 0 ≤ (2 : ℕ) ^ b; exact Nat.zero_le _) hclosed T
  have hmaps : (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)).MapsTo
      (fun a => (c a).node) (V : Set (Fin n)) := by
    intro a _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC a⟩
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  have hcap : ceilDiv k n = (k + n - 1) / n := by
    rw [ceilDiv, ite_eq_right (by omega)]
  have hcard : V.card ≤ 2 ^ b + 1 := by
    let f : V → Fin (2 ^ b + 1) := fun v =>
      ⟨v.val.val, Nat.lt_succ_of_le (Finset.mem_filter.mp v.property).2⟩
    have hf : Function.Injective f :=
      fun _ _ he => Subtype.ext (Fin.ext (congrArg (fun q : Fin (2 ^ b + 1) => q.val) he))
    simpa using Fintype.card_le_of_injective f hf
  simp only [Finset.card_univ, Fintype.card_fin] at hsum
  have hc : ∀ v, (Finset.univ.filter fun a => (c a).node = v).card ≤ ceilDiv k n :=
    fun v => by rw [hcap]; exact hbal v
  have hle : ∑ v ∈ V, (Finset.univ.filter fun a => (c a).node = v).card ≤
      ∑ _v ∈ V, ceilDiv k n := Finset.sum_le_sum fun v _ => hc v
  rw [← hsum, Finset.sum_const, nsmul_eq_mul] at hle
  have hV : V.card ≤ L + 1 := hcard.trans (by omega)
  exact (not_le_of_gt hk) (hle.trans (Nat.mul_le_mul_right _ hV))

/-- For each Δ ≥ 2 use 2Δ+2 nodes and one more robot, so that every node has capacity two. -/
def lowerWorld (L : ℕ) (hL : 1 ≤ L) : BalancedWorld :=
  rootedWorld (spiderWorld L (2 * (L + 1) + 2) (2 * (L + 1) + 3) hL (by omega))

theorem lowerWorld_admitted (L : ℕ) (hL : 1 ≤ L) : (lowerWorld L hL).Admitted :=
  show PortConnected (spider L (2 * (L + 1) + 2) hL (by omega)) ∧
    1 ≤ 2 * (L + 1) + 2 ∧ 2 * (L + 1) + 2 < 2 * (L + 1) + 3 from
    ⟨portConnected_of_reach _ _ (spider_reach L _ hL (by omega)), by omega, by omega⟩

theorem lowerWorld_degree (L : ℕ) (hL : 1 ≤ L) : maxDeg (lowerWorld L hL).world = L + 1 :=
  spiderWorld_maxDeg L _ _ hL _

theorem lowerWorld_class (L : ℕ) (hL : 1 ≤ L) : MemoryLowerClass (lowerWorld L hL) := by
  refine ⟨fun _ => rfl, ?_⟩
  rw [lowerWorld_degree]
  change (L + 1) * ceilDiv (2 * (L + 1) + 3) (2 * (L + 1) + 2) < 2 * (L + 1) + 3
  have hcap : ceilDiv (2 * (L + 1) + 3) (2 * (L + 1) + 2) = 2 := by
    rw [ceilDiv, ite_eq_right (by omega)]
    have he : 2 * (L + 1) + 3 + (2 * (L + 1) + 2) - 1 = 2 * (2 * (L + 1) + 2) := by omega
    rw [he, Nat.mul_div_cancel _ (by omega)]
  rw [hcap]
  omega

/-- [Molla2019Randomness] Thm. 7 on the approved rooted class, for both success modes. -/
theorem rooted_memory_lower :
    NeedsOmegaT assemble_more_agents assemble_more_agents.bits
      (fun w => Nat.log2 (assemble_more_agents.degree w)) MemoryLowerClass := by
  intro alg hsol
  refine ⟨1, by decide, fun N => ?_⟩
  let L := 2 ^ (N + 1) - 1
  have hL : 1 ≤ L := by
    dsimp [L]
    rw [pow_succ]
    have h : 1 ≤ 2 ^ N := Nat.one_le_two_pow
    omega
  let w := lowerWorld L hL
  have had : w.Admitted := lowerWorld_admitted L hL
  have hc := lowerWorld_class L hL
  have hd : maxDeg w.world = L + 1 := lowerWorld_degree L hL
  have he : L + 1 = 2 ^ (N + 1) := by
    have h : 1 ≤ 2 ^ (N + 1) := Nat.one_le_two_pow
    dsimp [L]
    omega
  have hg : N ≤ Nat.log2 (maxDeg w.world) := (Nat.le_log2 (by omega)).mpr (by
    rw [hd, he, pow_succ]
    omega)
  have hbits : Nat.log2 (maxDeg w.world) ≤ alg.charged.mem w.world := by
    by_contra hn
    have hpow := (Nat.le_log2 (by omega : maxDeg w.world ≠ 0)).mp (by
      omega : alg.charged.mem w.world + 1 ≤ Nat.log2 (maxDeg w.world))
    rw [pow_succ, hd] at hpow
    have hpositive : 1 ≤ 2 ^ alg.charged.mem w.world := Nat.one_le_two_pow
    have hb : 2 ^ alg.charged.mem w.world < L + 1 := by omega
    apply not_solves_of_never_balanced (prefixAccess_ok w.world.G (alg.charged.mem w.world)) _
      (hsol w had hc)
    intro ω T
    rw [run_rooted alg.charged.prog w hc.1]
    have hcap := hc.2
    rw [hd] at hcap
    exact hidden_port_balanced _ L _ _ hL (by change L + 2 ≤ 2 * (L + 1) + 2; omega) hb hcap _ ω T
  refine ⟨w, had, hc, hg, ?_⟩
  change Nat.log2 (maxDeg w.world) ≤ 1 * alg.charged.mem w.world + 1
  omega

/-! ## A rooted three-robot election -/

def pathTwoThree : BalancedWorld := rootedWorld { pathTwoWorld with k := 3 }

theorem pathTwo_admits (alg : Algo) : assemble_more_agents.admits alg pathTwoThree :=
  ⟨pathTwo_connected, by decide, by decide⟩

theorem pathTwo_rooted : Rooted pathTwoThree := fun _ => rfl

def coinLight (D : ℕ) (b : Bool) : GraphAgentMem 2 D Unit :=
  setData (lle2Base.initLight D) (bitData b)

private theorem coinLight_eq {D : ℕ} {b b' : Bool} : coinLight D b = coinLight D b' ↔ b = b' := by
  cases b <;> cases b' <;> simp [coinLight, setData, lle2Base]

open Classical in
def electionTalk (D j : ℕ) (s : Fin 5) (x : GraphAgentMem 2 D Unit)
    (o : Multiset (GraphAgentMem 2 D Unit)) (bits : ℕ → Bool) : Fin 5 × GraphAgentMem 2 D Unit :=
  if s.val = 0 then (1, coinLight D (bits j))
  else if s.val = 1 then
    if @capCount _ (fun a b => instDecidableEqAgentLight a b) o x = 2 then (1, coinLight D (bits j))
    else (if @capCount _ (fun a b => instDecidableEqAgentLight a b) o x = 1 then 3 else 2, x)
  else (s, x)

/-- The minority stays. Both robots with the majority coin move, then terminate. -/
def election : GraphRandomizedSubroundProgram where
  base := lle2Base
  talk := electionTalk
  done := fun _ s => decide (2 ≤ s.val)
  move := lle2Move

theorem election_storage :
    Storage election (fun _ => Nat.clog 2 5 + Nat.clog 2 2) := by
  apply storage_of_light election 0
  · intro D j s x o bits hx
    have hc : ∀ b, lightSize election (coinLight D b) ≤ 0 := fun _ => by
      show portSize none + labelSize none + regSize false () ≤ 0
      simp [portSize, labelSize, regSize_false]
    change lightSize election (electionTalk D j s x o bits).2 ≤ 0
    unfold electionTalk
    split_ifs <;> first | exact hx | exact hc _
  · intro D s v bits hv
    change lightSize election (lle2Move D s v bits).2.1 ≤ 0
    unfold lle2Move
    split_ifs <;> exact hv
  · intro D
    show portSize none + labelSize none + regSize false () ≤ 0
    simp [portSize, labelSize, regSize_false]

def electionCharged : ChargedProgram where
  prog := election
  mem := fun _ => Nat.clog 2 5 + Nat.clog 2 2
  r := 1
  coinCharged := by
    refine ⟨?_, fun _ _ _ _ _ _ => rfl⟩
    intro D j j' s x o bits bits' h
    have hc := h ⟨0, Nat.one_pos⟩
    simp only [one_mul, add_zero] at hc
    change electionTalk D j s x o bits = electionTalk D j' s x o bits'
    unfold electionTalk
    rw [hc]
  countCharged := by
    refine ⟨?_, fun _ _ _ _ _ _ _ => rfl⟩
    intro D j s x o o' hbits ho
    change Fin 5 at s
    change GraphAgentMem 2 D Unit at x
    change Multiset (GraphAgentMem 2 D Unit) at o o'
    change electionTalk D j s x o hbits = electionTalk D j s x o' hbits
    have hc := ho x
    let eqLight : DecidableEq (GraphAgentMem 2 D Unit) :=
      @instDecidableEqAgentLight _ _ _ _ _ _ _ (Classical.decEq Unit)
    change @capCount _ eqLight o x = @capCount _ eqLight o' x at hc
    have he : eqLight = (fun a b => instDecidableEqAgentLight a b) := Subsingleton.elim _ _
    rw [he] at hc
    unfold electionTalk
    erw [hc]
  storage := election_storage
  block_le := fun _ _ => by decide

def electionPhase (ω : Bits (Fin 3)) (j : ℕ) (a : Fin 3) : Fin 5 × GraphAgentMem 2 1 Unit :=
  phase election (start election (0 : Fin 2) : Conf election (Fin 3) 2 1) (stream ω 0) j a

def otherLights {M : Type} (x : Fin 3 → M) (a : Fin 3) : Multiset M :=
  {x (a + 1), x (a + 2)}

private theorem electionPhase_succ (ω : Bits (Fin 3)) (j : ℕ) (a : Fin 3) :
    electionPhase ω (j + 1) a =
      electionTalk 1 j (electionPhase ω j a).1 (electionPhase ω j a).2
        (otherLights (fun b => (electionPhase ω j b).2) a) (fun i => ω (0, a, i)) := by
  change electionTalk 1 j _ _ (activeCoLights (fun _ : Fin 3 => (0 : Fin 2))
    (fun _ => true) (fun b => (electionPhase ω j b).2) a) _ = _
  let x := fun b => (electionPhase ω j b).2
  have ht : (Finset.univ.filter (fun b : Fin 3 => b ≠ a)) = {a + 1, a + 2} := by
    fin_cases a <;> decide
  have he : a + 1 ≠ a + 2 := by fin_cases a <;> decide
  have hc : activeCoLights (fun _ : Fin 3 => (0 : Fin 2)) (fun _ => true) x a =
      otherLights x a := by
    simp [activeCoLights, otherLights, ht, he]
  rw [show (fun b => (electionPhase ω j b).2) = x from rfl, hc]
  rfl

def sameCount (coins : Fin 3 → Bool) (a : Fin 3) : ℕ :=
  (if coins (a + 1) = coins a then 1 else 0) + (if coins (a + 2) = coins a then 1 else 0)

open Classical in
private theorem capCount_coinLights (coins : Fin 3 → Bool) (a : Fin 3) :
    @capCount _ (fun a b => instDecidableEqAgentLight a b) (otherLights (fun b => coinLight 1 (coins b)) a) (coinLight 1 (coins a)) =
      sameCount coins a := by
  have h : ∀ x y z : Bool,
      @capCount _ (fun a b => instDecidableEqAgentLight a b) ({coinLight 1 y, coinLight 1 z} : Multiset (GraphAgentMem 2 1 Unit)) (coinLight 1 x) =
        (if y = x then 1 else 0) + (if z = x then 1 else 0) := by
    intro x y z
    cases x <;> cases y <;> cases z <;>
      simp [capCount, coinLight_eq]
  exact h (coins a) (coins (a + 1)) (coins (a + 2))

private theorem sameCount_shape (coins : Fin 3 → Bool) :
    ((∀ a, sameCount coins a = 2) ∧ coins 0 = coins 1) ∨
      ∃ m, ∀ a, sameCount coins a = if a = m then 0 else 1 := by
  let triple := fun (x y z : Bool) (a : Fin 3) => if a = 0 then x else if a = 1 then y else z
  have he : coins = triple (coins 0) (coins 1) (coins 2) := by
    funext a
    fin_cases a <;> rfl
  have h : ∀ x y z : Bool,
      ((∀ a, sameCount (triple x y z) a = 2) ∧ triple x y z 0 = triple x y z 1) ∨
        ∃ m, ∀ a, sameCount (triple x y z) a = if a = m then 0 else 1 := by decide
  rw [he]
  exact h _ _ _

def Decided (ω : Bits (Fin 3)) (j : ℕ) : Prop :=
  ∃ minority : Fin 3, ∀ a,
    (electionPhase ω j a).1 = if a = minority then (2 : Fin 5) else 3

def Published (ω : Bits (Fin 3)) (j : ℕ) : Prop :=
  ∀ a, electionPhase ω (j + 1) a = (1, coinLight 1 (ω (0, a, j)))

open Classical in
private theorem electionPhase_next (ω : Bits (Fin 3)) (j : ℕ) (h : Published ω j) :
    (Published ω (j + 1) ∧ ω (0, 0, j) = ω (0, 1, j)) ∨ Decided ω (j + 2) := by
  unfold Published at h ⊢
  let coins := fun a => ω (0, a, j)
  rcases sameCount_shape coins with ⟨hall, he⟩ | ⟨m, hm⟩
  · left
    refine ⟨fun a => ?_, he⟩
    rw [electionPhase_succ, h a]
    simp only [h, electionTalk, Fin.val_one, one_ne_zero, ite_false, ite_true]
    rw [capCount_coinLights coins a, hall a]
    rfl
  · right
    refine ⟨m, fun a => ?_⟩
    rw [electionPhase_succ, h a]
    simp only [h, electionTalk, Fin.val_one, one_ne_zero, ite_false, ite_true]
    rw [capCount_coinLights coins a, hm a]
    by_cases ha : a = m <;> simp [ha]

private theorem electionPhase_shape (ω : Bits (Fin 3)) (j : ℕ) :
    Published ω j ∨ Decided ω (j + 1) := by
  induction j with
  | zero =>
    left
    intro a
    rw [electionPhase_succ]
    rfl
  | succ j ih =>
    rcases ih with hp | ⟨m, hm⟩
    · exact (electionPhase_next ω j hp).imp And.left id
    · right
      refine ⟨m, fun a => ?_⟩
      rw [electionPhase_succ]
      have hs := hm a
      by_cases ha : a = m <;> simp [ha] at hs ⊢ <;> simp [electionTalk, hs]

private theorem election_done (ω : Bits (Fin 3)) (hex : ∃ j, ω (0, 0, j) ≠ ω (0, 1, j)) :
    ∃ j, PhaseDone election (start election (0 : Fin 2) : Conf election (Fin 3) 2 1)
      (stream ω 0) j := by
  have hd : ∀ j, Decided ω j → PhaseDone election
      (start election (0 : Fin 2) : Conf election (Fin 3) 2 1) (stream ω 0) j := by
    rintro j ⟨m, hm⟩ a _
    change decide (2 ≤ (electionPhase ω j a).1.val) = true
    rw [hm]
    split <;> decide
  obtain ⟨j, hj⟩ := hex
  rcases electionPhase_shape ω j with hp | h
  · exact ⟨j + 2, hd _ ((electionPhase_next ω j hp).resolve_left (fun h => hj h.2))⟩
  · exact ⟨j + 1, hd _ h⟩

private theorem decided_of_done (ω : Bits (Fin 3)) (j : ℕ)
    (h : PhaseDone election (start election (0 : Fin 2) : Conf election (Fin 3) 2 1)
      (stream ω 0) j) : Decided ω j := by
  cases j with
  | zero => exact Bool.noConfusion (h 0 rfl)
  | succ j =>
    refine (electionPhase_shape ω j).resolve_left (fun hp => ?_)
    have h0 := h 0 rfl
    change decide (2 ≤ (electionPhase ω (j + 1) 0).1.val) = true at h0
    unfold Published at hp
    rw [hp] at h0
    exact Bool.noConfusion h0

private theorem majority_balanced (p : GraphRandomizedSubroundProgram) {D : ℕ}
    (c : Conf p (Fin 3) 2 D) (m : Fin 3)
    (h : ∀ a, (c a).node = if a = m then (0 : Fin 2) else 1) : BalancedAt c := by
  intro v
  simp only [h]
  fin_cases m <;> fin_cases v <;> decide

private theorem election_succeeds {b : ℕ} (acc : Access (Fin 3) 2 1) (ha : AccessOk pathTwo acc b)
    (ω : Bits (Fin 3)) (hω : ∃ j, ω (0, 0, j) ≠ ω (0, 1, j)) :
    SucceedsBalancedBy election pathTwoThree acc ω 2 := by
  let c0 : Conf election (Fin 3) 2 1 := start election 0
  let c := traj election pathTwo acc 0 ω
  have hd := election_done ω hω
  obtain ⟨m, hm⟩ := decided_of_done ω _ (firstDone_spec election c0 _ hd)
  have hmove : ∀ a, (c 1 a).node = (if a = m then (0 : Fin 2) else 1) ∧
      (c 1 a).active = decide (a ≠ m) ∧ (a ≠ m → (c 1 a).state.val = 4) := by
    intro a
    have hs := hm a
    have hp : portOf (acc 0 a 0) (0 : Fin 1) = some 0 := by
      rw [pathTwo_access ha]
      exact portOf_validPorts pathTwo 0 _ (by decide)
    have he : moveRobot election pathTwo acc ω 0 c0
        (electionPhase ω (firstDone election c0 (stream ω 0) hd)) a =
        applyOut pathTwo (acc 0 a 0) (c0 a)
          (lle2Move 1 (electionPhase ω (firstDone election c0 (stream ω 0) hd) a).1
            (view election (acc 0 a 0) c0
              (electionPhase ω (firstDone election c0 (stream ω 0) hd)) a) (stream ω 0 a)) := rfl
    have hstep : c 1 a = moveRobot election pathTwo acc ω 0 c0
        (electionPhase ω (firstDone election c0 (stream ω 0) hd)) a :=
      congrFun (step_of_done election pathTwo acc ω 0 c0 hd) a
    rw [hstep, he, hs]
    by_cases ham : a = m <;>
      simp [ham, lle2Move, applyOut, applyAct, hp, c0, start, pathTwo]
  have hd1 : PhaseDone election (c 1) (stream ω 1) 0 := by
    intro a hactive
    have ham : a ≠ m := of_decide_eq_true ((hmove a).2.1.symm.trans hactive)
    change decide (2 ≤ (c 1 a).state.val) = true
    rw [(hmove a).2.2 ham]
    decide
  have hround2 : ∀ a, (c 2 a).active = false ∧ (c 2 a).node = (c 1 a).node := by
    intro a
    change (step election pathTwo acc ω 1 (c 1) a).active = false ∧
      (step election pathTwo acc ω 1 (c 1) a).node = _
    by_cases ham : a = m
    · have hdead : (c 1 a).active = false := by simpa [ham] using (hmove a).2.1
      rw [step_inactive election _ _ _ _ _ _ hdead]
      exact ⟨hdead, rfl⟩
    · have hactive : (c 1 a).active = true := by simpa [ham] using (hmove a).2.1
      rw [step_of_done election pathTwo acc ω 1 (c 1) ⟨0, hd1⟩,
        firstDone_eq_zero election (c 1) _ _ hd1]
      simp only [moveRobot, hactive, ite_true]
      let v := view election (acc 1 a (c 1 a).node) (c 1) (phase election (c 1) (stream ω 1) 0) a
      change (applyOut pathTwo _ _ (lle2Move 1 (c 1 a).state v (stream ω 1 a))).active = false ∧
        (applyOut pathTwo _ _ (lle2Move 1 (c 1 a).state v (stream ω 1 a))).node = _
      simp [lle2Move, (hmove a).2.2 ham, applyOut, applyAct]
  unfold SucceedsBalancedBy
  rw [run_rooted election pathTwoThree pathTwo_rooted acc ω]
  refine ⟨fun a => (hround2 a).1, majority_balanced election (c 2) m ?_, ?_⟩
  · intro a
    exact (hround2 a).2.trans (hmove a).1
  · intro t ht hst
    interval_cases t
    · exact hst hd
    · exact hst ⟨0, hd1⟩

/-- Restrict the three-robot law to the first two coin streams. -/
private theorem three_sameCoins_null :
    bitLaw (Fin 3) {ω | ∀ j, ω (0, 0, j) = ω (0, 1, j)} = 0 := by
  let incl : ℕ × Fin 2 × ℕ → ℕ × Fin 3 × ℕ :=
    fun x => (x.1, ⟨x.2.1.val, by omega⟩, x.2.2)
  let restrict : Bits (Fin 3) → Bits (Fin 2) := fun ω x => ω (incl x)
  have hi : Function.Injective incl := by
    intro x y h
    have h' : x.1 = y.1 ∧
        (⟨x.2.1.val, by omega⟩ : Fin 3) = ⟨y.2.1.val, by omega⟩ ∧ x.2.2 = y.2.2 := by
      simpa only [incl, Prod.mk.injEq] using h
    exact Prod.ext h'.1 (Prod.ext (Fin.ext (congrArg (fun a : Fin 3 => a.val) h'.2.1)) h'.2.2)
  have hmap : (bitLaw (Fin 3)).map restrict = bitLaw (Fin 2) :=
    Measure.map_infinitePi_infinitePi_of_inj hi
  have hm : Measurable restrict := Measurable.of_eval fun i => measurable_pi_apply (incl i)
  let S : Set (Bits (Fin 2)) := {ω | ∀ j, ω (0, 0, j) = ω (0, 1, j)}
  have hS : MeasurableSet S := by
    have he : S = ⋂ j : ℕ, {ω | ω (0, 0, j) = ω (0, 1, j)} := by ext ω; simp [S]
    rw [he]
    exact MeasurableSet.iInter fun _ => measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _)
  have hz : bitLaw (Fin 2) S = 0 := sameCoins_null
  rw [← hmap, Measure.map_apply hm hS] at hz
  exact hz

theorem election_asBy : AsBy electionCharged pathTwoThree 2 := by
  intro acc ha
  apply measure_mono_null _ three_sameCoins_null
  intro ω hω j
  by_contra hj
  exact hω ⟨2, le_rfl, election_succeeds acc ha ω ⟨j, hj⟩⟩

theorem election_solves : assemble_more_agents.Solves ⟨electionCharged, true⟩ pathTwoThree := by
  change Solves ⟨electionCharged, true⟩ pathTwoThree
  simp only [Solves, ite_true]
  intro acc ha
  apply measure_mono_null _ (election_asBy acc ha)
  intro ω hω ⟨t, _, ht⟩
  exact hω ⟨t, ht⟩

theorem election_stable : assemble_more_agents.Solves ⟨electionCharged, false⟩ pathTwoThree := by
  change StableAS electionCharged pathTwoThree
  intro acc ha
  apply measure_mono_null _ three_sameCoins_null
  intro ω hω j
  by_contra hj
  exact hω (stable_of_succeeds (election_succeeds acc ha ω ⟨j, hj⟩))

theorem election_time :
    assemble_more_agents.timeBounded ⟨electionCharged, true⟩ pathTwoThree ∧
      assemble_more_agents.time ⟨electionCharged, true⟩ pathTwoThree ≤ 2 :=
  ⟨⟨rfl, 2, election_asBy⟩, Nat.sInf_le election_asBy⟩

/-- A zero-bit program that leaves all robots at their starting nodes. -/
def stayCharged : ChargedProgram where
  prog := stayProg
  mem := fun _ => 0
  r := 0
  coinCharged := stay_coinCharged
  countCharged := stay_countCharged
  storage := by
    apply storage_of_light stayProg 0
    · intro D j s x o bits hx
      exact hx
    · intro D s v bits hv
      exact hv
    · intro D
      show portSize none + labelSize none + regSize false () ≤ 0
      simp [portSize, labelSize, regSize_false]
  block_le := fun _ _ => le_rfl

theorem stay_fails (acc : Access (Fin 3) 2 1) (ω : Bits (Fin 3)) (T : ℕ) :
    ¬ BalancedAt (run stayProg pathTwoThree acc ω T) := by
  rw [run_rooted stayProg pathTwoThree pathTwo_rooted acc ω]
  have hn : ∀ t a, (traj stayProg pathTwo acc 0 ω t a).node = 0 := by
    intro t
    induction t with
    | zero => intro a; rfl
    | succ t ih =>
      intro a
      rw [traj_succ, step_node_noLeave stayProg pathTwo acc ω t _ a (fun _ _ _ _ _ h => by cases h)]
      exact ih a
  intro h
  change BalancedAt (traj stayProg pathTwo acc 0 ω T) at h
  have h0 := h 0
  simp [hn] at h0

theorem stay_not_solves (terminating : Bool) :
    ¬ assemble_more_agents.Solves ⟨stayCharged, terminating⟩ pathTwoThree :=
  not_solves_of_never_balanced (prefixAccess_ok pathTwo 0) (stay_fails _)

end MobilityMatters.Survey.Dispersion.RandomizedBalanced
