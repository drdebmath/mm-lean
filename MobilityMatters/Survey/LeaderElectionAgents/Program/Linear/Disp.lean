module

public import MobilityMatters.Techniques.LinearDispersion.SyncLinearSettle
public import MobilityMatters.Survey.LeaderElectionAgents.Program.Linear.Defs
public import MobilityMatters.Survey.LeaderElectionAgents.Program.Linear.Home

@[expose] public section

/-!
# The run of the election program: steps of 8 rounds, dispersion, clock (hub task 445)

`LRun` is a synchronous run of `rule` (`Defs.lean`) with `k = n` agents on a port-labelled graph
without loops, from an arbitrary start.  Here eight rounds are put together to one step: every agent
goes out by the ports of `plan`, looks and computes, and is back home (`LRun.toMRun`, a run of steps
`MRun`).  The rounds `8 τ` are a run of `slRule` on the same graph with labels up to `n + n²`
(`LRun.toRun`), so the homes are different and fixed from step `6752 n + 6752` on, and the register
of `slRule` has `O(log n)` bits.

The awake agents have one common clock.  The largest label heard, `mx`, grows and is a label.  The agent
with the largest label is awake up to the end of the first block `J` with `n < 2 ^ J`.
**Our own algorithm, not the printed one of either source.**

| source | Lean name | status |
|---|---|---|
| port graph on numbers; run by rounds; run by steps | `PG`, `LRun`, `MRun` | DEFINED |
| one round of the way out, of the way back | `outStep_spec`, `backStep_spec` | PROVED |
| the look keeps the ports, the degree and the register of `slRule` | `lookStep_keep` | PROVED |
| **eight rounds are one step**, and all are home again | `LRun.block`, `LRun.toMRun` | PROVED |
| the flag of a round is the flag of a step | `LRun.lead_eq` | PROVED |
| **the rounds `8 τ` are a run of `slRule`** | `LRun.toRun` | PROVED |
| the homes are different and fixed ([Kshemkalyani2025Almost] Thm 8.1, our completion) | `LRun.homes` | PROVED |
| the register of `slRule` | `LRun.dr_size` | PROVED |
| the clock; the beginning of a block | `nxt`, `clockAt`, `tb`, `clockAt_tb` | DEFINED, PROVED |
| the largest label heard: grows, is shared, is at most the largest label | `MRun.mx_mono`, `MRun.mx_share`, `MRun.mx_le` | PROVED |
| **one common clock** | `MRun.clk` | PROVED |
| who meets an awake agent is awake | `MRun.awk` | PROVED |
| the agent with the largest label is awake up to block `J` | `MRun.big_awake` | PROVED |
-/

namespace MobilityMatters.Survey.LeaderElectionAgents.Linear

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Dispersion
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.SyncLinearDesign

attribute [local irreducible] core encode

/-! ## Graphs and runs -/

/-- **A port-labelled graph on numbers**: simple, without loops, connected; a missing port leads
nowhere. -/
structure PG (n : ℕ) where
  deg : Fin n → ℕ
  nb : Fin n → ℕ → Fin n
  rv : Fin n → ℕ → ℕ
  nb_out : ∀ v p, deg v ≤ p → nb v p = v
  nb_inj : ∀ v p q, p < deg v → q < deg v → nb v p = nb v q → p = q
  rv_lt : ∀ v p, p < deg v → rv v p < deg (nb v p)
  nb_rv : ∀ v p, p < deg v → nb (nb v p) (rv v p) = v
  loop : ∀ v p, p < deg v → nb v p ≠ v
  conn : ∀ u v, Relation.ReflTransGen (fun a b => ∃ p, p < deg a ∧ nb a p = b) u v

/-- The node one gets to. -/
def PG.mv {n : ℕ} (G : PG n) (v : Fin n) : Option ℕ → Fin n
  | some p => G.nb v p
  | none => v

/-- A node has at most `n` ports. -/
theorem PG.deg_le {n : ℕ} (G : PG n) (v : Fin n) : G.deg v ≤ n := by
  have h := Fintype.card_le_of_injective (fun p : Fin (G.deg v) => G.nb v p.val)
    fun p q h => Fin.ext (G.nb_inj v p q p.isLt q.isLt h)
  simpa using h

/-- What the agent `i` sees: labels and records of the others at its node. -/
def obs {n k : ℕ} (lab : Fin k → ℕ) (pos : Fin k → Fin n) (rc : Fin k → St) (i : Fin k) :
    Multiset (ℕ × St) :=
  (Finset.univ.filter fun a => a ≠ i ∧ pos a = pos i).val.map fun a => (lab a, rc a)

theorem mem_obs {n k : ℕ} {lab : Fin k → ℕ} {pos : Fin k → Fin n} {rc : Fin k → St} {i : Fin k}
    {x : ℕ × St} : x ∈ obs lab pos rc i ↔ ∃ a, (a ≠ i ∧ pos a = pos i) ∧ (lab a, rc a) = x := by
  simp [obs]

/-- **A synchronous run of the rule.** -/
structure LRun (n k : ℕ) where
  G : PG n
  pos : ℕ → Fin k → Fin n
  rc : ℕ → Fin k → St
  lab : Fin k → ℕ
  hlab : Function.Injective lab
  hlabn : ∀ i, lab i < n + n ^ 2
  hkn : k = n
  hinit : ∀ i, rc 0 i = {}
  hpos : ∀ t i, pos (t + 1) i = G.mv (pos t i)
    (rule (G.deg (pos t i)) (G.rv (pos t i)) (lab i, rc t i) (obs lab (pos t) (rc t) i)).2
  hrc : ∀ t i, rc (t + 1) i =
    (rule (G.deg (pos t i)) (G.rv (pos t i)) (lab i, rc t i) (obs lab (pos t) (rc t) i)).1

/-- The excursion from the home `p` of the agent with record `o`: its end and the way back. -/
def exc {n : ℕ} (G : PG n) (lab : ℕ) (p : Fin n) (o : St) : Fin n × List ℕ :=
  walkOut G.deg G.nb G.rv p [] (plan lab { o with hd := G.deg p })

/-- The record at the end of the excursion; `d` is the new register of `slRule`. -/
def mid {n : ℕ} (G : PG n) (lab : ℕ) (p : Fin n) (d : ℕ) (o : St) : St :=
  { o with dr := d, hd := G.deg p, path := [], back := (exc G lab p o).2, r := 4 }

/-- **A run by steps**: homes `P`, records `S` at the beginning of the steps, registers `d`. -/
structure MRun (n k : ℕ) where
  G : PG n
  lab : Fin k → ℕ
  hlab : Function.Injective lab
  hlabn : ∀ i, lab i < n + n ^ 2
  hkn : k = n
  P : ℕ → Fin k → Fin n
  S : ℕ → Fin k → St
  d : ℕ → Fin k → ℕ
  hinit : ∀ i, S 0 i = {}
  hstep : ∀ τ i, S (τ + 1) i =
    { lookStep (lab i) (mid G (lab i) (P τ i) (d τ i) (S τ i))
        (obs lab (fun a => (exc G (lab a) (P τ a) (S τ a)).1)
          (fun a => mid G (lab a) (P τ a) (d τ a) (S τ a)) i) with back := [], r := 0 }

/-! ## One round of the ways -/

/-- One round of the way out goes on with the same excursion. -/
theorem outStep_spec {n : ℕ} (G : PG n) (v : Fin n) (o : St) :
    let y := outStep (G.deg v) (G.rv v) o
    walkOut G.deg G.nb G.rv (G.mv v y.2) y.1.back y.1.path =
        walkOut G.deg G.nb G.rv v o.back o.path ∧
      y.1.path.length ≤ o.path.length - 1 ∧
      y.1 = { o with path := y.1.path, back := y.1.back } := by
  obtain ⟨_, _, _, _, _, path, _, _, _, _, _, _, _, _, _, _, _⟩ := o
  cases path with
  | nil => exact ⟨rfl, le_rfl, rfl⟩
  | cons p ps =>
    by_cases h : p < G.deg v
    · simp [outStep, h, walkOut, PG.mv]
    · simp [outStep, h, walkOut, PG.mv]

/-- One round of the way back. -/
theorem backStep_spec {n : ℕ} (G : PG n) (v : Fin n) (o : St) :
    let y := backStep o
    walkBack G.nb (G.mv v y.2) y.1.back = walkBack G.nb v o.back ∧
      y.1.back.length ≤ o.back.length - 1 ∧ y.1 = { o with back := y.1.back } := by
  obtain ⟨_, _, _, _, _, _, back, _, _, _, _, _, _, _, _, _, _⟩ := o
  cases back with
  | nil => exact ⟨rfl, le_rfl, rfl⟩
  | cons p ps => simp [backStep, walkBack, PG.mv]

/-- The plan reads only some fields. -/
theorem plan_congr {lab : ℕ} (o : St) (x r : ℕ) (pa ba : List ℕ) :
    plan lab { o with dr := x, r := r, path := pa, back := ba } = plan lab o := by
  unfold plan
  dsimp only
  split_ifs
  · rfl
  · split <;> rfl

theorem plan_length (lab : ℕ) (o : St) : (plan lab o).length ≤ 3 := by
  unfold plan
  split_ifs
  · simp
  · split <;> try simp
    · split_ifs <;> simp
    · split_ifs
      · rename_i job _ _
        rcases job with _ | _ | _ | _ | _ <;> simp only [jobPlan] <;> (try split_ifs) <;> simp
      · simp

theorem tick_keep (o : St) : (tick o).back = o.back ∧ (tick o).path = o.path ∧ (tick o).dr = o.dr ∧
    (tick o).hd = o.hd ∧ (tick o).mx = o.mx ∧ (tick o).lead = o.lead := by
  unfold tick
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem act_keep (lab : ℕ) (o : St) (co : Multiset (ℕ × St)) :
    (act lab o co).back = o.back ∧ (act lab o co).path = o.path ∧ (act lab o co).dr = o.dr ∧
      (act lab o co).hd = o.hd ∧ (act lab o co).mx = o.mx ∧ (act lab o co).lead = o.lead ∧
      (act lab o co).j = o.j ∧ (act lab o co).T = o.T ∧ (act lab o co).stop = o.stop := by
  unfold act
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · unfold allStep; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · unfold sweepStep; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The look** keeps the ports, the register of `slRule` and the degree; `mx` and the flag. -/
theorem lookStep_keep (lab : ℕ) (o : St) (co : Multiset (ℕ × St)) :
    (lookStep lab o co).back = o.back ∧ (lookStep lab o co).path = o.path ∧
      (lookStep lab o co).dr = o.dr ∧ (lookStep lab o co).hd = o.hd ∧
      (lookStep lab o co).mx = newMx lab o co ∧
      (lookStep lab o co).lead = decide (newMx lab o co = lab) := by
  unfold lookStep
  dsimp only
  split_ifs
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact tick_keep _
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := tick_keep (act lab { o with
      mx := newMx lab o co, lead := decide (newMx lab o co = lab) } co)
    obtain ⟨b1, b2, b3, b4, b5, b6, -⟩ := act_keep lab { o with
      mx := newMx lab o co, lead := decide (newMx lab o co = lab) } co
    exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5, a6.trans b6⟩

namespace LRun

variable {n k : ℕ} (R : LRun n k)

/-! ## Eight rounds -/

/-- The homes in step `τ`: the nodes after the round of `slRule`. -/
def P (τ : ℕ) (i : Fin k) : Fin n := R.pos (8 * τ + 1) i

/-- The register of `slRule` in step `τ`. -/
def d (τ : ℕ) (i : Fin k) : ℕ := (R.rc (8 * τ + 1) i).dr

/-- The record at the beginning of step `τ`. -/
def S (τ : ℕ) (i : Fin k) : St := R.rc (8 * τ) i

/-- The end of the excursion of step `τ`. -/
def X (τ : ℕ) (i : Fin k) : Fin n × List ℕ := exc R.G (R.lab i) (R.P τ i) (R.S τ i)

/-- The record in round `4` of step `τ`. -/
def M (τ : ℕ) (i : Fin k) : St := mid R.G (R.lab i) (R.P τ i) (R.d τ i) (R.S τ i)

/-- The record after the look of step `τ`. -/
def N (τ : ℕ) (i : Fin k) : St :=
  lookStep (R.lab i) (R.M τ i) (obs R.lab (fun a => (R.X τ a).1) (R.M τ) i)

/-- The outcome of round `t`, for the record in round `t`. -/
theorem next {t : ℕ} {i : Fin k} {o : St} (h : R.rc t i = o) :
    let y := body (R.G.deg (R.pos t i)) (R.G.rv (R.pos t i)) (R.lab i) o
      (obs R.lab (R.pos t) (R.rc t) i)
    R.pos (t + 1) i = R.G.mv (R.pos t i) y.2 ∧
      R.rc (t + 1) i = { y.1 with r := (o.r + 1) % 8 } := by
  subst h
  exact ⟨R.hpos t i, R.hrc t i⟩

/-- At the beginning of a step all are ready. -/
def Ready (τ : ℕ) : Prop := ∀ i, (R.S τ i).r = 0 ∧ (R.S τ i).path = [] ∧ (R.S τ i).back = []

variable {R}

theorem one {τ : ℕ} (h : R.Ready τ) (i : Fin k) :
    R.rc (8 * τ + 1) i = { R.S τ i with dr := R.d τ i, r := 1 } := by
  have h1 := (R.next (t := 8 * τ) (i := i) rfl).2
  have h0 : (R.rc (8 * τ) i).r = 0 := (h i).1
  simp only [body, h0, ↓reduceIte, dispStep, Nat.zero_add] at h1
  unfold d
  rw [h1]
  rfl

/-- The way out. -/
theorem out {τ : ℕ} (h : R.Ready τ) (i : Fin k) : ∀ m, 1 ≤ m → m ≤ 3 → ∃ ps bk,
    R.rc (8 * τ + 1 + m) i = { R.M τ i with path := ps, back := bk, r := 1 + m } ∧
      walkOut R.G.deg R.G.nb R.G.rv (R.pos (8 * τ + 1 + m) i) bk ps = R.X τ i ∧
      ps.length ≤ 3 - m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro _
    obtain ⟨h1, h2⟩ := R.next (one h i)
    simp only [body, one_ne_zero, ↓reduceIte] at h1 h2
    obtain ⟨a1, a2, a3⟩ := outStep_spec R.G (R.pos (8 * τ + 1) i)
      (setOut (R.G.deg (R.pos (8 * τ + 1) i)) (R.lab i) { R.S τ i with dr := R.d τ i, r := 1 })
    have hp : (setOut (R.G.deg (R.pos (8 * τ + 1) i)) (R.lab i)
        { R.S τ i with dr := R.d τ i, r := 1 }).path =
        plan (R.lab i) { R.S τ i with hd := R.G.deg (R.P τ i) } := plan_congr { R.S τ i with hd := R.G.deg (R.P τ i) } _ _ _ _
    generalize outStep _ _ (setOut _ _ _) = y at h1 h2 a1 a2 a3
    refine ⟨y.1.path, y.1.back, ?_, ?_, a2.trans ?_⟩
    · rw [h2, a3]; rfl
    · rw [h1, a1, hp]; rfl
    · rw [hp]
      have := plan_length (R.lab i) { R.S τ i with hd := R.G.deg (R.P τ i) }
      omega
  | succ m hm ih =>
    intro hm3
    obtain ⟨ps, bk, b1, b2, b3⟩ := ih (by omega)
    obtain ⟨h1, h2⟩ := R.next b1
    simp only [body, show 1 + m ≠ 0 by omega, show 1 + m ≠ 1 by omega, show 1 + m ≤ 3 by omega,
      ↓reduceIte] at h1 h2
    obtain ⟨a1, a2, a3⟩ := outStep_spec R.G (R.pos (8 * τ + 1 + m) i)
      { R.M τ i with path := ps, back := bk, r := 1 + m }
    generalize outStep _ _ _ = y at h1 h2 a1 a2 a3
    refine ⟨y.1.path, y.1.back, ?_, ?_, a2.trans ?_⟩
    · show R.rc (8 * τ + 1 + m + 1) i = _
      rw [h2, a3, show (1 + m + 1) % 8 = 1 + (m + 1) by omega]
    · show walkOut _ _ _ (R.pos (8 * τ + 1 + m + 1) i) _ _ = _
      rw [h1, a1]; exact b2
    · show ps.length - 1 ≤ _
      omega

/-- Round `4`: all are at the ends of their excursions. -/
theorem four {τ : ℕ} (h : R.Ready τ) (i : Fin k) :
    R.rc (8 * τ + 4) i = R.M τ i ∧ R.pos (8 * τ + 4) i = (R.X τ i).1 := by
  obtain ⟨ps, bk, b1, b2, b3⟩ := out h i 3 (by omega) le_rfl
  obtain rfl : ps = [] := List.length_eq_zero_iff.1 (by omega)
  rw [walkOut] at b2
  constructor
  · show R.rc (8 * τ + 1 + 3) i = _
    rw [b1, show bk = (R.X τ i).2 from congrArg Prod.snd b2]
    rfl
  · exact congrArg Prod.fst b2

/-- The way back. -/
theorem back {τ : ℕ} (h : R.Ready τ) (i : Fin k) : ∀ m ≤ 3, ∃ bk,
    R.rc (8 * τ + 5 + m) i = { R.N τ i with back := bk, r := (5 + m) % 8 } ∧
      walkBack R.G.nb (R.pos (8 * τ + 5 + m) i) bk = R.P τ i ∧ bk.length ≤ 3 - m := by
  intro m
  induction m with
  | zero =>
    intro _
    obtain ⟨h1, h2⟩ := R.next (four h i).1
    have hr : (R.M τ i).r = 4 := rfl
    simp only [body, hr, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceLeDiff, ↓reduceIte]
      at h1 h2
    have ho : obs R.lab (R.pos (8 * τ + 4)) (R.rc (8 * τ + 4)) i =
        obs R.lab (fun a => (R.X τ a).1) (R.M τ) i := by
      rw [show R.pos (8 * τ + 4) = fun a => (R.X τ a).1 from funext fun a => (four h a).2,
        show R.rc (8 * τ + 4) = R.M τ from funext fun a => (four h a).1]
    have hb : (R.N τ i).back = (R.X τ i).2 := (lookStep_keep _ _ _).1
    refine ⟨(R.X τ i).2, ?_, ?_, ?_⟩
    · show R.rc (8 * τ + 4 + 1) i = _
      rw [h2, ho, ← hb]; rfl
    · show walkBack _ (R.pos (8 * τ + 4 + 1) i) _ = _
      rw [h1]
      show walkBack _ (R.pos (8 * τ + 4) i) _ = _
      rw [(four h i).2]
      exact walkBack_walkOut R.G.nb_rv _ _ _
    · have h3 := walkOut_length (deg := R.G.deg) (nb := R.G.nb) (rv := R.G.rv)
        (plan (R.lab i) { R.S τ i with hd := R.G.deg (R.P τ i) }) (R.P τ i) []
      have h4 := plan_length (R.lab i) { R.S τ i with hd := R.G.deg (R.P τ i) }
      exact h3.trans (by simpa using h4)
  | succ m ih =>
    intro hm3
    obtain ⟨bk, b1, b2, b3⟩ := ih (by omega)
    obtain ⟨h1, h2⟩ := R.next b1
    have hr : (5 + m) % 8 = 5 + m := by omega
    simp only [body, hr, show 5 + m ≠ 0 by omega, show 5 + m ≠ 1 by omega,
      show ¬ 5 + m ≤ 3 by omega, show 5 + m ≠ 4 by omega, ↓reduceIte] at h1 h2
    obtain ⟨a1, a2, a3⟩ := backStep_spec R.G (R.pos (8 * τ + 5 + m) i)
      { R.N τ i with back := bk, r := 5 + m }
    generalize backStep _ = y at h1 h2 a1 a2 a3
    refine ⟨y.1.back, ?_, ?_, a2.trans ?_⟩
    · show R.rc (8 * τ + 5 + m + 1) i = _
      rw [h2, a3]; rfl
    · show walkBack _ (R.pos (8 * τ + 5 + m + 1) i) _ = _
      rw [h1, a1]; exact b2
    · show bk.length - 1 ≤ _
      omega

/-- **Eight rounds are one step**: all are home again, with the record after the look. -/
theorem block {τ : ℕ} (h : R.Ready τ) (i : Fin k) :
    R.S (τ + 1) i = { R.N τ i with back := [], r := 0 } ∧ R.pos (8 * (τ + 1)) i = R.P τ i := by
  obtain ⟨bk, b1, b2, b3⟩ := back h i 3 le_rfl
  obtain rfl : bk = [] := List.length_eq_zero_iff.1 (by omega)
  exact ⟨b1, b2⟩

variable (R)

theorem ready : ∀ τ, R.Ready τ
  | 0 => fun i => by
    have : R.S 0 i = {} := R.hinit i
    rw [this]; exact ⟨rfl, rfl, rfl⟩
  | τ + 1 => fun i => by
    rw [(block (ready τ) i).1]
    exact ⟨rfl, (lookStep_keep _ _ _).2.1, rfl⟩

/-- **The run by steps.** -/
def toMRun : MRun n k where
  G := R.G
  lab := R.lab
  hlab := R.hlab
  hlabn := R.hlabn
  hkn := R.hkn
  P := R.P
  S := R.S
  d := R.d
  hinit := R.hinit
  hstep τ i := (block (R.ready τ) i).1

/-- **The flag in a round** is the flag at the beginning or at the end of its step. -/
theorem lead_eq (t : ℕ) (i : Fin k) :
    (R.rc t i).lead = (R.S (t / 8) i).lead ∨ (R.rc t i).lead = (R.S (t / 8 + 1) i).lead := by
  have h := R.ready (t / 8)
  have ht : t = 8 * (t / 8) + t % 8 := (Nat.div_add_mod t 8).symm
  have h8 : t % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize t / 8 = τ at h ht ⊢
  generalize t % 8 = m at ht h8
  subst ht
  by_cases h0 : m = 0
  · subst h0; exact Or.inl rfl
  by_cases h1 : m = 1
  · subst h1; left; rw [one h i]
  by_cases h4 : m ≤ 4
  · obtain ⟨ps, bk, b1, -⟩ := out h i (m - 1) (by omega) (by omega)
    rw [show 8 * τ + 1 + (m - 1) = 8 * τ + m by omega] at b1
    left; rw [b1]; rfl
  · obtain ⟨bk, b1, -⟩ := back h i (m - 5) (by omega)
    rw [show 8 * τ + 5 + (m - 5) = 8 * τ + m by omega] at b1
    right; rw [b1, (block h i).1]

end LRun

/-! ## The dispersion -/

/-- The graph as a port graph with at most `n` ports. -/
def PG.toPort {n : ℕ} (G : PG n) : PortGraph (Fin n) n where
  degree := G.deg
  degree_le := G.deg_le
  nbr v p := G.nb v p.val
  nbr_inj v p q hp hq hpq h := hpq (Fin.ext (G.nb_inj v p q hp hq h))
  rev v p := if h : p.val < G.deg v then ⟨G.rv v p, (G.rv_lt v p h).trans_le (G.deg_le _)⟩
    else ⟨0, v.pos⟩
  rev_valid v p h := by simpa [h] using G.rv_lt v p h
  rev_spec v p h := by simpa [h] using G.nb_rv v p h

theorem PG.revN_eq {n : ℕ} (G : PG n) (v : Fin n) :
    revN (G.toPort.rev v) = fun q => if q < G.deg v then G.rv v q else 0 := by
  funext q
  unfold revN
  by_cases h : q < G.deg v
  · have := h.trans_le (G.deg_le v)
    simp [toPort, h, this]
  · by_cases hn : q < n
    · simp [toPort, h, hn]
    · simp [h, hn]

theorem PG.stepTo_eq {n : ℕ} (G : PG n) (v : Fin n) (a : Option ℕ) :
    stepTo G.toPort v (AsyncRootedLinear.Rule.toAct n a) = G.mv v a := by
  cases a with
  | none => rfl
  | some q =>
    by_cases h : q < n
    · simp [AsyncRootedLinear.Rule.toAct, h, stepTo, toPort, mv]
    · simp [AsyncRootedLinear.Rule.toAct, h, stepTo, mv,
        G.nb_out v q ((G.deg_le v).trans (not_lt.1 h))]

namespace LRun

variable {n k : ℕ} (R : LRun n k)

/-- The light of `slRule` at the beginning of step `τ`. -/
def light (τ : ℕ) (i : Fin k) : AMem 1 n :=
  { mem := { entry := none, data := 0 }, label := some (R.lab i), reg := (R.S τ i).dr }

/-- What `slRule` computes in step `τ`. -/
def dout (τ : ℕ) (i : Fin k) : Out :=
  dispOut (R.G.deg (R.pos (8 * τ) i)) (R.G.rv (R.pos (8 * τ) i)) (R.lab i) (R.S τ i).dr
    ((obs R.lab (R.pos (8 * τ)) (R.S τ) i).map fun y => (y.1, y.2.dr))

theorem dout_spec (τ : ℕ) (i : Fin k) :
    R.P τ i = R.G.mv (R.pos (8 * τ) i) (R.dout τ i).2 ∧ R.d τ i = encode (R.dout τ i).1 := by
  have h := R.next (t := 8 * τ) (i := i) rfl
  have h0 : (R.rc (8 * τ) i).r = 0 := (R.ready τ i).1
  simp only [body, h0, ↓reduceIte, dispStep] at h
  exact ⟨h.1, congrArg St.dr h.2⟩

theorem dout_eq (τ : ℕ) (i : Fin k) :
    R.dout τ i = core (R.G.toPort.degree (R.pos (8 * τ) i))
      (revN (R.G.toPort.rev (R.pos (8 * τ) i))) (view (R.light τ i))
      (views (coLights (fun a => R.pos (8 * τ) a) (R.light τ) i)) := by
  rw [PG.revN_eq, ← unkey_key]
  unfold dout dispOut views coLights obs
  simp only [Multiset.map_map]
  rfl

theorem slRule_eq (D deg : ℕ) (rv : Fin D → Fin D) (own : AMem 1 D) (co : Multiset (AMem 1 D)) :
    slRule D deg rv own co = (store own (core deg (revN rv) (view own) (views co)).1,
      AsyncRootedLinear.Rule.toAct D (core deg (revN rv) (view own) (views co)).2) := rfl

/-- **The rounds `8 τ` are a run of `slRule`.** -/
def toRun : Run n n k where
  G := R.G.toPort
  pos τ i := R.pos (8 * τ) i
  lt := R.light
  act _ := Set.univ
  hact τ i _ := by
    obtain ⟨h1, h2⟩ := R.dout_spec τ i
    rw [R.dout_eq τ i] at h1 h2
    rw [slRule_eq]
    constructor
    · rw [(block (R.ready τ) i).2, h1, ← PG.stepTo_eq]
    · have h3 : (R.S (τ + 1) i).dr = R.d τ i := by
        rw [(block (R.ready τ) i).1]
        exact (lookStep_keep _ _ _).2.2.1
      unfold light
      rw [h3, h2]; rfl
  hidle _ i h := absurd (Set.mem_univ i) h
  lab := R.lab
  hlab := R.hlab
  hlt0 i := by
    unfold light
    rw [show R.S 0 i = {} from R.hinit i]; rfl
  hfair i t := ⟨t, le_rfl, Set.mem_univ i⟩
  hkn := R.hkn.le
  hconn u v := by
    refine Relation.ReflTransGen.mono ?_ u v (R.G.conn u v)
    rintro a b ⟨p, hp, h⟩
    exact ⟨⟨p, hp.trans_le (R.G.deg_le a)⟩, hp, h⟩

/-- **The homes are different and fixed** from step `6752 n + 6752` on. -/
theorem homes : ∃ hom : Fin k → Fin n, Function.Injective hom ∧
    ∀ τ, 6752 * n + 6752 ≤ τ → ∀ i, R.P τ i = hom i := by
  obtain ⟨r, hr, h1, h2⟩ := SyncLinearSettle.disperse_wide n n k R.toRun (fun _ => rfl)
  have hk := R.hkn
  refine ⟨R.toRun.pos r, fun i j h => by_contra fun hij => h1 i j hij h, fun τ hτ i => ?_⟩
  rw [← h2 (τ + 1) (by subst hk; omega) i]
  exact (block (R.ready τ) i).2.symm

/-- **The register of `slRule`** has `O(log n)` bits. -/
theorem dr_size (τ : ℕ) (i : Fin k) :
    Nat.size (R.S τ i).dr ≤ 1792 * Nat.log2 (n + n ^ 2 + n) + 1792 :=
  SyncLinearSettle.regOk n n k (n + n ^ 2) R.toRun R.hlabn (by have := R.hkn; omega)
    (fun _ => rfl) τ i

end LRun

/-! ## The largest value -/

theorem le_top {co : Multiset (ℕ × St)} {g : ℕ × St → ℕ} {x : ℕ × St} (h : x ∈ co) :
    g x ≤ top co g := Multiset.le_sup (Multiset.mem_map_of_mem g h)

theorem top_le {co : Multiset (ℕ × St)} {g : ℕ × St → ℕ} {B : ℕ} (h : ∀ x ∈ co, g x ≤ B) :
    top co g ≤ B := by
  refine Multiset.sup_le.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
  exact h x hx

theorem top_eq {co : Multiset (ℕ × St)} {g : ℕ × St → ℕ} {B : ℕ} {x : ℕ × St} (hx : x ∈ co)
    (h : ∀ x ∈ co, g x = B) : top co g = B :=
  le_antisymm (top_le fun x hx => (h x hx).le) ((h x hx).ge.trans (le_top hx))

theorem exists_of_card {α : Type*} {co : Multiset α} (h : co.card ≠ 0) : ∃ x, x ∈ co :=
  Multiset.card_pos_iff_exists_mem.1 (Nat.pos_of_ne_zero h)

/-! ## The clock -/

/-- The clock after `(j, T)`. -/
def nxt (K : ℕ × ℕ) : ℕ × ℕ := if K.2 + 1 < blockLen K.1 then (K.1, K.2 + 1) else (K.1 + 1, 0)

/-- The common clock in step `τ`. -/
def clockAt : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | τ + 1 => nxt (clockAt τ)

/-- The first step of block `j`. -/
def tb : ℕ → ℕ
  | 0 => 0
  | j + 1 => tb j + blockLen j

theorem blockLen_pos (j : ℕ) : 0 < blockLen j := by
  unfold blockLen setupAt; omega

theorem clockAt_tb : ∀ j T, T < blockLen j → clockAt (tb j + T) = (j, T)
  | 0, 0, _ => rfl
  | j + 1, 0, _ => by
    have hp := blockLen_pos j
    obtain ⟨m, hm⟩ : ∃ m, blockLen j = m + 1 := ⟨blockLen j - 1, by omega⟩
    show clockAt (tb j + blockLen j) = _
    rw [hm]
    show nxt (clockAt (tb j + m)) = _
    rw [clockAt_tb j m (by omega)]
    simp [nxt, hm]
  | j, T + 1, h => by
    show nxt (clockAt (tb j + T)) = _
    rw [clockAt_tb j T (by omega)]
    simp [nxt, h]

theorem tick_clock {o : St} (h : (tick o).stop = false) :
    ((tick o).j, (tick o).T) = nxt (o.j, o.T) := by
  unfold tick at h ⊢
  unfold nxt
  dsimp only
  split_ifs at h ⊢ <;> rfl

theorem tick_awake {o : St} (ho : o.stop = false)
    (h : o.T + 1 < blockLen o.j ∨ 2 ^ (o.j + 1) ≤ 4 * (o.mx + 1)) : (tick o).stop = false := by
  unfold tick
  split_ifs with h1 h2
  · exact ho
  · exact ho
  · exact (h.elim h1 h2).elim

theorem look_awake {lab : ℕ} {o : St} {co : Multiset (ℕ × St)} (h : o.stop = false) :
    lookStep lab o co = tick (act lab
      { o with mx := newMx lab o co, lead := decide (newMx lab o co = lab) } co) := by
  unfold lookStep
  exact ite_eq_right (by simp [h])

theorem look_sleep {lab : ℕ} {o : St} {co : Multiset (ℕ × St)} (h : o.stop = true)
    (ha : (awake co).card = 0) : lookStep lab o co =
      { o with mx := newMx lab o co, lead := decide (newMx lab o co = lab) } := by
  unfold lookStep
  exact (ite_eq_left h).trans (ite_eq_left ha)

theorem look_wake {lab : ℕ} {o : St} {co : Multiset (ℕ × St)} (h : o.stop = true)
    (ha : ¬ (awake co).card = 0) : lookStep lab o co =
      tick { o with mx := newMx lab o co, lead := decide (newMx lab o co = lab), stop := false,
                    j := top (awake co) (·.2.j), T := top (awake co) (·.2.T) } := by
  unfold lookStep
  exact (ite_eq_left h).trans (ite_eq_right ha)

theorem tick_flds (o : St) : (tick o).c = o.c ∧ (tick o).got = o.got ∧ (tick o).lone = o.lone ∧
    (tick o).sibP = o.sibP ∧ (tick o).sibD = o.sibD ∧ (tick o).lvP = o.lvP ∧
    (tick o).lvD = o.lvD := by
  unfold tick
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

namespace MRun

variable {n k : ℕ} (R : MRun n k)

/-- The end of the excursion of step `τ`, and the way back. -/
def X (τ : ℕ) (i : Fin k) : Fin n × List ℕ := exc R.G (R.lab i) (R.P τ i) (R.S τ i)

/-- The record at the end of the excursion. -/
def M (τ : ℕ) (i : Fin k) : St := mid R.G (R.lab i) (R.P τ i) (R.d τ i) (R.S τ i)

/-- What an agent sees at the end of the excursion. -/
def O (τ : ℕ) (i : Fin k) : Multiset (ℕ × St) :=
  obs R.lab (fun a => (R.X τ a).1) (R.M τ) i

/-- The record at the end of the excursion, with the largest label heard. -/
def Mm (τ : ℕ) (i : Fin k) : St :=
  { R.M τ i with
    mx := newMx (R.lab i) (R.M τ i) (R.O τ i),
    lead := decide (newMx (R.lab i) (R.M τ i) (R.O τ i) = R.lab i) }

variable {R}

theorem mem_O {τ : ℕ} {i : Fin k} {x : ℕ × St} :
    x ∈ R.O τ i ↔ ∃ a, (a ≠ i ∧ (R.X τ a).1 = (R.X τ i).1) ∧ (R.lab a, R.M τ a) = x := mem_obs

theorem in_O {τ : ℕ} {a i : Fin k} (h : a ≠ i) (hx : (R.X τ a).1 = (R.X τ i).1) :
    (R.lab a, R.M τ a) ∈ R.O τ i := mem_O.2 ⟨a, ⟨h, hx⟩, rfl⟩

theorem S_succ (τ : ℕ) (i : Fin k) :
    R.S (τ + 1) i = { lookStep (R.lab i) (R.M τ i) (R.O τ i) with back := [], r := 0 } :=
  R.hstep τ i

theorem mx_succ (τ : ℕ) (i : Fin k) :
    (R.S (τ + 1) i).mx = max (max (R.S τ i).mx (R.lab i)) (top (R.O τ i) (·.2.mx)) := by
  rw [S_succ]
  exact (lookStep_keep _ _ _).2.2.2.2.1

theorem lead_succ (τ : ℕ) (i : Fin k) :
    (R.S (τ + 1) i).lead = decide ((R.S (τ + 1) i).mx = R.lab i) := by
  rw [S_succ]
  show (lookStep _ _ _).lead = decide ((lookStep _ _ _).mx = _)
  rw [(lookStep_keep _ _ _).2.2.2.2.1]
  exact (lookStep_keep _ _ _).2.2.2.2.2

theorem mx_step (τ : ℕ) (i : Fin k) : (R.S τ i).mx ≤ (R.S (τ + 1) i).mx := by
  rw [mx_succ]; omega

/-- The largest label heard grows. -/
theorem mx_mono {τ τ' : ℕ} (h : τ ≤ τ') (i : Fin k) : (R.S τ i).mx ≤ (R.S τ' i).mx :=
  monotone_nat_of_le_succ (f := fun τ => (R.S τ i).mx) (fun τ => mx_step τ i) h

theorem lab_le_mx (τ : ℕ) (i : Fin k) : R.lab i ≤ (R.S (τ + 1) i).mx := by
  rw [mx_succ]; omega

/-- Agents that meet share the largest label heard. -/
theorem mx_share {τ : ℕ} {a i : Fin k} (hx : (R.X τ a).1 = (R.X τ i).1) :
    (R.S τ a).mx ≤ (R.S (τ + 1) i).mx := by
  by_cases h : a = i
  · subst h; exact mx_step τ a
  · rw [mx_succ]
    exact (le_top (g := (·.2.mx)) (in_O h hx)).trans (le_max_right _ _)

/-- The largest label heard is at most the largest label. -/
theorem mx_le {B : ℕ} (hB : ∀ i, R.lab i ≤ B) : ∀ τ i, (R.S τ i).mx ≤ B
  | 0, i => by rw [R.hinit i]; exact Nat.zero_le _
  | τ + 1, i => by
    rw [mx_succ]
    refine max_le (max_le (mx_le hB τ i) (hB i)) (top_le fun x hx => ?_)
    obtain ⟨a, -, rfl⟩ := mem_O.1 hx
    exact mx_le hB τ a

/-- The record after a step of an awake agent. -/
theorem S_awake {τ : ℕ} {i : Fin k} (h : (R.S τ i).stop = false) :
    R.S (τ + 1) i =
      { tick (act (R.lab i) (R.Mm τ i) (R.O τ i)) with back := [], r := 0 } := by
  rw [S_succ]
  rw [look_awake (o := R.M τ i) h]
  rfl

/-- **One common clock** of all awake agents. -/
theorem clk : ∀ τ i, (R.S τ i).stop = false → ((R.S τ i).j, (R.S τ i).T) = clockAt τ
  | 0, i, _ => by rw [R.hinit i]; rfl
  | τ + 1, i, h => by
    show _ = nxt (clockAt τ)
    by_cases hs : (R.S τ i).stop = false
    · rw [S_awake hs] at h ⊢
      obtain ⟨-, -, -, -, -, -, h1, h2, h3⟩ := act_keep (R.lab i) (R.Mm τ i) (R.O τ i)
      have := tick_clock h
      rw [h1, h2] at this
      rw [← clk τ i hs]
      exact this
    · have h' : (R.M τ i).stop = true := Bool.eq_true_of_not_eq_false hs
      rw [S_succ] at h ⊢
      by_cases ha : (awake (R.O τ i)).card = 0
      · rw [look_sleep h' ha] at h
        exact absurd h hs
      · rw [look_wake h' ha] at h ⊢
        obtain ⟨x, hx⟩ := exists_of_card ha
        have key : ∀ y ∈ awake (R.O τ i), (y.2.j, y.2.T) = clockAt τ := by
          intro y hy
          obtain ⟨h1, h2⟩ := Multiset.mem_filter.1 hy
          obtain ⟨a, -, rfl⟩ := mem_O.1 h1
          exact clk τ a h2
        have e1 := top_eq (g := (·.2.j)) hx fun y hy => congrArg Prod.fst (key y hy)
        have e2 := top_eq (g := (·.2.T)) hx fun y hy => congrArg Prod.snd (key y hy)
        have := tick_clock h
        refine this.trans ?_
        dsimp only
        rw [e1, e2]

/-- **Who meets an awake agent is awake** in the next step, but at the end of a block. -/
theorem awk {τ : ℕ} {a i : Fin k} (hx : (R.X τ a).1 = (R.X τ i).1) (ha : (R.S τ a).stop = false)
    (h : (clockAt τ).2 + 1 < blockLen (clockAt τ).1 ∨
      2 ^ ((clockAt τ).1 + 1) ≤ 4 * ((R.S (τ + 1) i).mx + 1)) :
    (R.S (τ + 1) i).stop = false := by
  rw [mx_succ] at h
  by_cases hs : (R.S τ i).stop = false
  · rw [S_awake hs]
    obtain ⟨-, -, -, -, h0, -, h1, h2, h3⟩ := act_keep (R.lab i) (R.Mm τ i) (R.O τ i)
    refine tick_awake (h3.trans hs) ?_
    have hc := clk τ i hs
    rw [h0, h1, h2]
    rw [← hc] at h
    exact h
  · have hne : a ≠ i := fun e => hs (e ▸ ha)
    have h' : (R.M τ i).stop = true := Bool.eq_true_of_not_eq_false hs
    have hm : (R.lab a, R.M τ a) ∈ awake (R.O τ i) := Multiset.mem_filter.2 ⟨in_O hne hx, ha⟩
    have key : ∀ y ∈ awake (R.O τ i), (y.2.j, y.2.T) = clockAt τ := by
      intro y hy
      obtain ⟨h1, h2⟩ := Multiset.mem_filter.1 hy
      obtain ⟨a, -, rfl⟩ := mem_O.1 h1
      exact clk τ a h2
    have e1 := top_eq (g := (·.2.j)) hm fun y hy => congrArg Prod.fst (key y hy)
    have e2 := top_eq (g := (·.2.T)) hm fun y hy => congrArg Prod.snd (key y hy)
    have hc : ¬ (awake (R.O τ i)).card = 0 := by
      rw [Multiset.card_eq_zero]
      intro e
      rw [e] at hm
      simp at hm
    rw [S_succ]
    rw [look_wake h' hc]
    refine tick_awake rfl ?_
    dsimp only
    rw [e1, e2]
    exact h

/-- An awake agent is awake in the next step of the block. -/
theorem stay {τ : ℕ} {i : Fin k} (ha : (R.S τ i).stop = false)
    (h : (clockAt τ).2 + 1 < blockLen (clockAt τ).1) : (R.S (τ + 1) i).stop = false :=
  awk rfl ha (Or.inl h)

theorem stay_le {j i} {T : ℕ} (ha : (R.S (tb j + T) i).stop = false) :
    ∀ T', T ≤ T' → T' < blockLen j → (R.S (tb j + T') i).stop = false := by
  intro T' h
  induction T', h using Nat.le_induction with
  | base => exact fun _ => ha
  | succ T' h ih =>
    intro h1
    refine stay (τ := tb j + T') (ih (by omega)) ?_
    rw [clockAt_tb j T' (by omega)]
    exact h1

/-- The agent with the largest label is awake up to the end of block `J`. -/
theorem big_awake {J : ℕ} {z : Fin k} (hJ : 2 ^ J ≤ 4 * (R.lab z + 1)) :
    ∀ τ, (clockAt τ).1 ≤ J → (R.S τ z).stop = false
  | 0, _ => by rw [R.hinit z]
  | τ + 1, h => by
    have h1 : clockAt (τ + 1) = nxt (clockAt τ) := rfl
    rw [h1] at h
    unfold nxt at h
    split_ifs at h with h2
    · exact stay (big_awake hJ τ h) h2
    · have h : (clockAt τ).1 + 1 ≤ J := h
      refine awk rfl (big_awake hJ τ (by omega)) (Or.inr ?_)
      have h3 : 2 ^ ((clockAt τ).1 + 1) ≤ 2 ^ J := Nat.pow_le_pow_right (by decide) h
      have h4 := lab_le_mx (R := R) τ z
      omega

/-- The fields of the setup after a step of an awake agent. -/
theorem flds_awake {τ : ℕ} {i : Fin k} (h : (R.S τ i).stop = false) :
    let a := act (R.lab i) (R.Mm τ i) (R.O τ i)
    (R.S (τ + 1) i).c = a.c ∧ (R.S (τ + 1) i).got = a.got ∧ (R.S (τ + 1) i).lone = a.lone ∧
      (R.S (τ + 1) i).sibP = a.sibP ∧ (R.S (τ + 1) i).sibD = a.sibD ∧
      (R.S (τ + 1) i).lvP = a.lvP ∧ (R.S (τ + 1) i).lvD = a.lvD := by
  rw [S_awake h]
  exact tick_flds _

/-- The phase of an awake agent. -/
theorem phase_awake {τ : ℕ} {i : Fin k} (h : (R.S τ i).stop = false) :
    phase (R.S τ i).j (R.S τ i).T = phase (clockAt τ).1 (clockAt τ).2 := by
  rw [← clk τ i h]

/-- An agent without a plan is at home. -/
theorem X_nil {τ : ℕ} {i : Fin k}
    (h : plan (R.lab i) { R.S τ i with hd := R.G.deg (R.P τ i) } = []) :
    R.X τ i = (R.P τ i, []) := by
  unfold X exc
  rw [h]; rfl

theorem X_sleep {τ : ℕ} {i : Fin k} (h : (R.S τ i).stop = true) : R.X τ i = (R.P τ i, []) :=
  X_nil (by unfold plan; simp [h])

/-- An agent that goes through one port. -/
theorem X_one {τ : ℕ} {i : Fin k} {p : ℕ}
    (h : plan (R.lab i) { R.S τ i with hd := R.G.deg (R.P τ i) } = [p])
    (hp : p < R.G.deg (R.P τ i)) :
    R.X τ i = (R.G.nb (R.P τ i) p, [R.G.rv (R.P τ i) p]) := by
  unfold X exc
  rw [h]
  simp [walkOut, hp]

end MRun

end MobilityMatters.Survey.LeaderElectionAgents.Linear
