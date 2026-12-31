module

public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleVerifyParts
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleDiscovery

@[expose] public section

/-!
# the check phase of the verify phase: every node against all its neighbours (hub task #2307 split)

[Chand2026Triangle] §IV: for the size guess `N = 2 ^ j`, from build data satisfying `EpInv` at
dispersed homes, every agent with data visits all its ports under a label-bit schedule (so every
neighbour is seen at home), and raises its flag iff its depth is `< N`, its degree is `≤ N` and
every neighbour's home agent has data with the same leader; exactly `len j` rounds.

| source | Lean name | status |
|---|---|---|
| [Chand2026Triangle] §IV | `exists_checkCert` | PROVED |

The rule (`ckRule N B T` with `N = 2 ^ j`, `B = 2j + 2`, `T = 4·N·B`, so `len j = T + 1`).
The register holds the clock, the build code, the running flag, a bit mask of the ports at which
the home agent was seen, and the return port (`0` at home). Slot `s < 2·N·B` takes the rounds
`2s, 2s+1`; it is indexed by a port `q = s / 2B`, a label bit `b = (s / 2) mod B` and a polarity
`s mod 2` (the schedule of `TriangleDiscovery`). In round `2s` an agent with data whose home has
the port `q` and whose label bit `b` equals the polarity leaves through `q` and stores the reverse
port. In round `2s+1` it reads the co-located agent marked home (return port `0`): by bijectivity
of the homes this is the agent whose home is the visited node. If there is one, the port `q` is
marked seen and the flag survives only if that agent has data with the visitor's leader; then the
visitor returns. The flag starts as `data ∧ depth < N ∧ degree ≤ N`; in round `T` every agent (at
home) keeps it only if every port below its degree is marked, and writes `chkCode`. Distinct
labels below `2 ^ B` (`k + k² ≤ N + N² < 2 ^ B` once `n ≤ N`) differ at some bit `b < B`, so in
the slot `(q, b, bit b of the visitor)` the neighbour is home: every port is seen.
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleVerifyCheck

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleVerifyParts

/-! ## The rule -/

/-- The register: clock, build code, flag bit, mask of seen ports, return port. -/
def enc (c code f mask ret : ℕ) : ℕ :=
  Nat.pair c (Nat.pair code (Nat.pair f (Nat.pair mask ret)))

/-- The build code stored in a register. -/
def codeOf (r : ℕ) : ℕ := (Nat.unpair (Nat.unpair r).2).1

/-- The return port stored in a register (`0` at home). -/
def retOf (r : ℕ) : ℕ := (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair r).2).2).2).2

/-- The leader of a build code. -/
def leaderOf (code : ℕ) : ℕ := (Nat.unpair (code - 1)).1

/-- The depth of a build code. -/
def depthOf (code : ℕ) : ℕ := (Nat.unpair (Nat.unpair (code - 1)).2).1

/-- The code `c` holds data with the leader of the code `a`. -/
def matchL (a c : ℕ) : Bool := decide (c ≠ 0) && decide (leaderOf c = leaderOf a)

/-- The initial flag: data, depth `< N`, degree `≤ N`. -/
def initF (N code deg : ℕ) : Bool :=
  decide (code ≠ 0) && decide (depthOf code < N) && decide (deg ≤ N)

/-- The state read off a light; a fresh light (no entry port) holds the build code. -/
def st {D : ℕ} (N deg : ℕ) (l : TMem 1 D) : ℕ × ℕ × Bool × ℕ × ℕ :=
  match l.mem.entry with
  | none => (0, l.reg, initF N l.reg deg, 0, 0)
  | some _ => ((Nat.unpair l.reg).1, codeOf l.reg,
      decide ((Nat.unpair (Nat.unpair (Nat.unpair l.reg).2).2).1 = 1),
      (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair l.reg).2).2).2).1, retOf l.reg)

/-- One plus the build code of a co-located agent marked home, or `0`. -/
def readH {D : ℕ} (co : Multiset (TMem 1 D)) : ℕ :=
  (co.map fun l => if retOf l.reg = 0 then codeOf l.reg + 1 else 0).sup

/-- A started light. -/
def mkL {D : ℕ} (hD : 0 < D) (label : Option ℕ) (c code : ℕ) (f : Bool) (mask ret : ℕ) :
    TMem 1 D :=
  ⟨⟨some ⟨0, hD⟩, 0⟩, label, enc c code f.toNat mask ret⟩

/-- The port of slot `s`. -/
def pF {D : ℕ} (hD : 0 < D) (B s : ℕ) : Fin D := ⟨s / (2 * B) % D, Nat.mod_lt _ hD⟩

/-- One step from the state `(c, code, f, mask, ret)`. -/
def core (B T D : ℕ) (hD : 0 < D) (deg : ℕ) (rev : Fin D → Fin D) (label : Option ℕ)
    (co : Multiset (TMem 1 D)) (c code : ℕ) (f : Bool) (mask ret : ℕ) :
    TMem 1 D × MobilityMatters.Graphs.AgentsRound.AgentAct (Fin D) :=
  if c = T then
    (TrianglePhases.phaseLight D
      (Nat.pair code (f && decide (∀ q < deg, mask.testBit q = true)).toNat) label, .stay)
  else if c % 2 = 0 then
    if code ≠ 0 ∧ c / 2 / (2 * B) < deg ∧
        (label.getD 0).testBit (TriangleDiscovery.bitAt B (c / 2)) =
          TriangleDiscovery.pol (c / 2) then
      (mkL hD label (c + 1) code f mask ((rev (pF hD B (c / 2))).val + 1),
        .leave (pF hD B (c / 2)))
    else (mkL hD label (c + 1) code f mask 0, .stay)
  else if ret = 0 then (mkL hD label (c + 1) code f mask 0, .stay)
  else
    (mkL hD label (c + 1) code (f && (decide (readH co = 0) || matchL code (readH co - 1)))
      (if readH co = 0 then mask else mask ||| 2 ^ (c / 2 / (2 * B))) 0,
      .leave ⟨(ret - 1) % D, Nat.mod_lt _ hD⟩)

/-- The check rule for the guess `N`, the label width `B` and the sweep length `T`. -/
def ckRule (N B T : ℕ) : TRule 1 := fun D deg rev l co =>
  if hD : 0 < D then
    core B T D hD deg rev l.label co (st N deg l).1 (st N deg l).2.1 (st N deg l).2.2.1
      (st N deg l).2.2.2.1 (st N deg l).2.2.2.2
  else (l, .stay)

/-! ## The run, explicitly -/

/-- The data of a run: the instance, the homes, labels, start codes, guess and width. -/
structure Ctx where
  w : MobilityMatters.Assemble.GraphAgents.GraphAgentInstance
  k : ℕ
  e : Fin k ≃ Fin w.n
  lab : Fin k → ℕ
  cd : Fin k → ℕ
  hD : 0 < w.D
  N : ℕ
  B : ℕ

/-- Agent `i` leaves in slot `s`. -/
abbrev Ctx.vis (X : Ctx) (s : ℕ) (i : Fin X.k) : Prop :=
  X.cd i ≠ 0 ∧ s / (2 * X.B) < X.w.G.degree (X.e i) ∧
    (X.lab i).testBit (TriangleDiscovery.bitAt X.B s) = TriangleDiscovery.pol s

/-- The node agent `i` visits in slot `s`. -/
def Ctx.tgt (X : Ctx) (s : ℕ) (i : Fin X.k) : Fin X.w.n := X.w.G.nbr (X.e i) (pF X.hD X.B s)

/-- Agent `i` visits in slot `s` and finds the home agent there. -/
abbrev Ctx.hit (X : Ctx) (s : ℕ) (i : Fin X.k) : Prop :=
  X.vis s i ∧ ¬ X.vis s (X.e.symm (X.tgt s i))

/-- The flag after `m` slots. -/
def Ctx.flagF (X : Ctx) (i : Fin X.k) : ℕ → Bool
  | 0 => initF X.N (X.cd i) (X.w.G.degree (X.e i))
  | s + 1 => X.flagF i s &&
      (!decide (X.hit s i) || matchL (X.cd i) (X.cd (X.e.symm (X.tgt s i))))

/-- The mask of seen ports after `m` slots. -/
def Ctx.maskF (X : Ctx) (i : Fin X.k) : ℕ → ℕ
  | 0 => 0
  | s + 1 => if X.hit s i then X.maskF i s ||| 2 ^ (s / (2 * X.B)) else X.maskF i s

/-- The stored return port in round `t`. -/
def Ctx.retF (X : Ctx) (t : ℕ) (i : Fin X.k) : ℕ :=
  if t % 2 = 1 ∧ X.vis (t / 2) i then (X.w.G.rev (X.e i) (pF X.hD X.B (t / 2))).val + 1 else 0

/-- The position in round `t`. -/
def Ctx.posF (X : Ctx) (t : ℕ) (i : Fin X.k) : Fin X.w.n :=
  if t % 2 = 1 ∧ X.vis (t / 2) i then X.tgt (t / 2) i else X.e i

/-- The light in round `t`. -/
def Ctx.LF (X : Ctx) (t : ℕ) (i : Fin X.k) : TMem 1 X.w.D :=
  if t = 0 then TrianglePhases.phaseLight X.w.D (X.cd i) (some (X.lab i))
  else mkL X.hD (some (X.lab i)) t (X.cd i) (X.flagF i (t / 2)) (X.maskF i (t / 2))
    (X.retF t i)

/-- The label carried by agent `i`'s modelled light `X.LF t i` is always `some (X.lab i)`, at every round `t`. -/
theorem Ctx.label_LF (X : Ctx) (t : ℕ) (i : Fin X.k) : (X.LF t i).label = some (X.lab i) := by
  unfold Ctx.LF; split_ifs <;> rfl

/-- Reading a flag back: a Boolean `b` is recovered from its numeral by testing `b.toNat = 1`. -/
theorem toNat_dec (b : Bool) : decide (b.toNat = 1) = b := by cases b <;> rfl

/-- Reading the modelled light `X.LF t i` back with `st` at the degree of the modelled position `X.posF t i` recovers the round `t`, the start code `X.cd i`, and the flag, mask and return port after `t / 2` slots. -/
theorem Ctx.st_LF (X : Ctx) (t : ℕ) (i : Fin X.k) :
    st X.N (X.w.G.degree (X.posF t i)) (X.LF t i) =
      (t, X.cd i, X.flagF i (t / 2), X.maskF i (t / 2), X.retF t i) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [Ctx.LF, st, TrianglePhases.phaseLight, Ctx.posF, Ctx.flagF, Ctx.maskF, Ctx.retF]
  · simp only [Ctx.LF, ht.ne', ite_false, st, mkL, enc, codeOf, retOf, Nat.unpair_pair,
      toNat_dec]

/-- In an odd round `t` when agent `i` leaves in slot `t / 2`, the home-agent code read from the co-located lights is `0` if the home agent of the target node also leaves in that slot, and otherwise one plus the start code of that home agent. -/
theorem Ctx.readH_eq (X : Ctx) (t : ℕ) (ht : t % 2 = 1) (i : Fin X.k) (hv : X.vis (t / 2) i) :
    readH (tCoLights (X.posF t) (X.LF t) i) =
      if X.vis (t / 2) (X.e.symm (X.tgt (t / 2) i)) then 0
      else X.cd (X.e.symm (X.tgt (t / 2) i)) + 1 := by
  have ht0 : t ≠ 0 := by omega
  have hpi : X.posF t i = X.tgt (t / 2) i := by simp [Ctx.posF, ht, hv]
  have hret : ∀ a, retOf (X.LF t a).reg = X.retF t a := by
    intro a; simp [Ctx.LF, ht0, mkL, retOf, enc]
  have hcode : ∀ a, codeOf (X.LF t a).reg = X.cd a := by
    intro a; simp [Ctx.LF, ht0, mkL, codeOf, enc]
  have hret0 : ∀ a, X.retF t a = 0 ↔ ¬ X.vis (t / 2) a := by
    intro a
    by_cases hva : X.vis (t / 2) a
    · simp only [Ctx.retF, ht, true_and, ite_eq_left hva]
      exact ⟨fun h => absurd h (Nat.succ_ne_zero _), fun h => absurd hva h⟩
    · simp only [Ctx.retF, ht, true_and, ite_eq_right hva]
      exact ⟨fun _ => hva, fun _ => trivial⟩
  have hhome : ∀ a, ¬ X.vis (t / 2) a → X.posF t a = X.e a := by
    intro a ha; simp [Ctx.posF, ha]
  unfold readH tCoLights
  rw [Multiset.map_map, ← Finset.sup_def]
  apply le_antisymm
  · apply Finset.sup_le
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp only [Function.comp_apply, hret, hcode]
    split_ifs with h0 hvh
    · exfalso
      have hna := (hret0 a).1 h0
      have hpa := ha.2
      rw [hhome a hna, hpi] at hpa
      have : a = X.e.symm (X.tgt (t / 2) i) := by rw [← hpa]; simp
      subst this; exact hna hvh
    · have hna := (hret0 a).1 h0
      have hpa := ha.2
      rw [hhome a hna, hpi] at hpa
      have : a = X.e.symm (X.tgt (t / 2) i) := by rw [← hpa]; simp
      subst this; exact le_rfl
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  · split_ifs with hvh
    · exact Nat.zero_le _
    · have hmem : X.e.symm (X.tgt (t / 2) i) ∈ Finset.univ.filter fun a =>
          a ≠ i ∧ X.posF t a = X.posF t i := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · intro hai; apply hvh; rw [hai]; exact hv
        · rw [hhome _ hvh, hpi]; simp
      refine le_trans (le_of_eq ?_) (Finset.le_sup hmem)
      simp only [Function.comp_apply, hret, hcode]
      rw [ite_eq_left ((hret0 _).2 hvh)]

/-- For `t < T`, one step of `core` from the modelled state of agent `i` at round `t` moves to the modelled position `X.posF (t + 1) i` and produces, after restoring the label `some (X.lab i)`, the modelled light `X.LF (t + 1) i`. -/
theorem Ctx.core_ok (X : Ctx) (T t : ℕ) (htT : t < T) (i : Fin X.k) :
    tStepTo X.w.G (X.posF t i)
        (core X.B T X.w.D X.hD (X.w.G.degree (X.posF t i)) (X.w.G.rev (X.posF t i))
          (some (X.lab i)) (tCoLights (X.posF t) (X.LF t) i)
          t (X.cd i) (X.flagF i (t / 2)) (X.maskF i (t / 2)) (X.retF t i)).2
      = X.posF (t + 1) i ∧
    { (core X.B T X.w.D X.hD (X.w.G.degree (X.posF t i)) (X.w.G.rev (X.posF t i))
          (some (X.lab i)) (tCoLights (X.posF t) (X.LF t) i)
          t (X.cd i) (X.flagF i (t / 2)) (X.maskF i (t / 2)) (X.retF t i)).1 with
        label := some (X.lab i) } = X.LF (t + 1) i := by
  have hcT : t ≠ T := by omega
  rcases Nat.mod_two_eq_zero_or_one t with ht | ht
  · have hpos : X.posF t i = X.e i := by simp [Ctx.posF, ht]
    have h1 : (t + 1) / 2 = t / 2 := by omega
    have h2 : (t + 1) % 2 = 1 := by omega
    rw [hpos, core, ite_eq_right hcT, ite_eq_left ht]
    by_cases hg : X.vis (t / 2) i
    · have hc : X.cd i ≠ 0 ∧ t / 2 / (2 * X.B) < X.w.G.degree (X.e i) ∧
          ((some (X.lab i)).getD 0).testBit (TriangleDiscovery.bitAt X.B (t / 2)) =
            TriangleDiscovery.pol (t / 2) := hg
      rw [ite_eq_left hc]
      refine ⟨?_, ?_⟩
      · simp [tStepTo, Ctx.posF, h1, h2, hg, Ctx.tgt]
      · simp [Ctx.LF, mkL, Ctx.retF, h1, h2]
        rw [ite_eq_left hg]
    · have hc : ¬ (X.cd i ≠ 0 ∧ t / 2 / (2 * X.B) < X.w.G.degree (X.e i) ∧
          ((some (X.lab i)).getD 0).testBit (TriangleDiscovery.bitAt X.B (t / 2)) =
            TriangleDiscovery.pol (t / 2)) := hg
      rw [ite_eq_right hc]
      refine ⟨?_, ?_⟩
      · simp [tStepTo, Ctx.posF, h1, h2, hg]
      · simp [Ctx.LF, mkL, Ctx.retF, h1, h2, hg]
  · have h1 : (t + 1) / 2 = t / 2 + 1 := by omega
    have h2 : (t + 1) % 2 = 0 := by omega
    have hpos1 : X.posF (t + 1) i = X.e i := by simp [Ctx.posF, h2]
    have hLF1 : X.LF (t + 1) i = mkL X.hD (some (X.lab i)) (t + 1) (X.cd i)
        (X.flagF i (t / 2 + 1)) (X.maskF i (t / 2 + 1)) 0 := by
      simp [Ctx.LF, Ctx.retF, h1, h2]
    rw [core, ite_eq_right hcT, ite_eq_right (show ¬ (t % 2 = 0) by omega), hpos1, hLF1]
    by_cases hg : X.vis (t / 2) i
    · have hpos : X.posF t i = X.tgt (t / 2) i := by simp [Ctx.posF, ht, hg]
      have hret : X.retF t i = (X.w.G.rev (X.e i) (pF X.hD X.B (t / 2))).val + 1 := by
        simp [Ctx.retF, ht, hg]
      have hpv : (pF X.hD X.B (t / 2)).val < X.w.G.degree (X.e i) := by
        have := X.w.G.degree_le (X.e i)
        have h3 := hg.2.1
        simp only [pF]
        rw [Nat.mod_eq_of_lt (by omega)]
        exact h3
      have hport : (⟨(X.retF t i - 1) % X.w.D, Nat.mod_lt _ X.hD⟩ : Fin X.w.D) =
          X.w.G.rev (X.e i) (pF X.hD X.B (t / 2)) := by
        ext; simp only [hret, Nat.add_sub_cancel]; exact Nat.mod_eq_of_lt (Fin.isLt _)
      rw [ite_eq_right (show ¬ X.retF t i = 0 by rw [hret]; omega), hport, X.readH_eq t ht i hg]
      refine ⟨?_, ?_⟩
      · simp only [tStepTo, hpos, Ctx.tgt]; exact X.w.G.rev_spec _ _ hpv
      · by_cases hvh : X.vis (t / 2) (X.e.symm (X.tgt (t / 2) i))
        · have hnh : ¬ X.hit (t / 2) i := fun h => h.2 hvh
          rw [ite_eq_left hvh]
          simp only [Ctx.flagF, Ctx.maskF, ite_eq_right hnh, mkL, decide_true, Bool.true_or,
            Bool.and_true]
          simp [hnh]
        · have hh : X.hit (t / 2) i := ⟨hg, hvh⟩
          rw [ite_eq_right hvh]
          simp only [Ctx.flagF, Ctx.maskF, ite_eq_left hh, mkL, Nat.add_sub_cancel,
            Nat.add_one_ne_zero, ite_false, decide_false, Bool.false_or]
          simp [hh]
    · have hpos : X.posF t i = X.e i := by simp [Ctx.posF, hg]
      have hret : X.retF t i = 0 := by simp [Ctx.retF, hg]
      have hnh : ¬ X.hit (t / 2) i := fun h => hg h.1
      rw [ite_eq_left hret, hpos]
      refine ⟨rfl, ?_⟩
      simp only [Ctx.flagF, Ctx.maskF, ite_eq_right hnh, mkL]
      simp [hnh]

/-- The check rule `ckRule X.N X.B T` applied to the modelled light and co-located lights of agent `i` at round `t` unfolds to the explicit `core` step from the modelled state `t`, `X.cd i`, `X.flagF i (t / 2)`, `X.maskF i (t / 2)` and `X.retF t i`. -/
theorem Ctx.key (X : Ctx) (T t : ℕ) (i : Fin X.k) :
    ckRule X.N X.B T X.w.D (X.w.G.degree (X.posF t i)) (X.w.G.rev (X.posF t i)) (X.LF t i)
        (tCoLights (X.posF t) (X.LF t) i) =
      core X.B T X.w.D X.hD (X.w.G.degree (X.posF t i)) (X.w.G.rev (X.posF t i))
        (some (X.lab i)) (tCoLights (X.posF t) (X.LF t) i) t (X.cd i) (X.flagF i (t / 2))
        (X.maskF i (t / 2)) (X.retF t i) := by
  simp only [ckRule, X.hD, ↓reduceDIte, Ctx.st_LF, Ctx.label_LF]

/-- If a `PhaseRun` of `ckRule X.N X.B T` starts at the homes `X.e` with the lights `X.LF 0`, then for every `t ≤ T` its positions and lights agree with the modelled `X.posF t` and `X.LF t`. -/
theorem Ctx.run (X : Ctx) (T : ℕ) (R : TrianglePhases.PhaseRun (ckRule X.N X.B T) X.w X.k)
    (h0p : ∀ i, R.pos 0 i = X.e i) (h0l : ∀ i, R.lt 0 i = X.LF 0 i) :
    ∀ t ≤ T, (∀ i, R.pos t i = X.posF t i) ∧ (∀ i, R.lt t i = X.LF t i) := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨fun i => by rw [h0p]; simp [Ctx.posF], h0l⟩
  | succ t ih =>
    intro ht
    obtain ⟨hp, hl⟩ := ih (by omega)
    have hpf : R.pos t = X.posF t := funext hp
    have hlf : R.lt t = X.LF t := funext hl
    have hok := X.core_ok T t (by omega)
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [(R.hstep t i).1, hpf, hlf, X.key]; exact (hok i).1
    · rw [(R.hstep t i).2, hpf, hlf, X.key, Ctx.label_LF]; exact (hok i).2

/-! ## The flag and the mask -/

theorem Ctx.maskF_testBit (X : Ctx) (i : Fin X.k) (q : ℕ) : ∀ m,
    (X.maskF i m).testBit q = true ↔ ∃ s < m, X.hit s i ∧ s / (2 * X.B) = q := by
  intro m
  induction m with
  | zero => simp [Ctx.maskF]
  | succ m ih =>
    by_cases hh : X.hit m i
    · simp only [Ctx.maskF, ite_eq_left hh, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
        ih, decide_eq_true_eq]
      constructor
      · rintro (⟨s, hs, h1, h2⟩ | h)
        · exact ⟨s, by omega, h1, h2⟩
        · exact ⟨m, by omega, hh, h⟩
      · rintro ⟨s, hs, h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | rfl
        · exact Or.inl ⟨s, hs, h1, h2⟩
        · exact Or.inr h2
    · simp only [Ctx.maskF, ite_eq_right hh, ih]
      constructor
      · rintro ⟨s, hs, h1, h2⟩; exact ⟨s, by omega, h1, h2⟩
      · rintro ⟨s, hs, h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | rfl
        · exact ⟨s, hs, h1, h2⟩
        · exact absurd h1 hh

/-- The mask `X.maskF i m` of seen ports of agent `i` after `m` slots is always below `2 ^ X.w.D`, since a hit only sets the bit of a port below the degree of the home. -/
theorem Ctx.maskF_lt (X : Ctx) (i : Fin X.k) : ∀ m, X.maskF i m < 2 ^ X.w.D := by
  intro m
  induction m with
  | zero => simp [Ctx.maskF]
  | succ m ih =>
    by_cases hh : X.hit m i
    · simp only [Ctx.maskF, ite_eq_left hh]
      have h1 := hh.1.2.1
      have h2 := X.w.G.degree_le (X.e i)
      exact Nat.or_lt_two_pow ih (Nat.pow_lt_pow_right (by norm_num) (by omega))
    · simp only [Ctx.maskF, ite_eq_right hh]; exact ih

/-- After `m` slots, the flag `X.flagF i m` is `true` exactly when the initial flag for `X.cd i` and the degree of the home is `true` and, for every earlier hit slot `s`, the home agent of the target has a start code matching the leader of `X.cd i`. -/
theorem Ctx.flagF_true (X : Ctx) (i : Fin X.k) : ∀ m, X.flagF i m = true ↔
    initF X.N (X.cd i) (X.w.G.degree (X.e i)) = true ∧
      ∀ s < m, X.hit s i → matchL (X.cd i) (X.cd (X.e.symm (X.tgt s i))) = true := by
  intro m
  induction m with
  | zero => simp [Ctx.flagF]
  | succ m ih =>
    have hstep : X.flagF i (m + 1) = true ↔ X.flagF i m = true ∧
        (¬ X.hit m i ∨ matchL (X.cd i) (X.cd (X.e.symm (X.tgt m i))) = true) := by
      simp only [Ctx.flagF, Bool.and_eq_true, Bool.or_eq_true]
      by_cases hh : X.hit m i <;> simp [hh]
    rw [hstep, ih]
    constructor
    · rintro ⟨⟨h0, h1⟩, h2⟩
      refine ⟨h0, fun s hs hh => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | rfl
      · exact h1 s hs hh
      · exact h2.resolve_left (not_not.mpr hh)
    · rintro ⟨h0, h1⟩
      refine ⟨⟨h0, fun s hs hh => h1 s (by omega) hh⟩, ?_⟩
      by_cases hh : X.hit m i
      · exact Or.inr (h1 m (by omega) hh)
      · exact Or.inl hh

/-! ## Codes -/

/-- The build code of any node carrying data (`some (L, d, p)`) is nonzero, so `0` is reserved for "no data". -/
theorem epCode_some_ne {D L d : ℕ} (p : Option (Fin D)) :
    TriangleEpochParts.epCode (some (L, d, p)) ≠ 0 := by
  simp [TriangleEpochParts.epCode]

/-- For a code of data with leader `L`, `matchL` against the code of `x` holds iff `x` carries data with the same leader `L` (with some depth and parent port). -/
theorem matchL_some {D L d : ℕ} {p : Option (Fin D)} (x : TriangleEpochParts.EpData D) :
    matchL (TriangleEpochParts.epCode (some (L, d, p))) (TriangleEpochParts.epCode x) = true ↔
      ∃ d' p', x = some (L, d', p') := by
  rcases x with _ | ⟨L', d', p'⟩
  · simp [matchL, TriangleEpochParts.epCode]
  · constructor
    · intro h
      simp only [matchL, TriangleEpochParts.epCode, leaderOf, Nat.add_sub_cancel,
        Nat.unpair_pair, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨d', p', by rw [h.2]⟩
    · rintro ⟨d'', p'', h⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp [matchL, TriangleEpochParts.epCode, leaderOf]

/-- If the initial flag of the code of `x` is raised, then `x` carries data `some (L, d, p)` with depth `d < N`, and the degree is `≤ N`. -/
theorem initF_true {D N deg : ℕ} (x : TriangleEpochParts.EpData D) :
    initF N (TriangleEpochParts.epCode x) deg = true →
      ∃ L d p, x = some (L, d, p) ∧ d < N ∧ deg ≤ N := by
  rcases x with _ | ⟨L, d, p⟩
  · simp [initF, TriangleEpochParts.epCode]
  · intro h
    simp only [initF, TriangleEpochParts.epCode, depthOf, Nat.add_sub_cancel, Nat.unpair_pair,
      Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨L, d, p, rfl, h.1.2, h.2⟩

/-- Converse of `initF_true`: data with depth `d < N` at a node of degree `≤ N` raises the initial flag. -/
theorem initF_of {D N deg L d : ℕ} {p : Option (Fin D)} (hd : d < N) (hdeg : deg ≤ N) :
    initF N (TriangleEpochParts.epCode (some (L, d, p))) deg = true := by
  simp [initF, TriangleEpochParts.epCode, depthOf, hd, hdeg]

/-! ## Depth, degree and schedule facts -/

/-- Under `EpInv`, if agent `i` holds data `(L, d, p)`, then for every `m ≤ d` some agent holds data with the same leader `L` and depth `d - m` (walk `m` parent steps up the tree). -/
theorem ancestor (w : MobilityMatters.Assemble.GraphAgents.GraphAgentInstance) {k : ℕ}
    {home : Fin k → Fin w.n} {lab : Fin k → ℕ} {dat : Fin k → TriangleEpochParts.EpData w.D}
    (hinv : TriangleEpochParts.EpInv w home lab dat)
    {i : Fin k} {L d : ℕ} {p : Option (Fin w.D)} (hi : dat i = some (L, d, p)) :
    ∀ m, m ≤ d → ∃ i' p', dat i' = some (L, d - m, p') := by
  intro m
  induction m with
  | zero => intro _; exact ⟨i, p, by simpa using hi⟩
  | succ m ih =>
    intro hm
    obtain ⟨i', p', hi'⟩ := ih (by omega)
    obtain ⟨hroot, -, hpar⟩ := hinv i' L (d - m) p' hi'
    cases p' with
    | none => exact absurd (hroot.mp rfl) (by omega)
    | some q =>
      obtain ⟨-, i'', -, p'', hi''⟩ := hpar q rfl
      exact ⟨i'', p'', by rw [hi'']; congr 3⟩

/-- Under `EpInv`, the depth `d` of any agent's data is `< k`: the ancestors have pairwise distinct depths `0..d`, so there are `d + 1 ≤ k` agents. -/
theorem depth_lt (w : MobilityMatters.Assemble.GraphAgents.GraphAgentInstance) {k : ℕ}
    {home : Fin k → Fin w.n} {lab : Fin k → ℕ} {dat : Fin k → TriangleEpochParts.EpData w.D}
    (hinv : TriangleEpochParts.EpInv w home lab dat)
    {i : Fin k} {L d : ℕ} {p : Option (Fin w.D)} (hi : dat i = some (L, d, p)) : d < k := by
  have hanc := ancestor w hinv hi
  have hex : ∀ e : Fin (d + 1), ∃ i' p', dat i' = some (L, e.val, p') := by
    intro e
    obtain ⟨i', p', h⟩ := hanc (d - e.val) (by omega)
    exact ⟨i', p', by rw [h]; congr 3; omega⟩
  choose f pf hf using hex
  have hinj : Function.Injective f := by
    intro a b hab
    have h := (hf a).symm.trans (hab ▸ hf b)
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact Fin.ext h.2.1
  have := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at this
  omega

/-- Every node of the graph of the instance has degree at most `n`, since the neighbours through distinct ports are distinct nodes. -/
theorem deg_le_n (w : MobilityMatters.Assemble.GraphAgents.GraphAgentInstance) (v : Fin w.n) :
    w.G.degree v ≤ w.n := by
  have hinj : Function.Injective (fun a : Fin (w.G.degree v) =>
      w.G.nbr v ⟨a.val, lt_of_lt_of_le a.isLt (w.G.degree_le v)⟩) := by
    intro a b hab
    by_contra hne
    exact w.G.nbr_inj v _ _ a.isLt b.isLt (fun h => hne (Fin.ext (Fin.mk.inj_iff.mp h))) hab
  simpa using Fintype.card_le_of_injective _ hinj

/-- The slot `q * (2 * B) + 2 * b + c`, for a port `q < N`, a label bit `b < B` and a polarity `c < 2`, is below `2 * (N * B)` and recovers `q`, `b` and `c` by division by `2 * B`, `bitAt` and parity respectively. -/
theorem sched' {N B q b c : ℕ} (hq : q < N) (hb : b < B) (hc : c < 2) :
    q * (2 * B) + 2 * b + c < 2 * (N * B) ∧ (q * (2 * B) + 2 * b + c) / (2 * B) = q ∧
      TriangleDiscovery.bitAt B (q * (2 * B) + 2 * b + c) = b ∧
        (q * (2 * B) + 2 * b + c) % 2 = c := by
  have hs : q * (2 * B) + 2 * b + c = 2 * (q * B + b) + c := by ring
  have hdiv : (q * (2 * B) + 2 * b + c) / (2 * B) = q := by
    apply Nat.div_eq_of_lt_le
    · omega
    · have : (q + 1) * (2 * B) = q * (2 * B) + 2 * B := by ring
      omega
  refine ⟨?_, hdiv, ?_, ?_⟩
  · have h1 : (q + 1) * (2 * B) ≤ N * (2 * B) := Nat.mul_le_mul_right _ hq
    have : (q + 1) * (2 * B) = q * (2 * B) + 2 * B := by ring
    have : N * (2 * B) = 2 * (N * B) := by ring
    omega
  · rw [TriangleDiscovery.bitAt, hs, show (2 * (q * B + b) + c) / 2 = q * B + b by omega,
      Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  · rw [hs]; omega

/-- If labels are injective and below `2 ^ X.B`, agent `i` has a nonzero start code, and `q` is a port index below both the degree of the home and `X.N`, then some slot below `2 * (X.N * X.B)` is a hit for `i` at port `q`: a label bit distinguishes `i` from the target home agent, so that agent stays home in that slot. -/
theorem Ctx.hit_exists (X : Ctx) (i : Fin X.k) (hinj : Function.Injective X.lab)
    (hlabB : ∀ a, X.lab a < 2 ^ X.B) (hcd : X.cd i ≠ 0) (q : ℕ)
    (hq : q < X.w.G.degree (X.e i)) (hqN : q < X.N) :
    ∃ s < 2 * (X.N * X.B), X.hit s i ∧ s / (2 * X.B) = q := by
  have hqD : q < X.w.D := lt_of_lt_of_le hq (X.w.G.degree_le _)
  have hadj : X.w.H.Adj (X.e i) (X.w.G.nbr (X.e i) ⟨q, hqD⟩) :=
    (X.w.compat _ _).mpr ⟨⟨q, hqD⟩, hq, rfl⟩
  have hih : i ≠ X.e.symm (X.w.G.nbr (X.e i) ⟨q, hqD⟩) := by
    intro hi
    apply hadj.ne
    have := congrArg X.e hi
    rw [Equiv.apply_symm_apply] at this
    exact this
  obtain ⟨b, hb, hbit⟩ := TriangleDiscovery.exists_bit_ne (hinj.ne hih) (hlabB i) (hlabB _)
  have hc2 : (if (X.lab i).testBit b then 1 else 0) < 2 := by split_ifs <;> norm_num
  obtain ⟨h1, h2, h3, h4⟩ := sched' hqN hb hc2
  have hpol : TriangleDiscovery.pol
      (q * (2 * X.B) + 2 * b + if (X.lab i).testBit b then 1 else 0) = (X.lab i).testBit b := by
    rw [TriangleDiscovery.pol, h4]; cases (X.lab i).testBit b <;> simp
  have hpF : pF X.hD X.B (q * (2 * X.B) + 2 * b + if (X.lab i).testBit b then 1 else 0) =
      ⟨q, hqD⟩ := by
    ext; simp only [pF]; rw [h2, Nat.mod_eq_of_lt hqD]
  have htgt : X.tgt (q * (2 * X.B) + 2 * b + if (X.lab i).testBit b then 1 else 0) i =
      X.w.G.nbr (X.e i) ⟨q, hqD⟩ := by rw [Ctx.tgt, hpF]
  refine ⟨_, h1, ⟨⟨hcd, by rw [h2]; exact hq, by rw [h3, hpol]⟩, ?_⟩, h2⟩
  rintro ⟨-, -, hv⟩
  rw [htgt, h3, hpol] at hv
  exact hbit hv.symm

/-- If all five fields of `enc` are below `2 ^ P`, the register has binary size at most `16 * P`. -/
theorem enc_size {c code f mask ret P : ℕ} (hc : c < 2 ^ P) (hcode : code < 2 ^ P)
    (hf : f < 2 ^ P) (hm : mask < 2 ^ P) (hr : ret < 2 ^ P) :
    Nat.size (enc c code f mask ret) ≤ 16 * P := by
  have hup : ∀ {x m m' : ℕ}, x < 2 ^ m → m ≤ m' → x < 2 ^ m' :=
    fun hx hm => lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hm)
  have h1 := pair_lt_two_pow hm hr
  have h2 := pair_lt_two_pow (hup hf (by omega : P ≤ 2 * P)) h1
  have h3 := pair_lt_two_pow (hup hcode (by omega : P ≤ 2 * (2 * P))) h2
  have h4 := pair_lt_two_pow (hup hc (by omega : P ≤ 2 * (2 * (2 * P)))) h3
  unfold enc
  exact Nat.size_le.mpr (hup h4 (by omega))

/-- A Boolean numeral is below `2 ^ P` whenever `1 ≤ P`. -/
theorem toNat_lt_pow (b : Bool) {P : ℕ} (h : 1 ≤ P) : b.toNat < 2 ^ P :=
  lt_of_lt_of_le (by cases b <;> decide : b.toNat < 2)
    (by calc (2 : ℕ) = 2 ^ 1 := rfl
          _ ≤ 2 ^ P := Nat.pow_le_pow_right (by norm_num) h)

/-- The stored return port `X.retF t i` never exceeds `X.w.D`: it is either `0` or one plus the value of a reverse port. -/
theorem Ctx.retF_le (X : Ctx) (t : ℕ) (i : Fin X.k) : X.retF t i ≤ X.w.D := by
  unfold Ctx.retF
  split_ifs
  · have := (X.w.G.rev (X.e i) (pF X.hD X.B (t / 2))).isLt; omega
  · exact Nat.zero_le _

/-! ## The check phase -/

/-- **The check phase** ([Chand2026Triangle] §IV): sound flags, all raised for one common leader
once `n ≤ 2 ^ j`. -/
theorem exists_checkCert :
    ∃ (rule : ℕ → TRule 1) (len : ℕ → ℕ) (C : ℕ), CheckCert rule len C := by
  refine ⟨fun j => ckRule (2 ^ j) (2 * j + 2) (4 * (2 ^ j * (2 * j + 2))),
    fun j => 4 * (2 ^ j * (2 * j + 2)) + 1, 600, ?_⟩
  unfold CheckCert
  refine ⟨fun j => ?_, ?_⟩
  · show 4 * (2 ^ j * (2 * j + 2)) + 1 ≤ 600 * (2 ^ j * j ^ 2) + 600
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · norm_num
    · have h1 : 2 * j + 2 ≤ 4 * j ^ 2 := by nlinarith
      have h2 : 2 ^ j * (2 * j + 2) ≤ 2 ^ j * (4 * j ^ 2) := Nat.mul_le_mul_left _ h1
      have h3 : 2 ^ j * (4 * j ^ 2) = 4 * (2 ^ j * j ^ 2) := by ring
      omega
  intro j w k R dat hn hbij hinv h0
  dsimp only
  have hD : 0 < w.D := TriangleDiscovery.D_pos w R.hconn hn
  let e : Fin k ≃ Fin w.n := Equiv.ofBijective (R.pos 0) hbij
  let X : Ctx := ⟨w, k, e, R.lab, fun i => TriangleEpochParts.epCode (dat i), hD, 2 ^ j,
    2 * j + 2⟩
  have h0l : ∀ i, R.lt 0 i = X.LF 0 i := fun i => by rw [h0 i]; simp [X, Ctx.LF]
  have hrun := X.run (4 * (2 ^ j * (2 * j + 2))) R (fun i => rfl) h0l
  have hT := hrun _ le_rfl
  have hTe : (4 * (2 ^ j * (2 * j + 2))) % 2 = 0 := by omega
  have hdiv : 4 * (2 ^ j * (2 * j + 2)) / 2 = 2 * (2 ^ j * (2 * j + 2)) := by omega
  have hpT : ∀ i, X.posF (4 * (2 ^ j * (2 * j + 2))) i = X.e i := fun i => by
    simp [Ctx.posF, hTe]
  let flag : Fin k → Bool := fun i => X.flagF i (2 * (2 ^ j * (2 * j + 2))) &&
    decide (∀ q < w.G.degree (e i), (X.maskF i (2 * (2 ^ j * (2 * j + 2)))).testBit q = true)
  have hfin : ∀ i, R.pos (4 * (2 ^ j * (2 * j + 2)) + 1) i = R.pos 0 i ∧
      R.lt (4 * (2 ^ j * (2 * j + 2)) + 1) i =
        TrianglePhases.phaseLight w.D (chkCode (dat i) (flag i)) (some (R.lab i)) := by
    intro i
    have hpf : R.pos (4 * (2 ^ j * (2 * j + 2))) = X.posF _ := funext hT.1
    have hlf : R.lt (4 * (2 ^ j * (2 * j + 2))) = X.LF _ := funext hT.2
    have hk := X.key (4 * (2 ^ j * (2 * j + 2))) (4 * (2 ^ j * (2 * j + 2))) i
    refine ⟨?_, ?_⟩
    · rw [(R.hstep _ i).1, hpf, hlf]
      beta_reduce
      rw [hk, hpT]
      simp [core, tStepTo]
      rfl
    · rw [(R.hstep _ i).2, hpf, hlf]
      beta_reduce
      rw [hk, hpT, Ctx.label_LF]
      simp only [core, ite_true, TrianglePhases.phaseLight, chkCode, hdiv]
      rfl
  have hLg : 1 ≤ Nat.log2 w.n := (Nat.le_log2 (by omega)).mpr (by simpa using hn)
  have hcode : ∀ i, TriangleEpochParts.epCode (dat i) <
      2 ^ (16 * (w.D + Nat.log2 w.n) + 16) :=
    fun i => Nat.size_le.mp (epCode_size_le w (R.pos 0) R.lab dat hinv R.hkn R.hlabk i)
  have hX1 : w.D ≤ w.D * (j + Nat.log2 w.n) := Nat.le_mul_of_pos_right _ (by omega)
  have hX2 : j + Nat.log2 w.n ≤ w.D * (j + Nat.log2 w.n) := Nat.le_mul_of_pos_left _ hD
  have hTlt : 4 * (2 ^ j * (2 * j + 2)) < 2 ^ (3 * j + 4) := by
    have h1 : 2 * j + 2 < 2 ^ (2 * j + 2) := Nat.lt_two_pow_self
    have h2 : 2 ^ j * (2 * j + 2) < 2 ^ j * 2 ^ (2 * j + 2) :=
      Nat.mul_lt_mul_of_pos_left h1 (by positivity)
    have h3 : 2 ^ (3 * j + 4) = 4 * (2 ^ j * 2 ^ (2 * j + 2)) := by ring
    omega
  have hup : ∀ {x m m' : ℕ}, x < 2 ^ m → m ≤ m' → x < 2 ^ m' :=
    fun hx hm => lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hm)
  obtain ⟨P, hP⟩ : ∃ P, P = 17 * w.D + 16 * Nat.log2 w.n + 3 * j + 20 := ⟨_, rfl⟩
  have hDP : w.D < 2 ^ P := hup Nat.lt_two_pow_self (by omega)
  have hmask : ∀ i m, X.maskF i m < 2 ^ w.D := X.maskF_lt
  have hretle : ∀ t i, X.retF t i ≤ w.D := X.retF_le
  refine ⟨?_, fun i => (hfin i).1, flag, fun i => (hfin i).2, ?_, ?_⟩
  · intro t ht i
    rcases Nat.eq_zero_or_pos t with rfl | htp
    · rw [h0 i]
      have := epCode_size_le w (R.pos 0) R.lab dat hinv R.hkn R.hlabk i
      simp only [TrianglePhases.phaseLight]
      omega
    · rcases Nat.lt_or_ge t (4 * (2 ^ j * (2 * j + 2)) + 1) with htT | htT
      · rw [(hrun t (by omega)).2 i]
        simp only [Ctx.LF, htp.ne', ite_false, mkL]
        refine le_trans (enc_size (P := P) ?_ ?_ ?_ ?_ ?_) ?_
        · exact hup (show t < 2 ^ (3 * j + 4) by omega) (by omega)
        · exact hup (hcode i) (by omega)
        · exact toNat_lt_pow _ (by omega)
        · exact hup (hmask i _) (by omega)
        · exact lt_of_le_of_lt (hretle t i) hDP
        · omega
      · have htt : t = 4 * (2 ^ j * (2 * j + 2)) + 1 := by omega
        subst htt
        rw [(hfin i).2]
        simp only [TrianglePhases.phaseLight, chkCode]
        have h1 := pair_lt_two_pow (hup (hcode i) (show _ ≤ P by omega))
          (toNat_lt_pow (flag i) (show 1 ≤ P by omega))
        have h2 := Nat.size_le.mpr h1
        omega
  · intro i hf
    have hf' : X.flagF i (2 * (2 ^ j * (2 * j + 2))) = true ∧
        ∀ q < w.G.degree (e i), (X.maskF i (2 * (2 ^ j * (2 * j + 2)))).testBit q = true := by
      simpa [flag] using hf
    obtain ⟨hfl, hall⟩ := hf'
    obtain ⟨hinit, hmatch⟩ := (X.flagF_true i _).mp hfl
    obtain ⟨L, d, p, hdat, hd, -⟩ := initF_true (dat i) hinit
    refine ⟨L, d, p, hdat, hd, fun q hq => ?_⟩
    obtain ⟨s, hs, hh, hsq⟩ := (X.maskF_testBit i q.val _).mp (hall q.val hq)
    refine ⟨X.e.symm (X.tgt s i), ?_, ?_⟩
    · show X.e (X.e.symm (X.tgt s i)) = w.G.nbr (X.e i) q
      rw [Equiv.apply_symm_apply, Ctx.tgt]
      congr 1
      ext
      show s / (2 * X.B) % X.w.D = q.val
      rw [hsq, Nat.mod_eq_of_lt q.isLt]
    · have hm := hmatch s hs hh
      change matchL (TriangleEpochParts.epCode (dat i))
        (TriangleEpochParts.epCode (dat (X.e.symm (X.tgt s i)))) = true at hm
      rw [hdat] at hm
      exact (matchL_some _).mp hm
  · rintro hnN ⟨L, hL⟩ i
    have hkN : k ≤ 2 ^ j := R.hkn ▸ hnN
    have hlabB : ∀ a, R.lab a < 2 ^ (2 * j + 2) := by
      intro a
      have h1 := R.hlabk a
      have h2 : k ^ 2 ≤ 2 ^ j * 2 ^ j := by rw [sq]; exact Nat.mul_le_mul hkN hkN
      have h3 : 2 ^ (2 * j + 2) = 4 * (2 ^ j * 2 ^ j) := by ring
      have h4 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      have h5 : 2 ^ j ≤ 2 ^ j * 2 ^ j := Nat.le_mul_of_pos_right _ h4
      omega
    have hcd : ∀ a, X.cd a ≠ 0 := fun a => by
      obtain ⟨d, p, h⟩ := hL a
      show TriangleEpochParts.epCode (dat a) ≠ 0
      rw [h]; exact epCode_some_ne p
    obtain ⟨d, p, hdi⟩ := hL i
    have hdk : d < k := depth_lt w hinv hdi
    have hdeg : w.G.degree (e i) ≤ 2 ^ j := (deg_le_n w _).trans hnN
    have hinit : initF X.N (X.cd i) (X.w.G.degree (X.e i)) = true := by
      show initF (2 ^ j) (TriangleEpochParts.epCode (dat i)) (w.G.degree (e i)) = true
      rw [hdi]; exact initF_of (by omega) hdeg
    have hfl : X.flagF i (2 * (2 ^ j * (2 * j + 2))) = true := by
      refine (X.flagF_true i _).mpr ⟨hinit, fun s _ _ => ?_⟩
      show matchL (TriangleEpochParts.epCode (dat i))
        (TriangleEpochParts.epCode (dat (X.e.symm (X.tgt s i)))) = true
      rw [hdi]
      obtain ⟨d', p', h'⟩ := hL (X.e.symm (X.tgt s i))
      exact (matchL_some _).mpr ⟨d', p', h'⟩
    have hall : ∀ q < w.G.degree (e i),
        (X.maskF i (2 * (2 ^ j * (2 * j + 2)))).testBit q = true := by
      intro q hq
      obtain ⟨s, hs, hh, hsq⟩ :=
        X.hit_exists i R.hlab hlabB (hcd i) q hq (show q < 2 ^ j by omega)
      exact (X.maskF_testBit i q _).mpr ⟨s, hs, hh, hsq⟩
    show (X.flagF i _ && decide _) = true
    rw [hfl, Bool.true_and, decide_eq_true_eq]
    exact hall

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleVerifyCheck
