module

public import MobilityMatters.Survey.ScatteringAmoebots.Models.Silbot
public import MobilityMatters.Survey.ScatteringAmoebots.Shared.SelfNe

@[expose] public section

/-!
# Hub task 948, piece of #2003: non-reversing responses, mixed case

Part of the proof that no oblivious one-hop SILBOT program scatters every admitted start of
three contracted particles (rows `obligation_lb_Navarra2025Scattering_silbot_0` and
`obligation_optimal_time_silbot`). Task #2003 (`Rows/SilbotRemaining/NonReversing.lean`) splits
`nonreversing_fails` by whether the one-neighbour responses `f` are mixed.

| source | Lean name | status |
|---|---|---|
| [Navarra2025Scattering] Thm 4 (PDF p. 5), case of #948: one-neighbour responses that move away, never reverse, and turn both ways | `nonreversing_mixed_fails` | PROVED (piece; the rows are assembled in `Rows/SilbotRemaining.lean`) |
| combinatorics of the mixed maps (#2003 enumeration) | `NRM.key` | PROVED |

Proof (hub task 2004; adversary found by the #2003 state-graph search). From the hypotheses,
some `a` has `f a = a + 2` and `f (a + 2) = a` (`NRM.key`), and some `b` has `f b = b + 4`.
Particles `P0`, `P1`, `P2` (indices `0`, `1`, `2`) start contracted at `(0,0)`, `(1,-3)`, `(0,-2)`
with the fixed orientations `⟨4 - a, false⟩`, `⟨2 - b, false⟩`, `⟨5 - a, false⟩`. One period of
16 events (`NRM.evAt`): `P1` and `P2` look (each sees only the other) and expand East and North,
`P2` contracts, `P0` and `P2` look (each sees only the other) and expand East and South-East,
then all expanded particles contract (forced). The looks of expanded particles are taken while
they are expanded, so their decisions are irrelevant (`Silbot.contract_forced`). After a period the
start is translated by `(1,0)` (`NRM.S0 z` at time `16 z`). At every time the support holds two
adjacent nodes (two adjacent heads, or the head and tail of an expanded particle), so `scatterAt`
never holds. The run is phased (`NRM.pending`, `NRM.tab`) and fair (`NRM.fair`).
-/

namespace MobilityMatters.Survey.ScatteringAmoebots.RowsSilbotRemaining

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter
open MobilityMatters.Survey.ScatteringAmoebots.Models

/-! ## The mixed maps -/

/-- Case split on `b` relative to `a` in `ZMod 6`: either `b` is one of `a`, `a + 2`,
`a + 4`, or `b + 4 = a' + 2 + 3` for some `a'` in `{a, a + 2, a + 4}` (the shape to which
the non-reversal hypothesis `hnr` applies). Used in `NRM.key` only in the branch where the
responses at both `a + 2` and `a + 4` are `+2`, to rule out every position of the `+4`
witness `b`. -/
theorem NRM.cover : ∀ a b : ZMod 6, b = a ∨ b = a + 2 ∨ b = a + 4 ∨ b + 4 = a + 2 + 3 ∨
    b + 4 = a + 2 + 2 + 3 ∨ b + 4 = a + 4 + 2 + 3 := by decide

/-- The two offsets `+2` and `+4` are distinct in `ZMod 6`. Used in `NRM.key` to
reject a witness `b` equal to `a`, `a + 2` or `a + 4` when the responses there are
`+2` and the response at `b` is `+4`. -/
theorem NRM.ne24 : ∀ a : ZMod 6, a + 2 ≠ a + 4 := by decide
/-- Adding `4` twice to `a` in `ZMod 6` gives `a + 2` (since `4 + 4 = 8 = 2 mod 6`).
Used in `NRM.key` for the witness `a + 2`: a `+4` response at `a + 4` gives
`f (a + 4) = a + 4 + 4 = a + 2`. -/
theorem NRM.z44 : ∀ a : ZMod 6, a + 4 + 4 = a + 2 := by decide
/-- Adding `2` then `4` to `a` in `ZMod 6` returns to `a` (since `2 + 4 = 6 = 0 mod 6`).
Used in `NRM.key` when the response at `a + 2` is `+4`: it then sends `a + 2` back to `a`. -/
theorem NRM.z24 : ∀ a : ZMod 6, a + 2 + 4 = a := by decide
/-- Adding `2` twice to `a` in `ZMod 6` gives `a + 4`. Used in `NRM.key` to rewrite
the argument `a + 2 + 2` arising from a `+2` response at `a + 2` as `a + 4`. -/
theorem NRM.z22 : ∀ a : ZMod 6, a + 2 + 2 = a + 4 := by decide
/-- Adding `2 + 2 + 3` to `a` in `ZMod 6` is the same as adding `4 + 3` (both add `7`).
Used in `NRM.key` to exhibit a reversal: a `+2` response at `a + 2` and a `+3`
response at `a + 4` would give `f (a + 4) = f (a + 2) + 3`, contrary to non-reversal. -/
theorem NRM.z23 : ∀ a : ZMod 6, a + 2 + 2 + 3 = a + 4 + 3 := by decide

/-- Every mixed non-reversing map turns left at some `a` and right at `a + 2`. -/
theorem NRM.key (f : ZMod 6 → ZMod 6)
    (haway : ∀ a, f a = a + 2 ∨ f a = a + 3 ∨ f a = a + 4)
    (hnr : ∀ a b, f b ≠ f a + 3)
    (hmix : (∃ a, f a = a + 2) ∧ ∃ b, f b = b + 4) :
    ∃ a, f a = a + 2 ∧ f (a + 2) = a := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hmix
  rcases haway (a + 2) with h2 | h2 | h2
  · rcases haway (a + 4) with h4 | h4 | h4
    · exfalso
      rcases NRM.cover a b with hb' | hb' | hb' | hb' | hb' | hb'
      · rw [hb', ha] at hb; exact NRM.ne24 a hb
      · rw [hb', h2] at hb; exact NRM.ne24 (a + 2) hb
      · rw [hb', h4] at hb; exact NRM.ne24 (a + 4) hb
      · exact hnr a b (by rw [hb, ha, hb'])
      · exact hnr (a + 2) b (by rw [hb, h2, hb'])
      · exact hnr (a + 4) b (by rw [hb, h4, hb'])
    · exact (hnr (a + 2) (a + 4) (by rw [h4, h2, NRM.z23 a])).elim
    · refine ⟨a + 2, h2, ?_⟩
      rw [NRM.z22 a, h4, NRM.z44 a]
  · exact (hnr a (a + 2) (by rw [h2, ha])).elim
  · exact ⟨a, ha, by rw [h2, NRM.z24 a]⟩

/-! ## Lattice helpers -/

/-- The direction vector for direction `0` is `(1, 0)`: one step East. Used in `NRM.main`
to compute the East expansion targets of particles `1` and `0`. -/
theorem NRM.d0 : Matter.dirVec 0 = (1, 0) := rfl
/-- The direction vector for direction `1` is `(0, 1)`: one step North. Used in `NRM.main`
to compute the North expansion target of particle `2` and the port to particle `0`. -/
theorem NRM.d1 : Matter.dirVec 1 = (0, 1) := rfl
/-- The direction vector for direction `2` is `(-1, 1)`: one step North-West. Used in
`NRM.main` for the port from particle `1` to particle `2`. -/
theorem NRM.d2 : Matter.dirVec 2 = (-1, 1) := rfl
/-- The direction vector for direction `4` is `(0, -1)`: one step South. Used in `NRM.main`
for the port from particle `0` to particle `2`. -/
theorem NRM.d4 : Matter.dirVec 4 = (0, -1) := rfl
/-- The direction vector for direction `5` is `(1, -1)`: one step South-East. Used in
`NRM.main` for the port from particle `2` to particle `1` and for its South-East
expansion target. -/
theorem NRM.d5 : Matter.dirVec 5 = (1, -1) := rfl

/-- Adding a coordinate pair `(dx, dy)` to a node `(x, y)` adds the coordinates
componentwise. Used in `NRM.main` to check the port and expansion-target equations
for the three particles. -/
theorem NRM.mk_add (x y dx dy : ℤ) : ((x, y) : Matter.Node) + (dx, dy) = (x + dx, y + dy) := rfl

/-- No direction has the zero vector: each of the six hexagonal steps in `Matter.dirVec` is a nonzero lattice step, so a node is never its own neighbour in a given direction. -/
theorem NRM.dirVec_ne_zero : ∀ d : ZMod 6, Matter.dirVec d ≠ 0 := by decide

/-- The direction vector determines the direction: if `d` and `e` in `ZMod 6` have the same `Matter.dirVec`, then `d = e`. Used in `NRM.port_unique` to turn equality of neighbour nodes into equality of local ports. -/
theorem NRM.dirVec_inj : ∀ d e : ZMod 6, Matter.dirVec d = Matter.dirVec e → d = e := by
  decide

/-- Every direction vector has both coordinates and their sum in `{-1, 0, 1}`. The coordinate bounds bound the displacement in `x` and `y`; the sum bound bounds the displacement in the third hexagonal lattice coordinate. Used in `NRM.far` to exclude neighbours separated by `2` or more in any of these coordinates. -/
theorem NRM.dir_bd : ∀ e : ZMod 6, -1 ≤ (Matter.dirVec e).1 ∧ (Matter.dirVec e).1 ≤ 1 ∧
    -1 ≤ (Matter.dirVec e).2 ∧ (Matter.dirVec e).2 ≤ 1 ∧
    -1 ≤ (Matter.dirVec e).1 + (Matter.dirVec e).2 ∧
    (Matter.dirVec e).1 + (Matter.dirVec e).2 ≤ 1 := by
  decide

/-- For a fixed local orientation `o`, `o.toGlobal` is injective: equality of the global directions obtained from local ports `d` and `e` implies `d = e`. The hypothesis `h` is that equality of global directions. -/
theorem NRM.toGlobal_inj (o : Matter.LocalOrientation) {d e : ZMod 6}
    (h : o.toGlobal d = o.toGlobal e) : d = e := by
  unfold Matter.LocalOrientation.toGlobal at h
  split_ifs at h
  · exact sub_right_injective h
  · exact add_left_cancel h

/-- For the unflipped orientation `⟨r, false⟩`, the global direction of local port `d` is the rotation `r + d` in `ZMod 6`; there is no reflection. Used to discharge the global-direction hypotheses in `nonreversing_mixed_fails`. -/
theorem NRM.tg_pos (r d : ZMod 6) : Matter.LocalOrientation.toGlobal ⟨r, false⟩ d = r + d := by
  simp [Matter.LocalOrientation.toGlobal]

/-- Rotation identities for the orientations used at the three starts, `4 - a`, `2 - a` and `5 - a`: each sends its base port (`a`, resp. `a`, resp. `a`) to `4`, `2` and `5`, and the shifted ports `a + 2` (resp. `a + 4`, resp. `a + 2`) to `0`, `0` and `1`. Used, with `NRM.tg_pos`, in `nonreversing_mixed_fails`. -/
theorem NRM.zm : ∀ a : ZMod 6, 4 - a + a = 4 ∧ 4 - a + (a + 2) = 0 ∧ 2 - a + a = 2 ∧
    2 - a + (a + 4) = 0 ∧ 5 - a + a = 5 ∧ 5 - a + (a + 2) = 1 := by
  decide

/-- A node is not its own neighbour; a thin application of the shared
`Shared.node_ne_add_dirVec` (hub task 4967). -/
theorem NRM.self_ne (x : Matter.Node) (e : ZMod 6) : x ≠ x + Matter.dirVec e :=
  MobilityMatters.Survey.ScatteringAmoebots.Shared.node_ne_add_dirVec x e

/-- Only the port `a` of `o` leads from `x` to `y`. -/
theorem NRM.port_unique (o : Matter.LocalOrientation) (x y : Matter.Node) (a e : ZMod 6)
    (he : e ≠ a) (hy : y = x + Matter.dirVec (o.toGlobal a)) :
    y ≠ x + Matter.dirVec (o.toGlobal e) := by
  rw [hy]
  intro h
  exact he (NRM.toGlobal_inj o (NRM.dirVec_inj _ _ (add_left_cancel h))).symm

/-- Nodes far apart in one of the three lattice coordinates are not neighbours. -/
theorem NRM.far (p q : Matter.Node)
    (h : 2 ≤ q.1 - p.1 ∨ 2 ≤ p.1 - q.1 ∨ 2 ≤ q.2 - p.2 ∨ 2 ≤ p.2 - q.2 ∨
      2 ≤ (q.1 - p.1) + (q.2 - p.2) ∨ 2 ≤ (p.1 - q.1) + (p.2 - q.2)) (e : ZMod 6) :
    q ≠ p + Matter.dirVec e := by
  have hb := NRM.dir_bd e
  intro hh
  have h1 := congrArg Prod.fst hh
  have h2 := congrArg Prod.snd hh
  simp only [Prod.fst_add, Prod.snd_add] at h1 h2
  omega

/-! ## Configurations of three particles -/

/-- The three-particle shape assignment: particle `0` has shape `x`, particle `1` has shape `y` and particle `2` has shape `w`. Every periodic shape `NRM.S0`, `NRM.S3`, `NRM.S4`, and so on, is stated through this assignment. -/
def NRM.cfg (x y w : Silbot.Shape) : Fin 3 → Silbot.Shape
  | 0 => x
  | 1 => y
  | 2 => w

/-- Updating the shape of particle `0` in `NRM.cfg x y w` replaces exactly the first component: the result is `NRM.cfg v y w`, with the shapes of particles `1` and `2` unchanged. -/
theorem NRM.cfg_upd0 (x y w v : Silbot.Shape) :
    Function.update (NRM.cfg x y w) 0 v = NRM.cfg v y w := by
  funext i; fin_cases i <;> rfl

/-- Updating the shape of particle `1` in `NRM.cfg x y w` replaces exactly the second component: the result is `NRM.cfg x v w`, with the shapes of particles `0` and `2` unchanged. -/
theorem NRM.cfg_upd1 (x y w v : Silbot.Shape) :
    Function.update (NRM.cfg x y w) 1 v = NRM.cfg x v w := by
  funext i; fin_cases i <;> rfl

/-- Updating the shape of particle `2` in `NRM.cfg x y w` replaces exactly the third component: the result is `NRM.cfg x y v`, with the shapes of particles `0` and `1` unchanged. -/
theorem NRM.cfg_upd2 (x y w v : Silbot.Shape) :
    Function.update (NRM.cfg x y w) 2 v = NRM.cfg x y v := by
  funext i; fin_cases i <;> rfl

/-- The shapes of one period, for the translation `z`. -/
def NRM.S0 (z : ℤ) : Fin 3 → Silbot.Shape :=
  NRM.cfg ⟨(z, 0), none⟩ ⟨(z + 1, -3), none⟩ ⟨(z, -2), none⟩
/-- The shape after particle `1` expands East in a period translated by `z`: particle `0` is contracted at `(z, 0)`, particle `1` has head `(z + 1, -3)` and tail `(z + 2, -3)`, and particle `2` is contracted at `(z, -2)`. -/
def NRM.S3 (z : ℤ) : Fin 3 → Silbot.Shape :=
  NRM.cfg ⟨(z, 0), none⟩ ⟨(z + 1, -3), some (z + 1 + 1, -3)⟩ ⟨(z, -2), none⟩
/-- The shape after particle `2` also expands North: particle `0` is contracted at `(z, 0)`, particle `1` has head `(z + 1, -3)` and tail `(z + 2, -3)`, and particle `2` has head `(z, -2)` and tail `(z, -1)`. This is the shape from which the forced contraction of particle `2` produces `NRM.S6`. -/
def NRM.S4 (z : ℤ) : Fin 3 → Silbot.Shape :=
  NRM.cfg ⟨(z, 0), none⟩ ⟨(z + 1, -3), some (z + 1 + 1, -3)⟩ ⟨(z, -2), some (z, -1)⟩
/-- The shape after particle `2` contracts from `NRM.S4`: particle `0` is contracted at `(z, 0)`, particle `1` has head `(z + 1, -3)` and tail `(z + 1 + 1, -3)`, and particle `2` is contracted at its former tail `(z, -1)`. This is the shape from which particles `0` and `2` look in the next phase of the period. -/
def NRM.S6 (z : ℤ) : Fin 3 → Silbot.Shape :=
  NRM.cfg ⟨(z, 0), none⟩ ⟨(z + 1, -3), some (z + 1 + 1, -3)⟩ ⟨(z, -1), none⟩
/-- The shape after particle `0` expands East from `NRM.S6`: particle `0` has head `(z, 0)` and tail `(z + 1, 0)`, particle `1` has head `(z + 1, -3)` and tail `(z + 1 + 1, -3)`, and particle `2` is contracted at `(z, -1)`. This is the shape from which particle `2` expands South-East to give `NRM.S11`. -/
def NRM.S9 (z : ℤ) : Fin 3 → Silbot.Shape :=
  NRM.cfg ⟨(z, 0), some (z + 1, 0)⟩ ⟨(z + 1, -3), some (z + 1 + 1, -3)⟩ ⟨(z, -1), none⟩
/-- The shape after particle `2` expands South-East from `NRM.S9`: particle `0` has head `(z, 0)` and tail `(z + 1, 0)`, particle `1` has head `(z + 1, -3)` and tail `(z + 1 + 1, -3)`, and particle `2` has head `(z, -1)` and tail `(z + 1, -2)`. This is the shape from which particle `0` contracts to give `NRM.S13`. -/
def NRM.S11 (z : ℤ) : Fin 3 → Silbot.Shape :=
  NRM.cfg ⟨(z, 0), some (z + 1, 0)⟩ ⟨(z + 1, -3), some (z + 1 + 1, -3)⟩
    ⟨(z, -1), some (z + 1, -2)⟩
/-- The shape after particle `0` contracts from `NRM.S11`: particle `0` is contracted at its former tail `(z + 1, 0)`, particle `1` has head `(z + 1, -3)` and tail `(z + 1 + 1, -3)`, and particle `2` has head `(z, -1)` and tail `(z + 1, -2)`. This is the shape from which particle `1` contracts to give `NRM.S15`. -/
def NRM.S13 (z : ℤ) : Fin 3 → Silbot.Shape :=
  NRM.cfg ⟨(z + 1, 0), none⟩ ⟨(z + 1, -3), some (z + 1 + 1, -3)⟩ ⟨(z, -1), some (z + 1, -2)⟩
/-- The shape after particle `1` contracts from `NRM.S13`: particle `0` is contracted at `(z + 1, 0)`, particle `1` is contracted at its former tail `(z + 1 + 1, -3)`, and particle `2` has head `(z, -1)` and tail `(z + 1, -2)`. Particle `2` then contracts to `(z + 1, -2)`, giving `NRM.S0 (z + 1)`, so the period translates the start by `(1, 0)`. -/
def NRM.S15 (z : ℤ) : Fin 3 → Silbot.Shape :=
  NRM.cfg ⟨(z + 1, 0), none⟩ ⟨(z + 1 + 1, -3), none⟩ ⟨(z, -1), some (z + 1, -2)⟩

/-- The start: three contracted particles at `(0,0)`, `(1,-3)`, `(0,-2)`. -/
abbrev NRM.world : MatterInstance :=
  { (lineInstance 3) with
    n := 3
    init := NRM.S0 0
    sources := ∅
    colour := fun _ => false }

/-- The orientation assignment for the three particles: particle `0` has orientation `oA`, particle `1` has orientation `oB` and particle `2` has orientation `oC`. Used by `NRM.run` for every period and by the main proof for the looks at the starts. -/
def NRM.ori (oA oB oC : Matter.LocalOrientation) : Fin 3 → Matter.LocalOrientation
  | 0 => oA
  | 1 => oB
  | 2 => oC

/-! ## The schedule -/

/-- The 16 events of one period. -/
def NRM.evAt : ℕ → Silbot.Event (Fin 3)
  | 0 => .look 1 | 1 => .look 2 | 2 => .move 1 | 3 => .move 2
  | 4 => .look 2 | 5 => .move 2 | 6 => .look 0 | 7 => .look 2
  | 8 => .move 0 | 9 => .look 0 | 10 => .move 2 | 11 => .look 2
  | 12 => .move 0 | 13 => .look 1 | 14 => .move 1 | _ => .move 2

/-- Which particles hold a pending decision before the event `j` of a period. -/
def NRM.pend (j : ℕ) : Fin 3 → Bool
  | 0 => decide (j = 7 ∨ j = 8 ∨ j = 10 ∨ j = 11 ∨ j = 12)
  | 1 => decide (j = 1 ∨ j = 2 ∨ j = 14)
  | 2 => decide (j = 2 ∨ j = 3 ∨ j = 5 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨
      j = 15)

/-- The pending-decision table for one period. For every phase `j < 16` and particle `i`: a `look` at `i` starts with no pending decision for `i` and leaves one pending after the event; a `move` at `i` starts with a pending decision for `i` and leaves none after the event; and any other event leaves `i`'s pending flag unchanged. Used in `NRM.pending` and `NRM.phased` to track pending decisions through the schedule; proved by `decide`. -/
theorem NRM.tab : ∀ j < 16, ∀ i : Fin 3,
    (NRM.evAt j = .look i → NRM.pend j i = false ∧ NRM.pend ((j + 1) % 16) i = true) ∧
    (NRM.evAt j = .move i → NRM.pend j i = true ∧ NRM.pend ((j + 1) % 16) i = false) ∧
    (NRM.evAt j ≠ .look i → NRM.evAt j ≠ .move i →
      NRM.pend ((j + 1) % 16) i = NRM.pend j i) := by
  decide

/-- The periodic run with orientations `oA`, `oB` and `oC`: at time `t` it performs `NRM.evAt (t % 16)`, so the 16-event period repeats indefinitely, and its orientation assignment is `NRM.ori oA oB oC`. Used for the fairness and phasedness arguments and for the main adversary run. -/
def NRM.run (oA oB oC : Matter.LocalOrientation) : Silbot.Run (Fin 3) :=
  ⟨fun t => NRM.evAt (t % 16), NRM.ori oA oB oC⟩

/-! ## One step of the engine -/

/-- A `look` by particle `i` never changes the shape, whatever the state, program, sensing, orientations or whether `i` already has a pending decision. -/
theorem NRM.step_look_shape (st : Silbot.State (Fin 3)) (P : Silbot.Program)
    (sig : Silbot.Sensing) (o : Fin 3 → Matter.LocalOrientation) (i : Fin 3) :
    (st.step P sig o (.look i)).shape = st.shape := by
  cases h : st.pending i <;> simp [Silbot.State.step, h]

/-- When particle `i` has no pending decision (`h`), a `look` by `i` records the resolved decision for `i`: `Silbot.resolve` applied to `i`'s shape, orientation `o i` and the program's answer to the look `Silbot.look sig st.shape i (o i)`. -/
theorem NRM.step_look_pend (st : Silbot.State (Fin 3)) (P : Silbot.Program)
    (sig : Silbot.Sensing) (o : Fin 3 → Matter.LocalOrientation) (i : Fin 3)
    (h : st.pending i = none) :
    (st.step P sig o (.look i)).pending i =
      some (Silbot.resolve (st.shape i) (o i) (P (Silbot.look sig st.shape i (o i)))) := by
  simp [Silbot.State.step, h]

/-- A `look` by particle `i` leaves the pending decision of every other particle `j ≠ i` (`hij`) unchanged. -/
theorem NRM.step_look_other (st : Silbot.State (Fin 3)) (P : Silbot.Program)
    (sig : Silbot.Sensing) (o : Fin 3 → Matter.LocalOrientation) (i j : Fin 3) (hij : j ≠ i) :
    (st.step P sig o (.look i)).pending j = st.pending j := by
  cases h : st.pending i <;> simp [Silbot.State.step, h, hij]

/-- When particle `i` has pending decision `d` (`h`), a `move` by `i` updates the shape only at `i`, to `Silbot.moveShape st.shape i d`; every other particle's shape is unchanged, as expressed by `Function.update`. -/
theorem NRM.step_move_shape (st : Silbot.State (Fin 3)) (P : Silbot.Program)
    (sig : Silbot.Sensing) (o : Fin 3 → Matter.LocalOrientation) (i : Fin 3)
    (d : Silbot.Decision) (h : st.pending i = some d) :
    (st.step P sig o (.move i)).shape = Function.update st.shape i (Silbot.moveShape st.shape i d) := by
  simp [Silbot.State.step, h]

theorem NRM.step_move_pend (st : Silbot.State (Fin 3)) (P : Silbot.Program)
    (sig : Silbot.Sensing) (o : Fin 3 → Matter.LocalOrientation) (i : Fin 3)
    (h : st.pending i ≠ none) : (st.step P sig o (.move i)).pending i = none := by
  cases hd : st.pending i with
  | none => exact absurd hd h
  | some d => simp [Silbot.State.step, hd]

theorem NRM.step_move_other (st : Silbot.State (Fin 3)) (P : Silbot.Program)
    (sig : Silbot.Sensing) (o : Fin 3 → Matter.LocalOrientation) (i j : Fin 3) (hij : j ≠ i) :
    (st.step P sig o (.move i)).pending j = st.pending j := by
  cases h : st.pending i <;> simp [Silbot.State.step, h, hij]

theorem NRM.step_expand (st : Silbot.State (Fin 3)) (P : Silbot.Program)
    (sig : Silbot.Sensing) (o : Fin 3 → Matter.LocalOrientation) (i : Fin 3)
    (c : Fin 3 → Silbot.Shape) (w : Matter.Node) (hc : st.shape = c)
    (hp : st.pending i = some (.toward w)) (ht : (c i).contracted)
    (ha : Matter.lattice.Adj (c i).head w) (hf : ¬ Silbot.edgeOccupied c (c i).head w) :
    (st.step P sig o (.move i)).shape = Function.update c i ⟨(c i).head, some w⟩ := by
  rw [NRM.step_move_shape _ _ _ _ _ _ hp, hc, Silbot.expand_on_free_edge c i w ht ha hf]

theorem NRM.step_contract (st : Silbot.State (Fin 3)) (P : Silbot.Program)
    (sig : Silbot.Sensing) (o : Fin 3 → Matter.LocalOrientation) (i : Fin 3)
    (c : Fin 3 → Silbot.Shape) (w : Matter.Node) (hc : st.shape = c)
    (hp : st.pending i ≠ none) (ht : (c i).tail = some w) (hw : ¬ Silbot.occupiedAt c w) :
    (st.step P sig o (.move i)).shape = Function.update c i ⟨w, none⟩ := by
  cases hd : st.pending i with
  | none => exact absurd hd hp
  | some d => rw [NRM.step_move_shape _ _ _ _ _ _ hd, hc, Silbot.contract_forced c i w d ht hw]

/-! ## Phases and fairness of the schedule -/

theorem NRM.pending (oA oB oC : Matter.LocalOrientation) (P : Silbot.Program)
    (sig : Silbot.Sensing) (init : Fin 3 → Silbot.Shape) (t : ℕ) : ∀ i : Fin 3,
      ((NRM.run oA oB oC).state P sig init t).pending i = none ↔
        NRM.pend (t % 16) i = false := by
  induction t with
  | zero => intro i; exact ⟨fun _ => by fin_cases i <;> decide, fun _ => rfl⟩
  | succ t ih =>
    intro i
    have h16 : t % 16 < 16 := Nat.mod_lt _ (by norm_num)
    have hs : (t + 1) % 16 = (t % 16 + 1) % 16 := by omega
    have he : (NRM.run oA oB oC).ev t = NRM.evAt (t % 16) := rfl
    rw [Silbot.Run.state_succ, he, hs]
    have tb := NRM.tab (t % 16) h16 i
    have ih' := ih i
    cases hev : NRM.evAt (t % 16) with
    | idle =>
      rw [hev] at tb
      rw [show ∀ st : Silbot.State (Fin 3),
          st.step P sig (NRM.run oA oB oC).orient .idle = st from fun _ => rfl,
        tb.2.2 (fun h => by cases h) (fun h => by cases h)]
      exact ih'
    | look k =>
      rw [hev] at tb
      by_cases hik : i = k
      · rw [hik] at ih' tb ⊢
        rw [NRM.step_look_pend _ _ _ _ _ (ih'.2 (tb.1 rfl).1), (tb.1 rfl).2]
        exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
      · rw [NRM.step_look_other _ _ _ _ _ _ hik,
          tb.2.2 (fun h => hik (Silbot.Event.look.inj h).symm) (fun h => by cases h)]
        exact ih'
    | move k =>
      rw [hev] at tb
      by_cases hik : i = k
      · rw [hik] at ih' tb ⊢
        have hm := tb.2.1 rfl
        have hne : ((NRM.run oA oB oC).state P sig init t).pending k ≠ none := fun h => by
          have := ih'.1 h
          rw [hm.1] at this
          cases this
        rw [NRM.step_move_pend _ _ _ _ _ hne, hm.2]
        exact ⟨fun _ => rfl, fun _ => rfl⟩
      · rw [NRM.step_move_other _ _ _ _ _ _ hik,
          tb.2.2 (fun h => by cases h) (fun h => hik (Silbot.Event.move.inj h).symm)]
        exact ih'

theorem NRM.phased (oA oB oC : Matter.LocalOrientation) (P : Silbot.Program)
    (sig : Silbot.Sensing) (init : Fin 3 → Silbot.Shape) :
    Silbot.Phased (NRM.run oA oB oC) ((NRM.run oA oB oC).state P sig init) := by
  intro t i
  have hp := NRM.pending oA oB oC P sig init t i
  have tb := NRM.tab (t % 16) (Nat.mod_lt _ (by norm_num)) i
  have he : (NRM.run oA oB oC).ev t = NRM.evAt (t % 16) := rfl
  rw [he]
  refine ⟨fun hl => hp.2 (tb.1 hl).1, fun hm h => ?_⟩
  have := hp.1 h
  rw [(tb.2.1 hm).1] at this
  cases this

theorem NRM.fair (oA oB oC : Matter.LocalOrientation) : Silbot.Fair (NRM.run oA oB oC) := by
  intro i t
  have hev : ∀ j, (NRM.run oA oB oC).ev (16 * t + j) = NRM.evAt (j % 16) := fun j => by
    show NRM.evAt _ = _; congr 1; omega
  fin_cases i
  · exact ⟨⟨16*t+6, by omega, by simpa [NRM.evAt] using hev 6⟩,
      ⟨16*t+8, by omega, by simpa [NRM.evAt] using hev 8⟩⟩
  · exact ⟨⟨16*t, by omega, by simpa [NRM.evAt] using hev 0⟩,
      ⟨16*t+2, by omega, by simpa [NRM.evAt] using hev 2⟩⟩
  · exact ⟨⟨16*t+1, by omega, by simpa [NRM.evAt] using hev 1⟩,
      ⟨16*t+3, by omega, by simpa [NRM.evAt] using hev 3⟩⟩

/-! ## Views -/

/-- The view with one contracted neighbour at local port `a`. -/
def NRM.view (a : ZMod 6) : Silbot.View :=
  ⟨fun d => if d = a then .contracted else .empty, fun _ _ => .hidden, fun _ => false,
    fun _ _ => false⟩

theorem NRM.cell_contracted (s : Silbot.Sensing) (c : Fin 3 → Silbot.Shape)
    (j : Fin 3) (x : Matter.Node) (h : (c j).head = x) (ht : (c j).tail = none) :
    Silbot.cell s c x = .contracted := by
  simp only [Silbot.cell]
  rw [ite_eq_left ⟨j, h, ht⟩]

theorem NRM.cell_empty (c : Fin 3 → Silbot.Shape) (x : Matter.Node)
    (h : ∀ j, (c j).head ≠ x) : Silbot.cell ⟨false,false⟩ c x = .empty :=
  (Silbot.empty_readings c x (fun ⟨j, hj⟩ => h j hj) false).1

/-- A contracted neighbour at port `a`, no other head adjacent, and no particle expanded
from or into the viewer's node: the view is `NRM.view a`. -/
theorem NRM.view1 (c : Fin 3 → Silbot.Shape) (i j : Fin 3) (o : Matter.LocalOrientation)
    (a : ZMod 6)
    (hj : (c j).head = (c i).head + Matter.dirVec (o.toGlobal a)) (hjc : (c j).tail = none)
    (hother : ∀ e, e ≠ a → ∀ k, (c k).head ≠ (c i).head + Matter.dirVec (o.toGlobal e))
    (hedge : ∀ k, (c k).tail = none ∨ ((c k).head ≠ (c i).head ∧ (c k).tail ≠ some (c i).head)) :
    Silbot.look ⟨false,false⟩ c i o = NRM.view a := by
  have hE : ∀ y, ¬ Silbot.edgeOccupied c (c i).head y := by
    rintro y ⟨k, hk⟩
    rcases hedge k with h | ⟨h1, h2⟩
    · rcases hk with ⟨-, hk⟩ | ⟨-, hk⟩ <;> rw [h] at hk <;> cases hk
    · rcases hk with ⟨hk, -⟩ | ⟨-, hk⟩
      · exact h1 hk
      · exact h2 hk
  have hL : Silbot.look ⟨false,false⟩ c i o =
      ⟨fun d => Silbot.cell ⟨false,false⟩ c ((c i).neighbour o d), fun _ _ => .hidden,
        fun _ => false, fun _ _ => false⟩ := by
    simp only [Silbot.look, Bool.false_and]
    congr
    all_goals simp [hE]
  rw [hL, NRM.view]
  congr 1
  funext d
  simp only [Matter.Amp.neighbour]
  split_ifs with hd
  · subst hd
    exact NRM.cell_contracted _ c j _ hj hjc
  · exact NRM.cell_empty c _ (hother _ hd)

/-! ## Two adjacent nodes in the support -/

def NRM.Bad (c : Fin 3 → Silbot.Shape) : Prop :=
  ∃ x ∈ Silbot.support c, ∃ y ∈ Silbot.support c, Matter.lattice.Adj x y

theorem NRM.mem_head (c : Fin 3 → Silbot.Shape) (j : Fin 3) :
    (c j).head ∈ Silbot.support c := Or.inl ⟨j, rfl⟩

theorem NRM.mem_tail (c : Fin 3 → Silbot.Shape) (j : Fin 3) (x : Matter.Node)
    (h : (c j).tail = some x) : x ∈ Silbot.support c := by
  by_cases ho : Silbot.occupiedAt c x
  · exact Or.inl ho
  · exact Or.inr ⟨ho, j, h⟩

theorem NRM.bad_heads (c : Fin 3 → Silbot.Shape) (j k : Fin 3) (d : ZMod 6)
    (h : (c k).head = (c j).head + Matter.dirVec d) : NRM.Bad c :=
  ⟨_, NRM.mem_head c j, _, NRM.mem_head c k, d, h⟩

theorem NRM.bad_exp (c : Fin 3 → Silbot.Shape) (j : Fin 3) (x : Matter.Node) (d : ZMod 6)
    (h : (c j).tail = some x) (hx : x = (c j).head + Matter.dirVec d) : NRM.Bad c :=
  ⟨_, NRM.mem_head c j, _, NRM.mem_tail c j x h, d, hx⟩

/-! ## The periodic run -/

theorem NRM.main (P : Silbot.Program) (oA oB oC : Matter.LocalOrientation)
    (pA qA pB qB pC qC pC' qC' : ZMod 6)
    (hA : P (NRM.view pA) = .expand qA) (hB : P (NRM.view pB) = .expand qB)
    (hC : P (NRM.view pC) = .expand qC) (hC' : P (NRM.view pC') = .expand qC')
    (gA : oA.toGlobal pA = 4) (gA' : oA.toGlobal qA = 0)
    (gB : oB.toGlobal pB = 2) (gB' : oB.toGlobal qB = 0)
    (gC : oC.toGlobal pC = 5) (gC' : oC.toGlobal qC = 1)
    (gD : oC.toGlobal pC' = 1) (gD' : oC.toGlobal qC' = 5) :
    ∃ w : MatterInstance, w.n = 3 ∧ model_silbot.admits P w ∧ ¬ model_silbot.Solves P w := by
  have hvalid : Silbot.Valid (NRM.S0 0) := by
    refine ⟨fun i => by fin_cases i <;> trivial, fun i j hij => ⟨?_, ?_⟩⟩
    · fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | simp [NRM.S0, NRM.cfg, Prod.ext_iff]
    · intro x y hu
      fin_cases i <;> simp [Silbot.Uses, NRM.S0, NRM.cfg] at hu
  refine ⟨NRM.world, rfl, ⟨show 0 < 3 by norm_num, trivial, hvalid,
    fun j => by fin_cases j <;> rfl⟩, ?_⟩
  rintro ⟨-, hs⟩
  have hra : Silbot.Admissible Silbot.scatteringReading P NRM.world (NRM.run oA oB oC) :=
    ⟨trivial, NRM.phased oA oB oC P _ _, NRM.fair oA oB oC⟩
  obtain ⟨T, ⟨hT1, -⟩, -⟩ := hs (NRM.run oA oB oC) hra
  let s := (NRM.run oA oB oC).state P ⟨false,false⟩ (NRM.S0 0)
  have hst : ∀ t, s (t+1) =
      (s t).step P ⟨false,false⟩ (NRM.ori oA oB oC) (NRM.evAt (t % 16)) := fun t => rfl
  have round : ∀ (z : ℤ) (t : ℕ), t % 16 = 0 → (s t).shape = NRM.S0 z →
      (∀ j, j < 16 → NRM.Bad (s (t+j)).shape) ∧ (s (t+16)).shape = NRM.S0 (z+1) := by
    intro z t ht h0
    have E : ∀ j, j < 16 → s (t + j + 1) =
        (s (t+j)).step P ⟨false,false⟩ (NRM.ori oA oB oC) (NRM.evAt j) :=
      fun j hj => by have := hst (t+j); rwa [show (t+j) % 16 = j by omega] at this
    have hpn : ∀ j, j < 16 → ∀ i, (s (t+j)).pending i = none ↔ NRM.pend j i = false :=
      fun j hj i => by
        have h := NRM.pending oA oB oC P ⟨false,false⟩ (NRM.S0 0) (t+j) i
        rw [show (t+j) % 16 = j by omega] at h
        exact h
    have pz : ∀ j, j < 16 → ∀ i, NRM.pend j i = false → (s (t+j)).pending i = none :=
      fun j hj i h => (hpn j hj i).2 h
    have pn : ∀ j, j < 16 → ∀ i, NRM.pend j i = true → (s (t+j)).pending i ≠ none :=
      fun j hj i h h' => by
        have := (hpn j hj i).1 h'
        rw [h] at this
        cases this
    have e0 : s (t+1) = (s t).step P ⟨false,false⟩ (NRM.ori oA oB oC) (.look 1) :=
      E 0 (by norm_num)
    have e1 : s (t+2) = (s (t+1)).step P ⟨false,false⟩ (NRM.ori oA oB oC) (.look 2) :=
      E 1 (by norm_num)
    have e2 : s (t+3) = (s (t+2)).step P ⟨false,false⟩ (NRM.ori oA oB oC) (.move 1) :=
      E 2 (by norm_num)
    have e3 : s (t+4) = (s (t+3)).step P ⟨false,false⟩ (NRM.ori oA oB oC) (.move 2) :=
      E 3 (by norm_num)
    have e4 : s (t+5) = (s (t+4)).step P ⟨false,false⟩ (NRM.ori oA oB oC) (.look 2) :=
      E 4 (by norm_num)
    have e5 : s (t+6) = (s (t+5)).step P ⟨false,false⟩ (NRM.ori oA oB oC) (.move 2) :=
      E 5 (by norm_num)
    have e6 : s (t+7) = (s (t+6)).step P ⟨false,false⟩ (NRM.ori oA oB oC) (.look 0) :=
      E 6 (by norm_num)
    have e7 : s (t+8) = (s (t+7)).step P ⟨false,false⟩ (NRM.ori oA oB oC) (.look 2) :=
      E 7 (by norm_num)
    have e8 : s (t+9) = (s (t+8)).step P ⟨false,false⟩ (NRM.ori oA oB oC) (.move 0) :=
      E 8 (by norm_num)
    have e9 : s (t+10) = (s (t+9)).step P ⟨false,false⟩ (NRM.ori oA oB oC) (.look 0) :=
      E 9 (by norm_num)
    have e10 : s (t+11) = (s (t+10)).step P ⟨false,false⟩ (NRM.ori oA oB oC) (.move 2) :=
      E 10 (by norm_num)
    have e11 : s (t+12) = (s (t+11)).step P ⟨false,false⟩ (NRM.ori oA oB oC) (.look 2) :=
      E 11 (by norm_num)
    have e12 : s (t+13) = (s (t+12)).step P ⟨false,false⟩ (NRM.ori oA oB oC) (.move 0) :=
      E 12 (by norm_num)
    have e13 : s (t+14) = (s (t+13)).step P ⟨false,false⟩ (NRM.ori oA oB oC) (.look 1) :=
      E 13 (by norm_num)
    have e14 : s (t+15) = (s (t+14)).step P ⟨false,false⟩ (NRM.ori oA oB oC) (.move 1) :=
      E 14 (by norm_num)
    have e15 : s (t+16) = (s (t+15)).step P ⟨false,false⟩ (NRM.ori oA oB oC) (.move 2) :=
      E 15 (by norm_num)
    -- the nodes
    have Bport : ((z, -2) : Matter.Node) = (z + 1, -3) + Matter.dirVec (oB.toGlobal pB) := by
      rw [gB, NRM.d2, NRM.mk_add, Prod.mk.injEq]; omega
    have B1eq : ((z + 1 + 1, -3) : Matter.Node) =
        (z + 1, -3) + Matter.dirVec (oB.toGlobal qB) := by
      rw [gB', NRM.d0, NRM.mk_add, Prod.mk.injEq]; omega
    have Cport : ((z + 1, -3) : Matter.Node) = (z, -2) + Matter.dirVec (oC.toGlobal pC) := by
      rw [gC, NRM.d5, NRM.mk_add, Prod.mk.injEq]; omega
    have C1eq : ((z, -1) : Matter.Node) = (z, -2) + Matter.dirVec (oC.toGlobal qC) := by
      rw [gC', NRM.d1, NRM.mk_add, Prod.mk.injEq]; omega
    have Aport : ((z, -1) : Matter.Node) = (z, 0) + Matter.dirVec (oA.toGlobal pA) := by
      rw [gA, NRM.d4, NRM.mk_add, Prod.mk.injEq]; omega
    have A1eq : ((z + 1, 0) : Matter.Node) = (z, 0) + Matter.dirVec (oA.toGlobal qA) := by
      rw [gA', NRM.d0, NRM.mk_add, Prod.mk.injEq]; omega
    have Dport : ((z, 0) : Matter.Node) = (z, -1) + Matter.dirVec (oC.toGlobal pC') := by
      rw [gD, NRM.d1, NRM.mk_add, Prod.mk.injEq]; omega
    have C2eq : ((z + 1, -2) : Matter.Node) = (z, -1) + Matter.dirVec (oC.toGlobal qC') := by
      rw [gD', NRM.d5, NRM.mk_add, Prod.mk.injEq]; omega
    -- the views of the four contracted looks
    have V1 : Silbot.look ⟨false,false⟩ (NRM.S0 z) 1 (NRM.ori oA oB oC 1) = NRM.view pB := by
      refine NRM.view1 (NRM.S0 z) 1 2 (NRM.ori oA oB oC 1) pB Bport rfl ?_
        (fun k => Or.inl (by fin_cases k <;> rfl))
      intro e he k
      fin_cases k <;> simp only [NRM.S0, NRM.cfg]
      · exact NRM.far _ _ (by dsimp only; omega) _
      · exact NRM.self_ne _ _
      · exact NRM.port_unique oB _ _ pB e he Bport
    have V2 : Silbot.look ⟨false,false⟩ (NRM.S0 z) 2 (NRM.ori oA oB oC 2) = NRM.view pC := by
      refine NRM.view1 (NRM.S0 z) 2 1 (NRM.ori oA oB oC 2) pC Cport rfl ?_
        (fun k => Or.inl (by fin_cases k <;> rfl))
      intro e he k
      fin_cases k <;> simp only [NRM.S0, NRM.cfg]
      · exact NRM.far _ _ (by dsimp only; omega) _
      · exact NRM.port_unique oC _ _ pC e he Cport
      · exact NRM.self_ne _ _
    have V3 : Silbot.look ⟨false,false⟩ (NRM.S6 z) 0 (NRM.ori oA oB oC 0) = NRM.view pA := by
      refine NRM.view1 (NRM.S6 z) 0 2 (NRM.ori oA oB oC 0) pA Aport rfl ?_ ?_
      · intro e he k
        fin_cases k <;> simp only [NRM.S6, NRM.cfg]
        · exact NRM.self_ne _ _
        · exact NRM.far _ _ (by dsimp only; omega) _
        · exact NRM.port_unique oA _ _ pA e he Aport
      · intro k
        fin_cases k <;> simp [NRM.S6, NRM.cfg, Prod.ext_iff]
    have V4 : Silbot.look ⟨false,false⟩ (NRM.S6 z) 2 (NRM.ori oA oB oC 2) = NRM.view pC' := by
      refine NRM.view1 (NRM.S6 z) 2 0 (NRM.ori oA oB oC 2) pC' Dport rfl ?_ ?_
      · intro e he k
        fin_cases k <;> simp only [NRM.S6, NRM.cfg]
        · exact NRM.port_unique oC _ _ pC' e he Dport
        · exact NRM.far _ _ (by dsimp only; omega) _
        · exact NRM.self_ne _ _
      · intro k
        fin_cases k <;> simp [NRM.S6, NRM.cfg, Prod.ext_iff]
    -- pending decisions where they are known
    have q01 : (s t).pending 1 = none := pz 0 (by norm_num) 1 (by decide)
    have q12 : (s (t+1)).pending 2 = none := pz 1 (by norm_num) 2 (by decide)
    have q60 : (s (t+6)).pending 0 = none := pz 6 (by norm_num) 0 (by decide)
    have q72 : (s (t+7)).pending 2 = none := pz 7 (by norm_num) 2 (by decide)
    have n52 : (s (t+5)).pending 2 ≠ none := pn 5 (by norm_num) 2 (by decide)
    have n120 : (s (t+12)).pending 0 ≠ none := pn 12 (by norm_num) 0 (by decide)
    have n141 : (s (t+14)).pending 1 ≠ none := pn 14 (by norm_num) 1 (by decide)
    have n152 : (s (t+15)).pending 2 ≠ none := pn 15 (by norm_num) 2 (by decide)
    -- the period
    have sh1 : (s (t+1)).shape = NRM.S0 z := by rw [e0, NRM.step_look_shape, h0]
    have sh2 : (s (t+2)).shape = NRM.S0 z := by rw [e1, NRM.step_look_shape, sh1]
    have pd1 : (s (t+1)).pending 1 = some (.toward ((z + 1 + 1, -3) : Matter.Node)) := by
      rw [e0, NRM.step_look_pend _ _ _ _ _ q01, h0, V1, hB, B1eq]
      rfl
    have pd1' : (s (t+2)).pending 1 = some (.toward ((z + 1 + 1, -3) : Matter.Node)) := by
      rw [e1, NRM.step_look_other _ _ _ _ _ _ (by decide : (1 : Fin 3) ≠ 2), pd1]
    have pd2 : (s (t+2)).pending 2 = some (.toward ((z, -1) : Matter.Node)) := by
      rw [e1, NRM.step_look_pend _ _ _ _ _ q12, sh1, V2, hC, C1eq]
      rfl
    have pd2' : (s (t+3)).pending 2 = some (.toward ((z, -1) : Matter.Node)) := by
      rw [e2, NRM.step_move_other _ _ _ _ _ _ (by decide : (2 : Fin 3) ≠ 1), pd2]
    have sh3 : (s (t+3)).shape = NRM.S3 z := by
      rw [e2, NRM.step_expand _ _ _ _ _ (NRM.S0 z) _ sh2 pd1' rfl ⟨_, B1eq⟩ ?_]
      · exact NRM.cfg_upd1 _ _ _ _
      · rintro ⟨k, hk⟩
        fin_cases k <;> simp [Silbot.Uses, NRM.S0, NRM.cfg, Prod.ext_iff] at hk
    have sh4 : (s (t+4)).shape = NRM.S4 z := by
      rw [e3, NRM.step_expand _ _ _ _ _ (NRM.S3 z) _ sh3 pd2' rfl ⟨_, C1eq⟩ ?_]
      · exact NRM.cfg_upd2 _ _ _ _
      · rintro ⟨k, hk⟩
        fin_cases k <;> simp [Silbot.Uses, NRM.S3, NRM.cfg, Prod.ext_iff] at hk
    have sh5 : (s (t+5)).shape = NRM.S4 z := by rw [e4, NRM.step_look_shape, sh4]
    have sh6 : (s (t+6)).shape = NRM.S6 z := by
      rw [e5, NRM.step_contract _ _ _ _ _ (NRM.S4 z) ((z, -1) : Matter.Node) sh5 n52 rfl ?_]
      · exact NRM.cfg_upd2 _ _ _ _
      · rintro ⟨k, hk⟩
        fin_cases k <;> simp [NRM.S4, NRM.cfg, Prod.ext_iff] at hk
    have sh7 : (s (t+7)).shape = NRM.S6 z := by rw [e6, NRM.step_look_shape, sh6]
    have sh8 : (s (t+8)).shape = NRM.S6 z := by rw [e7, NRM.step_look_shape, sh7]
    have pd3 : (s (t+7)).pending 0 = some (.toward ((z + 1, 0) : Matter.Node)) := by
      rw [e6, NRM.step_look_pend _ _ _ _ _ q60, sh6, V3, hA, A1eq]
      rfl
    have pd3' : (s (t+8)).pending 0 = some (.toward ((z + 1, 0) : Matter.Node)) := by
      rw [e7, NRM.step_look_other _ _ _ _ _ _ (by decide : (0 : Fin 3) ≠ 2), pd3]
    have pd4 : (s (t+8)).pending 2 = some (.toward ((z + 1, -2) : Matter.Node)) := by
      rw [e7, NRM.step_look_pend _ _ _ _ _ q72, sh7, V4, hC', C2eq]
      rfl
    have sh9 : (s (t+9)).shape = NRM.S9 z := by
      rw [e8, NRM.step_expand _ _ _ _ _ (NRM.S6 z) _ sh8 pd3' rfl ⟨_, A1eq⟩ ?_]
      · exact NRM.cfg_upd0 _ _ _ _
      · rintro ⟨k, hk⟩
        fin_cases k <;> simp [Silbot.Uses, NRM.S6, NRM.cfg, Prod.ext_iff] at hk
    have pd4' : (s (t+9)).pending 2 = some (.toward ((z + 1, -2) : Matter.Node)) := by
      rw [e8, NRM.step_move_other _ _ _ _ _ _ (by decide : (2 : Fin 3) ≠ 0), pd4]
    have pd4'' : (s (t+10)).pending 2 = some (.toward ((z + 1, -2) : Matter.Node)) := by
      rw [e9, NRM.step_look_other _ _ _ _ _ _ (by decide : (2 : Fin 3) ≠ 0), pd4']
    have sh10 : (s (t+10)).shape = NRM.S9 z := by rw [e9, NRM.step_look_shape, sh9]
    have sh11 : (s (t+11)).shape = NRM.S11 z := by
      rw [e10, NRM.step_expand _ _ _ _ _ (NRM.S9 z) _ sh10 pd4'' rfl ⟨_, C2eq⟩ ?_]
      · exact NRM.cfg_upd2 _ _ _ _
      · rintro ⟨k, hk⟩
        fin_cases k <;> simp [Silbot.Uses, NRM.S9, NRM.cfg, Prod.ext_iff] at hk
    have sh12 : (s (t+12)).shape = NRM.S11 z := by rw [e11, NRM.step_look_shape, sh11]
    have sh13 : (s (t+13)).shape = NRM.S13 z := by
      rw [e12, NRM.step_contract _ _ _ _ _ (NRM.S11 z) ((z + 1, 0) : Matter.Node) sh12 n120
        rfl ?_]
      · exact NRM.cfg_upd0 _ _ _ _
      · rintro ⟨k, hk⟩
        fin_cases k <;> simp [NRM.S11, NRM.cfg, Prod.ext_iff] at hk
    have sh14 : (s (t+14)).shape = NRM.S13 z := by rw [e13, NRM.step_look_shape, sh13]
    have sh15 : (s (t+15)).shape = NRM.S15 z := by
      rw [e14, NRM.step_contract _ _ _ _ _ (NRM.S13 z) ((z + 1 + 1, -3) : Matter.Node) sh14
        n141 rfl ?_]
      · exact NRM.cfg_upd1 _ _ _ _
      · rintro ⟨k, hk⟩
        fin_cases k <;> simp [NRM.S13, NRM.cfg, Prod.ext_iff] at hk
    have sh16 : (s (t+16)).shape = NRM.S0 (z+1) := by
      rw [e15, NRM.step_contract _ _ _ _ _ (NRM.S15 z) ((z + 1, -2) : Matter.Node) sh15 n152
        rfl ?_]
      · exact NRM.cfg_upd2 _ _ _ _
      · rintro ⟨k, hk⟩
        fin_cases k <;> simp [NRM.S15, NRM.cfg, Prod.ext_iff] at hk
    -- two adjacent nodes at every time of the period
    have b0 : NRM.Bad (NRM.S0 z) := NRM.bad_heads _ 1 2 _ Bport
    have b3 : NRM.Bad (NRM.S3 z) := NRM.bad_exp (NRM.S3 z) 1 (z + 1 + 1, -3) _ rfl B1eq
    have b4 : NRM.Bad (NRM.S4 z) := NRM.bad_exp (NRM.S4 z) 1 (z + 1 + 1, -3) _ rfl B1eq
    have b6 : NRM.Bad (NRM.S6 z) := NRM.bad_exp (NRM.S6 z) 1 (z + 1 + 1, -3) _ rfl B1eq
    have b9 : NRM.Bad (NRM.S9 z) := NRM.bad_exp (NRM.S9 z) 1 (z + 1 + 1, -3) _ rfl B1eq
    have b11 : NRM.Bad (NRM.S11 z) := NRM.bad_exp (NRM.S11 z) 1 (z + 1 + 1, -3) _ rfl B1eq
    have b13 : NRM.Bad (NRM.S13 z) := NRM.bad_exp (NRM.S13 z) 1 (z + 1 + 1, -3) _ rfl B1eq
    have b15 : NRM.Bad (NRM.S15 z) := NRM.bad_exp (NRM.S15 z) 2 (z + 1, -2) _ rfl C2eq
    refine ⟨fun j hj => ?_, sh16⟩
    interval_cases j
    · show NRM.Bad (s t).shape; rw [h0]; exact b0
    · show NRM.Bad (s (t+1)).shape; rw [sh1]; exact b0
    · show NRM.Bad (s (t+2)).shape; rw [sh2]; exact b0
    · show NRM.Bad (s (t+3)).shape; rw [sh3]; exact b3
    · show NRM.Bad (s (t+4)).shape; rw [sh4]; exact b4
    · show NRM.Bad (s (t+5)).shape; rw [sh5]; exact b4
    · show NRM.Bad (s (t+6)).shape; rw [sh6]; exact b6
    · show NRM.Bad (s (t+7)).shape; rw [sh7]; exact b6
    · show NRM.Bad (s (t+8)).shape; rw [sh8]; exact b6
    · show NRM.Bad (s (t+9)).shape; rw [sh9]; exact b9
    · show NRM.Bad (s (t+10)).shape; rw [sh10]; exact b9
    · show NRM.Bad (s (t+11)).shape; rw [sh11]; exact b11
    · show NRM.Bad (s (t+12)).shape; rw [sh12]; exact b11
    · show NRM.Bad (s (t+13)).shape; rw [sh13]; exact b13
    · show NRM.Bad (s (t+14)).shape; rw [sh14]; exact b13
    · show NRM.Bad (s (t+15)).shape; rw [sh15]; exact b15
  have hz0 : ∀ k : ℕ, (s (16*k)).shape = NRM.S0 k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have := (round k (16*k) (by omega) ih).2
      rw [show 16*(k+1) = 16*k+16 by ring, this, Nat.cast_succ]
  have hT := (round ((T/16 : ℕ) : ℤ) (16*(T/16)) (by omega) (hz0 (T/16))).1
    (T % 16) (Nat.mod_lt _ (by norm_num))
  rw [show 16*(T/16) + T % 16 = T by omega] at hT
  obtain ⟨x, hx, y, hy, hxy⟩ := hT
  exact hT1 x hx y hy hxy

/-- **Mixed non-reversing responses**: some response turns left (`f a = a + 2`) and some turns
right (`f b = b + 4`). A periodic three-particle adversary exists (task #2003 search). -/
theorem nonreversing_mixed_fails (P : Silbot.Program) (f : ZMod 6 → ZMod 6)
    (hiso : P ⟨fun _ => .empty, fun _ _ => .hidden, fun _ => false, fun _ _ => false⟩ = .stay)
    (hf : ∀ a, P ⟨fun d => if d = a then .contracted else .empty, fun _ _ => .hidden,
      fun _ => false, fun _ _ => false⟩ = .expand (f a))
    (haway : ∀ a, f a = a + 2 ∨ f a = a + 3 ∨ f a = a + 4)
    (hnr : ∀ a b, f b ≠ f a + 3)
    (hmix : (∃ a, f a = a + 2) ∧ ∃ b, f b = b + 4) :
    ∃ w : MatterInstance, w.n = 3 ∧ model_silbot.admits P w ∧ ¬ model_silbot.Solves P w := by
  have _hiso := hiso
  obtain ⟨a, ha, ha2⟩ := NRM.key f haway hnr hmix
  obtain ⟨b, hb⟩ := hmix.2
  exact NRM.main P ⟨4 - a, false⟩ ⟨2 - b, false⟩ ⟨5 - a, false⟩ a (f a) b (f b) a (f a)
    (a + 2) (f (a + 2)) (hf a) (hf b) (hf a) (hf (a + 2))
    (by rw [NRM.tg_pos]; exact (NRM.zm a).1)
    (by rw [NRM.tg_pos, ha]; exact (NRM.zm a).2.1)
    (by rw [NRM.tg_pos]; exact (NRM.zm b).2.2.1)
    (by rw [NRM.tg_pos, hb]; exact (NRM.zm b).2.2.2.1)
    (by rw [NRM.tg_pos]; exact (NRM.zm a).2.2.2.2.1)
    (by rw [NRM.tg_pos, ha]; exact (NRM.zm a).2.2.2.2.2)
    (by rw [NRM.tg_pos]; exact (NRM.zm a).2.2.2.2.2)
    (by rw [NRM.tg_pos, ha2]; exact (NRM.zm a).2.2.2.2.1)

end MobilityMatters.Survey.ScatteringAmoebots.RowsSilbotRemaining
