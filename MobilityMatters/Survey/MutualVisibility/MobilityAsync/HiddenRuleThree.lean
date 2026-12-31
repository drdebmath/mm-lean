module

public import MobilityMatters.Survey.MutualVisibility.MobilityAsync.HiddenRuleTwo

@[expose] public section

/-!
# The rule for a hidden robot, third colour table: the table as a finite rule, and why its waits end

Hub task 7177, after `HiddenRuleTwo.lean` (#7134; the two refuted tables are in its docstring).  Source of the survey row:
[Pramanick2026Mutual], publisher PDF, pp. 470-486; Theorem 1, p. 486; mobility faults at any time, pp. 472, 474.  **The program is our
own; the printed algorithm of [Pramanick2026Mutual] is not treated here.  No survey row is booked.**  The table is a CANDIDATE
(ruling of 25 Dec 2026 on Q6 in the notes of #7134): two approved tables fell to hand-made runs.

## The table (notes of #7134: step 1 part 2, the repair approved in Q4, changes (1) to (4) of the third table)

35 colours (`Col3`, `card_col3`).  `done j` is VA at C1, C3 and VB at C2, C4 (`done3`; `c 0` is C1).  `S` is the set of colours of
the other robots seen.  The start phase, the free levels and NF, NX without a V colour in sight are those of #7069: a parameter `old`.
'Not facing' is geometric: a parameter of the centre.
* Centre (`centreRule`).  Cj: all seen show `done j`, or (j > 1) HU: not facing -> E0; HU seen -> C1; else C(j+1), C4 -> CZ.  CZ: all
  seen show ZF or HX: not facing -> E0; HX seen -> C1; else CN.  CN: all seen show VB or ZG: VB seen -> C1; else CE.
* A robot that sees Cj (`atC`).  `done j`: stays.  j > 1 and `done (j-1)`: waits while it sees NF, NX, HR, HW or HX, then VM and
  the perpendicular hop.  C1 and VB: waits while it sees HR, HW or HX, then VA.  j > 1 and any colour but VM: HU.  Otherwise `done j`.
* Sees CZ (`atCZ`): VB -> ZG; ZG -> ZF when no NF, NX, HU, HM is seen; NF, NX, HU, HM, HR, HD, HW -> HX.  Sees CN (`atCN`): ZF -> VB if
  it sees a hidden colour other than HD, else ZG.  Sees CM or CE: stays.
* Sees no centre (`noCentre`); back = sees VM, VA or VB.  NF, NX: back -> HU.  HU: stays if it sees no V colour, or back; else HR if
  it sees HM, HX or HW, else HM with the hidden hop.  HM -> HW.  HR, HX: back and no ZG, ZF -> HU.  HW: back and no ZG, ZF: VA seen ->
  HU, else HD.  HD stays.  **A V colour without a centre in sight is not in the table; here it stays** (this is where SightKept' is needed).
* Before all this: sees a free colour and is not hopping -> E0 (#7069).

## (i) No circular waiting (part 1 of the brief)

A robot `w` waits at Cj on a robot `z` that shows a colour of `waitSet j`.
1. While `w` waits the centre stays at Cj (`centre_stays_of_wait`): `w` sees `c`, so `c` sees `w`, which shows neither `done j` nor HU.
2. Sight is symmetric, so `z` sees `w`, a V colour.  If `z` sees no ZG and no ZF, then at its next activation it leaves `waitSet j`
   (`waited_leaves`), whether it sees the centre (Cj) or no centre.
3. **ZG together with a waiting VB does occur** (finding): CN goes to C1 when all robots `c` sees show VB or ZG, so right after it ZG
   robots and waiting VB robots coexist.  But a ZG or ZF robot that sees Cj leaves ZG, ZF (`zgzf_leaves`), and nobody who sees Cj
   takes or keeps ZG, ZF (`zgzf_source`): they come only from VB at CZ, or by keeping ZG, ZF where no Cj is seen.
So a wait can last only while some ZG or ZF robot does not see the centre, or acts on a stale Look (once per robot).  **(i) holds if
every robot with ZG or ZF sees the centre until CE or E0**, that is SightKept' (ii) for ZG, ZF; change (4) is not needed.  This step from
the rule lemmas to runs is a hand argument, not Lean.

## Status

| source | Lean name | status |
|---|---|---|
| own, the 35 colours | `Col3`, `card_col3` | DEFINED, PROVED |
| own, the third table as a finite rule | `centreRule`, `atC`, `atCZ`, `atCN`, `noCentre`, `robotRule` | DEFINED (parameters: `old` for the parts of #7069, 'not facing') |
| own, (i) step 1, the centre stays at Cj while a robot waits | `centre_stays_of_wait` | PROVED |
| own, (i) step 2, a waited-on robot leaves the waited set | `waited_leaves` | PROVED (hypotheses: it sees a V colour, no ZG, ZF, and Cj or no centre) |
| own, (i) step 3, ZG and ZF at Cj | `zgzf_leaves`, `zgzf_source` (helpers `done3_cases`, `atC_not_z`, `noCentre_z`, `atCZ_z`, `atCN_z`) | PROVED (`zgzf_source`, `noCentre_z`: hypothesis that `old` gives neither ZG nor ZF) |
| own, (i) for runs | none | hand argument, CONDITIONAL on SightKept' for ZG, ZF |
| own, (ii) SightKept' | `sightKept_of_begin` | PROVED (CONDITIONAL: `RuleLevels`, and `hV`: a V colour is shown only by a robot that saw `c` at the beginning of a level so far; `hV` is not shown for the table) |
| own, (iii) RestartsBounded (2N), (iv) ThreeHops | none | NOT STATED, open |

**A risk for `hV` (by hand, no run).**  Right after CN goes to C1, robots with ZG remain.  A hidden HU that sees ZG and no VM, VA, VB
makes a hidden hop inside the level C1.  If it was the blocker between some hidden `z` and `c`, then `z` sees `c` inside the level, and
at C1 it takes VA although it did not see `c` at the beginning of the level; an old blocker of `z` could then hide it again, as in
hide16.py.  This is the first thing to attack for (ii).
| own, program over the model, obligations, assembly (part 2) | none | NOT STATED |
| p. 486 Theorem 1, the row | none here | STATED ONLY |
-/

namespace MobilityMatters.Survey.MutualVisibility.MobilityAsync.HiddenRuleThree

/-! ## Colours -/

/-- The **35 colours** of the third table: those of #7069 with C1 to C4 (`c 0` to `c 3`) for the five perpendicular levels, and the
new CN and HW. -/
inductive Col3 where
  | off | lm | de | n1 | n2 | nf | nx | cm
  /-- the stuck centre asks for perpendicular hop `j + 1` -/
  | c (j : Fin 4)
  | cz | cn | ce
  | vm | va | vb | zg | zf
  | hu | hm | hr | hx | hd | hw
  | e (n : Fin 3) | m (n : Fin 3) | d (n : Fin 3)
  deriving DecidableEq, Fintype

/-- The table has 35 colours, as the row allows. -/
theorem card_col3 : Fintype.card Col3 = 35 := by decide

/-- What a robot does besides taking a colour. -/
inductive Hop3 where
  | stay | perp | hidden
  deriving DecidableEq

/-- `done j`: VA after C1 and C3, VB after C2 and C4. -/
def done3 (j : Fin 4) : Col3 := if (j : ℕ) % 2 = 0 then .va else .vb

/-- The free colours. -/
def isFree : Col3 → Bool
  | .e _ | .m _ | .d _ => true
  | _ => false

/-- The colours whose rule is that of #7069 (start phase, free levels). -/
def isOld : Col3 → Bool
  | .off | .lm | .de | .n1 | .n2 | .cm | .e _ | .m _ | .d _ => true
  | _ => false

/-- The colours shown during a hop. -/
def hopping : Col3 → Bool
  | .lm | .cm | .vm | .hm => true
  | _ => false

/-- The centre colours a robot can see. -/
inductive Cen where
  | cm | c (j : Fin 4) | cz | cn | ce

/-- The centre seen (at most one centre exists; the order only makes the function total). -/
def cen (S : Finset Col3) : Option Cen :=
  if Col3.ce ∈ S then some .ce else if Col3.cn ∈ S then some .cn else if Col3.cz ∈ S then some .cz
  else if Col3.c 3 ∈ S then some (.c 3) else if Col3.c 2 ∈ S then some (.c 2) else if Col3.c 1 ∈ S then some (.c 1)
  else if Col3.c 0 ∈ S then some (.c 0) else if Col3.cm ∈ S then some .cm else none

/-- Sees VM, VA or VB. -/
abbrev back (S : Finset Col3) : Prop := Col3.vm ∈ S ∨ Col3.va ∈ S ∨ Col3.vb ∈ S

/-- Sees ZG or ZF. -/
abbrev zz (S : Finset Col3) : Prop := Col3.zg ∈ S ∨ Col3.zf ∈ S

/-! ## The rule -/

/-- **The centre.**  `nf` says that the centre finds the team not facing. -/
def centreRule (nf : Bool) (x : Col3) (S : Finset Col3) : Col3 × Hop3 :=
  match x with
  | .c j =>
    if ∀ y ∈ S, y = done3 j ∨ (0 < (j : ℕ) ∧ y = .hu) then
      (if nf then (.e 0, .stay) else if 0 < (j : ℕ) ∧ Col3.hu ∈ S then (.c 0, .stay)
        else if (j : ℕ) = 3 then (.cz, .stay) else (.c (j + 1), .stay))
    else (x, .stay)
  | .cz =>
    if ∀ y ∈ S, y = .zf ∨ y = .hx then
      (if nf then (.e 0, .stay) else if Col3.hx ∈ S then (.c 0, .stay) else (.cn, .stay))
    else (x, .stay)
  | .cn =>
    if ∀ y ∈ S, y = .vb ∨ y = .zg then (if Col3.vb ∈ S then (.c 0, .stay) else (.ce, .stay)) else (x, .stay)
  | x => (x, .stay)

/-- **A robot that sees Cj** (`c j`). -/
def atC (j : Fin 4) (x : Col3) (S : Finset Col3) : Col3 × Hop3 :=
  if x = done3 j then (x, .stay)
  else if 0 < (j : ℕ) ∧ x = done3 (j - 1) then
    (if Col3.nf ∈ S ∨ Col3.nx ∈ S ∨ Col3.hr ∈ S ∨ Col3.hw ∈ S ∨ Col3.hx ∈ S then (x, .stay) else (.vm, .perp))
  else if (j : ℕ) = 0 ∧ x = .vb then
    (if Col3.hr ∈ S ∨ Col3.hw ∈ S ∨ Col3.hx ∈ S then (x, .stay) else (.va, .stay))
  else if 0 < (j : ℕ) ∧ x ≠ .vm then (.hu, .stay)
  else (done3 j, .stay)

/-- **A robot that sees CZ.** -/
def atCZ (x : Col3) (S : Finset Col3) : Col3 × Hop3 :=
  match x with
  | .vb => (.zg, .stay)
  | .zg => if Col3.nf ∈ S ∨ Col3.nx ∈ S ∨ Col3.hu ∈ S ∨ Col3.hm ∈ S then (.zg, .stay) else (.zf, .stay)
  | .nf | .nx | .hu | .hm | .hr | .hd | .hw => (.hx, .stay)
  | x => (x, .stay)

/-- **A robot that sees CN.** -/
def atCN (x : Col3) (S : Finset Col3) : Col3 × Hop3 :=
  match x with
  | .zf =>
    if Col3.nf ∈ S ∨ Col3.nx ∈ S ∨ Col3.hu ∈ S ∨ Col3.hm ∈ S ∨ Col3.hr ∈ S ∨ Col3.hx ∈ S ∨ Col3.hw ∈ S then (.vb, .stay)
    else (.zg, .stay)
  | x => (x, .stay)

/-- **A robot that sees no centre.** -/
def noCentre (old : Col3 → Finset Col3 → Col3 × Hop3) (x : Col3) (S : Finset Col3) : Col3 × Hop3 :=
  match x with
  | .nf | .nx => if back S then (.hu, .stay) else old x S
  | .hu =>
    if ¬ (back S ∨ zz S) ∨ back S then (.hu, .stay)
    else if Col3.hm ∈ S ∨ Col3.hx ∈ S ∨ Col3.hw ∈ S then (.hr, .stay) else (.hm, .hidden)
  | .hm => (.hw, .stay)
  | .hr => if back S ∧ ¬ zz S then (.hu, .stay) else (.hr, .stay)
  | .hw => if back S ∧ ¬ zz S then (if Col3.va ∈ S then (.hu, .stay) else (.hd, .stay)) else (.hw, .stay)
  | .hx => if back S ∧ ¬ zz S then (.hu, .stay) else (.hx, .stay)
  | x => if isOld x then old x S else (x, .stay)

/-- **A robot that is not the centre.** -/
def robotRule (old : Col3 → Finset Col3 → Col3 × Hop3) (x : Col3) (S : Finset Col3) : Col3 × Hop3 :=
  if (∃ y ∈ S, isFree y = true) ∧ hopping x = false then (.e 0, .stay)
  else if isOld x then old x S
  else match cen S with
    | some (.c j) => atC j x S
    | some .cz => atCZ x S
    | some .cn => atCN x S
    | some .cm | some .ce => (x, .stay)
    | none => noCentre old x S

/-! ## (i): the waits end -/

/-- The colours a robot waits for at Cj. -/
def waitSet (j : Fin 4) : Finset Col3 := if 0 < (j : ℕ) then {.nf, .nx, .hr, .hw, .hx} else {.hr, .hw, .hx}

/-- The colour of a robot that waits at Cj. -/
def waiter (j : Fin 4) : Col3 := if 0 < (j : ℕ) then done3 (j - 1) else .vb

/-- **(i), step 1: while a robot waits, the centre stays at Cj**: it sees the waiting robot, whose colour is neither `done j` nor HU. -/
theorem centre_stays_of_wait (nf : Bool) (j : Fin 4) (S : Finset Col3) (h : waiter j ∈ S) :
    centreRule nf (.c j) S = (.c j, .stay) := by
  have hn : ¬ ∀ y ∈ S, y = done3 j ∨ (0 < (j : ℕ) ∧ y = .hu) := fun hall => by
    have := hall _ h
    fin_cases j <;> simp [waiter, done3] at this
  simp only [centreRule, ite_eq_right hn]

/-- **(i), step 2: a robot that is waited for leaves the waited set at its next activation**, if it sees a V colour (the waiting
robot), no ZG and no ZF, and the centre at Cj or no centre. -/
theorem waited_leaves (old : Col3 → Finset Col3 → Col3 × Hop3) (j : Fin 4) {x : Col3} {S : Finset Col3}
    (hx : x ∈ waitSet j) (hb : back S) (hz : ¬ zz S) (hc : cen S = some (.c j) ∨ cen S = none) :
    (robotRule old x S).1 ∉ waitSet j := by
  have hold : isOld x = false := by
    fin_cases j <;> simp [waitSet] at hx <;> rcases hx with rfl | rfl | rfl | rfl | rfl <;> rfl
  unfold robotRule
  by_cases hf : (∃ y ∈ S, isFree y = true) ∧ hopping x = false
  · rw [ite_eq_left hf]; fin_cases j <;> simp [waitSet]
  rw [ite_eq_right hf, hold]
  simp only [Bool.false_eq_true, ite_false]
  have hbz : back S ∧ ¬ zz S := ⟨hb, hz⟩
  rcases hc with hc | hc <;> rw [hc]
  · fin_cases j <;> simp [waitSet] at hx <;> rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      simp [atC, done3, waitSet]
  · fin_cases j <;> simp [waitSet] at hx <;> rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      simp only [noCentre, ite_eq_left hb, ite_eq_left hbz] <;> (try split_ifs) <;> simp [waitSet]

/-- Helper: `done j` is VA or VB. -/
theorem done3_cases (j : Fin 4) : done3 j = .va ∨ done3 j = .vb := by
  unfold done3; split_ifs <;> simp

/-- Nobody who sees Cj shows ZG or ZF afterwards. -/
theorem atC_not_z (j : Fin 4) (x : Col3) (S : Finset Col3) : (atC j x S).1 ≠ .zg ∧ (atC j x S).1 ≠ .zf := by
  rcases done3_cases j with h | h <;> rcases done3_cases (j - 1) with h' | h' <;> unfold atC <;>
    split_ifs <;> simp_all

/-- Without a centre in sight, ZG and ZF are only kept. -/
theorem noCentre_z (old : Col3 → Finset Col3 → Col3 × Hop3) (hz : ∀ y S, ¬ ((old y S).1 = .zg ∨ (old y S).1 = .zf))
    (x : Col3) (S : Finset Col3) (h : (noCentre old x S).1 = .zg ∨ (noCentre old x S).1 = .zf) : x = .zg ∨ x = .zf := by
  cases x <;> simp only [noCentre, isOld, ite_true, ite_false, Bool.false_eq_true] at h <;>
    (try split_ifs at h) <;>
    first | exact Or.inl rfl | exact Or.inr rfl | exact absurd h (hz _ _) | simp at h

/-- At CZ, ZG and ZF come from VB, or from ZG and ZF. -/
theorem atCZ_z (x : Col3) (S : Finset Col3) (h : (atCZ x S).1 = .zg ∨ (atCZ x S).1 = .zf) :
    x = .zg ∨ x = .zf ∨ x = .vb := by
  cases x <;> simp [atCZ] at h <;> (try split_ifs at h) <;>
    first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)

/-- At CN, ZG and ZF come from ZF or are kept. -/
theorem atCN_z (x : Col3) (S : Finset Col3) (h : (atCN x S).1 = .zg ∨ (atCN x S).1 = .zf) : x = .zg ∨ x = .zf := by
  cases x <;> simp [atCN] at h <;> (try split_ifs at h) <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem zgzf_leaves (old : Col3 → Finset Col3 → Col3 × Hop3) (j : Fin 4) {x : Col3} {S : Finset Col3}
    (hx : x = .zg ∨ x = .zf) (hc : cen S = some (.c j)) :
    (robotRule old x S).1 ≠ .zg ∧ (robotRule old x S).1 ≠ .zf := by
  unfold robotRule
  split_ifs with h1 h2
  · simp
  · rcases hx with rfl | rfl <;> simp [isOld] at h2
  · rw [hc]; exact atC_not_z j x S

/-- **(i), step 3b: who sees Cj neither takes nor keeps ZG or ZF**; a new ZG comes only from VB at CZ. -/
theorem zgzf_source (old : Col3 → Finset Col3 → Col3 × Hop3) (hold : ∀ x S, (old x S).1 ≠ .zg ∧ (old x S).1 ≠ .zf)
    {x : Col3} {S : Finset Col3} (h : (robotRule old x S).1 = .zg ∨ (robotRule old x S).1 = .zf) :
    (∀ j, cen S ≠ some (.c j)) ∧ (x = .zg ∨ x = .zf ∨ (x = .vb ∧ cen S = some .cz)) := by
  have hz : ∀ y S, ¬ ((old y S).1 = .zg ∨ (old y S).1 = .zf) := fun y S hy => by
    have := hold y S; tauto
  unfold robotRule at h
  split_ifs at h with h1 h2
  · rcases h with h | h <;> simp at h
  · exact absurd h (hz _ _)
  · rcases hcs : cen S with _ | (_ | j | _ | _ | _) <;> rw [hcs] at h <;> (try dsimp only at h)
    · exact ⟨fun j => by simp, (noCentre_z old hz x S h).elim Or.inl fun h => Or.inr (Or.inl h)⟩
    · exact ⟨fun j => by simp, by tauto⟩
    · exact absurd h (by have := atC_not_z j x S; tauto)
    · refine ⟨fun j => by simp, ?_⟩
      rcases atCZ_z x S h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨h, rfl⟩)
    · exact ⟨fun j => by simp, by have := atCN_z x S h; tauto⟩
    · exact ⟨fun j => by simp, by tauto⟩

/-! ## (ii): SightKept', reduced to the beginning of a level -/

/-- The V colours: a robot that shows one of them is supposed to see the centre. -/
abbrev IsV3 (x : Col3) : Prop := x = .vm ∨ x = .va ∨ x = .vb ∨ x = .zg ∨ x = .zf

section Sight

open MobilityMatters.Assemble.Plane MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.HiddenRuleTwo

variable {k : ℕ}

/-- **(ii) SightKept', conditional**: if the run is cut into levels (`RuleLevels`) and a robot shows a V colour only after it saw
the centre `c` at the beginning of some level up to that time, then a robot that shows a V colour sees `c` at every later time.  The
hypothesis `hV` is what the table must still be shown to guarantee (hand argument in note 34848 of #7134; at C1 nobody hops); it is
NOT proved here. -/
theorem sightKept_of_begin {ρ : HopRule} {pos : ℕ → Config k} {T₀ : ℕ} {T : ℕ → ℕ} (H : RuleLevels ρ pos T₀ T)
    (col : ℕ → Fin k → Col3) (c : Fin k)
    (hV : ∀ t i, IsV3 (col t i) → ∃ h, T h ≤ t ∧ SeesOpaque (pos (T h)) i c)
    {t : ℕ} {i : Fin k} (hi : IsV3 (col t i)) {t' : ℕ} (ht : t ≤ t') : SeesOpaque (pos t') i c := by
  obtain ⟨h, h1, h2⟩ := hV t i hi
  exact sight_kept_of_ruleLevels H h2 (h1.trans ht)

end Sight

end MobilityMatters.Survey.MutualVisibility.MobilityAsync.HiddenRuleThree
