module

public import MobilityMatters.Survey.ScatteringAmoebots.Rows.EventDriven

@[expose] public section

/-!
# Scattering under event-driven activation: connected starts

`Rows/EventDrivenAlternating.lean` refutes the row `obligation_Navarra2025Scattering_event_driven_0` of
[Navarra2025Scattering] (Theorem 6, Corollary 2, PDF p. 7) over `model_event_driven` with starts that are
not connected. This file asks the same question for **connected contracted starts only**
(`EdcConnectedRow`). **That question stays open here.** What is proved, for every program and without any
symmetry assumption, is that connected starts of at most six particles already fix most of what a program
may answer when it sees exactly one contracted neighbour.

`EdcSolves P N` is the hypothesis that `P` scatters every admitted start that is contracted, connected and
has at most `N` particles.

| Source | Lean name | Hypotheses | Status |
|---|---|---|---|
| Theorem 6 / Corollary 2 (PDF p. 7), for connected contracted starts only | `EdcConnectedRow` | | STATED ONLY (open) |
| no statement of the source: `oneView e` is not answered by staying | `edc_not_stay` | `EdcSolves P 2` | PROVED |
| no statement of the source: `oneView e` is not answered `e` (toward the neighbour) | `edc_not_toward` | `EdcSolves P 6` | PROVED |
| no statement of the source: an answer `e + 1` or `e + 5` on one `oneView` excludes `e' + 2` and `e' + 4` on every `oneView e'` | `edc_no_side_and_turn` | `EdcSolves P 2` | PROVED |
| no statement of the source: sideways answers on `oneView e` and `oneView (e + 1)` are `e + 1` and `e` | `edc_side_crossed` | `EdcSolves P 2` | PROVED |
| no statement of the source: the tables of `oneView` that are left (`EdcTable`) | `edc_oneView_tables` | `EdcSolves P 6` | PROVED |
| no statement of the source: a program outside `EdcTable` fails on a connected contracted start of at most 6 particles | `edc_failure` | `¬ EdcTable P` | PROVED |
| no statement of the source: what a witness of `EdcConnectedRow` answers | `edc_row_table` | `P` scatters every admitted connected contracted start | PROVED |

**The tables that are left.** `EdcTable P` says: either every `oneView e` is answered `e + 2`, `e + 3` or
`e + 4`, or every `oneView e` is answered `e + 1`, `e + 3` or `e + 5` and two sideways answers in
neighbouring directions are crossed. These are 826 of the `7 ^ 6 = 117649` tables, counted by a script
(not a Lean theorem).

**The argument.** The smallest connected start is a pair of adjacent particles. The adversary chooses the
frames, so one of them reads any `oneView e` and the other any `oneView e'`. If both stay, nothing moves.
If one steps sideways it is still next to its partner; if the partner turns by 120 degrees it can come
back beside it, and the pair repeats, up to a translation. The answer toward the neighbour needs a case
tree over other views, also views with two or more neighbours, with starts of at most six particles.

**What is a computation.** The runs and the case trees were found by a search outside Lean (about 27
CPU-minutes, all attempts and the building of the trees included). Nothing in this file rests on that search: each run is a
finite certificate and each case tree is checked by the kernel (`Cert.Ok`, `Tree.ok`), and `Cert.defeats`
turns a certificate into an admitted run of `Silbot.EDAtOnce` that is never scattered.

**Not covered.**
* `EdcConnectedRow` and its negation: whether some program scatters all connected contracted starts.
* The programs whose `oneView` follows one of the tables of `EdcTable`. In particular the straight table
  (`e + 3` for all `e`), the uniform turns `e + 2` and `e + 4`, the four alternating tables, and the tables with sideways
  answers. For these no connected start is given that defeats every program with the table.
  `RowsEventDriven.algorithmA_fails` defeats programs with the straight table that also stay between two
  opposite neighbours.
* The nine certificates of `Rows/EventDrivenAlternating.lean` are not made connected here.
* The answers to all views other than `oneView`.
* Other readings of the scheduler: only `Silbot.EDAtOnce` is treated.
* Particles with a common orientation or a common chirality.
* Whether six particles are needed for `edc_not_toward`: the number is not claimed sharp.
-/

namespace MobilityMatters.Survey.ScatteringAmoebots.EventDrivenConnected

open MobilityMatters
open MobilityMatters.Matter (LocalOrientation ConnectedShape)
open MobilityMatters.Assemble.Matter.Silbot
open MobilityMatters.Survey.ScatteringAmoebots.Models
open MobilityMatters.Survey.ScatteringAmoebots.RowsEventDriven

/-! ## The question for connected starts -/

/-- `P` scatters every admitted start that is contracted, connected and has at most `N` particles. -/
def EdcSolves (P : Program) (N : ℕ) : Prop :=
  ∀ w, model_event_driven.admits P w → (∀ i, (w.init i).tail = none) → ConnectedShape w.occupied →
    w.n ≤ N → model_event_driven.Solves P w

/-- The existence claim of [Navarra2025Scattering] (Corollary 2, PDF p. 7) for connected contracted starts
only: one program scatters all of them. STATED ONLY; it is neither proved nor refuted here. -/
def EdcConnectedRow : Prop :=
  ∃ P : Program, ∀ w, model_event_driven.admits P w → (∀ i, (w.init i).tail = none) →
    ConnectedShape w.occupied → model_event_driven.Solves P w

theorem EdcSolves.mono {P : Program} {M N : ℕ} (h : EdcSolves P N) (hMN : M ≤ N) : EdcSolves P M :=
  fun w a b c d => h w a b c (d.trans hMN)

/-- A program that scatters the connected starts of at most `N` particles is not defeated by linked
certificates with at most `N` particles. -/
theorem edc_not_defeated {P : Program} {N : ℕ} (h : EdcSolves P N) {b : List Ref}
    (hb : ∀ r ∈ b, r.n ≤ N ∧ r.cert.Linked) : ¬ Defeated b P := by
  rintro ⟨r, hr, h1, h2⟩
  obtain ⟨hn, hl⟩ := hb r hr
  exact h2 (h _ h1 (fun _ => rfl) (r.cert.connected r.ok.1.1 hl) hn)

/-! ## Two particles -/

/-- Certificate 0 of `edcPairBank`: a connected start of two contracted particles that is never scattered. -/
def edcPair0 : Ref := ⟨2, simCert ![(0, 0), (0, 1)] [.lk 0 4 none, .lk 1 256 none, .mv 0, .mv 1, .lk 0 4 none, .lk 1 256 none, .mv 0, .lk 0 4 none, .mv 0, .mv 1, .lk 0 4 none, .lk 1 256 none] 6 (0, 0) [(0, 4, none), (1, 256, none)], by decide +kernel⟩

/-- Certificate 1 of `edcPairBank`: a connected start of two contracted particles that is never scattered. -/
def edcPair1 : Ref := ⟨2, simCert ![(0, 0), (0, 1)] [.lk 0 4 (some 0), .lk 1 256 (some 0), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 4 (some 0), .lk 1 256 (some 0), .mv 0, .mv 1] 4 (1, 0) [(0, 4, some 0), (1, 256, some 0)], by decide +kernel⟩

/-- Certificate 2 of `edcPairBank`: a connected start of two contracted particles that is never scattered. -/
def edcPair2 : Ref := ⟨2, simCert ![(0, 0), (0, 1)] [.lk 0 4 (some 0), .lk 1 256 (some 3), .mv 0, .junk 0, .mv 0, .lk 0 16 (some 3), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 16 (some 3), .lk 1 1024 (some 0), .mv 0, .junk 0, .mv 0, .lk 0 4 (some 0), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 4 (some 0), .lk 1 256 (some 3), .mv 0, .junk 0, .mv 0, .lk 0 16 (some 3), .mv 0, .mv 1] 8 (0, 0) [(0, 4, some 0), (1, 256, some 3), (0, 16, some 3), (1, 1024, some 0)], by decide +kernel⟩

/-- Certificate 3 of `edcPairBank`: a connected start of two contracted particles that is never scattered. -/
def edcPair3 : Ref := ⟨2, simCert ![(0, 0), (0, 1)] [.lk 0 4 (some 0), .lk 1 256 (some 4), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 64 (some 3), .lk 1 1 (some 1), .mv 1, .junk 1, .mv 1, .lk 1 1024 (some 0), .mv 0, .junk 0, .mv 0, .lk 0 4 (some 0), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 4 (some 0), .lk 1 256 (some 4), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 64 (some 3), .lk 1 1 (some 1)] 10 (1, 0) [(0, 4, some 0), (1, 256, some 4), (0, 64, some 3), (1, 1, some 1), (1, 1024, some 0)], by decide +kernel⟩

/-- Certificate 4 of `edcPairBank`: a connected start of two contracted particles that is never scattered. -/
def edcPair4 : Ref := ⟨2, simCert ![(0, 0), (0, 1)] [.lk 0 4 (some 0), .lk 1 256 (some 1), .mv 0, .junk 0, .mv 0, .lk 0 16 (some 1), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 16 (some 1), .lk 1 1024 (some 0), .mv 0, .junk 0, .mv 0, .lk 0 64 (some 0), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 64 (some 0), .lk 1 1 (some 1), .mv 1, .junk 1, .mv 1, .lk 1 1024 (some 0), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 16 (some 1), .lk 1 1024 (some 0)] 14 (2, 1) [(0, 4, some 0), (1, 256, some 1), (0, 16, some 1), (1, 1024, some 0), (0, 64, some 0), (1, 1, some 1)], by decide +kernel⟩

/-- Certificate 5 of `edcPairBank`: a connected start of two contracted particles that is never scattered. -/
def edcPair5 : Ref := ⟨2, simCert ![(0, 0), (0, 1)] [.lk 0 4 (some 0), .lk 1 256 (some 3), .mv 0, .junk 0, .mv 0, .lk 0 16 (some 1), .mv 0, .junk 0, .mv 0, .lk 0 64 (some 2), .mv 0, .junk 0, .mv 0, .lk 0 256 (some 3), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 256 (some 3), .lk 1 4 (some 0), .mv 0, .junk 0, .mv 0, .lk 0 1024 (some 4), .mv 0, .junk 0, .mv 0, .lk 0 1 (some 5), .mv 0, .junk 0, .mv 0, .lk 0 4 (some 0), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 4 (some 0), .lk 1 256 (some 3), .mv 0, .junk 0, .mv 0, .lk 0 16 (some 1), .mv 0, .junk 0, .mv 0, .lk 0 64 (some 2), .mv 0, .junk 0, .mv 0, .lk 0 256 (some 3), .mv 0, .mv 1] 16 (0, 0) [(0, 4, some 0), (1, 256, some 3), (0, 16, some 1), (0, 64, some 2), (0, 256, some 3), (1, 4, some 0), (0, 1024, some 4), (0, 1, some 5)], by decide +kernel⟩

/-- The certificates with two particles. -/
def edcPairBank : List Ref := [edcPair0, edcPair1, edcPair2, edcPair3, edcPair4, edcPair5]

theorem edcPairBank_linked : ∀ r ∈ edcPairBank, r.n ≤ 2 ∧ r.cert.Linked := by decide +kernel

/-- Pairs of answers that no solving program gives, with a case tree for each. The entry `(k, m, m')`
stands for the answer `m` on `oneView 0` and `m'` on `oneView k`. -/
def edcRules : List ((ZMod 6 × ZMod 6 × ZMod 6) × Tree) := [
  ((1, 1, 2),
    .ask 1024
      (.ask 256
        (.leaf 1 [6, 0])
        (.leaf 4 [7, 0])
        (.leaf 1 [6, 8])
        (.leaf 2 [3, 0])
        (.leaf 3 [7, 0])
        (.ask 64
          (.leaf 4 [6, 1])
          (.leaf 1 [6, 7])
          (.leaf 2 [4, 1])
          (.leaf 3 [6, 1])
          (.ask 16
            (.leaf 1 [6, 6])
            (.leaf 2 [5, 2])
            (.leaf 3 [11, 2])
            (.leaf 5 [6, 6])
            (.leaf 1 [6, 2])
            (.leaf 4 [11, 2])
            (.leaf 0 [5, 2]))
          (.leaf 1 [6, 1])
          (.leaf 0 [4, 1]))
        (.leaf 0 [3, 0]))
      (.leaf 1 [7, 5])
      (.leaf 4 [8, 5])
      (.leaf 1 [7, 9])
      (.leaf 2 [2, 5])
      (.leaf 3 [8, 5])
      (.leaf 0 [2, 5])),
  ((1, 1, 3),
    .leaf 1 [7, 3]),
  ((1, 1, 5),
    .leaf 1 [7, 11]),
  ((1, 2, 2),
    .leaf 1 [8, 4]),
  ((1, 4, 2),
    .leaf 1 [8, 10]),
  ((1, 5, 2),
    .leaf 2 [1, 4]),
  ((2, 1, 4),
    .leaf 1 [7, 2]),
  ((2, 1, 0),
    .leaf 1 [7, 6]),
  ((2, 2, 3),
    .leaf 1 [9, 4]),
  ((2, 4, 3),
    .leaf 1 [9, 10]),
  ((3, 1, 5),
    .leaf 1 [7, 1]),
  ((3, 1, 1),
    .leaf 1 [7, 7])]

theorem edcRules_ok : ∀ r ∈ edcRules,
    r.2.ok edcPairBank [(obs 1 0, some r.1.2.1), (obs 1 r.1.1, some r.1.2.2)] = true := by
  decide +kernel

/-- In no frame does a solving program give a pair of answers of `edcRules`. -/
theorem edc_rule {P : Program} (h : EdcSolves P 2) (σ : LocalOrientation)
    {r : (ZMod 6 × ZMod 6 × ZMod 6) × Tree} (hr : r ∈ edcRules) :
    ¬ (P (oneView (σ.toGlobal 0)) = .expand (σ.toGlobal r.1.2.1) ∧
      P (oneView (σ.toGlobal r.1.1)) = .expand (σ.toGlobal r.1.2.2)) := by
  rintro ⟨a1, a2⟩
  refine edc_not_defeated h edcPairBank_linked (r.2.sound (σ := σ) _ (edcRules_ok r hr) ?_)
  intro y hy
  rcases List.mem_cons.1 hy with rfl | hy
  · exact (fact_iff (by decide)).2 a1
  · obtain rfl := List.mem_singleton.1 hy
    exact (fact_iff (by decide)).2 a2

/-- Some frame turns the answers `m` on `oneView e` and `m'` on `oneView e'` into an entry of
`edcRules`. -/
def EdcClash (e e' m m' : ZMod 6) : Prop :=
  ∃ (r : ZMod 6) (f : Bool), ∃ x ∈ edcRules.map Prod.fst, LocalOrientation.toGlobal ⟨r, f⟩ 0 = e ∧
    LocalOrientation.toGlobal ⟨r, f⟩ x.1 = e' ∧ LocalOrientation.toGlobal ⟨r, f⟩ x.2.1 = m ∧
    LocalOrientation.toGlobal ⟨r, f⟩ x.2.2 = m'

instance (e e' m m' : ZMod 6) : Decidable (EdcClash e e' m m') := by
  unfold EdcClash; infer_instance

theorem edc_clash {P : Program} (h : EdcSolves P 2) {e e' m m' : ZMod 6}
    (hc : EdcClash e e' m m' ∨ EdcClash e' e m' m) :
    ¬ (P (oneView e) = .expand m ∧ P (oneView e') = .expand m') := by
  have one : ∀ {e e' m m' : ZMod 6}, EdcClash e e' m m' →
      ¬ (P (oneView e) = .expand m ∧ P (oneView e') = .expand m') := by
    rintro e e' m m' ⟨r, f, x, hx, rfl, rfl, rfl, rfl⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact edc_rule h ⟨r, f⟩ hy
  rcases hc with hc | hc
  · exact one hc
  · exact fun a => one hc a.symm

/-- **A solving program does not stay next to its only neighbour** (any program): otherwise two adjacent
particles never move. -/
theorem edc_not_stay {P : Program} (h : EdcSolves P 2) (e : ZMod 6) : P (oneView e) ≠ .stay := by
  intro hs
  have he : ∀ e : ZMod 6, LocalOrientation.toGlobal ⟨e, false⟩ 0 = e := by decide
  refine edc_not_defeated h edcPairBank_linked
    (Tree.sound (σ := ⟨e, false⟩) (.leaf 0 [1, 4]) [(obs 1 0, none)] (by decide +kernel) ?_)
  intro y hy
  obtain rfl := List.mem_singleton.1 hy
  refine (fact_iff (by decide)).2 ?_
  rw [he]; exact hs

theorem edc_side_turn_aux : ∀ e e' t t' : ZMod 6, e ≠ e' → (t = 1 ∨ t = 5) → (t' = 2 ∨ t' = 4) →
    EdcClash e e' (e + t) (e' + t') ∨ EdcClash e' e (e' + t') (e + t) := by
  decide +kernel

/-- **No sideways answer together with a turn by 120 degrees** (any program): if `P` scatters the
connected starts of two particles and answers `e + 1` or `e + 5` on one `oneView e`, then it answers
neither `e' + 2` nor `e' + 4` on any `oneView e'`. -/
theorem edc_no_side_and_turn {P : Program} (h : EdcSolves P 2) (e e' t t' : ZMod 6)
    (ht : t = 1 ∨ t = 5) (ht' : t' = 2 ∨ t' = 4) :
    ¬ (P (oneView e) = .expand (e + t) ∧ P (oneView e') = .expand (e' + t')) := by
  by_cases he : e = e'
  · subst he
    rintro ⟨a, b⟩
    rw [a] at b
    injection b with b
    have b := add_left_cancel b
    subst b
    rcases ht with rfl | rfl <;> revert ht' <;> decide
  · exact edc_clash h (edc_side_turn_aux e e' t t' he ht ht')

theorem edc_side_aux : ∀ e : ZMod 6,
    (EdcClash e (e + 1) (e + 1) (e + 2) ∨ EdcClash (e + 1) e (e + 2) (e + 1)) ∧
    (EdcClash e (e + 1) (e + 5) e ∨ EdcClash (e + 1) e e (e + 5)) ∧
    (EdcClash e (e + 1) (e + 5) (e + 2) ∨ EdcClash (e + 1) e (e + 2) (e + 5)) := by
  decide +kernel

/-- **Sideways answers in neighbouring directions are crossed** (any program): if `P` scatters the
connected starts of two particles and steps sideways on `oneView e` and on `oneView (e + 1)`, then it
answers `e + 1` on the first and `e` on the second. The three other combinations are excluded. -/
theorem edc_side_crossed {P : Program} (h : EdcSolves P 2) (e : ZMod 6) :
    ¬ (P (oneView e) = .expand (e + 1) ∧ P (oneView (e + 1)) = .expand (e + 2)) ∧
    ¬ (P (oneView e) = .expand (e + 5) ∧ P (oneView (e + 1)) = .expand e) ∧
    ¬ (P (oneView e) = .expand (e + 5) ∧ P (oneView (e + 1)) = .expand (e + 2)) := by
  obtain ⟨a, b, c⟩ := edc_side_aux e
  exact ⟨edc_clash h a, edc_clash h b, edc_clash h c⟩

/-! ## A step toward the only neighbour -/

/-- Certificate 0 of `edcTowardBank`: a connected start of two contracted particles that is never scattered. -/
def edcToward0 : Ref := ⟨2, simCert ![(0, 0), (0, 1)] [.lk 0 4 none, .lk 1 256 none, .mv 0, .mv 1, .lk 0 4 none, .lk 1 256 none, .mv 0, .lk 0 4 none, .mv 0, .mv 1, .lk 0 4 none, .lk 1 256 none] 6 (0, 0) [(0, 4, none), (1, 256, none)], by decide +kernel⟩

/-- Certificate 1 of `edcTowardBank`: a connected start of two contracted particles that is never scattered. -/
def edcToward1 : Ref := ⟨2, simCert ![(0, 0), (0, 1)] [.lk 0 4 (some 1), .lk 1 256 (some 1), .mv 0, .mv 1, .junk 0, .mv 0, .junk 0, .junk 1, .mv 0, .mv 1, .junk 0, .mv 0, .lk 0 4 (some 1), .lk 1 256 (some 1), .mv 0, .mv 1] 4 (0, 1) [(0, 4, some 1), (1, 256, some 1)], by decide +kernel⟩

/-- Certificate 2 of `edcTowardBank`: a connected start of two contracted particles that is never scattered. -/
def edcToward2 : Ref := ⟨2, simCert ![(0, 0), (0, 1)] [.lk 0 4 (some 1), .lk 1 256 (some 4), .mv 0, .mv 1, .lk 1 768 (some 4), .junk 0, .mv 0, .mv 1, .lk 1 768 (some 4)] 5 (0, 0) [(0, 4, some 1), (1, 256, some 4), (1, 768, some 4)], by decide +kernel⟩

/-- Certificate 3 of `edcTowardBank`: a connected start of two contracted particles that is never scattered. -/
def edcToward3 : Ref := ⟨2, simCert ![(0, 0), (0, 1)] [.lk 0 4 (some 1), .lk 1 256 (some 4), .mv 0, .mv 1, .lk 1 768 none, .junk 0, .mv 0, .mv 1, .lk 1 768 none] 5 (0, 0) [(0, 4, some 1), (1, 256, some 4), (1, 768, none)], by decide +kernel⟩

/-- Certificate 4 of `edcTowardBank`: a connected start of two contracted particles that is never scattered. -/
def edcToward4 : Ref := ⟨2, simCert ![(0, 0), (0, 1)] [.lk 0 4 (some 1), .lk 1 256 (some 4), .mv 0, .mv 1, .lk 1 768 (some 1), .junk 0, .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .junk 0, .mv 0, .lk 0 4 (some 1), .lk 1 256 (some 4), .mv 0, .mv 1, .lk 1 768 (some 1)] 5 (0, 1) [(0, 4, some 1), (1, 256, some 4), (1, 768, some 1)], by decide +kernel⟩

/-- Certificate 5 of `edcTowardBank`: a connected start of two contracted particles that is never scattered. -/
def edcToward5 : Ref := ⟨2, simCert ![(0, 0), (0, 1)] [.lk 0 4 (some 0), .lk 1 256 (some 3), .mv 0, .junk 0, .mv 0, .lk 0 16 (some 3), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 16 (some 3), .lk 1 1024 (some 0), .mv 0, .junk 0, .mv 0, .lk 0 4 (some 0), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 4 (some 0), .lk 1 256 (some 3), .mv 0, .junk 0, .mv 0, .lk 0 16 (some 3), .mv 0, .mv 1] 8 (0, 0) [(0, 4, some 0), (1, 256, some 3), (0, 16, some 3), (1, 1024, some 0)], by decide +kernel⟩

/-- Certificate 6 of `edcTowardBank`: a connected start of two contracted particles that is never scattered. -/
def edcToward6 : Ref := ⟨2, simCert ![(0, 0), (0, 1)] [.lk 0 4 (some 0), .lk 1 256 (some 4), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 64 (some 3), .lk 1 1 (some 1), .mv 1, .junk 1, .mv 1, .lk 1 1024 (some 0), .mv 0, .junk 0, .mv 0, .lk 0 4 (some 0), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 4 (some 0), .lk 1 256 (some 4), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 64 (some 3), .lk 1 1 (some 1)] 10 (1, 0) [(0, 4, some 0), (1, 256, some 4), (0, 64, some 3), (1, 1, some 1), (1, 1024, some 0)], by decide +kernel⟩

/-- Certificate 7 of `edcTowardBank`: a connected start of two contracted particles that is never scattered. -/
def edcToward7 : Ref := ⟨2, simCert ![(0, 0), (0, 1)] [.lk 0 4 (some 0), .lk 1 256 (some 3), .mv 0, .junk 0, .mv 0, .lk 0 16 (some 2), .mv 0, .mv 1, .junk 0, .mv 0, .junk 0, .junk 1, .mv 0, .mv 1, .junk 0, .mv 0, .lk 0 64 (some 4), .lk 1 1 (some 1), .mv 1, .junk 1, .mv 1, .lk 1 1024 (some 5), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 4 (some 0), .lk 1 256 (some 3), .mv 0, .junk 0, .mv 0, .lk 0 16 (some 2), .mv 0, .mv 1] 8 (0, 0) [(0, 4, some 0), (1, 256, some 3), (0, 16, some 2), (0, 64, some 4), (1, 1, some 1), (1, 1024, some 5)], by decide +kernel⟩

/-- Certificate 8 of `edcTowardBank`: a connected start of two contracted particles that is never scattered. -/
def edcToward8 : Ref := ⟨2, simCert ![(0, 0), (0, 1)] [.lk 0 4 (some 1), .lk 1 256 (some 4), .mv 0, .mv 1, .lk 1 768 (some 0), .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .junk 0, .mv 0, .lk 0 1 (some 0), .lk 1 64 (some 3), .mv 1, .mv 0, .lk 0 3 (some 4), .mv 0, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 4 (some 1), .lk 1 256 (some 4), .mv 0, .mv 1, .lk 1 768 (some 0), .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .junk 0, .mv 0, .lk 0 1 (some 0), .lk 1 64 (some 3), .mv 1, .mv 0, .lk 0 3 (some 4)] 17 (0, 0) [(0, 4, some 1), (1, 256, some 4), (1, 768, some 0), (0, 1, some 0), (1, 64, some 3), (0, 3, some 4)], by decide +kernel⟩

/-- Certificate 9 of `edcTowardBank`: a connected start of two contracted particles that is never scattered. -/
def edcToward9 : Ref := ⟨2, simCert ![(0, 0), (0, 1)] [.lk 0 4 (some 0), .lk 1 256 (some 4), .mv 0, .junk 0, .mv 0, .lk 0 16 (some 2), .mv 1, .junk 1, .mv 1, .lk 1 1 (some 0), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 1024 (some 0), .lk 1 16 (some 2), .mv 0, .junk 0, .mv 0, .lk 0 256 (some 4), .mv 1, .junk 1, .mv 1, .lk 1 1 (some 0), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 4 (some 0), .lk 1 256 (some 4), .mv 0, .junk 0, .mv 0, .lk 0 16 (some 2), .mv 1, .junk 1, .mv 1, .lk 1 1 (some 0)] 10 (1, 0) [(0, 4, some 0), (1, 256, some 4), (0, 16, some 2), (1, 1, some 0), (0, 1024, some 0), (1, 16, some 2), (0, 256, some 4)], by decide +kernel⟩

/-- Certificate 10 of `edcTowardBank`: a connected start of two contracted particles that is never scattered. -/
def edcToward10 : Ref := ⟨2, simCert ![(0, 0), (0, 1)] [.lk 0 4 (some 0), .lk 1 256 (some 4), .mv 0, .junk 0, .mv 0, .lk 0 16 (some 2), .mv 1, .junk 1, .mv 1, .lk 1 1 (some 0), .mv 0, .junk 0, .mv 0, .lk 0 256 (some 4), .mv 1, .junk 1, .mv 1, .lk 1 16 (some 1), .mv 0, .junk 0, .mv 0, .lk 0 1 (some 0), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .junk 0, .mv 0, .lk 0 4 (some 0), .lk 1 256 (some 4), .mv 0, .junk 0, .mv 0, .lk 0 16 (some 2), .mv 1, .junk 1, .mv 1, .lk 1 1 (some 0), .mv 0, .junk 0, .mv 0, .lk 0 256 (some 4), .mv 1, .junk 1, .mv 1, .lk 1 16 (some 1)] 18 (1, 0) [(0, 4, some 0), (1, 256, some 4), (0, 16, some 2), (1, 1, some 0), (0, 256, some 4), (1, 16, some 1), (0, 1, some 0)], by decide +kernel⟩

/-- Certificate 11 of `edcTowardBank`: a connected start of two contracted particles that is never scattered. -/
def edcToward11 : Ref := ⟨2, simCert ![(0, 0), (0, 1)] [.lk 0 4 (some 0), .lk 1 256 (some 4), .mv 0, .junk 0, .mv 0, .lk 0 16 (some 2), .mv 1, .junk 1, .mv 1, .lk 1 1 (some 0), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 1024 (some 5), .lk 1 16 (some 3), .mv 1, .junk 1, .mv 1, .lk 1 4 (some 1), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 16 (some 2), .lk 1 1024 (some 0), .mv 1, .junk 1, .mv 1, .lk 1 256 (some 4), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 1024 (some 5), .lk 1 16 (some 3)] 18 (0, 0) [(0, 4, some 0), (1, 256, some 4), (0, 16, some 2), (1, 1, some 0), (0, 1024, some 5), (1, 16, some 3), (1, 4, some 1), (1, 1024, some 0)], by decide +kernel⟩

/-- Certificate 12 of `edcTowardBank`: a connected start of two contracted particles that is never scattered. -/
def edcToward12 : Ref := ⟨2, simCert ![(0, 0), (0, 1)] [.lk 0 4 (some 0), .lk 1 256 (some 3), .mv 1, .junk 1, .mv 1, .lk 1 1024 (some 5), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 64 (some 2), .lk 1 1 (some 0), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 1024 (some 5), .lk 1 16 (some 1), .mv 1, .junk 1, .mv 1, .lk 1 64 (some 3), .mv 0, .junk 0, .mv 0, .lk 0 4 (some 0), .mv 1, .junk 1, .mv 1, .lk 1 1024 (some 5), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 64 (some 2), .lk 1 1 (some 0)] 14 (1, 0) [(0, 4, some 0), (1, 256, some 3), (1, 1024, some 5), (0, 64, some 2), (1, 1, some 0), (0, 1024, some 5), (1, 16, some 1), (1, 64, some 3)], by decide +kernel⟩

/-- Certificate 13 of `edcTowardBank`: a connected start of two contracted particles that is never scattered. -/
def edcToward13 : Ref := ⟨2, simCert ![(0, 0), (0, 1)] [.lk 0 4 (some 0), .lk 1 256 (some 4), .mv 0, .junk 0, .mv 0, .lk 0 16 (some 2), .mv 1, .junk 1, .mv 1, .lk 1 1 (some 0), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 1024 (some 5), .lk 1 16 (some 1), .mv 1, .junk 1, .mv 1, .lk 1 64 (some 3), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 16 (some 2), .lk 1 1024 (some 0), .mv 1, .junk 1, .mv 1, .lk 1 256 (some 4), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 1024 (some 5), .lk 1 16 (some 1)] 18 (0, 0) [(0, 4, some 0), (1, 256, some 4), (0, 16, some 2), (1, 1, some 0), (0, 1024, some 5), (1, 16, some 1), (1, 64, some 3), (1, 1024, some 0)], by decide +kernel⟩

/-- Certificate 14 of `edcTowardBank`: a connected start of two contracted particles that is never scattered. -/
def edcToward14 : Ref := ⟨2, simCert ![(0, 0), (0, 1)] [.lk 0 4 (some 1), .lk 1 256 (some 4), .mv 1, .mv 0, .lk 0 12 (some 0), .mv 0, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 64 (some 3), .lk 1 1 (some 0), .mv 1, .mv 0, .lk 0 192 (some 2), .mv 0, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 1024 (some 5), .lk 1 16 (some 2), .mv 1, .mv 0, .lk 0 3072 (some 4), .mv 0, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 4 (some 1), .lk 1 256 (some 4), .mv 1, .mv 0, .lk 0 12 (some 0)] 5 (0, 0) [(0, 4, some 1), (1, 256, some 4), (0, 12, some 0), (0, 64, some 3), (1, 1, some 0), (0, 192, some 2), (0, 1024, some 5), (1, 16, some 2), (0, 3072, some 4)], by decide +kernel⟩

/-- Certificate 15 of `edcTowardBank`: a connected start of two contracted particles that is never scattered. -/
def edcToward15 : Ref := ⟨2, simCert ![(0, 0), (0, 1)] [.lk 0 4 (some 1), .lk 1 256 (some 4), .mv 1, .mv 0, .lk 0 12 (some 0), .mv 0, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 64 (some 3), .lk 1 1 (some 0), .mv 1, .mv 0, .lk 0 192 (some 2), .mv 0, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 1024 (some 5), .lk 1 16 (some 2), .mv 1, .mv 0, .lk 0 3072 (some 0), .mv 0, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 64 (some 3), .lk 1 1 (some 0), .mv 1, .mv 0, .lk 0 192 (some 2)] 15 (0, 1) [(0, 4, some 1), (1, 256, some 4), (0, 12, some 0), (0, 64, some 3), (1, 1, some 0), (0, 192, some 2), (0, 1024, some 5), (1, 16, some 2), (0, 3072, some 0)], by decide +kernel⟩

/-- Certificate 16 of `edcTowardBank`: a connected start of two contracted particles that is never scattered. -/
def edcToward16 : Ref := ⟨2, simCert ![(0, 0), (0, 1)] [.lk 0 4 (some 0), .lk 1 256 (some 3), .mv 0, .junk 0, .mv 0, .lk 0 16 (some 2), .mv 0, .mv 1, .junk 0, .mv 0, .junk 0, .junk 1, .mv 0, .mv 1, .junk 0, .mv 0, .lk 0 64 (some 2), .lk 1 1 (some 5), .mv 1, .junk 1, .mv 1, .lk 1 4 (some 1), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 1024 (some 4), .lk 1 16 (some 1), .mv 1, .junk 1, .mv 1, .lk 1 64 (some 3), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 4 (some 0), .lk 1 256 (some 3), .mv 0, .junk 0, .mv 0, .lk 0 16 (some 2), .mv 0, .mv 1] 8 (-1, 1) [(0, 4, some 0), (1, 256, some 3), (0, 16, some 2), (0, 64, some 2), (1, 1, some 5), (1, 4, some 1), (0, 1024, some 4), (1, 16, some 1), (1, 64, some 3)], by decide +kernel⟩

/-- Certificate 17 of `edcTowardBank`: a connected start of two contracted particles that is never scattered. -/
def edcToward17 : Ref := ⟨2, simCert ![(0, 0), (0, 1)] [.lk 0 4 (some 0), .lk 1 256 (some 4), .mv 0, .junk 0, .mv 0, .lk 0 16 (some 2), .mv 1, .junk 1, .mv 1, .lk 1 1 (some 0), .mv 0, .junk 0, .mv 0, .lk 0 256 (some 4), .mv 1, .junk 1, .mv 1, .lk 1 16 (some 1), .mv 0, .junk 0, .mv 0, .lk 0 1 (some 1), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 1 (some 1), .lk 1 64 (some 3), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 256 (some 4), .lk 1 4 (some 2), .mv 1, .junk 1, .mv 1, .lk 1 1 (some 0), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 4 (some 0), .lk 1 256 (some 4), .mv 0, .junk 0, .mv 0, .lk 0 16 (some 2), .mv 1, .junk 1, .mv 1, .lk 1 1 (some 0), .mv 0, .junk 0, .mv 0, .lk 0 256 (some 4), .mv 1, .junk 1, .mv 1, .lk 1 16 (some 1)] 18 (0, 1) [(0, 4, some 0), (1, 256, some 4), (0, 16, some 2), (1, 1, some 0), (0, 256, some 4), (1, 16, some 1), (0, 1, some 1), (1, 64, some 3), (1, 4, some 2)], by decide +kernel⟩

/-- Certificate 18 of `edcTowardBank`: a connected start of three contracted particles that is never scattered. -/
def edcToward18 : Ref := ⟨3, simCert ![(0, 0), (0, 1), (1, -1)] [.lk 0 1028 (some 0), .lk 1 256 (some 0), .lk 2 16 (some 0), .mv 0, .mv 1, .mv 2, .junk 1, .mv 1, .junk 0, .junk 2, .mv 0, .mv 2, .lk 0 1028 (some 0), .lk 1 256 (some 0), .lk 2 16 (some 0), .mv 0, .mv 1, .mv 2] 6 (1, 0) [(0, 1028, some 0), (1, 256, some 0), (2, 16, some 0)], by decide +kernel⟩

/-- Certificate 19 of `edcTowardBank`: a connected start of three contracted particles that is never scattered. -/
def edcToward19 : Ref := ⟨3, simCert ![(0, 0), (0, 1), (1, -1)] [.lk 0 1028 (some 2), .lk 1 256 (some 2), .lk 2 16 (some 2), .mv 0, .mv 1, .mv 2, .junk 1, .mv 1, .junk 0, .junk 2, .mv 0, .mv 2, .lk 0 1028 (some 2), .lk 1 256 (some 2), .lk 2 16 (some 2), .mv 0, .mv 1, .mv 2] 6 (-1, 1) [(0, 1028, some 2), (1, 256, some 2), (2, 16, some 2)], by decide +kernel⟩

/-- Certificate 20 of `edcTowardBank`: a connected start of three contracted particles that is never scattered. -/
def edcToward20 : Ref := ⟨3, simCert ![(0, 0), (0, 1), (1, -1)] [.lk 0 1028 (some 3), .lk 1 256 (some 4), .lk 2 16 (some 2), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 1 (some 0), .lk 1 1088 (some 1), .mv 1, .mv 2, .junk 1, .junk 2, .mv 1, .mv 2, .lk 1 256 (some 4), .lk 2 68 (some 5), .mv 0, .mv 2, .junk 0, .junk 2, .mv 0, .mv 2, .junk 0, .mv 0, .lk 0 1028 (some 3), .lk 2 16 (some 2), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 1 (some 0), .lk 1 1088 (some 1), .mv 1, .mv 2, .junk 1, .junk 2, .mv 1, .mv 2, .lk 1 256 (some 4), .lk 2 68 (some 5)] 19 (0, 0) [(0, 1028, some 3), (1, 256, some 4), (2, 16, some 2), (0, 1, some 0), (1, 1088, some 1), (2, 68, some 5)], by decide +kernel⟩

/-- Certificate 21 of `edcTowardBank`: a connected start of four contracted particles that is never scattered. -/
def edcToward21 : Ref := ⟨4, simCert ![(0, 0), (0, 1), (1, -1), (1, -2)] [.lk 0 1028 (some 2), .lk 1 256 (some 4), .lk 2 272 (some 5), .lk 3 4 (some 1), .mv 0, .mv 2, .junk 0, .junk 2, .mv 0, .mv 2, .lk 0 1 (some 0), .lk 2 64 (some 3), .mv 1, .mv 2, .junk 1, .mv 1, .lk 1 16 (some 2), .mv 0, .mv 3, .junk 3, .junk 2, .mv 3, .mv 2, .lk 2 4 (some 1), .lk 3 272 (some 5), .mv 3, .junk 0, .junk 3, .mv 0, .mv 3, .lk 0 256 (some 4), .lk 3 64 (some 3), .mv 1, .mv 2, .junk 1, .mv 1, .lk 1 1 (some 0), .mv 0, .junk 2, .mv 2, .lk 2 1024 (some 5), .mv 1, .mv 3, .junk 0, .junk 1, .mv 0, .mv 1, .lk 0 1028 (some 2), .lk 1 256 (some 4), .junk 3, .mv 3, .lk 3 4 (some 1), .mv 2, .junk 2, .mv 2, .lk 2 64 (some 3), .mv 3, .mv 2, .junk 3, .junk 2, .mv 3, .mv 2, .lk 2 4 (some 1), .lk 3 272 (some 5), .mv 0, .junk 0, .mv 0, .lk 0 1 (some 0), .mv 1, .mv 3, .junk 1, .junk 3, .mv 1, .mv 3, .lk 1 16 (some 2), .lk 3 64 (some 3), .mv 0, .junk 0, .mv 0, .lk 0 256 (some 4)] 32 (0, 0) [(0, 1028, some 2), (1, 256, some 4), (2, 272, some 5), (3, 4, some 1), (0, 1, some 0), (2, 64, some 3), (1, 16, some 2), (2, 4, some 1), (3, 272, some 5), (0, 256, some 4), (3, 64, some 3), (1, 1, some 0), (2, 1024, some 5)], by decide +kernel⟩

/-- Certificate 22 of `edcTowardBank`: a connected start of six contracted particles that is never scattered. -/
def edcToward22 : Ref := ⟨6, simCert ![(0, 0), (0, 1), (1, -1), (1, 1), (2, -1), (2, 0)] [.lk 0 1028 (some 1), .lk 1 257 (some 0), .lk 2 17 (some 2), .lk 3 1088 (some 5), .lk 4 68 (some 3), .lk 5 272 (some 4), .mv 1, .mv 3, .mv 4, .mv 2, .mv 0, .mv 5, .junk 0, .mv 0, .junk 0, .junk 1, .mv 0, .mv 1, .junk 0, .junk 2, .mv 0, .mv 2, .junk 0, .junk 3, .mv 0, .mv 3, .junk 0, .junk 4, .mv 0, .mv 4, .junk 0, .junk 5, .mv 0, .mv 5] 12 (0, 0) [(0, 1028, some 1), (1, 257, some 0), (2, 17, some 2), (3, 1088, some 5), (4, 68, some 3), (5, 272, some 4)], by decide +kernel⟩

/-- Certificate 23 of `edcTowardBank`: a connected start of six contracted particles that is never scattered. -/
def edcToward23 : Ref := ⟨6, simCert ![(0, 0), (0, 1), (1, -1), (1, 1), (2, -1), (2, 0)] [.lk 0 1028 none, .lk 1 257 none, .lk 2 17 none, .lk 3 1088 none, .lk 4 68 none, .lk 5 272 none, .mv 1, .lk 1 257 none, .mv 4, .mv 5, .lk 4 68 none, .lk 5 272 none, .mv 0, .lk 0 1028 none, .mv 0, .mv 2, .lk 0 1028 none, .lk 2 17 none, .mv 0, .mv 3, .lk 0 1028 none, .lk 3 1088 none, .mv 0, .lk 0 1028 none, .mv 0, .mv 1, .lk 0 1028 none, .lk 1 257 none, .mv 0, .mv 2, .lk 0 1028 none, .lk 2 17 none, .mv 0, .mv 3, .lk 0 1028 none, .lk 3 1088 none, .mv 0, .mv 4, .lk 0 1028 none, .lk 4 68 none, .mv 0, .mv 5, .lk 0 1028 none, .lk 5 272 none] 22 (0, 0) [(0, 1028, none), (1, 257, none), (2, 17, none), (3, 1088, none), (4, 68, none), (5, 272, none)], by decide +kernel⟩

/-- The certificates of the case tree `edcTowardTree`. -/
def edcTowardBank : List Ref := [edcToward0, edcToward1, edcToward2, edcToward3, edcToward4, edcToward5, edcToward6, edcToward7, edcToward8, edcToward9, edcToward10, edcToward11, edcToward12, edcToward13, edcToward14, edcToward15, edcToward16, edcToward17, edcToward18, edcToward19, edcToward20, edcToward21, edcToward22, edcToward23]

theorem edcTowardBank_linked : ∀ r ∈ edcTowardBank, r.n ≤ 6 ∧ r.cert.Linked := by decide +kernel

/-- The case tree for a program that answers `0` on `oneView 0`: 583 leaves. -/
def edcTowardTree : Tree :=
  .ask 1028
    (.ask 256
      (.leaf 18 [0, 0, 6])
      (.leaf 1 [1, 0])
      (.leaf 18 [0, 8, 4])
      (.ask 1024
        (.leaf 5 [3, 0])
        (.leaf 18 [0, 5, 7])
        (.leaf 1 [1, 5])
        (.leaf 18 [0, 9, 3])
        (.leaf 6 [3, 10])
        (.ask 64
          (.leaf 1 [1, 1])
          (.leaf 18 [0, 7, 5])
          (.leaf 6 [3, 9])
          (.ask 16
            (.leaf 18 [0, 6, 0])
            (.leaf 12 [5, 0])
            (.ask 4
              (.leaf 11 [0, 6])
              (.leaf 10 [3, 4])
              (.leaf 13 [3, 4])
              (.leaf 18 [0, 3, 9])
              (.leaf 1 [1, 3])
              (.leaf 18 [0, 11, 1])
              (.leaf 0 [0, 3]))
            (.ask 4
              (.leaf 5 [0, 3])
              (.leaf 9 [3, 1])
              (.leaf 6 [3, 4])
              (.leaf 18 [0, 3, 9])
              (.leaf 1 [1, 3])
              (.leaf 18 [0, 11, 1])
              (.leaf 0 [0, 3]))
            (.leaf 18 [0, 2, 10])
            (.leaf 1 [1, 2])
            (.leaf 0 [5, 2]))
          (.ask 16
            (.leaf 18 [0, 6, 0])
            (.leaf 5 [5, 2])
            (.leaf 17 [10, 4])
            (.ask 4
              (.leaf 5 [0, 3])
              (.leaf 6 [3, 3])
              (.leaf 6 [3, 4])
              (.leaf 18 [0, 3, 9])
              (.leaf 1 [1, 3])
              (.leaf 18 [0, 11, 1])
              (.leaf 0 [0, 3]))
            (.leaf 18 [0, 2, 10])
            (.leaf 1 [1, 2])
            (.leaf 0 [5, 2]))
          (.leaf 18 [0, 1, 11])
          (.leaf 0 [4, 1]))
        (.leaf 0 [2, 5]))
      (.ask 16
        (.leaf 18 [0, 6, 0])
        (.ask 64
          (.leaf 1 [1, 1])
          (.leaf 18 [0, 7, 5])
          (.leaf 6 [5, 8])
          (.ask 4
            (.leaf 6 [0, 7])
            (.ask 1024
              (.leaf 13 [5, 0])
              (.leaf 18 [0, 5, 7])
              (.leaf 1 [0, 5])
              (.leaf 18 [0, 9, 3])
              (.leaf 11 [2, 7])
              (.leaf 10 [5, 0])
              (.leaf 0 [2, 5]))
            (.leaf 17 [8, 0])
            (.leaf 18 [0, 3, 9])
            (.leaf 1 [1, 3])
            (.leaf 18 [0, 11, 1])
            (.leaf 0 [0, 3]))
          (.leaf 5 [5, 2])
          (.leaf 18 [0, 1, 11])
          (.leaf 0 [4, 1]))
        (.ask 1088
          (.leaf 21 [2, 0, 5, 5])
          (.leaf 20 [2, 0, 4])
          (.leaf 21 [10, 0, 7, 7])
          (.leaf 22 [10, 9, 11, 8, 6, 7])
          (.ask 68
            (.leaf 21 [8, 0, 11, 11])
            (.leaf 22 [8, 7, 9, 6, 10, 11])
            (.ask 4
              (.ask 64
                (.leaf 1 [1, 1])
                (.leaf 18 [0, 7, 5])
                (.ask 1024
                  (.leaf 9 [0, 0])
                  (.leaf 18 [0, 5, 7])
                  (.leaf 1 [1, 5])
                  (.leaf 18 [0, 9, 3])
                  (.leaf 16 [0, 1])
                  (.leaf 12 [0, 1])
                  (.leaf 0 [2, 5]))
                (.ask 1024
                  (.leaf 9 [0, 0])
                  (.leaf 18 [0, 5, 7])
                  (.leaf 1 [1, 5])
                  (.leaf 18 [0, 9, 3])
                  (.leaf 12 [2, 3])
                  (.leaf 10 [0, 1])
                  (.leaf 0 [2, 5]))
                (.leaf 7 [0, 3])
                (.leaf 18 [0, 1, 11])
                (.leaf 0 [4, 1]))
              (.ask 12
                (.ask 64
                  (.leaf 1 [0, 1])
                  (.leaf 18 [0, 7, 5])
                  (.ask 1024
                    (.leaf 7 [4, 1])
                    (.leaf 18 [0, 5, 7])
                    (.leaf 1 [0, 5])
                    (.leaf 18 [0, 9, 3])
                    (.leaf 12 [4, 5])
                    (.leaf 10 [4, 5])
                    (.leaf 0 [2, 5]))
                  (.ask 1024
                    (.leaf 10 [6, 7])
                    (.leaf 18 [0, 5, 7])
                    (.leaf 1 [0, 5])
                    (.leaf 18 [0, 9, 3])
                    (.leaf 10 [2, 3])
                    (.ask 17
                      (.leaf 22 [7, 6, 8, 11, 9, 10])
                      (.ask 257
                        (.leaf 22 [1, 0, 2, 5, 3, 4])
                        (.leaf 21 [1, 0, 4, 4])
                        (.leaf 20 [1, 5, 3])
                        (.leaf 21 [11, 0, 8, 8])
                        (.leaf 22 [11, 10, 6, 9, 7, 8])
                        (.ask 272
                          (.leaf 20 [3, 1, 5])
                          (.leaf 21 [9, 0, 6, 6])
                          (.leaf 22 [9, 8, 10, 7, 11, 6])
                          (.ask 3072
                            (.ask 192
                              (.leaf 4 [0, 1])
                              (.leaf 8 [3, 7])
                              (.leaf 15 [0, 0])
                              (.leaf 2 [0, 1])
                              (.leaf 15 [6, 0])
                              (.leaf 8 [9, 1])
                              (.leaf 3 [0, 1]))
                            (.leaf 8 [11, 5])
                            (.leaf 4 [0, 5])
                            (.leaf 8 [1, 9])
                            (.ask 192
                              (.leaf 4 [0, 1])
                              (.leaf 8 [3, 7])
                              (.leaf 14 [0, 0])
                              (.leaf 2 [0, 1])
                              (.leaf 15 [2, 0])
                              (.leaf 8 [9, 1])
                              (.leaf 3 [0, 1]))
                            (.leaf 2 [0, 5])
                            (.leaf 3 [0, 5]))
                          (.leaf 22 [3, 2, 4, 1, 5, 0])
                          (.leaf 21 [3, 0, 0, 0])
                          (.leaf 23 [3, 2, 4, 1, 5, 0]))
                        (.leaf 23 [1, 0, 2, 5, 3, 4]))
                      (.leaf 22 [5, 4, 0, 3, 1, 2])
                      (.leaf 21 [5, 0, 2, 2])
                      (.leaf 20 [5, 3, 1])
                      (.leaf 21 [7, 0, 10, 10])
                      (.leaf 23 [5, 4, 0, 3, 1, 2]))
                    (.leaf 0 [2, 5]))
                  (.ask 1024
                    (.leaf 12 [6, 7])
                    (.leaf 18 [0, 5, 7])
                    (.leaf 1 [0, 5])
                    (.leaf 18 [0, 9, 3])
                    (.leaf 9 [2, 0])
                    (.leaf 10 [10, 11])
                    (.leaf 0 [2, 5]))
                  (.leaf 18 [0, 1, 11])
                  (.leaf 0 [4, 1]))
                (.leaf 2 [0, 3])
                (.ask 64
                  (.leaf 1 [0, 1])
                  (.leaf 18 [0, 7, 5])
                  (.ask 1024
                    (.leaf 7 [4, 1])
                    (.leaf 18 [0, 5, 7])
                    (.leaf 1 [0, 5])
                    (.leaf 18 [0, 9, 3])
                    (.leaf 12 [4, 5])
                    (.leaf 10 [4, 5])
                    (.leaf 0 [2, 5]))
                  (.ask 1024
                    (.leaf 10 [6, 7])
                    (.leaf 18 [0, 5, 7])
                    (.leaf 1 [0, 5])
                    (.leaf 18 [0, 9, 3])
                    (.leaf 10 [2, 3])
                    (.ask 272
                      (.leaf 20 [3, 1, 5])
                      (.leaf 21 [9, 0, 6, 6])
                      (.leaf 22 [9, 8, 10, 7, 11, 6])
                      (.ask 17
                        (.leaf 22 [7, 6, 8, 11, 9, 10])
                        (.ask 257
                          (.leaf 22 [1, 0, 2, 5, 3, 4])
                          (.leaf 21 [1, 0, 4, 4])
                          (.leaf 20 [1, 5, 3])
                          (.leaf 21 [11, 0, 8, 8])
                          (.leaf 22 [11, 10, 6, 9, 7, 8])
                          (.ask 192
                            (.leaf 4 [0, 1])
                            (.leaf 8 [3, 7])
                            (.ask 3072
                              (.leaf 15 [8, 0])
                              (.leaf 8 [11, 5])
                              (.leaf 4 [0, 5])
                              (.leaf 8 [1, 9])
                              (.leaf 15 [4, 0])
                              (.leaf 2 [0, 5])
                              (.leaf 3 [0, 5]))
                            (.leaf 2 [0, 1])
                            (.ask 3072
                              (.leaf 14 [6, 0])
                              (.leaf 8 [11, 5])
                              (.leaf 4 [0, 5])
                              (.leaf 8 [1, 9])
                              (.leaf 15 [10, 0])
                              (.leaf 2 [0, 5])
                              (.leaf 3 [0, 5]))
                            (.leaf 8 [9, 1])
                            (.leaf 3 [0, 1]))
                          (.leaf 23 [1, 0, 2, 5, 3, 4]))
                        (.leaf 22 [5, 4, 0, 3, 1, 2])
                        (.leaf 21 [5, 0, 2, 2])
                        (.leaf 20 [5, 3, 1])
                        (.leaf 21 [7, 0, 10, 10])
                        (.leaf 23 [5, 4, 0, 3, 1, 2]))
                      (.leaf 22 [3, 2, 4, 1, 5, 0])
                      (.leaf 21 [3, 0, 0, 0])
                      (.leaf 23 [3, 2, 4, 1, 5, 0]))
                    (.leaf 0 [2, 5]))
                  (.ask 1024
                    (.leaf 12 [6, 7])
                    (.leaf 18 [0, 5, 7])
                    (.leaf 1 [0, 5])
                    (.leaf 18 [0, 9, 3])
                    (.leaf 9 [2, 0])
                    (.leaf 10 [10, 11])
                    (.leaf 0 [2, 5]))
                  (.leaf 18 [0, 1, 11])
                  (.leaf 0 [4, 1]))
                (.leaf 8 [7, 3])
                (.leaf 4 [0, 3])
                (.leaf 8 [5, 11])
                (.leaf 3 [0, 3]))
              (.ask 64
                (.leaf 1 [1, 1])
                (.leaf 18 [0, 7, 5])
                (.leaf 9 [4, 0])
                (.ask 1024
                  (.leaf 12 [8, 9])
                  (.leaf 18 [0, 5, 7])
                  (.leaf 1 [1, 5])
                  (.leaf 18 [0, 9, 3])
                  (.leaf 7 [2, 5])
                  (.leaf 10 [8, 9])
                  (.leaf 0 [2, 5]))
                (.ask 1024
                  (.leaf 16 [6, 7])
                  (.leaf 18 [0, 5, 7])
                  (.leaf 1 [1, 5])
                  (.leaf 18 [0, 9, 3])
                  (.leaf 7 [2, 5])
                  (.leaf 12 [10, 11])
                  (.leaf 0 [2, 5]))
                (.leaf 18 [0, 1, 11])
                (.leaf 0 [4, 1]))
              (.leaf 18 [0, 3, 9])
              (.leaf 1 [1, 3])
              (.leaf 18 [0, 11, 1])
              (.leaf 0 [0, 3]))
            (.leaf 22 [4, 3, 5, 2, 0, 1])
            (.leaf 21 [4, 0, 1, 1])
            (.leaf 20 [4, 2, 0])
            (.leaf 23 [4, 3, 5, 2, 0, 1]))
          (.leaf 22 [2, 1, 3, 0, 4, 5])
          (.leaf 23 [2, 1, 3, 0, 4, 5]))
        (.ask 4
          (.leaf 5 [0, 3])
          (.ask 64
            (.leaf 1 [0, 1])
            (.leaf 18 [0, 7, 5])
            (.leaf 17 [4, 10])
            (.ask 1024
              (.leaf 11 [6, 0])
              (.leaf 18 [0, 5, 7])
              (.leaf 1 [0, 5])
              (.leaf 18 [0, 9, 3])
              (.leaf 13 [2, 3])
              (.leaf 10 [9, 10])
              (.leaf 0 [2, 5]))
            (.leaf 6 [9, 3])
            (.leaf 18 [0, 1, 11])
            (.leaf 0 [4, 1]))
          (.leaf 6 [9, 4])
          (.leaf 18 [0, 3, 9])
          (.leaf 1 [1, 3])
          (.leaf 18 [0, 11, 1])
          (.leaf 0 [0, 3]))
        (.leaf 18 [0, 2, 10])
        (.leaf 1 [1, 2])
        (.leaf 0 [5, 2]))
      (.ask 64
        (.leaf 1 [1, 1])
        (.leaf 18 [0, 7, 5])
        (.leaf 5 [4, 1])
        (.ask 16
          (.leaf 18 [0, 6, 0])
          (.leaf 7 [5, 2])
          (.ask 4
            (.leaf 13 [11, 6])
            (.ask 1024
              (.leaf 6 [6, 1])
              (.leaf 18 [0, 5, 7])
              (.leaf 1 [0, 5])
              (.leaf 18 [0, 9, 3])
              (.leaf 17 [2, 3])
              (.leaf 10 [11, 6])
              (.leaf 0 [2, 5]))
            (.leaf 11 [8, 4])
            (.leaf 18 [0, 3, 9])
            (.leaf 1 [1, 3])
            (.leaf 18 [0, 11, 1])
            (.leaf 0 [0, 3]))
          (.ask 4
            (.leaf 5 [0, 3])
            (.leaf 12 [11, 6])
            (.leaf 6 [9, 4])
            (.leaf 18 [0, 3, 9])
            (.leaf 1 [1, 3])
            (.leaf 18 [0, 11, 1])
            (.leaf 0 [0, 3]))
          (.leaf 18 [0, 2, 10])
          (.leaf 1 [1, 2])
          (.leaf 0 [5, 2]))
        (.ask 16
          (.leaf 18 [0, 6, 0])
          (.leaf 5 [5, 2])
          (.leaf 6 [11, 2])
          (.ask 4
            (.leaf 5 [0, 3])
            (.leaf 6 [9, 3])
            (.leaf 6 [9, 4])
            (.leaf 18 [0, 3, 9])
            (.leaf 1 [1, 3])
            (.leaf 18 [0, 11, 1])
            (.leaf 0 [0, 3]))
          (.leaf 18 [0, 2, 10])
          (.leaf 1 [1, 2])
          (.leaf 0 [5, 2]))
        (.leaf 18 [0, 1, 11])
        (.leaf 0 [4, 1]))
      (.leaf 0 [3, 0]))
    (.leaf 22 [0, 5, 1, 4, 2, 3])
    (.ask 256
      (.leaf 19 [0, 8, 2])
      (.leaf 1 [1, 0])
      (.leaf 19 [0, 0, 2])
      (.ask 1024
        (.leaf 5 [3, 0])
        (.leaf 19 [0, 9, 2])
        (.leaf 1 [1, 5])
        (.leaf 19 [0, 5, 2])
        (.leaf 6 [3, 10])
        (.ask 64
          (.leaf 1 [1, 1])
          (.leaf 19 [0, 1, 2])
          (.leaf 6 [3, 9])
          (.ask 16
            (.leaf 19 [0, 2, 2])
            (.leaf 12 [5, 0])
            (.ask 4
              (.leaf 11 [0, 6])
              (.leaf 10 [3, 4])
              (.leaf 13 [3, 4])
              (.leaf 19 [0, 11, 0])
              (.leaf 1 [1, 3])
              (.leaf 19 [0, 3, 0])
              (.leaf 0 [0, 3]))
            (.ask 4
              (.leaf 5 [0, 3])
              (.leaf 9 [3, 1])
              (.leaf 6 [3, 4])
              (.leaf 19 [0, 11, 2])
              (.leaf 1 [1, 3])
              (.leaf 19 [0, 3, 2])
              (.leaf 0 [0, 3]))
            (.leaf 19 [0, 6, 2])
            (.leaf 1 [1, 2])
            (.leaf 0 [5, 2]))
          (.ask 16
            (.leaf 19 [0, 2, 2])
            (.leaf 5 [5, 2])
            (.leaf 17 [10, 4])
            (.ask 4
              (.leaf 5 [0, 3])
              (.leaf 6 [3, 3])
              (.leaf 6 [3, 4])
              (.leaf 19 [0, 11, 2])
              (.leaf 1 [1, 3])
              (.leaf 19 [0, 3, 2])
              (.leaf 0 [0, 3]))
            (.leaf 19 [0, 6, 2])
            (.leaf 1 [1, 2])
            (.leaf 0 [5, 2]))
          (.leaf 19 [0, 7, 2])
          (.leaf 0 [4, 1]))
        (.leaf 0 [2, 5]))
      (.ask 16
        (.leaf 19 [0, 2, 2])
        (.ask 64
          (.leaf 1 [1, 1])
          (.leaf 19 [0, 1, 2])
          (.leaf 6 [5, 8])
          (.ask 4
            (.leaf 6 [0, 7])
            (.ask 1024
              (.leaf 13 [5, 0])
              (.leaf 19 [0, 9, 1])
              (.leaf 1 [0, 5])
              (.leaf 19 [0, 5, 1])
              (.leaf 11 [2, 7])
              (.leaf 10 [5, 0])
              (.leaf 0 [2, 5]))
            (.leaf 17 [8, 0])
            (.leaf 19 [0, 11, 2])
            (.leaf 1 [1, 3])
            (.leaf 19 [0, 3, 2])
            (.leaf 0 [0, 3]))
          (.leaf 5 [5, 2])
          (.leaf 19 [0, 7, 2])
          (.leaf 0 [4, 1]))
        (.leaf 21 [0, 0, 3, 3])
        (.ask 4
          (.leaf 5 [0, 3])
          (.ask 64
            (.leaf 1 [0, 1])
            (.leaf 19 [0, 1, 1])
            (.leaf 17 [4, 10])
            (.ask 1024
              (.leaf 11 [6, 0])
              (.leaf 19 [0, 9, 1])
              (.leaf 1 [0, 5])
              (.leaf 19 [0, 5, 1])
              (.leaf 13 [2, 3])
              (.leaf 10 [9, 10])
              (.leaf 0 [2, 5]))
            (.leaf 6 [9, 3])
            (.leaf 19 [0, 7, 1])
            (.leaf 0 [4, 1]))
          (.leaf 6 [9, 4])
          (.leaf 19 [0, 11, 2])
          (.leaf 1 [1, 3])
          (.leaf 19 [0, 3, 2])
          (.leaf 0 [0, 3]))
        (.leaf 19 [0, 6, 2])
        (.leaf 1 [1, 2])
        (.leaf 0 [5, 2]))
      (.ask 64
        (.leaf 1 [1, 1])
        (.leaf 19 [0, 1, 2])
        (.leaf 5 [4, 1])
        (.ask 16
          (.leaf 19 [0, 2, 2])
          (.leaf 7 [5, 2])
          (.ask 4
            (.leaf 13 [11, 6])
            (.ask 1024
              (.leaf 6 [6, 1])
              (.leaf 19 [0, 9, 0])
              (.leaf 1 [0, 5])
              (.leaf 19 [0, 5, 0])
              (.leaf 17 [2, 3])
              (.leaf 10 [11, 6])
              (.leaf 0 [2, 5]))
            (.leaf 11 [8, 4])
            (.leaf 19 [0, 11, 0])
            (.leaf 1 [1, 3])
            (.leaf 19 [0, 3, 0])
            (.leaf 0 [0, 3]))
          (.ask 4
            (.leaf 5 [0, 3])
            (.leaf 12 [11, 6])
            (.leaf 6 [9, 4])
            (.leaf 19 [0, 11, 2])
            (.leaf 1 [1, 3])
            (.leaf 19 [0, 3, 2])
            (.leaf 0 [0, 3]))
          (.leaf 19 [0, 6, 2])
          (.leaf 1 [1, 2])
          (.leaf 0 [5, 2]))
        (.ask 16
          (.leaf 19 [0, 2, 2])
          (.leaf 5 [5, 2])
          (.leaf 6 [11, 2])
          (.ask 4
            (.leaf 5 [0, 3])
            (.leaf 6 [9, 3])
            (.leaf 6 [9, 4])
            (.leaf 19 [0, 11, 2])
            (.leaf 1 [1, 3])
            (.leaf 19 [0, 3, 2])
            (.leaf 0 [0, 3]))
          (.leaf 19 [0, 6, 2])
          (.leaf 1 [1, 2])
          (.leaf 0 [5, 2]))
        (.leaf 19 [0, 7, 2])
        (.leaf 0 [4, 1]))
      (.leaf 0 [3, 0]))
    (.leaf 20 [0, 4, 2])
    (.ask 256
      (.leaf 19 [6, 8, 2])
      (.leaf 1 [1, 0])
      (.leaf 19 [6, 0, 2])
      (.ask 1024
        (.leaf 5 [3, 0])
        (.leaf 19 [6, 9, 2])
        (.leaf 1 [1, 5])
        (.leaf 19 [6, 5, 2])
        (.leaf 6 [3, 10])
        (.ask 64
          (.leaf 1 [1, 1])
          (.leaf 19 [6, 1, 2])
          (.leaf 6 [3, 9])
          (.ask 16
            (.leaf 19 [6, 2, 2])
            (.leaf 12 [5, 0])
            (.ask 4
              (.leaf 11 [0, 6])
              (.leaf 10 [3, 4])
              (.leaf 13 [3, 4])
              (.leaf 19 [6, 11, 0])
              (.leaf 1 [1, 3])
              (.leaf 19 [6, 3, 0])
              (.leaf 0 [0, 3]))
            (.ask 4
              (.leaf 5 [0, 3])
              (.leaf 9 [3, 1])
              (.leaf 6 [3, 4])
              (.leaf 19 [6, 11, 2])
              (.leaf 1 [1, 3])
              (.leaf 19 [6, 3, 2])
              (.leaf 0 [0, 3]))
            (.leaf 19 [6, 6, 2])
            (.leaf 1 [1, 2])
            (.leaf 0 [5, 2]))
          (.ask 16
            (.leaf 19 [6, 2, 2])
            (.leaf 5 [5, 2])
            (.leaf 17 [10, 4])
            (.ask 4
              (.leaf 5 [0, 3])
              (.leaf 6 [3, 3])
              (.leaf 6 [3, 4])
              (.leaf 19 [6, 11, 2])
              (.leaf 1 [1, 3])
              (.leaf 19 [6, 3, 2])
              (.leaf 0 [0, 3]))
            (.leaf 19 [6, 6, 2])
            (.leaf 1 [1, 2])
            (.leaf 0 [5, 2]))
          (.leaf 19 [6, 7, 2])
          (.leaf 0 [4, 1]))
        (.leaf 0 [2, 5]))
      (.ask 16
        (.leaf 19 [6, 2, 2])
        (.ask 64
          (.leaf 1 [1, 1])
          (.leaf 19 [6, 1, 2])
          (.leaf 6 [5, 8])
          (.ask 4
            (.leaf 6 [0, 7])
            (.ask 1024
              (.leaf 13 [5, 0])
              (.leaf 19 [6, 9, 1])
              (.leaf 1 [0, 5])
              (.leaf 19 [6, 5, 1])
              (.leaf 11 [2, 7])
              (.leaf 10 [5, 0])
              (.leaf 0 [2, 5]))
            (.leaf 17 [8, 0])
            (.leaf 19 [6, 11, 2])
            (.leaf 1 [1, 3])
            (.leaf 19 [6, 3, 2])
            (.leaf 0 [0, 3]))
          (.leaf 5 [5, 2])
          (.leaf 19 [6, 7, 2])
          (.leaf 0 [4, 1]))
        (.leaf 21 [6, 0, 9, 9])
        (.ask 4
          (.leaf 5 [0, 3])
          (.ask 64
            (.leaf 1 [0, 1])
            (.leaf 19 [6, 1, 1])
            (.leaf 17 [4, 10])
            (.ask 1024
              (.leaf 11 [6, 0])
              (.leaf 19 [6, 9, 1])
              (.leaf 1 [0, 5])
              (.leaf 19 [6, 5, 1])
              (.leaf 13 [2, 3])
              (.leaf 10 [9, 10])
              (.leaf 0 [2, 5]))
            (.leaf 6 [9, 3])
            (.leaf 19 [6, 7, 1])
            (.leaf 0 [4, 1]))
          (.leaf 6 [9, 4])
          (.leaf 19 [6, 11, 2])
          (.leaf 1 [1, 3])
          (.leaf 19 [6, 3, 2])
          (.leaf 0 [0, 3]))
        (.leaf 19 [6, 6, 2])
        (.leaf 1 [1, 2])
        (.leaf 0 [5, 2]))
      (.ask 64
        (.leaf 1 [1, 1])
        (.leaf 19 [6, 1, 2])
        (.leaf 5 [4, 1])
        (.ask 16
          (.leaf 19 [6, 2, 2])
          (.leaf 7 [5, 2])
          (.ask 4
            (.leaf 13 [11, 6])
            (.ask 1024
              (.leaf 6 [6, 1])
              (.leaf 19 [6, 9, 0])
              (.leaf 1 [0, 5])
              (.leaf 19 [6, 5, 0])
              (.leaf 17 [2, 3])
              (.leaf 10 [11, 6])
              (.leaf 0 [2, 5]))
            (.leaf 11 [8, 4])
            (.leaf 19 [6, 11, 0])
            (.leaf 1 [1, 3])
            (.leaf 19 [6, 3, 0])
            (.leaf 0 [0, 3]))
          (.ask 4
            (.leaf 5 [0, 3])
            (.leaf 12 [11, 6])
            (.leaf 6 [9, 4])
            (.leaf 19 [6, 11, 2])
            (.leaf 1 [1, 3])
            (.leaf 19 [6, 3, 2])
            (.leaf 0 [0, 3]))
          (.leaf 19 [6, 6, 2])
          (.leaf 1 [1, 2])
          (.leaf 0 [5, 2]))
        (.ask 16
          (.leaf 19 [6, 2, 2])
          (.leaf 5 [5, 2])
          (.leaf 6 [11, 2])
          (.ask 4
            (.leaf 5 [0, 3])
            (.leaf 6 [9, 3])
            (.leaf 6 [9, 4])
            (.leaf 19 [6, 11, 2])
            (.leaf 1 [1, 3])
            (.leaf 19 [6, 3, 2])
            (.leaf 0 [0, 3]))
          (.leaf 19 [6, 6, 2])
          (.leaf 1 [1, 2])
          (.leaf 0 [5, 2]))
        (.leaf 19 [6, 7, 2])
        (.leaf 0 [4, 1]))
      (.leaf 0 [3, 0]))
    (.leaf 22 [6, 11, 7, 10, 8, 9])
    (.leaf 23 [0, 5, 1, 4, 2, 3])

theorem edcTowardTree_ok : edcTowardTree.ok edcTowardBank [(obs 1 0, some 0)] = true := by
  decide +kernel

/-- **A solving program does not step toward its only neighbour** (any program), if it scatters the
connected starts of at most six particles. -/
theorem edc_not_toward {P : Program} (h : EdcSolves P 6) (e : ZMod 6) :
    P (oneView e) ≠ .expand e := by
  intro hs
  have he : ∀ e : ZMod 6, LocalOrientation.toGlobal ⟨e, false⟩ 0 = e := by decide
  refine edc_not_defeated h edcTowardBank_linked
    (Tree.sound (σ := ⟨e, false⟩) edcTowardTree _ edcTowardTree_ok ?_)
  intro y hy
  obtain rfl := List.mem_singleton.1 hy
  refine (fact_iff (by decide)).2 ?_
  change P (oneView (LocalOrientation.toGlobal ⟨e, false⟩ 0)) =
    .expand (LocalOrientation.toGlobal ⟨e, false⟩ 0)
  rw [he]; exact hs

/-! ## Together -/

/-- The tables of `oneView` that the connected starts of at most six particles leave: all answers are
`e + 2`, `e + 3` or `e + 4`; or all are `e + 1`, `e + 3` or `e + 5`, and two sideways answers in
neighbouring directions are crossed. -/
def EdcTable (P : Program) : Prop :=
  (∀ e, P (oneView e) = .expand (e + 2) ∨ P (oneView e) = .expand (e + 3) ∨
      P (oneView e) = .expand (e + 4)) ∨
    ((∀ e, P (oneView e) = .expand (e + 1) ∨ P (oneView e) = .expand (e + 3) ∨
        P (oneView e) = .expand (e + 5)) ∧
      ∀ e, ¬ (P (oneView e) = .expand (e + 1) ∧ P (oneView (e + 1)) = .expand (e + 2)) ∧
        ¬ (P (oneView e) = .expand (e + 5) ∧ P (oneView (e + 1)) = .expand e) ∧
        ¬ (P (oneView e) = .expand (e + 5) ∧ P (oneView (e + 1)) = .expand (e + 2)))

/-- **What connected starts leave for one contracted neighbour** (any program): a program that scatters
every connected contracted start of at most six particles follows one of the tables of `EdcTable`. -/
theorem edc_oneView_tables {P : Program} (h : EdcSolves P 6) : EdcTable P := by
  have h2 : EdcSolves P 2 := h.mono (by decide)
  have hv : ∀ e, ∃ t : ZMod 6, (t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5) ∧
      P (oneView e) = .expand (e + t) := by
    intro e
    cases hP : P (oneView e) with
    | stay => exact absurd hP (edc_not_stay h2 e)
    | expand m =>
      have hm : ∀ e m : ZMod 6, m = e ∨ ∃ t : ZMod 6, (t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5) ∧
          m = e + t := by decide
      rcases hm e m with rfl | ⟨t, ht, rfl⟩
      · exact absurd hP (edc_not_toward h _)
      · exact ⟨t, ht, rfl⟩
  choose t ht hP using hv
  by_cases hs : ∃ e, t e = 1 ∨ t e = 5
  · obtain ⟨e₀, h0⟩ := hs
    refine Or.inr ⟨fun e => ?_, fun e => edc_side_crossed h2 e⟩
    have no : ¬ (t e = 2 ∨ t e = 4) := fun q =>
      edc_no_side_and_turn h2 e₀ e _ _ h0 q ⟨hP e₀, hP e⟩
    have hq := hP e
    rcases ht e with q | q | q | q | q
    · rw [q] at hq; exact Or.inl hq
    · exact absurd (Or.inl q) no
    · rw [q] at hq; exact Or.inr (Or.inl hq)
    · exact absurd (Or.inr q) no
    · rw [q] at hq; exact Or.inr (Or.inr hq)
  · refine Or.inl fun e => ?_
    have hq := hP e
    rcases ht e with q | q | q | q | q
    · exact absurd ⟨e, Or.inl q⟩ hs
    · rw [q] at hq; exact Or.inl hq
    · rw [q] at hq; exact Or.inr (Or.inl hq)
    · rw [q] at hq; exact Or.inr (Or.inr hq)
    · exact absurd ⟨e, Or.inr q⟩ hs

/-- **Every program outside these tables fails on a connected start**: some admitted, contracted and
connected start of at most six particles is not solved. -/
theorem edc_failure (P : Program) (hP : ¬ EdcTable P) :
    ∃ w, model_event_driven.admits P w ∧ (∀ i, (w.init i).tail = none) ∧ ConnectedShape w.occupied ∧
      w.n ≤ 6 ∧ ¬ model_event_driven.Solves P w := by
  by_contra hno
  exact hP (edc_oneView_tables fun w a b c d => by_contra fun hs => hno ⟨w, a, b, c, d, hs⟩)

/-- A program that scatters every connected contracted start, as `EdcConnectedRow` asks, follows one of
the tables of `EdcTable`. -/
theorem edc_row_table (P : Program)
    (h : ∀ w, model_event_driven.admits P w → (∀ i, (w.init i).tail = none) →
      ConnectedShape w.occupied → model_event_driven.Solves P w) : EdcTable P :=
  edc_oneView_tables fun w a b c _ => h w a b c

end MobilityMatters.Survey.ScatteringAmoebots.EventDrivenConnected
