module

public import MobilityMatters.Techniques.LinearDispersion.SyncLinearGrow

@[expose] public section

/-!
# The staged rule of `SyncLinearDesign`: phase L, from `Grown` to `Linked` (hub task 7718)

The link phase (phase L) of the rule `slRule`, **our own completion of [Kshemkalyani2025Almost] §8.1
p. 21 (Theorem 8.1; merging idea p. 20), never the printed algorithm**.  Obligation 7 of
`SyncLinearDesign`, `LinkOk`, says: from `Grown` at the end of phase G, stage number `s + 1` starts in a
snapshot with `Linked`.

**Result.**  `LinkOk` is proved as it is stated (`linkOk`), for every synchronous run and every stage.  The
proof needs the clause on the roots, `Snap.RootTop`: *a settled robot with the root flag has no parent
pointer and no link*.  Since hub task 7729 it is the field `top` of `Snap.Forest`, so `Grown` contains it, and
`Linked` gives it back for phase U of the next stage.  Without the clause phase L can fail:
`linked_fails_without_top` gives a snapshot of 5 robots with every other clause of `Grown` from which the
rounds of the rule do not join two trees that have to be joined.  The snapshot is not claimed to occur in a run.

## Status

| source | Lean name | hypotheses | status |
|---|---|---|---|
| the invariant of phase L at a slot boundary | `LinkInv` (with `Stage`, `Rec`, `Stt`) | | DEFINED |
| obligation 7, `LinkOk` | `linkOk` | none (`LinkOk` itself assumes `Sync R`, `Grown` at the end of phase G, and the size bound, which is not used) | PROVED |
| the same, without the size bound | `link_of_grown` | `Sync R`; `Grown` at the end of phase G of stage number `s`, compared with any snapshot | PROVED |
| the same for rounds from any snapshot | `phaseL` | `Forest`; `PhaseReg N (L0 N)` for all registers; distinct identifiers; every leader with the event `meet` has `MeetAt`; `8 * eL N` consecutive rounds | PROVED |
| the invariant at the start of phase L | `inv_zero` | `Base` (`Forest`, `PhaseReg`, distinct identifiers, `DtOk` for every leader that met a tree) | PROVED |
| the invariant, one slot | `inv_step` | `Base`; `LinkInv` at slot `j`; `j < eL N`; 8 rounds | PROVED |
| the invariant, all slots | `inv_all` | `Base`; `8 * eL N` rounds | PROVED |
| the tree of a leader that met a tree, as a depth-first tree | `exists_dt` | `Forest`; `MeetAt` for the leader | PROVED |
| kept links have no cycle (L5 (i)) | `exists_sink` | a map on a finite set; points outside `P` are fixed; labels of `x` and `τ x` differ if both are in `P`; the drop rule (third hypothesis) | PROVED |
| the state after phase L | `post_of_inv` | `Base`; `LinkInv` at the last slot boundary | PROVED |
| the pointer invariant after phase L, with the clause on the roots | `Post.forest` | `Post`; `Base` | PROVED |
| `Linked` after phase L | `Post.linked` | `Post`; `Base` | PROVED |
| `Grown` without the clause on the roots does not give `Linked` | `linked_fails_without_top` | none (one snapshot, `N = 2`, 4 nodes, 5 robots) | PROVED |

The hypothesis of `LinkOk` that every component has at least `N` robots is **not used**.  Of `Grown` only
the clauses `forest`, `regs` and `met` are used, so the older snapshot in it is arbitrary.

## How the proof goes

* **The tree** (`exists_dt`).  The component of a leader that met another tree has no link, and by
  `Forest.top` its flagged root is the top of the parent pointers.  So its settled robots are the sites of
  a depth-first tree, and a tour from the root finds the door in less than `4N` slots.
* **One round** (`round_step`) and **one slot** (`slot_L`).  Lights of other components on a node change
  nothing but `minIn` and `kid` at the joint steps.
* **The invariant** (`LinkInv`).  Each leader that met a tree is in one of twelve stages (`Stage`): look
  for the door, wait, first joint step (slot `aL N`: tell the label to the target), climb, collect the
  least label that arrived, look for the door again, wait, second joint step (slot `bL N`: enter the
  child list of the target), issue the link, climb, take the root flag away; or it has dropped the link.
  `Rec` gives the record of each settled robot from the slot number and the stages.
* **No cycle** (`exists_sink`).  On a cycle of kept links take the tree with the largest label: its
  target has a smaller label, and so has the tree before it.  Then the drop rule applies to it.
* **The new snapshot** (`Post.forest`).  Each new component is a union of old trees with exactly one tree
  that issued no link; it has one pointer for each other tree.  Child lists grow by the arrivals, in the
  order of their ports (`Post.kids`).

## Evidence that is a computation, not a proof

Before the proof the invariant was tested by running `core` (interpreted, outside the library) on 500
random synchronous runs, `N ≤ 16`: 2002 phases L with 212370 slots, 489 of them with a meeting, 845
meetings, 235 dropped links, no failure; the clause on the roots never failed at the start of phase L.  Planted
faults in the records were noticed when the field is read.  This is no part of a proof.  In the library
`lowCfg_run` evaluates 480 rounds of `core` for the counterexample in the kernel (`decide +kernel`);
that is a proof.

## Not covered

* That phase G ends with `Grown` (`GrowEndOk`), which now contains the clause on the roots.
* Whether a snapshot like `lowCfg` occurs in a run.
* Phase U (`SyncLinearUnify`).
* The number of robots in the new components (clause (e) of the invariant, `stage_size` in
  `SyncLinearDesign`), the size of the registers (obligation 8), and every other obligation.
* No survey row, no bound and no claim about the printed algorithm.

Import closure: 40 files (that of `SyncLinearGrow`, 39, and this file).

Moved from `Survey/Dispersion/SyncLinearLink.lean` (hub task 445), names and namespace unchanged: dispersion and
leader election both use it.
-/

set_option linter.unusedSimpArgs false

namespace MobilityMatters.Survey.Dispersion.SyncLinearLink

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.SyncLinearDesign
open MobilityMatters.Survey.Dispersion.SyncLinearPhases
open MobilityMatters.Survey.Dispersion.SyncLinearGrow

variable {n D k : ℕ}

section Tree

/-! ## The tree of a leader that met another tree -/

theorem hop_inj {S : Snap n D k} {v u : Fin n} {p q : ℕ} (h : S.hop v p = some u)
    (h' : S.hop v q = some u) : p = q := by
  unfold Snap.hop at h h'
  split at h
  · rename_i hp
    split at h
    · rename_i hp'
      split at h'
      · rename_i hq
        split at h'
        · rename_i hq'
          by_contra hne
          refine S.G.nbr_inj v ⟨p, hp⟩ ⟨q, hq⟩ hp' hq' (fun e => hne (congrArg Fin.val e)) ?_
          rw [Option.some.inj h, Option.some.inj h']
        · cases h'
      · cases h'
    · cases h
  · cases h

theorem rev_rev {S : Snap n D k} {v u : Fin n} {p : ℕ} (h : S.hop v p = some u) :
    revN (S.G.rev u) (revN (S.G.rev v) p) = p :=
  hop_inj (hop_rev (hop_rev h)) h

theorem stl_inj {S : Snap n D k} (hF : S.Forest) {i j : Fin k} (hi : S.role i = .stl)
    (hj : S.role j = .stl) (h : S.pos i = S.pos j) : i = j := by
  by_contra hne
  exact hF.apart i j hne (Or.inl hi) (Or.inl hj) h

theorem points_unique {S : Snap n D k} (hF : S.Forest) {i j j' : Fin k} {b : Bool}
    (h : S.Points i b j) (h' : S.Points i b j') : j = j' := by
  obtain ⟨_, h2, p, h3, h4⟩ := h
  obtain ⟨_, h2', p', h3', h4'⟩ := h'
  rw [h3] at h3'
  cases h3'
  rw [h4] at h4'
  exact stl_inj hF h2 h2' (Option.some.inj h4')

/-- A property that joined robots share is shared by a component. -/
theorem same_inv {S : Snap n D k} {P : Fin k → Prop} (h : ∀ i j, S.Joined i j → (P i ↔ P j))
    {i j : Fin k} (hs : S.Same i j) : P i ↔ P j := by
  induction hs with
  | rel a b hab => exact h a b hab
  | refl a => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

/-- `c` is reached from `i` by `e` parent pointers. -/
def Anc (S : Snap n D k) : ℕ → Fin k → Fin k → Prop
  | 0, c, i => i = c
  | e + 1, c, i => ∃ y, S.Points i true y ∧ Anc S e c y

section Tree
variable {S : Snap n D k}

theorem Anc.trans {e f : ℕ} {a b : Fin k} (h2 : Anc S f a b) :
    ∀ {i}, Anc S e b i → Anc S (e + f) a i := by
  induction e with
  | zero => intro i h; cases h; simpa using h2
  | succ e ih =>
    intro i h
    obtain ⟨y, h3, h4⟩ := h
    rw [Nat.succ_add]
    exact ⟨y, h3, ih h4⟩

theorem Anc.last {e : ℕ} {c : Fin k} : ∀ {i}, Anc S (e + 1) c i →
    ∃ c', S.Points c' true c ∧ Anc S e c' i := by
  induction e with
  | zero => rintro i ⟨y, h1, h2⟩; cases h2; exact ⟨i, h1, rfl⟩
  | succ e ih =>
    rintro i ⟨y, h1, h2⟩
    obtain ⟨c', h3, h4⟩ := ih h2
    exact ⟨c', h3, y, h1, h4⟩

theorem Anc.same {e : ℕ} {c : Fin k} : ∀ {i}, Anc S e c i → S.Same c i := by
  induction e with
  | zero => intro i h; cases h; exact Snap.Same.refl _
  | succ e ih =>
    rintro i ⟨y, h1, h2⟩
    exact (ih h2).trans (Relation.EqvGen.rel _ _ (Or.inl ⟨_, h1⟩) : S.Same i y).symm

theorem Anc.stl {e : ℕ} {c i : Fin k} (h : Anc S e c i) (hc : S.role c = .stl) : S.role i = .stl := by
  cases e with
  | zero => cases h; exact hc
  | succ e => obtain ⟨y, h1, _⟩ := h; exact h1.1

theorem Anc.inj (hF : S.Forest) {e : ℕ} {c c' : Fin k} : ∀ {i}, Anc S e c i → Anc S e c' i → c = c' := by
  induction e with
  | zero => intro i h h'; exact h.symm.trans h'
  | succ e ih =>
    rintro i ⟨y, h1, h2⟩ ⟨y', h1', h2'⟩
    cases points_unique hF h1 h1'
    exact ih h2 h2'

theorem Anc.depth (hF : S.Forest) {r : Fin k} (hr : (S.reg r).rec0.par = none) :
    ∀ {d d' i}, Anc S d r i → Anc S d' r i → d = d' := by
  have h0 : ∀ y, ¬ S.Points r true y := by
    rintro y ⟨_, _, p, hp, _⟩
    rw [show upPort (S.reg r) true = (S.reg r).rec0.par from rfl, hr] at hp
    cases hp
  intro d
  induction d with
  | zero =>
    intro d' i h h'
    cases h
    cases d' with
    | zero => rfl
    | succ d' => obtain ⟨y, h1, _⟩ := h'; exact absurd h1 (h0 y)
  | succ d ih =>
    intro d' i h h'
    obtain ⟨y, h1, h2⟩ := h
    cases d' with
    | zero => cases h'; exact absurd h1 (h0 y)
    | succ d' =>
      obtain ⟨y', h1', h2'⟩ := h'
      cases points_unique hF h1 h1'
      rw [ih h2 h2']

/-- A component without links whose root has no parent: every node is below the root. -/
theorem anc_all (hF : S.Forest) {r : Fin k} (hrs : S.role r = .stl)
    (hr : (S.reg r).rec0.par = none) (hl : ∀ i, S.Same r i → (S.reg i).rec0.link = none)
    {x : Fin k} (hx : S.Same r x) (hs : S.role x = .stl) : ∃ d, Anc S d r x := by
  have key : ∀ i j, S.Joined i j →
      ((S.Same r i → ∃ s, S.role s = .stl ∧ S.pos i = S.pos s ∧ ∃ d, Anc S d r s) ↔
        (S.Same r j → ∃ s, S.role s = .stl ∧ S.pos j = S.pos s ∧ ∃ d, Anc S d r s)) := by
    intro i j hij
    have hS : S.Same i j := Relation.EqvGen.rel _ _ hij
    have hS' : S.Same r i ↔ S.Same r j := ⟨fun h => h.trans hS, fun h => h.trans hS.symm⟩
    rw [hS']
    refine imp_congr_right fun hj => ?_
    rcases hij with ⟨b, hb⟩ | ⟨_, _, hp⟩
    · cases b with
      | false =>
        obtain ⟨_, _, p, hp, _⟩ := hb
        rw [show upPort (S.reg i) false = (S.reg i).rec0.link from rfl, hl i (hS'.2 hj)] at hp
        cases hp
      | true =>
        constructor
        · rintro ⟨s, h1, h2, d, h3⟩
          cases stl_inj hF hb.1 h1 h2
          cases d with
          | zero =>
            cases h3
            obtain ⟨_, _, p, hp, _⟩ := hb
            rw [show upPort (S.reg r) true = (S.reg r).rec0.par from rfl, hr] at hp
            cases hp
          | succ d =>
            obtain ⟨y, h4, h5⟩ := h3
            cases points_unique hF h4 hb
            exact ⟨j, hb.2.1, rfl, d, h5⟩
        · rintro ⟨s, h1, h2, d, h3⟩
          cases stl_inj hF hb.2.1 h1 h2
          exact ⟨i, hb.1, rfl, d + 1, j, hb, h3⟩
    · rw [hp]
  obtain ⟨s, h1, h2, d, h3⟩ := (same_inv key hx).1 (fun _ => ⟨r, hrs, rfl, 0, rfl⟩) hx
  cases stl_inj hF hs h1 h2
  exact ⟨d, h3⟩

/-- The child tree below a node, from the child lists. -/
theorem exists_rep (hF : S.Forest) {r : Fin k}
    (hr : (S.reg r).rec0.par = none) (hl : ∀ i, S.Same r i → (S.reg i).rec0.link = none) {B : ℕ}
    (hB : ∀ x d, Anc S d r x → d ≤ B) (m : ℕ) : ∀ (l : List (Fin k × Bool)) (y : Fin k) (o : Option ℕ)
      (d : ℕ), Anc S d r y → B < d + m → l.Nodup → (∀ x ∈ l, S.Points x.1 x.2 y) → S.Chained o l →
      ∃ F : Kids (Site k), Rep S none (y, false) o F ∧ F.sites.Nodup ∧
        ∀ x, x ∈ F.sites ↔ ∃ i, x = (i, false) ∧ ∃ c ∈ l, ∃ e, Anc S e c.1 i := by
  induction m with
  | zero => intro l y o d h1 h2; have := hB y d h1; omega
  | succ m ihm =>
    intro l
    induction l with
    | nil =>
      intro y o d _ _ _ _ h
      exact ⟨.nil, h, List.nodup_nil, fun x => by simp [Kids.sites]⟩
    | cons c l ihl =>
      intro y o d h1 h2 h3 h4 h5
      obtain ⟨c, b⟩ := c
      have hc : S.Points c b y := h4 _ List.mem_cons_self
      have hSy : S.Same r y := h1.same
      have hSc : S.Same r c := hSy.trans (Relation.EqvGen.rel _ _ (Or.inl ⟨b, hc⟩) : S.Same c y).symm
      have hb : b = true := by
        cases b with
        | true => rfl
        | false =>
          obtain ⟨_, _, p, hp, _⟩ := hc
          rw [show upPort (S.reg c) false = (S.reg c).rec0.link from rfl, hl c hSc] at hp
          cases hp
      subst hb
      have hdc : Anc S (d + 1) r c := ⟨y, hc, h1⟩
      obtain ⟨lc, k1, k2, k3⟩ := hF.kids c hc.1
      obtain ⟨A, a1, a2, a3⟩ := ihm lc c _ (d + 1) hdc (by omega) k1 (fun x hx => (k2 x).1 hx) k3
      obtain ⟨F, f1, f2, f3⟩ := ihl y (S.reg c).rec0.sib d h1 h2 (List.nodup_cons.1 h3).2
        (fun x hx => h4 x (List.mem_cons_of_mem _ hx)) h5.2
      have htrue : ∀ x ∈ l, x.2 = true := by
        rintro ⟨x, b⟩ hx
        cases b with
        | true => rfl
        | false =>
          have hp := h4 _ (List.mem_cons_of_mem _ hx)
          have hSx : S.Same r x := hSy.trans (Relation.EqvGen.rel _ _ (Or.inl ⟨_, hp⟩) : S.Same x y).symm
          obtain ⟨_, _, p, hp, _⟩ := hp
          rw [show upPort (S.reg x) false = (S.reg x).rec0.link from rfl, hl x hSx] at hp
          cases hp
      have hmemA : ∀ i, ((i, false) ∈ A.sites ↔ ∃ e, Anc S (e + 1) c i) := by
        intro i
        rw [a3]
        constructor
        · rintro ⟨i', h, x, hx, e, he⟩
          cases h
          have hp := (k2 x).1 hx
          have hx2 : x.2 = true := by
            obtain ⟨x, b⟩ := x
            cases b with
            | true => rfl
            | false =>
              have hSx : S.Same r x :=
                hSc.trans (Relation.EqvGen.rel _ _ (Or.inl ⟨_, hp⟩) : S.Same x c).symm
              obtain ⟨_, _, p, hp, _⟩ := hp
              rw [show upPort (S.reg x) false = (S.reg x).rec0.link from rfl, hl x hSx] at hp
              cases hp
          rw [hx2] at hp
          exact ⟨e, Anc.trans (e := e) (f := 1) ⟨c, hp, rfl⟩ he⟩
        · rintro ⟨e, he⟩
          obtain ⟨c', h6, h7⟩ := he.last
          exact ⟨i, rfl, (c', true), (k2 _).2 h6, e, h7⟩
      have hdF : ∀ i e c', (c', true) ∈ l → Anc S e c' i → Anc S (e + (d + 1)) r i := fun i e c' h6 h7 =>
        Anc.trans (f := d + 1) ⟨y, h4 _ (List.mem_cons_of_mem _ h6), h1⟩ h7
      obtain ⟨_, _, q, hq, hhop⟩ := hc
      refine ⟨.node (c, false) A F, ⟨_, S.pos y, S.pos c, ?_, rfl, hop_rev hhop, rfl, ?_, a1, f1⟩, ?_, ?_⟩
      · rw [h5.1, hq]; rfl
      · rw [rev_rev hhop]; exact hq
      · simp only [Kids.sites, List.nodup_cons, List.mem_append, not_or, List.nodup_append]
        refine ⟨⟨?_, ?_⟩, a2, f2, ?_⟩
        · intro h
          obtain ⟨e, he⟩ := (hmemA c).1 h
          have := Anc.depth hF hr (Anc.trans hdc he) hdc
          omega
        · intro h
          obtain ⟨i, h6, ⟨c', b'⟩, h7, e, h8⟩ := (f3 _).1 h
          cases h6
          cases htrue _ h7
          have := Anc.depth hF hr (hdF _ _ _ h7 h8) hdc
          have he : e = 0 := by omega
          subst he
          cases h8
          exact (List.nodup_cons.1 h3).1 h7
        · intro x hx z hz hxz
          subst hxz
          obtain ⟨i, h6, ⟨c', b'⟩, h7, e, h8⟩ := (f3 _).1 hz
          subst h6
          cases htrue _ h7
          obtain ⟨e', he'⟩ := (hmemA i).1 hx
          have := Anc.depth hF hr (hdF _ _ _ h7 h8) (Anc.trans hdc he')
          have he : e = e' + 1 := by omega
          subst he
          cases Anc.inj hF h8 he'
          exact (List.nodup_cons.1 h3).1 h7
      · intro x
        simp only [Kids.sites, List.mem_cons, List.mem_append]
        constructor
        · rintro (rfl | h | h)
          · exact ⟨c, rfl, _, Or.inl rfl, 0, rfl⟩
          · obtain ⟨i, rfl, _⟩ := (a3 _).1 h
            obtain ⟨e, he⟩ := (hmemA i).1 h
            exact ⟨i, rfl, _, Or.inl rfl, e + 1, he⟩
          · obtain ⟨i, h6, c', h7, h8⟩ := (f3 _).1 h
            exact ⟨i, h6, c', Or.inr h7, h8⟩
        · rintro ⟨i, rfl, c', rfl | h7, e, h8⟩
          · cases e with
            | zero => cases h8; exact Or.inl rfl
            | succ e => exact Or.inr (Or.inl ((hmemA i).2 ⟨e, h8⟩))
          · exact Or.inr (Or.inr ((f3 _).2 ⟨i, rfl, c', h7, e, h8⟩))

/-- **The tree of a component** without links whose root has no parent, as a child list. -/
theorem exists_tree (hF : S.Forest) {r : Fin k} (hrs : S.role r = .stl)
    (hr : (S.reg r).rec0.par = none) (hl : ∀ i, S.Same r i → (S.reg i).rec0.link = none) :
    ∃ F : Kids (Site k), Rep S none (r, false) (S.reg r).rec0.kid F ∧
      ((r, false) :: F.sites).Nodup ∧
      ∀ x, x ∈ (r, false) :: F.sites ↔ ∃ i, x = (i, false) ∧ S.Same r i ∧ S.role i = .stl := by
  classical
  obtain ⟨B, hB⟩ : ∃ B, ∀ x d, Anc S d r x → d ≤ B := by
    refine ⟨Finset.univ.sup fun x => if h : ∃ d, Anc S d r x then h.choose else 0, fun x d h => ?_⟩
    have h1 : ∃ d, Anc S d r x := ⟨d, h⟩
    refine le_trans (le_of_eq ?_) (Finset.le_sup (Finset.mem_univ x))
    rw [dite_eq_left h1]
    exact Anc.depth hF hr h h1.choose_spec
  obtain ⟨l, k1, k2, k3⟩ := hF.kids r hrs
  obtain ⟨F, f1, f2, f3⟩ := exists_rep hF hr hl hB (B + 1) l r _ 0 rfl (by omega) k1
    (fun x hx => (k2 x).1 hx) k3
  have hP : ∀ x ∈ l, S.Points x.1 true r := by
    rintro ⟨x, b⟩ hx
    have hp := (k2 _).1 hx
    cases b with
    | true => exact hp
    | false =>
      have hSx : S.Same r x := (Relation.EqvGen.rel _ _ (Or.inl ⟨_, hp⟩) : S.Same x r).symm
      obtain ⟨_, _, p, hp, _⟩ := hp
      rw [show upPort (S.reg x) false = (S.reg x).rec0.link from rfl, hl x hSx] at hp
      cases hp
  refine ⟨F, f1, List.nodup_cons.2 ⟨fun h => ?_, f2⟩, fun x => ?_⟩
  · obtain ⟨i, h1, c, h2, e, h3⟩ := (f3 _).1 h
    cases h1
    have := Anc.depth hF hr (Anc.trans (f := 1) ⟨r, hP c h2, rfl⟩ h3) (d' := 0) rfl
    omega
  · rw [List.mem_cons, f3]
    constructor
    · rintro (rfl | ⟨i, rfl, c, h2, e, h3⟩)
      · exact ⟨r, rfl, Snap.Same.refl r, hrs⟩
      · have h4 := Anc.trans (f := 1) ⟨r, hP c h2, rfl⟩ h3
        exact ⟨i, rfl, h4.same, h4.stl hrs⟩
    · rintro ⟨i, rfl, h1, h2⟩
      obtain ⟨d, hd⟩ := anc_all hF hrs hr hl h1 h2
      cases d with
      | zero => cases hd; exact Or.inl rfl
      | succ d =>
        obtain ⟨c, h3, h4⟩ := hd.last
        exact Or.inr ⟨i, rfl, (c, true), (k2 _).2 h3, d, h4⟩

end Tree

/-! ## Lengths and entries of a walk -/

theorem walk_length {α : Type} (F : Kids α) : ∀ y d, (F.walk y d).length = 2 * F.sites.length := by
  induction F with
  | nil => intro y d; rfl
  | node x a b iha ihb =>
    intro y d
    simp only [Kids.walk, Kids.sites, List.length_cons, List.length_append, iha, ihb]
    omega

theorem walk_dep_le {α : Type} (F : Kids α) : ∀ y d, ∀ v ∈ F.walk y d, v.dep ≤ d + F.sites.length := by
  induction F with
  | nil => intro y d v hv; cases hv
  | node x a b iha ihb =>
    intro y d v hv
    simp only [Kids.walk, List.mem_cons, List.mem_append] at hv
    simp only [Kids.sites, List.length_cons, List.length_append]
    rcases hv with rfl | hv | rfl | hv
    · dsimp only; omega
    · have := iha _ _ v hv; omega
    · dsimp only; omega
    · have := ihb _ _ v hv; omega

/-- Every site has a first entry. -/
theorem walk_first {α : Type} (F : Kids α) : ∀ y d, ∀ x ∈ F.sites, ∃ v ∈ F.walk y d,
    v.site = x ∧ v.came = none := by
  induction F with
  | nil => intro y d x hx; cases hx
  | node x a b iha ihb =>
    intro y d z hz
    simp only [Kids.sites, List.mem_cons, List.mem_append] at hz
    simp only [Kids.walk, List.mem_cons, List.mem_append]
    rcases hz with rfl | hz | hz
    · exact ⟨_, Or.inl rfl, rfl, rfl⟩
    · obtain ⟨v, h1, h2⟩ := iha x (d + 1) z hz; exact ⟨v, Or.inr (Or.inl h1), h2⟩
    · obtain ⟨v, h1, h2⟩ := ihb y d z hz; exact ⟨v, Or.inr (Or.inr (Or.inr h1)), h2⟩

/-! ## Data of a leader that met another tree -/

/-- The root, the door's node, the target, the port of the door and the child tree of the root. -/
structure Dt (k : ℕ) where
  r : Fin k
  v : Fin k
  y : Fin k
  p : ℕ
  a : Kids (Site k)

/-- The entries of the tour from the root. -/
def Dt.tour (d : Dt k) : List (Visit (Site k)) := ⟨(d.r, false), 0, none⟩ :: d.a.walk (d.r, false) 0

/-- What the data of the leader `ld` satisfy. -/
structure DtOk (S : Snap n D k) (N : ℕ) (ld : Fin k) (d : Dt k) : Prop where
  meet : MeetAt S N ld d.v d.p d.y
  same : S.Same ld d.r
  stl : S.role d.r = .stl
  flag : (S.reg d.r).rec0.root = true
  top : (S.reg d.r).rec0.par = none ∧ (S.reg d.r).rec0.link = none
  pos : S.pos ld = S.pos d.r
  rep : Rep S none (d.r, false) (S.reg d.r).rec0.kid d.a
  sites : ∀ x, x ∈ (d.r, false) :: d.a.sites ↔ ∃ i, x = (i, false) ∧ S.Same ld i ∧ S.role i = .stl
  nodup : ((d.r, false) :: d.a.sites).Nodup
  few : d.a.sites.length + 3 ≤ 2 * N

theorem exists_dt {S : Snap n D k} {N : ℕ} (hF : S.Forest) {ld v y : Fin k} {p : ℕ}
    (hM : MeetAt S N ld v p y) : ∃ d, DtOk S N ld d := by
  classical
  obtain ⟨r, h1, h2, h3, h4⟩ := hM.active.root
  have hL := hM.active.lead
  have htop := hF.top r h2 h3
  obtain ⟨F, f1, f2, f3⟩ := exists_tree hF h2 htop.1 fun i hi => hM.active.link i (h1.trans hi)
  have hs : ∀ x, x ∈ (r, false) :: F.sites ↔ ∃ i, x = (i, false) ∧ S.Same ld i ∧ S.role i = .stl := by
    intro x
    rw [f3]
    exact exists_congr fun i => and_congr_right fun _ => and_congr_left fun _ =>
      ⟨fun h => h1.trans h, fun h => h1.symm.trans h⟩
  refine ⟨⟨r, v, y, p, F⟩, hM, h1, h2, h3, htop, h4 ld (Snap.Same.refl _) (by rw [hL]; decide), f1, hs, f2, ?_⟩
  have h5 : (((r, false) :: F.sites).toFinset.image Prod.fst) ⊆ (S.team ld).erase ld := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨i, rfl, h6, h7⟩ := (hs x).1 (List.mem_toFinset.1 hx)
    refine Finset.mem_erase.2 ⟨fun h => ?_, S.mem_team.2 h6⟩
    dsimp only at h
    rw [h, hL] at h7
    cases h7
  have h6 := Finset.card_le_card h5
  rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup f2,
    Finset.card_erase_of_mem (S.mem_team.2 (Snap.Same.refl ld)), List.length_cons] at h6
  · have h7 := hM.active.small
    dsimp only
    omega
  · intro x hx z hz h
    obtain ⟨i, rfl, _⟩ := (hs x).1 (List.mem_toFinset.1 hx)
    obtain ⟨j, rfl, _⟩ := (hs z).1 (List.mem_toFinset.1 hz)
    exact congrArg (fun a => (a, false)) h

namespace DtOk
variable {S : Snap n D k} {N : ℕ} {ld : Fin k} {d : Dt k}

theorem tour_length (h : DtOk S N ld d) : d.tour.length + 5 ≤ 4 * N := by
  have := h.few
  simp only [Dt.tour, List.length_cons, walk_length]
  omega

theorem tour_dep (h : DtOk S N ld d) {w : Visit (Site k)} (hw : w ∈ d.tour) : w.dep + 3 ≤ 2 * N := by
  have := h.few
  rcases List.mem_cons.1 hw with rfl | hw
  · dsimp only; omega
  · have := walk_dep_le _ _ _ _ hw; omega

theorem tour_site (h : DtOk S N ld d) {w : Visit (Site k)} (hw : w ∈ d.tour) :
    ∃ i, w.site = (i, false) ∧ S.Same ld i ∧ S.role i = .stl := by
  rw [← h.sites]
  rcases List.mem_cons.1 hw with rfl | hw
  · exact List.mem_cons_self
  · rcases (walk_site _ _ _ _ hw).1 with h1 | h1
    · rw [h1]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ h1

theorem tour_first (h : DtOk S N ld d) {i : Fin k} (h1 : S.Same ld i) (h2 : S.role i = .stl) :
    ∃ w ∈ d.tour, w.site = (i, false) ∧ w.came = none := by
  rcases List.mem_cons.1 ((h.sites _).2 ⟨i, rfl, h1, h2⟩) with h3 | h3
  · exact ⟨_, List.mem_cons_self, h3.symm, rfl⟩
  · obtain ⟨w, h4, h5⟩ := walk_first _ (d.r, false) 0 _ h3
    exact ⟨w, List.mem_cons_of_mem _ h4, h5⟩

theorem tour_next (h : DtOk S N ld d) {pre post : List (Visit (Site k))}
    {w : Visit (Site k)} (he : d.tour = pre ++ w :: post) :
    (post = [] ∧ nxt S w = none ∧ w.dep = 0) ∨
      ∃ w' post', post = w' :: post' ∧ NextV S w w' := by
  obtain ⟨h2, _, h3, h4⟩ := walk_steps (S := S) d.a ⟨(d.r, false), 0, none⟩ h.rep
  obtain ⟨h5, h6⟩ := steps_mid he h2
  cases post with
  | nil => left; rw [h6] at h3 h4; exact ⟨rfl, h4, h3⟩
  | cons w post' => exact Or.inr ⟨w, post', rfl, h5.1⟩

theorem tour_root (_ : DtOk S N ld d) {w : Visit (Site k)} (hw : w ∈ d.tour) (hd : w.dep = 0) :
    w.site = (d.r, false) := by
  rcases List.mem_cons.1 hw with rfl | hw
  · rfl
  · exact (walk_dep _ _ _ _ hw).2 hd

theorem tour_parent (h : DtOk S N ld d) {w : Visit (Site k)} (hw : w ∈ d.tour) (hd : w.dep ≠ 0) :
    ∃ w' ∈ d.tour, w.dep = w'.dep + 1 ∧ ParentOf S w.site w'.site := by
  rcases List.mem_cons.1 hw with rfl | hw
  · exact absurd rfl hd
  · rcases walk_parent _ _ _ 0 h.rep w hw with h1 | ⟨w', h1 | h1, h2, h3⟩
    · exact absurd h1.2 hd
    · exact ⟨⟨(d.r, false), 0, none⟩, List.mem_cons_self, by rw [h2, h1.2], by rw [← h1.1]; exact h3⟩
    · exact ⟨w', List.mem_cons_of_mem _ h1, h2, h3⟩

end DtOk

end Tree

section Rounds

/-! ## One round of phase L -/

/-- The register after a round that ends at the clock `t`. -/
def fin (N t : ℕ) (a : Reg) : Reg :=
  if t = SyncLinearDesign.LE N then newStage { a with T := t } else { a with T := t }

theorem fin_lt {N t : ℕ} (h : t < SyncLinearDesign.LE N) (a : Reg) : fin N t a = { a with T := t } :=
  ite_eq_right (by omega)

theorem fin_end (N : ℕ) (a : Reg) :
    fin N (SyncLinearDesign.LE N) a = newStage { a with T := SyncLinearDesign.LE N } := ite_eq_left rfl

theorem fin_id (N t : ℕ) (a : Reg) : (fin N t a).id = a.id := by
  unfold fin newStage; split
  · split <;> rfl
  · rfl

theorem with_id {a : Reg} {x : ℕ} (h : a.id = x) : { a with id := x } = a := by subst h; rfl

theorem L0_lt (N : ℕ) : 0 < L0 N ∧ G0 N < L0 N ∧ L0 N + 8 * (18 * N + 24) = SyncLinearDesign.LE N := by
  unfold SyncLinearDesign.LE L2 L1 L0 G0; omega

theorem tick_fin {a : Reg} {N T : ℕ} (hN : a.N = N) (hT : a.T = T) (h1 : L0 N ≤ T) :
    tick a = fin N (T + 1) a := by
  have h2 := L0_lt N
  unfold tick fin
  simp only [hN, hT, beq_iff_eq]
  split
  · rfl
  · rw [ite_eq_right]
    simp only [Bool.or_eq_true, beq_iff_eq]
    omega

/-- What a robot in phase L looks like to the others. -/
structure Amb (b : Reg) : Prop where
  walk : b.walk = false
  trip : b.trip = 0
  cmd : b.cmd = .no ∨ (b.role = .lead ∧ (b.cmd = .link ∨ b.cmd = .noroot))
  lead : b.role = .lead → b.probe = 0 ∧ b.claim = 0 ∧ b.carry = false
  here : b.role = .stl → b.here = 1

theorem Amb.cmds {b : Reg} (h : Amb b) : b.cmd ≠ .take ∧ b.cmd ≠ .unpair ∧ b.cmd ≠ .pair := by
  rcases h.cmd with h | ⟨_, h | h⟩ <;> rw [h] <;> decide

theorem Amb.holder {b : Reg} (h : Amb b) : holder b = true ↔ b.role = .stl := by
  unfold SyncLinearDesign.holder
  constructor
  · intro h1; simp only [Bool.and_eq_true, beq_iff_eq] at h1; exact h1.1.1
  · intro h1; simp [h1, h.walk, h.here h1]

theorem find_none' {l : List Reg} {p : Reg → Bool} (h : ∀ b ∈ l, p b = false) : l.find? p = none :=
  List.find?_eq_none.2 fun b hb => by simp [h b hb]

theorem find_only {l : List Reg} {p : Reg → Bool} {W : Reg} (hW : W ∈ l) (hp : p W = true)
    (hu : ∀ b ∈ l, p b = true → b = W) : l.find? p = some W := by
  cases h : l.find? p with
  | none => exact absurd hp (by simpa using List.find?_eq_none.1 h W hW)
  | some b => rw [hu b (List.mem_of_find?_eq_some h) (List.find?_some h)]

variable {deg : ℕ} {rv : ℕ → ℕ} {co : List Reg} {i l N T : ℕ}

theorem core_free_of {o : Reg} {x : Out} (hf : o.fresh = false) (hr : o.role = .free)
    (hx : freeStep deg rv o co (o.T % 8) = x) (hn : x.1.role ≠ .neu) :
    core deg rv o co = (tick x.1, x.2) := by
  have hn' : (x.1.role == .neu) = false := by simpa using hn
  have h1 : (o.role == .stl) = false := by rw [hr]; rfl
  have h2 : (o.role == .neu) = false := by rw [hr]; rfl
  unfold core
  simp only [hf, h1, h2, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
  simp only [hr, hx, hn', Bool.false_eq_true, ite_false]

theorem core_leader_of {o : Reg} {x : Out} (hf : o.fresh = false) (hr : o.role = .lead)
    (hx : leader deg rv o co (o.T % 8) = x) (hn : x.1.role ≠ .neu) :
    core deg rv o co = (tick x.1, x.2) := by
  have hn' : (x.1.role == .neu) = false := by simpa using hn
  have h1 : (o.role == .stl) = false := by rw [hr]; rfl
  have h2 : (o.role == .neu) = false := by rw [hr]; rfl
  unfold core
  simp only [hf, h1, h2, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
  simp only [hr, hx, hn', Bool.false_eq_true, ite_false]

theorem core_neu_L (h : ∀ b ∈ co, Amb b) : core deg rv (neuReg i) co = (neuReg i, none) := by
  have h1 : (co.find? fun b => b.role == .lead && b.cmd == .take) = none :=
    find_none' fun b hb => by simp [(h b hb).cmds.1]
  simp [core, neutralStep, h1, neuReg]

theorem core_free_L (hT : L0 N ≤ T) (h : ∀ b ∈ co, Amb b) :
    core deg rv (freeReg i l N T) co = (fin N (T + 1) (freeReg i l N T), none) := by
  have h1 : (co.find? fun b => b.walk && b.mode == .t2end && b.fini) = none :=
    find_none' fun b hb => by simp [(h b hb).walk]
  have h2 : ∀ r, freeStep deg rv (freeReg i l N T) co r = (freeReg i l N T, none) := by
    intro r
    have h1' : (if r == 1 then co.find? fun b => b.walk && b.mode == .t2end && b.fini else none) = none := by
      split
      · exact h1
      · rfl
    unfold freeStep
    simp only [freeReg, Bool.false_eq_true, ite_false] at h1' ⊢
    rw [h1']
    simp only [show ((0 : ℕ) == 2) = false from rfl, Bool.false_eq_true, ite_false]
    split
    · rfl
    · rename_i b hb
      have hbm := List.mem_of_find?_eq_some hb
      have hb' := List.find?_some hb
      have ha := h b hbm
      have hl : b.role = .lead := by
        simp only [ha.walk, Bool.false_and, Bool.or_false, Bool.and_eq_true, beq_iff_eq] at hb'
        exact hb'.1
      obtain ⟨h3, h4, h5⟩ := ha.lead hl
      simp [ha.walk, follow, ha.cmds.1, ha.cmds.2.1, h3, h4, h5]
  rw [core_free_of rfl rfl (h2 _) (by simp [freeReg])]
  exact congrArg (fun a => (a, none)) (tick_fin (a := freeReg i l N T) rfl rfl hT)

/-- Arrivals of phase L at a settled robot. -/
def upd (R : NodeRec) (co : List Reg) : NodeRec :=
  { R with
    minIn := omin R.minIn (minO ((co.filter fun b => b.role == .lead && b.mode == .at1).map (·.lab)))
    kid := match minO ((co.filter fun b => b.role == .lead && b.mode == .at2).filterMap (·.ap)) with
      | some p => some p
      | none => R.kid }

/-- The effect of the commands of phase L. -/
def ex (L : Reg) (R : NodeRec) : NodeRec :=
  match L.cmd with
  | .link => { R with link := L.a1, lsib := L.a2 }
  | .noroot => { R with root := false }
  | _ => R

theorem ex_ex (L : Reg) (R : NodeRec) : ex L (ex L R) = ex L R := by
  cases h : L.cmd <;> simp [ex, h]

theorem settlerRest_L {R : NodeRec} (hT : L0 N ≤ T) (h : ∀ b ∈ co, Amb b) (r : ℕ) :
    settlerRest (stlReg i l N T R) co r = (stlReg i l N T (if r = 0 then upd R co else R), none) := by
  have h1 : ∀ a : Reg, (if r == 4 then
      co.find? fun b => b.role == .stl && b.trip == 1 && b.lab == a.lab && b.here == 2
    else none) = none := by
    intro a
    split
    · exact find_none' fun b hb => by simp [(h b hb).trip]
    · rfl
  unfold settlerRest
  by_cases hr : r = 0
  · subst hr
    have h2 : decide (L0 (stlReg i l N T R).N ≤ (stlReg i l N T R).T) = true := decide_eq_true hT
    simp only [h2, beq_self_eq_true, Bool.and_self, ite_true]
    rfl
  · have h2 : (r == 0) = false := by simpa using hr
    simp only [h2, Bool.and_false, Bool.false_eq_true, ite_false, h1, hr]

theorem core_stl_of {R R' : NodeRec} (hT : L0 N ≤ T)
    (h : settler (stlReg i l N T R) co (T % 8) = (stlReg i l N T R', none)) :
    core deg rv (stlReg i l N T R) co = (fin N (T + 1) (stlReg i l N T R'), none) := by
  have h0 := L0_lt N
  have h1 : (T == 0) = false := by simp; omega
  have h4 := tick_fin (a := stlReg i l N T R') rfl rfl hT
  have h5 : (stlReg i l N T R).T = T := rfl
  have h6 : (stlReg i l N T R).role = .stl := rfl
  have h7 : (stlReg i l N T R).walk = false := rfl
  have h8 : (stlReg i l N T R).fresh = false := rfl
  have h9 : (stlReg i l N T R').role = .stl := rfl
  unfold core
  simp only [h5, h1, h6, h8, Bool.false_and, Bool.false_eq_true, ite_false, h7, h, h4, h9]
  rfl

theorem settler_eq (R : NodeRec) (r : ℕ) :
    settler (stlReg i l N T R) co r = settlerOne (stlReg i l N T R) co r := by
  unfold settler
  simp [stlReg]

/-- A settled robot without a command. -/
theorem core_stl_L {R : NodeRec} (hT : L0 N ≤ T) (h : ∀ b ∈ co, Amb b)
    (hc : ∀ b ∈ co, b.role = .lead → b.lab = l → b.cmd = .no) :
    core deg rv (stlReg i l N T R) co =
      (fin N (T + 1) (stlReg i l N T (if T % 8 = 0 then upd R co else R)), none) := by
  refine core_stl_of hT ?_
  rw [settler_eq, settlerOne, find_none', ← settlerRest_L hT h]
  intro b hb
  have ha := h b hb
  rcases ha.cmd with h1 | ⟨h1, h2⟩
  · simp [h1]
  · have h3 : b.lab ≠ l := fun h3 => by rw [hc b hb h1 h3] at h2; rcases h2 with h2 | h2 <;> cases h2
    have h4 : (b.lab == (stlReg i l N T R).lab) = false := by simpa [stlReg] using h3
    simp only [h4, ha.walk, Bool.or_self, Bool.and_false]

/-- A settled robot that obeys its leader `W`. -/
theorem core_stl_cmd {R : NodeRec} {W : Reg} (hT : L0 N ≤ T) (hr : T % 8 ≠ 0) (h : ∀ b ∈ co, Amb b)
    (hW : W ∈ co) (h1 : W.role = .lead) (h2 : W.lab = l) (h3 : W.cmd ≠ .no)
    (hu : ∀ b ∈ co, b.role = .lead → b.lab = l → b = W) :
    core deg rv (stlReg i l N T R) co = (fin N (T + 1) (stlReg i l N T (ex W R)), none) := by
  refine core_stl_of hT ?_
  have hA := h W hW
  have hc := hA.cmds
  rw [settler_eq, settlerOne, find_only hW]
  · have h4 : (W.cmd == .pair) = false := by simpa using hc.2.2
    have h5 : applyCmd (stlReg i l N T R) W = stlReg i l N T (ex W R) := by
      rcases hA.cmd with h6 | ⟨_, h6 | h6⟩
      · exact absurd h6 h3
      · simp [applyCmd, ex, h6, setRec, recHere, stlReg]
      · simp [applyCmd, ex, h6, setRec, recHere, stlReg]
    have h6 : ((stlReg i l N T (ex W R)).role == .neu) = false := rfl
    simp only [h4, h5, h6, Bool.false_eq_true, ite_false]
    rw [settlerRest_L hT h, ite_eq_right hr]
  · simp [h1, h2, h3, hc.1, hc.2.1, stlReg]
  · intro b hb hp
    have ha := h b hb
    simp only [ha.walk, Bool.false_or, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hp
    refine hu b hb ?_ hp.2
    rcases ha.cmd with h6 | h6
    · exact absurd h6 hp.1.1.1.2
    · exact h6.1

/-- The modes that `leader` hands to `linkStep`. -/
def lm : Mode → Bool
  | .cover | .expand | .ret | .uncover => false
  | _ => true

/-- The register of a leader in phase L. -/
structure LW (i l N : ℕ) (Y : Reg) : Prop where
  id : Y.id = i
  lab : Y.lab = l
  N : Y.N = N
  role : Y.role = .lead
  fresh : Y.fresh = false
  walk : Y.walk = false
  trip : Y.trip = 0
  probe : Y.probe = 0
  claim : Y.claim = 0
  carry : Y.carry = false
  mode : lm Y.mode = true
  cmd : Y.cmd = .no ∨ Y.cmd = .link ∨ Y.cmd = .noroot

theorem LW.withT {Y : Reg} (h : LW i l N Y) (t : ℕ) : LW i l N { Y with T := t } :=
  ⟨h.id, h.lab, h.N, h.role, h.fresh, h.walk, h.trip, h.probe, h.claim, h.carry, h.mode, h.cmd⟩

theorem core_lead_of {Y Z : Reg} {m : Option ℕ} (hY : LW i l N Y) (hZ : LW i l N Z) (hT : L0 N ≤ T)
    (h : leader deg rv { Y with T := T } co (T % 8) = ({ Z with T := T }, m)) :
    core deg rv { Y with T := T } co = (fin N (T + 1) Z, m) := by
  have h4 := tick_fin (a := { Z with T := T }) (N := N) (T := T) hZ.N rfl hT
  rw [core_leader_of (o := { Y with T := T }) hY.fresh hY.role h
    (by rw [show ({ Z with T := T } : Reg).role = Z.role from rfl, hZ.role]; decide)]
  exact congrArg (fun a => (a, m)) h4

theorem leadStart_id {a : Reg} (h1 : a.T ≠ G0 a.N) (h2 : a.T ≠ L0 a.N) : leadStart a = a := by
  unfold leadStart
  simp [h1, h2]

theorem leadStart_later {Y : Reg} (hY : LW i l N Y) (hT : L0 N < T) :
    leadStart { Y with T := T } = { Y with T := T } := by
  have h0 := L0_lt N
  have h1 := hY.N
  refine leadStart_id ?_ ?_
  · change T ≠ G0 Y.N; rw [h1]; omega
  · change T ≠ L0 Y.N; rw [h1]; omega

theorem leader_mid {o Y₁ : Reg} {r : ℕ} (hp : o.probe = 0) (hr : r ≠ 7) (h0 : leadStart o = Y₁)
    (hc : Y₁.claim = 0) (hm : lm Y₁.mode = true) :
    leader deg rv o co r = (linkStep rv Y₁ co r, none) := by
  have h1 : (o.probe == 2) = false := by rw [hp]; rfl
  have h2 : (r == 7) = false := by simpa using hr
  have h3 : (Y₁.claim == 3) = false := by rw [hc]; rfl
  have h4 : (Y₁.claim == 4) = false := by rw [hc]; rfl
  unfold leader
  simp only [h1, h2, h0, h3, h4, Bool.false_eq_true, ite_false]
  revert hm
  cases Y₁.mode <;> simp [lm]

/-- A leader in the rounds `0` to `6`. -/
theorem core_lead_L {Y Y₁ Z : Reg} (hY : LW i l N Y) (hZ : LW i l N Z) (hT : L0 N ≤ T) (hr : T % 8 ≠ 7)
    (h0 : leadStart { Y with T := T } = Y₁) (h1 : LW i l N Y₁)
    (h : linkStep rv Y₁ co (T % 8) = { Z with T := T }) :
    core deg rv { Y with T := T } co = (fin N (T + 1) Z, none) :=
  core_lead_of hY hZ hT ((leader_mid (o := { Y with T := T }) hY.probe hr h0 h1.claim h1.mode).trans
    (congrArg (fun a => (a, none)) h))

/-- The register of a leader after the move of round `7`. -/
def endY (Z : Reg) : Reg := { Z with dep := newDep Z, mv := none, cmd := .no, dmv := 0, got := false }

theorem LW.endY {Z : Reg} (h : LW i l N Z) : LW i l N (endY Z) :=
  ⟨h.id, h.lab, h.N, h.role, h.fresh, h.walk, h.trip, h.probe, h.claim, h.carry, h.mode, Or.inl rfl⟩

theorem leader_7 {o : Reg} (hp : o.probe = 0) (hc : o.claim = 0) (hm : lm o.mode = true) :
    leader deg rv o co 7 = (endY o, o.mv) := by
  have h1 : (o.probe == 2) = false := by rw [hp]; rfl
  have h2 : (o.probe == 1) = false := by rw [hp]; rfl
  have h3 : (o.mode == Mode.cover) = false := by
    revert hm; cases o.mode <;> simp [lm]
  unfold leader endY
  simp only [h1, h2, h3, hc, Bool.false_and, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  cases hv : o.mv <;> simp [hc, hv, newDep]

theorem core_lead_7 {Z : Reg} (hZ : LW i l N Z) (hT : L0 N ≤ T) (hr : T % 8 = 7) :
    core deg rv { Z with T := T } co = (fin N (T + 1) (endY Z), Z.mv) := by
  refine core_lead_of hZ hZ.endY hT ?_
  rw [hr]
  exact leader_7 (o := { Z with T := T }) hZ.probe hZ.claim hZ.mode

/-! ## One slot of phase L -/

variable {S S₁ S₂ : Snap n D k}

/-- The state at the clock `T`: `rec` are the records of the settled robots, `Y` the registers and `Q`
the nodes of the leaders.  The others are as in `S`. -/
structure Stt (S S₁ : Snap n D k) (N T : ℕ) (rec : Fin k → NodeRec) (Y : Fin k → Reg)
    (Q : Fin k → Fin n) : Prop where
  graph : S₁.G = S.G
  neu : ∀ i, S.role i = .neu → S₁.reg i = S.reg i ∧ S₁.pos i = S.pos i
  free : ∀ i, S.role i = .free →
    S₁.reg i = fin N T (freeReg (S.reg i).id (S.reg i).lab N 0) ∧ S₁.pos i = S.pos i
  stl : ∀ i, S.role i = .stl →
    S₁.reg i = fin N T (stlReg (S.reg i).id (S.reg i).lab N 0 (rec i)) ∧ S₁.pos i = S.pos i
  lead : ∀ i, S.role i = .lead → S₁.reg i = fin N T (Y i) ∧ S₁.pos i = Q i

/-- All leaders have registers of phase L. -/
def LWs (S : Snap n D k) (N : ℕ) (Y : Fin k → Reg) : Prop :=
  ∀ i, S.role i = .lead → LW (S.reg i).id (S.reg i).lab N (Y i)

section Slot
variable {rec rec' : Fin k → NodeRec} {Y Z : Fin k → Reg} {Q Q' : Fin k → Fin n}

theorem role_cases (S : Snap n D k) (i : Fin k) :
    S.role i = .neu ∨ S.role i = .free ∨ S.role i = .stl ∨ S.role i = .lead := by
  cases S.role i <;> simp

theorem Stt.amb (h : Stt S S₁ N T rec Y Q) (hP : ∀ i, PhaseReg N (L0 N) (S.reg i))
    (hT : T < SyncLinearDesign.LE N) (hY : LWs S N Y) (i : Fin k) : Amb (S₁.reg i) := by
  rcases role_cases S i with h1 | h1 | h1 | h1
  · rw [(h.neu i h1).1]
    rcases hP i with h2 | ⟨_, _, h2, _⟩ | ⟨_, h2⟩ | ⟨_, _, _, _, h2⟩
    · rw [h2]; exact ⟨rfl, rfl, Or.inl rfl, fun h => (by cases h), fun h => (by cases h)⟩
    all_goals exact absurd h1 (by unfold Snap.role; rw [h2]; simp [stlReg, freeReg, leadReg])
  · rw [(h.free i h1).1, fin_lt hT]
    exact ⟨rfl, rfl, Or.inl rfl, fun h => (by cases h), fun h => (by cases h)⟩
  · rw [(h.stl i h1).1, fin_lt hT]
    exact ⟨rfl, rfl, Or.inl rfl, fun h => (by cases h), fun _ => rfl⟩
  · rw [(h.lead i h1).1, fin_lt hT]
    have h2 := hY i h1
    refine ⟨h2.walk, h2.trip, ?_, fun _ => ⟨h2.probe, h2.claim, h2.carry⟩, fun h => ?_⟩
    · rcases h2.cmd with h3 | h3
      · exact Or.inl h3
      · exact Or.inr ⟨h2.role, h3⟩
    · have := h2.role; rw [show ({ Y i with T := T } : Reg).role = (Y i).role from rfl, this] at h; cases h

theorem Stt.role (h : Stt S S₁ N T rec Y Q) (hT : T < SyncLinearDesign.LE N) (hY : LWs S N Y)
    (i : Fin k) : S₁.role i = S.role i := by
  unfold Snap.role
  rcases role_cases S i with h1 | h1 | h1 | h1
  · rw [(h.neu i h1).1]
  · rw [(h.free i h1).1, fin_lt hT]; exact h1.symm
  · rw [(h.stl i h1).1, fin_lt hT]; exact h1.symm
  · rw [(h.lead i h1).1, fin_lt hT]; exact (hY i h1).role.trans h1.symm

/-- A robot of a list of co-located robots with the role of a leader is a leader. -/
theorem Stt.co_lead (h : Stt S S₁ N T rec Y Q) (hT : T < SyncLinearDesign.LE N) (hY : LWs S N Y)
    {i : Fin k} (hc : CoOf S₁ i co) {b : Reg} (hb : b ∈ co) (hr : b.role = .lead) :
    ∃ j, j ≠ i ∧ S.role j = .lead ∧ Q j = S₁.pos i ∧ b = { Y j with T := T } := by
  obtain ⟨j, h1, h2, rfl⟩ := hc.mem.1 hb
  have h3 : S.role j = .lead := (h.role hT hY j).symm.trans hr
  obtain ⟨h4, h5⟩ := h.lead j h3
  exact ⟨j, h1, h3, h5.symm.trans h2, by rw [h4, fin_lt hT]⟩

/-- One round, from what the leaders and the settled robots compute. -/
theorem round_step (h : Stt S S₁ N T rec Y Q) (hR : Round S₁ S₂)
    (hP : ∀ i, PhaseReg N (L0 N) (S.reg i)) (h0 : L0 N ≤ T) (hT : T < SyncLinearDesign.LE N)
    (hY : LWs S N Y) (hZ : LWs S N Z)
    (hl : ∀ i, S.role i = .lead → ∀ co, CoOf S₁ i co → ∃ m,
      core (S.G.degree (Q i)) (revN (S.G.rev (Q i))) { Y i with T := T } co = (fin N (T + 1) (Z i), m) ∧
        Q' i = goTo S (Q i) m)
    (hs : ∀ i, S.role i = .stl → ∀ co, CoOf S₁ i co → ∀ deg rv,
      core deg rv (stlReg (S.reg i).id (S.reg i).lab N T (rec i)) co =
        (fin N (T + 1) (stlReg (S.reg i).id (S.reg i).lab N 0 (rec' i)), none)) :
    Stt S S₂ N (T + 1) rec' Z Q' := by
  have hA := h.amb hP hT hY
  have hAc : ∀ i co, CoOf S₁ i co → ∀ b ∈ co, Amb b := by
    intro i co hc b hb
    obtain ⟨j, _, _, rfl⟩ := hc.mem.1 hb
    exact hA j
  refine ⟨hR.graph.trans h.graph, fun i h1 => ?_, fun i h1 => ?_, fun i h1 => ?_, fun i h1 => ?_⟩ <;>
    obtain ⟨co, hc, h2, h3⟩ := hR.step i
  · obtain ⟨h4, h5⟩ := h.neu i h1
    have h6 : S.reg i = neuReg (S.reg i).id := by
      rcases hP i with h2 | ⟨_, _, h2, _⟩ | ⟨_, h2⟩ | ⟨_, _, _, _, h2⟩
      · exact h2
      all_goals exact absurd h1 (by unfold Snap.role; rw [h2]; simp [stlReg, freeReg, leadReg])
    unfold outOf at h2 h3
    rw [h4, h6, core_neu_L (hAc i co hc)] at h2 h3
    exact ⟨h2.trans h6.symm, h3.trans h5⟩
  · obtain ⟨h4, h5⟩ := h.free i h1
    unfold outOf at h2 h3
    rw [h4, fin_lt hT] at h2 h3
    rw [show ({ freeReg (S.reg i).id (S.reg i).lab N 0 with T := T } : Reg) =
      freeReg (S.reg i).id (S.reg i).lab N T from rfl, core_free_L h0 (hAc i co hc)] at h2 h3
    exact ⟨h2.trans (with_id (fin_id _ _ _)), h3.trans h5⟩
  · obtain ⟨h4, h5⟩ := h.stl i h1
    unfold outOf at h2 h3
    rw [h4, fin_lt hT] at h2 h3
    rw [show ({ stlReg (S.reg i).id (S.reg i).lab N 0 (rec i) with T := T } : Reg) =
      stlReg (S.reg i).id (S.reg i).lab N T (rec i) from rfl, hs i h1 co hc] at h2 h3
    exact ⟨h2.trans (with_id (fin_id _ _ _)), h3.trans h5⟩
  · obtain ⟨h4, h5⟩ := h.lead i h1
    obtain ⟨m, h6, h7⟩ := hl i h1 co hc
    unfold outOf at h2 h3
    rw [h4, fin_lt hT, h5, h.graph, h6] at h2 h3
    refine ⟨h2.trans (with_id ?_), h3.trans ?_⟩
    · rw [fin_id, (hZ i h1).id]; exact (hY i h1).id.symm
    · rw [h7]; exact goTo_congr h.graph _ _

open Classical in
/-- The records after the commands of the leaders. -/
noncomputable def obey (S : Snap n D k) (Z : Fin k → Reg) (Q : Fin k → Fin n) (rec : Fin k → NodeRec)
    (i : Fin k) : NodeRec :=
  if h : ∃ ld, S.role ld = .lead ∧ Q ld = S.pos i ∧ (S.reg ld).lab = (S.reg i).lab ∧ (Z ld).cmd ≠ .no
  then ex (Z h.choose) (rec i) else rec i

theorem obey_obey (i : Fin k) : obey S Z Q (obey S Z Q rec) i = obey S Z Q rec i := by
  unfold obey
  split
  · exact ex_ex _ _
  · rfl

theorem obey_none {i : Fin k} (h : ∀ ld, S.role ld = .lead → Q ld = S.pos i →
    (S.reg ld).lab = (S.reg i).lab → (Z ld).cmd = .no) : obey S Z Q rec i = rec i := by
  unfold obey
  rw [dite_eq_right]
  rintro ⟨ld, h1, h2, h3, h4⟩
  exact h4 (h ld h1 h2 h3)

/-- Different leaders have different labels, if one of them gives a command. -/
def OneBoss (S : Snap n D k) (Z : Fin k → Reg) : Prop :=
  ∀ ld ld', S.role ld = .lead → S.role ld' = .lead → (Z ld).cmd ≠ .no →
    (S.reg ld').lab = (S.reg ld).lab → ld' = ld

theorem obey_some (hu : OneBoss S Z) {i ld : Fin k} (h1 : S.role ld = .lead) (h2 : Q ld = S.pos i)
    (h3 : (S.reg ld).lab = (S.reg i).lab) (h4 : (Z ld).cmd ≠ .no) :
    obey S Z Q rec i = ex (Z ld) (rec i) := by
  have h : ∃ ld, S.role ld = .lead ∧ Q ld = S.pos i ∧ (S.reg ld).lab = (S.reg i).lab ∧ (Z ld).cmd ≠ .no :=
    ⟨ld, h1, h2, h3, h4⟩
  unfold obey
  rw [dite_eq_left h, hu ld h.choose h1 h.choose_spec.1 h4 (h.choose_spec.2.2.1.trans h3.symm)]

/-- The settled robots in the rounds `1` to `7`. -/
theorem stl_obey (h : Stt S S₁ N T rec Z Q) (hP : ∀ i, PhaseReg N (L0 N) (S.reg i)) (h0 : L0 N ≤ T)
    (hT : T < SyncLinearDesign.LE N) (hr : T % 8 ≠ 0) (hZ : LWs S N Z) (hu : OneBoss S Z) :
    ∀ i, S.role i = .stl → ∀ co, CoOf S₁ i co → ∀ deg rv,
      core deg rv (stlReg (S.reg i).id (S.reg i).lab N T (rec i)) co =
        (fin N (T + 1) (stlReg (S.reg i).id (S.reg i).lab N 0 (obey S Z Q rec i)), none) := by
  intro i h1 co hc deg rv
  have hA : ∀ b ∈ co, Amb b := by
    intro b hb
    obtain ⟨j, _, _, rfl⟩ := hc.mem.1 hb
    exact h.amb hP hT hZ j
  have hp := (h.stl i h1).2
  by_cases hx : ∃ ld, S.role ld = .lead ∧ Q ld = S.pos i ∧ (S.reg ld).lab = (S.reg i).lab ∧ (Z ld).cmd ≠ .no
  · obtain ⟨ld, h2, h3, h4, h5⟩ := hx
    rw [obey_some hu h2 h3 h4 h5]
    have hW : ({ Z ld with T := T } : Reg) ∈ co := by
      refine hc.mem.2 ⟨ld, fun e => ?_, ?_, ?_⟩
      · rw [e, h1] at h2; cases h2
      · rw [(h.lead ld h2).2, hp, h3]
      · rw [(h.lead ld h2).1, fin_lt hT]
    refine (core_stl_cmd h0 hr hA hW (hZ ld h2).role ((hZ ld h2).lab.trans h4) h5 ?_).trans rfl
    intro b hb h6 h7
    obtain ⟨j, _, h8, _, rfl⟩ := h.co_lead hT hZ hc hb h6
    rw [hu ld j h2 h8 h5 (((hZ j h8).lab.symm.trans h7).trans h4.symm)]
  · rw [obey_none fun ld h2 h3 h4 => by_contra fun h5 => hx ⟨ld, h2, h3, h4, h5⟩]
    refine (core_stl_L h0 hA ?_).trans ?_
    · intro b hb h6 h7
      obtain ⟨j, _, h8, h9, rfl⟩ := h.co_lead hT hZ hc hb h6
      by_contra h5
      exact hx ⟨j, h8, h9.trans hp, (hZ j h8).lab.symm.trans h7, h5⟩
    · rw [ite_eq_right hr]; rfl

/-- In the rounds `1` to `6` the leader does nothing. -/
def Idles (S : Snap n D k) (l : ℕ) (Z : Reg) (v : Fin n) : Prop :=
  Z.got = true ∨ Z.mode = .w1 ∨ Z.mode = .w2 ∨ Z.mode = .at1 ∨ Z.mode = .at2 ∨ Z.mode = .idle ∨
    (Z.mode = .upA ∧ Z.dep = 0) ∨ ∀ i, S.role i = .stl → S.pos i = v → (S.reg i).lab ≠ l

theorem link_idle {Z : Reg} {r : ℕ} (hr : r ≠ 0) (hrd : rd Z co r = none ∨ Z.mode = .w1 ∨ Z.mode = .w2 ∨
    Z.mode = .at1 ∨ Z.mode = .at2 ∨ Z.mode = .idle ∨ (Z.mode = .upA ∧ Z.dep = 0)) :
    linkStep rv Z co r = Z := by
  have h0 : (r == 0) = false := by simpa using hr
  rcases hrd with h | h | h | h | h | h | ⟨h, h'⟩
  · unfold linkStep findStep collectStep
    simp only [h, h0]
    cases Z.mode <;> simp
  all_goals simp [linkStep, h0, h]
  simp [h']

theorem mid_round (h : Stt S S₁ N T rec Z Q) (hR : Round S₁ S₂)
    (hP : ∀ i, PhaseReg N (L0 N) (S.reg i)) (h0 : L0 N < T) (hT : T < SyncLinearDesign.LE N)
    (hr : T % 8 ≠ 0) (hr' : T % 8 ≠ 7) (hZ : LWs S N Z) (hu : OneBoss S Z)
    (hI : ∀ i, S.role i = .lead → Idles S (S.reg i).lab (Z i) (Q i)) :
    Stt S S₂ N (T + 1) (obey S Z Q rec) Z Q := by
  refine round_step h hR hP h0.le hT hZ hZ (fun i h1 co hc => ⟨none, ?_, rfl⟩)
    (stl_obey h hP h0.le hT hr hZ hu)
  have hW := hZ i h1
  refine core_lead_L hW hW h0.le hr' (leadStart_later hW h0) (hW.withT T) ?_
  refine link_idle hr ?_
  have key : (∀ i', S.role i' = .stl → S.pos i' = Q i → (S.reg i').lab ≠ (S.reg i).lab) →
      rd { Z i with T := T } co (T % 8) = none := by
    intro h2
    unfold rd
    split
    · refine find_none' fun b hb => ?_
      obtain ⟨j, _, h3, rfl⟩ := hc.mem.1 hb
      by_contra h4
      rw [Bool.not_eq_false, Bool.and_eq_true, (h.amb hP hT hZ j).holder, beq_iff_eq] at h4
      have h5 : S.role j = .stl := (h.role hT hZ j).symm.trans h4.1
      obtain ⟨h6, h7⟩ := h.stl j h5
      refine h2 j h5 (h7.symm.trans (h3.trans (h.lead i h1).2)) ?_
      have h8 := h4.2
      rw [h6, fin_lt hT] at h8
      exact h8.trans hW.lab
    · rfl
  rcases hI i h1 with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
  · left; unfold rd; simp [h2]
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h2))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2)))))
  · exact Or.inl (key h2)

/-- **One slot of phase L**: from what the leaders compute in round `0` (`Z`) and what the settled
robots record then (`rec'`). -/
theorem slot_L {sn : ℕ → Snap n D k} (hR : ∀ r < 8, Round (sn r) (sn (r + 1)))
    (hP : ∀ i, PhaseReg N (L0 N) (S.reg i)) (h : Stt S (sn 0) N T rec Y Q) (h0 : L0 N ≤ T)
    (h8 : T % 8 = 0) (hT : T + 8 ≤ SyncLinearDesign.LE N) (hY : LWs S N Y) (hZ : LWs S N Z)
    (hno : ∀ i, S.role i = .lead → (Y i).cmd = .no) (hu : OneBoss S Z)
    (hI : ∀ i, S.role i = .lead → Idles S (S.reg i).lab (Z i) (Q i))
    (hst : ∀ i, S.role i = .lead → LW (S.reg i).id (S.reg i).lab N (leadStart { Y i with T := T }))
    (hl : ∀ i, S.role i = .lead → ∀ co, CoOf (sn 0) i co →
      linkStep (revN (S.G.rev (Q i))) (leadStart { Y i with T := T }) co 0 = { Z i with T := T })
    (hs : ∀ i, S.role i = .stl → ∀ co, CoOf (sn 0) i co → upd (rec i) co = rec' i) :
    Stt S (sn 8) N (T + 8) (obey S Z Q rec') (fun i => endY (Z i)) (fun i => goTo S (Q i) (Z i).mv) := by
  have hT0 : T < SyncLinearDesign.LE N := by omega
  have s1 : Stt S (sn 1) N (T + 1) rec' Z Q := by
    refine round_step h (hR 0 (by omega)) hP h0 hT0 hY hZ (fun i h1 co hc => ⟨none, ?_, rfl⟩) ?_
    · refine core_lead_L (hY i h1) (hZ i h1) h0 (by omega) rfl (hst i h1) ?_
      rw [h8]; exact hl i h1 co hc
    · intro i h1 co hc deg rv
      refine (core_stl_L h0 ?_ ?_).trans ?_
      · intro b hb
        obtain ⟨j, _, _, rfl⟩ := hc.mem.1 hb
        exact h.amb hP hT0 hY j
      · intro b hb h6 _
        obtain ⟨j, _, h8, _, rfl⟩ := h.co_lead hT0 hY hc hb h6
        exact hno j h8
      · rw [ite_eq_left h8, hs i h1 co hc]; rfl
  have hob : obey S Z Q (obey S Z Q rec') = obey S Z Q rec' := funext obey_obey
  have hmid : ∀ r, r < 6 → Stt S (sn (r + 2)) N (T + (r + 2)) (obey S Z Q rec') Z Q := by
    intro r
    induction r with
    | zero =>
      intro _
      exact mid_round s1 (hR 1 (by omega)) hP (by omega) (by omega) (by omega) (by omega) hZ hu hI
    | succ r ih =>
      intro hr
      have := mid_round (ih (by omega)) (hR (r + 2) (by omega)) hP (by omega) (by omega) (by omega)
        (by omega) hZ hu hI
      rw [hob] at this
      exact this
  have s7 := hmid 5 (by omega)
  have := round_step (Z := fun i => endY (Z i)) (Q' := fun i => goTo S (Q i) (Z i).mv)
    (rec' := obey S Z Q (obey S Z Q rec')) s7 (hR 7 (by omega)) hP (by omega) (by omega) hZ
    (fun i h1 => (hZ i h1).endY)
    (fun i h1 co _ => ⟨(Z i).mv, core_lead_7 (hZ i h1) (by omega) (by omega), rfl⟩)
    (stl_obey s7 hP (by omega) (by omega) (by omega) hZ hu)
  rw [hob] at this
  exact this

end Slot

end Rounds

section Stages

/-! ## Least numbers -/

open Classical in
/-- The least number with the property `P`, if there is one. -/
noncomputable def mi (P : ℕ → Prop) : Option ℕ := if h : ∃ m, P m then some (Nat.find h) else none

theorem mi_some {P : ℕ → Prop} {m : ℕ} : mi P = some m ↔ P m ∧ ∀ x, P x → m ≤ x := by
  classical
  unfold mi
  constructor
  · intro h
    split at h
    · rename_i h1
      cases h
      exact ⟨Nat.find_spec h1, fun x hx => Nat.find_min' h1 hx⟩
    · cases h
  · rintro ⟨h1, h2⟩
    have h3 : ∃ m, P m := ⟨m, h1⟩
    rw [dite_eq_left h3]
    exact congrArg some (le_antisymm (Nat.find_min' h3 h1) (h2 _ (Nat.find_spec h3)))

theorem mi_none {P : ℕ → Prop} : mi P = none ↔ ∀ x, ¬ P x := by
  classical
  unfold mi
  constructor
  · intro h x hx
    rw [dite_eq_left ⟨x, hx⟩] at h
    cases h
  · intro h
    rw [dite_eq_right]
    rintro ⟨x, hx⟩
    exact h x hx

theorem mi_congr {P P' : ℕ → Prop} (h : ∀ x, P x ↔ P' x) : mi P = mi P' :=
  congrArg mi (funext fun x => propext (h x))

theorem mi_cases (P : ℕ → Prop) : (∃ m, mi P = some m) ∨ mi P = none := by
  cases mi P <;> simp

theorem omin_mi (P P' : ℕ → Prop) : omin (mi P) (mi P') = mi fun x => P x ∨ P' x := by
  rcases mi_cases P with ⟨a, ha⟩ | ha <;> rcases mi_cases P' with ⟨b, hb⟩ | hb <;> rw [ha, hb] <;>
    refine Eq.symm ?_
  · obtain ⟨h1, h2⟩ := mi_some.1 ha
    obtain ⟨h3, h4⟩ := mi_some.1 hb
    refine mi_some.2 ⟨?_, ?_⟩
    · rcases min_choice a b with h | h <;> rw [h]
      · exact Or.inl h1
      · exact Or.inr h3
    · rintro x (h | h)
      · exact (min_le_left _ _).trans (h2 x h)
      · exact (min_le_right _ _).trans (h4 x h)
  · obtain ⟨h1, h2⟩ := mi_some.1 ha
    exact mi_some.2 ⟨Or.inl h1, fun x h => h.elim (h2 x) fun h => absurd h (mi_none.1 hb x)⟩
  · obtain ⟨h1, h2⟩ := mi_some.1 hb
    exact mi_some.2 ⟨Or.inr h1, fun x h => h.elim (fun h => absurd h (mi_none.1 ha x)) (h2 x)⟩
  · exact mi_none.2 fun x h => h.elim (mi_none.1 ha x) (mi_none.1 hb x)

theorem minO_mi (l : List ℕ) : minO l = mi fun x => x ∈ l := by
  induction l with
  | nil => exact (mi_none.2 fun x hx => by cases hx).symm
  | cons a l ih =>
    have h1 : (some a : Option ℕ) = mi fun x => x = a :=
      ((mi_some (P := fun x => x = a)).2 ⟨rfl, fun x hx => hx.ge⟩).symm
    change omin (some a) (minO l) = _
    rw [ih, h1, omin_mi]
    exact mi_congr fun x => List.mem_cons.symm

theorem ltO_mi (P : ℕ → Prop) (l : ℕ) : ltO (mi P) l = true ↔ ∃ x, P x ∧ x < l := by
  rcases mi_cases P with ⟨a, ha⟩ | ha <;> rw [ha]
  · obtain ⟨h1, h2⟩ := mi_some.1 ha
    simp only [ltO, decide_eq_true_eq]
    exact ⟨fun h => ⟨a, h1, h⟩, fun ⟨x, h3, h4⟩ => (h2 x h3).trans_lt h4⟩
  · exact ⟨fun h => by simp [ltO] at h, fun ⟨x, h3, _⟩ => absurd h3 (mi_none.1 ha x)⟩

/-! ## The stages of a leader in phase L -/

/-- The slot of the first joint step. -/
def aL (N : ℕ) : ℕ := 4 * N + 4
/-- The slot of the second joint step. -/
def bL (N : ℕ) : ℕ := aL N + (12 * N + 12)
/-- The number of slots of phase L. -/
def eL (N : ℕ) : ℕ := 18 * N + 24

/-- A leader with the event `meet`. -/
def Meets (S : Snap n D k) (ld : Fin k) : Prop := S.role ld = .lead ∧ (S.reg ld).ev = .meet

section Data
variable (S : Snap n D k) (D' : Fin k → Dt k)

/-- The labels that arrive at the node of `i` in the first joint step; the least one. -/
noncomputable def minAt (i : Fin k) : Option ℕ :=
  mi fun m => ∃ w, Meets S w ∧ (D' w).y = i ∧ (S.reg w).lab = m

/-- The least label that arrives in the component of `ld`. -/
noncomputable def minIn (ld : Fin k) : Option ℕ :=
  mi fun m => ∃ w, Meets S w ∧ S.Same ld (D' w).y ∧ (S.reg w).lab = m

/-- The leader `ld` keeps its link. -/
def Keep (ld : Fin k) : Prop :=
  Meets S ld ∧ ¬ ((S.reg (D' ld).y).lab < (S.reg ld).lab ∧ ltO (minIn S D' ld) (S.reg ld).lab = true)

/-- The port of the target that leads back to the door's node. -/
def back (ld : Fin k) : ℕ := revN (S.G.rev (S.pos (D' ld).v)) (D' ld).p

/-- The first child after the second joint step. -/
noncomputable def kidL (i : Fin k) : Option ℕ :=
  (mi fun m => ∃ w, Keep S D' w ∧ (D' w).y = i ∧ back S D' w = m).or (S.reg i).rec0.kid

/-- The next sibling of the link of `ld`. -/
noncomputable def nextL (ld : Fin k) : Option ℕ :=
  (mi fun m => ∃ w, Keep S D' w ∧ (D' w).y = (D' ld).y ∧ back S D' ld < m ∧ back S D' w = m).or
    (S.reg (D' ld).y).rec0.kid

/-- The least label found at the nodes entered so far. -/
noncomputable def colOf (pre : List (Visit (Site k))) : Option ℕ :=
  mi fun m => ∃ w ∈ pre, w.came = none ∧ ∃ i, w.site = (i, false) ∧
    ∃ u, Meets S u ∧ (D' u).y = i ∧ (S.reg u).lab = m

/-- The robot at the node `Q` is at the site of the entry `w`. -/
def AtNode (Q : Fin n) (w : Visit (Site k)) : Prop := ∃ i, w.site = (i, false) ∧ Q = S.pos i

/-- The depth of the door's node. -/
def DoorDep (ld : Fin k) (a : Reg) : Prop :=
  ∃ w ∈ (D' ld).tour, w.site = ((D' ld).v, false) ∧ w.dep = a.dep

/-- **The stages of a leader `ld` that met another tree**, at the beginning of slot `j` of phase L: `a`
is its register and `Q` its node. -/
inductive Stage (N : ℕ) (ld : Fin k) (j : ℕ) (a : Reg) (Q : Fin n) : Prop
  | find1 (pre : List (Visit (Site k))) (w : Visit (Site k)) (post : List (Visit (Site k)))
      (he : (D' ld).tour = pre ++ w :: post) (hj : j = pre.length)
      (hv : ∀ z ∈ pre, z.site ≠ ((D' ld).v, false)) (hm : a.mode = .find1)
      (ha : AtVisit S a w) (hq : AtNode S Q w)
  | w1 (hj : j < aL N) (hm : a.mode = .w1) (hc : a.clp = some (D' ld).p)
      (hq : Q = S.pos (D' ld).v) (hd : DoorDep D' ld a)
  | at1 (hj : j = aL N) (hm : a.mode = .at1) (hc : a.clp = some (D' ld).p)
      (hr : a.retp = some (back S D' ld)) (hq : Q = S.pos (D' ld).y) (hd : DoorDep D' ld a)
  | upA (h1 : aL N < j) (h2 : j + a.dep ≤ aL N + 1 + 2 * N) (hm : a.mode = .upA)
      (ht : a.tgt = (S.reg (D' ld).y).lab) (hw : ∃ w ∈ (D' ld).tour, w.dep = a.dep ∧ AtNode S Q w)
  | collect (pre : List (Visit (Site k))) (w : Visit (Site k)) (post : List (Visit (Site k)))
      (he : (D' ld).tour = pre ++ w :: post) (h1 : aL N < j) (h2 : j ≤ aL N + 1 + 2 * N + pre.length)
      (hm : a.mode = .collect) (ht : a.tgt = (S.reg (D' ld).y).lab) (hc : a.col = colOf S D' pre)
      (ha : AtVisit S a w) (hq : AtNode S Q w)
  | find2 (pre : List (Visit (Site k))) (w : Visit (Site k)) (post : List (Visit (Site k)))
      (he : (D' ld).tour = pre ++ w :: post) (h1 : aL N < j) (h2 : j ≤ aL N + 1 + 6 * N + pre.length)
      (hv : ∀ z ∈ pre, z.site ≠ ((D' ld).v, false)) (hm : a.mode = .find2)
      (ht : a.tgt = (S.reg (D' ld).y).lab) (hc : a.col = minIn S D' ld)
      (ha : AtVisit S a w) (hq : AtNode S Q w)
  | w2 (h1 : aL N < j) (h2 : j < bL N) (hm : a.mode = .w2) (hc : a.clp = some (D' ld).p)
      (ht : a.tgt = (S.reg (D' ld).y).lab) (hl : a.col = minIn S D' ld)
      (hq : Q = S.pos (D' ld).v) (hd : DoorDep D' ld a)
  | dropped (hk : ¬ Keep S D' ld) (h1 : bL N ≤ j) (hm : a.mode = .idle) (hq : Q = S.pos (D' ld).v)
  | at2 (hk : Keep S D' ld) (hj : j = bL N) (hm : a.mode = .at2) (hc : a.clp = some (D' ld).p)
      (hr : a.retp = some (back S D' ld)) (hp : a.ap = some (back S D' ld))
      (hq : Q = S.pos (D' ld).y) (hd : DoorDep D' ld a)
  | upB1 (hk : Keep S D' ld) (hj : j = bL N + 1) (hm : a.mode = .upB) (hl : a.lk = 1)
      (hc : a.clp = some (D' ld).p) (hn : a.ln = nextL S D' ld)
      (hq : Q = S.pos (D' ld).v) (hd : DoorDep D' ld a)
  | upB0 (hk : Keep S D' ld) (h1 : bL N + 2 ≤ j) (h2 : j + a.dep ≤ bL N + 2 + 2 * N)
      (hm : a.mode = .upB) (hl : a.lk = 0) (hw : ∃ w ∈ (D' ld).tour, w.dep = a.dep ∧ AtNode S Q w)
  | done (hk : Keep S D' ld) (h1 : bL N + 3 ≤ j) (hm : a.mode = .idle) (hq : Q = S.pos (D' ld).r)

/-- **The record of the settled robot `i`** at the beginning of slot `j`, given the registers `Y` of the
leaders. -/
structure Rec (N : ℕ) (j : ℕ) (Y : Fin k → Reg) (i : Fin k) (R : NodeRec) : Prop where
  par : R.par = (S.reg i).rec0.par
  sib : R.sib = (S.reg i).rec0.sib
  door : R.door = (S.reg i).rec0.door
  min0 : j ≤ aL N → R.minIn = none
  min1 : aL N < j → R.minIn = minAt S D' i
  kid0 : j ≤ bL N → R.kid = (S.reg i).rec0.kid
  kid1 : bL N < j → R.kid = kidL S D' i
  link0 : (bL N + 2 ≤ j → ∀ ld, Keep S D' ld → (D' ld).v ≠ i) →
    R.link = (S.reg i).rec0.link ∧ R.lsib = (S.reg i).rec0.lsib
  link1 : bL N + 2 ≤ j → ∀ ld, Keep S D' ld → (D' ld).v = i →
    R.link = some (D' ld).p ∧ R.lsib = nextL S D' ld
  root : R.root = true ↔ (S.reg i).rec0.root = true ∧
    ¬ ∃ ld, Keep S D' ld ∧ (D' ld).r = i ∧ bL N < j ∧ (Y ld).mode = .idle

end Data

section Next
variable {S : Snap n D k} {D' : Fin k → Dt k} {N j : ℕ} {ld : Fin k} {a : Reg} {Q : Fin n}

theorem Stage.withT (h : Stage S D' N ld j a Q) (t : ℕ) : Stage S D' N ld j { a with T := t } Q := by
  cases h with
  | find1 pre w post he hj hv hm ha hq => exact .find1 pre w post he hj hv hm ha hq
  | w1 hj hm hc hq hd => exact .w1 hj hm hc hq hd
  | at1 hj hm hc hr hq hd => exact .at1 hj hm hc hr hq hd
  | upA h1 h2 hm ht hw => exact .upA h1 h2 hm ht hw
  | collect pre w post he h1 h2 hm ht hc ha hq => exact .collect pre w post he h1 h2 hm ht hc ha hq
  | find2 pre w post he h1 h2 hv hm ht hc ha hq => exact .find2 pre w post he h1 h2 hv hm ht hc ha hq
  | w2 h1 h2 hm hc ht hl hq hd => exact .w2 h1 h2 hm hc ht hl hq hd
  | dropped hk h1 hm hq => exact .dropped hk h1 hm hq
  | at2 hk hj hm hc hr hp hq hd => exact .at2 hk hj hm hc hr hp hq hd
  | upB1 hk hj hm hl hc hn hq hd => exact .upB1 hk hj hm hl hc hn hq hd
  | upB0 hk h1 h2 hm hl hw => exact .upB0 hk h1 h2 hm hl hw
  | done hk h1 hm hq => exact .done hk h1 hm hq

theorem pre_lt (hD : DtOk S N ld (D' ld)) {pre post : List (Visit (Site k))} {w : Visit (Site k)}
    (he : (D' ld).tour = pre ++ w :: post) : pre.length + 6 ≤ 4 * N := by
  have h1 := hD.tour_length
  rw [he, List.length_append, List.length_cons] at h1
  omega

/-- Who is on its way through a door in the first joint step. -/
theorem Stage.at1_iff (h : Stage S D' N ld j a Q) (hD : DtOk S N ld (D' ld)) :
    (a.mode = .at1 ↔ j = aL N) ∧ (a.mode = .at1 → Q = S.pos (D' ld).y) := by
  have hb : bL N = aL N + (12 * N + 12) := rfl
  have ha0 : aL N = 4 * N + 4 := rfl
  cases h with
  | find1 pre w post he hj hv hm ha hq =>
    have := pre_lt hD he
    rw [hm]; simp; omega
  | at1 hj hm hc hr hq hd => exact ⟨⟨fun _ => hj, fun _ => hm⟩, fun _ => hq⟩
  | w1 hj hm | upA hj _ hm | collect _ _ _ _ hj _ hm | find2 _ _ _ _ hj _ _ hm | w2 hj _ hm
  | dropped _ hj hm | at2 _ hj hm | upB1 _ hj hm | upB0 _ hj _ hm | done _ hj hm =>
    rw [hm]; simp; omega

/-- Who is on its way through a door in the second joint step. -/
theorem Stage.at2_iff (h : Stage S D' N ld j a Q) (hD : DtOk S N ld (D' ld)) :
    (a.mode = .at2 ↔ j = bL N ∧ Keep S D' ld) ∧
      (a.mode = .at2 → Q = S.pos (D' ld).y ∧ a.ap = some (back S D' ld)) := by
  have hb : bL N = aL N + (12 * N + 12) := rfl
  have ha0 : aL N = 4 * N + 4 := rfl
  cases h with
  | find1 pre w post he hj hv hm ha hq =>
    have := pre_lt hD he
    rw [hm]; simp; omega
  | collect pre w post he h1 h2 hm ht hc ha hq =>
    have := pre_lt hD he
    rw [hm]; simp; omega
  | find2 pre w post he h1 h2 hv hm ht hc ha hq =>
    have := pre_lt hD he
    rw [hm]; simp; omega
  | at2 hk hj hm hc hr hp hq hd => exact ⟨⟨fun _ => ⟨hj, hk⟩, fun _ => hm⟩, fun _ => ⟨hq, hp⟩⟩
  | dropped hk hj hm => rw [hm]; simp [hk]
  | w1 hj hm | at1 hj hm | upA hj _ hm | w2 _ hj hm
  | upB1 _ hj hm | upB0 _ hj _ hm | done _ hj hm =>
    rw [hm]; simp; omega

/-- Nothing is pending between two slots. -/
structure Pl (a : Reg) : Prop where
  cmd : a.cmd = .no
  mv : a.mv = none
  dmv : a.dmv = 0
  got : a.got = false

/-- What the leader `ld` does in slot `j`: `Z` is its register after round `0`; `co` ranges over the
lists of the robots that it may see. -/
structure Nx (S : Snap n D k) (D' : Fin k → Dt k) (N : ℕ) (ld : Fin k) (j : ℕ) (a : Reg) (Q : Fin n)
    (Co : List Reg → Prop) (Z : Reg) : Prop where
  step : ∀ co, Co co → linkStep (revN (S.G.rev Q)) a co 0 = Z
  lw : LW (S.reg ld).id (S.reg ld).lab N Z
  tm : Z.T = a.T
  idl : Idles S (S.reg ld).lab Z Q
  stage : Stage S D' N ld (j + 1) (endY Z) (goTo S Q Z.mv)
  cmd1 : Z.cmd = .no ∨
    (Keep S D' ld ∧ Z.cmd = .link ∧ Z.a1 = some (D' ld).p ∧ Z.a2 = nextL S D' ld ∧ j = bL N + 1 ∧
      Q = S.pos (D' ld).v) ∨
    (Keep S D' ld ∧ Z.cmd = .noroot ∧ Q = S.pos (D' ld).r ∧ bL N + 2 ≤ j ∧ Z.mode = .idle)
  cmd2 : Keep S D' ld → j = bL N + 1 → Z.cmd = .link
  cl : Keep S D' ld → bL N < j + 1 → (Z.mode = .idle ↔ (bL N < j ∧ a.mode = .idle) ∨ Z.cmd = .noroot)

/-- What the leader reads: the records `rec` of the settled robots at its node. -/
def Reads (S : Snap n D k) (rec : Fin k → NodeRec) (ld : Fin k) (Q : Fin n) (co : List Reg) : Prop :=
  ∀ i, S.role i = .stl → S.pos i = Q →
    ((S.reg i).lab = (S.reg ld).lab → ∀ a : Reg, a.lab = (S.reg ld).lab → a.got = false →
      ∃ h, rd a co 0 = some h ∧ recHere h = rec i) ∧
    ∃ h, co.find? holder = some h ∧ h.lab = (S.reg i).lab ∧ h.rec0 = rec i

/-- The fields that `linkStep` never changes. -/
def lkey (a : Reg) : ℕ × ℕ × ℕ × ℕ × Role × Bool × Bool × ℕ × ℕ × ℕ × Bool :=
  (a.T, a.id, a.lab, a.N, a.role, a.fresh, a.walk, a.trip, a.probe, a.claim, a.carry)

theorem LW.of {i l : ℕ} {Z : Reg} (h : LW i l N a) (e : lkey Z = lkey a) (hm : lm Z.mode = true)
    (hc : Z.cmd = .no ∨ Z.cmd = .link ∨ Z.cmd = .noroot) : LW i l N Z ∧ Z.T = a.T := by
  simp only [lkey, Prod.mk.injEq] at e
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := e
  exact ⟨⟨e1.trans h.id, e2.trans h.lab, e3.trans h.N, e4.trans h.role, e5.trans h.fresh, e6.trans h.walk,
    e7.trans h.trip, e8.trans h.probe, e9.trans h.claim, e10.trans h.carry, hm, hc⟩, e0⟩

/-- One step of a tour, at the entry `w`. -/
theorem tour_step (hD : DtOk S N ld (D' ld)) {pre post : List (Visit (Site k))} {w : Visit (Site k)}
    (he : (D' ld).tour = pre ++ w :: post) (ha : AtVisit S a w) {i : Fin k} (hi : w.site = (i, false))
    {R : NodeRec} (h1 : R.par = (S.reg i).rec0.par) (h2 : R.sib = (S.reg i).rec0.sib)
    (h3 : R.kid = (S.reg i).rec0.kid) :
    (post = [] ∧ tourStep a R = none) ∨
      ∃ w' post' m dm nx dn, post = w' :: post' ∧
        tourStep a R = some { a with mv := m, dmv := dm, nx := nx, down := dn } ∧
        AtVisit S (endY { a with mv := m, dmv := dm, nx := nx, down := dn }) w' ∧
        AtNode S (goTo S (S.pos i) m) w' := by
  obtain ⟨a1, a2, a3⟩ := ha
  have hn : (if a.down then R.kid else a.nx) = nxt S w := by
    cases hc : w.came with
    | none => rw [a2, hc]; simp only [nxt, hc, hi, h3, siteRec]; rfl
    | some c =>
      have h4 : a.nx = nxt S w := a3 (by rw [hc]; simp)
      rw [a2, hc, ← h4]; rfl
  rcases hD.tour_next he with ⟨h4, h5, h6⟩ | ⟨w', post', h4, h5⟩
  · left
    refine ⟨h4, ?_⟩
    unfold tourStep
    rw [hn, h5, a1, h6]; rfl
  · right
    have hw' : w' ∈ (D' ld).tour := by rw [he, h4]; simp
    obtain ⟨i', hi', _⟩ := hD.tour_site hw'
    rcases h5 with ⟨p, x, u, g1, g2, g3, g4, g5, g6⟩ | ⟨g1, g2, g3, p, u, x, g4, g5, g6, g7⟩
    · refine ⟨w', post', some p, 1, a.nx, true, h4, ?_, ⟨?_, ?_, ?_⟩, i', hi', ?_⟩
      · unfold tourStep; rw [hn, g1]; rfl
      · change a.dep + 1 = _; rw [a1, g3]
      · rw [g2]; rfl
      · intro h; exact absurd g2 h
      · rw [hi] at g4; rw [hi'] at g6
        cases g4; cases g6
        exact goTo_hop g5
    · rw [hi] at g4 g5; rw [hi'] at g6
      cases g5; cases g6
      have g4' : (S.reg i).rec0.par = some p := g4
      refine ⟨w', post', some p, 2, R.sib, false, h4, ?_, ⟨?_, ?_, ?_⟩, i', hi', ?_⟩
      · unfold tourStep; rw [hn, g1]
        have h6 : (a.dep == 0) = false := by simp; omega
        simp only [h6, goUp, h1, g4']; rfl
      · change a.dep - 1 = _; omega
      · rw [g3]; rfl
      · intro _
        change R.sib = _
        rw [h2]; simp only [nxt, g3, hi]; rfl
      · exact goTo_hop g7

theorem recs_reading {rec : Fin k → NodeRec} {Y : Fin k → Reg} (hr : ∀ i, S.role i = .stl → Rec S D' N j Y i (rec i))
    {i : Fin k} (hi : S.role i = .stl) (hj : j ≤ bL N) : (rec i).par = (S.reg i).rec0.par ∧
      (rec i).sib = (S.reg i).rec0.sib ∧ (rec i).kid = (S.reg i).rec0.kid :=
  ⟨(hr i hi).par, (hr i hi).sib, (hr i hi).kid0 hj⟩

theorem door_iff (hD : DtOk S N ld (D' ld)) {i : Fin k} (h1 : S.Same ld i) (h2 : S.role i = .stl) :
    ((S.reg i).rec0.door = none ∧ i ≠ (D' ld).v) ∨ (i = (D' ld).v ∧ (S.reg i).rec0.door = some (D' ld).p) := by
  cases h : (S.reg i).rec0.door with
  | none =>
    refine Or.inl ⟨rfl, fun e => ?_⟩
    rw [e, hD.meet.door] at h; cases h
  | some q =>
    have h3 := hD.meet.uniq i q h1 h2 h
    subst h3
    rw [hD.meet.door] at h
    exact Or.inr ⟨rfl, h.symm⟩

/-- One slot of the tour to the door. -/
theorem find_slot (hD : DtOk S N ld (D' ld)) (hA : LW (S.reg ld).id (S.reg ld).lab N a) (hpl : Pl a)
    {pre post : List (Visit (Site k))} {w : Visit (Site k)}
    (he : (D' ld).tour = pre ++ w :: post) (hv : ∀ z ∈ pre, z.site ≠ ((D' ld).v, false))
    (ha : AtVisit S a w) (hq : AtNode S Q w) {Co : List Reg → Prop} {rec : Fin k → NodeRec}
    {Y : Fin k → Reg} (hr : ∀ i, S.role i = .stl → Rec S D' N j Y i (rec i)) (hj : j ≤ bL N)
    (hco : ∀ co, Co co → Reads S rec ld Q co) (m : Mode) (hm : lm m = true) (hma : lm a.mode = true) :
    ∃ Z, (∀ co, Co co → findStep a co 0 m = Z) ∧ LW (S.reg ld).id (S.reg ld).lab N Z ∧ Z.T = a.T ∧
      Z.got = true ∧ Z.cmd = .no ∧ Z.tgt = a.tgt ∧ Z.col = a.col ∧
      ((Z.mode = m ∧ Z.clp = some (D' ld).p ∧ Z.mv = none ∧ Q = S.pos (D' ld).v ∧ DoorDep D' ld (endY Z)) ∨
        ∃ w' post', post = w' :: post' ∧ Z.mode = a.mode ∧ (∀ z ∈ pre ++ [w], z.site ≠ ((D' ld).v, false)) ∧
          AtVisit S (endY Z) w' ∧ AtNode S (goTo S Q Z.mv) w') := by
  have hwm : w ∈ (D' ld).tour := by rw [he]; simp
  obtain ⟨i, hi, h1, h2⟩ := hD.tour_site hwm
  obtain ⟨i', hi', hQ⟩ := hq
  rw [hi] at hi'; cases hi'
  have hlab : (S.reg i).lab = (S.reg ld).lab := hD.meet.active.lab i h1
  have hread : ∀ co, Co co → ∃ h, rd a co 0 = some h ∧ recHere h = rec i := fun co hc =>
    ((hco co hc) i h2 hQ.symm).1 hlab a hA.lab hpl.got
  obtain ⟨r1, r2, r3⟩ := recs_reading hr h2 hj
  have hdoor : (rec i).door = (S.reg i).rec0.door := (hr i h2).door
  have hst : ∀ co, Co co → findStep a co 0 m =
      match (rec i).door with
      | some p => { a with got := true, clp := some p, mode := m }
      | none => (tourStep { a with got := true } (rec i)).getD { a with got := true } := by
    intro co hc
    obtain ⟨h, h3, h4⟩ := hread co hc
    unfold findStep
    rw [h3]
    dsimp only
    rw [h4]
    cases (rec i).door <;> rfl
  rcases door_iff hD h1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [hdoor, h3] at hst
    have ha' : AtVisit S { a with got := true } w := ha
    rcases tour_step hD he ha' hi r1 r2 r3 with ⟨h5, h6⟩ | ⟨w', post', mv, dm, nx, dn, h5, h6, h7, h8⟩
    · exfalso
      obtain ⟨z, hz, hz1, _⟩ := hD.tour_first hD.meet.mem hD.meet.stl
      rw [he, h5] at hz
      rcases List.mem_append.1 hz with hz | hz
      · exact hv z hz hz1
      · rw [List.mem_singleton.1 hz, hi] at hz1
        cases hz1; exact h4 rfl
    · refine ⟨{ a with got := true, mv := mv, dmv := dm, nx := nx, down := dn }, fun co hc => ?_, ?_, ?_, rfl,
        hpl.cmd, rfl, rfl, Or.inr ⟨w', post', h5, rfl, ?_, h7, ?_⟩⟩
      · rw [hst co hc, h6]; rfl
      · exact (hA.of (Z := { a with got := true, mv := mv, dmv := dm, nx := nx, down := dn }) rfl hma
          (Or.inl hpl.cmd)).1
      · rfl
      · intro z hz
        rcases List.mem_append.1 hz with hz | hz
        · exact hv z hz
        · rw [List.mem_singleton.1 hz, hi]
          intro e; cases e; exact h4 rfl
      · rw [hQ]; exact h8
  · rw [hdoor, h4] at hst
    refine ⟨_, hst, ?_, rfl, rfl, hpl.cmd, rfl, rfl, Or.inl ⟨rfl, rfl, hpl.mv, by rw [hQ, h3], w, hwm,
      by rw [hi, h3], ?_⟩⟩
    · exact (hA.of (Z := { a with got := true, clp := some (D' ld).p, mode := m }) rfl hm (Or.inl hpl.cmd)).1
    · change w.dep = newDep { a with got := true, clp := some (D' ld).p, mode := m }
      unfold newDep
      simp [hpl.mv, ha.1]

/-- One slot of the tour that collects the least label. -/
theorem collect_slot (hD : DtOk S N ld (D' ld)) (hA : LW (S.reg ld).id (S.reg ld).lab N a) (hpl : Pl a)
    {pre post : List (Visit (Site k))} {w : Visit (Site k)}
    (he : (D' ld).tour = pre ++ w :: post) (hm : a.mode = .collect) (hc : a.col = colOf S D' pre)
    (ha : AtVisit S a w) (hq : AtNode S Q w) {Co : List Reg → Prop} {rec : Fin k → NodeRec}
    {Y : Fin k → Reg} (hr : ∀ i, S.role i = .stl → Rec S D' N j Y i (rec i)) (hj0 : aL N < j) (hj : j ≤ bL N)
    (hy : ∀ u, Meets S u → S.role (D' u).y = .stl) (hco : ∀ co, Co co → Reads S rec ld Q co) :
    ∃ Z, (∀ co, Co co → collectStep a co 0 = Z) ∧ LW (S.reg ld).id (S.reg ld).lab N Z ∧ Z.T = a.T ∧
      Z.got = true ∧ Z.cmd = .no ∧ Z.tgt = a.tgt ∧
      ((Z.mode = .find2 ∧ Z.col = minIn S D' ld ∧ ∃ w' post', (D' ld).tour = w' :: post' ∧
          AtVisit S (endY Z) w' ∧ AtNode S (goTo S Q Z.mv) w') ∨
        ∃ w' post', post = w' :: post' ∧ Z.mode = .collect ∧ Z.col = colOf S D' (pre ++ [w]) ∧
          AtVisit S (endY Z) w' ∧ AtNode S (goTo S Q Z.mv) w') := by
  have hwm : w ∈ (D' ld).tour := by rw [he]; simp
  obtain ⟨i, hi, h1, h2⟩ := hD.tour_site hwm
  obtain ⟨i', hi', hQ⟩ := hq
  rw [hi] at hi'; cases hi'
  have hlab : (S.reg i).lab = (S.reg ld).lab := hD.meet.active.lab i h1
  have hread : ∀ co, Co co → ∃ h, rd a co 0 = some h ∧ recHere h = rec i := fun co hc =>
    ((hco co hc) i h2 hQ.symm).1 hlab a hA.lab hpl.got
  obtain ⟨r1, r2, r3⟩ := recs_reading hr h2 hj
  have hcol : (if a.down then omin a.col (rec i).minIn else a.col) = colOf S D' (pre ++ [w]) := by
    rw [ha.2.1, hc, (hr i h2).min1 hj0]
    cases hw : w.came with
    | none =>
      change omin (colOf S D' pre) (minAt S D' i) = _
      unfold colOf minAt
      rw [omin_mi]
      refine mi_congr fun x => ⟨?_, ?_⟩
      · rintro (⟨z, h3, h4⟩ | h3)
        · exact ⟨z, List.mem_append_left _ h3, h4⟩
        · exact ⟨w, by simp, hw, i, hi, h3⟩
      · rintro ⟨z, h3, h4, i', h5, h6⟩
        rcases List.mem_append.1 h3 with h3 | h3
        · exact Or.inl ⟨z, h3, h4, i', h5, h6⟩
        · rw [List.mem_singleton.1 h3, hi] at h5
          cases h5; exact Or.inr h6
    | some c =>
      change colOf S D' pre = _
      unfold colOf
      refine mi_congr fun x => ⟨?_, ?_⟩
      · rintro ⟨z, h3, h4⟩; exact ⟨z, List.mem_append_left _ h3, h4⟩
      · rintro ⟨z, h3, h4, h5⟩
        rcases List.mem_append.1 h3 with h3 | h3
        · exact ⟨z, h3, h4, h5⟩
        · rw [List.mem_singleton.1 h3, hw] at h4; cases h4
  have hst : ∀ co, Co co → collectStep a co 0 =
      match tourStep { a with got := true, col := colOf S D' (pre ++ [w]) } (rec i) with
      | some b => b
      | none => startTour { a with got := true, col := colOf S D' (pre ++ [w]) } .find2 := by
    intro co hc
    obtain ⟨h, h3, h4⟩ := hread co hc
    unfold collectStep
    rw [h3]
    dsimp only
    rw [h4, hcol]
    generalize tourStep _ _ = x
    cases x <;> rfl
  have ha' : AtVisit S { a with got := true, col := colOf S D' (pre ++ [w]) } w := ha
  rcases tour_step hD he ha' hi r1 r2 r3 with ⟨h5, h6⟩ | ⟨w', post', mv, dm, nx, dn, h5, h6, h7, h8⟩
  · rw [h6] at hst
    have h0 : w.dep = 0 := by
      rcases hD.tour_next he with ⟨_, _, h⟩ | ⟨_, _, h, _⟩
      · exact h
      · rw [h5] at h; cases h
    have hroot := hD.tour_root hwm h0
    rw [hi] at hroot
    have hir : i = (D' ld).r := congrArg Prod.fst hroot
    refine ⟨_, hst, ?_, rfl, rfl, hpl.cmd, rfl, Or.inl ⟨rfl, ?_, _, _, rfl, ⟨?_, rfl, fun h => absurd rfl h⟩,
      (D' ld).r, rfl, ?_⟩⟩
    · exact (hA.of (Z := startTour { a with got := true, col := colOf S D' (pre ++ [w]) } .find2) rfl rfl
        (Or.inl hpl.cmd)).1
    · change colOf S D' (pre ++ [w]) = _
      rw [← h5, ← he]
      refine mi_congr fun x => ⟨?_, ?_⟩
      · rintro ⟨z, h3, _, i', h5, u, h6, h7, h8⟩
        obtain ⟨i'', h9, h10, _⟩ := hD.tour_site h3
        rw [h5] at h9; cases h9
        exact ⟨u, h6, by rw [h7]; exact h10, h8⟩
      · rintro ⟨u, h6, h7, h8⟩
        obtain ⟨z, z1, z2, z3⟩ := hD.tour_first h7 (hy u h6)
        exact ⟨z, z1, z3, _, z2, u, h6, rfl, h8⟩
    · change newDep (startTour { a with got := true, col := colOf S D' (pre ++ [w]) } .find2) = 0
      unfold newDep startTour
      simp [hpl.mv, ha.1, h0]
    · change goTo S Q a.mv = _
      rw [hpl.mv, hQ, hir]; rfl
  · rw [h6] at hst
    refine ⟨_, hst, ?_, rfl, rfl, hpl.cmd, rfl, Or.inr ⟨w', post', h5, hm, rfl, h7, ?_⟩⟩
    · exact (hA.of (Z := { a with got := true, col := colOf S D' (pre ++ [w]), mv := mv, dmv := dm, nx := nx, down := dn })
        rfl (by change lm a.mode = true; rw [hm]; rfl) (Or.inl hpl.cmd)).1
    · rw [hQ]; exact h8
end Next

end Stages

section Slots

section Next2
variable {S : Snap n D k} {D' : Fin k → Dt k} {N j : ℕ} {ld : Fin k} {a : Reg} {Q : Fin n}

theorem goTo_door (hD : DtOk S N ld (D' ld)) :
    goTo S (S.pos (D' ld).v) (some (D' ld).p) = S.pos (D' ld).y ∧
      goTo S (S.pos (D' ld).y) (some (back S D' ld)) = S.pos (D' ld).v :=
  ⟨goTo_hop hD.meet.hop, goTo_hop (hop_rev hD.meet.hop)⟩

/-- One step to the parent. -/
theorem climb (hD : DtOk S N ld (D' ld)) (hw : ∃ w ∈ (D' ld).tour, w.dep = a.dep ∧ AtNode S Q w)
    (h0 : a.dep ≠ 0) : ∃ i p, S.role i = .stl ∧ S.pos i = Q ∧ (S.reg i).lab = (S.reg ld).lab ∧
      (S.reg i).rec0.par = some p ∧
      ∃ w ∈ (D' ld).tour, w.dep = a.dep - 1 ∧ AtNode S (goTo S Q (some p)) w := by
  obtain ⟨w, h1, h2, i, h3, h4⟩ := hw
  obtain ⟨i', h5, h6, h7⟩ := hD.tour_site h1
  rw [h3] at h5; cases h5
  obtain ⟨w', g1, g2, p, u, x, g4, g5, g6, g7⟩ := hD.tour_parent h1 (by rw [h2]; exact h0)
  obtain ⟨i', hi', _⟩ := hD.tour_site g1
  rw [h3] at g4 g5; rw [hi'] at g6
  cases g5; cases g6
  exact ⟨i, p, h7, h4.symm, hD.meet.active.lab i h6, g4, w', g1, by omega, i', hi', by
    rw [h4]; exact goTo_hop g7⟩

theorem here_site (hD : DtOk S N ld (D' ld)) (hw : ∃ w ∈ (D' ld).tour, w.dep = a.dep ∧ AtNode S Q w) :
    ∃ i, S.role i = .stl ∧ S.pos i = Q ∧ (S.reg i).lab = (S.reg ld).lab ∧ (a.dep = 0 → i = (D' ld).r) := by
  obtain ⟨w, h1, h2, i, h3, h4⟩ := hw
  obtain ⟨i', h5, h6, h7⟩ := hD.tour_site h1
  rw [h3] at h5; cases h5
  refine ⟨i, h7, h4.symm, hD.meet.active.lab i h6, fun h0 => ?_⟩
  have := hD.tour_root h1 (h2.trans h0)
  rw [h3] at this
  exact congrArg Prod.fst this

theorem doorDep_le (hD : DtOk S N ld (D' ld)) (h : DoorDep D' ld a) : a.dep + 3 ≤ 2 * N := by
  obtain ⟨w, h1, _, h3⟩ := h
  rw [← h3]; exact hD.tour_dep h1

theorem DoorDep.climb (h : DoorDep D' ld a) :
    ∃ w ∈ (D' ld).tour, w.dep = a.dep ∧ AtNode S (S.pos (D' ld).v) w := by
  obtain ⟨w, h1, h2, h3⟩ := h
  exact ⟨w, h1, h3, _, h2, rfl⟩

theorem newDep_none {Z : Reg} (h : Z.mv = none) : newDep Z = Z.dep := by simp [newDep, h]

theorem newDep_zero {Z : Reg} (h : Z.dmv = 0) : newDep Z = Z.dep := by
  unfold newDep; rw [h]; simp

theorem endY_dep {Z : Reg} (h : Z.dmv = 0) : (endY Z).dep = Z.dep := newDep_zero h

/-- A slot before the second joint step, with no command. -/
theorem Nx.early {Co : List Reg → Prop} {Z : Reg} (hj : j < bL N)
    (step : ∀ co, Co co → linkStep (revN (S.G.rev Q)) a co 0 = Z)
    (lw : LW (S.reg ld).id (S.reg ld).lab N Z) (tm : Z.T = a.T) (idl : Idles S (S.reg ld).lab Z Q)
    (stage : Stage S D' N ld (j + 1) (endY Z) (goTo S Q Z.mv)) (hc : Z.cmd = .no) :
    Nx S D' N ld j a Q Co Z :=
  ⟨step, lw, tm, idl, stage, Or.inl hc, fun _ h => by omega, fun _ h => by omega⟩

/-- **One slot of a leader that met another tree.** -/
theorem next_slot (hD : DtOk S N ld (D' ld)) (hA : LW (S.reg ld).id (S.reg ld).lab N a) (hpl : Pl a)
    (hT : a.T = L0 N + 8 * j) (hs : Stage S D' N ld j a Q) {Co : List Reg → Prop}
    {rec : Fin k → NodeRec} {Y : Fin k → Reg}
    (hr : ∀ i, S.role i = .stl → Rec S D' N j Y i (rec i))
    (hy : ∀ u, Meets S u → S.role (D' u).y = .stl)
    (hf : ∀ i, S.role i = .stl → S.pos i = S.pos (D' ld).y → (S.reg i).lab ≠ (S.reg ld).lab)
    (hco : ∀ co, Co co → Reads S rec ld Q co)
    (h2 : ∀ co, Co co → j = bL N → Keep S D' ld →
      (minO ((co.filter fun b => b.role == .lead && b.mode == .at2 &&
        decide (back S D' ld < b.ap.getD 0)).filterMap (·.ap))).or (S.reg (D' ld).y).rec0.kid =
          nextL S D' ld) :
    ∃ Z, Nx S D' N ld j a Q Co Z := by
  have hb : bL N = aL N + (12 * N + 12) := rfl
  have ha0 : aL N = 4 * N + 4 := rfl
  have hfew := hD.few
  have hAm := hA.mode
  have hMeet : Meets S ld := ⟨hD.meet.active.lead, hD.meet.ev⟩
  cases hs with
  | find1 pre w post he hj hv hm ha hq =>
    have hpl' := pre_lt hD he
    obtain ⟨Z, z1, z2, z3, z4, z5, z6, z7, z8⟩ := find_slot hD hA hpl he hv ha hq hr (by omega) hco .w1 rfl hAm
    refine ⟨Z, Nx.early (by omega) (fun co hc => ?_) z2 z3 (Or.inl z4) ?_ z5⟩
    · rw [← z1 co hc]; unfold linkStep; rw [hm]
    · rcases z8 with ⟨g1, g2, g3, g4, g5⟩ | ⟨w', post', g1, g2, g3, g4, g5⟩
      · rw [g3]; exact .w1 (by omega) g1 g2 g4 g5
      · refine .find1 (pre ++ [w]) w' post' ?_ ?_ g3 (g2.trans hm) g4 g5
        · rw [he, g1]; simp
        · simp [hj]
  | w1 hj hm hc hq hd =>
    have hL : L1 N = L0 N + 8 * (4 * N + 4) := rfl
    by_cases h3 : j + 1 = aL N
    · refine ⟨{ a with retp := a.clp.map (revN (S.G.rev Q)), mv := a.clp, mode := .at1 },
        Nx.early (by omega) (fun co _ => ?_)
          (hA.of (Z := { a with retp := a.clp.map (revN (S.G.rev Q)), mv := a.clp, mode := .at1 }) rfl rfl
            (Or.inl hpl.cmd)).1 rfl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) ?_ hpl.cmd⟩
      · have h4 : decide (L1 a.N ≤ a.T + 8) = true := by
          rw [hA.N, hT, hL]; exact decide_eq_true (by omega)
        unfold linkStep; rw [hm]
        simp only [h4, beq_self_eq_true, Bool.and_self, ite_true]
      · refine .at1 h3 rfl hc ?_ ?_ ?_
        · change a.clp.map _ = _
          rw [hc, hq]; rfl
        · change goTo S Q a.clp = _
          rw [hc, hq]; exact (goTo_door hD).1
        · obtain ⟨w, g1, g2, g3⟩ := hd
          exact ⟨w, g1, g2, by rw [endY_dep (by exact hpl.dmv)]; exact g3⟩
    · refine ⟨a, Nx.early (by omega) (fun co _ => ?_) hA rfl (Or.inr (Or.inl hm)) ?_ hpl.cmd⟩
      · have h4 : decide (L1 a.N ≤ a.T + 8) = false := by
          rw [hA.N, hT, hL]; exact decide_eq_false (by omega)
        unfold linkStep; rw [hm]
        simp only [h4, Bool.and_false, Bool.false_eq_true, ite_false]
      · rw [hpl.mv]
        obtain ⟨w, g1, g2, g3⟩ := hd
        exact .w1 (by omega) hm hc hq ⟨w, g1, g2, g3.trans (newDep_none hpl.mv).symm⟩
  | at1 hj hm hc hrp hq hd =>
    have h3 := doorDep_le hD hd
    refine ⟨{ a with tgt := (S.reg (D' ld).y).lab, mv := a.retp, mode := .upA },
      Nx.early (by omega) (fun co hc => ?_)
        (hA.of (Z := { a with tgt := (S.reg (D' ld).y).lab, mv := a.retp, mode := .upA }) rfl rfl
          (Or.inl hpl.cmd)).1 rfl ?_ ?_ hpl.cmd⟩
    · obtain ⟨h, g1, g2, _⟩ := ((hco co hc) _ hD.meet.other hq.symm).2
      unfold linkStep; rw [hm]
      simp only [beq_self_eq_true, ite_true, g1, g2]
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [hq]; exact hf)))))))
    · have h4 : newDep { a with tgt := (S.reg (D' ld).y).lab, mv := a.retp, mode := .upA } = a.dep :=
        newDep_zero (Z := { a with tgt := (S.reg (D' ld).y).lab, mv := a.retp, mode := .upA }) hpl.dmv
      refine .upA (by omega) ?_ rfl rfl ?_
      · change j + 1 + newDep _ ≤ _
        rw [h4]; omega
      · obtain ⟨w, g1, g2, g3⟩ := hd.climb (S := S)
        refine ⟨w, g1, g2.trans h4.symm, ?_⟩
        change AtNode S (goTo S Q a.retp) w
        rw [hrp, hq, (goTo_door hD).2]; exact g3
  | upA h1 h3 hm ht hw =>
    by_cases h0 : a.dep = 0
    · obtain ⟨i, i1, i2, _, i4⟩ := here_site hD hw
      have h5 : LW (S.reg ld).id (S.reg ld).lab N { startTour a .collect with col := none } :=
        (hA.of (Z := { startTour a .collect with col := none }) rfl rfl (Or.inl hpl.cmd)).1
      obtain ⟨Z, z1, z2, z3, z4, z5, z6, z7⟩ := collect_slot (a := { startTour a .collect with col := none })
        (pre := []) hD h5 ⟨hpl.cmd, hpl.mv, hpl.dmv, hpl.got⟩ rfl rfl
        (mi_none.2 (by rintro x ⟨w, hw, _⟩; cases hw)).symm ⟨h0, rfl, fun h => absurd rfl h⟩
        ⟨(D' ld).r, rfl, by rw [← i2, i4 h0]⟩ hr h1 (by omega) hy hco
      refine ⟨Z, Nx.early (by omega) (fun co hc => ?_) z2 z3 (Or.inl z4) ?_ z5⟩
      · rw [← z1 co hc]; unfold linkStep; rw [hm]
        simp only [h0, beq_self_eq_true, ite_true]
      · rcases z7 with ⟨g1, g2, w', post', g3, g4, g5⟩ | ⟨w', post', g1, g2, g3, g4, g5⟩
        · exact .find2 [] w' post' g3 (by omega) (by simp only [List.length_nil]; omega)
            (fun z hz => by cases hz) g1 (z6.trans ht) g2 g4 g5
        · refine .collect [⟨((D' ld).r, false), 0, none⟩] w' post' ?_ (by omega)
            (by simp only [List.length_singleton]; omega) g2 (z6.trans ht) g3 g4 g5
          rw [← g1]; rfl
    · obtain ⟨i, p, i1, i2, i3, i4, w, i5, i6, i7⟩ := climb hD hw h0
      have hp : (rec i).par = some p := ((hr i i1).par).trans i4
      refine ⟨{ a with got := true, mv := some p, dmv := 2 }, Nx.early (by omega) (fun co hc => ?_)
        (hA.of (Z := { a with got := true, mv := some p, dmv := 2 }) rfl hAm (Or.inl hpl.cmd)).1 rfl
        (Or.inl rfl) ?_ hpl.cmd⟩
      · obtain ⟨h, g1, g2⟩ := ((hco co hc) i i1 i2).1 i3 a hA.lab hpl.got
        have h6 : (a.dep == 0) = false := by simpa using h0
        unfold linkStep; rw [hm]
        simp only [h6, Bool.false_eq_true, ite_false, g1, g2, hp]
      · refine .upA (by omega) ?_ hm ht ⟨w, i5, i6, i7⟩
        change j + 1 + (a.dep - 1) ≤ _
        omega
  | collect pre w post he h1 h3 hm ht hc ha hq =>
    have hpl' := pre_lt hD he
    obtain ⟨Z, z1, z2, z3, z4, z5, z6, z7⟩ := collect_slot hD hA hpl he hm hc ha hq hr h1 (by omega) hy hco
    refine ⟨Z, Nx.early (by omega) (fun co hc => ?_) z2 z3 (Or.inl z4) ?_ z5⟩
    · rw [← z1 co hc]; unfold linkStep; rw [hm]
    · rcases z7 with ⟨g1, g2, w', post', g3, g4, g5⟩ | ⟨w', post', g1, g2, g3, g4, g5⟩
      · exact .find2 [] w' post' g3 (by omega) (by simp only [List.length_nil]; omega)
          (fun z hz => by cases hz) g1 (z6.trans ht) g2 g4 g5
      · refine .collect (pre ++ [w]) w' post' ?_ (by omega) ?_ g2 (z6.trans ht) g3 g4 g5
        · rw [he, g1]; simp
        · simp only [List.length_append, List.length_singleton]; omega
  | find2 pre w post he h1 h3 hv hm ht hc ha hq =>
    have hpl' := pre_lt hD he
    obtain ⟨Z, z1, z2, z3, z4, z5, z6, z7, z8⟩ := find_slot hD hA hpl he hv ha hq hr (by omega) hco .w2 rfl hAm
    refine ⟨Z, Nx.early (by omega) (fun co hc => ?_) z2 z3 (Or.inl z4) ?_ z5⟩
    · rw [← z1 co hc]; unfold linkStep; rw [hm]
    · rcases z8 with ⟨g1, g2, g3, g4, g5⟩ | ⟨w', post', g1, g2, g3, g4, g5⟩
      · rw [g3]; exact .w2 (by omega) (by omega) g1 g2 (z6.trans ht) (z7.trans hc) g4 g5
      · refine .find2 (pre ++ [w]) w' post' ?_ (by omega) ?_ g3 (g2.trans hm) (z6.trans ht) (z7.trans hc) g4 g5
        · rw [he, g1]; simp
        · simp only [List.length_append, List.length_singleton]; omega
  | w2 h1 h3 hm hc ht hl hq hd =>
    have hL : L2 N = L0 N + 8 * (4 * N + 4) + 8 * (12 * N + 12) := rfl
    by_cases h4 : j + 1 = bL N
    · have h5 : decide (L2 a.N ≤ a.T + 8) = true := by
        rw [hA.N, hT, hL]; exact decide_eq_true (by omega)
      by_cases hk : (S.reg (D' ld).y).lab < (S.reg ld).lab ∧ ltO (minIn S D' ld) (S.reg ld).lab = true
      · refine ⟨{ a with mode := .idle }, Nx.early h3 (fun co _ => ?_)
          (hA.of (Z := { a with mode := .idle }) rfl rfl (Or.inl hpl.cmd)).1 rfl
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) ?_ hpl.cmd⟩
        · unfold linkStep; rw [hm]
          simp only [h5, beq_self_eq_true, Bool.and_self, ite_true, ht, hl, hA.lab, hk.1, hk.2, decide_true]
        · refine .dropped (fun h => h.2 hk) (by omega) rfl ?_
          change goTo S Q a.mv = _
          rw [hpl.mv]; exact hq
      · refine ⟨{ a with retp := a.clp.map (revN (S.G.rev Q)), ap := a.clp.map (revN (S.G.rev Q)), mv := a.clp, mode := .at2 }, Nx.early h3 (fun co _ => ?_)
          (hA.of (Z := { a with retp := a.clp.map (revN (S.G.rev Q)), ap := a.clp.map (revN (S.G.rev Q)), mv := a.clp, mode := .at2 }) rfl rfl
            (Or.inl hpl.cmd)).1 rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) ?_ hpl.cmd⟩
        · have h6 : (decide ((S.reg (D' ld).y).lab < (S.reg ld).lab) && ltO (minIn S D' ld) (S.reg ld).lab) = false := by
            rw [Bool.eq_false_iff]; intro h
            rw [Bool.and_eq_true, decide_eq_true_eq] at h
            exact hk h
          unfold linkStep; rw [hm]
          simp only [h5, beq_self_eq_true, Bool.and_self, ite_true, ht, hl, hA.lab, h6, Bool.false_eq_true, ite_false]
        · refine .at2 ⟨hMeet, hk⟩ h4 rfl hc ?_ ?_ ?_ ?_
          · change a.clp.map _ = _
            rw [hc, hq]; rfl
          · change a.clp.map _ = _
            rw [hc, hq]; rfl
          · change goTo S Q a.clp = _
            rw [hc, hq]; exact (goTo_door hD).1
          · obtain ⟨w, g1, g2, g3⟩ := hd
            exact ⟨w, g1, g2, by rw [endY_dep (by exact hpl.dmv)]; exact g3⟩
    · refine ⟨a, Nx.early h3 (fun co _ => ?_) hA rfl (Or.inr (Or.inr (Or.inl hm))) ?_ hpl.cmd⟩
      · have h5 : decide (L2 a.N ≤ a.T + 8) = false := by
          rw [hA.N, hT, hL]; exact decide_eq_false (by omega)
        unfold linkStep; rw [hm]
        simp only [h5, Bool.and_false, Bool.false_eq_true, ite_false]
      · rw [hpl.mv]
        obtain ⟨w, g1, g2, g3⟩ := hd
        exact .w2 (by omega) (by omega) hm hc ht hl hq ⟨w, g1, g2, g3.trans (newDep_none hpl.mv).symm⟩
  | dropped hk h1 hm hq =>
    refine ⟨a, fun co _ => ?_, hA, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm))))), ?_,
      Or.inl hpl.cmd, fun h => absurd h hk, fun h => absurd h hk⟩
    · unfold linkStep; rw [hm]
    · rw [hpl.mv]; exact .dropped hk (by omega) hm hq
  | at2 hk hj hm hc hrp hap hq hd =>
    have h3 := doorDep_le hD hd
    refine ⟨{ a with ln := nextL S D' ld, mv := a.retp, mode := .upB, lk := 1 }, fun co hc => ?_,
      (hA.of (Z := { a with ln := nextL S D' ld, mv := a.retp, mode := .upB, lk := 1 }) rfl rfl
        (Or.inl hpl.cmd)).1, rfl, ?_, ?_, Or.inl hpl.cmd, fun _ h => by omega, fun _ _ => ?_⟩
    · obtain ⟨h, g1, g2, g3⟩ := ((hco co hc) _ hD.meet.other hq.symm).2
      have g4 := h2 co hc hj hk
      unfold linkStep; rw [hm]
      simp only [beq_self_eq_true, ite_true, g1, g3, hap, Option.getD_some]
      refine congrArg (fun l => ({ a with ln := l, mv := a.retp, mode := .upB, lk := 1, ap := some (back S D' ld) } : Reg)) ?_
      rw [← g4, (hr _ hD.meet.other).kid0 (by omega)]
      generalize minO _ = x
      cases x <;> rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [hq]; exact hf)))))))
    · refine .upB1 hk (by omega) rfl rfl hc rfl ?_ ?_
      · change goTo S Q a.retp = _
        rw [hrp, hq]; exact (goTo_door hD).2
      · obtain ⟨w, g1, g2, g3⟩ := hd
        exact ⟨w, g1, g2, by rw [endY_dep (by exact hpl.dmv)]; exact g3⟩
    · constructor
      · intro h; cases h
      · rintro (⟨h, _⟩ | h)
        · omega
        · exact absurd (hpl.cmd.symm.trans h) (by decide)
  | upB1 hk hj hm hl hc hn hq hd =>
    have h3 := doorDep_le hD hd
    have hw := hd.climb (S := S)
    rw [← hq] at hw
    by_cases h0 : a.dep = 0
    · obtain ⟨i, i1, i2, i3, i4⟩ := here_site hD hw
      refine ⟨{ issue { a with got := true } .link a.clp a.ln none with lk := 0 }, fun co hc => ?_,
        (hA.of (Z := { issue { a with got := true } .link a.clp a.ln none with lk := 0 }) rfl hAm
          (Or.inr (Or.inl rfl))).1, rfl, Or.inl rfl, ?_, Or.inr (Or.inl ⟨hk, rfl, hc, hn, hj, hq⟩),
          fun _ _ => rfl, fun _ _ => ?_⟩
      · obtain ⟨h, g1, g2⟩ := ((hco co hc) i i1 i2).1 i3 a hA.lab hpl.got
        unfold linkStep; rw [hm]
        simp only [g1, hl, h0, beq_self_eq_true, ite_true]
      · have h5 : newDep { issue { a with got := true } .link a.clp a.ln none with lk := 0 } = a.dep :=
          newDep_none (Z := { issue { a with got := true } .link a.clp a.ln none with lk := 0 }) hpl.mv
        obtain ⟨w, g1, g2, g3⟩ := hw
        refine .upB0 hk (by omega) ?_ hm rfl ⟨w, g1, g2.trans h5.symm, ?_⟩
        · change j + 1 + newDep _ ≤ _
          rw [h5]; omega
        · change AtNode S (goTo S Q a.mv) w
          rw [hpl.mv]; exact g3
      · change a.mode = .idle ↔ _
        rw [hm]; simp [issue]
    · obtain ⟨i, p, i1, i2, i3, i4, w, i5, i6, i7⟩ := climb hD hw h0
      have hp : (rec i).par = some p := ((hr i i1).par).trans i4
      refine ⟨{ issue { a with got := true } .link a.clp a.ln none with lk := 0, mv := some p, dmv := 2 },
        fun co hc => ?_,
        (hA.of (Z := { issue { a with got := true } .link a.clp a.ln none with lk := 0, mv := some p, dmv := 2 })
          rfl hAm (Or.inr (Or.inl rfl))).1, rfl, Or.inl rfl, ?_, Or.inr (Or.inl ⟨hk, rfl, hc, hn, hj, hq⟩),
          fun _ _ => rfl, fun _ _ => ?_⟩
      · obtain ⟨h, g1, g2⟩ := ((hco co hc) i i1 i2).1 i3 a hA.lab hpl.got
        have h6 : (a.dep == 0) = false := by simpa using h0
        unfold linkStep; rw [hm]
        simp only [g1, g2, hl, h6, hp, beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true]
      · refine .upB0 hk (by omega) ?_ hm rfl ⟨w, i5, i6, i7⟩
        change j + 1 + (a.dep - 1) ≤ _
        omega
      · change a.mode = .idle ↔ _
        rw [hm]; simp [issue]
  | upB0 hk h1 h3 hm hl hw =>
    by_cases h0 : a.dep = 0
    · obtain ⟨i, i1, i2, i3, i4⟩ := here_site hD hw
      have hQ : Q = S.pos (D' ld).r := by rw [← i2, i4 h0]
      refine ⟨{ issue { a with got := true } .noroot none none none with mode := .idle }, fun co hc => ?_,
        (hA.of (Z := { issue { a with got := true } .noroot none none none with mode := .idle }) rfl rfl
          (Or.inr (Or.inr rfl))).1, rfl, Or.inl rfl, ?_, Or.inr (Or.inr ⟨hk, rfl, hQ, h1, rfl⟩),
          fun _ h => by omega, fun _ _ => ?_⟩
      · obtain ⟨h, g1, g2⟩ := ((hco co hc) i i1 i2).1 i3 a hA.lab hpl.got
        unfold linkStep; rw [hm]
        simp only [g1, hl, h0, beq_self_eq_true, ite_true, show ((0 : ℕ) == 1) = false from rfl,
          Bool.false_eq_true, ite_false]
      · refine .done hk (by omega) rfl ?_
        change goTo S Q a.mv = _
        rw [hpl.mv]; exact hQ
      · exact ⟨fun _ => Or.inr rfl, fun _ => rfl⟩
    · obtain ⟨i, p, i1, i2, i3, i4, w, i5, i6, i7⟩ := climb hD hw h0
      have hp : (rec i).par = some p := ((hr i i1).par).trans i4
      refine ⟨{ a with got := true, mv := some p, dmv := 2 }, fun co hc => ?_,
        (hA.of (Z := { a with got := true, mv := some p, dmv := 2 }) rfl hAm (Or.inl hpl.cmd)).1, rfl,
        Or.inl rfl, ?_, Or.inl hpl.cmd, fun _ h => by omega, fun _ _ => ?_⟩
      · obtain ⟨h, g1, g2⟩ := ((hco co hc) i i1 i2).1 i3 a hA.lab hpl.got
        have h6 : (a.dep == 0) = false := by simpa using h0
        unfold linkStep; rw [hm]
        simp only [g1, g2, hl, h6, hp, show ((0 : ℕ) == 1) = false from rfl, Bool.false_eq_true, ite_false]
      · refine .upB0 hk (by omega) ?_ hm hl ⟨w, i5, i6, i7⟩
        change j + 1 + (a.dep - 1) ≤ _
        omega
      · change a.mode = .idle ↔ (_ ∧ a.mode = .idle) ∨ a.cmd = .noroot
        rw [hm, hpl.cmd]; simp
  | done hk h1 hm hq =>
    refine ⟨a, fun co _ => ?_, hA, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm))))), ?_,
      Or.inl hpl.cmd, fun _ h => by omega, fun _ _ => ?_⟩
    · unfold linkStep; rw [hm]
    · rw [hpl.mv]; exact .done hk (by omega) hm hq
    · exact ⟨fun _ => Or.inl ⟨by omega, hm⟩, fun _ => hm⟩

end Next2

end Slots

section Whole

/-! ## All robots together -/

/-- The end of phase G, as phase L uses it. -/
structure Base (S : Snap n D k) (N : ℕ) (D' : Fin k → Dt k) : Prop where
  forest : S.Forest
  regs : ∀ i, PhaseReg N (L0 N) (S.reg i)
  ids : ∀ i j, (S.reg i).id = (S.reg j).id → i = j
  data : ∀ ld, Meets S ld → DtOk S N ld (D' ld)

/-- **The invariant of phase L** at the beginning of slot `j`.  `Y₀` are the stored registers of the
leaders, `Y` the registers after `leadStart` (they differ only at `j = 0`), `Q` their nodes. -/
structure LinkInv (S S₁ : Snap n D k) (N : ℕ) (D' : Fin k → Dt k) (j : ℕ) (rec : Fin k → NodeRec)
    (Y₀ Y : Fin k → Reg) (Q : Fin k → Fin n) : Prop where
  st : Stt S S₁ N (L0 N + 8 * j) rec Y₀ Q
  lw0 : LWs S N Y₀
  lw : LWs S N Y
  cmd0 : ∀ i, S.role i = .lead → (Y₀ i).cmd = .no
  eff : ∀ i, S.role i = .lead → leadStart { Y₀ i with T := L0 N + 8 * j } = Y i
  tm : ∀ i, S.role i = .lead → (Y i).T = L0 N + 8 * j
  raw : ∀ i, S.role i = .lead → (j = 0 ∧ (Y₀ i).mode = .idle) ∨
    (j ≠ 0 ∧ (Y₀ i).mode = (Y i).mode ∧ (Y₀ i).ap = (Y i).ap)
  pl : ∀ i, S.role i = .lead → Pl (Y i)
  quiet : ∀ i, S.role i = .lead → ¬ Meets S i →
    (Y i).mode = .idle ∧ ∃ h, S.role h = .stl ∧ S.Same i h ∧ Q i = S.pos h
  stage : ∀ i, Meets S i → Stage S D' N i j (Y i) (Q i)
  recs : ∀ i, S.role i = .stl → Rec S D' N j Y i (rec i)

section All
variable {S S₁ : Snap n D k} {N j : ℕ} {D' : Fin k → Dt k} {rec : Fin k → NodeRec}
  {Y₀ Y : Fin k → Reg} {Q : Fin k → Fin n}

theorem phase_lead {T : ℕ} {a : Reg} (h : PhaseReg N T a) (hr : a.role = .lead) :
    ∃ s t e, a = leadReg a.id a.lab N T s t e := by
  rcases h with h | ⟨_, _, h, _⟩ | ⟨_, h⟩ | ⟨_, s, t, e, h⟩
  · rw [h] at hr; cases hr
  · rw [h] at hr; cases hr
  · rw [h] at hr; cases hr
  · exact ⟨s, t, e, by rw [h]; rfl⟩

theorem phase_stl {T : ℕ} {a : Reg} (h : PhaseReg N T a) (hr : a.role = .stl) :
    a = stlReg a.id a.lab N T a.rec0 ∧ a.rec0.minIn = none := by
  rcases h with h | ⟨_, r, h, h'⟩ | ⟨_, h⟩ | ⟨_, s, t, e, h⟩
  · rw [h] at hr; cases hr
  · rw [h]; exact ⟨rfl, h'⟩
  · rw [h] at hr; cases hr
  · rw [h] at hr; cases hr

theorem phase_free {T : ℕ} {a : Reg} (h : PhaseReg N T a) (hr : a.role = .free) :
    a = freeReg a.id a.lab N T := by
  rcases h with h | ⟨_, r, h, h'⟩ | ⟨_, h⟩ | ⟨_, s, t, e, h⟩
  · rw [h] at hr; cases hr
  · rw [h] at hr; cases hr
  · rw [h]; rfl
  · rw [h] at hr; cases hr

namespace Base

theorem lab_same (hB : Base S N D') {i j : Fin k} (hi : S.role i ≠ .neu) (hj : S.role j ≠ .neu)
    (h : (S.reg i).lab = (S.reg j).lab) : S.Same i j := by
  obtain ⟨x, h1, h2⟩ := hB.forest.label i hi
  obtain ⟨y, h3, h4⟩ := hB.forest.label j hj
  cases hB.ids x y (by rw [h2, h4, h])
  exact h1.trans h3.symm

theorem target (hB : Base S N D') {u : Fin k} (h : Meets S u) : S.role (D' u).y = .stl :=
  (hB.data u h).meet.other

theorem foreign (hB : Base S N D') {ld : Fin k} (h : Meets S ld) (i : Fin k) (hi : S.role i = .stl)
    (hp : S.pos i = S.pos (D' ld).y) : (S.reg i).lab ≠ (S.reg ld).lab := by
  intro e
  cases stl_inj hB.forest hi (hB.target h) hp
  exact (hB.data ld h).meet.foreign
    (hB.lab_same (by rw [h.1]; decide) (by rw [hi]; decide) e.symm)

theorem one (hB : Base S N D') {ld ld' : Fin k} (h : Meets S ld) (h' : S.role ld' = .lead)
    (e : (S.reg ld').lab = (S.reg ld).lab) : ld' = ld :=
  (hB.data ld h).meet.active.only ld'
    (hB.lab_same (by rw [h.1]; decide) (by rw [h']; decide) e.symm) h'

end Base

theorem T_lt (hj : j < eL N) : L0 N + 8 * j + 8 ≤ SyncLinearDesign.LE N ∧ (L0 N + 8 * j) % 8 = 0 := by
  have h := (L0_lt N).2.2
  unfold eL at hj
  constructor
  · omega
  · unfold L0 G0; omega

/-- What the leaders read. -/
theorem LinkInv.reads (hB : Base S N D') (h : LinkInv S S₁ N D' j rec Y₀ Y Q) (hj : j < eL N)
    {ld : Fin k} (hl : S.role ld = .lead) {co : List Reg} (hc : CoOf S₁ ld co) :
    Reads S rec ld (Q ld) co := by
  have hT : L0 N + 8 * j < SyncLinearDesign.LE N := by have := (T_lt hj).1; omega
  intro i hi hp
  obtain ⟨h1, h2⟩ := h.st.stl i hi
  rw [fin_lt hT] at h1
  have hA := h.st.amb hB.regs hT h.lw0
  have hm : S₁.reg i ∈ co := hc.mem.2 ⟨i, fun e => (by rw [e, hl] at hi; cases hi),
    by rw [h2, hp, (h.st.lead ld hl).2], rfl⟩
  have hr : (S₁.reg i).role = .stl := by rw [h1]; rfl
  have hu : ∀ b ∈ co, holder b = true → b = S₁.reg i := by
    intro b hb hh
    obtain ⟨x, _, h3, rfl⟩ := hc.mem.1 hb
    have h4 : S.role x = .stl := (h.st.role hT h.lw0 x).symm.trans ((hA x).holder.1 hh)
    have h5 : S.pos x = S.pos i := by
      rw [← (h.st.stl x h4).2, h3, (h.st.lead ld hl).2, hp]
    rw [stl_inj hB.forest h4 hi h5]
  refine ⟨fun hlab a ha hg => ⟨S₁.reg i, ?_, ?_⟩, S₁.reg i, ?_, ?_, ?_⟩
  · unfold rd
    simp only [hg, beq_self_eq_true, Bool.true_or, Bool.not_false, Bool.and_self, ite_true]
    refine find_only hm ?_ fun b hb hp => hu b hb (by rw [Bool.and_eq_true] at hp; exact hp.1)
    rw [(hA i).holder.2 hr, h1, ha, ← hlab]; simp [stlReg]
  · rw [h1]; rfl
  · exact find_only hm ((hA i).holder.2 hr) hu
  · rw [h1]; rfl
  · rw [h1]; rfl

/-- Which leaders a robot sees, by mode. -/
theorem LinkInv.sees (h : LinkInv S S₁ N D' j rec Y₀ Y Q) (hj : j < eL N)
    {i : Fin k} {co : List Reg} (hc : CoOf S₁ i co) (m : Mode) (hm : m ≠ .idle) (b : Reg) :
    (b ∈ co ∧ b.role = .lead ∧ b.mode = m) ↔
      ∃ w, w ≠ i ∧ Meets S w ∧ Q w = S₁.pos i ∧ (Y w).mode = m ∧ j ≠ 0 ∧ b = S₁.reg w := by
  have hT : L0 N + 8 * j < SyncLinearDesign.LE N := by have := (T_lt hj).1; omega
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨w, g1, g2, g3, g4⟩ := h.st.co_lead hT h.lw0 hc h1 h2
    have h3' : (Y₀ w).mode = m := by rw [g4] at h3; exact h3
    rcases h.raw w g2 with ⟨_, g5⟩ | ⟨g5, g6, _⟩
    · exact absurd (h3'.symm.trans g5) hm
    · have hM : Meets S w := by
        by_contra hM
        exact hm (h3'.symm.trans (g6.trans (h.quiet w g2 hM).1))
      exact ⟨w, g1, hM, g3, g6.symm.trans h3', g5, by rw [g4, (h.st.lead w g2).1, fin_lt hT]⟩
  · rintro ⟨w, g1, g2, g3, g4, g5, rfl⟩
    obtain ⟨g6, g7⟩ := h.st.lead w g2.1
    rw [fin_lt hT] at g6
    refine ⟨hc.mem.2 ⟨w, g1, g7.trans g3, rfl⟩, ?_, ?_⟩
    · rw [g6]; exact (h.lw0 w g2.1).role
    · rw [g6]
      rcases h.raw w g2.1 with ⟨g8, _⟩ | ⟨_, g8, _⟩
      · exact absurd g8 g5
      · exact g8.trans g4

theorem LinkInv.lead_reg (h : LinkInv S S₁ N D' j rec Y₀ Y Q) (hj : j < eL N) {w : Fin k}
    (hw : S.role w = .lead) (h0 : j ≠ 0) :
    (S₁.reg w).lab = (S.reg w).lab ∧ (S₁.reg w).ap = (Y w).ap := by
  have hT : L0 N + 8 * j < SyncLinearDesign.LE N := by have := (T_lt hj).1; omega
  rw [(h.st.lead w hw).1, fin_lt hT]
  refine ⟨(h.lw0 w hw).lab, ?_⟩
  rcases h.raw w hw with ⟨g8, _⟩ | ⟨_, _, g8⟩
  · exact absurd g8 h0
  · exact g8

/-- The arrivals of the first joint step. -/
theorem LinkInv.arr1 (hB : Base S N D') (h : LinkInv S S₁ N D' j rec Y₀ Y Q) (hj : j < eL N)
    {i : Fin k} (hi : S.role i = .stl) {co : List Reg} (hc : CoOf S₁ i co) :
    minO ((co.filter fun b => b.role == .lead && b.mode == .at1).map (·.lab)) =
      if j = aL N then minAt S D' i else none := by
  have hp := (h.st.stl i hi).2
  have ha0 : aL N = 4 * N + 4 := rfl
  rw [minO_mi]
  have key : ∀ m, m ∈ (co.filter fun b => b.role == .lead && b.mode == .at1).map (·.lab) ↔
      j = aL N ∧ ∃ w, Meets S w ∧ (D' w).y = i ∧ (S.reg w).lab = m := by
    intro m
    simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨b, h1, rfl⟩
      obtain ⟨w, _, g2, g3, g4, g5, rfl⟩ := (h.sees hj hc .at1 (by decide) b).1 h1
      have h2 := (h.stage w g2).at1_iff (hB.data w g2)
      refine ⟨h2.1.1 g4, w, g2, ?_, (h.lead_reg hj g2.1 g5).1.symm⟩
      exact stl_inj hB.forest (hB.target g2) hi (by rw [← h2.2 g4, g3, hp])
    · rintro ⟨h1, w, g2, g3, g4⟩
      have h2 := (h.stage w g2).at1_iff (hB.data w g2)
      have h3 := h2.1.2 h1
      refine ⟨S₁.reg w, (h.sees hj hc .at1 (by decide) _).2 ⟨w, fun e => ?_, g2, ?_, h3, by omega, rfl⟩, ?_⟩
      · rw [e] at g2; rw [g2.1] at hi; cases hi
      · rw [h2.2 h3, g3, hp]
      · rw [(h.lead_reg hj g2.1 (by omega)).1, g4]
  split
  · rename_i h1
    exact mi_congr fun m => (key m).trans ⟨fun h => h.2, fun h => ⟨h1, h⟩⟩
  · rename_i h1
    exact mi_none.2 fun m hm => h1 ((key m).1 hm).1

/-- The arrivals of the second joint step, seen by a robot `i` at the node of the settled robot `y`. -/
theorem LinkInv.arr2 (hB : Base S N D') (h : LinkInv S S₁ N D' j rec Y₀ Y Q) (hj : j < eL N)
    {i y : Fin k} (hy : S.role y = .stl) (hp : S₁.pos i = S.pos y) {co : List Reg} (hc : CoOf S₁ i co)
    (f : Reg → Bool) (g : ℕ → Prop) (hf : ∀ b : Reg, ∀ q, b.ap = some q → (f b = true ↔ g q))
    (hi : j = bL N → ∀ w, Keep S D' w → g (back S D' w) → w ≠ i) (m : ℕ) :
    m ∈ (co.filter fun b => b.role == .lead && b.mode == .at2 && f b).filterMap (·.ap) ↔
      j = bL N ∧ ∃ w, Keep S D' w ∧ (D' w).y = y ∧ g m ∧ back S D' w = m := by
  have hb0 : bL N = aL N + (12 * N + 12) := rfl
  simp only [List.mem_filterMap, List.mem_filter, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨b, ⟨h0, ⟨h1, h2⟩, h4⟩, h5⟩
    obtain ⟨w, _, g2, g3, g4, g5, rfl⟩ := (h.sees hj hc .at2 (by decide) b).1 ⟨h0, h1, h2⟩
    have h6 := (h.stage w g2).at2_iff (hB.data w g2)
    obtain ⟨h7, h8⟩ := h6.1.1 g4
    obtain ⟨h9, h10⟩ := h6.2 g4
    have h11 : back S D' w = m := by
      rw [(h.lead_reg hj g2.1 g5).2, h10] at h5; exact Option.some.inj h5
    refine ⟨h7, w, h8, ?_, (hf _ _ h5).1 h4, h11⟩
    exact stl_inj hB.forest (hB.target g2) hy (by rw [← h9, g3, hp])
  · rintro ⟨h1, w, g2, g3, g4, g5⟩
    have h6 := (h.stage w g2.1).at2_iff (hB.data w g2.1)
    have h7 := h6.1.2 ⟨h1, g2⟩
    obtain ⟨h9, h10⟩ := h6.2 h7
    have h5 : (S₁.reg w).ap = some m := by
      rw [(h.lead_reg hj g2.1.1 (by omega)).2, h10, g5]
    obtain ⟨k1, k2, k3⟩ := (h.sees hj hc .at2 (by decide) _).2
      ⟨w, hi h1 w g2 (by rw [g5]; exact g4), g2.1, by rw [h9, g3, hp], h7, by omega, rfl⟩
    exact ⟨S₁.reg w, ⟨k1, ⟨k2, k3⟩, (hf _ _ h5).2 g4⟩, h5⟩

/-- The records after round `0`. -/
noncomputable def recR (S : Snap n D k) (N : ℕ) (D' : Fin k → Dt k) (j : ℕ) (rec : Fin k → NodeRec)
    (i : Fin k) : NodeRec :=
  { rec i with
    minIn := if j = aL N then minAt S D' i else (rec i).minIn
    kid := if j = bL N then kidL S D' i else (rec i).kid }

theorem recR_min (i : Fin k) :
    (recR S N D' j rec i).minIn = if j = aL N then minAt S D' i else (rec i).minIn := rfl

theorem recR_kid (i : Fin k) :
    (recR S N D' j rec i).kid = if j = bL N then kidL S D' i else (rec i).kid := rfl

theorem LinkInv.upd (hB : Base S N D') (h : LinkInv S S₁ N D' j rec Y₀ Y Q) (hj : j < eL N)
    {i : Fin k} (hi : S.role i = .stl) {co : List Reg} (hc : CoOf S₁ i co) :
    upd (rec i) co = recR S N D' j rec i := by
  have hR := h.recs i hi
  have h1 := h.arr1 hB hj hi hc
  have h2 : minO ((co.filter fun b => b.role == .lead && b.mode == .at2).filterMap (·.ap)) =
      if j = bL N then mi (fun m => ∃ w, Keep S D' w ∧ (D' w).y = i ∧ back S D' w = m) else none := by
    have h3 := h.arr2 hB hj hi (h.st.stl i hi).2 hc (fun _ => true) (fun _ => True)
      (fun _ _ _ => ⟨fun _ => trivial, fun _ => rfl⟩)
      (fun _ w hw _ e => by rw [e] at hw; have := hw.1.1; rw [hi] at this; cases this)
    simp only [Bool.and_true, true_and] at h3
    rw [minO_mi]
    split
    · rename_i h4
      exact mi_congr fun m => (h3 m).trans ⟨fun h => h.2, fun h => ⟨h4, h⟩⟩
    · rename_i h4
      exact mi_none.2 fun m hm => h4 ((h3 m).1 hm).1
  have e1 : omin (rec i).minIn (if j = aL N then minAt S D' i else none) =
      if j = aL N then minAt S D' i else (rec i).minIn := by
    split
    · rename_i h4; rw [hR.min0 h4.le]; rfl
    · cases (rec i).minIn <;> rfl
  have e2 : (if j = bL N then mi (fun m => ∃ w, Keep S D' w ∧ (D' w).y = i ∧ back S D' w = m) else none).or
      (rec i).kid = if j = bL N then kidL S D' i else (rec i).kid := by
    split
    · rename_i h4; rw [hR.kid0 h4.le]; rfl
    · rfl
  unfold SyncLinearLink.upd recR
  rw [h1, h2, e1, ← e2]
  generalize (if j = bL N then mi _ else none : Option ℕ) = x
  cases x <;> rfl

/-- The command of a leader reaches the settled robot of its node, if there is one. -/
theorem obey_cases {Z : Fin k → Reg} {rec : Fin k → NodeRec} (hu : OneBoss S Z) (i : Fin k) :
    (∃ ld, S.role ld = .lead ∧ Q ld = S.pos i ∧ (S.reg ld).lab = (S.reg i).lab ∧ (Z ld).cmd ≠ .no ∧
      obey S Z Q rec i = ex (Z ld) (rec i)) ∨
    ((∀ ld, S.role ld = .lead → Q ld = S.pos i → (S.reg ld).lab = (S.reg i).lab → (Z ld).cmd = .no) ∧
      obey S Z Q rec i = rec i) := by
  by_cases hx : ∃ ld, S.role ld = .lead ∧ Q ld = S.pos i ∧ (S.reg ld).lab = (S.reg i).lab ∧ (Z ld).cmd ≠ .no
  · obtain ⟨ld, h2, h3, h4, h5⟩ := hx
    exact Or.inl ⟨ld, h2, h3, h4, h5, obey_some hu h2 h3 h4 h5⟩
  · have h : ∀ ld, S.role ld = .lead → Q ld = S.pos i → (S.reg ld).lab = (S.reg i).lab → (Z ld).cmd = .no :=
      fun ld h2 h3 h4 => by_contra fun h5 => hx ⟨ld, h2, h3, h4, h5⟩
    exact Or.inr ⟨h, obey_none h⟩

/-- The records after a slot. -/
theorem rec_next (hB : Base S N D') {Z : Fin k → Reg} {Co : Fin k → List Reg → Prop}
    (hZ : ∀ ld, Meets S ld → Nx S D' N ld j (Y ld) (Q ld) (Co ld) (Z ld))
    (hq : ∀ ld, S.role ld = .lead → ¬ Meets S ld → (Z ld).cmd = .no)
    (hu : OneBoss S Z) {i : Fin k} (hi : S.role i = .stl) (hR : Rec S D' N j Y i (rec i))
    {Y' : Fin k → Reg} (hY' : ∀ ld, (Y' ld).mode = (Z ld).mode) :
    Rec S D' N (j + 1) Y' i (obey S Z Q (recR S N D' j rec) i) := by
  have hb : bL N = aL N + (12 * N + 12) := rfl
  have hc : ∀ ld, S.role ld = .lead → (Z ld).cmd ≠ .no → Keep S D' ld ∧
      (((Z ld).cmd = .link ∧ (Z ld).a1 = some (D' ld).p ∧ (Z ld).a2 = nextL S D' ld ∧ j = bL N + 1 ∧
        Q ld = S.pos (D' ld).v) ∨
      ((Z ld).cmd = .noroot ∧ Q ld = S.pos (D' ld).r ∧ bL N + 2 ≤ j ∧ (Z ld).mode = .idle)) := by
    intro ld h1 h2
    have hM : Meets S ld := by_contra fun h => h2 (hq ld h1 h)
    rcases (hZ ld hM).cmd1 with h3 | ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact absurd h3 h2
    · exact ⟨h3, Or.inl h4⟩
    · exact ⟨h3, Or.inr h4⟩
  -- a leader that orders the root to clear its flag now
  have hroot : ∀ ld, Keep S D' ld → (D' ld).r = i → (Z ld).cmd = .noroot →
      S.role ld = .lead ∧ Q ld = S.pos i ∧ (S.reg ld).lab = (S.reg i).lab ∧ bL N + 2 ≤ j := by
    intro ld h1 h2 h3
    rcases (hc ld h1.1.1 (by rw [h3]; decide)).2 with ⟨h4, _⟩ | ⟨_, h4, h5, _⟩
    · rw [h3] at h4; cases h4
    · have hD := hB.data ld h1.1
      exact ⟨h1.1.1, by rw [h4, h2], by rw [← h2]; exact (hD.meet.active.lab _ hD.same).symm, h5⟩
  have hold : (recR S N D' j rec i).root = (rec i).root ∧ (recR S N D' j rec i).link = (rec i).link ∧
      (recR S N D' j rec i).lsib = (rec i).lsib := ⟨rfl, rfl, rfl⟩
  -- fields that no command changes
  have hsame : ∀ L : Reg, (ex L (recR S N D' j rec i)).par = (rec i).par ∧
      (ex L (recR S N D' j rec i)).sib = (rec i).sib ∧ (ex L (recR S N D' j rec i)).door = (rec i).door ∧
      (ex L (recR S N D' j rec i)).minIn = (recR S N D' j rec i).minIn ∧
      (ex L (recR S N D' j rec i)).kid = (recR S N D' j rec i).kid := by
    intro L; unfold ex; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hkeep : ∀ R : NodeRec, (R = recR S N D' j rec i ∨ ∃ L, R = ex L (recR S N D' j rec i)) →
      R.par = (rec i).par ∧ R.sib = (rec i).sib ∧ R.door = (rec i).door ∧
      R.minIn = (recR S N D' j rec i).minIn ∧ R.kid = (recR S N D' j rec i).kid := by
    rintro R (rfl | ⟨L, rfl⟩)
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact hsame L
  have hcase := obey_cases (Q := Q) (rec := recR S N D' j rec) hu i
  generalize obey S Z Q (recR S N D' j rec) i = R at hcase ⊢
  obtain ⟨f1, f2, f3, f4, f5⟩ := hkeep R (by
    rcases hcase with ⟨ld, _, _, _, _, h⟩ | ⟨_, h⟩
    · exact Or.inr ⟨_, h⟩
    · exact Or.inl h)
  refine ⟨f1.trans hR.par, f2.trans hR.sib, f3.trans hR.door, fun h => ?_, fun h => ?_, fun h => ?_,
    fun h => ?_, fun h => ?_, fun h ld h1 h2 => ?_, ?_⟩
  · rw [f4, recR_min, ite_eq_right (by omega)]; exact hR.min0 (by omega)
  · rw [f4, recR_min]
    by_cases h1 : j = aL N
    · rw [ite_eq_left h1]
    · rw [ite_eq_right h1]; exact hR.min1 (by omega)
  · rw [f5, recR_kid, ite_eq_right (by omega)]; exact hR.kid0 (by omega)
  · rw [f5, recR_kid]
    by_cases h1 : j = bL N
    · rw [ite_eq_left h1]
    · rw [ite_eq_right h1]; exact hR.kid1 (by omega)
  · have h1 := hR.link0 fun h2 => h (by omega)
    rcases hcase with ⟨ld, g1, g2, g3, g4, g5⟩ | ⟨_, g5⟩
    · obtain ⟨g6, ⟨g7, _, _, g8, g9⟩ | ⟨g7, _⟩⟩ := hc ld g1 g4
      · exfalso
        have hD := hB.data ld g6.1
        exact h (by omega) ld g6 (stl_inj hB.forest hD.meet.stl hi (by rw [← g9, g2]))
      · rw [g5]; unfold ex; rw [g7]; exact h1
    · rw [g5]; exact h1
  · by_cases h3 : j = bL N + 1
    · have hD := hB.data ld h1.1
      have h4 := (hZ ld h1.1).cmd2 h1 h3
      obtain ⟨_, ⟨_, g1, g2, _, g3⟩ | ⟨g1, _⟩⟩ := hc ld h1.1.1 (by rw [h4]; decide)
      · rcases hcase with ⟨ld', k1, k2, k3, k4, k5⟩ | ⟨k1, _⟩
        · have h5 : ld' = ld := hB.one h1.1 k1 (by
            rw [k3, ← h2]; exact hD.meet.active.lab _ hD.meet.mem)
          subst h5
          rw [k5]; unfold ex; rw [h4]; exact ⟨g1, g2⟩
        · have := k1 ld h1.1.1 (by rw [g3, h2]) (by
            rw [← h2]; exact (hD.meet.active.lab _ hD.meet.mem).symm)
          rw [h4] at this; cases this
      · rw [h4] at g1; cases g1
    · have h4 := hR.link1 (by omega) ld h1 h2
      rcases hcase with ⟨ld', g1, g2, g3, g4, g5⟩ | ⟨_, g5⟩
      · obtain ⟨g6, ⟨_, _, _, g8, _⟩ | ⟨g7, _⟩⟩ := hc ld' g1 g4
        · exact absurd g8 h3
        · rw [g5]; unfold ex; rw [g7]; exact h4
      · rw [g5]; exact h4
  · have hiff : (∃ ld, Keep S D' ld ∧ (D' ld).r = i ∧ bL N < j + 1 ∧ (Y' ld).mode = .idle) ↔
        (∃ ld, Keep S D' ld ∧ (D' ld).r = i ∧ bL N < j ∧ (Y ld).mode = .idle) ∨
          ∃ ld, Keep S D' ld ∧ (D' ld).r = i ∧ (Z ld).cmd = .noroot := by
      constructor
      · rintro ⟨ld, h1, h2, h3, h4⟩
        rw [hY'] at h4
        rcases ((hZ ld h1.1).cl h1 h3).1 h4 with h5 | h5
        · exact Or.inl ⟨ld, h1, h2, h5⟩
        · exact Or.inr ⟨ld, h1, h2, h5⟩
      · rintro (⟨ld, h1, h2, h3, h4⟩ | ⟨ld, h1, h2, h3⟩)
        · exact ⟨ld, h1, h2, by omega, by
            rw [hY']; exact ((hZ ld h1.1).cl h1 (by omega)).2 (Or.inl ⟨h3, h4⟩)⟩
        · have h4 := (hroot ld h1 h2 h3).2.2.2
          exact ⟨ld, h1, h2, by omega, by
            rw [hY']; exact ((hZ ld h1.1).cl h1 (by omega)).2 (Or.inr h3)⟩
    rw [hiff, not_or]
    rcases hcase with ⟨ld, g1, g2, g3, g4, g5⟩ | ⟨g1, g5⟩
    · obtain ⟨g6, ⟨g7, _, _, g8, _⟩ | ⟨g7, g8, _⟩⟩ := hc ld g1 g4
      · have h1 : ¬ ∃ ld, Keep S D' ld ∧ (D' ld).r = i ∧ (Z ld).cmd = .noroot := by
          rintro ⟨ld', h1, h2, h3⟩
          have := (hroot ld' h1 h2 h3).2.2.2
          omega
        rw [g5]; unfold ex; rw [g7]
        exact hR.root.trans ⟨fun h => ⟨h.1, h.2, h1⟩, fun h => ⟨h.1, h.2.1⟩⟩
      · have hD := hB.data ld g6.1
        have h1 : (D' ld).r = i := stl_inj hB.forest hD.stl hi (by rw [← g8, g2])
        rw [g5]; unfold ex; rw [g7]
        exact ⟨fun h => (by cases h), fun h => absurd ⟨ld, g6, h1, g7⟩ h.2.2⟩
    · have h1 : ¬ ∃ ld, Keep S D' ld ∧ (D' ld).r = i ∧ (Z ld).cmd = .noroot := by
        rintro ⟨ld', h1, h2, h3⟩
        obtain ⟨k1, k2, k3, _⟩ := hroot ld' h1 h2 h3
        rw [g1 ld' k1 k2 k3] at h3; cases h3
      rw [g5]
      exact hR.root.trans ⟨fun h => ⟨h.1, h.2, h1⟩, fun h => ⟨h.1, h.2.1⟩⟩

/-- **The induction step of the invariant of phase L.** -/
theorem inv_step (hB : Base S N D') {sn : ℕ → Snap n D k} (hsn : ∀ r < 8, Round (sn r) (sn (r + 1)))
    (h : LinkInv S (sn 0) N D' j rec Y₀ Y Q) (hj : j < eL N) :
    ∃ rec' Y₀' Y' Q', LinkInv S (sn 8) N D' (j + 1) rec' Y₀' Y' Q' := by
  have hb : bL N = aL N + (12 * N + 12) := rfl
  have hT := T_lt hj
  have hL := L0_lt N
  -- what each leader does
  have hex : ∀ ld, ∃ Z : Reg, (Meets S ld → Nx S D' N ld j (Y ld) (Q ld) (CoOf (sn 0) ld) Z) ∧
      (¬ Meets S ld → Z = Y ld) := by
    intro ld
    by_cases hM : Meets S ld
    · obtain ⟨Z, hZ⟩ := next_slot (rec := rec) (Y := Y) (hB.data ld hM) (h.lw ld hM.1) (h.pl ld hM.1)
        (h.tm ld hM.1) (h.stage ld hM) (Co := CoOf (sn 0) ld) h.recs (fun u hu => hB.target hu)
        (hB.foreign hM) (fun co hc => h.reads hB hj hM.1 hc) (by
          intro co hc h1 h2
          have h3 := ((h.stage ld hM).at2_iff (hB.data ld hM))
          have h4 := (h3.2 (h3.1.2 ⟨h1, h2⟩)).1
          have h5 := h.arr2 hB hj (hB.target hM) ((h.st.lead ld hM.1).2.trans h4) hc
            (fun b => decide (back S D' ld < b.ap.getD 0)) (fun q => back S D' ld < q)
            (fun b q hq => by rw [hq]; simp)
            (fun _ w _ hw e => by rw [e] at hw; exact lt_irrefl _ hw)
          unfold nextL
          rw [minO_mi]
          exact congrArg (fun x => Option.or x _)
            (mi_congr fun m => (h5 m).trans ⟨fun h => h.2, fun h => ⟨h1, h⟩⟩))
      exact ⟨Z, fun _ => hZ, fun h => absurd hM h⟩
    · exact ⟨Y ld, fun h => absurd h hM, fun _ => rfl⟩
  choose Z hZ1 hZ2 using hex
  have hZq : ∀ ld, S.role ld = .lead → ¬ Meets S ld → (Z ld).cmd = .no := fun ld h1 h2 => by
    rw [hZ2 ld h2]; exact (h.pl ld h1).cmd
  have hZl : LWs S N Z := by
    intro ld h1
    by_cases hM : Meets S ld
    · exact (hZ1 ld hM).lw
    · rw [hZ2 ld hM]; exact h.lw ld h1
  have hZt : ∀ ld, S.role ld = .lead → (Z ld).T = L0 N + 8 * j := by
    intro ld h1
    by_cases hM : Meets S ld
    · exact (hZ1 ld hM).tm.trans (h.tm ld h1)
    · rw [hZ2 ld hM]; exact h.tm ld h1
  have hu : OneBoss S Z := by
    intro ld ld' h1 h2 h3 h4
    have hM : Meets S ld := by_contra fun h => h3 (hZq ld h1 h)
    exact hB.one hM h2 h4
  have hs := slot_L (Z := Z) (rec' := recR S N D' j rec) hsn hB.regs h.st (by omega) hT.2 hT.1 h.lw0 hZl
    h.cmd0 hu
    (fun ld h1 => by
      by_cases hM : Meets S ld
      · exact (hZ1 ld hM).idl
      · rw [hZ2 ld hM]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h.quiet ld h1 hM).1))))))
    (fun ld h1 => by rw [h.eff ld h1]; exact h.lw ld h1)
    (fun ld h1 co hc => by
      rw [h.eff ld h1, ← withT (hZt ld h1)]
      by_cases hM : Meets S ld
      · exact (hZ1 ld hM).step co hc
      · rw [hZ2 ld hM]
        unfold linkStep
        rw [(h.quiet ld h1 hM).1])
    (fun i h1 co hc => h.upd hB hj h1 hc)
  refine ⟨_, _, fun ld => { endY (Z ld) with T := L0 N + 8 * (j + 1) }, _, hs,
    fun ld h1 => (hZl ld h1).endY, fun ld h1 => (hZl ld h1).endY.withT _, fun _ _ => rfl, fun ld h1 => ?_,
    fun _ _ => rfl, fun _ _ => Or.inr ⟨by omega, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩,
    fun ld h1 hM => ?_, fun ld hM => (hZ1 ld hM).stage.withT _, fun i hi => ?_⟩
  · exact leadStart_later (hZl ld h1).endY (by omega)
  · obtain ⟨h2, h3, h4, h5, h6⟩ := h.quiet ld h1 hM
    refine ⟨?_, h3, h4, h5, ?_⟩
    · change (Z ld).mode = _; rw [hZ2 ld hM]; exact h2
    · rw [hZ2 ld hM, (h.pl ld h1).mv]; exact h6
  · exact rec_next hB hZ1 hZq hu hi (h.recs i hi) (fun _ => rfl)

/-- The invariant at the beginning of phase L. -/
theorem inv_zero (hB : Base S N D') :
    ∃ rec Y₀ Y Q, LinkInv S S N D' 0 rec Y₀ Y Q := by
  have hL := L0_lt N
  have hT : L0 N < SyncLinearDesign.LE N := by omega
  have hld : ∀ i, S.role i = .lead → ∃ s t e, S.reg i = leadReg (S.reg i).id (S.reg i).lab N (L0 N) s t e :=
    fun i hi => phase_lead (hB.regs i) hi
  have hG : (L0 N == G0 N) = false := by simp; omega
  -- the first round of a leader
  have hst : ∀ i, S.role i = .lead → leadStart (S.reg i) =
      if (S.reg i).ev = .meet then { startTour (S.reg i) .find1 with dep := 0, carry := false }
      else S.reg i := by
    intro i hi
    obtain ⟨s, t, e, h⟩ := hld i hi
    rw [h]
    unfold leadStart leadReg
    simp only [hG, Bool.false_and, Bool.false_eq_true, ite_false, ite_true, beq_iff_eq]
  have hlw : LWs S N fun i => S.reg i := by
    intro i hi
    obtain ⟨s, t, e, h⟩ := hld i hi
    dsimp only
    refine ⟨rfl, rfl, ?_, hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Or.inl ?_⟩ <;> rw [h] <;> rfl
  refine ⟨fun i => (S.reg i).rec0, fun i => S.reg i, fun i => leadStart (S.reg i), S.pos, ?_, hlw, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨rfl, fun _ _ => ⟨rfl, rfl⟩, fun i hi => ⟨?_, rfl⟩, fun i hi => ⟨?_, rfl⟩, fun i hi => ⟨?_, rfl⟩⟩
    · rw [Nat.mul_zero, Nat.add_zero, fin_lt hT]; exact phase_free (hB.regs i) hi
    · rw [Nat.mul_zero, Nat.add_zero, fin_lt hT]; exact (phase_stl (hB.regs i) hi).1
    · rw [Nat.mul_zero, Nat.add_zero, fin_lt hT]
      obtain ⟨s, t, e, h⟩ := hld i hi
      exact withT (by rw [h]; rfl)
  · intro i hi
    beta_reduce
    rw [hst i hi]
    have h := hlw i hi
    split
    · exact ⟨h.id, h.lab, h.N, h.role, h.fresh, h.walk, h.trip, h.probe, h.claim, rfl, rfl, h.cmd⟩
    · exact h
  · intro i hi
    obtain ⟨s, t, e, h⟩ := hld i hi
    rw [h]; rfl
  · intro i hi
    obtain ⟨s, t, e, h⟩ := hld i hi
    exact congrArg leadStart (withT (T := L0 N + 8 * 0) (by rw [h]; rfl)).symm
  · intro i hi
    obtain ⟨s, t, e, h⟩ := hld i hi
    rw [hst i hi]; split <;> rw [h] <;> rfl
  · intro i hi
    obtain ⟨s, t, e, h⟩ := hld i hi
    exact Or.inl ⟨rfl, by rw [h]; rfl⟩
  · intro i hi
    obtain ⟨s, t, e, h⟩ := hld i hi
    rw [hst i hi]; split <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [h] <;> rfl
  · intro i hi hM
    obtain ⟨s, t, e, h⟩ := hld i hi
    have h1 : ¬ (S.reg i).ev = .meet := fun h => hM ⟨hi, h⟩
    refine ⟨?_, ?_⟩
    · rw [hst i hi, ite_eq_right h1, h]; rfl
    · obtain ⟨j, h2, h3⟩ := hB.forest.home i (Or.inr hi)
      exact ⟨j, h2, Relation.EqvGen.rel _ _ (Or.inr ⟨Or.inr hi, h2, h3⟩), h3⟩
  · intro i hM
    have hD := hB.data i hM
    rw [hst i hM.1, ite_eq_left hM.2]
    exact .find1 [] _ _ rfl rfl (fun z hz => by cases hz) rfl ⟨rfl, rfl, fun h => absurd rfl h⟩
      ⟨_, rfl, hD.pos⟩
  · intro i hi
    exact ⟨rfl, rfl, rfl, fun _ => (phase_stl (hB.regs i) hi).2, fun h => by unfold aL at h; omega, fun _ => rfl,
      fun h => by unfold bL at h; omega, fun _ => ⟨rfl, rfl⟩, fun h => by omega,
      ⟨fun h => ⟨h, fun ⟨_, _, _, h, _⟩ => by omega⟩, fun h => h.1⟩⟩

/-- The invariant at every slot boundary of phase L. -/
theorem inv_all (hB : Base S N D') {sn : ℕ → Snap n D k} (h0 : sn 0 = S)
    (hsn : ∀ t < 8 * eL N, Round (sn t) (sn (t + 1))) :
    ∀ j ≤ eL N, ∃ rec Y₀ Y Q, LinkInv S (sn (8 * j)) N D' j rec Y₀ Y Q := by
  intro j
  induction j with
  | zero => intro _; rw [Nat.mul_zero, h0]; exact inv_zero hB
  | succ j ih =>
    intro hj
    obtain ⟨rec, Y₀, Y, Q, h⟩ := ih (by omega)
    exact inv_step (sn := fun r => sn (8 * j + r)) hB (fun r hr => hsn (8 * j + r) (by omega)) h (by omega)

end All

end Whole

section After

/-! ## Kept links have no cycle -/

/-- **L5 (i) for components.**  `τ` sends the root of a linked tree to the root of the tree behind its
door and fixes the others.  If a linked tree with a larger label than its target has no smaller
predecessor, every root is sent to a root that is not linked. -/
theorem exists_sink {α : Type} [Fintype α] [DecidableEq α] (τ : α → α) (P : α → Prop) (lab : α → ℕ)
    (h0 : ∀ x, ¬ P x → τ x = x) (h1 : ∀ x, P x → P (τ x) → lab x ≠ lab (τ x))
    (h2 : ∀ x z, P x → P z → τ z = x → P (τ x) → lab (τ x) < lab x → ¬ lab z < lab x) :
    ∃ M, ∀ x, ¬ P (τ^[M] x) := by
  classical
  have key : ∀ m, ∀ Z : Finset α, Z.card = m → Z.Nonempty → (∀ z ∈ Z, P z ∧ τ z ∈ Z) → False := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro Z hm hne hZ
      have hsub : Z.image τ ⊆ Z := by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
        exact (hZ x hx).2
      by_cases he : Z.image τ = Z
      · obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image Z lab hne
        obtain ⟨b, hb, hba⟩ := Finset.mem_image.1 (by rw [he]; exact ha : a ∈ Z.image τ)
        have h3 := (hZ a ha).2
        refine h2 a b (hZ a ha).1 (hZ b hb).1 hba (hZ _ h3).1 ?_ ?_
        · exact lt_of_le_of_ne (hmax _ h3) (h1 a (hZ a ha).1 (hZ _ h3).1).symm
        · refine lt_of_le_of_ne (hmax b hb) ?_
          have := h1 b (hZ b hb).1 (by rw [hba]; exact (hZ a ha).1)
          rwa [hba] at this
      · refine ih _ ?_ (Z.image τ) rfl (hne.image τ) ?_
        · rw [← hm]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, he⟩)
        · intro z hz
          exact ⟨(hZ z (hsub hz)).1, Finset.mem_image_of_mem τ (hsub hz)⟩
  have hex : ∀ x, ∃ m, ¬ P (τ^[m] x) := by
    intro x
    by_contra h
    have h' : ∀ m, P (τ^[m] x) := fun m => by_contra fun hm => h ⟨m, hm⟩
    refine key _ (Finset.univ.filter fun z => ∃ m, τ^[m] x = z) rfl
      ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, 0, rfl⟩⟩ ?_
    intro z hz
    obtain ⟨m, rfl⟩ := (Finset.mem_filter.1 hz).2
    exact ⟨h' m, Finset.mem_filter.2 ⟨Finset.mem_univ _, m + 1, Function.iterate_succ_apply' τ m x⟩⟩
  choose m hm using hex
  refine ⟨Finset.univ.sup m, fun x => ?_⟩
  have h3 : ∀ d z, ¬ P z → τ^[d] z = z := by
    intro d
    induction d with
    | zero => intro z _; rfl
    | succ d ih => intro z hz; rw [Function.iterate_succ_apply, h0 z hz, ih z hz]
  have h4 : Finset.univ.sup m = (Finset.univ.sup m - m x) + m x :=
    (Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ x))).symm
  rw [h4, Function.iterate_add_apply, h3 _ _ (hm x)]
  exact hm x

/-! ## The snapshot after phase L -/

/-- **What phase L leaves.**  `R` are the new records of the settled robots. -/
structure Post (S S' : Snap n D k) (N : ℕ) (D' : Fin k → Dt k) (R : Fin k → NodeRec) : Prop where
  graph : S'.G = S.G
  neu : ∀ i, S.role i = .neu → S'.reg i = S.reg i ∧ S'.pos i = S.pos i
  free : ∀ i, S.role i = .free →
    S'.reg i = freeReg (S.reg i).id (S.reg i).lab (2 * N) 0 ∧ S'.pos i = S.pos i
  stl : ∀ i, S.role i = .stl →
    S'.reg i = stlReg (S.reg i).id (S.reg i).lab (2 * N) 0 (R i) ∧ S'.pos i = S.pos i
  lead : ∀ i, S.role i = .lead → S'.reg i = freeReg (S.reg i).id (S.reg i).lab (2 * N) 0 ∧
    ∃ h, S.role h = .stl ∧ S.Same i h ∧ S'.pos i = S.pos h
  par : ∀ i, S.role i = .stl → (R i).par = (S.reg i).rec0.par ∧ (R i).sib = (S.reg i).rec0.sib
  kid : ∀ i, S.role i = .stl → (R i).kid = kidL S D' i
  clean : ∀ i, (R i).door = none ∧ (R i).minIn = none
  link0 : ∀ i, S.role i = .stl → (∀ ld, Keep S D' ld → (D' ld).v ≠ i) →
    (R i).link = (S.reg i).rec0.link ∧ (R i).lsib = (S.reg i).rec0.lsib
  link1 : ∀ i, S.role i = .stl → ∀ ld, Keep S D' ld → (D' ld).v = i →
    (R i).link = some (D' ld).p ∧ (R i).lsib = nextL S D' ld
  root : ∀ i, S.role i = .stl → ((R i).root = true ↔ (S.reg i).rec0.root = true ∧
    ¬ ∃ ld, Keep S D' ld ∧ (D' ld).r = i)

/-- The invariant at the end of phase L. -/
theorem post_of_inv {S S₁ : Snap n D k} {N : ℕ} {D' : Fin k → Dt k} {rec : Fin k → NodeRec}
    {Y₀ Y : Fin k → Reg} {Q : Fin k → Fin n} (hB : Base S N D')
    (h : LinkInv S S₁ N D' (eL N) rec Y₀ Y Q) :
    Post S S₁ N D' fun i => { rec i with door := none, minIn := none, par2 := none, kid2 := none, sib2 := none } := by
  have hT : L0 N + 8 * eL N = SyncLinearDesign.LE N := (L0_lt N).2.2
  have hb : bL N = 4 * N + 4 + (12 * N + 12) := rfl
  have ha : aL N = 4 * N + 4 := rfl
  have he : eL N = 18 * N + 24 := rfl
  have hst := h.st
  rw [hT] at hst
  -- at the end every leader is idle
  have hidle : ∀ ld, Meets S ld → (Y ld).mode = .idle ∧
      ∃ x, S.role x = .stl ∧ S.Same ld x ∧ Q ld = S.pos x := by
    intro ld hM
    have hD := hB.data ld hM
    cases h.stage ld hM with
    | find1 pre w post g1 g2 | collect pre w post g1 _ g2 | find2 pre w post g1 _ g2 =>
      have := pre_lt hD g1; omega
    | w1 g | at1 g | upA _ g | w2 _ g | at2 _ g | upB1 _ g | upB0 _ _ g => omega
    | dropped _ _ g1 g2 => exact ⟨g1, _, hD.meet.stl, hD.meet.mem, g2⟩
    | done _ _ g1 g2 => exact ⟨g1, _, hD.stl, hD.same, g2⟩
  refine ⟨hst.graph, hst.neu, fun i hi => ?_, fun i hi => ?_, fun i hi => ⟨?_, ?_⟩, fun i hi => ?_,
    fun i hi => ?_, fun _ => ⟨rfl, rfl⟩, fun i hi g => ?_, fun i hi ld g1 g2 => ?_, fun i hi => ?_⟩
  · refine ⟨?_, (hst.free i hi).2⟩
    rw [(hst.free i hi).1, fin_end]; rfl
  · refine ⟨?_, (hst.stl i hi).2⟩
    rw [(hst.stl i hi).1, fin_end]; rfl
  · have g := h.lw0 i hi
    rw [(hst.lead i hi).1, fin_end]
    unfold newStage
    simp only [g.role, g.id, g.lab, g.N]
  · rw [(hst.lead i hi).2]
    by_cases hM : Meets S i
    · exact (hidle i hM).2
    · exact (h.quiet i hi hM).2
  · exact ⟨(h.recs i hi).par, (h.recs i hi).sib⟩
  · exact (h.recs i hi).kid1 (by omega)
  · exact (h.recs i hi).link0 fun _ => g
  · exact (h.recs i hi).link1 (by omega) ld g1 g2
  · refine (h.recs i hi).root.trans (and_congr_right fun _ => not_congr ?_)
    exact exists_congr fun ld => and_congr_right fun g => and_iff_left ⟨by omega, (hidle ld g.1).1⟩

theorem same_neu {S : Snap n D k} {i j : Fin k} (h : S.Same i j) :
    i = j ∨ (S.role i ≠ .neu ∧ S.role j ≠ .neu) := by
  induction h with
  | rel a b hab =>
    refine Or.inr ?_
    rcases hab with ⟨_, h1, h2, _⟩ | ⟨h1, h2, _⟩
    · rw [h1, h2]; exact ⟨by decide, by decide⟩
    · refine ⟨?_, by rw [h2]; decide⟩
      rcases h1 with h1 | h1 <;> rw [h1] <;> decide
  | refl a => exact Or.inl rfl
  | symm a b _ ih => exact ih.elim (fun h => Or.inl h.symm) fun h => Or.inr ⟨h.2, h.1⟩
  | trans a b c _ _ ih1 ih2 =>
    rcases ih1 with rfl | ih1
    · exact ih2
    · rcases ih2 with rfl | ih2
      · exact Or.inr ih1
      · exact Or.inr ⟨ih1.1, ih2.2⟩

namespace Post
variable {S S' : Snap n D k} {N : ℕ} {D' : Fin k → Dt k} {R : Fin k → NodeRec}

theorem role_eq (h : Post S S' N D' R) (i : Fin k) :
    S'.role i = if S.role i = .lead then .free else S.role i := by
  unfold Snap.role
  rcases role_cases S i with h1 | h1 | h1 | h1
  · rw [(h.neu i h1).1, ite_eq_right (by unfold Snap.role at h1; rw [h1]; decide)]
  · rw [(h.free i h1).1, ite_eq_right (by unfold Snap.role at h1; rw [h1]; decide)]; exact h1.symm
  · rw [(h.stl i h1).1, ite_eq_right (by unfold Snap.role at h1; rw [h1]; decide)]; exact h1.symm
  · rw [(h.lead i h1).1, ite_eq_left (by exact h1)]; rfl

theorem stl_iff (h : Post S S' N D' R) (i : Fin k) :
    S'.role i = .stl ↔ S.role i = .stl := by
  rw [h.role_eq]
  rcases role_cases S i with h1 | h1 | h1 | h1 <;> rw [h1] <;> decide

theorem neu_iff (h : Post S S' N D' R) (i : Fin k) :
    S'.role i = .neu ↔ S.role i = .neu := by
  rw [h.role_eq]
  rcases role_cases S i with h1 | h1 | h1 | h1 <;> rw [h1] <;> decide

theorem rec_eq (h : Post S S' N D' R) {i : Fin k} (hi : S.role i = .stl) : (S'.reg i).rec0 = R i := by
  rw [(h.stl i hi).1]; rfl

/-- The pointers after phase L: the old ones and the kept links. -/
theorem up_true (h : Post S S' N D' R) {i : Fin k} (hi : S.role i = .stl) :
    upPort (S'.reg i) true = upPort (S.reg i) true ∧ nextPort (S'.reg i) true = nextPort (S.reg i) true := by
  simp only [upPort, nextPort, h.rec_eq hi, h.par i hi, and_self]

theorem up_false (h : Post S S' N D' R) {i : Fin k} (hi : S.role i = .stl)
    (hn : ∀ ld, Keep S D' ld → (D' ld).v ≠ i) :
    upPort (S'.reg i) false = upPort (S.reg i) false ∧ nextPort (S'.reg i) false = nextPort (S.reg i) false := by
  simp only [upPort, nextPort, h.rec_eq hi, h.link0 i hi hn, and_self]

theorem up_link (h : Post S S' N D' R) (hB : Base S N D') {ld : Fin k} (hk : Keep S D' ld) :
    upPort (S'.reg (D' ld).v) false = some (D' ld).p ∧
      nextPort (S'.reg (D' ld).v) false = nextL S D' ld ∧ upPort (S.reg (D' ld).v) false = none := by
  have hD := hB.data ld hk.1
  have h1 := h.link1 _ hD.meet.stl ld hk rfl
  refine ⟨?_, ?_, hD.meet.active.link _ hD.meet.mem⟩
  · simp only [upPort, h.rec_eq hD.meet.stl, h1.1]
  · simp only [nextPort, h.rec_eq hD.meet.stl, h1.2]

/-- An old pointer stays. -/
theorem up_old (h : Post S S' N D' R) (hB : Base S N D') {i : Fin k} (hi : S.role i = .stl) {b : Bool}
    (hu : upPort (S.reg i) b ≠ none) :
    upPort (S'.reg i) b = upPort (S.reg i) b ∧ nextPort (S'.reg i) b = nextPort (S.reg i) b := by
  cases b with
  | true => exact h.up_true hi
  | false =>
    refine h.up_false hi fun ld hk e => hu ?_
    rw [← e]; exact (h.up_link hB hk).2.2

theorem points_iff (h : Post S S' N D' R) (hB : Base S N D') (i : Fin k) (b : Bool) (j : Fin k) :
    S'.Points i b j ↔ S.Points i b j ∨ (b = false ∧ ∃ ld, Keep S D' ld ∧ (D' ld).v = i ∧ (D' ld).y = j) := by
  constructor
  · rintro ⟨h1, h2, p, h3, h4⟩
    rw [h.stl_iff] at h1 h2
    rw [(h.stl i h1).2, (h.stl j h2).2, hop_congr h.graph] at h4
    by_cases hu : upPort (S.reg i) b = none
    · cases b with
      | true => rw [(h.up_true h1).1, hu] at h3; cases h3
      | false =>
        by_cases hn : ∃ ld, Keep S D' ld ∧ (D' ld).v = i
        · obtain ⟨ld, hk, rfl⟩ := hn
          have hD := hB.data ld hk.1
          rw [(h.up_link hB hk).1] at h3
          cases h3
          rw [hD.meet.hop] at h4
          exact Or.inr ⟨rfl, ld, hk, rfl, stl_inj hB.forest hD.meet.other h2 (Option.some.inj h4)⟩
        · rw [(h.up_false h1 fun ld hk e => hn ⟨ld, hk, e⟩).1, hu] at h3; cases h3
    · rw [(h.up_old hB h1 hu).1] at h3
      exact Or.inl ⟨h1, h2, p, h3, h4⟩
  · rintro (⟨h1, h2, p, h3, h4⟩ | ⟨rfl, ld, hk, rfl, rfl⟩)
    · refine ⟨(h.stl_iff i).2 h1, (h.stl_iff j).2 h2, p, ?_, ?_⟩
      · rw [(h.up_old hB h1 (by rw [h3]; simp)).1, h3]
      · rw [(h.stl i h1).2, (h.stl j h2).2, hop_congr h.graph]; exact h4
    · have hD := hB.data ld hk.1
      refine ⟨(h.stl_iff _).2 hD.meet.stl, (h.stl_iff _).2 hD.meet.other, _,
        (h.up_link hB hk).1, ?_⟩
      rw [(h.stl _ hD.meet.stl).2, (h.stl _ hD.meet.other).2, hop_congr h.graph]
      exact hD.meet.hop

/-- Settled robots of one component stay in one component. -/
theorem mono_stl (h : Post S S' N D' R) (hB : Base S N D') {a c : Fin k} (ha : S.role a = .stl)
    (hc : S.role c = .stl) (hs : S.Same a c) : S'.Same a c := by
  have key : ∀ i j, S.Joined i j →
      ((∃ x, S.role x = .stl ∧ S.pos i = S.pos x ∧ S'.Same a x) ↔
        ∃ x, S.role x = .stl ∧ S.pos j = S.pos x ∧ S'.Same a x) := by
    intro i j hij
    rcases hij with ⟨b, hb⟩ | ⟨_, _, hp⟩
    · have h1 : S'.Same i j := Relation.EqvGen.rel _ _ (Or.inl ⟨b, (h.points_iff hB i b j).2 (Or.inl hb)⟩)
      constructor
      · rintro ⟨x, h2, h3, h4⟩
        cases stl_inj hB.forest hb.1 h2 h3
        exact ⟨j, hb.2.1, rfl, h4.trans h1⟩
      · rintro ⟨x, h2, h3, h4⟩
        cases stl_inj hB.forest hb.2.1 h2 h3
        exact ⟨i, hb.1, rfl, h4.trans h1.symm⟩
    · rw [hp]
  obtain ⟨x, h1, h2, h3⟩ := (same_inv key hs).1 ⟨a, ha, rfl, Snap.Same.refl a⟩
  cases stl_inj hB.forest hc h1 h2
  exact h3

/-- Every robot that is not neutral has a settled robot at its new node, of its old component. -/
theorem new_home (h : Post S S' N D' R) (hB : Base S N D') {i : Fin k} (hi : S.role i ≠ .neu) :
    ∃ x, S.role x = .stl ∧ S.Same i x ∧ S'.Same i x ∧ S'.pos i = S.pos x := by
  rcases role_cases S i with h1 | h1 | h1 | h1
  · exact absurd h1 hi
  · obtain ⟨x, h2, h3⟩ := hB.forest.home i (Or.inl h1)
    have h4 : S'.pos i = S.pos x := (h.free i h1).2.trans h3
    refine ⟨x, h2, Relation.EqvGen.rel _ _ (Or.inr ⟨Or.inl h1, h2, h3⟩),
      Relation.EqvGen.rel _ _ (Or.inr ⟨Or.inl ?_, (h.stl_iff x).2 h2, ?_⟩), h4⟩
    · rw [h.role_eq, h1]; rfl
    · rw [h4, (h.stl x h2).2]
  · exact ⟨i, h1, Snap.Same.refl i, Snap.Same.refl i, (h.stl i h1).2⟩
  · obtain ⟨_, x, h2, h3, h4⟩ := h.lead i h1
    refine ⟨x, h2, h3, Relation.EqvGen.rel _ _ (Or.inr ⟨Or.inl ?_, (h.stl_iff x).2 h2, ?_⟩), h4⟩
    · rw [h.role_eq, h1]; rfl
    · rw [h4, (h.stl x h2).2]

/-- **Components only merge.** -/
theorem mono (h : Post S S' N D' R) (hB : Base S N D') {i j : Fin k} (hs : S.Same i j) : S'.Same i j := by
  rcases same_neu hs with rfl | ⟨h1, h2⟩
  · exact Snap.Same.refl i
  · obtain ⟨x, x1, x2, x3, _⟩ := h.new_home hB h1
    obtain ⟨y, y1, y2, y3, _⟩ := h.new_home hB h2
    exact x3.trans ((h.mono_stl hB x1 y1 (x2.symm.trans (hs.trans y2))).trans y3.symm)

/-- **A kept link joins the two components.** -/
theorem keep_same (h : Post S S' N D' R) (hB : Base S N D') {ld : Fin k} (hk : Keep S D' ld) :
    S'.Same (D' ld).v (D' ld).y :=
  Relation.EqvGen.rel _ _ (Or.inl ⟨false, (h.points_iff hB _ _ _).2 (Or.inr ⟨rfl, ld, hk, rfl, rfl⟩)⟩)

theorem lab_eq (h : Post S S' N D' R) {i : Fin k} :
    (S'.reg i).lab = (S.reg i).lab ∧ (S'.reg i).id = (S.reg i).id := by
  rcases role_cases S i with h1 | h1 | h1 | h1
  · rw [(h.neu i h1).1]; exact ⟨rfl, rfl⟩
  · rw [(h.free i h1).1]; exact ⟨rfl, rfl⟩
  · rw [(h.stl i h1).1]; exact ⟨rfl, rfl⟩
  · rw [(h.lead i h1).1]; exact ⟨rfl, rfl⟩

/-! The child lists. -/

/-- Two kept links do not leave the same node. -/
theorem door_inj (hB : Base S N D') {ld ld' : Fin k} (h1 : Meets S ld) (h2 : Meets S ld')
    (e : S.Same (D' ld).v (D' ld').v) : ld = ld' :=
  (hB.data ld' h2).meet.active.only ld
    ((hB.data ld' h2).meet.mem.trans (((hB.data ld h1).meet.mem.trans e).symm)) h1.1

theorem back_hop (hB : Base S N D') {ld : Fin k} (h1 : Meets S ld) :
    S.hop (S.pos (D' ld).y) (back S D' ld) = some (S.pos (D' ld).v) := hop_rev (hB.data ld h1).meet.hop

theorem back_inj (hB : Base S N D') {ld ld' : Fin k} (h1 : Meets S ld) (h2 : Meets S ld')
    (hy : (D' ld).y = (D' ld').y) (e : back S D' ld = back S D' ld') : ld = ld' := by
  have h3 := back_hop hB h1
  rw [hy, e, back_hop hB h2] at h3
  have := stl_inj hB.forest (hB.data ld' h2).meet.stl (hB.data ld h1).meet.stl (Option.some.inj h3)
  exact door_inj hB h1 h2 (by rw [this]; exact Snap.Same.refl _)

theorem kids (h : Post S S' N D' R) (hB : Base S N D') {j : Fin k} (hj : S.role j = .stl) :
    ∃ l : List (Fin k × Bool), l.Nodup ∧ (∀ x, x ∈ l ↔ S'.Points x.1 x.2 j) ∧
      S'.Chained (S'.reg j).rec0.kid l := by
  classical
  obtain ⟨l, l1, l2, l3⟩ := hB.forest.kids j hj
  have hold : ∀ (l : List (Fin k × Bool)) (o : Option ℕ), (∀ x ∈ l, S.Points x.1 x.2 j) →
      S.Chained o l → S'.Chained o l := by
    intro l
    induction l with
    | nil => intro o _ h; exact h
    | cons x l ih =>
      intro o hx h1
      obtain ⟨k1, _, p, k2, _⟩ := hx x List.mem_cons_self
      have k3 := h.up_old hB k1 (b := x.2) (by rw [k2]; simp)
      refine ⟨?_, ?_⟩
      · rw [k3.1, h.graph, (h.stl _ k1).2]; exact h1.1
      · rw [k3.2]; exact ih _ (fun y hy => hx y (List.mem_cons_of_mem _ hy)) h1.2
  have hnot : ∀ ld, Keep S D' ld → ((D' ld).v, false) ∉ l := by
    intro ld hk hm
    obtain ⟨_, _, p, k2, _⟩ := (l2 _).1 hm
    rw [(h.up_link hB hk).2.2] at k2; cases k2
  have key : ∀ m t, (Finset.univ.filter fun ld => Keep S D' ld ∧ (D' ld).y = j ∧ t ≤ back S D' ld).card = m →
      ∃ L : List (Fin k × Bool), L.Nodup ∧
        (∀ x, x ∈ L ↔ x ∈ l ∨ ∃ ld, Keep S D' ld ∧ (D' ld).y = j ∧ t ≤ back S D' ld ∧ x = ((D' ld).v, false)) ∧
        S'.Chained ((mi fun q => ∃ ld, Keep S D' ld ∧ (D' ld).y = j ∧ t ≤ q ∧ back S D' ld = q).or
          (S.reg j).rec0.kid) L := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro t hm
      rcases mi_cases fun q => ∃ ld, Keep S D' ld ∧ (D' ld).y = j ∧ t ≤ q ∧ back S D' ld = q with ⟨q, hq⟩ | hq
      · rw [hq]
        obtain ⟨⟨ld, k1, k2, k3, k4⟩, k5⟩ := mi_some.1 hq
        obtain ⟨L, L1, L2, L3⟩ := ih _ (by
          rw [← hm]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun e => ?_⟩)
          · obtain ⟨_, g1, g2, g3⟩ := Finset.mem_filter.1 hx
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, g1, g2, by omega⟩
          · have h1 : ld ∈ (Finset.univ.filter fun ld => Keep S D' ld ∧ (D' ld).y = j ∧ q + 1 ≤ back S D' ld) := by
              rw [e]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, k1, k2, by omega⟩
            have := (Finset.mem_filter.1 h1).2.2.2
            omega) (q + 1) rfl
        refine ⟨((D' ld).v, false) :: L, List.nodup_cons.2 ⟨fun hx => ?_, L1⟩, fun x => ?_, ?_, ?_⟩
        · rcases (L2 _).1 hx with hx | ⟨ld', g1, g2, g3, g4⟩
          · exact hnot ld k1 hx
          · have e : (D' ld).v = (D' ld').v := congrArg Prod.fst g4
            cases door_inj hB k1.1 g1.1 (by rw [e]; exact Snap.Same.refl _)
            omega
        · rw [List.mem_cons, L2]
          constructor
          · rintro (rfl | hx | ⟨ld', g1, g2, g3, g4⟩)
            · exact Or.inr ⟨ld, k1, k2, by omega, rfl⟩
            · exact Or.inl hx
            · exact Or.inr ⟨ld', g1, g2, by omega, g4⟩
          · rintro (hx | ⟨ld', g1, g2, g3, g4⟩)
            · exact Or.inr (Or.inl hx)
            · have g5 := k5 _ ⟨ld', g1, g2, g3, rfl⟩
              by_cases g6 : back S D' ld' = q
              · cases back_inj hB g1.1 k1.1 (g2.trans k2.symm) (g6.trans k4.symm)
                exact Or.inl g4
              · exact Or.inr (Or.inr ⟨ld', g1, g2, by omega, g4⟩)
        · have hD := hB.data ld k1.1
          dsimp only
          rw [(h.up_link hB k1).1, h.graph, (h.stl _ hD.meet.stl).2, ← k4]; rfl
        · dsimp only
          rw [(h.up_link hB k1).2.1]
          have e : nextL S D' ld = (mi fun q' => ∃ ld, Keep S D' ld ∧ (D' ld).y = j ∧ q + 1 ≤ q' ∧
              back S D' ld = q').or (S.reg j).rec0.kid := by
            unfold nextL
            rw [k2, k4]
            exact congrArg (fun x => Option.or x _) (mi_congr fun x => Iff.rfl)
          rw [e]; exact L3
      · rw [hq]
        refine ⟨l, l1, fun x => ⟨Or.inl, ?_⟩, hold l _ (fun x hx => (l2 x).1 hx) l3⟩
        rintro (hx | ⟨ld, g1, g2, g3, _⟩)
        · exact hx
        · exact absurd ⟨ld, g1, g2, g3, rfl⟩ (mi_none.1 hq (back S D' ld))
  obtain ⟨L, L1, L2, L3⟩ := key _ 0 rfl
  refine ⟨L, L1, fun x => ?_, ?_⟩
  · rw [L2, l2, h.points_iff hB]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨ld, g1, g2, _, rfl⟩; exact ⟨rfl, ld, g1, rfl, g2⟩
    · rintro ⟨g0, ld, g1, g2, g3⟩
      exact ⟨ld, g1, g3, Nat.zero_le _, Prod.ext g2.symm g0⟩
  · rw [h.rec_eq hj, h.kid j hj]
    have e : kidL S D' j = (mi fun q' => ∃ ld, Keep S D' ld ∧ (D' ld).y = j ∧ 0 ≤ q' ∧
        back S D' ld = q').or (S.reg j).rec0.kid :=
      congrArg (fun x => Option.or x _) (mi_congr fun x => exists_congr fun w =>
        and_congr_right fun _ => and_congr_right fun _ => (and_iff_right (Nat.zero_le _)).symm)
    rw [e]; exact L3

/-- **The pointer invariant after phase L.** -/
theorem forest (h : Post S S' N D' R) (hB : Base S N D') : S'.Forest := by
  classical
  have hF := hB.forest
  -- the root of the old component
  have hrt : ∀ i, ∃ r, S.role i ≠ .neu → S.Same i r ∧ S.role r = .stl ∧ (S.reg r).rec0.root = true := by
    intro i
    by_cases hi : S.role i = .neu
    · exact ⟨i, fun h => absurd hi h⟩
    · obtain ⟨r, hr, _⟩ := hF.root i hi
      exact ⟨r, fun _ => hr⟩
  choose rt hrt using hrt
  have hrt_u : ∀ i r, S.role i ≠ .neu → S.Same i r → S.role r = .stl → (S.reg r).rec0.root = true → r = rt i := by
    intro i r hi h1 h2 h3
    obtain ⟨z, _, hz⟩ := hF.root i hi
    exact (hz r ⟨h1, h2, h3⟩).trans (hz (rt i) (hrt i hi)).symm
  have hne : ∀ i, S.role i = .stl → S.role i ≠ .neu := fun i hi => by rw [hi]; decide
  have hrt_same : ∀ i j, S.role i ≠ .neu → S.role j ≠ .neu → S.Same i j → rt i = rt j := by
    intro i j hi hj hs
    obtain ⟨h1, h2, h3⟩ := hrt i hi
    exact hrt_u j (rt i) hj (hs.symm.trans h1) h2 h3
  -- the root behind the kept link
  let P : Fin k → Prop := fun r => ∃ ld, Keep S D' ld ∧ (D' ld).r = r
  have hPu : ∀ ld ld', Keep S D' ld → Keep S D' ld' → (D' ld).r = (D' ld').r → ld = ld' := by
    intro ld ld' h1 h2 e
    have g1 := hB.data ld h1.1
    have g2 := hB.data ld' h2.1
    refine door_inj hB h1.1 h2.1 (g1.meet.mem.symm.trans (g1.same.trans ?_))
    rw [e]; exact g2.same.symm.trans g2.meet.mem
  let τ : Fin k → Fin k := fun r => if hr : P r then rt (D' hr.choose).y else r
  have hτ : ∀ ld, Keep S D' ld → τ (D' ld).r = rt (D' ld).y := by
    intro ld hk
    have hr : P (D' ld).r := ⟨ld, hk, rfl⟩
    have e : hr.choose = ld := hPu _ _ hr.choose_spec.1 hk hr.choose_spec.2
    change (if hr : P (D' ld).r then rt (D' hr.choose).y else (D' ld).r) = _
    rw [dite_eq_left hr, e]
  have hτ0 : ∀ r, ¬ P r → τ r = r := fun r hr => dite_eq_right hr
  have hlabr : ∀ ld, Keep S D' ld → (S.reg (D' ld).r).lab = (S.reg ld).lab := fun ld hk =>
    (hB.data ld hk.1).meet.active.lab _ (hB.data ld hk.1).same
  -- the label of the target, if the target is linked too
  have htarget : ∀ ld ld', Keep S D' ld → Keep S D' ld' → rt (D' ld).y = (D' ld').r →
      S.Same ld' (D' ld).y ∧ (S.reg (D' ld).y).lab = (S.reg ld').lab := by
    intro ld ld' h1 h2 e
    have g1 := hB.data ld h1.1
    have g2 := hB.data ld' h2.1
    have g3 := (hrt _ (hne _ g1.meet.other)).1
    have g4 : S.Same ld' (D' ld).y := g2.same.trans (by rw [← e]; exact g3.symm)
    exact ⟨g4, g2.meet.active.lab _ g4⟩
  obtain ⟨M, hM⟩ := exists_sink τ P (fun r => (S.reg r).lab) hτ0
    (by
      rintro _ ⟨ld, h1, rfl⟩ ⟨ld', h2, e⟩
      rw [hτ ld h1] at e ⊢
      obtain ⟨g1, g2⟩ := htarget ld ld' h1 h2 e.symm
      rw [← e, hlabr ld h1, hlabr ld' h2]
      intro g3
      cases hB.one h2.1 h1.1.1 g3
      exact (hB.data ld h1.1).meet.foreign g1)
    (by
      rintro _ _ ⟨ld, h1, rfl⟩ ⟨w, h2, rfl⟩ e ⟨ld', h3, e'⟩ hlt hlt'
      rw [hτ ld h1] at e' hlt
      rw [hτ w h2] at e
      obtain ⟨_, g2⟩ := htarget ld ld' h1 h3 e'.symm
      obtain ⟨g3, _⟩ := htarget w ld h2 h1 e
      rw [← e', hlabr ld' h3, hlabr ld h1, ← g2] at hlt
      rw [hlabr w h2, hlabr ld h1] at hlt'
      exact h1.2 ⟨hlt, (ltO_mi _ _).2 ⟨_, ⟨w, h2.1, g3, rfl⟩, hlt'⟩⟩)
  let snk : Fin k → Fin k := τ^[M]
  have hsnk0 : ∀ r, ¬ P r → snk r = r := by
    intro r hr
    change τ^[M] r = r
    generalize M = m
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply, hτ0 r hr, ih]
  have hsnkτ : ∀ r, snk (τ r) = snk r := by
    intro r
    change τ^[M] (τ r) = τ^[M] r
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hτ0 _ (hM r)]
  -- a root and the root behind its link are in one new component
  have hstep : ∀ r, S'.Same r (τ r) := by
    intro r
    by_cases hr : P r
    · obtain ⟨ld, h1, rfl⟩ := hr
      have hD := hB.data ld h1.1
      rw [hτ ld h1]
      exact (h.mono hB (hD.same.symm.trans hD.meet.mem)).trans
        ((h.keep_same hB h1).trans (h.mono hB (hrt _ (hne _ hD.meet.other)).1))
    · rw [hτ0 r hr]; exact Snap.Same.refl r
  have hsnk_same : ∀ r, S'.Same r (snk r) := by
    intro r
    change S'.Same r (τ^[M] r)
    generalize M = m
    induction m with
    | zero => exact Snap.Same.refl r
    | succ m ih => rw [Function.iterate_succ_apply']; exact ih.trans (hstep _)
  -- the invariant of the new components
  have hinv : ∀ i j, S'.Joined i j → (S.role i ≠ .neu ∧ S.role j ≠ .neu ∧ snk (rt i) = snk (rt j)) := by
    intro i j hij
    rcases hij with ⟨b, hb⟩ | ⟨h1, h2, h3⟩
    · rcases (h.points_iff hB i b j).1 hb with hb | ⟨_, ld, hk, rfl, rfl⟩
      · refine ⟨hne _ hb.1, hne _ hb.2.1, ?_⟩
        rw [hrt_same i j (hne _ hb.1) (hne _ hb.2.1) (Relation.EqvGen.rel _ _ (Or.inl ⟨b, hb⟩))]
      · have hD := hB.data ld hk.1
        refine ⟨hne _ hD.meet.stl, hne _ hD.meet.other, ?_⟩
        rw [← hrt_u (D' ld).v (D' ld).r (hne _ hD.meet.stl) (hD.meet.mem.symm.trans hD.same) hD.stl hD.flag,
          ← hsnkτ, hτ ld hk]
    · have hj := (h.stl_iff j).1 h2
      have hi : S.role i ≠ .neu := fun e => by
        rw [(h.neu_iff i).2 e] at h1; rcases h1 with h1 | h1 <;> cases h1
      obtain ⟨x, x1, x2, _, x4⟩ := h.new_home hB hi
      cases stl_inj hF hj x1 (by rw [← x4, h3, (h.stl j hj).2])
      exact ⟨hi, hne _ hj, by rw [hrt_same i j hi (hne _ hj) x2]⟩
  have hinv' : ∀ i j, S'.Same i j → S.role i ≠ .neu → S.role j ≠ .neu ∧ snk (rt i) = snk (rt j) := by
    intro i j hs hi
    have h1 : i = j ∨ (S.role i ≠ .neu ∧ S.role j ≠ .neu ∧ snk (rt i) = snk (rt j)) := by
      clear hi
      induction hs with
      | rel a b hab => exact Or.inr (hinv a b hab)
      | refl a => exact Or.inl rfl
      | symm a b _ ih => exact ih.elim (fun h => Or.inl h.symm) fun h => Or.inr ⟨h.2.1, h.1, h.2.2.symm⟩
      | trans a b c _ _ ih1 ih2 =>
        rcases ih1 with rfl | ih1
        · exact ih2
        · rcases ih2 with rfl | ih2
          · exact Or.inr ih1
          · exact Or.inr ⟨ih1.1, ih2.2.1, ih1.2.2.trans ih2.2.2⟩
    rcases h1 with rfl | h1
    · exact ⟨hi, rfl⟩
    · exact h1.2
  have hto : ∀ i, S.role i ≠ .neu → S'.Same i (snk (rt i)) := fun i hi =>
    (h.mono hB (hrt i hi).1).trans (hsnk_same _)
  have hsame : ∀ i j, S.role i ≠ .neu → (S'.Same i j ↔ S.role j ≠ .neu ∧ snk (rt i) = snk (rt j)) :=
    fun i j hi => ⟨fun hs => hinv' i j hs hi, fun ⟨hj, e⟩ => (hto i hi).trans (by rw [e]; exact (hto j hj).symm)⟩
  -- roots stay settled robots with the old flag
  have hτr : ∀ r, S.role r = .stl ∧ (S.reg r).rec0.root = true →
      S.role (τ r) = .stl ∧ (S.reg (τ r)).rec0.root = true := by
    intro r hr
    by_cases hp : P r
    · obtain ⟨ld, h1, rfl⟩ := hp
      rw [hτ ld h1]
      exact (hrt _ (hne _ (hB.data ld h1.1).meet.other)).2
    · rw [hτ0 r hp]; exact hr
  have hsnkr : ∀ r, S.role r = .stl ∧ (S.reg r).rec0.root = true →
      S.role (snk r) = .stl ∧ (S.reg (snk r)).rec0.root = true := by
    intro r hr
    change S.role (τ^[M] r) = .stl ∧ (S.reg (τ^[M] r)).rec0.root = true
    generalize M = m
    induction m with
    | zero => exact hr
    | succ m ih => rw [Function.iterate_succ_apply']; exact hτr _ ih
  have hrtr : ∀ r, S.role r = .stl → (S.reg r).rec0.root = true → rt r = r := fun r h1 h2 =>
    (hrt_u r r (hne _ h1) (Snap.Same.refl r) h1 h2).symm
  refine ⟨⟨fun i j hij hi hj => ?_, fun i hi => ?_, fun i b hi hu => ?_, fun j hj => ?_, fun i hi => ?_,
    fun i hi => ?_, fun i hi => ?_⟩, fun i hi hf => ?_⟩
  · rw [h.stl_iff, h.neu_iff] at hi hj
    have hp : ∀ i, S.role i = .stl ∨ S.role i = .neu → S'.pos i = S.pos i := fun i hi =>
      hi.elim (fun hi => (h.stl i hi).2) fun hi => (h.neu i hi).2
    rw [hp i hi, hp j hj]
    exact hF.apart i j hij hi hj
  · have hi' : S.role i ≠ .neu := fun e => by
      rw [(h.neu_iff i).2 e] at hi; rcases hi with hi | hi <;> cases hi
    obtain ⟨x, x1, _, _, x4⟩ := h.new_home hB hi'
    exact ⟨x, (h.stl_iff x).2 x1, by rw [x4, (h.stl x x1).2]⟩
  · rw [h.stl_iff] at hi
    by_cases hu' : upPort (S.reg i) b = none
    · cases b with
      | true => rw [(h.up_true hi).1] at hu; exact absurd hu' hu
      | false =>
        by_cases hn : ∃ ld, Keep S D' ld ∧ (D' ld).v = i
        · obtain ⟨ld, hk, rfl⟩ := hn
          exact ⟨_, (h.points_iff hB _ _ _).2 (Or.inr ⟨rfl, ld, hk, rfl, rfl⟩)⟩
        · rw [(h.up_false hi fun ld hk e => hn ⟨ld, hk, e⟩).1] at hu; exact absurd hu' hu
    · obtain ⟨j, hj⟩ := hF.ups i b hi hu'
      exact ⟨j, (h.points_iff hB _ _ _).2 (Or.inl hj)⟩
  · exact h.kids hB ((h.stl_iff j).1 hj)
  · -- the edge count
    have hi' : S.role i ≠ .neu := fun e => hi ((h.neu_iff i).2 e)
    generalize hs : snk (rt i) = s
    have hsP : ¬ P s := by rw [← hs]; exact hM _
    have hsr : S.role s = .stl ∧ (S.reg s).rec0.root = true := by rw [← hs]; exact hsnkr _ (hrt i hi').2
    let Rs : Finset (Fin k) := Finset.univ.filter fun r => S.role r = .stl ∧ (S.reg r).rec0.root = true ∧ snk r = s
    have hsR : s ∈ Rs := Finset.mem_filter.2 ⟨Finset.mem_univ _, hsr.1, hsr.2, hsnk0 s hsP⟩
    have c1 : (S'.settled i).card = ∑ r ∈ Rs, (S.settled r).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := rt) (t := Rs)]
      · refine Finset.sum_congr rfl fun r hr => congrArg Finset.card ?_
        obtain ⟨_, r1, r2, r3⟩ := Finset.mem_filter.1 hr
        ext x
        simp only [Snap.settled, Finset.mem_filter, Snap.mem_team]
        rw [h.stl_iff, hsame i x hi', hs]
        constructor
        · rintro ⟨⟨_, x2⟩, rfl⟩
          exact ⟨(hrt x (hne _ x2)).1.symm, x2⟩
        · rintro ⟨x1, x2⟩
          have e : rt x = r := (hrt_u x r (hne _ x2) x1.symm r1 r2).symm
          exact ⟨⟨⟨hne _ x2, by rw [e, r3]⟩, x2⟩, e⟩
      · intro x hx
        obtain ⟨x1, x2⟩ := Finset.mem_filter.1 hx
        rw [h.stl_iff] at x2
        have x3 := (hsame i x hi').1 (S'.mem_team.1 x1)
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hrt x x3.1).2.1, (hrt x x3.1).2.2, by rw [← x3.2, hs]⟩
    let E0 : Finset (Fin k × Bool) := (S'.edges i).filter fun x => upPort (S.reg x.1) x.2 ≠ none
    let E1 : Finset (Fin k × Bool) := (S'.edges i).filter fun x => ¬ upPort (S.reg x.1) x.2 ≠ none
    have c2 : E0.card + E1.card = (S'.edges i).card := Finset.card_filter_add_card_filter_not _
    have c3 : E0.card = ∑ r ∈ Rs, (S.edges r).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun x => rt x.1) (t := Rs)]
      · refine Finset.sum_congr rfl fun r hr => congrArg Finset.card ?_
        obtain ⟨_, r1, r2, r3⟩ := Finset.mem_filter.1 hr
        ext x
        simp only [E0, Snap.edges, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [h.stl_iff, hsame i x.1 hi', hs]
        constructor
        · rintro ⟨⟨⟨_, x2, _⟩, x3⟩, e⟩
          rw [← e]
          exact ⟨(hrt x.1 (hne _ x2)).1.symm, x2, x3⟩
        · rintro ⟨x1, x2, x3⟩
          have e : rt x.1 = r := (hrt_u x.1 r (hne _ x2) x1.symm r1 r2).symm
          exact ⟨⟨⟨⟨hne _ x2, by rw [e, r3]⟩, x2, by rw [(h.up_old hB x2 x3).1]; exact x3⟩, x3⟩, e⟩
      · intro x hx
        have hx' := (Finset.mem_filter.1 hx).1
        simp only [Snap.edges, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
        have x3 := (hsame i x.1 hi').1 hx'.1
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hrt x.1 x3.1).2.1, (hrt x.1 x3.1).2.2, by rw [← x3.2, hs]⟩
    have c4 : E1.card = (Rs.erase s).card := by
      have hE : ∀ x ∈ E1, x.2 = false ∧ ∃ ld, Keep S D' ld ∧ (D' ld).v = x.1 ∧ rt x.1 = (D' ld).r ∧
          snk (rt x.1) = s := by
        intro x hx
        obtain ⟨x0, x4⟩ := Finset.mem_filter.1 hx
        simp only [Snap.edges, Finset.mem_filter, Finset.mem_univ, true_and] at x0
        obtain ⟨x1, x2, x3⟩ := x0
        rw [h.stl_iff] at x2
        have x4 : upPort (S.reg x.1) x.2 = none := not_not.1 x4
        obtain ⟨u, b⟩ := x
        dsimp only at x1 x2 x3 x4 ⊢
        cases b with
        | true => rw [(h.up_true x2).1] at x3; exact absurd x4 x3
        | false =>
          by_cases hn : ∃ ld, Keep S D' ld ∧ (D' ld).v = u
          · obtain ⟨ld, hk, rfl⟩ := hn
            have hD := hB.data ld hk.1
            refine ⟨rfl, ld, hk, rfl, ?_, by rw [← ((hsame i _ hi').1 x1).2, hs]⟩
            exact (hrt_u _ _ (hne _ x2) (hD.meet.mem.symm.trans hD.same) hD.stl hD.flag).symm
          · rw [(h.up_false x2 fun ld hk e => hn ⟨ld, hk, e⟩).1] at x3; exact absurd x4 x3
      refine Finset.card_bij (fun x _ => rt x.1) (fun x hx => ?_) (fun x hx z hz e => ?_) (fun r hr => ?_)
      · obtain ⟨_, ld, hk, _, e, e'⟩ := hE x hx
        have hD := hB.data ld hk.1
        refine Finset.mem_erase.2 ⟨fun e2 => hsP ⟨ld, hk, by rw [← e, e2]⟩, Finset.mem_filter.2
          ⟨Finset.mem_univ _, ?_, ?_, e'⟩⟩
        · rw [e]; exact hD.stl
        · rw [e]; exact hD.flag
      · obtain ⟨x1, ld, hk, x2, x3, _⟩ := hE x hx
        obtain ⟨z1, ld', hk', z2, z3, _⟩ := hE z hz
        cases hPu ld ld' hk hk' (by rw [← x3, ← z3, e])
        exact Prod.ext (x2.symm.trans z2) (x1.trans z1.symm)
      · obtain ⟨r0, r1⟩ := Finset.mem_erase.1 hr
        obtain ⟨_, r2, r3, r4⟩ := Finset.mem_filter.1 r1
        have hp : P r := by
          by_contra hp
          exact r0 ((hsnk0 r hp).symm.trans r4)
        obtain ⟨ld, hk, rfl⟩ := hp
        have hD := hB.data ld hk.1
        have e : rt (D' ld).v = (D' ld).r :=
          (hrt_u _ _ (hne _ hD.meet.stl) (hD.meet.mem.symm.trans hD.same) hD.stl hD.flag).symm
        have hu := h.up_link hB hk
        refine ⟨((D' ld).v, false), Finset.mem_filter.2 ⟨?_, not_not.2 hu.2.2⟩, e⟩
        simp only [Snap.edges, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(hsame i _ hi').2 ⟨hne _ hD.meet.stl, by rw [hs, e, r4]⟩,
          (h.stl_iff _).2 hD.meet.stl, by rw [hu.1]; simp⟩
    have c5 : ∑ r ∈ Rs, (S.edges r).card + Rs.card = ∑ r ∈ Rs, (S.settled r).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r hr => hF.tree r (hne _ (Finset.mem_filter.1 hr).2.1)
    have c6 := Finset.card_erase_add_one hsR
    omega
  · have hi' : S.role i ≠ .neu := fun e => hi ((h.neu_iff i).2 e)
    have hr := hsnkr _ (hrt i hi').2
    refine ⟨snk (rt i), ⟨hto i hi', (h.stl_iff _).2 hr.1, ?_⟩, ?_⟩
    · rw [h.rec_eq hr.1, h.root _ hr.1]
      exact ⟨hr.2, hM _⟩
    · rintro x ⟨x1, x2, x3⟩
      rw [h.stl_iff] at x2
      rw [h.rec_eq x2, h.root _ x2] at x3
      have x4 := (hsame i x hi').1 x1
      rw [x4.2, hrtr x x2 x3.1, hsnk0 x x3.2]
  · have hi' : S.role i ≠ .neu := fun e => hi ((h.neu_iff i).2 e)
    obtain ⟨j, j1, j2⟩ := hF.label i hi'
    exact ⟨j, h.mono hB j1, by rw [h.lab_eq.2, h.lab_eq.1]; exact j2⟩
  · -- the flag stays only at roots whose tree issued no link; there both pointers are the old ones
    rw [h.stl_iff] at hi
    rw [h.rec_eq hi] at hf ⊢
    obtain ⟨h1, h2⟩ := (h.root i hi).1 hf
    obtain ⟨h3, h4⟩ := hF.top i hi h1
    refine ⟨(h.par i hi).1.trans h3, ?_⟩
    by_cases hn : ∃ ld, Keep S D' ld ∧ (D' ld).v = i
    · obtain ⟨ld, hk, rfl⟩ := hn
      have hD := hB.data ld hk.1
      obtain ⟨z, _, hz⟩ := hF.root ld (by rw [hk.1.1]; decide)
      exact absurd ⟨ld, hk, (hz _ ⟨hD.same, hD.stl, hD.flag⟩).trans (hz _ ⟨hD.meet.mem, hi, h1⟩).symm⟩ h2
    · exact (h.link0 i hi fun ld hk e => hn ⟨ld, hk, e⟩).1.trans h4

end Post

end After

section Main

/-! ## From the end of phase G to the start of the next stage -/

namespace Post
variable {S S' : Snap n D k} {N : ℕ} {D' : Fin k → Dt k} {R : Fin k → NodeRec}

/-- The door of a tree that met another one is the door of the data. -/
theorem meet_unique (hB : Base S N D') {ld v y : Fin k} {p : ℕ} (hM : MeetAt S N ld v p y) :
    v = (D' ld).v ∧ p = (D' ld).p ∧ y = (D' ld).y := by
  have hD := (hB.data ld ⟨hM.active.lead, hM.ev⟩).meet
  have h1 := hD.uniq v p hM.mem hM.stl hM.door
  subst h1
  have h2 : p = (D' ld).p := Option.some.inj (hM.door.symm.trans hD.door)
  refine ⟨rfl, h2, stl_inj hB.forest hM.other hD.other (Option.some.inj (hM.hop.symm.trans ?_))⟩
  rw [h2]; exact hD.hop

/-- **What `Linked` asks**, from the state after phase L. -/
theorem linked (h : Post S S' N D' R) (hB : Base S N D') : Linked S S' N := by
  refine ⟨h.forest hB, fun i => ?_, fun i hi => ?_, fun i j => h.mono hB, fun ld v p y hM hn => ?_⟩
  · rcases role_cases S i with h1 | h1 | h1 | h1
    · refine Or.inl ?_
      rw [(h.neu i h1).1]
      rcases hB.regs i with g | ⟨_, _, g, _⟩ | ⟨_, g⟩ | ⟨_, _, _, _, g⟩
      · exact g
      all_goals (unfold Snap.role at h1; rw [g] at h1; cases h1)
    · refine Or.inr (Or.inr ⟨(S.reg i).lab, ?_⟩)
      rw [(h.free i h1).1]; rfl
    · refine Or.inr (Or.inl ⟨(S.reg i).lab, R i, ?_, h.clean i⟩)
      rw [(h.stl i h1).1]; rfl
    · refine Or.inr (Or.inr ⟨(S.reg i).lab, ?_⟩)
      rw [(h.lead i h1).1]; rfl
  · rw [h.role_eq] at hi
    rcases role_cases S i with h1 | h1 | h1 | h1
    · rw [h1] at hi; cases hi
    · exact Or.inl h1
    · rw [h1] at hi; cases hi
    · exact Or.inr h1
  · obtain ⟨rfl, rfl, rfl⟩ := meet_unique hB hM
    have hk : Keep S D' ld := by
      refine ⟨⟨hM.active.lead, hM.ev⟩, fun ⟨h1, h2⟩ => hn ⟨h1, ?_⟩⟩
      obtain ⟨_, ⟨w, w1, w2, rfl⟩, w3⟩ := (ltO_mi _ _).1 h2
      exact ⟨w, _, _, _, (hB.data w w1).meet, w2, w3⟩
    exact (h.mono hB hM.mem).trans (h.keep_same hB hk)

end Post

/-- **Phase L from any snapshot.**  Hypotheses on the snapshot `S`: the pointer invariant, registers at
rest, distinct identifiers, and every leader with the event `meet` has met a foreign tree. -/
theorem phaseL {S : Snap n D k} {N : ℕ} (hF : S.Forest) (hP : ∀ i, PhaseReg N (L0 N) (S.reg i))
    (hid : ∀ i j, (S.reg i).id = (S.reg j).id → i = j)
    (hmet : ∀ ld, S.role ld = .lead → (S.reg ld).ev = .meet → ∃ v p y, MeetAt S N ld v p y)
    {sn : ℕ → Snap n D k} (h0 : sn 0 = S)
    (hsn : ∀ t < 8 * eL N, Round (sn t) (sn (t + 1))) :
    Linked S (sn (8 * eL N)) N := by
  classical
  have hex : ∀ ld, ∃ d : Dt k, Meets S ld → DtOk S N ld d := by
    intro ld
    by_cases hM : Meets S ld
    · obtain ⟨v, p, y, h⟩ := hmet ld hM.1 hM.2
      obtain ⟨d, hd⟩ := exists_dt hF h
      exact ⟨d, fun _ => hd⟩
    · exact ⟨⟨ld, ld, ld, 0, .nil⟩, fun h => absurd h hM⟩
  choose D' hD using hex
  have hB : Base S N D' := ⟨hF, hP, hid, hD⟩
  obtain ⟨rec, Y₀, Y, Q, h⟩ := inv_all hB h0 hsn (eL N) le_rfl
  exact (post_of_inv hB h).linked hB

/-- The rounds of phase L of stage number `s`. -/
theorem start_succ (s : ℕ) : start (s + 1) = slotT s (growSlots s) + 8 * eL (2 ^ s) := by
  have h := (L0_lt (2 ^ s)).2.2
  have h1 : L0 (2 ^ s) = G0 (2 ^ s) + 8 * (300 * 2 ^ s + 40) := rfl
  have h2 : eL (2 ^ s) = 18 * 2 ^ s + 24 := rfl
  change start s + SyncLinearDesign.LE (2 ^ s) = start s + G0 (2 ^ s) + 8 * (300 * 2 ^ s + 40) + _
  omega

/-- **Phase L of a run**: from `Grown` at the end of phase G of a synchronous run, stage number `s + 1`
starts with `Linked`.  The snapshot `S₀` with which `Grown` compares is arbitrary. -/
theorem link_of_grown (R : Run n D k) (hs : Sync R) (s : ℕ) {S₀ : Snap n D k}
    (hG : Grown S₀ (snap R (slotT s (growSlots s))) (2 ^ s)) :
    Linked (snap R (slotT s (growSlots s))) (snap R (start (s + 1))) (2 ^ s) := by
  rw [start_succ]
  refine phaseL (sn := fun t => snap R (slotT s (growSlots s) + t)) hG.forest hG.regs
    (fun i j h => ?_) hG.met rfl fun t _ => snap_round R hs _
  have h1 : ∀ t i, (view (R.lt t i)).id = R.lab i := fun t i => by
    rw [view_id, R.label_eq]; rfl
  exact R.hlab ((h1 _ i).symm.trans (Eq.trans h (h1 _ j)))

/-- **Obligation 7**, `LinkOk` as it is stated.  Its hypothesis on the sizes is not used. -/
theorem linkOk : LinkOk := fun _ _ _ R hs s hG _ => link_of_grown R hs s hG

end Main

section Fail

/-! ## Without the clause on the roots phase L can fail -/

section Counter

/-- The ring with 4 nodes; port `0` leads to `v - 1`, port `1` to `v + 1`. -/
def ring : PortGraph (Fin 4) 2 where
  degree _ := 2
  degree_le _ := le_rfl
  nbr v p := if p = 0 then v + 3 else v + 1
  nbr_inj v p q _ _ h := by revert v p q; decide
  rev _ p := 1 - p
  rev_valid _ p _ := (1 - p).2
  rev_spec v p _ := by revert v p; decide

/-- A configuration as a list: node and register of each of the 5 robots. -/
def ofCfg (c : Cfg) : Snap 4 2 5 where
  G := ring
  pos i := Fin.ofNat 4 (c.getD i (0, {})).1
  reg i := (c.getD i (0, {})).2

/-- The registers of the robots that are with `i`. -/
def coCfg (c : Cfg) (i : Fin 5) : List Reg :=
  ((List.finRange 5).filter fun j => decide (j ≠ i ∧ (ofCfg c).pos j = (ofCfg c).pos i)).map (ofCfg c).reg

/-- One synchronous round. -/
def stepCfg (c : Cfg) : Cfg := (List.finRange 5).map fun i =>
  ((goTo (ofCfg c) ((ofCfg c).pos i) (outOf (ofCfg c) i (coCfg c i)).2).val,
    { (outOf (ofCfg c) i (coCfg c i)).1 with id := ((ofCfg c).reg i).id })

theorem stepCfg_get (c : Cfg) (i : Fin 5) : (stepCfg c).getD i (0, {}) =
    ((goTo (ofCfg c) ((ofCfg c).pos i) (outOf (ofCfg c) i (coCfg c i)).2).val,
      { (outOf (ofCfg c) i (coCfg c i)).1 with id := ((ofCfg c).reg i).id }) := by
  simp [stepCfg, List.getD_eq_getElem?_getD]

theorem round_cfg (c : Cfg) : Round (ofCfg c) (ofCfg (stepCfg c)) := by
  refine ⟨rfl, fun i => ⟨coCfg c i, ?_, ?_, ?_⟩⟩
  · refine List.Perm.map _ ((List.perm_ext_iff_of_nodup ((List.nodup_finRange 5).filter _)
      (Finset.nodup_toList _)).2 fun j => ?_)
    simp
  · change ((stepCfg c).getD i (0, {})).2 = _
    rw [stepCfg_get]
  · change Fin.ofNat 4 ((stepCfg c).getD i (0, {})).1 = _
    rw [stepCfg_get]
    exact Fin.ofNat_val_eq_self _

/-- `m` rounds; the clocks are compared in each round, so that the evaluation keeps step. -/
def runCfg : ℕ → Cfg → Cfg
  | 0, c => c
  | m + 1, c => if (stepCfg c).all fun x => decide (x.1 < 4) && decide (x.2.T < 100000) then
      runCfg m (stepCfg c) else []

theorem runCfg_eq (m : ℕ) : ∀ c, runCfg m c ≠ [] → runCfg m c = stepCfg^[m] c := by
  induction m with
  | zero => exact fun _ _ => rfl
  | succ m ih =>
    intro c h
    unfold runCfg at h ⊢
    split at h
    · rename_i h1
      rw [ite_eq_left h1, ih _ h, Function.iterate_succ_apply]
    · exact absurd rfl h

/-- Two trees on the ring, `N = 2`, at the end of phase G.  Robots `0` and `1` are settled on the nodes
`0` and `1` and form the first tree, with the leader `4` on node `0`; robots `2` and `3` form the
second tree.  The root flag of the first tree is at robot `0`, which has a parent pointer to robot
`1`; the door is at robot `1` and leads to robot `2`. -/
def lowCfg : Cfg :=
  [(0, stlReg 0 0 2 (L0 2) { root := true, par := some 1 }),
   (1, stlReg 1 0 2 (L0 2) { kid := some 0, door := some 1 }),
   (2, stlReg 2 2 2 (L0 2) { root := true, kid := some 1 }),
   (3, stlReg 3 2 2 (L0 2) { par := some 0 }),
   (0, leadReg 4 0 2 (L0 2) 3 2 .meet)]

/-- The tree of a robot. -/
def side (i : Fin 5) : Bool := i == 2 || i == 3

/-- `Joined` as a computation. -/
def joinB (S : Snap 4 2 5) (i j : Fin 5) : Bool :=
  S.role j == .stl &&
    ((S.role i == .stl && ((upPort (S.reg i) true).bind (S.hop (S.pos i)) == some (S.pos j) ||
        (upPort (S.reg i) false).bind (S.hop (S.pos i)) == some (S.pos j))) ||
      ((S.role i == .free || S.role i == .lead) && S.pos i == S.pos j))

theorem joinB_of {S : Snap 4 2 5} {i j : Fin 5} (h : S.Joined i j) : joinB S i j = true := by
  rcases h with ⟨b, h1, h2, p, h3, h4⟩ | ⟨h1, h2, h3⟩
  · cases b <;> simp [joinB, h1, h2, h3, h4]
  · rcases h1 with h1 | h1 <;> simp [joinB, h1, h2, h3]

theorem side_of {S : Snap 4 2 5} (h : ∀ i j, joinB S i j = true → side i = side j) {i j : Fin 5}
    (hs : S.Same i j) : side i = side j := by
  induction hs with
  | rel a b hab => exact h a b (joinB_of hab)
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

theorem lowCfg_run : (runCfg (8 * eL 2) lowCfg ≠ []) ∧
    ∀ i j, joinB (ofCfg (runCfg (8 * eL 2) lowCfg)) i j = true → side i = side j := by
  decide +kernel

theorem low_points (i : Fin 5) (b : Bool) (j : Fin 5) : (ofCfg lowCfg).Points i b j ↔
    b = true ∧ ((i = 0 ∧ j = 1) ∨ (i = 3 ∧ j = 2)) := by
  have h : (ofCfg lowCfg).Points i b j ↔ ((ofCfg lowCfg).role i = .stl ∧ (ofCfg lowCfg).role j = .stl ∧
      (upPort ((ofCfg lowCfg).reg i) b).bind ((ofCfg lowCfg).hop ((ofCfg lowCfg).pos i)) =
        some ((ofCfg lowCfg).pos j)) :=
    and_congr_right fun _ => and_congr_right fun _ => Option.bind_eq_some_iff.symm
  rw [h]
  clear h
  revert i b j
  decide +kernel

theorem low_same (i j : Fin 5) : (ofCfg lowCfg).Same i j ↔ side i = side j := by
  refine ⟨side_of (by decide +kernel), fun h => ?_⟩
  have h1 : (ofCfg lowCfg).Same 0 1 := .rel _ _ (Or.inl ⟨true, (low_points 0 true 1).2 (by decide)⟩)
  have h2 : (ofCfg lowCfg).Same 3 2 := .rel _ _ (Or.inl ⟨true, (low_points 3 true 2).2 (by decide)⟩)
  have h3 : (ofCfg lowCfg).Same 4 0 := .rel _ _ (Or.inr ⟨Or.inr rfl, rfl, rfl⟩)
  have h4 : ∀ i, (ofCfg lowCfg).Same i (if side i then 2 else 0) := by
    intro i
    fin_cases i
    exacts [Snap.Same.refl _, h1.symm, Snap.Same.refl _, h2, h3]
  have h5 := h4 j
  rw [← h] at h5
  exact (h4 i).trans h5.symm

theorem low_team (i : Fin 5) : (ofCfg lowCfg).team i = Finset.univ.filter fun j => side i = side j := by
  ext j; rw [Snap.mem_team, low_same]; simp

theorem low_forest : (ofCfg lowCfg).ForestButTop := by
  classical
  refine ⟨by decide +kernel, by decide +kernel, fun i b hi hu => ?_, fun j hj => ?_, fun i _ => ?_,
    fun i _ => ?_, fun i _ => ?_⟩
  · have h : ∀ i b, upPort ((ofCfg lowCfg).reg i) b ≠ none →
        ∃ j, b = true ∧ ((i = 0 ∧ j = 1) ∨ (i = 3 ∧ j = (2 : Fin 5))) := by decide +kernel
    obtain ⟨j, hj⟩ := h i b hu
    exact ⟨j, (low_points i b j).2 hj⟩
  · refine ⟨if j = 1 then [(0, true)] else if j = 2 then [(3, true)] else [], ?_, fun x => ?_, ?_⟩
    · split_ifs <;> simp
    · obtain ⟨x, b⟩ := x
      rw [low_points]
      revert x b j
      decide +kernel
    · fin_cases j
      · exact (rfl : _ = _)
      · exact ⟨by decide +kernel, rfl⟩
      · exact ⟨by decide +kernel, rfl⟩
      · exact (rfl : _ = _)
      · cases hj
  · have h1 : (ofCfg lowCfg).edges i = Finset.univ.filter fun x : Fin 5 × Bool =>
        side i = side x.1 ∧ (ofCfg lowCfg).role x.1 = .stl ∧ upPort ((ofCfg lowCfg).reg x.1) x.2 ≠ none := by
      ext x; simp only [Snap.edges, Finset.mem_filter, Finset.mem_univ, true_and, low_same]
    rw [h1, Snap.settled, low_team, Finset.filter_filter]
    clear h1
    revert i
    decide +kernel
  · refine ⟨if side i then 2 else 0, ⟨(low_same _ _).2 ?_, ?_, ?_⟩, ?_⟩
    · revert i; decide
    · revert i; decide +kernel
    · revert i; decide +kernel
    · rintro y ⟨h1, _, h2⟩
      rw [low_same] at h1
      revert i y
      decide +kernel
  · refine ⟨if side i then 2 else 0, (low_same _ _).2 ?_, ?_⟩
    · revert i; decide
    · revert i; decide +kernel

theorem low_meet : MeetAt (ofCfg lowCfg) 2 4 1 1 2 := by
  refine ⟨⟨rfl, ?_, ?_, ?_, ⟨0, ?_, rfl, rfl, ?_⟩, ?_⟩, rfl, ?_, rfl, rfl, by decide +kernel, rfl, ?_, ?_⟩
  all_goals simp only [low_same, low_team]
  case refine_9 =>
    have h : ∀ j, side 4 = side j → ((ofCfg lowCfg).reg j).rec0.door ≠ none → j = 1 := by decide +kernel
    exact fun j q h1 _ h2 => h j h1 (by rw [h2]; simp)
  all_goals decide +kernel

/-- `lowCfg`, compared with itself, satisfies every clause of `Grown` but `Forest.top`: in this order
`ForestButTop`, `regs`, `mono`, `old`, `stopped`, `met`. -/
theorem low_grown :
    ((ofCfg lowCfg).ForestButTop ∧ (∀ i, PhaseReg 2 (L0 2) ((ofCfg lowCfg).reg i)) ∧
      (∀ i j, (ofCfg lowCfg).Same i j → (ofCfg lowCfg).Same i j) ∧
      (∀ i, (ofCfg lowCfg).role i ≠ .neu → ∃ j, (ofCfg lowCfg).role j ≠ .neu ∧ (ofCfg lowCfg).Same i j) ∧
      (∀ i, (ofCfg lowCfg).role i = .free ∨ (ofCfg lowCfg).role i = .lead →
        2 * 2 ≤ ((ofCfg lowCfg).team i).card ∨ ∃ ld v p y, (ofCfg lowCfg).Same i ld ∧ MeetAt (ofCfg lowCfg) 2 ld v p y) ∧
      ∀ ld, (ofCfg lowCfg).role ld = .lead → ((ofCfg lowCfg).reg ld).ev = .meet → ∃ v p y, MeetAt (ofCfg lowCfg) 2 ld v p y) := by
  refine ⟨low_forest, fun i => ?_, fun _ _ h => h, fun i hi => ⟨i, hi, Snap.Same.refl i⟩, fun i hi => ?_,
    fun ld h1 _ => ?_⟩
  · fin_cases i
    · exact Or.inr (Or.inl ⟨0, _, rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨0, _, rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨2, _, rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨2, _, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨0, 3, 2, .meet, rfl⟩))
  · have h : ∀ i, (ofCfg lowCfg).role i = .free ∨ (ofCfg lowCfg).role i = .lead → i = 4 := by decide +kernel
    cases h i hi
    exact Or.inr ⟨4, 1, 1, 2, Snap.Same.refl _, low_meet⟩
  · have h : ∀ i, (ofCfg lowCfg).role i = .lead → i = 4 := by decide +kernel
    cases h ld h1
    exact ⟨1, 1, 2, low_meet⟩

/-- **`Grown` without the clause on the roots does not give `Linked`**: the snapshot `lowCfg` satisfies the
other clauses of `Grown` (first conjunct: `ForestButTop`, `regs`, `mono`, `old`, `stopped`, `met`) and the
size bound of `LinkOk`, but its flagged root has a parent pointer.  The rounds of phase L lead to a snapshot
in which the two trees are still apart, although no link was dropped.  What fails is the clause `keep` of
`Linked`, so the failure does not come from the clause on the roots in `Linked` itself.  The snapshot is
not claimed to occur in a run of the engine. -/
theorem linked_fails_without_top : ∃ sn : ℕ → Snap 4 2 5,
    ((sn 0).ForestButTop ∧ (∀ i, PhaseReg 2 (L0 2) ((sn 0).reg i)) ∧
      (∀ i j, (sn 0).Same i j → (sn 0).Same i j) ∧
      (∀ i, (sn 0).role i ≠ .neu → ∃ j, (sn 0).role j ≠ .neu ∧ (sn 0).Same i j) ∧
      (∀ i, (sn 0).role i = .free ∨ (sn 0).role i = .lead →
        2 * 2 ≤ ((sn 0).team i).card ∨ ∃ ld v p y, (sn 0).Same i ld ∧ MeetAt (sn 0) 2 ld v p y) ∧
      ∀ ld, (sn 0).role ld = .lead → ((sn 0).reg ld).ev = .meet → ∃ v p y, MeetAt (sn 0) 2 ld v p y) ∧
    (∀ i, (sn 0).role i ≠ .neu → 2 ≤ ((sn 0).team i).card) ∧
    (∀ i j, ((sn 0).reg i).id = ((sn 0).reg j).id → i = j) ∧ ¬ (sn 0).RootTop ∧
    (∀ t, Round (sn t) (sn (t + 1))) ∧
    ∃ ld v p y, MeetAt (sn 0) 2 ld v p y ∧ ¬ Drops (sn 0) 2 ld y ∧ ¬ (sn (8 * eL 2)).Same ld y := by
  refine ⟨fun t => ofCfg (stepCfg^[t] lowCfg), low_grown, fun i _ => ?_, by decide +kernel, fun h => ?_,
    fun t => ?_, 4, 1, 1, 2, low_meet, fun h => absurd h.1 (by decide +kernel), fun h1 => ?_⟩
  · change 2 ≤ ((ofCfg lowCfg).team i).card
    rw [low_team]
    revert i; decide
  · have h1 := (h 0 rfl rfl).1
    cases h1
  · change Round _ (ofCfg (stepCfg^[t + 1] lowCfg))
    rw [Function.iterate_succ_apply']
    exact round_cfg _
  · change (ofCfg (stepCfg^[8 * eL 2] lowCfg)).Same 4 2 at h1
    rw [← runCfg_eq _ _ lowCfg_run.1] at h1
    exact absurd (side_of lowCfg_run.2 h1) (by decide)

end Counter

end Fail

end MobilityMatters.Survey.Dispersion.SyncLinearLink
