module

public import MobilityMatters.Formalization.Bound.GrayHoleExploration.GraphBlackHole
public import MobilityMatters.Survey.GrayHoleExploration.TreeWalk
public import Mathlib.Logic.Equiv.List

@[expose] public section

/-!
# `d + 2` agents explore every graph with a black hole (hub task #6276)

For every `d`, one protocol of `d + 2` agents explores the component of the home perpetually in every
graph of maximum degree at most `d` with a black hole.  The agents start at the home, talk only when they
meet, and do not know the size.

## Table: source → Lean name → status

| Source | Lean name | Status |
|---|---|---|
| [Bhattacharya2025Perpetual] Remark 67 p. 58 (a sketch): `Δ + 2` agents, black hole | `graph_black_hole_upper` | PROVED (the row) |
| the protocol | `act`, `next`, `proto` | DEFINED |
| the check whether two paths end at the same node | `look_bit` | PROVED |
| one agent at most is lost on each edge of the hole (Remark 67: "at most ∆ agents are destroyed") | `records_le` | PROVED |
| one trip of the team | `trip` | PROVED |
| every node of the component is visited infinitely often | `visits` | PROVED |
| necessity of `Δ + 1` agents (Theorem 66 p. 57) | — | not in this file (hub task #6273) |

## The protocol

All live agents hold the same knowledge: the phase `m`, the set `S` of paths (lists of ports from the
home) known to be safe, and the list `K` of records.  A record is a path and a port whose edge destroyed an
agent.  Agent `|K|` is the explorer.  The phase `m` has a candidate, a path `τ` and a port `p`; every pair
is the candidate of infinitely many phases.  If `τ` is in `S`, the phase is a sequence of trips.  In a trip
the explorer walks one path and all other agents walk another; at a common clock they look who is at their
node; then they go back through their ports of arrival and meet at the home.

1. For each record `(σ, q)` the explorer walks `τ` and the others walk `σ`.  They meet if and only if the
   two paths have the same end.  If they meet and `q = p`, the edge is known and the phase ends.
2. Otherwise the explorer walks `τ` and then `p`, and the others stay at the home.  If it comes back, the
   longer path is safe; if not, `(τ, p)` is a new record.

The records are distinct edges of the hole, so at most `d` agents are lost and two are always left.

## Declared deviations

* The source sketches a change of its map construction, with a marker that stays at the home and an explorer
  that waits at a new node.  Here no map is built: nodes are compared only with the ends of the records, and
  every trip starts and ends at the home.  The row asks for the number of agents only.
* The sketch does not say how a node is recognised when one agent besides the marker is left and the map is
  not complete.  Here the last two agents compare nodes by meeting, and neither has to stay at the home.
* The memory and the time are not bounded; the source and the row give no bound.

[Bhattacharya2025Perpetual]: Bhattacharya et al., Perpetual exploration in anonymous synchronous networks
with a Byzantine black hole.
-/

namespace MobilityMatters.Survey.GrayHoleExploration.Rows.GraphBlackHoleUpper

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GrayHole
open MobilityMatters.Survey.GrayHoleExploration.Models
open MobilityMatters.Survey.GrayHoleExploration.TreeWalk

/-! ## The common knowledge -/

/-- The common knowledge: phase, safe paths, records, number of records compared in this phase. -/
structure Com where
  m : ℕ
  S : List (List ℕ)
  K : List (List ℕ × ℕ)
  r : ℕ

/-- The candidate of a phase: a path and a port. -/
def cand (m : ℕ) : List ℕ × ℕ := (Encodable.decode (Nat.unpair m).2).getD ([], 0)

/-- Every candidate occurs at a phase at least `M`. For any lower bound `M : ℕ` and any
candidate `e : List ℕ × ℕ` (a path and a port), there is a phase `m` with `M ≤ m` and
`cand m = e`. -/
theorem cand_io (M : ℕ) (e : List ℕ × ℕ) : ∃ m, M ≤ m ∧ cand m = e :=
  ⟨Nat.pair M (Encodable.encode e), Nat.left_le_pair _ _, by
    unfold cand; rw [Nat.unpair_pair]; simp only [Encodable.encodek]; rfl⟩

/-- The path of the explorer in the next trip. -/
def pathA (x : Com) : List ℕ :=
  if (cand x.m).1 ∈ x.S then
    match x.K[x.r]? with
    | some _ => (cand x.m).1
    | none => (cand x.m).1 ++ [(cand x.m).2]
  else []

/-- The path of the other agents in the next trip. -/
def pathB (x : Com) : List ℕ :=
  if (cand x.m).1 ∈ x.S then
    match x.K[x.r]? with
    | some e => e.1
    | none => []
  else []

/-- The path of agent `i`. -/
def path (x : Com) (i : ℕ) : List ℕ := if i = x.K.length then pathA x else pathB x

/-- The clock at which the agents look. -/
def len (x : Com) : ℕ := (pathA x).length + (pathB x).length

/-- The path of any agent fits in the looking clock. For knowledge `x : Com` and any agent
`i : ℕ`, the length of `path x i` is at most `len x`, the sum of the lengths of `pathA x`
and `pathB x`. -/
theorem path_le (x : Com) (i : ℕ) : (path x i).length ≤ len x := by
  unfold path len; split <;> omega

/-- The knowledge after a trip: `a`, the explorer came back; `b`, it met the others. -/
def next (x : Com) (a b : Bool) : Com :=
  if (cand x.m).1 ∈ x.S then
    match x.K[x.r]? with
    | some e => if b = true ∧ e.2 = (cand x.m).2 then ⟨x.m + 1, x.S, x.K, 0⟩ else ⟨x.m, x.S, x.K, x.r + 1⟩
    | none =>
      if a = true then ⟨x.m + 1, ((cand x.m).1 ++ [(cand x.m).2]) :: x.S, x.K, 0⟩
      else ⟨x.m + 1, x.S, x.K ++ [cand x.m], 0⟩
  else ⟨x.m + 1, x.S, x.K, 0⟩

/-! ## The protocol -/

/-- The state of an agent: identifier, common knowledge, clock of the trip, whether the last step used a
port, the way back, whether it saw the explorer with another agent. -/
structure Q where
  id : ℕ
  x : Com
  c : ℕ
  mv : Bool
  back : List (Option ℕ)
  bit : Bool

instance : Encodable Com :=
  Encodable.ofEquiv (ℕ × List (List ℕ) × List (List ℕ × ℕ) × ℕ)
    ⟨fun x => (x.m, x.S, x.K, x.r), fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩, fun _ => rfl, fun _ => rfl⟩

instance : Encodable Q :=
  Encodable.ofEquiv (ℕ × Com × ℕ × Bool × List (Option ℕ) × Bool)
    ⟨fun q => (q.id, q.x, q.c, q.mv, q.back, q.bit),
      fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩, fun _ => rfl, fun _ => rfl⟩

/-- The state at the start of a trip. -/
def start (i : ℕ) (x : Com) : Q := ⟨i, x, 0, false, [], false⟩

/-- The knowledge at the start. -/
def x0 : Com := ⟨0, [[]], [], 0⟩

/-- The number of a state. -/
def enc (q : Q) : ℕ := Encodable.encode q

/-- The state of a number. -/
def dec (s : ℕ) : Q := (Encodable.decode s).getD (start 0 x0)

/-- Decoding an encoding recovers the state. For every `q : Q`, `dec (enc q) = q`, where
`enc` is `Encodable.encode` and `dec` decodes with `start 0 x0` as the fallback for
numbers that do not encode a state. -/
theorem dec_enc (q : Q) : dec (enc q) = q := by simp [dec, enc]

/-- The explorer `a` and another agent are at the node of agent `i`. -/
def sees (a i : ℕ) (v : View) : Bool :=
  if i = a then !v.mates.isEmpty else v.mates.any fun m => decide (m.1 = a)

/-- The explorer `a` is at the node of agent `i`. -/
def here (a i : ℕ) (v : View) : Bool := decide (i = a) || v.mates.any fun m => decide (m.1 = a)

/-- The rule: the next state and the move. -/
def act (q : Q) (v : View) : Q × Option ℕ :=
  if q.c < len q.x then
    (⟨q.id, q.x, q.c + 1, ((path q.x q.id)[q.c]?).any fun p => decide (p < v.deg),
      (if q.mv = true then v.entry else none) :: q.back, false⟩, (path q.x q.id)[q.c]?)
  else if q.c = len q.x then
    (⟨q.id, q.x, q.c + 1, false, q.back, sees q.x.K.length q.id v⟩,
      if q.mv = true then v.entry else none)
  else if q.c < 2 * len q.x + 1 then
    (⟨q.id, q.x, q.c + 1, false, q.back.tail, q.bit⟩, q.back.headD none)
  else (start q.id (next q.x (here q.x.K.length q.id v) q.bit), none)

/-- **The protocol.** -/
def proto : Proto where
  init i := enc (start i x0)
  say _ := 0
  act s v := (enc (act (dec s) v).1, ⟨(act (dec s) v).2, none, .keep⟩)

/-! ## Walks -/

section Walks

variable {n D : ℕ} (G : PortGraph (Fin n) D)

/-- One step, or none. -/
def step (v : Fin n) (o : Option ℕ) : Fin n := (moveTo G v none o).1

/-- The end of the path `l` from `v`. -/
def go (v : Fin n) (l : List ℕ) : Fin n := l.foldl (nb G) v

variable {G}

/-- The first component of `moveTo` is `step`, whatever the entry port. For a node
`v : Fin n` and entry and move ports `e o : Option ℕ`, `(moveTo G v e o).1 = step G v o`. -/
theorem moveTo_fst (v : Fin n) (e o : Option ℕ) : (moveTo G v e o).1 = step G v o := by
  cases o with
  | none => rfl
  | some p => simp only [step, moveTo]; split <;> rfl

/-- An invalid port leaves the node unchanged. If `p : ℕ` is not below `G.degree v`, then
`nb G v p = v`. -/
theorem nb_invalid {v : Fin n} {p : ℕ} (h : ¬ p < G.degree v) : nb G v p = v := by
  simp [nb, moveTo, h]

/-- Appending a port extends the end by one neighbour step. The end of `l ++ [p]` from `v`
is `nb G (go G v l) p`. -/
theorem go_snoc (v : Fin n) (l : List ℕ) (p : ℕ) : go G v (l ++ [p]) = nb G (go G v l) p := by
  simp [go]

/-- One more prefix step is the step from the previous prefix end. The end of
`l.take (c + 1)` from `v` is `step G (go G v (l.take c)) l[c]?`; when `c` is past the
end of `l`, `l[c]?` is `none`. -/
theorem go_take (v : Fin n) (l : List ℕ) (c : ℕ) :
    go G v (l.take (c + 1)) = step G (go G v (l.take c)) l[c]? := by
  rw [List.take_add_one]
  cases l[c]? with
  | none => simp [step, moveTo]
  | some p => rw [Option.toList_some, go_snoc]; rfl

/-- The path never enters the hole. -/
def Safe (G : PortGraph (Fin n) D) (g h : Fin n) (l : List ℕ) : Prop := ∀ c, go G h (l.take c) ≠ g

/-- A safe path ends away from the hole. If `hs : Safe G g h l`, meaning every prefix of
`l` from `h` avoids `g`, then the end of the whole path satisfies `go G h l ≠ g`. -/
theorem Safe.fin {g h : Fin n} {l : List ℕ} (hs : Safe G g h l) : go G h l ≠ g := by
  have := hs l.length; rwa [List.take_length] at this

/-- Taking a prefix of a path with one port appended. `(l ++ [p]).take c` is either
`l.take c` or the whole list `l ++ [p]`. -/
theorem take_snoc (l : List ℕ) (p c : ℕ) :
    (l ++ [p]).take c = l.take c ∨ (l ++ [p]).take c = l ++ [p] := by
  by_cases h : c ≤ l.length
  · left; rw [List.take_append_of_le_length h]
  · right; rw [List.take_of_length_le]; simp; omega

/-- Appending a step that avoids the hole preserves safety. If `hs : Safe G g h l` and
`hp : nb G (go G h l) p ≠ g`, then `Safe G g h (l ++ [p])`. -/
theorem safe_snoc {g h : Fin n} {l : List ℕ} {p : ℕ} (hs : Safe G g h l)
    (hp : nb G (go G h l) p ≠ g) : Safe G g h (l ++ [p]) := by
  intro c
  rcases take_snoc l p c with e | e <;> rw [e]
  · exact hs c
  · rwa [go_snoc]

/-- Safety of an extended path restricts to the prefix and its last step. If
`hs : Safe G g h (l ++ [p])`, then `Safe G g h l` and `nb G (go G h l) p ≠ g`. -/
theorem safe_of_snoc {g h : Fin n} {l : List ℕ} {p : ℕ} (hs : Safe G g h (l ++ [p])) :
    Safe G g h l ∧ nb G (go G h l) p ≠ g := by
  refine ⟨fun c => ?_, by have := hs.fin; rwa [go_snoc] at this⟩
  by_cases hc : c ≤ l.length
  · have := hs c; rwa [List.take_append_of_le_length hc] at this
  · have := hs l.length
    rw [List.take_append_of_le_length le_rfl] at this
    rwa [List.take_of_length_le (by omega), ← List.take_length (l := l)]

/-- Every node of the component of the home is the end of a safe path. -/
theorem reach_path {g h v : Fin n} (hg : h ≠ g) (hr : Reach G g h v) :
    ∃ l, Safe G g h l ∧ go G h l = v := by
  induction hr with
  | refl => exact ⟨[], fun c => by simpa [go] using hg, rfl⟩
  | tail _ hs ih =>
    obtain ⟨l, hl, e⟩ := ih
    obtain ⟨p, -, hp⟩ := adj_iff.1 hs.2.2
    refine ⟨l ++ [p], safe_snoc hl ?_, ?_⟩
    · rw [e, hp]; exact hs.2.1
    · rw [go_snoc, e, hp]

/-- The way back `s` from `v` avoids the hole and ends at the home. -/
def Good (G : PortGraph (Fin n) D) (g h : Fin n) : Fin n → List (Option ℕ) → Prop
  | v, [] => v ≠ g ∧ v = h
  | v, o :: s => v ≠ g ∧ Good G g h (step G v o) s

/-- The current node of a way back is not the hole. If `hs : Good G g h v s`, meaning
following `s` from `v` avoids `g` and ends at `h`, then `v ≠ g`. -/
theorem Good.ne {g h v : Fin n} {s : List (Option ℕ)} (hs : Good G g h v s) : v ≠ g := by
  cases s <;> exact hs.1

/-- A step out keeps the way back. -/
theorem good_step {g h v : Fin n} {s : List (Option ℕ)} (hs : Good G g h v s) (e o : Option ℕ)
    (hn : step G v o ≠ g) :
    Good G g h (step G v o)
      ((if (o.any fun p => decide (p < G.degree v)) = true then (moveTo G v e o).2 else none) :: s) := by
  refine ⟨hn, ?_⟩
  cases o with
  | none => exact hs
  | some p =>
    by_cases hp : p < G.degree v
    · have h1 : step G v (some p) = nb G v p := rfl
      have h2 : step G (nb G v p) (some (rv G v p)) = v := nb_rv hp
      simpa [hp, moveTo_eq e hp, h1, h2] using hs
    · have h1 : step G v (some p) = v := nb_invalid hp
      simpa [hp, h1, step, moveTo] using hs

end Walks

/-! ## The knowledge is correct -/

section Knowledge

variable {n D : ℕ} {G : PortGraph (Fin n) D} {g h : Fin n}

/-- The edge of a record. -/
def edge (G : PortGraph (Fin n) D) (h : Fin n) (e : List ℕ × ℕ) : Fin n × ℕ := (go G h e.1, e.2)

/-- The knowledge is correct. -/
structure Inv (G : PortGraph (Fin n) D) (g h : Fin n) (x : Com) : Prop where
  nil : [] ∈ x.S
  safe : ∀ l ∈ x.S, Safe G g h l
  rec_mem : ∀ e ∈ x.K, e.1 ∈ x.S
  rec_hole : ∀ e ∈ x.K, nb G (go G h e.1) e.2 = g
  nodup : (x.K.map (edge G h)).Nodup
  tested : ∀ j e, j < x.r → x.K[j]? = some e → edge G h e ≠ edge G h (cand x.m)

/-- The knowledge after one trip. -/
def adv (G : PortGraph (Fin n) D) (g h : Fin n) (x : Com) : Com :=
  next x (decide (go G h (pathA x) ≠ g)) (decide (go G h (pathA x) = go G h (pathB x)))

/-- The initial knowledge `x0` is correct. If the home `h` differs from the hole `g`, then `Inv G g h x0`: the empty path is in its safe set, it has no records to check, and no record has been tested. -/
theorem inv0 (hg : h ≠ g) : Inv G g h x0 where
  nil := by simp [x0]
  safe l hl := by
    have : l = [] := by simpa [x0] using hl
    subst this; intro c; simpa [go] using hg
  rec_mem e he := by simp [x0] at he
  rec_hole e he := by simp [x0] at he
  nodup := by simp [x0]
  tested j e hj := by simp [x0] at hj

/-- The records are distinct edges of the hole. -/
theorem records_le {x : Com} (hx : Inv G g h x) : x.K.length ≤ G.degree g := by
  have hv : ∀ y ∈ x.K.map (edge G h), y.2 < G.degree y.1 ∧ nb G y.1 y.2 = g := by
    intro y hy
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    have h1 := hx.rec_hole e he
    refine ⟨?_, h1⟩
    by_contra hc
    exact (hx.safe _ (hx.rec_mem e he)).fin ((nb_invalid hc).symm.trans h1)
  have hnd : ((x.K.map (edge G h)).map fun y => rv G y.1 y.2).Nodup := by
    refine List.Nodup.map_on ?_ hx.nodup
    intro y hy z hz e
    obtain ⟨y1, y2⟩ := hv y hy
    obtain ⟨z1, z2⟩ := hv z hz
    have a1 := nb_rv y1
    have a2 := nb_rv z1
    have b1 := rv_rv y1
    have b2 := rv_rv z1
    rw [y2, e] at a1 b1
    rw [z2] at a2 b2
    exact Prod.ext (a1.symm.trans a2) (b1.symm.trans b2)
  have hsub : ((x.K.map (edge G h)).map fun y => rv G y.1 y.2).toFinset ⊆
      Finset.range (G.degree g) := by
    intro q hq
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hq)
    obtain ⟨y1, y2⟩ := hv y hy
    have := rv_lt y1
    rw [y2] at this
    exact Finset.mem_range.2 this
  have := Finset.card_le_card hsub
  rwa [List.toFinset_card_of_nodup hnd, Finset.card_range, List.length_map, List.length_map] at this

/-- The other agents' path is safe. If `hx : Inv G g h x`, then `Safe G g h (pathB x)`: `pathB x` is either a recorded path, the empty path, or the path of a record, all of which `hx` says are safe. -/
theorem safeB {x : Com} (hx : Inv G g h x) : Safe G g h (pathB x) := by
  unfold pathB
  split
  · split
    · rename_i e he
      exact hx.safe _ (hx.rec_mem e (List.mem_of_getElem? he))
    · exact hx.safe _ hx.nil
  · exact hx.safe _ hx.nil

/-- The explorer is safe until the last step. -/
theorem safeA {x : Com} (hx : Inv G g h x) (c : ℕ) :
    go G h ((pathA x).take c) ≠ g ∨ (pathA x).take c = pathA x := by
  unfold pathA
  split
  · rename_i hm
    split
    · exact .inl (hx.safe _ hm c)
    · rcases take_snoc (cand x.m).1 (cand x.m).2 c with e | e
      · left; rw [e]; exact hx.safe _ hm c
      · exact .inr e
  · exact .inl (hx.safe _ hx.nil |> fun hs => by simpa using hs 0)

/-- Correct knowledge is preserved by one trip. If `hx : Inv G g h x`, then `Inv G g h (adv G g h x)`, where `adv` applies `next` according to whether the explorer's path ends away from `g` and whether the two paths end at the same node. -/
theorem inv_adv {x : Com} (hx : Inv G g h x) : Inv G g h (adv G g h x) := by
  unfold adv next
  by_cases hm : (cand x.m).1 ∈ x.S
  · rw [ite_eq_left hm]
    cases hr : x.K[x.r]? with
    | some e =>
      have hA : pathA x = (cand x.m).1 := by simp [pathA, hm, hr]
      have hB : pathB x = e.1 := by simp [pathB, hm, hr]
      simp only [hA, hB]
      split
      · exact ⟨hx.nil, hx.safe, hx.rec_mem, hx.rec_hole, hx.nodup, fun j e hj => absurd hj (by simp)⟩
      · rename_i hc
        refine ⟨hx.nil, hx.safe, hx.rec_mem, hx.rec_hole, hx.nodup, fun j e' hj he' => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact hx.tested j e' hj he'
        · intro h1
          have he : e = e' := Option.some.inj (hr.symm.trans he')
          subst he
          have h2 := congrArg Prod.fst h1
          have h3 := congrArg Prod.snd h1
          simp only [edge] at h2 h3
          exact hc ⟨by simp [h2], h3⟩
    | none =>
      have hA : pathA x = (cand x.m).1 ++ [(cand x.m).2] := by simp [pathA, hm, hr]
      simp only [hA, go_snoc]
      by_cases hc : nb G (go G h (cand x.m).1) (cand x.m).2 = g
      · rw [ite_eq_right (by simp [hc])]
        refine ⟨hx.nil, hx.safe, ?_, ?_, ?_, fun j e hj => absurd hj (by simp)⟩
        · intro e he
          rcases List.mem_append.1 he with he | he
          · exact hx.rec_mem e he
          · rw [List.mem_singleton.1 he]; exact hm
        · intro e he
          rcases List.mem_append.1 he with he | he
          · exact hx.rec_hole e he
          · rw [List.mem_singleton.1 he]; exact hc
        · rw [List.map_append, List.nodup_append]
          refine ⟨hx.nodup, by simp, ?_⟩
          intro y hy z hz hyz
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
          have hz' : z = edge G h (cand x.m) := by simpa using hz
          obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 he
          have h1 : j < x.K.length := (List.getElem?_eq_some_iff.1 hj).1
          have h2 : x.K.length ≤ x.r := List.getElem?_eq_none_iff.1 hr
          exact hx.tested j e (by omega) hj (hyz.trans hz')
      · rw [ite_eq_left (by simp [hc])]
        refine ⟨List.mem_cons_of_mem _ hx.nil, ?_, fun e he => List.mem_cons_of_mem _ (hx.rec_mem e he),
          hx.rec_hole, hx.nodup, fun j e hj => absurd hj (by simp)⟩
        intro l hl
        rcases List.mem_cons.1 hl with rfl | hl
        · exact safe_snoc (hx.safe _ hm) hc
        · exact hx.safe l hl
  · rw [ite_eq_right hm]
    exact ⟨hx.nil, hx.safe, hx.rec_mem, hx.rec_hole, hx.nodup, fun j e hj => absurd hj (by simp)⟩

/-- The number of records grows by one exactly when the explorer is lost. -/
theorem adv_K {x : Com} (hx : Inv G g h x) : (adv G g h x).K.length =
    if go G h (pathA x) = g then x.K.length + 1 else x.K.length := by
  unfold adv next
  by_cases hm : (cand x.m).1 ∈ x.S
  · rw [ite_eq_left hm]
    cases hr : x.K[x.r]? with
    | some e =>
      have hA : pathA x = (cand x.m).1 := by simp [pathA, hm, hr]
      have hn : go G h (pathA x) ≠ g := by rw [hA]; exact (hx.safe _ hm).fin
      rw [ite_eq_right hn]
      dsimp only
      split <;> rfl
    | none =>
      by_cases hc : go G h (pathA x) = g
      · simp [hc]
      · simp [hc]
  · have hA : pathA x = [] := by simp [pathA, hm]
    rw [ite_eq_right hm, ite_eq_right (by rw [hA]; exact (hx.safe _ hx.nil).fin)]

/-! ## The phases -/

/-- One trip either ends the phase or advances the record index. For any knowledge `x : Com`, either `(adv G g h x).m = x.m + 1` and `(adv G g h x).r = 0`, or the phase is unchanged, `(adv G g h x).r = x.r + 1`, `x.r < x.K.length`, and `(adv G g h x).K = x.K`. -/
theorem adv_cases (x : Com) :
    ((adv G g h x).m = x.m + 1 ∧ (adv G g h x).r = 0) ∨
      ((adv G g h x).m = x.m ∧ (adv G g h x).r = x.r + 1 ∧ x.r < x.K.length ∧
        (adv G g h x).K = x.K) := by
  unfold adv next
  split
  · split
    · rename_i e he
      have := (List.getElem?_eq_some_iff.1 he).1
      split
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨rfl, rfl, this, rfl⟩
    · split <;> exact .inl ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩

/-- One trip never removes a known safe path. For any knowledge `x : Com`, every `l ∈ x.S` is also in `(adv G g h x).S`; a trip may only add the extended candidate path. -/
theorem adv_S (x : Com) : ∀ l ∈ x.S, l ∈ (adv G g h x).S := by
  intro l hl
  unfold adv next
  split
  · split
    · split <;> exact hl
    · split
      · exact List.mem_cons_of_mem _ hl
      · exact hl
  · exact hl

/-- The knowledge after `j` trips. -/
def sq (G : PortGraph (Fin n) D) (g h : Fin n) : ℕ → Com
  | 0 => x0
  | j + 1 => adv G g h (sq G g h j)

/-- The knowledge after any number of trips is correct. If `hg : h ≠ g`, then for every `j : ℕ`, `Inv G g h (sq G g h j)`, by induction starting from `inv0` and stepping with `inv_adv`. -/
theorem sq_inv (hg : h ≠ g) : ∀ j, Inv G g h (sq G g h j)
  | 0 => inv0 hg
  | j + 1 => inv_adv (sq_inv hg j)

/-- The phase number never outruns the number of trips. For every `j : ℕ`, `(sq G g h j).m ≤ j`, since each trip increases `m` by at most one. -/
theorem sq_m_le : ∀ j, (sq G g h j).m ≤ j
  | 0 => le_rfl
  | j + 1 => by
    have := sq_m_le j
    rcases adv_cases (G := G) (g := g) (h := h) (sq G g h j) with h1 | h1 <;> simp only [sq] <;> omega

/-- Safe knowledge is monotone in the number of trips. If `hij : i ≤ j`, then every `l ∈ (sq G g h i).S` is in `(sq G g h j).S`. -/
theorem sq_S {i j : ℕ} (hij : i ≤ j) : ∀ l ∈ (sq G g h i).S, l ∈ (sq G g h j).S := by
  induction hij with
  | refl => exact fun _ h => h
  | step _ ih => exact fun l hl => adv_S _ l (ih l hl)

/-- A phase ends within the remaining records. If `(sq G g h j).K.length - (sq G g h j).r ≤ f`, then some later iterate `i` has phase `(sq G g h j).m + 1` and record index `0`. -/
theorem phase_end : ∀ f j, (sq G g h j).K.length - (sq G g h j).r ≤ f →
    ∃ i, (sq G g h i).m = (sq G g h j).m + 1 ∧ (sq G g h i).r = 0 := by
  intro f
  induction f with
  | zero =>
    intro j hf
    rcases adv_cases (G := G) (g := g) (h := h) (sq G g h j) with h1 | h1
    · exact ⟨j + 1, h1⟩
    · omega
  | succ f ih =>
    intro j hf
    rcases adv_cases (G := G) (g := g) (h := h) (sq G g h j) with h1 | ⟨h1, h2, h3, h4⟩
    · exact ⟨j + 1, h1⟩
    · obtain ⟨i, hi⟩ := ih (j + 1) (by simp only [sq]; rw [h2, h4]; omega)
      refine ⟨i, ?_, hi.2⟩
      rw [hi.1]; simp only [sq]; rw [h1]

/-- Every phase starts. -/
theorem phase_start : ∀ m, ∃ j, (sq G g h j).m = m ∧ (sq G g h j).r = 0
  | 0 => ⟨0, rfl, rfl⟩
  | m + 1 => by
    obtain ⟨j, h1, -⟩ := phase_start m
    obtain ⟨i, hi⟩ := phase_end (G := G) (g := g) (h := h) _ j le_rfl
    exact ⟨i, by rw [hi.1, h1], hi.2⟩

/-- If the edge of the candidate is safe, the explorer tries it. -/
theorem phase_try (hg : h ≠ g) : ∀ f j, (sq G g h j).K.length - (sq G g h j).r ≤ f →
    (cand (sq G g h j).m).1 ∈ (sq G g h j).S →
    nb G (go G h (cand (sq G g h j).m).1) (cand (sq G g h j).m).2 ≠ g →
    ∃ i, j ≤ i ∧ (sq G g h i).m = (sq G g h j).m ∧ (sq G g h i).K[(sq G g h i).r]? = none := by
  intro f
  induction f with
  | zero =>
    intro j hf _ _
    exact ⟨j, le_rfl, rfl, List.getElem?_eq_none_iff.2 (by omega)⟩
  | succ f ih =>
    intro j hf hm hs
    cases hr : (sq G g h j).K[(sq G g h j).r]? with
    | none => exact ⟨j, le_rfl, rfl, hr⟩
    | some e =>
      have hA : pathA (sq G g h j) = (cand (sq G g h j).m).1 := by simp [pathA, hm, hr]
      have hB : pathB (sq G g h j) = e.1 := by simp [pathB, hm, hr]
      have hlt := (List.getElem?_eq_some_iff.1 hr).1
      have hhole := (sq_inv (G := G) hg j).rec_hole e (List.mem_of_getElem? hr)
      have hne : ¬ (go G h (cand (sq G g h j).m).1 = go G h e.1 ∧ e.2 = (cand (sq G g h j).m).2) := by
        rintro ⟨h1, h2⟩
        rw [h1, ← h2] at hs
        exact hs hhole
      have hadv : sq G g h (j + 1) =
          ⟨(sq G g h j).m, (sq G g h j).S, (sq G g h j).K, (sq G g h j).r + 1⟩ := by
        simp only [sq, adv, next, ite_eq_left hm, hr, hA, hB]
        rw [ite_eq_right (by simpa using hne)]
      obtain ⟨i, h1, h2, h3⟩ := ih (j + 1) (by rw [hadv]; dsimp only; omega)
        (by rw [hadv]; exact hm) (by rw [hadv]; exact hs)
      exact ⟨i, by omega, by rw [h2, hadv], h3⟩

/-- A safe step from a known path is tried after every trip `T`. -/
theorem try_io (hg : h ≠ g) {l : List ℕ} {p j0 : ℕ} (hl : l ∈ (sq G g h j0).S)
    (hs : nb G (go G h l) p ≠ g) (T : ℕ) :
    ∃ j, T ≤ j ∧ pathA (sq G g h j) = l ++ [p] ∧ l ++ [p] ∈ (sq G g h (j + 1)).S := by
  obtain ⟨m, hm, hc⟩ := cand_io (max j0 T) (l, p)
  obtain ⟨j, h1, -⟩ := phase_start (G := G) (g := g) (h := h) m
  have hj := sq_m_le (G := G) (g := g) (h := h) j
  have hS : (cand (sq G g h j).m).1 ∈ (sq G g h j).S := by
    rw [h1, hc]; exact sq_S (by omega) l hl
  obtain ⟨i, h2, h3, h4⟩ := phase_try hg _ j le_rfl hS (by rw [h1, hc]; exact hs)
  have hS' : l ∈ (sq G g h i).S := sq_S (by omega) l hl
  have hci : cand (sq G g h i).m = (l, p) := by rw [h3, h1, hc]
  have hA : pathA (sq G g h i) = l ++ [p] := by simp [pathA, hci, hS', h4]
  refine ⟨i, by omega, hA, ?_⟩
  simp only [sq, adv, next, hA, go_snoc, hci, hS', h4, ite_true]
  simp [hs]

/-- Every safe path becomes known. -/
theorem known (hg : h ≠ g) (l : List ℕ) : Safe G g h l → ∃ j, l ∈ (sq G g h j).S := by
  induction l using List.reverseRecOn with
  | nil => exact fun _ => ⟨0, by simp [sq, x0]⟩
  | append_singleton l p ih =>
    intro hs
    obtain ⟨h1, h2⟩ := safe_of_snoc hs
    obtain ⟨j, hj⟩ := ih h1
    obtain ⟨i, -, -, hi⟩ := try_io hg hj h2 0
    exact ⟨i + 1, hi⟩

end Knowledge

/-! ## One round -/

section Rounds

variable {n D k : ℕ} {E : Env n D k}

/-- In an environment with no Byzantine agents (`hB : E.B = ∅`) and a black hole (`hH : E.hole = .blackHole`), an agent is up exactly when it is alive and not at the hole: `E.up t c i = (c.alive i && decide (c.pos i ≠ E.g))`. -/
theorem up_eq (hB : E.B = ∅) (hH : E.hole = .blackHole) (t : ℕ) (c : Config n k) (i : Fin k) :
    E.up t c i = (c.alive i && decide (c.pos i ≠ E.g)) := by
  simp [Env.up, Env.active, hH, hB]

/-- A dead agent stays dead through a round. If `hd : c.alive i = false`, then `(E.round t c).alive i = false`. -/
theorem round_dead {t : ℕ} {c : Config n k} {i : Fin k} (hd : c.alive i = false) :
    (E.round t c).alive i = false := by simp [Env.round, Env.up, hd]

/-- The round of a live agent. -/
theorem round_live (hB : E.B = ∅) (hH : E.hole = .blackHole) (hP : E.P = proto) {t : ℕ}
    {c : Config n k} {i : Fin k} {q : Q} (hs : c.state i = enc q) (ha : c.alive i = true)
    (hg : c.pos i ≠ E.g) :
    (E.round t c).pos i = step E.G (c.pos i) (act q (E.view t c i)).2 ∧
    (E.round t c).entry i = (moveTo E.G (c.pos i) (c.entry i) (act q (E.view t c i)).2).2 ∧
    (E.round t c).state i = enc (act q (E.view t c i)).1 ∧
    (E.round t c).alive i = decide (step E.G (c.pos i) (act q (E.view t c i)).2 ≠ E.g) := by
  have hu : E.up t c i = true := by rw [up_eq hB hH]; simp [ha, hg]
  have hr : E.res t c i = (enc (act q (E.view t c i)).1, ⟨(act q (E.view t c i)).2, none, .keep⟩) := by
    simp only [Env.res, hP, proto, hs, dec_enc]
  have hd : E.dest t c i = moveTo E.G (c.pos i) (c.entry i) (act q (E.view t c i)).2 := by
    simp only [Env.dest, hr, hB, Finset.notMem_empty, ite_false]
  have ht : E.active t = true := by simp [Env.active, hH]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Env.round, hu, ite_true, hd, moveTo_fst]
  · simp only [Env.round, hu, ite_true, hd]
  · simp only [Env.round, Env.honestUp, hu, hB, hr]; simp
  · simp only [Env.round, hu, hd, moveTo_fst, ht, hB]; simp

/-- Characterisation of the mates seen by an agent. If `hB : E.B = ∅`, then `m ∈ (E.view t c i).mates` exactly when some `j : Fin k` differs from `i`, is up, is at the same position as `i`, and `m = (j.val, E.P.say (c.state j))`. -/
theorem mem_mates (hB : E.B = ∅) {t : ℕ} {c : Config n k} {i : Fin k} {m : ℕ × ℕ} :
    m ∈ (E.view t c i).mates ↔
      ∃ j : Fin k, j ≠ i ∧ E.up t c j = true ∧ c.pos j = c.pos i ∧ m = (j.val, E.P.say (c.state j)) := by
  simp only [Env.view, Env.mates, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨j, hj⟩
    split at hj
    · rename_i h1
      refine ⟨j, h1.1, h1.2.1, h1.2.2, ?_⟩
      simpa [Env.sayOf, hB, eq_comm] using hj
    · cases hj
  · rintro ⟨j, h1, h2, h3, rfl⟩
    exact ⟨j, by rw [ite_eq_left ⟨h1, h2, h3⟩]; simp [Env.sayOf, hB]⟩

theorem any_mates (hB : E.B = ∅) {t : ℕ} {c : Config n k} {i : Fin k} {a : ℕ} :
    ((E.view t c i).mates.any fun m => decide (m.1 = a)) = true ↔
      ∃ j : Fin k, j ≠ i ∧ E.up t c j = true ∧ c.pos j = c.pos i ∧ j.val = a := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨m, hm, ha⟩
    obtain ⟨j, h1, h2, h3, rfl⟩ := (mem_mates hB).1 hm
    exact ⟨j, h1, h2, h3, by simpa using ha⟩
  · rintro ⟨j, h1, h2, h3, h4⟩
    exact ⟨_, (mem_mates hB).2 ⟨j, h1, h2, h3, rfl⟩, by simpa using h4⟩

theorem nonempty_mates (hB : E.B = ∅) {t : ℕ} {c : Config n k} {i : Fin k} :
    (!(E.view t c i).mates.isEmpty) = true ↔
      ∃ j : Fin k, j ≠ i ∧ E.up t c j = true ∧ c.pos j = c.pos i := by
  rw [Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem]
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨j, h1, h2, h3, -⟩ := (mem_mates hB).1 hm
    exact ⟨j, h1, h2, h3⟩
  · rintro ⟨j, h1, h2, h3⟩
    exact ⟨_, (mem_mates hB).2 ⟨j, h1, h2, h3, rfl⟩⟩

/-! ## One trip -/

/-- The start of a trip: agents with a number below `|K|` are lost, the others are at the home. -/
def AtHome (h : Fin n) (x : Com) (c : Config n k) : Prop :=
  ∀ i : Fin k, (i.val < x.K.length → c.alive i = false) ∧
    (x.K.length ≤ i.val → c.alive i = true ∧ c.pos i = h ∧ c.state i = enc (start i.val x))

/-- A live agent on the way out at the clock `c`. -/
def Out (G : PortGraph (Fin n) D) (g h : Fin n) (x : Com) (i : Fin k) (c : ℕ) (C : Config n k) : Prop :=
  C.alive i = true ∧ C.pos i = go G h ((path x i.val).take c) ∧
    ∃ mv back, C.state i = enc ⟨i.val, x, c, mv, back, false⟩ ∧ back.length = c ∧
      Good G g h (C.pos i) ((if mv = true then C.entry i else none) :: back)

/-- A live agent on the way back with `r` steps to go. -/
def Ret (G : PortGraph (Fin n) D) (g h : Fin n) (x : Com) (b : Bool) (i : Fin k) (r : ℕ)
    (C : Config n k) : Prop :=
  C.alive i = true ∧ ∃ back, C.state i = enc ⟨i.val, x, 2 * len x + 1 - r, false, back, b⟩ ∧
    back.length = r ∧ Good G g h (C.pos i) back

theorem out_step (hB : E.B = ∅) (hH : E.hole = .blackHole) (hP : E.P = proto) {h : Fin n} {x : Com}
    {i : Fin k} {c t : ℕ} {C : Config n k} (hc : c < len x) (ho : Out E.G E.g h x i c C) :
    (go E.G h ((path x i.val).take (c + 1)) ≠ E.g → Out E.G E.g h x i (c + 1) (E.round t C)) ∧
    (go E.G h ((path x i.val).take (c + 1)) = E.g → (E.round t C).alive i = false) := by
  obtain ⟨ha, hp, mv, back, hs, hl, hgd⟩ := ho
  obtain ⟨r1, r2, r3, r4⟩ := round_live (t := t) hB hH hP hs ha hgd.ne
  have hact : act ⟨i.val, x, c, mv, back, false⟩ (E.view t C i) =
      (⟨i.val, x, c + 1, ((path x i.val)[c]?).any fun p => decide (p < E.G.degree (C.pos i)),
        (if mv = true then C.entry i else none) :: back, false⟩, (path x i.val)[c]?) := by
    simp only [act, ite_eq_left hc]; rfl
  rw [hact] at r1 r2 r3 r4
  dsimp only at r1 r2 r3 r4
  have hgo : go E.G h ((path x i.val).take (c + 1)) = step E.G (C.pos i) (path x i.val)[c]? := by
    rw [go_take, hp]
  rw [hgo]
  constructor
  · intro hn
    refine ⟨by rw [r4]; simpa using hn, by rw [r1, hgo], _, _, r3, by simp [hl], ?_⟩
    rw [r1, r2]
    exact good_step hgd _ _ hn
  · intro hn; rw [r4]; simpa using hn

theorem ret_step (hB : E.B = ∅) (hH : E.hole = .blackHole) (hP : E.P = proto) {h : Fin n} {x : Com}
    {b : Bool} {i : Fin k} {r t : ℕ} {C : Config n k} (hr : r + 1 ≤ len x)
    (ho : Ret E.G E.g h x b i (r + 1) C) : Ret E.G E.g h x b i r (E.round t C) := by
  obtain ⟨ha, back, hs, hl, hgd⟩ := ho
  obtain ⟨r1, r2, r3, r4⟩ := round_live (t := t) hB hH hP hs ha hgd.ne
  cases back with
  | nil => simp at hl
  | cons o s =>
    have hact : act ⟨i.val, x, 2 * len x + 1 - (r + 1), false, o :: s, b⟩ (E.view t C i) =
        (⟨i.val, x, 2 * len x + 1 - r, false, s, b⟩, o) := by
      simp only [act]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      have : 2 * len x + 1 - (r + 1) + 1 = 2 * len x + 1 - r := by omega
      rw [this]; rfl
    rw [hact] at r1 r3 r4
    dsimp only at r1 r3 r4
    refine ⟨?_, s, r3, by simpa using hl, by rw [r1]; exact hgd.2⟩
    rw [r4]; simpa using hgd.2.ne

/-- The run follows the rounds. -/
def Runs (E : Env n D k) (R : ℕ → Config n k) : Prop := ∀ t, R (t + 1) = E.round t (R t)

theorem dead_mono {R : ℕ → Config n k} (hR : Runs E R) {i : Fin k} {t : ℕ}
    (hd : (R t).alive i = false) : ∀ s, (R (t + s)).alive i = false
  | 0 => hd
  | s + 1 => by rw [← Nat.add_assoc, hR]; exact round_dead (dead_mono hR hd s)

theorem out_run (hB : E.B = ∅) (hH : E.hole = .blackHole) (hP : E.P = proto) {R : ℕ → Config n k}
    (hR : Runs E R) {h : Fin n} (hg : h ≠ E.g) {x : Com} {t : ℕ} (hx : AtHome h x (R t)) {i : Fin k}
    (hi : x.K.length ≤ i.val) : ∀ c, c ≤ len x →
    (∀ c' ≤ c, go E.G h ((path x i.val).take c') ≠ E.g) → Out E.G E.g h x i c (R (t + c)) := by
  intro c
  induction c with
  | zero =>
    intro _ _
    obtain ⟨h1, h2, h3⟩ := (hx i).2 hi
    refine ⟨h1, by simpa [go] using h2, false, [], h3, rfl, ?_⟩
    change (R t).pos i ≠ E.g ∧ (R t).pos i ≠ E.g ∧ (R t).pos i = h
    rw [h2]; exact ⟨hg, hg, rfl⟩
  | succ c ih =>
    intro hc hs
    rw [← Nat.add_assoc, hR]
    exact (out_step hB hH hP (by omega) (ih (by omega) fun c' h' => hs c' (by omega))).1 (hs _ le_rfl)

/-- The agents at the clock at which they look. -/
theorem look (hB : E.B = ∅) (hH : E.hole = .blackHole) (hP : E.P = proto) {R : ℕ → Config n k}
    (hR : Runs E R) {h : Fin n} (hg : h ≠ E.g) {x : Com} (hv : Inv E.G E.g h x) {t : ℕ}
    (hx : AtHome h x (R t)) (i : Fin k) :
    (x.K.length ≤ i.val ∧ go E.G h (path x i.val) ≠ E.g → Out E.G E.g h x i (len x) (R (t + len x))) ∧
    (¬ (x.K.length ≤ i.val ∧ go E.G h (path x i.val) ≠ E.g) → (R (t + len x)).alive i = false) := by
  have hcut : ∀ c, go E.G h ((path x i.val).take c) ≠ E.g ∨ (path x i.val).take c = path x i.val := by
    intro c
    unfold path
    split
    · exact safeA hv c
    · exact .inl (safeB hv c)
  constructor
  · rintro ⟨hi, hs⟩
    refine out_run hB hH hP hR hg hx hi _ le_rfl fun c _ => ?_
    rcases hcut c with h1 | h1
    · exact h1
    · rw [h1]; exact hs
  · intro hn
    by_cases hi : x.K.length ≤ i.val
    · have hs : go E.G h (path x i.val) = E.g := by
        by_contra hc; exact hn ⟨hi, hc⟩
      classical
      have hex : ∃ c, go E.G h ((path x i.val).take c) = E.g :=
        ⟨(path x i.val).length, by rw [List.take_length]; exact hs⟩
      have hle : Nat.find hex ≤ (path x i.val).length :=
        Nat.find_min' hex (by rw [List.take_length]; exact hs)
      have hsp := Nat.find_spec hex
      have hmin := fun c => Nat.find_min (H := hex) (m := c)
      have hpl := path_le x i.val
      generalize Nat.find hex = c at hle hsp hmin
      cases c with
      | zero => exact absurd (by simpa [go] using hsp) hg
      | succ c =>
        have ho := out_run hB hH hP hR hg hx hi c (by omega) fun c' h' => hmin c' (by omega)
        have hd := (out_step (t := t + c) hB hH hP (by omega) ho).2 hsp
        rw [← hR] at hd
        have := dead_mono hR hd (len x - (c + 1))
        rwa [show t + c + 1 + (len x - (c + 1)) = t + len x by omega] at this
    · have := dead_mono hR ((hx i).1 (by omega)) (len x)
      exact this

theorem up_look (hB : E.B = ∅) (hH : E.hole = .blackHole) (hP : E.P = proto) {R : ℕ → Config n k}
    (hR : Runs E R) {h : Fin n} (hg : h ≠ E.g) {x : Com} (hv : Inv E.G E.g h x) {t : ℕ}
    (hx : AtHome h x (R t)) (i : Fin k) (hu : E.up (t + len x) (R (t + len x)) i = true) :
    x.K.length ≤ i.val ∧ (R (t + len x)).pos i = go E.G h (path x i.val) := by
  rw [up_eq hB hH] at hu
  have ha : (R (t + len x)).alive i = true := by simp at hu; exact hu.1
  by_cases hc : x.K.length ≤ i.val ∧ go E.G h (path x i.val) ≠ E.g
  · have := ((look hB hH hP hR hg hv hx i).1 hc).2.1
    rw [List.take_of_length_le (path_le x i.val)] at this
    exact ⟨hc.1, this⟩
  · rw [(look hB hH hP hR hg hv hx i).2 hc] at ha; cases ha

/-- **The comparison of two nodes**: every live agent learns whether the two paths have the same end. -/
theorem look_bit (hB : E.B = ∅) (hH : E.hole = .blackHole) (hP : E.P = proto) {R : ℕ → Config n k}
    (hR : Runs E R) {h : Fin n} (hg : h ≠ E.g) {x : Com} (hv : Inv E.G E.g h x)
    (hk : x.K.length + 1 < k) {t : ℕ} (hx : AtHome h x (R t)) (i : Fin k) (hi : x.K.length ≤ i.val)
    (hs : go E.G h (path x i.val) ≠ E.g) :
    sees x.K.length i.val (E.view (t + len x) (R (t + len x)) i) =
      decide (go E.G h (pathA x) = go E.G h (pathB x)) := by
  have hup : ∀ j : Fin k, x.K.length ≤ j.val → go E.G h (path x j.val) ≠ E.g →
      E.up (t + len x) (R (t + len x)) j = true ∧
        (R (t + len x)).pos j = go E.G h (path x j.val) := by
    intro j hj hsj
    have ho := (look hB hH hP hR hg hv hx j).1 ⟨hj, hsj⟩
    have hpj := ho.2.1
    rw [List.take_of_length_le (path_le x j.val)] at hpj
    exact ⟨by rw [up_eq hB hH, ho.1, hpj]; simpa using hsj, hpj⟩
  have hpA : path x x.K.length = pathA x := by simp [path]
  have hpB : ∀ j, j ≠ x.K.length → path x j = pathB x := fun j hj => by simp [path, hj]
  have hpi := (hup i hi hs).2
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  unfold sees
  by_cases hia : i.val = x.K.length
  · rw [ite_eq_left hia, nonempty_mates hB]
    rw [hia, hpA] at hpi
    constructor
    · rintro ⟨j, h1, h2, h3⟩
      have hj := (up_look hB hH hP hR hg hv hx j h2).2
      rw [hpB j.val (fun h' => h1 (Fin.ext (h'.trans hia.symm)))] at hj
      rw [← hpi, ← hj, h3]
    · intro he
      have hne : x.K.length + 1 ≠ x.K.length := by omega
      have h1 := hup ⟨x.K.length + 1, hk⟩ (Nat.le_succ _)
        (by change go E.G h (path x (x.K.length + 1)) ≠ E.g; rw [hpB _ hne]; exact (safeB hv).fin)
      refine ⟨⟨x.K.length + 1, hk⟩, fun h' => ?_, h1.1, ?_⟩
      · have := congrArg Fin.val h'; simp only at this; omega
      · rw [h1.2, hpi, he]
        change go E.G h (path x (x.K.length + 1)) = _
        rw [hpB _ hne]
  · rw [ite_eq_right hia, any_mates hB]
    rw [hpB _ hia] at hpi hs
    constructor
    · rintro ⟨j, h1, h2, h3, h4⟩
      have hj := (up_look hB hH hP hR hg hv hx j h2).2
      rw [h4, hpA] at hj
      rw [← hpi, ← hj, h3]
    · intro he
      have h1 := hup ⟨x.K.length, by omega⟩ le_rfl
        (by change go E.G h (path x x.K.length) ≠ E.g; rw [hpA, he]; exact hs)
      refine ⟨⟨x.K.length, by omega⟩, fun h' => hia (congrArg Fin.val h').symm, h1.1, ?_, rfl⟩
      rw [h1.2, hpi, ← he]
      change go E.G h (path x x.K.length) = _
      rw [hpA]

/-- The agents at the home before they update their knowledge. -/
theorem back_home (hB : E.B = ∅) (hH : E.hole = .blackHole) (hP : E.P = proto) {R : ℕ → Config n k}
    (hR : Runs E R) {h : Fin n} (hg : h ≠ E.g) {x : Com} (hv : Inv E.G E.g h x)
    (hk : x.K.length + 1 < k) {t : ℕ} (hx : AtHome h x (R t)) (i : Fin k) (hi : x.K.length ≤ i.val)
    (hs : go E.G h (path x i.val) ≠ E.g) :
    Ret E.G E.g h x (decide (go E.G h (pathA x) = go E.G h (pathB x))) i 0
      (R (t + (2 * len x + 1))) := by
  have hbit := look_bit hB hH hP hR hg hv hk hx i hi hs
  obtain ⟨ha, -, mv, back, hst, hl, hgd⟩ := (look hB hH hP hR hg hv hx i).1 ⟨hi, hs⟩
  have h0 : Ret E.G E.g h x (decide (go E.G h (pathA x) = go E.G h (pathB x))) i (len x)
      (R (t + len x + 1)) := by
    rw [hR]
    obtain ⟨r1, -, r3, r4⟩ := round_live (t := t + len x) hB hH hP hst ha hgd.ne
    have hact : act ⟨i.val, x, len x, mv, back, false⟩ (E.view (t + len x) (R (t + len x)) i) =
        (⟨i.val, x, 2 * len x + 1 - len x, false, back,
          decide (go E.G h (pathA x) = go E.G h (pathB x))⟩,
          if mv = true then (R (t + len x)).entry i else none) := by
      simp only [act, lt_irrefl, ite_false, ite_true]
      rw [hbit, show 2 * len x + 1 - len x = len x + 1 by omega]
      rfl
    rw [hact] at r1 r3 r4
    dsimp only at r1 r3 r4
    refine ⟨?_, back, r3, hl, by rw [r1]; exact hgd.2⟩
    rw [r4]; simpa using hgd.2.ne
  have hdown : ∀ s, s ≤ len x → Ret E.G E.g h x (decide (go E.G h (pathA x) = go E.G h (pathB x))) i
      (len x - s) (R (t + len x + 1 + s)) := by
    intro s
    induction s with
    | zero => exact fun _ => h0
    | succ s ih =>
      intro hle
      have := ih (by omega)
      rw [show len x - s = len x - (s + 1) + 1 by omega] at this
      rw [← Nat.add_assoc, hR]
      exact ret_step hB hH hP (by omega) this
  have := hdown (len x) le_rfl
  rwa [Nat.sub_self, show t + len x + 1 + len x = t + (2 * len x + 1) by omega] at this

/-- **One trip**: the team is back at the home with the new knowledge. -/
theorem trip (hB : E.B = ∅) (hH : E.hole = .blackHole) (hP : E.P = proto) {R : ℕ → Config n k}
    (hR : Runs E R) {h : Fin n} (hg : h ≠ E.g) {x : Com} (hv : Inv E.G E.g h x)
    (hk : x.K.length + 1 < k) {t : ℕ} (hx : AtHome h x (R t)) :
    AtHome h (adv E.G E.g h x) (R (t + (2 * len x + 2))) := by
  have hpA : path x x.K.length = pathA x := by simp [path]
  have hpB : ∀ j, j ≠ x.K.length → path x j = pathB x := fun j hj => by simp [path, hj]
  have hdead : ∀ j : Fin k, ¬ (x.K.length ≤ j.val ∧ go E.G h (path x j.val) ≠ E.g) → ∀ s,
      (R (t + (len x + s))).alive j = false := by
    intro j hj s
    rw [← Nat.add_assoc]
    exact dead_mono hR ((look hB hH hP hR hg hv hx j).2 hj) s
  have hlen := adv_K hv
  have key : ∀ i : Fin k, x.K.length ≤ i.val → go E.G h (path x i.val) ≠ E.g →
      (R (t + (2 * len x + 2))).alive i = true ∧ (R (t + (2 * len x + 2))).pos i = h ∧
        (R (t + (2 * len x + 2))).state i = enc (start i.val (adv E.G E.g h x)) := by
    intro i hi hs
    obtain ⟨ha, back, hst, hl, hgd⟩ := back_home hB hH hP hR hg hv hk hx i hi hs
    have hb : back = [] := List.length_eq_zero_iff.1 hl
    subst hb
    have hpos : (R (t + (2 * len x + 1))).pos i = h := hgd.2
    have hhere : here x.K.length i.val (E.view (t + (2 * len x + 1)) (R (t + (2 * len x + 1))) i) =
        decide (go E.G h (pathA x) ≠ E.g) := by
      unfold here
      rw [Bool.eq_iff_iff, Bool.or_eq_true, any_mates hB, decide_eq_true_iff, decide_eq_true_iff]
      constructor
      · rintro (h1 | ⟨j, -, h2, -, h4⟩)
        · rw [h1, hpA] at hs; exact hs
        · intro hc
          have := hdead j (by rw [h4, hpA]; exact fun h' => h'.2 hc) (len x + 1)
          rw [show len x + (len x + 1) = 2 * len x + 1 by omega] at this
          rw [up_eq hB hH, this] at h2
          cases h2
      · intro hc
        by_cases hia : i.val = x.K.length
        · exact .inl hia
        · right
          have hj := back_home hB hH hP hR hg hv hk hx ⟨x.K.length, by omega⟩ le_rfl
            (by change go E.G h (path x x.K.length) ≠ E.g; rw [hpA]; exact hc)
          obtain ⟨ja, jb, -, jl, jg⟩ := hj
          have hjb : jb = [] := List.length_eq_zero_iff.1 jl
          subst hjb
          refine ⟨⟨x.K.length, by omega⟩, fun h' => hia (congrArg Fin.val h').symm, ?_, ?_, rfl⟩
          · rw [up_eq hB hH, ja]; simpa using jg.1
          · rw [hpos]; exact jg.2
    obtain ⟨r1, -, r3, r4⟩ := round_live (t := t + (2 * len x + 1)) hB hH hP hst ha hgd.ne
    have hact : act ⟨i.val, x, 2 * len x + 1 - 0, false, [],
          decide (go E.G h (pathA x) = go E.G h (pathB x))⟩
          (E.view (t + (2 * len x + 1)) (R (t + (2 * len x + 1))) i) =
        (start i.val (adv E.G E.g h x), none) := by
      simp only [act]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), hhere]
      rfl
    rw [hact, ← hR] at r1 r3 r4
    dsimp only at r1 r3 r4
    have hst' : step E.G ((R (t + (2 * len x + 1))).pos i) none = h := hpos
    rw [hst'] at r1 r4
    exact ⟨r4.trans (by simpa using hg), r1, r3⟩
  intro i
  rw [hlen]
  by_cases hc : go E.G h (pathA x) = E.g
  · rw [ite_eq_left hc]
    constructor
    · intro hi
      have := hdead i (fun h' => by
        have h1 : i.val = x.K.length := by omega
        rw [h1, hpA] at h'; exact h'.2 hc) (len x + 2)
      rwa [show len x + (len x + 2) = 2 * len x + 2 by omega] at this
    · intro hi
      exact key i (by omega) (by rw [hpB _ (by omega)]; exact (safeB hv).fin)
  · rw [ite_eq_right hc]
    constructor
    · intro hi
      have := hdead i (fun h' => by omega) (len x + 2)
      rwa [show len x + (len x + 2) = 2 * len x + 2 by omega] at this
    · intro hi
      refine key i hi ?_
      by_cases hia : i.val = x.K.length
      · rw [hia, hpA]; exact hc
      · rw [hpB _ hia]; exact (safeB hv).fin

/-! ## The whole run -/

/-- The round at which trip `j` starts. -/
def tm (G : PortGraph (Fin n) D) (g h : Fin n) : ℕ → ℕ
  | 0 => 0
  | j + 1 => tm G g h j + (2 * len (sq G g h j) + 2)

theorem le_tm (G : PortGraph (Fin n) D) (g h : Fin n) : ∀ j, j ≤ tm G g h j
  | 0 => le_rfl
  | j + 1 => by have := le_tm G g h j; simp only [tm]; omega

theorem trips (hB : E.B = ∅) (hH : E.hole = .blackHole) (hP : E.P = proto) {R : ℕ → Config n k}
    (hR : Runs E R) {h : Fin n} (hg : h ≠ E.g) (hk : E.G.degree E.g + 1 < k) (h0 : AtHome h x0 (R 0)) :
    ∀ j, AtHome h (sq E.G E.g h j) (R (tm E.G E.g h j))
  | 0 => h0
  | j + 1 => by
    have hv := sq_inv (G := E.G) hg j
    exact trip hB hH hP hR hg hv (by have := records_le hv; omega) (trips hB hH hP hR hg hk h0 j)

/-- **Every node of the component of the home is visited infinitely often.** -/
theorem visits (hB : E.B = ∅) (hH : E.hole = .blackHole) (hP : E.P = proto) {R : ℕ → Config n k}
    (hR : Runs E R) {h : Fin n} (hg : h ≠ E.g) (hk : E.G.degree E.g + 1 < k) (h0 : AtHome h x0 (R 0))
    {v : Fin n} (hv : Reach E.G E.g h v) (T : ℕ) :
    ∃ t, T ≤ t ∧ ∃ i, (R t).alive i = true ∧ (R t).pos i = v := by
  have hlt : ∀ j, (sq E.G E.g h j).K.length < k := fun j => by
    have := records_le (sq_inv (G := E.G) hg j); omega
  obtain ⟨l, hs, rfl⟩ := reach_path hg hv
  rcases List.eq_nil_or_concat l with rfl | ⟨l, p, rfl⟩
  · obtain ⟨h1, h2, -⟩ := (trips hB hH hP hR hg hk h0 T ⟨_, hlt T⟩).2 le_rfl
    exact ⟨_, le_tm E.G E.g h T, _, h1, h2⟩
  · rw [List.concat_eq_append] at hs ⊢
    obtain ⟨h1, h2⟩ := safe_of_snoc hs
    obtain ⟨j0, hj0⟩ := known hg l h1
    obtain ⟨j, hj, hA, -⟩ := try_io hg hj0 h2 T
    have hpath : path (sq E.G E.g h j) (sq E.G E.g h j).K.length = l ++ [p] := by simp [path, hA]
    have ho := (look hB hH hP hR hg (sq_inv hg j) (trips hB hH hP hR hg hk h0 j) ⟨_, hlt j⟩).1
      ⟨le_rfl, by change go E.G h (path _ (sq E.G E.g h j).K.length) ≠ _; rw [hpath]; exact hs.fin⟩
    have hpos := ho.2.1
    rw [List.take_of_length_le (path_le _ _)] at hpos
    refine ⟨_, ?_, _, ho.1, hpos.trans (congrArg (go E.G h) hpath)⟩
    have := le_tm E.G E.g h j; omega

end Rounds

/-! ## The row -/

/-- The protocol explores every instance with a team of more than `deg g + 1` agents. -/
theorem solves (w : GHInst) (hw : Fits axes_graph_black_hole w) (hk : w.G.degree w.g + 1 < w.k) :
    SolvesW axes_graph_black_hole proto w := by
  intro ha B adv' hB
  have hf : w.f = 0 := hw.2.1 rfl
  have hB' : B = ∅ := Finset.card_eq_zero.1 (by omega)
  subst hB'
  intro v hv T
  obtain ⟨t, ht, i, h1, h2⟩ := visits (E := envOf axes_graph_black_hole w proto ∅ adv' ha)
    (R := runOf axes_graph_black_hole w proto ∅ adv' ha) rfl rfl rfl (fun _ => rfl)
    (h := w.h) w.hole_ne_home.symm hk
    (fun i => ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => ⟨rfl, hw.2.2 rfl i, rfl⟩⟩) hv T
  exact ⟨t, ht, i, Finset.notMem_empty i, h1, h2⟩

/-- An instance with another team at the home. -/
def withTeam (w : GHInst) (k : ℕ) : GHInst :=
  { w with k := k, f := 0, start := fun _ => w.h, start_safe := fun _ => w.hole_ne_home.symm }

/-- **[Bhattacharya2025Perpetual] Remark 67 (p. 58)**: for every `d`, `d + 2` agents explore the component
of the home perpetually in every graph of maximum degree at most `d` with a black hole. -/
theorem graph_black_hole_upper :
    Claims.gray_hole_exploration.obligation_Bhattacharya2025Perpetual_graph_black_hole_0_at_model := by
  rintro d ⟨⟨w0, hw0⟩, hd0⟩
  refine ⟨(⟨0, d + 2, 0, proto⟩ : GHAlgo), le_rfl,
    ⟨⟨withTeam w0 (d + 2), trivial, fun _ => rfl, fun _ _ => rfl⟩,
      ⟨rfl, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, hd0⟩, ?_⟩
  rintro ⟨w, hw⟩ hadm hd
  have hk : w.k = d + 2 := hadm.1
  have h1 : w.G.degree w.g ≤ d := le_trans (Finset.le_sup (f := w.G.degree) (Finset.mem_univ w.g)) hd
  exact solves w hw (by omega)

end MobilityMatters.Survey.GrayHoleExploration.Rows.GraphBlackHoleUpper
