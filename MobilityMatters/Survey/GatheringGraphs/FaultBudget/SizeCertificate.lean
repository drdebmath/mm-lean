module

public import MobilityMatters.Graphs.AgentsRound
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.List.FinRange

@[expose] public section

/-!
# A size certificate for port graphs

A supposed map of a port graph is a `Table`: for each supposed node a path from the root, and for
each port of the node the port at the other end and the row of the neighbour. The `script` of a map
is a list of checks for an agent that starts at a token: walk to every node and compare its degree,
then for every port take the edge, walk back from the supposed neighbour to the root, and look for
the token. If all checks pass in a connected port graph with `n` nodes, then `n` is at most the
number of rows (`card_le_of_passes`); the true map, with exactly `n` rows, passes from every root
(`exists_passes`).

**Source for comparison.** [Bouchard2016Byzantine], §4: procedure EST, the simulation EST′ of state
explorer (pp. 21-22), and Lemma 4.5 with its proof (pp. 25-27): an agent that enters state tower from
state token or explorer tests a hypothesis of the right size (page numbers as printed).
**EST itself is not formalised here, and neither is Lemma 4.5.** EST builds a breadth-first tree in
the unknown graph; the certificate of this file is ours. It checks a given map instead, and it is
used by the algorithm of hub task #7074 in the place of EST. Only `n ≤ rows` is claimed: two rows may
describe the same node, so a map with too many rows can pass.

**Why it holds.** A passed edge check compares the ports at both ends, so the edge can be walked
back (`check_back`). A return to the token from the neighbour behind port `a` along the reversed path
of a row therefore shows that this neighbour is the end point of the row (`passes_fwd`). The end
points of the rows are closed under all ports, there is at least one row, and the graph is
connected. The first row need not be the root. An index outside the map reads the first row, so it
does no harm (`exists_row`).

**Status.**

| source | Lean name | status |
|---|---|---|
| ours (compare [Bouchard2016Byzantine], Lemma 4.5, p. 25) | `card_le_of_passes` | PROVED; hypotheses: `H` is the graph of the valid ports of `G` (`hG`), `H` is connected (`hc`), the script passes from `v` with the token at `v` (`h`) |
| ours (compare [Bouchard2016Byzantine], EST, p. 21) | `exists_passes` | PROVED; hypotheses: `hG` and `hc` as above |
| ours: lists of checks | `passes_append`, `Passes.take`, `Passes.drop`, `run_append`, `run_take_succ`, `passes_iff_getElem` | PROVED, for every port graph |
| ours: a passed script ends at the token | `run_script` | PROVED; hypothesis: the script passes from the token |
| [Bouchard2016Byzantine], procedure EST (p. 21) and EST′ (p. 22) | none | NOT STATED |
| [Bouchard2016Byzantine], Lemma 4.5 (p. 25) | none | NOT STATED |

The token is a fixed node here. That the group of agents which plays the token stays there, and that
the explorer recognises it, is not part of this file.
-/

namespace MobilityMatters.Survey.GatheringGraphs.FaultBudget.SizeCertificate
open MobilityMatters.Graphs.AgentsRound

/-- one check of the explorer: leave by port `a` if the edge ends in port `b`; the degree is `d`;
the token is here -/
inductive Instr | go (a b : ℕ) | deg (d : ℕ) | tok

/-- a path from the root: (port out, port in) per edge -/
abbrev Word : Type := List (ℕ × ℕ)
/-- a node of the supposed map: a path to it, and for each port (port at the other end, index of the
neighbour) -/
abbrev Entry : Type := Word × List (ℕ × ℕ)
/-- a supposed map: its first row and the other rows, so that a map is never empty -/
abbrev Table : Type := Entry × List Entry
/-- the rows of a map -/
def rows (m : Table) : List Entry := m.1 :: m.2
/-- the path of row `i`; an index outside the map reads the first row -/
def word (m : Table) (i : ℕ) : Word := ((rows m).getD i m.1).1
/-- the checks along a path -/
def fwd (q : Word) : List Instr := q.map fun x => .go x.1 x.2
/-- the checks along a path walked backwards -/
def back (q : Word) : List Instr := q.reverse.map fun x => .go x.2 x.1
/-- For every node: go there, compare the degree, come back to the token. For every port `a` of it: go
there, leave by `a`, take the path of the supposed neighbour backwards, find the token. -/
def script (m : Table) : List Instr := (rows m).flatMap fun e =>
  (fwd e.1 ++ .deg e.2.length :: back e.1 ++ [.tok]) ++
    e.2.zipIdx.flatMap fun r => fwd e.1 ++ .go r.2 r.1.1 :: back (word m r.1.2) ++ [.tok]

section
variable {V : Type*} {D : ℕ} (G : PortGraph V D)
/-- the node after one check: only `go` moves -/
def moveI (x : V) : Instr → V
  | .go a _ => if h : a < D then G.nbr x ⟨a, h⟩ else x
  | _ => x
/-- the check holds at node `x`, with the token at `r` -/
def Check (r x : V) : Instr → Prop
  | .go a b => a < G.degree x ∧ ∃ h : a < D, (G.rev x ⟨a, h⟩).val = b
  | .deg d => G.degree x = d
  | .tok => x = r
/-- all checks of the list hold on the walk from a node, with the token at `r` -/
def Passes (r : V) : V → List Instr → Prop
  | _, [] => True
  | x, c :: s => Check G r x c ∧ Passes r (moveI G x c) s

/-- the node after a list of checks -/
def run (x : V) (s : List Instr) : V := s.foldl (moveI G) x

@[simp] theorem run_nil (x : V) : run G x [] = x := rfl
@[simp] theorem run_cons (x : V) (c : Instr) (s : List Instr) :
    run G x (c :: s) = run G (moveI G x c) s := rfl
@[simp] theorem passes_nil (r x : V) : Passes G r x [] := trivial
@[simp] theorem passes_cons (r x : V) (c : Instr) (s : List Instr) :
    Passes G r x (c :: s) ↔ Check G r x c ∧ Passes G r (moveI G x c) s := Iff.rfl

/-- the node after an appended list -/
@[simp] theorem run_append (x : V) (s t : List Instr) :
    run G x (s ++ t) = run G (run G x s) t := List.foldl_append

/-- an appended list passes iff the first part passes, and the second part passes from the node
where the first part ends -/
@[simp] theorem passes_append (r x : V) (s t : List Instr) :
    Passes G r x (s ++ t) ↔ Passes G r x s ∧ Passes G r (run G x s) t := by
  induction s generalizing x with
  | nil => simp
  | cons c s ih => simp [ih, and_assoc]

variable {G}

/-- a prefix of a passed list passes -/
theorem Passes.take {r x : V} {s : List Instr} (h : Passes G r x s) (i : ℕ) :
    Passes G r x (s.take i) := by
  rw [← List.take_append_drop i s, passes_append] at h
  exact h.1

/-- the rest of a passed list passes from the node after the prefix -/
theorem Passes.drop {r x : V} {s : List Instr} (h : Passes G r x s) (i : ℕ) :
    Passes G r (run G x (s.take i)) (s.drop i) := by
  rw [← List.take_append_drop i s, passes_append] at h
  exact h.2

variable (G)

/-- one more check: the node after the first `i + 1` checks -/
theorem run_take_succ (x : V) (s : List Instr) (i : ℕ) (hi : i < s.length) :
    run G x (s.take (i + 1)) = moveI G (run G x (s.take i)) s[i] := by
  rw [List.take_succ_eq_append_getElem hi, run_append]; rfl

/-- a list passes iff its `i`-th check holds at the node after the first `i` checks, for every `i` -/
theorem passes_iff_getElem (r x : V) (s : List Instr) :
    Passes G r x s ↔ ∀ (i : ℕ) (hi : i < s.length), Check G r (run G x (s.take i)) s[i] := by
  induction s generalizing x with
  | nil => simp
  | cons c s ih =>
    rw [passes_cons, ih]
    constructor
    · rintro ⟨h0, h⟩ (_ | i) hi
      · simpa using h0
      · simpa using h i (by simpa using hi)
    · intro h
      exact ⟨h 0 (Nat.succ_pos _), fun i hi => h (i + 1) (Nat.succ_lt_succ hi)⟩

variable {G}

/-- a passed list that ends with a token check ends at the token -/
theorem run_tok {r x : V} {s : List Instr} (h : Passes G r x (s ++ [.tok])) :
    run G x (s ++ [.tok]) = r := by
  rw [passes_append] at h
  rw [run_append]
  exact h.2.1

/-- an edge that was checked can be walked back, and the check of the way back holds -/
theorem check_back {r r' x : V} {a b : ℕ} (h : Check G r x (.go a b)) :
    Check G r' (moveI G x (.go a b)) (.go b a) ∧
      moveI G (moveI G x (.go a b)) (.go b a) = x := by
  obtain ⟨ha, hD, rfl⟩ := h
  have hv := G.rev_valid x ⟨a, hD⟩ ha
  have hs := G.rev_spec x ⟨a, hD⟩ ha
  have hm : moveI G x (.go a (G.rev x ⟨a, hD⟩).val) = G.nbr x ⟨a, hD⟩ := by simp [moveI, hD]
  rw [hm]
  refine ⟨⟨hv, (G.rev x ⟨a, hD⟩).isLt, ?_⟩, by simpa [moveI] using hs⟩
  have hv' := G.rev_valid _ _ hv
  have hs' := G.rev_spec _ _ hv
  simp only [Fin.eta] at hv' hs' ⊢
  rw [hs] at hv' hs'
  by_contra hne
  exact G.nbr_inj x _ ⟨a, hD⟩ hv' ha (fun e => hne (congrArg Fin.val e)) hs'

theorem fwd_cons (x : ℕ × ℕ) (q : Word) : fwd (x :: q) = .go x.1 x.2 :: fwd q := rfl
theorem back_cons (x : ℕ × ℕ) (q : Word) : back (x :: q) = back q ++ [.go x.2 x.1] := by
  simp [back]

/-- a passed path can be walked back to its start -/
theorem passes_back {r r' x : V} {q : Word} (h : Passes G r x (fwd q)) :
    Passes G r' (run G x (fwd q)) (back q) ∧ run G (run G x (fwd q)) (back q) = x := by
  induction q generalizing x with
  | nil => exact ⟨trivial, rfl⟩
  | cons c q ih =>
    rw [fwd_cons, passes_cons] at h
    obtain ⟨h1, h2⟩ := ih h.2
    obtain ⟨h3, h4⟩ := check_back (r' := r') h.1
    rw [fwd_cons, run_cons, back_cons, passes_append, run_append, h2]
    exact ⟨⟨h1, h3, trivial⟩, h4⟩

/-- a path passed backwards can be walked forwards to the node where the way back started -/
theorem passes_fwd {r r' y : V} {q : Word} (h : Passes G r y (back q)) :
    Passes G r' (run G y (back q)) (fwd q) ∧ run G (run G y (back q)) (fwd q) = y := by
  have e1 : fwd (q.reverse.map Prod.swap) = back q := by simp [fwd, back, Function.comp_def]
  have e2 : back (q.reverse.map Prod.swap) = fwd q := by
    simp [fwd, back, Function.comp_def, ← List.map_reverse]
  rw [← e1] at h
  have := passes_back (r' := r') h
  rwa [e1, e2] at this

/-- closed tours that pass from `x` pass one after the other -/
theorem passes_flatMap {α : Type*} {r x : V} {f : α → List Instr} {l : List α}
    (h : ∀ e ∈ l, Passes G r x (f e) ∧ run G x (f e) = x) :
    Passes G r x (l.flatMap f) ∧ run G x (l.flatMap f) = x := by
  induction l with
  | nil => exact ⟨trivial, rfl⟩
  | cons e l ih =>
    obtain ⟨h1, h2⟩ := h e (by simp)
    obtain ⟨h3, h4⟩ := ih fun e he => h e (by simp [he])
    rw [List.flatMap_cons, passes_append, run_append, h2]
    exact ⟨⟨h1, h3⟩, h4⟩

/-- if every passed part returns to `x`, then every part of a passed list passes from `x` -/
theorem passes_of_flatMap {α : Type*} {r x : V} {f : α → List Instr} {l : List α}
    (hf : ∀ e ∈ l, Passes G r x (f e) → run G x (f e) = x) (h : Passes G r x (l.flatMap f)) :
    ∀ e ∈ l, Passes G r x (f e) := by
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [List.flatMap_cons, passes_append] at h
    have h2 := h.2
    rw [hf e (by simp) h.1] at h2
    intro e' he'
    rcases List.mem_cons.1 he' with rfl | he'
    · exact h.1
    · exact ih (fun e he => hf e (by simp [he])) h2 e' he'
end

/-- the part of the script for one row -/
def rowScript (m : Table) (e : Entry) : List Instr :=
  (fwd e.1 ++ .deg e.2.length :: back e.1 ++ [.tok]) ++
    e.2.zipIdx.flatMap fun r => fwd e.1 ++ .go r.2 r.1.1 :: back (word m r.1.2) ++ [.tok]

theorem script_eq (m : Table) : script m = (rows m).flatMap (rowScript m) := rfl

theorem rows_length_pos (m : Table) : 0 < (rows m).length := by simp [rows]

theorem script_ne_nil (m : Table) : script m ≠ [] := by
  simp [script, rows]

/-- the path read for any index is the path of some row -/
theorem exists_row (m : Table) (i : ℕ) : ∃ e ∈ rows m, word m i = e.1 := by
  by_cases hi : i < (rows m).length
  · exact ⟨(rows m)[i], List.getElem_mem hi, by simp [word, hi]⟩
  · exact ⟨m.1, by simp [rows], by
      rw [word, List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hi), Option.getD_none]⟩

section
variable {V : Type*} {D : ℕ} {G : PortGraph V D}

/-- a passed row script ends at the token -/
theorem run_rowScript {r : V} {m : Table} {e : Entry} (h : Passes G r r (rowScript m e)) :
    run G r (rowScript m e) = r := by
  rw [rowScript, passes_append] at h
  rw [rowScript, run_append]
  have h2 := h.2
  rw [run_tok h.1] at h2 ⊢
  exact (passes_flatMap fun x hx =>
    have hp := passes_of_flatMap (fun _ _ hp => run_tok hp) h2 x hx
    ⟨hp, run_tok hp⟩).2

/-- a passed script ends at the token -/
theorem run_script {r : V} {m : Table} (h : Passes G r r (script m)) :
    run G r (script m) = r :=
  (passes_flatMap fun e he =>
    have hp := passes_of_flatMap (fun _ _ hp => run_rowScript hp) h e he
    ⟨hp, run_rowScript hp⟩).2

/-- in a passed script every row has the degree of its end point, and the neighbour behind every
port of the end point is the end point of a row -/
theorem closed_of_passes {r : V} {m : Table} (h : Passes G r r (script m)) {e : Entry}
    (he : e ∈ rows m) (p : Fin D) (hp : p.val < G.degree (run G r (fwd e.1))) :
    ∃ e' ∈ rows m, run G r (fwd e'.1) = G.nbr (run G r (fwd e.1)) p := by
  have h1 : Passes G r r (rowScript m e) :=
    passes_of_flatMap (fun _ _ hp => run_rowScript hp) h e he
  rw [rowScript, passes_append] at h1
  obtain ⟨h1, h2⟩ := h1
  rw [run_tok h1] at h2
  have hd : G.degree (run G r (fwd e.1)) = e.2.length := by
    simp only [List.append_assoc, List.cons_append, passes_append, passes_cons] at h1
    exact h1.2.1
  have hl : p.val < e.2.length := hd ▸ hp
  have h3 := passes_of_flatMap (fun _ _ hp => run_tok hp) h2 (e.2[p.val], p.val)
    (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hl))
  simp only [List.append_assoc, List.cons_append, passes_append, passes_cons] at h3
  obtain ⟨-, -, h4, h5, -⟩ := h3
  have hm : moveI G (run G r (fwd e.1)) (.go p.val e.2[p.val].1) =
      G.nbr (run G r (fwd e.1)) p := by simp [moveI]
  rw [hm] at h4 h5
  have h6 : run G (G.nbr (run G r (fwd e.1)) p) (back (word m e.2[p.val].2)) = r := h5
  obtain ⟨e', he', hw⟩ := exists_row m e.2[p.val].2
  refine ⟨e', he', ?_⟩
  have h7 := (passes_fwd (r' := r) h4).2
  rwa [h6, hw] at h7
end

/-- a passed script bounds the size; no injectivity is needed -/
theorem card_le_of_passes {n D : ℕ} (G : PortGraph (Fin n) D) (H : SimpleGraph (Fin n))
    (hG : ∀ u v, H.Adj u v ↔ ∃ p : Fin D, p.val < G.degree u ∧ G.nbr u p = v)
    (hc : H.Connected) (m : Table) (v : Fin n) (h : Passes G v v (script m)) :
    n ≤ (rows m).length := by
  have hall : ∀ (a u : Fin n), H.Walk a u → (∃ e ∈ rows m, run G v (fwd e.1) = a) →
      ∃ e ∈ rows m, run G v (fwd e.1) = u := by
    intro a u w
    induction w with
    | nil => exact id
    | cons hadj _ ih =>
      rintro ⟨e, he, rfl⟩
      obtain ⟨p, hp, rfl⟩ := (hG _ _).1 hadj
      exact ih (closed_of_passes h he p hp)
  have hsub : (Finset.univ : Finset (Fin n)) ⊆
      ((rows m).map fun e => run G v (fwd e.1)).toFinset := by
    intro u _
    obtain ⟨w⟩ := hc.preconnected (run G v (fwd m.1.1)) u
    obtain ⟨e, he, hu⟩ := hall _ u w ⟨m.1, by simp [rows], rfl⟩
    exact List.mem_toFinset.2 (List.mem_map.2 ⟨e, he, hu⟩)
  simpa using (Finset.card_le_card hsub).trans (List.toFinset_card_le _)

/-- along a walk of the graph there is a path of ports whose checks pass -/
theorem exists_word {n D : ℕ} (G : PortGraph (Fin n) D) (H : SimpleGraph (Fin n))
    (hG : ∀ u v, H.Adj u v ↔ ∃ p : Fin D, p.val < G.degree u ∧ G.nbr u p = v)
    (r : Fin n) {v u : Fin n} (w : H.Walk v u) :
    ∃ q : Word, Passes G r v (fwd q) ∧ run G v (fwd q) = u := by
  induction w with
  | nil => exact ⟨[], trivial, rfl⟩
  | @cons a _ _ hadj _ ih =>
    obtain ⟨p, hp, rfl⟩ := (hG _ _).1 hadj
    obtain ⟨q, h1, h2⟩ := ih
    have hm : moveI G a (.go p.val (G.rev a p).val) = G.nbr a p := by simp [moveI]
    refine ⟨(p.val, (G.rev a p).val) :: q, ?_, ?_⟩
    · rw [fwd_cons, passes_cons, hm]
      exact ⟨⟨hp, p.isLt, rfl⟩, h1⟩
    · rw [fwd_cons, run_cons, hm, h2]

/-- the row of node `u` in the true map, with the path `q u` to it -/
def trueEntry {n D : ℕ} (G : PortGraph (Fin n) D) (q : Fin n → Word) (u : Fin n) : Entry :=
  (q u, List.ofFn fun a : Fin (G.degree u) =>
    ((G.rev u ⟨a.val, a.isLt.trans_le (G.degree_le u)⟩).val,
      (G.nbr u ⟨a.val, a.isLt.trans_le (G.degree_le u)⟩).val))

/-- the true map passes, from every root -/
theorem exists_passes {n D : ℕ} (G : PortGraph (Fin n) D) (H : SimpleGraph (Fin n))
    (hG : ∀ u v, H.Adj u v ↔ ∃ p : Fin D, p.val < G.degree u ∧ G.nbr u p = v)
    (hc : H.Connected) (v : Fin n) :
    ∃ m : Table, (rows m).length = n ∧ Passes G v v (script m) := by
  obtain _ | k := n
  · exact v.elim0
  have hw : ∀ u, ∃ q : Word, Passes G v v (fwd q) ∧ run G v (fwd q) = u := fun u =>
    (hc.preconnected v u).elim fun w => exists_word G H hG v w
  choose q hq hu using hw
  let m : Table := (trueEntry G q 0, (List.finRange k).map fun i => trueEntry G q i.succ)
  have hr : rows m = (List.finRange (k + 1)).map (trueEntry G q) := by
    simp [rows, m, List.finRange_succ, Function.comp_def]
  have hword : ∀ u : Fin (k + 1), word m u.val = q u := by
    intro u
    have hi : (List.finRange (k + 1))[u.val]? = some u := by
      rw [List.getElem?_eq_getElem (by simpa using u.isLt)]; simp
    rw [word, hr, List.getD_eq_getElem?_getD, List.getElem?_map, hi]
    rfl
  refine ⟨m, by simp [hr], ?_⟩
  rw [script_eq]
  refine (passes_flatMap fun e he => ?_).1
  rw [hr] at he
  obtain ⟨u, -, rfl⟩ := List.mem_map.1 he
  suffices hp : Passes G v v (rowScript m (trueEntry G q u)) from ⟨hp, run_rowScript hp⟩
  have h1 : Passes G v v (fwd (trueEntry G q u).1 ++ .deg (trueEntry G q u).2.length ::
      back (trueEntry G q u).1 ++ [.tok]) := by
    obtain ⟨hb, hb'⟩ := passes_back (r' := v) (hq u)
    rw [hu u] at hb hb'
    have he1 : (trueEntry G q u).1 = q u := rfl
    have he2 : G.degree u = (trueEntry G q u).2.length := by simp [trueEntry]
    simp only [he1, List.append_assoc, List.cons_append, passes_append, passes_cons, hu u]
    exact ⟨hq u, he2, hb, hb', trivial⟩
  rw [rowScript, passes_append, run_tok h1]
  refine ⟨h1, (passes_flatMap fun x hx => ?_).1⟩
  suffices hp : Passes G v v (fwd (trueEntry G q u).1 ++ .go x.2 x.1.1 ::
      back (word m x.1.2) ++ [.tok]) from ⟨hp, run_tok hp⟩
  obtain ⟨⟨b, j⟩, a⟩ := x
  have hx' := List.mem_zipIdx_iff_getElem?.1 hx
  obtain ⟨ha, hab⟩ := List.getElem?_eq_some_iff.1 hx'
  have ha' : a < G.degree u := by simpa [trueEntry] using ha
  have haD : a < D := ha'.trans_le (G.degree_le u)
  simp only [trueEntry, List.getElem_ofFn, Prod.mk.injEq] at hab
  obtain ⟨hb1, hj⟩ := hab
  have hb2 : b = (G.rev u ⟨a, haD⟩).val := hb1.symm
  have hj2 : j = (G.nbr u ⟨a, haD⟩).val := hj.symm
  clear hb1 hj ha hx' hx
  subst hb2 hj2
  have hm : ∀ b, moveI G u (.go a b) = G.nbr u ⟨a, haD⟩ := fun b => by simp [moveI, haD]
  obtain ⟨hb, hb'⟩ := passes_back (r' := v) (hq (G.nbr u ⟨a, haD⟩))
  rw [hu] at hb hb'
  have he1 : (trueEntry G q u).1 = q u := rfl
  simp only [he1, List.append_assoc, List.cons_append, passes_append, passes_cons, hu u, hword, hm]
  exact ⟨hq u, ⟨ha', haD, rfl⟩, hb, hb', trivial⟩
end MobilityMatters.Survey.GatheringGraphs.FaultBudget.SizeCertificate
