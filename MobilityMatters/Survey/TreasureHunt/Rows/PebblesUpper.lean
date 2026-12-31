module

public import MobilityMatters.Survey.TreasureHunt.PebbleModel
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.Nat.Size
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.Logic.Equiv.List
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Treasure hunt guided by pebbles: the upper bound ([Gorain2022Pebble], Theorem 2.1)

Proof of `gorainUpper` of `Survey/TreasureHunt/PebbleModel.lean` (hub task #6469): one oracle and
one deterministic agent, which is told neither `n` nor `Δ` nor `D`, find the treasure of every
connected port-labelled graph within `c (D log Δ + log³ Δ)` edge traversals, with at most
`c D log Δ` pebbles, for one constant `c`.

| Source ([Gorain2022Pebble]) | Lean | Status |
|---|---|---|
| Thm 2.1, p. 22: time `O(D log Δ + log³ Δ)` with `O(D log Δ)` pebbles | `gorainUpper_holds` | PROVED (by the variant of the algorithm below) |
| the number of pebbles, `O(D log Δ)` (§1.2 and the proof) | `Start.put_card` | PROVED |
| §2 pp. 4-5: heavy and light nodes, milestones | `Ctx.B`, `Ctx.nxt`, `Start`, `Start.MS` | DEFINED (changed, see below) |
| §2.0.1 pp. 6-12: placement of the pebbles | `Start.put` | DEFINED (changed, see below) |
| §2.0.2 pp. 12-17: the algorithm of the agent | `hyp`, `hunt`, `phase`, `hunter` | DEFINED (changed, see below) |
| Lemma 2.1, p. 15: reaching the first milestone | part of `hits_hyp` | PROVED for the variant |
| from one milestone to the next | `hits_hunt` | PROVED for the variant |
| the paper's own Algorithms 1-8, literally | none | NOT FORMALISED |

**The algorithm.**  The statement asks for some oracle and some agent, and the proof uses a
simplification of the paper's.  Let `v_0, …, v_D` be a shortest path from the start to the treasure
and call a node heavy when its degree is at least `B = 47 L`, `L = ⌊log₂ Δ⌋ + 1`.

* *Kept from the paper.*  The light nodes of the path carry pebbles, and the agent follows them by
  visiting all neighbours.  A heavy node (a *milestone*) carries in its neighbours a code of the
  ports to the next milestone: all of them when it is near, otherwise the first ones and the last
  three, with pebbles on the light nodes in between.  The first milestone is a node of maximum
  degree at distance at most 3, found by trying all walks; this is the term `log³ Δ`.
* *The start* (declared deviation).  The paper separates the cases H, L-H, L-L-H and L-L-L by
  pebbles on the two neighbours `s(0)`, `s(1)` of the start, and therefore repeats the code five
  times and takes a majority.  Here there are no such pebbles: the agent tries the four hypotheses in
  phases `i = 0, 1, …`, each for at most `2^i` moves, and returns to the start in between
  (`tour`, `hits_dovetail`).  This costs a constant factor.
* *Milestones* (declared deviation) are at least six path nodes apart instead of three, so that one
  argument also covers a first milestone that is not on the path.
* *The code* (declared deviation) is prefix-free, so the agent knows where it ends without
  knowing `Δ` (`enc`, `enc_inj`).
* No case `Δ < 2^10` is needed: without heavy nodes the pebbles lead to the treasure.

**Steps of the proof.**  `Hits` says that a program reaches the treasure within a number of
traversals; every piece of the agent has one lemma (`hits_visits`, `hits_rd`, `hits_expl`,
`hits_detour`, `hits_chase`).  Distances from the start (`lay`) show that pebbles of different
purposes do not disturb each other (`Start.codes`, `Start.only_first`, `Start.only_seg`).
`run_of_hits` is the bridge to the run `pebbleConf` of the model; the state of the agent is the
phase and the views since its start.

The constant proved is `c = 32000000`; it is not optimised.
-/

namespace MobilityMatters.Survey.TreasureHunt.PebblesUpper

open MobilityMatters.Survey.TreasureHunt.Models
open MobilityMatters.Assemble.GraphAgents

/-! ### Ports as natural numbers -/

/-- The start of the hunter. -/
def src (w : GraphAgentInstance) : Fin w.n := w.start ⟨0, w.hteam⟩

/-- The degree of a node. -/
abbrev dg (w : GraphAgentInstance) (v : Fin w.n) : ℕ := w.G.degree v

/-- The neighbour through port `p` (the node itself when `p` is not a port). -/
def nb (w : GraphAgentInstance) (v : Fin w.n) (p : ℕ) : Fin w.n :=
  if h : p < w.G.degree v then w.G.nbr v ⟨p, lt_of_lt_of_le h (w.G.degree_le v)⟩ else v

/-- The port by which the neighbour through port `p` is entered. -/
def rv (w : GraphAgentInstance) (v : Fin w.n) (p : ℕ) : ℕ :=
  if h : p < w.G.degree v then (w.G.rev v ⟨p, lt_of_lt_of_le h (w.G.degree_le v)⟩).val else 0

/-- If `p < dg w v`, then `nb w v p` is adjacent to `v` in `w.H`; that is, port `p` is a genuine port of `v`. -/
theorem nb_adj {w : GraphAgentInstance} {v : Fin w.n} {p : ℕ} (h : p < dg w v) :
    w.H.Adj v (nb w v p) := by
  rw [w.compat]
  exact ⟨⟨p, lt_of_lt_of_le h (w.G.degree_le v)⟩, h, by simp [nb, h]⟩

/-- Every neighbour is reached through a port: if `x` is adjacent to `v` in `w.H`, then some port `p < dg w v` has `nb w v p = x`. -/
theorem exists_port {w : GraphAgentInstance} {v x : Fin w.n} (h : w.H.Adj v x) :
    ∃ p, p < dg w v ∧ nb w v p = x := by
  obtain ⟨p, hp, hx⟩ := (w.compat v x).1 h
  exact ⟨p.val, hp, by simp [nb, hp, hx]⟩

/-- Distinct ports `p` and `q` of `v`, both below `dg w v`, lead to distinct neighbours: if `nb w v p = nb w v q`, then `p = q`. -/
theorem nb_inj {w : GraphAgentInstance} {v : Fin w.n} {p q : ℕ} (hp : p < dg w v)
    (hq : q < dg w v) (h : nb w v p = nb w v q) : p = q := by
  by_contra hne
  have := w.G.nbr_inj v ⟨p, lt_of_lt_of_le hp (w.G.degree_le v)⟩
    ⟨q, lt_of_lt_of_le hq (w.G.degree_le v)⟩ hp hq (by simpa using hne)
  apply this
  simpa [nb, hp, hq] using h

/-- If `p < dg w v`, then the return port `rv w v p` is below the degree of the neighbour reached through `p`, so it is a genuine port there. -/
theorem rv_lt {w : GraphAgentInstance} {v : Fin w.n} {p : ℕ} (h : p < dg w v) :
    rv w v p < dg w (nb w v p) := by
  have := w.G.rev_valid v ⟨p, lt_of_lt_of_le h (w.G.degree_le v)⟩ h
  simpa [nb, rv, h] using this

/-- If `p < dg w v`, then going from `v` through port `p` and then back through the return port `rv w v p` returns to `v`. -/
theorem nb_rv {w : GraphAgentInstance} {v : Fin w.n} {p : ℕ} (h : p < dg w v) :
    nb w (nb w v p) (rv w v p) = v := by
  have h1 := w.G.rev_spec v ⟨p, lt_of_lt_of_le h (w.G.degree_le v)⟩ h
  have h2 := rv_lt h
  unfold nb at h2 ⊢
  simp only [h, dite_true] at h2 ⊢
  simp only [h2, dite_true]
  simpa [rv, h] using h1

/-- If `p < dg w v`, then taking port `p` from `v` with entry `e` moves to `nb w v p` and enters it by `rv w v p`. -/
theorem pebbleMove_some {w : GraphAgentInstance} {v : Fin w.n} {e : Option ℕ} {p : ℕ}
    (h : p < dg w v) : pebbleMove w v e (some p) = (nb w v p, some (rv w v p)) := by
  simp [pebbleMove, nb, rv, h]

/-! ### Programs of the agent -/

/-- A program of the agent: stop, or leave by a port and go on with the view after the move. -/
inductive Prog where
  /-- the program ends -/
  | done : Prog
  /-- leave by port `p`, and continue with the view at the node reached -/
  | move (p : ℕ) (k : OracleView → Prog) : Prog

/-- The view at `v`, entered by `e`, when `f` marks the nodes with a pebble. -/
def vw (w : GraphAgentInstance) (f : Fin w.n → Bool) (v : Fin w.n) (e : Option ℕ) : OracleView :=
  ⟨w.G.degree v, e, f v⟩

/-- `Hits w f Q n i P v e`: the agent at `v` (entered by `e`) that runs `P`, and then the programs
`Q (i+1)`, `Q (i+2)`, …, is at the treasure after at most `n` edge traversals. -/
inductive Hits (w : GraphAgentInstance) (f : Fin w.n → Bool) (Q : ℕ → OracleView → Prog) :
    ℕ → ℕ → Prog → Fin w.n → Option ℕ → Prop where
  | here {n i P v e} : v = w.treasure → Hits w f Q n i P v e
  | move {n i p k v e} : p < dg w v →
      Hits w f Q n i (k (vw w f (nb w v p) (some (rv w v p)))) (nb w v p) (some (rv w v p)) →
      Hits w f Q (n + 1) i (.move p k) v e
  | next {n i v e} : Hits w f Q n (i + 1) (Q (i + 1) (vw w f v e)) v e → Hits w f Q n i .done v e

section Pieces

variable {w : GraphAgentInstance} {f : Fin w.n → Bool} {Q : ℕ → OracleView → Prog} {i : ℕ}

/-- Widening the traversal budget preserves a hit: if the run reaches the treasure within `n` traversals and `n ≤ m`, then it does so within `m` traversals, with the same program `P`, starting node `v`, entry `e`, phase `i`, and continuation `Q`. -/
theorem Hits.mono {n m i : ℕ} {P : Prog} {v : Fin w.n} {e : Option ℕ}
    (h : Hits w f Q n i P v e) (hm : n ≤ m) : Hits w f Q m i P v e := by
  induction h generalizing m with
  | here h => exact .here h
  | move hp _ ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact .move hp (ih (by omega))
  | next _ ih => exact .next (ih hm)

/-- One step out through a port and back. -/
theorem Hits.probe {n p : ℕ} {k : OracleView → Prog} {v : Fin w.n} {e : Option ℕ}
    (hp : p < dg w v)
    (h : ∀ e, Hits w f Q n i (k (vw w f (nb w v p) (some (rv w v p)))) v e) :
    Hits w f Q (n + 2) i (.move p fun y => .move (y.entry.getD 0) fun _ => k y) v e := by
  refine .move hp (.move (by simpa [vw] using rv_lt hp) ?_)
  simp only [vw, Option.getD_some]
  rw [nb_rv hp]
  exact h _

/-! #### Visiting neighbours -/

/-- Visit the neighbours through the ports of the list, and collect the pebble bits. -/
def visits : List ℕ → List Bool → (List Bool → Prog) → Prog
  | [], acc, K => K acc
  | p :: l, acc, K =>
    .move p fun y => .move (y.entry.getD 0) fun _ => visits l (acc ++ [y.pebble]) K

/-- If every port in `l` is below `dg w v`, and `K` applied to `acc` followed by the pebble bits of the neighbours through the ports in `l`, in order, hits within `n` traversals for every entry `e`, then visiting the ports in `l` and returning after each one, starting from `v`, hits within `n + 2 * l.length` traversals. The accumulated list is `acc`. -/
theorem hits_visits {n : ℕ} {K : List Bool → Prog} {v : Fin w.n} (l : List ℕ) (acc : List Bool)
    (hl : ∀ p ∈ l, p < dg w v)
    (h : ∀ e, Hits w f Q n i (K (acc ++ l.map fun p => f (nb w v p))) v e) (e : Option ℕ) :
    Hits w f Q (n + 2 * l.length) i (visits l acc K) v e := by
  induction l generalizing acc e with
  | nil => simpa [visits] using h e
  | cons p l ih =>
    have := Hits.probe (f := f) (Q := Q) (i := i) (e := e) (n := n + 2 * l.length)
      (k := fun y => visits l (acc ++ [y.pebble]) K) (hl p (by simp))
      (fun e => ih (acc ++ [f (nb w v p)]) (fun q hq => hl q (by simp [hq]))
        (fun e => by simpa using h e) e)
    exact this.mono (by simp; omega)

/-- The first port with a pebble behind it, other than the entry port. -/
def mark (ex : Option ℕ) (bits : List Bool) : Option ℕ :=
  (List.range bits.length).find? fun p => bits.getD p false && decide (some p ≠ ex)

/-- If every port `p < d` with `g p = true` is the entry port `ex`, then `mark` finds no port in the bit list obtained by mapping `g` over `List.range d`. -/
theorem mark_none {ex : Option ℕ} {d : ℕ} {g : ℕ → Bool}
    (h : ∀ p < d, g p = true → ex = some p) : mark ex ((List.range d).map g) = none := by
  unfold mark
  rw [List.find?_eq_none]
  intro p hp
  have hp : p < d := by simpa using hp
  have := h p hp
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp]
  simp only [Option.map_some, Option.getD_some, Bool.and_eq_true, decide_eq_true_eq, not_and,
    not_not]
  intro hg
  exact (this hg).symm

/-- If `q < d`, `g q = true`, `ex ≠ some q`, and every port `p < d` with `g p = true` is either `q` or the entry port `ex`, then `mark` returns `some q` on the bit list obtained by mapping `g` over `List.range d`. -/
theorem mark_some {ex : Option ℕ} {d q : ℕ} {g : ℕ → Bool} (hq : q < d) (hg : g q = true)
    (hex : ex ≠ some q) (h : ∀ p < d, g p = true → p = q ∨ ex = some p) :
    mark ex ((List.range d).map g) = some q := by
  have key : ∀ p < d, ((((List.range d).map g).getD p false && decide (some p ≠ ex)) = true ↔
      p = q) := by
    intro p hp
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp]
    simp only [Option.map_some, Option.getD_some, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩
      rcases h p hp h1 with h | h
      · exact h
      · exact absurd h.symm h2
    · rintro rfl
      exact ⟨hg, fun h => hex h.symm⟩
  unfold mark
  cases hc : (List.range ((List.range d).map g).length).find? fun p =>
      ((List.range d).map g).getD p false && decide (some p ≠ ex) with
  | none =>
    rw [List.find?_eq_none] at hc
    exact absurd ((key q hq).2 rfl) (hc q (by simpa using hq))
  | some p =>
    have h1 := List.find?_some hc
    have h2 := List.mem_of_find?_eq_some hc
    have h2 : p < d := by simpa using h2
    rw [(key p h2).1 h1]

/-- Follow the pebbles: visit all neighbours, go to the one with a pebble (not back), and repeat;
continue with `K` when there is none. -/
def chase : ℕ → OracleView → (OracleView → Prog) → Prog
  | 0, y, K => K y
  | F + 1, y, K => visits (List.range y.deg) [] fun bits =>
      match mark y.entry bits with
      | none => K y
      | some p => .move p fun z => chase F z K

/-! #### The code -/

/-- A prefix-free code of bit strings: every bit is announced by `true`. -/
def pc : List Bool → List Bool
  | [] => [false]
  | b :: l => true :: b :: pc l

/-- The code `pc` is prefix-free in the sense that equality of concatenations `pc l ++ x = pc m ++ y` forces `l = m` and `x = y`. -/
theorem pc_inj (l m x y : List Bool) (h : pc l ++ x = pc m ++ y) : l = m ∧ x = y := by
  induction l generalizing m with
  | nil => cases m <;> simp_all [pc]
  | cons b l ih =>
    cases m with
    | nil => simp [pc] at h
    | cons c m =>
      simp only [pc, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := ih m h.2
      exact ⟨by rw [h.1, h1], h2⟩

/-- The code `pc l` has length `2 * l.length + 1`. -/
theorem pc_length (l : List Bool) : (pc l).length = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [pc, ih]; omega

/-- The binary expansion `Nat.bits` is injective: if `n.bits = m.bits`, then `n = m`. -/
theorem bits_inj {n m : ℕ} (h : n.bits = m.bits) : n = m := by
  have key : ∀ k : ℕ, k.bits.foldr (fun b r => Nat.bit b r) 0 = k := by
    intro k
    induction k using Nat.binaryRec' with
    | zero => simp
    | bit b n hn ih => rw [Nat.bits_append_bit n b hn]; simp [ih]
  rw [← key n, ← key m, h]

/-- A prefix-free code of lists of numbers. -/
def lc : List ℕ → List Bool
  | [] => [false]
  | n :: l => true :: (pc n.bits ++ lc l)

/-- The code `lc` is prefix-free in the sense that equality of concatenations `lc l ++ x = lc m ++ y` forces `l = m` and `x = y`. -/
theorem lc_inj (l m : List ℕ) (x y : List Bool) (h : lc l ++ x = lc m ++ y) : l = m ∧ x = y := by
  induction l generalizing m with
  | nil => cases m <;> simp_all [lc]
  | cons b l ih =>
    cases m with
    | nil => simp [lc] at h
    | cons c m =>
      simp only [lc, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
      obtain ⟨h1, h2⟩ := pc_inj _ _ _ _ h
      obtain ⟨h3, h4⟩ := ih m h2
      exact ⟨by rw [bits_inj h1, h3], h4⟩

/-- If every entry `n` of `l` satisfies `n < 2 ^ L`, then the code `lc l` has length at most `l.length * (2 * L + 2) + 1`. -/
theorem lc_length {L : ℕ} (l : List ℕ) (h : ∀ n ∈ l, n < 2 ^ L) :
    (lc l).length ≤ l.length * (2 * L + 2) + 1 := by
  induction l with
  | nil => simp [lc]
  | cons n l ih =>
    have h1 := ih fun m hm => h m (by simp [hm])
    have h2 : n.bits.length ≤ L := by
      rw [Nat.size_eq_bits_len]; exact Nat.size_le.2 (h n (by simp))
    simp only [lc, List.length_cons, List.length_append, pc_length]
    rw [Nat.add_mul]
    omega

/-- What a milestone tells the agent: ports to follow, whether to follow pebbles then, and ports
to follow after the last pebble. -/
abbrev Msg := List ℕ × Bool × List ℕ

/-- The code of a message. -/
def enc (M : Msg) : List Bool := lc M.1 ++ (M.2.1 :: lc M.2.2)

/-- The message code `enc` is prefix-free in the sense that equality of concatenations `enc M ++ x = enc N ++ y` forces `M = N` and `x = y`. -/
theorem enc_inj (M N : Msg) (x y : List Bool) (h : enc M ++ x = enc N ++ y) : M = N ∧ x = y := by
  obtain ⟨a, b, c⟩ := M
  obtain ⟨a', b', c'⟩ := N
  simp only [enc, List.append_assoc, List.cons_append] at h
  obtain ⟨h1, h2⟩ := lc_inj _ _ _ _ h
  simp only [List.cons.injEq] at h2
  obtain ⟨h3, h4⟩ := lc_inj _ _ _ _ h2.2
  exact ⟨by rw [h1, h2.1, h3], h4⟩

open Classical in
/-- Read the pebble bits of the neighbours in the order of the ports until they are the code of a
message. -/
noncomputable def rd : ℕ → List Bool → (Msg → Prog) → Prog
  | 0, _, _ => .done
  | F + 1, acc, K =>
    if h : ∃ M, enc M = acc then K h.choose else
      .move acc.length fun y => .move (y.entry.getD 0) fun _ => rd F (acc ++ [y.pebble]) K

/-- The neighbours of `v` carry the code of `M`. -/
def Codes (w : GraphAgentInstance) (f : Fin w.n → Bool) (v : Fin w.n) (M : Msg) : Prop :=
  (enc M).length ≤ dg w v ∧ ∀ j (hj : j < (enc M).length), f (nb w v j) = (enc M)[j]

/-- If the neighbours of `v` carry the code of `M` (`hc : Codes w f v M`), `K M` hits within `n` traversals from `v` for every entry `e`, the accumulated bits `acc` followed by the remaining bits `r` form `enc M` (`hr : acc ++ r = enc M`), and `r.length < F`, then reading with fuel `F` from `acc` (`rd F acc K`) hits within `n + 2 * r.length` traversals from `v` entered by `e`. -/
theorem hits_rd {n : ℕ} {K : Msg → Prog} {v : Fin w.n} {M : Msg} (hc : Codes w f v M)
    (h : ∀ e, Hits w f Q n i (K M) v e) (r : List Bool) (F : ℕ) (acc : List Bool)
    (hr : acc ++ r = enc M) (hF : r.length < F) (e : Option ℕ) :
    Hits w f Q (n + 2 * r.length) i (rd F acc K) v e := by
  induction r generalizing F acc e with
  | nil =>
    obtain ⟨F, rfl⟩ : ∃ m', F = m' + 1 := ⟨F - 1, by simp at hF; omega⟩
    have hx : ∃ M, enc M = acc := ⟨M, by simpa using hr.symm⟩
    have : hx.choose = M := by
      refine (enc_inj _ _ [] [] ?_).1
      rw [hx.choose_spec]; simpa using hr
    simp only [rd, hx, dite_true, this]
    simpa using h e
  | cons b r ih =>
    obtain ⟨F, rfl⟩ : ∃ m', F = m' + 1 := ⟨F - 1, by simp at hF; omega⟩
    have hx : ¬ ∃ M, enc M = acc := by
      rintro ⟨N, hN⟩
      have := (enc_inj N M (b :: r) [] (by rw [hN]; simpa using hr)).2
      simp at this
    have hlen : acc.length < (enc M).length := by rw [← hr]; simp
    have hb : f (nb w v acc.length) = b := by
      rw [hc.2 _ hlen]; simp [← hr]
    simp only [rd, hx, dite_false]
    have := Hits.probe (f := f) (Q := Q) (i := i) (e := e) (n := n + 2 * r.length)
      (k := fun y => rd F (acc ++ [y.pebble]) K) (hlen.trans_le hc.1)
      (fun e => ih F (acc ++ [f (nb w v acc.length)]) (by rw [hb]; simpa using hr)
        (by simp at hF; omega) e)
    exact this.mono (by simp; omega)

/-! #### Walks along ports -/

/-- Leave by the ports of the list, one after the other. -/
def walk : List ℕ → OracleView → (OracleView → Prog) → Prog
  | [], y, K => K y
  | p :: l, _, K => .move p fun z => walk l z K

/-- The list is a list of ports that can be followed from `v`. -/
def WalkOk (w : GraphAgentInstance) : List ℕ → Fin w.n → Prop
  | [], _ => True
  | p :: l, v => p < dg w v ∧ WalkOk w l (nb w v p)

/-- The node reached from `v` along the ports of the list. -/
def endp (w : GraphAgentInstance) : List ℕ → Fin w.n → Fin w.n
  | [], v => v
  | p :: l, v => endp w l (nb w v p)

/-- Appending a port to a walkable list: if `l` can be followed from `v` (`WalkOk w l v`) and `p` is below the degree of the node reached along `l` (`endp w l v`), then `l ++ [p]` can be followed from `v` and reaches `nb w (endp w l v) p`. -/
theorem walkOk_snoc {l : List ℕ} {p : ℕ} {v : Fin w.n} (h : WalkOk w l v)
    (hp : p < dg w (endp w l v)) :
    WalkOk w (l ++ [p]) v ∧ endp w (l ++ [p]) v = nb w (endp w l v) p := by
  induction l generalizing v with
  | nil => exact ⟨⟨hp, trivial⟩, rfl⟩
  | cons q l ih => exact ⟨⟨h.1, (ih h.2 hp).1⟩, (ih h.2 hp).2⟩

/-- Follow the ports, read the code at the end, and come back. -/
noncomputable def detour : List ℕ → OracleView → (Msg → Prog) → Prog
  | [], y, K => rd (y.deg + 1) [] K
  | p :: l, _, K => .move p fun z => detour l z fun M => .move (z.entry.getD 0) fun _ => K M

/-- If `y.deg = dg w v`, `l` can be followed from `v`, the node reached along `l` carries the code of `M` (`hc : Codes w f (endp w l v) M`), and `K M` hits within `n` traversals from `v` for every entry `e`, then the detour `detour l y K` (follow `l`, read the code, return) hits within `n + 2 * l.length + 2 * (enc M).length` traversals from `v` entered by `e`. -/
theorem hits_detour {n : ℕ} {M : Msg} (l : List ℕ) (v : Fin w.n) (y : OracleView)
    (K : Msg → Prog) (hy : y.deg = dg w v) (hl : WalkOk w l v) (hc : Codes w f (endp w l v) M)
    (h : ∀ e, Hits w f Q n i (K M) v e) (e : Option ℕ) :
    Hits w f Q (n + 2 * l.length + 2 * (enc M).length) i (detour l y K) v e := by
  induction l generalizing v y K n e with
  | nil =>
    have := hits_rd hc h (enc M) (y.deg + 1) [] rfl (by have := hc.1; simp only [endp] at this; omega) e
    exact this.mono (by simp)
  | cons p l ih =>
    have h1 := ih (n := n + 1) (nb w v p) (vw w f (nb w v p) (some (rv w v p)))
      (fun M => .move ((vw w f (nb w v p) (some (rv w v p))).entry.getD 0) fun _ => K M)
      rfl hl.2 hc (fun e => .move (by simpa [vw] using rv_lt hl.1) (by
        simp only [vw, Option.getD_some]
        rw [nb_rv hl.1]
        exact h _)) (some (rv w v p))
    exact (Hits.move hl.1 h1).mono (by simp; omega)

/-! #### Exploring all walks of a given length -/

/-- The best walk seen so far, with the degree of its end. -/
abbrev Best := List ℕ × ℕ

/-- Run the body for every port of the list. -/
def each : List ℕ → (ℕ → Best → (Best → Prog) → Prog) → Best → (Best → Prog) → Prog
  | [], _, acc, K => K acc
  | p :: l, body, acc, K => body p acc fun acc' => each l body acc' K

/-- Explore all walks of `r` moves, and continue with the first one whose end has the greatest
degree. -/
def expl : ℕ → List ℕ → OracleView → Best → (Best → Prog) → Prog
  | 0, σ, y, acc, K => K (if acc.2 < y.deg then (σ, y.deg) else acc)
  | r + 1, σ, y, acc, K => each (List.range y.deg) (fun p acc k =>
      .move p fun z => expl r (σ ++ [p]) z acc fun acc' =>
        .move (z.entry.getD 0) fun _ => k acc') acc K

/-- The result of `expl`, computed on the graph. -/
def bst (w : GraphAgentInstance) : ℕ → List ℕ → Fin w.n → Best → Best
  | 0, σ, v, acc => if acc.2 < dg w v then (σ, dg w v) else acc
  | r + 1, σ, v, acc =>
    (List.range (dg w v)).foldl (fun acc p => bst w r (σ ++ [p]) (nb w v p) acc) acc

/-- The cost of exploring all walks of `r` moves when the degrees are at most `B`. -/
def ec (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => B * (2 + ec B r)

/-- The nodes within fewer than `r` moves of `v` have degree at most `B`. -/
def LightIn (w : GraphAgentInstance) (B : ℕ) : ℕ → Fin w.n → Prop
  | 0, _ => True
  | r + 1, v => dg w v ≤ B ∧ ∀ p < dg w v, LightIn w B r (nb w v p)

/-- Running `body` over the ports of `l`: if `body p acc k` hits within `n + c` traversals whenever `k (g acc p)` hits within `n` traversals, for every `p ∈ l`, every `acc`, `n` and `k`, and `K (l.foldl g acc)` hits within `n` traversals for every entry `e`, then `each l body acc K` hits within `n + l.length * c` traversals from `v` entered by `e`. -/
theorem hits_each {n c : ℕ} {v : Fin w.n} {body : ℕ → Best → (Best → Prog) → Prog}
    {g : Best → ℕ → Best} {K : Best → Prog} (l : List ℕ) (acc : Best)
    (hb : ∀ p ∈ l, ∀ (acc : Best) (n : ℕ) (k : Best → Prog),
      (∀ e, Hits w f Q n i (k (g acc p)) v e) → ∀ e, Hits w f Q (n + c) i (body p acc k) v e)
    (h : ∀ e, Hits w f Q n i (K (l.foldl g acc)) v e) (e : Option ℕ) :
    Hits w f Q (n + l.length * c) i (each l body acc K) v e := by
  induction l generalizing acc e with
  | nil => simpa [each] using h e
  | cons p l ih =>
    have := hb p (by simp) acc (n + l.length * c) (fun acc' => each l body acc' K)
      (fun e => ih (g acc p) (fun q hq => hb q (by simp [hq])) h e) e
    refine this.mono ?_
    simp only [List.length_cons, Nat.add_mul]
    omega

/-- If `y.deg = dg w v`, all nodes within fewer than `r` moves of `v` have degree at most `B` (`LightIn w B r v`), and `K (bst w r σ v acc)` hits within `n` traversals for every entry `e`, then exploring all walks of `r` moves (`expl r σ y acc K`) hits within `n + ec B r` traversals from `v` entered by `e`. -/
theorem hits_expl {B : ℕ} (r : ℕ) {n : ℕ} (σ : List ℕ) (v : Fin w.n) (y : OracleView) (acc : Best)
    (K : Best → Prog) (hy : y.deg = dg w v) (hB : LightIn w B r v)
    (h : ∀ e, Hits w f Q n i (K (bst w r σ v acc)) v e) (e : Option ℕ) :
    Hits w f Q (n + ec B r) i (expl r σ y acc K) v e := by
  induction r generalizing σ v y acc K n e with
  | zero => simpa [expl, bst, hy, ec] using h e
  | succ r ih =>
    have := hits_each (f := f) (Q := Q) (i := i) (n := n) (c := 2 + ec B r) (v := v) (K := K)
      (body := fun p acc k => .move p fun z => expl r (σ ++ [p]) z acc fun acc' =>
        .move (z.entry.getD 0) fun _ => k acc')
      (g := fun acc p => bst w r (σ ++ [p]) (nb w v p) acc)
      (List.range (dg w v)) acc (by
        intro p hp acc n k hk e
        have hp : p < dg w v := by simpa using hp
        have h1 := ih (n := n + 1) (σ ++ [p]) (nb w v p) (vw w f (nb w v p) (some (rv w v p))) acc
          (fun acc' => .move ((vw w f (nb w v p) (some (rv w v p))).entry.getD 0) fun _ => k acc')
          rfl (hB.2 p hp) (fun e => .move (by simpa [vw] using rv_lt hp) (by
            simp only [vw, Option.getD_some]
            rw [nb_rv hp]
            exact hk _)) (some (rv w v p))
        exact (Hits.move hp h1).mono (by omega)) h e
    simp only [expl, hy]
    refine this.mono ?_
    simp only [List.length_range, ec]
    have := Nat.mul_le_mul_right (2 + ec B r) hB.1
    omega

/-- A recorded walk is empty, or a real walk of `m` moves with the recorded degree at its end. -/
def BestOk (w : GraphAgentInstance) (m : ℕ) (v : Fin w.n) (b : Best) : Prop :=
  b.2 = 0 ∨ (WalkOk w b.1 v ∧ b.1.length = m ∧ dg w (endp w b.1 v) = b.2)

/-- If `σ` can be followed from `u` and reaches `v`, `σ.length + r = m`, and `acc` is a valid recorded walk of length `m` from `u` (`BestOk w m u acc`), then `bst w r σ v acc` is such a valid recorded walk, its degree component is at least `acc.2`, and every walk `τ` of length `r` from `v` ends at a node whose degree is at most that degree component. -/
theorem bst_spec {m : ℕ} {u : Fin w.n} (r : ℕ) (σ : List ℕ) (v : Fin w.n) (acc : Best)
    (h1 : WalkOk w σ u) (h2 : endp w σ u = v) (h3 : σ.length + r = m) (h4 : BestOk w m u acc) :
    BestOk w m u (bst w r σ v acc) ∧ acc.2 ≤ (bst w r σ v acc).2 ∧
      ∀ τ, WalkOk w τ v → τ.length = r → dg w (endp w τ v) ≤ (bst w r σ v acc).2 := by
  induction r generalizing σ v acc with
  | zero =>
    simp only [bst]
    split
    · rename_i hlt
      refine ⟨.inr ⟨h1, by simpa using h3, by simp [h2]⟩, hlt.le, ?_⟩
      intro τ _ hτ
      rw [List.length_eq_zero_iff.1 hτ]; exact le_rfl
    · rename_i hlt
      refine ⟨h4, le_rfl, ?_⟩
      intro τ _ hτ
      rw [List.length_eq_zero_iff.1 hτ]; simpa [endp] using hlt
  | succ r ih =>
    have key : ∀ (l : List ℕ) (acc : Best), (∀ p ∈ l, p < dg w v) → BestOk w m u acc →
        let b := l.foldl (fun acc p => bst w r (σ ++ [p]) (nb w v p) acc) acc
        BestOk w m u b ∧ acc.2 ≤ b.2 ∧ ∀ p ∈ l, ∀ τ, WalkOk w τ (nb w v p) → τ.length = r →
          dg w (endp w τ (nb w v p)) ≤ b.2 := by
      intro l
      induction l with
      | nil => intro acc _ h; exact ⟨h, le_rfl, by simp⟩
      | cons p l ihl =>
        intro acc hl hacc
        have hp := hl p (by simp)
        have hs := walkOk_snoc h1 (p := p) (by rw [h2]; exact hp)
        rw [h2] at hs
        obtain ⟨a1, a2, a3⟩ := ih (σ ++ [p]) (nb w v p) acc hs.1 hs.2 (by simp; omega) hacc
        obtain ⟨b1, b2, b3⟩ := ihl _ (fun q hq => hl q (by simp [hq])) a1
        refine ⟨b1, a2.trans b2, ?_⟩
        intro q hq τ hτ hlen
        rcases List.mem_cons.1 hq with rfl | hq
        · exact (a3 τ hτ hlen).trans b2
        · exact b3 q hq τ hτ hlen
    obtain ⟨b1, b2, b3⟩ := key (List.range (dg w v)) acc (by simp) h4
    refine ⟨b1, b2, ?_⟩
    rintro (_ | ⟨p, τ⟩) hτ hlen
    · simp at hlen
    · exact b3 p (by simpa using hτ.1) τ hτ.2 (by simpa using hlen)

/-! #### The hunt along the path -/

/-- Follow the pebbles when `b` holds. -/
def opt (b : Bool) (F : ℕ) (y : OracleView) (K : OracleView → Prog) : Prog :=
  if b then chase F y K else K y

/-- The hunt from a base node whose message is known: follow the message to the next milestone,
read its message, and repeat. -/
noncomputable def hunt (F : ℕ) : ℕ → Msg → OracleView → Prog
  | 0, _, _ => .done
  | n + 1, M, y => walk M.1 y fun y1 => opt M.2.1 F y1 fun y2 => walk M.2.2 y2 fun y3 =>
      rd (y3.deg + 1) [] fun M' => hunt F n M' y3

/-- The `r`-th hypothesis on the start: the first milestone is `r < 3` moves away, or (`r = 3`)
three moves away from the last pebble. -/
noncomputable def hyp (r F : ℕ) (x : OracleView) : Prog :=
  opt (decide (r = 3)) F x fun y => expl r [] y ([], 0) fun b => detour b.1 y fun M => hunt F F M y

/-! #### Budgets -/

/-- Go back along the ports of the stack. -/
def back : List ℕ → Prog → Prog
  | [], K => K
  | q :: s, K => .move q fun _ => back s K

/-- Run a program for at most `b` moves, return, and continue. -/
def tour : ℕ → Prog → OracleView → List ℕ → Prog → Prog
  | 0, _, _, s, K => back s K
  | _ + 1, .done, _, s, K => back s K
  | b + 1, .move p k, x, s, K =>
    if p < x.deg then .move p fun y => tour b (k y) y (y.entry.getD 0 :: s) K else back s K

/-- If `s` can be followed from `v` and reaches `u` (`endp w s v = u`), and `K` hits within `m` traversals from `u` for every entry `e`, then going back along `s` (`back s K`) hits within `m + s.length` traversals from `v` entered by `e`. -/
theorem hits_back {m : ℕ} {K : Prog} {u : Fin w.n} (s : List ℕ) (v : Fin w.n) (hs : WalkOk w s v)
    (he : endp w s v = u) (h : ∀ e, Hits w f Q m i K u e) (e : Option ℕ) :
    Hits w f Q (m + s.length) i (back s K) v e := by
  induction s generalizing v e with
  | nil => subst he; exact h e
  | cons q s ih => exact Hits.move hs.1 (ih _ hs.2 he _)

/-- A hunt that succeeds within the budget succeeds in the tour. -/
theorem hits_tour_of_hits {n j : ℕ} {P : Prog} {v : Fin w.n} {e : Option ℕ}
    (h : Hits w f (fun _ _ => .done) n j P v e) :
    ∀ (b : ℕ) (x : OracleView) (s : List ℕ) (K : Prog), n ≤ b → x.deg = dg w v →
      Hits w f Q n i (tour b P x s K) v e := by
  induction h with
  | here h => intros; exact .here h
  | move hp _ ih =>
    intro b x s K hb hx
    obtain ⟨b, rfl⟩ : ∃ m', b = m' + 1 := ⟨b - 1, by omega⟩
    simp only [tour, hx, hp, ite_true]
    exact .move hp (ih b _ _ K (by omega) rfl)
  | next _ ih => exact ih

/-- Any other tour returns within twice its budget. -/
theorem hits_tour {m : ℕ} {K : Prog} {u : Fin w.n} (h : ∀ e, Hits w f Q m i K u e) (b : ℕ)
    (P : Prog) (x : OracleView) (s : List ℕ) (v : Fin w.n) (hx : x.deg = dg w v)
    (hs : WalkOk w s v) (he : endp w s v = u) (e : Option ℕ) :
    Hits w f Q (m + 2 * b + s.length) i (tour b P x s K) v e := by
  induction b generalizing P x s v e with
  | zero => exact (hits_back s v hs he h e).mono (by omega)
  | succ b ih =>
    cases P with
    | done => exact (hits_back s v hs he h e).mono (by omega)
    | move p k =>
      simp only [tour, hx]
      split
      · rename_i hp
        have h1 := ih (k (vw w f (nb w v p) (some (rv w v p)))) (vw w f (nb w v p) (some (rv w v p)))
          (rv w v p :: s) (nb w v p) rfl ⟨rv_lt hp, by rw [nb_rv hp]; exact hs⟩
          (by simp only [endp]; rw [nb_rv hp]; exact he) (some (rv w v p))
        exact (Hits.move hp h1).mono (by simp; omega)
      · exact (hits_back s v hs he h e).mono (by omega)

end Pieces

/-- Phase `i` of the agent: the four hypotheses, each with budget `2 ^ i`. -/
noncomputable def phase (i : ℕ) (x : OracleView) : Prog :=
  let x0 : OracleView := ⟨x.deg, none, x.pebble⟩
  tour (2 ^ i) (hyp 0 (2 ^ i) x0) x0 [] <| tour (2 ^ i) (hyp 1 (2 ^ i) x0) x0 [] <|
    tour (2 ^ i) (hyp 2 (2 ^ i) x0) x0 [] <| tour (2 ^ i) (hyp 3 (2 ^ i) x0) x0 [] .done

section Dovetail

variable {w : GraphAgentInstance} {f : Fin w.n → Bool}

/-- A phase without a sufficient budget returns to the start. -/
theorem hits_phase_skip {m i : ℕ} {v : Fin w.n} (e : Option ℕ)
    (h : ∀ e, Hits w f phase m (i + 1) (phase (i + 1) (vw w f v e)) v e) :
    Hits w f phase (m + 8 * 2 ^ i) i (phase i (vw w f v e)) v e := by
  have h0 : ∀ e, Hits w f phase m i .done v e := fun e => .next (h e)
  have h3 := hits_tour h0 (2 ^ i) (hyp 3 (2 ^ i) ⟨dg w v, none, f v⟩) ⟨dg w v, none, f v⟩ [] v rfl
    trivial rfl
  have h2 := hits_tour h3 (2 ^ i) (hyp 2 (2 ^ i) ⟨dg w v, none, f v⟩) ⟨dg w v, none, f v⟩ [] v rfl
    trivial rfl
  have h1 := hits_tour h2 (2 ^ i) (hyp 1 (2 ^ i) ⟨dg w v, none, f v⟩) ⟨dg w v, none, f v⟩ [] v rfl
    trivial rfl
  have := hits_tour h1 (2 ^ i) (hyp 0 (2 ^ i) ⟨dg w v, none, f v⟩) ⟨dg w v, none, f v⟩ [] v rfl
    trivial rfl e
  exact this.mono (by simp only [List.length_nil]; omega)

/-- A phase whose budget suffices for the right hypothesis finds the treasure. -/
theorem hits_phase_find {n i r : ℕ} {v : Fin w.n} (e : Option ℕ) (hr : r ≤ 3) (hn : n ≤ 2 ^ i)
    (h : ∀ e, Hits w f (fun _ _ => .done) n 0 (hyp r (2 ^ i) ⟨dg w v, none, f v⟩) v e) :
    Hits w f phase (8 * 2 ^ i) i (phase i (vw w f v e)) v e := by
  have hit : ∀ K e, Hits w f phase n i
      (tour (2 ^ i) (hyp r (2 ^ i) ⟨dg w v, none, f v⟩) ⟨dg w v, none, f v⟩ [] K) v e :=
    fun K e => hits_tour_of_hits (h e) _ _ _ _ hn rfl
  have skip : ∀ {m K} q, (∀ e, Hits w f phase m i K v e) → ∀ e, Hits w f phase (m + 2 * 2 ^ i) i
      (tour (2 ^ i) (hyp q (2 ^ i) ⟨dg w v, none, f v⟩) ⟨dg w v, none, f v⟩ [] K) v e :=
    fun q hK e => (hits_tour hK (2 ^ i) (hyp q (2 ^ i) ⟨dg w v, none, f v⟩) ⟨dg w v, none, f v⟩ []
      v rfl trivial rfl e).mono (by simp)
  obtain rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  · exact (hit _ e).mono (by omega)
  · exact (skip 0 (hit _) e).mono (by omega)
  · exact (skip 0 (skip 1 (hit _)) e).mono (by omega)
  · exact (skip 0 (skip 1 (skip 2 (hit _))) e).mono (by omega)

/-- **Dovetailing**: the agent finds the treasure within `32 N` traversals when one hypothesis
does so within `N ≥ 1`, for every fuel `F ≥ N`. -/
theorem hits_dovetail {N r : ℕ} {v : Fin w.n} (hN : 1 ≤ N) (hr : r ≤ 3)
    (h : ∀ F, N ≤ F → ∀ e, Hits w f (fun _ _ => .done) N 0 (hyp r F ⟨dg w v, none, f v⟩) v e)
    (e : Option ℕ) : Hits w f phase (32 * N) 0 (phase 0 (vw w f v e)) v e := by
  obtain ⟨I, h1, h2⟩ : ∃ I, N ≤ 2 ^ I ∧ 2 ^ I ≤ 2 * N := by
    refine ⟨Nat.log 2 N + 1, (Nat.lt_pow_succ_log_self (by norm_num) N).le, ?_⟩
    have := Nat.pow_log_le_self 2 (x := N) (by omega)
    rw [pow_succ]; omega
  have key : ∀ d j, j + d = I → ∀ e,
      Hits w f phase (16 * 2 ^ I - 8 * 2 ^ j) j (phase j (vw w f v e)) v e := by
    intro d
    induction d with
    | zero =>
      intro j hj e
      obtain rfl : j = I := by omega
      exact (hits_phase_find e hr h1 (h _ h1)).mono (by omega)
    | succ d ih =>
      intro j hj e
      refine (hits_phase_skip e (ih (j + 1) (by omega))).mono ?_
      have : 2 ^ (j + 1) ≤ 2 ^ I := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ] at this ⊢
      omega
  exact (key I 0 (by omega) e).mono (by omega)

end Dovetail

/-! ### The agent -/

/-- Views are triples. -/
def viewEquiv : OracleView ≃ ℕ × Option ℕ × Bool where
  toFun x := (x.deg, x.entry, x.pebble)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Encodable OracleView := Encodable.ofEquiv _ viewEquiv

/-- The rest of a program after the views of the list. -/
def feed : Prog → List OracleView → Prog
  | P, [] => P
  | .move _ k, x :: l => feed (k x) l
  | .done, _ :: _ => .done

/-- The rest of phase `i` after the views `h` (the first one at its start). -/
noncomputable def rest (i : ℕ) : List OracleView → Prog
  | [] => .done
  | x :: l => feed (phase i x) l

/-- If feeding the views `l` to `P` leaves the move `.move p k`, then feeding `l` followed by the extra view `x` leaves `k x`. -/
theorem feed_snoc {P : Prog} {l : List OracleView} {x : OracleView} {p : ℕ} {k : OracleView → Prog}
    (h : feed P l = .move p k) : feed P (l ++ [x]) = k x := by
  induction l generalizing P with
  | nil => simp only [feed] at h; subst h; simp [feed]
  | cons y l ih =>
    cases P with
    | done => simp [feed] at h
    | move q k' => exact ih (by simpa [feed] using h)

theorem rest_snoc {i : ℕ} {l : List OracleView} {x : OracleView} {p : ℕ} {k : OracleView → Prog}
    (h : rest i l = .move p k) : rest i (l ++ [x]) = k x := by
  cases l with
  | nil => simp [rest] at h
  | cons y l => exact feed_snoc h

/-- The step on the phase and the views since its start. -/
noncomputable def stepAt (i : ℕ) (h : List OracleView) : Prog → ℕ × Option ℕ
  | .done => (Encodable.encode ((i + 1, []) : ℕ × List OracleView), none)
  | .move p _ => (Encodable.encode ((i, h) : ℕ × List OracleView), some p)

/-- **The algorithm** for a given oracle: the state is the phase and the views since its start. -/
noncomputable def hunter (o : (w : GraphAgentInstance) → Fin w.n → Bool) : OraclePebbleAlgo where
  oracle := o
  init := Encodable.encode ((0, []) : ℕ × List OracleView)
  step s x :=
    match Encodable.decode (α := ℕ × List OracleView) s with
    | none => (0, none)
    | some (i, h) => stepAt i (h ++ [x]) (rest i (h ++ [x]))

/-- **The bridge**: the run of the hunter follows its programs. -/
theorem run_of_hits {o : (w : GraphAgentInstance) → Fin w.n → Bool} {w : GraphAgentInstance}
    {n i : ℕ} {P : Prog} {v : Fin w.n} {e : Option ℕ} (H : Hits w (o w) phase n i P v e) :
    ∀ (t : ℕ) (h : List OracleView),
      pebbleConf (hunter o) w t = (v, e, Encodable.encode ((i, h) : ℕ × List OracleView)) →
      rest i (h ++ [vw w (o w) v e]) = P →
      ∃ T, pebbleWalk (hunter o) w T = w.treasure ∧
        MoveCost (pebbleWalk (hunter o) w) T ≤ MoveCost (pebbleWalk (hunter o) w) t + n := by
  induction H with
  | here hv => intro t h hc _; exact ⟨t, by simp [pebbleWalk, hc, hv], by omega⟩
  | @move n i p k v e hp _ ih =>
    intro t h hc hP
    have hc' : pebbleConf (hunter o) w (t + 1) = (nb w v p, some (rv w v p),
        Encodable.encode ((i, h ++ [vw w (o w) v e]) : ℕ × List OracleView)) := by
      have hv : pebbleView (hunter o) w v e = vw w (o w) v e := rfl
      simp only [pebbleConf, hc, hv]
      simp only [hunter, Encodable.encodek, hP, stepAt, pebbleMove_some hp]
    obtain ⟨T, h1, h2⟩ := ih (t + 1) _ hc' (rest_snoc hP)
    refine ⟨T, h1, h2.trans ?_⟩
    have : MoveCost (pebbleWalk (hunter o) w) (t + 1) ≤
        MoveCost (pebbleWalk (hunter o) w) t + 1 := by
      unfold MoveCost
      rw [Finset.sum_range_succ]
      split <;> omega
    omega
  | @next n i v e _ ih =>
    intro t h hc hP
    have hc' : pebbleConf (hunter o) w (t + 1) = (v, e,
        Encodable.encode ((i + 1, []) : ℕ × List OracleView)) := by
      have hv : pebbleView (hunter o) w v e = vw w (o w) v e := rfl
      simp only [pebbleConf, hc, hv]
      simp only [hunter, Encodable.encodek, hP, stepAt, pebbleMove]
    obtain ⟨T, h1, h2⟩ := ih (t + 1) [] hc' (by simp [rest, feed])
    refine ⟨T, h1, h2.trans ?_⟩
    have : MoveCost (pebbleWalk (hunter o) w) (t + 1) =
        MoveCost (pebbleWalk (hunter o) w) t := by
      unfold MoveCost
      rw [Finset.sum_range_succ]
      simp [pebbleWalk, hc, hc']
    omega

/-! ### Distances and layers -/

/-- The distance from the start. -/
noncomputable def lay (w : GraphAgentInstance) (x : Fin w.n) : ℕ := w.H.dist (src w) x

theorem dist_nb {w : GraphAgentInstance} {v : Fin w.n} {p : ℕ} (h : p < dg w v) :
    w.H.dist v (nb w v p) = 1 := SimpleGraph.dist_eq_one_iff_adj.2 (nb_adj h)

theorem lay_nb {w : GraphAgentInstance} (hc : w.H.Connected) {v : Fin w.n} {p : ℕ}
    (h : p < dg w v) : lay w (nb w v p) ≤ lay w v + 1 ∧ lay w v ≤ lay w (nb w v p) + 1 := by
  have h1 := hc.dist_triangle (u := src w) (v := v) (w := nb w v p)
  have h2 := hc.dist_triangle (u := src w) (v := nb w v p) (w := v)
  have h3 := dist_nb h
  have h4 : w.H.dist (nb w v p) v = 1 := by rw [SimpleGraph.dist_comm]; exact h3
  unfold lay
  omega

theorem dist_endp {w : GraphAgentInstance} (hc : w.H.Connected) (τ : List ℕ) (v : Fin w.n)
    (h : WalkOk w τ v) : w.H.dist v (endp w τ v) ≤ τ.length := by
  induction τ generalizing v with
  | nil => simp [endp]
  | cons p τ ih =>
    have h1 := ih _ h.2
    have h2 := dist_nb h.1
    have h3 := hc.dist_triangle (u := v) (v := nb w v p) (w := endp w τ (nb w v p))
    simp only [endp, List.length_cons]
    omega

theorem exists_ports {w : GraphAgentInstance} (hc : w.H.Connected) (v x : Fin w.n) :
    ∃ τ, WalkOk w τ v ∧ endp w τ v = x ∧ τ.length = w.H.dist v x := by
  have key : ∀ {v x : Fin w.n} (p : w.H.Walk v x),
      ∃ τ, WalkOk w τ v ∧ endp w τ v = x ∧ τ.length = p.length := by
    intro v x p
    induction p with
    | nil => exact ⟨[], trivial, rfl, rfl⟩
    | cons h p ih =>
      obtain ⟨τ, h1, h2, h3⟩ := ih
      obtain ⟨q, hq, rfl⟩ := exists_port h
      exact ⟨q :: τ, ⟨hq, h1⟩, h2, by simp [h3]⟩
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist v x
  obtain ⟨τ, h1, h2, h3⟩ := key p
  exact ⟨τ, h1, h2, by omega⟩

theorem lightIn_of_dist {w : GraphAgentInstance} (hc : w.H.Connected) {B : ℕ} (r : ℕ)
    (v : Fin w.n) (h : ∀ x, w.H.dist v x < r → dg w x ≤ B) : LightIn w B r v := by
  induction r generalizing v with
  | zero => trivial
  | succ r ih =>
    refine ⟨h v (by simp), fun p hp => ih _ fun x hx => h x ?_⟩
    have h1 := hc.dist_triangle (u := v) (v := nb w v p) (w := x)
    have h2 := dist_nb hp
    omega

theorem dg_le {w : GraphAgentInstance} (v : Fin w.n) : dg w v ≤ pebbleΔ w := by
  let := w.hAdj
  have h1 : (Finset.range (dg w v)).card ≤ (w.H.neighborFinset v).card := by
    refine Finset.card_le_card_of_injOn (fun p => nb w v p) ?_ ?_
    · intro p hp
      have hp : p < dg w v := by simpa using hp
      simpa using nb_adj hp
    · intro p hp q hq h
      exact nb_inj (by simpa using hp) (by simpa using hq) h
  rw [Finset.card_range] at h1
  refine h1.trans ?_
  unfold pebbleΔ DesignerLabels.maxDegree
  exact Finset.le_sup (f := fun v => (w.H.neighborFinset v).card) (Finset.mem_univ v)

/-! ### The pebbles -/

/-- A shortest path from the start to the treasure, with its ports, and the threshold `B` of the
heavy nodes. -/
structure Ctx (w : GraphAgentInstance) where
  /-- the nodes of the path -/
  P : ℕ → Fin w.n
  /-- the ports of the path -/
  pt : ℕ → ℕ
  /-- its length -/
  D : ℕ
  /-- a bound on the bits of a port -/
  L : ℕ
  hL : 1 ≤ L
  conn : w.H.Connected
  P0 : P 0 = src w
  PD : P D = w.treasure
  ptlt : ∀ k < D, pt k < dg w (P k)
  step : ∀ k < D, nb w (P k) (pt k) = P (k + 1)
  layP : ∀ k ≤ D, lay w (P k) = k
  ptb : ∀ k, pt k < 2 ^ L

namespace Ctx

variable {w : GraphAgentInstance} (c : Ctx w)

/-- The threshold: a node is heavy when its degree is at least `B`. -/
def B : ℕ := 47 * c.L

theorem nxt_ex (a : ℕ) : ∃ l, a + 6 ≤ l ∧ (c.B ≤ dg w (c.P l) ∨ c.D ≤ l) :=
  ⟨a + 6 + c.D, by omega, .inr (by omega)⟩

open Classical in
/-- The next milestone after base `a`: the first heavy path node at least six moves later, or the
end of the path. -/
noncomputable def nxt (a : ℕ) : ℕ := Nat.find (c.nxt_ex a)

theorem nxt_ge (a : ℕ) : a + 6 ≤ c.nxt a := (Nat.find_spec (c.nxt_ex a)).1

theorem nxt_heavy {a : ℕ} (h : c.nxt a < c.D) : c.B ≤ dg w (c.P (c.nxt a)) :=
  (Nat.find_spec (c.nxt_ex a)).2.resolve_right (by unfold nxt at h; omega)

theorem nxt_light {a k : ℕ} (h1 : a + 6 ≤ k) (h2 : k < c.nxt a) :
    dg w (c.P k) < c.B ∧ k < c.D := by
  have := Nat.find_min (c.nxt_ex a) h2
  push Not at this
  exact this h1

/-- The ports of the path from node `a`, `m` of them. -/
def ports (a m : ℕ) : List ℕ := (List.range' a m).map c.pt

/-- The message of the milestone with base `a`. -/
noncomputable def msg (a : ℕ) : Msg :=
  if c.nxt a ≤ a + 8 then (c.ports a (c.nxt a - a), false, [])
  else (c.ports a 6, true, c.ports (c.nxt a - 3) 3)

theorem enc_le (a : ℕ) : (enc (c.msg a)).length ≤ c.B := by
  have hp : ∀ a m, (lc (c.ports a m)).length ≤ m * (2 * c.L + 2) + 1 := by
    intro a m
    have := lc_length (L := c.L) (c.ports a m) (by
      intro n hn
      obtain ⟨k, _, rfl⟩ := List.mem_map.1 hn
      exact c.ptb k)
    simpa [ports] using this
  have hL := c.hL
  have := c.nxt_ge a
  unfold msg B
  split
  · have h1 := hp a (c.nxt a - a)
    have h2 : (c.nxt a - a) * (2 * c.L + 2) ≤ 8 * (2 * c.L + 2) :=
      Nat.mul_le_mul_right _ (by omega)
    simp only [enc, List.length_append, List.length_cons, lc, List.length_nil]
    omega
  · have h1 := hp a 6
    have h2 := hp (c.nxt a - 3) 3
    simp only [enc, List.length_append, List.length_cons]
    omega

end Ctx

/-- The first milestone `w0`, with its base `a0` on the path: `r` moves away, the end of the walk
that `expl` finds from the base. -/
structure Start {w : GraphAgentInstance} (c : Ctx w) where
  /-- the base on the path -/
  a0 : ℕ
  /-- the first milestone -/
  w0 : Fin w.n
  /-- the hypothesis that holds -/
  r : ℕ
  hr : r ≤ 3
  a0le : a0 ≤ c.D
  deg : a0 < c.D → c.B ≤ dg w w0
  near : a0 < c.D → w.H.dist (c.P a0) w0 ≤ 3
  r3 : r ≠ 3 → a0 = 0
  far : a0 < c.D → r = 3 → ∀ k ≤ a0, 3 ≤ w.H.dist (c.P k) w0
  light : r = 3 → ∀ k ≤ a0, k < c.D → dg w (c.P k) ≤ c.B
  lin : a0 < c.D → LightIn w c.B r (c.P a0)
  wok : a0 < c.D → WalkOk w (bst w r [] (c.P a0) ([], 0)).1 (c.P a0)
  wend : a0 < c.D → endp w (bst w r [] (c.P a0) ([], 0)).1 (c.P a0) = w0
  wlen : a0 < c.D → (bst w r [] (c.P a0) ([], 0)).1.length = r

namespace Start

variable {w : GraphAgentInstance} {c : Ctx w} (s : Start c)

/-- The bases of the milestones. -/
def MS (a : ℕ) : Prop := a < c.D ∧ ∃ i, a = c.nxt^[i] s.a0

theorem iter_strict : StrictMono fun i => c.nxt^[i] s.a0 := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  simp only [Function.iterate_succ_apply']
  have := c.nxt_ge (c.nxt^[i] s.a0)
  omega

theorem ms_order {a b : ℕ} (ha : s.MS a) (hb : s.MS b) (h : a < b) : c.nxt a ≤ b := by
  obtain ⟨_, i, rfl⟩ := ha
  obtain ⟨_, j, rfl⟩ := hb
  have hij : i < j := s.iter_strict.lt_iff_lt.1 h
  have := s.iter_strict.monotone (show i + 1 ≤ j from hij)
  simpa only [Function.iterate_succ_apply'] using this

theorem ms_ne {a : ℕ} (ha : s.MS a) (h : a ≠ s.a0) : s.a0 + 6 ≤ a ∧ c.B ≤ dg w (c.P a) := by
  obtain ⟨hD, i, rfl⟩ := ha
  cases i with
  | zero => exact absurd rfl h
  | succ i =>
    have h0 := s.iter_strict.monotone (Nat.zero_le i)
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id] at h0 hD ⊢
    have := c.nxt_ge (c.nxt^[i] s.a0)
    exact ⟨by omega, c.nxt_heavy hD⟩

theorem ms_ge {a : ℕ} (ha : s.MS a) : s.a0 ≤ a := by
  by_cases h : a = s.a0
  · omega
  · have := s.ms_ne ha h; omega

theorem ms_next {a : ℕ} (ha : s.MS a) (h : c.nxt a < c.D) : s.MS (c.nxt a) := by
  obtain ⟨_, i, rfl⟩ := ha
  exact ⟨h, i + 1, (Function.iterate_succ_apply' _ _ _).symm⟩

/-- The milestone with base `a`. -/
def mil (a : ℕ) : Fin w.n := if a = s.a0 then s.w0 else c.P a

/-- **The pebbles**: on the path up to the first base, on the light path nodes between two
milestones, and on the neighbours of the milestones as their codes say. -/
def Put (x : Fin w.n) : Prop :=
  (∃ k, 1 ≤ k ∧ k ≤ s.a0 ∧ x = c.P k) ∨
  (∃ a k, s.MS a ∧ a + 9 ≤ c.nxt a ∧ a + 7 ≤ k ∧ k + 3 ≤ c.nxt a ∧ x = c.P k) ∨
  (∃ a j, ∃ hj : j < (enc (c.msg a)).length, s.MS a ∧ x = nb w (s.mil a) j ∧
    (enc (c.msg a))[j] = true)

open Classical in
/-- The oracle's placement. -/
noncomputable def put (x : Fin w.n) : Bool := decide (s.Put x)

theorem put_iff {x : Fin w.n} : s.put x = true ↔ s.Put x := by simp [put]

theorem mil_deg {a : ℕ} (ha : s.MS a) : c.B ≤ dg w (s.mil a) := by
  unfold mil
  split
  · rename_i h; subst h; exact s.deg ha.1
  · rename_i h; exact (s.ms_ne ha h).2

theorem mil_lay {a : ℕ} (ha : s.MS a) :
    lay w (s.mil a) ≤ a + 3 ∧ (a ≠ s.a0 → lay w (s.mil a) = a) := by
  unfold mil
  split
  · rename_i h; subst h
    refine ⟨?_, fun h => absurd rfl h⟩
    have h1 := c.conn.dist_triangle (u := src w) (v := c.P s.a0) (w := s.w0)
    have h2 := s.near ha.1
    have h3 := c.layP s.a0 s.a0le
    unfold lay at h3 ⊢
    omega
  · have := c.layP a ha.1.le
    exact ⟨by omega, fun _ => this⟩

theorem nxt_le_D {a : ℕ} (h : a + 9 ≤ c.nxt a) : c.nxt a ≤ c.D := by
  have := (c.nxt_light (a := a) (k := c.nxt a - 1) (by omega) (by omega)).2
  omega

/-- **The codes are readable**: the neighbours of a milestone carry its code, undisturbed by the
other pebbles. -/
theorem codes {a : ℕ} (ha : s.MS a) : Codes w s.put (s.mil a) (c.msg a) := by
  refine ⟨(c.enc_le a).trans (s.mil_deg ha), fun j hj => ?_⟩
  have hjd : j < dg w (s.mil a) := hj.trans_le ((c.enc_le a).trans (s.mil_deg ha))
  obtain ⟨l1, l2⟩ := lay_nb c.conn hjd
  obtain ⟨m1, m2⟩ := s.mil_lay ha
  have hge := s.ms_ge ha
  rw [Bool.eq_iff_iff, s.put_iff]
  refine ⟨?_, fun h => .inr (.inr ⟨a, j, hj, ha, rfl, h⟩)⟩
  rintro (⟨k, hk1, hk2, hx⟩ | ⟨a', k, ha', h9, hk1, hk2, hx⟩ | ⟨a', j', hj', ha', hx, hb⟩)
  · exfalso
    have hlk := c.layP k (hk2.trans s.a0le)
    rw [hx] at l1 l2
    by_cases h : a = s.a0
    · subst h
      have h3 := s.far ha.1 (by by_contra h; have := s.r3 h; omega) k hk2
      have h1 := dist_nb hjd
      rw [hx, SimpleGraph.dist_comm] at h1
      simp only [mil, ite_true] at h1
      omega
    · have := m2 h; have := (s.ms_ne ha h).1; omega
  · exfalso
    have hD := nxt_le_D h9
    have hlk := c.layP k (by omega)
    have hge' := s.ms_ge ha'
    rw [hx] at l1 l2
    by_cases h : a' < a
    · have := s.ms_order ha' ha h
      have := m2 (by omega)
      omega
    · omega
  · have hj'd : j' < dg w (s.mil a') := hj'.trans_le ((c.enc_le a').trans (s.mil_deg ha'))
    obtain ⟨l1', l2'⟩ := lay_nb c.conn hj'd
    obtain ⟨m1', m2'⟩ := s.mil_lay ha'
    have hge' := s.ms_ge ha'
    rw [hx] at l1 l2
    rcases lt_trichotomy a a' with h | h | h
    · have := s.ms_order ha ha' h
      have := c.nxt_ge a
      have := m2' (by omega)
      omega
    · subst h
      obtain rfl := nb_inj hjd hj'd hx
      exact hb
    · have := s.ms_order ha' ha h
      have := c.nxt_ge a'
      have := m2 (by omega)
      omega

/-- Two adjacent path nodes are consecutive. -/
theorem path_adj {k j q : ℕ} (hk : k ≤ c.D) (hj : j ≤ c.D) (hq : q < dg w (c.P k))
    (h : nb w (c.P k) q = c.P j) : j = k + 1 ∨ (0 < k ∧ j = k - 1) := by
  obtain ⟨l1, l2⟩ := lay_nb c.conn hq
  have hne := (nb_adj hq).ne
  rw [h, c.layP _ hj, c.layP _ hk] at l1 l2
  have : j ≠ k := by rintro rfl; exact hne h.symm
  omega

/-- **The first pebbles are readable**: before the first base, the only neighbours of a path node
with a pebble are the next one and the previous one. -/
theorem only_first (hr : s.r = 3) {k q : ℕ} (hk : k ≤ s.a0) (hkD : k < c.D)
    (hq : q < dg w (c.P k)) (h : s.put (nb w (c.P k) q) = true) :
    (k < s.a0 ∧ nb w (c.P k) q = c.P (k + 1)) ∨ (0 < k ∧ nb w (c.P k) q = c.P (k - 1)) := by
  obtain ⟨l1, l2⟩ := lay_nb c.conn hq
  rw [c.layP k hkD.le] at l1 l2
  rw [s.put_iff] at h
  rcases h with (⟨j, hj1, hj2, hx⟩ | ⟨a', j, ha', h9, hj1, hj2, hx⟩ | ⟨a', j', hj', ha', hx, _⟩)
  · rcases path_adj hkD.le (hj2.trans s.a0le) hq hx with rfl | ⟨h0, rfl⟩
    · exact .inl ⟨hj2, hx⟩
    · exact .inr ⟨h0, hx⟩
  · exfalso
    have hD := nxt_le_D h9
    rw [hx, c.layP j (by omega)] at l1 l2
    have := s.ms_ge ha'
    omega
  · exfalso
    have hj'd : j' < dg w (s.mil a') := hj'.trans_le ((c.enc_le a').trans (s.mil_deg ha'))
    obtain ⟨l1', l2'⟩ := lay_nb c.conn hj'd
    rw [hx] at l1 l2
    by_cases h : a' = s.a0
    · subst h
      have h3 := s.far ha'.1 hr k hk
      have h1 := dist_nb hj'd
      have h2 := dist_nb hq
      rw [hx] at h2
      rw [SimpleGraph.dist_comm] at h1
      have h4 := c.conn.dist_triangle (u := c.P k) (v := nb w (s.mil s.a0) j') (w := s.mil s.a0)
      have h5 : s.mil s.a0 = s.w0 := by simp [mil]
      rw [h5] at h1 h2 h4
      omega
    · have := (s.mil_lay ha').2 h
      have := (s.ms_ne ha' h).1
      omega

/-- **The pebbles between two milestones are readable.** -/
theorem only_seg {a : ℕ} (ha : s.MS a) (h9 : a + 9 ≤ c.nxt a) {k q : ℕ} (hk1 : a + 6 ≤ k)
    (hk2 : k + 3 ≤ c.nxt a) (hq : q < dg w (c.P k)) (h : s.put (nb w (c.P k) q) = true) :
    (k + 3 < c.nxt a ∧ nb w (c.P k) q = c.P (k + 1)) ∨
      (0 < k ∧ nb w (c.P k) q = c.P (k - 1)) := by
  have hD := nxt_le_D h9
  obtain ⟨l1, l2⟩ := lay_nb c.conn hq
  rw [c.layP k (by omega)] at l1 l2
  have hge := s.ms_ge ha
  rw [s.put_iff] at h
  rcases h with (⟨j, hj1, hj2, hx⟩ | ⟨a', j, ha', h9', hj1, hj2, hx⟩ | ⟨a', j', hj', ha', hx, _⟩)
  · exfalso
    rw [hx, c.layP j (by omega)] at l1 l2
    omega
  · have hD' := nxt_le_D h9'
    have hadj := path_adj (c := c) (k := k) (j := j) (by omega) (by omega) hq hx
    rcases lt_trichotomy a' a with h | h | h
    · have := s.ms_order ha' ha h
      omega
    · subst h
      rcases hadj with rfl | ⟨h0, rfl⟩
      · exact .inl ⟨by omega, hx⟩
      · exact .inr ⟨h0, hx⟩
    · have := s.ms_order ha ha' h
      omega
  · exfalso
    have hj'd : j' < dg w (s.mil a') := hj'.trans_le ((c.enc_le a').trans (s.mil_deg ha'))
    obtain ⟨l1', l2'⟩ := lay_nb c.conn hj'd
    obtain ⟨m1', m2'⟩ := s.mil_lay ha'
    rw [hx] at l1 l2
    by_cases h : a < a'
    · have := s.ms_order ha ha' h
      have := m2' (by omega)
      omega
    · omega

/-- **The number of pebbles** is at most `D (B + 1)`. -/
theorem put_card : (Finset.univ.filter fun v => s.put v = true).card ≤ c.D * (c.B + 1) := by
  classical
  have hsub : (Finset.univ.filter fun v => s.put v = true) ⊆
      (Finset.Icc 1 c.D).image c.P ∪
        (Finset.range c.D ×ˢ Finset.range c.B).image fun q => nb w (s.mil q.1) q.2 := by
    intro x hx
    have hx : s.Put x := s.put_iff.1 (by simpa using hx)
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases hx with (⟨k, hk1, hk2, hx⟩ | ⟨a', k, ha', h9, hk1, hk2, hx⟩ | ⟨a', j', hj', ha', hx, _⟩)
    · exact .inl ⟨k, by have := s.a0le; simp; omega, hx.symm⟩
    · exact .inl ⟨k, by have := nxt_le_D h9; simp; omega, hx.symm⟩
    · exact .inr ⟨(a', j'), by simpa using ⟨ha'.1, hj'.trans_le (c.enc_le a')⟩, hx.symm⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  have h1 := Finset.card_image_le (s := Finset.Icc 1 c.D) (f := c.P)
  have h2 := Finset.card_image_le (s := Finset.range c.D ×ˢ Finset.range c.B)
    (f := fun q => nb w (s.mil q.1) q.2)
  simp only [Nat.card_Icc, Finset.card_product, Finset.card_range] at h1 h2
  rw [Nat.mul_add]
  omega

end Start

/-! ### The hunt on the pebbles -/

section Hunt

variable {w : GraphAgentInstance} {c : Ctx w} {f : Fin w.n → Bool}
  {Q : ℕ → OracleView → Prog} {i : ℕ}

/-- `y` is a view of path node `k` entered from path node `k - 1`. -/
def FromPrev (c : Ctx w) (k : ℕ) (y : OracleView) : Prop :=
  y.deg = dg w (c.P k) ∧ (k = 0 → y.entry = none) ∧
    (0 < k → ∃ q, q < dg w (c.P k) ∧ y.entry = some q ∧ nb w (c.P k) q = c.P (k - 1))

theorem fromPrev_succ {k : ℕ} (hk : k < c.D) :
    FromPrev c (k + 1) (vw w f (c.P (k + 1)) (some (rv w (c.P k) (c.pt k)))) := by
  have h1 := rv_lt (c.ptlt k hk)
  have h2 := nb_rv (c.ptlt k hk)
  rw [c.step k hk] at h1 h2
  exact ⟨rfl, by omega, fun _ => ⟨_, h1, rfl, h2⟩⟩

/-- One move along the path. -/
theorem hits_step {n k : ℕ} {K : OracleView → Prog} (hk : k < c.D)
    (h : ∀ y e, FromPrev c (k + 1) y → Hits w f Q n i (K y) (c.P (k + 1)) e) (e : Option ℕ) :
    Hits w f Q (n + 1) i (.move (c.pt k) K) (c.P k) e := by
  refine .move (c.ptlt k hk) ?_
  rw [c.step k hk]
  exact h _ _ (fromPrev_succ hk)

theorem hits_walk {n b : ℕ} {K : OracleView → Prog}
    (h : b < c.D → ∀ y e, FromPrev c b y → Hits w f Q n i (K y) (c.P b) e) (m a : ℕ)
    (y : OracleView) (hab : a + m = b) (ha : a ≤ c.D) (hy : FromPrev c a y) (e : Option ℕ) :
    Hits w f Q (n + m) i (walk (c.ports a m) y K) (c.P a) e := by
  rcases ha.lt_or_eq with ha | rfl
  swap
  · exact .here c.PD
  induction m generalizing a y e with
  | zero =>
    obtain rfl : a = b := by omega
    exact h ha y e hy
  | succ m ih =>
    have : c.ports a (m + 1) = c.pt a :: c.ports (a + 1) m := by simp [Ctx.ports, List.range'_succ]
    rw [this]
    refine hits_step ha (fun y e hy => ?_) e
    rcases (show a + 1 ≤ c.D from ha).lt_or_eq with ha' | ha'
    · exact ih (a + 1) y (by omega) ha'.le hy e ha'
    · exact .here (by rw [ha']; exact c.PD)

theorem hits_chase {n a b : ℕ} {K : OracleView → Prog} (hb : b ≤ c.D)
    (hlight : ∀ k, a ≤ k → k ≤ b → k < c.D → dg w (c.P k) ≤ c.B)
    (hmark : ∀ k, a ≤ k → k < b → f (c.P (k + 1)) = true)
    (honly : ∀ k, a ≤ k → k ≤ b → k < c.D → ∀ q < dg w (c.P k), f (nb w (c.P k) q) = true →
      (k < b ∧ nb w (c.P k) q = c.P (k + 1)) ∨ (0 < k ∧ nb w (c.P k) q = c.P (k - 1)))
    (h : b < c.D → ∀ y e, FromPrev c b y → Hits w f Q n i (K y) (c.P b) e) (F k : ℕ)
    (y : OracleView) (hak : a ≤ k) (hkb : k ≤ b) (hF : b - k < F) (hy : FromPrev c k y)
    (e : Option ℕ) :
    Hits w f Q (n + (b - k) * (2 * c.B + 1) + 2 * c.B) i (chase F y K) (c.P k) e := by
  induction F generalizing k y e with
  | zero => omega
  | succ F ih =>
    rcases (hkb.trans hb).lt_or_eq with hkD | rfl
    swap
    · exact .here c.PD
    have hdeg := hlight k hak hkb hkD
    have hex : ∀ q < dg w (c.P k), 0 < k → nb w (c.P k) q = c.P (k - 1) → y.entry = some q := by
      intro q hq h0 hqn
      obtain ⟨q', h1, h2, h3⟩ := hy.2.2 h0
      rw [h2, nb_inj h1 hq (h3.trans hqn.symm)]
    rcases hkb.lt_or_eq with hlt | rfl
    · have hm : mark y.entry ((List.range (dg w (c.P k))).map fun p => f (nb w (c.P k) p)) =
          some (c.pt k) := by
        refine mark_some (g := fun p => f (nb w (c.P k) p)) (c.ptlt k hkD)
          (by simpa only [c.step k hkD] using hmark k hak hlt) ?_ ?_
        · intro he
          rcases Nat.eq_zero_or_pos k with h0 | h0
          · rw [hy.2.1 h0] at he; simp at he
          · obtain ⟨q', h1, h2, h3⟩ := hy.2.2 h0
            rw [h2] at he
            obtain rfl : q' = c.pt k := by simpa using he
            rw [c.step k hkD] at h3
            have := congrArg (lay w) h3
            rw [c.layP _ (by omega), c.layP _ (by omega)] at this
            omega
        · intro p hp hfp
          rcases honly k hak hkb hkD p hp hfp with ⟨_, h1⟩ | ⟨h0, h1⟩
          · exact .inl (nb_inj hp (c.ptlt k hkD) (h1.trans (c.step k hkD).symm))
          · exact .inr (hex p hp h0 h1)
      have hv := hits_visits (f := f) (Q := Q) (i := i) (v := c.P k)
        (n := n + (b - (k + 1)) * (2 * c.B + 1) + 2 * c.B + 1)
        (K := fun bits => match mark y.entry bits with
          | none => K y
          | some p => .move p fun z => chase F z K) (List.range y.deg) []
        (by rw [hy.1]; simp) (by
          intro e
          simp only [List.nil_append, hy.1, hm]
          exact hits_step hkD (fun y e hy => ih (k + 1) y (by omega) hlt (by omega) hy e) e) e
      refine hv.mono ?_
      obtain ⟨d, hd⟩ : ∃ d, b - k = d + 1 := ⟨b - k - 1, by omega⟩
      have hd' : b - (k + 1) = d := by omega
      rw [hd, hd', hy.1, List.length_range, Nat.add_mul]
      omega
    · have hm : mark y.entry ((List.range (dg w (c.P k))).map fun p => f (nb w (c.P k) p)) =
          none := by
        refine mark_none (g := fun p => f (nb w (c.P k) p)) fun p hp hfp => ?_
        rcases honly k hak hkb hkD p hp hfp with ⟨h0, _⟩ | ⟨h0, h1⟩
        · omega
        · exact hex p hp h0 h1
      have hv := hits_visits (f := f) (Q := Q) (i := i) (v := c.P k) (n := n)
        (K := fun bits => match mark y.entry bits with
          | none => K y
          | some p => .move p fun z => chase F z K) (List.range y.deg) []
        (by rw [hy.1]; simp) (by
          intro e
          simp only [List.nil_append, hy.1, hm]
          exact h hkD y e hy) e
      refine hv.mono ?_
      rw [hy.1, List.length_range]
      omega

variable (s : Start c)

/-- **The hunt from a milestone** whose message is known, from its base. -/
theorem hits_hunt {F : ℕ} (hF : c.D < F) (n a : ℕ) (y : OracleView) (ha : s.MS a)
    (hn : c.D < n + a) (hy : FromPrev c a y) (e : Option ℕ) :
    Hits w s.put Q ((c.D + 8 - a) * (2 * c.B + 1)) i (hunt F n (c.msg a) y) (c.P a) e := by
  induction n generalizing a y e with
  | zero => have := ha.1; omega
  | succ n ih =>
    have haD := ha.1
    have hge := c.nxt_ge a
    have hread : c.nxt a < c.D → ∀ y e, FromPrev c (c.nxt a) y →
        Hits w s.put Q ((c.D + 8 - c.nxt a) * (2 * c.B + 1) + 2 * c.B) i
          (rd (y.deg + 1) [] fun M' => hunt F n M' y) (c.P (c.nxt a)) e := by
      intro hl y e hy
      have hms := s.ms_next ha hl
      have hc := s.codes hms
      have hmil : s.mil (c.nxt a) = c.P (c.nxt a) := by
        have := s.ms_ge ha
        rw [Start.mil, ite_eq_right (by omega)]
      rw [hmil] at hc
      have hlen := c.enc_le (c.nxt a)
      refine (hits_rd (K := fun M' => hunt F n M' y) hc
        (fun e => ih (c.nxt a) y hms (by omega) hy e) (enc (c.msg (c.nxt a))) (y.deg + 1) [] rfl
        (by have := hc.1; rw [hy.1]; omega) e).mono (by omega)
    by_cases hl : c.nxt a ≤ a + 8
    · have hlD : c.nxt a ≤ c.D + 5 := by
        by_contra hcon
        have := (c.nxt_light (a := a) (k := c.nxt a - 1) (by omega) (by omega)).2
        omega
      simp only [hunt, Ctx.msg, ite_eq_left hl, opt, walk]
      refine (hits_walk hread (c.nxt a - a) a y (by omega) haD.le hy e).mono ?_
      obtain ⟨u, hu⟩ : ∃ u, c.D + 8 = c.nxt a + u := ⟨c.D + 8 - c.nxt a, by omega⟩
      obtain ⟨m, hm⟩ : ∃ m, c.nxt a = a + (m + 1) := ⟨c.nxt a - a - 1, by omega⟩
      have e1 : c.D + 8 - c.nxt a = u := by omega
      have e2 : c.D + 8 - a = u + (m + 1) := by omega
      have e3 : c.nxt a - a = m + 1 := by omega
      rw [e1, e2, e3, Nat.add_mul, Nat.add_mul, Nat.mul_add m]
      omega
    · have h9 : a + 9 ≤ c.nxt a := by omega
      have hlD := Start.nxt_le_D h9
      simp only [hunt, Ctx.msg, ite_eq_right hl, opt, ite_true]
      have h3 : c.nxt a - 3 < c.D → ∀ y e, FromPrev c (c.nxt a - 3) y → Hits w s.put Q
          ((c.D + 8 - c.nxt a) * (2 * c.B + 1) + 2 * c.B + 3) i
          (walk (c.ports (c.nxt a - 3) 3) y fun y3 =>
            rd (y3.deg + 1) [] fun M' => hunt F n M' y3) (c.P (c.nxt a - 3)) e :=
        fun _ y e hy => hits_walk hread 3 (c.nxt a - 3) y (by omega) (by omega) hy e
      have h2 : a + 6 < c.D → ∀ y e, FromPrev c (a + 6) y → Hits w s.put Q
          ((c.D + 8 - c.nxt a) * (2 * c.B + 1) + 2 * c.B + 3 +
            (c.nxt a - 3 - (a + 6)) * (2 * c.B + 1) + 2 * c.B) i
          (chase F y fun y2 => walk (c.ports (c.nxt a - 3) 3) y2 fun y3 =>
            rd (y3.deg + 1) [] fun M' => hunt F n M' y3) (c.P (a + 6)) e := by
        intro _ y e hy
        refine hits_chase (a := a + 6) (b := c.nxt a - 3) (by omega) ?_ ?_ ?_ h3 F (a + 6) y le_rfl
          (by omega) (by omega) hy e
        · intro k h1 h2 _
          exact (c.nxt_light h1 (by omega)).1.le
        · intro k h1 h2
          exact s.put_iff.2 (.inr (.inl ⟨a, k + 1, ha, h9, by omega, by omega, rfl⟩))
        · intro k h1 h2 _ q hq hfq
          rcases s.only_seg ha h9 h1 (by omega) hq hfq with ⟨h, h'⟩ | h
          · exact .inl ⟨by omega, h'⟩
          · exact .inr h
      refine (hits_walk h2 6 a y rfl haD.le hy e).mono ?_
      obtain ⟨u, hu⟩ : ∃ u, c.D + 8 = c.nxt a + u := ⟨c.D + 8 - c.nxt a, by omega⟩
      obtain ⟨m, hm⟩ : ∃ m, c.nxt a = a + 9 + m := ⟨c.nxt a - a - 9, by omega⟩
      have e1 : c.D + 8 - c.nxt a = u := by omega
      have e2 : c.D + 8 - a = u + m + 9 := by omega
      have e3 : c.nxt a - 3 - (a + 6) = m := by omega
      rw [e1, e2, e3, Nat.add_mul, Nat.add_mul]
      omega

theorem ec_mono (B : ℕ) : Monotone (ec B) := by
  refine monotone_nat_of_le_succ fun r => ?_
  induction r with
  | zero => simp [ec]
  | succ r ih => exact Nat.mul_le_mul_left B (by omega)

/-- The bound for the hypothesis that holds. -/
def bound (c : Ctx w) : ℕ := (c.D + 8) * (2 * c.B + 1) + 4 * c.B + 6 + ec c.B 3

/-- **The right hypothesis finds the treasure** within `bound` traversals. -/
theorem hits_hyp {F : ℕ} (hF : bound c ≤ F) (b : Bool) (e : Option ℕ) :
    Hits w s.put Q (bound c) i (hyp s.r F ⟨dg w (src w), none, b⟩) (src w) e := by
  have hFD : c.D + 8 ≤ F := by
    refine le_trans ?_ hF
    unfold bound
    have := Nat.le_mul_of_pos_right (c.D + 8) (show 0 < 2 * c.B + 1 by omega)
    omega
  have hle := s.a0le
  have htail : s.a0 < c.D → ∀ y e, FromPrev c s.a0 y → Hits w s.put Q
      ((c.D + 8 - s.a0) * (2 * c.B + 1) + 2 * c.B + 6 + ec c.B 3) i
      (expl s.r [] y ([], 0) fun b => detour b.1 y fun M => hunt F F M y) (c.P s.a0) e := by
    intro hD y e hy
    have hms : s.MS s.a0 := ⟨hD, 0, rfl⟩
    have hc := s.codes hms
    have hmil : s.mil s.a0 = s.w0 := by simp [Start.mil]
    rw [hmil, ← s.wend hD] at hc
    have hlen := c.enc_le s.a0
    have h1 := hits_expl (f := s.put) (Q := Q) (i := i) s.r [] (c.P s.a0) y ([], 0)
      (fun b => detour b.1 y fun M => hunt F F M y) hy.1 (s.lin hD)
      (fun e => hits_detour _ (c.P s.a0) y (fun M => hunt F F M y) hy.1 (s.wok hD) hc
        (fun e => hits_hunt s (by omega) F s.a0 y hms (by omega) hy e) e) e
    refine h1.mono ?_
    rw [s.wlen hD]
    have := ec_mono c.B s.hr
    have := s.hr
    omega
  have h0 : FromPrev c 0 ⟨dg w (src w), none, b⟩ := ⟨by rw [c.P0], fun _ => rfl, by omega⟩
  rw [← c.P0] at h0 ⊢
  have harith : (c.D + 8 - s.a0) * (2 * c.B + 1) + s.a0 * (2 * c.B + 1) =
      (c.D + 8) * (2 * c.B + 1) := by
    rw [← Nat.add_mul]; congr 1; omega
  by_cases hr : s.r = 3
  · have hd : decide (s.r = 3) = true := by simp [hr]
    simp only [hyp, opt, hd, ite_true]
    refine (hits_chase (a := 0) (b := s.a0) hle (fun k _ h1 h2 => s.light hr k h1 h2) ?_ ?_ htail F
      0 _ le_rfl (Nat.zero_le _) (by omega) h0 e).mono ?_
    · intro k _ h
      exact s.put_iff.2 (.inl ⟨k + 1, by omega, h, rfl⟩)
    · intro k _ h1 h2 q hq hfq
      exact s.only_first hr h1 h2 hq hfq
    · unfold bound
      rw [Nat.sub_zero]
      omega
  · have ha0 := s.r3 hr
    have hd : decide (s.r = 3) = false := by simp [hr]
    simp only [hyp, opt, hd]
    rcases hle.lt_or_eq with hD | hD
    · have := htail hD _ e (by rw [ha0]; exact h0)
      rw [ha0, Nat.sub_zero] at this
      refine this.mono ?_
      unfold bound
      omega
    · exact .here (by rw [← ha0, hD]; exact c.PD)

end Hunt

/-! ### The path and the first milestone exist -/

theorem endp_take {w : GraphAgentInstance} (τ : List ℕ) (v : Fin w.n) (h : WalkOk w τ v) (k : ℕ)
    (hk : k < τ.length) : τ.getD k 0 < dg w (endp w (τ.take k) v) ∧
      nb w (endp w (τ.take k) v) (τ.getD k 0) = endp w (τ.take (k + 1)) v := by
  induction τ generalizing v k with
  | nil => simp at hk
  | cons p τ ih =>
    cases k with
    | zero => exact ⟨h.1, by simp [endp]⟩
    | succ k => simpa [endp] using ih _ h.2 k (by simpa using hk)

theorem exists_ctx (w : GraphAgentInstance) (hc : w.H.Connected) :
    ∃ c : Ctx w, c.D = pebbleD w ∧ c.L = pebbleLog w := by
  obtain ⟨τ, h1, h2, h3⟩ := exists_ports hc (src w) w.treasure
  have hdeg : ∀ v, dg w v < 2 ^ pebbleLog w := fun v => by
    refine (dg_le v).trans_lt ?_
    unfold pebbleLog
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by norm_num) _
  have hs := endp_take τ (src w) h1
  have hup : ∀ j k, k + j ≤ τ.length → lay w (endp w (τ.take (k + j)) (src w)) ≤
      lay w (endp w (τ.take k) (src w)) + j := by
    intro j
    induction j with
    | zero => intro k _; exact le_rfl
    | succ j ih =>
      intro k hk
      have a1 := ih k (by omega)
      obtain ⟨a2, a3⟩ := hs (k + j) (by omega)
      have a4 := (lay_nb hc a2).1
      rw [a3] at a4
      have : k + (j + 1) = k + j + 1 := by omega
      rw [this]
      omega
  refine ⟨{ P := fun k => endp w (τ.take k) (src w)
            pt := fun k => if k < τ.length then τ.getD k 0 else 0
            D := τ.length
            L := pebbleLog w
            hL := by unfold pebbleLog; omega
            conn := hc
            P0 := by simp [endp]
            PD := by simpa using h2
            ptlt := fun k hk => by simpa only [hk, ite_true] using (hs k hk).1
            step := fun k hk => by simpa only [hk, ite_true] using (hs k hk).2
            layP := ?_
            ptb := ?_ }, h3, rfl⟩
  · intro k hk
    have a1 := hup k 0 (by omega)
    have a2 := hup (τ.length - k) k (by omega)
    have a3 : k + (τ.length - k) = τ.length := by omega
    rw [a3, List.take_length, h2] at a2
    have a4 : lay w (endp w (τ.take 0) (src w)) = 0 := by simp [endp, lay]
    rw [a4, Nat.zero_add] at a1
    have a5 : lay w w.treasure = τ.length := h3.symm
    omega
  · intro k
    split
    · rename_i hk
      exact (hs k hk).1.trans (hdeg _)
    · positivity

theorem exists_start {w : GraphAgentInstance} (c : Ctx w) : Nonempty (Start c) := by
  classical
  have hBpos : 0 < c.B := by have := c.hL; unfold Ctx.B; omega
  let Near : ℕ → Prop := fun k => ∃ x, c.B ≤ dg w x ∧ w.H.dist (c.P k) x ≤ 3
  have hex : ∃ k, Near k ∨ c.D ≤ k := ⟨c.D, .inr le_rfl⟩
  obtain ⟨a0, ha0, hmin⟩ : ∃ a0, (Near a0 ∨ c.D ≤ a0) ∧ ∀ k < a0, ¬ (Near k ∨ c.D ≤ k) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hle : a0 ≤ c.D := by
    by_contra h
    exact hmin c.D (by omega) (.inr le_rfl)
  have hlt : ∀ k < a0, ∀ x, w.H.dist (c.P k) x ≤ 3 → dg w x < c.B := by
    intro k hk x hx
    by_contra h
    exact hmin k hk (.inl ⟨x, by omega, hx⟩)
  by_cases hD : a0 < c.D
  · obtain ⟨x0, hx0, hd0⟩ := ha0.resolve_right (by omega)
    have hex2 : ∃ ρ, ∃ x, c.B ≤ dg w x ∧ w.H.dist (c.P a0) x = ρ := ⟨_, x0, hx0, rfl⟩
    obtain ⟨r, ⟨x, hx, hxr⟩, hrmin⟩ : ∃ r, (∃ x, c.B ≤ dg w x ∧ w.H.dist (c.P a0) x = r) ∧
        ∀ ρ < r, ¬ ∃ x, c.B ≤ dg w x ∧ w.H.dist (c.P a0) x = ρ :=
      ⟨Nat.find hex2, Nat.find_spec hex2, fun k hk => Nat.find_min hex2 hk⟩
    have hball : ∀ x, w.H.dist (c.P a0) x < r → dg w x < c.B := by
      intro x hx
      by_contra h
      exact hrmin _ hx ⟨x, by omega, rfl⟩
    have hr3 : r ≤ 3 := by
      by_contra h
      have := hball x0 (by omega)
      omega
    have hr0 : r ≠ 3 → a0 = 0 := by
      intro h
      by_contra h0
      have h1 := c.step (a0 - 1) (by omega)
      have h2 := dist_nb (c.ptlt (a0 - 1) (by omega))
      rw [h1, Nat.sub_add_cancel (by omega)] at h2
      have h3 := c.conn.dist_triangle (u := c.P (a0 - 1)) (v := c.P a0) (w := x)
      have := hlt (a0 - 1) (by omega) x (by omega)
      omega
    obtain ⟨τ, t1, t2, t3⟩ := exists_ports c.conn (c.P a0) x
    obtain ⟨b1, _, b3⟩ := bst_spec (m := r) (u := c.P a0) r [] (c.P a0) ([], 0) trivial rfl
      (by simp) (.inl rfl)
    have b4 := b3 τ t1 (by omega)
    rw [t2] at b4
    obtain ⟨b5, b6, b7⟩ := b1.resolve_left (by omega)
    refine ⟨{ a0 := a0, w0 := endp w (bst w r [] (c.P a0) ([], 0)).1 (c.P a0), r := r, hr := hr3,
              a0le := hle, deg := fun _ => by omega, near := fun _ => ?_, r3 := hr0,
              far := ?_, light := ?_, lin := fun _ => ?_, wok := fun _ => b5,
              wend := fun _ => rfl, wlen := fun _ => b6 }⟩
    · have := dist_endp c.conn _ _ b5
      omega
    · intro _ h3 k hk
      by_contra hcon
      rcases hk.lt_or_eq with hk | rfl
      · have := hlt k hk (endp w (bst w r [] (c.P a0) ([], 0)).1 (c.P a0)) (by omega)
        omega
      · have := hball (endp w (bst w r [] (c.P k) ([], 0)).1 (c.P k)) (by omega)
        omega
    · intro h3 k hk _
      rcases hk.lt_or_eq with hk | rfl
      · exact (hlt k hk (c.P k) (by simp)).le
      · exact (hball (c.P k) (by simp; omega)).le
    · exact lightIn_of_dist c.conn r _ fun x hx => (hball x hx).le
  · refine ⟨{ a0 := a0, w0 := w.treasure, r := 3, hr := le_rfl, a0le := hle,
              deg := fun h => absurd h hD, near := fun h => absurd h hD, r3 := fun h => absurd rfl h,
              far := fun h => absurd h hD, light := ?_, lin := fun h => absurd h hD,
              wok := fun h => absurd h hD, wend := fun h => absurd h hD,
              wlen := fun h => absurd h hD }⟩
    intro _ k hk hkD
    exact (hlt k (by omega) (c.P k) (by simp)).le

/-! ### Theorem 2.1 -/

/-- The arithmetic of the bound. -/
theorem bound_le {w : GraphAgentInstance} (c : Ctx w) (hD : 1 ≤ c.D) :
    bound c ≤ 1000000 * (c.D * c.L + c.L ^ 3) := by
  have hL := c.hL
  have h1 : (c.D + 8) * (2 * c.B + 1) ≤ 9 * c.D * (95 * c.L) :=
    Nat.mul_le_mul (by omega) (by unfold Ctx.B; omega)
  have h2 : c.L ≤ c.L ^ 3 := Nat.le_self_pow (by norm_num) _
  have h3 : c.L ^ 2 ≤ c.L ^ 3 := Nat.pow_le_pow_right hL (by norm_num)
  have h4 : ec c.B 3 = 2 * (47 * c.L) + 2 * 2209 * c.L ^ 2 + 2 * 103823 * c.L ^ 3 := by
    simp only [ec, Ctx.B]; ring
  have h5 : 9 * c.D * (95 * c.L) = 855 * (c.D * c.L) := by ring
  unfold bound
  rw [h4]
  rw [h5] at h1
  have h6 : 4 * c.B = 188 * c.L := by unfold Ctx.B; ring
  omega

/-- On every admitted world there is a placement with few pebbles on which the agent is fast. -/
theorem exists_oracle (w : GraphAgentInstance) (hw : PebbleAdmits w) :
    ∃ f : Fin w.n → Bool,
      (Finset.univ.filter fun v => f v = true).card ≤ 48 * (pebbleD w * pebbleLog w) ∧
      Hits w f phase (32000000 * (pebbleD w * pebbleLog w + pebbleLog w ^ 3)) 0
        (phase 0 (vw w f (src w) none)) (src w) none := by
  obtain ⟨c, hD, hL⟩ := exists_ctx w hw.1
  obtain ⟨s⟩ := exists_start c
  rw [← hD, ← hL]
  refine ⟨s.put, s.put_card.trans ?_, ?_⟩
  · have := c.hL
    have h : c.B + 1 ≤ 48 * c.L := by unfold Ctx.B; omega
    calc c.D * (c.B + 1) ≤ c.D * (48 * c.L) := Nat.mul_le_mul_left _ h
      _ = 48 * (c.D * c.L) := by ring
  · rcases Nat.eq_zero_or_pos c.D with h0 | h0
    · refine .here ?_
      rw [← c.P0, ← c.PD, h0]
    · refine (hits_dovetail (N := bound c) (r := s.r) (by unfold bound; omega) s.hr
        (fun F hF e => hits_hyp s hF _ e) none).mono ?_
      have := bound_le c h0
      omega

open Classical in
/-- The oracle: the placement of `exists_oracle` on an admitted world, no pebble otherwise. -/
noncomputable def oracle (w : GraphAgentInstance) : Fin w.n → Bool :=
  if hw : PebbleAdmits w then (exists_oracle w hw).choose else fun _ => false

/-- **[Gorain2022Pebble] Theorem 2.1** (p. 22): one agent and one oracle find the treasure of every
connected port-labelled graph within `O(D log Δ + log³ Δ)` edge traversals, with `O(D log Δ)`
pebbles. -/
theorem gorainUpper_holds : gorainUpper := by
  refine ⟨32000000, hunter oracle, ⟨path3Inst, path3Inst_admits⟩, fun w hw => ?_⟩
  have hw : PebbleAdmits w := hw
  have ho : oracle w = (exists_oracle w hw).choose := by simp [oracle, hw]
  obtain ⟨h1, h2⟩ := (exists_oracle w hw).choose_spec
  rw [← ho] at h1 h2
  obtain ⟨T, hT, hcost⟩ := run_of_hits h2 0 [] rfl (by simp [rest, feed])
  have hs : PebbleSolves (hunter oracle) w := ⟨T, hT⟩
  refine ⟨hs, ?_, ?_⟩
  · rw [model_pebbles_hunt_time _ _ hs]
    refine (moveCost_mono (treasureTime_min hT)).trans (hcost.trans ?_)
    simp [MoveCost]
  · refine le_trans (b := 48 * (pebbleD w * pebbleLog w)) h1 ?_
    exact Nat.mul_le_mul_right _ (by norm_num)

end MobilityMatters.Survey.TreasureHunt.PebblesUpper
