module

public import MobilityMatters.Assemble.GraphAgents.DirectedCore
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One ranked search on a directed graph (hub task #7297)

The one-search layer of the program of `Survey/Dispersion/DirectedTime.lean`.  The program is OURS, not
the algorithm of [Italiano2022Directed] §5 (whose general-start time bound, Lemma 16, is in doubt:
`DirectedDFS.lean`); it keeps that paper's idea of a DFS with ranked nodes and return paths.

One group of robots walks on the digraph.  A claimed node has a rank, the next port to try, a pointer
`nxt`, and the least rank `lo` known to be reachable, with the port `lop` that leads there.  At the
node of rank `t` (the top of the stack) the group tries the next port.  A node not claimed is claimed
with rank `t + 1`.  From a claimed node the group follows the pointers, back to the top, and records
the least stack rank it meets.  When the ports are used up, the top is popped: its pointer becomes
`lop`, and the group walks to the node of rank `t - 1`.

| statement | Lean name | status |
|---|---|---|
| the invariant holds at the root and is kept by every step | `inv_init`, `inv_step` | PROVED |
| the search stops only when every node is claimed | `all_claimed_of_stuck` | PROVED |
| at most `(Σ cur + popped + claimed) * C` steps with fewer than `C` nodes claimed | `steps_step` | PROVED |
| the row `directed_0` | — | NOT STATED here |
-/

namespace MobilityMatters.Survey.Dispersion.DirectedTime

open MobilityMatters.Assemble.DirectedAgents

/-- The node reached from `v` by the name `p` of a port. -/
def hd {n : ℕ} (G : DiGraph n) (v : Fin n) (p : ℕ) : Fin n := moveBy G v (some p)

theorem hd_port {n : ℕ} (G : DiGraph n) (v : Fin n) (p : Fin (G.deg v)) :
    hd G v p.val = G.head v p := by
  simp [hd, moveBy]

/-- What the settled robot of a claimed node stores for the search. -/
structure NR where
  rk : ℕ
  cur : ℕ
  nxt : ℕ
  lo : ℕ
  lop : ℕ
  pop : Bool

/-- The register of a node claimed with rank `r`. -/
def NR.fresh (r : ℕ) : NR := ⟨r, 0, 0, r, 0, false⟩

/-- The group is back at the top having met the least rank `m`. -/
def NR.arr (r : NR) (m : ℕ) : NR := if m < r.lo then { r with lo := m, lop := r.nxt } else r

/-- The next port is tried. -/
def NR.launch (r : NR) : NR := { r with cur := r.cur + 1, nxt := r.cur }

/-- The node is popped. -/
def NR.popd (r : NR) : NR := { r with nxt := r.lop, pop := true }

/-- The state of one search: claimed nodes, registers, the group's node, the rank it walks to, and
the least stack rank met on this walk. -/
structure SS (n : ℕ) where
  V : Finset (Fin n)
  reg : Fin n → NR
  y : Fin n
  t : ℕ
  m : ℕ

section
variable {n : ℕ} (G : DiGraph n)

/-- The start: the root is claimed with rank `0`. -/
def initS (v : Fin n) : SS n := ⟨{v}, fun _ => NR.fresh 0, v, 0, 0⟩

/-- The group is at the top of the stack. -/
def SS.AtTop (S : SS n) : Prop := S.y ∈ S.V ∧ (S.reg S.y).pop = false ∧ (S.reg S.y).rk = S.t

def claimS (S : SS n) : SS n :=
  ⟨insert S.y S.V, Function.update S.reg S.y (NR.fresh (S.t + 1)), S.y, S.t + 1, S.t + 1⟩

def walkS (S : SS n) : SS n :=
  { S with
    y := hd G S.y (S.reg S.y).nxt
    m := if (S.reg S.y).pop then S.m else min S.m (S.reg S.y).rk }

/-- The top records the walk (no move). -/
def arrS (S : SS n) : SS n :=
  { S with reg := Function.update S.reg S.y ((S.reg S.y).arr S.m), m := S.t }

def launchS (S : SS n) : SS n :=
  { S with
    reg := Function.update S.reg S.y (S.reg S.y).launch
    y := hd G S.y (S.reg S.y).cur }

def popS (S : SS n) : SS n :=
  { S with
    reg := Function.update S.reg S.y (S.reg S.y).popd
    y := hd G S.y (S.reg S.y).lop
    t := S.t - 1
    m := S.t - 1 }

/-- Nothing is left to do at the top. -/
def SS.Stuck (S : SS n) : Prop :=
  S.AtTop ∧ G.deg S.y ≤ (S.reg S.y).cur ∧ S.t ≤ (S.reg S.y).lo ∧ S.t ≤ S.m

open Classical in
/-- **One step of the search.** -/
noncomputable def stepS (S : SS n) : SS n :=
  if S.y ∉ S.V then claimS S
  else if S.AtTop then
    if ((arrS S).reg S.y).cur < G.deg S.y then launchS G (arrS S)
    else if ((arrS S).reg S.y).lo < S.t then popS G (arrS S)
    else S
  else walkS G S

/-- `a` is at least some rank recorded for the part of the stack from `j` on. -/
def LowLe (S : SS n) (s : ℕ → Fin n) (e : Fin n → ℕ) (j a : ℕ) : Prop :=
  j ≤ a ∨ (S.y ∈ S.V ∧ min S.m (e S.y) ≤ a) ∨ ∃ i, j ≤ i ∧ i ≤ S.t ∧ (S.reg (s i)).lo ≤ a

/-- The popped nodes whose pointers enter the stack at rank `i`. -/
def block (S : SS n) (e : Fin n → ℕ) (i : ℕ) : Finset (Fin n) :=
  S.V.filter fun u => (S.reg u).pop = true ∧ e u = i

/-- The popped nodes. -/
def popped (S : SS n) : Finset (Fin n) := S.V.filter fun u => (S.reg u).pop = true

/-- **The invariant**, with the stack `s`, the rank `e v` at which the pointers from `v` enter the
stack, and an order `pi` of the popped nodes along the pointers. -/
structure Inv (S : SS n) (s : ℕ → Fin n) (e pi : Fin n → ℕ) : Prop where
  m_le : S.m ≤ S.t
  sV : ∀ i ≤ S.t, s i ∈ S.V
  spop : ∀ i ≤ S.t, (S.reg (s i)).pop = false
  srk : ∀ i ≤ S.t, (S.reg (s i)).rk = i
  uniq : ∀ v ∈ S.V, (S.reg v).pop = false → (S.reg v).rk ≤ S.t ∧ s (S.reg v).rk = v
  snx : ∀ i < S.t, hd G (s i) (S.reg (s i)).nxt = s (i + 1)
  slo : ∀ i ≤ S.t, (S.reg (s i)).lo ≤ i
  slop : ∀ i ≤ S.t, (S.reg (s i)).lo < i →
    hd G (s i) (S.reg (s i)).lop ∈ S.V ∧ e (hd G (s i) (S.reg (s i)).lop) = (S.reg (s i)).lo
  es : ∀ i ≤ S.t, e (s i) = i
  ele : ∀ v ∈ S.V, e v ≤ S.t
  pnx : ∀ v ∈ S.V, (S.reg v).pop = true → hd G v (S.reg v).nxt ∈ S.V ∧
    e (hd G v (S.reg v).nxt) = e v ∧
    ((S.reg (hd G v (S.reg v).nxt)).pop = true → pi (hd G v (S.reg v).nxt) < pi v)
  pcur : ∀ v ∈ S.V, (S.reg v).pop = true → G.deg v ≤ (S.reg v).cur
  ppi : ∀ v ∈ S.V, (S.reg v).pop = true → pi v ≤ (block S e (e v)).card
  ppos : ∀ v ∈ S.V, (S.reg v).pop = true → 1 ≤ pi v
  card : (popped S).card + S.t + 1 = S.V.card
  cdeg : ∀ v ∈ S.V, (S.reg v).cur ≤ G.deg v
  tst : ∀ v ∈ S.V, ∀ q < (S.reg v).cur,
    (hd G v q ∈ S.V ∧ LowLe S s e (e v) (e (hd G v q))) ∨ (v = s S.t ∧ S.y ∉ S.V ∧ hd G v q = S.y)
  wk : S.y ∈ S.V → min S.m (e S.y) < S.t →
    hd G (s S.t) (S.reg (s S.t)).nxt ∈ S.V ∧
      e (hd G (s S.t) (S.reg (s S.t)).nxt) = min S.m (e S.y)
  wy : S.y ∉ S.V → hd G (s S.t) (S.reg (s S.t)).nxt = S.y ∧ S.m = S.t

variable {G}

theorem inv_init (v : Fin n) : Inv G (initS v) (fun _ => v) (fun _ => 0) (fun _ => 0) := by
  constructor <;> simp [initS, NR.fresh, popped, block]

theorem top_eq {S : SS n} {s e pi} (h : Inv G S s e pi) (ht : S.AtTop) : s S.t = S.y := by
  have := (h.uniq S.y ht.1 ht.2.1).2
  rwa [ht.2.2] at this

theorem s_ne {S : SS n} {s e pi} (h : Inv G S s e pi) {i j : ℕ} (hi : i ≤ S.t) (hj : j ≤ S.t)
    (hij : i ≠ j) : s i ≠ s j := fun hs => hij (by rw [← h.es i hi, ← h.es j hj, hs])

/-! ## The steps keep the invariant -/

theorem inv_claim {S : SS n} {s e pi} (h : Inv G S s e pi) (hy : S.y ∉ S.V) :
    Inv G (claimS S) (Function.update s (S.t + 1) S.y) (Function.update e S.y (S.t + 1)) pi := by
  have hne : ∀ v ∈ S.V, v ≠ S.y := fun v hv hvy => hy (hvy ▸ hv)
  have hr : ∀ v ∈ S.V, (claimS S).reg v = S.reg v := fun v hv => by
    simp [claimS, Function.update_of_ne (hne v hv)]
  have hry : (claimS S).reg S.y = NR.fresh (S.t + 1) := by simp [claimS]
  have he : ∀ v ∈ S.V, Function.update e S.y (S.t + 1) v = e v := fun v hv => by
    simp [Function.update_of_ne (hne v hv)]
  have hey : Function.update e S.y (S.t + 1) S.y = S.t + 1 := by simp
  have hs : ∀ i ≤ S.t, Function.update s (S.t + 1) S.y i = s i := fun i hi => by
    rw [Function.update_of_ne (by omega)]
  have hsy : Function.update s (S.t + 1) S.y (S.t + 1) = S.y := by simp
  have hV : ∀ v, v ∈ (claimS S).V ↔ v = S.y ∨ v ∈ S.V := fun v => by simp [claimS]
  have hT : (claimS S).t = S.t + 1 := rfl
  have hM : (claimS S).m = S.t + 1 := rfl
  have hY : (claimS S).y = S.y := rfl
  have hpopped : popped (claimS S) = popped S := by
    ext u
    simp only [popped, Finset.mem_filter, hV]
    constructor
    · rintro ⟨rfl | hu, hp⟩
      · rw [hry] at hp; simp [NR.fresh] at hp
      · exact ⟨hu, by rwa [hr u hu] at hp⟩
    · rintro ⟨hu, hp⟩; exact ⟨Or.inr hu, by rwa [hr u hu]⟩
  have hlow : ∀ j a, j ≤ S.t → LowLe S s e j a →
      LowLe (claimS S) (Function.update s (S.t + 1) S.y) (Function.update e S.y (S.t + 1)) j a := by
    rintro j a _ (h1 | ⟨h1, _⟩ | ⟨i, h1, h2, h3⟩)
    · exact Or.inl h1
    · exact absurd h1 hy
    · exact Or.inr (Or.inr ⟨i, h1, by rw [hT]; omega, by rw [hs i h2, hr _ (h.sV i h2)]; exact h3⟩)
  have hcase : ∀ i ≤ (claimS S).t, i = S.t + 1 ∨ i ≤ S.t := fun i hi => by rw [hT] at hi; omega
  constructor
  · exact le_rfl
  · intro i hi
    rcases hcase i hi with rfl | hi
    · rw [hsy, hV]; exact Or.inl rfl
    · rw [hs i hi, hV]; exact Or.inr (h.sV i hi)
  · intro i hi
    rcases hcase i hi with rfl | hi
    · rw [hsy, hry]; rfl
    · rw [hs i hi, hr _ (h.sV i hi)]; exact h.spop i hi
  · intro i hi
    rcases hcase i hi with rfl | hi
    · rw [hsy, hry]; rfl
    · rw [hs i hi, hr _ (h.sV i hi)]; exact h.srk i hi
  · intro v hv hp
    rcases (hV v).1 hv with rfl | hv
    · rw [hry]; exact ⟨le_rfl, hsy⟩
    · rw [hr v hv] at hp ⊢
      obtain ⟨h1, h2⟩ := h.uniq v hv hp
      exact ⟨by rw [hT]; omega, by rw [hs _ h1]; exact h2⟩
  · intro i hi
    have hi' : i ≤ S.t := by rw [hT] at hi; omega
    rw [hs i hi', hr _ (h.sV i hi')]
    rcases Nat.lt_or_ge i S.t with hlt | hge
    · rw [hs (i + 1) (by omega)]; exact h.snx i hlt
    · have : i = S.t := by omega
      subst this
      rw [hsy]; exact (h.wy hy).1
  · intro i hi
    rcases hcase i hi with rfl | hi
    · rw [hsy, hry]; exact le_rfl
    · rw [hs i hi, hr _ (h.sV i hi)]; exact h.slo i hi
  · intro i hi
    rcases hcase i hi with rfl | hi
    · rw [hsy, hry]; intro hlt; simp [NR.fresh] at hlt
    · rw [hs i hi, hr _ (h.sV i hi)]
      intro hlt
      obtain ⟨h1, h2⟩ := h.slop i hi hlt
      exact ⟨(hV _).2 (Or.inr h1), by rw [he _ h1]; exact h2⟩
  · intro i hi
    rcases hcase i hi with rfl | hi
    · rw [hsy, hey]
    · rw [hs i hi, he _ (h.sV i hi)]; exact h.es i hi
  · intro v hv
    rcases (hV v).1 hv with rfl | hv
    · rw [hey, hT]
    · rw [he v hv, hT]; exact (h.ele v hv).trans (by omega)
  · intro v hv hp
    rcases (hV v).1 hv with rfl | hv
    · rw [hry] at hp; simp [NR.fresh] at hp
    · rw [hr v hv] at hp ⊢
      obtain ⟨h1, h2, h3⟩ := h.pnx v hv hp
      exact ⟨(hV _).2 (Or.inr h1), by rw [he _ h1, he v hv]; exact h2, by rw [hr _ h1]; exact h3⟩
  · intro v hv hp
    rcases (hV v).1 hv with rfl | hv
    · rw [hry] at hp; simp [NR.fresh] at hp
    · rw [hr v hv] at hp ⊢; exact h.pcur v hv hp
  · intro v hv hp
    rcases (hV v).1 hv with rfl | hv
    · rw [hry] at hp; simp [NR.fresh] at hp
    · rw [hr v hv] at hp
      refine (h.ppi v hv hp).trans (Finset.card_le_card ?_)
      intro u hu
      simp only [block, Finset.mem_filter] at hu ⊢
      exact ⟨(hV u).2 (Or.inr hu.1), by rw [hr u hu.1]; exact hu.2.1,
        by rw [he u hu.1, he v hv]; exact hu.2.2⟩
  · intro v hv hp
    rcases (hV v).1 hv with rfl | hv
    · rw [hry] at hp; simp [NR.fresh] at hp
    · rw [hr v hv] at hp; exact h.ppos v hv hp
  · rw [hpopped]
    have : (claimS S).V.card = S.V.card + 1 := Finset.card_insert_of_notMem hy
    have := h.card
    rw [hT]; omega
  · intro v hv
    rcases (hV v).1 hv with rfl | hv
    · rw [hry]; exact Nat.zero_le _
    · rw [hr v hv]; exact h.cdeg v hv
  · intro v hv q hq
    left
    rcases (hV v).1 hv with rfl | hv
    · rw [hry] at hq; simp [NR.fresh] at hq
    · rw [hr v hv] at hq
      rcases h.tst v hv q hq with ⟨h1, h2⟩ | ⟨_, _, h3⟩
      · exact ⟨(hV _).2 (Or.inr h1), by rw [he _ h1, he v hv]; exact hlow _ _ (h.ele v hv) h2⟩
      · rw [h3]
        refine ⟨(hV _).2 (Or.inl rfl), Or.inl ?_⟩
        rw [he v hv, hey]; exact (h.ele v hv).trans (by omega)
  · intro _ hlt
    rw [hM, hY, hey, hT] at hlt; omega
  · intro hn; exact absurd ((hV _).2 (Or.inl rfl)) hn

theorem inv_walk {S : SS n} {s e pi} (h : Inv G S s e pi) (hy : S.y ∈ S.V) (ht : ¬ S.AtTop) :
    Inv G (walkS G S) s e pi := by
  have key : hd G S.y (S.reg S.y).nxt ∈ S.V ∧
      min (walkS G S).m (e (hd G S.y (S.reg S.y).nxt)) = min S.m (e S.y) ∧ (walkS G S).m ≤ S.t := by
    cases hp : (S.reg S.y).pop with
    | true =>
      obtain ⟨h1, h2, -⟩ := h.pnx _ hy hp
      exact ⟨h1, by simp [walkS, hp, h2], by simpa [walkS, hp] using h.m_le⟩
    | false =>
      obtain ⟨h1, h2⟩ := h.uniq _ hy hp
      have hlt : (S.reg S.y).rk < S.t := lt_of_le_of_ne h1 fun h' => ht ⟨hy, hp, h'⟩
      have h3 := h.snx _ hlt
      have h4 := h.es _ h1
      rw [h2] at h3 h4
      have h5 := h.es ((S.reg S.y).rk + 1) hlt
      have hm := h.m_le
      refine ⟨by rw [h3]; exact h.sV _ hlt, ?_, ?_⟩
      · rw [h3, h5, h4]; simp only [walkS, hp]; simp
      · simp only [walkS, hp]; simp; omega
  obtain ⟨k1, k2, k3⟩ := key
  have hlow : ∀ j a, LowLe S s e j a → LowLe (walkS G S) s e j a := by
    rintro j a (h1 | ⟨_, h1⟩ | h1)
    · exact Or.inl h1
    · refine Or.inr (Or.inl ⟨k1, ?_⟩)
      show min (walkS G S).m (e (hd G S.y (S.reg S.y).nxt)) ≤ a
      rw [k2]; exact h1
    · exact Or.inr (Or.inr h1)
  exact {
    m_le := k3, sV := h.sV, spop := h.spop, srk := h.srk, uniq := h.uniq, snx := h.snx
    slo := h.slo, slop := h.slop, es := h.es, ele := h.ele, pnx := h.pnx, pcur := h.pcur
    ppi := h.ppi, ppos := h.ppos, card := h.card, cdeg := h.cdeg
    tst := fun v hv q hq => by
      rcases h.tst v hv q hq with ⟨h1, h2⟩ | ⟨_, h2, _⟩
      · exact Or.inl ⟨h1, hlow _ _ h2⟩
      · exact absurd hy h2
    wk := fun _ hlt => by
      have hlt' : min S.m (e S.y) < S.t := by rw [← k2]; exact hlt
      obtain ⟨h1, h2⟩ := h.wk hy hlt'
      exact ⟨h1, h2.trans k2.symm⟩
    wy := fun hn => absurd k1 hn }

theorem arr_same (r : NR) (m : ℕ) : (r.arr m).rk = r.rk ∧ (r.arr m).cur = r.cur ∧
    (r.arr m).nxt = r.nxt ∧ (r.arr m).pop = r.pop ∧ (r.arr m).lo = min r.lo m := by
  unfold NR.arr
  split_ifs with h
  · exact ⟨rfl, rfl, rfl, rfl, by simp; omega⟩
  · exact ⟨rfl, rfl, rfl, rfl, by omega⟩

theorem inv_arr {S : SS n} {s e pi} (h : Inv G S s e pi) (ht : S.AtTop) :
    Inv G (arrS S) s e pi := by
  have hsy := top_eq h ht
  have hy := ht.1
  have hm := h.m_le
  have hey : e S.y = S.t := by rw [← hsy]; exact h.es _ le_rfl
  have hry : (arrS S).reg S.y = (S.reg S.y).arr S.m := by simp [arrS]
  have hrne : ∀ v, v ≠ S.y → (arrS S).reg v = S.reg v := fun v hv => by
    simp [arrS, Function.update_of_ne hv]
  have same : ∀ v, ((arrS S).reg v).rk = (S.reg v).rk ∧ ((arrS S).reg v).cur = (S.reg v).cur ∧
      ((arrS S).reg v).nxt = (S.reg v).nxt ∧ ((arrS S).reg v).pop = (S.reg v).pop ∧
      ((arrS S).reg v).lo ≤ (S.reg v).lo := by
    intro v
    by_cases hv : v = S.y
    · subst hv
      obtain ⟨a1, a2, a3, a4, a5⟩ := arr_same (S.reg S.y) S.m
      rw [hry]; exact ⟨a1, a2, a3, a4, by omega⟩
    · rw [hrne v hv]; exact ⟨rfl, rfl, rfl, rfl, le_rfl⟩
  have hb : ∀ i, block (arrS S) e i = block S e i := fun i => by
    unfold block; exact Finset.filter_congr fun u _ => by rw [(same u).2.2.2.1]
  have hp : popped (arrS S) = popped S := by
    unfold popped; exact Finset.filter_congr fun u _ => by rw [(same u).2.2.2.1]
  have hlow : ∀ j a, j ≤ S.t → LowLe S s e j a → LowLe (arrS S) s e j a := by
    rintro j a hj (h1 | ⟨_, h1⟩ | ⟨i, h1, h2, h3⟩)
    · exact Or.inl h1
    · refine Or.inr (Or.inr ⟨S.t, hj, le_rfl, ?_⟩)
      rw [hsy, hry, (arr_same _ _).2.2.2.2]
      rw [hey] at h1; omega
    · exact Or.inr (Or.inr ⟨i, h1, h2, ((same _).2.2.2.2).trans h3⟩)
  constructor
  · exact le_rfl
  · exact h.sV
  · intro i hi; rw [(same _).2.2.2.1]; exact h.spop i hi
  · intro i hi; rw [(same _).1]; exact h.srk i hi
  · intro v hv; rw [(same _).2.2.2.1, (same _).1]; exact h.uniq v hv
  · intro i hi; rw [(same _).2.2.1]; exact h.snx i hi
  · intro i hi; exact ((same _).2.2.2.2).trans (h.slo i hi)
  · intro i hi hlt
    by_cases hit : i = S.t
    · subst hit
      rw [hsy] at hlt ⊢
      rw [hry] at hlt ⊢
      by_cases hc : S.m < (S.reg S.y).lo
      · have hlo := h.slo S.t le_rfl
        rw [hsy] at hlo
        obtain ⟨w1, w2⟩ := h.wk hy (by omega)
        rw [hsy] at w1 w2
        have e1 : ((S.reg S.y).arr S.m).lop = (S.reg S.y).nxt := by simp [NR.arr, hc]
        have e2 : ((S.reg S.y).arr S.m).lo = S.m := by simp [NR.arr, hc]
        rw [e1, e2]
        exact ⟨w1, by rw [w2, hey]; omega⟩
      · have e1 : (S.reg S.y).arr S.m = S.reg S.y := by simp [NR.arr, hc]
        rw [e1] at hlt ⊢
        have := h.slop S.t le_rfl
        rw [hsy] at this
        exact this hlt
    · have hne : s i ≠ S.y := by rw [← hsy]; exact s_ne h hi le_rfl hit
      rw [hrne _ hne] at hlt ⊢
      exact h.slop i hi hlt
  · exact h.es
  · exact h.ele
  · intro v hv; rw [(same _).2.2.2.1, (same _).2.2.1, (same _).2.2.2.1]; exact h.pnx v hv
  · intro v hv; rw [(same _).2.2.2.1, (same _).2.1]; exact h.pcur v hv
  · intro v hv; rw [(same _).2.2.2.1, hb]; exact h.ppi v hv
  · intro v hv; rw [(same _).2.2.2.1]; exact h.ppos v hv
  · rw [hp]; exact h.card
  · intro v hv; rw [(same _).2.1]; exact h.cdeg v hv
  · intro v hv q hq
    rw [(same _).2.1] at hq
    rcases h.tst v hv q hq with ⟨h1, h2⟩ | ⟨_, h2, _⟩
    · exact Or.inl ⟨h1, hlow _ _ (h.ele v hv) h2⟩
    · exact absurd hy h2
  · intro _ hlt
    have hlt' : min S.t (e S.y) < S.t := hlt
    rw [hey] at hlt'; omega
  · intro hn; exact absurd hy hn

theorem inv_launch {S : SS n} {s e pi} (h : Inv G S s e pi) (ht : S.AtTop) (hm : S.m = S.t)
    (hc : (S.reg S.y).cur < G.deg S.y) : Inv G (launchS G S) s e pi := by
  have hsy := top_eq h ht
  have hy := ht.1
  have hey : e S.y = S.t := by rw [← hsy]; exact h.es _ le_rfl
  have hry : (launchS G S).reg S.y = (S.reg S.y).launch := by simp [launchS]
  have hrne : ∀ v, v ≠ S.y → (launchS G S).reg v = S.reg v := fun v hv => by
    simp [launchS, Function.update_of_ne hv]
  have same : ∀ v, ((launchS G S).reg v).rk = (S.reg v).rk ∧
      ((launchS G S).reg v).lop = (S.reg v).lop ∧
      ((launchS G S).reg v).pop = (S.reg v).pop ∧ ((launchS G S).reg v).lo = (S.reg v).lo := by
    intro v
    by_cases hv : v = S.y
    · subst hv; rw [hry]; exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [hrne v hv]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hpne : ∀ v, (S.reg v).pop = true → v ≠ S.y := fun v hv hvy => by
    rw [hvy, ht.2.1] at hv; exact Bool.noConfusion hv
  have hb : ∀ i, block (launchS G S) e i = block S e i := fun i => by
    unfold block; exact Finset.filter_congr fun u _ => by rw [(same u).2.2.1]
  have hp : popped (launchS G S) = popped S := by
    unfold popped; exact Finset.filter_congr fun u _ => by rw [(same u).2.2.1]
  have hlow : ∀ j a, j ≤ S.t → LowLe S s e j a → LowLe (launchS G S) s e j a := by
    rintro j a hj (h1 | ⟨_, h1⟩ | ⟨i, h1, h2, h3⟩)
    · exact Or.inl h1
    · left; rw [hey, hm] at h1; omega
    · exact Or.inr (Or.inr ⟨i, h1, h2, by rw [(same _).2.2.2]; exact h3⟩)
  have hY : (launchS G S).y = hd G S.y (S.reg S.y).cur := rfl
  have hM : (launchS G S).m = S.t := hm
  constructor
  · exact h.m_le
  · exact h.sV
  · intro i hi; rw [(same _).2.2.1]; exact h.spop i hi
  · intro i hi; rw [(same _).1]; exact h.srk i hi
  · intro v hv; rw [(same _).2.2.1, (same _).1]; exact h.uniq v hv
  · intro i hi
    have hi' : i < S.t := hi
    have hne : s i ≠ S.y := by rw [← hsy]; exact s_ne h hi'.le le_rfl hi'.ne
    rw [hrne _ hne]; exact h.snx i hi
  · intro i hi; rw [(same _).2.2.2]; exact h.slo i hi
  · intro i hi; rw [(same _).2.2.2, (same _).2.1]; exact h.slop i hi
  · exact h.es
  · exact h.ele
  · intro v hv hpv
    rw [(same _).2.2.1] at hpv
    rw [hrne v (hpne v hpv), (same _).2.2.1]
    exact h.pnx v hv hpv
  · intro v hv hpv
    rw [(same _).2.2.1] at hpv
    rw [hrne v (hpne v hpv)]
    exact h.pcur v hv hpv
  · intro v hv; rw [(same _).2.2.1, hb]; exact h.ppi v hv
  · intro v hv; rw [(same _).2.2.1]; exact h.ppos v hv
  · rw [hp]; exact h.card
  · intro v hv
    by_cases hvy : v = S.y
    · subst hvy; rw [hry]; exact hc
    · rw [hrne v hvy]; exact h.cdeg v hv
  · intro v hv q hq
    have old : q < (S.reg v).cur → hd G v q ∈ (launchS G S).V ∧
        LowLe (launchS G S) s e (e v) (e (hd G v q)) := by
      intro hq
      rcases h.tst v hv q hq with ⟨h1, h2⟩ | ⟨_, h2, _⟩
      · exact ⟨h1, hlow _ _ (h.ele v hv) h2⟩
      · exact absurd hy h2
    by_cases hvy : v = S.y
    · subst hvy
      rw [hry] at hq
      have hq' : q < (S.reg S.y).cur + 1 := hq
      rcases Nat.lt_or_ge q (S.reg S.y).cur with hlt | hge
      · exact Or.inl (old hlt)
      · have hqe : q = (S.reg S.y).cur := by omega
        by_cases hin : hd G S.y q ∈ S.V
        · left
          refine ⟨hin, Or.inr (Or.inl ⟨?_, ?_⟩)⟩
          · rw [hY, ← hqe]; exact hin
          · rw [hY, ← hqe]; exact min_le_right _ _
        · right
          exact ⟨hsy.symm, by rw [hY, ← hqe]; exact hin, by rw [hY, hqe]⟩
    · rw [hrne v hvy] at hq; exact Or.inl (old hq)
  · intro hin _
    have hT : (launchS G S).t = S.t := rfl
    rw [hT, hsy, hry, hM, hY]
    rw [hY] at hin
    have hle := h.ele _ hin
    exact ⟨hin, by show e (hd G S.y (S.reg S.y).cur) = _; omega⟩
  · intro _
    have hT : (launchS G S).t = S.t := rfl
    rw [hT, hsy, hry]; exact ⟨rfl, hm⟩

theorem inv_pop {S : SS n} {s e pi} (h : Inv G S s e pi) (ht : S.AtTop) (hm : S.m = S.t)
    (hc : G.deg S.y ≤ (S.reg S.y).cur) (hl : (S.reg S.y).lo < S.t) :
    ∃ e' pi', Inv G (popS G S) s e' pi' := by
  have hsy := top_eq h ht
  have hy := ht.1
  have hey : e S.y = S.t := by rw [← hsy]; exact h.es _ le_rfl
  set l := (S.reg S.y).lo with hldef
  obtain ⟨hh1, hh2⟩ : hd G S.y (S.reg S.y).lop ∈ S.V ∧ e (hd G S.y (S.reg S.y).lop) = l := by
    have := h.slop S.t le_rfl
    rw [hsy] at this
    exact this hl
  set b := hd G S.y (S.reg S.y).lop with hbdef
  have hby : b ≠ S.y := fun hb => by rw [hb, hey] at hh2; omega
  have hry : (popS G S).reg S.y = (S.reg S.y).popd := by simp [popS]
  have hrne : ∀ v, v ≠ S.y → (popS G S).reg v = S.reg v := fun v hv => by
    simp [popS, Function.update_of_ne hv]
  have hT : (popS G S).t = S.t - 1 := rfl
  have hM : (popS G S).m = S.t - 1 := rfl
  have hY : (popS G S).y = b := rfl
  have hpy : ((popS G S).reg S.y).pop = true := by rw [hry]; rfl
  have hsne : ∀ i, i ≤ S.t - 1 → s i ≠ S.y := fun i hi => by
    rw [← hsy]; exact s_ne h (by omega) le_rfl (by omega)
  let e' : Fin n → ℕ := fun v => if e v = S.t then l else e v
  have he1 : ∀ v, e v = S.t → e' v = l := fun v hv => by simp [e', hv]
  have he2 : ∀ v, e v ≠ S.t → e' v = e v := fun v hv => by simp [e', hv]
  let B := (block S e l).card
  let pi' : Fin n → ℕ := fun v =>
    if v = S.y then B + 1 else if e v = S.t then pi v + B + 1 else pi v
  have hp1 : pi' S.y = B + 1 := by simp [pi']
  have hp2 : ∀ v, v ≠ S.y → e v = S.t → pi' v = pi v + B + 1 := fun v h1 h2 => by simp [pi', h1, h2]
  have hp3 : ∀ v, v ≠ S.y → e v ≠ S.t → pi' v = pi v := fun v h1 h2 => by simp [pi', h1, h2]
  have hpne : ∀ v, (S.reg v).pop = true → v ≠ S.y := fun v hv hvy => by
    rw [hvy, ht.2.1] at hv; exact Bool.noConfusion hv
  -- the block entering at `l` takes the block of `S.t` and the popped node
  have hbl : (block (popS G S) e' l).card = B + (block S e S.t).card + 1 := by
    have hset : block (popS G S) e' l = insert S.y (block S e l ∪ block S e S.t) := by
      ext u
      simp only [block, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
      by_cases hu : u = S.y
      · subst hu
        simp only [true_or, iff_true]
        exact ⟨hy, hpy, he1 _ hey⟩
      · rw [hrne u hu]
        have hVV : u ∈ (popS G S).V ↔ u ∈ S.V := Iff.rfl
        rw [hVV]
        by_cases hue : e u = S.t
        · rw [he1 u hue]
          simp only [hu, false_or, hue]
          constructor
          · rintro ⟨h1, h2, -⟩; exact Or.inr ⟨h1, h2, trivial⟩
          · rintro (⟨h1, h2, -⟩ | ⟨h1, h2, -⟩) <;> exact ⟨h1, h2, trivial⟩
        · rw [he2 u hue]
          simp only [hu, false_or]
          constructor
          · intro h1; exact Or.inl h1
          · rintro (h1 | ⟨-, -, h1⟩)
            · exact h1
            · exact absurd h1 hue
    have hn1 : S.y ∉ block S e l ∪ block S e S.t := by
      simp [block, ht.2.1]
    have hd1 : Disjoint (block S e l) (block S e S.t) := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      simp only [block, Finset.mem_filter] at h1 h2
      have := h1.2.2; have := h2.2.2; omega
    rw [hset, Finset.card_insert_of_notMem hn1, Finset.card_union_of_disjoint hd1]
  have hbo : ∀ i, i ≠ l → i ≠ S.t → block (popS G S) e' i = block S e i := by
    intro i h1 h2
    ext u
    simp only [block, Finset.mem_filter]
    by_cases hu : u = S.y
    · subst hu
      constructor
      · rintro ⟨_, _, h3⟩; rw [he1 _ hey] at h3; exact absurd h3.symm h1
      · rintro ⟨_, h3, _⟩; rw [ht.2.1] at h3; exact Bool.noConfusion h3
    · rw [hrne u hu]
      by_cases hue : e u = S.t
      · rw [he1 u hue]
        constructor
        · rintro ⟨_, _, h3⟩; exact absurd h3.symm h1
        · rintro ⟨_, _, h3⟩; exact absurd (h3.symm.trans hue) h2
      · rw [he2 u hue]; exact Iff.rfl
  have hlow1 : ∀ j a, j ≤ S.t - 1 → LowLe S s e j a → LowLe (popS G S) s e' j a := by
    have hbig : ∀ j a, l ≤ a → LowLe (popS G S) s e' j a := fun j a hla => by
      refine Or.inr (Or.inl ⟨hh1, ?_⟩)
      rw [hY, he2 b (by omega), hh2]; exact (min_le_right _ _).trans hla
    rintro j a hj (h1 | ⟨_, h1⟩ | ⟨i, h1, h2, h3⟩)
    · exact Or.inl h1
    · rw [hey, hm] at h1; exact hbig j a (by omega)
    · by_cases hi : i = S.t
      · subst hi; rw [hsy] at h3; exact hbig j a h3
      · refine Or.inr (Or.inr ⟨i, h1, by rw [hT]; omega, ?_⟩)
        rw [hrne _ (hsne i (by omega))]; exact h3
  have hlow : ∀ v w, v ∈ S.V → w ∈ S.V → LowLe S s e (e v) (e w) →
      LowLe (popS G S) s e' (e' v) (e' w) := by
    intro v w hv hw hvw
    have hvle := h.ele v hv
    -- both sides may be moved from `S.t` to `l`
    have hR : ∀ j, LowLe (popS G S) s e' j l := fun j => by
      refine Or.inr (Or.inl ⟨hh1, ?_⟩)
      rw [hY, he2 b (by omega), hh2]; exact min_le_right _ _
    by_cases hwe : e w = S.t
    · rw [he1 w hwe]; exact hR _
    · rw [he2 w hwe]
      by_cases hve : e v = S.t
      · rw [he1 v hve]
        left
        rw [hve] at hvw
        have hwle := h.ele w hw
        rcases hvw with h1 | ⟨_, h1⟩ | ⟨i, h1, h2, h3⟩
        · omega
        · rw [hey, hm] at h1; omega
        · have : i = S.t := by omega
          subst this; rw [hsy] at h3; exact h3
      · rw [he2 v hve]; exact hlow1 _ _ (by omega) hvw
  refine ⟨e', pi', ?_⟩
  constructor
  · exact le_rfl
  · intro i hi; rw [hT] at hi; exact h.sV i (by omega)
  · intro i hi; rw [hT] at hi; rw [hrne _ (hsne i hi)]; exact h.spop i (by omega)
  · intro i hi; rw [hT] at hi; rw [hrne _ (hsne i hi)]; exact h.srk i (by omega)
  · intro v hv hp
    have hvy : v ≠ S.y := fun hvy => by rw [hvy, hpy] at hp; exact Bool.noConfusion hp
    rw [hrne v hvy] at hp ⊢
    obtain ⟨h1, h2⟩ := h.uniq v hv hp
    refine ⟨?_, h2⟩
    have : (S.reg v).rk ≠ S.t := fun h' => hvy (by rw [← h2, h', hsy])
    rw [hT]; omega
  · intro i hi; rw [hT] at hi; rw [hrne _ (hsne i (by omega))]; exact h.snx i (by omega)
  · intro i hi; rw [hT] at hi; rw [hrne _ (hsne i hi)]; exact h.slo i (by omega)
  · intro i hi hlt
    rw [hT] at hi
    rw [hrne _ (hsne i hi)] at hlt ⊢
    obtain ⟨h1, h2⟩ := h.slop i (by omega) hlt
    exact ⟨h1, by rw [he2 _ (by omega)]; exact h2⟩
  · intro i hi
    rw [hT] at hi
    have := h.es i (by omega)
    rw [he2 _ (by omega)]; exact this
  · intro v hv
    have := h.ele v hv
    rw [hT]
    by_cases hve : e v = S.t
    · rw [he1 v hve]; omega
    · rw [he2 v hve]; omega
  · intro v hv hp
    by_cases hvy : v = S.y
    · subst hvy
      rw [hry]
      show b ∈ S.V ∧ e' b = e' S.y ∧ (((popS G S).reg b).pop = true → pi' b < pi' S.y)
      refine ⟨hh1, by rw [he2 b (by omega), he1 _ hey, hh2], fun hpb => ?_⟩
      rw [hrne b hby] at hpb
      have := h.ppi b hh1 hpb
      rw [hh2] at this
      rw [hp1, hp3 b hby (by omega)]
      show pi b < B + 1
      exact Nat.lt_succ_of_le this
    · rw [hrne v hvy] at hp ⊢
      obtain ⟨h1, h2, h3⟩ := h.pnx v hv hp
      refine ⟨h1, ?_, fun hpb => ?_⟩
      · by_cases hve : e v = S.t
        · rw [he1 v hve, he1 _ (h2.trans hve)]
        · rw [he2 v hve, he2 _ (by rw [h2]; exact hve)]; exact h2
      · by_cases hny : hd G v (S.reg v).nxt = S.y
        · have hve : e v = S.t := by rw [← h2, hny]; exact hey
          rw [hny, hp1, hp2 v hvy hve]
          have := h.ppos v hv hp
          omega
        · rw [hrne _ hny] at hpb
          have := h3 hpb
          by_cases hve : e v = S.t
          · rw [hp2 v hvy hve, hp2 _ hny (h2.trans hve)]; omega
          · rw [hp3 v hvy hve, hp3 _ hny (by rw [h2]; exact hve)]; exact this
  · intro v hv hp
    by_cases hvy : v = S.y
    · subst hvy; rw [hry]; exact hc
    · rw [hrne v hvy] at hp ⊢; exact h.pcur v hv hp
  · intro v hv hp
    by_cases hvy : v = S.y
    · subst hvy
      rw [he1 _ hey, hbl, hp1]; omega
    · rw [hrne v hvy] at hp
      have hpp := h.ppi v hv hp
      by_cases hve : e v = S.t
      · rw [he1 v hve, hbl, hp2 v hvy hve]
        rw [hve] at hpp; omega
      · rw [he2 v hve, hp3 v hvy hve]
        by_cases hvl : e v = l
        · rw [hvl, hbl]
          rw [hvl] at hpp
          have : pi v ≤ B := hpp
          omega
        · rw [hbo _ hvl hve]; exact hpp
  · intro v hv hp
    by_cases hvy : v = S.y
    · subst hvy; rw [hp1]; omega
    · rw [hrne v hvy] at hp
      have := h.ppos v hv hp
      by_cases hve : e v = S.t
      · rw [hp2 v hvy hve]; omega
      · rw [hp3 v hvy hve]; exact this
  · have hset : popped (popS G S) = insert S.y (popped S) := by
      ext u
      simp only [popped, Finset.mem_filter, Finset.mem_insert]
      by_cases hu : u = S.y
      · subst hu; simp only [true_or, iff_true]; exact ⟨hy, hpy⟩
      · rw [hrne u hu]; simp only [hu, false_or]; exact Iff.rfl
    have hn : S.y ∉ popped S := by simp [popped, ht.2.1]
    have hcard := h.card
    have hVc : (popS G S).V.card = S.V.card := rfl
    rw [hset, Finset.card_insert_of_notMem hn, hT, hVc]; omega
  · intro v hv
    by_cases hvy : v = S.y
    · subst hvy; rw [hry]; exact h.cdeg _ hy
    · rw [hrne v hvy]; exact h.cdeg v hv
  · intro v hv q hq
    left
    have hq' : q < (S.reg v).cur := by
      by_cases hvy : v = S.y
      · subst hvy; rw [hry] at hq; exact hq
      · rwa [hrne v hvy] at hq
    rcases h.tst v hv q hq' with ⟨h1, h2⟩ | ⟨_, h2, _⟩
    · exact ⟨h1, hlow v _ hv h1 h2⟩
    · exact absurd hy h2
  · intro _ _
    rw [hT, hM, hY, hrne _ (hsne _ le_rfl), h.snx (S.t - 1) (by omega),
      show S.t - 1 + 1 = S.t by omega, hsy, he1 _ hey, he2 b (by omega), hh2]
    exact ⟨hy, by omega⟩
  · intro hn; exact absurd hh1 hn

/-! ## The search is never stuck before every node is claimed -/

/-- A set of nodes that is closed under arcs and not empty is the whole strongly connected graph. -/
theorem closed_all (hsc : G.StronglyConnected) (Q : Fin n → Prop) (v : Fin n) (hv : Q v)
    (hQ : ∀ u, Q u → ∀ p : Fin (G.deg u), Q (G.head u p)) : ∀ u, Q u := by
  have : ∀ a u, G.Reach a u → Q a → Q u := by
    intro a u hr
    induction hr with
    | refl => exact id
    | step a p u _ ih => exact fun ha => ih (hQ a ha p)
  exact fun u => this v u (hsc v u) hv

/-- **A stuck search has claimed every node** (strong connectivity is used only here). -/
theorem all_claimed_of_stuck (hsc : G.StronglyConnected) {S : SS n} {s e pi}
    (h : Inv G S s e pi) (hs : S.Stuck G) : ∀ v, v ∈ S.V := by
  obtain ⟨ht, hc, hl, hm⟩ := hs
  have hsy := top_eq h ht
  have hey : e S.y = S.t := by rw [← hsy]; exact h.es _ le_rfl
  refine fun v => (closed_all hsc (fun v => v ∈ S.V ∧ e v = S.t) S.y ⟨ht.1, hey⟩ ?_ v).1
  rintro u ⟨hu, hue⟩ p
  have hcur : G.deg u ≤ (S.reg u).cur := by
    cases hp : (S.reg u).pop with
    | true => exact h.pcur u hu hp
    | false =>
      obtain ⟨h1, h2⟩ := h.uniq u hu hp
      have h3 := h.es _ h1
      rw [h2, hue] at h3
      have : u = S.y := by rw [← h2, ← h3, hsy]
      rw [this]; exact hc
  rcases h.tst u hu p.val (lt_of_lt_of_le p.isLt hcur) with ⟨h1, h2⟩ | ⟨_, h2, _⟩
  · rw [hd_port] at h1 h2
    refine ⟨h1, le_antisymm (h.ele _ h1) ?_⟩
    rw [hue] at h2
    rcases h2 with h2 | ⟨_, h2⟩ | ⟨i, h2, h3, h4⟩
    · exact h2
    · rw [hey] at h2; omega
    · have : i = S.t := by omega
      subst this; rw [hsy] at h4; omega
  · exact absurd ht.1 h2

/-! ## The number of steps -/

/-- The distance bound to the top along the pointers. -/
def mu (S : SS n) (pi : Fin n → ℕ) : ℕ :=
  if S.y ∈ S.V then (if (S.reg S.y).pop then pi S.y + S.t + 1 else S.t - (S.reg S.y).rk) else 0

/-- Ports tried, nodes popped, nodes claimed. -/
def ev (S : SS n) : ℕ := (∑ v ∈ S.V, (S.reg v).cur) + (popped S).card + S.V.card

theorem mu_le {S : SS n} {s e pi} (h : Inv G S s e pi) : mu S pi ≤ S.V.card := by
  have hc := h.card
  unfold mu
  split_ifs with h1 h2
  · have h3 := h.ppi _ h1 h2
    have h4 : (block S e (e S.y)).card ≤ (popped S).card := by
      apply Finset.card_le_card
      intro u hu
      simp only [block, popped, Finset.mem_filter] at hu ⊢
      exact ⟨hu.1, hu.2.1⟩
    omega
  · omega
  · omega

/-- The invariant together with the count of the steps made so far. -/
def Good (G : DiGraph n) (C : ℕ) (S : SS n) (k : ℕ) : Prop :=
  ∃ s e pi, Inv G S s e pi ∧ k + mu S pi ≤ ev S * C

theorem good_init (C : ℕ) (v : Fin n) : Good G C (initS v) 0 :=
  ⟨_, _, _, inv_init v, by simp [mu, initS, NR.fresh]⟩

theorem ev_arr {S : SS n} : ev (arrS S) = ev S := by
  have hc : ∀ v, ((arrS S).reg v).cur = (S.reg v).cur ∧ ((arrS S).reg v).pop = (S.reg v).pop := by
    intro v
    by_cases hv : v = S.y
    · subst hv; simp [arrS, (arr_same _ _).2.1, (arr_same _ _).2.2.2.1]
    · simp [arrS, Function.update_of_ne hv]
  have h1 : (arrS S).V = S.V := rfl
  unfold ev popped
  rw [h1, Finset.sum_congr rfl fun v _ => (hc v).1,
    Finset.filter_congr fun v _ => by rw [(hc v).2]]

theorem atTop_arr {S : SS n} (ht : S.AtTop) : (arrS S).AtTop := by
  refine ⟨ht.1, ?_, ?_⟩
  · show ((arrS S).reg S.y).pop = false
    simp [arrS, (arr_same _ _).2.2.2.1, ht.2.1]
  · show ((arrS S).reg S.y).rk = S.t
    simp [arrS, (arr_same _ _).1, ht.2.2]

/-- **Every step that is not stuck is paid for.** -/
theorem steps_step {C : ℕ} {S : SS n} {k : ℕ} (h : Good G C S k) (hs : ¬ (arrS S).Stuck G)
    (hC : (stepS G S).V.card < C) : Good G C (stepS G S) (k + 1) := by
  classical
  obtain ⟨s, e, pi, hi, hk⟩ := h
  by_cases hy : S.y ∈ S.V
  · by_cases ht : S.AtTop
    · have ha := inv_arr hi ht
      have hta := atTop_arr ht
      have hk0 : k ≤ ev (arrS S) * C := by rw [ev_arr]; omega
      have hYa : (arrS S).y = S.y := rfl
      have hTa : (arrS S).t = S.t := rfl
      by_cases hc : ((arrS S).reg S.y).cur < G.deg S.y
      · have hst : stepS G S = launchS G (arrS S) := by simp [stepS, hy, ht, hc]
        rw [hst] at hC ⊢
        have hl := inv_launch ha hta rfl hc
        refine ⟨s, e, pi, hl, ?_⟩
        have hmu := mu_le hl
        have hev : ev (launchS G (arrS S)) = ev (arrS S) + 1 := by
          set A := arrS S
          have hrne : ∀ v, v ≠ A.y → (launchS G A).reg v = A.reg v := fun v hv => by
            simp [launchS, Function.update_of_ne hv]
          have hry : (launchS G A).reg A.y = (A.reg A.y).launch := by simp [launchS]
          have hsum : ∑ v ∈ A.V, ((launchS G A).reg v).cur = ∑ v ∈ A.V, (A.reg v).cur + 1 := by
            rw [← Finset.add_sum_erase _ _ hta.1, ← Finset.add_sum_erase _ _ hta.1, hry,
              Finset.sum_congr rfl fun v hv => by rw [hrne v (Finset.ne_of_mem_erase hv)]]
            simp only [NR.launch]; omega
          have hpp : popped (launchS G A) = popped A := by
            unfold popped
            refine Finset.filter_congr fun u _ => ?_
            by_cases hu : u = A.y
            · subst hu; rw [hry]; rfl
            · rw [hrne u hu]
          have hV : (launchS G A).V = A.V := rfl
          unfold ev
          rw [hpp, hV, hsum]; omega
        rw [hev, Nat.add_mul, Nat.one_mul]; omega
      · by_cases hl : ((arrS S).reg S.y).lo < S.t
        · have hst : stepS G S = popS G (arrS S) := by simp [stepS, hy, ht, hc, hl]
          rw [hst] at hC ⊢
          obtain ⟨e', pi', hp⟩ := inv_pop ha hta rfl (not_lt.1 hc) hl
          refine ⟨s, e', pi', hp, ?_⟩
          have hmu := mu_le hp
          have hev : ev (popS G (arrS S)) = ev (arrS S) + 1 := by
            set A := arrS S
            have hrne : ∀ v, v ≠ A.y → (popS G A).reg v = A.reg v := fun v hv => by
              simp [popS, Function.update_of_ne hv]
            have hry : (popS G A).reg A.y = (A.reg A.y).popd := by simp [popS]
            have hsum : ∑ v ∈ A.V, ((popS G A).reg v).cur = ∑ v ∈ A.V, (A.reg v).cur := by
              refine Finset.sum_congr rfl fun v _ => ?_
              by_cases hv : v = A.y
              · subst hv; rw [hry]; rfl
              · rw [hrne v hv]
            have hpp : popped (popS G A) = insert A.y (popped A) := by
              ext u
              simp only [popped, Finset.mem_filter, Finset.mem_insert]
              by_cases hu : u = A.y
              · subst hu; simp only [true_or, iff_true]; exact ⟨hta.1, by rw [hry]; rfl⟩
              · rw [hrne u hu]; simp only [hu, false_or]; exact Iff.rfl
            have hn : A.y ∉ popped A := by simp [popped, hta.2.1]
            have hV : (popS G A).V = A.V := rfl
            unfold ev
            rw [hpp, hV, hsum, Finset.card_insert_of_notMem hn]; omega
          rw [hev, Nat.add_mul, Nat.one_mul]; omega
        · exact absurd ⟨hta, not_lt.1 hc, not_lt.1 hl, le_rfl⟩ hs
    · have hst : stepS G S = walkS G S := by simp [stepS, hy, ht]
      rw [hst]
      have hw := inv_walk hi hy ht
      refine ⟨s, e, pi, hw, ?_⟩
      have hev : ev (walkS G S) = ev S := rfl
      rw [hev]
      have hdec : mu (walkS G S) pi + 1 ≤ mu S pi := by
        have hY : (walkS G S).y = hd G S.y (S.reg S.y).nxt := rfl
        have hR : (walkS G S).reg = S.reg := rfl
        have hT : (walkS G S).t = S.t := rfl
        have hV : (walkS G S).V = S.V := rfl
        unfold mu
        rw [hY, hR, hT, hV]
        cases hp : (S.reg S.y).pop with
        | true =>
          obtain ⟨h1, -, h3⟩ := hi.pnx _ hy hp
          rw [ite_eq_left h1, ite_eq_left hy]
          cases hq : (S.reg (hd G S.y (S.reg S.y).nxt)).pop with
          | true => have := h3 hq; simp; omega
          | false => simp; omega
        | false =>
          obtain ⟨h1, h2⟩ := hi.uniq _ hy hp
          have hlt : (S.reg S.y).rk < S.t := lt_of_le_of_ne h1 fun h' => ht ⟨hy, hp, h'⟩
          have h3 := hi.snx _ hlt
          rw [h2] at h3
          rw [h3, ite_eq_left (hi.sV _ hlt), ite_eq_left hy, hi.spop _ hlt, hi.srk _ hlt]
          simp; omega
      omega
  · have hst : stepS G S = claimS S := by simp [stepS, hy]
    rw [hst] at hC ⊢
    have hcl := inv_claim hi hy
    refine ⟨_, _, _, hcl, ?_⟩
    have hmu := mu_le hcl
    have hcard : (claimS S).V.card = S.V.card + 1 := Finset.card_insert_of_notMem hy
    have hrne : ∀ v ∈ S.V, (claimS S).reg v = S.reg v := fun v hv => by
      have : v ≠ S.y := fun hvy => hy (hvy ▸ hv)
      simp [claimS, Function.update_of_ne this]
    have hry : (claimS S).reg S.y = NR.fresh (S.t + 1) := by simp [claimS]
    have hsum : ∑ v ∈ (claimS S).V, ((claimS S).reg v).cur = ∑ v ∈ S.V, (S.reg v).cur := by
      have hV : (claimS S).V = insert S.y S.V := rfl
      rw [hV, Finset.sum_insert hy, hry, Finset.sum_congr rfl fun v hv => by rw [hrne v hv]]
      simp [NR.fresh]
    have hpp : (popped S).card ≤ (popped (claimS S)).card := by
      apply Finset.card_le_card
      intro u hu
      simp only [popped, Finset.mem_filter] at hu ⊢
      exact ⟨Finset.mem_insert_of_mem hu.1, by rw [hrne u hu.1]; exact hu.2⟩
    have hev : ev S + 1 ≤ ev (claimS S) := by unfold ev; rw [hsum, hcard]; omega
    have := Nat.mul_le_mul_right C hev
    rw [Nat.add_mul, Nat.one_mul] at this
    omega

/-- **The invariant is kept by every step.** -/
theorem inv_step {S : SS n} (h : ∃ s e pi, Inv G S s e pi) (hs : ¬ (arrS S).Stuck G) :
    ∃ s e pi, Inv G (stepS G S) s e pi := by
  obtain ⟨s, e, pi, hi⟩ := h
  have hg : Good G ((stepS G S).V.card + 1 + mu S pi) S 0 := by
    refine ⟨s, e, pi, hi, ?_⟩
    have hpos : 1 ≤ ev S := by
      have := hi.card
      unfold ev; omega
    have := Nat.mul_le_mul_right ((stepS G S).V.card + 1 + mu S pi) hpos
    omega
  obtain ⟨s', e', pi', hi', -⟩ := steps_step hg hs (by omega)
  exact ⟨s', e', pi', hi'⟩

/-- **The number of steps of a search**: with fewer than `C` nodes claimed and out-degrees at most
`D`, at most `C * (D + 2) * C`. -/
theorem steps_le {C D : ℕ} {S : SS n} {k : ℕ} (h : Good G C S k) (hD : ∀ v, G.deg v ≤ D)
    (hC : S.V.card ≤ C) : k ≤ C * (D + 2) * C := by
  obtain ⟨s, e, pi, hi, hk⟩ := h
  have h1 : ∑ v ∈ S.V, (S.reg v).cur ≤ S.V.card * D := by
    rw [← smul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun v hv => (hi.cdeg v hv).trans (hD v)
  have h2 : (popped S).card ≤ S.V.card := Finset.card_le_card (Finset.filter_subset _ _)
  have h3 : ev S ≤ C * (D + 2) := by
    have := Nat.mul_le_mul_right D hC
    unfold ev; rw [Nat.mul_add]; omega
  have := Nat.mul_le_mul_right C h3
  omega

end

end MobilityMatters.Survey.Dispersion.DirectedTime

#print axioms MobilityMatters.Survey.Dispersion.DirectedTime.all_claimed_of_stuck
#print axioms MobilityMatters.Survey.Dispersion.DirectedTime.steps_step
#print axioms MobilityMatters.Survey.Dispersion.DirectedTime.steps_le
