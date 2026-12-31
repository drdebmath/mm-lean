module

public import MobilityMatters.Papers.Dobrev2006TimeGraph

@[expose] public section

/-!
# The adversary of the `Ω(n²)` lower bound (`proof/bhs-time-lower-bound.md`, §4)

The final configuration `cF` (`bh` at the far end of the spine, no chord redirected), the
neighbour lists of its nodes written out, and the cell index of a node.
-/

namespace MobilityMatters.Papers.Dobrev2006TimeLower

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel

variable {M d : ℕ}

/-! ## The final configuration -/

/-- `bh` between the two far hubs; no chord redirected. -/
def cF (M d : ℕ) : Cfg M d := ⟨nd false (M - 1) (d - 1), none, 0⟩

section CF

variable (hM : 1 ≤ M) (hd : 4 ≤ d)
include hM hd

lemma cF_gu : (cF M d).gu = .cell false ⟨M - 1, by omega⟩ ⟨d - 1, by omega⟩ :=
  nd_eq false (by omega) (by omega)

lemma cF_gv : (cF M d).gv = .cell true ⟨M - 1, by omega⟩ ⟨d - 1, by omega⟩ := by
  rw [Cfg.gv, cF_gu hM hd]
  simp only [bsucc]
  rw [dif_neg (by simp; omega), dif_neg (by simp; omega)]

lemma cF_ok : (cF M d).Ok where
  hM := hM
  hd := hd
  gap := Or.inr (Or.inl ⟨⟨M - 1, by omega⟩, ⟨d - 1, by omega⟩, cF_gu hM hd, by simp; omega⟩)
  hm := by simp [cF]; omega
  red_lt := by intro s j h; simp [cF] at h
  red_gap := by intro s j o h; simp [cF] at h

end CF

/-! ## The neighbours of a cell node, inwards and outwards -/

/-- The inward neighbour of `(s, j, o)` on the spine. -/
def inN (s : Bool) (j o : ℕ) : Nd M d :=
  if 0 < o then nd s j (o - 1) else if 0 < j then nd s (j - 1) (d - 1) else .home

/-- The outward neighbour of `(s, j, o)` in the final graph. -/
def outN (s : Bool) (j o : ℕ) : Nd M d :=
  if o + 1 < d then nd s j (o + 1) else if j + 1 < M then nd s (j + 1) 0 else .bh

/-- The **cell index** of a node: `0` at the home base, `j + 1` on the right, `-(j + 1)` on the
left (and `0` at `bh`, never used). -/
def idx : Nd M d → ℤ
  | .home => 0
  | .bh => 0
  | .cell false j _ => j.val + 1
  | .cell true j _ => -(j.val + 1)

section Lists

variable (hM : 1 ≤ M) (hd : 4 ≤ d)
include hM hd

lemma cF_inw (s : Bool) (j : Fin M) (o : Fin d) :
    inw (cF M d) (.cell s j o) s = inN s j.val o.val := by
  obtain ⟨j, hj⟩ := j; obtain ⟨o, ho⟩ := o
  cases s
  · simp only [inw, Bool.false_eq_true, ite_false, pred]
    rw [cF_gv hM hd, if_neg (by simp), if_neg (by simp)]
    simp only [bpred, inN]
    split_ifs <;> simp_all [nd] <;> first | omega | exact ⟨by omega, by omega⟩
  · simp only [inw, ite_true, succ]
    rw [cF_gu hM hd, if_neg (by simp), if_neg (by simp)]
    simp only [bsucc, inN]
    split_ifs <;> simp_all [nd] <;> first | omega | exact ⟨by omega, by omega⟩

lemma cF_outw (s : Bool) (j : Fin M) (o : Fin d) :
    outw (cF M d) (.cell s j o) s = outN s j.val o.val := by
  have hj := j.isLt; have ho := o.isLt
  cases s
  · simp only [outw, Bool.false_eq_true, ite_false, succ]
    rw [cF_gu hM hd]
    by_cases hf : j.val + 1 = M ∧ o.val + 1 = d
    · obtain ⟨hf1, hf2⟩ := hf
      have e1 : j = ⟨M - 1, by omega⟩ := Fin.ext (by simp; omega)
      have e2 : o = ⟨d - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [if_pos (by rw [e1, e2])]
      simp only [outN]
      rw [if_neg (by omega), if_neg (by omega)]
    · rw [if_neg (by simp [Fin.ext_iff]; omega), if_neg (by simp)]
      simp only [bsucc, outN]
      split_ifs <;> simp_all [nd] <;> omega
  · simp only [outw, ite_true, pred]
    rw [cF_gv hM hd]
    by_cases hf : j.val + 1 = M ∧ o.val + 1 = d
    · obtain ⟨hf1, hf2⟩ := hf
      have e1 : j = ⟨M - 1, by omega⟩ := Fin.ext (by simp; omega)
      have e2 : o = ⟨d - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [if_pos (by rw [e1, e2])]
      simp only [outN]
      rw [if_neg (by omega), if_neg (by omega)]
    · rw [if_neg (by simp [Fin.ext_iff]; omega), if_neg (by simp)]
      simp only [bpred, outN]
      split_ifs <;> simp_all [nd] <;> omega

lemma cF_succ_home : succ (cF M d) .home = nd false 0 0 := by
  simp only [succ]
  rw [cF_gu hM hd, if_neg (by simp), if_neg (by simp)]
  rfl

lemma cF_pred_home : pred (cF M d) .home = nd true 0 0 := by
  simp only [pred]
  rw [cF_gv hM hd, if_neg (by simp), if_neg (by simp)]
  rfl

lemma cF_chordT (s : Bool) (j o : ℕ) : chordT (cF M d) s j o = nd s j (d - 1) := by
  simp [chordT, redB, cF]

lemma cF_chordsInto (s : Bool) (j : ℕ) :
    chordsInto (cF M d) s j = (List.range (d - 2)).map (fun o' => nd s j o') := by
  simp [chordsInto, redB, cF]

/-- The list of the home base in the final graph. -/
lemma nb_home (hub : Nd M d → Bool) : nb (cF M d) hub .home = [nd false 0 0, nd true 0 0] := by
  simp only [nb, cF_succ_home hM hd, cF_pred_home hM hd]

/-- The list of a node with a chord. -/
lemma nb_chord (hub : Nd M d → Bool) (s : Bool) (j : Fin M) (o : Fin d) (ho : o.val + 2 < d) :
    nb (cF M d) hub (.cell s j o) = inN s j.val o.val :: (if hub (.cell s j o) then
      [outN s j.val o.val, nd s j.val (d - 1)] else [nd s j.val (d - 1), outN s j.val o.val]) := by
  simp only [nb, if_pos ho, cF_inw hM hd, cF_outw hM hd, cF_chordT hM hd]

/-- The list of the hub's spine neighbour. -/
lemma nb_ps (hub : Nd M d → Bool) (s : Bool) (j : Fin M) (o : Fin d) (ho : o.val + 2 = d) :
    nb (cF M d) hub (.cell s j o) = [inN s j.val o.val, outN s j.val o.val] := by
  simp only [nb, if_neg (show ¬ (o.val + 2 < d) by omega), if_pos ho, cF_inw hM hd, cF_outw hM hd]

/-- The list of a hub. -/
lemma nb_hub (hub : Nd M d → Bool) (s : Bool) (j : Fin M) (o : Fin d) (ho : o.val + 1 = d) :
    nb (cF M d) hub (.cell s j o) = inN s j.val o.val ::
      ((List.range (d - 2)).map (fun o' => nd s j.val o') ++ [outN s j.val o.val]) := by
  simp only [nb, if_neg (show ¬ (o.val + 2 < d) by omega), if_neg (show ¬ (o.val + 2 = d) by omega),
    cF_inw hM hd, cF_outw hM hd, cF_chordsInto hM hd]

/-- The list of a node depends on the hub bits only at that node, and only for a node with a
chord. -/
lemma nb_hub_eq (hub hub' : Nd M d → Bool) (x : Nd M d)
    (h : (∃ s j o, x = .cell s j o ∧ o.val + 2 < d) → hub x = hub' x) :
    nb (cF M d) hub x = nb (cF M d) hub' x := by
  cases x with
  | home => rfl
  | bh => rfl
  | cell s j o =>
    by_cases ho : o.val + 2 < d
    · simp only [nb, if_pos ho, h ⟨s, j, o, rfl, ho⟩]
    · simp only [nb, if_neg ho]

end Lists

/-! ## The phases of the game -/

/-- A phase: `a` cells explored on the left, `c` on the right, the open cell on the left
(`lft`) or on the right. -/
structure Ph where
  a : ℕ
  c : ℕ
  lft : Bool

namespace Ph

/-- The index of the open cell (on the side `lft`). -/
def jo (ph : Ph) : ℕ := if ph.lft then ph.a else ph.c

/-- The level of the closed boundary (on the other side): the boundary leaves the level `jc`. -/
def jc (ph : Ph) : ℕ := if ph.lft then ph.c else ph.a

/-- The flip: the open cell is explored, the open side changes. -/
def flip (ph : Ph) : Ph := if ph.lft then ⟨ph.a + 1, ph.c, false⟩ else ⟨ph.a, ph.c + 1, true⟩

/-- The shape of the phases reached by flipping from `⟨0, 0, true⟩`. -/
def Shape (ph : Ph) : Prop := (ph.lft = true → ph.a = ph.c) ∧ (ph.lft = false → ph.a = ph.c + 1)

lemma shape_flip {ph : Ph} (h : ph.Shape) : ph.flip.Shape := by
  obtain ⟨h1, h2⟩ := h
  unfold flip Shape
  cases hl : ph.lft
  · have := h2 hl; simp [this]
  · have := h1 hl; simp [this]

lemma flip_sum (ph : Ph) : ph.flip.a + ph.flip.c = ph.a + ph.c + 1 := by
  unfold flip; split_ifs <;> simp <;> omega

end Ph

/-- The number of explored cells on the side `s`. -/
def Ph.side (ph : Ph) (s : Bool) : ℕ := if s then ph.a else ph.c

/-- The node is explored: the home base, or a node of the first `side s` cells of its side. -/
def inK (ph : Ph) : Nd M d → Prop
  | .home => True
  | .bh => False
  | .cell s j _ => j.val < ph.side s

/-- The node is a node of the open cell other than its hub. -/
def openP (ph : Ph) : Nd M d → Prop
  | .cell s j o => s = ph.lft ∧ j.val = ph.jo ∧ o.val + 2 ≤ d
  | _ => False

/-- Explored, or in the open cell other than its hub. -/
def KO (ph : Ph) (x : Nd M d) : Prop := inK ph x ∨ openP ph x

/-- The hub of the open cell. -/
def openHub (ph : Ph) : Nd M d := nd ph.lft ph.jo (d - 1)

/-- The closed end: the last explored node on the closed side. -/
def closedEnd (ph : Ph) : Nd M d := if ph.jc = 0 then .home else nd (!ph.lft) (ph.jc - 1) (d - 1)

/-- The node behind the closed boundary. -/
def closedTgt (ph : Ph) : Nd M d := nd (!ph.lft) ph.jc 0

/-- The label of the closed boundary at the closed end. -/
def closedLab (ph : Ph) : ℕ := if ph.jc = 0 then (if ph.lft then 0 else 1) else d - 1

/-- The hub bit read from the decisions (`false` when undecided). -/
def hubOf (dec : Nd M d → Option Bool) (x : Nd M d) : Bool := (dec x).getD false

/-- The label of the link to the hub at a node of a cell: the chord (label `1` or `2` by the hub
bit), or label `1` at the hub's spine neighbour. -/
def yLab (dec : Nd M d → Option Bool) : Nd M d → ℕ
  | .cell s j o => if o.val + 2 < d then (if hubOf dec (.cell s j o) then 2 else 1) else 1
  | _ => 0

/-- A node with a chord. -/
def ChordP : Nd M d → Prop
  | .cell _ _ o => o.val + 2 < d
  | _ => False

section Game

variable (hcF : (cF M d).Ok)

/-- The network of the adversary's graph with the current decisions. -/
noncomputable def vnet (dec : Nd M d → Option Bool) : Net (Nd M d) d :=
  net (ring (cF M d) (hubOf dec) hcF)

variable {S W : Type*} {k : ℕ}

/-- The agent `i` is in transit on the link to the hub, at a node of the open cell. -/
def BlockedY (ph : Ph) (dec : Nd M d → Option Bool) (c : Config (Nd M d) S W d k) (i : Fin k) :
    Prop :=
  ∃ p : Fin d, c.status i = .transit p ∧ openP ph (c.pos i) ∧ p.val = yLab dec (c.pos i)

/-- The agent `i` is in transit on the closed boundary. -/
def BlockedC (ph : Ph) (c : Config (Nd M d) S W d k) (i : Fin k) : Prop :=
  ∃ p : Fin d, c.status i = .transit p ∧ c.pos i = closedEnd ph ∧ p.val = closedLab (d := d) ph

/-- The game is over after `F` flips. -/
def Ended (F : ℕ) (ph : Ph) : Prop := F ≤ ph.a + ph.c

/-- **Blocked**: during the game, in transit to the open hub or on the closed boundary. -/
def Blocked (F : ℕ) (ph : Ph) (dec : Nd M d → Option Bool) (c : Config (Nd M d) S W d k)
    (i : Fin k) : Prop :=
  ¬ Ended F ph ∧ (BlockedY ph dec c i ∨ BlockedC ph c i)

open Classical in
/-- The number of agents blocked on links to the open hub. -/
noncomputable def openCount (ph : Ph) (dec : Nd M d → Option Bool)
    (c : Config (Nd M d) S W d k) : ℕ :=
  (Finset.univ.filter (fun i => BlockedY ph dec c i)).card

variable (P : Protocol S W d)

open Classical in
/-- **The decision at a departure**: an agent leaves an undecided node with a chord of the open
cell through label `1` or `2`: that label becomes the chord. -/
noncomputable def departDec (F : ℕ) (ph : Ph) (dec : Nd M d → Option Bool)
    (c : Config (Nd M d) S W d k) (e : Fin k × Bool) : Nd M d → Option Bool :=
  if e.2 = true ∧ c.status e.1 = .here ∧ ¬ Ended F ph ∧ openP ph (c.pos e.1) ∧
      ChordP (c.pos e.1) ∧ dec (c.pos e.1) = none then
    match (P.act (c.state e.1) (viewOf (vnet hcF dec) c e.1)).2.2 with
    | .go p => if p.val = 1 ∨ p.val = 2 then Function.update dec (c.pos e.1) (some (p.val = 2))
        else dec
    | _ => dec
  else dec

open Classical in
/-- The undecided bits of the cell `(s, j)` become `false`. -/
noncomputable def finalizeCell (s : Bool) (j : ℕ) (dec : Nd M d → Option Bool) :
    Nd M d → Option Bool := fun x =>
  match x with
  | .cell s' j' _ => if s' = s ∧ j'.val = j ∧ dec x = none then some false else dec x
  | _ => dec x

/-- Every bit is decided (undecided ones become `false`). -/
def finalizeAll (dec : Nd M d → Option Bool) : Nd M d → Option Bool := fun x =>
  some ((dec x).getD false)

/-- The state of the adversary's play. -/
structure VSt (S W : Type*) (M d k : ℕ) where
  cfg : Config (Nd M d) S W d k
  dec : Nd M d → Option Bool
  ph : Ph

variable (F : ℕ) (hk : 0 < k)

open Classical in
/-- **The event at the instant `t`**: the agents in turn; a blocked agent is delayed. -/
noncomputable def ev (t : ℕ) (st : VSt S W M d k) : Fin k × Bool :=
  (⟨t % k, Nat.mod_lt _ hk⟩, decide (¬ Blocked F st.ph st.dec st.cfg ⟨t % k, Nat.mod_lt _ hk⟩))

open Classical in
/-- **One instant of the play**: the decision at a departure, the step, and the flip when `d - 1`
agents are blocked on links to the open hub (the closing cell's bits, or at the last flip all
bits, are then decided). -/
noncomputable def vstep (t : ℕ) (st : VSt S W M d k) : VSt S W M d k :=
  let e := ev F hk t st
  let dec1 := departDec hcF P F st.ph st.dec st.cfg e
  let c' := step (vnet hcF dec1) .bh P st.cfg e
  if ¬ Ended F st.ph ∧ d - 1 ≤ openCount st.ph dec1 c' then
    ⟨c', if Ended F st.ph.flip then finalizeAll dec1 else finalizeCell st.ph.lft st.ph.jo dec1,
      st.ph.flip⟩
  else ⟨c', dec1, st.ph⟩

/-- **The play.** -/
noncomputable def vrun : ℕ → VSt S W M d k
  | 0 => ⟨init P .home, fun _ => none, ⟨0, 0, true⟩⟩
  | t + 1 => vstep hcF P F hk t (vrun t)

end Game

/-! ## Where a departure leads -/

/-- The inward neighbour of a node (the home base for the home base and `bh`). -/
def inNd : Nd M d → Nd M d
  | .cell s j o => inN s j.val o.val
  | _ => .home

/-- The outward neighbour of a node in the final graph. -/
def outNd : Nd M d → Nd M d
  | .cell s j o => outN s j.val o.val
  | _ => .home

/-- The label of the link to the hub, from the hub bits. -/
def yLabH (hub : Nd M d → Bool) : Nd M d → ℕ
  | .cell s j o => if o.val + 2 < d then (if hub (.cell s j o) then 2 else 1) else 1
  | _ => 0

lemma yLab_eq (dec : Nd M d → Option Bool) (x : Nd M d) : yLab dec x = yLabH (hubOf dec) x := by
  cases x <;> rfl

/-- A departure that is not blocked stays in the explored region; in the open cell it moves by
one node inwards or outwards. -/
def FreeMove (ph : Ph) (x : Nd M d) (p : ℕ) (z : Nd M d) : Prop :=
  KO ph z ∧ (openP ph z → x = inNd z ∨ (openP ph x ∧ z = inNd x)) ∧
    (openP ph x → p ≠ 0 → z = outNd x ∧ ChordP x)

section Depart

variable (hM : 1 ≤ M) (hd : 4 ≤ d)
include hM hd

lemma nd_inj {s s' : Bool} {j j' o o' : ℕ} (hj : j < M) (ho : o < d) (hj' : j' < M) (ho' : o' < d)
    (h : (nd s j o : Nd M d) = nd s' j' o') : s = s' ∧ j = j' ∧ o = o' := by
  rw [nd_eq s hj ho, nd_eq s' hj' ho'] at h
  simp only [Nd.cell.injEq, Fin.mk.injEq] at h
  exact h

/-- The outcome of a departure. -/
def DepRes (ph : Ph) (hub : Nd M d → Bool) (x : Nd M d) (p : ℕ) (z : Nd M d) : Prop :=
  (openP ph x ∧ p = yLabH hub x ∧ z = openHub ph) ∨
    (x = closedEnd ph ∧ p = closedLab (d := d) ph ∧ z = closedTgt ph) ∨ FreeMove ph x p z

omit hM hd in
lemma getElem_chordList {α : Type*} (a b c : α) (hb : Bool) (p : ℕ)
    (hp : p < (a :: if hb then [b, c] else [c, b]).length) :
    (a :: if hb then [b, c] else [c, b])[p] =
      if p = 0 then a else if p = (if hb then 2 else 1) then c else b := by
  have hp3 : p < 3 := by cases hb <;> simpa using hp
  interval_cases p <;> cases hb <;> simp

omit hM hd in
lemma getElem_hubList {α : Type*} (a b : α) (f : ℕ → α) (n p : ℕ)
    (hp : p < (a :: ((List.range n).map f ++ [b])).length) :
    (a :: ((List.range n).map f ++ [b]))[p] = if p = 0 then a else if p ≤ n then f (p - 1) else b := by
  have hp' : p ≤ n + 1 := by simpa using hp
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · simp
  · obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [List.getElem_cons_succ]
    by_cases hq : q < n
    · rw [List.getElem_append_left (by simpa using hq)]
      simp [show q + 1 ≤ n by omega]
    · have hq' : q = n := by omega
      subst hq'
      rw [List.getElem_append_right (by simp)]
      simp

omit hM hd in
lemma inN_eq (s : Bool) {j o : ℕ} :
    (inN s j o : Nd M d) = if 0 < o then nd s j (o - 1) else if 0 < j then nd s (j - 1) (d - 1)
      else .home := rfl

omit hM hd in
lemma inK_nd {ph : Ph} {s : Bool} {j o : ℕ} (hj : j < M) (ho : o < d) :
    inK ph (nd s j o : Nd M d) ↔ j < ph.side s := by
  rw [nd_eq s hj ho]; rfl

omit hM hd in
lemma openP_nd {ph : Ph} {s : Bool} {j o : ℕ} (hj : j < M) (ho : o < d) :
    openP ph (nd s j o : Nd M d) ↔ s = ph.lft ∧ j = ph.jo ∧ o + 2 ≤ d := by
  rw [nd_eq s hj ho]; rfl

omit hM hd in
lemma side_lft (ph : Ph) : ph.side ph.lft = ph.jo := by
  unfold Ph.side Ph.jo; rfl

omit hM hd in
lemma side_not_lft (ph : Ph) : ph.side (!ph.lft) = ph.jc := by
  unfold Ph.side Ph.jc; cases ph.lft <;> rfl

omit hM hd in
lemma inK_not_openP {ph : Ph} {x : Nd M d} (h : inK ph x) : ¬ openP ph x := by
  cases x with
  | home => simp [openP]
  | bh => simp [inK] at h
  | cell s j o =>
    rintro ⟨rfl, hj, -⟩
    simp only [inK] at h
    rw [side_lft] at h; omega

/-- The inward neighbour of a node of the explored region or of the open cell is explored, or
is the previous node of the open cell. -/
lemma inN_region (ph : Ph) (s : Bool) {j o : ℕ} (hj : j < M) (ho : o < d)
    (hx : KO ph (nd s j o : Nd M d)) :
    inK ph (inN s j o : Nd M d) ∨ (0 < o ∧ openP ph (nd s j o : Nd M d) ∧
      openP ph (inN s j o : Nd M d)) := by
  rcases hx with hx | hx
  · left
    rw [inK_nd hj ho] at hx
    rw [inN_eq]
    split_ifs with h1 h2
    · rw [inK_nd hj (by omega)]; exact hx
    · rw [inK_nd (by omega) (by omega)]; omega
    · trivial
  · rw [openP_nd hj ho] at hx
    obtain ⟨rfl, rfl, ho2⟩ := hx
    rw [inN_eq]
    split_ifs with h1 h2
    · right
      exact ⟨h1, (openP_nd hj ho).mpr ⟨rfl, rfl, ho2⟩,
        (openP_nd hj (by omega)).mpr ⟨rfl, rfl, by omega⟩⟩
    · left; rw [inK_nd (by omega) (by omega), side_lft]; omega
    · left; trivial

/-- **The departure lemma.**  From an explored node or a node of the open cell, through a valid
label, an agent goes to the open hub (on the link to it, from the open cell), behind the closed
boundary (from the closed end, through its label), or moves freely. -/
lemma depart (ph : Ph) (hb : ph.a + 1 < M ∧ ph.c + 1 < M) (hub : Nd M d → Bool)
    (x : Nd M d) (hx : KO ph x) (p : ℕ) (hp : p < (nb (cF M d) hub x).length) :
    DepRes ph hub x p ((nb (cF M d) hub x)[p]) := by
  have hjo : ph.jo + 1 < M := by unfold Ph.jo; split_ifs <;> omega
  have hjc : ph.jc + 1 < M := by unfold Ph.jc; split_ifs <;> omega
  generalize hz : (nb (cF M d) hub x)[p] = z
  cases x with
  | bh => rcases hx with hx | hx <;> simp [inK, openP] at hx
  | home =>
    have hl := nb_home hM hd hub
    have hp2 : p < 2 := by have := hp; simp only [hl] at this; simpa using this
    obtain ⟨s, hs, hzs⟩ : ∃ s : Bool, p = (if s then 1 else 0) ∧ z = nd s 0 0 := by
      rw [List.getElem_of_eq hl] at hz
      interval_cases p
      · exact ⟨false, rfl, by simpa using hz.symm⟩
      · exact ⟨true, rfl, by simpa using hz.symm⟩
    subst hzs
    by_cases hK : 0 < ph.side s
    · right; right
      have hz' : inK ph (nd s 0 0 : Nd M d) := (inK_nd (by omega) (by omega)).mpr hK
      exact ⟨Or.inl hz', fun h => absurd h (inK_not_openP hz'), fun h => by cases h⟩
    · by_cases hsl : s = ph.lft
      · have hjo0 : ph.jo = 0 := by rw [← side_lft, ← hsl]; omega
        right; right
        refine ⟨Or.inr ((openP_nd (by omega) (by omega)).mpr ⟨hsl, hjo0.symm, by omega⟩),
          fun _ => Or.inl ?_, fun h => by cases h⟩
        rw [nd_eq s (by omega) (by omega)]
        simp [inNd, inN]
      · have hs' : s = !ph.lft := by cases s <;> cases h : ph.lft <;> simp_all
        have hjc0 : ph.jc = 0 := by rw [← side_not_lft, ← hs']; omega
        right; left
        refine ⟨by simp [closedEnd, hjc0], ?_, by rw [closedTgt, hjc0, ← hs']⟩
        rw [hs, closedLab, if_pos hjc0, hs']
        cases ph.lft <;> rfl
  | cell s j o =>
    obtain ⟨j, hj⟩ := j; obtain ⟨o, ho⟩ := o
    have hxn : (Nd.cell s ⟨j, hj⟩ ⟨o, ho⟩ : Nd M d) = nd s j o := (nd_eq s hj ho).symm
    rw [hxn] at hx
    have hin := inN_region hM hd ph s hj ho hx
    by_cases h1 : o + 2 < d
    · -- a node with a chord: `[in, chord, out]` in the order of its hub bit
      have hl := nb_chord hM hd hub s ⟨j, hj⟩ ⟨o, ho⟩ h1
      simp only [hl] at hz hp
      rw [getElem_chordList] at hz
      have hyl : yLabH hub (.cell s ⟨j, hj⟩ ⟨o, ho⟩) = if hub (.cell s ⟨j, hj⟩ ⟨o, ho⟩) then 2 else 1 :=
        by simp [yLabH, h1]
      by_cases hp0 : p = 0
      · -- inwards
        rw [if_pos hp0] at hz
        subst hz; subst hp0
        right; right
        rcases hin with hin | ⟨hpos, hxo, hio⟩
        · exact ⟨Or.inl hin, fun h => absurd h (inK_not_openP hin), fun _ h => absurd rfl h⟩
        · refine ⟨Or.inr hio, fun _ => Or.inr ⟨by rw [hxn]; exact hxo, by simp [inNd]⟩,
            fun _ h => absurd rfl h⟩
      rw [if_neg hp0] at hz
      by_cases hpy : p = if hub (.cell s ⟨j, hj⟩ ⟨o, ho⟩) then 2 else 1
      · -- the chord, to the hub of the cell
        rw [if_pos hpy] at hz
        subst hz
        rcases hx with hx | hx
        · right; right
          have hz' : inK ph (nd s j (d - 1) : Nd M d) := by
            rw [inK_nd hj (by omega)]; rwa [inK_nd hj ho] at hx
          refine ⟨Or.inl hz', fun h => absurd h (inK_not_openP hz'), fun h => ?_⟩
          rw [hxn] at h; exact absurd h (inK_not_openP hx)
        · left
          rw [openP_nd hj ho] at hx
          obtain ⟨rfl, rfl, -⟩ := hx
          refine ⟨by rw [hxn]; exact (openP_nd hj ho).mpr ⟨rfl, rfl, by omega⟩, by rw [hyl]; exact hpy,
            rfl⟩
      · -- outwards, inside the cell
        rw [if_neg hpy] at hz
        have hout : (outN s j o : Nd M d) = nd s j (o + 1) := by simp [outN, show o + 1 < d by omega]
        rw [hout] at hz; subst hz
        right; right
        rcases hx with hx | hx
        · have hz' : inK ph (nd s j (o + 1) : Nd M d) := by
            rw [inK_nd hj (by omega)]; rwa [inK_nd hj ho] at hx
          refine ⟨Or.inl hz', fun h => absurd h (inK_not_openP hz'), fun h => ?_⟩
          rw [hxn] at h; exact absurd h (inK_not_openP hx)
        · have hx' := hx
          rw [openP_nd hj ho] at hx
          obtain ⟨rfl, rfl, -⟩ := hx
          refine ⟨Or.inr ((openP_nd hj (by omega)).mpr ⟨rfl, rfl, by omega⟩), fun _ => Or.inl ?_,
            fun _ _ => ⟨by simp [outNd, hout], by simp [ChordP, h1]⟩⟩
          rw [nd_eq _ hj (by omega)]; simp [inNd, inN, hxn]
    · by_cases h2 : o + 2 = d
      · -- the hub's spine neighbour: `[in, out]`, out is the hub
        have hl := nb_ps hM hd hub s ⟨j, hj⟩ ⟨o, ho⟩ h2
        simp only [hl] at hz hp
        have hp2 : p < 2 := by simpa using hp
        have hout : (outN s j o : Nd M d) = nd s j (d - 1) := by
          rw [outN, if_pos (by omega)]; congr 1; omega
        interval_cases p
        · simp at hz
          subst hz
          right; right
          rcases hin with hin | ⟨hpos, hxo, hio⟩
          · exact ⟨Or.inl hin, fun h => absurd h (inK_not_openP hin), fun _ h => absurd rfl h⟩
          · refine ⟨Or.inr hio, fun _ => Or.inr ⟨by rw [hxn]; exact hxo, by simp [inNd]⟩,
              fun _ h => absurd rfl h⟩
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hz
          rw [hout] at hz
          subst hz
          rcases hx with hx | hx
          · right; right
            have hz' : inK ph (nd s j (d - 1) : Nd M d) := by
              rw [inK_nd hj (by omega)]; rwa [inK_nd hj ho] at hx
            refine ⟨Or.inl hz', fun h => absurd h (inK_not_openP hz'), fun h => ?_⟩
            rw [hxn] at h; exact absurd h (inK_not_openP hx)
          · left
            have hx' := hx
            rw [openP_nd hj ho] at hx
            obtain ⟨rfl, rfl, -⟩ := hx
            exact ⟨by rw [hxn]; exact hx', by simp [yLabH, h1], rfl⟩
      · -- a hub: `[in, chords, out]`; hubs are explored
        have h3 : o + 1 = d := by omega
        have hK : inK ph (nd s j o : Nd M d) := by
          rcases hx with hx | hx
          · exact hx
          · rw [openP_nd hj ho] at hx; omega
        rw [inK_nd hj ho] at hK
        have hl := nb_hub hM hd hub s ⟨j, hj⟩ ⟨o, ho⟩ h3
        simp only [hl] at hz hp
        rw [getElem_hubList] at hz
        split_ifs at hz with hp0 hpn
        · subst hz
          right; right
          rcases hin with hin | ⟨hpos, hxo, hio⟩
          · refine ⟨Or.inl hin, fun h => absurd h (inK_not_openP hin), fun h => ?_⟩
            rw [hxn] at h; exact absurd h (inK_not_openP ((inK_nd hj ho).mpr hK))
          · exact absurd hxo (inK_not_openP ((inK_nd hj ho).mpr hK))
        · subst hz
          right; right
          have hz' : inK ph (nd s j (p - 1) : Nd M d) := by rw [inK_nd hj (by omega)]; exact hK
          refine ⟨Or.inl hz', fun h => absurd h (inK_not_openP hz'), fun h => ?_⟩
          rw [hxn] at h; exact absurd h (inK_not_openP ((inK_nd hj ho).mpr hK))
        · -- outwards: the next cell
          have hp' : p = d - 1 := by
            have := hp; simp at this; omega
          have hj1 : j + 1 < M := by
            have : ph.side s ≤ ph.a ∨ ph.side s ≤ ph.c := by
              unfold Ph.side; split_ifs <;> simp
            have := hb.1; have := hb.2
            omega
          have hout : (outN s j o : Nd M d) = nd s (j + 1) 0 := by
            simp [outN, show ¬ (o + 1 < d) by omega, hj1]
          rw [hout] at hz; subst hz
          by_cases hn : j + 1 < ph.side s
          · right; right
            have hz' : inK ph (nd s (j + 1) 0 : Nd M d) := (inK_nd hj1 (by omega)).mpr hn
            refine ⟨Or.inl hz', fun h => absurd h (inK_not_openP hz'), fun h => ?_⟩
            rw [hxn] at h; exact absurd h (inK_not_openP ((inK_nd hj ho).mpr hK))
          · have hse : j + 1 = ph.side s := by omega
            by_cases hsl : s = ph.lft
            · right; right
              refine ⟨Or.inr ((openP_nd hj1 (by omega)).mpr ⟨hsl, by rw [← side_lft, ← hsl]; omega,
                by omega⟩), fun _ => Or.inl ?_, fun h => ?_⟩
              · rw [hxn, nd_eq _ hj1 (by omega)]
                simp only [inNd, inN]
                rw [if_neg (by omega), if_pos (by omega)]
                congr 1 <;> omega
              · rw [hxn] at h; exact absurd h (inK_not_openP ((inK_nd hj ho).mpr hK))
            · have hs' : s = !ph.lft := by cases s <;> cases h : ph.lft <;> simp_all
              have hjc' : ph.jc = j + 1 := by rw [← side_not_lft, ← hs']; omega
              right; left
              refine ⟨?_, ?_, ?_⟩
              · rw [hxn, closedEnd, if_neg (by omega), hjc', hs']; congr 1 <;> omega
              · rw [hp', closedLab, if_neg (by omega)]
              · rw [closedTgt, hjc', hs']

end Depart

end MobilityMatters.Papers.Dobrev2006TimeLower
