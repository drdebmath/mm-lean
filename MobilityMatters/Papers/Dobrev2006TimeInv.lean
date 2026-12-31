module

public import MobilityMatters.Papers.Dobrev2006TimeAdversary

@[expose] public section

/-!
# The invariant of the adversary's play (`proof/bhs-time-lower-bound.md`, §4)

During the game every agent is at an explored node or a node of the open cell; an agent in transit
is blocked (on the link to the open hub, or on the closed boundary) or moves freely
(`DepRes`, `depart`); the hub bits of explored nodes are decided, of untouched nodes undecided;
in the open cell a decided bit has an agent blocked on that node's chord, and the node after a
reached node is reached only once that node's bit is decided (the frontier prefix).
-/

namespace MobilityMatters.Papers.Dobrev2006TimeLower

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel

variable {M d : ℕ}

/-- The offset of a node in its cell (`0` off the cells). -/
def off : Nd M d → ℕ
  | .cell _ _ o => o.val
  | _ => 0

/-! ## The network does not depend on the hub bits except through the order of two labels -/

lemma nb_length_hub (c : Cfg M d) (hub hub' : Nd M d → Bool) (x : Nd M d) :
    (nb c hub x).length = (nb c hub' x).length := by
  cases x with
  | home => rfl
  | bh => rfl
  | cell s j o =>
    simp only [nb]
    split_ifs <;> simp

section Net

variable (hcF : (cF M d).Ok)

lemma vnet_degree (dec : Nd M d → Option Bool) (x : Nd M d) :
    (vnet hcF dec).degree x = (nb (cF M d) (hubOf dec) x).length := rfl

lemma vnet_degree_indep (dec dec' : Nd M d → Option Bool) (x : Nd M d) :
    (vnet hcF dec).degree x = (vnet hcF dec').degree x :=
  nb_length_hub _ _ _ x

lemma vnet_nbr (dec : Nd M d → Option Bool) (x : Nd M d) (p : Fin d)
    (hp : p.val < (nb (cF M d) (hubOf dec) x).length) :
    (vnet hcF dec).nbr x p = (nb (cF M d) (hubOf dec) x)[p.val] := by
  show lnbr (nb (cF M d) (hubOf dec)) x p = _
  simp [lnbr, hp]

/-- The entry `0` of a list (the inward neighbour) does not depend on the hub bits. -/
lemma nb_zero_hub (hub hub' : Nd M d → Bool) (x : Nd M d)
    (h0 : 0 < (nb (cF M d) hub x).length) :
    (nb (cF M d) hub x)[0] = (nb (cF M d) hub' x)[0]'(by rwa [← nb_length_hub]) := by
  cases x with
  | home => rfl
  | bh => rfl
  | cell s j o =>
    simp only [nb]
    split_ifs <;> simp

end Net

/-! ## Facts on the decisions and the outcomes -/

lemma yLabH_hub (hub hub' : Nd M d → Bool) (x : Nd M d) (h : ChordP x → hub x = hub' x) :
    yLabH hub x = yLabH hub' x := by
  cases x with
  | home => rfl
  | bh => rfl
  | cell s j o =>
    by_cases ho : o.val + 2 < d
    · simp only [yLabH, if_pos ho, h ho]
    · simp only [yLabH, if_neg ho]

lemma depRes_hub (ph : Ph) (hub hub' : Nd M d → Bool) (x : Nd M d) (p : ℕ) (z : Nd M d)
    (h : ChordP x → hub x = hub' x) : DepRes ph hub x p z ↔ DepRes ph hub' x p z := by
  unfold DepRes; rw [yLabH_hub hub hub' x h]

lemma yLabH_pos (ph : Ph) (hub : Nd M d → Bool) (x : Nd M d) (hx : openP (d := d) ph x) :
    0 < yLabH hub x := by
  cases x with
  | home => cases hx
  | bh => cases hx
  | cell s j o => simp only [yLabH]; split_ifs <;> omega

lemma closedEnd_inK (ph : Ph) (hjc : ph.jc ≤ M) (hd : 1 ≤ d) : inK ph (closedEnd ph : Nd M d) := by
  unfold closedEnd
  split_ifs with hj
  · trivial
  · rw [inK_nd (by omega) (by omega), side_not_lft]; omega

lemma depRes_zero (ph : Ph) (hjc : ph.jc ≤ M) (hd : 1 ≤ d) (hub hub' : Nd M d → Bool)
    (x : Nd M d) (z : Nd M d)
    (hx : ¬ inK ph x) : DepRes ph hub x 0 z ↔ DepRes ph hub' x 0 z := by
  unfold DepRes
  have h1 : ∀ hb : Nd M d → Bool, ¬ (openP ph x ∧ 0 = yLabH hb x ∧ z = openHub ph) := by
    rintro hb ⟨hxo, h0, -⟩; have := yLabH_pos ph hb x hxo; omega
  have h2 : ¬ (x = closedEnd ph) := by
    intro h; apply hx; rw [h]; exact closedEnd_inK ph hjc hd
  simp only [h1, h2, false_and, false_or]

section Dec

variable (hcF : (cF M d).Ok) {S W : Type*} {k : ℕ} (P : Protocol S W d) (F : ℕ)
variable (ph : Ph) (dec : Nd M d → Option Bool) (c : Config (Nd M d) S W d k) (e : Fin k × Bool)

/-- The decision at the acting agent's node: unchanged, or the label `p ∈ {1, 2}` of its
departure. -/
lemma departDec_at :
    departDec hcF P F ph dec c e = dec ∨
    (e.2 = true ∧ c.status e.1 = .here ∧ ¬ Ended F ph ∧ openP ph (c.pos e.1) ∧
      ChordP (c.pos e.1) ∧ dec (c.pos e.1) = none ∧
      ∃ p : Fin d, (P.act (c.state e.1) (viewOf (vnet hcF dec) c e.1)).2.2 = .go p ∧
        (p.val = 1 ∨ p.val = 2) ∧
        departDec hcF P F ph dec c e = Function.update dec (c.pos e.1) (some (decide (p.val = 2)))) := by
  unfold departDec
  split_ifs with h1
  · cases hact : (P.act (c.state e.1) (viewOf (vnet hcF dec) c e.1)).2.2 with
    | go p =>
      simp only
      split_ifs with h2
      · right
        exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2, p, rfl, h2, rfl⟩
      · left; rfl
    | wait => left; rfl
    | stop o => left; rfl
  · left; rfl

lemma departDec_ne (y : Nd M d) (hy : y ≠ c.pos e.1) :
    departDec hcF P F ph dec c e y = dec y := by
  rcases departDec_at hcF P F ph dec c e with h | ⟨-, -, -, -, -, -, p, -, -, h⟩ <;> rw [h]
  exact Function.update_of_ne hy _ _

lemma departDec_mono (y : Nd M d) (hy : dec y ≠ none) :
    departDec hcF P F ph dec c e y = dec y := by
  by_cases hyx : y = c.pos e.1
  · rcases departDec_at hcF P F ph dec c e with h | ⟨-, -, -, -, -, h0, -⟩
    · rw [h]
    · rw [hyx] at hy; exact absurd h0 hy
  · exact departDec_ne hcF P F ph dec c e y hyx

end Dec

/-! ## Geometry of the open cell -/

section OpenCell

variable (hM : 1 ≤ M) (hd : 4 ≤ d)
include hM hd

omit hM hd in
lemma openP_cell {ph : Ph} {x : Nd M d} (hx : openP ph x) :
    ∃ (j : Fin M) (o : Fin d), x = .cell ph.lft j o ∧ j.val = ph.jo ∧ o.val + 2 ≤ d := by
  cases x with
  | home => cases hx
  | bh => cases hx
  | cell s j o => obtain ⟨rfl, h1, h2⟩ := hx; exact ⟨j, o, rfl, h1, h2⟩

omit hM hd in
lemma openP_not_inK {ph : Ph} {x : Nd M d} (hx : openP ph x) : ¬ inK ph x :=
  fun h => inK_not_openP h hx

/-- The inward neighbour of a node of the open cell with a positive offset is the previous node of
the open cell. -/
lemma openP_inNd {ph : Ph} {x : Nd M d} (hx : openP ph x) (h0 : 0 < off x) :
    openP ph (inNd x) ∧ off (inNd x) + 1 = off x ∧ ChordP (inNd x) := by
  obtain ⟨j, o, rfl, hj, ho⟩ := openP_cell hx
  simp only [off] at h0
  simp only [inNd, inN, if_pos h0]
  rw [nd_eq _ j.isLt (by omega)]
  refine ⟨⟨rfl, hj, by simp; omega⟩, by simp [off]; omega, by simp [ChordP]; omega⟩

lemma openP_inNd_zero {ph : Ph} {x : Nd M d} (hx : openP ph x) (h0 : off x = 0) :
    inK ph (inNd x) := by
  obtain ⟨j, o, rfl, hj, ho⟩ := openP_cell hx
  simp only [off] at h0
  simp only [inNd, inN, h0, lt_irrefl, if_false]
  split_ifs with h1
  · rw [inK_nd (by omega) (by omega), side_lft]; omega
  · trivial

/-- The entry `0` of the list of a cell node is its inward neighbour. -/
lemma nb_zero_cell (hub : Nd M d → Bool) (s : Bool) (j : Fin M) (o : Fin d) :
    (nb (cF M d) hub (.cell s j o))[0]'(by simp only [nb]; split_ifs <;> simp) =
      inNd (.cell s j o) := by
  by_cases h1 : o.val + 2 < d
  · simp only [List.getElem_of_eq (nb_chord hM hd hub s j o h1)]; rfl
  · by_cases h2 : o.val + 2 = d
    · simp only [List.getElem_of_eq (nb_ps hM hd hub s j o h2)]; rfl
    · simp only [List.getElem_of_eq (nb_hub hM hd hub s j o (by omega))]; rfl

/-- The entry `0` of the list of a node of the open cell is its inward neighbour. -/
lemma nb_zero_open (hub : Nd M d → Bool) {ph : Ph} (x : Nd M d) (hx : openP ph x)
    (h0 : 0 < (nb (cF M d) hub x).length) : (nb (cF M d) hub x)[0] = inNd x := by
  obtain ⟨j, o, rfl, -, -⟩ := openP_cell hx
  exact nb_zero_cell hM hd hub _ j o

end OpenCell

/-! ## The invariant during the game -/

section GameInv

variable (hcF : (cF M d).Ok) {S W : Type*} {k : ℕ}

/-- **The invariant of the play during the game.** -/
structure GameInv (ph : Ph) (dec : Nd M d → Option Bool) (c : Config (Nd M d) S W d k) : Prop where
  pos : ∀ i, KO ph (c.pos i)
  tr : ∀ i (p : Fin d), c.status i = .transit p →
    p.val < (nb (cF M d) (hubOf dec) (c.pos i)).length ∧
      DepRes ph (hubOf dec) (c.pos i) p.val ((vnet hcF dec).nbr (c.pos i) p)
  decK : ∀ x, ChordP x → inK ph x → dec x ≠ none
  decOut : ∀ x, ChordP x → ¬ KO ph x → dec x = none
  wit : ∀ x, openP ph x → ChordP x → dec x ≠ none →
    ∃ i, ∃ p : Fin d, c.status i = .transit p ∧ c.pos i = x ∧ p.val = yLab dec x
  frontP : ∀ i, openP ph (c.pos i) → 0 < off (c.pos i) → dec (inNd (c.pos i)) ≠ none
  frontT : ∀ i (p : Fin d), c.status i = .transit p →
    openP ph ((vnet hcF dec).nbr (c.pos i) p) → 0 < off ((vnet hcF dec).nbr (c.pos i) p) →
      dec (inNd ((vnet hcF dec).nbr (c.pos i) p)) ≠ none
  lab0 : ∀ i (p : Fin d), c.status i = .transit p → openP ph (c.pos i) → ChordP (c.pos i) →
    p.val ≠ 0 → dec (c.pos i) ≠ none

/-- The neighbour through a port depends on the hub bits only at the node, and not at all through
the label `0`. -/
lemma vnet_nbr_congr (dec dec' : Nd M d → Option Bool) (x : Nd M d) (p : Fin d)
    (h : (ChordP x → hubOf dec x = hubOf dec' x) ∨ p.val = 0) :
    (vnet hcF dec).nbr x p = (vnet hcF dec').nbr x p := by
  by_cases hp : p.val < (nb (cF M d) (hubOf dec) x).length
  · have hp' : p.val < (nb (cF M d) (hubOf dec') x).length := by rwa [← nb_length_hub]
    rw [vnet_nbr hcF dec x p hp, vnet_nbr hcF dec' x p hp']
    rcases h with h | h
    · have := nb_hub_eq hcF.hM hcF.hd (hubOf dec) (hubOf dec') x
        (fun ⟨s, j, o, hx, ho⟩ => h (by subst hx; exact ho))
      simp only [List.getElem_of_eq this]
    · simp only [h]; exact nb_zero_hub _ _ x _
  · have hp' : ¬ p.val < (nb (cF M d) (hubOf dec') x).length := by rwa [← nb_length_hub]
    show lnbr _ x p = lnbr _ x p
    simp [lnbr, hp, hp']

end GameInv

/-! ## One step of an agent at a node -/

section HereStep

variable (hcF : (cF M d).Ok) {S W : Type*} {k : ℕ} (P : Protocol S W d) (F : ℕ)

lemma viewOf_vnet (dec dec' : Nd M d → Option Bool) (c : Config (Nd M d) S W d k) (i : Fin k) :
    viewOf (vnet hcF dec) c i = viewOf (vnet hcF dec') c i := by
  simp only [viewOf, vnet_degree_indep hcF dec dec']

lemma afterAct_transit {V : Type*} (N : Net V d) (x : V) (a : Action d) (q : Fin d)
    (h : afterAct N x a = .transit q) : a = .go q ∧ q.val < N.degree x := by
  cases a with
  | wait => simp [afterAct] at h
  | stop o => simp [afterAct] at h
  | go p =>
    simp only [afterAct] at h
    split_ifs at h with hp
    · cases h; exact ⟨rfl, hp⟩

lemma departDec_decides (ph : Ph) (dec : Nd M d → Option Bool) (c : Config (Nd M d) S W d k)
    (i : Fin k) (hs : c.status i = .here) (hnE : ¬ Ended F ph) (hx : openP ph (c.pos i))
    (hxc : ChordP (c.pos i)) (hdx : dec (c.pos i) = none) (q : Fin d)
    (hq : (P.act (c.state i) (viewOf (vnet hcF dec) c i)).2.2 = .go q) (hq12 : q.val = 1 ∨ q.val = 2) :
    departDec hcF P F ph dec c (i, true) =
      Function.update dec (c.pos i) (some (decide (q.val = 2))) := by
  unfold departDec
  rw [if_pos ⟨rfl, hs, hnE, hx, hxc, hdx⟩]
  simp only [hq, if_pos hq12]

lemma not_openP_openHub (ph : Ph) (hjo : ph.jo < M) (hd : 1 ≤ d) : ¬ openP ph (openHub ph : Nd M d) := by
  unfold openHub
  rw [openP_nd hjo (by omega)]; omega

lemma not_openP_closedTgt (ph : Ph) (hjc : ph.jc < M) (hd : 1 ≤ d) :
    ¬ openP ph (closedTgt ph : Nd M d) := by
  unfold closedTgt
  rw [openP_nd hjc (by omega)]
  rintro ⟨h, -⟩; cases hl : ph.lft <;> simp_all

lemma yLab_of_update (dec : Nd M d → Option Bool) (x : Nd M d) (hxc : ChordP x) (q : Fin d)
    (hq12 : q.val = 1 ∨ q.val = 2) :
    yLab (Function.update dec x (some (decide (q.val = 2)))) x = q.val := by
  cases x with
  | home => cases hxc
  | bh => cases hxc
  | cell s j o =>
    simp only [ChordP] at hxc
    simp only [yLab, if_pos hxc, hubOf, Function.update_self, Option.getD_some]
    rcases hq12 with h | h <;> simp [h]

/-- **The invariant is kept by an action of an agent at a node.** -/
lemma gameInv_here (ph : Ph) (hb : ph.a + 1 < M ∧ ph.c + 1 < M) (hnE : ¬ Ended F ph)
    (dec : Nd M d → Option Bool) (c : Config (Nd M d) S W d k) (h : GameInv hcF ph dec c)
    (i : Fin k) (hs : c.status i = .here) :
    GameInv hcF ph (departDec hcF P F ph dec c (i, true))
      (step (vnet hcF (departDec hcF P F ph dec c (i, true))) .bh P c (i, true)) := by
  have hM := hcF.hM; have hd := hcF.hd
  have hjo : ph.jo < M := by unfold Ph.jo; split_ifs <;> omega
  have hjc : ph.jc < M := by unfold Ph.jc; split_ifs <;> omega
  set dec1 := departDec hcF P F ph dec c (i, true) with hdec1
  rw [step_here _ _ _ c i hs]
  set x := c.pos i with hx
  have hview : viewOf (vnet hcF dec1) c i = viewOf (vnet hcF dec) c i := viewOf_vnet hcF _ _ c i
  have hne : ∀ y, y ≠ x → dec1 y = dec y := fun y hy => departDec_ne hcF P F ph dec c (i, true) y hy
  have hmono : ∀ y, dec y ≠ none → dec1 y = dec y :=
    fun y hy => departDec_mono hcF P F ph dec c (i, true) y hy
  have hmono' : ∀ y, dec y ≠ none → dec1 y ≠ none := fun y hy => by rw [hmono y hy]; exact hy
  have hstj : ∀ j, j ≠ i → (actStep (vnet hcF dec1) P c i).status j = c.status j := by
    intro j hj; simp [actStep, Function.update_of_ne hj]
  have hsti : (actStep (vnet hcF dec1) P c i).status i =
      afterAct (vnet hcF dec1) x (P.act (c.state i) (viewOf (vnet hcF dec) c i)).2.2 := by
    simp [actStep, hview, x]
  have hposc : (actStep (vnet hcF dec1) P c i).pos = c.pos := rfl
  have hxKO : KO ph x := h.pos i
  -- a new transit of the agent `i`
  have hnew : ∀ q : Fin d, (actStep (vnet hcF dec1) P c i).status i = .transit q →
      (P.act (c.state i) (viewOf (vnet hcF dec) c i)).2.2 = .go q ∧
        q.val < (nb (cF M d) (hubOf dec1) x).length := by
    intro q hq
    rw [hsti] at hq
    exact afterAct_transit _ _ _ q hq
  have hdecided : ∀ q : Fin d, (actStep (vnet hcF dec1) P c i).status i = .transit q →
      openP ph x → ChordP x → q.val ≠ 0 → dec1 x ≠ none := by
    intro q hq hxo hxc hq0
    obtain ⟨hact, hql⟩ := hnew q hq
    by_cases hdx : dec x = none
    · have hl3 : (nb (cF M d) (hubOf dec1) x).length = 3 := by
        obtain ⟨j, o, hxe, -, -⟩ := openP_cell hxo
        rw [hxe] at hxc ⊢; simp only [ChordP] at hxc
        rw [nb_chord hM hd _ _ _ _ hxc]; split_ifs <;> simp
      have hq12 : q.val = 1 ∨ q.val = 2 := by omega
      have e := departDec_decides hcF P F ph dec c i hs hnE hxo hxc hdx q hact hq12
      rw [hdec1, e, hx]; simp
    · exact hmono' x hdx
  -- the other agents in transit read the same links
  have hcongr : ∀ j (q : Fin d), j ≠ i → c.status j = .transit q →
      (ChordP (c.pos j) → hubOf dec1 (c.pos j) = hubOf dec (c.pos j)) ∨
        (q.val = 0 ∧ ¬ inK ph (c.pos j)) := by
    intro j q hji hq
    by_cases hy : ChordP (c.pos j) → hubOf dec1 (c.pos j) = hubOf dec (c.pos j)
    · exact Or.inl hy
    · right
      push Not at hy
      obtain ⟨hyc, hyh⟩ := hy
      have hyx : c.pos j = x := by
        by_contra hc; exact hyh (by simp [hubOf, hne _ hc])
      have hdy : dec (c.pos j) = none := by
        by_contra hc; exact hyh (by simp [hubOf, hmono _ hc])
      have hxo : openP ph (c.pos j) := by
        rcases departDec_at hcF P F ph dec c (i, true) with h1 | ⟨-, -, -, h1, -⟩
        · exact absurd (by rw [hdec1, h1]) hyh
        · rw [hyx]; exact h1
      refine ⟨?_, openP_not_inK hxo⟩
      by_contra hq0
      exact h.lab0 j q hq hxo hyc hq0 hdy
  have hnbr : ∀ j (q : Fin d), j ≠ i → c.status j = .transit q →
      (vnet hcF dec1).nbr (c.pos j) q = (vnet hcF dec).nbr (c.pos j) q := by
    intro j q hji hq
    rcases hcongr j q hji hq with h1 | ⟨h1, -⟩
    · exact vnet_nbr_congr hcF _ _ _ _ (Or.inl h1)
    · exact vnet_nbr_congr hcF _ _ _ _ (Or.inr h1)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- positions
    intro j; rw [hposc]; exact h.pos j
  · -- transits
    intro j q hq
    rw [hposc]
    by_cases hji : j = i
    · subst hji
      obtain ⟨-, hql⟩ := hnew q hq
      refine ⟨hql, ?_⟩
      rw [vnet_nbr hcF dec1 x q hql]
      exact depart hM hd ph hb (hubOf dec1) x hxKO q.val hql
    · rw [hstj j hji] at hq
      obtain ⟨hql, hdr⟩ := h.tr j q hq
      refine ⟨by rwa [nb_length_hub], ?_⟩
      rw [hnbr j q hji hq]
      rcases hcongr j q hji hq with h1 | ⟨h1, h2⟩
      · exact (depRes_hub ph _ _ _ _ _ h1).mpr hdr
      · rw [h1] at hdr ⊢
        exact (depRes_zero ph (by omega) (by omega) _ _ _ _ h2).mpr hdr
  · -- explored bits
    intro y hyc hyK; exact hmono' y (h.decK y hyc hyK)
  · -- untouched bits
    intro y hyc hyK
    have hyx : y ≠ x := fun he => hyK (he ▸ hxKO)
    rw [hne y hyx]; exact h.decOut y hyc hyK
  · -- witnesses
    intro y hyo hyc hy1
    by_cases hdy : dec y = none
    · -- newly decided: the agent `i` departs through the chord
      have hyx : y = x := by by_contra hc; rw [hne y hc] at hy1; exact hy1 hdy
      subst hyx
      rcases departDec_at hcF P F ph dec c (i, true) with h1 | ⟨-, -, -, -, -, -, q, hq, hq12, h1⟩
      · rw [hdec1, h1] at hy1; exact absurd hdy hy1
      · refine ⟨i, q, ?_, rfl, ?_⟩
        · rw [hsti, hq]
          simp only [afterAct]
          rw [if_pos]
          have hl3 : (vnet hcF dec1).degree x = 3 := by
            rw [vnet_degree]
            obtain ⟨j, o, hxe, -, -⟩ := openP_cell hyo
            rw [hxe] at hyc ⊢; simp only [ChordP] at hyc
            rw [nb_chord hM hd _ _ _ _ hyc]; split_ifs <;> simp
          omega
        · rw [hdec1, h1]; exact (yLab_of_update dec _ hyc q hq12).symm
    · obtain ⟨j, q, hq, hjy, hql⟩ := h.wit y hyo hyc hdy
      have hji : j ≠ i := by intro he; subst he; rw [hs] at hq; cases hq
      refine ⟨j, q, by rw [hstj j hji]; exact hq, by rw [hposc]; exact hjy, ?_⟩
      rw [hql]
      simp only [yLab_eq]
      apply yLabH_hub; intro; simp [hubOf, hmono y hdy]
  · -- the frontier, positions
    intro j hjo hj0
    rw [hposc] at hjo hj0 ⊢
    exact hmono' _ (h.frontP j hjo hj0)
  · -- the frontier, targets
    intro j q hq hzo hz0
    rw [hposc] at hzo hz0 ⊢
    by_cases hji : j = i
    · subst hji
      obtain ⟨-, hql⟩ := hnew q hq
      rw [vnet_nbr hcF dec1 x q hql] at hzo hz0 ⊢
      rcases depart hM hd ph hb (hubOf dec1) x hxKO q.val hql with
        ⟨-, -, hz⟩ | ⟨-, -, hz⟩ | ⟨-, hz, -⟩
      · rw [hz] at hzo; exact absurd hzo (not_openP_openHub ph hjo (by omega))
      · rw [hz] at hzo; exact absurd hzo (not_openP_closedTgt ph hjc (by omega))
      · set z := (nb (cF M d) (hubOf dec1) x)[q.val]
        obtain ⟨hzi, hzoff, -⟩ := openP_inNd hM hd hzo hz0
        rcases hz hzo with hxz | ⟨hxo, hzx⟩
        · -- the agent moves outwards: its node is decided
          rw [← hxz]
          have hxo : openP ph x := by rw [hxz]; exact hzi
          have hxc : ChordP x := by rw [hxz]; exact (openP_inNd hM hd hzo hz0).2.2
          refine hdecided q hq hxo hxc ?_
          intro hq0
          -- through the label `0` it would move inwards
          have h0 : z = inNd x := by
            show (nb (cF M d) (hubOf dec1) x)[q.val] = inNd x
            simp only [hq0]
            exact nb_zero_open hM hd _ x hxo _
          by_cases hx0 : 0 < off x
          · have := (openP_inNd hM hd hxo hx0).2.1
            rw [← h0] at this; rw [← hxz] at hzoff; omega
          · have := openP_inNd_zero hM hd hxo (by omega)
            rw [← h0] at this; exact inK_not_openP this hzo
        · -- the agent moves inwards: the node it leaves was reached, so its inward bit is decided
          have hx0 : 0 < off x := by
            by_contra hx0
            have := openP_inNd_zero hM hd hxo (by omega)
            rw [← hzx] at this; exact inK_not_openP this hzo
          have hdz : dec z ≠ none := by rw [hzx]; exact h.frontP _ hxo hx0
          have hzc : ChordP z := by rw [hzx]; exact (openP_inNd hM hd hxo hx0).2.2
          obtain ⟨j', q', -, hj'z, -⟩ := h.wit z hzo hzc hdz
          have := h.frontP j' (by rw [hj'z]; exact hzo) (by rw [hj'z]; exact hz0)
          rw [hj'z] at this
          exact hmono' _ this
    · rw [hstj j hji] at hq
      rw [hnbr j q hji hq] at hzo hz0 ⊢
      exact hmono' _ (h.frontT j q hq hzo hz0)
  · -- labels `0`
    intro j q hq hjo hjc hq0
    rw [hposc] at hjo hjc ⊢
    by_cases hji : j = i
    · subst hji; exact hdecided q hq hjo hjc hq0
    · rw [hstj j hji] at hq
      exact hmono' _ (h.lab0 j q hq hjo hjc hq0)

end HereStep

/-! ## The other steps, the flip, and the whole play -/

section Steps

variable (hcF : (cF M d).Ok) {S W : Type*} {k : ℕ} (P : Protocol S W d) (F : ℕ)

lemma departDec_of_not_here (ph : Ph) (dec : Nd M d → Option Bool) (c : Config (Nd M d) S W d k)
    (e : Fin k × Bool) (h : ¬ (e.2 = true ∧ c.status e.1 = .here)) :
    departDec hcF P F ph dec c e = dec := by
  rcases departDec_at hcF P F ph dec c e with h1 | ⟨h1, h2, -⟩
  · exact h1
  · exact absurd ⟨h1, h2⟩ h

lemma bh_not_KO (ph : Ph) : ¬ KO (d := d) (M := M) ph .bh := by
  rintro (h | h) <;> cases h

/-- **The invariant is kept by an arrival.** -/
lemma gameInv_transit (ph : Ph) (dec : Nd M d → Option Bool) (c : Config (Nd M d) S W d k)
    (h : GameInv hcF ph dec c) (i : Fin k) (q : Fin d) (hs : c.status i = .transit q)
    (hnb : ¬ BlockedY ph dec c i ∧ ¬ BlockedC ph c i) :
    GameInv hcF ph (departDec hcF P F ph dec c (i, true))
      (step (vnet hcF (departDec hcF P F ph dec c (i, true))) .bh P c (i, true)) := by
  rw [departDec_of_not_here hcF P F ph dec c (i, true) (by rintro ⟨-, h2⟩; rw [hs] at h2; cases h2)]
  rw [step_transit _ _ _ c i q hs]
  obtain ⟨hql, hdr⟩ := h.tr i q hs
  set z := (vnet hcF dec).nbr (c.pos i) q with hz
  have hfree : FreeMove ph (c.pos i) q.val z := by
    rcases hdr with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | h3
    · exact absurd ⟨q, hs, h1, by rw [yLab_eq]; exact h2⟩ hnb.1
    · exact absurd ⟨q, hs, h1, h2⟩ hnb.2
    · exact h3
  have hzb : z ≠ .bh := fun he => bh_not_KO ph (he ▸ hfree.1)
  unfold arriveStep
  rw [if_neg hzb]
  have hsti : ∀ j, j ≠ i → c.status j = (Function.update c.status i .here) j :=
    fun j hj => (Function.update_of_ne hj _ _).symm
  refine ⟨?_, ?_, h.decK, h.decOut, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self]; exact hfree.1
    · simp only [Function.update_of_ne hj]; exact h.pos j
  · intro j p hp
    by_cases hj : j = i
    · subst hj; simp at hp
    · simp only [Function.update_of_ne hj] at hp ⊢; exact h.tr j p hp
  · intro y hyo hyc hy
    obtain ⟨j, p, hp, hjy, hpl⟩ := h.wit y hyo hyc hy
    have hj : j ≠ i := by
      rintro rfl
      exact hnb.1 ⟨p, hp, hjy ▸ hyo, hjy ▸ hpl⟩
    exact ⟨j, p, by simp only [Function.update_of_ne hj]; exact hp,
      by simp only [Function.update_of_ne hj]; exact hjy, hpl⟩
  · intro j hjo hj0
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self] at hjo hj0 ⊢
      exact h.frontT j q hs hjo hj0
    · simp only [Function.update_of_ne hj] at hjo hj0 ⊢; exact h.frontP j hjo hj0
  · intro j p hp
    by_cases hj : j = i
    · subst hj; simp at hp
    · simp only [Function.update_of_ne hj] at hp ⊢; exact h.frontT j p hp
  · intro j p hp
    by_cases hj : j = i
    · subst hj; simp at hp
    · simp only [Function.update_of_ne hj] at hp ⊢; exact h.lab0 j p hp

/-- **The invariant is kept by every event of the play** (a blocked agent is not scheduled). -/
lemma gameInv_step (ph : Ph) (hb : ph.a + 1 < M ∧ ph.c + 1 < M) (hnE : ¬ Ended F ph)
    (dec : Nd M d → Option Bool) (c : Config (Nd M d) S W d k) (h : GameInv hcF ph dec c)
    (e : Fin k × Bool) (he : e.2 = true → ¬ Blocked F ph dec c e.1) :
    GameInv hcF ph (departDec hcF P F ph dec c e)
      (step (vnet hcF (departDec hcF P F ph dec c e)) .bh P c e) := by
  obtain ⟨i, b⟩ := e
  cases b with
  | false =>
    rw [departDec_of_not_here hcF P F ph dec c _ (by rintro ⟨h1, -⟩; cases h1), step_false]
    exact h
  | true =>
    have hnb : ¬ BlockedY ph dec c i ∧ ¬ BlockedC ph c i := by
      have := he rfl; unfold Blocked at this; push Not at this
      obtain ⟨h1, h2⟩ := this hnE; exact ⟨h1, h2⟩
    cases hs : c.status i with
    | here => exact gameInv_here hcF P F ph hb hnE dec c h i hs
    | transit q => exact gameInv_transit hcF P F ph dec c h i q hs hnb
    | dead =>
      rw [departDec_of_not_here hcF P F ph dec c _ (by rintro ⟨-, h2⟩; rw [hs] at h2; cases h2),
        step_dead _ _ _ c i hs]
      exact h
    | done o =>
      rw [departDec_of_not_here hcF P F ph dec c _ (by rintro ⟨-, h2⟩; rw [hs] at h2; cases h2),
        step_done _ _ _ c i o hs]
      exact h

end Steps

/-! ### The flip -/

section Flip

lemma flip_lft (ph : Ph) : ph.flip.lft = !ph.lft := by unfold Ph.flip; split_ifs <;> simp_all

lemma flip_jo (ph : Ph) : ph.flip.jo = ph.jc := by
  unfold Ph.flip Ph.jo Ph.jc; split_ifs <;> simp_all

lemma flip_jc (ph : Ph) : ph.flip.jc = ph.jo + 1 := by
  unfold Ph.flip Ph.jo Ph.jc; split_ifs <;> simp_all

lemma flip_side (ph : Ph) (s : Bool) :
    ph.flip.side s = ph.side s + (if s = ph.lft then 1 else 0) := by
  unfold Ph.flip Ph.side; cases s <;> cases h : ph.lft <;> simp [h]

variable (hM : 1 ≤ M) (hd : 4 ≤ d)
include hM hd

/-- The explored region and the open cell are explored after the flip. -/
lemma KO_flip {ph : Ph} {x : Nd M d} (hx : KO ph x) : inK ph.flip x := by
  rcases hx with hx | hx
  · cases x with
    | home => trivial
    | bh => cases hx
    | cell s j o => simp only [inK, flip_side] at hx ⊢; omega
  · obtain ⟨j, o, rfl, hj, -⟩ := openP_cell hx
    show j.val < ph.flip.side ph.lft
    rw [flip_side, if_pos rfl, side_lft]; omega

/-- The new open cell was untouched. -/
lemma openP_flip {ph : Ph} {x : Nd M d} (hx : openP ph.flip x) : ¬ KO ph x := by
  obtain ⟨j, o, rfl, hj, -⟩ := openP_cell hx
  rw [flip_lft] at *; rw [flip_jo] at hj
  rintro (h | h)
  · simp only [inK, side_not_lft] at h; omega
  · simp only [openP] at h; cases hl : ph.lft <;> simp_all

lemma inK_flip {ph : Ph} {x : Nd M d} (hx : inK ph.flip x) :
    inK ph x ∨ (∃ (j : Fin M) (o : Fin d), x = .cell ph.lft j o ∧ j.val = ph.jo) := by
  cases x with
  | home => exact Or.inl trivial
  | bh => cases hx
  | cell s j o =>
    simp only [inK, flip_side] at hx ⊢
    by_cases hs : s = ph.lft
    · subst hs; rw [if_pos rfl] at hx
      by_cases hj : j.val < ph.side ph.lft
      · exact Or.inl hj
      · right; exact ⟨j, o, rfl, by rw [← side_lft]; omega⟩
    · rw [if_neg hs] at hx; exact Or.inl (by omega)

lemma openHub_flip (ph : Ph) (hjo : ph.jo < M) : inK ph.flip (openHub ph : Nd M d) := by
  unfold openHub
  rw [inK_nd hjo (by omega), flip_side, if_pos rfl, side_lft]; omega

lemma closedTgt_flip (ph : Ph) (hjc : ph.jc < M) :
    openP ph.flip (closedTgt ph : Nd M d) ∧ off (closedTgt ph : Nd M d) = 0 ∧
      inNd (closedTgt ph : Nd M d) = closedEnd ph := by
  unfold closedTgt
  rw [openP_nd hjc (by omega), nd_eq _ hjc (by omega)]
  refine ⟨⟨by rw [flip_lft], by rw [flip_jo], by omega⟩, rfl, ?_⟩
  simp only [inNd, inN, lt_irrefl, if_false, closedEnd]
  split_ifs with h1 h2 h2 <;> first | rfl | omega

omit hM hd in
lemma hubOf_finalizeCell (s : Bool) (j : ℕ) (dec : Nd M d → Option Bool) :
    hubOf (finalizeCell s j dec) = hubOf dec := by
  funext x
  cases x with
  | home => rfl
  | bh => rfl
  | cell s' j' o =>
    simp only [hubOf, finalizeCell]
    split_ifs with h
    · rw [h.2.2]; rfl
    · rfl

omit hM hd in
lemma hubOf_finalizeAll (dec : Nd M d → Option Bool) : hubOf (finalizeAll dec) = hubOf dec := by
  funext x; simp [hubOf, finalizeAll]

omit hM hd in
lemma finalizeCell_mono (s : Bool) (j : ℕ) (dec : Nd M d → Option Bool) (x : Nd M d)
    (hx : dec x ≠ none) : finalizeCell s j dec x = dec x := by
  cases x with
  | home => rfl
  | bh => rfl
  | cell s' j' o =>
    simp only [finalizeCell]; rw [if_neg (fun h => hx h.2.2)]

omit hM hd in
lemma finalizeCell_out (s : Bool) (j : ℕ) (dec : Nd M d → Option Bool) (x : Nd M d)
    (hx : ¬ ∃ (j' : Fin M) (o : Fin d), x = .cell s j' o ∧ j'.val = j) :
    finalizeCell s j dec x = dec x := by
  cases x with
  | home => rfl
  | bh => rfl
  | cell s' j' o =>
    simp only [finalizeCell]
    rw [if_neg]
    rintro ⟨rfl, h2, -⟩; exact hx ⟨j', o, rfl, h2⟩

omit hM hd in
lemma finalizeCell_in (s : Bool) (j : ℕ) (dec : Nd M d → Option Bool) (j' : Fin M) (o : Fin d)
    (hj : j'.val = j) : finalizeCell s j dec (.cell s j' o) ≠ none := by
  simp only [finalizeCell]
  split_ifs with h
  · simp
  · intro hc; apply h; simp [hj, hc]

variable (hcF : (cF M d).Ok) {S W : Type*} {k : ℕ}

/-- **The flip keeps the invariant**: the open cell is explored (its undecided bits decided
`false`, which changes no label), the cell behind the closed boundary is opened. -/
lemma gameInv_flip (ph : Ph) (hb : ph.a + 1 < M ∧ ph.c + 1 < M) (dec : Nd M d → Option Bool)
    (c : Config (Nd M d) S W d k) (h : GameInv hcF ph dec c) :
    GameInv hcF ph.flip (finalizeCell ph.lft ph.jo dec) c := by
  have hjo : ph.jo < M := by unfold Ph.jo; split_ifs <;> omega
  have hjc : ph.jc < M := by unfold Ph.jc; split_ifs <;> omega
  have hv : vnet hcF (finalizeCell ph.lft ph.jo dec) = vnet hcF dec := by
    unfold vnet; rw [hubOf_finalizeCell]
  have hh := hubOf_finalizeCell ph.lft ph.jo dec
  refine ⟨fun i => Or.inl (KO_flip hM hd (h.pos i)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- transits
    intro i q hq
    rw [hv, hh]
    obtain ⟨hql, hdr⟩ := h.tr i q hq
    refine ⟨hql, Or.inr (Or.inr ?_)⟩
    have hxK : inK ph.flip (c.pos i) := KO_flip hM hd (h.pos i)
    have hxo : ¬ openP ph.flip (c.pos i) := inK_not_openP hxK
    rcases hdr with ⟨-, -, hz⟩ | ⟨h1, -, hz⟩ | ⟨hzK, hz2, -⟩
    · rw [hz]
      have := openHub_flip hM hd ph hjo
      exact ⟨Or.inl this, fun h' => absurd h' (inK_not_openP this), fun h' => absurd h' hxo⟩
    · rw [hz]
      obtain ⟨h2, -, h4⟩ := closedTgt_flip hM hd ph hjc
      exact ⟨Or.inr h2, fun _ => Or.inl (by rw [h4, h1]), fun h' => absurd h' hxo⟩
    · exact ⟨Or.inl (KO_flip hM hd hzK), fun h' => absurd hzK (openP_flip hM hd h'),
        fun h' => absurd h' hxo⟩
  · -- explored bits
    intro x hxc hxK
    rcases inK_flip hM hd hxK with h1 | ⟨j, o, rfl, hj⟩
    · rw [finalizeCell_mono _ _ _ _ (h.decK x hxc h1)]; exact h.decK x hxc h1
    · exact finalizeCell_in _ _ _ j o hj
  · -- untouched bits
    intro x hxc hxK
    have h1 : ¬ KO ph x := fun h' => hxK (Or.inl (KO_flip hM hd h'))
    rw [finalizeCell_out]
    · exact h.decOut x hxc h1
    · rintro ⟨j, o, rfl, hj⟩
      exact hxK (Or.inl (by
        show j.val < ph.flip.side ph.lft
        rw [flip_side, if_pos rfl, side_lft]; omega))
  · -- witnesses: the new open cell is undecided
    intro x hxo hxc hx
    have h1 := openP_flip hM hd hxo
    rw [finalizeCell_out, h.decOut x hxc h1] at hx
    · exact absurd rfl hx
    · rintro ⟨j, o, rfl, hj⟩
      obtain ⟨j', o', he, -, -⟩ := openP_cell hxo
      have h2 := (Nd.cell.inj he).1; rw [flip_lft] at h2
      revert h2; cases ph.lft <;> decide
  · intro i hio; exact absurd (h.pos i) (openP_flip hM hd hio)
  · intro i q hq hzo hz0
    rw [hv] at hzo hz0
    obtain ⟨-, hdr⟩ := h.tr i q hq
    rcases hdr with ⟨-, -, hz⟩ | ⟨-, -, hz⟩ | ⟨hzK, -, -⟩
    · rw [hz] at hzo; exact absurd hzo (inK_not_openP (openHub_flip hM hd ph hjo))
    · rw [hz] at hz0; rw [(closedTgt_flip hM hd ph hjc).2.1] at hz0; omega
    · exact absurd hzK (openP_flip hM hd hzo)
  · intro i q hq hio; exact absurd (h.pos i) (openP_flip hM hd hio)

end Flip

/-! ## The invariant along the play -/

section Run

variable (hcF : (cF M d).Ok) {S W : Type*} {k : ℕ} (P : Protocol S W d) (F : ℕ) (hk : 0 < k)

/-- **The invariant of the play**: the phase has the shape of the alternating flips; during the
game, `GameInv`; after it, every hub bit is decided. -/
structure Inv (st : VSt S W M d k) : Prop where
  shape : st.ph.Shape
  le : st.ph.a + st.ph.c ≤ F
  game : ¬ Ended F st.ph → GameInv hcF st.ph st.dec st.cfg
  done_ : Ended F st.ph → ∀ x, st.dec x ≠ none

omit hcF in
/-- During the game (at most `2M - 4` flips) the explored cells stay below the far cells. -/
lemma bounds_of (ph : Ph) (hsh : ph.Shape) (hnE : ¬ Ended F ph) (hF : F + 4 ≤ 2 * M) :
    ph.a + 1 < M ∧ ph.c + 1 < M := by
  obtain ⟨h1, h2⟩ := hsh
  unfold Ended at hnE
  cases hl : ph.lft
  · have := h2 hl; omega
  · have := h1 hl; omega

lemma inv_init (hF1 : 1 ≤ F) : Inv hcF F (vrun hcF P F hk 0) := by
  refine ⟨⟨fun _ => rfl, fun h => by cases h⟩, Nat.zero_le _, fun _ => ?_, fun h => ?_⟩
  · refine ⟨fun i => Or.inl trivial, ?_, ?_, fun _ _ _ => rfl, ?_, ?_, ?_, ?_⟩
    · intro i p hp; simp [vrun, init] at hp
    · intro x _ hx
      cases x with
      | home => cases ‹ChordP _›
      | bh => cases hx
      | cell s j o => simp [vrun, inK, Ph.side] at hx
    · intro x _ _ hx; exact absurd rfl hx
    · intro i hi; simp [vrun, init, openP] at hi
    · intro i p hp; simp [vrun, init] at hp
    · intro i p hp; simp [vrun, init] at hp
  · simp [vrun, Ended] at h; omega

lemma inv_vstep (hF : F + 4 ≤ 2 * M) (t : ℕ) (st : VSt S W M d k) (h : Inv hcF F st) :
    Inv hcF F (vstep hcF P F hk t st) := by
  have hM := hcF.hM; have hd := hcF.hd
  unfold vstep
  simp only
  by_cases hE : Ended F st.ph
  · rw [if_neg (fun h' => h'.1 hE)]
    have hdec : departDec hcF P F st.ph st.dec st.cfg (ev F hk t st) = st.dec := by
      rcases departDec_at hcF P F st.ph st.dec st.cfg (ev F hk t st) with h1 | ⟨-, -, h3, -⟩
      · exact h1
      · exact absurd hE h3
    refine ⟨h.shape, h.le, fun h' => absurd hE h', fun _ => ?_⟩
    rw [hdec]; exact h.done_ hE
  · have hb := bounds_of F st.ph h.shape hE hF
    have hg := gameInv_step hcF P F st.ph hb hE st.dec st.cfg (h.game hE) (ev F hk t st) (by
      intro he
      simp only [ev, decide_eq_true_eq] at he
      exact he)
    split_ifs with hflip hE'
    · -- the last flip
      refine ⟨Ph.shape_flip h.shape, ?_, fun h' => absurd hE' h', fun _ x => by simp [finalizeAll]⟩
      rw [Ph.flip_sum]; unfold Ended at hE; omega
    · refine ⟨Ph.shape_flip h.shape, ?_, fun _ => ?_, fun h' => absurd h' hE'⟩
      · rw [Ph.flip_sum]; unfold Ended at hE; omega
      · exact gameInv_flip hM hd hcF st.ph hb _ _ hg
    · exact ⟨h.shape, h.le, fun _ => hg, fun h' => absurd h' hE⟩

lemma inv_vrun (hF : F + 4 ≤ 2 * M) (hF1 : 1 ≤ F) (t : ℕ) : Inv hcF F (vrun hcF P F hk t) := by
  induction t with
  | zero => exact inv_init hcF P F hk hF1
  | succ t ih => exact inv_vstep hcF P F hk hF t _ ih

end Run

end MobilityMatters.Papers.Dobrev2006TimeLower
