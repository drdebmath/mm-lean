module

public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSInv

@[expose] public section

/-!
# Token-head rule, piece P7: pass 3 freezes everybody, then the unique flag

Piece P7 of the contract of hub task #2399 (version 2) for the rule `tkRule`, an **own variant** of
[Kshemkalyani2025NearLinear] Algorithms 1 to 7 with the probing of [Sudo2024NearLinear].  The
statements speak about the rest rounds `rest U = 9 U + 1`, before any token is in pass 3 (`Pre`)
unless they say otherwise.

| source | Lean name | status |
|---|---|---|
| own variant (rule of hub task #6919), piece P7 | `freeze_walk` | PROVED |
| the waiting time of a token for its schedule bit | `goes_soon` | PROVED |
| one unit with and without a move of the token in pass 3 | `Wk.move`, `Wk.quiet` | PROVED |
| the stored ports are a rooted tree, and the walk on it with cursors | `Ready.tre`, `Gh.fwd`, `Gh.bwd` | PROVED |
| dispersion, stored tree, flag and time of [Kshemkalyani2025NearLinear], [Sudo2024NearLinear] | - | NOT STATED here (other pieces) |

The proof: in pass 3 everybody is a settler at its own node and only the token moves.  `Wk` is the
state of a round and `Gh` the walk on the tree: each agent has a cursor `c i`, and a child of `i`
behind port code `p` is frozen exactly when `i` is frozen or `p < c i`.  A move forward raises the
depth of the token, a move back freezes one agent, so `2 * (frozen agents) + depth` grows by one with
each move (`At.move`) and stays below `3 n` (`At.walk`).  A move waits `O(log (n + U))` units for the
schedule bit (`goes_soon`, `unit_bound`), and units have nine rounds.
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSFreeze

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSRule
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSInv

variable {w : GraphAgentInstance} {k : ℕ}

/-! ## The schedule bit comes soon -/

/-- Two units half a period apart have opposite schedule bits. -/
theorem goes_flip (x U : ℕ) (h : (U + (2 * U.size + 4)).size = U.size) :
    goes x U = true ∨ goes x (U + (2 * U.size + 4)) = true := by
  unfold goes
  rw [h]
  generalize hL : 2 * U.size + 4 = L
  have hL0 : 0 < L := by omega
  have hr : U % (2 * L) < 2 * L := Nat.mod_lt _ (by omega)
  have e : (U + L) % (2 * L) = (U % (2 * L) + L) % (2 * L) := (Nat.mod_add_mod _ _ _).symm
  rw [e]
  generalize U % (2 * L) = r at hr
  by_cases hlt : r < L
  · rw [Nat.mod_eq_of_lt (show r + L < 2 * L by omega), Nat.add_mod_right]
    have h1 : ¬ L ≤ r := by omega
    have h2 : L ≤ r + L := by omega
    cases x.testBit (r % L) <;> simp [h1, h2]
  · have e2 : (r + L) % (2 * L) = r - L := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have e3 : (r - L) % L = r % L := (Nat.mod_eq_sub_mod (by omega)).symm
    rw [e2, e3]
    have h1 : L ≤ r := by omega
    have h2 : ¬ L ≤ r - L := by omega
    cases x.testBit (r % L) <;> simp [h1, h2]

/-- **A token waits `O(log U)` units** for its schedule bit. -/
theorem goes_soon (x U : ℕ) : ∃ V, U ≤ V ∧ V ≤ U + 4 * U.size + 46 ∧ goes x V = true := by
  obtain ⟨W, hW1, hW2, hW3, hW4⟩ : ∃ W, U ≤ W ∧ W ≤ U + 16 ∧ 5 ≤ W.size ∧ W.size ≤ U.size + 5 := by
    by_cases h : 16 ≤ U
    · exact ⟨U, le_rfl, by omega, Nat.lt_size.mpr (by omega), by omega⟩
    · refine ⟨16, by omega, by omega, Nat.lt_size.mpr (by omega), ?_⟩
      have : Nat.size 16 ≤ 5 := Nat.size_le.mpr (by omega)
      omega
  by_cases hs : (W + (2 * W.size + 4)).size = W.size
  · rcases goes_flip x W hs with h | h
    · exact ⟨W, hW1, by omega, h⟩
    · exact ⟨_, by omega, by omega, h⟩
  · have hm : W.size ≤ (W + (2 * W.size + 4)).size := Nat.size_le_size (by omega)
    have h2 : 2 ^ W.size ≤ W + (2 * W.size + 4) := Nat.lt_size.mp (by omega)
    have h3 : W < 2 ^ W.size := Nat.lt_size_self W
    generalize W.size = m at *
    have hp : ∀ m, 5 ≤ m → 2 * (m + 1) + 4 < 2 ^ m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ a ha ih => rw [pow_succ]; omega
    have hp := hp m hW3
    have s1 : (2 ^ m).size = m + 1 := Nat.size_pow
    have s2 : (2 ^ m + (2 * (2 ^ m).size + 4)).size = (2 ^ m).size := by
      rw [s1]
      refine le_antisymm (Nat.size_le.mpr (by rw [pow_succ]; omega)) (Nat.lt_size.mpr (by omega))
    rcases goes_flip x _ s2 with h | h
    · exact ⟨_, by omega, by omega, h⟩
    · exact ⟨_, by omega, by rw [s1]; omega, h⟩

/-! ## The next child port -/

/-- The cursor of a node: the code of its next child port, or `D + 1` after the last one. -/
def curs (D cu : ℕ) : ℕ := if cu = 0 then D + 1 else cu

/-- `nextKid` finds the first child port from `q` on. -/
theorem nextKid_spec {D deg kids q : ℕ} (hd : deg ≤ D) :
    0 < curs D (nextKid deg kids q) ∧
    (∀ p, p ≠ 0 → p ≤ deg → kids.testBit (p - 1) = true →
      (p < curs D (nextKid deg kids q) ↔ p ≤ q)) ∧
    (nextKid deg kids q ≠ 0 → nextKid deg kids q ≤ deg ∧
      kids.testBit (nextKid deg kids q - 1) = true) := by
  unfold nextKid
  cases h : (List.range deg).find? fun x => decide (q ≤ x) && kids.testBit x with
  | none =>
    have h' := List.find?_eq_none.mp h
    refine ⟨by simp [curs], fun p h0 hp hb => ?_, fun h => absurd rfl h⟩
    have := h' (p - 1) (List.mem_range.mpr (by omega))
    simp only [hb, Bool.and_true, decide_eq_true_eq] at this
    simp only [curs, ↓reduceIte]
    omega
  | some x =>
    obtain ⟨hx, hm, hmin⟩ := List.find?_range_eq_some.mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
    have hm := List.mem_range.mp hm
    refine ⟨by simp [curs], fun p h0 hp hb => ?_, fun _ => ⟨by simp only []; omega, by simpa using hx.2⟩⟩
    simp only [curs, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    constructor
    · intro hlt
      by_contra hq
      have := hmin (p - 1) (by omega)
      simp only [hb, Bool.and_true, Bool.not_eq_true', decide_eq_false_iff_not] at this
      omega
    · intro hq
      omega

/-! ## The stored tree and the cursors -/

/-- A rooted tree on the agents: `K i p j` says that `j` is the child of `i` behind port code `p`. -/
structure Tre (K : Fin k → ℕ → Fin k → Prop) (D : ℕ) (dep : Fin k → ℕ) (i₀ : Fin k) : Prop where
  up : ∀ {i i' p p' j}, K i p j → K i' p' j → i = i' ∧ p = p'
  dn : ∀ {i p j j'}, K i p j → K i p j' → j = j'
  le : ∀ {i p j}, K i p j → p ≠ 0 ∧ p ≤ D
  ds : ∀ {i p j}, K i p j → dep j = dep i + 1
  ex : ∀ j, j ≠ i₀ → ∃ i p, K i p j
  rt : ∀ {i p}, ¬ K i p i₀
  r0 : dep i₀ = 0

/-- Induction from the root to the leaves. -/
theorem Tre.ind {K : Fin k → ℕ → Fin k → Prop} {D : ℕ} {dep : Fin k → ℕ} {i₀ : Fin k}
    (T : Tre K D dep i₀) {P : Fin k → Prop} (h0 : P i₀) (hs : ∀ i p j, K i p j → P i → P j) :
    ∀ j, P j := by
  have : ∀ d j, dep j = d → P j := by
    intro d
    induction d with
    | zero =>
      intro j hj
      by_cases h : j = i₀
      · exact h ▸ h0
      · obtain ⟨i, p, hK⟩ := T.ex j h
        have := T.ds hK
        omega
    | succ d ih =>
      intro j hj
      by_cases h : j = i₀
      · exact h ▸ h0
      · obtain ⟨i, p, hK⟩ := T.ex j h
        have := T.ds hK
        exact hs i p j hK (ih i (by omega))
  exact fun j => this _ j rfl

/-- The depth is smaller than the number of agents. -/
theorem Tre.dep_lt {K : Fin k → ℕ → Fin k → Prop} {D : ℕ} {dep : Fin k → ℕ} {i₀ : Fin k}
    (T : Tre K D dep i₀) (j : Fin k) : dep j < k := by
  have h : ∀ j, ∀ d ≤ dep j, ∃ i, dep i = d := by
    refine T.ind (fun d hd => ⟨i₀, by have := T.r0; omega⟩) fun i p j hK ih d hd => ?_
    have := T.ds hK
    by_cases hh : d = dep j
    · exact ⟨j, hh.symm⟩
    · exact ih d (by omega)
  have hsub : Finset.range (dep j + 1) ⊆ Finset.univ.image dep := by
    intro d hd
    obtain ⟨i, hi⟩ := h j d (by have := Finset.mem_range.mp hd; omega)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
  have h1 := Finset.card_le_card hsub
  have h2 : (Finset.univ.image dep).card ≤ (Finset.univ : Finset (Fin k)).card :=
    Finset.card_image_le
  rw [Finset.card_range] at h1
  rw [Finset.card_univ, Fintype.card_fin] at h2
  omega

/-- **The walk of pass 3**: the token is at `h`, the agents in `Fz` are frozen, and `c i` is the
cursor of `i` (`0` before the first visit). -/
structure Gh (K : Fin k → ℕ → Fin k → Prop) (h : Fin k) (Fz : Finset (Fin k)) (c : Fin k → ℕ) :
    Prop where
  nh : h ∉ Fz
  c1 : ∀ {i p j}, K i p j → (j ∈ Fz ↔ i ∈ Fz ∨ p < c i)
  c2 : ∀ {i p j}, K i p j → j ∉ Fz → 0 < c j → c i = p
  c4 : ∀ {p j}, K h p j → j ∉ Fz → c j = 0

/-- The token goes to the next child. -/
theorem Gh.fwd {K : Fin k → ℕ → Fin k → Prop} {D : ℕ} {dep : Fin k → ℕ} {i₀ h j : Fin k}
    (T : Tre K D dep i₀) {Fz : Finset (Fin k)} {c : Fin k → ℕ} (G : Gh K h Fz c)
    (hK : K h (c h) j) {c' : ℕ} (hc : ∀ p l, K j p l → ¬ p < c') :
    j ∉ Fz ∧ Gh K j Fz (Function.update c j c') := by
  have hj : j ∉ Fz := fun hj => by
    rcases (G.c1 hK).mp hj with h1 | h1
    · exact G.nh h1
    · omega
  have hj0 := G.c4 hK hj
  have hne : ∀ {i p l}, K i p l → i ≠ l := fun hh e => by
    have := T.ds hh; rw [e] at this; omega
  refine ⟨hj, hj, fun {i p l} hl => ?_, fun {i p l} hl hlF h0 => ?_, fun {p l} hl hlF => ?_⟩
  · by_cases e : i = j
    · subst e
      rw [Function.update_self, G.c1 hl, hj0]
      have := hc p l hl
      simp [this]
    · rw [Function.update_of_ne e]
      exact G.c1 hl
  · by_cases e : l = j
    · subst e
      obtain ⟨rfl, rfl⟩ := T.up hl hK
      rw [Function.update_of_ne (hne hl)]
    · rw [Function.update_of_ne e] at h0
      have h1 := G.c2 hl hlF h0
      by_cases e' : i = j
      · subst e'
        have := (T.le hl).1
        omega
      · rw [Function.update_of_ne e']
        exact h1
  · rw [Function.update_of_ne (hne hl).symm]
    by_contra h0
    have := G.c2 hl hlF (by omega)
    have := (T.le hl).1
    omega

/-- The token goes back to the parent, and its old node freezes. -/
theorem Gh.bwd {K : Fin k → ℕ → Fin k → Prop} {D : ℕ} {dep : Fin k → ℕ} {i₀ h a : Fin k}
    (T : Tre K D dep i₀) {Fz : Finset (Fin k)} {c : Fin k → ℕ} (G : Gh K h Fz c) {p : ℕ}
    (hK : K a p h) (hD : D < c h) {c' : ℕ} (hc : ∀ q l, K a q l → (q < c' ↔ q ≤ p)) :
    a ∉ Fz ∧ a ≠ h ∧ Gh K a (insert h Fz) (Function.update c a c') := by
  have ha : a ∉ Fz := fun h1 => G.nh ((G.c1 hK).mpr (Or.inl h1))
  have hca := G.c2 hK G.nh (by omega)
  have hne : ∀ {i p l}, K i p l → i ≠ l := fun hh e => by
    have := T.ds hh; rw [e] at this; omega
  have hah := hne hK
  refine ⟨ha, hah, by simp [ha, hah], fun {i q l} hl => ?_, fun {i q l} hl hlF h0 => ?_,
    fun {q l} hl hlF => ?_⟩
  · by_cases e : i = a
    · subst e
      rw [Function.update_self, hc q l hl, Finset.mem_insert, Finset.mem_insert, G.c1 hl, hca]
      simp only [ha, hah, false_or]
      constructor
      · rintro (rfl | h1)
        · exact (T.up hl hK).2.le
        · exact h1.le
      · intro h1
        rcases h1.lt_or_eq with h1 | rfl
        · exact Or.inr h1
        · exact Or.inl (T.dn hl hK)
    · rw [Function.update_of_ne e, Finset.mem_insert, Finset.mem_insert, G.c1 hl]
      have hlh : l ≠ h := by rintro rfl; exact e (T.up hl hK).1
      by_cases e' : i = h
      · subst e'
        have := (T.le hl).2
        have : q < c i := by omega
        simp [this]
      · simp [hlh, e']
  · rw [Finset.mem_insert, not_or] at hlF
    by_cases e : l = a
    · subst e
      rw [Function.update_of_ne (hne hl)]
      exact G.c2 hl hlF.2 (by have := (T.le hK).1; omega)
    · rw [Function.update_of_ne e] at h0
      have h1 := G.c2 hl hlF.2 h0
      by_cases e' : i = a
      · subst e'
        have : q = p := by omega
        subst this
        exact absurd (T.dn hl hK) hlF.1
      · rw [Function.update_of_ne e']
        exact h1
  · rw [Finset.mem_insert, not_or] at hlF
    rw [Function.update_of_ne (hne hl).symm]
    by_contra h0
    have h1 := G.c2 hl hlF.2 (by omega)
    have : q = p := by omega
    subst this
    exact hlF.1 (T.dn hl hK)

/-! ## The flag -/

/-- Only a freezing agent raises the flag. -/
theorem core_dn {deg : ℕ} {me : Ag} {l : List Ag} (h : me.2.dn = false) :
    (core deg me l).1.dn = false ∨ (core deg me l).1.role = 3 := by
  have h1 : (slot1 me).1.dn = false := by unfold slot1; split <;> exact h
  have h2 : (slot2 deg me l).1.dn = false := by
    have hp : (prep2 me).dn = false := by unfold prep2; split <;> exact h
    have hl : (leave2 me (prep2 me)).1.dn = false := by unfold leave2; split <;> exact hp
    unfold slot2
    split
    · exact hl
    · split
      · exact hl
      · split
        · split
          · exact hp
          · exact hl
        · split <;> exact hp
  have h3 : (slot3 me l).1.dn = false := by
    unfold slot3
    split
    · exact h
    · split
      · split <;> exact h
      · exact h
  have h4 : (slot4 deg me l).1.dn = false := by
    unfold slot4
    split
    · split <;> exact h
    · split <;> exact h
  have h5 : (slot5 me l).1.dn = false := by
    unfold slot5
    split
    · exact h
    · unfold send
      split
      · split
        · exact h
        · split
          · dsimp only
            split <;> exact h
          · exact h
      · split <;> exact h
  have h6 : (slot6 deg me l).1.dn = false := by
    unfold slot6
    split
    · split <;> exact h
    · split
      · split
        · exact h
        · exact (receive_keep _ _ _ _ _ _ _).2.2.2.2.2.2.1.trans h
      · exact h
  have h7 : (slot78 me l).1.dn = false := by
    unfold slot78
    split
    · dsimp only
      unfold settle78
      split <;> exact h
    · split
      · exact h
      · split <;> exact h
  have h0 : (slot0 deg me l).dn = false ∨ (slot0 deg me l).role = 3 := by
    unfold slot0
    split
    · exact Or.inl h
    · split
      · split
        · exact Or.inr rfl
        · rename_i hh
          exact Or.inl (Bool.eq_false_iff.mpr hh)
      · split <;> exact Or.inl h
  unfold core
  split
  · exact h0
  left
  split
  · exact h1
  split
  · exact h2
  split
  · exact h3
  split
  · exact h4
  split
  · exact h5
  split
  · exact h6
  · exact h7

/-- A frozen agent keeps its record. -/
theorem rc_frozen (R : PhaseRun tkRule w k) {s : ℕ} {i : Fin k} (h : (rc R s i).role = 3) (d : ℕ) :
    rc R (s + d) i = rc R s i := by
  have := run_frozen R h d
  unfold rc
  rw [this]

/-- An agent with the flag is frozen. -/
theorem dn_role (R : PhaseRun tkRule w k) (h0 : Start R) :
    ∀ t i, (rc R t i).dn = true → (rc R t i).role = 3
  | 0, i, h => by
    have e : rc R 0 i = {} := by
      unfold rc
      rw [h0 i]
      exact dec_zero
    rw [e] at h
    simp at h
  | t + 1, i, h => by
    by_cases h3 : (rc R t i).role = 3
    · rw [rc_frozen R h3 1]
      exact h3
    · have hd : (ag R t i).2.dn = false := by
        by_contra hh
        exact h3 (dn_role R h0 t i (Bool.eq_true_of_not_eq_false hh))
      have hc := core_dn (deg := w.G.degree (R.pos t i)) (l := al R t i) hd
      change (co R t i).1.dn = false ∨ (co R t i).1.role = 3 at hc
      rcases step_any R h3 with ⟨e, -⟩ | ⟨e, e1, -⟩
      · rw [e] at h ⊢
        rcases hc with hc | hc
        · rw [hc] at h; simp at h
        · exact hc
      · rw [e1] at h ⊢
        rcases hc with hc | hc
        · have h' : (co R t i).1.dn = true := h
          rw [hc] at h'; simp at h'
        · exact hc

/-! ## The rounds of the walk -/

/-- A frozen agent keeps its record and its node for one round. -/
theorem step_frozen (R : PhaseRun tkRule w k) {t : ℕ} {i : Fin k} (h : (rc R t i).role = 3) :
    rc R (t + 1) i = rc R t i ∧ R.pos (t + 1) i = R.pos t i := by
  refine ⟨rc_frozen R h 1, ?_⟩
  have := (R.hstep t i).1
  rw [rule_frozen h] at this
  exact this

/-- The record of a settler at home that is not frozen. -/
structure Ac (t L B d : ℕ) (s : St) : Prop where
  role : s.role = 2
  clk : s.clk = t
  tk : s.tk = false
  away : s.away = false
  frz : s.frz = false
  dn : s.dn = false
  xp : s.xp = 0
  gl : s.gl = L
  gb : s.gb = B
  hlp : s.hlp ≤ d

/-- **The state of pass 3** in round `t`: everybody is at home with its tree ports of round `T`, the
agents in `Fz` are frozen, the others are settlers of the group `(L, B)`, and `h` holds the token
with the next child port `cu`. -/
structure Wk (R : PhaseRun tkRule w k) (T t L B : ℕ) (h : Fin k) (Fz : Finset (Fin k)) (cu : ℕ) :
    Prop where
  inj : Function.Injective (R.pos T)
  pos : ∀ i, R.pos t i = R.pos T i
  par : ∀ i, (rc R t i).par = (rc R T i).par
  kids : ∀ i, (rc R t i).kids = (rc R T i).kids
  fz : ∀ i ∈ Fz, (rc R t i).role = 3 ∧ (rc R t i).xp = 0 ∧ (rc R t i).dn = false
  ac : ∀ i, i ∉ Fz → Ac t L B (w.G.degree (R.pos T i)) (rc R t i)
  hd : ∀ i, i ∉ Fz → ((rc R t i).head = true ↔ i = h)
  nh : h ∉ Fz
  ps : (rc R t h).pass = 3
  cu : (rc R t h).cur = cu

/-- The new record `m` of a settler that stays a settler at home, from its old record `s`. -/
structure Nx (t : ℕ) (s m : St) : Prop where
  role : m.role = s.role
  clk : m.clk = t
  tk : m.tk = false
  away : m.away = false
  frz : m.frz = false
  dn : m.dn = false
  xp : m.xp = 0
  gl : m.gl = s.gl
  gb : m.gb = s.gb
  hlp : m.hlp ≤ s.hlp
  par : m.par = s.par
  kids : m.kids = s.kids
  head : m.head = s.head
  pass : m.pass = s.pass
  cur : m.cur = s.cur

/-- Nothing that the walk reads has changed. -/
theorem Wk.upd {R : PhaseRun tkRule w k} {T t L B cu : ℕ} {h : Fin k} {Fz : Finset (Fin k)}
    (W : Wk R T t L B h Fz cu) {t' : ℕ}
    (hf : ∀ i ∈ Fz, rc R t' i = rc R t i ∧ R.pos t' i = R.pos t i)
    (ha : ∀ i, i ∉ Fz → R.pos t' i = R.pos t i ∧ Nx t' (rc R t i) (rc R t' i)) :
    Wk R T t' L B h Fz cu where
  inj := W.inj
  pos i := by
    by_cases hi : i ∈ Fz
    · rw [(hf i hi).2, W.pos]
    · rw [(ha i hi).1, W.pos]
  par i := by
    by_cases hi : i ∈ Fz
    · rw [(hf i hi).1, W.par]
    · rw [(ha i hi).2.par, W.par]
  kids i := by
    by_cases hi : i ∈ Fz
    · rw [(hf i hi).1, W.kids]
    · rw [(ha i hi).2.kids, W.kids]
  fz i hi := by rw [(hf i hi).1]; exact W.fz i hi
  ac i hi := by
    have a := W.ac i hi
    have n := (ha i hi).2
    exact ⟨n.role.trans a.role, n.clk, n.tk, n.away, n.frz, n.dn, n.xp, n.gl.trans a.gl,
      n.gb.trans a.gb, n.hlp.trans a.hlp⟩
  hd i hi := by rw [(ha i hi).2.head]; exact W.hd i hi
  nh := W.nh
  ps := by rw [(ha h W.nh).2.pass]; exact W.ps
  cu := by rw [(ha h W.nh).2.cur]; exact W.cu

/-- A quiet round. -/
theorem Wk.next {R : PhaseRun tkRule w k} {T t L B cu : ℕ} {h : Fin k} {Fz : Finset (Fin k)}
    (W : Wk R T t L B h Fz cu)
    (ha : ∀ i, i ∉ Fz → ∃ m, co R t i = (m, 0) ∧ Nx (t + 1) (rc R t i) m) :
    Wk R T (t + 1) L B h Fz cu := by
  refine W.upd (fun i hi => step_frozen R (W.fz i hi).1) fun i hi => ?_
  obtain ⟨m, hm, hn⟩ := ha i hi
  obtain ⟨e1, e2⟩ := step_stay R (by rw [(W.ac i hi).role]; omega) hm
  exact ⟨e2, e1 ▸ hn⟩

/-- Each agent is alone at its node. -/
theorem Wk.alone {R : PhaseRun tkRule w k} {T t L B cu : ℕ} {h : Fin k} {Fz : Finset (Fin k)}
    (W : Wk R T t L B h Fz cu) {i : Fin k} {x : Ag} (hx : x ∈ al R t i) :
    x = ag R t i := by
  obtain ⟨j, hj, rfl⟩ := (mem_al R).mp hx
  rw [W.pos, W.pos] at hj
  rw [W.inj hj]

/-- What a settler of the walk reads about itself. -/
theorem Wk.me {R : PhaseRun tkRule w k} {T t L B cu : ℕ} {h : Fin k} {Fz : Finset (Fin k)}
    (W : Wk R T t L B h Fz cu) {i : Fin k} (hi : i ∉ Fz) :
    isS (ag R t i) = true ∧ awayS (ag R t i) = false ∧ home (ag R t i) = true ∧
      isZ (ag R t i) = false ∧ probing (ag R t i).2 = false ∧ (ag R t i).2.clk = t := by
  have a := W.ac i hi
  have h1 := a.role
  have h2 := a.away
  refine ⟨by simp [isS, ag, h1], by simp [awayS, ag, h2], by simp [home, isS, ag, h1, h2],
    by simp [isZ, ag, h1], ?_, a.clk⟩
  by_cases hh : i = h
  · subst hh
    simp [probing, ag, W.ps]
  · have : (rc R t i).head = false := by
      by_contra hc
      exact hh ((W.hd i hi).mp (by simpa using hc))
    simp [probing, ag, this]

/-- A property that the agent itself does not have holds nowhere at its node. -/
theorem Wk.fil {R : PhaseRun tkRule w k} {T t L B cu : ℕ} {h : Fin k} {Fz : Finset (Fin k)}
    (W : Wk R T t L B h Fz cu) {i : Fin k} {f : Ag → Bool} (hf : f (ag R t i) = false) :
    (al R t i).filter f = [] := by
  rw [List.filter_eq_nil_iff]
  intro x hx
  rw [W.alone hx, hf]
  simp

/-- A settler of the walk is the settler of its node. -/
theorem Wk.psi {R : PhaseRun tkRule w k} {T t L B cu : ℕ} {h : Fin k} {Fz : Finset (Fin k)}
    (W : Wk R T t L B h Fz cu) {i : Fin k} (hi : i ∉ Fz) :
    psi (al R t i) = some (ag R t i) := by
  refine psi_eq R rfl ((home_ag R).mp (W.me hi).2.2.1) fun a ha _ => ?_
  rw [W.pos, W.pos] at ha
  exact W.inj ha

/-- **Slots 1 and 2**: old helpers go to their port and come back. -/
theorem Wk.slot12 {R : PhaseRun tkRule w k} {T t L B cu : ℕ} {h : Fin k} {Fz : Finset (Fin k)}
    (W : Wk R T t L B h Fz cu) (h9 : t % 9 = 1) : Wk R T (t + 1 + 1) L B h Fz cu := by
  have k1 : ∀ i, i ∉ Fz → (∃ e, rc R (t + 1) i = { tick (rc R t i) with away := true, entry := e } ∧
      Lead w (R.pos (t + 1) i) e (R.pos t i)) ∨
      (rc R (t + 1) i = tick (rc R t i) ∧ R.pos (t + 1) i = R.pos t i) := by
    intro i hi
    have a := W.ac i hi
    have m := W.me hi
    have h3 : (rc R t i).role ≠ 3 := by rw [a.role]; omega
    have hco : co R t i = slot1 (ag R t i) := by simp [co, core, m.2.2.2.2.2, h9]
    by_cases hh : (rc R t i).hlp = 0
    · have : co R t i = (tick (rc R t i), 0) := by
        rw [hco]; unfold slot1; rw [ite_eq_right (fun h => h.2 hh)]; rfl
      exact Or.inr (step_stay R h3 this)
    · have : co R t i = ({ tick (rc R t i) with away := true }, (rc R t i).hlp) := by
        rw [hco]; unfold slot1; rw [ite_eq_left ⟨m.1, hh⟩]; rfl
      obtain ⟨u, hu⟩ := exists_lead (v := R.pos t i) hh (by rw [W.pos]; exact a.hlp)
      obtain ⟨e, e1, e2, e3⟩ := step_go R h3 this hu
      exact Or.inl ⟨e, e1, e2 ▸ e3⟩
  have fz1 : ∀ i ∈ Fz, rc R (t + 1) i = rc R t i ∧ R.pos (t + 1) i = R.pos t i :=
    fun i hi => step_frozen R (W.fz i hi).1
  have role1 : ∀ i, i ∉ Fz → (rc R (t + 1) i).role = 2 ∧ (rc R (t + 1) i).clk = t + 1 ∧
      probing (rc R (t + 1) i) = false := by
    intro i hi
    have a := W.ac i hi
    have m := (W.me hi).2.2.2.2.1
    rcases k1 i hi with ⟨e, e1, -⟩ | ⟨e1, -⟩ <;> rw [e1] <;>
      exact ⟨a.role, congrArg (· + 1) a.clk, m⟩
  refine W.upd (fun i hi => ?_) fun i hi => ?_
  · obtain ⟨e1, e2⟩ := step_frozen R (t := t + 1) (i := i) (by rw [(fz1 i hi).1]; exact (W.fz i hi).1)
    exact ⟨e1.trans (fz1 i hi).1, e2.trans (fz1 i hi).2⟩
  · have a := W.ac i hi
    have r := role1 i hi
    have h3 : (rc R (t + 1) i).role ≠ 3 := by rw [r.1]; omega
    have hco : co R (t + 1) i = leave2 (ag R (t + 1) i) (prep2 (ag R (t + 1) i)) := by
      have h2 : (ag R (t + 1) i).2.clk % 9 = 2 := by
        show (rc R (t + 1) i).clk % 9 = 2
        rw [r.2.1]; omega
      have : co R (t + 1) i = slot2 (w.G.degree (R.pos (t + 1) i)) (ag R (t + 1) i)
          (al R (t + 1) i) := by simp [co, core, h2]
      rw [this]
      unfold slot2
      cases hp : TriangleKKMSRule.psi (al R (t + 1) i) with
      | none => rfl
      | some s =>
        obtain ⟨j, -, rfl, hj⟩ := psi_some R hp
        have hjF : j ∉ Fz := fun hj' => by
          have h1 := hj.1
          unfold Se at h1
          rw [(fz1 j hj').1, (W.fz j hj').1] at h1
          omega
        have hpr : probing (ag R (t + 1) j).2 = false := (role1 j hjF).2.2
        simp only [hpr, Bool.false_and, ↓reduceIte]
    rcases k1 i hi with ⟨e, e1, e2⟩ | ⟨e1, e2⟩
    · have haw : awayS (ag R (t + 1) i) = true := by
        rw [awayS_ag]; exact ⟨r.1, by rw [e1]⟩
      unfold leave2 prep2 at hco
      simp only [haw, ↓reduceIte] at hco
      have hen : (ag R (t + 1) i).2.entry = e := by
        show (rc R (t + 1) i).entry = e
        rw [e1]
      rw [← hen] at e2
      obtain ⟨e', g1, g2, -⟩ := step_go R h3 hco e2
      refine ⟨g2, ?_⟩
      rw [g1]
      simp only [ag, e1]
      exact ⟨rfl, congrArg (· + 1 + 1) a.clk, a.tk, rfl, a.frz, a.dn, rfl, rfl, rfl, Nat.zero_le _,
        rfl, rfl, rfl, rfl, rfl⟩
    · have haw : awayS (ag R (t + 1) i) = false := by
        have := a.away
        simp [awayS, ag, e1, tick, this]
      unfold leave2 prep2 at hco
      simp only [haw, Bool.false_eq_true, ↓reduceIte] at hco
      obtain ⟨g1, g2⟩ := step_stay R h3 hco
      refine ⟨g2.trans e2, ?_⟩
      rw [g1]
      simp only [ag, e1]
      exact ⟨rfl, congrArg (· + 1 + 1) a.clk, a.tk, a.away, a.frz, a.dn, rfl, rfl, rfl, le_rfl,
        rfl, rfl, rfl, rfl, rfl⟩

/-- One more round changes nothing that the walk reads. -/
theorem Ac.nx {t L B : ℕ}
    {d : ℕ} {s : St} (a : Ac t L B d s) : Nx (t + 1) s (tick s) :=
  ⟨rfl, congrArg (· + 1) a.clk, a.tk, a.away, a.frz, a.dn, a.xp, rfl, rfl, le_rfl, rfl, rfl, rfl,
    rfl, rfl⟩

/-- **Slot 3** is quiet. -/
theorem Wk.slot3 {R : PhaseRun tkRule w k} {T t L B cu : ℕ} {h : Fin k} {Fz : Finset (Fin k)}
    (W : Wk R T t L B h Fz cu) (h9 : t % 9 = 3) : Wk R T (t + 1) L B h Fz cu := by
  refine W.next fun i hi => ⟨tick (rc R t i), ?_, (W.ac i hi).nx⟩
  have m := W.me hi
  have hx : (ag R t i).2.xp = 0 := (W.ac i hi).xp
  have hf : (al R t i).find? (fun a => a.2.xp != 0 && (a.2.xl == (ag R t i).2.gl &&
      a.2.xb == (ag R t i).2.gb)) = none := by
    rw [List.find?_eq_none]
    intro x hxm
    rw [W.alone hxm, hx]
    simp
  have : co R t i = TriangleKKMSRule.slot3 (ag R t i) (al R t i) := by
    simp [co, core, m.2.2.2.2.2, h9]
  rw [this]
  unfold TriangleKKMSRule.slot3
  rw [ite_eq_right (fun h => h hx), ite_eq_left m.2.2.1, hf]
  rfl

/-- **Slot 4** is quiet. -/
theorem Wk.slot4 {R : PhaseRun tkRule w k} {T t L B cu : ℕ} {h : Fin k} {Fz : Finset (Fin k)}
    (W : Wk R T t L B h Fz cu) (h9 : t % 9 = 4) : Wk R T (t + 1) L B h Fz cu := by
  refine W.next fun i hi => ⟨{ tick (rc R t i) with xp := 0 }, ?_, ?_⟩
  · have m := W.me hi
    have : co R t i = TriangleKKMSRule.slot4 (w.G.degree (R.pos t i)) (ag R t i) (al R t i) := by
      simp [co, core, m.2.2.2.2.2, h9]
    rw [this]
    unfold TriangleKKMSRule.slot4
    rw [ite_eq_right (fun h => by rw [m.2.2.2.2.1] at h; simp at h),
      ite_eq_right (by rw [m.2.1]; simp)]
    rfl
  · have a := (W.ac i hi).nx
    exact ⟨a.role, a.clk, a.tk, a.away, a.frz, a.dn, rfl, a.gl, a.gb, a.hlp, a.par, a.kids, a.head,
      a.pass, a.cur⟩

/-- Slot 5 for a settler without the token. -/
theorem Wk.co5 {R : PhaseRun tkRule w k} {T t L B cu : ℕ} {h : Fin k} {Fz : Finset (Fin k)}
    (W : Wk R T t L B h Fz cu) (h9 : t % 9 = 5) {i : Fin k} (hi : i ∉ Fz) (hh : i ≠ h) :
    co R t i = (tick (rc R t i), 0) := by
  have m := W.me hi
  have : co R t i = slot5 (ag R t i) (al R t i) := by simp [co, core, m.2.2.2.2.2, h9]
  rw [this]
  have hd : ¬ (ag R t i).2.head = true := fun hc => hh ((W.hd i hi).mp hc)
  have hm : tokenMove (al R t i) = none := by
    unfold tokenMove
    rw [W.psi hi]
    simp only [hd, Bool.false_eq_true, ↓reduceIte]
  unfold slot5
  rw [hm]
  rfl

/-- Slot 5 for the settler with the token. -/
theorem Wk.co5h {R : PhaseRun tkRule w k} {T t L B cu : ℕ} {h : Fin k} {Fz : Finset (Fin k)}
    (W : Wk R T t L B h Fz cu) (h9 : t % 9 = 5) {x : ℕ} {fw : Bool}
    (hx : tgt (rc R t h) = some (x, fw)) (hx0 : x ≠ 0) :
    co R t h = if goes (R.lab h) (t / 9) = true then
      ({ take (tick (rc R t h)) (rc R t h) fw with away := true, outp := x }, x)
      else (tick (rc R t h), 0) := by
  have m := W.me W.nh
  have : co R t h = slot5 (ag R t h) (al R t h) := by simp [co, core, m.2.2.2.2.2, h9]
  rw [this]
  have hd : (ag R t h).2.head = true := (W.hd h W.nh).mpr rfl
  have hx' : tgt (ag R t h).2 = some (x, fw) := hx
  have hm : tokenMove (al R t h) = some (ag R t h, (x, fw)) := by
    unfold tokenMove
    rw [W.psi W.nh]
    simp only [hd, ↓reduceIte, hx', hx0]
  unfold slot5
  rw [hm]
  simp only [send, W.fil m.2.2.2.1, pick, m.2.2.1, m.2.2.2.2.2, true_and]
  rfl

/-- **Slot 5** is quiet without the schedule bit. -/
theorem Wk.slot5q {R : PhaseRun tkRule w k} {T t L B cu : ℕ} {h : Fin k} {Fz : Finset (Fin k)}
    (W : Wk R T t L B h Fz cu) (h9 : t % 9 = 5) {x : ℕ} {fw : Bool}
    (hx : tgt (rc R t h) = some (x, fw)) (hx0 : x ≠ 0) (hg : goes (R.lab h) (t / 9) = false) :
    Wk R T (t + 1) L B h Fz cu := by
  refine W.next fun i hi => ⟨tick (rc R t i), ?_, (W.ac i hi).nx⟩
  by_cases hh : i = h
  · subst hh
    rw [W.co5h h9 hx hx0, hg]
    rfl
  · exact W.co5 h9 hi hh

/-- **Slot 6** is quiet without a visitor. -/
theorem Wk.slot6 {R : PhaseRun tkRule w k} {T t L B cu : ℕ} {h : Fin k} {Fz : Finset (Fin k)}
    (W : Wk R T t L B h Fz cu) (h9 : t % 9 = 6) : Wk R T (t + 1) L B h Fz cu := by
  refine W.next fun i hi => ⟨tick (rc R t i), ?_, (W.ac i hi).nx⟩
  have m := W.me hi
  have : co R t i = TriangleKKMSRule.slot6 (w.G.degree (R.pos t i)) (ag R t i) (al R t i) := by
    simp [co, core, m.2.2.2.2.2, h9]
  rw [this]
  have hb : best6 (al R t i) = none := by
    unfold best6
    rw [W.fil (by simp only [m.2.1, Bool.false_and])]
    rfl
  unfold TriangleKKMSRule.slot6
  rw [ite_eq_right (by rw [m.2.1]; simp), ite_eq_left m.2.2.1, hb]
  rfl

/-- Slots 7 and 8 for a settler. -/
theorem co78 (R : PhaseRun tkRule w k) {t : ℕ} {i : Fin k} (hs : (rc R t i).role = 2)
    (hc : (rc R t i).clk = t) (h9 : t % 9 = 7 ∨ t % 9 = 8) :
    co R t i = (settle78 (ag R t i) (al R t i), 0) := by
  have hc' : (ag R t i).2.clk = t := hc
  have : co R t i = slot78 (ag R t i) (al R t i) := by
    rcases h9 with h9 | h9 <;> simp [co, core, hc', h9]
  rw [this]
  unfold slot78
  rw [ite_eq_left ((isS_ag R).mpr hs)]

/-- **Slots 7 and 8** are quiet when nobody freezes. -/
theorem Wk.slot78 {R : PhaseRun tkRule w k} {T t L B cu : ℕ} {h : Fin k} {Fz : Finset (Fin k)}
    (W : Wk R T t L B h Fz cu) (h9 : t % 9 = 7 ∨ t % 9 = 8) :
    Wk R T (t + 1) L B h Fz cu := by
  refine W.next fun i hi => ⟨_, co78 R (W.ac i hi).role (W.ac i hi).clk h9, ?_⟩
  have a := (W.ac i hi).nx
  rw [settle78_eq (W.ac i hi).frz]
  exact ⟨a.role, a.clk, a.tk, rfl, a.frz, a.dn, a.xp, a.gl, a.gb, a.hlp, a.par, a.kids, a.head,
      a.pass, a.cur⟩

/-- Slot 0 for a settler of the walk: only the end of the pass counts. -/
theorem Wk.co0 {R : PhaseRun tkRule w k} {T t L B cu : ℕ} {h : Fin k} {Fz : Finset (Fin k)}
    (W : Wk R T t L B h Fz cu) (h9 : t % 9 = 0) {i : Fin k} (hi : i ∉ Fz) :
    co R t i = (if (endpass (w.G.degree (R.pos t i)) (rc R t i)).dn = true then
        { endpass (w.G.degree (R.pos t i)) (rc R t i) with
          role := 3, clk := 0, entry := 0, nxt := 0, cur := 0, head := false }
      else
        { endpass (w.G.degree (R.pos t i)) (rc R t i) with
          role := 2, clk := (rc R t i).clk + 1, away := false, tk := false }, 0) := by
  have m := W.me hi
  have : co R t i = (slot0 (w.G.degree (R.pos t i)) (ag R t i) (al R t i), 0) := by
    simp [co, core, m.2.2.2.2.2, h9]
  rw [this]
  have hb : best0 (al R t i) = none := by
    unfold best0
    rw [W.fil (by simp only [m.2.2.2.1, Bool.false_and])]
    rfl
  have ho : owner0 (w.G.degree (R.pos t i)) (al R t i) = some (ag R t i) := by
    unfold owner0
    rw [W.psi hi, hb]
  have hm : mate0 (al R t i) (ag R t i) = none := by
    unfold mate0
    rw [W.fil (by simp only [m.2.2.2.1, Bool.false_and])]
    split <;> rfl
  unfold slot0
  rw [ho]
  simp only [hm, levelup, ↓reduceIte]
  rfl

/-- **Slot 0** is quiet as long as the token has a next port. -/
theorem Wk.slot0 {R : PhaseRun tkRule w k} {T t L B cu : ℕ} {h : Fin k} {Fz : Finset (Fin k)}
    (W : Wk R T t L B h Fz cu) (h9 : t % 9 = 0) {x : ℕ} {fw : Bool}
    (hx : tgt (rc R t h) = some (x, fw)) (hx0 : x ≠ 0) : Wk R T (t + 1) L B h Fz cu := by
  refine W.next fun i hi => ⟨_, W.co0 h9 hi, ?_⟩
  have a := (W.ac i hi).nx
  have he : endpass (w.G.degree (R.pos t i)) (rc R t i) = rc R t i := by
    unfold endpass
    refine ite_eq_right fun hh => ?_
    have := (W.hd i hi).mp hh.1
    subst this
    rw [hx] at hh
    exact hx0 (by simpa using hh.2)
  have hd := (W.ac i hi).dn
  rw [he, hd]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨(W.ac i hi).role.symm, a.clk, rfl, rfl, a.frz, a.dn, a.xp, a.gl, a.gb, a.hlp, a.par, a.kids,
    a.head, a.pass, a.cur⟩

/-- **The end**: the token is at the root and no child is left, so the root raises the flag. -/
theorem Wk.fin {R : PhaseRun tkRule w k} {T t L B cu : ℕ} {h : Fin k} {Fz : Finset (Fin k)}
    (W : Wk R T t L B h Fz cu) (h9 : t % 9 = 0) (hx : tgt (rc R t h) = some (0, false))
    (hall : ∀ i, i ≠ h → i ∈ Fz) :
    (rc R t h).role = 2 ∧ (∀ i, (rc R (t + 1) i).role = 3) ∧
    (∀ i, R.pos (t + 1) i = R.pos T i ∧ (rc R (t + 1) i).par = (rc R T i).par ∧
      (rc R (t + 1) i).kids = (rc R T i).kids) ∧ ∀ i, (rc R (t + 1) i).dn = true ↔ i = h := by
  have a := W.ac h W.nh
  have hco := W.co0 h9 W.nh
  have he : endpass (w.G.degree (R.pos t h)) (rc R t h) = { rc R t h with dn := true } := by
    unfold endpass
    rw [ite_eq_left ⟨(W.hd h W.nh).mpr rfl, by rw [hx]; rfl⟩, ite_eq_right (by rw [W.ps]; omega)]
  rw [he] at hco
  simp only [↓reduceIte] at hco
  obtain ⟨e1, e2⟩ := step_stay R (by rw [a.role]; omega) hco
  have key : ∀ i, (rc R (t + 1) i).role = 3 ∧ (R.pos (t + 1) i = R.pos T i ∧
      (rc R (t + 1) i).par = (rc R T i).par ∧ (rc R (t + 1) i).kids = (rc R T i).kids) ∧
      ((rc R (t + 1) i).dn = true ↔ i = h) := by
    intro i
    by_cases hi : i = h
    · subst hi
      rw [e1, e2]
      exact ⟨rfl, ⟨W.pos i, W.par i, W.kids i⟩, by simp⟩
    · have hF := W.fz i (hall i hi)
      obtain ⟨g1, g2⟩ := step_frozen R hF.1
      rw [g1, g2]
      exact ⟨hF.1, ⟨W.pos i, W.par i, W.kids i⟩, by simp [hF.2.2, hi]⟩
  exact ⟨a.role, fun i => (key i).1, fun i => (key i).2.1, fun i => (key i).2.2⟩

/-- **Slots 5 to 7 with the schedule bit**: the token goes from `h` to `j`; after a move back `h`
is frozen. -/
theorem Wk.move {R : PhaseRun tkRule w k} {T t L B cu : ℕ} {h : Fin k} {Fz : Finset (Fin k)}
    (W : Wk R T t L B h Fz cu) (h9 : t % 9 = 5) {x : ℕ} {fw : Bool}
    (hx : tgt (rc R t h) = some (x, fw)) (hg : goes (R.lab h) (t / 9) = true) {j : Fin k}
    (hl : Lead w (R.pos T h) x (R.pos T j)) (hj : j ∉ Fz) (hjh : j ≠ h) :
    ∃ e, Lead w (R.pos T j) e (R.pos T h) ∧
      Wk R T (t + 1 + 1 + 1) L B j (if fw = true then Fz else insert h Fz)
        (nextKid (w.G.degree (R.pos T j)) (rc R T j).kids (if fw = true then 0 else e)) := by
  have hco := W.co5h h9 hx hl.1
  rw [ite_eq_left hg] at hco
  have ah := W.ac h W.nh
  have r3 : ∀ i, i ∉ Fz → (rc R t i).role ≠ 3 := fun i hi => by rw [(W.ac i hi).role]; omega
  -- slot 5
  obtain ⟨e, h1, p1, l1⟩ := step_go R (r3 h W.nh) hco (by rw [W.pos]; exact hl)
  rw [W.pos] at l1
  have o1 : ∀ i, i ∉ Fz → i ≠ h → rc R (t + 1) i = tick (rc R t i) ∧ R.pos (t + 1) i = R.pos T i :=
    fun i hi hh => by
      obtain ⟨a, b⟩ := step_stay R (r3 i hi) (W.co5 h9 hi hh)
      exact ⟨a, b.trans (W.pos i)⟩
  have f1 : ∀ i ∈ Fz, rc R (t + 1) i = rc R t i ∧ R.pos (t + 1) i = R.pos T i := fun i hi => by
    obtain ⟨a, b⟩ := step_frozen R (W.fz i hi).1
    exact ⟨a, b.trans (W.pos i)⟩
  -- who is at home in slot 6
  have ho1 : ∀ i, i ∉ Fz → i ≠ h → Ho R (t + 1) i := fun i hi hh => by
    have a := W.ac i hi
    unfold Ho Se
    rw [(o1 i hi hh).1]
    exact ⟨a.role, a.away⟩
  have ho1' : ∀ i, Ho R (t + 1) i → i ∉ Fz ∧ i ≠ h := fun i hi => by
    constructor
    · intro hF
      have h1 := hi.1
      unfold Se at h1
      rw [(f1 i hF).1, (W.fz i hF).1] at h1
      omega
    · rintro rfl
      have h2 := hi.2
      rw [h1] at h2
      simp at h2
  have aw1 : ∀ i, awayS (ag R (t + 1) i) = true → i = h := fun i hi => by
    have hi := (awayS_ag R).mp hi
    by_contra hh
    by_cases hF : i ∈ Fz
    · have h1 := hi.1
      unfold Se at h1
      rw [(f1 i hF).1, (W.fz i hF).1] at h1
      omega
    · have := (ho1 i hF hh).2
      rw [hi.2] at this
      simp at this
  have awh : awayS (ag R (t + 1) h) = true := (awayS_ag R).mpr (by
    unfold Se; rw [h1]; exact ⟨ah.role, rfl⟩)
  -- slot 6 for the visitor
  have h2 : ∃ g e', rc R (t + 1 + 1) h = { tick (rc R (t + 1) h) with
      tk := false, head := false, nxt := (rc R (t + 1) h).outp, grave := g
      frz := (rc R (t + 1) h).frz || ((rc R (t + 1) h).tp == 3 && !(rc R (t + 1) h).tf)
      entry := e' } ∧ R.pos (t + 1 + 1) h = R.pos T h := by
    have hp : TriangleKKMSRule.psi (al R (t + 1) h) = some (ag R (t + 1) j) := by
      refine psi_eq R (by rw [(o1 j hj hjh).2, p1]) (ho1 j hj hjh) fun a ha hho => ?_
      obtain ⟨q1, q2⟩ := ho1' a hho
      rw [(o1 a q1 q2).2, (o1 j hj hjh).2] at ha
      exact W.inj ha
    have hc : (ag R (t + 1) h).2.clk % 9 = 6 := by
      show (rc R (t + 1) h).clk % 9 = 6
      rw [h1]
      show ((rc R t h).clk + 1) % 9 = 6
      rw [ah.clk]; omega
    have hco : co R (t + 1) h = TriangleKKMSRule.slot6 (w.G.degree (R.pos (t + 1) h))
        (ag R (t + 1) h) (al R (t + 1) h) := by simp [co, core, hc]
    unfold TriangleKKMSRule.slot6 at hco
    rw [ite_eq_left awh, hp] at hco
    have hen : (ag R (t + 1) h).2.entry = e := by
      show (rc R (t + 1) h).entry = e
      rw [h1]
    obtain ⟨e', g1, g2, -⟩ := step_go R (by rw [h1]; show (rc R t h).role ≠ 3; exact r3 h W.nh) hco
      (u := R.pos T h) (by rw [hen, p1]; exact l1)
    exact ⟨_, e', g1, g2⟩
  obtain ⟨g, e', h2, p2⟩ := h2
  -- slot 6 for the others
  have c6 : ∀ i, i ∉ Fz → i ≠ h → co R (t + 1) i =
      match best6 (al R (t + 1) i) with
      | none => (tick (rc R (t + 1) i), 0)
      | some b => (receive (w.G.degree (R.pos (t + 1) i)) (tick (rc R (t + 1) i)) b.2.tl b.2.tb
          b.2.tf b.2.tp b.2.entry, 0) := by
    intro i hi hh
    have hho := ho1 i hi hh
    have hc : (ag R (t + 1) i).2.clk % 9 = 6 := by
      show (rc R (t + 1) i).clk % 9 = 6
      rw [(o1 i hi hh).1]
      show ((rc R t i).clk + 1) % 9 = 6
      rw [(W.ac i hi).clk]; omega
    have hco : co R (t + 1) i = TriangleKKMSRule.slot6 (w.G.degree (R.pos (t + 1) i))
        (ag R (t + 1) i) (al R (t + 1) i) := by simp [co, core, hc]
    rw [hco]
    unfold TriangleKKMSRule.slot6
    rw [ite_eq_right (fun hc => hh (aw1 i hc)), ite_eq_left ((home_ag R).mpr hho)]
    rfl
  have r3' : ∀ i, i ∉ Fz → i ≠ h → (rc R (t + 1) i).role ≠ 3 := fun i hi hh => by
    have := (ho1 i hi hh).1
    unfold Se at this
    omega
  have o2 : ∀ i, i ∉ Fz → i ≠ h → i ≠ j → rc R (t + 1 + 1) i = tick (tick (rc R t i)) ∧
      R.pos (t + 1 + 1) i = R.pos T i := by
    intro i hi hh hij
    have hb : best6 (al R (t + 1) i) = none := by
      cases hb : best6 (al R (t + 1) i) with
      | none => rfl
      | some b =>
        have hm := List.mem_filter.mp (pick_mem hb)
        obtain ⟨a, ha, rfl⟩ := (mem_al R).mp hm.1
        have hm2 := hm.2
        rw [Bool.and_eq_true] at hm2
        have := aw1 a hm2.1
        subst this
        rw [p1, (o1 i hi hh).2] at ha
        exact absurd (W.inj ha).symm hij
    have := c6 i hi hh
    rw [hb] at this
    obtain ⟨g1, g2⟩ := step_stay R (r3' i hi hh) this
    exact ⟨by rw [g1, (o1 i hi hh).1], g2.trans (o1 i hi hh).2⟩
  have j2 : rc R (t + 1 + 1) j = { tick (tick (rc R t j)) with
      head := true, pass := 3
      cur := nextKid (w.G.degree (R.pos T j)) (rc R T j).kids (if fw = true then 0 else e) } ∧
      R.pos (t + 1 + 1) j = R.pos T j := by
    have hb : best6 (al R (t + 1) j) = some (ag R (t + 1) h) := by
      have hin : ag R (t + 1) h ∈ (al R (t + 1) j).filter fun a => awayS a && a.2.tk := by
        refine List.mem_filter.mpr ⟨(mem_al R).mpr ⟨h, by rw [p1, (o1 j hj hjh).2], rfl⟩, ?_⟩
        rw [Bool.and_eq_true]
        refine ⟨awh, ?_⟩
        show (rc R (t + 1) h).tk = true
        rw [h1]
        rfl
      cases hb : best6 (al R (t + 1) j) with
      | none =>
        rw [pick_none hb] at hin
        simp at hin
      | some b =>
        have hm := List.mem_filter.mp (pick_mem hb)
        obtain ⟨a, ha, rfl⟩ := (mem_al R).mp hm.1
        have hm2 := hm.2
        rw [Bool.and_eq_true] at hm2
        rw [aw1 a hm2.1]
    have hc := c6 j hj hjh
    rw [hb] at hc
    obtain ⟨g1, g2⟩ := step_stay R (r3' j hj hjh) hc
    refine ⟨?_, g2.trans (o1 j hj hjh).2⟩
    rw [g1, (o1 j hj hjh).2, (o1 j hj hjh).1]
    have aj := W.ac j hj
    have q1 : (ag R (t + 1) h).2.tl = L := by
      show (rc R (t + 1) h).tl = L
      rw [h1]; exact ah.gl
    have q2 : (ag R (t + 1) h).2.tb = B := by
      show (rc R (t + 1) h).tb = B
      rw [h1]; exact ah.gb
    have q3 : (ag R (t + 1) h).2.tf = fw := by
      show (rc R (t + 1) h).tf = fw
      rw [h1]; rfl
    have q4 : (ag R (t + 1) h).2.tp = 3 := by
      show (rc R (t + 1) h).tp = 3
      rw [h1]; exact W.ps
    have q5 : (ag R (t + 1) h).2.entry = e := by
      show (rc R (t + 1) h).entry = e
      rw [h1]
    rw [q1, q2, q3, q4, q5, ← W.kids j]
    have s1 : (tick (tick (rc R t j))).gl = L := aj.gl
    have s2 : (tick (tick (rc R t j))).gb = B := aj.gb
    unfold receive
    rw [ite_eq_right (by rw [s1, s2]; simp [glt]), ite_eq_left ⟨s1, s2⟩, ite_eq_right (by omega)]
    rfl
  have f2 : ∀ i ∈ Fz, rc R (t + 1 + 1) i = rc R t i ∧ R.pos (t + 1 + 1) i = R.pos T i :=
    fun i hi => by
      obtain ⟨a, b⟩ := step_frozen R (t := t + 1) (i := i) (by rw [(f1 i hi).1]; exact (W.fz i hi).1)
      exact ⟨a.trans (f1 i hi).1, b.trans (f1 i hi).2⟩
  -- slot 7
  have f3 : ∀ i ∈ Fz, rc R (t + 1 + 1 + 1) i = rc R t i ∧ R.pos (t + 1 + 1 + 1) i = R.pos T i :=
    fun i hi => by
      obtain ⟨a, b⟩ := step_frozen R (t := t + 1 + 1) (i := i)
        (by rw [(f2 i hi).1]; exact (W.fz i hi).1)
      exact ⟨a.trans (f2 i hi).1, b.trans (f2 i hi).2⟩
  have s7 : ∀ i, (rc R (t + 1 + 1) i).role = 2 → (rc R (t + 1 + 1) i).clk = t + 1 + 1 →
      R.pos (t + 1 + 1) i = R.pos T i →
      rc R (t + 1 + 1 + 1) i = settle78 (ag R (t + 1 + 1) i) (al R (t + 1 + 1) i) ∧
      R.pos (t + 1 + 1 + 1) i = R.pos T i := fun i a b c => by
    obtain ⟨g1, g2⟩ := step_stay R (by rw [a]; omega) (co78 R a b (Or.inl (by omega)))
    exact ⟨g1, g2.trans c⟩
  -- the settlers other than the old holder
  have o3 : ∀ i, i ∉ Fz → i ≠ h → R.pos (t + 1 + 1 + 1) i = R.pos T i ∧
      Ac (t + 1 + 1 + 1) L B (w.G.degree (R.pos T i)) (rc R (t + 1 + 1 + 1) i) ∧
      (rc R (t + 1 + 1 + 1) i).par = (rc R T i).par ∧
      (rc R (t + 1 + 1 + 1) i).kids = (rc R T i).kids ∧
      ((rc R (t + 1 + 1 + 1) i).head = true ↔ i = j) ∧
      (i = j → (rc R (t + 1 + 1 + 1) i).pass = 3 ∧ (rc R (t + 1 + 1 + 1) i).cur =
        nextKid (w.G.degree (R.pos T j)) (rc R T j).kids (if fw = true then 0 else e)) := by
    intro i hi hh
    have a := W.ac i hi
    have hck : (rc R t i).clk + 1 + 1 = t + 1 + 1 := by rw [a.clk]
    have hck' : (rc R t i).clk + 1 + 1 + 1 = t + 1 + 1 + 1 := by rw [a.clk]
    by_cases hij : i = j
    · subst hij
      obtain ⟨g1, g2⟩ := s7 i (by rw [j2.1]; exact a.role) (by rw [j2.1]; exact hck) j2.2
      rw [settle78_eq (by show (rc R (t + 1 + 1) i).frz = false; rw [j2.1]; exact a.frz)] at g1
      simp only [ag, j2.1] at g1
      rw [g1]
      exact ⟨g2, ⟨a.role, hck', a.tk, rfl, a.frz, a.dn, a.xp, a.gl, a.gb, a.hlp⟩, W.par i, W.kids i,
        by simp [tick], fun _ => ⟨rfl, rfl⟩⟩
    · obtain ⟨q1, q2⟩ := o2 i hi hh hij
      obtain ⟨g1, g2⟩ := s7 i (by rw [q1]; exact a.role) (by rw [q1]; exact hck) q2
      rw [settle78_eq (by show (rc R (t + 1 + 1) i).frz = false; rw [q1]; exact a.frz)] at g1
      simp only [ag, q1] at g1
      rw [g1]
      exact ⟨g2, ⟨a.role, hck', a.tk, rfl, a.frz, a.dn, a.xp, a.gl, a.gb, a.hlp⟩, W.par i, W.kids i,
        ⟨fun hc => absurd ((W.hd i hi).mp hc) hh, fun hc => absurd hc hij⟩, fun hc => absurd hc hij⟩
  -- the old holder
  rw [h1] at h2
  have hck : (rc R t h).clk + 1 + 1 = t + 1 + 1 := by rw [ah.clk]
  have hck' : (rc R t h).clk + 1 + 1 + 1 = t + 1 + 1 + 1 := by rw [ah.clk]
  obtain ⟨g1, g2⟩ := s7 h (by rw [h2]; exact ah.role) (by rw [h2]; exact hck) p2
  have hfz : (ag R (t + 1 + 1) h).2.frz = !fw := by
    show (rc R (t + 1 + 1) h).frz = !fw
    rw [h2]
    show ((rc R t h).frz || ((rc R t h).pass == 3 && !fw)) = !fw
    rw [ah.frz, W.ps]
    simp
  refine ⟨e, l1, ?_⟩
  cases fw with
  | true =>
    rw [settle78_eq hfz] at g1
    simp only [ag, h2] at g1
    simp only [↓reduceIte] at o3 ⊢
    have key : ∀ i, i ∉ Fz → R.pos (t + 1 + 1 + 1) i = R.pos T i ∧
        Ac (t + 1 + 1 + 1) L B (w.G.degree (R.pos T i)) (rc R (t + 1 + 1 + 1) i) ∧
        (rc R (t + 1 + 1 + 1) i).par = (rc R T i).par ∧
        (rc R (t + 1 + 1 + 1) i).kids = (rc R T i).kids ∧
        ((rc R (t + 1 + 1 + 1) i).head = true ↔ i = j) := by
      intro i hi
      by_cases hh : i = h
      · subst hh
        rw [g1]
        exact ⟨g2, ⟨ah.role, hck', rfl, rfl, by simp [take, tick, ah.frz], ah.dn, ah.xp, ah.gl,
          ah.gb, ah.hlp⟩, W.par i, W.kids i, by simp [tick, hjh.symm]⟩
      · obtain ⟨a, b, c, d, f, -⟩ := o3 i hi hh
        exact ⟨a, b, c, d, f⟩
    refine ⟨W.inj, fun i => ?_, fun i => ?_, fun i => ?_, fun i hi => ?_, fun i hi => (key i hi).2.1,
      fun i hi => (key i hi).2.2.2.2, hj, ((o3 j hj hjh).2.2.2.2.2 rfl).1,
      ((o3 j hj hjh).2.2.2.2.2 rfl).2⟩
    · by_cases hi : i ∈ Fz
      · exact (f3 i hi).2
      · exact (key i hi).1
    · by_cases hi : i ∈ Fz
      · rw [(f3 i hi).1]; exact W.par i
      · exact (key i hi).2.2.1
    · by_cases hi : i ∈ Fz
      · rw [(f3 i hi).1]; exact W.kids i
      · exact (key i hi).2.2.2.1
    · rw [(f3 i hi).1]; exact W.fz i hi
  | false =>
    unfold settle78 at g1
    rw [ite_eq_left (by rw [hfz]; rfl)] at g1
    simp only [ag, h2] at g1
    simp only [Bool.false_eq_true, ↓reduceIte] at o3 ⊢
    have hF : ∀ i ∈ insert h Fz, R.pos (t + 1 + 1 + 1) i = R.pos T i ∧
        (rc R (t + 1 + 1 + 1) i).par = (rc R T i).par ∧
        (rc R (t + 1 + 1 + 1) i).kids = (rc R T i).kids ∧
        (rc R (t + 1 + 1 + 1) i).role = 3 ∧ (rc R (t + 1 + 1 + 1) i).xp = 0 ∧
        (rc R (t + 1 + 1 + 1) i).dn = false := by
      intro i hi
      by_cases hh : i = h
      · subst hh
        rw [g1]
        exact ⟨g2, W.par i, W.kids i, rfl, ah.xp, ah.dn⟩
      · have hi : i ∈ Fz := (Finset.mem_insert.mp hi).resolve_left hh
        rw [(f3 i hi).1]
        exact ⟨(f3 i hi).2, W.par i, W.kids i, W.fz i hi⟩
    have key : ∀ i, i ∉ insert h Fz → _ := fun i hi =>
      o3 i (fun hc => hi (Finset.mem_insert_of_mem hc)) (fun hc => hi (hc ▸ Finset.mem_insert_self _ _))
    refine ⟨W.inj, fun i => ?_, fun i => ?_, fun i => ?_, fun i hi => (hF i hi).2.2.2,
      fun i hi => (key i hi).2.1, fun i hi => (key i hi).2.2.2.2.1, by simp [hjh, hj],
      ((o3 j hj hjh).2.2.2.2.2 rfl).1, ((o3 j hj hjh).2.2.2.2.2 rfl).2⟩
    · by_cases hi : i ∈ insert h Fz
      · exact (hF i hi).1
      · exact (key i hi).1
    · by_cases hi : i ∈ insert h Fz
      · exact (hF i hi).2.1
      · exact (key i hi).2.2.1
    · by_cases hi : i ∈ insert h Fz
      · exact (hF i hi).2.2.1
      · exact (key i hi).2.2.2.1

/-! ## Units of the walk -/

/-- The next move of the token in pass 3. -/
theorem Wk.tgt {R : PhaseRun tkRule w k} {T t L B cu : ℕ} {h : Fin k} {Fz : Finset (Fin k)}
    (W : Wk R T t L B h Fz cu) :
    TriangleKKMSRule.tgt (rc R t h) = if cu ≠ 0 then some (cu, true)
      else some ((rc R T h).par, false) := by
  have h1 := W.ps
  unfold TriangleKKMSRule.tgt tport
  rw [h1, W.cu, W.par]
  simp

/-- The token has a next port. -/
theorem Wk.tgt_ne {R : PhaseRun tkRule w k} {T t L B cu : ℕ} {h : Fin k} {Fz : Finset (Fin k)}
    (W : Wk R T t L B h Fz cu) (hne : cu ≠ 0 ∨ (rc R T h).par ≠ 0) :
    ∃ x fw, TriangleKKMSRule.tgt (rc R t h) = some (x, fw) ∧ x ≠ 0 := by
  rw [W.tgt]
  by_cases hc : cu ≠ 0
  · exact ⟨cu, true, ite_eq_left hc, hc⟩
  · exact ⟨_, false, ite_eq_right hc, hne.resolve_left hc⟩

/-- Slots 1 to 4 of a unit. -/
theorem Wk.probe {R : PhaseRun tkRule w k} {T L B cu : ℕ} {h : Fin k} {Fz : Finset (Fin k)}
    {U : ℕ} (W : Wk R T (9 * U + 1) L B h Fz cu) : Wk R T (9 * U + 5) L B h Fz cu :=
  ((W.slot12 (by omega)).slot3 (by omega)).slot4 (by omega)

/-- **A unit without the schedule bit** changes nothing. -/
theorem Wk.quiet {R : PhaseRun tkRule w k} {T L B cu : ℕ} {h : Fin k} {Fz : Finset (Fin k)}
    {U : ℕ} (W : Wk R T (9 * U + 1) L B h Fz cu) (hne : cu ≠ 0 ∨ (rc R T h).par ≠ 0)
    (hg : goes (R.lab h) U = false) : Wk R T (9 * (U + 1) + 1) L B h Fz cu := by
  have W5 := W.probe
  obtain ⟨x, fw, hx, hx0⟩ := W5.tgt_ne hne
  have W6 := W5.slot5q (by omega) hx hx0 (by rw [show (9 * U + 5) / 9 = U by omega]; exact hg)
  have W9 := ((W6.slot6 (by omega)).slot78 (by omega)).slot78 (by omega)
  obtain ⟨x, fw, hx, hx0⟩ := W9.tgt_ne hne
  exact W9.slot0 (by omega) hx hx0

/-- **The token waits** for its schedule bit. -/
theorem Wk.wait {R : PhaseRun tkRule w k} {T L B cu : ℕ} {h : Fin k} {Fz : Finset (Fin k)}
    {U : ℕ} (W : Wk R T (9 * U + 1) L B h Fz cu) (hne : cu ≠ 0 ∨ (rc R T h).par ≠ 0) :
    ∃ V, U ≤ V ∧ V ≤ U + 4 * U.size + 46 ∧ goes (R.lab h) V = true ∧
      Wk R T (9 * V + 1) L B h Fz cu := by
  obtain ⟨V, h1, h2, h3⟩ := goes_soon (R.lab h) U
  have hex : ∃ d, goes (R.lab h) (U + d) = true := ⟨V - U, by rw [Nat.add_sub_cancel' h1]; exact h3⟩
  have hmin : Nat.find hex ≤ V - U := Nat.find_min' hex (by rw [Nat.add_sub_cancel' h1]; exact h3)
  refine ⟨U + Nat.find hex, by omega, by omega, Nat.find_spec hex, ?_⟩
  have : ∀ d ≤ Nat.find hex, Wk R T (9 * (U + d) + 1) L B h Fz cu := by
    intro d
    induction d with
    | zero => exact fun _ => W
    | succ d ih =>
      intro hd
      exact (ih (by omega)).quiet hne (by simpa using Nat.find_min hex (show d < _ by omega))
  exact this _ le_rfl

/-! ## The tree of the finished group -/

/-- `j` is the child of `i` behind the port with code `p`, as the ports of round `T` say. -/
def Kd (R : PhaseRun tkRule w k) (T : ℕ) (i : Fin k) (p : ℕ) (j : Fin k) : Prop :=
  ∃ q : Fin w.D, q.val + 1 = p ∧ q.val < w.G.degree (R.pos T i) ∧
    R.pos T j = w.G.nbr (R.pos T i) q ∧ (rc R T j).par = (w.G.rev (R.pos T i) q).val + 1

/-- Reading the stored parent port. -/
theorem parOf_some {D : ℕ} {l : TMem 1 D} {q : Fin D} :
    parOf D l = some q ↔ (dec l.reg).par = q.val + 1 := by
  unfold parOf
  split
  · rename_i h1
    rw [Option.some.injEq, Fin.ext_iff]
    simp only []
    omega
  · rename_i h1
    refine ⟨fun hc => by simp at hc, fun hc => absurd ⟨by omega, by have := q.isLt; omega⟩ h1⟩

/-- Only one port of a node leads to a given node. -/
theorem Lead.port {u v : Fin w.n} {p p' : ℕ} (h : Lead w v p u) (h' : Lead w v p' u) : p = p' := by
  obtain ⟨-, a, q, hq, e⟩ := h
  obtain ⟨-, a', q', hq', e'⟩ := h'
  by_contra hne
  exact w.G.nbr_inj v q q' (by omega) (by omega) (fun hc => hne (by rw [← hq, ← hq', hc]))
    (e.trans e'.symm)

/-- A child is behind its port, and its parent port leads back. -/
theorem Kd.lead {R : PhaseRun tkRule w k} {T : ℕ} {i j : Fin k} {p : ℕ} (hK : Kd R T i p j) :
    Lead w (R.pos T i) p (R.pos T j) ∧ Lead w (R.pos T j) (rc R T j).par (R.pos T i) := by
  obtain ⟨q, rfl, hq, hj, hp⟩ := hK
  refine ⟨⟨by omega, by omega, q, rfl, hj.symm⟩, by omega, ?_, w.G.rev (R.pos T i) q, hp.symm, ?_⟩
  · rw [hp, hj]; exact w.G.rev_valid _ _ hq
  · rw [hj]; exact w.G.rev_spec _ _ hq

/-- **The ports of a finished group are a rooted tree.** -/
theorem Ready.tre {R : PhaseRun tkRule w k} {U : ℕ} {i₀ : Fin k} (hR : Ready R U i₀) :
    ∃ dep, Tre (Kd R (rest U)) w.D dep i₀ := by
  obtain ⟨dep, hdep⟩ := hR.tree
  have hinj := hR.bij.1
  have hpar : ∀ {i p j}, Kd R (rest U) i p j → ∃ r, parOf w.D (R.lt (rest U) j) = some r := by
    rintro i p j ⟨q, -, -, -, hp⟩
    exact ⟨_, parOf_some.mpr hp⟩
  refine ⟨dep, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i i' p p' j h1 h2
    have e := hinj (h1.lead.2.unique h2.lead.2)
    subst e
    exact ⟨rfl, Lead.port h1.lead.1 h2.lead.1⟩
  · intro i p j j' h1 h2
    exact hinj (h1.lead.1.unique h2.lead.1)
  · intro i p j h1
    exact ⟨h1.lead.1.1, h1.lead.1.2.1.trans (w.G.degree_le _)⟩
  · intro i p j h1
    obtain ⟨r, hr⟩ := hpar h1
    obtain ⟨-, i', hi', hd⟩ := (hdep j).2 r hr
    obtain ⟨-, -, r', hr', e⟩ := h1.lead.2
    have : r' = r := Fin.ext (by
      have := parOf_some.mp hr
      change (rc R (rest U) j).par = _ at this
      omega)
    subst this
    rw [← hinj (hi'.trans e)]
    exact hd
  · intro j hj
    cases hp : parOf w.D (R.lt (rest U) j) with
    | none => exact absurd ((hR.root j).mp hp) hj
    | some r =>
      obtain ⟨hr, i, hi, -⟩ := (hdep j).2 r hp
      have hv := w.G.rev_valid _ _ hr
      have hs := w.G.rev_spec _ _ hr
      rw [← hi] at hv hs
      refine ⟨i, _, w.G.rev (R.pos (rest U) j) r, rfl, hv, hs.symm, ?_⟩
      have h1 : (rc R (rest U) j).par = r.val + 1 := parOf_some.mp hp
      rw [h1]
      have hv' := w.G.rev_valid _ _ hv
      have hs' := w.G.rev_spec _ _ hv
      rw [hs] at hv' hs'
      by_contra hne
      exact w.G.nbr_inj _ _ _ hr hv' (fun hc => hne (by rw [← hc])) (hi.symm.trans hs'.symm)
  · intro i p h1
    obtain ⟨r, hr⟩ := hpar h1
    rw [(hR.root i₀).mpr rfl] at hr
    simp at hr
  · exact (hdep i₀).1.mp ((hR.root i₀).mpr rfl)

/-- The child bits are the children. -/
theorem Ready.bit {R : PhaseRun tkRule w k} {U : ℕ} {i₀ : Fin k} (hR : Ready R U i₀) {i : Fin k}
    {p : ℕ} (h0 : p ≠ 0) (hp : p ≤ w.G.degree (R.pos (rest U) i)) :
    (rc R (rest U) i).kids.testBit (p - 1) = true ↔ ∃ j, Kd R (rest U) i p j := by
  have hD := w.G.degree_le (R.pos (rest U) i)
  have h1 := hR.kids i ⟨p - 1, by omega⟩
  have h2 : (⟨p - 1, by omega⟩ : Fin w.D) ∈ kidsOf w.D (R.lt (rest U) i) ↔
      (rc R (rest U) i).kids.testBit (p - 1) = true := by
    simp [kidsOf, rc]
  rw [← h2, h1]
  constructor
  · rintro ⟨a, j, b, c⟩
    exact ⟨j, _, by simp only []; omega, a, b, parOf_some.mp c⟩
  · rintro ⟨j, q, hq, a, b, c⟩
    subst hq
    exact ⟨a, j, b, parOf_some.mpr c⟩

/-- The cursor after `nextKid`, read on the tree. -/
theorem Ready.next {R : PhaseRun tkRule w k} {U : ℕ} {i₀ : Fin k} (hR : Ready R U i₀) (i : Fin k)
    (q : ℕ) :
    0 < curs w.D (nextKid (w.G.degree (R.pos (rest U) i)) (rc R (rest U) i).kids q) ∧
    (∀ p l, Kd R (rest U) i p l →
      (p < curs w.D (nextKid (w.G.degree (R.pos (rest U) i)) (rc R (rest U) i).kids q) ↔ p ≤ q)) ∧
    (nextKid (w.G.degree (R.pos (rest U) i)) (rc R (rest U) i).kids q ≠ 0 →
      ∃ j, Kd R (rest U) i
        (nextKid (w.G.degree (R.pos (rest U) i)) (rc R (rest U) i).kids q) j) := by
  obtain ⟨a, b, c⟩ := nextKid_spec (kids := (rc R (rest U) i).kids) (q := q)
    (w.G.degree_le (R.pos (rest U) i))
  refine ⟨a, fun p l hl => ?_, fun h0 => (Ready.bit hR h0 (c h0).1).mp (c h0).2⟩
  have h1 := hl.lead.1
  exact b p h1.1 h1.2.1 ((Ready.bit hR h1.1 h1.2.1).mpr ⟨l, hl⟩)

/-! ## The walk -/

/-- The state of the walk at the rest round of `V`, with the cursors. -/
def At (R : PhaseRun tkRule w k) (U : ℕ) (i₀ : Fin k) (L B V : ℕ) (h : Fin k)
    (Fz : Finset (Fin k)) : Prop :=
  ∃ cu c, Wk R (rest U) (9 * V + 1) L B h Fz cu ∧ Gh (Kd R (rest U)) h Fz c ∧
    c h = curs w.D cu ∧ (cu ≠ 0 → ∃ j, Kd R (rest U) h cu j) ∧ (cu ≠ 0 ∨ h ≠ i₀)

/-- The end of the walk at the rest round of `V`. -/
def Ended (R : PhaseRun tkRule w k) (U : ℕ) (i₀ : Fin k) (V : ℕ) : Prop :=
  (rc R (9 * V) i₀).role = 2 ∧ (∀ i, (rc R (9 * V + 1) i).role = 3) ∧
    (∀ i, R.pos (9 * V + 1) i = R.pos (rest U) i ∧
      (rc R (9 * V + 1) i).par = (rc R (rest U) i).par ∧
      (rc R (9 * V + 1) i).kids = (rc R (rest U) i).kids) ∧
    ∀ i, (rc R (9 * V + 1) i).dn = true ↔ i = i₀

/-- **One move of the token**: `2 |Fz| + depth` grows by one, or the walk ends. -/
theorem At.move {R : PhaseRun tkRule w k} {L B : ℕ} {h : Fin k} {Fz : Finset (Fin k)}
    {U : ℕ} {i₀ : Fin k} (h0 : Start R) (hR : Ready R U i₀) {dep : Fin k → ℕ}
    (Tr : Tre (Kd R (rest U)) w.D dep i₀) {V : ℕ} (A : At R U i₀ L B V h Fz) :
    ∃ V', V < V' ∧ V' ≤ V + 4 * V.size + 47 ∧ (Ended R U i₀ V' ∨
      ∃ h' Fz', At R U i₀ L B V' h' Fz' ∧ 2 * Fz'.card + dep h' = 2 * Fz.card + dep h + 1) := by
  obtain ⟨cu, c, W, G, hc, hkid, hne⟩ := A
  have hparne : ∀ j, j ≠ i₀ → (rc R (rest U) j).par ≠ 0 := fun j hj => by
    obtain ⟨i, p, hK⟩ := Tr.ex j hj
    exact hK.lead.2.1
  obtain ⟨V', v1, v2, hg, W1⟩ := W.wait (hne.imp_right (hparne h))
  refine ⟨V' + 1, by omega, by omega, ?_⟩
  have W5 := W1.probe
  have hg' : goes (R.lab h) ((9 * V' + 5) / 9) = true := by
    rw [show (9 * V' + 5) / 9 = V' by omega]; exact hg
  have ht := W5.tgt
  by_cases hcu : cu = 0
  · -- back to the parent
    subst hcu
    simp only [ne_eq, not_true_eq_false, ↓reduceIte] at ht
    obtain ⟨a, p, hK⟩ := Tr.ex h (hne.resolve_left (fun hh => hh rfl))
    obtain ⟨n0, n1, n2⟩ := Ready.next hR a p
    have hD : w.D < c h := by rw [hc]; simp [curs]
    obtain ⟨haF, hah, G'⟩ := G.bwd Tr hK hD n1
    obtain ⟨e, he, W8⟩ := W5.move (by omega) ht hg' hK.lead.2 haF hah
    obtain rfl := Lead.port he hK.lead.1
    simp only [Bool.false_eq_true, ↓reduceIte] at W8
    have W9 := W8.slot78 (by omega)
    by_cases hend : nextKid (w.G.degree (R.pos (rest U) a)) (rc R (rest U) a).kids e = 0 ∧ a = i₀
    · obtain ⟨z, rfl⟩ := hend
      rw [z] at W9 G'
      left
      have hp0 : (rc R (rest U) a).par = 0 := by
        by_contra hp
        have hb := ((inv_rest R h0 hR.pre).bd a (hR.se a)).par
        have hD := w.G.degree_le (R.pos (rest U) a)
        have := (hR.root a).mpr rfl
        rw [(parOf_some (q := ⟨(rc R (rest U) a).par - 1, by omega⟩)).mpr
          (show (rc R (rest U) a).par = _ by simp only []; omega)] at this
        simp at this
      have ht9 := W9.tgt
      rw [hp0] at ht9
      refine W9.fin (by omega) (by simpa using ht9) fun i hi => ?_
      have : ∀ i, i = a ∨ i ∈ insert h Fz := by
        refine Tr.ind (Or.inl rfl) fun i p j hj hi => Or.inr ((G'.c1 hj).mpr ?_)
        rcases hi with rfl | hi
        · right
          rw [Function.update_self]
          have := (Tr.le hj).2
          simp only [curs, ↓reduceIte]
          omega
        · exact Or.inl hi
      exact (this i).resolve_left hi
    · right
      have hne' : nextKid (w.G.degree (R.pos (rest U) a)) (rc R (rest U) a).kids e ≠ 0 ∨ a ≠ i₀ := by
        by_contra hh
        rw [not_or, not_not, not_not] at hh
        exact hend hh
      obtain ⟨x, fw, hx, hx0⟩ := W9.tgt_ne (hne'.imp_right (hparne a))
      refine ⟨a, insert h Fz, ⟨_, _, W9.slot0 (by omega) hx hx0, G', Function.update_self _ _ _, n2,
        hne'⟩, ?_⟩
      rw [Finset.card_insert_of_notMem G.nh, Tr.ds hK]
      omega
  · -- on to the next child
    simp only [ne_eq, hcu, not_false_eq_true, ↓reduceIte] at ht
    obtain ⟨j, hK⟩ := hkid hcu
    obtain ⟨n0, n1, n2⟩ := Ready.next hR j 0
    have hch : c h = cu := by rw [hc]; simp [curs, hcu]
    obtain ⟨hjF, G'⟩ := G.fwd Tr (by rw [hch]; exact hK) (c' := curs w.D (nextKid
      (w.G.degree (R.pos (rest U) j)) (rc R (rest U) j).kids 0)) fun p l hl hlt => by
        have := (n1 p l hl).mp hlt
        have := (Tr.le hl).1
        omega
    have hjh : j ≠ h := by rintro rfl; have := Tr.ds hK; omega
    have hj0 : j ≠ i₀ := by rintro rfl; exact Tr.rt hK
    obtain ⟨e, -, W8⟩ := W5.move (by omega) ht hg' hK.lead.1 hjF hjh
    simp only [↓reduceIte] at W8
    have W9 := W8.slot78 (by omega)
    obtain ⟨x, fw, hx, hx0⟩ := W9.tgt_ne (Or.inr (hparne j hj0))
    right
    refine ⟨j, Fz, ⟨_, _, W9.slot0 (by omega) hx hx0, G', Function.update_self _ _ _, n2,
      Or.inr hj0⟩, ?_⟩
    rw [Tr.ds hK]
    omega

/-- **The whole walk** with a bound `K` for the units of one move. -/
theorem At.walk {R : PhaseRun tkRule w k} {L B : ℕ} {U : ℕ} {i₀ : Fin k} (h0 : Start R)
    (hR : Ready R U i₀) {dep : Fin k → ℕ} (Tr : Tre (Kd R (rest U)) w.D dep i₀) {K : ℕ}
    (hK : ∀ V ≤ U + 3 * k * K, 4 * V.size + 47 ≤ K) :
    ∀ (f V : ℕ) (h : Fin k) (Fz : Finset (Fin k)), At R U i₀ L B V h Fz →
      3 * k ≤ 2 * Fz.card + dep h + f → U ≤ V → V ≤ U + (2 * Fz.card + dep h) * K →
      ∃ V', U ≤ V' ∧ V' ≤ U + (3 * k + 1) * K ∧ Ended R U i₀ V' := by
  have hmu : ∀ (h : Fin k) (Fz : Finset (Fin k)), 2 * Fz.card + dep h < 3 * k := fun h Fz => by
    have h1 := Finset.card_le_univ Fz
    rw [Fintype.card_fin] at h1
    have := Tr.dep_lt h
    omega
  intro f
  induction f with
  | zero =>
    intro V h Fz _ h1 _ _
    have := hmu h Fz
    omega
  | succ f ih =>
    intro V h Fz A h1 h2 h3
    have hm := hmu h Fz
    have h4 : (2 * Fz.card + dep h) * K ≤ 3 * k * K := Nat.mul_le_mul_right _ hm.le
    have h5 := hK V (by omega)
    obtain ⟨V', v1, v2, hE | ⟨h', Fz', A', hmu'⟩⟩ := A.move h0 hR Tr
    · refine ⟨V', by omega, ?_, hE⟩
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · refine ih V' h' Fz' A' (by omega) (by omega) ?_
      rw [hmu', Nat.add_mul, Nat.one_mul]
      omega

/-- The units of one move are `O(log (n + U))` during the whole walk. -/
theorem unit_bound {n U : ℕ} (_hn : 1 ≤ n) :
    ∀ V ≤ U + 3 * n * (128 * (Nat.log2 (n + U) + 1)),
      4 * V.size + 47 ≤ 128 * (Nat.log2 (n + U) + 1) := by
  intro V hV
  generalize hl : Nat.log2 (n + U) = l at *
  have h1 : n + U < 2 ^ (l + 1) := hl ▸ Nat.lt_log2_self
  have h2 : l + 1 < 2 ^ (l + 1) := Nat.lt_two_pow_self
  have h3 : V < 2 ^ (2 * l + 11) := by
    have e : 2 ^ (2 * l + 11) = 512 * (2 ^ (l + 1) * 2 ^ (l + 1)) := by
      rw [← pow_add, show (512 : ℕ) = 2 ^ 9 by norm_num, ← pow_add]
      congr 1
      omega
    rw [e]
    have h4 : (n + U) * (l + 1) < 2 ^ (l + 1) * 2 ^ (l + 1) := Nat.mul_lt_mul'' h1 h2
    have h5 : U ≤ U * (l + 1) := Nat.le_mul_of_pos_right _ (by omega)
    nlinarith
  have := Nat.size_le.mpr h3
  omega

theorem freeze_walk : ∃ C : ℕ, ∀ (w : GraphAgentInstance) (k : ℕ) (R : PhaseRun tkRule w k),
    Start R → 2 ≤ w.n → ∀ (U : ℕ) (i₀ : Fin k), Ready R U i₀ →
    ∃ s, rest U ≤ s ∧ s ≤ rest U + C * (w.n * Nat.log2 (w.n + U)) + C ∧
      (∀ i, (rc R s i).role = 3) ∧
      (∀ i, R.pos s i = R.pos (rest U) i ∧ (rc R s i).par = (rc R (rest U) i).par ∧
        (rc R s i).kids = (rc R (rest U) i).kids) ∧
      (∀ t < s, ∀ i, (rc R t i).dn = false) ∧ ∀ i, (rc R s i).dn = true ↔ i = i₀ := by
  refine ⟨9216, fun w k R h0 _hn U i₀ hR => ?_⟩
  have hI := inv_rest R h0 hR.pre
  obtain ⟨dep, Tr⟩ := Ready.tre hR
  have hk := R.hkn
  obtain ⟨-, n1, n2⟩ := Ready.next hR i₀ 0
  rw [← hR.cur] at n1 n2
  -- the root has a child
  have hcur : (rc R (rest U) i₀).cur ≠ 0 := by
    intro hz
    have hno : ∀ p j, ¬ Kd R (rest U) i₀ p j := fun p j hj => by
      have h1 := (n1 p j hj).mp (by
        rw [hz]
        have := (Tr.le hj).2
        simp only [curs, ↓reduceIte]
        omega)
      have := (Tr.le hj).1
      omega
    have hall : ∀ j, j = i₀ := Tr.ind rfl fun i p j hj hi => absurd (hi ▸ hj) (hno p j)
    have e1 := hall ⟨0, by omega⟩
    have e2 := hall ⟨1, by omega⟩
    have := congrArg Fin.val (e1.trans e2.symm)
    simp at this
  -- the start of the walk
  have A : At R U i₀ (rc R (rest U) i₀).gl (rc R (rest U) i₀).gb U i₀ ∅ := by
    refine ⟨_, fun i => if i = i₀ then curs w.D (rc R (rest U) i₀).cur else 0,
      ⟨hR.bij.1, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun i hi => by simp at hi,
        fun i _ => ?_, fun i _ => ?_, by simp, hR.pass, rfl⟩, ⟨by simp, ?_, ?_, ?_⟩, ite_eq_left rfl, n2,
      Or.inl hcur⟩
    · obtain ⟨a, b, c, d, e, f⟩ := hI.rest.calm i
      have hg := hR.one i
      unfold gp at hg
      have hg := toLex.injective hg
      rw [Prod.mk.injEq] at hg
      exact ⟨hR.se i, a, b, c, d, e, f, hg.1, hg.2, (hI.bd i (hR.se i)).hlp⟩
    · rw [← hR.head i]
      exact ⟨fun hh => ⟨hR.se i, hh⟩, fun hh => hh.2⟩
    · intro i p j hj
      by_cases hi : i = i₀
      · subst hi
        have h1 := n1 p j hj
        have := (Tr.le hj).1
        simp only [Finset.notMem_empty, ↓reduceIte, false_or, false_iff]
        omega
      · simp [hi]
    · intro i p j hj _ hpos
      by_cases hi : j = i₀
      · subst hi
        exact absurd hj Tr.rt
      · simp [hi] at hpos
    · intro p j hj _
      have hi : j ≠ i₀ := by rintro rfl; exact Tr.rt hj
      simp [hi]
  have hb := unit_bound (n := w.n) (U := U) (by omega)
  obtain ⟨V, v1, v2, e1, e2, e3, e4⟩ := A.walk h0 hR Tr (by rw [hk]; exact hb) (3 * k) U i₀ ∅
    (by omega) le_rfl (Nat.le_add_right _ _)
  refine ⟨9 * V + 1, by unfold rest; omega, ?_, e2, e3, fun t ht i => ?_, e4⟩
  · have hl : 1 ≤ Nat.log2 (w.n + U) := (Nat.le_log2 (by omega)).mpr (by omega)
    rw [hk] at v2
    unfold rest
    generalize Nat.log2 (w.n + U) = l at *
    have h1 : (3 * w.n + 1) * (128 * (l + 1)) ≤ (4 * w.n) * (128 * (2 * l)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : (4 * w.n) * (128 * (2 * l)) = 1024 * (w.n * l) := by ring
    omega
  · by_contra hc
    have hc : (rc R t i).dn = true := by simpa using hc
    have h3 := dn_role R h0 t i hc
    have hkeep : ∀ s, t ≤ s → rc R s i = rc R t i := fun s hs => by
      have := rc_frozen R h3 (s - t)
      rwa [Nat.add_sub_cancel' hs] at this
    have hi : i = i₀ := (e4 i).mp (by rw [hkeep _ ht.le]; exact hc)
    subst hi
    rw [hkeep (9 * V) (by omega), h3] at e1
    omega

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSFreeze
