module

public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSInv
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSProbe
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSUnit
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSTreeInv
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSReady

@[expose] public section

/-!
# Token-head rule, piece P10: the schedule bit and the work of one token

Piece P10 of the contract of hub task #2399 (version 2) for the rule `tkRule`, an **own variant** of
[Kshemkalyani2025NearLinear] Algorithms 1 to 7 with the probing of [Sudo2024NearLinear].  The
statements speak about the rest rounds `rest U = 9 U + 1`, before any token is in pass 3 (`Pre`)
unless they say otherwise.

| source | Lean name | status |
|---|---|---|
| own variant (rule of hub task #6919), piece P10 | `lone_move` | PROVED |
| own variant (rule of hub task #6919), piece P10 | `token_work` | PROVED |

Helpers, not statements of a paper.  `goes_differ`: two labels get different schedule bits within one
period, so a lone token finds the settler of the next node at home (`hand`).  `Pot`: the potential of
a token.  In pass 1 it is twice the number of agents that are not yet settled in the group or a larger
one, plus the length `dep` of the way to the root; in pass 2 the set `D` of visited settlers (`W2`)
takes the place of the group.  Every move of the token lowers the potential (`pot_step`), and a token
that is not blocked moves within `O(log2 (n + U))` units (`prog`).
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSWork

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSRule
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSInv
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSProbe
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSUnit
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSTreeInv

variable {w : GraphAgentInstance} {k : ℕ}

/-! ## The schedule bits of two labels -/

/-- A round with a given rest in a window of one period. -/
theorem exists_mod {P r : ℕ} (hr : r < P) (V₀ : ℕ) : ∃ V, V₀ ≤ V ∧ V < V₀ + P ∧ V % P = r := by
  have h1 := Nat.div_add_mod V₀ P
  have h2 := Nat.mod_lt V₀ (Nat.zero_lt_of_lt hr)
  by_cases h : V₀ % P ≤ r
  · exact ⟨P * (V₀ / P) + r, by omega, by omega, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩
  · refine ⟨P * (V₀ / P + 1) + r, ?_, ?_, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩ <;>
      rw [Nat.mul_add, Nat.mul_one] <;> omega

/-- **Two different labels get different bits** in a window of one period: `x` goes and `y` waits. -/
theorem goes_differ {x y s V₀ : ℕ} (hne : x ≠ y) (hx : x < 2 ^ (2 * s + 4)) (hy : y < 2 ^ (2 * s + 4))
    (hs : ∀ V, V₀ ≤ V → V < V₀ + 2 * (2 * s + 4) → V.size = s) :
    ∃ V, V₀ ≤ V ∧ V < V₀ + 2 * (2 * s + 4) ∧ goes x V = true ∧ goes y V = false := by
  obtain ⟨i, hi⟩ : ∃ i, x.testBit i ≠ y.testBit i := by
    by_contra h
    exact hne (Nat.eq_of_testBit_eq fun i => by by_contra h'; exact h ⟨i, h'⟩)
  have hiL : i < 2 * s + 4 := by
    by_contra h
    have hp : 2 ^ (2 * s + 4) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    exact hi (by rw [Nat.testBit_lt_two_pow (hx.trans_le hp), Nat.testBit_lt_two_pow (hy.trans_le hp)])
  generalize hL : 2 * s + 4 = L at *
  cases hxi : x.testBit i with
  | true =>
    have hyi : y.testBit i = false := by rw [hxi] at hi; simpa using hi.symm
    obtain ⟨V, h1, h2, h3⟩ := exists_mod (show i < 2 * L by omega) V₀
    have e := hs V h1 h2
    have hn : ¬ L ≤ i := by omega
    refine ⟨V, h1, h2, ?_, ?_⟩ <;> unfold goes <;> rw [e, hL, h3, Nat.mod_eq_of_lt hiL]
    · simp [hxi, hn]
    · simp [hyi, hn]
  | false =>
    have hyi : y.testBit i = true := by rw [hxi] at hi; simpa using hi.symm
    obtain ⟨V, h1, h2, h3⟩ := exists_mod (show i + L < 2 * L by omega) V₀
    have e := hs V h1 h2
    have hn : L ≤ i + L := by omega
    refine ⟨V, h1, h2, ?_, ?_⟩ <;> unfold goes <;>
      rw [e, hL, h3, Nat.add_mod_right, Nat.mod_eq_of_lt hiL]
    · simp [hxi, hn]
    · simp [hyi, hn]

/-- The size of a number between two powers of 2. -/
theorem size_eq {s V : ℕ} (h1 : 2 ^ s ≤ V) (h2 : V < 2 ^ (s + 1)) : V.size = s + 1 :=
  le_antisymm (Nat.size_le.mpr h2) (Nat.lt_size.mpr h1)

/-- **A window of one period with a constant size** starts within `O(log2 (n + U))` units. -/
theorem window {n U : ℕ} (hn : 2 ≤ n) (hU : n ≤ U) : ∃ V₀ s, U ≤ V₀ ∧
    V₀ + 2 * (2 * s + 4) ≤ U + 64 * Nat.log2 (n + U) + 64 ∧ n + n ^ 2 < 2 ^ (2 * s + 4) ∧
    ∀ V, V₀ ≤ V → V < V₀ + 2 * (2 * s + 4) → V.size = s := by
  have lab : ∀ s, U < 2 ^ s → n + n ^ 2 < 2 ^ (2 * s + 4) := by
    intro s hs
    have e : 2 ^ (2 * s + 4) = 16 * (2 ^ s * 2 ^ s) := by rw [pow_add, two_mul, pow_add]; ring
    rw [e]
    have : n < 2 ^ s := hU.trans_lt hs
    nlinarith
  by_cases h : U < 32
  · refine ⟨32, 6, by omega, by omega, lab 6 (by omega), fun V h1 h2 => ?_⟩
    exact size_eq (s := 5) (by omega) (by omega)
  · obtain ⟨m, hm⟩ : ∃ m, U.size = m + 6 := by
      have : 5 < U.size := Nat.lt_size.mpr (by omega)
      exact ⟨U.size - 6, by omega⟩
    have h1 : 2 ^ (m + 5) ≤ U := Nat.lt_size.mp (by omega)
    have h2 : U < 2 ^ (m + 6) := hm ▸ Nat.lt_size_self U
    have h3 : m + 5 ≤ Nat.log2 (n + U) := (Nat.le_log2 (by omega)).mpr (by omega)
    have h4 : m < 2 ^ m := Nat.lt_two_pow_self
    have e6 : 2 ^ (m + 6) = 64 * 2 ^ m := by rw [pow_add]; ring
    have e7 : 2 ^ (m + 6 + 1) = 128 * 2 ^ m := by rw [pow_add, pow_add]; ring
    by_cases h5 : U + 2 * (2 * (m + 6) + 4) ≤ 2 ^ (m + 6)
    · exact ⟨U, m + 6, le_rfl, by omega, lab _ h2, fun V a b =>
        size_eq (s := m + 5) (by omega) (by show V < 2 ^ (m + 6); omega)⟩
    · exact ⟨2 ^ (m + 6), m + 7, h2.le, by omega, lab _ (by show U < 2 ^ (m + 6 + 1); omega),
        fun V a b => size_eq (s := m + 6) a (by omega)⟩

/-! ## A lone token and a settler that waits -/

/-- A settler whose schedule bit is off is at home after slot 5. -/
theorem wait5 (R : PhaseRun tkRule w k) {t : ℕ} (hI : Inv R t) (h9 : t % 9 = 5) {j : Fin k}
    (hj : Se R t j) (hg : goes (R.lab j) (t / 9) = false) :
    Ho R (t + 1) j ∧ R.pos (t + 1) j = R.pos t j := by
  have hc : (rc R t j).clk = t := (hI.rest.calm j).1
  have ha : (rc R t j).away = false := (hI.rest.calm j).2.2.1
  have hh : home (ag R t j) = true := (home_ag R).mpr ⟨hj, ha⟩
  have hco : co R t j = slot5 (ag R t j) (al R t j) := by
    have : (ag R t j).2.clk % 9 = 5 := by show (rc R t j).clk % 9 = 5; rw [hc]; exact h9
    simp [co, core, this]
  have key : ∃ m : St, slot5 (ag R t j) (al R t j) = (m, 0) ∧ m.role = 2 ∧ m.away = false := by
    unfold slot5
    split
    · exact ⟨_, rfl, hj, ha⟩
    · unfold send
      split
      · rw [ite_eq_left hh]; exact ⟨_, rfl, hj, ha⟩
      · rw [ite_eq_right]
        · exact ⟨_, rfl, hj, ha⟩
        · rintro ⟨-, h⟩
          have h' : goes (R.lab j) ((rc R t j).clk / 9) = true := h
          rw [hc, hg] at h'
          cases h'
  obtain ⟨m, h1, h2, h3⟩ := key
  obtain ⟨a, b⟩ := step_stay R (hI.ne3 j) (hco.trans h1)
  exact ⟨⟨by unfold Se; rw [a]; exact h2, by rw [a]; exact h3⟩, b⟩

/-- **A lone token leaves**, when its settler goes and the settler of the next node waits. -/
theorem hand {R : PhaseRun tkRule w k} {B : ℕ} (F : Fr R B) {h j : Fin k} {p : ℕ} {fw : Bool}
    (hh : Hd R B h) (hl : Lone R B h) (ht : tgt (rc R B h) = some (p, fw)) (hn : Nb R B h p j)
    (g1 : goes (R.lab h) (B / 9) = true) (g2 : goes (R.lab j) (B / 9) = false) :
    ¬ (Hd R (B + 1 + 1 + 1 + 1 + 1) h ∧ gp R (B + 1 + 1 + 1 + 1 + 1) h = gp R B h) := by
  rintro ⟨h1, h2⟩
  have h9 := F.h9
  have hL := nb_lead R hn
  have hj := wait5 R F.inv F.h9 hn.2.1 g2
  have h5 : (rc R (B + 1) h).away = true ∧ R.pos (B + 1) h = R.pos B j := by
    rcases slot5_node R F.inv F.h9 hh.1 with ⟨-, a⟩ | ⟨p', fw', u, -, a, b, c⟩
    · have := (a hh.2 _ ht hL.1).2
      rw [g1] at this; cases this
    · rw [ht] at a
      obtain ⟨rfl, rfl⟩ : p = p' ∧ fw = fw' := by simpa using a
      have hu := hL.unique b
      rcases c with ⟨z, z1, z2, -⟩ | ⟨-, e, e1, e2, -⟩
      · exact absurd z2 (hl z z1)
      · exact ⟨by rw [e1], e2.trans hu.symm⟩
  have h6 : (rc R (B + 1 + 1) h).head = false := by
    rcases (slot6_visitor R F.go (by omega) hh.1 h5.1).2 with ⟨a, -⟩ | ⟨_, -, -, e, a⟩
    · exact absurd (hj.2.trans h5.2.symm) (a j hj.1)
    · rw [a]
  have h7 : (rc R (B + 1 + 1 + 1) h).head = false := by
    obtain ⟨a, g, v, e, q⟩ := rec78 R F.m2 (by omega) h
    rw [q]; exact h6
  have h8 : (rc R (B + 1 + 1 + 1 + 1) h).head = false := by
    obtain ⟨a, g, v, e, q⟩ := rec78 R F.m3 (by omega) h
    rw [q]; exact h7
  obtain ⟨m, -, -, -, -, -, q⟩ := F.same hh h1 h2
  rcases q with ⟨x, x1, x2, -⟩ | ⟨-, -, q⟩
  · exact hl x x1 x2
  · rcases q.2 with ⟨a, -⟩ | ⟨-, a, -⟩ | ⟨-, -, p', fw', -, a, -⟩
    · have a1 : (rc R B h).role = 1 := a
      have a2 : (rc R B h).role = 2 := hh.1
      omega
    · rw [a.head, hh.2] at h8; cases h8
    · exact lead_ne a rfl

/-- A shorter window. -/
theorem pre_le {R : PhaseRun tkRule w k} {U V : ℕ} (h : Pre R U) (hV : V ≤ U) : Pre R V :=
  fun W hW => h W (hW.trans_le hV)

/-- A neighbour stays through one unit. -/
theorem nb_succ (R : PhaseRun tkRule w k) (h0 : Start R) {U : ℕ} (hU : Pre R (U + 1)) {i j : Fin k}
    {p : ℕ} (hi : Se R (rest U) i) (h : Nb R (rest U) i p j) : Nb R (rest (U + 1)) i p j := by
  obtain ⟨a, b, -⟩ := home_mono R h0 hU h.2.1
  refine lead_nb R a ?_
  rw [b, (home_mono R h0 hU hi).2.1]
  exact nb_lead R h

/-- A token that stays at `h` keeps its next move and is alone. -/
theorem hold (R : PhaseRun tkRule w k) (h0 : Start R) {U : ℕ} (hU : Pre R (U + 1)) {h : Fin k}
    (hh : Hd R (rest U) h) (hh' : Hd R (rest (U + 1)) h)
    (hg : gp R (rest (U + 1)) h = gp R (rest U) h) {p : ℕ} {fw : Bool} (hp : p ≠ 0)
    (ht : tgt (rc R (9 * U + 5) h) = some (p, fw)) :
    Lone R (rest U) h ∧ tgt (rc R (rest (U + 1)) h) = some (p, fw) := by
  rcases (token_move R h0 hU hh hh' hg).2.2 p fw hp ht with ⟨-, a, b, -⟩ | ⟨a, -⟩
  · exact ⟨a, b⟩
  · exact absurd rfl a

theorem lone_move : ∃ C : ℕ, ∀ (w : GraphAgentInstance) (k : ℕ) (R : PhaseRun tkRule w k),
    Start R → 2 ≤ w.n → ∀ U, w.n ≤ U → Pre R (U + C * Nat.log2 (w.n + U) + C) → ∀ h : Fin k,
    ∃ V, U ≤ V ∧ V ≤ U + C * Nat.log2 (w.n + U) + C ∧
      ¬ (Hd R (rest V) h ∧ gp R (rest V) h = gp R (rest U) h ∧ Lone R (rest V) h ∧
        ∃ p fw j, tgt (rc R (rest V) h) = some (p, fw) ∧ Nb R (rest V) h p j) := by
  refine ⟨64, fun w k R h0 hn U hU hP h => ?_⟩
  by_contra hcon
  have H : ∀ V, U ≤ V → V ≤ U + 64 * Nat.log2 (w.n + U) + 64 →
      (Hd R (rest V) h ∧ gp R (rest V) h = gp R (rest U) h ∧ Lone R (rest V) h ∧
        ∃ p fw j, tgt (rc R (rest V) h) = some (p, fw) ∧ Nb R (rest V) h p j) := by
    intro V h1 h2
    by_contra h3
    exact hcon ⟨V, h1, h2, h3⟩
  generalize hW : U + 64 * Nat.log2 (w.n + U) + 64 = W at *
  obtain ⟨-, -, -, p, fw, j, ht, hj⟩ := H U le_rfl (by omega)
  have hp := (nb_lead R hj).1
  have key : ∀ V, U ≤ V → V ≤ W →
      tgt (rc R (rest V) h) = some (p, fw) ∧ Nb R (rest V) h p j := by
    intro V hV
    induction V, hV using Nat.le_induction with
    | base => exact fun _ => ⟨ht, hj⟩
    | succ V hV ih =>
      intro hVW
      obtain ⟨a, b⟩ := ih (by omega)
      have hPV : Pre R (V + 1) := pre_le hP hVW
      obtain ⟨c1, c2, -⟩ := H V hV (by omega)
      obtain ⟨d1, d2, -⟩ := H (V + 1) (by omega) hVW
      exact ⟨(hold R h0 hPV c1 d1 (d2.trans c2.symm) hp
        (probe_frame R h0 (pre_le hPV (Nat.le_succ V)) c1 a)).2, nb_succ R h0 hPV c1.1 b⟩
  obtain ⟨V₀, s, w1, w2, w3, w4⟩ := window hn hU
  rw [hW] at w2
  have hlab : ∀ i, R.lab i < 2 ^ (2 * s + 4) := fun i => by
    have e : w.n + w.n ^ 2 = k + k ^ 2 := congrArg (fun n => n + n ^ 2) R.hkn.symm
    exact (R.hlabk i).trans (e ▸ w3)
  have hne : R.lab h ≠ R.lab j := fun e => lead_ne (nb_lead R hj) (by rw [R.hlab e])
  obtain ⟨V, v1, v2, v3, v4⟩ := goes_differ hne (hlab h) (hlab j) w4
  have hPV : Pre R (V + 1) := pre_le hP (by omega)
  obtain ⟨F, hpos, hfr⟩ := fr_unit R h0 hPV
  have E := eqs_of hpos hfr
  obtain ⟨a, b⟩ := key V (by omega) (by omega)
  obtain ⟨c1, c2, c3, -⟩ := H V (by omega) (by omega)
  obtain ⟨d1, d2, -⟩ := H (V + 1) (by omega) (by omega)
  have ht5 := probe_frame R h0 (pre_le hPV (Nat.le_succ V)) c1 a
  have e9 : (rest V + 4) / 9 = V := by unfold rest; omega
  rw [E.hd] at c1
  rw [E.lone] at c3
  rw [E.nb] at b
  rw [rest_succ] at d1 d2
  refine hand F c1 c3 ht5 b (by rw [e9]; exact v3) (by rw [e9]; exact v4) ⟨d1, d2.trans ?_⟩
  rw [← E.gp]; exact c2.symm

/-! ## The way to the root -/

open Classical in
/-- The number of settlers on the way from `h` to the root, `h` included. -/
noncomputable def dep (R : PhaseRun tkRule w k) (t : ℕ) (h : Fin k) : ℕ :=
  (Finset.univ.filter fun x => Relation.ReflTransGen (Up R t) h x).card

open Classical in
/-- The number of agents that are not settled in the group `G` or a larger one. -/
noncomputable def unj (R : PhaseRun tkRule w k) (G : ℕ ×ₗ ℕ) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun i => ¬ (Se R t i ∧ G ≤ gp R t i)).card

/-- The way has at most `k` settlers. -/
theorem dep_le (R : PhaseRun tkRule w k) (t : ℕ) (h : Fin k) : dep R t h ≤ k :=
  (Finset.card_le_univ _).trans (Fintype.card_fin k).le

/-- There are at most `k` agents outside. -/
theorem unj_le (R : PhaseRun tkRule w k) (G : ℕ ×ₗ ℕ) (t : ℕ) : unj R G t ≤ k :=
  (Finset.card_le_univ _).trans (Fintype.card_fin k).le

/-- A shorter way. -/
theorem dep_mono {R : PhaseRun tkRule w k} {t t' : ℕ} {x h : Fin k}
    (H : ∀ z, Relation.ReflTransGen (Up R t') x z → Relation.ReflTransGen (Up R t) h z) :
    dep R t' x ≤ dep R t h := by
  classical
  unfold dep
  refine Finset.card_le_card fun z hz => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  exact H z hz

/-- A way with one more settler. -/
theorem dep_succ {R : PhaseRun tkRule w k} {t t' : ℕ} {x h : Fin k}
    (H : ∀ z, Relation.ReflTransGen (Up R t') x z → z = x ∨ Relation.ReflTransGen (Up R t) h z) :
    dep R t' x ≤ dep R t h + 1 := by
  classical
  unfold dep
  refine le_trans (Finset.card_le_card (t := insert x (Finset.univ.filter fun z =>
    Relation.ReflTransGen (Up R t) h z)) fun z hz => ?_) (Finset.card_insert_le _ _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hz ⊢
  exact H z hz

/-- The ways have no cycle. -/
theorem no_cycle {R : PhaseRun tkRule w k} {t : ℕ} (hT : TreeInv R t) {h x : Fin k} (hh : Se R t h)
    (hu : Up R t h x) : ¬ Relation.ReflTransGen (Up R t) x h := by
  obtain ⟨d, hd⟩ := hT.depth
  have key : ∀ y, Relation.ReflTransGen (Up R t) x y → Se R t y ∧ d y ≤ d x := by
    intro y hy
    induction hy with
    | refl => exact ⟨hu.1.2.1, le_rfl⟩
    | tail _ h2 ih => exact ⟨h2.1.2.1, by have := hd _ _ ih.1 h2; omega⟩
  intro hc
  have h1 := (key h hc).2
  have h2 := hd _ _ hh hu
  omega

/-- The way from the parent is shorter. -/
theorem dep_lt {R : PhaseRun tkRule w k} {t : ℕ} (hT : TreeInv R t) {h x : Fin k} (hh : Se R t h)
    (hu : Up R t h x) : dep R t x < dep R t h := by
  classical
  unfold dep
  refine Finset.card_lt_card ⟨fun z hz => ?_, fun hs => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact .head hu hz
  · have : h ∈ Finset.univ.filter fun z => Relation.ReflTransGen (Up R t) h z := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact .refl
    have := hs this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact no_cycle hT hh hu this

open TriangleKKMSReady in
/-- A way after the unit from a settler that kept its group was a way before. -/
theorem way_old {R : PhaseRun tkRule w k} {T T' : ℕ} (H : Sp R T T') {x y : Fin k} (hx : Se R T x)
    (hg : gp R T' x = gp R T x) (h : Relation.ReflTransGen (Up R T') x y) :
    Relation.ReflTransGen (Up R T) x y ∧ Se R T y ∧ gp R T' y = gp R T y := by
  induction h with
  | refl => exact ⟨.refl, hx, hg⟩
  | tail _ h2 ih =>
    obtain ⟨a, b, c⟩ := ih
    obtain ⟨d, e, f⟩ := H.up _ _ (H.mo _ b).1 h2
    rcases f with ⟨-, -, f⟩ | f
    · exact ⟨a.tail f, d, e⟩
    · exact absurd ⟨b, c⟩ f

open TriangleKKMSReady in
/-- The agents outside a group only get fewer. -/
theorem unj_mono {R : PhaseRun tkRule w k} {T T' : ℕ} (H : Sp R T T') (G : ℕ ×ₗ ℕ) :
    unj R G T' ≤ unj R G T := by
  classical
  unfold unj
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact fun h => hi ⟨(H.mo i h.1).1, h.2.trans (H.mo i h.1).2.2⟩

open TriangleKKMSReady in
/-- A captured node leaves fewer agents outside. -/
theorem unj_lt {R : PhaseRun tkRule w k} {T T' : ℕ} (H : Sp R T T') {G : ℕ ×ₗ ℕ} {x : Fin k}
    (hx : Se R T' x ∧ G ≤ gp R T' x) (ho : ¬ (Se R T x ∧ G ≤ gp R T x)) :
    unj R G T' < unj R G T := by
  classical
  unfold unj
  refine Finset.card_lt_card ⟨fun i hi => ?_, fun hs => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact fun h => hi ⟨(H.mo i h.1).1, h.2.trans (H.mo i h.1).2.2⟩
  · have : x ∈ Finset.univ.filter fun i => ¬ (Se R T i ∧ G ≤ gp R T i) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ho
    have := hs this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this hx

/-- Equal groups have equal levels and labels. -/
theorem gp_inj {R : PhaseRun tkRule w k} {t t' : ℕ} {i j : Fin k} (h : gp R t i = gp R t' j) :
    (rc R t i).gl = (rc R t' j).gl ∧ (rc R t i).gb = (rc R t' j).gb :=
  Prod.ext_iff.mp (congrArg ofLex h)

/-- A child in the group has its parent edge to the node. -/
theorem kid_up {R : PhaseRun tkRule w k} {t : ℕ} (hI : Inv R t) (hT : TreeInv R t) {i j : Fin k}
    {q : ℕ} (hi : Se R t i) (hq : (rc R t i).kids.testBit q = true) (hj : Nb R t i (q + 1) j)
    (hg : gp R t j = gp R t i) : Up R t j i ∧ (rc R t j).par = bk R t i (q + 1) := by
  obtain ⟨j', a, -, b⟩ := hT.kid i hi q hq
  obtain rfl := nb_unique hI hj a
  have hp := b hg
  refine ⟨⟨?_, hg.symm⟩, hp⟩
  rw [hp]
  exact lead_nb R hi (bk_lead R (nb_lead R hj))

/-- The parent is unique. -/
theorem up_unique {R : PhaseRun tkRule w k} {t : ℕ} (hI : Inv R t) {i j j' : Fin k}
    (h : Up R t i j) (h' : Up R t i j') : j = j' := nb_unique hI h.1 h'.1

/-- The next child port comes after the given one. -/
theorem nextKid_gt {d K c : ℕ} (h : nextKid d K c ≠ 0) : c < nextKid d K c := by
  unfold nextKid at h ⊢
  cases e : (List.range d).find? fun x => decide (c ≤ x) && K.testBit x with
  | none => rw [e] at h; exact absurd rfl h
  | some x =>
    have := List.find?_some e
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    show c < x + 1
    omega

/-! ## Pass 2: the visited settlers -/

open TriangleKKMSReady in
/-- **The visited settlers `D` of a token of pass 2** at `h`: they contain the way to the root and the
parents of their members; the child ports from the cursor on, and those of the way that come after the
way, lead to settlers of the group that are not visited. -/
structure W2 (R : PhaseRun tkRule w k) (G : ℕ ×ₗ ℕ) (U : ℕ) (h : Fin k) (D : Finset (Fin k)) :
    Prop where
  rch : ∀ x, Relation.ReflTransGen (Up R (rest U)) h x → x ∈ D
  cl : ∀ x y, At R G U x → x ∈ D → Up R (rest U) x y → y ∈ D
  kc : (rc R (rest U) h).cur ≠ 0 →
    (rc R (rest U) h).kids.testBit ((rc R (rest U) h).cur - 1) = true
  low : (rc R (rest U) h).cur ≠ 0 → ∀ q, (rc R (rest U) h).kids.testBit q = true →
    (rc R (rest U) h).cur ≤ q + 1 → ∀ j, Nb R (rest U) h (q + 1) j → At R G U j → j ∉ D
  path : ∀ x y, Relation.ReflTransGen (Up R (rest U)) h x → Up R (rest U) x y → ∀ q,
    (rc R (rest U) y).kids.testBit q = true → bk R (rest U) x (rc R (rest U) x).par < q + 1 →
    ∀ j, Nb R (rest U) y (q + 1) j → At R G U j → j ∉ D

open TriangleKKMSReady in
/-- The link of the group over one unit without a captured node. -/
def Lk (R : PhaseRun tkRule w k) (G : ℕ ×ₗ ℕ) (U : ℕ) : Prop :=
  ∀ i, At R G (U + 1) i → At R G U i ∧ (rc R (rest (U + 1)) i).kids = (rc R (rest U) i).kids

open TriangleKKMSReady in
/-- A child port after the unit was one before. -/
theorem kid_tr (R : PhaseRun tkRule w k) (h0 : Start R) {U : ℕ} (hU : Pre R (U + 1)) {G : ℕ ×ₗ ℕ}
    (hl : Lk R G U) {i j : Fin k} (hi : At R G (U + 1) i) {q : ℕ}
    (hq : (rc R (rest (U + 1)) i).kids.testBit q = true) (hj : Nb R (rest (U + 1)) i (q + 1) j)
    (hjG : At R G (U + 1) j) : At R G U i ∧ (rc R (rest U) i).kids.testBit q = true ∧
      Nb R (rest U) i (q + 1) j ∧ At R G U j := by
  obtain ⟨a, b⟩ := hl i hi
  have c := (hl j hjG).1
  exact ⟨a, b ▸ hq, nb_ge R h0 (Nat.le_succ U) hU a.1 c.1 hj, c⟩

open TriangleKKMSReady in
/-- A place on the way after the unit was one before. -/
theorem path_tr (R : PhaseRun tkRule w k) (h0 : Start R) {U : ℕ} (hU : Pre R (U + 1)) {G : ℕ ×ₗ ℕ}
    (hl : Lk R G U) {x y z j : Fin k} (hx : At R G (U + 1) x)
    (hy : Relation.ReflTransGen (Up R (rest (U + 1))) x y) (hz : Up R (rest (U + 1)) y z) {q : ℕ}
    (hq : (rc R (rest (U + 1)) z).kids.testBit q = true)
    (hb : bk R (rest (U + 1)) y (rc R (rest (U + 1)) y).par < q + 1)
    (hj : Nb R (rest (U + 1)) z (q + 1) j) (hjG : At R G (U + 1) j) :
    Relation.ReflTransGen (Up R (rest U)) x y ∧ Up R (rest U) y z ∧ At R G U y ∧ At R G U z ∧
      (rc R (rest U) z).kids.testBit q = true ∧
      bk R (rest U) y (rc R (rest U) y).par < q + 1 ∧ Nb R (rest U) z (q + 1) j ∧ At R G U j := by
  have H := sp_unit R h0 hU
  have hl' : ∀ i, At R G (U + 1) i → At R G U i := fun i hi => (hl i hi).1
  obtain ⟨a, b⟩ := way_back R h0 hU hl' hx hy
  obtain ⟨c, d⟩ := up_back R h0 hU hl' b hz
  have hyU := hl' y b
  obtain ⟨e, f, g, i⟩ := kid_tr R h0 hU hl d hq hj hjG
  refine ⟨a, c, hyU, e, f, ?_, g, i⟩
  rw [(H.same y hyU.1 (b.2.trans hyU.2.symm)).1] at hb
  unfold bk at hb ⊢
  rwa [(H.mo y hyU.1).2.1] at hb

open TriangleKKMSReady in
/-- The start of pass 2 at the root. -/
theorem w2_start (R : PhaseRun tkRule w k) {U : ℕ} {G : ℕ ×ₗ ℕ} {h : Fin k} {d : ℕ}
    (hp : (rc R (rest U) h).par = 0)
    (hc : (rc R (rest U) h).cur = nextKid d (rc R (rest U) h).kids 0) : W2 R G U h {h} := by
  have hup : ∀ y, ¬ Up R (rest U) h y := fun y hy => (nb_lead R hy.1).1 hp
  have hw : ∀ x, Relation.ReflTransGen (Up R (rest U)) h x → x = h := by
    intro x hx
    rcases hx.cases_head with e | ⟨y, h1, -⟩
    · exact e.symm
    · exact absurd h1 (hup y)
  refine ⟨fun x hx => by simp [hw x hx], fun x y _ hx hy => ?_, fun h1 => ?_, ?_, ?_⟩
  · rw [Finset.mem_singleton] at hx
    exact absurd (hx ▸ hy) (hup y)
  · rw [hc] at h1 ⊢
    exact nextKid_spec.1 h1
  · intro _ q _ _ j hj _ hD
    rw [Finset.mem_singleton] at hD
    exact lead_ne (nb_lead R hj) (by rw [hD])
  · intro x y hx hy
    rw [hw x hx] at hy
    exact absurd hy (hup y)

open TriangleKKMSReady in
/-- A token of pass 2 that waits. -/
theorem w2_stay (R : PhaseRun tkRule w k) (h0 : Start R) {U : ℕ} (hU : Pre R (U + 1)) {G : ℕ ×ₗ ℕ}
    (hl : Lk R G U) {h : Fin k} {D : Finset (Fin k)} (hW : W2 R G U h D) (hx : At R G (U + 1) h)
    (hc : (rc R (rest (U + 1)) h).cur = (rc R (rest U) h).cur) : W2 R G (U + 1) h D := by
  have hl' : ∀ i, At R G (U + 1) i → At R G U i := fun i hi => (hl i hi).1
  refine ⟨fun x h1 => hW.rch x (way_back R h0 hU hl' hx h1).1,
    fun x y h1 h2 h3 => hW.cl x y (hl' x h1) h2 (up_back R h0 hU hl' h1 h3).1, fun h1 => ?_, ?_, ?_⟩
  · rw [hc] at h1 ⊢
    rw [(hl h hx).2]
    exact hW.kc h1
  · intro h1 q hq hqc j hj hjG
    rw [hc] at h1 hqc
    obtain ⟨-, a, b, c⟩ := kid_tr R h0 hU hl hx hq hj hjG
    exact hW.low h1 q a hqc j b c
  · intro x y h1 h2 q hq hb j hj hjG
    obtain ⟨a, b, -, -, c, d, e, f⟩ := path_tr R h0 hU hl hx h1 h2 hq hb hj hjG
    exact hW.path x y a b q c d j e f

open TriangleKKMSReady in
/-- A token of pass 2 that goes back to the parent `x`. -/
theorem w2_back (R : PhaseRun tkRule w k) (h0 : Start R) {U : ℕ} (hU : Pre R (U + 1)) {G : ℕ ×ₗ ℕ}
    (hl : Lk R G U) {h x : Fin k} {D : Finset (Fin k)} (hW : W2 R G U h D) (hx : At R G (U + 1) x)
    (hu : Up R (rest U) h x) {d : ℕ} (hc : (rc R (rest (U + 1)) x).cur =
      nextKid d (rc R (rest (U + 1)) x).kids (bk R (rest U) h (rc R (rest U) h).par)) :
    W2 R G (U + 1) x D := by
  have hl' : ∀ i, At R G (U + 1) i → At R G U i := fun i hi => (hl i hi).1
  refine ⟨fun y h1 => hW.rch y (.head hu (way_back R h0 hU hl' hx h1).1),
    fun y z h1 h2 h3 => hW.cl y z (hl' y h1) h2 (up_back R h0 hU hl' h1 h3).1, fun h1 => ?_, ?_, ?_⟩
  · rw [hc] at h1 ⊢
    exact nextKid_spec.1 h1
  · intro h1 q hq hqc j hj hjG
    obtain ⟨-, a, b, c⟩ := kid_tr R h0 hU hl hx hq hj hjG
    rw [hc] at h1 hqc
    exact hW.path h x .refl hu q a ((nextKid_gt h1).trans_le hqc) j b c
  · intro y z h1 h2 q hq hb j hj hjG
    obtain ⟨a, b, -, -, c, d, e, f⟩ := path_tr R h0 hU hl hx h1 h2 hq hb hj hjG
    exact hW.path y z (.head hu a) b q c d j e f

open TriangleKKMSReady in
/-- **A token of pass 2 that goes to the child `x`**, which was not visited. -/
theorem w2_fwd (R : PhaseRun tkRule w k) (h0 : Start R) {U : ℕ} (hU : Pre R (U + 1)) {G : ℕ ×ₗ ℕ}
    (hl : Lk R G U) {h x : Fin k} {D : Finset (Fin k)} (hW : W2 R G U h D) (hh : At R G U h)
    (hx : At R G (U + 1) x) (hc0 : (rc R (rest U) h).cur ≠ 0)
    (hn : Nb R (rest U) h (rc R (rest U) h).cur x) {d : ℕ} (hc : (rc R (rest (U + 1)) x).cur =
      nextKid d (rc R (rest (U + 1)) x).kids 0) :
    x ∉ D ∧ Up R (rest U) x h ∧ W2 R G (U + 1) x (insert x D) := by
  have H := sp_unit R h0 hU
  have hl' : ∀ i, At R G (U + 1) i → At R G U i := fun i hi => (hl i hi).1
  have hxU := hl' x hx
  have e1 : (rc R (rest U) h).cur - 1 + 1 = (rc R (rest U) h).cur := by omega
  have hxD : x ∉ D := hW.low hc0 _ (hW.kc hc0) (by omega) x (e1.symm ▸ hn) hxU
  obtain ⟨hu, hpar⟩ := kid_up H.iT H.tr hh.1 (hW.kc hc0) (e1.symm ▸ hn) (hxU.2.trans hh.2.symm)
  rw [e1] at hpar
  have hxh : ∀ z, Up R (rest U) x z → z = h := fun z hz => up_unique H.iT hz hu
  refine ⟨hxD, hu, fun y h1 => ?_, fun y z h1 h2 h3 => ?_, fun h1 => ?_, ?_, ?_⟩
  · rcases (way_back R h0 hU hl' hx h1).1.cases_head with e | ⟨z, h2, h3⟩
    · exact e ▸ Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hW.rch y (hxh z h2 ▸ h3))
  · have h4 := (up_back R h0 hU hl' h1 h3).1
    refine Finset.mem_insert_of_mem ?_
    rcases Finset.mem_insert.mp h2 with e | e
    · rw [e] at h4
      exact hxh z h4 ▸ hW.rch h .refl
    · exact hW.cl y z (hl' y h1) e h4
  · rw [hc] at h1 ⊢
    exact nextKid_spec.1 h1
  · intro h1 q hq hqc j hj hjG hD
    obtain ⟨-, a, b, c⟩ := kid_tr R h0 hU hl hx hq hj hjG
    rcases Finset.mem_insert.mp hD with e | e
    · exact lead_ne (nb_lead R b) (by rw [e])
    · exact hxD (hW.cl j x c e (kid_up H.iT H.tr hxU.1 a b (c.2.trans hxU.2.symm)).1)
  · intro y z h1 h2 q hq hb j hj hjG hD
    obtain ⟨a, b, yG, zG, c, d', e, f⟩ := path_tr R h0 hU hl hx h1 h2 hq hb hj hjG
    rcases a.cases_head with e2 | ⟨y', h3, h4⟩
    · subst e2
      obtain rfl := hxh z b
      have hbb : bk R (rest U) x (rc R (rest U) x).par = (rc R (rest U) z).cur := by
        have hb := bk_lead R (nb_lead R hn)
        rw [← hpar] at hb
        exact lead_inj (bk_lead R hb) (nb_lead R hn)
      rw [hbb] at d'
      rcases Finset.mem_insert.mp hD with e3 | e3
      · rw [e3] at e
        have := lead_inj (nb_lead R e) (nb_lead R hn)
        omega
      · exact hW.low hc0 q c d'.le j e f e3
    · rw [hxh y' h3] at h4
      rcases Finset.mem_insert.mp hD with e3 | e3
      · rw [e3] at e f
        have h5 := hxh z (kid_up H.iT H.tr zG.1 c e (f.2.trans zG.2.symm)).1
        rw [h5] at b
        exact no_cycle H.tr yG.1 b h4
      · exact hW.path y z h4 b q c d' j e f e3

/-! ## One unit lowers the potential -/

/-- A token of an old group is not born anew. -/
theorem no_birth {R : PhaseRun tkRule w k} {t t' : ℕ} {h x : Fin k} (hh : Se R t h)
    (hg : gp R t h = gp R t' x)
    (hl : ∀ a, Se R t a → (rc R t a).gb = (rc R t' x).gb → (rc R t a).gl < (rc R t' x).gl) :
    False := by
  obtain ⟨a, b⟩ := gp_inj hg
  have := hl h hh b
  omega

open TriangleKKMSReady in
/-- **One unit of pass 1.** -/
theorem step1 (R : PhaseRun tkRule w k) (h0 : Start R) {U : ℕ} (hU : Pre R (U + 1)) {G : ℕ ×ₗ ℕ}
    {h x : Fin k} (hh : Hd R (rest U) h) (hG : gp R (rest U) h = G)
    (hp : (rc R (rest U) h).pass = 1) (hx : Hd R (rest (U + 1)) x)
    (hxG : gp R (rest (U + 1)) x = G) :
    (x = h ∧ (rc R (rest (U + 1)) x).pass = 1 ∧ unj R G (rest (U + 1)) ≤ unj R G (rest U) ∧
      dep R (rest (U + 1)) x ≤ dep R (rest U) h) ∨
    ((rc R (rest (U + 1)) x).pass = 1 ∧ 2 * unj R G (rest (U + 1)) + dep R (rest (U + 1)) x <
      2 * unj R G (rest U) + dep R (rest U) h) ∨
    ((rc R (rest (U + 1)) x).pass = 2 ∧ ∃ D, W2 R G (U + 1) x D) := by
  have H := sp_unit R h0 hU
  have hm := unj_mono H G
  have dst : ∀ y, Se R (rest U) y → gp R (rest (U + 1)) y = gp R (rest U) y →
      dep R (rest (U + 1)) y ≤ dep R (rest U) y := fun y a b =>
    dep_mono fun z hz => (way_old H a b hz).1
  cases H.hd x hx with
  | stay hd hg hp' _ _ =>
    obtain rfl := hd_eq H.iT hd hh (hg.symm.trans (hxG.trans hG.symm))
    exact Or.inl ⟨rfl, hp'.trans hp, hm, dst x hd.1 hg⟩
  | fin1 hd hg hp1 hp' hk hpar hq hc =>
    have e := (H.same x hd.1 hg).1
    exact Or.inr (Or.inr ⟨hp', {x}, w2_start R (e.trans hpar) hc⟩)
  | fin2 hd hg hp1 _ _ _ _ _ =>
    obtain rfl := hd_eq H.iT hd hh (hg.symm.trans (hxG.trans hG.symm))
    omega
  | birth _ _ _ hl => exact (no_birth hh.1 (hG.trans hxG.symm) hl).elim
  | cap h' hd hg hp' _ hn ho _ =>
    obtain rfl := hd_eq H.iT hd hh (hg.trans (hxG.trans hG.symm))
    have h1 : unj R G (rest (U + 1)) < unj R G (rest U) := by
      refine unj_lt H ⟨hx.1, hxG.ge⟩ fun h2 => ho ⟨h2.1, le_antisymm (H.mo x h2.1).2.2 ?_⟩
      rw [hxG]; exact h2.2
    have h2 : dep R (rest (U + 1)) x ≤ dep R (rest U) h' + 1 := by
      refine dep_succ fun z hz => ?_
      rcases hz.cases_head with e | ⟨y, h3, h4⟩
      · exact Or.inl e.symm
      · obtain rfl := nb_unique H.iT' h3.1 hn
        obtain ⟨a, b, -⟩ := H.up x y hx.1 h3
        exact Or.inr (way_old H a b h4).1
    exact Or.inr (Or.inl ⟨hp', by omega⟩)
  | back h' hd hg hg' _ hp' _ hu _ _ =>
    obtain rfl := hd_eq H.iT hd hh (hg.trans (hg'.symm.trans (hxG.trans hG.symm)))
    have h1 := dst x hu.1.2.1 hg'
    have h2 := dep_lt H.tr hd.1 hu
    exact Or.inr (Or.inl ⟨hp', by omega⟩)
  | walk h' hd hg _ hg' hph _ _ _ _ =>
    obtain rfl := hd_eq H.iT hd hh (hg.trans (hg'.symm.trans (hxG.trans hG.symm)))
    exact absurd hp hph

open TriangleKKMSReady in
/-- **One unit of pass 2.** -/
theorem step2 (R : PhaseRun tkRule w k) (h0 : Start R) {U : ℕ} (hU : Pre R (U + 1)) {G : ℕ ×ₗ ℕ}
    {h x : Fin k} {D : Finset (Fin k)} (hh : Hd R (rest U) h) (hG : gp R (rest U) h = G)
    (hp : (rc R (rest U) h).pass = 2) (hW : W2 R G U h D) (hx : Hd R (rest (U + 1)) x)
    (hxG : gp R (rest (U + 1)) x = G) (h3 : (rc R (rest (U + 1)) x).pass ≠ 3) :
    (rc R (rest (U + 1)) x).pass = 2 ∧
    ((x = h ∧ W2 R G (U + 1) x D ∧ dep R (rest (U + 1)) x ≤ dep R (rest U) h) ∨
      ∃ D', W2 R G (U + 1) x D' ∧ 2 * (k - D'.card) + dep R (rest (U + 1)) x <
        2 * (k - D.card) + dep R (rest U) h) := by
  have H := sp_unit R h0 hU
  have dst : ∀ y, Se R (rest U) y → gp R (rest (U + 1)) y = gp R (rest U) y →
      dep R (rest (U + 1)) y ≤ dep R (rest U) y := fun y a b =>
    dep_mono fun z hz => (way_old H a b hz).1
  cases H.hd x hx with
  | stay hd hg hp' hc _ =>
    obtain rfl := hd_eq H.iT hd hh (hg.symm.trans (hxG.trans hG.symm))
    obtain ⟨c1, c2⟩ := hc (by omega)
    have hl : Lk R G U := link_step R h0 hU hx ⟨hd.1, hG⟩ hxG c2
    exact ⟨hp'.trans hp, Or.inl ⟨rfl, w2_stay R h0 hU hl hW ⟨hx.1, hxG⟩ c1, dst x hd.1 hg⟩⟩
  | fin1 hd hg hp1 _ _ _ _ _ =>
    obtain rfl := hd_eq H.iT hd hh (hg.symm.trans (hxG.trans hG.symm))
    omega
  | fin2 hd hg _ hp' _ _ _ _ =>
    obtain rfl := hd_eq H.iT hd hh (hg.symm.trans (hxG.trans hG.symm))
    omega
  | birth _ _ _ hl => exact (no_birth hh.1 (hG.trans hxG.symm) hl).elim
  | cap h' hd hg _ _ _ ho h2 =>
    obtain rfl := hd_eq H.iT hd hh (hg.trans (hxG.trans hG.symm))
    obtain ⟨T₀, r, hQ⟩ := (qh_rest R h0 (pre_le hU (Nat.le_succ U)) h' hd).q2 hp
    exact (no_cap R h0 hU hQ ⟨hd.1, rfl⟩ ⟨hx.1, hg.symm⟩ (fun h4 => ho ⟨h4.1, h4.2.trans hg⟩)
      (h2 (by omega))).elim
  | back h' hd hg hg' hp1 _ _ _ _ _ =>
    obtain rfl := hd_eq H.iT hd hh (hg.trans (hg'.symm.trans (hxG.trans hG.symm)))
    omega
  | walk h' hd hg hs hg' hph hk q hm hc =>
    obtain rfl := hd_eq H.iT hd hh (hg.trans (hg'.symm.trans (hxG.trans hG.symm)))
    have hl : Lk R G U := link_step R h0 hU hx ⟨hs, hg.symm.trans hG⟩ hxG hk
    have h1 := dst x hs hg'
    rcases hc with ⟨c1, c2⟩ | ⟨c1, -⟩
    swap
    · omega
    refine ⟨c1.trans hp, Or.inr ?_⟩
    rcases hm with ⟨m1, m2, rfl⟩ | ⟨m1, m2, rfl⟩
    · obtain ⟨a, b, c⟩ := w2_fwd R h0 hU hl hW ⟨hd.1, hG⟩ ⟨hx.1, hxG⟩ m1 m2 c2
      refine ⟨_, c, ?_⟩
      have h4 : (insert x D).card ≤ k := (Finset.card_le_univ _).trans (Fintype.card_fin k).le
      rw [Finset.card_insert_of_notMem a] at h4 ⊢
      have h5 : dep R (rest U) x ≤ dep R (rest U) h' + 1 := by
        refine dep_succ fun z hz => ?_
        rcases hz.cases_head with e | ⟨y, h6, h7⟩
        · exact Or.inl e.symm
        · obtain rfl := up_unique H.iT h6 b
          exact Or.inr h7
      omega
    · refine ⟨D, w2_back R h0 hU hl hW ⟨hx.1, hxG⟩ m2 c2, ?_⟩
      have := dep_lt H.tr hd.1 m2
      omega

open TriangleKKMSReady in
/-- A token of pass 2 has a set of visited settlers. -/
theorem w2_rest (R : PhaseRun tkRule w k) (h0 : Start R) : ∀ {U : ℕ}, Pre R U → ∀ h,
    Hd R (rest U) h → (rc R (rest U) h).pass = 2 → ∃ D, W2 R (gp R (rest U) h) U h D
  | 0, _, h, hh, hp => by
    have := (zero_all R h0 hh.1).2.1
    omega
  | U + 1, hU, x, hx, hp => by
    have H := sp_unit R h0 hU
    have hU' := pre_le hU (Nat.le_succ U)
    have key : ∀ h, Hd R (rest U) h → gp R (rest U) h = gp R (rest (U + 1)) x →
        (rc R (rest U) h).pass = 2 → ∃ D, W2 R (gp R (rest (U + 1)) x) (U + 1) x D := by
      intro h hh hg hp'
      obtain ⟨D, hD⟩ := w2_rest R h0 hU' h hh hp'
      rw [hg] at hD
      rcases (step2 R h0 hU hh hg hp' hD hx rfl (by omega)).2 with ⟨-, a, -⟩ | ⟨D', a, -⟩
      · exact ⟨D, a⟩
      · exact ⟨D', a⟩
    cases H.hd x hx with
    | stay hd hg hp' _ _ => exact key x hd hg.symm (hp'.symm.trans hp)
    | fin1 hd hg _ _ _ hpar _ hc => exact ⟨{x}, w2_start R ((H.same x hd.1 hg).1.trans hpar) hc⟩
    | fin2 _ _ hp1 hp' _ _ _ _ => omega
    | birth _ hp' _ _ => omega
    | cap _ _ _ hp' _ _ _ _ => omega
    | back _ _ _ _ _ hp' _ _ _ _ => omega
    | walk h' hd hg _ hg' hph _ _ _ hc =>
      have h1 := (pi_rest R h0 hU').ps h' hd
      refine key h' hd (hg.trans hg'.symm) ?_
      rcases hc with ⟨c1, -⟩ | ⟨c1, -⟩ <;> omega

/-- **The potential of a token** at `x` is at most `N`. -/
def Pot (R : PhaseRun tkRule w k) (G : ℕ ×ₗ ℕ) (U : ℕ) (x : Fin k) (N : ℕ) : Prop :=
  ((rc R (rest U) x).pass = 1 ∧ 2 * unj R G (rest U) + dep R (rest U) x + (3 * k + 1) ≤ N) ∨
  ((rc R (rest U) x).pass = 2 ∧ ∃ D, W2 R G U x D ∧ 2 * (k - D.card) + dep R (rest U) x ≤ N)

/-- Every token before pass 3 has a potential of at most `6 k + 1`. -/
theorem pot_start (R : PhaseRun tkRule w k) (h0 : Start R) {U : ℕ} (hU : Pre R U) {h : Fin k}
    (hh : Hd R (rest U) h) (h3 : (rc R (rest U) h).pass ≠ 3) :
    Pot R (gp R (rest U) h) U h (6 * k + 1) := by
  have h1 := (pi_rest R h0 hU).ps h hh
  have h2 := (inv_rest R h0 hU).pass h hh
  have h4 := dep_le R (rest U) h
  have h5 := unj_le R (gp R (rest U) h) (rest U)
  rcases (by omega : (rc R (rest U) h).pass = 1 ∨ (rc R (rest U) h).pass = 2) with e | e
  · exact Or.inl ⟨e, by omega⟩
  · obtain ⟨D, hD⟩ := w2_rest R h0 hU h hh e
    exact Or.inr ⟨e, D, hD, by omega⟩

/-- **One unit**: the token waits in the same pass, or its potential is lower. -/
theorem pot_step (R : PhaseRun tkRule w k) (h0 : Start R) {U : ℕ} (hU : Pre R (U + 1)) {G : ℕ ×ₗ ℕ}
    {h x : Fin k} {N : ℕ} (hh : Hd R (rest U) h) (hG : gp R (rest U) h = G) (hP : Pot R G U h N)
    (hx : Hd R (rest (U + 1)) x) (hxG : gp R (rest (U + 1)) x = G)
    (h3 : (rc R (rest (U + 1)) x).pass ≠ 3) :
    (x = h ∧ (rc R (rest (U + 1)) x).pass = (rc R (rest U) h).pass ∧ Pot R G (U + 1) x N) ∨
      ∃ N' < N, Pot R G (U + 1) x N' := by
  rcases hP with ⟨hp, hN⟩ | ⟨hp, D, hD, hN⟩
  · rcases step1 R h0 hU hh hG hp hx hxG with ⟨a, b, c, d⟩ | ⟨b, c⟩ | ⟨b, D, hD⟩
    · exact Or.inl ⟨a, b.trans hp.symm, Or.inl ⟨b, by omega⟩⟩
    · exact Or.inr ⟨_, by omega, Or.inl ⟨b, le_rfl⟩⟩
    · have := dep_le R (rest (U + 1)) x
      exact Or.inr ⟨3 * k, by omega, Or.inr ⟨b, D, hD, by omega⟩⟩
  · obtain ⟨b, ⟨a, c, d⟩ | ⟨D', c, d⟩⟩ := step2 R h0 hU hh hG hp hD hx hxG h3
    · exact Or.inl ⟨a, b.trans hp.symm, Or.inr ⟨b, D, c, by omega⟩⟩
    · exact Or.inr ⟨_, by omega, Or.inr ⟨b, D', c, le_rfl⟩⟩

/-! ## A token that is not blocked moves soon -/

/-- `Nat.log2` is monotone. -/
theorem log2_le {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  exact Nat.log_mono_right h

/-- A move back goes through the parent port. -/
theorem tgt_back {m : St} {p : ℕ} (h : tgt m = some (p, false)) : p = m.par := by
  unfold tgt at h
  split_ifs at h
  · simp at h
  · simpa using h.symm

/-- **A token that is not blocked does not wait long.** -/
theorem prog {C : ℕ} (R : PhaseRun tkRule w k) (h0 : Start R) (hn : 2 ≤ w.n)
    (hC : ∀ U, w.n ≤ U → Pre R (U + C * Nat.log2 (w.n + U) + C) → ∀ h : Fin k,
      ∃ V, U ≤ V ∧ V ≤ U + C * Nat.log2 (w.n + U) + C ∧
        ¬ (Hd R (rest V) h ∧ gp R (rest V) h = gp R (rest U) h ∧ Lone R (rest V) h ∧
          ∃ p fw j, tgt (rc R (rest V) h) = some (p, fw) ∧ Nb R (rest V) h p j))
    {V W L c : ℕ} {G : ℕ ×ₗ ℕ} {h : Fin k} (hV : w.n ≤ V) (hL : Nat.log2 (w.n + W) ≤ L)
    (hW : V + ((C + 1) * L + C + 6) ≤ W) (hP : Pre R W)
    (H : ∀ V', V ≤ V' → V' ≤ W → Hd R (rest V') h ∧ gp R (rest V') h = G ∧
      (rc R (rest V') h).pass = c ∧ ¬ Blocked R (rest V') h) : False := by
  have lg : ∀ a, a ≤ w.n + W → Nat.log2 a ≤ L := fun a ha => (log2_le ha).trans hL
  have l1 : Nat.log2 w.n ≤ L := lg _ (by omega)
  have eL : (C + 1) * L = C * L + L := by ring
  rw [eL] at hW
  have hVW : V ≤ W := by omega
  obtain ⟨V₁, a1, a2, a3⟩ := probe_time R h0 (U := V) hn (pre_le hP (by omega)) (H V le_rfl hVW).1
  have hP1 : Pre R (V₁ + 1) := pre_le hP (by omega)
  obtain ⟨b1, b2, b3, -⟩ := H V₁ a1 (by omega)
  obtain ⟨c1, c2, c3, -⟩ := H (V₁ + 1) (by omega) (by omega)
  have hpr : probing (rc R (9 * V₁ + 5) h) = false :=
    a3.resolve_left fun h1 => h1 ⟨b1, b2.trans (H V le_rfl hVW).2.1.symm⟩
  obtain ⟨F, hpos, hfr⟩ := fr_unit R h0 hP1
  have hhd : (rc R (9 * V₁ + 5) h).head = true := by
    have := (eqs_of hpos hfr).head h
    rw [b1.2] at this
    exact this.symm
  obtain ⟨p, fw, ht⟩ : ∃ p fw, tgt (rc R (9 * V₁ + 5) h) = some (p, fw) := by
    cases e : tgt (rc R (9 * V₁ + 5) h) with
    | some x => exact ⟨x.1, x.2, rfl⟩
    | none =>
      exfalso
      have h1 : (rc R (9 * V₁ + 5) h).pass = 1 ∧ (rc R (9 * V₁ + 5) h).pdone = false := by
        by_contra hc
        unfold tgt at e
        rw [ite_eq_right hc] at e
        split_ifs at e
      rw [probing_iff.mpr ⟨hhd, h1⟩] at hpr
      cases hpr
  have hp : p ≠ 0 := by
    rintro rfl
    have := ((token_move R h0 hP1 b1 c1 (c2.trans b2.symm)).2.1 fw ht).2
    omega
  have h1 := (hold R h0 hP1 b1 c1 (c2.trans b2.symm) hp ht).2
  have key : ∀ V', V₁ + 1 ≤ V' → V' ≤ W → tgt (rc R (rest V') h) = some (p, fw) := by
    intro V' hV'
    induction V', hV' using Nat.le_induction with
    | base => exact fun _ => h1
    | succ V' hV' ih =>
      intro hle
      obtain ⟨d1, d2, -⟩ := H V' (by omega) (by omega)
      obtain ⟨e1, e2, -⟩ := H (V' + 1) (by omega) hle
      exact (hold R h0 (pre_le hP hle) d1 e1 (e2.trans d2.symm) hp
        (probe_frame R h0 (pre_le hP (by omega)) d1 (ih (by omega)))).2
  have l2 : C * Nat.log2 (w.n + (V₁ + 1)) ≤ C * L := Nat.mul_le_mul_left C (lg _ (by omega))
  obtain ⟨V₂, d1, d2, d3⟩ := hC (V₁ + 1) (by omega) (pre_le hP (by omega)) h
  obtain ⟨e1, e2, -, e4⟩ := H V₂ (by omega) (by omega)
  obtain ⟨f1, f2, -⟩ := H (V₂ + 1) (by omega) (by omega)
  have hP2 : Pre R V₂ := pre_le hP (by omega)
  have ht2 := key V₂ d1 (by omega)
  have hlone := (hold R h0 (pre_le hP (by omega)) e1 f1 (f2.trans e2.symm) hp
    (probe_frame R h0 hP2 e1 ht2)).1
  refine d3 ⟨e1, e2.trans c2.symm, hlone, p, fw, ?_⟩
  by_contra hno
  have hno' : ¬ ∃ j, Nb R (rest V₂) h p j := fun ⟨j, hj⟩ => hno ⟨j, ht2, hj⟩
  cases fw with
  | true =>
    exact e4 ⟨e1, hlone, p, hp, tgt_le ((inv_rest R h0 hP2).bd h e1.1) ht2, ht2, hno'⟩
  | false =>
    have e := tgt_back ht2
    obtain ⟨j, hj, -⟩ := (tree_inv R h0 hP2).par h e1.1 (e ▸ hp)
    exact hno' ⟨j, e ▸ hj⟩

/-! ## The bound -/

/-- The arithmetic of the window. -/
theorem budget (c : ℕ) : ∃ K, ∀ n m, 2 ≤ n → n ≤ m →
    (6 * n + 2) * ((c + 1) * Nat.log2 (n + (m + K * (n * Nat.log2 (n + m)))) + c + 6) ≤
      K * (n * Nat.log2 (n + m)) := by
  obtain ⟨b, hb⟩ : ∃ b, b = c + 1 := ⟨_, rfl⟩
  refine ⟨2 ^ (2 * b + 10), fun n m hn hm => ?_⟩
  have hl1 : 1 ≤ Nat.log2 (n + m) := (Nat.le_log2 (by omega)).mpr (by omega)
  have hs : n + m < 2 ^ (Nat.log2 (n + m) + 1) := Nat.lt_log2_self
  have hls : Nat.log2 (n + m) ≤ n + m := by
    have h1 : 2 ^ Nat.log2 (n + m) ≤ n + m := Nat.log2_self_le (by omega)
    exact (Nat.lt_two_pow_self).le.trans h1
  generalize Nat.log2 (n + m) = l at *
  have hK1 : 1 ≤ 2 ^ (2 * b + 10) := Nat.one_le_two_pow
  have hL : Nat.log2 (n + (m + 2 ^ (2 * b + 10) * (n * l))) ≤ 2 * b + 12 + 2 * l := by
    have h1 : n * l ≤ (n + m) * (n + m) := Nat.mul_le_mul (by omega) hls
    have h2 : (n + m) * (n + m) < 2 ^ (l + 1) * 2 ^ (l + 1) := Nat.mul_lt_mul'' hs hs
    have h3 : n + m ≤ (n + m) * (n + m) := Nat.le_mul_of_pos_left _ (by omega)
    have h4 : n + (m + 2 ^ (2 * b + 10) * (n * l)) < 2 ^ (2 * b + 12 + 2 * l + 1) := by
      have e : 2 ^ (2 * b + 12 + 2 * l + 1) =
          2 * (2 ^ (2 * b + 10) * (2 ^ (l + 1) * 2 ^ (l + 1))) := by
        rw [← pow_add, ← pow_add, ← pow_succ']
        congr 1; omega
      rw [e]
      have h5 := Nat.mul_le_mul_left (2 ^ (2 * b + 10)) h1
      have h6 := Nat.mul_lt_mul_of_pos_left h2 (Nat.zero_lt_of_lt hK1)
      have h7 := Nat.mul_le_mul_right ((n + m) * (n + m)) hK1
      omega
    have := (Nat.log2_lt (by omega)).mpr h4
    omega
  have hT : (c + 1) * Nat.log2 (n + (m + 2 ^ (2 * b + 10) * (n * l))) + c + 6 ≤
      b * (2 * b + 20) * l := by
    have h1 := Nat.mul_le_mul_left b hL
    rw [← hb]
    have h2 : c + 6 ≤ b * 6 := by omega
    have h3 : b * (2 * b + 12 + 2 * l) + b * 6 = b * (2 * b + 18 + 2 * l) := by ring
    have h4 : 2 * b + 18 + 2 * l ≤ (2 * b + 20) * l := by nlinarith
    have h5 := Nat.mul_le_mul_left b h4
    rw [mul_assoc]
    omega
  have hB : 7 * (b * (2 * b + 20)) ≤ 2 ^ (2 * b + 10) := by
    have h1 : b < 2 ^ b := Nat.lt_two_pow_self
    have e : 2 ^ (2 * b + 10) = 1024 * (2 ^ b * 2 ^ b) := by rw [pow_add, two_mul, pow_add]; ring
    rw [e]
    have h2 : b * b ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul h1.le h1.le
    have h3 : b ≤ b * b := Nat.le_mul_self b
    nlinarith
  calc (6 * n + 2) * _ ≤ (7 * n) * (b * (2 * b + 20) * l) := Nat.mul_le_mul (by omega) hT
    _ = 7 * (b * (2 * b + 20)) * (n * l) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hB

theorem token_work : ∃ C : ℕ, ∀ (w : GraphAgentInstance) (k : ℕ) (R : PhaseRun tkRule w k),
    Start R → 2 ≤ w.n → ∀ U, Pre R U → ∀ g : ℕ ×ₗ ℕ,
    ∃ V, U ≤ V ∧ V ≤ U + C * (w.n * Nat.log2 (w.n + U)) + C ∧ (Pass3 R V ∨
      ∀ h, Hd R (rest V) h → gp R (rest V) h = g → Blocked R (rest V) h) := by
  obtain ⟨C, hC⟩ := lone_move
  obtain ⟨K, hK⟩ := budget C
  refine ⟨2 * K + 1, fun w k R h0 hn U hU g => ?_⟩
  by_contra hcon
  obtain ⟨m, hm⟩ : ∃ m, m = max w.n U := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = m + K * (w.n * Nat.log2 (w.n + m)) := ⟨_, rfl⟩
  have hEU : E ≤ U + (2 * K + 1) * (w.n * Nat.log2 (w.n + U)) + (2 * K + 1) := by
    have h1 : 1 ≤ Nat.log2 (w.n + U) := (Nat.le_log2 (by omega)).mpr (by omega)
    have h2 : Nat.log2 (w.n + m) ≤ 2 * Nat.log2 (w.n + U) := by
      have h3 : w.n + U < 2 ^ (Nat.log2 (w.n + U) + 1) := Nat.lt_log2_self
      have h4 : w.n + m < 2 ^ (Nat.log2 (w.n + U) + 2) := by
        rw [pow_succ]; omega
      have := (Nat.log2_lt (by omega)).mpr h4
      omega
    have h3 : K * (w.n * Nat.log2 (w.n + m)) ≤ K * (w.n * (2 * Nat.log2 (w.n + U))) :=
      Nat.mul_le_mul_left K (Nat.mul_le_mul_left _ h2)
    have h4 : w.n * 1 ≤ w.n * Nat.log2 (w.n + U) := Nat.mul_le_mul_left _ h1
    have h5 : K * (w.n * (2 * Nat.log2 (w.n + U))) = 2 * K * (w.n * Nat.log2 (w.n + U)) := by ring
    have h6 : (2 * K + 1) * (w.n * Nat.log2 (w.n + U)) =
      2 * K * (w.n * Nat.log2 (w.n + U)) + w.n * Nat.log2 (w.n + U) := by ring
    omega
  have H : ∀ V, U ≤ V → V ≤ E → ¬ Pass3 R V ∧
      ∃ h, Hd R (rest V) h ∧ gp R (rest V) h = g ∧ ¬ Blocked R (rest V) h := by
    intro V h1 h2
    refine ⟨fun h3 => hcon ⟨V, h1, h2.trans hEU, Or.inl h3⟩, ?_⟩
    by_contra h3
    refine hcon ⟨V, h1, h2.trans hEU, Or.inr fun h a b => ?_⟩
    by_contra h4
    exact h3 ⟨h, a, b, h4⟩
  have hP : Pre R (E + 1) := fun V hV => by
    rcases Nat.lt_or_ge V U with h1 | h1
    · exact hU V h1
    · exact (H V h1 (by omega)).1
  have hb := hK w.n m hn (by omega)
  rw [← hE] at hb
  obtain ⟨T, hT⟩ : ∃ T, T = (C + 1) * Nat.log2 (w.n + E) + C + 6 := ⟨_, rfl⟩
  rw [← hT] at hb
  have main : ∀ N V x, m ≤ V → V + (N + 1) * T ≤ E → Hd R (rest V) x → gp R (rest V) x = g →
      Pot R g V x N → False := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro V x hV hVE hx hg hPot
      have eT : (N + 1) * T = N * T + T := by ring
      have walk : ∀ d ≤ T, ∀ V', V ≤ V' → V' ≤ V + d → Hd R (rest V') x ∧ gp R (rest V') x = g ∧
          (rc R (rest V') x).pass = (rc R (rest V) x).pass ∧ Pot R g V' x N := by
        intro d
        induction d with
        | zero =>
          intro _ V' h1 h2
          obtain rfl : V' = V := by omega
          exact ⟨hx, hg, rfl, hPot⟩
        | succ d ihd =>
          intro hd V' h1 h2
          rcases Nat.lt_or_ge (V + d) V' with h3 | h3
          swap
          · exact ihd (by omega) V' h1 h3
          obtain rfl : V' = V + d + 1 := by omega
          obtain ⟨a, b, c, e⟩ := ihd (by omega) (V + d) (by omega) le_rfl
          obtain ⟨n3, y, y1, y2, -⟩ := H (V + d + 1) (by omega) (by omega)
          rcases pot_step R h0 (pre_le hP (by omega)) a b e y1 y2 (fun h4 => n3 ⟨y, y1, h4⟩) with
            ⟨rfl, h5, h6⟩ | ⟨N', h5, h6⟩
          · exact ⟨y1, y2, h5.trans c, h6⟩
          · refine (ih N' h5 (V + d + 1) y (by omega) ?_ y1 y2 h6).elim
            have := Nat.mul_le_mul_right T (Nat.succ_le_of_lt h5)
            have e2 : (N' + 1) * T = N'.succ * T := rfl
            omega
      refine prog R h0 hn (hC w k R h0 hn) (V := V) (W := V + T) (G := g) (h := x)
        (c := (rc R (rest V) x).pass)
        (L := Nat.log2 (w.n + E)) (by omega) (log2_le (by omega)) (by omega)
        (pre_le hP (by omega)) fun V' h1 h2 => ?_
      obtain ⟨a, b, c, -⟩ := walk T le_rfl V' h1 h2
      refine ⟨a, b, c, ?_⟩
      obtain ⟨-, y, y1, y2, y3⟩ := H V' (by omega) (by omega)
      rwa [hd_eq (inv_rest R h0 (pre_le hP (by omega))) a y1 (b.trans y2.symm)]
  obtain ⟨n3, x, x1, x2, -⟩ := H m (by omega) (by omega)
  have hp := pot_start R h0 (pre_le hP (by omega)) x1 fun h4 => n3 ⟨x, x1, h4⟩
  rw [x2] at hp
  have e : (6 * k + 1 + 1) * T = (6 * w.n + 2) * T := congrArg (fun a => (6 * a + 2) * T) R.hkn
  exact main _ m x le_rfl (by omega) x1 x2 hp

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSWork
