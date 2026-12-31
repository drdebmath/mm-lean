module

public import MobilityMatters.Survey.GrayHoleExploration.RingCoords
public import MobilityMatters.Survey.GrayHoleExploration.RingTour

@[expose] public section

/-!
# One round and the tour, for every protocol on the ring (hub task #6478)

The rows `Rows/RingF2fUpper` and `Rows/RingPebblesUpper` of `gray-hole-exploration` repeated these
declarations.  Here they are stated once, for any type `Q` of states with a coding `enc : Q → ℕ` and
a rule `rule : Q → View → Q × Action`; a row supplies its own coding and rule.

| Content | Lean name | Status |
|---|---|---|
| a protocol acts by a rule on coded states; the same for a run on an oriented ring | `Acts`, `Follows` | DEFINED |
| a property of the states kept by the rule holds in the run | `state_run` | PROVED |
| agent `i` is at a node in a state; it is also alive | `St`, `At`, `At.up`, `st_congr`, `at_congr` | DEFINED, PROVED |
| destruction happens at the active hole | `dead_at`, `not_up_active`, `dead_succ`, `alive_succ` | PROVED |
| an acting agent follows the rule | `res_eq`, `step`, `step_at` | PROVED |
| the other agents at a node | `mates_iff`, `ids_mem` | PROVED |
| the tour that avoids the hole visits every safe node again and again | `Tours`, `tour_run`, `tour_io` | DEFINED, PROVED |

No survey row is stated here.
-/

namespace MobilityMatters.Survey.GrayHoleExploration.RingUpperTour

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GrayHole
open MobilityMatters.Survey.GrayHoleExploration.RingCoords
open MobilityMatters.Survey.GrayHoleExploration.RingTour

variable {Q : Type}

/-- The protocol `P` acts on the coded states `enc q` by the rule `rule`. -/
def Acts (enc : Q → ℕ) (rule : Q → View → Q × Action) (P : Proto) : Prop :=
  ∀ q v, P.act (enc q) v = (enc (rule q v).1, (rule q v).2)

/-- A property of the states kept by the rule holds in the run. -/
theorem state_run {n D k : ℕ} {enc : Q → ℕ} {rule : Q → View → Q × Action} {E : Env n D k}
    (hA : Acts enc rule E.P) {c0 : Config n k} {P : Q → Prop}
    (hP : ∀ q v, P q → P (rule q v).1) {i : Fin k} (h0 : ∃ q, c0.state i = enc q ∧ P q) :
    ∀ t, ∃ q, (E.run c0 t).state i = enc q ∧ P q := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    obtain ⟨q, hq, hw⟩ := ih
    show ∃ q, (if E.honestUp t (E.run c0 t) i = true then (E.res t (E.run c0 t) i).1
      else (E.run c0 t).state i) = enc q ∧ P q
    split_ifs
    · exact ⟨_, by unfold Env.res; rw [hq, hA], hP q (E.view t (E.run c0 t) i) hw⟩
    · exact ⟨q, hq, hw⟩

/-- The agents of `E` are honest and follow the rule `rule` on an oriented ring. -/
structure Follows {n D : ℕ} (enc : Q → ℕ) (rule : Q → View → Q × Action) (E : Env n D 3) :
    Prop where
  hn : 3 ≤ n
  ring : OrientedRing E.G
  noByz : E.B = ∅
  acts : Acts enc rule E.P

/-- The states `tour m` of the rule go back and forth on `n - 1` nodes. -/
def Tours (n : ℕ) (rule : Q → View → Q × Action) (tour : ℕ → Q) : Prop :=
  ∀ m v, rule (tour m) v = (tour ((m + 1) % (2 * (n - 2))), if m < n - 2 then go 1 else go 0)

section Run

variable {n D : ℕ} [NeZero n] {E : Env n D 3} {c0 : Config n 3} {H : ℕ}
  {enc : Q → ℕ} {rule : Q → View → Q × Action}

/-- At the start of round `t` agent `i` is at `nd H z` in the state `q` (possibly destroyed). -/
def St (enc : Q → ℕ) (E : Env n D 3) (c0 : Config n 3) (H t : ℕ) (i : Fin 3) (q : Q) (z : ℕ) :
    Prop :=
  (E.run c0 t).state i = enc q ∧ (E.run c0 t).pos i = nd H z

/-- At the start of round `t` agent `i` is alive at `nd H z` in the state `q`. -/
def At (enc : Q → ℕ) (E : Env n D 3) (c0 : Config n 3) (H t : ℕ) (i : Fin 3) (q : Q) (z : ℕ) :
    Prop :=
  (E.run c0 t).alive i = true ∧ St enc E c0 H t i q z

/-- An agent that is alive at a node other than the hole acts. -/
theorem At.up {t : ℕ} {i : Fin 3} {q : Q} {z : ℕ} (h : At enc E c0 H t i q z)
    (hz : (nd H z : Fin n) ≠ E.g) : Up E c0 t i :=
  up_of_safe h.1 (by rw [h.2.2]; exact hz)

omit [NeZero n] in
/-- An agent that is destroyed at the start of a round is at the active hole. -/
theorem dead_at (C : Follows enc rule E) {t : ℕ} {i : Fin 3} (ha : (E.run c0 t).alive i = true)
    (hu : ¬ Up E c0 t i) : (E.run c0 t).pos i = E.g ∧ E.active t = true := by
  have hB : i ∉ E.B := by simp [C.noByz]
  by_contra hc
  apply hu
  by_cases h1 : (E.run c0 t).pos i = E.g
  · have h2 : E.active t = false := by
      by_contra h
      exact hc ⟨h1, by simpa using h⟩
    simp [Up, Env.up, ha, h2]
  · exact up_of_safe ha h1

omit [NeZero n] in
/-- At an active hole no agent acts. -/
theorem not_up_active (C : Follows enc rule E) {t : ℕ} {i : Fin 3} (hp : (E.run c0 t).pos i = E.g)
    (hact : E.active t = true) : ¬ Up E c0 t i := by
  simp [Up, Env.up, hp, hact, C.noByz]

omit [NeZero n] in
/-- An agent destroyed in its move enters the active hole. -/
theorem dead_succ (C : Follows enc rule E) {t : ℕ} {i : Fin 3} (hu : Up E c0 t i)
    (hd : ¬ (E.run c0 (t + 1)).alive i = true) :
    (E.run c0 (t + 1)).pos i = E.g ∧ E.active t = true := by
  have hu' : E.up t (E.run c0 t) i = true := hu
  have hB : i ∉ E.B := by simp [C.noByz]
  have hp : (E.run c0 (t + 1)).pos i = (E.dest t (E.run c0 t) i).1 := by
    show (if E.up t (E.run c0 t) i = true then _ else _) = _
    rw [ite_eq_left hu']
  have hd' : ¬ (E.up t (E.run c0 t) i &&
    (decide (i ∈ E.B) || !E.active t || decide ((E.dest t (E.run c0 t) i).1 ≠ E.g))) = true := hd
  rw [hp]
  simpa [hu', hB, and_comm] using hd'

omit [NeZero n] in
/-- An acting agent that does not end in the hole survives. -/
theorem alive_succ (C : Follows enc rule E) {t : ℕ} {i : Fin 3} (hu : Up E c0 t i)
    (hp : (E.run c0 (t + 1)).pos i ≠ E.g) : (E.run c0 (t + 1)).alive i = true := by
  by_contra h
  exact hp (dead_succ C hu h).1

omit [NeZero n] in
/-- The response of the protocol is the rule applied to the state and the view. -/
theorem res_eq (C : Follows enc rule E) {t : ℕ} {i : Fin 3} {q : Q}
    (hq : (E.run c0 t).state i = enc q) :
    E.res t (E.run c0 t) i = (enc (rule q (V E c0 t i)).1, (rule q (V E c0 t i)).2) := by
  unfold Env.res
  rw [hq, C.acts]
  rfl

/-- An acting agent follows the rule. -/
theorem step (C : Follows enc rule E) {t : ℕ} {i : Fin 3} {q q' : Q} {a : Action} {z z' : ℕ}
    (hu : Up E c0 t i) (h : St enc E c0 H t i q z) (hr : rule q (V E c0 t i) = (q', a))
    (hz : (moveTo E.G (nd H z) ((E.run c0 t).entry i) a.move).1 = nd H z') :
    St enc E c0 H (t + 1) i q' z' := by
  have hu' : E.up t (E.run c0 t) i = true := hu
  have hB : i ∉ E.B := by simp [C.noByz]
  have hres := res_eq C h.1
  rw [hr] at hres
  constructor
  · show (if E.honestUp t (E.run c0 t) i = true then _ else _) = _
    rw [ite_eq_left (by simp [Env.honestUp, hu', hB]), hres]
  · show (if E.up t (E.run c0 t) i = true then _ else _) = _
    rw [ite_eq_left hu']
    unfold Env.dest
    rw [ite_eq_right hB, hres, h.2]
    exact hz

/-- An agent that acts on safe nodes stays alive. -/
theorem step_at (C : Follows enc rule E) {t : ℕ} {i : Fin 3} {q q' : Q} {a : Action} {z z' : ℕ}
    (h : At enc E c0 H t i q z) (hs : (nd H z : Fin n) ≠ E.g) (hs' : (nd H z' : Fin n) ≠ E.g)
    (hr : rule q (V E c0 t i) = (q', a))
    (hz : (moveTo E.G (nd H z) ((E.run c0 t).entry i) a.move).1 = nd H z') :
    At enc E c0 H (t + 1) i q' z' := by
  have h1 := step C (h.up hs) h.2 hr hz
  exact ⟨alive_succ C (h.up hs) (by rw [h1.2]; exact hs'), h1⟩

/-- `St` depends on the coordinate only through its node. -/
theorem st_congr {t z z' : ℕ} {i : Fin 3} {q : Q} (h : St enc E c0 H t i q z)
    (hz : (nd H z : Fin n) = nd H z') : St enc E c0 H t i q z' := ⟨h.1, h.2.trans hz⟩

/-- `At` depends on the coordinate only through its node. -/
theorem at_congr {t z z' : ℕ} {i : Fin 3} {q : Q} (h : At enc E c0 H t i q z)
    (hz : (nd H z : Fin n) = nd H z') : At enc E c0 H t i q z' := ⟨h.1, st_congr h.2 hz⟩

/-! ### The other agents at a node -/

omit [NeZero n] in
/-- The mates of an agent: the other acting agents at its node, with their messages. -/
theorem mates_iff (C : Follows enc rule E) {t : ℕ} {i : Fin 3} {p : ℕ × ℕ} :
    p ∈ (V E c0 t i).mates ↔ ∃ j, j ≠ i ∧ Up E c0 t j ∧
      (E.run c0 t).pos j = (E.run c0 t).pos i ∧ p = (j.val, E.P.say ((E.run c0 t).state j)) := by
  show p ∈ E.mates t (E.run c0 t) i ↔ _
  unfold Env.mates
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨j, -, hj⟩
    split_ifs at hj with hc
    refine ⟨j, hc.1, hc.2.1, hc.2.2, ?_⟩
    simpa [Env.sayOf, C.noByz, eq_comm] using hj
  · rintro ⟨j, h1, h2, h3, rfl⟩
    refine ⟨j, List.mem_finRange j, ?_⟩
    rw [ite_eq_left ⟨h1, h2, h3⟩]
    simp [Env.sayOf, C.noByz]

omit [NeZero n] in
/-- The identifier of an acting agent at the same node is seen. -/
theorem ids_mem (C : Follows enc rule E) {t : ℕ} {i j : Fin 3} (hji : j ≠ i) (hu : Up E c0 t j)
    (hp : (E.run c0 t).pos j = (E.run c0 t).pos i) :
    j.val ∈ (V E c0 t i).mates.map Prod.fst :=
  List.mem_map.2 ⟨_, (mates_iff C).2 ⟨j, hji, hu, hp, rfl⟩, rfl⟩

/-! ### The tour of an agent that avoids a node -/

/-- An agent on the tour stays on it. -/
theorem tour_run (C : Follows enc rule E) {tour : ℕ → Q} (hT : Tours n rule tour)
    {δ t m0 : ℕ} {i : Fin 3} (hg : nd H δ = E.g)
    (hm0 : m0 < 2 * (n - 2)) (h : At enc E c0 H t i (tour m0) (tz n δ m0)) :
    ∀ s, At enc E c0 H (t + s) i (tour ((m0 + s) % (2 * (n - 2))))
      (tz n δ ((m0 + s) % (2 * (n - 2)))) := by
  have hn := C.hn
  have hsafe : ∀ z, δ < z → z < δ + n → (nd H z : Fin n) ≠ E.g := by
    intro z h1 h2 h3
    have := nd_inj (hg.trans h3.symm) (by omega) (by omega)
    omega
  intro s
  induction s with
  | zero =>
    simp only [Nat.add_zero, Nat.mod_eq_of_lt hm0]
    exact h
  | succ s ih =>
    have hlt := Nat.mod_lt (m0 + s) (show 0 < 2 * (n - 2) by omega)
    have hnext : (m0 + (s + 1)) % (2 * (n - 2)) =
        ((m0 + s) % (2 * (n - 2)) + 1) % (2 * (n - 2)) := by
      rw [Nat.mod_add_mod, Nat.add_assoc]
    rw [hnext]
    obtain ⟨m, hm'⟩ : ∃ m, (m0 + s) % (2 * (n - 2)) = m := ⟨_, rfl⟩
    rw [hm'] at ih hlt ⊢
    clear hnext hm'
    by_cases hm : m < n - 2
    · have h1 : (m + 1) % (2 * (n - 2)) = m + 1 := Nat.mod_eq_of_lt (by omega)
      have hz : tz n δ m = tz n δ (m + 1) + 1 := by unfold tz; split_ifs <;> omega
      have hb : δ < tz n δ (m + 1) ∧ tz n δ (m + 1) + 1 < δ + n := by
        unfold tz; split_ifs <;> omega
      rw [hz] at ih
      have := step_at C ih (hsafe _ (by omega) (by omega)) (hsafe _ (by omega) (by omega))
        (q' := tour ((m + 1) % (2 * (n - 2)))) (a := go 1)
        (by rw [hT, ite_eq_left hm]) (move_bwd C.ring _ _ _)
      rw [h1] at this ⊢
      exact this
    · have hz : tz n δ ((m + 1) % (2 * (n - 2))) = tz n δ m + 1 := by
        by_cases h2 : m + 1 = 2 * (n - 2)
        · rw [h2, Nat.mod_self]
          unfold tz
          split_ifs <;> omega
        · rw [Nat.mod_eq_of_lt (by omega)]
          unfold tz
          split_ifs <;> omega
      have hb : δ < tz n δ m ∧ tz n δ m + 1 < δ + n := by
        unfold tz; split_ifs <;> omega
      rw [hz]
      exact step_at C ih (hsafe _ (by omega) (by omega)) (hsafe _ (by omega) (by omega))
        (a := go 0) (by rw [hT, ite_eq_right hm]) (move_fwd C.ring _ _ _)

/-- The tour visits every safe node again and again. -/
theorem tour_io (C : Follows enc rule E) {tour : ℕ → Q} (hT : Tours n rule tour)
    {δ t m z : ℕ} {i : Fin 3} (hg : nd H δ = E.g)
    (hm : m < 2 * (n - 2)) (h : At enc E c0 H t i (tour m) z)
    (hz : (nd H z : Fin n) = nd H (tz n δ m)) : Explored E c0 := by
  have hn := C.hn
  intro y hy T
  obtain ⟨x, h1, h2, h3⟩ := nd_surj H δ y
  have hx : δ ≠ x := by
    rintro rfl
    exact hy (h3.symm.trans hg)
  have hr := tour_run C hT hg hm (at_congr h hz)
    (2 * (n - 2) - m + (δ + n - 1 - x + 2 * (n - 2) * T))
  rw [show m + (2 * (n - 2) - m + (δ + n - 1 - x + 2 * (n - 2) * T)) =
    δ + n - 1 - x + 2 * (n - 2) * (T + 1) by rw [Nat.mul_add]; omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at hr
  have hT : T ≤ 2 * (n - 2) * T := Nat.le_mul_of_pos_left T (by omega)
  refine ⟨_, ?_, i, hr.1, ?_⟩
  · omega
  · rw [hr.2.2, ← h3]
    congr 1
    unfold tz
    split_ifs <;> omega

end Run

end MobilityMatters.Survey.GrayHoleExploration.RingUpperTour
