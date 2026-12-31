module

public import MobilityMatters.Formalization.Claims.DecidingAgents.Verification
public import MobilityMatters.Survey.DecidingAgents.Proofs
public import MobilityMatters.Survey.DecidingAgents.LoneAgent

@[expose] public section

/-!
# Deciding agents, variant `verification`: `teamsize` is in neither `MAV` nor `co-MAV` (hub task 6905)

Source: [Bampas2018Mobile] (Bampas & Ilcinkas, "On Mobile Agent Verifiable Problems", HAL version,
printed pages): Definition 5, p.9 (`MAV`, and `co-X`); Table 2, p.10 (`teamsize`); Proposition 7
with its proof and footnote 3, p.23.

| row | source | Lean | status |
|---|---|---|---|
| lower bound 0 (time: impossible) | Prop. 7, p.23, `teamsize ∉ MAV ∪ co-MAV` | `obligation_lb_Bampas2018Mobile_verification_0` | PROVED |
| optimality, memory (impossible) | the same statement as the lower bound | `obligation_optimal_memory_verification` | PROVED |
| optimality, time (impossible) | Prop. 7, p.23, `teamsize ∉ MAV` | `obligation_optimal_time_verification` | PROVED |
| `teamsize ∈ Δ01` | Prop. 7, p.23 | none | NOT STATED (report-only: computability is outside the model) |
| open 0 (identifier-dependent certificates) | §8, p.33 | none here | not treated in this file |

The rows are closed propositions over `axes_verification`: they do not read the model `M`, and they
are proved here for every `M` that carries the assumptions of the variant.

## The argument (p.23)

* A lone agent with input `m` on the ring `C₃` (`loneOnRing3 m`; port `0` forward, port `1`
  backward) is a yes-instance, so for some certificate `y` it accepts, whatever its identifier:
  after `T₀` rounds with identifier `0` and after `T₁` rounds with identifier `1`.
* Let `T = max T₀ T₁`. The truncated views of a node of the ring are paths, and joined by an edge
  they form a path (footnote 3). Here it is the path of `4T + 6` nodes, with an agent at the node
  `T + 1` and an agent at the node `3T + 4` (`gluedPath`), both with input `m` and certificate `y`.
* Invariant (`glued_simulation`): for `T` rounds each agent has the state, the entry port and the
  decision of the lone agent with its identifier, and is within `t` of its start after `t` rounds.
  So it is at an inner node (degree two, as on the ring), and the two agents never meet.
* So both agents accept, and decisions are final (`dec_mono`): nobody rejects. A verifier has to
  reject if the two agents form a no-instance (`not_mav_of_lone_glued`).
* `m = 1` gives `teamsize ∉ MAV`; `m = 2` gives the same for the complement, `teamsize ∉ co-MAV`.

## Differences from the paper's proof

* The paper gives the joining edge the port number `2` at both ends. The port graphs of the engine
  number the ports of a node `0, …, deg - 1`, so the joining edge carries the ports `0` and `1` of
  the consistently labelled path. No agent reaches an end of the path within `T` rounds.
* Both truncated views have the same depth, from the larger of the two times.
* Programs are arbitrary functions with unbounded state, a superset of the paper's Turing machines,
  and agents may move after they decide; the impossibility is at least the paper's.

Non-vacuity: `MAV` holds over the same axes for the non-trivial problem `allempty` and for the
complement of its complement (`verification_allempty_MAV`, `verification_allempty_compl_coMAV`).
-/

namespace MobilityMatters.Survey.DecidingAgents.RowsVerification

open MobilityMatters.Formalization
open MobilityMatters.Assemble.DecidingAgents
open MobilityMatters.Survey.DecidingAgents.Models
open MobilityMatters.Survey.DecidingAgents.Proofs

/-! ## The two agents on the path -/

/-- The start node of the agent `i` on the path of `4T + 6` nodes: `T + 1` for the agent `0` and
`3T + 4` for the agent `1`. -/
def gluedStart (T : ℕ) (i : Fin 2) : ℕ := if i = 0 then T + 1 else 3 * T + 4

/-- Both start nodes are at distance at least `T + 1` from the ends of the path. -/
theorem gluedStart_bounds (T : ℕ) (i : Fin 2) :
    T + 1 ≤ gluedStart T i ∧ gluedStart T i ≤ 3 * T + 4 := by
  unfold gluedStart; split_ifs <;> omega

/-- The two start nodes are at distance `2T + 3`. -/
theorem gluedStart_apart (T : ℕ) {i j : Fin 2} (h : j ≠ i) :
    gluedStart T i + (2 * T + 3) = gluedStart T j ∨
      gluedStart T j + (2 * T + 3) = gluedStart T i := by
  fin_cases i <;> fin_cases j <;> simp [gluedStart] at h ⊢ <;> omega

/-- **The two joined truncated views** ([Bampas2018Mobile], p.23 and footnote 3): the path of
`4T + 6` nodes with two agents, both with the input `natBits m`. -/
def gluedPath (T m : ℕ) : Config where
  g := pathG (4 * T + 6)
  k := 2
  start i := ⟨gluedStart T i, by
    have := gluedStart_bounds T i
    show gluedStart T i < 4 * T + 6
    omega⟩
  inputs _ := natBits m

/-- The path with the two agents is a well-formed configuration of the variant. -/
theorem gluedPath_wf (T m : ℕ) : VerifyWF axes_verification (gluedPath T m) :=
  ⟨pathG_valid (by omega), LoneAgent.pathG_simple (by omega), pathG_connected (by omega),
    show 1 ≤ 2 by decide⟩

/-! ## The simulation -/

/-- An agent that shares its node with no other agent sees the degree, its entry port and nobody. -/
theorem view_alone (c : Config) (s : Fin c.k → AState c.g.n) (i : Fin c.k)
    (h : ∀ j, j ≠ i → (s j).node ≠ (s i).node) :
    viewOf c s i = ⟨c.g.deg (s i).node, (s i).entry, 0⟩ := by
  classical
  unfold viewOf
  congr 1
  have : (Finset.univ.filter fun j : Fin c.k => j ≠ i ∧ (s j).node = (s i).node) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_and]
    exact h j
  rw [this]; rfl

/-- **One move at an inner node of the path and on the ring**: the same action gives the same state,
entry port and decision, and the agent on the path moves by at most one node. -/
theorem move_path_ring {L : ℕ} (a : AState (pathG L).n) (b : AState ring3.n)
    (h1 : 1 ≤ a.node.val) (h2 : a.node.val + 2 < L) (hdec : a.dec = b.dec)
    (st : ℕ) (mv : Option ℕ) (out : Option Bool) :
    (moveAgent (pathG L) a st mv out).st = (moveAgent ring3 b st mv out).st ∧
      (moveAgent (pathG L) a st mv out).entry = (moveAgent ring3 b st mv out).entry ∧
      (moveAgent (pathG L) a st mv out).dec = (moveAgent ring3 b st mv out).dec ∧
      a.node.val ≤ (moveAgent (pathG L) a st mv out).node.val + 1 ∧
      (moveAgent (pathG L) a st mv out).node.val ≤ a.node.val + 1 := by
  have hdeg : (pathG L).deg a.node = 2 := by
    show degN L a.node.val = 2
    unfold degN
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rcases mv with _ | p
  · rw [moveAgent_none, moveAgent_none]
    exact ⟨rfl, rfl, by rw [hdec], Nat.le_succ _, Nat.le_succ _⟩
  · by_cases hp : p < 2
    · rw [moveAgent_some_lt _ _ _ _ _ (show p < (pathG L).deg a.node by rw [hdeg]; exact hp),
        moveAgent_some_lt _ _ _ _ _ (show p < ring3.deg b.node from hp)]
      have hn : nbrN L a.node.val p = if p = 0 then a.node.val + 1 else a.node.val - 1 := by
        unfold nbrN; rw [ite_eq_right (by omega)]
      have hb : backN L a.node.val p = if p = 0 then 1 else 0 := by
        unfold backN
        rw [ite_eq_right (show ¬ a.node.val + 1 = L by omega),
          ite_eq_right (show ¬ a.node.val + 2 = L by omega)]
      refine ⟨rfl, congrArg some hb, by rw [hdec], ?_, ?_⟩
      · show a.node.val ≤ nbrN L a.node.val p + 1
        rw [hn]; split_ifs <;> omega
      · show nbrN L a.node.val p ≤ a.node.val + 1
        rw [hn]; split_ifs <;> omega
    · rw [moveAgent_some_ge _ _ _ _ _ (show ¬ p < (pathG L).deg a.node by rw [hdeg]; exact hp),
        moveAgent_some_ge _ _ _ _ _ (show ¬ p < ring3.deg b.node from hp)]
      exact ⟨rfl, rfl, by rw [hdec], Nat.le_succ _, Nat.le_succ _⟩

/-- **Each of the two agents runs as if alone** ([Bampas2018Mobile], Proposition 1 as used on p.23):
for `T` rounds the agent `i` on the path has the state, the entry port and the decision of the lone
agent on the ring with the same identifier, input and certificate, and it is within `t` of its
start after `t` rounds. -/
theorem glued_simulation (prog : Program) (T m : ℕ) (y : List Bool) (ids : Fin 2 → ℕ) :
    ∀ t, t ≤ T → ∀ i : Fin 2,
      (vrun axes_verification prog (gluedPath T m) (fun _ => y) ids t i).st =
          (vrun axes_verification prog (loneOnRing3 m) (fun _ => y) (fun _ => ids i) t
            (0 : Fin 1)).st ∧
        (vrun axes_verification prog (gluedPath T m) (fun _ => y) ids t i).entry =
          (vrun axes_verification prog (loneOnRing3 m) (fun _ => y) (fun _ => ids i) t
            (0 : Fin 1)).entry ∧
        (vrun axes_verification prog (gluedPath T m) (fun _ => y) ids t i).dec =
          (vrun axes_verification prog (loneOnRing3 m) (fun _ => y) (fun _ => ids i) t
            (0 : Fin 1)).dec ∧
        gluedStart T i ≤
          (vrun axes_verification prog (gluedPath T m) (fun _ => y) ids t i).node.val + t ∧
        (vrun axes_verification prog (gluedPath T m) (fun _ => y) ids t i).node.val ≤
          gluedStart T i + t := by
  intro t
  induction t with
  | zero => exact fun _ i => ⟨rfl, rfl, rfl, le_refl _, le_refl _⟩
  | succ t ih =>
    intro ht i
    have IH := ih (by omega)
    obtain ⟨hst, hen, hdec, hlo, hhi⟩ := IH i
    have hbd := gluedStart_bounds T i
    set s := vrun axes_verification prog (gluedPath T m) (fun _ => y) ids t with hs
    set r := vrun axes_verification prog (loneOnRing3 m) (fun _ => y) (fun _ => ids i) t with hr
    have hvP : viewOf (certConfig (gluedPath T m) (fun _ => y)) s i = ⟨2, (s i).entry, 0⟩ := by
      have hd : degN (4 * T + 6) (s i).node.val = 2 := by
        unfold degN
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      refine (view_alone (certConfig (gluedPath T m) (fun _ => y)) s i ?_).trans
        (congrArg (fun d => View.mk d (s i).entry 0) hd)
      · intro j hj h
        have hv : (s j).node.val = (s i).node.val := congrArg Fin.val h
        obtain ⟨-, -, -, hlo', hhi'⟩ := IH j
        rcases gluedStart_apart T hj with h' | h' <;> omega
    have hvR : viewOf (certConfig (loneOnRing3 m) (fun _ => y)) r (0 : Fin 1) =
        ⟨2, (r (0 : Fin 1)).entry, 0⟩ := view_single _ rfl r _
    have hP : vrun axes_verification prog (gluedPath T m) (fun _ => y) ids (t + 1) i =
        moveAgent (pathG (4 * T + 6)) (s i)
          (prog.step (s i).st (viewOf (certConfig (gluedPath T m) (fun _ => y)) s i)).1
          (prog.step (s i).st (viewOf (certConfig (gluedPath T m) (fun _ => y)) s i)).2.1
          (prog.step (s i).st (viewOf (certConfig (gluedPath T m) (fun _ => y)) s i)).2.2 := rfl
    have hR : vrun axes_verification prog (loneOnRing3 m) (fun _ => y) (fun _ => ids i) (t + 1)
          (0 : Fin 1) =
        moveAgent ring3 (r (0 : Fin 1))
          (prog.step (r (0 : Fin 1)).st
            (viewOf (certConfig (loneOnRing3 m) (fun _ => y)) r (0 : Fin 1))).1
          (prog.step (r (0 : Fin 1)).st
            (viewOf (certConfig (loneOnRing3 m) (fun _ => y)) r (0 : Fin 1))).2.1
          (prog.step (r (0 : Fin 1)).st
            (viewOf (certConfig (loneOnRing3 m) (fun _ => y)) r (0 : Fin 1))).2.2 := rfl
    rw [hvP, hst, hen] at hP
    rw [hvR] at hR
    rw [hP, hR]
    obtain ⟨e1, e2, e3, e4, e5⟩ := move_path_ring (L := 4 * T + 6) (s i) (r (0 : Fin 1))
      (by omega) (by omega) hdec
      (prog.step (r (0 : Fin 1)).st ⟨2, (r (0 : Fin 1)).entry, 0⟩).1
      (prog.step (r (0 : Fin 1)).st ⟨2, (r (0 : Fin 1)).entry, 0⟩).2.1
      (prog.step (r (0 : Fin 1)).st ⟨2, (r (0 : Fin 1)).entry, 0⟩).2.2
    exact ⟨e1, e2, e3, by omega, by omega⟩

/-! ## The impossibility -/

/-- **The gluing argument** ([Bampas2018Mobile], proof of Proposition 7, p.23): no program verifies a
problem that holds for a lone agent with input `m` on the ring and fails for two agents with input
`m` on every path `gluedPath T m`. -/
theorem not_mav_of_lone_glued (P : Problem) (m : ℕ) (hyes : P.1 (loneOnRing3 m))
    (hno : ∀ T, ¬ P.1 (gluedPath T m)) : ¬ ∃ prog, MAV axes_verification P prog := by
  rintro ⟨prog, h⟩
  obtain ⟨y, hy⟩ := (h _ (loneOnRing3_wf m)).1 hyes
  have hy0 : y = fun _ => y (0 : Fin 1) := by
    funext i
    exact congrArg y (Subsingleton.elim (α := Fin 1) i 0)
  rw [hy0] at hy
  generalize y (0 : Fin 1) = z at hy
  -- the lone agent with the identifier `d` accepts by some round
  have acc : ∀ d : ℕ, ∃ t, (vrun axes_verification prog (loneOnRing3 m) (fun _ => z)
      (fun _ => d) t (0 : Fin 1)).dec = some true := by
    intro d
    obtain ⟨hdecides, hall⟩ := hy (fun _ => d)
      (fun i j _ => Subsingleton.elim (α := Fin 1) i j)
    obtain ⟨t, ht⟩ := hdecides (0 : Fin 1)
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 ht
    exact ⟨t, by rw [hb, hall _ t b hb]⟩
  obtain ⟨T0, h0⟩ := acc 0
  obtain ⟨T1, h1⟩ := acc 1
  let ids : Fin 2 → ℕ := fun i => i.val
  obtain ⟨-, i, t, hrej⟩ := (h _ (gluedPath_wf (max T0 T1) m)).2 (hno _) (fun _ => z) ids
    Fin.val_injective
  change Fin 2 at i
  -- each of the two agents has accepted by round `max T0 T1`
  have lone : (vrun axes_verification prog (loneOnRing3 m) (fun _ => z) (fun _ => ids i)
      (max T0 T1) (0 : Fin 1)).dec = some true := by
    have mono : ∀ d s, (vrun axes_verification prog (loneOnRing3 m) (fun _ => z) (fun _ => d) s
        (0 : Fin 1)).dec = some true → s ≤ max T0 T1 →
        (vrun axes_verification prog (loneOnRing3 m) (fun _ => z) (fun _ => d) (max T0 T1)
          (0 : Fin 1)).dec = some true := by
      intro d s hs hle
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hle
      rw [he]
      exact dec_mono prog _ _ _ s _ true hs e
    have hi : ids i = 0 ∨ ids i = 1 := by
      have : i.val < 2 := i.isLt
      show i.val = 0 ∨ i.val = 1
      omega
    rcases hi with hi | hi <;> rw [hi]
    · exact mono 0 T0 h0 (le_max_left _ _)
    · exact mono 1 T1 h1 (le_max_right _ _)
  have both := (glued_simulation prog (max T0 T1) m z ids _ le_rfl i).2.2.1.trans lone
  -- decisions are final, so the agent that rejects has also accepted
  have e1 := dec_mono prog _ _ _ _ _ true both t
  have e2 := dec_mono prog _ _ _ _ _ false hrej (max T0 T1)
  rw [Nat.add_comm t] at e2
  exact absurd (e1.symm.trans e2) (by simp)

/-- **`teamsize ∉ MAV`** ([Bampas2018Mobile], Proposition 7, p.23): input `1`. -/
theorem teamsize_not_MAV : ¬ ∃ prog, MAV axes_verification teamsize prog := by
  refine not_mav_of_lone_glued teamsize 1 teamsize_yes fun T h => ?_
  have e : natBits 1 = natBits 2 := h (0 : Fin 2)
  exact absurd (natBits_injective e) (by decide)

/-- **`teamsize ∉ co-MAV`** ([Bampas2018Mobile], Proposition 7, p.23): input `2`. -/
theorem teamsize_not_coMAV : ¬ ∃ prog, MAV axes_verification teamsize.compl prog :=
  not_mav_of_lone_glued teamsize.compl 2 teamsize_no fun _ h => h fun _ => rfl

/-! ## The rows -/

/-- **[Bampas2018Mobile], Proposition 7, p.23** (lower bound 0): `teamsize` is in neither `MAV` nor
`co-MAV`. The row does not read `M`; it holds for every `M`. -/
theorem obligation_lb_Bampas2018Mobile_verification_0 (M : Model)
    (h : M.assumptions = Claims.deciding_agents.assumptions_verification) :
    Claims.deciding_agents.obligation_lb_Bampas2018Mobile_verification_0 M h :=
  ⟨teamsize_not_MAV, teamsize_not_coMAV⟩

/-- **Optimality of the memory: impossible** ([Bampas2018Mobile], Proposition 7, p.23), the same
statement as the lower bound. The row does not read `M`; it holds for every `M`. -/
theorem obligation_optimal_memory_verification (M : Model)
    (h : M.assumptions = Claims.deciding_agents.assumptions_verification) :
    Claims.deciding_agents.obligation_optimal_memory_verification M h :=
  ⟨teamsize_not_MAV, teamsize_not_coMAV⟩

/-- **Optimality of the time: impossible** ([Bampas2018Mobile], Proposition 7, p.23):
`teamsize ∉ MAV`. The row does not read `M`; it holds for every `M`. -/
theorem obligation_optimal_time_verification (M : Model)
    (h : M.assumptions = Claims.deciding_agents.assumptions_verification) :
    Claims.deciding_agents.obligation_optimal_time_verification M h :=
  teamsize_not_MAV

end MobilityMatters.Survey.DecidingAgents.RowsVerification
