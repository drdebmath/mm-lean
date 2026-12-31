module

public import MobilityMatters.Assemble.Matter.ObjectView
public import MobilityMatters.Survey.LeaderElectionAmoebots.Goal

@[expose] public section

/-!
# Terminating leader election over the object-aware engine (task #144 split, task 273 C2)

Readings for [Dufoulon2021Efficient] (§2 pp.6-9, Thm 41 p.41) and [Emek2019Deterministic]
(§1.1.4 p.7, Thm 13 p.23): terminal states, the irrevocable goal at the same witness time,
connectivity at the start and at that time only (N4, Dufoulon p.8), and the measures
`L_out` (outer-boundary particles of the start) and `D` (diameter of the induced start
shape, p.8). The half-turn pair (#274 C3/F1) is the regression example.

| Item | Lean name | Status |
|---|---|---|
| election run, terminal states, terminating goal | `electionRun`, `Terminal`, `TerminatedAt` | DEFINED |
| the goal gives `GoalIrrevocable` | `terminatedAt_irrevocable` | PROVED |
| terminal configurations never change | `terminatedAt_stable` (via `step_quiet`, `step_terminal`) | PROVED |
| `L_out`, `D` | `outerBoundary`, `Lout`, `shapeDiameter` | DEFINED |
| measure sanity on a line | `Lout_line`, `shapeDiameter_line` (via `not_hole_above`, `walk_fst_le`, `line_ediam_le`, `connected_line`) | PROVED |
| S1/S2 | `election_sanity_meets`, `election_sanity_fails` | PROVED |
| half-turn regression | `halfTurn_elects` (via `view_reads_memory`/`halfTurn_views`) | PROVED |
-/

namespace MobilityMatters.Assemble.Matter.ObjectView.Election

open MobilityMatters.Matter
open MobilityMatters.Matter.Ports
open MobilityMatters.Assemble.Matter.ObjectView
open MobilityMatters.Survey.LeaderElectionAmoebots

/-- The election run read off an engine run by a leader readout of the memory. -/
def electionRun {ι Q : Type*} (isLeader : Q → Prop) (r : ℕ → Config ι Q) : ElectionRun ι :=
  ⟨fun t i => isLeader ((r t).mem i), fun t => (r t).body⟩

/-- A terminal state: on activation it keeps its state, writes nothing and stays. -/
def Terminal {Q : Type*} [Fintype Q] (P : Program Q) (q : Q) : Prop :=
  ∀ v, P.compute q v = (q, fun _ => none, .stay)

/-- N4: connected at the start and at the witness time `T`; intermediate disconnection is
allowed (Dufoulon p.8). -/
def ConnectedAtStartAnd {ι Q : Type*} (r : ℕ → Config ι Q) (T : ℕ) : Prop :=
  ConnectedShape (occupiedNodes (r 0).body) ∧ ConnectedShape (occupiedNodes (r T).body)

/-- Terminated irrevocable election at `T`: one leader from `T` on and no other leader
ever; every particle final and terminal at `T`; connected at `0` and `T`. -/
def TerminatedAt {ι Q : Type*} [Fintype Q] (P : Program Q) (isLeader isFinal : Q → Prop)
    (r : ℕ → Config ι Q) (T : ℕ) : Prop :=
  (∃ a, (∀ t ≥ T, isLeader ((r t).mem a)) ∧ ∀ t q, isLeader ((r t).mem q) → q = a) ∧
    (∀ i, isFinal ((r T).mem i) ∧ Terminal P ((r T).mem i)) ∧ ConnectedAtStartAnd r T

/-- An activation whose program output is (`q'`, no writes, stay) only updates the
actor's memory. -/
theorem step_quiet {ι Q : Type*} [DecidableEq ι] [Fintype Q] {O : Set Node}
    {frame : ι → LocalOrientation} {P : Program Q} {c : Config ι Q} {i : ι} {q' : Q}
    (hc : P.compute (c.mem i) (view O frame c i) = (q', fun _ => none, .stay)) :
    step O frame P c i = ⟨c.body, Function.update c.mem i q'⟩ := by
  change Config.mk (moveBody O frame c.body i (P.compute (c.mem i) (view O frame c i)).2.2)
      (writeMem c.body frame c.mem i (P.compute (c.mem i) (view O frame c i)).1
        (P.compute (c.mem i) (view O frame c i)).2.1) = _
  rw [hc]
  have hb : moveBody O frame c.body i .stay = c.body := rfl
  have hm : writeMem c.body frame c.mem i q' (fun _ => none) = Function.update c.mem i q' := by
    funext j
    by_cases hj : j = i
    · subst hj
      rw [writeMem_self, Function.update_self]
    · rw [writeMem_unseen hj (fun s hs => by simp at hs), Function.update_of_ne hj]
  simp only [hb, hm]

/-- An activation of a terminal particle leaves the configuration unchanged. -/
theorem step_terminal {ι Q : Type*} [DecidableEq ι] [Fintype Q] {O : Set Node}
    {frame : ι → LocalOrientation} {P : Program Q} {c : Config ι Q} {i : ι}
    (h : Terminal P (c.mem i)) : step O frame P c i = c := by
  rw [step_quiet (h _), Function.update_eq_self]

/-- If the run `r` is a terminated election at witness time `T` (`TerminatedAt`), then its election run satisfies `GoalIrrevocable`: the unique leader `a` and the time `T` witness it. -/
theorem terminatedAt_irrevocable {ι Q : Type*} [Fintype Q] {P : Program Q}
    {isLeader isFinal : Q → Prop} {r : ℕ → Config ι Q} {T : ℕ}
    (h : TerminatedAt P isLeader isFinal r T) : GoalIrrevocable (electionRun isLeader r) := by
  obtain ⟨⟨a, h1, h2⟩, -, -⟩ := h
  exact ⟨a, T, h1, h2⟩

/-- Once every particle is terminal, the run never changes again. -/
theorem terminatedAt_stable {ι Q : Type*} [DecidableEq ι] [Fintype Q] {O : Set Node}
    {frame : ι → LocalOrientation} {P : Program Q} {c0 : Config ι Q} {actor : ℕ → ι}
    {T : ℕ} (h : ∀ i, Terminal P ((run O frame P c0 actor T).mem i)) :
    ∀ t ≥ T, run O frame P c0 actor t = run O frame P c0 actor T := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t _ ih =>
    show step O frame P (run O frame P c0 actor t) (actor t) = _
    rw [ih]
    exact step_terminal (h _)

/-- Nodes of `S` on the outer face: a neighbour off `S` that is not a hole node. -/
def outerBoundary (S : Set Node) : Set Node :=
  {x | x ∈ S ∧ ∃ y, lattice.Adj x y ∧ y ∉ S ∧ ¬ IsHoleNode S y}

/-- `L_out`: the number of particles with a node on the outer boundary. -/
noncomputable def Lout {ι : Type*} [Fintype ι] (b : ι → Amp) : ℕ := by
  classical
  exact (Finset.univ.filter
    (fun i => ∃ x ∈ (b i).occupied, x ∈ outerBoundary (occupiedNodes b))).card

/-- `D`: the diameter of the induced shape (shortest paths inside the shape). -/
noncomputable def shapeDiameter (S : Set Node) : ℕ := (induced S).diam

/-- `n` contracted particles on a line. -/
def lineBody (n : ℕ) : Fin n → Amp := fun i => ⟨((i.val : ℤ), 0), none⟩

/-- Every node occupied by `lineBody n` is `(k, 0)` for some `k < n`. -/
theorem mem_lineBody {n : ℕ} {x : Node} (h : x ∈ occupiedNodes (lineBody n)) :
    ∃ k : Fin n, x = ((k.val : ℤ), 0) := by
  obtain ⟨i, hi⟩ := h
  simp only [lineBody, Amp.occupied, Finset.mem_singleton] at hi
  exact ⟨i, hi⟩

/-- Every node occupied by `lineBody n` lies in the row `y = 0`. -/
theorem lineBody_snd {n : ℕ} {x : Node} (h : x ∈ occupiedNodes (lineBody n)) : x.2 = 0 := by
  obtain ⟨k, rfl⟩ := mem_lineBody h
  rfl

/-- For `k < n`, the node `(k, 0)` is occupied by `lineBody n`. -/
theorem lineBody_mem {n k : ℕ} (hk : k < n) : ((k : ℤ), (0 : ℤ)) ∈ occupiedNodes (lineBody n) :=
  ⟨⟨k, hk⟩, by simp [lineBody, Amp.occupied]⟩

/-- Off a set inside the row `y = 0`, every node above the row reaches infinity. -/
theorem not_hole_above {S : Set Node} (hS : ∀ x ∈ S, x.2 = 0) (i : ℤ) :
    ¬ IsHoleNode S (i, 1) := by
  have hout : ∀ m : ℕ, (i, (m : ℤ) + 1) ∉ S := fun m hm => by
    have := hS _ hm
    simp only at this
    omega
  have h0 : (i, (1 : ℤ)) ∉ S := by simpa using hout 0
  have hreach : ∀ m : ℕ, ∀ y : ↥Sᶜ, (y : Node) = (i, (m : ℤ) + 1) →
      (lattice.induce Sᶜ).Reachable ⟨(i, 1), h0⟩ y := by
    intro m
    induction m with
    | zero =>
      intro y hy
      have : y = ⟨(i, 1), h0⟩ := Subtype.ext (by simpa using hy)
      rw [this]
    | succ m ih =>
      intro y hy
      refine (ih ⟨(i, (m : ℤ) + 1), hout m⟩ rfl).trans (SimpleGraph.Adj.reachable ?_)
      show lattice.Adj (i, (m : ℤ) + 1) (y : Node)
      refine ⟨1, ?_⟩
      rw [hy]
      simp [dirVec]
  rintro ⟨_, hfin⟩
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (i, (m : ℤ) + 1)) ?_ ?_ hfin
  · intro a b hab
    simp only [Prod.mk.injEq] at hab
    omega
  · intro m
    exact ⟨h0, hout m, hreach m ⟨_, hout m⟩ rfl⟩

/-- `L_out` of the line of `n` contracted particles is `n`: every particle has a node on the outer boundary. -/
theorem Lout_line (n : ℕ) : Lout (lineBody n) = n := by
  classical
  unfold Lout
  rw [Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_fin]
  intro i _
  refine ⟨((i.val : ℤ), 0), by simp [lineBody, Amp.occupied], lineBody_mem i.2,
    ((i.val : ℤ), 1), ⟨1, by simp [dirVec]⟩, ?_, not_hole_above (fun x hx => lineBody_snd hx) _⟩
  intro hx
  have := lineBody_snd hx
  simp at this

/-- Each lattice step changes the first coordinate by at most one. -/
theorem walk_fst_le {S : Set Node} : ∀ {u v : S} (p : (induced S).Walk u v),
    |(u : Node).1 - (v : Node).1| ≤ (p.length : ℤ)
  | _, _, .nil => by simp
  | a, c, @SimpleGraph.Walk.cons _ _ _ b _ h p => by
    have ih := walk_fst_le p
    have h' : lattice.Adj (a : Node) b := h
    obtain ⟨d, hd⟩ := h'
    have h1 : |(a : Node).1 - (b : Node).1| ≤ 1 := by
      rw [hd]
      fin_cases d <;> simp [dirVec]
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    calc |(a : Node).1 - (c : Node).1|
        ≤ |(a : Node).1 - (b : Node).1| + |(b : Node).1 - (c : Node).1| := abs_sub_le _ _ _
      _ ≤ 1 + p.length := add_le_add h1 ih
      _ = p.length + 1 := by ring

/-- The induced line has diameter at most `n - 1`. -/
theorem line_ediam_le (n : ℕ) :
    (induced (occupiedNodes (lineBody n))).ediam ≤ ((n - 1 : ℕ) : ℕ∞) := by
  set S := occupiedNodes (lineBody n)
  let pt : (k : ℕ) → k < n → S := fun k hk => ⟨((k : ℤ), 0), lineBody_mem hk⟩
  have hpt : ∀ u : S, ∃ k hk, u = pt k hk := by
    intro u
    obtain ⟨k, hk⟩ := mem_lineBody u.2
    exact ⟨k.val, k.2, Subtype.ext hk⟩
  have hstep : ∀ a b (ha : a < n), a ≤ b → ∀ hb : b < n,
      (induced S).edist (pt a ha) (pt b hb) ≤ ((b - a : ℕ) : ℕ∞) := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => intro hb; simp [SimpleGraph.edist_self]
    | succ b hab ih =>
      intro hb
      have hadj : (induced S).Adj (pt b (by omega)) (pt (b + 1) hb) := by
        show lattice.Adj ((b : ℤ), (0 : ℤ)) (((b + 1 : ℕ) : ℤ), 0)
        exact ⟨0, by simp [dirVec]⟩
      calc (induced S).edist (pt a ha) (pt (b + 1) hb)
          ≤ (induced S).edist (pt a ha) (pt b (by omega)) +
              (induced S).edist (pt b (by omega)) (pt (b + 1) hb) :=
            SimpleGraph.edist_triangle
        _ ≤ ((b - a : ℕ) : ℕ∞) + 1 :=
            add_le_add (ih (by omega)) (le_of_eq (SimpleGraph.edist_eq_one_iff_adj.mpr hadj))
        _ = ((b + 1 - a : ℕ) : ℕ∞) := by
            rw [show b + 1 - a = b - a + 1 by omega]
            push_cast
            rfl
  refine SimpleGraph.ediam_le_iff.mpr fun u v => ?_
  obtain ⟨a, ha, rfl⟩ := hpt u
  obtain ⟨b, hb, rfl⟩ := hpt v
  rcases le_total a b with hab | hab
  · exact (hstep a b ha hab hb).trans (by exact_mod_cast (by omega : b - a ≤ n - 1))
  · rw [SimpleGraph.edist_comm]
    exact (hstep b a hb hab ha).trans (by exact_mod_cast (by omega : a - b ≤ n - 1))

/-- The line of `n ≥ 1` contracted particles is connected. -/
theorem connected_line (n : ℕ) (hn : 1 ≤ n) :
    ConnectedShape (occupiedNodes (lineBody n)) := by
  have : Nonempty (occupiedNodes (lineBody n)) := ⟨⟨_, lineBody_mem (k := 0) hn⟩⟩
  exact SimpleGraph.connected_of_ediam_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) (line_ediam_le n))

/-- For `n ≥ 1`, the diameter of the induced shape of `lineBody n` is exactly `n - 1`. -/
theorem shapeDiameter_line (n : ℕ) (hn : 1 ≤ n) :
    shapeDiameter (occupiedNodes (lineBody n)) = n - 1 := by
  set S := occupiedNodes (lineBody n)
  have hup := line_ediam_le n
  have hne : (induced S).ediam ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hup
  apply le_antisymm
  · exact ENat.toNat_le_of_le_natCast hup
  · have hn1 : n - 1 < n := by omega
    let u : S := ⟨_, lineBody_mem (k := 0) hn⟩
    let v : S := ⟨_, lineBody_mem hn1⟩
    have hle := SimpleGraph.dist_le_diam hne (u := u) (v := v)
    obtain ⟨p, hp⟩ := ((connected_line n hn).preconnected u v).exists_walk_length_eq_dist
    have hw := walk_fst_le p
    unfold shapeDiameter
    rw [← hp] at hle
    have : ((n - 1 : ℕ) : ℤ) ≤ (p.length : ℤ) := by
      rw [abs_sub_comm] at hw
      simpa [u, v] using hw
    omega

/-- Particle statuses of the sanity and regression programs: idle `0`, leader `1`,
follower `2`. -/
abbrev Status := Fin 3

/-- Idle. -/
def idle : Status := 0
/-- Leader. -/
def leader : Status := 1
/-- Follower. -/
def follower : Status := 2

/-- The program that never acts. -/
def stayProgram : Program Status := ⟨fun q _ => (q, fun _ => none, .stay)⟩

/-- Flag protocol: an idle particle that sees a leader becomes a follower, otherwise it
becomes the leader; leaders and followers are terminal. -/
noncomputable def flagProgram : Program Status := by
  classical
  exact ⟨fun q v =>
    if q = idle then
      (if ∃ s same e, v s = some (Cell.particle same e leader) then
        (follower, fun _ => none, .stay)
      else (leader, fun _ => none, .stay))
    else (q, fun _ => none, .stay)⟩

/-- Every status other than `idle` is terminal for `flagProgram`. -/
theorem flag_terminal {q : Status} (hq : q ≠ idle) : Terminal flagProgram q := by
  intro v
  unfold flagProgram
  dsimp only
  simp only [hq, ↓reduceIte]

/-- If the view of an idle particle shows no leader particle, `flagProgram` makes it the leader, with no writes and no move. -/
theorem flag_idle_lead {v : Slot → Option (Cell Status)}
    (hv : ¬ ∃ s same e, v s = some (Cell.particle same e leader)) :
    flagProgram.compute idle v = (leader, fun _ => none, .stay) := by
  unfold flagProgram
  dsimp only
  simp only [↓reduceIte, hv]

/-- If the view of an idle particle shows a leader particle, `flagProgram` makes it a follower, with no writes and no move. -/
theorem flag_idle_follow {v : Slot → Option (Cell Status)}
    (hv : ∃ s same e, v s = some (Cell.particle same e leader)) :
    flagProgram.compute idle v = (follower, fun _ => none, .stay) := by
  unfold flagProgram
  dsimp only
  simp only [↓reduceIte, hv]

/-- A view shows only memories present in the configuration. -/
theorem view_no_leader {ι : Type*} {O : Set Node} {frame : ι → LocalOrientation}
    {c : Config ι Status} {i : ι} (h : ∀ j, c.mem j ≠ leader) :
    ¬ ∃ s same e, view O frame c i s = some (Cell.particle same e leader) := by
  classical
  rintro ⟨s, same, e, hv⟩
  simp only [view, Option.map_eq_some_iff] at hv
  obtain ⟨x, -, hx⟩ := hv
  unfold cellAt at hx
  rcases ho : occupant c.body x with _ | j
  · rw [ho] at hx
    dsimp only at hx
    split_ifs at hx
  · rw [ho] at hx
    dsimp only at hx
    injection hx with _ _ h3
    exact h j h3

/-- S1: a single contracted particle elects itself and terminates. -/
theorem election_sanity_meets :
    TerminatedAt flagProgram (· = leader) (· ≠ idle)
      (run ∅ (fun _ => ⟨0, false⟩) flagProgram ⟨lineBody 1, fun _ => idle⟩ (fun _ => 0)) 1 := by
  have h1 : run ∅ (fun _ => ⟨0, false⟩) flagProgram ⟨lineBody 1, fun _ => idle⟩ (fun _ => 0) 1 =
      ⟨lineBody 1, Function.update (fun _ => idle) 0 leader⟩ := by
    show step ∅ (fun _ => ⟨0, false⟩) flagProgram ⟨lineBody 1, fun _ => idle⟩ 0 = _
    exact step_quiet (flag_idle_lead (view_no_leader (fun _ => (by decide : idle ≠ leader))))
  have hterm : ∀ i, Terminal flagProgram
      ((run ∅ (fun _ => ⟨0, false⟩) flagProgram ⟨lineBody 1, fun _ => idle⟩
        (fun _ => 0) 1).mem i) := by
    intro i
    rw [h1]
    exact flag_terminal (by fin_cases i; decide)
  have hstab := terminatedAt_stable hterm
  refine ⟨⟨0, fun t ht => ?_, fun t q _ => Subsingleton.elim _ _⟩, fun i => ⟨?_, hterm i⟩, ?_, ?_⟩
  · show _ = leader
    rw [hstab t ht, h1]
    decide
  · show _ ≠ idle
    rw [h1]
    fin_cases i
    decide
  · exact connected_line 1 le_rfl
  · rw [h1]
    exact connected_line 1 le_rfl

/-- S2: the identical contracted pair under the stay program never terminates. -/
theorem election_sanity_fails :
    ¬ ∃ T, TerminatedAt stayProgram (· = leader) (· ≠ idle)
      (run ∅ (fun _ => ⟨0, false⟩) stayProgram ⟨lineBody 2, fun _ => idle⟩
        (fun t => if t % 2 = 0 then 0 else 1)) T := by
  rintro ⟨T, ⟨a, h1, -⟩, -⟩
  have hs := terminatedAt_stable (O := ∅) (frame := fun _ => ⟨0, false⟩) (P := stayProgram)
    (c0 := ⟨lineBody 2, fun _ => idle⟩) (actor := fun t => if t % 2 = 0 then 0 else 1)
    (T := 0) (fun _ _ => rfl)
  have h := h1 T le_rfl
  rw [hs T (Nat.zero_le _)] at h
  exact absurd (h : idle = leader) (by decide : ¬ idle = leader)

/-- Regression (#274 C3/F1): the half-turn pair elects under alternating sequential
activation, through the neighbour-readable view. -/
theorem halfTurn_elects :
    TerminatedAt flagProgram (· = leader) (· ≠ idle)
      (run ∅ halfTurnFrame flagProgram ⟨halfTurnBody, fun _ => idle⟩
        (fun t => if t % 2 = 0 then 0 else 1)) 2 := by
  have h1 : run ∅ halfTurnFrame flagProgram ⟨halfTurnBody, fun _ => idle⟩
      (fun t => if t % 2 = 0 then 0 else 1) 1 =
        ⟨halfTurnBody, Function.update (fun _ => idle) 0 leader⟩ := by
    show step ∅ halfTurnFrame flagProgram ⟨halfTurnBody, fun _ => idle⟩ 0 = _
    exact step_quiet (flag_idle_lead (view_no_leader (fun _ => (by decide : idle ≠ leader))))
  have h2 : run ∅ halfTurnFrame flagProgram ⟨halfTurnBody, fun _ => idle⟩
      (fun t => if t % 2 = 0 then 0 else 1) 2 =
        ⟨halfTurnBody, Function.update (Function.update (fun _ => idle) 0 leader) 1 follower⟩ := by
    show step ∅ halfTurnFrame flagProgram
      (run ∅ halfTurnFrame flagProgram ⟨halfTurnBody, fun _ => idle⟩
        (fun t => if t % 2 = 0 then 0 else 1) 1) 1 = _
    rw [h1]
    have hv := (halfTurn_views (Q := Status) ∅ (Function.update (fun _ => idle) 0 leader)).2
    refine step_quiet (c := ⟨halfTurnBody, Function.update (fun _ => idle) 0 leader⟩) (i := 1)
      (q' := follower) ?_
    have hm : Function.update (fun _ : Fin 2 => idle) 0 leader 1 = idle := by decide
    show flagProgram.compute (Function.update (fun _ : Fin 2 => idle) 0 leader 1) _ = _
    rw [hm]
    exact flag_idle_follow ⟨(false, 0), false, false, by rw [hv]; simp⟩
  have hterm : ∀ i, Terminal flagProgram
      ((run ∅ halfTurnFrame flagProgram ⟨halfTurnBody, fun _ => idle⟩
        (fun t => if t % 2 = 0 then 0 else 1) 2).mem i) := by
    intro i
    rw [h2]
    exact flag_terminal (by fin_cases i <;> decide)
  have hstab := terminatedAt_stable hterm
  have hocc : occupiedNodes halfTurnBody = occupiedNodes (lineBody 2) := by
    ext x
    simp [occupiedNodes, Fin.exists_fin_two, halfTurnBody, lineBody, Amp.occupied]
  refine ⟨⟨0, fun t ht => ?_, fun t q hq => ?_⟩, fun i => ⟨?_, hterm i⟩, ?_, ?_⟩
  · show _ = leader
    rw [hstab t ht, h2]
    decide
  · rcases Nat.lt_or_ge t 2 with ht | ht
    · interval_cases t
      · exact absurd (hq : idle = leader) (by decide : ¬ idle = leader)
      · rw [h1] at hq
        fin_cases q
        · rfl
        · exact absurd (hq : Function.update (fun _ : Fin 2 => idle) 0 leader 1 = leader)
            (by decide)
    · rw [hstab t ht, h2] at hq
      fin_cases q
      · rfl
      · exact absurd (hq : Function.update (Function.update (fun _ : Fin 2 => idle) 0 leader)
            1 follower 1 = leader) (by decide)
  · show _ ≠ idle
    rw [h2]
    fin_cases i <;> decide
  · show ConnectedShape (occupiedNodes halfTurnBody)
    rw [hocc]
    exact connected_line 2 (by norm_num)
  · rw [h2]
    show ConnectedShape (occupiedNodes halfTurnBody)
    rw [hocc]
    exact connected_line 2 (by norm_num)

end MobilityMatters.Assemble.Matter.ObjectView.Election
