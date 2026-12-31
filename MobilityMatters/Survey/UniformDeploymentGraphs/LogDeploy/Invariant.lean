module

public import MobilityMatters.Survey.UniformDeploymentGraphs.LogDeploy.Ideal
public import MobilityMatters.Survey.UniformDeploymentGraphs.LogDeploy.Encoding

@[expose] public section

/-!
# `LogDeploy`: the invariant of the executions

Every configuration reached by `logDeploy` under **any** schedule satisfies `Inv`
(`inv_run`): the queues are well formed, every agent's abstract state and place are the ideal
ones for its phase (`SAt`), the agents of the selection keep their circuits in order (`ord`,
`fol`), no agent informs, deploys or halts before every circuit is over (`bar`), and a follower
has its message exactly when its leader has passed its home (`msg`).

The proof is by one event at a time (`inv_event`): the event is described by `Step`, the
transition of the acting agent by the program `astep`, and each clause is preserved.
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.LogDeploy

open MobilityMatters.Assemble.UniformDeploymentAsync
open MobilityMatters.Assemble.UniformDeployment (UInstance InstanceOk UDAxes Deployed UniformSet)

/-! ## The abstract state of an agent, and one event -/

section Engine

variable {n k : ℕ}

/-- The abstract state of agent `i`. -/
noncomputable def absSt (c : Cfg logDeploy n k) (i : Fin k) : AS :=
  toA ((Fintype.equivFin (LS n)).symm (c.st i))

/-- Every abstract state obtained by decoding a bounded state `x : LS n` with `toA` is bounded: each numeric field of `toA x` comes from a `Fin (n + 1)` (or `Fin 3` for the segment), so it is at most `n` (resp. at most `2`), exactly the nine bounds in `Bounded n`.
-/
theorem bounded_toA (x : LS n) : Bounded n (toA x) := by
  obtain ⟨ph, j, s, a, f, seg, o1, o2, n1, n2, b1, b2⟩ := x
  exact ⟨j.is_le, s.is_le, a.is_le, f.is_le, seg.is_le, o1.is_le, o2.is_le, n1.is_le, n2.is_le⟩

/-- The abstract state `absSt c i` of any agent `i` in any `logDeploy` configuration `c` is bounded, since `absSt` decodes the stored bounded state with `toA` and `bounded_toA` bounds every such decoding.
-/
theorem absSt_bounded (c : Cfg logDeploy n k) (i : Fin k) : Bounded n (absSt c i) :=
  bounded_toA _

/-- Encoding an abstract state `x` with `ofA n` and decoding it again with `toA` preserves its phase: the first component is carried through unchanged.
-/
theorem toA_ofA_ph (x : AS) : (toA (ofA n x)).ph = x.ph := rfl

/-- The view of agent `x` acting at `p`, messages as numbers. -/
def aview (home : Fin k → ZMod n) (c : Cfg logDeploy n k) (x : Fin k) (p : ZMod n) : AView ℕ :=
  ⟨tokenAt home p, occupiedBy c x p, (c.inbox x).map Fin.val⟩

/-- The output of the program for agent `x` acting at `p`. -/
noncomputable def aout (home : Fin k → ZMod n) (c : Cfg logDeploy n k) (x : Fin k)
    (p : ZMod n) : AS × Option ℕ × Bool :=
  astep n k (absSt c x) (aview home c x p)

/-- An agent that decides to move is not halted. -/
theorem astep_move_ne_halt (x : AS) (v : AView ℕ) (h : (astep n k x v).2.2 = true) :
    (astep n k x v).1.ph ≠ .halt := by
  unfold astep at h ⊢
  cases hph : x.ph <;> simp only [hph] at h ⊢
  · split_ifs at h ⊢; simp_all
  · split_ifs at h ⊢ with h1
    · cases hd : decideLap (lapStep n x.r v.token v.occupied) <;> simp_all
    · simp
  · cases hi : v.inbox with
    | nil => simp_all
    | cons m l => simp only [hi] at h ⊢; split_ifs at h ⊢; simp_all
  · split_ifs <;> simp
  · split_ifs at h ⊢ <;> simp_all
  · split_ifs at h ⊢; simp_all
  · simp at h

/-- **One served event**, described: the acting agent `x` acts at `p` with the output `aout`;
the other agents keep their state and place; a message reaches the agents staying at `p`. -/
structure Step (home : Fin k → ZMod n) (c c' : Cfg logDeploy n k) (x : Fin k) (p : ZMod n) :
    Prop where
  pre : c.loc x = .stays p ∨ (c.loc x = .toward p ∧ (c.queue p).head? = some x)
  st_ne : ∀ y, y ≠ x → absSt c' y = absSt c y
  loc_ne : ∀ y, y ≠ x → c'.loc y = c.loc y
  st_x : absSt c' x = toA (ofA n (aout home c x p).1)
  loc_x : c'.loc x = if (aout home c x p).2.2 then .toward (p + 1) else .stays p
  inbox_x : c'.inbox x = []
  inbox_none : ∀ y, y ≠ x → (c.loc y ≠ .stays p ∨ (aout home c x p).2.1 = none) →
    c'.inbox y = c.inbox y
  inbox_some : ∀ y, y ≠ x → c.loc y = .stays p → ∀ m, (aout home c x p).2.1 = some m →
    ∃ b : Fin (logDeploy.msgs n k), c'.inbox y = c.inbox y ++ [b] ∧ b.val = min m n
  queue : ∀ q, c'.queue q =
    (if q = p ∧ c.loc x = .toward p then (c.queue q).tail else c.queue q) ++
      (if (aout home c x p).2.2 = true ∧ q = p + 1 then [x] else [])

/-- Acting at `p` in a configuration `c₁` that agrees with `c` on the locations, stored states and inboxes of the other agents, on the queues (except for the tail removal described by `hq` when `x` was headed to `p`), and on `x`'s precondition `hpre` (`x` stays at `p`, or is the head of the queue towards `p`) yields a `Step` from `c` to `actAt logDeploy home c₁ x p`: the output is computed from `c`'s view, other agents keep their state and place, and `x`'s state, place, inbox and the queues and inboxes of agents staying at `p` change exactly as `Step` records.
-/
theorem step_actAt (home : Fin k → ZMod n) (c c₁ : Cfg logDeploy n k) (x : Fin k) (p : ZMod n)
    (hloc : ∀ y, y ≠ x → c₁.loc y = c.loc y) (hst : c₁.st = c.st) (hin : c₁.inbox = c.inbox)
    (hq : ∀ q, c₁.queue q = if q = p ∧ c.loc x = .toward p then (c.queue q).tail else c.queue q)
    (hpre : c.loc x = .stays p ∨ (c.loc x = .toward p ∧ (c.queue p).head? = some x)) :
    Step home c (actAt logDeploy home c₁ x p) x p := by
  have hocc : occupiedBy c₁ x p = occupiedBy c x p := by
    unfold occupiedBy
    congr 1
    apply propext
    constructor
    · rintro ⟨j, hj, hl⟩; exact ⟨j, hj, by rw [← hloc j hj]; exact hl⟩
    · rintro ⟨j, hj, hl⟩; exact ⟨j, hj, by rw [hloc j hj]; exact hl⟩
  have hout : outAt logDeploy home c₁ x p =
      (Fintype.equivFin (LS n) (ofA n (aout home c x p).1),
        (aout home c x p).2.1.map (cap n), (aout home c x p).2.2) := by
    simp only [outAt, viewAt, hocc, hst, hin]
    rfl
  have hgoes : goesAt logDeploy home c₁ x p = (aout home c x p).2.2 := by
    simp only [goesAt, hout]
    cases hm : (aout home c x p).2.2
    · simp
    · have := astep_move_ne_halt (n := n) (k := k) (absSt c x) (aview home c x p) hm
      simp only [logDeploy, Equiv.symm_apply_apply, toA_ofA_ph]
      simp only [aout] at *
      simp [this]
  refine ⟨hpre, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    simp only [absSt, actAt, Function.update_of_ne hy, hst]
  · intro y hy
    simp only [actAt, Function.update_of_ne hy, hloc y hy]
  · simp only [absSt, actAt]
    rw [Function.update_self, hout]
    simp only [Equiv.symm_apply_apply]
  · simp only [actAt, Function.update_self, hgoes]
  · simp [actAt]
  · intro y hy hor
    simp only [actAt, hy, ↓reduceIte, hout, hloc y hy, hin]
    rcases hor with h1 | h1
    · cases (aout home c x p).2.1 <;> simp [h1]
    · simp [h1]
  · intro y hy hsy m hm
    refine ⟨cap n m, ?_, by simp [cap]⟩
    simp only [actAt, hy, ↓reduceIte, hout, hloc y hy, hin, hm, Option.map_some, hsy]
  · intro q
    simp only [actAt, hgoes]
    by_cases hg : (aout home c x p).2.2 = true
    · simp only [hg, ↓reduceIte, true_and]
      by_cases hqp : q = p + 1
      · subst hqp; simp [hq]
      · simp [hq, hqp]
    · simp [hg, hq]

/-- If agent `x` stays at `p` in `c` and its abstract state is not halted (`hnh`), then the event `event logDeploy home c x` is the action `actAt` at `p` in `c` itself (no arrival is needed), hence a `Step` from `c` to that event, by `step_actAt`.
-/
theorem step_of_stays (home : Fin k → ZMod n) (c : Cfg logDeploy n k) (x : Fin k) (p : ZMod n)
    (hl : c.loc x = .stays p) (hnh : (absSt c x).ph ≠ .halt) :
    Step home c (event logDeploy home c x) x p := by
  have he : event logDeploy home c x = actAt logDeploy home c x p := by
    unfold event
    rw [hl]
    simp only
    rw [ite_eq_right (by simp only [logDeploy, absSt] at hnh ⊢; simpa using hnh)]
  rw [he]
  exact step_actAt home c c x p (fun _ _ => rfl) rfl rfl (fun q => by simp [hl]) (Or.inl hl)

/-- If agent `x` is headed towards `p` in `c` and is the head of the queue towards `p` (`hh`), then the event `event logDeploy home c x` first arrives `x` at `p` (via `arrive`) and then acts there, hence a `Step` from `c` to that event, by `step_actAt` applied to the arrived configuration.
-/
theorem step_of_toward (home : Fin k → ZMod n) (c : Cfg logDeploy n k) (x : Fin k) (p : ZMod n)
    (hl : c.loc x = .toward p) (hh : (c.queue p).head? = some x) :
    Step home c (event logDeploy home c x) x p := by
  have he : event logDeploy home c x = actAt logDeploy home (arrive c x p) x p := by
    unfold event
    rw [hl]
    simp [hh]
  rw [he]
  refine step_actAt home c (arrive c x p) x p (fun y hy => arrive_loc_ne c x y p hy) rfl rfl
    (fun q => ?_) (Or.inr ⟨hl, hh⟩)
  by_cases hq : q = p
  · subst hq; simp [arrive, hl]
  · simp [arrive, hq]

/-- If agent `x` is not served in `c` (it is headed towards a node but is not the head of that node's queue), then its event does nothing: `event logDeploy home c x = c`.
-/
theorem event_not_served (home : Fin k → ZMod n) (c : Cfg logDeploy n k) (x : Fin k)
    (hs : ¬ Served c x) : event logDeploy home c x = c := by
  unfold Served at hs
  unfold event
  cases hl : c.loc x with
  | stays p => rw [hl] at hs; exact absurd trivial hs
  | toward p => rw [hl] at hs; simp [hs]

/-- If agent `x` stays at `p` in `c` and its abstract state has phase `halt` (`hh`), then its event does nothing: `event logDeploy home c x = c`.
-/
theorem event_halted (home : Fin k → ZMod n) (c : Cfg logDeploy n k) (x : Fin k) (p : ZMod n)
    (hl : c.loc x = .stays p) (hh : (absSt c x).ph = .halt) :
    event logDeploy home c x = c := by
  unfold event
  rw [hl]
  simp only
  rw [ite_eq_left (by simp only [logDeploy, absSt] at hh ⊢; simpa using hh)]

end Engine

/-! ## The invariant -/

section Defs

/-- The phases of the selection and the barrier (the agents in transit on their circuits). -/
def IsS (x : AS) : Prop := x.ph = .start ∨ x.ph = .lap ∨ x.ph = .barrier

/-- The phases before the end of the selection. -/
def StartLap (x : AS) : Prop := x.ph = .start ∨ x.ph = .lap

/-- The phases of the deployment. -/
def Late (x : AS) : Prop := x.ph = .inform ∨ x.ph = .deploy ∨ x.ph = .halt

/-- The leader in state `x` has passed the node at distance `δ` after its home. -/
def Passed (x : AS) (δ : ℕ) : Prop := (x.ph = .inform ∧ δ ≤ x.r.s) ∨ x.ph = .halt

variable (w : UInstance)

/-- The homes. -/
noncomputable def homes : Finset (ZMod w.n) := Finset.univ.image w.start

/-- The message of the follower with home `o`: the number of edges to its target. -/
noncomputable def msgOf (o : ZMod w.n) : ℕ :=
  stepsMsg w.n w.k (rankOf (homes w) o) (back (homes w) o)

/-- **The state and place of one agent** with home `h`, by phase. -/
def SAt (x : AS) (loc : Where w.n) (inbox : List (Fin (logDeploy.msgs w.n w.k)))
    (h : ZMod w.n) : Prop :=
  match x.ph with
  | .start => loc = .toward h ∧ x = AS.init ∧ inbox = []
  | .lap => h ∈ act (homes w) x.j ∧ x.j ≤ finalLap (homes w) ∧ x.r.s < w.n ∧
      x.r = lapFold w.n (homes w) (act (homes w) x.j) h x.r.s ∧
      loc = .toward (h + ((x.r.s + 1 : ℕ) : ZMod w.n)) ∧ inbox = []
  | .follower => h ∉ leaders (homes w) ∧ x.j = elimLap (homes w) h ∧ loc = .stays h
  | .barrier => h ∈ leaders (homes w) ∧ x.r.s < w.n ∧
      x.r.own = ID (homes w) (leaders (homes w)) h ∧
      loc = .toward (h + ((x.r.s + 1 : ℕ) : ZMod w.n)) ∧ inbox = []
  | .inform => h ∈ leaders (homes w) ∧ x.r.s < gap (leaders (homes w)) h ∧
      x.r.f = tokCount (homes w) h x.r.s ∧ x.r.own = ID (homes w) (leaders (homes w)) h ∧
      loc = .toward (h + ((x.r.s + 1 : ℕ) : ZMod w.n)) ∧ inbox = []
  | .deploy => h ∉ leaders (homes w) ∧ 1 ≤ x.r.s ∧ x.r.s ≤ msgOf w h ∧
      loc = .toward (h + ((msgOf w h - x.r.s + 1 : ℕ) : ZMod w.n)) ∧ inbox = []
  | .halt => loc = .stays (finalPos (homes w) h)

/-- **The unrolled index** of the node an agent of the selection is heading to. -/
noncomputable def Uv (x : AS) (h : ZMod w.n) : ℕ :=
  match x.ph with
  | .start => h.val
  | .lap => h.val + 1 + x.j * w.n + x.r.s
  | .barrier => h.val + 1 + (finalLap (homes w) + 1) * w.n + x.r.s
  | _ => 0

/-- The index at which a follower stopped. -/
noncomputable def Fv (o : ZMod w.n) : ℕ := o.val + (elimLap (homes w) o + 1) * w.n

/-- **The message clause** for the follower home `o` whose leader is in state `xa`. -/
def MAt (xa xo : AS) (inbox : List (Fin (logDeploy.msgs w.n w.k))) (o : ZMod w.n) : Prop :=
  (¬ Passed xa (back (homes w) o) →
      (StartLap xo ∨ xo.ph = .follower) ∧ (xo.ph = .follower → inbox = [])) ∧
  (Passed xa (back (homes w) o) →
      (xo.ph = .follower ∧ ∃ m : Fin (logDeploy.msgs w.n w.k), inbox = [m] ∧ m.val = msgOf w o) ∨
        xo.ph = .deploy ∨ xo.ph = .halt)

end Defs

/-- Agent `a` is strictly ahead of agent `b` in the queue of `b`. -/
def Ahead {n k : ℕ} {σ μ : Type} (c : AConf n k σ μ) (a b : Fin k) : Prop :=
  ∃ p, c.loc b = .toward p ∧ (c.queue p).idxOf a < (c.queue p).idxOf b

/-- **The order of two agents of the selection** with homes `val h_a < val h_b`: `a` is at most
one circuit behind... (precisely: `U_a ≤ U_b ≤ U_a + n`, ties broken by the queue). -/
def OrdPair (w : UInstance) (c : Cfg logDeploy w.n w.k) (a b : Fin w.k) : Prop :=
  Uv w (absSt c a) (w.start a) ≤ Uv w (absSt c b) (w.start b) ∧
    (Uv w (absSt c a) (w.start a) = Uv w (absSt c b) (w.start b) → Ahead c b a) ∧
    Uv w (absSt c b) (w.start b) ≤ Uv w (absSt c a) (w.start a) + w.n ∧
    (Uv w (absSt c b) (w.start b) = Uv w (absSt c a) (w.start a) + w.n → Ahead c a b)

/-- **The invariant** of the executions of `logDeploy` on the instance `w`. -/
structure Inv (w : UInstance) (c : Cfg logDeploy w.n w.k) : Prop where
  queues : QueuesOk c
  sat : ∀ i, SAt w (absSt c i) (c.loc i) (c.inbox i) (w.start i)
  two_le : ∀ i, (absSt c i).ph ≠ .start → (absSt c i).ph ≠ .halt → 2 ≤ w.k
  ord : ∀ a b, a ≠ b → IsS (absSt c a) → IsS (absSt c b) → (w.start a).val < (w.start b).val →
    OrdPair w c a b
  fol : ∀ i o, IsS (absSt c i) → (absSt c o).ph = .follower →
    ((w.start i).val < (w.start o).val → Fv w (w.start o) < Uv w (absSt c i) (w.start i) + w.n) ∧
    ((w.start o).val < (w.start i).val → Fv w (w.start o) < Uv w (absSt c i) (w.start i))
  bar : 2 ≤ w.k → ∀ a b, StartLap (absSt c a) → ¬ Late (absSt c b)
  msg : 2 ≤ w.k → ∀ o a, w.start o ∉ leaders (homes w) →
    w.start a = leaderOf (homes w) (w.start o) →
    MAt w (absSt c a) (absSt c o) (c.inbox o) (w.start o)

/-! ## Basic facts -/

section Basic

variable {w : UInstance}

/-- A well-formed instance `w` (`InstanceOk w`, in particular `3 ≤ w.n`) has a nonzero ring size `w.n`, packaged as the `NeZero` instance needed for `ZMod w.n` arithmetic.
-/
theorem neZero_of (hw : InstanceOk w) : NeZero w.n := ⟨by have := hw.1; omega⟩

/-- The home `w.start i` of every agent `i` lies in `homes w`, the image of `w.start` over all agents.
-/
theorem mem_homes (i : Fin w.k) : w.start i ∈ homes w :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- Membership in `homes w` means `v` is the home of some agent: every `v ∈ homes w` is `w.start o` for some agent `o`.
-/
theorem exists_of_mem_homes {v : ZMod w.n} (hv : v ∈ homes w) : ∃ o, w.start o = v := by
  simpa [homes] using hv

/-- A token lies on `p` exactly when `p` is a home: `tokenAt w.start p`, which asks whether some agent starts at `p`, equals `decide (p ∈ homes w)`.
-/
theorem tokenAt_eq (p : ZMod w.n) : tokenAt w.start p = decide (p ∈ homes w) := by
  simp [tokenAt, homes]

/-- The number of distinct homes equals the number of agents. `homes w` is the image of `w.start`, and `InstanceOk w` supplies the injectivity of `w.start` (`hw.2.2.2`), so the image has the same cardinality as the full agent index `Finset.univ`. --/
theorem card_homes (hw : InstanceOk w) : (homes w).card = w.k := by
  rw [homes, Finset.card_image_of_injective _ hw.2.2.2]; simp

/-- The set of homes is nonempty. `InstanceOk w` gives `1 ≤ w.k` (`hw.2.1`), and `card_homes hw` transfers this positivity to the cardinality of `homes w`. --/
theorem homes_nonempty (hw : InstanceOk w) : (homes w).Nonempty := by
  rw [← Finset.card_pos, card_homes hw]; exact hw.2.1

/-- The final lap number is strictly below the ring size. The bound `2 ^ finalLap (homes w) ≤ (homes w).card` (`two_pow_finalLap_le`, using `homes_nonempty hw`) becomes `2 ^ finalLap (homes w) ≤ w.k` by `card_homes hw`, and `InstanceOk w` gives `w.k ≤ w.n` (`hw.2.2.1`); since `finalLap (homes w) < 2 ^ finalLap (homes w)`, the chain gives the result. --/
theorem finalLap_lt (hw : InstanceOk w) : finalLap (homes w) < w.n := by
  have := neZero_of hw
  have h1 := two_pow_finalLap_le (homes_nonempty hw)
  have h2 : finalLap (homes w) < 2 ^ finalLap (homes w) := Nat.lt_two_pow_self
  rw [card_homes hw] at h1
  have := hw.2.2.1
  omega

/-- Starting positions are distinct: `w.start` is injective on the agents. This is the injectivity component of `InstanceOk w` (`hw.2.2.2`), so two agents with the same home are the same agent. --/
theorem start_inj (hw : InstanceOk w) {a b : Fin w.k} (h : w.start a = w.start b) : a = b :=
  hw.2.2.2 h

/-! ### Unfolding `SAt` and `Uv` by phase -/

variable {x : AS} {loc : Where w.n} {ib : List (Fin (logDeploy.msgs w.n w.k))} {h : ZMod w.n}

/-- Unfolding `SAt` at phase `.start`: an agent that has not yet left its home `h` is heading towards `h`, is still in the initial abstract state `AS.init`, and has an empty inbox `ib = []`. `hs` is the `SAt` hypothesis and `hp` fixes the phase, so this is exactly the `.start` branch of the `SAt` definition. --/
theorem sat_start (hs : SAt w x loc ib h) (hp : x.ph = .start) :
    loc = .toward h ∧ x = AS.init ∧ ib = [] := by
  unfold SAt at hs; rw [hp] at hs; exact hs

/-- Unfolding `SAt` at phase `.lap`: the home `h` belongs to the active set `act (homes w) x.j` of lap `x.j`, that lap number does not exceed `finalLap (homes w)`, the step counter `x.r.s` is below `w.n`, the record `x.r` is the fold `lapFold` of the active set over `x.r.s` steps from `h`, the agent is heading towards the next node `h + (x.r.s + 1)`, and its inbox is empty. --/
theorem sat_lap (hs : SAt w x loc ib h) (hp : x.ph = .lap) :
    h ∈ act (homes w) x.j ∧ x.j ≤ finalLap (homes w) ∧ x.r.s < w.n ∧
      x.r = lapFold w.n (homes w) (act (homes w) x.j) h x.r.s ∧
      loc = .toward (h + ((x.r.s + 1 : ℕ) : ZMod w.n)) ∧ ib = [] := by
  unfold SAt at hs; rw [hp] at hs; exact hs

/-- Unfolding `SAt` at phase `.follower`: the home `h` is not a leader, the lap number `x.j` is the elimination lap `elimLap (homes w) h` of `h`, and the agent stays at its home `h`. Note this branch records no inbox condition. --/
theorem sat_follower (hs : SAt w x loc ib h) (hp : x.ph = .follower) :
    h ∉ leaders (homes w) ∧ x.j = elimLap (homes w) h ∧ loc = .stays h := by
  unfold SAt at hs; rw [hp] at hs; exact hs

/-- Unfolding `SAt` at phase `.barrier`: the home `h` is a leader, the step counter `x.r.s` is below `w.n`, the recorded identity `x.r.own` is the leader ID of `h`, the agent is heading towards the next node `h + (x.r.s + 1)`, and its inbox is empty. --/
theorem sat_barrier (hs : SAt w x loc ib h) (hp : x.ph = .barrier) :
    h ∈ leaders (homes w) ∧ x.r.s < w.n ∧ x.r.own = ID (homes w) (leaders (homes w)) h ∧
      loc = .toward (h + ((x.r.s + 1 : ℕ) : ZMod w.n)) ∧ ib = [] := by
  unfold SAt at hs; rw [hp] at hs; exact hs

/-- Unfolding `SAt` at phase `.inform`: the home `h` is a leader, the step counter `x.r.s` is below the gap `gap (leaders (homes w)) h` to the next leader, the token count `x.r.f` is `tokCount (homes w) h x.r.s` for the steps taken, the recorded identity `x.r.own` is the leader ID of `h`, the agent is heading towards the next node `h + (x.r.s + 1)`, and its inbox is empty. --/
theorem sat_inform (hs : SAt w x loc ib h) (hp : x.ph = .inform) :
    h ∈ leaders (homes w) ∧ x.r.s < gap (leaders (homes w)) h ∧
      x.r.f = tokCount (homes w) h x.r.s ∧ x.r.own = ID (homes w) (leaders (homes w)) h ∧
      loc = .toward (h + ((x.r.s + 1 : ℕ) : ZMod w.n)) ∧ ib = [] := by
  unfold SAt at hs; rw [hp] at hs; exact hs

/-- Unfolding `SAt` at phase `.deploy`: the home `h` is not a leader, the remaining-distance counter `x.r.s` satisfies `1 ≤ x.r.s ≤ msgOf w h` (the message telling the follower how far to deploy), the agent is heading towards the node `h + (msgOf w h - x.r.s + 1)` on the way to its final position, and its inbox is empty. --/
theorem sat_deploy (hs : SAt w x loc ib h) (hp : x.ph = .deploy) :
    h ∉ leaders (homes w) ∧ 1 ≤ x.r.s ∧ x.r.s ≤ msgOf w h ∧
      loc = .toward (h + ((msgOf w h - x.r.s + 1 : ℕ) : ZMod w.n)) ∧ ib = [] := by
  unfold SAt at hs; rw [hp] at hs; exact hs

/-- Unfolding `SAt` at phase `.halt`: the agent stays at its final position `finalPos (homes w) h`, determined by its home `h`. This branch records no condition on the abstract state record or the inbox. --/
theorem sat_halt (hs : SAt w x loc ib h) (hp : x.ph = .halt) :
    loc = .stays (finalPos (homes w) h) := by
  unfold SAt at hs; rw [hp] at hs; exact hs

/-- The unrolled index of a `.start` agent is just the representative `h.val` of its home `h`: in `Uv` the `.start` branch ignores the lap and step counters, since the agent has not yet begun a circuit. --/
theorem uv_start (hp : x.ph = .start) : Uv w x h = h.val := by unfold Uv; rw [hp]
/-- Unfolding `Uv` at phase `.lap`: the unrolled index of an agent in lap `x.j` having taken `x.r.s` steps is `h.val + 1 + x.j * w.n + x.r.s`, that is, one past the home `h`, plus one full circuit of length `w.n` for each completed lap `x.j`, plus the steps `x.r.s` taken within the current lap. `hp` fixes the phase, so this is exactly the `.lap` branch of the `Uv` definition. --/
theorem uv_lap (hp : x.ph = .lap) : Uv w x h = h.val + 1 + x.j * w.n + x.r.s := by
  unfold Uv; rw [hp]
/-- Unfolding `Uv` at phase `.barrier`: the unrolled index is `h.val + 1 + (finalLap (homes w) + 1) * w.n + x.r.s`, that is, one past the home `h`, plus `finalLap (homes w) + 1` full circuits of length `w.n`, plus the `x.r.s` steps taken in the barrier circuit. `hp` fixes the phase, so this is exactly the `.barrier` branch of the `Uv` definition. --/
theorem uv_barrier (hp : x.ph = .barrier) :
    Uv w x h = h.val + 1 + (finalLap (homes w) + 1) * w.n + x.r.s := by
  unfold Uv; rw [hp]

/-- A staying agent is a follower at home or halted. -/
theorem sat_stays (hs : SAt w x loc ib h) {q : ZMod w.n} (hl : loc = .stays q) :
    (x.ph = .follower ∧ q = h) ∨ x.ph = .halt := by
  cases hp : x.ph
  · have := (sat_start hs hp).1; rw [hl] at this; cases this
  · have := (sat_lap hs hp).2.2.2.2.1; rw [hl] at this; cases this
  · have := (sat_follower hs hp).2.2; rw [hl] at this; cases this; exact Or.inl ⟨rfl, rfl⟩
  · have := (sat_barrier hs hp).2.2.2.1; rw [hl] at this; cases this
  · have := (sat_inform hs hp).2.2.2.2.1; rw [hl] at this; cases this
  · have := (sat_deploy hs hp).2.2.2.1; rw [hl] at this; cases this
  · exact Or.inr rfl

/-- The inbox matters only for the agents in transit. -/
theorem sat_inbox (hs : SAt w x loc ib h) {q : ZMod w.n} (hl : loc = .stays q)
    (ib' : List (Fin (logDeploy.msgs w.n w.k))) : SAt w x loc ib' h := by
  rcases sat_stays hs hl with ⟨hp, -⟩ | hp
  · have := sat_follower hs hp; unfold SAt; rw [hp]; exact this
  · have := sat_halt hs hp; unfold SAt; rw [hp]; exact this

/-- An agent of the selection is in transit to the node of its unrolled index. -/
theorem loc_of_S [NeZero w.n] (hs : SAt w x loc ib h) (hS : IsS x) :
    loc = .toward ((Uv w x h : ℕ) : ZMod w.n) := by
  rcases hS with hp | hp | hp
  · rw [(sat_start hs hp).1, uv_start hp, ZMod.natCast_zmod_val]
  · rw [(sat_lap hs hp).2.2.2.2.1, uv_lap hp]
    congr 1
    push_cast
    rw [ZMod.natCast_self, ZMod.natCast_zmod_val]
    ring
  · rw [(sat_barrier hs hp).2.2.2.1, uv_barrier hp]
    congr 1
    push_cast
    rw [ZMod.natCast_self, ZMod.natCast_zmod_val]
    ring

end Basic

/-! ## Queues -/

section Queue

variable {n k : ℕ} {home : Fin k → ZMod n}

/-- If `x` is the head of the queue `l` (`l.head? = some x`), then `x` is its first element, so its position `l.idxOf x` in the list is `0`. --/
theorem idxOf_head {l : List (Fin k)} {x : Fin k} (h : l.head? = some x) : l.idxOf x = 0 := by
  cases l with
  | nil => cases h
  | cons a l => simp at h; subst h; exact List.idxOf_cons_self

/-- If `x` is the head of the queue `l` (`l.head? = some x`), then `l` is nonempty and begins with `x`: `l = x :: rest` for some tail `rest`. --/
theorem exists_cons_of_head {l : List (Fin k)} {x : Fin k} (h : l.head? = some x) :
    ∃ rest, l = x :: rest := by
  cases l with
  | nil => cases h
  | cons a l => simp at h; subst h; exact ⟨l, rfl⟩

/-- Nobody is ahead of the head of a queue. -/
theorem not_ahead_head {c : Cfg logDeploy n k} {x y : Fin k} {p : ZMod n}
    (hl : c.loc x = .toward p) (hh : (c.queue p).head? = some x) : ¬ Ahead c y x := by
  rintro ⟨q, hq, hlt⟩
  rw [hl] at hq
  cases hq
  rw [idxOf_head hh] at hlt
  omega

/-- An event keeps the order of the other agents in their queues. -/
theorem ahead_step {c c' : Cfg logDeploy n k} {x : Fin k} {p : ZMod n} (hs : Step home c c' x p)
    (hq : QueuesOk c) {a b : Fin k} (ha : a ≠ x) (hb : b ≠ x) (hab : Ahead c a b) :
    Ahead c' a b := by
  obtain ⟨q, hlq, hlt⟩ := hab
  refine ⟨q, by rw [hs.loc_ne b hb]; exact hlq, ?_⟩
  have hbm : b ∈ c.queue q := (hq.1 b q).1 hlq
  have hbase : ∀ l : List (Fin k), b ∈ l → l.idxOf a < l.idxOf b →
      ∀ e, (l ++ e).idxOf a < (l ++ e).idxOf b := by
    intro l hbl hl e
    have ham : a ∈ l := List.idxOf_lt_length_iff.1 (lt_trans hl (List.idxOf_lt_length_of_mem hbl))
    rw [List.idxOf_append_of_mem ham, List.idxOf_append_of_mem hbl]
    exact hl
  rw [hs.queue q]
  by_cases h1 : q = p ∧ c.loc x = .toward p
  · rw [ite_eq_left h1]
    obtain ⟨rfl, hx⟩ := h1
    have hh : (c.queue q).head? = some x := by
      rcases hs.pre with hx' | ⟨_, hh⟩
      · rw [hx'] at hx; cases hx
      · exact hh
    obtain ⟨rest, hrest⟩ := exists_cons_of_head hh
    rw [hrest] at hlt hbm ⊢
    simp only [List.tail_cons]
    rw [List.idxOf_cons_ne rest (Ne.symm ha), List.idxOf_cons_ne rest (Ne.symm hb)] at hlt
    have hbr : b ∈ rest := by
      rcases List.mem_cons.1 hbm with h | h
      · exact absurd h hb
      · exact h
    exact hbase rest hbr (by omega) _
  · rw [ite_eq_right h1]
    exact hbase _ hbm hlt _

/-- The agent that has just left joins the tail: every other agent of its new queue is ahead. -/
theorem ahead_tail {c c' : Cfg logDeploy n k} {x : Fin k} {p : ZMod n} (hs : Step home c c' x p)
    (hq : QueuesOk c) (hq' : QueuesOk c') (hx : c.loc x = .toward p)
    (hmv : (aout home c x p).2.2 = true) (hp : p + 1 ≠ p) {y : Fin k} (hy : y ≠ x)
    (hly : c'.loc y = .toward (p + 1)) : Ahead c' y x := by
  refine ⟨p + 1, by rw [hs.loc_x, ite_eq_left hmv], ?_⟩
  have hym : y ∈ c'.queue (p + 1) := (hq'.1 y (p + 1)).1 hly
  have hQ : c'.queue (p + 1) = c.queue (p + 1) ++ [x] := by
    rw [hs.queue, ite_eq_right (fun h => hp h.1), ite_eq_left ⟨hmv, rfl⟩]
  rw [hQ] at hym ⊢
  have hxn : x ∉ c.queue (p + 1) := fun hm => by
    rw [← hq.1, hx] at hm
    injection hm with hm'
    exact hp hm'.symm
  have hyl : y ∈ c.queue (p + 1) := by
    rcases List.mem_append.1 hym with h | h
    · exact h
    · simp at h; exact absurd h hy
  rw [List.idxOf_append_of_mem hyl, List.idxOf_append_of_notMem hxn, List.idxOf_cons_self]
  have := List.idxOf_lt_length_of_mem hyl
  omega

end Queue

/-! ## Arithmetic -/

section Arith

/-- A quotient bound from a remainder bound: if the remainder `s` is below the divisor `n` (`hs`) and `j * n ≤ j' * n + s` (`h`), then `j ≤ j'`. Otherwise `j ≥ j' + 1` would give `j * n ≥ (j' + 1) * n = j' * n + n > j' * n + s`, contradicting `h`. --/
theorem le_of_mul_add_le {j j' s n : ℕ} (hs : s < n) (h : j * n ≤ j' * n + s) : j ≤ j' := by
  by_contra hlt
  have : (j' + 1) * n ≤ j * n := Nat.mul_le_mul_right n (by omega)
  rw [add_one_mul] at this
  omega

/-- Adding a small offset to a node of `ZMod n` either does not wrap around the ring or wraps exactly once. Since `h.val < n` and `d < n` (`hd`), the sum `h.val + d` is below `2 * n`, so the representative of `h + (d : ZMod n)` is either `h.val + d` itself, when `h.val + d < n`, or `h.val + d - n`, recorded as `(h + (d : ZMod n)).val + n = h.val + d`, when `n ≤ h.val + d`. --/
theorem val_add_cases {n : ℕ} [NeZero n] (h : ZMod n) {d : ℕ} (hd : d < n) :
    ((h + (d : ZMod n)).val = h.val + d ∧ h.val + d < n) ∨
      ((h + (d : ZMod n)).val + n = h.val + d ∧ n ≤ h.val + d) := by
  have hv : (h + (d : ZMod n)).val = (h.val + d) % n := by
    rw [ZMod.val_add, natCast_val_lt hd]
  have hh := ZMod.val_lt h
  rcases lt_or_ge (h.val + d) n with hlt | hge
  · left; rw [hv, Nat.mod_eq_of_lt hlt]; exact ⟨rfl, hlt⟩
  · right
    rw [hv, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, hge⟩

/-- On a ring of size at least `2` (`hn`), the successor `p + 1` of any node `p : ZMod n` differs from `p`: equality would imply `(1 : ZMod n) = 0`, impossible since `1 < n`. --/
theorem add_one_ne {n : ℕ} (hn : 2 ≤ n) (p : ZMod n) : p + 1 ≠ p := by
  intro h
  have h1 : ((1 : ℕ) : ZMod n) = 0 := by
    have := congrArg (· - p) h
    simp only [add_sub_cancel_left, sub_self] at this
    exact_mod_cast this
  exact natCast_ne_zero_of_lt (le_refl 1) (by omega) h1

end Arith

/-! ## The program, phase by phase -/

section Astep

variable {n k : ℕ} {x : AS} {v : AView ℕ}

/-- The program at phase `.start` with at least two agents (`hk`, so the `k ≤ 1` branch of `astep` does not apply): the agent enters lap `0` with a fresh record `LapRec.fresh`, sends no message, and moves (`true`). `hp` fixes the phase. --/
theorem astep_start_two (hp : x.ph = .start) (hk : 2 ≤ k) :
    astep n k x v = (⟨.lap, 0, LapRec.fresh⟩, none, true) := by
  simp only [astep, hp]; rw [ite_eq_right (by omega)]

/-- The program at phase `.start` with at most one agent (`hk`, the `k ≤ 1` branch of `astep`): a lone agent halts at once, keeping lap number `0` and its record `x.r`, sends no message, and does not move (`false`). `hp` fixes the phase. --/
theorem astep_start_one (hp : x.ph = .start) (hk : k ≤ 1) :
    astep n k x v = (⟨.halt, 0, x.r⟩, none, false) := by
  simp only [astep, hp]; rw [ite_eq_left hk]

/-- The program at phase `.lap` in the middle of a circuit: the updated record `lapStep n x.r v.token v.occupied`, computed from the view's token and occupancy flags, has step counter `s ≠ n` (`hs`), so the circuit is not complete. The agent stays in phase `.lap` with the same lap number `x.j` and the updated record, sends no message, and moves (`true`). `hp` fixes the phase. --/
theorem astep_lap_mid (hp : x.ph = .lap) (hs : (lapStep n x.r v.token v.occupied).s ≠ n) :
    astep n k x v = (⟨.lap, x.j, lapStep n x.r v.token v.occupied⟩, none, true) := by
  simp only [astep, hp]; rw [ite_eq_right hs]

/-- The program at phase `.lap` at the end of a circuit: the updated record `lapStep n x.r v.token v.occupied` has step counter `s = n` (`hs`), completing the circuit, and `decideLap` classifies the circuit as `.leader`. The agent enters phase `.barrier` with the same lap number `x.j` and the updated record with its step counter reset to `0`, sends no message, and moves (`true`). `hp` fixes the phase. --/
theorem astep_lap_leader (hp : x.ph = .lap) (hs : (lapStep n x.r v.token v.occupied).s = n)
    (hd : decideLap (lapStep n x.r v.token v.occupied) = .leader) :
    astep n k x v =
      (⟨.barrier, x.j, { lapStep n x.r v.token v.occupied with s := 0 }⟩, none, true) := by
  simp only [astep, hp]; rw [ite_eq_left hs, hd]

/-- The program at phase `.lap` at the end of a circuit: the updated record `lapStep n x.r v.token v.occupied` has step counter `s = n` (`hs`), completing the circuit, and `decideLap` classifies the circuit as `.next`. The agent begins the next lap `x.j + 1` with a fresh record `LapRec.fresh`, sends no message, and moves (`true`). `hp` fixes the phase. --/
theorem astep_lap_next (hp : x.ph = .lap) (hs : (lapStep n x.r v.token v.occupied).s = n)
    (hd : decideLap (lapStep n x.r v.token v.occupied) = .next) :
    astep n k x v = (⟨.lap, x.j + 1, LapRec.fresh⟩, none, true) := by
  simp only [astep, hp]; rw [ite_eq_left hs, hd]

/-- The program at phase `.lap` at the end of a circuit: the updated record `lapStep n x.r v.token v.occupied` has step counter `s = n` (`hs`), completing the circuit, and `decideLap` classifies the circuit as `.follower`. The agent enters phase `.follower` with the same lap number `x.j` and the updated record (not a fresh record), sends no message, and does not move (`false`). `hp` fixes the phase. -/
theorem astep_lap_follower (hp : x.ph = .lap) (hs : (lapStep n x.r v.token v.occupied).s = n)
    (hd : decideLap (lapStep n x.r v.token v.occupied) = .follower) :
    astep n k x v = (⟨.follower, x.j, lapStep n x.r v.token v.occupied⟩, none, false) := by
  simp only [astep, hp]; rw [ite_eq_left hs, hd]

/-- The program at phase `.follower` with an empty inbox (`hi`): the agent has received no message yet, so it is unchanged (`x`), sends no message, and does not move (`false`). `hp` fixes the phase. -/
theorem astep_follower_nil (hp : x.ph = .follower) (hi : v.inbox = []) :
    astep n k x v = (x, none, false) := by
  simp only [astep, hp, hi]

/-- The program at phase `.follower` whose inbox has head `0` (`hi`): the message `0` means the deployment distance is zero, so the agent halts, keeping its lap number `x.j` and its record `x.r`, sends no message, and does not move (`false`). The tail `l` of the inbox is not read. `hp` fixes the phase. -/
theorem astep_follower_zero (hp : x.ph = .follower) {l : List ℕ} (hi : v.inbox = 0 :: l) :
    astep n k x v = (⟨.halt, x.j, x.r⟩, none, false) := by
  simp only [astep, hp, hi]; simp

/-- The program at phase `.follower` whose inbox has head `m` with `m ≠ 0` (`hi`, `hm`): the nonzero message gives the deployment distance, so the agent enters phase `.deploy` with the same lap number `x.j` and its record updated to `s := m`, sends no message, and moves (`true`). The tail `l` of the inbox is not read. `hp` fixes the phase. -/
theorem astep_follower_pos (hp : x.ph = .follower) {m : ℕ} {l : List ℕ} (hi : v.inbox = m :: l)
    (hm : m ≠ 0) : astep n k x v = (⟨.deploy, x.j, { x.r with s := m }⟩, none, true) := by
  simp only [astep, hp, hi]; rw [ite_eq_right hm]

/-- The program at phase `.barrier` on the last step of the barrier circuit (`hs`: `x.r.s + 1 = n`): the agent enters phase `.inform` with the same lap number `x.j` and its record reset to `s := 0` and `f := 0`, sends no message, and moves (`true`). `hp` fixes the phase. -/
theorem astep_barrier_last (hp : x.ph = .barrier) (hs : x.r.s + 1 = n) :
    astep n k x v = (⟨.inform, x.j, { x.r with s := 0, f := 0 }⟩, none, true) := by
  simp only [astep, hp]; rw [ite_eq_left hs]

/-- The program at phase `.barrier` away from the last step (`hs`: `x.r.s + 1 ≠ n`): the agent stays in phase `.barrier` with the same lap number `x.j` and its record's step counter incremented to `x.r.s + 1`, sends no message, and moves (`true`). `hp` fixes the phase. -/
theorem astep_barrier_mid (hp : x.ph = .barrier) (hs : x.r.s + 1 ≠ n) :
    astep n k x v = (⟨.barrier, x.j, { x.r with s := x.r.s + 1 }⟩, none, true) := by
  simp only [astep, hp]; rw [ite_eq_right hs]

/-- The program at phase `.inform` at a token (`ht`: `v.token = true`) with token count `x.r.f` still below `x.r.own.2` (`hf`): the agent stays in phase `.inform` with the same lap number `x.j`, increments both `s` and `f`, sends the message `stepsMsg n k (x.r.f + 1) (x.r.s + 1)` computed from the incremented counters, and moves (`true`). `hp` fixes the phase. -/
theorem astep_inform_msg (hp : x.ph = .inform) (ht : v.token = true) (hf : x.r.f < x.r.own.2) :
    astep n k x v = (⟨.inform, x.j, { x.r with s := x.r.s + 1, f := x.r.f + 1 }⟩,
      some (stepsMsg n k (x.r.f + 1) (x.r.s + 1)), true) := by
  simp only [astep, hp]; rw [ite_eq_left ht, ite_eq_left hf]

/-- The program at phase `.inform` at a token (`ht`: `v.token = true`) whose token count `x.r.f` has reached `x.r.own.2` (`hf`: `¬ x.r.f < x.r.own.2`): the agent halts, keeping its lap number `x.j` and its record `x.r`, sends no message, and does not move (`false`). `hp` fixes the phase. -/
theorem astep_inform_halt (hp : x.ph = .inform) (ht : v.token = true) (hf : ¬ x.r.f < x.r.own.2) :
    astep n k x v = (⟨.halt, x.j, x.r⟩, none, false) := by
  simp only [astep, hp]; rw [ite_eq_left ht, ite_eq_right hf]

/-- The program at phase `.inform` at a non-token (`ht`: `v.token = false`): the agent stays in phase `.inform` with the same lap number `x.j`, increments only its step counter `s` (the token count `f` is unchanged), sends no message, and moves (`true`). `hp` fixes the phase. -/
theorem astep_inform_skip (hp : x.ph = .inform) (ht : v.token = false) :
    astep n k x v = (⟨.inform, x.j, { x.r with s := x.r.s + 1 }⟩, none, true) := by
  simp only [astep, hp]; rw [ite_eq_right (by simp [ht])]

/-- The program at phase `.deploy` with remaining distance `x.r.s ≤ 1` (`hs`): the agent is on its last edge, so it halts, keeping its lap number `x.j` and its record `x.r`, sends no message, and does not move (`false`). `hp` fixes the phase. -/
theorem astep_deploy_halt (hp : x.ph = .deploy) (hs : x.r.s ≤ 1) :
    astep n k x v = (⟨.halt, x.j, x.r⟩, none, false) := by
  simp only [astep, hp]; rw [ite_eq_left hs]

/-- The program at phase `.deploy` with remaining distance not at most one (`hs`: `¬ x.r.s ≤ 1`): the agent stays in phase `.deploy` with the same lap number `x.j` and its record's step counter decremented to `x.r.s - 1`, sends no message, and moves (`true`). `hp` fixes the phase. -/
theorem astep_deploy_mid (hp : x.ph = .deploy) (hs : ¬ x.r.s ≤ 1) :
    astep n k x v = (⟨.deploy, x.j, { x.r with s := x.r.s - 1 }⟩, none, true) := by
  simp only [astep, hp]; rw [ite_eq_right hs]

/-- The last node of a circuit is not read. -/
theorem lapStep_last {r : LapRec} (hr : r.s + 1 = n) (t o t' o' : Bool) :
    lapStep n r t o = lapStep n r t' o' := by
  unfold lapStep
  rw [ite_eq_left (Or.inl hr), ite_eq_left (Or.inl hr)]

/-- With no token, the occupancy is not read. -/
theorem lapStep_notok {r : LapRec} (o o' : Bool) : lapStep n r false o = lapStep n r false o' := by
  unfold lapStep
  simp

end Astep

/-! ## Building `SAt` -/

section Mk

variable {w : UInstance} {x : AS} {loc : Where w.n} {ib : List (Fin (logDeploy.msgs w.n w.k))}
  {h : ZMod w.n}

/-- The `SAt` condition at phase `.start` is equivalent to the explicit `.start` branch: the agent is heading towards its home `h`, its abstract state is exactly the initial state `AS.init`, and its inbox `ib` is empty. `hp` fixes the phase, so this is the `.start` branch of the `SAt` definition unfolded. -/
theorem sat_iff_start (hp : x.ph = .start) :
    SAt w x loc ib h ↔ (loc = .toward h ∧ x = AS.init ∧ ib = []) := by
  unfold SAt; rw [hp]

/-- Unfolding `SAt` at phase `.lap` as an equivalence: under `hp`, `SAt w x loc ib h` holds exactly when the home `h` lies in the active set `act (homes w) x.j`, the lap number `x.j` does not exceed `finalLap (homes w)`, the step counter `x.r.s` is below `w.n`, the record `x.r` is the fold `lapFold` of the active set over `x.r.s` steps from `h`, the agent heads towards the next node `h + (x.r.s + 1)`, and its inbox `ib` is empty. This is the `.lap` branch of the `SAt` definition. -/
theorem sat_iff_lap (hp : x.ph = .lap) : SAt w x loc ib h ↔
    (h ∈ act (homes w) x.j ∧ x.j ≤ finalLap (homes w) ∧ x.r.s < w.n ∧
      x.r = lapFold w.n (homes w) (act (homes w) x.j) h x.r.s ∧
      loc = .toward (h + ((x.r.s + 1 : ℕ) : ZMod w.n)) ∧ ib = []) := by
  unfold SAt; rw [hp]

/-- Unfolding `SAt` at phase `.follower` as an equivalence: under `hp`, `SAt w x loc ib h` holds exactly when the home `h` is not a leader, the lap number `x.j` is the elimination lap `elimLap (homes w) h` of `h`, and the agent stays at its home `h`. This branch records no inbox condition. This is the `.follower` branch of the `SAt` definition. -/
theorem sat_iff_follower (hp : x.ph = .follower) : SAt w x loc ib h ↔
    (h ∉ leaders (homes w) ∧ x.j = elimLap (homes w) h ∧ loc = .stays h) := by
  unfold SAt; rw [hp]

/-- Unfolding `SAt` at phase `.barrier` as an equivalence: under `hp`, `SAt w x loc ib h` holds exactly when the home `h` is a leader, the step counter `x.r.s` is below `w.n`, the owned identifier `x.r.own` is `ID (homes w) (leaders (homes w)) h`, the agent heads towards the next node `h + (x.r.s + 1)`, and its inbox `ib` is empty. This is the `.barrier` branch of the `SAt` definition. -/
theorem sat_iff_barrier (hp : x.ph = .barrier) : SAt w x loc ib h ↔
    (h ∈ leaders (homes w) ∧ x.r.s < w.n ∧ x.r.own = ID (homes w) (leaders (homes w)) h ∧
      loc = .toward (h + ((x.r.s + 1 : ℕ) : ZMod w.n)) ∧ ib = []) := by
  unfold SAt; rw [hp]

/-- Unfolding `SAt` at phase `.inform` as an equivalence: under `hp`, `SAt w x loc ib h` holds exactly when the home `h` is a leader, the step counter `x.r.s` is below the gap `gap (leaders (homes w)) h`, the token count `x.r.f` equals `tokCount (homes w) h x.r.s`, the owned identifier `x.r.own` is `ID (homes w) (leaders (homes w)) h`, the agent heads towards the next node `h + (x.r.s + 1)`, and its inbox `ib` is empty. This is the `.inform` branch of the `SAt` definition. -/
theorem sat_iff_inform (hp : x.ph = .inform) : SAt w x loc ib h ↔
    (h ∈ leaders (homes w) ∧ x.r.s < gap (leaders (homes w)) h ∧
      x.r.f = tokCount (homes w) h x.r.s ∧ x.r.own = ID (homes w) (leaders (homes w)) h ∧
      loc = .toward (h + ((x.r.s + 1 : ℕ) : ZMod w.n)) ∧ ib = []) := by
  unfold SAt; rw [hp]

/-- Unfolding `SAt` at phase `.deploy` as an equivalence: under `hp`, `SAt w x loc ib h` holds exactly when the home `h` is not a leader, the step counter `x.r.s` satisfies `1 ≤ x.r.s ≤ msgOf w h`, the agent heads towards `h + (msgOf w h - x.r.s + 1)`, and its inbox `ib` is empty. This is the `.deploy` branch of the `SAt` definition. -/
theorem sat_iff_deploy (hp : x.ph = .deploy) : SAt w x loc ib h ↔
    (h ∉ leaders (homes w) ∧ 1 ≤ x.r.s ∧ x.r.s ≤ msgOf w h ∧
      loc = .toward (h + ((msgOf w h - x.r.s + 1 : ℕ) : ZMod w.n)) ∧ ib = []) := by
  unfold SAt; rw [hp]

/-- Unfolding `SAt` at phase `.halt` as an equivalence: under `hp`, `SAt w x loc ib h` holds exactly when the agent stays at its final position `finalPos (homes w) h`, determined by its home `h`. This branch records no condition on the abstract state record or the inbox. This is the `.halt` branch of the `SAt` definition. -/
theorem sat_iff_halt (hp : x.ph = .halt) :
    SAt w x loc ib h ↔ loc = .stays (finalPos (homes w) h) := by
  unfold SAt; rw [hp]

end Mk

/-! ## The read lemma -/

section Read

variable {w : UInstance}

/-- With one agent, it is its own leader and its final node is its home. -/
theorem finalPos_k_one (hw : InstanceOk w) (hk : w.k = 1) (i : Fin w.k) :
    finalPos (homes w) (w.start i) = w.start i := by
  have := neZero_of hw
  have hH : homes w = {w.start i} := by
    apply Finset.eq_singleton_iff_unique_mem.2
    refine ⟨mem_homes i, fun v hv => ?_⟩
    obtain ⟨o, rfl⟩ := exists_of_mem_homes hv
    congr 1
    apply Fin.ext
    have h1 := o.isLt; have h2 := i.isLt
    omega
  have hI : Identical (homes w) (act (homes w) 0) :=
    identical_of_card_le_one (by rw [act_zero, hH, Finset.card_singleton])
  have hJ : finalLap (homes w) = 0 := by
    by_contra hne
    exact not_identical_of_lt (show 0 < finalLap (homes w) by omega) hI
  have hL : leaders (homes w) = {w.start i} := by
    unfold leaders; rw [hJ, act_zero, hH]
  have hmem : w.start i ∈ leaders (homes w) := by rw [hL]; exact Finset.mem_singleton_self _
  rw [finalPos_leader hmem, hL, gap_singleton, ZMod.natCast_self, add_zero]

/-- **The read lemma**: an agent of circuit `j` arriving at a home `v` (not its own) sees an
agent staying there exactly when `v` is not active in circuit `j`. -/
theorem read_occ (hw : InstanceOk w) {c : Cfg logDeploy w.n w.k} (hc : Inv w c) {x : Fin w.k}
    (hp : (absSt c x).ph = .lap) (hs1 : (absSt c x).r.s + 1 < w.n) {v : ZMod w.n}
    (hvdef : v = w.start x + (((absSt c x).r.s + 1 : ℕ) : ZMod w.n))
    (hh : (c.queue v).head? = some x) (hv : v ∈ homes w) :
    occupiedBy c x v = decide (v ∉ act (homes w) (absSt c x).j) := by
  have := neZero_of hw
  obtain ⟨hhj, hjJ, hsn, hr, hloc, hib⟩ := sat_lap (hc.sat x) hp
  rw [← hvdef] at hloc
  have hk2 : 2 ≤ w.k := hc.two_le x (by rw [hp]; decide) (by rw [hp]; decide)
  have hnoLate : ∀ y, ¬ Late (absSt c y) := fun y => hc.bar hk2 x y (Or.inr hp)
  obtain ⟨o, ho⟩ := exists_of_mem_homes hv
  have hox : o ≠ x := by
    intro hox
    rw [hox, hvdef] at ho
    have h0 : (((absSt c x).r.s + 1 : ℕ) : ZMod w.n) = 0 := by
      have := congrArg (· - w.start x) ho
      simpa using this.symm
    exact natCast_ne_zero_of_lt (by omega) hs1 h0
  have hUx := uv_lap (w := w) (h := w.start x) hp
  have hcases := val_add_cases (w.start x) hs1
  rw [← hvdef] at hcases
  have hvlt := ZMod.val_lt v
  have hhlt := ZMod.val_lt (w.start x)
  have key : (absSt c o).ph = .follower ↔ v ∉ act (homes w) (absSt c x).j := by
    constructor
    · intro hfo
      have hF := hc.fol x o (Or.inr (Or.inl hp)) hfo
      rw [mem_act_iff hv hjJ]
      intro hle
      unfold Fv at hF
      rw [ho, hUx] at hF
      have hmul : (absSt c x).j * w.n ≤ elimLap (homes w) v * w.n := Nat.mul_le_mul_right _ hle
      rw [add_one_mul] at hF
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := hF.1 (by omega); omega
      · have := hF.2 (by omega); omega
    · intro hna
      by_contra hnf
      have hoS : IsS (absSt c o) := by
        cases hpo : (absSt c o).ph
        · exact Or.inl hpo
        · exact Or.inr (Or.inl hpo)
        · exact absurd hpo hnf
        · exact Or.inr (Or.inr hpo)
        · exact absurd (Or.inl hpo) (hnoLate o)
        · exact absurd (Or.inr (Or.inl hpo)) (hnoLate o)
        · exact absurd (Or.inr (Or.inr hpo)) (hnoLate o)
      have hU : v.val + (absSt c x).j * w.n < Uv w (absSt c o) (w.start o) := by
        rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · obtain ⟨h3, h4, -, -⟩ := hc.ord x o (Ne.symm hox) (Or.inr (Or.inl hp)) hoS
            (by rw [ho]; omega)
          have hne : Uv w (absSt c x) (w.start x) ≠ Uv w (absSt c o) (w.start o) :=
            fun he => not_ahead_head hloc hh (h4 he)
          omega
        · obtain ⟨-, -, h3, h4⟩ := hc.ord o x hox hoS (Or.inr (Or.inl hp)) (by rw [ho]; omega)
          have hne : Uv w (absSt c x) (w.start x) ≠ Uv w (absSt c o) (w.start o) + w.n :=
            fun he => not_ahead_head hloc hh (h4 he)
          omega
      rw [ho] at hU
      apply hna
      rcases hoS with hpo | hpo | hpo
      · rw [uv_start hpo] at hU; omega
      · obtain ⟨hmem, -, hso, -⟩ := sat_lap (hc.sat o) hpo
        rw [ho] at hmem
        rw [uv_lap hpo] at hU
        have : (absSt c x).j ≤ (absSt c o).j := le_of_mul_add_le hso (by omega)
        exact act_anti _ this hmem
      · obtain ⟨hL, -⟩ := sat_barrier (hc.sat o) hpo
        rw [ho] at hL
        exact act_anti _ hjJ hL
  unfold occupiedBy
  rw [Bool.decide_congr (q := (absSt c o).ph = .follower)]
  · simp only [key]
  constructor
  · rintro ⟨y, -, hly⟩
    rcases sat_stays (hc.sat y) hly with ⟨hfy, hvy⟩ | hhy
    · have : y = o := start_inj hw (by rw [ho, hvy])
      subst this; exact hfy
    · exact absurd (Or.inr (Or.inr hhy)) (hnoLate y)
  · intro hfo
    exact ⟨o, hox, by rw [(sat_follower (hc.sat o) hfo).2.2, ho]⟩

end Read

/-! ## The transition of the acting agent -/

/-- **What the transition of the acting agent `x` at `p` with output `out` keeps**: its new
state is bounded and ideal for its new place (`sat`), an agent of the selection advances its
unrolled index by one from the head of its queue (`sS`), a new follower stopped at the end of its
last circuit from the head of its queue (`sF`), and the facts the order, barrier and message
clauses need. -/
structure Trans (w : UInstance) (c : Cfg logDeploy w.n w.k) (x : Fin w.k) (p : ZMod w.n)
    (out : AS × Option ℕ × Bool) : Prop where
  bnd : Bounded w.n out.1
  sat : SAt w out.1 (if out.2.2 then .toward (p + 1) else .stays p) [] (w.start x)
  sS : IsS out.1 → IsS (absSt c x) ∧
    Uv w out.1 (w.start x) = Uv w (absSt c x) (w.start x) + 1 ∧
    out.2.2 = true ∧ c.loc x = .toward p ∧ (c.queue p).head? = some x
  sF : out.1.ph = .follower → out.1 = absSt c x ∨ ((absSt c x).ph = .lap ∧
    Uv w (absSt c x) (w.start x) = Fv w (w.start x) ∧ c.loc x = .toward p ∧
    (c.queue p).head? = some x)
  sSL : StartLap out.1 → StartLap (absSt c x)
  sLate : 2 ≤ w.k → Late out.1 → ∀ y, y ≠ x → ¬ StartLap (absSt c y)
  sTwo : out.1.ph ≠ .start → out.1.ph ≠ .halt → 2 ≤ w.k
  sMsg : ∀ m, out.2.1 = some m → (absSt c x).ph = .inform ∧ w.start x ∈ leaders (homes w) ∧
    ∃ δ, 1 ≤ δ ∧ δ < gap (leaders (homes w)) (w.start x) ∧
      p = w.start x + (δ : ZMod w.n) ∧ p ∈ homes w ∧ m = msgOf w p ∧
      Passed out.1 δ ∧ ¬ Passed (absSt c x) δ
  sPassMono : ∀ δ, Passed (absSt c x) δ → Passed out.1 δ
  sPassNew : 2 ≤ w.k → w.start x ∈ leaders (homes w) → ∀ δ, 1 ≤ δ →
    δ < gap (leaders (homes w)) (w.start x) → Passed out.1 δ → ¬ Passed (absSt c x) δ →
    p = w.start x + (δ : ZMod w.n) ∧ (p ∈ homes w → ∃ m, out.2.1 = some m)
  sFolEmpty : (absSt c x).ph = .follower → c.inbox x = [] → out.1 = absSt c x
  sFolMsg : (absSt c x).ph = .follower → c.inbox x ≠ [] → out.1.ph = .deploy ∨ out.1.ph = .halt
  sDep : (absSt c x).ph = .deploy → out.1.ph = .deploy ∨ out.1.ph = .halt
  sStartLap : 2 ≤ w.k → StartLap (absSt c x) →
    StartLap out.1 ∨ out.1.ph = .follower ∨ out.1.ph = .barrier

section TransLemmas

variable {w : UInstance} {c : Cfg logDeploy w.n w.k} {x : Fin w.k} {p : ZMod w.n}

/-- The output `aout w.start c x p` of agent `x` acting at `p` in configuration `c` is, by definition, the program `astep w.n w.k` applied to the agent's abstract state `absSt c x` and its view `aview w.start c x p`. This is definitional unfolding, not a proved fact about the transition. -/
theorem aout_eq : aout w.start c x p = astep w.n w.k (absSt c x) (aview w.start c x p) := rfl

/-- From the service precondition `hpre` (agent `x` stays at `p`, or heads towards `p` as the head of the queue at `p`) and the fact `hl` that `x` actually heads towards `q`, conclude `q = p` and that `x` is the head of the queue at `p`. The first alternative is impossible, since a staying agent cannot also be heading towards `q`; the second forces the two target nodes to agree. -/
theorem pre_toward {q : ZMod w.n}
    (hpre : c.loc x = .stays p ∨ (c.loc x = .toward p ∧ (c.queue p).head? = some x))
    (hl : c.loc x = .toward q) : q = p ∧ (c.queue p).head? = some x := by
  rcases hpre with h1 | ⟨h1, h2⟩
  · rw [hl] at h1; cases h1
  · rw [hl] at h1; injection h1 with h1; exact ⟨h1, h2⟩

/-- Casting the successor of a step counter and then adding one in `ZMod w.n` is the same as casting the doubly incremented counter: `h + ((s + 1 : ℕ) : ZMod w.n) + 1 = h + ((s + 1 + 1 : ℕ) : ZMod w.n)`. This is natural-number casting arithmetic, used when advancing a heading by one node. -/
theorem cast_succ_add (h : ZMod w.n) (s : ℕ) :
    h + ((s + 1 : ℕ) : ZMod w.n) + 1 = h + ((s + 1 + 1 : ℕ) : ZMod w.n) := by
  push_cast; ring

/-- The `two_le` clause of the invariant `hc : Inv w c` applied to agent `y`: if the phase of `y`'s abstract state `absSt c y` is neither `.start` nor `.halt` (hypotheses `h1` and `h2`), then the instance has at least two agents, `2 ≤ w.k`. -/
theorem two_le_of (hc : Inv w c) (y : Fin w.k) (h1 : (absSt c y).ph ≠ .start)
    (h2 : (absSt c y).ph ≠ .halt) : 2 ≤ w.k := hc.two_le y h1 h2

/-- An agent `x` whose abstract state is in phase `.start` (`hp`) and whose location satisfies the service precondition `hpre` at `p`, in a well-formed instance (`hw`) satisfying the invariant (`hc`), transitions by its output `aout w.start c x p` in a way that preserves the requirements recorded by `Trans`: the output state is bounded and ideal for its new place, and the order, barrier and message clauses needed for the next invariant step hold. The proof splits on whether `w.k < 2`, when the agent halts immediately, or `2 ≤ w.k`, when it starts its first lap. -/
theorem trans_start (hw : InstanceOk w) (hc : Inv w c)
    (hpre : c.loc x = .stays p ∨ (c.loc x = .toward p ∧ (c.queue p).head? = some x))
    (hp : (absSt c x).ph = .start) : Trans w c x p (aout w.start c x p) := by
  have := neZero_of hw
  obtain ⟨hloc, hX, hib⟩ := sat_start (hc.sat x) hp
  obtain ⟨rfl, hhead⟩ := pre_toward hpre hloc
  have hb := absSt_bounded c x
  rcases Nat.lt_or_ge w.k 2 with hk | hk
  · have hout : aout w.start c x (w.start x) = (⟨.halt, 0, (absSt c x).r⟩, none, false) :=
      astep_start_one hp (by omega)
    have hk1 : w.k = 1 := by have := hw.2.1; omega
    rw [hout]
    refine ⟨⟨Nat.zero_le _, hb.2⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (sat_iff_halt rfl).2 (by simp [finalPos_k_one hw hk1 x])
    · intro h; simp [IsS] at h
    · intro h; simp at h
    · intro h; simp [StartLap] at h
    · intro h; omega
    · intro _ h; simp at h
    · intro m h; simp at h
    · intro δ h; simp [Passed, hp] at h
    · intro h; omega
    · intro h; rw [hp] at h; cases h
    · intro h; rw [hp] at h; cases h
    · intro h; rw [hp] at h; cases h
    · intro h; omega
  · have hout : aout w.start c x (w.start x) = (⟨.lap, 0, LapRec.fresh⟩, none, true) :=
      astep_start_two hp hk
    rw [hout]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Bounded, LapRec.fresh]
    · refine (sat_iff_lap rfl).2 ⟨?_, Nat.zero_le _, ?_, rfl, ?_, rfl⟩
      · simp only [act_zero]; exact mem_homes x
      · simp only [LapRec.fresh]; have := hw.1; omega
      · simp [LapRec.fresh]
    · intro _
      refine ⟨Or.inl hp, ?_, rfl, hloc, hhead⟩
      rw [uv_start hp, uv_lap rfl]
      simp [LapRec.fresh]
    · intro h; simp at h
    · intro _; exact Or.inl hp
    · intro _ h; simp [Late] at h
    · intro _ _; exact hk
    · intro m h; simp at h
    · intro δ h; simp [Passed, hp] at h
    · intro _ _ δ _ _ h; simp [Passed] at h
    · intro h; rw [hp] at h; cases h
    · intro h; rw [hp] at h; cases h
    · intro h; rw [hp] at h; cases h
    · intro _ _; exact Or.inl (Or.inr rfl)

/-- For a well-formed instance (`hw`), a home `h` of some agent (`hh : h ∈ homes w`) that is not a leader (`hnL`), the final position `finalPos (homes w) h` is `h` advanced by `msgOf w h` steps around the ring, i.e. `h + (msgOf w h : ZMod w.n)`. In other words, a non-leader deploys to the node at distance `msgOf w h` from its home. -/
theorem finalPos_eq_msg (hw : InstanceOk w) {h : ZMod w.n} (hh : h ∈ homes w)
    (hnL : h ∉ leaders (homes w)) : finalPos (homes w) h = h + (msgOf w h : ZMod w.n) := by
  have := neZero_of hw
  rw [finalPos_follower hnL, ← add_stepsMsg hh hnL, msgOf, card_homes hw]

theorem trans_barrier (hw : InstanceOk w) (hc : Inv w c)
    (hpre : c.loc x = .stays p ∨ (c.loc x = .toward p ∧ (c.queue p).head? = some x))
    (hp : (absSt c x).ph = .barrier) : Trans w c x p (aout w.start c x p) := by
  have := neZero_of hw
  obtain ⟨hL, hsn, hown, hloc, hib⟩ := sat_barrier (hc.sat x) hp
  obtain ⟨rfl, hhead⟩ := pre_toward hpre hloc
  have hb := absSt_bounded c x
  have hk : 2 ≤ w.k := hc.two_le x (by rw [hp]; decide) (by rw [hp]; decide)
  by_cases hs : (absSt c x).r.s + 1 = w.n
  · rw [aout_eq, astep_barrier_last hp hs]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := hb
      exact ⟨b1, Nat.zero_le _, b3, Nat.zero_le _, b5, b6, b7, b8, b9⟩
    · refine (sat_iff_inform rfl).2 ⟨hL, gap_pos, by simp [tokCount_zero], hown, ?_, rfl⟩
      simp only [ite_true]
      rw [hs, ZMod.natCast_self]
      simp
    · intro h; simp [IsS] at h
    · intro h; simp at h
    · intro h; simp [StartLap] at h
    · intro _ _ y hyx hy
      have hyS : IsS (absSt c y) := by
        rcases hy with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      have hUx := uv_barrier (w := w) (h := w.start x) hp
      have hUy : Uv w (absSt c y) (w.start y) ≤
          (w.start y).val + finalLap (homes w) * w.n + w.n := by
        rcases hy with h | h
        · rw [uv_start h]; have := hw.1; omega
        · obtain ⟨-, hjJ, hsy, -⟩ := sat_lap (hc.sat y) h
          rw [uv_lap h]
          have := Nat.mul_le_mul_right w.n hjJ
          omega
      rw [add_one_mul] at hUx
      have hne : (w.start x).val ≠ (w.start y).val := fun he =>
        hyx (start_inj hw (ZMod.val_injective _ he)).symm
      have hvy := ZMod.val_lt (w.start y)
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · obtain ⟨h1, -, -, -⟩ := hc.ord x y (Ne.symm hyx) (Or.inr (Or.inr hp)) hyS hlt
        omega
      · obtain ⟨-, -, h3, h4⟩ := hc.ord y x hyx hyS (Or.inr (Or.inr hp)) hlt
        have hne' : Uv w (absSt c x) (w.start x) ≠ Uv w (absSt c y) (w.start y) + w.n :=
          fun he => not_ahead_head hloc hhead (h4 he)
        omega
    · intro _ _; exact hk
    · intro m h; simp at h
    · intro δ h; simp [Passed, hp] at h
    · intro _ _ δ h1 _ h; simp [Passed] at h; omega
    · intro h; rw [hp] at h; cases h
    · intro h; rw [hp] at h; cases h
    · intro h; rw [hp] at h; cases h
    · intro _ h; simp [StartLap, hp] at h
  · rw [aout_eq, astep_barrier_mid hp hs]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := hb
      exact ⟨b1, by simp only; omega, b3, b4, b5, b6, b7, b8, b9⟩
    · refine (sat_iff_barrier rfl).2 ⟨hL, by simp only; omega, hown, ?_, rfl⟩
      simp only [ite_true]
      rw [cast_succ_add]
    · intro _
      refine ⟨Or.inr (Or.inr hp), ?_, rfl, hloc, hhead⟩
      rw [uv_barrier rfl, uv_barrier hp]
      dsimp only
      omega
    · intro h; simp at h
    · intro h; simp [StartLap] at h
    · intro _ h; simp [Late] at h
    · intro _ _; exact hk
    · intro m h; simp at h
    · intro δ h; simp [Passed, hp] at h
    · intro _ _ δ _ _ h; simp [Passed] at h
    · intro h; rw [hp] at h; cases h
    · intro h; rw [hp] at h; cases h
    · intro h; rw [hp] at h; cases h
    · intro _ h; simp [StartLap, hp] at h

theorem trans_deploy (hw : InstanceOk w) (hc : Inv w c)
    (hpre : c.loc x = .stays p ∨ (c.loc x = .toward p ∧ (c.queue p).head? = some x))
    (hp : (absSt c x).ph = .deploy) : Trans w c x p (aout w.start c x p) := by
  have := neZero_of hw
  obtain ⟨hnL, hs1, hsm, hloc, hib⟩ := sat_deploy (hc.sat x) hp
  obtain ⟨rfl, hhead⟩ := pre_toward hpre hloc
  have hb := absSt_bounded c x
  have hk : 2 ≤ w.k := hc.two_le x (by rw [hp]; decide) (by rw [hp]; decide)
  have hLate : ∀ y, ¬ StartLap (absSt c y) := fun y hy => hc.bar hk y x hy (Or.inr (Or.inl hp))
  by_cases hs : (absSt c x).r.s ≤ 1
  · rw [aout_eq, astep_deploy_halt hp hs]
    refine ⟨hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine (sat_iff_halt rfl).2 ?_
      simp only [Bool.false_eq_true, ite_false]
      rw [finalPos_eq_msg hw (mem_homes x) hnL]
      congr 2
      congr 1
      omega
    · intro h; simp [IsS] at h
    · intro h; simp at h
    · intro h; simp [StartLap] at h
    · intro _ _ y _; exact hLate y
    · intro _ _; exact hk
    · intro m h; simp at h
    · intro δ h; simp [Passed, hp] at h
    · intro _ hL; exact absurd hL hnL
    · intro h; rw [hp] at h; cases h
    · intro h; rw [hp] at h; cases h
    · intro _; exact Or.inr rfl
    · intro _ h; simp [StartLap, hp] at h
  · rw [aout_eq, astep_deploy_mid hp hs]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := hb
      exact ⟨b1, by simp only; omega, b3, b4, b5, b6, b7, b8, b9⟩
    · refine (sat_iff_deploy rfl).2 ⟨hnL, by simp only; omega, by simp only; omega, ?_, rfl⟩
      simp only [ite_true]
      have : msgOf w (w.start x) - ((absSt c x).r.s - 1) + 1 =
          (msgOf w (w.start x) - (absSt c x).r.s + 1) + 1 := by omega
      rw [this, Nat.cast_succ (msgOf w (w.start x) - (absSt c x).r.s + 1), add_assoc]
    · intro h; simp [IsS] at h
    · intro h; simp at h
    · intro h; simp [StartLap] at h
    · intro _ _ y _; exact hLate y
    · intro _ _; exact hk
    · intro m h; simp at h
    · intro δ h; simp [Passed, hp] at h
    · intro _ hL; exact absurd hL hnL
    · intro h; rw [hp] at h; cases h
    · intro h; rw [hp] at h; cases h
    · intro _; exact Or.inl rfl
    · intro _ h; simp [StartLap, hp] at h

theorem trans_inform (hw : InstanceOk w) (hc : Inv w c)
    (hpre : c.loc x = .stays p ∨ (c.loc x = .toward p ∧ (c.queue p).head? = some x))
    (hp : (absSt c x).ph = .inform) : Trans w c x p (aout w.start c x p) := by
  have := neZero_of hw
  obtain ⟨hL, hsg, hf, hown, hloc, hib⟩ := sat_inform (hc.sat x) hp
  obtain ⟨rfl, hhead⟩ := pre_toward hpre hloc
  have hb := absSt_bounded c x
  have hk : 2 ≤ w.k := hc.two_le x (by rw [hp]; decide) (by rw [hp]; decide)
  have hLate : ∀ y, ¬ StartLap (absSt c y) := fun y hy => hc.bar hk y x hy (Or.inl hp)
  have hgn : gap (leaders (homes w)) (w.start x) ≤ w.n := gap_le
  have hs1n : (absSt c x).r.s + 1 ≤ w.n := by omega
  have hfol : (absSt c x).r.own.2 = fol (homes w) (leaders (homes w)) (w.start x) := by
    rw [hown]; rfl
  have htok : (aview w.start c x (w.start x + (((absSt c x).r.s + 1 : ℕ) : ZMod w.n))).token =
      decide (w.start x + (((absSt c x).r.s + 1 : ℕ) : ZMod w.n) ∈ homes w) := tokenAt_eq _
  by_cases hpH : w.start x + (((absSt c x).r.s + 1 : ℕ) : ZMod w.n) ∈ homes w
  · have htc : tokCount (homes w) (w.start x) ((absSt c x).r.s + 1) = (absSt c x).r.f + 1 := by
      rw [tokCount_succ hs1n, ite_eq_left hpH, hf]
    have htok' : (aview w.start c x (w.start x + (((absSt c x).r.s + 1 : ℕ) : ZMod w.n))).token =
        true := by rw [htok]; simpa using hpH
    by_cases hlt : (absSt c x).r.f < (absSt c x).r.own.2
    · have hsg' : (absSt c x).r.s + 1 < gap (leaders (homes w)) (w.start x) := by
        by_contra hge
        have heq : (absSt c x).r.s = gap (leaders (homes w)) (w.start x) - 1 := by omega
        have : (absSt c x).r.f = fol (homes w) (leaders (homes w)) (w.start x) := by
          rw [hf, heq]; rfl
        omega
      rw [aout_eq, astep_inform_msg hp htok' hlt]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := hb
        exact ⟨b1, by simp only; omega, b3, by simp only; omega, b5, b6, b7, b8, b9⟩
      · refine (sat_iff_inform rfl).2 ⟨hL, hsg', htc.symm, hown, ?_, rfl⟩
        simp only [ite_true]
        rw [cast_succ_add]
      · intro h; simp [IsS] at h
      · intro h; simp at h
      · intro h; simp [StartLap] at h
      · intro _ _ y _; exact hLate y
      · intro _ _; exact hk
      · intro m hm
        simp only [Option.some.injEq] at hm
        refine ⟨hp, hL, (absSt c x).r.s + 1, by omega, hsg', rfl, hpH, ?_, ?_, ?_⟩
        · obtain ⟨hback, hlead⟩ := leaderOf_of_lt hL (by omega : 1 ≤ (absSt c x).r.s + 1) hsg'
          rw [← hm, msgOf, rankOf, hlead, hback, htc]
        · exact Or.inl ⟨rfl, le_refl _⟩
        · rintro (⟨_, h⟩ | h)
          · omega
          · rw [hp] at h; cases h
      · rintro δ (⟨_, hδ⟩ | h)
        · exact Or.inl ⟨rfl, by simp only; omega⟩
        · rw [hp] at h; cases h
      · intro _ _ δ _ _ hP hnP
        have h1 : δ ≤ (absSt c x).r.s + 1 := by
          rcases hP with ⟨_, h⟩ | h
          · exact h
          · simp at h
        have h2 : ¬ δ ≤ (absSt c x).r.s := fun h => hnP (Or.inl ⟨hp, h⟩)
        have hδ : δ = (absSt c x).r.s + 1 := by omega
        subst hδ
        exact ⟨rfl, fun _ => ⟨_, rfl⟩⟩
      · intro h; rw [hp] at h; cases h
      · intro h; rw [hp] at h; cases h
      · intro h; rw [hp] at h; cases h
      · intro _ h; simp [StartLap, hp] at h
    · have hgap : (absSt c x).r.s + 1 = gap (leaders (homes w)) (w.start x) := by
        by_contra hne
        have := tokCount_le_fol hL (show (absSt c x).r.s + 1 < gap (leaders (homes w))
          (w.start x) by omega)
        omega
      rw [aout_eq, astep_inform_halt hp htok' hlt]
      refine ⟨hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine (sat_iff_halt rfl).2 ?_
        simp only [Bool.false_eq_true, ite_false]
        rw [finalPos_leader hL, hgap]
      · intro h; simp [IsS] at h
      · intro h; simp at h
      · intro h; simp [StartLap] at h
      · intro _ _ y _; exact hLate y
      · intro _ _; exact hk
      · intro m h; simp at h
      · intro δ _; exact Or.inr rfl
      · intro _ _ δ _ hδg _ hnP
        exfalso
        exact hnP (Or.inl ⟨hp, by omega⟩)
      · intro h; rw [hp] at h; cases h
      · intro h; rw [hp] at h; cases h
      · intro h; rw [hp] at h; cases h
      · intro _ h; simp [StartLap, hp] at h
  · have htok' : (aview w.start c x (w.start x + (((absSt c x).r.s + 1 : ℕ) : ZMod w.n))).token =
        false := by rw [htok]; simpa using hpH
    have hsg' : (absSt c x).r.s + 1 < gap (leaders (homes w)) (w.start x) := by
      by_contra hge
      have heq : (absSt c x).r.s + 1 = gap (leaders (homes w)) (w.start x) := by omega
      apply hpH
      rw [heq]
      exact leaders_subset (add_gap_mem hL)
    have htc : tokCount (homes w) (w.start x) ((absSt c x).r.s + 1) = (absSt c x).r.f := by
      rw [tokCount_succ hs1n, ite_eq_right hpH, hf, add_zero]
    rw [aout_eq, astep_inform_skip hp htok']
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := hb
      exact ⟨b1, by simp only; omega, b3, b4, b5, b6, b7, b8, b9⟩
    · refine (sat_iff_inform rfl).2 ⟨hL, hsg', htc.symm, hown, ?_, rfl⟩
      simp only [ite_true]
      rw [cast_succ_add]
    · intro h; simp [IsS] at h
    · intro h; simp at h
    · intro h; simp [StartLap] at h
    · intro _ _ y _; exact hLate y
    · intro _ _; exact hk
    · intro m h; simp at h
    · rintro δ (⟨_, hδ⟩ | h)
      · exact Or.inl ⟨rfl, by simp only; omega⟩
      · rw [hp] at h; cases h
    · intro _ _ δ _ _ hP hnP
      have h1 : δ ≤ (absSt c x).r.s + 1 := by
        rcases hP with ⟨_, h⟩ | h
        · exact h
        · simp at h
      have h2 : ¬ δ ≤ (absSt c x).r.s := fun h => hnP (Or.inl ⟨hp, h⟩)
      have hδ : δ = (absSt c x).r.s + 1 := by omega
      subst hδ
      exact ⟨rfl, fun h => absurd h hpH⟩
    · intro h; rw [hp] at h; cases h
    · intro h; rw [hp] at h; cases h
    · intro h; rw [hp] at h; cases h
    · intro _ h; simp [StartLap, hp] at h

theorem trans_follower (hw : InstanceOk w) (hc : Inv w c)
    (hpre : c.loc x = .stays p ∨ (c.loc x = .toward p ∧ (c.queue p).head? = some x))
    (hp : (absSt c x).ph = .follower) : Trans w c x p (aout w.start c x p) := by
  have := neZero_of hw
  obtain ⟨hnL, hj, hloc⟩ := sat_follower (hc.sat x) hp
  have hpx : p = w.start x := by
    rcases hpre with h1 | ⟨h1, _⟩
    · rw [hloc] at h1; injection h1 with h1; exact h1.symm
    · rw [hloc] at h1; cases h1
  subst hpx
  have hk : 2 ≤ w.k := hc.two_le x (by rw [hp]; decide) (by rw [hp]; decide)
  have hb := absSt_bounded c x
  have hsat0 : SAt w (absSt c x) (.stays (w.start x)) [] (w.start x) := by
    have := hc.sat x; rw [hloc] at this; exact sat_inbox this rfl []
  by_cases hin : c.inbox x = []
  · rw [aout_eq, astep_follower_nil hp (by simp [aview, hin])]
    refine ⟨hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using hsat0
    · intro h; simp [IsS, hp] at h
    · intro _; exact Or.inl rfl
    · intro h; simp [StartLap, hp] at h
    · intro _ h; simp [Late, hp] at h
    · intro _ _; exact hk
    · intro m h; simp at h
    · intro δ h; exact h
    · intro _ hL; exact absurd hL hnL
    · intro _ _; rfl
    · intro _ h; exact absurd hin h
    · intro h; rw [hp] at h; cases h
    · intro _ h; simp [StartLap, hp] at h
  · obtain ⟨hlead, -, -, -⟩ := follower_decomp (mem_homes x) hnL
    obtain ⟨a, ha⟩ := exists_of_mem_homes (leaders_subset hlead)
    have hM := hc.msg hk x a hnL ha
    have hPa : Passed (absSt c a) (back (homes w) (w.start x)) := by
      by_contra hP
      exact hin ((hM.1 hP).2 hp)
    obtain ⟨m, hm, hmv⟩ : ∃ m : Fin (logDeploy.msgs w.n w.k),
        c.inbox x = [m] ∧ m.val = msgOf w (w.start x) := by
      rcases hM.2 hPa with ⟨_, m, hm, hmv⟩ | h | h
      · exact ⟨m, hm, hmv⟩
      · rw [hp] at h; cases h
      · rw [hp] at h; cases h
    have hview : (aview w.start c x (w.start x)).inbox = [m.val] := by simp [aview, hm]
    have hLateA : Late (absSt c a) := by
      rcases hPa with ⟨h1, _⟩ | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inr h1)
    have hnoSL : ∀ y, ¬ StartLap (absSt c y) := fun y hy => hc.bar hk y a hy hLateA
    by_cases hm0 : m.val = 0
    · rw [aout_eq, astep_follower_zero hp (by rw [hview, hm0])]
      refine ⟨hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine (sat_iff_halt rfl).2 ?_
        simp only [Bool.false_eq_true, ite_false]
        rw [finalPos_eq_msg hw (mem_homes x) hnL, ← hmv, hm0]
        simp
      · intro h; simp [IsS] at h
      · intro h; simp at h
      · intro h; simp [StartLap] at h
      · intro _ _ y _; exact hnoSL y
      · intro _ _; exact hk
      · intro m h; simp at h
      · intro δ _; exact Or.inr rfl
      · intro _ hL; exact absurd hL hnL
      · intro _ h; exact absurd h hin
      · intro _ _; exact Or.inr rfl
      · intro h; rw [hp] at h; cases h
      · intro _ h; simp [StartLap, hp] at h
    · rw [aout_eq, astep_follower_pos hp hview hm0]
      have hmn : m.val < w.n + 1 := m.isLt
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := hb
        exact ⟨b1, by simp only; omega, b3, b4, b5, b6, b7, b8, b9⟩
      · refine (sat_iff_deploy rfl).2 ⟨hnL, by simp only; omega, by simp only; omega, ?_, rfl⟩
        simp only [ite_true]
        rw [← hmv, Nat.sub_self, Nat.zero_add, Nat.cast_one]
      · intro h; simp [IsS] at h
      · intro h; simp at h
      · intro h; simp [StartLap] at h
      · intro _ _ y _; exact hnoSL y
      · intro _ _; exact hk
      · intro m h; simp at h
      · intro δ h; simp [Passed, hp] at h
      · intro _ hL; exact absurd hL hnL
      · intro _ h; exact absurd h hin
      · intro _ _; exact Or.inl rfl
      · intro h; rw [hp] at h; cases h
      · intro _ h; simp [StartLap, hp] at h

theorem bounded_lapFold {n : ℕ} {H A : Finset (ZMod n)} {h : ZMod n} {j s : ℕ}
    (hkn : H.card ≤ n) (hs : s ≤ n) (hj : j ≤ n) (ph : Phase) :
    Bounded n ⟨ph, j, lapFold n H A h s⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := lapFold_bounded (A := A) (h := h) hkn hs
  exact ⟨hj, by simp only; rw [lapFold_s]; exact hs, h1, h2, h3, h4, h5, h6, h7⟩

theorem trans_lap (hw : InstanceOk w) (hc : Inv w c)
    (hpre : c.loc x = .stays p ∨ (c.loc x = .toward p ∧ (c.queue p).head? = some x))
    (hp : (absSt c x).ph = .lap) : Trans w c x p (aout w.start c x p) := by
  classical
  have := neZero_of hw
  obtain ⟨hhj, hjJ, hsn, hr, hloc, hib⟩ := sat_lap (hc.sat x) hp
  obtain ⟨rfl, hhead⟩ := pre_toward hpre hloc
  have hk : 2 ≤ w.k := hc.two_le x (by rw [hp]; decide) (by rw [hp]; decide)
  have hJn := finalLap_lt hw
  have hkn : (homes w).card ≤ w.n := by rw [card_homes hw]; exact hw.2.2.1
  have hstep : lapStep w.n (absSt c x).r
      (aview w.start c x (w.start x + (((absSt c x).r.s + 1 : ℕ) : ZMod w.n))).token
      (aview w.start c x (w.start x + (((absSt c x).r.s + 1 : ℕ) : ZMod w.n))).occupied =
      lapFold w.n (homes w) (act (homes w) (absSt c x).j) (w.start x) ((absSt c x).r.s + 1) := by
    rw [lapFold, ← hr]
    by_cases hlast : (absSt c x).r.s + 1 = w.n
    · exact lapStep_last hlast _ _ _ _
    · show lapStep w.n (absSt c x).r
          (tokenAt w.start (w.start x + (((absSt c x).r.s + 1 : ℕ) : ZMod w.n)))
          (occupiedBy c x (w.start x + (((absSt c x).r.s + 1 : ℕ) : ZMod w.n))) = _
      rw [tokenAt_eq]
      by_cases hpH : w.start x + (((absSt c x).r.s + 1 : ℕ) : ZMod w.n) ∈ homes w
      · rw [read_occ hw hc hp (by omega) rfl hhead hpH]
        congr 1
        exact decide_eq_decide.2 ⟨fun h => ⟨hpH, h⟩, fun h => h.2⟩
      · rw [decide_eq_false hpH, lapStep_notok _ false,
          lapStep_notok false (decide (w.start x + (((absSt c x).r.s + 1 : ℕ) : ZMod w.n) ∈
            homes w ∧ w.start x + (((absSt c x).r.s + 1 : ℕ) : ZMod w.n) ∉
              act (homes w) (absSt c x).j))]
  have hcommon : ∀ (out : AS × Option ℕ × Bool), out.2.1 = none →
      (out.1.ph = .lap ∨ out.1.ph = .barrier ∨ out.1.ph = .follower) →
      (out.2.2 = true → IsS out.1 ∧
        Uv w out.1 (w.start x) = Uv w (absSt c x) (w.start x) + 1) →
      (out.1.ph = .follower → (absSt c x).ph = .lap ∧
        Uv w (absSt c x) (w.start x) = Fv w (w.start x) ∧ out.2.2 = false) →
      (out.1.ph = .lap ∨ out.1.ph = .barrier → out.2.2 = true) →
      Bounded w.n out.1 →
      SAt w out.1 (if out.2.2 then .toward (w.start x + (((absSt c x).r.s + 1 : ℕ) : ZMod w.n) + 1)
        else .stays (w.start x + (((absSt c x).r.s + 1 : ℕ) : ZMod w.n))) [] (w.start x) →
      Trans w c x (w.start x + (((absSt c x).r.s + 1 : ℕ) : ZMod w.n)) out := by
    intro out hmsg hph hmv hfol hmv' hbnd hsat
    have hnl : ¬ Late out.1 := by
      rcases hph with h | h | h <;> simp [Late, h]
    have hnP : ∀ δ, ¬ Passed out.1 δ := by
      intro δ; rcases hph with h | h | h <;> simp [Passed, h]
    refine ⟨hbnd, hsat, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hS
      have hm : out.2.2 = true := by
        rcases hS with h | h | h
        · rcases hph with h' | h' | h' <;> rw [h] at h' <;> cases h'
        · exact hmv' (Or.inl h)
        · exact hmv' (Or.inr h)
      obtain ⟨-, hU⟩ := hmv hm
      exact ⟨Or.inr (Or.inl hp), hU, hm, hloc, hhead⟩
    · intro hf
      obtain ⟨h1, h2, -⟩ := hfol hf
      exact Or.inr ⟨h1, h2, hloc, hhead⟩
    · intro _; exact Or.inr hp
    · intro _ h; exact absurd h hnl
    · intro _ _; exact hk
    · intro m h; rw [hmsg] at h; cases h
    · intro δ h; simp [Passed, hp] at h
    · intro _ _ δ _ _ h; exact absurd h (hnP δ)
    · intro h; rw [hp] at h; cases h
    · intro h; rw [hp] at h; cases h
    · intro h; rw [hp] at h; cases h
    · intro _ _
      rcases hph with h | h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
  by_cases hlast : (absSt c x).r.s + 1 = w.n
  · have hpe : w.start x + (((absSt c x).r.s + 1 : ℕ) : ZMod w.n) = w.start x := by
      rw [hlast, ZMod.natCast_self, add_zero]
    have hstepn : lapStep w.n (absSt c x).r
        (aview w.start c x (w.start x + (((absSt c x).r.s + 1 : ℕ) : ZMod w.n))).token
        (aview w.start c x (w.start x + (((absSt c x).r.s + 1 : ℕ) : ZMod w.n))).occupied =
        lapFold w.n (homes w) (act (homes w) (absSt c x).j) (w.start x) w.n := by
      rw [hstep, hlast]
    have hsn' : (lapStep w.n (absSt c x).r
        (aview w.start c x (w.start x + (((absSt c x).r.s + 1 : ℕ) : ZMod w.n))).token
        (aview w.start c x (w.start x + (((absSt c x).r.s + 1 : ℕ) : ZMod w.n))).occupied).s =
        w.n := by rw [hstepn, lapFold_s]
    have hA : act (homes w) (absSt c x).j ⊆ homes w := act_subset _ _
    have hUx := uv_lap (w := w) (h := w.start x) hp
    by_cases hI : Identical (homes w) (act (homes w) (absSt c x).j)
    · have hjeq : (absSt c x).j = finalLap (homes w) := by
        by_contra hne
        exact not_identical_of_lt (lt_of_le_of_ne hjJ hne) hI
      have hdec := lapFold_leader (n := w.n) hA hhj hI
      have hL : w.start x ∈ leaders (homes w) := by unfold leaders; rw [← hjeq]; exact hhj
      rw [aout_eq, astep_lap_leader hp hsn' (by rw [hstepn]; exact hdec), hstepn]
      apply hcommon _ rfl (Or.inr (Or.inl rfl))
      · intro _
        refine ⟨Or.inr (Or.inr rfl), ?_⟩
        rw [uv_barrier rfl, hUx, hjeq, add_one_mul]
        dsimp only
        omega
      · intro h; simp at h
      · intro _; rfl
      · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
          lapFold_bounded (A := act (homes w) (absSt c x).j) (h := w.start x) hkn (le_refl w.n)
        exact ⟨by dsimp only; omega, Nat.zero_le _, h1, h2, h3, h4, h5, h6, h7⟩
      · refine (sat_iff_barrier rfl).2 ⟨hL, by have := hw.1; simp only; omega, ?_, ?_, rfl⟩
        · show (lapFold w.n (homes w) (act (homes w) (absSt c x).j) (w.start x) w.n).own = _
          rw [lapFold_own hA hhj, hjeq]; rfl
        · simp only [ite_true, hpe]
          simp
    · have hjlt : (absSt c x).j < finalLap (homes w) := by
        refine lt_of_le_of_ne hjJ (fun he => hI ?_)
        rw [he]; exact identical_finalLap (homes_nonempty hw)
      by_cases hS : Survives (homes w) (act (homes w) (absSt c x).j) (w.start x)
      · have hdec := lapFold_next (n := w.n) hA hhj hI hS
        rw [aout_eq, astep_lap_next hp hsn' (by rw [hstepn]; exact hdec)]
        apply hcommon _ rfl (Or.inl rfl)
        · intro _
          refine ⟨Or.inr (Or.inl rfl), ?_⟩
          rw [uv_lap rfl, hUx, add_one_mul]
          simp only [LapRec.fresh]
          omega
        · intro h; simp at h
        · intro _; rfl
        · simp only [Bounded, LapRec.fresh]; omega
        · refine (sat_iff_lap rfl).2 ⟨?_, by simp only; omega, ?_, rfl, ?_, rfl⟩
          · rw [act_succ_of_lt hjlt]
            exact Finset.mem_filter.2 ⟨hhj, hS⟩
          · simp only [LapRec.fresh]; have := hw.1; omega
          · simp only [ite_true, hpe, LapRec.fresh]
            simp
      · have hdec := lapFold_follower (n := w.n) hA hhj hI hS
        rw [aout_eq, astep_lap_follower hp hsn' (by rw [hstepn]; exact hdec), hstepn]
        have hnot : w.start x ∉ act (homes w) ((absSt c x).j + 1) := by
          rw [act_succ_of_lt hjlt]
          intro hm
          exact hS (Finset.mem_filter.1 hm).2
        have helim : elimLap (homes w) (w.start x) = (absSt c x).j := by
          have h1 := (mem_act_iff (mem_homes x) hjJ).1 hhj
          have h2 := mt (mem_act_iff (mem_homes x) (show (absSt c x).j + 1 ≤ finalLap (homes w)
            by omega)).2 hnot
          omega
        have hnL : w.start x ∉ leaders (homes w) := fun hm =>
          hnot (act_anti _ (show (absSt c x).j + 1 ≤ finalLap (homes w) by omega) hm)
        apply hcommon _ rfl (Or.inr (Or.inr rfl))
        · intro h; simp at h
        · intro _
          refine ⟨hp, ?_, rfl⟩
          rw [hUx, Fv, helim, add_one_mul]
          omega
        · intro h; simp at h
        · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
            lapFold_bounded (A := act (homes w) (absSt c x).j) (h := w.start x) hkn (le_refl w.n)
          exact ⟨by dsimp only; omega, by simp only; rw [lapFold_s], h1, h2, h3, h4, h5, h6, h7⟩
        · refine (sat_iff_follower rfl).2 ⟨hnL, helim.symm, ?_⟩
          simp only [Bool.false_eq_true, ite_false, hpe]
  · rw [aout_eq, astep_lap_mid hp (by rw [hstep, lapFold_s]; exact hlast), hstep]
    apply hcommon _ rfl (Or.inl rfl)
    · intro _
      refine ⟨Or.inr (Or.inl rfl), ?_⟩
      rw [uv_lap rfl, uv_lap hp]
      dsimp only
      rw [lapFold_s]
      omega
    · intro h; simp at h
    · intro _; rfl
    · exact bounded_lapFold hkn (by omega) (by omega) _
    · refine (sat_iff_lap rfl).2 ⟨hhj, hjJ, ?_, ?_, ?_, rfl⟩
      · dsimp only; rw [lapFold_s]; omega
      · rw [lapFold_s]
      · simp only [ite_true]
        try dsimp only
        rw [lapFold_s, cast_succ_add]

end TransLemmas

/-! ## One event keeps the invariant -/

section Preserve

variable {w : UInstance} {c : Cfg logDeploy w.n w.k} {x : Fin w.k} {p : ZMod w.n}

theorem trans_all (hw : InstanceOk w) (hc : Inv w c)
    (hpre : c.loc x = .stays p ∨ (c.loc x = .toward p ∧ (c.queue p).head? = some x))
    (hnh : (absSt c x).ph ≠ .halt) : Trans w c x p (aout w.start c x p) := by
  cases hp : (absSt c x).ph
  · exact trans_start hw hc hpre hp
  · exact trans_lap hw hc hpre hp
  · exact trans_follower hw hc hpre hp
  · exact trans_barrier hw hc hpre hp
  · exact trans_inform hw hc hpre hp
  · exact trans_deploy hw hc hpre hp
  · exact absurd hp hnh

theorem not_startLap_late {y : AS} (h1 : StartLap y) (h2 : Late y) : False := by
  rcases h1 with h | h <;> rcases h2 with h' | h' | h' <;> rw [h] at h' <;> cases h'

theorem not_isS_follower {y : AS} (h1 : IsS y) (h2 : y.ph = .follower) : False := by
  rcases h1 with h | h | h <;> rw [h] at h2 <;> cases h2

theorem sat_loc_stays_follower {y : Fin w.k} (hc : Inv w c) (hf : (absSt c y).ph = .follower) :
    c.loc y = .stays (w.start y) := (sat_follower (hc.sat y) hf).2.2

/-- The message clause after one served event. -/
theorem msg_step (hw : InstanceOk w) (hc : Inv w c) {c' : Cfg logDeploy w.n w.k}
    (hs : Step w.start c c' x p) (ht : Trans w c x p (aout w.start c x p))
    (hnh : (absSt c x).ph ≠ .halt) (hx' : absSt c' x = (aout w.start c x p).1)
    (hsat' : ∀ y, SAt w (absSt c' y) (c'.loc y) (c'.inbox y) (w.start y)) :
    2 ≤ w.k → ∀ o a, w.start o ∉ leaders (homes w) →
      w.start a = leaderOf (homes w) (w.start o) →
      MAt w (absSt c' a) (absSt c' o) (c'.inbox o) (w.start o) := by
  have := neZero_of hw
  intro hk o a hoL ha
  have hst := hs.st_ne
  obtain ⟨hlead, hb1, hbg, hdec⟩ := follower_decomp (mem_homes o) hoL
  rw [← ha] at hlead hbg hdec
  have hao : a ≠ o := by
    intro h; rw [h] at hlead; exact hoL hlead
  have hM := hc.msg hk o a hoL ha
  have hbn : back (homes w) (w.start o) < w.n := back_lt
  -- a message at `p` reaches the follower `o` staying at `p` only from its leader
  have hmsgF : ∀ m, (aout w.start c x p).2.1 = some m → c.loc o = .stays p →
      (absSt c o).ph = .follower → x = a ∧ p = w.start o ∧ ∃ δ', δ' < w.n ∧
        p = w.start x + (δ' : ZMod w.n) ∧ Passed (aout w.start c x p).1 δ' ∧
        ¬ Passed (absSt c x) δ' := by
    intro m hm hlo hfo
    obtain ⟨_, hxL, δ', h1, h2, hpd, hpH, hmm, hP', hnP⟩ := ht.sMsg m hm
    have hpo : p = w.start o := by
      have := (sat_follower (hc.sat o) hfo).2.2
      rw [hlo] at this; injection this
    obtain ⟨-, hl⟩ := leaderOf_of_lt hxL h1 h2
    rw [← hpd, hpo] at hl
    refine ⟨start_inj hw (by rw [ha, hl]), hpo, δ', lt_of_lt_of_le h2 gap_le, hpd, hP', hnP⟩
  have hsame : ∀ δ', δ' < w.n → p = w.start a + (δ' : ZMod w.n) → p = w.start o →
      δ' = back (homes w) (w.start o) := by
    intro δ' hδ' hpd hpo
    apply natCast_inj_of_lt hδ' hbn
    exact add_left_cancel (hpd.symm.trans (hpo.trans hdec.symm))
  have hnone : ∀ (hox : o ≠ x), ¬ (c.loc o = .stays p ∧ (aout w.start c x p).2.1 ≠ none) →
      c'.inbox o = c.inbox o := by
    intro hox hcon
    apply hs.inbox_none o hox
    by_cases hlo : c.loc o = .stays p
    · right; by_contra hne; exact hcon ⟨hlo, hne⟩
    · left; exact hlo
  by_cases hxo : x = o
  · subst hxo
    rw [hst a hao, hx', hs.inbox_x]
    refine ⟨fun hnP => ?_, fun hP => ?_⟩
    · obtain ⟨h1, h2⟩ := hM.1 hnP
      rcases h1 with hSL | hF
      · rcases ht.sStartLap hk hSL with h | h | h
        · exact ⟨Or.inl h, fun _ => rfl⟩
        · exact ⟨Or.inr h, fun _ => rfl⟩
        · exfalso
          have := hsat' x
          rw [hx'] at this
          exact hoL (sat_barrier this h).1
      · rw [ht.sFolEmpty hF (h2 hF)]; exact ⟨Or.inr hF, fun _ => rfl⟩
    · rcases hM.2 hP with ⟨hF, m, hm, -⟩ | hD | hH
      · right; exact ht.sFolMsg hF (by rw [hm]; simp)
      · right; exact ht.sDep hD
      · exact absurd hH hnh
  · have hox : o ≠ x := fun h => hxo h.symm
    by_cases hxa : x = a
    · subst hxa
      rw [hx', hst o hox]
      by_cases hP : Passed (absSt c x) (back (homes w) (w.start o))
      · have hP' := ht.sPassMono _ hP
        refine ⟨fun h => absurd hP' h, fun _ => ?_⟩
        rcases hM.2 hP with ⟨hF, m, hm, hmv⟩ | hD | hH
        · left
          refine ⟨hF, m, ?_, hmv⟩
          rw [← hm]
          apply hnone hox
          rintro ⟨hlo, hne⟩
          obtain ⟨m', hm'⟩ := Option.ne_none_iff_exists'.1 hne
          obtain ⟨-, hpo, δ', hδ', hpd, -, hnP⟩ := hmsgF m' hm' hlo hF
          exact hnP (hsame δ' hδ' hpd hpo ▸ hP)
        · exact Or.inr (Or.inl hD)
        · exact Or.inr (Or.inr hH)
      · obtain ⟨h1, h2⟩ := hM.1 hP
        by_cases hP' : Passed (aout w.start c x p).1 (back (homes w) (w.start o))
        · refine ⟨fun h => absurd hP' h, fun _ => ?_⟩
          obtain ⟨hpd, hpm⟩ := ht.sPassNew hk hlead _ hb1 hbg hP' hP
          have hpo : p = w.start o := hpd.trans hdec
          obtain ⟨m, hm⟩ := hpm (hpo ▸ mem_homes o)
          obtain ⟨hinf, -, δ', -, -, -, -, hmm, -⟩ := ht.sMsg m hm
          have hF : (absSt c o).ph = .follower := by
            rcases h1 with hSL | hF
            · exact absurd (Or.inl hinf) (hc.bar hk o x hSL)
            · exact hF
          have hlo : c.loc o = .stays p := by
            rw [hpo]; exact (sat_follower (hc.sat o) hF).2.2
          obtain ⟨b, hb, hbv⟩ := hs.inbox_some o hox hlo m hm
          left
          refine ⟨hF, b, by rw [hb, h2 hF]; rfl, ?_⟩
          rw [hbv, hmm, hpo]
          have : msgOf w (w.start o) < w.n := stepsMsg_lt
          omega
        · refine ⟨fun _ => ⟨h1, fun hF => ?_⟩, fun h => absurd h hP'⟩
          rw [← h2 hF]
          apply hnone hox
          rintro ⟨hlo, hne⟩
          obtain ⟨m', hm'⟩ := Option.ne_none_iff_exists'.1 hne
          obtain ⟨-, hpo, δ', hδ', hpd, hP'', -⟩ := hmsgF m' hm' hlo hF
          exact hP' (hsame δ' hδ' hpd hpo ▸ hP'')
    · have hax : a ≠ x := fun h => hxa h.symm
      rw [hst a hax, hst o hox]
      by_cases hin : c'.inbox o = c.inbox o
      · rw [hin]; exact hM
      · have hcon : c.loc o = .stays p ∧ (aout w.start c x p).2.1 ≠ none := by
          by_contra hcon
          exact hin (hnone hox hcon)
        obtain ⟨hlo, hne⟩ := hcon
        obtain ⟨m', hm'⟩ := Option.ne_none_iff_exists'.1 hne
        rcases sat_stays (hc.sat o) hlo with ⟨hF, -⟩ | hH
        · exact absurd (hmsgF m' hm' hlo hF).1 hxa
        · have hP : Passed (absSt c a) (back (homes w) (w.start o)) := by
            by_contra hnP
            rcases (hM.1 hnP).1 with h | h
            · rcases h with h | h <;> rw [hH] at h <;> cases h
            · rw [hH] at h; cases h
          exact ⟨fun h => absurd hP h, fun _ => Or.inr (Or.inr hH)⟩

/-- **One served event keeps the invariant.** -/
theorem inv_step (hw : InstanceOk w) (hc : Inv w c) {c' : Cfg logDeploy w.n w.k}
    (hs : Step w.start c c' x p) (ht : Trans w c x p (aout w.start c x p)) (hq' : QueuesOk c')
    (hnh : (absSt c x).ph ≠ .halt) : Inv w c' := by
  have := neZero_of hw
  have hx' : absSt c' x = (aout w.start c x p).1 := by rw [hs.st_x, toA_ofA ht.bnd]
  have hst : ∀ y, y ≠ x → absSt c' y = absSt c y := hs.st_ne
  have hsat' : ∀ y, SAt w (absSt c' y) (c'.loc y) (c'.inbox y) (w.start y) := by
    intro y
    by_cases hyx : y = x
    · subst hyx; rw [hx', hs.loc_x, hs.inbox_x]; exact ht.sat
    · rw [hst y hyx, hs.loc_ne y hyx]
      by_cases hstay : ∃ q, c.loc y = .stays q
      · obtain ⟨q, hq⟩ := hstay
        have := hc.sat y
        rw [hq] at this ⊢
        exact sat_inbox this rfl _
      · rw [hs.inbox_none y hyx (Or.inl (fun h => hstay ⟨p, h⟩))]
        exact hc.sat y
  have hlocS : ∀ y, IsS (absSt c y) →
      c.loc y = .toward ((Uv w (absSt c y) (w.start y) : ℕ) : ZMod w.n) :=
    fun y h => loc_of_S (hc.sat y) h
  have hp1 : p + 1 ≠ p := add_one_ne (by have := hw.1; omega) p
  refine ⟨hq', hsat', ?_, ?_, ?_, ?_, ?_⟩
  · -- two_le
    intro y h1 h2
    by_cases hyx : y = x
    · subst hyx; rw [hx'] at h1 h2; exact ht.sTwo h1 h2
    · rw [hst y hyx] at h1 h2; exact hc.two_le y h1 h2
  · -- ord
    intro a b hab haS hbS hval
    by_cases hax : a = x
    · subst hax
      have hbx : b ≠ a := Ne.symm hab
      rw [hx'] at haS
      obtain ⟨hS0, hU, hmv, hlx, hhx⟩ := ht.sS haS
      rw [hst b hbx] at hbS
      obtain ⟨h1, h2, h3, h4⟩ := hc.ord a b hab hS0 hbS hval
      have hcast : ((Uv w (absSt c a) (w.start a) : ℕ) : ZMod w.n) = p := by
        have := hlocS a hS0; rw [hlx] at this; injection this with this; exact this.symm
      have hne : Uv w (absSt c a) (w.start a) ≠ Uv w (absSt c b) (w.start b) :=
        fun he => not_ahead_head hlx hhx (h2 he)
      unfold OrdPair
      rw [hx', hst b hbx, hU]
      refine ⟨by omega, fun he => ?_, by omega, fun he => by omega⟩
      refine ahead_tail hs hc.queues hq' hlx hmv hp1 hbx ?_
      rw [hs.loc_ne b hbx, hlocS b hbS, ← he]
      push_cast
      rw [hcast]
    · rw [hst a hax] at haS
      by_cases hbx : b = x
      · subst hbx
        rw [hx'] at hbS
        obtain ⟨hS0, hU, hmv, hlx, hhx⟩ := ht.sS hbS
        obtain ⟨h1, h2, h3, h4⟩ := hc.ord a b hab haS hS0 hval
        have hcast : ((Uv w (absSt c b) (w.start b) : ℕ) : ZMod w.n) = p := by
          have := hlocS b hS0; rw [hlx] at this; injection this with this; exact this.symm
        have hne : Uv w (absSt c b) (w.start b) ≠ Uv w (absSt c a) (w.start a) + w.n :=
          fun he => not_ahead_head hlx hhx (h4 he)
        unfold OrdPair
        rw [hx', hst a hax, hU]
        refine ⟨by omega, fun he => by omega, by omega, fun he => ?_⟩
        refine ahead_tail hs hc.queues hq' hlx hmv hp1 hax ?_
        rw [hs.loc_ne a hax, hlocS a haS]
        have : ((Uv w (absSt c a) (w.start a) : ℕ) : ZMod w.n) =
            ((Uv w (absSt c a) (w.start a) + w.n : ℕ) : ZMod w.n) := by
          push_cast; rw [ZMod.natCast_self, add_zero]
        rw [this, ← he]
        push_cast
        rw [hcast]
      · rw [hst b hbx] at hbS
        obtain ⟨h1, h2, h3, h4⟩ := hc.ord a b hab haS hbS hval
        unfold OrdPair
        rw [hst a hax, hst b hbx]
        exact ⟨h1, fun he => ahead_step hs hc.queues hbx hax (h2 he), h3,
          fun he => ahead_step hs hc.queues hax hbx (h4 he)⟩
  · -- fol
    intro i o hiS hfo
    by_cases hix : i = x
    · subst hix
      rw [hx'] at hiS
      obtain ⟨hS0, hU, -⟩ := ht.sS hiS
      have hox : o ≠ i := by
        rintro rfl
        rw [hx'] at hfo
        exact not_isS_follower hiS hfo
      rw [hst o hox] at hfo
      obtain ⟨h1, h2⟩ := hc.fol i o hS0 hfo
      rw [hx', hU]
      exact ⟨fun h => by have := h1 h; omega, fun h => by have := h2 h; omega⟩
    · rw [hst i hix] at hiS
      rw [hst i hix]
      by_cases hox : o = x
      · subst hox
        rw [hx'] at hfo
        rcases ht.sF hfo with heq | ⟨hlap, hUF, hlx, hhx⟩
        · exact hc.fol i o hiS (by rw [← heq]; exact hfo)
        · have hoS : IsS (absSt c o) := Or.inr (Or.inl hlap)
          constructor
          · intro hlt
            obtain ⟨-, -, h3, h4⟩ := hc.ord i o hix hiS hoS hlt
            have hne : Uv w (absSt c o) (w.start o) ≠ Uv w (absSt c i) (w.start i) + w.n :=
              fun he => not_ahead_head hlx hhx (h4 he)
            omega
          · intro hlt
            obtain ⟨h1, h2, -, -⟩ := hc.ord o i (Ne.symm hix) hoS hiS hlt
            have hne : Uv w (absSt c o) (w.start o) ≠ Uv w (absSt c i) (w.start i) :=
              fun he => not_ahead_head hlx hhx (h2 he)
            omega
      · rw [hst o hox] at hfo
        exact hc.fol i o hiS hfo
  · -- bar
    intro hk a b haSL hbL
    by_cases hax : a = x
    · subst hax
      rw [hx'] at haSL
      have h0 := ht.sSL haSL
      by_cases hbx : b = a
      · subst hbx; rw [hx'] at hbL; exact not_startLap_late haSL hbL
      · rw [hst b hbx] at hbL; exact hc.bar hk a b h0 hbL
    · rw [hst a hax] at haSL
      by_cases hbx : b = x
      · subst hbx; rw [hx'] at hbL; exact ht.sLate hk hbL a hax haSL
      · rw [hst b hbx] at hbL; exact hc.bar hk a b haSL hbL
  · -- msg
    exact msg_step hw hc hs ht hnh hx' hsat'

end Preserve

/-! ## Every execution keeps the invariant -/

section Run

variable {w : UInstance}

/-- **One event keeps the invariant.** -/
theorem inv_event (hw : InstanceOk w) (c : Cfg logDeploy w.n w.k) (hc : Inv w c) (i : Fin w.k) :
    Inv w (event logDeploy w.start c i) := by
  by_cases hs : Served c i
  · cases hl : c.loc i with
    | stays p =>
      by_cases hh : (absSt c i).ph = .halt
      · rw [event_halted _ c i p hl hh]; exact hc
      · exact inv_step hw hc (step_of_stays _ c i p hl hh) (trans_all hw hc (Or.inl hl) hh)
          (event_queuesOk _ _ _ _ hc.queues) hh
    | toward p =>
      have hh : (c.queue p).head? = some i := by
        unfold Served at hs; rw [hl] at hs; exact hs
      have hnh : (absSt c i).ph ≠ .halt := fun h => by
        have := sat_halt (hc.sat i) h; rw [hl] at this; cases this
      exact inv_step hw hc (step_of_toward _ c i p hl hh) (trans_all hw hc (Or.inr ⟨hl, hh⟩) hnh)
        (event_queuesOk _ _ _ _ hc.queues) hnh
  · rw [event_not_served _ c i hs]; exact hc

theorem absSt_initA (i : Fin w.k) : absSt (initA logDeploy w) i = AS.init :=
  logDeploy_init_eq w.n w.k

/-- **The initial configuration satisfies the invariant.** -/
theorem inv_init (hw : InstanceOk w) : Inv w (initA logDeploy w) := by
  have := neZero_of hw
  have hph : ∀ i, (absSt (initA logDeploy w) i).ph = .start := fun i => by
    rw [absSt_initA]; rfl
  refine ⟨initA_queuesOk _ w, fun i => ?_, fun i h1 _ => absurd (hph i) h1, ?_, ?_, ?_, ?_⟩
  · exact (sat_iff_start (hph i)).2 ⟨rfl, absSt_initA i, rfl⟩
  · intro a b _ _ _ hval
    unfold OrdPair
    rw [uv_start (hph a), uv_start (hph b)]
    have := ZMod.val_lt (w.start b)
    refine ⟨hval.le, fun h => by omega, by omega, fun h => by omega⟩
  · intro i o _ hfo
    rw [hph o] at hfo; cases hfo
  · intro _ a b _ hb
    rcases hb with h | h | h <;> rw [hph b] at h <;> cases h
  · intro _ o a _ _
    refine ⟨fun _ => ⟨Or.inl (Or.inl (hph o)), fun h => by rw [hph o] at h; cases h⟩, ?_⟩
    rintro (⟨h, -⟩ | h) <;> rw [hph a] at h <;> cases h

/-- **Every configuration of every execution satisfies the invariant**, under every schedule
(fair or not). -/
theorem inv_run (hw : InstanceOk w) (sch : ASchedule w.k) :
    ∀ t, Inv w (runA logDeploy w sch t)
  | 0 => inv_init hw
  | t + 1 => inv_event hw _ (inv_run hw sch t) (sch t)

/-! ## Consequences of the invariant -/

variable {c : Cfg logDeploy w.n w.k}

/-- Every abstract state is bounded (so the numbering is faithful). -/
theorem inv_bounded (_hc : Inv w c) (i : Fin w.k) : Bounded w.n (absSt c i) :=
  absSt_bounded c i

/-- **When every agent has halted, the goal holds.** -/
theorem done_of_halted (hw : InstanceOk w) (hc : Inv w c) (hall : ∀ i, (absSt c i).ph = .halt)
    (ax : UDAxes) (hax : ax.goal = .exact) : ADone ax logDeploy w c := by
  have := neZero_of hw
  have hloc : ∀ i, c.loc i = .stays (finalPos (homes w) (w.start i)) :=
    fun i => sat_halt (hc.sat i) (hall i)
  have hpos : c.pos = fun i => finalPos (homes w) (w.start i) := by
    funext i; simp [AConf.pos, hloc i, Where.node]
  refine ⟨fun i => by rw [hloc i]; simp [AConf.pos, hloc i, Where.node], ?_, fun i => ?_⟩
  · rw [hax, hpos]
    have hkn : (homes w).card ≤ w.n := by rw [card_homes hw]; exact hw.2.2.1
    refine ⟨fun a b hab => hw.2.2.2 ((finalPos_injOn (homes_nonempty hw) hkn) (mem_homes a)
      (mem_homes b) hab), ?_⟩
    have hU := uniformSet_finalPos (homes_nonempty hw) hkn
    rw [card_homes hw] at hU
    have himg : Finset.univ.image (fun i => finalPos (homes w) (w.start i)) =
        (homes w).image (finalPos (homes w)) := by
      rw [homes, Finset.image_image]; rfl
    rw [himg]
    exact hU
  · show decide ((absSt c i).ph = .halt) = true
    simp [hall i]

theorem inv_lap_j_le (hc : Inv w c) {i : Fin w.k} (hp : (absSt c i).ph = .lap) :
    (absSt c i).j ≤ finalLap (homes w) ∧ (absSt c i).r.s < w.n :=
  ⟨(sat_lap (hc.sat i) hp).2.1, (sat_lap (hc.sat i) hp).2.2.1⟩

theorem inv_follower_not_leader (hc : Inv w c) {i : Fin w.k} (hp : (absSt c i).ph = .follower) :
    w.start i ∉ leaders (homes w) ∧ (absSt c i).j = elimLap (homes w) (w.start i) :=
  ⟨(sat_follower (hc.sat i) hp).1, (sat_follower (hc.sat i) hp).2.1⟩

theorem inv_leader_of_barrier_inform (hc : Inv w c) {i : Fin w.k}
    (hp : (absSt c i).ph = .barrier ∨ (absSt c i).ph = .inform) :
    w.start i ∈ leaders (homes w) := by
  rcases hp with hp | hp
  · exact (sat_barrier (hc.sat i) hp).1
  · exact (sat_inform (hc.sat i) hp).1

theorem inv_inform_s_lt (hc : Inv w c) {i : Fin w.k} (hp : (absSt c i).ph = .inform) :
    (absSt c i).r.s < gap (leaders (homes w)) (w.start i) ∧
      gap (leaders (homes w)) (w.start i) ≤ w.n :=
  ⟨(sat_inform (hc.sat i) hp).2.1, gap_le⟩

theorem inv_deploy_bounds (hw : InstanceOk w) (hc : Inv w c) {i : Fin w.k}
    (hp : (absSt c i).ph = .deploy) : 1 ≤ (absSt c i).r.s ∧ (absSt c i).r.s < w.n := by
  have := neZero_of hw
  obtain ⟨-, h1, h2, -⟩ := sat_deploy (hc.sat i) hp
  have : msgOf w (w.start i) < w.n := stepsMsg_lt
  exact ⟨h1, by omega⟩

/-- A follower whose leader has halted has its message. -/
theorem inv_msg (hc : Inv w c) (hk : 2 ≤ w.k) {o a : Fin w.k} (hfo : (absSt c o).ph = .follower)
    (ha : w.start a = leaderOf (homes w) (w.start o)) (hah : (absSt c a).ph = .halt) :
    c.inbox o ≠ [] := by
  have hM := hc.msg hk o a (sat_follower (hc.sat o) hfo).1 ha
  rcases hM.2 (Or.inr hah) with ⟨-, m, hm, -⟩ | h | h
  · rw [hm]; simp
  · rw [hfo] at h; cases h
  · rw [hfo] at h; cases h

/-- A follower's inbox holds at most its own message. -/
theorem inv_follower_inbox (hw : InstanceOk w) (hc : Inv w c) {o : Fin w.k}
    (hfo : (absSt c o).ph = .follower) (hne : c.inbox o ≠ []) :
    ∃ m : Fin (logDeploy.msgs w.n w.k), c.inbox o = [m] ∧
      m.val = stepsMsg w.n w.k (rankOf (homes w) (w.start o)) (back (homes w) (w.start o)) := by
  have := neZero_of hw
  have hk : 2 ≤ w.k := hc.two_le o (by rw [hfo]; decide) (by rw [hfo]; decide)
  have hoL := (sat_follower (hc.sat o) hfo).1
  obtain ⟨hlead, -, -, -⟩ := follower_decomp (mem_homes o) hoL
  obtain ⟨a, ha⟩ := exists_of_mem_homes (leaders_subset hlead)
  have hM := hc.msg hk o a hoL ha
  by_cases hP : Passed (absSt c a) (back (homes w) (w.start o))
  · rcases hM.2 hP with ⟨-, m, hm, hmv⟩ | h | h
    · exact ⟨m, hm, hmv⟩
    · rw [hfo] at h; cases h
    · rw [hfo] at h; cases h
  · exact absurd ((hM.1 hP).2 hfo) hne

/-- With one agent, the only phases are `start` and `halt`. -/
theorem inv_k_one (hc : Inv w c) (hk : w.k = 1) (i : Fin w.k) :
    (absSt c i).ph = .start ∨ (absSt c i).ph = .halt := by
  by_contra h
  push Not at h
  have := hc.two_le i h.1 h.2
  omega

/-! ## One event, for the progress proofs -/

/-- Another agent's event does not change an agent's abstract state. -/
theorem event_absSt_ne (c : Cfg logDeploy w.n w.k) {i j : Fin w.k} (hji : j ≠ i) :
    absSt (event logDeploy w.start c i) j = absSt c j := by
  by_cases hs : Served c i
  · cases hl : c.loc i with
    | stays p =>
      by_cases hh : (absSt c i).ph = .halt
      · rw [event_halted _ c i p hl hh]
      · exact (step_of_stays _ c i p hl hh).st_ne j hji
    | toward p =>
      have hh : (c.queue p).head? = some i := by
        unfold Served at hs; rw [hl] at hs; exact hs
      exact (step_of_toward _ c i p hl hh).st_ne j hji
  · rw [event_not_served _ c i hs]

/-- An agent that is not served does nothing. -/
theorem event_of_not_served (c : Cfg logDeploy w.n w.k) {i : Fin w.k} (hs : ¬ Served c i) :
    event logDeploy w.start c i = c :=
  event_not_served _ c i hs

/-- A halted agent does nothing. -/
theorem event_of_halted (hc : Inv w c) {i : Fin w.k} (hh : (absSt c i).ph = .halt) :
    event logDeploy w.start c i = c :=
  event_halted _ c i _ (sat_halt (hc.sat i) hh) hh

/-- **A served agent that has not halted runs the program** on its view at its node `p`
(the node it stays at, or the node it arrives at): its new abstract state is the program's,
and it leaves for `p + 1` exactly when the program says so. -/
theorem served_astep (hw : InstanceOk w) (hc : Inv w c) {i : Fin w.k} (hs : Served c i)
    (hnh : (absSt c i).ph ≠ .halt) :
    absSt (event logDeploy w.start c i) i =
        (astep w.n w.k (absSt c i) ⟨tokenAt w.start (c.loc i).node,
          occupiedBy c i (c.loc i).node, (c.inbox i).map Fin.val⟩).1 ∧
      (event logDeploy w.start c i).loc i =
        if (astep w.n w.k (absSt c i) ⟨tokenAt w.start (c.loc i).node,
          occupiedBy c i (c.loc i).node, (c.inbox i).map Fin.val⟩).2.2
        then .toward ((c.loc i).node + 1) else .stays (c.loc i).node := by
  have key : ∀ p, (c.loc i).node = p →
      (c.loc i = .stays p ∨ (c.loc i = .toward p ∧ (c.queue p).head? = some i)) →
      Step w.start c (event logDeploy w.start c i) i p → absSt (event logDeploy w.start c i) i =
        (astep w.n w.k (absSt c i) ⟨tokenAt w.start (c.loc i).node,
          occupiedBy c i (c.loc i).node, (c.inbox i).map Fin.val⟩).1 ∧
      (event logDeploy w.start c i).loc i =
        if (astep w.n w.k (absSt c i) ⟨tokenAt w.start (c.loc i).node,
          occupiedBy c i (c.loc i).node, (c.inbox i).map Fin.val⟩).2.2
        then .toward ((c.loc i).node + 1) else .stays (c.loc i).node := by
    intro p hnode hpre hst
    have ht := trans_all hw hc hpre hnh
    rw [hnode]
    exact ⟨by rw [hst.st_x, toA_ofA ht.bnd]; rfl, hst.loc_x⟩
  have hex : ∃ p, (c.loc i).node = p ∧
      (c.loc i = .stays p ∨ (c.loc i = .toward p ∧ (c.queue p).head? = some i)) := by
    cases hl : c.loc i with
    | stays p => exact ⟨p, rfl, Or.inl rfl⟩
    | toward p =>
      refine ⟨p, rfl, Or.inr ⟨rfl, ?_⟩⟩
      unfold Served at hs; rw [hl] at hs; exact hs
  obtain ⟨p, hnode, hpre⟩ := hex
  have hst : Step w.start c (event logDeploy w.start c i) i p := by
    rcases hpre with hl | ⟨hl, hh⟩
    · exact step_of_stays _ c i p hl hnh
    · exact step_of_toward _ c i p hl hh
  exact key p hnode hpre hst

/-- **A served follower**: with no message it does not change; with its message it starts its
deployment walk (`deploy`, at least one edge to go) or halts at home. -/
theorem served_follower (hw : InstanceOk w) (hc : Inv w c) {i : Fin w.k} (hs : Served c i)
    (hp : (absSt c i).ph = .follower) :
    (c.inbox i = [] → absSt (event logDeploy w.start c i) i = absSt c i) ∧
    (c.inbox i ≠ [] →
      ((absSt (event logDeploy w.start c i) i).ph = .deploy ∧
        1 ≤ (absSt (event logDeploy w.start c i) i).r.s) ∨
      (absSt (event logDeploy w.start c i) i).ph = .halt) := by
  have hnh : (absSt c i).ph ≠ .halt := by rw [hp]; decide
  obtain ⟨h1, -⟩ := served_astep hw hc hs hnh
  refine ⟨fun hin => ?_, fun hin => ?_⟩
  · rw [h1, astep_follower_nil hp (by simp [hin])]
  · obtain ⟨m, hm, -⟩ := inv_follower_inbox hw hc hp hin
    rw [h1]
    by_cases hm0 : m.val = 0
    · right
      rw [astep_follower_zero hp (l := []) (by simp [hm, hm0])]
    · left
      rw [astep_follower_pos hp (m := m.val) (l := []) (by simp [hm]) hm0]
      exact ⟨rfl, by simp only; omega⟩

/-- **A served agent in its deployment walk** halts on its last edge, else walks one more. -/
theorem served_deploy (hw : InstanceOk w) (hc : Inv w c) {i : Fin w.k} (hs : Served c i)
    (hp : (absSt c i).ph = .deploy) :
    ((absSt c i).r.s ≤ 1 → (absSt (event logDeploy w.start c i) i).ph = .halt) ∧
    (¬ (absSt c i).r.s ≤ 1 → (absSt (event logDeploy w.start c i) i).ph = .deploy ∧
      (absSt (event logDeploy w.start c i) i).r.s = (absSt c i).r.s - 1) := by
  have hnh : (absSt c i).ph ≠ .halt := by rw [hp]; decide
  obtain ⟨h1, -⟩ := served_astep hw hc hs hnh
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h1, astep_deploy_halt hp h]
  · rw [h1, astep_deploy_mid hp h]
    exact ⟨rfl, rfl⟩

end Run

end MobilityMatters.Survey.UniformDeploymentGraphs.LogDeploy
