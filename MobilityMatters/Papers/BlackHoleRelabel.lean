module

public import MobilityMatters.Papers.BlackHoleModel

@[expose] public section

/-!
# Black hole search: relabelling the nodes of a port-labelled graph (hub task 451)

A shared lemma file: it proves no generated row.  It was moved here from
`Survey/BlackHoleSearch/Lemmas/Relabel.lean` (hub task 6416) so that other families can import it;
the declarations keep their namespace.  The papers' graphs live on arbitrary
node types; the instances of the models live on `Fin n`.  The bridge is a relabelling of the
nodes along an equivalence (`relabel`): the execution on the relabelled graph is the relabelled
execution (`run_sim`), so a protocol solves the one instance exactly when it solves the other
(`solves_relabel_iff` for the port-path goal, `solvesCover_relabel_iff` for the covering goal),
and the relabelling keeps the graph simple, 2-connected and of the same maximum degree.  One
copy, shared by `GeneratedWhiteboards.lean` (where it was written) and
`Rows/AsyncWhiteboards.lean` (which used to repeat its covering-goal part).

| source | Lean name | status |
|---|---|---|
| (glue, no survey row) solving is invariant under relabelling (port-path goal) | `solves_relabel_iff` | PROVED |
| (glue, no survey row) solving is invariant under relabelling (any output criterion / covering goal) | `solvesBy_relabel_iff`, `solvesCover_relabel_iff` | PROVED |
| (glue, no survey row) simple, 2-connected, maximum degree are kept | `noLoops_relabel`, `twoConnected_relabel`, `maxDegreeLE_relabel` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.Relabel

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel

variable {V V' : Type*} {D : ℕ}

/-- The graph `G` with its nodes renamed along the equivalence `e`: the ports, the degrees and
the labels of the links are unchanged. -/
def relabel (G : PortGraph V D) (e : V ≃ V') : PortGraph V' D where
  degree y := G.degree (e.symm y)
  degree_le y := G.degree_le _
  nbr y p := e (G.nbr (e.symm y) p)
  nbr_inj y p q hp hq hpq h := G.nbr_inj _ p q hp hq hpq (e.injective h)
  rev y p := G.rev (e.symm y) p
  rev_valid y p hp := by simpa using G.rev_valid _ p hp
  rev_spec y p hp := by simp [G.rev_spec _ p hp]

/-- The degree of a node `y` of the relabelled graph is the degree of its preimage `e.symm y` in `G`; holds by `rfl`. -/
@[simp] lemma relabel_degree (G : PortGraph V D) (e : V ≃ V') (y : V') :
    (relabel G e).degree y = G.degree (e.symm y) := rfl

/-- The neighbour of `y` through port `p` in the relabelled graph is the image under `e` of the neighbour of `e.symm y` through `p` in `G`; holds by `rfl`. -/
@[simp] lemma relabel_nbr (G : PortGraph V D) (e : V ≃ V') (y : V') (p : Fin D) :
    (relabel G e).nbr y p = e (G.nbr (e.symm y) p) := rfl

/-- The reverse port of `p` at `y` in the relabelled graph is the reverse port of `p` at `e.symm y` in `G`: relabelling leaves port labels unchanged; holds by `rfl`. -/
@[simp] lemma relabel_rev (G : PortGraph V D) (e : V ≃ V') (y : V') (p : Fin D) :
    (relabel G e).rev y p = G.rev (e.symm y) p := rfl

/-- Following ports on the relabelled graph is following them on the graph. -/
lemma follow_relabel (G : PortGraph V D) (e : V ≃ V') (out : List (Fin D)) (x : V) :
    follow (net (relabel G e)) (e x) out = (follow (net G) x out).map e := by
  induction out generalizing x with
  | nil => rfl
  | cons p ps ih =>
    show (if p.val < G.degree (e.symm (e x)) then
        follow (net (relabel G e)) (e (G.nbr (e.symm (e x)) p)) ps else none) =
      Option.map e (if p.val < G.degree x then follow (net G) (G.nbr x p) ps else none)
    rw [Equiv.symm_apply_apply]
    split_ifs
    · exact ih _
    · rfl

/-- A configuration and its relabelling are solved together. -/
lemma solved_relabel (G : PortGraph V D) (e : V ≃ V') {S W : Type*} {k : ℕ} (b : V)
    (c₁ : Config V S W D k) (c₂ : Config V' S W D k) (hR : SimRel e e.symm c₁ c₂) :
    Solved (net (relabel G e)) (e b) c₂ ↔ Solved (net G) b c₁ := by
  obtain ⟨hpos, hst, -, -, -⟩ := hR
  have hpi : ∀ i, c₂.pos i = e (c₁.pos i) := fun i => by rw [hpos]; rfl
  have hsi : ∀ i, c₂.status i = c₁.status i := fun i => by rw [hst]
  have hf : ∀ i out, follow (net (relabel G e)) (c₂.pos i) out = some (e b) ↔
      follow (net G) (c₁.pos i) out = some b := by
    intro i out
    rw [hpi, follow_relabel]
    cases follow (net G) (c₁.pos i) out <;> simp
  simp only [Solved, Alive, hsi, hf]

/-- **The protocol solves the relabelled instance exactly when it solves the instance.** -/
theorem solves_relabel_iff (G : PortGraph V D) (e : V ≃ V') {S W : Type*} (h b : V)
    (P : Protocol S W D) (k : ℕ) :
    Solves (relabel G e) (e h) (e b) P k ↔ Solves G h b P k := by
  have hsim : ∀ σ : ℕ → Fin k × Bool, ∀ t,
      SimRel e e.symm (run (net G) b h P σ t) (run (net (relabel G e)) (e b) (e h) P σ t) := by
    intro σ t
    refine run_sim (net G) (net (relabel G e)) b h (e b) (e h) P σ e e.symm
      (fun y => e.apply_symm_apply y) rfl t ?_ ?_ t le_rfl
    · intro _ _ _ _
      simp [net]
    · intro _ _ p _ _
      refine ⟨?_, fun _ => ⟨?_, ?_⟩⟩
      · simp [net]
      · simp [net]
      · simp [net]
  unfold Solves
  refine and_congr Iff.rfl (forall_congr' fun σ => imp_congr Iff.rfl ?_)
  exact exists_congr fun T => solved_relabel G e b _ _ (hsim σ T)

/-- The walk on the relabelled graph is the relabelled walk. -/
lemma trace_relabel (G : PortGraph V D) (e : V ≃ V') (out : List (Fin D)) (x : V) :
    trace (net (relabel G e)) (e x) out = (trace (net G) x out).map (List.map e) := by
  induction out generalizing x with
  | nil => rfl
  | cons p ps ih =>
    show (if p.val < G.degree (e.symm (e x)) then
        (trace (net (relabel G e)) (e (G.nbr (e.symm (e x)) p)) ps).map (List.cons (e x))
        else none) =
      Option.map (List.map e)
        (if p.val < G.degree x then (trace (net G) (G.nbr x p) ps).map (List.cons x) else none)
    rw [Equiv.symm_apply_apply]
    split_ifs
    · rw [ih]; cases trace (net G) (G.nbr x p) ps <;> rfl
    · rfl

/-- A walk covers the safe nodes of the relabelled graph exactly when it covers those of the
graph. -/
lemma coversSafe_relabel (G : PortGraph V D) (e : V ≃ V') (b x : V) (out : List (Fin D)) :
    CoversSafe (net (relabel G e)) (e b) (e x) out ↔ CoversSafe (net G) b x out := by
  unfold CoversSafe
  rw [trace_relabel]
  constructor
  · rintro ⟨w', hw', hb', hall'⟩
    cases ht : trace (net G) x out with
    | none => rw [ht] at hw'; cases hw'
    | some w =>
      rw [ht] at hw'
      simp only [Option.map_some, Option.some.injEq] at hw'
      subst hw'
      refine ⟨w, rfl, fun hb => hb' (List.mem_map.mpr ⟨b, hb, rfl⟩), fun y hy => ?_⟩
      obtain ⟨z, hz, hzy⟩ := List.mem_map.mp (hall' (e y) (fun h => hy (e.injective h)))
      rwa [e.injective hzy] at hz
  · rintro ⟨w, hw, hb, hall⟩
    refine ⟨w.map e, by rw [hw]; rfl, ?_, ?_⟩
    · intro hm
      obtain ⟨z, hz, hzb⟩ := List.mem_map.mp hm
      exact hb (e.injective hzb ▸ hz)
    · intro y' hy'
      have hne : e.symm y' ≠ b := fun h => hy' (by rw [← h, Equiv.apply_symm_apply])
      exact List.mem_map.mpr ⟨e.symm y', hall _ hne, e.apply_symm_apply y'⟩

/-- A configuration and its relabelling are solved together, for output criteria that
correspond under the relabelling. -/
lemma solvedBy_relabel (e : V ≃ V') {S W : Type*} {k : ℕ} (b : V)
    (Ok₁ : V → V → List (Fin D) → Prop) (Ok₂ : V' → V' → List (Fin D) → Prop)
    (hOk : ∀ x out, Ok₂ (e b) (e x) out ↔ Ok₁ b x out)
    (c₁ : Config V S W D k) (c₂ : Config V' S W D k) (hR : SimRel e e.symm c₁ c₂) :
    SolvedBy Ok₂ (e b) c₂ ↔ SolvedBy Ok₁ b c₁ := by
  obtain ⟨hpos, hst, -, -, -⟩ := hR
  have hpi : ∀ i, c₂.pos i = e (c₁.pos i) := fun i => by rw [hpos]; rfl
  have hsi : ∀ i, c₂.status i = c₁.status i := fun i => by rw [hst]
  simp only [SolvedBy, Alive, hsi, hpi, hOk]

/-- **The protocol solves the relabelled instance exactly when it solves the instance**, for
output criteria that correspond under the relabelling. -/
theorem solvesBy_relabel_iff (G : PortGraph V D) (e : V ≃ V') {S W : Type*} (h b : V)
    (P : Protocol S W D) (k : ℕ) (Ok₁ : Net V D → V → V → List (Fin D) → Prop)
    (Ok₂ : Net V' D → V' → V' → List (Fin D) → Prop)
    (hOk : ∀ x out, Ok₂ (net (relabel G e)) (e b) (e x) out ↔ Ok₁ (net G) b x out) :
    SolvesBy Ok₂ (relabel G e) (e h) (e b) P k ↔ SolvesBy Ok₁ G h b P k := by
  have hsim : ∀ σ : ℕ → Fin k × Bool, ∀ t,
      SimRel e e.symm (run (net G) b h P σ t) (run (net (relabel G e)) (e b) (e h) P σ t) := by
    intro σ t
    refine run_sim (net G) (net (relabel G e)) b h (e b) (e h) P σ e e.symm
      (fun y => e.apply_symm_apply y) rfl t ?_ ?_ t le_rfl
    · intro _ _ _ _
      simp [net]
    · intro _ _ p _ _
      refine ⟨?_, fun _ => ⟨?_, ?_⟩⟩
      · simp [net]
      · simp [net]
      · simp [net]
  unfold SolvesBy
  refine and_congr Iff.rfl (forall_congr' fun σ => imp_congr Iff.rfl ?_)
  exact exists_congr fun T => solvedBy_relabel e b _ _ hOk _ _ (hsim σ T)

/-- **The protocol solves the relabelled instance for the covering goal exactly when it solves
the instance for it.** -/
theorem solvesCover_relabel_iff (G : PortGraph V D) (e : V ≃ V') {S W : Type*} (h b : V)
    (P : Protocol S W D) (k : ℕ) :
    SolvesCover (relabel G e) (e h) (e b) P k ↔ SolvesCover G h b P k :=
  solvesBy_relabel_iff G e h b P k CoversSafe CoversSafe (fun x out => coversSafe_relabel G e b x out)

/-- The relabelling keeps the graph simple. -/
lemma noLoops_relabel {G : PortGraph V D} (e : V ≃ V') (hG : NoLoops G) :
    NoLoops (relabel G e) := by
  intro y p hp hc
  apply hG (e.symm y) p hp
  have := congrArg e.symm hc
  simpa using this

/-- The relabelling keeps the maximum degree. -/
lemma maxDegreeLE_relabel {G : PortGraph V D} (e : V ≃ V') {Δ : ℕ} (hG : MaxDegreeLE G Δ) :
    MaxDegreeLE (relabel G e) Δ := fun _ => hG _

/-- The relabelling keeps the graph 2-connected. -/
lemma twoConnected_relabel [Fintype V] [Fintype V'] {G : PortGraph V D} (e : V ≃ V')
    (hG : TwoConnected G) : TwoConnected (relabel G e) := by
  refine ⟨by rw [← Fintype.card_congr e]; exact hG.1, ?_⟩
  intro z x y hx hz
  have hx' : e.symm x ≠ e.symm z := fun h => hx (e.symm.injective h)
  have hz' : e.symm y ≠ e.symm z := fun h => hz (e.symm.injective h)
  have hpath := hG.2 (e.symm z) (e.symm x) (e.symm y) hx' hz'
  have hlift : Relation.ReflTransGen (fun a c => a ≠ z ∧ c ≠ z ∧ Adj (relabel G e) a c)
      (e (e.symm x)) (e (e.symm y)) := by
    refine hpath.lift (p := fun a c => a ≠ z ∧ c ≠ z ∧ Adj (relabel G e) a c) e ?_
    intro a c hac
    obtain ⟨ha, hc, p, hp, hpc⟩ := hac
    refine ⟨fun h => ha (by rw [← h, Equiv.symm_apply_apply]),
      fun h => hc (by rw [← h, Equiv.symm_apply_apply]), p, ?_, ?_⟩
    · simpa using hp
    · simp [hpc]
  simpa using hlift

end MobilityMatters.Survey.BlackHoleSearch.Relabel
