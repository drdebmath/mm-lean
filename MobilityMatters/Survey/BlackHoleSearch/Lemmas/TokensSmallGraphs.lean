module

public import MobilityMatters.Survey.BlackHoleSearch.Models.Tokens
public import MobilityMatters.Survey.BlackHoleSearch.Lemmas.IgnoranceRCoded
public import Mathlib.Data.Set.Finite.List

@[expose] public section

/-!
# Black hole search, `tokens`: Ignorance-R played with tokens on graphs of bounded size

A lemma file of the family (hub task 6146): it proves no generated row.  On graphs of at most `F`
nodes and maximum degree at most `d` the whiteboards of Ignorance-R take boundedly many values, so
a number of tokens per agent that depends only on `d` and `F` carries them.

| source | Lean name | status |
|---|---|---|
| (glue for [Balamohan2016Tokens] Thm 4, p. 179) Ignorance-R with tokens, `n ≤ F` | `small_graphs` | PROVED (lemma, no row; `C = 8`) |
| (glue) a run with enough tokens is the run with whiteboards | `run_tokens` | PROVED |
| (glue) the whiteboards of a run have codes bounded in `d` and `F` only | `board_code_le` | PROVED |

The protocol is Ignorance-R (`Papers.IgnoranceR.ignoranceR`), not the protocol of
[Balamohan2016Tokens].  The number of tokens `τ₀` is not explicit: the bound on the codes comes from
the finiteness of a set of whiteboards that does not depend on the port bound `D`.  The tokens an
agent spends are charged to the potential `Papers.IgnoranceR.phi`, which rises at every event that
changes the configuration.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensSmallGraphs

open MobilityMatters.Assemble.BlackHole MobilityMatters.Survey.BlackHoleSearch.Models

/-! ## A run with enough tokens -/

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel in
/-- The configuration `c` of a protocol in the token game: the agent `i` also carries `a i`
tokens. -/
def withTokens {V : Type*} {D k : ℕ} (a : Fin k → ℕ) (c : Config V ℕ ℕ D k) :
    Config V ℕ ℕ D k :=
  { c with state := fun i => Nat.pair (a i) (c.state i) }

/-- A write of at most `a` is carried out by an agent that holds `a` tokens. -/
lemma tokenCount_eq_of_le {x w a : ℕ} (h : w ≤ a) : tokenCount x w a = w := by
  unfold tokenCount
  split_ifs <;> omega

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel in
/-- The token game of the model (`tokenize .async τ`), typed as a protocol. -/
def tokenGame {D : ℕ} (τ : ℕ) (Q : Protocol ℕ ℕ D) : Protocol ℕ ℕ D :=
  tokenize .async (D := D) τ Q

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel in
/-- An action of the token game. -/
lemma tokenGame_act {D : ℕ} (τ : ℕ) (Q : Protocol ℕ ℕ D) (s : ℕ) (v : View ℕ D) :
    (tokenGame τ Q).act s v =
      (Nat.pair (tokenCarry v.board (Q.act (Nat.unpair s).2 v).2.1 (Nat.unpair s).1)
          (Q.act (Nat.unpair s).2 v).1,
        tokenCount v.board (Q.act (Nat.unpair s).2 v).2.1 (Nat.unpair s).1,
        (Q.act (Nat.unpair s).2 v).2.2) := rfl

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel in
/-- **One instant with enough tokens**: if the whiteboards after the instant are at most `R` and every
agent carries at least `R` tokens, the token game follows the protocol, an agent spends at most `R`
tokens, and none if the configuration does not change. -/
theorem step_tokens {V : Type*} {D k : ℕ} (Q : Protocol ℕ ℕ D) (N : Net V D) (b : V) (τ : ℕ)
    (c : Config V ℕ ℕ D k) (e : Fin k × Bool) (a : Fin k → ℕ) {R : ℕ}
    (hR : ∀ x, (step N b Q c e).board x ≤ R) (ha : ∀ i, R ≤ a i) :
    ∃ a' : Fin k → ℕ,
      step N b (tokenGame τ Q) (withTokens a c) e =
        withTokens a' (step N b Q c e) ∧
      (∀ i, a i ≤ a' i + R) ∧ (step N b Q c e = c → ∀ i, a i ≤ a' i) := by
  obtain ⟨i, x⟩ := e
  cases x with
  | false => exact ⟨a, by simp only [step_false], fun _ => Nat.le_add_right _ _, fun _ _ => le_rfl⟩
  | true =>
    cases hs : c.status i with
    | here =>
      rw [step_here _ _ _ _ i hs] at hR ⊢
      rw [step_here _ _ _ _ i (show (withTokens a c).status i = .here from hs)]
      have hw : (Q.act (c.state i) (viewOf N c i)).2.1 ≤ R := by
        simpa [actStep] using hR (c.pos i)
      have hcount := tokenCount_eq_of_le (x := c.board (c.pos i)) (hw.trans (ha i))
      refine ⟨Function.update a i (tokenCarry (c.board (c.pos i))
        (Q.act (c.state i) (viewOf N c i)).2.1 (a i)), ?_, fun j => ?_, fun hc j => ?_⟩
      · simp only [viewOf] at hcount
        simp only [actStep, withTokens, tokenGame_act, viewOf, Nat.unpair_pair, hcount]
        congr 1
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      · by_cases hj : j = i
        · subst hj
          simp only [Function.update_self, tokenCarry, hcount]
          omega
        · simp [Function.update_of_ne hj]
      · by_cases hj : j = i
        · subst hj
          have h1 : (Q.act (c.state j) (viewOf N c j)).2.1 = c.board (c.pos j) := by
            have := congrFun (congrArg Config.board hc) (c.pos j)
            simpa [actStep] using this
          simp only [Function.update_self, tokenCarry, hcount]
          omega
        · simp [Function.update_of_ne hj]
    | transit p =>
      refine ⟨a, ?_, fun _ => Nat.le_add_right _ _, fun _ _ => le_rfl⟩
      rw [step_transit _ _ _ _ i p (show (withTokens a c).status i = .transit p from hs),
        step_transit _ _ _ _ i p hs]
      unfold arriveStep
      by_cases hb : N.nbr (c.pos i) p = b
      · simp only [withTokens, hb, ↓reduceIte]
      · simp only [withTokens, hb, ↓reduceIte]
    | dead =>
      refine ⟨a, ?_, fun _ => Nat.le_add_right _ _, fun _ _ => le_rfl⟩
      rw [step_dead _ _ _ _ i (show (withTokens a c).status i = .dead from hs),
        step_dead _ _ _ _ i hs]
    | done o =>
      refine ⟨a, ?_, fun _ => Nat.le_add_right _ _, fun _ _ => le_rfl⟩
      rw [step_done _ _ _ _ i o (show (withTokens a c).status i = .done o from hs),
        step_done _ _ _ _ i o hs]

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel in
/-- **A run with enough tokens is the run with whiteboards.**  If every whiteboard of the run is at
most `R`, and a potential `ψ ≤ Φ` rises at every instant that changes the configuration, then
`R (Φ + 1)` tokens per agent carry every write. -/
theorem run_tokens {V : Type*} {D k : ℕ} (Q : Protocol ℕ ℕ D) (N : Net V D)
    (b h : V) (σ : ℕ → Fin k × Bool) (h0 : Q.board0 = 0) {R Φ τ : ℕ} (ψ : ℕ → ℕ)
    (hR : ∀ t x, (run N b h Q σ t).board x ≤ R)
    (hψ : ∀ t, run N b h Q σ (t + 1) = run N b h Q σ t ∨ ψ t < ψ (t + 1))
    (hmono : ∀ t, ψ t ≤ ψ (t + 1))
    (hΦ : ∀ t, ψ t ≤ Φ) (hτ : R * (Φ + 1) ≤ τ) (t : ℕ) :
    ∃ a : Fin k → ℕ, run N b h (tokenGame τ Q) σ t =
      withTokens a (run N b h Q σ t) ∧ ∀ i, τ ≤ a i + R * ψ t := by
  induction t with
  | zero =>
    refine ⟨fun _ => τ, ?_, fun i => Nat.le_add_right _ _⟩
    show init _ h = withTokens _ (init Q h)
    simp only [init, withTokens, h0]
    rfl
  | succ t ih =>
    obtain ⟨a, ha, hc⟩ := ih
    have hle : ∀ i, R ≤ a i := fun i => by
      have h1 := hc i
      have h2 : R * ψ t ≤ R * Φ := Nat.mul_le_mul_left R (hΦ t)
      have h3 : R * (Φ + 1) = R * Φ + R := Nat.mul_succ R Φ
      omega
    obtain ⟨a', h1, h2, h3⟩ := step_tokens Q N b τ (run N b h Q σ t) (σ t) a (hR (t + 1)) hle
    refine ⟨a', ?_, fun i => ?_⟩
    · show step N b _ (run N b h _ σ t) (σ t) = _
      rw [ha]
      exact h1
    · have hci := hc i
      rcases hψ t with h | h
      · have h4 := h3 h i
        have h5 : R * ψ t ≤ R * ψ (t + 1) := Nat.mul_le_mul_left R (hmono t)
        omega
      · have h4 := h2 i
        have h5 : R * (ψ t + 1) ≤ R * ψ (t + 1) := Nat.mul_le_mul_left R h
        rw [Nat.mul_succ] at h5
        omega

/-! ## The whiteboards of a run -/

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
  MobilityMatters.Papers.IgnoranceR in
/-- What the whiteboard `β` of the node `x` satisfies along a run, besides `Inv`: only ports of `x`
are marked, and only the home base has a directory. -/
def BoardOK {V : Type*} {D : ℕ} (G : PortGraph V D) (h x : V) (β : RBoard D) : Prop :=
  (∀ p, β.port p ≠ .unexplored → p.val < G.degree x) ∧ (x ≠ h → β.dir = [])

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
  MobilityMatters.Papers.IgnoranceR in
/-- Marking a port of the node keeps `BoardOK`. -/
lemma BoardOK.setPort {V : Type*} {D : ℕ} {G : PortGraph V D} {h x : V} {β : RBoard D}
    (hβ : BoardOK G h x β) {p : Fin D} (hp : p.val < G.degree x) (st : PState) :
    BoardOK G h x (Papers.IgnoranceR.setPort β p st) := by
  refine ⟨fun q hq => ?_, hβ.2⟩
  by_cases h' : q = p
  · subst h'; exact hp
  · refine hβ.1 q ?_
    simpa [Papers.IgnoranceR.setPort, Function.update_of_ne h'] using hq

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
  MobilityMatters.Papers.IgnoranceR in
/-- An action keeps `BoardOK` at the node of the agent. -/
lemma boardOK_act {V : Type*} {D k n : ℕ} {G : PortGraph V D} {b h : V}
    {c : Config V (RState D) (RBoard D) D k} (hI : Inv G b h c) {i : Fin k}
    (hs : c.status i = .here) (hβ : BoardOK G h (c.pos i) (c.board (c.pos i))) :
    BoardOK G h (c.pos i) ((ignoranceR n D).act (c.state i) (viewOf (net G) c i)).2.1 := by
  have hA := hI.ag i
  rw [hs] at hA
  change BoardOK G h (c.pos i) (actR n (c.state i) (viewOf (net G) c i)).2.1
  unfold AgOK at hA
  unfold actR
  cases hm : (c.state i).mode with
  | W =>
    simp only [hm] at hA ⊢
    have hB : ∀ β' : RBoard D, β'.port = (if (viewOf (net G) c i).board.visited then
        (viewOf (net G) c i).board else homeInit D).port → BoardOK G h (c.pos i) β' := by
      intro β' hβ'
      refine ⟨fun p hp => ?_, fun hne => absurd hA.1 hne⟩
      rw [hβ'] at hp
      split_ifs at hp with hv
      · exact hβ.1 p hp
      · exact absurd rfl hp
    generalize (if (viewOf (net G) c i).board.visited then
        (viewOf (net G) c i).board else homeInit D) = B at hB ⊢
    split
    · exact hB _ rfl
    · split <;> exact hB _ rfl
  | GO => simp only; split <;> exact hβ
  | RET => simp only; split <;> exact hβ
  | HOME => simp only; split <;> exact hβ
  | X =>
    simp only
    split
    · next p hp => exact hβ.setPort (firstUnexp_some hp).1 _
    · exact hβ
  | OUT =>
    simp only [hm] at hA ⊢
    obtain ⟨-, p, u, -, -, hpu, h1 | ⟨-, hpos, hen⟩ | h1⟩ := hA
    · exact absurd h1.1 (by simp)
    · have hq : (G.rev u p).val < G.degree (c.pos i) := by
        rw [hpos]; exact G.rev_valid u p hpu
      simp only [viewOf, hen]
      split_ifs
      · exact hβ.setPort hq _
      · refine ⟨fun r hr => ?_, fun _ => rfl⟩
        by_cases h' : r = G.rev u p
        · rw [h']; exact hq
        · exact absurd (by simp [newBoard, Function.update_of_ne h']) hr
    · exact absurd h1.1 (by simp)
  | BACK =>
    simp only [hm] at hA ⊢
    obtain ⟨-, p, u, hp, -, hpu, -, -, h1 | ⟨-, hpos⟩⟩ := hA
    · exact absurd h1.1 (by simp)
    · rw [hp]
      exact hβ.setPort (by rw [hpos]; exact hpu) _
  | BACKNEW =>
    simp only [hm] at hA ⊢
    obtain ⟨-, p, u, hp, -, hpu, -, -, -, h1 | ⟨-, hpos⟩⟩ := hA
    · exact absurd h1.1 (by simp)
    · rw [hp]
      exact hβ.setPort (by rw [hpos]; exact hpu) _
  | REG =>
    simp only [hm] at hA ⊢
    obtain ⟨⟨e, he, hef, heb⟩, p, u, -, hu, -, -, -, -, hw⟩ := hA
    split
    · exact hβ
    · next ht =>
      refine ⟨hβ.1, fun hne => absurd ?_ hne⟩
      obtain ⟨v, hv1, hv2, -⟩ := hI.g.entries e he
      rw [hef] at hv1
      rw [heb] at hv2
      have huv : v = u := safeP_unique hv1 hu
      subst huv
      rcases hw with ⟨-, pre, hpre, hf⟩ | ⟨p', h1, -⟩
      · rw [ht, List.append_nil] at hpre
        rw [hpre] at hv2
        exact (safeP_unique hv2 hf).symm
      · exact absurd h1 (by simp)

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
  MobilityMatters.Papers.IgnoranceR in
/-- Along every run the whiteboards satisfy `BoardOK`. -/
theorem boardOK_run {V : Type*} [Fintype V] {D k n : ℕ} {G : PortGraph V D} {b h : V}
    (hn : n = Fintype.card V) (hhb : h ≠ b) (σ : ℕ → Fin k × Bool) (t : ℕ) (x : V) :
    BoardOK G h x ((run (net G) b h (ignoranceR n D) σ t).board x) := by
  classical
  induction t generalizing x with
  | zero => exact ⟨fun p hp => absurd rfl hp, fun _ => rfl⟩
  | succ t ih =>
    have hI := inv_run (G := G) (D := D) hn hhb σ t
    show BoardOK G h x ((step (net G) b (ignoranceR n D) _ (σ t)).board x)
    generalize run (net G) b h (ignoranceR n D) σ t = c at hI ih ⊢
    obtain ⟨i, e⟩ := σ t
    cases e with
    | false => simpa using ih x
    | true =>
      cases hs : c.status i with
      | here =>
        rw [step_here _ _ _ c i hs]
        by_cases hx : x = c.pos i
        · subst hx
          simpa [actStep] using boardOK_act (n := n) hI hs (ih _)
        · simpa [actStep, Function.update_of_ne hx] using ih x
      | transit p =>
        rw [step_transit _ _ _ c i p hs]
        unfold arriveStep
        split_ifs <;> exact ih x
      | dead => rw [step_dead _ _ _ c i hs]; exact ih x
      | done o => rw [step_done _ _ _ c i o hs]; exact ih x

/-! ## A code of the whiteboards that does not depend on the port bound -/

/-- The contents of a whiteboard, with the ports as natural numbers: visited, the marked ports with
their states, the directory. -/
abbrev BoardData : Type := Bool × Finset (ℕ × ℕ) × List (List ℕ × List ℕ × ℕ)

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
  MobilityMatters.Papers.IgnoranceR in
/-- The data of a whiteboard. -/
noncomputable def boardData (D : ℕ) (B : RBoard D) : BoardData := by
  classical
  exact (B.visited,
    (Finset.univ.filter (fun p : Fin D => B.port p ≠ .unexplored)).image
      (fun p => (p.val, IgnoranceRCoded.pstateNat (B.port p))),
    B.dir.map (fun e => (e.fwd.map Fin.val, e.bwd.map Fin.val, e.req)))

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
  MobilityMatters.Papers.IgnoranceR in
/-- The states of the ports have distinct numbers. -/
lemma pstateNat_injective : Function.Injective IgnoranceRCoded.pstateNat := by
  intro a b h
  cases a <;> cases b <;> simp_all [IgnoranceRCoded.pstateNat]

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
  MobilityMatters.Papers.IgnoranceR in
/-- The data determine the whiteboard. -/
lemma boardData_injective (D : ℕ) : Function.Injective (boardData D) := by
  classical
  have key : ∀ B B' : RBoard D, boardData D B = boardData D B' →
      ∀ p, B.port p ≠ .unexplored → B'.port p = B.port p := by
    intro B B' h p hp
    have h2 := congrArg (fun t : BoardData => t.2.1) h
    have h3 : (p.val, IgnoranceRCoded.pstateNat (B.port p)) ∈ (boardData D B).2.1 :=
      Finset.mem_image.mpr ⟨p, by simpa using hp, rfl⟩
    rw [show (boardData D B).2.1 = (boardData D B').2.1 from h2] at h3
    obtain ⟨q, -, hq⟩ := Finset.mem_image.mp h3
    simp only [Prod.mk.injEq] at hq
    have hqp : q = p := Fin.ext hq.1
    subst hqp
    exact pstateNat_injective hq.2
  intro B B' h
  have hv : B.visited = B'.visited := congrArg (fun t : BoardData => t.1) h
  have hd : B.dir = B'.dir := by
    have h2 : B.dir.map (fun e => (e.fwd.map Fin.val, e.bwd.map Fin.val, e.req)) =
      B'.dir.map (fun e => (e.fwd.map Fin.val, e.bwd.map Fin.val, e.req)) :=
      congrArg (fun t : BoardData => t.2.2) h
    refine List.map_injective_iff.mpr ?_ h2
    rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨h1, h2, rfl⟩ := he
    rw [List.map_injective_iff.mpr Fin.val_injective h1,
      List.map_injective_iff.mpr Fin.val_injective h2]
  have hp : B.port = B'.port := by
    funext p
    by_cases h1 : B.port p = .unexplored
    · by_cases h2 : B'.port p = .unexplored
      · rw [h1, h2]
      · exact key B' B h.symm p h2
    · exact (key B B' h p h1).symm
  obtain ⟨v, po, di⟩ := B
  obtain ⟨v', po', di'⟩ := B'
  simp only at hv hd hp
  subst hv hd hp
  rfl

/-- A code of the data, with code `0` for the data of the blank whiteboard. -/
noncomputable def dataCode (t : BoardData) : ℕ :=
  Equiv.swap (Classical.choose (Countable.exists_injective_nat BoardData) (false, ∅, [])) 0
    (Classical.choose (Countable.exists_injective_nat BoardData) t)

/-- The code of the data is injective. -/
lemma dataCode_injective : Function.Injective dataCode :=
  (Equiv.injective _).comp (Classical.choose_spec (Countable.exists_injective_nat BoardData))

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
  MobilityMatters.Papers.IgnoranceR in
/-- The code of a whiteboard. -/
noncomputable def boardCode (D : ℕ) (B : RBoard D) : ℕ := dataCode (boardData D B)

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
  MobilityMatters.Papers.IgnoranceR in
/-- Its decoding. -/
noncomputable def boardDecode (D : ℕ) : ℕ → RBoard D := Function.invFun (boardCode D)

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
  MobilityMatters.Papers.IgnoranceR in
/-- Decoding a coded whiteboard returns the whiteboard. -/
lemma boardDecode_boardCode (D : ℕ) (B : RBoard D) : boardDecode D (boardCode D B) = B :=
  Function.leftInverse_invFun (dataCode_injective.comp (boardData_injective D)) B

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
  MobilityMatters.Papers.IgnoranceR in
/-- The blank whiteboard has code `0`: no token. -/
lemma boardCode_blank (D : ℕ) : boardCode D (blank D) = 0 := by
  have h : boardData D (blank D) = (false, ∅, []) := by
    simp [boardData, blank]
  unfold boardCode dataCode
  rw [h, Equiv.swap_apply_left]

/-- The lists of length at most `n` over a finite set are finitely many. -/
lemma finite_lists {α : Type*} {s : Set α} (hs : s.Finite) (n : ℕ) :
    {l : List α | l.length ≤ n ∧ ∀ a ∈ l, a ∈ s}.Finite := by
  have := hs.to_subtype
  refine ((List.finite_length_le s n).image (List.map Subtype.val)).subset ?_
  rintro l ⟨hl, hm⟩
  lift l to List s using hm
  exact ⟨l, by simpa using hl, rfl⟩

/-- The data of the whiteboards of the runs on at most `F` nodes with degrees at most `d`. -/
def goodData (d F : ℕ) : Set BoardData :=
  Set.univ ×ˢ {s : Finset (ℕ × ℕ) | s ⊆ Finset.range d ×ˢ Finset.range 3} ×ˢ
    {l | l.length ≤ F ∧ ∀ e ∈ l, e ∈ {q : List ℕ | q.length ≤ F ∧ ∀ a ∈ q, a ∈ Set.Iio d} ×ˢ
      {q : List ℕ | q.length ≤ F ∧ ∀ a ∈ q, a ∈ Set.Iio d} ×ˢ Set.Iic 2}

/-- These data are finitely many. -/
lemma goodData_finite (d F : ℕ) : (goodData d F).Finite := by
  have hL := finite_lists (Set.finite_Iio d) F
  refine Set.finite_univ.prod (Set.Finite.prod ?_ (finite_lists
    (hL.prod (hL.prod (Set.finite_Iic 2))) F))
  refine (Finset.finite_toSet (Finset.range d ×ˢ Finset.range 3).powerset).subset ?_
  intro s hs
  exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr hs)

/-- One bound on the codes of these data, for every port bound `D`. -/
lemma exists_code_bound (d F : ℕ) : ∃ R : ℕ, ∀ t ∈ goodData d F, dataCode t ≤ R := by
  obtain ⟨R, hR⟩ := ((goodData_finite d F).image dataCode).bddAbove
  exact ⟨R, fun t ht => hR ⟨t, ht, rfl⟩⟩

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
  MobilityMatters.Papers.IgnoranceR in
/-- The ports of a safe path are below the maximum degree. -/
lemma safeP_port_lt {V : Type*} {D d : ℕ} {N : Net V D} {b x y : V} {ps : List (Fin D)}
    (hd : ∀ z, N.degree z ≤ d) (h : SafeP N b x ps y) : ∀ a ∈ ps.map Fin.val, a < d := by
  induction ps generalizing x with
  | nil => simp
  | cons p ps ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h.2.1.trans_le (hd x)
    · exact ih h.2.2 a ha

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
  MobilityMatters.Papers.IgnoranceR in
/-- **The whiteboards of a run have codes bounded in `d` and `F` only.** -/
theorem board_code_le {V : Type*} [Fintype V] {D k d F R : ℕ} {G : PortGraph V D} {b h : V}
    (hR : ∀ t ∈ goodData d F, dataCode t ≤ R) (hF : Fintype.card V ≤ F)
    (hd : ∀ x, G.degree x ≤ d) (hhb : h ≠ b) (σ : ℕ → Fin k × Bool) (t : ℕ) (x : V) :
    boardCode D ((run (net G) b h (ignoranceR (Fintype.card V) D) σ t).board x) ≤ R := by
  classical
  have hI := inv_run (G := G) (D := D) rfl hhb σ t
  have hB := boardOK_run (G := G) (D := D) rfl hhb σ t x
  generalize run (net G) b h (ignoranceR (Fintype.card V) D) σ t = c at hI hB ⊢
  refine hR _ ⟨trivial, ?_, ?_⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have hp' := hB.1 p (by simpa using hp)
    have h3 : IgnoranceRCoded.pstateNat ((c.board x).port p) < 3 := by
      cases (c.board x).port p <;> simp [IgnoranceRCoded.pstateNat]
    simpa using ⟨hp'.trans_le (hd x), h3⟩
  · by_cases hx : x = h
    · subst hx
      have hlen := hI.g.dir_length_le
      refine ⟨by simp only [boardData, List.length_map]; omega, ?_⟩
      intro e' he'
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
      obtain ⟨u, h1, h2, -, h4, h5, h6⟩ := hI.g.entries e he
      exact ⟨⟨by simp only [List.length_map]; omega, safeP_port_lt hd h1⟩,
        ⟨by simp only [List.length_map]; omega, safeP_port_lt hd h2⟩, h6⟩
    · have := hB.2 hx
      simp [boardData, this]

/-! ## The potential, bounded without the port bound -/

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
  MobilityMatters.Papers.IgnoranceR in
/-- The potential of `Papers.IgnoranceR` is bounded in the team, `F` and `d` only (`phi_le` bounds it
with the port bound `D`). -/
lemma phi_le_degree {V : Type*} [Fintype V] {D k d F : ℕ} {G : PortGraph V D} {b h : V}
    {c : Config V (RState D) (RBoard D) D k} (hI : Inv G b h c) (hF : Fintype.card V ≤ F)
    (hd : ∀ x, G.degree x ≤ d) :
    phi G h (Fintype.card V) c ≤ k * (12 + 6 * F) + (13 + 6 * F) * (2 * F + F * d) := by
  classical
  have h1 : ∑ i, rank (Fintype.card V) (c.state i) (c.status i) ≤ k * (12 + 6 * F) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin k))
      (fun i => rank (Fintype.card V) (c.state i) (c.status i)) (12 + 6 * F)
      (fun i _ => (rank_le _ _ _).trans (by omega))
    simpa using this
  have h2 : taken (c.board h).dir ≤ 2 * F := by
    have hm := hI.g.dir_length_le
    have := List.sum_le_length_nsmul ((c.board h).dir.map (fun e => 2 - e.req)) 2
      (fun x hx => by obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx; omega)
    simp only [List.length_map, smul_eq_mul] at this
    unfold taken
    omega
  have h3 : ∑ x, touched G x (c.board x) ≤ F * d := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset V)
      (fun x => touched G x (c.board x)) d (fun x _ => by
        unfold touched
        refine le_trans ?_ (hd x)
        rw [← Finset.card_range (G.degree x)]
        refine Finset.card_le_card_of_injOn Fin.val (fun p hp => ?_)
          (Fin.val_injective.injOn)
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp
        simpa using hp.2.1)
    rw [Finset.card_univ, smul_eq_mul] at this
    exact this.trans (Nat.mul_le_mul_right d hF)
  unfold phi
  exact Nat.add_le_add h1 (Nat.mul_le_mul (by omega) (by omega))

/-! ## Ignorance-R with tokens -/

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
  MobilityMatters.Papers.IgnoranceR in
/-- Ignorance-R with the states coded by `encS` and the whiteboards by `boardCode`. -/
noncomputable def ignoranceRTokens (n D : ℕ) : Protocol ℕ ℕ D :=
  Encode.encProtocol (ignoranceR n D) (IgnoranceRCoded.encS D) (IgnoranceRCoded.decS D)
    (boardCode D) (boardDecode D)

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
  MobilityMatters.Papers.IgnoranceR in
/-- **With enough tokens, the token game of Ignorance-R has the positions and statuses of
Ignorance-R** on every graph of at most `F` nodes and degrees at most `d`. -/
theorem run_ignoranceRTokens {V : Type*} [Fintype V] {D k d F R τ : ℕ} {G : PortGraph V D}
    {b h : V} (hR : ∀ t ∈ goodData d F, dataCode t ≤ R) (hF : Fintype.card V ≤ F)
    (hd : ∀ x, G.degree x ≤ d) (hhb : h ≠ b)
    (hτ : R * (k * (12 + 6 * F) + (13 + 6 * F) * (2 * F + F * d) + 1) ≤ τ)
    (σ : ℕ → Fin k × Bool) (t : ℕ) :
    ∃ a : Fin k → ℕ, run (net G) b h (tokenGame τ (ignoranceRTokens (Fintype.card V) D)) σ t =
      withTokens a (Encode.encConfig (IgnoranceRCoded.encS D) (boardCode D)
        (run (net G) b h (ignoranceR (Fintype.card V) D) σ t)) := by
  have henc : ∀ t, run (net G) b h (ignoranceRTokens (Fintype.card V) D) σ t =
      Encode.encConfig (IgnoranceRCoded.encS D) (boardCode D)
        (run (net G) b h (ignoranceR (Fintype.card V) D) σ t) := fun t =>
    Encode.run_encode (ignoranceR (Fintype.card V) D) _ _ _ _ (IgnoranceRCoded.decS_encS D)
      (boardDecode_boardCode D) (net G) b h σ t
  obtain ⟨a, ha, -⟩ := run_tokens (ignoranceRTokens (Fintype.card V) D) (net G) b h σ
    (boardCode_blank D) (R := R)
    (fun t => phi G h (Fintype.card V) (run (net G) b h (ignoranceR (Fintype.card V) D) σ t))
    (fun t x => by rw [henc]; exact board_code_le hR hF hd hhb σ t x)
    (fun t => by
      rw [henc, henc]
      exact (phi_step (G := G) rfl hhb (inv_run (G := G) (D := D) rfl hhb σ t) (σ t)).imp
        (fun h => congrArg _ h) id)
    (fun t => phi_mono (G := G) rfl hhb σ (Nat.le_succ t))
    (fun t => phi_le_degree (inv_run (G := G) (D := D) rfl hhb σ t) hF hd) hτ t
  exact ⟨a, by rw [ha, henc]⟩

/-- **Ignorance-R with tokens on graphs of bounded size**: one constant `C`; for every degree class
`d` and size bound `F`, with enough tokens per agent, `d + 2` agents meet the covering goal within
`C n² + C` moves on every instance of at most `F` nodes of the class. -/
theorem small_graphs : ∃ C : ℕ, ∀ d F : ℕ, ∃ τ₀ : ℕ, ∀ τ : ℕ, τ₀ ≤ τ →
    ∃ P : ℕ → (D : ℕ) → ProtoT .async D, ∀ w : GraphInst, maxDegree .arbitrary w ≤ d → w.n ≤ F →
      CostBound axes_tokens (⟨P, d + 2, τ⟩ : KnownAlgo .async) w (C * w.n ^ 2 + C) := by
  classical
  refine ⟨8, fun d F => ?_⟩
  obtain ⟨R, hR⟩ := exists_code_bound d F
  refine ⟨R * ((d + 2) * (12 + 6 * F) + (13 + 6 * F) * (2 * F + F * d) + 1), fun τ hτ => ?_⟩
  refine ⟨fun n D => ignoranceRTokens n D, fun w hw hF => ?_⟩
  have hd : ∀ x, w.G.degree x ≤ d := fun x =>
    (Finset.le_sup (f := w.G.degree) (Finset.mem_univ x)).trans hw
  change ∀ b, b ≠ w.h → ∀ σ : ℕ → Fin (d + 2) × Bool, Papers.BlackHoleModel.Fair σ →
    ∃ T, Papers.BlackHoleModel.SolvedCover (Papers.BlackHoleModel.net w.G) b
        (Papers.BlackHoleModel.run (Papers.BlackHoleModel.net w.G) b w.h
          (tokenGame τ (ignoranceRTokens w.n w.D)) σ T) ∧
      movesBefore (Papers.BlackHoleModel.net w.G) b w.h
        (tokenGame τ (ignoranceRTokens w.n w.D)) σ T ≤ 8 * w.n ^ 2 + 8
  intro b hb σ hσ
  have hrun := run_ignoranceRTokens (G := w.G) (h := w.h) (b := b) hR
    (by simpa using hF) hd (Ne.symm hb) hτ σ
  obtain ⟨T, hT, hm⟩ := Papers.IgnoranceR.ignoranceR_cost w.noLoops w.twoConnected (Ne.symm hb)
    (Nat.lt_of_le_of_lt (hd b) (by omega : d < d + 2)) σ hσ
  simp only [Fintype.card_fin] at hT hm hrun
  refine ⟨T, ?_, le_trans (le_of_eq ?_) (hm.trans (Nat.le_add_right _ 8))⟩
  · obtain ⟨a, ha⟩ := hrun T
    rw [ha]
    exact hT
  · unfold movesBefore
    refine congrArg Finset.card (Finset.filter_congr fun t _ => ?_)
    obtain ⟨a, ha⟩ := hrun t
    obtain ⟨a', ha'⟩ := hrun (t + 1)
    rw [ha, ha']
    rfl

end MobilityMatters.Survey.BlackHoleSearch.TokensSmallGraphs
