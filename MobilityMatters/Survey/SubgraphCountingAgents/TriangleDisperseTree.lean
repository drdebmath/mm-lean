module

public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetupPhases
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSReady
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSFreeze
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSProbe
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSUnit
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSLevel
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSChase
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSWork

@[expose] public section

/-!
# arbitrary-start dispersion with a stored spanning tree and leader detection (hub task #2195)

[Chand2026Triangle] §IV, citing [20] (Kshemkalyani, Kumar, Molla and Sharma, near-linear time
leader election in multiagent networks): the research core of termination-detecting dispersion.

From an arbitrary start (`phaseLight D 0`, many agents possibly co-located) one uniform local rule
reaches, by a round `s ≤ C·(n·log₂²n) + C`, a dispersed configuration (one agent per node) in which

* every agent's light stores its parent port (`parOf`, `none` only at the leader `i₀`) and the set
  of its child ports (`kidsOf`), and the parent ports form a rooted spanning tree;
* every non-leader agent is at a fixed point of the rule when it is alone at its node (it stays
  and keeps its light);
* the leader's `done` flag is raised for the first time at `s`, and no other agent's flag is
  raised at `s` (nor any flag before `s`).

The register stays within `C·(D·log₂n) + C` bits in every round.  No agent knows `n` or the
maximum degree; `D` is only an upper bound, so the rule uses the degree it receives.

| source | Lean name | status |
|---|---|---|
| [Chand2026Triangle] §IV, cited [20] (contract) | `TreeDoneCert` | DEFINED |
| own variant, a phase property is kept | `phase_mono` | PROVED |
| own variant, from level `i` to level `i + 1` | `phase_step` | PROVED |
| own variant, time to pass 3, `O(n log² n)` | `reach_pass3` | PROVED |
| own variant of [Kshemkalyani2025NearLinear], rule of hub task #6919 | `treeDone_tkRule` | PROVED |
| [Chand2026Triangle] §IV, cited [20] | `exists_treeDone` | PROVED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleDisperseTree

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases

/-- Leader-detected dispersion with a stored spanning tree (parent port and child ports in every
light), a fixed point at every non-leader agent, and a leader flag first raised at `s`. -/
def TreeDoneCert (rule : TRule 1) (parOf : ∀ D, TMem 1 D → Option (Fin D))
    (kidsOf : ∀ D, TMem 1 D → Finset (Fin D)) (done : ∀ D, TMem 1 D → Bool) (C : ℕ) : Prop :=
  ∀ (w : GraphAgentInstance) (k : ℕ) (R : PhaseRun rule w k), 2 ≤ w.n →
    (∀ i, R.lt 0 i = phaseLight w.D 0 (some (R.lab i))) →
    Bounded R C ∧
    ∃ s ≤ C * (w.n * Nat.log2 w.n ^ 2) + C, ∃ i₀ : Fin k,
      Function.Bijective (R.pos s) ∧
      -- the parent ports form a rooted spanning tree with the unique root `i₀`
      (∃ depth : Fin k → ℕ, ∀ i, (parOf w.D (R.lt s i) = none ↔ depth i = 0) ∧
        ∀ q, parOf w.D (R.lt s i) = some q → q.val < w.G.degree (R.pos s i) ∧
          ∃ j, R.pos s j = w.G.nbr (R.pos s i) q ∧ depth i = depth j + 1) ∧
      (∀ i, parOf w.D (R.lt s i) = none ↔ i = i₀) ∧
      -- the child ports are exactly the ports to the agents whose parent port leads back
      (∀ i (q : Fin w.D), q ∈ kidsOf w.D (R.lt s i) ↔
        q.val < w.G.degree (R.pos s i) ∧ ∃ j, R.pos s j = w.G.nbr (R.pos s i) q ∧
          parOf w.D (R.lt s j) = some (w.G.rev (R.pos s i) q)) ∧
      -- every non-leader agent, alone at its node, stays and keeps its light
      (∀ i, i ≠ i₀ →
        (rule w.D (w.G.degree (R.pos s i)) (w.G.rev (R.pos s i)) (R.lt s i) 0).2 = .stay ∧
        { (rule w.D (w.G.degree (R.pos s i)) (w.G.rev (R.pos s i)) (R.lt s i) 0).1 with
            label := (R.lt s i).label } = R.lt s i) ∧
      -- the leader's flag is raised first at `s`, and only the leader's
      (∀ t < s, ∀ i, done w.D (R.lt t i) = false) ∧
      done w.D (R.lt s i₀) = true ∧
      (∀ i, i ≠ i₀ → done w.D (R.lt s i) = false)

/-- The logarithm of a polynomially bounded round number. -/
theorem log2_poly {n C U : ℕ} (hn : 2 ≤ n) (hU : U ≤ C * (n * Nat.log2 n ^ 2) + C) :
    Nat.log2 (n + U) ≤ (2 * C + 8) * Nat.log2 n ^ 2 := by
  have hL : 1 ≤ Nat.log2 n := (Nat.le_log2 (by omega)).mpr (by omega)
  have h1 : n < 2 ^ (Nat.log2 n + 1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
  have h2 : Nat.log2 n < 2 ^ Nat.log2 n := Nat.lt_two_pow_self
  have h3 : 2 * C + 1 < 2 ^ (2 * C + 1) := Nat.lt_two_pow_self
  generalize Nat.log2 n = L at *
  have h4 : n * L ^ 2 ≤ 2 ^ (L + 1) * (2 ^ L) ^ 2 :=
    Nat.mul_le_mul h1.le (Nat.pow_le_pow_left h2.le 2)
  have h5 : 2 ^ (L + 1) * (2 ^ L) ^ 2 = 2 ^ (3 * L + 1) := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  have h6 : n ≤ 2 ^ (3 * L + 1) := h1.le.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h7 : 1 ≤ 2 ^ (3 * L + 1) := Nat.one_le_two_pow
  have h8 : n + U < 2 ^ (2 * C + 1 + (3 * L + 1)) := by
    rw [pow_add]
    calc n + U ≤ 2 ^ (3 * L + 1) + (C * 2 ^ (3 * L + 1) + C * 2 ^ (3 * L + 1)) := by
          have a := Nat.mul_le_mul_left C (h4.trans h5.le)
          have b := Nat.mul_le_mul_left C h7
          omega
      _ = (2 * C + 1) * 2 ^ (3 * L + 1) := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right h3 (by omega)
  have h9 : Nat.log2 (n + U) < 2 * C + 1 + (3 * L + 1) := (Nat.log2_lt (by omega)).mpr h8
  have h10 : L ≤ L ^ 2 := by nlinarith
  nlinarith

open TriangleKKMSRule TriangleKKMSInv TriangleKKMSProbe TriangleKKMSUnit TriangleKKMSLevel
  TriangleKKMSChase TriangleKKMSWork in
/-- The level of a token is read off its group. -/
theorem gl_of_gp {w : GraphAgentInstance} {k : ℕ} {R : PhaseRun tkRule w k} {t t' : ℕ} {i j : Fin k}
    (h : gp R t i = gp R t' j) : (rc R t i).gl = (rc R t' j).gl :=
  congrArg (fun x => (ofLex x).1) h

open TriangleKKMSRule TriangleKKMSInv TriangleKKMSProbe TriangleKKMSUnit TriangleKKMSLevel
  TriangleKKMSChase TriangleKKMSWork in
/-- No earlier unit has a token in pass 3 either. -/
theorem pre_mono {w : GraphAgentInstance} {k : ℕ} {R : PhaseRun tkRule w k} {U M : ℕ}
    (h : Pre R M) (hU : U ≤ M) : Pre R U := fun V hV => h V (lt_of_lt_of_le hV hU)

/-- A property that every step keeps is kept over a window. -/
theorem carry {P : ℕ → Prop} {a M : ℕ} (hs : ∀ V, a ≤ V → V + 1 ≤ M → P V → P (V + 1)) (h : P a) :
    ∀ V, a ≤ V → V ≤ M → P V := by
  intro V hV
  induction V, hV using Nat.le_induction with
  | base => exact fun _ => h
  | succ V hV ih => exact fun hM => hs V hV hM (ih (by omega))

open TriangleKKMSRule TriangleKKMSInv TriangleKKMSProbe TriangleKKMSUnit TriangleKKMSLevel
  TriangleKKMSChase TriangleKKMSWork in
/-- Under `P(i)` a token with zombies has a level above `i`. -/
theorem ph_heavy {w : GraphAgentInstance} {k : ℕ} {R : PhaseRun tkRule w k} {i U : ℕ}
    (h : Ph R i U) : Heavy R (rest U) (i + 1) := by
  intro g hg hl
  simp only [Lone, not_forall, not_not] at hl
  obtain ⟨a, ha, hp⟩ := hl
  exact h.1 a ha g hg.1 hp.symm

open TriangleKKMSRule TriangleKKMSInv TriangleKKMSProbe TriangleKKMSUnit TriangleKKMSLevel
  TriangleKKMSChase TriangleKKMSWork in
/-- Under `P(i)` a token of level at most `i + 1` is an old token of the same group. -/
theorem token_from {w : GraphAgentInstance} {k : ℕ} (R : PhaseRun tkRule w k) (h0 : Start R)
    {i U : ℕ} (hU : Pre R (U + 1)) (h : Ph R i U) {h' : Fin k} (hh' : Hd R (rest (U + 1)) h')
    (hi : (rc R (rest (U + 1)) h').gl ≤ i + 1) :
    ∃ g, Hd R (rest U) g ∧ gp R (rest (U + 1)) h' = gp R (rest U) g := by
  obtain ⟨g, hg, hb, hle, hrise⟩ := token_step R h0 hU hh'
  have heq : (rc R (rest U) g).gl = (rc R (rest (U + 1)) h').gl := by
    by_contra hne
    have hlt := lt_of_le_of_ne hle hne
    obtain ⟨-, -, p, fw, hp0, hpd, ht, hbig⟩ := h.2 g hg (by omega)
    have ht5 := probe_frame R h0 (pre_mono hU (by omega)) hg ht
    rcases hrise hlt with ⟨a, j, ha, hj, hp, hl⟩ | ⟨p', fw', j, ht', hn, -, -, hlt'⟩
    · have := h.1 a ha j hj hp
      omega
    · rw [ht5] at ht'
      obtain ⟨rfl, rfl⟩ : p = p' ∧ fw = fw' := by simpa using ht'
      exact absurd (hbig j hn) (lt_asymm hlt')
  exact ⟨g, hg, by simp only [gp, heq, hb]⟩

open TriangleKKMSRule TriangleKKMSInv TriangleKKMSProbe TriangleKKMSUnit TriangleKKMSLevel
  TriangleKKMSChase TriangleKKMSWork in
/-- A stuck token stays stuck while it is alone and every token with zombies has a larger level. -/
theorem stuck_step {w : GraphAgentInstance} {k : ℕ} (R : PhaseRun tkRule w k) (h0 : Start R)
    {c U : ℕ} (hU : Pre R (U + 1)) (hv : Heavy R (rest U) (c + 1)) {g h' : Fin k}
    (hg : Hd R (rest U) g) (hs : Stuck R (rest U) g) (hh' : Hd R (rest (U + 1)) h')
    (hgp : gp R (rest (U + 1)) h' = gp R (rest U) g) (hi : (rc R (rest (U + 1)) h').gl ≤ c)
    (hL : Lone R (rest (U + 1)) h') : Stuck R (rest (U + 1)) h' := by
  have hU0 : Pre R U := pre_mono hU (by omega)
  have r0 := rest_inv R h0 hU0
  have glle : ∀ {t t' : ℕ} {a b : Fin k}, gp R t a ≤ gp R t' b → (rc R t a).gl ≤ (rc R t' b).gl := by
    intro t t' a b hab
    rcases (Prod.Lex.le_iff.mp hab) with h1 | h1
    · exact le_of_lt h1
    · exact le_of_eq h1.1
  obtain ⟨-, -, p, fw, hp0, hpd, ht, hbig⟩ := hs
  have ht5 := probe_frame R h0 hU0 hg ht
  have fillg : ∀ j, Zo R (rest U) j → Se R (rest (U + 1)) j →
      c < (rc R (rest (U + 1)) j).gl := by
    intro j hj hj'
    obtain ⟨f, hf, hfl, hfle, -⟩ := fill R h0 hU hj hj'
    exact (hv f hf hfl).trans (glle hfle)
  rcases (token_move R h0 hU hg hh' hgp).2.2 p fw hp0 ht5 with
    ⟨rfl, -, ht', -⟩ | ⟨-, -, ⟨q, hq, hpos⟩, hsm⟩
  · have hm := home_mono R h0 hU hg.1
    refine ⟨hh', hL, p, fw, hp0, by rw [hm.2.1]; exact hpd, ht', fun j hn => ?_⟩
    obtain ⟨hd, hj', q, hq, hpos⟩ := hn
    rw [hm.2.1] at hd hpos
    rcases r0.role j with hj | hj
    · have hmj := home_mono R h0 hU hj
      rw [hgp]
      exact (hbig j ⟨hd, hj, q, hq, hmj.2.1 ▸ hpos⟩).trans_le hmj.2.2
    · exact Prod.Lex.lt_iff.mpr (Or.inl (lt_of_le_of_lt hi (fillg j hj hj')))
  · exfalso
    rcases r0.role h' with hj | hj
    · have hmj := home_mono R h0 hU hj
      exact absurd (hbig h' ⟨hpd, hj, q, hq, hmj.2.1 ▸ hpos⟩) (not_lt.mpr (hsm hj))
    · exact absurd (fillg h' hj hh'.1) (by omega)

open TriangleKKMSRule TriangleKKMSInv TriangleKKMSProbe TriangleKKMSUnit TriangleKKMSLevel
  TriangleKKMSChase TriangleKKMSWork in
/-- **`P(i)` is kept** by every unit. -/
theorem phase_mono {w : GraphAgentInstance} {k : ℕ} (R : PhaseRun tkRule w k) (h0 : Start R)
    {i U : ℕ} (hU : Pre R (U + 1)) (h : Ph R i U) : Ph R i (U + 1) := by
  have r0 := rest_inv R h0 (pre_mono hU (Nat.le_succ U))
  refine ⟨fun a ha j' hj' hp' => ?_, fun h' hh' hi => ?_⟩
  · obtain ⟨ha0, hst⟩ := zombie_step R h0 hU ha
    obtain ⟨j, hj, hp⟩ := r0.host a
    exact (h.1 a ha0 j hj hp).trans_le (hst j j' hj hp hj' hp').1
  · obtain ⟨g, hg, hgp⟩ := token_from R h0 hU h hh' (by omega)
    have hl := gl_of_gp hgp
    have hs := h.2 g hg (by omega)
    refine stuck_step R h0 hU (ph_heavy h) hg hs hh' hgp hi ?_
    by_contra hl'
    obtain ⟨a, j, ha, hj, hp, hle, -⟩ := lone_stay R h0 hU hg hs.2.1 hh' hgp hl'
    have := h.1 a ha j hj hp
    omega

open TriangleKKMSRule TriangleKKMSInv TriangleKKMSProbe TriangleKKMSUnit TriangleKKMSLevel
  TriangleKKMSChase TriangleKKMSWork in
/-- A free light zombie of level `l`: its node has no token, and all zombies there are below `l`. -/
def Free {w : GraphAgentInstance} {k : ℕ} (R : PhaseRun tkRule w k) (l V : ℕ) (a : Fin k) : Prop :=
  Zo R (rest V) a ∧ ∃ j, Se R (rest V) j ∧ R.pos (rest V) j = R.pos (rest V) a ∧
    (rc R (rest V) j).gl = l ∧ (rc R (rest V) j).head = false ∧ Light R (rest V) j

open TriangleKKMSRule TriangleKKMSInv TriangleKKMSProbe TriangleKKMSUnit TriangleKKMSLevel
  TriangleKKMSChase TriangleKKMSWork in
/-- Under `P(i)` a free light zombie of level `i + 1` was one before, at a node without a strong
grave. -/
theorem free_back {w : GraphAgentInstance} {k : ℕ} (R : PhaseRun tkRule w k) (h0 : Start R)
    {i U : ℕ} (hU : Pre R (U + 1)) (h : Ph R i U) {a : Fin k} (hf : Free R (i + 1) (U + 1) a) :
    Free R (i + 1) U a ∧ ∀ j, Se R (rest U) j → R.pos (rest U) j = R.pos (rest U) a →
      (rc R (rest U) j).grave < (rc R (rest U) j).gl := by
  obtain ⟨ha', j', hj', hp', hl', hh', hL'⟩ := hf
  have r0 := rest_inv R h0 (pre_mono hU (Nat.le_succ U))
  obtain ⟨ha, hz⟩ := zombie_step R h0 hU ha'
  obtain ⟨j, hj, hp⟩ := r0.host a
  have h1 := hz j j' hj hp hj' hp'
  have h2 := h.1 a ha j hj hp
  have e : (rc R (rest U) j).gl = i + 1 := by omega
  have h3 := h1.2 (by omega) (by rw [e]; exact ph_heavy h) hh' hL'
  refine ⟨⟨ha, j, hj, hp, e, h3.1, h3.2.2⟩, fun j₂ hj₂ hp₂ => ?_⟩
  rw [r0.inj j₂ j hj₂ hj (hp₂.trans hp.symm)]
  exact h3.2.1

open TriangleKKMSRule TriangleKKMSInv TriangleKKMSProbe TriangleKKMSUnit TriangleKKMSLevel
  TriangleKKMSChase TriangleKKMSWork in
/-- **The phase step**: from `P(i)` to `P(i + 1)` in `2 T + 2 n + 4` units, where `T` bounds the work
of one token (`token_work`) in the window that ends at unit `M`. -/
theorem phase_step {w : GraphAgentInstance} {k : ℕ} (R : PhaseRun tkRule w k) (h0 : Start R)
    {T M i U : ℕ} (hM : Pre R M)
    (tw : ∀ V, V + T < M → ∀ g : ℕ ×ₗ ℕ, ∃ V', V ≤ V' ∧ V' ≤ V + T ∧
      ∀ h, Hd R (rest V') h → gp R (rest V') h = g → Blocked R (rest V') h)
    (hP : Ph R i U) (hle : U + (2 * T + 2 * w.n + 4) ≤ M) :
    Ph R (i + 1) (U + (2 * T + 2 * w.n + 4)) := by
  have pre : ∀ {V}, V ≤ M → Pre R V := fun h => pre_mono hM h
  have ph : ∀ V, U ≤ V → V ≤ M → Ph R i V :=
    carry (fun V _ h1 h2 => phase_mono R h0 (pre h1) h2) hP
  -- (1) free light zombies of level `i + 1` disappear and do not come back
  have fr : ∀ a V, U + w.n + 2 ≤ V → V ≤ M → ¬ Free R (i + 1) V a := by
    intro a
    have keep : ∀ V₀, U ≤ V₀ → ¬ Free R (i + 1) V₀ a → ∀ V, V₀ ≤ V → V ≤ M → ¬ Free R (i + 1) V a :=
      fun V₀ hV₀ h => carry (fun V h1 h2 h3 h4 =>
        h3 (free_back R h0 (pre h2) (ph V (by omega) (by omega)) h4).1) h
    suffices ∃ V₀, U ≤ V₀ ∧ V₀ ≤ U + w.n + 2 ∧ ¬ Free R (i + 1) V₀ a by
      obtain ⟨V₀, h1, h2, h3⟩ := this
      exact fun V hV => keep V₀ h1 h3 V (by omega)
    by_cases ha : Zo R (rest U) a
    · obtain ⟨V, hV, hV', hc⟩ := weak_chase R h0 (pre (by omega)) ha (i + 1)
        (fun j hj hp => hP.1 a ha j hj hp) (fun V h1 h2 => ph_heavy (ph V h1 (by omega)))
      have r := rest_inv R h0 (pre (show V ≤ M by omega))
      rcases hc with hc | ⟨j, hj, hp, hc⟩
      · exact ⟨V, hV, by omega, fun h => hc h.1⟩
      · by_cases hg : (rc R (rest V) j).gl ≤ (rc R (rest V) j).grave
        · refine ⟨V + 1, by omega, by omega, fun h => ?_⟩
          have := (free_back R h0 (pre (by omega)) (ph V hV (by omega)) h).2 j hj hp
          omega
        · refine ⟨V, hV, by omega, ?_⟩
          rintro ⟨-, j₂, hj₂, hp₂, hl₂, hh₂, hL₂⟩
          obtain rfl := r.inj j₂ j hj₂ hj (hp₂.trans hp.symm)
          rcases hc with hc | hc | hc | ⟨b, hb, hpb, hc⟩
          · omega
          · rw [hh₂] at hc; exact absurd hc (by decide)
          · exact hg hc
          · have := hL₂ b hb (hpb.trans hp.symm)
            omega
    · exact ⟨U, le_rfl, by omega, fun h => ha h.1⟩
  -- (2) every token of level `i + 1` is alone
  have lone : ∀ V, U + w.n + 2 + T ≤ V → V ≤ M → ∀ h, Hd R (rest V) h →
      (rc R (rest V) h).gl = i + 1 → Lone R (rest V) h := by
    intro V hV hVM h hh hl
    obtain ⟨V', h1, h2, h3⟩ := tw (U + w.n + 2) (by omega) (gp R (rest V) h)
    refine carry (P := fun V' => ∀ h', Hd R (rest V') h' → gp R (rest V') h' = gp R (rest V) h →
      Lone R (rest V') h') (a := V') (M := M) ?_ (fun h' a b => (h3 h' a b).2.1) V (by omega) hVM
      h hh rfl
    intro V₁ hV₁ hM₁ ih h' hh' hg'
    have hl' := gl_of_gp hg'
    obtain ⟨g, hg, hgp⟩ := token_from R h0 (pre hM₁) (ph V₁ (by omega) (by omega)) hh' (by omega)
    have hlg := gl_of_gp hgp
    by_contra hn
    obtain ⟨a, j, ha, hj, hp, hle, hc⟩ :=
      lone_stay R h0 (pre hM₁) hg (ih g hg (hgp.symm.trans hg')) hh' hgp hn
    have h5 := (ph V₁ (by omega) (by omega)).1 a ha j hj hp
    have h6 := hc (by omega)
    exact fr a V₁ (by omega) (by omega) ⟨ha, j, hj, hp, by omega, h6.1, h6.2⟩
  have heavy : ∀ V, U + w.n + 2 + T ≤ V → V ≤ M → Heavy R (rest V) (i + 1 + 1) := by
    intro V hV hVM h hh hl
    have h1 : i + 1 ≤ (rc R (rest V) h).gl := ph_heavy (ph V (by omega) hVM) h hh hl
    rcases Nat.lt_or_ge (i + 1) (rc R (rest V) h).gl with h2 | h2
    · exact h2
    · exact absurd (lone V hV hVM h hh (by omega)) hl
  -- (3) every token of level `i + 1` is stuck
  have stuck : ∀ V, U + w.n + 2 + 2 * T ≤ V → V ≤ M → ∀ h, Hd R (rest V) h →
      (rc R (rest V) h).gl ≤ i + 1 → Stuck R (rest V) h := by
    intro V hV hVM h hh hl
    rcases Nat.lt_or_ge i (rc R (rest V) h).gl with hi | hi
    swap
    · exact (ph V (by omega) hVM).2 h hh hi
    obtain ⟨V', h1, h2, h3⟩ := tw (U + w.n + 2 + T) (by omega) (gp R (rest V) h)
    refine carry (P := fun V' => ∀ h', Hd R (rest V') h' → gp R (rest V') h' = gp R (rest V) h →
      Stuck R (rest V') h') (a := V') (M := M) ?_ (fun h' a b => ?_) V (by omega) hVM h hh rfl
    · intro V₁ hV₁ hM₁ ih h' hh' hg'
      have hl' := gl_of_gp hg'
      obtain ⟨g, hg, hgp⟩ := token_from R h0 (pre hM₁) (ph V₁ (by omega) (by omega)) hh' (by omega)
      exact stuck_step R h0 (pre hM₁) (heavy V₁ (by omega) (by omega)) hg
        (ih g hg (hgp.symm.trans hg')) hh' hgp (by omega)
        (lone (V₁ + 1) (by omega) hM₁ h' hh' (by omega))
    · obtain ⟨c1, c2, p, hp0, hpd, ht, hn⟩ := h3 h' a b
      exact ⟨c1, c2, p, true, hp0, hpd, ht, fun j hj => absurd ⟨j, hj⟩ hn⟩
  -- (4) every zombie passes level `i + 1`
  refine ⟨fun a ha j hj hp => ?_, stuck _ (by omega) hle⟩
  have back : ∀ V, U ≤ V → V ≤ U + (2 * T + 2 * w.n + 4) → Zo R (rest V) a := by
    intro V hV hV'
    by_contra hn
    exact carry (P := fun V => ¬ Zo R (rest V) a) (a := V) (M := M)
      (fun V₁ _ h2 h3 h4 => h3 (zombie_step R h0 (pre h2) h4).1) hn _ hV' hle ha
  obtain ⟨V, hV, hV', hc⟩ := chase R h0 (U := U + w.n + 2 + 2 * T) (pre (by omega))
    (back _ (by omega) (by omega)) (i + 1)
    (fun j hj hp => (ph _ (by omega) (by omega)).1 a (back _ (by omega) (by omega)) j hj hp)
    (fun V h1 h2 => stuck V h1 (by omega))
  rcases hc with hc | ⟨j₁, hj₁, hp₁, hc⟩
  · exact absurd (back V (by omega) (by omega)) hc
  · refine carry (P := fun V => ∀ j, Se R (rest V) j → R.pos (rest V) j = R.pos (rest V) a →
      i + 1 < (rc R (rest V) j).gl) (a := V) (M := U + (2 * T + 2 * w.n + 4)) ?_ ?_ _ (by omega)
      le_rfl j hj hp
    · intro V₁ h1 h2 ih j' hj' hp'
      obtain ⟨j₀, hj₀, hp₀⟩ := (rest_inv R h0 (pre (show V₁ ≤ M by omega))).host a
      exact (ih j₀ hj₀ hp₀).trans_le
        ((zombie_step R h0 (pre (by omega)) (back _ (by omega) h2)).2 j₀ j' hj₀ hp₀ hj' hp').1
    · intro j₂ hj₂ hp₂
      rw [(rest_inv R h0 (pre (show V ≤ M by omega))).inj j₂ j₁ hj₂ hj₁ (hp₂.trans hp₁.symm)]
      exact hc

open TriangleKKMSRule TriangleKKMSInv TriangleKKMSProbe TriangleKKMSUnit TriangleKKMSLevel
  TriangleKKMSChase TriangleKKMSWork in
/-- Without zombies every node has a settler, so no token is blocked. -/
theorem not_blocked {w : GraphAgentInstance} {k : ℕ} (R : PhaseRun tkRule w k) (h0 : Start R)
    {V : ℕ} (hV : Pre R V) (hz : ∀ a, ¬ Zo R (rest V) a) (h : Fin k) : ¬ Blocked R (rest V) h := by
  rintro ⟨-, -, p, hp0, hpd, -, hn⟩
  have r := rest_inv R h0 hV
  have se : ∀ i, Se R (rest V) i := fun i => (r.role i).resolve_right (hz i)
  have bij : Function.Bijective (R.pos (rest V)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j h => r.inj i j (se i) (se j) h, by simp [R.hkn]⟩
  obtain ⟨u, -, -, q, hq, hu⟩ := exists_lead hp0 hpd
  obtain ⟨j, hj⟩ := bij.2 u
  exact hn ⟨j, hpd, se j, q, hq, hj.trans hu.symm⟩

open TriangleKKMSRule TriangleKKMSInv TriangleKKMSProbe TriangleKKMSUnit TriangleKKMSLevel
  TriangleKKMSChase TriangleKKMSWork in
/-- **The end game**: without zombies the smallest level of a token rises within `T + 1` units. -/
theorem level_up {w : GraphAgentInstance} {k : ℕ} (R : PhaseRun tkRule w k) (h0 : Start R)
    {T M l V : ℕ} (hM : Pre R M)
    (tw : ∀ V, V + T < M → ∀ g : ℕ ×ₗ ℕ, ∃ V', V ≤ V' ∧ V' ≤ V + T ∧
      ∀ h, Hd R (rest V') h → gp R (rest V') h = g → Blocked R (rest V') h)
    (hz : ∀ V', V ≤ V' → V' ≤ M → ∀ a, ¬ Zo R (rest V') a)
    (hl : ∀ h, Hd R (rest V) h → l < (rc R (rest V) h).gl) (hle : V + (T + 1) ≤ M) :
    ∀ h, Hd R (rest (V + (T + 1))) h → l + 1 < (rc R (rest (V + (T + 1))) h).gl := by
  have pre : ∀ {V}, V ≤ M → Pre R V := fun h => pre_mono hM h
  have low : ∀ V', V ≤ V' → V' ≤ M → ∀ h, Hd R (rest V') h → l < (rc R (rest V') h).gl := by
    refine carry (fun V₁ _ h2 ih h' hh' => ?_) hl
    obtain ⟨g, hg, -, hle, -⟩ := token_step R h0 (pre h2) hh'
    exact (ih g hg).trans_le hle
  intro h hh
  by_contra hn
  have h1 := low _ (by omega) hle h hh
  obtain ⟨V', h2, h3, h4⟩ := tw V (by omega) (gp R (rest (V + (T + 1))) h)
  refine carry (P := fun V' => ∀ h', Hd R (rest V') h' →
    gp R (rest V') h' ≠ gp R (rest (V + (T + 1))) h) (a := V') (M := M) ?_
    (fun h' a b => not_blocked R h0 (pre (by omega)) (hz V' h2 (by omega)) h' (h4 h' a b))
    _ (by omega) hle h hh rfl
  intro V₁ h5 h6 ih h' hh' hg'
  obtain ⟨g, hg, hb, hle', -⟩ := token_step R h0 (pre h6) hh'
  have h7 := low V₁ (by omega) (by omega) g hg
  have h8 := gl_of_gp hg'
  have h9 : (rc R (rest V₁) g).gl = (rc R (rest (V₁ + 1)) h').gl := by omega
  exact ih g hg (by rw [← hg']; simp only [gp, h9, hb])

/-- The constants of the time bound: the phases and the end game fit into `C' n log2² n + C'`
units, although the length of a token's work depends on the logarithm of that bound. -/
theorem time_fit (C : ℕ) : ∃ C', ∀ n, 2 ≤ n → ∃ L,
    Nat.log2 (n + (C' * (n * Nat.log2 n ^ 2) + C')) ≤ L ∧
    (Nat.log2 n + 1) * (2 * (C * (n * L) + C) + 2 * n + 4) +
      (Nat.log2 n + 1) * (C * (n * L) + C + 1) ≤ C' * (n * Nat.log2 n ^ 2) + C' := by
  obtain ⟨m, hm⟩ : ∃ m, 6 * C * (m + 7) + 14 ≤ 2 ^ m := by
    refine ⟨2 * (12 * C + 60), ?_⟩
    have h : 12 * C + 60 + 1 ≤ 2 ^ (12 * C + 60) := Nat.lt_two_pow_self
    have h2 := Nat.mul_le_mul h h
    rw [← pow_add, ← two_mul] at h2
    refine le_trans ?_ h2
    nlinarith
  refine ⟨2 ^ m, fun n hn => ⟨(m + 6) * Nat.log2 n, ?_, ?_⟩⟩
  all_goals
    have hL : 1 ≤ Nat.log2 n := (Nat.le_log2 (by omega)).mpr (by omega)
    have h1 : n < 2 ^ (Nat.log2 n + 1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
    have h2 : Nat.log2 n < 2 ^ Nat.log2 n := Nat.lt_two_pow_self
    generalize Nat.log2 n = L at *
  · have h4 : n * L ^ 2 ≤ 2 ^ (L + 1) * (2 ^ L) ^ 2 :=
      Nat.mul_le_mul h1.le (Nat.pow_le_pow_left h2.le 2)
    have h5 : 2 ^ (L + 1) * (2 ^ L) ^ 2 = 2 ^ (3 * L + 1) := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    have h6 : n ≤ 2 ^ (3 * L + 1) := h1.le.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have h7 : 1 ≤ 2 ^ (3 * L + 1) := Nat.one_le_two_pow
    have h8 : n + (2 ^ m * (n * L ^ 2) + 2 ^ m) < 2 ^ (m + 2 + (3 * L + 1)) := by
      have a := Nat.mul_le_mul_left (2 ^ m) (h4.trans h5.le)
      have b := Nat.mul_le_mul_left (2 ^ m) h7
      have c : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have d := Nat.mul_le_mul_right (2 ^ (3 * L + 1)) c
      have e : 2 ^ (m + 2 + (3 * L + 1)) = 4 * (2 ^ m * 2 ^ (3 * L + 1)) := by
        rw [pow_add, pow_add]; ring
      rw [e]
      omega
    have h9 : Nat.log2 (n + (2 ^ m * (n * L ^ 2) + 2 ^ m)) < m + 2 + (3 * L + 1) :=
      (Nat.log2_lt (by omega)).mpr h8
    nlinarith
  · have a1 : n * L ≤ n * L ^ 2 := Nat.mul_le_mul_left n (by nlinarith)
    have a2 : 1 ≤ n * L := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have a3 : L ≤ n * L ^ 2 := by nlinarith
    calc _ = (L + 1) * (3 * (C * (n * ((m + 6) * L)) + C) + 2 * n + 5) := by ring
      _ ≤ (2 * L) * (3 * (C * (n * ((m + 6) * L)) + C * (n * L)) + 2 * n + 5) := by
          refine Nat.mul_le_mul (by omega) ?_
          have := Nat.mul_le_mul_left C a2
          omega
      _ = 6 * C * (m + 7) * (n * L ^ 2) + 4 * (n * L) + 10 * L := by ring
      _ ≤ (6 * C * (m + 7) + 14) * (n * L ^ 2) := by
          rw [add_mul]; omega
      _ ≤ 2 ^ m * (n * L ^ 2) := Nat.mul_le_mul_right _ hm
      _ ≤ _ := Nat.le_add_right _ _

open TriangleKKMSRule TriangleKKMSInv TriangleKKMSProbe TriangleKKMSUnit TriangleKKMSLevel
  TriangleKKMSChase TriangleKKMSWork in
/-- **Pass 3 is reached in `O(n log² n)` units**: `log2 n + 1` phases remove the zombies, and
`log2 n + 1` more steps of the end game leave no room for a token outside pass 3. -/
theorem reach_pass3 : ∃ C : ℕ, ∀ (w : GraphAgentInstance) (k : ℕ) (R : PhaseRun tkRule w k),
    Start R → 2 ≤ w.n → ∃ U ≤ C * (w.n * Nat.log2 w.n ^ 2) + C, Pass3 R U := by
  obtain ⟨C, tw⟩ := token_work
  obtain ⟨C', hC'⟩ := time_fit C
  refine ⟨C', fun w k R h0 hn => ?_⟩
  obtain ⟨L, hL, hfit⟩ := hC' w.n hn
  generalize hMdef : C' * (w.n * Nat.log2 w.n ^ 2) + C' = M at *
  by_contra hno
  have hM : Pre R (M + 1) := fun V hV hp => hno ⟨V, by omega, hp⟩
  have pre : ∀ {V}, V ≤ M → Pre R V := fun h => pre_mono hM (by omega)
  generalize hT : C * (w.n * L) + C = T at *
  have tw' : ∀ V, V + T < M + 1 → ∀ g : ℕ ×ₗ ℕ, ∃ V', V ≤ V' ∧ V' ≤ V + T ∧
      ∀ h, Hd R (rest V') h → gp R (rest V') h = g → Blocked R (rest V') h := by
    intro V hV g
    obtain ⟨V', h1, h2, h3⟩ := tw w k R h0 hn V (pre (by omega)) g
    have h4 : Nat.log2 (w.n + V) ≤ L := by
      refine le_trans ?_ hL
      rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
      exact Nat.log_mono_right (by omega)
    have h5 := Nat.mul_le_mul_left C (Nat.mul_le_mul_left w.n h4)
    have h6 : V' ≤ V + T := by omega
    exact ⟨V', h1, h6, h3.resolve_left (hM V' (by omega))⟩
  generalize hK : Nat.log2 w.n + 1 = K at *
  have top : ∀ {V}, V ≤ M → ∀ i, Se R (rest V) i → (rc R (rest V) i).gl ≤ K := by
    intro V hV i hi
    have h1 := (level_le R h0 (pre hV) hi).2
    have h2 : w.n < 2 ^ K := by
      rw [← hK]; exact (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
    by_contra h3
    have h4 : 2 ^ (K + 1) ≤ 2 ^ (rc R (rest V) i).gl := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_succ] at h4
    omega
  have X : ∀ i ≤ K, Ph R i (i * (2 * T + 2 * w.n + 4)) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [Nat.zero_mul]
      refine ⟨fun a _ j hj _ => (level_le R h0 (pre (Nat.zero_le _)) hj).1, fun h hh hi => ?_⟩
      have := (level_le R h0 (pre (Nat.zero_le _)) hh.1).1
      omega
    | succ i ih =>
      intro hi
      have h1 := Nat.mul_le_mul_right (2 * T + 2 * w.n + 4) hi
      rw [Nat.succ_mul] at h1 ⊢
      exact phase_step R h0 hM tw' (ih (by omega)) (by omega)
  have hP := X K le_rfl
  generalize hV₀ : K * (2 * T + 2 * w.n + 4) = V₀ at *
  have nz : ∀ V, V₀ ≤ V → V ≤ M + 1 → ∀ a, ¬ Zo R (rest V) a := by
    refine carry (fun V _ h2 ih a ha => ih a (zombie_step R h0 (pre_mono hM h2) ha).1) ?_
    intro a ha
    obtain ⟨j, hj, hp⟩ := (rest_inv R h0 (pre (show V₀ ≤ M by omega))).host a
    have h1 := hP.1 a ha j hj hp
    have h2 := top (show V₀ ≤ M by omega) j hj
    omega
  have Y : ∀ l ≤ K, ∀ h, Hd R (rest (V₀ + l * (T + 1))) h →
      l < (rc R (rest (V₀ + l * (T + 1))) h).gl := by
    intro l
    induction l with
    | zero =>
      intro _ h hh
      exact (level_le R h0 (pre (by omega)) hh.1).1
    | succ l ih =>
      intro hl
      have h1 := Nat.mul_le_mul_right (T + 1) hl
      rw [Nat.succ_mul] at h1 ⊢
      rw [← Nat.add_assoc]
      exact level_up R h0 hM tw' (fun V' h2 h3 => nz V' (by omega) h3) (ih (by omega)) (by omega)
  obtain ⟨h, hh, -⟩ := max_token R h0 hn (pre hfit)
  have h1 := Y K le_rfl h hh
  have h2 := top hfit h hh.1
  omega

open TriangleKKMSRule TriangleKKMSInv TriangleKKMSReady TriangleKKMSFreeze in
/-- **The token-head rule meets the contract**: pass 3 is reached in time, the tree is then exact, the
last walk freezes everybody and raises the unique flag. -/
theorem treeDone_tkRule : ∃ C, TreeDoneCert tkRule parOf kidsOf doneOf C := by
  classical
  obtain ⟨C₁, H₁⟩ := reach_pass3
  obtain ⟨C₂, H₂⟩ := freeze_walk
  obtain ⟨C₃, H₃⟩ := bounded_of_frozen (9 * C₁ + 1 + C₂ * (2 * C₁ + 8) + C₂)
  refine ⟨9 * C₁ + 1 + C₂ * (2 * C₁ + 8) + C₂ + C₃, fun w k R hn h0 => ?_⟩
  have hex : ∃ U, Pass3 R U := by
    obtain ⟨U, _, h⟩ := H₁ w k R h0 hn; exact ⟨U, h⟩
  obtain ⟨U₁, hU₁, hP₁⟩ := H₁ w k R h0 hn
  have hle : Nat.find hex ≤ C₁ * (w.n * Nat.log2 w.n ^ 2) + C₁ := (Nat.find_min' hex hP₁).trans hU₁
  have hpre : Pre R (Nat.find hex) := fun V hV => Nat.find_min hex hV
  obtain ⟨i₀, hh, hp⟩ := Nat.find_spec hex
  generalize Nat.find hex = U at *
  have hr := ready_of_pass3 R h0 hn hpre hh hp
  obtain ⟨s, _, hs, hf, hsame, hd0, hd⟩ := H₂ w k R h0 hn U i₀ hr
  have hs' : s ≤ (9 * C₁ + 1 + C₂ * (2 * C₁ + 8) + C₂) * (w.n * Nat.log2 w.n ^ 2) +
      (9 * C₁ + 1 + C₂ * (2 * C₁ + 8) + C₂) := by
    have a := Nat.mul_le_mul_left (C₂ * w.n) (log2_poly hn hle)
    have b : C₂ * (w.n * Nat.log2 (w.n + U)) ≤ C₂ * (2 * C₁ + 8) * (w.n * Nat.log2 w.n ^ 2) := by
      calc _ = C₂ * w.n * Nat.log2 (w.n + U) := by ring
        _ ≤ _ := a
        _ = _ := by ring
    unfold rest at hs
    generalize w.n * Nat.log2 w.n ^ 2 = X at *
    nlinarith
  have ep : ∀ i, parOf w.D (R.lt s i) = parOf w.D (R.lt (rest U) i) := fun i => by
    have := (hsame i).2.1
    simp only [rc] at this
    simp only [parOf, this]
  have ek : ∀ i, kidsOf w.D (R.lt s i) = kidsOf w.D (R.lt (rest U) i) := fun i => by
    have := (hsame i).2.2
    simp only [rc] at this
    simp only [kidsOf, this]
  have epos : R.pos s = R.pos (rest U) := funext fun i => (hsame i).1
  refine ⟨fun t i => (H₃ w k R hn h0 s hs' hf t i).trans ?_, s, hs'.trans ?_, i₀, ?_⟩
  · have := Nat.mul_le_mul_right (w.D * Nat.log2 w.n)
      (Nat.le_add_left C₃ (9 * C₁ + 1 + C₂ * (2 * C₁ + 8) + C₂))
    omega
  · have := Nat.mul_le_mul_right (w.n * Nat.log2 w.n ^ 2)
      (Nat.le_add_right (9 * C₁ + 1 + C₂ * (2 * C₁ + 8) + C₂) C₃)
    omega
  · simp only [ep, ek, epos]
    refine ⟨hr.bij, hr.tree, hr.root, hr.kids, fun i _ => ?_, hd0, (hd i₀).mpr rfl, fun i hi => ?_⟩
    · rw [rule_frozen (hf i)]
      exact ⟨rfl, rfl⟩
    · have := (hd i).not.mpr hi
      simpa [doneOf, rc] using this

/-- Arbitrary-start dispersion with a stored spanning tree and leader detection. -/
theorem exists_treeDone :
    ∃ (rule : TRule 1) (parOf : ∀ D, TMem 1 D → Option (Fin D))
      (kidsOf : ∀ D, TMem 1 D → Finset (Fin D)) (done : ∀ D, TMem 1 D → Bool) (C : ℕ),
      TreeDoneCert rule parOf kidsOf done C :=
  ⟨TriangleKKMSRule.tkRule, TriangleKKMSRule.parOf, TriangleKKMSRule.kidsOf, TriangleKKMSRule.doneOf,
    treeDone_tkRule⟩

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleDisperseTree
