module

public import MobilityMatters.Survey.BlackHoleSearch.EmergingSyncUxsCover

@[expose] public section

/-!
# Union bound: a universal exploration sequence of polynomial length (stub of hub task 448 A2)

| source | Lean name | status |
|---|---|---|
| Aleliunas et al. 1979, via [Kaur2026Black] p. 20 | `uxs_core` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.EmergingSyncUxsUnion

open MobilityMatters.Survey.BlackHoleSearch.EmergingSyncUxsCover

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel in
/-- A configuration on `n` nodes: a simple 2-connected port graph on `Fin n` (any port bound
`D`), a start node `x`, an entry port `e` and a target node `y`.  Proof route of `uxs_core`
(Aleliunas et al. 1979, via [Kaur2026Black] p. 20): the walk of a configuration depends only on
its key `ukey` (degrees, neighbours and reverse ports at the valid ports, `x`, `e mod degree x`,
`y`), which ranges over a type of fewer than `2 ^ (4 n³)` values (`ukey_card`).  `hit_count`
bounds the offset sequences of length `2 n³ r` failing one configuration by a `2^-r` fraction;
with `r = 4 n³` the union over all keys misses some sequence (`union_exists`), whose length
`8 n⁶` is at most `(n + 1) ^ 9`. -/
structure UCfg (n : ℕ) where
  D : ℕ
  G : PortGraph (Fin n) D
  hnl : NoLoops G
  h2 : TwoConnected G
  x : Fin n
  e : ℕ
  y : Fin n

/-- The finite type of keys: degrees, neighbours and reverse ports at the ports `< n`, the start
node, the entry port modulo the degree, the target node. -/
abbrev UKey (n : ℕ) : Type :=
  (Fin n → Fin (n + 1)) × (Fin n → Fin n → Fin n) × (Fin n → Fin n → Fin (n + 1)) ×
    Fin n × Fin (n + 1) × Fin n

/-- The key of a configuration. -/
def ukey {n : ℕ} (c : UCfg n) : UKey n :=
  (fun v => ⟨c.G.degree v, Nat.lt_succ_of_le (cdeg_le c.G v)⟩,
   fun v p => if h : p.val < c.G.degree v then
      c.G.nbr v ⟨p.val, lt_of_lt_of_le h (c.G.degree_le v)⟩ else v,
   fun v p => if h : p.val < c.G.degree v then
      ⟨(c.G.rev v ⟨p.val, lt_of_lt_of_le h (c.G.degree_le v)⟩).val,
        Nat.lt_succ_of_le (le_trans (le_of_lt (c.G.rev_valid v
          ⟨p.val, lt_of_lt_of_le h (c.G.degree_le v)⟩ h)) (cdeg_le c.G _))⟩ else 0,
   c.x, ⟨c.e % c.G.degree c.x % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩, c.y)

open MobilityMatters.Graphs.AgentsRound in
/-- The step at a node with ports, as the full pair (node, entry port).  Kept (hub task 489)
next to `EmergingSyncUxsCover.cstep_fst`, which gives only the node: `cstep_agree` needs the
entry port too. -/
theorem cstep_pos' {V : Type*} {D : ℕ} (G : PortGraph V D) (x : V) (e b : ℕ)
    (hd : 0 < G.degree x) :
    cstep G (x, e) b =
      (G.nbr x ⟨(e + b) % G.degree x, lt_of_lt_of_le (Nat.mod_lt _ hd) (G.degree_le x)⟩,
        (G.rev x ⟨(e + b) % G.degree x, lt_of_lt_of_le (Nat.mod_lt _ hd) (G.degree_le x)⟩).val) :=
  dite_eq_left hd

open MobilityMatters.Graphs.AgentsRound in
/-- The step at a node without ports: the agent stays (the full pair, for `cstep_agree`). -/
theorem cstep_zero' {V : Type*} {D : ℕ} (G : PortGraph V D) (x : V) (e b : ℕ)
    (hd : ¬ 0 < G.degree x) : cstep G (x, e) b = (x, e) :=
  dite_eq_right hd

open MobilityMatters.Graphs.AgentsRound in
/-- Two port graphs with the same degrees, neighbours and reverse ports at the valid ports make
the same step from related states. -/
theorem cstep_agree {n D D' : ℕ} (G : PortGraph (Fin n) D) (G' : PortGraph (Fin n) D')
    (hdeg : ∀ v, G.degree v = G'.degree v)
    (hnb : ∀ v (p : Fin D) (q : Fin D'), p.val = q.val → p.val < G.degree v →
      G.nbr v p = G'.nbr v q)
    (hrv : ∀ v (p : Fin D) (q : Fin D'), p.val = q.val → p.val < G.degree v →
      (G.rev v p).val = (G'.rev v q).val)
    (s s' : Fin n × ℕ) (h1 : s.1 = s'.1) (h2 : s.2 % G.degree s.1 = s'.2 % G.degree s.1)
    (b : ℕ) :
    (cstep G s b).1 = (cstep G' s' b).1 ∧
      (cstep G s b).2 % G.degree (cstep G s b).1 = (cstep G' s' b).2 % G.degree (cstep G s b).1 := by
  obtain ⟨x, e⟩ := s
  obtain ⟨x', e'⟩ := s'
  dsimp only at h1 h2
  subst h1
  by_cases hd : 0 < G.degree x
  · have hd' : 0 < G'.degree x := by rw [← hdeg x]; exact hd
    have hp : (e + b) % G.degree x = (e' + b) % G'.degree x := by
      rw [← hdeg x, Nat.add_mod, h2, ← Nat.add_mod]
    rw [cstep_pos' G x e b hd, cstep_pos' G' x e' b hd']
    have hN := hnb x ⟨(e + b) % G.degree x, lt_of_lt_of_le (Nat.mod_lt _ hd) (G.degree_le x)⟩
      ⟨(e' + b) % G'.degree x, lt_of_lt_of_le (Nat.mod_lt _ hd') (G'.degree_le x)⟩ hp
      (Nat.mod_lt _ hd)
    have hR := hrv x ⟨(e + b) % G.degree x, lt_of_lt_of_le (Nat.mod_lt _ hd) (G.degree_le x)⟩
      ⟨(e' + b) % G'.degree x, lt_of_lt_of_le (Nat.mod_lt _ hd') (G'.degree_le x)⟩ hp
      (Nat.mod_lt _ hd)
    refine ⟨hN, ?_⟩
    dsimp only
    rw [hR]
  · have hd' : ¬ 0 < G'.degree x := by rw [← hdeg x]; exact hd
    rw [cstep_zero' G x e b hd, cstep_zero' G' x e' b hd']
    exact ⟨rfl, h2⟩

open MobilityMatters.Graphs.AgentsRound in
/-- The nodes visited by the walk agree for two such port graphs. -/
theorem cwalk_agree {n D D' : ℕ} (G : PortGraph (Fin n) D) (G' : PortGraph (Fin n) D')
    (hdeg : ∀ v, G.degree v = G'.degree v)
    (hnb : ∀ v (p : Fin D) (q : Fin D'), p.val = q.val → p.val < G.degree v →
      G.nbr v p = G'.nbr v q)
    (hrv : ∀ v (p : Fin D) (q : Fin D'), p.val = q.val → p.val < G.degree v →
      (G.rev v p).val = (G'.rev v q).val)
    (L : List ℕ) : ∀ (s s' : Fin n × ℕ), s.1 = s'.1 → s.2 % G.degree s.1 = s'.2 % G.degree s.1 →
      (cwalk G s L).map Prod.fst = (cwalk G' s' L).map Prod.fst := by
  induction L with
  | nil =>
    intro s s' h1 _
    simp [cwalk, h1]
  | cons β L ih =>
    intro s s' h1 h2
    obtain ⟨a1, a2⟩ := cstep_agree G G' hdeg hnb hrv s s' h1 h2 β
    have h := ih _ _ a1 a2
    simp only [cwalk, List.map_cons, h1, h]

/-- Two configurations with the same key visit the same nodes and have the same target. -/
theorem ukey_agree {n : ℕ} (c c' : UCfg n) (hk : ukey c = ukey c') (L : List ℕ) :
    (cwalk c.G (c.x, c.e) L).map Prod.fst = (cwalk c'.G (c'.x, c'.e) L).map Prod.fst ∧
      c.y = c'.y := by
  simp only [ukey, Prod.mk.injEq] at hk
  obtain ⟨hD, hN, hR, hx, he, hy⟩ := hk
  have hdeg : ∀ v, c.G.degree v = c'.G.degree v := fun v => by
    have := congrArg Fin.val (congrFun hD v)
    simpa using this
  have hnb : ∀ v (p : Fin c.D) (q : Fin c'.D), p.val = q.val → p.val < c.G.degree v →
      c.G.nbr v p = c'.G.nbr v q := by
    intro v p q hpq hp
    have hp' : p.val < c'.G.degree v := by rw [← hdeg v]; exact hp
    have hpn : p.val < n := lt_of_lt_of_le hp (cdeg_le c.G v)
    have h := congrFun (congrFun hN v) ⟨p.val, hpn⟩
    dsimp only at h
    rw [dite_eq_left hp, dite_eq_left hp'] at h
    obtain ⟨p, hpD⟩ := p
    obtain ⟨q, hqD⟩ := q
    dsimp only at hpq
    subst hpq
    exact h
  have hrv : ∀ v (p : Fin c.D) (q : Fin c'.D), p.val = q.val → p.val < c.G.degree v →
      (c.G.rev v p).val = (c'.G.rev v q).val := by
    intro v p q hpq hp
    have hp' : p.val < c'.G.degree v := by rw [← hdeg v]; exact hp
    have hpn : p.val < n := lt_of_lt_of_le hp (cdeg_le c.G v)
    have h := congrFun (congrFun hR v) ⟨p.val, hpn⟩
    dsimp only at h
    rw [dite_eq_left hp, dite_eq_left hp'] at h
    have h' := congrArg Fin.val h
    dsimp only at h'
    obtain ⟨p, hpD⟩ := p
    obtain ⟨q, hqD⟩ := q
    dsimp only at hpq
    subst hpq
    exact h'
  have hrel : c.e % c.G.degree c.x = c'.e % c.G.degree c.x := by
    have hd := cdeg_pos c.G c.hnl c.h2 c.x
    have hv := congrArg Fin.val he
    dsimp only at hv
    rw [← hx, ← hdeg c.x] at hv
    have b1 : c.e % c.G.degree c.x < n + 1 :=
      lt_of_lt_of_le (Nat.mod_lt _ hd) (Nat.le_succ_of_le (cdeg_le c.G c.x))
    have b2 : c'.e % c.G.degree c.x < n + 1 :=
      lt_of_lt_of_le (Nat.mod_lt _ hd) (Nat.le_succ_of_le (cdeg_le c.G c.x))
    rwa [Nat.mod_eq_of_lt b1, Nat.mod_eq_of_lt b2] at hv
  exact ⟨cwalk_agree c.G c'.G hdeg hnb hrv L (c.x, c.e) (c'.x, c'.e) hx hrel, hy⟩

/-- For a list `l` of states (node, entry port) and a node `y`: no state of `l` is at `y` iff `y` is
not among the nodes of `l`.  Used in `UBad_card` to pass between the two forms of "the walk misses `y`". -/
theorem fails_iff {n : ℕ} (l : List (Fin n × ℕ)) (y : Fin n) :
    (∀ s ∈ l, s.1 ≠ y) ↔ y ∉ l.map Prod.fst := by
  constructor
  · intro h hy
    obtain ⟨s, hs, hsy⟩ := List.mem_map.1 hy
    exact h s hs hsy
  · intro h s hs hsy
    exact h (List.mem_map.2 ⟨s, hs, hsy⟩)

/-- The offset sequence `f` misses the target of the configuration `c`. -/
def UFails {n : ℕ} (ℓ : ℕ) (c : UCfg n) (f : Fin ℓ → Fin (Nat.factorial n)) : Prop :=
  ∀ s ∈ cwalk c.G (c.x, c.e) (List.ofFn fun i => (f i).val), s.1 ≠ c.y

open Classical in
/-- The offset sequences that miss some configuration of key `k`. -/
noncomputable def UBad {n : ℕ} (ℓ : ℕ) (k : UKey n) : Finset (Fin ℓ → Fin (Nat.factorial n)) :=
  Finset.univ.filter fun f => ∃ c : UCfg n, ukey c = k ∧ UFails ℓ c f

/-- Membership in `UBad ℓ k`: some configuration with key `k` is missed by the offset sequence `f`.
Used in `UBad_card` and `union_exists`. -/
theorem mem_UBad {n ℓ : ℕ} (k : UKey n) (f : Fin ℓ → Fin (Nat.factorial n)) :
    f ∈ UBad ℓ k ↔ ∃ c : UCfg n, ukey c = k ∧ UFails ℓ c f := by
  unfold UBad
  simp

/-- One key: at most a `2^-r` fraction of the offset sequences of length `2 n³ r` miss it. -/
theorem UBad_card {n : ℕ} (r : ℕ) (k : UKey n) :
    (UBad (2 * n ^ 3 * r) k).card * 2 ^ r ≤ Nat.factorial n ^ (2 * n ^ 3 * r) := by
  by_cases hk : ∃ c : UCfg n, ukey c = k
  · obtain ⟨c0, hc0⟩ := hk
    have hsub : ∀ f, f ∈ UBad (2 * n ^ 3 * r) k → UFails (2 * n ^ 3 * r) c0 f := by
      intro f hf
      obtain ⟨c, hc, hfail⟩ := (mem_UBad k f).1 hf
      obtain ⟨hw, hy⟩ := ukey_agree c c0 (hc.trans hc0.symm) (List.ofFn fun i => (f i).val)
      unfold UFails at hfail ⊢
      rw [fails_iff] at hfail ⊢
      rw [← hw, ← hy]
      exact hfail
    have hle : (UBad (2 * n ^ 3 * r) k).card ≤
        Nat.card {f : Fin (2 * n ^ 3 * r) → Fin (Nat.factorial n) //
          UFails (2 * n ^ 3 * r) c0 f} := by
      rw [← Nat.card_eq_finsetCard]
      exact Nat.card_le_card_of_injective (fun f => ⟨f.1, hsub f.1 f.2⟩)
        (fun a b h => Subtype.ext (by have h' := congrArg Subtype.val h; exact h'))
    have hcnt := hit_count n c0.D c0.G c0.hnl c0.h2 c0.x c0.e c0.y r
    exact le_trans (Nat.mul_le_mul_right _ hle) hcnt
  · have h0 : UBad (2 * n ^ 3 * r) k = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro f hf
      obtain ⟨c, hc, _⟩ := (mem_UBad k f).1 hf
      exact hk ⟨c, hc⟩
    rw [h0, Finset.card_empty, zero_mul]
    exact Nat.zero_le _

/-- **Union bound.**  With fewer than `2 ^ r` keys, some offset sequence of length `2 n³ r`
visits the target of every configuration. -/
theorem union_exists (n r : ℕ) (hK : Fintype.card (UKey n) < 2 ^ r) :
    ∃ f : Fin (2 * n ^ 3 * r) → Fin (Nat.factorial n), ∀ c : UCfg n,
      ∃ s ∈ cwalk c.G (c.x, c.e) (List.ofFn fun i => (f i).val), s.1 = c.y := by
  classical
  have hM : 0 < Nat.factorial n ^ (2 * n ^ 3 * r) := by positivity
  have hΩ : Fintype.card (Fin (2 * n ^ 3 * r) → Fin (Nat.factorial n)) =
      Nat.factorial n ^ (2 * n ^ 3 * r) := by simp
  have h1 : (Finset.univ.biUnion fun k : UKey n => UBad (2 * n ^ 3 * r) k).card * 2 ^ r ≤
      Fintype.card (UKey n) * Nat.factorial n ^ (2 * n ^ 3 * r) := by
    calc (Finset.univ.biUnion fun k : UKey n => UBad (2 * n ^ 3 * r) k).card * 2 ^ r
        ≤ (∑ k : UKey n, (UBad (2 * n ^ 3 * r) k).card) * 2 ^ r :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ k : UKey n, (UBad (2 * n ^ 3 * r) k).card * 2 ^ r := by rw [Finset.sum_mul]
      _ ≤ ∑ _k : UKey n, Nat.factorial n ^ (2 * n ^ 3 * r) :=
          Finset.sum_le_sum fun k _ => UBad_card r k
      _ = Fintype.card (UKey n) * Nat.factorial n ^ (2 * n ^ 3 * r) := by simp
  have h2 : Fintype.card (UKey n) * Nat.factorial n ^ (2 * n ^ 3 * r) <
      2 ^ r * Nat.factorial n ^ (2 * n ^ 3 * r) :=
    Nat.mul_lt_mul_of_pos_right hK hM
  have h3 : 2 ^ r * (Finset.univ.biUnion fun k : UKey n => UBad (2 * n ^ 3 * r) k).card <
      2 ^ r * Nat.factorial n ^ (2 * n ^ 3 * r) := by
    rw [mul_comm]
    exact lt_of_le_of_lt h1 h2
  have h4 := Nat.lt_of_mul_lt_mul_left h3
  rw [← hΩ, ← Finset.card_univ] at h4
  obtain ⟨f, -, hf⟩ := Finset.exists_mem_notMem_of_card_lt_card h4
  refine ⟨f, fun c => ?_⟩
  by_contra hne
  push Not at hne
  apply hf
  rw [Finset.mem_biUnion]
  exact ⟨ukey c, Finset.mem_univ _, (mem_UBad (ukey c) f).2 ⟨c, rfl, hne⟩⟩

/-- Fewer than `2 ^ (4 n³)` keys for `n ≥ 3`. -/
theorem ukey_card (n : ℕ) (h3 : 3 ≤ n) : Fintype.card (UKey n) < 2 ^ (4 * n ^ 3) := by
  have hA : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have hn : n ≤ 2 ^ n := le_trans (Nat.le_succ n) hA
  have e : Fintype.card (UKey n) =
      (n + 1) ^ n * ((n ^ n) ^ n * (((n + 1) ^ n) ^ n * (n * ((n + 1) * n)))) := by
    simp [UKey]
  have hle : (n + 1) ^ n * ((n ^ n) ^ n * (((n + 1) ^ n) ^ n * (n * ((n + 1) * n)))) ≤
      (2 ^ n) ^ n * (((2 ^ n) ^ n) ^ n * (((2 ^ n) ^ n) ^ n * (2 ^ n * (2 ^ n * 2 ^ n)))) := by
    gcongr
  have heq : (2 ^ n) ^ n * (((2 ^ n) ^ n) ^ n * (((2 ^ n) ^ n) ^ n * (2 ^ n * (2 ^ n * 2 ^ n)))) =
      2 ^ (n * n + (n * n * n + (n * n * n + (n + (n + n))))) := by
    simp only [← pow_mul, ← pow_add]
  have hexp : n * n + (n * n * n + (n * n * n + (n + (n + n)))) < 4 * n ^ 3 := by
    have a1 : 3 * n ≤ n * n := Nat.mul_le_mul_right n h3
    have a2 : 3 * (n * n) ≤ n * n * n := by
      calc 3 * (n * n) ≤ n * (n * n) := Nat.mul_le_mul_right _ h3
        _ = n * n * n := by ring
    have a3 : n ^ 3 = n * n * n := by ring
    rw [a3]
    nlinarith [a1, a2, h3]
  rw [e]
  exact lt_of_le_of_lt (le_trans hle heq.le) (Nat.pow_lt_pow_right (by norm_num) hexp)

/-- For one exponent `c`, every `n` has a universal exploration sequence of length at most
`(n + 1) ^ c`. -/
theorem uxs_core : ∃ c : ℕ, ∀ n : ℕ, ∃ L : List ℕ, L.length ≤ (n + 1) ^ c ∧ CUniversal n L := by
  refine ⟨9, fun n => ?_⟩
  by_cases h3 : 3 ≤ n
  · obtain ⟨f, hf⟩ := union_exists n (4 * n ^ 3) (ukey_card n h3)
    refine ⟨List.ofFn fun i => (f i).val, ?_, ?_⟩
    · rw [List.length_ofFn]
      have h1 : n ^ 3 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ n) 3
      have h8 : 8 ≤ (n + 1) ^ 3 := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ (n + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      calc 2 * n ^ 3 * (4 * n ^ 3) = 8 * (n ^ 3 * n ^ 3) := by ring
        _ ≤ (n + 1) ^ 3 * ((n + 1) ^ 3 * (n + 1) ^ 3) := Nat.mul_le_mul h8 (Nat.mul_le_mul h1 h1)
        _ = (n + 1) ^ 9 := by ring
    · intro D G hnl h2 x e y
      exact hf ⟨D, G, hnl, h2, x, e, y⟩
  · refine ⟨[], by simp, ?_⟩
    intro D G hnl h2 x e y
    exfalso
    have := h2.1
    rw [Fintype.card_fin] at this
    exact h3 this

end MobilityMatters.Survey.BlackHoleSearch.EmergingSyncUxsUnion
