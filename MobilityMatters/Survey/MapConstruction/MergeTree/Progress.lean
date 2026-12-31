module

public import MobilityMatters.Survey.MapConstruction.MergeTree.Phase
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.WellFounded

@[expose] public section

/-!
# MERGE-TREE: no circular wait, and one defeat in every phase

Hub task 6809.  `Safe` is a proof system for the programs of the agents: every wait is for a
symbol that another agent has to write at a smaller rank (phase, then Token).

| [Das2007Map] | Lean | status |
|---|---|---|
| Lemma 5.1 (a), p.42: no circular wait | `all_stop` (with `settle`, `safe_step`) | PROVED |
| Corollary 5.1, p.44: node-count and agent-count of a territory | `Good.nodes_card`, `Good.homs_card` | PROVED |
| Lemma 5.3, p.44: if `gcd(n, k) = 1` and two agents are active, one is defeated | `Good.some_defeated` | PROVED |
| Theorem 5.1, p.44: one agent reaches the termination condition, its territory is the graph | `exists_lead`, `Lead.unique`, `Lead.own_all` | PROVED (for the territories; the executions are in `TeamMergeTree.lean`) |
| Lemma 5.5, p.44, and the Remark of p.42 (`n` known instead of `k`) | | NOT FORMALISED |
-/

namespace MobilityMatters.Survey.MapConstruction.MergeTree

variable {n k : ℕ}

/-! ## Programs that cannot wait in a circle -/

/-- A symbol on a node. -/
abbrev Fact (n : ℕ) := Fin n × Sym

/-- The rank of a wait: the phase, then the Token. -/
abbrev Rank := ℕ ×ₗ ℕ

/-- What a proof about the programs fixes in advance: the symbols that may be written, which
symbols come after which, which agent has to write which symbol before it waits at a rank above
`ρ`, and the outputs that are right. -/
structure Sys (n k : ℕ) where
  /-- the symbols that may be written -/
  Truth : Fact n → Prop
  /-- `Cause f c`: the symbol `c` is written before `f` -/
  Cause : Fact n → Fact n → Prop
  /-- `Due i ρ f`: the agent `i` writes `f` before it waits at a rank above `ρ` -/
  Due : Fin k → Rank → Fact n → Prop
  /-- the right outputs -/
  Q : Fin k → LabelledMap → Prop

/-- The boards hold only symbols that may be written, each after its causes. -/
def OKB (S : Sys n k) (B : Set (Fact n)) : Prop :=
  (∀ f ∈ B, S.Truth f) ∧ ∀ f ∈ B, ∀ c, S.Cause f c → c ∈ B

/-- **The program `P` of the agent `i` at the node `v` is safe**, when the symbols of `K` are on
the boards: it writes what it may, at most `μ` moves are left, every wait is for a symbol due
at a smaller rank, and it stops with a right output after all it had to write. -/
inductive Safe (G : MapGraph n) (S : Sys n k) (i : Fin k) :
    Prog → Fin n → Set (Fact n) → ℕ → Prop
  | stop {m v K μ} (hQ : S.Q i m) (hD : ∀ ρ f, S.Due i ρ f → f ∈ K) : Safe G S i (.stop m) v K μ
  | go {p P v K μ} (hp : p < G.deg v) (h : Safe G S i P (opp G (v, p)).1 K μ) :
      Safe G S i (.go p P) v K (μ + 1)
  | put {s P v K μ} (hT : S.Truth (v, s)) (hC : ∀ c, S.Cause (v, s) c → c ∈ K)
      (h : Safe G S i P v (insert (v, s) K) μ) : Safe G S i (.put s P) v K μ
  | test {g f P v K μ}
      (hr : ∀ (B : Set (Fact n)) (x : Finset Sym), OKB S B → K ⊆ B →
        (∀ s, s ∈ x ↔ (v, s) ∈ B) → g x ∧ f x = P)
      (h : Safe G S i P v K μ) : Safe G S i (.read g f) v K μ
  | read {g f P v K μ} (s : Sym) (ρ : Rank) (j : Fin k) (ρ' : Rank) (hρ : ρ' < ρ)
      (hj : S.Due j ρ' (v, s)) (hD : ∀ ρ'' < ρ, ∀ f, S.Due i ρ'' f → f ∈ K)
      (hr : ∀ (B : Set (Fact n)) (x : Finset Sym), OKB S B → K ⊆ B →
        (∀ s, s ∈ x ↔ (v, s) ∈ B) → (g x ↔ s ∈ x) ∧ (s ∈ x → f x = P))
      (h : Safe G S i P v (insert (v, s) K) μ) : Safe G S i (.read g f) v K μ

theorem Safe.mono {G : MapGraph n} {S : Sys n k} {i : Fin k} {P : Prog} {v : Fin n}
    {K K' : Set (Fact n)} {μ μ' : ℕ} (h : Safe G S i P v K μ) (hK : K ⊆ K') (hμ : μ ≤ μ') :
    Safe G S i P v K' μ' := by
  induction h generalizing K' μ' with
  | stop hQ hD => exact .stop hQ fun ρ f h => hK (hD ρ f h)
  | go hp _ ih =>
    obtain ⟨μ'', rfl⟩ : ∃ x, μ' = x + 1 := ⟨μ' - 1, by omega⟩
    exact .go hp (ih hK (by omega))
  | put hT hC _ ih => exact .put hT (fun c h => hK (hC c h)) (ih (Set.insert_subset_insert hK) hμ)
  | test hr _ ih => exact .test (fun B x h1 h2 => hr B x h1 (hK.trans h2)) (ih hK hμ)
  | read s ρ j ρ' hρ hj hD hr _ ih =>
    exact .read s ρ j ρ' hρ hj (fun ρ'' h f h' => hK (hD ρ'' h f h'))
      (fun B x h1 h2 => hr B x h1 (hK.trans h2)) (ih (Set.insert_subset_insert hK) hμ)

/-- The symbols on the boards. -/
def bset (a : ACfg n k) : Set (Fact n) := {f | f.2 ∈ (a.bd f.1).2}

section steps

variable (G : MapGraph n) (st : List Item → Prog) (a : ACfg n k) (i : Fin k)

theorem astep_ne {j : Fin k} (h : j ≠ i) : (astep G st a i).st j = a.st j ∧
    (astep G st a i).loc j = a.loc j ∧ (astep G st a i).ent j = a.ent j ∧
      (astep G st a i).mv j = a.mv j := by
  simp [astep, h]

theorem astep_go {L : List Item} {p : ℕ} {P : Prog} (h : a.st i = .run L (.go p P))
    (hp : p < G.deg (a.loc i)) : (astep G st a i).st i = .run L P ∧
      (astep G st a i).loc i = (opp G (a.loc i, p)).1 ∧ (astep G st a i).bd = a.bd ∧
      (astep G st a i).mv i = a.mv i + 1 := by
  have h1 := port_opp G (d := (a.loc i, p)) hp
  simp only at h1
  simp [astep, h, mact, dest, h1]

theorem astep_put {L : List Item} {s : Sym} {P : Prog} (h : a.st i = .run L (.put s P)) :
    (astep G st a i).st i = .run L P ∧ (astep G st a i).loc i = a.loc i ∧
      (∀ v, ((astep G st a i).bd v).1 = (a.bd v).1) ∧
      bset (astep G st a i) = insert (a.loc i, s) (bset a) ∧
      (astep G st a i).mv i = a.mv i := by
  classical
  refine ⟨by simp [astep, h, mact], by simp [astep, h, mact, dest], fun v => ?_, ?_,
    by simp [astep, h, mact, dest]⟩
  · by_cases hv : v = a.loc i
    · subst hv; simp [astep, h, mact]
    · simp [astep, hv]
  · ext ⟨v, s'⟩
    by_cases hv : v = a.loc i
    · subst hv; simp [astep, h, mact, bset]
    · simp [astep, hv, bset]

theorem astep_read {L : List Item} {g : Finset Sym → Prop} {f : Finset Sym → Prog}
    (h : a.st i = .run L (.read g f)) :
    (g (a.bd (a.loc i)).2 → (astep G st a i).st i = .run L (f (a.bd (a.loc i)).2)) ∧
    (¬ g (a.bd (a.loc i)).2 → (astep G st a i).st i = .run L (.read g f)) ∧
      (astep G st a i).loc i = a.loc i ∧ (astep G st a i).bd = a.bd ∧
      (astep G st a i).mv i = a.mv i := by
  by_cases hg : g (a.bd (a.loc i)).2 <;> simp [astep, h, mact, dest, hg]

/-- **One step of a safe program** keeps it safe. -/
theorem safe_step {S : Sys n k} {L : List Item} {P : Prog} {K : Set (Fact n)} {μ : ℕ}
    (h : a.st i = .run L P) (hs : Safe G S i P (a.loc i) K μ) (hK : K ⊆ bset a)
    (hB : OKB S (bset a)) :
    (∃ P' K' μ', (astep G st a i).st i = .run L P' ∧
      Safe G S i P' ((astep G st a i).loc i) K' μ' ∧ K' ⊆ bset (astep G st a i) ∧
      (astep G st a i).mv i + μ' ≤ a.mv i + μ) ∧ OKB S (bset (astep G st a i)) ∧
      bset a ⊆ bset (astep G st a i) ∧ ∀ v, ((astep G st a i).bd v).1 = (a.bd v).1 := by
  have same : (astep G st a i).bd = a.bd → bset (astep G st a i) = bset a := by
    intro h; simp [bset, h]
  have hx : ∀ s, s ∈ (a.bd (a.loc i)).2 ↔ (a.loc i, s) ∈ bset a := fun s => Iff.rfl
  cases hs with
  | stop hQ hD =>
    rw [astep_stop G st a i h]
    exact ⟨⟨_, K, μ, h, .stop hQ hD, hK, le_rfl⟩, hB, subset_rfl, fun _ => rfl⟩
  | go hp h' =>
    obtain ⟨h1, h2, h3, h4⟩ := astep_go G st a i h hp
    rw [same h3, h3]
    exact ⟨⟨_, K, _, h1, h2 ▸ h', hK, by omega⟩, hB, subset_rfl, fun _ => rfl⟩
  | put hT hC h' =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := astep_put G st a i h
    rw [h4]
    refine ⟨⟨_, _, μ, h1, by rw [h2]; exact h', Set.insert_subset_insert hK, by omega⟩, ⟨?_, ?_⟩,
      Set.subset_insert _ _, h3⟩
    · rintro f (rfl | hf)
      · exact hT
      · exact hB.1 f hf
    · rintro f (rfl | hf) c hc
      · exact Or.inr (hK (hC c hc))
      · exact Or.inr (hB.2 f hf c hc)
  | test hr h' =>
    obtain ⟨h1, -, h2, h3, h4⟩ := astep_read G st a i h
    obtain ⟨h5, h6⟩ := hr _ _ hB hK hx
    rw [same h3, h3]
    exact ⟨⟨_, K, _, h6 ▸ h1 h5, h2 ▸ h', hK, by omega⟩, hB, subset_rfl, fun _ => rfl⟩
  | read s ρ j ρ' hρ hj hD hr h' =>
    obtain ⟨h1, h1', h2, h3, h4⟩ := astep_read G st a i h
    obtain ⟨h5, h6⟩ := hr _ _ hB hK hx
    rw [same h3, h3]
    by_cases hg : s ∈ (a.bd (a.loc i)).2
    · refine ⟨⟨_, _, μ, h6 hg ▸ h1 (h5.2 hg), by rw [h2]; exact h', ?_, by omega⟩, hB, subset_rfl, fun _ => rfl⟩
      exact Set.insert_subset hg hK
    · exact ⟨⟨_, K, μ, h1' (fun h => hg (h5.1 h)),
        by rw [h2]; exact .read s ρ j ρ' hρ hj hD hr h', hK, by omega⟩, hB, subset_rfl, fun _ => rfl⟩

end steps

/-! ## No circular wait -/

section settle

variable {G : MapGraph n} {home : Fin k → Fin n} {st : List Item → Prog} {σ : ℕ → Fin k}

/-- The next event of the agent `i` finds it as it is now. -/
theorem next_act (hσ : Fair σ) (i : Fin k) (t : ℕ) : ∃ t', t ≤ t' ∧
    arun G home st σ (t' + 1) = astep G st (arun G home st σ t') i ∧
    (arun G home st σ t').st i = (arun G home st σ t).st i ∧
    (arun G home st σ t').loc i = (arun G home st σ t).loc i ∧
    (arun G home st σ t').ent i = (arun G home st σ t).ent i ∧
    (arun G home st σ t').mv i = (arun G home st σ t).mv i := by
  classical
  have h := afair G home st hσ i t
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec h
  have key : ∀ s, t ≤ s → s ≤ Nat.find h →
      (arun G home st σ s).st i = (arun G home st σ t).st i ∧
      (arun G home st σ s).loc i = (arun G home st σ t).loc i ∧
      (arun G home st σ s).ent i = (arun G home st σ t).ent i ∧
      (arun G home st σ s).mv i = (arun G home st σ t).mv i := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => intro _; exact ⟨rfl, rfl, rfl, rfl⟩
    | succ s hs ih =>
      intro hs'
      have h4 := ih (by omega)
      have h5 := Nat.find_min h (m := s) (by omega)
      rw [arun, anext]
      split_ifs with hc
      · exact h4
      · have hne : i ≠ σ s := by
          intro he
          exact h5 ⟨hs, he.symm, by rw [he]; simpa using hc⟩
        obtain ⟨e1, e2, e3, e4⟩ := astep_ne G st (arun G home st σ s) (σ s) hne
        exact ⟨e1.trans h4.1, e2.trans h4.2.1, e3.trans h4.2.2.1, e4.trans h4.2.2.2⟩
  refine ⟨Nat.find h, h1, ?_, key _ h1 le_rfl⟩
  rw [arun, anext, h2, h3]
  simp

/-- The agent `i` has come to rest: it has stopped with a right output, or it waits for ever
for a symbol due at a smaller rank. -/
def Settled (G : MapGraph n) (home : Fin k → Fin n) (st : List Item → Prog) (σ : ℕ → Fin k)
    (S : Sys n k) (i : Fin k) : Prop :=
  ∃ t K, K ⊆ bset (arun G home st σ t) ∧
    ((∃ L m, S.Q i m ∧ (∀ ρ f, S.Due i ρ f → f ∈ K) ∧
        ∀ s, t ≤ s → (arun G home st σ s).st i = .run L (.stop m)) ∨
      ∃ ρ f j ρ', ρ' < ρ ∧ S.Due j ρ' f ∧ (∀ ρ'' < ρ, ∀ f, S.Due i ρ'' f → f ∈ K) ∧
        ∀ s, t ≤ s → f ∉ bset (arun G home st σ s))

theorem settle (hσ : Fair σ) {S : Sys n k} (hB : ∀ t, OKB S (bset (arun G home st σ t)))
    (hmono : ∀ t t', t ≤ t' → bset (arun G home st σ t) ⊆ bset (arun G home st σ t')) (i : Fin k)
    {L : List Item} {P : Prog} {v : Fin n} {K : Set (Fact n)} {μ : ℕ} (hs : Safe G S i P v K μ) :
    ∀ t, (arun G home st σ t).st i = .run L P → (arun G home st σ t).loc i = v →
      K ⊆ bset (arun G home st σ t) → Settled G home st σ S i := by
  induction hs with
  | @stop m v K μ hQ hD =>
    intro t h1 h2 h3
    refine ⟨t, K, h3, Or.inl ⟨L, m, hQ, hD, fun s hs => ?_⟩⟩
    induction s, hs using Nat.le_induction with
    | base => exact h1
    | succ s hs ih =>
      rw [arun, anext]
      split_ifs
      · exact ih
      · by_cases hi : i = σ s
        · rw [← hi, astep_stop G st _ i ih, ih]
        · rw [(astep_ne G st _ _ hi).1, ih]
  | go hp _ ih =>
    intro t h1 h2 h3
    obtain ⟨t', h4, h5, h6, h7, -⟩ := next_act (G := G) (home := home) (st := st) hσ i t
    rw [h1] at h6; rw [h2] at h7
    obtain ⟨e1, e2, e3, -⟩ := astep_go G st _ i h6 (h7 ▸ hp)
    exact ih (t' + 1) (by rw [h5, e1]) (by rw [h5, e2, h7])
      (h3.trans (hmono _ _ (by omega)))
  | put hT hC _ ih =>
    intro t h1 h2 h3
    obtain ⟨t', h4, h5, h6, h7, -⟩ := next_act (G := G) (home := home) (st := st) hσ i t
    rw [h1] at h6; rw [h2] at h7
    obtain ⟨e1, e2, -, e3, -⟩ := astep_put G st _ i h6
    refine ih (t' + 1) (by rw [h5, e1]) (by rw [h5, e2, h7]) ?_
    rw [h5, e3, h7]
    exact Set.insert_subset_insert (h3.trans (hmono _ _ h4))
  | test hr _ ih =>
    intro t h1 h2 h3
    obtain ⟨t', h4, h5, h6, h7, -⟩ := next_act (G := G) (home := home) (st := st) hσ i t
    rw [h1] at h6; rw [h2] at h7
    obtain ⟨e1, -, e2, e3, -⟩ := astep_read G st _ i h6
    have h3' := h3.trans (hmono _ _ h4)
    obtain ⟨h8, h9⟩ := hr _ ((arun G home st σ t').bd ((arun G home st σ t').loc i)).2
      (hB t') h3'
      (by intro s; rw [h7]; exact Iff.rfl)
    exact ih (t' + 1) (by rw [h5, e1 h8, h9]) (by rw [h5, e2, h7]) (h3.trans (hmono _ _ (by omega)))
  | @read g f P v K μ s ρ j ρ' hρ hj hD hr _ ih =>
    intro t h1 h2 h3
    by_cases hex : ∃ t', t ≤ t' ∧ (v, s) ∈ bset (arun G home st σ t')
    · classical
      obtain ⟨g1, g2⟩ := Nat.find_spec hex
      have key : ∀ s', t ≤ s' → s' ≤ Nat.find hex →
          (arun G home st σ s').st i = .run L (.read g f) ∧ (arun G home st σ s').loc i = v := by
        intro s' hs'
        induction s', hs' using Nat.le_induction with
        | base => intro _; exact ⟨h1, h2⟩
        | succ s' hs' ih' =>
          intro hs''
          obtain ⟨k1, k2⟩ := ih' (by omega)
          have k3 := Nat.find_min hex (m := s') (by omega)
          rw [arun, anext]
          split_ifs
          · exact ⟨k1, k2⟩
          · by_cases hi : i = σ s'
            · rw [← hi]
              obtain ⟨-, e1, e2, -⟩ := astep_read G st _ i k1
              refine ⟨e1 ?_, by rw [e2, k2]⟩
              intro hg
              have := (hr _ ((arun G home st σ s').bd ((arun G home st σ s').loc i)).2 (hB s')
                (h3.trans (hmono _ _ hs'))
                (by intro s; rw [k2]; exact Iff.rfl)).1.1 hg
              rw [k2] at this
              exact k3 ⟨hs', this⟩
            · obtain ⟨e1, e2, -⟩ := astep_ne G st (arun G home st σ s') (σ s') hi
              exact ⟨e1.trans k1, e2.trans k2⟩
      obtain ⟨k1, k2⟩ := key _ g1 le_rfl
      obtain ⟨t', h4, h5, h6, h7, -⟩ :=
        next_act (G := G) (home := home) (st := st) hσ i (Nat.find hex)
      rw [k1] at h6; rw [k2] at h7
      obtain ⟨e1, -, e2, e3, -⟩ := astep_read G st _ i h6
      have h3' := h3.trans (hmono _ _ (g1.trans h4))
      have h10 : (v, s) ∈ bset (arun G home st σ t') := hmono _ _ h4 g2
      obtain ⟨h8, h9⟩ := hr _ ((arun G home st σ t').bd ((arun G home st σ t').loc i)).2
        (hB t') h3'
        (by intro s; rw [h7]; exact Iff.rfl)
      have h11 : s ∈ ((arun G home st σ t').bd ((arun G home st σ t').loc i)).2 := by
        rw [h7]; exact h10
      refine ih (t' + 1) (by rw [h5, e1 (h8.2 h11), h9 h11]) (by rw [h5, e2, h7]) ?_
      exact (Set.insert_subset h10 h3').trans (hmono _ _ (by omega))
    · exact ⟨t, K, h3, Or.inr ⟨ρ, (v, s), j, ρ', hρ, hj, hD, fun s' hs' h => hex ⟨s', hs', h⟩⟩⟩

/-- **No circular wait** ([Das2007Map] Lemma 5.1): if every agent settles, every agent has
stopped, with a right output. -/
theorem all_stop {S : Sys n k}
    (hmono : ∀ t t', t ≤ t' → bset (arun G home st σ t) ⊆ bset (arun G home st σ t'))
    (h : ∀ i, Settled G home st σ S i) : ∃ T, ∃ m : Fin k → LabelledMap, ∀ i, S.Q i (m i) ∧
      ∀ t, T ≤ t → ∃ L, (arun G home st σ t).st i = .run L (.stop (m i)) := by
  have none_waits : ∀ ρ : Rank, ∀ i t K, K ⊆ bset (arun G home st σ t) → ∀ f j ρ', ρ' < ρ →
      S.Due j ρ' f → (∀ ρ'' < ρ, ∀ f, S.Due i ρ'' f → f ∈ K) →
      (∀ s, t ≤ s → f ∉ bset (arun G home st σ s)) → False := by
    intro ρ
    induction ρ using WellFoundedLT.induction with
    | _ ρ ih =>
      intro i t K hK f j ρ' hρ hj hD hf
      have bad : ∀ t' K', K' ⊆ bset (arun G home st σ t') → f ∉ K' := fun t' K' h1 h2 =>
        hf (max t t') (le_max_left _ _) (hmono _ _ (le_max_right _ _) (h1 h2))
      obtain ⟨t', K', h1, ⟨L, m, -, h2, -⟩ | ⟨ρj, f', j', ρ'', h2, h3, h4, h5⟩⟩ := h j
      · exact bad t' K' h1 (h2 _ _ hj)
      · by_cases hlt : ρ' < ρj
        · exact bad t' K' h1 (h4 _ hlt _ hj)
        · exact ih ρj (lt_of_le_of_lt (not_lt.1 hlt) hρ) j t' K' h1 f' j' ρ'' h2 h3 h4 h5
  have : ∀ i, ∃ t m, S.Q i m ∧ ∀ s, t ≤ s →
      ∃ L, (arun G home st σ s).st i = .run L (.stop m) := by
    intro i
    obtain ⟨t, K, h1, ⟨L, m, h2, -, h3⟩ | ⟨ρ, f, j, ρ', h2, h3, h4, h5⟩⟩ := h i
    · exact ⟨t, m, h2, fun s hs => ⟨L, h3 s hs⟩⟩
    · exact (none_waits ρ i t K h1 f j ρ' h2 h3 h4 h5).elim
  choose t m hQ ht using this
  exact ⟨Finset.univ.sup t, m, fun i => ⟨hQ i, fun s hs =>
    ht i s ((Finset.le_sup (Finset.mem_univ i)).trans hs)⟩⟩

end settle

/-! ## One defeat in every phase -/

section defeat

variable {G : MapGraph n} {home : Fin k → Fin n} {F : Forest n k}

theorem Good.nodes_card (hF : Good G home F) {i : Fin k} (hi : Act home F i) :
    (nodesOf (F.L i)).length = (Finset.univ.filter fun v => F.own v = i).card := by
  classical
  rw [← List.toFinset_card_of_nodup (nodup_nodesOf (hF.nodup i hi))]
  congr 1
  ext v
  simp [mem_nodesOf, hF.mem i hi, VK, src, -List.mem_map]

theorem Good.homs_card (hF : Good G home F) {i : Fin k} (hi : Act home F i) :
    (homsOf (F.L i)).length = (Finset.univ.filter fun j => F.own (home j) = i).card := by
  classical
  rw [← List.toFinset_card_of_nodup (nodup_homsOf (hF.nodup i hi))]
  congr 1
  ext v
  simp [mem_homsOf, hF.mem i hi, VK, src, -List.mem_map]

theorem Good.homs_le (hF : Good G home F) {i : Fin k} (hi : Act home F i) :
    (homsOf (F.L i)).length ≤ k := by
  rw [hF.homs_card hi]
  exact (Finset.card_filter_le _ _).trans (by simp)

open Classical in
/-- The active agents. -/
noncomputable def actives (home : Fin k → Fin n) (F : Forest n k) : Finset (Fin k) :=
  Finset.univ.filter (Act home F)

theorem mem_actives {i : Fin k} : i ∈ actives home F ↔ Act home F i := by simp [actives]

theorem Good.small_defeated (hF : Good G home F) {d : Fin n × ℕ} (hd : d.2 < G.deg d.1)
    (h : T F (F.own d.1) < T F (F.own (opp G d).1)) : spl G F (F.own d.1) ≠ none := by
  intro hn
  have hi := hF.own_act d.1
  obtain ⟨⟨f, κ⟩, hx, hκ⟩ := List.mem_map.1 ((hF.mem _ hi (.dart d)).2 ⟨hd, rfl⟩)
  simp only at hκ
  subst hκ
  cases f with
  | true => rw [hF.tree_in hi hx] at h; exact lt_irrefl _ h
  | false => exact splitFirst_none.1 hn _ hx h

/-- **[Das2007Map] Lemma 5.3**: if `gcd(n, k) = 1` and two agents are active, some active agent
is defeated in the phase. -/
theorem Good.some_defeated (hF : Good G home F) (hg : Nat.gcd n k = 1)
    (h2 : 2 ≤ (actives home F).card) : ∃ i, Act home F i ∧ spl G F i ≠ none := by
  classical
  by_contra hno
  push Not at hno
  have hedge : ∀ u v, (∃ p q, G.port u p = some (v, q)) → T F (F.own u) = T F (F.own v) := by
    rintro u v ⟨p, q, h⟩
    have hd : p < G.deg u := (G.exists_port _ _).1 (by rw [h]; rfl)
    have ho : opp G (u, p) = (v, q) := opp_of_port G h
    have hv := opp_valid G (d := (u, p)) hd
    have hoo := opp_opp G (d := (u, p)) hd
    rw [ho] at hv hoo
    refine le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_)
    · exact hF.small_defeated (d := (v, q)) hv (by rw [hoo]; exact hlt) (hno _ (hF.own_act _))
    · exact hF.small_defeated (d := (u, p)) hd (by rw [ho]; exact hlt) (hno _ (hF.own_act _))
  have hall : ∀ u v, T F (F.own u) = T F (F.own v) := by
    intro u v
    induction G.connected u v with
    | refl => rfl
    | tail _ h ih => exact ih.trans (hedge _ _ h)
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.1 (by omega : 0 < (actives home F).card)
  rw [mem_actives] at hi₀
  have hT : ∀ i ∈ actives home F, (nodesOf (F.L i)).length = (nodesOf (F.L i₀)).length ∧
      (homsOf (F.L i)).length = (homsOf (F.L i₀)).length := by
    intro i hi
    rw [mem_actives] at hi
    have h1 : T F i = T F i₀ := by
      have := hall (home i) (home i₀)
      rwa [show F.own (home i) = i from hi, show F.own (home i₀) = i₀ from hi₀] at this
    have h3 := hF.homs_le hi
    have h4 := hF.homs_le hi₀
    unfold T at h1
    have h5 := congrArg (· / (k + 1)) h1
    have h6 := congrArg (· % (k + 1)) h1
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Nat.lt_succ_of_le h3),
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le h4)] at h6
    rw [h6] at h1
    exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) (Nat.add_right_cancel h1), h6⟩
  have hn : n = (actives home F).card * (nodesOf (F.L i₀)).length := by
    have := Finset.card_eq_sum_card_fiberwise (f := F.own) (s := Finset.univ)
      (t := actives home F) (fun v _ => mem_actives.2 (hF.own_act v))
    rw [Finset.card_univ, Fintype.card_fin, Finset.sum_congr rfl (fun i hi => by
      rw [← hF.nodes_card (mem_actives.1 hi), (hT i hi).1]), Finset.sum_const, smul_eq_mul] at this
    exact this
  have hk : k = (actives home F).card * (homsOf (F.L i₀)).length := by
    have := Finset.card_eq_sum_card_fiberwise (f := fun j => F.own (home j)) (s := Finset.univ)
      (t := actives home F) (fun v _ => mem_actives.2 (hF.own_act (home v)))
    rw [Finset.card_univ, Fintype.card_fin, Finset.sum_congr rfl (fun i hi => by
      rw [← hF.homs_card (mem_actives.1 hi), (hT i hi).2]), Finset.sum_const, smul_eq_mul] at this
    exact this
  have := Nat.dvd_gcd (Dvd.intro _ hn.symm) (Dvd.intro _ hk.symm)
  rw [hg] at this
  have := Nat.le_of_dvd Nat.one_pos this
  omega

/-- The territories at the start of phase `r + 1` of the paper. -/
noncomputable def seq (G : MapGraph n) (F : Forest n k) : ℕ → Forest n k
  | 0 => F
  | r + 1 => next G (seq G F r)

theorem good_seq (hF : Good G home F) : ∀ r, Good G home (seq G F r)
  | 0 => hF
  | r + 1 => good_next (good_seq hF r)

/-- The agent has collected all the agents: the termination condition. -/
def Lead (home : Fin k → Fin n) (F : Forest n k) (i : Fin k) : Prop :=
  Act home F i ∧ (homsOf (F.L i)).length = k

theorem Lead.own_home (hF : Good G home F) {i : Fin k} (h : Lead home F i) (j : Fin k) :
    F.own (home j) = i := by
  classical
  have h1 := hF.homs_card h.1
  rw [h.2] at h1
  have h2 : (Finset.univ.filter fun j => F.own (home j) = i) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [← h1, Fintype.card_fin])
  have := Finset.mem_univ j
  rw [← h2] at this
  exact (Finset.mem_filter.1 this).2

/-- The leader is the only active agent and owns every node. -/
theorem Lead.own_all (hF : Good G home F) {i : Fin k} (h : Lead home F i) (v : Fin n) :
    F.own v = i := by
  rw [← show F.own (home (F.own v)) = F.own v from hF.own_act v]
  exact h.own_home hF _

theorem Lead.unique (hF : Good G home F) {i j : Fin k} (h : Lead home F i) (hj : Act home F j) :
    j = i := by rw [← show F.own (home j) = j from hj]; exact h.own_home hF j

theorem actives_lt (hF : Good G home F) (hg : Nat.gcd n k = 1)
    (h2 : 2 ≤ (actives home F).card) :
    (actives home (next G F)).card < (actives home F).card := by
  classical
  obtain ⟨i, h1, h3⟩ := hF.some_defeated hg h2
  refine Finset.card_lt_card ⟨fun j hj => ?_, fun h => ?_⟩
  · exact mem_actives.2 ((act_next hF j).1 (mem_actives.1 hj)).1
  · exact h3 ((act_next hF i).1 (mem_actives.1 (h (mem_actives.2 h1)))).2

/-- **[Das2007Map] Theorem 5.1**: if `gcd(n, k) = 1`, an agent has reached the termination
condition after at most `k - 1` phases (`Lead.unique`: exactly one, and its list covers the
graph, `Lead.own_all`). -/
theorem exists_lead (hF : Good G home F) (hk : 0 < k) (hg : Nat.gcd n k = 1) :
    ∃ i, Lead home (seq G F (k - 1)) i := by
  classical
  have hcard : ∀ r, (actives home (seq G F r)).card ≤ 1 ∨
      (actives home (seq G F r)).card + r ≤ k := by
    intro r
    induction r with
    | zero => exact Or.inr (by simpa using Finset.card_le_univ (actives home (seq G F 0)))
    | succ r ih =>
      by_cases h2 : 2 ≤ (actives home (seq G F r)).card
      · have := actives_lt (good_seq hF r) hg h2
        change (actives home (next G (seq G F r))).card ≤ 1 ∨
          (actives home (next G (seq G F r))).card + (r + 1) ≤ k
        omega
      · left
        refine (Finset.card_le_card (t := actives home (seq G F r)) fun j hj => ?_).trans
          (by omega)
        exact mem_actives.2 ((act_next (good_seq hF r) j).1 (mem_actives.1 hj)).1
  have h1 : (actives home (seq G F (k - 1))).card ≤ 1 := by
    rcases hcard (k - 1) with h | h <;> omega
  have hG := good_seq hF (k - 1)
  refine ⟨_, hG.own_act (home ⟨0, hk⟩), ?_⟩
  rw [hG.homs_card (hG.own_act _), Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_fin]
  intro j _
  exact Finset.card_le_one.1 h1 _ (mem_actives.2 (hG.own_act _)) _ (mem_actives.2 (hG.own_act _))

end defeat

end MobilityMatters.Survey.MapConstruction.MergeTree
