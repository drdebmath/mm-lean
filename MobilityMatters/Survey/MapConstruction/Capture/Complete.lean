module

public import MobilityMatters.Survey.MapConstruction.Capture.Progress
public import MobilityMatters.Survey.MapConstruction.MergeTree.Moves

@[expose] public section

/-!
# Explore-and-Capture: the leader and COMPLETE-MAP

Hub task 6810.  The leader runs COMPLETE-MAP of MERGE-TREE (hub task 6809), here on a territory that
is the whole graph (`solo`), while slower agents may still be in earlier phases.

| [Das2007Map] | Lean | status |
|---|---|---|
| p.45, `n_i = n`: the territory of a leader is the whole graph | `Expl.all_in`, `solo_good` | PROVED |
| proof of Theorem 6.1, p.47: there is at most one leader | `lead_unique` | PROVED |
| p.46, COMPLETE-MAP by the leader, while the passive agents wait | `PostInv`, `post_step`, `inv_step` | PROVED |
| p.46, a passive agent receives the map at its homebase | `passive_home` | PROVED |
-/

namespace MobilityMatters.Survey.MapConstruction.Capture

open MergeTree

variable {n k : ℕ} {G : MapGraph n} {home : Fin k → Fin n}

/-! ## A territory that is the whole graph -/

theorem Expl.all_in {h : Fin n} {g : List (GItem n k)} (hx : Expl G home h g)
    (hn : (nodesOf g).length = n) (v : Fin n) : Key.node v ∈ keys g := by
  have h1 : (nodesOf g).toFinset = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [List.toFinset_card_of_nodup (nodup_nodesOf hx.reg.nodup), hn, Fintype.card_fin])
  exact mem_nodesOf.1 (List.mem_toFinset.1 (h1 ▸ Finset.mem_univ v))

/-- The agent `l` owns the whole graph, with the list `g`. -/
def solo (l : Fin k) (g : List (GItem n k)) : Forest n k := ⟨fun _ => l, fun _ => g⟩

theorem solo_good {l : Fin k} {g : List (GItem n k)} (hx : Expl G home (home l) g)
    (hn : (nodesOf g).length = n) : Good G home (solo l g) ∧ Lead home (solo l g) l ∧
      lastPhase G home (solo l g) = 0 ∧ lastF G home (solo l g) = solo l g := by
  classical
  have hi : ∀ {i}, Act home (solo (n := n) l g) i → i = l := fun h => Eq.symm h
  have hF : Good G home (solo l g) := by
    refine ⟨fun v => rfl, fun i h => ?_, fun i h => hx.reg.nodup, fun i h κ => ?_⟩
    · rw [hi h]; exact hx.reg.tour
    · refine ⟨fun hκ => ⟨?_, (hi h).symm⟩, fun hκ => ?_⟩
      · obtain ⟨x, h1, rfl⟩ := List.mem_map.1 hκ
        exact (hx.reg.src_in h1).2
      · cases κ with
        | node v => exact hx.all_in hn v
        | hom j => exact (hx.reg.hom j).2 (hx.all_in hn _)
        | dart d => exact hx.full d hκ.1 (hx.all_in hn _)
  have hl : Lead home (solo l g) l := by
    refine ⟨rfl, ?_⟩
    rw [hF.homs_card (i := l) rfl]
    simp [solo]
  have h0 : lastPhase G home (solo l g) = 0 := by
    unfold lastPhase
    exact (Nat.find_eq_zero _).2 (Or.inr ⟨l, hl⟩)
  exact ⟨hF, hl, h0, by unfold lastF; rw [h0]; rfl⟩

/-- **At most one leader** ([Das2007Map] proof of Theorem 6.1). -/
theorem lead_unique {a : ACfg n k} (h : Inv G home a) {i l : Fin k}
    (hi : Expl G home (home i) (a.gh i (a.ph i))) (hin : (nodesOf (a.gh i (a.ph i))).length = n)
    (hl : Expl G home (home l) (a.gh l (a.ph l))) (hln : (nodesOf (a.gh l (a.ph l))).length = n) :
    i = l := by
  have key : ∀ {i l : Fin k}, Expl G home (home i) (a.gh i (a.ph i)) →
      (nodesOf (a.gh i (a.ph i))).length = n → Expl G home (home l) (a.gh l (a.ph l)) →
      a.ph i ≤ a.ph l → i = l := by
    intro i l hi hin hl hle
    refine h.glob.disj (a.ph i) (home l) i l (hi.all_in hin _) ?_
    rcases hle.eq_or_lt with h1 | h1
    · rw [h1]; exact hl.reg.base
    · exact ((h.own l).past _ (h.own i).one h1).1.mid.expl.reg.base
  rcases le_total (a.ph i) (a.ph l) with h1 | h1
  · exact key hi hin hl h1
  · exact (key hl hln hi h1).symm

/-! ## The programs after the phases -/

/-- The symbols of COMPLETE-MAP on the boards. -/
def bf (a : ACfg n k) : Set (Fact n) := {f | f.2 ∈ (a.bd f.1).fin}

/-- A passive agent at its homebase is safe: it waits for the map of the leader `l`. -/
theorem passive_home {l : Fin k} {g : List (GItem n k)} (hx : Expl G home (home l) g)
    (hn : (nodesOf g).length = n) {j : Fin k} (hj : j ≠ l) (K : Set (Fact n)) (μ : ℕ) :
    Safe G (sys G home (solo l g)) j (passive []) (home j) K μ := by
  obtain ⟨hF, hl, h0, hF'⟩ := solo_good hx hn
  have hD : ∀ ρ f, Duty G home (solo l g) j ρ f → False := by
    intro ρ f hf
    cases hf with
    | tok hr _ => rw [h0] at hr; omega
    | df hr _ _ => rw [h0] at hr; omega
    | mail hr _ _ => rw [h0] at hr; omega
    | lab _ hv => rw [hF'] at hv; exact hj hv.symm
    | fin hv => rw [hF'] at hv; exact hj hv.symm
  have hF2 : Good G home (lastF G home (solo l g)) := by rw [hF']; exact hF
  have hl2 : Lead home (lastF G home (solo l g)) l := by rw [hF']; exact hl
  refine readFin_safe (fun ρ f h => (hD ρ f h).elim) fun K' _ => ?_
  rw [finVal_eq hF2 hl2]
  refine readLab_safe ⟨l, hl2⟩ (fun ρ f h => (hD ρ f h).elim) fun K'' _ => ?_
  exact .stop ⟨fun _ => map_ok hF2 hl2 (home j), fun h => absurd ⟨l, hl2⟩ h⟩
    (fun ρ f h => (hD ρ f h).elim)

/-- **The leader is `l`**: the boards hold what COMPLETE-MAP may write, and every agent that has
left the phases is safe. -/
structure PY (G : MapGraph n) (home : Fin k → Fin n) (a : ACfg n k) (l : Fin k) : Prop where
  st : ∃ P, a.st l = .post P
  expl : Expl G home (home l) (a.gh l (a.ph l))
  all : (nodesOf (a.gh l (a.ph l))).length = n
  okb : OKB (sys G home (solo l (a.gh l (a.ph l)))) (bf a)
  safe : ∀ j P, a.st j = .post P → ∃ K μ, K ⊆ bf a ∧
    Safe G (sys G home (solo l (a.gh l (a.ph l)))) j P (a.loc j) K μ ∧
    a.mv j + μ ≤ 7 * bud a j (a.ph j + 1)

/-- **There is no leader yet**: the passive agents wait at their homebases. -/
structure PN (home : Fin k → Fin n) (a : ACfg n k) : Prop where
  empty : bf a = ∅
  pas : ∀ j P, a.st j = .post P → P = passive [] ∧ a.loc j = home j ∧
    (nodesOf (a.gh j (a.ph j))).length ≠ n ∧ a.mv j ≤ 7 * bud a j (a.ph j + 1)

/-- The invariant of the agents that have left the phases. -/
def PostInv (G : MapGraph n) (home : Fin k → Fin n) (a : ACfg n k) : Prop :=
  PN home a ∨ ∃ l, PY G home a l

/-- An event before COMPLETE-MAP keeps `PostInv`. -/
theorem StepOK.keep {a : ACfg n k} {i : Fin k} {K : ℕ} (hp : PostInv G home a)
    (hn : ∀ P, a.st i ≠ .post P) (hs : StepOK G home K a (astep G home a i) i) :
    PostInv G home (astep G home a i) := by
  have hbf : bf (astep G home a i) = bf a := by
    ext f; unfold bf; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hs.fin]
  have hne := fun j (hj : j ≠ i) => astep_ne G home a hj
  rcases hp with hp | ⟨l, hp⟩
  · by_cases hlead : ∃ P, (astep G home a i).st i = .post P ∧
        (nodesOf ((astep G home a i).gh i ((astep G home a i).ph i))).length = n
    · -- `i` becomes the leader
      obtain ⟨P, hP, hlen⟩ := hlead
      rcases hs.post P hP with ⟨-, -, h1, -⟩ | ⟨rfl, hloc, hx, -, hm⟩
      · exact absurd hlen h1
      · right
        refine ⟨i, ⟨_, hP⟩, hx, hlen, ?_, fun j Q hQ => ?_⟩
        · rw [hbf, hp.empty]
          exact ⟨fun f hf => hf.elim, fun f hf => hf.elim⟩
        · by_cases hj : j = i
          · subst hj
            rw [hP] at hQ
            cases hQ
            obtain ⟨hF, hl, h0, hF'⟩ := solo_good hx hlen
            refine ⟨∅, _, Set.empty_subset _, ?_, hm⟩
            have := complete_safe (F := solo j ((astep G home a j).gh j ((astep G home a j).ph j)))
              (i := j) (by rw [hF']; exact hF) (by rw [hF']; exact hl) (K := ∅)
              (fun ρ f hf hρ => by
                rw [h0] at hρ
                cases hf with
                | tok hr _ => rw [h0] at hr; omega
                | df hr _ _ => rw [h0] at hr; omega
                | mail hr _ _ => rw [h0] at hr; omega
                | lab _ _ => rw [h0] at hρ; exact absurd hρ (lt_irrefl _)
                | fin _ => rw [h0] at hρ; exact absurd hρ (lt_irrefl _))
            rw [hF'] at this
            rw [hloc]
            exact this
          · obtain ⟨e1, e2, -, e4, e5, -, e7⟩ := hne j hj
            rw [e1] at hQ
            obtain ⟨rfl, h2, h3, h4⟩ := hp.pas j Q hQ
            refine ⟨∅, 0, Set.empty_subset _, ?_, ?_⟩
            · rw [e2, h2]; exact passive_home hx hlen hj _ _
            · rw [e4, e7, bud_congr (a := a) e5]; exact h4
    · left
      refine ⟨by rw [hbf]; exact hp.empty, fun j Q hQ => ?_⟩
      by_cases hj : j = i
      · subst hj
        rcases hs.post Q hQ with h1 | ⟨-, -, -, h1, -⟩
        · exact h1
        · exact absurd ⟨Q, hQ, h1⟩ hlead
      · obtain ⟨e1, e2, -, e4, e5, -, e7⟩ := hne j hj
        rw [e1] at hQ
        rw [e2, e4, e7, e5, bud_congr (a := a) e5]
        exact hp.pas j Q hQ
  · -- there is a leader already
    obtain ⟨P, hP⟩ := hp.st
    have hli : l ≠ i := by rintro rfl; exact hn P hP
    obtain ⟨e1, -, -, -, e5, -, e7⟩ := hne l hli
    have hgl : (astep G home a i).gh l ((astep G home a i).ph l) = a.gh l (a.ph l) := by
      rw [e5, e7]
    right
    refine ⟨l, ⟨P, by rw [e1]; exact hP⟩, by rw [hgl]; exact hp.expl, by rw [hgl]; exact hp.all,
      by rw [hgl, hbf]; exact hp.okb, fun j Q hQ => ?_⟩
    rw [hgl, hbf]
    by_cases hj : j = i
    · subst hj
      rcases hs.post Q hQ with ⟨rfl, h2, h3, h4⟩ | ⟨-, -, h2, h3, -⟩
      · refine ⟨∅, 0, Set.empty_subset _, ?_, h4⟩
        rw [h2]; exact passive_home hp.expl hp.all hli.symm _ _
      · exact absurd (lead_unique hs.inv (i := l) (l := j) (by rw [hgl]; exact hp.expl)
          (by rw [hgl]; exact hp.all) h2 h3) hli
    · obtain ⟨e1, e2, -, e4, e5, -, e7⟩ := hne j hj
      rw [e1] at hQ
      rw [e2, e4, e7, bud_congr (a := a) e5]
      exact hp.safe j Q hQ

/-- What is kept by an event of an agent that has left the phases. -/
theorem post_keep {a : ACfg n k} {i : Fin k} {P : Prog} (h : Inv G home a) (hs : a.st i = .post P)
    {P' : Prog} (h1 : (astep G home a i).st i = .post P')
    (h2 : ∀ v, ((astep G home a i).bd v).mark = (a.bd v).mark ∧
      ((astep G home a i).bd v).isHome = (a.bd v).isHome ∧
      ((astep G home a i).bd v).sy = (a.bd v).sy)
    (h3 : (astep G home a i).gh = a.gh) (h4 : (astep G home a i).br = a.br)
    (h5 : (astep G home a i).ph = a.ph) : Inv G home (astep G home a i) := by
  have hE : Ext a (astep G home a i) := ⟨fun v => (h2 v).1.ge, fun v s hs => by
    rw [(h2 v).2.2]; exact hs, fun j r κ h => by rw [h3]; exact h,
    fun j r d h => by rw [h4]; exact h⟩
  refine h.upd i hE (h.glob.sym hE h3 h5 (fun v => (h2 v).1) (fun v => (h2 v).2.1)
    fun v s hs => Or.inl (by rw [← (h2 v).2.2]; exact hs))
    ((h.own i).mono hE (by rw [h3]) (by rw [h4]) (by rw [h5])) ?_
  have := h.st i
  rw [hs] at this
  rw [h1]
  have h6 : SInv G home a i (.post P') ((astep G home a i).loc i) ((astep G home a i).ent i)
    ((astep G home a i).mv i) := this
  exact h6.mono hE (by rw [h3]) (by rw [h4]) (by rw [h5])

/-- **An event of COMPLETE-MAP or of a passive agent** keeps the invariant, and changes nothing or
goes on in the program. -/
theorem post_step {a : ACfg n k} {i : Fin k} {P : Prog} (h : Inv G home a) (hp : PostInv G home a)
    (hs : a.st i = .post P) : Inv G home (astep G home a i) ∧ PostInv G home (astep G home a i) ∧
      (astep G home a i = a ∨ ∃ P', (astep G home a i).st i = .post P' ∧ PSub P' P) := by
  classical
  have same : astep G home a i = a → Inv G home (astep G home a i) ∧
      PostInv G home (astep G home a i) ∧
      (astep G home a i = a ∨ ∃ P', (astep G home a i).st i = .post P' ∧ PSub P' P) :=
    fun e => ⟨by rw [e]; exact h, by rw [e]; exact hp, Or.inl e⟩
  have stuck : ∀ g f, P = .read g f → ¬ g (a.bd (a.loc i)).fin → astep G home a i = a := by
    rintro g f rfl hg
    cases a
    simp only [astep] at *
    simp [hs, cact, gx, gb, gp, dest, hg]
  rcases hp with hp' | ⟨l, hp'⟩
  · obtain ⟨rfl, -, -, -⟩ := hp'.pas i P hs
    refine same (stuck _ _ rfl ?_)
    rintro ⟨x, hx⟩
    have : ((a.loc i, Sym.fin x) : Fact n) ∈ bf a := hx
    rw [hp'.empty] at this
    exact this
  · obtain ⟨K, μ, hK, hsafe, hm⟩ := hp'.safe i P hs
    set S := sys G home (solo l (a.gh l (a.ph l))) with hS
    have hx : ∀ s, s ∈ (a.bd (a.loc i)).fin ↔ (a.loc i, s) ∈ bf a := fun s => Iff.rfl
    -- how the new configuration is safe
    have fin : ∀ (P' : Prog) (K' : Set (Fact n)) (μ' : ℕ), (astep G home a i).st i = .post P' →
        PSub P' P → (∀ v, ((astep G home a i).bd v).mark = (a.bd v).mark ∧
          ((astep G home a i).bd v).isHome = (a.bd v).isHome ∧
          ((astep G home a i).bd v).sy = (a.bd v).sy) →
        (astep G home a i).gh = a.gh → (astep G home a i).br = a.br →
        (astep G home a i).ph = a.ph → bf a ⊆ bf (astep G home a i) →
        OKB S (bf (astep G home a i)) → K' ⊆ bf (astep G home a i) →
        Safe G S i P' ((astep G home a i).loc i) K' μ' →
        (astep G home a i).mv i + μ' ≤ a.mv i + μ →
        Inv G home (astep G home a i) ∧ PostInv G home (astep G home a i) ∧
      (astep G home a i = a ∨ ∃ P', (astep G home a i).st i = .post P' ∧ PSub P' P) := by
      intro P' K' μ' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      refine ⟨post_keep h hs h1 h3 h4 h5 h6, Or.inr ⟨l, ?_, by rw [h4, h6]; exact hp'.expl,
        by rw [h4, h6]; exact hp'.all, by rw [h4, h6]; exact h8, fun j Q hQ => ?_⟩,
        Or.inr ⟨P', h1, h2⟩⟩
      · by_cases hl : l = i
        · subst hl; exact ⟨P', h1⟩
        · rw [(astep_ne G home a hl).1]; exact hp'.st
      · rw [h4, h6]
        by_cases hj : j = i
        · subst hj
          rw [h1] at hQ
          cases hQ
          exact ⟨K', μ', h9, h10, by rw [bud_congr (a := a) (by rw [h4])]; omega⟩
        · obtain ⟨e1, e2, -, e4, e5, -, -⟩ := astep_ne G home a hj
          rw [e1] at hQ
          obtain ⟨K₂, μ₂, k1, k2, k3⟩ := hp'.safe j Q hQ
          exact ⟨K₂, μ₂, k1.trans h7, by rw [e2]; exact k2, by
            rw [e4, bud_congr (a := a) e5]; exact k3⟩
    cases hsafe with
    | stop hQ hD => exact same (astep_stop G home a i hs)
    | @go p P _ _ μ hp1 h' =>
      have hpo := port_opp G (d := (a.loc i, p)) hp1
      simp only at hpo
      have e : (astep G home a i).st i = .post P ∧
          (astep G home a i).loc i = (opp G (a.loc i, p)).1 ∧
          (astep G home a i).mv i = a.mv i + 1 ∧
          (astep G home a i).bd = a.bd ∧ (astep G home a i).gh = a.gh ∧
          (astep G home a i).br = a.br ∧ (astep G home a i).ph = a.ph := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [astep, hs, cact, gx, gb, gp, dest, hpo]
      obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e
      have hbf : bf (astep G home a i) = bf a := by unfold bf; rw [e4]
      exact fin P K _ e1 (.go _ _) (fun v => by rw [e4]; exact ⟨rfl, rfl, rfl⟩) e5 e6 e7
        hbf.ge (by rw [hbf]; exact hp'.okb) (by rw [hbf]; exact hK) (by rw [e2]; exact h')
        (by omega)
    | @put s P _ _ _ hT hC h' =>
      have e : (astep G home a i).st i = .post P ∧
          (astep G home a i).loc i = a.loc i ∧ (astep G home a i).mv i = a.mv i ∧
          (astep G home a i).bd = Function.update a.bd (a.loc i)
            { a.bd (a.loc i) with fin := insert s (a.bd (a.loc i)).fin } ∧
          (astep G home a i).gh = a.gh ∧
          (astep G home a i).br = a.br ∧ (astep G home a i).ph = a.ph := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [astep, hs, cact, gx, gb, gp, dest]
      obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e
      have hbf : bf (astep G home a i) = insert (a.loc i, s) (bf a) := by
        ext ⟨v, s'⟩
        by_cases hv : v = a.loc i
        · subst hv; simp [bf, e4]
        · simp [bf, e4, hv]
      refine fin P (insert (a.loc i, s) K) _ e1 (.put _ _) (fun v => ?_) e5 e6 e7 (by rw [hbf]; exact Set.subset_insert _ _)
        (by
          rw [hbf]
          refine ⟨?_, ?_⟩
          · rintro f (rfl | hf)
            · exact hT
            · exact hp'.okb.1 f hf
          · rintro f (rfl | hf) c hc
            · exact Or.inr (hK (hC c hc))
            · exact Or.inr (hp'.okb.2 f hf c hc))
        (by rw [hbf]; exact Set.insert_subset_insert hK) (by rw [e2]; exact h') (by omega)
      by_cases hv : v = a.loc i
      · subst hv; rw [e4, Function.update_self]; exact ⟨rfl, rfl, rfl⟩
      · rw [e4, Function.update_of_ne hv]; exact ⟨rfl, rfl, rfl⟩
    | @test g f P' _ _ _ hr h' =>
      obtain ⟨h5, h6⟩ := hr _ _ hp'.okb hK hx
      have e : (astep G home a i).st i = .post (f (a.bd (a.loc i)).fin) ∧
          (astep G home a i).loc i = a.loc i ∧ (astep G home a i).mv i = a.mv i ∧
          (astep G home a i).bd = a.bd ∧ (astep G home a i).gh = a.gh ∧
          (astep G home a i).br = a.br ∧ (astep G home a i).ph = a.ph := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [astep, hs, cact, gx, gb, gp, dest, h5]
      obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e
      have hbf : bf (astep G home a i) = bf a := by unfold bf; rw [e4]
      exact fin _ K μ e1 (.read _ _ _) (fun v => by rw [e4]; exact ⟨rfl, rfl, rfl⟩) e5 e6 e7
        hbf.ge (by rw [hbf]; exact hp'.okb) (by rw [hbf]; exact hK) (by rw [e2, h6]; exact h')
        (by omega)
    | @read g f P' _ _ _ s ρ j ρ' hρ hj hD hr h' =>
      obtain ⟨h5, h6⟩ := hr _ _ hp'.okb hK hx
      by_cases hg : s ∈ (a.bd (a.loc i)).fin
      · have hg' := h5.2 hg
        have e : (astep G home a i).st i = .post (f (a.bd (a.loc i)).fin) ∧
            (astep G home a i).loc i = a.loc i ∧ (astep G home a i).mv i = a.mv i ∧
            (astep G home a i).bd = a.bd ∧ (astep G home a i).gh = a.gh ∧
            (astep G home a i).br = a.br ∧ (astep G home a i).ph = a.ph := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [astep, hs, cact, gx, gb, gp, dest, hg']
        obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e
        have hbf : bf (astep G home a i) = bf a := by unfold bf; rw [e4]
        exact fin _ (insert (a.loc i, s) K) μ e1 (.read _ _ _) (fun v => by rw [e4]; exact ⟨rfl, rfl, rfl⟩) e5 e6 e7
          hbf.ge (by rw [hbf]; exact hp'.okb) (by rw [hbf]; exact Set.insert_subset hg hK)
          (by rw [e2, h6 hg]; exact h') (by omega)
      · exact same (stuck g f rfl fun h => hg (h5.1 h))

/-- **Every event** keeps the invariant, and changes nothing or lowers the rank. -/
theorem inv_step (hinj : Function.Injective home) {a : ACfg n k} (h : Inv G home a)
    (hp : PostInv G home a) (i : Fin k) (K : ℕ) (hK : a.ph i ≤ K) :
    Inv G home (astep G home a i) ∧ PostInv G home (astep G home a i) ∧
      (astep G home a i = a ∨ Rk (rk K (Fintype.card (Darts G)) ((astep G home a i).st i))
        (rk K (Fintype.card (Darts G)) (a.st i))) := by
  by_cases hs : ∃ P, a.st i = .post P
  · obtain ⟨P, hs⟩ := hs
    obtain ⟨h1, h2, h3⟩ := post_step h hp hs
    refine ⟨h1, h2, h3.imp id ?_⟩
    rintro ⟨P', h4, h5⟩
    rw [h4, hs]
    exact .inl h5
  · have hn : ∀ P, a.st i ≠ .post P := fun P hP => hs ⟨P, hP⟩
    have h1 := step_ok hinj h K hK hn
    exact ⟨h1.inv, h1.keep hp hn, h1.rk⟩

end MobilityMatters.Survey.MapConstruction.Capture
