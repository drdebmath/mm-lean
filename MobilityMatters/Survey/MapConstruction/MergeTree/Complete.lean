module

public import MobilityMatters.Survey.MapConstruction.MergeTree.Progress
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-!
# MERGE-TREE: COMPLETE-MAP and the passive agents

Hub task 6809.  What the agents may write and have to write (`sys`), the rules for walking,
writing and reading, and the procedure COMPLETE-MAP.

| [Das2007Map] | Lean | status |
|---|---|---|
| p.42, COMPLETE-MAP: label the nodes, read the other edges, write the map everywhere | `complete_safe` | PROVED |
| Theorem 5.2, p.44: a uniquely labelled map of the graph | `map_ok`, `lblE_inj` | PROVED |
| a passive agent finds its homebase in the map by its way back (our reading: the paper does not say how) | `passive_safe`, `follow_tour` | PROVED |
-/

namespace MobilityMatters.Survey.MapConstruction.MergeTree

variable {n k : ℕ}

/-! ## What the agents will write -/

open Classical in
/-- The last phase (counted from 0): the first with an agent at the termination condition, or
phase `k` of the paper. -/
noncomputable def lastPhase (G : MapGraph n) (home : Fin k → Fin n) (F : Forest n k) : ℕ :=
  Nat.find (p := fun r => r = k - 1 ∨ ∃ i, Lead home (seq G F r) i) ⟨k - 1, Or.inl rfl⟩

/-- The territories in the last phase. -/
noncomputable def lastF (G : MapGraph n) (home : Fin k → Fin n) (F : Forest n k) : Forest n k :=
  seq G F (lastPhase G home F)

/-- The label of a node: its place in the list. -/
def lbl (l : List (GItem n k)) (v : Fin n) : ℕ := (nodesOf l).idxOf v

/-- The table of a list, with the labels `f`. -/
def tabOf (G : MapGraph n) (f : Fin n → ℕ) (l : List (GItem n k)) : Table :=
  (dartsOf l).map fun d => ((f d.1, d.2), (f (opp G d).1, (opp G d).2))

open Classical in
/-- The labels the leader writes. -/
noncomputable def lblE (home : Fin k → Fin n) (F : Forest n k) (v : Fin n) : ℕ :=
  if h : ∃ i, Lead home F i then lbl (F.L h.choose) v else 0

open Classical in
/-- The final notification: the full map if there is a leader, failure otherwise. -/
noncomputable def finVal (G : MapGraph n) (home : Fin k → Fin n) (F : Forest n k) :
    Option (ℕ × Table) :=
  if h : ∃ i, Lead home F i then
    some ((nodesOf (F.L h.choose)).length, tabOf G (lblE home F) (F.L h.choose)) else none

/-- The node-count in the Token of phase `r` on the node `v`. -/
noncomputable def ncnt (G : MapGraph n) (F : Forest n k) (r : ℕ) (i : Fin k) : ℕ :=
  (nodesOf ((seq G F r).L i)).length

/-- The agent-count in the Token of phase `r` on the node `v`. -/
noncomputable def acnt (G : MapGraph n) (F : Forest n k) (r : ℕ) (i : Fin k) : ℕ :=
  (homsOf ((seq G F r).L i)).length

/-- The bridge of `i` in phase `r` is the port `d`. -/
def Bridge (G : MapGraph n) (F : Forest n k) (r : ℕ) (i : Fin k) (d : Fin n × ℕ) : Prop :=
  ∃ a b, spl G (seq G F r) i = some (a, (false, .dart d), b)

/-- The symbols that may be written. -/
def Tru (G : MapGraph n) (home : Fin k → Fin n) (F : Forest n k) : Fact n → Prop
  | (v, .tok r N H) => N = ncnt G F r ((seq G F r).own v) ∧ H = acnt G F r ((seq G F r).own v)
  | (_, .df _) => True
  | (w, .add r q) => q < G.deg w ∧ Bridge G F r ((seq G F r).own (opp G (w, q)).1) (opp G (w, q))
  | (w, .mail r q M) =>
    M = (handed G (seq G F r) ((seq G F r).own (opp G (w, q)).1)).map (proj G)
  | (v, .lab l) => l = lblE home (lastF G home F) v
  | (_, .fin x) => x = finVal G home (lastF G home F)

/-- The symbol ADD-ME is written before the symbols DEFEATED. -/
def Cau (G : MapGraph n) (F : Forest n k) (f c : Fact n) : Prop :=
  ∃ v r d, f = (v, .df r) ∧ Bridge G F r ((seq G F r).own v) d ∧
    c = ((opp G d).1, .add r (opp G d).2)

/-- What every agent has to write, and when. -/
inductive Duty (G : MapGraph n) (home : Fin k → Fin n) (F : Forest n k) (i : Fin k) :
    Rank → Fact n → Prop
  | tok {r v} (hr : r < lastPhase G home F) (hv : (seq G F r).own v = i) :
      Duty G home F i (toLex (r, 0)) (v, .tok r (ncnt G F r i) (acnt G F r i))
  | df {r v d} (hr : r < lastPhase G home F) (hv : (seq G F r).own v = i)
      (hd : Bridge G F r i d) : Duty G home F i (toLex (r, 1 + T (seq G F r) i)) (v, .df r)
  | mail {r d} (hr : r < lastPhase G home F) (hi : Act home (seq G F r) i)
      (hd : Bridge G F r i d) :
      Duty G home F i (toLex (r, 1 + T (seq G F r) i))
        ((opp G d).1, .mail r (opp G d).2 ((handed G (seq G F r) i).map (proj G)))
  | lab {v} (h : ∃ l, Lead home (lastF G home F) l) (hv : (lastF G home F).own v = i) :
      Duty G home F i (toLex (lastPhase G home F, 0)) (v, .lab (lblE home (lastF G home F) v))
  | fin {v} (hv : (lastF G home F).own v = i) :
      Duty G home F i (toLex (lastPhase G home F, 0)) (v, .fin (finVal G home (lastF G home F)))

/-- **MERGE-TREE as a system**: an output is right if it represents the graph with the leader's
labels when there is a leader, and is the empty map (failure) when there is none. -/
def sys (G : MapGraph n) (home : Fin k → Fin n) (F : Forest n k) : Sys n k where
  Truth := Tru G home F
  Cause := Cau G F
  Due := Duty G home F
  Q i m := ((∃ l, Lead home (lastF G home F) l) →
    Represents G (lblE home (lastF G home F)) (home i) m) ∧
      ((¬ ∃ l, Lead home (lastF G home F) l) → m = noMap)

theorem lex_lt {a b c d : ℕ} : (toLex (a, b) : Rank) < toLex (c, d) ↔ a < c ∨ a = c ∧ b < d :=
  Prod.Lex.toLex_lt_toLex

variable {G : MapGraph n} {home : Fin k → Fin n} {F : Forest n k} {i : Fin k}

/-! ## Walking and writing -/

theorem walkT_safe {S : Sys n k} {P : Prog} {e : Fin n} {K : Set (Fact n)} {μ : ℕ}
    (hP : Safe G S i P e K μ) (l : List (GItem n k)) (v : Fin n) (ht : Tour G home v l e)
    (hv : ∀ x ∈ l, VK G x.2) : Safe G S i (walkT (l.map (proj G)) P) v K (μ + dl l) := by
  induction l generalizing v with
  | nil => cases ht; simpa [walkT] using hP
  | cons x l ih =>
    obtain ⟨b, κ⟩ := x
    obtain ⟨h1, h2⟩ := ht
    have h3 := fun v h => ih v h (fun y hy => hv y (by simp [hy]))
    cases κ with
    | node w => cases b <;> simp only [tgt, h1] at h2 <;> simpa [walkT, proj] using h3 v h2
    | hom w => cases b <;> simp only [tgt, h1] at h2 <;> simpa [walkT, proj] using h3 v h2
    | dart d =>
      cases b with
      | false => simp only [tgt, h1] at h2; simpa [walkT, proj] using (h3 v h2).mono subset_rfl (by omega)
      | true =>
        simp only [src] at h1
        subst h1
        simp only [List.map_cons, proj, walkT, dl_dart, ← Nat.add_assoc]
        have h4 : d.2 < G.deg d.1 := hv (true, .dart d) (by simp)
        exact .go h4 (h3 _ h2)

theorem tour_start {l : List (GItem n k)} {v e : Fin n} {s : Sym} {K : Set (Fact n)}
    (ht : Tour G home v l e) (h : ∀ x ∈ l, (src home x.2, s) ∈ K) (he : (e, s) ∈ K) :
    (v, s) ∈ K := by
  cases l with
  | nil => cases ht; exact he
  | cons x l => rw [← ht.1]; exact h x (by simp)

theorem writeT_safe {S : Sys n k} {P : Prog} {e : Fin n} {μ : ℕ} {s : Sym} (Rg : Fin n → Prop)
    {K₀ : Set (Fact n)} (hT : ∀ u, Rg u → S.Truth (u, s))
    (hC : ∀ u, Rg u → ∀ c, S.Cause (u, s) c → c ∈ K₀) (he : Rg e) (l : List (GItem n k))
    (v : Fin n) (K : Set (Fact n)) (ht : Tour G home v l e)
    (hv : ∀ x ∈ l, VK G x.2 ∧ Rg (src home x.2)) (hK : K₀ ⊆ K)
    (hP : ∀ K', K ⊆ K' → (∀ x ∈ l, (src home x.2, s) ∈ K') → (e, s) ∈ K' → Safe G S i P e K' μ) :
    Safe G S i (writeT s (l.map (proj G)) P) v K (μ + dl l) := by
  induction l generalizing v K with
  | nil =>
    cases ht
    refine .put (hT _ he) (fun c h => hK (hC _ he c h)) ?_
    exact hP _ (Set.subset_insert _ _) (by simp) (Set.mem_insert _ _)
  | cons x l ih =>
    obtain ⟨b, κ⟩ := x
    obtain ⟨h1, h2⟩ := ht
    have hv' : ∀ y ∈ l, VK G y.2 ∧ Rg (src home y.2) := fun y hy => hv y (by simp [hy])
    have stay : tgt G home (b, κ) = v → Safe G S i (writeT s (l.map (proj G)) P) v K (μ + dl l) := by
      intro h3
      rw [h3] at h2
      refine ih v K h2 hv' hK fun K' h4 h5 h6 => hP K' h4 (fun y hy => ?_) h6
      rcases List.mem_cons.1 hy with rfl | hy
      · rw [h1]; exact tour_start h2 h5 h6
      · exact h5 y hy
    cases κ with
    | node w => cases b <;> simpa [writeT, proj] using stay h1
    | hom w => cases b <;> simpa [writeT, proj] using stay h1
    | dart d =>
      cases b with
      | false => simpa [writeT, proj] using (stay h1).mono subset_rfl (by omega)
      | true =>
        have h3 := hv (true, .dart d) (by simp)
        simp only [src] at h1 h3
        subst h1
        simp only [List.map_cons, proj, writeT, dl_dart, ← Nat.add_assoc]
        refine .put (hT _ h3.2) (fun c h => hK (hC _ h3.2 c h)) (.go h3.1 ?_)
        refine ih _ _ h2 hv' (hK.trans (Set.subset_insert _ _)) fun K' h4 h5 h6 => ?_
        refine hP K' ((Set.subset_insert _ _).trans h4) (fun y hy => ?_) h6
        rcases List.mem_cons.1 hy with rfl | hy
        · exact h4 (Set.mem_insert _ _)
        · exact h5 y hy

/-! ## Reading -/

theorem getTok_eq {r : ℕ} {x : Finset Sym} {t : ℕ × ℕ} (h : Sym.tok r t.1 t.2 ∈ x)
    (hu : ∀ t' : ℕ × ℕ, Sym.tok r t'.1 t'.2 ∈ x → t' = t) : getTok r x = t := by
  have hex : ∃ t : ℕ × ℕ, Sym.tok r t.1 t.2 ∈ x := ⟨t, h⟩
  unfold getTok; rw [dite_eq_left hex]; exact hu _ hex.choose_spec

theorem getMail_eq {r q : ℕ} {x : Finset Sym} {M : List Item} (h : Sym.mail r q M ∈ x)
    (hu : ∀ M', Sym.mail r q M' ∈ x → M' = M) : getMail r q x = M := by
  have hex : ∃ M, Sym.mail r q M ∈ x := ⟨M, h⟩
  unfold getMail; rw [dite_eq_left hex]; exact hu _ hex.choose_spec

theorem getLab_eq {x : Finset Sym} {l : ℕ} (h : Sym.lab l ∈ x)
    (hu : ∀ l', Sym.lab l' ∈ x → l' = l) : getLab x = l := by
  have hex : ∃ l, Sym.lab l ∈ x := ⟨l, h⟩
  unfold getLab; rw [dite_eq_left hex]; exact hu _ hex.choose_spec

theorem getFin_eq {x : Finset Sym} {y : Option (ℕ × Table)} (h : Sym.fin y ∈ x)
    (hu : ∀ y', Sym.fin y' ∈ x → y' = y) : getFin x = y := by
  have hex : ∃ l, Sym.fin l ∈ x := ⟨y, h⟩
  unfold getFin; rw [dite_eq_left hex]; exact hu _ hex.choose_spec

theorem seeLab_safe {P : ℕ → Prog} {v : Fin n} {K : Set (Fact n)} {μ : ℕ}
    (hK : (v, .lab (lblE home (lastF G home F) v)) ∈ K)
    (h : Safe G (sys G home F) i (P (lblE home (lastF G home F) v)) v K μ) :
    Safe G (sys G home F) i (seeLab P) v K μ := by
  refine .test (P := P (lblE home (lastF G home F) v)) (fun B x hB hKB hx => ⟨trivial, ?_⟩) h
  rw [getLab_eq ((hx _).2 (hKB hK)) fun l' hl' => hB.1 _ ((hx _).1 hl')]

theorem readLab_safe {P : ℕ → Prog} {v : Fin n} {K : Set (Fact n)} {μ : ℕ}
    (hl : ∃ l, Lead home (lastF G home F) l) (hD : ∀ ρ f, Duty G home F i ρ f → f ∈ K)
    (h : ∀ K', K ⊆ K' → Safe G (sys G home F) i (P (lblE home (lastF G home F) v)) v K' μ) :
    Safe G (sys G home F) i (readLab P) v K μ := by
  refine .read (P := P (lblE home (lastF G home F) v)) (.lab (lblE home (lastF G home F) v))
    (toLex (lastPhase G home F, 1)) _ _ (lex_lt.2 (Or.inr ⟨rfl, Nat.one_pos⟩))
    (Duty.lab hl rfl) (fun ρ _ f hf => hD ρ f hf) (fun B x hB hKB hx => ?_)
    (h _ (Set.subset_insert _ _))
  have hu : ∀ l', Sym.lab l' ∈ x → l' = lblE home (lastF G home F) v :=
    fun l' hl' => hB.1 _ ((hx _).1 hl')
  exact ⟨⟨fun ⟨l, hl⟩ => hu l hl ▸ hl, fun hl => ⟨_, hl⟩⟩, fun hl => by rw [getLab_eq hl hu]⟩

theorem readFin_safe {P : Option (ℕ × Table) → Prog} {v : Fin n} {K : Set (Fact n)} {μ : ℕ}
    (hD : ∀ ρ f, Duty G home F i ρ f → f ∈ K)
    (h : ∀ K', K ⊆ K' → Safe G (sys G home F) i (P (finVal G home (lastF G home F))) v K' μ) :
    Safe G (sys G home F) i (readFin P) v K μ := by
  refine .read (P := P (finVal G home (lastF G home F))) (.fin (finVal G home (lastF G home F)))
    (toLex (lastPhase G home F, 1)) _ _ (lex_lt.2 (Or.inr ⟨rfl, Nat.one_pos⟩))
    (Duty.fin rfl) (fun ρ _ f hf => hD ρ f hf) (fun B x hB hKB hx => ?_)
    (h _ (Set.subset_insert _ _))
  have hu : ∀ l', Sym.fin l' ∈ x → l' = finVal G home (lastF G home F) :=
    fun l' hl' => hB.1 _ ((hx _).1 hl')
  exact ⟨⟨fun ⟨l, hl⟩ => hu l hl ▸ hl, fun hl => ⟨_, hl⟩⟩, fun hl => by rw [getFin_eq hl hu]⟩

/-! ## The map of the leader -/

theorem lookup_tab {α β γ : Type*} [BEq β] [LawfulBEq β] (key : α → β) (val : α → γ)
    (hk : Function.Injective key) {l : List α} {a : α} :
    (a ∈ l → (l.map fun x => (key x, val x)).lookup (key a) = some (val a)) ∧
      ((∀ x ∈ l, key x ≠ key a) → (l.map fun x => (key x, val x)).lookup (key a) = none) := by
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [List.map_cons, List.lookup_cons]
    by_cases h : key a = key y
    · have := hk h
      subst this
      simp
    · have h1 : (key a == key y) = false := by simpa using h
      rw [h1]
      refine ⟨fun h2 => ?_, fun h2 => ih.2 fun x hx => h2 x (by simp [hx])⟩
      rcases List.mem_cons.1 h2 with rfl | h2
      · exact absurd rfl h
      · exact ih.1 h2

section leader

variable (hF : Good G home F) (hl : Lead home F i)
include hF hl

theorem lblE_eq : lblE home F = lbl (F.L i) := by
  have hex : ∃ i, Lead home F i := ⟨i, hl⟩
  funext v
  unfold lblE
  rw [dite_eq_left hex, hl.unique hF hex.choose_spec.1]

theorem finVal_eq :
    finVal G home F = some ((nodesOf (F.L i)).length, tabOf G (lblE home F) (F.L i)) := by
  have hex : ∃ i, Lead home F i := ⟨i, hl⟩
  unfold finVal
  rw [dite_eq_left hex, hl.unique hF hex.choose_spec.1]

theorem mem_nodes_all (v : Fin n) : v ∈ nodesOf (F.L i) :=
  mem_nodesOf.2 ((hF.mem i hl.1 _).2 ⟨trivial, hl.own_all hF v⟩)

theorem lblE_inj : Function.Injective (lblE home F) := by
  rw [lblE_eq hF hl]
  intro v w h
  exact (List.idxOf_inj (mem_nodes_all hF hl v)).1 h

theorem look_eq (v : Fin n) (p : ℕ) : look (tabOf G (lblE home F) (F.L i)) (lblE home F v) p =
    (G.port v p).map (fun e => (lblE home F e.1, e.2)) := by
  have hinj := lblE_inj hF hl
  have hk : Function.Injective fun d : Fin n × ℕ => (lblE home F d.1, d.2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (hinj h.1) h.2
  obtain ⟨h1, h2⟩ := lookup_tab (fun d : Fin n × ℕ => (lblE home F d.1, d.2))
    (fun d => (lblE home F (opp G d).1, (opp G d).2)) hk (l := dartsOf (F.L i)) (a := (v, p))
  unfold look tabOf
  by_cases hp : p < G.deg v
  · have h3 := port_opp G (d := (v, p)) hp
    simp only at h3
    rw [h3]
    exact h1 (mem_dartsOf.2 ((hF.mem i hl.1 _).2 ⟨hp, hl.own_all hF _⟩))
  · have h3 : G.port v p = none := by
      rw [← Option.not_isSome_iff_eq_none, G.exists_port]; exact hp
    rw [h3]
    refine h2 fun x hx h => ?_
    have := hk h
    subst this
    exact hp ((hF.mem i hl.1 _).1 (mem_dartsOf.1 hx)).1

/-- **The leader's map represents the graph** ([Das2007Map] Theorem 5.2). -/
theorem map_ok (h : Fin n) : Represents G (lblE home F) h
    (mapOf (nodesOf (F.L i)).length (tabOf G (lblE home F) (F.L i)) (lblE home F h)) := by
  refine ⟨?_, fun v => ?_, look_eq hF hl, rfl⟩
  · symm
    change _ = Finset.range _
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
      rw [Finset.mem_range, lblE_eq hF hl]
      exact List.idxOf_lt_length_of_mem (mem_nodes_all hF hl v)
    · rw [Finset.card_range, Finset.card_image_of_injective _ (lblE_inj hF hl), hF.nodes_card hl.1]
      exact Finset.card_filter_le _ _
  · change sInf {p | look _ _ p = none} = _
    have : {p | look (tabOf G (lblE home F) (F.L i)) (lblE home F v) p = none} =
        Set.Ici (G.deg v) := by
      ext p
      rw [Set.mem_ofPred_eq, look_eq hF hl, Option.map_eq_none_iff, ← Option.not_isSome_iff_eq_none,
        G.exists_port, Set.mem_Ici, not_lt]
    rw [this, csInf_Ici]

/-- The ports of a walk lead from label to label. -/
theorem follow_tour (l : List (GItem n k)) (v e : Fin n) (ht : Tour G home v l e)
    (hv : ∀ x ∈ l, VK G x.2) : follow (tabOf G (lblE home F) (F.L i)) (lblE home F v)
      (ports (l.map (proj G))) = lblE home F e := by
  induction l generalizing v with
  | nil => cases ht; rfl
  | cons x l ih =>
    obtain ⟨b, κ⟩ := x
    obtain ⟨h1, h2⟩ := ht
    have h3 := fun v h => ih v h (fun y hy => hv y (by simp [hy]))
    cases κ with
    | node w => cases b <;> simp only [tgt, h1] at h2 <;> simpa [ports, proj] using h3 v h2
    | hom w => cases b <;> simp only [tgt, h1] at h2 <;> simpa [ports, proj] using h3 v h2
    | dart d =>
      cases b with
      | false => simp only [tgt, h1] at h2; simpa [ports, proj] using h3 v h2
      | true =>
        simp only [src] at h1
        subst h1
        have h4 := port_opp G (d := d) (hv (true, .dart d) (by simp))
        simp only [List.map_cons, proj, ports, follow, look_eq hF hl, h4, Option.map_some,
          Option.getD_some]
        exact h3 _ h2

end leader

/-! ## The passive agents -/

theorem passive_safe (hF : Good G home (lastF G home F)) {w v : Fin n} {q : ℕ}
    {l : List (GItem n k)} {K : Set (Fact n)} {μ : ℕ} (hq : q < G.deg w) (ho : (opp G (w, q)).1 = v)
    (ht : Tour G home v l (home i)) (hv : ∀ x ∈ l, VK G x.2)
    (hD : ∀ ρ f, Duty G home F i ρ f → f ∈ K) :
    Safe G (sys G home F) i (passive (q :: ports (l.map (proj G)))) w K μ := by
  refine readFin_safe hD fun K' hK' => ?_
  by_cases hl : ∃ l, Lead home (lastF G home F) l
  · obtain ⟨j, hj⟩ := hl
    rw [finVal_eq hF hj]
    refine readLab_safe ⟨j, hj⟩ (fun ρ f h => hK' (hD ρ f h)) fun K'' hK'' => ?_
    refine .stop ⟨fun _ => ?_, fun h => absurd ⟨j, hj⟩ h⟩ (fun ρ f h => hK'' (hK' (hD ρ f h)))
    have h1 := follow_tour hF hj ((true, .dart (w, q)) :: l) w (home i)
      ⟨rfl, by simp only [tgt, ho]; exact ht⟩ (by
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hq
        · exact hv x hx)
    simp only [List.map_cons, proj, ports] at h1
    rw [h1]
    exact map_ok hF hj (home i)
  · have : finVal G home (lastF G home F) = none := by unfold finVal; exact dite_eq_right hl
    rw [this]
    exact .stop ⟨fun h => absurd h hl, fun _ => rfl⟩ (fun ρ f h => hK' (hD ρ f h))

/-! ## COMPLETE-MAP -/

section complete

variable (hF : Good G home (lastF G home F)) (hl : Lead home (lastF G home F) i)
include hF hl

theorem labT_safe {P : Prog} {e : Fin n} {μ : ℕ} (l pre : List (GItem n k)) (v : Fin n)
    (K : Set (Fact n)) (hL : (lastF G home F).L i = pre ++ l) (ht : Tour G home v l e)
    (hP : ∀ K', K ⊆ K' → (∀ u ∈ nodesOf l, (u, .lab (lblE home (lastF G home F) u)) ∈ K') →
      Safe G (sys G home F) i P e K' μ) :
    Safe G (sys G home F) i (labT (l.map (proj G)) (nodesOf pre).length P) v K (μ + dl l) := by
  induction l generalizing v K pre with
  | nil => cases ht; simpa [labT] using hP K subset_rfl (by simp [nodesOf])
  | cons x l ih =>
    obtain ⟨b, κ⟩ := x
    obtain ⟨h1, h2⟩ := ht
    have hL' : (lastF G home F).L i = (pre ++ [(b, κ)]) ++ l := by rw [hL]; simp
    have h3 := fun v K h hP => ih (pre ++ [(b, κ)]) v K hL' h hP
    cases κ with
    | node w =>
      have h4 : tgt G home (b, Key.node (k := k) w) = v := by cases b <;> exact h1
      rw [h4] at h2
      simp only [src] at h1
      subst h1
      have h5 : (nodesOf (pre ++ [(b, Key.node (k := k) w)])).length = (nodesOf pre).length + 1 := by
        simp [nodesOf, Key.asNode]
      have h6 : lblE home (lastF G home F) w = (nodesOf pre).length := by
        rw [lblE_eq hF hl]
        have hnd := nodup_nodesOf (hF.nodup i hl.1)
        unfold lbl
        rw [hL] at hnd ⊢
        have h7 : nodesOf (pre ++ (b, Key.node (k := k) w) :: l) = nodesOf pre ++ w :: nodesOf l := by
          simp [nodesOf, Key.asNode]
        rw [h7] at hnd ⊢
        have h8 : w ∉ nodesOf pre := by
          intro h
          exact (List.nodup_append.1 hnd).2.2 w h w (by simp) rfl
        rw [List.idxOf_append_of_notMem h8]
        simp
      have h9 : proj G (b, Key.node (k := k) w) = .node := by cases b <;> rfl
      simp only [List.map_cons, h9, labT, dl_node]
      refine .put (show _ = _ from h6.symm) (fun c hc => ?_) ?_
      · obtain ⟨_, _, _, h, -⟩ := hc; cases h
      · rw [← h5]
        refine h3 _ _ h2 fun K' h10 h11 => hP K' ((Set.subset_insert _ _).trans h10) fun u hu => ?_
        simp only [nodesOf, Key.asNode, List.filterMap_cons, List.mem_cons] at hu
        rcases hu with rfl | hu
        · rw [h6]; exact h10 (Set.mem_insert _ _)
        · exact h11 u hu
    | hom w =>
      have h4 : tgt G home (b, Key.hom (n := n) w) = v := by cases b <;> exact h1
      rw [h4] at h2
      have h9 : proj G (b, Key.hom (n := n) w) = .home := by cases b <;> rfl
      simp only [List.map_cons, h9, labT, dl_hom]
      simpa [nodesOf, Key.asNode] using h3 v K h2 (by simpa [nodesOf, Key.asNode] using hP)
    | dart d =>
      have h10 := h3 (tgt G home (b, .dart d)) K h2 (by simpa [nodesOf, Key.asNode] using hP)
      have h11 : (nodesOf (pre ++ [(b, Key.dart (k := k) d)])).length = (nodesOf pre).length := by
        simp [nodesOf, Key.asNode]
      rw [h11] at h10
      cases b with
      | false =>
        simp only [tgt, h1] at h10
        simp only [List.map_cons, proj, labT, dl_dart]
        exact h10.mono subset_rfl (by omega)
      | true =>
        simp only [src] at h1
        subst h1
        simp only [List.map_cons, proj, labT, dl_dart, ← Nat.add_assoc]
        refine .go ?_ h10
        exact ((hF.mem i hl.1 (.dart d)).1 (by rw [hL]; simp)).1

theorem scan_safe {P : Table → Prog} {e : Fin n} {μ : ℕ} {K : Set (Fact n)}
    (hK : ∀ u, (u, .lab (lblE home (lastF G home F) u)) ∈ K) (l pre : List (GItem n k))
    (v : Fin n) (hL : (lastF G home F).L i = pre ++ l) (ht : Tour G home v l e)
    (hP : Safe G (sys G home F) i
      (P (tabOf G (lblE home (lastF G home F)) ((lastF G home F).L i))) e K μ) :
    Safe G (sys G home F) i (scan P (l.map (proj G)) (lblE home (lastF G home F) v)
      (tabOf G (lblE home (lastF G home F)) pre)) v K (μ + 2 * dl l) := by
  induction l generalizing v pre with
  | nil =>
    cases ht
    rw [List.append_nil] at hL
    rw [hL] at hP
    simpa [scan] using hP
  | cons x l ih =>
    obtain ⟨b, κ⟩ := x
    obtain ⟨h1, h2⟩ := ht
    have hL' : (lastF G home F).L i = (pre ++ [(b, κ)]) ++ l := by rw [hL]; simp
    have h3 := fun v h => ih (pre ++ [(b, κ)]) v hL' h
    cases κ with
    | node w =>
      have h4 : tgt G home (b, Key.node (k := k) w) = v := by cases b <;> exact h1
      rw [h4] at h2
      have h9 : proj G (b, Key.node (k := k) w) = .node := by cases b <;> rfl
      simp only [List.map_cons, h9, scan, dl_node]
      simpa [tabOf, dartsOf, Key.asDart] using h3 v h2
    | hom w =>
      have h4 : tgt G home (b, Key.hom (n := n) w) = v := by cases b <;> exact h1
      rw [h4] at h2
      have h9 : proj G (b, Key.hom (n := n) w) = .home := by cases b <;> rfl
      simp only [List.map_cons, h9, scan, dl_hom]
      simpa [tabOf, dartsOf, Key.asDart] using h3 v h2
    | dart d =>
      have hd : d.2 < G.deg d.1 := ((hF.mem i hl.1 (.dart d)).1 (by rw [hL]; simp)).1
      have h10 := h3 (tgt G home (b, .dart d)) h2
      have h11 : tabOf G (lblE home (lastF G home F)) (pre ++ [(b, Key.dart (k := k) d)]) =
          tabOf G (lblE home (lastF G home F)) pre ++
            [((lblE home (lastF G home F) d.1, d.2),
              (lblE home (lastF G home F) (opp G d).1, (opp G d).2))] := by
        simp [tabOf, dartsOf, Key.asDart]
      rw [h11] at h10
      simp only [src] at h1
      subst h1
      cases b with
      | false =>
        simp only [tgt, src] at h10
        simp only [List.map_cons, proj, scan, dl_dart]
        have h12 : opp G ((opp G d).1, (opp G d).2) = d := opp_opp G hd
        refine .go hd (seeLab_safe (hK _) (.go (opp_valid G hd) ?_))
        rw [h12]
        exact h10
      | true =>
        simp only [tgt] at h10
        simp only [List.map_cons, proj, scan, dl_dart]
        exact (Safe.go hd (seeLab_safe (hK _) h10)).mono subset_rfl (by omega)

/-- **COMPLETE-MAP** ([Das2007Map] Theorem 5.2): the leader labels the nodes, reads every edge,
writes the map on every node and stops with it. -/
theorem complete_safe {K : Set (Fact n)}
    (hD : ∀ ρ f, Duty G home F i ρ f → ρ < toLex (lastPhase G home F, 0) → f ∈ K) :
    Safe G (sys G home F) i (complete (((lastF G home F).L i).map (proj G))) (home i) K
      (4 * dl ((lastF G home F).L i)) := by
  have ht := hF.tour i hl.1
  have hval : ∀ x ∈ (lastF G home F).L i, VK G x.2 := fun x hx =>
    ((hF.mem i hl.1 _).1 (List.mem_map_of_mem hx)).1
  unfold complete
  rw [nodeCount_proj]
  refine (labT_safe hF hl (μ := 3 * dl ((lastF G home F).L i)) ((lastF G home F).L i) [] (home i) K rfl ht
    fun K' hK' hlab => ?_).mono subset_rfl (by omega)
  have hlab' : ∀ u, (u, .lab (lblE home (lastF G home F) u)) ∈ K' := fun u =>
    hlab u (mem_nodes_all hF hl u)
  refine seeLab_safe (hlab' _) ((scan_safe hF hl (μ := dl ((lastF G home F).L i)) hlab'
    ((lastF G home F).L i) [] (home i) rfl ht ?_).mono subset_rfl (by omega))
  rw [← finVal_eq hF hl]
  refine (writeT_safe (μ := 0) (K₀ := ∅) (fun _ => True) (fun u _ => rfl) ?_ trivial
    ((lastF G home F).L i) (home i) K' ht
    (fun x hx => ⟨hval x hx, trivial⟩) (Set.empty_subset _) fun K'' hK'' hfin _ => ?_).mono
      subset_rfl (by omega)
  · rintro u - c ⟨_, _, _, h, -⟩; cases h
  · refine .stop ⟨fun _ => map_ok hF hl (home i), fun h => absurd ⟨i, hl⟩ h⟩ fun ρ f hf => ?_
    have low : ∀ r x, r < lastPhase G home F → (toLex (r, x) : Rank) < toLex (lastPhase G home F, 0) :=
      fun r x h => lex_lt.2 (Or.inl h)
    cases hf with
    | tok hr hv => exact hK'' (hK' (hD _ _ (.tok hr hv) (low _ _ hr)))
    | df hr hv hd => exact hK'' (hK' (hD _ _ (.df hr hv hd) (low _ _ hr)))
    | mail hr hv hd => exact hK'' (hK' (hD _ _ (.mail hr hv hd) (low _ _ hr)))
    | lab h hv => exact hK'' (hlab' _)
    | @fin v hv =>
      obtain ⟨x, hx, hx'⟩ := List.mem_map.1 (mem_nodesOf.1 (mem_nodes_all hF hl v))
      have := hfin x hx
      rw [hx'] at this
      exact this

end complete

end MobilityMatters.Survey.MapConstruction.MergeTree
