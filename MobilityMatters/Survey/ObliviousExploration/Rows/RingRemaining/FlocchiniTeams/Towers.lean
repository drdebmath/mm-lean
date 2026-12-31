module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.TowersReading
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.TowersRound

@[expose] public section

/-!
# Tower-Creation completes [Flocchini2013Ring Thm 3.2]

Hub task 2397, subtask of hub task 2384 (FlocchiniTeams/Program.lean). See the brief.

[Flocchini2013Ring] Algorithmica 65(3) 2013, Sec. 3.3 pp.15-16, Theorem 3.2: from a no-towers-final
configuration `D`, every fair sequence of rounds reaches the towers-completed configuration.  Every
configuration on the way is `D` after a selection `done` of Tower-Creation moves
(uncompleted-towers); a robot moves only along a remaining move (`tc_moveOf`, subtask #2485); a
round keeps this form with a larger selection (`tc_round`, subtask #2486); every remaining player
is a robot (`tc_source_occupied`, #2486), so fairness makes it move and the number of remaining
moves `(tcRest n D done).length` drops (`towers_rest_lt`).  Induction on that number.

| Item | Lean | Status |
|---|---|---|
| Tower-Creation completes [Flocchini2013Ring Thm 3.2] | `towers_completed` | PROVED (from `tc_moveOf` #2485, `tc_round`, `tc_source_occupied` #2486, all proved) |
| fewer remaining moves after a new source moved | `towers_rest_lt` | PROVED |
| filtering by a stronger predicate | `towers_len_filter_lt` | PROVED |

`#print axioms towers_completed`: `propext`, `Classical.choice`, `Quot.sound` (hub build audit).
Import closure: 44 files.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- Filtering by a stronger predicate that drops a kept element shortens the list. -/
theorem towers_len_filter_lt {α : Type*} : ∀ (l : List α) (p q : α → Bool),
    (∀ a ∈ l, q a = true → p a = true) →
      ∀ a ∈ l, p a = true → q a = false → (l.filter q).length < (l.filter p).length
  | [], _, _, _, a, ha, _, _ => by simp at ha
  | b :: l, p, q, h, a, ha, hp, hq => by
    have hl : ∀ a ∈ l, q a = true → p a = true := fun a ha => h a (List.mem_cons_of_mem _ ha)
    have hle : (l.filter q).length ≤ (l.filter p).length := by
      simp only [← List.countP_eq_length_filter]
      exact List.countP_mono_left (fun a ha hq => hl a ha hq)
    rcases List.mem_cons.1 ha with rfl | ha'
    · simp [hp, hq]; omega
    · have ih := towers_len_filter_lt l p q hl a ha' hp hq
      by_cases hqb : q b = true
      · have hpb := h b (by simp) hqb
        simp [hqb, hpb]; omega
      · by_cases hpb : p b = true
        · simp [hqb, hpb]; omega
        · simp [hqb, hpb]; omega

/-- More moves made, one more source among them: fewer moves left. -/
theorem towers_rest_lt (n : ℕ) (D : ℕ → ℕ) (ds es : List (ℕ × ℕ))
    (hmono : ∀ z, z ∈ ds.map Prod.fst → z ∈ es.map Prod.fst) (x y : ℕ)
    (hxy : (x, y) ∈ tcRest n D ds) (hx : x ∈ es.map Prod.fst) :
    (tcRest n D es).length < (tcRest n D ds).length := by
  unfold tcRest at hxy ⊢
  rw [List.mem_filter] at hxy
  refine towers_len_filter_lt _ _ _ ?_ (x, y) hxy.1 hxy.2 ?_
  · intro a _ ha
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at ha ⊢
    rw [Bool.eq_false_iff] at ha ⊢
    intro h
    rw [List.contains_iff_mem] at h
    exact ha (List.contains_iff_mem.2 (hmono _ h))
  · simpa using hx

theorem towers_completed (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c : ℕ → Fin k → ZMod n) (hstep : ∀ t, Step (program k) n (c t) (c (t + 1)))
    (hfair : FairSeq (program k) n c) (h0 : IsFinal n (cfgOf (c 0))) :
    ∃ t done, Selection n (cfgOf (c 0)) done ∧ tcRest n (cfgOf (c 0)) done = [] ∧
      SameOn n (cfgOf (c t)) (applyMoves (cfgOf (c 0)) done) := by
  classical
  generalize hDdef : cfgOf (c 0) = D at h0 ⊢
  have round : ∀ s ds, Selection n D ds → SameOn n (cfgOf (c s)) (applyMoves D ds) →
      tcRest n D ds ≠ [] → ∃ ds', (Selection n D ds' ∧
        SameOn n (cfgOf (c (s + 1))) (applyMoves D ds')) ∧
        (∀ z, z ∈ ds.map Prod.fst → z ∈ ds'.map Prod.fst) ∧
        ∀ j, c (s + 1) j ≠ c s j → (c s j).val ∈ ds'.map Prod.fst := by
    intro s ds hsel hcfg hne
    have hmv : ∀ j, c (s + 1) j = c s j ∨ ((c s j).val, (c (s + 1) j).val) ∈ tcRest n D ds := by
      intro j
      rcases hstep s j with h | ⟨b, hb⟩
      · exact Or.inl h
      · rcases (tc_moveOf n k hk hkn hc D h0 ds hsel hne (c s) hcfg j b).1 with h | h
        · exact Or.inl (hb.trans h)
        · right; rw [hb]; exact h
    obtain ⟨ds', hsel', hcfg', hmono, hmoved⟩ :=
      tc_round n k hk hkn hc D h0 ds hsel (c s) (c (s + 1)) hcfg hmv
    exact ⟨ds', ⟨hsel', hcfg'⟩, hmono, hmoved⟩
  have main : ∀ N t ds, Selection n D ds → SameOn n (cfgOf (c t)) (applyMoves D ds) →
      (tcRest n D ds).length ≤ N → ∃ t done, Selection n D done ∧ tcRest n D done = [] ∧
        SameOn n (cfgOf (c t)) (applyMoves D done) := by
    intro N
    induction N with
    | zero =>
      intro t ds hsel hcfg hlen
      exact ⟨t, ds, hsel, List.eq_nil_of_length_eq_zero (by omega), hcfg⟩
    | succ N ih =>
      intro t ds hsel hcfg hlen
      by_cases hnil : tcRest n D ds = []
      · exact ⟨t, ds, hsel, hnil, hcfg⟩
      obtain ⟨⟨x, y⟩, hxy⟩ : ∃ q, q ∈ tcRest n D ds := by
        cases h : tcRest n D ds with
        | nil => exact absurd h hnil
        | cons q _ => exact ⟨q, by simp⟩
      obtain ⟨i, hi⟩ := tc_source_occupied n k hk hkn hc D h0 ds hsel (c t) hcfg x y hxy
      obtain ⟨t1, ht1, b, hb⟩ := hfair i t
      have inner : ∀ d, d ≤ t1 - t → (∃ t done, Selection n D done ∧ tcRest n D done = [] ∧
          SameOn n (cfgOf (c t)) (applyMoves D done)) ∨
          ∃ es, (Selection n D es ∧ SameOn n (cfgOf (c (t + d))) (applyMoves D es)) ∧
            (∀ z, z ∈ ds.map Prod.fst → z ∈ es.map Prod.fst) ∧
            (c (t + d) i = c t i ∨ x ∈ es.map Prod.fst) := by
        intro d
        induction d with
        | zero => intro _; exact Or.inr ⟨ds, ⟨hsel, hcfg⟩, fun z hz => hz, Or.inl rfl⟩
        | succ d ihd =>
          intro hd
          rcases ihd (by omega) with hg | ⟨es, hPe, hmono, hix⟩
          · exact Or.inl hg
          by_cases hne : tcRest n D es = []
          · exact Or.inl ⟨t + d, es, hPe.1, hne, hPe.2⟩
          obtain ⟨es', hPe', hmono', hmoved⟩ := round (t + d) es hPe.1 hPe.2 hne
          refine Or.inr ⟨es', hPe', fun z hz => hmono' z (hmono z hz), ?_⟩
          rcases hix with h | h
          · by_cases hm : c (t + d + 1) i = c (t + d) i
            · exact Or.inl (hm.trans h)
            · right
              have := hmoved i hm
              rwa [h, hi] at this
          · exact Or.inr (hmono' x h)
      rcases inner (t1 - t) le_rfl with hg | ⟨es, hPe, hmono, hix⟩
      · exact hg
      have ht : t + (t1 - t) = t1 := by omega
      rw [ht] at hPe hix
      by_cases hne : tcRest n D es = []
      · exact ⟨t1, es, hPe.1, hne, hPe.2⟩
      obtain ⟨es', hPe', hmono', hmoved⟩ := round t1 es hPe.1 hPe.2 hne
      have hx' : x ∈ es'.map Prod.fst := by
        rcases hix with h | h
        · by_cases hxe : x ∈ es.map Prod.fst
          · exact hmono' x hxe
          · have hmem : ((c t1 i).val, y) ∈ tcRest n D es := by
              rw [h, hi]
              unfold tcRest at hxy ⊢
              rw [List.mem_filter] at hxy ⊢
              refine ⟨hxy.1, ?_⟩
              simpa using hxe
            have hne' := (tc_moveOf n k hk hkn hc D h0 es hPe.1 hne (c t1) hPe.2 i b).2 y hmem
            have hm : c (t1 + 1) i ≠ c t1 i := by rw [hb]; exact hne'
            have := hmoved i hm
            rwa [h, hi] at this
        · exact hmono' x h
      have hlt := towers_rest_lt n D ds es' (fun z hz => hmono' z (hmono z hz)) x y hxy hx'
      exact ih (t1 + 1) es' hPe'.1 hPe'.2 (by omega)
  refine main _ 0 [] ⟨List.nil_sublist _, List.nodup_nil⟩ ?_ le_rfl
  intro x _
  rw [← hDdef]
  simp [applyMoves]

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
