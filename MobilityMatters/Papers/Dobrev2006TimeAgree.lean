module

public import MobilityMatters.Papers.Dobrev2006TimeInv

@[expose] public section

/-!
# The play is an execution on the final graph (`proof/bhs-time-lower-bound.md`, §4)

The hub bits decided during the play have a limit `dinf` (a bit never changes once decided);
the final graph is the ring of fan cells `cF` with these bits; the adversary's schedule `σF`
reads the play.  Every link read by the play is read identically on the final graph, so the play
is the execution of the protocol on the final graph with the black hole at `bh` (`agree`).
-/

namespace MobilityMatters.Papers.Dobrev2006TimeLower

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel

variable {M d : ℕ}

section Congr

variable (hcF : (cF M d).Ok)

/-- The label at the far end of a link depends on the hub bits only at the far end, and not at
all when the link is that end's inward link. -/
lemma vnet_rev_congr (dec dec' : Nd M d → Option Bool) (x : Nd M d) (p : Fin d)
    (hnbr : (vnet hcF dec).nbr x p = (vnet hcF dec').nbr x p)
    (hz : (ChordP ((vnet hcF dec).nbr x p) →
        hubOf dec ((vnet hcF dec).nbr x p) = hubOf dec' ((vnet hcF dec).nbr x p)) ∨
      ((∃ s j o, (vnet hcF dec).nbr x p = .cell s j o) ∧ x = inNd ((vnet hcF dec).nbr x p))) :
    (vnet hcF dec).rev x p = (vnet hcF dec').rev x p := by
  have e1 : (vnet hcF dec).rev x p =
      ⟨(nb (cF M d) (hubOf dec) ((vnet hcF dec).nbr x p)).idxOf x % d, Nat.mod_lt _ (by
        have := hcF.hd; omega)⟩ := rfl
  have e2 : (vnet hcF dec').rev x p =
      ⟨(nb (cF M d) (hubOf dec') ((vnet hcF dec').nbr x p)).idxOf x % d, Nat.mod_lt _ (by
        have := hcF.hd; omega)⟩ := rfl
  rw [e1, e2, ← hnbr]
  congr 2
  generalize (vnet hcF dec).nbr x p = z at hz ⊢
  rcases hz with h | ⟨⟨s, j, o, rfl⟩, rfl⟩
  · rw [nb_hub_eq hcF.hM hcF.hd (hubOf dec) (hubOf dec') z
      (fun ⟨s, j, o, hx, ho⟩ => h (by subst hx; exact ho))]
  · have h1 := nb_zero_cell hcF.hM hcF.hd (hubOf dec) s j o
    have h2 := nb_zero_cell hcF.hM hcF.hd (hubOf dec') s j o
    have l1 : 0 < (nb (cF M d) (hubOf dec) (.cell s j o)).length := by
      simp only [nb]; split_ifs <;> simp
    have l2 : 0 < (nb (cF M d) (hubOf dec') (.cell s j o)).length := by
      simp only [nb]; split_ifs <;> simp
    obtain ⟨a, l, hl⟩ := List.exists_cons_of_length_pos l1
    obtain ⟨a', l', hl'⟩ := List.exists_cons_of_length_pos l2
    have ha : a = inNd (.cell s j o) := by rw [← h1]; simp only [List.getElem_of_eq hl]; rfl
    have ha' : a' = inNd (.cell s j o) := by rw [← h2]; simp only [List.getElem_of_eq hl']; rfl
    rw [hl, hl', ha, ha', List.idxOf_cons_self, List.idxOf_cons_self]

end Congr

section Limit

variable (hcF : (cF M d).Ok) {S W : Type*} {k : ℕ} (P : Protocol S W d) (F : ℕ) (hk : 0 < k)

/-- The decisions after a step: finalized (all bits, or the closing cell's), or the decisions
at the departure. -/
lemma vstep_dec (t : ℕ) (st : VSt S W M d k) :
    (vstep hcF P F hk t st).dec =
        finalizeAll (departDec hcF P F st.ph st.dec st.cfg (ev F hk t st)) ∨
      (vstep hcF P F hk t st).dec =
        finalizeCell st.ph.lft st.ph.jo (departDec hcF P F st.ph st.dec st.cfg (ev F hk t st)) ∨
      (vstep hcF P F hk t st).dec = departDec hcF P F st.ph st.dec st.cfg (ev F hk t st) := by
  unfold vstep; simp only; split_ifs <;> simp

/-- A decided bit never changes. -/
lemma dec_succ (t : ℕ) (x : Nd M d) (hx : (vrun hcF P F hk t).dec x ≠ none) :
    (vrun hcF P F hk (t + 1)).dec x = (vrun hcF P F hk t).dec x := by
  show (vstep hcF P F hk t (vrun hcF P F hk t)).dec x = _
  have h1 := departDec_mono hcF P F (vrun hcF P F hk t).ph (vrun hcF P F hk t).dec
    (vrun hcF P F hk t).cfg (ev F hk t (vrun hcF P F hk t)) x hx
  rcases vstep_dec hcF P F hk t (vrun hcF P F hk t) with h | h | h <;> rw [h]
  · simp only [finalizeAll, h1]
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hx
    rw [hb]; rfl
  · rw [finalizeCell_mono _ _ _ _ (by rw [h1]; exact hx), h1]
  · exact h1

lemma dec_stable {t t' : ℕ} (h : t ≤ t') (x : Nd M d) (hx : (vrun hcF P F hk t).dec x ≠ none) :
    (vrun hcF P F hk t').dec x = (vrun hcF P F hk t).dec x := by
  induction t', h using Nat.le_induction with
  | base => rfl
  | succ t' h ih =>
    rw [dec_succ hcF P F hk t' x (by rw [ih]; exact hx), ih]

open Classical in
/-- **The limit of the decisions.** -/
noncomputable def dinf : Nd M d → Option Bool := fun x =>
  if h : ∃ t, (vrun hcF P F hk t).dec x ≠ none then (vrun hcF P F hk (Nat.find h)).dec x else none

lemma dinf_eq (t : ℕ) (x : Nd M d) (hx : (vrun hcF P F hk t).dec x ≠ none) :
    dinf hcF P F hk x = (vrun hcF P F hk t).dec x := by
  classical
  have h : ∃ t, (vrun hcF P F hk t).dec x ≠ none := ⟨t, hx⟩
  unfold dinf
  rw [dif_pos h]
  exact (dec_stable hcF P F hk (Nat.find_min' h hx) x (Nat.find_spec h)).symm

lemma hubOf_dinf (t : ℕ) (x : Nd M d) (hx : (vrun hcF P F hk t).dec x ≠ none) :
    hubOf (dinf hcF P F hk) x = hubOf (vrun hcF P F hk t).dec x := by
  simp only [hubOf, dinf_eq hcF P F hk t x hx]

/-- **The schedule of the play.** -/
noncomputable def σF : ℕ → Fin k × Bool := fun t => ev F hk t (vrun hcF P F hk t)

/-- **The play is the execution on the final graph.** -/
theorem agree (hF : F + 4 ≤ 2 * M) (hF1 : 1 ≤ F) (t : ℕ) :
    run (vnet hcF (dinf hcF P F hk)) .bh .home P (σF hcF P F hk) t = (vrun hcF P F hk t).cfg := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show step _ _ P (run _ _ _ P _ t) _ = (vstep hcF P F hk t (vrun hcF P F hk t)).cfg
    rw [ih]
    have hcfg : (vstep hcF P F hk t (vrun hcF P F hk t)).cfg =
        step (vnet hcF (departDec hcF P F (vrun hcF P F hk t).ph (vrun hcF P F hk t).dec
          (vrun hcF P F hk t).cfg (ev F hk t (vrun hcF P F hk t)))) .bh P
          (vrun hcF P F hk t).cfg (ev F hk t (vrun hcF P F hk t)) := by
      unfold vstep; simp only; split_ifs <;> rfl
    rw [hcfg]
    have hσ : σF hcF P F hk t = ev F hk t (vrun hcF P F hk t) := rfl
    rw [hσ]
    set st := vrun hcF P F hk t with hst
    have hI := inv_vrun hcF P F hk hF hF1 t
    rw [← hst] at hI
    apply step_congr
    · intro _ _; exact vnet_degree_indep hcF _ _ _
    · intro p he hs
      -- an arrival: no decision at this step
      have hdec : departDec hcF P F st.ph st.dec st.cfg (ev F hk t st) = st.dec :=
        departDec_of_not_here hcF P F st.ph st.dec st.cfg _ (by
          rintro ⟨-, h2⟩; rw [hs] at h2; cases h2)
      rw [hdec]
      set x := st.cfg.pos (ev F hk t st).1
      -- the two networks agree on this link
      have key : (vnet hcF (dinf hcF P F hk)).nbr x p = (vnet hcF st.dec).nbr x p ∧
          (vnet hcF (dinf hcF P F hk)).rev x p = (vnet hcF st.dec).rev x p := by
        by_cases hE : Ended F st.ph
        · have hall := hI.done_ hE
          have : dinf hcF P F hk = st.dec := funext fun y => dinf_eq hcF P F hk t y (hall y)
          rw [this]; exact ⟨rfl, rfl⟩
        · have hg := hI.game hE
          have hnb : ¬ Blocked F st.ph st.dec st.cfg (ev F hk t st).1 := by
            have := he; simp only [ev, decide_eq_true_eq] at this; exact this
          obtain ⟨-, hdr⟩ := hg.tr _ p hs
          have hfree : FreeMove st.ph x p.val ((vnet hcF st.dec).nbr x p) := by
            rcases hdr with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | h3
            · exact absurd ⟨hE, Or.inl ⟨p, hs, h1, by rw [yLab_eq]; exact h2⟩⟩ hnb
            · exact absurd ⟨hE, Or.inr ⟨p, hs, h1, h2⟩⟩ hnb
            · exact h3
          have hnbr : (vnet hcF (dinf hcF P F hk)).nbr x p = (vnet hcF st.dec).nbr x p := by
            apply vnet_nbr_congr
            by_cases hxc : ChordP x
            · by_cases hdx : st.dec x = none
              · right
                have hxo : openP st.ph x := by
                  rcases hg.pos _ with h1 | h1
                  · exact absurd hdx (hg.decK x hxc h1)
                  · exact h1
                by_contra hp0
                exact hg.lab0 _ p hs hxo hxc hp0 hdx
              · left; intro; exact hubOf_dinf hcF P F hk t x hdx
            · left; intro h; exact absurd h hxc
          refine ⟨hnbr, ?_⟩
          apply vnet_rev_congr hcF _ _ x p hnbr
          rw [hnbr]
          set z := (vnet hcF st.dec).nbr x p
          by_cases hzc : ChordP z
          · by_cases hdz : st.dec z = none
            · right
              have hzo : openP st.ph z := by
                rcases hfree.1 with h1 | h1
                · exact absurd hdz (hg.decK z hzc h1)
                · exact h1
              rcases hfree.2.1 hzo with h1 | ⟨hxo, h1⟩
              · obtain ⟨j, o, he', -, -⟩ := openP_cell hzo
                exact ⟨⟨_, j, o, he'⟩, h1⟩
              · exfalso
                have hx0 : 0 < off x := by
                  by_contra hx0
                  have := openP_inNd_zero hcF.hM hcF.hd hxo (by omega)
                  rw [← h1] at this; exact inK_not_openP this hzo
                exact hg.frontP _ hxo hx0 (h1 ▸ hdz)
            · left; intro; exact hubOf_dinf hcF P F hk t z hdz
          · left; intro h; exact absurd h hzc
      obtain ⟨h1, h2⟩ := key
      exact ⟨h1, h2, by rw [h1]⟩

end Limit

end MobilityMatters.Papers.Dobrev2006TimeLower
