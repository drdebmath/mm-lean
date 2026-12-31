module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolMapTermTest

@[expose] public section

/-!
# Dobrev token protocol: an open correct map has an unexplored port not leading to the black hole (hub #3220 split)

Source: Dobrev, Flocchini, Královič, Santoro, *Exploring an unknown dangerous graph using tokens*, TCS 472 (2013), proof of Lemma 16 (p. 43, par. 4: "due to the 2-connectivity"), with the termination test of Alg. 1 (p. 32). Pure graph lemma: no protocol. Piece of `dobrev_stuck_home_informed` (hub #3220).

| source | Lean name | status |
|---|---|---|
| p. 43 Lemma 16 par. 4: a correct map failing the termination test has an unexplored port of a map node not leading to Bh (2-connectivity, `w.twoConnected`; at most `Δ` ports lead to Bh, `PortGraph.nbr_inj`) | `dobrev_open_map_free_port` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolDeadlock
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation TokensProtocolMapTermTest

/-- (Lemma 16 proof, p. 43, par. 4.) If the local map `mp` embeds by `φ` into the graph without the black hole
and fails the termination test, some map node has an unexplored port (tag `0`, below the degree) whose link does not lead to the black hole. -/
theorem dobrev_open_map_free_port (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    {mp : List NodeRec} {φ : ℕ → Fin w.n} (hφ : MapEmbeds w b mp φ) (hpos : 0 < mp.length)
    (hopen : ¬ (mp.length + 1 = w.n ∧ count0 mp ≤ delta w)) :
    ∃ x, x < mp.length ∧ ∃ p : Fin w.D, p.val < w.G.degree (φ x) ∧ portTag mp x p.val = 0 ∧
      w.G.nbr (φ x) p ≠ b := by
  classical
  obtain ⟨hφ0, hφb, hφinj, hφdeg, hφport⟩ := hφ
  by_contra hcon
  -- every unexplored port of a map node would lead to the black hole
  have H : ∀ x, x < mp.length → ∀ p : Fin w.D, p.val < w.G.degree (φ x) →
      portTag mp x p.val = 0 → w.G.nbr (φ x) p = b := by
    intro x hx p hp ht
    by_contra hne
    exact hcon ⟨x, hx, p, hp, ht, hne⟩
  -- so every link of a map node leads to the black hole or to a map node
  have K : ∀ x, x < mp.length → ∀ p : Fin w.D, p.val < w.G.degree (φ x) →
      w.G.nbr (φ x) p = b ∨ ∃ y, y < mp.length ∧ φ y = w.G.nbr (φ x) p := by
    intro x hx p hp
    by_cases ht : portTag mp x p.val = 0
    · exact Or.inl (H x hx p hp ht)
    · obtain ⟨h1, h2, -, -⟩ := hφport x hx p hp ht
      exact Or.inr ⟨_, h1, h2⟩
  -- 2-connectivity: the map covers every node but the black hole
  have hA : mp.length + 1 = w.n := by
    let S : Finset (Fin w.n) := insert b ((Finset.range mp.length).image φ)
    have hS : S.card = mp.length + 1 := by
      rw [Finset.card_insert_of_notMem, Finset.card_image_of_injOn, Finset.card_range]
      · intro x hx y hy hxy
        exact hφinj x y (by simpa using hx) (by simpa using hy) hxy
      · simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
        intro x hx h
        exact hφb x hx h
    have hle := Finset.card_le_univ S
    rw [Fintype.card_fin] at hle
    by_contra hne
    have hlt : S.card < w.n := by omega
    obtain ⟨y, hy⟩ : ∃ y, y ∉ S := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      have hSu : S = Finset.univ := Finset.eq_univ_of_forall hall
      rw [hSu, Finset.card_univ, Fintype.card_fin] at hlt
      exact lt_irrefl _ hlt
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_range, not_or, not_exists,
      not_and] at hy
    obtain ⟨hyb, hyφ⟩ := hy
    have hr := w.twoConnected.2 b w.h y (Ne.symm hb) hyb
    have hreach : ∀ c, Relation.ReflTransGen
        (fun a c => a ≠ b ∧ c ≠ b ∧ Adj w.G a c) w.h c → ∃ x, x < mp.length ∧ φ x = c := by
      intro c hc
      induction hc with
      | refl => exact ⟨0, hpos, hφ0⟩
      | tail _ hac ih =>
        obtain ⟨x, hx, rfl⟩ := ih
        obtain ⟨_, hcb, p, hp, rfl⟩ := hac
        rcases K x hx p hp with h | h
        · exact absurd h hcb
        · exact h
    obtain ⟨x, hx, hxy⟩ := hreach y hr
    exact hyφ x hx hxy
  -- at most `deg b ≤ Δ` unexplored ports, since all of them lead to the black hole
  have hB : count0 mp ≤ delta w := by
    let Z0 : Finset (Σ _ : ℕ, ℕ) := (Finset.range mp.length).sigma (fun x =>
      (Finset.range (nodeAt mp x).ports.length).filter
        (fun i => decide (((nodeAt mp x).ports.getD i (0, 0, 0)).1 = 0) = true))
    have h2 : Z0.card = count0 mp := by
      rw [Finset.card_sigma, count0, list_sum_map_eq _ _ default]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [list_filter_length_eq _ _ (0, 0, 0)]
      rfl
    have hmem : ∀ s ∈ Z0, s.1 < mp.length ∧ ∃ h : s.2 < w.D,
        s.2 < w.G.degree (φ s.1) ∧ w.G.nbr (φ s.1) ⟨s.2, h⟩ = b := by
      intro s hs
      simp only [Z0, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
        decide_eq_true_eq] at hs
      obtain ⟨hx, hi, ht⟩ := hs
      rw [(hφdeg _ hx).2, (hφdeg _ hx).1] at hi
      have hD : s.2 < w.D := lt_of_lt_of_le hi (w.G.degree_le _)
      exact ⟨hx, hD, hi, H _ hx ⟨s.2, hD⟩ hi ht⟩
    let f : (Σ _ : ℕ, ℕ) → ℕ := fun s =>
      if h : s.2 < w.D then (w.G.rev (φ s.1) ⟨s.2, h⟩).val else 0
    have hcard : Z0.card ≤ (Finset.range (w.G.degree b)).card := by
      apply Finset.card_le_card_of_injOn f
      · intro s hs
        obtain ⟨_, hD, hi, hnb⟩ := hmem s hs
        have hv := w.G.rev_valid (φ s.1) ⟨s.2, hD⟩ hi
        rw [hnb] at hv
        simp only [Finset.mem_coe, Finset.mem_range, f, hD, ↓reduceDIte]
        exact hv
      · rintro ⟨x, i⟩ hs ⟨x', i'⟩ hs' hss
        obtain ⟨hx, hD, hi, hnb⟩ := hmem _ hs
        obtain ⟨hx', hD', hi', hnb'⟩ := hmem _ hs'
        dsimp only at hx hD hi hnb hx' hD' hi' hnb'
        simp only [f, hD, hD', ↓reduceDIte] at hss
        have hr : w.G.rev (φ x) ⟨i, hD⟩ = w.G.rev (φ x') ⟨i', hD'⟩ := Fin.ext hss
        have e1 := w.G.rev_spec (φ x) ⟨i, hD⟩ hi
        have e2 := w.G.rev_spec (φ x') ⟨i', hD'⟩ hi'
        rw [hnb] at e1
        rw [hnb', ← hr, e1] at e2
        have hxx : x = x' := hφinj _ _ hx hx' e2
        subst hxx
        have hii : i = i' := by
          by_contra hne
          apply w.G.nbr_inj (φ x) ⟨i, hD⟩ ⟨i', hD'⟩ hi hi' (fun h => hne (congrArg Fin.val h))
          rw [hnb, hnb']
        subst hii
        rfl
    have hbd : w.G.degree b ≤ delta w := Finset.le_sup (f := w.G.degree) (Finset.mem_univ b)
    rw [Finset.card_range] at hcard
    omega
  exact hopen ⟨hA, hB⟩

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolDeadlock
