module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.TowersEXDisjEXCount

@[expose] public section

/-!
# a complete set of Tower-Creation moves determines the no-towers-final origin [Flocchini2013Ring Sec. 3.3]

Subtask of hub task 3041 (FlocchiniTeams/ExploreMoveUnique.lean, `ex_players_unique`,
[Flocchini2013Ring] Algorithmica 65(3) 2013, Sec. 3.3-3.4 pp.15-18, Thm 3.3). See the brief.

Proof.  Let `S` be the sources of the complete selection `done` (`tcRest = []`: every
Tower-Creation player is a source of `done`).  By `final_blocks` and `fb_not_shorter` the blocks of a
no-towers-final `D` all have one size `m ≥ 9`; by `tg_shape` and `txc_mem` the sources are the
centre of each odd block and the two central robots of each even block.  Hence (`eu_core`) the
robots of `D` are exactly the nodes at ring distance at most `r = (m - 1) / 2` from `S`.  For the
same `S`, the `ρ`-neighbourhoods of `S` grow with `ρ`, and strictly while they are not the whole
ring (a neighbourhood equal to the next one is closed under a forward step, hence everything);
both origins have `k < n` robots, so their radii agree (`eu_rigid`) and `D = D'` on `0 … n - 1`.

| Item | Lean | Status | `#print axioms` |
|---|---|---|---|
| a final origin is the `r`-neighbourhood of its Tower-Creation sources | `eu_core` | PROVED | propext, Classical.choice, Quot.sound |
| the radius of a neighbourhood with `k < n` nodes is determined | `eu_rigid` | PROVED | propext, Classical.choice, Quot.sound |
| two final origins of k robots with the same complete set of Tower-Creation moves agree on the ring | `exu_origin` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- Forward steps compose on the ring of `n` nodes: moving `a` steps forward from `x` and then `b` steps forward equals moving `a + b` steps forward. Used in `eu_place`, `eu_core`, `eu_rigid` and `exu_origin` to merge consecutive forward moves. -/
theorem eu_fw_fw (n x a b : ℕ) : fw n (fw n x a) b = fw n x (a + b) := by
  unfold fw; rw [Nat.mod_add_mod, Nat.add_assoc]

/-- One forward step undoes one backward step: for `1 ≤ t < n`, going `t` steps backward from `s` and then one step forward is going `t - 1` steps backward. Used in `exu_origin` to show the neighbourhood of the sources is closed under growing the radius by one step. -/
theorem eu_fw_bw (n s t : ℕ) (ht1 : 1 ≤ t) (htn : t < n) :
    fw n (bw n s t) 1 = bw n s (t - 1) := by
  unfold fw bw
  rw [Nat.mod_eq_of_lt htn, Nat.mod_eq_of_lt (show t - 1 < n by omega), Nat.mod_add_mod]
  congr 1; omega

/-- Moving zero steps backward from a node `s < n` leaves it at `s`. Used in `exu_origin` for the radius-zero case of the backward neighbourhood step. -/
theorem eu_bw_zero (n s : ℕ) (hs : s < n) : bw n s 0 = s := by
  unfold bw; rw [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hs]

/-- Moving `a` steps forward from `P` and then `t ≤ a` steps backward (with `t < n`, `0 < n`) lands `a - t` steps forward from `P`. Used in `eu_place` and `eu_core` to express a backward offset inside a block as a forward offset from the block start. -/
theorem eu_bw_fw (n P a t : ℕ) (hn : 0 < n) (ht : t ≤ a) (htn : t < n) :
    bw n (fw n P a) t = fw n P (a - t) := by
  have : NeZero n := ⟨by omega⟩
  rw [fb_bw_cast n _ t htn, fb_fw_cast, fb_fw_cast, ZMod.natCast_zmod_val, Nat.cast_sub ht]
  congr 1; ring

theorem eu_place (n P c i ρ : ℕ) (hn : 0 < n) (hcn : c < n)
    (h1 : c ≤ i → i - c ≤ ρ) (h2 : i < c → c - i ≤ ρ) :
    ∃ t ≤ ρ, fw n P i = fw n (fw n P c) t ∨ fw n P i = bw n (fw n P c) t := by
  rcases Nat.lt_or_ge i c with h | h
  · refine ⟨c - i, h2 h, Or.inr ?_⟩
    rw [eu_bw_fw n P c (c - i) hn (by omega) (by omega), show c - (c - i) = i by omega]
  · refine ⟨i - c, h1 h, Or.inl ?_⟩
    rw [eu_fw_fw, show c + (i - c) = i by omega]

/-- The node `x` is within `ρ` steps of a source of `done`. -/
def euNear (n : ℕ) (done : List (ℕ × ℕ)) (ρ x : ℕ) : Prop :=
  ∃ s y, (s, y) ∈ done ∧ ∃ t ≤ ρ, (x = fw n s t ∨ x = bw n s t)

/-- A no-towers-final origin is the `r`-neighbourhood of the sources of a complete selection. -/
theorem eu_core (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (D : ℕ → ℕ) (hD : IsFinal n D) (hDsum : ∑ z ∈ Finset.range n, D z = k)
    (done : List (ℕ × ℕ)) (hsel : Selection n D done) (hrest : tcRest n D done = []) :
    ∃ r, r < n ∧ ∀ x < n, (0 < D x ↔ euNear n done r x) := by
  have hn : 0 < n := by omega
  obtain ⟨hKk, hd, hlen1, -, hbig, -⟩ := final_blocks n k hk hkn hc D hDsum hD
  obtain ⟨hlead, -⟩ := fb_kind n D hD.2
  have hK : 2 ≤ kk n D := by omega
  have hK0 : 0 < kk n D := by omega
  have hKn : kk n D < n := by omega
  have hd1 : dmin n D ≤ 1 := by omega
  obtain ⟨m0, hm0⟩ := fb_exists_false n D hK hKn hd
  have hsrc : ∀ q ∈ tcPlayers n D, ∃ y, (q.1, y) ∈ done := by
    intro q hq
    have h := List.filter_eq_nil_iff.1 hrest q hq
    simp at h
    obtain ⟨y, hy⟩ := h
    exact ⟨y, hy⟩
  obtain ⟨f0, hf0⟩ : ∃ f, f ∈ firsts n D := List.exists_mem_of_length_pos (by omega)
  obtain ⟨-, -, R0, hR0K, hbR0, -, -⟩ := fb_first_data n D hK m0 hm0 f0 hf0
  obtain ⟨m, hmdef⟩ : ∃ m, bsize n D f0 = m := ⟨_, rfl⟩
  have hsz : ∀ f ∈ firsts n D, bsize n D f = m := by
    intro f hf
    obtain ⟨-, -, r1, hr1, hb1, hall1, hfalse1⟩ := fb_first_data n D hK m0 hm0 f hf
    obtain ⟨-, -, r2, hr2, hb2, hall2, hfalse2⟩ := fb_first_data n D hK m0 hm0 f0 hf0
    have a := fb_not_shorter n D hD.1 hK hKn hd m0 hm0 hlead f f0 r1 r2 hf hf0 hr1 hall1
      hfalse1 hr2 hall2
    have b := fb_not_shorter n D hD.1 hK hKn hd m0 hm0 hlead f0 f r2 r1 hf0 hf hr2 hall2
      hfalse2 hr1 hall1
    omega
  have hm9 : 9 ≤ m := by have := hbig f0 hf0; omega
  refine ⟨(m - 1) / 2, by omega, ?_⟩
  intro x hx
  constructor
  · intro hx0
    have hxo : x ∈ occ n D := (mem_occ n D x).2 ⟨hx, hx0⟩
    obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hxo
    have hjK : j < kk n D := hj
    have hpj : pj n D j = x := by
      unfold pj; rw [Nat.mod_eq_of_lt hjK, exc_getD _ _ _ hj]; exact hjx
    obtain ⟨r0, hr0K, -, hall0, hf0'⟩ :=
      exc_tw_range (fun t => link n D (j + kk n D - 1 - t)) (kk n D) (exc_wit_bwd n D j m0 hjK hm0)
    have e1 := exc_mod2 (j + kk n D - r0) (kk n D) (by omega)
    obtain ⟨f, hfdef⟩ : ∃ f, f = (j + kk n D - r0) % kk n D := ⟨_, rfl⟩
    have hfK : f < kk n D := by rw [hfdef]; exact Nat.mod_lt _ hK0
    have hfl : link n D (f + kk n D - 1) = false := by
      rw [← hf0']; apply exc_link_congr
      have e2 := exc_mod2 (f + kk n D - 1) (kk n D) (by omega)
      have e3 := exc_mod2 (j + kk n D - 1 - r0) (kk n D) (by omega)
      omega
    have hf := exc_mem_firsts n D m0 hm0 f hfK hfl
    obtain ⟨-, -, R, hRK, hbR, hallR, hfalseR⟩ := fb_first_data n D hK m0 hm0 f hf
    have hr0R : r0 ≤ R := by
      by_contra hcon
      have h1 := hall0 (r0 - 1 - R) (by omega)
      have e : link n D (f + R) = link n D (j + kk n D - 1 - (r0 - 1 - R)) := by
        apply exc_link_congr
        have e2 := exc_mod2 (f + R) (kk n D) (by omega)
        have e3 := exc_mod2 (j + kk n D - 1 - (r0 - 1 - R)) (kk n D) (by omega)
        omega
      rw [e, h1] at hfalseR
      exact absurd hfalseR (by simp)
    have hpj2 : pj n D j = pj n D (f + r0) := by
      apply exc_pj_congr
      have e2 := exc_mod2 (f + r0) (kk n D) (by omega)
      rw [Nat.mod_eq_of_lt hjK]; omega
    have hrun := exc_run_pos n D hK hd1 f R hallR
    have hxr : x = fw n (pj n D f) r0 := by rw [← hpj, hpj2, hrun r0 hr0R]
    have hbs := hsz f hf
    rcases Nat.mod_two_eq_zero_or_one (bsize n D f) with hev | hod
    · obtain ⟨hA, hB⟩ := (txc_mem n D f hf).2 hev
      obtain ⟨yA, hyA⟩ := hsrc _ hA
      obtain ⟨yB, hyB⟩ := hsrc _ hB
      dsimp only at hyA hyB
      rw [exc_block_getD n D f (bsize n D f / 2 - 1) (by omega)] at hyA
      rw [exc_block_getD n D f (bsize n D f / 2) (by omega)] at hyB
      rcases Nat.lt_or_ge r0 (bsize n D f / 2) with hlt | hge
      · obtain ⟨t, ht, hxt⟩ := eu_place n (pj n D f) (bsize n D f / 2 - 1) r0 ((m - 1) / 2) hn
          (by omega) (fun h => by omega) (fun h => by omega)
        refine ⟨_, yA, hyA, t, ht, ?_⟩
        rw [hrun (bsize n D f / 2 - 1) (by omega), hxr]
        exact hxt
      · obtain ⟨t, ht, hxt⟩ := eu_place n (pj n D f) (bsize n D f / 2) r0 ((m - 1) / 2) hn
          (by omega) (fun h => by omega) (fun h => by omega)
        refine ⟨_, yB, hyB, t, ht, ?_⟩
        rw [hrun (bsize n D f / 2) (by omega), hxr]
        exact hxt
    · obtain ⟨y, hy⟩ := (txc_mem n D f hf).1 hod
      obtain ⟨y', hy'⟩ := hsrc _ hy
      dsimp only at hy'
      rw [exc_block_getD n D f (bsize n D f / 2) (by omega)] at hy'
      obtain ⟨t, ht, hxt⟩ := eu_place n (pj n D f) (bsize n D f / 2) r0 ((m - 1) / 2) hn
        (by omega) (fun h => by omega) (fun h => by omega)
      refine ⟨_, y', hy', t, ht, ?_⟩
      rw [hrun (bsize n D f / 2) (by omega), hxr]
      exact hxt
  · rintro ⟨s, y, hsy, t, ht, hxt⟩
    have hq : (s, y) ∈ tcPlayers n D := hsel.1.subset hsy
    obtain ⟨f, s', t', hfK, hfl, hlk, h1, -, hs', -, h9, hoff⟩ :=
      tg_shape n k hk hkn hc D hDsum hD (s, y) hq
    dsimp only at h1
    have hf := exc_mem_firsts n D m0 hm0 f hfK hfl
    have hbs := hsz f hf
    have hrun := exc_run_pos n D hK hd1 f (bsize n D f - 1) (fun t ht => hlk t (by omega))
    have hs : s = fw n (pj n D f) s' := by rw [h1, hrun s' (by omega)]
    have hi : ∃ i, i < bsize n D f ∧ x = fw n (pj n D f) i := by
      rcases hxt with hxt | hxt
      · refine ⟨s' + t, by omega, ?_⟩
        rw [hxt, hs, eu_fw_fw]
      · refine ⟨s' - t, by omega, ?_⟩
        rw [hxt, hs, eu_bw_fw n _ s' t hn (by omega) (by omega)]
    obtain ⟨i, hib, hxi⟩ := hi
    rw [hxi, ← hrun i (by omega)]
    exact (pj_occupied n D hK0 _).2

/-- Neighbourhoods of a fixed source set grow strictly until they fill the ring: two radii below
`n` whose neighbourhoods both have `k < n` nodes cannot differ. -/
theorem eu_rigid (n k : ℕ) (hkn : k < n) (hk0 : 0 < k) (P : ℕ → ℕ → Prop)
    [∀ ρ, DecidablePred (P ρ)]
    (hmono : ∀ ρ ρ' x, ρ ≤ ρ' → P ρ x → P ρ' x)
    (hstep : ∀ ρ x, ρ < n → x < n → P ρ x → P (ρ + 1) (fw n x 1))
    (ρ ρ' : ℕ) (hρ' : ρ' < n) (h : ((Finset.range n).filter (P ρ)).card = k)
    (h' : ((Finset.range n).filter (P ρ')).card = k) (hlt : ρ < ρ') : False := by
  have hn : 0 < n := by omega
  have hsub1 : (Finset.range n).filter (P ρ) ⊆ (Finset.range n).filter (P (ρ + 1)) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hmono _ _ _ (by omega) hx.2⟩
  have hsub2 : (Finset.range n).filter (P (ρ + 1)) ⊆ (Finset.range n).filter (P ρ') := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hmono _ _ _ (by omega) hx.2⟩
  have heq : (Finset.range n).filter (P ρ) = (Finset.range n).filter (P (ρ + 1)) :=
    Finset.eq_of_subset_of_card_le hsub1 (by have := Finset.card_le_card hsub2; omega)
  have hcl : ∀ x, x < n → P ρ x → P ρ (fw n x 1) := by
    intro x hx hP
    have hm : fw n x 1 ∈ (Finset.range n).filter (P (ρ + 1)) :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.mod_lt _ hn), hstep ρ x (by omega) hx hP⟩
    rw [← heq] at hm
    exact (Finset.mem_filter.1 hm).2
  obtain ⟨x0, hx0⟩ : ((Finset.range n).filter (P ρ)).Nonempty := Finset.card_pos.1 (by omega)
  rw [Finset.mem_filter, Finset.mem_range] at hx0
  have hall : ∀ t, P ρ (fw n x0 t) := by
    intro t
    induction t with
    | zero =>
      have e : fw n x0 0 = x0 := by unfold fw; rw [Nat.add_zero, Nat.mod_eq_of_lt hx0.1]
      rw [e]; exact hx0.2
    | succ t ih =>
      rw [← eu_fw_fw n x0 t 1]
      exact hcl _ (Nat.mod_lt _ hn) ih
  have hfull : (Finset.range n).filter (P ρ) = Finset.range n := by
    apply Finset.filter_true_of_mem
    intro x hx
    have hx := Finset.mem_range.1 hx
    have e : fw n x0 (x + n - x0) = x := by
      unfold fw
      rw [show x0 + (x + n - x0) = x + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    rw [← e]; exact hall _
  rw [hfull, Finset.card_range] at h
  omega

theorem exu_origin (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (D D' : ℕ → ℕ) (hD : IsFinal n D) (hD' : IsFinal n D')
    (hDsum : ∑ z ∈ Finset.range n, D z = k) (hDsum' : ∑ z ∈ Finset.range n, D' z = k)
    (done done' : List (ℕ × ℕ)) (hsel : Selection n D done) (hsel' : Selection n D' done')
    (hrest : tcRest n D done = []) (hrest' : tcRest n D' done' = [])
    (hmem : ∀ q, q ∈ done ↔ q ∈ done')
    : SameOn n D D' := by
  classical
  have hn : 0 < n := by omega
  obtain ⟨r, hrn, hr⟩ := eu_core n k hk hkn hc D hD hDsum done hsel hrest
  obtain ⟨r', hrn', hr'⟩ := eu_core n k hk hkn hc D' hD' hDsum' done' hsel' hrest'
  have hr'' : ∀ x < n, (0 < D' x ↔ euNear n done r' x) := by
    intro x hx; rw [hr' x hx]; unfold euNear; simp only [hmem]
  have hcard : ∀ (E : ℕ → ℕ), (∀ x < n, E x ≤ 1) → ∑ z ∈ Finset.range n, E z = k →
      ((Finset.range n).filter (fun x => 0 < E x)).card = k := by
    intro E hE hs
    rw [← hs, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro x hx
    have := hE x (Finset.mem_range.1 hx)
    split_ifs with h <;> omega
  have hc1 : ((Finset.range n).filter (euNear n done r)).card = k := by
    have e : (Finset.range n).filter (euNear n done r) = (Finset.range n).filter (fun x => 0 < D x) :=
      Finset.filter_congr (fun x hx => (hr x (Finset.mem_range.1 hx)).symm)
    rw [e]; exact hcard D hD.1 hDsum
  have hc2 : ((Finset.range n).filter (euNear n done r')).card = k := by
    have e : (Finset.range n).filter (euNear n done r') = (Finset.range n).filter (fun x => 0 < D' x) :=
      Finset.filter_congr (fun x hx => (hr'' x (Finset.mem_range.1 hx)).symm)
    rw [e]; exact hcard D' hD'.1 hDsum'
  have hsn : ∀ s y, (s, y) ∈ done → s < n := fun s y h =>
    ((mem_occ n D s).1 (exc_players n D hn (s, y) (hsel.1.subset h)).1).1
  have hmono : ∀ ρ ρ' x, ρ ≤ ρ' → euNear n done ρ x → euNear n done ρ' x := by
    rintro ρ ρ' x hle ⟨s, y, h, t, ht, hx⟩
    exact ⟨s, y, h, t, le_trans ht hle, hx⟩
  have hstep : ∀ ρ x, ρ < n → x < n → euNear n done ρ x → euNear n done (ρ + 1) (fw n x 1) := by
    rintro ρ x hρ hx ⟨s, y, h, t, ht, hx'⟩
    rcases hx' with rfl | rfl
    · exact ⟨s, y, h, t + 1, by omega, Or.inl (eu_fw_fw n s t 1)⟩
    · rcases Nat.eq_zero_or_pos t with rfl | htp
      · refine ⟨s, y, h, 1, by omega, Or.inl ?_⟩
        rw [eu_bw_zero n s (hsn s y h)]
      · exact ⟨s, y, h, t - 1, by omega, Or.inr (eu_fw_bw n s t htp (by omega))⟩
  have hrr : r = r' := by
    rcases lt_trichotomy r r' with h | h | h
    · exact (eu_rigid n k hkn (by omega) (euNear n done) hmono hstep r r' hrn' hc1 hc2 h).elim
    · exact h
    · exact (eu_rigid n k hkn (by omega) (euNear n done) hmono hstep r' r hrn hc2 hc1 h).elim
  subst hrr
  intro x hx
  have c := (hr x hx).trans (hr'' x hx).symm
  have a1 := hD.1 x hx
  have a2 := hD'.1 x hx
  rcases Nat.eq_zero_or_pos (D x) with h0 | h0
  · have : ¬ 0 < D' x := fun h' => by have := c.2 h'; omega
    omega
  · have := c.1 h0
    omega

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
