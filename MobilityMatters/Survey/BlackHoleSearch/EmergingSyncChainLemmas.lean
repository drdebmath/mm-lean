module

public import MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainProto

@[expose] public section

/-!
# Four agents and the cautious chain movement: shared helpers (hub task 489)

The generic lemmas of the `emerging-sync` chain proofs, one copy shared by
`EmergingSyncChainBack` (hub task 473), `EmergingSyncChainFront` (472, through `Back`),
`EmergingSyncChainStep` (459) and `EmergingSyncChainElim` (460), which used to repeat them.  No
new mathematics: the rule `step` keeps the identifier, every active agent carries its own
identifier, a watcher finds its prober iff it is active on its node, and the walk `wk` ruled by
the offsets ([Kaur2026Black] §3 p. 19) moves through valid ports with entry ports leading back.

| source | Lean name | status |
|---|---|---|
| (glue) the rule `step` keeps the identifier; the result of an agent through its state | `step_id`, `res_chain`, `res_dec` | PROVED |
| (glue) every active agent carries its identifier; a watcher finds its prober iff it is active on its node | `ids_ok`, `find_unique`, `find_mate` | PROVED |
| (glue) the walk: one step, valid ports, entry ports lead back; `rev` is an involution on valid ports | `wk_succ_eq`, `pw_lt`, `pw_ltD`, `entry_lt`, `nbr_entry'`, `nbr_pw`, `rev_rev` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainLemmas

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Papers.BlackHoleSyncModel MobilityMatters.Papers.BlackHoleEmerging
open MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainProto

/-! ### The rule `step` and the identifiers -/

/-- The rule `step` keeps the identifier. -/
theorem step_id (L : List ℕ) (s : EmergingSyncChainProto.St) (deg e : ℕ)
    (ms : List EmergingSyncChainProto.St) :
    (EmergingSyncChainProto.step L s deg e ms).1.id = s.id := by
  unfold EmergingSyncChainProto.step
  by_cases h0 : s.t = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]; split <;> rfl
  rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
  by_cases hf : s.front = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hf)]
    by_cases hi : s.id % 2 = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hi)]; split_ifs <;> rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hi)]; split_ifs <;> (try split) <;> rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hf)]
    by_cases hi : s.id % 2 = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hi)]; split_ifs <;> rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hi)]
      split_ifs <;> (try split) <;> (try split_ifs) <;> rfl

/-- The result of an agent under the protocol, through its state. -/
theorem res_chain {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (L : List ℕ)
    (c : SConfig V ℕ ℕ D 4) (j : Fin 4) (s : EmergingSyncChainProto.St)
    (hs : c.state j = enc s) :
    res (net G) (chainProto L D) c j =
      (enc (EmergingSyncChainProto.step L s (G.degree (c.pos j)) (((c.entry j).map Fin.val).getD 0)
          ((mateIds c j).map (fun m => dec (c.state m)))).1, c.board (c.pos j),
        toAct (EmergingSyncChainProto.step L s (G.degree (c.pos j))
          (((c.entry j).map Fin.val).getD 0)
          ((mateIds c j).map (fun m => dec (c.state m)))).2) := by
  simp [res, sview, chainProto, hs, net, List.map_map, Function.comp_def]

/-- The new state of an agent under the protocol, through the decoded state. -/
theorem res_dec {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (L : List ℕ)
    (c : SConfig V ℕ ℕ D 4) (j : Fin 4) :
    (res (net G) (chainProto L D) c j).1 =
      enc (EmergingSyncChainProto.step L (dec (c.state j)) (G.degree (c.pos j))
        (((c.entry j).map Fin.val).getD 0) ((mateIds c j).map (fun m => dec (c.state m)))).1 := by
  simp [res, sview, chainProto, net, List.map_map, Function.comp_def]

/-- Every active agent carries its own identifier. -/
theorem ids_ok {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (u : V) (t₀ : ℕ) (h : V)
    (L : List ℕ) : ∀ t (k : Fin 4),
      (erun (k := 4) (net G) u t₀ h (chainProto L D) t).status k = .here →
      (dec ((erun (k := 4) (net G) u t₀ h (chainProto L D) t).state k)).id = k.val := by
  intro t
  induction t with
  | zero => intro k _; simp [erun, brun, Papers.BlackHoleSyncModel.init, chainProto]
  | succ t ih =>
    intro k hk
    have hk0 := here_of_eround _ _ _ _ k hk
    have hst : (erun (k := 4) (net G) u t₀ h (chainProto L D) (t + 1)).state k =
        (res (net G) (chainProto L D) (erun (k := 4) (net G) u t₀ h (chainProto L D) t) k).1 := by
      show (eround _ _ _ _).state k = _
      simp only [eround, hk0, ite_true]; rfl
    rw [hst, res_dec, dec_enc, step_id]
    exact ih k hk0

/-- `find?` returns the only element satisfying the predicate. -/
theorem find_unique {α : Type*} (P : α → Bool) (a : α) :
    ∀ l : List α, a ∈ l → P a = true → (∀ x ∈ l, P x = true → x = a) → l.find? P = some a := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons y l ih =>
    intro ha hPa huniq
    by_cases hy : P y = true
    · rw [List.find?_cons_of_pos hy, huniq y (by simp) hy]
    · rw [List.find?_cons_of_neg hy]
      rcases List.mem_cons.1 ha with rfl | ha'
      · exact absurd hPa hy
      · exact ih ha' hPa (fun x hx hPx => huniq x (by simp [hx]) hPx)

/-- The watcher `b` finds its mate `p` among the active agents at its node iff `p` is active
there. -/
theorem find_mate {V : Type*} [DecidableEq V] {D : ℕ} (c : SConfig V ℕ ℕ D 4)
    (hid : ∀ k, c.status k = .here → (dec (c.state k)).id = k.val) (b p : Fin 4)
    (hp : p.val = mate b.val) (hpb : p ≠ b) :
    ((mateIds c b).map (fun m => dec (c.state m))).find? (fun m => decide (m.id = mate b.val)) =
      if c.status p = .here ∧ c.pos p = c.pos b then some (dec (c.state p)) else none := by
  have hmem : ∀ k, k ∈ mateIds c b ↔ (k ≠ b ∧ c.status k = .here ∧ c.pos k = c.pos b) := by
    intro k; simp [mateIds]
  have key : ∀ k ∈ mateIds c b, (dec (c.state k)).id = mate b.val → k = p := by
    intro k hk hki
    have := (hmem k).1 hk
    rw [hid k this.2.1] at hki
    exact Fin.ext (hki.trans hp.symm)
  split_ifs with hc
  · apply find_unique
    · exact List.mem_map.2 ⟨p, (hmem p).2 ⟨hpb, hc⟩, rfl⟩
    · simp [hid p hc.1, hp]
    · intro x hx hPx
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
      rw [key k hk (by simpa using hPx)]
  · apply List.find?_eq_none.2
    intro x hx hPx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    have hkp := key k hk (by simpa using hPx)
    subst hkp
    exact hc ⟨((hmem _).1 hk).2.1, ((hmem _).1 hk).2.2⟩

/-! ### The walk -/

/-- One step of the walk. -/
theorem wk_succ_eq {V : Type*} {D : ℕ} (G : PortGraph V D) (hdeg : ∀ x, 0 < G.degree x) (h : V)
    (L : List ℕ) (j : ℕ) (hD : pw G h L j < D) :
    wk G h L (j + 1) = (G.nbr (wk G h L j).1 ⟨pw G h L j, hD⟩,
      (G.rev (wk G h L j).1 ⟨pw G h L j, hD⟩).val) := by
  simp [wk, EmergingSyncUxs.uxsStep, EmergingSyncUxsCover.cstep, hdeg, pw]

/-- The port `pw j` is a port of `v_j`. -/
theorem pw_lt {V : Type*} {D : ℕ} (G : PortGraph V D) (hdeg : ∀ x, 0 < G.degree x) (h : V)
    (L : List ℕ) (j : ℕ) : pw G h L j < G.degree (wk G h L j).1 := Nat.mod_lt _ (hdeg _)

/-- The port `pw j` is below the bound `D`. -/
theorem pw_ltD {V : Type*} {D : ℕ} (G : PortGraph V D) (hdeg : ∀ x, 0 < G.degree x) (h : V)
    (L : List ℕ) (j : ℕ) : pw G h L j < D := lt_of_lt_of_le (pw_lt G hdeg h L j) (G.degree_le _)

/-- The entry port `e_{j+1}` is a port of `v_{j+1}`. -/
theorem entry_lt {V : Type*} {D : ℕ} (G : PortGraph V D) (hdeg : ∀ x, 0 < G.degree x) (h : V)
    (L : List ℕ) (j : ℕ) : (wk G h L (j + 1)).2 < G.degree (wk G h L (j + 1)).1 := by
  rw [wk_succ_eq G hdeg h L j (pw_ltD G hdeg h L j)]
  exact G.rev_valid _ _ (pw_lt G hdeg h L j)

/-- The entry port of `v_{j+1}` leads back to `v_j`. -/
theorem nbr_entry' {V : Type*} {D : ℕ} (G : PortGraph V D) (hdeg : ∀ x, 0 < G.degree x) (h : V)
    (L : List ℕ) (j : ℕ) (hD : (wk G h L (j + 1)).2 < D) :
    G.nbr (wk G h L (j + 1)).1 ⟨(wk G h L (j + 1)).2, hD⟩ = (wk G h L j).1 := by
  have e := wk_succ_eq G hdeg h L j (pw_ltD G hdeg h L j)
  have hs := G.rev_spec (wk G h L j).1 ⟨_, pw_ltD G hdeg h L j⟩ (pw_lt G hdeg h L j)
  have h1 : (wk G h L (j + 1)).1 = G.nbr (wk G h L j).1 ⟨pw G h L j, pw_ltD G hdeg h L j⟩ := by
    rw [e]
  have h2 : (⟨(wk G h L (j + 1)).2, hD⟩ : Fin D) =
      G.rev (wk G h L j).1 ⟨pw G h L j, pw_ltD G hdeg h L j⟩ := by
    apply Fin.ext; simp only; rw [e]
  rw [h2, h1]; exact hs

/-- The port `pw j` leads from `v_j` to `v_{j+1}`. -/
theorem nbr_pw {V : Type*} {D : ℕ} (G : PortGraph V D) (hdeg : ∀ x, 0 < G.degree x) (h : V)
    (L : List ℕ) (j : ℕ) (hD : pw G h L j < D) :
    G.nbr (wk G h L j).1 ⟨pw G h L j, hD⟩ = (wk G h L (j + 1)).1 := by
  simp [wk, EmergingSyncUxs.uxsStep, EmergingSyncUxsCover.cstep, hdeg, pw]

/-- `rev` is an involution on valid ports. -/
theorem rev_rev {V : Type*} {D : ℕ} (G : PortGraph V D) (x : V) (p : Fin D)
    (hp : p.val < G.degree x) : G.rev (G.nbr x p) (G.rev x p) = p := by
  have hv := G.rev_valid x p hp
  have hs := G.rev_spec x p hp
  have hv2 := G.rev_valid _ _ hv
  have hs2 := G.rev_spec _ _ hv
  rw [hs] at hv2 hs2
  by_contra hne
  exact G.nbr_inj x _ p hv2 hp hne hs2

end MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainLemmas
