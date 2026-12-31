module

public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitDefs

@[expose] public section

/-!
# bfs-agents / dispersed: the success broadcast of S4 reaches every agent (GuessVisitSafeWave.lean, gv_wave) (piece of hub task 3176)

Let a stamped root `r` meet the success condition at the start `k₀ = ph Φ + gvE3` of S4 of an active
phase (the hypotheses of `GvSuccess`). By `GvSuccess` every agent fits, is stamped `ph + 1` with id
`labels r`, has depth `< gvT B` and no flag; by `hInv` (`gv_inv`) no agent has decided in phase
`ph` yet; by `GvStamp` the parent ports form trees towards `r` (depth one less behind the parent
port; depth `0` only at `r`, labels distinct). Induction on `t ≤ gvT B`: in round `k₀ + t` an agent of
depth `≥ t` still has its state of round `k₀` (it visits its parent, which is not at home or not
decided), and an agent of depth `< t` holds the flag, decision `2` stamped `ph + 1`, the root's
counts and its parent port of round `k₀` (the root decides in round `k₀`; an agent of depth `d + 1`
copies its parent, frozen at home, in round `k₀ + d + 1`). At `t = gvT B` (offset `gvE4`) every agent
is reached.

| source | Lean name | status |
|---|---|---|
| broadcast of the success decision (S4, Alg. 6) | `gv_wave` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- If the condition `c` holds, `if c then a else b` equals `a`. -/
theorem gvWave_ite_pos {α : Sort _} {c : Prop} [Decidable c] (h : c) {a b : α} :
    (if c then a else b) = a := by simp [h]

/-- If the condition `c` fails, `if c then a else b` equals `b`. -/
theorem gvWave_ite_neg {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) {a b : α} :
    (if c then a else b) = b := by simp [h]

/-- Setting the clock of a state `x` to the value it already has leaves `x` unchanged. -/
theorem gvWave_with_clk {x : GvState} {c : ℕ} (h : x.clk = c) : { x with clk := c } = x := by
  subst h; rfl

/-- If robot `j` has no arrival (`vArr = none`, it stays at home), its location is its start node. -/
theorem gvWave_loc_none (P : VProg) (w : GraphAgentInstance) (s : Fin w.team → ℕ)
    (j : Fin w.team) (h : vArr P w s j = none) : vLoc P w s j = w.start j := by
  unfold vArr at h
  unfold vLoc
  cases hp : vPort P w s j with
  | none => rfl
  | some p => rw [hp] at h; simp at h

/-- If `gvHost` of the observation of robot `i` returns `h`, then `h` is the pair (label, state) of another robot `j ≠ i` that is at home (no arrival) at the same node as `i`. -/
theorem gvWave_host_eq (P : VProg) (w : GraphAgentInstance) (s : Fin w.team → ℕ)
    (i : Fin w.team) {h : ℕ × ℕ} (hh : gvHost (vObs P w s i) = some h) :
    ∃ j, j ≠ i ∧ vArr P w s j = none ∧ vLoc P w s j = vLoc P w s i ∧
      h = (w.labels j, s j) := by
  unfold gvHost at hh
  have hm : h ∈ ((vObs P w s i).filter fun o => o.2.2 = none).map
      (fun o => (o.1, o.2.1)) := by
    rw [← Multiset.mem_toList]
    obtain ⟨tl, htl⟩ := List.head?_eq_some_iff.mp hh
    rw [htl]
    exact List.mem_cons_self
  simp only [vObs, Multiset.mem_map, Multiset.mem_filter, Finset.mem_val, Finset.mem_filter,
    Finset.mem_univ, true_and] at hm
  obtain ⟨o, ⟨⟨j, ⟨hji, hloc⟩, rfl⟩, hnone⟩, rfl⟩ := hm
  exact ⟨j, hji, hnone, hloc, rfl⟩

/-- If another robot `j ≠ i` is at home (no arrival) at the node of robot `i`, then the observation of `i` contains a host: `gvHost` returns some `h`. -/
theorem gvWave_host_exists (P : VProg) (w : GraphAgentInstance) (s : Fin w.team → ℕ)
    (i j : Fin w.team) (hji : j ≠ i) (hn : vArr P w s j = none)
    (hl : vLoc P w s j = vLoc P w s i) : ∃ h, gvHost (vObs P w s i) = some h := by
  unfold gvHost
  have hm : (w.labels j, s j) ∈ ((vObs P w s i).filter fun o => o.2.2 = none).map
      (fun o => (o.1, o.2.1)) := by
    simp only [vObs, Multiset.mem_map, Multiset.mem_filter, Finset.mem_val, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨_, ⟨⟨j, ⟨hji, hl⟩, rfl⟩, hn⟩, rfl⟩
  rw [← Multiset.mem_toList] at hm
  revert hm
  generalize (((vObs P w s i).filter fun o => o.2.2 = none).map
      (fun o => (o.1, o.2.1))).toList = l
  intro hm
  cases l with
  | nil => simp at hm
  | cons a t => exact ⟨a, rfl⟩

/-- The only possible host at the home node of `j` is `j`. -/
theorem gvWave_host_at (P : VProg) (w : GraphAgentInstance) (hinj : Function.Injective w.start)
    (s : Fin w.team → ℕ) (i j : Fin w.team) (hl : vLoc P w s i = w.start j) {h : ℕ × ℕ}
    (hh : gvHost (vObs P w s i) = some h) : h = (w.labels j, s j) := by
  obtain ⟨j', -, hn, hl', rfl⟩ := gvWave_host_eq P w s i hh
  have : w.start j' = w.start j := by rw [← gvWave_loc_none P w s j' hn, hl', hl]
  rw [hinj this]

/-- If `gvHostSt L obs` returns `some h`, then `gvHost obs` returns `some h'` with the same label, and `h` is `(h'.1, gvView h'.2)`: the host's record decoded from the raw observation `h'`. -/
theorem gvWave_hostSt {L : ℕ} {obs : Multiset (ℕ × ℕ × Option ℕ)} {h : ℕ × GvState}
    (hh : gvHostSt L obs = some h) : ∃ h', gvHost obs = some h' ∧ h = (h'.1, gvView h'.2) := by
  unfold gvHostSt at hh
  cases hg : gvHost obs with
  | none => rw [hg] at hh; simp at hh
  | some h' =>
    rw [hg] at hh
    simp only [Option.bind] at hh
    split_ifs at hh with hlt
    exact ⟨h', rfl, (Option.some_inj.mp hh).symm⟩

/-- A root (`x.par = none`) stamped for phase `st` (`x.fst = st`, `x.dst ≠ st`) meeting the success conditions (`x.done = true`, `x.aopen = false`, `x.cnt < x.B`, `x.sdeg < x.B * x.B`) decides in `gvS4`: it sets `dst := st`, `dec := 2` and `ok := true`, leaving all other fields unchanged. -/
theorem gvWave_S4_root {x : GvState} {st : ℕ} {me : Option ℕ}
    {obs : Multiset (ℕ × ℕ × Option ℕ)} (hf : x.fst = st) (hd : x.dst ≠ st)
    (hp : x.par = none) (h4 : x.done = true) (h5 : x.aopen = false) (h6 : x.cnt < x.B)
    (h7 : x.sdeg < x.B * x.B) :
    gvS4 x st me obs = { x with dst := st, dec := 2, ok := true } := by
  unfold gvS4
  rw [gvWave_ite_pos ⟨hf, hd⟩]
  simp only [hp]
  rw [gvWave_ite_pos ⟨h4, h5, h6, h7⟩]

/-- A non-root (`x.par = some q`) stamped for phase `st` (`x.fst = st`, `x.dst ≠ st`) that has arrived (`me = some m`) and sees a host state `h` through `gvHostSt x.L obs` with `h.2.dst = st` and `h.2.dec = 2` copies the success decision in `gvS4`: it sets `dst := st`, `dec := 2`, `ok := true` and takes `cnt`, `sdeg`, `mdeg` and `mlab` from `h.2`. -/
theorem gvWave_S4_copy {x : GvState} {st q m : ℕ}
    {obs : Multiset (ℕ × ℕ × Option ℕ)} {h : ℕ × GvState} (hf : x.fst = st) (hd : x.dst ≠ st)
    (hp : x.par = some q) (hh : gvHostSt x.L obs = some h) (hhd : h.2.dst = st)
    (hhc : h.2.dec = 2) :
    gvS4 x st (some m) obs =
      { x with
        dst := st, dec := 2, ok := true, cnt := h.2.cnt, sdeg := h.2.sdeg,
        mdeg := h.2.mdeg, mlab := h.2.mlab } := by
  unfold gvS4
  rw [gvWave_ite_pos ⟨hf, hd⟩]
  simp only [hp, hh]
  rw [gvWave_ite_pos hhd, gvWave_ite_pos hhc]

/-- A non-root (`x.par = some q`) whose every host state obtainable through `gvHostSt x.L obs` has `dst ≠ st` is left unchanged by `gvS4`, for every `st` and arrival `me`: the broadcast has not reached it yet. -/
theorem gvWave_S4_wait {x : GvState} {st q : ℕ} {me : Option ℕ}
    {obs : Multiset (ℕ × ℕ × Option ℕ)} (hp : x.par = some q)
    (hh : ∀ h, gvHostSt x.L obs = some h → h.2.dst ≠ st) : gvS4 x st me obs = x := by
  unfold gvS4
  by_cases hc : x.fst = st ∧ x.dst ≠ st
  · rw [gvWave_ite_pos hc]
    simp only [hp]
    cases me with
    | none => rfl
    | some m =>
      cases hs : gvHostSt x.L obs with
      | none => rfl
      | some h =>
        simp only
        rw [gvWave_ite_neg (hh h hs)]
  · rw [gvWave_ite_neg hc]

/-- One macro round of an active agent in the broadcast stage `S4`. -/
theorem gvWave_step {w : GraphAgentInstance} {L B k ph t : ℕ} (i : Fin w.team) (x : GvState)
    (hx : gvSt w L B k i = x) (hxL : x.L = L) (hxB : x.B = B) (hok : x.ok = false)
    (hclk : x.clk = k) (hl : w.labels i < 2 ^ L) (hfit : gvFit L B) (hdiv : k / gvPhi B = ph)
    (hmod : k % gvPhi B = gvE3 L B + t) (ht : t < gvT B) (hph : ph < gvP B) :
    gvSt w L B (k + 1) i = { gvS4 x (ph + 1) (vArr gvProg w (gvRun w L B k) i)
      (vObs gvProg w (gvRun w L B k) i) with clk := k + 1 } := by
  have hv : gvView (gvRun w L B k i) = x := hx
  show gvView (gvUpd (w.G.degree (w.start i)) (w.labels i) (gvRun w L B k i)
    (vArr gvProg w (gvRun w L B k) i) (vObs gvProg w (gvRun w L B k) i)) = _
  have hon : gvOn x = true := by
    simp only [gvOn, hxL, hxB, hclk, hdiv, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hfit, hph⟩
  have hst : gvStage (w.G.degree (w.start i)) (w.labels i) x (vArr gvProg w (gvRun w L B k) i)
      (vObs gvProg w (gvRun w L B k) i) =
      gvS4 x (ph + 1) (vArr gvProg w (gvRun w L B k) i) (vObs gvProg w (gvRun w L B k) i) := by
    have h3 : gvT B ≤ gvE3 L B := by unfold gvE3 gvE2; omega
    have h4 : gvE3 L B + t < gvE4 L B := by unfold gvE4; omega
    have h2 : gvE2 L B ≤ gvE3 L B := by unfold gvE3; omega
    unfold gvStage
    simp only [hxB, hxL, hclk, hmod, hdiv]
    rw [gvWave_ite_neg (by omega), gvWave_ite_neg (by omega), gvWave_ite_neg (by omega), gvWave_ite_pos h4]
  unfold gvUpd
  rw [hv, gvWave_ite_pos ⟨by rw [hxL]; exact hl, hok⟩, gvWave_ite_pos hon, gvView_gvCode, hst, hclk]

/-- The port visited by an active agent in the broadcast stage `S4`: its parent port. -/
theorem gvWave_act {L B k ph t d l : ℕ} (x : GvState) (hxL : x.L = L) (hxB : x.B = B)
    (hok : x.ok = false) (hclk : x.clk = k) (hl : l < 2 ^ L) (hfit : gvFit L B)
    (hdiv : k / gvPhi B = ph) (hmod : k % gvPhi B = gvE3 L B + t) (ht : t < gvT B)
    (hph : ph < gvP B) (hf : x.fst = ph + 1) (hd : x.dst ≠ ph + 1) : gvAct d l x = x.par := by
  have hon : gvOn x = true := by
    simp only [gvOn, hxL, hxB, hclk, hdiv, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hfit, hph⟩
  have h3 : gvT B ≤ gvE3 L B := by unfold gvE3 gvE2; omega
  have h4 : gvE3 L B + t < gvE4 L B := by unfold gvE4; omega
  have h2 : gvE2 L B ≤ gvE3 L B := by unfold gvE3; omega
  unfold gvAct
  rw [gvWave_ite_pos ⟨by rw [hxL]; exact hl, hok, hon⟩]
  simp only [hxB, hxL, hclk, hmod, hdiv]
  rw [gvWave_ite_neg (by omega), gvWave_ite_neg (by omega), gvWave_ite_neg (by omega),
    gvWave_ite_pos h4, gvWave_ite_pos ⟨hf, hd⟩]

/-- If `p.val` is below the degree of the start node and `gvAct` sends robot `i` out through port `p` in round `k`, then its current location `vLoc` is the neighbour `w.G.nbr (w.start i) p` and its arrival `vArr` is `some m` for some `m`: the robot is visiting, not at home. -/
theorem gvWave_port {w : GraphAgentInstance} {L B k : ℕ} (i : Fin w.team) (p : Fin w.D)
    (hp : p.val < w.G.degree (w.start i))
    (ha : gvAct (w.G.degree (w.start i)) (w.labels i) (gvSt w L B k i) = some p.val) :
    vLoc gvProg w (gvRun w L B k) i = w.G.nbr (w.start i) p ∧
      ∃ m, vArr gvProg w (gvRun w L B k) i = some m := by
  have hv : vPort gvProg w (gvRun w L B k) i = some p := by
    have ha' : gvProg.act (w.G.degree (w.start i)) (w.labels i) (gvRun w L B k i) =
        some p.val := ha
    unfold vPort
    rw [ha']
    simp [p.isLt, hp]
  refine ⟨?_, ?_⟩
  · unfold vLoc; rw [hv]
  · unfold vArr; rw [hv]; exact ⟨_, rfl⟩

/-- An agent whose state in round `k` has `ok = true` has no arrival, `vArr gvProg w (gvRun w L B k) j = none`: a flagged agent stays at home. -/
theorem gvWave_home {w : GraphAgentInstance} {L B k : ℕ} (j : Fin w.team)
    (hok : (gvSt w L B k j).ok = true) : vArr gvProg w (gvRun w L B k) j = none := by
  have ha : gvProg.act (w.G.degree (w.start j)) (w.labels j) (gvRun w L B k j) = none := by
    show gvAct _ _ (gvSt w L B k j) = none
    simp [gvAct, hok]
  have hv : vPort gvProg w (gvRun w L B k) j = none := by
    unfold vPort; rw [ha]
  unfold vArr; rw [hv]; rfl

/-- The success broadcast: by offset `gvE4` every agent holds the flag and the root's counts. -/
theorem gv_wave
    (hInv : ∀ (w : GraphAgentInstance) (L B : ℕ), 0 < L → ∀ (k : ℕ) (i : Fin w.team),
      (gvSt w L B k i).L = L ∧ (gvSt w L B k i).B = B ∧
      (w.labels i < 2 ^ L → (gvSt w L B k i).ok = false → (gvSt w L B k i).clk = k) ∧
      ((gvSt w L B k i).dec = 2 → (gvSt w L B k i).ok = true) ∧
      (gvFit L B → w.labels i < 2 ^ L → (gvSt w L B k i).ok = false →
        (gvSt w L B k i).dst ≤ k / gvPhi B ∨
        ((gvSt w L B k i).dst = k / gvPhi B + 1 ∧ gvE3 L B < k % gvPhi B)))
    (hF : GvFrozen) (hS : GvStamp) (hU : GvSuccess) (w : GraphAgentInstance) (hw : Admitted w)
    (L B : ℕ) (hL : 0 < L) (hfit : gvFit L B) (ph : ℕ) (hph : ph < gvP B) (r : Fin w.team)
    (hr : w.labels r < 2 ^ L)
    (h1 : (gvSt w L B (ph * gvPhi B + gvE3 L B) r).ok = false)
    (h2 : (gvSt w L B (ph * gvPhi B + gvE3 L B) r).fst = ph + 1)
    (h3 : (gvSt w L B (ph * gvPhi B + gvE3 L B) r).par = none)
    (h4 : (gvSt w L B (ph * gvPhi B + gvE3 L B) r).done = true)
    (h5 : (gvSt w L B (ph * gvPhi B + gvE3 L B) r).aopen = false)
    (h6 : (gvSt w L B (ph * gvPhi B + gvE3 L B) r).cnt < B)
    (h7 : (gvSt w L B (ph * gvPhi B + gvE3 L B) r).sdeg < B * B) (i : Fin w.team) :
    (gvSt w L B (ph * gvPhi B + gvE4 L B) i).ok = true ∧
      (gvSt w L B (ph * gvPhi B + gvE4 L B) i).par =
        (gvSt w L B (ph * gvPhi B + gvE3 L B) i).par ∧
      (gvSt w L B (ph * gvPhi B + gvE4 L B) i).cnt =
        (gvSt w L B (ph * gvPhi B + gvE3 L B) r).cnt ∧
      (gvSt w L B (ph * gvPhi B + gvE4 L B) i).sdeg =
        (gvSt w L B (ph * gvPhi B + gvE3 L B) r).sdeg ∧
      (gvSt w L B (ph * gvPhi B + gvE4 L B) i).mdeg =
        (gvSt w L B (ph * gvPhi B + gvE3 L B) r).mdeg ∧
      (gvSt w L B (ph * gvPhi B + gvE4 L B) i).mlab =
        (gvSt w L B (ph * gvPhi B + gvE3 L B) r).mlab := by
  classical
  have hlinj : Function.Injective w.labels := hw.1.2.1
  have hsinj : Function.Injective w.start := by
    obtain ⟨⟨-, -, -, -, hinit, -, -⟩, -⟩ := hw
    exact hinit
  obtain ⟨hall, -⟩ := hU w hw L B hL hfit ph hph r hr h1 h2 h3 h4 h5 h6 h7
  have hT : 0 < gvT B := by have := (hall r).2.2.2.1; omega
  have hE : gvE4 L B < gvPhi B := by
    have h := hfit; unfold gvFit gvE5 at h; omega
  have hΦ : 0 < gvPhi B := by omega
  have hE34 : gvE4 L B = gvE3 L B + gvT B := rfl
  -- the clock arithmetic
  have hdm : ∀ t ≤ gvT B, (ph * gvPhi B + gvE3 L B + t) / gvPhi B = ph ∧
      (ph * gvPhi B + gvE3 L B + t) % gvPhi B = gvE3 L B + t := by
    intro t ht
    have hlt : gvE3 L B + t < gvPhi B := by omega
    have heq : ph * gvPhi B + gvE3 L B + t = (gvE3 L B + t) + gvPhi B * ph := by ring
    rw [heq, Nat.add_mul_div_left _ _ hΦ, Nat.div_eq_of_lt hlt, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hlt]
    exact ⟨by omega, rfl⟩
  set k0 := ph * gvPhi B + gvE3 L B with hk0
  have hd0 := hdm 0 (Nat.zero_le _)
  simp only [add_zero] at hd0
  -- facts at round k0
  have hS0 : ∀ j : Fin w.team, (gvSt w L B k0 j).L = L ∧ (gvSt w L B k0 j).B = B ∧
      (gvSt w L B k0 j).clk = k0 ∧ (gvSt w L B k0 j).dst ≤ ph := by
    intro j
    obtain ⟨hjl, -, -, -, hjo⟩ := hall j
    obtain ⟨a, b, c, -, e⟩ := hInv w L B hL k0 j
    refine ⟨a, b, c hjl hjo, ?_⟩
    rcases e hfit hjl hjo with e | e
    · rw [hd0.1] at e; exact e
    · rw [hd0.2] at e; omega
  -- the tree at round k0
  have hroot : ∀ j : Fin w.team, (gvSt w L B k0 j).par = none → j = r := by
    intro j hj
    obtain ⟨-, hjf, hjid, -, -⟩ := hall j
    rcases hS w hw L B hL hfit k0 j (by rw [hd0.1]; exact hph)
        (by rw [hd0.2]; unfold gvE5 gvE4; omega) (by rw [hd0.1]; exact hjf) with
      ⟨-, ⟨-, hfid, -⟩ | ⟨p, j', hp, -⟩⟩
    · exact hlinj (by rw [← hfid, hjid])
    · rw [hj] at hp; exact absurd hp (by simp)
  have htree : ∀ j : Fin w.team, (gvSt w L B k0 j).par ≠ none →
      ∃ p : Fin w.D, ∃ j' : Fin w.team, (gvSt w L B k0 j).par = some p.val ∧
        p.val < w.G.degree (w.start j) ∧ w.G.nbr (w.start j) p = w.start j' ∧
        (gvSt w L B k0 j').dep + 1 = (gvSt w L B k0 j).dep := by
    intro j hj
    obtain ⟨-, hjf, -, -, -⟩ := hall j
    rcases hS w hw L B hL hfit k0 j (by rw [hd0.1]; exact hph)
        (by rw [hd0.2]; unfold gvE5 gvE4; omega) (by rw [hd0.1]; exact hjf) with
      ⟨-, ⟨hp, -, -⟩ | ⟨p, j', hp, hpd, hnb, -, -, hdep⟩⟩
    · exact absurd hp hj
    · exact ⟨p, j', hp, hpd, hnb, hdep⟩
  have hrdep : (gvSt w L B k0 r).dep = 0 := by
    obtain ⟨-, hjf, -, -, -⟩ := hall r
    rcases hS w hw L B hL hfit k0 r (by rw [hd0.1]; exact hph)
        (by rw [hd0.2]; unfold gvE5 gvE4; omega) (by rw [hd0.1]; exact hjf) with
      ⟨-, ⟨-, -, hd⟩ | ⟨p, j', hp, -⟩⟩
    · exact hd
    · rw [h3] at hp; exact absurd hp (by simp)
  -- the invariant of the broadcast
  let Q : ℕ → Prop := fun t => ∀ j : Fin w.team,
    (t ≤ (gvSt w L B k0 j).dep → gvSt w L B (k0 + t) j = { gvSt w L B k0 j with clk := k0 + t }) ∧
    ((gvSt w L B k0 j).dep < t → (gvSt w L B (k0 + t) j).ok = true ∧
      (gvSt w L B (k0 + t) j).dec = 2 ∧ (gvSt w L B (k0 + t) j).dst = ph + 1 ∧
      (gvSt w L B (k0 + t) j).par = (gvSt w L B k0 j).par ∧
      (gvSt w L B (k0 + t) j).cnt = (gvSt w L B k0 r).cnt ∧
      (gvSt w L B (k0 + t) j).sdeg = (gvSt w L B k0 r).sdeg ∧
      (gvSt w L B (k0 + t) j).mdeg = (gvSt w L B k0 r).mdeg ∧
      (gvSt w L B (k0 + t) j).mlab = (gvSt w L B k0 r).mlab)
  have hQ : ∀ t ≤ gvT B, Q t := by
    intro t
    induction t with
    | zero =>
      intro _ j
      refine ⟨fun _ => ?_, fun h => absurd h (Nat.not_lt_zero _)⟩
      rw [add_zero, gvWave_with_clk (hS0 j).2.2.1]
    | succ t ih =>
      intro ht j
      have ihQ := ih (by omega)
      have hdt := hdm t (by omega)
      -- the unchanged state of an agent not yet reached
      have hx : ∀ j' : Fin w.team, t ≤ (gvSt w L B k0 j').dep →
          gvSt w L B (k0 + t) j' = { gvSt w L B k0 j' with clk := k0 + t } :=
        fun j' hj' => (ihQ j').1 hj'
      have hstep : ∀ j' : Fin w.team, t ≤ (gvSt w L B k0 j').dep →
          gvSt w L B (k0 + (t + 1)) j' = { gvS4 { gvSt w L B k0 j' with clk := k0 + t } (ph + 1)
            (vArr gvProg w (gvRun w L B (k0 + t)) j') (vObs gvProg w (gvRun w L B (k0 + t)) j')
            with clk := k0 + t + 1 } := by
        intro j' hj'
        exact gvWave_step j' _ (hx j' hj') (hS0 j').1 (hS0 j').2.1 (hall j').2.2.2.2 rfl
          (hall j').1 hfit hdt.1 hdt.2 (by omega) hph
      -- the port to the parent
      have hpar : ∀ j' : Fin w.team, t ≤ (gvSt w L B k0 j').dep → ∀ (p : Fin w.D) (j'' : Fin w.team),
          (gvSt w L B k0 j').par = some p.val → p.val < w.G.degree (w.start j') →
          w.G.nbr (w.start j') p = w.start j'' →
          vLoc gvProg w (gvRun w L B (k0 + t)) j' = w.start j'' ∧
            ∃ m, vArr gvProg w (gvRun w L B (k0 + t)) j' = some m := by
        intro j' hj' p j'' hp hpd hnb
        have ha : gvAct (w.G.degree (w.start j')) (w.labels j') (gvSt w L B (k0 + t) j') =
            some p.val := by
          rw [hx j' hj', gvWave_act (L := L) (B := B) (k := k0 + t) (ph := ph) (t := t)
            ({ gvSt w L B k0 j' with clk := k0 + t } : GvState) (hS0 j').1 (hS0 j').2.1 (hall j').2.2.2.2 rfl (hall j').1 hfit hdt.1 hdt.2
            (by omega) hph (hall j').2.1 (by have := (hS0 j').2.2.2; simp only; omega)]
          exact hp
        obtain ⟨hl, hm⟩ := gvWave_port j' p hpd ha
        exact ⟨hl.trans hnb, hm⟩
      refine ⟨fun hj => ?_, fun hj => ?_⟩
      · -- not yet reached: waits
        have hne : (gvSt w L B k0 j).par ≠ none := by
          intro hn; have := hroot j hn; subst this; omega
        obtain ⟨p, j', hp, hpd, hnb, hdep⟩ := htree j hne
        obtain ⟨hl, -⟩ := hpar j (by omega) p j' hp hpd hnb
        rw [hstep j (by omega), gvWave_S4_wait (q := p.val) (by exact hp)]
        · simp only
          rw [show k0 + t + 1 = k0 + (t + 1) by omega]
        · intro h hh
          obtain ⟨h', hh', rfl⟩ := gvWave_hostSt hh
          rw [gvWave_host_at gvProg w hsinj _ j j' hl hh']
          show (gvSt w L B (k0 + t) j').dst ≠ ph + 1
          rw [hx j' (by omega)]
          have := (hS0 j').2.2.2
          simp only
          omega
      · by_cases hjt : (gvSt w L B k0 j).dep < t
        · -- already reached: frozen
          obtain ⟨a, b, c, d, e, f, g, hh⟩ := (ihQ j).2 hjt
          have hfr := (hF w L B hL (k0 + t) j).2 a
          have hk : gvSt w L B (k0 + (t + 1)) j = gvSt w L B (k0 + t) j := by
            show gvView (gvRun w L B (k0 + t + 1) j) = gvView (gvRun w L B (k0 + t) j)
            rw [hfr]
          rw [hk]
          exact ⟨a, b, c, d, e, f, g, hh⟩
        · have hjeq : (gvSt w L B k0 j).dep = t := by omega
          rw [hstep j (by omega)]
          by_cases hn : (gvSt w L B k0 j).par = none
          · -- the root decides
            have hjr := hroot j hn
            subst hjr
            rw [gvWave_S4_root (x := { gvSt w L B k0 j with clk := k0 + t })
              (by simp only; exact h2) (by simp only; have := (hS0 j).2.2.2; omega)
              (by simp only; exact h3) (by simp only; exact h4) (by simp only; exact h5)
              (by simp only; rw [(hS0 j).2.1]; exact h6)
              (by simp only; rw [(hS0 j).2.1]; exact h7)]
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          · -- copies its parent
            obtain ⟨p, j', hp, hpd, hnb, hdep⟩ := htree j hn
            obtain ⟨hl, m, hm⟩ := hpar j (by omega) p j' hp hpd hnb
            obtain ⟨a, b, c, -, e, f, g, hh⟩ := (ihQ j').2 (by omega)
            have hj'n : vArr gvProg w (gvRun w L B (k0 + t)) j' = none := gvWave_home j' a
            have hne : j' ≠ j := by intro h; subst h; omega
            obtain ⟨h0, hh0⟩ := gvWave_host_exists gvProg w _ j j' hne hj'n
              (by rw [gvWave_loc_none gvProg w _ j' hj'n, hl])
            have hh0' := gvWave_host_at gvProg w hsinj _ j j' hl hh0
            subst hh0'
            have hHS : gvHostSt { gvSt w L B k0 j with clk := k0 + t }.L
                (vObs gvProg w (gvRun w L B (k0 + t)) j) =
                some (w.labels j', gvSt w L B (k0 + t) j') := by
              simp only [(hS0 j).1]
              unfold gvHostSt
              rw [hh0]
              simp only [Option.bind]
              rw [gvWave_ite_pos (hall j').1]
              rfl
            rw [hm, gvWave_S4_copy (q := p.val) (by simp only; exact (hall j).2.1)
              (by simp only; have := (hS0 j).2.2.2; omega) (by simp only; exact hp) hHS
              (by exact c) (by exact b)]
            exact ⟨rfl, rfl, rfl, rfl, e, f, g, hh⟩
  -- every agent is reached by offset gvE4
  have hfin := (hQ (gvT B) le_rfl i).2 (hall i).2.2.2.1
  have hk4 : ph * gvPhi B + gvE4 L B = k0 + gvT B := by rw [hE34, hk0]; ring
  rw [hk4]
  obtain ⟨a, -, -, d, e, f, g, hh⟩ := hfin
  exact ⟨a, d, e, f, g, hh⟩


end MobilityMatters.Survey.BfsAgents.DispersedAbs