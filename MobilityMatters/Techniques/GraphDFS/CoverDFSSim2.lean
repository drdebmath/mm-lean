module

public import MobilityMatters.Techniques.GraphDFS.CoverDFSSim1

@[expose] public section

/-!
# The covering DFS, simulation (2): the rounds `≡ 0, 1, 2` of a cycle
-/

namespace MobilityMatters.Survey.Dispersion.CoverSim

open Classical
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Dispersion.CoverDFS
open MobilityMatters.Survey.Dispersion.CoverAbs

variable {n D k : ℕ}

/-- **A round**: the configuration `(pos, rc)` becomes `(pos', rc')`. -/
def RoundOK (C : Ctx n D k) (pos : Fin k → Fin n) (rc : Fin k → St) (pos' : Fin k → Fin n)
    (rc' : Fin k → St) : Prop :=
  ∀ i, moveTo C.G (pos i) (toAct D (out C pos rc i).2) = pos' i ∧ (out C pos rc i).1 = rc' i

/-! ## The rule, case by case -/

section rulecases
variable {deg : ℕ} {arr : ℕ → ℕ} {me : Ag} {O : Multiset Ag}

/-- For a settled agent (`me.2.set = true`) the transition `rule` is `setRule`. -/
theorem rule_set (h : me.2.set = true) : rule deg arr me O = setRule arr me.2 O := by
  unfold rule; rw [if_pos h]

/-- For a free agent (`me.2.set = false`) with clock value `c`, `rule` dispatches on the clock: `free0` at `0`, `free1` at `1`, `free2` at `2`, and `free3` otherwise. -/
theorem rule_free (h : me.2.set = false) (c : ℕ) (hc : me.2.clk = c) :
    rule deg arr me O = (if c = 0 then free0 deg arr me O else if c = 1 then free1 me.2 O
      else if c = 2 then free2 me.2 O else free3 deg arr me O) := by
  unfold rule
  rw [if_neg (by simp [h]), hc]
  rcases c with _ | _ | _ | c <;> rfl

/-- `setRule` for a state with clock `c`, unfolded into its four cases `c = 0, 1, 2` and the remaining one (`c ≥ 3`): the cases update `lcu`, issue the covering and pull moves (`leave`), or record the forward port `lc`, `cov`, `pu`. -/
theorem setRule_clk (s : St) (c : ℕ) (hc : s.clk = c) :
    setRule arr s O = (if c = 0 then ((match (fOf O).bind St.dep with
          | some v => { tick s with lcu := v }
          | none => tick s), .stay)
      else if c = 1 then
        (tick s, if s.cov.isSome = true ∧ s.stp = false then .leave (s.cov.getD 0) else .stay)
      else if c = 2 then
        (if s.cov.isSome = true ∧ s.stp = false then
          ({ tick s with stp := decide (∃ a ∈ O, a.2.set = true) }, .leave (s.pu.getD 0))
        else (tick s, .stay))
      else ((match fwdOf O with
          | some q => if s.cov.isSome = true then { tick s with lc := some q }
                      else { tick s with lc := some q, cov := some q, pu := some (arr q) }
          | none => tick s), .stay)) := by
  unfold setRule
  rw [hc]
  rcases c with _ | _ | _ | c <;> rfl

end rulecases

/-- `toAct` sends the port number of `p : Fin D` to the move `.leave p`. -/
theorem toAct_leave (p : Fin D) : toAct D (.leave p.val) = .leave p := by
  simp [toAct, p.isLt]

/-- On the value of a port `p : Fin D`, `arrN D arr` is the value of `arr p`. -/
theorem arrN_val (arr : Fin D → Fin D) (p : Fin D) : arrN D arr p.val = (arr p).val := by
  simp [arrN, p.isLt]

/-- For a natural number `p < D`, `arrN D arr p` is the value of `arr ⟨p, h⟩`. -/
theorem arrN_of_lt (arr : Fin D → Fin D) {p : ℕ} (h : p < D) : arrN D arr p = (arr ⟨p, h⟩).val := by
  simp [arrN, h]

/-! ## The configurations -/

section conf
variable (C : Ctx n D k) (σ : LS n D k)

/-- A settled agent `a` (with `σ.home a = some x`) stands on its home `x` in every round, except in round `2` where it stands on `setPos2 C σ x`. -/
theorem posR_set {a : Fin k} {x : Fin n} (h : σ.home a = some x) (r : ℕ) :
    posR C σ r a = if r = 2 then setPos2 C σ x else x := by
  unfold posR; rw [h]

/-- A free agent `a` (with `σ.home a = none`) stands on the head in the rounds other than `1, 2`; in rounds `1, 2` it stands on the neighbour reached by its probe port, or on the head if it has none. -/
theorem posR_free {a : Fin k} (h : σ.home a = none) (r : ℕ) :
    posR C σ r a = if r = 1 ∨ r = 2 then
      (match probePort C σ a with
        | some p => C.G.nbr σ.head p
        | none => σ.head)
    else σ.head := by
  unfold posR; rw [h]; rfl

/-- The record of a settled agent in round `r` is a `setRec` record at its home, with `lcu`/`stp` data that depend on whether `r` is `0`, `3` or another round. -/
theorem recR_set {a : Fin k} {x : Fin n} (h : σ.home a = some x) (r : ℕ) :
    recR C σ r a = if r = 0 then
      setRec C σ x 0 (if σ.depP = true ∧ x = σ.head then none else (σ.sd x).lcu) (σ.sd x).stp
    else if r = 3 then setRec C σ x 3 (σ.sd x).lcu ((pre C σ).sd x).stp
    else setRec C σ x r (σ.sd x).lcu (σ.sd x).stp := by
  unfold recR; rw [h]

/-- The record of a free agent in round `r`: in round `0` the group record with the deposit field `dep`; otherwise, according to its probe port, a group record carrying the probed port `pp`, the reverse port `rp` and the observation flag `ob`, or a group record without a probe (with `pH` set in round `3`). -/
theorem recR_free {a : Fin k} (h : σ.home a = none) (r : ℕ) :
    recR C σ r a = if r = 0 then
      { grpRec σ 0 with dep := if σ.depP = true then some (oN (σ.sd σ.head).lcu) else none }
    else
      match probePort C σ a with
      | some p =>
        let w := C.G.nbr σ.head p
        { grpRec σ r with
          pp := some p.val, rp := (C.G.rev σ.head p).val,
          ob := if r = 1 then false
            else if r = 2 then decide (σ.occ w)
            else (decide (σ.occ w) || decide (Seen2 C σ w)) }
      | none => if r = 3 then { grpRec σ 3 with pH := actPu C σ } else grpRec σ r := by
  unfold recR; rw [h]; rfl

/-- The record of a settled agent has `set = true` in every round. -/
theorem set_recR_set {a : Fin k} {x : Fin n} (h : σ.home a = some x) (r : ℕ) :
    (recR C σ r a).set = true := by
  rw [recR_set C σ h]; split_ifs <;> rfl

/-- The record of a free agent has `set = false` in every round. -/
theorem set_recR_free {a : Fin k} (h : σ.home a = none) (r : ℕ) :
    (recR C σ r a).set = false := by
  rw [recR_free C σ h]
  by_cases h0 : r = 0
  · rw [if_pos h0]; rfl
  · rw [if_neg h0]
    rcases probePort C σ a with _ | p
    · dsimp only; split_ifs <;> rfl
    · rfl

/-- The record of agent `a` in round `r` has `set = true` exactly when `a` has a home. -/
theorem set_recR_iff (a : Fin k) (r : ℕ) : (recR C σ r a).set = true ↔ (σ.home a).isSome := by
  rcases h : σ.home a with _ | x
  · simp [set_recR_free C σ h]
  · simp [set_recR_set C σ h]

/-- Outside scan mode no agent has a probe port. -/
theorem probePort_none_of_ne (h : σ.mode ≠ .scan) (a : Fin k) : probePort C σ a = none := by
  unfold probePort; rw [dif_neg (fun h' => h h'.1)]

/-- If agent `a` has probe port `p`, then the mode is `scan`, `σ.e ≤ rank C σ a`, `p = σ.base + (rank C σ a - σ.e)`, and `p` is below the degree of the head. -/
theorem probePort_spec {a : Fin k} {p : Fin D} (h : probePort C σ a = some p) :
    σ.mode = .scan ∧ σ.e ≤ rank C σ a ∧ p.val = σ.base + (rank C σ a - σ.e) ∧
      p.val < deg C σ.head := by
  unfold probePort at h
  split_ifs at h with hc
  · cases h; exact ⟨hc.1, hc.2.1, rfl, hc.2.2⟩

/-- Agent `a` has no probe port exactly when it is not the case that the mode is `scan`, `σ.e ≤ rank C σ a` and `σ.base + (rank C σ a - σ.e)` is below the degree of the head. -/
theorem probePort_none_iff {a : Fin k} : probePort C σ a = none ↔
    ¬ (σ.mode = .scan ∧ σ.e ≤ rank C σ a ∧ σ.base + (rank C σ a - σ.e) < deg C σ.head) := by
  unfold probePort
  split_ifs with hc <;> simp [hc]

/-- The settled agents of the configuration of the round `r ≠ 2` stand on their homes. -/
theorem settled_at (r : ℕ) (hr : r ≠ 2) (i : Fin k) (v : Fin n) :
    (∃ b, b ≠ i ∧ posR C σ r b = v ∧ (recR C σ r b).set = true) ↔
      ∃ b, b ≠ i ∧ σ.home b = some v := by
  constructor
  · rintro ⟨b, hb, hp, hs⟩
    rw [set_recR_iff] at hs
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
    rw [posR_set C σ hx, if_neg hr] at hp
    exact ⟨b, hb, hp ▸ hx⟩
  · rintro ⟨b, hb, hx⟩
    exact ⟨b, hb, by rw [posR_set C σ hx, if_neg hr], set_recR_set C σ hx r⟩

/-- In round `2`, a settled agent other than `i` stands on `v` exactly when some agent `b ≠ i` with home `y` has `setPos2 C σ y = v`. -/
theorem settled_at2 (i : Fin k) (v : Fin n) :
    (∃ b, b ≠ i ∧ posR C σ 2 b = v ∧ (recR C σ 2 b).set = true) ↔
      ∃ b y, b ≠ i ∧ σ.home b = some y ∧ setPos2 C σ y = v := by
  constructor
  · rintro ⟨b, hb, hp, hs⟩
    rw [set_recR_iff] at hs
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
    rw [posR_set C σ hx, if_pos rfl] at hp
    exact ⟨b, x, hb, hx, hp⟩
  · rintro ⟨b, y, hb, hx, hp⟩
    exact ⟨b, hb, by rw [posR_set C σ hx, if_pos rfl]; exact hp, set_recR_set C σ hx 2⟩

/-- The rank in the configuration of the rounds `≡ 0, 3`. -/
theorem rk_conf (r : ℕ) (hr : r = 0 ∨ r = 3) {i : Fin k} (hi : σ.home i = none) :
    rk (C.lab i, recR C σ r i) ((C.lab i, recR C σ r i) ::ₘ obs C (posR C σ r) (recR C σ r) i) =
      rank C σ i := by
  rw [rk_eq]
  unfold rank
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, LS.freeS]
  have hp : ∀ b, σ.home b = none → posR C σ r b = σ.head := by
    intro b hb; rw [posR_free C σ hb]; rw [if_neg (by omega)]
  rw [hp i hi]
  constructor
  · rintro ⟨-, h2, h3⟩
    refine ⟨?_, h3⟩
    rcases h : σ.home a with _ | x
    · rfl
    · rw [set_recR_set C σ h] at h2; cases h2
  · rintro ⟨h1, h3⟩
    exact ⟨hp a h1, set_recR_free C σ h1 r, h3⟩

/-- The number of free agents on the head in the rounds `≡ 0, 3`. -/
theorem Fc_conf (r : ℕ) (hr : r = 0 ∨ r = 3) {i : Fin k} (hi : σ.home i = none) :
    Fc ((C.lab i, recR C σ r i) ::ₘ obs C (posR C σ r) (recR C σ r) i) = σ.F := by
  rw [Fc_eq]
  unfold LS.F
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, LS.freeS]
  have hp : ∀ b, σ.home b = none → posR C σ r b = σ.head := by
    intro b hb; rw [posR_free C σ hb]; rw [if_neg (by omega)]
  rw [hp i hi]
  constructor
  · rintro ⟨-, h2⟩
    rcases h : σ.home a with _ | x
    · rfl
    · rw [set_recR_set C σ h] at h2; cases h2
  · intro h1
    exact ⟨hp a h1, set_recR_free C σ h1 r⟩

end conf

/-! ## Uniqueness of coverers -/

/-- Under the invariant `SInv`, two occupied nodes `y, y'` with coverers `q, q'` whose covered neighbours coincide (`nbr y q = nbr y' q'`) are equal, and so are the ports: `y = y' ∧ q = q'`. -/
theorem cov_unique {C : Ctx n D k} {σ : LS n D k} (hI : SInv C σ) {y y' : Fin n} {q q' : Fin D}
    (hy : σ.occ y) (hq : (σ.sd y).cov = some q) (hy' : σ.occ y') (hq' : (σ.sd y').cov = some q')
    (h : C.G.nbr y q = C.G.nbr y' q') : y = y' ∧ q = q' := by
  obtain ⟨h1, -, h3⟩ := hI.cov y q hy hq
  obtain ⟨h1', -, h3'⟩ := hI.cov y' q' hy' hq'
  rw [h, h3'] at h3
  have hr : C.G.rev y q = C.G.rev y' q' := (Option.some.inj h3).symm
  have e1 := nbr_rev C.G h1
  have e2 := nbr_rev C.G h1'
  have hyy : y = y' := by rw [← e1, ← e2, h, hr]
  subst hyy
  exact ⟨rfl, Option.some.inj (hq.symm.trans hq')⟩

/-! ## The round `≡ 0` -/

section r0
variable (C : Ctx n D k) (σ : LS n D k)

/-- Under the invariant `SInv C σ`, the round `≡ 0` is a correct round: the configuration `(posR C σ 0, recR C σ 0)` is turned by every agent's output into `(posR C σ 1, recR C σ 1)`. Free agents are handled by cases on the mode (scan, or the two others), settled agents by the deposit of `dep`. -/
theorem round0 (hI : SInv C σ) :
    RoundOK C (posR C σ 0) (recR C σ 0) (posR C σ 1) (recR C σ 1) := by
  intro i
  unfold out
  rcases hh : σ.home i with _ | x
  · -- a free agent
    rw [rule_free (set_recR_free C σ hh 0) 0 (by rw [recR_free C σ hh]; rfl), if_pos rfl]
    have hrk := rk_conf C σ 0 (Or.inl rfl) hh
    have hs : (sOf (obs C (posR C σ 0) (recR C σ 0) i)).isSome = true ↔ σ.occ σ.head := by
      rw [sOf_isSome, exists_obs]
      have := settled_at C σ 0 (by omega) i σ.head
      rw [posR_free C σ hh, if_neg (by omega)]
      rw [this]
      constructor
      · rintro ⟨b, -, hb⟩; exact ⟨b, hb⟩
      · rintro ⟨b, hb⟩
        refine ⟨b, ?_, hb⟩
        rintro rfl; rw [hh] at hb; cases hb
    have he : eOf (sOf (obs C (posR C σ 0) (recR C σ 0) i)) = σ.e := by
      unfold eOf LS.e
      by_cases ho : σ.occ σ.head
      · rw [if_pos (hs.2 ho), if_pos ho]
      · rw [if_neg (fun h => ho (hs.1 h)), if_neg ho]
    have hpos0 : posR C σ 0 i = σ.head := by rw [posR_free C σ hh, if_neg (by omega)]
    have hrec0 : recR C σ 0 i =
        { grpRec σ 0 with dep := if σ.depP = true then some (oN (σ.sd σ.head).lcu) else none } := by
      rw [recR_free C σ hh, if_pos rfl]
    have hpos1 : posR C σ 1 i = (match probePort C σ i with
        | some p => C.G.nbr σ.head p
        | none => σ.head) := by rw [posR_free C σ hh, if_pos (Or.inl rfl)]
    have hrec1 : recR C σ 1 i = (match probePort C σ i with
        | some p => { grpRec σ 1 with pp := some p.val, rp := (C.G.rev σ.head p).val }
        | none => grpRec σ 1) := by
      rw [recR_free C σ hh, if_neg (by omega)]
      rcases probePort C σ i with _ | p <;> rfl
    rw [hpos1, hrec1]
    unfold free0
    rw [hrk, he]
    rw [hrec0, hpos0]
    rcases hm : σ.mode with _ | _ | _
    · -- scanning
      simp only [grpRec, hm, modeCode]
      norm_num
      by_cases hre : rank C σ i < σ.e
      · have hpp : probePort C σ i = none := (probePort_none_iff C σ).2 (fun h => by omega)
        rw [if_pos hre, hpp]
        exact ⟨rfl, rfl⟩
      · rw [if_neg hre]
        by_cases hlt : σ.base + (rank C σ i - σ.e) < deg C σ.head
        · have hpp : probePort C σ i =
              some ⟨σ.base + (rank C σ i - σ.e), lt_of_lt_of_le hlt (C.G.degree_le _)⟩ := by
            unfold probePort; rw [dif_pos ⟨hm, by omega, hlt⟩]
          rw [hpp]
          unfold probe
          rw [if_pos hlt]
          refine ⟨?_, ?_⟩
          · exact congrArg (moveTo C.G σ.head)
              (toAct_leave ⟨σ.base + (rank C σ i - σ.e), lt_of_lt_of_le hlt (C.G.degree_le _)⟩)
          · rw [arrN_of_lt (C.G.rev σ.head) (lt_of_lt_of_le hlt (C.G.degree_le _))]; rfl
        · have hpp : probePort C σ i = none := (probePort_none_iff C σ).2 (fun h => hlt h.2.2)
          rw [hpp]
          unfold probe
          rw [if_neg hlt]
          exact ⟨rfl, rfl⟩
    · have hpp := probePort_none_of_ne C σ (by rw [hm]; decide) i
      rw [hpp]
      simp only [grpRec, hm, modeCode]
      norm_num
      simp [tick, toAct, moveTo]
    · have hpp := probePort_none_of_ne C σ (by rw [hm]; decide) i
      rw [hpp]
      simp only [grpRec, hm, modeCode]
      norm_num
      simp [tick, toAct, moveTo]
  · -- a settled agent
    rw [rule_set (set_recR_set C σ hh 0)]
    rw [recR_set C σ hh 0, if_pos rfl, setRule_clk _ 0 rfl, if_pos rfl]
    simp only [posR_set C σ hh, recR_set C σ hh, ↓reduceIte, Nat.reduceEqDiff]
    refine ⟨rfl, ?_⟩
    -- the deposit
    by_cases hf : ∃ a ∈ obs C (posR C σ 0) (recR C σ 0) i, a.2.set = false
    · obtain ⟨g, hg, hgd⟩ := fOf_prop (fun g => g.dep =
          if σ.depP = true then some (oN (σ.sd σ.head).lcu) else none) hf (by
        intro a ha hfa
        obtain ⟨b, hb, -, rfl⟩ := (mem_obs C _ _ i a).1 ha
        rcases hbb : σ.home b with _ | y
        · rw [recR_free C σ hbb, if_pos rfl]
        · rw [set_recR_set C σ hbb] at hfa; cases hfa)
      have hxh : x = σ.head := by
        obtain ⟨a, ha, hfa⟩ := hf
        obtain ⟨b, hb, hp, rfl⟩ := (mem_obs C _ _ i a).1 ha
        rcases hbb : σ.home b with _ | y
        · rw [posR_free C σ hbb, posR_set C σ hh, if_neg (by omega), if_neg (by omega)] at hp
          exact hp.symm
        · rw [set_recR_set C σ hbb] at hfa; cases hfa
      subst hxh
      rw [hg]
      simp only [Option.bind_some, hgd]
      by_cases hd : σ.depP = true
      · simp only [hd, if_true, true_and]; rfl
      · simp only [hd, if_false, false_and]; rfl
    · rw [fOf_none hf]
      have hnd : ¬ (σ.depP = true ∧ x = σ.head) := by
        rintro ⟨hd, rfl⟩
        obtain ⟨-, -, hF⟩ := hI.dep hd
        obtain ⟨b, hb⟩ := Finset.card_pos.1 hF
        simp only [LS.freeS, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        apply hf
        rw [exists_obs]
        refine ⟨b, ?_, ?_, set_recR_free C σ hb 0⟩
        · rintro rfl; rw [hh] at hb; cases hb
        · rw [posR_free C σ hb, posR_set C σ hh, if_neg (by omega), if_neg (by omega)]
      simp only [Option.bind_none, hnd, if_false]
      rfl

end r0

end MobilityMatters.Survey.Dispersion.CoverSim
