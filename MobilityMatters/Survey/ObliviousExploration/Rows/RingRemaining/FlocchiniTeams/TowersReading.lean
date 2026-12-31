module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingSetupRot
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingSetupRefl
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingTCRot
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingTCRefl
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpOcc
public import Mathlib.Data.List.GetD
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.TowersGeometry
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.TowersOrigin
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.TowersEXMass
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.TowersEXDisjoint

@[expose] public section

/-!
# Tower-Creation: where a robot goes in an uncompleted-towers configuration

Subtask of hub task 2397 (FlocchiniTeams/Towers.lean, [Flocchini2013Ring] Thm 3.2, Sec. 3.3
pp.15-16). The robot reads its view, a rotation (and for `b = false` a reflection) of the
configuration; the view is the Tower-Creation configuration of the transported origin
(`ReadingSetupRot/Refl`, `ReadingTCRot/Refl`). `tc_origin_mass` shows a Tower-Creation origin keeps
the robot count. The four split contracts (hub #2896-#2899) give: adjacency of remaining moves and
the tower signature of a partial selection (`tc_partial_geometry`), uniqueness of the remaining
moves over every origin of the view (`tc_partial_rest_unique`), the robot count of an Exploration
origin (`tc_ex_origin_mass`) and that no Exploration reading applies (`tc_partial_ex_disjoint`).

| Item | Lean | Status |
|---|---|---|
| a Tower-Creation origin has the robot count of the configuration | `tc_origin_mass` | PROVED |
| a robot moves only along a remaining Tower-Creation move, and every remaining player moves | `tc_moveOf` | PROVED (with the contracts of #2896-#2899, now proved) |

Axioms (`#print axioms tc_moveOf`, `#print axioms tc_origin_mass`): `propext`, `Classical.choice`,
`Quot.sound`.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

private theorem tc_block_getD_lt {n : ℕ} (hn : 0 < n)
    (D : ℕ → ℕ) (hkk : 0 < kk n D) (f i : ℕ) :
    (blockNodes n D f).getD i 0 < n := by
  by_cases hi : i < (blockNodes n D f).length
  · rw [List.getD_eq_getElem _ _ hi]
    have hmem := List.getElem_mem (l := blockNodes n D f) hi
    obtain ⟨t, _, ht⟩ := List.mem_map.mp hmem
    rw [← ht]
    exact (pj_occupied n D hkk _).1
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]
    exact hn

private theorem tc_block_getD_pos {n : ℕ} (D : ℕ → ℕ)
    (hkk : 0 < kk n D) (f i : ℕ) (hi : i < (blockNodes n D f).length) :
    0 < D ((blockNodes n D f).getD i 0) := by
  rw [List.getD_eq_getElem _ _ hi]
  have hmem := List.getElem_mem (l := blockNodes n D f) hi
  obtain ⟨t, _, ht⟩ := List.mem_map.mp hmem
  rw [← ht]
  exact (pj_occupied n D hkk _).2

private theorem tc_pair_in_range {n : ℕ} (hn : 0 < n) (D : ℕ → ℕ)
    (q : ℕ × ℕ) (hq : q ∈ tcPlayers n D) :
    q.1 < n ∧ q.2 < n ∧ 0 < D q.1 := by
  unfold tcPlayers at hq
  obtain ⟨f, hf, hmove⟩ := List.mem_flatMap.mp hq
  have hkk : 0 < kk n D := by
    simpa [firsts, robots] using
      Nat.zero_lt_of_lt (List.mem_range.mp (List.mem_filter.mp hf).1)
  set B := blockNodes n D f with hB
  set m := B.length with hm
  have hm0 : 0 < m := by simp [hm, hB, blockNodes, bsize]
  have mk (i j : ℕ) (hi : i < m) :
      (B.getD i 0) < n ∧ (B.getD j 0) < n ∧ 0 < D (B.getD i 0) :=
    ⟨tc_block_getD_lt hn D hkk f i, tc_block_getD_lt hn D hkk f j,
      tc_block_getD_pos D hkk f i hi⟩
  change q ∈ (if m % 2 = 1 then
    (if lexLe (viewAt n D (B.getD (m / 2 + 1) 0)) (viewAt n D (B.getD (m / 2 - 1) 0))
      then [(B.getD (m / 2) 0, B.getD (m / 2 - 1) 0)] else []) ++
    (if lexLe (viewAt n D (B.getD (m / 2 - 1) 0)) (viewAt n D (B.getD (m / 2 + 1) 0))
      then [(B.getD (m / 2) 0, B.getD (m / 2 + 1) 0)] else [])
    else [(B.getD (m / 2 - 1) 0, B.getD (m / 2 - 2) 0),
      (B.getD (m / 2) 0, B.getD (m / 2 + 1) 0)]) at hmove
  split at hmove
  · rcases List.mem_append.mp hmove with h | h
    · split at h
      · obtain rfl := List.mem_singleton.mp h
        exact mk _ _ (by omega)
      · simp at h
    · split at h
      · obtain rfl := List.mem_singleton.mp h
        exact mk _ _ (by omega)
      · simp at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmove
    rcases hmove with rfl | rfl
    · exact mk _ _ (by omega)
    · exact mk _ _ (by omega)

private theorem tc_sum_filter {α : Type} (n : ℕ) (l : List α) (f : α → ℕ)
    (h : ∀ a ∈ l, f a < n) :
    (∑ x ∈ Finset.range n, (l.filter fun a => f a == x).length) = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have ha : f a < n := h a (by simp)
      have ht : ∀ b ∈ l, f b < n := fun b hb => h b (by simp [hb])
      have he (x : ℕ) :
          (((a :: l).filter fun b => f b == x).length) =
            (if f a = x then 1 else 0) + ((l.filter fun b => f b == x).length) := by
        by_cases he : f a = x <;> simp [he, Nat.add_comm]
      simp only [he, Finset.sum_add_distrib, ih ht, List.length_cons]
      have e : (∑ x ∈ Finset.range n, if f a = x then (1 : ℕ) else 0) = 1 := by simp [ha]
      omega

private theorem tc_filter_single (l : List (ℕ × ℕ))
    (h : (l.map Prod.fst).Nodup) (x : ℕ) :
    (l.filter fun a => a.1 == x).length ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.map_cons, List.nodup_cons] at h
      by_cases ha : a.1 = x
      · have hnil : (l.filter fun p => p.1 == x) = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro p hp
          have hp' : p ∈ l ∧ p.1 = x := by simpa using hp
          exact h.1 (List.mem_map.mpr ⟨p, hp'.1, hp'.2.trans ha.symm⟩)
        simp [ha, hnil]
      · simpa [ha] using ih h.2

/-- A Tower-Creation origin keeps the robot count. If `g` is obtained from `D` by applying the selected moves `done` (`TCFrom n g D done`: `D` is final, `done` is a selection of Tower-Creation players with pairwise distinct sources, and `g` agrees with `applyMoves D done` on the `n` nodes), then `D` and `g` have the same total number of robots over the nodes `0, ..., n-1`. Each move leaves one robot at its source (which holds a robot in `D`) and adds one at its target, so the two sums agree. Needs `1 < n`. -/
theorem tc_origin_mass (n : ℕ) (hn : 1 < n) (g D : ℕ → ℕ) (done : List (ℕ × ℕ))
    (hTC : TCFrom n g D done) :
    (∑ x ∈ Finset.range n, D x) = (∑ x ∈ Finset.range n, g x) := by
  obtain ⟨_, ⟨hsub, hnD⟩, hsame⟩ := hTC
  have hmove (q : ℕ × ℕ) (hq : q ∈ done) : q.1 < n ∧ q.2 < n ∧ 0 < D q.1 :=
    tc_pair_in_range (by omega) D q (hsub.subset hq)
  let I (x : ℕ) := (done.filter fun q => q.2 == x).length
  let O (x : ℕ) := (done.filter fun q => q.1 == x).length
  have hO (x : ℕ) : O x ≤ D x := by
    have hle : O x ≤ 1 := tc_filter_single done hnD x
    rcases Nat.eq_zero_or_pos (O x) with h | h
    · simp [h]
    · have hne : (done.filter fun q => q.1 == x) ≠ [] := by
        intro e
        simp [O, e] at h
      obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ hne
      have hq' : q ∈ done ∧ q.1 = x := by simpa using hq
      have hpos := (hmove q hq'.1).2.2
      rw [hq'.2] at hpos
      omega
  have heq : (∑ x ∈ Finset.range n, (g x + O x)) =
      ∑ x ∈ Finset.range n, (D x + I x) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [hsame x (Finset.mem_range.mp hx)]
    exact Nat.sub_add_cancel (le_trans (hO x) (Nat.le_add_right _ _))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at heq
  have hI : (∑ x ∈ Finset.range n, I x) = done.length :=
    tc_sum_filter n done Prod.snd fun q hq => (hmove q hq).2.1
  have hO' : (∑ x ∈ Finset.range n, O x) = done.length :=
    tc_sum_filter n done Prod.fst fun q hq => (hmove q hq).1
  omega

private theorem tc_kind_players_congr (n : ℕ) (hn : 0 < n) (g D : ℕ → ℕ)
    (h : SameOn n g D) : kind n g = kind n D ∧ tcPlayers n g = tcPlayers n D := by
  have ho : occ n g = occ n D := by
    unfold occ
    apply List.filter_congr
    intro z hz
    rw [h z (List.mem_range.mp hz)]
  have hk : kk n g = kk n D := by simp [kk, ho]
  have hp : pj n g = pj n D := by funext j; simp [pj, ho, hk]
  have hgap : gap n g = gap n D := by funext j; simp [gap, hp]
  have hd : dmin n g = dmin n D := by simp [dmin, hk, hgap]
  have hl : link n g = link n D := by funext j; simp [link, hgap, hd]
  have hf : fwdRun n g = fwdRun n D := by funext j; simp [fwdRun, hk, hl]
  have hb : bwdRun n g = bwdRun n D := by funext j; simp [bwdRun, hk, hl]
  have hi : isolated n g = isolated n D := by funext j; simp [isolated, hk, hl]
  have hs : bsize n g = bsize n D := by funext j; simp [bsize, hb, hf]
  have hfirst : firstOf n g = firstOf n D := by funext j; simp [firstOf, hk, hb]
  have hv : viewAt n g = viewAt n D := by
    have hF (x t : ℕ) : g (fw n x t) = D (fw n x t) := h _ (Nat.mod_lt _ hn)
    have hB (x t : ℕ) : g (bw n x t) = D (bw n x t) := h _ (Nat.mod_lt _ hn)
    funext x
    simp [viewAt, seqF, seqB, hF, hB]
  have hr : rview n g = rview n D := by funext j; simp [rview, hp, hv]
  have hlead : leader n g = leader n D := by funext j; simp [leader, hk, hr]
  have hleading : leading n g = leading n D := by
    funext j
    simp [leading, hk, hfirst, hi, hlead]
  have hfs : firsts n g = firsts n D := by simp [firsts, robots, hk, hfirst]
  have hbl : blockNodes n g = blockNodes n D := by funext f; simp [blockNodes, hs, hp]
  exact ⟨by simp [kind, robots, hi, hleading, hs, hd, hk], by simp [tcPlayers, hfs, hbl, hv]⟩

private theorem tc_view_cast (n x t : ℕ) (b : Bool) (hn : 0 < n) :
    ((stepFrom n x t b : ℕ) : ZMod n) = x + ringSign n b * t := by
  cases b
  · have hle : t % n ≤ x + n := by have := Nat.mod_lt t hn; omega
    simp only [stepFrom, Bool.false_eq_true, ite_false, bw, ZMod.natCast_mod]
    rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, ZMod.natCast_mod]
    simp [ringSign, sub_eq_add_neg]
  · simp [stepFrom, fw, ringSign, ZMod.natCast_mod]

/-- Where a robot goes in an uncompleted-towers configuration. Let `n, k` satisfy `17 ≤ k < n` with `n` and `k` coprime, let `D` be final, `done` a selection with a nonempty remaining part `tcRest n D done`, and let the robots' configuration `c` agree on the nodes with `applyMoves D done`. For robot `i` reading its view in direction `b`, the program's move `moveOf (program k) n c i b` is (1) either a stay or a move along a remaining Tower-Creation move from the robot's node, and (2) whenever a remaining move starts at the robot's node, the robot does not stay. The proof transports the view to the origin configuration (rotation for `b = true`, reflection for `b = false`), uses the contracts `tc_partial_geometry`, `tc_partial_rest_unique` and `tc_partial_ex_disjoint` to rule out Exploration readings, and `tc_origin_mass` for the robot count. -/
theorem tc_moveOf (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (D : ℕ → ℕ) (hD : IsFinal n D) (done : List (ℕ × ℕ)) (hsel : Selection n D done)
    (hrest : tcRest n D done ≠ []) (c : Fin k → ZMod n)
    (hcfg : SameOn n (cfgOf c) (applyMoves D done)) (i : Fin k) (b : Bool) :
    (moveOf (program k) n c i b = c i ∨
        ((c i).val, (moveOf (program k) n c i b).val) ∈ tcRest n D done) ∧
      ∀ y, ((c i).val, y) ∈ tcRest n D done → moveOf (program k) n c i b ≠ c i := by
  classical
  have hn : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  let x := (c i).val
  let σ := fun t => stepFrom n x t b
  let v := cfgOfView n (view n c i b)
  have hs : ringSign n b * ringSign n b = 1 := by cases b <;> simp [ringSign]
  have hl (t : ℕ) : σ t < n := stepFrom_lt _ _ _ _ hn
  have hσ (t : ℕ) : (σ t : ZMod n) = c i + ringSign n b * t := by
    rw [tc_view_cast n x t b hn]
    simp [x]
  have hσ0 : σ 0 = x := by
    apply eq_of_cast_eq (hl _) (ZMod.val_lt _)
    simp [hσ]
  have hf : σ 1 = (c i + ringSign n b).val := by
    apply eq_of_cast_eq (hl _) (ZMod.val_lt _)
    simp [hσ]
  have hb : σ (n - 1) = (c i - ringSign n b).val := by
    apply eq_of_cast_eq (hl _) (ZMod.val_lt _)
    rw [hσ, ZMod.natCast_zmod_val, Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_one, ZMod.natCast_self]
    ring
  have hsurj (z : ℕ) (hz : z < n) : ∃ t < n, σ t = z := by
    let t := (ringSign n b * ((z : ZMod n) - c i)).val
    refine ⟨t, ZMod.val_lt _, eq_of_cast_eq (hl _) hz ?_⟩
    rw [hσ, show (t : ZMod n) = ringSign n b * ((z : ZMod n) - c i) from
      ZMod.natCast_zmod_val _, ← mul_assoc, hs, one_mul]
    ring
  have heq : v = fun t => cfgOf c (σ t) := by
    funext t
    change ringCount c (c i + ringSign n b * (t : ZMod n)) = ringCount c (σ t : ZMod n)
    rw [hσ]
  have hsum : ∑ z ∈ Finset.range n, cfgOf c z = k := sum_cfgOf n k hn c
  have hsumv : ∑ z ∈ Finset.range n, v z = k := by
    let d : Fin k → ZMod n := fun j => ringSign n b * (c j - c i)
    have hvd : v = cfgOf d := by
      funext z
      change ringCount c (c i + ringSign n b * (z : ZMod n)) = ringCount d (z : ZMod n)
      unfold ringCount
      congr 1
      apply Finset.filter_congr
      intro j _
      change c j = c i + ringSign n b * (z : ZMod n) ↔
        ringSign n b * (c j - c i) = (z : ZMod n)
      constructor
      · intro h
        rw [h, add_sub_cancel_left, ← mul_assoc, hs, one_mul]
      · intro h
        calc
          c j = c i + ringSign n b * (ringSign n b * (c j - c i)) := by
            rw [← mul_assoc, hs, one_mul]
            ring
          _ = _ := by rw [h]
    rw [hvd, sum_cfgOf n k hn d]
  have hTC : TCFrom n (cfgOf c) D done := ⟨hD, hsel, hcfg⟩
  have hmass : ∑ z ∈ Finset.range n, D z = k :=
    (tc_origin_mass n (by omega) _ _ _ hTC).trans hsum
  obtain ⟨hgeo, hfree, hcap⟩ := tc_partial_geometry n k hk hkn hc _ _ _ hmass hTC
  have htcIso (s t : ℕ) (hs' : s < n) (ht : t < n) :
      (∃ E mv, TCFrom n v E mv ∧ (s, t) ∈ tcRest n E mv) ↔
        ∃ E mv, TCFrom n (cfgOf c) E mv ∧ (σ s, σ t) ∈ tcRest n E mv := by
    rw [heq]
    cases b
    · exact tc_refl n k hk hkn hc _ hsum x s t hs' ht
    · exact tc_rot n k hk hkn hc _ hsum x s t hs' ht
  have hfreeIso : (∀ z < n, v z ≤ 1) ↔ ∀ z < n, cfgOf c z ≤ 1 := by
    rw [heq]
    constructor
    · intro h z hz
      obtain ⟨u, hu, rfl⟩ := hsurj z hz
      exact h u hu
    · exact fun h z _ => h _ (hl z)
  have hP (y : ℕ) (hy : y < n) :
      Plays n v y ↔ (x, σ y) ∈ tcRest n D done := by
    unfold Plays PlaysAt
    by_cases hd : done = []
    · subst done
      have hfg := hfree.mpr rfl
      rw [ite_eq_left (hfreeIso.mpr hfg)]
      have hset : (0, y) ∈ setupPlayers n v ↔
          (σ 0, σ y) ∈ setupPlayers n (cfgOf c) := by
        rw [heq]
        cases b
        · exact setupPlayers_refl n k hk hkn hc _ hsum hfg x 0 y (by omega) hy
        · exact setupPlayers_rot n k hk hkn hc _ hsum hfg x 0 y (by omega) hy
      have hsame : SameOn n (cfgOf c) D := by
        intro z hz
        simpa [applyMoves] using hcfg z hz
      obtain ⟨hkind, hplayers⟩ := tc_kind_players_congr n hn _ _ hsame
      rw [hset, hσ0]
      simp [setupPlayers, hkind, hD.2, hplayers, tcRest]
    · rw [ite_eq_right (mt (hfreeIso.trans hfree).mp hd)]
      have hnov : ¬ ∃ E mv st, EXFrom n v E mv st := by
        intro ⟨E, mv, st, hEX⟩
        have hcapv : ∀ z < n, v z ≤ 2 := by
          rw [heq]
          exact fun z _ => hcap _ (hl z)
        have hEmass := tc_ex_origin_mass n k hk hkn v E mv st hsumv hcapv hEX
        obtain ⟨⟨u,w⟩, hmem⟩ := List.exists_mem_of_ne_nil _ hrest
        obtain ⟨hu, hw, _⟩ := hgeo u w hmem
        obtain ⟨s, hs', rfl⟩ := hsurj u hu
        obtain ⟨t, ht, rfl⟩ := hsurj w hw
        obtain ⟨A, ma, hA, ha⟩ := (htcIso s t hs' ht).mpr ⟨D, done, hTC, hmem⟩
        have hAmass := (tc_origin_mass n (by omega) _ _ _ hA).trans hsumv
        have hma : ma ≠ [] := by
          intro e
          have hq := tc_partial_geometry n k hk hkn hc v A ma hAmass hA
          exact hd ((hfreeIso.trans hfree).mp (hq.2.1.mpr e))
        have ha' : tcRest n A ma ≠ [] := by
          intro e
          simp [e] at ha
        exact tc_partial_ex_disjoint n k hk hkn hc v A E ma mv st hAmass hEmass hA hma ha' hEX
      rw [or_iff_left (fun ⟨E, mv, st, hEX, _⟩ => hnov ⟨E, mv, st, hEX⟩),
        htcIso 0 y (by omega) hy, hσ0]
      constructor
      · intro ⟨E, mv, hE, he⟩
        have hE' := (tc_origin_mass n (by omega) _ _ _ hE).trans hsum
        exact (tc_partial_rest_unique n k hk hkn hc _ D E done mv hmass hE' hTC hd hrest hE x _).mpr he
      · exact fun h => ⟨D, done, hTC, h⟩
  have hnonzero : ringSign n b ≠ 0 := by cases b <;> simp [ringSign]
  have hnf : c i + ringSign n b ≠ c i := by
    intro e
    exact hnonzero (by simpa using e)
  have hnb : c i - ringSign n b ≠ c i := by
    intro e
    exact hnonzero (by simpa using e)
  have hncast : ((n - 1 : ℕ) : ZMod n) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, ZMod.natCast_self, zero_sub]
  have hall (y : ℕ) (hy : (x,y) ∈ tcRest n D done) : y = σ 1 ∨ y = σ (n - 1) := by
    obtain ⟨_, hyv, hneighbor⟩ := hgeo x y hy
    rcases hneighbor with rfl | rfl
    · cases b
      · right
        apply eq_of_cast_eq hyv (hl _)
        simp [fw, ZMod.natCast_mod, hσ, hncast, ringSign, x]
      · left
        rfl
    · cases b
      · left
        rfl
      · right
        apply eq_of_cast_eq hyv (hl _)
        rw [show ((bw n x 1 : ℕ) : ZMod n) = (stepFrom n x 1 false : ℕ) from rfl,
          tc_view_cast n x 1 false hn, hσ, hncast]
        simp [ringSign, x]
  unfold moveOf
  simp only [program, rule, Nat.mod_eq_of_lt (show 1 < n by omega),
    Nat.mod_eq_of_lt (show n - 1 < n by omega)]
  by_cases hF : Plays n v 1
  · rw [ite_eq_left hF]
    exact ⟨Or.inr (hf ▸ (hP 1 (by omega)).mp hF), fun _ _ => hnf⟩
  · rw [ite_eq_right hF]
    by_cases hB : Plays n v (n - 1)
    · rw [ite_eq_left hB]
      exact ⟨Or.inr (hb ▸ (hP (n - 1) (by omega)).mp hB), fun _ _ => hnb⟩
    · rw [ite_eq_right hB]
      refine ⟨Or.inl rfl, ?_⟩
      intro y hy
      rcases hall y hy with rfl | rfl
      · exact (hF ((hP 1 (by omega)).mpr hy)).elim
      · exact (hB ((hP (n - 1) (by omega)).mpr hy)).elim

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
