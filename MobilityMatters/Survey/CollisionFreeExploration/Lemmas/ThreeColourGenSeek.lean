module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.ThreeColourGenApproach

@[expose] public section

/-!
# Three-colour protocol, general case: Y's seeking approach along `P`

Hub task 654 (split of the general-case run of the three-colour protocol, hub task 494),
lemma file of the family `collision-free-exploration` ([Das2025Collisionfree] §2.2,
Theorem 2.2, p. 28; time: remark of §2.3, p. 29). Y starts next to `x` and travels the pebbled path until the first path node not next to `x`.

| source | Lean name | status |
|---|---|---|
| the seeking P-travel | `gen_approach_near` | PROVED (hub task 663) |

Proof (hub task 663): a joint round-by-round invariant. X waits on `x` (`XWaitM`); it never
sees presence, absence, absence, since Y is next to `x` on every path node it scans and each
probe gives a single absence (`seek_x_step`, `XGood`). Y scans each path node `P[j]` in scan
order, skipping the entry port (`SkOk`); before the scan index of `P[j + 1]` no probed
neighbour is `x` (`GenOk.dir`, `seek_scan_ne_x`) or carries a pebble `1`/`2` (`GenOk.col`,
`GenOk.induced`, `seek_scan_notP`); each probe costs two rounds, each advance one
(`seek_scan_loop`). The first path node not next to `x` exists by `GenOk.far`; there Y starts
oscillating (`seek_y_arr_far`). Rounds: at most `2 Σ deg + |P| + 1 ≤ 7n + 2` (`GenOk.cost`,
`GenOk.nodup`).
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.ThreeColourGenSeek

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.ThreeColourAlgo
open MobilityMatters.Survey.CollisionFreeExploration.ThreeColourGenApproach

/-! ## Scan indices and the pebbled path -/

/-- The scan index of the port `p` on a node of degree `d` with pebble `c` (inverse of
`scanPort`). -/
def scanIdx (c d p : ℕ) : ℕ := if c = 2 then d - 1 - p else p

/-- `scanPort c d i` stays below the degree `d` whenever the scan index `i` does:
`scanPort` is `i` when `c ≠ 2` and `d - 1 - i` when `c = 2`. -/
theorem seek_scanPort_lt {c d i : ℕ} (h : i < d) : scanPort c d i < d := by
  unfold scanPort; split_ifs <;> omega

/-- `scanPort c d` is injective on indices below the degree `d`: both `scanPort c d i`
and `scanPort c d i'` are `i` and `i'` when `c ≠ 2`, and `d - 1 - i` and `d - 1 - i'`
when `c = 2`, so `he` gives `i = i'` in either case. -/
theorem seek_scanPort_inj {c d i i' : ℕ} (h : i < d) (h' : i' < d)
    (he : scanPort c d i = scanPort c d i') : i = i' := by
  unfold scanPort at he; split_ifs at he <;> omega

/-- `scanIdx c d p` inverts `scanPort c d` on ports below the degree `d`: for `p < d`
its value is again below `d`, and applying `scanPort c d` to it returns `p`. -/
theorem seek_scanIdx {c d p : ℕ} (h : p < d) :
    scanIdx c d p < d ∧ scanPort c d (scanIdx c d p) = p := by
  unfold scanIdx scanPort; split_ifs <;> omega

/-- The pebbled path `C.P` has no repeated node (`C.placement.nodup`), so a node `u`
occurring at positions `i` and `j` in `C.P` occurs at the same position: `i = j`. -/
theorem seek_idx_inj (C : GenContext) {i j : ℕ} {u : Fin C.w.g.n} (hi : C.P[i]? = some u)
    (hj : C.P[j]? = some u) : i = j := by
  rw [List.getElem?_eq_some_iff] at hi hj
  obtain ⟨hi', hiu⟩ := hi
  obtain ⟨hj', hju⟩ := hj
  exact (C.placement.nodup.getElem_inj_iff).1 (hiu.trans hju.symm)

/-- No node of the pebbled path `C.P` is `C.x`: `C.placement.x_notin` excludes `C.x`
from `C.P`, so any `w` occurring in `C.P` at position `j` differs from `C.x`. -/
theorem seek_P_ne_x (C : GenContext) {j : ℕ} {w : Fin C.w.g.n} (h : C.P[j]? = some w) :
    w ≠ C.x := by
  intro e; subst e; exact C.placement.x_notin (List.mem_of_getElem? h)

/-- The two `back` facts for a valid port `p` at `u` (`hp : p < C.w.g.deg u`), from
the graph well-formedness `C.hw`: the port `C.w.g.back u p` is below the degree of
the neighbour `C.w.g.nbr u p`, and following it from that neighbour returns to `u`. -/
theorem seek_ports (C : GenContext) {u : Fin C.w.g.n} {p : ℕ} (hp : p < C.w.g.deg u) :
    C.w.g.back u p < C.w.g.deg (C.w.g.nbr u p) ∧
      C.w.g.nbr (C.w.g.nbr u p) (C.w.g.back u p) = u :=
  ⟨(C.hw.1.1 u p hp).1, (C.hw.1.1 u p hp).2.1⟩

/-- The port skipped on the path node `P[j] = u`: none on `y`, else the port back to `P[j - 1]`. -/
def SkOk (C : GenContext) (j : ℕ) (u : Fin C.w.g.n) (sk : Option ℕ) : Prop :=
  (j = 0 ∧ sk = none) ∨
    ∃ w e, 0 < j ∧ C.P[j - 1]? = some w ∧ sk = some e ∧ e < C.w.g.deg u ∧ C.w.g.nbr u e = w

/-- `GenOk.dir`: before the scan index of the next path node, the port to `x` is not probed. -/
theorem seek_scan_ne_x (C : GenContext) {j : ℕ} {u v : Fin C.w.g.n} {p m : ℕ}
    (hu : C.P[j]? = some u) (hv : C.P[j + 1]? = some v) (hp : p < C.w.g.deg u)
    (hpv : C.w.g.nbr u p = v) (hm : m < scanIdx (C.peb u) (C.w.g.deg u) p) :
    C.w.g.nbr u (scanPort (C.peb u) (C.w.g.deg u) m) ≠ C.x := by
  intro h
  have hk := (seek_scanIdx (c := C.peb u) hp).1
  have hd : (if C.peb u = 2 then scanPort (C.peb u) (C.w.g.deg u) m < p
      else p < scanPort (C.peb u) (C.w.g.deg u) m) :=
    C.placement.dir j u v p _ hu hv hp hpv (seek_scanPort_lt (by omega)) h
  unfold scanIdx at hm hk
  unfold scanPort at hd
  split_ifs at hd hm hk <;> omega

/-- `GenOk.col`, `GenOk.induced`: before the next path node, the probed neighbours (other than
the skipped one) carry no pebble `1`/`2`. -/
theorem seek_scan_notP (C : GenContext) {j : ℕ} {u v : Fin C.w.g.n} {p m : ℕ}
    {sk : Option ℕ}
    (hu : C.P[j]? = some u) (hv : C.P[j + 1]? = some v) (hp : p < C.w.g.deg u)
    (hpv : C.w.g.nbr u p = v) (hsk : SkOk C j u sk)
    (hm : m < scanIdx (C.peb u) (C.w.g.deg u) p)
    (hne : sk ≠ some (scanPort (C.peb u) (C.w.g.deg u) m)) :
    C.peb (C.w.g.nbr u (scanPort (C.peb u) (C.w.g.deg u) m)) ≠ 1 ∧
      C.peb (C.w.g.nbr u (scanPort (C.peb u) (C.w.g.deg u) m)) ≠ 2 := by
  have hk := seek_scanIdx (c := C.peb u) hp
  have hmd : m < C.w.g.deg u := by omega
  have hq := seek_scanPort_lt (c := C.peb u) hmd
  by_contra hc
  have hcol : C.peb (C.w.g.nbr u (scanPort (C.peb u) (C.w.g.deg u) m)) = 1 ∨
      C.peb (C.w.g.nbr u (scanPort (C.peb u) (C.w.g.deg u) m)) = 2 := by
    by_contra h'
    exact hc ⟨fun h1 => h' (Or.inl h1), fun h2 => h' (Or.inr h2)⟩
  have hmem := (C.placement.col _).1 hcol
  obtain ⟨j', hj'⟩ := List.mem_iff_getElem?.1 hmem
  rcases C.placement.induced j j' u _ hu hj' ⟨_, hq, rfl⟩ with h | h
  · subst h
    rw [hv] at hj'
    have h1 := Option.some.inj hj'
    have h2 : p = scanPort (C.peb u) (C.w.g.deg u) m := C.hw.1.2.2 u _ _ hp hq (hpv.trans h1)
    have h3 := seek_scanPort_inj (c := C.peb u) hk.1 hmd (hk.2.trans h2)
    omega
  · rcases hsk with ⟨hj0, -⟩ | ⟨w, e, hj0, hw, rfl, he, hew⟩
    · omega
    · have hjj : j - 1 = j' := by omega
      rw [hjj, hj'] at hw
      have h1 := Option.some.inj hw
      exact hne (congrArg some (C.hw.1.2.2 u _ _ he hq (hew.trans h1.symm)))

/-- The skipped port is not the port to the next path node (`GenOk.nodup`). -/
theorem seek_sk_ne_p (C : GenContext) {j : ℕ} {u v : Fin C.w.g.n} {p : ℕ} {sk : Option ℕ}
    (hv : C.P[j + 1]? = some v) (hpv : C.w.g.nbr u p = v) (hsk : SkOk C j u sk) :
    sk ≠ some p := by
  rintro rfl
  rcases hsk with ⟨-, h⟩ | ⟨w, e, hj0, hw, he, -, hew⟩
  · simp at h
  · cases he
    rw [hpv] at hew
    subst hew
    have := seek_idx_inj C hv hw
    omega

/-! ## Views and single rounds -/

/-- The pebble field of agent `i`'s view at round `s` is the pebble `C.peb` of the
node `C.node s i` the agent occupies at `s` (definitional). -/
theorem seek_view_peb (C : GenContext) (s : ℕ) (i : Fin C.w.k) :
    (C.view s i).pebble = C.peb (C.node s i) := rfl

/-- The degree field of agent `i`'s view at round `s` is the degree `C.w.g.deg` of
the node `C.node s i` the agent occupies at `s` (definitional). -/
theorem seek_view_deg (C : GenContext) (s : ℕ) (i : Fin C.w.k) :
    (C.view s i).deg = C.w.g.deg (C.node s i) := rfl

/-- The entry field of agent `i`'s view at round `s` is the entry port recorded in
the agent's state `C.state s i` at `s` (definitional). -/
theorem seek_view_entry (C : GenContext) (s : ℕ) (i : Fin C.w.k) :
    (C.view s i).entry = (C.state s i).entry := rfl

/-- When agent `C.b` occupies node `u` at round `s` (`h`), the port its view
assigns to scan index `i` is `scanPort (C.peb u) (C.w.g.deg u) i`: the scan order
at `u`, reversed exactly when the pebble at `u` is `2`. -/
theorem seek_portAt (C : GenContext) (s : ℕ) {u : Fin C.w.g.n} (h : C.node s C.b = u)
    (i : ℕ) : portAt (C.view s C.b) i = scanPort (C.peb u) (C.w.g.deg u) i := by
  unfold portAt scanPort; rw [seek_view_peb, seek_view_deg, h]

/-- When agent `C.a` occupies `C.x` at round `s` (`hx`), agent `C.b`'s view reports
presence (`true`) exactly when the node `C.node s C.b` agent `C.b` occupies at `s`
is adjacent to `C.x`. -/
theorem seek_presY (C : GenContext) (s : ℕ) (hx : C.node s C.a = C.x) :
    (C.view s C.b).presence = true ↔ Adj C.w.g (C.node s C.b) C.x := by
  rw [C.presence s C.b C.a C.hab.symm, hx]

theorem seek_presX (C : GenContext) (s : ℕ) (hx : C.node s C.a = C.x) :
    (C.view s C.a).presence = true ↔ Adj C.w.g (C.node s C.b) C.x := by
  rw [C.presence s C.a C.b C.hab, hx]
  exact ⟨fun h => C.adj_symm h, fun h => C.adj_symm h⟩

theorem seek_move (C : GenContext) (s : ℕ) (i : Fin C.w.k) (hw : C.w.wake i ≤ s)
    (hs : (C.state s i).stopped = false) {mem : Mem} {q : ℕ}
    (htr : tr C.w.g.n (C.memory s i) (C.view s i) = (mem, .move q))
    (hq : q < C.w.g.deg (C.node s i)) :
    C.node (s + 1) i = C.w.g.nbr (C.node s i) q ∧
      (C.state (s + 1) i).entry = some (C.w.g.back (C.node s i) q) ∧
      (C.state (s + 1) i).stopped = false ∧ C.memory (s + 1) i = mem := by
  have hst := C.awakeStep s i hw hs
  have hmem := C.memoryStep s i hw hs
  rw [htr] at hst hmem
  have hq' : q < C.w.g.deg (C.state s i).pos := hq
  refine ⟨?_, ?_, ?_, hmem⟩
  · show (C.state (s + 1) i).pos = C.w.g.nbr (C.state s i).pos q
    rw [hst]; simp only [applyAct, CFGraph.after, ite_eq_left hq']
  · rw [hst]; simp only [applyAct, ite_eq_left hq']; rfl
  · rw [hst]; rfl

theorem seek_stay (C : GenContext) (s : ℕ) (i : Fin C.w.k) (hw : C.w.wake i ≤ s)
    (hs : (C.state s i).stopped = false) {mem : Mem}
    (htr : tr C.w.g.n (C.memory s i) (C.view s i) = (mem, .stay)) :
    C.node (s + 1) i = C.node s i ∧ (C.state (s + 1) i).stopped = false ∧
      C.memory (s + 1) i = mem := by
  have hst := C.awakeStep s i hw hs
  have hmem := C.memoryStep s i hw hs
  rw [htr] at hst hmem
  refine ⟨?_, ?_, hmem⟩
  · show (C.state (s + 1) i).pos = (C.state s i).pos
    rw [hst]; rfl
  · rw [hst]; rfl

/-! ## X waiting on `x` -/

/-- One round of X waiting on `x`, without trigger. -/
theorem seek_x_step (C : GenContext) {T : ℕ} {p2 p1 : Bool} (hX : XWaitM C T p2 p1)
    (hnt : p2 = true → p1 = false → (C.view T C.a).presence = true) :
    (T < C.w.wake C.a ∧ XWaitM C (T + 1) false false) ∨
      (C.w.wake C.a ≤ T ∧ XWaitM C (T + 1) p1 (C.view T C.a).presence) := by
  obtain ⟨hs, hx, hm⟩ := hX
  rcases hm with ⟨hT, hmi, rfl, rfl⟩ | ⟨hT, hmw⟩
  · rcases Nat.lt_or_ge T (C.w.wake C.a) with hlt | hge
    · left
      have he : C.state (T + 1) C.a = C.state T C.a :=
        run_succ_of_asleep ax algo3 C.w T C.a hlt
      refine ⟨hlt, ?_, ?_, Or.inl ⟨by omega, ?_, rfl, rfl⟩⟩
      · rw [he]; exact hs
      · show (C.state (T + 1) C.a).pos = C.x
        rw [he]; exact hx
      · unfold GenContext.memory at hmi ⊢
        rw [he]; exact hmi
    · right
      have h1 : (C.view T C.a).pebble ≠ 1 := by
        rw [seek_view_peb, hx]
        exact fun h => C.placement.x_notin ((C.placement.col _).1 (Or.inl h))
      have h2 : (C.view T C.a).pebble ≠ 2 := by
        rw [seek_view_peb, hx]
        exact fun h => C.placement.x_notin ((C.placement.col _).1 (Or.inr h))
      have hdeg : (C.view T C.a).deg + 1 ≠ C.w.g.n := by
        rw [seek_view_deg, hx]; exact C.placement.degx
      have htr : tr C.w.g.n (C.memory T C.a) (C.view T C.a) =
          (.xWait false (C.view T C.a).presence, .stay) := by
        rw [hmi]; simp [tr, xWaitStep, h1, h2, hdeg]
      obtain ⟨hn, hs', hm'⟩ := seek_stay C T C.a hge hs htr
      exact ⟨hge, hs', hn.trans hx, Or.inr ⟨by omega, hm'⟩⟩
  · right
    have hw : C.w.wake C.a ≤ T := by omega
    have htr : tr C.w.g.n (C.memory T C.a) (C.view T C.a) =
        (.xWait p1 (C.view T C.a).presence, .stay) := by
      rw [hmw]
      show xWaitStep p2 p1 _ = _
      unfold xWaitStep
      rw [ite_eq_right_iff]
      rintro ⟨h2, h1, h0⟩
      rw [hnt h2 h1] at h0
      exact absurd h0 (by decide)
    obtain ⟨hn, hs', hm'⟩ := seek_stay C T C.a hw hs htr
    exact ⟨hw, hs', hn.trans hx, Or.inr ⟨by omega, hm'⟩⟩

/-- X waiting, whose last presence bit is `true` once it is awake. -/
def XGood (C : GenContext) (T : ℕ) : Prop :=
  ∃ p2 p1, XWaitM C T p2 p1 ∧ (C.w.wake C.a < T → p1 = true)

theorem seek_good_nt (C : GenContext) {T : ℕ} {p2 p1 : Bool} (hX : XWaitM C T p2 p1)
    (hp1 : C.w.wake C.a < T → p1 = true) (h2 : p2 = true) (h1 : p1 = false) : False := by
  rcases hX.2.2 with ⟨-, -, h, -⟩ | ⟨hT, -⟩
  · exact absurd (h.symm.trans h2) (by decide)
  · exact absurd ((hp1 hT).symm.trans h1) (by decide)

theorem seek_x_adj (C : GenContext) {T : ℕ} {p2 p1 : Bool} (hX : XWaitM C T p2 p1)
    (hadj : Adj C.w.g (C.node T C.b) C.x) : XGood C (T + 1) := by
  have hp : (C.view T C.a).presence = true := (seek_presX C T hX.2.1).2 hadj
  rcases seek_x_step C hX (fun _ _ => hp) with ⟨hlt, h⟩ | ⟨-, h⟩
  · exact ⟨_, _, h, fun h' => by omega⟩
  · exact ⟨_, _, h, fun _ => hp⟩

theorem seek_x_any (C : GenContext) {T : ℕ} (hG : XGood C T) :
    ∃ p2 p1, XWaitM C (T + 1) p2 p1 := by
  obtain ⟨p2, p1, hX, hp1⟩ := hG
  rcases seek_x_step C hX (fun h2 h1 => (seek_good_nt C hX hp1 h2 h1).elim) with
    ⟨-, h⟩ | ⟨-, h⟩
  · exact ⟨_, _, h⟩
  · exact ⟨_, _, h⟩

theorem seek_x_last (C : GenContext) {A : ℕ} (hG : XGood C A)
    (hna : ¬ Adj C.w.g (C.node A C.b) C.x) :
    ∃ q, XWaitM C (A + 1) q false ∧ (C.w.wake C.a + 2 ≤ A + 1 → q = true) := by
  obtain ⟨p2, p1, hX, hp1⟩ := hG
  have hp : (C.view A C.a).presence = false := by
    cases h : (C.view A C.a).presence
    · rfl
    · exact absurd ((seek_presX C A hX.2.1).1 h) hna
  rcases seek_x_step C hX (fun h2 h1 => (seek_good_nt C hX hp1 h2 h1).elim) with
    ⟨hlt, h⟩ | ⟨hge, h⟩
  · exact ⟨false, h, fun h' => by omega⟩
  · rw [hp] at h
    exact ⟨p1, h, fun h' => hp1 (by omega)⟩

/-! ## Y on the path -/

/-- Y on the path node `u`, about to run `pNodeStep sk true m`. -/
def YAt (C : GenContext) (s : ℕ) (u : Fin C.w.g.n) (sk : Option ℕ) (m : ℕ) : Prop :=
  C.w.wake C.b ≤ s ∧ C.node s C.b = u ∧ (C.state s C.b).stopped = false ∧
    tr C.w.g.n (C.memory s C.b) (C.view s C.b) = pNodeStep sk true m (C.view s C.b)

theorem seek_y_path (C : GenContext) {j : ℕ} {u v : Fin C.w.g.n} {p m s : ℕ}
    {sk : Option ℕ} (hv : C.P[j + 1]? = some v) (hp : p < C.w.g.deg u)
    (hpv : C.w.g.nbr u p = v) (hsk : SkOk C j u sk) (hY : YAt C s u sk m)
    (hm : m ≤ scanIdx (C.peb u) (C.w.g.deg u) p) :
    ∃ m', m ≤ m' ∧ m' ≤ scanIdx (C.peb u) (C.w.g.deg u) p ∧
      sk ≠ some (scanPort (C.peb u) (C.w.g.deg u) m') ∧
      C.node (s + 1) C.b = C.w.g.nbr u (scanPort (C.peb u) (C.w.g.deg u) m') ∧
      (C.state (s + 1) C.b).entry =
        some (C.w.g.back u (scanPort (C.peb u) (C.w.g.deg u) m')) ∧
      (C.state (s + 1) C.b).stopped = false ∧
      C.memory (s + 1) C.b = .pProbe sk true m' := by
  obtain ⟨hw, hn, hs, htr⟩ := hY
  have hk := seek_scanIdx (c := C.peb u) hp
  have hskp := seek_sk_ne_p C hv hpv hsk
  have hport := seek_portAt C s hn
  have hdeg : (C.view s C.b).deg = C.w.g.deg u := by rw [seek_view_deg, hn]
  by_cases hsm : sk = some (scanPort (C.peb u) (C.w.g.deg u) m)
  · have hmk : m < scanIdx (C.peb u) (C.w.g.deg u) p := by
      rcases Nat.lt_or_ge m (scanIdx (C.peb u) (C.w.g.deg u) p) with h | h
      · exact h
      · have h' : m = scanIdx (C.peb u) (C.w.g.deg u) p := by omega
        rw [h', hk.2] at hsm
        exact absurd hsm hskp
    have hne : sk ≠ some (scanPort (C.peb u) (C.w.g.deg u) (m + 1)) := by
      rw [hsm]
      intro h
      have := seek_scanPort_inj (c := C.peb u) (by omega) (by omega) (Option.some.inj h)
      omega
    have htr' : tr C.w.g.n (C.memory s C.b) (C.view s C.b) =
        (.pProbe sk true (m + 1), .move (scanPort (C.peb u) (C.w.g.deg u) (m + 1))) := by
      rw [htr]
      simp only [pNodeStep, hport, hdeg]
      rw [ite_eq_left hsm, ite_eq_left (show m + 1 < C.w.g.deg u by omega)]
    obtain ⟨h1, h2, h3, h4⟩ := seek_move C s C.b hw hs htr'
      (by rw [hn]; exact seek_scanPort_lt (by omega))
    rw [hn] at h1 h2
    exact ⟨m + 1, by omega, by omega, hne, h1, h2, h3, h4⟩
  · have htr' : tr C.w.g.n (C.memory s C.b) (C.view s C.b) =
        (.pProbe sk true m, .move (scanPort (C.peb u) (C.w.g.deg u) m)) := by
      rw [htr]
      simp only [pNodeStep, hport, hdeg]
      rw [ite_eq_right hsm, ite_eq_left (show m < C.w.g.deg u by omega)]
    obtain ⟨h1, h2, h3, h4⟩ := seek_move C s C.b hw hs htr'
      (by rw [hn]; exact seek_scanPort_lt (by omega))
    rw [hn] at h1 h2
    exact ⟨m, le_rfl, hm, hsm, h1, h2, h3, h4⟩

/-- Y comes back from a probed neighbour (no pebble `1`/`2`) to the path node. -/
theorem seek_y_back (C : GenContext) {j : ℕ} {u v : Fin C.w.g.n} {p m s : ℕ}
    {sk : Option ℕ}
    (hu : C.P[j]? = some u) (hv : C.P[j + 1]? = some v) (hp : p < C.w.g.deg u)
    (hpv : C.w.g.nbr u p = v) (hsk : SkOk C j u sk)
    (hm : m < scanIdx (C.peb u) (C.w.g.deg u) p)
    (hne : sk ≠ some (scanPort (C.peb u) (C.w.g.deg u) m))
    (hw : C.w.wake C.b ≤ s)
    (hn : C.node s C.b = C.w.g.nbr u (scanPort (C.peb u) (C.w.g.deg u) m))
    (he : (C.state s C.b).entry = some (C.w.g.back u (scanPort (C.peb u) (C.w.g.deg u) m)))
    (hs : (C.state s C.b).stopped = false)
    (hmem : C.memory s C.b = .pProbe sk true m) :
    YAt C (s + 1) u sk (m + 1) := by
  have hk := seek_scanIdx (c := C.peb u) hp
  have hq := seek_scanPort_lt (c := C.peb u) (show m < C.w.g.deg u by omega)
  obtain ⟨hc1, hc2⟩ := seek_scan_notP C hu hv hp hpv hsk hm hne
  have hpb : (C.view s C.b).pebble =
      C.peb (C.w.g.nbr u (scanPort (C.peb u) (C.w.g.deg u) m)) := by
    rw [seek_view_peb, hn]
  have hent : (C.view s C.b).entry =
      some (C.w.g.back u (scanPort (C.peb u) (C.w.g.deg u) m)) := by
    rw [seek_view_entry, he]
  have htr : tr C.w.g.n (C.memory s C.b) (C.view s C.b) =
      (.pNode sk true (m + 1), .move (C.w.g.back u (scanPort (C.peb u) (C.w.g.deg u) m))) := by
    rw [hmem]; simp [tr, hpb, hc1, hc2, hent]
  obtain ⟨hpo1, hpo2⟩ := seek_ports C hq
  obtain ⟨h1, -, h3, h4⟩ := seek_move C s C.b hw hs htr (by rw [hn]; exact hpo1)
  refine ⟨by omega, ?_, h3, ?_⟩
  · rw [h1, hn, hpo2]
  · rw [h4]; rfl

/-- Y arrives on the next path node, next to `x`: it continues the P-travel from it. -/
theorem seek_y_arr_adj (C : GenContext) {j : ℕ} {u v : Fin C.w.g.n} {p m s : ℕ}
    {sk : Option ℕ}
    (hu : C.P[j]? = some u) (hv : C.P[j + 1]? = some v) (hp : p < C.w.g.deg u)
    (hpv : C.w.g.nbr u p = v) (hw : C.w.wake C.b ≤ s) (hn : C.node s C.b = v)
    (he : (C.state s C.b).entry = some (C.w.g.back u p))
    (hs : (C.state s C.b).stopped = false) (hmem : C.memory s C.b = .pProbe sk true m)
    (hx : C.node s C.a = C.x) (hadj : Adj C.w.g v C.x) :
    YAt C s v (some (C.w.g.back u p)) 0 ∧ SkOk C (j + 1) v (some (C.w.g.back u p)) := by
  have hcol : (C.view s C.b).pebble = 1 ∨ (C.view s C.b).pebble = 2 := by
    rw [seek_view_peb, hn]; exact (C.placement.col v).2 (List.mem_of_getElem? hv)
  have hpres : (C.view s C.b).presence = true := (seek_presY C s hx).2 (by rw [hn]; exact hadj)
  have hent : (C.view s C.b).entry = some (C.w.g.back u p) := by rw [seek_view_entry, he]
  refine ⟨⟨hw, hn, hs, ?_⟩, Or.inr ⟨u, C.w.g.back u p, by omega, by simpa using hu, rfl,
    by rw [← hpv]; exact (seek_ports C hp).1, by rw [← hpv]; exact (seek_ports C hp).2⟩⟩
  rw [hmem]; simp only [tr]; rw [ite_eq_left hcol]; simp [hpres, hent]

/-- Y arrives on the next path node, not next to `x`: it starts oscillating there. -/
theorem seek_y_arr_far (C : GenContext) {v : Fin C.w.g.n} {e m s : ℕ} {sk : Option ℕ}
    (hw : C.w.wake C.b ≤ s) (hn : C.node s C.b = v) (hvP : v ∈ C.P)
    (he : (C.state s C.b).entry = some e)
    (hs : (C.state s C.b).stopped = false) (hmem : C.memory s C.b = .pProbe sk true m)
    (hx : C.node s C.a = C.x) (hna : ¬ Adj C.w.g v C.x) :
    C.node (s + 1) C.b = v ∧ (C.state (s + 1) C.b).stopped = false ∧
      C.memory (s + 1) C.b = .osc 1 e none := by
  have hn3 : 3 ≤ C.w.g.n := C.hw.2.2.2.1.2
  have h4 : 1 < 4 * C.w.g.n := by omega
  have hcol : (C.view s C.b).pebble = 1 ∨ (C.view s C.b).pebble = 2 := by
    rw [seek_view_peb, hn]; exact (C.placement.col v).2 hvP
  have hpres : (C.view s C.b).presence = false := by
    cases h : (C.view s C.b).presence
    · rfl
    · exact absurd ((seek_presY C s hx).1 h) (by rw [hn]; exact hna)
  have hent : (C.view s C.b).entry = some e := by rw [seek_view_entry, he]
  have htr : tr C.w.g.n (C.memory s C.b) (C.view s C.b) = (.osc 1 e none, .stay) := by
    rw [hmem]; simp only [tr]; rw [ite_eq_left hcol]; simp [oscStep, hpres, hent, h4]
  obtain ⟨h1, h2, h3⟩ := seek_stay C s C.b hw hs htr
  exact ⟨h1.trans hn, h2, h3⟩

theorem seek_ynode_pre (C : GenContext) {t : ℕ} (h : t ≤ C.w.wake C.b) :
    C.node t C.b = C.y := by
  show (C.state t C.b).pos = _
  rw [C.beforeWake C.b h]

/-- Y's first round on `y` (pebble `1`/`2`, next to X): the seeking P-travel starts. -/
theorem seek_y_init (C : GenContext) (hadj : Adj C.w.g C.y C.x)
    (hx : C.node (C.w.wake C.b) C.a = C.x) : YAt C (C.w.wake C.b) C.y none 0 := by
  have hst := C.beforeWake C.b (le_refl (C.w.wake C.b))
  have hn : C.node (C.w.wake C.b) C.b = C.y := seek_ynode_pre C le_rfl
  have hmem : C.memory (C.w.wake C.b) C.b = .init := by
    unfold GenContext.memory; rw [hst]; rfl
  have hyP : C.y ∈ C.P := List.mem_of_mem_head? C.placement.head
  have hcol : (C.view (C.w.wake C.b) C.b).pebble = 1 ∨
      (C.view (C.w.wake C.b) C.b).pebble = 2 := by
    rw [seek_view_peb, hn]; exact (C.placement.col _).2 hyP
  have hdeg : (C.view (C.w.wake C.b) C.b).deg + 1 ≠ C.w.g.n := by
    rw [seek_view_deg, hn]; exact C.placement.degy
  have hpres := (seek_presY C _ hx).2 (by rw [hn]; exact hadj)
  refine ⟨le_refl _, hn, by rw [hst], ?_⟩
  rw [hmem]; simp only [tr]; rw [ite_eq_left hcol, ite_eq_right hdeg, ite_eq_left hpres]

/-- Before Y wakes, Y sits on `y` next to `x` and X waits on `x`. -/
theorem seek_pre_wake (C : GenContext) (hadj : Adj C.w.g C.y C.x) (t : ℕ)
    (ht : t ≤ C.w.wake C.b) :
    (∀ t', t' ≤ t → C.node t' C.a = C.x ∧ C.node t' C.b ≠ C.x) ∧
      ∃ p2 p1, XWaitM C t p2 p1 := by
  induction t with
  | zero =>
    refine ⟨fun t' ht' => ?_, false, false, rfl, rfl, Or.inl ⟨Nat.zero_le _, rfl, rfl, rfl⟩⟩
    obtain rfl : t' = 0 := by omega
    exact ⟨rfl, fun h => C.x_ne_y h.symm⟩
  | succ t ih =>
    obtain ⟨hH, p2, p1, hX⟩ := ih (by omega)
    have hyn := seek_ynode_pre C (show t ≤ C.w.wake C.b by omega)
    obtain ⟨q2, q1, hX', -⟩ := seek_x_adj C hX (by rw [hyn]; exact hadj)
    refine ⟨fun t' ht' => ?_, q2, q1, hX'⟩
    rcases Nat.lt_or_ge t' (t + 1) with h | h
    · exact hH t' (by omega)
    · obtain rfl : t' = t + 1 := by omega
      exact ⟨hX'.2.1, by rw [seek_ynode_pre C ht]; exact fun h => C.x_ne_y h.symm⟩

/-- The scan of one path node `u = P[j]` (next to `x`), from scan index `m` to the arrival
on the next path node `v = P[j + 1]`: two rounds per probe, one for the advance. -/
theorem seek_scan_loop (C : GenContext) {j : ℕ} {u v : Fin C.w.g.n} {p : ℕ}
    {sk : Option ℕ}
    (hu : C.P[j]? = some u) (hv : C.P[j + 1]? = some v) (hp : p < C.w.g.deg u)
    (hpv : C.w.g.nbr u p = v) (hsk : SkOk C j u sk) (huadj : Adj C.w.g u C.x) :
    ∀ d m s, scanIdx (C.peb u) (C.w.g.deg u) p - m = d →
      m ≤ scanIdx (C.peb u) (C.w.g.deg u) p →
      YAt C s u sk m → (∀ t, t ≤ s → C.node t C.a = C.x ∧ C.node t C.b ≠ C.x) →
      (∃ p2 p1, XWaitM C s p2 p1) →
      ∃ A, s < A ∧ A ≤ s + 2 * d + 1 ∧ C.w.wake C.b ≤ A ∧
        C.node A C.b = v ∧ (C.state A C.b).entry = some (C.w.g.back u p) ∧
        (C.state A C.b).stopped = false ∧
        C.memory A C.b = .pProbe sk true (scanIdx (C.peb u) (C.w.g.deg u) p) ∧
        (∀ t, t ≤ A → C.node t C.a = C.x ∧ C.node t C.b ≠ C.x) ∧ XGood C A := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro m s hd hm hY hH hX
  obtain ⟨p2, p1, hX⟩ := hX
  have hk := seek_scanIdx (c := C.peb u) hp
  have hwb := hY.1
  have hnu := hY.2.1
  obtain ⟨m', hm1, hm2, hne, hn1, he1, hs1, hmem1⟩ := seek_y_path C hv hp hpv hsk hY hm
  have hG1 := seek_x_adj C hX (by rw [hnu]; exact huadj)
  rcases Nat.lt_or_ge m' (scanIdx (C.peb u) (C.w.g.deg u) p) with hlt | hge
  · have hnx := seek_scan_ne_x C hu hv hp hpv hlt
    have hH1 : ∀ t, t ≤ s + 1 → C.node t C.a = C.x ∧ C.node t C.b ≠ C.x := by
      intro t ht
      rcases Nat.lt_or_ge t (s + 1) with h | h
      · exact hH t (by omega)
      · obtain rfl : t = s + 1 := by omega
        obtain ⟨_, _, hX1, _⟩ := hG1
        exact ⟨hX1.2.1, by rw [hn1]; exact hnx⟩
    have hX2 := seek_x_any C hG1
    have hY2 := seek_y_back C hu hv hp hpv hsk hlt hne (by omega) hn1 he1 hs1 hmem1
    have hH2 : ∀ t, t ≤ s + 1 + 1 → C.node t C.a = C.x ∧ C.node t C.b ≠ C.x := by
      intro t ht
      rcases Nat.lt_or_ge t (s + 1 + 1) with h | h
      · exact hH1 t (by omega)
      · obtain rfl : t = s + 1 + 1 := by omega
        obtain ⟨_, _, hX2'⟩ := hX2
        exact ⟨hX2'.2.1, by rw [hY2.2.1]; exact seek_P_ne_x C hu⟩
    obtain ⟨A, hA1, hA2, hrest⟩ := ih (scanIdx (C.peb u) (C.w.g.deg u) p - (m' + 1))
      (by omega) (m' + 1) (s + 1 + 1) rfl (by omega) hY2 hH2 hX2
    exact ⟨A, by omega, by omega, hrest⟩
  · have hmk : m' = scanIdx (C.peb u) (C.w.g.deg u) p := by omega
    subst hmk
    rw [hk.2, hpv] at hn1
    rw [hk.2] at he1
    refine ⟨s + 1, by omega, by omega, by omega, hn1, he1, hs1, hmem1, ?_, hG1⟩
    intro t ht
    rcases Nat.lt_or_ge t (s + 1) with h | h
    · exact hH t (by omega)
    · obtain rfl : t = s + 1 := by omega
      obtain ⟨_, _, hX1, _⟩ := hG1
      exact ⟨hX1.2.1, by rw [hn1]; exact seek_P_ne_x C hv⟩

/-- The degree sum of the first `j` path nodes. -/
def degSum (C : GenContext) (j : ℕ) : ℕ := ((C.P.take j).map C.w.g.deg).sum

theorem seek_degSum_succ (C : GenContext) {j : ℕ} {u : Fin C.w.g.n} (hu : C.P[j]? = some u) :
    degSum C (j + 1) = degSum C j + C.w.g.deg u := by
  unfold degSum; rw [List.take_add_one, hu]; simp

theorem seek_degSum_le (C : GenContext) (j : ℕ) : degSum C j ≤ 3 * C.w.g.n :=
  le_trans (((List.take_sublist j C.P).map C.w.g.deg).sum_le_sum (fun _ _ => Nat.zero_le _))
    C.placement.cost

/-- Y's seeking P-travel through the path nodes `P[0..j]`, all next to `x`. -/
theorem seek_path_reach (C : GenContext) (hadj : Adj C.w.g C.y C.x) : ∀ j, j < C.P.length →
    (∀ l w, l ≤ j → C.P[l]? = some w → Adj C.w.g w C.x) →
    ∃ s u sk, C.P[j]? = some u ∧ SkOk C j u sk ∧ YAt C s u sk 0 ∧
      s ≤ C.w.wake C.b + 2 * degSum C j + j ∧
      (∀ t, t ≤ s → C.node t C.a = C.x ∧ C.node t C.b ≠ C.x) ∧ (∃ p2 p1, XWaitM C s p2 p1) ∧
      ∀ l w, l ≤ j → C.P[l]? = some w → ∃ t, C.node t C.b = w
  | 0, _, _ => by
    obtain ⟨hH, hX⟩ := seek_pre_wake C hadj (C.w.wake C.b) le_rfl
    have hY := seek_y_init C hadj (hH _ le_rfl).1
    have h0 : C.P[0]? = some C.y := List.head?_eq_getElem?.symm.trans C.placement.head
    refine ⟨C.w.wake C.b, C.y, none, h0, Or.inl ⟨rfl, rfl⟩, hY, by omega, hH, hX, ?_⟩
    intro l w hl hw
    obtain rfl : l = 0 := by omega
    rw [h0] at hw; cases hw
    exact ⟨C.w.wake C.b, hY.2.1⟩
  | j + 1, hj, hadjs => by
    obtain ⟨s, u, sk, hu, hsk, hY, hs, hH, hX, hcov⟩ := seek_path_reach C hadj j (by omega)
      (fun l w hl hw => hadjs l w (by omega) hw)
    obtain ⟨v, hv⟩ : ∃ v, C.P[j + 1]? = some v := ⟨C.P[j + 1], List.getElem?_eq_getElem hj⟩
    obtain ⟨p, hp, hpv⟩ := C.placement.step j u v hu hv
    have huadj := hadjs j u (by omega) hu
    have hvadj := hadjs (j + 1) v le_rfl hv
    obtain ⟨A, hA1, hA2, hwA, hnA, heA, hsA, hmA, hHA, hGA⟩ :=
      seek_scan_loop C hu hv hp hpv hsk huadj _ 0 s rfl (Nat.zero_le _) hY hH hX
    obtain ⟨hYA, hskA⟩ :=
      seek_y_arr_adj C hu hv hp hpv hwA hnA heA hsA hmA (hHA A le_rfl).1 hvadj
    have hk := seek_scanIdx (c := C.peb u) hp
    have hSs := seek_degSum_succ C hu
    obtain ⟨_, _, hXA, _⟩ := hGA
    refine ⟨A, v, _, hv, hskA, hYA, by omega, hHA, ⟨_, _, hXA⟩, ?_⟩
    intro l w hl hw
    rcases Nat.lt_or_ge l (j + 1) with h | h
    · exact hcov l w (by omega) hw
    · obtain rfl : l = j + 1 := by omega
      rw [hv] at hw; cases hw
      exact ⟨A, hnA⟩

/-- **Approach, `y` next to `x`**: Y travels the path `P` seeking (`GenOk.induced`, `GenOk.dir`:
the next path node is probed before `x`), and parks on the first path node `bn` not next to
`x`, with `cont = none`. -/
theorem gen_approach_near (C : GenContext) (hadj : Adj C.w.g C.y C.x) :
    ∃ t1 bn an ap cont, t1 ≤ C.w.wake C.b + 7 * C.w.g.n + 2 ∧
      Approached C t1 bn an ap cont := by
  classical
  have hlen : C.P.length ≤ C.w.g.n := by simpa using C.placement.nodup.length_le_card
  have h0 : C.P[0]? = some C.y := List.head?_eq_getElem?.symm.trans C.placement.head
  have hex : ∃ i, ∃ v, C.P[i + 1]? = some v ∧ ¬ Adj C.w.g v C.x := by
    have hL : 0 < C.P.length := (List.getElem?_eq_some_iff.1 h0).1
    obtain ⟨z, hz⟩ : ∃ z, C.P[C.P.length - 1]? = some z :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hfar := C.placement.far _ (by rw [List.getLast?_eq_getElem?]; exact hz)
    rcases Nat.lt_or_ge 1 C.P.length with h | h
    · refine ⟨C.P.length - 2, _, ?_, hfar⟩
      have e : C.P.length - 2 + 1 = C.P.length - 1 := by omega
      rw [e]; exact hz
    · have e : C.P.length - 1 = 0 := by omega
      rw [e, h0] at hz
      cases hz
      exact absurd hadj hfar
  obtain ⟨i, ⟨bn, hbn, hbna⟩, hmin⟩ : ∃ i, (∃ v, C.P[i + 1]? = some v ∧ ¬ Adj C.w.g v C.x) ∧
      ∀ l, l < i → ¬ ∃ v, C.P[l + 1]? = some v ∧ ¬ Adj C.w.g v C.x :=
    ⟨Nat.find hex, Nat.find_spec hex, fun l hl => Nat.find_min hex hl⟩
  have hadjs : ∀ l w, l ≤ i → C.P[l]? = some w → Adj C.w.g w C.x := by
    intro l w hl hw
    cases l with
    | zero => rw [h0] at hw; cases hw; exact hadj
    | succ l => exact Classical.byContradiction fun hna => hmin l (by omega) ⟨w, hw, hna⟩
  have hi : i + 1 < C.P.length := (List.getElem?_eq_some_iff.1 hbn).1
  obtain ⟨s, u, sk, hu, hsk, hY, hs, hH, hX, hcov⟩ :=
    seek_path_reach C hadj i (by omega) hadjs
  obtain ⟨p, hp, hpv⟩ := C.placement.step i u bn hu hbn
  have huadj := hadjs i u le_rfl hu
  obtain ⟨A, hA1, hA2, hwA, hnA, heA, hsA, hmA, hHA, hGA⟩ :=
    seek_scan_loop C hu hbn hp hpv hsk huadj _ 0 s rfl (Nat.zero_le _) hY hH hX
  obtain ⟨hn1, hs1, hm1⟩ := seek_y_arr_far C hwA hnA (List.mem_of_getElem? hbn) heA hsA hmA
    (hHA A le_rfl).1 hbna
  obtain ⟨q, hXq, hq⟩ := seek_x_last C hGA (by rw [hnA]; exact hbna)
  have hk := seek_scanIdx (c := C.peb u) hp
  have hSs := seek_degSum_succ C hu
  have hSle := seek_degSum_le C (i + 1)
  refine ⟨A + 1, bn, u, C.w.g.back u p, none, by omega, by omega, ?_, ?_, hn1, hs1, hm1,
    ⟨q, hXq, hq⟩, ?_⟩
  · exact ⟨hbna, seek_P_ne_x C hbn, huadj, by rw [← hpv]; exact (seek_ports C hp).1,
      by rw [← hpv]; exact (seek_ports C hp).2, i, hu, hbn⟩
  · intro t ht
    rcases Nat.lt_or_ge t (A + 1) with h | h
    · exact hHA t (by omega)
    · obtain rfl : t = A + 1 := by omega
      exact ⟨hXq.2.1, by rw [hn1]; exact seek_P_ne_x C hbn⟩
  · intro _ i' j' u' hi' hj' hji
    have := seek_idx_inj C hi' hbn
    exact hcov j' u' (by omega) hj'

end MobilityMatters.Survey.CollisionFreeExploration.ThreeColourGenSeek
