module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.ThreeColourGenApproach
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.ThreeColourGenSeek

@[expose] public section

/-!
# Three-colour protocol, general case: Y's travel to `z`

Hub task 654 (split of the general-case run of the three-colour protocol, hub task 494),
lemma file of the family `collision-free-exploration` ([Das2025Collisionfree] §2.2,
Theorem 2.2, p. 28; time: remark of §2.3, p. 29). Y ends its hold, retraces its DFS stack and travels the pebbled path to its end `z`, where it stops; X rests on `x`.

| source | Lean name | status |
|---|---|---|
| Y's travel | `gen_travel` | PROVED (hub task 665) |

Proof (hub task 665). X: `xRest r` stays on `x` while `r < 16 n` (`tv_x`). Y ignores the
presence bit in this phase, so its run is followed alone: the hold (`tv_hold`, at most `2n`
rounds on `bn ∉ N[x]`); with a stack, the retrace by the back ports (`tv_retr`, `YPlan`: valid
ports, nodes outside `N[x]`, end `y`, fewer than `n` moves); the P-travel without seeking
(`tv_reach`, from `y` or from `bn` skipping the port to the previous path node): on each path
node the probes in scan order before the next path node are neither `x` (`GenOk.dir`) nor
pebbled `1`/`2` (`GenOk.col`, `GenOk.induced`), two rounds per probe, one per advance
(`tv_scan_loop`, with the scan helpers of `ThreeColourGenSeek`); on `z` every remaining port
is probed (`GenOk.far`: no neighbour is `x`; `tv_end_notP`) and Y stops (`tv_end_loop`).
Rounds: `2n + (n - 1) + 2 Σ deg + |P| ≤ 10 n ≤ 12 n` (`GenOk.cost`, `GenOk.nodup`).
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.ThreeColourGenTravel

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.ThreeColourAlgo
open MobilityMatters.Survey.CollisionFreeExploration.ThreeColourGenApproach

/-! ## X resting on `x` -/

/-- X resting on `x`: from `t2` on, while `k ≤ 16 n`, X stays on `x`, is not stopped, and its memory is `xRest k` after `k` rounds (given `xRest 0` on `x` at `t2`, X awake). -/
theorem tv_x (C : GenContext) {t2 : ℕ} (hwa : C.w.wake C.a ≤ t2)
    (hx : C.node t2 C.a = C.x ∧ (C.state t2 C.a).stopped = false ∧
      C.memory t2 C.a = .xRest 0) :
    ∀ k, k ≤ 16 * C.w.g.n → C.node (t2 + k) C.a = C.x ∧
      (C.state (t2 + k) C.a).stopped = false ∧ C.memory (t2 + k) C.a = .xRest k
  | 0, _ => by simpa using hx
  | k + 1, hk => by
    obtain ⟨h1, h2, h3⟩ := tv_x C hwa hx k (by omega)
    have htr : tr C.w.g.n (C.memory (t2 + k) C.a) (C.view (t2 + k) C.a) =
        (.xRest (k + 1), .stay) := by
      rw [h3]; simp [tr, show k < 16 * C.w.g.n by omega]
    obtain ⟨h4, h5, h6⟩ := ThreeColourGenSeek.seek_stay C (t2 + k) C.a (by omega) h2 htr
    simp only [← Nat.add_assoc]
    exact ⟨h4.trans h1, h5, h6⟩

/-! ## Y: hold and retrace -/

/-- Y holding on `bn`: starting from `yHold c ap cont` at `t2` (Y awake, not stopped), while `c + k ≤ 2 n` Y stays on `bn`, is not stopped, and its memory is `yHold (c + k) ap cont` after `k` rounds. -/
theorem tv_hold (C : GenContext) {t2 c ap : ℕ} {bn : Fin C.w.g.n}
    {cont : Option (List (ℕ × ℕ))} (hwb : C.w.wake C.b ≤ t2)
    (hy : C.node t2 C.b = bn ∧ (C.state t2 C.b).stopped = false ∧
      C.memory t2 C.b = .yHold c ap cont) :
    ∀ k, c + k ≤ 2 * C.w.g.n → C.node (t2 + k) C.b = bn ∧
      (C.state (t2 + k) C.b).stopped = false ∧ C.memory (t2 + k) C.b = .yHold (c + k) ap cont
  | 0, _ => by simpa using hy
  | k + 1, hk => by
    obtain ⟨h1, h2, h3⟩ := tv_hold C hwb hy k (by omega)
    have htr : tr C.w.g.n (C.memory (t2 + k) C.b) (C.view (t2 + k) C.b) =
        (.yHold (c + k + 1) ap cont, .stay) := by
      rw [h3]; simp [tr, show c + k < 2 * C.w.g.n by omega]
    obtain ⟨h4, h5, h6⟩ := ThreeColourGenSeek.seek_stay C (t2 + k) C.b (by omega) h2 htr
    simp only [← Nat.add_assoc]
    exact ⟨h4.trans h1, h5, h6⟩

/-- One more entry of the stack `l` extends the back walk by one move: `backWalk g u (l.take (k+1))` is the neighbour of `backWalk g u (l.take k)` through the back port stored in entry `k` (for `k < l.length`). -/
theorem tv_backWalk_succ (g : CFGraph) : ∀ (l : List (ℕ × ℕ)) (u : Fin g.n) (k : ℕ),
    k < l.length →
    backWalk g u (l.take (k + 1)) = g.nbr (backWalk g u (l.take k)) ((l[k]?.map Prod.snd).getD 0)
  | [], u, k, h => by simp at h
  | (q, b) :: rest, u, 0, _ => by simp [backWalk]
  | (q, b) :: rest, u, k + 1, h => by
    simp only [List.take_succ_cons, backWalk, List.getElem?_cons_succ]
    exact tv_backWalk_succ g rest (g.nbr u b) k (by simp at h; omega)

/-- Y retraces its stack `stk` from `bn` by the stored back ports: if all ports are valid, Y is on `bn` and not stopped at `T` and its transition is `retrStep stk`, then after `k ≤ stk.length` rounds Y is on `backWalk bn (stk.take k)`, not stopped, and its transition is `retrStep (stk.drop k)`. -/
theorem tv_retr (C : GenContext) {T : ℕ} {bn : Fin C.w.g.n} {stk : List (ℕ × ℕ)}
    (hwb : C.w.wake C.b ≤ T)
    (hports : ∀ i, i < stk.length →
      ((stk[i]?.map Prod.snd).getD 0) < C.w.g.deg (backWalk C.w.g bn (stk.take i)))
    (hn : C.node T C.b = bn) (hs : (C.state T C.b).stopped = false)
    (htr : tr C.w.g.n (C.memory T C.b) (C.view T C.b) = retrStep stk (C.view T C.b)) :
    ∀ k, k ≤ stk.length → C.node (T + k) C.b = backWalk C.w.g bn (stk.take k) ∧
      (C.state (T + k) C.b).stopped = false ∧
      tr C.w.g.n (C.memory (T + k) C.b) (C.view (T + k) C.b) =
        retrStep (stk.drop k) (C.view (T + k) C.b)
  | 0, _ => ⟨by simpa [backWalk] using hn, hs, by simpa using htr⟩
  | k + 1, hk => by
    obtain ⟨h1, h2, h3⟩ := tv_retr C hwb hports hn hs htr k (by omega)
    obtain ⟨⟨q, bk⟩, hget⟩ : ∃ e, stk[k]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨hlt, hgk⟩ := List.getElem?_eq_some_iff.1 hget
    have hd : stk.drop k = (q, bk) :: stk.drop (k + 1) := by
      rw [List.drop_eq_getElem_cons hlt, hgk]
    have hp : bk < C.w.g.deg (backWalk C.w.g bn (stk.take k)) := by
      have := hports k hlt
      rwa [hget] at this
    have htr' : tr C.w.g.n (C.memory (T + k) C.b) (C.view (T + k) C.b) =
        (.retr (stk.drop (k + 1)), .move bk) := by
      simp only [h3, hd, retrStep]
    obtain ⟨h4, -, h5, h6⟩ :=
      ThreeColourGenSeek.seek_move C (T + k) C.b (by omega) h2 htr' (by rw [h1]; exact hp)
    rw [← Nat.add_assoc]
    refine ⟨?_, h5, ?_⟩
    · simp [h4, h1, tv_backWalk_succ C.w.g stk bn k hlt, hget]
    · rw [h6]; rfl

/-! ## Y: the P-travel without seeking -/

/-- Y on the path node `u`, about to run `pNodeStep sk false m`. -/
def YAtF (C : GenContext) (s : ℕ) (u : Fin C.w.g.n) (sk : Option ℕ) (m : ℕ) : Prop :=
  C.w.wake C.b ≤ s ∧ C.node s C.b = u ∧ (C.state s C.b).stopped = false ∧
    tr C.w.g.n (C.memory s C.b) (C.view s C.b) = pNodeStep sk false m (C.view s C.b)

/-- A robot whose transition at round `s` is `.stop` (awake, not stopped) stays on its node and is stopped at round `s + 1`. -/
theorem tv_stop (C : GenContext) (s : ℕ) (i : Fin C.w.k) (hw : C.w.wake i ≤ s)
    (hs : (C.state s i).stopped = false) {mem : Mem}
    (htr : tr C.w.g.n (C.memory s i) (C.view s i) = (mem, .stop)) :
    C.node (s + 1) i = C.node s i ∧ (C.state (s + 1) i).stopped = true := by
  have hst := C.awakeStep s i hw hs
  rw [htr] at hst
  refine ⟨?_, ?_⟩
  · show (C.state (s + 1) i).pos = (C.state s i).pos
    rw [hst]; rfl
  · rw [hst]; rfl

/-- One step of `pNodeStep` on a node `u`: the scan index after the skip, and the action. -/
theorem tv_pNode (C : GenContext) {s : ℕ} {u : Fin C.w.g.n} (hn : C.node s C.b = u)
    (sk : Option ℕ) (m : ℕ) :
    ∃ m', m ≤ m' ∧ m' ≤ m + 1 ∧
      (m' < C.w.g.deg u → sk ≠ some (scanPort (C.peb u) (C.w.g.deg u) m')) ∧
      (m < m' → sk = some (scanPort (C.peb u) (C.w.g.deg u) m)) ∧
      pNodeStep sk false m (C.view s C.b) =
        if m' < C.w.g.deg u then
          (.pProbe sk false m', .move (scanPort (C.peb u) (C.w.g.deg u) m'))
        else (.halt, .stop) := by
  have hport := ThreeColourGenSeek.seek_portAt C s hn
  have hdeg : (C.view s C.b).deg = C.w.g.deg u := by
    rw [ThreeColourGenSeek.seek_view_deg, hn]
  by_cases hsm : sk = some (scanPort (C.peb u) (C.w.g.deg u) m)
  · refine ⟨m + 1, by omega, le_rfl, fun hlt => ?_, fun _ => hsm, ?_⟩
    · rw [hsm]; intro h
      have := ThreeColourGenSeek.seek_scanPort_inj (c := C.peb u) (by omega) hlt
        (Option.some.inj h)
      omega
    · simp only [pNodeStep, hport, hdeg]; rw [ite_eq_left hsm]
  · refine ⟨m, le_rfl, by omega, fun _ => hsm, fun h => absurd h (lt_irrefl _), ?_⟩
    simp only [pNodeStep, hport, hdeg]; rw [ite_eq_right hsm]

/-- Y comes back from a probed neighbour (no pebble `1`/`2`) to the path node. -/
theorem tv_back (C : GenContext) {u : Fin C.w.g.n} {q m s : ℕ} {sk : Option ℕ}
    (hq : q < C.w.g.deg u)
    (hc1 : C.peb (C.w.g.nbr u q) ≠ 1) (hc2 : C.peb (C.w.g.nbr u q) ≠ 2)
    (hw : C.w.wake C.b ≤ s) (hn : C.node s C.b = C.w.g.nbr u q)
    (he : (C.state s C.b).entry = some (C.w.g.back u q))
    (hs : (C.state s C.b).stopped = false)
    (hmem : C.memory s C.b = .pProbe sk false m) :
    YAtF C (s + 1) u sk (m + 1) := by
  have hpb : (C.view s C.b).pebble = C.peb (C.w.g.nbr u q) := by
    rw [ThreeColourGenSeek.seek_view_peb, hn]
  have hent : (C.view s C.b).entry = some (C.w.g.back u q) := by
    rw [ThreeColourGenSeek.seek_view_entry, he]
  have htr : tr C.w.g.n (C.memory s C.b) (C.view s C.b) =
      (.pNode sk false (m + 1), .move (C.w.g.back u q)) := by
    rw [hmem]; simp [tr, hpb, hc1, hc2, hent]
  obtain ⟨hpo1, hpo2⟩ := ThreeColourGenSeek.seek_ports C hq
  obtain ⟨h1, -, h3, h4⟩ :=
    ThreeColourGenSeek.seek_move C s C.b hw hs htr (by rw [hn]; exact hpo1)
  refine ⟨by omega, ?_, h3, ?_⟩
  · rw [h1, hn, hpo2]
  · rw [h4]; rfl

/-- Y arrives on the next path node: it continues the P-travel from it, skipping the entry. -/
theorem tv_y_arr (C : GenContext) {j : ℕ} {u v : Fin C.w.g.n} {p m s : ℕ} {sk : Option ℕ}
    (hu : C.P[j]? = some u) (hv : C.P[j + 1]? = some v) (hp : p < C.w.g.deg u)
    (hpv : C.w.g.nbr u p = v) (hw : C.w.wake C.b ≤ s) (hn : C.node s C.b = v)
    (he : (C.state s C.b).entry = some (C.w.g.back u p))
    (hs : (C.state s C.b).stopped = false) (hmem : C.memory s C.b = .pProbe sk false m) :
    YAtF C s v (some (C.w.g.back u p)) 0 ∧
      ThreeColourGenSeek.SkOk C (j + 1) v (some (C.w.g.back u p)) := by
  have hcol : (C.view s C.b).pebble = 1 ∨ (C.view s C.b).pebble = 2 := by
    rw [ThreeColourGenSeek.seek_view_peb, hn]
    exact (C.placement.col v).2 (List.mem_of_getElem? hv)
  have hent : (C.view s C.b).entry = some (C.w.g.back u p) := by
    rw [ThreeColourGenSeek.seek_view_entry, he]
  refine ⟨⟨hw, hn, hs, ?_⟩, Or.inr ⟨u, C.w.g.back u p, by omega, by simpa using hu, rfl,
    by rw [← hpv]; exact (ThreeColourGenSeek.seek_ports C hp).1,
    by rw [← hpv]; exact (ThreeColourGenSeek.seek_ports C hp).2⟩⟩
  rw [hmem]; simp only [tr]; rw [ite_eq_left hcol]; simp [hent]

/-- The scan of a path node `u = P[j]` from scan index `m` to the arrival on `v = P[j + 1]`. -/
theorem tv_scan_loop (C : GenContext) {j : ℕ} {u v : Fin C.w.g.n} {p : ℕ} {sk : Option ℕ}
    (hu : C.P[j]? = some u) (hv : C.P[j + 1]? = some v) (hp : p < C.w.g.deg u)
    (hpv : C.w.g.nbr u p = v) (hsk : ThreeColourGenSeek.SkOk C j u sk) :
    ∀ d m s, ThreeColourGenSeek.scanIdx (C.peb u) (C.w.g.deg u) p - m = d →
      m ≤ ThreeColourGenSeek.scanIdx (C.peb u) (C.w.g.deg u) p →
      YAtF C s u sk m →
      ∃ A, s < A ∧ A ≤ s + 2 * d + 1 ∧ C.w.wake C.b ≤ A ∧
        C.node A C.b = v ∧ (C.state A C.b).entry = some (C.w.g.back u p) ∧
        (C.state A C.b).stopped = false ∧
        C.memory A C.b =
          .pProbe sk false (ThreeColourGenSeek.scanIdx (C.peb u) (C.w.g.deg u) p) ∧
        (∀ t, s ≤ t → t ≤ A → C.node t C.b ≠ C.x) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro m s hd hm hY
  have hk := ThreeColourGenSeek.seek_scanIdx (c := C.peb u) hp
  have hskp := ThreeColourGenSeek.seek_sk_ne_p C hv hpv hsk
  obtain ⟨hw, hn, hs, htr⟩ := hY
  have hux := ThreeColourGenSeek.seek_P_ne_x C hu
  obtain ⟨m', h1, h2, h3, h4, hpe⟩ := tv_pNode C hn sk m
  have hm' : m' ≤ ThreeColourGenSeek.scanIdx (C.peb u) (C.w.g.deg u) p := by
    rcases Nat.lt_or_ge m m' with h | h
    · have hsm := h4 h
      have hne : m ≠ ThreeColourGenSeek.scanIdx (C.peb u) (C.w.g.deg u) p := by
        intro e; rw [e, hk.2] at hsm; exact hskp hsm
      omega
    · omega
  have hlt' : m' < C.w.g.deg u := by omega
  have hne := h3 hlt'
  have hq := ThreeColourGenSeek.seek_scanPort_lt (c := C.peb u) hlt'
  have htr' : tr C.w.g.n (C.memory s C.b) (C.view s C.b) =
      (.pProbe sk false m', .move (scanPort (C.peb u) (C.w.g.deg u) m')) := by
    rw [htr, hpe, ite_eq_left hlt']
  obtain ⟨hn1, he1, hs1, hmem1⟩ :=
    ThreeColourGenSeek.seek_move C s C.b hw hs htr' (by rw [hn]; exact hq)
  rw [hn] at hn1 he1
  rcases Nat.lt_or_ge m' (ThreeColourGenSeek.scanIdx (C.peb u) (C.w.g.deg u) p) with hlt | hge
  · have hnx := ThreeColourGenSeek.seek_scan_ne_x C hu hv hp hpv hlt
    obtain ⟨hc1, hc2⟩ := ThreeColourGenSeek.seek_scan_notP C hu hv hp hpv hsk hlt hne
    have hY2 := tv_back C hq hc1 hc2 (by omega) hn1 he1 hs1 hmem1
    obtain ⟨A, hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8⟩ :=
      ih (ThreeColourGenSeek.scanIdx (C.peb u) (C.w.g.deg u) p - (m' + 1)) (by omega)
        (m' + 1) (s + 1 + 1) rfl (by omega) hY2
    refine ⟨A, by omega, by omega, hA3, hA4, hA5, hA6, hA7, ?_⟩
    intro t ht1 ht2
    by_cases h : t ≤ s + 1
    · by_cases h' : t ≤ s
      · obtain rfl : t = s := by omega
        rw [hn]; exact hux
      · obtain rfl : t = s + 1 := by omega
        rw [hn1]; exact hnx
    · exact hA8 t (by omega) ht2
  · have hmk : m' = ThreeColourGenSeek.scanIdx (C.peb u) (C.w.g.deg u) p := by omega
    subst hmk
    rw [hk.2, hpv] at hn1
    rw [hk.2] at he1
    refine ⟨s + 1, by omega, by omega, by omega, hn1, he1, hs1, hmem1, ?_⟩
    intro t ht1 ht2
    by_cases h' : t ≤ s
    · obtain rfl : t = s := by omega
      rw [hn]; exact hux
    · obtain rfl : t = s + 1 := by omega
      rw [hn1]; exact ThreeColourGenSeek.seek_P_ne_x C hv

/-- Y's P-travel from the path node `P[j0]` up to `P[j]`. -/
theorem tv_reach (C : GenContext) {j0 s0 : ℕ} {u0 : Fin C.w.g.n} {sk0 : Option ℕ}
    (hu0 : C.P[j0]? = some u0) (hsk0 : ThreeColourGenSeek.SkOk C j0 u0 sk0)
    (hY0 : YAtF C s0 u0 sk0 0) :
    ∀ j, j0 ≤ j → j < C.P.length →
    ∃ s u sk, C.P[j]? = some u ∧ ThreeColourGenSeek.SkOk C j u sk ∧ YAtF C s u sk 0 ∧
      s0 ≤ s ∧ s ≤ s0 + 2 * ThreeColourGenSeek.degSum C j + j ∧
      (∀ t, s0 ≤ t → t ≤ s → C.node t C.b ≠ C.x) ∧
      ∀ l w, j0 ≤ l → l ≤ j → C.P[l]? = some w → ∃ t, C.node t C.b = w := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro _
    refine ⟨s0, u0, sk0, hu0, hsk0, hY0, le_rfl, by omega, fun t h1 h2 => ?_,
      fun l w h1 h2 hw => ?_⟩
    · obtain rfl : t = s0 := by omega
      rw [hY0.2.1]; exact ThreeColourGenSeek.seek_P_ne_x C hu0
    · obtain rfl : l = j0 := by omega
      rw [hu0] at hw; cases hw; exact ⟨s0, hY0.2.1⟩
  | succ j hj ih =>
    intro hjl
    obtain ⟨s, u, sk, hu, hsk, hY, hs1, hs2, hH, hcov⟩ := ih (by omega)
    obtain ⟨v, hv⟩ : ∃ v, C.P[j + 1]? = some v := ⟨_, List.getElem?_eq_getElem hjl⟩
    obtain ⟨p, hp, hpv⟩ := C.placement.step j u v hu hv
    obtain ⟨A, hA1, hA2, hwA, hnA, heA, hsA, hmA, hHA⟩ :=
      tv_scan_loop C hu hv hp hpv hsk _ 0 s rfl (Nat.zero_le _) hY
    obtain ⟨hYA, hskA⟩ := tv_y_arr C hu hv hp hpv hwA hnA heA hsA hmA
    have hk := ThreeColourGenSeek.seek_scanIdx (c := C.peb u) hp
    have hSs := ThreeColourGenSeek.seek_degSum_succ C hu
    refine ⟨A, v, _, hv, hskA, hYA, by omega, by omega, ?_, ?_⟩
    · intro t ht1 ht2
      by_cases h : t ≤ s
      · exact hH t ht1 h
      · exact hHA t (by omega) ht2
    · intro l w hl1 hl2 hw
      rcases Nat.lt_or_ge l (j + 1) with h | h
      · exact hcov l w hl1 (by omega) hw
      · obtain rfl : l = j + 1 := by omega
        rw [hv] at hw; cases hw
        exact ⟨A, hnA⟩

/-- On the last path node no neighbour other than the skipped one carries a pebble `1`/`2`. -/
theorem tv_end_notP (C : GenContext) {j : ℕ} {u : Fin C.w.g.n} {m : ℕ} {sk : Option ℕ}
    (hu : C.P[j]? = some u) (hlast : C.P[j + 1]? = none)
    (hsk : ThreeColourGenSeek.SkOk C j u sk) (hmd : m < C.w.g.deg u)
    (hne : sk ≠ some (scanPort (C.peb u) (C.w.g.deg u) m)) :
    C.peb (C.w.g.nbr u (scanPort (C.peb u) (C.w.g.deg u) m)) ≠ 1 ∧
      C.peb (C.w.g.nbr u (scanPort (C.peb u) (C.w.g.deg u) m)) ≠ 2 := by
  have hq := ThreeColourGenSeek.seek_scanPort_lt (c := C.peb u) hmd
  by_contra hc
  have hcol : C.peb (C.w.g.nbr u (scanPort (C.peb u) (C.w.g.deg u) m)) = 1 ∨
      C.peb (C.w.g.nbr u (scanPort (C.peb u) (C.w.g.deg u) m)) = 2 := by
    by_contra h'
    exact hc ⟨fun h1 => h' (Or.inl h1), fun h2 => h' (Or.inr h2)⟩
  have hmem := (C.placement.col _).1 hcol
  obtain ⟨j', hj'⟩ := List.mem_iff_getElem?.1 hmem
  rcases C.placement.induced j j' u _ hu hj' ⟨_, hq, rfl⟩ with h | h
  · subst h
    rw [hlast] at hj'
    simp at hj'
  · rcases hsk with ⟨hj0, -⟩ | ⟨w, e, hj0, hw, rfl, he, hew⟩
    · omega
    · have hjj : j - 1 = j' := by omega
      rw [hjj, hj'] at hw
      have h1 := Option.some.inj hw
      exact hne (congrArg some (C.hw.1.2.2 u _ _ he hq (hew.trans h1.symm)))

/-- On the last path node `u` (not next to `x`) Y probes every remaining port and stops. -/
theorem tv_end_loop (C : GenContext) {j : ℕ} {u : Fin C.w.g.n} {sk : Option ℕ}
    (hu : C.P[j]? = some u) (hlast : C.P[j + 1]? = none)
    (hsk : ThreeColourGenSeek.SkOk C j u sk) (hfar : ¬ Adj C.w.g u C.x) :
    ∀ d m s, C.w.g.deg u - m = d → YAtF C s u sk m →
      ∃ A, s < A ∧ A ≤ s + 2 * d + 1 ∧ C.node A C.b = u ∧ (C.state A C.b).stopped = true ∧
        (∀ t, s ≤ t → t ≤ A → C.node t C.b ≠ C.x) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro m s hd hY
  obtain ⟨hw, hn, hs, htr⟩ := hY
  have hux := ThreeColourGenSeek.seek_P_ne_x C hu
  obtain ⟨m', h1, h2, h3, -, hpe⟩ := tv_pNode C hn sk m
  rcases Nat.lt_or_ge m' (C.w.g.deg u) with hlt | hge
  · have hq := ThreeColourGenSeek.seek_scanPort_lt (c := C.peb u) hlt
    have htr' : tr C.w.g.n (C.memory s C.b) (C.view s C.b) =
        (.pProbe sk false m', .move (scanPort (C.peb u) (C.w.g.deg u) m')) := by
      rw [htr, hpe, ite_eq_left hlt]
    obtain ⟨hn1, he1, hs1, hmem1⟩ :=
      ThreeColourGenSeek.seek_move C s C.b hw hs htr' (by rw [hn]; exact hq)
    rw [hn] at hn1 he1
    obtain ⟨hc1, hc2⟩ := tv_end_notP C hu hlast hsk hlt (h3 hlt)
    have hnx : C.w.g.nbr u (scanPort (C.peb u) (C.w.g.deg u) m') ≠ C.x :=
      fun h => hfar ⟨_, hq, h⟩
    have hY2 := tv_back C hq hc1 hc2 (by omega) hn1 he1 hs1 hmem1
    obtain ⟨A, hA1, hA2, hA3, hA4, hA5⟩ :=
      ih (C.w.g.deg u - (m' + 1)) (by omega) (m' + 1) (s + 1 + 1) rfl hY2
    refine ⟨A, by omega, by omega, hA3, hA4, ?_⟩
    intro t ht1 ht2
    by_cases h : t ≤ s + 1
    · by_cases h' : t ≤ s
      · obtain rfl : t = s := by omega
        rw [hn]; exact hux
      · obtain rfl : t = s + 1 := by omega
        rw [hn1]; exact hnx
    · exact hA5 t (by omega) ht2
  · have htr' : tr C.w.g.n (C.memory s C.b) (C.view s C.b) = (.halt, .stop) := by
      rw [htr, hpe, ite_eq_right (by omega)]
    obtain ⟨hn1, hs1⟩ := tv_stop C s C.b hw hs htr'
    refine ⟨s + 1, by omega, by omega, hn1.trans hn, hs1, ?_⟩
    intro t ht1 ht2
    by_cases h' : t ≤ s
    · obtain rfl : t = s := by omega
      rw [hn]; exact hux
    · obtain rfl : t = s + 1 := by omega
      rw [hn1, hn]; exact hux

/-- Y's P-travel from the path node `P[j0]` to `z`, where it stops. -/
theorem tv_from (C : GenContext) {j0 s0 : ℕ} {u0 : Fin C.w.g.n} {sk0 : Option ℕ}
    (hu0 : C.P[j0]? = some u0) (hsk0 : ThreeColourGenSeek.SkOk C j0 u0 sk0)
    (hY0 : YAtF C s0 u0 sk0 0) :
    ∃ A, s0 < A ∧ A ≤ s0 + 7 * C.w.g.n ∧ C.node A C.b = C.z ∧
      (C.state A C.b).stopped = true ∧ (∀ t, s0 ≤ t → t ≤ A → C.node t C.b ≠ C.x) ∧
      ∀ l w, j0 ≤ l → C.P[l]? = some w → ∃ t, C.node t C.b = w := by
  have hlen : C.P.length ≤ C.w.g.n := by simpa using C.placement.nodup.length_le_card
  have hj0 : j0 < C.P.length := (List.getElem?_eq_some_iff.1 hu0).1
  obtain ⟨s, u, sk, hu, hsk, hY, hs1, hs2, hH, hcov⟩ :=
    tv_reach C hu0 hsk0 hY0 (C.P.length - 1) (by omega) (by omega)
  have hlast : C.P[C.P.length - 1 + 1]? = none := List.getElem?_eq_none_iff.2 (by omega)
  have hzu : C.z = u := by
    unfold GenContext.z
    rw [List.getLast?_eq_getElem?, hu]; rfl
  have hfar : ¬ Adj C.w.g u C.x :=
    C.placement.far u (by rw [List.getLast?_eq_getElem?]; exact hu)
  obtain ⟨A, hA1, hA2, hnA, hsA, hHA⟩ := tv_end_loop C hu hlast hsk hfar _ 0 s rfl hY
  have hSs := ThreeColourGenSeek.seek_degSum_succ C hu
  have hSle := ThreeColourGenSeek.seek_degSum_le C (C.P.length - 1 + 1)
  refine ⟨A, by omega, by omega, hnA.trans hzu.symm, hsA, ?_, ?_⟩
  · intro t ht1 ht2
    by_cases h : t ≤ s
    · exact hH t ht1 h
    · exact hHA t (by omega) ht2
  · intro l w hl hw
    have := (List.getElem?_eq_some_iff.1 hw).1
    exact hcov l w hl (by omega) hw

/-- **Y's travel**: Y ends its hold, retraces its stack to `y` (or stays on `P`), travels `P`
(`GenOk.induced`, `GenOk.dir`, `GenOk.far`; cost `GenOk.cost`) and stops on `z`, while X rests
on `x`; Y visits the path from `bn` on (all of it with a stack). -/
theorem gen_travel (C : GenContext) {t2 c : ℕ} {bn an : Fin C.w.g.n} {ap : ℕ}
    {cont : Option (List (ℕ × ℕ))} (hplan : YPlan C bn an ap cont) (hc : c ≤ 2 * C.w.g.n)
    (hwa : C.w.wake C.a ≤ t2) (hwb : C.w.wake C.b ≤ t2)
    (hx : C.node t2 C.a = C.x ∧ (C.state t2 C.a).stopped = false ∧
      C.memory t2 C.a = .xRest 0)
    (hy : C.node t2 C.b = bn ∧ (C.state t2 C.b).stopped = false ∧
      C.memory t2 C.b = .yHold c ap cont) :
    ∃ t3, t2 ≤ t3 ∧ t3 ≤ t2 + 12 * C.w.g.n ∧
      (∀ t, t2 ≤ t → t ≤ t3 → C.node t C.a = C.x ∧ C.node t C.b ≠ C.x) ∧
      (∀ j u, C.P[j]? = some u → (cont = none → ∀ i, C.P[i + 1]? = some bn → i < j) →
        ∃ t, C.node t C.b = u) ∧
      C.node t3 C.b = C.z ∧ (C.state t3 C.b).stopped = true ∧
      (C.state t3 C.a).stopped = false ∧ C.memory t3 C.a = .xRest (t3 - t2) := by
  obtain ⟨-, hbnx, -, hap, hapn, hcont⟩ := hplan
  have hH := tv_hold C hwb hy (2 * C.w.g.n - c) (by omega)
  rw [show c + (2 * C.w.g.n - c) = 2 * C.w.g.n by omega] at hH
  obtain ⟨T, hTdef⟩ : ∃ T, T = t2 + (2 * C.w.g.n - c) := ⟨_, rfl⟩
  rw [← hTdef] at hH
  obtain ⟨hT1, hT2, hT3⟩ := hH
  have hholdne : ∀ t, t2 ≤ t → t ≤ T → C.node t C.b ≠ C.x := by
    intro t h1 h2
    have := (tv_hold C hwb hy (t - t2) (by omega)).1
    rw [show t2 + (t - t2) = t by omega] at this
    rw [this]; exact hbnx
  obtain ⟨A, hTA, hA, hnA, hsA, hHA, hcov⟩ : ∃ A, T ≤ A ∧ A ≤ T + 8 * C.w.g.n ∧
      C.node A C.b = C.z ∧ (C.state A C.b).stopped = true ∧
      (∀ t, T ≤ t → t ≤ A → C.node t C.b ≠ C.x) ∧
      (∀ j u, C.P[j]? = some u → (cont = none → ∀ i, C.P[i + 1]? = some bn → i < j) →
        ∃ t, C.node t C.b = u) := by
    cases cont with
    | none =>
      obtain ⟨i, hi1, hi2⟩ := hcont
      have hY0 : YAtF C T bn (some ap) 0 := ⟨by omega, hT1, hT2, by rw [hT3]; simp [tr]⟩
      have hsk0 : ThreeColourGenSeek.SkOk C (i + 1) bn (some ap) :=
        Or.inr ⟨an, ap, by omega, by simpa using hi1, rfl, hap, hapn⟩
      obtain ⟨A, hA1, hA2, hA3, hA4, hA5, hA6⟩ := tv_from C hi2 hsk0 hY0
      refine ⟨A, by omega, by omega, hA3, hA4, hA5, fun j u hj hcj => hA6 j u ?_ hj⟩
      have := hcj rfl i hi2
      omega
    | some stk =>
      obtain ⟨hbw, hlen, hst⟩ := hcont
      have htr0 : tr C.w.g.n (C.memory T C.b) (C.view T C.b) = retrStep stk (C.view T C.b) := by
        rw [hT3]; simp [tr]
      have hR := tv_retr C (by omega) (fun i hi => (hst i (by omega)).1 hi) hT1 hT2 htr0
      obtain ⟨hR1, hR2, hR3⟩ := hR stk.length le_rfl
      rw [List.take_length, hbw] at hR1
      rw [List.drop_length] at hR3
      have hY0 : YAtF C (T + stk.length) C.y none 0 := ⟨by omega, hR1, hR2, hR3.trans rfl⟩
      have h0 : C.P[0]? = some C.y := List.head?_eq_getElem?.symm.trans C.placement.head
      obtain ⟨A, hA1, hA2, hA3, hA4, hA5, hA6⟩ := tv_from C h0 (Or.inl ⟨rfl, rfl⟩) hY0
      refine ⟨A, by omega, by omega, hA3, hA4, ?_, fun j u hj _ => hA6 j u (Nat.zero_le _) hj⟩
      intro t ht1 ht2
      by_cases h : t ≤ T + stk.length
      · have hk := (hR (t - T) (by omega)).1
        rw [show T + (t - T) = t by omega] at hk
        rw [hk]; exact (hst (t - T) (by omega)).2.2
      · exact hA5 t (by omega) ht2
  have hX := tv_x C hwa hx
  have hXA := hX (A - t2) (by omega)
  rw [show t2 + (A - t2) = A by omega] at hXA
  refine ⟨A, by omega, by omega, ?_, hcov, hnA, hsA, hXA.2.1, hXA.2.2⟩
  intro t ht1 ht2
  have hXt := (hX (t - t2) (by omega)).1
  rw [show t2 + (t - t2) = t by omega] at hXt
  refine ⟨hXt, ?_⟩
  by_cases h : t ≤ T
  · exact hholdne t ht1 h
  · exact hHA t (by omega) ht2

end MobilityMatters.Survey.CollisionFreeExploration.ThreeColourGenTravel
