module

public import MobilityMatters.Formalization.Bound.LeaderElectionAmoebots.StationaryDirection

@[expose] public section

/-!
# [Chalopin2026Stationary] Theorem 1 at the explicit synchronous reader (hub task #943)

Theorem 1 (p. 6): "There does not exist a terminating algorithm that solves LE under a fair
synchronous scheduler when the initial configuration can contain holes and the particles cannot
move, even if all particles agree on a common direction."  The row
`obligation_lb_Chalopin2026Stationary_stationary_direction_0` is bound to
`model_stationary_direction_explicit_sync` (`StationaryDirectionRuntime.modelExplicitSync`,
hub task #2983): for every uniform program with a terminal marking, some admitted start
(contracted, connected, holes allowed) has a fully synchronous run under some fixed reflection
tuple on which `Stationary.ExplicitGoal` fails.

Proof (the paper's indistinguishability argument, Fig. 2 p. 6).
* `S1` is `ringW`, the six particles `a..f` around the hole `(0,0)`, with the reflection bit set
  on `a`, `e`, `f` (`ringFlip`).  `Sinf` truncated is `pathW L`: `6L` particles on the unfolded
  path of Fig. 2b (blocks `blk` translated by `(-2,4)`, the first block is `windowPos`), all
  unreflected.  The particle `j` of the path is mapped to `j % 6` of `S1`
  (`a_i ↦ a`, …); the relative reflection changes only across the horizontal edges (dark blue
  edges, Note 3 p. 5), whose two port labels are `0` and `3` whatever the reflections.
* Every particle `j` with `1 ≤ j ≤ 6L-2` has the same port-labelled view as `j % 6`
  (`path_nbr`, `ring_nbr`, `good_nbr`, `obs_eq_of`).
* Locality (`locality`): after `t` synchronous rounds, the path particle `j` with
  `t+1 ≤ j` and `j+t+2 ≤ 6L` has the state and the pending messages of `j % 6` in `S1`.
* If the program terminates on `S1` at round `s` with leader `p`, then on `pathW (2s+4)` the two
  particles `6(s+1)+p` and `6(s+2)+p` are in the terminal elected state of `p` at round `s`;
  terminal states absorb (`absorb`), so both are elected when the path's run stabilises:
  two leaders (`no_terminating_sync`).

| source | Lean name | status |
|---|---|---|
| Thm 1 p. 6 (explicit termination impossible, synchronous, holes, common direction) | `obligation_lb_Chalopin2026Stationary_stationary_direction_0_at_model` | PROVED |
| Fig. 2 p. 6, local equivalence of `S1` and the unfolded path | `ring_nbr`, `path_nbr`, `good_nbr` | PROVED |
| synchronous runs depend on the radius-`t` view | `locality` | PROVED |
| `S_2` of the proof is admitted (connected, one particle per node) | `path_start` | PROVED |

Not claimed here (coordinator re-vet of 12 Dec 2026): the implicit `O(n^3)` upper bound
(result row) and the retired moves row.
-/

namespace MobilityMatters.Survey.LeaderElectionAmoebots.Rows.StationaryDirectionRemaining

open MobilityMatters.Formalization
open MobilityMatters.Matter
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Matter
open MobilityMatters.Assemble.Matter.StationaryDirectionRuntime
open MobilityMatters.Survey.LeaderElectionAmoebots.VariantGoals

/-! ## Views from positions -/

/-- **Reading `nbr` from positions.**  With one particle per node (`h : Function.Injective w.pos`),
if `o` is exactly the particle standing at `w.pos i + dirVec g`, where `g` is the global direction of
the local port `e` in the frame `frame (flip i)` of `i` (hypothesis `hs`: `j` is there iff
`o = some j`), then the occupant behind port `e` of `i` is `o`; `none` means the node is empty.
Uses `nbr_eq_none` and `nbr_eq_some`; it reduces `ring_nbr` and `path_nbr` to position
arithmetic. -/
theorem nbr_of_spec {w : World} (h : Function.Injective w.pos) (flip : Fin w.n → Bool)
    (i : Fin w.n) (e : Port) (o : Option (Fin w.n))
    (hs : ∀ j, w.pos j = w.pos i + dirVec ((frame (flip i)).toGlobal e) ↔ o = some j) :
    nbr w flip i e = o := by
  cases o with
  | none => exact nbr_eq_none fun j hj => by simpa using (hs j).1 hj
  | some j => exact nbr_eq_some h ((hs j).2 rfl)

/-- **Equal views through a map `π`.**  If, at every port `e`, the occupant behind `e` of `i` in
`w'` maps under `π` to the occupant behind `e` of `π i` in `w` (`hn`), and for each occupant `j`
the neighbour's own label of the link (`backPort`) agrees with that of `π j` (`hb`), then `i` and
`π i` have the same port-labelled view `obs`.  Used by `locality` at every particle of the region. -/
theorem obs_eq_of {w w' : World} {f : Fin w.n → Bool} {f' : Fin w'.n → Bool}
    {π : Fin w'.n → Fin w.n} {i : Fin w'.n}
    (hn : ∀ e, (nbr w' f' i e).map π = nbr w f (π i) e)
    (hb : ∀ e j, nbr w' f' i e = some j →
      backPort (f' i) (f' j) e = backPort (f (π i)) (f (π j)) e) :
    obs w' f' i = obs w f (π i) := by
  funext e
  unfold obs
  have hne := hn e
  rcases h : nbr w' f' i e with _ | j
  · rw [h] at hne
    rw [← hne]
    rfl
  · rw [h] at hne
    rw [← hne]
    simp [hb e j h]

/-! ## Synchronous runs -/

/-- **State update of a fully synchronous round.**  Under `allActive` every particle is active at
round `t`, so its state at `t + 1` is the state part of `activate` on its state and its input
(view and pending messages) at `t`.  Specialises `state_step`. -/
theorem state_succ {k m : ℕ} (P : Program k m) (w : World) (f : Fin w.n → Bool) (t : ℕ)
    (i : Fin w.n) :
    (run P w f (allActive w.n) (t + 1)).state i =
      (activate P ((run P w f (allActive w.n) t).state i)
        (input w f (run P w f (allActive w.n) t) i)).1 := by
  have := state_step P w f (allActive w.n) t i
  unfold states at this
  rw [this, ite_eq_left (show i ∈ allActive w.n t from Set.mem_univ i)]

/-- **Pending messages after a fully synchronous round.**  Under `allActive` every particle consumed
its inbox at round `t`, so its pending messages at port `e` at `t + 1` are exactly the `arrivals`
of round `t` at that port.  Specialises `chan_step`. -/
theorem chan_succ {k m : ℕ} (P : Program k m) (w : World) (f : Fin w.n → Bool) (t : ℕ)
    (i : Fin w.n) (e : Port) :
    (run P w f (allActive w.n) (t + 1)).chan i e =
      arrivals P w f (allActive w.n t) (run P w f (allActive w.n) t) i e := by
  rw [chan_step, ite_eq_left (show i ∈ allActive w.n t from Set.mem_univ i), List.nil_append]

/-- **Equal arrivals through a map `π`.**  Under fully synchronous rounds (any rounds `t`, `t'`),
the messages arriving at port `e` of `i` in `w'` (configuration `c'`) equal those at port `e` of
`π i` in `w` (configuration `c`), when the occupants behind `e` correspond under `π` (`hn`) and,
for the occupant `j`, the back port labels and the outputs `outOf` of `j` and `π j` agree (`hb`).
The inductive step of `locality` for the pending messages. -/
theorem arrivals_eq {k m : ℕ} (P : Program k m) {w w' : World} {f : Fin w.n → Bool}
    {f' : Fin w'.n → Bool} {π : Fin w'.n → Fin w.n} (t t' : ℕ) (c : Conf k m w.n)
    (c' : Conf k m w'.n) (i : Fin w'.n) (e : Port)
    (hn : (nbr w' f' i e).map π = nbr w f (π i) e)
    (hb : ∀ j, nbr w' f' i e = some j →
      backPort (f' i) (f' j) e = backPort (f (π i)) (f (π j)) e ∧
      outOf P w' f' c' j = outOf P w f c (π j)) :
    arrivals P w' f' (allActive w'.n t') c' i e = arrivals P w f (allActive w.n t) c (π i) e := by
  rcases h : nbr w' f' i e with _ | j
  · rw [h] at hn
    have h2 : nbr w f (π i) e = none := hn.symm
    simp only [arrivals, h, h2]
  · rw [h] at hn
    have h2 : nbr w f (π i) e = some (π j) := hn.symm
    obtain ⟨hbp, ho⟩ := hb j h
    simp only [arrivals, h, h2]
    rw [ite_eq_left (show j ∈ allActive w'.n t' from Set.mem_univ j),
      ite_eq_left (show π j ∈ allActive w.n t from Set.mem_univ _), hbp, ho]

/-- **Locality of synchronous runs**: on a region `G t` that shrinks by one hop per round and
whose particles see what their images see, the synchronous run of `w'` copies that of `w`. -/
theorem locality {k m : ℕ} (P : Program k m) {w w' : World} {f : Fin w.n → Bool}
    {f' : Fin w'.n → Bool} (π : Fin w'.n → Fin w.n) (G : ℕ → Fin w'.n → Prop)
    (hmono : ∀ t i, G (t + 1) i → G t i)
    (hn : ∀ t i, G t i → ∀ e, (nbr w' f' i e).map π = nbr w f (π i) e)
    (hb : ∀ t i, G t i → ∀ e j, nbr w' f' i e = some j →
      backPort (f' i) (f' j) e = backPort (f (π i)) (f (π j)) e)
    (hG : ∀ t i, G (t + 1) i → ∀ e j, nbr w' f' i e = some j → G t j) :
    ∀ t i, G t i →
      (run P w' f' (allActive w'.n) t).state i = (run P w f (allActive w.n) t).state (π i) ∧
      (run P w' f' (allActive w'.n) t).chan i = (run P w f (allActive w.n) t).chan (π i) := by
  intro t
  induction t with
  | zero => intro i _; exact ⟨rfl, rfl⟩
  | succ t ih =>
    intro i hi
    have hi0 := hmono t i hi
    have hout : ∀ j, G t j → outOf P w' f' (run P w' f' (allActive w'.n) t) j =
        outOf P w f (run P w f (allActive w.n) t) (π j) := by
      intro j hj
      obtain ⟨hsj, hcj⟩ := ih j hj
      have hoj := obs_eq_of (hn t j hj) (hb t j hj)
      unfold outOf input
      rw [hsj, hcj, hoj]
    obtain ⟨hs, hc⟩ := ih i hi0
    have hoi := obs_eq_of (hn t i hi0) (hb t i hi0)
    refine ⟨?_, funext fun e => ?_⟩
    · rw [state_succ, state_succ]
      unfold input
      rw [hs, hc, hoi]
    · rw [chan_succ, chan_succ]
      exact arrivals_eq P t t _ _ i e (hn t i hi0 e)
        fun j hj => ⟨hb t i hi0 e j hj, hout j (hG t i hi e j hj)⟩

/-- Terminal states absorb on a synchronous run. -/
theorem absorb (A : SyncAlgo) (w : World) (f : Fin w.n → Bool) (T : ℕ) (i : Fin w.n)
    (h : A.term.terminal ((run A.prog w f (allActive w.n) T).state i) = true) :
    ∀ t, T ≤ t → (run A.prog w f (allActive w.n) t).state i =
      (run A.prog w f (allActive w.n) T).state i := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t _ ih =>
    rw [state_succ, ih, A.term.absorbs _ h]

/-! ## The ring `S1` (Fig. 2a) -/

/-- The port, in the unreflected frame, from the `r`-th particle of a block to the next one. -/
def nxt : ℕ → ZMod 6
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 2 | _ => 1

/-- The port to the previous particle. -/
def prv : ℕ → ZMod 6
  | 0 => 4 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 0 | _ => 5

/-- The reflections of `S1`: `a`, `e`, `f` are reflected (Thm 1's proof, p. 6). -/
def ringFlip : Fin 6 → Bool := ![true, false, false, false, true, true]

/-- The intended neighbour table of `S1`: from the ring particle `r`, its own port `nxt r` leads to
`r + 1` and its own port `prv r` to `r - 1` (indices mod 6), every other port is empty.  The
labels are in each particle's own frame under `ringFlip`; `ring_nbr` checks this table. -/
def ringSpec (r : Fin 6) (e : Port) : Option (Fin 6) :=
  if e = nxt r.val then some ⟨(r.val + 1) % 6, Nat.mod_lt _ (by norm_num)⟩
  else if e = prv r.val then some ⟨(r.val + 5) % 6, Nat.mod_lt _ (by norm_num)⟩ else none

/-- The six particles of `S1` (`ringPos`) occupy six distinct nodes (by `decide`). -/
theorem ring_injective : Function.Injective ringW.pos := by
  show ∀ i j : Fin 6, ringPos i = ringPos j → i = j
  decide

/-- **Port-labelled neighbours of `S1`** (Fig. 2a p. 6): with the reflections `ringFlip`, the
occupant behind port `e` of the ring particle `r` is `ringSpec r e`.  Proved from `nbr_of_spec`
by a finite check over the 6 particles, 6 ports and 6 candidates. -/
theorem ring_nbr (r : Fin 6) (e : Port) : nbr ringW ringFlip r e = ringSpec r e := by
  apply nbr_of_spec ring_injective
  revert r e
  show ∀ (r : Fin 6) (e : ZMod 6) (j : Fin 6),
    ringPos j = ringPos r + dirVec ((frame (ringFlip r)).toGlobal e) ↔ ringSpec r e = some j
  decide

/-! ## The unfolded path (Fig. 2b) -/

/-- One block `a, b, c, d, e, f` of the unfolded path (the first six nodes of `windowPos`). -/
def blk : ℕ → Node
  | 0 => (0, 0) | 1 => (1, 0) | 2 => (1, 1) | 3 => (0, 2) | 4 => (-1, 2) | _ => (-2, 3)

/-- The `j`-th particle of the unfolded path: block `j / 6` translated by `(-2, 4)` per block. -/
def pathPos (j : ℕ) : Node :=
  (-2 * ((j / 6 : ℕ) : ℤ), 4 * ((j / 6 : ℕ) : ℤ)) + blk (j % 6)

/-- The truncated unfolded path `S_2` with `L` blocks: `6 * L` particles, particle `j` at
`pathPos j`. -/
abbrev pathW (L : ℕ) : World := ⟨6 * L, fun i => pathPos i.val⟩

/-- Finite check for `blk_y`. -/
theorem blk_y' : ∀ r : Fin 6, 0 ≤ (blk r.val).2 ∧ (blk r.val).2 ≤ 3 := by decide

/-- The second coordinate of a block node lies in `[0, 3]`; with `dir_y` it pins down the block
index of a lattice neighbour in `pathPos_adj` and `pathPos_injective`. -/
theorem blk_y (r : ℕ) (h : r < 6) : 0 ≤ (blk r).2 ∧ (blk r).2 ≤ 3 := blk_y' ⟨r, h⟩

/-- The second coordinate of a unit vector `dirVec g` lies in `[-1, 1]`. -/
theorem dir_y : ∀ g : ZMod 6, -1 ≤ (dirVec g).2 ∧ (dirVec g).2 ≤ 1 := by decide

/-- Finite check for `blk_inj`. -/
theorem blk_inj' : ∀ r r' : Fin 6, blk r.val = blk r'.val → r.val = r'.val := by decide

/-- The six nodes of a block are distinct. -/
theorem blk_inj (r : ℕ) (h : r < 6) (r' : ℕ) (h' : r' < 6) (e : blk r = blk r') : r = r' :=
  blk_inj' ⟨r, h⟩ ⟨r', h'⟩ e

/-- Finite check for `blk_next`. -/
theorem blk_next' : ∀ r : Fin 5, blk (r.val + 1) = blk r.val + dirVec (nxt r.val) := by decide

/-- Inside a block, node `r + 1` (`r < 5`) is the neighbour of node `r` in direction `nxt r`. -/
theorem blk_next (r : ℕ) (h : r < 5) : blk (r + 1) = blk r + dirVec (nxt r) := blk_next' ⟨r, h⟩

/-- Across blocks: the first node of the next block (`blk 0` translated by `(-2, 4)`) is the
neighbour of the last node `blk 5` in direction `nxt 5`. -/
theorem blk_wrap : blk 0 + ((-2, 4) : Node) = blk 5 + dirVec (nxt 5) := by decide

/-- Finite check for `prv_succ`. -/
theorem prv_succ' : ∀ r : Fin 6, prv ((r.val + 1) % 6) = nxt r.val + 3 := by decide

/-- The port back from particle `r + 1` (mod 6) to `r` is the opposite direction of `nxt r`:
`prv ((r + 1) % 6) = nxt r + 3`. -/
theorem prv_succ (r : ℕ) (h : r < 6) : prv ((r + 1) % 6) = nxt r + 3 := prv_succ' ⟨r, h⟩

/-- Finite check for `nxt_ne_prv`. -/
theorem nxt_ne_prv' : ∀ r : Fin 6, nxt r.val ≠ prv r.val := by decide

/-- The forward and backward ports of a block position differ, so the two path neighbours sit
behind different ports. -/
theorem nxt_ne_prv (r : ℕ) (h : r < 6) : nxt r ≠ prv r := nxt_ne_prv' ⟨r, h⟩

/-- Finite check for `core0`. -/
theorem core0' : ∀ r r' : Fin 6, ∀ g : ZMod 6, blk r'.val = blk r.val + dirVec g →
    (r'.val = r.val + 1 ∧ g = nxt r.val) ∨ (r.val = r'.val + 1 ∧ g = prv r.val) := by decide

/-- Lattice neighbours inside one block: if `blk r'` is `blk r` plus a unit vector `dirVec g`, then
`r'` is the next index with `g = nxt r`, or the previous one with `g = prv r`. -/
theorem core0 (r : ℕ) (h : r < 6) (r' : ℕ) (h' : r' < 6) (g : ZMod 6) (e : blk r' = blk r + dirVec g) :
    (r' = r + 1 ∧ g = nxt r) ∨ (r = r' + 1 ∧ g = prv r) := core0' ⟨r, h⟩ ⟨r', h'⟩ g e

/-- Finite check for `coreU`. -/
theorem coreU' : ∀ r r' : Fin 6, ∀ g : ZMod 6,
    blk r'.val + ((-2, 4) : Node) = blk r.val + dirVec g → r.val = 5 ∧ r'.val = 0 ∧ g = nxt r.val := by
  decide

/-- Lattice neighbours from a block to the next block: only the last node `r = 5` touches the first
node `r' = 0` of the next block, in direction `nxt 5`. -/
theorem coreU (r : ℕ) (h : r < 6) (r' : ℕ) (h' : r' < 6) (g : ZMod 6)
    (e : blk r' + ((-2, 4) : Node) = blk r + dirVec g) : r = 5 ∧ r' = 0 ∧ g = nxt r :=
  coreU' ⟨r, h⟩ ⟨r', h'⟩ g e

/-- Finite check for `coreD`. -/
theorem coreD' : ∀ r r' : Fin 6, ∀ g : ZMod 6,
    blk r'.val = blk r.val + dirVec g + ((-2, 4) : Node) → r.val = 0 ∧ r'.val = 5 ∧ g = prv r.val := by
  decide

/-- Lattice neighbours from a block to the previous block: only the first node `r = 0` touches the
last node `r' = 5` of the previous block, in direction `prv 0`. -/
theorem coreD (r : ℕ) (h : r < 6) (r' : ℕ) (h' : r' < 6) (g : ZMod 6)
    (e : blk r' = blk r + dirVec g + ((-2, 4) : Node)) : r = 0 ∧ r' = 5 ∧ g = prv r :=
  coreD' ⟨r, h⟩ ⟨r', h'⟩ g e

/-- Consecutive path particles are adjacent: `j + 1` is the neighbour of `j` in direction
`nxt (j % 6)` (by `blk_next` inside a block and `blk_wrap` across blocks). -/
theorem pathPos_next (j : ℕ) : pathPos (j + 1) = pathPos j + dirVec (nxt (j % 6)) := by
  unfold pathPos
  by_cases h5 : j % 6 < 5
  · rw [show (j + 1) / 6 = j / 6 by omega, show (j + 1) % 6 = j % 6 + 1 by omega,
      blk_next _ h5, add_assoc]
  · have e5 : j % 6 = 5 := by omega
    rw [show (j + 1) / 6 = j / 6 + 1 by omega, show (j + 1) % 6 = 0 by omega, e5,
      add_assoc, ← blk_wrap]
    ext <;> simp <;> ring

/-- Conversely `k` is the neighbour of `k + 1` in direction `prv ((k + 1) % 6)`, the opposite of
`nxt (k % 6)` (`prv_succ`, `dirVec_add_three`). -/
theorem pathPos_prev (k : ℕ) : pathPos k = pathPos (k + 1) + dirVec (prv ((k + 1) % 6)) := by
  rw [show (k + 1) % 6 = (k % 6 + 1) % 6 by omega, prv_succ _ (Nat.mod_lt _ (by norm_num)),
    dirVec_add_three, pathPos_next]
  abel

/-- The lattice neighbours of a path particle are its two path neighbours. -/
theorem pathPos_adj (j k : ℕ) (g : ZMod 6) :
    pathPos k = pathPos j + dirVec g ↔
      (k = j + 1 ∧ g = nxt (j % 6)) ∨ (k + 1 = j ∧ g = prv (j % 6)) := by
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [pathPos, Prod.fst_add, Prod.snd_add] at h1 h2
    have hr := Nat.mod_lt j (show 6 > 0 by norm_num)
    have hr' := Nat.mod_lt k (show 6 > 0 by norm_num)
    have by1 := blk_y _ hr
    have by2 := blk_y _ hr'
    have dy := dir_y g
    have hq : k / 6 = j / 6 ∨ k / 6 = j / 6 + 1 ∨ k / 6 + 1 = j / 6 := by omega
    rcases hq with hq | hq | hq
    · have hb : blk (k % 6) = blk (j % 6) + dirVec g := by
        rw [hq] at h1 h2
        ext <;> simp <;> omega
      rcases core0 _ hr _ hr' g hb with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl ⟨by omega, b⟩
      · exact Or.inr ⟨by omega, b⟩
    · have hb : blk (k % 6) + ((-2, 4) : Node) = blk (j % 6) + dirVec g := by
        rw [hq] at h1 h2
        push_cast at h1 h2
        ext <;> simp <;> omega
      obtain ⟨a, b, c⟩ := coreU _ hr _ hr' g hb
      exact Or.inl ⟨by omega, c⟩
    · have hb : blk (k % 6) = blk (j % 6) + dirVec g + ((-2, 4) : Node) := by
        rw [← hq] at h1 h2
        push_cast at h1 h2
        ext <;> simp <;> omega
      obtain ⟨a, b, c⟩ := coreD _ hr _ hr' g hb
      exact Or.inr ⟨by omega, c⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact pathPos_next j
    · exact pathPos_prev k

/-- Distinct path indices occupy distinct nodes (one particle per node in `pathW L`). -/
theorem pathPos_injective (j k : ℕ) (h : pathPos j = pathPos k) : j = k := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [pathPos, Prod.fst_add, Prod.snd_add] at h1 h2
  have hr := Nat.mod_lt j (show 6 > 0 by norm_num)
  have hr' := Nat.mod_lt k (show 6 > 0 by norm_num)
  have by1 := blk_y _ hr
  have by2 := blk_y _ hr'
  have hq : j / 6 = k / 6 := by omega
  have hb : blk (j % 6) = blk (k % 6) := by
    rw [hq] at h1 h2
    ext <;> omega
  have := blk_inj _ hr _ hr' hb
  omega

/-- A chain of lattice neighbours is connected. -/
theorem connected_of_chain {N : ℕ} (hN : 0 < N) (point : Fin N → Node)
    (edge : ∀ i (h : i + 1 < N), lattice.Adj (point ⟨i, by omega⟩) (point ⟨i + 1, h⟩)) :
    ConnectedShape (Set.range point) := by
  let vertex (i : Fin N) : Set.range point := ⟨point i, ⟨i, rfl⟩⟩
  have rooted (i : ℕ) (hi : i < N) :
      (induced (Set.range point)).Reachable (vertex ⟨0, hN⟩) (vertex ⟨i, hi⟩) := by
    induction i with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ i ih =>
      exact (ih (by omega)).trans (SimpleGraph.Adj.reachable
        (SimpleGraph.induce_adj.mpr (edge i hi)))
  refine SimpleGraph.Connected.mk (preconnected := ?_) (nonempty := ⟨vertex ⟨0, hN⟩⟩)
  intro x y
  obtain ⟨i, hi⟩ := x.property
  obtain ⟨j, hj⟩ := y.property
  have hx : vertex i = x := Subtype.ext hi
  have hy : vertex j = y := Subtype.ext hj
  rw [← hx, ← hy]
  exact (rooted i.val i.isLt).symm.trans (rooted j.val j.isLt)

/-- The truncated unfolded path `S_2` is an admitted start. -/
theorem path_start (L : ℕ) (hL : 0 < L) : Start (pathW L) :=
  ⟨show 0 < 6 * L by omega, fun i j h => Fin.ext (pathPos_injective _ _ h),
    connected_of_chain (show 0 < 6 * L by omega) _ fun i _ => ⟨nxt (i % 6), pathPos_next i⟩⟩

/-- The image of a path particle in `S1`. -/
def proj (L : ℕ) (i : Fin (6 * L)) : Fin 6 := ⟨i.val % 6, Nat.mod_lt _ (by norm_num)⟩

/-- The reflections of the path `S_2`: no particle is reflected (Thm 1's proof, p. 6). -/
def pathFlip (L : ℕ) : Fin (6 * L) → Bool := fun _ => false

/-- In the unreflected frame a local port is its global direction. -/
theorem frame_false (e : Port) : (frame false).toGlobal e = e := by
  simp [frame, LocalOrientation.toGlobal]

/-- **Port-labelled neighbours of an inner path particle** (Fig. 2b p. 6): for `1 ≤ i` and
`i + 2 ≤ 6L` (so both `i - 1` and `i + 1` exist), the occupant behind port `e` of `i` is `i + 1`
at port `nxt (i % 6)`, `i - 1` at port `prv (i % 6)`, and empty otherwise.  From `nbr_of_spec`,
`pathPos_adj` and `nxt_ne_prv`. -/
theorem path_nbr (L : ℕ) (i : Fin (6 * L)) (h1 : 1 ≤ i.val) (h2 : i.val + 2 ≤ 6 * L)
    (e : Port) :
    nbr (pathW L) (pathFlip L) i e =
      if e = nxt (i.val % 6) then some ⟨i.val + 1, show i.val + 1 < 6 * L by omega⟩
      else if e = prv (i.val % 6) then some ⟨i.val - 1, show i.val - 1 < 6 * L by omega⟩ else none := by
  apply nbr_of_spec (fun a b h => Fin.ext (pathPos_injective _ _ h))
  intro j
  show pathPos j.val = pathPos i.val + dirVec ((frame false).toGlobal e) ↔ _
  rw [frame_false, pathPos_adj]
  have hne := nxt_ne_prv _ (Nat.mod_lt i.val (show 6 > 0 by norm_num))
  split_ifs with ha hb
  · subst ha
    simp only [Option.some.injEq, Fin.ext_iff]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact h.symm
      · exact absurd h hne
    · intro h; exact Or.inl ⟨h.symm, by trivial⟩
  · subst hb
    simp only [Option.some.injEq, Fin.ext_iff]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact absurd h ha
      · omega
    · intro h; exact Or.inr ⟨by omega, by trivial⟩
  · simp only [iff_false]
    rintro (⟨-, h⟩ | ⟨-, h⟩)
    · exact ha h
    · exact hb h

/-- The neighbour's label of the forward link is the same on the unreflected path as on `S1` under
`ringFlip` (finite check over the six links of the ring); across the horizontal links the
reflections differ but the labels are `0` and `3` in either frame (Note 3 p. 5). -/
theorem bp_next : ∀ r : Fin 6, backPort false false (nxt r.val) =
    backPort (ringFlip r) (ringFlip ⟨(r.val + 1) % 6, Nat.mod_lt _ (by norm_num)⟩) (nxt r.val) := by
  decide

/-- The same for the backward link from `r` to `r - 1` (mod 6). -/
theorem bp_prev : ∀ r : Fin 6, backPort false false (prv r.val) =
    backPort (ringFlip r) (ringFlip ⟨(r.val + 5) % 6, Nat.mod_lt _ (by norm_num)⟩) (prv r.val) := by
  decide

/-- The good region after `t` rounds. -/
def good (L t : ℕ) (i : Fin (6 * L)) : Prop := t + 1 ≤ i.val ∧ i.val + t + 2 ≤ 6 * L

/-- **Local equivalence on the good region.**  A path particle `i` in `good L t` has, at every port
`e`, the neighbour `π`-related to the neighbour of `proj L i` in `S1` (`π = proj L`), the same
neighbour's label of the link, and its neighbour is `i + 1` or `i - 1`.  These are the hypotheses
`hn`, `hb` and (with the index bound) `hG` of `locality` in `no_terminating_sync`. -/
theorem good_nbr (L t : ℕ) (i : Fin (6 * L)) (hi : good L t i) (e : Port) :
    (nbr (pathW L) (pathFlip L) i e).map (proj L) = nbr ringW ringFlip (proj L i) e ∧
      ∀ j, nbr (pathW L) (pathFlip L) i e = some j →
        backPort (pathFlip L i) (pathFlip L j) e =
          backPort (ringFlip (proj L i)) (ringFlip (proj L j)) e ∧
        (j.val = i.val + 1 ∨ j.val + 1 = i.val) := by
  have hi1 : 1 ≤ i.val := by unfold good at hi; omega
  have hi2 : i.val + 2 ≤ 6 * L := by unfold good at hi; omega
  rw [path_nbr L i hi1 hi2, ring_nbr]
  unfold ringSpec
  have hp : (proj L i).val = i.val % 6 := rfl
  simp only [hp]
  split_ifs with ha hb
  · refine ⟨?_, ?_⟩
    · simp only [Option.map_some, Option.some.injEq, proj, Fin.ext_iff]
      omega
    · rintro j hj
      simp only [Option.some.injEq] at hj
      subst hj ha
      refine ⟨?_, Or.inl rfl⟩
      have := bp_next (proj L i)
      rw [hp] at this
      convert this using 3
      all_goals first | rfl | (apply Fin.ext; simp only [proj]; omega)
  · refine ⟨?_, ?_⟩
    · simp only [Option.map_some, Option.some.injEq, proj, Fin.ext_iff]
      omega
    · rintro j hj
      simp only [Option.some.injEq] at hj
      subst hj hb
      refine ⟨?_, Or.inr (by simp; omega)⟩
      have := bp_prev (proj L i)
      rw [hp] at this
      convert this using 3
      all_goals first | rfl | (apply Fin.ext; simp only [proj]; omega)
  · exact ⟨rfl, fun j hj => absurd hj (by simp)⟩

/-- **Theorem 1 p. 6**: no program with a terminal marking solves every admitted start. -/
theorem no_terminating_sync (A : SyncAlgo) (hS : ∀ w, Start w → SolvesSync A w) : False := by
  obtain ⟨-, h1⟩ := hS ringW ring_start
  obtain ⟨T, ⟨-, p, hp, -⟩, hterm⟩ := h1 ringFlip (allActive 6) (allActive_fsync 6)
  have hLpos : 0 < 2 * T + 4 := by omega
  obtain ⟨-, h2⟩ := hS (pathW (2 * T + 4)) (path_start _ hLpos)
  obtain ⟨T', ⟨hstab', q, hq, -⟩, -⟩ :=
    h2 (pathFlip _) (allActive _) (allActive_fsync _)
  have loc := locality A.prog (w := ringW) (w' := pathW (2 * T + 4)) (f := ringFlip)
    (f' := pathFlip _) (proj _) (good _)
    (fun t i hi => ⟨by unfold good at hi; omega, by unfold good at hi; omega⟩)
    (fun t i hi e => (good_nbr _ t i hi e).1)
    (fun t i hi e j hj => ((good_nbr _ t i hi e).2 j hj).1)
    (fun t i hi e j hj => by
      have hji := ((good_nbr _ (t + 1) i hi e).2 j hj).2
      unfold good at hi ⊢
      omega)
  have hp6 : p.val < 6 := p.isLt
  -- the two copies of the leader `p`
  have elected_copy : ∀ c : ℕ, (hc : 6 * (T + c) + p.val < 6 * (2 * T + 4)) → 1 ≤ c → c ≤ 2 →
      A.prog.elected (states A.prog (pathW (2 * T + 4)) (pathFlip _) (allActive _) T'
        ⟨6 * (T + c) + p.val, hc⟩) = true := by
    intro c hc hc1 hc2
    set j : Fin (6 * (2 * T + 4)) := ⟨6 * (T + c) + p.val, hc⟩
    have hgood : good (2 * T + 4) T j := by
      unfold good
      simp only [j]
      omega
    have hproj : proj _ j = p := by
      apply Fin.ext
      simp only [proj, j]
      omega
    obtain ⟨hs, -⟩ := loc T j hgood
    rw [hproj] at hs
    have hterm' : A.term.terminal
        ((run A.prog (pathW (2 * T + 4)) (pathFlip _) (allActive _) T).state j) = true := by
      rw [hs]; exact hterm p
    have hab := absorb A (pathW (2 * T + 4)) (pathFlip _) T j hterm' (max T T') (le_max_left _ _)
    have hst := hstab' (max T T') (le_max_right _ _) j
    unfold states at hst ⊢
    rw [← hst, hab, hs]
    exact (hp p).mpr rfl
  have e1 := (hq _).mp (elected_copy 1 (by omega) le_rfl (by norm_num))
  have e2 := (hq _).mp (elected_copy 2 (by omega) (by norm_num) le_rfl)
  have := congrArg Fin.val (e1.trans e2.symm)
  simp at this

/-- **Row `obligation_lb_Chalopin2026Stationary_stationary_direction_0`** at its bound model
(`model_stationary_direction_explicit_sync`): [Chalopin2026Stationary] Theorem 1 p. 6. -/
theorem obligation_lb_Chalopin2026Stationary_stationary_direction_0_at_model :
    Claims.leader_election_amoebots.obligation_lb_Chalopin2026Stationary_stationary_direction_0_at_model := by
  rintro ⟨A, C, -, -, -, -, hs⟩
  exact no_terminating_sync A fun w hw => hs w ⟨hw, trivial⟩

end MobilityMatters.Survey.LeaderElectionAmoebots.Rows.StationaryDirectionRemaining
