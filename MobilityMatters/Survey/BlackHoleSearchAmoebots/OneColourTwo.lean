module
public import MobilityMatters.Survey.BlackHoleSearchAmoebots.OneColourBent
@[expose] public section
/-!
# One colour and the proximity goal: any number of enabled particles, unless a particle pushes into the node of a fellow

Hub task #7507 (continues #7499 and #7500). Model: `model_proximity` of `ParticleModel.lean`, unchanged, with its declared
restrictions (three particles, no Δ start), rotations fixed for the run. Source: [DiLuna2026Proximity], arXiv
2611.12170v1; pages are PDF pages. The source gives the particles a common chirality only (p. 3) and a fair asynchronous
scheduler (p. 4), so the adversary chooses the rotations and the order of the looks and moves.

`Free rule`: the rule does not use the compass. `Start s`: three different nodes, connected, not a Δ. `Hex n y`: the node
`y` is within `n` hops of the origin. `ReachesClash rule w`: in some configuration that is reached in the instance `w` (turns
of one particle, and turns in which two particles look before both move) a particle wants to expand to the node of a living
fellow. No theorem here has a hypothesis on the number of enabled particles.

| Source | Lean name | Status |
|---|---|---|
| Corollary 2, second half (p. 6): 3 particles, 1 colour, proximity goal; row `obligation_lb_DiLuna2026Proximity_proximity_1` | `cor2_three_one` (`Lower.lean`) | STATED ONLY; neither proved nor refuted here. Rules with compass are open |
| not in the source, (1) of the task and more: **from every admitted start, bent or straight, a rule without compass fails or reaches a clash** | `oneColourTwo_fails` | PROVED: some black hole within 7 hops of a named particle gives an admitted instance that is not solved, for every output rule, or in which a clash is reached. Hypotheses: `Free rule`; `A.Proper`; `Start s`; the area contains all nodes within 9 hops of one particle |
| not in the source, (1) of the task with a condition on the rule only | `oneColourTwo_noPush_fails` | PROVED. Hypotheses: as before, and the rule never expands toward a neighbour node on which it sees a fellow |
| not in the source, (2) and (3) of the task for **the straight start: no rule without compass solves its instances**, clash or not | `oneColourTwo_straight` | PROVED. Hypotheses: `Free rule`; `A.Proper`; `Start s`; the fellows of particle `i` are at `s i + dirVec d` and `s i + dirVec (3 + d)`; the area contains all nodes within 9 hops of one particle |
| not in the source, (2) and (3) of the task for the bent starts: rules that reach a clash | - | NOT FORMALISED; open. The search finds tables that this adversary does not defeat, see below |

**No survey row is proved here.** That a rule without compass fails on *some* admitted instance was known
(`oneColourFixed_noCompass_fails`, one named instance with the straight start). New is that it fails from the straight start
on every area that is not too small, and that from a bent start it fails too unless it reaches a clash. `oneColourBent_fails`
(#7500) needs at most one enabled particle in the reached configurations, but no condition on clashes; so neither of the two
theorems about bent starts contains the other one.

## The proof

* A schedule is a list of steps: one particle looks and moves (`trn`), or two look and then both move (`dbl`). `st1_sound`:
  each step is a piece of a run, also after deaths; a dead particle is at the place `dd`, out of sight.
* `good`: with some entries of the table fixed, a schedule and a place of the black hole lead from the start into a cycle in
  which everybody has a turn and which is not rest at the goal (`lp`, then `lost_cycle`), or to a clash (`csh`). The schedule
  uses only these entries, so it defeats all tables that have them (`good_sound`).
* `tre`: a case distinction over the 16 entries `kk`. In each leaf one of the listed sets of entries holds (`tre_sound`).
* `rows0`, `tree0`: the bent start, 1526 schedules with 14861 steps, and a tree with 9206 nodes. `rows1`, `tree1`: the straight
  start, 25 sets and 29 nodes. All four by `decide +kernel`; the whole file compiles in about 20 seconds.
* `lost_push`: the one set of the straight start that has no schedule in the list. If each end wants to enter the middle node,
  both look and expand together. Then the view of the middle particle is symmetric (`mid_stay`), and nobody moves any more.

The schedules were found by a search that takes a table, finds a schedule that defeats it, removes the entries that are
not needed, and asks a SAT solver for a table that has none of the sets found so far. Lean does not depend on the search.

## What the search says (a guide, not proved in Lean)

`ownscratch/lane1/t7507`, about 20 CPU-minutes. `g3.cpp`: the search; `v.py`: a second program, written from the definitions
`push`, `mv` and `pcell`, replays each schedule. So the claim of `ck4.py` (#7500) is confirmed, also without "at most two".

For (2), bent start, clashes allowed: `g5.cpp` finds tables with at most two enabled particles, an expanded one counted, that
no schedule of these steps defeats while the particles stay within 9 hops, for each black hole that they enter (`sv.py`, a
second program, seven tables). In the three that were traced (`h4_1_8`, `h4_5_2`, `h5_2_20`) an end particle expands toward
the occupied middle node and stays expanded until the middle particle leaves. So its expansion is a mark that the others see.
This decides nothing about whole areas, where the boundary is seen, nor about schedules in which a particle looks, others move,
and it moves later.
-/
namespace MobilityMatters.Survey.BlackHoleSearchAmoebots
open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter
namespace OneColourTwo
open Fresh OneColourFixedOpp OneColourProximity OneColourSide OneColourNear OneColourReturn OneColourSchedules
  OneColourPhased OneColourReached OneColourBent
open OneColourFixed (Hex)

/-! ## The checker of schedules -/

/-- The place of a dead particle: out of sight of all others. -/
def dd : Node := (60, 0)

/-- Continue with the evaluated number. -/
def fzn {α : Type} (n : ℕ) (k : ℕ → α) : α := match n with
  | 0 => k 0
  | m + 1 => k (m + 1)
theorem fzn_eq {α : Type} (n : ℕ) (k : ℕ → α) : fzn n k = k n := by cases n <;> rfl

def fzi {α : Type} (x : ℤ) (k : ℤ → α) : α := match x with
  | .ofNat n => fzn n fun n => k (.ofNat n)
  | .negSucc n => fzn n fun n => k (.negSucc n)
theorem fzi_eq {α : Type} (x : ℤ) (k : ℤ → α) : fzi x k = k x := by
  cases x <;> simp only [fzi, fzn_eq]

/-- Continue with the evaluated node. -/
def fzp {α : Type} (p : Node) (k : Node → α) : α := fzi p.1 fun x => fzi p.2 fun y => k (x, y)
theorem fzp_eq {α : Type} (p : Node) (k : Node → α) : fzp p k = k p := by
  unfold fzp; rw [fzi_eq, fzi_eq]

def nd (s : Tp) : ℕ → Node | 0 => s.1 | 1 => s.2.1 | _ => s.2.2
def put (s : Tp) (m : ℕ) (x : Node) : Tp := match m with
  | 0 => (x, s.2.1, s.2.2)
  | 1 => (s.1, x, s.2.2)
  | _ => (s.1, s.2.1, x)

/-- What the table says to particle `m`. -/
def wnt (T : List (ℕ × ℕ)) (s : Tp) : ℕ → Lk
  | 0 => OneColourBent.look T (sb s.2.1 s.1) (sb s.2.2 s.1)
  | 1 => OneColourBent.look T (sb s.2.2 s.2.1) (sb s.1 s.2.1)
  | _ => OneColourBent.look T (sb s.1 s.2.2) (sb s.2.1 s.2.2)

/-- Nobody is at `x`, and `x` is within four hops of the origin. -/
def fre (s : Tp) (x : Node) : Bool := hx 4 x && !(eqn s.1 x || eqn s.2.1 x || eqn s.2.2 x)

/-- Where a particle is that has entered `x`, with the black hole at `b`. -/
def arr (b x : Node) : Node := match eqn x b with
  | true => dd
  | false => x

/-- Particle `m` looks and moves. `none`: the table is open here, or the move is not free. -/
def trn (T : List (ℕ × ℕ)) (b : Node) (s : Tp) (m : ℕ) : Option Tp := match wnt T s m with
  | .ask _ => none
  | .stay => some s
  | .go d => fzp (stp (nd s m) d) fun x => match fre s x with
    | true => some (put s m (arr b x))
    | false => none

/-- Particles `m` and `l` look, and then both move. -/
def dbl (T : List (ℕ × ℕ)) (b : Node) (s : Tp) (m l : ℕ) : Option Tp := match wnt T s m with
  | .go d => match wnt T s l with
    | .go e => fzp (stp (nd s m) d) fun x => fzp (stp (nd s l) e) fun y => match fre s x && fre s y && !(eqn x y) with
      | true => some (put (put s m (arr b x)) l (arr b y))
      | false => none
    | _ => none
  | _ => none

/-- One step of a schedule: `1`, `2`, `3` a turn of one particle, `4`, `5`, `6` of two at the same time. -/
def st1 (T : List (ℕ × ℕ)) (b : Node) (s : Tp) : ℕ → Option Tp
  | 1 => trn T b s 0
  | 2 => trn T b s 1
  | 3 => trn T b s 2
  | 4 => dbl T b s 0 1
  | 5 => dbl T b s 0 2
  | 6 => dbl T b s 1 2
  | _ => none

/-- Who takes part in the step. -/
def who : ℕ → ℕ → Bool
  | 1, 0 | 2, 1 | 3, 2 | 4, 0 | 4, 1 | 5, 0 | 5, 2 | 6, 1 | 6, 2 => true
  | _, _ => false

/-- The steps up to the digit `0`; the rest of the schedule is returned. -/
def run (T : List (ℕ × ℕ)) (b : Node) : ℕ → ℕ → Tp → Option (Tp × ℕ)
  | 0, _, _ => none
  | n + 1, c, s => fzn (c % 8) fun a => match a with
    | 0 => some (s, c / 8)
    | a + 1 => match st1 T b s (a + 1) with
      | none => none
      | some t => fzn (c / 8) fun c => run T b n c t

/-- Some living particle is more than two hops from `b`. -/
def awy (b x : Node) : Bool := !(eqn x dd) && !(hx 2 (sb b x))

/-- The cycle: it leads back to `f`, everybody has a turn, and `f` is not a final configuration at the goal. -/
def lp (T : List (ℕ × ℕ)) (b : Node) (f : Tp) : ℕ → ℕ → Tp → Bool → Bool → Bool → Bool → Bool
  | 0, _, _, _, _, _, _ => false
  | n + 1, c, s, w0, w1, w2, ch => fzn (c % 8) fun a => match a with
    | 0 => eq3 s f && w0 && w1 && w2 && (ch || awy b f.1 || awy b f.2.1 || awy b f.2.2)
    | a + 1 => match st1 T b s (a + 1) with
      | none => false
      | some t => fzn (c / 8) fun c =>
        lp T b f n c t (w0 || who (a + 1) 0) (w1 || who (a + 1) 1) (w2 || who (a + 1) 2) (ch || !(eq3 t f))

/-- Particle `m` wants to enter the node of a fellow. -/
def csh (T : List (ℕ × ℕ)) (s : Tp) (m : ℕ) : Bool := match wnt T s m with
  | .go d => hx 4 (nd s m) && hx 5 (stp (nd s m) d) && (eqn s.1 (stp (nd s m) d) || eqn s.2.1 (stp (nd s m) d) ||
      eqn s.2.2 (stp (nd s m) d))
  | _ => false

/-- The 16 entries of the table that are used: the numbers of the views, see `sem`. -/
def kk (i : ℕ) : ℕ := [1, 2, 8, 9, 13, 16, 17, 20, 21, 24, 73, 80, 85, 88, 145, 152].getD i 0

/-- **A schedule defeats all tables with these entries**: from `t` it leads into a cycle or, if `k` allows it, to a
clash. -/
def good (k : Bool) (t : Tp) (l : List (ℕ × ℕ)) (c : ℕ) : Bool :=
  fzp (((c / 16 % 16 : ℕ) : ℤ) - 8, ((c % 16 : ℕ) : ℤ) - 8) fun b =>
  hx 6 b && !(eqn t.1 b || eqn t.2.1 b || eqn t.2.2 b) &&
  match run (l.map fun e => (kk e.1, e.2)) b 40 (c / 256) t with
  | none => false
  | some (f, c) => fzn c fun c => match Nat.beq (c % 8) 7 with
    | true => k && (csh (l.map fun e => (kk e.1, e.2)) f 0 || csh (l.map fun e => (kk e.1, e.2)) f 1 ||
        csh (l.map fun e => (kk e.1, e.2)) f 2)
    | false => lp (l.map fun e => (kk e.1, e.2)) b f 40 c f false false false false

/-! ## The checker of the case distinction

A set of entries is a number: the bit `7 i + v` says that the entry `i` has the value `v`. -/

def sl (M n : ℕ) : ℕ := M / 2 ^ (112 * n) % 2 ^ 112

/-- Each slot of `M` is a set of entries that a schedule defeats, by the test `gd`. -/
def rowOk (gd : List (ℕ × ℕ) → ℕ → Bool) : ℕ → List (List (ℕ × ℕ) × ℕ) → Bool
  | M, [] => Nat.beq M 0
  | M, x :: l => fzn M fun M => (x.1.all fun e => Nat.ble e.2 6 && Nat.beq (M % 2 ^ 112 / 2 ^ (7 * e.1 + e.2) % 2) 1) &&
      gd x.1 x.2 && rowOk gd (M / 2 ^ 112) l

def rowsOk (gd : List (ℕ × ℕ) → ℕ → Bool) : List ℕ → List (List (List (ℕ × ℕ) × ℕ)) → Bool
  | [], [] => true
  | M :: Ms, x :: l => rowOk gd M x && rowsOk gd Ms l
  | _, _ => false

def nx7 (f : ℕ → ℕ → Option ℕ) : List ℕ → ℕ → Option ℕ
  | [], i => some i
  | v :: vs, i => match f v i with
    | none => none
    | some j => fzn j fun j => nx7 f vs j

/-- The case distinction, written as a list of numbers below `2048`: a number below `16` asks for this entry, and seven
trees follow; a number `16 + c` names the schedule `c`. The position after the tree is returned. -/
def tre (Ms Ts : List ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | n + 1, i, T => fzn (Ts.getD (i / 400) 0 / 2 ^ (11 * (i % 400)) % 2048) fun c => match Nat.ble 16 c with
    | true => fzn (sl (Ms.getD ((c - 16) / 40) 0) ((c - 16) % 40)) fun M => match Nat.beq M 0 with
      | true => none
      | false => match Nat.beq (Nat.land T M) M with
        | true => some (i + 1)
        | false => none
    | false => nx7 (fun v i => fzn (Nat.lor T (2 ^ (7 * c + v))) fun T => tre Ms Ts n i T) [0, 1, 2, 3, 4, 5, 6] (i + 1)

/-! ## The checker is correct -/

theorem gt_nd (s : Tp) (m : Fin 3) : nd s m = gt s m := by fin_cases m <;> rfl
theorem gt_put (s : Tp) (m : Fin 3) (x : Node) : gt (put s m x) = Function.update (gt s) m x := by
  funext j; fin_cases m <;> fin_cases j <;> rfl
theorem gt_wnt (T : List (ℕ × ℕ)) (s : Tp) (m : Fin 3) :
    wnt T s m = OneColourBent.look T (gt s (m + 1) - gt s m) (gt s (m + 2) - gt s m) := by fin_cases m <;> rfl

theorem dd_far : ¬ Hex 6 dd := by decide

theorem hx4 {p : Node} (h : Hex 4 p) : p ≠ dd := fun e => dd_far (by rw [← e]; simp only [Hex] at *; omega)

theorem fre_spec {s : Tp} {x : Node} (h : fre s x = true) : Hex 4 x ∧ ∀ m, gt s m ≠ x := by
  unfold fre at h
  rw [Bool.and_eq_true, hx_iff, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h
  obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := h
  have ff : ∀ {p q : Node}, eqn p q = false → p ≠ q := fun h e => by rw [eqn_iff.2 e] at h; cases h
  refine ⟨h1, fun m => ?_⟩
  fin_cases m
  exacts [ff h2, ff h3, ff h4]

/-- The particles of the checker in the plane. -/
def uu (v : Node) (g : ZMod 6) (π : Fin 3 → Fin 3) (s : Tp) : Fin 3 → Option Node := fun i =>
  if gt s (π i) = dd then none else some (Tr v g (gt s (π i)))

/-- What holds along a schedule with the black hole at `b`. -/
structure Ok (b : Node) (s : Tp) : Prop where
  hex : ∀ i, gt s i = dd ∨ Hex 4 (gt s i)
  inj : ∀ i j, gt s i = gt s j → i = j ∨ gt s i = dd
  nb : ∀ i, gt s i ≠ b

/-- **A clash is reached**: in some configuration of some run a particle wants to expand to the node of a living fellow. -/
def Clash (rule : View 1 → Option (Fin 1) × Silbot.Action) (A : Area) (K : Fin 3 → ZMod 6) (f : Conf) : Prop :=
  ∃ i x, wf rule A K f i = .toward x ∧ Occ f x

section Main
variable {rule : View 1 → Option (Fin 1) × Silbot.Action} {A : Area} {v : Node} {g : ZMod 6} {π : Fin 3 → Fin 3}

theorem arr_eq (b x : Node) : arr b x = if x = b then dd else x := by
  unfold arr
  cases h : eqn x b with
  | true => rw [ite_eq_left (eqn_iff.1 h)]
  | false => rw [ite_eq_right fun e => by rw [eqn_iff.2 e] at h; cases h]

theorem Ok.put {b : Node} (hb : Hex 6 b) {s : Tp} (h : Ok b s) (m : Fin 3) {x : Node} (hx : Hex 4 x) (hf : ∀ j, gt s j ≠ x) :
    Ok b (put s m (arr b x)) := by
  have hdb : dd ≠ b := fun e => dd_far (e ▸ hb)
  rw [arr_eq]
  refine ⟨fun i => ?_, fun i j e => ?_, fun i => ?_⟩
  · rw [gt_put]
    by_cases hi : i = m
    · subst hi; rw [Function.update_self]; split_ifs
      exacts [Or.inl rfl, Or.inr hx]
    · rw [Function.update_of_ne hi]; exact h.hex i
  · rw [gt_put] at e ⊢
    by_cases hi : i = m
    · subst hi
      rw [Function.update_self] at e ⊢
      by_cases hj : j = i
      · exact Or.inl hj.symm
      · rw [Function.update_of_ne hj] at e
        split_ifs at e ⊢
        · exact Or.inr rfl
        · exact absurd e.symm (hf j)
    · rw [Function.update_of_ne hi] at e ⊢
      by_cases hj : j = m
      · subst hj
        rw [Function.update_self] at e
        split_ifs at e
        · exact Or.inr e
        · exact absurd e (hf i)
      · rw [Function.update_of_ne hj] at e; exact h.inj i j e
  · rw [gt_put]
    by_cases hi : i = m
    · subst hi; rw [Function.update_self]; split_ifs with h1
      exacts [hdb, h1]
    · rw [Function.update_of_ne hi]; exact h.nb i

theorem uu_put (hπ : π ∈ perms) (b : Node) (s : Tp) (i : Fin 3) {x : Node} (hx : Hex 4 x) :
    uu v g π (put s (π i) (arr b x)) =
      Function.update (uu v g π s) i (if Tr v g x = Tr v g b then none else some (Tr v g x)) := by
  funext j
  unfold uu
  rw [gt_put, arr_eq]
  simp only [Tr_inj]
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self, Function.update_self]
    by_cases h : x = b
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left rfl]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (hx4 hx)]
  · rw [Function.update_of_ne hj, Function.update_of_ne fun e => hj (OneColourSchedules.perm_inj π hπ _ _ e)]

theorem uu_some {s : Tp} {i : Fin 3} (h : gt s (π i) ≠ dd) : uu v g π s i = some (Tr v g (gt s (π i))) := ite_eq_right h

theorem uu_dj (hπ : π ∈ perms) {b : Node} {s : Tp} (h : Ok b s) : Dj (uu v g π s) := fun i j p h1 h2 => by
  unfold uu at h1 h2
  split_ifs at h1 h2 with a1 a2
  have e := Tr_inj.1 ((Option.some.inj h1).trans (Option.some.inj h2).symm)
  exact OneColourSchedules.perm_inj π hπ i j ((h.inj _ _ e).resolve_right a1)

theorem uu_inj (hπ : π ∈ perms) {s t : Tp} (h : uu v g π s = uu v g π t) : s = t := by
  have e : ∀ m, gt s m = gt t m := fun m => by
    obtain ⟨i, rfl⟩ := perm_surj π hπ m
    have := congrFun h i
    unfold uu at this
    split_ifs at this with a1 a2 a2
    · rw [a1, a2]
    · exact Tr_inj.1 (Option.some.inj this)
  exact Prod.ext (e 0) (Prod.ext (e 1) (e 2))

variable (hG : Gs (G rule)) (hA : ∀ p, Hex 4 p → Dp A (Tr v g p)) (hπ : π ∈ perms)
include hG hA hπ

omit hA in
theorem dn_uu {b : Node} {s : Tp} (h : Ok b s) {i : Fin 3} (hi : gt s (π i) ≠ dd) :
    dn rule (uu v g π s) i (Tr v g (gt s (π i))) = (gd rule s (π i)).map (g + ·) := by
  have h4 := (h.hex (π i)).resolve_left hi
  have key : ∀ j x, G rule (off (uu v g π s) (Tr v g (gt s (π i))) j) x = G rule (R g (gt s (π j) - gt s (π i))) x := by
    intro j x
    by_cases hj : gt s (π j) = dd
    · have : off (uu v g π s) (Tr v g (gt s (π i))) j = (10, 0) := by unfold off uu; rw [ite_eq_left hj]
      rw [this, hG.sym, hG.sym (R g _)]
      refine hG.far _ _ _ far_out fun hc => ?_
      have := hex_back hc
      rw [hj] at this
      simp only [Hex, dd, Prod.fst_sub, Prod.snd_sub] at *; omega
    · have : off (uu v g π s) (Tr v g (gt s (π i))) j = R g (gt s (π j) - gt s (π i)) := by
        unfold off; rw [uu_some hj]; exact Tr_sub _ _
      rw [this]
  unfold dn gd
  rw [key, hG.sym, key, hG.sym]
  rcases perm_next π hπ i with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · exact hG.eqv _ _ _
  · rw [hG.eqv, hG.sym]

variable {T : List (ℕ × ℕ)} (hT : Val (G rule) T) {b : Node} (hb : Hex 6 b)

omit hA hπ in
include hT in
theorem wnt_sound {s : Tp} (h : Ok b s) {m : Fin 3} (hm : gt s m ≠ dd) :
    (wnt T s m = .stay → gd rule s m = none) ∧ ∀ d, wnt T s m = .go d → d < 6 ∧ gd rule s m = some (d : ZMod 6) := by
  obtain ⟨f1, f2, -⟩ := fin_ne m
  have nz : ∀ {i}, i ≠ m → gt s i - gt s m ≠ 0 := fun hi => sub_ne_zero.2 fun e =>
    (h.inj _ _ e.symm).elim (fun e => hi e.symm) hm
  rw [gt_wnt]
  exact look_sound hG hT (nz f1) (nz f2)

include hT hb

/-- One particle looks and moves. -/
theorem trn_sound {s t : Tp} (h : Ok b s) (m : Fin 3) (ht : trn T b s m = some t) : Ok b t ∧
    ∃ L, rn rule A K0 (Tr v g b) (cn (uu v g π s)) L = cn (uu v g π t) ∧ ∀ i, π i = m → ∃ q ∈ L, Mac.Has q i := by
  obtain ⟨i, rfl⟩ := perm_surj π hπ m
  have dj := uu_dj (v := v) (g := g) hπ h
  have me : ∀ L : List Mac, Mac.one i ∈ L → ∀ j, π j = π i → ∃ q ∈ L, Mac.Has q j := fun L hL j e =>
    ⟨_, hL, OneColourSchedules.perm_inj π hπ _ _ e⟩
  unfold trn at ht
  by_cases hd : gt s (π i) = dd
  · -- a dead particle
    have : t = s := by
      split at ht
      · cases ht
      · exact (Option.some.inj ht).symm
      · rename_i d _
        rw [fzp_eq, gt_nd, hd] at ht
        split at ht
        · rename_i hf
          exfalso
          have h1 := (fre_spec hf).1
          have : ∀ d, ¬ Hex 4 (stp dd d) := fun d => by
            unfold OneColourBent.stp dd; split <;> decide
          exact this d h1
        · cases ht
    subst this
    refine ⟨h, [.one i], ap_dead ?_, me _ (by simp)⟩
    unfold cn uu; rw [ite_eq_left hd]; rfl
  have h4 := (h.hex (π i)).resolve_left hd
  have hw := wnt_sound hG hT h hd
  have hnb : Tr v g (gt s (π i)) ≠ Tr v g b := fun e => h.nb _ (Tr_inj.1 e)
  split at ht
  · cases ht
  · rename_i hs
    obtain rfl := Option.some.inj ht
    refine ⟨h, [.one i], ap_stay dj fun p hp => ?_, me _ (by simp)⟩
    rw [uu_some hd] at hp
    obtain rfl := Option.some.inj hp
    exact ⟨hA _ h4, hnb, by rw [dn_uu hG hπ h hd, hw.1 hs]; rfl⟩
  · rename_i d hs
    obtain ⟨d6, hg⟩ := hw.2 d hs
    rw [fzp_eq, gt_nd] at ht
    split at ht
    swap
    · cases ht
    rename_i hf
    obtain ⟨hx, hfr⟩ := fre_spec hf
    obtain rfl := Option.some.inj ht
    refine ⟨h.put hb _ hx hfr, [.one i, .one i], ?_, me _ (by simp)⟩
    rw [rn_one dj (uu_some hd) (hA _ h4) hnb (d := g + (d : ZMod 6)) (by rw [dn_uu hG hπ h hd, hg]; rfl)
      (fun j e => ?_), ← Tr_stp _ d6, uu_put hπ b s i hx]
    unfold uu at e
    split_ifs at e
    rw [← Tr_stp _ d6] at e
    exact hfr _ (Tr_inj.1 (Option.some.inj e))

/-- Two particles move at the same time. -/
theorem dbl_sound {s t : Tp} (h : Ok b s) {m l : Fin 3} (hml : m ≠ l) (ht : dbl T b s m l = some t) : Ok b t ∧
    ∃ L, rn rule A K0 (Tr v g b) (cn (uu v g π s)) L = cn (uu v g π t) ∧
      ∀ i, (π i = m ∨ π i = l) → ∃ q ∈ L, Mac.Has q i := by
  obtain ⟨i, rfl⟩ := perm_surj π hπ m
  obtain ⟨j, rfl⟩ := perm_surj π hπ l
  have hij : i ≠ j := fun e => hml (by rw [e])
  have dj := uu_dj (v := v) (g := g) hπ h
  unfold dbl at ht
  split at ht
  swap
  · cases ht
  rename_i d hs
  split at ht
  swap
  · cases ht
  rename_i e hs'
  rw [fzp_eq, fzp_eq, gt_nd, gt_nd] at ht
  split at ht
  swap
  · cases ht
  rename_i hf
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hf
  obtain ⟨⟨f1, f2⟩, f3⟩ := hf
  obtain ⟨hx, hfx⟩ := fre_spec f1
  obtain ⟨hy, hfy⟩ := fre_spec f2
  have hxy : stp (gt s (π i)) d ≠ stp (gt s (π j)) e := fun e => by rw [eqn_iff.2 e] at f3; cases f3
  have nd : ∀ d, ¬ Hex 4 (stp dd d) := fun d => by unfold OneColourBent.stp dd; split <;> decide
  have hd : gt s (π i) ≠ dd := fun e => nd d (by rw [← e]; exact hx)
  have hd' : gt s (π j) ≠ dd := fun e' => nd e (by rw [← e']; exact hy)
  obtain ⟨d6, hg⟩ := (wnt_sound hG hT h hd).2 d hs
  obtain ⟨e6, hg'⟩ := (wnt_sound hG hT h hd').2 e hs'
  obtain rfl := Option.some.inj ht
  have hfr : ∀ {x : Node}, (∀ m, gt s m ≠ x) → ∀ l, uu v g π s l ≠ some (Tr v g x) := fun hx l e => by
    unfold uu at e
    split_ifs at e
    exact hx _ (Tr_inj.1 (Option.some.inj e))
  refine ⟨(h.put hb _ hx hfx).put hb _ hy fun k => ?_, [.two i j hij, .two i j hij], ?_, ?_⟩
  · rw [gt_put, arr_eq]
    by_cases hk : k = π i
    · subst hk; rw [Function.update_self]; split_ifs
      exacts [(hx4 hy).symm, hxy]
    · rw [Function.update_of_ne hk]; exact hfy k
  · rw [rn_two hij dj (uu_some hd) (uu_some hd') (hA _ ((h.hex _).resolve_left hd)) (hA _ ((h.hex _).resolve_left hd'))
      (fun e => h.nb _ (Tr_inj.1 e)) (fun e => h.nb _ (Tr_inj.1 e)) (d := g + (d : ZMod 6)) (e := g + (e : ZMod 6))
      (by rw [dn_uu hG hπ h hd, hg]; rfl) (by rw [dn_uu hG hπ h hd', hg']; rfl)
      (by rw [← Tr_stp _ d6]; exact hfr hfx) (by rw [← Tr_stp _ e6]; exact hfr hfy)
      (by rw [← Tr_stp _ d6, ← Tr_stp _ e6]; exact fun e => hxy (Tr_inj.1 e)),
      ← Tr_stp _ d6, ← Tr_stp _ e6, uu_put hπ b _ j hy, uu_put hπ b s i hx]
  · rintro k (hk | hk)
    · exact ⟨_, List.mem_cons_self, Or.inl (OneColourSchedules.perm_inj π hπ _ _ hk)⟩
    · exact ⟨_, List.mem_cons_self, Or.inr (OneColourSchedules.perm_inj π hπ _ _ hk)⟩

theorem st1_sound {s t : Tp} (h : Ok b s) (a : ℕ) (ht : st1 T b s a = some t) : Ok b t ∧
    ∃ L, rn rule A K0 (Tr v g b) (cn (uu v g π s)) L = cn (uu v g π t) ∧
      ∀ i, who a (π i) = true → ∃ q ∈ L, Mac.Has q i := by
  have one : ∀ m : Fin 3, trn T b s m = some t → (∀ x : Fin 3, who a x = true → x = m) → Ok b t ∧
      ∃ L, rn rule A K0 (Tr v g b) (cn (uu v g π s)) L = cn (uu v g π t) ∧
        ∀ i, who a (π i) = true → ∃ q ∈ L, Mac.Has q i := fun m hm hw => by
    obtain ⟨h1, L, h2, h3⟩ := trn_sound hG hA hπ hT hb h m hm
    exact ⟨h1, L, h2, fun i hi => h3 i (hw _ hi)⟩
  have two : ∀ m l : Fin 3, m ≠ l → dbl T b s m l = some t → (∀ x : Fin 3, who a x = true → x = m ∨ x = l) → Ok b t ∧
      ∃ L, rn rule A K0 (Tr v g b) (cn (uu v g π s)) L = cn (uu v g π t) ∧
        ∀ i, who a (π i) = true → ∃ q ∈ L, Mac.Has q i := fun m l hml hm hw => by
    obtain ⟨h1, L, h2, h3⟩ := dbl_sound hG hA hπ hT hb h hml hm
    exact ⟨h1, L, h2, fun i hi => h3 i (hw _ hi)⟩
  unfold st1 at ht
  split at ht
  · exact one 0 ht (by decide)
  · exact one 1 ht (by decide)
  · exact one 2 ht (by decide)
  · exact two 0 1 (by decide) ht (by decide)
  · exact two 0 2 (by decide) ht (by decide)
  · exact two 1 2 (by decide) ht (by decide)
  · cases ht

theorem run_sound : ∀ (n c : ℕ) {s f : Tp} {c' : ℕ}, Ok b s → run T b n c s = some (f, c') → Ok b f ∧
    ∃ L, rn rule A K0 (Tr v g b) (cn (uu v g π s)) L = cn (uu v g π f)
  | 0, _, _, _, _, _, h => by cases h
  | n + 1, c, s, f, c', hs, h => by
    rw [run, fzn_eq] at h
    split at h
    · cases h; exact ⟨hs, [], rfl⟩
    split at h
    · cases h
    rename_i ht
    rw [fzn_eq] at h
    obtain ⟨h1, L, h2, -⟩ := st1_sound hG hA hπ hT hb hs _ ht
    obtain ⟨h3, L', h4⟩ := run_sound n _ h1 h
    exact ⟨h3, L ++ L', by rw [rn_append, h2, h4]⟩

theorem lp_sound {f : Tp} : ∀ (n c : ℕ) {s : Tp} {w0 w1 w2 ch : Bool}, Ok b s → lp T b f n c s w0 w1 w2 ch = true →
    ∃ L, rn rule A K0 (Tr v g b) (cn (uu v g π s)) L = cn (uu v g π f) ∧
      (∀ i, (![w0, w1, w2] : Fin 3 → Bool) (π i) = true ∨ ∃ q ∈ L, Mac.Has q i) ∧
      (ch = true ∨ (∃ L1 L2, L = L1 ++ L2 ∧ rn rule A K0 (Tr v g b) (cn (uu v g π s)) L1 ≠ cn (uu v g π f)) ∨
        ∃ m, awy b (gt f m) = true)
  | 0, _, _, _, _, _, _, _, h => by cases h
  | n + 1, c, s, w0, w1, w2, ch, hs, h => by
    rw [lp, fzn_eq] at h
    split at h
    · simp only [Bool.and_eq_true, Bool.or_eq_true, eq3_iff] at h
      obtain ⟨⟨⟨⟨rfl, h0⟩, h1⟩, h2⟩, h3⟩ := h
      refine ⟨[], rfl, fun i => Or.inl ?_, ?_⟩
      · rw [h0, h1, h2]; generalize π i = m; fin_cases m <;> rfl
      · rcases h3 with ((h3 | h3) | h3) | h3
        exacts [Or.inl h3, Or.inr (Or.inr ⟨0, h3⟩), Or.inr (Or.inr ⟨1, h3⟩), Or.inr (Or.inr ⟨2, h3⟩)]
    split at h
    · cases h
    rename_i a _ _ t ht
    rw [fzn_eq] at h
    obtain ⟨h1, L, h2, h3⟩ := st1_sound hG hA hπ hT hb hs _ ht
    obtain ⟨L', h4, h5, h6⟩ := lp_sound n _ h1 h
    refine ⟨L ++ L', by rw [rn_append, h2, h4], fun i => ?_, ?_⟩
    · rcases h5 i with h5 | ⟨q, hq, h5⟩
      · have : (![w0, w1, w2] : Fin 3 → Bool) (π i) = true ∨ who (a + 1) (π i) = true := by
          generalize π i = m at h5
          rw [← Bool.or_eq_true]
          fin_cases m
          exacts [h5, h5, h5]
        rcases this with h7 | h7
        · exact Or.inl h7
        · obtain ⟨q, hq, h8⟩ := h3 i h7
          exact Or.inr ⟨q, List.mem_append_left _ hq, h8⟩
      · exact Or.inr ⟨q, List.mem_append_right _ hq, h5⟩
    · rcases h6 with h6 | ⟨L1, L2, rfl, h6⟩ | h6
      · rw [Bool.or_eq_true, Bool.not_eq_true'] at h6
        rcases h6 with h6 | h6
        · exact Or.inl h6
        · refine Or.inr (Or.inl ⟨L, L', rfl, ?_⟩)
          rw [h2]
          intro e
          have : uu v g π t = uu v g π f := by
            funext i
            have e' := congrFun e i
            unfold cn at e'
            cases h7 : uu v g π t i <;> cases h8 : uu v g π f i <;> rw [h7, h8] at e' <;>
              first | rfl | (cases e'; done) | (cases e'; rfl)
          rw [eq3_iff.2 (uu_inj hπ this)] at h6; cases h6
      · exact Or.inr (Or.inl ⟨L ++ L1, L2, (List.append_assoc _ _ _).symm, by rw [rn_append, h2]; exact h6⟩)
      · exact Or.inr (Or.inr h6)

omit hb in
theorem csh_sound {s : Tp} (h : Ok b s) (m : Fin 3) (hc : csh T s m = true) : Clash rule A K0 (cn (uu v g π s)) := by
  obtain ⟨i, rfl⟩ := perm_surj π hπ m
  unfold csh at hc
  split at hc
  swap
  · cases hc
  rename_i d hs
  rw [gt_nd, Bool.and_eq_true, Bool.and_eq_true, hx_iff, hx_iff, Bool.or_eq_true, Bool.or_eq_true, eqn_iff, eqn_iff, eqn_iff] at hc
  obtain ⟨⟨h4, h5⟩, hc⟩ := hc
  have hd := hx4 h4
  obtain ⟨d6, hg⟩ := (wnt_sound hG hT h hd).2 d hs
  have : ∃ l, gt s l = stp (gt s (π i)) d := by
    rcases hc with (hc | hc) | hc
    exacts [⟨0, hc⟩, ⟨1, hc⟩, ⟨2, hc⟩]
  obtain ⟨l, hl⟩ := this
  obtain ⟨l, rfl⟩ := perm_surj π hπ l
  have hl' : gt s (π l) ≠ dd := fun e => dd_far (by rw [← e, hl]; simp only [Hex] at *; omega)
  refine ⟨i, Tr v g (gt s (π l)), ?_, l, by rw [cn_some (uu_some hl')]; rfl⟩
  rw [wf_cn (uu_dj hπ h) (uu_some hd) (hA _ h4), dn_uu hG hπ h hd, hg, hl, Tr_stp _ d6]; rfl

omit hT hb in
/-- **A schedule of the list is right**: the adversary wins, or a clash is reached. -/
theorem good_sound {t : Tp} (ht : ∀ i, Hex 4 (gt t i)) (hi : Function.Injective (gt t)) {k : Bool} {l : List (ℕ × ℕ)} {c : ℕ}
    (hT : Val (G rule) (l.map fun e => (kk e.1, e.2))) (h : good k t l c = true) : ∃ b, Hex 6 b ∧ (∀ i, gt t i ≠ b) ∧
      (Lost rule A (Tr v g b) (cn (uu v g π t)) ∨
        k = true ∧ ∃ L, Clash rule A K0 (rn rule A K0 (Tr v g b) (cn (uu v g π t)) L)) := by
  unfold good at h
  rw [fzp_eq] at h
  generalize ((((c / 16 % 16 : ℕ) : ℤ) - 8, ((c % 16 : ℕ) : ℤ) - 8) : Node) = b at h
  rw [Bool.and_eq_true, Bool.and_eq_true, hx_iff, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h
  obtain ⟨⟨hb, ⟨b1, b2⟩, b3⟩, h⟩ := h
  have ff : ∀ {p q : Node}, eqn p q = false → p ≠ q := fun h e => by rw [eqn_iff.2 e] at h; cases h
  have nb : ∀ i, gt t i ≠ b := fun i => by fin_cases i; exacts [ff b1, ff b2, ff b3]
  have h0 : Ok b t := ⟨fun i => Or.inr (ht i), fun i j e => Or.inl (hi e), nb⟩
  refine ⟨b, hb, nb, ?_⟩
  split at h
  · cases h
  rename_i f c' hr
  obtain ⟨hf, L, hL⟩ := run_sound (v := v) (g := g) hG hA hπ hT hb _ _ h0 hr
  rw [fzn_eq] at h
  split at h
  · right
    rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
    refine ⟨h.1, L, ?_⟩
    rw [hL]
    rcases h.2 with (h | h) | h
    exacts [csh_sound hG hA hπ hT hf 0 h, csh_sound hG hA hπ hT hf 1 h, csh_sound hG hA hπ hT hf 2 h]
  · left
    refine Lost.of_list L ?_
    rw [hL]
    obtain ⟨L', h1, h2, h3⟩ := lp_sound (v := v) (g := g) hG hA hπ hT hb _ _ hf h
    have hh : ∀ i, ∃ q ∈ L', Mac.Has q i := fun i => (h2 i).resolve_left (by
      generalize π i = m; fin_cases m <;> decide)
    rcases h3 with h3 | ⟨L1, L2, rfl, h3⟩ | ⟨m, h3⟩
    · cases h3
    · exact lost_cycle L1 L2 h1 hh (Or.inl h3)
    · refine lost_cycle [] L' h1 hh (Or.inr ?_)
      unfold awy at h3
      rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at h3
      obtain ⟨i, rfl⟩ := perm_surj π hπ m
      exact ⟨i, _, cn_some (uu_some (ff h3.1)), not_near fun hc => by rw [sb_eq, hx_iff.2 hc] at h3; cases h3.2⟩

end Main

/-! ## The straight start when both ends push toward the middle -/

/-- What the middle particle reads at the difference `y`, if its rotation is `k` and its fellows are at the nodes in
directions `e` and `e + 3` and are expanded toward it. -/
def cee (e k : ZMod 6) (y : Node) : Cell 1 :=
  if y = 0 then .self
  else if y = dirVec e then .expanded 0 (dirs.find? fun d => decide (0 = dirVec e + dirVec (k + d)))
  else if y = dirVec (3 + e) then .expanded 0 (dirs.find? fun d => decide (0 = dirVec (3 + e) + dirVec (k + d)))
  else .empty

theorem cee_near : ∀ e d : ZMod 6, cee e 0 (dirVec (0 + d)) = cee e 3 (dirVec (3 + d)) := by decide
theorem cee_fars : ∀ e d d' : ZMod 6, cee e 0 (dirVec (0 + d) + dirVec (0 + d')) =
    cee e 3 (dirVec (3 + d) + dirVec (3 + d')) := by decide +kernel

/-- **The middle particle stays**: its view is symmetric. -/
theorem mid_stay {rule : View 1 → Option (Fin 1) × Silbot.Action} {A : Area} (hf : Free rule) {f : Conf} {i j l : Fin 3}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) {p : Node} {e : ZMod 6} (h1 : f i = some ⟨p, none⟩)
    (h2 : f j = some ⟨p + dirVec e, some p⟩) (h3 : f l = some ⟨p + dirVec (3 + e), some p⟩) (hp : Dp A p) :
    wf rule A K0 f i = .stay := by
  have cov : ∀ x, x = i ∨ x = j ∨ x = l := (by decide : ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l →
    ∀ x, x = i ∨ x = j ∨ x = l) i j l hij hil hjl
  have ne1 : p + dirVec e ≠ p := fun h => dirVec_ne _ (add_eq_left.1 h)
  have ne2 : p + dirVec (3 + e) ≠ p := fun h => dirVec_ne _ (add_eq_left.1 h)
  have ne3 : p + dirVec e ≠ p + dirVec (3 + e) := fun h =>
    (by decide : ∀ e : ZMod 6, dirVec e ≠ dirVec (3 + e)) e (add_left_cancel h)
  have hin : Inj f := fun x y S T hx hy he => by
    rcases cov x with rfl | rfl | rfl <;> rcases cov y with rfl | rfl | rfl <;> first
      | rfl
      | (simp only [h1, h2, h3, Option.some.injEq] at hx hy; subst hx; subst hy; dsimp only at he
         first | exact absurd he ne1 | exact absurd he.symm ne1 | exact absurd he ne2 | exact absurd he.symm ne2 |
           exact absurd he ne3 | exact absurd he.symm ne3)
  have hsh : (full f).shape i = ⟨p, none⟩ := by simp [full, h1]
  have hdir : ∀ (k a : ZMod 6), dirTo ⟨k, false⟩ (p + dirVec a) p =
      dirs.find? fun d => decide (0 = dirVec a + dirVec (k + d)) := fun k a => by
    unfold dirTo
    congr 1
    funext d
    have : (⟨k, false⟩ : LocalOrientation).toGlobal d = k + d := rfl
    rw [this, add_assoc]
    exact decide_eq_decide.2 ⟨fun h => (add_eq_left.1 h.symm).symm, fun h => by rw [← h, add_zero]⟩
  have hc : ∀ (k : ZMod 6) (y : Node), rcell Un f p ⟨k, false⟩ (p + y) = cee e k y := fun k y => by
    unfold rcell
    rw [ite_eq_right (not_not.2 (show Un _ from trivial))]
    unfold pcell cee
    by_cases y0 : y = 0
    · rw [y0, add_zero, ite_eq_left rfl, ite_eq_left rfl]
    rw [ite_eq_right fun h => y0 (add_eq_left.1 h), ite_eq_right y0]
    by_cases y1 : y = dirVec e
    · subst y1
      have hat : (full f).at (p + dirVec e) = some j := at_some hin h2
      have hs : ((full f).shape j).tail = some p := by simp [full, h2]
      rw [hat, ite_eq_left rfl]; dsimp only; rw [hs]; dsimp only
      rw [ite_eq_left (Or.inl rfl), hdir]
    rw [ite_eq_right y1]
    by_cases y2 : y = dirVec (3 + e)
    · subst y2
      have hat : (full f).at (p + dirVec (3 + e)) = some l := at_some hin h3
      have hs : ((full f).shape l).tail = some p := by simp [full, h3]
      rw [hat, ite_eq_left rfl]; dsimp only; rw [hs]; dsimp only
      rw [ite_eq_left (Or.inl rfl), hdir]
    rw [ite_eq_right y2]
    have hat : (full f).at (p + y) = none := at_none fun x S hx he => by
      rcases cov x with rfl | rfl | rfl
      · rw [h1] at hx; cases hx; exact y0 (add_eq_left.1 he.symm)
      · rw [h2] at hx; cases hx; exact y1 (add_left_cancel he).symm
      · rw [h3] at hx; cases hx; exact y2 (add_left_cancel he).symm
    rw [hat]
  have hv : ∀ k : ZMod 6, rview Un f i ⟨k, false⟩ = ⟨fun d => cee e k (dirVec (k + d)),
      fun d d' => cee e k (dirVec (k + d) + dirVec (k + d')), none⟩ := fun k => by
    have gl : ∀ d : ZMod 6, (⟨k, false⟩ : LocalOrientation).toGlobal d = k + d := fun _ => rfl
    unfold rview
    simp only [hsh, gl, View.mk.injEq]
    exact ⟨funext fun d => hc _ _, funext fun d => funext fun d' => by rw [add_assoc]; exact hc _ _, rfl⟩
  have veq : rview Un f i ⟨0, false⟩ = rview Un f i ⟨3, false⟩ := by
    rw [hv, hv, View.mk.injEq]
    exact ⟨funext fun d => cee_near e d, funext fun d => funext fun d' => cee_fars e d d', rfl⟩
  rw [wf_region (H := Un) h1 fun x hx => ⟨fun _ => trivial, fun _ => by
    have := hp (x - p) (by simp only [Box, Hex] at *; omega)
    rwa [add_sub_cancel] at this⟩]
  have key := hf Un f i ⟨p, none⟩ K0 (fun _ => 3)
  unfold rdec at key ⊢
  rw [ite_eq_left rfl, ite_eq_left rfl, ← veq] at key
  rw [ite_eq_left rfl]
  change clip Un (aim p 0 (rule (rview Un f i ⟨0, false⟩)).2) = clip Un (aim p 3 (rule (rview Un f i ⟨0, false⟩)).2) at key
  change clip Un (aim p 0 (rule (rview Un f i ⟨0, false⟩)).2) = .stay
  cases ha : (rule (rview Un f i ⟨0, false⟩)).2 with
  | stay => rfl
  | expand d =>
    rw [ha] at key
    have k1 : p + dirVec (0 + d) = p + dirVec (3 + d) := Silbot.Decision.toward.inj key
    exact absurd (add_left_cancel k1) ((by decide : ∀ d : ZMod 6, dirVec (0 + d) ≠ dirVec (3 + d)) d)

/-- **Both ends of the straight start want to enter the middle node**: they look and expand together, and then nobody
moves any more. -/
theorem lost_push {rule : View 1 → Option (Fin 1) × Silbot.Action} {A : Area} {v : Node} {g : ZMod 6} {π : Fin 3 → Fin 3}
    (hf : Free rule) (hA : ∀ p, Hex 4 p → Dp A (Tr v g p)) (hπ : π ∈ perms) (hg : sem (G rule) 8 = some 0) :
    Lost rule A (Tr v g (6, 0)) (cn (uu v g π st3)) := by
  have hG := gs_of hf
  have h0 : Ok (6, 0) st3 := ⟨by decide, by decide, by decide⟩
  have hT : Val (G rule) [(8, 0)] := fun e he => by
    obtain rfl := List.mem_singleton.1 he
    exact hg
  obtain ⟨i, hi⟩ := perm_surj π hπ 0
  obtain ⟨j, hj⟩ := perm_surj π hπ 1
  obtain ⟨l, hl⟩ := perm_surj π hπ 2
  have dj := uu_dj (v := v) (g := g) hπ h0
  have ij : i ≠ j := by rintro rfl; rw [hi] at hj; cases hj
  have il : i ≠ l := by rintro rfl; rw [hi] at hl; cases hl
  have jl : j ≠ l := by rintro rfl; rw [hj] at hl; cases hl
  have cov : ∀ x, x = j ∨ x = i ∨ x = l := (by decide : ∀ j i l : Fin 3, i ≠ j → i ≠ l → j ≠ l →
    ∀ x, x = j ∨ x = i ∨ x = l) j i l ij il jl
  have di : gt st3 (π i) ≠ dd := by rw [hi]; decide
  have dl : gt st3 (π l) ≠ dd := by rw [hl]; decide
  have dj' : gt st3 (π j) ≠ dd := by rw [hj]; decide
  have ui := uu_some (v := v) (g := g) di
  have ul := uu_some (v := v) (g := g) dl
  have uj := uu_some (v := v) (g := g) dj'
  have gi := ((wnt_sound hG hT h0 di).2 3 (by rw [hi]; rfl)).2
  have gl := ((wnt_sound hG hT h0 dl).2 0 (by rw [hl]; rfl)).2
  have ni := dn_uu (v := v) (g := g) hG hπ h0 di
  have nl := dn_uu (v := v) (g := g) hG hπ h0 dl
  rw [gi, Option.map_some] at ni
  rw [gl, Option.map_some] at nl
  have ei : Tr v g (gt st3 (π i)) + dirVec (g + ((3 : ℕ) : ZMod 6)) = Tr v g (0, 0) := by
    rw [hi, ← Tr_dir]; exact congrArg (Tr v g) (by decide)
  have el : Tr v g (gt st3 (π l)) + dirVec (g + ((0 : ℕ) : ZMod 6)) = Tr v g (0, 0) := by
    rw [hl, ← Tr_dir]; exact congrArg (Tr v g) (by decide)
  have wi := wf_cn (rule := rule) dj ui (hA _ (by rw [hi]; decide))
  have wl := wf_cn (rule := rule) dj ul (hA _ (by rw [hl]; decide))
  rw [ni] at wi; rw [nl] at wl
  have pi : Tr v g (gt st3 (π i)) = Tr v g (0, 0) + dirVec g := by
    have e := Tr_dir (v := v) (g := g) (0, 0) 0
    rw [add_zero] at e
    rw [hi, ← e]; exact congrArg (Tr v g) (by decide)
  have pl : Tr v g (gt st3 (π l)) = Tr v g (0, 0) + dirVec (3 + g) := by
    rw [hl, add_comm 3 g, ← Tr_dir]; exact congrArg (Tr v g) (by decide)
  have pj : Tr v g (gt st3 (π j)) = Tr v g (0, 0) := by rw [hj]; rfl
  have bi : Tr v g (gt st3 (π i)) ≠ Tr v g (6, 0) := fun e => h0.nb _ (Tr_inj.1 e)
  have bl : Tr v g (gt st3 (π l)) ≠ Tr v g (6, 0) := fun e => h0.nb _ (Tr_inj.1 e)
  have bj : Tr v g (0, 0) ≠ Tr v g (6, 0) := fun e => absurd (Tr_inj.1 e) (by decide)
  have hPQ : Tr v g (gt st3 (π i)) ≠ Tr v g (gt st3 (π l)) := by
    rw [hi, hl]; exact fun e => absurd (Tr_inj.1 e) (by decide)
  have hPc : Tr v g (gt st3 (π i)) ≠ Tr v g (0, 0) := by
    rw [hi]; exact fun e => absurd (Tr_inj.1 e) (by decide)
  let f : Conf := Function.update (Function.update (cn (uu v g π st3)) i
    (some ⟨Tr v g (gt st3 (π i)), some (Tr v g (0, 0))⟩)) l (some ⟨Tr v g (gt st3 (π l)), some (Tr v g (0, 0))⟩)
  have s1 : ap rule A K0 (Tr v g (6, 0)) (cn (uu v g π st3)) (.two i l il) = f := by
    simp only [ap]
    rw [wi, wl]
    dsimp only
    rw [push_out ui bi, ei, el]
    have hS : xn (uu v g π st3) i (Tr v g (gt st3 (π i))) (Tr v g (0, 0)) l = some ⟨Tr v g (gt st3 (π l)), none⟩ := by
      unfold xn; rw [Function.update_of_ne il.symm]; exact cn_some ul
    have hE : ¬ Edg (xn (uu v g π st3) i (Tr v g (gt st3 (π i))) (Tr v g (0, 0))) (Tr v g (gt st3 (π l))) (Tr v g (0, 0)) := by
      rintro ⟨x, hx⟩
      unfold xn at hx
      by_cases hxi : x = i
      · subst hxi
        rw [Function.update_self] at hx
        rcases hx with hx | hx
        · exact hPQ (congrArg (fun S => S.head) (Option.some.inj hx))
        · exact hPc (congrArg (fun S => S.head) (Option.some.inj hx))
      · rw [Function.update_of_ne hxi] at hx
        rcases hx with hx | hx <;> · have := (cn_inv hx).2; cases this
    unfold push
    rw [hS]
    have : mv (xn (uu v g π st3) i (Tr v g (gt st3 (π i))) (Tr v g (0, 0))) ⟨Tr v g (gt st3 (π l)), none⟩
        (.toward (Tr v g (0, 0))) = ⟨Tr v g (gt st3 (π l)), some (Tr v g (0, 0))⟩ := by
      unfold mv; exact ite_eq_left ⟨⟨_, el.symm⟩, hE⟩
    dsimp only
    rw [this, ite_eq_right bl]; rfl
  have fi : f i = some ⟨Tr v g (gt st3 (π i)), some (Tr v g (0, 0))⟩ := by
    simp only [f]; rw [Function.update_of_ne il, Function.update_self]
  have fl : f l = some ⟨Tr v g (gt st3 (π l)), some (Tr v g (0, 0))⟩ := Function.update_self _ _ _
  have fj : f j = some ⟨Tr v g (0, 0), none⟩ := by
    simp only [f]; rw [Function.update_of_ne jl, Function.update_of_ne ij.symm, cn_some uj, pj]
  have occ : Occ f (Tr v g (0, 0)) := ⟨j, by rw [fj]; rfl⟩
  have stuck : ∀ x P, f x = some ⟨P, some (Tr v g (0, 0))⟩ → P ≠ Tr v g (6, 0) →
      ap rule A K0 (Tr v g (6, 0)) f (.one x) = f := fun x P hx hP => by
    simp only [ap, push, hx]
    have : mv f ⟨P, some (Tr v g (0, 0))⟩ (wf rule A K0 f x) = ⟨P, some (Tr v g (0, 0))⟩ := by
      unfold mv; exact ite_eq_left occ
    rw [this, ite_eq_right hP, ← hx, Function.update_eq_self]
  have fix : ∀ x, ap rule A K0 (Tr v g (6, 0)) f (.one x) = f := fun x => by
    rcases cov x with rfl | rfl | rfl
    · simp only [ap, push, fj]
      rw [mid_stay (e := g) hf ij.symm jl il fj (by rw [fi, pi]) (by rw [fl, pl]) (hA _ (by decide))]
      show Function.update f x (if Tr v g (0, 0) = Tr v g (6, 0) then none else some ⟨Tr v g (0, 0), none⟩) = f
      rw [ite_eq_right bj, ← fj, Function.update_eq_self]
    · exact stuck _ _ fi bi
    · exact stuck _ _ fl bl
  refine Lost.cons (.two i l il) ?_
  rw [s1]
  refine lost_cycle [.one 0, .one 1, .one 2] [] ?_ (fun i => ⟨.one i, by fin_cases i <;> simp, rfl⟩)
    (Or.inr ⟨j, _, fj, not_near (by decide)⟩)
  simp only [rn, List.append_nil, List.foldl, fix]

/-! ## The case distinction -/

/-- The entries of the set `m` hold for the decision `G`. -/
def Sat (G : Node → Node → Option (ZMod 6)) (m : ℕ) : Prop :=
  ∀ i v, v < 7 → m.testBit (7 * i + v) = true → sem G (kk i) = dv v

theorem rowOk_sound {gd : List (ℕ × ℕ) → ℕ → Bool} {P : ℕ → Prop} (hP : ∀ m l c, (∀ e ∈ l, e.2 < 7 ∧ m.testBit (7 * e.1 + e.2) = true) →
    gd l c = true → P m) : ∀ (l : List (List (ℕ × ℕ) × ℕ)) (M : ℕ), rowOk gd M l = true → ∀ n, sl M n ≠ 0 → P (sl M n)
  | [], M, h, n, hn => by
    have : M = 0 := Nat.eq_of_beq_eq_true h
    subst this
    exact absurd (by simp [sl]) hn
  | x :: l, M, h, n, hn => by
    rw [rowOk, fzn_eq, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    cases n with
    | zero =>
      have e : sl M 0 = M % 2 ^ 112 := by unfold sl; rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
      rw [e]
      refine hP _ _ _ (fun e he => ?_) h2
      have := h1 e he
      rw [Bool.and_eq_true] at this
      refine ⟨Nat.lt_succ_of_le (Nat.le_of_ble_eq_true this.1), ?_⟩
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
      exact Nat.eq_of_beq_eq_true this.2
    | succ n =>
      have e : sl M (n + 1) = sl (M / 2 ^ 112) n := by
        unfold sl; rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mul_succ, Nat.add_comm 112]
      rw [e] at hn ⊢
      exact rowOk_sound hP l _ h3 n hn

theorem rowsOk_sound {gd : List (ℕ × ℕ) → ℕ → Bool} {P : ℕ → Prop} (hP : ∀ m l c, (∀ e ∈ l, e.2 < 7 ∧ m.testBit (7 * e.1 + e.2) = true) →
    gd l c = true → P m) : ∀ (Ms : List ℕ) (l : List (List (List (ℕ × ℕ) × ℕ))), rowsOk gd Ms l = true →
      ∀ r n, sl (Ms.getD r 0) n ≠ 0 → P (sl (Ms.getD r 0) n)
  | [], _, _, r, n, hn => absurd (by simp [sl]) hn
  | _ :: _, [], h, _, _, _ => by cases h
  | M :: Ms, x :: l, h, r, n, hn => by
    rw [rowsOk, Bool.and_eq_true] at h
    cases r with
    | zero => exact rowOk_sound hP _ _ h.1 n hn
    | succ r => exact rowsOk_sound hP Ms l h.2 r n hn

theorem nx7_spec {f : ℕ → ℕ → Option ℕ} : ∀ {vs : List ℕ} {i j : ℕ}, nx7 f vs i = some j → ∀ v ∈ vs, ∃ a c, f v a = some c
  | [], _, _, _, v, hv => by cases hv
  | w :: vs, i, j, h, v, hv => by
    unfold nx7 at h
    split at h
    · cases h
    rename_i c hc
    rw [fzn_eq] at h
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨_, _, hc⟩
    · exact nx7_spec h v hv

theorem tre_sound {G : Node → Node → Option (ZMod 6)} {Ms Ts : List ℕ}
    (hM : ∀ r n, sl (Ms.getD r 0) n ≠ 0 → ¬ Sat G (sl (Ms.getD r 0) n)) :
    ∀ (n i T : ℕ) {j : ℕ}, tre Ms Ts n i T = some j → ¬ Sat G T
  | 0, _, _, _, h => by cases h
  | n + 1, i, T, j, h => by
    intro hS
    rw [tre, fzn_eq] at h
    split at h
    · rw [fzn_eq] at h
      split at h
      · cases h
      rename_i h0
      split at h
      swap
      · cases h
      rename_i h1
      refine hM _ _ (Nat.ne_of_beq_eq_false h0) fun i v hv hb => hS i v hv ?_
      have e : T &&& _ = _ := Nat.eq_of_beq_eq_true h1
      rw [← e, Nat.testBit_and, Bool.and_eq_true] at hb
      exact hb.1
    · generalize Ts.getD (i / 400) 0 / 2 ^ (11 * (i % 400)) % 2048 = c at h
      have key : ∀ o : Option (ZMod 6), ∃ v ∈ [0, 1, 2, 3, 4, 5, 6], v < 7 ∧ o = dv v := by decide
      obtain ⟨v, hv, h7, e⟩ := key (sem G (kk c))
      obtain ⟨a, d, h2⟩ := nx7_spec h v hv
      rw [fzn_eq] at h2
      refine tre_sound hM n _ _ h2 fun i w hw hb => ?_
      have hb' : (T ||| 2 ^ (7 * c + v)).testBit (7 * i + w) = true := hb
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hb'
      rcases hb' with hb' | hb'
      · exact hS i w hw hb'
      · obtain ⟨rfl, rfl⟩ : c = i ∧ v = w := by omega
        exact e

/-! ## The two lists of schedules

A row of `m0`, `m1` packs up to 40 sets of entries; `c0`, `c1` have the entries again, with the schedule: the last two
hexadecimal digits are the place of the black hole, plus 8, and the rest is in octal digits, read from the right. -/

def m0 : List ℕ := [
  0x20000002000000000000000000000100000100000000000000000000100000010000000000000000000040000002000000000000000000008100000000000000000000000000800000020000000000000000000101000000000000000000000000010000000100000000000000000000000020000000010000000000000010000002000000000000000000010000000200000000000000000400000000000000010000000000000008200000000000000000000000008080000000000000000000000001008000000000000000000000000080000008000000000000000000004080000000000000000000000000200000080000000000000000000020800000000000000000000000001080000000000000000000000000088000000000000000000000000001000000000200000000800000000000000000000080000000000000010020000000000002000000000000000000000001000002000000000000000000000080000400000000000000000000008002000000000000000000000000800100000000000000000000000040000000200000000000000000004000000000000100000008000000000000000000000000002000000010008000000000000000000000008001000000000000000000000000800000000000000000000000020100010000000000000000000000010000000000000000000000000000200000000000000010000000000000000000000000000000008000000000000000000000000000000000080,
  0x8000004000000000000000000002000000400000000000000000000400000040000000000000000000080000004000000000000000000000000001000000400000000000000000000100000080000000000000008000010000000000000000000001000001000000000000000000000020000000000000200000000000020000010000000000000000000000000000001000040000000000000000000010000000200000000000040000010000000000000000000008000001000000000000000000001000000100000000000000000000000000002200000000000000000000a00000000000000000000000000080000080000000000000000000000000002010000000000000000001200000000000000000000000000000000420000000000000000000102000000000000000000000000000020000000000400000000000000002000000000080000000000000021000000000000000000000000000100000000040000000000000000410000000000000000000000000010000004000000000000000000000000004000000040000000000000100000080000000000000000000020200000000000000000000000001020000000000000000000000001002000000000000000000000000080200000000000000000000000004020000000000000000000000000090000000000000000000000000008000002000000000000000000000200000000000040000000000000110000000000000000000000000040000008000000000,
  0x10000008000000000000400000010000000200000000000001000000040000800000000000004000000004000010000000000000400000000400000800000000000040000002000000020000000000000100000002000010000000000000400000000200010000000000000040000200000000010000000008000000000000000000000001000000004008000000000000000000000080040000000000000000000000008000000000000000000001000000040400000000000000000000000040000000000000000000010000000010000000000000000001000000002000000000000000001000008000000000000000002000000000800000000000000002000002000000000000000000000200000000000000200000000000020000000000000010800000000000000000000001000000000000000200000000000004000000000000002000000001000000000000000200400000000000000000000000020080000000000000000000000000040000000000001000100000000000000000000000800000000000020000000400000000000000000002000000080000000000000000000000000010000100000000000000010040000000000000020000000000000000000000004000000000000100000004000000000000000000000200000000000000400000000000084000000000000000000000000020400000000000000000000000004040000000000000000000000000804000000000000000000000000010400000000000000,
  0x80000008400020000000004000000000000040000020000000000080000000010000200000000008000000000000400020000000002000000000000040000000000000000000800001004000000400000000000100000000400000001000020000000000000040000000004000000000000008010000000002000000002000000000400000000000000001000000100100004000000000000000000800004000400000000040000000000000400000000200004000000000000040000000010000000000000000004040000001000000000000000000402000000200008000000000000040080000000000000000000200004000400000000000000000020000400100000000000200000000000000800000020000200000000000004002000000000002000000000000008400000000000200000000000000810000000000000000020200000000000002000000000000000400400000000200000000000000020040000000000000000100000020010008000000000000000000002001000800000000000000000008000040004000000000000000000400004008000000000002000000000000010020000000000000000000400100000000080000400000000000004000000010000040000000000000400000000400004000000000000040000020000000020000000000000100000400000000000800000000400000040000000000040000000040080000000000000000000400004000000010000020000000000000400,
  0x400000200000000400000000004000000010000000040000000080000200000000000004000000008000010000000000000400080000000000200000000000000808000000000020000000000000100000008000008000000000000400000000800020000000000000040000000040001000000000000004000000000000022000000000000008000000400002000000000000040000000040002000000000000004000000080000000000400000000400000000100000000000000000042040000000000010000000040000000000000000001040000000080000000100000000200000000000001000000000100000002000000004000000000000000000080000080400004000000000000000010000040004000000001000000000000004000200000000100000000000000400002000000000000000010000040000000020000000000001000004000000002000000020000000000400080000000000000000010000040000004000000020000000000000100002000000000000800000000400001000000000000000010000040000000010000000000000000004108000000000002000000000000008000800000000000000010000040000040000000000000001000004000400000000080000000000000400010000000000000000010000040002000000000800000000000004000000001000000000000000000440000000100000000000000000040100000000000000000800000044000200000000010000000000000400,
  0x800000000000000000080000400080000000000000000100000001000001000000000000020000004000000000000800000002000000400000000000040000000200000040010000000000000000010000000100800000000000000000040000400200000000000000000100000001008000000000000000020400000000800800000000000000000000400000000000800000020000000040040000000000000000010000000100000010000100000000000000400080040000000000000000000040040010000000000000000000010004000000000000000000004001000000000000020000001000004000000000000002000000100000200000000000004000000200000000400000000000020000001000001000004000000000200000000000004004000000000000000000000801000040000000000800000000000040000000000000000200000020010000800200000000000000000000400000200000000000040000000040040000000000020000000000000100000010000080000000000000400400000000000000000000200100000000000020000002000000004000800100000000000000000000400000000000000000210000000040020000000000020000000000000100800000000000000000020000400000000800010000000000000040000008000000020000000000000100000008000080000000000000400000000000000000010000020040000000000000000001000004004001000000000002000000000000010,
  0x1020040000000000000000000000000010004000040000000000000010200000100000000000000000001020000200000000000000200000000000200020000000000020000000200020000000000002000000000000008000000400000100000000100800000000000000000020000000020020000000000040000000001000002000000000000000204000000000200000000000000000000820000000000000100100000000000000002100000000000100000000000040200000000000000000000000000020000081000000100000000000400000000400000000000000000000200000410000800000000000000021000000004000000000000000002080000000400000000000000000204000000002000000000000000000400004000001000000000000400000000400400000000000000000202000000000000000008000002000000004000801000000000000000000000400000080000000000040000000040000000000000220000000000000100000010000200000002000000000000000000100000020000000040000000080002000000020000000000000004000200000002000000000000000000400000000200000040000000000000420000000000000100000800000000000002000000400000000000200000000200000040000000010000000000020000000400000400000000000002000000400000080000000000010000000040000000000010000000020000004000000200000000000002000000400,
  0x200010000000000001000000000020002000000000000100080000000000010000000020000002000000000001000000001000000200000000000100000200000000040000000000000000010000000081000000000001000002000000000000000002000102000000000000008000000000010000000010000000002000000000000001000000010080000000000100000200000000080000000000000000010000000100000400000000004000000001000100000000000100000000100000040000000000010000000010000000000800000000000800000000400040000000001000000000000040080000000000010000000010000000000000000004000020000002000002000000000100000200000000000400000000010000000008000000080000000001000000000800000000400000000100000000080000002000000000010000000010000001000000000001000000002000000010000000000100000200000000000000000002002000020000000000000001000000000100000000400200000000000100000000200000000000000000000000820000080000000200000000000400000000400000000000000000008200000400040000000000010000000020000000000000000000000082000100000000000040000100004000000000000000204000010000000000000000000002000001020000000000000100000000000100000000400000008000000000010000000040000002000000000001000000004000000,
  0x8000001000000010000100000000000800000000100000000000000800000010000000100001000000000004000000001000000080000000000800000000100000008000000000040000000010000000100000000004000000001000000010000000000800000000100000000000000080008000000004000000100000000000800000000400000008000000100400000000000000004000000000080000000010000002000000000004000000001000040000000000000000000200100000000000000420000000000000080000200000000000800000000400000100000000000080000000040000800000000000000001000004001000000000000000001000000008200000000000000000100000000800000020000080000000000004000000010000010000000000000400000000040004000000000000100000000004000800000000000010000000000400010000000000001000000000040002000000000000100000000000800400000000000010000000000080010000000000001000000000008002000000000000100000000001000400000000000010000000000100080000000000001000008000000000100000200000000000000001000100000000000010008000000000001000000004000000800000000000000000208000000000000001000200000000000010008000000000000000002040000000000000020004000000000000100000000002000800000000000010008000000000000000002020000000,
  0x20000000000000001004000000002000000000000000100800000000200000000000000010200000400000000020000000001000000000000000000010008000040002000000000200000000000010000200000000080000000000001000020000000004000000000000100000000000002010000000000004000000000008000000002000000400040000000008000000000000100000000000004010000000000010000000000000000000002000100100000008000000100800000000000000008000000010000000000010000000000400001000000010000000000000040000000000001000100000000000008010000000000010000000200000001000000000001000000000000100100000000000100000004000000010000000000010000000000002001000000000001000000000000000104000000000800000010000000010000000000010000000000000001040000000004000000000000000104000000010000000000000040010000000000010000000000008001010000000000000000000000800100000000000100000020000000010080000000000000000000010001000000000001000000080000000100400000000000000000000802000000000000010000000400000001004000000000000000000010020000000000000100000002000000010040000000000000000000200200000000000001000000000000004000000100000001000000000000200000010000000100001000000000000001000000008,
  0x80000000000000000000801000000010000000000080200000000000100000000000000000008010000000000400000000040000001000000000000800000020200000000000000004000080000000000010000000000000000000102100000000000010000000100800000000000004000000000100000000000010004000000000000000000001001000400080000000000000000000100000008000000010080000000000000200000000010000000000001000000040000000100800000000000004000000000080000000000010000400000000020000000000001000000020000000100800000000000004000000000400000000000010000200000000000000000001001000000400000000000000210000000002000000000080000000000010000000000000000040000000009000000000200000000000210000000040002000000000000000000010000000000000800010000000001000400040000000000000000000100000000000002000000020000010000000100000001000000000001000400010000000000000000000100000000000010000100000000010000000000002000010000000001000000000000400001000000000100000000000080000100000000010000000000000000020040000001000000000000000002000001000100000000020000000200000000010000000000000000040000000101000000000000000004000000000500000000800000000080000000010000000000020000000000000001002,
  0x2102000000000000010000000000000100000000800000000800800000000000010000000200000000000001000000008000000010000800000000000100000004000000000000010000000080000000080008000000000001000000000000000000008200008000000000002000080000000000010000000800000000000001000000008000000000400000020200000000000000000020000002020000000000000000001000000202000000000000000000040001000000000100000000000100000100000000010000000000000800000202000000000000000000040000020200000000000000000100000002020000000000040000000000000002100000000002000000000000000210000000000000000000080040000000010000000200000000004000000001000000020000000002000000000100000100000000000000021000000000008000000000000002100000000000400000000000000000080100004000000000000000020800000008000000000000000000001001000000000000000800000000400100080000000000000000000040010000000200000000008000000001000000000100000000000200000002001000000000000000000008010000000001000000000002000000010000800000000000000000080100000200000000000000000008010000040000000000000000000801000000000100000000000200000000400000010000000000020000000020000001000000000002000000001,
  0x80000000000402000000000000008000000000080200000000000000010000000001020000000000000100000000000402000000000000020000000000040200000000000001000000010040000000000000000200000000000802000000000000040000000000040200000000000020000000010040000000000000001000000001004000000000000000040000000000080200000000000000000040010100000000000000000000002001010000000000000000000000100101000000000000000008000000000004020000000000000800000000000802000000000000100000000000080200000000000000000008010100000000000000000000000401010000000000000010000000000100000000080000000000000200000000000000010400010000000001000000000800000080000000000100000000200000000000000200000000000000010010000000010001010000000000000400000000000100000200000000000000000002002000000000400000008000000001000000000800000800000000000000000200000080080000000000010000000000008000000020000001020000000000000000800000000100000200000000000000000000010200000008000000000000000000000102000200000000000000020020000000002000000000000100000000020000004000000000000000000102000400000000000040000000010200000000000020000000000000010000000080000000040000000102000000000,
  0x2000080100000000040000000010000000100000100000000000000000100008000000000400000000100000000400001000000000000200000000080000100000400000000000000008001000000000000000002040000000001000000002000000000000080020000000000000000020400000000010000000040000000000000800000000020010000000000000100000000001001000000000000010000000000000000040000000081000000400000002000000000000080010000000000000000020800000000800000000000000002080000000080000000000000000100000000800000000000000200002000010000000000080100000000000001000040000000010000000000000100000000200000000200000000010000001000000000000002000000400200000000000000000208000000000000000200010000000000000200000000400000000000200001000020000000000000000000200100002000000001000000000000010000000000020001000000000000008000000040010000000000000100000000000200010000000000000040000000020001000000000000002000000002000100000000000000100000000200010000000000000400000000400001000100000000000000000000020020000000001000000000002002010000000000000000000000100201000000000000000000000008020100000000000000000020000000000004020000000000002000000000000802000000000,
  0x10001000000000000000000820001000100000000000000000081000100010000000000000000008010010001000000000000000000802000000800010002000000000100000100000000080000000000008000010000000010000000000000800001000000008000000000000080000100000001000000000000008008000000000000000001000000008080000000000000000202000000000000000002010000100000000000010000000000000000000800800001000000000000004000000080000100000000000000000002008000010020000000000000000000800200000000000000000202000000000100000000000000000004008000004000000000000000000400800001080000000000000000000080000040000000000000000002008000004000000000000000000800800000420000000000000000000080000104000000000000000000008000004000000008000000000000800000400000001000000000000080000044000000000000000000008000004000000040000000000000800000400000008000000000000080000040000001000000000000008000004000040000000000000000800000400000000000004000000080000100000000000000001000008000004020000000000000000000800000400000000000000001000080000040000000000000002000008000004000000000000000100000800000400000000000200000000080000000000000820000000000000080010000000000000000200000800,
  0x10000000000040000000004800001100000000000400000000080000101000000000040000000008000000020400000080000000001000001200000000000400000000080000100000200000000000000008400010000020000000000000000820001000002000000000000000080800100000200000000000000008040010000020000000000000000802001000002000000000000000080102100000000000000000040008000210000000000000000001000800021000000000000000000200080000100000100000002000000008000010000000400000200000000800001000000000004000000010080000102000000000040000000008000010000001000000200000000800021000000000000000004000080000100000020000002000000008000010000004000000200000000800801000000000000000002000080000100000080000002000000008000011000000000000400000000800001010000000000040000000080000120000000000004000000008000010000000000000080000004800001000000000000008000000880000102000000000004000000008000011000000000000800000000800001010000000000080000000080000120000000000008000000008000010200000000000800000000800001000000000000008000008080000100020000000200000000008000010004000200000000000000800041000000000000000002000080004100000000000000000400008000410000000000000000080000800,
  0x4000000800000200000000800000400000040000020000000080000040000100000002000000008000004000000000000080000004800000400000000000008000010080000040000000000000800000808000004000000000000080000008800000400040000000010000000080000040002002000000000000008000004000100200000000000000800000400008020000000000000080000100000100000100000000008000010000000400010000000000800001000000080001000000000080002040000000000000000020008000204000000000000000004000800001008000000000800000000080080040000000000000000010008000010200000000008000000000800020400000000000000000100080010000020000000001020000000000010080000000004000000000800001000000800001000000000080000100000040000100000000008000010000002000010000000000800001200000000000800000000080000100000010000100000000008000010100000000008000000000800801000000000000000008000080080100000000000000000400008008010000000000000000004000800801000000000000000000100080000100800000000004000000008000410000000000000000002000800801000000000000000000200080000100000000000400000000808000010080000000000800000000800001000000080000020000000080000100000000000000800001008000010000000000040000000008800,
  0x8004000000000000000004000800040000000020200000000000001000040000200000000000000008400004000020000000000000000820000400002000000000000000080800040000200000000000000008040004800000000008000000000800000400002000000000000000080200040000200000000000000008010004800000000000800000000800000400100000000000000000081000040010000000000000000008200004001000000000000000000804000400100000000000000000080200040000004000100000000008000004000000000040000000004800000400000000004000000010080000040000000000400000000808000004000000000040000000008800000400200000002000000000080000048000000000040000000008000004000010000010000000000800001000040000000010000000080000040010000000000000000008010204000000000000000040000800001000800020000000000000080000040040002000000000000008000004010000200000000000000800000400800020000000000000080000050000000000004000000008000004080000000000400000000800000410000000000040000000080000048000000000004000000008000010010000200000000000000800000600000000000040000000080004000000002020000000000000080004000008000000200000000800000400000400000020000000080000040000020000002000000008000004000001000000200000000800,
  0x201040000000010000000000140000100000000000004010000000000000001020040000000000001000001020000000000040000000004000100000000800200000100010000000000000000008400400002000000000002002000000000100000000002080000000100000040010000000000000000008400000000000004000020200000400001100000000000800000000080000100000802000000000000008000010000100200000000000000800000100000000000410200000000008000000000000001020040000000006000000000008000000000800000500000000000080000000080000040800000000008000000008000004100000000000800000000800000600000000000080000000080000050000000000040000000008000004080000000004000000000800000410000000000400000000080000060000000000040000000008000000020000004001002000000000000400000800001000000000080000040000040000100000000008000004000002000010000000000800000400000100001000000000080000040000008000100000000008000010000200200000000000000800000500000000000800000000080000040800000000080000000008008004000000000000000020000800800400000000000000008000080080040000000000000000400008000404000000000000000020000800040400000000000000008000080004040000000000000000020008008004000000000000000002000800,
  0x4000000000000020000040001000400000000000002000002000100000000000000080200000200010004000000000000020000100001000010000000000002000010000100040000000000000200000800010000000001000000020000000001001000000400000802000000000100000000100000080200000000010000000008000008020000000001000000200000000002080000000100000000000000080208000000010000000000000000020080000009000000200000000002040000000100004040000000000000000400008000000000010000020200000001000000410000000000800000000080004000000002000000020400000000400000000200000002000000800000010200000000800200000000004000000002000000000010010000000000000004000020000401000040000000020000000202000000000000000000080400000000410000000000000200000082000020000000008000000000810200000000000002000000000081020000000000000400000000008102000000000000080000000000810200000000000010000000000081020000000004000080000080000000000001000000200000000000810200000000000000000100000101020000000000000080000000004102000000000000000000000004010200010000000000000802000001020000000000000000100200000102000000000000000020020000010200000000000000000200000001020000000400000000000201020000002000000,
  0x8000020020000000001000000000000100002020000000100000000000080000202000000010000000000004000020200000001000000000000200002020000000100000000000008000202000000010000000000000400020200000001000000008000000802000000000100000000800000000204000000010000001000000000020400000001000000010000000002040000000100000008000000000204000000010000000000000008000080000040400000000000010000008000002040000000000000000200800000050000000000000000020080000101000000000000000002008000008100000000010000000200000000010100000001000000020000000001040000000100000002000000000102000000010000000200000000010080000001000000020000000001004800000000000002000004000100000040000000000200001000010000010000000000020000100001000008000000000002000010000100000400000000000200001000010000020000000000020000100001000000800000000002000010000100080000000000000200000800010000000001000000020000000001002000000002000800000000000101002000000002000000020000008000100000400001020000000000000400008000000800000000000100000800004000010200000000000000020000400001020000000000000000000000000804000000002100000000000000080400000000110002000000400001020000000000000,
  0x8000400000000000100001000000800040000100000010000000000000020080000100020000000000000002000000040002000004000000000200000004000200000800000000000002010400000000400000000000000201040000000020000020000040000000000004000100002000000000000000020400020000200000000000020000040001000080000100000000000000000040804000000000000200000400010000400000000000020000020001000040000000000002000008000100040000800000400000000000010000000080000040020000000001000000008000002002000000000100000000800000000208000000010000000100000000020800000001000000080000000002080000000100080000000000000200000200010000000004000010020000000001000000000400020002000000000100000000040001000200000000010000000004000080020000000001000000000400004002000000000100000000020400000000000080004000000004000020020000000001000000001000001002000000000100000000100002000200000000010000000010000100020000000001000000001000008002000000000100000000100000400200000000010000200000000201000000000000800000001000002002000000000100000000080000100200000000010000000008000200020000000001000080000200000000000200400000000000080000800200000000010000000008000040020000000001000,
  0x8000000020000000000000001010000080040000000080000000100000000014000000000000000010010000001400000000000000001010000000140000000000000000104000000014000000000000000010200000001400000000000000001008000000140000000000000000100404000000002010000000040000000000000410000000200000001000000000040800000020000000100000000004040000002000000010000000000402000000200000001000000000040100000020000000100000000004008000002000000010000000000400000000080000009000000000040000000008000000500000000004000000000800001010000000000400000000080000081000000008040000000040000000100000010004000000004000000010000000100400000000400000001000000080040000000040000000100000004004000000004000000010000000200400000000400000001000020000200000000000200400000000020004000000004000000010000000000400400000200000001000000000140000000000000000100200000044002000000000000010000000010400200000000000001000000000840020000000000000100001000004000000000001000010000004000400000000000100001000001000040000000000010000100000800004000000000001000010000200000000201000000004000000004000040000000000010000100000200004000000000001000010000000202000000004002000000000,
  0x80000010004000000001000000008000008000400000000100000000800000400040000000010000800002000000000002001000000000000000000008002000040100080000020000000000020020000004000000000000040000000041000000200000000004000000002100040000000000000400000000110000000002000200000002020000000000000000020000010204000000000000000002000001020800000000200000000201000000002000000400000040000000000004000100040000004000000000000200010000004000400001020000000000000400000040000000000008000100000400004000010200000000000000200002000000000002002000000001000040000102000000000000002000004000010000000400000000400000000001080000002000000800000040000000000004000100080000004000000000000200010008000000400000000000080001000040000040000000000004000100004000000000010000000020020000400000400000000000080001000040000000020000000000400100000000800002000040000000010000000080400000000800000001000000040040000000080000000100000002004000000008000000010000002000400000000800000001000000100040000000080000000100000001004000000008000000010000400000000200000001000000010000000000020004000000004100000000000002000400000000210000000000000200040000000011000,
  0x80000400001000000100000000004000040000100000010000000000200004000010000001000000000000000400001000080000080000000000040000100008000000800000000004000010000800000040001000000400001020000000000000000000202000000000200000001000000014000010000000000000080000004400201000000000000000000001040020100000000000000000000084002010000000000000001000000400001000000040000000100000040000100000002000000000000004000010000002080000001000000400001000000080000000000000040000100008000010000000004004000010008000000000000000400400001000400000000000000000202000000000200000002000000000008010202000000000000200002000000000002001000000000000040080100020000000000000000000002000000820000400000000020000000000002400002000000000004000108002000000000080000020000000000020010000000400000000201000000001000000000000002000000010000000041000000000000200400000000210000000000000080040000000021000000000000004004000000002100080000000000000400000000410000000000000010040000000021000800000000000004000000001100040000800001000000000000010000000000000100040000000021000000008000000004000000002100040000800000200000000000010000000080000020004000000001000,
  0x401001000200000000000000020040000100080000000000000001004000010008000000000000000800400001000800000000000000200040000100080000000000000010004000010008000000000000000080400001000400000000000000020040000100040000000000000001004000010004000000000000000800400001000400000000000000200040000100040000000000000000020200000000020000000010000002020000000002000000002000000140000100000000000001000000014000010000000000000040000001400001000000000000002000000140000100000000000000100000014000010000000000000200400000400001000000040000000400000040000100000004000000080000004000010000000400000002000000400001000000040000000080000040000100000004000000004000004000010000000200000004000000400001000000020000000800000040000100000002000000020000004000010000000200000000800000400001000000020000000040000040000100000008000000040000004000010000000800000008000000400001000000080000000000000202000000000200000000420000004000010000000800000000000000000201020000001000000080000040000100000008000000000000004002010000000040000000000002020000000002000000008010000040000100000010000000000100010000000000000000008040010000400001000000100000000,
  0x2001020200000000000100000002000100000000000001000000020000040000020004000000000080000001020800000000000000020000000102080000000000000001000000010208000000000000000800000001020800000000000010000200000000000200080000000020000000010208000000000000001000000001020800000000000000800000000102000010000000010000000000010200000400000004000002000000000002001000000100000000000102000002000000010000000000010200000800000004000002000000000002002000000000400200000000000200080000000000010000010200000000000100000001000001020000000000004000000100000102000000000000200000010000010200000000000010000001000001020000000000020000000100000102000000000000800000000000010200800001000000000000000001020080000080000000800200000000000200080000000100020000000000020008000000000000000001020080000008000000000400020102000000000000000000100002010200000000000000000008000201020000000000000000000000000102008000000400000200020000000000020008000000000400000001020800000000000004000200000000000200080000000000004080010002000000000000000000400401000200000000000000000041000100020000000000000000004040010002000000000000000000402001000200000000000,
  0x100000000001020000100000000000400000000102000010000000000100000000010200001000000000080000000001020000100000000004000000000102000010000000000000000002000000820000100000200000000001020000040000000080000000000102000008000000000200000000010200001000000000800000000001020000040000000080000000000102000002000000002000000002000000020800000000200000000200000002020000000000000000020000000200004010000000000002010000000000201000000080000008000100000000400000000000020000000200001010040000000000000001020040000000000002020000000002000000040000000208020000000200000000040000000200010000000000000100000002100200000002000000000800000002000100000000000001000000022002000000020000000002000000020001000000000000010080000800000000010000000040000010004000010004000000000000800010000000000100000000400080000002000100000000000001000004000000010204000000000000000080000001020400000000000000020000000102040000000000000010020000000040020000000000000800000001020400000000000000200000000102040000000000000000000080010202000000000000001002000000008002000000000000000000040102020000000000000000000100010202000000000000000000004001020200000000000,
  0x2000000040000000004400000040200000000400000000040000000020080000100000000004000000080000100000800000000400020000000020000000002000040002000000002000000000800004000000000000200000080000020400000000000000800008000001040000040004000000200000000008008000001000000000000000000408000000000020000008000004040008000000000000000800000404000000080000200000800000000400000000200000004000000008040008000800000200000000000004000800080000100000000000000400080008000000800000000000040008000800000100000000000004000000000800001080000008000000000004000000000100040000040000000008000000800000080010000800080000040000000000000400000004000000000100240000000008000800000800000000000004000200000000202000000000000008400000200000000000200400000000010000000010204000000000000200000000200000001000000010000000000100102020000000000000001000000010204000000000000400000000001020000080000000400000000000102000004000000040000000000010200000200000004000000000001020000080000000800000000000102000004000000080000000000010200000200000008000000000001020000080000000200000000000102000004000000020000000000010200000200000002000000000001020000080000000,
  0x1002000000004000000000400000200200000000400000000040000000020004000100000000004000000002010000010000000000400000000200400001000000000040000000020020000100000000004000000002001000010000000000400000000200000004000000010040000000020000000400000000084000000002020000000000000000410000000202000000000000000040400000020200000000000000004020000002020000000000000000401000000202000000000000000044000004020000000080000000004000400002000000000000002000400800000200000000000000400040001000020000000000000008004000004002000000000000000800400001000200000000000000080040000800020000000000000008004000040002000000000000000800400002000200000000000000080040080000020000000000000020004008000002000000000000001000400000000200080001000000000040000000020200000000000000004200800000000000000080000010400000000000020000008000001040080000000000000000800000404008000000000000000080000010400020008000000200000000000001000000010000080000000000004080000002020000000000000000408000000220020000000000000040000000021002000000000000004000000002080200000000000000400000800200000000000000080040002000020000000000000020004000200002000000000000001000400,
  0x10000010100000000400000000000400001010000000040000000000020000101000000004000000000001000010100000000400000200000000000008000002040000000000008000101000000004000002000000000008100000000400000000000000004010000000440000000000000000401000000804000000000000000040100000008400000000000000004010000010040000020000000000041000000004000800000000000000100000800400000800000000000010000080040008000000000000001000040004000800000000000000100002000400000000008004000010000000040000000000800200001000000004000000000080008000100000000400000000008010000010000000040000000000800800001000000004000000000080010000100000000400000000008020000010000000040080000010000000000020000000080002001000000000000000000408080000200000000000000400040008000020000000000000020004000800000000000000100001000400080000200000000010000000040008000020000000000000010004000000082000000008000000000400000020200000000800000000040000020020000000080000000004000000102000000008000000000400000080200000000800000000040000010020000000080000000004000000082000000004000000000400000020200000000400000000040000001020000000040000000004000000802000000004000000000400,
  0x200008000100000000400000000020010000010000000040000000002000800001000000004000000000200010000100000000400000000010004000010000000040000000001000200001000000004000000000100008000100000000400000000010010000010000000040000000001000800001000000004000000000100010000100000000400000010000000000810000000040000010000000000081000000004000000080000000008100000000400000020000000000810000000040000001000000000041000000004000001000000000004100000000400000008000000000410000000040000002000000000041000000004000100000000000000100000800400000400000000000010000080040000100000000000001000008004000080000000000000100000800400004000000000000010000080040000200000000000001000008004008000000000000000100004000400020000000000000010000200040004000000000000001000020004008000000000000000100002000400020000000000000010000100040080000000000000001000010004000000000020000000100000000408000000002000000010000000040400000000200000001000000004020000000020000000100000000401000000002000000010000000044000000000200000001000000004200000000200200000100000000400000000010020000010000000040000000000080000101000000004000000000000400010100000000400,
  0x400000000000000102002000000080000000000000010200200000010000000000000001020020000002000000000000000102002000000000000002000000010200000000100000000200000001020000000020000000020000000102000000004400000000000000010200200000080000000000000001020040000000000000020000000102000000008000000000800001010200000000000000000200000001020000000100000080000010020000000001000000000002000000010200000002000000000000000401020000800002000002000000000002002000000800000200000000000200400000008000020000000001020000000002000000000000000102004000000008000200000000010200000000040000000200000000000000010100000000000200000102020000000020008000000000000100000000880000000000000001020010000000200000000000000100004000400000000000004000008000002040004000800000000000010000000080000000000020000080000020400000000000000800008000002040000000000000800000800000204000000080000040000800000000400000008000002000080000000040000000800000800008000000004004000001000000000002000000008200000100000000000200000000810000010000000000020000000080800001000000000002000000008000000000001000008000002040000000002000400001000000004000000000200020000100000000400,
  0x202000000008002000000000000008200000000800200000000000008020000000040020000000000000402000000004002000000000000010200000000400200000000000800020000000000020008000000000000000000040102000004000000000000000004010200000800000000000004000101020000000000000000004000010102000000000000000000200001010200000000000000000010000101020000000000000000000800010102000000000000200000000000410200000000000001000000000041020000000000000100000000008102000000000000020000000000410200000000000004000000000041020000000000000800000000004102000000000200000000000000010200100000001000000000000001020008000000004000000000000102000800000001000000000000010200080000000400000000000001020008000000020000000000000102000800000000800000000000010200080000010000020000000000020020000000800002000000000002002000000200000200000000000200100000010000020000000000020010000000000002000000040002000100000000000201000001000200000000000020020000000080020000000000002002000000004002000000000008000000000000010200080000002000000000000001020010000000800000000000000102001000000100000000000000010200100000040000000000000001020010000008000000000000000102002000000,
  0x200040100000040400000000000020004010000002040000000000000100401000000204000000080000000040100000020400000004000001000080040000040004000010002000000000000004080200001000200000000000000408020000100020000000200000000804000000002000001000040004000000000000008040100000010400000000000008004010000002040000010000000000401000000204000000000000008040100000020400000020000000004010000002040000000000000200401000000204000000100000000040100000020400000000000004004010000002040000000000002000200800000410000000000000010020080000021000020000000020000010200400000004000000002000001020010000000400002000200000002001000000040000000020000010200400000000000000002000401020000100000000000000200040102000040000000000000020004010200002000000000820002000040020000000000400002000200000002004000000000000200020004000200002000000040004000010000001000000001000002000000000002004000000200000200000000000200400000000000020000000400020000800000000002004000010002000000000000000200200001000200000000000000020010000100020000000000000002000800010002000000000000000200040001000200000000000008020000000080020000000000000402000000008002000000000,
  0x400201000080000040000020000000020000010200200000002000004002010000000200000000000002400001000000408000000000008040020100080000000000000000008000010201000080000000000000000201020080000010000000000000020102008000002000000000000002010200800000400000200000020201000000000000010000000000000002010040800040002000000002010200000800000000000002400001081000000000000020000000020102000002000000004000000002010200000200000000400000000201020000040000000801000002000000000000000081000000020002000400020000100000000002400000001002400000000000000280000008000200800000000040004002000040000000008008004000020000000000000000810000004000000002010040000040000000028000000800000080004000200002000200000000004000400000000240000000000040800040004000020002000000000040004000400002000200000000001000400000000200020004000000001040000000020002000400000000204000000002000200040000000040400000000080000008010000800040000000400000100041000000004000800000000000040100000010400000200000000004010000002040008000000000000401000000404000400000000200000100001000400800000000000004010000001040000000000002000401000000104008000000000000040100000040400,
  0x40000000021000400001000000000000000802008000001100000000000000080200800000410000000000000008020080000021000040000100020000000200000000800000008000000201000080004000400040000000000402400000000800000000000002008000004100000000000000200200800000210008000000000000020080000011000400000000000002008000004100040000000000000200800000110000002000000000020080000021000000000000004002008000002100000000000000800200800000210000000000000200020080000021000000000000020002008000001100002000000002000200000800010000200000000200020000020001000020000040020100000008000000002000004002000000000800010000000040400000001000400001000000000040020000008000004100000000004002000000800000110000000000400200000080000021000000000240000000000040800100002000004002000000000200010000000000800100004000008001000020400000020000000008000080002000000202000000000000010100204000400000008000000000800040000040020000000002000100000000020002000400020000400000200000800001008000008000000040000002020000000000000101000000404000010010004000000000000040000001021000400000000040000002020100000000000001000000004002010000800000100000000000400201000080000020000,
  0x200000800000008100008000400040400002020000000000000081004040010002000000000000008080204000020200000000000000810020400100020000000000000080800040008000000201000080008000204000800000008000008000800000400240000000000040800080000100400000000201004000008000210000020200000000000000810041000100020000000000000080800100400000000010004000008000010000000200000080000010800001000000020000008000004080000100000002000000800000208000210000000200000000020000800021000000020000000008000080000100008000000800000080008000010000000200040000000010800001000000020004000000004080000100000002000400000000208008010001000000000000000000808041000000020000000000100080004100000002000000000040008000404000000200000000001000800000000000010002008000002100000040008000000800000080008000004000000200000080000010800000400000020000008000004080000040000002000000800000208000004040000000001000400000800000400000020004000000001080000040000002000400000000408000004000000200040000000020800020400000020000000002000080000000400000000201024000000000404000000200000000004000800800400100000000000000000080800000008000000801020080000000000040000000020100400001000,
  0x40004000000002040040000100002000028000000080000080004000210001000200000000000000808001000240000000000040800080002100008000000080000080008000410000020200000000000000810]

def t0 : List ℕ := [
  0x6aad51a9b566a4d44055d8690d1eeadd4bacc8da480234c01915b2764cca0d2345688d19a1b42672ca40000c45ccb19532f65a694021d31d06f87531a02a00cf09a73506a4d51af3c4028e989514a3a98d0150062b4ed82f00e3c4de9ae3606ad9a80d03e050391b936603c2c84e0be0ec3d8542ee978a501f0281c8dc9b301e1f83c0790000440286c0fa0740f26204293c074845fc2d4b30c41822ec5c0b701c24c4489e0aa0100d0871a220cb18b31942ea4f8a11402c80000c2de3988910e1144c48c0cb01a3187a8ed1c442c880d70156426ecdfb115eebf4de9c000accce79d339a72ce49c53a0054e1a0840854d02a0b18006cdca0040854cfea03180068e000f3de7a4f29fb3ea7ccf89f736a7e00e1b236801a3ca1f4266a8d69db3b1edcf19e13be77000016bf85a9661883045d8b816e038cd92613c1540201a10e34441963268030550c569746e480af162008218060b21382f83b0f6150bba5e0fc1e03c8000220143d0670372100d0871a220cb18b31942ea4f8a11402c80000c5fc2f87f8f91bc1540216f1cc3187a8ed1c442c880d70156411e50fa133546b4ed9d8f6e78cf09df3b80000b9bb37ec657bafd37a70002b3339e74ce69cb392714e80153866e0e000f3666c4cc9b63646d0035fc2f8cd9261bc1540201a10e34441963268030550c569746e480af162008218060b21382f83b0f6150bb9f10fc1e03c800022014878f61e439c70c8701a3a45600f0261b40800109e0f01186405604804009,
  0xa054168180db1e38003a3ca1941a690d69db3b1edcf19e13be770000173de7a4f29fb3ea7ccf89f736a7e00e1b2368018aa18b28a894a115e2c40104300cbf85a9661883045d8b816e0384988913c1540201a2c4350420811663285d48e142280590000181602104405c0d4088050f419c0dc84178398630f51da388859101ae02ac823ca1941a690d69db3b1edcf19e13be770000173766fd8cb1b63a6f4e000566673ce99cd396724e29d002a70cdc1c001e6ccd899936c6c8da0062a862c8c9c7290578b100410c0301a2c4350420811663285d4cf14228059000018bf85f0ff1f23782a8040b04842202e06a0440290f1ec3c8738e190c0349f8b001e04c368100021301c8240c01000900827a1642705f0761ec2a1773e25e0f31ea3d87b92f14a2c859517d1da4203c0687e0f01e40001100b20ce11e73d67a41620333ace0cf19f3408000000b3a6250ea1cf38e72ce61c539a7580731a02a00cd1a33630cc9989b234400aebb24644d39a619c3b2d35a800d640d55aa3536acd49a880abb0d21a3dd5ba975991b490046980322e656cf99eb3c67eceda000e674d05969a50088ad93b26650691a2b4468cd0da1339652000061c23ce7acf482c4066759c19e33e6810000001674c741d439e71ce59cc38a734eb00e634054019e134e6a0d49aa35e788050ad2ec5ccb61d12e0684069db05e01e419c23ce7acf482c4066759c19e33e6810000001674c719be1d4c680a8033468cd8c3326626c8d1002baec9191320,
  0x9b63646d0030342206a8cd1364d0060aa18b23271ca415e2c40104300cbf85f0ff1f23782a8040ac4842f0370f6150a31f10fc1e03c800022014878f61e439c70c8901a3ac5580f0261b4080010e215c868ce0ca1d03980008e094318410240209e85808411017035022016419a3466f5deb3d5364688015d764ac01b619c3b2db69580d644d39a619c3b2d369580d640d55aa3536acd49a880abb0d21a3dd0aeb73991b490046980322e656cf99eb3c67eceda000e674d05b59a50088adb1b5c6d4691a2b4468cd0da1339652000061e134e6a0d49aa35e788050ad2ec5ccb61d12e06840696b2e85c8a19da2e2f3c0682f00e7484a1d439e71ce59cc38a734eb00e6340540195f29e55cae02c406675d399e33e6810000001720cd1a33792f21e39b234400aebb25644c81aab546a6d59a9351015761a4347b9b72ee6323692008d3006456d8dae36a348d15a2346686d099cb290000311732c654cbd971a5008784d39a83526a8d79e20142b4b582f00e57ca79572b80b10199da46678cf9a0400000058f01c66f87531a02a00c789bd35c6c0d5c832be53cab95c05880cced2333c67cd020000002c780e337c3a98d01500668d19bc97a4f1cd91a20054acf09a73506a4d51af3c4028d0bcf05e01c0681f0281c8df9bb01e1602104405c0d4088050d81f40e81e4c20852700e90960c7311221c22898918196034630f51da388859101ae02ac84dd9bf622c2d8a9bd380015999cf3a6734e59c938a7400a9c3410810a9,
  0x3526a8d79e20142b4bb1732d8744b81a101a5acba172286768b8bd001a0bc039d2128750e79c7396730e29cd3ac0398d015006578a71542b60b10199d74e678cf9a04000000585604c1781b87b0a85112f07e0f01e40001100b20caf14e2a856c1620333b48ccf19f3408000000b1e038cdf0ea634054019a3466f25e43c7364688015d764ac89903556a8d4dab3526a202aec34868f736e5dcc646d24011a600c8adaeb576c8691a2b4468cd0da13396520000622e658ca997b2e34a010780e837c3a98d015006784d39a83526a8d79e20142b4b582f00e1581305e06e1ec2a1463e21f83c079000044028f137a6b8d81ab7a20340f8140e46e0cd00f0d81f40e81e4700851900e9082f0b39401165a0b751801a3988910e1144c48c0cb01a3187a8ed1c442c880d70156426ecdfb115e6c54de9c000accce79d339a72ce49c53a0054e1a0840854d02a0b40c06cdca0040854cfea033fc068e000e8f28850a9ac35a76cec7b73c6784ef9dc00005cf79e93ca7ecfa9f33e27dcda9f80386c8da0062a862ca2a39284578b100410c032fe16a598620c11762e05b80e1262244f055008068440d519a26c598ca175238508a01640000605604c1781b87b0a85112f07e0f01e40001100a1e83381b908068440d519a26c598ca17533c508a0164000060bc1cc3187a8ed1c442c880d70156411e510a153586b4ed9d8f6e78cf09df3b80000b9bb37ec658db1d37a70002b3339e74ce69cb392714e80153866e0e000f3666c4cc,
  0x356dc40681f0281c8db19801e1b03e81d03c8d810a4c01d2105e16728022cb416ea320347311221c22898918196034630f51da388859101ae02ac84dd9bf622bbd8a9bd380015999cf3a6734e59c938a7400a9c3410810a9a054168180d9b9400810a99fd4067f80d1c001d1e511a1735c6b4ed9d8f6e78cf09df3b80000b9ef3d2794fd9f53e67c4fb9b53f0070d91b400c550c594547a508af162008218065fc2d4b30c41822ec5c0b701c24c4489e0aa0100d08e11e234510b31942ea470a11402c80000c0a60e02e8340f6150a225e0fc1e03c8000220143d0670372100d08e11e234510b31942ea678a11402c80000c178398630f51da388859101ae02ac823ca2342e6b8d69db3b1edcf19e13be770000173766fd8cb1b63a6f4e000566673ce99cd396724e29d002a70cdc1c001e6ccd899936c6c8da0060684708f11a2889a00c154316464e39482bc588020860197f0be1fe3e46f05500814c9085d0681ec2a1463e21f83c0790000440290f1ec3c8738e1904034518ae01e04c368100021c42b9072d21943a0730001141386207a0480413d0ac0982f0370f6150bc9f12f0798f51ec3dc978a51642ca8be8ed2101e0343f0780f20000880590668d19bd77b4f54d91a200575d92b006d8670ecb6d6de0359134e698670ecb4d6de035903556a8d4dab3526a202aec34868f742e7dce646d24011a600c8b995b3e67acf19fb3b6800399d3416d66940222b6bad5db21a468ad11a3343684ce594800018784d39a8,
  0x182f0730c61ea3b47110b22035c0559047943683cd31ad3b6763db9e33c277cee00002e6ecdfb19636c74de9c000accce79d339a72ce49c53a0054e19b838003cd99b13326d8d91b400c0d0e41b62144f9340182a862c8c9c7290578b100410c032fe17c3fc7c8de0aa010291210b80c83d85428c7c43f0780f20000880521e3d8790e71c3200068b616803c0986d02000438857238904328740e60001982a0c20f80900827a14c1c05d0681ec2a17a3e25e0f31ea3d87b92f14a2c859517d1da4203c0687e0f01e40001100b20cd1a337aef61ea9b234400aebb25600db0ce1d96dadc006b2269cd30ce1d969adc006b206aad51a9b566a4d44055d8690d1ee85cab9cc8da480234c0191732b67ccf59e33f676d000733a682dacd2804456d7dac366348d15a2346686d099cb29000030f09a73506a4d51af3c4028569762e65b0e8970342034b59742e450ced17179a034178073a4250ea1cf38e72ce61c539a7580731a02a00cb09522b45741620333ae9ccf19f3408000000b0a60e02e8340f6150a225e0fc1e03c800022016419612a4568ae82c4066769199e33e681000000163c0719be1d4c680a8033468cde4bc878e6c8d1002baec95913206aad51a9b566a4d44055d8690d1ee6dcbb98c8da480234c01915b5f6b0d98d2345688d19a1b42672ca40000c45ccb19532f65c694020f01d06f87531a02a00cf09a73506a4d51af3c40285696b05e01c298380ba0d03d85428c7c43f0780f2000088051e26f4d71b0,
  0x640d55aa3536acd49a880abb0d21a3dd0b9373991b490046980322e656cf99eb3c67eceda000e674d05b59a50088adb03596ce691a2b4468cd0da1339652000061e134e6a0d49aa35e788050ad2ec5ccb61d12e06840696b2e85c8a19da2e2f380682f00e7484a1d439e71ce59cc38a734eb00e634054019602a2564f682c406675d399e33e681000000161481405c0641ec2a1444bc1f83c07900004402c832c0544ac9ed05880cced2333c67cd020000002c780e337c3a98d01500668d19bc9790f1cd91a200575d92b22640d55aa3536acd49a880abb0d21a3dcdb9773191b490046980322b6c0d65b39a468ad11a3343684ce5948000188b99632a65ecb8d28041e03a0df0ea634054019e134e6a0d49aa35e788050ad2d60bc038520501701907b0a8518f887e0f01e40001100a3c4de9ae3606ad8880d03e0503919533203c3607d03a0793002149603a420bc2ce500459682dd45c068e62244384513123032c068c61ea3b47110b22035c055909bb37ec457db1537a70002b3339e74ce69cb392714e80153868210215340a82d0301b372801021533fa80cff01a38003a3ca1b41e698d69db3b1edcf19e13be770000173de7a4f29fb3ea7ccf89f736a7e00e1b2368018aa18b28a8d4a115e2c40104300cbf85a9661883045d8b816e0384988913c1540201a1c836c4289f1663285d48e142280590000181481405c0641ec2a1444bc1f83c0790000440287a0ce06e4201a1c836c4289f1663285d4cf14228059000,
  0x6a202aec34868f736e5dcc646d24011a600c8adb0a636d0691a2b4468cd0da13396520000622e658ca997b2e34a010780e837c3a98d015006784d39a83526a8d79e20142b4b582f00e3c4de9ae3606adea00d03e0503922c44a03c288190cc0b41801100a1b03e81d03c97c10a4a01d2105e16728022cb416e9280347311221c22898918196034630f51da388859101ae02ac84dd9bf622c6d7c2042a6bd578b08036c54de9c000accce79d339a72ce49c53a0054e1a0840854d02a0b40c06cdca0040854cfea033fc068e000e8f2875089a835a76cec7b73c6784ef9dc00005cf79e93ca7ecfa9f33e27dcda9f80386c8da0062a862ca2695284578b100410c032fe16a598620c11762e05b80e1262244f055008068798dd19e200598ca175238508a016400006051032198168300220143d0670372100d0f31ba33c400b31942ea678a11402c80000c178398630f51da388859101ae02ac823ca1d4226a0d69db3b1edcf19e13be770000173766fd8cb1b63a6f4e000566673ce99cd396724e29d002a70cdc1c001e6ccd899936c6c8da00606a2a45619f32c9a00c154316464e39482bc588020860197f0be1fe3e46f0550081449086605a0c00880521e3d8790e71c3220068c318403c0986d020004250310521a01f8120104f4290280b80c83d8542ea7c4bc1e63d47b0f725e294590b2a2fa3b4840780d0fc1e03c800022016419a3466f5decbd5364688015d764ac01b619c3b2db5b700d644d39a619c3b2d35a780d,
  0x24d4882a804b213766fd6fadd5c26f4e000569673ce99cd396724e29d002affcdca0040854cfea033fc068e000e8f18530b61835a76cec7b73c6784ef9dc00005d74b5d3ce7ecfa9f33e27dcda9f80386c8da006140e099b24d4882a80401e2a862be062f1a8578b100410c0307b0a85103d0670363f9d5c7c01e9783d0670368bcf89783cc7a8f61eea3a034f89783cc7a8f61eea420340787e0f01e40001100a0e8cb86e0de1c03b1fd3ea87424049004048040130301b4348771de3b87605a0b60092e06e0de1a43b0ef1dc3b02d0490040480406a0d61b43a99347f18a30c5f23245c0106e0de4d4090080f6150369441e83e07d0fe7571f0078360dc1bca20f41f03e87f3ab8f803c090080da978a51642ca8bd5e47f01e0d83706f3e25e0f31ea3d87b92f14a2c859517d1da4203c068120101f83c079000044028100024f4288190cc0b41801100b20cd1a337aef4dea9b234400aebb25600db0ce1d96dadb806b2269cd30ce1d969ad3c06b206aad51a9b566a4d44055d8690d1ee85e6b9cc8da480234c0191732b67ccf59e33f676d000733a682dacd2804456d8531b68348d15a2346686d099cb29000030f09a73506a4d51af3c4028569762e65b0e8970342036de02f00e7484a1d439e71ce59cc38a734eb00e63405401a2346a8d11682c406675d399e33e6810000001720d11a354688b41620333b48ccf19f3408000000b1e038cdf0ea634054019a3466f25e43c7364688015d764ac89903556a8d4dab352,
  0x17e7d0cb10820a4047e0fb01531d151062064007ecc901b2f9151062064007ed6d01a29803d968b116a2e11d8baf91f83fb96b04e0a0000175b180d728812ae12c2785b0ba1b80e12e258018501802918f3c60aa012cc4b8915646b5d9396edf0010bf3e8658841052023f07d80ac092f9151062064007ed6d01a29803d968b116a2e11d8baf91f83fb96b04e0a00001765ddebe28812ae12c2785b0ba1b80e12e2580185018119089bc60aa010078b31942ea4707a0ce06dbad82b0003c508a0164000060bc2ce500459682dd22c068e62244384513123032c068c61ea3b47110b22035c055909bb37eb7d6eae137a70002b4b39e74ce69cb392714e80153868210215340a82d0301b372801021533fa80cff01a38003a3c614c2d860d69db3b1edcf19e13be770000173de7a4f29fb3ea7ccf89f736a7e00e1b23680185038224c4489e0aa0103d0670376426ecdfadf5bab84de9c000ae94e79d339a72ce49c53a0054e19b838003a3c614c2d860d69db3b1edcf19e13be770000173666c4cc9b63646d00321e3d8548e71c36426ecdfadf5bab84de9c000ae94e79d339a72ce49c53a0055039fe38003a3c614c2d860d69db3b1edcf19e13be770000173666c4cc9b63646d00301b6426ecdfadf5bab84de9c000ad2ce79d339a72ce49c53a0054e1a0840854d02a0b40c06cdca0040854cfea033fc068e000e8f18530b61835a76cec7b73c6784ef9dc00005d719eb5ce7ecfa9f33e27dcda9f80386c8da006140e099b,
  0xb272de4b80217f2f24acbb9752e6534bd01531e624c5963322634c901b2fa5fcc092d30a60cc301a29803d9693b2724db659652965b49e96b2d259800016bf8600a41242742a804b2b2c2ca4ae9572aa54cac9352b40709712c00ecc4b8915646c959396f25c010bf9792565dcba97329a5e80ac092fa5fcc092d30a60cc301a29803d9693b2724db659652965b49e96b2d259800016bf86049222724c2a804b2f2664c4ae9572aa54cac9352b40709712c00c078b31942ea4707a0ce06dbad82b0203c508a0164000060690ee3bc770ec0b416c0106a0d7210280b52cc310608bb1702dc070930f419c0d8ff149190078890f419c0d8f963c44c0789e0f419c0d8de63318c07855008068540d01996625c48ab235aec9cb76f80085f9f432c420829011f83ec054c7454418819001fb32406cbe454418819001fb5b4068a600f65a2c45a8b84762ebe47e0fee5ac1382800005caf794f76204ab84b09e16c2e86e0384b896006140600931122782a8040f419c0dd9897122ac8d6bb272ddbe00217e7d0cb10820a4047e0fb01531e5f0a600f65a2c45a8b84762ebe47e0fee5ac1382800005b5a99af32204ab84b09e16c2e86e0384b896006140600ff1f2f182a80421e418819001c36625c48ab235aec9cb76f80085f9f432c420829011f83ec054c9ada29803d968b116a2e11d8baf91f83fb96b04e0a000016d6a66bcc8812ae12c2785b0ba1b80e12e258018501803fc7cbc60aa01006d9897122ac8d6bb272ddbe002,
  0x173766fd87b0d6266f4e000566673ce99cd396724e29d002a81cff1c001e6ccd899936c6c8da0060357f0be3364986f0550096426ecdfb0f61ac4cde9c000accce79d339a72ce49c53a0054e1a0840854d02a0b40c06cdca0040854cfea033fc068e000e8f275cea9a235a76cec7b73c6784ef9dc00005d7f9eb62e7ecfa9f33e27dcda9f80386c8da006bf85a9661883045d8b816e038cd92613a154025909bb37ec3d86b1337a70002b3339e74ce69cb392714e80157fe6e5002042a67f5019fe034700074793ae754d11ad3b6763db9e33c277cee00002e8fcf69e73f67d4f99f13ee6d4fc01c3646d0035fc2d4b30c41822ec5c0b701c66c934930aa010078aa18b23648ca315e2c40104300c068540d01996625c48ab2364ac9cb792e0085fcbc92b2ee5d4b994d2f4054c798931658cc898d32406cbe97f3024b4c298330c068a600f65a4ec9c936d96594a596d27a5acb496600005caf95129e574ab9552a65649a95a0384b896006bf8600931122782a8040f419c0dd9897122ac8d92b272de4b80217f2f24acbb9752e6534bd01531e5f0a600f65a4ec9c936d96594a596d27a5acb496600005afe1803fc7c8de0aa012674cd9952ba55caa9532b24d4ad01c25c4b00321e3d8790e71c36625c48ab2364ac9cb792e0085fcbc92b2ee5d4b994d2f4054c998629803d9693b2724db659652965b49e96b2d25980001733a66cca95d2ae554a995926a5680e12e25801afe1803fc7c8de0aa01006d9897122ac8d92,
  0xbc778af22b15680092400648cb1161ac5598bfd6a2d5bf6b4d692c8000031652ee5dabb175aea5a202afcaf05e6b2d26a515e2bc806a4200f7857a2f75ac93528af55ec0355eac257e93528ac05820355aabb574ae55c2b756c029582b356578ef15e4562ad00124800c919622c358b7e17fad45ab7ed69ad2590000062cf59d77eef5e059ab400148f594bb976aec5d6ba96880ab7366d2100755eab956a495bab72fe2db5b4b616b80001691121dbb58f77522804550aa5522524aa94c018710ae230638dc17a208434a001b1fc328740e6001af06e0de1c03b1fd3ea87424049004048040690ee3bc770ec0b416c0106a0d6cdc3d8548f87c4bc1e63d47b0f752101a1f83c0790000440280f01d2117f0b52cc310608bb1702dc070930f419c0d8ff149248078890f419c0d8f912444c0789e0f419c0d8de13b24c078550082f0b39401165a0b748b01a3988910e1144c48c0cb01a3187a8ed1c442c880d70156426ecdfb0f61ac4cde9c000accce79d339a72ce49c53a0054e1a0840854d02a0b40c06cdca0040854cfea033fc068e000e8f275cea9a235a76cec7b73c6784ef9dc00005cf79e93ca7ecfa9f33e27dcda9f80386c8da006bf85a9661883045d8b816e0384988913c1540207a0ce06ec823c9d73aa688d69db3b1edcf19e13be770000173766fd87b0d6266f4e000566673ce99cd396724e29d002a70cdc1c001e6ccd899936c6c8da00643c7b0a91ce386c823c9d73aa688d69db3b1edcf19e13be77000,
  0x598bfd6a2d5bb4b4d692c8000031652ee5dabb175aea5a20297c2e85b293528b1f5ce035782f359693528af15e40352100748890d72ae45cc914025e15e8bdd6b24d4a2bd57b00d57ab095fa4d4a2b016080d56aaed5d2b9570add5b00a560acd595e3bc579158ab400492003246588b0d62df85feb516adda5a6b496400001891121ae55c8b992280455eab956a495bab72cd2db5b4b616b800016b7d702a64a4955298030e215c488b90ca1d0398003f41b8378700ec7f4faa1d090124010120101a43b8ef1dc3b02d05b0041a8359fb0f6150a225e0fc1e03c8000220143e01c02c05ef2acf59d77eef5e059ab40015e15e8bdd6b24d4a2bd57b00d57ab095fa4d4a2b016080d56aaed5d2b9570add5b00abf4acd595e3bc579158ab400492003246588b0d62acc5feb516adfd5a6b496400001891121ae2642b8d22804594bb976aec5d6ba96880a5f0ba16ca4d4a2c7d7380d5e0bcd65a4d4a2bc57900d48401ef0af45eeb5926a515eabd806abd584afd26a51580b0406ab5576ae95cab856ead8052b0566acaf1de2bc8ac55a002490019232c4586b16fc2ff5a8b56fead35a4b200000c48890d713215c6914022af55cab524add5b97f96dada5b0b5c0000bbb6b86f3a524aa94c018690ee3bc770ec0b416c0106a0d6c743d8547567c4bc1e63d47b0f751d01a1f83c07900004402de559eb3aefddebc0b3568002bc2bd17bad649a9457aaf601aaf5612bf49a945602c101aad55daba572ae15bab60157e959ab2,
  0x51aa8806a3b00f7d137a714a8941372705260353aa774a89413927652e03540a784f49ed3ea9250002964a914db7caf8df34e69d00125a00c9615f2c64d7809812674cd7d5fca644ca000062e95f6bf11d28a5138014428750ca140000b48091d342694d48f4025e852d7a52da564b200c348771de3b87605a0b60083506b63a1ec2a3ab3e25e0f31ea3d87ba8e80d0fc1e03c800022016f727f5297b2f5ded520a3c015f44de9c52a2504dc9c14980d4ea9dd2a2504e49d94b80d5029e13d27b4faa494000abeea4536df2be37cd39a74004968032ac542a814fa9d554aac05601516a392a2504fca355100d47601efa26f4e29512826e4e0a4c06a754ee951282724eca5c06a814f09e93da7d524a00052c95229b6f95f1be69cd3a0024b401974afb5f88e945289beca2143a8650a00005a5857cb1935dee4fea52f65ebbdaa41478024d8ab150aa053ea75552ab01580545a8e4a89413f28d5440351d807c04ba57dafc474a2944df6510a1d4328500002d812674cd80dfca644ca0000624048f7bd3e5f047a0114228250696d2b2590061c42b88c18e3705e88210d28006c7f0ca1d0398006bc1b8378700ec7f4faa1d090124010120101a43b8ef1dc3b02d05b0041a835b370f61523e1f12f0798f51ec3dd4840687e0f01e40001100a03c10de559eb3aefddebc0b3568002bc2bd17bad649a9457aaf601aaf5612bf49a945602c101aad55daba572ae15bab60157e959ab2bc778af22b15680092400648cb1161ac5,
  0x686d099cb290000311732b67ccf59e33f676d00075a46ed688d280401e784d39a83526a8d79e20142b4bb1732d8744b81a101a5acba172286768b8bb201a0bc0386e0de1c03b1fd3ea87424049004048040690ee3bc770ec0b416c0106a0d66b43d8542883d00f8140e4eae3e00f4bc5280f8140e47c4bc1e63d47b0f751d01a7c4bc1e63d47b0f752101a03c3f0780f2000088050d81f40e81ebe89bd38a544a09b93829301a9d53ba544a09c93b29701aa053c27a4f69f5492800157b93fa94bd97aef6a9051e00afbaac542a814fa9d554aac0529e5fa951282a5538a9c06a8b51c9512827e51aa8806a3b00eb2574afb5f88e945289b3ea2143a8650a00005a914db7caf8df34e69d00125a00c9615f2c64d77b93fa94bd97aef6a9051e009362ac542a814fa9d554aac0529e5fa951282a5538a9c06a8b51c9512827e51aa8806a3b00f80974afb5f88e945289b3ea2143a8650a00005b024ce99af53f94c89940000c532a554c25b4ac96401a4048ea6d4d27947a010388571222e4328740e6000fd06e0de1c03b1fd3ea87424049004048040690ee3bc770ec0b416c0106a0d67ec3d8542889783f0780f2000088050f80700b017bdc9fd4a5ecbd77b54828f0057d137a714a8941372705260353aa774a89413927652e03540a784f49ed3ea9250002afba914db7caf8df34e69d00125a00c9615f2c64d69b1812674cd7d5fca644ca000062ac542a814fa9d554aac0529e5fa951282a5538a9c06a8b51c9512827e,
  0x730e5c0112d00c4b1c4b887156b1833a2748e8608b8b74a0000622770ee11c138170adf9c300e769036dc18f008ff1dd31b14ef2c0a803b68eb8c4191316634d65ab01ae34c4191316634d639401a604c1985314630c7194014879cb395b5f6c2d8b9872e00896806258e25c438ab58c19d13a4743045c5ba500003113b87708e09c0b856fce18075c36f16b4c78047f8f0c9c0a77960540180f2f65f4bf82c406675d3d2303e050395b2b4c03ccf19f3408000000b3468cdbd37960e6c8d1002baec958036c338765b6b6e01ac89a734c338765a6b4f01ac81aab546a6d59a9351015761a4347aed6a2d4b23692008d3006456d89adb69348d15a2346686d099cb290000311732b67ccf59e33f676d000733a682dacd2804baec95913206aad51a9b566a4d44055d8690d1ebb5a8b52c8da480234c01915b626b6da4d2345688d19a1b42672ca40000c45ccb19532f65c694020f137a670d81abbaedb9a7b206aad51a9b566a4d44055d8690d1ebb5a8b52c8da480234c01915b626b6da4d2345688d19a1b42672ca40000c45ccb19532f65c6940200d03e050395d764ac01b619c3b2db5b700dc0ac81aab546a6d59a9351015761a4347aed6a2d4b23692008d300645ccad9f33d678cfd9db4001cdcad05a134a01115b626b6da4d2345688d19a1b42672ca40000cbaec958036c338765b6b6e01ac89a734c338765a6b4f01ac81aab546a6d59a9351015761a4347aed6a2d4b23692008d3006456d89adb69348d15a2346,
  0x67ccf59e33f676d00073726e8dccd2804456d89adb69348d15a2346686d099cb29000032ebb25600db0ce1d96dadb806b2269cd30ce1d969ad3c06b206aad51a9b566a4d44055d8690d1ebb5c8b8ec8da480234c0191732b67ccf59e33f676d00075c66ed714d2804456d89adb69348d15a2346686d099cb29000030079e134e6a0d49aa35e788050ad2ec5ccb61d12e06840696b2e85c8a19da2e2ec80682f00e1c42b8911ca07c0a0725bc230638dc17a208434a001a03c5c89903e050392bc8fe03c328740e6002419d21e007c0a07273ee0c078941c607c0a072774f0c079d437c07c0a0726364e0079cf38e72ce61c539a758073cb02a00eda3ae310644c598d3596ac06b8d310644c598d358e5006981306614c518c31c6500521e72ce56d7db0b62e61cb80225a01896389710e2ad6306744e91d0c11716e940000c44ee1dc2382702e15bf38601cedddcbb831e010e90943a829de58150076d1d738d30260cc298a318638ca00a43ce59cadafb616c5cc3970044b40312c712e21c55ac60ce89d23a1822e2dd280001889dc3b84704e05c2b7e70c039dfbc278263c020f132262cc69abb696adca181306614c518c31c6500521e72ce56d7db0b62e61cb80225a01896389710e2ad6306744e91d0c11716e940000c44ee1dc2382702e15bf38601cefde13c131e01006bfc1c66f853bcb02a00c0f8140e56d1d718832262cc69acb56035c698832262cc69ac728034c098330a628c618e3280290f39672b6bed85b1,
  0x44ee1dc2382702e15bfb8601cefde13c131e010068f01c66f853b1a02a00c0f8140e5709d73ad74cec1d7bac762035c6b93722e41c7b92728035cf39d738e6dcd3997180291f39672b706dfdc0730e5c011c400ca31c4b887156f9d1ba2748e85d038b74a0000622770ee11c138170adfdc300e768edadc18f008eccb531b14ec680a803b84eb9d6ba6760ebdd63b101ae35c9b91720e3dc939401ae79ceb9c736e69ccb8c0148f9cb395b836fee039872e008e2006518e25c438ab7ce8dd13a4742e81c5ba500003113b87708e09c0b856fee18075c36f16f4c7804120898da8a76340540180f2f65f4bf82c406675d3d2303e050395b5b7403ccf19f3408000000b3468cdd53a97506c8d1002baec958036c338765b6b6e01ac89a734c338765a6b4f01ac81aab546a6d59a9351015761a4347aed722e3b23692008d3006456d89adb69348d15a2346686d099cb290000311732b67ccf59e33f676d000733a682dacd28043a4250ea1cf38e72ce61c539a7580731a02a00eebb25644c81aab546a6d59a9351015761a4347aed722e3b23692008d3006456d89adb69348d15a2346686d099cb290000311732c654cbd971a50083c4de99c3606aeebb6e69ec81aab546a6d59a9351015761a4347aed722e3b23692008d3006456d89adb69348d15a2346686d099cb290000311732c654cbd971a50080340f8140e575d92b006d8670ecb6d6dc03702b206aad51a9b566a4d44055d8690d1ebb5c8b8ec8da480234c0191732b,
  0x6f2c1cc49870052050c207410835089c642c0350c91a41284109a1442e034ef1c33ca790f19e03be02ad512e3d0f818bc6a2644c00104b00cf7c8610a212488821d039d6021a9c9390000061ff30883105a0a40c814055b641e838c017e2f8848b680d04001eda21840e82106a1138d6ac06a192348250821342885c069de386794f21e33c077c0521e25c7a1f03178d44c89800225a0189610c214426d63063a073ac04113927200000c43886d0d30343e8a2d322444488510000016e0de193826c5608f13c4047e09c80e08c0880185026c5608f13c3b07e0da00e8c8dde3184d00803c3706f26a0480407b0a85107a0f81f43f9d5c7c01e7c4bc1e63d47b0f725e294590b2a2fa3b4840780d0fc1e03c800022016419d21e007c0a072766240078941c607c0a0722d4898079d437c07c0a0726366d4079cf38e72ce61c539a7580731a02a00ee13ae75ae99d83af758ec406b8d726e45c838f724e5006b9e73ae71cdb9a732e300523e72ce56e0dbfb80e61cb80238801946389710e2adf3a3744e91d0ba0716e940000c44ee1dc2382702e15bfb8601cedddcbb831e010e90943a829d8d015007709d738d73ce75ce39b734e65c600a47ce59cadc1b7f701cc3970047100328c712e21c55be746e89d23a1740e2dd280001889dc3b84704e05c2b7f70c039dfbc278263c020f137a6b8d81abb84ec5ca39e73ae71cdb9a732e300523e72ce56e0dbfb80e61cb80238801946389710e2adf3a3744e91d0ba0716e940000c,
  0x18140e0bc478b4882680425c7a1f03178d44c8980020960183ac8143081d0420d4227190b00d43246904a104268510b80d3bc70cf29e43c6780ef80a90a6186437a6f2c1cc49870056a8ff98441882d0520640a028c11203786e8db9c032403507a0e3005f8be2122da0341000743c8710da1a60687d1445944888910a2000002cab14d27c4d8ac11e278808fc13901c1181100325c7a1f03178d44c898002096019ef90c21442642986190de9bcb0731261c011223fe6110620b4148190280a304480de1ba36e700c900d41e838c017e2f884ab680d04001ed621c43686981a1f7c8fc1122224428800000b2acf29ee9362b04789e2023f10dc0704604400c821d039d340e51c93900000605026c5608f13c3b07e0da00e2aa54ca804d0087f8a594928b2050c207410835089c642c036e89de386794f21e33c077c0548530c321bd37960e624c3802b547fcc220c41682903205014608901bc3746dce019201a83d071802fc5f10916d01a08003a1e43886d0d30343e8a2d922444488510000016e7ddad7326c5608f13c4047e09c80e08c0880192e3d0f818bc6a2644c00104b00cf7c8610a213214c30c86f4de58398930e008911ff30883105a0a40c814051822406f0dd1b738064806a0f41c600bf17c4255b40682000f6b10e21b434c0d0fbe4b648911122144000005b9f6035c89b15823c4f1011f886e03823022006410e81ceba6728e49c8000030281362b04789e1d83f06d0071d563cc642680490a6186437a,
  0x2406f0dd1b738064806a0f41c600bf17c4245b40682000e1b8378700ec7f4faa1d090124010120101a43b8ef1dc3b02d05b0041a835c810a046c8b1dd3b8760eb9b401c5548aa294628c0eac6401e54c8a2374723dd8f37701e54088a571309758cc6301e134022ef21842884d9ca8359edbd6bb3cdedbe002245501bed66acb592b1d620154fe25d61ac157d8e55e01b4fa27d5dab8e02add6d01a47c03d278fd5a2b4b5aad8e3807bca8714a2a2d44602ef407bdd87750ea13ccae4f8807c40ab509613c2d85d0dc0744524600ecec588b51708ec5d7c8fc1fdc008270500000b0a06c4aa9154528c5181d58c803ca991446e8e47bb1e6ee03de304d008410e81ce9a145a8ad14a2774ec000f394724e400001886103a0841a844e321601a8648d20942084d0a21701a778e19e53c878cf01df01576697c5ea4ac157cd71ae803e9c530a694d69b537b5c03e90539a994ea9dd73a7803ea5d3da9151ea4d46a94038f99f6006c3694d6fadd5c2ac55900577187d2daad556aa553aae02988312626c518ad5062c036a92faa9b53aa7d5161c034f78073e4c2985b0c3e0c269552ca5d4c69953300002def90c214426ce30da535beb5d70ab0df00112261edf6ab555aa954eab80a620c4989b1462ac718b00da7cbeaa6d4e70156eb680d23e01e93c5ea4aa8e9356cae803de5438a50a8e93301b5c03deec3ba86a8de65727c403e2052484b09e16c2e86e038f99230067c98530b6184762ebe47e0fee98c1382800005a15,
  0x17a208430911ca37c6c0d25bd2800780d1722644d09c1a6af23f80f0ca1d03980090a558649282544a5cfb8301e5349793326e805dabc301e4f8a094c28451dee13801e8109d13b0fe808fe13901c11811003b68fa5fd3f77ecfd5fc37ead403a00c027fefa1fec03b8803e05c0c814fae04c0d77603e0340780afaa02408b5a03cc8004258fb5f63eeb46c1a074127df0460840f0000320dc1a838f9a0f41db560360ac5582cf960c417832036114248430820fbe18460290f3e77e96bed85b17e6fc80112d00cff0a692f2664dd00bb578603c9f141298508a3bdc27003d0213a2761fd011fc272038230220068710da1a7bc87d144598b715e23453b6569807a24444885100000166186437a6f2c1cc49870056ce1fc3e88309a21c4288803626c7d89d14a2847a8a203624c4c89111e3dbe389402ad543085f69ed45a98590a00112700c49237c6c8d719e36c3d8dc03a39c768e10e634479b4803e3ac788e50f2335a08d203e3a4778e30ea32da1b4403c928043f30aa14c2b256c12194368630d61a433000032da41b835071f341e83b6ac06c158ab059f2c1882f06406c228490861041f7c708c0521e7cf0bed7da8b530b1f900225a018963ed7d8fbad6306865049f7c1182103c0000c248cd99a3be666ef1bf3c001d006013307e2ff601da401f02e3c3307e3026d03bb01f01a03b307e3012d0da201e4940221c43686981948016558649282544a5cfb8301ec21ff1f708c088019ff30883105a0a40c81405182,
  0x9e8710ae230638dc]

def c0_0 : List (List (ℕ × ℕ) × ℕ) := [
  ([(1, 0)], 0x38e8), ([(5, 0)], 0x38e8), ([(8, 0)], 0x38e8), ([(1, 2)], 0x38e8), ([(1, 5), (15, 3)], 0x1a21a97),
  ([(1, 5), (3, 0)], 0x1c2e8), ([(1, 4), (15, 3)], 0x1a21a87), ([(1, 4), (15, 2)], 0x1a22a87),
  ([(1, 1), (5, 6)], 0x3450e8), ([(5, 4), (9, 5)], 0x144b44369), ([(1, 3), (12, 5)], 0xca650e8),
  ([(1, 3), (15, 3)], 0x1a20a78), ([(1, 4), (15, 4)], 0x1a20a87), ([(1, 4), (14, 4)], 0x1a22ae8),
  ([(1, 4), (14, 3)], 0x1a22277), ([(1, 5), (15, 4)], 0x1a21a97), ([(7, 0), (8, 4)], 0x1c1e8),
  ([(1, 4), (14, 1)], 0x9b25076), ([(3, 0), (8, 4)], 0x1c1e8), ([(8, 3), (9, 0)], 0x1c1e8),
  ([(8, 3), (9, 1)], 0x2693441a8), ([(8, 3), (9, 2)], 0x1a231a8), ([(5, 4), (9, 2)], 0x1a22369),
  ([(8, 3), (9, 3)], 0x1a231a8), ([(5, 4), (9, 4)], 0x1a22369), ([(8, 3), (9, 5)], 0x2693441a8),
  ([(8, 3), (9, 4)], 0x1a231a8), ([(8, 1), (9, 0)], 0x1c197), ([(1, 5), (11, 1)], 0x5a2d0e8),
  ([(5, 2), (9, 5)], 0x144b4437a), ([(5, 2), (9, 1)], 0x144b4437a), ([(1, 5), (7, 0)], 0x1c2e8),
  ([(5, 1), (9, 5)], 0x128b28389), ([(8, 4), (9, 5)], 0x269344199), ([(5, 2), (9, 4)], 0x1a2237a),
  ([(8, 4), (9, 4)], 0x1a23199), ([(5, 2), (9, 3)], 0x1a2237a), ([(5, 1), (9, 1)], 0x228b44389),
  ([(5, 1), (8, 4)], 0xd28e8), ([(5, 2), (9, 2)], 0x1a2237a)]
def c0_1 : List (List (ℕ × ℕ) × ℕ) := [
  ([(5, 4), (9, 3)], 0x1a22369), ([(8, 4), (9, 1)], 0x269344199), ([(1, 3), (8, 5)], 0xba08b),
  ([(5, 2), (9, 0)], 0x1c37a), ([(8, 4), (9, 0)], 0x1c199), ([(8, 1), (9, 3)], 0x1a23197),
  ([(8, 1), (9, 4)], 0x1a23197), ([(8, 1), (9, 5)], 0x269344197), ([(8, 1), (9, 1)], 0x269344197),
  ([(8, 1), (9, 2)], 0x1a23197), ([(5, 4), (9, 1)], 0x144b44369), ([(1, 3), (6, 0)], 0x1c2e8),
  ([(5, 3), (9, 1)], 0x144b4436a), ([(8, 4), (9, 3)], 0x1a23199), ([(3, 1), (8, 4)], 0x994c88a),
  ([(8, 4), (9, 2)], 0x1a23199), ([(2, 1), (8, 1)], 0x1db69688e8), ([(2, 0), (8, 1)], 0x1c1e8),
  ([(8, 5), (9, 5)], 0x24d264189), ([(5, 2), (6, 0)], 0x1c3e8), ([(8, 5), (9, 1)], 0x34d344189),
  ([(4, 0), (5, 2)], 0x1c3e8), ([(5, 4), (9, 0)], 0x1c3e8), ([(8, 5), (9, 0)], 0x1c189),
  ([(4, 5), (5, 2)], 0x8b458e8), ([(5, 5), (9, 5)], 0x144b44378), ([(5, 5), (9, 4)], 0x1a22378),
  ([(5, 5), (9, 3)], 0x1a22378), ([(0, 5), (5, 1)], 0xd2258e8), ([(1, 3), (4, 0)], 0x1c2e8),
  ([(5, 5), (9, 2)], 0x1a22378), ([(0, 5), (8, 5)], 0x344b451688e8), ([(5, 5), (9, 1)], 0x144b44378),
  ([(5, 5), (9, 0)], 0x1c378), ([(2, 1), (5, 5)], 0x1a258e8), ([(2, 0), (5, 5)], 0x1c3e8),
  ([(5, 3), (9, 4)], 0x1a2236a), ([(5, 3), (9, 3)], 0x1a2236a), ([(5, 3), (9, 2)], 0x1a2236a),
  ([(5, 3), (9, 0)], 0x1c3e8)]
def c0_2 : List (List (ℕ × ℕ) × ℕ) := [
  ([(8, 2), (9, 1)], 0x2693441a7), ([(8, 2), (9, 4)], 0x1a231a7), ([(8, 2), (9, 3)], 0x1a231a7),
  ([(8, 2), (9, 2)], 0x1a231a7), ([(8, 2), (9, 0)], 0x1c1e8), ([(0, 2), (8, 5)], 0x5b488e8),
  ([(5, 3), (9, 5)], 0x144b4436a), ([(1, 3), (15, 4)], 0x1a20a78), ([(8, 2), (9, 5)], 0x2693441a7),
  ([(2, 6), (5, 5)], 0x3443e8), ([(5, 4), (9, 6)], 0x344369), ([(5, 3), (9, 6)], 0x34436a),
  ([(1, 4), (14, 6)], 0x3442e8), ([(1, 1), (8, 6)], 0x2688e8), ([(8, 3), (9, 6)], 0x3441a8),
  ([(8, 2), (9, 6)], 0x3441a7), ([(2, 6), (8, 1)], 0x3441e8), ([(0, 6), (8, 5)], 0x3441e8),
  ([(1, 5), (15, 2)], 0x1a22a97), ([(0, 0), (8, 5)], 0x1c1e8), ([(0, 1), (8, 5)], 0x1c1e8),
  ([(5, 2), (8, 5)], 0x9a8e8), ([(2, 5), (8, 1)], 0xb688e8), ([(2, 5), (5, 5)], 0xdb6a658e8),
  ([(0, 1), (5, 1)], 0x1c3e8), ([(0, 0), (5, 1)], 0x1c3e8), ([(1, 3), (15, 5)], 0x1a22a78),
  ([(0, 6), (5, 1)], 0x3443e8), ([(1, 4), (15, 5)], 0x1a22a87), ([(1, 4), (14, 5)], 0x1a22a69),
  ([(0, 2), (5, 1)], 0x129964a658e8), ([(3, 2), (8, 4), (14, 3)], 0xd111978),
  ([(1, 3), (9, 5), (12, 1)], 0x1349a20a97), ([(1, 3), (9, 1), (12, 1)], 0x1349a20a97),
  ([(0, 4), (8, 5), (13, 2)], 0xd106969), ([(1, 3), (9, 0), (12, 2)], 0xe0ae8),
  ([(1, 3), (9, 1), (12, 2)], 0x1a69a20ae8), ([(1, 3), (9, 4), (12, 2)], 0xd10ca6a),
  ([(0, 4), (8, 5), (13, 1)], 0x2db6d43197), ([(1, 3), (9, 0), (12, 4)], 0xe0ae8)]
def c0_3 : List (List (ℕ × ℕ) × ℕ) := [
  ([(1, 3), (9, 2), (12, 4)], 0xd118a99), ([(1, 3), (4, 2), (15, 6)], 0x1a21268),
  ([(1, 3), (6, 4), (13, 3)], 0xd105a6a), ([(1, 3), (6, 5), (13, 3)], 0xd105a69),
  ([(0, 4), (8, 5), (13, 6)], 0x1a22969), ([(1, 3), (9, 3), (12, 2)], 0xd118ae8),
  ([(1, 3), (9, 3), (12, 4)], 0xd118a99), ([(1, 3), (9, 3), (12, 3)], 0xd118ae8),
  ([(1, 5), (3, 5), (15, 0)], 0x5b44b48b68969078), ([(0, 4), (8, 5), (15, 6)], 0x1a22197),
  ([(1, 3), (4, 2), (15, 1)], 0x149cdc4a939b890e8), ([(1, 3), (4, 3), (15, 6)], 0x1a21277),
  ([(1, 5), (3, 4), (15, 6)], 0x1a212a6), ([(1, 5), (3, 4), (7, 3)], 0x1a22299),
  ([(1, 3), (3, 0), (12, 1)], 0xe0ae8), ([(1, 3), (3, 1), (12, 1)], 0x9929b293253650e8),
  ([(4, 1), (5, 2), (15, 3)], 0xd108b97), ([(0, 3), (8, 5), (15, 5)], 0xd11296a),
  ([(0, 3), (8, 5), (15, 4)], 0xd11a199), ([(1, 3), (9, 2), (12, 1)], 0xd118a97),
  ([(0, 3), (8, 5), (15, 3)], 0xd10a199), ([(1, 3), (4, 1), (15, 1)], 0xc94d949929b290e8),
  ([(1, 3), (4, 1), (15, 6)], 0x1a21269), ([(1, 3), (9, 4), (12, 1)], 0xd118a97),
  ([(0, 1), (1, 3), (12, 0)], 0xe0ae8), ([(0, 2), (1, 3), (12, 0)], 0x5630c31965086),
  ([(1, 3), (9, 3), (12, 1)], 0xd118a97), ([(1, 3), (9, 3), (15, 1)], 0xd116a78),
  ([(1, 3), (4, 3), (15, 1)], 0x653282e8), ([(1, 5), (3, 3), (7, 3)], 0x1a22299),
  ([(1, 3), (7, 0), (12, 1)], 0xe0ae8), ([(1, 5), (3, 2), (11, 5)], 0x4b82e8),
  ([(1, 3), (9, 6), (12, 4)], 0x1a20a99), ([(1, 3), (6, 2), (13, 3)], 0xd109a89),
  ([(1, 3), (2, 6), (6, 1)], 0x1a21ae8), ([(1, 3), (9, 2), (15, 0)], 0xd115a78),
  ([(1, 3), (9, 0), (15, 0)], 0xe0a78), ([(1, 5), (7, 2), (13, 6)], 0x1a20aa8),
  ([(1, 3), (9, 3), (15, 0)], 0xd114a78), ([(1, 3), (2, 1), (6, 1)], 0x3b6a28b2d0e8)]
def c0_4 : List (List (ℕ × ℕ) × ℕ) := [
  ([(1, 3), (9, 1), (15, 0)], 0x296cb44278), ([(1, 3), (2, 0), (6, 1)], 0xe1ae8),
  ([(0, 0), (1, 3), (12, 0)], 0xe0ae8), ([(0, 6), (1, 3), (12, 0)], 0x1a20ae8),
  ([(1, 3), (9, 4), (15, 0)], 0xd115a78), ([(1, 3), (4, 4), (14, 6)], 0x1a212e8),
  ([(1, 3), (9, 4), (15, 1)], 0xd115a78), ([(1, 3), (4, 4), (14, 0)], 0x2b8e38e3882e8),
  ([(1, 3), (4, 4), (14, 1)], 0x136c92909a), ([(0, 3), (8, 5), (15, 6)], 0x1a23187),
  ([(0, 4), (1, 3), (12, 0)], 0x2da44289), ([(1, 3), (4, 4), (14, 2)], 0x4d928299),
  ([(1, 3), (6, 5), (13, 6)], 0x1a21a69), ([(0, 4), (8, 5), (13, 3)], 0xd106969),
  ([(1, 3), (4, 4), (15, 2)], 0xd115287), ([(1, 3), (7, 4), (12, 1)], 0x68b442a8),
  ([(1, 3), (4, 4), (12, 1)], 0x6b02e8), ([(1, 3), (4, 4), (14, 3)], 0xd11927a),
  ([(1, 3), (9, 5), (15, 0)], 0xb6b44278), ([(1, 3), (9, 5), (15, 1)], 0x2965944278),
  ([(1, 3), (4, 4), (14, 4)], 0xd1112e8), ([(1, 3), (2, 5), (6, 1)], 0x6db532d0e8),
  ([(1, 3), (6, 3), (10, 6)], 0x1a21ae8), ([(0, 4), (8, 5), (13, 5)], 0x2db6d43197),
  ([(2, 5), (7, 5), (8, 4)], 0x1b6a253688e8), ([(3, 5), (8, 4), (15, 5)], 0xd111978),
  ([(0, 5), (1, 3), (12, 0)], 0x1b29325069), ([(1, 3), (6, 4), (13, 0)], 0x45a2c2e8),
  ([(1, 3), (9, 6), (12, 2)], 0x1a20ae8), ([(1, 3), (9, 2), (12, 2)], 0xd118a89),
  ([(0, 3), (8, 5), (9, 2)], 0xd118999), ([(1, 3), (9, 5), (12, 2)], 0x1269320ae8),
  ([(1, 3), (9, 6), (12, 3)], 0x1a20ae8), ([(1, 3), (9, 0), (12, 3)], 0xe0ae8),
  ([(0, 4), (8, 5), (15, 2)], 0xd113169), ([(0, 3), (8, 5), (15, 2)], 0xd11a199),
  ([(1, 3), (9, 1), (12, 3)], 0x1a69a20ae8), ([(1, 3), (9, 2), (12, 3)], 0xd118a89),
  ([(1, 3), (6, 2), (11, 1)], 0x5165a68a2cb4d0e8), ([(1, 3), (6, 3), (10, 0)], 0x312d0e8)]
def c0_5 : List (List (ℕ × ℕ) × ℕ) := [
  ([(0, 4), (8, 5), (15, 3)], 0xd10a98a), ([(1, 3), (3, 1), (6, 2)], 0x8b6896916d12d0e8),
  ([(1, 3), (3, 0), (6, 2)], 0xe1ae8), ([(1, 3), (9, 4), (12, 3)], 0xd108a87),
  ([(0, 4), (8, 5), (13, 4)], 0xd10a18a), ([(1, 3), (9, 5), (12, 3)], 0x1269320ae8),
  ([(1, 3), (4, 1), (15, 2)], 0xd115269), ([(0, 4), (8, 5), (15, 4)], 0xd107169),
  ([(1, 3), (6, 2), (7, 0)], 0xe1ae8), ([(1, 3), (13, 1), (15, 2)], 0x688aca78),
  ([(1, 3), (6, 3), (10, 3)], 0xd111ae8), ([(1, 5), (3, 4), (15, 5)], 0xd1152a6),
  ([(1, 3), (9, 4), (12, 4)], 0xd118a99), ([(0, 4), (8, 5), (15, 5)], 0xd116197),
  ([(1, 3), (6, 4), (13, 6)], 0x1a21a6a), ([(1, 3), (13, 2), (15, 2)], 0xd10da78),
  ([(1, 5), (3, 4), (7, 4)], 0x1a22289), ([(1, 3), (9, 0), (15, 1)], 0xe0a78),
  ([(1, 5), (3, 2), (15, 5)], 0xd115287), ([(1, 3), (9, 2), (15, 1)], 0xd116a78),
  ([(2, 2), (5, 5), (9, 6)], 0x1a21b69), ([(1, 3), (6, 3), (10, 4)], 0xd111ae8),
  ([(2, 3), (5, 5), (9, 6)], 0x1a20ba8), ([(2, 4), (5, 5), (9, 6)], 0x1a20b99),
  ([(1, 5), (3, 5), (15, 5)], 0xd1152a7), ([(1, 5), (13, 5), (15, 5)], 0x688aca97),
  ([(1, 3), (13, 3), (15, 2)], 0xd104a78), ([(1, 3), (9, 5), (12, 4)], 0x1349a20a99),
  ([(0, 4), (5, 1), (15, 5)], 0xd11aba8), ([(1, 3), (6, 3), (10, 5)], 0xd115a6a),
  ([(1, 3), (13, 4), (15, 2)], 0xd104a78), ([(4, 2), (5, 2), (15, 2)], 0xd118ba7),
  ([(0, 4), (5, 1), (15, 4)], 0xd106387), ([(1, 3), (4, 2), (15, 2)], 0xd115268),
  ([(0, 4), (5, 1), (15, 3)], 0xd10aba8), ([(1, 3), (5, 2), (10, 0)], 0x6930e8),
  ([(1, 3), (5, 2), (10, 1)], 0x4d34d34d3087), ([(1, 3), (5, 2), (13, 1)], 0x5b6da8678),
  ([(0, 4), (5, 1), (15, 2)], 0xd116387), ([(1, 3), (4, 3), (15, 2)], 0xd115277)]
def c0_6 : List (List (ℕ × ℕ) × ℕ) := [
  ([(1, 3), (5, 2), (13, 2)], 0x1a20e7a), ([(1, 3), (5, 2), (10, 2)], 0x1a22e97),
  ([(1, 3), (6, 2), (13, 4)], 0xd109a89), ([(1, 3), (5, 2), (13, 3)], 0x1a20e78),
  ([(0, 6), (5, 2), (12, 0)], 0x1a21be8), ([(1, 3), (5, 2), (10, 3)], 0x1a22ee8),
  ([(1, 3), (5, 2), (13, 4)], 0x1a20e78), ([(0, 4), (8, 5), (9, 3)], 0xd115197),
  ([(1, 3), (5, 2), (10, 4)], 0x1a226e8), ([(5, 2), (9, 6), (12, 2)], 0x1a21be8),
  ([(5, 2), (9, 6), (12, 3)], 0x1a21be8), ([(1, 3), (6, 3), (10, 2)], 0xd111a69),
  ([(5, 2), (9, 6), (12, 4)], 0x1a21b6a), ([(0, 4), (8, 5), (9, 2)], 0xd11898a),
  ([(1, 3), (6, 4), (13, 4)], 0xd105a6a), ([(1, 3), (13, 5), (15, 2)], 0x688a5a78),
  ([(1, 3), (6, 3), (10, 1)], 0x11a8d46a351a8d0e8), ([(4, 1), (5, 2), (15, 5)], 0xd118b97),
  ([(1, 3), (6, 4), (13, 5)], 0x2492461a6a), ([(1, 3), (4, 2), (15, 0)], 0x149cda290e8),
  ([(4, 2), (5, 2), (15, 5)], 0x688c4ba8), ([(4, 3), (5, 2), (15, 5)], 0xd118ba8),
  ([(4, 4), (5, 2), (14, 5)], 0xd118b97), ([(1, 1), (2, 0), (5, 2)], 0x1c699),
  ([(1, 3), (6, 4), (13, 1)], 0x2492461a6a), ([(1, 1), (2, 1), (5, 2)], 0xedb62710a7),
  ([(5, 2), (6, 4), (13, 5)], 0x2db6d41387), ([(4, 4), (5, 2), (14, 6)], 0x1a20be8),
  ([(0, 4), (8, 5), (9, 4)], 0xd115197), ([(5, 2), (11, 1), (12, 1)], 0x494936c92926d8e8),
  ([(5, 2), (8, 4), (14, 4)], 0x1a225e8), ([(5, 2), (7, 0), (12, 1)], 0xe1be8),
  ([(7, 2), (8, 4), (13, 5)], 0x2db6d41187), ([(1, 3), (5, 4), (13, 6)], 0x344669),
  ([(5, 2), (7, 4), (12, 1)], 0x45a2c3e8), ([(3, 0), (5, 2), (12, 1)], 0xe1be8),
  ([(4, 5), (7, 4), (8, 4)], 0x9a6594534cb288e8), ([(4, 0), (7, 4), (8, 4)], 0xe11e8),
  ([(1, 3), (4, 2), (6, 2)], 0x1a23289), ([(6, 0), (7, 4), (8, 4)], 0xe11e8)]
def c0_7 : List (List (ℕ × ℕ) × ℕ) := [
  ([(3, 5), (8, 4), (15, 4)], 0xd105978), ([(3, 5), (8, 4), (15, 2)], 0xd111978),
  ([(3, 5), (8, 4), (15, 3)], 0xd105978), ([(7, 4), (8, 4), (12, 1)], 0x2d168197),
  ([(8, 4), (11, 5), (12, 5)], 0xdb49125b692248e8), ([(6, 0), (8, 4), (11, 5)], 0xe09e8),
  ([(2, 6), (5, 2), (6, 1)], 0x1a213e8), ([(3, 4), (8, 4), (15, 5)], 0xd111969), ([(2, 0), (5, 2), (6, 1)], 0xe1397),
  ([(1, 3), (6, 4), (13, 2)], 0xd105a6a), ([(2, 1), (5, 2), (6, 1)], 0xb6a6d129b41378),
  ([(3, 4), (8, 4), (15, 4)], 0xd1159e8), ([(1, 3), (6, 2), (12, 0)], 0x478d51e350e8),
  ([(5, 2), (8, 1), (9, 6)], 0x34457a), ([(5, 2), (8, 4), (14, 6)], 0x3445e8),
  ([(3, 4), (8, 4), (15, 3)], 0xd1159e8), ([(3, 3), (8, 4), (15, 0)], 0x45a2c1e8),
  ([(3, 2), (8, 4), (14, 0)], 0x6912c1e8), ([(3, 2), (8, 4), (14, 5)], 0xd11199a),
  ([(3, 2), (8, 4), (14, 4)], 0xd1119e8), ([(5, 2), (8, 4), (14, 3)], 0x1a2357b),
  ([(1, 6), (5, 6), (8, 6)], 0x688e8), ([(3, 3), (8, 4), (15, 6)], 0x1a2196a),
  ([(1, 3), (9, 1), (15, 1)], 0xb6b44278), ([(1, 3), (6, 5), (13, 4)], 0xd105a69),
  ([(3, 3), (8, 4), (15, 5)], 0xd11196a), ([(3, 3), (8, 4), (15, 3)], 0xd10596a),
  ([(1, 5), (7, 1), (13, 3)], 0xd108aa7), ([(0, 4), (5, 1), (15, 6)], 0x1a22387),
  ([(5, 2), (8, 4), (15, 2)], 0x1a23599), ([(0, 4), (5, 1), (13, 6)], 0x1a22b7a),
  ([(3, 3), (8, 4), (15, 2)], 0xd11196a), ([(7, 4), (8, 4), (11, 0)], 0x655c395708a7),
  ([(5, 2), (8, 4), (15, 3)], 0x1a21599), ([(0, 3), (5, 1), (15, 5)], 0xd11a3a7),
  ([(5, 2), (8, 4), (15, 4)], 0x1a21d99), ([(3, 3), (8, 4), (15, 4)], 0xd10596a),
  ([(3, 4), (8, 4), (15, 6)], 0x1a21969), ([(1, 5), (9, 2), (11, 4)], 0xd111a69),
  ([(1, 5), (9, 1), (11, 4)], 0x1145a21ae8)]
def c0_8 : List (List (ℕ × ℕ) × ℕ) := [
  ([(4, 1), (5, 2), (15, 6)], 0x1a20b97), ([(1, 5), (9, 4), (11, 4)], 0xd111a89),
  ([(1, 5), (9, 3), (11, 4)], 0xd111ae8), ([(4, 2), (5, 2), (15, 6)], 0x1a20ba7),
  ([(1, 5), (9, 2), (11, 3)], 0xd111ae8), ([(4, 3), (5, 2), (15, 6)], 0x1a20ba8),
  ([(3, 5), (8, 4), (15, 6)], 0x1a21978), ([(1, 5), (9, 1), (11, 3)], 0x1145a21ae8),
  ([(5, 2), (8, 4), (14, 5)], 0x1a23597), ([(1, 5), (9, 4), (11, 3)], 0xd111a6a),
  ([(1, 5), (9, 3), (11, 3)], 0xd111ae8), ([(1, 5), (9, 2), (11, 2)], 0xd111a7a),
  ([(1, 5), (9, 1), (11, 2)], 0xa25a21a7a), ([(1, 5), (9, 3), (11, 2)], 0xd111a7a),
  ([(1, 5), (9, 2), (11, 5)], 0xd111a78), ([(1, 5), (9, 1), (11, 5)], 0xa25a21a78),
  ([(1, 5), (9, 4), (11, 5)], 0xd111a78), ([(1, 5), (9, 3), (11, 5)], 0xd111a78),
  ([(1, 3), (9, 1), (12, 4)], 0x1349a20a48a9a), ([(1, 3), (9, 0), (12, 1)], 0xe0a97),
  ([(0, 3), (5, 1), (15, 4)], 0xd106b8a), ([(0, 3), (5, 1), (15, 3)], 0xd106b8a),
  ([(1, 3), (4, 4), (14, 5)], 0xd119296), ([(1, 3), (6, 5), (13, 5)], 0x2492461a69),
  ([(1, 3), (6, 5), (13, 2)], 0xd105a69), ([(0, 3), (8, 5), (9, 3)], 0xd118999),
  ([(1, 5), (3, 4), (15, 1)], 0x15b84a690e8), ([(1, 5), (7, 1), (13, 6)], 0x1a20aa7),
  ([(1, 5), (7, 2), (13, 3)], 0xd108aa8), ([(7, 1), (8, 4), (13, 0)], 0x1969a2885a),
  ([(1, 3), (6, 5), (13, 1)], 0x2492461a69), ([(1, 3), (6, 5), (9, 0)], 0xe1ae8),
  ([(1, 5), (7, 2), (13, 1)], 0x36db620aa8), ([(1, 5), (7, 1), (13, 1)], 0x36db620aa7),
  ([(1, 5), (7, 1), (13, 4)], 0xd108aa7), ([(1, 5), (7, 2), (13, 4)], 0xd108aa8),
  ([(1, 5), (7, 1), (13, 5)], 0x36db620aa7), ([(0, 4), (5, 1), (9, 4)], 0xd111b7a),
  ([(1, 5), (7, 2), (13, 5)], 0x36db620aa8), ([(0, 4), (5, 1), (9, 0)], 0xe1b7a)]
def c0_9 : List (List (ℕ × ℕ) × ℕ) := [
  ([(0, 3), (5, 1), (13, 5)], 0x2db6d42378), ([(0, 4), (5, 1), (9, 2)], 0xd118ba8),
  ([(0, 4), (5, 1), (9, 3)], 0xd118ba8), ([(1, 5), (9, 6), (11, 4)], 0x1a21ae8),
  ([(7, 1), (8, 4), (13, 2)], 0xd105178), ([(1, 5), (9, 6), (11, 3)], 0x1a21ae8),
  ([(7, 1), (8, 4), (13, 3)], 0xd105178), ([(1, 5), (9, 6), (11, 2)], 0x1a21a7a),
  ([(7, 1), (8, 4), (13, 4)], 0xd105178), ([(1, 5), (8, 4), (10, 6)], 0x3444e8),
  ([(7, 2), (8, 4), (13, 6)], 0x1a21187), ([(1, 5), (8, 4), (10, 5)], 0x1a2248a),
  ([(7, 3), (8, 4), (10, 5)], 0xd115178), ([(1, 5), (8, 4), (10, 4)], 0x1a224e8),
  ([(2, 6), (7, 5), (8, 4)], 0x1a211e8), ([(2, 0), (7, 5), (8, 4)], 0xe11e8),
  ([(1, 5), (8, 4), (13, 5)], 0x5b6da8497), ([(2, 1), (7, 5), (8, 4)], 0x34ca651688e8),
  ([(1, 5), (8, 4), (10, 3)], 0x1a224e8), ([(1, 5), (8, 4), (13, 3)], 0x1a20c97),
  ([(1, 5), (8, 4), (10, 2)], 0x1a22ca8), ([(1, 5), (8, 4), (13, 2)], 0x1a21c97),
  ([(1, 5), (8, 4), (10, 1)], 0x4b60e8), ([(1, 5), (4, 0), (11, 5)], 0xe1a99), ([(4, 0), (8, 4), (11, 5)], 0xe09e8),
  ([(1, 5), (8, 4), (13, 4)], 0x1a21c99), ([(7, 2), (8, 4), (13, 0)], 0x6532816b),
  ([(1, 1), (2, 6), (5, 2)], 0x3446e8), ([(1, 5), (8, 4), (10, 0)], 0x6d75d6cd60e8),
  ([(1, 5), (9, 4), (15, 1)], 0xd116a97), ([(1, 3), (5, 2), (10, 5)], 0x1a23687),
  ([(1, 3), (8, 4), (9, 6)], 0x344499), ([(1, 5), (9, 3), (15, 0)], 0xd114a97),
  ([(1, 5), (9, 4), (15, 0)], 0xd116a97), ([(1, 5), (9, 2), (15, 0)], 0xd114a97),
  ([(1, 3), (4, 3), (6, 2)], 0x1a23289), ([(1, 5), (7, 4), (13, 3)], 0xd108a89),
  ([(0, 5), (1, 5), (11, 0)], 0xcd34d50b2d0e8), ([(0, 3), (1, 5), (11, 0)], 0x6912c2e8),
  ([(0, 2), (1, 5), (11, 0)], 0x5168b2d169a2d0e8)]
def c0_10 : List (List (ℕ × ℕ) × ℕ) := [
  ([(0, 1), (1, 5), (11, 0)], 0xe1ae8), ([(1, 5), (7, 2), (13, 0)], 0x4ca642e8), ([(1, 5), (2, 0), (7, 5)], 0xe0ae8),
  ([(1, 5), (2, 6), (7, 5)], 0x1a20ae8), ([(1, 5), (7, 4), (12, 1)], 0x68b442e8),
  ([(1, 5), (4, 0), (7, 4)], 0xe0ae8), ([(1, 5), (6, 0), (7, 4)], 0xe0ae8), ([(1, 5), (7, 3), (10, 5)], 0xd114a78),
  ([(1, 5), (7, 3), (10, 4)], 0xd110ae8), ([(1, 5), (7, 3), (10, 3)], 0xd110ae8),
  ([(1, 5), (7, 3), (10, 2)], 0xd110a87), ([(1, 5), (13, 1), (15, 5)], 0x688aca97),
  ([(1, 5), (8, 4), (13, 1)], 0x6db6c4499), ([(1, 5), (5, 2), (9, 6)], 0x34467a),
  ([(1, 5), (13, 3), (15, 5)], 0xd104a97), ([(1, 5), (7, 3), (10, 1)], 0x23650e8),
  ([(1, 5), (13, 2), (15, 5)], 0xd10ca97), ([(4, 4), (5, 2), (12, 1)], 0x4d4369),
  ([(1, 5), (2, 1), (7, 5)], 0xedb51650e8), ([(1, 5), (9, 0), (15, 0)], 0xe0a97),
  ([(4, 4), (5, 2), (14, 0)], 0x338e38e384359), ([(1, 5), (3, 3), (15, 0)], 0x2d1682e8),
  ([(1, 5), (9, 3), (15, 1)], 0xd114a97), ([(7, 2), (8, 4), (13, 2)], 0xd105187),
  ([(1, 5), (9, 2), (15, 1)], 0xd115a97), ([(1, 5), (9, 0), (15, 1)], 0xe0a97),
  ([(7, 2), (8, 4), (13, 3)], 0xd105187), ([(1, 5), (9, 1), (15, 0)], 0x296cb44297),
  ([(7, 2), (8, 4), (13, 4)], 0xd105187), ([(1, 5), (13, 4), (15, 5)], 0xd104a97),
  ([(1, 5), (3, 3), (15, 5)], 0xd115296), ([(1, 5), (9, 1), (15, 1)], 0xb6b44297),
  ([(7, 2), (8, 4), (13, 1)], 0x2db6d41187), ([(4, 4), (5, 2), (6, 2)], 0x5d03e8),
  ([(1, 5), (9, 0), (11, 5)], 0xe1a78), ([(5, 2), (6, 3), (10, 5)], 0xd119387), ([(1, 5), (6, 0), (11, 5)], 0xe1ae8),
  ([(1, 5), (3, 2), (14, 2)], 0x2b8e38e3882e8), ([(5, 2), (6, 5), (13, 1)], 0x2db6d41397),
  ([(1, 5), (3, 2), (14, 5)], 0xd119296)]
def c0_11 : List (List (ℕ × ℕ) × ℕ) := [
  ([(0, 0), (5, 2), (12, 0)], 0xe1be8), ([(0, 1), (5, 2), (12, 0)], 0xe1be8),
  ([(0, 2), (5, 2), (12, 0)], 0x2b2c6129b2d8e8), ([(1, 5), (3, 2), (14, 4)], 0xd1112e8),
  ([(1, 5), (3, 2), (14, 3)], 0xd1152a7), ([(1, 5), (3, 2), (14, 1)], 0x136c9290e8),
  ([(0, 4), (5, 2), (12, 0)], 0x6912c3e8), ([(1, 5), (3, 2), (14, 6)], 0x1a212e8),
  ([(0, 5), (5, 2), (12, 0)], 0x1a4892d8e8), ([(1, 5), (7, 2), (13, 2)], 0xd108aa8),
  ([(1, 5), (3, 5), (15, 6)], 0x1a212a7), ([(1, 5), (3, 5), (9, 0)], 0xe12e8),
  ([(1, 5), (3, 3), (15, 6)], 0x1a21296), ([(4, 3), (5, 2), (15, 1)], 0x4ca643e8),
  ([(1, 5), (3, 2), (14, 0)], 0x4d9282e8), ([(4, 4), (5, 2), (14, 1)], 0x9168b68b44b458e8),
  ([(4, 4), (5, 2), (14, 2)], 0x2da443e8), ([(1, 5), (7, 4), (13, 2)], 0xd108a89),
  ([(1, 5), (7, 1), (13, 2)], 0xd108aa7), ([(1, 5), (7, 1), (9, 0)], 0xe0ae8),
  ([(4, 4), (5, 2), (14, 3)], 0xd114ba8), ([(4, 4), (5, 2), (14, 4)], 0xd110be8),
  ([(5, 2), (6, 3), (10, 6)], 0x1a213e8), ([(5, 2), (6, 3), (10, 0)], 0x31298e8),
  ([(5, 2), (6, 3), (10, 1)], 0x11389c4e2713898e8), ([(1, 5), (7, 3), (10, 6)], 0x1a20ae8),
  ([(1, 5), (7, 3), (10, 0)], 0x193a9d4eb313a50e8), ([(5, 2), (6, 3), (10, 2)], 0xd11938a),
  ([(5, 2), (6, 3), (10, 3)], 0xd1113e8), ([(5, 2), (6, 3), (10, 4)], 0xd1113e8),
  ([(0, 3), (5, 1), (13, 4)], 0xd10aba7), ([(1, 5), (9, 0), (11, 4)], 0xe1ae8),
  ([(2, 5), (5, 2), (6, 1)], 0x145a2d3298e8), ([(1, 5), (9, 0), (11, 2)], 0xe1ae8),
  ([(0, 3), (5, 1), (13, 3)], 0xd10aba7), ([(1, 5), (9, 0), (11, 3)], 0xe1ae8),
  ([(0, 3), (5, 1), (13, 2)], 0xd106378), ([(1, 5), (9, 4), (11, 2)], 0xd111a7a),
  ([(0, 3), (5, 1), (13, 1)], 0x2db6d42378), ([(5, 2), (6, 2), (7, 0)], 0xe13e8)]
def c0_12 : List (List (ℕ × ℕ) × ℕ) := [
  ([(5, 2), (6, 2), (11, 1)], 0x532994ca653298e8), ([(0, 3), (5, 1), (13, 6)], 0x1a2338a),
  ([(5, 2), (6, 2), (11, 5)], 0x653283e8), ([(3, 1), (5, 2), (6, 2)], 0x8a2cb4d1459698e8),
  ([(1, 3), (5, 2), (10, 6)], 0x3446e8), ([(2, 3), (8, 1), (9, 6)], 0x1a209a6), ([(3, 0), (5, 2), (6, 2)], 0xe1399),
  ([(3, 2), (7, 4), (8, 4)], 0x5981e8), ([(5, 2), (8, 4), (14, 1)], 0x28e3c71aa8b6),
  ([(7, 4), (8, 4), (12, 5)], 0xd168b45a2d16888b), ([(1, 4), (8, 4), (15, 6)], 0x344499),
  ([(1, 4), (5, 2), (15, 6)], 0x34467a), ([(3, 2), (8, 4), (14, 1)], 0x8a69929a6594c85b),
  ([(2, 4), (8, 1), (9, 6)], 0x1a209a7), ([(5, 2), (8, 4), (15, 5)], 0x1a2257a),
  ([(7, 3), (8, 4), (10, 6)], 0x1a211e8), ([(0, 0), (1, 5), (11, 0)], 0xe1ae8),
  ([(3, 4), (8, 4), (15, 2)], 0xd111969), ([(3, 2), (8, 4), (14, 2)], 0x238e38e38c1e8),
  ([(0, 6), (1, 5), (11, 0)], 0x1a21ae8), ([(3, 2), (8, 4), (14, 6)], 0x1a219e8),
  ([(7, 3), (8, 4), (10, 0)], 0x19aad56a971aa88e8), ([(7, 3), (8, 4), (10, 1)], 0x23688e8),
  ([(5, 2), (6, 5), (13, 5)], 0x2db6d41397), ([(5, 2), (6, 5), (13, 4)], 0xd105397),
  ([(5, 2), (6, 4), (13, 4)], 0xd105387), ([(7, 3), (8, 4), (10, 2)], 0xd11917a),
  ([(7, 3), (8, 4), (10, 3)], 0xd1111e8), ([(7, 3), (8, 4), (10, 4)], 0xd1111e8),
  ([(5, 2), (6, 5), (13, 3)], 0xd105397), ([(7, 1), (8, 4), (13, 5)], 0x2db6d41178),
  ([(7, 1), (8, 4), (13, 6)], 0x1a21178), ([(5, 2), (6, 4), (13, 3)], 0xd105387),
  ([(5, 2), (6, 5), (13, 2)], 0xd105397), ([(7, 1), (8, 4), (13, 1)], 0x2db6d41178),
  ([(5, 2), (6, 4), (13, 2)], 0xd105387), ([(5, 2), (6, 4), (13, 1)], 0x2db6d41387),
  ([(5, 2), (6, 2), (12, 0)], 0x454e7153986a), ([(5, 2), (6, 5), (13, 0)], 0xb28a698e8),
  ([(5, 2), (6, 4), (13, 0)], 0x2d1683e8)]
def c0_13 : List (List (ℕ × ℕ) × ℕ) := [
  ([(5, 2), (6, 5), (13, 6)], 0x1a21397), ([(5, 2), (6, 4), (13, 6)], 0x1a21387),
  ([(8, 4), (9, 6), (11, 2)], 0x1a209a8), ([(8, 4), (9, 6), (11, 3)], 0x1a209e8),
  ([(8, 4), (9, 6), (11, 4)], 0x1a209e8), ([(2, 2), (8, 1), (9, 6)], 0x1a20996),
  ([(6, 2), (8, 4), (11, 5)], 0x4ca64169), ([(0, 6), (8, 4), (11, 0)], 0x1a209e8),
  ([(0, 0), (8, 4), (11, 0)], 0xe09e8), ([(0, 1), (8, 4), (11, 0)], 0xe09e8),
  ([(0, 2), (8, 4), (11, 0)], 0xb6d2448e8), ([(1, 5), (9, 5), (11, 5)], 0xa25a21a78),
  ([(0, 3), (8, 4), (11, 0)], 0x2da441e8), ([(1, 5), (9, 5), (15, 0)], 0xb6b44297),
  ([(1, 5), (3, 4), (15, 0)], 0x15b84e4ab709c909a), ([(1, 5), (4, 5), (11, 5)], 0x8b6896916d12d069),
  ([(0, 5), (8, 4), (11, 0)], 0xd435451b448e8), ([(4, 3), (5, 2), (15, 4)], 0xd108ba8),
  ([(1, 3), (5, 2), (13, 5)], 0x5b6da8678), ([(1, 5), (7, 4), (12, 5)], 0xd32ca29a6594506b),
  ([(1, 5), (9, 5), (15, 1)], 0x296cb44297), ([(1, 5), (9, 5), (11, 2)], 0xa25a21a49a7b),
  ([(1, 5), (4, 5), (7, 4)], 0x9929b29325365096), ([(0, 3), (5, 1), (15, 2)], 0xd11a3a7),
  ([(4, 3), (5, 2), (15, 2)], 0xd118ba8), ([(4, 3), (5, 2), (15, 3)], 0xd108ba8),
  ([(1, 4), (9, 2), (14, 0)], 0xd11aa89), ([(1, 5), (2, 5), (7, 5)], 0x145165965068),
  ([(1, 5), (9, 5), (11, 3)], 0x945941ae8), ([(1, 5), (9, 5), (11, 4)], 0x945941ae8),
  ([(1, 4), (9, 3), (14, 2)], 0xd117278), ([(4, 2), (5, 2), (15, 4)], 0xd114be8),
  ([(1, 4), (9, 2), (14, 2)], 0xd117278), ([(4, 2), (5, 2), (15, 3)], 0xd114be8),
  ([(1, 4), (11, 1), (14, 2)], 0x6175188c2ea310e8), ([(1, 4), (7, 0), (14, 2)], 0xe22e8),
  ([(1, 3), (6, 2), (11, 5)], 0x2994c2e8), ([(1, 4), (4, 0), (14, 2)], 0xe0ae8),
  ([(1, 5), (6, 2), (11, 5)], 0x2994c2e8), ([(1, 1), (2, 5), (5, 2)], 0x7271069)]
def c0_14 : List (List (ℕ × ℕ) × ℕ) := [
  ([(1, 4), (4, 5), (14, 2)], 0x126d9250e8), ([(0, 3), (8, 5), (9, 4)], 0xd118999),
  ([(1, 4), (7, 0), (14, 0)], 0xe0ae8), ([(1, 4), (4, 4), (14, 0)], 0x1c71c71c702e8),
  ([(1, 4), (4, 5), (14, 0)], 0xab71b8dc6e3710e8), ([(1, 4), (4, 0), (14, 0)], 0xe22e8),
  ([(1, 4), (12, 5), (14, 0)], 0xf3359a54669510e8), ([(1, 4), (4, 4), (14, 2)], 0x6d2242e8),
  ([(1, 4), (6, 0), (14, 0)], 0xe22e8), ([(1, 4), (11, 1), (14, 0)], 0xb2d3450e8),
  ([(1, 4), (9, 5), (14, 0)], 0xb25a22297), ([(1, 4), (9, 4), (14, 0)], 0xd116297),
  ([(1, 4), (9, 3), (14, 0)], 0xd113278), ([(1, 4), (13, 3), (14, 0)], 0xd106a78),
  ([(1, 4), (9, 1), (14, 0)], 0xb25a22297), ([(1, 4), (9, 0), (14, 0)], 0xe2a89),
  ([(1, 4), (13, 3), (14, 2)], 0xd10ea97), ([(1, 4), (13, 2), (14, 0)], 0xd10a289),
  ([(1, 4), (3, 2), (14, 0)], 0x6d2242e8), ([(1, 4), (3, 0), (14, 0)], 0xe0ae8),
  ([(1, 4), (13, 4), (14, 2)], 0xd10ea97), ([(1, 4), (3, 1), (14, 0)], 0x126d9250e8),
  ([(1, 4), (3, 1), (14, 2)], 0xab71b8dc6e3710e8), ([(4, 1), (5, 2), (15, 4)], 0xd108b97),
  ([(1, 4), (12, 5), (14, 2)], 0x196514d078), ([(1, 4), (3, 0), (14, 2)], 0xe22e8),
  ([(1, 4), (6, 0), (14, 2)], 0xe0ae8), ([(1, 4), (3, 2), (14, 2)], 0x1c71c71c702a7),
  ([(5, 5), (8, 4), (9, 6)], 0x344599), ([(4, 1), (5, 2), (15, 2)], 0xd118b97),
  ([(0, 3), (5, 1), (15, 6)], 0x1a22b8a), ([(1, 4), (9, 5), (14, 2)], 0x1349a22297),
  ([(1, 4), (9, 4), (14, 2)], 0xd112a89), ([(1, 4), (9, 1), (14, 2)], 0xa25a22a89),
  ([(1, 4), (9, 0), (14, 2)], 0xe2297), ([(1, 5), (7, 4), (9, 5), (12, 3)], 0x929924b442e8),
  ([(0, 1), (1, 4), (12, 0), (14, 2)], 0x70cae8), ([(0, 0), (1, 4), (12, 0), (14, 2)], 0x70cae8),
  ([(0, 4), (1, 4), (12, 0), (14, 2)], 0x348960ae8), ([(0, 5), (1, 4), (12, 0), (14, 2)], 0x34d9650e8)]
def c0_15 : List (List (ℕ × ℕ) × ℕ) := [
  ([(1, 4), (4, 3), (14, 2), (15, 1)], 0x265320a7a), ([(1, 4), (4, 2), (14, 2), (15, 1)], 0x524e6d525c495255250e8),
  ([(1, 4), (4, 1), (14, 2), (15, 1)], 0x3253253253253253250e8), ([(1, 4), (9, 6), (12, 2), (14, 2)], 0xd10cae8),
  ([(1, 4), (7, 4), (12, 1), (14, 2)], 0x22d160ae8), ([(1, 4), (2, 5), (6, 1), (14, 2)], 0x14d3450e8),
  ([(1, 4), (6, 5), (13, 2), (14, 2)], 0x68828a96), ([(1, 4), (6, 5), (13, 6), (14, 2)], 0xd10d269),
  ([(1, 4), (6, 5), (13, 1), (14, 2)], 0x1249230d269), ([(1, 4), (6, 5), (13, 5), (14, 2)], 0x1249230d269),
  ([(1, 4), (6, 4), (13, 2), (14, 2)], 0x68845aa8), ([(1, 4), (2, 1), (6, 1), (14, 2)], 0x3b6d453450e8),
  ([(1, 4), (2, 0), (6, 1), (14, 2)], 0x708ae8), ([(1, 4), (6, 4), (13, 6), (14, 2)], 0xd105aa8),
  ([(1, 4), (6, 4), (13, 1), (14, 2)], 0x1249230d26a), ([(1, 4), (6, 4), (13, 5), (14, 2)], 0x8b2d3442e8),
  ([(1, 4), (6, 3), (10, 5), (14, 2)], 0x688a8a69), ([(1, 4), (4, 1), (14, 2), (15, 6)], 0xd104a96),
  ([(1, 4), (6, 3), (10, 4), (14, 2)], 0x68888ae8), ([(1, 4), (6, 3), (10, 3), (14, 2)], 0x68888ae8),
  ([(1, 4), (4, 2), (14, 2), (15, 0)], 0x292736736e24e248b250e8), ([(1, 4), (6, 3), (10, 2), (14, 2)], 0x688c8a89),
  ([(1, 4), (7, 1), (13, 2), (14, 2)], 0x68846a96), ([(1, 4), (2, 6), (7, 5), (14, 2)], 0xd106ae8),
  ([(1, 4), (6, 3), (10, 0), (14, 2)], 0x19a31b450e8), ([(1, 4), (6, 3), (10, 6), (14, 2)], 0xd108ae8),
  ([(1, 4), (3, 4), (14, 2), (15, 0)], 0x571c39c38e54e555710e8), ([(1, 4), (3, 3), (14, 2), (15, 0)], 0x22d1622e8),
  ([(1, 4), (3, 5), (14, 2), (15, 0)], 0x171a39a38b54b551710e8), ([(0, 0), (1, 4), (11, 0), (14, 2)], 0x7062e8),
  ([(0, 1), (1, 4), (11, 0), (14, 2)], 0x7062e8), ([(0, 2), (1, 4), (11, 0), (14, 2)], 0x131a31131131130b310e8),
  ([(0, 3), (1, 4), (11, 0), (14, 2)], 0x16d2222e8), ([(0, 5), (1, 4), (11, 0), (14, 2)], 0x358a593310e8),
  ([(0, 6), (1, 4), (11, 0), (14, 2)], 0xd10eae8), ([(1, 4), (7, 1), (13, 6), (14, 2)], 0xd10f299),
  ([(1, 5), (7, 6), (11, 5), (12, 5)], 0x6d369b4da6d3650b4), ([(1, 4), (7, 1), (13, 1), (14, 2)], 0x1b6db106a96),
  ([(1, 4), (7, 1), (13, 5), (14, 2)], 0x1249230f299), ([(1, 4), (2, 0), (7, 5), (14, 2)], 0x70a2e8)]
def c0_16 : List (List (ℕ × ℕ) × ℕ) := [
  ([(1, 4), (2, 1), (7, 5), (14, 2)], 0x3b6d513510e8), ([(1, 4), (2, 6), (6, 1), (14, 2)], 0xd108ae8),
  ([(1, 4), (6, 3), (10, 1), (14, 2)], 0xd45469e45469445468297),
  ([(1, 4), (6, 5), (13, 0), (14, 2)], 0x169a2cb450e8), ([(1, 4), (2, 5), (7, 5), (14, 2)], 0x1593510e8),
  ([(1, 4), (3, 4), (14, 2), (15, 6)], 0xd10e26a), ([(1, 4), (3, 4), (14, 2), (15, 1)], 0x5715715715715715710e8),
  ([(1, 4), (6, 4), (13, 0), (14, 2)], 0x345a21a78), ([(1, 4), (3, 3), (14, 2), (15, 6)], 0xd10aa77),
  ([(1, 4), (3, 5), (14, 2), (15, 6)], 0xd10e269), ([(1, 4), (4, 2), (14, 2), (15, 6)], 0xd104aa6),
  ([(1, 4), (4, 3), (14, 2), (15, 6)], 0xd10da7a), ([(1, 4), (7, 2), (13, 1), (14, 2)], 0x4f150a854669502e8),
  ([(1, 4), (7, 3), (10, 2), (14, 2)], 0x68886a78), ([(1, 4), (7, 2), (13, 6), (14, 2)], 0xd106aa6),
  ([(1, 4), (7, 3), (10, 3), (14, 2)], 0x6888a2e8), ([(1, 4), (7, 3), (10, 4), (14, 2)], 0x6888a2e8),
  ([(1, 4), (7, 3), (10, 5), (14, 2)], 0x688af26a), ([(1, 4), (7, 1), (13, 0), (14, 2)], 0x335950a799519519510e8),
  ([(5, 2), (6, 2), (12, 1), (15, 3)], 0xd10738a), ([(1, 4), (3, 3), (14, 0), (15, 0)], 0x345a20ae8),
  ([(1, 4), (7, 2), (13, 2), (14, 2)], 0x6882f28a), ([(1, 4), (3, 3), (14, 0), (15, 6)], 0xd109296),
  ([(1, 4), (7, 2), (13, 0), (14, 2)], 0x3299422e8), ([(1, 4), (3, 5), (14, 0), (15, 0)], 0x16da25a2516da25a250e8),
  ([(1, 4), (3, 4), (14, 0), (15, 0)], 0x56dc25c2556dc25c250e8),
  ([(1, 4), (7, 3), (10, 1), (14, 2)], 0x11451451451451451b51095),
  ([(1, 4), (7, 3), (10, 0), (14, 2)], 0x678c35d510e8), ([(1, 4), (7, 3), (10, 6), (14, 2)], 0xd10a2e8),
  ([(1, 4), (9, 6), (11, 2), (14, 0)], 0xd105aa7), ([(1, 4), (9, 6), (11, 3), (14, 0)], 0xd108ae8),
  ([(1, 4), (9, 6), (11, 4), (14, 0)], 0xd108ae8), ([(1, 4), (6, 2), (11, 5), (14, 0)], 0x329940ae8),
  ([(1, 4), (2, 1), (6, 1), (14, 0)], 0x3b6d50b310e8), ([(1, 4), (2, 5), (6, 1), (14, 0)], 0x1b6d58b310e8),
  ([(1, 4), (2, 6), (6, 1), (14, 0)], 0xd1062e8), ([(1, 4), (2, 0), (6, 1), (14, 0)], 0x7062e8),
  ([(1, 4), (6, 3), (10, 6), (14, 0)], 0xd1062e8), ([(1, 4), (6, 3), (10, 0), (14, 0)], 0x18c31d30c30c30c31b310e8),
  ([(1, 4), (6, 3), (10, 1), (14, 0)], 0x474d310e8)]
def c0_17 : List (List (ℕ × ℕ) × ℕ) := [
  ([(1, 4), (6, 3), (10, 2), (14, 0)], 0x688cea6a), ([(1, 4), (6, 3), (10, 3), (14, 0)], 0x688862e8),
  ([(1, 4), (6, 3), (10, 4), (14, 0)], 0x688862e8), ([(1, 4), (6, 3), (10, 5), (14, 0)], 0x688ab277),
  ([(0, 3), (8, 5), (9, 6), (15, 1)], 0xd11296a), ([(1, 4), (6, 4), (13, 6), (14, 0)], 0xd10ea68),
  ([(1, 4), (9, 6), (12, 4), (14, 2)], 0xd10ca69), ([(1, 4), (6, 4), (13, 4), (14, 0)], 0x6882b2a6),
  ([(1, 4), (6, 4), (13, 1), (14, 0)], 0x1b6db10628a), ([(1, 4), (6, 4), (13, 0), (14, 0)], 0x345a222e8),
  ([(1, 4), (6, 4), (13, 5), (14, 0)], 0x46175188c2ea302e8), ([(1, 4), (9, 6), (12, 3), (14, 0)], 0xd10a2e8),
  ([(1, 4), (9, 6), (12, 4), (14, 0)], 0xd10f277), ([(1, 4), (9, 6), (12, 2), (14, 0)], 0xd10a2e8),
  ([(1, 4), (9, 6), (12, 3), (14, 2)], 0xd10cae8), ([(1, 4), (4, 2), (14, 0), (15, 0)], 0x539c54e71c54e70e710e8),
  ([(0, 0), (1, 4), (12, 0), (14, 0)], 0x70a2e8), ([(1, 4), (6, 2), (11, 5), (14, 2)], 0x329940ae8),
  ([(1, 4), (7, 3), (10, 6), (14, 0)], 0xd10cae8), ([(1, 4), (7, 1), (13, 4), (14, 0)], 0x6882ca7a),
  ([(1, 4), (7, 4), (12, 1), (14, 0)], 0x22d160ae8), ([(1, 4), (2, 1), (7, 5), (14, 0)], 0x34d9650e8),
  ([(1, 4), (2, 5), (7, 5), (14, 0)], 0x6d459650e8), ([(1, 4), (2, 6), (7, 5), (14, 0)], 0xd10cae8),
  ([(1, 4), (2, 0), (7, 5), (14, 0)], 0x70cae8), ([(1, 4), (7, 3), (10, 0), (14, 0)], 0x664c65d64c64c64c650e8),
  ([(0, 1), (1, 4), (12, 0), (14, 0)], 0x70a2e8), ([(0, 2), (1, 4), (12, 0), (14, 0)], 0x134b510e8),
  ([(0, 5), (1, 4), (12, 0), (14, 0)], 0x3519359359519513510e8), ([(0, 4), (1, 4), (12, 0), (14, 0)], 0x26c9422e8),
  ([(1, 4), (6, 5), (13, 4), (14, 0)], 0x6882ea77), ([(0, 0), (1, 4), (11, 0), (14, 0)], 0x708ae8),
  ([(0, 1), (1, 4), (11, 0), (14, 0)], 0x708ae8), ([(1, 4), (7, 2), (13, 4), (14, 0)], 0x688452a8),
  ([(0, 2), (1, 4), (11, 0), (14, 0)], 0x12cb450e8), ([(0, 3), (1, 4), (11, 0), (14, 0)], 0x26c940ae8),
  ([(0, 5), (1, 4), (11, 0), (14, 0)], 0x350d354453450e8), ([(0, 6), (1, 4), (11, 0), (14, 0)], 0xd108ae8),
  ([(0, 4), (8, 5), (9, 6), (15, 1)], 0xd107169), ([(1, 4), (3, 5), (14, 0), (15, 6)], 0xd1092a7)]
def c0_18 : List (List (ℕ × ℕ) × ℕ) := [
  ([(1, 4), (3, 4), (14, 0), (15, 6)], 0xd104a8a), ([(1, 4), (3, 4), (14, 0), (15, 1)], 0x56ce49c250e8),
  ([(1, 4), (4, 3), (14, 0), (15, 1)], 0x14ca622e8), ([(1, 4), (4, 1), (14, 0), (15, 1)], 0x339954a710e8),
  ([(1, 4), (4, 2), (14, 0), (15, 6)], 0xd1072a8), ([(1, 4), (4, 3), (14, 0), (15, 6)], 0xd10aa96),
  ([(1, 4), (4, 1), (14, 0), (15, 6)], 0xd1072a7), ([(1, 4), (7, 2), (13, 0), (14, 0)], 0x14ca60ae8),
  ([(1, 4), (7, 2), (13, 5), (14, 0)], 0x1b6db1052a8), ([(1, 4), (9, 6), (11, 4), (14, 2)], 0xd1062e8),
  ([(1, 4), (7, 3), (10, 1), (14, 0)], 0x428d650e8), ([(1, 4), (7, 3), (10, 2), (14, 0)], 0x6888ca77),
  ([(1, 4), (7, 3), (10, 3), (14, 0)], 0x6888cae8), ([(1, 4), (7, 3), (10, 4), (14, 0)], 0x6888cae8),
  ([(1, 4), (7, 3), (10, 5), (14, 0)], 0x688a9a77), ([(5, 2), (6, 6), (8, 6), (12, 5)], 0x34c8e8),
  ([(1, 4), (7, 1), (13, 6), (14, 0)], 0xd10ca7a), ([(1, 4), (7, 1), (13, 1), (14, 0)], 0x16db6a09a77),
  ([(1, 4), (7, 1), (13, 0), (14, 0)], 0x32994ca650e8), ([(1, 4), (7, 1), (13, 5), (14, 0)], 0x1b6db1052a7),
  ([(1, 4), (6, 5), (13, 6), (14, 0)], 0xd10ea77), ([(1, 4), (6, 5), (13, 1), (14, 0)], 0x1b6db10627a),
  ([(1, 4), (6, 5), (13, 0), (14, 0)], 0x175a31a31175a31a310e8), ([(1, 4), (6, 5), (13, 5), (14, 0)], 0x1b6db10627a),
  ([(1, 4), (7, 2), (13, 6), (14, 0)], 0xd1052a8), ([(3, 5), (5, 2), (6, 2), (15, 2)], 0x6888d36a),
  ([(5, 2), (6, 2), (7, 1), (13, 5)], 0x16db6a0936a), ([(1, 4), (9, 6), (11, 3), (14, 2)], 0xd1062e8),
  ([(1, 4), (9, 6), (11, 2), (14, 2)], 0xd10ea99), ([(1, 4), (7, 2), (13, 5), (14, 2)], 0x16db6a0a268),
  ([(1, 3), (4, 5), (5, 6), (8, 6)], 0x34889a), ([(0, 6), (1, 4), (12, 0), (14, 0)], 0xd10a2e8),
  ([(1, 5), (6, 5), (7, 4), (13, 5)], 0x6916d12d22da2428b),
  ([(3, 4), (5, 2), (12, 1), (15, 1)], 0x564c2964dd64c2964d8e8), ([(0, 6), (1, 4), (12, 0), (14, 2)], 0xd10cae8),
  ([(1, 6), (3, 6), (8, 4), (11, 1)], 0x22c8e8), ([(0, 6), (7, 4), (8, 4), (12, 0)], 0xd10d1e8),
  ([(3, 5), (5, 2), (6, 2), (15, 3)], 0x6882d36a), ([(0, 6), (8, 4), (11, 5), (12, 0)], 0xd1049e8),
  ([(2, 2), (7, 5), (8, 4), (9, 6)], 0xd10d16a)]
def c0_19 : List (List (ℕ × ℕ) × ℕ) := [
  ([(3, 4), (7, 4), (8, 4), (9, 6)], 0x1a231e8), ([(0, 6), (5, 2), (6, 2), (11, 0)], 0xd1053e8),
  ([(5, 2), (6, 2), (9, 6), (11, 4)], 0xd1053e8), ([(5, 2), (6, 2), (9, 6), (11, 3)], 0xd1053e8),
  ([(5, 2), (6, 2), (9, 6), (11, 2)], 0xd105397), ([(2, 6), (5, 2), (6, 2), (7, 5)], 0xd1093e8),
  ([(5, 2), (6, 2), (7, 1), (13, 0)], 0x32526c949b2526c9498e8), ([(5, 2), (6, 2), (7, 3), (10, 6)], 0xd1093e8),
  ([(5, 2), (6, 2), (7, 2), (13, 6)], 0xd109369), ([(1, 5), (9, 4), (13, 0), (15, 5)], 0x688a4a97),
  ([(5, 2), (6, 2), (7, 2), (13, 5)], 0x16db6a09369), ([(5, 2), (6, 2), (7, 2), (13, 4)], 0x68829369),
  ([(5, 2), (6, 2), (7, 2), (13, 3)], 0x68829369), ([(5, 2), (6, 2), (7, 2), (13, 2)], 0x68829369),
  ([(5, 2), (6, 2), (7, 2), (13, 0)], 0x3299413e8), ([(2, 3), (5, 2), (6, 1), (9, 6)], 0xd10d36b),
  ([(1, 5), (2, 4), (7, 5), (9, 0)], 0x708ae8), ([(4, 1), (5, 2), (9, 6), (15, 1)], 0x34422d96cb78),
  ([(1, 5), (3, 1), (5, 6), (8, 6)], 0x34887a), ([(1, 5), (3, 3), (9, 6), (15, 1)], 0xd105296),
  ([(5, 2), (7, 2), (12, 1), (13, 1)], 0x1b6db105ba7), ([(1, 4), (5, 2), (9, 6), (15, 1)], 0x1a2267a),
  ([(4, 2), (5, 2), (9, 6), (15, 1)], 0xd118ba7), ([(1, 4), (7, 2), (13, 1), (14, 0)], 0x536526425b),
  ([(1, 5), (6, 3), (7, 4), (10, 6)], 0xd104ae8), ([(1, 4), (4, 2), (14, 0), (15, 1)], 0x539c54e71085),
  ([(1, 5), (6, 4), (7, 4), (13, 6)], 0xd104a8a), ([(1, 5), (2, 1), (6, 1), (7, 4)], 0x3b6d48b250e8),
  ([(1, 5), (6, 5), (7, 4), (9, 0)], 0x704ae8), ([(1, 5), (6, 5), (7, 4), (13, 6)], 0xd104a7a),
  ([(1, 5), (7, 4), (9, 0), (12, 3)], 0x708ae8), ([(1, 5), (7, 4), (9, 0), (12, 4)], 0x708ae8),
  ([(1, 5), (7, 4), (9, 0), (12, 2)], 0x708ae8), ([(0, 0), (1, 5), (7, 4), (12, 0)], 0x708ae8),
  ([(1, 5), (4, 3), (7, 4), (15, 5)], 0x6888ca69), ([(1, 5), (4, 4), (7, 4), (14, 6)], 0xd10cae8),
  ([(1, 5), (4, 4), (7, 4), (15, 5)], 0x6888ca78), ([(1, 5), (4, 1), (7, 4), (9, 0)], 0x70cae8),
  ([(1, 5), (4, 1), (7, 4), (15, 5)], 0x6888ca7a), ([(1, 5), (4, 2), (7, 4), (15, 5)], 0x6888ca6a)]
def c0_20 : List (List (ℕ × ℕ) × ℕ) := [
  ([(7, 4), (8, 4), (11, 5), (15, 4)], 0xd10e18a), ([(1, 5), (2, 2), (7, 5), (9, 0)], 0x708ae8),
  ([(1, 5), (2, 3), (7, 5), (9, 0)], 0x708ae8), ([(7, 4), (8, 4), (11, 5), (14, 3)], 0xd11a16a),
  ([(7, 4), (8, 4), (11, 5), (14, 5)], 0xd116178), ([(1, 5), (9, 0), (13, 0), (15, 5)], 0x704a97),
  ([(7, 4), (8, 4), (11, 5), (14, 6)], 0x1a221e8), ([(1, 4), (5, 2), (9, 6), (15, 0)], 0x1a2167a),
  ([(0, 4), (1, 5), (9, 0), (11, 0)], 0x705a99), ([(0, 1), (1, 5), (7, 4), (12, 0)], 0x708ae8),
  ([(1, 5), (4, 3), (7, 4), (15, 6)], 0xd10ca69), ([(1, 5), (4, 4), (7, 4), (14, 1)], 0x24c94c94c94c94c9650e8),
  ([(1, 5), (4, 4), (7, 4), (14, 3)], 0x6888ca96), ([(1, 5), (4, 4), (7, 4), (14, 4)], 0x6888cae8),
  ([(1, 5), (4, 4), (7, 4), (14, 5)], 0x688aca77), ([(1, 5), (4, 4), (7, 4), (14, 2)], 0x152642e8),
  ([(1, 5), (4, 4), (7, 4), (14, 0)], 0x4e38e38ca642e8), ([(1, 5), (4, 2), (7, 4), (15, 6)], 0xd10ca6a),
  ([(0, 2), (1, 5), (7, 4), (12, 0)], 0x12cb450e8), ([(0, 3), (1, 5), (7, 4), (12, 0)], 0x65a2d345a28b442e8),
  ([(0, 5), (1, 5), (7, 4), (12, 0)], 0x36ab54b85c453450e8), ([(0, 6), (1, 5), (7, 4), (12, 0)], 0xd108ae8),
  ([(0, 4), (1, 5), (7, 4), (12, 0)], 0x26c940ae8), ([(1, 5), (2, 5), (6, 1), (7, 4)], 0x36d49a6cb250e8),
  ([(1, 5), (2, 6), (6, 1), (7, 4)], 0xd104ae8), ([(1, 5), (2, 0), (6, 1), (7, 4)], 0x704ae8),
  ([(1, 3), (2, 3), (6, 1), (9, 5)], 0x592d109a68), ([(1, 3), (2, 4), (6, 1), (9, 0)], 0x705ae8),
  ([(1, 5), (6, 4), (7, 4), (13, 4)], 0x68844a8a), ([(1, 5), (6, 4), (7, 4), (13, 1)], 0x1b6db104a8a),
  ([(1, 5), (6, 4), (7, 4), (13, 5)], 0x1b6db104a8a), ([(1, 5), (6, 4), (7, 4), (13, 0)], 0x345a20ae8),
  ([(1, 5), (7, 4), (9, 0), (13, 0)], 0x708a89), ([(1, 5), (6, 3), (7, 4), (10, 0)], 0x19b31275b31b31b31b250e8),
  ([(1, 5), (6, 3), (7, 4), (10, 1)], 0x8db250e8), ([(1, 5), (6, 3), (7, 4), (10, 3)], 0x68884ae8),
  ([(1, 5), (6, 3), (7, 4), (10, 4)], 0x68884ae8), ([(1, 5), (6, 3), (7, 4), (10, 5)], 0x68884a8a),
  ([(1, 5), (6, 3), (7, 4), (10, 2)], 0x688c4a7a), ([(1, 5), (7, 4), (9, 2), (12, 3)], 0x68868a6a)]
def c0_21 : List (List (ℕ × ℕ) × ℕ) := [
  ([(1, 5), (7, 4), (9, 3), (12, 3)], 0x688a8ae8), ([(1, 5), (7, 4), (9, 4), (12, 3)], 0x688a8ae8),
  ([(3, 5), (5, 2), (12, 1), (15, 2)], 0x688a9b97), ([(1, 5), (7, 4), (9, 6), (12, 3)], 0xd108ae8),
  ([(1, 5), (7, 4), (9, 1), (12, 3)], 0xcb2d109b28ae8), ([(1, 5), (7, 4), (9, 2), (12, 4)], 0x688a8aa7),
  ([(1, 4), (8, 4), (9, 6), (15, 0)], 0x1a23499), ([(1, 5), (7, 4), (9, 3), (12, 4)], 0x688a8aa7),
  ([(1, 5), (7, 4), (9, 4), (12, 4)], 0x688a8aa7), ([(1, 5), (7, 4), (9, 5), (12, 4)], 0x2d22da25a45b442e8),
  ([(1, 5), (7, 4), (9, 6), (12, 4)], 0xd108aa7), ([(1, 5), (7, 4), (9, 1), (12, 4)], 0x592d109b68ab7),
  ([(1, 5), (7, 4), (9, 2), (12, 2)], 0x68868a6a), ([(1, 3), (3, 6), (11, 1), (12, 1)], 0x25128944a251650e8),
  ([(1, 5), (7, 4), (9, 3), (12, 2)], 0x688a8ae8), ([(1, 5), (7, 4), (9, 4), (12, 2)], 0x68828a8a),
  ([(1, 5), (7, 4), (9, 5), (12, 2)], 0x69a6882da2db64928ae8), ([(1, 5), (7, 4), (9, 6), (12, 2)], 0xd108ae8),
  ([(1, 5), (7, 4), (9, 1), (12, 2)], 0x4b25a0892db68ae8), ([(1, 5), (4, 1), (7, 4), (15, 6)], 0xd10ca7a),
  ([(1, 5), (6, 5), (7, 4), (13, 4)], 0x68844a7a), ([(1, 5), (6, 5), (7, 4), (13, 1)], 0x1b6db104a7a),
  ([(1, 5), (6, 5), (7, 4), (13, 0)], 0x16cb49a2516cb49a250e8), ([(1, 5), (7, 4), (9, 2), (13, 0)], 0x688cca89),
  ([(1, 5), (7, 4), (9, 3), (13, 0)], 0x688cca89), ([(1, 5), (9, 3), (13, 0), (15, 5)], 0x688a4a97),
  ([(1, 5), (4, 3), (7, 4), (15, 1)], 0x14ca60ae8), ([(1, 5), (4, 1), (7, 4), (15, 1)], 0x32994ca650e8),
  ([(1, 5), (4, 2), (7, 4), (15, 1)], 0x529c4ce650e8), ([(0, 3), (1, 3), (12, 0), (15, 2)], 0x688d0a97),
  ([(1, 5), (4, 2), (7, 4), (15, 0)], 0x529c4ce65529c4ce650e8), ([(1, 6), (4, 2), (5, 2), (15, 0)], 0x52d099),
  ([(1, 5), (4, 2), (11, 5), (15, 0)], 0x52d52d52d52d52d52d06b), ([(2, 3), (7, 5), (8, 4), (9, 6)], 0xd10d169),
  ([(2, 4), (7, 5), (8, 4), (9, 6)], 0xd10519a), ([(2, 1), (5, 2), (7, 5), (12, 1)], 0x3b536ca4a46922d899),
  ([(2, 0), (5, 2), (7, 5), (12, 1)], 0x705b99), ([(5, 2), (7, 3), (10, 5), (12, 1)], 0x688c5b97),
  ([(4, 4), (8, 4), (11, 5), (14, 1)], 0x26936936932d969344897),
  ([(1, 5), (4, 4), (11, 5), (14, 1)], 0x26896896896896892d0e8)]
def c0_22 : List (List (ℕ × ℕ) × ℕ) := [
  ([(5, 2), (7, 1), (12, 1), (13, 2)], 0x68845b97), ([(1, 5), (4, 4), (11, 5), (14, 3)], 0x68885a96),
  ([(1, 5), (4, 4), (11, 5), (14, 4)], 0x68885ae8), ([(3, 5), (8, 4), (9, 6), (15, 0)], 0xd109978),
  ([(1, 5), (4, 4), (11, 5), (14, 5)], 0x68885a7a), ([(1, 5), (4, 4), (11, 5), (14, 2)], 0x1522c2e8),
  ([(1, 5), (4, 4), (11, 5), (14, 0)], 0x4e38e385a2c2e8), ([(1, 5), (4, 4), (11, 5), (14, 6)], 0xd105ae8),
  ([(1, 5), (9, 6), (11, 5), (12, 3)], 0xd10dae8), ([(1, 5), (9, 6), (11, 5), (12, 4)], 0xd10da77),
  ([(1, 5), (9, 6), (11, 5), (12, 2)], 0xd10dae8), ([(0, 1), (1, 5), (11, 5), (12, 0)], 0x70dae8),
  ([(1, 5), (6, 3), (10, 0), (11, 5)], 0x18a31974a30a30a3094d0e8), ([(1, 5), (6, 4), (11, 5), (13, 6)], 0xd109aa6),
  ([(3, 5), (5, 2), (12, 1), (15, 0)], 0x164a2934d896), ([(1, 5), (6, 4), (11, 5), (13, 2)], 0x68829aa6),
  ([(1, 5), (6, 4), (11, 5), (13, 3)], 0x68829aa6), ([(1, 5), (6, 4), (11, 5), (13, 4)], 0x68829aa6),
  ([(1, 5), (6, 4), (11, 5), (13, 1)], 0x16db6a09aa6), ([(1, 5), (6, 4), (11, 5), (13, 5)], 0x16db6a09aa6),
  ([(1, 5), (6, 4), (11, 5), (13, 0)], 0x168b41ae8), ([(1, 5), (2, 5), (6, 1), (11, 5)], 0x1b6d4d14d0e8),
  ([(1, 5), (2, 6), (6, 1), (11, 5)], 0xd109ae8), ([(1, 5), (2, 0), (6, 1), (11, 5)], 0x709ae8),
  ([(1, 5), (2, 1), (6, 1), (11, 5)], 0x34514d0e8), ([(1, 5), (6, 3), (10, 1), (11, 5)], 0x85329b2994994d0e8),
  ([(1, 5), (6, 3), (10, 2), (11, 5)], 0x68889a86), ([(1, 5), (6, 3), (10, 3), (11, 5)], 0x688a9ae8),
  ([(1, 5), (6, 3), (10, 4), (11, 5)], 0x688a9ae8), ([(1, 5), (6, 3), (10, 5), (11, 5)], 0x688a9a77),
  ([(1, 5), (6, 3), (10, 6), (11, 5)], 0xd109ae8), ([(3, 5), (8, 4), (9, 6), (15, 1)], 0xd109978),
  ([(0, 2), (1, 5), (11, 5), (12, 0)], 0x159d30c30c6d16d0e8), ([(0, 3), (1, 5), (11, 5), (12, 0)], 0xd24496c2e8),
  ([(0, 5), (1, 5), (11, 5), (12, 0)], 0x3269349a942596d0e8), ([(0, 6), (1, 5), (11, 5), (12, 0)], 0xd10dae8),
  ([(0, 4), (1, 5), (11, 5), (12, 0)], 0x348961ae8), ([(0, 0), (1, 5), (11, 5), (12, 0)], 0x70dae8),
  ([(1, 5), (6, 5), (11, 5), (13, 4)], 0x68829aa7), ([(0, 4), (1, 5), (11, 0), (15, 6)], 0xd115a99)]
def c0_23 : List (List (ℕ × ℕ) × ℕ) := [
  ([(1, 5), (2, 2), (7, 5), (9, 6)], 0xd108a96), ([(1, 5), (2, 3), (7, 5), (9, 6)], 0xd108aa6),
  ([(1, 5), (2, 4), (7, 5), (9, 6)], 0xd108aa7), ([(0, 4), (5, 1), (9, 6), (15, 1)], 0xd10e387),
  ([(1, 5), (6, 5), (11, 5), (13, 1)], 0x16db6a09aa7), ([(1, 5), (6, 5), (11, 5), (13, 5)], 0x2db6d41369aa8),
  ([(1, 5), (6, 5), (11, 5), (13, 6)], 0xd109aa7), ([(1, 5), (6, 5), (11, 5), (13, 2)], 0x68829aa7),
  ([(1, 5), (6, 5), (11, 5), (13, 3)], 0x68829aa7), ([(1, 5), (6, 5), (11, 5), (13, 0)], 0x165a28b4d165a28b4d0e8),
  ([(1, 5), (7, 1), (9, 6), (13, 0)], 0xd108aa7), ([(1, 5), (3, 5), (9, 6), (15, 1)], 0xd1052a7),
  ([(1, 5), (4, 3), (11, 5), (15, 1)], 0x265321ae8), ([(1, 6), (3, 4), (8, 4), (15, 1)], 0x2ac887),
  ([(1, 5), (4, 2), (11, 5), (15, 1)], 0x2969a39a28b88b2d0e8), ([(1, 5), (4, 3), (11, 5), (15, 6)], 0xd105a99),
  ([(1, 5), (4, 1), (11, 5), (15, 6)], 0xd105aa7), ([(1, 5), (4, 2), (11, 5), (15, 6)], 0xd105aa8),
  ([(3, 4), (7, 6), (8, 4), (15, 1)], 0x5688e8), ([(4, 2), (8, 4), (11, 5), (15, 0)], 0x52de69444d2de694448e8),
  ([(7, 4), (8, 4), (11, 5), (14, 2)], 0x25b01e8), ([(3, 4), (5, 2), (12, 1), (15, 0)], 0x1594534d8a5),
  ([(7, 4), (8, 4), (11, 5), (14, 4)], 0xd1161e8), ([(1, 5), (4, 3), (11, 5), (15, 5)], 0x688c5a99),
  ([(7, 4), (8, 4), (11, 5), (14, 0)], 0x1e38e38c701e8), ([(1, 5), (4, 1), (11, 5), (15, 5)], 0x688c5aa7),
  ([(1, 5), (4, 2), (11, 5), (15, 5)], 0x688c5aa8), ([(3, 4), (8, 4), (9, 6), (15, 0)], 0xd109969),
  ([(4, 3), (5, 2), (6, 2), (9, 6)], 0x1a223e8), ([(4, 2), (5, 2), (6, 2), (9, 6)], 0x1a223e8),
  ([(4, 1), (5, 2), (9, 6), (12, 1)], 0x1a22b8a), ([(1, 5), (2, 2), (7, 5), (15, 5)], 0x344478a6a),
  ([(1, 5), (2, 3), (7, 5), (13, 6)], 0xd118ae8), ([(1, 5), (2, 4), (7, 5), (15, 5)], 0x344478a68),
  ([(3, 4), (5, 2), (12, 1), (15, 6)], 0xd109b87), ([(1, 5), (3, 1), (5, 6), (7, 6)], 0x3450e8),
  ([(3, 3), (5, 2), (12, 1), (15, 2)], 0x688a9b78), ([(1, 5), (7, 1), (9, 3), (13, 0)], 0x688c8aa7),
  ([(1, 5), (7, 1), (9, 4), (13, 0)], 0x33994ca71329954a650e8),
  ([(1, 5), (7, 1), (9, 1), (13, 0)], 0x1349a2114caadaa4a77)]
def c0_24 : List (List (ℕ × ℕ) × ℕ) := [
  ([(1, 5), (7, 1), (9, 2), (13, 0)], 0x688d4ab6), ([(1, 5), (9, 2), (13, 0), (15, 5)], 0x688aca97),
  ([(1, 5), (2, 3), (7, 5), (13, 0)], 0x6d220ae8), ([(1, 5), (2, 3), (7, 5), (9, 5)], 0x96926494db44285),
  ([(1, 5), (9, 5), (13, 0), (15, 5)], 0x3445aca97), ([(1, 5), (2, 2), (7, 5), (15, 6)], 0xd118ae8),
  ([(1, 5), (2, 3), (7, 5), (9, 1)], 0x512d10ca6a), ([(1, 5), (2, 4), (7, 5), (15, 6)], 0xd118ae8),
  ([(1, 5), (2, 3), (7, 5), (9, 3)], 0x6888ca6a), ([(1, 5), (2, 3), (7, 5), (9, 4)], 0x688a8aa6),
  ([(1, 5), (2, 3), (7, 5), (9, 2)], 0x688a8aa6), ([(0, 4), (1, 3), (6, 2), (11, 0)], 0x25329b2994994c2e8),
  ([(3, 3), (8, 4), (9, 6), (15, 1)], 0xd10596a), ([(3, 3), (5, 2), (12, 1), (15, 6)], 0xd109b78),
  ([(5, 6), (7, 6), (8, 4), (11, 1)], 0x3288e8), ([(1, 6), (4, 6), (5, 2), (12, 5)], 0x32d099),
  ([(2, 4), (5, 2), (6, 1), (9, 6)], 0xd1053a8), ([(6, 3), (8, 4), (10, 1), (11, 5)], 0x85329a6532ca648e8),
  ([(3, 3), (5, 2), (12, 1), (15, 0)], 0x168b41bb5), ([(6, 3), (7, 4), (8, 4), (10, 1)], 0x8db488e8),
  ([(0, 5), (5, 2), (11, 0), (12, 1)], 0x34922496d8e8), ([(6, 4), (8, 4), (11, 5), (13, 3)], 0x6882c969),
  ([(6, 5), (8, 4), (11, 5), (13, 3)], 0x6882c978), ([(2, 6), (6, 1), (8, 4), (11, 5)], 0xd10c9e8),
  ([(4, 3), (8, 4), (11, 5), (15, 3)], 0x68828997), ([(3, 6), (4, 5), (8, 4), (11, 5)], 0x44a25128944a2c8e8),
  ([(4, 1), (8, 4), (11, 5), (15, 3)], 0x68828978), ([(4, 2), (8, 4), (11, 5), (15, 3)], 0x688889e8),
  ([(8, 4), (9, 6), (11, 5), (12, 3)], 0xd1049e8), ([(8, 4), (9, 6), (11, 5), (12, 4)], 0xd10497b),
  ([(8, 4), (9, 6), (11, 5), (12, 2)], 0xd1049e8), ([(0, 3), (8, 4), (11, 5), (12, 0)], 0x5b692241e8),
  ([(0, 4), (5, 2), (11, 0), (12, 1)], 0xd24496c3e8), ([(7, 4), (8, 4), (11, 5), (15, 3)], 0xd10a18a),
  ([(2, 0), (6, 1), (8, 4), (11, 5)], 0x70c9e8), ([(2, 1), (6, 1), (8, 4), (11, 5)], 0x3a9b5b16cd44a648e8),
  ([(2, 5), (6, 1), (8, 4), (11, 5)], 0x1a89323496292648e8), ([(4, 4), (8, 4), (11, 5), (14, 3)], 0x688c896a),
  ([(4, 4), (8, 4), (11, 5), (14, 4)], 0x688889e8), ([(4, 4), (8, 4), (11, 5), (14, 5)], 0x6888897b)]
def c0_25 : List (List (ℕ × ℕ) × ℕ) := [
  ([(4, 4), (8, 4), (11, 5), (14, 2)], 0x11b441e8), ([(0, 2), (1, 4), (12, 0), (14, 2)], 0x5630c30c650e8),
  ([(4, 4), (8, 4), (11, 5), (14, 6)], 0xd1089e8), ([(0, 3), (5, 2), (11, 0), (12, 1)], 0x348961be8),
  ([(3, 5), (8, 4), (9, 6), (11, 5)], 0x1a2298a), ([(4, 3), (8, 4), (11, 5), (15, 2)], 0x688a8997),
  ([(3, 3), (7, 4), (8, 4), (9, 6)], 0x1a231e8), ([(4, 3), (8, 4), (11, 5), (15, 4)], 0x68828997),
  ([(0, 2), (5, 2), (11, 0), (12, 1)], 0xa592c4c24a6d96d8e8), ([(4, 3), (8, 4), (11, 5), (15, 6)], 0xd108997),
  ([(4, 3), (8, 4), (11, 5), (15, 5)], 0x688a8997), ([(4, 3), (8, 4), (11, 5), (15, 1)], 0x3299409e8),
  ([(4, 1), (8, 4), (11, 5), (15, 2)], 0x688a8978), ([(4, 1), (8, 4), (11, 5), (15, 4)], 0x68828978),
  ([(4, 1), (8, 4), (11, 5), (15, 6)], 0xd108978), ([(4, 1), (8, 4), (11, 5), (15, 5)], 0x688a8978),
  ([(4, 1), (8, 4), (11, 5), (15, 1)], 0x32da691448e8), ([(4, 2), (8, 4), (11, 5), (15, 2)], 0x344548977),
  ([(4, 2), (8, 4), (11, 5), (15, 4)], 0x688889e8), ([(4, 2), (8, 4), (11, 5), (15, 6)], 0xd108987),
  ([(4, 2), (8, 4), (11, 5), (15, 5)], 0x344548997), ([(4, 2), (8, 4), (11, 5), (15, 1)], 0x14b4d1448e8),
  ([(0, 5), (8, 4), (11, 5), (12, 0)], 0x34a13528946da248e8), ([(0, 0), (8, 4), (11, 5), (12, 0)], 0x7049e8),
  ([(0, 1), (8, 4), (11, 5), (12, 0)], 0x7049e8), ([(0, 2), (8, 4), (11, 5), (12, 0)], 0x16db492248e8),
  ([(0, 4), (8, 4), (11, 5), (12, 0)], 0x16d2209e8), ([(0, 1), (5, 2), (11, 0), (12, 1)], 0x70dbe8),
  ([(0, 0), (5, 2), (11, 0), (12, 1)], 0x70dbe8), ([(6, 4), (8, 4), (11, 5), (13, 6)], 0xd10c969),
  ([(6, 4), (8, 4), (11, 5), (13, 4)], 0x6882c969), ([(6, 4), (8, 4), (11, 5), (13, 1)], 0x1249230c969),
  ([(6, 4), (8, 4), (11, 5), (13, 2)], 0x6882c969), ([(6, 4), (8, 4), (11, 5), (13, 0)], 0x22d1609e8),
  ([(6, 5), (8, 4), (11, 5), (13, 5)], 0x249246192c987), ([(6, 5), (8, 4), (11, 5), (13, 6)], 0xd10c978),
  ([(6, 5), (8, 4), (11, 5), (13, 4)], 0x6882c978), ([(6, 5), (8, 4), (11, 5), (13, 1)], 0x1249230c978),
  ([(6, 5), (8, 4), (11, 5), (13, 2)], 0x6882c978), ([(6, 3), (8, 4), (10, 2), (11, 5)], 0x6888c978)]
def c0_26 : List (List (ℕ × ℕ) × ℕ) := [
  ([(6, 3), (8, 4), (10, 3), (11, 5)], 0x6888c9e8), ([(6, 3), (8, 4), (10, 4), (11, 5)], 0x6888c9e8),
  ([(6, 3), (8, 4), (10, 6), (11, 5)], 0xd10c9e8), ([(6, 3), (8, 4), (10, 0), (11, 5)], 0x19370a553713713712648e8),
  ([(6, 3), (8, 4), (10, 5), (11, 5)], 0x6888c97b), ([(3, 2), (5, 2), (12, 1), (14, 4)], 0x68889be8),
  ([(6, 5), (7, 4), (8, 4), (13, 3)], 0x688291a8), ([(3, 2), (5, 2), (12, 1), (14, 3)], 0x688c9b9a),
  ([(2, 0), (6, 1), (7, 4), (8, 4)], 0x7091e8), ([(7, 4), (8, 4), (9, 6), (12, 3)], 0xd10d1e8),
  ([(7, 4), (8, 4), (9, 6), (12, 4)], 0xd10d178), ([(7, 4), (8, 4), (9, 6), (12, 2)], 0xd10d1e8),
  ([(2, 1), (6, 1), (7, 4), (8, 4)], 0x34994887a), ([(3, 2), (5, 2), (12, 1), (14, 2)], 0x2e38e38994c3e8),
  ([(3, 2), (5, 2), (12, 1), (14, 1)], 0x22914da2914da2914d8e8),
  ([(2, 5), (6, 1), (7, 4), (8, 4)], 0x36d48949b488e8), ([(2, 6), (6, 1), (7, 4), (8, 4)], 0xd1091e8),
  ([(0, 3), (7, 4), (8, 4), (12, 0)], 0x28b45968b4d1681e8), ([(0, 5), (7, 4), (8, 4), (12, 0)], 0x65c2e354b85c688e8),
  ([(0, 0), (7, 4), (8, 4), (12, 0)], 0x70d1e8), ([(0, 1), (7, 4), (8, 4), (12, 0)], 0x70d1e8),
  ([(0, 2), (7, 4), (8, 4), (12, 0)], 0x145b2d2688e8), ([(0, 4), (7, 4), (8, 4), (12, 0)], 0x3489611e8),
  ([(3, 2), (5, 2), (12, 1), (14, 0)], 0x1894c3e8), ([(3, 4), (5, 2), (12, 1), (15, 5)], 0x344549b96),
  ([(4, 3), (7, 4), (8, 4), (15, 3)], 0x6884519a), ([(4, 1), (7, 4), (8, 4), (15, 3)], 0x688451a8),
  ([(3, 3), (5, 2), (12, 1), (15, 5)], 0x688a9b78), ([(4, 2), (7, 4), (8, 4), (15, 3)], 0x688451a9),
  ([(4, 4), (7, 4), (8, 4), (14, 1)], 0x26594d328a6594d3288e8),
  ([(6, 5), (7, 4), (8, 4), (13, 5)], 0x2da25a45b44b481e8), ([(6, 5), (7, 4), (8, 4), (13, 6)], 0xd1091a8),
  ([(3, 2), (5, 2), (12, 1), (14, 6)], 0xd109be8), ([(6, 5), (7, 4), (8, 4), (13, 4)], 0x688291a8),
  ([(6, 5), (7, 4), (8, 4), (13, 1)], 0x16db6a091a8), ([(6, 5), (7, 4), (8, 4), (13, 2)], 0x688291a8),
  ([(6, 5), (7, 4), (8, 4), (13, 0)], 0x16d225b4896d225b488e8),
  ([(3, 1), (5, 2), (8, 6), (12, 1)], 0x4da6d369b4da6c8e8), ([(0, 4), (8, 4), (11, 0), (15, 3)], 0x68830997),
  ([(6, 3), (7, 4), (8, 4), (10, 3)], 0x688891e8)]
def c0_27 : List (List (ℕ × ℕ) × ℕ) := [
  ([(6, 3), (7, 4), (8, 4), (10, 4)], 0x688891e8), ([(6, 3), (7, 4), (8, 4), (10, 6)], 0xd1091e8),
  ([(6, 3), (7, 4), (8, 4), (10, 0)], 0x18971b54970970971b488e8),
  ([(5, 2), (7, 2), (12, 1), (13, 5)], 0x1b6db105ba7), ([(6, 3), (7, 4), (8, 4), (10, 5)], 0x688c91a7),
  ([(6, 4), (7, 4), (8, 4), (13, 6)], 0xd1091a7), ([(6, 4), (7, 4), (8, 4), (13, 4)], 0x688291a7),
  ([(5, 2), (7, 1), (12, 1), (13, 5)], 0x1b6db105b97), ([(6, 4), (7, 4), (8, 4), (13, 2)], 0x688291a7),
  ([(6, 4), (7, 4), (8, 4), (13, 0)], 0x168b411e8), ([(6, 4), (7, 4), (8, 4), (13, 3)], 0x688291a7),
  ([(0, 4), (8, 4), (11, 0), (15, 2)], 0x688b0997), ([(1, 3), (6, 2), (12, 4), (15, 2)], 0xd11aa99),
  ([(6, 4), (8, 4), (11, 5), (13, 5)], 0x1249230c969), ([(1, 3), (6, 2), (12, 3), (15, 2)], 0x688c6aa7),
  ([(0, 4), (8, 4), (11, 0), (15, 4)], 0x68830997), ([(5, 2), (9, 6), (11, 4), (12, 1)], 0xd10dbe8),
  ([(0, 4), (8, 4), (11, 0), (15, 6)], 0xd110997), ([(5, 2), (9, 6), (11, 3), (12, 1)], 0xd10dbe8),
  ([(0, 4), (8, 4), (11, 0), (15, 5)], 0x68898969), ([(5, 2), (9, 6), (11, 2), (12, 1)], 0xd10db9a),
  ([(0, 6), (5, 2), (11, 0), (12, 1)], 0xd10dbe8), ([(3, 5), (5, 2), (6, 2), (15, 5)], 0x6888d36a),
  ([(1, 1), (2, 2), (5, 2), (9, 6)], 0x1a21e7b), ([(1, 3), (6, 2), (9, 0), (13, 0)], 0x705a89),
  ([(1, 1), (2, 3), (8, 4), (9, 6)], 0x1a20ca9), ([(1, 1), (2, 4), (5, 2), (9, 6)], 0xd1062a7),
  ([(4, 1), (5, 2), (9, 6), (15, 0)], 0xd108b97), ([(4, 3), (5, 2), (9, 6), (15, 0)], 0xd108ba8),
  ([(4, 1), (7, 4), (8, 4), (15, 2)], 0x688c51a8), ([(4, 2), (7, 4), (8, 4), (15, 2)], 0x34446517a),
  ([(4, 4), (7, 4), (8, 4), (14, 3)], 0x688c516a), ([(4, 3), (7, 4), (8, 4), (15, 2)], 0x688c519a),
  ([(4, 2), (7, 4), (8, 4), (15, 0)], 0x2946946946946944b288e8), ([(2, 2), (5, 2), (6, 1), (9, 6)], 0xd10d37b),
  ([(4, 4), (7, 4), (8, 4), (14, 4)], 0x688851e8), ([(4, 4), (7, 4), (8, 4), (14, 5)], 0x6888517b),
  ([(4, 4), (7, 4), (8, 4), (14, 2)], 0x11b281e8), ([(4, 4), (7, 4), (8, 4), (14, 0)], 0x6e38e3853281e8),
  ([(4, 4), (7, 4), (8, 4), (14, 6)], 0xd1051e8)]
def c0_28 : List (List (ℕ × ℕ) × ℕ) := [
  ([(4, 3), (7, 4), (8, 4), (15, 4)], 0x6884519a), ([(4, 1), (7, 4), (8, 4), (15, 4)], 0x688451a8),
  ([(4, 2), (7, 4), (8, 4), (15, 4)], 0x3442651e8), ([(4, 3), (7, 4), (8, 4), (15, 6)], 0xd10519a),
  ([(4, 1), (7, 4), (8, 4), (15, 6)], 0xd1051a8), ([(4, 2), (7, 4), (8, 4), (15, 6)], 0xd1051a9),
  ([(4, 3), (7, 4), (8, 4), (15, 5)], 0x688c519a), ([(4, 1), (7, 4), (8, 4), (15, 5)], 0x688c51a8),
  ([(4, 2), (7, 4), (8, 4), (15, 5)], 0x688c51a9), ([(4, 3), (7, 4), (8, 4), (15, 1)], 0x2653211e8),
  ([(6, 4), (7, 4), (8, 4), (13, 1)], 0x16db6a091a7), ([(6, 3), (7, 4), (8, 4), (10, 2)], 0x68889187),
  ([(0, 4), (5, 1), (9, 6), (15, 0)], 0xd106387), ([(6, 4), (7, 4), (8, 4), (13, 5)], 0x16db6a091a7),
  ([(3, 5), (5, 2), (12, 1), (15, 5)], 0x688a9b97), ([(0, 3), (8, 5), (9, 6), (15, 0)], 0xd117187),
  ([(1, 3), (9, 4), (13, 0), (15, 2)], 0x688aca78), ([(4, 6), (5, 2), (6, 6), (12, 6)], 0x3443e8),
  ([(1, 3), (9, 3), (13, 0), (15, 2)], 0x688aca78), ([(1, 5), (3, 6), (7, 6), (11, 6)], 0x3442e8),
  ([(1, 3), (4, 6), (6, 6), (12, 6)], 0x3442e8), ([(3, 6), (7, 6), (8, 4), (11, 6)], 0x3441e8),
  ([(1, 3), (9, 1), (13, 0), (15, 2)], 0x3445aca78), ([(1, 3), (9, 0), (13, 0), (15, 2)], 0x704a78),
  ([(1, 3), (9, 5), (13, 0), (15, 2)], 0x3445ada78), ([(1, 3), (9, 2), (13, 0), (15, 2)], 0x688a5a78),
  ([(1, 3), (2, 5), (7, 5), (12, 1)], 0x14d345089), ([(1, 3), (6, 5), (9, 6), (13, 0)], 0x1a21345a59),
  ([(1, 3), (2, 4), (6, 1), (15, 2)], 0x344551a68), ([(1, 3), (2, 4), (6, 1), (9, 6)], 0xd109a77),
  ([(0, 3), (1, 3), (12, 0), (15, 6)], 0xd110a97), ([(1, 4), (7, 4), (11, 5), (14, 0)], 0x31c71c71c42e8),
  ([(1, 3), (2, 2), (6, 1), (9, 0)], 0x705ae8), ([(1, 3), (2, 3), (6, 1), (9, 6)], 0xd105aa8),
  ([(1, 3), (4, 3), (9, 6), (15, 0)], 0xd105277), ([(1, 3), (4, 1), (9, 6), (15, 0)], 0xd10d269),
  ([(1, 3), (6, 5), (9, 5), (13, 0)], 0x144b44168b45aa4aadaa5), ([(1, 3), (7, 3), (10, 5), (12, 1)], 0x688c8a86),
  ([(1, 3), (7, 1), (12, 1), (13, 3)], 0x68828a69), ([(1, 3), (2, 0), (7, 5), (12, 1)], 0x708ae8)]
def c0_29 : List (List (ℕ × ℕ) × ℕ) := [
  ([(1, 3), (3, 3), (12, 1), (15, 0)], 0x22d160ae8), ([(1, 3), (3, 4), (12, 1), (15, 0)], 0x2b28a70a699c99650e8),
  ([(1, 3), (3, 2), (12, 1), (14, 1)], 0x24c94c94c94c94c9650e8), ([(1, 3), (9, 6), (11, 2), (12, 1)], 0xd104a96),
  ([(1, 3), (9, 6), (11, 3), (12, 1)], 0xd104ae8), ([(1, 3), (9, 6), (11, 4), (12, 1)], 0xd104ae8),
  ([(0, 3), (1, 3), (11, 0), (12, 1)], 0x16d220ae8), ([(0, 3), (1, 3), (9, 0), (12, 0)], 0x70ca7a),
  ([(0, 4), (8, 5), (13, 0), (15, 0)], 0x16a90daa436a908e8), ([(1, 3), (2, 2), (6, 1), (15, 6)], 0xd111ae8),
  ([(1, 3), (2, 4), (6, 1), (15, 6)], 0xd111ae8), ([(1, 3), (2, 2), (6, 1), (9, 6)], 0xd109a69),
  ([(1, 3), (2, 2), (6, 1), (15, 2)], 0x344551a6a), ([(0, 5), (1, 3), (11, 0), (12, 1)], 0x350d34d514253250e8),
  ([(1, 3), (7, 3), (10, 1), (12, 1)], 0x11151151151151151b450e8), ([(1, 3), (3, 3), (12, 1), (15, 6)], 0xd10ca7a),
  ([(1, 3), (3, 4), (12, 1), (15, 6)], 0xd10ca6a), ([(1, 3), (3, 2), (12, 1), (14, 3)], 0x6888ca69),
  ([(1, 3), (3, 2), (12, 1), (14, 4)], 0x6888cae8), ([(1, 3), (3, 2), (12, 1), (14, 5)], 0x6888caa7),
  ([(1, 3), (3, 2), (12, 1), (14, 2)], 0x4e38e38ca642e8), ([(1, 3), (3, 2), (12, 1), (14, 0)], 0x152642e8),
  ([(1, 3), (3, 2), (12, 1), (14, 6)], 0xd10cae8), ([(1, 3), (3, 5), (12, 1), (15, 6)], 0xd10ca69),
  ([(1, 3), (3, 4), (12, 1), (15, 1)], 0x5655655655655655650e8), ([(1, 3), (7, 2), (12, 1), (13, 3)], 0x68828a68),
  ([(0, 6), (1, 3), (11, 0), (12, 1)], 0xd104ae8), ([(0, 0), (1, 3), (11, 0), (12, 1)], 0x704ae8),
  ([(0, 1), (1, 3), (11, 0), (12, 1)], 0x704ae8), ([(0, 2), (1, 3), (11, 0), (12, 1)], 0x14b130984c6cb250e8),
  ([(0, 4), (1, 3), (11, 0), (12, 1)], 0x5b692242e8), ([(1, 3), (2, 1), (7, 5), (12, 1)], 0x3b6d453450e8),
  ([(1, 3), (2, 6), (7, 5), (12, 1)], 0xd108ae8), ([(1, 3), (7, 3), (10, 2), (12, 1)], 0x68888a68),
  ([(1, 3), (7, 3), (10, 3), (12, 1)], 0x68888ae8), ([(1, 3), (7, 3), (10, 4), (12, 1)], 0x688a8ae8),
  ([(1, 3), (7, 3), (10, 6), (12, 1)], 0xd108ae8), ([(1, 3), (7, 3), (10, 0), (12, 1)], 0xc5a2d345a28b450e8),
  ([(1, 3), (7, 1), (12, 1), (13, 6)], 0xd108a69), ([(1, 3), (7, 1), (12, 1), (13, 5)], 0x16db6a08a69)]
def c0_30 : List (List (ℕ × ℕ) × ℕ) := [
  ([(1, 3), (7, 1), (12, 1), (13, 4)], 0x68828a69), ([(1, 3), (7, 1), (12, 1), (13, 1)], 0x5b6da8225128a7a),
  ([(1, 3), (7, 1), (12, 1), (13, 2)], 0x68828a69), ([(1, 3), (7, 1), (12, 1), (13, 0)], 0x32ca6994532ca699450e8),
  ([(1, 3), (7, 2), (12, 1), (13, 5)], 0x16db6a08a68), ([(1, 3), (7, 2), (12, 1), (13, 4)], 0x68828a68),
  ([(1, 3), (7, 2), (12, 1), (13, 1)], 0x16db6a08a68), ([(1, 3), (7, 2), (12, 1), (13, 6)], 0xd108a68),
  ([(1, 3), (7, 2), (12, 1), (13, 2)], 0x68828a68), ([(1, 3), (7, 2), (12, 1), (13, 0)], 0x329940ae8),
  ([(1, 3), (3, 3), (12, 1), (15, 2)], 0x6888ca7a), ([(1, 3), (6, 2), (12, 1), (15, 2)], 0xd112a89),
  ([(1, 3), (3, 3), (6, 2), (15, 2)], 0x688c5aa7), ([(1, 3), (3, 4), (12, 1), (15, 2)], 0x6888ca6a),
  ([(1, 3), (3, 5), (12, 1), (15, 2)], 0x6888ca69), ([(0, 3), (1, 3), (12, 0), (13, 6)], 0xd110a68),
  ([(0, 3), (5, 2), (12, 0), (15, 6)], 0xd115b8a), ([(1, 3), (6, 2), (9, 6), (11, 2)], 0xd109a69),
  ([(1, 3), (6, 2), (9, 1), (11, 2)], 0x65264a6ca4c94c2e8), ([(1, 3), (6, 2), (9, 4), (11, 2)], 0x688a9a69),
  ([(1, 3), (6, 2), (9, 5), (11, 2)], 0x592d109a69), ([(1, 3), (6, 2), (9, 0), (11, 2)], 0x709ae8),
  ([(1, 3), (6, 2), (9, 2), (11, 2)], 0x688a9a69), ([(1, 3), (6, 2), (9, 3), (11, 2)], 0x688a9a69),
  ([(1, 3), (3, 4), (6, 2), (15, 2)], 0x688c5aa8), ([(1, 3), (3, 5), (6, 2), (15, 2)], 0x688c5a99),
  ([(1, 3), (3, 2), (6, 2), (14, 1)], 0x26896896896896892d0e8), ([(1, 3), (3, 2), (6, 2), (15, 2)], 0x688c5a97),
  ([(1, 3), (6, 2), (7, 1), (13, 6)], 0xd10da99), ([(1, 3), (2, 6), (6, 2), (7, 5)], 0xd10dae8),
  ([(1, 3), (2, 1), (6, 2), (7, 5)], 0x76d48a2596d0e8), ([(1, 3), (2, 5), (6, 2), (7, 5)], 0x1b6d4996d0e8),
  ([(1, 3), (2, 0), (6, 2), (7, 5)], 0x70dae8), ([(1, 3), (6, 2), (7, 2), (13, 6)], 0xd10da8a),
  ([(1, 3), (6, 2), (7, 3), (10, 1)], 0x11b51b51b51b51b5096d0e8), ([(1, 3), (2, 3), (6, 1), (13, 6)], 0xd111ae8),
  ([(1, 3), (6, 2), (7, 3), (10, 2)], 0x688ada97), ([(1, 3), (6, 2), (7, 3), (10, 3)], 0x6888dae8),
  ([(1, 3), (6, 2), (7, 3), (10, 4)], 0x6888dae8), ([(1, 3), (6, 2), (7, 3), (10, 6)], 0xd10dae8)]
def c0_31 : List (List (ℕ × ℕ) × ℕ) := [
  ([(1, 3), (6, 2), (7, 3), (10, 0)], 0xc496d0e8), ([(1, 3), (6, 2), (7, 3), (10, 5)], 0x6888da99),
  ([(1, 3), (6, 2), (9, 6), (11, 3)], 0xd109ae8), ([(1, 3), (6, 2), (9, 6), (11, 4)], 0xd109ae8),
  ([(0, 5), (1, 3), (6, 2), (11, 0)], 0x36594d0e8), ([(0, 6), (1, 3), (6, 2), (11, 0)], 0xd109ae8),
  ([(0, 0), (1, 3), (6, 2), (11, 0)], 0x709ae8), ([(0, 1), (1, 3), (6, 2), (11, 0)], 0x709ae8),
  ([(0, 2), (1, 3), (6, 2), (11, 0)], 0x14e271389c4d14d0e8), ([(0, 3), (1, 3), (6, 2), (11, 0)], 0x26c941ae8),
  ([(1, 3), (3, 3), (6, 2), (15, 6)], 0xd105aa7), ([(1, 3), (3, 3), (6, 2), (15, 0)], 0x345a21ae8),
  ([(1, 3), (3, 4), (6, 2), (15, 6)], 0xd105aa8), ([(1, 3), (3, 4), (6, 2), (15, 1)], 0x568e45c2d568e45c2d0e8),
  ([(1, 3), (3, 4), (6, 2), (15, 0)], 0x568e45c2d0e8), ([(1, 3), (3, 5), (6, 2), (15, 6)], 0xd105a99),
  ([(1, 3), (3, 2), (6, 2), (14, 3)], 0x688a5a96), ([(1, 3), (3, 2), (6, 2), (14, 4)], 0x68885ae8),
  ([(1, 3), (3, 2), (6, 2), (14, 5)], 0x688a5a7a), ([(1, 3), (3, 2), (6, 2), (14, 2)], 0x4e38e385a2c2e8),
  ([(1, 3), (3, 2), (6, 2), (14, 0)], 0x1522c2e8), ([(1, 3), (3, 2), (6, 2), (14, 6)], 0xd105ae8),
  ([(1, 3), (6, 2), (7, 1), (13, 2)], 0x6882da99), ([(1, 3), (6, 2), (7, 1), (13, 0)], 0x325948a6d325948a6d0e8),
  ([(1, 3), (6, 2), (7, 1), (13, 5)], 0x1249230da99), ([(1, 3), (6, 2), (7, 1), (13, 1)], 0x29325365264a6c2e8),
  ([(1, 3), (6, 2), (7, 2), (13, 2)], 0x6882da8a), ([(1, 3), (6, 2), (7, 2), (13, 0)], 0x14ca61ae8),
  ([(1, 3), (6, 2), (7, 2), (13, 5)], 0x1249230da8a), ([(1, 3), (6, 2), (7, 2), (13, 1)], 0x1249230da8a),
  ([(1, 3), (6, 2), (9, 1), (11, 3)], 0x1b68b6d94c2e8), ([(1, 3), (6, 2), (9, 4), (11, 3)], 0x68829aa8),
  ([(1, 3), (6, 2), (9, 5), (11, 3)], 0x4b25a08969ae8), ([(1, 3), (6, 2), (9, 0), (11, 3)], 0x709ae8),
  ([(1, 3), (6, 2), (9, 2), (11, 3)], 0x688a9ae8), ([(1, 3), (6, 2), (9, 3), (11, 3)], 0x688a9ae8),
  ([(1, 3), (6, 2), (9, 1), (11, 4)], 0x25165064a6492db69ae8), ([(1, 3), (6, 2), (9, 4), (11, 4)], 0x68829aa8),
  ([(1, 3), (6, 2), (9, 5), (11, 4)], 0xcb2d109ae8), ([(1, 3), (6, 2), (9, 0), (11, 4)], 0x709ae8)]
def c0_32 : List (List (ℕ × ℕ) × ℕ) := [
  ([(1, 3), (6, 2), (9, 2), (11, 4)], 0x68869a8a), ([(1, 3), (6, 2), (9, 3), (11, 4)], 0x688a9ae8),
  ([(1, 3), (2, 3), (6, 1), (9, 1)], 0x9a4d105aa8), ([(0, 3), (5, 2), (12, 0), (15, 2)], 0x68895b8a),
  ([(0, 3), (5, 2), (12, 0), (15, 3)], 0x68851ba7), ([(0, 3), (5, 2), (12, 0), (15, 4)], 0x68851ba7),
  ([(0, 3), (5, 2), (12, 0), (15, 5)], 0x68895b8a), ([(1, 3), (6, 5), (9, 4), (13, 0)], 0x68895a59),
  ([(1, 3), (6, 5), (9, 2), (13, 0)], 0x170b45a39168b55a2d0e8), ([(1, 3), (6, 5), (9, 3), (13, 0)], 0xd110b45a59),
  ([(1, 3), (2, 3), (6, 1), (9, 4)], 0x688c5aa8), ([(1, 3), (2, 3), (6, 1), (9, 0)], 0x705ae8),
  ([(1, 3), (2, 3), (6, 1), (9, 2)], 0x688c5aa8), ([(0, 3), (5, 1), (13, 0), (15, 1)], 0x169916c64321918e8),
  ([(1, 3), (2, 3), (6, 1), (9, 3)], 0x688c5aa8), ([(1, 3), (3, 5), (6, 2), (15, 0)], 0x168b45a2d0e8),
  ([(3, 3), (5, 2), (6, 2), (15, 6)], 0xd10d37b), ([(0, 3), (5, 1), (13, 0), (15, 0)], 0x2d903e8),
  ([(4, 1), (5, 2), (6, 2), (9, 6)], 0x1a22397), ([(0, 4), (1, 5), (11, 0), (15, 5)], 0x688d5a99),
  ([(5, 2), (6, 2), (12, 1), (14, 5)], 0xd11b378), ([(3, 5), (5, 2), (6, 2), (15, 4)], 0x6882d36a),
  ([(5, 2), (6, 2), (12, 1), (15, 2)], 0xd11338a), ([(3, 5), (5, 2), (12, 1), (15, 6)], 0xd109b97),
  ([(3, 4), (5, 2), (12, 1), (15, 4)], 0x688c9b89), ([(2, 5), (5, 2), (6, 2), (7, 5)], 0x148b48b499498e8),
  ([(0, 5), (5, 2), (6, 2), (11, 0)], 0x36524c92988b), ([(1, 5), (7, 4), (9, 1), (13, 0)], 0xd34d108a89),
  ([(0, 4), (5, 2), (6, 2), (11, 0)], 0x6ca65265325328378), ([(5, 2), (6, 2), (7, 3), (10, 5)], 0x68889399),
  ([(0, 3), (5, 2), (6, 2), (11, 0)], 0x16d2213e8), ([(3, 5), (5, 2), (6, 2), (15, 6)], 0xd10d36a),
  ([(3, 4), (5, 2), (6, 2), (15, 5)], 0x34446d35b), ([(0, 2), (5, 2), (6, 2), (11, 0)], 0x29c67271389c29897),
  ([(0, 1), (5, 2), (6, 2), (11, 0)], 0x7053e8), ([(0, 0), (5, 2), (6, 2), (11, 0)], 0x7053e8),
  ([(3, 4), (5, 2), (6, 2), (15, 4)], 0x6882d36b), ([(3, 4), (5, 2), (6, 2), (15, 3)], 0x34422d3e8),
  ([(3, 4), (5, 2), (6, 2), (15, 2)], 0x6888d36b), ([(3, 4), (5, 2), (6, 2), (15, 1)], 0x2b4eb4eb4eb4eb4d9698e8)]
def c0_33 : List (List (ℕ × ℕ) × ℕ) := [
  ([(3, 4), (5, 2), (6, 2), (15, 6)], 0xd10d36b), ([(3, 3), (5, 2), (6, 2), (15, 5)], 0x6888d37b),
  ([(3, 3), (5, 2), (6, 2), (15, 3)], 0x6882d37b), ([(3, 3), (5, 2), (6, 2), (15, 2)], 0x6888d37b),
  ([(3, 3), (5, 2), (6, 2), (15, 0)], 0x22d1613e8), ([(3, 2), (5, 2), (6, 2), (14, 5)], 0x6888d3a8),
  ([(5, 2), (7, 1), (12, 1), (13, 6)], 0xd105b97), ([(5, 2), (7, 2), (12, 1), (13, 6)], 0xd105ba7),
  ([(5, 2), (7, 3), (10, 6), (12, 1)], 0xd105be8), ([(2, 6), (5, 2), (7, 5), (12, 1)], 0xd105be8),
  ([(3, 3), (5, 2), (12, 1), (15, 3)], 0x68829b78), ([(3, 3), (5, 2), (12, 1), (15, 4)], 0x68829b78),
  ([(3, 4), (5, 2), (12, 1), (15, 2)], 0x344469b9a), ([(3, 4), (5, 2), (12, 1), (15, 3)], 0x688c9be8),
  ([(3, 2), (5, 2), (6, 2), (14, 1)], 0x245169a45169a451698e8), ([(3, 2), (5, 2), (6, 2), (14, 3)], 0x688ad397),
  ([(3, 2), (5, 2), (6, 2), (14, 4)], 0x6888d3e8), ([(3, 2), (5, 2), (6, 2), (14, 2)], 0x2e38e38d1683e8),
  ([(3, 2), (5, 2), (6, 2), (14, 0)], 0x189683e8), ([(3, 2), (5, 2), (6, 2), (14, 6)], 0xd10d3e8),
  ([(3, 3), (5, 2), (6, 2), (15, 4)], 0x6882d37b), ([(5, 2), (6, 2), (7, 1), (13, 4)], 0x6882936a),
  ([(5, 2), (6, 2), (7, 1), (13, 3)], 0x6882936a), ([(5, 2), (6, 2), (7, 1), (13, 2)], 0x6882936a),
  ([(5, 2), (6, 2), (7, 2), (13, 1)], 0x16db6a09369), ([(5, 2), (6, 2), (7, 1), (13, 1)], 0x64a6ca4c94d9483e8),
  ([(5, 2), (6, 2), (7, 1), (13, 6)], 0xd10936a), ([(5, 2), (6, 2), (7, 3), (10, 1)], 0x112712712712712709498e8),
  ([(5, 2), (6, 2), (7, 3), (10, 2)], 0x688c938a), ([(5, 2), (6, 2), (7, 3), (10, 3)], 0x688893e8),
  ([(5, 2), (6, 2), (7, 3), (10, 4)], 0x688893e8), ([(5, 2), (6, 2), (7, 3), (10, 0)], 0xc49498e8),
  ([(2, 1), (5, 2), (6, 2), (7, 5)], 0x76d49b489498e8), ([(2, 0), (5, 2), (6, 2), (7, 5)], 0x7093e8),
  ([(3, 2), (5, 2), (12, 1), (14, 5)], 0x688a9b7b), ([(5, 2), (7, 1), (12, 1), (13, 1)], 0x36db620b65b87),
  ([(5, 2), (7, 1), (12, 1), (13, 3)], 0x68845b97), ([(5, 2), (7, 1), (12, 1), (13, 4)], 0x68845b97),
  ([(5, 2), (7, 2), (12, 1), (13, 0)], 0x265321be8), ([(5, 2), (7, 2), (12, 1), (13, 2)], 0x68845ba7)]
def c0_34 : List (List (ℕ × ℕ) × ℕ) := [
  ([(5, 2), (7, 2), (12, 1), (13, 3)], 0x68845ba7), ([(5, 2), (7, 2), (12, 1), (13, 4)], 0x68845ba7),
  ([(5, 2), (7, 3), (10, 0), (12, 1)], 0xc8b68a2da25a2d8e8),
  ([(5, 2), (7, 3), (10, 1), (12, 1)], 0x10b70b70b70b70b7122d8e8), ([(5, 2), (7, 3), (10, 2), (12, 1)], 0x688a5ba7),
  ([(5, 2), (7, 3), (10, 3), (12, 1)], 0x68885be8), ([(5, 2), (7, 3), (10, 4), (12, 1)], 0x68885be8),
  ([(2, 5), (5, 2), (7, 5), (12, 1)], 0x1a8952325d4da2d8e8), ([(3, 5), (5, 2), (12, 1), (15, 4)], 0x68829b97),
  ([(3, 5), (5, 2), (12, 1), (15, 3)], 0x68829b97), ([(4, 4), (8, 4), (11, 5), (14, 0)], 0x6e38e388b441e8),
  ([(2, 3), (5, 2), (7, 5), (9, 6), (12, 1)], 0x68845b87), ([(3, 5), (5, 2), (9, 6), (12, 1), (15, 1)], 0x68829b97),
  ([(5, 2), (7, 1), (9, 6), (12, 1), (13, 0)], 0x68845b97), ([(2, 3), (5, 2), (6, 2), (7, 5), (9, 6)], 0x6886936b),
  ([(2, 4), (5, 2), (6, 2), (7, 5), (9, 6)], 0x688293a8), ([(2, 2), (5, 2), (6, 2), (7, 5), (9, 6)], 0x6886937b),
  ([(3, 5), (5, 2), (6, 2), (9, 6), (15, 1)], 0x6884d36a), ([(3, 3), (5, 2), (9, 6), (12, 1), (15, 1)], 0x68829b78),
  ([(3, 3), (5, 2), (6, 2), (9, 6), (15, 1)], 0x6882d37b), ([(3, 5), (5, 2), (6, 2), (9, 6), (15, 0)], 0x6884d36a),
  ([(1, 5), (2, 3), (6, 1), (7, 4), (9, 1)], 0x4a6d94916da20a67),
  ([(1, 5), (2, 4), (6, 1), (7, 4), (9, 6)], 0x68844aa7), ([(1, 3), (2, 3), (6, 2), (7, 5), (9, 3)], 0x34462daa8),
  ([(1, 3), (2, 3), (6, 2), (7, 5), (13, 1)], 0x5b6da828da69),
  ([(1, 3), (2, 3), (6, 2), (7, 5), (9, 2)], 0x34462daa8), ([(1, 3), (2, 3), (6, 2), (7, 5), (13, 2)], 0x34448dae8),
  ([(1, 3), (2, 3), (6, 2), (7, 5), (9, 0)], 0x382dae8), ([(1, 3), (2, 3), (6, 2), (7, 5), (13, 5)], 0x6db6c418da99),
  ([(1, 3), (2, 3), (6, 2), (7, 5), (9, 4)], 0x34462daa8), ([(1, 3), (2, 2), (6, 2), (7, 5), (9, 0)], 0x382dae8),
  ([(1, 3), (3, 5), (6, 2), (9, 6), (15, 1)], 0x68865a99), ([(0, 3), (5, 2), (9, 6), (12, 0), (15, 0)], 0x688d1ba7),
  ([(0, 3), (1, 3), (9, 6), (12, 0), (15, 0)], 0x688d0a97), ([(0, 3), (1, 3), (9, 6), (12, 0), (15, 1)], 0x68838a68),
  ([(1, 3), (4, 6), (6, 5), (9, 1), (12, 6)], 0x1b442e8), ([(1, 3), (2, 3), (6, 2), (7, 5), (13, 0)], 0x34890dab5),
  ([(1, 3), (2, 3), (6, 2), (7, 5), (9, 1)], 0x1b2924c925a4916c2e8),
  ([(1, 3), (2, 3), (6, 2), (7, 5), (9, 6)], 0x6884da68), ([(1, 3), (2, 4), (6, 2), (7, 5), (9, 6)], 0x6884da77)]
def c0_35 : List (List (ℕ × ℕ) × ℕ) := [
  ([(1, 3), (2, 4), (6, 2), (7, 5), (15, 6)], 0x6888dae8), ([(1, 3), (2, 2), (6, 2), (7, 5), (9, 6)], 0x6884da69),
  ([(1, 3), (2, 2), (6, 2), (7, 5), (15, 6)], 0x6888dae8), ([(1, 3), (3, 3), (6, 2), (9, 6), (15, 1)], 0x68845aa7),
  ([(1, 3), (2, 4), (6, 2), (7, 5), (15, 2)], 0x1a2318daa8), ([(1, 3), (2, 3), (6, 2), (7, 5), (13, 6)], 0x6888dae8),
  ([(1, 3), (2, 2), (6, 2), (7, 5), (15, 2)], 0x34468daa7),
  ([(1, 3), (6, 2), (7, 1), (9, 1), (12, 6)], 0x1b6da6db642e8),
  ([(1, 3), (3, 6), (6, 2), (7, 6), (11, 6)], 0x1a21ae8), ([(1, 3), (2, 4), (7, 5), (9, 6), (12, 1)], 0x68868a69),
  ([(1, 3), (2, 3), (7, 5), (9, 6), (12, 1)], 0x68868a6a), ([(1, 3), (2, 2), (7, 5), (9, 6), (12, 1)], 0x68868a7a),
  ([(1, 3), (3, 3), (9, 6), (12, 1), (15, 1)], 0x6882ca7a), ([(1, 3), (3, 5), (9, 6), (12, 1), (15, 1)], 0x6884ca69),
  ([(1, 3), (3, 6), (4, 6), (11, 5), (12, 1)], 0x1164268), ([(1, 3), (3, 5), (9, 6), (12, 1), (15, 0)], 0x6884ca69),
  ([(1, 3), (3, 6), (7, 6), (11, 6), (12, 1)], 0x1a20ae8), ([(1, 3), (4, 6), (6, 2), (7, 4), (12, 6)], 0x1b442e8),
  ([(0, 4), (1, 4), (11, 0), (14, 0), (15, 6)], 0x68888a97), ([(1, 4), (7, 1), (9, 6), (11, 5), (14, 0)], 0xd111a89),
  ([(3, 6), (5, 2), (7, 6), (11, 6), (12, 1)], 0x1a21be8), ([(4, 6), (5, 2), (6, 6), (11, 5), (12, 1)], 0x1b443e8),
  ([(2, 2), (5, 2), (7, 5), (9, 6), (12, 1)], 0x68845b78), ([(0, 4), (1, 4), (11, 0), (14, 2), (15, 6)], 0x688aeaa7),
  ([(4, 2), (7, 4), (8, 4), (9, 6), (15, 1)], 0x3442251a8),
  ([(4, 1), (7, 4), (8, 4), (9, 6), (15, 1)], 0x688451651b8),
  ([(4, 1), (7, 4), (8, 4), (9, 6), (15, 0)], 0x688451a8), ([(6, 6), (7, 6), (8, 4), (11, 5), (12, 1)], 0x11641e8),
  ([(4, 3), (7, 4), (8, 4), (9, 6), (15, 0)], 0x6884519a), ([(1, 3), (3, 6), (4, 6), (6, 2), (7, 4)], 0x19682e8),
  ([(0, 4), (8, 4), (9, 6), (11, 0), (15, 0)], 0x6887498a), ([(2, 4), (6, 1), (7, 4), (8, 4), (9, 6)], 0x6882919a),
  ([(2, 3), (6, 1), (7, 4), (8, 4), (9, 6)], 0x688291a9), ([(2, 2), (6, 1), (7, 4), (8, 4), (9, 6)], 0x688291a8),
  ([(3, 6), (6, 2), (7, 4), (8, 4), (11, 6)], 0x1a441e8),
  ([(6, 5), (8, 4), (9, 6), (11, 5), (13, 0)], 0x6884c92c92c997),
  ([(3, 6), (4, 6), (8, 4), (11, 5), (12, 1)], 0x1944169), ([(4, 1), (8, 4), (9, 6), (11, 5), (15, 0)], 0x68868978),
  ([(3, 4), (5, 2), (6, 2), (9, 6), (15, 0)], 0x34426d36a), ([(2, 4), (6, 1), (8, 4), (9, 6), (11, 5)], 0x6882c97b)]
def c0_36 : List (List (ℕ × ℕ) × ℕ) := [
  ([(2, 3), (6, 1), (8, 4), (9, 6), (11, 5)], 0x6884c987), ([(2, 2), (6, 1), (8, 4), (9, 6), (11, 5)], 0x6882c99a),
  ([(0, 4), (8, 4), (9, 6), (11, 0), (15, 1)], 0x68870997), ([(4, 6), (6, 6), (7, 4), (8, 4), (12, 6)], 0x1a211e8),
  ([(4, 6), (6, 6), (8, 4), (11, 5), (12, 6)], 0x1a209e8), ([(0, 4), (1, 5), (9, 6), (11, 0), (15, 1)], 0x68871aa6),
  ([(3, 6), (7, 2), (8, 4), (11, 6), (15, 0)], 0x1a441e8), ([(2, 4), (5, 2), (7, 5), (9, 6), (12, 1)], 0x68845b97),
  ([(1, 5), (4, 1), (9, 6), (11, 5), (15, 1)], 0x68845a65ab6),
  ([(1, 4), (7, 2), (11, 5), (14, 0), (15, 0)], 0x7237233b17233b156928289),
  ([(0, 4), (1, 5), (9, 6), (11, 0), (15, 0)], 0x68831aa6), ([(1, 4), (4, 3), (9, 6), (14, 0), (15, 0)], 0x6882aa96),
  ([(1, 5), (3, 6), (7, 1), (9, 5), (11, 6)], 0x1a24289), ([(1, 5), (4, 1), (9, 6), (11, 5), (15, 0)], 0x68845aa7),
  ([(1, 5), (3, 6), (4, 6), (11, 5), (12, 1)], 0x19682a7), ([(1, 5), (2, 3), (6, 1), (9, 6), (11, 5)], 0x68869a68),
  ([(1, 5), (2, 2), (6, 1), (9, 6), (11, 5)], 0x68829aa7), ([(1, 5), (2, 4), (6, 1), (9, 6), (11, 5)], 0x68829a99),
  ([(1, 5), (4, 6), (6, 6), (11, 5), (12, 6)], 0x1a21ae8), ([(1, 5), (4, 3), (9, 6), (11, 5), (15, 0)], 0x68845a99),
  ([(4, 3), (8, 4), (9, 6), (11, 5), (15, 0)], 0x68828997), ([(1, 5), (4, 1), (7, 4), (9, 6), (15, 0)], 0x6882ca7a),
  ([(1, 5), (4, 3), (7, 4), (9, 6), (15, 0)], 0x6882ca69), ([(1, 5), (2, 2), (6, 1), (7, 4), (9, 6)], 0x68844a96),
  ([(1, 5), (2, 3), (6, 1), (7, 4), (9, 6)], 0x68844aa6), ([(1, 5), (2, 3), (6, 1), (7, 4), (9, 4)], 0x344544aa6),
  ([(1, 5), (2, 3), (6, 1), (7, 4), (9, 3)], 0x344544aa6), ([(1, 5), (2, 3), (6, 1), (7, 4), (13, 6)], 0x688c4ae8),
  ([(1, 5), (2, 2), (6, 1), (7, 4), (15, 5)], 0x1a22ac4aa6),
  ([(1, 5), (2, 4), (6, 1), (7, 4), (15, 5)], 0x1a22ac4aa8), ([(1, 5), (2, 2), (6, 1), (7, 4), (15, 6)], 0x688c4ae8),
  ([(1, 5), (2, 3), (6, 1), (7, 4), (9, 2)], 0x344464a6a), ([(1, 5), (2, 4), (6, 1), (7, 4), (15, 6)], 0x688c4ae8),
  ([(4, 6), (5, 2), (6, 4), (12, 6), (15, 1)], 0x1a443a7), ([(1, 3), (3, 6), (6, 2), (7, 4), (11, 6)], 0x1a2c2e8),
  ([(0, 3), (5, 2), (9, 6), (12, 0), (15, 1)], 0x68879b78), ([(1, 5), (2, 3), (6, 1), (7, 4), (9, 0)], 0x3844ae8),
  ([(1, 5), (2, 4), (6, 1), (7, 4), (9, 0)], 0x3844ae8), ([(1, 5), (2, 2), (6, 1), (7, 4), (9, 0)], 0x3844ae8),
  ([(1, 5), (4, 6), (6, 6), (7, 4), (12, 6)], 0x1a20ae8)]
def c0_37 : List (List (ℕ × ℕ) × ℕ) := [
  ([(1, 5), (4, 6), (6, 2), (7, 4), (12, 6)], 0xb442e8), ([(3, 6), (5, 2), (6, 2), (7, 6), (11, 6)], 0x1a213e8),
  ([(0, 3), (1, 4), (12, 0), (14, 0), (15, 6)], 0x688a6a69),
  ([(1, 4), (3, 5), (9, 6), (14, 0), (15, 1)], 0x688292a7), ([(4, 6), (5, 2), (6, 2), (7, 4), (12, 6)], 0x1a44389),
  ([(1, 4), (4, 1), (9, 6), (14, 0), (15, 0)], 0x6882e27a), ([(1, 4), (2, 3), (7, 5), (9, 6), (14, 0)], 0x6882ca8a),
  ([(1, 4), (2, 4), (7, 5), (9, 6), (14, 0)], 0x6884ca96), ([(1, 4), (2, 2), (7, 5), (9, 6), (14, 0)], 0x6882ca99),
  ([(1, 4), (4, 6), (6, 6), (12, 6), (14, 0)], 0x1a222e8), ([(1, 4), (2, 3), (6, 1), (9, 6), (14, 0)], 0x6884ea86),
  ([(1, 4), (2, 4), (6, 1), (9, 6), (14, 0)], 0x6884ea96), ([(1, 4), (2, 2), (6, 1), (9, 6), (14, 0)], 0x6886b269),
  ([(1, 4), (3, 6), (7, 6), (11, 6), (14, 0)], 0x1a20ae8),
  ([(1, 5), (2, 3), (6, 1), (7, 4), (9, 5)], 0x1248b6d94926492d049264a87),
  ([(1, 4), (3, 3), (9, 6), (14, 0), (15, 1)], 0x68844a99), ([(1, 4), (3, 5), (9, 6), (14, 2), (15, 1)], 0x6884e269),
  ([(1, 4), (3, 3), (9, 6), (14, 2), (15, 1)], 0x688472a7),
  ([(0, 3), (1, 4), (12, 0), (14, 2), (15, 6)], 0x688a527a), ([(1, 4), (2, 3), (7, 5), (9, 6), (14, 2)], 0x6884f268),
  ([(1, 4), (2, 4), (7, 5), (9, 6), (14, 2)], 0x68866a7a), ([(1, 4), (2, 2), (7, 5), (9, 6), (14, 2)], 0x6882a296),
  ([(1, 4), (3, 6), (7, 6), (11, 6), (14, 2)], 0x1a22ae8), ([(1, 4), (4, 3), (9, 6), (14, 2), (15, 0)], 0x68844aa7),
  ([(1, 4), (4, 1), (9, 6), (14, 2), (15, 0)], 0x68844a96), ([(1, 4), (2, 3), (6, 1), (9, 6), (14, 2)], 0x68828aa6),
  ([(1, 4), (2, 4), (6, 1), (9, 6), (14, 2)], 0x68828aa7), ([(1, 4), (2, 2), (6, 1), (9, 6), (14, 2)], 0x68865a99),
  ([(1, 4), (4, 6), (6, 6), (12, 6), (14, 2)], 0x1a20ae8),
  ([(0, 3), (1, 4), (9, 6), (12, 0), (14, 2), (15, 1)], 0x344285297),
  ([(0, 4), (1, 4), (9, 6), (11, 0), (14, 2), (15, 0)], 0x3442ab2a8),
  ([(1, 4), (4, 6), (6, 2), (7, 4), (12, 6), (14, 2)], 0xda2127a),
  ([(1, 4), (3, 6), (4, 6), (11, 5), (12, 1), (14, 0)], 0x9a20ae8),
  ([(1, 4), (3, 6), (7, 2), (11, 6), (14, 0), (15, 0)], 0xda20ae8),
  ([(1, 4), (3, 6), (6, 2), (7, 4), (11, 6), (14, 0)], 0xda20ae8),
  ([(0, 3), (1, 4), (9, 6), (12, 0), (14, 0), (15, 0)], 0x3442aa26a),
  ([(0, 4), (1, 4), (9, 6), (11, 0), (14, 0), (15, 0)], 0x3442cd278),
  ([(0, 3), (1, 4), (9, 6), (12, 0), (14, 0), (15, 1)], 0x34428a299),
  ([(0, 4), (1, 4), (9, 6), (11, 0), (14, 0), (15, 1)], 0x344388a97),
  ([(1, 3), (3, 6), (6, 2), (7, 2), (11, 6), (15, 0)], 0xda21a97)]
def c0_38 : List (List (ℕ × ℕ) × ℕ) := [
  ([(0, 4), (1, 4), (9, 6), (11, 0), (14, 2), (15, 1)], 0x3442ab2a8),
  ([(1, 4), (3, 6), (7, 2), (11, 6), (14, 2), (15, 0)], 0xd2222e8),
  ([(1, 4), (3, 6), (4, 6), (11, 5), (12, 1), (14, 2)], 0xd320a86),
  ([(0, 3), (1, 4), (9, 6), (12, 0), (14, 2), (15, 0)], 0x3445c5268),
  ([(1, 3), (3, 6), (7, 2), (11, 6), (12, 1), (15, 0)], 0xd220ae8),
  ([(1, 5), (4, 6), (6, 4), (7, 4), (12, 6), (15, 1)], 0xd120ae8)]
def c0 : List (List (List (ℕ × ℕ) × ℕ)) := [c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7, c0_8, c0_9, c0_10,
  c0_11, c0_12, c0_13, c0_14, c0_15, c0_16, c0_17, c0_18, c0_19, c0_20, c0_21, c0_22, c0_23, c0_24, c0_25, c0_26,
  c0_27, c0_28, c0_29, c0_30, c0_31, c0_32, c0_33, c0_34, c0_35, c0_36, c0_37, c0_38]

def m1 : List ℕ := [
  0x400000000000000000000010000100000000000000000000004000008000000000000000000000400004000000000000000000000040000800000000000000000000001000000004000000000000000000200000400000000000000000000040000020000000000000000000004000080000000000000000000000400000200000000000000000000010000000080000000000000000002000000002000000000000000000200000000100000000000000000020000000008000000000000000002000000020000000000000000000200004000000000000000000000010000200000000000000000000001000010000000000000000000000100000800000000000000000000010000200000000000000000000004000000010000000000000000000200000000000000000000000000080000000000000000000000000010000000000000000000000000000080000000000000000000000000004000]

def t1 : List ℕ := [
  0x120260801281504e0981102101e0680a01e0460740e01b01a0900c81802e0581401f01e04408002]

def c1_0 : List (List (ℕ × ℕ) × ℕ) := [
  ([(2, 0)], 0x0), ([(2, 1)], 0xb6db50e8), ([(2, 6)], 0x688e8), ([(2, 5)], 0xb6db50e8),
  ([(2, 3), (13, 5)], 0x6db6c45a8), ([(2, 4), (15, 4)], 0x1a22de8), ([(2, 2), (15, 2)], 0x1a22569),
  ([(2, 2), (15, 3)], 0x1a22de8), ([(2, 2), (15, 4)], 0x1a22de8), ([(2, 2), (15, 5)], 0xd118da8),
  ([(2, 3), (13, 6)], 0x3445e8), ([(2, 3), (13, 0)], 0x1b448e8), ([(2, 3), (13, 1)], 0x2492461d69),
  ([(2, 3), (13, 2)], 0x1a22de8), ([(2, 3), (13, 4)], 0x1a22de8), ([(2, 2), (15, 0)], 0x1b448e8),
  ([(2, 4), (15, 6)], 0x3445e8), ([(2, 4), (15, 0)], 0x2db6db6db50e8), ([(2, 4), (15, 1)], 0x1b448e8),
  ([(2, 3), (13, 3)], 0x1a22de8), ([(2, 2), (15, 6)], 0x3445e8), ([(2, 4), (15, 5)], 0xd118d8a),
  ([(2, 4), (15, 2)], 0x1a22577), ([(2, 4), (15, 3)], 0x1a22de8), ([(2, 2), (15, 1)], 0x2db6db6db50e8)]
def c1 : List (List (List (ℕ × ℕ) × ℕ)) := [c1_0]

/-- The test of the second list: only cycles, and the set "entry `2` has the value `0`", see `lost_push`. -/
def gd1 (l : List (ℕ × ℕ)) (c : ℕ) : Bool := match c with
  | 0 => match l with
    | [(2, 0)] => true
    | _ => false
  | c => good false st3 l c

theorem rows0 : rowsOk (good true bt) m0 c0 = true := by decide +kernel
theorem tree0 : (tre m0 t0 17 0 0).isSome = true := by decide +kernel
theorem rows1 : rowsOk gd1 m1 c1 = true := by decide +kernel
theorem tree1 : (tre m1 t1 17 0 0).isSome = true := by decide +kernel

/-- If each listed set of entries is excluded, there is a contradiction. -/
theorem tree_false {G : Node → Node → Option (ZMod 6)} {gd : List (ℕ × ℕ) → ℕ → Bool} {Ms Ts : List ℕ}
    {l : List (List (List (ℕ × ℕ) × ℕ))} (h1 : rowsOk gd Ms l = true) (h2 : (tre Ms Ts 17 0 0).isSome = true)
    (h : ∀ l c, Val G (l.map fun e => (kk e.1, e.2)) → gd l c = true → False) : False := by
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 h2
  refine tre_sound (G := G) (rowsOk_sound (P := fun m => ¬ Sat G m) (fun m l c hl hg hS => h l c ?_ hg) Ms l h1)
    17 0 0 hj fun i v _ hb => ?_
  · intro e he
    obtain ⟨e, he', rfl⟩ := List.mem_map.1 he
    exact hS _ _ (hl e he').1 (hl e he').2
  · rw [Nat.zero_testBit] at hb; cases hb

section
variable {rule : View 1 → Option (Fin 1) × Silbot.Action} {A : Area} {v : Node} {g : ZMod 6} {π : Fin 3 → Fin 3}

/-- **From the bent start** each decision without compass is defeated by one of the schedules, or a clash is reached. -/
theorem bent_lost (hf : Free rule) (hA : ∀ p, Hex 4 p → Dp A (Tr v g p)) (hπ : π ∈ perms) :
    ∃ b, Hex 6 b ∧ (∀ i, gt bt i ≠ b) ∧ (Lost rule A (Tr v g b) (cn (uu v g π bt)) ∨
      true = true ∧ ∃ L, Clash rule A K0 (rn rule A K0 (Tr v g b) (cn (uu v g π bt)) L)) := by
  by_contra hcon
  exact tree_false (G := G rule) rows0 tree0 fun l c hT hg =>
    hcon (good_sound (gs_of hf) hA hπ (by decide) (by decide) hT hg)

/-- **From the straight start** each decision without compass is defeated. -/
theorem straight_lost (hf : Free rule) (hA : ∀ p, Hex 4 p → Dp A (Tr v g p)) (hπ : π ∈ perms) :
    ∃ b, Hex 6 b ∧ (∀ i, gt st3 i ≠ b) ∧ (Lost rule A (Tr v g b) (cn (uu v g π st3)) ∨
      false = true ∧ ∃ L, Clash rule A K0 (rn rule A K0 (Tr v g b) (cn (uu v g π st3)) L)) := by
  by_contra hcon
  refine tree_false (G := G rule) rows1 tree1 fun l c hT hg => hcon ?_
  unfold gd1 at hg
  split at hg
  · split at hg
    · exact ⟨(6, 0), by decide, by decide, Or.inl (lost_push hf hA hπ (hT (8, 0) (List.mem_map.2 ⟨(2, 0), by simp, rfl⟩)))⟩
    · cases hg
  · exact good_sound (gs_of hf) hA hπ (by decide) (by decide) hT hg

end

end OneColourTwo

/-! ## The theorems -/

open OneColourTwo OneColourBent OneColourReached OneColourSchedules OneColourProximity Fresh OneColourFixedOpp in
/-- **The rule reaches a clash in the instance `w`**: for some rotations and some list of looks and moves, in which two
particles can look before they move, some particle then wants to expand to the node of a living fellow. -/
def ReachesClash (rule : View 1 → Option (Fin 1) × Silbot.Action) (w : World) : Prop :=
  ∃ (K : Fin 3 → ZMod 6) (L : List Mac), Clash rule w.area K (rn rule w.area K w.hole (strt w) L)

open OneColourTwo OneColourBent OneColourReached OneColourSchedules OneColourProximity Fresh OneColourFixedOpp in
/-- From the plane of the checker to the instances. -/
theorem OneColourTwo.to_world {rule : View 1 → Option (Fin 1) × Silbot.Action}
    (out : View 1 → Finset (List (ZMod 6))) {A : Area} (hp : A.Proper) {s : Fin 3 → Node} (hs : Start s) (a : Fin 3)
    (hx : ∀ y, OneColourFixed.Hex 9 y → A.Has (s a + y)) {v : Node} {g : ZMod 6} {π : Fin 3 → Fin 3} {t : Tp}
    (h1 : ∀ i, OneColourFixed.Hex 1 (gt t i)) (hst : ∀ i, s i = Tr v g (gt t (π i))) {k : Bool}
    (H : (∀ p, OneColourFixed.Hex 4 p → Dp A (Tr v g p)) → ∃ b, OneColourFixed.Hex 6 b ∧ (∀ i, gt t i ≠ b) ∧
      (Lost rule A (Tr v g b) (cn (uu v g π t)) ∨
        k = true ∧ ∃ L, Clash rule A K0 (rn rule A K0 (Tr v g b) (cn (uu v g π t)) L))) :
    ∃ b, OneColourFixed.Hex 7 (b - s a) ∧ (⟨A, b, s⟩ : World).Admitted ∧
      (¬ Solves .proximity (alg rule out) ⟨A, b, s⟩ ∨ k = true ∧ ReachesClash rule ⟨A, b, s⟩) := by
  have hsa : s a = v + R g (gt t (π a)) := hst a
  have hw : ∀ y, OneColourFixed.Hex 8 y → A.Has (v + y) := fun y hy => by
    have := hx (y - R g (gt t (π a))) (by
      have := R_hex (h1 (π a)) g
      simp only [OneColourFixed.Hex, Prod.fst_sub, Prod.snd_sub] at *; omega)
    rwa [hsa, add_assoc, add_sub_cancel] at this
  have hA : ∀ p, OneColourFixed.Hex 4 p → Dp A (Tr v g p) := fun p hp y hy => by
    unfold Tr; rw [add_assoc]; exact hw _ (hex_plus (R_hex hp g) hy)
  have hm : ∀ i, A.Has (s i) := fun i => by
    rw [hst]; exact hw _ (by have := R_hex (h1 (π i)) g; simp only [OneColourFixed.Hex] at *; omega)
  obtain ⟨b, h6, nb, hb⟩ := H hA
  have e : strt ⟨A, Tr v g b, s⟩ = cn (uu v g π t) := by
    funext i
    have h4 : gt t (π i) ≠ dd := hx4 (by have := h1 (π i); simp only [OneColourFixed.Hex] at *; omega)
    refine Eq.trans ?_ (cn_some (uu_some h4)).symm
    show some (⟨s i, none⟩ : Silbot.Shape) = _
    rw [hst i]
  refine ⟨Tr v g b, ?_, ⟨hp, hw _ (by have := R_hex h6 g; simp only [OneColourFixed.Hex] at *; omega), hm,
    fun i e => nb (π i) (Tr_inj.1 ((hst i).symm.trans e)), hs.distinct, hs.connected, hs.not_delta⟩, ?_⟩
  · have a1 := R_hex h6 g
    have a2 := R_hex (h1 (π a)) g
    rw [hsa]; unfold Tr
    simp only [OneColourFixed.Hex, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at *; omega
  · rcases hb with hb | ⟨hk, L, hb⟩
    · exact Or.inl fun hsol => not_lost hsol (by rw [e]; exact hb)
    · exact Or.inr ⟨hk, K0, L, by rw [e]; exact hb⟩

open OneColourTwo OneColourBent OneColourReached OneColourSchedules OneColourProximity Fresh in
/-- **Every admitted start, any number of enabled particles.** The rule does not use the compass. The start `s` is any
admitted start, bent or straight, and the area is any proper area that contains the nodes within 9 hops of one of the
particles. Then for some place `b` of the black hole, within 7 hops of this particle, the instance is admitted, and the
rule does not solve it (for every output rule) or it reaches a configuration in which a particle wants to enter the node
of a living fellow. -/
theorem oneColourTwo_fails (rule : View 1 → Option (Fin 1) × Silbot.Action) (hf : Free rule)
    (out : View 1 → Finset (List (ZMod 6))) (A : Area) (hp : A.Proper) {s : Fin 3 → Node} (hs : Start s) (a : Fin 3)
    (hx : ∀ y, OneColourFixed.Hex 9 y → A.Has (s a + y)) : ∃ b, OneColourFixed.Hex 7 (b - s a) ∧
      (⟨A, b, s⟩ : World).Admitted ∧ (¬ Solves .proximity (alg rule out) ⟨A, b, s⟩ ∨ ReachesClash rule ⟨A, b, s⟩) := by
  obtain ⟨v, d1, d2, p, hp1, n1, n2, n3, hsv⟩ := start_shape hs
  obtain ⟨g, p', hp2, hg⟩ := two_starts d1 d2 n1 n2 n3
  have hπ := OneColourReached.perm_comp p hp1 p' hp2
  rcases hg with hg | hg
  · obtain ⟨b, h1, h2, h3⟩ := to_world out hp hs a hx (π := fun i => p' (p i)) (t := bt) (by decide)
      (fun i => by rw [hsv, hg]; rfl) fun hA => bent_lost hf hA hπ
    exact ⟨b, h1, h2, h3.imp_right And.right⟩
  · obtain ⟨b, h1, h2, h3⟩ := to_world out hp hs a hx (π := fun i => p' (p i)) (t := st3) (by decide)
      (fun i => by rw [hsv, hg]; rfl) fun hA => straight_lost hf hA hπ
    exact ⟨b, h1, h2, h3.imp_right And.right⟩

open OneColourTwo OneColourBent OneColourReached OneColourSchedules OneColourProximity Fresh in
/-- **The straight start, without a condition on clashes**: particle `i` is in the middle and its fellows are on opposite
sides. No rule without compass solves the instances with this start on this area, however many particles it enables. -/
theorem oneColourTwo_straight (rule : View 1 → Option (Fin 1) × Silbot.Action) (hf : Free rule)
    (out : View 1 → Finset (List (ZMod 6))) (A : Area) (hp : A.Proper) {s : Fin 3 → Node} (hs : Start s) {i : Fin 3}
    {d : ZMod 6} (h1 : s (i + 1) = s i + dirVec d) (h2 : s (i + 2) = s i + dirVec (3 + d)) (a : Fin 3)
    (hx : ∀ y, OneColourFixed.Hex 9 y → A.Has (s a + y)) : ∃ b, OneColourFixed.Hex 7 (b - s a) ∧
      (⟨A, b, s⟩ : World).Admitted ∧ ¬ Solves .proximity (alg rule out) ⟨A, b, s⟩ := by
  obtain ⟨π, hπ, p0, p1, p2⟩ : ∃ π ∈ perms, π i = 1 ∧ π (i + 1) = 0 ∧ π (i + 2) = 2 :=
    (by decide +kernel : ∀ i : Fin 3, ∃ π ∈ perms, π i = 1 ∧ π (i + 1) = 0 ∧ π (i + 2) = 2) i
  have r0 : ∀ d : ZMod 6, R d (gt st3 1) = 0 ∧ R d (gt st3 0) = dirVec d ∧ R d (gt st3 2) = dirVec (3 + d) := by decide
  obtain ⟨b, h3, h4, h5⟩ := to_world out hp hs a hx (v := s i) (g := d) (π := π) (t := st3) (by decide) (fun j => by
      have cov : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 2 := by decide
      unfold Tr
      rcases cov i j with rfl | rfl | rfl
      · rw [p0, (r0 d).1, add_zero]
      · rw [p1, (r0 d).2.1, h1]
      · rw [p2, (r0 d).2.2, h2]) fun hA => straight_lost hf hA hπ
  exact ⟨b, h3, h4, h5.resolve_right fun h => by cases h.1⟩

open OneColourTwo OneColourBent OneColourReached OneColourSchedules OneColourProximity Fresh OneColourFixedOpp in
/-- A rule that never expands toward a neighbour node on which it sees a fellow reaches no clash. -/
theorem oneColourTwo_noClash {rule : View 1 → Option (Fin 1) × Silbot.Action}
    (h : ∀ V d, (rule V).2 = .expand d → V.near d = .empty ∨ V.near d = .boundary) (w : World) :
    ¬ ReachesClash rule w := by
  rintro ⟨K, L, i, x, h1, h2⟩
  generalize rn rule w.area K w.hole (strt w) L = f at h1 h2
  unfold wf at h1
  split at h1
  · cases h1
  rename_i S hS
  split at h1
  swap
  · cases h1
  cases ha : (rule (vf w.area K f i)).2 with
  | stay => rw [ha] at h1; cases h1
  | expand d =>
    rw [ha] at h1
    dsimp only [resolve] at h1
    by_cases hin : w.area.Has (S.head + dirVec ((⟨K i, false⟩ : LocalOrientation).toGlobal d))
    swap
    · rw [ite_eq_right hin] at h1; cases h1
    rw [ite_eq_left hin] at h1
    have e := Silbot.Decision.toward.inj h1
    have hsh : (full f).shape i = S := by simp [full, hS]
    have hn : (vf w.area K f i).near d = cell w.area (full f) S.head ⟨K i, false⟩ x := by
      rw [← e, ← hsh]; rfl
    have hc := h _ _ ha
    rw [hn] at hc
    unfold cell at hc
    rw [e] at hin
    have hne : x ≠ S.head := fun h' => dirVec_ne _ (add_eq_left.1 (e.trans h'))
    rw [ite_eq_right (not_not.2 hin), ite_eq_right hne] at hc
    cases hat : (full f).at x with
    | none =>
      obtain ⟨j, hj⟩ := h2
      cases hfj : f j with
      | none => rw [hfj] at hj; cases hj
      | some T =>
        rw [hfj] at hj
        have := List.find?_eq_none.1 hat j (by clear hfj hj; fin_cases j <;> simp)
        exact this (by simpa [full, hfj] using hj)
    | some j =>
      rw [hat] at hc
      dsimp only at hc
      split at hc <;> rcases hc with hc | hc <;> cases hc

open OneColourTwo OneColourBent OneColourReached OneColourSchedules OneColourProximity Fresh in
/-- **Item (1) of the task, for any number of enabled particles**: no rule without compass that never expands toward a
neighbour node on which it sees a fellow solves the instances with one given start on one given area. -/
theorem oneColourTwo_noPush_fails (rule : View 1 → Option (Fin 1) × Silbot.Action) (hf : Free rule)
    (h : ∀ V d, (rule V).2 = .expand d → V.near d = .empty ∨ V.near d = .boundary)
    (out : View 1 → Finset (List (ZMod 6))) (A : Area) (hp : A.Proper) {s : Fin 3 → Node} (hs : Start s) (a : Fin 3)
    (hx : ∀ y, OneColourFixed.Hex 9 y → A.Has (s a + y)) : ∃ b, OneColourFixed.Hex 7 (b - s a) ∧
      (⟨A, b, s⟩ : World).Admitted ∧ ¬ Solves .proximity (alg rule out) ⟨A, b, s⟩ := by
  obtain ⟨b, h1, h2, h3⟩ := oneColourTwo_fails rule hf out A hp hs a hx
  exact ⟨b, h1, h2, h3.resolve_right (oneColourTwo_noClash h _)⟩

end MobilityMatters.Survey.BlackHoleSearchAmoebots
