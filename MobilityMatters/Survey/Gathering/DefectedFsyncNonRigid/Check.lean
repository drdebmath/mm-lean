module

public import Mathlib.Data.Nat.Notation

@[expose] public section

/-!
# The certificate checker for the `(4, 2)`-defected FSYNC non-rigid row (hub task 6082)

Part 2: a program, evaluated by the kernel, that excludes infinite runs on four distinct points by a
case tree. The certificate is one numeral.

* A state is a set of linear constraints on the six squared distances `D₀₁, D₀₂, D₀₃, D₁₂, D₁₃, D₂₃` of
  one fixed configuration. Every later configuration of the branch is a list of six integer linear
  forms (`Fm`) in these distances: destinations are fixed convex combinations, so squared distances of
  destinations are linear in the squared distances (`dform`).
* A form is packed into one natural number (`V`), because the kernel is fast on big naturals.
* A leaf (`leaf`) names at most seven constraints. The checker computes multipliers by exact
  fraction-free elimination (`solve`; its result is not trusted) and verifies that the combination is
  `0 > 0` (`good`). No rounded number occurs anywhere.
* A round (`step`) branches on the types of the triangles in use (`types`), on the choice of a triangle
  for each robot (`keys`) and continues with the next configuration (`node`, `tree`).
* Two situations are left to separate arguments: `esc` (kites, see `Kite`) and three longest sides at
  one robot (`starAt`), where a fact of plane geometry is added (`arcC`).

Definitions with the suffix `R`, and `force`, only make the kernel evaluation faster; they are proved
equal to the plain versions. Soundness is proved in `Sound`, `Config`, `Tree`, `Round`, `Step`.
-/

namespace MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid

noncomputable section

/-! ## Linear certificates: the checker -/

/-- The base of the packing. -/
def X : ℕ := 2 ^ 768
/-- The modulus `X ^ 6` of a packed form. -/
def M6 : ℕ := 2 ^ 4608
/-- The modulus `X ^ 13` of a row of the elimination. -/
def M13 : ℕ := 2 ^ 9984

/-- An integer linear form `a₀ x₀ + … + a₅ x₅` in the six squared distances: the number
`a₀ + a₁ X + … + a₅ X⁵` modulo `X⁶`, and a bound of the `|aᵢ|`. -/
abbrev V := ℕ × ℕ

/-- `p v - q v + w`. -/
def vma (p q : ℕ) (v w : V) : V :=
  ((p * v.1 + q * (M6 - v.1) + w.1) % M6, (p + q) * v.2 + w.2)

/-- `a - b`. -/
def vsub (a b : V) : V := vma 0 1 b a

/-- Constraints: tag `0` is `= 0`, tag `1` is `≥ 0`, any other tag is `> 0`. -/
abbrev Cs := List (ℕ × V)

/-- The form with the coefficients `aᵢ - 1`. -/
def pk (a b c d e f : ℕ) : V :=
  ((a + X * (b + X * (c + X * (d + X * (e + X * f)))) +
    (M6 - (1 + X * (1 + X * (1 + X * (1 + X * (1 + X))))))) % M6, 1)

/-- Forms that are nonnegative for four points of the plane. -/
def cuts : Cs :=
  [(1, pk 1 1 1 1 1 2), (1, pk 1 1 1 2 1 1), (1, pk 1 1 1 1 2 1), (1, pk 2 2 0 0 2 2),
   (1, pk 2 1 1 1 1 1), (1, pk 2 0 2 2 0 2), (1, pk 1 2 1 1 1 1), (1, pk 1 1 2 1 1 1),
   (1, pk 0 2 2 2 2 0)]

def nth {α : Type} : List α → ℕ → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: l, n + 1 => nth l n

def sel (C : Cs) (i : ℕ) : Option (ℕ × V) :=
  bif Nat.blt i 240 then nth C i else nth cuts (i - 240)

/-- Reads `n` indices of constraints. -/
def rd (C : Cs) : ℕ → ℕ → Option (Cs × ℕ)
  | 0, s => some ([], s)
  | n + 1, s =>
    match sel C (s % 256) with
    | none => none
    | some c =>
      match rd C n (s / 256) with
      | none => none
      | some (l, s') => some (c :: l, s')

/-- The rows: the form and a unit vector. (`Nat.add` and so on are written out because the kernel
evaluates them faster than the notation.) -/
def units (l : Cs) : ℕ → List ℕ :=
  List.rec (fun _ => []) (fun c _ ih u =>
    Nat.mod (Nat.add (bif Nat.ble M6 (Nat.mul 2 c.2.1) then Nat.add c.2.1 (Nat.sub M13 M6) else c.2.1)
      u) M13 :: ih (Nat.mul u X)) l

def mag (d : ℕ) : ℕ := bif Nat.ble X (Nat.mul 2 d) then Nat.sub X d else d

/-- `d r` for a digit `d` and a signed number `r` modulo `M13`. -/
def mulP (d r : ℕ) : ℕ :=
  bif Nat.ble X (Nat.mul 2 d) then Nat.mul (Nat.sub X d) (Nat.sub M13 r) else Nat.mul d r
/-- `-d r`. -/
def mulN (d r : ℕ) : ℕ :=
  bif Nat.ble X (Nat.mul 2 d) then Nat.mul (Nat.sub X d) r else Nat.mul d (Nat.sub M13 r)

/-- Exact division of a signed number modulo `M13`. -/
def sdiv (r p : ℕ) : ℕ :=
  bif Nat.ble M13 (Nat.mul 2 r) then Nat.sub M13 (Nat.div (Nat.sub M13 r) p) else Nat.div r p

/-- The first row with a nonzero digit at `Y`, and the other rows. (Recursors, because the kernel
evaluates them faster than recursive definitions.) -/
noncomputable def takeP (Y : ℕ) (l : List ℕ) : Option (ℕ × ℕ × List ℕ) :=
  List.rec none (fun r R ih => Nat.rec
    (Option.rec none (fun x => some (x.1, x.2.1, r :: x.2.2)) ih) (fun p _ => some (Nat.succ p, r, R))
    (Nat.mod (Nat.div r Y) X)) l

noncomputable def rows (Y p q o : ℕ) (l : List ℕ) : List ℕ :=
  List.rec [] (fun r _ ih =>
    sdiv (Nat.mod (Nat.add (mulP p r) (mulN (Nat.mod (Nat.div r Y) X) q)) M13) o :: ih) l

/-- Fraction-free elimination of the digit at `Y`; `R.2` is the last pivot. -/
noncomputable def elim1 (Y : ℕ) (R : List ℕ × ℕ) : List ℕ × ℕ :=
  match takeP Y R.1 with
  | none => R
  | some (p, q, R') => (rows Y p q R.2 R', mag p)

/-- Signed digits, least first: `(true, m)` is `-m`. -/
def digs (n : ℕ) : ℕ → List (Bool × ℕ) :=
  Nat.rec (fun _ => []) (fun _ ih r =>
    bif Nat.ble X (Nat.mul 2 (Nat.mod r X)) then
      (true, Nat.sub X (Nat.mod r X)) :: ih (Nat.succ (Nat.div r X))
    else (false, Nat.mod r X) :: ih (Nat.div r X)) n

/-- Multipliers for a linear dependency of the forms (found, not trusted). -/
noncomputable def solve (n : ℕ) (l : Cs) : List (Bool × ℕ) :=
  match elim1 (X ^ 5) (elim1 (X ^ 4) (elim1 (X ^ 3) (elim1 (X ^ 2) (elim1 X (elim1 1
    (units l M6, 1)))))) with
  | ([], _) => []
  | (e :: _, _) => digs n (e / M6)

/-- The sum of the constraints with the given multipliers is `0 > 0`. -/
def good (g : Bool) : List (Bool × ℕ) → Cs → ℕ → ℕ → Bool → Bool
  | (n, m) :: e, (t, v) :: l, a, b, st =>
    (Nat.beq t 0 || Nat.beq m 0 || !(xor n g)) &&
      good g e l (a + m * (bif xor n g then M6 - v.1 else v.1)) (b + m * v.2)
        (st || (Nat.blt 1 t && Nat.blt 0 m))
  | _, _, a, b, st => st && (Nat.beq (a % M6) 0 && Nat.blt (2 * b) X)

/-- `good` by recursors. -/
def goodR (g : Bool) (e : List (Bool × ℕ)) : Cs → ℕ → ℕ → Bool → Bool :=
  List.rec (fun _ a b st => and st (and (Nat.beq (Nat.mod a M6) 0) (Nat.ble (Nat.succ (Nat.mul 2 b)) X)))
    (fun x _ ih l => List.rec
      (fun a b st => and st (and (Nat.beq (Nat.mod a M6) 0) (Nat.ble (Nat.succ (Nat.mul 2 b)) X)))
      (fun c l' _ a b st => and (or (or (Nat.beq c.1 0) (Nat.beq x.2 0)) (not (xor x.1 g)))
        (ih l' (Nat.add a (Nat.mul x.2 (bif xor x.1 g then Nat.sub M6 c.2.1 else c.2.1)))
          (Nat.add b (Nat.mul x.2 c.2.2)) (or st (and (Nat.ble 2 c.1) (Nat.ble 1 x.2))))) l) e

theorem goodR_eq (g : Bool) : ∀ (e : List (Bool × ℕ)) (l : Cs), goodR g e l = good g e l
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | (n, m) :: e, (t, v) :: l => by
    funext a b st
    rw [good, ← goodR_eq g e l]
    rfl

/-- `nth` by recursors. -/
def nthR {α : Type} (l : List α) : ℕ → Option α :=
  List.rec (fun _ => none) (fun a _ ih i => Nat.rec (some a) (fun n _ => ih n) i) l

theorem nthR_eq {α : Type} : ∀ (l : List α) (i : ℕ), nthR l i = nth l i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => nthR_eq l i

/-- `rd` by recursors. -/
def rdR (C : Cs) (n : ℕ) : ℕ → Option (Cs × ℕ) :=
  Nat.rec (fun s => some ([], s)) (fun _ ih s =>
    Option.rec none (fun c => Option.rec none (fun x => some (c :: x.1, x.2)) (ih (Nat.div s 256)))
      (bif Nat.ble (Nat.succ (Nat.mod s 256)) 240 then nthR C (Nat.mod s 256)
        else nthR cuts (Nat.sub (Nat.mod s 256) 240))) n

theorem rdR_eq (C : Cs) : ∀ n s, rdR C n s = rd C n s
  | 0, _ => rfl
  | n + 1, s => by
    have h : sel C (s % 256) = bif Nat.ble (Nat.succ (Nat.mod s 256)) 240 then
        nthR C (Nat.mod s 256) else nthR cuts (Nat.sub (Nat.mod s 256) 240) := by
      rw [nthR_eq, nthR_eq]; rfl
    have h' : rdR C (n + 1) s = Option.rec (motive := fun _ => Option (Cs × ℕ)) none
        (fun c => Option.rec (motive := fun _ => Option (Cs × ℕ)) none
          (fun x => some (c :: x.1, x.2)) (rdR C n (s / 256)))
        (bif Nat.ble (Nat.succ (Nat.mod s 256)) 240 then
          nthR C (Nat.mod s 256) else nthR cuts (Nat.sub (Nat.mod s 256) 240)) := rfl
    rw [rd, h, ← rdR_eq C n, h']
    cases (bif Nat.ble (Nat.succ (Nat.mod s 256)) 240 then
        nthR C (Nat.mod s 256) else nthR cuts (Nat.sub (Nat.mod s 256) 240)) with
    | none => rfl
    | some c =>
      cases rdR C n (s / 256) with
      | none => rfl
      | some x => rfl

/-- `k n`; the kernel evaluates `n` to a numeral first. -/
def force {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

/-- A certificate that the constraints are contradictory: the number of the constraints and their
indices. The indices are read from the last `64` bits, so that the long numeral is divided once. -/
noncomputable def leaf (C : Cs) (s : ℕ) : Option ℕ :=
  match rdR C (Nat.mod s 8) (Nat.div (Nat.mod s 18446744073709551616) 8) with
  | none => none
  | some (l, _) =>
    let e := solve (Nat.mod s 8) l
    bif goodR false e l 0 0 false || goodR true e l 0 0 false then
      force (Nat.div s (Nat.pow 2 (Nat.add 3 (Nat.mul 8 (Nat.mod s 8))))) some else none

/-! ### Known order relations -/

/-- `(u, v, true)`: form `u` is larger than form `v`; `(u, v, false)`: they are equal. -/
abbrev Kn := List (ℕ × ℕ × Bool)

/-- `0` unknown, `1` larger, `2` equal, `3` smaller. -/
def direct (u v : ℕ) : Kn → ℕ
  | [] => 0
  | (a, b, g) :: K => bif Nat.beq a u && Nat.beq b v then (bif g then 1 else 2) else
      bif Nat.beq a v && Nat.beq b u then (bif g then 3 else 2) else direct u v K

def comp : ℕ → ℕ → ℕ
  | 1, 1 => 1 | 1, 2 => 1 | 2, 1 => 1 | 2, 2 => 2 | 2, 3 => 3 | 3, 2 => 3 | 3, 3 => 3 | _, _ => 0

def via (K : Kn) (u v : ℕ) : List ℕ → ℕ
  | [] => 0
  | m :: l => match comp (direct u m K) (direct m v K) with
    | 0 => via K u v l
    | r + 1 => r + 1

/-- `direct` by recursors. -/
def directR (u v : ℕ) (K : Kn) : ℕ :=
  List.rec 0 (fun e _ ih => bif and (Nat.beq e.1 u) (Nat.beq e.2.1 v) then (bif e.2.2 then 1 else 2)
    else bif and (Nat.beq e.1 v) (Nat.beq e.2.1 u) then (bif e.2.2 then 3 else 2) else ih) K

theorem directR_eq (u v : ℕ) : ∀ K : Kn, directR u v K = direct u v K
  | [] => rfl
  | (a, b, g) :: K => by rw [direct, ← directR_eq u v K]; rfl

/-- `via` by recursors. -/
def viaR (K : Kn) (u v : ℕ) (l : List ℕ) : ℕ :=
  List.rec 0 (fun m _ ih => Nat.rec ih (fun r _ => Nat.succ r)
    (Nat.rec 0 (fun a _ => comp (Nat.succ a) (directR m v K)) (directR u m K))) l

theorem viaR_eq (K : Kn) (u v : ℕ) : ∀ l : List ℕ, viaR K u v l = via K u v l
  | [] => rfl
  | m :: l => by
    have h : viaR K u v (m :: l) = Nat.rec (motive := fun _ => ℕ) (viaR K u v l)
        (fun r _ => Nat.succ r) (Nat.rec (motive := fun _ => ℕ) 0
          (fun a _ => comp (Nat.succ a) (directR m v K)) (directR u m K)) := rfl
    rw [via, h, viaR_eq K u v l, directR_eq, directR_eq]
    have h0 : ∀ n, comp 0 n = 0 := fun n => by unfold comp; split <;> first | rfl | contradiction
    cases direct u m K with
    | zero => rw [h0]; rfl
    | succ a =>
      show Nat.rec (motive := fun _ => ℕ) (via K u v l) (fun r _ => Nat.succ r)
        (comp (a + 1) (direct m v K)) = _
      cases comp (a + 1) (direct m v K) <;> rfl

def rel (K : Kn) (u v : ℕ) : ℕ :=
  Nat.rec (viaR K u v [0, 1, 2, 3, 4, 5]) (fun r _ => Nat.succ r) (directR u v K)

theorem rel_eq (K : Kn) (u v : ℕ) : rel K u v = match direct u v K with
    | 0 => via K u v [0, 1, 2, 3, 4, 5]
    | r + 1 => r + 1 := by
  unfold rel
  rw [viaR_eq, directR_eq]
  cases direct u v K <;> rfl

/-! ### Triangles, types and destinations -/

/-- The six forms. -/
abbrev Fm := List V
def fg (F : Fm) (i : ℕ) : V := F.getD i (0, 0)

/-- The sides `xy`, `xz`, `yz` of the triangle `x < y < z` without the robot `t`. -/
def ed : ℕ → ℕ × ℕ × ℕ
  | 0 => (3, 4, 5) | 1 => (1, 2, 5) | 2 => (0, 2, 4) | _ => (0, 1, 3)

def ot : ℕ → ℕ × ℕ × ℕ
  | 0 => (1, 2, 3) | 1 => (0, 2, 3) | 2 => (0, 1, 3) | _ => (0, 1, 2)

/-- The side number `ty` and the two others. -/
def lab (t ty : ℕ) : ℕ × ℕ × ℕ :=
  match ty with
  | 0 => ed t
  | 1 => ((ed t).2.1, (ed t).1, (ed t).2.2)
  | _ => ((ed t).2.2, (ed t).1, (ed t).2.1)

/-- The two equations of the `30°-30°-120°` triangle with the longest side number `ty`. -/
def thin (F : Fm) (t ty : ℕ) : List V :=
  [vsub (fg F (lab t ty).2.1) (fg F (lab t ty).2.2),
    vma 0 3 (fg F (lab t ty).2.1) (fg F (lab t ty).1)]

def thinC (F : Fm) (t ty : ℕ) : Cs := (thin F t ty).map fun v => (0, v)

def pw : ℕ → ℕ
  | 0 => 1 | 1 => 128 | 2 => 16384 | _ => 2097152

def code3 (t a b c : ℕ) : ℕ := a * pw (ot t).1 + b * pw (ot t).2.1 + c * pw (ot t).2.2

/-- The destination of robot `i` in triangle `t` of type `ty`, as four weights in base `128`.
Types `0, 1, 2`: a unique longest side; `3, 4, 5`: two longest sides; `6`: equilateral;
`7, 8, 9`: `30°-30°-120°`. -/
def outc (i t : ℕ) : ℕ → ℕ
  | 0 => code3 t 60 60 0
  | 1 => code3 t 60 0 60
  | 2 => code3 t 0 60 60
  | 3 => code3 t 108 6 6
  | 4 => code3 t 6 108 6
  | 5 => code3 t 6 6 108
  | 6 => code3 t 40 40 40
  | 7 => bif Nat.beq i (ot t).1 then code3 t 84 18 18 else
      bif Nat.beq i (ot t).2.1 then code3 t 18 84 18 else code3 t 60 60 0
  | 8 => bif Nat.beq i (ot t).1 then code3 t 84 18 18 else
      bif Nat.beq i (ot t).2.2 then code3 t 18 18 84 else code3 t 60 0 60
  | _ => bif Nat.beq i (ot t).2.1 then code3 t 18 84 18 else
      bif Nat.beq i (ot t).2.2 then code3 t 18 18 84 else code3 t 0 60 60

def dig (c k : ℕ) : ℕ := c / pw k % 128

/-- The squared distance of two destinations, times `120²`. -/
def dform (F : Fm) (c c' : ℕ) : V :=
  let f := fun a b i w => vma (dig c a * dig c' b + dig c' a * dig c b)
    (dig c a * dig c b + dig c' a * dig c' b) (fg F i) w
  f 0 1 0 (f 0 2 1 (f 0 3 2 (f 1 2 3 (f 1 3 4 (f 2 3 5 (0, 0))))))

/-- Four destinations. -/
abbrev Key := List ℕ

def nextF (F : Fm) (k : Key) : Fm :=
  let c := fun i => k.getD i 0
  [dform F (c 0) (c 1), dform F (c 0) (c 2), dform F (c 0) (c 3), dform F (c 1) (c 2),
    dform F (c 1) (c 3), dform F (c 2) (c 3)]

/-- `k F` with evaluated forms. -/
def forceF {α : Type} : Fm → (Fm → α) → α
  | [], k => k []
  | v :: F, k => force v.1 fun a => force v.2 fun b => forceF F fun G => k ((a, b) :: G)

def posC (F : Fm) : Cs := F.map fun v => (2, v)

/-- Triangles with their types. -/
abbrev Ty := List (ℕ × ℕ)

def ins (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b :: l => bif Nat.ble a b then a :: b :: l else b :: ins a l

def srt : List ℕ → List ℕ
  | [] => []
  | a :: l => ins a (srt l)

def keq : Key → Key → Bool
  | [], [] => true
  | a :: k, b :: l => Nat.beq a b && keq k l
  | _, _ => false

/-- One number for a set of destinations, for a fast comparison. -/
def code (k : Key) : ℕ := List.rec 0 (fun a _ ih => Nat.add a (Nat.mul ih 268435456)) k

def mem (k : Key) (l : List Key) : Bool :=
  List.rec false (fun a _ ih => or (and (Nat.beq (code k) (code a)) (keq k a)) ih) l

def dedup : List Key → List Key → List Key
  | [], acc => acc
  | k :: l, acc => bif mem k acc then dedup l acc else dedup l (acc ++ [k])

/-- The ways to choose a triangle for each robot, with distinct destinations. -/
def outs (al : ℕ → ℕ → Bool) (T : Ty) : List ℕ → List (ℕ × ℕ) → List (List (ℕ × ℕ))
  | [], cur => [cur]
  | i :: r, cur => T.flatMap fun x =>
      bif Nat.beq x.1 i || !al i x.1 then [] else
        let c := outc i x.1 x.2
        bif cur.any (fun y => Nat.beq y.2 c) then [] else outs al T r ((x.1, c) :: cur)

def keys (al : ℕ → ℕ → Bool) (T : Ty) : List Key :=
  dedup (((outs al T [0, 1, 2, 3] []).filter fun l =>
    T.all fun x => l.any fun y => Nat.beq y.1 x.1).map fun l => srt (l.map Prod.snd)) []

def isT (ty : ℕ) : Bool := Nat.blt 2 ty && Nat.blt ty 6
def apx (t ty : ℕ) : ℕ :=
  match ty with
  | 3 => (ot t).1 | 4 => (ot t).2.1 | _ => (ot t).2.2

def kite (x y : ℕ × ℕ) : Bool :=
  isT x.2 && isT y.2 && Nat.beq (apx x.1 x.2) y.1 && Nat.beq (apx y.1 y.2) x.1

def escKite (T : Ty) : Bool := T.any fun x => T.any fun y => kite x y
def escOne (T : Ty) : Bool :=
  T.any fun x => T.any fun y => Nat.beq x.1 1 && Nat.beq y.1 2 && kite x y

/-- Three longest sides from robot `a`. -/
def starAt (T : Ty) (a : ℕ) : Bool :=
  T.all fun x => Nat.beq x.1 a || (isT x.2 && Nat.beq (apx x.1 x.2) a)

/-- The base points of a star lie on an arc: the sides `eb`, `ed`, `bd` in the six orders. -/
def arcs (a : ℕ) : List (ℕ × ℕ × ℕ) :=
  let e := ed a
  [(e.1, e.2.1, e.2.2), (e.2.1, e.1, e.2.2), (e.1, e.2.2, e.2.1), (e.2.2, e.1, e.2.1),
    (e.2.1, e.2.2, e.1), (e.2.2, e.2.1, e.1)]

def arcC (F : Fm) (x : ℕ × ℕ × ℕ) : Cs :=
  [(1, vsub (fg F x.2.1) (fg F x.1)),
    (1, vsub (vma 0 2 (fg F x.1) (fg F x.2.2)) (fg F x.2.1))]

/-! ### The search tree -/

/-- The unread certificate and the sets of destinations already excluded. -/
abbrev St := ℕ × List Key

def odd (s : ℕ) : Bool := Nat.beq (s % 2) 1

def br (D : Cs) (f : St → Option St) (st : St) : Option St :=
  bif odd st.1 then (match leaf D (st.1 / 2) with
    | none => none
    | some s => some (s, st.2)) else f (st.1 / 2, st.2)

def node (next : Fm → Cs → ℕ → Option ℕ) (F : Fm) (C : Cs) (k : Key) (s : ℕ) : Option ℕ :=
  forceF (nextF F k) fun F' => bif odd s then leaf (posC F' ++ C) (s / 2) else next F' (posC F' ++ C) (s / 2)

/-- The remaining sets of destinations; `n₀` and `n₁` check one set. -/
def kidsG (n₀ n₁ : Key → ℕ → Option ℕ) : List Key → St → Option St
  | [], st => some st
  | k :: l, st =>
    bif mem k st.2 then kidsG n₀ n₁ l st else
    bif odd st.1 then (match n₀ k (st.1 / 2) with
      | none => none
      | some s => kidsG n₀ n₁ l (s, k :: st.2)) else
    (match n₁ k (st.1 / 2) with
      | none => none
      | some s => kidsG n₀ n₁ l (s, st.2))

def kids (next : Fm → Cs → ℕ → Option ℕ) (F : Fm) (C₀ C : Cs) : List Key → St → Option St :=
  kidsG (node next F C₀) (node next F C)

def seqL {α : Type} (f : α → St → Option St) : List α → St → Option St
  | [], st => some st
  | a :: l, st => match f a st with
    | none => none
    | some st' => seqL f l st'

/-- A triangle whose type excludes `30°-30°-120°` although the constraints force it. -/
def stuck (F : Fm) (C : Cs) (x : ℕ × ℕ) (st : St) : Option St :=
  bif Nat.blt x.2 3 then
    seqL (fun v st => match leaf ((2, v) :: C) st.1 with
      | none => none
      | some s => some (s, st.2)) ((thin F x.1 x.2).flatMap fun v => [v, vsub (0, 0) v]) st
  else none

def fin (al : ℕ → ℕ → Bool) (esc : Ty → Bool) (next : Fm → Cs → ℕ → Option ℕ) (F : Fm)
    (C₀ C : Cs) (T : Ty) (st : St) : Option St :=
  let nf := Nat.beq T.length 4 && T.all fun x => Nat.blt x.2 7
  bif nf && ((T.all fun x => Nat.beq x.2 6) || esc T) then some st else
  match st.1 % 8 with
  | j + 1 => (match nth T j with
    | none => none
    | some x => stuck F C x (st.1 / 8, st.2))
  | 0 =>
    let R := keys al T
    let a := bif starAt T 0 then 0 else bif starAt T 1 then 1 else bif starAt T 2 then 2 else 3
    bif nf && starAt T a then
      seqL (fun x st => br (arcC F x ++ C) (kids next F C₀ (arcC F x ++ C) R) st) (arcs a)
        (st.1 / 8, st.2)
    else kids next F C₀ C R (st.1 / 8, st.2)

/-- Case distinction on the order of two forms. -/
def cmpF (F : Fm) (C : Cs) (K : Kn) (u v : ℕ) (f : Cs → Kn → ℕ → St → Option St) (st : St) :
    Option St :=
  match rel K u v with
  | 0 =>
    let g := vsub (fg F u) (fg F v)
    let l := vsub (fg F v) (fg F u)
    (match br ((2, g) :: C) (f ((2, g) :: C) ((u, v, true) :: K) 1) st with
    | none => none
    | some st => (match br ((0, g) :: C) (f ((0, g) :: C) ((u, v, false) :: K) 2) st with
      | none => none
      | some st => br ((2, l) :: C) (f ((2, l) :: C) ((v, u, true) :: K) 3) st))
  | r + 1 => f C K (r + 1) st

def coll (t ty : ℕ) (T : Ty) : Bool :=
  T.any fun x => Nat.blt x.2 7 && Nat.beq (outc 0 x.1 x.2) (outc 0 t ty)

/-- The triangle `t` has type `ty`; it may also be `30°-30°-120°`. -/
def setT (fl : Bool) (F : Fm) (t ty : ℕ) (T : Ty) (go : Cs → Kn → Ty → St → Option St)
    (C : Cs) (K : Kn) (st : St) : Option St :=
  match (bif coll t ty T then some st else go C K ((t, ty) :: T) st) with
  | none => none
  | some st =>
    bif fl && Nat.blt ty 3 then
      (match rel K (lab t ty).2.1 (lab t ty).2.2 with
      | 0 => br (thinC F t ty ++ C) (go (thinC F t ty ++ C)
          (((lab t ty).2.1, (lab t ty).2.2, false) :: K) ((t, ty + 7) :: T)) st
      | 2 => br (thinC F t ty ++ C) (go (thinC F t ty ++ C)
          (((lab t ty).2.1, (lab t ty).2.2, false) :: K) ((t, ty + 7) :: T)) st
      | _ => some st)
    else some st

/-- The type of a triangle from the order `r` of its sides `xy`, `xz` and the order `q` of the larger
one and `yz`. -/
def cls : ℕ → ℕ → ℕ
  | 1, 1 => 0 | 1, 2 => 4 | 2, 1 => 3 | 2, 2 => 6 | 3, 1 => 1 | 3, 2 => 5 | _, _ => 2

/-- All types of the triangles of a list. -/
def types (fl : ℕ → Bool) (F : Fm) (fn : Cs → Ty → St → Option St) :
    List ℕ → Cs → Kn → Ty → St → Option St
  | [], C, _, T, st => fn C T st
  | t :: r, C, K, T, st =>
    bif Nat.beq (rel K (ed t).2.2 (ed t).1) 1 && Nat.beq (rel K (ed t).2.2 (ed t).2.1) 1 then
      setT (fl t) F t 2 T (types fl F fn r) C K st
    else cmpF F C K (ed t).1 (ed t).2.1 (fun C K a =>
      cmpF F C K (bif Nat.beq a 3 then (ed t).2.1 else (ed t).1) (ed t).2.2 fun C K b =>
        setT (fl t) F t (cls a b) T (types fl F fn r) C K) st

/-- Reads `n` certified strict inequalities between forms. -/
def facts (F : Fm) (C : Cs) : ℕ → Kn → ℕ → Option (Kn × ℕ)
  | 0, K, s => some (K, s)
  | n + 1, K, s =>
    let u := s % 8
    let v := s / 8 % 8
    match leaf ((1, vsub (fg F v) (fg F u)) :: C) (s / 64) with
    | none => none
    | some s => facts F C n ((u, v, true) :: K) s

def subs : ℕ → List (List ℕ)
  | 0 => [[1], [2], [3], [1, 2], [1, 3], [2, 3], [1, 2, 3]]
  | 1 => [[0], [2], [3], [0, 2], [0, 3], [2, 3], [0, 2, 3]]
  | 2 => [[0], [1], [3], [0, 1], [0, 3], [1, 3], [0, 1, 3]]
  | _ => [[0], [1], [2], [0, 1], [0, 2], [1, 2], [0, 1, 2]]

/-- The triangle `t` is `30°-30°-120°` and some robot goes to its destination in it. -/
def flagged (al : ℕ → ℕ → Bool) (fl : ℕ → Bool) (sb : List (List ℕ)) (esc : Ty → Bool)
    (next : Fm → Cs → ℕ → Option ℕ) (F : Fm) (C : Cs) (K : Kn) (t ty : ℕ) (d : List Key)
    (s : ℕ) : Option St :=
  let C' := thinC F t ty ++ C
  let l := lab t ty
  match facts F C' (s % 16) ((l.2.1, l.2.2, false) :: (l.1, l.2.1, true) :: K) (s / 16) with
  | none => none
  | some (K', s) =>
    seqL (fun ks st => types fl F (fin al esc next F C') ks C' K' [(t, ty + 7)] st) sb (s, d)

def nonflag (esc : Ty → Bool) (next : Fm → Cs → ℕ → Option ℕ) (F : Fm) (C : Cs) (K : Kn)
    (s : ℕ) : Option ℕ :=
  match types (fun _ => false) F (fin (fun _ _ => true) esc next F C) [0, 1, 2, 3] C K [] (s, [])
  with
  | none => none
  | some st => some st.1

def pairs : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1),
  (2, 2), (3, 0), (3, 1), (3, 2)]

def flags (esc : Ty → Bool) (next : Fm → Cs → ℕ → Option ℕ) (F : Fm) (C : Cs) (K : Kn) :
    List (ℕ × ℕ) → ℕ → Option ℕ
  | [], s => some s
  | (t, ty) :: r, s =>
    let l := lab t ty
    bif Nat.beq (rel K l.2.1 l.2.2) 1 || Nat.beq (rel K l.2.1 l.2.2) 3 ||
      Nat.blt 1 (rel K l.1 l.2.1) || Nat.blt 1 (rel K l.1 l.2.2) then flags esc next F C K r s
    else bif odd s then
      (match leaf (thinC F t ty ++ C) (s / 2) with
      | none => none
      | some s => flags esc next F C K r s)
    else
      (match flagged (fun _ _ => true) (fun x => Nat.ble t x) (subs t) esc next F C K t ty []
          (s / 2) with
      | none => none
      | some st => flags esc next F C K r st.1)

/-- One round; with `nx` the `30°-30°-120°` triangles are not used. -/
def step (nx : Bool) (esc : Ty → Bool) (next : Fm → Cs → ℕ → Option ℕ) (F : Fm) (C : Cs)
    (s : ℕ) : Option ℕ :=
  match facts F C (s % 16) [] (s / 16) with
  | none => none
  | some (K, s) =>
    match (bif nx then some s else flags esc next F C K pairs s) with
    | none => none
    | some s => nonflag esc next F C K s

def tree (nx : Bool) (esc : Ty → Bool) : ℕ → Fm → Cs → ℕ → Option ℕ
  | 0 => fun _ _ _ => none
  | n + 1 => step nx esc (tree nx esc n)

def F0 : Fm := [pk 2 1 1 1 1 1, pk 1 2 1 1 1 1, pk 1 1 2 1 1 1, pk 1 1 1 2 1 1, pk 1 1 1 1 2 1,
  pk 1 1 1 1 1 2]

/-- The form `u - v`. -/
def df (u v : ℕ) : V := vsub (fg F0 u) (fg F0 v)

/-- The side `01` is a longest one. -/
def rootA : Cs := [(1, df 0 1), (1, df 0 2), (1, df 0 3), (1, df 0 4), (1, df 0 5)] ++ posC F0
/-- Robot `3` is not farther from `0` than from `1`. -/
def rootB1 : Cs := (1, df 4 2) :: posC F0
/-- A kite with the longer legs at robot `0`. -/
def kiteC : Cs := [(0, df 1 2), (0, df 3 4), (2, df 1 5), (2, df 3 5), (1, df 1 3)] ++ posC F0
def rootK0 : Cs := (1, df 0 1) :: kiteC
def rootK : Cs := [(2, df 1 0), (1, vsub (df 1 3) (fg F0 0))] ++ kiteC

def isSome {α : Type} : Option α → Bool
  | none => false
  | some _ => true
def noEsc : Ty → Bool := fun _ => false

def next0 : Fm → Cs → ℕ → Option ℕ := tree false escKite 9
def al1 (i t : ℕ) : Bool := Nat.blt 1 i || Nat.beq t 3
def al2 (i t : ℕ) : Bool := match i with
  | 0 => Nat.beq t 3 | 1 => !Nat.beq t 3 | _ => true
def al3 (i t : ℕ) : Bool := match i with
  | 2 => Nat.beq t 3 | _ => !Nat.beq t 3

def chkA (s : ℕ) : Bool := isSome (tree true escKite 9 F0 rootA s)
def chkB1 (d : List Key) (sb : List (List ℕ)) (s : ℕ) : Bool :=
  isSome (flagged al1 (fun _ => true) sb escKite next0 F0 rootB1 [] 3 0 d s)
def relB1 (k : Key) (s : ℕ) : Bool := isSome (node next0 F0 (thinC F0 3 0 ++ rootB1) k s)
def chkB2 (d : List Key) (sb : List (List ℕ)) (s : ℕ) : Bool :=
  isSome (flagged al2 (fun _ => true) sb escKite next0 F0 (posC F0) [] 3 0 d s)
def relB2 (k : Key) (s : ℕ) : Bool := isSome (node next0 F0 (thinC F0 3 0 ++ posC F0) k s)
def chkB3 (s : ℕ) : Bool :=
  isSome (flagged al3 (fun _ => true) (subs 3) escKite next0 F0 (posC F0) [] 3 0 [] s)
def chkK0 (s : ℕ) : Bool := isSome (nonflag noEsc (tree false noEsc 9) F0 rootK0 [] s)
/-- The destinations of a kite: two midpoints, and the two apexes with the numbers `1`, `2`. -/
def kiteK : Key := [983100, 12681324, 12695040, 125829180]
def chkK (s : ℕ) : Bool :=
  isSome (node (step false escOne (tree false noEsc 8)) F0 rootK kiteK s)
/-- The sets of destinations of `chkB1` that are excluded separately. -/
def keysB1 : List Key := [[7740, 297300, 305682, 990720], [7740, 297300, 305682, 125836800],
  [7740, 297300, 305682, 226591488], [7740, 297300, 305682, 126812160],
  [7740, 297300, 305682, 983100], [297300, 305682, 983100, 990720],
  [297300, 305682, 125836800, 126812160], [297300, 305682, 125829180, 125836800]]
/-- The sets of destinations of `chkB2` that are excluded separately. -/
def keysB2 : List Key := [[7740, 297300, 983100, 990720], [7740, 297300, 125836800, 126812160]]

end

end MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid
