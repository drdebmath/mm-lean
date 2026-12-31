module

public import MobilityMatters.Survey.ScatteringAmoebots.Rows.SilbotRemaining.UniformAbsCheck

@[expose] public section

/-!
# The uniform SILBOT candidate: the abstract graph for two frame cases (hub #3156 piece)

| Source | Lean | Status |
| --- | --- | --- |
| #3156 split, brief (b) | `graphOK_AA`, `graphOK_DD` | PROVED |

Both theorems are kernel-checked certificates (`decide +kernel`, no `native_decide`).
`checkL` is a layered search over a concrete state record `CS` (three heads, three optional
targets) that removes duplicate states in every layer; `checkL_sound` shows that it implies
`explore` (via `map_succsC`: the fast successors map onto `succs`, and `prog_fview`: the fast
view gives the candidate's decision at `aview`). `startPairs_eq` writes the 318 interacting
starts out as codes, checked once by the kernel; every start passes with fuel 16 in both frame
cases (AA: all frames `⟨0, false⟩`; DD: frames `⟨0, false⟩`, `⟨1, true⟩`, `⟨1, true⟩`).
-/

namespace MobilityMatters.Survey.ScatteringAmoebots.RowsSilbotRemaining.UniformAbs
open MobilityMatters.Assemble.Matter MobilityMatters.Matter

/-- A concrete abstract state: three heads and three optional targets. -/
structure CS where
  h0 : Node
  h1 : Node
  h2 : Node
  t0 : Option Node
  t1 : Option Node
  t2 : Option Node

/-- The abstract state of a concrete state. -/
def CS.toA (c : CS) : AState (Fin 3) := ⟨![c.h0, c.h1, c.h2], ![c.t0, c.t1, c.t2]⟩

/-- Boolean equality of concrete states. -/
def CS.beq (a b : CS) : Bool :=
  decide (a.h0 = b.h0) && decide (a.h1 = b.h1) && decide (a.h2 = b.h2) &&
    decide (a.t0 = b.t0) && decide (a.t1 = b.t1) && decide (a.t2 = b.t2)

/-- Soundness of `CS.beq`: if the Boolean test says two concrete states agree, they are equal. It splits both records into their six fields and substitutes; it is used to show that `insC` keeps a state it finds already present. -/
theorem CS.eq_of_beq {a b : CS} (h : CS.beq a b = true) : a = b := by
  cases a; cases b
  simp only [CS.beq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  subst h1 h2 h3 h4 h5 h6
  rfl

/-- Insert without duplicates. -/
def insC (x : CS) : List CS → List CS
  | [] => [x]
  | y :: ys => if CS.beq x y then y :: ys else y :: insC x ys

/-- Inserting `x` with `insC` always leaves `x` in the list: either a duplicate (equal by `CS.eq_of_beq`) is already there, or `x` is appended at the end. Used by `mem_ddC`. -/
theorem mem_insC_self (x : CS) : ∀ l : List CS, x ∈ insC x l
  | [] => List.mem_singleton_self x
  | y :: ys => by
    unfold insC
    split
    · rename_i h; rw [CS.eq_of_beq h]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_insC_self x ys)

/-- `insC` never loses an element: if `z` is in `l`, it is still in `insC x l`. Used by `mem_ddC_of_acc`. -/
theorem mem_insC_of_mem (x z : CS) : ∀ l : List CS, z ∈ l → z ∈ insC x l
  | [], h => absurd h List.not_mem_nil
  | y :: ys, h => by
    unfold insC
    split
    · exact h
    · rcases List.mem_cons.1 h with rfl | h'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (mem_insC_of_mem x z ys h')

/-- Remove duplicates by repeated insertion. -/
def ddC : List CS → List CS → List CS
  | acc, [] => acc
  | acc, x :: xs => ddC (insC x acc) xs

/-- `ddC` keeps everything already in its accumulator: if `z ∈ acc` then `z ∈ ddC acc l`. Proved by induction on `l` with `mem_insC_of_mem`; used by `mem_ddC`. -/
theorem mem_ddC_of_acc : ∀ (acc l : List CS) (z : CS), z ∈ acc → z ∈ ddC acc l
  | _, [], _, h => h
  | acc, x :: xs, z, h => mem_ddC_of_acc (insC x acc) xs z (mem_insC_of_mem x z acc h)

/-- `ddC` keeps every state of the input list: if `z ∈ l` then `z ∈ ddC acc l`, whatever the accumulator. This is what lets `checkL_sound` find each successor in the next layer after duplicate removal. -/
theorem mem_ddC : ∀ (acc l : List CS) (z : CS), z ∈ l → z ∈ ddC acc l
  | _, [], _, h => absurd h List.not_mem_nil
  | acc, x :: xs, z, h => by
    rcases List.mem_cons.1 h with rfl | h'
    · exact mem_ddC_of_acc _ xs z (mem_insC_self z acc)
    · exact mem_ddC _ xs z h'

/-- Is the node a head? -/
def occC (c : CS) (x : Node) : Bool := decide (c.h0 = x) || decide (c.h1 = x) || decide (c.h2 = x)

/-- A fast view with the same heads as `aview`. -/
def fview (oi : LocalOrientation) (c : CS) (hi : Node) : Silbot.View :=
  ⟨fun d => if occC c (hi + dirVec (oi.toGlobal d)) = true then .contracted else .empty,
    fun _ _ => .hidden, fun _ => false, fun _ _ => false⟩

/-- The candidate `SilbotUniformGeometry.program` makes the same decision on the fast view `fview oi c (c.toA.head i)` as on the abstract view `aview oi c.toA.head i`, for the orientation `oi`, the concrete state `c` and the particle `i`. The proof reduces both decisions to whether the neighbouring node is occupied, via `occC`. -/
theorem prog_fview (oi : LocalOrientation) (c : CS) (i : Fin 3) :
    SilbotUniformGeometry.program (aview oi c.toA.head i) =
      SilbotUniformGeometry.program (fview oi c (c.toA.head i)) := by
  apply program_congr
  intro d
  rw [Bool.eq_iff_iff, isHead_aview]
  have key : (∃ j, c.toA.head j = c.toA.head i + dirVec (oi.toGlobal d)) ↔
      occC c (c.toA.head i + dirVec (oi.toGlobal d)) = true := by
    constructor
    · rintro ⟨j, hj⟩
      rw [← hj]
      fin_cases j <;> simp [occC, CS.toA]
    · intro h
      simp only [occC, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with (h | h) | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
  rw [key]
  show _ ↔ SilbotUniformGeometry.isHead
    (if occC c (c.toA.head i + dirVec (oi.toGlobal d)) = true then .contracted else .empty) = true
  generalize occC c (c.toA.head i + dirVec (oi.toGlobal d)) = b
  cases b <;> simp [SilbotUniformGeometry.isHead]

/-- The successors through one particle. -/
def stepC (oi : LocalOrientation) (c : CS) (hi : Node) (ti : Option Node)
    (upd : Node → Option Node → CS) : List CS :=
  match ti with
  | some x => [upd x none]
  | none =>
    match SilbotUniformGeometry.program (fview oi c hi) with
    | .expand d => [upd hi (some (hi + dirVec (oi.toGlobal d)))]
    | .stay => []

/-- Fast successors. -/
def succsC (o0 o1 o2 : LocalOrientation) (c : CS) : List CS :=
  stepC o0 c c.h0 c.t0 (fun h t => {c with h0 := h, t0 := t}) ++
  (stepC o1 c c.h1 c.t1 (fun h t => {c with h1 := h, t1 := t}) ++
  (stepC o2 c c.h2 c.t2 (fun h t => {c with h2 := h, t2 := t}) ++ []))

/-- The successors of `succs` through one particle. -/
def succsAt (o : Fin 3 → LocalOrientation) (a : AState (Fin 3)) (i : Fin 3) :
    List (AState (Fin 3)) :=
  match a.target i with
  | some x => [⟨Function.update a.head i x, Function.update a.target i none⟩]
  | none =>
    match SilbotUniformGeometry.program (aview (o i) a.head i) with
    | .expand d =>
      [⟨a.head, Function.update a.target i (some (a.head i + dirVec ((o i).toGlobal d)))⟩]
    | .stay => []

/-- The successors `succs o a` of the abstract state `a` under orientations `o` are exactly the successors through particle `0`, followed by those through particle `1`, followed by those through particle `2`, each given by `succsAt`. The equality holds definitionally. -/
theorem succs_eq (o : Fin 3 → LocalOrientation) (a : AState (Fin 3)) :
    succs o a = succsAt o a 0 ++ (succsAt o a 1 ++ (succsAt o a 2 ++ [])) := rfl

/-- Mapping the concrete successors `stepC (o i) c (c.toA.head i) (c.toA.target i) upd` by `CS.toA` gives the abstract successors `succsAt o c.toA i`. The only hypothesis is `hupd`: for every head `h` and target `t`, the update `upd h t` maps under `CS.toA` to `c.toA` with its head at `i` replaced by `h` and its target at `i` replaced by `t`. The proof uses `prog_fview` to replace the fast view by the abstract view. -/
theorem map_stepC (o : Fin 3 → LocalOrientation) (c : CS) (i : Fin 3)
    (upd : Node → Option Node → CS)
    (hupd : ∀ h t, (upd h t).toA =
      ⟨Function.update c.toA.head i h, Function.update c.toA.target i t⟩) :
    (stepC (o i) c (c.toA.head i) (c.toA.target i) upd).map CS.toA = succsAt o c.toA i := by
  unfold stepC succsAt
  rw [prog_fview]
  rcases ht : c.toA.target i with _ | x
  · rcases hp : SilbotUniformGeometry.program (fview (o i) c (c.toA.head i)) with _ | d
    · rfl
    · simp only [List.map_cons, List.map_nil, hupd, Function.update_eq_self]
  · simp only [List.map_cons, List.map_nil, hupd]

/-- Mapping the fast successors `succsC o0 o1 o2 c` by `CS.toA` gives the abstract successors `succs ![o0, o1, o2] c.toA`. This follows from `succs_eq` and `map_stepC` applied to the three particles, with the updates for `h0`, `h1` and `h2`. -/
theorem map_succsC (o0 o1 o2 : LocalOrientation) (c : CS) :
    (succsC o0 o1 o2 c).map CS.toA = succs ![o0, o1, o2] c.toA := by
  rw [succs_eq]
  unfold succsC
  simp only [List.map_append, List.map_nil]
  refine congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ rfl))
  · exact map_stepC ![o0, o1, o2] c 0 _ fun h t =>
      astate_eq (funext fun j => by fin_cases j <;> rfl) (funext fun j => by fin_cases j <;> rfl)
  · exact map_stepC ![o0, o1, o2] c 1 _ fun h t =>
      astate_eq (funext fun j => by fin_cases j <;> rfl) (funext fun j => by fin_cases j <;> rfl)
  · exact map_stepC ![o0, o1, o2] c 2 _ fun h t =>
      astate_eq (funext fun j => by fin_cases j <;> rfl) (funext fun j => by fin_cases j <;> rfl)

/-- Layered search with duplicates removed in every layer. -/
def checkL (o0 o1 o2 : LocalOrientation) : ℕ → List CS → Bool
  | 0, L => L.isEmpty
  | n + 1, L =>
    L.all (fun c => goodB c.toA && (!(succsC o0 o1 o2 c).isEmpty || settledB c.toA)) &&
      checkL o0 o1 o2 n (ddC [] (L.flatMap (succsC o0 o1 o2)))

/-- Soundness of the layered search `checkL`: if `checkL o0 o1 o2 n L = true`, then every concrete state `c ∈ L` satisfies `explore ![o0, o1, o2] n c.toA = true`. The proof is by induction on `n`, using `map_succsC` to transfer successors from `succsC` to `succs` and `mem_ddC` to keep each successor in the next, deduplicated layer. -/
theorem checkL_sound (o0 o1 o2 : LocalOrientation) :
    ∀ (n : ℕ) (L : List CS), checkL o0 o1 o2 n L = true →
      ∀ c ∈ L, explore ![o0, o1, o2] n c.toA = true
  | 0, L, h, c, hc => by
    simp only [checkL, List.isEmpty_iff] at h
    subst h; exact absurd hc List.not_mem_nil
  | n + 1, L, h, c, hc => by
    simp only [checkL, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have ih := checkL_sound o0 o1 o2 n _ h2
    obtain ⟨hg, hs⟩ := h1 c hc
    rw [explore, hg, Bool.true_and, ← map_succsC]
    cases he : (succsC o0 o1 o2 c) with
    | nil => rw [he] at hs; simpa using hs
    | cons b l =>
      simp only [List.map_cons, List.isEmpty_cons, Bool.false_eq_true, ite_false,
        List.all_eq_true, List.mem_cons, List.mem_map]
      rintro x (rfl | ⟨y, hy, rfl⟩)
      · exact ih b (mem_ddC _ _ _ (List.mem_flatMap.2 ⟨c, hc, by rw [he]; exact List.mem_cons_self ..⟩))
      · exact ih y (mem_ddC _ _ _ (List.mem_flatMap.2 ⟨c, hc, by rw [he]; exact List.mem_cons_of_mem _ hy⟩))

/-- The concrete start of a pair. -/
def startC (pq : Node × Node) : CS := ⟨0, pq.1, pq.2, none, none, none⟩

/-- The abstract state of the concrete start `startC pq` is the abstract state with heads `![0, pq.1, pq.2]` and target `fun _ => none` for every particle. Thus particle `0` starts at node `0` and the other two start at the two components of the pair `pq`, all contracted. -/
theorem startC_toA (pq : Node × Node) :
    (startC pq).toA = ⟨![0, pq.1, pq.2], fun _ => none⟩ :=
  astate_eq rfl (funext fun j => by fin_cases j <;> rfl)

/-- The node of index `k` of `box`. -/
def boxNode (k : ℕ) : Node := (((k / 7 : ℕ) : ℤ) - 3, ((k % 7 : ℕ) : ℤ) - 3)

/-- The pair of heads with code `49 a + b` (indices `a`, `b` in `box`). -/
def decP (c : ℕ) : Node × Node := (boxNode (c / 49), boxNode (c % 49))

/-- Start codes, chunk 0. -/
def codes0 : List ℕ :=
  [157, 164, 206, 207, 213, 214, 256, 257, 262, 263, 306, 312, 451, 457, 458, 464, 493, 494, 499,
   501, 506, 507, 508, 513, 515, 520, 521, 543, 544, 549, 551, 556, 557, 562, 564, 569, 570, 593,
   594, 599, 601, 605, 606, 607, 611, 613, 618, 619, 649, 655, 656, 662, 751, 752, 757, 758, 793,
   794, 799, 801, 802, 806, 807, 809]

/-- Start codes, chunk 1. -/
def codes1 : List ℕ :=
  [814, 815, 836, 837, 838, 842, 843, 844, 845, 848, 849, 851, 852, 855, 856, 858, 859, 862, 863,
   864, 865, 869, 870, 871, 886, 887, 888, 892, 893, 894, 895, 898, 899, 901, 902, 904, 905, 907,
   908, 911, 912, 913, 914, 918, 919, 920, 943, 944, 948, 949, 951, 954, 956, 957, 961, 962, 998,
   999, 1005, 1006, 1051, 1052, 1093, 1094]

/-- Start codes, chunk 2. -/
def codes2 : List ℕ :=
  [1095, 1096, 1099, 1101, 1103, 1106, 1107, 1108, 1109, 1136, 1137, 1138, 1139, 1142, 1143,
   1144, 1145, 1146, 1148, 1149, 1152, 1153, 1155, 1156, 1157, 1158, 1159, 1162, 1163, 1164,
   1165, 1235, 1236, 1237, 1238, 1241, 1242, 1243, 1244, 1245, 1247, 1248, 1251, 1252, 1254,
   1255, 1256, 1257, 1258, 1261, 1262, 1263, 1264, 1291, 1292, 1293, 1294, 1297, 1299, 1301,
   1304, 1305, 1306, 1307]

/-- Start codes, chunk 3. -/
def codes3 : List ℕ :=
  [1348, 1349, 1394, 1395, 1401, 1402, 1438, 1439, 1443, 1444, 1446, 1449, 1451, 1452, 1456,
   1457, 1480, 1481, 1482, 1486, 1487, 1488, 1489, 1492, 1493, 1495, 1496, 1498, 1499, 1501,
   1502, 1505, 1506, 1507, 1508, 1512, 1513, 1514, 1529, 1530, 1531, 1535, 1536, 1537, 1538,
   1541, 1542, 1544, 1545, 1548, 1549, 1551, 1552, 1555, 1556, 1557, 1558, 1562, 1563, 1564,
   1585, 1586, 1591, 1593]

/-- Start codes, chunk 4. -/
def codes4 : List ℕ :=
  [1594, 1598, 1599, 1601, 1606, 1607, 1642, 1643, 1648, 1649, 1738, 1744, 1745, 1751, 1781,
   1782, 1787, 1789, 1793, 1794, 1795, 1799, 1801, 1806, 1807, 1830, 1831, 1836, 1838, 1843,
   1844, 1849, 1851, 1856, 1857, 1879, 1880, 1885, 1887, 1892, 1893, 1894, 1899, 1901, 1906,
   1907, 1936, 1942, 1943, 1949, 2088, 2094, 2137, 2138, 2143, 2144, 2186, 2187, 2193, 2194,
   2236, 2243]

/-- The codes of all interacting starts. -/
def pairCodes : List ℕ := codes0 ++ codes1 ++ codes2 ++ codes3 ++ codes4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- The list `startPairs` of interacting start pairs is exactly `pairCodes.map decP`: decoding each code in `pairCodes` by `decP` enumerates all the interacting starts. This is checked once by the kernel with `decide +kernel`. -/
theorem startPairs_eq : startPairs = pairCodes.map decP := by decide +kernel

/-- The certificate of one frame case over a list of start codes. -/
def caseOK (o0 o1 o2 : LocalOrientation) (l : List ℕ) : Bool :=
  l.all fun c => checkL o0 o1 o2 16 [startC (decP c)]

/-- If the predicate `f` holds on every element of each of the five code chunks `codes0`, `codes1`, `codes2`, `codes3` and `codes4`, then it holds for every code `c ∈ pairCodes`, since `pairCodes` is the concatenation of those chunks. -/
theorem all_codes {f : ℕ → Bool} (h0 : codes0.all f = true) (h1 : codes1.all f = true)
    (h2 : codes2.all f = true) (h3 : codes3.all f = true) (h4 : codes4.all f = true) :
    ∀ c ∈ pairCodes, f c = true := by
  intro c hc
  simp only [pairCodes, List.mem_append, or_assoc] at hc
  rcases hc with h | h | h | h | h
  · exact List.all_eq_true.1 h0 c h
  · exact List.all_eq_true.1 h1 c h
  · exact List.all_eq_true.1 h2 c h
  · exact List.all_eq_true.1 h3 c h
  · exact List.all_eq_true.1 h4 c h

/-- From per-code certificates to `GraphOK`: given orientations `o0 o1 o2`, a start `h0` with `h0 0 = 0`, `Start h0` and `Interacting h0`, and the hypothesis `hc` that `checkL o0 o1 o2 16 [startC (decP c)] = true` for every `c ∈ pairCodes`, the conclusion is `GraphOK ![o0, o1, o2] h0`. The proof locates `h0` among the start pairs via `startPairs_eq`, applies `checkL_sound` at fuel `16`, rewrites with `startC_toA`, and finishes with `graphOK_of_explore`. -/
theorem graphOK_of_codes (o0 o1 o2 : LocalOrientation) (h0 : Fin 3 → Node) (h00 : h0 0 = 0)
    (hs : Start h0) (hi : Interacting h0)
    (hc : ∀ c ∈ pairCodes, checkL o0 o1 o2 16 [startC (decP c)] = true) :
    GraphOK ![o0, o1, o2] h0 := by
  have hm := start_mem h0 h00 hs hi
  rw [startPairs_eq, List.mem_map] at hm
  obtain ⟨c, hc', hpq⟩ := hm
  have h := checkL_sound o0 o1 o2 16 _ (hc c hc') _ (List.mem_singleton_self _)
  rw [hpq, startC_toA] at h
  have hh : h0 = ![0, h0 1, h0 2] := by
    funext i
    fin_cases i <;> simp [h00]
  rw [hh]
  exact graphOK_of_explore _ _ 16 h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- The frame case `AA` with all three orientations `⟨0, false⟩` passes the certificate `caseOK` on the first chunk `codes0`: every code in `codes0` has `checkL ⟨0, false⟩ ⟨0, false⟩ ⟨0, false⟩ 16 [startC (decP c)] = true`. Checked by the kernel with `decide +kernel`. -/
theorem caseAA_0 : caseOK ⟨0, false⟩ ⟨0, false⟩ ⟨0, false⟩ codes0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- The frame case `AA` with all three orientations `⟨0, false⟩` passes the certificate `caseOK` on the second chunk `codes1`: every code in `codes1` has `checkL ⟨0, false⟩ ⟨0, false⟩ ⟨0, false⟩ 16 [startC (decP c)] = true`. Checked by the kernel with `decide +kernel`. -/
theorem caseAA_1 : caseOK ⟨0, false⟩ ⟨0, false⟩ ⟨0, false⟩ codes1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- The frame case `AA` with all three orientations `⟨0, false⟩` passes the certificate `caseOK` on the third chunk `codes2`: every code in `codes2` has `checkL ⟨0, false⟩ ⟨0, false⟩ ⟨0, false⟩ 16 [startC (decP c)] = true`. Checked by the kernel with `decide +kernel`. -/
theorem caseAA_2 : caseOK ⟨0, false⟩ ⟨0, false⟩ ⟨0, false⟩ codes2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem caseAA_3 : caseOK ⟨0, false⟩ ⟨0, false⟩ ⟨0, false⟩ codes3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem caseAA_4 : caseOK ⟨0, false⟩ ⟨0, false⟩ ⟨0, false⟩ codes4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem caseDD_0 : caseOK ⟨0, false⟩ ⟨1, true⟩ ⟨1, true⟩ codes0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem caseDD_1 : caseOK ⟨0, false⟩ ⟨1, true⟩ ⟨1, true⟩ codes1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem caseDD_2 : caseOK ⟨0, false⟩ ⟨1, true⟩ ⟨1, true⟩ codes2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem caseDD_3 : caseOK ⟨0, false⟩ ⟨1, true⟩ ⟨1, true⟩ codes3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem caseDD_4 : caseOK ⟨0, false⟩ ⟨1, true⟩ ⟨1, true⟩ codes4 = true := by decide +kernel

theorem graphOK_AA (o : Fin 3 → LocalOrientation) (h0 : Fin 3 → Node)
    (ho0 : o 0 = ⟨0, false⟩) (ho1 : o 1 = ⟨0, false⟩) (ho2 : o 2 = ⟨0, false⟩) (h00 : h0 0 = 0)
    (hs : Start h0) (hi : Interacting h0) : GraphOK o h0 := by
  have ho : o = ![⟨0, false⟩, ⟨0, false⟩, ⟨0, false⟩] := by
    funext i
    fin_cases i
    · exact ho0
    · exact ho1
    · exact ho2
  subst ho
  exact graphOK_of_codes _ _ _ h0 h00 hs hi
    (all_codes caseAA_0 caseAA_1 caseAA_2 caseAA_3 caseAA_4)

theorem graphOK_DD (o : Fin 3 → LocalOrientation) (h0 : Fin 3 → Node)
    (ho0 : o 0 = ⟨0, false⟩) (ho1 : o 1 = ⟨1, true⟩) (ho2 : o 2 = ⟨1, true⟩) (h00 : h0 0 = 0)
    (hs : Start h0) (hi : Interacting h0) : GraphOK o h0 := by
  have ho : o = ![⟨0, false⟩, ⟨1, true⟩, ⟨1, true⟩] := by
    funext i
    fin_cases i
    · exact ho0
    · exact ho1
    · exact ho2
  subst ho
  exact graphOK_of_codes _ _ _ h0 h00 hs hi
    (all_codes caseDD_0 caseDD_1 caseDD_2 caseDD_3 caseDD_4)

end MobilityMatters.Survey.ScatteringAmoebots.RowsSilbotRemaining.UniformAbs
