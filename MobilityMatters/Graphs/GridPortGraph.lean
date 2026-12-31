module

public import MobilityMatters.Graphs.Topology
public import MobilityMatters.Graphs.AgentsRound
public import Mathlib.Data.List.GetD

@[expose] public section

namespace MobilityMatters.Graphs.GridPortGraph


open MobilityMatters.Graphs.AgentsRound
abbrev Dir : Type := Fin 4
def up : Dir := ⟨0, by decide⟩
def down : Dir := ⟨1, by decide⟩
def leftD : Dir := ⟨2, by decide⟩
def rightD : Dir := ⟨3, by decide⟩
def opp (d : Dir) : Dir :=
  if d = up then down else if d = down then up
  else if d = leftD then rightD else leftD
def inB {s : ℕ} (v : Fin s × Fin s) (d : Dir) : Prop :=
  (d = up ∧ 0 < v.1.val) ∨ (d = down ∧ v.1.val + 1 < s) ∨
  (d = leftD ∧ 0 < v.2.val) ∨ (d = rightD ∧ v.2.val + 1 < s)
def stepDir {s : ℕ} (v : Fin s × Fin s) (d : Dir) : Fin s × Fin s :=
  if d = up then (if h : 0 < v.1.val then (⟨v.1.val - 1, by omega⟩, v.2) else v)
  else if d = down then (if h : v.1.val + 1 < s then (⟨v.1.val + 1, h⟩, v.2) else v)
  else if d = leftD then (if h : 0 < v.2.val then (v.1, ⟨v.2.val - 1, by omega⟩) else v)
  else (if h : v.2.val + 1 < s then (v.1, ⟨v.2.val + 1, h⟩) else v)

def dirs {s : ℕ} (v : Fin s × Fin s) : List Dir :=
  (if 0 < v.1.val then [up] else []) ++
  (if v.1.val + 1 < s then [down] else []) ++
  (if 0 < v.2.val then [leftD] else []) ++
  (if v.2.val + 1 < s then [rightD] else [])

theorem mem_dirs {s : ℕ} (v : Fin s × Fin s) (d : Dir) :
    d ∈ dirs v ↔ inB v d := by
  fin_cases d <;> simp [dirs, inB, up, down, leftD, rightD]

theorem dirs_nodup {s : ℕ} (v : Fin s × Fin s) : (dirs v).Nodup := by
  unfold dirs
  split_ifs <;> simp <;> decide

theorem stepDir_up {s : ℕ} (v : Fin s × Fin s) (h : 0 < v.1.val) :
    stepDir v up = (⟨v.1.val - 1, by omega⟩, v.2) := by
  unfold stepDir; rw [if_pos rfl, dif_pos h]
theorem stepDir_down {s : ℕ} (v : Fin s × Fin s) (h : v.1.val + 1 < s) :
    stepDir v down = (⟨v.1.val + 1, h⟩, v.2) := by
  unfold stepDir; rw [if_neg (by simp [up, down]), if_pos rfl, dif_pos h]
theorem stepDir_left {s : ℕ} (v : Fin s × Fin s) (h : 0 < v.2.val) :
    stepDir v leftD = (v.1, ⟨v.2.val - 1, by omega⟩) := by
  unfold stepDir; rw [if_neg (by simp [up, leftD]), if_neg (by simp [down, leftD]), if_pos rfl, dif_pos h]
theorem stepDir_right {s : ℕ} (v : Fin s × Fin s) (h : v.2.val + 1 < s) :
    stepDir v rightD = (v.1, ⟨v.2.val + 1, h⟩) := by
  unfold stepDir
  rw [if_neg (by simp [up, rightD]), if_neg (by simp [down, rightD]), if_neg (by simp [leftD, rightD]), dif_pos h]

theorem stepDir_ne {s : ℕ} (v : Fin s × Fin s) (d : Dir) (hd : inB v d) :
    stepDir v d ≠ v := by
  intro heq
  rcases hd with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · have heq' := heq; rw [stepDir_up v h] at heq'
    have h1 : v.1.val - 1 = v.1.val := by simpa using congrArg (fun w : Fin s × Fin s => w.1.val) heq'
    omega
  · have heq' := heq; rw [stepDir_down v h] at heq'
    have h1 : v.1.val + 1 = v.1.val := by simpa using congrArg (fun w : Fin s × Fin s => w.1.val) heq'
    omega
  · have heq' := heq; rw [stepDir_left v h] at heq'
    have h1 : v.2.val - 1 = v.2.val := by simpa using congrArg (fun w : Fin s × Fin s => w.2.val) heq'
    omega
  · have heq' := heq; rw [stepDir_right v h] at heq'
    have h1 : v.2.val + 1 = v.2.val := by simpa using congrArg (fun w : Fin s × Fin s => w.2.val) heq'
    omega

theorem stepDir_inj {s : ℕ} (v : Fin s × Fin s) (d d' : Dir)
    (hd : inB v d) (hd' : inB v d') (h : stepDir v d = stepDir v d') : d = d' := by
  rcases hd with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩
  · rcases hd' with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · rfl
    · rw [stepDir_up v h1, stepDir_down v h2] at h
      have : v.1.val - 1 = v.1.val + 1 := congrArg (fun w : Fin s × Fin s => w.1.val) h
      omega
    · rw [stepDir_up v h1, stepDir_left v h2] at h
      have : v.1.val - 1 = v.1.val := congrArg (fun w : Fin s × Fin s => w.1.val) h
      omega
    · rw [stepDir_up v h1, stepDir_right v h2] at h
      have : v.1.val - 1 = v.1.val := congrArg (fun w : Fin s × Fin s => w.1.val) h
      omega
  · rcases hd' with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · rw [stepDir_down v h1, stepDir_up v h2] at h
      have : v.1.val + 1 = v.1.val - 1 := congrArg (fun w : Fin s × Fin s => w.1.val) h
      omega
    · rfl
    · rw [stepDir_down v h1, stepDir_left v h2] at h
      have : v.1.val + 1 = v.1.val := congrArg (fun w : Fin s × Fin s => w.1.val) h
      omega
    · rw [stepDir_down v h1, stepDir_right v h2] at h
      have : v.1.val + 1 = v.1.val := congrArg (fun w : Fin s × Fin s => w.1.val) h
      omega
  · rcases hd' with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · rw [stepDir_left v h1, stepDir_up v h2] at h
      have : v.2.val - 1 = v.2.val := congrArg (fun w : Fin s × Fin s => w.2.val) h
      omega
    · rw [stepDir_left v h1, stepDir_down v h2] at h
      have : v.2.val - 1 = v.2.val := congrArg (fun w : Fin s × Fin s => w.2.val) h
      omega
    · rfl
    · rw [stepDir_left v h1, stepDir_right v h2] at h
      have : v.2.val - 1 = v.2.val + 1 := congrArg (fun w : Fin s × Fin s => w.2.val) h
      omega
  · rcases hd' with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · rw [stepDir_right v h1, stepDir_up v h2] at h
      have : v.2.val + 1 = v.2.val := congrArg (fun w : Fin s × Fin s => w.2.val) h
      omega
    · rw [stepDir_right v h1, stepDir_down v h2] at h
      have : v.2.val + 1 = v.2.val := congrArg (fun w : Fin s × Fin s => w.2.val) h
      omega
    · rw [stepDir_right v h1, stepDir_left v h2] at h
      have : v.2.val + 1 = v.2.val - 1 := congrArg (fun w : Fin s × Fin s => w.2.val) h
      omega
    · rfl

theorem inB_opp {s : ℕ} (v : Fin s × Fin s) (d : Dir) (hd : inB v d) :
    inB (stepDir v d) (opp d) := by
  rcases hd with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rw [stepDir_up v h]
    unfold opp
    simp [inB, up, down, leftD, rightD]
    omega
  · rw [stepDir_down v h]
    unfold opp
    simp [inB, up, down, leftD, rightD]
  · rw [stepDir_left v h]
    unfold opp
    simp [inB, up, down, leftD, rightD]
    omega
  · rw [stepDir_right v h]
    unfold opp
    simp [inB, up, down, leftD, rightD]

theorem stepDir_opp {s : ℕ} (v : Fin s × Fin s) (d : Dir) (hd : inB v d) :
    stepDir (stepDir v d) (opp d) = v := by
  rcases hd with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rw [stepDir_up v h]
    unfold opp stepDir
    simp [up, down, leftD, rightD]
    have hv : v.1.val < s := v.1.isLt
    rw [dif_pos (show (v.1.val - 1) + 1 < s by omega)]
    exact Prod.ext (Fin.ext (Nat.sub_add_cancel (Nat.succ_le_of_lt h))) (Fin.ext rfl)
  · rw [stepDir_down v h]
    unfold opp stepDir
    simp [up, down, leftD, rightD]
  · rw [stepDir_left v h]
    unfold opp stepDir
    simp [up, down, leftD, rightD]
    have hv : v.2.val < s := v.2.isLt
    rw [dif_pos (show (v.2.val - 1) + 1 < s by omega)]
    exact Prod.ext (Fin.ext rfl) (Fin.ext (Nat.sub_add_cancel (Nat.succ_le_of_lt h)))
  · rw [stepDir_right v h]
    unfold opp stepDir
    simp [up, down, leftD, rightD]


def gridPG (s : ℕ) : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin s × Fin s) 4 where
  degree v := (dirs v).length
  degree_le v := by
    unfold dirs; split_ifs <;> simp <;> omega
  nbr v p := stepDir v ((dirs v).getD p.val up)
  nbr_inj := by
    intro v p q hp hq hpq heq
    have hp' : (dirs v).getD p.val up = (dirs v)[p.val] := List.getD_eq_getElem _ _ hp
    have hq' : (dirs v).getD q.val up = (dirs v)[q.val] := List.getD_eq_getElem _ _ hq
    have hmp : (dirs v)[p.val] ∈ dirs v := List.getElem_mem hp
    have hmq : (dirs v)[q.val] ∈ dirs v := List.getElem_mem hq
    have hinp : inB v ((dirs v)[p.val]) := (mem_dirs v _).1 hmp
    have hinq : inB v ((dirs v)[q.val]) := (mem_dirs v _).1 hmq
    have heq' : stepDir v ((dirs v)[p.val]) = stepDir v ((dirs v)[q.val]) := by
      rw [← hp', ← hq']; exact heq
    have hd := stepDir_inj v _ _ hinp hinq heq'
    have hpq' : p.val = q.val :=
      ((dirs_nodup v).getElem_inj (hi := hp) (hj := hq)).1 hd
    exact (hpq (Fin.ext hpq')).elim
  rev v p := if hp : p.val < (dirs v).length then
    let d := (dirs v).getD p.val up
    let w := stepDir v d
    let od := opp d
    have hdin : inB v d := (mem_dirs v d).1 (by
      have hp' : (dirs v).getD p.val up = (dirs v)[p.val] := List.getD_eq_getElem _ _ hp
      show (dirs v).getD p.val up ∈ dirs v
      rw [hp']
      exact List.getElem_mem hp)
    have hodin : inB w od := inB_opp v d hdin
    have hodmem : od ∈ dirs w := (mem_dirs w od).2 hodin
    have hidxlt : (dirs w).idxOf od < (dirs w).length := List.idxOf_lt_length_iff.mpr hodmem
    have hidx : (dirs w).idxOf od < 4 := Nat.lt_of_lt_of_le hidxlt (by
      unfold dirs; split_ifs <;> simp <;> omega)
    ⟨(dirs w).idxOf od, hidx⟩
  else ⟨0, by omega⟩
  rev_valid := by
    intro v p hp
    have hp' : (dirs v).getD p.val up = (dirs v)[p.val] := List.getD_eq_getElem _ _ hp
    let d := (dirs v).getD p.val up
    let w := stepDir v d
    let od := opp d
    have hdin : inB v d := (mem_dirs v d).1 (by
      show (dirs v).getD p.val up ∈ dirs v
      rw [hp']
      exact List.getElem_mem hp)
    have hodin : inB w od := inB_opp v d hdin
    have hodmem : od ∈ dirs w := (mem_dirs w od).2 hodin
    have hidxlt : (dirs w).idxOf od < (dirs w).length := List.idxOf_lt_length_iff.mpr hodmem
    rw [dif_pos hp]
    change (dirs w).idxOf od < (dirs w).length
    exact hidxlt
  rev_spec := by
    intro v p hp
    have hp' : (dirs v).getD p.val up = (dirs v)[p.val] := List.getD_eq_getElem _ _ hp
    let d := (dirs v).getD p.val up
    let w := stepDir v d
    let od := opp d
    have hdin : inB v d := (mem_dirs v d).1 (by
      show (dirs v).getD p.val up ∈ dirs v
      rw [hp']
      exact List.getElem_mem hp)
    have hodin : inB w od := inB_opp v d hdin
    have hodmem : od ∈ dirs w := (mem_dirs w od).2 hodin
    have hidxlt : (dirs w).idxOf od < (dirs w).length := List.idxOf_lt_length_iff.mpr hodmem
    have hget : (dirs w).getD ((dirs w).idxOf od) up = od := by
      have hget' : (dirs w)[(dirs w).idxOf od] = od := List.idxOf_get hidxlt
      exact List.getD_eq_getElem _ _ hidxlt ▸ hget'
    rw [dif_pos hp]
    rw [hget]
    exact stepDir_opp v d hdin





/-- The degree of a grid node is the length of its list of valid directions. -/
@[simp] theorem gridPG_degree {s : ℕ} (v : Fin s × Fin s) :
    (gridPG s).degree v = (dirs v).length := rfl

/-- The neighbour through a port is the step in the port's direction. -/
@[simp] theorem gridPG_nbr {s : ℕ} (v : Fin s × Fin s) (p : Fin 4) :
    (gridPG s).nbr v p = stepDir v ((dirs v).getD p.val up) := rfl

/-- A valid direction leads to a grid neighbour. -/
theorem stepDir_adj {s : ℕ} (v : Fin s × Fin s) (d : Dir) (hd : inB v d) :
    (MobilityMatters.Graphs.gridGraph s s).Adj v (stepDir v d) := by
  rcases hd with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rw [stepDir_up v h]
    rw [MobilityMatters.Graphs.gridGraph_adj_iff]
    exact Or.inr ⟨rfl, Or.inr (Nat.sub_add_cancel (Nat.succ_le_of_lt h))⟩
  · rw [stepDir_down v h]
    rw [MobilityMatters.Graphs.gridGraph_adj_iff]
    exact Or.inr ⟨rfl, Or.inl rfl⟩
  · rw [stepDir_left v h]
    rw [MobilityMatters.Graphs.gridGraph_adj_iff]
    exact Or.inl ⟨rfl, Or.inr (Nat.sub_add_cancel (Nat.succ_le_of_lt h))⟩
  · rw [stepDir_right v h]
    rw [MobilityMatters.Graphs.gridGraph_adj_iff]
    exact Or.inl ⟨rfl, Or.inl rfl⟩

/-- Every port of the grid port graph leads either to the node itself (an invalid
port at a corner) or to a grid neighbour. -/
theorem nbr_eq_or_adj {s : ℕ} (v : Fin s × Fin s) (p : Fin 4) :
    (gridPG s).nbr v p = v ∨
      (MobilityMatters.Graphs.gridGraph s s).Adj v ((gridPG s).nbr v p) := by
  by_cases hp : p.val < (dirs v).length
  · right
    have hmem : (dirs v).getD p.val up ∈ dirs v := by
      rw [List.getD_eq_getElem _ _ hp]
      exact List.getElem_mem hp
    exact stepDir_adj v _ ((mem_dirs v _).1 hmem)
  · have hget : (dirs v).getD p.val up = up :=
      List.getD_eq_default _ _ (by omega)
    rw [gridPG_nbr, hget]
    by_cases hu : inB v up
    · right; exact stepDir_adj v up hu
    · left
      have h0 : ¬ 0 < v.1.val := by
        intro hpos
        exact hu (Or.inl ⟨rfl, hpos⟩)
      have hz : v.1.val = 0 := by omega
      unfold stepDir
      rw [if_pos rfl]
      rw [dif_neg (by omega)]

/-- **The port graph agrees with the grid graph**: two nodes are adjacent exactly
when some valid port of the first leads to the second. -/
theorem gridPG_compat {s : ℕ} (v w : Fin s × Fin s) :
    (MobilityMatters.Graphs.gridGraph s s).Adj v w ↔
      ∃ p : Fin 4, p.val < (gridPG s).degree v ∧ (gridPG s).nbr v p = w := by
  constructor
  · intro hadj
    rw [MobilityMatters.Graphs.gridGraph_adj_iff] at hadj
    rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
    · have hb : v.2.val + 1 < s := by omega
      have hmem : rightD ∈ dirs v :=
        (mem_dirs v rightD).2 (Or.inr (Or.inr (Or.inr ⟨rfl, hb⟩)))
      have hidx := List.idxOf_lt_length_iff.mpr hmem
      refine ⟨⟨(dirs v).idxOf rightD, Nat.lt_of_lt_of_le hidx
        (by unfold dirs; split_ifs <;> simp)⟩, hidx, ?_⟩
      show stepDir v ((dirs v).getD ((dirs v).idxOf rightD) up) = w
      rw [List.getD_eq_getElem _ _ hidx, List.getElem_idxOf hidx, stepDir_right v hb]
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · show v.1.val = w.1.val; exact h1
      · show v.2.val + 1 = w.2.val; omega
    · have hb : 0 < v.2.val := by omega
      have hmem : leftD ∈ dirs v :=
        (mem_dirs v leftD).2 (Or.inr (Or.inr (Or.inl ⟨rfl, hb⟩)))
      have hidx := List.idxOf_lt_length_iff.mpr hmem
      refine ⟨⟨(dirs v).idxOf leftD, Nat.lt_of_lt_of_le hidx
        (by unfold dirs; split_ifs <;> simp)⟩, hidx, ?_⟩
      show stepDir v ((dirs v).getD ((dirs v).idxOf leftD) up) = w
      rw [List.getD_eq_getElem _ _ hidx, List.getElem_idxOf hidx, stepDir_left v hb]
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · show v.1.val = w.1.val; exact h1
      · show v.2.val - 1 = w.2.val; omega
    · have hb : v.1.val + 1 < s := by omega
      have hmem : down ∈ dirs v :=
        (mem_dirs v down).2 (Or.inr (Or.inl ⟨rfl, hb⟩))
      have hidx := List.idxOf_lt_length_iff.mpr hmem
      refine ⟨⟨(dirs v).idxOf down, Nat.lt_of_lt_of_le hidx
        (by unfold dirs; split_ifs <;> simp)⟩, hidx, ?_⟩
      show stepDir v ((dirs v).getD ((dirs v).idxOf down) up) = w
      rw [List.getD_eq_getElem _ _ hidx, List.getElem_idxOf hidx, stepDir_down v hb]
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · show v.1.val + 1 = w.1.val; omega
      · show v.2.val = w.2.val; exact h1
    · have hb : 0 < v.1.val := by omega
      have hmem : up ∈ dirs v := (mem_dirs v up).2 (Or.inl ⟨rfl, hb⟩)
      have hidx := List.idxOf_lt_length_iff.mpr hmem
      refine ⟨⟨(dirs v).idxOf up, Nat.lt_of_lt_of_le hidx
        (by unfold dirs; split_ifs <;> simp)⟩, hidx, ?_⟩
      show stepDir v ((dirs v).getD ((dirs v).idxOf up) up) = w
      rw [List.getD_eq_getElem _ _ hidx, List.getElem_idxOf hidx, stepDir_up v hb]
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · show v.1.val - 1 = w.1.val; omega
      · show v.2.val = w.2.val; exact h1
  · rintro ⟨p, hp, hw⟩
    have hmem : (dirs v).getD p.val up ∈ dirs v := by
      rw [List.getD_eq_getElem _ _ hp]
      exact List.getElem_mem hp
    rw [← hw]
    exact stepDir_adj v _ ((mem_dirs v _).1 hmem)

end MobilityMatters.Graphs.GridPortGraph
