module

public import MobilityMatters.Techniques.GraphDFS.CoverDFSSimRun

@[expose] public section

namespace MobilityMatters.Survey.Dispersion.CoverSim

open Classical
open MobilityMatters.Survey.Dispersion.CoverDFS
open MobilityMatters.Survey.Dispersion.CoverAbs

variable {n D k : ℕ} {C : Ctx n D k} {σ : LS n D k}

/-- Any optional port fits below the size of the port type. -/
theorem oe_oN_le (p : Option (Fin D)) : oe (oN p) ≤ D := by
  cases p with
  | none => simp [oe, oN]
  | some p => simp only [oN, Option.map_some, oe]; omega

/-- A present optional port, encoded by `ooe`, is at most `D + 1`: one more than the bound of
`oe_oN_le`. Used in `recR_bounded` to bound the depth field of the round records. -/
theorem ooe_oN_le (p : Option (Fin D)) : ooe (some (oN p)) ≤ D + 1 := by
  simp only [ooe]
  have := oe_oN_le p
  omega

/-- The parent port `actPu` that a free agent on the head reads off a visiting coverer, encoded by
`oe`, is at most `D`, since the reverse port is a `Fin D`. Used in `recR_bounded`. -/
theorem actPu_le : oe (actPu C σ) ≤ D := by
  unfold actPu
  split_ifs with h
  · simp only [oe]
    have := (Classical.choose (Classical.choose_spec h)).isLt
    omega
  · simp [oe]

/-- The record used in every round of a cycle has fields bounded by `D + k + 4`. -/
theorem recR_bounded (hI : SInv C σ) (r : ℕ) (hr : r < 4) (a : Fin k) :
    Bounded (recR C σ r a) (D + k + 4) := by
  obtain ⟨v, hv⟩ := hI.baseLe
  have hb : σ.base ≤ D := hv.trans (C.G.degree_le v)
  have hc := hI.cntLe
  have hop : ∀ p : Option (Fin D), oe (oN p) ≤ D + k + 4 :=
    fun p => (oe_oN_le p).trans (by omega)
  have hflag : ∀ b : Bool, be b ≤ D + k + 4 := by
    intro b; cases b <;> simp [be] <;> omega
  have hrev : ∀ x (p : Option (Fin D)),
      oe (p.map (fun q => (C.G.rev x q).val)) ≤ D + k + 4 := by
    intro x p
    cases p with
    | none => simp [oe]
    | some q => simp only [Option.map_some, oe]; have := (C.G.rev x q).isLt; omega
  have hdep : ∀ p : Option (Fin D), ooe (some (oN p)) ≤ D + k + 4 :=
    fun p => (ooe_oN_le p).trans (by omega)
  have hact : oe (actPu C σ) ≤ D + k + 4 := (actPu_le (C := C) (σ := σ)).trans (by omega)
  unfold recR
  split
  · rename_i x hx
    split_ifs <;> simp only [Bounded, setRec]
    all_goals repeat' first | apply And.intro | exact hop _ | exact hflag _ | exact hrev _ _ | exact hdep _ | (simp only [oe, ooe]; omega) | omega
  · rcases hp : probePort C σ a with _ | p <;> simp only [hp] <;> split_ifs <;>
      simp only [Bounded, grpRec]
    all_goals repeat' first | apply And.intro | exact hop _ | exact hflag _ | exact hrev _ _ | exact hdep _ | exact hact | (cases σ.mode <;> simp [modeCode] <;> omega) | (simp only [oe, ooe]; omega) | omega

/-- A valid optional port is bounded by any upper bound on actual degrees. -/
theorem oe_oN_le_pv (B : ℕ) (hd : ∀ v, deg C v ≤ B) (p : Option (Fin D))
    (hp : PVo C p) : oe (oN p) ≤ B := by
  cases p with
  | none => simp [oe, oN]
  | some q =>
    obtain ⟨v, hv⟩ := hp q rfl
    simp only [oN, Option.map_some, oe]
    have := hd v
    omega

/-- The parent port read from a coverer is a valid port on its covered node. -/
theorem actPu_le_degree (B : ℕ) (hd : ∀ v, deg C v ≤ B) (hI : SInv C σ) :
    oe (actPu C σ) ≤ B := by
  unfold actPu
  split_ifs with h
  · let x := Classical.choose h
    let q := Classical.choose (Classical.choose_spec h)
    have hq := Classical.choose_spec (Classical.choose_spec h)
    have hp : q.val < deg C x := (hI.cov x q hq.1.1 hq.1.2.1).1
    have hv := rev_lt C.G hp
    have hb := hd (C.G.nbr x q)
    simp only [oe]
    change (C.G.rev x q).val + 1 ≤ B
    change C.G.degree (C.G.nbr x q) ≤ B at hb
    omega
  · simp [oe]

/-- Field bound expressed using actual graph degrees instead of the port-type capacity. -/
theorem recR_bounded_degree (B : ℕ) (hd : ∀ v, deg C v ≤ B)
    (hI : SInv C σ) (r : ℕ) (hr : r < 4) (a : Fin k) :
    Bounded (recR C σ r a) (B + k + 4) := by
  obtain ⟨v, hv⟩ := hI.baseLe
  have hb : σ.base ≤ B := hv.trans (hd v)
  have hc := hI.cntLe
  have hop : ∀ p : Option (Fin D), PVo C p → oe (oN p) ≤ B + k + 4 :=
    fun p hp => (oe_oN_le_pv B hd p hp).trans (by omega)
  have hpar : ∀ x, oe (oN (σ.sd x).par) ≤ B + k + 4 := fun x => hop _ (hI.pv x).1
  have hps : ∀ x, oe (oN (σ.sd x).ps) ≤ B + k + 4 := fun x => hop _ (hI.pv x).2.1
  have hlc : ∀ x, oe (oN (σ.sd x).lc) ≤ B + k + 4 := fun x => hop _ (hI.pv x).2.2.1
  have hcov : ∀ x, oe (oN (σ.sd x).cov) ≤ B + k + 4 := fun x => hop _ (hI.pv x).2.2.2.1
  have hlcu : ∀ x, oe (oN (σ.sd x).lcu) ≤ B + k + 4 := fun x => hop _ (hI.pv x).2.2.2.2
  have hlch : oe (oN σ.lcH) ≤ B + k + 4 := hop _ hI.pvG.1
  have hptr : oe (oN σ.ptr) ≤ B + k + 4 := hop _ hI.pvG.2
  have hdep : ∀ x, ooe (some (oN (σ.sd x).lcu)) ≤ B + k + 4 := by
    intro x
    have ht := oe_oN_le_pv B hd _ (hI.pv x).2.2.2.2
    simp only [ooe]
    omega
  have hflag : ∀ b : Bool, be b ≤ B + k + 4 := by
    intro b; cases b <;> simp [be] <;> omega
  have hrev : ∀ x, σ.occ x → oe ((σ.sd x).cov.map (fun q => (C.G.rev x q).val)) ≤ B + k + 4 := by
    intro x hx
    rcases hq : (σ.sd x).cov with _ | q
    · simp [oe]
    · have hvalid := (hI.cov x q hx hq).1
      have hv := rev_lt C.G hvalid
      have hb := hd (C.G.nbr x q)
      change C.G.degree (C.G.nbr x q) ≤ B at hb
      simp only [Option.map_some, oe]
      omega
  have hact : oe (actPu C σ) ≤ B + k + 4 :=
    (actPu_le_degree B hd hI).trans (by omega)
  unfold recR
  split
  · rename_i x hx
    have ho : σ.occ x := ⟨a, hx⟩
    split_ifs <;> simp only [Bounded, setRec]
    all_goals repeat' first | apply And.intro | exact hpar _ | exact hps _ | exact hlc _ | exact hcov _ | exact hlcu _ | exact hflag _ | exact hrev _ ho | (simp [oN, oe, ooe]) | omega
  · rcases hp : probePort C σ a with _ | p
    · simp only [hp]; split_ifs <;> simp only [Bounded, grpRec]
      all_goals repeat' first | apply And.intro | exact hlch | exact hptr | exact hflag _ | exact hdep _ | exact hact | (cases σ.mode <;> simp [modeCode] <;> omega) | (simp only [oe, ooe]; omega) | omega
    · have hvalid := (probePort_spec C σ hp).2.2.2
      have hpB := (hd σ.head)
      have hrevB := hd (C.G.nbr σ.head p)
      have hrev := rev_lt C.G hvalid
      change C.G.degree (C.G.nbr σ.head p) ≤ B at hrevB
      simp only [hp]; split_ifs <;> simp only [Bounded, grpRec]
      all_goals repeat' first | apply And.intro | exact hlch | exact hptr | exact hflag _ | exact hdep _ | exact hact | (cases σ.mode <;> simp [modeCode] <;> omega) | (simp only [oe, ooe]; omega) | omega

end MobilityMatters.Survey.Dispersion.CoverSim
