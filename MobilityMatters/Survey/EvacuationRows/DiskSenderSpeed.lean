module

public import MobilityMatters.Survey.EvacuationRows.DiskSenderReceiver

@[expose] public section

/-!
# The sender's speed in the sender/receiver disk evacuation

[Georgiou2022Asymmetric], Lemma 11: the sender's S4 curve has speed at most `1` on the
whole parameter interval `[0, π/2]`.  The paper's argument is computer assisted (plots of
the speed and of its derivatives).  The proof here is exact; its mathematics is in
`proof/disk-sender-speed.md`.

With `s = sin u`, `c = cos u`, `p = π/2` and `w = π/2 - u`, the inequality
`speedSq u ≤ 1` is `G(w) ≤ 0` for a quadratic polynomial `G` in `w` with a non-negative
leading coefficient (`GG`).  So it is enough to check it at an algebraic lower bound and
at an algebraic upper bound of `w`:

* `w ≤ p * c` (Jordan's inequality);
* `c ≤ w` (`sin w ≤ w`), used for `1/2 ≤ s`;
* `(p - s) * c ≤ w` (`u ≤ tan u`), used for `s ≤ 1/2`.

At `w = r * c` the inequality is `Lr ≤ D * Rr` with `D ^ 2 = QQ * (1 + s)`, and
`QQ * (1 + s) * Rr ^ 2 - Lr ^ 2` is `s * (1 - s)` (or `1 - s`) times a polynomial in
`(s, p)` whose coefficients in the Bernstein basis are all positive (`bernI`, `bernII`,
`bernIII`).  Only `3 < π < 3.2` is used.
-/

namespace MobilityMatters.Survey.EvacuationRows.DiskSenderSpeed

noncomputable section

/-! ## The polynomials -/

/-- `-(x y' - y x') (1 + s) / 2`. -/
def tau0 (s p : ℝ) : ℝ := p + p * s + (2 - p) * s ^ 2

/-- `(sin 2u · y - cos 2u · x) (1 + s) / cos u`. -/
def bb (s p : ℝ) : ℝ := p + 2 * s + (4 - 2 * p) * s ^ 2

/-- `(x ^ 2 + y ^ 2) (1 + s)`. -/
def QQ (s p : ℝ) : ℝ := p ^ 2 + (4 * p - p ^ 2) * s + (8 - 4 * p) * s ^ 2

/-- `-(sin 2u · x + cos 2u · y)`. -/
def aa (s p : ℝ) : ℝ := 2 * s * (p - 1 + (2 - p) * s)

/-- The part of `G (r c)` without the square root. -/
def Lr (r s p : ℝ) : ℝ := QQ s p ^ 2 + r ^ 2 * (1 - s) * (1 + s) * tau0 s p ^ 2

/-- The cofactor of the square root in `G (r c)`. -/
def Rr (r s p : ℝ) : ℝ := QQ s p * aa s p + 2 * r * (1 - s) * tau0 s p * bb s p

/-- The quadratic polynomial in `w`: `speedSq u ≤ 1` is `GG s c p d w ≤ 0`. -/
def GG (s c p dd w : ℝ) : ℝ :=
  tau0 s p ^ 2 * w ^ 2 - (2 * dd * c * tau0 s p * bb s p) * w +
    (QQ s p ^ 2 - dd * (1 + s) * QQ s p * aa s p)

/-! ## The three certificates -/

/-- Row 0 of the Bernstein form of case I. -/
def bernI_0 (Y Y' : ℝ) : ℝ :=
  6834375000 * Y' ^ 8
  + 59231250000 * Y * Y' ^ 7
  + 224532000000 * Y ^ 2 * Y' ^ 6
  + 486259200000 * Y ^ 3 * Y' ^ 5
  + 658022400000 * Y ^ 4 * Y' ^ 4
  + 569769984000 * Y ^ 5 * Y' ^ 3
  + 308281344000 * Y ^ 6 * Y' ^ 2
  + 95294586880 * Y ^ 7 * Y'
  + 12884901888 * Y ^ 8

/-- Row 1 of the Bernstein form of case I. -/
def bernI_1 (Y Y' : ℝ) : ℝ :=
  119601562500 * Y' ^ 8
  + 1033357500000 * Y * Y' ^ 7
  + 3904706250000 * Y ^ 2 * Y' ^ 6
  + 8428276800000 * Y ^ 3 * Y' ^ 5
  + 11366438400000 * Y ^ 4 * Y' ^ 4
  + 9807298560000 * Y ^ 5 * Y' ^ 3
  + 5287103692800 * Y ^ 6 * Y' ^ 2
  + 1628228812800 * Y ^ 7 * Y'
  + 219311767552 * Y ^ 8

/-- Row 2 of the Bernstein form of case I. -/
def bernI_2 (Y Y' : ℝ) : ℝ :=
  948839062500 * Y' ^ 8
  + 8169052500000 * Y * Y' ^ 7
  + 30755801250000 * Y ^ 2 * Y' ^ 6
  + 66137634000000 * Y ^ 3 * Y' ^ 5
  + 88850592000000 * Y ^ 4 * Y' ^ 4
  + 76360261632000 * Y ^ 5 * Y' ^ 3
  + 40999164313600 * Y ^ 6 * Y' ^ 2
  + 12573894246400 * Y ^ 7 * Y'
  + 1686445752320 * Y ^ 8

/-- Row 3 of the Bernstein form of case I. -/
def bernI_3 (Y Y' : ℝ) : ℝ :=
  4501037109375 * Y' ^ 8
  + 38596331250000 * Y * Y' ^ 7
  + 144714606750000 * Y ^ 2 * Y' ^ 6
  + 309886605600000 * Y ^ 3 * Y' ^ 5
  + 414516834880000 * Y ^ 4 * Y' ^ 4
  + 354680025088000 * Y ^ 5 * Y' ^ 3
  + 189579939020800 * Y ^ 6 * Y' ^ 2
  + 57875732889600 * Y ^ 7 * Y'
  + 7726277066752 * Y ^ 8

/-- Row 4 of the Bernstein form of case I. -/
def bernI_4 (Y Y' : ℝ) : ℝ :=
  14170580859375 * Y' ^ 8
  + 120962497500000 * Y * Y' ^ 7
  + 451449128250000 * Y ^ 2 * Y' ^ 6
  + 962174800400000 * Y ^ 3 * Y' ^ 5
  + 1280890089600000 * Y ^ 4 * Y' ^ 4
  + 1090660096000000 * Y ^ 5 * Y' ^ 3
  + 580087008460800 * Y ^ 6 * Y' ^ 2
  + 176202018979840 * Y ^ 7 * Y'
  + 23402605707264 * Y ^ 8

/-- Row 5 of the Bernstein form of case I. -/
def bernI_5 (Y Y' : ℝ) : ℝ :=
  31041773437500 * Y' ^ 8
  + 263634210000000 * Y * Y' ^ 7
  + 978859311750000 * Y ^ 2 * Y' ^ 6
  + 2075366859200000 * Y ^ 3 * Y' ^ 5
  + 2748222001600000 * Y ^ 4 * Y' ^ 4
  + 2327547364352000 * Y ^ 5 * Y' ^ 3
  + 1231237734809600 * Y ^ 6 * Y' ^ 2
  + 371937674526720 * Y ^ 7 * Y'
  + 49125286477824 * Y ^ 8

/-- Row 6 of the Bernstein form of case I. -/
def bernI_6 (Y Y' : ℝ) : ℝ :=
  48174956250000 * Y' ^ 8
  + 406835136250000 * Y * Y' ^ 7
  + 1501945654250000 * Y ^ 2 * Y' ^ 6
  + 3166080578800000 * Y ^ 3 * Y' ^ 5
  + 4168198248960000 * Y ^ 4 * Y' ^ 4
  + 3509467499520000 * Y ^ 5 * Y' ^ 3
  + 1845473041203200 * Y ^ 6 * Y' ^ 2
  + 554161306992640 * Y ^ 7 * Y'
  + 72752620896256 * Y ^ 8

/-- Row 7 of the Bernstein form of case I. -/
def bernI_7 (Y Y' : ℝ) : ℝ :=
  52800760937500 * Y' ^ 8
  + 443114417500000 * Y * Y' ^ 7
  + 1625599588250000 * Y ^ 2 * Y' ^ 6
  + 3405077229600000 * Y ^ 3 * Y' ^ 5
  + 4454336247200000 * Y ^ 4 * Y' ^ 4
  + 3726401904640000 * Y ^ 5 * Y' ^ 3
  + 1946948147609600 * Y ^ 6 * Y' ^ 2
  + 580852116357120 * Y ^ 7 * Y'
  + 75760924098560 * Y ^ 8

/-- Row 8 of the Bernstein form of case I. -/
def bernI_8 (Y Y' : ℝ) : ℝ :=
  39862006250000 * Y' ^ 8
  + 332228308750000 * Y * Y' ^ 7
  + 1210398540750000 * Y ^ 2 * Y' ^ 6
  + 2517840866000000 * Y ^ 3 * Y' ^ 5
  + 3270870794720000 * Y ^ 4 * Y' ^ 4
  + 2717326611456000 * Y ^ 5 * Y' ^ 3
  + 1409843917619200 * Y ^ 6 * Y' ^ 2
  + 417675982929920 * Y ^ 7 * Y'
  + 54096509796352 * Y ^ 8

/-- Row 9 of the Bernstein form of case I. -/
def bernI_9 (Y Y' : ℝ) : ℝ :=
  19592917187500 * Y' ^ 8
  + 162064645000000 * Y * Y' ^ 7
  + 585994565500000 * Y ^ 2 * Y' ^ 6
  + 1209786866400000 * Y ^ 3 * Y' ^ 5
  + 1559772233920000 * Y ^ 4 * Y' ^ 4
  + 1286052310016000 * Y ^ 5 * Y' ^ 3
  + 662229570764800 * Y ^ 6 * Y' ^ 2
  + 194715030650880 * Y ^ 7 * Y'
  + 25029564694528 * Y ^ 8

/-- Row 10 of the Bernstein form of case I. -/
def bernI_10 (Y Y' : ℝ) : ℝ :=
  5570123437500 * Y' ^ 8
  + 45694665000000 * Y * Y' ^ 7
  + 163867642000000 * Y ^ 2 * Y' ^ 6
  + 335537916800000 * Y ^ 3 * Y' ^ 5
  + 429079343360000 * Y ^ 4 * Y' ^ 4
  + 350904678400000 * Y ^ 5 * Y' ^ 3
  + 179227021721600 * Y ^ 6 * Y' ^ 2
  + 52271982182400 * Y ^ 7 * Y'
  + 6665111863296 * Y ^ 8

/-- Row 11 of the Bernstein form of case I. -/
def bernI_11 (Y Y' : ℝ) : ℝ :=
  676800000000 * Y' ^ 8
  + 5502720000000 * Y * Y' ^ 7
  + 19558528000000 * Y ^ 2 * Y' ^ 6
  + 39694489600000 * Y ^ 3 * Y' ^ 5
  + 50313725440000 * Y ^ 4 * Y' ^ 4
  + 40786165760000 * Y ^ 5 * Y' ^ 3
  + 20649840640000 * Y ^ 6 * Y' ^ 2
  + 5970165760000 * Y ^ 7 * Y'
  + 754647040000 * Y ^ 8

/-- The cofactor of case I in the Bernstein basis (scaled by `100000000`). -/
def bernI (X X' Y Y' : ℝ) : ℝ :=
  X' ^ 11 * bernI_0 Y Y'
  + X * X' ^ 10 * bernI_1 Y Y'
  + X ^ 2 * X' ^ 9 * bernI_2 Y Y'
  + X ^ 3 * X' ^ 8 * bernI_3 Y Y'
  + X ^ 4 * X' ^ 7 * bernI_4 Y Y'
  + X ^ 5 * X' ^ 6 * bernI_5 Y Y'
  + X ^ 6 * X' ^ 5 * bernI_6 Y Y'
  + X ^ 7 * X' ^ 4 * bernI_7 Y Y'
  + X ^ 8 * X' ^ 3 * bernI_8 Y Y'
  + X ^ 9 * X' ^ 2 * bernI_9 Y Y'
  + X ^ 10 * X' * bernI_10 Y Y'
  + X ^ 11 * bernI_11 Y Y'

theorem bernI_nonneg {X X' Y Y' : ℝ} (hX : 0 ≤ X) (hX' : 0 ≤ X') (hY : 0 ≤ Y)
    (hY' : 0 ≤ Y') : 0 ≤ bernI X X' Y Y' := by
  unfold bernI bernI_0 bernI_1 bernI_2 bernI_3 bernI_4 bernI_5 bernI_6 bernI_7 bernI_8 bernI_9 bernI_10 bernI_11
  positivity

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The polynomial identity of case I: checked by `ring`, nothing is trusted. -/
theorem certI_identity (X Y : ℝ) :
    100000000 * (QQ X (3 / 2 + Y / 10) * (1 + X) * Rr (3 / 2 + Y / 10) X (3 / 2 + Y / 10) ^ 2 -
        Lr (3 / 2 + Y / 10) X (3 / 2 + Y / 10) ^ 2) =
      X * (1 - X) * bernI X (1 - X) Y (1 - Y) := by
  unfold bernI bernI_0 bernI_1 bernI_2 bernI_3 bernI_4 bernI_5 bernI_6 bernI_7 bernI_8 bernI_9 bernI_10 bernI_11 Lr Rr QQ aa tau0 bb
  ring

/-- Row 0 of the Bernstein form of case II. -/
def bernII_0 (Y Y' : ℝ) : ℝ :=
  6998400000000 * Y' ^ 8
  + 60652800000000 * Y * Y' ^ 7
  + 229920768000000 * Y ^ 2 * Y' ^ 6
  + 497929420800000 * Y ^ 3 * Y' ^ 5
  + 673814937600000 * Y ^ 4 * Y' ^ 4
  + 583444463616000 * Y ^ 5 * Y' ^ 3
  + 315680096256000 * Y ^ 6 * Y' ^ 2
  + 97581656965120 * Y ^ 7 * Y'
  + 13194139533312 * Y ^ 8

/-- Row 1 of the Bernstein form of case II. -/
def bernII_1 (Y Y' : ℝ) : ℝ :=
  111391200000000 * Y' ^ 8
  + 966712320000000 * Y * Y' ^ 7
  + 3668965632000000 * Y ^ 2 * Y' ^ 6
  + 7953909350400000 * Y ^ 3 * Y' ^ 5
  + 10772899430400000 * Y ^ 4 * Y' ^ 4
  + 9334809427968000 * Y ^ 5 * Y' ^ 3
  + 5053646425292800 * Y ^ 6 * Y' ^ 2
  + 1562852699668480 * Y ^ 7 * Y'
  + 211381110439936 * Y ^ 8

/-- Row 2 of the Bernstein form of case II. -/
def bernII_2 (Y Y' : ℝ) : ℝ :=
  818715600000000 * Y' ^ 8
  + 7115960160000000 * Y * Y' ^ 7
  + 27042567552000000 * Y ^ 2 * Y' ^ 6
  + 58691057126400000 * Y ^ 3 * Y' ^ 5
  + 79567280947200000 * Y ^ 4 * Y' ^ 4
  + 68999479558144000 * Y ^ 5 * Y' ^ 3
  + 37377941071462400 * Y ^ 6 * Y' ^ 2
  + 11564690681364480 * Y ^ 7 * Y'
  + 1564682355736576 * Y ^ 8

/-- Row 3 of the Bernstein form of case II. -/
def bernII_3 (Y Y' : ℝ) : ℝ :=
  3680992350000000 * Y' ^ 8
  + 32048107920000000 * Y * Y' ^ 7
  + 121970260080000000 * Y ^ 2 * Y' ^ 6
  + 265046556864000000 * Y ^ 3 * Y' ^ 5
  + 359701545102080000 * Y ^ 4 * Y' ^ 4
  + 312198033129472000 * Y ^ 5 * Y' ^ 3
  + 169238989609369600 * Y ^ 6 * Y' ^ 2
  + 52390019968532480 * Y ^ 7 * Y'
  + 7090930741936128 * Y ^ 8

/-- Row 4 of the Bernstein form of case II. -/
def bernII_4 (Y Y' : ℝ) : ℝ :=
  11302666425000000 * Y' ^ 8
  + 98598192840000000 * Y * Y' ^ 7
  + 375883352568000000 * Y ^ 2 * Y' ^ 6
  + 817985333113600000 * Y ^ 3 * Y' ^ 5
  + 1111450204009600000 * Y ^ 4 * Y' ^ 4
  + 965628235522048000 * Y ^ 5 * Y' ^ 3
  + 523873945898188800 * Y ^ 6 * Y' ^ 2
  + 162271433064448000 * Y ^ 7 * Y'
  + 21973025641463808 * Y ^ 8

/-- Row 5 of the Bernstein form of case II. -/
def bernII_5 (Y Y' : ℝ) : ℝ :=
  25052386387500000 * Y' ^ 8
  + 219049410060000000 * Y * Y' ^ 7
  + 836737178700000000 * Y ^ 2 * Y' ^ 6
  + 1823961086947200000 * Y ^ 3 * Y' ^ 5
  + 2481858451098560000 * Y ^ 4 * Y' ^ 4
  + 2158772924052480000 * Y ^ 5 * Y' ^ 3
  + 1172292098768896000 * Y ^ 6 * Y' ^ 2
  + 363390088490516480 * Y ^ 7 * Y'
  + 49233394596315136 * Y ^ 8

/-- Row 6 of the Bernstein form of case II. -/
def bernII_6 (Y Y' : ℝ) : ℝ :=
  41294282981250000 * Y' ^ 8
  + 362074395620000000 * Y * Y' ^ 7
  + 1386387643374000000 * Y ^ 2 * Y' ^ 6
  + 3028271398190400000 * Y ^ 3 * Y' ^ 5
  + 4127619343513120000 * Y ^ 4 * Y' ^ 4
  + 3595395193666560000 * Y ^ 5 * Y' ^ 3
  + 1954691296339558400 * Y ^ 6 * Y' ^ 2
  + 606476749934428160 * Y ^ 7 * Y'
  + 82225171200475136 * Y ^ 8

/-- Row 7 of the Bernstein form of case II. -/
def bernII_7 (Y Y' : ℝ) : ℝ :=
  51354585040625000 * Y' ^ 8
  + 451844833110000000 * Y * Y' ^ 7
  + 1735230866128000000 * Y ^ 2 * Y' ^ 6
  + 3799742563796000000 * Y ^ 3 * Y' ^ 5
  + 5190080549426800000 * Y ^ 4 * Y' ^ 4
  + 4528804468155904000 * Y ^ 5 * Y' ^ 3
  + 2465705916391936000 * Y ^ 6 * Y' ^ 2
  + 765915852313067520 * Y ^ 7 * Y'
  + 103935800379441152 * Y ^ 8

/-- Row 8 of the Bernstein form of case II. -/
def bernII_8 (Y Y' : ℝ) : ℝ :=
  48338942492187500 * Y' ^ 8
  + 427176678142500000 * Y * Y' ^ 7
  + 1646599524792000000 * Y ^ 2 * Y' ^ 6
  + 3617004981946800000 * Y ^ 3 * Y' ^ 5
  + 4953560014113640000 * Y ^ 4 * Y' ^ 4
  + 4331980006949248000 * Y ^ 5 * Y' ^ 3
  + 2362856758342297600 * Y ^ 6 * Y' ^ 2
  + 735060583783137280 * Y ^ 7 * Y'
  + 99867011070820352 * Y ^ 8

/-- Row 9 of the Bernstein form of case II. -/
def bernII_9 (Y Y' : ℝ) : ℝ :=
  34193033472656250 * Y' ^ 8
  + 303886017043750000 * Y * Y' ^ 7
  + 1176971996834750000 * Y ^ 2 * Y' ^ 6
  + 2595820203145400000 * Y ^ 3 * Y' ^ 5
  + 3567063958364660000 * Y ^ 4 * Y' ^ 4
  + 3128294219545600000 * Y ^ 5 * Y' ^ 3
  + 1710322411200819200 * Y ^ 6 * Y' ^ 2
  + 533091110417899520 * Y ^ 7 * Y'
  + 72540150270656512 * Y ^ 8

/-- Row 10 of the Bernstein form of case II. -/
def bernII_10 (Y Y' : ℝ) : ℝ :=
  17834979121484375 * Y' ^ 8
  + 159707607161875000 * Y * Y' ^ 7
  + 622467046150125000 * Y ^ 2 * Y' ^ 6
  + 1380102609237700000 * Y ^ 3 * Y' ^ 5
  + 1904845880453870000 * Y ^ 4 * Y' ^ 4
  + 1676691381763584000 * Y ^ 5 * Y' ^ 3
  + 919499593328460800 * Y ^ 6 * Y' ^ 2
  + 287324376344371200 * Y ^ 7 * Y'
  + 39178475448303616 * Y ^ 8

/-- Row 11 of the Bernstein form of case II. -/
def bernII_11 (Y Y' : ℝ) : ℝ :=
  6620541584375000 * Y' ^ 8
  + 59904809348437500 * Y * Y' ^ 7
  + 235484570896437500 * Y ^ 2 * Y' ^ 6
  + 525804031782750000 * Y ^ 3 * Y' ^ 5
  + 729988885653825000 * Y ^ 4 * Y' ^ 4
  + 645688750279472000 * Y ^ 5 * Y' ^ 3
  + 355530519694860800 * Y ^ 6 * Y' ^ 2
  + 111468264694958080 * Y ^ 7 * Y'
  + 15241338274019328 * Y ^ 8

/-- Row 12 of the Bernstein form of case II. -/
def bernII_12 (Y Y' : ℝ) : ℝ :=
  1641238996875000 * Y' ^ 8
  + 15074003806875000 * Y * Y' ^ 7
  + 59971639749656250 * Y ^ 2 * Y' ^ 6
  + 135221764201525000 * Y ^ 3 * Y' ^ 5
  + 189239139508127500 * Y ^ 4 * Y' ^ 4
  + 168490973809840000 * Y ^ 5 * Y' ^ 3
  + 93280516864832000 * Y ^ 6 * Y' ^ 2
  + 29377573100979200 * Y ^ 7 * Y'
  + 4031779799180288 * Y ^ 8

/-- Row 13 of the Bernstein form of case II. -/
def bernII_13 (Y Y' : ℝ) : ℝ :=
  240175975000000 * Y' ^ 8
  + 2256776608750000 * Y * Y' ^ 7
  + 9139204347625000 * Y ^ 2 * Y' ^ 6
  + 20898283198337500 * Y ^ 3 * Y' ^ 5
  + 29578410122076250 * Y ^ 4 * Y' ^ 4
  + 26577568518616000 * Y ^ 5 * Y' ^ 3
  + 14824392819054400 * Y ^ 6 * Y' ^ 2
  + 4697502195297280 * Y ^ 7 * Y'
  + 647947257160192 * Y ^ 8

/-- Row 14 of the Bernstein form of case II. -/
def bernII_14 (Y Y' : ℝ) : ℝ :=
  15281993750000 * Y' ^ 8
  + 149175882500000 * Y * Y' ^ 7
  + 621347673875000 * Y ^ 2 * Y' ^ 6
  + 1451561862725000 * Y ^ 3 * Y' ^ 5
  + 2089021732994375 * Y ^ 4 * Y' ^ 4
  + 1902057389162000 * Y ^ 5 * Y' ^ 3
  + 1072242974832800 * Y ^ 6 * Y' ^ 2
  + 342702215686400 * Y ^ 7 * Y'
  + 47602974615296 * Y ^ 8

/-- The cofactor of case II in the Bernstein basis (scaled by `102400000000`). -/
def bernII (X X' Y Y' : ℝ) : ℝ :=
  X' ^ 14 * bernII_0 Y Y'
  + X * X' ^ 13 * bernII_1 Y Y'
  + X ^ 2 * X' ^ 12 * bernII_2 Y Y'
  + X ^ 3 * X' ^ 11 * bernII_3 Y Y'
  + X ^ 4 * X' ^ 10 * bernII_4 Y Y'
  + X ^ 5 * X' ^ 9 * bernII_5 Y Y'
  + X ^ 6 * X' ^ 8 * bernII_6 Y Y'
  + X ^ 7 * X' ^ 7 * bernII_7 Y Y'
  + X ^ 8 * X' ^ 6 * bernII_8 Y Y'
  + X ^ 9 * X' ^ 5 * bernII_9 Y Y'
  + X ^ 10 * X' ^ 4 * bernII_10 Y Y'
  + X ^ 11 * X' ^ 3 * bernII_11 Y Y'
  + X ^ 12 * X' ^ 2 * bernII_12 Y Y'
  + X ^ 13 * X' * bernII_13 Y Y'
  + X ^ 14 * bernII_14 Y Y'

theorem bernII_nonneg {X X' Y Y' : ℝ} (hX : 0 ≤ X) (hX' : 0 ≤ X') (hY : 0 ≤ Y)
    (hY' : 0 ≤ Y') : 0 ≤ bernII X X' Y Y' := by
  unfold bernII bernII_0 bernII_1 bernII_2 bernII_3 bernII_4 bernII_5 bernII_6 bernII_7 bernII_8 bernII_9 bernII_10 bernII_11 bernII_12 bernII_13 bernII_14
  positivity

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The polynomial identity of case II: checked by `ring`, nothing is trusted. -/
theorem certII_identity (X Y : ℝ) :
    102400000000 * (QQ (X / 2) (3 / 2 + Y / 10) * (1 + (X / 2)) * Rr (3 / 2 + Y / 10 - X / 2) (X / 2) (3 / 2 + Y / 10) ^ 2 -
        Lr (3 / 2 + Y / 10 - X / 2) (X / 2) (3 / 2 + Y / 10) ^ 2) =
      (X / 2) * (1 - X / 2) * bernII X (1 - X) Y (1 - Y) := by
  unfold bernII bernII_0 bernII_1 bernII_2 bernII_3 bernII_4 bernII_5 bernII_6 bernII_7 bernII_8 bernII_9 bernII_10 bernII_11 bernII_12 bernII_13 bernII_14 Lr Rr QQ aa tau0 bb
  ring

/-- Row 0 of the Bernstein form of case III. -/
def bernIII_0 (Y Y' : ℝ) : ℝ :=
  955124609375 * Y' ^ 8
  + 8113498437500 * Y * Y' ^ 7
  + 30104511968750 * Y ^ 2 * Y' ^ 6
  + 63733383387500 * Y ^ 3 * Y' ^ 5
  + 84213035114375 * Y ^ 4 * Y' ^ 4
  + 71123079482000 * Y ^ 5 * Y' ^ 3
  + 37497160215200 * Y ^ 6 * Y' ^ 2
  + 11283885128960 * Y ^ 7 * Y'
  + 1484014528256 * Y ^ 8

/-- Row 1 of the Bernstein form of case III. -/
def bernIII_1 (Y Y' : ℝ) : ℝ :=
  16827337109375 * Y' ^ 8
  + 142382864687500 * Y * Y' ^ 7
  + 526340096718750 * Y ^ 2 * Y' ^ 6
  + 1110373078137500 * Y ^ 3 * Y' ^ 5
  + 1462251780394375 * Y ^ 4 * Y' ^ 4
  + 1231008905838000 * Y ^ 5 * Y' ^ 3
  + 647020085184800 * Y ^ 6 * Y' ^ 2
  + 194134408119040 * Y ^ 7 * Y'
  + 25459957374720 * Y ^ 8

/-- Row 2 of the Bernstein form of case III. -/
def bernIII_2 (Y Y' : ℝ) : ℝ :=
  132181665625000 * Y' ^ 8
  + 1114341820625000 * Y * Y' ^ 7
  + 4104871024000000 * Y ^ 2 * Y' ^ 6
  + 8630484209400000 * Y ^ 3 * Y' ^ 5
  + 11328609992525000 * Y ^ 4 * Y' ^ 4
  + 9507228023036000 * Y ^ 5 * Y' ^ 3
  + 4981892444537600 * Y ^ 6 * Y' ^ 2
  + 1490406467694080 * Y ^ 7 * Y'
  + 194905394067456 * Y ^ 8

/-- Row 3 of the Bernstein form of case III. -/
def bernIII_3 (Y Y' : ℝ) : ℝ :=
  616287859375000 * Y' ^ 8
  + 5177229351875000 * Y * Y' ^ 7
  + 19006311697500000 * Y ^ 2 * Y' ^ 6
  + 39829105498100000 * Y ^ 3 * Y' ^ 5
  + 52113752629805000 * Y ^ 4 * Y' ^ 4
  + 43599282654312000 * Y ^ 5 * Y' ^ 3
  + 22777468032784000 * Y ^ 6 * Y' ^ 2
  + 6794138728243200 * Y ^ 7 * Y'
  + 885936013066240 * Y ^ 8

/-- Row 4 of the Bernstein form of case III. -/
def bernIII_4 (Y Y' : ℝ) : ℝ :=
  1907714426562500 * Y' ^ 8
  + 15970846658750000 * Y * Y' ^ 7
  + 58434888005375000 * Y ^ 2 * Y' ^ 6
  + 122055614456200000 * Y ^ 3 * Y' ^ 5
  + 159194420692170000 * Y ^ 4 * Y' ^ 4
  + 132771673745056000 * Y ^ 5 * Y' ^ 3
  + 69153097458547200 * Y ^ 6 * Y' ^ 2
  + 20565901003130880 * Y ^ 7 * Y'
  + 2673915280482304 * Y ^ 8

/-- Row 5 of the Bernstein form of case III. -/
def bernIII_5 (Y Y' : ℝ) : ℝ :=
  4142354314062500 * Y' ^ 8
  + 34560525757500000 * Y * Y' ^ 7
  + 126031606189875000 * Y ^ 2 * Y' ^ 6
  + 262393373287200000 * Y ^ 3 * Y' ^ 5
  + 341146425123970000 * Y ^ 4 * Y' ^ 4
  + 283637531991744000 * Y ^ 5 * Y' ^ 3
  + 147278805371443200 * Y ^ 6 * Y' ^ 2
  + 43668640176783360 * Y ^ 7 * Y'
  + 5660880213876736 * Y ^ 8

/-- Row 6 of the Bernstein form of case III. -/
def bernIII_6 (Y Y' : ℝ) : ℝ :=
  6482358443750000 * Y' ^ 8
  + 53900421167500000 * Y * Y' ^ 7
  + 195906499886500000 * Y ^ 2 * Y' ^ 6
  + 406544877278800000 * Y ^ 3 * Y' ^ 5
  + 526876568485120000 * Y ^ 4 * Y' ^ 4
  + 436684830889472000 * Y ^ 5 * Y' ^ 3
  + 226049164337561600 * Y ^ 6 * Y' ^ 2
  + 66820642249646080 * Y ^ 7 * Y'
  + 8636180432486400 * Y ^ 8

/-- Row 7 of the Bernstein form of case III. -/
def bernIII_7 (Y Y' : ℝ) : ℝ :=
  7376337931250000 * Y' ^ 8
  + 61126145315000000 * Y * Y' ^ 7
  + 221431195829500000 * Y ^ 2 * Y' ^ 6
  + 458014388640000000 * Y ^ 3 * Y' ^ 5
  + 591675436323920000 * Y ^ 4 * Y' ^ 4
  + 488841613256576000 * Y ^ 5 * Y' ^ 3
  + 252259760318105600 * Y ^ 6 * Y' ^ 2
  + 74339344184115200 * Y ^ 7 * Y'
  + 9578760992915456 * Y ^ 8

/-- Row 8 of the Bernstein form of case III. -/
def bernIII_8 (Y Y' : ℝ) : ℝ :=
  6062998118750000 * Y' ^ 8
  + 50072342160000000 * Y * Y' ^ 7
  + 180783735158000000 * Y ^ 2 * Y' ^ 6
  + 372711280619200000 * Y ^ 3 * Y' ^ 5
  + 479922469249440000 * Y ^ 4 * Y' ^ 4
  + 395247692687104000 * Y ^ 5 * Y' ^ 3
  + 203320279418060800 * Y ^ 6 * Y' ^ 2
  + 59730955454545920 * Y ^ 7 * Y'
  + 7672788976599040 * Y ^ 8

/-- Row 9 of the Bernstein form of case III. -/
def bernIII_9 (Y Y' : ℝ) : ℝ :=
  3512610543750000 * Y' ^ 8
  + 28910786780000000 * Y * Y' ^ 7
  + 104031331426000000 * Y ^ 2 * Y' ^ 6
  + 213767439712000000 * Y ^ 3 * Y' ^ 5
  + 274362016993120000 * Y ^ 4 * Y' ^ 4
  + 225228952392192000 * Y ^ 5 * Y' ^ 3
  + 115492608101785600 * Y ^ 6 * Y' ^ 2
  + 33822593885470720 * Y ^ 7 * Y'
  + 4331205705007104 * Y ^ 8

/-- Row 10 of the Bernstein form of case III. -/
def bernIII_10 (Y Y' : ℝ) : ℝ :=
  1361933400000000 * Y' ^ 8
  + 11171203120000000 * Y * Y' ^ 7
  + 40062690744000000 * Y ^ 2 * Y' ^ 6
  + 82049027340800000 * Y ^ 3 * Y' ^ 5
  + 104961544021760000 * Y ^ 4 * Y' ^ 4
  + 85885878738944000 * Y ^ 5 * Y' ^ 3
  + 43899414654156800 * Y ^ 6 * Y' ^ 2
  + 12815422298521600 * Y ^ 7 * Y'
  + 1635948678348800 * Y ^ 8

/-- Row 11 of the Bernstein form of case III. -/
def bernIII_11 (Y Y' : ℝ) : ℝ :=
  317310400000000 * Y' ^ 8
  + 2593811200000000 * Y * Y' ^ 7
  + 9270622848000000 * Y ^ 2 * Y' ^ 6
  + 18923063449600000 * Y ^ 3 * Y' ^ 5
  + 24127638238720000 * Y ^ 4 * Y' ^ 4
  + 19678365818880000 * Y ^ 5 * Y' ^ 3
  + 10025903800320000 * Y ^ 6 * Y' ^ 2
  + 2917487738880000 * Y ^ 7 * Y'
  + 371252920320000 * Y ^ 8

/-- Row 12 of the Bernstein form of case III. -/
def bernIII_12 (Y Y' : ℝ) : ℝ :=
  33587200000000 * Y' ^ 8
  + 273612800000000 * Y * Y' ^ 7
  + 974618624000000 * Y ^ 2 * Y' ^ 6
  + 1982726144000000 * Y ^ 3 * Y' ^ 5
  + 2519695360000000 * Y ^ 4 * Y' ^ 4
  + 2048327680000000 * Y ^ 5 * Y' ^ 3
  + 1040220160000000 * Y ^ 6 * Y' ^ 2
  + 301727744000000 * Y ^ 7 * Y'
  + 38273024000000 * Y ^ 8

/-- The cofactor of case III in the Bernstein basis (scaled by `12800000000`). -/
def bernIII (X X' Y Y' : ℝ) : ℝ :=
  X' ^ 12 * bernIII_0 Y Y'
  + X * X' ^ 11 * bernIII_1 Y Y'
  + X ^ 2 * X' ^ 10 * bernIII_2 Y Y'
  + X ^ 3 * X' ^ 9 * bernIII_3 Y Y'
  + X ^ 4 * X' ^ 8 * bernIII_4 Y Y'
  + X ^ 5 * X' ^ 7 * bernIII_5 Y Y'
  + X ^ 6 * X' ^ 6 * bernIII_6 Y Y'
  + X ^ 7 * X' ^ 5 * bernIII_7 Y Y'
  + X ^ 8 * X' ^ 4 * bernIII_8 Y Y'
  + X ^ 9 * X' ^ 3 * bernIII_9 Y Y'
  + X ^ 10 * X' ^ 2 * bernIII_10 Y Y'
  + X ^ 11 * X' * bernIII_11 Y Y'
  + X ^ 12 * bernIII_12 Y Y'

theorem bernIII_nonneg {X X' Y Y' : ℝ} (hX : 0 ≤ X) (hX' : 0 ≤ X') (hY : 0 ≤ Y)
    (hY' : 0 ≤ Y') : 0 ≤ bernIII X X' Y Y' := by
  unfold bernIII bernIII_0 bernIII_1 bernIII_2 bernIII_3 bernIII_4 bernIII_5 bernIII_6 bernIII_7 bernIII_8 bernIII_9 bernIII_10 bernIII_11 bernIII_12
  positivity

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The polynomial identity of case III: checked by `ring`, nothing is trusted. -/
theorem certIII_identity (X Y : ℝ) :
    12800000000 * (QQ ((1 + X) / 2) (3 / 2 + Y / 10) * (1 + ((1 + X) / 2)) * Rr 1 ((1 + X) / 2) (3 / 2 + Y / 10) ^ 2 -
        Lr 1 ((1 + X) / 2) (3 / 2 + Y / 10) ^ 2) =
      ((1 - X) / 2) * bernIII X (1 - X) Y (1 - Y) := by
  unfold bernIII bernIII_0 bernIII_1 bernIII_2 bernIII_3 bernIII_4 bernIII_5 bernIII_6 bernIII_7 bernIII_8 bernIII_9 bernIII_10 bernIII_11 bernIII_12 Lr Rr QQ aa tau0 bb
  ring

/-! ## From the certificates to `G ≤ 0` at the two algebraic bounds -/

theorem certI {s p : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hp0 : 3 / 2 ≤ p) (hp1 : p ≤ 8 / 5) :
    Lr p s p ^ 2 ≤ QQ s p * (1 + s) * Rr p s p ^ 2 := by
  have h := certI_identity s (10 * p - 15)
  have hp : (3 : ℝ) / 2 + (10 * p - 15) / 10 = p := by ring
  rw [hp] at h
  have hb := bernI_nonneg hs0 (sub_nonneg.2 hs1) (by linarith : (0 : ℝ) ≤ 10 * p - 15)
    (by linarith : (0 : ℝ) ≤ 1 - (10 * p - 15))
  have := mul_nonneg (mul_nonneg hs0 (sub_nonneg.2 hs1)) hb
  linarith

theorem certII {s p : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) (hp0 : 3 / 2 ≤ p) (hp1 : p ≤ 8 / 5) :
    Lr (p - s) s p ^ 2 ≤ QQ s p * (1 + s) * Rr (p - s) s p ^ 2 := by
  have h := certII_identity (2 * s) (10 * p - 15)
  have hp : (3 : ℝ) / 2 + (10 * p - 15) / 10 = p := by ring
  have hs : (2 : ℝ) * s / 2 = s := by ring
  rw [hp, hs] at h
  have hb := bernII_nonneg (by linarith : (0 : ℝ) ≤ 2 * s) (by linarith : (0 : ℝ) ≤ 1 - 2 * s)
    (by linarith : (0 : ℝ) ≤ 10 * p - 15) (by linarith : (0 : ℝ) ≤ 1 - (10 * p - 15))
  have := mul_nonneg (mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ 1 - s)) hb
  linarith

theorem certIII {s p : ℝ} (hs0 : 1 / 2 ≤ s) (hs1 : s ≤ 1) (hp0 : 3 / 2 ≤ p) (hp1 : p ≤ 8 / 5) :
    Lr 1 s p ^ 2 ≤ QQ s p * (1 + s) * Rr 1 s p ^ 2 := by
  have h := certIII_identity (2 * s - 1) (10 * p - 15)
  have hp : (3 : ℝ) / 2 + (10 * p - 15) / 10 = p := by ring
  have hs : ((1 : ℝ) + (2 * s - 1)) / 2 = s := by ring
  have hs' : ((1 : ℝ) - (2 * s - 1)) / 2 = 1 - s := by ring
  rw [hp, hs, hs'] at h
  have hb := bernIII_nonneg (by linarith : (0 : ℝ) ≤ 2 * s - 1)
    (by linarith : (0 : ℝ) ≤ 1 - (2 * s - 1))
    (by linarith : (0 : ℝ) ≤ 10 * p - 15) (by linarith : (0 : ℝ) ≤ 1 - (10 * p - 15))
  have := mul_nonneg (sub_nonneg.2 hs1) hb
  linarith

theorem tau0_nonneg {s p : ℝ} (hs0 : 0 ≤ s) (hp0 : 3 / 2 ≤ p) (hp1 : p ≤ 8 / 5) :
    0 ≤ tau0 s p := by
  unfold tau0
  have h1 := mul_nonneg (by linarith : (0 : ℝ) ≤ p) hs0
  have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 - p) (sq_nonneg s)
  linarith

theorem bb_nonneg {s p : ℝ} (hs0 : 0 ≤ s) (hp0 : 3 / 2 ≤ p) (hp1 : p ≤ 8 / 5) :
    0 ≤ bb s p := by
  unfold bb
  have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 4 - 2 * p) (sq_nonneg s)
  linarith

theorem QQ_nonneg {s p : ℝ} (hs0 : 0 ≤ s) (hp0 : 3 / 2 ≤ p) (hp1 : p ≤ 8 / 5) :
    0 ≤ QQ s p := by
  unfold QQ
  have h1 := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ p) (by linarith : (0 : ℝ) ≤ 4 - p)) hs0
  have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 8 - 4 * p) (sq_nonneg s)
  nlinarith [sq_nonneg p]

theorem aa_nonneg {s p : ℝ} (hs0 : 0 ≤ s) (hp0 : 3 / 2 ≤ p) (hp1 : p ≤ 8 / 5) :
    0 ≤ aa s p := by
  unfold aa
  have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 - p) hs0
  exact mul_nonneg (by linarith) (by linarith)

/-- `G (r c) ≤ 0` from the squared inequality. -/
theorem GG_at {s c p dd r : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hp0 : 3 / 2 ≤ p)
    (hp1 : p ≤ 8 / 5) (hsc : s ^ 2 + c ^ 2 = 1) (hd0 : 0 ≤ dd)
    (hd : dd ^ 2 * (1 + s) = QQ s p) (hr : 0 ≤ r)
    (hcert : Lr r s p ^ 2 ≤ QQ s p * (1 + s) * Rr r s p ^ 2) :
    GG s c p dd (r * c) ≤ 0 := by
  have hc2 : c ^ 2 = (1 - s) * (1 + s) := by linear_combination hsc
  have heq : GG s c p dd (r * c) = Lr r s p - dd * (1 + s) * Rr r s p := by
    unfold GG Lr Rr
    linear_combination (tau0 s p ^ 2 * r ^ 2 - 2 * dd * r * tau0 s p * bb s p) * hc2
  rw [heq]
  have hR : 0 ≤ Rr r s p := by
    unfold Rr
    have h1 := mul_nonneg (QQ_nonneg hs0 hp0 hp1) (aa_nonneg hs0 hp0 hp1)
    have h2 := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr)
      (sub_nonneg.2 hs1)) (tau0_nonneg hs0 hp0 hp1)) (bb_nonneg hs0 hp0 hp1)
    linarith
  have hM : 0 ≤ dd * (1 + s) * Rr r s p :=
    mul_nonneg (mul_nonneg hd0 (by linarith)) hR
  have hM2 : (dd * (1 + s) * Rr r s p) ^ 2 = QQ s p * (1 + s) * Rr r s p ^ 2 := by
    rw [← hd]
    ring
  by_contra hlt
  rw [not_le] at hlt
  have hlt' : dd * (1 + s) * Rr r s p < Lr r s p := by linarith
  have := mul_self_lt_mul_self hM hlt'
  nlinarith

/-- A convex quadratic that is non-positive at both ends of an interval is non-positive
on it. -/
theorem quad_le_of_endpoints {A B C w w₁ w₂ : ℝ} (hA : 0 ≤ A) (h1 : w₁ ≤ w) (h2 : w ≤ w₂)
    (hw1 : A * w₁ ^ 2 - B * w₁ + C ≤ 0) (hw2 : A * w₂ ^ 2 - B * w₂ + C ≤ 0) :
    A * w ^ 2 - B * w + C ≤ 0 := by
  rcases eq_or_lt_of_le (le_trans h1 h2) with h | h
  · have hw : w = w₁ := le_antisymm (by rw [h]; exact h2) h1
    rw [hw]
    exact hw1
  · have key : (w₂ - w₁) * (A * w ^ 2 - B * w + C) =
        (w₂ - w) * (A * w₁ ^ 2 - B * w₁ + C) + (w - w₁) * (A * w₂ ^ 2 - B * w₂ + C) -
          A * ((w₂ - w₁) * (w - w₁) * (w₂ - w)) := by ring
    have e1 := mul_nonneg (sub_nonneg.2 h2) (neg_nonneg.2 hw1)
    have e2 := mul_nonneg (sub_nonneg.2 h1) (neg_nonneg.2 hw2)
    have e3 := mul_nonneg hA (mul_nonneg (mul_nonneg (sub_nonneg.2 (le_of_lt h))
      (sub_nonneg.2 h1)) (sub_nonneg.2 h2))
    have h3 : (w₂ - w₁) * (A * w ^ 2 - B * w + C) ≤ 0 := by
      rw [key]
      linarith
    by_contra hc
    rw [not_le] at hc
    have := mul_pos (sub_pos.2 h) hc
    linarith

/-! ## The three bounds on `π/2 - u` -/

/-- Jordan's inequality: `π/2 - u ≤ (π/2) cos u`. -/
theorem w_le {u : ℝ} (hu0 : 0 ≤ u) (hupi : u ≤ Real.pi / 2) :
    Real.pi / 2 - u ≤ Real.pi / 2 * Real.cos u := by
  have h := Real.mul_le_sin (x := Real.pi / 2 - u) (by linarith) (by linarith)
  rw [Real.sin_pi_div_two_sub] at h
  have hp := Real.pi_pos
  have h2 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ Real.pi / 2)
  have h3 : Real.pi / 2 * (2 / Real.pi * (Real.pi / 2 - u)) = Real.pi / 2 - u := by
    field_simp
  linarith

/-- `cos u ≤ π/2 - u`. -/
theorem cos_le_w {u : ℝ} (hupi : u ≤ Real.pi / 2) : Real.cos u ≤ Real.pi / 2 - u := by
  have h := Real.sin_le (x := Real.pi / 2 - u) (by linarith)
  rwa [Real.sin_pi_div_two_sub] at h

/-- `(π/2 - sin u) cos u ≤ π/2 - u` while `sin u ≤ 1/2`: from `u ≤ tan u`. -/
theorem lower_w {u : ℝ} (hu0 : 0 ≤ u) (hupi : u ≤ Real.pi / 2) (hs : Real.sin u ≤ 1 / 2) :
    (Real.pi / 2 - Real.sin u) * Real.cos u ≤ Real.pi / 2 - u := by
  have hsc := Real.sin_sq_add_cos_sq u
  have hc0 : 0 ≤ Real.cos u := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hupi
  have hs0 : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith)
  have hc : 4 / 5 ≤ Real.cos u := by nlinarith
  have hc1 : Real.cos u ≤ 1 := Real.cos_le_one u
  have hcpos : 0 < Real.cos u := by linarith
  have hp : 3 < Real.pi := Real.pi_gt_three
  have huc : u * Real.cos u ≤ Real.sin u := by
    rcases eq_or_lt_of_le hu0 with h | h
    · rw [← h]; simp
    · have hne : u ≠ Real.pi / 2 := by
        intro heq
        rw [heq, Real.sin_pi_div_two] at hs
        norm_num at hs
      have ht := Real.lt_tan h (lt_of_le_of_ne hupi hne)
      rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcpos] at ht
      exact le_of_lt ht
  have hkey : 0 ≤ (1 - Real.cos u) *
      (Real.pi / 2 * Real.cos u - Real.sin u * (1 + Real.cos u)) := by
    apply mul_nonneg (by linarith)
    nlinarith
  have hmul : (Real.pi / 2 - Real.sin u) * Real.cos u * Real.cos u ≤
      (Real.pi / 2 - u) * Real.cos u := by
    nlinarith
  exact le_of_mul_le_mul_right hmul hcpos

/-! ## The numerator inequality -/

theorem q_mul {s c p κ : ℝ} (hsc : s ^ 2 + c ^ 2 = 1) (hκ : κ * (1 + s) = 2 * s + p) :
    ((-c * κ) ^ 2 + (2 * s) ^ 2) * (1 + s) = QQ s p := by
  have hc2 : c ^ 2 = (1 - s) * (1 + s) := by linear_combination hsc
  unfold QQ
  linear_combination (κ ^ 2 * (1 + s)) * hc2 + ((1 - s) * (κ * (1 + s) + 2 * s + p)) * hκ

/-- The algebraic core: the numerator inequality of `speedSq_iff_numerator` follows from
`GG ≤ 0`.  All the quantities are real variables; no trigonometry is used. -/
theorem numerator_core {s c p w κ κ' dd S C X Y X' Y' : ℝ} (hσ : 0 < 1 + s)
    (hsc : s ^ 2 + c ^ 2 = 1) (hκ : κ * (1 + s) = 2 * s + p)
    (hκ' : κ' * (1 + s) ^ 2 = (2 - p) * c)
    (hS : S = 2 * s * c) (hC : C = 1 - 2 * s ^ 2)
    (hX : X = -c * κ) (hY : Y = 2 * s) (hX' : X' = s * κ - c * κ') (hY' : Y' = 2 * c)
    (hd : dd ^ 2 = X ^ 2 + Y ^ 2) (hG : GG s c p dd w ≤ 0) :
    ((-2 : ℝ) * S * dd * (X ^ 2 + Y ^ 2) - X * (X ^ 2 + Y ^ 2) - w * (X * Y' - Y * X') * Y) ^ 2 +
      ((-2 : ℝ) * C * dd * (X ^ 2 + Y ^ 2) - Y * (X ^ 2 + Y ^ 2) + w * (X * Y' - Y * X') * X) ^ 2 ≤
      (dd * (X ^ 2 + Y ^ 2)) ^ 2 := by
  have hc2 : c ^ 2 = (1 - s) * (1 + s) := by linear_combination hsc
  have hQ : (X ^ 2 + Y ^ 2) * (1 + s) = QQ s p := by
    rw [hX, hY]
    exact q_mul hsc hκ
  have hh : (X * Y' - Y * X') * (1 + s) = -2 * tau0 s p := by
    have h2 : (X * Y' - Y * X') * (1 + s) * (1 + s) = -2 * tau0 s p * (1 + s) := by
      rw [hX, hY, hX', hY']
      unfold tau0
      linear_combination (-2 * κ * (1 + s) ^ 2) * hsc + (2 * s * c) * hκ' +
        (-2 * (1 + s)) * hκ + (2 * s * (2 - p)) * hc2
    exact mul_right_cancel₀ (ne_of_gt hσ) h2
  have hA : S * X + C * Y = -aa s p := by
    rw [hS, hC, hX, hY]
    unfold aa
    linear_combination (-2 * s * κ) * hc2 + (-2 * s * (1 - s)) * hκ
  have hB : (S * Y - C * X) * (1 + s) = c * bb s p := by
    rw [hS, hC, hX, hY]
    unfold bb
    linear_combination ((1 - 2 * s ^ 2) * c) * hκ
  have hSC : S ^ 2 + C ^ 2 = 1 := by
    rw [hS, hC]
    linear_combination (4 * s ^ 2) * hsc
  set q := X ^ 2 + Y ^ 2 with hq
  set h := X * Y' - Y * X' with hhdef
  have hbr : (4 * q ^ 2 + w ^ 2 * h ^ 2 + 4 * dd * q * (S * X + C * Y) +
      4 * dd * w * h * (S * Y - C * X)) * (1 + s) ^ 2 = 4 * GG s c p dd w := by
    unfold GG
    linear_combination (4 * (q * (1 + s) + QQ s p) + 4 * dd * (1 + s) * (S * X + C * Y)) * hQ +
      (w ^ 2 * (h * (1 + s) - 2 * tau0 s p) + 4 * dd * w * (S * Y - C * X) * (1 + s)) * hh +
      (4 * dd * (1 + s) * QQ s p) * hA + (-8 * dd * w * tau0 s p) * hB
  have hbr0 : 4 * q ^ 2 + w ^ 2 * h ^ 2 + 4 * dd * q * (S * X + C * Y) +
      4 * dd * w * h * (S * Y - C * X) ≤ 0 := by
    by_contra hpos
    rw [not_le] at hpos
    have := mul_pos hpos (pow_pos hσ 2)
    linarith
  have hq0 : 0 ≤ q := by positivity
  have hfin : ((-2 : ℝ) * S * dd * q - X * q - w * h * Y) ^ 2 +
      ((-2 : ℝ) * C * dd * q - Y * q + w * h * X) ^ 2 - (dd * q) ^ 2 =
      q * (4 * q ^ 2 + w ^ 2 * h ^ 2 + 4 * dd * q * (S * X + C * Y) +
        4 * dd * w * h * (S * Y - C * X)) := by
    linear_combination (4 * dd ^ 2 * q ^ 2) * hSC + (3 * q ^ 2) * hd +
      (q ^ 2 + w ^ 2 * h ^ 2) * hq
  have := mul_nonneg hq0 (neg_nonneg.2 hbr0)
  linarith

/-- **The numerator inequality on the whole interval.** -/
theorem numerator_bound {u : ℝ} (hu0 : 0 ≤ u) (hupi : u ≤ Real.pi / 2) :
    numeratorX u ^ 2 + numeratorY u ^ 2 ≤ (d u * (x u ^ 2 + y u ^ 2)) ^ 2 := by
  have hsc := Real.sin_sq_add_cos_sq u
  have hs0 : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [Real.pi_pos])
  have hs1 : Real.sin u ≤ 1 := Real.sin_le_one u
  have hc0 : 0 ≤ Real.cos u := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hupi
  have hσ : 0 < 1 + Real.sin u := by linarith
  have hp0 : (3 : ℝ) / 2 ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hp1 : Real.pi / 2 ≤ 8 / 5 := by linarith [Real.pi_lt_d2]
  have hκ : k u * (1 + Real.sin u) = 2 * Real.sin u + Real.pi / 2 := by
    unfold k
    field_simp
  have hκ' : kPrime u * (1 + Real.sin u) ^ 2 = (2 - Real.pi / 2) * Real.cos u := by
    unfold kPrime
    field_simp
  have hd0 : 0 ≤ d u := le_of_lt (d_pos hu0 hupi)
  have hd2 : d u ^ 2 = x u ^ 2 + y u ^ 2 := by
    unfold d
    rw [Real.sq_sqrt (by positivity)]
  have hx : x u = -Real.cos u * k u := rfl
  have hy : y u = 2 * Real.sin u := rfl
  have hdQ : d u ^ 2 * (1 + Real.sin u) = QQ (Real.sin u) (Real.pi / 2) := by
    rw [hd2, hx, hy]
    exact q_mul hsc hκ
  -- the upper end
  have hupper : GG (Real.sin u) (Real.cos u) (Real.pi / 2) (d u) (Real.pi / 2 * Real.cos u) ≤ 0 :=
    GG_at hs0 hs1 hp0 hp1 hsc hd0 hdQ (by linarith) (certI hs0 hs1 hp0 hp1)
  have hG : GG (Real.sin u) (Real.cos u) (Real.pi / 2) (d u) (Real.pi / 2 - u) ≤ 0 := by
    have hA : 0 ≤ tau0 (Real.sin u) (Real.pi / 2) ^ 2 := sq_nonneg _
    rcases le_total (Real.sin u) (1 / 2) with hs | hs
    · have hlower : GG (Real.sin u) (Real.cos u) (Real.pi / 2) (d u)
          ((Real.pi / 2 - Real.sin u) * Real.cos u) ≤ 0 :=
        GG_at hs0 hs1 hp0 hp1 hsc hd0 hdQ (by linarith) (certII hs0 hs hp0 hp1)
      exact quad_le_of_endpoints hA (lower_w hu0 hupi hs) (w_le hu0 hupi) hlower hupper
    · have hlower : GG (Real.sin u) (Real.cos u) (Real.pi / 2) (d u) (1 * Real.cos u) ≤ 0 :=
        GG_at hs0 hs1 hp0 hp1 hsc hd0 hdQ (by norm_num) (certIII hs hs1 hp0 hp1)
      rw [one_mul] at hlower
      exact quad_le_of_endpoints hA (cos_le_w hupi) (w_le hu0 hupi) hlower hupper
  have hcos2 : Real.cos (2 * u) = 1 - 2 * Real.sin u ^ 2 := by
    rw [Real.cos_two_mul]
    linear_combination (2 : ℝ) * hsc
  exact numerator_core hσ hsc hκ hκ' (Real.sin_two_mul u) hcos2 hx hy rfl rfl hd2 hG

/-- **[Georgiou2022Asymmetric], Lemma 11, the speed.**  The squared speed of the sender's
S4 curve is at most `1` on the whole interval `[0, π/2]`. -/
theorem speedSq_le_one {u : ℝ} (hu0 : 0 ≤ u) (hupi : u ≤ Real.pi / 2) : speedSq u ≤ 1 :=
  (speedSq_iff_numerator hu0 hupi).2 (numerator_bound hu0 hupi)

/-- **[Georgiou2022Asymmetric], Lemma 11.**  The sender's S4 phase is speed compliant:
the meeting points `M_a`, `M_b` are at distance at most `(b - a) / 2`. -/
theorem senderPhaseSpeedValid :
    MobilityMatters.Survey.EvacuationRows.DiskSenderReceiver.SenderPhaseSpeedValid :=
  senderPhase_of_speedSq fun _ hu0 hupi => speedSq_le_one hu0 hupi

/-! ## The S4 curve as a unit-speed path inside the disk

Two more facts the row needs from the S4 phase, besides the speed. -/

/-- The S4 curve in physical time is `1`-Lipschitz on `[0, π/2]`. -/
theorem senderCurve_dist_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi / 2) :
    dist (senderCurve a) (senderCurve b) ≤ b - a := by
  have h := senderPhaseSpeedValid (2 * a) (2 * b) (by linarith) (by linarith) (by linarith)
  rw [← senderCurve_meeting_closed ha (le_trans hab hb),
    ← senderCurve_meeting_closed (le_trans ha hab) hb] at h
  linarith

/-- `π/2 ≤ d u`: the receiver's leg `w = π/2 - u` is shorter than the distance from the
exit to the point `(α, 0)` it aims at. -/
theorem half_pi_le_d {u : ℝ} (hu0 : 0 ≤ u) (hupi : u ≤ Real.pi / 2) : Real.pi / 2 ≤ d u := by
  have hsc := Real.sin_sq_add_cos_sq u
  have hs0 : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [Real.pi_pos])
  have hσ : 0 < 1 + Real.sin u := by linarith
  have hp3 : 3 < Real.pi := Real.pi_gt_three
  have hp4 : Real.pi ≤ 4 := Real.pi_le_four
  have hκ : k u * (1 + Real.sin u) = 2 * Real.sin u + Real.pi / 2 := by
    unfold k
    field_simp
  have hq : (x u ^ 2 + y u ^ 2) * (1 + Real.sin u) = QQ (Real.sin u) (Real.pi / 2) :=
    q_mul hsc hκ
  have hQ : (Real.pi / 2) ^ 2 * (1 + Real.sin u) ≤ QQ (Real.sin u) (Real.pi / 2) := by
    unfold QQ
    have h1 := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ Real.pi / 2)
      (by linarith : (0 : ℝ) ≤ 2 - Real.pi / 2)) hs0
    have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 - Real.pi / 2) (sq_nonneg (Real.sin u))
    nlinarith
  unfold d
  rw [Real.le_sqrt' (by linarith)]
  rw [← hq] at hQ
  exact le_of_mul_le_mul_right hQ hσ

open MobilityMatters.Survey.EvacuationRows.DiskSenderReceiver in
/-- **The S4 curve stays in the unit disk.** -/
theorem meetingPoint_norm_le_one {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) :
    ‖meetingPoint t‖ ≤ 1 := by
  rcases lt_or_eq_of_le htpi with hlt | rfl
  · have hne : t ≠ Real.pi := ne_of_lt hlt
    have hD := denominator_pos ht0 hlt
    set D := Real.sqrt (Real.sin t ^ 2 + (alpha t - Real.cos t) ^ 2) with hDdef
    -- the leg is shorter than the distance to the point aimed at
    have hu0 : (0 : ℝ) ≤ t / 2 := by linarith
    have hupi : t / 2 < Real.pi / 2 := by linarith
    have hc0 : 0 ≤ Real.cos (t / 2) :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (le_of_lt hupi)
    have hfac := denominator_factor hu0 hupi
    have h2 : 2 * (t / 2) = t := by ring
    rw [h2] at hfac
    have hw : travelTime t ≤ D := by
      have h1 := w_le hu0 (le_of_lt hupi)
      have h3 := mul_le_mul_of_nonneg_right (half_pi_le_d hu0 (le_of_lt hupi)) hc0
      rw [hDdef, hfac]
      unfold travelTime
      nlinarith
    have hw0 : 0 ≤ travelTime t := travelTime_nonneg htpi
    set lam := travelTime t / D with hlam
    have hl0 : 0 ≤ lam := div_nonneg hw0 (le_of_lt hD)
    have hl1 : lam ≤ 1 := (div_le_one hD).2 hw
    -- the point aimed at is in the disk
    have hsin0 : 0 ≤ Real.sin (t / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [Real.pi_pos])
    have hsin1 : Real.sin (t / 2) ≤ 1 := Real.sin_le_one _
    have hp3 : 3 < Real.pi := Real.pi_gt_three
    have hp4 : Real.pi ≤ 4 := Real.pi_le_four
    have ha1 : alpha t ≤ 1 := by
      unfold alpha
      nlinarith
    have ha0 : -1 ≤ alpha t := by
      unfold alpha
      nlinarith
    have hsc := Real.sin_sq_add_cos_sq t
    have hcos := Real.cos_le_one t
    have hcos' := Real.neg_one_le_cos t
    have hsq : ‖meetingPoint t‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [meetingPoint, hne, ↓reduceIte, WithLp.ofLp_toLp]
      norm_num only [Fin.isValue, one_ne_zero, ↓reduceIte]
      have e0 : Real.cos t + (alpha t - Real.cos t) * travelTime t / D =
          (1 - lam) * Real.cos t + lam * alpha t := by
        rw [hlam]; field_simp; ring
      have e1 : -Real.sin t + Real.sin t * travelTime t / D = -((1 - lam) * Real.sin t) := by
        rw [hlam]; field_simp; ring
      rw [e0, e1]
      have hac : alpha t * Real.cos t ≤ 1 := by nlinarith
      have haa : alpha t ^ 2 ≤ 1 := by nlinarith
      have k1 := mul_nonneg (mul_nonneg hl0 (sub_nonneg.2 hl1)) (sub_nonneg.2 hac)
      have k2 := mul_nonneg (sq_nonneg lam) (sub_nonneg.2 haa)
      nlinarith
    nlinarith [norm_nonneg (meetingPoint t)]
  · rw [meetingPoint_pi]
    have := MobilityMatters.Survey.EvacuationDisk.circlePoint_mem_sphere (-Real.pi)
    rw [mem_sphere_zero_iff_norm] at this
    exact le_of_eq this

/-! ## The communication condition of the generated model

The row `Claims.evacuation.obligation_Georgiou2022Asymmetric_disk_two_sr_0` is **not**
proved here: the speed bound above was the missing analytic fact, and the strategy itself
(phases S1–S3, R1–R3, the runs for every exit) is not written as a `SearchStrategy`.

In Algorithm 1 the receiver tells the sender by meeting it at `M_t`, a point and a time
that depend on the exit.  Take the exits `cycle (-t')` and `cycle (-t)` with `t' < t`.
In the run of `cycle (-t')` the sender leaves its curve at the time `2 + π/2 + t'/2`.  In
the run of `cycle (-t)` it is still on the curve then, and it has met nobody.

* **Until 10 November 2026** the generated condition asked for the channel (`Learns`) in the
  run `w` and for the discovery in `w` **or** in `w'` (now `CommOkCrossRun`); since it is
  asked for both orders of the pair, a sender that moves differently in two runs had to have
  met, **in each of the two runs**, a robot that had found the exit in one of them
  (`sender_divergence_needs_meeting_crossRun`).  Algorithm 1 does not satisfy that.
* **Since 10 November 2026** the generated `CommOk` asks for the channel and the discovery in
  the **same** run, one of the two (`proof/search-commok-repair.md`).  A sender that moves
  differently has found the exit, or met a finder, in **one** of the two runs
  (`sender_divergence_needs_meeting`), and a meeting in the run of the discovery alone is a
  witness for the pair in either order (`sender_witness_of_meeting_in_run`).  The obstruction
  is gone: what is left for the row is the strategy. -/

open MobilityMatters.Search MobilityMatters.Assemble.Search in
/-- **For the former condition** (`CommOkCrossRun`, read by no model since 10 November
2026): a sender that moves differently in two runs of the same shape has found the exit of
one of them, or has met **in the first run** a robot that had found the exit of one of them. -/
theorem sender_divergence_needs_meeting_crossRun {alg : SearchStrategy}
    {w w' : SearchInstance}
    (h : CommOkCrossRun .sr alg w w') (hshape : SameShape w w') {i : Fin alg.k}
    (hi : i ∈ alg.senders) {s : ℝ}
    (hne : alg.γ w alg.coins i s ≠ alg.γ w' alg.coins i s) :
    (Found alg w i s ∨ Found alg w' i s) ∨
      ∃ (j : Fin alg.k) (u v : ℝ), j ≠ i ∧ 0 ≤ u ∧ u ≤ v ∧ v ≤ s ∧
        alg.γ w alg.coins j v = alg.γ w alg.coins i v ∧ (Found alg w j u ∨ Found alg w' j u) := by
  have mono : ∀ (w₀ : SearchInstance) (j : Fin alg.k) (u : ℝ), u ≤ s →
      Found alg w₀ j u → Found alg w₀ j s := by
    rintro w₀ j u hus ⟨a, ha0, hau, ha⟩
    exact ⟨a, ha0, le_trans hau hus, ha⟩
  obtain ⟨j, u, hu0, hus, hL, hF⟩ := h hshape alg.coins i s hne
  rcases hL with (heq | ⟨v, huv, hvs, hmeet⟩) | ⟨_, hnot, _⟩
  · subst heq
    exact Or.inl (hF.imp (mono w j u hus) (mono w' j u hus))
  · by_cases hji : j = i
    · subst hji
      exact Or.inl (hF.imp (mono w j u hus) (mono w' j u hus))
    · exact Or.inr ⟨j, u, v, hji, hu0, huv, hvs, hmeet, hF⟩
  · exact absurd hi hnot

open MobilityMatters.Search MobilityMatters.Assemble.Search in
/-- **In the generated sender/receiver model** (since 10 November 2026): a sender that moves
differently in two runs of the same shape has found the exit of one of them, or has met, **in
one of the two runs**, a robot that had found the exit of that run. -/
theorem sender_divergence_needs_meeting {alg : SearchStrategy} {w w' : SearchInstance}
    (h : CommOk .sr alg w w') (hshape : SameShape w w') {i : Fin alg.k}
    (hi : i ∈ alg.senders) {s : ℝ}
    (hne : alg.γ w alg.coins i s ≠ alg.γ w' alg.coins i s) :
    (Found alg w i s ∨ Found alg w' i s) ∨
      ∃ (j : Fin alg.k) (u v : ℝ), j ≠ i ∧ 0 ≤ u ∧ u ≤ v ∧ v ≤ s ∧
        ((alg.γ w alg.coins j v = alg.γ w alg.coins i v ∧ Found alg w j u) ∨
          (alg.γ w' alg.coins j v = alg.γ w' alg.coins i v ∧ Found alg w' j u)) := by
  have mono : ∀ (w₀ : SearchInstance) (j : Fin alg.k) (u : ℝ), u ≤ s →
      Found alg w₀ j u → Found alg w₀ j s := by
    rintro w₀ j u hus ⟨a, ha0, hau, ha⟩
    exact ⟨a, ha0, le_trans hau hus, ha⟩
  obtain ⟨j, u, hu0, hus, ⟨hL, hF⟩ | ⟨hL, hF⟩⟩ := h hshape alg.coins i s hne
  · rcases hL with (heq | ⟨v, huv, hvs, hmeet⟩) | ⟨_, hnot, _⟩
    · subst heq
      exact Or.inl (Or.inl (mono w j u hus hF))
    · by_cases hji : j = i
      · subst hji
        exact Or.inl (Or.inl (mono w j u hus hF))
      · exact Or.inr ⟨j, u, v, hji, hu0, huv, hvs, Or.inl ⟨hmeet, hF⟩⟩
    · exact absurd hi hnot
  · rcases hL with (heq | ⟨v, huv, hvs, hmeet⟩) | ⟨_, hnot, _⟩
    · subst heq
      exact Or.inl (Or.inr (mono w' j u hus hF))
    · by_cases hji : j = i
      · subst hji
        exact Or.inl (Or.inr (mono w' j u hus hF))
      · exact Or.inr ⟨j, u, v, hji, hu0, huv, hvs, Or.inr ⟨hmeet, hF⟩⟩
    · exact absurd hi hnot

open MobilityMatters.Search MobilityMatters.Assemble.Search in
/-- **A meeting in the run of the discovery alone is a witness** of the generated condition,
for the pair in either order: if, in the run of `w'`, robot `j` found the exit of `w'` by `u`
and met robot `i` at `v ∈ [u, s]`, the clause of `CommOk .sr` for the divergence of `i` at
`s` holds for `(w, w')` and for `(w', w)` -- nothing is asked of the run of `w`.  This is the
receiver of Algorithm 1 of [Georgiou2022Asymmetric] meeting the sender in its own run. -/
theorem sender_witness_of_meeting_in_run {alg : SearchStrategy} {w w' : SearchInstance}
    {r : Fin alg.k → ℝ} {i j : Fin alg.k} {u v s : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v)
    (hvs : v ≤ s) (hmeet : alg.γ w' r j v = alg.γ w' r i v) (hF : Found alg w' j u) :
    (∃ (j : Fin alg.k) (u : ℝ), 0 ≤ u ∧ u ≤ s ∧
      ((Learns .sr alg.senders (alg.γ w r) j i u s ∧ Found alg w j u) ∨
        (Learns .sr alg.senders (alg.γ w' r) j i u s ∧ Found alg w' j u))) ∧
    (∃ (j : Fin alg.k) (u : ℝ), 0 ≤ u ∧ u ≤ s ∧
      ((Learns .sr alg.senders (alg.γ w' r) j i u s ∧ Found alg w' j u) ∨
        (Learns .sr alg.senders (alg.γ w r) j i u s ∧ Found alg w j u))) := by
  have hL : Learns .sr alg.senders (alg.γ w' r) j i u s :=
    Or.inl (Or.inr ⟨v, huv, hvs, hmeet⟩)
  exact ⟨⟨j, u, hu0, huv.trans hvs, Or.inr ⟨hL, hF⟩⟩,
    ⟨j, u, hu0, huv.trans hvs, Or.inl ⟨hL, hF⟩⟩⟩

end

end MobilityMatters.Survey.EvacuationRows.DiskSenderSpeed
