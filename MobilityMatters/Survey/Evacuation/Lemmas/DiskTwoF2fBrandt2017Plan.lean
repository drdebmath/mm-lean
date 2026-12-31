module

public import MobilityMatters.Survey.Evacuation.Lemmas.DiskTwoF2fPursuit
public import MobilityMatters.Survey.Evacuation.Lemmas.DiskTwoF2fCzyzowicz2020Plan

@[expose] public section

/-!
# Two face-to-face robots on the disk: Brandt2017

Brandt2017Collaboration, Algorithm A, Theorem 3.5 and Corollary 3.6, PDF pp. 13–21 → `b17_meeting_plan` → PROVED.

The `MeetingPlan` of parent task #434 (`Lemmas/DiskTwoF2fPursuit.lean`) for the baselines of
Algorithm `A(y, α, d)` with the source's parameters taken as exact rationals,
`y = 2.62843`, `α = π/4`, `d = 0.48793`, at the deadline `T = 5.626` (the source's evacuation
time `5.625`, Theorem 3.5, rounded up at the last digit; EF2: the score is the absolute time).
The paper's numeric maxima (`|AI₁| ≈ 0.63196`, `|AI₂| ≈ 2.5837`, `|AI₃| = y`) are not assumed:
every inequality is certified here.

| source | Lean | status |
|---|---|---|
| Algorithm `A(y, α, d)`, p. 13: deployment `OA`, arc `AB` of length `y`, cut `BP` of length `d` at angle `α` (`P = B + d(-cos α, sin α)`), back `PB`, arc `BA'`; the other robot is the reflection in `AA'` | `B17.path`, `B17.base` | DEFINED |
| unit speed of both baselines (arc ≤ chord, the two cut segments at unit speed) | `B17.base_speed` | PROVED |
| the baselines stay in the disk (`|B + u(-cos α, sin α)|² = 1 + u (u - 2 sin (y - α)) ≤ 1` for `0 ≤ u ≤ d`; `|P| ≈ 0.546`) | `B17.seg_norm`, `B17.base_inside` | PROVED |
| the detour has length `2d` | `B17.tau` (the path is built with this length), `B17.path_4`, `B17.path_5` | PROVED |
| every exit is visited by its finder at time `s ≤ T` (`s = 1 + y'` for `y' ≤ y`, or `1 + y' + 2d` beyond `B`) | `B17.core` | PROVED |
| Theorem 3.5 / Corollary 3.6: cost `≤ 5.625 < T` for every exit (worst cases `I₁`, `I₂`, `I₃`), in the fixed-midpoint form `dist p (other m) ≤ (T - s)/2`, `m = (T + s)/2` | `B17.ph1` … `B17.ph5b`, `B17.core` | PROVED |
| the plan | `b17_meeting_plan` | PROVED |

Coordinates: `O = (0, 0)`, `A = (0, 1)`, `AA'` the `y`-axis; robot `0` explores clockwise,
`B = (sin y, cos y)`, `P = B + d(-cos α, sin α)`; robot `1` is the reflection `x ↦ -x`.  An exit
at arc distance `y' ∈ [0, π]` from `A` on the side of robot `1` is found by robot `1` (the other
side is symmetric).  In the Lean code the source's `y` is `B17.chi` and the exit's arc distance
is the variable `y`.

Method (as in `DiskTwoF2fCzyzowicz2020Plan.lean`): a pickup and return by `T` is the same as the
fixed-midpoint inequality, so `B17.core` checks `dist² ≤ ((T - s)/2)²` directly, split by the
phase of robot `0` at time `m`:
* `ph1` arc `AB` (`y' ≤ 2y - T + 1 = 0.63086`), `ph4` arc `BA'` for exits found before the cut
  (`y' ∈ [2.58258, y]`), `ph5a` arc `BA'` and `ph5b` waiting at `A'` for exits beyond `B`
  (`s = 1 + y' + 2d`): the distance is a chord, `2 - 2 cos z ≤ (ρ₀ + ρ₁ z)²`, with `cos z ≥` its
  Taylor polynomial of degree 14;
* `ph2` (`BP`, `y' ∈ [0.63086, 1.60672]`) and `ph3` (`PB`, `y' ∈ [1.60672, 2.58258]`): the claim is
  `c₀ + c₁ y' + (d₀ + d₁ y') sin y' + (e₀ + e₁ y') cos y' ≤ 0` with coefficients built from
  `sin y, cos y, cos α = sin α = √2/2` and `sin (y - α)` (Taylor bounds of degree 16–19 and exact
  bounds of `√2`, rational enclosures of width `≤ 6·10⁻⁹`); `C20.seg_reduce` replaces `sin y'`,
  `cos y'` by their Taylor polynomials (degrees 13, 12) and the coefficients by rationals within
  `10⁻⁷`.
All phase boundaries in `y'` are exact rationals because `τ = 2d` is rational.
The resulting rational polynomials (degree 14) are bounded on their rational intervals by exact
Bernstein certificates checked by `linear_combination` (`B17.arc*_cert`, `B17.seg*_cert*`, one
piece each).  Margins of these polynomials (squared form): `4.1·10⁻3` (`AB`), `4.1·10⁻3` (`BP`), `3.1·10⁻4` (`PB`), `3.2·10⁻4` (`BA'`, early exits), `1.1·10⁻3` (`BA'`, late exits), `5.5·10⁻3` (`A'`); the smallest slack of the
distance inequality is `≈ 1.57·10⁻⁴`, at `y' = 2y + 4d - T + 1 = 2.58258` (robot `0` back at `B`,
between `PB` and the arc `BA'`).  Rational endpoints and coefficients were computed offline;
nothing is assumed from them, each one is checked in Lean.  SE-f2f-hop is immaterial (two
robots, one exit).

The generic helpers (Taylor bounds, `C20.pt*`, `C20.arc_gen`, `C20.chord`, `C20.seg_reduce`,
`PathLip`, `mirror_dist`, `pickup_of_core`) are those of `Lemmas/DiskTwoF2fCzyzowicz2020Plan.lean`;
the declarations of this file are private except `b17_meeting_plan`.
-/

namespace MobilityMatters.Survey.Evacuation.DiskTwoF2f

/-! ### The parameters of Algorithm `A(y, α, d)` and enclosures of its constants -/

/-- The deadline `T = 5.626` (the source's `5.625`, rounded up at the last digit). -/
noncomputable def B17.T : ℝ := 5626 / 1000
/-- The source's `y = 2.62843` (arc explored before the cut). -/
noncomputable def B17.chi : ℝ := 262843 / 100000
/-- The source's `α = π/4` (angle of the cut). -/
noncomputable def B17.alpha : ℝ := Real.pi / 4
/-- The source's `d = 0.48793` (length of the cut `BP`). -/
noncomputable def B17.d : ℝ := 48793 / 100000
/-- The length of the detour `BP + PB`. -/
noncomputable def B17.tau : ℝ := 2 * B17.d
/-- `sin B17.chi`, where `B17.chi` is the source's `y`. Used as the `x`-coordinate of `B` in the baseline path. -/
noncomputable def B17.sc : ℝ := Real.sin B17.chi
/-- `cos B17.chi`, where `B17.chi` is the source's `y`. Used as the `y`-coordinate of `B` in the baseline path. -/
noncomputable def B17.cc : ℝ := Real.cos B17.chi
/-- `sin B17.alpha`, where `B17.alpha = π / 4`. Used as the `y`-component of the cut direction `(-cos α, sin α)` at `B`. -/
noncomputable def B17.sp : ℝ := Real.sin B17.alpha
/-- `cos B17.alpha`, where `B17.alpha = π / 4`. Used as the negated `x`-component of the cut direction `(-cos α, sin α)` at `B`. -/
noncomputable def B17.cp : ℝ := Real.cos B17.alpha
/-- `sin (y - α)`, the inner product of the chord direction at `B` with the cut direction. -/
noncomputable def B17.k : ℝ := B17.sc * B17.cp - B17.cc * B17.sp

/-- Rational enclosure of `B17.sc = sin B17.chi`: `7670859208663 / 15625000000000 ≤ B17.sc` and `B17.sc ≤ 24546749506457 / 50000000000000`. No hypothesis is needed; the bounds come from Taylor bounds for `sin` at `B17.chi`. -/
private theorem B17.sc_b : (7670859208663 / 15625000000000 : ℝ) ≤ B17.sc ∧ B17.sc ≤ (24546749506457 / 50000000000000 : ℝ) := by
  have h0 : (0:ℝ) ≤ B17.chi := by norm_num [B17.chi]
  have hl := C20.sin_ge19 h0
  have hu := C20.sin_le17 h0
  simp only [B17.sc, B17.chi] at hl hu ⊢
  constructor
  · refine le_trans ?_ hl; norm_num
  · refine le_trans hu ?_; norm_num

/-- Rational enclosure of `B17.cc = cos B17.chi`: `-871196210041113 / 1000000000000000 ≤ B17.cc` and `B17.cc ≤ -871196204441029 / 1000000000000000`. No hypothesis is needed; the bounds come from Taylor bounds for `cos` at `B17.chi`. -/
private theorem B17.cc_b : (-871196210041113 / 1000000000000000 : ℝ) ≤ B17.cc ∧ B17.cc ≤ (-871196204441029 / 1000000000000000 : ℝ) := by
  have h0 : (0:ℝ) ≤ B17.chi := by norm_num [B17.chi]
  have hl := C20.cos_ge18 h0
  have hu := C20.cos_le16 h0
  simp only [B17.cc, B17.chi] at hl hu ⊢
  constructor
  · refine le_trans ?_ hl; norm_num
  · refine le_trans hu ?_; norm_num

/-- Rational enclosure of `√2 / 2`: `707106781186547 / 1000000000000000 ≤ Real.sqrt 2 / 2` and `Real.sqrt 2 / 2 ≤ 176776695296637 / 250000000000000`. No hypothesis is needed. -/
private theorem B17.sqrt2_b : (707106781186547 / 1000000000000000 : ℝ) ≤ Real.sqrt 2 / 2 ∧ Real.sqrt 2 / 2 ≤ (176776695296637 / 250000000000000 : ℝ) := by
  have h0 := Real.sqrt_nonneg 2
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  constructor <;> nlinarith

/-- `sin α = √2/2` for `α = π/4`. -/
private theorem B17.sp_b : (707106781186547 / 1000000000000000 : ℝ) ≤ B17.sp ∧ B17.sp ≤ (176776695296637 / 250000000000000 : ℝ) := by
  rw [B17.sp, B17.alpha, Real.sin_pi_div_four]; exact B17.sqrt2_b

/-- `cos α = √2/2` for `α = π/4`. -/
private theorem B17.cp_b : (707106781186547 / 1000000000000000 : ℝ) ≤ B17.cp ∧ B17.cp ≤ (176776695296637 / 250000000000000 : ℝ) := by
  rw [B17.cp, B17.alpha, Real.cos_pi_div_four]; exact B17.sqrt2_b

/-- Rational enclosure of `B17.k = B17.sc * B17.cp - B17.cc * B17.sp`, i.e. `sin (y - α)` for the local parameters: `963172203998497 / 1000000000000000 ≤ B17.k` and `B17.k ≤ 481586104253079 / 500000000000000`. No hypothesis is needed; the bounds are assembled from `B17.sc_b`, `B17.cc_b`, `B17.sp_b` and `B17.cp_b`. -/
private theorem B17.k_b : (963172203998497 / 1000000000000000 : ℝ) ≤ B17.k ∧ B17.k ≤ (481586104253079 / 500000000000000 : ℝ) := by
  have hs := B17.sc_b; have hc := B17.cc_b; have hp := B17.sp_b; have hq := B17.cp_b
  have hnc : (871196204441029 / 1000000000000000 : ℝ) ≤ -B17.cc ∧ -B17.cc ≤ (871196210041113 / 1000000000000000 : ℝ) := ⟨by linarith, by linarith⟩
  have p1 := C20.mul_mem hs hq (by norm_num) (by norm_num)
  have p2 := C20.mul_mem hnc hp (by norm_num) (by norm_num)
  have e : B17.k = B17.sc * B17.cp + (-B17.cc) * B17.sp := by simp only [B17.k]; ring
  rw [e]
  constructor <;> linarith [p1.1, p1.2, p2.1, p2.2]

/-! ### Bernstein certificates of the polynomial bounds -/

/-- Bernstein certificate for the arc `AB` phase (`B17.ph1`): if `2313 / 1000 ≤ z` and `z ≤ 325929 / 100000`, then `2 - 2 * C20.Lc14 z - ((771 / 250) + (-1 / 3) * z) ^ 2 ≤ 0`, where `C20.Lc14 z` is the degree-14 Taylor polynomial of `cos`. -/
private theorem B17.arcA1_cert {z : ℝ} (h0 : (2313 / 1000 : ℝ) ≤ z) (h1 : z ≤ (325929 / 100000 : ℝ)) :
    2 - 2 * C20.Lc14 z - ((771 / 250 : ℝ) + (-1 / 3 : ℝ) * z) ^ 2 ≤ 0 := by
  unfold C20.Lc14
  linear_combination (64019108002724802989316745541914001075892546824609375000000000000000000 / 14791861912051818688640401353602835946409140901513841948892522672116741 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 0) (pow_nonneg (sub_nonneg.2 h1) 14)) +
    (27939032271174827216152247517716046368049369340805851562500000000000000000 / 513488920661227420191373932703641304996774462723980513368697572760624009 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 1) (pow_nonneg (sub_nonneg.2 h1) 13)) +
    (111984160010421682318799482650959058708247757665277439570312500000000000000 / 355492329688542060132489645717905518843920781885832663101406011911201237 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 2) (pow_nonneg (sub_nonneg.2 h1) 12)) +
    (131767206496700263148139061888731654972405779676586728410937500000000000000 / 118497443229514020044163215239301839614640260628610887700468670637067079 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 3) (pow_nonneg (sub_nonneg.2 h1) 11)) +
    (28762096432808064843271688331940756210406036171413311943902343750000000000 / 10772494839046729094923928658118349055876387329873717063678970057915189 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 4) (pow_nonneg (sub_nonneg.2 h1) 10)) +
    (148800469310446126368270139473583210765552538748572777380676640625000000000 / 32317484517140187284771785974355047167629161989621151191036910173745567 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 5) (pow_nonneg (sub_nonneg.2 h1) 9)) +
    (3009375203402879782446114928397243443865104553497136710066387890625000000 / 512975944716510909282091840862778526470304158565415098270427145615009 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 6) (pow_nonneg (sub_nonneg.2 h1) 8)) +
    (140538183881242878740719724934391758921593607227964032285681948218750000000 / 25135821291109034554822500202276147797044903769705339815250930135135441 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 7) (pow_nonneg (sub_nonneg.2 h1) 7)) +
    (42936386458310792303545024380039563136118087874685998499451644092070312500 / 10772494839046729094923928658118349055876387329873717063678970057915189 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 8) (pow_nonneg (sub_nonneg.2 h1) 6)) +
    (7537216173849044113401867328745603327087228406958801122947264307585156250 / 3590831613015576364974642886039449685292129109957905687892990019305063 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 9) (pow_nonneg (sub_nonneg.2 h1) 5)) +
    (1267031730432276221128718363259848454755931890460944518315027626189578125 / 1595925161340256162210952393795310971240946271092402527952440008580028 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 10) (pow_nonneg (sub_nonneg.2 h1) 4)) +
    (290620716991219849612232734084493940273528132395214311784767484927615693125 / 1421969318754168240529958582871622075375683127543330652405624047644804948 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 11) (pow_nonneg (sub_nonneg.2 h1) 3)) +
    (244045228589912023318753629813480110995951387782348417289955239705644344975 / 7583836366688897282826445775315317735336976680231096812829994920772293056 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 12) (pow_nonneg (sub_nonneg.2 h1) 2)) +
    (66841637543027870720194006817441497813628281800943465443242484331597970881 / 28168535076273047050498227165456894445537341955144073876225695420011374208 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 13) (pow_nonneg (sub_nonneg.2 h1) 1)) +
    (7368194456416989711641145145042586503665197459225632336288859144920724719733 / 828154931242427583284647878664432696698797853481235771961035445348334401715200 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 14) (pow_nonneg (sub_nonneg.2 h1) 0))


/-- Bernstein certificate for the `BA'` phase with exits found before the cut (`B17.ph4`): if `5017 / 5000 ≤ z` and `z ≤ 67011 / 62500`, then `2 - 2 * C20.Lc14 z - ((3321591 / 5000000) + (1 / 3) * z) ^ 2 ≤ 0`, where `C20.Lc14 z` is the degree-14 Taylor polynomial of `cos`. -/
private theorem B17.arcA4_cert {z : ℝ} (h0 : (5017 / 5000 : ℝ) ≤ z) (h1 : z ≤ (67011 / 62500 : ℝ)) :
    2 - 2 * C20.Lc14 z - ((3321591 / 5000000 : ℝ) + (1 / 3 : ℝ) * z) ^ 2 ≤ 0 := by
  unfold C20.Lc14
  linear_combination (28721190482012524588172421676460873193486014849305266588939832150936126708984375 / 21003676569293106454706291039151091290598035456752995431966790656 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 0) (pow_nonneg (sub_nonneg.2 h1) 14)) +
    (13366617454775531929845043354273695007246720794149455099173825562000274658203125 / 750131306046182373382367537112538974664215552026892693998813952 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 1) (pow_nonneg (sub_nonneg.2 h1) 13)) +
    (562193047546091626823046919240355397569288946045098500950857708454132080078125 / 5245673468854422191485087672115657165484024839348899958033664 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 2) (pow_nonneg (sub_nonneg.2 h1) 12)) +
    (947127817807612602887099614085445076144650299160493640437119880580902099609375 / 2404267006558276837763998516386342867513511384701579147432096 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 3) (pow_nonneg (sub_nonneg.2 h1) 11)) +
    (431605323133671401152833788952788898855921679968628034110039754474639892578125 / 437139455737868515957090639342971430457002069945741663169472 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 4) (pow_nonneg (sub_nonneg.2 h1) 10)) +
    (64911660168433319601584365170804425878647351006305508459522025072784423828125 / 36428287978155709663090886611914285871416839162145138597456 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 5) (pow_nonneg (sub_nonneg.2 h1) 9)) +
    (28929993502284624613416847730105585953759300595012535239606448745794677734375 / 12142762659385236554363628870638095290472279720715046199152 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 6) (pow_nonneg (sub_nonneg.2 h1) 8)) +
    (259079348363879661337746234804921502824514481802494918094437015048095703125 / 108417523744511040663960972059268707950645354649241483921 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 7) (pow_nonneg (sub_nonneg.2 h1) 7)) +
    (779834081417839779670281354252898443313079033625388362975004374895478515625 / 433670094978044162655843888237074831802581418596965935684 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 8) (pow_nonneg (sub_nonneg.2 h1) 6)) +
    (108731576531073498635236821572100295019662168908322115605982682326334765625 / 108417523744511040663960972059268707950645354649241483921 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 9) (pow_nonneg (sub_nonneg.2 h1) 5)) +
    (14568060963185101148793728208271011927583057390287616413875841263386515625 / 36139174581503680221320324019756235983548451549747161307 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 10) (pow_nonneg (sub_nonneg.2 h1) 4)) +
    (44002516966598405949285312323154807619486139260382272823339179065278855000 / 397530920396540482434523564217318595819032967047218774377 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 11) (pow_nonneg (sub_nonneg.2 h1) 3)) +
    (22259435043737168557005059471386549944310098668892797479141741331773037900 / 1192592761189621447303570692651955787457098901141656323131 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 12) (pow_nonneg (sub_nonneg.2 h1) 2)) +
    (695597513066869786662773334737923256043126266388998527469015711975390864 / 469809269559547842877164212256831067786129870146713096991 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 13) (pow_nonneg (sub_nonneg.2 h1) 1)) +
    (260395013828201987382409571377399931628480531545273639550495127493162192 / 43065849709625218930406719456876181213728571430115367224175 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 14) (pow_nonneg (sub_nonneg.2 h1) 0))


/-- Bernstein certificate for the `BA'` phase with exits found after the cut (`B17.ph5a`): if `508547 / 1000000 ≤ z` and `z ≤ 515471 / 1000000`, then `2 - 2 * C20.Lc14 z - ((678063 / 2000000) + (1 / 3) * z) ^ 2 ≤ 0`, where `C20.Lc14 z` is the degree-14 Taylor polynomial of `cos`. -/
private theorem B17.arcA5a_cert {z : ℝ} (h0 : (508547 / 1000000 : ℝ) ≤ z) (h1 : z ≤ (515471 / 1000000 : ℝ)) :
    2 - 2 * C20.Lc14 z - ((678063 / 2000000 : ℝ) + (1 / 3 : ℝ) * z) ^ 2 ≤ 0 := by
  unfold C20.Lc14
  linear_combination (18528860769695876919938284809851063265638121328317182592192753431171025702136262777129615587 / 1951793345373633829546407049025155206793307638776297822565171200 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 0) (pow_nonneg (sub_nonneg.2 h1) 14)) +
    (17476193191072039811956208567764520323732549342749918053701739914386576681418149631443662191 / 139413810383830987824743360644653943342379117055449844468940800 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 1) (pow_nonneg (sub_nonneg.2 h1) 13)) +
    (213488326401939499487050635458250245365141413299094430675542800169993378125226321602236662319 / 278827620767661975649486721289307886684758234110899688937881600 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 2) (pow_nonneg (sub_nonneg.2 h1) 12)) +
    (18160785564705310631661292579106297835299078100540157378555642567660872749941175236118612897 / 6336991381083226719306516392938815606471778047974992930406400 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 3) (pow_nonneg (sub_nonneg.2 h1) 11)) +
    (186031462372381361404886544177449676088443234159530358466629868576198528369070381945138350231 / 25347965524332906877226065571755262425887112191899971721625600 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 4) (pow_nonneg (sub_nonneg.2 h1) 10)) +
    (172276796350078632720573154950904640050208236714836671883536585974091522945496763177103415283 / 12673982762166453438613032785877631212943556095949985860812800 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 5) (pow_nonneg (sub_nonneg.2 h1) 9)) +
    (158504649618399923402620944525640483585205208921715098787735215821774850578308818489997334719 / 8449321841444302292408688523918420808629037397299990573875200 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 6) (pow_nonneg (sub_nonneg.2 h1) 8)) +
    (144715028658171498968860137002689231335459961963846749555484591604316909688972531619868795067 / 7393156611263764505857602458428618207550407722637491752140800 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 7) (pow_nonneg (sub_nonneg.2 h1) 7)) +
    (130907939957493374437722980770846679048499651515448368603507850719847003611991702784492657831 / 8449321841444302292408688523918420808629037397299990573875200 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 8) (pow_nonneg (sub_nonneg.2 h1) 6)) +
    (117083390011736486943298108904494213882832546754470932634811527809794354527130137739436502083 / 12673982762166453438613032785877631212943556095949985860812800 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 9) (pow_nonneg (sub_nonneg.2 h1) 5)) +
    (103241385323539864477262834733651773355721218280980872599612602427740597419596900743249047119 / 25347965524332906877226065571755262425887112191899971721625600 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 10) (pow_nonneg (sub_nonneg.2 h1) 4)) +
    (8125630218437071887234451561379248022453788796456347081627971146931320520455039159317415297 / 6336991381083226719306516392938815606471778047974992930406400 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 11) (pow_nonneg (sub_nonneg.2 h1) 3)) +
    (6864094342427906021803731277594563650846948710849669520966401177788991323279742233123993221 / 25347965524332906877226065571755262425887112191899971721625600 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 12) (pow_nonneg (sub_nonneg.2 h1) 2)) +
    (430844111466179477141043308537828973758315268140177348550626465416980281622896699082901181 / 12673982762166453438613032785877631212943556095949985860812800 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 13) (pow_nonneg (sub_nonneg.2 h1) 1)) +
    (4336268132123717198049285436677708024393948527190445008065090105384310729963168932870527229 / 2306664862714294525827571967029728880755727209462897426667929600 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 14) (pow_nonneg (sub_nonneg.2 h1) 0))


/-- Bernstein certificate for the waiting-at-`A'` phase (`B17.ph5b`): if `0 ≤ z` and `z ≤ 127137 / 250000`, then `2 - 2 * C20.Lc14 z - ((158921 / 625000) + (1 / 2) * z) ^ 2 ≤ 0`, where `C20.Lc14 z` is the degree-14 Taylor polynomial of `cos`. -/
private theorem B17.arcA5b_cert {z : ℝ} (h0 : (0 : ℝ) ≤ z) (h1 : z ≤ (127137 / 250000 : ℝ)) :
    2 - 2 * C20.Lc14 z - ((158921 / 625000 : ℝ) + (1 / 2 : ℝ) * z) ^ 2 ≤ 0 := by
  unfold C20.Lc14
  linear_combination (240858881387710571289062500000000000000000000000000000000000000000000000000 / 288275298716379887774289575989176111656764993643445994404398286651831489 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 0) (pow_nonneg (sub_nonneg.2 h1) 14)) +
    (3853742859997749328613281250000000000000000000000000000000000000000000000000 / 288275298716379887774289575989176111656764993643445994404398286651831489 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 1) (pow_nonneg (sub_nonneg.2 h1) 13)) +
    (27457920056141018867492675781250000000000000000000000000000000000000000000000 / 288275298716379887774289575989176111656764993643445994404398286651831489 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 2) (pow_nonneg (sub_nonneg.2 h1) 12)) +
    (116575730418994426727294921875000000000000000000000000000000000000000000000000 / 288275298716379887774289575989176111656764993643445994404398286651831489 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 3) (pow_nonneg (sub_nonneg.2 h1) 11)) +
    (331201792386288389015146970748901367187500000000000000000000000000000000000000 / 288275298716379887774289575989176111656764993643445994404398286651831489 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 4) (pow_nonneg (sub_nonneg.2 h1) 10)) +
    (667868498809020364760844707489013671875000000000000000000000000000000000000000 / 288275298716379887774289575989176111656764993643445994404398286651831489 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 5) (pow_nonneg (sub_nonneg.2 h1) 9)) +
    (328842861417939326594433026992974675369262695312500000000000000000000000000000 / 96091766238793295924763191996392037218921664547815331468132762217277163 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 6) (pow_nonneg (sub_nonneg.2 h1) 8)) +
    (361154794207476114834722181031688027954101562500000000000000000000000000000000 / 96091766238793295924763191996392037218921664547815331468132762217277163 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 7) (pow_nonneg (sub_nonneg.2 h1) 7)) +
    (2068781557649023835843570805088875935898743908022308349609375000000000000000000 / 672642363671553071473342343974744260532451651834707320276929335520940141 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 8) (pow_nonneg (sub_nonneg.2 h1) 6)) +
    (3745778193804351791654745077365517877671530969401550292968750000000000000000000 / 2017927091014659214420027031924232781597354955504121960830788006562820423 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 9) (pow_nonneg (sub_nonneg.2 h1) 5)) +
    (1625398580388765125991041669825834651382387412992411282797205810546875000000000 / 2017927091014659214420027031924232781597354955504121960830788006562820423 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 10) (pow_nonneg (sub_nonneg.2 h1) 4)) +
    (482708908811947268583996446965343045727155689292643178063823242187500000000000 / 2017927091014659214420027031924232781597354955504121960830788006562820423 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 11) (pow_nonneg (sub_nonneg.2 h1) 3)) +
    (1960630262187607767732587189460972015548269351234077984766825215122326826171875 / 44394396002322502717240594702333121195141809021090683138277336144382049306 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 12) (pow_nonneg (sub_nonneg.2 h1) 2)) +
    (90061431684555938698978843480565209009502622574736661112713886997326826171875 / 22197198001161251358620297351166560597570904510545341569138668072191024653 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 13) (pow_nonneg (sub_nonneg.2 h1) 1)) +
    (3692359861028605141898846113671414805219871181597984349165647499406433634108428677 / 51710592463505251165041844709277619568101179147766427719465441140976211031628800 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 14) (pow_nonneg (sub_nonneg.2 h1) 0))


/-- Bernstein certificate for the cut `BP` segment, used by `B17.ph2`: if `h0 : (31543 / 50000 : ℝ) ≤ y` and `h1 : y ≤ (5021 / 3125 : ℝ)`, then the polynomial expression in `y`, `C20.Us13 y` and `C20.Uc12 y` stated in the conclusion (the linear, `Us13`- and `Uc12`-coefficient terms, plus the `(1 / 10000000 : ℝ) * (5 + 5 * (5021 / 3125 : ℝ))` slack term) is `≤ 0`. No other hypothesis on `y` is needed. -/
private theorem B17.segP2_cert {y : ℝ} (h0 : (31543 / 50000 : ℝ) ≤ y) (h1 : y ≤ (5021 / 3125 : ℝ)) :
    (-2642846096027 / 1000000000000 : ℝ) + (129299724013 / 125000000000 : ℝ) * y + ((1427955362713 / 1000000000000 : ℝ) + (-707106781187 / 1000000000000 : ℝ) * y) * C20.Us13 y + ((2188477803861 / 1000000000000 : ℝ) + (-707106781187 / 1000000000000 : ℝ) * y) * C20.Uc12 y + (1 / 10000000 : ℝ) * (5 + 5 * (5021 / 3125 : ℝ)) ≤ 0 := by
  unfold C20.Us13 C20.Uc12
  linear_combination (1204895696829152831392509890510588046044294565503174487770580755275380373947330249151 / 207654936942750476554288412714242403777310180027312147997719946033951718400000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 0) (pow_nonneg (sub_nonneg.2 h1) 14)) +
    (1025177010219733378440001150315195312057526648908554545900348555515682612298734818909 / 3012850647606870753577845273755749161947580737003412861574061717010460200000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 1) (pow_nonneg (sub_nonneg.2 h1) 13)) +
    (66776526566850262443514638761698281113227698384197151173758288932664240406576488909 / 12290183294433621955154380487348627117501786223207395122971114230229150000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 2) (pow_nonneg (sub_nonneg.2 h1) 12)) +
    (507900524703158716339769023142525544549311937678574568626112863257595642647273110093 / 12674251522384672641252954877578271714923717042682626220563961549923810937500000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 3) (pow_nonneg (sub_nonneg.2 h1) 11)) +
    (49999445934152377159122601506915810287669294825904553908888276498778180224130771871 / 288051170963288014573930792672233448066448114606423323194635489770995703125000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 4) (pow_nonneg (sub_nonneg.2 h1) 10)) +
    (247771532844804939204162862916666907386589513288981169801592225852075428508625059 / 500088838477930580857518737278183069559805754525040491657353280852423095703125 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 5) (pow_nonneg (sub_nonneg.2 h1) 9)) +
    (212436421255402911000657629827694166148813827641773351832217701001180727794297808 / 214323787919113106081793744547792744097059609082160210710294263222467041015625 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 6) (pow_nonneg (sub_nonneg.2 h1) 8)) +
    (2156704984637506489781475466351468442979296177600485972378798943705701135906492928 / 1500266515433791742572556211834549208679417263575121474972059842557269287109375 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 7) (pow_nonneg (sub_nonneg.2 h1) 7)) +
    (109746664967427153301662776340653456876723140559475433224024419789418648344351744 / 71441262639704368693931248182597581365686536360720070236764754407489013671875 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 8) (pow_nonneg (sub_nonneg.2 h1) 6)) +
    (5458598421903933143686009076771379579698605915087116121595442910485331275201642496 / 4500799546301375227717668635503647626038251790725364424916179527671807861328125 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 9) (pow_nonneg (sub_nonneg.2 h1) 5)) +
    (3150696804524995731498785681872149845589937335053695794989158721317854815173738496 / 4500799546301375227717668635503647626038251790725364424916179527671807861328125 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 10) (pow_nonneg (sub_nonneg.2 h1) 4)) +
    (4745189887252247699553488495553126426189090634549381209978205023661353004911558656 / 16502931669771709168298118330180041295473589899326336224692658268129962158203125 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 11) (pow_nonneg (sub_nonneg.2 h1) 3)) +
    (3944326759684863100741878493384435964096203930004923681122399558062321024823721984 / 49508795009315127504894354990540123886420769697979008674077974804389886474609375 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 12) (pow_nonneg (sub_nonneg.2 h1) 2)) +
    (8587365621092605878694225796258798302987813531577270848198858307952219768487936 / 642971363757339318245381233643378232291178827246480632130882789667401123046875 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 13) (pow_nonneg (sub_nonneg.2 h1) 1)) +
    (10456822270960332939202132069146661327070165054928740338306715734154454495133696 / 10216100557477724723232168490111454135293174699582970043857359880270928955078125 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 14) (pow_nonneg (sub_nonneg.2 h1) 0))


/-- Bernstein certificate for the return segment `PB`, used by `B17.ph3`: if `h0 : (5021 / 3125 : ℝ) ≤ y` and `h1 : y ≤ (129129 / 50000 : ℝ)`, then the polynomial expression in `y`, `C20.Us13 y` and `C20.Uc12 y` stated in the conclusion (the linear, `Us13`- and `Uc12`-coefficient terms, plus the `(1 / 10000000 : ℝ) * (5 + 5 * (129129 / 50000 : ℝ))` slack term) is `≤ 0`. No other hypothesis on `y` is needed. -/
private theorem B17.segP3_cert {y : ℝ} (h0 : (5021 / 3125 : ℝ) ≤ y) (h1 : y ≤ (129129 / 50000 : ℝ)) :
    (-4170008416569 / 1000000000000 : ℝ) + (248110275987 / 125000000000 : ℝ) * y + ((-844289852223 / 1000000000000 : ℝ) + (707106781187 / 1000000000000 : ℝ) * y) * C20.Us13 y + ((-3350696443 / 40000000000 : ℝ) + (707106781187 / 1000000000000 : ℝ) * y) * C20.Uc12 y + (1 / 10000000 : ℝ) * (5 + 5 * (129129 / 50000 : ℝ)) ≤ 0 := by
  unfold C20.Us13 C20.Uc12
  linear_combination (31370445758647859982507033180555692042193801353223416774815443418718801506598912 / 30648301672433174169696505470334362405879524098748910131572079640812786865234375 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 0) (pow_nonneg (sub_nonneg.2 h1) 14)) +
    (867172291890251834256925838349317993004438921015495842224427451713060437321842688 / 71512703902344073062625179430780178947052222897080790307001519161896502685546875 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 1) (pow_nonneg (sub_nonneg.2 h1) 13)) +
    (3250112903581131329961078613776336593647082533320705934895420729214940218753286144 / 49508795009315127504894354990540123886420769697979008674077974804389886474609375 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 2) (pow_nonneg (sub_nonneg.2 h1) 12)) +
    (3543490219460949986840737134107023239173245475568489589365511953876937341600268288 / 16502931669771709168298118330180041295473589899326336224692658268129962158203125 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 3) (pow_nonneg (sub_nonneg.2 h1) 11)) +
    (236297448286070849880304485928067692692624368873765579329789476689361395015745536 / 500088838477930580857518737278183069559805754525040491657353280852423095703125 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 4) (pow_nonneg (sub_nonneg.2 h1) 10)) +
    (368524831220705281411444124189854290613614825489878415813985056914047913906372608 / 500088838477930580857518737278183069559805754525040491657353280852423095703125 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 5) (pow_nonneg (sub_nonneg.2 h1) 9)) +
    (19887028302084883102854776336286353667014392306693003496375767327147899322590208 / 23813754213234789564643749394199193788562178786906690078921584802496337890625 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 6) (pow_nonneg (sub_nonneg.2 h1) 8)) +
    (38499950438145895747853528381245000331959393251107265950877534595983855011704832 / 55565426497547842317502081919798118839978417169448943517483697872491455078125 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 7) (pow_nonneg (sub_nonneg.2 h1) 7)) +
    (9949402984630672080034236712919667829654100451127542767781885887593513551839968 / 23813754213234789564643749394199193788562178786906690078921584802496337890625 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 8) (pow_nonneg (sub_nonneg.2 h1) 6)) +
    (2836986553410393264715532790237032653811543736467903365636581862174890658381687 / 15875836142156526376429166262799462525708119191271126719281056534997558593750 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 9) (pow_nonneg (sub_nonneg.2 h1) 5)) +
    (8735156637223724891161138159398235032789756859845312857071096485955179477538621 / 169342252183002948015244440136527600274219938040225351672331269706640625000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 10) (pow_nonneg (sub_nonneg.2 h1) 4)) +
    (3081662620732076706854421599914068090063333112238116525942943005943328180283007 / 338684504366005896030488880273055200548439876080450703344662539413281250000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 11) (pow_nonneg (sub_nonneg.2 h1) 3)) +
    (16822566340309181486209516370331433041882871269034963088230463111969912941995043 / 21675808279424377345951288337475532835100152069148845014058402522450000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 12) (pow_nonneg (sub_nonneg.2 h1) 2)) +
    (4009805536041177228686244223482944301313495125222652222774167005993546009592553 / 346812932470790037535220613399608525361602433106381520224934440359200000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 13) (pow_nonneg (sub_nonneg.2 h1) 1)) +
    (4794274826167282557024205515017969944075054917032287424311920384745810482187271 / 11098013839065281201127059628787472811571277859404208647197902091494400000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 14) (pow_nonneg (sub_nonneg.2 h1) 0))


/-! ### Points of the plane and the baseline path -/

/-- The parameter `B17.chi = 262843 / 100000` (the source's `y = 2.62843`, the length of the arc `AB`) is positive. No hypothesis is needed. -/
private theorem B17.chi_pos : 0 < B17.chi := by norm_num [B17.chi]
/-- The parameter `B17.d = 48793 / 100000` (the source's `d = 0.48793`, the length of the cut `BP`) is positive. No hypothesis is needed. -/
private theorem B17.d_pos : 0 < B17.d := by norm_num [B17.d]
/-- The parameter `B17.chi = 262843 / 100000` is less than `Real.pi`, so the arc `AB` ends strictly before the antipode `A'`. No hypothesis is needed; the bound comes from `C20.pi_b`. -/
private theorem B17.chi_lt_pi : B17.chi < Real.pi := by
  have := C20.pi_b; rw [B17.chi]; linarith

/-- The baseline of the robot exploring clockwise (Algorithm `A(y, α, d)`), with the centre
`O = (0, 0)`, the deployment point `A = (0, 1)` and the diameter `AA'` on the `y`-axis:
deployment `OA`, arc `AB` of length `y`, the cut `BP` (direction `(-cos α, sin α)`, length `d`),
back `PB`, then the arc `BA'`, after which the robot waits at `A'`.  The other robot follows
the reflection in `AA'`. -/
noncomputable def B17.path (t : ℝ) : ℝ × ℝ :=
  if t ≤ 1 then (0, t)
  else if t ≤ 1 + B17.chi then (Real.sin (t - 1), Real.cos (t - 1))
  else if t ≤ 1 + B17.chi + B17.d then
    (B17.sc - (t - (1 + B17.chi)) * B17.cp, B17.cc + (t - (1 + B17.chi)) * B17.sp)
  else if t ≤ 1 + B17.chi + B17.tau then
    (B17.sc - (1 + B17.chi + B17.tau - t) * B17.cp, B17.cc + (1 + B17.chi + B17.tau - t) * B17.sp)
  else (Real.sin (min (t - 1 - B17.tau) Real.pi), Real.cos (min (t - 1 - B17.tau) Real.pi))

/-- First branch of `B17.path`: for `h : t ≤ 1`, the clockwise baseline is on the deployment segment `OA`, at `(0, t)`. -/
private theorem B17.path_1 {t : ℝ} (h : t ≤ 1) : B17.path t = (0, t) := by
  simp [B17.path, h]

/-- Second branch of `B17.path`: for `h1 : 1 ≤ t` and `h2 : t ≤ 1 + B17.chi`, the clockwise baseline is on the arc `AB` of length `B17.chi`, at angle `t - 1`, i.e. `(Real.sin (t - 1), Real.cos (t - 1))`. -/
private theorem B17.path_2 {t : ℝ} (h1 : 1 ≤ t) (h2 : t ≤ 1 + B17.chi) :
    B17.path t = (Real.sin (t - 1), Real.cos (t - 1)) := by
  rcases h1.eq_or_lt with h | h
  · subst h; simp [B17.path]
  · simp [B17.path, not_le.2 h, h2]

/-- Third branch of `B17.path`: for `h1 : 1 + B17.chi ≤ t` and `h2 : t ≤ 1 + B17.chi + B17.d`, the clockwise baseline is on the cut `BP`, starting from `B = (B17.sc, B17.cc)` and advancing in the direction `(-B17.cp, B17.sp)` (that is, `(-cos α, sin α)` for `α = B17.alpha`) by the elapsed time `t - (1 + B17.chi)`, which ranges from `0` to `B17.d`. -/
private theorem B17.path_3 {t : ℝ} (h1 : 1 + B17.chi ≤ t) (h2 : t ≤ 1 + B17.chi + B17.d) :
    B17.path t = (B17.sc - (t - (1 + B17.chi)) * B17.cp,
      B17.cc + (t - (1 + B17.chi)) * B17.sp) := by
  have hc := B17.chi_pos
  rcases h1.eq_or_lt with h | h
  · subst h
    simp [B17.path, not_le.2 (show (1:ℝ) < 1 + B17.chi by linarith), B17.sc, B17.cc]
  · simp [B17.path, not_le.2 (show (1:ℝ) < t by linarith), not_le.2 h, h2]

/-- Fourth branch of `B17.path`: for `h1 : 1 + B17.chi + B17.d ≤ t` and `h2 : t ≤ 1 + B17.chi + B17.tau`, the clockwise baseline is on the return `PB`, with the remaining distance to `B` given by `1 + B17.chi + B17.tau - t` (where `B17.tau = 2 * B17.d` is the full detour length), so the point is `B` shifted by that amount in the direction `(-B17.cp, B17.sp)`. -/
private theorem B17.path_4 {t : ℝ} (h1 : 1 + B17.chi + B17.d ≤ t) (h2 : t ≤ 1 + B17.chi + B17.tau) :
    B17.path t = (B17.sc - (1 + B17.chi + B17.tau - t) * B17.cp,
      B17.cc + (1 + B17.chi + B17.tau - t) * B17.sp) := by
  have hc := B17.chi_pos; have hd := B17.d_pos
  have htau : B17.tau = 2 * B17.d := rfl
  rcases h1.eq_or_lt with h | h
  · subst h
    simp only [B17.path, (show ¬ (1 + B17.chi + B17.d ≤ 1) by intro h; linarith),
      (show ¬ (1 + B17.chi + B17.d ≤ 1 + B17.chi) by intro h; linarith), le_refl, ↓reduceIte,
      Prod.mk.injEq]
    rw [htau]
    constructor <;> ring
  · simp [B17.path, not_le.2 (show (1:ℝ) < t by linarith),
      not_le.2 (show 1 + B17.chi < t by linarith), not_le.2 h, h2]

/-- Fifth branch of `B17.path`: for `h1 : 1 + B17.chi + B17.tau ≤ t`, the clockwise baseline is on the arc `BA'`, at angle `min (t - 1 - B17.tau) Real.pi`; it resumes at `B` (angle `B17.chi`) when `t = 1 + B17.chi + B17.tau` and stays at `A'` once the angle reaches `Real.pi`. -/
private theorem B17.path_5 {t : ℝ} (h1 : 1 + B17.chi + B17.tau ≤ t) :
    B17.path t = (Real.sin (min (t - 1 - B17.tau) Real.pi),
      Real.cos (min (t - 1 - B17.tau) Real.pi)) := by
  have hc := B17.chi_pos; have hd := B17.d_pos
  have htau : B17.tau = 2 * B17.d := rfl
  rcases h1.eq_or_lt with h | h
  · subst h
    have hmin : min (1 + B17.chi + B17.tau - 1 - B17.tau) Real.pi = B17.chi := by
      rw [show 1 + B17.chi + B17.tau - 1 - B17.tau = B17.chi by ring]
      exact min_eq_left B17.chi_lt_pi.le
    rw [hmin]
    simp only [B17.path, (show ¬ (1 + B17.chi + B17.tau ≤ 1) by intro h; linarith),
      (show ¬ (1 + B17.chi + B17.tau ≤ 1 + B17.chi) by intro h; linarith),
      (show ¬ (1 + B17.chi + B17.tau ≤ 1 + B17.chi + B17.d) by intro h; linarith), le_refl,
      ↓reduceIte, Prod.mk.injEq]
    rw [show 1 + B17.chi + B17.tau - (1 + B17.chi + B17.tau) = 0 by ring]
    simp [B17.sc, B17.cc]
  · simp [B17.path, not_le.2 (show (1:ℝ) < t by linarith),
      not_le.2 (show 1 + B17.chi < t by linarith),
      not_le.2 (show 1 + B17.chi + B17.d < t by linarith), not_le.2 h]

/-- The point of the clockwise baseline at time `t`. -/
noncomputable def B17.Q (t : ℝ) : DiskPoint := C20.pt (B17.path t).1 (B17.path t).2

/-- Unit speed on the deployment segment: `B17.Q` moves at speed at most `1` on the interval `[0, 1]` (the `OA` phase, where `B17.Q t = B17.path t` as given by `B17.path_1`). -/
private theorem B17.lip_1 : PathLip B17.Q 0 1 := by
  intro s t _ hst ht
  rw [B17.Q, B17.Q, B17.path_1 (hst.trans ht), B17.path_1 ht]
  exact C20.pt_dist_le (by linarith) (by ring_nf; nlinarith)

/-- Unit speed on the arc `AB`: `B17.Q` moves at speed at most `1` on the interval `[1, 1 + B17.chi]` (where `B17.Q t` is the point at angle `t - 1`, as given by `B17.path_2`). -/
private theorem B17.lip_2 : PathLip B17.Q 1 (1 + B17.chi) := by
  intro s t hs hst ht
  rw [B17.Q, B17.Q, B17.path_2 hs (hst.trans ht), B17.path_2 (hs.trans hst) ht]
  refine C20.pt_dist_le (by linarith) ?_
  have := C20.arc_sq (s - 1) (t - 1)
  have e : (s - 1 - (t - 1)) ^ 2 = (t - s) ^ 2 := by ring
  linarith

private theorem B17.lip_3 : PathLip B17.Q (1 + B17.chi) (1 + B17.chi + B17.d) := by
  intro s t hs hst ht
  rw [B17.Q, B17.Q, B17.path_3 hs (hst.trans ht), B17.path_3 (hs.trans hst) ht]
  refine C20.pt_dist_le (by linarith) ?_
  have h := Real.sin_sq_add_cos_sq B17.alpha
  simp only [B17.sp, B17.cp] at *
  linear_combination (t - s) ^ 2 * h

private theorem B17.lip_4 : PathLip B17.Q (1 + B17.chi + B17.d) (1 + B17.chi + B17.tau) := by
  intro s t hs hst ht
  rw [B17.Q, B17.Q, B17.path_4 hs (hst.trans ht), B17.path_4 (hs.trans hst) ht]
  refine C20.pt_dist_le (by linarith) ?_
  have h := Real.sin_sq_add_cos_sq B17.alpha
  simp only [B17.sp, B17.cp] at *
  linear_combination (t - s) ^ 2 * h

private theorem B17.lip_5 : PathLipI B17.Q (1 + B17.chi + B17.tau) := by
  intro s t hs hst
  rw [B17.Q, B17.Q, B17.path_5 hs, B17.path_5 (hs.trans hst)]
  refine C20.pt_dist_le (by linarith) ?_
  have h1 := C20.arc_sq (min (s - 1 - B17.tau) Real.pi) (min (t - 1 - B17.tau) Real.pi)
  have h2 := C20.min_lip (c := 1 + B17.tau) (d := Real.pi) hst
  have e1 : s - 1 - B17.tau = s - (1 + B17.tau) := by ring
  have e2 : t - 1 - B17.tau = t - (1 + B17.tau) := by ring
  rw [e1, e2] at h1
  have h3 : (min (s - (1 + B17.tau)) Real.pi - min (t - (1 + B17.tau)) Real.pi) ^ 2 ≤ (t - s) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [e1, e2]
  linarith

private theorem B17.lipI_0 : PathLipI B17.Q 0 :=
  B17.lip_1.glue (B17.lip_2.glue (B17.lip_3.glue B17.lip_4)) |>.glueI B17.lip_5

/-- The two baselines: robot `0` explores clockwise, robot `1` is its reflection in `AA'`. -/
noncomputable def B17.base (i : Fin 2) (t : ℝ) : DiskPoint :=
  C20.pt ((if i = 0 then 1 else -1) * (B17.path t).1) (B17.path t).2

private theorem B17.base_speed (i : Fin 2) : MobilityMatters.Search.SpeedBounded 1 (B17.base i) := by
  intro s t hs hst
  rw [show dist (B17.base i s) (B17.base i t) = dist (B17.Q s) (B17.Q t) from
    mirror_dist B17.path i s t, one_mul]
  exact B17.lipI_0 s t hs hst

private theorem B17.base_start (i : Fin 2) : B17.base i 0 = 0 := by
  rw [B17.base, B17.path_1 (by norm_num)]
  simp [C20.pt_zero]

/-- The cut stays in the disk: `|B + u(-cos α, sin α)|² = 1 + u (u - 2 sin (y - α)) ≤ 1` for
`0 ≤ u ≤ d` (in particular `|P| < 1`). -/
private theorem B17.seg_norm {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ B17.d) :
    (B17.sc - u * B17.cp) ^ 2 + (B17.cc + u * B17.sp) ^ 2 ≤ 1 := by
  have hχ : B17.sc ^ 2 + B17.cc ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hα : B17.sp ^ 2 + B17.cp ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hk := B17.k_b
  have e : (B17.sc - u * B17.cp) ^ 2 + (B17.cc + u * B17.sp) ^ 2 = 1 + u * (u - 2 * B17.k) := by
    simp only [B17.k]; linear_combination hχ + u ^ 2 * hα
  rw [e]
  have h2 : 0 ≤ -(u - 2 * B17.k) := by simp only [B17.d] at h1; linarith
  have h3 := mul_nonneg h0 h2
  nlinarith

private theorem B17.path_norm {t : ℝ} (ht : 0 ≤ t) : (B17.path t).1 ^ 2 + (B17.path t).2 ^ 2 ≤ 1 := by
  have hc := B17.chi_pos; have hd := B17.d_pos
  have htau : B17.tau = 2 * B17.d := rfl
  rcases le_total t 1 with h1 | h1
  · rw [B17.path_1 h1]; simp only; nlinarith
  rcases le_total t (1 + B17.chi) with h2 | h2
  · rw [B17.path_2 h1 h2]; simp only; nlinarith [Real.sin_sq_add_cos_sq (t - 1)]
  rcases le_total t (1 + B17.chi + B17.d) with h3 | h3
  · rw [B17.path_3 h2 h3]
    exact B17.seg_norm (by linarith) (by linarith)
  rcases le_total t (1 + B17.chi + B17.tau) with h4 | h4
  · rw [B17.path_4 h3 h4]
    exact B17.seg_norm (by linarith) (by linarith)
  · rw [B17.path_5 h4]; simp only; nlinarith [Real.sin_sq_add_cos_sq (min (t - 1 - B17.tau) Real.pi)]

private theorem B17.base_inside (i : Fin 2) (t : ℝ) (ht : 0 ≤ t) :
    B17.base i t ∈ MobilityMatters.Search.unitDisk := by
  apply C20.pt_mem
  have := C20.sgn_sq i
  have h := B17.path_norm ht
  calc ((if i = 0 then (1:ℝ) else -1) * (B17.path t).1) ^ 2 + (B17.path t).2 ^ 2
      = ((if i = 0 then (1:ℝ) else -1)) ^ 2 * (B17.path t).1 ^ 2 + (B17.path t).2 ^ 2 := by ring
    _ ≤ 1 := by rw [this, one_mul]; exact h

/-! ### The pickup inequality, phase by phase

`y ∈ [0, π]` is the arc distance from `A` of the exit, found by robot `1` at `(-sin y, cos y)`
(by symmetry robot `0` finds `(sin y, cos y)`), at time `s = 1 + y` if `y ≤ y₀` (the source's
`y`, here `B17.chi`) and `s = 1 + y + 2d` after the cut.  At `m = (T + s)/2` robot `0` is on the
arc `AB`, on `BP`, on `PB`, on the arc `BA'` or waiting at `A'`.  In each phase the claim
`dist² ≤ ((T - s)/2)²` is reduced to a rational polynomial inequality (Taylor bounds for `sin`,
`cos`, enclosed constants) certified by an exact Bernstein decomposition above. -/

/-- Robot `0` still on the arc `AB` at time `m`. -/
private theorem B17.ph1 {y m : ℝ} (hm : m = (B17.T + (1 + y)) / 2) (h0 : 0 ≤ y) (h1 : y ≤ (31543 / 50000 : ℝ)) :
    (Real.sin y + Real.sin (m - 1)) ^ 2 + (Real.cos y - Real.cos (m - 1)) ^ 2 ≤
      ((B17.T - (1 + y)) / 2) ^ 2 := by
  subst hm
  rw [C20.chord]
  apply C20.arc_gen (ρ0 := (771 / 250 : ℝ)) (ρ1 := (-1 / 3 : ℝ))
  · simp only [B17.T]; linarith
  · exact B17.arcA1_cert (by simp only [B17.T]; linarith) (by simp only [B17.T]; linarith)
  · simp only [B17.T]; linarith
  · simp only [B17.T]; linarith

/-- Robot `0` on the cut `BP` at time `m`. -/
private theorem B17.ph2 {y m : ℝ} (hm : m = (B17.T + (1 + y)) / 2) (hl : (31543 / 50000 : ℝ) ≤ y) (hh : y ≤ (5021 / 3125 : ℝ)) :
    (Real.sin y + (B17.sc - (m - (1 + B17.chi)) * B17.cp)) ^ 2 +
        (Real.cos y - (B17.cc + (m - (1 + B17.chi)) * B17.sp)) ^ 2 ≤
      ((B17.T - (1 + y)) / 2) ^ 2 := by
  subst hm
  have hy0 : 0 ≤ y := by linarith
  have hy3 : y ≤ 3 := by linarith
  have hsc := B17.sc_b; have hcc := B17.cc_b; have hsp := B17.sp_b; have hcp := B17.cp_b
  have hk := B17.k_b
  have red := C20.seg_reduce (y := y) (h := (5021 / 3125 : ℝ)) (S := Real.sin y) (C := Real.cos y)
    (U := C20.Us13 y) (V := C20.Uc12 y)
    (c0 := 2 - 2 * (-31543 / 100000 : ℝ) * B17.k + (-31543 / 100000 : ℝ) ^ 2 - (2313 / 1000 : ℝ) ^ 2) (c1 := -B17.k + (-31543 / 100000 : ℝ) + (2313 / 1000 : ℝ))
    (d0 := 2 * (B17.sc - (-31543 / 100000 : ℝ) * B17.cp)) (d1 := -B17.cp) (e0 := -2 * (B17.cc + (-31543 / 100000 : ℝ) * B17.sp))
    (e1 := -B17.sp) (a0 := (-2642846096027 / 1000000000000 : ℝ)) (a1 := (129299724013 / 125000000000 : ℝ)) (b0 := (1427955362713 / 1000000000000 : ℝ)) (b1 := (-707106781187 / 1000000000000 : ℝ)) (g0 := (2188477803861 / 1000000000000 : ℝ)) (g1 := (-707106781187 / 1000000000000 : ℝ)) (ε := (1 / 10000000 : ℝ))
    hy0 hh (C20.sin_le13 hy0) (C20.cos_le12 hy0)
    (by nlinarith [mul_nonneg (sub_nonneg.2 hh) (show 0 ≤ B17.cp by linarith)])
    (by nlinarith [mul_nonneg (sub_nonneg.2 hh) (show 0 ≤ B17.sp by linarith)])
    (C20.Us13_abs hy0 hy3) (C20.Uc12_abs hy0 hy3)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  have cert := B17.segP2_cert hl hh
  have hS := Real.sin_sq_add_cos_sq y
  have hχ : B17.sc ^ 2 + B17.cc ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hφ : B17.sp ^ 2 + B17.cp ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hks : B17.sc * B17.cp - B17.cc * B17.sp = B17.k := rfl
  simp only [B17.T, B17.chi]
  linear_combination red + cert + hS + hχ +
    ((5626 / 1000 + (1 + y)) / 2 - (1 + 262843 / 100000)) ^ 2 * hφ +
    (-2 * ((5626 / 1000 + (1 + y)) / 2 - (1 + 262843 / 100000))) * hks

/-- Robot `0` on the way back `PB` at time `m`. -/
private theorem B17.ph3 {y m : ℝ} (hm : m = (B17.T + (1 + y)) / 2) (hl : (5021 / 3125 : ℝ) ≤ y) (hh : y ≤ (129129 / 50000 : ℝ)) :
    (Real.sin y + (B17.sc - (1 + B17.chi + B17.tau - m) * B17.cp)) ^ 2 +
        (Real.cos y - (B17.cc + (1 + B17.chi + B17.tau - m) * B17.sp)) ^ 2 ≤
      ((B17.T - (1 + y)) / 2) ^ 2 := by
  subst hm
  have hy0 : 0 ≤ y := by linarith
  have hy3 : y ≤ 3 := by linarith
  have hsc := B17.sc_b; have hcc := B17.cc_b; have hsp := B17.sp_b; have hcp := B17.cp_b
  have hk := B17.k_b
  have red := C20.seg_reduce (y := y) (h := (129129 / 50000 : ℝ)) (S := Real.sin y) (C := Real.cos y)
    (U := C20.Us13 y) (V := C20.Uc12 y)
    (c0 := 2 - 2 * (129129 / 100000 : ℝ) * B17.k + (129129 / 100000 : ℝ) ^ 2 - (2313 / 1000 : ℝ) ^ 2) (c1 := B17.k - (129129 / 100000 : ℝ) + (2313 / 1000 : ℝ))
    (d0 := 2 * (B17.sc - (129129 / 100000 : ℝ) * B17.cp)) (d1 := B17.cp) (e0 := -2 * (B17.cc + (129129 / 100000 : ℝ) * B17.sp))
    (e1 := B17.sp) (a0 := (-4170008416569 / 1000000000000 : ℝ)) (a1 := (248110275987 / 125000000000 : ℝ)) (b0 := (-844289852223 / 1000000000000 : ℝ)) (b1 := (707106781187 / 1000000000000 : ℝ)) (g0 := (-3350696443 / 40000000000 : ℝ)) (g1 := (707106781187 / 1000000000000 : ℝ)) (ε := (1 / 10000000 : ℝ))
    hy0 hh (C20.sin_le13 hy0) (C20.cos_le12 hy0)
    (by nlinarith [mul_nonneg (sub_nonneg.2 hl) (show 0 ≤ B17.cp by linarith)])
    (by nlinarith [mul_nonneg (sub_nonneg.2 hl) (show 0 ≤ B17.sp by linarith)])
    (C20.Us13_abs hy0 hy3) (C20.Uc12_abs hy0 hy3)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  have cert := B17.segP3_cert hl hh
  have hS := Real.sin_sq_add_cos_sq y
  have hχ : B17.sc ^ 2 + B17.cc ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hφ : B17.sp ^ 2 + B17.cp ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hks : B17.sc * B17.cp - B17.cc * B17.sp = B17.k := rfl
  simp only [B17.T, B17.chi, B17.tau, B17.d]
  linear_combination red + cert + hS + hχ +
    ((1 + 262843 / 100000 + 2 * (48793 / 100000)) - (5626 / 1000 + (1 + y)) / 2) ^ 2 * hφ +
    (-2 * ((1 + 262843 / 100000 + 2 * (48793 / 100000)) - (5626 / 1000 + (1 + y)) / 2)) * hks

/-- Robot `0` on the arc `BA'` at time `m`, exit found before the cut. -/
private theorem B17.ph4 {y m : ℝ} (hm : m = (B17.T + (1 + y)) / 2) (hyc : y ≤ B17.chi)
    (h5 : 1 + B17.chi + B17.tau ≤ m) :
    (Real.sin y + Real.sin (m - 1 - B17.tau)) ^ 2 + (Real.cos y - Real.cos (m - 1 - B17.tau)) ^ 2 ≤
      ((B17.T - (1 + y)) / 2) ^ 2 := by
  subst hm
  rw [C20.chord, ← Real.cos_two_pi_sub]
  have hpi := C20.pi_b
  simp only [B17.T, B17.chi, B17.tau, B17.d] at hyc h5 ⊢
  apply C20.arc_gen (ρ0 := (3321591 / 5000000 : ℝ)) (ρ1 := (1 / 3 : ℝ))
  · linarith
  · exact B17.arcA4_cert (by linarith) (by linarith)
  · linarith
  · linarith

/-- Robot `0` on the arc `BA'` at time `m`, exit found after the cut. -/
private theorem B17.ph5a {y m : ℝ} (hm : m = (B17.T + (1 + y + B17.tau)) / 2) (hyc : B17.chi ≤ y)
    (ha : m - 1 - B17.tau ≤ Real.pi) :
    (Real.sin y + Real.sin (m - 1 - B17.tau)) ^ 2 + (Real.cos y - Real.cos (m - 1 - B17.tau)) ^ 2 ≤
      ((B17.T - (1 + y + B17.tau)) / 2) ^ 2 := by
  subst hm
  rw [C20.chord, ← Real.cos_two_pi_sub]
  have hpi := C20.pi_b
  simp only [B17.T, B17.chi, B17.tau, B17.d] at hyc ha ⊢
  apply C20.arc_gen (ρ0 := (678063 / 2000000 : ℝ)) (ρ1 := (1 / 3 : ℝ))
  · linarith
  · exact B17.arcA5a_cert (by linarith) (by linarith)
  · linarith
  · linarith

/-- Robot `0` waiting at `A'` at time `m`. -/
private theorem B17.ph5b {y : ℝ} (hyπ : y ≤ Real.pi)
    (ha : Real.pi ≤ (B17.T + (1 + y + B17.tau)) / 2 - 1 - B17.tau) :
    (Real.sin y + Real.sin Real.pi) ^ 2 + (Real.cos y - Real.cos Real.pi) ^ 2 ≤
      ((B17.T - (1 + y + B17.tau)) / 2) ^ 2 := by
  have e : (Real.sin y + Real.sin Real.pi) ^ 2 + (Real.cos y - Real.cos Real.pi) ^ 2 =
      2 - 2 * Real.cos (Real.pi - y) := by
    rw [Real.sin_pi, Real.cos_pi, Real.cos_pi_sub]
    linear_combination Real.sin_sq_add_cos_sq y
  rw [e]
  have hpi := C20.pi_b
  simp only [B17.T, B17.tau, B17.d] at ha ⊢
  apply C20.arc_gen (ρ0 := (158921 / 625000 : ℝ)) (ρ1 := (1 / 2 : ℝ))
  · linarith
  · exact B17.arcA5b_cert (by linarith) (by linarith)
  · linarith
  · linarith

/-- For every exit at arc distance `y ∈ [0, π]` from `A`, the finder's time `s` and the
fixed-midpoint inequality of `MeetingPlan`. -/
private theorem B17.core {y : ℝ} (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi) :
    ∃ s, 0 ≤ s ∧ s ≤ B17.T ∧ B17.path s = (Real.sin y, Real.cos y) ∧
      (Real.sin y + (B17.path ((B17.T + s) / 2)).1) ^ 2 +
          (Real.cos y - (B17.path ((B17.T + s) / 2)).2) ^ 2 ≤ ((B17.T - s) / 2) ^ 2 := by
  have hc := B17.chi_pos; have hd := B17.d_pos; have hpi := C20.pi_b
  have htau : B17.tau = 2 * B17.d := rfl
  have hT : B17.T = 5626 / 1000 := rfl
  have hchi : B17.chi = 262843 / 100000 := rfl
  have hdd : B17.d = 48793 / 100000 := rfl
  by_cases hyc : y ≤ B17.chi
  · refine ⟨1 + y, by linarith, by rw [hT]; rw [hchi] at hyc; linarith, ?_, ?_⟩
    · rw [B17.path_2 (by linarith) (by linarith)]; simp
    · set m := (B17.T + (1 + y)) / 2 with hm
      rcases le_total m (1 + B17.chi) with h2 | h2
      · rw [B17.path_2 (by rw [hm, hT]; linarith) h2]
        exact B17.ph1 hm hy0 (by rw [hm, hT, hchi] at h2; linarith)
      rcases le_total m (1 + B17.chi + B17.d) with h3 | h3
      · rw [B17.path_3 h2 h3]
        exact B17.ph2 hm (by rw [hm, hT, hchi] at h2; linarith)
          (by rw [hm, hT, hchi, hdd] at h3; linarith)
      rcases le_total m (1 + B17.chi + B17.tau) with h4 | h4
      · rw [B17.path_4 h3 h4]
        exact B17.ph3 hm (by rw [hm, hT, hchi, hdd] at h3; linarith)
          (by rw [hm, hT, hchi, htau, hdd] at h4; linarith)
      · have ha : m - 1 - B17.tau ≤ Real.pi := by
          rw [hm, hT, htau, hdd]; rw [hchi] at hyc; linarith
        rw [B17.path_5 h4, min_eq_left ha]
        exact B17.ph4 hm hyc h4
  · have hyc' : B17.chi ≤ y := le_of_lt (not_le.1 hyc)
    refine ⟨1 + y + B17.tau, by rw [htau]; linarith, by rw [hT, htau, hdd]; linarith, ?_, ?_⟩
    · rw [B17.path_5 (by linarith), show 1 + y + B17.tau - 1 - B17.tau = y by ring,
        min_eq_left hyπ]
    · set m := (B17.T + (1 + y + B17.tau)) / 2 with hm
      have h5 : 1 + B17.chi + B17.tau ≤ m := by
        rw [hm, hT, htau, hdd]; rw [hchi] at hyc'; linarith
      by_cases ha : m - 1 - B17.tau ≤ Real.pi
      · rw [B17.path_5 h5, min_eq_left ha]
        exact B17.ph5a hm hyc' ha
      · have ha' : Real.pi ≤ m - 1 - B17.tau := le_of_lt (not_le.1 ha)
        rw [B17.path_5 h5, min_eq_right ha']
        exact B17.ph5b hyπ ha'

theorem b17_meeting_plan : Nonempty (MeetingPlan ((5626 : ℝ) / 1000)) :=
  ⟨⟨B17.base, B17.base_start, B17.base_speed, B17.base_inside,
    pickup_of_core (fun _ _ => rfl) fun _ h0 h1 => B17.core h0 h1⟩⟩

end MobilityMatters.Survey.Evacuation.DiskTwoF2f
