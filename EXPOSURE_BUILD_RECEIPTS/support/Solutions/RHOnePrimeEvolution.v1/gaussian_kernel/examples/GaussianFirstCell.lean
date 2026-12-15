import GaussianCoeffs
open scoped BigOperators Interval
open MeasureTheory Set Polynomial
namespace RHOnePrime.GaussianKernel

/-- Actual degree12 Laguerre packet converted to its rational monomials in u. -/
def originalCoeffs : List ℚ := [
  (419430399999999148579363/419430400000000000000000 : ℚ),
  (0/1 : ℚ),
  (-16126343823867693898751/26214400000000000000000 : ℚ),
  (0/1 : ℚ),
  (-2150875416409801956899/13107200000000000000000 : ℚ),
  (0/1 : ℚ),
  (155637771812266820413/4915200000000000000000 : ℚ),
  (0/1 : ℚ),
  (19362734561153602301/1638400000000000000000 : ℚ),
  (0/1 : ℚ),
  (-98798297423234449/30720000000000000000 : ℚ),
  (0/1 : ℚ),
  (2797684222170260383/1152000000000000000000 : ℚ),
  (0/1 : ℚ),
  (-930110400097128511/1008000000000000000000 : ℚ),
  (0/1 : ℚ),
  (393586652355322367/2016000000000000000000 : ℚ),
  (0/1 : ℚ),
  (-3335144852742113/126000000000000000000 : ℚ),
  (0/1 : ℚ),
  (2004300872712673/945000000000000000000 : ℚ),
  (0/1 : ℚ),
  (-339804333794473/3898125000000000000000 : ℚ),
  (0/1 : ℚ),
  (5431574022383/3898125000000000000000 : ℚ)
]

def firstCellCoeffs : List ℚ := [
  (419430399999999148579363/419430400000000000000000 : ℚ),
  (0/1 : ℚ),
  (-16126343823867693898751/26843545600000000000000000 : ℚ),
  (0/1 : ℚ),
  (-2150875416409801956899/13743895347200000000000000000 : ℚ),
  (0/1 : ℚ),
  (155637771812266820413/5277655813324800000000000000000 : ℚ),
  (0/1 : ℚ),
  (19362734561153602301/1801439850948198400000000000000000 : ℚ),
  (0/1 : ℚ),
  (-98798297423234449/34587645138205409280000000000000000 : ℚ),
  (0/1 : ℚ),
  (2797684222170260383/1328165573307087716352000000000000000000 : ℚ),
  (0/1 : ℚ),
  (-930110400097128511/1190036353683150593851392000000000000000000 : ℚ),
  (0/1 : ℚ),
  (393586652355322367/2437194452343092416207650816000000000000000000 : ℚ),
  (0/1 : ℚ),
  (-3335144852742113/155980444949957914637289652224000000000000000000 : ℚ),
  (0/1 : ℚ),
  (2004300872712673/1197929817215676784414384529080320000000000000000000 : ℚ),
  (0/1 : ℚ),
  (-339804333794473/5060055547919018737366360250835271680000000000000000000 : ℚ),
  (0/1 : ℚ),
  (5431574022383/5181496881069075187063152896855318200320000000000000000000 : ℚ)
]

def firstCellProduct : List ℚ := [
  (419430399999999148579363/419430400000000000000000 : ℚ),
  (0/1 : ℚ),
  (-677451901181882250959379/429496729600000000000000000 : ℚ),
  (0/1 : ℚ),
  (797817375713538028097859/879609302220800000000000000000 : ℚ),
  (0/1 : ℚ),
  (-700840284427085867943347/2702159776422297600000000000000000 : ℚ),
  (0/1 : ℚ),
  (425798729298372890981731/11068046444225730969600000000000000000 : ℚ),
  (0/1 : ℚ),
  (-292806583945201271477843/56668397794435742564352000000000000000000 : ℚ),
  (0/1 : ℚ),
  (1798080756862156296558211/348170636049013202315378688000000000000000000 : ℚ),
  (0/1 : ℚ),
  (-2238637494635305682847127/499137423839865326839326887116800000000000000000 : ℚ),
  (0/1 : ℚ),
  (131721521357684633914823/53241325209585634862861534625792000000000000000000 : ℚ),
  (0/1 : ℚ),
  (-246491923650306710830703/245336026565770605448065951555649536000000000000000000 : ℚ),
  (0/1 : ℚ),
  (4315756487747977950023/13084588083507765623896850749634641920000000000000000000 : ℚ),
  (0/1 : ℚ),
  (-92767781902482644280503/1061170561242946598310533713275969167425536000000000000000000 : ℚ),
  (0/1 : ℚ),
  (3243894745037070717823/169787289798871455729685394124155066788085760000000000000000000 : ℚ),
  (0/1 : ℚ),
  (-104139496735200433063/28977030792340728444532973930522464731833303040000000000000000000 : ℚ),
  (0/1 : ℚ),
  (52200519104383083403/93468310523774253670685560710293262239001502285824000000000000000000 : ℚ),
  (0/1 : ℚ),
  (-54228495835669322009/797596249802873631323183451394502504439479486172364800000000000000000000 : ℚ),
  (0/1 : ℚ),
  (941160768775231199/153138479962151737214051222667744480852380061345094041600000000000000000000 : ℚ),
  (0/1 : ℚ),
  (-17399196072705877/47044141044373013672156535603531104517851154845212889579520000000000000000000 : ℚ),
  (0/1 : ℚ),
  (62970891991859/5018041711399788125030030464376651148570789850156041555148800000000000000000000 : ℚ),
  (0/1 : ℚ),
  (-5431574022383/30830848274840298240184507173130144656818932839358719314834227200000000000000000000 : ℚ)
]

/-- Actual source packet substitution, checked by ring normalization in the kernel. -/
theorem first_cell_substitution (t : ℝ) :
    coeffEval originalCoeffs (t/32) = coeffEval firstCellCoeffs t := by
  norm_num [coeffEval, originalCoeffs, firstCellCoeffs]
  ring

/-- Actual polynomial product, independently checked against the Taylor semantics. -/
theorem first_cell_product (t : ℝ) :
    realEval ((coeffPoly firstCellCoeffs)*expNegPoly 0 (1/32) 8) t =
      coeffEval firstCellProduct t := by
  simp only [realEval, Polynomial.eval₂_mul]
  change realEval (coeffPoly firstCellCoeffs) t * realEval (expNegPoly 0 (1/32) 8) t = _
  rw [realEval_coeffPoly, realEval_expNegPoly]
  norm_num [coeffEval, firstCellCoeffs, firstCellProduct, Finset.sum_range_succ]
  ring

/-- Exact polynomial integral used by the actual first numerical cell. -/
theorem first_cell_polynomial_integral :
    (unitIntegral ((coeffPoly firstCellCoeffs)*expNegPoly 0 (1/32) 8) : ℝ) =
      (coeffMoment 0 firstCellProduct : ℝ) := by
  rw [← integral_realEval_unit]
  simp_rw [first_cell_product]
  exact integral_coeffEval _

/-- A genuine analytic numerical enclosure, not a sampled or native result. -/
theorem first_cell_gaussian_upper :
    (1/32 : ℝ) * (∫ t in (0 : ℝ)..1,
      coeffEval originalCoeffs (t/32)*Real.exp (-((t/32)^2))) ≤
      (31233576/1000000000 : ℝ) := by
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      |realEval (coeffPoly firstCellCoeffs) t| ≤ (1001/1000 : ℝ) := by
    rw [realEval_coeffPoly]
    apply (abs_coeffEval_le _ _ ht).trans
    norm_num [coeffAbsBudget, firstCellCoeffs]
  have hr := expNegPoly_error (0 : ℚ) (1/32) (by norm_num) (by norm_num) 8
  have he := gaussian_cell_integral_upper (coeffPoly firstCellCoeffs)
    (expNegPoly 0 (1/32) 8) 0 (1/32) (1001/1000)
    ((1/1024 : ℝ)^8/(8 : ℕ).factorial) 1
    (by norm_num) (by positivity) hb (by
      intro t ht
      have hr' := hr t ht
      norm_num at hr' ⊢
      exact hr')
    (by norm_num)
  have hpoint (t : ℝ) :
      coeffEval originalCoeffs (t/32)*Real.exp (-((t/32)^2)) =
      realEval (coeffPoly firstCellCoeffs) t*Real.exp (-((0+(1/32)*t)^2)) := by
    rw [realEval_coeffPoly, first_cell_substitution]
    congr 2
    ring
  simp_rw [hpoint]
  have hscaled := mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 1/32)
  apply hscaled.trans
  rw [first_cell_polynomial_integral]
  norm_num [coeffMoment, firstCellProduct]

#print axioms first_cell_gaussian_upper
end RHOnePrime.GaussianKernel
