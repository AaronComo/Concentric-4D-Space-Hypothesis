import Concentric4D.Calculus

/-! Equations (5) and (6) and Theorem 1. Coordinates z=(x,b) use the
product topology. No Euclidean metric on this product is assumed. -/
noncomputable section
open Real Set Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace Concentric4D

abbrev Chart := E3 × ℝ
def height (R : ℝ) (z : Chart) := √((R+z.2)^2 - ‖z.1‖^2) - R
def window (L D : ℝ) := Metric.closedBall (0 : E3) L ×ˢ Icc (-D) D

variable {R L D : ℝ} {z : Chart}

theorem height_eq (h : ‖z.1‖ < R+z.2) :
    height R z = z.2 - ‖z.1‖^2 / (R+z.2+√((R+z.2)^2 - ‖z.1‖^2)) := by
  have hp := (norm_nonneg _).trans_lt h
  have hq : 0 < (R+z.2)^2 - ‖z.1‖^2 := by nlinarith [norm_nonneg z.1]
  unfold height
  apply (eq_sub_iff_add_eq).mpr
  rw [add_comm, ← eq_sub_iff_add_eq, div_eq_iff (by positivity)]
  nlinarith [sq_sqrt hq.le]

theorem height_bound (hz : z ∈ window L D) (hR : D+L < R) :
    0 ≤ z.2 - height R z ∧ z.2 - height R z ≤ L^2/(R-D) := by
  have hx : ‖z.1‖ ≤ L := by simpa using (Metric.mem_closedBall.mp hz.1)
  have h : ‖z.1‖ < R+z.2 := by linarith [hz.2.1]
  have hp := (norm_nonneg _).trans_lt h
  have hD : 0 < R-D := by linarith [norm_nonneg z.1]
  rw [height_eq h, sub_sub_cancel]
  exact ⟨by positivity, div_le_div₀ (sq_nonneg _) (by nlinarith [norm_nonneg z.1])
    hD (by linarith [hz.2.1, sqrt_nonneg ((R+z.2)^2 - ‖z.1‖^2)])⟩

theorem induced_metric (h : ‖z.1‖ < R+z.2) (v : E3) :
    ‖v‖^2 + (deriv (fun t : ℝ => height R (z.1 + t • v,z.2)) 0)^2 =
      ‖v‖^2 + ⟪z.1,v⟫^2 / ((R+z.2)^2 - ‖z.1‖^2) := by
  have hq : 0 < (R+z.2)^2 - ‖z.1‖^2 := by nlinarith [norm_nonneg z.1]
  have d := ((((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z.1).norm_sq).const_sub ((R+z.2)^2)
  simp only [zero_smul, add_zero, one_smul] at d
  dsimp only [height]
  rw [((d.sqrt (by simpa using hq.ne')).sub_const R).deriv]
  simp only [zero_smul, add_zero, div_pow, mul_pow, sq_sqrt hq.le, neg_sq]
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ)^2 ≠ 0)]

theorem metric_bound (hz : z ∈ window L D) (hR : D+L < R) (v : E3) :
    ⟪z.1,v⟫^2 / ((R+z.2)^2 - ‖z.1‖^2) ≤ L^2 / ((R-D)^2 - L^2) * ‖v‖^2 := by
  have hx : ‖z.1‖ ≤ L := by simpa using (Metric.mem_closedBall.mp hz.1)
  have hL := (norm_nonneg z.1).trans hx
  have hs : L < R-D := by linarith
  have hD : R-D ≤ R+z.2 := by linarith [hz.2.1]
  rw [div_mul_eq_mul_div, ← mul_pow, ← sq_abs ⟪z.1,v⟫]
  refine div_le_div₀ (sq_nonneg _) ?_ (by nlinarith) ?_
  · exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg v))) 2
  · nlinarith [norm_nonneg z.1]

-- Spatial component and last component of the normal in the translated chart.
def chartNormal (R : ℝ) (z : Chart) : Chart :=
  ((R+z.2)⁻¹ • z.1, (R + height R z)/(R+z.2))

theorem normal_bound (hz : z ∈ window L D) (hR : D+L < R) :
    ‖chartNormal R z - (0,1)‖ ≤ L/(R-D) := by
  have hx : ‖z.1‖ ≤ L := by simpa using (Metric.mem_closedBall.mp hz.1)
  have h : ‖z.1‖ < R+z.2 := by linarith [hz.2.1]
  have hp := (norm_nonneg _).trans_lt h
  have hD : 0 < R-D := by linarith [norm_nonneg z.1]
  have hq : 0 < (R+z.2)^2 - ‖z.1‖^2 := by nlinarith [norm_nonneg z.1]
  have he := (height_bound hz hR).1
  have hb : z.2 - height R z ≤ ‖z.1‖ := by
    unfold height
    nlinarith [sq_sqrt hq.le, sqrt_nonneg ((R+z.2)^2 - ‖z.1‖^2), norm_nonneg z.1]
  rw [Prod.norm_def, max_le_iff]
  dsimp only [chartNormal, Prod.fst_sub, Prod.snd_sub]
  constructor
  · rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), ← div_eq_inv_mul]
    exact div_le_div₀ ((norm_nonneg _).trans hx) hx hD (by linarith [hz.2.1])
  · rw [Real.norm_eq_abs, div_sub_one hp.ne', abs_div, abs_of_pos hp,
      abs_of_nonpos (by linarith)]
    exact div_le_div₀ ((norm_nonneg _).trans hx) (by linarith) hD (by linarith [hz.2.1])

end Concentric4D
