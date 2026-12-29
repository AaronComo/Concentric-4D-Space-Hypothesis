import Concentric4D.GreatCircle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open Real Set Filter Topology
open scoped RealInnerProductSpace
namespace Concentric4D

variable {n u v : E4} {a : ℝ}

def spin (n u : E4) (t : ℝ) := (-sin t) • n + cos t • u

theorem spin_unit (hn : ‖n‖ = 1) (hu : ‖u‖ = 1) (h : ⟪n,u⟫ = 0) (t : ℝ) :
    ‖spin n u t‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, spin, split_norm hn h,
    neg_sq, hu, one_pow, mul_one, sin_sq_add_cos_sq]

theorem turn_deriv (n u : E4) (t : ℝ) :
    HasDerivAt (turn n u) (spin n u t) t :=
  ((hasDerivAt_cos t).smul_const n).add ((hasDerivAt_sin t).smul_const u)

theorem arc_deriv (ha : 0 < a) (n u : E4) (s : ℝ) :
    HasDerivAt (fun t => a • turn n u (t/a)) (spin n u (s/a)) s := by
  have d := ((turn_deriv n u (s/a)).scomp s ((hasDerivAt_id' s).div_const a)).const_smul a
  rw [smul_smul, mul_one_div, div_self ha.ne', one_smul] at d
  exact d

theorem great_initial (ha : 0 < a) (p u : E4) :
    greatCircle a p u 0 = p ∧ HasDerivAt (greatCircle a p u) u 0 := by
  constructor
  · simp [great_formula ha]
  · simpa only [spin, zero_div, sin_zero, neg_zero, zero_smul, cos_zero, one_smul, zero_add]
      using arc_deriv ha (normal a p) u 0

theorem velocity_tangent {f : ℝ → E4} {t : ℝ} (hf : HasDerivAt f v t)
    (h : ∀ᶠ x in 𝓝 t, f x ∈ layer a) : ⟪f t,v⟫ = 0 := by
  have e : HasDerivAt (fun _ : ℝ => a^2) (2 * ⟪f t,v⟫) t :=
    hf.norm_sq.congr_of_eventuallyEq (h.mono fun x hx => congrArg (fun z : ℝ => z^2)
      (mem_layer.mp hx).symm)
  linarith [e.unique (hasDerivAt_const t (a^2))]

end Concentric4D
