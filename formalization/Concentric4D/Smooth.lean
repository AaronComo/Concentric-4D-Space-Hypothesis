import Concentric4D.Parallel

/-! Uniform bounds for every order of the joint (x,b) differential.
We use the analytic regularity of the rescaled expression near t=0. -/
noncomputable section
open Real Set Filter Topology
namespace Concentric4D

def profile (t : ℝ) (z : Chart) : ℝ :=
  -‖z.1‖^2 / (1+z.2*t + √((1+z.2*t)^2 - t^2*‖z.1‖^2))

variable {R t L D : ℝ} {z : Chart}

private theorem smooth_slice (f : ℝ → Chart → ℝ) (k : ℕ) (x : ℝ × Chart)
    (h : ContDiffAt ℝ ⊤ (Function.uncurry f) x) :
    ContDiffAt ℝ ⊤ (fun w : ℝ × Chart => iteratedFDeriv ℝ k (f w.1) w.2) x := by
  induction k with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (LinearIsometryEquiv.contDiff _).contDiffAt.comp x h
  | succ k ih =>
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    let g := fun (w : ℝ × Chart) => iteratedFDeriv ℝ k (f w.1)
    have hg : ContDiffAt ℝ ⊤ (Function.uncurry g) (x,x.2) :=
      ih.comp (x,x.2) ((contDiffAt_fst.fst).prodMk contDiffAt_snd)
    have d := ContDiffAt.fderiv (f := g) (g := Prod.snd) hg
      (contDiffAt_snd (n := ⊤)) le_top
    exact (LinearIsometryEquiv.contDiff _).contDiffAt.comp x d

private theorem profile_smooth (ht : 0 ≤ t) (h : t*‖z.1‖ < 1+z.2*t) :
    ContDiffAt ℝ ⊤ (Function.uncurry profile) (t,z) := by
  have hp : 0 < 1+z.2*t := lt_of_le_of_lt (by positivity) h
  have hq : 0 < (1+z.2*t)^2 - t^2*‖z.1‖^2 := by
    rw [← mul_pow]
    nlinarith [mul_nonneg ht (norm_nonneg z.1)]
  have hu : ContDiffAt ℝ ⊤ (fun w : ℝ × Chart => ‖w.2.1‖^2) (t,z) :=
    ContDiffAt.norm_sq ℝ contDiffAt_snd.fst
  have hv : ContDiffAt ℝ ⊤ (fun w : ℝ × Chart => 1+w.2.2*w.1) (t,z) :=
    contDiffAt_const.add (contDiffAt_snd.snd.mul contDiffAt_fst)
  exact hu.neg.div (hv.add (((hv.pow 2).sub ((contDiffAt_fst.pow 2).mul hu)).sqrt hq.ne'))
    (ne_of_gt (add_pos_of_pos_of_nonneg hp (sqrt_nonneg _)))

private theorem height_profile (hp : 0 < R) (hz : ‖z.1‖ < R+z.2) :
    height R z - z.2 = R⁻¹ • profile R⁻¹ z := by
  have eq : 1+z.2*R⁻¹ = R⁻¹*(R+z.2) := by field_simp
  rw [height_eq hz, profile, eq, mul_pow, ← mul_sub, Real.sqrt_mul (sq_nonneg _),
    sqrt_sq (inv_nonneg.mpr hp.le), ← mul_add, smul_eq_mul, neg_div, mul_neg,
    ← mul_div_assoc, mul_div_mul_left _ _ (inv_ne_zero hp.ne')]
  ring

private theorem derivative_factor (k : ℕ) (hp : 0 < R) (hz : ‖z.1‖ < R+z.2) :
    iteratedFDeriv ℝ k (fun w => height R w - w.2) z =
      R⁻¹ • iteratedFDeriv ℝ k (profile R⁻¹) z := by
  have h : R⁻¹ * ‖z.1‖ < 1 + z.2 * R⁻¹ := by
    rw [← div_eq_inv_mul, ← div_eq_mul_inv]
    field_simp
    exact div_lt_div_of_pos_right hz hp
  have hc : ContDiffAt ℝ ⊤ (profile R⁻¹) z :=
    (profile_smooth (inv_pos.mpr hp).le h).comp z (contDiffAt_const.prodMk contDiffAt_id)
  have he : (fun w => height R w - w.2) =ᶠ[𝓝 z] (fun w => R⁻¹ • profile R⁻¹ w) := by
    have ht : ∀ᶠ w : Chart in 𝓝 z, ‖w.1‖ < R+w.2 :=
      (continuous_fst.norm.continuousAt.eventually_lt
        (continuous_const.add continuous_snd).continuousAt hz)
    exact ht.mono fun w hw => height_profile hp hw
  rw [← iteratedFDeriv_const_smul_apply' (hc.of_le (by exact le_top : (k : WithTop ℕ∞) ≤ ⊤))]
  rw [← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ]
  exact (he.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq he.eq_of_nhds k

/-- Theorem 1, including k = 0. The constant is independent of R, x and b. -/
theorem parallel_limit_Ck (hL : 0 < L) (hD : 0 < D) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, D+L+1 ≤ R → ∀ z ∈ window L D,
      ‖iteratedFDeriv ℝ k (fun w => height R w - w.2) z‖ ≤ C/R := by
  let K := Icc (0 : ℝ) (D+L+1)⁻¹ ×ˢ window L D
  have hk : IsCompact K := isCompact_Icc.prod ((isCompact_closedBall _ _).prod isCompact_Icc)
  have hc : ContinuousOn (fun w : ℝ × Chart => iteratedFDeriv ℝ k (profile w.1) w.2) K := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    have hx : ‖z.1‖ ≤ L := by simpa using Metric.mem_closedBall.mp hz.1
    have he : t*(D+L) < 1 := by
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht.2 (by positivity : 0 ≤ D+L))
      rw [inv_mul_lt_iff₀ (by positivity : 0 < D+L+1)]
      linarith
    exact (smooth_slice profile k (t,z) (profile_smooth ht.1
      (by nlinarith [mul_le_mul_of_nonneg_left hx ht.1,
        mul_le_mul_of_nonneg_left hz.2.1 ht.1]))).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hc
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro R hR z hz
  have hp : 0 < R := by linarith
  have hx : ‖z.1‖ ≤ L := by simpa using Metric.mem_closedBall.mp hz.1
  have hm : (R⁻¹,z) ∈ K := ⟨⟨by positivity,inv_anti₀
    (by positivity : 0 < D+L+1) hR⟩,hz⟩
  rw [derivative_factor k hp (by linarith [hz.2.1] : ‖z.1‖ < R+z.2) ]
  refine le_trans (norm_smul_le R⁻¹ (iteratedFDeriv ℝ k (profile R⁻¹) z)) ?_
  rw [
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((hC _ hm).trans (le_max_left _ _)) (by positivity)

end Concentric4D
