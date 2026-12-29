import Concentric4D.Circumference
noncomputable section
open Real Filter Topology Set
open scoped RealInnerProductSpace
namespace Concentric4D

theorem sine_remainder {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |sin x - (x - x^3/6)| ≤ 5/96 * x^5 := by
  let f := fun t : ℝ => sin t - (t - t^3/6)
  let g := fun t : ℝ => cos t - (1 - t^2/2)
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    convert (hasDerivAt_sin t).sub ((hasDerivAt_id' t).sub
      (((hasDerivAt_id' t).pow 3).div_const 6)) using 1
    dsimp [g]; norm_num; ring
  have hb (t : ℝ) (ht : t ∈ Icc 0 x) : ‖g t‖ ≤ x^4 * (5/96) := by
    rw [Real.norm_eq_abs]
    have he : |t| ≤ x := by rw [abs_of_nonneg ht.1]; exact ht.2
    exact (cos_bound (he.trans hx.2)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) he 4) (by norm_num))
  have h := (convex_Icc (0 : ℝ) x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hd t).hasDerivWithinAt) hb (left_mem_Icc.mpr hx.1) (right_mem_Icc.mpr hx.1)
  rw [show f 0 = 0 by simp [f], sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hx.1] at h
  exact h.trans_eq (by ring)

-- Eq. (9) with a uniform constant, valid whenever 0 ≤ s/a ≤ 1.
theorem circumference_remainder {a s : ℝ} {u v : E4} (ha : 0 < a) (p : E4)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : ⟪u,v⟫ = 0) (hs : s ∈ Icc 0 a) :
    |circumference a p u v s - (2*π*s - π*s^3/(3*a^2))| ≤ (5*π/48) * (s^5/a^4) := by
  have hx : s/a ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs.1 ha.le,(div_le_one ha).mpr hs.2⟩
  rw [circumference_eq ha p hu hv h ⟨hs.1,hs.2.trans (le_mul_of_one_le_left ha.le
    (by linarith [two_le_pi]))⟩]
  have e : 2*π*s - π*s^3/(3*a^2) = 2*π*a*(s/a - (s/a)^3/6) := by field_simp; ring
  rw [e, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2*π*a)]
  exact (mul_le_mul_of_nonneg_left (sine_remainder hx) (by positivity : 0 ≤ 2*π*a)).trans_eq
    (by field_simp; ring)

theorem radius_eventually (r : ℝ) : (fun a : ℝ => radius a r) =ᶠ[atTop]
    (fun a => sin (r/a)) := by
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop (2*r/π)] with a ha he
  rw [radius_piecewise ha, if_pos (by linarith [(div_le_iff₀ pi_pos).mp he] : r ≤ π*a/2)]

theorem normal_limit (r : ℝ) : Tendsto (fun a => radius a r) atTop (𝓝 0) := by
  have h : Tendsto (fun a : ℝ => r/a) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  simpa only [sin_zero] using ((continuous_sin.tendsto 0).comp h).congr' (radius_eventually r).symm

theorem displacement_limit {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun a => a * radius a r) atTop (𝓝 r) := by
  rcases hr.eq_or_lt with h|h
  · subst r
    exact (tendsto_const_nhds (x := (0 : ℝ))).congr'
      ((radius_eventually 0).mono fun a ha => by simp [ha])
  have ht : Tendsto (fun a : ℝ => r/a) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_id,
      (eventually_gt_atTop (0 : ℝ)).mono fun a ha => (div_pos h ha).ne'⟩
  have he := ((hasDerivAt_sin 0).tendsto_slope_zero.comp ht).const_mul r
  rw [cos_zero, mul_one] at he
  apply he.congr'
  filter_upwards [radius_eventually r, eventually_gt_atTop (0 : ℝ)] with a ha hp
  simp only [Function.comp_apply, zero_add, sin_zero, sub_zero, smul_eq_mul, ha]
  field_simp

end Concentric4D
