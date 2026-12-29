import Concentric4D.Calculus
import Concentric4D.Coverage

/-! Intrinsic distance. A path consists of finitely many continuous pieces,
each differentiable on its interior with integrable speed. This includes
piecewise C¹ curves. The minimum is attained by a smooth great circle. -/
noncomputable section
open Real Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace Concentric4D

inductive PathLength (a : ℝ) : E4 → E4 → ℝ → Prop where
  | piece (f v : ℝ → E4) (b c : ℝ) (hbc : b ≤ c)
      (hf : ContinuousOn f (Icc b c)) (hl : ∀ x ∈ Icc b c, f x ∈ layer a)
      (hd : ∀ x ∈ Ioo b c, HasDerivAt f (v x) x)
      (hi : IntegrableOn (fun x => ‖v x‖) (Icc b c)) :
      PathLength a (f b) (f c) (∫ x in b..c, ‖v x‖)
  | join {p q z : E4} {l k : ℝ} (h : PathLength a p q l) (g : PathLength a q z k) :
      PathLength a p z (l+k)

def intrinsicDist (a : ℝ) (p q : E4) := sInf {l | PathLength a p q l}

variable {a k l : ℝ} {p q n m v : E4}

private theorem strict_rad (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hk : k ∈ Ioo 0 1) :
    |k * ⟪n,m⟫| < 1 := by
  rw [abs_mul, abs_of_pos hk.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_right hk.1.le
    (abs_le.mpr (inner_bounds hn hm))) hk.2

private theorem speed_bound (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hk : k ∈ Ioo 0 1)
    (hv : ⟪m,v⟫ = 0) :
    -(k * ⟪n,v⟫) / √(1 - (k * ⟪n,m⟫)^2) ≤ ‖v‖ := by
  have hx := strict_rad hn hm hk
  have hd : 0 < 1 - (k * ⟪n,m⟫)^2 := by nlinarith [sq_abs (k * ⟪n,m⟫), abs_nonneg (k * ⟪n,m⟫)]
  have he : ⟪project m n,v⟫ = ⟪n,v⟫ := by
    rw [project, inner_sub_left, real_inner_smul_left, hv, mul_zero, sub_zero]
  have hc := abs_real_inner_le_norm (project m n) v
  rw [he] at hc
  have hpy := project_pythagoras hm n
  rw [hn, real_inner_comm n m] at hpy
  have hsq : k^2 ≤ 1 := by nlinarith [hk.1,hk.2]
  have hp : k * ‖project m n‖ ≤ √(1 - (k * ⟪n,m⟫)^2) := by
    apply (Real.le_sqrt (by exact mul_nonneg hk.1.le (norm_nonneg _)) hd.le).mpr
    rw [mul_pow, mul_pow]
    nlinarith [congrArg (fun z : ℝ => k^2*z) hpy]
  rw [div_le_iff₀ (sqrt_pos.mpr hd)]
  calc
    _ ≤ |k * ⟪n,v⟫| := neg_le_abs _
    _ = k * |⟪n,v⟫| := by rw [abs_mul, abs_of_pos hk.1]
    _ ≤ k * (‖project m n‖ * ‖v‖) := mul_le_mul_of_nonneg_left hc hk.1.le
    _ ≤ _ := by rw [← mul_assoc, mul_comm ‖v‖]; exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)

def potential (a k : ℝ) (n x : E4) := a * arccos (k * ⟪n,normal a x⟫)

private theorem potential_le (ha : 0 < a) (hn : ‖n‖ = 1) (hk : k ∈ Ioo 0 1)
    (path : PathLength a p q l) : potential a k n q - potential a k n p ≤ l := by
  induction path with
  | join _ _ ih ig => linarith
  | piece f v b c hbc hf hl hd hi =>
    let g := fun x => -(k * ⟪n,v x⟫) / √(1 - (k * ⟪n,normal a (f x)⟫)^2)
    apply intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
      (g := fun x => potential a k n (f x)) (g' := g) hbc _ _ hi
    · intro x hx
      have h := velocity_tangent (hd x hx) (a := a)
        (Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) fun t ht => hl t (Ioo_subset_Icc_self ht))
      exact speed_bound hn (unit_normal ha (hl x (Ioo_subset_Icc_self hx))) hk (perp_normal a h)
    · unfold potential normal
      exact continuousOn_const.mul (continuous_arccos.comp_continuousOn
        (continuousOn_const.mul (continuousOn_const.inner (hf.const_smul _))))
    · intro x hx
      have hx' := abs_lt.mp (strict_rad hn (unit_normal ha (hl x (Ioo_subset_Icc_self hx))) hk)
      have di := (HasDerivAt.inner ℝ (hasDerivAt_const x n)
        ((hd x hx).const_smul a⁻¹)).const_mul k
      rw [inner_zero_left, add_zero, real_inner_smul_right] at di
      have d := ((hasDerivAt_arccos hx'.1.ne' hx'.2.ne).comp x di).const_mul a
      apply HasDerivAt.hasDerivWithinAt
      convert d using 1
      dsimp [g, normal]
      ring_nf
      field_simp

theorem path_lower (ha : 0 < a) (hp : p ∈ layer a) (path : PathLength a p q l) :
    arcDist a p q ≤ l := by
  have hn := unit_normal ha hp
  have hc : Continuous (fun k : ℝ => potential a k (normal a p) q -
      potential a k (normal a p) p) := by
    unfold potential
    fun_prop
  have ht := hc.continuousWithinAt (s := Iio 1) (x := 1)
  have h := le_of_tendsto (show Tendsto _ (𝓝[<] (1 : ℝ)) _ from ht)
    (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun k hk => potential_le ha hn hk path)
  simpa only [potential, one_mul, unit_inner hn, arccos_one, mul_zero, sub_zero] using h

theorem path_attained (ha : 0 < a) (hp : p ∈ layer a) (hq : q ∈ layer a) :
    PathLength a p q (arcDist a p q) := by
  have hn := unit_normal ha hp
  obtain ⟨u,hu,eu,e⟩ := turn_surj hn (unit_normal ha hq)
  let s := arcDist a p q
  let f := fun t : ℝ => a • turn (normal a p) u (t/a)
  let v := fun t : ℝ => spin (normal a p) u (t/a)
  have hs : 0 ≤ s := mul_nonneg ha.le (arccos_nonneg _)
  have h0 : f 0 = p := (great_initial ha p u).1
  have h1 : f s = q := by
    dsimp only [f, s, arcDist]
    rw [mul_div_cancel_left₀ _ ha.ne', e, scale_normal ha]
  have ev : (fun x => ‖v x‖) = fun _ => (1 : ℝ) := funext fun _ => spin_unit hn eu hu _
  have hi : IntegrableOn (fun x => ‖v x‖) (Icc 0 s) := by
    rw [ev]; exact continuousOn_const.integrableOn_Icc
  have path := PathLength.piece f v 0 s hs
    (fun x _ => (arc_deriv ha (normal a p) u x).continuousAt.continuousWithinAt)
    (fun _ _ => scale_mem ha (turn_unit hn eu hu _))
    (fun x _ => arc_deriv ha _ _ x) hi
  rw [h0, h1, ev, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at path
  exact path

theorem intrinsic_eq_arc (ha : 0 < a) (hp : p ∈ layer a) (hq : q ∈ layer a) :
    intrinsicDist a p q = arcDist a p q :=
  IsLeast.csInf_eq (s := {l | PathLength a p q l})
    ⟨path_attained ha hp hq, fun _ h => path_lower ha hp h⟩

def intrinsicNormals (a : ℝ) (p : E4) (r : ℝ) : Set E4 :=
  {y | ∃ q ∈ layer a, intrinsicDist a p q ≤ r ∧ project (normal a p) (normal a q) = y}

theorem intrinsic_observed (ha : 0 < a) (hp : p ∈ layer a) (r : ℝ) :
    intrinsicNormals a p r = observed a p r := by
  ext y
  constructor <;> rintro ⟨q,hq,hd,he⟩ <;> refine ⟨q,hq,?_,he⟩ <;>
    simpa only [intrinsic_eq_arc ha hp hq] using hd

theorem normal_projection_ball (ha : 0 < a) (hp : p ∈ layer a) {r : ℝ} (hr : 0 ≤ r) :
    intrinsicNormals a p r = disk (normal a p) (radius a r) := by
  rw [intrinsic_observed ha hp, projected_normals_eq_disk ha hp hr]

theorem intrinsic_full_coverage_iff (ha : 0 < a) (hp : p ∈ layer a) {r : ℝ} (hr : 0 ≤ r) :
    intrinsicNormals a p r = sights (normal a p) ↔ π*a/2 ≤ r := by
  rw [intrinsic_observed ha hp, full_coverage_iff ha hp hr]

end Concentric4D
