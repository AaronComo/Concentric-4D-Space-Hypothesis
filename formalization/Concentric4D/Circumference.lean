import Concentric4D.Calculus
import Concentric4D.Coverage

/-! The measured circumference is an integral. Its closed form is a theorem.
Only u,v orthonormal are needed for the length computation. The radius
interpretation additionally uses tangency and the starting point on the layer. -/
noncomputable section
open Real Set Filter Topology
open scoped RealInnerProductSpace
namespace Concentric4D

variable {p u v : E4} {a s r : ℝ}

def circle (a : ℝ) (p u v : E4) (s t : ℝ) :=
  cos (s/a) • p + (a*sin (s/a)) • turn u v t

def circumference (a : ℝ) (p u v : E4) (s : ℝ) :=
  ∫ t in (0 : ℝ)..2*π, ‖deriv (circle a p u v s) t‖

theorem circle_great (ha : 0 < a) (p u v : E4) (s t : ℝ) :
    circle a p u v s t = greatCircle a p (turn u v t) s := (great_formula ha _ _ _).symm

theorem circle_deriv (a : ℝ) (p u v : E4) (s t : ℝ) :
    HasDerivAt (circle a p u v s) ((a*sin (s/a)) • spin u v t) t :=
  ((turn_deriv u v t).const_smul _).const_add _

theorem circumference_eq (ha : 0 < a) (p : E4)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : ⟪u,v⟫ = 0) (hs : s ∈ Icc 0 (π*a)) :
    circumference a p u v s = 2*π*a*sin (s/a) := by
  have hx := sin_nonneg_of_nonneg_of_le_pi (div_nonneg hs.1 ha.le)
    ((div_le_iff₀ ha).mpr hs.2)
  have e : (fun t => ‖deriv (circle a p u v s) t‖) = fun _ => a*sin (s/a) := by
    funext t
    rw [(circle_deriv a p u v s t).deriv, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg ha.le hx), spin_unit hu hv h, mul_one]
  rw [circumference, e, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem circumference_lt (ha : 0 < a) (p : E4)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : ⟪u,v⟫ = 0) (hs : s ∈ Ioo 0 (π*a)) :
    circumference a p u v s < 2*π*s := by
  rw [circumference_eq ha p hu hv h (Ioo_subset_Icc_self hs), mul_assoc (2*π)]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  exact (mul_lt_mul_of_pos_left (sin_lt (div_pos hs.1 ha)) ha).trans_eq
    (mul_div_cancel₀ _ ha.ne')

theorem circumference_deriv (ha : 0 < a) (p : E4)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : ⟪u,v⟫ = 0) (hs : s ∈ Ioo 0 (π*a)) :
    deriv (circumference a p u v) s = 2*π*cos (s/a) := by
  have hd := (((hasDerivAt_id' s).div_const a).sin).const_mul (2*π*a)
  have e : circumference a p u v =ᶠ[𝓝 s] fun t => 2*π*a*sin (t/a) :=
    Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2) fun _ ht => circumference_eq ha p hu hv h (Ioo_subset_Icc_self ht)
  rw [(hd.congr_of_eventuallyEq e).deriv]
  field_simp
  ring

theorem radius_recovery (ha : 0 < a) (p : E4)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : ⟪u,v⟫ = 0) (hs : s ∈ Ioo 0 (π*a)) :
    circumference a p u v s / √(4*π^2 - deriv (circumference a p u v) s ^ 2) = a := by
  have hx := sin_pos_of_pos_of_lt_pi (div_pos hs.1 ha) ((div_lt_iff₀ ha).mpr hs.2)
  rw [circumference_eq ha p hu hv h (Ioo_subset_Icc_self hs), circumference_deriv ha p hu hv h hs]
  have e : 4*π^2 - (2*π*cos (s/a))^2 = (2*π*sin (s/a))^2 := by
    linear_combination -4*π^2 * sin_sq_add_cos_sq (s/a)
  rw [e, sqrt_sq (by positivity)]
  field_simp
  ring

theorem normal_from_measurement (ha : 0 < a) (p : E4)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : ⟪u,v⟫ = 0) (hs : s ∈ Ioo 0 (π*a)) :
    normal a (greatCircle a p u s) =
      (deriv (circumference a p u v) s / (2*π)) • normal a p +
      (circumference a p u v s / (2*π*a)) • u := by
  rw [great_normal ha, circumference_eq ha p hu hv h (Ioo_subset_Icc_self hs),
    circumference_deriv ha p hu hv h hs, mul_div_cancel_left₀ _ (by positivity : 2*π ≠ 0),
    mul_div_cancel_left₀ _ (by positivity : 2*π*a ≠ 0)]

theorem radius_maximum (ha : 0 < a) (p : E4)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : ⟪u,v⟫ = 0) (hr : 0 ≤ r) :
    IsGreatest ((fun s => circumference a p u v s / (2*π*a)) '' Icc 0 (min r (π*a)))
      (radius a r) := by
  have e : ∀ x ∈ Icc 0 (min r (π*a)), circumference a p u v x / (2*π*a) = sin (x/a) := by
    intro x hx
    rw [circumference_eq ha p hu hv h ⟨hx.1, (le_min_iff.mp hx.2).2⟩,
      mul_div_cancel_left₀ _ (by positivity : 2*π*a ≠ 0)]
  constructor
  · let t := min (r/a) (π/2)
    have ht : t*a ∈ Icc 0 (min r (π*a)) :=
      ⟨mul_nonneg (le_min (div_nonneg hr ha.le) (by positivity)) ha.le,
        le_min ((le_div_iff₀ ha).mp (min_le_left _ _))
          (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (by linarith [pi_pos])) ha.le)⟩
    exact ⟨_,ht,by dsimp only; rw [e _ ht, mul_div_cancel_right₀ _ ha.ne']; rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    dsimp only
    rw [e x hx]
    apply sin_bound ha (div_nonneg hx.1 ha.le)
    rw [mul_div_cancel₀ _ ha.ne']
    exact (le_min_iff.mp hx.2).1

end Concentric4D
