import Concentric4D.Basic

/-! Great circles and their angular distance, Eq. (3). -/
noncomputable section
open Real Set
open scoped RealInnerProductSpace
namespace Concentric4D

def turn (n u : E4) (t : ℝ) : E4 := cos t • n + sin t • u
def angle (n m : E4) : ℝ := arccos ⟪n,m⟫
def arcDist (a : ℝ) (p q : E4) : ℝ := a * angle (normal a p) (normal a q)
def greatCircle (a : ℝ) (p u : E4) (s : ℝ) : E4 :=
  a • turn (normal a p) u (s/a)

variable {a s : ℝ} {n m p q u : E4}

theorem arc_formula (a : ℝ) (p q : E4) :
    arcDist a p q = a * arccos (⟪p,q⟫ / a^2) := by
  unfold arcDist angle normal
  rw [real_inner_smul_left, real_inner_smul_right, div_eq_mul_inv, ← inv_pow]
  ring_nf

theorem turn_unit (hn : ‖n‖ = 1) (hu : ‖u‖ = 1) (h : ⟪n,u⟫ = 0) (t : ℝ) :
    ‖turn n u t‖ = 1 := by
  have e := split_norm hn h (cos t) (sin t)
  rw [hu, one_pow, mul_one, add_comm ((cos t)^2), sin_sq_add_cos_sq] at e
  exact (sq_eq_one_iff.mp e).resolve_right (by linarith [norm_nonneg (cos t • n + sin t • u)])

theorem angle_turn (hn : ‖n‖ = 1) (h : ⟪n,u⟫ = 0)
    {t : ℝ} (ht : t ∈ Icc 0 π) : angle n (turn n u t) = t := by
  simp only [mul_one, mul_zero, add_zero, angle, turn, inner_add_right, real_inner_smul_right, unit_inner hn, h,
    arccos_cos ht.1 ht.2]

theorem perp_normal (a : ℝ) (h : ⟪p,u⟫ = 0) : ⟪normal a p,u⟫ = 0 := by
  rw [normal, real_inner_smul_left, h, mul_zero]

theorem great_formula (ha : 0 < a) (p u : E4) (s : ℝ) :
    greatCircle a p u s = cos (s/a) • p + (a * sin (s/a)) • u := by
  rw [greatCircle, turn, smul_add, smul_comm a (cos _), scale_normal ha, smul_smul]

theorem great_mem (ha : 0 < a) (hp : p ∈ layer a) (hu : ‖u‖ = 1)
    (h : ⟪p,u⟫ = 0) (s : ℝ) : greatCircle a p u s ∈ layer a :=
  scale_mem ha (turn_unit (unit_normal ha hp) hu (perp_normal a h) _)

theorem great_arc (ha : 0 < a) (hp : p ∈ layer a) (h : ⟪p,u⟫ = 0)
    (hs : s ∈ Icc 0 (π*a)) : arcDist a p (greatCircle a p u s) = s := by
  rw [arcDist, greatCircle, normal_scale ha, angle_turn (unit_normal ha hp)
    (perp_normal a h) ⟨div_nonneg hs.1 ha.le, (div_le_iff₀ ha).mpr hs.2⟩,
    mul_div_cancel₀ _ ha.ne']

theorem inner_bounds (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) :
    ⟪n,m⟫ ∈ Icc (-1 : ℝ) 1 := by
  exact abs_le.mp (by simpa [hn, hm] using abs_real_inner_le_norm n m)

theorem cos_angle (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) :
    cos (angle n m) = ⟪n,m⟫ :=
  cos_arccos (inner_bounds hn hm).1 (inner_bounds hn hm).2

theorem norm_project_unit (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) :
    ‖project n m‖ = sin (angle n m) := by
  have e := project_pythagoras hn m
  rw [hm, ← cos_angle hn hm] at e
  have hs : 0 ≤ sin (angle n m) := sin_nonneg_of_nonneg_of_le_pi
    (arccos_nonneg _) (arccos_le_pi _)
  nlinarith [norm_nonneg (project n m), sin_sq_add_cos_sq (angle n m)]

/-- The degenerate case includes both coincident and antipodal points. -/
theorem unit_direction (hn : ‖n‖ = 1) (h : ⟪n,u⟫ = 0) :
    ∃ v : E4, ⟪n,v⟫ = 0 ∧ ‖v‖ = 1 ∧ ‖u‖ • v = u := by
  by_cases hu : u = 0
  · obtain ⟨v,hv,ev⟩ := tangent_unit (norm_ne_zero_iff.mp (by rw [hn]; norm_num))
    exact ⟨v,hv,ev,by simp [hu]⟩
  · have hp := norm_pos_iff.mpr hu
    refine ⟨‖u‖⁻¹ • u, by rw [real_inner_smul_right, h, mul_zero], ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
    · rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]

theorem turn_surj (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) :
    ∃ u : E4, ⟪n,u⟫ = 0 ∧ ‖u‖ = 1 ∧ turn n u (angle n m) = m := by
  obtain ⟨u,hu,eu,h⟩ := unit_direction hn (project_perp hn m)
  refine ⟨u,hu,eu,?_⟩
  rw [turn, cos_angle hn hm, ← norm_project_unit hn hm, h, project]
  abel

-- Eq. (12) and the two trigonometric versions of Eq. (13).
theorem great_normal (ha : 0 < a) (p u : E4) (s : ℝ) :
    normal a (greatCircle a p u s) =
      cos (s/a) • normal a p + sin (s/a) • u := normal_scale ha _

theorem great_project (ha : 0 < a) (hp : p ∈ layer a) (h : ⟪p,u⟫ = 0) (s : ℝ) :
    project (normal a p) (normal a (greatCircle a p u s)) = sin (s/a) • u := by
  rw [great_normal ha, project_split (unit_normal ha hp) (perp_normal a h)]

theorem displacement (ha : 0 < a) (hp : p ∈ layer a) (q : E4) :
    project (normal a p) (q - p) = a • project (normal a p) (normal a q) := by
  have h : project (normal a p) p = 0 := by
    calc
      _ = project (normal a p) (a • normal a p) := by rw [scale_normal ha]
      _ = 0 := by rw [project_smul, project_normal (unit_normal ha hp), smul_zero]
  rw [project_sub, h, sub_zero, ← project_smul, scale_normal ha]

end Concentric4D
