import Concentric4D.GreatCircle

/-! Exact images of spherical caps, spheres and balls. Equations (14)–(16). -/
noncomputable section
open Real Set
open scoped RealInnerProductSpace
namespace Concentric4D

def radius (a r : ℝ) := sin (min (r/a) (π/2))
def observed (a : ℝ) (p : E4) (r : ℝ) : Set E4 :=
  {y | ∃ q ∈ layer a, arcDist a p q ≤ r ∧ project (normal a p) (normal a q) = y}
def sights (n : E4) := project n '' layer 1

variable {a r l : ℝ} {p n y : E4}

theorem radius_piecewise (ha : 0 < a) (r : ℝ) :
    radius a r = if r ≤ π*a/2 then sin (r/a) else 1 := by
  unfold radius
  have e : r/a ≤ π/2 ↔ r ≤ π*a/2 := by rw [div_le_iff₀ ha]; ring_nf
  split_ifs with h
  · rw [min_eq_left (e.mpr h)]
  · rw [min_eq_right (le_of_not_ge (mt e.mp h)), sin_pi_div_two]

theorem sin_bound (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t) (hs : a*t ≤ r) :
    sin t ≤ radius a r := by
  rw [radius_piecewise ha]
  split_ifs with h
  · apply sin_le_sin_of_le_of_le_pi_div_two
    · linarith [pi_pos]
    · rw [div_le_iff₀ ha]; linarith
    · rw [le_div_iff₀ ha, mul_comm]; exact hs
  · exact sin_le_one _

theorem projected_normals_eq_disk (ha : 0 < a) (hp : p ∈ layer a) (hr : 0 ≤ r) :
    observed a p r = disk (normal a p) (radius a r) := by
  have hn := unit_normal ha hp
  ext y
  constructor
  · rintro ⟨q,hq,hd,rfl⟩
    refine ⟨project_perp hn _, ?_⟩
    rw [norm_project_unit hn (unit_normal ha hq)]
    exact sin_bound ha (arccos_nonneg _) hd
  · rintro ⟨hy,he⟩
    obtain ⟨u,hu,eu,ey⟩ := unit_direction hn hy
    let t := arcsin ‖y‖
    have hy1 : ‖y‖ ≤ 1 := he.trans (sin_le_one _)
    have hy0 : -1 ≤ ‖y‖ := by linarith [norm_nonneg y]
    have ht : t ∈ Icc 0 π := ⟨arcsin_nonneg.mpr (norm_nonneg y),
      (arcsin_le_pi_div_two _).trans (by linarith [pi_pos])⟩
    have htr : t ≤ r/a := by
      apply le_trans _ (min_le_left (r/a) (π/2))
      apply (arcsin_le_iff_le_sin ⟨hy0,hy1⟩ ⟨?_,min_le_right _ _⟩).mpr he
      exact le_min (by linarith [div_nonneg hr ha.le, pi_pos]) (by linarith [pi_pos])
    refine ⟨a • turn (normal a p) u t, scale_mem ha (turn_unit hn eu hu t), ?_, ?_⟩
    · rw [arcDist, normal_scale ha, angle_turn hn hu ht, mul_comm]
      exact (le_div_iff₀ ha).mp htr
    · rw [normal_scale ha, turn, project_split hn hu, show sin t = ‖y‖ from sin_arcsin hy0 hy1, ey]

/-- Two lifts coincide on the rim. This construction also works for radius zero. -/
theorem sphere_image (hn : ‖n‖ = 1) (hl : 0 ≤ l) :
    project n '' layer l = disk n l := by
  ext y
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨project_perp hn v, (project_contract hn v).trans_eq (mem_layer.mp hv)⟩
  · rintro ⟨hy,he⟩
    have he' : 0 ≤ l^2 - ‖y‖^2 := by nlinarith [norm_nonneg y]
    refine ⟨√(l^2 - ‖y‖^2) • n + (1 : ℝ) • y, ?_, ?_⟩
    · rw [mem_layer, ← sq_eq_sq₀ (norm_nonneg _) hl, split_norm hn hy,
        sq_sqrt he', one_pow, one_mul, sub_add_cancel]
    · rw [project_split hn hy, one_smul]

theorem ball_image (hn : ‖n‖ = 1) (hl : 0 ≤ l) :
    project n '' {v | ‖v‖ ≤ l} = disk n l := by
  apply Set.Subset.antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact ⟨project_perp hn _, (project_contract hn v).trans hv⟩
  · rw [← sphere_image hn hl]
    exact Set.image_mono fun _ h => (mem_layer.mp h).le

theorem full_coverage_iff (ha : 0 < a) (hp : p ∈ layer a) (hr : 0 ≤ r) :
    observed a p r = sights (normal a p) ↔ π*a/2 ≤ r := by
  have hn := unit_normal ha hp
  rw [projected_normals_eq_disk ha hp hr, sights, sphere_image hn zero_le_one]
  constructor
  · intro h
    obtain ⟨u,hu,eu⟩ := tangent_unit (norm_ne_zero_iff.mp (by rw [hn]; norm_num))
    have hd : u ∈ disk (normal a p) 1 := ⟨hu,eu.le⟩
    rw [← h] at hd
    have he := hd.2
    by_contra! hlt
    rw [eu, radius_piecewise ha, if_pos hlt.le] at he
    have hx : r/a < π/2 := (div_lt_iff₀ ha).mpr (by linarith)
    have e := sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [div_nonneg hr ha.le,pi_pos] : -(π/2) ≤ r/a) le_rfl hx
    rw [sin_pi_div_two] at e
    exact not_le_of_gt e he
  · intro h
    have h' : π/2 ≤ r/a := (le_div_iff₀ ha).mpr (by linarith)
    rw [radius, min_eq_right h', sin_pi_div_two]

theorem displacement_image (ha : 0 < a) (hp : p ∈ layer a) (hr : 0 ≤ r) :
    {y | ∃ q ∈ layer a, arcDist a p q ≤ r ∧ project (normal a p) (q-p) = y} =
      disk (normal a p) (a * radius a r) := by
  ext y
  constructor
  · rintro ⟨q,hq,hd,rfl⟩
    have h : project (normal a p) (normal a q) ∈ observed a p r := ⟨q,hq,hd,rfl⟩
    rw [projected_normals_eq_disk ha hp hr] at h
    refine ⟨project_perp (unit_normal ha hp) _,?_⟩
    rw [displacement ha hp, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left h.2 ha.le
  · rintro ⟨hy,he⟩
    have h : normal a y ∈ observed a p r := by
      rw [projected_normals_eq_disk ha hp hr]
      refine ⟨by change ⟪normal a p, a⁻¹ • y⟫ = 0; rw [real_inner_smul_right, hy, mul_zero],?_⟩
      rw [normal, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha),
        inv_mul_le_iff₀ ha]
      exact he
    obtain ⟨q,hq,hd,eq⟩ := h
    exact ⟨q,hq,hd,by rw [displacement ha hp, eq, scale_normal ha]⟩

end Concentric4D
