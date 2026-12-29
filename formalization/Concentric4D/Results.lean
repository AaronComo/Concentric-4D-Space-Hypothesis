import Concentric4D.Asymptotics
import Concentric4D.Distance

/-! Results combining the measurement and projection theorems. -/
noncomputable section
open Real Set
open scoped RealInnerProductSpace
namespace Concentric4D

variable {a b s : ℝ} {p q n u v : E4}

theorem intrinsic_formula (ha : 0 < a) (hp : p ∈ layer a) (hq : q ∈ layer a) :
    intrinsicDist a p q = a * arccos (⟪p,q⟫ / a^2) := by
  rw [intrinsic_eq_arc ha hp hq, arc_formula]

theorem circle_distance (ha : 0 < a) (hp : p ∈ layer a) (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (h : ⟪u,v⟫ = 0) (hpu : ⟪p,u⟫ = 0) (hpv : ⟪p,v⟫ = 0)
    (hs : s ∈ Icc 0 (π*a)) (t : ℝ) :
    circle a p u v s t ∈ layer a ∧ intrinsicDist a p (circle a p u v s t) = s := by
  have he : ⟪p,turn u v t⟫ = 0 := by
    rw [turn, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      hpu,hpv,mul_zero,mul_zero,add_zero]
  have hm := great_mem ha hp (turn_unit hu hv h t) he s
  rw [circle_great ha, intrinsic_eq_arc ha hp hm, great_arc ha hp he hs]
  exact ⟨hm,rfl⟩

theorem measurement_identity (ha : 0 < a) (p : E4)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : ⟪u,v⟫ = 0) (hs : s ∈ Ioo 0 (π*a)) :
    (circumference a p u v s / (2*π*a))^2 + (deriv (circumference a p u v) s / (2*π))^2 = 1 := by
  rw [circumference_eq ha p hu hv h (Ioo_subset_Icc_self hs), circumference_deriv ha p hu hv h hs,
    mul_div_cancel_left₀ _ (by positivity : 2*π*a ≠ 0),
    mul_div_cancel_left₀ _ (by positivity : 2*π ≠ 0), sin_sq_add_cos_sq]

theorem radius_unique {u' v' : E4} {s' : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : ⟪u,v⟫ = 0) (hs : s ∈ Ioo 0 (π*a))
    (hu' : ‖u'‖ = 1) (hv' : ‖v'‖ = 1) (h' : ⟪u',v'⟫ = 0) (hs' : s' ∈ Ioo 0 (π*b))
    (hc : circumference a p u v s = circumference b q u' v' s')
    (hd : deriv (circumference a p u v) s = deriv (circumference b q u' v') s') :
    a = b := by
  have e := radius_recovery ha p hu hv h hs
  rw [hc,hd] at e
  exact e.symm.trans (radius_recovery hb q hu' hv' h' hs')

theorem projection_from_measurement (ha : 0 < a) (hp : p ∈ layer a)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : ⟪u,v⟫ = 0) (hpu : ⟪p,u⟫ = 0)
    (hs : s ∈ Icc 0 (π*a)) :
    project (normal a p) (normal a (greatCircle a p u s)) =
      (circumference a p u v s / (2*π*a)) • u ∧
    project (normal a p) (greatCircle a p u s - p) =
      (circumference a p u v s / (2*π)) • u := by
  rw [displacement ha hp, great_project ha hp hpu, circumference_eq ha p hu hv h hs,
    mul_div_cancel_left₀ _ (by positivity : 2*π*a ≠ 0), smul_smul,
    mul_assoc (2*π), mul_div_cancel_left₀ _ (by positivity : 2*π ≠ 0)]
  exact ⟨rfl,rfl⟩

theorem chord_length (ha : 0 < a) (hp : p ∈ layer a) (hu : ‖u‖ = 1)
    (h : ⟪p,u⟫ = 0) (hs : s ∈ Icc 0 (π*a)) :
    ‖greatCircle a p u s - p‖ = 2*a*sin (s/(2*a)) := by
  let t := s/(2*a)
  have he : s/a = 2*t := by dsimp [t]; field_simp; ring
  have ht : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi
    (div_nonneg hs.1 (by positivity)) ((div_le_iff₀ (by positivity : 0 < 2*a)).mpr
      (by nlinarith [hs.2,pi_pos]))
  have hh : ⟪greatCircle a p u s,p⟫ = cos (s/a)*a^2 := by
    rw [real_inner_comm, great_formula ha, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, h, mul_zero, add_zero, real_inner_self_eq_norm_sq, mem_layer.mp hp]
  change _ = 2*a*sin t
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2*a*sin t), norm_sub_sq_real,
    hh, mem_layer.mp (great_mem ha hp hu h s), mem_layer.mp hp,he,cos_two_mul']
  linear_combination -2*a^2 * sin_sq_add_cos_sq t

theorem chord_projection (ha : 0 < a) (hp : p ∈ layer a) (hu : ‖u‖ = 1)
    (h : ⟪p,u⟫ = 0) (hs : s ∈ Ioo 0 (π*a)) :
    let d := greatCircle a p u s - p
    project (normal a p) (‖d‖⁻¹ • d) = cos (s/(2*a)) • u := by
  dsimp only
  have hx : 0 < sin (s/(2*a)) := sin_pos_of_pos_of_lt_pi
    (div_pos hs.1 (by positivity)) ((div_lt_iff₀ (by positivity : 0 < 2*a)).mpr
      (by nlinarith [hs.2,pi_pos]))
  rw [project_smul, chord_length ha hp hu h (Ioo_subset_Icc_self hs),
    displacement ha hp, great_project ha hp h, smul_smul, smul_smul,
    show s/a = 2*(s/(2*a)) by field_simp; ring, sin_two_mul]
  congr 1
  field_simp
  ring

end Concentric4D
