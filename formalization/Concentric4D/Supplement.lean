import Concentric4D.Calculus

/-! Further geometric statements from sections 2 and 3. -/
noncomputable section
open Real Set Filter Topology
open scoped RealInnerProductSpace
namespace Concentric4D

variable {a b : ℝ} {p q n v u : E4}

theorem gap_attained (ha : 0 < a) (hb : 0 < b) (hp : p ∈ layer a) :
    ∃ q ∈ layer b, ‖p-q‖ = |a-b| := by
  have hn := unit_normal ha hp
  refine ⟨b • normal a p,scale_mem hb hn,?_⟩
  have eq : p - b • normal a p = (a-b) • normal a p := by
    rw [sub_smul,scale_normal ha]
  rw [eq,norm_smul,hn,mul_one,Real.norm_eq_abs]

theorem tangent_iff_velocity (ha : 0 < a) (hp : p ∈ layer a) :
    v ∈ tangent p ↔ ∃ f : ℝ → E4, f 0 = p ∧ HasDerivAt f v 0 ∧ ∀ t, f t ∈ layer a := by
  rw [mem_tangent]
  constructor
  · intro h
    obtain ⟨u,hu,eu,e⟩ := unit_direction (unit_normal ha hp) (perp_normal a h)
    have hpu : ⟪p,u⟫ = 0 := by
      rw [normal, real_inner_smul_left] at hu
      exact (mul_eq_zero.mp hu).resolve_left (inv_ne_zero ha.ne')
    refine ⟨fun t => greatCircle a p u (‖v‖*t),?_,?_,fun _ => great_mem ha hp eu hpu _⟩
    · dsimp only; rw [mul_zero,(great_initial ha p u).1]
    · have ht := (hasDerivAt_id' (0:ℝ)).const_mul ‖v‖
      have hd : HasDerivAt (greatCircle a p u) u (‖v‖ * (0:ℝ)) := by
        rw [mul_zero]; exact (great_initial ha p u).2
      simpa only [mul_one,e] using hd.scomp 0 ht
  · rintro ⟨f,hp',hd,hl⟩
    rw [← hp']
    exact velocity_tangent hd (Eventually.of_forall hl)

/-- One smooth radial excursion, including the antipodal case. -/
theorem point_detour (ha : 0 < a) (hp : p ∈ layer a) (hq : q ∈ layer a) :
    ∃ f : ℝ → E4, Continuous f ∧ f 0 = p ∧ f 1 = q ∧ ∀ t ∈ Ioo (0 : ℝ) 1, a < ‖f t‖ := by
  have hn := unit_normal ha hp
  obtain ⟨u,hu,eu,e⟩ := turn_surj hn (unit_normal ha hq)
  let θ := angle (normal a p) (normal a q)
  refine ⟨fun t => (a + t*(1-t)) • turn (normal a p) u (t*θ), ?_, ?_, ?_, ?_⟩
  · unfold turn
    fun_prop
  · simp [turn, scale_normal ha]
  · simp only [one_mul, sub_self, add_zero, θ, e, scale_normal ha]
  · intro t ht
    have h : 0 < t*(1-t) := mul_pos ht.1 (sub_pos.mpr ht.2)
    rw [norm_smul, turn_unit hn eu hu, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith

/-- A prescribed continuous orthogonal motion is lifted off the sphere.
When U(0) is the identity and U(1) moves K outside the wall, this gives
the rigid detour. Existence of a suitable destination is a hypothesis. -/
theorem rigid_detour (ha : 0 < a)
    {K : Set E4} (hK : ∀ x ∈ K, x ∈ layer a ∧ 0 < ⟪n,x⟫)
    (U : ℝ → E4 ≃ₗᵢ[ℝ] E4) (hc : Continuous (fun z : ℝ × E4 => U z.1 z.2))
    (h0 : ∀ x, U 0 x = x) :
    ∃ F : ℝ → E4 → E4, (∀ x, Continuous (fun t => F t x)) ∧
      (∀ x, F 0 x = x ∧ F 1 x = U 1 x) ∧
      (∀ t x y, ‖F t x - F t y‖ = ‖x-y‖) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, ∀ x ∈ K, a < ‖F t x‖) := by
  refine ⟨fun t x => U t (x + (t*(1-t)) • n), ?_, ?_, ?_, ?_⟩
  · intro x
    exact hc.comp (show Continuous (fun t : ℝ => (t, x + (t*(1-t)) • n)) by fun_prop)
  · intro x; simp [h0]
  · intro t x y; rw [← map_sub, add_sub_add_right_eq_sub, (U t).norm_map]
  · intro t ht x hx
    obtain ⟨hl,hi⟩ := hK x hx
    have hd : 0 < t*(1-t) := mul_pos ht.1 (sub_pos.mpr ht.2)
    rw [(U t).norm_map, ← sq_lt_sq₀ ha.le (norm_nonneg _), norm_add_sq_real,
      real_inner_smul_right, real_inner_comm n x, mem_layer.mp hl]
    nlinarith [mul_pos hd hi, sq_nonneg ‖(t*(1-t)) • n‖]

theorem normal_derivative (a : ℝ) (p v : E4) :
    HasDerivAt (fun t : ℝ => normal a (p + t • v)) (a⁻¹ • v) 0 := by
  simpa only [one_smul] using
    ((((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p).const_smul a⁻¹)

/-- The extrinsic Gauss expression, without assuming an intrinsic curvature tensor. -/
theorem gauss_expression (a : ℝ) (p : E4) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : ⟪u,v⟫ = 0) :
    let d := fun w : E4 => deriv (fun t : ℝ => normal a (p + t • w)) 0
    ⟪d u,u⟫ * ⟪d v,v⟫ - ⟪d u,v⟫^2 = 1/a^2 := by
  dsimp only
  rw [(normal_derivative a p u).deriv, (normal_derivative a p v).deriv,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    unit_inner hu,unit_inner hv,h,one_div,← inv_pow]
  ring

end Concentric4D
