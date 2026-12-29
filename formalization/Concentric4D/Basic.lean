import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module

/-! Equations (1), (2), (4), (11). The argument n of project is a unit normal.
Vectors are in the ambient space, including those in the tangent subspace. -/
noncomputable section
open Real Set
open scoped RealInnerProductSpace
namespace Concentric4D

abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev E3 := EuclideanSpace ℝ (Fin 3)

def plane (β : ℝ) : Set E4 := {p | p 3 = β}
def layer (a : ℝ) : Set E4 := {p | ‖p‖ = a}
def normal (a : ℝ) (p : E4) : E4 := a⁻¹ • p
def tangent (p : E4) : Submodule ℝ E4 := (Submodule.span ℝ {p})ᗮ
def project (n v : E4) : E4 := v - ⟪n, v⟫ • n
def disk (n : E4) (r : ℝ) : Set E4 := {y | ⟪n,y⟫ = 0 ∧ ‖y‖ ≤ r}

variable {a b : ℝ} {p q n u v : E4}

@[simp] theorem mem_layer : p ∈ layer a ↔ ‖p‖ = a := Iff.rfl

theorem layer_partition : (⋃ a > (0 : ℝ), layer a) = {p : E4 | p ≠ 0} := by
  ext x
  simp only [mem_iUnion, mem_layer, mem_setOf_eq]
  constructor
  · rintro ⟨r, hr, hx⟩
    exact norm_pos_iff.mp (hx.symm ▸ hr : 0 < ‖x‖)
  · intro h
    exact ⟨‖x‖, norm_pos_iff.mpr h, rfl⟩

theorem layer_disjoint (h : a ≠ b) : Disjoint (layer a) (layer b) := by
  exact Set.disjoint_left.mpr fun _ hp hq => h ((mem_layer.mp hp).symm.trans (mem_layer.mp hq))

theorem layer_separation (hp : p ∈ layer a) (hq : q ∈ layer b) :
    |a - b| ≤ ‖p - q‖ := by
  simpa [mem_layer.mp hp, mem_layer.mp hq] using abs_norm_sub_norm_le p q

theorem unit_normal (ha : 0 < a) (hp : p ∈ layer a) : ‖normal a p‖ = 1 := by
  rw [normal, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha),
      mem_layer.mp hp, inv_mul_cancel₀ ha.ne']

theorem scale_normal (ha : 0 < a) (p : E4) : a • normal a p = p := by
  rw [normal, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]

theorem normal_scale (ha : 0 < a) (v : E4) : normal a (a • v) = v := by
  rw [normal, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]

theorem scale_mem (ha : 0 < a) (hn : ‖n‖ = 1) : a • n ∈ layer a := by
  rw [mem_layer, norm_smul, Real.norm_eq_abs, abs_of_pos ha, hn, mul_one]

theorem gauss_bijective (ha : 0 < a) : Set.BijOn (normal a) (layer a) (layer 1) := by
  refine ⟨fun _ hp => unit_normal ha hp, ?_, ?_⟩
  · intro x _ y _ h
    simpa only [scale_normal ha] using congrArg (fun z : E4 => a • z) h
  · intro y hy
    exact ⟨a • y, scale_mem ha hy, normal_scale ha y⟩

theorem mem_tangent : v ∈ tangent p ↔ ⟪p,v⟫ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right

theorem tangent_dim (hp : p ≠ 0) : Module.finrank ℝ (tangent p) = 3 := by
  letI : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp [E4]⟩
  exact Submodule.finrank_orthogonal_span_singleton hp

theorem tangent_unit (hp : p ≠ 0) : ∃ u : E4, ⟪p,u⟫ = 0 ∧ ‖u‖ = 1 := by
  haveI : Nontrivial (tangent p) := Module.finrank_pos_iff.mp (by rw [tangent_dim hp]; decide)
  obtain ⟨v,hv⟩ := exists_ne (0 : tangent p)
  have hv' : (v : E4) ≠ 0 := fun h => hv (Subtype.ext h)
  refine ⟨‖(v : E4)‖⁻¹ • (v : E4), mem_tangent.mp ((tangent p).smul_mem _ v.property), ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv')]

theorem unit_inner (hn : ‖n‖ = 1) : ⟪n,n⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, hn, one_pow]

theorem project_perp (hn : ‖n‖ = 1) (v : E4) : ⟪n,project n v⟫ = 0 := by
  rw [project, inner_sub_right, real_inner_smul_right, unit_inner hn, mul_one, sub_self]

theorem project_fixed (hu : ⟪n,u⟫ = 0) : project n u = u := by simp [project, hu]

theorem project_normal (hn : ‖n‖ = 1) : project n n = 0 := by
  simp [project, unit_inner hn]

theorem project_idem (hn : ‖n‖ = 1) (v : E4) :
    project n (project n v) = project n v := project_fixed (project_perp hn v)

theorem project_smul (n v : E4) (c : ℝ) :
    project n (c • v) = c • project n v := by
  simp only [project, real_inner_smul_right, smul_sub, smul_smul]

theorem project_sub (n v u : E4) :
    project n (v - u) = project n v - project n u := by
  simp only [project, inner_sub_right, sub_smul]
  abel

theorem project_split (hn : ‖n‖ = 1) (hu : ⟪n,u⟫ = 0) (c d : ℝ) :
    project n (c • n + d • u) = d • u := by
  rw [project, inner_add_right, real_inner_smul_right, real_inner_smul_right, hu, unit_inner hn, mul_one, mul_zero, add_zero, add_sub_cancel_left]

theorem split_norm (hn : ‖n‖ = 1) (hu : ⟪n,u⟫ = 0) (c d : ℝ) :
    ‖c • n + d • u‖ ^ 2 = c ^ 2 + d ^ 2 * ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hu, (real_inner_comm n u).trans hu, unit_inner hn]
  rw [real_inner_self_eq_norm_sq]
  ring

theorem project_pythagoras (hn : ‖n‖ = 1) (v : E4) :
    ‖project n v‖ ^ 2 + ⟪n,v⟫ ^ 2 = ‖v‖ ^ 2 := by
  have h := split_norm hn (project_perp hn v) ⟪n,v⟫ 1
  rw [one_smul, show ⟪n,v⟫ • n + project n v = v by unfold project; abel] at h
  linarith

theorem project_contract (hn : ‖n‖ = 1) (v : E4) : ‖project n v‖ ≤ ‖v‖ := by
  nlinarith [project_pythagoras hn v, sq_nonneg ⟪n,v⟫, norm_nonneg v]

end Concentric4D
