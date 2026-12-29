import Concentric4D.Distance
import Concentric4D.Parallel
noncomputable section
open Real Set
open scoped RealInnerProductSpace
namespace Concentric4D

def xyz (p : E4) : E3 := ![p 0, p 1, p 2]
def pack (x : E3) (w : ℝ) : E4 := ![x 0, x 1, x 2, w]

theorem xyz_pack (x : E3) (w : ℝ) : xyz (pack x w) = x := by
  ext i; fin_cases i <;> rfl

theorem pack_xyz (p : E4) : pack (xyz p) (p 3) = p := by
  ext i; fin_cases i <;> rfl

theorem pack_norm (x : E3) (w : ℝ) : ‖pack x w‖^2 = ‖x‖^2 + w^2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four, Fin.sum_univ_three,
    Real.norm_eq_abs, sq_abs]
  rfl

theorem pack_mem {a : ℝ} (ha : 0 ≤ a) (x : E3) (w : ℝ) :
    pack x w ∈ layer a ↔ ‖x‖^2 + w^2 = a^2 := by
  rw [mem_layer, ← sq_eq_sq₀ (norm_nonneg _) ha, pack_norm]

theorem xyz_image {a : ℝ} (ha : 0 ≤ a) :
    xyz '' layer a = Metric.closedBall (0 : E3) a := by
  ext x
  rw [Metric.mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨p,hp,rfl⟩
    have eq := pack_norm (xyz p) (p 3)
    rw [pack_xyz, mem_layer.mp hp] at eq
    nlinarith [norm_nonneg (xyz p), sq_nonneg (p 3)]
  · intro hx
    refine ⟨pack x √(a^2 - ‖x‖^2),?_,xyz_pack _ _⟩
    rw [pack_mem ha, sq_sqrt (by nlinarith [norm_nonneg x] : 0 ≤ a^2 - ‖x‖^2)]
    ring

theorem xyz_fiber {a : ℝ} (ha : 0 ≤ a) {x : E3} (hx : ‖x‖ ≤ a) (w : ℝ) :
    pack x w ∈ layer a ↔ w = √(a^2-‖x‖^2) ∨ w = -√(a^2-‖x‖^2) := by
  rw [pack_mem ha, ← sq_eq_sq_iff_eq_or_eq_neg, sq_sqrt (by nlinarith [norm_nonneg x] :
    0 ≤ a^2 - ‖x‖^2)]
  constructor <;> intro h <;> linarith

theorem height_mem {R : ℝ} {z : Chart} (h : ‖z.1‖ < R+z.2) :
    pack z.1 (R + height R z) ∈ layer (R+z.2) := by
  rw [height, add_sub_cancel, pack_mem ((norm_nonneg _).trans h.le),
    sq_sqrt (by nlinarith [norm_nonneg z.1] : 0 ≤ (R+z.2)^2 - ‖z.1‖^2)]
  ring

theorem chart_normal_eq (R : ℝ) (z : Chart) :
    pack (chartNormal R z).1 (chartNormal R z).2 =
      normal (R+z.2) (pack z.1 (R + height R z)) := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · exact div_eq_inv_mul _ _

theorem project_equivariant (U : E4 ≃ₗᵢ[ℝ] E4) (n v : E4) :
    project (U n) (U v) = U (project n v) := by
  rw [project, project, U.inner_map_map, map_sub, map_smul]

theorem observers_congruent {a r : ℝ} {p q : E4} (ha : 0 < a)
    (hp : p ∈ layer a) (hq : q ∈ layer a) (hr : 0 ≤ r) :
    ∃ U : E4 ≃ₗᵢ[ℝ] E4, U p = q ∧ U '' intrinsicNormals a p r = intrinsicNormals a q r := by
  obtain ⟨U,hU⟩ : ∃ U : E4 ≃ₗᵢ[ℝ] E4, U p = q :=
    ⟨_,Submodule.reflection_sub ((mem_layer.mp hp).trans (mem_layer.mp hq).symm)⟩
  refine ⟨U,hU,?_⟩
  rw [normal_projection_ball ha hp hr,normal_projection_ball ha hq hr]
  have hn : normal a q = U (normal a p) := by rw [normal,normal,map_smul,hU]
  rw [hn]
  ext v
  obtain ⟨x,rfl⟩ := U.surjective v
  have eq : U x ∈ disk (U (normal a p)) (radius a r) ↔ x ∈ disk (normal a p) (radius a r) := by
    simp only [disk, mem_setOf_eq, U.inner_map_map, U.norm_map]
  rw [eq]
  constructor
  · rintro ⟨y,hy,he⟩
    exact U.injective he ▸ hy
  · intro hx
    exact ⟨x,hx,rfl⟩

end Concentric4D
