import Lean.Util.CollectAxioms
import Concentric4D

/-!
Independent checks against the unmodified v8 package.
The first two results avoid the candidate radius, the cap theorem, the
maximum theorem and both original coverage theorems. They use the already
proved path-distance identity, plus elementary inner product geometry.
-/
open Concentric4D Real Set
open scoped RealInnerProductSpace
noncomputable section
namespace ReviewV8
variable {a r s : ℝ} {p q u v y : E4}

/-- Exact inverse test. The nearest lift has nonnegative normal component. -/
theorem reach (ha : 0 < a) (hp : p ∈ layer a) (r : ℝ) (y : E4) :
    y ∈ intrinsicNormals a p r ↔
    ⟪normal a p,y⟫ = 0 ∧ ‖y‖ ≤ 1 ∧ a * arcsin ‖y‖ ≤ r := by
  have hn := unit_normal ha hp
  constructor
  · rintro ⟨x,hx,hd,rfl⟩
    have hm := unit_normal ha hx
    refine ⟨project_perp hn _, (project_contract hn _).trans_eq hm, ?_⟩
    rw [intrinsic_eq_arc ha hp hx,arcDist,angle] at hd
    apply le_trans _ hd
    apply mul_le_mul_of_nonneg_left _ ha.le
    rw [arcsin_eq_arccos (norm_nonneg _)]
    apply arccos_le_arccos
    have he := project_pythagoras hn (normal a x)
    rw [hm, one_pow] at he
    rw [show 1 - ‖project (normal a p) (normal a x)‖^2 =
      ⟪normal a p,normal a x⟫^2 by linarith, sqrt_sq_eq_abs]
    exact le_abs_self _
  · rintro ⟨hy,hl,hd⟩
    let c := √(1-‖y‖^2)
    let m := c • normal a p + (1:ℝ) • y
    have hm : ‖m‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, split_norm hn hy, one_pow,
        one_mul, show c^2 = 1-‖y‖^2 from sq_sqrt (by nlinarith [norm_nonneg y])]
      ring
    have he : ⟪normal a p,m⟫ = c := by
      unfold m
      rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,unit_inner hn,hy]
      ring
    refine ⟨a • m,scale_mem ha hm,?_,?_⟩
    · rw [intrinsic_eq_arc ha hp (scale_mem ha hm),arcDist,normal_scale ha,angle,he]
      rw [arcsin_eq_arccos (norm_nonneg y)] at hd
      exact hd
    · rw [normal_scale ha, project_split hn hy,one_smul]

/-- No formula for the radius of an image ball is used. -/
theorem cutoff (ha : 0 < a) (hp : p ∈ layer a) (r : ℝ) :
    intrinsicNormals a p r = sights (normal a p) ↔ π*a/2 ≤ r := by
  have hn := unit_normal ha hp
  constructor
  · intro he
    obtain ⟨w,hw,ew⟩ := tangent_unit (norm_ne_zero_iff.mp (by rw [hn]; norm_num))
    have hm : w ∈ sights (normal a p) := ⟨w,ew,project_fixed hw⟩
    rw [← he,reach ha hp,ew,arcsin_one] at hm
    linarith [hm.2.2]
  · intro hr
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,_,rfl⟩
      exact ⟨normal a x,unit_normal ha hx,rfl⟩
    · rintro _ ⟨w,hw,rfl⟩
      apply (reach ha hp _ _).mpr
      exact ⟨project_perp hn _, (project_contract hn _).trans_eq (mem_layer.mp hw),
        (mul_le_mul_of_nonneg_left (arcsin_le_pi_div_two _) ha.le).trans (by linarith)⟩

/-- A valid endpoint follows when the unit hypothesis is restored. -/
theorem valid_arc (ha : 0 < a) (hp : p ∈ layer a) (hu : ‖u‖ = 1)
    (h : ⟪p,u⟫ = 0) (hs : s ∈ Icc 0 (π*a)) :
    greatCircle a p u s ∈ layer a ∧ intrinsicDist a p (greatCircle a p u s) = s := by
  have hq := great_mem ha hp hu h s
  exact ⟨hq,(intrinsic_eq_arc ha hp hq).trans (great_arc ha hp h hs)⟩

/-- Negative control. The arcDist formula alone admits an off-layer endpoint. -/
theorem zero_direction (hp : p ∈ layer 1) :
    arcDist 1 p (greatCircle 1 p 0 (π/2)) = π/2 ∧
    greatCircle 1 p 0 (π/2) ∉ layer 1 := by
  refine ⟨great_arc zero_lt_one hp (inner_zero_right _) ⟨by positivity,by linarith [pi_pos]⟩,?_⟩
  simp [great_formula zero_lt_one]

/-- Negative control. At s = π/2 choose the second axis equal to the base point.
The length and inverse formula still work, yet one point is the base point. -/
theorem bad_frame (hp : p ∈ layer 1) (hu : ‖u‖ = 1) (h : ⟪p,u⟫ = 0) :
    circumference 1 p u p (π/2) / √(4*π^2 - deriv (circumference 1 p u p) (π/2)^2) = 1 ∧
    intrinsicDist 1 p (circle 1 p u p (π/2) (π/2)) ≠ π/2 := by
  have hs : π/2 ∈ Ioo 0 (π*1) := ⟨by positivity,by linarith [pi_pos]⟩
  refine ⟨radius_recovery zero_lt_one p hu (mem_layer.mp hp) ((real_inner_comm p u).trans h) hs,?_⟩
  have e : circle 1 p u p (π/2) (π/2) = p := by simp [circle,turn]
  rw [e,intrinsic_formula zero_lt_one hp hp,unit_inner (mem_layer.mp hp)]
  simp
  linarith [pi_pos]

/-- No zero-by-convention derivatives on the actual window. -/
theorem regular_window {L D R : ℝ} {z : Chart} (hz : z ∈ window L D) (hr : D+L < R) :
    ContDiffAt ℝ ⊤ (fun w => height R w - w.2) z := by
  have hx : ‖z.1‖ ≤ L := by simpa using Metric.mem_closedBall.mp hz.1
  have hq : 0 < (R+z.2)^2 - ‖z.1‖^2 := by
    have h : ‖z.1‖ < R + z.2 := by linarith [hz.2.1]
    nlinarith [norm_nonneg z.1]
  exact (((((contDiffAt_const.add contDiffAt_snd).pow 2).sub
    (ContDiffAt.norm_sq ℝ contDiffAt_fst)).sqrt hq.ne').sub contDiffAt_const).sub contDiffAt_snd

end ReviewV8

/-! Compare the explicitly parametrized circle to a set defined from the
intrinsic distance and an observer's two-plane. The set contains no sine
or cosine, and no circumference or formula for recovering a radius. -/
open Concentric4D Real Set
open scoped RealInnerProductSpace
namespace ReviewV8
variable {a s : ℝ} {p q u v : E4}

def sectionPoints (a : ℝ) (p u v : E4) (s : ℝ) : Set E4 :=
  {q | q ∈ layer a ∧ intrinsicDist a p q = s ∧
    ∃ x y : ℝ, project (normal a p) (normal a q) = x • u + y • v}

private theorem polar {x y : ℝ} (h : x^2 + y^2 = 1) :
    ∃ t ∈ Ico 0 (2*π), cos t = x ∧ sin t = y := by
  have hc := cos_arccos (by nlinarith [sq_nonneg y] : -1 ≤ x)
    (by nlinarith [sq_nonneg y] : x ≤ 1)
  have hs : sin (arccos x) = |y| := by
    rw [sin_arccos,show 1-x^2 = y^2 by linarith,sqrt_sq_eq_abs]
  by_cases hy : 0 ≤ y
  · exact ⟨arccos x,⟨arccos_nonneg _,by linarith [arccos_le_pi x,pi_pos]⟩,
      hc,hs.trans (abs_of_nonneg hy)⟩
  · have hp := arccos_pos.mpr (by nlinarith [sq_pos_of_ne_zero (lt_of_not_ge hy).ne] : x < 1)
    refine ⟨2*π - arccos x,⟨by linarith [arccos_le_pi x,pi_pos],by linarith⟩,?_,?_⟩
    · rw [cos_two_pi_sub,hc]
    · rw [sin_two_pi_sub,hs,abs_of_neg (lt_of_not_ge hy),neg_neg]

theorem circle_exact (ha : 0 < a) (hp : p ∈ layer a) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : ⟪u,v⟫ = 0) (hpu : ⟪p,u⟫ = 0) (hpv : ⟪p,v⟫ = 0) (hs : s ∈ Ioo 0 (π*a)) :
    circle a p u v s '' Ico 0 (2*π) = sectionPoints a p u v s := by
  have hn := unit_normal ha hp
  have ht : 0 < sin (s/a) := sin_pos_of_pos_of_lt_pi (div_pos hs.1 ha)
    ((div_lt_iff₀ ha).mpr hs.2)
  ext q
  constructor
  · rintro ⟨t,_,rfl⟩
    obtain ⟨hm,hd⟩ := circle_distance ha hp hu hv h hpu hpv (Ioo_subset_Icc_self hs) t
    have he : ⟪p,turn u v t⟫ = 0 := by
      rw [turn,inner_add_right,real_inner_smul_right,real_inner_smul_right,hpu,hpv]
      ring
    refine ⟨hm,hd,sin (s/a)*cos t,sin (s/a)*sin t,?_⟩
    rw [circle_great ha,great_project ha hp he,turn,smul_add,smul_smul,smul_smul]
  · rintro ⟨hq,hd,x,y,hxy⟩
    have hm := unit_normal ha hq
    have he : angle (normal a p) (normal a q) = s/a := by
      rw [intrinsic_eq_arc ha hp hq, arcDist] at hd
      exact (eq_div_iff ha.ne').mpr (by rw [mul_comm]; exact hd)
    have hw := norm_project_unit hn hm
    rw [he,hxy] at hw
    have hnxy := split_norm hu h x y
    rw [hw,hv,one_pow,mul_one] at hnxy
    have hc : (x/sin (s/a))^2 + (y/sin (s/a))^2 = 1 := by
      rw [div_pow,div_pow,← add_div,← hnxy,div_self (by positivity)]
    obtain ⟨t,hit,ec,es⟩ := polar hc
    have hy : sin (s/a) • turn u v t = project (normal a p) (normal a q) := by
      rw [turn,ec,es,smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ ht.ne',
        mul_div_cancel₀ _ ht.ne',hxy]
    have hi := cos_angle hn hm
    rw [he] at hi
    refine ⟨t,hit,?_⟩
    rw [circle_great ha,greatCircle,turn,hy,hi,project,add_sub_cancel,scale_normal ha]

theorem circle_once (ha : 0 < a) (p : E4) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : ⟪u,v⟫ = 0) (hs : s ∈ Ioo 0 (π*a)) :
    InjOn (circle a p u v s) (Ico 0 (2*π)) := by
  intro t ht w hw eq
  have he : 0 < sin (s/a) := sin_pos_of_pos_of_lt_pi (div_pos hs.1 ha)
    ((div_lt_iff₀ ha).mpr hs.2)
  have et : turn u v t = turn u v w := by
    unfold circle at eq
    exact (smul_right_injective E4 (mul_pos ha he).ne') (add_left_cancel eq)
  have ht' := congrArg (fun z : E4 => ⟪turn u v t,z⟫) et
  change ⟪turn u v t,turn u v t⟫ = ⟪turn u v t,turn u v w⟫ at ht'
  rw [unit_inner (turn_unit hu hv h _)] at ht'
  simp only [turn,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,unit_inner hu,unit_inner hv,h,(real_inner_comm u v).trans h] at ht'
  have hx : cos (t-w) = 1 := by rw [cos_sub]; linarith
  exact sub_eq_zero.mp ((cos_eq_one_iff_of_lt_of_lt (by linarith [ht.1,hw.2])
    (by linarith [ht.2,hw.1])).mp hx)

theorem circle_closed (a : ℝ) (p u v : E4) (s : ℝ) :
    circle a p u v s (2*π) = circle a p u v s 0 := by simp [circle,turn]

end ReviewV8

namespace ReviewV8

/-- Only the two measured numbers enter the inverse map. -/
def decode (length rate : ℝ) : ℝ := length / √(4*π^2 - rate^2)

/-- Statement including the geometric premises, the range and the multiplicity
of the parametrization. At endpoints the section degenerates, so they are excluded. -/
theorem paper_circle {a s : ℝ} {p u v : E4} (ha : 0 < a) (hp : p ∈ layer a)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : ⟪u,v⟫ = 0)
    (hpu : ⟪p,u⟫ = 0) (hpv : ⟪p,v⟫ = 0) (hs : s ∈ Ioo 0 (π*a)) :
    circle a p u v s '' Ico 0 (2*π) = sectionPoints a p u v s ∧
    InjOn (circle a p u v s) (Ico 0 (2*π)) ∧
    circle a p u v s (2*π) = circle a p u v s 0 ∧
    decode (circumference a p u v s) (deriv (circumference a p u v) s) = a :=
  ⟨circle_exact ha hp hu hv h hpu hpv hs, circle_once ha p hu hv h hs,
   circle_closed _ _ _ _ _, radius_recovery ha p hu hv h hs⟩

end ReviewV8
end
open Lean

/-! Recompute transitive dependencies of the new proof and guard against
accidental reuse of the original cap-radius argument. -/
set_option maxHeartbeats 0 in
run_elab do
  let env ← getEnv
  let (_,d) := ((Lean.CollectAxioms.collect ``ReviewV8.cutoff).run env).run {}
  for n in [``Concentric4D.radius, ``Concentric4D.radius_piecewise,
      ``Concentric4D.radius_maximum, ``Concentric4D.projected_normals_eq_disk,
      ``Concentric4D.normal_projection_ball, ``Concentric4D.full_coverage_iff,
      ``Concentric4D.intrinsic_full_coverage_iff, ``Concentric4D.sin_bound,
      ``Concentric4D.disk, ``Concentric4D.sphere_image] do
    if d.visited.contains n then throwError "Forbidden reference: {n}"
  unless d.visited.contains ``Concentric4D.path_lower &&
      d.visited.contains ``Concentric4D.path_attained do
    throwError "Missing path-length justification"
  logInfo "PASS cutoff excludes all ten specified declarations, uses both path bounds"

/-! Trace direct references from declaration types and bodies, including private
proofs. Collect the union of their transitive axioms with a shared visited set. -/
set_option maxHeartbeats 0 in
run_elab do
  let env ← getEnv
  let mut names : Array Name := #[]
  let localName := fun (n : Name) =>
    let s := (privateToUserName? n).getD n
    (`Concentric4D).isPrefixOf s || (`ReviewV8).isPrefixOf s
  for (n, ci) in env.constants do
    unless localName n do continue
    if ci.isTheorem then names := names.push n
    let ty := ci.type.getUsedConstants.filter localName
    let vs := (ci.value? (allowOpaque := true)).map (fun v => v.getUsedConstants.filter localName) |>.getD #[]
    let kind := if ci.isTheorem then "proof" else "other"
    logInfo m!"EDGE|{n}|{kind}|{String.intercalate "," (ty.toList.map toString)}|{String.intercalate "," (vs.toList.map toString)}"
  let (_,state) := ((names.forM Lean.CollectAxioms.collect).run env).run {}
  logInfo m!"ROOTS|{names.size}"
  logInfo m!"AXIOMS|{state.axioms.toList}"
  for n in state.axioms do
    unless [`propext,`Classical.choice,`Quot.sound].contains n do
      throwError "Unexpected axiom: {n}"
