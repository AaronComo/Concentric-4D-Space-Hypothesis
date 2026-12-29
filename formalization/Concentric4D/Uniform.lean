import Concentric4D.Smooth
open Real Set Filter Topology
noncomputable section
namespace Concentric4D

private theorem ratio_small {ε : ℝ} (hε : 0 < ε) (C D : ℝ) :
    ∀ᶠ R : ℝ in atTop, C/(R-D) < ε := by
  filter_upwards [eventually_gt_atTop D, eventually_gt_atTop (C/ε+D)] with R hR he
  rw [div_lt_iff₀ (by linarith : 0 < R-D), mul_comm]
  exact (div_lt_iff₀ hε).mp (by linarith)

theorem height_uniform (L D : ℝ) :
    TendstoUniformlyOn height Prod.snd atTop (window L D) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [ratio_small hε (L^2) D, eventually_gt_atTop (D+L)] with R he hR
  intro z hz
  obtain ⟨hn,hb⟩ := height_bound hz hR
  rw [Real.dist_eq, abs_of_nonneg hn]
  exact hb.trans_lt he

theorem normal_uniform (L D : ℝ) :
    TendstoUniformlyOn chartNormal (fun _ => (0,1)) atTop (window L D) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [ratio_small hε L D, eventually_gt_atTop (D+L)] with R he hR
  intro z hz
  rw [dist_comm, dist_eq_norm]
  exact (normal_bound hz hR).trans_lt he

theorem derivatives_uniform {L D : ℝ} (hL : 0 < L) (hD : 0 < D) (k : ℕ) :
    TendstoUniformlyOn
      (fun R => iteratedFDeriv ℝ k (fun w => height R w - w.2))
      (fun _ => 0) atTop (window L D) := by
  obtain ⟨C,_,hb⟩ := parallel_limit_Ck hL hD k
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [ratio_small hε C 0, eventually_ge_atTop (D+L+1)] with R he hR
  intro z hz
  rw [dist_zero_left]
  rw [sub_zero] at he
  exact (hb R hR z hz).trans_lt he

end Concentric4D
