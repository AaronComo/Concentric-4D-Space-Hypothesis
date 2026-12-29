import Concentric4D

/-!
Open in Lean to inspect the exact statements, all hypotheses and dependencies.
Command line: lake env lean MainResults.lean
-/
open Concentric4D

#check intrinsic_formula
#check path_lower
#check path_attained
#check circumference_eq
#check radius_recovery
#check radius_unique
#check circumference_remainder
#check parallel_limit_Ck
#check derivatives_uniform
#check normal_uniform
#check projection_from_measurement
#check normal_projection_ball
#check radius_maximum
#check observers_congruent
#check intrinsic_full_coverage_iff
#check chord_projection
#check normal_limit
#check displacement_limit

#print axioms Concentric4D.intrinsic_formula
#print axioms Concentric4D.radius_recovery
#print axioms Concentric4D.parallel_limit_Ck
#print axioms Concentric4D.normal_projection_ball
#print axioms Concentric4D.intrinsic_full_coverage_iff
