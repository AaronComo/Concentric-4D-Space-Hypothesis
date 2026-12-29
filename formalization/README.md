# Concentric four-dimensional space · Lean 4

[中文说明](README.zh.md) · [Equation index](TheoremIndex.md) · [Audit log](logs/review.txt) · [Review](Review.zh.md)

A companion to Weifeng Liu’s *Concentric Four-Dimensional Space Hypothesis*, Chinese version 8, dated 28 December 2026. The proofs concern concentric hyperspheres in Euclidean four-space under orthogonal observation. Physical applicability is an independent question.

## Reproduce

With elan, Git and Python 3 available, run these commands from the archive root.

```sh
cd formalization
lake exe cache get
lake --wfail build
lake env lean TraceV8.lean
lake env lean ReviewV8.lean
```

Lean and Mathlib are pinned to v4.19.0. The audit traverses all project theorems in Lean and fails on dependencies outside propext, Classical.choice and Quot.sound. The archive includes the source, lockfile, verification log and CI workflow. Toolchains and compiled dependencies must be fetched on the first run.

## Main declarations

Run `lake env lean MainResults.lean` to inspect the key theorem signatures. All declarations live in the Concentric4D namespace. Import Concentric4D to load the library.

| Declaration | Mathematical content |
|---|---|
| intrinsic_formula | The infimum of lengths of admissible paths equals the central angle times the radius. |
| parallel_limit_Ck | For each k the joint order-k differential of the height error is uniformly bounded by C/R on the window. |
| radius_recovery | The measured curve length and its derivative determine the radius at interior distances. |
| normal_projection_ball | The image of the intrinsic observation cap is exactly the closed tangent ball. |
| intrinsic_full_coverage_iff | That image equals all projected unit sightlines precisely for r ≥ πa/2. |

The length relation permits concatenation of continuous pieces that are differentiable on the interior and have integrable speed. A smooth great circle attains the lower bound. Regularizing the arccosine argument by a factor strictly between zero and one avoids differentiating at either endpoint.

The height error is rescaled using t = 1/R. Compactness gives uniform bounds for every fixed differential order in the joint spatial and layer-offset coordinates. The constant may depend on that order and on the window.

The supplemental Gauss expression is verified algebraically using the derivative of the normal. A general Gauss equation relating this expression to an intrinsic curvature tensor is outside the project. The rigid-body detour assumes a continuous orthogonal motion to the desired position.
