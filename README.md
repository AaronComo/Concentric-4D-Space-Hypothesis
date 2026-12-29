# The Concentric Four-Dimensional Space Hypothesis

**English** · [简体中文](docs/README.zh.md)　|　[English paper (PDF)](papers/The-Concentric-Four-Dimensional-Space-Hypothesis-en.pdf) · [中文论文（PDF）](papers/The-Concentric-Four-Dimensional-Space-Hypothesis-zh.pdf)

[Weifeng Liu](mailto:weifeng.liu@vistazenith.com) · Vista Zenith

To picture four-dimensional space, we often start with the familiar X, Y and Z axes and add a fourth axis, W, perpendicular to all three. We can draw it on paper, yet standing in a room, we can't point along it.

**If we travelled far enough, could the direction we can't point to here lie straight ahead of us?**

Imagine a family of concentric three-spheres in four-dimensional space, with our world on one of them. The paper first looks at our world from four dimensions, then returns to the perspective of someone inside it.

## Research Questions

1. **How does a three-dimensional world sit in four-dimensional space?** If two people leave the world at different points, each moving perpendicularly outward, will they travel in the same direction?
2. **Why do concentric layers appear parallel up close?** Can we determine the radius of our layer by measuring the circumferences of circles without ever leaving it?
3. **What shape does four-dimensional space take from our perspective?** If we project the outward unit normals at nearby points onto our three-dimensional tangent space, what shape do their tips trace as we extend our range of observation?

## Lean 4 formalization

The paper’s core geometric results have been formalized in Lean 4 and checked with Mathlib. The proofs cover intrinsic distance, the smooth local limit of concentric layers, radius recovery from circumference measurements, and the projected ball of unit normals. They also establish that the projections first cover all projected unit sightlines at one quarter of a great circle.

[Lean project](formalization/) · [Main theorems](formalization/MainResults.lean) · [Independent checks](formalization/ReviewV8.lean) · [Review in Chinese](formalization/Review.zh.md)
