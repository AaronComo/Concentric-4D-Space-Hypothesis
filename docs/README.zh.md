# 同心四维空间假说

[English](../README.md) · **简体中文**　|　[中文论文（PDF）](../papers/The-Concentric-Four-Dimensional-Space-Hypothesis-zh.pdf) · [English paper (PDF)](../papers/The-Concentric-Four-Dimensional-Space-Hypothesis-en.pdf)

[Weifeng Liu](mailto:weifeng.liu@vistazenith.com) · Vista Zenith

想象四维空间时，我们常在熟悉的 X、Y、Z 三条坐标轴之外，再添一条与它们都垂直的 W 轴。我们能在纸上画出这条轴，却无法在房间里伸手指出它的方向。

**如果走得足够远，那个在这里怎么也指不出的方向，会不会恰好就在眼前？**

设想四维空间中有一族同心的三维球面，我们的世界就在其中一层。本文先从四维空间看三维世界，再回到三维世界观察第四个方向。

## 论文研究的三个问题

1. **三维世界如何嵌在四维空间中？** 两个人从不同地点垂直离开同一球层，他们会朝同一个方向走吗？
2. **同心球层为什么在局部看起来彼此平行？** 如果始终留在自己这一层，能否通过测量圆的周长推算出球层半径？
3. **从三维世界看，四维空间呈现出什么形状？** 把各地的单位外法向量投影到观察者的三维切空间，所得图形会怎样随观测范围扩大而变化？

## Lean 4 形式化

论文的核心几何结论已使用 Lean 4 与 Mathlib 完成形式化验证，涵盖层内最短距离、同心球层的局部光滑平行极限、由测地圆周长及其变化率反演球层半径，以及法向量的投影球。证明还验证了当观测距离达到大圆周长的四分之一时，各地法向量的投影首次覆盖原地全部四维单位视线的投影。

[Lean 工程](../formalization/README.zh.md) · [主要定理](../formalization/MainResults.lean) · [逐式索引](../formalization/TheoremIndex.md) · [复核报告](../formalization/Review.zh.md)
