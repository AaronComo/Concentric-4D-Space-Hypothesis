# 同心四维空间假说 · Lean 4 形式化

[English](README.md) · [逐式索引](TheoremIndex.md) · [验证记录](logs/review.txt) · [复核报告](Review.zh.md)

对应 Weifeng Liu 的《同心四维空间假说——三维世界的几何与投影》中文 v8 稿。项目验证四维欧氏空间中同心球层的数学性质。球层模型和正交投影观测方式是研究前提。定理本身不提供现实宇宙符合模型的观测证据。

## 复现

在安装了 elan、Git 和 Python 3 的环境中，从解压后的根目录运行以下命令。首次运行需要联网下载 Lean 和 Mathlib。

```sh
cd formalization
lake exe cache get
lake --wfail build
lake env lean TraceV8.lean
lake env lean ReviewV8.lean
```

工具链与 Mathlib 均锁定在 v4.19.0。检查程序从 Lean 环境中读取工程定理，并核对其传递公理依赖。允许的基础依赖为 propext、Classical.choice、Quot.sound。根目录下的 GitHub Actions 工作流会执行相同检查。

## 先读哪几个文件

- [Distance.lean](Concentric4D/Distance.lean) 从分段路径长度出发，证明内在距离等于圆弧距离。对每个固定的单位法向量 n，在 0 < k < 1 时使用势函数 a arccos(k ⟨n, x/a⟩)。它沿曲线的增长不超过曲线速度。逐段积分后令 k 从左侧趋于 1，避免了在反余弦端点求导。大圆给出达到下界的路径。
- [Circumference.lean](Concentric4D/Circumference.lean) 把周长定义为参数曲线速度范数的积分，导数与半径反演来自这个积分。两个方向的正交单位条件足以计算曲线长度。若要把 s 解释为层内距离，另用 [Results.lean](Concentric4D/Results.lean) 的 circle_distance 验证切向条件和球层归属。
- [Coverage.lean](Concentric4D/Coverage.lean) 首先给出圆弧距离下的严格集合等式。[Distance.lean](Concentric4D/Distance.lean) 将其转化为最短路径距离下的定理。若投影长度为零或两点互为对跖点，证明会单独处理退化情形。
- [Smooth.lean](Concentric4D/Smooth.lean) 用 t = 1/R 消除表面奇点。在 R ≥ D+L+1 的窗口内，对每个固定自然数 k，证明高度差关于 (x,b) 的 k 阶 Fréchet 导数范数统一不超过 C/R。常数可以依赖 k、L、D。[Uniform.lean](Concentric4D/Uniform.lean) 将估计转换为一致收敛。
- [Asymptotics.lean](Concentric4D/Asymptotics.lean) 证明在 0 ≤ s ≤ a 时，周长三次近似的绝对误差不超过 (5π/48) s⁵/a⁴。常数未做最优化。

## 读定理时的约定

- E4 和 E3 是实欧氏空间。`normal a p` 表示 p/a。`project n v` 第一个参数为单位法向量 n，所以论文的 Πₚv 写成 `project (normal a p) v`。
- `disk n r` 是环境空间内与 n 正交且长度不超过 r 的向量集合。对层上点 p，法向量 n=p/a，正交补恰为三维切空间。投影球心为零向量，画到实际位置时再平移到 p。
- `PathLength` 对每一段要求闭区间连续、开区间可微、速度范数可积，并允许有限次首尾拼接。该类含分段光滑曲线。最短曲线本身光滑。
- `intrinsicDist` 和反演表达式都是 Lean 中的全函数。使用相应物理含义时需保留正半径、层上点及测量范围等定理前提。式 (8) 的反演只在 0 < s < πa 上使用。

## 检查主定理

运行 `lake env lean MainResults.lean` 即可查看完整量词、假设与依赖。也可以在编辑器中逐条检查，例如下面的主定理。

```lean
import Concentric4D
open Concentric4D
#check intrinsic_formula
#check radius_recovery
#check parallel_limit_Ck
#check normal_projection_ball
#check intrinsic_full_coverage_iff
#print axioms Concentric4D.intrinsic_full_coverage_iff
```
