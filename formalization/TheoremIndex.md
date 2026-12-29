# 同心四维空间假说 · Lean 定理索引

按 2026 年 12 月 28 日中文 v8 稿编号。所有声明均位于 `Concentric4D` 命名空间。表中的模块名对应同名 Lean 源文件。定义用于指定模型和观测方式，只有 theorem 声明表示已证明的命题。

## 核心结果

| 论文位置 | Lean 声明 | 证明内容 |
|---|---|---|
| §2.2 式 (3) | `intrinsic_formula` | 层内曲线长度的下确界等于反余弦闭式 |
| §3.1 定理 1 | `parallel_limit_Ck`、`derivatives_uniform` | 任意固定阶的联合导数算子范数在整个窗口上满足一致估计并趋于零 |
| §3.2 式 (8) | `radius_recovery`、`radius_unique` | 由实际曲线长度及其导数恢复半径，同一观测对只能给出一个半径 |
| §4.3 定理 2 | `normal_projection_ball` | 以层内距离筛选的所有单位法向量投影恰为切空间闭球 |
| §4.3 推论 1 | `observers_congruent` | 存在线性等距同构把观察者及其整个投影集合对应起来 |
| §5 首次覆盖 | `intrinsic_full_coverage_iff` | 法向量投影集合等于单位视线投影集合，当且仅当 r ≥ πa/2 |

## 逐式对应

| 编号 | 模块 | 定义及主要证明 |
|---|---|---|
| (1) | Basic, Coordinates | `plane`、`layer` 为定义。`pack_mem` 证明与四坐标方程等价 |
| (2) | Basic, Calculus, Supplement | `normal`、`tangent` 为定义。`unit_normal`、`tangent_dim`、`tangent_iff_velocity`、`gauss_bijective` |
| (3) | GreatCircle, Calculus, Distance, Results | `great_formula`、`great_mem`、`great_initial`、`arc_deriv`、`spin_unit`、`great_arc`、`path_lower`、`path_attained`、`intrinsic_formula` |
| (4) | Basic, Supplement | `layer_partition`、`layer_disjoint`、`layer_separation`、`gap_attained` |
| (5) | Parallel, Coordinates | `height` 定义根号正支。`height_mem`、`height_eq`、`height_bound` |
| (6) | Parallel | `induced_metric` 对任意方向 v 求实际方向导数，`metric_bound` 控制度量修正 |
| (7) | Circumference, Results | `circle_great`、`circle_distance`、`circle_deriv`、`circumference_eq`、`circumference_lt` |
| (8) | Circumference, Results | `circumference_deriv`、`measurement_identity`、`radius_recovery`、`radius_unique` |
| (9) | Asymptotics | `sine_remainder`、`circumference_remainder` 给出具体常数 |
| (10) | Coordinates | `xyz_image` 与 `xyz_fiber` 证明闭球像及正负两个原像分支 |
| (11) | Basic, Coordinates | `project` 为定义。`project_perp`、`project_fixed`、`project_idem`、`project_pythagoras`、`project_equivariant` |
| (12) | GreatCircle, Circumference | `great_normal`、`normal_from_measurement` |
| (13) | GreatCircle, Results | `great_project`、`displacement`、`projection_from_measurement` |
| (14) | Coverage, Distance | `projected_normals_eq_disk` 先证圆弧版本，`intrinsic_observed`、`normal_projection_ball` 再证层内版本 |
| (15) | Coverage, Circumference | `radius_piecewise`、`radius_maximum` 证明分段式和归一化周长最大值，包含达到最大值的见证 |
| (16) | Coverage | `sphere_image`、`ball_image`，对任意非负长度成立 |
| (17) | Results, GreatCircle | `chord_length`、`chord_projection`、`great_project` |

## 其他结论及范围

- §2.4 的 `point_detour` 显式构造一条连续路径，使全部内点严格位于原层外。它允许起点与终点重合或互为对跖点。若壁仅在原层且端点不在壁上，路径即避开该壁。
- `rigid_detour` 假设给定从恒等变换开始、作用连续的正交运动，以及物体位于开半球。证明整段运动保持两两距离，且中途严格在原层外。可用目标位置和运动的存在性仍由应用者给出。
- §3.1 中 `height_uniform` 和 `normal_uniform` 直接使用 TendstoUniformlyOn。`chart_normal_eq` 把局部坐标与四维单位法向量联系起来。局部坐标对采用积范数，欧氏长度和投影始终使用 E4 或 E3 的欧氏范数。
- §3.2 的 `normal_derivative`、`gauss_expression` 验证高斯映射的环境导数和外在高斯表达式的数值。未建立 Levi-Civita 联络、内在曲率张量或一般高斯方程。
- 表 1 的 `displacement_image`、`normal_limit`、`displacement_limit` 给出位移像及固定非负 r 时的两个极限。单位视线半径由 `sphere_image` 直接取 1，与 a 无关。
- 本工程没有形式化论文中的所有叙述性讨论、插图和数值例子，例如两闭球粘合恢复球面的拓扑同胚。
