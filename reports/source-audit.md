# Preserved source audit

The following is a read-only design audit made from the original input PDF. Its `SOURCE_ONLY / PROPOSED MAP` label is historical and describes that audit's inspected snapshot only; the retained material here does not establish the audit's exact date. It is not a status statement about the present repository. Later source/build evidence and its limits are recorded in `build-report.md`; the mathematical scope audit is in `formalization-audit.md`.

---

# 《Hilbert’s tenth problem in two variables: Number fields and finitely generated subrings》Lean 形式化地图

> **历史审计：`SOURCE_ONLY / PROPOSED MAP`。** 本文件给出依据原始 PDF 整理的 Lean 形式化设计；它本身不是 Lean 源码或编译凭证。留存材料没有确定该审计的准确日期。下文关于“此轮”的操作记录只适用于这次历史审计，不描述后来在仓库中出现的 Lean 文件及构建记录。

## 1. 审计对象与证据边界

- 论文 PDF：[`Hilbert-Tenth-Number-Fields.pdf`](/Users/joshua/Downloads/Hilbert-Tenth-Number-Fields.pdf)，18 页；SHA-256：`eeae25f8e3c33c3b3ccfe61a5ee8cbd4291a74c9e37516b50a597fabbdcdae73`。
- Nero 框架：`nero-17/neroli-scientific-writing`，审阅快照 commit `30754386c9c58ad5e8f6fe9639bd3e38df348c15`。本图采用其 `references/lean-formalisation.md` 的声明纪律：只报告已核查覆盖、版本、构建、外部数学输入和代码对应关系；声明必须与代码证据相符。
- 论文第 1.2 节特别说明：论文自身的算法归约没有被所引 Lean 记录验证；[15]、[16] 涉及第 5 节所引外部算术结果。该说明不能转写成“本文已 Lean 形式化”。
- 在这次只读审计所检查的工作区快照中，未发现论文专用 Lean 工程文件；审计记录称当时 `.1`、`.3` 环境中的 `lean` / `lake` 不在 PATH，且该轮没有在服务器创建或修改文件。该观察只适用于那份快照，不应用来描述当前仓库：当前仓库已含 `lean/lean-toolchain`、`lean/lakefile.toml` 与 Lean 源文件，相关留存构建材料的边界见 `build-report.md`。
- 交接审查记录称已启动 20 个并发只读审查线程，覆盖局部测试、曲线拆分、Selmer、秩、高度、属零/一、子环、零因子和外部依赖。这里把它们作为交叉审查输入，不把线程数当作证明正确性的证据。

**证据标签**：`P` = 论文正文直接陈述；`M` = 对数学结构的形式化建模建议；`E` = 依赖外部定理或尚未核实的库覆盖；`B` = 算法/计算性义务，不能仅靠非构造存在命题替代。

## 2. 形式化总原则

### 2.1 先固定有效输入与统一量词

论文把数域作为输入：不可约多项式给出 `K = ℚ(α)`，元素以幂基编码；有限生成子环由同一数域中的有限环生成元编码。Lean 中可用抽象数学对象表达定理，但算法结论还要附带有效代码及其正确性。因此应同时保留：

1. 语义层：数域、曲线、局部条件和解集；
2. 编码层：有限字符串/自然数上的有效数域、方程和任务代码；
3. 算法层：可执行程序、Oracle 调用、输出关系、正确性与停机证明。

尤其论文的“uniformly”要求单个程序对所有合法数域编码和输入工作。`∀ K, ∃ programFor K` 不等价于所需结论。

### 2.2 分类是带证书的和类型，不是裸判定

建议语义接口表达“有限全列表”或“无限且给出有限参数描述并产出一个解”。一种示意设计为：

```lean
-- 示意接口：非现成代码，名称/API/实例均待实际 Lean 环境核对。
inductive ClassificationOutput (Solution : Type) where
  | finite (points : Finset Solution)
      (complete : ∀ x, x ∈ points ↔ IsSolution x)
  | infinite (description : ParameterDescription Solution)
      (sound : DescriptionSound description)
      (complete : DescriptionComplete description)
      (witness : Solution)
      (witness_mem : IsSolution witness)
```

论文允许参数描述不唯一；形式化不得要求参数化是单射或一一对应。若算法编码与数学解对象之间的反解码另需证明，应把它作为显式正确性义务。

### 2.3 Oracle reduction 与高度上界

建议将任务定义为输入谓词、正确输出关系和机器/程序语义，再定义 Oracle Turing reduction（例如基于部分递归函数、图灵机或项目选定的 computability 框架）。定理 4.3 要证明的是各任务之间的双向统一归约。高度 Oracle 的输出是**任一有效上界**；归约程序必须对任何满足上界规格的返回值都正确，不能暗中依赖最小高度界。

## 3. 主要对象及候选 Lean 接口

以下 declaration 名仅供设计和文档映射，不代表已存在于 Mathlib，也不代表已经编译。

### 3.1 数域与多项式系统

```lean
structure NumberFieldCode where
  minPoly : EncodedPolynomial ℚ
  irreducible : IsIrreducible minPoly
  elementCode : FiniteEncoding
  decode : elementCode → NumberFieldOf minPoly
  -- 还须给出可计算的加、乘、相等、求逆及编码/解码合同

structure PolynomialSystemCode (K : NumberFieldCode) (n : ℕ) where
  equations : FiniteList (MvPolynomial (Fin n) K)
  openConditions : FiniteList EffectiveNonvanishingCondition
```

`D₂(K)` 是二变量单方程存在任务；`D₂⁺(K)` 的合法输入还要编码光滑、几何整性和正几何亏格。系统的共同零点而非逐条单方程，是第 5、7 节高维推广所用对象。编码必须让“零多项式系统”“非零常数方程”和一般维数至多一的 locus 可有效识别。

### 3.2 曲线分解与例外集

```lean
structure CurvePiece (K : Type*) where
  C : SmoothProjectiveCurve K
  B : FiniteClosedSubset C
  genus : ℕ
  genus_eq : genus = GeometricGenus C
  target : LocallyClosedSubscheme K
  image : LocallyClosedSubscheme K
  iso : C \\ B ≃ₖ image

structure CurveDecomposition (X : LocallyClosedSet K) where
  exceptional : Finset (KPoint X)
  pieces : FiniteList (CurvePiece K)
  disjoint_cover : ExactDisjointCover X exceptional pieces
```

关键不是只给抽象归一化，而是输出有限例外 `K` 点、有限条曲线、有限闭删除集和到输入 locus 局部闭部分的显式同构；并证明剩余 `K` 点恰好分解为互不相交的像。`B` 允许非 `K`-有理闭点。几何分支及 Galois 共轭处理不能被简单写成“枚举所有 K-不可约分支”。

### 3.3 局部测试

论文 Definition 2.2 的局部测试在有限 place `v` 指定 `K`-态射 `C → ℙᵃ`、深度 `m ≥ 1`、`𝒪ᵥ/𝔭ᵥ^m` 中允许的射影剩余类；需先将坐标缩放为 primitive integral tuple，再按公共单位缩放取商。有限多个位置上可作任意有限 Boolean 组合。

```lean
structure LocalAtom (K : Type*) where
  place : FinitePlace K
  targetDim : ℕ
  map : K_Morphism C (ProjectiveSpace K targetDim)
  depth : ℕ
  depth_pos : 1 ≤ depth
  allowed : Finset (ProjectiveResidueClass place targetDim depth)

structure LocalTest (C : Type*) where
  atoms : FiniteList (LocalAtom C)
  formula : FiniteBooleanFormula atoms
```

需定义并验证 `ProjectiveResidueClass` 的 primitive tuple 与单位等价关系。把它换成任意布尔谓词会丢掉可计算的有限剩余结构，也不能直接支持 Lemma 2.3 的精度算法。

### 3.4 有效任务与外部算术输入

```lean
structure TaskSpec where
  Input : Type
  Output : Input → Type
  validInput : Input → Prop
  correctOutput : (i : Input) → Output i → Prop

structure UniformOracleReduction (A B : TaskSpec) where
  machine : OracleProgram B A
  correctness : ∀ valid input, CorrectRun machine input
  termination : ∀ valid input, Terminates machine input

structure HeightAssumption where
  program : UniformProgram
  valid_bound : ∀ valid genusGeTwoPlaneCurve input,
    OutputIsIntegerCoordinateHeightUpperBound program input

structure ShaFinitenessAssumption where
  all_elliptic_curves : ∀ (K : NumberField) (E : EllipticCurve K),
    ∃ p : ℕ, Nat.Prime p ∧ IsFinite (TateShafarevich E)[p ^ ∞]
```

`HeightAssumption` 对应论文 `(H)`；`ShaFinitenessAssumption` 对应 `(S)`。`(S)` 的素数不可假定为输入且不需要给出群大小。其用于说明交错枚举最终找到足够的 Selmer 上界和点陪集代表元，不能从有限搜索前缀推断。

## 4. 逐项定理—Lean 声明映射

| 论文位置 | 建议声明/结构 | 主要依赖 | 形式化硬边界 |
|---|---|---|---|
| Definition 1.1（第 2 页）`D₂`、`D₂⁺`、`Rank`、`Height` 与分类任务 | `TaskSpec`；`D2Task`、`D2PlusTask`、`RankTask`、`HeightTask`、`ClassificationTask` | 有效数域/椭圆曲线/仿射曲线编码；绝对高度语义；程序语义 | 必须准确编码输入合法性、统一量词、Oracle 输出正确性；分类输出需有限完备列表或完整无限参数描述。 |
| 第 2 节有效预备：数域、零维集、映射搜索（第 3–4 页） | `NumberFieldCode`；`FinitePointSetSolver`；`EffectiveMorphismSearch` | 数域精确算术、理想/单位群、Gröbner 消元、有限扩张、有效编码 | 搜索“存在的有限描述”并不自动保证可检查合同；必须证明有效性、枚举公平性和搜索终止。 |
| Lemma 2.1（第 4 页）局部闭集维数至多一的曲线分解 | `curveDecompositionAlgorithm` 与 `CurveDecomposition` 正确/停机定理 | 归约分解、正规化、光滑完备化、几何分支、Galois 下降、亏格可计算性 | `∃ decomposition` 不足；论文声称“compute”。同构、覆盖、互不相交和有限例外点都须可核验。 |
| Definition 2.2（第 5 页）有限局部测试 | `LocalAtom`、`LocalTest`、primitive projective residue quotient | 完备化 `Kᵥ`、赋值、valuation ring、射影坐标、有限商环 | 深度 `m`、公共单位商、布尔组合必须进入数据；保留原始 affine 异常点测试。 |
| Lemma 2.3（第 5 页）clopen、局部空性半判定、`ℙ¹` 有效深度 | `IsClopenTest`；`SemidecidesLocalEmptiness`；`ComputesStableDepth` | 紧性、有限 chart、赋值精度、局部方程/满秩 Jacobian 与 Hensel lifting | 拓扑 clopen 证明不蕴含半判定程序；三条结论应分开声明并分别给出有效合同。 |
| Lemma 3.1（第 6 页）删去 `h₀(X)=0` 的纤维 | `deleteFibresIso` | Bézout 恒等式、代换 `G*(X,Z)=G(X,c+h₀(X)Z)`、scheme 级同构 | 需构造逆映射且证明 `h₀` 在新曲线上可逆；保留几何整性、光滑性、属。算法每次改变 `h₀` 后须重新选 `c`。 |
| Proposition 3.3（第 6 页）`Height ≤T D₂⁺` 与正属曲线有理点判定 | `heightOracleReducesToD2Plus` | Lemma 3.1、Lemma 2.1/有效映射、Faltings 有限性、枚举 | Oracle 归约是自适应的；高属枚举需要有限性保证停机。项目需追踪 Faltings 输入，不能用“最终会停”作为无证步骤。 |
| Proposition 3.4（第 7 页）`Rank ≤T D₂⁺` | `rankReducesToD2Plus` | 有限可计算 `Sel₂`、局部条件与 torsor、Kummer exact sequence、Prop. 3.3 | 计数须保留每个 Selmer 类原始标签，即使对应曲线同构；公式为成功类数 `= 2ʳ·#E(K)[2]`。查询可在回答前有限准备。 |
| Lemma 4.1（第 7 页）给秩后计算 `E(K)` 有限生成元 | `generatorsFromRank` | `#(E(K)/nE(K))=nʳ#E(K)[n]`、有限陪集代表、Mordell–Weil、Northcott、高度下降 | 不能把有限生成性本身当作输出算法；应完成商陪集覆盖、显式严格高度下降和有限高度搜索。 |
| Proposition 4.2（第 8–9 页）属一曲线在删点与局部测试下分类 | `genusOneClassification` | `Jac C`、torsor/Abel 映射、有限纤维、秩 oracle、Lemma 4.1、Lemma 2.3 | 先测试 projective `C(K)`，再删除 `B`/加局部测试。只有得到 `P₀ : C(K)` 后才能将 `C` 识别为 `E` 并做基于点的群参数化。 |
| Theorem 4.3（第 9 页）统一 Turing 等价及局部测试版 | `UniformOracleReduction` 双向关系与 `TuringEquivalent` | Prop. 3.3、3.4、4.2；Lemma 2.1/2.3；属零圆锥判定、弱逼近；Height | 不能压成 `A ↔ B`。属零支路需保留圆锥可解性、局部箱及弱逼近；属≥2 的点列举靠有效高度界。此等价不依赖 `(H)`、`(S)`，但依赖其证明所用的经典数学定理。 |
| Proposition 5.1（第 11 页）相邻 Selmer 阶给秩上界及 `(S)` 下算法 | `selmerDifferenceUpperBound`；`rankAlgorithmUnderS` | Kummer exact sequence；公式 (9)；Mordell–Weil；`(S)` | `uₚ,ⱼ=sₚ,ⱼ₊₁−sₚ,ⱼ ≥ rank`，在 `(S)` 所给素数上最终取等。停机条件应精确保留为 `M ≥ 2^{uₚ,ⱼ}·#E(K)[2]`；暂时平台期不是证书。 |
| Theorem 5.3（第 11 页）`(H)+(S)` 下数域二变量有限系统分类 | `classifySystemsUnderHS` | Theorem 4.3；`HeightAssumption`；Prop. 5.1 / `ShaFinitenessAssumption` | 系统常数/恒零分支须明示；一般高维结论仅对几何维数至多一。条件必须作为明确假设或明确外部 axiom，不能隐藏在 theorem 名称中。 |
| Lemma 6.1（第 12 页）收集极点成一个函数并转化为整数值与局部条件 | `collectPoles` | 函数域、除子/极点阶、有限映射、整性、有效单位/分母 | 在扩域后保留扩大的有限 places 和分歧指数调整后的测试深度；无限参数族不能丢弃原局部测试。 |
| Proposition 6.2（第 12–13 页）属一整值分类 | `genusOneIntegralClassification` | Lemma 6.1、椭圆曲线/Weierstrass 参数、有限平方类、有效 `S`-unit 方程 | 依赖 Győry–Yu 有效 `S`-unit 方程结果（文献 [5] §2、Theorem A）及各变换可逆性、筛选正确性。属一 torsor 上不可默认已有有理基点。 |
| Proposition 6.4（第 13–14 页）属零整值分类 | `genusZeroIntegralClassification` | 圆锥可解、`ℙ¹` 参数、Lemma 2.3、`S`-unit 方程、CRT、Presburger | 极点数分支分别验证；双极点非分裂且无 `K` 点时先运行圆锥可解性判定并返回空，不能直接使用 `K` 参数。局部剩余测试必须保留。 |
| Lemma 7.1（第 15 页）有限生成子环成员判据 | `fgSubringMembershipCriterion` | 数域理想算术、有限商环、生成元闭包、全格指数 | 需保留 `c·𝒪_{K,S} ⊆ A ⊆ 𝒪_{K,S}` 及有限子环 `R` 的联合剩余类条件；`A` 不能替换为整闭包。 |
| Theorem 7.2（第 15–16 页）`(H)` 下有限生成子环二变量系统分类 | `classifySystemsOverFGSubringUnderH` | Lemma 2.1、6.1、6.2、6.4、7.1；`HeightAssumption` | 每条曲线至少一个原坐标非恒定；逐 piece 加入精确子环成员条件，再处理异常点并合并。`(H)` 不能从结论中删去。 |
| Corollary 7.4（第 16 页）混合子环值与局部条件 | `mixedSubringLocalClassification` | Lemma 7.1、6.1；Theorem 4.3；条件分支 | 多个子环的有限剩余类需要联合枚举，允许跨位置的相关性；按非恒定函数和属数条件区分 `(H)`、`(S)` 是否需要。 |
| Corollary 7.5（第 16–17 页）有限生成约化零因子环 | `reducedFiniteAlgebraClassification` | 有限约化 `ℚ`-代数分解成数域、幂等元、CRT、Lemma 7.1、Theorem 7.2 | 投影解需按原环中的联合剩余类重新耦合；投影分别可解不代表原环有解。需显式保持坐标 idempotent 和 lifting 条件。 |

## 5. 依赖图

```mermaid
flowchart TD
  ENC[有效数域/系统编码与程序语义]
  ARITH[精确数域算术、理想、单位、有限商环]
  GEO[曲线分解、正规化、同构、亏格]
  LOCAL[局部赋值、射影剩余测试、有效深度]
  ENC --> D11[Definition 1.1：任务规格]
  ARITH --> ENC
  ARITH --> L21[Lemma 2.1]
  GEO --> L21
  LOCAL --> L23[Lemma 2.3]
  GEO --> L31[Lemma 3.1]
  L21 --> P33[Proposition 3.3]
  L23 --> P33
  L31 --> P33
  FALT[Faltings 有限性] --> P33
  SEL[Selmer 计算、Kummer exact sequence、torsors] --> P34[Proposition 3.4]
  P33 --> P34
  MW[Mordell-Weil 陪集计数与高度下降] --> L41[Lemma 4.1]
  L23 --> P42[Proposition 4.2]
  L41 --> P42
  P33 --> T43[Theorem 4.3：统一 Turing 等价]
  P34 --> T43
  P42 --> T43
  CONIC[属零圆锥、弱逼近] --> T43
  HEIGHT[显式平面高度界 (H)] --> T53[Theorem 5.3]
  SHA[Tate–Shafarevich 条件 (S)] --> P51[Proposition 5.1]
  P51 --> T53
  T43 --> T53
  L61[Lemma 6.1：极点/整性] --> P62[Proposition 6.2]
  SY[Győry–Yu 有效 S-unit 结果] --> P62
  L61 --> P64[Proposition 6.4]
  LOCAL --> P64
  UNIT[单位群、CRT、Presburger] --> P64
  L71[Lemma 7.1：子环成员] --> T72[Theorem 7.2]
  P62 --> T72
  P64 --> T72
  HEIGHT --> T72
  L71 --> C74[Corollary 7.4]
  T43 --> C74
  T72 --> C75[Corollary 7.5]
```

箭头表示审计建议中的“证明/实现依赖”，不是说每条边已在 Lean 中实现。`FALT` 单独列出，因为 Proposition 3.3 的 oracle-to-height 构造用 Faltings 有限性保证反复删纤维过程最终结束。

## 6. 硬边界与需要单独追踪的外部输入

### 6.1 证明理论边界

1. **计算性不能从经典存在定理自动得到。** “存在有效同构/分解/界”要加强为有限编码、可核验性、搜索策略与停机证明。经典 `Classical.choice` 不能替代实际程序。
2. **统一算法必须在编码层陈述。** 变动的数域、曲线和子环都需有规范有效输入及精确算术；只对抽象固定 `K` 逐个定义程序不够。
3. **oracle 归约需分清正确性、运行和停机。** 查询可自适应或可预计算应忠实于正文；输出相同数学性质不意味着归约成立。
4. **“无限”输出信息更强。** 必须给出无限性证书、一个实际解和完备的有限参数描述；不能只证明解集不是有限集。
5. **几何与算术对象间的接口是高风险区域。** scheme 同构、几何整性、有限闭集、Galois 下降、属及局部条件，在 K-有理点层面看似等价不代表 scheme 层面足够。
6. **有效局部测试与拓扑结论分层。** clopen 是拓扑命题；空性半判定、稳定深度、全局剩余箱算法是额外计算性结论。
7. **定理依赖不能被 axiom 审计完全代替。** 论文可将 `(H)`、`(S)` 作为显式假设；它们未必会显示成底层 axiom。需同时审阅定理的显式 hypotheses 和 `#print axioms`。

### 6.2 论文明确或直接引用的外部输入

| 输入 | 论文引用/位置 | 论文中的作用 | Lean 处理建议 |
|---|---|---|---|
| Faltings 曲线点有限性 | 文献 [3]；Proposition 3.3 | 使逐纤维删除、反复调用 `D₂⁺` 的构造最终终止，从 `D₂⁺` 得到高属点高界任务 | 作为精确陈述的外部 theorem/hypothesis，明确标出 Prop. 3.3 和依赖它的等价方向；除非项目确有 Lean 证明，不报告为已形式化。 |
| 显式平面高度界 | 文献 [1]，指向 `Arithmetic.PlaneModel.HasLargeHeight`、`ExplicitBounds.CurveHeights.mordell_height_max_le`；第 5.1 节公式 (8) | 提供高属平面曲线上有理点坐标高度的显式上界，即 `(H)` 的具体来源 | 审查对应 Lean 仓库 revision、声明精确 statement、number-field/几何假设及 `#print axioms`；论文称 [15] 有该外部结果的验证记录，但不代表本文算法已验证。 |
| `p`-primary Tate–Shafarevich 有限性 | 文献 [9]；第 5.2 节 `(S)`；`ShaAV.lean` commit `25d68c071b48`，记录 [16] | 使 Selmer 一阶差分在某个未知素数处最终等于秩，从而交错搜索停机 | 作为显式 `ShaFinitenessAssumption`，或导入并审计准确外部 Lean declaration；不得把“存在某素数”悄悄改成给定素数。 |
| Győry–Yu 有效 `S`-unit 方程定理 | 文献 [5] §2，Theorem A；Proposition 6.2/6.4 | 产生有限单位方程解列表 | 需逐条形式化前提、解编码、有效界和退化解分支；若依赖外部结果，明确列出声明/假设与适用命题。 |
| Hasse–Minkowski、弱逼近、Mordell–Weil、局部 Hensel 结论等 | 第 2、4、6 节及经典引用 | 属零圆锥可解、局部解、陪集计数、高度论证 | 逐项核对目标 mathlib revision 是否已有完全匹配的定理；本审计没有假定这些内容都已库化。 |

“外部输入”表区分论文依赖和 Lean 实现状态。这里没有结论称 Mathlib 缺少某项定理；精确覆盖需在选定 toolchain/mathlib 后逐 declaration 核实。

### 6.3 结论范围边界

- 第 5.3、7.2 节允许任意变量数，但共同零点在代数闭包上的维数须至多一；不能泛化成任意高维系统的可判定性。
- Theorem 4.3 的等价是相对 Oracle 的 Turing 等价，不表示这些任务无条件可判定，也不表示它们在普通逻辑意义下同值。
- `(H)` 与 `(S)` 分开：数域上的一般有限系统结论用二者；有限生成子环定理 7.2 只用 `(H)`；属一/属零整值分支在论文给定条件下有更强无条件程序，但其外部有效单位结果仍须处理。
- 子环成员关系不是整性条件的同义词。例 `ℤ[2i]` 和第 7.6 节奇偶性例子分别显示有限剩余类和分量间耦合会改变解集。
- 论文的 AI disclosure、AI 作者表述、作者单位及致谢不属于数学形式化对象；本轮只读审计不评价或改写这些内容。

## 7. 建议的分阶段实现顺序

1. **冻结语义与编码。** 先定义 `NumberFieldCode`、多项式系统、曲线输入、Oracle 任务及 `ClassificationOutput`；用小型 round-trip/正确性命题锁定统一量词。
2. **建立低层有效基础。** 选择并锁定 Lean/mathlib；核实数域、有限场/局部环、赋值、有限编码、有限商、整数高度等 API。写清楚哪些是现有库定理，哪些是自建定义。
3. **做可局部验证的几何构件。** 优先完成 Lemma 3.1 的显式纤维删除同构和 Lemma 7.1 的子环有限余类判据；然后处理局部测试 primitive reduction、Lemma 2.3 的三项分离义务。
4. **完成曲线分解与接口。** 对 Lemma 2.1 明确算法状态机和终止证明；依次加入例外点、几何分支、Galois 下降、属计算与显式 piece isomorphism。
5. **实现算术算法核心。** 按顺序处理 Selmer/torsor、Prop. 3.4、秩后的高度下降（Lemma 4.1）、属一分类（Prop. 4.2）；逐项证明有限枚举确实闭合。
6. **建模算法假设和主结论。** 将 `(H)`、`(S)`、Faltings 输入、有效 `S`-unit 输入作为精确假设或已审定外部声明；先定理 4.3，再推导 5.1、5.3、6.2、6.4、7.2 及推论。
7. **按 Nero 出正式覆盖说明。** 只有在实现后，才填写 Lean 版本、mathlib revision、逐节覆盖、真实 build 状态、axiom 结果、外部输入声明方式和对应 Git commit/release。逐目标用依赖审计核验，不从源码 grep 或单次构建推断“无未完成证明”。

## 8. 历史审计状态

**该轮的状态标签：`SOURCE_ONLY / PROPOSED MAP`.** 这段结论只适用于本文件所记审计检查的 PDF 与工作区快照：该轮整理了论文对象、主要结果、建议声明边界、预期依赖和外部输入，但没有在那一轮检查中建立或构建 Lean 工程，也没有运行 axiom 审计。留存材料未能确定该审计的准确日期；该结论也不能覆盖后来出现的 Lean 工程或日志。当前可核对到的工具链、哈希、日志内容及尚不能由这些材料证明的事项，见 `build-report.md`；本文级形式化边界见 `formalization-audit.md`。
