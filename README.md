# Mixed Hodge Structures Lean

按 Peters 与 Steenbrink《Mixed Hodge Structures》的章节和条目编号查找 Lean 4 源码、声明与证明依赖。可以从[第 3 章](docs/chapters/03.md)查找一个编号，也可以直接阅读[混合 Hodge 结构的阿贝尔范畴实例](src/CodexAIGCMixedAbelian.lean)。

**全书形式化尚未完成。** 当前整理了前十章的来源索引和前五章的部分形式化。第 2、3 章的 202 个条款关联 607 个不同声明。历史审计记录显示，其中 235 个命题有 162 个直接或间接依赖 `sorryAx`。其余命题仍需逐一核对假设和适用范围。

## 2026-12-14 首次发布

从 12 月 1 日的合并归档和 11 月 23 日的证明步骤包中，按 SHA-256 去重收录 **3,663 份 Lean 源文件**。主工程有 **2,321 个模块**。其他版本通过[模块清单](data/profiles.json)引用共享源码，同名异版分别保存。保留原始源码字节，未重跑全库 Lean 编译。

[构建与版本选择](docs/BUILD.md) · [历史核验记录](data/historical-verification.json) · [源码校验表](SOURCE-SHA256SUMS)

## 当前覆盖

来源索引含 **386 个编号条目和 28 个无编号候选**。表中按历史材料分别列出陈述核对、局部覆盖和源码范围，未据此推算证明完成率。

| 章节与导航 | 编号 | 无编号候选 | 历史记录 |
|---|---:|---:|---|
| [01 · Compact Kähler Manifolds](docs/chapters/01.md) | 40 | 2 | 15 项原陈述匹配，5 项采用修正陈述，16 项局部覆盖，4 项未定位 |
| [02 · Pure Hodge Structures](docs/chapters/02.md) | 49 | 6 | 已核对 49 个编号下的 108 个条款 |
| [03 · Abstract Aspects of Mixed Hodge Structures](docs/chapters/03.md) | 37 | 4 | 核对 36 个有效编号下的 94 个条款，3.27 已撤回 |
| [04 · Smooth Varieties](docs/chapters/04.md) | 28 | 2 | §4.1–4.5 有陈述入口，保留待证项 |
| [05 · Singular Varieties](docs/chapters/05.md) | 58 | 1 | 58 个编号已登记，历史抽审 5.26、5.32、5.33、5.46 |
| [06 · Singular Varieties: Complementary Results](docs/chapters/06.md) | 33 | 1 | 仅列来源索引 |
| [07 · Applications to Algebraic Cycles and Singularities](docs/chapters/07.md) | 35 | 7 | 仅列来源索引 |
| [08 · Hodge Theory and Iterated Integrals](docs/chapters/08.md) | 43 | 1 | 仅列来源索引 |
| [09 · Hodge Theory and Minimal Models](docs/chapters/09.md) | 31 | 3 | 仅列来源索引 |
| [10 · Variations of Hodge Structure](docs/chapters/10.md) | 32 | 1 | 仅列来源索引 |

### 如何核对一个条目

以 3.10 为例，打开[第 3 章条目表](docs/chapters/03.md#item-3-10)，可跳到各条款对应的 Lean 声明，再沿[证明步骤](docs/chapters/03.md#proof-3-10)查看中间断言的历史公理依赖。3.27 依作者勘误撤回，保留编号供查阅。

第 2、3 章另列 146 个证明步骤，涉及 210 个不同声明。该批新增的 94 个命题中，85 个在历史审计中依赖 `sorryAx`。这批统计与条款表有交叉，不能相加。

## 使用

工具链为 **Lean 4.31.0**，Mathlib 固定在 `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`。仅检查源码与索引需要 Python 3.11 或更新版本。

```sh
git clone https://github.com/lrkwerwulin/mixed-hodge-structures-lean.git
cd mixed-hodge-structures-lean
python scripts/validate_repository.py
lake exe cache get
lake build CodexAIGCMixedHodge
```

默认构建使用 [CodexAIGCMain](src/CodexAIGCMain.lean) 和第 5 章等入口。第 1 章的独立入口还缺 [12 个 Voisin 模块](docs/BUILD.md#voisin)，已与默认构建分开。第 2–3 章和第 4 章的独立版本见[构建说明](docs/BUILD.md)。

## 文本关系与来源

- [条目与声明](data/statement-relations.json)记录编号、页码、条款与声明位置。
- [证明步骤](data/proof-steps.json)记录中间断言和历史 `sorryAx` 依赖。
- [源码清单](data/sources.json)、[导入关系](data/import-relations.json)和[发布统计](data/publication-summary.json)用于追溯各版本。

## 与已有项目的关系

[TauCeti](https://github.com/TauCetiProject/TauCeti/tree/main/TauCeti/Geometry/Hodge/Mixed) 已有有理混合 Hodge 结构的系统实现。[Atlas Lean](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/RationalHodgeStructures.lean) 也定义了有理纯与混合 Hodge 数据。下表按主题列出可比较的入口，尚未验证两边定义等价。

| 主题 | 本库源码 | TauCeti |
|---|---|---|
| Deligne 分解 | [DeligneDecomposition](src/CodexAIGCDeligneDecomposition.lean) | [DeligneSplitting](https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Geometry/Hodge/Mixed/DeligneSplitting.lean) |
| 态射严格性 | [MixedStrictness](src/CodexAIGCMixedStrictness.lean) | [Strictness](https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Geometry/Hodge/Mixed/Strictness.lean) |
| 阿贝尔范畴 | [MixedAbelian](src/CodexAIGCMixedAbelian.lean) | [Abelian](https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Geometry/Hodge/Mixed/Abelian.lean) |


## 验证与贡献

GitHub Actions 的 Source integrity 检查验证源码哈希、主工程和各独立版本的导入关系、声明定位与链接。它不执行 Lean。提交新结果时，请注明条目编号、系数范围、是否使用勘误、构建命令和传递公理依赖。

本库原创部分采用 [MIT 许可证](LICENSE)。第三方源码保留原许可与署名，详见[引用与许可](NOTICE.md)。仓库不提供书稿、PDF、TeX、原文转录、编译产物或私有归档链接。
