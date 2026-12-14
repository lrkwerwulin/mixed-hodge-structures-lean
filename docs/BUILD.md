# 构建与版本选择

[返回项目首页](../README.md)

## 默认工程

项目使用 Lean 4.31.0 和 [锁定的依赖](../lake-manifest.json)。安装 elan、Git 和 Python 3.11 或更高版本后，在仓库根目录运行以下命令。

```sh
python scripts/validate_repository.py
lake exe cache get
lake build CodexAIGCMixedHodge
```

[Lake 配置](../lakefile.toml)从合并归档中主库的 74 个入口出发，在 globs 中逐一列出所需的 2,321 个模块，将源码目录设为 `src`。只收录这些入口的本地依赖，不启用独立 P=W 桥接目标。主入口 [CodexAIGCMain](../src/CodexAIGCMain.lean) 可以用来查找有理 Hodge 结构、滤过、Deligne 分解及相关基础模块。

## 独立版本

不同历史批次可能给同一模块名提供不同的源码。按 [profiles.json](../data/profiles.json) 中的映射重建一个版本，每份文件在写入前校验 SHA-256。不要把全部历史目录同时放进 Lean 搜索路径。

| 参数 | 模块数 | 内容 |
|---|---:|---|
| `ch23` | 1,591 | 11 月 22 日第 2、3 章陈述与条款对照 |
| `proofs` | 1,629 | 11 月 23 日证明步骤与中间断言 |
| `ch04` | 1,822 | 第 4 章入口所需模块，沿用归档中指定的版本 |
| `ch05` | 983 | 第 5 章分节源码及其依赖，排除审计与探测脚本 |

例如复查第 2、3 章的陈述，在根目录执行以下命令。其余版本可将两处 `ch23` 换为表中对应的参数。

```sh
python scripts/prepare_version.py ch23
cd .replay/ch23
lake exe cache get
lake build CodexAIGCMixedHodge
```

脚本不会覆盖已生成的目录。重复构建时直接进入该目录。源码相同的模块在不同版本间共享，模块数不能相加作为去重后的总数。第 4 章选定的 1,825 份文件中有三个独立审计模块不在入口依赖中，本次未发布，另有 133 份[备选源码](../snapshots/extra/)仅存档，未经编译。

<a id="voisin"></a>

## 第 1 章外部依赖

[第 1 章入口](../snapshots/ch01/CodexAIGCPetersSteenbrinkCh01Statements.lean)依赖的本地版本包含 296 个模块。以下 Voisin 模块未随主归档提供。恢复时需另行核对对应版本及传递依赖。

- `CodexAIGCVoisinCh03ProjectiveManifold`
- `CodexAIGCVoisinCh05NativeDensityDeRhamComparison`
- `CodexAIGCVoisinCh05NativeDensityHodgeDirectSum`
- `CodexAIGCVoisinCh05OriginalBundleCanonicalFiniteCohomology`
- `CodexAIGCVoisinCh05SerreDerivedIntegralPairing`
- `CodexAIGCVoisinCh06Original611MetricIndependenceDraftV1`
- `CodexAIGCVoisinCh06Original612ConjugationDraftV3`
- `CodexAIGCVoisinCh06Original617DdbarDraftV4`
- `CodexAIGCVoisinCh06Original618CanonicalDolbeaultDraftV1`
- `CodexAIGCVoisinCh06OriginalComplexHardLefschetzDraftV1`
- `CodexAIGCVoisinCh07OriginalComplexTopTraceDraftV1`
- `CodexAIGCVoisinCh11IntrinsicRegularDictionaryDraftV5`

## 核验范围

[来源表](../data/sources.json)记录每份源码的字节数、模块名、哈希及所属版本。核对导入关系时，先在选定版本内按模块名查找源码。第 2、3 章的条款与证明步骤分属两个版本，记录保留各自的模块、源码哈希和行号。

完整性检查不运行 Lean。本版未进行新的全库构建。即使编译通过，含 `sorry` 的声明也能通过类型检查。复核证明时还需逐条比对定义与假设，在对应工程中导入目标模块并用 `#print axioms` 检查传递公理依赖。
