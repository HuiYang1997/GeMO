"""Fold the round-9 audit fixes into docs/changes.json (idempotent: reruns the round-8 script first)."""
import json, os, re, runpy
HERE = os.path.dirname(os.path.abspath(__file__))
runpy.run_path(os.path.join(HERE, "round8_changes.py"))
P = os.path.join(HERE, "changes.json")
with open(P, encoding="utf-8") as f:
    d = json.load(f)
C = {c["id"]: c for c in d["changes"]}


def upd(i, append_fix, new, *, fix=None, text=None, append_text=None, example=None):
    c = C[i]
    c["location"]["new"] = new
    c["fix"] = (fix if fix is not None else c["fix"]).rstrip() + append_fix
    if text is not None:
        c["impact"]["text"] = text
    if append_text:
        c["impact"]["text"] += append_text
    if example:
        c["impact"]["example"] = example


# ================================================================ locality / cancellation (round 9)

upd("r-res-incremental",
    new=("gemo/resolution.py · subH.r_Res、deleteRedundantEdges，gemo/hypergraph_ont.py · star_module、"
         "ChildProcesses.locality、finish_locality，gemo/pipeline.py · traversalH.main，java/GemoTools.java · GemoTools.Locality"),
    append_fix=("第九轮：一次运行中的所有局部性模块请求共用一个 JVM。每次重写签名、删除上次的输出，再调用同一个提取器。"
                "最后一次请求完成后关闭输入，等 JVM 退出并回收后才从子进程清单中移除。"),
    text=("链 Aᵢ ⊑ ∃rᵢ.Aᵢ₊₁（0 ≤ i < 200，200 个角色互不相同），A₂₀₀ ⊑ ⊥，Σ = {A₀}。"
          "从逐个角色启动 JVM 改为复用一个 JVM 后，耗时 52.2 s → 9.7 s，加速比约为 5.4。"))

upd("redundancy-timeout",
    new=("gemo/resolution.py · subH.deleteRedundantEdges(work_limit)、SUBSUMPTION_WORK_LIMIT，"
         "gemo/api.py · _with_deadline，pyproject.toml、requirements.txt"),
    append_fix=("第九轮：总时限也改用协作式取消，移除 func_timeout 依赖。冗余删除仍按工作量计步。"
                "例如把子进程登记推迟 250 ms，时限设为 100 ms，此前异步异常能打断登记，超时返回后子进程仍在运行。"
                "现在等登记完成并回收子进程后才返回。"),
    text="用尽扫描预算时保留其余子句。若达到整次运行的时限，计算失败，不会把未完成的计算当作结果。")

upd("timeouts",
    new=("gemo/api.py · _with_deadline，gemo/hypergraph_ont.py · ChildProcesses.start、terminate，"
         "gemo/pipeline.py · GeMoTimeout，gemo/cli.py（退出码 3、SIGTERM）"),
    append_fix=("第九轮：用协作式取消替代 func_timeout 向线程注入异常的做法。设有时限时，工作线程在进入超图操作时检查取消请求。"
                "超时后调用方终止并回收 Java 子进程，等可能写文件的工作线程退出后再删除工作目录。"
                "只读签名副本的线程可以稍后结束。"),
    append_text=("清理可能使返回时间略晚于时限。例如局部性模块的 JVM 在退出时卡住，设 --timeout 3 后，"
                 "3.001 s 时以 3 退出，没有残留的子进程、工作目录或结果文件。"),
    example={"input": "时限 100 ms，子进程启动后延迟 250 ms 才登记",
             "before": "251 ms 后报告超时，子进程仍在运行。",
             "after": "258 ms 后报告超时，子进程已回收。"})

upd("protege",
    new=("protege-plugin/src/main/java/org/gemo/protege/core/ProcessRunner.java · run、register、cancel，"
         "protege-plugin/src/test/java/org/gemo/protege/core/ProcessRunnerTest.java"),
    fix=C["protege"]["fix"].replace("40 个单元测试", "50 项测试"),
    append_fix=("第九轮：启动前再次检查取消标志，登记进程和取消操作用同一把锁。"
                "若点击“取消”时进程正在启动，启动线程在登记时立即终止整棵进程树。"
                "新增两项测试，分别在准备启动时取消，以及在新进程已有子进程、尚未登记时取消。"),
    example={"input": "在插件准备启动进程时点击“取消”",
             "before": "19 ms 后报告已取消，辅助进程仍在运行。",
             "after": "4 ms 后返回，未启动辅助进程。"})

# ================================================================ deep inputs / oracle (round 9)

upd("module-readback",
    new="gemo/hypergraph_ont.py · _tokenize、canonical_axiom",
    append_fix=("第九轮：canonical_axiom 用显式栈解析局部性模块的公理，把括号和操作数存成扁平的记号序列。"
                "可交换的操作数仍排序，比较和计算哈希值时也无需递归。"),
    text="单独对嵌套的 ∃r 限制构造规范键，此前 1000 层就触发 RecursionError，现在 20 000 层也能完成。")

upd("dm-output",
    new="gemo/deductive.py、gemo/api.py，java/GemoTools.java · split-normalise、write-module、Renderer.expression",
    append_fix=("第九轮：写出快照和 dm 时，GemoTools.Renderer 用显式栈保存待写的操作数与右括号，保留原有顺序。"
                "单独调用写出器处理嵌套表达式，此前 5000 层就溢出，现在能写出 20 000 层。"),
    text=("论文的第三种输出现在可以得到。预言机检查 dm ⊆ O（含注释与导入闭包），并检查 Σ-蕴涵的保留情况。"
          "比较时允许一致地重命名匿名个体，忽略 OWL API 修复注释中的解析时间（限制见“测试”）。"))

upd("cd-blowup",
    new=("gemo/hypergraph_ont.py · ExprTable、LazyCD、unfold_D、run_java、ChildProcesses.locality、JavaStackOverflow，"
         "gemo/resolution.py · get_conjunct_tail_for_one_D，gemo/api.py · compute_general_module，java/GemoTools.java · main"),
    append_fix=("第九轮：区分定义符链和输入文档中的深层嵌套。20 000 层的定义符链此前已能处理（2.54 s → 2.52 s）。"
                "若随附的 OWL API 或子句化工具先耗尽调用栈，现在报告嵌套过深，命令行以 1 退出，不再打印异常栈。"),
    append_text=("在 JDK 17 上实测，输入中的 ∃ 限制嵌套 500 层可读入，交、并嵌套 250 层可读入，"
                 "测到 1000 层时已溢出。实际深度取决于 JVM。"))

upd("tests",
    new=("tests/run_suite.py、tests/oracle/GeMoOracle.java · AnonMatcher、Normaliser、main，"
         "tests/gen_random.py、tests/test_examples.py、tests/test_perf_eng.py、tests/test_perf_algo.py"),
    fix=(C["tests"]["fix"].replace("逐字比较", "逐条比较")
         .replace("只作用于 OWL API 修复 DisjointClasses(C) 时实际生成的那条嵌套注释中的时间",
                  "只作用于符合 OWL API 修复 DisjointClasses(C) 时所用格式的嵌套注释中的时间")),
    append_fix=("第九轮：预言机的匿名个体匹配改用显式栈回溯，搜索顺序和步数上限不变。"
                "新增 5 项工程回归测试和 9 项算法回归测试。修改前分别有 5 项和 7 项失败，修改后全部通过。"
                "另复现并记录了限制 (n)。用户在同类公理上手写两条完全符合 OWL API 修复格式、仅时间戳不同的注释，"
                "预言机此前和现在都会判为相同。解析后的对象没有记录注释来源。"),
    example={"input": "用 AnonMatcher 匹配 250 000 条含匿名个体的公理",
             "before": "8.65 s，递归溢出，误报 250 000 条未匹配。",
             "after": "3.23 s，未匹配 0 条。"})

# ================================================================ exponential families (round 9)

upd("dp-order",
    new="gemo/resolution.py · subH.eliminate_names、elimination_cost、prune_joint_resolvents",
    append_fix=("第九轮：在主图中对两个待消去的概念名做有工作量上限的联合前瞻。两者各自唯一的正出现须在同一子句中，且不能在同一子句中同时负出现。"
                "若所有联合归结式都是重言式或已被不含这两个名字的子句包含，就删去这两个名字共同出现的子句。"
                "例如 (f) 中 A ⊑ G ⊔ H ⊔ X₁ ⊔ … ⊔ Xₙ，每个 Xᵢ 有两个后件，G、H 各有三个后件。"
                "此前先消去 Xᵢ，产生 2ⁿ 种组合。现在先检查 G、H 的 9 种组合，已有子句覆盖全部组合。"),
    text=("第二轮，" + C["dp-order"]["impact"]["text"]
          + "第九轮用例 (f) 取 n = 14，原来 15 s 超时，现在 2.16 s 完成。n = 40 时耗时 2.38 s，gm* 和 gm 各 9 条，dm 仅 1 条。"))

upd("shared-definers",
    new="gemo/hypergraph_ont.py · split_shared_definers，gemo/pipeline.py · renew_subH、step_r_Res",
    append_fix=("第九轮：仍按拆分后的各次出现选取 cl_Σ(O)。角色隔离完成后，保留角色下的 ∃ 限制若有相同的 C_D，"
                "就在主图中共用一个按固定顺序选出的定义符，并为它索引全部角色文字。"
                "例如 (g) 中 A ⊑ ∃r.Xᵢ、A ⊑ ∃s.Xᵢ、X₁ ⊓ … ⊓ Xₙ ⊑ ⊥，Σ = {A, r, s}。"
                "此前会生成 2ⁿ 份等价冲突，n = 14 时 15 s 超时，现在耗时 2.20 s。"),
    text=("早期独立复核发现，修复其他错误后，随机测试中只有这一类情形仍会丢失 Σ-蕴涵。"
          "第九轮后 setA/case58 的剩余定义符从 6 个减至 5 个，gm*、gm 和 dm 文件均逐字节不变。"))

upd("dset-saturation",
    new="gemo/resolution.py · subH.resolution、r_Res、fixed_role_patterns、eliminate_roles、eliminate_names",
    append_fix=("第九轮：在 pre[r] 中消去概念名后，若存在角色文字的析取，且剩余角色的填充定义符只在纯冲突子句中负出现，"
                "就按顺序消去角色文字。对每个可导出的冲突，保留它或一个更强的冲突及相应的 Horn 证明。其他情形仍做 r-Rule 饱和。"),
    append_text=("例如 (h) 中 A ⊑ ∃r.(∃s.X₁ ⊔ … ⊔ ∃s.Xₙ)，Bᵢ ⊑ ∀r.∀s.¬Xᵢ。n = 15 时原来 15 s 超时，现在 2.47 s 完成。"
                 "n = 40 时耗时 2.80 s，gm* 和 gm 都只有 A ⊓ B₁ ⊓ … ⊓ B₄₀ ⊑ ⊥，dm 保留 41 条前提。"))

upd("r-rule-blowup",
    new="gemo/resolution.py · subH.apply_role_rule（priority）",
    append_fix=("第九轮：Op1 先处理只有一个候选的位置，再优先处理与其他子句共享文字的位置。只改变枚举顺序。"
                "例如 (i) 有 15 个独立的二选一位置和 3 个三选一位置。后三者两两相容，但 27 种三元组合全部被已有子句排除。"
                "此前要先展开 2¹⁵ 种选择，现在先检查这 27 种组合就能停止。"),
    append_text="用例 (i) 原来 15 s 超时，现在 2.25 s 完成。把二选一位置增至 40 个时耗时 2.46 s，dm 只需 1 条公理。")

upd("cond-elim-guard",
    new="gemo/pipeline.py · D_ELim，gemo/resolution.py · subH.D_Elim_for_e、apply_role_rule、isolated_choices",
    append_fix=("第九轮：若各个 ∃ 选项属于同一保留角色，每个选项都有唯一配对的全称限制和冲突，且这些定义符没有其他用途，"
                "就直接推出全部选项都被排除时的结论，记录所有前提。保留原来的存在限制，跳过 D-Prop 后会被它包含的真子集结论。"),
    append_text=("第九轮的用例 (j) 含 A ⊑ ∃r.X₁ ⊔ … ⊔ ∃r.Xₙ、Bᵢ ⊑ ∀r.¬Xᵢ，保留 r。n = 15 时原来 15 s 超时，现在 2.20 s 完成。"
                 "n = 40 时耗时 2.48 s，gm* 只含 A ⊑ ∃r.⊤ 和 A ⊓ B₁ ⊓ … ⊓ B₄₀ ⊑ ⊥，dm 有 41 条公理。"))

upd("quantifier-merge",
    new="gemo/hypergraph_ont.py · ExprTable._junction、_factor_clauses、_factor",
    append_fix=("第九轮：用分配律提取嵌套的公共项。例如 (k) 每层合并后都得到 (P ⊔ T) ⊓ (Q ⊔ (S ⊓ T))。"
                "当 T 比 Q 长时，改写为 (Q ⊔ S) ⊓ ((P ⊓ Q) ⊔ T)，上一层的 T 只写一次。"
                "仅对两个没有共同文字的二元子句做这一步，也处理对偶情形。"),
    append_text=("在 (k) 的 22 层链上，gm* 长度 20 971 518 → 113，文件从 754 974 898 字节缩至 4318 字节，gm 和 dm 逐字节不变。"
                 "24 层时此前在 15.36 s 后超时，现在 2.84 s 完成，gm* 长度为 123。"))

upd("role-isolation-blowups",
    new=("gemo/pipeline.py · traversalH.main、renew_subH、step_r_Res、D_ELim，gemo/resolution.py · "
         "propagate_singleton_conflicts、useless_definers、prune_joint_resolvents、fixed_role_patterns、"
         "eliminate_roles、apply_role_rule、isolated_choices，gemo/hypergraph_ont.py · ExprTable._factor_clauses"),
    append_fix=("第九轮：把主超图的有序角色消去用于冲突模式固定的 pre[r]。"
                "例如 (h) 在 ∃r 内嵌套 15 个 ∃s.Xᵢ 选项，每个都有对应的全称限制。此前饱和时枚举子集，现在直接消去内层角色文字。"),
    text=("第四轮，" + C["role-isolation-blowups"]["impact"]["text"].split("第五轮后仍未处理的指数情形")[0]
          + "第九轮解决了审计中 (f) 至 (k) 六族用例的指数爆炸。以下均为在 JDK 17 上同时计算 gm*、gm 和 dm 的总耗时。"
            "(f) 至 (j) 此前均超过 15 s 时限。"
            "(f) 两个相互作用的概念名和 14 个二选一位置，联合前瞻后用时 2.16 s。"
            "(g) 两个角色下重复的 14 个填充概念，共享定义符后用时 2.20 s。"
            "(h) pre[r] 内的 15 个嵌套选项，有序消去后用时 2.47 s。"
            "(i) 15 个二选一位置和 3 个没有可行三元组合的三选一位置，调整 Op1 顺序后用时 2.25 s。"
            "(j) 保留角色下的 15 个存在限制，跳过真子集枚举后用时 2.20 s。"
            "(k) 24 层嵌套链此前在 15.36 s 后超时，用分配律提取公共项后用时 2.84 s。"
            "一般情形下仍有指数级的最坏情况。另一个未解决的问题 (l) 是加载期间输入文件被替换后又换回，见“路径、缓存与临时文件”。"))

# ================================================================ limits / reproducibility (round 9)

upd("paths-workspace",
    new=C["paths-workspace"]["location"]["new"] + "，java/GemoTools.java · snapshot、identity、recordLoading",
    append_fix=("第九轮：复现了 (l)，尚未修复。用两个 OWL 文件做实验，首次检查后把路径指向第二个文件，"
                "在最后核对身份前换回第一个文件。两次实验（0.090 s 和 0.098 s）都读入了第二个本体，前后记录的却都是第一个文件的身份。"),
    text="加载前后核对路径的文件身份，无法发现两次检查之间发生的替换和还原。")

upd("reproducible-dm",
    new=C["reproducible-dm"]["location"]["new"] + "，README.md · Reproducibility",
    fix=re.sub(r"（[0-9a-f]{7}）", "", C["reproducible-dm"]["fix"]),
    append_fix=("第九轮：在相同快照上复核 hard40/case1。修改前后，dm 在 JDK 17 上均含 2 条公理，在 JDK 21 上均含 3 条。"
                "两者都是正确的演绎模块。随附的 Ont2clauses.jar 在不同 JDK 上对子句的排序和定义符的编号可能不同。"),
    text=C["reproducible-dm"]["impact"]["text"].replace("逐字节复现只有一个例外。", "同一输入在同一 Java 版本上逐字节复现，只有一个例外。"))

# ================================================================ statistics

fixed = [c for c in d["changes"] if c["severity"]]
s = d["stats"]
s["figures"][0]["value"] = str(len(fixed))
s["figures"][1]["value"] = str(sum(1 for c in fixed if c["severity"] >= 4))
s["figures"][2]["value"] = str(len(d["changes"]) - len(fixed))
s["lead"] = s["lead"].replace("八轮审计和修复", "九轮审计和修复")
s["footer"][0] = (s["footer"][0]
                  .replace("第八轮后用 tests/run_suite.py --dm --gm",
                           "第九轮后用 tests/run_suite.py --dm --gm --jobs 1")
                  .replace("匿名个体和导入。",
                           "匿名个体和导入。各组的 GeMo 累计耗时（第八轮后 → 第九轮后）为 setA 181.3 → 169.6 s、"
                           "setB 171.8 → 164.2 s、hard40 71.9 → 67.4 s、hard_new 74.2 → 71.0 s。"
                           "两组新生成的随机用例也全部通过（--generate 60 --seed 9911 为 60/60，"
                           "--generate 40 --seed 9912 --hard 为 40/40）。")
                  .replace("pytest 通过 259 项，Protégé 插件通过 48 项测试",
                           "pytest 通过全部 273 项测试，Protégé 插件通过 50 项测试"))
s["footer"][1] = (s["footer"][1].replace("共进行了八轮静态审计", "完成了前八轮静态审计")
                  + "第九轮按审计建议处理剩余的性能问题（由 GPT-6.3-astra 修改，Claude 审计）。"
                    "工程上，(b) 每次运行的局部性模块请求共用一个 JVM，(d) 超时改为协作式取消，"
                    "(e) 深层嵌套和匿名个体匹配改用显式栈，(m) 修复了 Protégé 插件启动子进程时的取消竞态。"
                    "算法上，(f) 对两个概念名做联合前瞻，(g) 让保留角色下填充概念相同的存在限制共享定义符，"
                    "(h) 在 pre[r] 内有序消去角色，(i) 调整 Op1 前提位置的处理顺序，"
                    "(j) 跳过保留角色下独立选项的真子集枚举，(k) 用分配律提取公共项。")

with open(P, "w", encoding="utf-8") as f:
    json.dump(d, f, ensure_ascii=False, indent=1)
print(len(d["changes"]), len(fixed))
