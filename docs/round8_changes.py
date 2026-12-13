"""Fold the round-8 audit fixes into docs/changes.json (idempotent: reruns the round-7 script first)."""
import json, os, runpy
HERE = os.path.dirname(os.path.abspath(__file__))
runpy.run_path(os.path.join(HERE, "round7_changes.py"))
P = os.path.join(HERE, "changes.json")
with open(P, encoding="utf-8") as f:
    d = json.load(f)
C = {c["id"]: c for c in d["changes"]}


def upd(i, append_fix=None, **kw):
    c = C[i]
    for k, v in kw.items():
        if k in ("text", "example"):
            c["impact"][k] = v
        elif k in ("original", "new"):
            c["location"][k] = v
        else:
            c[k] = v
    if append_fix:
        c["fix"] = c["fix"].rstrip() + append_fix


# ================================================================ reproducibility (round 8)

upd("reproducible-dm",
    original="main.py · renew_subH，src/resolution.py · forget_one、D_prop，src/horn_encoding.py · search、search_all",
    new=("java/GemoTools.java · sorted，gemo/resolution.py · forget_one、D_prop、r_Res、deleteRedundantEdges，"
         "gemo/resolution_over_hypergraph.py · extract_Dr、get_result，gemo/pipeline.py · renew_subH、step_r_Res、D_ELim，"
         "gemo/hypergraph_ont.py · unfold_D、output_key、getedgelength，gemo/horn_encoding.py · _premise_key、_justify"),
    error=("同一子句有多种推导时，先遇到的推导会被记录下来。公理顺序和 Python 的字符串哈希种子会影响子句编号、集合遍历顺序和等代价证明的取舍，因而改变 dm。"
           "例如消去 X 时，A ⊑ X 或 B ⊑ X 都能与 A ⊓ B ⊓ X ⊑ C 归结出 A ⊓ B ⊑ C。只在最后给 Horn 前提排序，无法找回已舍弃的推导。"),
    fix=("写快照时按 OWL API 渲染出的公理文本排序，选择等代价的 Horn 证明时按固定顺序比较前提集合。"
         "第八轮：从记录证明的第一步起就固定遍历顺序。复制超边到角色隔离子图和主图、枚举概念消去的前提对、处理 conD-Elim 冲突时均按超边的创建顺序遍历。上例的 dm 现在总取 A ⊑ X 和 A ⊓ B ⊓ X ⊑ C。"
         "D-Prop 按名字处理定义符，再按创建顺序处理子句。例如 tie.owl 中的 A ⊑ ∃r.B 和 A ⊑ ∃r.C 在 Σ = {A, r} 下都得到 A ⊑ ∃r.⊤，此前 dm 可能任选其一，现在固定选 A ⊑ ∃r.B。"
         "收集和加入 D_Σ(O) 的冲突、处理 r-Res 工作队列、估算消去代价和剪枝也采用固定顺序。展开 C_D、构造输出表达式和统计长度时按 _node_key 排列节点。"
         "Horn 前提排序时先区分超边原子和冲突原子，避免直接比较字符串和定义符集合。"
         "包含删除的 10 秒时限改为每次扫描固定的工作量上限（SUBSUMPTION_WORK_LIMIT，5000 万步）。"
         "第七轮（7d00af7）曾在 POSIX 上未指定种子时用 PYTHONHASHSEED=0 重启解释器，导致宿主进程被替换、标准流关闭时崩溃、模块搜索路径改变。"
         "第八轮撤销了重启（aaa29df）。例如宿主向 journal.txt 写入 saved 后调用 main()，此前缓冲内容丢失、进程以 0 退出，现在调用返回、内容写入文件、宿主按预期以 42 退出。"),
    text=("在所有支持的平台上，命令行、Python API 和 Protégé 插件都无需用户指定哈希种子。成功运行所得的 gm*、gm、dm 和模块统计不受哈希种子、公理顺序、机器速度或负载影响。"
          "逐字节复现只有一个例外。OWL API 把 DisjointClasses(A A) 修复为 DisjointClasses(A owl:Thing) 时会在注释中写入解析时间，dm 原样复制该公理时也保留这个时间戳。"),
    example={"input": "setA/case43（6 条公理，Σ = {C0, C2}），改变 PYTHONHASHSEED 和输入公理的顺序",
             "before": "同一输入的 dm 有时含 2 条公理，有时含 3 条或 4 条。4 个专门检查可复现性的用例中有 3 个随种子改变结果。",
             "after": ("任意 PYTHONHASHSEED 下，case43 的 dm 都是相同的 2 条公理。倒序输入也得到相同结果。"
                       "setA、setB、hard40 的 240 个用例各测 3 个种子，另对 4 个专门用例各测 12 个种子，"
                       "每例的 gm*、gm、dm 和模块统计均逐字节相同。setA 的 dm 公理总数由 257 降至 255。")})

upd("redundancy-timeout",
    new="gemo/resolution.py · subH.deleteRedundantEdges(work_limit)、SUBSUMPTION_WORK_LIMIT",
    fix=C["redundancy-timeout"]["fix"].replace("改为时间预算", "最初改为时间预算"),
    append_fix=("第八轮：每次扫描按访问的子句数和索引中待比较的候选数计步，默认预算为 5000 万步。"
                "在 timed.owl 中，Op1 导出 D_X ⊓ P ⊑ ⊥，使 D_X ⊓ P ⊑ Q 多余。此前模拟慢机器时，10 秒耗尽后该子句仍参与 D-Prop，dm 含 4 条公理。"
                "现在快慢两次都删去该子句，dm 均为 3 条，省去 X ⊓ P ⊑ Q。只有用户设置的 --timeout 限制计算时间，超时则运行失败。"))

# ================================================================ io / oracle (round 8)

# The prototype's main.py passed ont_path straight to Ont2clauses.jar. Resolving the
# document path before loading it was a regression in the new snapshot code.
upd("paths-workspace",
    new="gemo/api.py · compute_general_module、_supplied_path、resolve_input",
    fix=C["paths-workspace"]["fix"].replace("输入路径先按文件系统解析一次（realpath），之后只用这个路径",
                                            "用解析后的路径（realpath）核对文件身份"),
    append_fix=("第八轮：读本体时把用户给出的路径转成绝对路径，保留符号链接和 ..，以此作为文档 IRI 解析相对引用。"
                "例如 view/root.owl 链接到 back/root.owl，RDF/XML 未指定 xml:base，导入 child.owl。"
                "中间版本从 back/child.owl 读到 B ⊑ A，gm*、gm、dm 都给出 B ⊑ A，dm 超出原本体的导入闭包，还可能覆盖 view/child.owl。"
                "现在从 view/child.owl 读到 A ⊑ B，三个模块都保留 A ⊑ B，指定 -o view/child.owl 会被拒绝。"))

upd("end-to-end",
    append_fix=("第八轮：普通文件写好后，命名管道（FIFO）逐个打开、复核身份、写入并关闭。"
                "例如用 cat star.pipe plain.pipe 顺序读 gm* 和 gm，此前双方在第二条管道打开前互相等待，现在读完 gm* 就能接着读 gm。"
                "同一进程内的 gemo.cli.main() 调用由一把锁串行执行。两个线程同时处理导入 o.owl 的 root.owl 且有 2>>o.owl 时，此前先结束的调用可能过早恢复宿主的日志设置，让另一调用把调试信息写入 o.owl，现在两次调用都拒绝写入，o.owl 不变。"
                "main.py 与安装的命令都直接调用 main()。取消解释器重启后，即使 sitecustomize.py 每次启动都删除 PYTHONHASHSEED，也只运行一次，不再循环重启。"
                "用 1>&- 2>>o.owl 运行时，此前会把异常栈追加到输入本体，现在以 2 退出且 o.owl 不变。用 -o - 1>&- 时，此前抛出未捕获的异常，现在报告标准输出已关闭并以 1 退出。"
                "帮助文本改用字符串常量，python -OO -m gemo o.owl s.sig -o out.owl 此前因 __doc__ 被移除而报 AttributeError，现在写出 out.owl 并以 0 退出。"))

upd("tests",
    fix=C["tests"]["fix"].replace("以及两轮审计的 60 余个回归测试", "以及历轮审计的回归测试"),
    append_fix=("第八轮：预言机逐条检查结果是否蕴涵 O 的导入闭包中所有只用签名 Σ 中名字的 ALC 概念公理（子类、等价类、互斥类）。"
                "对 LETHE 报告缺失的 ALC Σ-公理，再用 HermiT 复核。若 O 确实蕴涵它，即使未指定 --strict 也判失败，复核出错则记录为无结论。"
                "例如 O = {A ⊓ B ⊓ C ⊑ D}，Σ = {A, B, C, D}，人为给出空模块。此前抽样最多涉及三个类名，默认模式误判通过。"
                "现在判为失败，sigma_axioms_missing 和 missing_confirmed 都是 1。"
                "gen_random.py 先检查用例文件名，再独占创建本体、签名和导入文件。此前 case0.owl 链接到 ../o.owl 时，--generate 1 会覆盖 o.owl 和已有的 case0.sig，现在拒绝生成，两者不变。"
                "run_suite.py 只新建报告。若 --out report.jsonl 指向 cases/x.owl 的硬链接，此前本体会被改写为 JSONL，现在运行前就拒绝该路径，原文件不变。"))

# ================================================================ statistics

fixed = [c for c in d["changes"] if c["severity"]]
s = d["stats"]
s["figures"][0]["value"] = str(len(fixed))
s["figures"][1]["value"] = str(sum(1 for c in fixed if c["severity"] >= 4))
s["figures"][2]["value"] = str(len(d["changes"]) - len(fixed))
s["lead"] = ("GeMo 重新实现了 IJCAI 2023 论文《Efficient Computation of General Modules for ALC Ontologies》中的算法。"
             "在同一批 200 个随机本体上，原型通过 84 例，经过八轮审计和修复后，当前版本通过全部 200 例。"
             "本页按模块列出原型中的问题、错误指数、修复位置和新增功能，并用具体用例比较修改前后的结果。")
s["chart_note"] = ("图中比较 setA（100 个本体，完整 IRI）和 setB（100 个本体，短名字，含以 A、E 或 D 开头的名字）的结果。"
                   "HermiT 检查 gm* 的可靠性和抽样的 Σ-蕴涵，当前版本还检查 gm 和 dm。")
s["footer"][0] = ("tests/gen_random.py 用种子 1001 生成 setA，用种子 2002 和 --short-names 生成 setB。原型在各用例的独立副本中运行。"
                  "setA 有 75 例通过、7 例崩溃、13 例丢失 Σ-蕴涵、5 例输出无法解析。setB 分别为 9、87、3、1 例。"
                  "第八轮后用 tests/run_suite.py --dm --gm 和加强后的预言机检查 gm*、gm 和 dm，"
                  "setA 100/100、setB 100/100、hard40 40/40、hard_new 40/40。后两组各含 40 个难例，覆盖特殊 IRI、注释、匿名个体和导入。"
                  "tests/oracle/GeMoOracle.java 用 HermiT 检查 O ⊨ 结果，并检查结果是否保留 O 及其导入中的 ALC Σ-公理和抽样的 Σ-蕴涵（每个结果最多抽查 8000 条）。"
                  "对 dm 还检查 dm ⊆ O（含声明和注释）。pytest 通过 259 项，Protégé 插件通过 48 项测试，mvn package 成功。")
# Numbered findings in the audit reports, including overlaps between reports.
# R4/R5: role isolation + definer elimination/output + dm + io. R6–R8: alg + io.
# 7+11+8+22, 7+11+9+19, 16+24, 14+24, 8+13.
s["footer"][1] = ("GPT-6.3-astra（推理强度 xhigh）共进行了八轮静态审计。第一轮 48 条意见、第二轮约 35 条、第三轮约 65 条、"
                  "第四轮 48 条、第五轮 46 条、第六轮 40 条、第七轮 38 条、第八轮 21 条。"
                  "第四轮起按各份报告的编号条目相加，同一问题在多份报告中出现时分别计数。"
                  "第五至第八轮均未发现算法本身的可靠性或完全性缺陷。第八轮符号链接用例中读错导入文档的问题发生在输入阶段。")
s["footer"][2] = ("“原代码”指 Docker 镜像 yh1997/demo_gemo 中的原型（main.py 与 src/），“新代码”指当前仓库中的实现。"
                  "只出现在中间版本的问题按轮次并入相关条目的改动说明。")

with open(P, "w", encoding="utf-8") as f:
    json.dump(d, f, ensure_ascii=False, indent=1)
print(len(d["changes"]), len(fixed))
