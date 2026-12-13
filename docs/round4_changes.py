"""Fold the round-4 audit fixes into docs/changes.json (idempotent: reruns the round-3 script first)."""
import json, os, runpy
HERE = os.path.dirname(os.path.abspath(__file__))
runpy.run_path(os.path.join(HERE, "round3_changes.py"))
P = os.path.join(HERE, "changes.json")
d = json.load(open(P, encoding="utf-8"))
C = {c["id"]: c for c in d["changes"]}


def upd(i, append_fix=None, append_text=None, **kw):
    c = C[i]
    if append_fix:
        c["fix"] = c["fix"].rstrip() + append_fix
    if append_text:
        c["impact"]["text"] = ((c["impact"].get("text") or "").rstrip() + append_text).strip()
    for k, v in kw.items():
        if k in ("text", "example"):
            c["impact"][k] = v
        elif k in ("original", "new"):
            c["location"][k] = v
        else:
            c[k] = v


def add_after(after, entry):
    idx = [c["id"] for c in d["changes"]].index(after)
    d["changes"].insert(idx + 1, entry)
    C[entry["id"]] = entry


# ================================================================ io / Java / oracle / plugin (round 4)

upd("dm-output", append_fix="第四轮审计后：(1) 写出 dm 时的前缀缩写只在“前缀 IRI + 局部名”与原 IRI 完全相同、且局部名是合法的简单局部名时才使用（此前 <http://www.w3.org/XML/1998/namespaceX:B> 与 <…namespaceB> 都被写成 xml:B，一条公理丢失，预言机报告丢失 Σ-蕴涵）；(2) 语言标签为空或含大写字母的 rdf:PlainLiteral 文字（如 \"v@EN\"^^rdf:PlainLiteral）原样写出，不再被改成 \"v\"@en；(3) 快照的读回检查覆盖全部公理（含声明与注释公理），并且总是进行（不只在需要 dm 时）：若逻辑公理的内容在复制中发生任何变化，运行失败，而不是在另一个本体上继续计算；(4) 复制的声明中出现的实体，其声明也一并复制；(5) 改名不可表示的名字时改为每条受影响公理只做一次复制（一条公理中 8000 个这类名字：15.2 s、3.13 GB → 0.63 s、240 MB）。")

upd("paths-workspace", append_fix="第四轮：传给 Java 的路径一律按字节的十六进制传递，Java 端严格按 UTF-8 解码，并拒绝 java.io.File 不能还原为同一字节序列的名字（此前非 UTF-8 文件名 b'\\xff.owl' 会让 Java 读另一个文件 '\\ufffd.owl'，以退出码 0 给出另一个本体的结果）；Java 读入根文档前后记录其设备号与 inode，Python 与自己检查时的身份比对，文件在检查后被替换时运行失败；输入路径先按原样 stat，再解析，二者必须是同一文件（missing/../s.sig 不再被当作 s.sig）；API 也接受 bytes 路径。")

upd("end-to-end", append_fix="第四轮：名为“-”的签名文件按普通文件保护（gemo o.owl - -o ./- 不再覆盖签名）；运行期间被移动的输入仍受保护（记录开始时的身份以及 Java 实际读到的全部导入文档）；清单不完整时（如提前失败）不向非空的普通文件型标准输出写摘要（>> child.owl 不再追加 JSON）；jar: 导入保护整个归档文件；http 导入被重定向到 file: 时记录目标文件；Java 的元数据文件写错误不再被吞掉，文档清单以 “E 条数” 结束，缺少时视为不完整；输出文件与标准错误是同一个普通文件时（2>>result.owl）为用法错误。")

upd("timeouts", append_fix="第四轮：时限在写出的每一步都检查（打开前、截断前、每个数据块前），到时删除为后续输出创建的空文件；超时摘要另有 5 s 的写出窗口；清理子进程期间收到 SIGTERM 不再留下孤立的 JVM；写超时摘要失败时退出码为 1。")

upd("signature-file", append_fix="第四轮：第 1 行的简写 owl:Thing 若本体中有同名的类或角色，就不当作常量；指向角色的名字写在第 1 行时报告在 ignored_signature_names 中，不再静默丢弃。")

upd("tests", fix=C["tests"]["fix"]
    + "第四轮：匿名个体的匹配改为逐个回溯（此前枚举排列，超过 7 个匿名个体就放弃并误报失败），搜索不完整时报告为“无结论”而不是失败；比较时不再重建文字（\"memo@en\" 与 \"memo@en@\"^^rdf:PlainLiteral 能区分）；忽略 OWL API 写入的解析时间戳；run_suite 在硬超时时终止整个进程组（不留下 JVM）。")

upd("protege", append_fix="第四轮：签名文件中的名字一律写成 <IRI>（以 U+FEFF 开头的 IRI 不再被当作字节顺序标记去掉）；按本体对象启动的运行也在状态机内复制快照，复制失败时任务以 FAILED 结束，先取消则得到取消的结果。")

# ================================================================ alg / output (round 4)

upd("role-isolation", append_fix="第四轮审计：子超图 pre[r] 的饱和过程中可能导出 ⊤ ⊑ ⊥（例如另一个角色的单元素冲突包含了待导出的冲突），此前它不会被导出，于是不一致的本体只得到 A ⊑ ⊥，丢失了 ⊤ ⊑ ⊥ 这条 Σ-蕴涵；现在一旦导出 ⊤ ⊑ ⊥ 就停止饱和，把空冲突连同 Horn 推理一起导出，跳过其余角色和角色消去（空的定义符集合平凡地满足定义 4(i)，因此 ⊤ ⊑ ⊥ 属于 D_Σ(O)；没有 ⊤ ⊑ ⊥ 时，合格冲突的包含者都是它的非空子集，同样合格，所以只有这一种丢失方式）。GPT 构造的 12 条公理的本体：修改前 gm* = {A ⊑ ⊥}，预言机报告丢失 ⊤ ⊑ ⊥；修改后 gm*、gm = {⊤ ⊑ ⊥}，dm 6 条公理，预言机无问题。")

upd("role-isolation-blowups", append_fix="第四轮：(4) 主超图中的角色消去不再做 r-Rule 饱和，而是把每个冲突的每种 r-Rule 前提模式写成约束子句 ¬L₁ ⊔ … ⊔ ¬Lₘ（它是该冲突的 DL 推论，在 Horn 编码中记为由该冲突导出），再用 Davis–Putnam 按动态顺序消去被遗忘角色的文字，配合包含删除和“注定无用”前瞻（完全性论证写在 eliminate_roles 的文档字符串中）；(5) 剪枝改用实际可导出的定义符（与 get_result 相同的 cl_Σ 文字）；(6) 单元素冲突 ¬D 与 ⊤ ⊑ ∀s.D 同时存在时提前删去所有 ∃s.X 文字；(7) r-Rule 中增加两两相容性过滤（某个候选在另一位置上找不到相容的候选时删去）。",
    text="200 个随机用例全部通过；setA/setB 的 gm 总长度 1234 → 1093、1099 → 1068，所有变化的输出都经预言机检查。第三轮遗留的 A ⊑ ∃r.X₁ ⊔ … ⊔ ∃r.Xₙ、Bᵢ ⊑ ∀r.¬Xᵢ 一族（有序消去）已由 (4) 解决：n = 12 时 16.97 s → 2.36 s，n = 40 时 3.08 s。")

upd("quantifier-merge", append_fix="第四轮：合并结果按（种类，操作数编号，深度）记忆化，避免在共享的子表达式图上指数次重复合并（族 n = 26：超时 → 2.5 s）；合并后的填充概念再做两个方向的因式分解：∀r.(P ⊔ T) ⊓ ∀r.(Q ⊔ T) → ∀r.((P ⊓ Q) ⊔ T)，以及对偶的 ∃r.(P ⊓ T) ⊔ ∃r.(Q ⊓ T) → ∃r.((P ⊔ Q) ⊓ T)（族 n = 14：gm* 2.31 MB → 1.9 KB）；写出时用显式栈流式输出，只缓存长度不超过 64 的子树的文本（深度 8000 的链：峰值内存 1249 MB → 1.2 MB）。",
    text="只改变写法（HermiT 双向验证与原输出等价，包括 setA/setB 中所有改变了的输出）。论文 Example 1 的结果写成等价的 A1 ⊑ ∃r.(¬A2 ⊔ A3 ⊔ A4)。")

upd("redundant-output", append_fix="第四轮：(1) 写出时只保留左边合取项与右边析取项中按集合包含极小的那些（合并限制后才显露出的包含关系，例如 ∃r.(P ⊔ Q) ⊔ ∃r.P，此前保留两条；族 n = 12：gm* 480 KB → 390 B，dm 28 → 1 条）；(2) 删除未被引用的定义符改为最小不动点：从不含负定义符的子句出发，只保留所有负定义符都可达的子句，互相引用却与其余部分不连通的定义符环被整体删除（把这些定义符解释为空集即可由保留子句的模型得到全部子句的模型；setA/case14 的 gm* 9 → 0 条，与 LETHE 的均匀插值一致）；(3) 主超图的概念消去中，每个新归结式立即删去它包含的子句，失去最后一个文字的定义符的子句随之删除（族 n = 14：超时 → 2.2 s）；(4) 重言式识别也处理混合极性的情况，例如 (P ⊔ ¬Q) ⊓ Q ⊑ P 以及对偶的 P ⊑ (P ⊓ Q) ⊔ ¬Q。",
    text="gm*、gm 和 dm 更小，与论文一致。第四轮后 setA 的 gm* 总长度 1021 → 895，dm 263 → 255 条；setB 999 → 985、235 → 234。")

upd("redundancy-timeout", append_fix="第四轮：删除冗余时按大小分批处理，同样大小的子句之间只用哈希判断相等，一批处理完才加入索引（2¹² 个同样大小的子句加一个超集：不再两两比较）。")

upd("horn-premises", append_fix="第四轮：D-Prop 每次代入只记录一个共享的 Horn 原子 sub:propN（不再为每个父子句复制定义子句的全部前提），证明代价与叶子不变（n = 1500：内存 246 MB → 202 MB）。")

# ================================================================ statistics

fixed = [c for c in d["changes"] if c["severity"]]
s = d["stats"]
s["figures"][0]["value"] = str(len(fixed))
s["figures"][1]["value"] = str(sum(1 for c in fixed if c["severity"] >= 4))
s["figures"][2]["value"] = str(len(d["changes"]) - len(fixed))

json.dump(d, open(P, "w", encoding="utf-8"), ensure_ascii=False, indent=1)
print(len(d["changes"]), len(fixed))
