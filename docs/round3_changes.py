"""Fold the round-3 audit fixes into docs/changes.json (idempotent: reruns the round-2 script first)."""
import json, os, runpy
HERE = os.path.dirname(os.path.abspath(__file__))
runpy.run_path(os.path.join(HERE, "round2_changes.py"))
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


# ---------------------------------------------------------------- new entries (defects of the original)

add_after("owl-rendering", {"id": "iri-constructor-words", "group": C["owl-rendering"]["group"],
 "title": "写出 gm*/gm 时改写了 IRI 中的文字",
 "location": {"original": "src/tools.py:10（trans_back）；src/Hypergraph_ont.py:358（hypergraph2ont）",
              "new": "gemo/hypergraph_ont.py · ExprTable.ofn / edges2axiom / render_concept（trans_back 已删除）"},
 "error": "内部用类 Lisp 的文本 “(and …)”“(some r C)” 表示概念，写出 OWL 时对整条公理做字符串替换（“(and ” → “ObjectIntersectionOf(” 等），连 <IRI> 内部也替换。OWL API 接受含空格和括号的 IRI，例如类 <urn:B(or C)> 会被写成另一个类 <urn:BObjectUnionOf(C)>，结果不再被 O 蕴涵。",
 "severity": 5,
 "fix": "gm*/gm 直接从共享子表达式表（ExprTable）结构化地写出 OWL 函数式语法：IRI 原样复制、从不再被解析；内部表示的读取（_tokenize、ExprTable.parse）把 <…> 当作一个不透明的记号。删除 trans_back。",
 "impact": {"text": "只影响 IRI 中含构造子字样（“(and ”“(or ”“(some ”“(all ”“(not ” 等）的本体；第三轮 GPT 审计发现，新的 --hard 随机测试集也独立复现了一例。",
  "example": {"input": "O = {A ⊑ ∃s.<urn:B(or C)>, <urn:B(or C)> ⊑ ∃r.<urn:B(or C)>}，Σ = {A, r, s}",
   "before": "gm* 与 gm 都含 <urn:BObjectUnionOf(C)>（HermiT 预言机：2 条公理不被 O 蕴涵）",
   "after": "IRI 原样保留；含空格、引号、#、<、owl:Thing 及全部 10 种构造子写法的测试本体：gm*、gm、dm 均可靠、无丢失"}}})

add_after("dprop-order", {"id": "quantifier-merge", "group": C["dprop-order"]["group"],
 "title": "同一角色的 ∀（∃）限制重复展开同一个后续概念",
 "location": {"original": "src/resolution.py（D_prop_one_D，逐个文字拼接字符串）", "new": "gemo/hypergraph_ont.py · ExprTable._junction"},
 "error": "D-Prop 把每个定义符的定义各自代入：X ⊑ ∀r.(P ⊓ Y)、X ⊑ ∀r.(Q ⊓ Y) 得到 ∀r.(P ⊓ T_Y) ⊓ ∀r.(Q ⊓ T_Y)，T_Y 写两次；链长为 n 时输出长度为 5·2ⁿ 量级，虽然逻辑上正确，但 n = 18 时 gm* 文件已有 45 MB。",
 "severity": 3,
 "fix": "构造合取时合并同一角色的全称限制：∀r.C ⊓ ∀r.D → ∀r.(C ⊓ D)；构造析取时合并 ∃r.C ⊔ ∃r.D → ∃r.(C ⊔ D)（两者都是 ALC 中精确的等价式，合并后的填充概念再递归合并）。在表达式编号上进行，结果确定。",
 "impact": {"text": "只改变写法（HermiT 双向验证与原输出等价，包括 setA/setB 中所有改变了的输出）。论文 Example 1 的结果写成等价的 A1 ⊑ ∃r.(¬A2 ⊔ A3 ⊔ A4)。∃r.(P ⊓ T) ⊔ ∃r.(Q ⊓ T) 一类仍会复制 T（需要析取范式分解），未处理。",
  "example": {"input": "A ⊑ ∃r.X₀，Xᵢ ⊑ ∀r.(P ⊓ Xᵢ₊₁)，Xᵢ ⊑ ∀r.(Q ⊓ Xᵢ₊₁)，Xₙ ⊑ B，Σ = {A, B, P, Q, r}",
   "before": "n = 16：gm* 文件 11.2 MB；n = 18：44.8 MB、7.2 s、476 MB 内存",
   "after": "n = 18：2.0 KB、2.8 s；n = 30：3.2 KB，长度 3n + 3"}}})

add_after("unusable-conflicts", {"id": "role-isolation-blowups", "group": C["unusable-conflicts"]["group"],
 "title": "角色隔离与角色消去中的其他指数爆炸",
 "location": {"original": "main.py:352-355（对每个被遗忘的角色计算 D_Σ）；src/resolution.py（resolution：先做完概念消去再做 r-Res）",
              "new": "gemo/pipeline.py · traversalH.main（rolesInStarModule）；gemo/resolution.py · propagate_singleton_conflicts / useless_definers"},
 "error": "三种结果很小、计算却是指数的情况：(1) 角色在 cl_Σ(O) 中只出现在 ∀ 下时仍为它计算全部冲突，但 r-Rule 的两种形式都需要一个 ∃r 前提，这些冲突一个也用不上；(2) 在子超图中先做完全部概念消去才应用 r-Rule，单元素冲突 D ⊑ ⊥ 本来能立即让一大支子句塌缩，却先被展开成 2ⁿ 条子句；(3) 嵌套的全称冲突被全部枚举，尽管每次使用它都会把两个不兼容的外层 ∃ 定义符放进同一个尾部，结论必然被剪掉。",
 "severity": 3,
 "fix": "(1) 只为在 cl_Σ(O) 中有 ∃ 文字的被遗忘角色计算导出的冲突（子超图内部对内层角色的饱和不变）；(2) 概念消去过程中一旦得到单元素冲突 ¬D，立即对每个前提 C ⊔ ∃s.D 应用 r-Rule（得到的 C 包含该前提），再继续消去——加入的都是推论，最终饱和结果不变；(3) 扩展“不可用定义符”剪枝：若一个尾部集合不能导出，且它在每种可能的 r-Rule 用法下的父定义符集合都不可用，就直接剪掉（两个条件对超集封闭，论证写在代码中）。",
 "impact": {"text": "200 个随机用例的 gm 完全不变，gm* 只有一例少了一条冗余公理（等价）。r-Rule 在 A ⊑ ∃r.X₁ ⊔ … ⊔ ∃r.Xₙ、Bᵢ ⊑ ∀r.¬Xᵢ 上仍会生成 2ⁿ 个中间子句（有序消去缺少完全性证明，未改）。",
  "example": {"input": "第三轮 GPT 审计构造的三族本体（ri5、ri2、ri4，见 tests/test_regressions_alg.py）",
   "before": "ri5 n = 12：48.4 s；ri2 n = 12：> 120 s 超时；ri4 n = 12：50.9 s",
   "after": "ri5 n = 16：1.3 s；ri2 n = 16：1.7 s；ri4 n = 16：1.3 s，结果不变"}}})

add_after("role-isolation-blowups", {"id": "r-res-incremental", "group": C["unusable-conflicts"]["group"],
 "title": "角色隔离在链上为平方时间",
 "location": {"original": "src/resolution.py（r_Res：每轮重建全部冲突，并对整个超图做后向包含删除）", "new": "gemo/resolution.py · subH.r_Res（工作表）/ deleteRedundantEdges"},
 "error": "链 Aᵢ ⊑ ∃r.Aᵢ₊₁、Aₙ ⊑ ⊥ 每轮只新得到一个冲突，但每轮都重新处理所有已知冲突，并做一次全图的后向包含删除；冲突的极小化又两两比较大小相同的集合。n = 3000 时约 45–90 s。",
 "severity": 1,
 "fix": "r_Res 改为工作表：新冲突入队；出现一个能被某个已处理冲突使用的新角色子句（按定义符和按角色建索引）时，重新激活该冲突（只处理新冲突是不完全的）。后向包含删除推迟到最后（超图规模翻倍时才做一次中间删除）；极小化按集合大小递增处理，大小相同的集合不再比较。子超图直接记录到共享的 Horn 编码中，不再为每个角色深拷贝。",
 "impact": {"text": "多个不同角色组成的链上，每个角色仍要启动一次局部性模块的 JVM（约 0.33 s），未改。",
  "example": {"input": "Aᵢ ⊑ ∃r.Aᵢ₊₁（i < n），Aₙ ⊑ ⊥，Σ = {A₀}，n = 3000",
   "before": "44.7 s", "after": "12.8 s（其中 Python 部分 4.1 s，其余为 Java 写出 dm）"}}})

# ---------------------------------------------------------------- updates (incl. problems of intermediate versions)

upd("signature-file", append_fix="后续各行先按本体中实际存在的名字解析：只有完整的内置 IRI http://www.w3.org/2002/07/owl#Thing/#Nothing 总是常量，不带尖括号的简写 owl:Thing 只在本体中没有同名的类（后续行：角色）时才是常量（第三轮审计：名为 <owl:Thing> 的角色写在第 3 行时被当作常量丢弃，丢失 Σ-蕴涵）。")

upd("end-to-end", append_fix="第三轮审计后：- 也按标准输出所指文件的身份检查（gemo o.owl s.sig -o - >> o.owl 被拒绝）；输出文件先以不截断的方式打开，打开后再用 fstat 检查身份，然后才截断写入，避免检查与打开之间被替换成指向输入的链接；导入闭包的文档清单在快照开始时就原子地写出，file://localhost/… 等本地 URL 也能识别，无法判断的文档使清单“不完整”，此时（包括提前失败或超时）不覆盖任何已存在的文件；空字符串的输出参数是用法错误；向标准输出的写入处理部分写入，写失败后退出码为 1（不再因关闭时再次刷新而变成 120）。")

upd("timeouts", append_fix="设了 --timeout 时，写出结果也受时限约束（例如没有读者的命名管道不再永远阻塞，到时退出码为 3）；在启动 Java 子进程与登记它之间收到的 SIGTERM 推迟到登记完成后处理，不会留下未登记的 JVM。")

upd("dm-output", append_fix="第三轮审计后 dm 与 O 中的公理逐字相同：所有公理从快照的同一次读入中取出（匿名个体的共享关系保留；改名时也不再给匿名个体换编号）；读 dm 时不做换行转换（文字值中的 CR、CRLF 原样保留）；GemoTools 自己的写出器把单操作数的 ObjectIntersectionOf 等写成重复操作数，使读回后是同一个 OWL 对象（OWL API 自带的写出器会写成操作数本身，单操作数的 EquivalentClasses 等甚至整条丢失），需要 dm 时还把快照读回检查；不再自行生成 Declaration，只复制 O 中这些实体原有的声明（含注释）。Horn 编码的目标只取实际写出的 gm* 公理（不再包括被丢弃的重言式与重复公理），dm 不再含只为它们服务的公理。")

upd("duplicate-output", append_fix="第三轮：左右两边相同的复合公理（如 B ⊔ C ⊑ B ⊔ C）也识别为重言式；写出的公理与长度统计都由同一对表达式编号得到，代换后重复的操作数只写一次。")

upd("cd-blowup", append_fix="第三轮：D-Prop 得到的概念也以表达式节点（'$编号'）存放在超图中，不再立即渲染成字符串，被下一次包含删除去掉的分支从不展开（GPT 构造的族 n = 22：34 s、2.19 GB → 2.5 s、162 MB；n = 24 原为 MemoryError）。")

upd("dprop-order", append_fix="第三轮：角色消去之后、概念消去之前也做一次包含删除和未引用定义符的删除（A ⊑ ⊥ 加上 A ⊑ ∃r.Zᵢ、A ⊑ ∃s.Zᵢ、Z₁ ⊓ … ⊓ Zₙ ⊑ ⊥：n = 12 时 41.4 s、n = 14 超时 → n = 20 时 2.2 s）。")

upd("dp-order", append_fix="第三轮：代价只计“会被保留”的归结式（不是重言式、不重复、定义符可用、且没有被已有子句包含），在固定的工作量上限内精确计算；只有一正一负出现的名字走快速路径，代价不变时不再重复入堆（A ⊑ G ⊔ X₁ ⊔ … ⊔ Xₙ、Xᵢ ⊑ Pᵢ ⊓ Qᵢ、G ⊑ B ⊓ C ⊓ D、A ⊑ B ⊓ C ⊓ D：n = 12 时 80.4 s、n = 16 超时 → 2.1 s）。")

upd("r-rule-blowup", append_fix="第三轮：前瞻改为不动点过滤——必然出现的文字 M 加上某个候选后若已无望（重言式、定义符不可用或被包含），就删去该候选；删去候选只会扩大 M，因此反复进行直到稳定，某个位置没有候选时整条规则实例不产生结论；之后按可选候选数从少到多展开，不再保存每个后缀的文字集合。GPT 的两族本体：n = 16 时 240 s → 3.8 s；n = 24 时超时 → 2.4 s。")

upd("redundancy-timeout", append_fix="第三轮：后向包含删除改为按子句大小递增的一次扫描，每个保留的子句按其最稀有的文字建索引，大小相同或没有公共文字的子句对不再比较（原先 10 000 个单头子句时预算全部耗在不可能成功的比较上，冗余公理被保留）。",
    example={"input": "A ⊑ ∃r.X，A ⊑ P₁ ⊔ ∀r.¬X，A ⊑ P₁ ⊔ C，A ⊑ Pᵢ（i ≤ 10 000），Σ 含 C 与全部 Pᵢ",
             "before": "58.8 s，gm* 10 002 条（保留冗余的 A ⊑ P₁ ⊔ C）", "after": "24.7 s，gm* 10 001 条"})

upd("shared-definers", append_fix="第三轮：分组与定义子句的索引只建一次、增量维护；定义符依赖只保存直接父节点，“是否有祖先在被遗忘的角色之下”按签名记忆化计算，不再生成传递闭包（共享链上从平方降为线性）。")

upd("protege", fix=C["protege"]["fix"].replace("30 个单元测试", "40 个单元测试")
    + "第三轮：点击运行时就在界面线程上复制导入闭包中的公理（运行期间继续编辑不会混入）；导出不再用 saveOntology（生成的注释行在 IRI 含换行时破坏文件），改为逐条写出公理，单操作数构造重复操作数，读回与原公理完全相同；路径按文件系统解析（符号链接后的 .. 不再选错文件）；Python 解释器设置可以带参数和引号，相对路径相对于 Protégé 的工作目录；启动或导出失败也走唯一的终止转换；允许空签名。")

upd("tests", fix=C["tests"]["fix"]
    + "第三轮：dm 的比较允许匿名个体整体一致地改名（共享关系必须保持）；另查 dm 的全部公理（含声明、注释公理）都在 O 中；预言机的 JSON 只输出 ASCII，特殊字符不再使套件崩溃；run_suite 新增 --gm（检查 gm）与 --hard（生成含重复操作数、带 CR/制表符/U+2028 的注释、共享匿名个体、含构造子字样或空格的 IRI、类似 _D1/Er._D1 的名字以及导入的本体），LETHE 无结论的用例单独计数；用例目录按真实路径列出（不再当作通配模式）。")

# ---------------------------------------------------------------- statistics

fixed = [c for c in d["changes"] if c["severity"]]
s = d["stats"]
s["figures"] = [
 {"value": str(len(fixed)), "label": "处错误修复"},
 {"value": str(sum(1 for c in fixed if c["severity"] >= 4)), "label": "处为致命或严重（指数 4–5）"},
 {"value": str(len(d["changes"]) - len(fixed)), "label": "项新增功能"},
 {"value": "200 / 200", "label": "个随机本体全部通过（原代码 84）"},
]
s["footer"][0] = s["footer"][0].replace("修改后两组均为 100/100（含 dm）。",
    "修改后两组均为 100/100（检查 gm*、gm 与 dm）；另有 40 个专门构造的难例（--hard：特殊 IRI、注释、匿名个体、导入）全部通过。")
s["footer"][1] = ("审计：代码经过多轮 GPT-6.3-astra（推理强度 xhigh）静态审计，每轮按四个方面（角色隔离、定义符消去与输出、演绎模块、输入输出与插件）独立进行；"
                  "每条意见都先在代码上复现（给出输入、命令和修改前后的输出），确认后才修改，并加入回归测试（pytest 共 106 个，插件 40 个）。"
                  "第一轮 48 条、第二轮约 35 条、第三轮约 65 条意见全部复现；除两项注明的剩余复杂度外均已修复。")

json.dump(d, open(P, "w", encoding="utf-8"), ensure_ascii=False, indent=1)
print(len(d["changes"]), len(fixed))
