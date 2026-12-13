"""Fold the round-2 audit fixes into docs/changes.json (idempotent: rebuilds from a backup)."""
import json, os, shutil
HERE = os.path.dirname(os.path.abspath(__file__))
P = os.path.join(HERE, "changes.json")
B = os.path.join(HERE, "changes.round1.json")
if not os.path.exists(B):
    shutil.copy(P, B)
d = json.load(open(B, encoding="utf-8"))
C = {c["id"]: c for c in d["changes"]}

def upd(i, **kw):
    c = C[i]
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

upd("name-clash",
    title="类名、角色名与子句格式的记号冲突",
    new="gemo/api.py · take_snapshot / _check_clause_names；java/GemoTools.java · snapshot；gemo/hypergraph_ont.py · _ROLE_LITERAL",
    error="Ont2clauses 用同一种文本格式输出类名、它自己的定义符（_D1）和角色文字（Er._D1），子句内用“, ”分隔文字、一行一个子句。凡是与这种格式冲突的名字都会被误读：相对 IRI 为 _D1 或 Er._D1 的类与定义符/角色文字合并；IRI 中含“, ”的类或角色被拆成两个文字；含换行符的 IRI 使解析崩溃。结果不被 O 蕴涵、丢失 Σ-蕴涵，或出现无限递归、ValueError。",
    fix="规范化之前，GemoTools 读入本体一次，把所有“子句读取器不能原样读回”的类名和角色名（形如定义符或角色文字的类名，含换行、回车、“, ”或以空白结尾的名字；Java 与 Python 用完全相同的判定，包括 U+2028/U+2029/U+0085 等字符）改成新名字 PREFIX+N，其中 PREFIX 选成在本体的序列化文本与签名文件中都没有出现过的 urn:gemo:escaped:…，保证新名字与任何 IRI、文字值或签名中的名字都不相同。在改名后的副本上计算，gm*/gm 中的新名字换回原名，dm 由 Java 在 OWL 对象上结构化地改回原名。签名文件中的名字只按原名解析（用户写出内部新名字时视为未知名字并给出警告）。读入子句后再检查每个名字都是本体的类或角色。",
    text="只影响使用这类名字的本体（两轮独立复核的模糊测试与 GPT 审计发现），此类输入现在都能得到正确结果。",
    example={"input": "O = {A ⊑ ∃r.B, C ⊑ ∀r._D1, _D1 ⊑ F}，Σ = {A, C, F, r}；以及 O = {A ⊑ <urn:B, +Eurn:r._D5>}（类名中含“, ”）",
             "before": "A ⊑ ∃r.F（不被 O 蕴涵）；第二例 A ⊑ ∃r.⊤ ⊔ B（不被 O 蕴涵）",
             "after": "A ⊑ ∃r.⊤，C ⊑ ∀r.F；第二例为空（均经预言机检查：可靠、无丢失）"})

upd("signature-file",
    fix="按行切分（\\r\\n、\\n、\\r），只在 ASCII 空格、制表符处分词；名字可带 <>；第 1 行只当作概念名、第 2 行只当作角色名（与原型的格式一致，类型以本体的完整签名为准，含导入与声明），后续各行按本体的签名归类；不是本体中相应类型名字的一律忽略并报告；概念签名可以为空。HermiT 预言机与 Protégé 插件按同样的规则读签名。",
    example={"input": "O = {K ⊑ ∃r.B, B ⊑ L}，签名文件 “K L⏎r”（末尾无换行）；以及 O 中 P 既声明为角色、又作为类使用，签名第 2 行写 P",
             "before": "角色变成 ''，空结果（丢失 K ⊑ ∃r.L）；签名含 Zebra 时 KeyError: 'Zebra'；第二例（第一轮修改后的宽松读法）把 P 当作类，与预言机的签名不一致",
             "after": "K ⊑ ∃r.L；Zebra 被忽略并给出警告；第二例 P 只作为角色"})

upd("paths-workspace",
    fix="每次运行使用独立的临时工作目录（指定 --keep-workspace DIR 时也在 DIR 下新建 run-* 子目录，因此不会读到上一次的文件，也不会覆盖输入），不再缓存；输入路径先按文件系统解析一次（realpath），之后只用这个路径；本体及其导入闭包只读一次，写成私有的快照，规范化、拆分与 dm 都只读快照，所以运行中修改输入文件不会得到“混合版本”的结果；jar 路径相对于包；用 subprocess 调用 Java 并检查退出码。")

upd("timeouts",
    new="gemo/pipeline.py · GeMoTimeout；gemo/api.py · _with_deadline、ChildProcesses；gemo/cli.py（退出码 3、SIGTERM）",
    fix="超时抛出 GeMoTimeout，CLI 返回退出码 3 并且不写结果文件；--timeout 设定唯一的总时限，覆盖所有步骤（读签名、每次 Java 调用、dm 的计算，报告成功前再检查一次）；每次运行登记它启动的 Java 子进程，超时、出错或收到 SIGTERM 时先终止并回收这些子进程，再删除工作目录；去掉了原代码中各步骤固定的 600 秒限制（不设时限时也会在 600 秒后中断）。")

upd("redundant-output",
    error="三处与论文不符，都只让结果变大、不影响正确性：(1) 概念遗忘后，已经没有任何 Q r.D 的定义符 D，其子句 ¬D ⊔ C 没有被删除（论文 Def. 6 第 2 步删除它们），还挡住了 D-Prop；(2) Op1/Op2 之后没有再删除被包含的子句（Thm. 5 最后要求执行 Thm. 4 的步骤）；(3) 包含删除没有比较尾部为空的子句 ⊤ ⊑ C，特别是 ⊤ ⊑ ⊥ 不删除其他子句（论文 5.2 节正好提到这种情况）。",
    fix="遗忘之后反复删除未被引用的定义符的子句；Op1 之后、D-Prop 之前与之后都做包含删除和未引用定义符的删除，直到 D-Prop 不再消去定义符；包含删除也使用 ⊤ ⊑ C，前向与后向包含删除用同一条规则（只有角色隔离子超图中的 ⊤ ⊑ ⊥ 不作为包含者，否则会删掉要导出的 ¬D1 ⊔ … ⊔ ¬Dn）。尾部为空的子句只做一次极小化，再通过头部文字的索引与其他子句比较（第二轮审计发现原来的做法对每个节点重复 O(n²) 次比较，10 秒预算耗尽后冗余子句保留）。",
    text="gm*、gm 和 dm 更小，与论文一致。",
    example={"input": "O = {A ⊑ ∃r.B, B ⊑ ⊥}，Σ = {A, r}；以及 O = {⊤ ⊑ X, X ⊑ ⊥, A ⊑ B}，Σ = {A, B}",
             "before": "gm* = {A ⊑ ⊥, A ⊑ ∃r.⊤}；第二例 gm* = {⊤ ⊑ ⊥, A ⊑ B}，dm 含全部 3 条公理",
             "after": "gm* = {A ⊑ ⊥}；第二例 gm* = {⊤ ⊑ ⊥}，dm = {⊤ ⊑ X, X ⊑ ⊥}"})

upd("length-stats",
    error="长度按子串计数：一个文字中多次出现的 owl:Thing 只计 1 次，IRI 中含“owl:Thing”字样时又被多计；D-Prop 之后变成相同的两个限制在统计中计两次；definers_left 把已经不出现在任何子句中的孤立节点也算进去；插件状态栏读取了不存在的字段，从不显示 gm* 的大小。",
    fix="按记号计数：每个 <IRI> 计 1，IRI 之外的每个 owl:Thing/owl:Nothing 计 1；统计与写出的文件使用同一组规范化后的公理；definers_left 只数仍出现在子句中的定义符；插件读取 gm_star.clauses。",
    example={"input": "gm* = A ⊑ ∃r.(∃s.⊤ ⊓ ∃t.⊤)；以及 O = {A ⊑ ∃r.B ⊔ ∃r.C}，Σ = {A, r}", "before": "长度 5；第二例写出 A ⊑ ∃r.⊤，却报告长度 5", "after": "长度 6；第二例长度 3"})

upd("r-rule-blowup",
    fix="逐个前提构造部分结论，相同的部分结论合并，重言式立即剪掉；部分结论之间也只保留包含意义下极小的那些；新结论（包括部分结论）若被已有子句包含就不再加入（前向包含删除：加入更多前提只会增加文字，所以由它得到的所有结论都被同一子句包含，不影响完全性）。再加“前瞻”：每个尚未处理的前提位置上，所有候选子句共有的文字必然出现在每个完整结论中；部分结论加上这些文字后若已是重言式或被已有子句包含，就整组放弃（展开之前对整个规则实例也先检查一次）。另外，D_Σ 只为出现在 cl_Σ(O) 中的角色文字计算（论文 Def. 4(i)），不再枚举不可能用上的冲突集合。",
    example={"input": "随机本体 gen1/case11（15 个子句）；4 条公理的 slow4；GPT 第二轮构造的指数族：H ⊑ ∃r.F，Aᵢ ⊓ (Bᵢ ⊔ Cᵢ) ⊑ ∀r.Xᵢ，X₁ ⊓ … ⊓ Xₙ ⊑ ⊥，A₁ ⊓ … ⊓ Aₙ ⊑ ⊥",
             "before": "case11：> 300 s 超时；slow4：128–285 s；指数族（第一轮修改后）n = 15 时 20 s，n = 20 时 > 120 s",
             "after": "case11：0.4 s；slow4：约 2.5 s；指数族 n = 20 时 3.4 s，结果不变"})

upd("cd-blowup",
    new="gemo/hypergraph_ont.py · ExprTable / LazyCD / unfold_D；gemo/resolution.py · get_conjunct_tail_for_one_D",
    fix="unfold_D 改为非递归，只记录结构和长度；C_D 与 D-Prop 的概念都存成共享子表达式的有向无环图（ExprTable，长度在建节点时算好，只在写出时渲染需要的部分）。合取范式按“子集”提取公共析取项：先删除被包含的子句，再反复选出能节省最多长度的文字 L，把含 L 的那些子句写成 L ⊔ (其余部分的合取)（递归处理），其他子句不动——这是精确的布尔恒等式。dm 的匹配改用 C_D 的结构键，不再渲染字符串。",
    text="只改变 C_D 的写法（逻辑等价，HermiT 双向验证），结果长度从指数变为线性。第一轮的修改只提取“所有子句共有”的析取项，多一个独立的合取项就失效（第二轮 GPT 审计指出）。",
    example={"input": "A ⊑ ∃r.Cₙ，C₀ = X，Cᵢ₊₁ = S ⊓ ((P ⊓ Q) ⊔ ∃r.Cᵢ)，Σ 含全部名字",
             "before": "原代码在嵌套约 23 层时用 4.6 GB 内存；第一轮修改后 n = 20：gm* 文件 182 MB（长度 6 291 453），gm 1.64 GB，3.9 GB 内存；n = 25 MemoryError",
             "after": "n = 30：约 2.4 s、120 MB，gm* 长度 123（= 4n + 3），gm 长度 9485"})

upd("dm-output",
    new="gemo/deductive.py、gemo/api.py；java/GemoTools.java（split-normalise、write-module）",
    fix="把快照中的 O（含导入闭包）拆成单条公理，逐条标准化；追踪到的顶层子句按 C_D 的结构键（区分 owl:Thing 与名为 <owl:Thing> 的类等，每次运行独立的、非递归计算）映射回产生它的公理。只有追踪到的顶层子句需要公理：把定义符 D 读作 C_D 时，子句 ¬D ⊔ C 恒成立，所以 dm 的模型满足所有追踪到的子句及由它们推出的 gm*（不再沿共享定义符的父子句回溯，避免带入 STAR 模块之外的无关公理）。最后由 Java 取出选中的公理对象，结构化地改回原名并写出（注释、多行文字值原样保留），--deductive-module FILE 输出 dm ⊆ O。证明重构改为每个原子只保留一个最小代价的有根推导，内存线性。",
    text="论文的第三种输出现在可以得到，并由预言机检查 dm ⊆ O（逐字比较，含注释与导入闭包）且 dm 保留全部 Σ-蕴涵。")

upd("horn-search",
    new="gemo/horn_encoding.py · _justify / _leaves",
    error="每一步推导占用一层 Python 递归，长推导链会触发 RecursionError；失败的子搜索不缓存，最坏情况为指数时间；（第一轮的迭代版本）为每个原子保存完整的支持集合，长度为 n 的链需要 Θ(n²) 内存。",
    fix="改为广义 Dijkstra：每个原子只保存一个推导（证明树代价最小者，前提都先于结论得到证明，因此无环且有根），最后从目标原子反向遍历一次证明图得到用到的子句；不需要 dm 时完全跳过证明重构。",
    example={"input": "5000 步的推导链（tests/test_examples.py）；以及链 Aᵢ ⊑ ∃r.Aᵢ₊₁、Aₙ ⊑ ⊥，Σ = {A₀}",
             "before": "RecursionError；第一轮版本 n = 3000 时证明重构峰值 435 MB，Horn 编码在 n = 10 000 时 2.4 GB",
             "after": "立即得到结果；n = 3000 时 6.4 MB，n = 10 000 时 3.5 MB、0.25 s，dm 完全相同"})

upd("end-to-end",
    fix="gemo ONTOLOGY SIGNATURE [-o FILE] [--deductive-module FILE] [--general-module FILE] [--summary JSON] [--timeout S]；Python 中 compute_general_module(ontology, signature) 返回 GeMoResult。四个输出中任意一个可以写 - 表示标准输出（UTF-8 字节，至多一个）；输出不能与输入文件或其导入闭包中的文档相同（按文件身份比较，硬链接、符号链接也能识别）；摘要写入失败时退出码为 1。")

upd("protege",
    fix="Protégé 5.6 视图与菜单：从类层次/属性中选择 Σ（输入的短名字有歧义时提示而不猜测；写成 <IRI> 或含 :// 的名字只做精确查找），运行 GeMo，结果可作为新本体打开或另存。导出给 GeMo 的是活动本体及其导入闭包中原样的逻辑公理（含注释），所以 dm 中的公理与本体中完全相同。每次运行使用私有的工作与输出目录，所有路径先转为绝对路径，不删除任何不是自己创建的文件；运行状态只有一次原子转换（完成或取消），收集结果期间的取消也有效，被取消的运行不解析摘要；只有退出码为 0、摘要状态为 ok 且请求的文件都存在时才显示结果。30 个单元测试（含对真实 GeMo 的端到端测试）。")

upd("tests",
    fix="随机 ALC 本体生成器；HermiT 预言机检查可靠性（O ⊨ 结果）与抽样的 Σ-蕴涵（按需惰性生成、分层抽样，每次至多 8000 条；2000 个类时也只需约 2 s），能处理不一致的本体；dm 另检查 dm ⊆ O（逐字比较，含注释与两侧的导入闭包）；签名文件的读法与 GeMo 完全相同；LETHE 参考结果限时 120 s 且排在可靠检查之后。run_suite 总是运行本仓库中的 GeMo（并在结果中记录其路径），没有用例时报错，预言机的编译缓存按内容区分。pytest：论文 Example 1 与 Example 8，以及两轮审计的 60 余个回归测试。")

add_after("cd-blowup", {"id": "dp-order", "group": C["cd-blowup"]["group"], "title": "概念消去的顺序固定且忽略重言式",
 "location": {"original": "src/resolution.py:151（forget_new，按初始的正负出现次数之积一次性排序）", "new": "gemo/resolution.py · subH.eliminate_names / elimination_cost（forget_new 与 resolution 共用）"},
 "error": "Davis–Putnam 消去的顺序在开始时按“正出现次数 × 负出现次数”一次定下，之后不再更新，也不考虑归结式是否为重言式。先消去一个名字可能产生指数多条子句，而这些子句在消去另一个名字时又全部变成重言式消失。",
 "severity": 3,
 "fix": "动态选择下一个要消去的名字：在当前子句集中数“非重言式归结式”的个数（候选对超过 4096 时退回到次数之积），取最少者；只重新计算与刚消去的名字同在某个子句中的名字（堆加失效标记）。结果不变，只改变计算顺序。",
 "impact": {"text": "随机测试集的总用时不变（setA 354 s → 354 s），一个 200 条公理的大用例 102 s → 37 s。",
  "example": {"input": "A ⊑ G ⊔ X₁ ⊔ … ⊔ Xₙ，Xᵢ ⊑ Pᵢ，Xᵢ ⊑ Qᵢ，G ⊑ A ⊔ P₁，G ⊑ A ⊔ Q₁，G ⊑ A ⊔ P₂，Σ = {A, Pᵢ, Qᵢ}",
   "before": "n = 12：38.8 s；n = 14：> 300 s 超时（先生成 2ⁿ 条最终全部消失的子句）", "after": "n = 20：2.6 s，结果同为空模块"}}})

add_after("dp-order", {"id": "dprop-order", "group": C["cd-blowup"]["group"], "title": "D-Prop 展开已经被 Op1 结论包含的子句",
 "location": {"original": "main.py:420-421（D_ELim 之后直接 D_prop）", "new": "gemo/pipeline.py · traversalH.main（simplify 与 D-Prop 循环）"},
 "error": "Op1 得到的结论（例如 A ⊑ ⊥）往往包含掉另一整支子句，但包含删除在 Op2 之前不做，D-Prop 先把这支子句完全展开（两个角色交替的链会产生指数长的概念），算出长度后才删掉。",
 "severity": 3,
 "fix": "Op1 之后先做包含删除和未引用定义符的删除，再做 D-Prop；之后重复“删除 → D-Prop”直到不再消去定义符（每轮至少消去一个定义符，必然终止）。删除中间无用的长度统计。",
 "impact": {"text": "",
  "example": {"input": "A ⊑ ∃r.Z，Z ⊑ ⊥，A ⊑ ∃r.X₀，Xᵢ ⊑ ∃r.Xᵢ₊₁，Xᵢ ⊑ ∃s.Xᵢ₊₁，Xₙ ⊑ P，Σ = {A, P, r, s}",
   "before": "n = 22：9.9 s、1.8 GB；n = 24：4 GB 限制下 MemoryError", "after": "n = 24：3.6 s、176 MB，gm* = {A ⊑ ⊥}"}}})

add_after("dprop-order", {"id": "duplicate-output", "group": C["owl-rendering"]["group"], "title": "写出重复的公理与平凡的重言式",
 "location": {"original": "src/Hypergraph_ont.py:360（hypergraph2ont，每条超边写一条公理）", "new": "gemo/hypergraph_ont.py · output_key / output_edges / ExprTable.is_tautology"},
 "error": "去重在代换 C_D 之前进行：两个定义符的 C_D 相同时，两条不同的子句写成同一条公理，统计也计两次；¬D ⊔ X 代换后变成 X ⊑ X 这类重言式仍被写出；公理的写出顺序依赖 Python 的哈希种子。",
 "severity": 1,
 "fix": "按代换之后的结构键去重，每个键只写最短的一条；左边为 ⊥、右边为 ⊤、左右有公共的合取项/析取项或含互补概念的公理不写；按结构摘要排序写出，结果与哈希种子无关。超边与 dm 的出处不受影响。",
 "impact": {"text": "随机测试集中约 5% 的用例原先有重复的公理行。",
  "example": {"input": "O = {A ⊑ ∃s.B, B ⊑ ∃r.B}，Σ = {A, r, s}", "before": "B ⊑ ∃r.B 写两次，报告 3 条公理、长度 9", "after": "2 条公理、长度 6"}}})

add_after("extract-dr-module", {"id": "unusable-conflicts", "group": C["extract-dr-module"]["group"], "title": "角色隔离枚举指数多个不可用的冲突",
 "location": {"original": "src/resolution_over_hypergraph_no_preprocessing.py:34-90（extract_Dr、get_result：先饱和、最后才筛选）", "new": "gemo/resolution_over_hypergraph.py · extract_Dr；gemo/resolution.py · subH.unusable_definers / add_derived_clause"},
 "error": "论文 Def. 4(i) 只接受至多含一个“只出现在 ∃ 下”的定义符的冲突 D₁ ⊓ … ⊓ Dₙ ⊑ ⊥，但代码先在子超图中饱和出全部冲突，最后才丢弃不合格的。线性大小的输入可以有 2ⁿ 个互不包含、全部会被丢弃的冲突。",
 "severity": 3,
 "fix": "饱和过程中直接剪掉尾部定义符集合“不可用”的子句：子超图中负定义符只在作为 r-Rule 的冲突前提时整组被消耗（A-Rule 只在概念名上归结），所以一个子句的定义符会保留到它的所有后代中；不可用集合的超集也不可用，这些子句永远不会被接受，也不会包含可用的子句。剪枝前后被接受的冲突完全相同（论证写在代码中；嵌套角色的冲突仍保留，有回归测试）。",
 "impact": {"text": "",
  "example": {"input": "A ⊑ ∃r.Xᵢ，A ⊑ ∃r.Yᵢ，Xᵢ ⊑ Zᵢ，Yᵢ ⊑ Zᵢ（i = 1…n），Z₁ ⊓ … ⊓ Zₙ ⊑ ⊥，Σ = {A}",
   "before": "n = 12：52 s；n = 16：> 120 s 超时", "after": "n = 16：3.8 s，结果同为空模块"}}})


fixed = [c for c in d["changes"] if c["severity"]]
d["stats"] = {
 "lead": "GeMo 是 IJCAI 2023 论文《General Module Computation》的原型实现。原代码在大多数输入上崩溃、丢失 Σ-蕴涵或输出无法解析的 OWL。下面逐条列出所有改动：位置、原来的错误及错误指数、新的改动内容，以及用具体例子说明的影响。所有结果都由 HermiT 预言机检查，代码经过多轮 GPT-6.3-astra（最高推理强度）审计，每条审计意见都先复现、再修改。",
 "figures": [
  {"value": str(len(fixed)), "label": "处错误修复"},
  {"value": str(sum(1 for c in fixed if c["severity"] >= 4)), "label": "处为致命或严重（指数 4–5）"},
  {"value": str(len(d["changes"]) - len(fixed)), "label": "项新增功能"},
  {"value": "200 / 200", "label": "个随机本体全部通过（原代码 84）"},
 ],
 "chart_note": "两组共 200 个随机 ALC 本体（setA：100 个，完整 IRI；setB：100 个，短名字，名字以 A/E/D 开头以考验解析），每个用例由 HermiT 预言机检查 gm* 的可靠性与抽样的 Σ-蕴涵，修改后还检查 dm。",
 "bars": [
  {"label": "结果正确", "before": 84, "after": 200},
  {"label": "崩溃", "before": 94, "after": 0},
  {"label": "丢失 Σ-蕴涵", "before": 16, "after": 0},
  {"label": "输出无法解析", "before": 6, "after": 0},
 ],
 "footer": [
  "测试：两组随机本体（tests/gen_random.py，种子 1001 与 2002 --short-names）。原代码在每个用例的独立副本中运行；修改后的代码用 tests/run_suite.py --dm 运行。预言机 tests/oracle/GeMoOracle.java 用 HermiT 检查 O ⊨ 结果（可靠性）、抽样的 Σ-蕴涵是否保留（完全性，每例至多 8000 条），dm 还检查 dm ⊆ O（逐字比较）。setA：原代码 75 正确、7 崩溃、13 丢失 Σ-蕴涵、5 输出无法解析；setB：9 正确、87 崩溃、3 丢失、1 无法解析。修改后两组均为 100/100（含 dm）。",
  "审计：代码经过多轮 GPT-6.3-astra（推理强度 xhigh）静态审计，每轮按四个方面（角色隔离、定义符消去与输出、演绎模块、输入输出与插件）独立进行；每条意见都先在代码上复现（给出输入、命令和修改前后的输出），确认后才修改，并加入回归测试（pytest 共 60 余个）。第一轮 48 条意见、第二轮约 35 条意见全部复现并修复。",
  "本页按改动所在的模块分组；“原代码”的位置指 Docker 镜像 yh1997/demo_gemo 中的原型（main.py 与 src/），“新代码”的位置指仓库中的 gemo/ 包。审计中发现的、只存在于中间版本（从未出现在原代码中）的问题合并在对应条目的“新的改动内容”中说明。",
 ],
}

json.dump(d, open(P, "w", encoding="utf-8"), ensure_ascii=False, indent=1)
print(len(d["changes"]))
