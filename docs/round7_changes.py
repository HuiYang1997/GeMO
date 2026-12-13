"""Fold the round-7 audit fixes into docs/changes.json (idempotent: reruns the round-6 script first)."""
import json, os, runpy
HERE = os.path.dirname(os.path.abspath(__file__))
runpy.run_path(os.path.join(HERE, "round6_changes.py"))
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


# ================================================================ io / oracle / plugin (round 7)

upd("end-to-end", append_fix="第七轮：结果的写出统一为三步——先打开并检查所有目标（启动时不存在的目标一律写到同目录的私有临时文件，此时目标名必须仍然空闲），再写入全部内容，最后只有在全部成功且未超时的情况下，才用不替换的硬链接发布新文件（此前：运行期间别的程序创建的同名文件会被截断覆盖；一个输出失败时其他新文件已留下；超时后仍可能发布）；GeMo 自己的日志改用独立的处理器，不再经过宿主程序已有的日志处理器写入可能是输入文档的标准错误；启动时为空的标准错误文件在写出前再检查一次；诊断信息的队列不再阻塞，收到 SIGTERM 立即退出。")

upd("tests", fix=C["tests"]["fix"]
    + "第七轮：匿名个体匹配在枚举之前就对当前候选检查上下文多重集（52 s 无结论 → 0.57 s 有结论）。")

upd("protege", append_fix="第七轮：“另存为”不再覆盖任何已存在的文件（包括符号链接），需要换一个新文件名或先删除旧文件——无法保证被替换的正是用户确认过的那个文件，因此按作者的决定改为从不覆盖；新文件用硬链接或不替换的复制发布。")

# ================================================================ alg / output (round 7)

upd("redundant-output", append_fix="第七轮：第六轮的路径拆分按每个限制各自选择深度，不同深度的表示无法比较，反而漏掉了第五轮能发现的包含关系与重言式（第六轮引入的退化）；现在写出时先按第五轮的一层拆分比较，再对剩下的公理按路径比较（两遍都只删去被保留公理蕴涵的公理），重言式识别改为沿角色词的结构化遍历，不必选择拆分深度（GPT 的两族：gm* 长度 3078、3077 → 4、空，dm 13、12 → 1、0）。")

upd("quantifier-merge", append_fix="第七轮：同一请求中不同角色的合并各有预算（按操作数下的概念名数计算，与处理历史无关），记忆表只在一次请求内有效，子句按内容摘要排序；此前一个代价高的合并会耗尽其他角色的预算，且结果随处理顺序变化（GPT 的族 n = 10：gm* 132 MB → 585 字节；不同哈希种子与公理顺序下输出逐字节相同）。")

upd("role-isolation-blowups", append_fix="第七轮：前瞻在第一轮过滤的预算用完时不再直接放弃，最大两个位置的完整两两检验总会执行（m = 10：超时 → 4.0 s）。")

upd("horn-premises", append_fix="第七轮：“全称覆盖”提前传播也共享公共前提（m = n = 500：263 012 → 13 513 个前提引用）。")

add_after("minimal-dsets", {"id": "reproducible-dm", "group": C["minimal-dsets"]["group"],
 "title": "同一输入多次运行得到的 dm 不同",
 "location": {"original": "src/Horn_encoding.py（按集合迭代顺序记录与选择证明）；Ont2clauses 读入的本体文件",
              "new": "gemo/cli.py · _fixed_hash_seed；java/GemoTools.java · sorted；gemo/horn_encoding.py · _justify"},
 "error": "多个代价相同的证明之间如何取舍，取决于 Python 每个进程随机化的字符串哈希（集合与字典的迭代顺序）以及快照中公理的书写顺序（OWL API 的集合在每次 JVM 运行中顺序不同），因此同一输入多次运行得到的 dm 可能不同；每一个都是正确的演绎模块，但结果不可复现。",
 "severity": 2,
 "fix": "快照按公理的渲染文本排序写出；Horn 证明选择按排序后的前提集合进行；命令行在 POSIX 上若未设置 PYTHONHASHSEED，就在读入任何输入之前用同一解释器、同样的参数以 PYTHONHASHSEED=0 重新执行自身；Protégé 插件为子进程设置该变量。",
 "impact": {"text": "gm* 与 gm 本来就与运行无关；现在 dm 也逐字节可复现。Windows 上需要自行设置 PYTHONHASHSEED（插件已设置），Python API 使用解释器自身的种子。",
  "example": {"input": "setA/case43（6 条公理，Σ = {C0, C2}），连续运行 5 次",
   "before": "dm 分别为 2、3、4 条公理（3 种不同结果）", "after": "5 次结果逐字节相同；新测试连续运行 4 次比较 gm*、gm、dm"}}})

# ================================================================ statistics

fixed = [c for c in d["changes"] if c["severity"]]
s = d["stats"]
s["figures"][0]["value"] = str(len(fixed))
s["figures"][1]["value"] = str(sum(1 for c in fixed if c["severity"] >= 4))
s["figures"][2]["value"] = str(len(d["changes"]) - len(fixed))

json.dump(d, open(P, "w", encoding="utf-8"), ensure_ascii=False, indent=1)
print(len(d["changes"]), len(fixed))
