"""Fold the round-6 audit fixes into docs/changes.json (idempotent: reruns the round-5 script first)."""
import json, os, runpy
HERE = os.path.dirname(os.path.abspath(__file__))
runpy.run_path(os.path.join(HERE, "round5_changes.py"))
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


# ================================================================ io / oracle / plugin (round 6)

upd("end-to-end", append_fix="第六轮：标准错误是普通文件时，从程序启动起（参数解析之前）就先缓存诊断信息，只有确认它不是输入文档后才写出；其他情况下（导入闭包不完整、提前出错、用法错误、被信号终止）只在该文件启动时为空（2>log）时写出，否则丢弃（此前提前出错或超时时仍会把消息追加到导入的本体中）；导入文件被移动后仍按其身份防止标准错误写入；标准错误与结果共用管道或命名管道时为用法错误；新建的输出先写到同目录的私有临时文件，完成后用硬链接发布，从不替换别人此时创建的文件（此前失败清理可能删掉另一次运行刚写好的结果）；没有记录到身份的导入文档在所有平台上都使清单不完整（Windows 上此时不覆盖任何已存在的文件）；带时限时，可能阻塞的写出由后台线程完成，超时后放弃；诊断信息排队写出，不再占用发布结果的时间；关闭的标准错误（2>&-）不再使成功的运行以 1 退出；签名文件以非阻塞方式打开（命名管道不再永远阻塞）；--timeout 上限 10⁶ s。")

upd("tests", fix=C["tests"]["fix"]
    + "第六轮：时间戳规范化使用的替代标记从两个本体的全部文字中都不出现的候选中选取（此前把时间戳改写成标记文本本身的 dm 会被误判为相同，预言机假阳性）；匿名个体匹配增加按上下文多重集比较的可证明剪枝（GPT 的两族：25 s 无结论 → 0.6 s 有结论）；与区域设置有关的测试固定为 en-US。")

upd("protege", append_fix="第六轮：“另存为”也保护 jar: 导入所在的归档文件，无法定位的本地文档使其拒绝覆盖任何已有文件；确认覆盖前记录目标文件的状态，写出时状态改变则拒绝，新文件用硬链接发布（不会替换确认之后才出现的文件）；运行被中断时等子进程确实终止后才返回。")

# ================================================================ alg / output (round 6)

upd("quantifier-merge", append_fix="第六轮：第五轮的全局合并上限会让后面的表达式失去合并、输出重新变成指数级（GPT 构造的族 n = 20：gm* 629 万字符、716 MB）；改为每次构造请求各有预算 max(1000, 8 × 输入节点数)，总额外工作仍为多项式，完整的结果按操作数记忆化（同一族：长度 64，n = 24 时 76，3.5 s）。")

upd("redundant-output", append_fix="第六轮：(9) 重言式识别与写出时的包含比较都把限制沿嵌套的 ∃/∀ 链拆成“角色前缀 + 原子”的路径集合（∃r.(C ⊔ D) = ∃r.C ⊔ ∃r.D 递归应用，∀ 对偶），因此 ∃r.∃s.(P ⊔ Q) ⊑ ∃r.∃s.(P ⊔ Q ⊔ Z) 一类的包含、以及合并后才出现的 ∃r.X ⊔ ∀r.¬X 一类重言式也能识别（路径数过多时退回一层拆分，两种形式都精确；GPT 的两族：gm* 长度 3077、3080 → 空或 5，dm 24、23 → 0、1）。",
    append_text="第六轮后 setB 的 gm* 总长度 937 → 930、gm 997 → 983，setA 的 gm 1064 → 1057，hard40 的 gm* 176 → 164。")

upd("role-isolation-blowups", append_fix="第六轮：第五轮加入的固定上限过早放弃（128 次检验、递归深度 16），改为：前瞻对最大的两个位置总做完整的两两检验（其代价不超过消去这两个文字本身产生的子句数）；“无用定义符”的递归改用显式栈，去掉深度上限；角色隔离使用包含删除后的 STAR 模块中的定义符信息（只出现在被删除子句中的定义符不再被当作可用）；单元素冲突的规则 (a) 推广为“冲突中其余成员都有 ⊤ ⊑ ∀s.D′”的情形。GPT 的各族由超时降到 3 s 左右。")

upd("horn-premises", append_fix="第六轮：r-Rule 的部分结论只保存来自多候选位置的前提后缀，公共前提只存一份（m = n = 2000：峰值 35.5 MB → 3.3 MB）。")

# ================================================================ statistics

fixed = [c for c in d["changes"] if c["severity"]]
s = d["stats"]
s["figures"][0]["value"] = str(len(fixed))
s["figures"][1]["value"] = str(sum(1 for c in fixed if c["severity"] >= 4))
s["figures"][2]["value"] = str(len(d["changes"]) - len(fixed))

json.dump(d, open(P, "w", encoding="utf-8"), ensure_ascii=False, indent=1)
print(len(d["changes"]), len(fixed))
