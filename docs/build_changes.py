"""Build docs/changes.html and docs/CHANGES.md from docs/changes.json.

usage: python docs/build_changes.py
"""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))


def main():
    with open(os.path.join(HERE, "changes.json"), encoding="utf-8") as f:
        data = json.load(f)

    # web page: the data is embedded as JSON (</ is escaped so it cannot end the script)
    with open(os.path.join(HERE, "changes_template.html"), encoding="utf-8") as f:
        page = f.read()
    blob = json.dumps(data, ensure_ascii=False).replace("</", "<\\/")
    with open(os.path.join(HERE, "changes.html"), "w", encoding="utf-8") as f:
        f.write(page.replace("/*DATA*/null", blob))

    # Markdown version
    scale = {l["level"]: l for l in data["scale"]}
    out = ["# GeMo 修改总结", "", data["stats"]["lead"], "", "## 错误指数", ""]
    out += [f"- **{l['level']} · {l['name']}**：{l['desc']}" for l in data["scale"]]
    group = None
    for c in data["changes"]:
        if c["group"] != group:
            group = c["group"]
            out += ["", f"## {group}"]
        sev = "新增" if c["severity"] is None else f"错误指数 {c['severity']}（{scale[c['severity']]['name']}）"
        out += ["", f"### {c['title']}", "", f"- **{sev}**",
                f"- **改动位置**：原代码 `{c['location']['original']}` → 新代码 `{c['location']['new']}`"]
        if c["error"]:
            out.append(f"- **原来的错误**：{c['error']}")
        out.append(f"- **{'新的改动' if c['error'] else '内容'}**：{c['fix']}")
        imp = c.get("impact") or {}
        if imp.get("text"):
            out.append(f"- **影响**：{imp['text']}")
        ex = imp.get("example")
        if ex:
            out += [f"  - 输入：{ex['input']}", f"  - 修改前：{ex['before']}", f"  - 修改后：{ex['after']}"]
    out += ["", "## 验证", ""] + [f"- {p}" for p in data["stats"]["footer"]]
    with open(os.path.join(HERE, "CHANGES.md"), "w", encoding="utf-8") as f:
        f.write("\n".join(out) + "\n")


if __name__ == "__main__":
    main()
