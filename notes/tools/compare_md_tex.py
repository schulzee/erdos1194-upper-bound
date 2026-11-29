#!/usr/bin/env python3
"""Compare exponent-gap.md with exponent-gap.tex.

Two tests, both independent of the parser of md2tex.py:
  1. the mathematics ($...$ and display blocks), in order, is the same text in both files;
  2. the sequence of words and numbers outside mathematics is the same in both files.
Usage:  python3 tools/compare_md_tex.py   (in the directory notes/).  Exit status 0 if equal.
"""
import re, sys, unicodedata

md = open("exponent-gap.md", encoding="utf8").read()
tex = open("exponent-gap.tex", encoding="utf8").read()

# ---- Markdown side
md = md[md.index("## 0."):]
md = re.sub(r"<!--.*?-->", "", md, flags=re.S)
md_math = []


def md_disp(m):
    md_math.append(m.group(1).strip())
    return " \x00 "


md = re.sub(r"```math\n(.*?)\n```", md_disp, md, flags=re.S)


def md_inl(m):
    md_math.append(m.group(1).strip())
    return " \x00 "


md = re.sub(r"\$([^$]*)\$", md_inl, md)
md = re.sub(r"^\|[-:| ]+\|\s*$", "", md, flags=re.M)
md = re.sub(r"^(#+) (\d+\.\d+ |\d+\. |[A-Z]\.\d+ |Appendix [A-Z]\. )?", "", md, flags=re.M)
md = re.sub(r"^\d+\. ", "", md, flags=re.M)
md = md.replace("∎", " ")
md = re.sub(r"^\*Proof\.\*", "", md, flags=re.M)  # the LaTeX file has a proof environment
md = "".join(c for c in unicodedata.normalize("NFKD", md) if not unicodedata.combining(c))
md = md.replace("ő", "o")

# ---- LaTeX side
tex = tex[tex.index("\\maketitle"):]
tex = tex[: tex.index("\\end{document}")]
tex_math = []


def t_disp(m):
    tex_math.append(m.group(1).strip())
    return " \x00 "


tex = re.sub(r"\\\[\n(.*?)\n\\\]", t_disp, tex, flags=re.S)


def t_inl(m):
    tex_math.append(m.group(1).strip())
    return " \x00 "


tex = re.sub(r"(?<!\\)\$([^$]*)(?<!\\)\$", t_inl, tex)
tex = re.sub(r"\\begin\{longtable\}\{.*\}", " ", tex)
tex = re.sub(r"\\setcounter\{section\}\{-1\}", " ", tex)
tex = re.sub(r"\\begin\{itemize\}\[[^\]]*\]", " ", tex)
tex = re.sub(r"\\(begin|end)\{[a-z*]+\}", " ", tex)
tex = re.sub(r"\\H\{o\}", "o", tex)
tex = re.sub(r"\\v\{S\}", "S", tex)
tex = re.sub(r"\\['\"]([a-zA-Z])", r"\1", tex)
tex = tex.replace("\\textbackslash{}", " ").replace("\\textasteriskcentered{}", " ")
tex = tex.replace("\\textless{}", " ").replace("\\textgreater{}", " ").replace("-{}", "-")
tex = re.sub(r"\\(textbf|emph|texttt|item|section\*?|subsection|hline|endhead|par|medskip|smallskip|noindent|small|url|dots|S|maketitle|raggedright|arraybackslash|appendix)\b", " ", tex)
tex = re.sub(r"\\([%&#_{}$])", r"\1", tex)

tok = lambda s: re.findall(r"[A-Za-z0-9]+", s.replace("\x00", " MATH "))
a, b = tok(md), tok(tex)
ok = True
if md_math != tex_math:
    ok = False
    for i, (x, y) in enumerate(zip(md_math, tex_math)):
        if x != y:
            print("mathematics differs at item", i, ":\n  md :", x[:120], "\n  tex:", y[:120])
            break
    print("number of mathematics items:", len(md_math), len(tex_math))
if a != b:
    ok = False
    for i, (x, y) in enumerate(zip(a, b)):
        if x != y:
            print("words differ at position", i, ":\n  md :", " ".join(a[max(0, i - 8): i + 8]), "\n  tex:", " ".join(b[max(0, i - 8): i + 8]))
            break
    print("number of words:", len(a), len(b))
print("mathematics items: %d; words and numbers outside mathematics: %d; equal: %s" % (len(md_math), len(a), ok))
sys.exit(0 if ok else 1)
