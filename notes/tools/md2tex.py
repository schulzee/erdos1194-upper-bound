#!/usr/bin/env python3
"""Generate exponent-gap.tex from exponent-gap.md.

The Markdown file is the reference text. This program makes the LaTeX file from it, so
that the two files have the same content. Mathematics ($...$ and ```math blocks) is
copied without change. Usage:  python3 tools/md2tex.py  (in the directory notes/).
"""
import re, sys

SRC, DST = "exponent-gap.md", "exponent-gap.tex"

PREAMBLE = r"""% Notes on the exponent gap in Erdos problem 1194.
% GENERATED from exponent-gap.md by tools/md2tex.py. Do not edit; edit the .md file.
% Compile: tectonic exponent-gap.tex
\documentclass[11pt]{amsart}
\usepackage[T1]{fontenc}
\usepackage{amsmath,amssymb,amsthm}
\usepackage[margin=1.1in]{geometry}
\usepackage{enumitem}
\usepackage{array}
\usepackage{longtable}
\usepackage[hidelinks]{hyperref}
\hypersetup{pdfauthor={AI-generated},pdftitle={Notes on the exponent gap in Erdos problem 1194}}
\emergencystretch=3em
\raggedbottom
\newenvironment{stmt}[1]{\par\medskip\noindent\textbf{#1}\ \itshape\ignorespaces}{\par\smallskip}
\newenvironment{note}{\par\medskip\noindent\begin{center}\begin{tabular}{|p{0.92\textwidth}|}\hline}{\\\hline\end{tabular}\end{center}\medskip}
\begin{document}
"""

ACC = {"é": r"\'e", "ő": r"\H{o}", "ó": r"\'o", "ö": r'\"o', "á": r"\'a", "ý": r"\'y", "Š": r"\v{S}", "ü": r'\"u',
       "–": "--", "“": "``", "”": "''", "’": "'", "…": r"\dots{}", "§": r"\S{}"}
ITALIC = ("Theorem", "Lemma", "Proposition", "Corollary")
UPRIGHT = ("Remark", "Definition", "Hypothesis")
STMT = re.compile(r"^\*\*((?:%s) \d+\.\d+(?: \(.*\))?\.)\*\*\s*$" % "|".join(ITALIC + UPRIGHT))


def esc_text(s):
    for a, b in ACC.items():
        s = s.replace(a, b)
    s = re.sub(r"<(https?://[^>]+)>", lambda m: "\x00URL" + m.group(1) + "\x01", s)
    for ch in "%&#_":
        s = s.replace(ch, "\\" + ch)
    s = re.sub("\x00URL(.*?)\x01", lambda m: r"\url{" + m.group(1).replace("\\_", "_").replace("\\%", "%").replace("\\#", "#").replace("\\&", "&") + "}", s)
    bad = [c for c in s if ord(c) > 127]
    if bad:
        sys.exit("non-ASCII character in text: %r in %r" % (bad[0], s[:80]))
    return s


def esc_code(s):
    out = ""
    for ch in s:
        if ch in "%&#_{}$":
            out += "\\" + ch
        elif ch == "\\":
            out += r"\textbackslash{}"
        elif ch == "^":
            out += r"\textasciicircum{}"
        elif ch == "~":
            out += r"\textasciitilde{}"
        elif ch == "*":
            out += r"\textasteriskcentered{}"
        elif ch == "<":
            out += r"\textless{}"
        elif ch == ">":
            out += r"\textgreater{}"
        elif ch == "-":
            out += r"-{}"
        else:
            out += ch
    return r"\texttt{" + out + "}"


def inline(s, state=None):
    """Convert one block of Markdown inline text. Math and code are kept apart."""
    st = state if state is not None else {"b": False, "i": False}
    out = []
    for tok in re.split(r"(\$[^$]*\$|`[^`]*`)", s):
        if tok.startswith("$") and tok.endswith("$") and len(tok) >= 2:
            out.append(tok)
        elif tok.startswith("`") and tok.endswith("`") and len(tok) >= 2:
            out.append(esc_code(tok[1:-1]))
        else:
            for part in re.split(r"(\*\*|\*)", tok):
                if part == "**":
                    out.append("}" if st["b"] else r"\textbf{")
                    st["b"] = not st["b"]
                elif part == "*":
                    out.append("}" if st["i"] else r"\emph{")
                    st["i"] = not st["i"]
                else:
                    out.append(esc_text(part))
    if state is None and (st["b"] or st["i"]):
        sys.exit("unbalanced emphasis in: " + s[:100])
    return "".join(out)


def table(lines, cols):
    rows = [[c.strip() for c in l.strip().strip("|").split("|")] for l in lines]
    head, body = rows[0], rows[2:]
    n = len(head)
    if cols is None:
        aligns = [c for c in lines[1].strip().strip("|").split("|")]
        cols = "|" + "|".join("r" if a.strip().endswith(":") else "l" for a in aligns) + "|"
    wide = "p{" in cols
    cols = cols.replace("p{", ">{\\raggedright\\arraybackslash}p{")
    out = ["{\\small", "\\begin{longtable}{%s}" % cols, "\\hline"]
    out.append(" & ".join(inline(c) for c in head) + r" \\")
    out.append("\\hline\\endhead")
    for k, r in enumerate(body):
        if len(r) != n:
            sys.exit("bad table row: %r" % r)
        out.append(" & ".join(inline(c) for c in r) + r" \\" + ("\\hline" if wide and k < len(body) - 1 else ""))
    out += ["\\hline", "\\end{longtable}", "}"]
    return "\n".join(out)


def convert(md):
    lines = md.split("\n")
    out = [PREAMBLE]
    i, n = 0, len(lines)
    open_env = None      # "stmt" while an italic statement is open
    in_proof = False
    in_refs = False
    cols = None
    title_done = False

    def close_stmt():
        nonlocal open_env
        if open_env:
            out.append("\\end{%s}\n" % open_env)
            open_env = None

    while i < n:
        l = lines[i]
        if not l.strip():
            i += 1
            continue
        m = re.match(r"^<!--\s*(.*?)\s*-->\s*$", l)
        if m:
            c = m.group(1)
            if c.startswith("tex-cols:"):
                cols = c[len("tex-cols:"):].strip()
            elif c == "end":
                close_stmt()
            i += 1
            continue
        if l.startswith("# "):
            out.append("\\title{%s}" % inline(l[2:]))
            i += 1
            continue
        if not title_done:
            if l.startswith("## "):
                title_done = True
                out.append("\\maketitle\n")
            else:
                if l.startswith("AI-generated"):
                    mm = re.match(r"^(.*)\. (\d{4}-\d\d-\d\d)\.$", l)
                    out.append("\\author{%s}\n\\date{%s}" % (inline(mm.group(1)), mm.group(2)))
                i += 1
                continue
        if l.startswith("## "):
            close_stmt()
            t = l[3:]
            if t == "References":
                in_refs = True
                out.append("\\section*{References}\n\\begin{itemize}[leftmargin=4em,labelsep=0.6em]")
            elif t.startswith("Appendix "):
                out.append("\\appendix\n\\section{%s}\n" % inline(re.sub(r"^Appendix [A-Z]\. ", "", t)))
            else:
                if t.startswith("0. "):
                    out.append("\\setcounter{section}{-1}")
                out.append("\\section{%s}\n" % inline(re.sub(r"^\d+\. ", "", t)))
            i += 1
            continue
        if l.startswith("### "):
            close_stmt()
            out.append("\\subsection{%s}\n" % inline(re.sub(r"^(\d+|[A-Z])\.\d+ ", "", l[4:])))
            i += 1
            continue
        if l.startswith("```math"):
            j = i + 1
            body = []
            while lines[j].strip() != "```":
                body.append(lines[j])
                j += 1
            out.append("\\[\n" + "\n".join(body) + "\n\\]")
            i = j + 1
            continue
        if l.startswith("|"):
            j = i
            while j < n and lines[j].startswith("|"):
                j += 1
            out.append(table(lines[i:j], cols) + "\n")
            cols = None
            i = j
            continue
        if l.startswith("> "):
            close_stmt()
            out.append("\\begin{note}\n" + inline(l[2:]) + "\n\\end{note}\n")
            i += 1
            continue
        if in_refs and l.startswith("- **["):
            mm = re.match(r"^- \*\*\[(\w+)\]\*\* (.*)$", l)
            out.append("\\item[{[%s]}] %s" % (mm.group(1), inline(mm.group(2))))
            i += 1
            continue
        if re.match(r"^(- |\d+\. )", l):
            ordered = not l.startswith("- ")
            env = "enumerate" if ordered else "itemize"
            out.append("\\begin{%s}" % env)
            while i < n and re.match(r"^(- |\d+\. )", lines[i]):
                t = re.sub(r"^(- |\d+\. )", "", lines[i])
                mm = re.match(r"^(\((?:[ivx]+|[a-z]|\d)\)) (.*)$", t)
                if mm and not ordered:
                    out.append("\\item[%s] %s" % (mm.group(1), inline(mm.group(2))))
                else:
                    out.append("\\item " + inline(t))
                i += 1
            out.append("\\end{%s}\n" % env)
            continue
        m = STMT.match(l)
        if m:
            close_stmt()
            head = m.group(1)
            kind = head.split(" ")[0]
            env = "stmt" if kind in ITALIC else "ustmt"
            out.append("\\begin{%s}{%s}" % (env, inline(head)))
            if env == "stmt":
                open_env = env
            else:
                # an upright statement needs no end: the text continues as normal text
                out[-1] = "\\par\\medskip\\noindent\\textbf{%s}\\ " % inline(head)
            i += 1
            continue
        # ordinary paragraph: gather lines up to a blank line or a special line
        j = i
        para = []
        while j < n and lines[j].strip() and not re.match(r"^(```|\||> |## |### |- |\d+\. |<!--)", lines[j]) and not STMT.match(lines[j]):
            para.append(lines[j])
            j += 1
        text = "\n".join(para)
        if re.match(r"^\*(Proof|Check|Source and check|History and check)\b", text):
            close_stmt()
        if text.startswith("*Proof.*"):
            in_proof = True
            out.append("\\begin{proof}")
            text = text[len("*Proof.*"):].lstrip()
        endproof = False
        if in_proof and text.rstrip().endswith("∎"):
            text = text.rstrip()[:-1].rstrip()
            endproof = True
        if text:
            out.append(inline(text) + "\n")
        if endproof:
            out.append("\\end{proof}\n")
            in_proof = False
        i = j
    close_stmt()
    if in_refs:
        out.append("\\end{itemize}")
    if in_proof:
        sys.exit("a proof has no end mark")
    out.append("\n\\end{document}\n")
    return "\n".join(out)


if __name__ == "__main__":
    md = open(SRC, encoding="utf8").read()
    open(DST, "w", encoding="utf8").write(convert(md))
    print("wrote", DST)
