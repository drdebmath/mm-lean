"""Explanations of Lean syntax, shown in a "?" box next to a piece of Lean code.

`syntax_box(code)` looks for the syntax that occurs in `code` (function application by a
space, dot notation, brackets around inputs, bounded quantifiers, …) and returns a
collapsible box that explains each one, with an example taken from the code itself.
"""
import html
import re

CSS = """
details.why{margin-top:8px}
details.why>summary{list-style:none;display:inline-flex;align-items:center;gap:6px;cursor:pointer;font-size:.84rem;color:var(--accent)}
details.why>summary::-webkit-details-marker{display:none}
details.why>summary .q{display:inline-grid;place-items:center;width:20px;height:20px;border-radius:50%;border:1.5px solid var(--accent);font-weight:700;font-size:.8rem;line-height:1}
details.why[open]>summary .q{background:var(--accent);color:var(--bg)}
.whybox{margin-top:8px;border:1px solid var(--line-strong);border-radius:var(--radius-sm);background:var(--accent-soft);padding:10px 14px;display:grid;gap:10px;font-size:.92rem}
.whybox b{display:block;margin-bottom:2px}
"""

GREEK = "α-ωΑ-Ω"
IDENT = rf"[A-Za-z_{GREEK}ℓ][\w'{GREEK}₀-₉ℓ]*"
KEYWORDS = {"fun", "def", "theorem", "lemma", "abbrev", "structure", "inductive", "class", "instance", "by",
            "exact", "rw", "rwa", "at", "in", "with", "if", "then", "else", "have", "obtain", "intro", "rintro",
            "refine", "apply", "simp", "simp_all", "use", "show", "from", "let", "match", "where", "open",
            "noncomputable", "private", "protected", "import", "namespace", "end", "variable", "rcases", "cases",
            "unfold", "calc", "omega", "linarith", "trivial", "decide", "constructor", "left", "right", "ext",
            "induction", "by_cases", "by_contra", "push_neg", "norm_num", "positivity", "specialize", "subst",
            "absurd", "contradiction", "aesop", "tauto", "first", "all_goals", "any_goals", "exists", "set_option",
            "axioms", "check", "print", "eval", "Prop", "Type", "using", "only", "fin_cases", "classical"}


def e(s):
    return html.escape(s, quote=False)


def c(s):
    return f"<code>{e(s)}</code>"


def strip(code):
    code = re.sub(r"/-[\s\S]*?-/", " ", code)
    code = re.sub(r"--[^\n]*", " ", code)
    return re.sub(r'"[^"\n]*"', '""', code)


def applications(code):
    """Function applications f x (y …) in the code, as lists of tokens."""
    out = []
    tok = rf"(?:{IDENT}(?:\.{IDENT}|\.\d)*|\d+)"
    for m in re.finditer(rf"(?<![\w.'{GREEK}])({tok})((?:[ \t]+{tok})+)(?![ \t]*[:,]|[\w'])", code):
        parts = [m.group(1)] + m.group(2).split()
        before = code[:m.start()].rstrip()
        if parts[0] in KEYWORDS or before.endswith(("∀", "∃", "∃!", "fun", "λ", "⟨", "|", "#check", "#print", "#eval", "@")):
            continue
        # drop trailing keywords (e.g. `h at`)
        while parts and parts[-1] in KEYWORDS:
            parts.pop()
        if len(parts) < 2 or any(p in KEYWORDS for p in parts):
            continue
        if re.fullmatch(r"\d+", parts[0]):
            continue
        out.append(parts)
    return out


def notes(code):
    s = strip(code)
    out = []
    apps = applications(s)
    apps.sort(key=lambda a: 0 if not a[0][0].isupper() else 1)
    if apps:
        f, x = apps[0][0], apps[0][1]
        text = (f"{c(f + ' ' + x)} means “{e(f)} applied to {e(x)}”, which school mathematics writes "
                f"{e(f)}({e(x)}). Lean writes applying a function with a <b>space</b> and no brackets, "
                "because it is used all the time.")
        multi = next((a for a in apps if len(a) >= 3), None)
        if multi:
            text += (f" With several arguments, {c(' '.join(multi))} means {c('(' + ' '.join(multi[:-1]) + ') ' + multi[-1])}: "
                     f"first {e(multi[0])} is applied to {e(multi[1])}, and the result is applied to the next argument. "
                     "This is how a function of several inputs works in Lean.")
        if f[0].isupper():
            text += (f" Here {c(f)} is applied to {c(x)}: types and statements can take inputs too, "
                     f"so {c(f + ' ' + x)} is a single thing, read “{e(f)} of {e(x)}”.")
        text += (" Brackets are only for grouping, and applying a function comes before every other operation: "
                 f"{c(f + ' ' + x + ' = …')} means {c('(' + f + ' ' + x + ') = …')}.")
        out.append(("Why is there a space between a function and its argument?", text))
    m_obj = None
    for m in re.finditer(rf"(\([^()]*\)|(?<![\w.]){IDENT})\.({IDENT}|\d)", s):
        head = m.group(1)
        if head.startswith("(") or head[0].islower() or re.match(rf"[{GREEK}]", head[0]):
            m_obj = m
            break
    if m_obj:
        head, name = m_obj.group(1), m_obj.group(2)
        if name.isdigit():
            out.append(("What does .1 or .2 mean?",
                        f"{c(head + '.' + name)} takes part {name} of {c(head)}. If {c(head)} is a proof of “A and B”, "
                        f"{c(head + '.1')} is the proof of A and {c(head + '.2')} the proof of B."))
        else:
            out.append(("What does the dot in " + c(head + "." + name) + " mean?",
                        f"{c(head + '.' + name)} is <b>dot notation</b>: Lean looks at the type of {c(head)} and uses the "
                        f"definition called {c(name)} that belongs to that type, with {c(head)} as its input. "
                        f"So it reads “{e(name)} of {e(head)}”. It saves writing the full name."))
    q = re.search(r"(?<![\w.])([A-Z][\w']*)\.([\w'.]+)", s)
    if q:
        out.append(("Why do some names contain dots, like " + c(q.group(0)) + "?",
                    f"{c(q.group(0))} is a <b>full name</b>: the name {c(q.group(2))} inside the group (namespace) "
                    f"{c(q.group(1))}. Libraries group related names this way, the way a file sits in a folder."))
    bm = re.search(rf"([({{⦃])\s*({IDENT}(?:\s+{IDENT})*)\s*:\s*([^(){{}}]+?)\s*([)}}⦄])", s)
    if bm:
        o_, names, ty, cl_ = bm.group(1), bm.group(2).strip(), bm.group(3).strip(), bm.group(4)
        out.append(("What does the colon in " + c(f"{o_}{names} : {ty}{cl_}") + " mean?",
                    f"A colon means “has type”. {c(f'{o_}{names} : {ty}{cl_}')} reads “{e(names)} {'are' if len(names.split()) > 1 else 'is'} "
                    f"of type {e(ty)}”. "
                    "Every input and every expression in Lean has a type, and Lean checks that they fit together."))
    if re.search(r"(?:def|theorem|lemma|abbrev|structure)\s+\S+[^:=]*[{\[⦃]", s) or re.match(r"\s*[{\[]", s):
        out.append(("Why three kinds of brackets around the inputs?",
                    c("( )") + " marks an input you give. " + c("{ }") + " marks an input Lean works out by itself from the "
                    "others (for example the type of the robots, once it knows the schedule). " + c("[ ]") + " marks a "
                    "requirement that Lean finds automatically, such as “the type is finite”."))
    bq = re.search(rf"([∀∃])\s*({IDENT})\s*(≥|>|≤|<|∈|∉|⊆|≠)\s*([^,]+),", s)
    if bq:
        q_, v, rel, rhs = bq.groups()
        conn = "→" if q_ == "∀" else "∧"
        r_ = rhs.strip()
        reading = (f"for every {e(v)} with {e(v)} {e(rel)} {e(r_)}, …" if q_ == "∀" else
                   f"there is some {e(v)} with {e(v)} {e(rel)} {e(r_)} such that …")
        out.append(("What does " + c(f"{q_} {v} {rel} {r_}, …") + " mean?",
                    f"It reads “{reading}”. It is a shorthand for {c(f'{q_} {v}, {v} {rel} {r_} {conn} …')}: "
                    "the condition on the variable is written right after it."))
    mb = re.search(rf"([∀∃])\s*((?:{IDENT}\s+)+{IDENT})\s*,", s)
    if mb:
        q_, vs = mb.group(1), mb.group(2).split()
        out.append(("What does " + c(f"{q_} {' '.join(vs)}, …") + " mean?",
                    f"Several variables at once: it is short for {c(' '.join(f'{q_} {v},' for v in vs) + ' …')}."))
    if re.search(r"\bfun\b", s):
        out.append(("What does " + c("fun x => …") + " mean?",
                    c("fun x => x + 1") + " is the function that sends " + c("x") + " to " + c("x + 1") +
                    ", without giving it a name. With several inputs, " + c("fun a b => …") + " takes them in order."))
    if "⟨" in s:
        out.append(("What are the angle brackets " + c("⟨ , ⟩") + "?",
                    c("⟨a, b⟩") + " puts pieces together into one object whose type Lean already knows: a record from "
                    "its fields, a proof of “A and B” from the two proofs, or a proof of “there is x such that P x” from "
                    "an x and a proof of P x. After " + c("obtain") + " or " + c("rintro") + ", the same brackets take "
                    "such an object apart and name its pieces."))
    if ":=" in s:
        out.append(("Why " + c(":=") + " and not " + c("=") + "?",
                    c(":=") + " <b>gives</b> a definition (or a proof): “is defined as”. " + c("=") + " <b>states</b> "
                    "that two things are equal, which may be true or false."))
    if re.search(r"\(\s*·", s):
        out.append(("What is the dot " + c("·") + " inside brackets?",
                    c("(· + v)") + " is a short way to write the function " + c("fun x => x + v") + ": the dot marks where "
                    "the input goes."))
    if "''" in s:
        out.append(("What does " + c("f '' S") + " mean?",
                    "The set of values of " + c("f") + " on the elements of " + c("S") + ", written f(S) in mathematics."))
    if "↑" in s:
        out.append(("What does " + c("↑") + " mean?",
                    "A conversion, for example from a natural number to a real number. Lean keeps different kinds of "
                    "numbers apart and shows where it converts one into another."))
    if re.search(r"#check\s+@", s):
        out.append(("Why the " + c("@") + "?",
                    "Normally Lean hides the inputs it can work out by itself (those in curly brackets). With " + c("@") +
                    " in front of a name, Lean shows all inputs."))
    if re.search(r"(^|\n)\s*#", s):
        out.append(("What do lines starting with " + c("#") + " do?",
                    "They are <b>commands</b> that ask Lean a question while it reads the file: " + c("#check") +
                    " asks for a type, " + c("#print") + " for a whole definition, " + c("#eval") + " computes a value, "
                    "and " + c("#print axioms") + " lists the axioms a proof uses. Each prints a message; none of them "
                    "adds anything to the project."))
    if "Type*" in s or re.search(r"Type u_\d", s):
        out.append(("What is " + c("Type*") + "?",
                    c("Type*") + " means “any type”. When Lean prints it back, it writes " + c("Type u_1") + ": "
                    + c("u_1") + " is a <i>universe level</i>, a technical device that keeps types of types consistent. "
                    "You can ignore it."))
    if re.search(r"\.\{u", s):
        out.append(("What is " + c(".{u_1}") + " after a name?",
                    "The definition works for types at any universe level, and " + c("u_1") + " names that level. "
                    "It is a technical detail; you can ignore it."))
    if "?_" in s:
        out.append(("What is " + c("?_") + "?",
                    "A hole left in a proof: Lean turns each " + c("?_") + " into a new goal, proved in the next steps."))
    if "<;>" in s:
        out.append(("What does " + c("<;>") + " do?",
                    c("a <;> b") + " runs step " + c("a") + ", then runs " + c("b") + " on every goal that " + c("a") + " produced."))
    if "![" in s:
        out.append(("What is " + c("![a, b, c]") + "?",
                    "A list of three values, one for each of the robots 0, 1 and 2. A configuration is written this way: "
                    + c("![sm x 0, sm x 1, fr x w 0]") + " puts robot 0 on node " + c("sm x 0") + ", and so on."))
    if "Finset.univ" in s:
        out.append(("What is " + c("Finset.univ") + "?",
                    "The finite set of <i>all</i> values of a type with finitely many values, for example all robots "
                    "(" + c("Fin 3") + ") or all nodes of the ring."))
    if re.search(r"\{\s*\d\s*(,\s*\d\s*)*\}", s):
        out.append(("What is " + c("{0}") + "?",
                    "A finite set, written by listing its elements: " + c("{0}") + " holds only 0, and "
                    + c("{0, 1}") + " holds 0 and 1. In a round of the scheduler it says which robots are activated."))
    if re.search(r"\brcases\b[^\n]*\|", s):
        out.append(("What does " + c("rcases h with h1 | h2") + " do?",
                    "It splits the proof into cases. If " + c("h") + " says “A or B”, the proof continues once assuming A "
                    "(called " + c("h1") + ") and once assuming B (" + c("h2") + ")."))
    if "fin_cases" in s:
        out.append(("What does " + c("fin_cases i") + " do?",
                    "A robot " + c("i") + " is one of 0, 1, 2, so " + c("fin_cases i") + " splits the proof into three "
                    "cases, one for each robot."))
    if "disch :=" in s:
        out.append(("What is " + c("simp (disch := norm_num) [...]") + "?",
                    c("simp") + " rewrites the goal with the listed facts until it is obviously true. Some facts only "
                    "apply under a side condition, such as two offsets being at most 6 apart; " + c("disch := norm_num")
                    + " tells " + c("simp") + " to check those side conditions by arithmetic."))
    if re.search(r"(^|\n)\s*(macro|syntax)\b", s):
        out.append(("What are " + c("macro") + " and " + c("syntax") + "?",
                    "They define a new tactic name as a shorthand for a longer list of steps. Here " + c("rnd E")
                    + " stands for: check one round in which the robots move by " + c("E") + "."))
    if re.search(r"(?<![\w?])_(?![\w])", s):
        out.append(("What does a lone " + c("_") + " mean?",
                    "A blank: “something here, which Lean can work out” (or, for an input, “an input that is not used”)."))
    return out


def syntax_box(code):
    ns = notes(code)
    if not ns:
        return ""
    body = "".join(f"<div><b>{t}</b>{h}</div>" for t, h in ns)
    return ("<details class=\"why\"><summary><span class=\"q\" aria-hidden=\"true\">?</span>"
            "Why is it written like this?</summary>"
            f"<div class=\"whybox\">{body}</div></details>")
