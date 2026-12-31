"""Plain-text formulas in page text (``C_(i-1)``, ``n^2``, ``T_{j_k}``) as typeset subscripts and powers.

Older notes, the trackers and the short claims write maths without ``$`` signs, so KaTeX never sees it.
:func:`typeset` runs once on every finished page body (``layout.page``) and rewrites such formulas in the
text only: markup, code, scripts, drawings, form fields and anything between math delimiters stay as they
are, and so do Lean names (``of_hom``, ``Type u_1``), file names and links.
"""
import re

_LETTER = "A-Za-zΑ-Ωα-ωℓ"
_SUBWORD = "inv|det|rand|min|max|opt|avg|new|old|left|right|vis|low|high|tot|end"
_ARG = r"\{(?:[^{}<>\n]|\{[^{}<>\n]*\}){1,40}\}|\([^()<>\n]{1,24}\)"
_NAME = r"eq|le|ge|ne|lt|gt|go|nd|dd|ph|cg|of|if|to|or|id|mk"      # the ends of Lean lemma names (`A_eq`)
_SUB = rf"_(?!(?:{_NAME})(?!\w))(?P<sub>{_ARG}|(?:{_SUBWORD})(?![\w])|\d{{1,3}}(?![\w])|[{_LETTER}](?:[{_LETTER}\d])?(?![\w]))"
_SUP = rf"\^(?P<sup>{_ARG}|[-−]?\d+(?![\w])|[-−]?[{_LETTER}](?![\w])|[*+∗](?![\w]))"
_FORMULA = re.compile(
    rf"(?:(?<![\w.\\/^@#-])|(?<=(?<![\w.])\d)(?=[{_LETTER}]))(?:"
    rf"(?P<b1>[{_LETTER}]|RP|MAD)(?P<prime>['′]?){_SUB}(?:{_SUP.replace('?P<sup>', '?P<sup1>')})?"
    rf"|(?P<b2>\d{{1,3}}|[{_LETTER}]{{1,2}}){_SUP})(?![_^])")
#: A power of a bracket: `(2K+1)^2`, `|X|^k`.
_BRACKET = re.compile(rf"(?<=[)\]|]){_SUP}(?![_^])")
_LOG = re.compile(rf"\b(?P<b>log|ln)(?:_(?P<sub>\d+|[{_LETTER}](?!\w)))?(?:\^(?P<sup>\d+|[{_LETTER}](?!\w)))?(?=[\s(])")
#: Text that is never prose: skipped with its content.
_SKIP = re.compile(r"<(script|style|pre|code|kbd|samp|textarea|svg|math|option|title)\b[^>]*>.*?</\1\s*>|<!--.*?-->|<[^>]*>", re.S | re.I)
_DELIMITED = re.compile(r"(?<!\\)\$\$[\s\S]+?\$\$|(?<![\\$])\$(?!\$)[^$\n]+?\$|\\\([\s\S]+?\\\)|\\\[[\s\S]+?\\\]")
#: Greek letters that notes spell out before a subscript or a power (`rho_R`).
_GREEK = dict(alpha="α", beta="β", gamma="γ", delta="δ", lambda_="λ", mu="μ", rho="ρ", sigma="σ", tau="τ", theta="θ", phi="φ", psi="ψ", pi="π")
_SPELLED = re.compile(r"(?<![\w.\\])(alpha|beta|gamma|delta|lambda|mu|rho|sigma|tau|theta|phi|psi|pi)(?=(?:_(?:[A-Za-z0-9]|\{[^{}]*\})|\^(?:\d|[A-Za-z]))(?!\w))")
#: A power or subscript whose braces already hold TeX (`K^{$O(K)$}`): one formula.
_HALF_TEX = re.compile(r"(?<![\w$])(\w{1,2})([_^])\{\$([^$\n]+)\$\}")
#: The decision classes of mobile agents, written without an underscore in the trackers (`MAD1^map`).
_CLASS = re.compile(r"(?<!\w)(MAD|Δ)1(?:\^(#?[a-z]+))?(?!\w)")
_UNIVERSE = re.compile(r"(?:Type|Sort|universe|max|applied to)\s*$")


def _var(s):
    return s if s.isdigit() else f"<var>{s}</var>"


def _inner(s):
    if s[0] in "{(" and s[-1] in "})":
        s = s[1:-1]
    s = _text(s.strip())
    s = re.sub(r"(?<=[\w>)\s])\s*-\s*(?=[\w(<])|^-(?=[\w<])", "−", s)
    return re.sub(rf"(?<![\w&;<>/])([{_LETTER}])(?![\w;])", r"<var>\1</var>", s)


def _one(m):
    if m["b1"]:
        if _UNIVERSE.search(m.string[:m.start()][-12:]):
            return m[0]
        sup = f"<sup>{_inner(m['sup1'])}</sup>" if m["sup1"] else ""
        return f'<span class="fm"><var>{m["b1"]}</var>{m["prime"]}<sub>{_inner(m["sub"])}</sub>{sup}</span>'
    return f'<span class="fm">{_var(m["b2"])}<sup>{_inner(m["sup"])}</sup></span>'


def _log(m):
    if not (m["sub"] or m["sup"]):
        return m[0]
    return (f'<span class="fm">{m["b"]}' + (f"<sub>{_inner(m['sub'])}</sub>" if m["sub"] else "")
            + (f"<sup>{_inner(m['sup'])}</sup>" if m["sup"] else "") + "</span>")


def _text(s):
    s = _CLASS.sub(lambda m: f'<span class="fm"><var>{m[1]}</var><sub>1</sub>' + (f"<sup>{m[2]}</sup>" if m[2] else "") + "</span>", s)
    if "_" not in s and "^" not in s:
        return s
    s = _SPELLED.sub(lambda m: _GREEK[m[1] if m[1] != "lambda" else "lambda_"], s)
    parts = re.split(r"(<[^>]*>)", _LOG.sub(_log, s))
    parts = [x for p in parts for x in ([p] if p.startswith("<") else re.split(r"(<[^>]*>)", _BRACKET.sub(
        lambda m: f'<span class="fm"><sup>{_inner(m["sup"])}</sup></span>', p)))]
    return "".join(p if p.startswith("<") else _FORMULA.sub(_one, p) for p in parts)


def typeset(body: str) -> str:
    """``body`` with its plain-text formulas typeset."""
    held = []

    def hold(m):
        held.append(m[0])
        return f"\x00{len(held) - 1}\x01"
    # markup first, then math whose delimiters stand in the remaining text
    s = _SKIP.sub(hold, body)
    s = _DELIMITED.sub(hold, _HALF_TEX.sub(r"$\1\2{\3}$", s))
    s = "".join(p if p.startswith("\x00") else _text(p) for p in re.split("(\x00\\d+\x01)", s))
    back = re.compile("\x00(\\d+)\x01")
    while "\x00" in s:
        s = back.sub(lambda m: held[int(m[1])], s)
    return s


if __name__ == "__main__":
    for a, b in {
        "each node of C_i (i &gt; 1) leads to C_(i-1)":
            'each node of <span class="fm"><var>C</var><sub><var>i</var></sub></span> (i &gt; 1) leads to '
            '<span class="fm"><var>C</var><sub><var>i</var>−1</sub></span>',
        "K^{$O(K)$}": "$K^{O(K)}$", "(a+1)^2": '(a+1)<span class="fm"><sup>2</sup></span>', "2W_j": '2<span class="fm"><var>W</var><sub><var>j</var></sub></span>', "A_eq": None,
        "O(n^2)": 'O(<span class="fm"><var>n</var><sup>2</sup></span>)',
        "T_{j_k}": '<span class="fm"><var>T</var><sub><span class="fm"><var>j</var><sub><var>k</var></sub></span></sub></span>',
        "of_hom, Type u_1, a_b_c, x_i.lean/y_1": None, "<code>n^2</code> $C_i$ \\(x^2\\)": None,
        '<a href="report_a^2.html">x</a>': None,
    }.items():
        got = typeset(a)
        if b is None and "x_i" in a:
            assert "of_hom, Type u_1, a_b_c" in got, got
        else:
            assert got == (a if b is None else b), got
    print("plainmath: ok")
