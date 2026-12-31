"""Build the open-problem index from the survey and the new-results ledger."""

from collections import defaultdict
from pathlib import Path

import layout
import progressdata as ledger
from sitelib import HERE, esc, mdi, problem_link


SITE = Path(HERE)

def research_results(problems):
    cards = {"SOLVED": [], "PARTLY": []}
    lean_labels = {"FORMALISED": "Formalised in Lean", "PARTLY": "Partly formalised in Lean",
                   "NONE": "No Lean formalisation"}
    for result, family, report, status, lean, files in ledger.new_results():
        report_page = f"report-{Path(report.strip('`')).stem}.html"
        title = mdi(result)
        if (SITE / report_page).is_file():
            title = f'<a href="{esc(report_page)}">{title}</a>'
        family_name = problems.get(family, {}).get("name", family)
        details = f'<a href="{esc(problem_link(family))}">{esc(family_name)}</a>'
        if files:
            details += f' · {ledger.md_inline(files)}'
        cards[status].append(
            f'<li><strong>{title}</strong><br><span class="muted">{details}</span><br>'
            f'<span class="badge {"lean" if lean == "FORMALISED" else "partial" if lean == "PARTLY" else ""}">'
            f'{lean_labels[lean]}</span></li>'
        )
    return "".join(
        f'<section><h2>{title}</h2><ul class="open-result-list">{"".join(cards[status])}</ul></section>'
        for status, title in (("SOLVED", "Solved in research reports"), ("PARTLY", "Partial results"))
        if cards[status]
    )


def survey_questions(problems):
    families = defaultdict(list)
    counts = defaultdict(int)
    proved = []
    for family, problem in sorted(problems.items(), key=lambda item: item[1]["name"].casefold()):
        variants = [v for v in problem["variants"] if v.get("open")]
        if not variants:
            continue
        statuses = ledger.family_rows(family)
        model = problem.get("model") or "unassigned"
        groups = []
        for variant in variants:
            variant_id = variant["id"]
            questions = []
            for index, question in enumerate(variant["open"]):
                counts[model] += 1
                row = f'open_{variant_id.replace("-", "_")}_{family.replace("-", "_")}_{index}'
                title = mdi(question if isinstance(question, str) else question["text"])
                badge = ""
                if statuses.get(row) == "proved":
                    link = f"statements/{family}/{variant_id}.html#{row}"
                    proved.append(f'<li><a href="{esc(link)}">{title}</a></li>')
                    badge = f' <a class="badge lean" href="{esc(link)}">Proved in Lean</a>'
                questions.append(f"<li>{title}{badge}</li>")
            link = problem_link(family, variant_id)
            groups.append(f'<h4><a href="{esc(link)}">{esc(variant.get("name") or variant_id)}</a></h4>'
                          f'<ul>{"".join(questions)}</ul>')
        families[model].append(f'<details><summary>{esc(problem["name"])}</summary>{"".join(groups)}</details>')
    model_names = ledger.survey_models()
    model_order = [*ledger.MODEL_ORDER, *sorted(families.keys() - set(ledger.MODEL_ORDER))]
    sections = []
    for model in model_order:
        if model not in families:
            continue
        name = model_names.get(model, {}).get("name", "Unassigned model" if model == "unassigned" else model)
        sections.append(f'<section id="{esc(model)}"><h3>{esc(name)} ({counts[model]})</h3>'
                        f'{"".join(families[model])}</section>')
    proved_section = (f'<section><h2>Survey questions proved in Lean</h2><ul>{"".join(proved)}</ul></section>'
                      if proved else "")
    return proved_section, (f'<section><h2>Questions from the survey ({sum(counts.values())})</h2>'
                            f'{"".join(sections)}</section>')


def main():
    problems = ledger.survey_problems()
    proved, questions = survey_questions(problems)
    body = (
        '<h1>Open Problems</h1><p class="lede">Solved questions, partial results, and open problems '
        'recorded in the Mobility Matters survey.</p>'
        + proved + research_results(problems) + questions
    )
    css = "<style>.open-result-list li { margin-block: .9rem; } details h4 { margin-block: 1rem .4rem; }</style>"
    return layout.page("Open Problems", body, active="open-problems", head_extra=css)


if __name__ == "__main__":
    (SITE / "open-problems.html").write_text(main(), encoding="utf-8")
