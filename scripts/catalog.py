"""Create solution folders and maintain the Markdown catalog. Standard library only."""

import argparse
import json
import re
from datetime import date
from pathlib import Path
from urllib.parse import urlsplit

ROOT = Path(__file__).resolve().parents[1]
SOLUTIONS = ROOT / "solutions"
START, END = "<!-- catalog:start -->", "<!-- catalog:end -->"
FIELDS = {
    "title",
    "field",
    "added",
    "solver_model",
    "source",
    "locator",
    "outcome",
    "summary",
    "proof",
    "verification",
    "lean",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_slug(slug):
    require(
        re.fullmatch(r"[a-z0-9]+(?:-[a-z0-9]+)*", slug),
        f"Invalid slug {slug!r}. Use lowercase letters, digits and single hyphens.",
    )


def create(slug):
    check_slug(slug)
    folder = SOLUTIONS / slug
    folder.mkdir(exist_ok=False)
    info = {
        "title": "TODO",
        "field": "TODO",
        "added": date.today().isoformat(),
        "solver_model": "TODO",
        "source": "TODO",
        "locator": "TODO",
        "outcome": "TODO",
        "summary": "TODO",
        "proof": f"solutions/{slug}/PROOF.md",
        "verification": f"solutions/{slug}/VERIFICATION.md",
        "lean": None,
    }
    (folder / "result.json").write_text(
        json.dumps(info, indent=2) + "\n", encoding="utf-8"
    )
    pages = {
        "README.md": """[← All solutions](../../README.md) · [Proof](PROOF.md) · [Checks](VERIFICATION.md)

# TODO Title

## Original question

TODO Give authors, versioned link, locator, definitions and exact quantifiers.

## Resolution

TODO State the result and explain the decisive step.

## Attribution and prior work

TODO Credit contributors and tools accurately. Cite relevant earlier results.
""",
        "PROOF.md": "# Proof\n\nTODO Give the complete argument or checkable counterexample.\n",
        "VERIFICATION.md": """# Verification

TODO Document what was checked, by whom or by which tool, and what remains unchecked.
Include versions, working directory, commands and actual results where applicable.
""",
    }
    for name, body in pages.items():
        (folder / name).write_text(body, encoding="utf-8")
    print(f"Created {folder.relative_to(ROOT)}. Complete all TODOs before indexing.")


def artifact(path, folder):
    require(
        isinstance(path, str) and re.fullmatch(r"[A-Za-z0-9_./-]+", path),
        f"Invalid file path in {folder.name}",
    )
    file = ROOT / path
    require(
        not Path(path).is_absolute()
        and ".." not in Path(path).parts
        and file.resolve().is_relative_to(folder)
        and file.is_file()
        and file.stat().st_size > 0,
        f"Missing, empty or misplaced file {path}",
    )
    if file.suffix.lower() == ".md":
        body = file.read_text(encoding="utf-8")
        require(body.strip() and "TODO" not in body, f"Unfinished page {path}")


def render():
    entries = []
    seen = set()
    for folder in sorted(SOLUTIONS.iterdir()):
        if not folder.is_dir():
            continue
        check_slug(folder.name)
        require(not folder.is_symlink(), f"Linked directory {folder}")
        record = folder / "result.json"
        require(not record.is_symlink(), f"Linked metadata file {record}")
        data = json.loads(record.read_text(encoding="utf-8"))
        require(
            isinstance(data, dict) and set(data) == FIELDS, f"Bad fields in {record}"
        )
        for key in FIELDS - {"lean"}:
            text = data[key]
            require(
                isinstance(text, str)
                and text.strip()
                and "TODO" not in text
                and not re.search(r"[\r\n|<>\[\]]", text),
                f"Invalid {key} in {record}",
            )
        require(data["outcome"] in ("Proved", "Disproved"), f"Bad outcome in {record}")
        require(
            date.fromisoformat(data["added"]).isoformat() == data["added"],
            f"Use YYYY-MM-DD in {record}",
        )
        source = urlsplit(data["source"])
        require(
            source.scheme == "https"
            and source.hostname
            and not re.search(r"[\s()]", data["source"]),
            f"Bad source in {record}",
        )
        key = (data["source"].rstrip("/"), " ".join(data["locator"].casefold().split()))
        require(key not in seen, f"Duplicate source and locator in {record}")
        seen.add(key)
        base = f"solutions/{folder.name}"
        page = f"{base}/README.md"
        require(
            data["proof"] == f"{base}/PROOF.md"
            and data["verification"] == f"{base}/VERIFICATION.md",
            f"Use PROOF.md and VERIFICATION.md inside {base}",
        )
        for path in (page, data["proof"], data["verification"]):
            artifact(path, folder)
        if data["lean"] is not None:
            artifact(data["lean"], folder)
            require(
                data["lean"].startswith(f"{base}/lean/")
                and data["lean"].endswith(".lean"),
                f"Expected a .lean file inside {base}/lean/",
            )
        entries.append(dict(data, page=page))
    require(entries, "No solutions found")
    lines = [
        "| Added | Conjecture | Field | Outcome | Evidence |",
        "|---|---|---|---|---|",
    ]
    for item in sorted(entries, key=lambda x: x["added"], reverse=True):
        links = [f"[Proof]({item['proof']})", f"[Checks]({item['verification']})"]
        if item["lean"]:
            links.append(f"[Lean]({item['lean']})")
        lines.append(
            f"| {item['added']}<br>{item['solver_model']} | [{item['title']}]({item['page']}) "
            f"· [{item['locator']}]({item['source']}) | {item['field']} "
            f"| **{item['outcome']}** · {item['summary']} | {' · '.join(links)} |"
        )
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--new", metavar="SLUG", help="Create a draft without overwriting files"
    )
    mode.add_argument("--write", action="store_true", help="Update the README table")
    mode.add_argument(
        "--check", action="store_true", help="Validate without writing (default)"
    )
    args = parser.parse_args()
    if args.new:
        return create(args.new)
    path = ROOT / "README.md"
    current = path.read_text(encoding="utf-8")
    require(
        current.count(START) == current.count(END) == 1
        and current.index(START) < current.index(END),
        "Check README catalog markers",
    )
    expected = (
        current.split(START)[0]
        + START
        + "\n\n"
        + render()
        + "\n\n"
        + END
        + current.split(END)[1]
    )
    if args.write and current != expected:
        path.write_text(expected, encoding="utf-8")
    else:
        require(
            current == expected, "Stale index. Run python3 scripts/catalog.py --write"
        )
    print("Catalog and referenced files OK")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as error:
        raise SystemExit(str(error))
