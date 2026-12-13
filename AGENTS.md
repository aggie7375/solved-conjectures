# Publishing a solved conjecture

This is the public **Solved Conjectures** collection at [aggie7375/fokam-souop-bitjoka-grid-conjecture](https://github.com/aggie7375/fokam-souop-bitjoka-grid-conjecture). Use the current default branch. Run commands below from the collection root with Python 3.10 or later. The catalog tool uses only the standard library.

## When the user asks to push a solution here

Treat an explicit request to add or push a specific result as authorization to prepare, check and publish that result. Complete the push and return the public links. A research run, a question about publication or a request for a draft alone does not authorize a push. If working in Math Harness, open this repository in a separate checkout and read its latest instructions. Keep development changes and private research data in their own workspace.

1. **Identify the result.** Read the final proof, source statement, applicable reviews and verification records. Match the authors, source version, problem number, hypotheses, definitions and quantifiers. For a disproof, check the witness against every hypothesis. For a proof, check that it covers the entire question. Flag any unresolved gap or prior resolution instead of presenting it as a new solution.
2. **Check for an existing entry.** Read the [index](README.md) and search `solutions/*/result.json` by source, locator and equivalent titles. Update an existing result in place for a correction or new verification. Explain substantive changes in its README. Preserve other results and stable paths.
3. **Prepare public files.** For Math Harness, use the selected statement, final draft, review findings and relevant certificates as source material. A `human_review` status alone does not establish correctness. Leave partial results, blocked drafts, prompts, account data, raw ledgers, API costs, local paths, credentials and unreleased material out of the collection. If essential evidence is missing, identify the gap before publishing a solved claim.

## Create the entry

Choose a stable lowercase slug such as `author-topic-problem-4`. Use a separate directory for each independent result. The following command creates files without overwriting an existing folder.

```sh
python3 scripts/catalog.py --new author-topic-problem-4
```

Replace every placeholder in `solutions/<slug>/`.

| File | What to include |
|---|---|
| `README.md` | Title, original authors and citation, versioned source link and locator, exact statement, answer, key idea, credits, relevant prior work and links to the proof and checks. Distinguish the proposers from the solvers. Describe AI assistance accurately. |
| `PROOF.md` | Self-contained argument or explicit counterexample. Justify each essential step, cite dependencies and explain any computation needed for the conclusion. |
| `VERIFICATION.md` | Scope of each check, reviewer or tool, versions, working directory, commands, observed results and limitations. Report only checks that actually ran. |
| `result.json` | Catalog metadata. Use the date first added to this collection in YYYY-MM-DD format, a stable HTTPS source URL, a precise locator, a field, a one-sentence summary and exactly `Proved` or `Disproved`. Use repository-relative paths for proof, verification and optional Lean source. Leave `lean` as JSON `null` when absent. |

Keep code, certificates, small reproducible data and pinned dependency files inside the entry. Use a local `lean/` project for a Lean proof. Link the main theorem, compare its type to the published question, compile with the pinned toolchain and audit its axioms. Disclose any assumptions or incomplete checks. Distinguish finite tests from a universal argument and formal verification from independent peer review.

The [grid entry](solutions/fokam-souop-bitjoka-grid/README.md) predates the catalog. Its original files, Lake project and verification workflow stay at the root for compatibility. New entries must keep their dependencies separate. The root `python3 verify.py` and `lake env lean GridConjecture.lean` check only that result.

## Validate and publish

Run the new entry's documented checks. Then regenerate and validate the catalog.

```sh
python3 scripts/catalog.py --write
python3 scripts/catalog.py --check
git status --short
git diff --check
```

The script reads the metadata, validates referenced files and regenerates only the marked table in the root README. It cannot verify the mathematics. Inspect the table, follow the links and review all new files. Keep the addition date unchanged for revisions.

Stage only the intended entry and the root index. Review `git diff --cached --stat`, `git diff --cached --check` and the staged contents. Commit the result and index together with a descriptive message. Push to the default branch without force. If the branch moved, integrate the new changes and regenerate the index. If direct pushes are restricted, open a pull request and report it as pending. With a GitHub connector, use one commit based on the current head and check the expected branch SHA.

Confirm the remote commit and entry. Return the direct solution, proof and commit links, the checks performed and any limitations. Keep the public result distinct from the private investigation report.
