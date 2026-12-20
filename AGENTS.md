# Publishing a solved conjecture

This is the public **Solved Conjectures** collection at [aggie7375/solved-conjectures](https://github.com/aggie7375/solved-conjectures). Use the current default branch. Run commands below from the collection root with Python 3.10 or later. The catalog tool uses only the standard library.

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

Use the [grid solution](solutions/fokam-souop-bitjoka-grid/README.md) as an example. The command creates the four required files below. Fill in the placeholders, then add only the supporting directories this result needs. Keep the repository root for the catalog, publishing instructions and shared tooling.

```text
solutions/<slug>/
├── README.md
├── PROOF.md
├── VERIFICATION.md
├── result.json
├── lean/       (optional)
├── checks/     (optional)
└── archive/    (optional)
```

| File | What to include |
|---|---|
| `README.md` | Title, original authors and citation, versioned source link and locator, exact statement, answer, key idea, credits, relevant prior work and links to the proof and checks. Distinguish the proposers from the solvers. Describe AI assistance accurately. |
| `PROOF.md` | Self-contained argument or explicit counterexample. Justify each essential step, cite dependencies and explain any computation needed for the conclusion. |
| `VERIFICATION.md` | Scope of each check, reviewer or tool, versions, working directory, commands, observed results and limitations. Report only checks that actually ran. |
| `result.json` | Catalog metadata. Use the date first added to this collection in YYYY-MM-DD format, a stable HTTPS source URL, a precise locator, a field, a one-sentence summary and exactly `Proved` or `Disproved`. Set `solver_model` to the exact name and version of the model that produced the solution, not a model that only reviewed or published it. If unconfirmed, ask before publishing. Use repository-relative paths for proof, verification and optional Lean source. Leave `lean` as JSON `null` when absent. |

In `result.json`, set `proof` to `solutions/<slug>/PROOF.md` and `verification` to `solutions/<slug>/VERIFICATION.md`. Use the actual slug. Keep the source and locator stable across corrections. Match the metadata to the published statement.

- **lean/** — Include the theorem, Lean toolchain, Lake configuration and dependency manifest. Point `lean` at the main file, such as `solutions/<slug>/lean/Main.lean`. Compare the theorem type with the published question, compile with the pinned toolchain and audit the axioms. Exclude downloaded packages and build outputs.
- **checks/** — Keep independent verifiers, small reproducible inputs, search scripts and optional benchmarks together. Document dependencies and commands in `VERIFICATION.md`, starting from the solution directory. Keep runs local and preserve previous outputs.
- **archive/** — Retain relevant historical search notes, verification logs and certificates. Remove private identifiers and machine-specific paths. Separate historical results from any new checks. Exclude caches, temporary checkpoints and personal account telemetry.

Distinguish finite checks from a universal argument and formal verification from independent review. The [shared workflow](.github/workflows/verify.yml) validates the catalog and verifies the grid result. Run each new solution's own checks before publishing. If you add CI for a new solution, scope its working directory and dependencies to that entry.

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
