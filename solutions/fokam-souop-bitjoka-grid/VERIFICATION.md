[← Grid conjecture](README.md) · [Written proof](PROOF.md) · [Lean source](lean/GridConjecture.lean)

# Verification of the square grid result

Start each example in the solution directory. From the repository root, run this once.

```sh
cd solutions/fokam-souop-bitjoka-grid
```

## Formal proof

The [Lean project](lean/) pins Lean and Mathlib to v4.36.0. The [manifest](lean/lake-manifest.json) fixes dependency revisions. With elan and Lake available, run the following in a subshell.

```sh
(
  cd lean
  lake exe cache get
  lake env lean GridConjecture.lean
)
```

The original compilation completed without warnings or errors. The expected final audit line is

```text
'GridConjecture.fokam_souop_bitjoka_grid_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The [GitHub workflow](../../.github/workflows/verify.yml) checks for proof placeholders, compiles the theorem and compares the reported axioms with this list.

### Formal statement

The key definitions and theorem signature in [GridConjecture.lean](lean/GridConjecture.lean) are reproduced below.

```lean
def GridAdj (r : ℕ) (u v : Fin r × Fin r) : Prop :=
  Int.natAbs ((u.1.val : ℤ) - (v.1.val : ℤ)) + Int.natAbs ((u.2.val : ℤ) - (v.2.val : ℤ)) = 1

def IsConnectionSet {Γ : Type*} [AddCommGroup Γ] (S : Finset Γ) : Prop :=
  (0 : Γ) ∉ S ∧ ∀ s ∈ S, -s ∈ S

def IsInducedCayleyEmbedding {Γ : Type*} [AddCommGroup Γ]
    (r : ℕ) (S : Finset Γ) (f : Fin r × Fin r → Γ) : Prop :=
  IsConnectionSet S ∧ Function.Injective f ∧
    ∀ u v : Fin r × Fin r, GridAdj r u v ↔ f v - f u ∈ S

def HasAbelianCayleyHost (r N : ℕ) : Prop :=
  ∃ (Γ : Type) (_ : AddCommGroup Γ) (_ : Fintype Γ),
    Fintype.card Γ = N ∧
    ∃ (S : Finset Γ) (f : Fin r × Fin r → Γ), IsInducedCayleyEmbedding r S f

theorem fokam_souop_bitjoka_grid_conjecture (r : ℕ) (hr : 3 ≤ r) :
    HasAbelianCayleyHost r (r * (r + 2)) ∧ ∀ N < r * (r + 2), ¬HasAbelianCayleyHost r N
```

### Correspondence with the original question
- **Grid vertices**: `Fin r × Fin r` has cardinality $r^2$, representing $\{0, \dots, r-1\} \times \{0, \dots, r-1\}$ with no off-by-one discrepancy.
- **Grid adjacency**: Uses `Int.natAbs ((u.1.val : ℤ) - (v.1.val : ℤ)) + ... = 1` (exact integer subtraction, never truncated natural subtraction).
- **Host group quantification**: Quantifies over ALL finite additive commutative groups `Γ : Type` with `[AddCommGroup Γ] [Fintype Γ]` and `Fintype.card Γ = N`, with no restriction to cyclic groups or affine embeddings.
- **Connection set**: Explicitly requires `0 ∉ S` and `∀ s ∈ S, -s ∈ S`.
- **Induced embedding**: Explicitly requires `Function.Injective f` and the full biconditional `GridAdj r u v ↔ f v - f u ∈ S` for all `u, v : Fin r × Fin r`.
- **Kernel-checked finite exception checks**: `checkZ14d5_spec`, `checkZ14d6_spec`, and `checkZ34d5_spec` are proved using pure kernel `decide` (not `native_decide`), paired with the soundness proof `hasValidWheelNat_of_embedding`.
- **Axiom check**: `#print axioms GridConjecture.fokam_souop_bitjoka_grid_conjecture` outputs strictly `[propext, Classical.choice, Quot.sound]`.

## Finite checks

The [Python verifier](checks/verify.py) uses only the standard library. Run it with assertions enabled.

```sh
python3 checks/verify.py
```

The verifier checks the upper-bound construction for $3 \le r \le 20$, rejects six deliberately invalid certificates, and tests the degree restrictions through $r=200$ and the packing calculation through $r=100$. It also checks the finite exceptional cases. The original run passed all checks.

### Optional searches

The [affine and SAT search](checks/search.py) uses `python-sat` with `pysat.solvers.Cadical195`. Use a separate virtual environment. The scripts use the Unix `resource` module.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install python-sat
.venv/bin/python checks/search.py --workers 4
```

The recorded search found no smaller host in the tested cases. For $r=5$, all 120 degree-five instances on the cyclic group of order 34 and all 597 selected degree-four SAT instances were unsatisfiable. These finite tests support the argument. The universal bound follows from the proof.

### Optional scaling benchmark

The [benchmark](checks/benchmark_cpu.py) measures the search on 1,984 instances for $r=5,6$. The original runs used 4, 16 and 32 workers on Linux. Choose worker counts appropriate for your machine and an empty output directory. Add `--smoke` for a 16-instance test. Aggregate memory sampling requires Linux with `/proc`.

```sh
.venv/bin/python checks/benchmark_cpu.py --worker-counts 4,16,32 --out-dir benchmarks
```

## Historical evidence

The [verification log](archive/VERIFICATION_LOG.txt), [search notes](archive/SEARCH_LOG.md) and [benchmark data](archive/benchmark_results.json) retain the original run's results. Machine identifiers and billing details have been omitted. The historical commands use the layout at the time of the investigation. Use the commands above for this checkout.
