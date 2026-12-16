# AI-Assisted Lean 4 Proof of the $2n - 1$ CP Rank Bound for Complex $n \times n \times 3$ Tensors (`_neuro`)

This repository provides a **machine-checked Lean 4 formal proof** (using only the three standard Lean axioms) of the upper bound on CP rank for complex $n \times n \times 3$ tensors (Atkinson–Stephens 1979; Sumi–Miyazaki–Sakata 2010, Theorem 4.5, `arXiv:0806.4048`), matching Google DeepMind's `formal-conjectures` benchmark statement at `FormalConjectures/Arxiv/0805.3777/TensorRank.lean`:

$$\mathrm{cprank}(T) \le 2n - 1 \qquad (n \ge 1,\; T \in \mathbb{C}^{n \times n \times 3}).$$

Three-way CANDECOMP/PARAFAC (CP) tensor decompositions are widely used in neuroimaging (e.g., EEG and multi-subject fMRI arrays, Miwakeichi et al., *NeuroImage* 2004), providing general applied context for studying tensor rank bounds (hence the `_neuro` suffix in our queue), while the theorem proved here specifically bounds complex $n \times n \times 3$ tensors.

It is packaged for independent verification and Palomar Registry submission (`Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`, axiom audit, and single-command checks).

---

## Target Theorem Statement

In [`Challenge.lean`](./Challenge.lean) and proved in [`Solution.lean`](./Solution.lean) (via [`TensorRank/ThreeSlicesBound.lean`](./TensorRank/ThreeSlicesBound.lean)):

```lean
theorem cprank_le_of_three_slices {n : ℕ} (hn : 1 ≤ n) (T : Holor ℂ [n, n, 3]) :
    T.cprank ≤ 2 * n - 1
```

Both `Challenge.lean` (`28` lines) and `Solution.lean` (`26` lines) use Mathlib's native `Holor ℂ [n, n, 3]` and `Holor.cprank` definitions directly.

---

## Proof Architecture

The Lean 4 formalization breaks the slice-triple rank bound `TripleRankLe r A₁ A₂ A₃` (`≤ r` rank-1 complex 3-way terms spanning three `n × n` slices) into three self-contained modules:

1. **Matrix-Triple Rank Calculus ([`TensorRank/TripleRank.lean`](./TensorRank/TripleRank.lean)):**
   Defines `outerVec` and `TripleRankLe`, connects `TripleRankLe r (slicesOfHolor T 0) (slicesOfHolor T 1) (slicesOfHolor T 2)` to `T.cprank ≤ r`, and establishes invariance under subadditivity, slice span combinations, left/right invertible matrix congruence, transposition, and permutation reindexing. Also proves the separable generalized-eigenvalue pencil bound `tripleRankLe_pair_zero_of_separable` (simultaneously diagonalizable pencils have CP rank `≤ n`).
2. **Diagonal Perturbation & Interpolation Kernel ([`TensorRank/DiagPerturb.lean`](./TensorRank/DiagPerturb.lean)):**
   Uses polynomial resultant nonvanishing (`Polynomial.resultant` of `det(A₂ + diag - λ(A₁ + diag))` and its derivative, specialized cleanly on an `n`-dim witness matrix perturbation) to construct diagonal shifts `d₁, d₂` such that the shifted first slice `A₁ + diag d₁` is invertible and `(A₁ + diag d₁)⁻¹ (A₂ + diag d₂)` has a separable characteristic polynomial (`exists_diag_perturb_all_separable`), plus Lagrange polynomial interpolation (`exists_matrix_of_poly_witnesses`) over `ℂ[X]` and Lemma 3.1 cases `(a)`/`(b)` (`lem_use_ab_a`, `lem_use_ab_b`) reducing slice triples to rank `≤ 2n - 1`.
3. **Strong Induction Bound for Three Slices ([`TensorRank/ThreeSlicesBound.lean`](./TensorRank/ThreeSlicesBound.lean)):**
   Proves `tripleRankLe_two_mul_sub_one` by strong induction on `n ≥ 1` (yielding `cprank_le_of_three_slices`). It handles invertible-slice shifts and, after a singular third slice is normalized to `diag(I_r, 0)`, separates the `r = 0` and `r > 0` cases. For `r = 0`, the all-zero triple is handled directly; otherwise a nonzero entry from one of the first two slices is moved onto the diagonal before applying `lem_use_ab_a`.

   For `r > 0`, the code replaces the first slice by a linear combination of the original first and second slices. The lower-right block of the resulting first slice may be nonzero; in that case a column permutation preserving `diag(I_r, 0)` moves a nonzero lower-right entry onto the diagonal, allowing `lem_use_ab_a` to cover it. If the lower-right block is already zero, the remaining analysis records the two lower-right blocks of the two transformed slices as zero. This `hbr` fact is then used in the linearly independent and linearly dependent border cases: when all three slices share a zero column, it is permuted to the last column and handled by `tripleRankLe_of_zero_last_col`—which diagonally perturbs and simultaneously diagonalizes the leading $(n - 1) \times (n - 1)$ square block, uses one additional rank-one term to account for the remaining last row ($n$ terms total), and adds back the $(n - 1)$-entry diagonal correction to obtain rank $\le 2n - 1$ (with the common zero-row case handled by the same construction after transposition); the independent-border branches use `lem_use_ab_b`; and the all-dependent border Case 4 applies the strong induction hypothesis to the `r × r` principal block. The border additions contribute at most `(n-r)+(n-r)` while the principal block contributes `2r-1`, giving `2n-1`.

---

## One-Command Reviewer Verification

- **Toolchain:** `leanprover/lean4:v4.37.0-rc2`
- **Mathlib4 revision:** pinned in [`lake-manifest.json`](./lake-manifest.json) (`6ac5f8c0c080241a2bb1a2241cbb1d5a067e4cd7`)

From a fresh clone:

```bash
lake exe cache get
./scripts/verify_lean.sh
```

[`scripts/verify_lean.sh`](./scripts/verify_lean.sh) verifies:
1. Module headers and source file limits (`scripts/check-lean-sources.py`).
2. Zero `sorry`, `admit`, custom `axiom`, or `native_decide` across `TensorRank/`, `TensorRankProof.lean`, and `Solution.lean`.
3. Clean compilation of `TensorRankProof` and `Solution`.
4. Kernel axiom audit via [`TensorRank/AxiomAudit.lean`](./TensorRank/AxiomAudit.lean), confirming all audited theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.

### Palomar Comparator Verification

Requires `bwrap` (bubblewrap):

```bash
python3 scripts/check-lean-sources.py
./scripts/verify-comparator.sh
```

Verified locally to accept `Solution` with `"Your solution is okay!"` across Lean's default kernel, `nanoda`, and `con-ron` (`51,742` declarations accepted).

---

## Repository Map

| Path | Lines | Role |
|---|---:|---|
| `TensorRank/TripleRank.lean` | 477 | `TripleRankLe` slice-triple rank calculus and separable-pencil bound |
| `TensorRank/DiagPerturb.lean` | 780 | Diagonal separable perturbation, Lagrange witness interpolation, Lemma 3.1 (`a`/`b`) |
| `TensorRank/ThreeSlicesBound.lean` | 1,742 | Strong induction proof of `cprank_le_of_three_slices` (`≤ 2n - 1`) |
| `TensorRank/AxiomAudit.lean` | 14 | Kernel axiom dependency checks (`#print axioms`) |
| `TensorRankProof.lean` | 5 | Root library entrypoint |
| `Challenge.lean` | 28 | Palomar Comparator benchmark statement (deliberate `sorry`) |
| `Solution.lean` | 26 | Matching machine-checked solution declaration |
| `scripts/verify_lean.sh` | 36 | Build and axiom verification gate |
| `scripts/verify-comparator.sh` | 40 | Multi-kernel Palomar Comparator check (`Lean`, `nanoda`, `con-ron`) |
| `scripts/check-lean-sources.py` | 43 | Module header and file size check |

---

## AI-Assisted Provenance & Black-Box Workflow

- **Mathematical Lineage:** The upper bound `cprank(T) ≤ 2n - 1` for complex `n × n × 3` tensors was proved by Atkinson and Stephens (1979) and presented in full generality by Sumi, Miyazaki, and Sakata (`arXiv:0806.4048`, Theorem 4.5). The statement formalized here matches Google DeepMind's `formal-conjectures` benchmark (`FormalConjectures/Arxiv/0805.3777/TensorRank.lean`, referencing Friedland `arXiv:0805.3777`).
- **AI-Assisted Disclosure:** Built using **Google Antigravity Orchestrator with Gemini 4 Neon Medium** (subscription-based usage; builds executed locally on a Dell Precision 7820 Tower; roughly a couple of hours), with **GitHub Copilot Fusion (free tier, $0)** additionally used for a minor independent pre-submission verification pass on repository structure, benchmark correspondence, and Palomar metadata. The human author is not a specialist in multilinear algebra or tensor rank theory and uses Lean as a **black-box kernel verification boundary**: checking the Mathlib `Holor` statement types in `Challenge.lean`, zero-`sorry` and standard-axiom audits (`AxiomAudit.lean`), and multi-kernel Comparator equivalence, while the internal Lean proofs and accompanying paper exposition were drafted by AI.
- **Paper:** [`paper/TensorRank.pdf`](./paper/TensorRank.pdf)
