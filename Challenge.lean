module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Holor

@[expose] public section

/-!
# Maximum CP Rank of Complex $n \times n \times 3$ Tensors Benchmark

This module is the small statement surface intended for Palomar Comparator.
It states `cprank_le_of_three_slices` matching
`FormalConjectures/Arxiv/0805.3777/TensorRank.lean` using only Mathlib types
(`Holor ℂ [n, n, 3]` and `Holor.cprank`).
`Solution.lean` supplies the matching machine-checked proof using only the
three standard Lean axioms.
-/

namespace TensorRankChallenge

/-- Every $n \times n \times 3$ tensor over $\mathbb{C}$ has CP rank at most
`2 * n - 1` (Atkinson–Stephens 1979; Sumi–Miyazaki–Sakata 2010, Theorem 4.5,
`arXiv:0806.4048`; `FormalConjectures/Arxiv/0805.3777/TensorRank.lean`). -/
theorem cprank_le_of_three_slices {n : ℕ} (hn : 1 ≤ n) (T : Holor ℂ [n, n, 3]) :
    T.cprank ≤ 2 * n - 1 := by
  sorry

end TensorRankChallenge
