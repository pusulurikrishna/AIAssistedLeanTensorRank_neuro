module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Holor
public import TensorRank.ThreeSlicesBound

@[expose] public section

/-!
# Solution to the Complex $n \times n \times 3$ Tensor CP Rank Bound

Provides the machine-checked proof of `TensorRankChallenge.cprank_le_of_three_slices`
matching `Challenge.lean` with standard axioms only (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace TensorRankChallenge

/-- Every $n \times n \times 3$ tensor over $\mathbb{C}$ has CP rank at most
`2 * n - 1` (Atkinson–Stephens 1979; Sumi–Miyazaki–Sakata 2010, Theorem 4.5,
`arXiv:0806.4048`; `FormalConjectures/Arxiv/0805.3777/TensorRank.lean`). -/
theorem cprank_le_of_three_slices {n : ℕ} (hn : 1 ≤ n) (T : Holor ℂ [n, n, 3]) :
    T.cprank ≤ 2 * n - 1 :=
  TensorRank.cprank_le_of_three_slices hn T

end TensorRankChallenge
