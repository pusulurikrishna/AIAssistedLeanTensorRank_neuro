module

public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TensorRank.DiagPerturb
public import TensorRank.TripleRank

@[expose] public section

/-!
# Proof of Theorem 4.5 (`arXiv:0806.4048`) for Complex $n \times n \times 3$ Tensors

Proves that every triple `(A₁, A₂, A₃)` of complex `n × n` matrices (`1 ≤ n`) satisfies
`TripleRankLe (2 * n - 1) A₁ A₂ A₃` (`tripleRankLe_two_mul_sub_one`) following
Sumi–Miyazaki–Sakata (`arXiv:0806.4048`, Theorem 4.5), and concludes
`T.cprank ≤ 2 * n - 1` for every `T : Holor ℂ [n, n, 3]` (`cprank_le_of_three_slices`).
-/

namespace TensorRank

open scoped BigOperators Matrix

section MatrixHelpers

/-- Explicit permutation matrix `(permMat σ) i j = if j = σ i then 1 else 0`. -/
def permMat {m : ℕ} (σ : Equiv.Perm (Fin m)) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => if j = σ i then 1 else 0

lemma permMat_mulVec {m : ℕ} (σ : Equiv.Perm (Fin m)) (v : Fin m → ℂ) (i : Fin m) :
    (permMat σ *ᵥ v) i = v (σ i) := by
  simp [permMat, Matrix.mulVec, dotProduct]

lemma permMat_mul_inv {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    permMat σ * permMat σ⁻¹ = 1 := by
  ext i j
  simp only [permMat, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (σ i)]
  · by_cases hij : i = j
    · subst hij; simp
    · have hne : j ≠ σ⁻¹ (σ i) := by simpa using Ne.symm hij
      simp [hij, Ne.symm hij]
  · intro k _ hk
    simp [hk]
  · intro hk; exact (hk (Finset.mem_univ _)).elim

lemma permMat_det_ne_zero {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    (permMat σ).det ≠ 0 := by
  intro h0
  have h1 : (permMat σ * permMat σ⁻¹).det = (1 : Matrix (Fin m) (Fin m) ℂ).det := by
    rw [permMat_mul_inv]
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1

lemma permMat_inv {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    (permMat σ)⁻¹ = permMat σ⁻¹ := by
  have hL : permMat σ⁻¹ * permMat σ = 1 := by
    simpa using permMat_mul_inv σ⁻¹
  exact Matrix.inv_eq_left_inv hL

lemma vecMul_permMat_inv {m : ℕ} (σ : Equiv.Perm (Fin m)) (b : Fin m → ℂ) (j : Fin m) :
    (b ᵥ* (permMat σ)⁻¹) j = b (σ j) := by
  rw [permMat_inv]
  simp only [permMat, Matrix.vecMul, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ j)]
  · simp
  · intro i _ hij
    by_cases h : j = σ⁻¹ i
    · exfalso; apply hij; simpa using (congrArg σ h).symm
    · have h' : j ≠ Equiv.symm σ i := h
      simp [h']
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma permMat_mul_mul_permMat_inv {m : ℕ} (σ : Equiv.Perm (Fin m))
    (M : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
    (permMat σ * M * permMat σ⁻¹) i j = M (σ i) (σ j) := by
  have h1 : ∀ k : Fin m, (permMat σ * M) i k = M (σ i) k := fun k => by
    simp [permMat, Matrix.mul_apply]
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ j)]
  · rw [h1 (σ j)]
    simp [permMat]
  · intro k _ hkj
    by_cases h : j = σ⁻¹ k
    · exfalso; apply hkj; simpa using (congrArg σ h).symm
    · have h' : j ≠ Equiv.symm σ k := h
      simp [permMat, h']
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma permMat_conj_apply {m : ℕ} (σ : Equiv.Perm (Fin m))
    (M : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
    (permMat σ * M * (permMat σ)⁻¹) i j = M (σ i) (σ j) := by
  rw [permMat_inv, permMat_mul_mul_permMat_inv]

private lemma equiv_two_elts {m : ℕ} {a₁ a₂ b₁ b₂ : Fin m} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    ∃ σ : Equiv.Perm (Fin m), σ a₁ = b₁ ∧ σ a₂ = b₂ := by
  let τ₁ : Equiv.Perm (Fin m) := Equiv.swap a₁ b₁
  let τ₂ : Equiv.Perm (Fin m) := Equiv.swap (τ₁ a₂) b₂
  refine ⟨τ₁.trans τ₂, ?_, ?_⟩
  · have h12 : τ₁ a₂ ≠ b₁ := by
      intro h
      apply ha
      exact τ₁.injective (by simpa [τ₁] using h.symm)
    simp only [Equiv.trans_apply, τ₁, Equiv.swap_apply_left, τ₂]
    exact Equiv.swap_apply_of_ne_of_ne h12.symm hb
  · simp [τ₂]

private lemma linear_indep_two_minor {m : ℕ} (a₁ a₂ : Fin m → ℂ)
    (hli : ∀ c₁ c₂ : ℂ, c₁ • a₁ + c₂ • a₂ = 0 → c₁ = 0 ∧ c₂ = 0) :
    ∃ j₁ j₂ : Fin m, j₁ ≠ j₂ ∧ a₁ j₁ * a₂ j₂ - a₁ j₂ * a₂ j₁ ≠ 0 := by
  have ha1 : a₁ ≠ 0 := by
    intro h0
    have := hli 1 0 (by simp [h0])
    exact one_ne_zero this.1
  obtain ⟨j₁, hj1⟩ : ∃ j₁, a₁ j₁ ≠ 0 := Function.ne_iff.mp ha1
  have hdep : -(a₂ j₁) • a₁ + (a₁ j₁) • a₂ ≠ 0 := by
    intro h0
    exact hj1 (hli (-(a₂ j₁)) (a₁ j₁) h0).2
  obtain ⟨j₂, hj2⟩ := Function.ne_iff.mp hdep
  have hminor : a₁ j₁ * a₂ j₂ - a₁ j₂ * a₂ j₁ ≠ 0 := by
    intro hzero
    apply hj2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination hzero
  have hne : j₁ ≠ j₂ := by
    intro heq
    apply hminor
    subst heq
    ring
  exact ⟨j₁, j₂, hne, hminor⟩

private lemma exists_det_zero_in_span {n : ℕ} (hn : 1 ≤ n)
    (A₁ A₃ : Matrix (Fin n) (Fin n) ℂ) (hA3 : A₃.det ≠ 0) :
    ∃ μ : ℂ, (A₁ - μ • A₃).det = 0 := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let M : Matrix (Fin n) (Fin n) ℂ := A₃⁻¹ * A₁
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue M.mulVecLin
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv0 : v ≠ 0 := hv.2
  have hMv : M *ᵥ v = μ • v := by
    have hvec := Module.End.mem_eigenspace_iff.mp hv.1
    simpa [Matrix.mulVecLin_apply] using hvec
  have hA3u : IsUnit A₃.det := isUnit_iff_ne_zero.mpr hA3
  have hmul : (A₁ - μ • A₃) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec]
    have hA1 : A₃ *ᵥ (M *ᵥ v) = A₁ *ᵥ v := by
      rw [Matrix.mulVec_mulVec]
      simp [M, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA3u]
    rw [← hA1, hMv, Matrix.mulVec_smul, sub_self]
  exact ⟨μ, Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, hmul⟩⟩

/-- Bring any singular `n × n` matrix `M` to `diag(1_{<r}, 0)` with `r < n`. -/
private lemma exists_equiv_diag_rank {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.det = 0) :
    ∃ (r : ℕ) (P Q : Matrix (Fin n) (Fin n) ℂ),
      r < n ∧ P.det ≠ 0 ∧ Q.det ≠ 0 ∧
      P * M * Q = Matrix.diagonal (fun i : Fin n => if i.1 < r then (1 : ℂ) else 0) := by
  obtain ⟨V, U, e, hVu, hUu, hVU⟩ := Matrix.exists_rank_normal_form M
  let r := M.rank
  have hcard : n = r + (Fintype.card (Fin n) - r) := by
    simpa [r, Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr e
  let eSum : Fin r ⊕ Fin (Fintype.card (Fin n) - r) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr hcard.symm)
  let σ : Equiv.Perm (Fin n) := (e.trans eSum).symm
  let P : Matrix (Fin n) (Fin n) ℂ := permMat σ * V
  let Q : Matrix (Fin n) (Fin n) ℂ := U * permMat σ⁻¹
  have hPdet : P.det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (permMat_det_ne_zero σ) ((Matrix.isUnit_iff_isUnit_det V).mp hVu).ne_zero
  have hQdet : Q.det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero ((Matrix.isUnit_iff_isUnit_det U).mp hUu).ne_zero (permMat_det_ne_zero σ⁻¹)
  have hdiag : P * M * Q = Matrix.diagonal (fun i : Fin n => if i.1 < r then (1 : ℂ) else 0) := by
    have hassoc : P * M * Q = permMat σ * (V * M * U) * permMat σ⁻¹ := by
      simp [P, Q, Matrix.mul_assoc]
    rw [hassoc, hVU]
    ext i j
    rw [permMat_mul_mul_permMat_inv, Matrix.submatrix_apply, Matrix.diagonal_apply]
    have hσ : ∀ x : Fin n, e (σ x) = eSum.symm x := fun x => by
      dsimp [σ]
      rw [Equiv.symm_trans_apply, Equiv.apply_symm_apply]
    rw [hσ i, hσ j]
    have he_lt : ∀ x : Fin n,
        eSum.symm x = if hx : x.1 < r then Sum.inl ⟨x.1, hx⟩
          else Sum.inr ⟨x.1 - r, by have := x.2; lia⟩ := by
      intro x
      apply eSum.injective
      simp only [Equiv.apply_symm_apply]
      split_ifs with hx
      · apply Fin.ext; simp [eSum, finSumFinEquiv]
      · apply Fin.ext; simp [eSum, finSumFinEquiv]; lia
    rw [he_lt i, he_lt j]
    by_cases hi : i.1 < r <;> by_cases hj : j.1 < r
    · simp only [hi, hj, ↓reduceDIte, Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (⟨i.1, hi⟩ : Fin r) ≠ ⟨j.1, hj⟩ := fun h => hij (Fin.ext (congrArg (Fin.val : Fin r → ℕ) h))
        simp [hij, hne]
    · simp only [hi, hj, ↓reduceDIte, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      have hij : i ≠ j := Fin.ne_of_val_ne (by lia)
      simp [hij]
    · simp only [hi, hj, ↓reduceDIte, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      have hij : i ≠ j := Fin.ne_of_val_ne (by lia)
      simp [hij]
    · simp only [hi, hj, ↓reduceDIte, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
      by_cases hij : i = j <;> simp [hij]
  have hr_lt : r < n := by
    by_contra hrn
    have hge : n ≤ r := Nat.le_of_not_lt hrn
    have h1 : Matrix.diagonal (fun i : Fin n => if i.1 < r then (1 : ℂ) else 0) = 1 := by
      ext i j
      have hilt : i.1 < r := lt_of_lt_of_le i.2 hge
      by_cases hij : i = j
      · subst hij; simp [hilt]
      · simp [hij]
    have hdet0 : (P * M * Q).det = 0 := by simp [Matrix.det_mul, hM]
    rw [hdiag, h1, Matrix.det_one] at hdet0
    exact one_ne_zero hdet0
  exact ⟨r, P, Q, hr_lt, hPdet, hQdet, hdiag⟩

private lemma exists_add_smul_supp_subset {n : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) ℂ) :
    ∃ t : ℂ, ∀ i j : Fin n, (A₁ + t • A₂) i j = 0 → A₁ i j = 0 ∧ A₂ i j = 0 := by
  let bad : Finset ℂ := (Finset.univ : Finset (Fin n × Fin n)).image
    fun p => -A₁ p.1 p.2 / A₂ p.1 p.2
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨t, fun i j hij => ?_⟩
  by_cases h2 : A₂ i j = 0
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h2, mul_zero, add_zero] at hij
    exact ⟨hij, h2⟩
  · exfalso
    apply ht
    refine Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, ?_⟩
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij
    have hmul : t * A₂ i j = -A₁ i j := by linear_combination hij
    exact (eq_div_iff h2).mpr hmul |>.symm

private lemma tripleRankLe_add_smul12 {m n r : ℕ} (c : ℂ)
    {A₁ A₂ A₃ : Matrix (Fin m) (Fin n) ℂ}
    (h : TripleRankLe r (A₁ + c • A₂) A₂ A₃) : TripleRankLe r A₁ A₂ A₃ :=
  tripleRankLe_swap12 (tripleRankLe_add_smul21 c (tripleRankLe_swap12 h))

end MatrixHelpers

section BaseAndZeroCases

private lemma tripleRankLe_one_dim (A₁ A₂ A₃ : Matrix (Fin 1) (Fin 1) ℂ) :
    TripleRankLe 1 A₁ A₂ A₃ := by
  refine ⟨fun _ _ => 1, fun _ _ => 1, fun _ k => ![A₁ 0 0, A₂ 0 0, A₃ 0 0] k, ?_, ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j; simp
  · ext i j; fin_cases i; fin_cases j; simp
  · ext i j; fin_cases i; fin_cases j; simp

private lemma tripleRankLe_of_zero_third {n : ℕ} (hn : 1 ≤ n)
    (A₁ A₂ : Matrix (Fin n) (Fin n) ℂ) :
    TripleRankLe (2 * n - 1) A₁ A₂ 0 := by
  have swap_to_diag0 : ∀ B₁ B₂ : Matrix (Fin n) (Fin n) ℂ, (∃ i j, B₁ i j ≠ 0) →
      TripleRankLe (2 * n - 1) B₁ B₂ 0 := by
    rintro B₁ B₂ ⟨i, j, hij⟩
    let Q := permMat (Equiv.swap i j)
    have hQ : Q.det ≠ 0 := permMat_det_ne_zero _
    let C₁ := 1 * B₁ * Q
    have hC₁ : C₁ i i ≠ 0 := by
      have hm : C₁ i i = B₁ i j := by
        simp only [C₁, Matrix.one_mul, Matrix.mul_apply, Q, permMat, Matrix.of_apply]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk
          by_cases h : i = Equiv.swap i j k
          · exfalso; apply hk; simpa using (congrArg (Equiv.swap i j) h).symm
          · simp [h]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      simpa [hm] using hij
    have hdet1 : (1 : Matrix (Fin n) (Fin n) ℂ).det ≠ 0 := by simp
    apply tripleRankLe_of_mul_equiv 1 Q hdet1 hQ
    have hz : (1 * (0 : Matrix (Fin n) (Fin n) ℂ) * Q) = Matrix.diagonal (0 : Fin n → ℂ) := by
      simp
    rw [hz]
    exact lem_use_ab_a hn i C₁ (1 * B₂ * Q) 0 hC₁ rfl
  by_cases h1 : A₁ = 0
  · subst h1
    by_cases h2 : A₂ = 0
    · subst h2; exact tripleRankLe_zero_of_zero _
    · have hex : ∃ i j, A₂ i j ≠ 0 := by
        by_contra hnone; push Not at hnone
        apply h2; ext i j; exact hnone i j
      exact tripleRankLe_swap12 (swap_to_diag0 A₂ 0 hex)
  · have hex : ∃ i j, A₁ i j ≠ 0 := by
      by_contra hnone; push Not at hnone
      apply h1; ext i j; exact hnone i j
    exact swap_to_diag0 A₁ A₂ hex

private lemma tripleRankLe_two_dim (A₁ A₂ A₃ : Matrix (Fin 2) (Fin 2) ℂ) :
    TripleRankLe 3 A₁ A₂ A₃ := by
  have reduce_singular : ∀ B₁ B₂ B₃ : Matrix (Fin 2) (Fin 2) ℂ, B₃.det = 0 →
      TripleRankLe 3 B₁ B₂ B₃ := by
    intro B₁ B₂ B₃ hB3
    obtain ⟨r, P, Q, hr, hP, hQ, hPQ⟩ := exists_equiv_diag_rank B₃ hB3
    apply tripleRankLe_of_mul_equiv P Q hP hQ
    rw [hPQ]
    interval_cases r
    · have h0 : Matrix.diagonal (fun i : Fin 2 => if i.1 < 0 then (1 : ℂ) else 0) = 0 := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [h0]
      exact tripleRankLe_of_zero_third (by decide : 1 ≤ 2) _ _
    · obtain ⟨t, ht⟩ := exists_add_smul_supp_subset (P * B₁ * Q) (P * B₂ * Q)
      apply tripleRankLe_add_smul12 t
      let C₁ := P * B₁ * Q + t • (P * B₂ * Q)
      let C₂ := P * B₂ * Q
      let d₃ : Fin 2 → ℂ := fun i => if i.1 < 1 then 1 else 0
      change TripleRankLe 3 C₁ C₂ (Matrix.diagonal d₃)
      by_cases h11 : C₁ 1 1 = 0
      · have h2_11 : C₂ 1 1 = 0 := (ht 1 1 h11).2
        let u : Fin 3 → Fin 2 → ℂ := ![Pi.single 0 1, Pi.single 0 1, Pi.single 1 1]
        let v : Fin 3 → Fin 2 → ℂ := ![Pi.single 0 1, Pi.single 1 1, Pi.single 0 1]
        let w : Fin 3 → Fin 3 → ℂ :=
          ![![C₁ 0 0, C₂ 0 0, Matrix.diagonal d₃ 0 0],
            ![C₁ 0 1, C₂ 0 1, Matrix.diagonal d₃ 0 1],
            ![C₁ 1 0, C₂ 1 0, Matrix.diagonal d₃ 1 0]]
        refine ⟨u, v, w, ?_, ?_, ?_⟩ <;>
        · ext i j
          fin_cases i <;> fin_cases j <;>
            simp [u, v, w, h11, h2_11, d₃, Fin.sum_univ_three, outerVec_apply]
      · exact lem_use_ab_a (by decide : 1 ≤ 2) 1 C₁ C₂ d₃ h11 (by simp [d₃])
  by_cases hA3 : A₃.det = 0
  · exact reduce_singular A₁ A₂ A₃ hA3
  · obtain ⟨μ, hμ⟩ := exists_det_zero_in_span (by decide : 1 ≤ 2) A₁ A₃ hA3
    refine tripleRankLe_of_span ![![μ, 0, 1], ![0, 1, 0], ![1, 0, 0]]
      (by simp) (by simp) (by simp)
      (reduce_singular A₃ A₂ (A₁ - μ • A₃) hμ)

/-- Separate helper so eigenvalue basis extraction elaborates instantaneously without
unfolding surrounding `let`-bindings. -/
private lemma exists_diag_basis_of_separable {m : ℕ} (M' : Matrix (Fin m) (Fin m) ℂ)
    (hsep : Polynomial.Separable M'.charpoly) :
    ∃ (μ : Fin m → ℂ) (V' : Matrix (Fin m) (Fin m) ℂ),
      Function.Injective μ ∧ V'.det ≠ 0 ∧ M' * V' = V' * Matrix.diagonal μ := by
  let p : Polynomial ℂ := M'.charpoly
  have hsplits : p.Splits := IsAlgClosed.splits p
  have hdeg : p.natDegree = m := by simp [p, Fintype.card_fin]
  have hnodup : p.roots.Nodup := Polynomial.nodup_roots hsep
  have hcard : p.roots.toFinset.card = m := by
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hsplits.natDegree_eq_card_roots, hdeg]
  let e : p.roots.toFinset ≃ Fin m := (Fintype.equivFin _).trans (finCongr (by simpa using hcard))
  let μ : Fin m → ℂ := fun j => (e.symm j).1
  have hμ : Function.Injective μ := Subtype.val_injective.comp e.symm.injective
  have hroots : ∀ j, p.IsRoot (μ j) := fun j =>
    (Polynomial.mem_roots (Matrix.charpoly_monic M').ne_zero).mp
      (Multiset.mem_toFinset.mp (e.symm j).2)
  have hEig : ∀ j, Module.End.HasEigenvalue M'.mulVecLin (μ j) := fun j => by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_mulVecLin]
    exact hroots j
  have hv_ex : ∀ j, ∃ v : Fin m → ℂ, Module.End.HasEigenvector M'.mulVecLin (μ j) v :=
    fun j => (hEig j).exists_hasEigenvector
  choose v hv using hv_ex
  have hv_indep : LinearIndependent ℂ v :=
    Module.End.eigenvectors_linearIndependent' M'.mulVecLin μ hμ v hv
  let V' : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => v j i
  have hV'_det : V'.det ≠ 0 := by
    intro hdet
    obtain ⟨x, hx0, hVx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    apply hx0
    have hV_inj : Function.Injective V'.mulVec := by
      rw [Matrix.mulVec_injective_iff]
      exact hv_indep
    exact hV_inj (by simpa using hVx)
  have hMV : M' * V' = V' * Matrix.diagonal μ := by
    ext i j
    have hmul : M' *ᵥ v j = μ j • v j := by
      have hvec := Module.End.mem_eigenspace_iff.mp (hv j).1
      simpa [Matrix.mulVecLin_apply] using hvec
    have hmul_i := congrFun hmul i
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, V', Matrix.of_apply,
      Pi.smul_apply, smul_eq_mul] at hmul_i ⊢
    simpa [mul_comm (μ j) (v j i)] using hmul_i
  exact ⟨μ, V', hμ, hV'_det, hMV⟩

/-- Case 2 helper: if `2 ≤ n`, `A₁` and `A₂` have zero last column, and `d₃` has zero last entry,
then `TripleRankLe (2 * n - 1) A₁ A₂ (diagonal d₃)`. -/
private lemma tripleRankLe_of_zero_last_col {n : ℕ} (hn : 2 ≤ n)
    (A₁ A₂ : Matrix (Fin n) (Fin n) ℂ) (d₃ : Fin n → ℂ)
    (hcol1 : ∀ i : Fin n, A₁ i ⟨n - 1, by lia⟩ = 0)
    (hcol2 : ∀ i : Fin n, A₂ i ⟨n - 1, by lia⟩ = 0)
    (hd3 : d₃ ⟨n - 1, by lia⟩ = 0) :
    TripleRankLe (2 * n - 1) A₁ A₂ (Matrix.diagonal d₃) := by
  let m := n - 1
  have hm : 1 ≤ m := by lia
  let last : Fin n := ⟨m, by lia⟩
  let inc : Fin m → Fin n := fun i => ⟨i.1, by lia⟩
  let A₁' : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => A₁ (inc i) (inc j)
  let A₂' : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => A₂ (inc i) (inc j)
  obtain ⟨d₁', d₂', hU1det, hsep⟩ := exists_diag_perturb_all_separable hm A₁' A₂'
  let U₁' := A₁' + Matrix.diagonal d₁'
  let U₂' := A₂' + Matrix.diagonal d₂'
  let M' := U₁'⁻¹ * U₂'
  obtain ⟨μ, V', _, hV'_det, hMV⟩ := exists_diag_basis_of_separable M' hsep
  have hU1u : IsUnit U₁'.det := isUnit_iff_ne_zero.mpr hU1det
  have hVu : IsUnit V'.det := isUnit_iff_ne_zero.mpr hV'_det
  let W' : Matrix (Fin m) (Fin m) ℂ := U₁' * V'
  have hW1V : W' * V'⁻¹ = U₁' := by
    simp [W', Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hVu]
  have hWμV : W' * Matrix.diagonal μ * V'⁻¹ = U₂' := by
    calc W' * Matrix.diagonal μ * V'⁻¹
        = U₁' * (V' * Matrix.diagonal μ) * V'⁻¹ := by simp [W', Matrix.mul_assoc]
      _ = U₁' * (M' * V') * V'⁻¹ := by rw [← hMV]
      _ = (U₁' * (U₁'⁻¹ * U₂')) * (V' * V'⁻¹) := by simp [M', Matrix.mul_assoc]
      _ = U₂' := by
        rw [← Matrix.mul_assoc U₁' U₁'⁻¹ U₂', Matrix.mul_nonsing_inv _ hU1u,
          Matrix.one_mul, Matrix.mul_nonsing_inv _ hVu, Matrix.mul_one]
  let d₁ : Fin n → ℂ := fun i => if hi : i.1 < m then d₁' ⟨i.1, hi⟩ else 0
  let d₂ : Fin n → ℂ := fun i => if hi : i.1 < m then d₂' ⟨i.1, hi⟩ else 0
  have hd1_last : d₁ last = 0 := by simp [d₁, last]
  have hd2_last : d₂ last = 0 := by simp [d₂, last]
  let u_row : Fin m → ℂ := fun j =>
    ∑ k : Fin m, (A₁ + Matrix.diagonal d₁) last (inc k) * V' k j
  let v_row : Fin m → ℂ := fun j =>
    ∑ k : Fin m, (A₂ + Matrix.diagonal d₂) last (inc k) * V' k j
  let B₁ : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
    if hi : i.1 < m then (if hj : j.1 < m then (if i = j then 1 else 0) else 0)
    else (if hj : j.1 < m then u_row ⟨j.1, hj⟩ else 0)
  let B₂ : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
    if hi : i.1 < m then (if hj : j.1 < m then (if i = j then μ ⟨i.1, hi⟩ else 0) else 0)
    else (if hj : j.1 < m then v_row ⟨j.1, hj⟩ else 0)
  let P₀ : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
    if hi : i.1 < m then (if hj : j.1 < m then W' ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0)
    else (if j = last then 1 else 0)
  let Q₀ : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
    if hi : i.1 < m then (if hj : j.1 < m then V'⁻¹ ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0)
    else (if j = last then 1 else 0)
  have hinc : ∀ x : Fin m, (inc x).1 < m := fun x => x.2
  have hlast_ge : ¬ last.1 < m := by simp [last]
  have block_split : ∀ (f : Fin n → ℂ),
      (∑ k : Fin n, f k) = (∑ k : Fin m, f (inc k)) + f last := fun f => by
    have hsplit := Fin.sum_univ_castSucc (fun i : Fin (m + 1) => f ⟨i.1, by lia⟩)
    have heqL : (∑ k : Fin n, f k) = ∑ i : Fin (m + 1), f ⟨i.1, by lia⟩ :=
      Fintype.sum_equiv (finCongr (by lia : n = m + 1)) _ _ (fun _ => rfl)
    rw [heqL, hsplit]
    congr 1
  have hPB1Q : P₀ * B₁ * Q₀ = A₁ + Matrix.diagonal d₁ := by
    ext i j
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.diagonal_apply]
    have hBQ : ∀ (a : Fin n), (∑ b : Fin n, B₁ a b * Q₀ b j) =
        if ha : a.1 < m then (if hj : j.1 < m then V'⁻¹ ⟨a.1, ha⟩ ⟨j.1, hj⟩ else 0)
        else (if hj : j.1 < m then (A₁ + Matrix.diagonal d₁) last (inc ⟨j.1, hj⟩) else 0) := by
      intro a
      rw [block_split]
      by_cases ha : a.1 < m
      · have hlast0 : B₁ a last * Q₀ last j = 0 := by simp [B₁, ha, hlast_ge]
        rw [hlast0, add_zero]
        by_cases hj : j.1 < m
        · simp only [ha, ↓reduceDIte, hj]
          rw [Finset.sum_eq_single ⟨a.1, ha⟩]
          · simp [B₁, Q₀, inc, ha, hj]
          · intro b _ hba
            have hne : a ≠ inc b := fun h => hba (Fin.ext (by simp [inc, h]))
            simp [B₁, ha, hinc b, hne]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · simp only [ha, ↓reduceDIte, hj]
          refine Finset.sum_eq_zero fun b _ => ?_
          simp [Q₀, hinc b, hj]
      · have hlast0 : B₁ a last * Q₀ last j = 0 := by simp [B₁, ha, hlast_ge]
        rw [hlast0, add_zero]
        by_cases hj : j.1 < m
        · simp only [ha, ↓reduceDIte, hj]
          calc ∑ b : Fin m, B₁ a (inc b) * Q₀ (inc b) j
              = ∑ b : Fin m, u_row b * V'⁻¹ b ⟨j.1, hj⟩ := by
                refine Finset.sum_congr rfl fun b _ => ?_
                simp [B₁, Q₀, inc, ha, hinc b, hj]
            _ = ∑ b : Fin m, (∑ k : Fin m, (A₁ + Matrix.diagonal d₁) last (inc k) * V' k b) *
                  V'⁻¹ b ⟨j.1, hj⟩ := rfl
            _ = ∑ k : Fin m, (A₁ + Matrix.diagonal d₁) last (inc k) *
                  (V' * V'⁻¹) k ⟨j.1, hj⟩ := by
                simp_rw [Finset.sum_mul, Matrix.mul_apply, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => by ring
            _ = (A₁ + Matrix.diagonal d₁) last (inc ⟨j.1, hj⟩) := by
                rw [Matrix.mul_nonsing_inv _ hVu]
                simp [Matrix.one_apply]
        · simp only [ha, ↓reduceDIte, hj]
          refine Finset.sum_eq_zero fun b _ => ?_
          simp [Q₀, hinc b, hj]
    rw [block_split]
    simp_rw [hBQ]
    by_cases hi : i.1 < m
    · have hP_last : P₀ i last = 0 := by simp [P₀, hi, hlast_ge]
      rw [hP_last, zero_mul, add_zero]
      by_cases hj : j.1 < m
      · have hsum_m : (∑ a : Fin m, P₀ i (inc a) *
            if ha : (inc a).1 < m then
              if hj' : j.1 < m then V'⁻¹ ⟨(inc a).1, ha⟩ ⟨j.1, hj'⟩ else 0
            else if hj' : j.1 < m then (A₁ + Matrix.diagonal d₁) last (inc ⟨j.1, hj'⟩) else 0) =
            (W' * V'⁻¹) ⟨i.1, hi⟩ ⟨j.1, hj⟩ := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp [P₀, inc, hi, hinc a, hj]
        rw [hsum_m, hW1V]
        simp only [U₁', A₁', inc, d₁, Matrix.add_apply, Matrix.of_apply, Matrix.diagonal_apply, hi, ↓reduceDIte]
        by_cases hij : i = j
        · subst hij; simp
        · have heq' : (⟨i.1, hi⟩ : Fin m) ≠ ⟨j.1, hj⟩ := fun h => hij (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
          simp [hij, heq']
      · have hj_last : j = last := Fin.ext (by lia)
        subst hj_last
        have hzero : (∑ a : Fin m, P₀ i (inc a) *
            if ha : (inc a).1 < m then
              if hj' : last.1 < m then V'⁻¹ ⟨(inc a).1, ha⟩ ⟨last.1, hj'⟩ else 0
            else if hj' : last.1 < m then (A₁ + Matrix.diagonal d₁) last (inc ⟨last.1, hj'⟩) else 0) = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          simp [hlast_ge]
        have hil : i ≠ last := Fin.ne_of_val_ne (by simp [last]; lia)
        have hcol1' : A₁ i last = 0 := hcol1 i
        rw [hzero, hcol1']
        simp [hil]
    · have hi_last : i = last := Fin.ext (by lia)
      subst hi_last
      have hP_m : ∀ f : Fin m → ℂ, (∑ a : Fin m, P₀ last (inc a) * f a) = 0 := fun f => by
        refine Finset.sum_eq_zero fun a _ => ?_
        have hne : inc a ≠ last := Fin.ne_of_val_ne (by simp [inc, last]; lia)
        simp [P₀, inc, last, hne]
      rw [hP_m, zero_add]
      have hP_ll : P₀ last last = 1 := by simp [P₀, last]
      rw [hP_ll, one_mul]
      by_cases hj : j.1 < m
      · simp [hj, inc, hlast_ge, Matrix.diagonal_apply]
      · have hj_last : j = last := Fin.ext (by lia)
        subst hj_last
        have hcol_ll : A₁ last last = 0 := hcol1 last
        simp [hlast_ge, hcol_ll, hd1_last]
  have hPB2Q : P₀ * B₂ * Q₀ = A₂ + Matrix.diagonal d₂ := by
    ext i j
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.diagonal_apply]
    have hBQ : ∀ (a : Fin n), (∑ b : Fin n, B₂ a b * Q₀ b j) =
        if ha : a.1 < m then (if hj : j.1 < m then μ ⟨a.1, ha⟩ * V'⁻¹ ⟨a.1, ha⟩ ⟨j.1, hj⟩ else 0)
        else (if hj : j.1 < m then (A₂ + Matrix.diagonal d₂) last (inc ⟨j.1, hj⟩) else 0) := by
      intro a
      rw [block_split]
      by_cases ha : a.1 < m
      · have hlast0 : B₂ a last * Q₀ last j = 0 := by simp [B₂, ha, hlast_ge]
        rw [hlast0, add_zero]
        by_cases hj : j.1 < m
        · simp only [ha, ↓reduceDIte, hj]
          rw [Finset.sum_eq_single ⟨a.1, ha⟩]
          · simp [B₂, Q₀, inc, ha, hj]
          · intro b _ hba
            have hne : a ≠ inc b := fun h => hba (Fin.ext (by simp [inc, h]))
            simp [B₂, ha, hinc b, hne]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · simp only [ha, ↓reduceDIte, hj]
          refine Finset.sum_eq_zero fun b _ => ?_
          simp [Q₀, hinc b, hj]
      · have hlast0 : B₂ a last * Q₀ last j = 0 := by simp [B₂, ha, hlast_ge]
        rw [hlast0, add_zero]
        by_cases hj : j.1 < m
        · simp only [ha, ↓reduceDIte, hj]
          calc ∑ b : Fin m, B₂ a (inc b) * Q₀ (inc b) j
              = ∑ b : Fin m, v_row b * V'⁻¹ b ⟨j.1, hj⟩ := by
                refine Finset.sum_congr rfl fun b _ => ?_
                simp [B₂, Q₀, inc, ha, hinc b, hj]
            _ = ∑ b : Fin m, (∑ k : Fin m, (A₂ + Matrix.diagonal d₂) last (inc k) * V' k b) *
                  V'⁻¹ b ⟨j.1, hj⟩ := rfl
            _ = ∑ k : Fin m, (A₂ + Matrix.diagonal d₂) last (inc k) *
                  (V' * V'⁻¹) k ⟨j.1, hj⟩ := by
                simp_rw [Finset.sum_mul, Matrix.mul_apply, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => by ring
            _ = (A₂ + Matrix.diagonal d₂) last (inc ⟨j.1, hj⟩) := by
                rw [Matrix.mul_nonsing_inv _ hVu]
                simp [Matrix.one_apply]
        · simp only [ha, ↓reduceDIte, hj]
          refine Finset.sum_eq_zero fun b _ => ?_
          simp [Q₀, hinc b, hj]
    rw [block_split]
    simp_rw [hBQ]
    by_cases hi : i.1 < m
    · have hP_last : P₀ i last = 0 := by simp [P₀, hi, hlast_ge]
      rw [hP_last, zero_mul, add_zero]
      by_cases hj : j.1 < m
      · have hsum_m : (∑ a : Fin m, P₀ i (inc a) *
            if ha : (inc a).1 < m then
              if hj' : j.1 < m then μ ⟨(inc a).1, ha⟩ * V'⁻¹ ⟨(inc a).1, ha⟩ ⟨j.1, hj'⟩ else 0
            else if hj' : j.1 < m then (A₂ + Matrix.diagonal d₂) last (inc ⟨j.1, hj'⟩) else 0) =
            (W' * Matrix.diagonal μ * V'⁻¹) ⟨i.1, hi⟩ ⟨j.1, hj⟩ := by
          rw [Matrix.mul_assoc, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Matrix.diagonal_mul]
          simp [P₀, inc, hi, hinc a, hj]
        rw [hsum_m, hWμV]
        simp only [U₂', A₂', inc, d₂, Matrix.add_apply, Matrix.of_apply, Matrix.diagonal_apply, hi, ↓reduceDIte]
        by_cases hij : i = j
        · subst hij; simp
        · have heq' : (⟨i.1, hi⟩ : Fin m) ≠ ⟨j.1, hj⟩ := fun h => hij (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
          simp [hij, heq']
      · have hj_last : j = last := Fin.ext (by lia)
        subst hj_last
        have hzero : (∑ a : Fin m, P₀ i (inc a) *
            if ha : (inc a).1 < m then
              if hj' : last.1 < m then μ ⟨(inc a).1, ha⟩ * V'⁻¹ ⟨(inc a).1, ha⟩ ⟨last.1, hj'⟩ else 0
            else if hj' : last.1 < m then (A₂ + Matrix.diagonal d₂) last (inc ⟨last.1, hj'⟩) else 0) = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          simp [hlast_ge]
        have hil : i ≠ last := Fin.ne_of_val_ne (by simp [last]; lia)
        have hcol2' : A₂ i last = 0 := hcol2 i
        rw [hzero, hcol2']
        simp [hil]
    · have hi_last : i = last := Fin.ext (by lia)
      subst hi_last
      have hP_m : ∀ f : Fin m → ℂ, (∑ a : Fin m, P₀ last (inc a) * f a) = 0 := fun f => by
        refine Finset.sum_eq_zero fun a _ => ?_
        have hne : inc a ≠ last := Fin.ne_of_val_ne (by simp [inc, last]; lia)
        simp [P₀, inc, last, hne]
      rw [hP_m, zero_add]
      have hP_ll : P₀ last last = 1 := by simp [P₀, last]
      rw [hP_ll, one_mul]
      by_cases hj : j.1 < m
      · simp [hj, inc, hlast_ge, Matrix.diagonal_apply]
      · have hj_last : j = last := Fin.ext (by lia)
        subst hj_last
        have hcol_ll : A₂ last last = 0 := hcol2 last
        simp [hlast_ge, hcol_ll, hd2_last]
  obtain ⟨lam, hlam⟩ := Infinite.exists_notMem_finset (Finset.univ.image μ)
  have hlam_ne : ∀ j : Fin m, lam - μ j ≠ 0 := fun j h =>
    hlam (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, (sub_eq_zero.mp h).symm⟩)
  let β : Fin m → ℂ := fun j => (v_row j - μ j * u_row j) / (lam - μ j)
  let α : Fin m → ℂ := fun j => u_row j - β j
  have hB12 : TripleRankLe n B₁ B₂ 0 := by
    let u_fac : Fin n → Fin n → ℂ := fun t i =>
      if ht : t.1 < m then (if i = t then 1 else if i = last then α ⟨t.1, ht⟩ else 0)
      else (if i = last then 1 else 0)
    let v_fac : Fin n → Fin n → ℂ := fun t j =>
      if t.1 < m then (if j = t then 1 else 0)
      else (if hj : j.1 < m then β ⟨j.1, hj⟩ else 0)
    let w_fac : Fin n → Fin 3 → ℂ := fun t k =>
      if ht : t.1 < m then ![1, μ ⟨t.1, ht⟩, 0] k else ![1, lam, 0] k
    refine ⟨u_fac, v_fac, w_fac, ?_, ?_, ?_⟩
    · ext i j
      rw [Matrix.sum_apply, block_split]
      by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
      · have hlast0 : (w_fac last 0 • outerVec (u_fac last) (v_fac last)) i j = 0 := by
          have hil : i ≠ last := Fin.ne_of_val_ne (by simp [last]; lia)
          simp [u_fac, hlast_ge, hil]
        rw [hlast0, add_zero, Finset.sum_eq_single ⟨j.1, hj⟩]
        · by_cases hij : i = j
          · subst hij; simp [B₁, u_fac, v_fac, w_fac, inc, hi]
          · have hil : i ≠ last := Fin.ne_of_val_ne (by simp [last]; lia)
            simp [B₁, u_fac, v_fac, w_fac, inc, hi, hj, hij, hil]
        · intro t _ htj
          have hjt : j ≠ inc t := fun h => htj (Fin.ext (by simp [inc, h]))
          simp [v_fac, inc, hjt, hinc t]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · have hlast0 : (w_fac last 0 • outerVec (u_fac last) (v_fac last)) i j = 0 := by
          simp [v_fac, hlast_ge, hj]
        have hm0 : ∑ t : Fin m, (w_fac (inc t) 0 • outerVec (u_fac (inc t)) (v_fac (inc t))) i j = 0 := by
          refine Finset.sum_eq_zero fun t _ => ?_
          have hjt : j ≠ inc t := Fin.ne_of_val_ne (by simp [inc]; lia)
          simp [v_fac, inc, hjt, hinc t]
        rw [hm0, hlast0, add_zero]
        simp [B₁, hi, hj]
      · have hil : i = last := Fin.ext (by lia)
        subst hil
        have hlast0 : (w_fac last 0 • outerVec (u_fac last) (v_fac last)) last j = β ⟨j.1, hj⟩ := by
          simp [w_fac, u_fac, v_fac, hlast_ge, hj]
        rw [hlast0, Finset.sum_eq_single ⟨j.1, hj⟩]
        · have htl : last ≠ inc ⟨j.1, hj⟩ := Fin.ne_of_val_ne (by simp [inc, last]; lia)
          simp only [Matrix.smul_apply, smul_eq_mul, outerVec_apply, u_fac, v_fac, w_fac,
            inc, htl, hj, ↓reduceDIte, ↓reduceIte, mul_one, one_mul, Matrix.cons_val_zero]
          simp [B₁, hlast_ge, hj, α]
        · intro t _ htj
          have hjt : j ≠ inc t := fun h => htj (Fin.ext (by simp [inc, h]))
          simp [v_fac, inc, hjt, hinc t]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · have hlast0 : (w_fac last 0 • outerVec (u_fac last) (v_fac last)) i j = 0 := by
          simp [v_fac, hlast_ge, hj]
        have hm0 : ∑ t : Fin m, (w_fac (inc t) 0 • outerVec (u_fac (inc t)) (v_fac (inc t))) i j = 0 := by
          refine Finset.sum_eq_zero fun t _ => ?_
          have hjt : j ≠ inc t := Fin.ne_of_val_ne (by simp [inc]; lia)
          simp [v_fac, inc, hjt, hinc t]
        rw [hm0, hlast0, add_zero]
        simp [B₁, hi, hj]
    · ext i j
      rw [Matrix.sum_apply, block_split]
      by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
      · have hlast0 : (w_fac last 1 • outerVec (u_fac last) (v_fac last)) i j = 0 := by
          have hil : i ≠ last := Fin.ne_of_val_ne (by simp [last]; lia)
          simp [u_fac, hlast_ge, hil]
        rw [hlast0, add_zero, Finset.sum_eq_single ⟨j.1, hj⟩]
        · by_cases hij : i = j
          · subst hij; simp [B₂, u_fac, v_fac, w_fac, inc, hi]
          · have hil : i ≠ last := Fin.ne_of_val_ne (by simp [last]; lia)
            simp [B₂, u_fac, v_fac, w_fac, inc, hi, hij, hil]
        · intro t _ htj
          have hjt : j ≠ inc t := fun h => htj (Fin.ext (by simp [inc, h]))
          simp [v_fac, inc, hjt, hinc t]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · have hlast0 : (w_fac last 1 • outerVec (u_fac last) (v_fac last)) i j = 0 := by
          simp [v_fac, hlast_ge, hj]
        have hm0 : ∑ t : Fin m, (w_fac (inc t) 1 • outerVec (u_fac (inc t)) (v_fac (inc t))) i j = 0 := by
          refine Finset.sum_eq_zero fun t _ => ?_
          have hjt : j ≠ inc t := Fin.ne_of_val_ne (by simp [inc]; lia)
          simp [v_fac, inc, hjt, hinc t]
        rw [hm0, hlast0, add_zero]
        simp [B₂, hi, hj]
      · have hil : i = last := Fin.ext (by lia)
        subst hil
        have hlast0 : (w_fac last 1 • outerVec (u_fac last) (v_fac last)) last j =
            lam * β ⟨j.1, hj⟩ := by
          simp [w_fac, u_fac, v_fac, hlast_ge, hj]
        rw [hlast0, Finset.sum_eq_single ⟨j.1, hj⟩]
        · have htl : last ≠ inc ⟨j.1, hj⟩ := Fin.ne_of_val_ne (by simp [inc, last]; lia)
          simp only [Matrix.smul_apply, smul_eq_mul, outerVec_apply, u_fac, v_fac, w_fac,
            inc, htl, hj, ↓reduceDIte, ↓reduceIte, mul_one, Matrix.cons_val_one, Matrix.cons_val_zero]
          have hcalc : μ ⟨j.1, hj⟩ * α ⟨j.1, hj⟩ + lam * β ⟨j.1, hj⟩ = v_row ⟨j.1, hj⟩ := by
            have hne := hlam_ne ⟨j.1, hj⟩
            simp only [α, β]
            field_simp [hne]
            ring
          simpa [B₂, hlast_ge, hj] using hcalc.symm
        · intro t _ htj
          have hjt : j ≠ inc t := fun h => htj (Fin.ext (by simp [inc, h]))
          simp [v_fac, inc, hjt, hinc t]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · have hlast0 : (w_fac last 1 • outerVec (u_fac last) (v_fac last)) i j = 0 := by
          simp [v_fac, hlast_ge, hj]
        have hm0 : ∑ t : Fin m, (w_fac (inc t) 1 • outerVec (u_fac (inc t)) (v_fac (inc t))) i j = 0 := by
          refine Finset.sum_eq_zero fun t _ => ?_
          have hjt : j ≠ inc t := Fin.ne_of_val_ne (by simp [inc]; lia)
          simp [v_fac, inc, hjt, hinc t]
        rw [hm0, hlast0, add_zero]
        simp [B₂, hi, hj]
    · ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, outerVec_apply, Matrix.zero_apply]
      symm
      refine Finset.sum_eq_zero fun t _ => ?_
      by_cases ht : t.1 < m <;> simp [w_fac, ht]
  have hLifted : TripleRankLe n (A₁ + Matrix.diagonal d₁) (A₂ + Matrix.diagonal d₂) 0 := by
    rw [← hPB1Q, ← hPB2Q, show (0 : Matrix (Fin n) (Fin n) ℂ) = P₀ * 0 * Q₀ by simp]
    exact tripleRankLe_mul P₀ Q₀ hB12
  have hdiag : TripleRankLe (n - 1) (-Matrix.diagonal d₁) (-Matrix.diagonal d₂) (Matrix.diagonal d₃) := by
    have heq1 : -Matrix.diagonal d₁ = Matrix.diagonal (-d₁) := by ext i j; by_cases hij : i = j <;> simp [hij]
    have heq2 : -Matrix.diagonal d₂ = Matrix.diagonal (-d₂) := by ext i j; by_cases hij : i = j <;> simp [hij]
    rw [heq1, heq2]
    exact tripleRankLe_diag_erase last (-d₁) (-d₂) d₃
      (neg_eq_zero.mpr hd1_last) (neg_eq_zero.mpr hd2_last) hd3
  have hsum := tripleRankLe_add hLifted hdiag
  have heq : n + (n - 1) = 2 * n - 1 := by lia
  rw [heq] at hsum
  have hclean1 : A₁ + Matrix.diagonal d₁ + -Matrix.diagonal d₁ = A₁ :=
    add_neg_cancel_right A₁ (Matrix.diagonal d₁)
  have hclean2 : A₂ + Matrix.diagonal d₂ + -Matrix.diagonal d₂ = A₂ :=
    add_neg_cancel_right A₂ (Matrix.diagonal d₂)
  have hclean3 : (0 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal d₃ = Matrix.diagonal d₃ := zero_add _
  rwa [hclean1, hclean2, hclean3] at hsum

end BaseAndZeroCases

section PrepLemmaAndAllDep

/-- `arXiv:0806.4048` Lemma 4.4 (adapted): given `2 ≤ r`, linearly independent `a₁, a₂ : Fin r → ℂ`,
and nonzero `b₁ : Fin r → ℂ`, there is an invertible `r × r` matrix `P` aligning entry `r - 1`
for Case (b) of Lemma 3.1. -/
private lemma lem_prep_as_lemma3 {r : ℕ} (hr : 2 ≤ r) (a₁ a₂ b₁ b₂ : Fin r → ℂ)
    (hb1 : b₁ ≠ 0) (hli : ∀ c₁ c₂ : ℂ, c₁ • a₁ + c₂ • a₂ = 0 → c₁ = 0 ∧ c₂ = 0) :
    ∃ P : Matrix (Fin r) (Fin r) ℂ, P.det ≠ 0 ∧
      (P *ᵥ a₁) ⟨r - 1, by lia⟩ ≠ 0 ∧
      (b₁ ᵥ* P⁻¹) ⟨r - 1, by lia⟩ ≠ 0 ∧
      (P *ᵥ a₂) ⟨r - 1, by lia⟩ / (P *ᵥ a₁) ⟨r - 1, by lia⟩ ≠
        (b₂ ᵥ* P⁻¹) ⟨r - 1, by lia⟩ / (b₁ ᵥ* P⁻¹) ⟨r - 1, by lia⟩ := by
  let k₁ : Fin r := ⟨r - 2, by lia⟩
  let k₂ : Fin r := ⟨r - 1, by lia⟩
  have hkk : k₁ ≠ k₂ := Fin.ne_of_val_ne (by simp [k₁, k₂]; lia)
  have ha1 : a₁ ≠ 0 := by
    intro h0
    exact one_ne_zero (hli 1 0 (by simp [h0])).1
  obtain ⟨j₀, hj0⟩ := Function.ne_iff.mp ha1
  obtain ⟨i₀, hi0⟩ := Function.ne_iff.mp hb1
  obtain ⟨j₁, j₂, hj12, hminor⟩ := linear_indep_two_minor a₁ a₂ hli
  obtain ⟨σ, hσ1, hσ2⟩ := equiv_two_elts hkk hj12
  let P_cond : Fin 5 → ∀ {R : Type} [CommRing R] [Algebra ℂ R], Matrix (Fin r) (Fin r) R → R :=
    fun idx {R} _ _ M => match idx with
      | 0 => M.det
      | 1 => ∑ j : Fin r, M k₁ j * algebraMap ℂ R (a₁ j)
      | 2 => ∑ j : Fin r, M k₂ j * algebraMap ℂ R (a₁ j)
      | 3 => ∑ i : Fin r, algebraMap ℂ R (b₁ i) * M.adjugate i k₂
      | 4 => (∑ j : Fin r, M k₁ j * algebraMap ℂ R (a₁ j)) *
               (∑ j : Fin r, M k₂ j * algebraMap ℂ R (a₂ j)) -
             (∑ j : Fin r, M k₁ j * algebraMap ℂ R (a₂ j)) *
               (∑ j : Fin r, M k₂ j * algebraMap ℂ R (a₁ j))
  have hmap : ∀ (idx : Fin 5) (t : ℂ)
      (M : Matrix (Fin r) (Fin r) (Polynomial ℂ)),
      (Polynomial.evalRingHom t) (P_cond idx M) =
        P_cond idx ((Polynomial.evalRingHom t).mapMatrix M) := by
    intro idx t M
    let φ := Polynomial.evalRingHom t
    have hφc : ∀ c : ℂ, φ (algebraMap ℂ (Polynomial ℂ) c) = c := fun c => by simp [φ]
    fin_cases idx
    · exact RingHom.map_det φ M
    · simp only [P_cond, map_sum, map_mul, RingHom.mapMatrix_apply, Matrix.map_apply]
      simp [Algebra.algebraMap_self]
    · simp only [P_cond, map_sum, map_mul, RingHom.mapMatrix_apply, Matrix.map_apply]
      simp [Algebra.algebraMap_self]
    · dsimp only [P_cond]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, hφc]
      have hadj : φ (M.adjugate i k₂) = (φ.mapMatrix M).adjugate i k₂ := by
        rw [← RingHom.map_adjugate φ M]; rfl
      rw [hadj]
      simp only [φ, Algebra.algebraMap_self, RingHom.id_apply,
        RingHom.mapMatrix_apply, Polynomial.coe_evalRingHom]
    · simp only [P_cond, map_sub, map_mul, map_sum, RingHom.mapMatrix_apply, Matrix.map_apply]
      simp [Algebra.algebraMap_self]
  let C_mat : Fin 5 → Matrix (Fin r) (Fin r) ℂ :=
    ![1, permMat (Equiv.swap k₁ j₀), permMat (Equiv.swap k₂ j₀),
      permMat (Equiv.swap i₀ k₂), permMat σ]
  have hC : ∀ idx : Fin 5, P_cond idx (C_mat idx) ≠ 0 := by
    intro idx
    fin_cases idx <;> dsimp [P_cond, C_mat]
    · rw [Matrix.det_one]; exact one_ne_zero
    · change (∑ j : Fin r, permMat (Equiv.swap k₁ j₀) k₁ j * a₁ j) ≠ 0
      have hm : (∑ j : Fin r, permMat (Equiv.swap k₁ j₀) k₁ j * a₁ j) = a₁ j₀ := by
        have hv := permMat_mulVec (Equiv.swap k₁ j₀) a₁ k₁
        rw [Equiv.swap_apply_left] at hv
        exact hv
      rw [hm]; exact hj0
    · change (∑ j : Fin r, permMat (Equiv.swap k₂ j₀) k₂ j * a₁ j) ≠ 0
      have hm : (∑ j : Fin r, permMat (Equiv.swap k₂ j₀) k₂ j * a₁ j) = a₁ j₀ := by
        have hv := permMat_mulVec (Equiv.swap k₂ j₀) a₁ k₂
        rw [Equiv.swap_apply_left] at hv
        exact hv
      rw [hm]; exact hj0
    · let τ := Equiv.swap i₀ k₂
      let S := permMat τ
      have hSdet : S.det ≠ 0 := permMat_det_ne_zero τ
      have hSu : IsUnit S.det := isUnit_iff_ne_zero.mpr hSdet
      have hadj : S.adjugate = S.det • S⁻¹ := by
        calc S.adjugate = S⁻¹ * (S * S.adjugate) := by
              rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hSu, Matrix.one_mul]
          _ = S⁻¹ * (S.det • 1) := by rw [Matrix.mul_adjugate]
          _ = S.det • S⁻¹ := by simp
      have hm : (∑ i : Fin r, b₁ i * S.adjugate i k₂) = S.det * (b₁ ᵥ* S⁻¹) k₂ := by
        rw [hadj]
        simp [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_left_comm]
      have hbτ : (b₁ ᵥ* S⁻¹) k₂ = b₁ i₀ := by
        simpa [S, τ, Equiv.swap_apply_right] using vecMul_permMat_inv τ b₁ k₂
      change (∑ i : Fin r, b₁ i * S.adjugate i k₂) ≠ 0
      rw [hm, hbτ]
      exact mul_ne_zero hSdet hi0
    · change (∑ j : Fin r, permMat σ k₁ j * a₁ j) * (∑ j : Fin r, permMat σ k₂ j * a₂ j) -
          (∑ j : Fin r, permMat σ k₁ j * a₂ j) * (∑ j : Fin r, permMat σ k₂ j * a₁ j) ≠ 0
      have hm11 : (∑ j : Fin r, permMat σ k₁ j * a₁ j) = a₁ j₁ := by
        have hv := permMat_mulVec σ a₁ k₁; rwa [hσ1] at hv
      have hm12 : (∑ j : Fin r, permMat σ k₁ j * a₂ j) = a₂ j₁ := by
        have hv := permMat_mulVec σ a₂ k₁; rwa [hσ1] at hv
      have hm21 : (∑ j : Fin r, permMat σ k₂ j * a₁ j) = a₁ j₂ := by
        have hv := permMat_mulVec σ a₁ k₂; rwa [hσ2] at hv
      have hm22 : (∑ j : Fin r, permMat σ k₂ j * a₂ j) = a₂ j₂ := by
        have hv := permMat_mulVec σ a₂ k₂; rwa [hσ2] at hv
      have hminor_comm : a₁ j₁ * a₂ j₂ - a₂ j₁ * a₁ j₂ ≠ 0 := by
        rwa [mul_comm (a₂ j₁)]
      rw [hm11, hm12, hm21, hm22]
      exact hminor_comm
  obtain ⟨Q₁, hQ1⟩ := exists_matrix_of_poly_witnesses P_cond hmap C_mat hC
  have hQ1_det : Q₁.det ≠ 0 := by simpa [P_cond] using hQ1 0
  let a'₁ := Q₁ *ᵥ a₁
  let a'₂ := Q₁ *ᵥ a₂
  let b'₁ := b₁ ᵥ* Q₁⁻¹
  let b'₂ := b₂ ᵥ* Q₁⁻¹
  have ha1_k1 : a'₁ k₁ ≠ 0 := by simpa [P_cond, a'₁, Matrix.mulVec, dotProduct] using hQ1 1
  have ha1_k2 : a'₁ k₂ ≠ 0 := by simpa [P_cond, a'₁, Matrix.mulVec, dotProduct] using hQ1 2
  have hb1_k2 : b'₁ k₂ ≠ 0 := by
    have hQu : IsUnit Q₁.det := isUnit_iff_ne_zero.mpr hQ1_det
    have hadj : Q₁.adjugate = Q₁.det • Q₁⁻¹ := by
      calc Q₁.adjugate = Q₁⁻¹ * (Q₁ * Q₁.adjugate) := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQu, Matrix.one_mul]
        _ = Q₁⁻¹ * (Q₁.det • 1) := by rw [Matrix.mul_adjugate]
        _ = Q₁.det • Q₁⁻¹ := by simp
    have h3 : (∑ i : Fin r, b₁ i * Q₁.adjugate i k₂) ≠ 0 := by
      simpa [P_cond] using hQ1 3
    have hm : (∑ i : Fin r, b₁ i * Q₁.adjugate i k₂) = Q₁.det * b'₁ k₂ := by
      rw [hadj]
      simp [b'₁, Matrix.vecMul, dotProduct, Finset.mul_sum, mul_left_comm]
    rw [hm] at h3
    exact (mul_ne_zero_iff.mp h3).2
  have hminor' : a'₁ k₁ * a'₂ k₂ - a'₁ k₂ * a'₂ k₁ ≠ 0 := by
    have h4 : (∑ j : Fin r, Q₁ k₁ j * a₁ j) * (∑ j : Fin r, Q₁ k₂ j * a₂ j) -
        (∑ j : Fin r, Q₁ k₁ j * a₂ j) * (∑ j : Fin r, Q₁ k₂ j * a₁ j) ≠ 0 := by
      simpa [P_cond] using hQ1 4
    have h4' : a'₁ k₁ * a'₂ k₂ - a'₂ k₁ * a'₁ k₂ ≠ 0 := by
      simpa [a'₁, a'₂, Matrix.mulVec, dotProduct] using h4
    rwa [mul_comm (a'₁ k₂)]
  by_cases hratio : a'₂ k₂ / a'₁ k₂ ≠ b'₂ k₂ / b'₁ k₂
  · exact ⟨Q₁, hQ1_det, ha1_k2, hb1_k2, hratio⟩
  · push Not at hratio
    let t : ℂ := if a'₁ k₂ + a'₁ k₁ = 0 then 2 else 1
    have ht0 : t ≠ 0 := by
      by_cases hsum : a'₁ k₂ + a'₁ k₁ = 0 <;> simp [t, hsum]
    have hna : a'₁ k₂ + t * a'₁ k₁ ≠ 0 := by
      by_cases hsum : a'₁ k₂ + a'₁ k₁ = 0
      · simp only [t, hsum, ↓reduceIte]
        intro h2
        apply ha1_k1
        linear_combination h2 - hsum
      · simp [t, hsum]
    let M_nil : Matrix (Fin r) (Fin r) ℂ :=
      Matrix.of fun i j => if i = k₂ ∧ j = k₁ then t else 0
    have hM_sq : M_nil * M_nil = 0 := by
      ext i j
      simp only [Matrix.mul_apply, M_nil, Matrix.of_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hxk1 : x = k₁
      · subst hxk1; simp [hkk]
      · simp [hxk1]
    let Q₂ : Matrix (Fin r) (Fin r) ℂ := 1 + M_nil
    let Q₂inv : Matrix (Fin r) (Fin r) ℂ := 1 - M_nil
    have hQ2_mul : Q₂ * Q₂inv = 1 := by
      calc (1 + M_nil) * (1 - M_nil)
          = 1 - M_nil * M_nil := by noncomm_ring
        _ = 1 := by rw [hM_sq, sub_zero]
    have hQ2inv_mul : Q₂inv * Q₂ = 1 := by
      calc (1 - M_nil) * (1 + M_nil)
          = 1 - M_nil * M_nil := by noncomm_ring
        _ = 1 := by rw [hM_sq, sub_zero]
    have hQ2_det : Q₂.det ≠ 0 := by
      intro h0
      have h1 : (Q₂ * Q₂inv).det = (1 : Matrix (Fin r) (Fin r) ℂ).det := by rw [hQ2_mul]
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
      exact zero_ne_one h1
    have hQ2_inv : Q₂⁻¹ = Q₂inv := Matrix.inv_eq_left_inv hQ2inv_mul
    let P := Q₂ * Q₁
    have hP_det : P.det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hQ2_det hQ1_det
    have hP_inv : P⁻¹ = Q₁⁻¹ * Q₂⁻¹ :=
      Matrix.mul_inv_rev Q₂ Q₁
    have hQ2_vec : ∀ v : Fin r → ℂ, (Q₂ *ᵥ v) k₂ = v k₂ + t * v k₁ := fun v => by
      dsimp [Q₂]
      rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
      congr 1
      simp only [M_nil, Matrix.mulVec, dotProduct, Matrix.of_apply]
      rw [Finset.sum_eq_single k₁]
      · simp
      · intro x _ hxk1
        simp [hxk1]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hPa1 : (P *ᵥ a₁) k₂ = a'₁ k₂ + t * a'₁ k₁ := by
      rw [← Matrix.mulVec_mulVec]
      exact hQ2_vec a'₁
    have hPa2 : (P *ᵥ a₂) k₂ = a'₂ k₂ + t * a'₂ k₁ := by
      rw [← Matrix.mulVec_mulVec]
      exact hQ2_vec a'₂
    have hb_pres : ∀ b : Fin r → ℂ, (b ᵥ* P⁻¹) k₂ = (b ᵥ* Q₁⁻¹) k₂ := fun b => by
      rw [hP_inv, ← Matrix.vecMul_vecMul, hQ2_inv]
      simp only [Q₂inv, M_nil, Matrix.vecMul, dotProduct, Matrix.sub_apply, Matrix.one_apply,
        Matrix.of_apply]
      rw [Finset.sum_eq_single k₂]
      · simp [hkk.symm]
      · intro x _ hxk2
        simp [hxk2, hkk.symm]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    refine ⟨P, hP_det, ?_, ?_, ?_⟩
    · rwa [hPa1]
    · rw [hb_pres b₁]; exact hb1_k2
    · rw [hPa1, hPa2, hb_pres b₁, hb_pres b₂]
      intro hnew
      have heq1 : a'₂ k₂ + t * a'₂ k₁ = (b'₂ k₂ / b'₁ k₂) * (a'₁ k₂ + t * a'₁ k₁) :=
        (div_eq_iff hna).mp hnew
      have heq2 : a'₂ k₂ = (b'₂ k₂ / b'₁ k₂) * a'₁ k₂ := (div_eq_iff ha1_k2).mp hratio
      have heq3 : t * a'₂ k₁ = t * ((b'₂ k₂ / b'₁ k₂) * a'₁ k₁) := by
        linear_combination heq1 - heq2
      have ha2_k1 : a'₂ k₁ = (b'₂ k₂ / b'₁ k₂) * a'₁ k₁ := mul_left_cancel₀ ht0 heq3
      apply hminor'
      rw [heq2, ha2_k1]
      ring

private lemma blockEmbed_tripleRankLe {n r k : ℕ}
    {M₁ M₂ M₃ : Matrix (Fin r) (Fin r) ℂ} (h : TripleRankLe k M₁ M₂ M₃) :
    TripleRankLe k
      (Matrix.of fun i j : Fin n => if hi : i.1 < r then if hj : j.1 < r then M₁ ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0)
      (Matrix.of fun i j : Fin n => if hi : i.1 < r then if hj : j.1 < r then M₂ ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0)
      (Matrix.of fun i j : Fin n => if hi : i.1 < r then if hj : j.1 < r then M₃ ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0) := by
  rcases h with ⟨u, v, w, h1, h2, h3⟩
  refine ⟨fun t i => if hi : i.1 < r then u t ⟨i.1, hi⟩ else 0,
    fun t j => if hj : j.1 < r then v t ⟨j.1, hj⟩ else 0, w, ?_, ?_, ?_⟩
  · ext i j
    by_cases hi : i.1 < r <;> by_cases hj : j.1 < r
    · have hij := congrFun (congrFun h1 ⟨i.1, hi⟩) ⟨j.1, hj⟩
      simpa [hi, hj, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, outerVec_apply] using hij
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
  · ext i j
    by_cases hi : i.1 < r <;> by_cases hj : j.1 < r
    · have hij := congrFun (congrFun h2 ⟨i.1, hi⟩) ⟨j.1, hj⟩
      simpa [hi, hj, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, outerVec_apply] using hij
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
  · ext i j
    by_cases hi : i.1 < r <;> by_cases hj : j.1 < r
    · have hij := congrFun (congrFun h3 ⟨i.1, hi⟩) ⟨j.1, hj⟩
      simpa [hi, hj, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, outerVec_apply] using hij
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]

/-- Case 4 helper: when every column `j ≥ r` and every row `i ≥ r` of `(A₁, A₂)` in the
off-diagonal blocks is linearly dependent, and bottom-right entries vanish, the IH on the
`r × r` block gives `TripleRankLe (2 * n - 1) A₁ A₂ (diagonal d₃)`. -/
private lemma tripleRankLe_case_all_dep {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r < n)
    (A₁ A₂ : Matrix (Fin n) (Fin n) ℂ)
    (hIH : TripleRankLe (2 * r - 1)
      (Matrix.of fun i j : Fin r => A₁ ⟨i.1, by lia⟩ ⟨j.1, by lia⟩)
      (Matrix.of fun i j : Fin r => A₂ ⟨i.1, by lia⟩ ⟨j.1, by lia⟩)
      (Matrix.of fun i j : Fin r =>
        (Matrix.diagonal fun a : Fin n => if a.1 < r then (1 : ℂ) else 0) ⟨i.1, by lia⟩ ⟨j.1, by lia⟩))
    (hbr : ∀ i j : Fin n, r ≤ i.1 → r ≤ j.1 → A₁ i j = 0 ∧ A₂ i j = 0)
    (hcol_dep : ∀ j : Fin n, r ≤ j.1 →
      ∃ (u : Fin r → ℂ) (c₁ c₂ : ℂ),
        (fun i : Fin r => A₁ ⟨i.1, by lia⟩ j) = c₁ • u ∧
        (fun i : Fin r => A₂ ⟨i.1, by lia⟩ j) = c₂ • u)
    (hrow_dep : ∀ i : Fin n, r ≤ i.1 →
      ∃ (v : Fin r → ℂ) (d₁ d₂ : ℂ),
        (fun j : Fin r => A₁ i ⟨j.1, by lia⟩) = d₁ • v ∧
        (fun j : Fin r => A₂ i ⟨j.1, by lia⟩) = d₂ • v) :
    TripleRankLe (2 * n - 1) A₁ A₂
      (Matrix.diagonal fun i : Fin n => if i.1 < r then (1 : ℂ) else 0) := by
  let d₃ : Fin n → ℂ := fun i => if i.1 < r then 1 else 0
  let inc : Fin r → Fin n := fun i => ⟨i.1, lt_of_lt_of_le i.2 (le_of_lt hrn)⟩
  let TL₁ := Matrix.of fun i j : Fin n =>
    if hi : i.1 < r then if hj : j.1 < r then A₁ (inc ⟨i.1, hi⟩) (inc ⟨j.1, hj⟩) else 0 else 0
  let TL₂ := Matrix.of fun i j : Fin n =>
    if hi : i.1 < r then if hj : j.1 < r then A₂ (inc ⟨i.1, hi⟩) (inc ⟨j.1, hj⟩) else 0 else 0
  let TL₃ := Matrix.diagonal d₃
  have hTL3_eq : TL₃ = Matrix.of (fun i j : Fin n =>
      if hi : i.1 < r then if hj : j.1 < r then
        (Matrix.diagonal d₃) (inc ⟨i.1, hi⟩) (inc ⟨j.1, hj⟩)
      else 0 else 0) := by
    ext i j
    by_cases hi : i.1 < r <;> by_cases hj : j.1 < r <;> by_cases hij : i = j
    · subst hij; simp [TL₃, d₃, inc, hi]
    · simp [TL₃, d₃, inc, hi, hj, hij]
    · exfalso; subst hij; exact hj hi
    · simp [TL₃, Matrix.of_apply, hi, hj, hij]
    · exfalso; subst hij; exact hi hj
    · simp [TL₃, Matrix.of_apply, hi, hij]
    · subst hij; simp [TL₃, d₃, hi]
    · simp [TL₃, d₃, hi, hij]
  have hTL : TripleRankLe (2 * r - 1) TL₁ TL₂ TL₃ := by
    rw [hTL3_eq]
    exact blockEmbed_tripleRankLe hIH
  let m := n - r
  have hm_add : 2 * r - 1 + m + m = 2 * n - 1 := by lia
  have hcol_ex : ∀ t : Fin m, ∃ (u : Fin r → ℂ) (c₁ c₂ : ℂ),
      (fun i : Fin r => A₁ ⟨i.1, by lia⟩ ⟨r + t.1, by lia⟩) = c₁ • u ∧
      (fun i : Fin r => A₂ ⟨i.1, by lia⟩ ⟨r + t.1, by lia⟩) = c₂ • u := fun t =>
    hcol_dep ⟨r + t.1, by lia⟩ (by simp)
  choose uc c₁ c₂ hc₁ hc₂ using hcol_ex
  have hrow_ex : ∀ t : Fin m, ∃ (v : Fin r → ℂ) (d₁ d₂ : ℂ),
      (fun j : Fin r => A₁ ⟨r + t.1, by lia⟩ ⟨j.1, by lia⟩) = d₁ • v ∧
      (fun j : Fin r => A₂ ⟨r + t.1, by lia⟩ ⟨j.1, by lia⟩) = d₂ • v := fun t =>
    hrow_dep ⟨r + t.1, by lia⟩ (by simp)
  choose vr d₁ d₂ hd₁ hd₂ using hrow_ex
  let uCol : Fin m → Fin n → ℂ := fun t i => if hi : i.1 < r then uc t ⟨i.1, hi⟩ else 0
  let vCol : Fin m → Fin n → ℂ := fun t j => if j = ⟨r + t.1, by lia⟩ then 1 else 0
  let wCol : Fin m → Fin 3 → ℂ := fun t k => ![c₁ t, c₂ t, 0] k
  let C₁ := ∑ t : Fin m, wCol t 0 • outerVec (uCol t) (vCol t)
  let C₂ := ∑ t : Fin m, wCol t 1 • outerVec (uCol t) (vCol t)
  let C₃ := ∑ t : Fin m, wCol t 2 • outerVec (uCol t) (vCol t)
  have hCol : TripleRankLe m C₁ C₂ C₃ := ⟨uCol, vCol, wCol, rfl, rfl, rfl⟩
  let uRow : Fin m → Fin n → ℂ := fun t i => if i = ⟨r + t.1, by lia⟩ then 1 else 0
  let vRow : Fin m → Fin n → ℂ := fun t j => if hj : j.1 < r then vr t ⟨j.1, hj⟩ else 0
  let wRow : Fin m → Fin 3 → ℂ := fun t k => ![d₁ t, d₂ t, 0] k
  let R₁ := ∑ t : Fin m, wRow t 0 • outerVec (uRow t) (vRow t)
  let R₂ := ∑ t : Fin m, wRow t 1 • outerVec (uRow t) (vRow t)
  let R₃ := ∑ t : Fin m, wRow t 2 • outerVec (uRow t) (vRow t)
  have hRow : TripleRankLe m R₁ R₂ R₃ := ⟨uRow, vRow, wRow, rfl, rfl, rfl⟩
  have hsum := tripleRankLe_add (tripleRankLe_add hTL hCol) hRow
  rw [hm_add] at hsum
  have hA1 : TL₁ + C₁ + R₁ = A₁ := by
    ext i j
    simp only [Matrix.add_apply, C₁, R₁, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      outerVec_apply]
    by_cases hi : i.1 < r <;> by_cases hj : j.1 < r
    · have hC : ∑ t : Fin m, wCol t 0 * (uCol t i * vCol t j) = 0 :=
        Finset.sum_eq_zero fun t _ => by
          have hne : j ≠ ⟨r + t.1, by lia⟩ := Fin.ne_of_val_ne (by simp; lia)
          simp [vCol, hne]
      have hR : ∑ t : Fin m, wRow t 0 * (uRow t i * vRow t j) = 0 :=
        Finset.sum_eq_zero fun t _ => by
          have hne : i ≠ ⟨r + t.1, by lia⟩ := Fin.ne_of_val_ne (by simp; lia)
          simp [uRow, hne]
      simp [TL₁, inc, hi, hj, hC, hR]
    · have hTL0 : TL₁ i j = 0 := by simp [TL₁, hi, hj]
      have hR : ∑ t : Fin m, wRow t 0 * (uRow t i * vRow t j) = 0 :=
        Finset.sum_eq_zero fun t _ => by
          have hne : i ≠ ⟨r + t.1, by lia⟩ := Fin.ne_of_val_ne (by simp; lia)
          simp [uRow, hne]
      let tj : Fin m := ⟨j.1 - r, by lia⟩
      have hC : ∑ t : Fin m, wCol t 0 * (uCol t i * vCol t j) =
          c₁ tj * uc tj ⟨i.1, hi⟩ := by
        rw [Finset.sum_eq_single tj]
        · have hj_eq : j = ⟨r + tj.1, by lia⟩ := Fin.ext (by simp [tj]; lia)
          simp [wCol, uCol, vCol, hi, hj_eq]
        · intro t _ htj
          have hne : j ≠ ⟨r + t.1, by lia⟩ := Fin.ne_of_val_ne (by
            intro h; apply htj; exact Fin.ext (by change t.1 = j.1 - r; lia))
          simp [vCol, hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      have hmc := congrFun (hc₁ tj) ⟨i.1, hi⟩
      have hj_eq : (⟨r + tj.1, by lia⟩ : Fin n) = j := Fin.ext (by simp [tj]; lia)
      rw [hTL0, hR, add_zero, hC]
      simpa [hj_eq] using hmc.symm
    · have hTL0 : TL₁ i j = 0 := by simp [TL₁, hi]
      have hC : ∑ t : Fin m, wCol t 0 * (uCol t i * vCol t j) = 0 :=
        Finset.sum_eq_zero fun t _ => by simp [uCol, hi]
      let ti : Fin m := ⟨i.1 - r, by lia⟩
      have hR : ∑ t : Fin m, wRow t 0 * (uRow t i * vRow t j) =
          d₁ ti * vr ti ⟨j.1, hj⟩ := by
        rw [Finset.sum_eq_single ti]
        · have hi_eq : i = ⟨r + ti.1, by lia⟩ := Fin.ext (by simp [ti]; lia)
          simp [wRow, uRow, vRow, hj, hi_eq]
        · intro t _ hti
          have hne : i ≠ ⟨r + t.1, by lia⟩ := Fin.ne_of_val_ne (by
            intro h; apply hti; exact Fin.ext (by change t.1 = i.1 - r; lia))
          simp [uRow, hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      have hmr := congrFun (hd₁ ti) ⟨j.1, hj⟩
      have hi_eq : (⟨r + ti.1, by lia⟩ : Fin n) = i := Fin.ext (by simp [ti]; lia)
      rw [hTL0, hC, zero_add, hR]
      simpa [hi_eq] using hmr.symm
    · have hTL0 : TL₁ i j = 0 := by simp [TL₁, hi]
      have hC : ∑ t : Fin m, wCol t 0 * (uCol t i * vCol t j) = 0 :=
        Finset.sum_eq_zero fun t _ => by simp [uCol, hi]
      have hR : ∑ t : Fin m, wRow t 0 * (uRow t i * vRow t j) = 0 :=
        Finset.sum_eq_zero fun t _ => by simp [vRow, hj]
      rw [hTL0, hC, hR, add_zero, add_zero, (hbr i j (by lia) (by lia)).1]
  have hA2 : TL₂ + C₂ + R₂ = A₂ := by
    ext i j
    simp only [Matrix.add_apply, C₂, R₂, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      outerVec_apply]
    by_cases hi : i.1 < r <;> by_cases hj : j.1 < r
    · have hC : ∑ t : Fin m, wCol t 1 * (uCol t i * vCol t j) = 0 :=
        Finset.sum_eq_zero fun t _ => by
          have hne : j ≠ ⟨r + t.1, by lia⟩ := Fin.ne_of_val_ne (by simp; lia)
          simp [vCol, hne]
      have hR : ∑ t : Fin m, wRow t 1 * (uRow t i * vRow t j) = 0 :=
        Finset.sum_eq_zero fun t _ => by
          have hne : i ≠ ⟨r + t.1, by lia⟩ := Fin.ne_of_val_ne (by simp; lia)
          simp [uRow, hne]
      simp [TL₂, inc, hi, hj, hC, hR]
    · have hTL0 : TL₂ i j = 0 := by simp [TL₂, hi, hj]
      have hR : ∑ t : Fin m, wRow t 1 * (uRow t i * vRow t j) = 0 :=
        Finset.sum_eq_zero fun t _ => by
          have hne : i ≠ ⟨r + t.1, by lia⟩ := Fin.ne_of_val_ne (by simp; lia)
          simp [uRow, hne]
      let tj : Fin m := ⟨j.1 - r, by lia⟩
      have hC : ∑ t : Fin m, wCol t 1 * (uCol t i * vCol t j) =
          c₂ tj * uc tj ⟨i.1, hi⟩ := by
        rw [Finset.sum_eq_single tj]
        · have hj_eq : j = ⟨r + tj.1, by lia⟩ := Fin.ext (by simp [tj]; lia)
          simp [wCol, uCol, vCol, hi, hj_eq]
        · intro t _ htj
          have hne : j ≠ ⟨r + t.1, by lia⟩ := Fin.ne_of_val_ne (by
            intro h; apply htj; exact Fin.ext (by change t.1 = j.1 - r; lia))
          simp [vCol, hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      have hmc := congrFun (hc₂ tj) ⟨i.1, hi⟩
      have hj_eq : (⟨r + tj.1, by lia⟩ : Fin n) = j := Fin.ext (by simp [tj]; lia)
      rw [hTL0, hR, add_zero, hC]
      simpa [hj_eq] using hmc.symm
    · have hTL0 : TL₂ i j = 0 := by simp [TL₂, hi]
      have hC : ∑ t : Fin m, wCol t 1 * (uCol t i * vCol t j) = 0 :=
        Finset.sum_eq_zero fun t _ => by simp [uCol, hi]
      let ti : Fin m := ⟨i.1 - r, by lia⟩
      have hR : ∑ t : Fin m, wRow t 1 * (uRow t i * vRow t j) =
          d₂ ti * vr ti ⟨j.1, hj⟩ := by
        rw [Finset.sum_eq_single ti]
        · have hi_eq : i = ⟨r + ti.1, by lia⟩ := Fin.ext (by simp [ti]; lia)
          simp [wRow, uRow, vRow, hj, hi_eq]
        · intro t _ hti
          have hne : i ≠ ⟨r + t.1, by lia⟩ := Fin.ne_of_val_ne (by
            intro h; apply hti; exact Fin.ext (by change t.1 = i.1 - r; lia))
          simp [uRow, hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      have hmr := congrFun (hd₂ ti) ⟨j.1, hj⟩
      have hi_eq : (⟨r + ti.1, by lia⟩ : Fin n) = i := Fin.ext (by simp [ti]; lia)
      rw [hTL0, hC, zero_add, hR]
      simpa [hi_eq] using hmr.symm
    · have hTL0 : TL₂ i j = 0 := by simp [TL₂, hi]
      have hC : ∑ t : Fin m, wCol t 1 * (uCol t i * vCol t j) = 0 :=
        Finset.sum_eq_zero fun t _ => by simp [uCol, hi]
      have hR : ∑ t : Fin m, wRow t 1 * (uRow t i * vRow t j) = 0 :=
        Finset.sum_eq_zero fun t _ => by simp [vRow, hj]
      rw [hTL0, hC, hR, add_zero, add_zero, (hbr i j (by lia) (by lia)).2]
  have hA3 : TL₃ + C₃ + R₃ = Matrix.diagonal d₃ := by
    have hC0 : C₃ = 0 := by
      ext i j
      simp only [C₃, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, outerVec_apply,
        Matrix.zero_apply]
      exact Finset.sum_eq_zero fun t _ => by simp [wCol]
    have hR0 : R₃ = 0 := by
      ext i j
      simp only [R₃, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, outerVec_apply,
        Matrix.zero_apply]
      exact Finset.sum_eq_zero fun t _ => by simp [wRow]
    simp [TL₃, hC0, hR0]
  rwa [hA1, hA2, hA3] at hsum

end PrepLemmaAndAllDep

section MainTheorem

/-- Every triple `(A₁, A₂, A₃)` of `n × n` complex matrices (`1 ≤ n`) has CP rank at most
`2 * n - 1` (`arXiv:0806.4048`, Theorem 4.5). -/
theorem tripleRankLe_two_mul_sub_one :
    ∀ n : ℕ, 1 ≤ n → ∀ A₁ A₂ A₃ : Matrix (Fin n) (Fin n) ℂ,
      TripleRankLe (2 * n - 1) A₁ A₂ A₃ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn A₁ A₂ A₃
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simpa using tripleRankLe_one_dim A₁ A₂ A₃
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn2) with rfl | hn3
    · simpa using tripleRankLe_two_dim A₁ A₂ A₃
    have reduce_singular : ∀ B₁ B₂ B₃ : Matrix (Fin n) (Fin n) ℂ, B₃.det = 0 →
        TripleRankLe (2 * n - 1) B₁ B₂ B₃ := by
      intro B₁ B₂ B₃ hB3
      obtain ⟨r, P, Q, hr, hP, hQ, hPQ⟩ := exists_equiv_diag_rank B₃ hB3
      apply tripleRankLe_of_mul_equiv P Q hP hQ
      rw [hPQ]
      rcases Nat.eq_zero_or_pos r with rfl | hr1
      · have h0 : Matrix.diagonal (fun i : Fin n => if i.1 < 0 then (1 : ℂ) else 0) = 0 := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        rw [h0]
        exact tripleRankLe_of_zero_third hn _ _
      · obtain ⟨t, hsupp⟩ := exists_add_smul_supp_subset (P * B₁ * Q) (P * B₂ * Q)
        apply tripleRankLe_add_smul12 t
        let C₁ := P * B₁ * Q + t • (P * B₂ * Q)
        let C₂ := P * B₂ * Q
        let d₃ : Fin n → ℂ := fun i => if i.1 < r then 1 else 0
        change TripleRankLe (2 * n - 1) C₁ C₂ (Matrix.diagonal d₃)
        -- Case 1: nonzero entry of C₁ with both indices ≥ r
        by_cases hCase1 : ∃ i j : Fin n, r ≤ i.1 ∧ r ≤ j.1 ∧ C₁ i j ≠ 0
        · rcases hCase1 with ⟨i, j, hi, hj, hC1⟩
          let Q₁ := permMat (Equiv.swap i j)
          have hQ1 : Q₁.det ≠ 0 := permMat_det_ne_zero _
          have hC₁Q : (C₁ * Q₁) i i ≠ 0 := by
            have hm : (C₁ * Q₁) i i = C₁ i j := by
              simp only [Matrix.mul_apply, Q₁, permMat, Matrix.of_apply]
              rw [Finset.sum_eq_single j]
              · simp
              · intro k _ hk
                have hne : i ≠ Equiv.swap i j k := fun h =>
                  hk (by simpa [Equiv.swap_apply_left] using (congrArg (Equiv.swap i j) h).symm)
                simp [hne]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            simpa [hm] using hC1
          have hd3_swap : Matrix.diagonal d₃ * Q₁ = Matrix.diagonal d₃ := by
            ext a b
            simp only [Matrix.mul_apply, Matrix.diagonal_apply, Q₁, permMat,
              Matrix.of_apply, mul_ite, mul_one, mul_zero]
            rw [Finset.sum_eq_single a]
            · by_cases hab : a = b
              · subst hab
                have hfix : Equiv.swap i j a = a ∨ a = i ∨ a = j := by
                  by_cases hai : a = i <;> by_cases haj : a = j
                  · right; left; exact hai
                  · right; left; exact hai
                  · right; right; exact haj
                  · left; exact Equiv.swap_apply_of_ne_of_ne hai haj
                rcases hfix with hfix | hfix | hfix
                · simp [hfix]
                · subst hfix; simp [d₃, hi, Equiv.swap_apply_left]
                · subst hfix; simp [d₃, hj, Equiv.swap_apply_right]
              · by_cases hsw : Equiv.swap i j a = b
                · have ha_ne : a = i ∨ a = j := by
                    by_contra hnone
                    push Not at hnone
                    rw [Equiv.swap_apply_of_ne_of_ne hnone.1 hnone.2] at hsw
                    exact hab hsw
                  rcases ha_ne with rfl | rfl
                  · simp [hab, d₃, hi]
                  · simp [hab, d₃, hj]
                · simp [hab, Ne.symm hsw]
            · intro k _ hk; simp [hk.symm]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          have hdet1 : (1 : Matrix (Fin n) (Fin n) ℂ).det ≠ 0 := by simp
          apply tripleRankLe_of_mul_equiv 1 Q₁ hdet1 hQ1
          simp only [Matrix.one_mul]
          rw [hd3_swap]
          exact lem_use_ab_a hn i (C₁ * Q₁) (C₂ * Q₁) d₃ hC₁Q (by simp [d₃, hi])
        push Not at hCase1
        have hbr : ∀ i j : Fin n, r ≤ i.1 → r ≤ j.1 → C₁ i j = 0 ∧ C₂ i j = 0 := fun i j hi hj =>
          ⟨hCase1 i j hi hj, (hsupp i j (hCase1 i j hi hj)).2⟩
        -- Helper for zero column j₀ ≥ r
        have finish_zero_col : ∀ j₀ : Fin n, r ≤ j₀.1 → (∀ i : Fin n, C₁ i j₀ = 0) →
            TripleRankLe (2 * n - 1) C₁ C₂ (Matrix.diagonal d₃) := by
          intro j₀ hj₀ hcol_z
          let last : Fin n := ⟨n - 1, by lia⟩
          let τ := Equiv.swap j₀ last
          let P₁ := permMat τ
          have hP1 : P₁.det ≠ 0 := permMat_det_ne_zero τ
          have hP1inv : P₁⁻¹.det ≠ 0 := permMat_det_ne_zero τ⁻¹ |> fun h => by rwa [← permMat_inv] at h
          apply tripleRankLe_of_mul_equiv P₁ P₁⁻¹ hP1 hP1inv
          have hdiag' : P₁ * Matrix.diagonal d₃ * P₁⁻¹ = Matrix.diagonal (fun i => d₃ (τ i)) := by
            ext a b
            dsimp only [P₁]
            rw [permMat_conj_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
            by_cases hab : a = b
            · subst hab; simp
            · have hne : τ a ≠ τ b := fun h => hab (τ.injective h)
              simp [hab, hne]
          rw [hdiag']
          refine tripleRankLe_of_zero_last_col (by lia) _ _ _ ?_ ?_ ?_
          · intro a
            dsimp only [P₁]
            rw [permMat_conj_apply]
            simp only [last, τ, Equiv.swap_apply_right]
            exact hcol_z (τ a)
          · intro a
            dsimp only [P₁]
            rw [permMat_conj_apply]
            simp only [last, τ, Equiv.swap_apply_right]
            exact (hsupp (τ a) j₀ (hcol_z (τ a))).2
          · simp [last, τ, Equiv.swap_apply_right, d₃, hj₀]
        -- Case 2: zero column or zero row in off-diagonal blocks
        by_cases hZeroCol : ∃ j₀ : Fin n, r ≤ j₀.1 ∧ ∀ i : Fin n, i.1 < r → C₁ i j₀ = 0
        · rcases hZeroCol with ⟨j₀, hj₀, hcol_top⟩
          refine finish_zero_col j₀ hj₀ fun i => ?_
          by_cases hi : i.1 < r
          · exact hcol_top i hi
          · exact (hbr i j₀ (by lia) hj₀).1
        push Not at hZeroCol
        by_cases hZeroRow : ∃ i₀ : Fin n, r ≤ i₀.1 ∧ ∀ j : Fin n, j.1 < r → C₁ i₀ j = 0
        · rcases hZeroRow with ⟨i₀, hi₀, hrow_top⟩
          apply tripleRankLe_transpose
          have hT3 : (Matrix.diagonal d₃)ᵀ = Matrix.diagonal d₃ := Matrix.diagonal_transpose d₃
          rw [hT3]
          let last : Fin n := ⟨n - 1, by lia⟩
          let τ := Equiv.swap i₀ last
          let P₁ := permMat τ
          have hP1 : P₁.det ≠ 0 := permMat_det_ne_zero τ
          have hP1inv : P₁⁻¹.det ≠ 0 := permMat_det_ne_zero τ⁻¹ |> fun h => by rwa [← permMat_inv] at h
          apply tripleRankLe_of_mul_equiv P₁ P₁⁻¹ hP1 hP1inv
          have hdiag' : P₁ * Matrix.diagonal d₃ * P₁⁻¹ = Matrix.diagonal (fun i => d₃ (τ i)) := by
            ext a b
            dsimp only [P₁]
            rw [permMat_conj_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
            by_cases hab : a = b
            · subst hab; simp
            · have hne : τ a ≠ τ b := fun h => hab (τ.injective h)
              simp [hab, hne]
          rw [hdiag']
          have hrow_z : ∀ j : Fin n, C₁ i₀ j = 0 := fun j => by
            by_cases hj : j.1 < r
            · exact hrow_top j hj
            · exact (hbr i₀ j hi₀ (by lia)).1
          refine tripleRankLe_of_zero_last_col (by lia) _ _ _ ?_ ?_ ?_
          · intro a
            dsimp only [P₁]
            rw [permMat_conj_apply]
            simp only [Matrix.transpose_apply, last, τ, Equiv.swap_apply_right]
            exact hrow_z (τ a)
          · intro a
            dsimp only [P₁]
            rw [permMat_conj_apply]
            simp only [Matrix.transpose_apply, last, τ, Equiv.swap_apply_right]
            exact (hsupp i₀ (τ a) (hrow_z (τ a))).2
          · simp [last, τ, Equiv.swap_apply_right, d₃, hi₀]
        push Not at hZeroRow
        -- Case 3 helper for a matrix triple having linearly independent column j₀ ≥ r
        have case3_col : ∀ (D₁ D₂ : Matrix (Fin n) (Fin n) ℂ),
            (∀ i j : Fin n, r ≤ i.1 → r ≤ j.1 → D₁ i j = 0 ∧ D₂ i j = 0) →
            (∀ i : Fin n, r ≤ i.1 → ∃ j : Fin r, D₁ i ⟨j.1, by lia⟩ ≠ 0) →
            ∀ j₀ : Fin n, r ≤ j₀.1 →
              (∀ c₁ c₂ : ℂ,
                c₁ • (fun i : Fin r => D₁ ⟨i.1, by lia⟩ j₀) +
                c₂ • (fun i : Fin r => D₂ ⟨i.1, by lia⟩ j₀) = 0 → c₁ = 0 ∧ c₂ = 0) →
              TripleRankLe (2 * n - 1) D₁ D₂ (Matrix.diagonal d₃) := by
          intro D₁ D₂ hDbr hDrow j₀ hj₀ hDli
          let r_idx : Fin n := ⟨r, hr⟩
          let τ := Equiv.swap j₀ r_idx
          let P_sw := permMat τ
          have hPsw : P_sw.det ≠ 0 := permMat_det_ne_zero τ
          have hPswinv : P_sw⁻¹.det ≠ 0 := permMat_det_ne_zero τ⁻¹ |> fun h => by rwa [← permMat_inv] at h
          apply tripleRankLe_of_mul_equiv P_sw P_sw⁻¹ hPsw hPswinv
          have hd3_fix : P_sw * Matrix.diagonal d₃ * P_sw⁻¹ = Matrix.diagonal d₃ := by
            ext a b
            dsimp only [P_sw]
            rw [permMat_conj_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
            by_cases hab : a = b
            · subst hab
              by_cases ha : a.1 < r
              · have hfix : τ a = a := by
                  have hne1 : a ≠ j₀ := Fin.ne_of_val_ne (by lia)
                  have hne2 : a ≠ r_idx := Fin.ne_of_val_ne (by simp [r_idx]; lia)
                  exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
                simp [hfix]
              · have hge : r ≤ (τ a).1 := by
                  by_cases haj : a = j₀
                  · simp [τ, haj, r_idx]
                  · by_cases har : a = r_idx
                    · simp [τ, har, hj₀]
                    · rw [Equiv.swap_apply_of_ne_of_ne haj har]; lia
                simp [d₃, ha, show ¬ (τ a).1 < r by lia]
            · have hne : τ a ≠ τ b := fun h => hab (τ.injective h)
              simp [hab, hne]
          rw [hd3_fix]
          let E₁ := P_sw * D₁ * P_sw⁻¹
          let E₂ := P_sw * D₂ * P_sw⁻¹
          let a₁ : Fin r → ℂ := fun i => E₁ ⟨i.1, by lia⟩ r_idx
          let a₂ : Fin r → ℂ := fun i => E₂ ⟨i.1, by lia⟩ r_idx
          let b₁ : Fin r → ℂ := fun j => E₁ r_idx ⟨j.1, by lia⟩
          let b₂ : Fin r → ℂ := fun j => E₂ r_idx ⟨j.1, by lia⟩
          have hE_eq_left : ∀ i : Fin r, E₁ ⟨i.1, by lia⟩ r_idx = D₁ ⟨i.1, by lia⟩ j₀ ∧
              E₂ ⟨i.1, by lia⟩ r_idx = D₂ ⟨i.1, by lia⟩ j₀ := fun i => by
            have hti : τ ⟨i.1, by lia⟩ = ⟨i.1, by lia⟩ :=
              Equiv.swap_apply_of_ne_of_ne
                (Fin.ne_of_val_ne (by simp; lia))
                (Fin.ne_of_val_ne (by simp [r_idx]; lia))
            have htr : τ r_idx = j₀ := Equiv.swap_apply_right j₀ r_idx
            constructor <;> [change (permMat τ * D₁ * (permMat τ)⁻¹) _ _ = _;
                change (permMat τ * D₂ * (permMat τ)⁻¹) _ _ = _] <;>
              rw [permMat_conj_apply, hti, htr]
          have hEli : ∀ c₁ c₂ : ℂ, c₁ • a₁ + c₂ • a₂ = 0 → c₁ = 0 ∧ c₂ = 0 := by
            intro c₁ c₂ hsum
            apply hDli c₁ c₂
            ext i
            have hi := congrFun hsum i
            simpa [a₁, a₂, (hE_eq_left i).1, (hE_eq_left i).2] using hi
          have hbr2 : 2 ≤ r := by
            obtain ⟨j₁, j₂, hjne, _⟩ := linear_indep_two_minor a₁ a₂ hEli
            have hlt : 1 < r := by simpa [Fintype.card_fin] using Fintype.one_lt_card_iff.mpr ⟨j₁, j₂, hjne⟩
            lia
          have hb1_ne : b₁ ≠ 0 := by
            obtain ⟨j, hj⟩ := hDrow j₀ hj₀
            intro h0
            have htj : τ ⟨j.1, by lia⟩ = ⟨j.1, by lia⟩ :=
              Equiv.swap_apply_of_ne_of_ne
                (Fin.ne_of_val_ne (by simp; lia))
                (Fin.ne_of_val_ne (by simp [r_idx]; lia))
            have htr : τ r_idx = j₀ := Equiv.swap_apply_right j₀ r_idx
            have hb_val : b₁ j = D₁ j₀ ⟨j.1, by lia⟩ := by
              change (permMat τ * D₁ * (permMat τ)⁻¹) r_idx ⟨j.1, by lia⟩ = _
              rw [permMat_conj_apply, htr, htj]
            have hz : b₁ j = 0 := congrFun h0 j
            rw [hb_val] at hz
            exact hj hz
          obtain ⟨P_loc, hPloc_det, hPa1, hPb1, hPratio⟩ :=
            lem_prep_as_lemma3 hbr2 a₁ a₂ b₁ b₂ hb1_ne hEli
          let P_full : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
            if hi : i.1 < r then (if hj : j.1 < r then P_loc ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0)
            else (if i = j then 1 else 0)
          let Q_full : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
            if hi : i.1 < r then (if hj : j.1 < r then P_loc⁻¹ ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0)
            else (if i = j then 1 else 0)
          have hPloc_u : IsUnit P_loc.det := isUnit_iff_ne_zero.mpr hPloc_det
          have hPQ_id : P_full * Q_full = 1 := by
            ext i j
            simp only [Matrix.mul_apply, Matrix.one_apply]
            by_cases hi : i.1 < r <;> by_cases hj : j.1 < r
            · have hsum : (∑ x : Fin n, P_full i x * Q_full x j) =
                  ∑ x : Fin r, P_loc ⟨i.1, hi⟩ x * P_loc⁻¹ x ⟨j.1, hj⟩ := by
                rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n => x.1 < r)]
                have h0 : ∑ x ∈ Finset.univ.filter (fun x : Fin n => ¬ x.1 < r),
                    P_full i x * Q_full x j = 0 :=
                  Finset.sum_eq_zero fun x hx => by
                    have hnx := (Finset.mem_filter.mp hx).2
                    simp [P_full, hi, hnx]
                rw [h0, add_zero]
                refine Finset.sum_nbij' (fun x : Fin n => if hx : x.1 < r then ⟨x.1, hx⟩ else ⟨0, hr1⟩)
                  (fun y : Fin r => ⟨y.1, by lia⟩) ?_ ?_ ?_ ?_ ?_
                · intro x _; exact Finset.mem_univ _
                · intro y _; simp [y.2]
                · intro x hx; ext; simp [(Finset.mem_filter.mp hx).2]
                · intro y _; ext; simp
                · intro x hx; simp [P_full, Q_full, hi, hj, (Finset.mem_filter.mp hx).2]
              rw [hsum, ← Matrix.mul_apply, Matrix.mul_nonsing_inv _ hPloc_u, Matrix.one_apply]
              simp [Fin.ext_iff]
            · have h0 : ∑ x : Fin n, P_full i x * Q_full x j = 0 :=
                Finset.sum_eq_zero fun x _ => by
                  by_cases hx : x.1 < r
                  · simp [Q_full, hx, hj]
                  · simp [P_full, hi, hx]
              rw [h0]
              have hij : i ≠ j := Fin.ne_of_val_ne (by lia)
              simp [hij]
            · have h0 : ∑ x : Fin n, P_full i x * Q_full x j = 0 :=
                Finset.sum_eq_zero fun x _ => by
                  by_cases hx : x.1 < r
                  · have hne : i ≠ x := Fin.ne_of_val_ne (by lia)
                    simp [P_full, hi, hne]
                  · have hxj : x ≠ j := Fin.ne_of_val_ne (by lia)
                    simp [Q_full, hx, hxj]
              rw [h0]
              have hij : i ≠ j := Fin.ne_of_val_ne (by lia)
              simp [hij]
            · rw [Finset.sum_eq_single i]
              · by_cases hij : i = j
                · subst hij; simp [P_full, Q_full, hi]
                · simp [P_full, Q_full, hi, hij]
              · intro x _ hxi
                simp [P_full, hi, hxi.symm]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
          have hPfull_det : P_full.det ≠ 0 := by
            intro h0
            have h1 : (P_full * Q_full).det = (1 : Matrix (Fin n) (Fin n) ℂ).det := by rw [hPQ_id]
            rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
            exact zero_ne_one h1
          have hQfull_det : Q_full.det ≠ 0 := by
            intro h0
            have h1 : (P_full * Q_full).det = (1 : Matrix (Fin n) (Fin n) ℂ).det := by rw [hPQ_id]
            rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
            exact zero_ne_one h1
          have hPd3Q : P_full * Matrix.diagonal d₃ * Q_full = Matrix.diagonal d₃ := by
            ext a b
            by_cases ha : a.1 < r <;> by_cases hb : b.1 < r
            · have hsum : (P_full * Matrix.diagonal d₃ * Q_full) a b =
                  (P_loc * P_loc⁻¹) ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
                rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
                rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n => x.1 < r)]
                have h0 : ∑ x ∈ Finset.univ.filter (fun x : Fin n => ¬ x.1 < r),
                    P_full a x * (Matrix.diagonal d₃ * Q_full) x b = 0 :=
                  Finset.sum_eq_zero fun x hx => by
                    simp [P_full, ha, (Finset.mem_filter.mp hx).2]
                rw [h0, add_zero]
                refine Finset.sum_nbij' (fun x : Fin n => if hx : x.1 < r then ⟨x.1, hx⟩ else ⟨0, hr1⟩)
                  (fun y : Fin r => ⟨y.1, by lia⟩) ?_ ?_ ?_ ?_ ?_
                · intro x _; exact Finset.mem_univ _
                · intro y _; simp [y.2]
                · intro x hx; ext; simp [(Finset.mem_filter.mp hx).2]
                · intro y _; ext; simp
                · intro x hx
                  have hxr := (Finset.mem_filter.mp hx).2
                  rw [Matrix.diagonal_mul]
                  simp [P_full, Q_full, ha, hb, hxr, d₃]
              rw [hsum, Matrix.mul_nonsing_inv _ hPloc_u, Matrix.one_apply, Matrix.diagonal_apply]
              simp [d₃, ha, Fin.ext_iff]
            · have h0 : (P_full * Matrix.diagonal d₃ * Q_full) a b = 0 := by
                rw [Matrix.mul_assoc, Matrix.mul_apply]
                refine Finset.sum_eq_zero fun x _ => ?_
                by_cases hx : x.1 < r
                · rw [Matrix.diagonal_mul]; simp [Q_full, hx, hb]
                · simp [P_full, ha, hx]
              rw [h0, Matrix.diagonal_apply]
              have hab : a ≠ b := Fin.ne_of_val_ne (by lia)
              simp [hab]
            · have h0 : (P_full * Matrix.diagonal d₃ * Q_full) a b = 0 := by
                rw [Matrix.mul_assoc, Matrix.mul_apply]
                refine Finset.sum_eq_zero fun x _ => ?_
                by_cases hx : x.1 < r
                · have hax : a ≠ x := Fin.ne_of_val_ne (by lia)
                  simp [P_full, ha, hax]
                · rw [Matrix.diagonal_mul]; simp [d₃, hx]
              rw [h0, Matrix.diagonal_apply]
              have hab : a ≠ b := Fin.ne_of_val_ne (by lia)
              simp [hab]
            · have h0 : (P_full * Matrix.diagonal d₃ * Q_full) a b = 0 := by
                rw [Matrix.mul_assoc, Matrix.mul_apply]
                refine Finset.sum_eq_zero fun x _ => ?_
                rw [Matrix.diagonal_mul]
                by_cases hx : x.1 < r
                · have hax : a ≠ x := Fin.ne_of_val_ne (by lia)
                  simp [P_full, ha, hax]
                · simp [d₃, hx]
              rw [h0, Matrix.diagonal_apply]
              by_cases hab : a = b
              · subst hab; simp [d₃, ha]
              · simp [hab]
          apply tripleRankLe_of_mul_equiv P_full Q_full hPfull_det hQfull_det
          rw [hPd3Q]
          let k₁ : Fin n := ⟨r - 1, by lia⟩
          let k₂ : Fin n := r_idx
          have hk12 : k₁ ≠ k₂ := Fin.ne_of_val_ne (by simp [k₁, k₂, r_idx]; lia)
          have hE_rr : E₁ r_idx r_idx = 0 ∧ E₂ r_idx r_idx = 0 := by
            have htr : τ r_idx = j₀ := Equiv.swap_apply_right j₀ r_idx
            constructor <;> [change (permMat τ * D₁ * (permMat τ)⁻¹) _ _ = _;
                change (permMat τ * D₂ * (permMat τ)⁻¹) _ _ = _] <;>
              rw [permMat_conj_apply, htr]
            · exact (hDbr j₀ j₀ hj₀ hj₀).1
            · exact (hDbr j₀ j₀ hj₀ hj₀).2
          have hrr_diag : ∀ F : Matrix (Fin n) (Fin n) ℂ, F r_idx r_idx = 0 →
              (P_full * F * Q_full) r_idx r_idx = 0 := fun F hF => by
            rw [Matrix.mul_assoc, Matrix.mul_apply]
            rw [Finset.sum_eq_single r_idx]
            · rw [Matrix.mul_apply, Finset.sum_eq_single r_idx]
              · simp [P_full, Q_full, r_idx, hF]
              · intro x _ hxr
                simp [Q_full, r_idx, hxr]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            · intro x _ hxr
              simp [P_full, r_idx, hxr.symm]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          have hF_col : ∀ F : Matrix (Fin n) (Fin n) ℂ, (f : Fin r → ℂ) →
              (∀ i : Fin r, f i = F ⟨i.1, by lia⟩ r_idx) →
              (P_full * F * Q_full) k₁ r_idx = (P_loc *ᵥ f) ⟨r - 1, by lia⟩ := by
            intro F f hf
            rw [Matrix.mul_assoc, Matrix.mul_apply]
            have hk1_lt : k₁.1 < r := by simp [k₁]; lia
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n => x.1 < r)]
            have h0 : ∑ x ∈ Finset.univ.filter (fun x : Fin n => ¬ x.1 < r),
                P_full k₁ x * (F * Q_full) x r_idx = 0 :=
              Finset.sum_eq_zero fun x hx => by
                simp [P_full, hk1_lt, (Finset.mem_filter.mp hx).2]
            rw [h0, add_zero, Matrix.mulVec, dotProduct]
            refine Finset.sum_nbij' (fun x : Fin n => if hx : x.1 < r then ⟨x.1, hx⟩ else ⟨0, hr1⟩)
              (fun y : Fin r => ⟨y.1, by lia⟩) ?_ ?_ ?_ ?_ ?_
            · intro x _; exact Finset.mem_univ _
            · intro y _; simp [y.2]
            · intro x hx; ext; simp [(Finset.mem_filter.mp hx).2]
            · intro y _; ext; simp
            · intro x hx
              have hxr := (Finset.mem_filter.mp hx).2
              have hFQ : (F * Q_full) x r_idx = F x r_idx := by
                rw [Matrix.mul_apply, Finset.sum_eq_single r_idx]
                · simp [Q_full, r_idx]
                · intro y _ hyr; simp [Q_full, r_idx, hyr]
                · intro hm; exact (hm (Finset.mem_univ _)).elim
              rw [hFQ]
              have hk1_sub : (⟨k₁.1, hk1_lt⟩ : Fin r) = ⟨r - 1, by lia⟩ := by ext; rfl
              simp [P_full, hk1_lt, hxr, hk1_sub, hf ⟨x.1, hxr⟩]
          have hF_row : ∀ F : Matrix (Fin n) (Fin n) ℂ, (g : Fin r → ℂ) →
              (∀ j : Fin r, g j = F r_idx ⟨j.1, by lia⟩) →
              (P_full * F * Q_full) r_idx k₁ = (g ᵥ* P_loc⁻¹) ⟨r - 1, by lia⟩ := by
            intro F g hg
            rw [Matrix.mul_apply]
            have hk1_lt : k₁.1 < r := by simp [k₁]; lia
            have hPF_row : ∀ x : Fin n, (P_full * F) r_idx x = F r_idx x := fun x => by
              rw [Matrix.mul_apply, Finset.sum_eq_single r_idx]
              · simp [P_full, r_idx]
              · intro y _ hyr; simp [P_full, r_idx, hyr.symm]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n => x.1 < r)]
            have h0 : ∑ x ∈ Finset.univ.filter (fun x : Fin n => ¬ x.1 < r),
                (P_full * F) r_idx x * Q_full x k₁ = 0 :=
              Finset.sum_eq_zero fun x hx => by
                have hnx := (Finset.mem_filter.mp hx).2
                have hxk : x ≠ k₁ := Fin.ne_of_val_ne (by lia)
                simp [Q_full, hnx, hxk]
            rw [h0, add_zero, Matrix.vecMul, dotProduct]
            refine Finset.sum_nbij' (fun x : Fin n => if hx : x.1 < r then ⟨x.1, hx⟩ else ⟨0, hr1⟩)
              (fun y : Fin r => ⟨y.1, by lia⟩) ?_ ?_ ?_ ?_ ?_
            · intro x _; exact Finset.mem_univ _
            · intro y _; simp [y.2]
            · intro x hx; ext; simp [(Finset.mem_filter.mp hx).2]
            · intro y _; ext; simp
            · intro x hx
              have hxr := (Finset.mem_filter.mp hx).2
              rw [hPF_row x]
              have hk1_sub : (⟨k₁.1, hk1_lt⟩ : Fin r) = ⟨r - 1, by lia⟩ := by ext; rfl
              simp [Q_full, hk1_lt, hxr, hk1_sub, hg ⟨x.1, hxr⟩]
          have h1_12 : (P_full * E₁ * Q_full) k₁ k₂ = (P_loc *ᵥ a₁) ⟨r - 1, by lia⟩ :=
            hF_col E₁ a₁ (fun _ => rfl)
          have h2_12 : (P_full * E₂ * Q_full) k₁ k₂ = (P_loc *ᵥ a₂) ⟨r - 1, by lia⟩ :=
            hF_col E₂ a₂ (fun _ => rfl)
          have h1_21 : (P_full * E₁ * Q_full) k₂ k₁ = (b₁ ᵥ* P_loc⁻¹) ⟨r - 1, by lia⟩ :=
            hF_row E₁ b₁ (fun _ => rfl)
          have h2_21 : (P_full * E₂ * Q_full) k₂ k₁ = (b₂ ᵥ* P_loc⁻¹) ⟨r - 1, by lia⟩ :=
            hF_row E₂ b₂ (fun _ => rfl)
          refine lem_use_ab_b (by lia) hk12 (P_full * E₁ * Q_full) (P_full * E₂ * Q_full) d₃
            (hrr_diag E₁ hE_rr.1) (hrr_diag E₂ hE_rr.2) ?_ ?_ ?_ (by simp [d₃, k₂, r_idx])
          · rwa [h1_12]
          · rwa [h1_21]
          · rwa [h1_12, h2_12, h1_21, h2_21]
        -- Case 3: check any column j₀ ≥ r or row i₀ ≥ r has linearly independent pair
        by_cases hColLI : ∃ j₀ : Fin n, r ≤ j₀.1 ∧
            ∀ c₁ c₂ : ℂ, c₁ • (fun i : Fin r => C₁ ⟨i.1, by lia⟩ j₀) +
              c₂ • (fun i : Fin r => C₂ ⟨i.1, by lia⟩ j₀) = 0 → c₁ = 0 ∧ c₂ = 0
        · rcases hColLI with ⟨j₀, hj₀, hli⟩
          exact case3_col C₁ C₂ hbr
            (fun i hi => let ⟨j, hj1, hj2⟩ := hZeroRow i hi; ⟨⟨j.1, hj1⟩, hj2⟩)
            j₀ hj₀ hli
        push Not at hColLI
        by_cases hRowLI : ∃ i₀ : Fin n, r ≤ i₀.1 ∧
            ∀ c₁ c₂ : ℂ, c₁ • (fun j : Fin r => C₁ i₀ ⟨j.1, by lia⟩) +
              c₂ • (fun j : Fin r => C₂ i₀ ⟨j.1, by lia⟩) = 0 → c₁ = 0 ∧ c₂ = 0
        · rcases hRowLI with ⟨i₀, hi₀, hli⟩
          apply tripleRankLe_transpose
          have hT3 : (Matrix.diagonal d₃)ᵀ = Matrix.diagonal d₃ := Matrix.diagonal_transpose d₃
          rw [hT3]
          exact case3_col C₁ᵀ C₂ᵀ (fun i j hi hj => hbr j i hj hi)
            (fun i hi => let ⟨j, hj1, hj2⟩ := hZeroCol i hi; ⟨⟨j.1, hj1⟩, hj2⟩)
            i₀ hi₀ hli
        push Not at hRowLI
        -- Case 4: every column j ≥ r and row i ≥ r is linearly dependent
        have hcol_dep : ∀ j : Fin n, r ≤ j.1 →
            ∃ (u : Fin r → ℂ) (c₁ c₂ : ℂ),
              (fun i : Fin r => C₁ ⟨i.1, by lia⟩ j) = c₁ • u ∧
              (fun i : Fin r => C₂ ⟨i.1, by lia⟩ j) = c₂ • u := by
          intro j hj
          obtain ⟨c₁, c₂, hlin, hne⟩ := hColLI j hj
          rcases eq_or_ne c₂ 0 with rfl | hc2
          · have hc1 : c₁ ≠ 0 := fun h => hne h rfl
            have hz1 : (fun i : Fin r => C₁ ⟨i.1, by lia⟩ j) = 0 := by
              have hcm : c₁ • (fun i : Fin r => C₁ ⟨i.1, by lia⟩ j) = 0 := by
                simpa using hlin
              exact smul_eq_zero.mp hcm |>.resolve_left hc1
            exact ⟨fun i : Fin r => C₂ ⟨i.1, by lia⟩ j, 0, 1, by simp [hz1], by simp⟩
          · refine ⟨fun i : Fin r => C₁ ⟨i.1, by lia⟩ j, 1, -c₁ / c₂, by simp, ?_⟩
            ext i
            have hi := congrFun hlin i
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
            field_simp [hc2]
            linear_combination hi
        have hrow_dep : ∀ i : Fin n, r ≤ i.1 →
            ∃ (v : Fin r → ℂ) (d₁ d₂ : ℂ),
              (fun j : Fin r => C₁ i ⟨j.1, by lia⟩) = d₁ • v ∧
              (fun j : Fin r => C₂ i ⟨j.1, by lia⟩) = d₂ • v := by
          intro i hi
          obtain ⟨c₁, c₂, hlin, hne⟩ := hRowLI i hi
          rcases eq_or_ne c₂ 0 with rfl | hc2
          · have hc1 : c₁ ≠ 0 := fun h => hne h rfl
            have hz1 : (fun j : Fin r => C₁ i ⟨j.1, by lia⟩) = 0 := by
              have hcm : c₁ • (fun j : Fin r => C₁ i ⟨j.1, by lia⟩) = 0 := by
                simpa using hlin
              exact smul_eq_zero.mp hcm |>.resolve_left hc1
            exact ⟨fun j : Fin r => C₂ i ⟨j.1, by lia⟩, 0, 1, by simp [hz1], by simp⟩
          · refine ⟨fun j : Fin r => C₁ i ⟨j.1, by lia⟩, 1, -c₁ / c₂, by simp, ?_⟩
            ext j
            have hj := congrFun hlin j
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
            field_simp [hc2]
            linear_combination hj
        exact tripleRankLe_case_all_dep hr1 hr C₁ C₂
          (ih r hr hr1 _ _ _) hbr hcol_dep hrow_dep
    by_cases hA3 : A₃.det = 0
    · exact reduce_singular A₁ A₂ A₃ hA3
    · obtain ⟨μ, hμ⟩ := exists_det_zero_in_span hn A₁ A₃ hA3
      refine tripleRankLe_of_span ![![μ, 0, 1], ![0, 1, 0], ![1, 0, 0]]
        (by simp) (by simp) (by simp)
        (reduce_singular A₃ A₂ (A₁ - μ • A₃) hμ)

/-- Every complex $n \times n \times 3$ tensor (`1 ≤ n`) has CP rank at most `2 * n - 1`
(Atkinson–Stephens 1979; Sumi–Miyazaki–Sakata 2010, Theorem 4.5, `arXiv:0806.4048`;
`FormalConjectures/Arxiv/0805.3777/TensorRank.lean`). -/
theorem cprank_le_of_three_slices {n : ℕ} (hn : 1 ≤ n) (T : Holor ℂ [n, n, 3]) :
    T.cprank ≤ 2 * n - 1 :=
  cprank_le_of_tripleRankLe T
    (tripleRankLe_two_mul_sub_one n hn
      (slicesOfHolor T 0) (slicesOfHolor T 1) (slicesOfHolor T 2))

end MainTheorem

end TensorRank
