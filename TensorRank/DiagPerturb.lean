module

public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TensorRank.TripleRank

@[expose] public section

/-!
# Diagonal Perturbation and Nonvanishing Lemmas over `ℂ`

Implements the polynomial-resultant diagonal perturbation lemma
(`exists_diag_perturb_separable_of_base`) and its three specializations
(`exists_diag_perturb_all`, `exists_diag_perturb_case_a`, `exists_diag_perturb_case_b`),
corresponding to Atkinson–Stephens Lemma 3 and Sumi–Miyazaki–Sakata (`arXiv:0806.4048`)
Lemma 3.1, together with `lem_use_ab_a`, `lem_use_ab_b`, and the Lagrange-interpolation
nonvanishing lemma `exists_matrix_of_poly_witnesses` used in `arXiv:0806.4048` Lemma 4.4.
-/

namespace TensorRank

open scoped BigOperators Matrix

section PencilAndResultant

/-- Characteristic pencil polynomial `det(t • M₁ - M₂)` in `R[X]`. -/
noncomputable def charMatrixPencil {R : Type*} [CommRing R] {n : ℕ}
    (M₁ M₂ : Matrix (Fin n) (Fin n) R) : Polynomial R :=
  (Matrix.of fun i j => Polynomial.C (M₁ i j) * Polynomial.X - Polynomial.C (M₂ i j)).det

lemma charMatrixPencil_map {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (φ : R →+* S) (M₁ M₂ : Matrix (Fin n) (Fin n) R) :
    (charMatrixPencil M₁ M₂).map φ = charMatrixPencil (φ.mapMatrix M₁) (φ.mapMatrix M₂) := by
  unfold charMatrixPencil
  change (Polynomial.mapRingHom φ)
      (Matrix.of fun i j => Polynomial.C (M₁ i j) * Polynomial.X - Polynomial.C (M₂ i j)).det = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply]

lemma charMatrixPencil_eq_C_det_mul_charpoly {n : ℕ}
    {U₁ U₂ : Matrix (Fin n) (Fin n) ℂ} (hU₁ : U₁.det ≠ 0) :
    charMatrixPencil U₁ U₂ = Polynomial.C U₁.det * (U₁⁻¹ * U₂).charpoly := by
  have hUu : IsUnit U₁.det := isUnit_iff_ne_zero.mpr hU₁
  have hmul : (U₁.map Polynomial.C) * (Matrix.scalar (Fin n) Polynomial.X - (U₁⁻¹ * U₂).map Polynomial.C) =
      Matrix.of fun i j => Polynomial.C (U₁ i j) * Polynomial.X - Polynomial.C (U₂ i j) := by
    rw [Matrix.mul_sub, Matrix.scalar_apply]
    have h1 : (U₁.map (Polynomial.C : ℂ →+* Polynomial ℂ)) *
        Matrix.diagonal (fun _ : Fin n => (Polynomial.X : Polynomial ℂ)) =
        Matrix.of fun i j => Polynomial.C (U₁ i j) * Polynomial.X := by
      refine Matrix.ext fun i j => ?_
      rw [Matrix.mul_diagonal, Matrix.map_apply, Matrix.of_apply]
    have h2 : (U₁.map (Polynomial.C : ℂ →+* Polynomial ℂ)) *
        ((U₁⁻¹ * U₂).map (Polynomial.C : ℂ →+* Polynomial ℂ)) =
        U₂.map (Polynomial.C : ℂ →+* Polynomial ℂ) := by
      have hm : (U₁.map (Polynomial.C : ℂ →+* Polynomial ℂ)) *
          ((U₁⁻¹ * U₂).map (Polynomial.C : ℂ →+* Polynomial ℂ)) =
          (U₁ * (U₁⁻¹ * U₂)).map (Polynomial.C : ℂ →+* Polynomial ℂ) :=
        (RingHom.mapMatrix_apply Polynomial.C (U₁ * (U₁⁻¹ * U₂)) ▸
          (map_mul (RingHom.mapMatrix (Polynomial.C : ℂ →+* Polynomial ℂ)) U₁ (U₁⁻¹ * U₂))).symm
      rw [hm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hUu, Matrix.one_mul]
    rw [h1, h2]
    rfl
  unfold charMatrixPencil
  rw [← hmul, Matrix.det_mul]
  change ((Polynomial.C : ℂ →+* Polynomial ℂ).mapMatrix U₁).det * (U₁⁻¹ * U₂).charpoly = _
  rw [← RingHom.map_det]

lemma natDegree_derivative_charZero {p : Polynomial ℂ} (hp : 0 < p.natDegree) :
    p.derivative.natDegree = p.natDegree - 1 :=
  Polynomial.natDegree_derivative_of_isSMulRegular
    (smul_right_injective ℂ (Nat.cast_ne_zero.mpr hp.ne'))

lemma separable_and_resultant_ne_zero {p : Polynomial ℂ} (hp : p.Separable) (hn : 2 ≤ p.natDegree) :
    Polynomial.resultant p p.derivative p.natDegree (p.natDegree - 1) ≠ 0 := by
  have hdeg : p.derivative.natDegree = p.natDegree - 1 :=
    natDegree_derivative_charZero (by lia)
  rw [← hdeg]
  change Polynomial.resultant p p.derivative ≠ 0
  rw [ne_eq, Polynomial.resultant_eq_zero_iff]
  rintro ⟨_, hnot⟩
  exact hnot hp

lemma separable_of_resultant_ne_zero {p : Polynomial ℂ} (hn : 2 ≤ p.natDegree)
    (hres : Polynomial.resultant p p.derivative p.natDegree (p.natDegree - 1) ≠ 0) :
    p.Separable := by
  have hdeg : p.derivative.natDegree = p.natDegree - 1 :=
    natDegree_derivative_charZero (by lia)
  rw [← hdeg] at hres
  change Polynomial.resultant p p.derivative ≠ 0 at hres
  have hp0 : p ≠ 0 := by
    intro hpz
    rw [hpz, Polynomial.natDegree_zero] at hn
    lia
  by_contra hnot
  apply hres
  rw [Polynomial.resultant_eq_zero_iff]
  exact ⟨Or.inl hp0, hnot⟩

private lemma exists_eval_ne_zero_of_eval_zero_ne {P : Polynomial ℂ} (hP0 : P.eval 0 ≠ 0) :
    ∃ s₀ : ℂ, s₀ ≠ 0 ∧ P.eval s₀ ≠ 0 := by
  have hP : P ≠ 0 := fun h => hP0 (by simp [h])
  obtain ⟨s₀, hs₀⟩ := Infinite.exists_notMem_finset (insert (0 : ℂ) P.roots.toFinset)
  refine ⟨s₀, ?_, ?_⟩
  · intro h0
    apply hs₀
    exact Finset.mem_insert_self _ _ |> fun h => h0 ▸ h
  · intro heval
    apply hs₀
    refine Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr ?_)
    exact (Polynomial.mem_roots hP).mpr heval

/-- Core univariate resultant diagonal perturbation lemma.
Given `S : Finset (Fin n)` and base matrices `A, B`, if replacing the rows in `S` by `I` and `diag y`
produces `(U₁₀, U₂₀)` with `U₁₀.det ≠ 0` and separable `charMatrixPencil U₁₀ U₂₀` of degree `n`,
then there is a nonzero diagonal shift `(D₁, D₂)` supported on `S` such that
`TripleRankLe n (A + D₁) (B + D₂) 0`. -/
theorem exists_diag_perturb_separable_of_base {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n))
    (A B : Matrix (Fin n) (Fin n) ℂ) (y : Fin n → ℂ)
    (hdet0 : (Matrix.of fun i j =>
      if i ∈ S then (if i = j then (1 : ℂ) else 0) else A i j).det ≠ 0)
    (hsep0 : Polynomial.Separable (charMatrixPencil
      (Matrix.of fun i j => if i ∈ S then (if i = j then (1 : ℂ) else 0) else A i j)
      (Matrix.of fun i j => if i ∈ S then (if i = j then y i else 0) else B i j)))
    (hdeg0 : (charMatrixPencil
      (Matrix.of fun i j => if i ∈ S then (if i = j then (1 : ℂ) else 0) else A i j)
      (Matrix.of fun i j => if i ∈ S then (if i = j then y i else 0) else B i j)).natDegree = n) :
    ∃ c : ℂ, c ≠ 0 ∧
      (A + Matrix.diagonal fun i => if i ∈ S then c else 0).det ≠ 0 ∧
      Polynomial.Separable
        (((A + Matrix.diagonal fun i => if i ∈ S then c else 0)⁻¹ *
          (B + Matrix.diagonal fun i => if i ∈ S then c * y i else 0)).charpoly) := by
  let M₁ : Matrix (Fin n) (Fin n) (Polynomial ℂ) := Matrix.of fun i j =>
    if i ∈ S then Polynomial.X * Polynomial.C (A i j) + (if i = j then 1 else 0)
    else Polynomial.C (A i j)
  let M₂ : Matrix (Fin n) (Fin n) (Polynomial ℂ) := Matrix.of fun i j =>
    if i ∈ S then Polynomial.X * Polynomial.C (B i j) + (if i = j then Polynomial.C (y i) else 0)
    else Polynomial.C (B i j)
  let φ₀ : Polynomial ℂ →+* ℂ := Polynomial.evalRingHom 0
  have hM₁_zero : φ₀.mapMatrix M₁ =
      Matrix.of fun i j => if i ∈ S then (if i = j then (1 : ℂ) else 0) else A i j := by
    ext i j
    simp only [φ₀, RingHom.mapMatrix_apply, Matrix.map_apply, M₁, Matrix.of_apply,
      Polynomial.coe_evalRingHom]
    split_ifs <;> simp
  have hM₂_zero : φ₀.mapMatrix M₂ =
      Matrix.of fun i j => if i ∈ S then (if i = j then y i else 0) else B i j := by
    ext i j
    simp only [φ₀, RingHom.mapMatrix_apply, Matrix.map_apply, M₂, Matrix.of_apply,
      Polynomial.coe_evalRingHom]
    split_ifs <;> simp
  have finish : ∀ s₀ : ℂ, s₀ ≠ 0 →
      ((Polynomial.evalRingHom s₀).mapMatrix M₁).det ≠ 0 →
      Polynomial.Separable
        ((((Polynomial.evalRingHom s₀).mapMatrix M₁)⁻¹ *
          ((Polynomial.evalRingHom s₀).mapMatrix M₂)).charpoly) →
      ∃ c : ℂ, c ≠ 0 ∧
        (A + Matrix.diagonal fun i => if i ∈ S then c else 0).det ≠ 0 ∧
        Polynomial.Separable
          (((A + Matrix.diagonal fun i => if i ∈ S then c else 0)⁻¹ *
            (B + Matrix.diagonal fun i => if i ∈ S then c * y i else 0)).charpoly) := by
    intro s₀ hs₀ hU₁ hsep
    let φ := Polynomial.evalRingHom s₀
    let U₁ := φ.mapMatrix M₁
    let U₂ := φ.mapMatrix M₂
    let L : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.diagonal fun i => if i ∈ S then s₀⁻¹ else 1
    have hL_det : L.det ≠ 0 := by
      rw [Matrix.det_diagonal]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      by_cases hi : i ∈ S <;> simp [hi, hs₀]
    have hLA : L * U₁ = A + Matrix.diagonal fun i => if i ∈ S then s₀⁻¹ else 0 := by
      ext i j
      simp only [L, Matrix.diagonal_mul, Matrix.add_apply, Matrix.diagonal_apply, U₁, φ, M₁,
        RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Polynomial.coe_evalRingHom]
      split_ifs <;> simp <;> field_simp [hs₀]
    have hLB : L * U₂ = B + Matrix.diagonal fun i => if i ∈ S then s₀⁻¹ * y i else 0 := by
      ext i j
      simp only [L, Matrix.diagonal_mul, Matrix.add_apply, Matrix.diagonal_apply, U₂, φ, M₂,
        RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Polynomial.coe_evalRingHom]
      split_ifs <;> simp <;> field_simp [hs₀]
    have hADet : (A + Matrix.diagonal fun i => if i ∈ S then s₀⁻¹ else 0).det ≠ 0 := by
      rw [← hLA, Matrix.det_mul]
      exact mul_ne_zero hL_det hU₁
    have hProd : (A + Matrix.diagonal fun i => if i ∈ S then s₀⁻¹ else 0)⁻¹ *
        (B + Matrix.diagonal fun i => if i ∈ S then s₀⁻¹ * y i else 0) = U₁⁻¹ * U₂ := by
      rw [← hLA, ← hLB]
      have hLu : IsUnit L.det := isUnit_iff_ne_zero.mpr hL_det
      rw [Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc L⁻¹ L U₂,
        Matrix.nonsing_inv_mul _ hLu, Matrix.one_mul]
    refine ⟨s₀⁻¹, inv_ne_zero hs₀, hADet, ?_⟩
    rw [hProd]
    exact hsep
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hP0 : M₁.det.eval 0 ≠ 0 := by
      change φ₀ M₁.det ≠ 0
      rw [RingHom.map_det, hM₁_zero]
      exact hdet0
    obtain ⟨s₀, hs₀, hMs₀⟩ := exists_eval_ne_zero_of_eval_zero_ne hP0
    have hU₁ : ((Polynomial.evalRingHom s₀).mapMatrix M₁).det ≠ 0 := by
      rw [← RingHom.map_det]
      exact hMs₀
    have hdeg1 : (((Polynomial.evalRingHom s₀).mapMatrix M₁)⁻¹ *
        ((Polynomial.evalRingHom s₀).mapMatrix M₂)).charpoly.natDegree = 1 := by
      simp
    have hsep1 : Polynomial.Separable (((Polynomial.evalRingHom s₀).mapMatrix M₁)⁻¹ *
        ((Polynomial.evalRingHom s₀).mapMatrix M₂)).charpoly := by
      rw [Polynomial.natDegree_eq_one] at hdeg1
      rcases hdeg1 with ⟨a, ha, b, heq⟩
      rw [← heq, Polynomial.separable_def, Polynomial.derivative_add, Polynomial.derivative_C_mul_X,
        Polynomial.derivative_C, add_zero]
      exact ⟨0, Polynomial.C a⁻¹, by simp [← Polynomial.C_mul, ha]⟩
    exact finish s₀ hs₀ hU₁ hsep1
  · let g : Polynomial (Polynomial ℂ) := charMatrixPencil M₁ M₂
    let res : Polynomial ℂ := Polynomial.resultant g g.derivative n (n - 1)
    let P : Polynomial ℂ := M₁.det * res
    have hres_eval : ∀ ψ : Polynomial ℂ →+* ℂ,
        ψ res = Polynomial.resultant (charMatrixPencil (ψ.mapMatrix M₁) (ψ.mapMatrix M₂))
          (charMatrixPencil (ψ.mapMatrix M₁) (ψ.mapMatrix M₂)).derivative n (n - 1) := by
      intro ψ
      change ψ (Polynomial.resultant g g.derivative n (n - 1)) = _
      rw [← Polynomial.resultant_map_map, ← Polynomial.derivative_map, charMatrixPencil_map]
    have hP0 : P.eval 0 ≠ 0 := by
      change φ₀ (M₁.det * res) ≠ 0
      rw [map_mul, RingHom.map_det, hres_eval φ₀, hM₁_zero, hM₂_zero]
      refine mul_ne_zero hdet0 ?_
      have hres_ne := separable_and_resultant_ne_zero hsep0 (by rw [hdeg0]; exact hn2)
      rwa [hdeg0] at hres_ne
    obtain ⟨s₀, hs₀, hPs₀⟩ := exists_eval_ne_zero_of_eval_zero_ne hP0
    have hmul_ne : (Polynomial.evalRingHom s₀ M₁.det) * (Polynomial.evalRingHom s₀ res) ≠ 0 := by
      simpa [P, map_mul] using hPs₀
    have hU₁ : ((Polynomial.evalRingHom s₀).mapMatrix M₁).det ≠ 0 := by
      rw [← RingHom.map_det]
      exact (mul_ne_zero_iff.mp hmul_ne).1
    have hress₀ : (Polynomial.evalRingHom s₀ res) ≠ 0 := (mul_ne_zero_iff.mp hmul_ne).2
    let φ := Polynomial.evalRingHom s₀
    let U₁ := φ.mapMatrix M₁
    let U₂ := φ.mapMatrix M₂
    have hg_eq : charMatrixPencil U₁ U₂ = Polynomial.C U₁.det * (U₁⁻¹ * U₂).charpoly :=
      charMatrixPencil_eq_C_det_mul_charpoly hU₁
    have hg_deg : (charMatrixPencil U₁ U₂).natDegree = n := by
      rw [hg_eq, Polynomial.natDegree_C_mul hU₁]
      simp
    have hg_res : Polynomial.resultant (charMatrixPencil U₁ U₂)
        (charMatrixPencil U₁ U₂).derivative n (n - 1) ≠ 0 := by
      change φ res ≠ 0 at hress₀
      rwa [hres_eval φ] at hress₀
    have hg_sep : Polynomial.Separable (charMatrixPencil U₁ U₂) := by
      apply separable_of_resultant_ne_zero (by rw [hg_deg]; exact hn2)
      rwa [hg_deg]
    have hcp_sep : Polynomial.Separable (U₁⁻¹ * U₂).charpoly := by
      rw [hg_eq] at hg_sep
      exact hg_sep.of_mul_right
    exact finish s₀ hs₀ hU₁ hcp_sep

end PencilAndResultant

section Specializations

private lemma det_eq_prod_diag_of_single_row {R : Type*} [CommRing R] {n : ℕ}
    (k₀ : Fin n) (M : Matrix (Fin n) (Fin n) R)
    (hdiag : ∀ i, i ≠ k₀ → ∀ j, j ≠ i → M i j = 0) :
    M.det = ∏ i : Fin n, M i i := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp
  · intro σ _ hσ1
    have hex : ∃ i, i ≠ k₀ ∧ σ i ≠ i := by
      by_contra hnone
      push Not at hnone
      apply hσ1
      refine Equiv.ext fun i => ?_
      by_cases hik : i = k₀
      · subst hik
        by_contra hne
        have hsurj : σ (σ i) = σ i := hnone (σ i) hne
        exact hne (σ.injective hsurj)
      · exact hnone i hik
    rcases hex with ⟨i, hik, hσi⟩
    have h0 : M i (σ i) = 0 := hdiag i hik (σ i) hσi
    have hprod0 : ∏ a : Fin n, M a (σ a) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) h0
    simp [Matrix.transpose_apply, hprod0]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private lemma det_eq_two_by_two_of_offdiag_rows {R : Type*} [CommRing R] {n : ℕ}
    {k₁ k₂ : Fin n} (hk : k₁ ≠ k₂) (M : Matrix (Fin n) (Fin n) R)
    (hdiag : ∀ i, i ≠ k₁ → i ≠ k₂ → ∀ j, j ≠ i → M i j = 0) :
    M.det = (∏ i ∈ (Finset.univ.erase k₂).erase k₁, M i i) *
      (M k₁ k₁ * M k₂ k₂ - M k₁ k₂ * M k₂ k₁) := by
  let S₀ := (Finset.univ.erase k₂).erase k₁
  rw [← Matrix.det_transpose, Matrix.det_apply']
  let swap := Equiv.swap k₁ k₂
  have h1_ne_swap : (1 : Equiv.Perm (Fin n)) ≠ swap := by
    intro h
    have hev := Equiv.congr_fun h k₁
    simp [swap, hk] at hev
  rw [Finset.sum_eq_add (1 : Equiv.Perm (Fin n)) swap h1_ne_swap]
  · have hP1 : (∏ i : Fin n, M i i) =
        (∏ i ∈ S₀, M i i) * (M k₁ k₁ * M k₂ k₂) := by
      have hk1S : k₁ ∉ S₀ := fun h => (Finset.mem_erase.mp h).1 rfl
      have hk2S : k₂ ∉ Finset.univ.erase k₂ := fun h => (Finset.mem_erase.mp h).1 rfl
      have hk1_mem : k₁ ∈ Finset.univ.erase k₂ := Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩
      rw [← Finset.insert_erase (Finset.mem_univ k₂), Finset.prod_insert hk2S,
        ← Finset.insert_erase hk1_mem, Finset.prod_insert hk1S]
      ring
    have hPs : (∏ i : Fin n, M i (swap i)) =
        (∏ i ∈ S₀, M i i) * (M k₁ k₂ * M k₂ k₁) := by
      have hk1S : k₁ ∉ S₀ := fun h => (Finset.mem_erase.mp h).1 rfl
      have hk2S : k₂ ∉ Finset.univ.erase k₂ := fun h => (Finset.mem_erase.mp h).1 rfl
      have hk1_mem : k₁ ∈ Finset.univ.erase k₂ := Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩
      rw [← Finset.insert_erase (Finset.mem_univ k₂), Finset.prod_insert hk2S,
        ← Finset.insert_erase hk1_mem, Finset.prod_insert hk1S]
      have hS0 : ∏ i ∈ S₀, M i (swap i) = ∏ i ∈ S₀, M i i := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hi1 : i ≠ k₁ := (Finset.mem_erase.mp hi).1
        have hi2 : i ≠ k₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [swap, Equiv.swap_apply_of_ne_of_ne hi1 hi2]
      have hsw1 : M k₁ (swap k₁) = M k₁ k₂ := by simp [swap]
      have hsw2 : M k₂ (swap k₂) = M k₂ k₁ := by simp [swap]
      change M k₂ (swap k₂) * (M k₁ (swap k₁) * ∏ x ∈ S₀, M x (swap x)) = _
      rw [hS0, hsw1, hsw2]
      ring
    have hsign : Equiv.Perm.sign swap = -1 := Equiv.Perm.sign_swap hk
    simp only [Matrix.transpose_apply, Equiv.Perm.sign_one, Units.val_one, Int.cast_one,
      Equiv.Perm.coe_one, id_eq, one_mul, hsign, Units.val_neg, Int.cast_neg, neg_mul, hP1, hPs]
    ring
  · intro σ _ hσ
    rcases hσ with ⟨hσ1, hσs⟩
    have hex : ∃ i, i ≠ k₁ ∧ i ≠ k₂ ∧ σ i ≠ i := by
      by_contra hnone
      push Not at hnone
      have hinv : ∀ i, i ≠ k₁ → i ≠ k₂ → σ i = i := hnone
      have hk1_mem : σ k₁ = k₁ ∨ σ k₁ = k₂ := by
        by_contra hneither
        push Not at hneither
        have hfix := hinv (σ k₁) hneither.1 hneither.2
        exact hneither.1 (σ.injective hfix)
      rcases hk1_mem with hk1 | hk1
      · have hk2 : σ k₂ = k₂ := by
          by_contra hne
          rcases eq_or_ne (σ k₂) k₁ with heq1 | hne1
          · exact hk (σ.injective (heq1.trans hk1.symm)).symm
          · exact hne (σ.injective (hinv (σ k₂) hne1 hne))
        apply hσ1
        refine Equiv.ext fun i => ?_
        by_cases hi1 : i = k₁
        · exact hi1 ▸ hk1
        · by_cases hi2 : i = k₂
          · exact hi2 ▸ hk2
          · exact hinv i hi1 hi2
      · have hk2 : σ k₂ = k₁ := by
          by_contra hne1
          by_cases heq2 : σ k₂ = k₂
          · exact hk.symm (σ.injective (heq2.trans hk1.symm))
          · exact heq2 (σ.injective (hinv (σ k₂) hne1 heq2))
        apply hσs
        ext i
        by_cases hi1 : i = k₁
        · simp [swap, hi1, hk1]
        · by_cases hi2 : i = k₂
          · simp [swap, hi2, hk2]
          · simp [swap, Equiv.swap_apply_of_ne_of_ne hi1 hi2, hinv i hi1 hi2]
    rcases hex with ⟨i, hi1, hi2, hσi⟩
    have hprod0 : ∏ a : Fin n, M a (σ a) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (hdiag i hi1 hi2 (σ i) hσi)
    simp [Matrix.transpose_apply, hprod0]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private lemma exists_shift_avoiding (F : Finset ℂ) :
    ∃ N : ℕ, ∀ i : ℕ, ((N + i : ℕ) : ℂ) ∉ F := by
  let B : ℕ := F.sup (fun x => Nat.floor ‖x‖) + 1
  refine ⟨B, fun i hi => ?_⟩
  have hle_sup : Nat.floor ‖((B + i : ℕ) : ℂ)‖ ≤ F.sup (fun x => Nat.floor ‖x‖) :=
    Finset.le_sup (f := fun x : ℂ => Nat.floor ‖x‖) hi
  have hfl : Nat.floor ‖((B + i : ℕ) : ℂ)‖ = B + i := by
    rw [Complex.norm_natCast]
    exact Nat.floor_natCast (B + i)
  lia

/-- General diagonal perturbation with explicit invertibility and separability witnesses. -/
theorem exists_diag_perturb_all_separable {n : ℕ} (hn : 1 ≤ n)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    ∃ d₁ d₂ : Fin n → ℂ, (A + Matrix.diagonal d₁).det ≠ 0 ∧
      Polynomial.Separable (((A + Matrix.diagonal d₁)⁻¹ * (B + Matrix.diagonal d₂)).charpoly) := by
  let y : Fin n → ℂ := fun i => (i.1 : ℂ)
  have hU₁₀ : (Matrix.of fun i j : Fin n =>
      if i ∈ (Finset.univ : Finset (Fin n)) then (if i = j then (1 : ℂ) else 0) else A i j) = 1 := by
    ext i j
    simp [Matrix.one_apply]
  have hU₂₀ : (Matrix.of fun i j : Fin n =>
      if i ∈ (Finset.univ : Finset (Fin n)) then (if i = j then y i else 0) else B i j) =
      Matrix.diagonal y := by
    ext i j
    simp [Matrix.diagonal_apply]
  have hdet0 : (Matrix.of fun i j : Fin n =>
      if i ∈ (Finset.univ : Finset (Fin n)) then (if i = j then (1 : ℂ) else 0) else A i j).det ≠ 0 := by
    rw [hU₁₀, Matrix.det_one]
    exact one_ne_zero
  have hpencil : charMatrixPencil
      (Matrix.of fun i j : Fin n =>
        if i ∈ (Finset.univ : Finset (Fin n)) then (if i = j then (1 : ℂ) else 0) else A i j)
      (Matrix.of fun i j : Fin n =>
        if i ∈ (Finset.univ : Finset (Fin n)) then (if i = j then y i else 0) else B i j) =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (y i)) := by
    rw [hU₁₀, hU₂₀]
    unfold charMatrixPencil
    have hdiag : (Matrix.of fun i j =>
        Polynomial.C ((1 : Matrix (Fin n) (Fin n) ℂ) i j) * Polynomial.X -
        Polynomial.C (Matrix.diagonal y i j)) =
        Matrix.diagonal fun i => Polynomial.X - Polynomial.C (y i) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hdiag, Matrix.det_diagonal]
  have hy_inj : Function.Injective y := by
    intro i j hij
    exact Fin.ext (Nat.cast_injective hij)
  have hsep0 : Polynomial.Separable (charMatrixPencil
      (Matrix.of fun i j : Fin n =>
        if i ∈ (Finset.univ : Finset (Fin n)) then (if i = j then (1 : ℂ) else 0) else A i j)
      (Matrix.of fun i j : Fin n =>
        if i ∈ (Finset.univ : Finset (Fin n)) then (if i = j then y i else 0) else B i j)) := by
    rw [hpencil]
    exact Polynomial.separable_prod_X_sub_C_iff.mpr hy_inj
  have hdeg0 : (charMatrixPencil
      (Matrix.of fun i j : Fin n =>
        if i ∈ (Finset.univ : Finset (Fin n)) then (if i = j then (1 : ℂ) else 0) else A i j)
      (Matrix.of fun i j : Fin n =>
        if i ∈ (Finset.univ : Finset (Fin n)) then (if i = j then y i else 0) else B i j)).natDegree = n := by
    rw [hpencil, Polynomial.natDegree_prod _ _ (fun i _ => Polynomial.X_sub_C_ne_zero _)]
    simp
  obtain ⟨c, _, hdet, hsep⟩ :=
    exists_diag_perturb_separable_of_base hn Finset.univ A B y hdet0 hsep0 hdeg0
  exact ⟨_, _, hdet, hsep⟩

/-- General diagonal perturbation (`arXiv:0806.4048` Lemma 3.1, Atkinson–Stephens Lemma 3). -/
theorem exists_diag_perturb_all {n : ℕ} (hn : 1 ≤ n) (A B : Matrix (Fin n) (Fin n) ℂ) :
    ∃ d₁ d₂ : Fin n → ℂ, TripleRankLe n (A + Matrix.diagonal d₁) (B + Matrix.diagonal d₂) 0 := by
  obtain ⟨d₁, d₂, hdet, hsep⟩ := exists_diag_perturb_all_separable hn A B
  exact ⟨d₁, d₂, tripleRankLe_pair_zero_of_separable _ _ hdet hsep⟩

/-- Diagonal perturbation Case (a) (`arXiv:0806.4048` Lemma 3.1(a)): preserves row/col `k₀`. -/
theorem exists_diag_perturb_case_a {n : ℕ} (hn : 1 ≤ n) (k₀ : Fin n)
    (A B : Matrix (Fin n) (Fin n) ℂ) (hAk : A k₀ k₀ ≠ 0) :
    ∃ d₁ d₂ : Fin n → ℂ, d₁ k₀ = 0 ∧ d₂ k₀ = 0 ∧
      TripleRankLe n (A + Matrix.diagonal d₁) (B + Matrix.diagonal d₂) 0 := by
  let r₀ : ℂ := B k₀ k₀ / A k₀ k₀
  obtain ⟨N, hN⟩ := exists_shift_avoiding {r₀}
  let y : Fin n → ℂ := fun i => ((N + i.1 : ℕ) : ℂ)
  let S : Finset (Fin n) := Finset.univ.erase k₀
  let U₁₀ : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
    if i ∈ S then (if i = j then (1 : ℂ) else 0) else A i j
  let U₂₀ : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
    if i ∈ S then (if i = j then y i else 0) else B i j
  have hdet0 : U₁₀.det ≠ 0 := by
    rw [det_eq_prod_diag_of_single_row k₀ U₁₀ (fun i hi j hj => by
      have his : i ∈ S := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
      simp [U₁₀, his, hj.symm])]
    rw [← Finset.insert_erase (Finset.mem_univ k₀), Finset.prod_insert (Finset.notMem_erase _ _)]
    have hSk : U₁₀ k₀ k₀ = A k₀ k₀ := by simp [U₁₀, S]
    have hrest : ∏ i ∈ Finset.univ.erase k₀, U₁₀ i i = 1 :=
      Finset.prod_eq_one fun i hi => by
        have hne : i ≠ k₀ := (Finset.mem_erase.mp hi).1
        simp [U₁₀, S, hne]
    rw [hSk, hrest, mul_one]
    exact hAk
  have hpencil : charMatrixPencil U₁₀ U₂₀ =
      Polynomial.C (A k₀ k₀) * ((Polynomial.X - Polynomial.C r₀) *
        ∏ i ∈ S, (Polynomial.X - Polynomial.C (y i))) := by
    unfold charMatrixPencil
    let M : Matrix (Fin n) (Fin n) (Polynomial ℂ) :=
      Matrix.of fun i j => Polynomial.C (U₁₀ i j) * Polynomial.X - Polynomial.C (U₂₀ i j)
    have hM : M.det = ∏ i : Fin n, M i i := by
      refine det_eq_prod_diag_of_single_row k₀ M fun i hi j hj => ?_
      have his : i ∈ S := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
      simp [M, U₁₀, U₂₀, his, hj.symm]
    change M.det = _
    rw [hM, ← Finset.insert_erase (Finset.mem_univ k₀),
      Finset.prod_insert (Finset.notMem_erase _ _)]
    have hMk0 : M k₀ k₀ = Polynomial.C (A k₀ k₀) * (Polynomial.X - Polynomial.C r₀) := by
      simp only [M, Matrix.of_apply, U₁₀, U₂₀, S, Finset.mem_erase, ne_eq, not_true_eq_false,
        false_and, ↓reduceIte, mul_sub, ← Polynomial.C_mul]
      have hr : A k₀ k₀ * r₀ = B k₀ k₀ := mul_div_cancel₀ _ hAk
      rw [hr]
    have hMrest : ∏ i ∈ S, M i i = ∏ i ∈ S, (Polynomial.X - Polynomial.C (y i)) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ k₀ := (Finset.mem_erase.mp hi).1
      simp [M, U₁₀, U₂₀, S, hne]
    change M k₀ k₀ * ∏ i ∈ S, M i i = _
    rw [hMk0, hMrest, mul_assoc]
  let μ : Fin n → ℂ := fun i => if i = k₀ then r₀ else y i
  have hμ_inj : Function.Injective μ := by
    intro i j hij
    by_cases hi : i = k₀
    · by_cases hj : j = k₀
      · exact hi.trans hj.symm
      · exfalso
        have heq : r₀ = y j := by simpa [μ, hi, hj] using hij
        exact hN j.1 (by simp [y, heq])
    · by_cases hj : j = k₀
      · exfalso
        have heq : y i = r₀ := by simpa [μ, hi, hj] using hij
        exact hN i.1 (by simp [y, ← heq])
      · have heq : y i = y j := by simpa [μ, hi, hj] using hij
        exact Fin.ext (by
          have hnat : N + i.1 = N + j.1 := Nat.cast_injective heq
          lia)
  have hpencil_prod : charMatrixPencil U₁₀ U₂₀ =
      Polynomial.C (A k₀ k₀) * ∏ i : Fin n, (Polynomial.X - Polynomial.C (μ i)) := by
    rw [hpencil]
    congr 1
    rw [← Finset.insert_erase (Finset.mem_univ k₀),
      Finset.prod_insert (Finset.notMem_erase _ _)]
    congr 1
    · simp [μ]
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hik : i ≠ k₀ := (Finset.mem_erase.mp hi).1
      simp [μ, hik]
  have hsep0 : Polynomial.Separable (charMatrixPencil U₁₀ U₂₀) := by
    rw [hpencil_prod]
    exact (Polynomial.separable_prod_X_sub_C_iff.mpr hμ_inj).unit_mul
      (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hAk))
  have hdeg0 : (charMatrixPencil U₁₀ U₂₀).natDegree = n := by
    rw [hpencil_prod, Polynomial.natDegree_C_mul hAk,
      Polynomial.natDegree_prod _ _ (fun i _ => Polynomial.X_sub_C_ne_zero _)]
    simp
  obtain ⟨c, _, hdet, hsep⟩ :=
    exists_diag_perturb_separable_of_base hn S A B y hdet0 hsep0 hdeg0
  refine ⟨fun i => if i ∈ S then c else 0, fun i => if i ∈ S then c * y i else 0, ?_, ?_,
    tripleRankLe_pair_zero_of_separable _ _ hdet hsep⟩ <;> simp [S]

/-- Diagonal perturbation Case (b) (`arXiv:0806.4048` Lemma 3.1(b)): preserves `k₁` and `k₂`. -/
theorem exists_diag_perturb_case_b {n : ℕ} (hn : 2 ≤ n) {k₁ k₂ : Fin n} (hk : k₁ ≠ k₂)
    (A B : Matrix (Fin n) (Fin n) ℂ) (hAk22 : A k₂ k₂ = 0) (hBk22 : B k₂ k₂ = 0)
    (hAk12 : A k₁ k₂ ≠ 0) (hAk21 : A k₂ k₁ ≠ 0)
    (hratio : B k₁ k₂ / A k₁ k₂ ≠ B k₂ k₁ / A k₂ k₁) :
    ∃ d₁ d₂ : Fin n → ℂ, d₁ k₁ = 0 ∧ d₁ k₂ = 0 ∧ d₂ k₁ = 0 ∧ d₂ k₂ = 0 ∧
      TripleRankLe n (A + Matrix.diagonal d₁) (B + Matrix.diagonal d₂) 0 := by
  let r₁ : ℂ := B k₁ k₂ / A k₁ k₂
  let r₂ : ℂ := B k₂ k₁ / A k₂ k₁
  obtain ⟨N, hN⟩ := exists_shift_avoiding {r₁, r₂}
  let y : Fin n → ℂ := fun i => ((N + i.1 : ℕ) : ℂ)
  let S : Finset (Fin n) := (Finset.univ.erase k₂).erase k₁
  let U₁₀ : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
    if i ∈ S then (if i = j then (1 : ℂ) else 0) else A i j
  let U₂₀ : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
    if i ∈ S then (if i = j then y i else 0) else B i j
  have hdet0 : U₁₀.det ≠ 0 := by
    rw [det_eq_two_by_two_of_offdiag_rows hk U₁₀ (fun i hi1 hi2 j hj => by
      have his : i ∈ S := Finset.mem_erase.mpr ⟨hi1, Finset.mem_erase.mpr ⟨hi2, Finset.mem_univ _⟩⟩
      simp [U₁₀, his, hj.symm])]
    have hk1_nS : k₁ ∉ S := fun h => (Finset.mem_erase.mp h).1 rfl
    have hk2_nS : k₂ ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
    have hrest : ∏ i ∈ S, U₁₀ i i = 1 :=
      Finset.prod_eq_one fun i hi => by
        have hi1 : i ≠ k₁ := (Finset.mem_erase.mp hi).1
        have hi2 : i ≠ k₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [U₁₀, S, hi1, hi2]
    have hkk22 : U₁₀ k₂ k₂ = 0 := by simp [U₁₀, hk2_nS, hAk22]
    have hkk12 : U₁₀ k₁ k₂ = A k₁ k₂ := by simp [U₁₀, hk1_nS]
    have hkk21 : U₁₀ k₂ k₁ = A k₂ k₁ := by simp [U₁₀, hk2_nS]
    rw [hrest, one_mul, hkk22, mul_zero, zero_sub, hkk12, hkk21]
    exact neg_ne_zero.mpr (mul_ne_zero hAk12 hAk21)
  let c₀ : ℂ := -(A k₁ k₂ * A k₂ k₁)
  have hc₀ : c₀ ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hAk12 hAk21)
  have hpencil : charMatrixPencil U₁₀ U₂₀ =
      Polynomial.C c₀ * ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
        ∏ i ∈ S, (Polynomial.X - Polynomial.C (y i))) := by
    unfold charMatrixPencil
    let M : Matrix (Fin n) (Fin n) (Polynomial ℂ) :=
      Matrix.of fun i j => Polynomial.C (U₁₀ i j) * Polynomial.X - Polynomial.C (U₂₀ i j)
    have hM := det_eq_two_by_two_of_offdiag_rows hk M (fun i hi1 hi2 j hj => by
      have his : i ∈ S := Finset.mem_erase.mpr ⟨hi1, Finset.mem_erase.mpr ⟨hi2, Finset.mem_univ _⟩⟩
      simp [M, U₁₀, U₂₀, his, hj.symm])
    have hk1_nS : k₁ ∉ S := fun h => (Finset.mem_erase.mp h).1 rfl
    have hk2_nS : k₂ ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
    have hM22 : M k₂ k₂ = 0 := by simp [M, U₁₀, U₂₀, hk2_nS, hAk22, hBk22]
    have hM12 : M k₁ k₂ = Polynomial.C (A k₁ k₂) * (Polynomial.X - Polynomial.C r₁) := by
      simp only [M, Matrix.of_apply, U₁₀, U₂₀, hk1_nS, ↓reduceIte, mul_sub, ← Polynomial.C_mul]
      rw [mul_div_cancel₀ _ hAk12]
    have hM21 : M k₂ k₁ = Polynomial.C (A k₂ k₁) * (Polynomial.X - Polynomial.C r₂) := by
      simp only [M, Matrix.of_apply, U₁₀, U₂₀, hk2_nS, ↓reduceIte, mul_sub, ← Polynomial.C_mul]
      rw [mul_div_cancel₀ _ hAk21]
    have hMrest : ∏ i ∈ S, M i i = ∏ i ∈ S, (Polynomial.X - Polynomial.C (y i)) :=
      Finset.prod_congr rfl fun i hi => by
        have hi1 : i ≠ k₁ := (Finset.mem_erase.mp hi).1
        have hi2 : i ≠ k₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [M, U₁₀, U₂₀, S, hi1, hi2]
    change M.det = _
    rw [hM, hM22, mul_zero, zero_sub, hM12, hM21, hMrest]
    simp only [c₀, map_neg, map_mul]
    ring
  let μ : Fin n → ℂ := fun i => if i = k₁ then r₁ else if i = k₂ then r₂ else y i
  have hy_ne_r1 : ∀ i : Fin n, y i ≠ r₁ := fun i h =>
    hN i.1 (by simp [y, h])
  have hy_ne_r2 : ∀ i : Fin n, y i ≠ r₂ := fun i h =>
    hN i.1 (by simp [y, h])
  have hμ_inj : Function.Injective μ := by
    intro i j hij
    by_cases hi1 : i = k₁
    · by_cases hj1 : j = k₁
      · exact hi1.trans hj1.symm
      · by_cases hj2 : j = k₂
        · exfalso
          have h12 : r₁ = r₂ := by simpa [μ, hi1, hj1, hj2, hk.symm] using hij
          exact hratio h12
        · exfalso
          have heq : r₁ = y j := by simpa [μ, hi1, hj1, hj2] using hij
          exact hy_ne_r1 j heq.symm
    · by_cases hj1 : j = k₁
      · by_cases hi2 : i = k₂
        · exfalso
          have h21 : r₂ = r₁ := by simpa [μ, hi1, hi2, hj1, hk.symm] using hij
          exact hratio h21.symm
        · exfalso
          have heq : y i = r₁ := by simpa [μ, hi1, hi2, hj1] using hij
          exact hy_ne_r1 i heq
      · by_cases hi2 : i = k₂
        · by_cases hj2 : j = k₂
          · exact hi2.trans hj2.symm
          · exfalso
            have heq : r₂ = y j := by simpa [μ, hi1, hi2, hj1, hj2, hk.symm] using hij
            exact hy_ne_r2 j heq.symm
        · by_cases hj2 : j = k₂
          · exfalso
            have heq : y i = r₂ := by simpa [μ, hi1, hi2, hj1, hj2, hk.symm] using hij
            exact hy_ne_r2 i heq
          · have heq : y i = y j := by simpa [μ, hi1, hi2, hj1, hj2] using hij
            exact Fin.ext (by
              have hnat : N + i.1 = N + j.1 := Nat.cast_injective heq
              lia)
  have hpencil_prod : charMatrixPencil U₁₀ U₂₀ =
      Polynomial.C c₀ * ∏ i : Fin n, (Polynomial.X - Polynomial.C (μ i)) := by
    rw [hpencil]
    congr 1
    have hk1_mem : k₁ ∈ Finset.univ.erase k₂ := Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩
    rw [← Finset.insert_erase (Finset.mem_univ k₂), Finset.prod_insert (Finset.notMem_erase _ _),
      ← Finset.insert_erase hk1_mem, Finset.prod_insert (Finset.notMem_erase _ _)]
    have hμk1 : μ k₁ = r₁ := by simp [μ]
    have hμk2 : μ k₂ = r₂ := by simp [μ, hk.symm]
    rw [hμk1, hμk2]
    have hrest : ∏ i ∈ S, (Polynomial.X - Polynomial.C (μ i)) =
        ∏ i ∈ S, (Polynomial.X - Polynomial.C (y i)) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi1 : i ≠ k₁ := (Finset.mem_erase.mp hi).1
      have hi2 : i ≠ k₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [μ, hi1, hi2]
    rw [hrest]
    ring
  have hsep0 : Polynomial.Separable (charMatrixPencil U₁₀ U₂₀) := by
    rw [hpencil_prod]
    exact (Polynomial.separable_prod_X_sub_C_iff.mpr hμ_inj).unit_mul
      (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc₀))
  have hdeg0 : (charMatrixPencil U₁₀ U₂₀).natDegree = n := by
    rw [hpencil_prod, Polynomial.natDegree_C_mul hc₀,
      Polynomial.natDegree_prod _ _ (fun i _ => Polynomial.X_sub_C_ne_zero _)]
    simp
  obtain ⟨c, _, hdet, hsep⟩ :=
    exists_diag_perturb_separable_of_base (by lia) S A B y hdet0 hsep0 hdeg0
  refine ⟨fun i => if i ∈ S then c else 0, fun i => if i ∈ S then c * y i else 0,
    ?_, ?_, ?_, ?_, tripleRankLe_pair_zero_of_separable _ _ hdet hsep⟩ <;> simp [S]

/-- Apply Case (a) diagonal perturbation to bound `TripleRankLe (2 * n - 1) A₁ A₂ (diagonal d₃)`
when `d₃ k₀ = 0` and `A₁ k₀ k₀ ≠ 0`. -/
theorem lem_use_ab_a {n : ℕ} (hn : 1 ≤ n) (k₀ : Fin n)
    (A₁ A₂ : Matrix (Fin n) (Fin n) ℂ) (d₃ : Fin n → ℂ)
    (hA1 : A₁ k₀ k₀ ≠ 0) (hd3 : d₃ k₀ = 0) :
    TripleRankLe (2 * n - 1) A₁ A₂ (Matrix.diagonal d₃) := by
  obtain ⟨d₁, d₂, hd1, hd2, hpair⟩ := exists_diag_perturb_case_a hn k₀ A₁ A₂ hA1
  have hdiag : TripleRankLe (n - 1) (-Matrix.diagonal d₁) (-Matrix.diagonal d₂) (Matrix.diagonal d₃) := by
    have heq1 : -Matrix.diagonal d₁ = Matrix.diagonal (-d₁) := by ext i j; by_cases hij : i = j <;> simp [hij]
    have heq2 : -Matrix.diagonal d₂ = Matrix.diagonal (-d₂) := by ext i j; by_cases hij : i = j <;> simp [hij]
    rw [heq1, heq2]
    exact tripleRankLe_diag_erase k₀ (-d₁) (-d₂) d₃ (neg_eq_zero.mpr hd1) (neg_eq_zero.mpr hd2) hd3
  have hsum := tripleRankLe_add hpair hdiag
  have heq : n + (n - 1) = 2 * n - 1 := by lia
  rw [heq] at hsum
  have hclean1 : A₁ + Matrix.diagonal d₁ + -Matrix.diagonal d₁ = A₁ :=
    add_neg_cancel_right A₁ (Matrix.diagonal d₁)
  have hclean2 : A₂ + Matrix.diagonal d₂ + -Matrix.diagonal d₂ = A₂ :=
    add_neg_cancel_right A₂ (Matrix.diagonal d₂)
  have hclean3 : (0 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal d₃ = Matrix.diagonal d₃ := zero_add _
  rwa [hclean1, hclean2, hclean3] at hsum

/-- Apply Case (b) diagonal perturbation to bound `TripleRankLe (2 * n - 1) A₁ A₂ (diagonal d₃)`
when `d₃ k₂ = 0`, `A₁ k₂ k₂ = A₂ k₂ k₂ = 0`, `A₁ k₁ k₂ ≠ 0`, `A₁ k₂ k₁ ≠ 0`, and ratios differ. -/
theorem lem_use_ab_b {n : ℕ} (hn : 2 ≤ n) {k₁ k₂ : Fin n} (hk : k₁ ≠ k₂)
    (A₁ A₂ : Matrix (Fin n) (Fin n) ℂ) (d₃ : Fin n → ℂ)
    (hA1_22 : A₁ k₂ k₂ = 0) (hA2_22 : A₂ k₂ k₂ = 0)
    (hA1_12 : A₁ k₁ k₂ ≠ 0) (hA1_21 : A₁ k₂ k₁ ≠ 0)
    (hratio : A₂ k₁ k₂ / A₁ k₁ k₂ ≠ A₂ k₂ k₁ / A₁ k₂ k₁) (hd3 : d₃ k₂ = 0) :
    TripleRankLe (2 * n - 1) A₁ A₂ (Matrix.diagonal d₃) := by
  obtain ⟨d₁, d₂, _, hd12, _, hd22, hpair⟩ :=
    exists_diag_perturb_case_b hn hk A₁ A₂ hA1_22 hA2_22 hA1_12 hA1_21 hratio
  have hdiag : TripleRankLe (n - 1) (-Matrix.diagonal d₁) (-Matrix.diagonal d₂) (Matrix.diagonal d₃) := by
    have heq1 : -Matrix.diagonal d₁ = Matrix.diagonal (-d₁) := by ext i j; by_cases hij : i = j <;> simp [hij]
    have heq2 : -Matrix.diagonal d₂ = Matrix.diagonal (-d₂) := by ext i j; by_cases hij : i = j <;> simp [hij]
    rw [heq1, heq2]
    exact tripleRankLe_diag_erase k₂ (-d₁) (-d₂) d₃ (neg_eq_zero.mpr hd12) (neg_eq_zero.mpr hd22) hd3
  have hsum := tripleRankLe_add hpair hdiag
  have heq : n + (n - 1) = 2 * n - 1 := by lia
  rw [heq] at hsum
  have hclean1 : A₁ + Matrix.diagonal d₁ + -Matrix.diagonal d₁ = A₁ :=
    add_neg_cancel_right A₁ (Matrix.diagonal d₁)
  have hclean2 : A₂ + Matrix.diagonal d₂ + -Matrix.diagonal d₂ = A₂ :=
    add_neg_cancel_right A₂ (Matrix.diagonal d₂)
  have hclean3 : (0 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal d₃ = Matrix.diagonal d₃ := zero_add _
  rwa [hclean1, hclean2, hclean3] at hsum

end Specializations

section NonvanishingInterpolation

/-- Lagrange interpolation over `ℂ[X]`: given finitely many matrix polynomial conditions `P r`
and individual witness matrices `C_mat r` where `P r (C_mat r) ≠ 0`, there is a single matrix `Q`
satisfying `P r Q ≠ 0` simultaneously for all `r : Fin k`. -/
theorem exists_matrix_of_poly_witnesses {m k : ℕ}
    (P : Fin k → ∀ {R : Type} [CommRing R] [Algebra ℂ R], Matrix (Fin m) (Fin m) R → R)
    (hmap : ∀ (r : Fin k) (t : ℂ) (M : Matrix (Fin m) (Fin m) (Polynomial ℂ)),
      (Polynomial.evalRingHom t) (P r M) = P r ((Polynomial.evalRingHom t).mapMatrix M))
    (C_mat : Fin k → Matrix (Fin m) (Fin m) ℂ)
    (hC : ∀ r : Fin k, P r (C_mat r) ≠ 0) :
    ∃ Q : Matrix (Fin m) (Fin m) ℂ, ∀ r : Fin k, P r Q ≠ 0 := by
  let L : Fin k → Polynomial ℂ := fun r =>
    ∏ s ∈ Finset.univ.erase r,
      Polynomial.C (((r.1 : ℂ) - (s.1 : ℂ))⁻¹) * (Polynomial.X - Polynomial.C (s.1 : ℂ))
  have hL_self : ∀ r : Fin k, (L r).eval (r.1 : ℂ) = 1 := fun r => by
    simp only [L, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X]
    refine Finset.prod_eq_one fun s hs => ?_
    have hrs : (r.1 : ℂ) ≠ (s.1 : ℂ) := by
      intro h
      exact (Finset.mem_erase.mp hs).1 (Fin.ext (Nat.cast_injective h)).symm
    exact inv_mul_cancel₀ (sub_ne_zero.mpr hrs)
  have hL_ne : ∀ r s : Fin k, s ≠ r → (L r).eval (s.1 : ℂ) = 0 := fun r s hsr => by
    simp only [L, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hsr, Finset.mem_univ _⟩) ?_
    simp
  let Xpoly : Matrix (Fin m) (Fin m) (Polynomial ℂ) :=
    ∑ r : Fin k, L r • (C_mat r).map Polynomial.C
  have hXeval : ∀ s : Fin k,
      (Polynomial.evalRingHom (s.1 : ℂ)).mapMatrix Xpoly = C_mat s := fun s => by
    ext i j
    simp only [Xpoly, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
      Polynomial.eval_C]
    rw [Finset.sum_eq_single s]
    · rw [hL_self s, one_mul]
    · intro r _ hrs
      rw [hL_ne r s hrs.symm, zero_mul]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  let prodP : Polynomial ℂ := ∏ r : Fin k, P r Xpoly
  have hprod0 : prodP ≠ 0 := by
    intro h0
    have hz : prodP = 0 := h0
    rw [Finset.prod_eq_zero_iff] at hz
    rcases hz with ⟨r, _, hr⟩
    have hev : (Polynomial.evalRingHom (r.1 : ℂ)) (P r Xpoly) = 0 := by simp [hr]
    rw [hmap r (r.1 : ℂ) Xpoly, hXeval r] at hev
    exact hC r hev
  obtain ⟨t₀, ht₀⟩ := Infinite.exists_notMem_finset prodP.roots.toFinset
  have hne : prodP.eval t₀ ≠ 0 := fun h =>
    ht₀ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hprod0).mpr h))
  refine ⟨(Polynomial.evalRingHom t₀).mapMatrix Xpoly, fun r => ?_⟩
  rw [← hmap r t₀ Xpoly]
  change (P r Xpoly).eval t₀ ≠ 0
  intro hr0
  apply hne
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ r) hr0

end NonvanishingInterpolation

end TensorRank
