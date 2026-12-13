module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Holor
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-!
# Three-Slice Matrix Formulation of CP Rank

Identifies a `Holor ℂ [m, n, 3]` with its three `m × n` matrix slices `(A₁, A₂, A₃)`,
defines `TripleRankLe r A₁ A₂ A₃` (simultaneous decomposition into `r` rank-1 matrices),
and establishes invariance under matrix equivalence, transpose, slice linear combinations,
diagonal/support bounds, and simultaneous diagonalizability when `A⁻¹ * B` has distinct
eigenvalues.
-/

namespace TensorRank

open scoped BigOperators Matrix

section HolorBridge

/-- Scalar unit holor in `Holor ℂ []`. -/
def scalarOneHolor : Holor ℂ [] := fun _ => 1

/-- Embed a `Fin d → ℂ` vector as a 1-dimensional `Holor ℂ [d]`. -/
def vecHolor {d : ℕ} (v : Fin d → ℂ) : Holor ℂ [d] := fun t =>
  match t.val, t.property with
  | i :: _, his => v ⟨i, (List.forall₂_cons.mp his).1⟩

/-- Rank-1 holor `u ⊗ v ⊗ w : Holor ℂ [m, n, 3]`. -/
def rank1Holor {m n : ℕ} (u : Fin m → ℂ) (v : Fin n → ℂ) (w : Fin 3 → ℂ) :
    Holor ℂ [m, n, 3] :=
  Holor.mul (vecHolor u)
    (Holor.mul (vecHolor v) (Holor.mul (vecHolor w) scalarOneHolor))

lemma cprankMax1_rank1Holor {m n : ℕ} (u : Fin m → ℂ) (v : Fin n → ℂ) (w : Fin 3 → ℂ) :
    Holor.CPRankMax1 (rank1Holor u v w) := by
  refine Holor.CPRankMax1.cons _ _ (Holor.CPRankMax1.cons _ _
    (Holor.CPRankMax1.cons _ _ (Holor.CPRankMax1.nil _)))

@[simp]
lemma rank1Holor_apply {m n : ℕ} (u : Fin m → ℂ) (v : Fin n → ℂ) (w : Fin 3 → ℂ)
    (i : Fin m) (j : Fin n) (k : Fin 3) (h : List.Forall₂ (· < ·) [i.1, j.1, k.1] [m, n, 3]) :
    rank1Holor u v w ⟨[i.1, j.1, k.1], h⟩ = u i * v j * w k := by
  simp only [rank1Holor, Holor.mul, vecHolor, scalarOneHolor, HolorIndex.take, HolorIndex.drop,
    List.length_cons, List.length_nil, List.take_succ_cons, List.take_zero,
    mul_one, ← mul_assoc]
  rfl

/-- Outer product of two vectors as a matrix `u i * v j`. -/
def outerVec {m n : ℕ} (u : Fin m → ℂ) (v : Fin n → ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i j => u i * v j

@[simp]
lemma outerVec_apply {m n : ℕ} (u : Fin m → ℂ) (v : Fin n → ℂ) (i : Fin m) (j : Fin n) :
    outerVec u v i j = u i * v j := rfl

lemma mul_outerVec_mul {m' m n n' : ℕ} (P : Matrix (Fin m') (Fin m) ℂ)
    (u : Fin m → ℂ) (v : Fin n → ℂ) (Q : Matrix (Fin n) (Fin n') ℂ) :
    P * outerVec u v * Q = outerVec (P *ᵥ u) (v ᵥ* Q) := by
  ext i j
  simp only [Matrix.mul_apply, outerVec_apply, Matrix.mulVec, Matrix.vecMul, dotProduct]
  calc (∑ b : Fin n, (∑ a : Fin m, P i a * (u a * v b)) * Q b j)
      = ∑ b : Fin n, ∑ a : Fin m, P i a * (u a * v b) * Q b j := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_mul _ _ _
    _ = ∑ a : Fin m, ∑ b : Fin n, P i a * (u a * v b) * Q b j := Finset.sum_comm
    _ = ∑ a : Fin m, ∑ b : Fin n, (P i a * u a) * (v b * Q b j) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    _ = (∑ a : Fin m, P i a * u a) * (∑ b : Fin n, v b * Q b j) := by
        symm
        calc (∑ a : Fin m, P i a * u a) * (∑ b : Fin n, v b * Q b j)
            = ∑ a : Fin m, (P i a * u a) * ∑ b : Fin n, v b * Q b j := Finset.sum_mul _ _ _
          _ = ∑ a : Fin m, ∑ b : Fin n, (P i a * u a) * (v b * Q b j) :=
            Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _

@[simp]
lemma outerVec_transpose {m n : ℕ} (u : Fin m → ℂ) (v : Fin n → ℂ) :
    (outerVec u v)ᵀ = outerVec v u := by
  ext i j
  simp [outerVec_apply, mul_comm]

/-- Extract the 3 matrix slices of a `Holor ℂ [m, n, 3]`. -/
def slicesOfHolor {m n : ℕ} (T : Holor ℂ [m, n, 3]) :
    Fin 3 → Matrix (Fin m) (Fin n) ℂ := fun k =>
  Matrix.of fun i j =>
    T ⟨[i.1, j.1, k.1],
      List.Forall₂.cons i.2 (List.Forall₂.cons j.2 (List.Forall₂.cons k.2 List.Forall₂.nil))⟩

/-- `TripleRankLe r A₁ A₂ A₃` asserts that `A₁, A₂, A₃` lie simultaneously in the span of
at most `r` rank-1 matrices (each weighted by `w t 0`, `w t 1`, `w t 2`). -/
def TripleRankLe {m n : ℕ} (r : ℕ) (A₁ A₂ A₃ : Matrix (Fin m) (Fin n) ℂ) : Prop :=
  ∃ (u : Fin r → Fin m → ℂ) (v : Fin r → Fin n → ℂ) (w : Fin r → Fin 3 → ℂ),
    A₁ = (∑ t : Fin r, w t 0 • outerVec (u t) (v t)) ∧
    A₂ = (∑ t : Fin r, w t 1 • outerVec (u t) (v t)) ∧
    A₃ = (∑ t : Fin r, w t 2 • outerVec (u t) (v t))

/-- Convert a `TripleRankLe` bound on the slices of `T` into `T.cprank ≤ r`. -/
theorem cprank_le_of_tripleRankLe {m n r : ℕ} (T : Holor ℂ [m, n, 3])
    (h : TripleRankLe r (slicesOfHolor T 0) (slicesOfHolor T 1) (slicesOfHolor T 2)) :
    T.cprank ≤ r := by
  rcases h with ⟨u, v, w, h0, h1, h2⟩
  have hT : T = ∑ t : Fin r, rank1Holor (u t) (v t) (w t) := by
    funext ⟨is, his⟩
    match is, his with
    | [i, j, k], his =>
      have hi : i < m := (List.forall₂_cons.mp his).1
      have hj : j < n := (List.forall₂_cons.mp (List.forall₂_cons.mp his).2).1
      have hk : k < 3 :=
        (List.forall₂_cons.mp (List.forall₂_cons.mp (List.forall₂_cons.mp his).2).2).1
      have heval : (∑ t : Fin r, rank1Holor (u t) (v t) (w t)) ⟨[i, j, k], his⟩ =
          ∑ t : Fin r, w t ⟨k, hk⟩ * (u t ⟨i, hi⟩ * v t ⟨j, hj⟩) := by
        induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
        | empty =>
          change (0 : Holor ℂ [m, n, 3]) ⟨[i, j, k], his⟩ = 0
          rfl
        | @insert a s has ih =>
          rw [Finset.sum_insert has, Finset.sum_insert has]
          change rank1Holor (u a) (v a) (w a) ⟨[i, j, k], his⟩ +
              (∑ t ∈ s, rank1Holor (u t) (v t) (w t)) ⟨[i, j, k], his⟩ = _
          rw [ih, rank1Holor_apply (u a) (v a) (w a) ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ his]
          ring
      have hslice : T ⟨[i, j, k], his⟩ = slicesOfHolor T ⟨k, hk⟩ ⟨i, hi⟩ ⟨j, hj⟩ := rfl
      rw [hslice, heval]
      interval_cases k
      · have h0ij := congrFun (congrFun h0 ⟨i, hi⟩) ⟨j, hj⟩
        simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, outerVec_apply] using h0ij
      · have h1ij := congrFun (congrFun h1 ⟨i, hi⟩) ⟨j, hj⟩
        simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, outerVec_apply] using h1ij
      · have h2ij := congrFun (congrFun h2 ⟨i, hi⟩) ⟨j, hj⟩
        simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, outerVec_apply] using h2ij
  have hmax : Holor.CPRankMax r T := by
    rw [hT]
    have hc := Holor.cprankMax_sum (Finset.univ : Finset (Fin r))
      (fun t => rank1Holor (u t) (v t) (w t))
      (fun t _ => Holor.cprankMax_1 (cprankMax1_rank1Holor (u t) (v t) (w t)))
    simpa [Finset.card_univ, Fintype.card_fin] using hc
  let _ := Classical.decPred fun k : ℕ => Holor.CPRankMax k T
  exact Nat.find_min' _ hmax

end HolorBridge

section Structural

variable {m n : ℕ}

lemma tripleRankLe_zero_of_zero (r : ℕ) :
    TripleRankLe r (0 : Matrix (Fin m) (Fin n) ℂ) 0 0 := by
  refine ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, ?_, ?_, ?_⟩ <;> simp [outerVec]

lemma tripleRankLe_zero : TripleRankLe 0 (0 : Matrix (Fin m) (Fin n) ℂ) 0 0 :=
  tripleRankLe_zero_of_zero 0

lemma tripleRankLe_one (u : Fin m → ℂ) (v : Fin n → ℂ) (c₀ c₁ c₂ : ℂ) :
    TripleRankLe 1 (c₀ • outerVec u v) (c₁ • outerVec u v) (c₂ • outerVec u v) := by
  refine ⟨fun _ => u, fun _ => v, fun _ k => ![c₀, c₁, c₂] k, ?_, ?_, ?_⟩ <;> simp

lemma tripleRankLe_add {r₁ r₂ : ℕ} {A₁ A₂ A₃ B₁ B₂ B₃ : Matrix (Fin m) (Fin n) ℂ}
    (hA : TripleRankLe r₁ A₁ A₂ A₃) (hB : TripleRankLe r₂ B₁ B₂ B₃) :
    TripleRankLe (r₁ + r₂) (A₁ + B₁) (A₂ + B₂) (A₃ + B₃) := by
  rcases hA with ⟨uA, vA, wA, hA1, hA2, hA3⟩
  rcases hB with ⟨uB, vB, wB, hB1, hB2, hB3⟩
  refine ⟨Fin.append uA uB, Fin.append vA vB, Fin.append wA wB, ?_, ?_, ?_⟩
  · rw [hA1, hB1, Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]
  · rw [hA2, hB2, Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]
  · rw [hA3, hB3, Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]

lemma tripleRankLe_mono {r₁ r₂ : ℕ} (h : r₁ ≤ r₂)
    {A₁ A₂ A₃ : Matrix (Fin m) (Fin n) ℂ} (hr : TripleRankLe r₁ A₁ A₂ A₃) :
    TripleRankLe r₂ A₁ A₂ A₃ := by
  have hsum : r₁ + (r₂ - r₁) = r₂ := Nat.add_sub_of_le h
  rw [← hsum]
  simpa using tripleRankLe_add hr (tripleRankLe_zero_of_zero (r₂ - r₁))

lemma tripleRankLe_add_one {r : ℕ} {A₁ A₂ A₃ : Matrix (Fin m) (Fin n) ℂ}
    (h : TripleRankLe r A₁ A₂ A₃) (u : Fin m → ℂ) (v : Fin n → ℂ) (c₀ c₁ c₂ : ℂ) :
    TripleRankLe (r + 1) (A₁ + c₀ • outerVec u v) (A₂ + c₁ • outerVec u v)
      (A₃ + c₂ • outerVec u v) :=
  tripleRankLe_add h (tripleRankLe_one u v c₀ c₁ c₂)

/-- Replacing slices by linear combinations of `(A₁, A₂, A₃)` preserves `TripleRankLe r`. -/
lemma tripleRankLe_linComb {r : ℕ} {A₁ A₂ A₃ : Matrix (Fin m) (Fin n) ℂ}
    (h : TripleRankLe r A₁ A₂ A₃) (M : Fin 3 → Fin 3 → ℂ) :
    TripleRankLe r
      (M 0 0 • A₁ + M 0 1 • A₂ + M 0 2 • A₃)
      (M 1 0 • A₁ + M 1 1 • A₂ + M 1 2 • A₃)
      (M 2 0 • A₁ + M 2 1 • A₂ + M 2 2 • A₃) := by
  rcases h with ⟨u, v, w, h1, h2, h3⟩
  refine ⟨u, v, fun t k => M k 0 * w t 0 + M k 1 * w t 1 + M k 2 * w t 2, ?_, ?_, ?_⟩
  · rw [h1, h2, h3]
    simp only [Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [add_smul]
  · rw [h1, h2, h3]
    simp only [Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [add_smul]
  · rw [h1, h2, h3]
    simp only [Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [add_smul]

lemma tripleRankLe_of_span {r : ℕ} {A₁ A₂ A₃ B₁ B₂ B₃ : Matrix (Fin m) (Fin n) ℂ}
    (N : Fin 3 → Fin 3 → ℂ)
    (h1 : A₁ = N 0 0 • B₁ + N 0 1 • B₂ + N 0 2 • B₃)
    (h2 : A₂ = N 1 0 • B₁ + N 1 1 • B₂ + N 1 2 • B₃)
    (h3 : A₃ = N 2 0 • B₁ + N 2 1 • B₂ + N 2 2 • B₃)
    (hB : TripleRankLe r B₁ B₂ B₃) :
    TripleRankLe r A₁ A₂ A₃ := by
  rw [h1, h2, h3]
  exact tripleRankLe_linComb hB N

lemma tripleRankLe_swap12 {r : ℕ} {A₁ A₂ A₃ : Matrix (Fin m) (Fin n) ℂ}
    (h : TripleRankLe r A₂ A₁ A₃) : TripleRankLe r A₁ A₂ A₃ :=
  tripleRankLe_of_span ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]
    (by simp) (by simp) (by simp) h

lemma tripleRankLe_swap23 {r : ℕ} {A₁ A₂ A₃ : Matrix (Fin m) (Fin n) ℂ}
    (h : TripleRankLe r A₁ A₃ A₂) : TripleRankLe r A₁ A₂ A₃ :=
  tripleRankLe_of_span ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
    (by simp) (by simp) (by simp) h

lemma tripleRankLe_swap13 {r : ℕ} {A₁ A₂ A₃ : Matrix (Fin m) (Fin n) ℂ}
    (h : TripleRankLe r A₃ A₂ A₁) : TripleRankLe r A₁ A₂ A₃ :=
  tripleRankLe_of_span ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]]
    (by simp) (by simp) (by simp) h

lemma tripleRankLe_smul_third {r : ℕ} {A₁ A₂ A₃ : Matrix (Fin m) (Fin n) ℂ}
    (c : ℂ) (hc : c ≠ 0) (h : TripleRankLe r A₁ A₂ (c • A₃)) :
    TripleRankLe r A₁ A₂ A₃ :=
  tripleRankLe_of_span ![![1, 0, 0], ![0, 1, 0], ![0, 0, c⁻¹]]
    (by simp) (by simp) (by simp [smul_smul, hc]) h

lemma tripleRankLe_add_smul21 {r : ℕ} {A₁ A₂ A₃ : Matrix (Fin m) (Fin n) ℂ}
    (c : ℂ) (h : TripleRankLe r A₁ (A₂ + c • A₁) A₃) :
    TripleRankLe r A₁ A₂ A₃ :=
  tripleRankLe_of_span ![![1, 0, 0], ![-c, 1, 0], ![0, 0, 1]]
    (by simp) (by simp [neg_smul]) (by simp) h

lemma tripleRankLe_add_smul31 {r : ℕ} {A₁ A₂ A₃ : Matrix (Fin m) (Fin n) ℂ}
    (c : ℂ) (h : TripleRankLe r A₁ A₂ (A₃ + c • A₁)) :
    TripleRankLe r A₁ A₂ A₃ :=
  tripleRankLe_of_span ![![1, 0, 0], ![0, 1, 0], ![-c, 0, 1]]
    (by simp) (by simp) (by simp [neg_smul]) h

lemma tripleRankLe_mul {m' n' r : ℕ} (P : Matrix (Fin m') (Fin m) ℂ)
    (Q : Matrix (Fin n) (Fin n') ℂ) {A₁ A₂ A₃ : Matrix (Fin m) (Fin n) ℂ}
    (h : TripleRankLe r A₁ A₂ A₃) :
    TripleRankLe r (P * A₁ * Q) (P * A₂ * Q) (P * A₃ * Q) := by
  rcases h with ⟨u, v, w, h1, h2, h3⟩
  refine ⟨fun t => P *ᵥ u t, fun t => v t ᵥ* Q, w, ?_, ?_, ?_⟩
  · rw [h1, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_outerVec_mul]
  · rw [h2, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_outerVec_mul]
  · rw [h3, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_outerVec_mul]

lemma tripleRankLe_of_mul_equiv {r : ℕ} (P : Matrix (Fin m) (Fin m) ℂ)
    (Q : Matrix (Fin n) (Fin n) ℂ) (hP : P.det ≠ 0) (hQ : Q.det ≠ 0)
    {A₁ A₂ A₃ : Matrix (Fin m) (Fin n) ℂ}
    (h : TripleRankLe r (P * A₁ * Q) (P * A₂ * Q) (P * A₃ * Q)) :
    TripleRankLe r A₁ A₂ A₃ := by
  have h1 := tripleRankLe_mul P⁻¹ Q⁻¹ h
  have hPu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  have hQu : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ
  have hL : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul _ hPu
  have hR : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv _ hQu
  have heq : ∀ A : Matrix (Fin m) (Fin n) ℂ, P⁻¹ * (P * A * Q) * Q⁻¹ = A := fun A => by
    calc P⁻¹ * (P * A * Q) * Q⁻¹
        = (P⁻¹ * P) * A * (Q * Q⁻¹) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hL, hR, Matrix.one_mul, Matrix.mul_one]
  rwa [heq A₁, heq A₂, heq A₃] at h1

lemma tripleRankLe_transpose {r : ℕ} {A₁ A₂ A₃ : Matrix (Fin m) (Fin n) ℂ}
    (h : TripleRankLe r A₁ᵀ A₂ᵀ A₃ᵀ) :
    TripleRankLe r A₁ A₂ A₃ := by
  rcases h with ⟨u, v, w, h1, h2, h3⟩
  refine ⟨v, u, w, ?_, ?_, ?_⟩
  · rw [← Matrix.transpose_transpose A₁, h1, Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun t _ => by simp
  · rw [← Matrix.transpose_transpose A₂, h2, Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun t _ => by simp
  · rw [← Matrix.transpose_transpose A₃, h3, Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun t _ => by simp

lemma tripleRankLe_reindex {m' n' r : ℕ} (e : Fin m ≃ Fin m') (f : Fin n ≃ Fin n')
    {A₁ A₂ A₃ : Matrix (Fin m) (Fin n) ℂ}
    (h : TripleRankLe r (A₁.reindex e f) (A₂.reindex e f) (A₃.reindex e f)) :
    TripleRankLe r A₁ A₂ A₃ := by
  rcases h with ⟨u, v, w, h1, h2, h3⟩
  refine ⟨fun t i => u t (e i), fun t j => v t (f j), w, ?_, ?_, ?_⟩
  · ext i j
    have hij := congrFun (congrFun h1 (e i)) (f j)
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, outerVec_apply] using hij
  · ext i j
    have hij := congrFun (congrFun h2 (e i)) (f j)
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, outerVec_apply] using hij
  · ext i j
    have hij := congrFun (congrFun h3 (e i)) (f j)
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, outerVec_apply] using hij

end Structural

section DiagonalAndEigen

private lemma diag_entry_eq_sum_single {n : ℕ} (S : Finset (Fin n)) (d : Fin n → ℂ)
    (e : ↥S ≃ Fin S.card) (hd : ∀ i, i ∉ S → d i = 0) (i j : Fin n) :
    (if i = j then d i else 0) =
      ∑ x : Fin S.card,
        d (e.symm x).1 *
          ((if i = (e.symm x).1 then (1 : ℂ) else 0) *
           (if j = (e.symm x).1 then (1 : ℂ) else 0)) := by
  rw [Fintype.sum_equiv e.symm _ (fun b : ↥S =>
    d b.1 * ((if i = b.1 then (1 : ℂ) else 0) * (if j = b.1 then (1 : ℂ) else 0)))
    (fun _ => rfl)]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ S
    · rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp
      · intro b _ hbi
        have hne : i ≠ b.1 := fun h => hbi (Subtype.ext h.symm)
        simp [hne]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · simp only [↓reduceIte, hd i hi]
      refine (Finset.sum_eq_zero fun b _ => ?_).symm
      have hne : i ≠ b.1 := fun h => hi (h ▸ b.2)
      simp [hne]
  · simp only [hij, ↓reduceIte]
    refine (Finset.sum_eq_zero fun b _ => ?_).symm
    by_cases hbi : i = b.1
    · have hbj : j ≠ b.1 := fun h => hij (hbi.trans h.symm)
      simp [hbj]
    · simp [hbi]

/-- Diagonal matrices supported on `S : Finset (Fin n)` have `TripleRankLe S.card`. -/
lemma tripleRankLe_diag_support {n : ℕ} (S : Finset (Fin n)) (d₁ d₂ d₃ : Fin n → ℂ)
    (h₁ : ∀ i, i ∉ S → d₁ i = 0) (h₂ : ∀ i, i ∉ S → d₂ i = 0)
    (h₃ : ∀ i, i ∉ S → d₃ i = 0) :
    TripleRankLe S.card (Matrix.diagonal d₁) (Matrix.diagonal d₂) (Matrix.diagonal d₃) := by
  have hcard : Fintype.card ↥S = S.card := Fintype.card_coe S
  let e : ↥S ≃ Fin S.card := (Fintype.equivFin ↥S).trans (finCongr hcard)
  refine ⟨fun t i => if i = (e.symm t).1 then (1 : ℂ) else 0,
    fun t j => if j = (e.symm t).1 then (1 : ℂ) else 0,
    fun t k => ![d₁ (e.symm t).1, d₂ (e.symm t).1, d₃ (e.symm t).1] k, ?_, ?_, ?_⟩
  · ext i j
    simpa [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, outerVec_apply]
      using diag_entry_eq_sum_single S d₁ e h₁ i j
  · ext i j
    simpa [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, outerVec_apply]
      using diag_entry_eq_sum_single S d₂ e h₂ i j
  · ext i j
    simpa [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, outerVec_apply]
      using diag_entry_eq_sum_single S d₃ e h₃ i j

/-- Arbitrary triple of `n × n` diagonal matrices has `TripleRankLe n`. -/
lemma tripleRankLe_diag {n : ℕ} (d₁ d₂ d₃ : Fin n → ℂ) :
    TripleRankLe n (Matrix.diagonal d₁) (Matrix.diagonal d₂) (Matrix.diagonal d₃) := by
  have h := tripleRankLe_diag_support Finset.univ d₁ d₂ d₃
    (fun _ hi => (hi (Finset.mem_univ _)).elim)
    (fun _ hi => (hi (Finset.mem_univ _)).elim)
    (fun _ hi => (hi (Finset.mem_univ _)).elim)
  simpa [Finset.card_univ, Fintype.card_fin] using h

/-- If diagonal matrices vanish at index `k₀`, they have `TripleRankLe (n - 1)`. -/
lemma tripleRankLe_diag_erase {n : ℕ} (k₀ : Fin n) (d₁ d₂ d₃ : Fin n → ℂ)
    (h1 : d₁ k₀ = 0) (h2 : d₂ k₀ = 0) (h3 : d₃ k₀ = 0) :
    TripleRankLe (n - 1) (Matrix.diagonal d₁) (Matrix.diagonal d₂) (Matrix.diagonal d₃) := by
  have h := tripleRankLe_diag_support (Finset.univ.erase k₀) d₁ d₂ d₃
    (fun i hi => by
      have hik : i = k₀ := by
        by_contra hne
        exact hi (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
      exact hik ▸ h1)
    (fun i hi => by
      have hik : i = k₀ := by
        by_contra hne
        exact hi (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
      exact hik ▸ h2)
    (fun i hi => by
      have hik : i = k₀ := by
        by_contra hne
        exact hi (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
      exact hik ▸ h3)
  simpa [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin] using h

/-- If `A` is invertible and `A⁻¹ * B` has `n` distinct eigenvalues in `ℂ`, then
`TripleRankLe n A B 0`. -/
theorem tripleRankLe_pair_zero_of_distinct_roots {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.det ≠ 0) (μ : Fin n → ℂ) (hμ : Function.Injective μ)
    (hroots : ∀ j, (A⁻¹ * B).charpoly.IsRoot (μ j)) :
    TripleRankLe n A B 0 := by
  let M := A⁻¹ * B
  have hEig : ∀ j, Module.End.HasEigenvalue M.mulVecLin (μ j) := fun j => by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_mulVecLin]
    exact hroots j
  have hv : ∀ j, ∃ v : Fin n → ℂ, Module.End.HasEigenvector M.mulVecLin (μ j) v :=
    fun j => (hEig j).exists_hasEigenvector
  choose v hv using hv
  have hv_indep : LinearIndependent ℂ v :=
    Module.End.eigenvectors_linearIndependent' M.mulVecLin μ hμ v hv
  let V : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => v j i
  have hV_col : V.col = fun j i => v j i := rfl
  have hV_inj : Function.Injective V.mulVec := by
    rw [Matrix.mulVec_injective_iff]
    simpa [hV_col] using hv_indep
  have hV_det : V.det ≠ 0 := by
    intro hdet
    obtain ⟨x, hx0, hVx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    apply hx0
    apply hV_inj
    simpa using hVx
  have hMV : M * V = V * Matrix.diagonal μ := by
    ext i j
    have hmul : M *ᵥ v j = μ j • v j := by
      have hvec := (Module.End.mem_eigenspace_iff.mp (hv j).1)
      simpa [Matrix.mulVecLin_apply] using hvec
    have hmul_i := congrFun hmul i
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, V, Matrix.of_apply,
      Pi.smul_apply, smul_eq_mul] at hmul_i ⊢
    simpa [mul_comm] using hmul_i
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hVu : IsUnit V.det := isUnit_iff_ne_zero.mpr hV_det
  have hA_conj : (A * V) * (Matrix.diagonal fun _ => (1 : ℂ)) * V⁻¹ = A := by
    simp [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hVu]
  have hB_conj : (A * V) * (Matrix.diagonal μ) * V⁻¹ = B := by
    calc (A * V) * Matrix.diagonal μ * V⁻¹
        = A * (V * Matrix.diagonal μ) * V⁻¹ := by simp [Matrix.mul_assoc]
      _ = A * (M * V) * V⁻¹ := by rw [← hMV]
      _ = (A * (A⁻¹ * B)) * (V * V⁻¹) := by simp [M, Matrix.mul_assoc]
      _ = B := by
        rw [← Matrix.mul_assoc A A⁻¹ B, Matrix.mul_nonsing_inv _ hAu, Matrix.one_mul,
          Matrix.mul_nonsing_inv _ hVu, Matrix.mul_one]
  have h0_conj : (A * V) * (Matrix.diagonal (0 : Fin n → ℂ)) * V⁻¹ = 0 := by simp
  rw [← hA_conj, ← hB_conj, ← h0_conj]
  exact tripleRankLe_mul (A * V) V⁻¹ (tripleRankLe_diag _ μ 0)

/-- If `A` is invertible and `(A⁻¹ * B).charpoly` is separable over `ℂ`, then `TripleRankLe n A B 0`. -/
theorem tripleRankLe_pair_zero_of_separable {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.det ≠ 0) (hsep : Polynomial.Separable (A⁻¹ * B).charpoly) :
    TripleRankLe n A B 0 := by
  let p : Polynomial ℂ := (A⁻¹ * B).charpoly
  have hsplits : p.Splits := IsAlgClosed.splits p
  have hdeg : p.natDegree = n := by
    simp [p, Fintype.card_fin]
  have hnodup : p.roots.Nodup := Polynomial.nodup_roots hsep
  have hcard : p.roots.toFinset.card = n := by
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hsplits.natDegree_eq_card_roots, hdeg]
  let e : p.roots.toFinset ≃ Fin n := (Fintype.equivFin _).trans (finCongr (by simpa using hcard))
  let μ : Fin n → ℂ := fun j => (e.symm j).1
  have hμ : Function.Injective μ := Subtype.val_injective.comp e.symm.injective
  have hroots : ∀ j, p.IsRoot (μ j) := fun j =>
    (Polynomial.mem_roots (Matrix.charpoly_monic (A⁻¹ * B)).ne_zero).mp
      (Multiset.mem_toFinset.mp (e.symm j).2)
  exact tripleRankLe_pair_zero_of_distinct_roots A B hA μ hμ hroots

end DiagonalAndEigen

end TensorRank
