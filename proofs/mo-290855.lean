import OMAStatements.S_mo_290855

-- Problem: Symmetric space, octonionic structure and Lie triple system
-- Upstream: formal-conjectures statements/mo-290855.lean:0 (declaration OMA.S_mo_290855.main)
-- Credit: @indexasuna (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_290855

private lemma octGram_eq_transpose_mul (x y : Oct) :
    octGram x y = (columns x).transpose * columns y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [octGram, P, octJ, polar, octMul, octStar, columns, coeff,
      Matrix.mul_apply, Fin.sum_univ_four]

private lemma fromBlocks_sub {n m p q R : Type*} [AddGroup R]
    (A₁ A₂ : Matrix n p R) (B₁ B₂ : Matrix n q R)
    (C₁ C₂ : Matrix m p R) (D₁ D₂ : Matrix m q R) :
    Matrix.fromBlocks A₁ B₁ C₁ D₁ - Matrix.fromBlocks A₂ B₂ C₂ D₂ =
      Matrix.fromBlocks (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  ext i j
  cases i <;> cases j <;> simp

theorem OMA.solution : type_of% @OMA.S_mo_290855.main := by
  intro x y z
  rw [octGram_eq_transpose_mul x z, octGram_eq_transpose_mul y z,
      octGram_eq_transpose_mul x y, octGram_eq_transpose_mul y x]
  set X := columns x
  set Y := columns y
  set Z := columns z
  have h1 : S_mo_290855.comm (tangent x) (tangent y) =
      Matrix.fromBlocks (Y.transpose * X - X.transpose * Y) 0 0
        (Y * X.transpose - X * Y.transpose) := by
    unfold S_mo_290855.comm tangent
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, fromBlocks_sub]
    simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.neg_mul, Matrix.mul_neg,
      zero_add, add_zero, sub_self, neg_sub_neg]
    rfl
  rw [h1]
  unfold S_mo_290855.comm tangent
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, fromBlocks_sub]
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.neg_mul, Matrix.mul_neg,
    zero_add, add_zero, sub_self, sub_zero, neg_zero]
  congr 1
  · simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  · simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
