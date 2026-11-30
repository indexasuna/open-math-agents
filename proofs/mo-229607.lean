import OMAStatements.S_mo_229607
import Mathlib

open PowerSeries Finset

theorem OMA.solution : type_of% @OMA.S_mo_229607.main := by
  intro F h0 hF
  have c0 : coeff 0 F = 0 := by simpa using h0
  have c1 := congrArg (coeff 1) hF
  norm_num [pow_succ, coeff_X, coeff_C_mul, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, c0] at c1
  have c2 := congrArg (coeff 2) hF
  norm_num [pow_succ, coeff_X, coeff_C_mul, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, c0, c1] at c2
  have c3 := congrArg (coeff 3) hF
  norm_num [pow_succ, coeff_X, coeff_C_mul, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, c0, c1, c2] at c3
  have c4 := congrArg (coeff 4) hF
  norm_num [pow_succ, coeff_X, coeff_C_mul, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, c0, c1, c2, c3] at c4
  have c5 := congrArg (coeff 5) hF
  norm_num [pow_succ, coeff_X, coeff_C_mul, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, c0, c1, c2, c3, c4] at c5
  have c6 := congrArg (coeff 6) hF
  norm_num [pow_succ, coeff_X, coeff_C_mul, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, c0, c1, c2, c3, c4, c5] at c6
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · norm_num [Nat.factorial, c1]
  · norm_num [Nat.factorial, c2]
  · norm_num [Nat.factorial, c3]
  · norm_num [Nat.factorial, c4]
  · norm_num [Nat.factorial, c5]
  · norm_num [Nat.factorial, c6]
  · intro n hn1 hn2
    interval_cases n <;> norm_num [Nat.factorial, c1, c2, c3, c4, c5, c6]
