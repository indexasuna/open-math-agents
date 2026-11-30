import OMAReductions.R_OeisA214497_conjecture_R1

theorem OMA.k (n k : ℕ) (hk : k < 3 ^ n) (h1 : ((3 ^ n - k) * 2 ^ n - 1).Prime)
    (h2 : ((3 ^ n - k) * 2 ^ n + 1).Prime) : (OeisA214497.a n).isSome := by
  unfold OeisA214497.a
  rw [List.find?_isSome]
  exact ⟨k, List.mem_range.2 hk, by simp [h1, h2]⟩

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA214497_conjecture_R1.H1 := by
  intro n hy0 hN
  interval_cases n
  · apply OMA.k 1 0 <;> norm_num
  · apply OMA.k 2 6 <;> norm_num
  · apply OMA.k 3 3 <;> norm_num
  · apply OMA.k 4 9 <;> norm_num
  · apply OMA.k 5 9 <;> norm_num
  · apply OMA.k 6 6 <;> norm_num
  · apply OMA.k 7 3 <;> norm_num
  · apply OMA.k 8 93 <;> norm_num
  · apply OMA.k 9 3 <;> norm_num
  · apply OMA.k 10 54 <;> norm_num
  · apply OMA.k 11 18 <;> norm_num
