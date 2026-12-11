import Target

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hleft : 2 ∣ 690 ∧ ArithmeticFunction.sigma 1 690 % 690 = 3 + 690 / 2 := by
    rw [ArithmeticFunction.sigma_one_apply]
    decide +kernel
  have hright := (h 690 (by decide)).mp hleft
  exact hright.1.2.2.2 23 (by decide) (by decide) (by decide +kernel)
