import Target

open PowerSeries
open scoped PowerSeries

private def risingCoeff (k n : ℕ) : ℚ :=
  (k.ascFactorial (2 * n) : ℚ) / (2 ^ n * n.factorial)

private noncomputable def factorialSeries (k : ℕ) : ℚ⟦X⟧ := mk (risingCoeff k)

private theorem coeff_factorialSeries (k n : ℕ) :
    coeff n (factorialSeries k) = risingCoeff k n := coeff_mk _ _

private theorem factorialSeries_const (k : ℕ) : constantCoeff (factorialSeries k) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_factorialSeries]
  simp [risingCoeff]

private theorem factorialSeries_zero : factorialSeries 0 = 1 := by
  ext n
  rw [coeff_factorialSeries, coeff_one]
  cases n with
  | zero => simp [risingCoeff]
  | succ n =>
    have hz : (0 : ℕ).ascFactorial (2 * (n + 1)) = 0 := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.zero_ascFactorial]
    simp [risingCoeff, hz]

private theorem risingCoeff_step (k n : ℕ) :
    risingCoeff (k + 1) (n + 1) - risingCoeff k (n + 1) =
      ((k : ℚ) + 1) * risingCoeff (k + 2) n := by
  have hidx : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
  have hp : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
  simp only [risingCoeff, hidx]
  rw [Nat.ascFactorial_succ (n := k + 1) (k := 2 * n + 1),
    Nat.ascFactorial_succ (n := k) (k := 2 * n + 1), ← Nat.succ_ascFactorial k (2 * n + 1)]
  have hnext : (k + 1).ascFactorial (2 * n + 1) = (k + 1) * (k + 2).ascFactorial (2 * n) := by
    rw [Nat.ascFactorial_succ, ← Nat.succ_ascFactorial (k + 1)]
  rw [hnext]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.factorial_succ, pow_succ]
  field_simp
  ring

private theorem factorialSeries_step (k : ℕ) :
    factorialSeries (k + 1) - factorialSeries k = C ((k : ℚ) + 1) * (X * factorialSeries (k + 2)) := by
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply, factorialSeries_const]
  | succ n =>
    rw [map_sub, coeff_C_mul, coeff_succ_X_mul]
    simp only [coeff_factorialSeries]
    exact risingCoeff_step k n

private theorem risingCoeff_one_step (n : ℕ) :
    risingCoeff 1 (n + 1) = (2 * (n : ℚ) + 1) * risingCoeff 1 n := by
  have hp : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
  simp only [risingCoeff, Nat.one_ascFactorial, show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
  rw [Nat.factorial_succ (2 * n + 1), Nat.factorial_succ (2 * n), Nat.factorial_succ n]
  push_cast
  rw [pow_succ]
  field_simp
  ring

private theorem factorialSeries_one_ode :
    factorialSeries 1 - 1 = X * factorialSeries 1 + C (2 : ℚ) * (X ^ 2 * (d⁄dX (factorialSeries 1))) := by
  ext n
  rcases n with _ | _ | n
  · simp [coeff_zero_eq_constantCoeff_apply, factorialSeries_const]
  · simp [map_sub, coeff_factorialSeries, coeff_one, pow_two, mul_assoc, risingCoeff]
  · rw [map_sub, map_add, coeff_succ_X_mul, coeff_C_mul, pow_two, mul_assoc,
      coeff_succ_X_mul, coeff_succ_X_mul, coeff_derivative, coeff_one]
    simp only [coeff_factorialSeries, Nat.succ_ne_zero, ite_false, sub_zero]
    rw [risingCoeff_one_step]
    push_cast
    ring

private noncomputable def shiftDenom : ℚ⟦X⟧ := 1 + X
private noncomputable def shiftArg : ℚ⟦X⟧ := X * shiftDenom⁻¹
private noncomputable def shiftedSeries (k : ℕ) : ℚ⟦X⟧ := (factorialSeries k).subst shiftArg
private noncomputable def fractionSeries (k : ℕ) : ℚ⟦X⟧ := shiftedSeries (k + 1) * (shiftedSeries k)⁻¹

private theorem shiftDenom_const : constantCoeff shiftDenom = 1 := by simp [shiftDenom]
private theorem shiftDenom_inv : shiftDenom * shiftDenom⁻¹ = 1 := by
  apply PowerSeries.mul_inv_cancel
  rw [shiftDenom_const]
  norm_num

private theorem shiftArg_const : constantCoeff shiftArg = 0 := by simp [shiftArg]
private theorem shiftArg_subst : HasSubst shiftArg := HasSubst.of_constantCoeff_zero' shiftArg_const

private theorem shiftedSeries_const (k : ℕ) : constantCoeff (shiftedSeries k) = 1 := by
  unfold shiftedSeries
  rw [PowerSeries.constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero shiftArg_const,
    factorialSeries_const, map_one]

private theorem shiftedSeries_ne (k : ℕ) : constantCoeff (shiftedSeries k) ≠ 0 := by
  rw [shiftedSeries_const]
  exact one_ne_zero

private theorem shiftedSeries_zero : shiftedSeries 0 = 1 := by
  unfold shiftedSeries
  rw [factorialSeries_zero, ← coe_substAlgHom shiftArg_subst, map_one]

private theorem fractionSeries_const (k : ℕ) : constantCoeff (fractionSeries k) = 1 := by
  simp [fractionSeries, shiftedSeries_const]

private theorem fractionSeries_step (k : ℕ) :
    shiftDenom * fractionSeries k = shiftDenom + C ((k : ℚ) + 1) * (X * (fractionSeries k * fractionSeries (k + 1))) := by
  have hs := congrArg (fun f : ℚ⟦X⟧ => f.subst shiftArg) (factorialSeries_step k)
  simp only [subst_sub shiftArg_subst, subst_mul shiftArg_subst, subst_C, subst_X shiftArg_subst] at hs
  change shiftedSeries (k + 1) - shiftedSeries k = C ((k : ℚ) + 1) * (shiftArg * shiftedSeries (k + 2)) at hs
  have hcor : fractionSeries k * fractionSeries (k + 1) = shiftedSeries (k + 2) * (shiftedSeries k)⁻¹ := by
    unfold fractionSeries
    calc
      _ = (shiftedSeries (k + 1) * (shiftedSeries (k + 1))⁻¹) *
          (shiftedSeries (k + 2) * (shiftedSeries k)⁻¹) := by ring
      _ = _ := by rw [PowerSeries.mul_inv_cancel _ (shiftedSeries_ne _), one_mul]
  have ht := congrArg (fun f : ℚ⟦X⟧ => f * (shiftedSeries k)⁻¹) hs
  rw [sub_mul, PowerSeries.mul_inv_cancel _ (shiftedSeries_ne k)] at ht
  change fractionSeries k - 1 = _ at ht
  have ha : shiftDenom * shiftArg = X := by
    unfold shiftArg
    calc
      _ = X * (shiftDenom * shiftDenom⁻¹) := by ring
      _ = _ := by rw [shiftDenom_inv, mul_one]
  rw [hcor]
  calc
    _ = shiftDenom + shiftDenom * (fractionSeries k - 1) := by ring
    _ = shiftDenom + C ((k : ℚ) + 1) * ((shiftDenom * shiftArg) * (shiftedSeries (k + 2) * (shiftedSeries k)⁻¹)) := by
      rw [ht]
      ring
    _ = _ := by rw [ha]

private theorem shiftDenom_derivative : d⁄dX shiftDenom = 1 := by
  simp [shiftDenom, derivative_X]

private theorem shiftArg_derivative : d⁄dX shiftArg = (shiftDenom⁻¹) ^ 2 := by
  unfold shiftArg
  rw [Derivation.leibniz, derivative_X, derivative_inv', shiftDenom_derivative]
  simp only [smul_eq_mul, mul_one]
  have hz : (X : ℚ⟦X⟧) * shiftDenom⁻¹ + shiftDenom⁻¹ = 1 := by
    calc
      _ = shiftDenom * shiftDenom⁻¹ := by unfold shiftDenom; ring
      _ = 1 := shiftDenom_inv
  linear_combination (norm := ring) -shiftDenom⁻¹ * hz

private theorem shiftedSeries_one_ode :
    shiftedSeries 1 - 1 = shiftArg * shiftedSeries 1 + C (2 : ℚ) * (X ^ 2 * (d⁄dX (shiftedSeries 1))) := by
  have hs := congrArg (fun f : ℚ⟦X⟧ => f.subst shiftArg) factorialSeries_one_ode
  simp only [subst_sub shiftArg_subst, subst_add shiftArg_subst, subst_mul shiftArg_subst,
    subst_C, subst_X shiftArg_subst, subst_pow shiftArg_subst] at hs
  have hone : (1 : ℚ⟦X⟧).subst shiftArg = 1 := by rw [← coe_substAlgHom shiftArg_subst, map_one]
  rw [hone] at hs
  change shiftedSeries 1 - 1 = shiftArg * shiftedSeries 1 +
    C (2 : ℚ) * (shiftArg ^ 2 * (d⁄dX (factorialSeries 1)).subst shiftArg) at hs
  have hd : d⁄dX (shiftedSeries 1) = (d⁄dX (factorialSeries 1)).subst shiftArg * shiftDenom⁻¹ ^ 2 := by
    rw [shiftedSeries, derivative_subst shiftArg_subst, shiftArg_derivative]
  rw [hs, hd]
  unfold shiftArg
  ring

private noncomputable def derangedSeries : ℚ⟦X⟧ := shiftedSeries 1 * shiftDenom⁻¹

private theorem derangedSeries_relation : shiftDenom * derangedSeries = shiftedSeries 1 := by
  unfold derangedSeries
  calc
    _ = (shiftDenom * shiftDenom⁻¹) * shiftedSeries 1 := by ring
    _ = _ := by rw [shiftDenom_inv, one_mul]

private theorem derangedSeries_ode : derangedSeries - 1 =
    C (2 : ℚ) * (X ^ 2 * (shiftDenom * (d⁄dX derangedSeries) + derangedSeries)) := by
  have hz := shiftedSeries_one_ode
  have hd : d⁄dX (shiftedSeries 1) = shiftDenom * (d⁄dX derangedSeries) + derangedSeries := by
    rw [← derangedSeries_relation, Derivation.leibniz, shiftDenom_derivative]
    simp [smul_eq_mul]
  rw [hd, ← derangedSeries_relation] at hz
  have hY : shiftArg * (shiftDenom * derangedSeries) = X * derangedSeries := by
    unfold shiftArg
    calc
      _ = (shiftDenom * shiftDenom⁻¹) * (X * derangedSeries) := by ring
      _ = _ := by rw [shiftDenom_inv, one_mul]
  rw [hY] at hz
  unfold shiftDenom at hz ⊢
  linear_combination (norm := ring) hz

private theorem derangedSeries_coeff_zero : coeff 0 derangedSeries = 1 := by
  simp [coeff_zero_eq_constantCoeff_apply, derangedSeries, shiftedSeries_const, shiftDenom_const]

private theorem derangedSeries_coeff_one : coeff 1 derangedSeries = 0 := by
  have h := congrArg (coeff 1) derangedSeries_ode
  simpa [map_sub, coeff_one, pow_two, mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_zero_X_mul] using h

private theorem derangedSeries_coeff_step (n : ℕ) :
    coeff (n + 2) derangedSeries = 2 * ((n : ℚ) + 1) *
      (coeff (n + 1) derangedSeries + coeff n derangedSeries) := by
  have h := congrArg (coeff (n + 2)) derangedSeries_ode
  have hX (p : ℚ⟦X⟧) : coeff n (X * p) = if n = 0 then 0 else coeff (n - 1) p := by
    cases n <;> simp [coeff_succ_X_mul]
  simp only [shiftDenom, add_mul, one_mul, map_sub, coeff_one, Nat.succ_ne_zero, ite_false,
    sub_zero, coeff_C_mul, pow_two, mul_assoc, coeff_succ_X_mul, map_add, coeff_derivative] at h
  rw [hX] at h
  by_cases hn : n = 0
  · subst n
    norm_num at h ⊢
    linear_combination h
  · have hidx : n - 1 + 1 = n := by omega
    rw [ite_eq_right hn, coeff_derivative, hidx] at h
    rw [Nat.cast_sub (by omega : 1 ≤ n)] at h
    linear_combination (norm := ring) h

private theorem derangedSeries_matches (a : ℕ → ℕ) (ha0 : a 0 = 1) (ha1 : a 1 = 0)
    (ha : ∀ n, a (n + 2) = 2 * (n + 1) * (a (n + 1) + a n)) :
    ∀ n, coeff n derangedSeries = (a n : ℚ) := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simp [derangedSeries_coeff_zero, ha0]
  | one => simp [derangedSeries_coeff_one, ha1]
  | more n ih₀ ih₁ => rw [derangedSeries_coeff_step, ih₀, ih₁, ha]; push_cast; ring

private theorem fractionSeries_coeff_step (k n : ℕ) :
    coeff (n + 1) (fractionSeries k) + coeff n (fractionSeries k) =
      (if n = 0 then (1 : ℚ) else 0) + ((k : ℚ) + 1) *
        ∑ i ∈ Finset.range (n + 1), coeff i (fractionSeries k) * coeff (n - i) (fractionSeries (k + 1)) := by
  have h := congrArg (coeff (n + 1)) (fractionSeries_step k)
  have hidx : n + 1 = 1 ↔ n = 0 := by omega
  simp only [shiftDenom, add_mul, one_mul] at h
  rw [map_add (coeff (n + 1)), map_add (coeff (n + 1)), map_add (coeff (n + 1)),
    coeff_C_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_mul] at h
  simp only [coeff_one, Nat.succ_ne_zero, ite_false, zero_add, coeff_X, hidx] at h
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    coeff i (fractionSeries k) * coeff j (fractionSeries (k + 1)))] at h
  exact h

private theorem fractionSeries_zero : fractionSeries 0 = shiftDenom * derangedSeries := by
  unfold fractionSeries
  rw [shiftedSeries_zero, derangedSeries_relation]
  simp

theorem wishpool_solution : wishpool_target_prop := by
  intro a ha0 ha1 ha
  have h0 (k : ℕ) : coeff 0 (fractionSeries k) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, fractionSeries_const]
  refine ⟨fun k n => coeff n (fractionSeries k), h0, fractionSeries_coeff_step, ?_, ?_⟩
  · simp [h0, ha0]
  · intro n
    change coeff (n + 1) (fractionSeries 0) = (a (n + 1) : ℚ) + (a n : ℚ)
    rw [fractionSeries_zero, shiftDenom, add_mul, one_mul, map_add, coeff_succ_X_mul,
      derangedSeries_matches a ha0 ha1 ha, derangedSeries_matches a ha0 ha1 ha]
