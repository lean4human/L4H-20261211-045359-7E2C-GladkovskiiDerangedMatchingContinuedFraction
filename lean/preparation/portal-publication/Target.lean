import Mathlib

def wishpool_target_prop : Prop :=
  ∀ a : ℕ → ℕ,
    a 0 = 1 →
    a 1 = 0 →
    (∀ n : ℕ, a (n + 2) = 2 * (n + 1) * (a (n + 1) + a n)) →
    ∃ t : ℕ → ℕ → ℚ,
      (∀ k : ℕ, t k 0 = 1) ∧
      (∀ k n : ℕ,
        t k (n + 1) + t k n =
          (if n = 0 then (1 : ℚ) else 0) +
            ((k : ℚ) + 1) *
              Finset.sum (Finset.range (n + 1))
                (fun i => t k i * t (k + 1) (n - i))) ∧
      t 0 0 = (a 0 : ℚ) ∧
      (∀ n : ℕ, t 0 (n + 1) = (a (n + 1) : ℚ) + (a n : ℚ))
