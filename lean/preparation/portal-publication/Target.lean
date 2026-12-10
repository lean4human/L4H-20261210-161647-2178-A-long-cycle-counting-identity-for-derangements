import Mathlib

-- Source (note.tex, §1): D_n is the number of derangements of {1,…,n}
-- (D_0 = 1 and D_1 = 0 hold automatically for this definition).
noncomputable def derangementCount (n : ℕ) : ℕ :=
  Nat.card {σ : Equiv.Perm (Fin n) // ∀ x, σ x ≠ x}

-- Source (note.tex, §1): for 2 ≤ k ≤ n, T(n,k) counts the derangements of
-- {1,…,n} having no cycle of length k (`cycleType` lists cycle lengths ≥ 2).
noncomputable def A378495T (n k : ℕ) : ℕ :=
  Nat.card {σ : Equiv.Perm (Fin n) // (∀ x, σ x ≠ x) ∧ k ∉ σ.cycleType}

def wishpool_target_prop : Prop :=
  ∀ n k : ℕ, 2 ≤ k → k ≤ n → n < 2 * k →
    ((derangementCount n : ℚ) - A378495T n k
        = (n.choose k : ℚ) * ((k - 1).factorial : ℚ) * derangementCount (n - k)) ∧
    ((derangementCount n : ℚ) - A378495T n k
        = (n.factorial : ℚ) / ((k : ℚ) * ((n - k).factorial : ℚ)) * derangementCount (n - k))
