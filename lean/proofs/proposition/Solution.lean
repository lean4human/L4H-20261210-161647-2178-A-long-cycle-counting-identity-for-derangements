import Target

/-!
Proof outline.  A permutation is a derangement iff its cycle type sums to the
cardinality of the ground type.  When `2k > n`, a derangement of `Fin n` with a
`k`-cycle has cycle type `k ::ₘ m` where `m` is the cycle type of a derangement
of `Fin (n - k)` (and `k ∉ m`).  Mathlib's count of permutations of a given
cycle type (`Equiv.Perm.card_of_cycleType_mul_eq`) compares the two fibres:
(count of type `k ::ₘ m` on `Fin n`) * k * (n-k)! = n! * (count of type `m` on `Fin (n-k)`).
Summing over `m` gives `(D_n - T(n,k)) * k * (n-k)! = n! * D_{n-k}`.
-/

lemma wp_der_iff {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    (∀ x, σ x ≠ x) ↔ σ.cycleType.sum = Fintype.card α := by
  rw [Equiv.Perm.sum_cycleType, Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
  simp only [Equiv.Perm.mem_support]

lemma wp_natCard {β : Type*} [Fintype β] (p : β → Prop) [DecidablePred p] :
    Nat.card {x // p x} = (Finset.univ.filter p).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma wp_arith (A B k j N mp P : ℕ) (h1 : A * (k * mp * P) = N)
    (h2 : B * (mp * P) = j.factorial) : A * (k * j.factorial) = N * B := by
  have hQ : mp * P ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h2
    exact Nat.factorial_ne_zero _ h2.symm
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hQ)
  calc A * (k * j.factorial) * (mp * P) = (A * (k * mp * P)) * j.factorial := by ring
    _ = N * (B * (mp * P)) := by rw [h1, h2]
    _ = N * B * (mp * P) := by ring

lemma wp_fiber_count (n k : ℕ) (m : Multiset ℕ) (hkn : k ≤ n) (hsum : m.sum = n - k)
    (h2 : ∀ a ∈ m, 2 ≤ a) (hk : k ∉ m) (hk2 : 2 ≤ k) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = k ::ₘ m)).card
        * (k * (n - k).factorial)
      = n.factorial *
        (Finset.univ.filter (fun τ : Equiv.Perm (Fin (n - k)) => τ.cycleType = m)).card := by
  have h1 := Equiv.Perm.card_of_cycleType_mul_eq (Fin n) (k ::ₘ m)
  have h2' := Equiv.Perm.card_of_cycleType_mul_eq (Fin (n - k)) m
  simp only [Fintype.card_fin] at h1 h2'
  have hs : (k ::ₘ m).sum = n := by rw [Multiset.sum_cons, hsum]; omega
  have hc1 : (k ::ₘ m).sum ≤ n ∧ ∀ a ∈ k ::ₘ m, 2 ≤ a := by
    refine ⟨hs.le, ?_⟩
    intro a ha
    rcases Multiset.mem_cons.mp ha with rfl | ha
    · exact hk2
    · exact h2 a ha
  have hc2 : m.sum ≤ n - k ∧ ∀ a ∈ m, 2 ≤ a := ⟨hsum.le, h2⟩
  rw [if_pos hc1] at h1
  rw [if_pos hc2] at h2'
  have e1 : (n - (k ::ₘ m).sum).factorial = 1 := by rw [hs, Nat.sub_self, Nat.factorial_zero]
  have e2 : (k ::ₘ m).prod = k * m.prod := Multiset.prod_cons k m
  have hkf : k ∉ m.toFinset := fun h => hk (Multiset.mem_toFinset.mp h)
  have e3 : ∏ a ∈ (k ::ₘ m).toFinset, ((k ::ₘ m).count a).factorial
      = ∏ a ∈ m.toFinset, (m.count a).factorial := by
    rw [Multiset.toFinset_cons, Finset.prod_insert hkf, Multiset.count_cons_self,
      Multiset.count_eq_zero.mpr hk, zero_add, Nat.factorial_one, one_mul]
    apply Finset.prod_congr rfl
    intro a ha
    have hne : a ≠ k := by
      rintro rfl
      exact hkf ha
    rw [Multiset.count_cons_of_ne hne]
  rw [e1, e2, e3, one_mul] at h1
  have e4 : (n - k - m.sum).factorial = 1 := by rw [hsum, Nat.sub_self, Nat.factorial_zero]
  rw [e4, one_mul] at h2'
  exact wp_arith _ _ _ _ _ _ _ h1 h2'

lemma wp_main (n k : ℕ) (hk2 : 2 ≤ k) (hkn : k ≤ n) (hn : n < 2 * k) :
    (Finset.univ.filter
        (fun σ : Equiv.Perm (Fin n) => (∀ x, σ x ≠ x) ∧ k ∈ σ.cycleType)).card
        * (k * (n - k).factorial)
      = n.factorial *
        (Finset.univ.filter (fun τ : Equiv.Perm (Fin (n - k)) => ∀ x, τ x ≠ x)).card := by
  set S := Finset.univ.filter
    (fun σ : Equiv.Perm (Fin n) => (∀ x, σ x ≠ x) ∧ k ∈ σ.cycleType) with hS
  set S' := Finset.univ.filter (fun τ : Equiv.Perm (Fin (n - k)) => ∀ x, τ x ≠ x) with hS'
  set M := S'.image Equiv.Perm.cycleType with hM
  have hMprop : ∀ m ∈ M, m.sum = n - k ∧ ∀ a ∈ m, 2 ≤ a := by
    intro m hm
    rw [hM] at hm
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hm
    have hτ' := (Finset.mem_filter.mp hτ).2
    refine ⟨?_, fun a ha => Equiv.Perm.two_le_of_mem_cycleType ha⟩
    rw [(wp_der_iff τ).mp hτ', Fintype.card_fin]
  have hS'card : S'.card = ∑ m ∈ M,
      (Finset.univ.filter (fun τ : Equiv.Perm (Fin (n - k)) => τ.cycleType = m)).card := by
    rw [hM, Finset.card_eq_sum_card_image Equiv.Perm.cycleType S']
    apply Finset.sum_congr rfl
    intro m hm
    have hm' : m ∈ M := by rw [hM]; exact hm
    congr 1
    ext τ
    simp only [hS', Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨(wp_der_iff τ).mpr ?_, h⟩
      rw [h, Fintype.card_fin]
      exact (hMprop m hm').1
  have hmaps : ∀ σ ∈ S, σ.cycleType.erase k ∈ M := by
    intro σ hσ
    have hσ' := (Finset.mem_filter.mp hσ).2
    have hsum : (σ.cycleType.erase k).sum = n - k := by
      have h := Multiset.sum_erase hσ'.2
      rw [(wp_der_iff σ).mp hσ'.1, Fintype.card_fin] at h
      omega
    obtain ⟨τ, hτ⟩ := (Equiv.Perm.exists_with_cycleType_iff (Fin (n - k))).mpr
      ⟨by rw [hsum, Fintype.card_fin],
        fun a ha => Equiv.Perm.two_le_of_mem_cycleType (Multiset.mem_of_mem_erase ha)⟩
    rw [hM]
    refine Finset.mem_image.mpr ⟨τ, ?_, hτ⟩
    rw [hS', Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (wp_der_iff τ).mpr ?_⟩
    rw [hτ, hsum, Fintype.card_fin]
  have hScard : S.card = ∑ m ∈ M,
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = k ::ₘ m)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin n) => σ.cycleType.erase k)
      (t := M) (fun σ hσ => hmaps σ hσ)]
    apply Finset.sum_congr rfl
    intro m hm
    congr 1
    ext σ
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, hkσ⟩, he⟩
      rw [← he, Multiset.cons_erase hkσ]
    · intro h
      refine ⟨⟨(wp_der_iff σ).mpr ?_, ?_⟩, ?_⟩
      · rw [h, Multiset.sum_cons, (hMprop m hm).1, Fintype.card_fin]
        omega
      · rw [h]
        exact Multiset.mem_cons_self k m
      · rw [h, Multiset.erase_cons_head]
  rw [hScard, hS'card, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  obtain ⟨hsum, h2⟩ := hMprop m hm
  have hkm : k ∉ m := by
    intro hk
    have := Multiset.le_sum_of_mem hk
    omega
  exact wp_fiber_count n k m hkn hsum h2 hkm hk2

theorem wishpool_solution : wishpool_target_prop := by
  intro n k hk2 hkn hn
  have hD : ∀ j, derangementCount j =
      (Finset.univ.filter (fun τ : Equiv.Perm (Fin j) => ∀ x, τ x ≠ x)).card := by
    intro j
    unfold derangementCount
    exact wp_natCard _
  have hT : A378495T n k = (Finset.univ.filter
      (fun σ : Equiv.Perm (Fin n) => (∀ x, σ x ≠ x) ∧ k ∉ σ.cycleType)).card := by
    unfold A378495T
    exact wp_natCard _
  have hsplit : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ x, σ x ≠ x)).card
      = (Finset.univ.filter
          (fun σ : Equiv.Perm (Fin n) => (∀ x, σ x ≠ x) ∧ k ∈ σ.cycleType)).card
        + (Finset.univ.filter
          (fun σ : Equiv.Perm (Fin n) => (∀ x, σ x ≠ x) ∧ k ∉ σ.cycleType)).card := by
    rw [← Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ x, σ x ≠ x))
      (fun σ => k ∈ σ.cycleType), Finset.filter_filter, Finset.filter_filter]
  have hmain := wp_main n k hk2 hkn hn
  have hf : n.factorial = n.choose k * k.factorial * (n - k).factorial :=
    (Nat.choose_mul_factorial_mul_factorial hkn).symm
  have hk' : k.factorial = k * (k - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
  set D := (Finset.univ.filter
    (fun σ : Equiv.Perm (Fin n) => (∀ x, σ x ≠ x) ∧ k ∈ σ.cycleType)).card with hDdef
  have hnat : D = n.choose k * (k - 1).factorial * derangementCount (n - k) := by
    have hpos : 0 < k * (n - k).factorial := Nat.mul_pos (by omega) (Nat.factorial_pos _)
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [hmain, hD (n - k), hf, hk']
    ring
  have hdiff : (derangementCount n : ℚ) - A378495T n k = D := by
    rw [hD n, hT, hsplit]
    push_cast
    ring
  have hcoef : n.choose k * (k - 1).factorial * (k * (n - k).factorial) = n.factorial := by
    rw [hf, hk']
    ring
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hf0 : ((n - k).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hq : (n.choose k : ℚ) * ((k - 1).factorial : ℚ)
      = (n.factorial : ℚ) / ((k : ℚ) * ((n - k).factorial : ℚ)) := by
    rw [eq_div_iff (mul_ne_zero hk0 hf0)]
    exact_mod_cast hcoef
  refine ⟨?_, ?_⟩
  · rw [hdiff, hnat]
    push_cast
    ring
  · rw [hdiff, hnat, ← hq]
    push_cast
    ring
