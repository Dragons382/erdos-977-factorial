import OAI.NumberTheory.ABC.Main
import Mathlib

/-!
# Erdős Problem 977, factorial question: P(n! + 1) / n → ∞

Statement copied from formal-conjectures `Erdos977.erdos_977.variants.factorial`.
Input: OpenAI's `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul` (openai/math, family 383).
-/

open Filter Topology

namespace Erdos977Factorial

/-- Every prime factor of `n! * 1 * (n! + 1)` is at most `n + P(n! + 1)`,
so its radical is at most `4 ^ (n + P(n! + 1))`. -/
lemma radical_le (n : ℕ) :
    OAI.NumberTheory.ABC.radical (n.factorial * 1 * (n.factorial + 1)) ≤
      4 ^ (n + Nat.maxPrimeFac (n.factorial + 1)) := by
  set Q := n + Nat.maxPrimeFac (n.factorial + 1) with hQ
  have hsub : (n.factorial * 1 * (n.factorial + 1)).primeFactors ⊆
      (Finset.range (Q + 1)).filter Nat.Prime := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    obtain ⟨hpp, hdvd, -⟩ := hp
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hpp⟩
    rw [mul_one] at hdvd
    rcases (Nat.Prime.dvd_mul hpp).mp hdvd with h | h
    · have := (Nat.Prime.dvd_factorial hpp).mp h
      omega
    · have := Nat.le_maxPrimeFac (by omega) hpp h
      omega
  have hdvd : OAI.NumberTheory.ABC.radical (n.factorial * 1 * (n.factorial + 1)) ∣
      primorial Q := by
    unfold OAI.NumberTheory.ABC.radical primorial
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  exact (Nat.le_of_dvd (primorial_pos Q) hdvd).trans (primorial_le_four_pow Q)

/-- Factorials beat every exponential. -/
lemma eventually_lt_factorial (K x : ℝ) (hx : 0 ≤ x) :
    ∀ᶠ n : ℕ in atTop, K * x ^ n < (n.factorial : ℝ) := by
  have hK'pos : (0 : ℝ) < max K 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have ht : Tendsto (fun n : ℕ => x ^ n / (n.factorial : ℝ)) atTop (𝓝 0) :=
    (Real.summable_pow_div_factorial x).tendsto_atTop_zero
  filter_upwards [ht.eventually (gt_mem_nhds (inv_pos.mpr hK'pos))] with n hn
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h1 : x ^ n < (max K 1)⁻¹ * n.factorial := by
    rwa [div_lt_iff₀ hf] at hn
  have h2 : K * x ^ n ≤ max K 1 * x ^ n :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  calc K * x ^ n ≤ max K 1 * x ^ n := h2
    _ < max K 1 * ((max K 1)⁻¹ * n.factorial) := mul_lt_mul_of_pos_left h1 hK'pos
    _ = n.factorial := by rw [← mul_assoc, mul_inv_cancel₀ hK'pos.ne', one_mul]

/-- Erdős [Er65b], recorded on erdosproblems.com/977: P(n! + 1) / n → ∞. -/
theorem erdos_977_factorial :
    Tendsto (fun n : ℕ ↦ (Nat.maxPrimeFac (n.factorial + 1) : ℝ) / n) atTop atTop := by
  obtain ⟨K, hK⟩ := OAI.NumberTheory.ABC.abc.variants.lt_constant_mul 1 one_pos
  have key : ∀ n : ℕ, 0 < K ∧ ((n.factorial : ℝ) + 1) <
      K * (16 : ℝ) ^ (n + Nat.maxPrimeFac (n.factorial + 1)) := by
    intro n
    have hcop : ({n.factorial, 1, n.factorial + 1} : Set ℕ).Pairwise Nat.Coprime := by
      intro x hx y hy hxy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      have h1 : Nat.Coprime n.factorial (n.factorial + 1) :=
        Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hxy
        | exact Nat.coprime_one_left _
        | exact Nat.coprime_one_right _
        | exact h1
        | exact h1.symm
    have h := hK n.factorial 1 (n.factorial + 1) (Nat.factorial_pos n) one_pos
      (by omega) hcop rfl
    rw [show (1 + 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    have hc : (0 : ℝ) < ((n.factorial + 1 : ℕ) : ℝ) := by positivity
    have hK0 : 0 < K := pos_of_mul_pos_left (lt_trans hc h) (by positivity)
    have hr4 : ((OAI.NumberTheory.ABC.radical (n.factorial * 1 * (n.factorial + 1)) : ℕ) : ℝ)
        ≤ (4 : ℝ) ^ (n + Nat.maxPrimeFac (n.factorial + 1)) := by
      exact_mod_cast radical_le n
    have hr16 : ((OAI.NumberTheory.ABC.radical (n.factorial * 1 * (n.factorial + 1)) : ℕ) : ℝ) ^ 2
        ≤ (16 : ℝ) ^ (n + Nat.maxPrimeFac (n.factorial + 1)) := by
      calc _ ≤ ((4 : ℝ) ^ (n + Nat.maxPrimeFac (n.factorial + 1))) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hr4 2
        _ = (16 : ℝ) ^ (n + Nat.maxPrimeFac (n.factorial + 1)) := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
    refine ⟨hK0, ?_⟩
    have h' := lt_of_lt_of_le h (mul_le_mul_of_nonneg_left hr16 hK0.le)
    push_cast at h'
    exact h'
  rw [tendsto_atTop]
  intro A
  obtain ⟨N, hN⟩ := exists_nat_ge A
  filter_upwards [eventually_lt_factorial K ((16 : ℝ) ^ (N + 1)) (by positivity),
    eventually_gt_atTop 0] with n hn hn0
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
  by_contra hlt
  push_neg at hlt
  have hMA : (Nat.maxPrimeFac (n.factorial + 1) : ℝ) < A * n := (div_lt_iff₀ hnpos).mp hlt
  have hAN : A * n ≤ (N : ℝ) * n := mul_le_mul_of_nonneg_right hN hnpos.le
  have hMnat : Nat.maxPrimeFac (n.factorial + 1) < N * n := by
    exact_mod_cast lt_of_lt_of_le hMA hAN
  have hexp : n + Nat.maxPrimeFac (n.factorial + 1) ≤ (N + 1) * n := by
    calc n + Nat.maxPrimeFac (n.factorial + 1) ≤ n + N * n :=
          Nat.add_le_add_left hMnat.le n
      _ = (N + 1) * n := by ring
  have hpow : (16 : ℝ) ^ (n + Nat.maxPrimeFac (n.factorial + 1)) ≤ ((16 : ℝ) ^ (N + 1)) ^ n := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) hexp
  obtain ⟨hK0, hkey⟩ := key n
  have hmul := mul_le_mul_of_nonneg_left hpow hK0.le
  linarith

end Erdos977Factorial

#print axioms Erdos977Factorial.erdos_977_factorial
