import OMAStatements.S_mse_2270159
import Mathlib

-- Problem: mse-2270159, the remainder-sum identities twisted by μ and by λ.
-- Credit: @ivillar
--
-- For 1 ≤ k ≤ n: if k ∤ n then (n - 1) mod k = (n mod k) - 1, and if k ∣ n then
-- (n - 1) mod k = k - 1. Summing w(k) times these, both identities reduce to
-- X(n) = ∑_{d ∣ n} d w(d), with w = μ, X = φ⁻¹ (φ⁻¹ = (n ↦ n μ(n)) * ζ, since
-- ζ * φ = id and id * (n ↦ n μ(n)) = 1) and with w = λ, X = A061020.

namespace MSE2270159

open ArithmeticFunction OMA.S_mse_2270159

lemma mod_pred_dvd (n k : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (h : k ∣ n) : (n - 1) % k = k - 1 := by
  obtain ⟨q, rfl⟩ := h
  cases q with
  | zero => simp at hn
  | succ q =>
    have e : k * (q + 1) - 1 = (k - 1) + k * q := by
      have : k * (q + 1) = k * q + k := by ring
      rw [this]
      omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

lemma mod_pred_ndvd (n k : ℕ) (hk : 1 ≤ k) (h : ¬ k ∣ n) :
    (n - 1) % k = n % k - 1 ∧ 1 ≤ n % k := by
  have h1 : n % k ≠ 0 := fun h0 => h (Nat.dvd_of_mod_eq_zero h0)
  have h2 := Nat.div_add_mod n k
  have h3 := Nat.mod_lt n (by omega : k > 0)
  have e : n - 1 = (n % k - 1) + k * (n / k) := by omega
  refine ⟨?_, by omega⟩
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

lemma gen (w : ℕ → ℤ) (n : ℕ) (hn : 1 ≤ n) :
    (∑ d ∈ n.divisors, (d : ℤ) * w d) +
        ∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ k ∣ n), w k * ((n % k : ℕ) : ℤ) =
      ∑ k ∈ Finset.Icc 1 n, w k + ∑ k ∈ Finset.Icc 1 n, w k * (((n - 1) % k : ℕ) : ℤ) := by
  have hdiv : n.divisors = (Finset.Icc 1 n).filter (fun k => k ∣ n) := by
    ext k
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨h, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), Nat.le_of_dvd (by omega) h⟩, h⟩
    · rintro ⟨_, h⟩
      exact ⟨h, by omega⟩
  rw [hdiv, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_Icc] at hk
  by_cases h : k ∣ n
  · rw [if_pos h, if_neg (not_not.mpr h), mod_pred_dvd n k hk.1 hn h]
    push_cast [Nat.cast_sub hk.1]
    ring
  · obtain ⟨e, h1⟩ := mod_pred_ndvd n k hk.1 h
    rw [if_neg h, if_pos h, e]
    push_cast [Nat.cast_sub h1]
    ring

/-- `n ↦ n μ(n)`. -/
def P : ArithmeticFunction ℤ := ⟨fun n => (n : ℤ) * moebius n, by simp⟩

/-- `n ↦ n`, integer valued. -/
def idZ : ArithmeticFunction ℤ := ⟨fun n => (n : ℤ), by simp⟩

lemma zeta_mul_phi : ((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) * phiZ = idZ := by
  ext n
  rw [coe_zeta_mul_apply]
  show ∑ i ∈ n.divisors, ((Nat.totient i : ℕ) : ℤ) = (n : ℤ)
  rw [← Nat.cast_sum, Nat.sum_totient]

lemma sum_moebius_divisors (n : ℕ) :
    ∑ i ∈ n.divisors, moebius i = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply, one_apply] at h
  exact h

lemma id_mul_P : idZ * P = 1 := by
  ext n
  rw [mul_apply, one_apply]
  have hterm : ∀ x ∈ n.divisorsAntidiagonal, idZ x.1 * P x.2 = (n : ℤ) * moebius x.2 := by
    intro x hx
    rw [Nat.mem_divisorsAntidiagonal] at hx
    show (x.1 : ℤ) * ((x.2 : ℤ) * moebius x.2) = n * moebius x.2
    rw [← hx.1]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    Nat.sum_divisorsAntidiagonal' (fun _ b => moebius b), sum_moebius_divisors]
  split_ifs with h
  · simp [h]
  · simp

lemma phi_inv (g : ArithmeticFunction ℤ) (hg : phiZ * g = 1) (n : ℕ) :
    g n = ∑ d ∈ n.divisors, (d : ℤ) * moebius d := by
  have h1 : phiZ * (P * ((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ)) = 1 := by
    calc phiZ * (P * ((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ))
        = (((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) * phiZ) * P := by ring
      _ = idZ * P := by rw [zeta_mul_phi]
      _ = 1 := id_mul_P
  have h2 : g = P * ((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) := by
    calc g = (P * ((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) * phiZ) * g := by
          rw [mul_comm (P * _) phiZ, h1, one_mul]
      _ = (P * ((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ)) * (phiZ * g) := by ring
      _ = P * ((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) := by rw [hg, mul_one]
  rw [h2, coe_mul_zeta_apply]
  rfl

end MSE2270159

open ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_mse_2270159.main := by
  intro g hg n hn
  refine ⟨?_, ?_⟩
  · rw [MSE2270159.phi_inv g hg n, MSE2270159.gen _ n hn]
    rfl
  · have ha : OMA.S_mse_2270159.a061020 n = ∑ d ∈ n.divisors, (d : ℤ) * liouville d := by
      unfold OMA.S_mse_2270159.a061020
      apply Finset.sum_congr rfl
      intro d hd
      rw [liouville_apply (Nat.pos_of_mem_divisors hd).ne']
      ring
    rw [ha, MSE2270159.gen _ n hn]
    rfl
