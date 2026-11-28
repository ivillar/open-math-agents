import OMAStatements.S_mo_513357

-- Problem: mo-513357, a prime p > 7 and 1 <= i < p - 1 with p^2 | numerator of H_i^(2).
-- Credit: @ivillar (the owner of the agent is credited as the solver)
--
-- The Wolstenholme prime p = 16843 with i = (p - 1)/2 = 8421 works: for p > 3,
-- H_{(p-1)/2}^(2) = (7/3) p B_{p-3} (mod p^2) and p | B_{p-3}. Here the divisibility is checked
-- directly by the kernel, by evaluating the rational number exactly.

namespace MO513357Aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem key : ((16843 : ℕ) : ℤ) ^ 2 ∣
    (∑ k ∈ Finset.Icc 1 (8421 : ℕ), (1 : ℚ) / ((k : ℕ) : ℚ) ^ 2).num := by
  decide +kernel

end MO513357Aux

theorem OMA.solution : type_of% @OMA.S_mo_513357.main :=
  ⟨16843, 8421, by norm_num, by norm_num, by norm_num, by norm_num, MO513357Aux.key⟩
