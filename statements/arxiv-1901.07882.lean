import Mathlib

/-!
# Goldbach-like sums of arithmetic progressions starting with two primes

Source: https://arxiv.org/abs/1901.07882 (Romeo Meštrović, Goldbach's like conjectures arising
from arithmetic progressions whose first two terms are primes, 2019)
Credit: @ivillar

Status: false as stated (counterexample `a = 6`: every sum of the first `2n` terms of `A(p, q)` is
at least `p + q ≥ 3 + 5 = 8`; moreover every such sum is even, so every odd `a` is also a
counterexample), kept as the target of a disproof.

Row text: For two odd primes `p` and `q` such that `p < q`, let `A(p,q) := (a_k)_{k=1}^∞` be the
arithmetic progression whose `k`th term is given by `a_k = (k-1)(q-p)+p` (i.e., with `a_1 = p`
and `a_2 = q`). Here we conjecture that for every positive integer `a > 1` there exist a positive
integer `n` and two odd primes `p` and `q` such that `a` can be expressed as a sum of the first
`2n` terms of the arithmetic progression `A(p,q)`. Notice that in the case of even `a`, this
conjecture immediately follows from Goldbach's conjecture.

`main` is the conjecture exactly as stated in the abstract, for every integer `a > 1`.

Remarks on the reading.
* The sum of the first `2n` terms is `2np + n(2n - 1)(q - p)`, which is even because `q - p` is
  even, so the statement fails for every odd `a`. The abstract also announces an analogous
  conjecture for odd `a`, which suggests that the intended statement concerns even `a` only.
* Even for even `a` the statement fails at `a = 2, 4, 6`, since `p + q ≥ 3 + 5 = 8`; in
  particular `6 = 3 + 3` is not allowed because `p < q`. For even `a ≥ 8` the intended statement
  follows from the strong form of Goldbach's conjecture (every even number at least `8` is a sum of
  two distinct odd primes) and is not addressed here.

Conventions. The `k`th term `a_k`, `k ≥ 1`, is written as `(k - 1)(q - p) + p` with `k - 1`
ranging over `Finset.range (2 * n)`; `q - p` is natural-number subtraction, exact since `p < q`.
-/

namespace OMA.S_arxiv_1901_07882

/-- Meštrović's conjecture, as stated: every integer `a > 1` is the sum of the first `2n` terms
(`n ≥ 1`) of the arithmetic progression `p, q, 2q - p, ...` for some odd primes `p < q`. -/
theorem main : ∀ a : ℕ, 1 < a → ∃ n p q : ℕ, 0 < n ∧ p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧
    p < q ∧ a = ∑ k ∈ Finset.range (2 * n), (k * (q - p) + p) := by
  sorry

end OMA.S_arxiv_1901_07882
