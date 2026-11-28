import Mathlib

/-!
# A254835: Total number of nonagons in a variant of a nonagon expansion ("side-to-side", two consecutive sides) after n iterations.

Source: https://oeis.org/A254835
Credit: @ivillar

Status: false as stated (counterexample n = 23: the right side of the recurrence is 189, but
a(23) = 187), kept as the target of a disproof.

Conjectures from Colin Barker, Feb 08 2015, in the formula section of A254835:
a(n) = 2*a(n-1)-2*a(n-2)+2*a(n-3)-a(n-4) for n>21.
G.f.: -x*(2*x^33 -4*x^32 +4*x^31 -6*x^30 +4*x^29 +2*x^26 -4*x^25 +4*x^24 -4*x^23 +2*x^22 -2*x^20
-4*x^19 +8*x^18 -2*x^17 +8*x^16 +2*x^15 -2*x^14 -2*x^13 -2*x^12 -2*x^11 -2*x^10 -2*x^9 -2*x^8
-2*x^7 -2*x^6 -2*x^5 -2*x^4 -x^3 -3*x^2 -2) / ((x -1)^2*(x^2 +1)).

The sequence is due to Kival Ngaokrajang (Feb 08 2015); offset 1, data 2, 4, 7, 11, 16, 22, 29,
37, 46, 56, 67, 79, 92, 106, 121, 133, 136, 144, 153, 161, 170, 180, 187, 197, ...

Formalization notes:
* The nonagons are counted on the illustrations of the entry; the terms were produced by the
  PARI program of the entry (by the author of the sequence), and `a` follows that program: it
  prints a(1..31) = 2, 4, ..., 248, 259 and then adds, for n = 32, 33, ..., the increment 10, 9,
  8, 9 according as n ≡ 0, 1, 2, 3 (mod 4). This reproduces all 58 terms of the data
  (n = 1..58). `a 0 = 0` is a placeholder for the term the entry does not have; it is the
  coefficient of x^0 of Sum_{n>=1} a(n) x^n.
* The two conjectures are stated as one conjunction: the recurrence in `ℤ` for every n > 21, as
  in the entry, and the g.f. as an identity of formal power series over `ℤ` with the
  denominator cleared. The g.f. agrees with the data; the recurrence fails on the data at
  n = 23 (2*180 - 2*170 + 2*161 - 153 = 189, while a(23) = 187), and also at n = 24..27 and
  n = 30..34; it holds for every listed n ≥ 35, as the numerator of the g.f. (degree 34) implies.
-/

namespace OMA.S_oeis_a254835

open PowerSeries

/-- The terms a(1..31) printed by the program. -/
def initTerms : List ℕ :=
  [2, 4, 7, 11, 16, 22, 29, 37, 46, 56, 67, 79, 92, 106, 121, 133, 136, 144, 153, 161, 170, 180,
    187, 197, 206, 216, 225, 233, 242, 248, 259]

/-- The increment of the program at step n ≥ 32. -/
def d (n : ℕ) : ℕ :=
  if n % 4 = 0 then 10 else if n % 4 = 1 then 9 else if n % 4 = 2 then 8 else 9

/-- A254835(n), as computed by the program of the entry (`a 0 = 0` is a placeholder). -/
def a : ℕ → ℕ
  | 0 => 0
  | n + 1 => if n + 1 ≤ 31 then initTerms.getD n 0 else a n + d (n + 1)

/-- Barker's conjectures: the recurrence for n > 21 and the g.f. -/
theorem main :
    (∀ n : ℕ, 21 < n →
      (a n : ℤ) = 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4)) ∧
    mk (fun n => (a n : ℤ)) * ((X - 1) ^ 2 * (X ^ 2 + 1)) =
      -X * (2 * X ^ 33 - 4 * X ^ 32 + 4 * X ^ 31 - 6 * X ^ 30 + 4 * X ^ 29 + 2 * X ^ 26
        - 4 * X ^ 25 + 4 * X ^ 24 - 4 * X ^ 23 + 2 * X ^ 22 - 2 * X ^ 20 - 4 * X ^ 19
        + 8 * X ^ 18 - 2 * X ^ 17 + 8 * X ^ 16 + 2 * X ^ 15 - 2 * X ^ 14 - 2 * X ^ 13
        - 2 * X ^ 12 - 2 * X ^ 11 - 2 * X ^ 10 - 2 * X ^ 9 - 2 * X ^ 8 - 2 * X ^ 7
        - 2 * X ^ 6 - 2 * X ^ 5 - 2 * X ^ 4 - X ^ 3 - 3 * X ^ 2 - 2) := by
  sorry

end OMA.S_oeis_a254835
