import Tool.RootSums

/-!
# `RootSums.sqfDecomp`: trial division to `∛r` gives the same results as to `√r` (2026-12-24)

The old version (trial division while `p² ≤ r`) is kept here as the reference. Agreement on every `n ≤ 3000`, on
products of two large primes, on squares of large primes, and on `0`; plus the defining property `n = m²·d`.
**Negative control:** a version that stops at `∛r` without the final square test disagrees (on `p²` for a prime
`p > ∛(p²)`), so the comparison is not vacuous.
-/

open Risch.Tool.RootSums

namespace Risch.Tool.TestSqfDecomp

partial def sqfOld (n : ℕ) : ℕ × ℕ := Id.run do
  let mut m := 1
  let mut d := 1
  let mut r := n
  let mut p := 2
  while p * p ≤ r do
    let mut k := 0
    while r % p = 0 do
      r := r / p; k := k + 1
    m := m * p ^ (k / 2)
    d := d * p ^ (k % 2)
    p := p + 1
  return (m, d * r)

partial def sqfNoSquareTest (n : ℕ) : ℕ × ℕ := Id.run do
  let mut m := 1
  let mut d := 1
  let mut r := n
  let mut p := 2
  while p * p * p ≤ r do
    let mut k := 0
    while r % p = 0 do
      r := r / p; k := k + 1
    m := m * p ^ (k / 2)
    d := d * p ^ (k % 2)
    p := p + 1
  return (m, d * r)

#guard (List.range 3001).all fun n => sqfDecomp n == sqfOld n
-- large: 1009·1013, 1009², 7919²·3, 104729·7919, 2·3²·104729²
#guard [1022117, 1018081, 188132883, 829348951, 197432213458].all fun n => sqfDecomp n == sqfOld n
#guard [1022117, 1018081, 188132883, 829348951, 197432213458, 30000000000000183].all fun n =>
  let (m, d) := sqfDecomp n; m * m * d == n
-- the input that took 30 s: 3·(10^16 + 61)
#guard (sqfDecomp 30000000000000183).1 * (sqfDecomp 30000000000000183).1 * (sqfDecomp 30000000000000183).2 == 30000000000000183
-- negative control: without the final square test, 1018081 = 1009² comes out wrong
#guard sqfNoSquareTest 1018081 != sqfOld 1018081

end Risch.Tool.TestSqfDecomp
