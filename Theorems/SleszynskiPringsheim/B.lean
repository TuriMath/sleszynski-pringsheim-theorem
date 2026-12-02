import Mathlib

/-!
# Śleszyński–Pringsheim theorem, statement B (Gauss)

Elementary phrasing: the numerators `A n` and denominators `B n` of the convergents are written
out by the three-term recurrence quoted in the issue, with plain functions `ℕ → ℝ`, no
`GenContFract`. Sequences are indexed from 1 as in the source; the values `a 0`, `b 0` are never
used.

Mapping of the source quote to the Lean, one line each:
* "$(a_n)$, $(b_n)$ are sequences of real numbers"            → `a b : ℕ → ℝ` (terms `a 1, a 2, …`)
* "$|b_n| \geq |a_n| + 1$ for all $n$"                         → `∀ n, 1 ≤ n → |a n| + 1 ≤ |b n|`
* "$A_0 = 0$, $A_1 = a_1$, $A_n := b_n A_{n-1} + a_n A_{n-2}$" → `numer a b`
* "$B_0 = 1$, $B_1 = b_1$, $B_n := b_n B_{n-1} + a_n B_{n-2}$" → `denom a b`
* "$A_n / B_n$ are the convergents"                           → `numer a b n / denom a b n`;
  the convergents only make sense if every `B n ≠ 0`, which the quote does not assume, so the
  statement concludes it: `∀ n, denom a b n ≠ 0`
* "the series $\sum_n \{A_n/B_n - A_{n-1}/B_{n-1}\}$"           → term `diff a b n`
  `= A_{n+1}/B_{n+1} - A_n/B_n`, i.e. the source's term for index `n + 1`, `n = 0, 1, 2, …`
  (so the source's index runs over `1, 2, 3, …`)
* "converges absolutely"                                       → `Summable (fun n => |diff a b n|)`
* "to a number $x$" / "$x = \sum_n …$"                        → `HasSum (diff a b) x`
* "satisfying $|x| \leq 1$"                                    → `|x| ≤ 1`
* "if $n$ is a positive integer" plays no role (see the issue's notes); it is dropped.

Since `A 0 / B 0 = 0`, the partial sums telescope to `A n / B n`, so `HasSum (diff a b) x` says the
convergents tend to `x`; that limit is a consequence, not stated separately.
-/

namespace TuriMath.SleszynskiPringsheim.B

/-- Numerators: `A 0 = 0`, `A 1 = a 1`, `A n = b n * A (n-1) + a n * A (n-2)` for `n ≥ 2`. -/
def numer (a b : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => a 1
  | n + 2 => b (n + 2) * numer a b (n + 1) + a (n + 2) * numer a b n

/-- Denominators: `B 0 = 1`, `B 1 = b 1`, `B n = b n * B (n-1) + a n * B (n-2)` for `n ≥ 2`. -/
def denom (a b : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => b 1
  | n + 2 => b (n + 2) * denom a b (n + 1) + a (n + 2) * denom a b n

/-- The `n`-th term of the series, `A (n+1) / B (n+1) - A n / B n`. -/
noncomputable def diff (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  numer a b (n + 1) / denom a b (n + 1) - numer a b n / denom a b n

/-- **Śleszyński–Pringsheim.** If `|b n| ≥ |a n| + 1` for all `n ≥ 1`, then every denominator
`B n` is nonzero, and the series of differences of consecutive convergents converges absolutely
to some `x` with `|x| ≤ 1`. -/
def Statement : Prop :=
  ∀ a b : ℕ → ℝ, (∀ n, 1 ≤ n → |a n| + 1 ≤ |b n|) →
    (∀ n, denom a b n ≠ 0) ∧
    ∃ x : ℝ, |x| ≤ 1 ∧ Summable (fun n => |diff a b n|) ∧ HasSum (diff a b) x

/-! ## Sanity section: the hypotheses can all hold at once -/

/-- `a n = 1, b n = 2` satisfies the hypothesis (the fraction `1/(2+1/(2+…)) = √2 - 1`). -/
example : ∀ n, 1 ≤ n → |(fun _ : ℕ => (1 : ℝ)) n| + 1 ≤ |(fun _ : ℕ => (2 : ℝ)) n| := by
  intro n _; norm_num

/-- `a n = -1, b n = 2` satisfies it with equality: the boundary case. -/
example : ∀ n, 1 ≤ n → |(fun _ : ℕ => (-1 : ℝ)) n| + 1 ≤ |(fun _ : ℕ => (2 : ℝ)) n| := by
  intro n _; norm_num

/-- Signs are free: `a n = 3, b n = -5` satisfies it too. -/
example : ∀ n, 1 ≤ n → |(fun _ : ℕ => (3 : ℝ)) n| + 1 ≤ |(fun _ : ℕ => (-5 : ℝ)) n| := by
  intro n _; norm_num

/-! ## Concrete checks of the recurrence -/

/-- For `a = 1, b = 2`: `A = 0, 1, 2, 5`, `B = 1, 2, 5, 12`, so the convergents are
`1/2, 2/5, 5/12`, heading to `√2 - 1 ≈ 0.414`. -/
example : numer (fun _ => 1) (fun _ => 2) 3 = 5 ∧ denom (fun _ => 1) (fun _ => 2) 3 = 12 := by
  norm_num [numer, denom]

example : denom (fun _ => 1) (fun _ => 2) 2 = 5 ∧ numer (fun _ => 1) (fun _ => 2) 2 = 2 := by
  norm_num [numer, denom]

/-- For the boundary case `a = -1, b = 2`: `A 3 = -3`, `B 3 = 4`, convergent `-3/4`; in general
`A n / B n = -n/(n+1) → -1`, so `|x| ≤ 1` is sharp. -/
example : numer (fun _ => -1) (fun _ => 2) 3 = -3 ∧ denom (fun _ => -1) (fun _ => 2) 3 = 4 := by
  norm_num [numer, denom]

/-- The first series term for `a = 1, b = 2` is `A 1/B 1 - A 0/B 0 = 1/2 - 0`. -/
example : diff (fun _ => 1) (fun _ => 2) 0 = 1 / 2 := by
  norm_num [diff, numer, denom]

/-- Second term: `2/5 - 1/2 = -1/10`. -/
example : diff (fun _ => 1) (fun _ => 2) 1 = -1 / 10 := by
  norm_num [diff, numer, denom]

end TuriMath.SleszynskiPringsheim.B
