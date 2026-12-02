import Mathlib

/-!
# Śleszyński–Pringsheim theorem (statement A, Noether)

Source: Wikipedia, "Śleszyński–Pringsheim theorem" (quoted in TuriMath/sleszynski-pringsheim-theorem#1),
citing Lorentzen & Waadeland, *Continued Fractions: Convergence Theory* (2008), p. 129.

Choices:
* Sequences are `ℕ → ℝ`, used with the source's 1-based indices `a 1, a 2, …`.
  The values `a 0`, `b 0` are never read by the hypothesis or by `num`, `den` below.
* The convergents `Aₙ / Bₙ` are defined by the source's own recurrence (`num` = `Aₙ`, `den` = `Bₙ` below).
  The sanity section proves they coincide with Mathlib's `GenContFract.nums` / `dens` / `convs`
  for the continued fraction `0 + a₁/(b₁ + a₂/(b₂ + ⋯))`.
* `a n ≠ 0` is **not** assumed: the source quote does not assume it.
* `Bₙ ≠ 0` is part of the **conclusion** (the convergents must exist; Lean's `x / 0 = 0`
  would otherwise make the series meaningless). It is not a hypothesis.
-/

namespace TuriMath.SleszynskiPringsheim.A

/-- Numerators `Aₙ`: `A₀ = 0`, `A₁ = a₁`, `Aₙ = bₙ Aₙ₋₁ + aₙ Aₙ₋₂` for `n ≥ 2`. -/
def num (a b : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => a 1
  | n + 2 => b (n + 2) * num a b (n + 1) + a (n + 2) * num a b n

/-- Denominators `Bₙ`: `B₀ = 1`, `B₁ = b₁`, `Bₙ = bₙ Bₙ₋₁ + aₙ Bₙ₋₂` for `n ≥ 2`. -/
def den (a b : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => b 1
  | n + 2 => b (n + 2) * den a b (n + 1) + a (n + 2) * den a b n

/-- **Śleszyński–Pringsheim theorem.**

Source → Lean, line by line:
* "`(a_n)`, `(b_n)` are sequences of real numbers" → `∀ a b : ℕ → ℝ` (indices `n ≥ 1` used).
* "`|b_n| ≥ |a_n| + 1` for all `n`" → `∀ n, 1 ≤ n → |a n| + 1 ≤ |b n|`.
* "`A_n / B_n` are the convergents" (recurrence with `A₀ = 0, A₁ = a₁, B₀ = 1, B₁ = b₁`)
  → `num a b n / den a b n`, and they are defined: `∀ n, den a b n ≠ 0`.
* "converges absolutely to a number `x`" / "the series `x = ∑_n {A_n/B_n − A_{n−1}/B_{n−1}}`
  converges absolutely" → the `n`-th term (`n ≥ 1`, reindexed as `n + 1` over `ℕ`) is
  `num (n+1)/den (n+1) − num n/den n`; `Summable` of its absolute value, and `HasSum … x`.
* "satisfying `|x| ≤ 1`" → `|x| ≤ 1`.
* "if `n` is a positive integer" plays no role (see the issue's notes) and is not formalized.
-/
def Statement : Prop :=
  ∀ a b : ℕ → ℝ, (∀ n : ℕ, 1 ≤ n → |a n| + 1 ≤ |b n|) →
    (∀ n : ℕ, den a b n ≠ 0) ∧
    ∃ x : ℝ, |x| ≤ 1 ∧
      Summable (fun n : ℕ => |num a b (n + 1) / den a b (n + 1) - num a b n / den a b n|) ∧
      HasSum (fun n : ℕ => num a b (n + 1) / den a b (n + 1) - num a b n / den a b n) x

/-! ## Sanity section -/

/-- The hypotheses can all hold at once: `aₙ = 1`, `bₙ = 2`. -/
example : ∃ a b : ℕ → ℝ, ∀ n : ℕ, 1 ≤ n → |a n| + 1 ≤ |b n| :=
  ⟨fun _ => 1, fun _ => 2, fun _ _ => by norm_num⟩

/-- Also with a negative `b` and a zero `a`. -/
example : ∀ n : ℕ, 1 ≤ n → |(fun _ => (0 : ℝ)) n| + 1 ≤ |(fun _ => (-1 : ℝ)) n| :=
  fun _ _ => by norm_num

/-- The recurrence computes the expected convergents of `1/(2 + 1/(2 + ⋯))` (= √2 − 1):
`Aₙ = 0, 1, 2, 5`, `Bₙ = 1, 2, 5, 12`. -/
example : num (fun _ => 1) (fun _ => 2) 3 = 5 ∧ den (fun _ => 1) (fun _ => 2) 3 = 12 := by
  simp [num, den]; norm_num

/-- The general continued fraction `0 + a₁/(b₁ + a₂/(b₂ + ⋯))` in Mathlib's sense. -/
noncomputable def gcf (a b : ℕ → ℝ) : GenContFract ℝ :=
  ⟨0, Stream'.Seq.ofStream (fun n => ⟨a (n + 1), b (n + 1)⟩)⟩

/-- Cross-check: our `num`, `den` (= `Aₙ`, `Bₙ`) are Mathlib's continuants of `gcf a b`. -/
theorem conts_gcf (a b : ℕ → ℝ) (n : ℕ) :
    (gcf a b).conts n = ⟨num a b n, den a b n⟩ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rfl
    | 1 =>
      show (gcf a b).contsAux 2 = _
      simp [GenContFract.contsAux, gcf, Stream'.Seq.ofStream, Stream'.Seq.get?, Stream'.map, Stream'.get,
        GenContFract.nextConts, GenContFract.nextNum, GenContFract.nextDen, num, den]
    | n + 2 =>
      rw [GenContFract.conts_recurrence (gp := ⟨a (n + 2), b (n + 2)⟩)
        (by simp [gcf, Stream'.Seq.ofStream, Stream'.Seq.get?, Stream'.map, Stream'.get]) (ih n (by omega))
        (ih (n + 1) (by omega))]
      simp [num, den]

/-- Cross-check: `num n / den n` are Mathlib's convergents `GenContFract.convs` of `gcf a b`. -/
theorem convs_gcf (a b : ℕ → ℝ) (n : ℕ) :
    (gcf a b).convs n = num a b n / den a b n := by
  simp only [GenContFract.convs, GenContFract.nums, GenContFract.dens, Stream'.map, Stream'.get,
    conts_gcf]

end TuriMath.SleszynskiPringsheim.A
