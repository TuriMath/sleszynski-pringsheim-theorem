import Theorems.SleszynskiPringsheim.A

/-!
# Śleszyński–Pringsheim: the proof (Euler)

Write `q n = |a₁⋯a_{n+1}|` and `e n = |B_{n+1}| - |B_n|`. Then
* `e n ≥ q n ≥ 0` (induction, using `|bₙ| ≥ |aₙ| + 1`), so `|Bₙ| ≥ 1`;
* the determinant `A_{n+1}B_n - A_nB_{n+1}` has absolute value `q n`;
* hence `|A_{n+1}/B_{n+1} - A_n/B_n| = q n/(|B_{n+1}||B_n|) ≤ 1/|B_n| - 1/|B_{n+1}|`, which telescopes
  to a partial sum bound `≤ 1`.
-/

namespace TuriMath.SleszynskiPringsheim.A

section
variable {a b : ℕ → ℝ}

private def q (a : ℕ → ℝ) (n : ℕ) : ℝ := ∏ k ∈ Finset.range (n + 1), |a (k + 1)|

private lemma q_nonneg (a : ℕ → ℝ) (n : ℕ) : 0 ≤ q a n :=
  Finset.prod_nonneg fun _ _ => abs_nonneg _

private lemma q_succ (a : ℕ → ℝ) (n : ℕ) : q a (n + 1) = q a n * |a (n + 2)| := by
  simp [q, Finset.prod_range_succ]

private lemma key (h : ∀ n : ℕ, 1 ≤ n → |a n| + 1 ≤ |b n|) (n : ℕ) :
    q a n ≤ |den a b (n + 1)| - |den a b n| := by
  induction n with
  | zero =>
    have := h 1 le_rfl
    simp [q, den]
    linarith
  | succ n ih =>
    have hb := h (n + 2) (by omega)
    have h1 : |den a b (n + 2)| ≥ |b (n + 2)| * |den a b (n + 1)| - |a (n + 2)| * |den a b n| := by
      have : den a b (n + 2) = b (n + 2) * den a b (n + 1) + a (n + 2) * den a b n := rfl
      rw [this]
      have h2 := abs_sub_abs_le_abs_sub (b (n + 2) * den a b (n + 1)) (-(a (n + 2) * den a b n))
      rw [sub_neg_eq_add, abs_neg] at h2
      rw [abs_mul, abs_mul] at h2
      rw [ge_iff_le]
      exact h2
    have hnn : 0 ≤ |den a b (n + 1)| := abs_nonneg _
    have hq := q_succ a n
    have : |a (n + 2)| * q a n ≤ |a (n + 2)| * (|den a b (n + 1)| - |den a b n|) :=
      mul_le_mul_of_nonneg_left ih (abs_nonneg _)
    have : (|a (n + 2)| + 1) * |den a b (n + 1)| ≤ |b (n + 2)| * |den a b (n + 1)| :=
      mul_le_mul_of_nonneg_right hb hnn
    rw [hq]
    nlinarith

private lemma det_rec (a b : ℕ → ℝ) (n : ℕ) :
    num a b (n + 2) * den a b (n + 1) - num a b (n + 1) * den a b (n + 2)
      = -a (n + 2) * (num a b (n + 1) * den a b n - num a b n * den a b (n + 1)) := by
  simp only [num, den]; ring

private lemma det_abs (a b : ℕ → ℝ) (n : ℕ) :
    |num a b (n + 1) * den a b n - num a b n * den a b (n + 1)| = q a n := by
  induction n with
  | zero => simp [q, num, den]
  | succ n ih =>
    rw [det_rec, abs_mul, ih, q_succ, abs_neg, mul_comm]

end

theorem proof_main : Statement := by
  intro a b h
  have key' := key h
  have hge : ∀ n, 1 ≤ |den a b n| := by
    intro n
    induction n with
    | zero => simp [den]
    | succ n ih => linarith [key' n, q_nonneg a n]
  have hne : ∀ n, den a b n ≠ 0 := fun n h0 => by
    have := hge n; rw [h0] at this; norm_num at this
  have hpos : ∀ n, 0 < |den a b n| := fun n => lt_of_lt_of_le one_pos (hge n)
  set f : ℕ → ℝ := fun n => num a b (n + 1) / den a b (n + 1) - num a b n / den a b n with hf
  have hfeq : ∀ n, |f n| = q a n / (|den a b (n + 1)| * |den a b n|) := by
    intro n
    simp only [hf]
    rw [div_sub_div _ _ (hne _) (hne _), abs_div, abs_mul, ← det_abs a b n,
      show num a b (n + 1) * den a b n - den a b (n + 1) * num a b n
        = num a b (n + 1) * den a b n - num a b n * den a b (n + 1) by ring]
  have hle : ∀ n, |f n| ≤ 1 / |den a b n| - 1 / |den a b (n + 1)| := by
    intro n
    rw [hfeq]
    have h1 := hpos n
    have h2 := hpos (n + 1)
    have h3 := key' n
    calc q a n / (|den a b (n + 1)| * |den a b n|)
        ≤ (|den a b (n + 1)| - |den a b n|) / (|den a b (n + 1)| * |den a b n|) :=
          div_le_div_of_nonneg_right h3 (by positivity)
      _ = 1 / |den a b n| - 1 / |den a b (n + 1)| := by field_simp
  have hsum : ∀ N, ∑ k ∈ Finset.range N, |f k| ≤ 1 := by
    intro N
    calc ∑ k ∈ Finset.range N, |f k|
        ≤ ∑ k ∈ Finset.range N, (1 / |den a b k| - 1 / |den a b (k + 1)|) :=
          Finset.sum_le_sum fun k _ => hle k
      _ = 1 / |den a b 0| - 1 / |den a b N| := Finset.sum_range_sub' _ N
      _ ≤ 1 := by
          have := hpos N
          have : (0:ℝ) < 1 / |den a b N| := by positivity
          simp [den]
  have hsa : Summable (fun n => |f n|) := summable_of_sum_range_le (fun n => abs_nonneg _) hsum
  have hs : Summable f := hsa.of_abs
  refine ⟨hne, ∑' n, f n, ?_, hsa, hs.hasSum⟩
  calc |∑' n, f n| ≤ ∑' n, |f n| := by
        have := norm_tsum_le_tsum_norm (f := f) (by simpa [Real.norm_eq_abs] using hsa)
        simpa [Real.norm_eq_abs] using this
    _ ≤ 1 := Real.tsum_le_of_sum_range_le (fun n => abs_nonneg _) hsum

end TuriMath.SleszynskiPringsheim.A

namespace TuriMath.SleszynskiPringsheim

theorem main : A.Statement := A.proof_main

end TuriMath.SleszynskiPringsheim
