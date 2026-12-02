import Theorems.SleszynskiPringsheim.A
import Theorems.SleszynskiPringsheim.B

/-!
# Śleszyński–Pringsheim: statements A and B are equivalent (Euler)

Both define `Aₙ`, `Bₙ` by the same recurrence under different names; we show the definitions agree
pointwise, and then match hypotheses with hypotheses and conclusions with conclusions.
-/

namespace TuriMath.SleszynskiPringsheim

theorem num_eq (a b : ℕ → ℝ) (n : ℕ) : A.num a b n = B.numer a b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | n + 2 =>
      simp only [A.num, B.numer]
      rw [ih n (by omega), ih (n + 1) (by omega)]

theorem den_eq (a b : ℕ → ℝ) (n : ℕ) : A.den a b n = B.denom a b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | n + 2 =>
      simp only [A.den, B.denom]
      rw [ih n (by omega), ih (n + 1) (by omega)]

theorem diff_eq (a b : ℕ → ℝ) :
    (fun n : ℕ => A.num a b (n + 1) / A.den a b (n + 1) - A.num a b n / A.den a b n)
      = B.diff a b := by
  funext n
  simp only [B.diff, num_eq, den_eq]

theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro h a b hab
    obtain ⟨h1, x, hx, hs, hv⟩ := h a b hab
    refine ⟨fun n => (den_eq a b n) ▸ h1 n, x, hx, ?_, ?_⟩
    · have e : (fun n : ℕ => |A.num a b (n + 1) / A.den a b (n + 1) - A.num a b n / A.den a b n|)
          = fun n => |B.diff a b n| := by rw [← diff_eq]
      rwa [e] at hs
    · rwa [diff_eq] at hv
  · intro h a b hab
    obtain ⟨h1, x, hx, hs, hv⟩ := h a b hab
    refine ⟨fun n => (den_eq a b n).symm ▸ h1 n, x, hx, ?_, ?_⟩
    · have e : (fun n : ℕ => |A.num a b (n + 1) / A.den a b (n + 1) - A.num a b n / A.den a b n|)
          = fun n => |B.diff a b n| := by rw [← diff_eq]
      rwa [e]
    · rwa [diff_eq]

end TuriMath.SleszynskiPringsheim
