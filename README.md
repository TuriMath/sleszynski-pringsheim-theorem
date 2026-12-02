# Śleszyński–Pringsheim theorem

If `(aₙ)` and `(bₙ)` are real sequences with `|bₙ| ≥ |aₙ| + 1` for all `n ≥ 1`, then the continued fraction `a₁/(b₁ + a₂/(b₂ + a₃/(b₃ + ⋯)))` converges absolutely to a number `x` with `|x| ≤ 1`. That is, with convergents `Aₙ/Bₙ` (`Aₙ = bₙAₙ₋₁ + aₙAₙ₋₂`, `Bₙ = bₙBₙ₋₁ + aₙBₙ₋₂`, `A₀ = 0`, `A₁ = a₁`, `B₀ = 1`, `B₁ = b₁`), every `Bₙ ≠ 0` and the series `∑ (Aₙ/Bₙ − Aₙ₋₁/Bₙ₋₁)` converges absolutely to some `x` with `|x| ≤ 1`.

**Source:** Lorentzen and Waadeland, *Continued Fractions: Convergence Theory* (2008), p. 129; Wikipedia, "Śleszyński–Pringsheim theorem".
**Status:** verified, Tier 3.

## What is checked

`Theorems/SleszynskiPringsheim/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

Elementary, with no Mathlib continued-fraction convergence results. By induction `eₙ = |Bₙ₊₁| − |Bₙ| ≥ |a₁⋯aₙ₊₁|`, and the determinant satisfies `|Aₙ₊₁Bₙ − AₙBₙ₊₁| = |a₁⋯aₙ₊₁|`. Hence `|Aₙ₊₁/Bₙ₊₁ − Aₙ/Bₙ| ≤ 1/|Bₙ| − 1/|Bₙ₊₁|`, which telescopes to a sum at most `1`.

Main Mathlib lemmas: `summable_of_sum_range_le`, `Real.tsum_le_of_sum_range_le`, `norm_tsum_le_tsum_norm`, `Summable.of_abs`, `Finset.sum_range_sub'`, `abs_sub_abs_le_abs_sub`.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
