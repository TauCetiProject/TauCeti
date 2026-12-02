/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.RingTheory.Polynomial.Cyclotomic.PrimePow
public import TauCeti.RingTheory.PowerSeries.Weierstrass.Charpoly

import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.PowerSeries.Evaluation
import TauCeti.RingTheory.PowerSeries.Jacobson

/-!
# The cyclotomic factors on a quotient of the Iwasawa algebra by a distinguished polynomial

Let `p` be a prime, `O` a commutative ring, `I` an ideal of `O` with `I ^ e ⊆ (p)`, and `F` a
polynomial of degree `d` distinguished at `I`. The model case is a complete discrete valuation
ring `O` of residue characteristic `p` with maximal ideal `I = (ϖ)` and absolute ramification
index `e`, so that `p = u ϖ ^ e` with `u` a unit. Write

```text
ξ_{n+1} = Φ_{p ^ (n + 1)}(1 + T) = ∑_{i < p} (1 + T) ^ (i p ^ n)
```

for the cyclotomic factors of `ω_{n+1} = (1 + T) ^ p ^ (n + 1) - 1`. This file shows that once
`n > d e`, the factor `ξ_{n+1}` acts on `O⟦T⟧ ⧸ (F)` as `p` times a unit: in `O⟦T⟧ ⧸ (F)` the class
`t` of `T` satisfies `t ^ d ∈ I`, hence `p ∣ t ^ (d e)`
(`Polynomial.IsDistinguishedAt.algebraMap_dvd_pow_of_aeval_eq_zero`), so `(1 + t) ^ p ^ n ≡ 1`
modulo `p ^ 2` and `ξ_{n+1}(t) ≡ p` modulo `p ^ 2`
(`Polynomial.IsDistinguishedAt.sq_dvd_aeval_cyclotomic_prime_pow_comp_X_add_one_sub`). Writing
`ξ_{n+1}(t) = p (1 + p c)`, the element `1 + p c` is a unit: `t` lies in every maximal ideal `𝔪`,
so `ξ_{n+1}(t) ≡ ξ_{n+1}(0) = p` modulo `𝔪`, and `1 + p c ∈ 𝔪` would put `p`, hence `1`, in `𝔪`.
No hypothesis on `p` relative to the Jacobson radical of `O` is needed.

When `O` is moreover `I`-adically complete, `O⟦T⟧ ⧸ (F)` is free of rank `d` over `O`, so the
determinant of multiplication by `ξ_{n+1}`, its norm over `O`, is associated to `p ^ d`, and that of
the product `ξ_{n₀+1} ⋯ ξ_n` is associated to `p ^ (d (n - n₀))` for `n₀ > d e`. For `n₀ ≤ n`
this product is the transition `ω_n / ω_{n₀}`; for `n < n₀` it is empty, equal to `1`.
Over a discrete valuation ring this says that these determinants have `ϖ`-valuation `e d` per
step; this is the horizontal input to Iwasawa's formula for the orders of the quotients
`M / ω_n M` of a finitely generated torsion `O⟦T⟧`-module `M`.

## Main results

* `Polynomial.IsDistinguishedAt.exists_mk_cyclotomic_prime_pow_comp_X_add_one_eq_mul_unit`: on
  `O⟦T⟧ ⧸ (F)`, `ξ_{n+1}` is `p` times a unit for `n > d e`.
* `Polynomial.IsDistinguishedAt.associated_norm_mk_cyclotomic_prime_pow_comp_X_add_one`: its norm
  over `O` is associated to `p ^ d`.
* `Polynomial.IsDistinguishedAt.associated_norm_mk_prod_cyclotomic_prime_pow_comp_X_add_one`: the
  norm of `ξ_{n₀+1} ⋯ ξ_n` is associated to `p ^ (d (n - n₀))` for `n₀ > d e`.

## References

* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, second edition,
  Grundlehren 323, (5.3.17)–(5.3.18).
* L. Washington, *Introduction to Cyclotomic Fields*, second edition, GTM 83, §13.3.
-/

public section

namespace Polynomial.IsDistinguishedAt

variable {O : Type*} [CommRing O] {I : Ideal O} {F : O[X]} {p e : ℕ} [hp : Fact p.Prime]

/-- **The cyclotomic factors act on `O⟦T⟧ ⧸ (F)` as `p` times units.** If `F` is distinguished at
`I` and `I ^ e ⊆ (p)`, then for every `n > deg F * e` the class of
`ξ_{n+1} = Φ_{p ^ (n + 1)}(1 + T)` in `O⟦T⟧ ⧸ (F)` is `p` times a unit. Equivalently,
multiplication by `ξ_{n+1}` on `O⟦T⟧ ⧸ (F)` is `p` times an `O`-linear automorphism. -/
theorem exists_mk_cyclotomic_prime_pow_comp_X_add_one_eq_mul_unit (hF : F.IsDistinguishedAt I)
    (hI : I ^ e ≤ Ideal.span {(p : O)}) {n : ℕ} (hn : F.natDegree * e < n) :
    ∃ u : (PowerSeries O ⧸ Ideal.span {(F : PowerSeries O)})ˣ,
      Ideal.Quotient.mk _ ((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : PowerSeries O) =
        (p * u : PowerSeries O ⧸ Ideal.span {(F : PowerSeries O)}) := by
  set J := Ideal.span {(F : PowerSeries O)}
  -- The quotient map sends a polynomial `g`, read as a power series, to `g` evaluated at the
  -- class of `T`.
  have hmk (g : O[X]) :
      Ideal.Quotient.mk J (g : PowerSeries O) = aeval (Ideal.Quotient.mk J PowerSeries.X) g := by
    simpa only [Ideal.Quotient.mkₐ_eq_mk] using
      PowerSeries.algHom_coe_eq_aeval (Ideal.Quotient.mkₐ O J) g
  have hroot : aeval (Ideal.Quotient.mk J PowerSeries.X) F = 0 := by
    rw [← hmk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  set t := Ideal.Quotient.mk J PowerSeries.X
  obtain ⟨c, hc⟩ := hF.sq_dvd_aeval_cyclotomic_prime_pow_comp_X_add_one_sub hI hroot hn
  -- `ξ_{n+1} - p` is a multiple of `X`, since `Φ_{p ^ (n + 1)}(1) = p`.
  obtain ⟨g, hg⟩ : X ∣ (cyclotomic (p ^ (n + 1)) O).comp (X + 1) - (p : O[X]) := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_sub, eval_comp, eval_add, eval_X, eval_one,
      zero_add, eval_one_cyclotomic_prime_pow, eval_natCast, sub_self]
  -- `T` lies in the Jacobson radical of `O⟦T⟧`, so its class `t` lies in every maximal ideal.
  have htJ : t ∈ Ring.jacobson (PowerSeries O ⧸ J) :=
    Ring.le_comap_jacobson (Ideal.Quotient.mk J) (PowerSeries.mem_jacobson_iff.mpr (by simp))
  -- `1 + p c` lies in no maximal ideal `m`: modulo `m`, `p (1 + p c) = ξ_{n+1}(t) ≡ p`, so `p`
  -- and then `1 = (1 + p c) - p c` would lie in `m`.
  have hunit : IsUnit (1 + (p : PowerSeries O ⧸ J) * c) := by
    by_contra hu
    obtain ⟨m, hm, hum⟩ := exists_max_ideal_of_mem_nonunits hu
    have htm : t ∈ m := Ring.jacobson_le_of_isMaximal m htJ
    have hξ : aeval t ((cyclotomic (p ^ (n + 1)) O).comp (X + 1)) - p = t * aeval t g := by
      simpa using congrArg (aeval t) hg
    have hpm : (p : PowerSeries O ⧸ J) ∈ m := by
      have h1 : aeval t ((cyclotomic (p ^ (n + 1)) O).comp (X + 1)) ∈ m := by
        rw [sub_eq_iff_eq_add'.1 hc]
        convert m.mul_mem_left (p : PowerSeries O ⧸ J) hum using 1
        ring
      have := m.sub_mem h1 (hξ ▸ m.mul_mem_right _ htm)
      rwa [sub_sub_cancel] at this
    have := m.sub_mem hum (m.mul_mem_right c hpm)
    rw [add_sub_cancel_right] at this
    exact hm.ne_top ((Ideal.eq_top_iff_one m).mpr this)
  refine ⟨hunit.unit, ?_⟩
  rw [IsUnit.unit_spec, hmk, sub_eq_iff_eq_add'.1 hc]
  ring

/-- **The determinant of a cyclotomic factor on `O⟦T⟧ ⧸ (F)`.** If `O` is `I`-adically complete,
`F` is distinguished at `I` and `I ^ e ⊆ (p)`, then for every `n > deg F * e` the norm over `O`
of the class of `ξ_{n+1}` in the free `O`-module `O⟦T⟧ ⧸ (F)` of rank `deg F`, that is, the
determinant of multiplication by `ξ_{n+1}`, is associated to `p ^ deg F`. Over a discrete
valuation ring with `p = u ϖ ^ e`, it has `ϖ`-valuation `e deg F`. -/
theorem associated_norm_mk_cyclotomic_prime_pow_comp_X_add_one [IsAdicComplete I O]
    (hF : F.IsDistinguishedAt I) (hI : I ^ e ≤ Ideal.span {(p : O)}) {n : ℕ}
    (hn : F.natDegree * e < n) :
    Associated
      (Algebra.norm O (Ideal.Quotient.mk (Ideal.span {(F : PowerSeries O)})
        ((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : PowerSeries O)))
      ((p : O) ^ F.natDegree) := by
  nontriviality O
  obtain ⟨u, hu⟩ := hF.exists_mk_cyclotomic_prime_pow_comp_X_add_one_eq_mul_unit hI hn
  have H := hF.isWeierstrassFactorizationAt
  have := H.free_quotient
  rw [hu, map_mul, ← map_natCast (algebraMap O _), Algebra.norm_algebraMap, H.finrank_quotient]
  exact associated_mul_unit_left _ _ (u.isUnit.map _)

/-- **The determinant of a cyclotomic transition on `O⟦T⟧ ⧸ (F)` grows by `p ^ deg F` per
level.** Under the hypotheses of `associated_norm_mk_cyclotomic_prime_pow_comp_X_add_one`, for
`n₀ > deg F * e` the norm over `O` of the class of the product `ξ_{n₀+1} ξ_{n₀+2} ⋯ ξ_n` in
`O⟦T⟧ ⧸ (F)` is associated to `p ^ (deg F * (n - n₀))`. For `n₀ ≤ n` this product is the
transition `ω_n / ω_{n₀}`; for `n < n₀` it is the empty product `1` and both sides are units. -/
theorem associated_norm_mk_prod_cyclotomic_prime_pow_comp_X_add_one [IsAdicComplete I O]
    (hF : F.IsDistinguishedAt I) (hI : I ^ e ≤ Ideal.span {(p : O)}) {n₀ : ℕ}
    (hn₀ : F.natDegree * e < n₀) (n : ℕ) :
    Associated
      (Algebra.norm O (Ideal.Quotient.mk (Ideal.span {(F : PowerSeries O)})
        (∏ j ∈ Finset.Ico n₀ n, ((cyclotomic (p ^ (j + 1)) O).comp (X + 1) : PowerSeries O))))
      ((p : O) ^ (F.natDegree * (n - n₀))) := by
  rw [map_prod, map_prod, pow_mul, ← Nat.card_Ico n₀ n, ← Finset.prod_const]
  exact Associated.prod _ _ _ fun j hj ↦ hF.associated_norm_mk_cyclotomic_prime_pow_comp_X_add_one
    hI (hn₀.trans_le (Finset.mem_Ico.1 hj).1)

end Polynomial.IsDistinguishedAt
