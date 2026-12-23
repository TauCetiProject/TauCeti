/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.EulerProduct
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import TauCeti.RingTheory.DiscreteValuationRing.Zeta

/-!
# Comparing the Euler factors of the submodule zeta functions of `Ô^ι` and `Ô`

Let `R` be a Dedekind domain with fraction field `K` and `Ô` its integral finite adeles. The
submodule zeta function `ζ_N(s) = ∑_M [N : M]^(-s)` of `Ô^ι` is the supremum of the finite
partial products of its local factors `ζ_{𝒪_v^ι}(s)`, one for each height one prime `v` of `R`
(`IsDedekindDomain.FiniteAdeleRing.submoduleZeta_pi_integralAdeles_eq_iSup_prod`).

Each `𝒪_v` is a discrete valuation ring. For a finite type `ι` with `r` elements, the local factor
`ζ_{𝒪_v^ι}(s)` is `∑_e s_v(e) q_v^(-e s)`, where `s_v(e)` is the number of submodules of colength
`e` of `𝒪_v^ι` and `q_v` the order of the residue field (`Module.submoduleZeta_eq_tsum_length`).
As `s_v(e) ≤ q_v^(e r)`, the local factor at `r + μ` is at most `ζ_{𝒪_v}(μ) = ∑_e q_v^(-e μ)`
(`Module.submoduleZeta_finrank_add_le`), so the Euler products compare factor by factor:
`ζ_{Ô^ι}(r + μ) ≤ ζ_Ô(μ)`. This sharpens, for `r ≥ 1`, the bound `ζ_{Ô^r}(r + μ) ≤ ζ_Ô(μ)^r`
that `Module.submoduleZeta_pi_le` gives over every ring whose ideals of finite index are
principal, since `ζ_Ô(μ) ≥ 1`.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.submoduleZeta_pi_integralAdeles_card_add_le`: for a finite
  type `ι`, `ζ_{Ô^ι}(|ι| + μ) ≤ ζ_Ô(μ)`.

## References

* E. Hey, *Analytische Zahlentheorie in Systemen hyperkomplexer Zahlen*, Dissertation,
  Göttingen, 1929 (the local count of sublattices behind the comparison of the Euler factors).
-/

public section

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

variable (K) in
/-- **Sums over the submodules of finite index of `Ô^ι`.** For a finite type `ι` and every `μ`,
`∑_M [Ô^ι : M]^(-(|ι| + μ)) ≤ ∑_I [Ô : I]^(-μ)`, the sums running over the submodules of finite
index of `Ô^ι` and over the ideals of finite index of `Ô`. -/
theorem submoduleZeta_pi_integralAdeles_card_add_le (ι : Type*) [Fintype ι] (μ : ℕ) :
    Module.submoduleZeta (integralAdeles R K) (ι → integralAdeles R K) (Fintype.card ι + μ) ≤
      Module.submoduleZeta (integralAdeles R K) (integralAdeles R K) μ := by
  rw [submoduleZeta_pi_integralAdeles_eq_iSup_prod, submoduleZeta_integralAdeles_eq_iSup_prod]
  -- Compare the Euler factors place by place.
  refine iSup_mono fun S ↦ Finset.prod_le_prod fun v _ ↦ ?_
  simpa [Module.finrank_fintype_fun_eq_card] using
    Module.submoduleZeta_finrank_add_le (O := v.adicCompletionIntegers K)
      (M := ι → v.adicCompletionIntegers K) μ

end IsDedekindDomain.FiniteAdeleRing
