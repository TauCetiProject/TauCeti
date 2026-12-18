/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
import TauCeti.LinearAlgebra.LinearMap.TransferProduct
import TauCeti.RepresentationTheory.Intertwining.Semilinear
import TauCeti.RepresentationTheory.LinHom.AsAlgebraHom

/-!
# Ordered products of scaled transfers into an intertwining map

For an intertwining map into `Representation.linHom` with trivial source representation,
ordered products of group-algebra elements act by postcomposition. The transfer identity
below moves the corresponding scaled source operators into the argument of the intertwiner,
without changing the map precomposed with its value.

For theta lifts this moves marked Hecke products into the last datum of a chain. The transfer
corresponds to `New.Data.IsWeakChainDatum.exists_lift_eq_chain_scaledHeckeOperator`
in [lsernau/grh-lean, `New/UpperBound/Divisibility/ValuationAtNonSplitPrimes.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/ValuationAtNonSplitPrimes.lean
-/

public section

namespace Representation.IntertwiningMap

/-- If each source operator `T i` transfers across `(K d).comp C` with clearing scalar
`p ^ ν i` and group-algebra element `a i`, then the `m`th power of the ordered product of
`p ^ g i • T i` transfers to the `m`th power of the product of `p ^ g i • a i` acting on `d`.
The total clearing exponent is the sum of the `ν i` multiplied by `m`. In the marked Hecke
application this changes the last lift's datum `d` while leaving the prefix `C` unchanged. -/
theorem apply_asAlgebraHom_pow_comp_eq_pow_smul_comp_pow
    {R G D U V W ι : Type*} [CommSemiring R] [Group G]
    [AddCommMonoid D] [Module R D] [AddCommMonoid U] [Module R U]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    {ω : Representation R G D} {τ : Representation R G W}
    (K : ω.IntertwiningMap ((1 : Representation R G V).linHom τ))
    (C : U →ₗ[R] V) (d : D) (p : R) (l : List ι) (m : ℕ)
    (T : ι → Module.End R U) (a : ι → MonoidAlgebra R G) (ν g : ι → ℕ)
    (h : ∀ i ∈ l, (τ.asAlgebraHom (a i)).comp ((K d).comp C) =
      p ^ ν i • ((K d).comp C).comp (T i)) :
    (K (ω.asAlgebraHom ((l.map fun i ↦ p ^ g i • a i).prod ^ m) d)).comp C =
      p ^ ((l.map ν).sum * m) • ((K d).comp C).comp ((l.map fun i ↦ p ^ g i • T i).prod ^ m) := by
  let F := (K d).comp C
  let A (i : ι) := τ.asAlgebraHom (p ^ g i • a i)
  have hA (i : ι) (hi : i ∈ l) : (A i).comp F = p ^ ν i • F.comp (p ^ g i • T i) := by
    simp only [A, map_smul, LinearMap.smul_comp, F, h i hi, LinearMap.comp_smul, smul_smul]
    rw [mul_comm]
  have hprod := F.list_prod_comp_eq_smul_comp_list_prod l
    (fun i ↦ p ^ g i • T i) A (fun i ↦ p ^ ν i) hA
  have hpow := F.pow_comp_eq_smul_comp_pow hprod m
  have hscalar (L : List ι) : (L.map fun i ↦ p ^ ν i).prod = p ^ (L.map ν).sum := by
    induction L with
    | nil => simp
    | cons i l ih => simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add, ih]
  have hK (b : MonoidAlgebra R G) : K (ω.asAlgebraHom b d) = (τ.asAlgebraHom b).comp (K d) := by
    have hb := K.toLinearMap.map_asAlgebraHom_apply_of_intertwines (σ := RingHom.id R)
      (ρ := ω) (τ := (1 : Representation R G V).linHom τ)
      K.isIntertwining b d
    simpa using hb
  rw [hK, LinearMap.comp_assoc, map_pow, map_list_prod, List.map_map]
  simpa only [A, F, Function.comp_def, hscalar, ← pow_mul] using hpow

end Representation.IntertwiningMap
