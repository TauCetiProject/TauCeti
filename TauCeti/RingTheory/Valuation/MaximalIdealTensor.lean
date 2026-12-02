/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Mathlib.RingTheory.Valuation.ValuationRing

import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.RingTheory.Ideal.TensorProduct
import TauCeti.RingTheory.Valuation.IdempotentMaximalIdeal

/-!
# Flatness and torsion-freeness of `𝔪 ⊗ S` for valuation domains

Let `V` be a valuation domain with maximal ideal `𝔪`. Over any Bézout domain `R`, every
torsion-free `R`-module is flat (`TauCeti.ValuationRing.flat_of_isBezout`); in particular, `𝔪` is
a flat `V`-module.

When `𝔪` is not finitely generated (such as the tilt `O♭` of the ring of integers of `ℂ_p`), every
element of `𝔪` factors as a single product of two elements of `𝔪`
(`TauCeti.ValuationRing.exists_mul_eq_of_mem_maximalIdeal`). Combining this with flatness of `𝔪` and
`Ideal.isSMulRegular_tensorProduct_of_isReduced`, if `𝔪 ≤ √(t)` then multiplication by `t` is
injective on `𝔪 ⊗[V] S` for every reduced `V`-algebra `S`
(`TauCeti.ValuationRing.isSMulRegular_maximalIdeal_tensorProduct_of_isReduced`). In particular,
when `𝔪 ≤ √(t)` for every nonzero `t : V`, the tensor product `𝔪 ⊗[V] S` is torsion-free over `V`
(`TauCeti.ValuationRing.isTorsionFree_maximalIdeal_tensorProduct_of_isReduced`). Torsion-freeness
of `𝔪 ⊗[O♭] S` is the input needed to treat it as an exact coefficient module in almost descent
for perfect `O♭`-algebras.

## Main results

* `TauCeti.ValuationRing.flat_of_isBezout`: every torsion-free module over a Bézout domain is flat.
* `TauCeti.ValuationRing.isSMulRegular_maximalIdeal_tensorProduct_of_isReduced` and
  `TauCeti.ValuationRing.isTorsionFree_maximalIdeal_tensorProduct_of_isReduced`: regularity of `t`
  and torsion-freeness of `𝔪 ⊗[V] S` for a valuation domain `V` with non-finitely-generated maximal
  ideal `𝔪` contained in `√(t)` (for every nonzero `t`, in the torsion-free case), and a reduced
  `V`-algebra `S`.

## References

* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343 (2017), §8.
* `grh-lean`, https://github.com/lsernau/grh-lean (at commit `647eeedb4f0a`, Apache 2.0,
  Copyright 2026 Anthropic, PBC), file `src/Lib/PadicComparison/Descent/AlmostDescent.lean`
  (`New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced`).
-/

public section

open IsLocalRing TensorProduct

namespace TauCeti.ValuationRing

/-- Every torsion-free module over a Bézout domain is flat. -/
instance flat_of_isBezout {R M : Type*} [CommRing R] [IsDomain R] [IsBezout R]
    [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M] : Module.Flat R M :=
  Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr
    (Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance)

section Reduced

variable {V S : Type*} [CommRing V] [IsDomain V] [ValuationRing V]
  [CommRing S] [Algebra V S] [IsReduced S]

/-- For a valuation domain `V` whose maximal ideal `𝔪` is not finitely generated and lies in the
radical of `(t)`, and any reduced `V`-algebra `S`, multiplication by `t` is injective on
`𝔪 ⊗[V] S`. -/
theorem isSMulRegular_maximalIdeal_tensorProduct_of_isReduced
    (hfg : ¬ (maximalIdeal V).FG) {t : V} (ht : maximalIdeal V ≤ (Ideal.span {t}).radical) :
    IsSMulRegular (maximalIdeal V ⊗[V] S) t := by
  refine (maximalIdeal V).isSMulRegular_tensorProduct_of_isReduced fun m hm ↦ ?_
  obtain ⟨s, hs, k, hk, hsk⟩ := exists_mul_eq_of_mem_maximalIdeal hfg hm
  exact ⟨s, ht hs, k, hk, hsk⟩

/-- For a valuation domain `V` whose maximal ideal `𝔪` is not finitely generated and lies in the
radical of `(t)` for every nonzero `t : V` (for instance, a rank-one valuation domain with
non-finitely-generated maximal ideal), `𝔪 ⊗[V] S` is torsion-free over `V` for every reduced
`V`-algebra `S`. -/
theorem isTorsionFree_maximalIdeal_tensorProduct_of_isReduced
    (hfg : ¬ (maximalIdeal V).FG)
    (hV : ∀ t : V, t ≠ 0 → maximalIdeal V ≤ (Ideal.span {t}).radical) :
    Module.IsTorsionFree V (maximalIdeal V ⊗[V] S) :=
  ⟨fun t ht ↦ isSMulRegular_maximalIdeal_tensorProduct_of_isReduced hfg (hV t ht.ne_zero)⟩

end Reduced

end TauCeti.ValuationRing
