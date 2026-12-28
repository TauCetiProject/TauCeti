/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.RingTheory.Etale.IndEtale
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.RingTheory.RamificationInertia.IndEtale
import TauCeti.RingTheory.RegularLocalRing.Flat

/-!
# Regularity ascends along ind-étale algebras

A Noetherian ind-étale algebra `S` over a regular ring `R` is regular: at a prime `Q` of `S`, the
map `R_P → S_Q` is flat and the maximal ideal of `R_P` generates that of `S_Q`. Unlike for smooth
algebras (`TauCeti.IsRegularRing.of_smooth`), `S` need not be essentially of finite type over `R`,
so this applies to strict henselizations. Noetherianity of `S` is not automatic.

## Main results

* `TauCeti.IsRegularRing.of_indEtale`: a Noetherian ind-étale algebra over a regular ring is
  regular.
* `TauCeti.isRegularRing_quotient_map_of_indEtale`: if `R ⧸ I` is regular and `S` is a Noetherian
  ind-étale `R`-algebra, then `S ⧸ I S` is regular. For `I = (a)`, a regular principal divisor
  pulls back to a regular principal divisor.

## References

* [Stacks Project, Tag 06LN](https://stacks.math.columbia.edu/tag/06LN), for henselizations and
  strict henselizations.
-/

public section

open IsLocalRing
open scoped TensorProduct

universe u

namespace TauCeti

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Algebra.IndEtale R S]

variable (R) in
/-- A Noetherian ind-étale algebra over a regular ring is a regular ring. -/
theorem IsRegularRing.of_indEtale [IsRegularRing R] [IsNoetherianRing S] : IsRegularRing S := by
  refine isRegularRing_iff.mpr fun Q _ ↦ ?_
  let := Localization.AtPrime.algebraOfLiesOver (Q.under R) Q
  refine IsRegularLocalRing.of_flat_of_map_maximalIdeal_eq
    (R := Localization.AtPrime (Q.under R)) ?_
  rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq,
    Ideal.map_under_eq_maximalIdeal_of_indEtale]

variable (S) in
/-- If `R ⧸ I` is a regular ring and `S` is a Noetherian ind-étale `R`-algebra, then `S ⧸ I S` is a
regular ring: it is the base change `(R ⧸ I) ⊗[R] S`, which is ind-étale over `R ⧸ I`. -/
theorem isRegularRing_quotient_map_of_indEtale [IsNoetherianRing S] (I : Ideal R)
    [IsRegularRing (R ⧸ I)] : IsRegularRing (S ⧸ I.map (algebraMap R S)) := by
  have : Algebra.IndEtale (R ⧸ I) (S ⧸ I.map (algebraMap R S)) :=
    .of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I).symm
  exact IsRegularRing.of_indEtale (R ⧸ I)

end TauCeti
