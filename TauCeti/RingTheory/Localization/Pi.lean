/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.FractionRing

import TauCeti.Algebra.GroupWithZero.Pi

/-!
# Localizations of products of rings

Each factor `Bᵢ` of a product `Π j, B j` of commutative rings is the localization of the product
away from the idempotent `Pi.single i 1`, for the algebra structure given by the projection
(`Pi.isLocalization_away_single`). These idempotents generate the unit ideal
(`Ideal.span_single_eq_top`); indexing the factors by them (`Pi.singleIndex`) gives the input of
the local-to-global principles over a principal-localization cover, such as
`Module.flat_of_isLocalized_span`: the factor `B (singleIndex g)` is the localization of the
product away from `g`, so its base change of a module `X` is the localization of `X` away from
`g` by Mathlib's instance `IsLocalization.tensorProduct_isLocalizedModule`.

Let `{Vᵢ}` be a family of commutative rings and `L` a localization of the product `Π i, V i` at a
submonoid `M` of non-zero-divisors. Each coordinate projection `Π i, V i →+* V i` sends elements
of `M` to non-zero-divisors of `V i` and therefore induces a ring homomorphism
`L →+* FractionRing (V i)` compatible with `algebraMap`. Together these homomorphisms are jointly
injective.

## Main results

* `Pi.isLocalization_away_single`: a factor of a product is a principal localization of it.
* `Pi.isLocalization_away_singleIndex`: the same, indexed by the idempotents `Pi.single i 1`.
* `IsLocalization.exists_jointly_injective_fractionRing`: a localization `L` of `Π i, V i` at a
  submonoid of non-zero-divisors admits a jointly injective family of ring homomorphisms
  `L →+* FractionRing (V i)` compatible with `algebraMap`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/Primitive/ComparisonTheorem.lean`
(`New.Variety.PadicTest.bijective_generic_points`).
-/

public section

/-- **A factor of a product is a localization of the product.** For the algebra structure given
by the projection, the factor `Bᵢ` of `Π j, B j` is the localization of `Π j, B j` away from the
idempotent `Pi.single i 1`.

The proof is extracted from the inline proofs in Mathlib's `Algebra.FinitePresentation.pi`
(`Mathlib/RingTheory/Finiteness/FinitePresentationLocal.lean`) and `Algebra.IsLocalIso.pi_of_finite`
(`Mathlib/RingTheory/LocalIso.lean`). -/
theorem Pi.isLocalization_away_single {ι : Type*} [DecidableEq ι] {B : ι → Type*}
    [∀ i, CommRing (B i)] (i : ι) :
    letI : Algebra (∀ j, B j) (B i) := (Pi.evalRingHom B i).toAlgebra
    IsLocalization.Away (Pi.single i 1 : ∀ j, B j) (B i) :=
  letI : Algebra (∀ j, B j) (B i) := (Pi.evalRingHom B i).toAlgebra
  IsLocalization.away_of_isIdempotentElem (by simp [IsIdempotentElem, ← Pi.single_mul_left])
    (RingHom.ker_evalRingHom _ _) (Pi.evalRingHom B i).surjective

namespace Pi

variable {ι : Type*} [DecidableEq ι] {B : ι → Type*} [∀ i, CommRing (B i)]

/-- An index `i` with `Pi.single i 1 = g`, for `g` in the set of idempotents `Pi.single i 1`
of `Π j, B j`, which generate its unit ideal (`Ideal.span_single_eq_top`). -/
noncomputable def singleIndex (g : Set.range fun i : ι ↦ (Pi.single i 1 : ∀ j, B j)) : ι :=
  g.property.choose

/-- The defining property of `singleIndex`: the idempotent at index `singleIndex g` is `g`. -/
@[simp]
theorem single_singleIndex (g : Set.range fun i : ι ↦ (Pi.single i 1 : ∀ j, B j)) :
    (Pi.single (singleIndex g) 1 : ∀ j, B j) = g.val :=
  g.property.choose_spec

/-- The factor `B (singleIndex g)` is the localization of `Π j, B j` away from `g`. -/
theorem isLocalization_away_singleIndex
    (g : Set.range fun i : ι ↦ (Pi.single i 1 : ∀ j, B j)) :
    letI (i : ι) : Algebra (∀ j, B j) (B i) := (Pi.evalRingHom B i).toAlgebra
    IsLocalization.Away g.val (B (singleIndex g)) :=
  letI (i : ι) : Algebra (∀ j, B j) (B i) := (Pi.evalRingHom B i).toAlgebra
  single_singleIndex g ▸ Pi.isLocalization_away_single _

end Pi

namespace IsLocalization

/-- For commutative rings `{Vᵢ}` and a localization `L` of `Π i, V i` at a submonoid `M` of
non-zero-divisors, the coordinate projections induce a jointly injective family
`L →+* FractionRing (V i)`. -/
theorem exists_jointly_injective_fractionRing {ι : Type*} {V : ι → Type*} [∀ i, CommRing (V i)]
    (M : Submonoid (∀ i, V i)) (hM : M ≤ nonZeroDivisors (∀ i, V i))
    (L : Type*) [CommRing L] [Algebra (∀ i, V i) L] [IsLocalization M L] :
    ∃ φ : ∀ i, L →+* FractionRing (V i),
      (∀ i r, φ i (algebraMap (∀ k, V k) L r) = algebraMap (V i) (FractionRing (V i)) (r i)) ∧
      (∀ t : L, (∀ i, φ i t = 0) → t = 0) := by
  have hle (i : ι) : M ≤ (nonZeroDivisors (V i)).comap (Pi.evalRingHom V i) :=
    fun _ hm ↦ Pi.mem_nonZeroDivisors_iff.mp (hM hm) i
  refine ⟨fun i ↦ IsLocalization.map (FractionRing (V i)) (Pi.evalRingHom V i) (hle i),
    fun i r ↦ IsLocalization.map_eq (hle i) r, fun t ht ↦ ?_⟩
  refine (injective_iff_map_eq_zero (RingHom.pi fun i ↦
    IsLocalization.map (FractionRing (V i)) (Pi.evalRingHom V i) (hle i))).mp
    (IsLocalization.injective_of_map_algebraMap_zero (M := M) L _ fun r hr ↦ ?_) t (funext ht)
  have hr0 : r = 0 := funext fun i ↦ IsFractionRing.to_map_eq_zero_iff.mp
    ((IsLocalization.map_eq (hle i) r).symm.trans (congrFun hr i))
  rw [hr0, map_zero]

end IsLocalization
