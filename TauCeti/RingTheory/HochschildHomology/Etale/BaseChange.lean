/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Weakly
public import TauCeti.RingTheory.HochschildHomology.BaseChange
import TauCeti.Algebra.TrivSqZeroExt.SymmetricBimodule
import TauCeti.RingTheory.Etale.Weakly.Basic
import TauCeti.RingTheory.HochschildHomology.Etale.Coefficients

/-!
# Étale base change for Hochschild homology

Let `A → B` be a homomorphism of commutative algebras over a commutative ring `k`. If `A → B` is
étale, the comparison map

`B ⊗[A] HHₙ(A/k) → HHₙ(B/k)`, `b ⊗ [c] ↦ b [φ(c)]`

of `TauCeti.hochschildCommHomologyBaseChange` is an isomorphism (Weibel–Geller). For instance
`HHₙ(A[1/f]/k) = HHₙ(A/k)[1/f]`. The same holds for weakly étale `A → B`, that is, `A → B` and
`B ⊗[A] B → B` flat, and this is the generality of the results below; étale algebras, ind-étale
algebras and localizations are weakly étale.

Hochschild homology is the homology of the Hochschild chain complex, formed with tensor products
over `k` that are not derived. With this definition `A` need not be flat over `k`.

The comparison comes from the map of complexes of `B`-modules `B ⊗[A] C•(A, A) → C•(B, B)`, which
is a quasi-isomorphism; as `B` is flat over `A`, the homology of its source is `B ⊗[A] HHₙ(A/k)`. To
see that it is a quasi-isomorphism, identify `B ⊗[A] C•(A, A)` with the Hochschild complex
`C•(A, B)` of `A` with coefficients in `B`
(`TauCeti.hochschildCommChainComplexExtendScalarsIso`). The comparison becomes the map
`C•(A, B) → C•(B, B)` that applies `A → B` to the entries and fixes the coefficients, a
quasi-isomorphism by
`TauCeti.hochschildHomologyMap_bijective_of_weaklyEtale`.

Étaleness cannot be weakened to flatness: for `k → k[x]`, `HH₁(k/k) = 0` while `HH₁(k[x]/k)` is the
module of Kähler differentials of `k[x]`, which is not zero.

## Main definitions

* `TauCeti.hochschildCommHomologyBaseChangeEquiv`: the comparison as an equivalence, for `A → B`
  weakly étale.

## Main results

* `TauCeti.hochschildCommHomologyBaseChange_bijective`: **étale base change**.
* `TauCeti.hochschildCommHomologyBaseChange_bijective_of_isLocalization`: the case of localizations.
* `TauCeti.isZero_hochschildCommHomology_succ_of_flat_lmul'`: `HHₙ₊₁(B/A, N)` vanishes
  for every bimodule `N` if `B ⊗[A] B → B` is flat, in particular for `A → B` weakly étale.

## References

* C. A. Weibel and S. C. Geller, *Étale descent for Hochschild and cyclic homology*, Theorem 0.1 and
  §2.
-/

public section

open CategoryTheory MulOpposite PiTensorProduct
open scoped TensorProduct

namespace TauCeti

universe u

variable (k A B : Type u) [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [Algebra A B] [IsScalarTower k A B]

/-! ### The comparison of chain complexes -/

section Chains

-- The right action of `A` on `B` that agrees with the left one. Low priority: for `B = A` the
-- regular action of `Aᵐᵒᵖ` on `A` is preferred.
attribute [local instance 10] TrivSqZeroExt.moduleMulOpposite

omit [Algebra k A] [Algebra k B] [IsScalarTower k A B] in
private instance : IsCentralScalar A B := TrivSqZeroExt.isCentralScalar_moduleMulOpposite A B

/-- If `A → B` is weakly étale, the comparison `B ⊗[A] C•(A, A) ⟶ C•(B, B)` is a
quasi-isomorphism. -/
instance quasiIso_hochschildCommChainComplexBaseChange [Algebra.WeaklyEtale A B] :
    QuasiIso (hochschildCommChainComplexBaseChange k A B) := by
  let F := ModuleCat.restrictScalars (algebraMap k B)
  let c := hochschildCommChainComplexRestrictScalarsIso k B B
  have : QuasiIso ((F.mapHomologicalComplex _).map
      (hochschildCommChainComplexBaseChange k A B) ≫ c.hom) := by
    rw [map_hochschildCommChainComplexBaseChange_comp_restrictScalarsIso_hom]
    have := (quasiIso_hochschildChainComplexMap_iff ..).2
      (hochschildHomologyMap_bijective_of_weaklyEtale (k := k) (A := A) (B := B) (N := B) .id
        Function.bijective_id (by simp [Algebra.smul_def]) (by simp [Algebra.smul_def, mul_comm]))
    infer_instance
  exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ F).1
    (quasiIso_of_comp_right _ c.hom)

end Chains

/-! ### Étale base change -/

section Etale

/-- **Étale base change for Hochschild homology** (Weibel–Geller): if `A → B` is weakly étale, for
instance étale, the comparison `B ⊗[A] HHₙ(A/k) → HHₙ(B/k)` is bijective. -/
theorem hochschildCommHomologyBaseChange_bijective [Algebra.WeaklyEtale A B] (n : ℕ) :
    Function.Bijective (hochschildCommHomologyBaseChange k A B n) :=
  (hochschildCommHomologyBaseChange_bijective_iff k A B n).2 inferInstance

/-- **Étale base change for Hochschild homology**, as an equivalence
`B ⊗[A] HHₙ(A/k) ≃ HHₙ(B/k)`. -/
noncomputable def hochschildCommHomologyBaseChangeEquiv [Algebra.WeaklyEtale A B] (n : ℕ) :
    B ⊗[A] hochschildCommHomology k A A n ≃ₗ[B] hochschildCommHomology k B B n :=
  .ofBijective _ (hochschildCommHomologyBaseChange_bijective k A B n)

variable {k A B} in
/-- The equivalence of étale base change is the comparison map. -/
@[simp]
theorem hochschildCommHomologyBaseChangeEquiv_apply [Algebra.WeaklyEtale A B] {n : ℕ}
    (x : B ⊗[A] hochschildCommHomology k A A n) :
    hochschildCommHomologyBaseChangeEquiv k A B n x = hochschildCommHomologyBaseChange k A B n x :=
  (rfl)

variable {k A B} in
/-- The inverse of the equivalence of étale base change undoes the comparison map. -/
@[simp]
theorem hochschildCommHomologyBaseChangeEquiv_symm_apply_apply [Algebra.WeaklyEtale A B] {n : ℕ}
    (x : B ⊗[A] hochschildCommHomology k A A n) :
    (hochschildCommHomologyBaseChangeEquiv k A B n).symm
      (hochschildCommHomologyBaseChange k A B n x) = x :=
  (hochschildCommHomologyBaseChangeEquiv k A B n).symm_apply_apply x

variable {k A B} in
/-- The comparison map undoes the inverse of the equivalence of étale base change. -/
@[simp]
theorem hochschildCommHomologyBaseChange_hochschildCommHomologyBaseChangeEquiv_symm_apply
    [Algebra.WeaklyEtale A B] {n : ℕ}
    (y : hochschildCommHomology k B B n) :
    hochschildCommHomologyBaseChange k A B n
      ((hochschildCommHomologyBaseChangeEquiv k A B n).symm y) = y :=
  (hochschildCommHomologyBaseChangeEquiv k A B n).apply_symm_apply y

/-- **Hochschild homology commutes with localization**: if `B` is the localization `S⁻¹A`, the
comparison `S⁻¹A ⊗[A] HHₙ(A/k) → HHₙ(S⁻¹A/k)` is bijective. -/
theorem hochschildCommHomologyBaseChange_bijective_of_isLocalization (S : Submonoid A)
    [IsLocalization S B] (n : ℕ) :
    Function.Bijective (hochschildCommHomologyBaseChange k A B n) :=
  have := IsLocalization.flat B S
  have := IsLocalization.isEpi S B
  have := Algebra.WeaklyEtale.of_isEpi A B
  hochschildCommHomologyBaseChange_bijective k A B n

omit [Algebra k A] [Algebra k B] [IsScalarTower k A B] in
/-- The Hochschild homology `HHₙ₊₁(B/A, N)` vanishes for every `n` and every `B`-bimodule `N` over
`A` if the multiplication `B ⊗[A] B → B` is flat. This holds for `B` weakly étale, for instance
étale, over `A` (`Algebra.WeaklyEtale.flat_lmul'`). For `N = B` it says that `HHₙ₊₁(B/A) = 0`. -/
theorem isZero_hochschildCommHomology_succ_of_flat_lmul' (N : Type u) [AddCommGroup N] [Module A N]
    [Module B N] [Module Bᵐᵒᵖ N] [IsScalarTower A B N] [IsScalarTower A Bᵐᵒᵖ N]
    [SMulCommClass B Bᵐᵒᵖ N] (h : (Algebra.TensorProduct.lmul' A (S := B)).Flat) (n : ℕ) :
    Limits.IsZero (hochschildCommHomology A B N (n + 1)) :=
  have := ModuleCat.subsingleton_of_isZero (isZero_hochschildHomology_succ_of_flat_lmul' N h n)
  have : Subsingleton (hochschildCommHomology A B N (n + 1)) :=
    (ConcreteCategory.bijective_of_isIso
      (hochschildCommHomologyRestrictScalarsIso A B N (n + 1)).hom).injective.subsingleton
  ModuleCat.isZero_of_subsingleton _

end Etale

end TauCeti
