/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.HochschildHomology.Etale.BaseChange
public import TauCeti.RingTheory.HochschildHomology.HKR.Basic
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.RingHom.Etale
import TauCeti.RingTheory.Kaehler.BaseChange
import TauCeti.RingTheory.Kaehler.UnramifiedBase

/-!
# The Hochschild–Kostant–Rosenberg map along weakly étale algebras

Let `A → B` be a homomorphism of commutative `k`-algebras. The antisymmetrization maps
`εₙ : Ωⁿ → HHₙ` (`TauCeti.formsToHochschildCommHomology`) of `A` and `B` are compatible with the
comparison `B ⊗[A] HHₙ(A, A) → HHₙ(B, B)`.

If `B` is weakly étale over `A`, for instance étale, then `HHₙ(B, B)` is the base change of
`HHₙ(A, A)` along `A → B` (`TauCeti.hochschildCommHomologyBaseChange_bijective`). In degree one this
says that `Ω[B⁄k]` is the base change of `Ω[A⁄k]`, so the same holds for `Ωⁿ`. Hence `εₙ` is
bijective for `B` exactly when `B ⊗[A] εₙ` is bijective, where `εₙ` is that of `A`.

## Main results

* `TauCeti.hochschildCommHomologyBaseChange_tmul_formsToHochschildCommHomology`: compatibility of
  `εₙ` with the base change map `B ⊗[A] HHₙ(A, A) → HHₙ(B, B)`.
* `TauCeti.hochschildCommHomologyBaseChange_tmul_homologyπ_hochschildCommAntisymmetrizedCycle`: the
  values of the base change map on classes of antisymmetrized cycles.
* `KaehlerDifferential.mapBaseChange_bijective_of_weaklyEtale`: `B ⊗[A] Ω[A⁄k] → Ω[B⁄k]` is
  bijective for `B` weakly étale over `A`, for rings in any universes.
* `TauCeti.DeRham.isBaseChange_pullbackTowerLinear_of_weaklyEtale`: hence `Ωⁿ_(B/k)` is the base
  change of `Ωⁿ_(A/k)` for every `n`.
* `TauCeti.formsToHochschildCommHomology_bijective_iff_baseChange`: for `B` weakly étale over `A`,
  `εₙ` is bijective for `B` exactly when its base change from `A` is.
* `TauCeti.formsToHochschildCommHomology_bijective_of_weaklyEtale`: the étale transfer of
  bijectivity.

## References

* C. A. Weibel and S. C. Geller, *Étale descent for Hochschild and cyclic homology*,
  Comment. Math. Helv. 66 (1991).
-/

public section

open CategoryTheory Function
open scoped KaehlerDifferential TensorProduct

universe u v w

namespace TauCeti

variable {k A B : Type u} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [Algebra A B] [IsScalarTower k A B] {n : ℕ}

/-- **The antisymmetrization map commutes with base change**: the comparison
`B ⊗[A] HHₙ(A, A) → HHₙ(B, B)` sends `b ⊗ εₙ ω` to `εₙ (b φ^* ω)`, where `φ^*` is the pullback of
forms along `φ : A → B`. -/
@[simp]
theorem hochschildCommHomologyBaseChange_tmul_formsToHochschildCommHomology (b : B)
    (ω : ⋀[A]^n (Ω[A⁄k])) :
    hochschildCommHomologyBaseChange k A B n (b ⊗ₜ formsToHochschildCommHomology k A n ω) =
      formsToHochschildCommHomology k B n
        (b • DeRham.pullback (IsScalarTower.toAlgHom k A B) n ω) := by
  have h : hochschildCommHomologyBaseChange k A B n
      (1 ⊗ₜ formsToHochschildCommHomology k A n ω) = formsToHochschildCommHomology k B n
        (DeRham.pullback (IsScalarTower.toAlgHom k A B) n ω) := by
    refine (ConcreteCategory.bijective_of_isIso
      (hochschildCommHomologyRestrictScalarsIso k B B n).hom).injective ?_
    rw [hochschildCommHomologyRestrictScalarsIso_hom_hochschildCommHomologyBaseChange_one_tmul]
    exact hochschildHomologyMap_formsToHochschildCommHomology _ ω
  rw [map_smul, ← h, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- The comparison `B ⊗[A] HHₙ(A, A) → HHₙ(B, B)` sends `b ⊗ [∑_σ sgn(σ) a₀ ⊗ a_σ(1) ⊗ ⋯ ⊗ a_σ(n)]`
to the class of the antisymmetrized cycle of `b φ(a₀); φ(a₁), …, φ(aₙ)`, where `φ : A → B`. -/
@[simp]
theorem hochschildCommHomologyBaseChange_tmul_homologyπ_hochschildCommAntisymmetrizedCycle (b : B)
    (a₀ : A) (a : Fin n → A) :
    hochschildCommHomologyBaseChange k A B n (b ⊗ₜ (hochschildCommChainComplex k A A).homologyπ n
        (hochschildCommAntisymmetrizedCycle k a₀ a)) =
      (hochschildCommChainComplex k B B).homologyπ n
        (hochschildCommAntisymmetrizedCycle k (b * algebraMap A B a₀) (algebraMap A B ∘ a)) := by
  rw [← formsToHochschildCommHomology_smul_ιMulti,
    hochschildCommHomologyBaseChange_tmul_formsToHochschildCommHomology, ← DeRham.elementary_def,
    DeRham.pullback_elementary, DeRham.elementary_def, smul_smul,
    formsToHochschildCommHomology_smul_ιMulti, IsScalarTower.coe_toAlgHom']

variable [Algebra.WeaklyEtale A B]

variable (k A B) in
/-- The common-universe case of `KaehlerDifferential.mapBaseChange_bijective_of_weaklyEtale`. This is
the base change of Hochschild homology in degree one, where `HH₁` is the module of differentials. -/
private theorem mapBaseChange_bijective_of_weaklyEtale_aux :
    Bijective (KaehlerDifferential.mapBaseChange k A B) := by
  have h : ⇑(KaehlerDifferential.mapBaseChange k A B) = hochschildCommHomologyOneEquiv k B ∘
      hochschildCommHomologyBaseChange k A B 1 ∘
        ((hochschildCommHomologyOneEquiv k A).symm.baseChange A B _ _) := by
    funext x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [comp_apply, map_add] at hx hy ⊢; rw [hx, hy]
    | tmul b ω =>
      rw [KaehlerDifferential.mapBaseChange_tmul,
        ← KaehlerDifferential.mapSemilinear_toAlgHom_apply]
      simp [hochschildCommHomologyOneEquiv_symm_apply, DeRham.oneEquiv_pullback]
  rw [h]
  exact (hochschildCommHomologyOneEquiv k B).bijective.comp
    ((hochschildCommHomologyBaseChange_bijective k A B 1).comp (LinearEquiv.bijective _))

section Forms

open _root_.KaehlerDifferential

/-- Let `A' → B'` map to `A → B` over `k`, with `A` and `B` formally étale over `A'` and `B'`. If the
differentials of `B'` over `k` are the base change of those of `A'`, the differentials of `B` are
the base change of those of `A`. This is used for the change of universe in
`KaehlerDifferential.mapBaseChange_bijective_of_weaklyEtale`, and stated for general rings to keep
the instances on `ULift` out of the proof. -/
private theorem isBaseChange_map_of_formallyEtale {k A' B' A B : Type*} [CommRing k] [CommRing A']
    [CommRing B'] [CommRing A] [CommRing B] [Algebra k A'] [Algebra k B'] [Algebra k A]
    [Algebra k B] [Algebra A' B'] [Algebra A B] [Algebra A' A] [Algebra B' B] [Algebra A' B]
    [IsScalarTower k A' B'] [IsScalarTower k A B] [IsScalarTower k A' A] [IsScalarTower k B' B]
    [IsScalarTower A' A B] [IsScalarTower A' B' B] [Algebra.FormallyEtale A' A]
    [Algebra.FormallyEtale B' B] (h : Bijective (mapBaseChange k A' B')) :
    IsBaseChange B (map k k A B) := by
  have h' : IsBaseChange B' (map k k A' B') := .of_equiv (.ofBijective _ h) (by simp)
  have := IsScalarTower.to₁₂₄ k A' A B
  have e : (map k k A B).restrictScalars A' ∘ₗ map k k A' A =
      (map k k B' B).restrictScalars A' ∘ₗ map k k A' B' :=
    Derivation.liftKaehlerDifferential_unique _ _ <| by
      ext
      simp [← IsScalarTower.algebraMap_apply]
  refine (isBaseChange_of_formallyEtale k A' A).of_comp ?_
  rw [e]
  exact h'.comp (isBaseChange_of_formallyEtale k B' B)

variable (k : Type u) (A : Type v) (B : Type w) [CommRing k] [CommRing A] [CommRing B] [Algebra k A]
  [Algebra k B] [Algebra A B] [IsScalarTower k A B] [Algebra.WeaklyEtale A B]

attribute [local instance] ULift.algebra' in
/-- **Kähler differentials along a weakly étale algebra**: for `B` weakly étale over `A`, the
differentials of `B` over `k` are the base change of those of `A`. For `B` formally étale over `A`
this is Mathlib's `KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale`. -/
theorem _root_.KaehlerDifferential.mapBaseChange_bijective_of_weaklyEtale :
    Bijective (mapBaseChange k A B) := by
  -- Lift the three rings to a common universe, where Hochschild homology is available.
  have : Algebra.WeaklyEtale (ULift.{max u v w} A) (ULift.{max u v w} B) :=
    Algebra.WeaklyEtale.ulift_iff.2 inferInstance
  have : Algebra.Etale (ULift.{max u v w} k) k :=
    RingHom.etale_algebraMap.1 (.of_bijective ULift.down_bijective)
  have : Algebra.Etale (ULift.{max u v w} A) A :=
    RingHom.etale_algebraMap.1 (.of_bijective ULift.down_bijective)
  have : Algebra.Etale (ULift.{max u v w} B) B :=
    RingHom.etale_algebraMap.1 (.of_bijective ULift.down_bijective)
  have h : IsBaseChange B (map (ULift.{max u v w} k) (ULift.{max u v w} k) A B) :=
    isBaseChange_map_of_formallyEtale (mapBaseChange_bijective_of_weaklyEtale_aux
      (ULift.{max u v w} k) (ULift.{max u v w} A) (ULift.{max u v w} B))
  -- The differentials over the lift of `k` are those over `k`.
  have h : IsBaseChange B (map k k A B) :=
    (IsBaseChange.iff_of_equiv_comm (equivOfFormallyUnramifiedBase (ULift.{max u v w} k) k A)
      (equivOfFormallyUnramifiedBase (ULift.{max u v w} k) k B) (by ext; simp)).1 h
  convert h.equiv.bijective using 1
  exact congrArg DFunLike.coe (kaehlerBaseChange_linearMap_ext (L₂ := h.equiv.toLinearMap)
    fun a ↦ by simp [IsBaseChange.equiv_tmul])

/-- **Differential forms along a weakly étale algebra**: for `B` weakly étale over `A`, pullback
`Ωⁿ_(A/k) → Ωⁿ_(B/k)` exhibits `Ωⁿ_(B/k)` as the base change of `Ωⁿ_(A/k)` along `A → B`. For `B`
formally étale over `A` this is `TauCeti.DeRham.isBaseChange_pullbackTowerLinear`. -/
theorem DeRham.isBaseChange_pullbackTowerLinear_of_weaklyEtale (n : ℕ) :
    IsBaseChange B (DeRham.pullbackTowerLinear k A B n) :=
  DeRham.isBaseChange_pullbackTowerLinear_of_bijective
    (mapBaseChange_bijective_of_weaklyEtale k A B) n

end Forms

/-- If `B` is weakly étale over `A`, for instance étale or a localization, the antisymmetrization
map of `B` is bijective exactly when the base change to `B` of the antisymmetrization map of `A`
is. -/
theorem formsToHochschildCommHomology_bijective_iff_baseChange :
    Bijective (formsToHochschildCommHomology k B n) ↔
      Bijective ((formsToHochschildCommHomology k A n).baseChange B) := by
  have hω := DeRham.isBaseChange_pullbackTowerLinear_of_weaklyEtale k A B n
  have h : formsToHochschildCommHomology k B n ∘ hω.equiv =
      hochschildCommHomologyBaseChange k A B n ∘
        (formsToHochschildCommHomology k A n).baseChange B := by
    funext x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [comp_apply, map_add] at hx hy ⊢; rw [hx, hy]
    | tmul b ω => simp [IsBaseChange.equiv_tmul]
  rw [← Bijective.of_comp_iff' (hochschildCommHomologyBaseChange_bijective k A B n), ← h,
    Bijective.of_comp_iff _ hω.equiv.bijective]

/-- **Étale transfer**: if the antisymmetrization map of `A` is bijective in degree `n`, so is that
of every weakly étale `A`-algebra `B`, in particular of every étale one. -/
theorem formsToHochschildCommHomology_bijective_of_weaklyEtale
    (h : Bijective (formsToHochschildCommHomology k A n)) :
    Bijective (formsToHochschildCommHomology k B n) :=
  formsToHochschildCommHomology_bijective_iff_baseChange.2
    ((LinearEquiv.ofBijective _ h).baseChange A B _ _).bijective

end TauCeti
