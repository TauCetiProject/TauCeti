/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Kronecker
public import TauCeti.RingTheory.CyclicCohomology.ExactSequence
public import TauCeti.RingTheory.CyclicCohomology.PrecyclicBar.CochainDuality

/-!
# The evaluation pairing of cyclic cohomology with cyclic homology

Let `A` be a possibly nonunital algebra over a commutative ring `R`, and let `M` be an `R`-module.
Evaluating cochains on chains gives `R`-linear maps

`H^m(Tot) → Hom_R(HC_m(A), M)`, `HH^m(A, Hom_R(A, M)) → Hom_R(HH_m(A), M)`,

where `H^m(Tot)` is the cohomology of the cyclic bicomplex of cochains, `HC_m(A)` is the homology of
the cyclic complex `CC` of the mixed cone of the precyclic bar construction of `A`, and `HH_m(A)` is
the homology of its Hochschild complex. Both are the Kronecker maps of the chain complexes, through
the identifications of cochains with morphisms out of chains of
`TauCeti.RingTheory.CyclicCohomology.PrecyclicBar.CochainDuality`. They are bijective if `M` is an
injective `R`-module.

These maps carry the SBI sequence of cochains to the transpose of Connes' sequence of chains: the
cochain maps `S`, `I` and `B` are the transposes of the chain maps `S`, `I` and `B`, with no signs
or factors. For `S` and `I` this holds for nonunital algebras. The map `B` on Hochschild cochains
uses the unit of `A`, and the unit also identifies `HH_m(A)` with the homology of the mixed cone.

Here `S` is the shift of the columns of the bicomplex. Over `ℚ` it differs by a nonzero rational
factor from Connes' periodicity operator on the cohomology of cyclic cochains.

## Main definitions

* `TauCeti.precyclicBar.cyclicEvaluation`: the evaluation of `H^m(Tot)` on cyclic homology.
* `TauCeti.precyclicBar.hochschildEvaluation`: the evaluation of Hochschild cohomology on Hochschild
  homology.

## Main results

* `TauCeti.precyclicBar.homologyπ_cyclicEvaluation_cyclicTotalHomologyMk`,
  `TauCeti.precyclicBar.homologyπ_hochschildEvaluation_mk`: the values on classes.
* `TauCeti.precyclicBar.cyclicEvaluation_bijective`,
  `TauCeti.precyclicBar.hochschildEvaluation_bijective`: both are bijective for injective `M`.
* `TauCeti.precyclicBar.cyclicEvaluation_naturality`,
  `TauCeti.precyclicBar.hochschildEvaluation_naturality`: naturality in the algebra.
* `TauCeti.precyclicBar.cyclicHomologyS_cyclicEvaluation`,
  `TauCeti.precyclicBar.hochschildHomologyToMixedCone_cyclicEvaluation`,
  `TauCeti.precyclicBar.cyclicHomologyB_hochschildEvaluation`: compatibility with `S`, `I` and `B`.

## References

* A. Connes, *Noncommutative Geometry*, Chapter III, §1.
* J.-L. Loday, *Cyclic Homology*, 2nd ed., Springer, 1998, §2.4.
-/

public section

noncomputable section

open CategoryTheory Limits PiTensorProduct HomologicalComplex
open ComplexShape (embeddingUpNat)

namespace TauCeti

universe u v

namespace precyclicBar

section NonUnital

variable {R : Type u} [CommRing R] {A : Type v} [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] {M : ModuleCat.{max u v} R}

/-! ### Cyclic cohomology and cyclic homology -/

variable (R A M) in
/-- The evaluation pairing of the cohomology of the cyclic bicomplex of cochains with cyclic
homology, as an `R`-linear map `H^m(Tot) → Hom_R(HC_m(A), M)`. The degree of the chains is an
integer `n` with `m = n`. -/
def cyclicEvaluation {m : ℕ} {n : ℤ} (h : (m : ℤ) = n) :
    (cyclicTotalComplex R A M).homology m →ₗ[R]
      ((precyclicBar R A).mixedCone.cyclic.homology n ⟶ M) :=
  ChainComplex.kronecker R (precyclicBar R A).mixedCone.cyclic M n ∘ₗ
    (((cyclicTotalComplex R A M).extendHomologyIso embeddingUpNat h).symm ≪≫
      homologyMapIso (cyclicTotalComplexExtendIsoLinearYonedaObj R A M) n).toLinearEquiv.toLinearMap

/-- The evaluation pairing is the Kronecker map after the identification of cochains with the dual
of the cyclic complex. -/
private lemma cyclicEvaluation_apply {m : ℕ} {n : ℤ} (h : (m : ℤ) = n)
    (c : (cyclicTotalComplex R A M).homology m) :
    cyclicEvaluation R A M h c =
      ChainComplex.kronecker R (precyclicBar R A).mixedCone.cyclic M n
        (homologyMap (cyclicTotalComplexExtendIsoLinearYonedaObj R A M).hom n
          (((cyclicTotalComplex R A M).extendHomologyIso embeddingUpNat h).inv c)) := by
  simp [cyclicEvaluation]

/-- The evaluation of the class of a total cocycle `x` on the class of a cycle is the value of `x`
on that cycle. -/
@[reassoc (attr := simp)]
theorem homologyπ_cyclicEvaluation_cyclicTotalHomologyMk {m : ℕ} {n : ℤ} (h : (m : ℤ) = n)
    (x : LinearMap.ker (cyclicTotalDifferential R A M m)) :
    (precyclicBar R A).mixedCone.cyclic.homologyπ n ≫
        cyclicEvaluation R A M h (cyclicTotalHomologyMk R A M m x) =
      (precyclicBar R A).mixedCone.cyclic.iCycles n ≫ totalDesc R A M h x.val := by
  obtain ⟨z, hz⟩ : ∃ z : (cyclicTotalComplex R A M).cycles m,
      (cyclicTotalComplexXIso R A M m).hom ((cyclicTotalComplex R A M).iCycles m z) = x.val :=
    ⟨(cyclicTotalComplex R A M).moduleCatCyclesMk _ (m + 1) (CochainComplex.next ℕ m)
      ((mem_ker_cyclicTotalDifferential_iff R A M m x.val).1 x.property), by simp⟩
  rw [cyclicTotalHomologyMk_eq_homologyπ x z hz]
  have hπ := ConcreteCategory.congr_hom
    ((cyclicTotalComplex R A M).homologyπ_extendHomologyIso_inv embeddingUpNat h) z
  have hi := ConcreteCategory.congr_hom
    ((cyclicTotalComplex R A M).extendCyclesIso_inv_iCycles embeddingUpNat h) z
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at hπ hi
  rw [cyclicEvaluation_apply, hπ, ChainComplex.homologyπ_kronecker_homologyMap, hi,
    cyclicTotalComplexExtendIsoLinearYonedaObj_hom_f R A M h,
    ModuleCat.comp_apply, ModuleCat.comp_apply, Iso.inv_hom_id_apply, hz,
    LinearEquiv.toModuleIso_hom]
  -- `rw` cannot see the term of the dual complex as the module of morphisms to `M`.
  exact congrArg (_ ≫ ·) (ModuleCat.ofHom_apply _ _)

/-- **Duality of cyclic cohomology and cyclic homology.** If `M` is injective, the evaluation
pairing identifies `H^m(Tot)` with `Hom_R(HC_m(A), M)`. -/
theorem cyclicEvaluation_bijective [Injective M] {m : ℕ} {n : ℤ} (h : (m : ℤ) = n) :
    Function.Bijective (cyclicEvaluation R A M h) :=
  (ChainComplex.kronecker_bijective n).comp (LinearEquiv.bijective _)

/-- **Evaluation is compatible with `S`**: the map `S : H^m(Tot) → H^(m+2)(Tot)` is the transpose of
`S : HC_(m+2)(A) → HC_m(A)`. -/
theorem cyclicHomologyS_cyclicEvaluation {m : ℕ} {n : ℤ} (h : (m : ℤ) = n - 2)
    (c : (cyclicTotalComplex R A M).homology m) :
    (precyclicBar R A).mixedCone.cyclicHomologyS n ≫ cyclicEvaluation R A M h c =
      cyclicEvaluation R A M (m := m + 2) (by omega)
        (cyclicTotalHomologyPeriodicity R A M m c) := by
  obtain ⟨x, rfl⟩ := cyclicTotalHomologyMk_surjective m c
  rw [← cancel_epi ((precyclicBar R A).mixedCone.cyclic.homologyπ n),
    cyclicTotalHomologyPeriodicity_cyclicTotalHomologyMk,
    homologyπ_cyclicEvaluation_cyclicTotalHomologyMk,
    MixedComplex.homologyπ_cyclicHomologyS_assoc,
    homologyπ_cyclicEvaluation_cyclicTotalHomologyMk, ← cyclicS_f_totalDesc h]
  -- The term of degree `n` of `CC[2]` is by definition that of degree `n - 2` of `CC`.
  exact (liftCycles_i_assoc ..).trans (Category.assoc ..)

/-! ### Naturality -/

section Naturality

variable {B : Type v} [NonUnitalRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
  {f : precyclicBar R A ⟶ precyclicBar R B}
  {g : ∀ q : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin (q + 1) ↦ B) M →ₗ[R]
    MultilinearMap (RingHom.id R) (fun _ : Fin (q + 1) ↦ A) M}

/-- **Naturality of the evaluation pairing.** For a morphism `f` of precyclic bar constructions and
its transpose `g` on cochains, the map induced by `g` on `H^m(Tot)` is the transpose of the map
induced by `f` on cyclic homology. A homomorphism of nonunital algebras gives the morphism
`precyclicBarMap`, whose transpose is the pullback of cochains by `precyclicBarMap_app_comp_desc`.
-/
theorem cyclicEvaluation_naturality (hf : ∀ q φ, f.app q ≫ desc φ = desc (g q φ)) {m : ℕ} {n : ℤ}
    (h : (m : ℤ) = n) (c : (cyclicTotalComplex R B M).homology m) :
    homologyMap (MixedComplex.cyclicMap (PrecyclicObject.mixedConeMap f)) n ≫
        cyclicEvaluation R B M h c =
      cyclicEvaluation R A M h (cyclicTotalHomologyMapRows g (apply_cyclicBicomplexHorizontal hf)
        (apply_cyclicBicomplexVertical hf) m c) := by
  obtain ⟨x, rfl⟩ := cyclicTotalHomologyMk_surjective m c
  have hx : (MixedComplex.cyclicMap (PrecyclicObject.mixedConeMap f)).f n ≫
      totalDesc R B M h x.val = totalDesc R A M h (cyclicTotalCochainsMapRows g m x.val) := by
    refine PrecyclicObject.cyclic_mixedCone_hom_ext fun p q hpq ↦ ?_
    simp [hf]
  rw [← cancel_epi ((precyclicBar R A).mixedCone.cyclic.homologyπ n)]
  simp [hx]

end Naturality

/-! ### Hochschild cohomology and Hochschild homology -/

variable (R A M) in
/-- The evaluation pairing of Hochschild cohomology with Hochschild homology, as an `R`-linear map
`HH^m(A, Hom_R(A, M)) → Hom_R(HH_m(A), M)`. Here `HH_m(A)` is the homology of the Hochschild complex
`(A^{⊗(m+1)}, b)`, which for nonunital `A` need not agree with the homology of the mixed cone. -/
def hochschildEvaluation (m : ℕ) :
    hochschildCohomology R A M m →ₗ[R] ((precyclicBar R A).hochschildComplex.homology m ⟶ M) :=
  ChainComplex.kronecker R (precyclicBar R A).hochschildComplex M m ∘ₗ
    (homologyMapIso (hochschildCochainComplexIsoLinearYonedaObj R A M) m).toLinearEquiv.toLinearMap

/-- The evaluation pairing is the Kronecker map after the identification of cochains with the dual
of the Hochschild complex. -/
private lemma hochschildEvaluation_apply {m : ℕ} (c : hochschildCohomology R A M m) :
    hochschildEvaluation R A M m c =
      ChainComplex.kronecker R (precyclicBar R A).hochschildComplex M m
        (homologyMap (hochschildCochainComplexIsoLinearYonedaObj R A M).hom m c) := by
  simp [hochschildEvaluation]

/-- The evaluation of the class of a Hochschild cocycle `φ` on the class of a cycle is the value of
`φ` on that cycle. -/
@[reassoc (attr := simp)]
theorem homologyπ_hochschildEvaluation_mk {m : ℕ} (φ : hochschildCocycles R A M m) :
    (precyclicBar R A).hochschildComplex.homologyπ m ≫
        hochschildEvaluation R A M m (hochschildCohomology.mk R A M m φ) =
      (precyclicBar R A).hochschildComplex.iCycles m ≫ desc φ.val := by
  let K := hochschildCochainComplex R A M
  obtain ⟨z, hz⟩ : ∃ z : K.cycles m,
      (hochschildCochainComplexXIso R A M m).hom (K.iCycles m z) = φ.val :=
    ⟨K.moduleCatCyclesMk ((hochschildCochainComplexXIso R A M m).inv φ.val) (m + 1)
      (CochainComplex.next ℕ m) ((K.moduleCat_d_inv_eq_zero_iff (hochschildCoboundary R A M)
        (hochschildCochainComplex_d R A M) φ.val).2 (mem_hochschildCocycles_iff.1 φ.property)),
      by simp [K]⟩
  rw [hochschildCohomology.mk_eq_homologyπ R A M φ z hz, hochschildEvaluation_apply,
    ChainComplex.homologyπ_kronecker_homologyMap, hochschildCochainComplexIsoLinearYonedaObj_hom_f,
    ModuleCat.comp_apply, hz, LinearEquiv.toModuleIso_hom]
  -- `rw` cannot see the term of the dual complex as the module of morphisms to `M`.
  exact congrArg (_ ≫ ·) (ModuleCat.ofHom_apply _ _)

/-- **Duality of Hochschild cohomology and Hochschild homology.** If `M` is injective, the
evaluation pairing identifies `HH^m(A, Hom_R(A, M))` with `Hom_R(HH_m(A), M)`. -/
theorem hochschildEvaluation_bijective [Injective M] (m : ℕ) :
    Function.Bijective (hochschildEvaluation R A M m) :=
  (ChainComplex.kronecker_bijective m).comp (LinearEquiv.bijective _)

/-- **Naturality of the evaluation pairing of Hochschild cohomology.** Let `f` be a morphism of
precyclic bar constructions. If its transpose sends the cocycle `φ` to the cocycle `ψ`, then the
evaluation of the class of `ψ` is that of the class of `φ` after the map induced by `f`. -/
theorem hochschildEvaluation_naturality {B : Type v} [NonUnitalRing B] [Module R B]
    [IsScalarTower R B B] [SMulCommClass R B B] (f : precyclicBar R A ⟶ precyclicBar R B) {m : ℕ}
    {φ : hochschildCocycles R B M m} {ψ : hochschildCocycles R A M m}
    (h : f.app m ≫ desc φ.val = desc ψ.val) :
    homologyMap (PrecyclicObject.hochschildComplexMap f) m ≫
        hochschildEvaluation R B M m (hochschildCohomology.mk R B M m φ) =
      hochschildEvaluation R A M m (hochschildCohomology.mk R A M m ψ) := by
  rw [← cancel_epi ((precyclicBar R A).hochschildComplex.homologyπ m)]
  simp [h]

/-- **Evaluation is compatible with `I`**: the map `I : H^m(Tot) → HH^m(A, Hom_R(A, M))` is the
transpose of `I : HH_m(A) → HC_m(A)`, the map induced by the inclusion of the Hochschild complex as
column zero of the cyclic bicomplex. -/
theorem hochschildHomologyToMixedCone_cyclicEvaluation {m : ℕ} {n : ℤ} (h : (m : ℤ) = n)
    (c : (cyclicTotalComplex R A M).homology m) :
    (precyclicBar R A).hochschildHomologyToMixedCone h ≫
        homologyMap (precyclicBar R A).mixedCone.toCyclic n ≫ cyclicEvaluation R A M h c =
      hochschildEvaluation R A M m (homologyMap (cyclicTotalComplexToHochschild R A M) m c) := by
  subst h
  obtain ⟨x, rfl⟩ := cyclicTotalHomologyMk_surjective m c
  rw [← cancel_epi ((precyclicBar R A).hochschildComplex.homologyπ m),
    homologyMap_cyclicTotalComplexToHochschild_cyclicTotalHomologyMk]
  simp [-MixedComplex.toCyclic_f, PrecyclicObject.inHochschild_toCyclic_f_assoc]

end NonUnital

/-! ### Connes' operator for a unital algebra -/

section Unital

variable {R : Type u} [CommRing R] {A : Type v} [Ring A] [Algebra R A] {M : ModuleCat.{max u v} R}

/-- **Evaluation is compatible with `B`**: for a unital algebra, the map
`B : HH^(m+1)(A, Hom_R(A, M)) → H^m(Tot)` is the transpose of `B : HC_m(A) → HH_(m+1)(A)`, the
connecting map of Connes' sequence for the mixed cone, followed by the identification of the
homology of the mixed cone with Hochschild homology. -/
theorem cyclicHomologyB_hochschildEvaluation {m : ℕ} {n : ℤ} (h : (m : ℤ) = n - 2)
    (c : hochschildCohomology R A M (m + 1)) :
    (precyclicBar R A).mixedCone.cyclicHomologyB n ≫
        (PrecyclicObject.mixedConeHomologyIso (n := m + 1) (barContraction R A) (by omega)).hom ≫
          hochschildEvaluation R A M (m + 1) c =
      cyclicEvaluation R A M h (cyclicTotalHomologyConnesB R A M m c) := by
  obtain ⟨φ, rfl⟩ := hochschildCohomology.mk_surjective R A M (m + 1) c
  have hB := (precyclicBar R A).mixedCone.liftCycles_homologyπ_cyclicHomologyB
    ((precyclicBar R A).mixedCone.cyclic.iCycles (n - 2)) (by simp)
  rw [liftCycles_iCycles, Category.id_comp] at hB
  rw [← cancel_epi ((precyclicBar R A).mixedCone.cyclic.homologyπ (n - 2)), reassoc_of% hB,
    cyclicTotalHomologyConnesB_mk]
  simp [PrecyclicObject.mixedConeHomologyIso_hom,
    ← cyclicπZero_B_mixedConeToHochschild_f_desc h (k := n - 1) (by omega) φ.val]

end Unital

end precyclicBar

end TauCeti
