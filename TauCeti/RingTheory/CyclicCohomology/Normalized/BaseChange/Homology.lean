/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.MixedComplex.Functor.Cyclic
public import TauCeti.Algebra.Homology.ModuleCat.BaseChange.Canonical
public import TauCeti.RingTheory.CyclicCohomology.Normalized.BaseChange.Basic
import TauCeti.Algebra.Homology.ModuleCat.BaseChange.Comparison
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Flat base change for Hochschild and cyclic homology

Let `R → S` be a homomorphism of commutative rings and `A` an `R`-algebra. The base change of the
normalized Hochschild mixed complex induces comparison maps

`S ⊗[R] HH_n(A/R) → HH_n(S ⊗[R] A / S)` and `S ⊗[R] HC_n(A/R) → HC_n(S ⊗[R] A / S)`

with no flatness hypothesis. They are natural in `A` and compatible with the map
`I : HH_n → HC_n`, and the map on `HH_n` commutes with Connes' operator `B : HH_n → HH_{n+1}`. If
`S` is flat over `R` they are bijective. Flatness cannot be dropped: for `R = ℤ`, `S = ℤ/2` and
`A = ℤ[x]/(x²)`, the groups `HH_1` and `HC_1` of `A` have `2`-torsion, so by the universal
coefficient theorem the maps for `n = 2` are not surjective.

The universe of `S` is assumed to contain that of `R`. The statements on the cyclic complex and on
`HC_n` assume moreover that the universes of `R` and `A` together contain that of `S`. Extension
of scalars then preserves coproducts by Mathlib's adjunction `ModuleCat.extendRestrictScalarsAdj`,
which has this restriction.

Here `HH_n` is the homology of the normalized Hochschild complex, which is the Hochschild homology
of `A` with coefficients in `A` by `TauCeti.hochschildHomologySelfIso`. No hypothesis is made on
`A`; if `A` is not flat over `R` this is not the derived (Shukla) version of Hochschild homology.

For negative and periodic cyclic homology, which need a finiteness condition on `S`, see
`TauCeti.RingTheory.CyclicCohomology.Normalized.BaseChange.ProductTotalization`.

## Main definitions

* `TauCeti.normalizedHochschildChains.homologyBaseChange`: the comparison map for `HH_n`.
* `TauCeti.normalizedHochschildChains.homologyBaseChangeEquiv`: it is an equivalence for flat `S`.
* `TauCeti.normalizedHochschildChains.cyclicBaseChangeIso`: the cyclic complex commutes with
  extension of scalars.
* `TauCeti.normalizedHochschildChains.cyclicHomologyBaseChange`: the comparison map for `HC_n`.
* `TauCeti.normalizedHochschildChains.cyclicHomologyBaseChangeEquiv`: it is an equivalence for
  flat `S`.

## Main results

* `TauCeti.normalizedHochschildChains.homologyBaseChange_tmul_homologyπ_of_chain`: the comparison
  map is computed by `baseChangeEquiv` on representing cycles.
* `TauCeti.normalizedHochschildChains.homologyBaseChange_comp_baseChange_homologyB`: it commutes
  with Connes' operator.
* `TauCeti.normalizedHochschildChains.homologyBaseChange_comp_baseChange_homologyMap`,
  `TauCeti.normalizedHochschildChains.cyclicHomologyBaseChange_comp_baseChange_homologyMap`:
  naturality in the algebra.
* `TauCeti.normalizedHochschildChains.homologyBaseChange_bijective`,
  `TauCeti.normalizedHochschildChains.cyclicHomologyBaseChange_bijective`: **flat base change**.
* `TauCeti.normalizedHochschildChains.cyclicHomologyBaseChange_comp_baseChange_toCyclic`: the two
  comparison maps are compatible with `I`.

## References

* J.-L. Loday, *Cyclic Homology*, §1.1 and §2.1.
-/

public section

noncomputable section

open CategoryTheory TensorProduct

namespace TauCeti.normalizedHochschildChains

universe u v w

variable (R : Type u) (S : Type max u v) (A : Type w) [CommRing R] [CommRing S] [Algebra R S]
  [Ring A] [Algebra R A]

section Hochschild

/-- **The base change map on normalized Hochschild homology**
`S ⊗[R] HH_n(A/R) → HH_n(S ⊗[R] A / S)`, with no flatness hypothesis. -/
def homologyBaseChange (n : ℕ) :
    S ⊗[R] (chainComplex R A).homology n →ₗ[S] (chainComplex S (S ⊗[R] A)).homology n :=
  (HomologicalComplex.homologyMap (chainComplexBaseChangeIso R S A).hom n).hom ∘ₗ
    (chainComplex R A).homologyBaseChange rfl rfl S

/-- `homologyBaseChange` is the canonical base change map on the homology of the normalized
Hochschild complex, followed by the map induced by `chainComplexBaseChangeIso`. -/
theorem homologyBaseChange_def (n : ℕ) :
    homologyBaseChange R S A n =
      (HomologicalComplex.homologyMap (chainComplexBaseChangeIso R S A).hom n).hom ∘ₗ
        (chainComplex R A).homologyBaseChange rfl rfl S :=
  (rfl)

/-- The image of the class of a cycle `z` under the base change map is the class of a cycle whose
underlying chain is the base change of that of `z`. -/
private theorem exists_homologyBaseChange_tmul_homologyπ {n : ℕ} (s : S)
    (z : (chainComplex R A).cycles n) :
    ∃ w : (chainComplex S (S ⊗[R] A)).cycles n,
      homologyBaseChange R S A n (s ⊗ₜ (chainComplex R A).homologyπ n z) =
        (chainComplex S (S ⊗[R] A)).homologyπ n w ∧
      (chainComplexXIso S (S ⊗[R] A) n).hom ((chainComplex S (S ⊗[R] A)).iCycles n w) =
        baseChangeEquiv R S A n
          (s ⊗ₜ (chainComplexXIso R A n).hom ((chainComplex R A).iCycles n z)) := by
  let y := (chainComplex R A).moduleCatCyclesToKer n ((ComplexShape.down ℕ).next n) z
  have hz : (chainComplex R A).homologyπ n z =
      (chainComplex R A).moduleCatKerHomologyClass rfl y :=
    ((chainComplex R A).moduleCatKerHomologyClass_moduleCatCyclesToKer rfl z).symm
  refine ⟨(chainComplex S (S ⊗[R] A)).moduleCatCyclesMk _ _ rfl
      ((chainComplexBaseChangeIso R S A).hom.d_apply_eq_zero_of_d_apply_eq_zero n _ _
        ((chainComplex R A).extendScalarsTmulCycle S s y).property), ?_, ?_⟩
  · rw [hz, homologyBaseChange_def, LinearMap.comp_apply,
      HomologicalComplex.homologyBaseChange_tmul_moduleCatKerHomologyClass]
    exact (HomologicalComplex.homologyMap_moduleCatKerHomologyClass rfl _ _).trans
      (HomologicalComplex.moduleCatKerHomologyClass_apply ..)
  · rw [HomologicalComplex.iCycles_moduleCatCyclesMk, chainComplexBaseChangeIso_hom_f,
      HomologicalComplex.extendScalarsTmulCycle_val,
      chainComplexXIso_hom_chainComplexXBaseChangeIso_hom_apply,
      HomologicalComplex.coe_moduleCatCyclesToKer]

variable {R S A} in
/-- The base change map on normalized Hochschild homology is computed by `baseChangeEquiv` on any
representing cycles. -/
theorem homologyBaseChange_tmul_homologyπ_of_chain {n : ℕ} {s : S}
    {z : (chainComplex R A).cycles n} {w : (chainComplex S (S ⊗[R] A)).cycles n}
    (h : (chainComplexXIso S (S ⊗[R] A) n).hom ((chainComplex S (S ⊗[R] A)).iCycles n w) =
      baseChangeEquiv R S A n
        (s ⊗ₜ (chainComplexXIso R A n).hom ((chainComplex R A).iCycles n z))) :
    homologyBaseChange R S A n (s ⊗ₜ (chainComplex R A).homologyπ n z) =
      (chainComplex S (S ⊗[R] A)).homologyπ n w := by
  obtain ⟨w', hw', h'⟩ := exists_homologyBaseChange_tmul_homologyπ R S A s z
  rw [hw', cycles_ext S (S ⊗[R] A) (h'.trans h.symm)]

/-- The base change map on normalized Hochschild homology commutes with Connes' operator. -/
theorem homologyBaseChange_comp_baseChange_homologyB (n : ℕ) :
    homologyBaseChange R S A (n + 1) ∘ₗ (homologyB R A n).baseChange S =
      homologyB S (S ⊗[R] A) n ∘ₗ homologyBaseChange R S A n := by
  refine LinearMap.ext_one_tmul fun x ↦ ?_
  obtain ⟨z, rfl⟩ := (chainComplex R A).moduleCat_homologyπ_surjective n x
  obtain ⟨w, hw, hw'⟩ := exists_homologyBaseChange_tmul_homologyπ R S A 1 z
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul, hw,
    homologyB_homologyπ, homologyB_homologyπ]
  refine homologyBaseChange_tmul_homologyπ_of_chain ?_
  rw [iCycles_cyclesB, iCycles_cyclesB, hw']
  exact LinearMap.congr_fun (B_comp_baseChangeEquiv R S A n) _

variable {R A} in
/-- The base change map on normalized Hochschild homology is natural in the algebra. -/
theorem homologyBaseChange_comp_baseChange_homologyMap {A' : Type w} [Ring A'] [Algebra R A']
    (f : A →ₐ[R] A') (n : ℕ) :
    homologyBaseChange R S A' n ∘ₗ (homologyMap f n).baseChange S =
      homologyMap (Algebra.TensorProduct.map (AlgHom.id S S) f) n ∘ₗ
        homologyBaseChange R S A n := by
  rw [homologyBaseChange_def, homologyBaseChange_def, ← hom_homologyMap_chainMap,
    ← hom_homologyMap_chainMap]
  exact (chainComplex R A).homologyMap_comp_homologyBaseChange_naturality rfl rfl S
    (chainComplexBaseChangeIso_hom_naturality S f)

/-- **Flat base change for normalized Hochschild homology**: if `S` is flat over `R`, the map
`S ⊗[R] HH_n(A/R) → HH_n(S ⊗[R] A / S)` is bijective. -/
theorem homologyBaseChange_bijective [Module.Flat R S] (n : ℕ) :
    Function.Bijective (homologyBaseChange R S A n) :=
  (ConcreteCategory.bijective_of_isIso
      (HomologicalComplex.homologyMap (chainComplexBaseChangeIso R S A).hom n)).comp
    ((chainComplex R A).homologyBaseChange_bijective_of_flat rfl rfl S)

/-- **Flat base change for normalized Hochschild homology**, as a linear equivalence
`S ⊗[R] HH_n(A/R) ≃ HH_n(S ⊗[R] A / S)`. -/
def homologyBaseChangeEquiv [Module.Flat R S] (n : ℕ) :
    S ⊗[R] (chainComplex R A).homology n ≃ₗ[S] (chainComplex S (S ⊗[R] A)).homology n :=
  .ofBijective _ (homologyBaseChange_bijective R S A n)

/-- The equivalence `homologyBaseChangeEquiv` is the base change map. -/
@[simp]
theorem homologyBaseChangeEquiv_apply [Module.Flat R S] (n : ℕ)
    (x : S ⊗[R] (chainComplex R A).homology n) :
    homologyBaseChangeEquiv R S A n x = homologyBaseChange R S A n x :=
  (rfl)

open ComplexShape in
/-- In natural degrees, the base change map on the `b`-homology of the normalized Hochschild mixed
complex is the base change map on normalized Hochschild homology. -/
theorem homologyMap_mixedComplexBaseChangeIso_comp_homologyBaseChange (n : ℕ) {i : ℤ}
    (h : n = i) :
    (HomologicalComplex.homologyMap (mixedComplexBaseChangeIso R S A).hom.hom i).hom ∘ₗ
        (mixedComplex R A).complex.homologyBaseChange rfl rfl S ∘ₗ
        (mixedComplexHomologyIso R A n h).inv.hom.baseChange S =
      (mixedComplexHomologyIso S (S ⊗[R] A) n h).inv.hom ∘ₗ homologyBaseChange R S A n := by
  have h₁ := (chainComplex R A).homologyBaseChange_extend embeddingDownNatDownInt h rfl rfl rfl
    rfl S
  have h₂ : (HomologicalComplex.extendHomologyIso _ embeddingDownNatDownInt h).inv ≫
      HomologicalComplex.homologyMap (HomologicalComplex.extendMap
        (chainComplexBaseChangeIso R S A).hom embeddingDownNatDownInt) i =
      HomologicalComplex.homologyMap (chainComplexBaseChangeIso R S A).hom n ≫
        ((chainComplex S (S ⊗[R] A)).extendHomologyIso embeddingDownNatDownInt h).inv :=
    (CommSq.horiz_inv ⟨(HomologicalComplex.extendHomologyIso_hom_naturality
      (chainComplexBaseChangeIso R S A).hom embeddingDownNatDownInt h).symm⟩).w
  have h₃ := HomologicalComplex.homologyMap_comp
    (HomologicalComplex.mapExtendIso (ModuleCat.extendScalars (algebraMap R S))
      (chainComplex R A) embeddingDownNatDownInt).hom
    (HomologicalComplex.extendMap (chainComplexBaseChangeIso R S A).hom embeddingDownNatDownInt) i
  rw [homologyBaseChange_def, mixedComplexBaseChangeIso_hom_hom,
    mixedComplexHomologyIso_eq_extendHomologyIso, mixedComplexHomologyIso_eq_extendHomologyIso]
  -- `(mixedComplex R A).complex` is the extension by zero by definition (`mixedComplex_complex`)
  exact LinearMap.ext fun x ↦ (ConcreteCategory.congr_hom h₃ _).trans <|
    (congrArg _ (LinearMap.congr_fun h₁ x)).trans (ConcreteCategory.congr_hom h₂ _)

end Hochschild

section Cyclic

-- `A : Type (max v w)` puts the chain modules of `A` over `R`, which live in `Type (max u v w)`, in
-- a universe containing that of `S`, as `ModuleCat.extendRestrictScalarsAdj` requires; this
-- adjunction gives that extension of scalars preserves coproducts.
variable (R : Type u) (S : Type max u v) (A : Type max v w) [CommRing R] [CommRing S] [Algebra R S]
  [Ring A] [Algebra R A]

/-- **Base change of the cyclic complex**: extending the scalars of the cyclic complex of `A` along
`R → S` gives the cyclic complex of the `S`-algebra `S ⊗[R] A`. No flatness is needed, but the
universes of `R` and `A` together must contain that of `S`. -/
def cyclicBaseChangeIso :
    ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex _).obj
        (mixedComplex R A).cyclic ≅ (mixedComplex S (S ⊗[R] A)).cyclic :=
  (ModuleCat.extendScalars (algebraMap R S)).mapCyclicIso (mixedComplex R A) ≪≫
    (MixedComplex.cyclicFunctor _).mapIso (mixedComplexBaseChangeIso R S A)

/-- `cyclicBaseChangeIso` is the comparison of the cyclic complex with the functor `S ⊗[R] -`,
followed by the map induced by the base change of the mixed complex. -/
theorem cyclicBaseChangeIso_hom :
    (cyclicBaseChangeIso R S A).hom =
      ((ModuleCat.extendScalars (algebraMap R S)).mapCyclicIso (mixedComplex R A)).hom ≫
        MixedComplex.cyclicMap (mixedComplexBaseChangeIso R S A).hom :=
  (rfl)

/-- **The base change map on cyclic homology** `S ⊗[R] HC_n(A/R) → HC_n(S ⊗[R] A / S)`, with no
flatness hypothesis. The universes of `R` and `A` together must contain that of `S`. -/
def cyclicHomologyBaseChange (n : ℤ) :
    S ⊗[R] (mixedComplex R A).cyclic.homology n →ₗ[S]
      (mixedComplex S (S ⊗[R] A)).cyclic.homology n :=
  (HomologicalComplex.homologyMap (cyclicBaseChangeIso R S A).hom n).hom ∘ₗ
    (mixedComplex R A).cyclic.homologyBaseChange rfl rfl S

/-- `cyclicHomologyBaseChange` is the canonical base change map on the homology of the cyclic
complex, followed by the map induced by `cyclicBaseChangeIso`. -/
theorem cyclicHomologyBaseChange_def (n : ℤ) :
    cyclicHomologyBaseChange R S A n =
      (HomologicalComplex.homologyMap (cyclicBaseChangeIso R S A).hom n).hom ∘ₗ
        (mixedComplex R A).cyclic.homologyBaseChange rfl rfl S :=
  (rfl)

variable {R A} in
/-- The base change of the cyclic complex is natural in the algebra. -/
@[reassoc]
theorem cyclicBaseChangeIso_hom_naturality {A' : Type max v w} [Ring A'] [Algebra R A']
    (f : A →ₐ[R] A') :
    ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex _).map
        (MixedComplex.cyclicMap (mixedComplexMap f)) ≫ (cyclicBaseChangeIso R S A').hom =
      (cyclicBaseChangeIso R S A).hom ≫ MixedComplex.cyclicMap
        (mixedComplexMap (Algebra.TensorProduct.map (AlgHom.id S S) f)) := by
  rw [cyclicBaseChangeIso_hom, cyclicBaseChangeIso_hom, Functor.mapCyclicIso_hom_naturality_assoc,
    Category.assoc, ← MixedComplex.cyclicMap_comp, ← MixedComplex.cyclicMap_comp,
    mixedComplexBaseChangeIso_hom_naturality]

/-- The base change of the cyclic complex is compatible with the inclusions of the
`u ^ 0`-column. -/
@[reassoc]
theorem map_toCyclic_comp_cyclicBaseChangeIso_hom :
    ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex _).map
        (mixedComplex R A).toCyclic ≫ (cyclicBaseChangeIso R S A).hom =
      (mixedComplexBaseChangeIso R S A).hom.hom ≫ (mixedComplex S (S ⊗[R] A)).toCyclic := by
  rw [cyclicBaseChangeIso_hom, Functor.map_toCyclic_comp_mapCyclicIso_hom_assoc]
  -- the complex underlying `F.mapMixedComplex.obj M` is the image of that of `M` by definition
  -- (`Functor.mapMixedComplex_obj_complex`)
  exact (MixedComplex.toCyclic_naturality _).symm

variable {R A} in
/-- The base change map on cyclic homology is natural in the algebra. -/
theorem cyclicHomologyBaseChange_comp_baseChange_homologyMap {A' : Type max v w} [Ring A']
    [Algebra R A'] (f : A →ₐ[R] A') (n : ℤ) :
    cyclicHomologyBaseChange R S A' n ∘ₗ (HomologicalComplex.homologyMap
        (MixedComplex.cyclicMap (mixedComplexMap f)) n).hom.baseChange S =
      (HomologicalComplex.homologyMap (MixedComplex.cyclicMap
        (mixedComplexMap (Algebra.TensorProduct.map (AlgHom.id S S) f))) n).hom ∘ₗ
        cyclicHomologyBaseChange R S A n := by
  rw [cyclicHomologyBaseChange_def, cyclicHomologyBaseChange_def]
  exact (mixedComplex R A).cyclic.homologyMap_comp_homologyBaseChange_naturality rfl rfl S
    (cyclicBaseChangeIso_hom_naturality S f)

/-- The base change maps on normalized Hochschild homology and on cyclic homology are compatible
with the map `I : HH_n → HC_n` of Connes' `SBI` sequence. -/
theorem cyclicHomologyBaseChange_comp_baseChange_toCyclic (n : ℕ) {i : ℤ} (h : n = i) :
    cyclicHomologyBaseChange R S A i ∘ₗ ((mixedComplexHomologyIso R A n h).inv ≫
        HomologicalComplex.homologyMap (mixedComplex R A).toCyclic i).hom.baseChange S =
      ((mixedComplexHomologyIso S (S ⊗[R] A) n h).inv ≫
        HomologicalComplex.homologyMap (mixedComplex S (S ⊗[R] A)).toCyclic i).hom ∘ₗ
        homologyBaseChange R S A n := by
  have h₁ := (mixedComplex R A).complex.homologyMap_comp_homologyBaseChange_naturality (i := i)
    rfl rfl S (map_toCyclic_comp_cyclicBaseChangeIso_hom R S A)
  have h₂ := homologyMap_mixedComplexBaseChangeIso_comp_homologyBaseChange R S A n h
  rw [cyclicHomologyBaseChange_def, ModuleCat.hom_comp, ModuleCat.hom_comp,
    LinearMap.baseChange_comp]
  -- the complex underlying `F.mapMixedComplex.obj M` is the image of that of `M` by definition
  -- (`Functor.mapMixedComplex_obj_complex`), so `h₁` and `h₂` compose on elements
  exact LinearMap.ext fun x ↦ (LinearMap.congr_fun h₁ _).trans <|
    congrArg _ (LinearMap.congr_fun h₂ x)

/-- **Flat base change for cyclic homology**: if `S` is flat over `R`, the map
`S ⊗[R] HC_n(A/R) → HC_n(S ⊗[R] A / S)` is bijective. -/
theorem cyclicHomologyBaseChange_bijective [Module.Flat R S] (n : ℤ) :
    Function.Bijective (cyclicHomologyBaseChange R S A n) :=
  (ConcreteCategory.bijective_of_isIso
      (HomologicalComplex.homologyMap (cyclicBaseChangeIso R S A).hom n)).comp
    ((mixedComplex R A).cyclic.homologyBaseChange_bijective_of_flat rfl rfl S)

/-- **Flat base change for cyclic homology**, as a linear equivalence
`S ⊗[R] HC_n(A/R) ≃ HC_n(S ⊗[R] A / S)`. -/
def cyclicHomologyBaseChangeEquiv [Module.Flat R S] (n : ℤ) :
    S ⊗[R] (mixedComplex R A).cyclic.homology n ≃ₗ[S]
      (mixedComplex S (S ⊗[R] A)).cyclic.homology n :=
  .ofBijective _ (cyclicHomologyBaseChange_bijective R S A n)

/-- The equivalence `cyclicHomologyBaseChangeEquiv` is the base change map. -/
@[simp]
theorem cyclicHomologyBaseChangeEquiv_apply [Module.Flat R S] (n : ℤ)
    (x : S ⊗[R] (mixedComplex R A).cyclic.homology n) :
    cyclicHomologyBaseChangeEquiv R S A n x = cyclicHomologyBaseChange R S A n x :=
  (rfl)

end Cyclic

end TauCeti.normalizedHochschildChains
