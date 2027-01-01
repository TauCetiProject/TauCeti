/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.MixedComplex.BaseChange
public import TauCeti.RingTheory.CyclicCohomology.Normalized.BaseChange.Homology

/-!
# Base change for negative cyclic and periodic cyclic homology

Let `R → S` be a homomorphism of commutative rings and `A` an `R`-algebra. The base change of the
normalized Hochschild mixed complex induces comparison maps

`S ⊗[R] HC⁻_n(A/R) → HC⁻_n(S ⊗[R] A / S)` and `S ⊗[R] HP_n(A/R) → HP_n(S ⊗[R] A / S)`.

They are natural in `A` and compatible with the maps `HC⁻_n → HH_n` and `HC⁻_n → HP_n`. If `S` is
finitely generated and projective as an `R`-module they are bijective. For the Hochschild and cyclic
homology of `A` flatness of `S` is enough, see
`TauCeti.RingTheory.CyclicCohomology.Normalized.BaseChange.Homology`; here `S ⊗[R] -` has to commute
with the infinite products in the negative and periodic cyclic complexes as well.

The universe of `S` is assumed to contain that of `R`. The statements on `HP_n` assume moreover that
the universes of `R` and `A` together contain that of `S`, as for cyclic homology. No hypothesis is
made on `A`; if `A` is not flat over `R` the homology here is not the derived one.

## Main definitions

* `TauCeti.normalizedHochschildChains.negativeCyclicHomologyBaseChange`,
  `TauCeti.normalizedHochschildChains.periodicCyclicHomologyBaseChange`: the comparison maps.
* `TauCeti.normalizedHochschildChains.negativeCyclicHomologyBaseChangeEquiv`,
  `TauCeti.normalizedHochschildChains.periodicCyclicHomologyBaseChangeEquiv`: they are equivalences
  if `S` is a finitely generated projective `R`-module.

## Main results

* `TauCeti.normalizedHochschildChains.negativeCyclicHomologyBaseChange_bijective`,
  `TauCeti.normalizedHochschildChains.periodicCyclicHomologyBaseChange_bijective`: **base change**.
* `homologyBaseChange_comp_baseChange_fromNegativeCyclic` and
  `periodicCyclicHomologyBaseChange_comp_baseChange_negativeCyclicToPeriodicCyclic`, in the same
  namespace: compatibility with the maps to Hochschild homology and to periodic cyclic homology.

## References

* J.-L. Loday, *Cyclic Homology*, §2.1 and §5.1.
-/

public section

noncomputable section

open CategoryTheory TensorProduct

namespace TauCeti.normalizedHochschildChains

universe u v w

section NegativeCyclic

variable (R : Type u) (S : Type max u v) (A : Type w) [CommRing R] [CommRing S] [Algebra R S]
  [Ring A] [Algebra R A]

/-- **The base change map on negative cyclic homology**
`S ⊗[R] HC⁻_n(A/R) → HC⁻_n(S ⊗[R] A / S)`, with no finiteness or flatness hypothesis. -/
def negativeCyclicHomologyBaseChange (n : ℤ) :
    S ⊗[R] (mixedComplex R A).negativeCyclic.homology n →ₗ[S]
      (mixedComplex S (S ⊗[R] A)).negativeCyclic.homology n :=
  (HomologicalComplex.homologyMap
      (MixedComplex.negativeCyclicMap (mixedComplexBaseChangeIso R S A).hom) n).hom ∘ₗ
    (mixedComplex R A).negativeCyclicHomologyBaseChange S n

/-- `negativeCyclicHomologyBaseChange` is the base change map of the normalized Hochschild mixed
complex, followed by the map induced by `mixedComplexBaseChangeIso`. -/
theorem negativeCyclicHomologyBaseChange_def (n : ℤ) :
    negativeCyclicHomologyBaseChange R S A n =
      (HomologicalComplex.homologyMap
          (MixedComplex.negativeCyclicMap (mixedComplexBaseChangeIso R S A).hom) n).hom ∘ₗ
        (mixedComplex R A).negativeCyclicHomologyBaseChange S n :=
  (rfl)

variable {R A} in
/-- The base change map on negative cyclic homology is natural in the algebra. -/
theorem negativeCyclicHomologyBaseChange_comp_baseChange_homologyMap {A' : Type w} [Ring A']
    [Algebra R A'] (f : A →ₐ[R] A') (n : ℤ) :
    negativeCyclicHomologyBaseChange R S A' n ∘ₗ (HomologicalComplex.homologyMap
        (MixedComplex.negativeCyclicMap (mixedComplexMap f)) n).hom.baseChange S =
      (HomologicalComplex.homologyMap (MixedComplex.negativeCyclicMap
        (mixedComplexMap (Algebra.TensorProduct.map (AlgHom.id S S) f))) n).hom ∘ₗ
        negativeCyclicHomologyBaseChange R S A n := by
  rw [negativeCyclicHomologyBaseChange_def, negativeCyclicHomologyBaseChange_def,
    LinearMap.comp_assoc, MixedComplex.negativeCyclicHomologyBaseChange_naturality,
    ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, ← ModuleCat.hom_comp, ← ModuleCat.hom_comp,
    ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    ← MixedComplex.negativeCyclicMap_comp, ← MixedComplex.negativeCyclicMap_comp,
    mixedComplexBaseChangeIso_hom_naturality]

/-- The base change maps on negative cyclic homology and on normalized Hochschild homology are
compatible with the map `HC⁻_n → HH_n` given by the `u ^ 0`-coefficient. -/
theorem homologyBaseChange_comp_baseChange_fromNegativeCyclic (n : ℕ) {i : ℤ} (h : n = i) :
    homologyBaseChange R S A n ∘ₗ
        (HomologicalComplex.homologyMap (mixedComplex R A).fromNegativeCyclic i ≫
          (mixedComplexHomologyIso R A n h).hom).hom.baseChange S =
      (HomologicalComplex.homologyMap (mixedComplex S (S ⊗[R] A)).fromNegativeCyclic i ≫
        (mixedComplexHomologyIso S (S ⊗[R] A) n h).hom).hom ∘ₗ
        negativeCyclicHomologyBaseChange R S A i := by
  have h₁ := (mixedComplex R A).homologyBaseChange_comp_baseChange_fromNegativeCyclic S i
  have h₂ := homologyMap_mixedComplexBaseChangeIso_comp_homologyBaseChange R S A n h
  have h₃ := congrArg (HomologicalComplex.homologyMap · i)
    (MixedComplex.fromNegativeCyclic_naturality (mixedComplexBaseChangeIso R S A).hom)
  simp only [HomologicalComplex.homologyMap_comp] at h₃
  have h₄ (z : S ⊗[R] (mixedComplex R A).complex.homology i) :
      (mixedComplexHomologyIso R A n h).inv.hom.baseChange S
        ((mixedComplexHomologyIso R A n h).hom.hom.baseChange S z) = z := by
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ← ModuleCat.hom_comp, Iso.hom_inv_id,
      ModuleCat.hom_id, LinearMap.baseChange_id, LinearMap.id_apply]
  rw [ModuleCat.hom_comp, LinearMap.baseChange_comp, ModuleCat.hom_comp,
    negativeCyclicHomologyBaseChange_def]
  let e := (mixedComplexHomologyIso S (S ⊗[R] A) n h).toLinearEquiv
  -- the complex underlying `F.mapMixedComplex.obj M` is the image of that of `M` by definition
  -- (`Functor.mapMixedComplex_obj_complex`), and `e` and `e.symm` are the two maps of
  -- `mixedComplexHomologyIso` by definition, so `h₂`, `h₄`, `h₁` and `h₃` compose on elements
  exact LinearMap.ext fun x ↦ e.symm.injective <|
    (LinearMap.congr_fun h₂ _).symm.trans <|
    (congrArg (fun z ↦ (HomologicalComplex.homologyMap
      (mixedComplexBaseChangeIso R S A).hom.hom i).hom
        ((mixedComplex R A).complex.homologyBaseChange rfl rfl S z)) (h₄ _)).trans <|
    (congrArg _ (LinearMap.congr_fun h₁ x)).trans <|
    (ConcreteCategory.congr_hom h₃ _).symm.trans (e.symm_apply_apply _).symm

/-- **Base change for negative cyclic homology**: if `S` is finitely generated and projective as an
`R`-module, the map `S ⊗[R] HC⁻_n(A/R) → HC⁻_n(S ⊗[R] A / S)` is bijective. -/
theorem negativeCyclicHomologyBaseChange_bijective [Module.Finite R S] [Module.Projective R S]
    (n : ℤ) : Function.Bijective (negativeCyclicHomologyBaseChange R S A n) := by
  have : IsIso (MixedComplex.negativeCyclicMap (mixedComplexBaseChangeIso R S A).hom) :=
    ⟨MixedComplex.negativeCyclicMap (mixedComplexBaseChangeIso R S A).inv,
      by rw [← MixedComplex.negativeCyclicMap_comp, Iso.hom_inv_id,
        MixedComplex.negativeCyclicMap_id],
      by rw [← MixedComplex.negativeCyclicMap_comp, Iso.inv_hom_id,
        MixedComplex.negativeCyclicMap_id]⟩
  rw [negativeCyclicHomologyBaseChange_def, LinearMap.coe_comp]
  exact (ConcreteCategory.bijective_of_isIso (HomologicalComplex.homologyMap
      (MixedComplex.negativeCyclicMap (mixedComplexBaseChangeIso R S A).hom) n)).comp
    ((mixedComplex R A).negativeCyclicHomologyBaseChange_bijective S n)

/-- **Base change for negative cyclic homology**, as a linear equivalence
`S ⊗[R] HC⁻_n(A/R) ≃ HC⁻_n(S ⊗[R] A / S)`. -/
def negativeCyclicHomologyBaseChangeEquiv [Module.Finite R S] [Module.Projective R S] (n : ℤ) :
    S ⊗[R] (mixedComplex R A).negativeCyclic.homology n ≃ₗ[S]
      (mixedComplex S (S ⊗[R] A)).negativeCyclic.homology n :=
  .ofBijective _ (negativeCyclicHomologyBaseChange_bijective R S A n)

/-- The equivalence `negativeCyclicHomologyBaseChangeEquiv` is the base change map. -/
@[simp]
theorem negativeCyclicHomologyBaseChangeEquiv_apply [Module.Finite R S] [Module.Projective R S]
    (n : ℤ) (x : S ⊗[R] (mixedComplex R A).negativeCyclic.homology n) :
    negativeCyclicHomologyBaseChangeEquiv R S A n x =
      negativeCyclicHomologyBaseChange R S A n x :=
  (rfl)

end NegativeCyclic

section PeriodicCyclic

-- As for cyclic homology, `A : Type (max v w)` puts the chain modules of `A` over `R` in a universe
-- containing that of `S`, so that extension of scalars preserves colimits by
-- `ModuleCat.extendRestrictScalarsAdj`.
variable (R : Type u) (S : Type max u v) (A : Type max v w) [CommRing R] [CommRing S] [Algebra R S]
  [Ring A] [Algebra R A]

/-- **The base change map on periodic cyclic homology**
`S ⊗[R] HP_n(A/R) → HP_n(S ⊗[R] A / S)`, with no finiteness or flatness hypothesis. The universes of
`R` and `A` together must contain that of `S`. -/
def periodicCyclicHomologyBaseChange (n : ℤ) :
    S ⊗[R] (mixedComplex R A).periodicCyclic.homology n →ₗ[S]
      (mixedComplex S (S ⊗[R] A)).periodicCyclic.homology n :=
  (HomologicalComplex.homologyMap
      (MixedComplex.periodicCyclicMap (mixedComplexBaseChangeIso R S A).hom) n).hom ∘ₗ
    (mixedComplex R A).periodicCyclicHomologyBaseChange S n

/-- `periodicCyclicHomologyBaseChange` is the base change map of the normalized Hochschild mixed
complex, followed by the map induced by `mixedComplexBaseChangeIso`. -/
theorem periodicCyclicHomologyBaseChange_def (n : ℤ) :
    periodicCyclicHomologyBaseChange R S A n =
      (HomologicalComplex.homologyMap
          (MixedComplex.periodicCyclicMap (mixedComplexBaseChangeIso R S A).hom) n).hom ∘ₗ
        (mixedComplex R A).periodicCyclicHomologyBaseChange S n :=
  (rfl)

variable {R A} in
/-- The base change map on periodic cyclic homology is natural in the algebra. -/
theorem periodicCyclicHomologyBaseChange_comp_baseChange_homologyMap {A' : Type max v w} [Ring A']
    [Algebra R A'] (f : A →ₐ[R] A') (n : ℤ) :
    periodicCyclicHomologyBaseChange R S A' n ∘ₗ (HomologicalComplex.homologyMap
        (MixedComplex.periodicCyclicMap (mixedComplexMap f)) n).hom.baseChange S =
      (HomologicalComplex.homologyMap (MixedComplex.periodicCyclicMap
        (mixedComplexMap (Algebra.TensorProduct.map (AlgHom.id S S) f))) n).hom ∘ₗ
        periodicCyclicHomologyBaseChange R S A n := by
  rw [periodicCyclicHomologyBaseChange_def, periodicCyclicHomologyBaseChange_def,
    LinearMap.comp_assoc, MixedComplex.periodicCyclicHomologyBaseChange_naturality,
    ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, ← ModuleCat.hom_comp, ← ModuleCat.hom_comp,
    ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    ← MixedComplex.periodicCyclicMap_comp, ← MixedComplex.periodicCyclicMap_comp,
    mixedComplexBaseChangeIso_hom_naturality]

/-- The base change maps on negative and periodic cyclic homology are compatible with the canonical
map `HC⁻_n → HP_n`. -/
theorem periodicCyclicHomologyBaseChange_comp_baseChange_negativeCyclicToPeriodicCyclic (n : ℤ) :
    periodicCyclicHomologyBaseChange R S A n ∘ₗ (HomologicalComplex.homologyMap
        (mixedComplex R A).negativeCyclicToPeriodicCyclic n).hom.baseChange S =
      (HomologicalComplex.homologyMap
        (mixedComplex S (S ⊗[R] A)).negativeCyclicToPeriodicCyclic n).hom ∘ₗ
        negativeCyclicHomologyBaseChange R S A n := by
  rw [periodicCyclicHomologyBaseChange_def, negativeCyclicHomologyBaseChange_def,
    LinearMap.comp_assoc,
    MixedComplex.periodicCyclicHomologyBaseChange_comp_baseChange_negativeCyclicToPeriodicCyclic,
    ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, ← ModuleCat.hom_comp, ← ModuleCat.hom_comp,
    MixedComplex.homologyMap_negativeCyclicToPeriodicCyclic_naturality]

/-- **Base change for periodic cyclic homology**: if `S` is finitely generated and projective as an
`R`-module, the map `S ⊗[R] HP_n(A/R) → HP_n(S ⊗[R] A / S)` is bijective. -/
theorem periodicCyclicHomologyBaseChange_bijective [Module.Finite R S] [Module.Projective R S]
    (n : ℤ) : Function.Bijective (periodicCyclicHomologyBaseChange R S A n) := by
  have : IsIso (MixedComplex.periodicCyclicMap (mixedComplexBaseChangeIso R S A).hom) :=
    ⟨MixedComplex.periodicCyclicMap (mixedComplexBaseChangeIso R S A).inv,
      by rw [← MixedComplex.periodicCyclicMap_comp, Iso.hom_inv_id,
        MixedComplex.periodicCyclicMap_id],
      by rw [← MixedComplex.periodicCyclicMap_comp, Iso.inv_hom_id,
        MixedComplex.periodicCyclicMap_id]⟩
  rw [periodicCyclicHomologyBaseChange_def, LinearMap.coe_comp]
  exact (ConcreteCategory.bijective_of_isIso (HomologicalComplex.homologyMap
      (MixedComplex.periodicCyclicMap (mixedComplexBaseChangeIso R S A).hom) n)).comp
    ((mixedComplex R A).periodicCyclicHomologyBaseChange_bijective S n)

/-- **Base change for periodic cyclic homology**, as a linear equivalence
`S ⊗[R] HP_n(A/R) ≃ HP_n(S ⊗[R] A / S)`. -/
def periodicCyclicHomologyBaseChangeEquiv [Module.Finite R S] [Module.Projective R S] (n : ℤ) :
    S ⊗[R] (mixedComplex R A).periodicCyclic.homology n ≃ₗ[S]
      (mixedComplex S (S ⊗[R] A)).periodicCyclic.homology n :=
  .ofBijective _ (periodicCyclicHomologyBaseChange_bijective R S A n)

/-- The equivalence `periodicCyclicHomologyBaseChangeEquiv` is the base change map. -/
@[simp]
theorem periodicCyclicHomologyBaseChangeEquiv_apply [Module.Finite R S] [Module.Projective R S]
    (n : ℤ) (x : S ⊗[R] (mixedComplex R A).periodicCyclic.homology n) :
    periodicCyclicHomologyBaseChangeEquiv R S A n x =
      periodicCyclicHomologyBaseChange R S A n x :=
  (rfl)

end PeriodicCyclic

end TauCeti.normalizedHochschildChains
