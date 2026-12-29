/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricAlgebra.Functoriality
public import TauCeti.RingTheory.Extension.Cotangent.Dual
public import TauCeti.RingTheory.Extension.Cotangent.Projective
import TauCeti.Algebra.Bialgebra.SymmetricAlgebra.BaseChange
import TauCeti.LinearAlgebra.Dual.Transpose
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.RingTheory.Extension.Generators

/-!
# The singularity algebra of a syntomic algebra

Let `S` be an algebra over a commutative ring `R`, and let `L` be the naive cotangent complex of `S`
over `R`, which is `I/I² → S ⊗[P] Ω[P⁄R]` for a formally smooth presentation `P → S` with kernel
`I`. The *singularity algebra* of `S` over `R` is the symmetric algebra of the `S`-module `H¹(L^∨)`.
Its spectrum is the relative singularity scheme of `Spec S` over `Spec R`.

Suppose that `S` is syntomic over `R` or, more generally, that `I/I²` is finite projective when `P`
is of finite type (`TauCeti.Algebra.HasFiniteProjectiveConormal`). Then the points of the
singularity algebra in an `S`-algebra `A` are the elements of `H⁻¹(A ⊗ L)`, naturally in `A`. If `T`
is a smooth `S`-algebra, the singularity algebra of `T` over `R` is the base change to `T` of that
of `S`. On points, this is the canonical map from `H⁻¹(A ⊗ L)` for `S` to `H⁻¹(A ⊗ L)` for `T`. If
`S` is formally smooth over `R`, its singularity algebra is `S`.

Here `H⁻¹(A ⊗ L)` is the kernel of `A ⊗ I/I² → A ⊗ (S ⊗[P] Ω[P⁄R])`
(`Algebra.Extension.coeffH1Cotangent`), for any formally smooth presentation. No comparison with the
derived tensor product with the full cotangent complex is made in this file.

## Main definitions

* `TauCeti.Algebra.H1DualCotangentComplex R S`: the module `H¹(L^∨)`.
* `Algebra.Extension.coeffH1CotangentEquivHom`: the isomorphism of `H⁻¹(N ⊗ L)` with the module of
  linear maps `H¹(L^∨) → N`.
* `TauCeti.Algebra.H1DualCotangentComplex.equivBaseChange`: for `T` smooth over `S`, the
  isomorphism of `H¹(L^∨)` for `T` with `T ⊗[S] H¹(L^∨)` for `S`.
* `TauCeti.Algebra.SingularityAlgebra R S`: the singularity algebra.
* `TauCeti.Algebra.SingularityAlgebra.pointsEquiv`: its functor of points.
* `TauCeti.Algebra.SingularityAlgebra.baseChangeEquiv`: its base change along a smooth map.

## Main results

* `TauCeti.Algebra.H1DualCotangentComplex.toBaseChange_trans`: the base change maps of `H¹(L^∨)` are
  transitive in towers.
* `TauCeti.Algebra.SingularityAlgebra.coe_pointsEquiv_comp`: the points are natural in the algebra.
* `TauCeti.Algebra.SingularityAlgebra.pointsEquiv_lift_comp_baseChangeEquiv_symm`: base change
  along a smooth map is compatible with the description of the points.
* `TauCeti.Algebra.SingularityAlgebra.algebraMap_bijective_of_formallySmooth`: the singularity
  algebra of a formally smooth algebra `S` is `S`.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Definition VIII.2.6](https://arxiv.org/abs/2102.13459)
* D. Arinkin, D. Gaitsgory, *Singular support of coherent sheaves and the geometric Langlands
  conjecture*, Selecta Math. 21 (2015), Section 2.3
-/

public section

noncomputable section

open Module TensorProduct Algebra

universe u w w'

namespace TauCeti.Algebra

variable (R : Type u) (S : Type*) [CommRing R] [CommRing S] [Algebra R S]

/-- The first cohomology of the dual of the naive cotangent complex of `S` over `R`. It is defined
by the standard presentation of `S`, and `Algebra.Extension.equivH1DualCotangentComplex` computes it
by any formally smooth presentation. -/
abbrev H1DualCotangentComplex : Type _ :=
  (Generators.self R S).toExtension.H1DualCotangentComplex

/-- If `S` is formally smooth over `R`, then `H¹(L^∨) = 0`. -/
instance [FormallySmooth R S] : Subsingleton (H1DualCotangentComplex R S) :=
  have ⟨_, hl⟩ := (Generators.self R S).toExtension.formallySmooth_iff_split_injection.mp ‹_›
  LinearMap.subsingleton_quotient_range_dualMap hl

/-- The **singularity algebra** of `S` over `R`: the symmetric algebra of the first cohomology of
the dual of the naive cotangent complex. -/
abbrev SingularityAlgebra : Type _ :=
  SymmetricAlgebra S (H1DualCotangentComplex R S)

/-- If `S` is formally smooth over `R`, then its singularity algebra is `S`. -/
theorem SingularityAlgebra.algebraMap_bijective_of_formallySmooth [FormallySmooth R S] :
    Function.Bijective (algebraMap S (SingularityAlgebra R S)) :=
  SymmetricAlgebra.algebraMap_bijective_of_subsingleton S _

end TauCeti.Algebra

namespace Algebra.Extension

open TauCeti.Algebra (HasFiniteProjectiveConormal)

variable {R : Type u} {S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S]
  [Algebra S T]

/-- Every formally smooth presentation of `S` computes
`TauCeti.Algebra.H1DualCotangentComplex R S`. -/
def equivH1DualCotangentComplex (P : Extension.{w} R S) [FormallySmooth R P.Ring] :
    P.H1DualCotangentComplex ≃ₗ[S] TauCeti.Algebra.H1DualCotangentComplex R S :=
  H1DualCotangentComplex.equivOfFormallySmooth _ _

/-- The isomorphism `equivH1DualCotangentComplex` is induced by any homomorphism from the standard
presentation. -/
theorem equivH1DualCotangentComplex_apply (P : Extension.{w} R S) [FormallySmooth R P.Ring]
    (f : (Generators.self R S).toExtension.Hom P) (x : P.H1DualCotangentComplex) :
    P.equivH1DualCotangentComplex x = H1DualCotangentComplex.map f x := by
  rw [equivH1DualCotangentComplex, H1DualCotangentComplex.equivOfFormallySmooth_apply f]

variable (T) (N : Type*) [AddCommGroup N] [Module S N] [Module T N] [IsScalarTower S T N]

/-- If `S` has finite projective conormal module over `R`, then `coeffH1Cotangent.toHom` is
bijective for the standard presentation. -/
private theorem toHom_self_bijective [h : HasFiniteProjectiveConormal R S] :
    Function.Bijective
      (coeffH1Cotangent.toHom T N (Generators.self R S).toExtension) := by
  -- The conormal module of the standard presentation need not be finite, so we compare it with a
  -- presentation whose conormal module is finite projective.
  obtain ⟨P, _, _, _, _⟩ := h.exists_extension
  let e := P.equivH1DualCotangentComplex
  have h : LinearEquiv.congrLeft N S e.symm ∘ coeffH1Cotangent.toHom T N _ =
      coeffH1Cotangent.toHom T N P ∘ coeffH1Cotangent.map T N P.defaultHom := by
    refine funext fun x ↦ LinearMap.ext fun φ ↦ ?_
    rw [Function.comp_apply, Function.comp_apply, coeffH1Cotangent.toHom_map,
      LinearMap.comp_apply, ← P.equivH1DualCotangentComplex_apply]
    -- The value of `congrLeft` at a map is by definition its composite with `e`.
    rfl
  rw [← (LinearEquiv.congrLeft N S e.symm).bijective.of_comp_iff', h]
  exact (coeffH1Cotangent.toHom_bijective T N P).comp
    (coeffH1Cotangent.map_bijective_of_formallySmooth T N P.defaultHom)

variable [HasFiniteProjectiveConormal R S]

/-- **The universal property of `H¹(L^∨)`.** If `S` has finite projective conormal module over `R`,
then `H⁻¹(N ⊗ L)`, computed by any formally smooth presentation, is the module of `S`-linear maps
`H¹(L^∨) → N`. -/
def coeffH1CotangentEquivHom (P : Extension.{w} R S) [FormallySmooth R P.Ring] :
    P.coeffH1Cotangent T N ≃ₗ[T] TauCeti.Algebra.H1DualCotangentComplex R S →ₗ[S] N :=
  coeffH1Cotangent.equivOfFormallySmooth T N P _ ≪≫ₗ .ofBijective _ (toHom_self_bijective T N)

variable {T N}

/-- The isomorphism `coeffH1CotangentEquivHom` is compatible with homomorphisms of presentations. -/
@[simp]
theorem coeffH1CotangentEquivHom_map {P : Extension.{w} R S} {P' : Extension.{w'} R S}
    [FormallySmooth R P.Ring] [FormallySmooth R P'.Ring] (f : P.Hom P')
    (x : P.coeffH1Cotangent T N) :
    P'.coeffH1CotangentEquivHom T N (coeffH1Cotangent.map T N f x) =
      P.coeffH1CotangentEquivHom T N x := by
  obtain ⟨y, rfl⟩ :=
    (coeffH1Cotangent.map_bijective_of_formallySmooth T N P.defaultHom).surjective x
  rw [← coeffH1Cotangent.map_comp_apply]
  simp only [coeffH1CotangentEquivHom, LinearEquiv.trans_apply,
    coeffH1Cotangent.equivOfFormallySmooth_map _ (.id _)]

private theorem coeffH1CotangentEquivHom_self_apply
    (x : (Generators.self R S).toExtension.coeffH1Cotangent T N) :
    coeffH1CotangentEquivHom T N _ x = coeffH1Cotangent.toHom T N _ x := by
  rw [coeffH1CotangentEquivHom, LinearEquiv.trans_apply,
    coeffH1Cotangent.equivOfFormallySmooth_apply (.id _), coeffH1Cotangent.map_id,
    LinearMap.id_apply, LinearEquiv.ofBijective_apply]

/-- In terms of a presentation `P`, the isomorphism `coeffH1CotangentEquivHom` is the pairing
`Algebra.Extension.coeffH1Cotangent.toHom`. -/
@[simp]
theorem coeffH1CotangentEquivHom_equivH1DualCotangentComplex {P : Extension.{w} R S}
    [FormallySmooth R P.Ring] (x : P.coeffH1Cotangent T N) (φ : P.H1DualCotangentComplex) :
    P.coeffH1CotangentEquivHom T N x (P.equivH1DualCotangentComplex φ) =
      coeffH1Cotangent.toHom T N P x φ := by
  obtain ⟨y, rfl⟩ :=
    (coeffH1Cotangent.map_bijective_of_formallySmooth T N P.defaultHom).surjective x
  rw [coeffH1CotangentEquivHom_map, coeffH1Cotangent.toHom_map, LinearMap.comp_apply,
    P.equivH1DualCotangentComplex_apply P.defaultHom, coeffH1CotangentEquivHom_self_apply]

/-- The linear map attached to an element of `H⁻¹(N ⊗ L)` does not depend on the ring `T` acting on
`N`. -/
@[simp]
theorem coeffH1CotangentEquivHom_changeScalars (T' : Type*) [CommRing T'] [Algebra S T']
    [Module T' N] [IsScalarTower S T' N] (P : Extension.{w} R S) [FormallySmooth R P.Ring]
    (x : P.coeffH1Cotangent T N) :
    P.coeffH1CotangentEquivHom T' N (coeffH1Cotangent.changeScalars T' x) =
      P.coeffH1CotangentEquivHom T N x := by
  refine LinearMap.ext fun φ ↦ ?_
  obtain ⟨φ, rfl⟩ := P.equivH1DualCotangentComplex.surjective φ
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ φ
  simp

/-- The isomorphism `coeffH1CotangentEquivHom` is natural in the coefficients. -/
theorem coeffH1CotangentEquivHom_mapCoeff {N' : Type*} [AddCommGroup N'] [Module S N']
    [Module T N'] [IsScalarTower S T N'] (P : Extension.{w} R S) [FormallySmooth R P.Ring]
    (g : N →ₗ[T] N') (x : P.coeffH1Cotangent T N) :
    P.coeffH1CotangentEquivHom T N' (coeffH1Cotangent.mapCoeff P g x) =
      g.restrictScalars S ∘ₗ P.coeffH1CotangentEquivHom T N x := by
  refine LinearMap.ext fun φ ↦ ?_
  obtain ⟨φ, rfl⟩ := P.equivH1DualCotangentComplex.surjective φ
  rw [LinearMap.comp_apply, coeffH1CotangentEquivHom_equivH1DualCotangentComplex,
    coeffH1CotangentEquivHom_equivH1DualCotangentComplex, coeffH1Cotangent.toHom_mapCoeff,
    LinearMap.comp_apply]

/-- The inverse of `coeffH1CotangentEquivHom` is natural in the coefficients. -/
theorem coeffH1CotangentEquivHom_symm_comp {N' : Type*} [AddCommGroup N'] [Module S N']
    [Module T N'] [IsScalarTower S T N'] (P : Extension.{w} R S) [FormallySmooth R P.Ring]
    (g : N →ₗ[T] N') (h : TauCeti.Algebra.H1DualCotangentComplex R S →ₗ[S] N) :
    (P.coeffH1CotangentEquivHom T N').symm (g.restrictScalars S ∘ₗ h) =
      coeffH1Cotangent.mapCoeff P g ((P.coeffH1CotangentEquivHom T N).symm h) := by
  rw [LinearEquiv.symm_apply_eq, coeffH1CotangentEquivHom_mapCoeff, LinearEquiv.apply_symm_apply]

end Algebra.Extension

namespace TauCeti.Algebra

open Algebra.Extension

section SmoothPullback

variable (R : Type u) (S T : Type*) [CommRing R] [CommRing S] [CommRing T] [Algebra R S]
  [Algebra S T] [Algebra R T] [IsScalarTower R S T] [HasFiniteProjectiveConormal R S]

/-- The homomorphism of standard presentations over `S → T`. -/
private def selfHom (R S T : Type*) [CommRing R] [CommRing S] [CommRing T] [Algebra R S]
    [Algebra R T] [Algebra S T] [IsScalarTower R S T] :
    (Generators.self R S).toExtension.Hom (Generators.self R T).toExtension :=
  (Generators.defaultHom _ _).toExtensionHom

/-- The canonical map from `H¹(L^∨)` for `T` to `T ⊗[S] H¹(L^∨)` for `S`, dual to the map of
cotangent complexes. It corresponds to the image in `H⁻¹` for `T` of the element of `H⁻¹` for `S`
given by `x ↦ 1 ⊗ x`, both with coefficients in `T ⊗[S] H¹(L^∨)`. It is characterized by
`Algebra.Extension.coeffH1CotangentEquivHom_map_eq_comp_toBaseChange`. -/
def H1DualCotangentComplex.toBaseChange :
    Algebra.H1DualCotangentComplex R T →ₗ[T] T ⊗[S] Algebra.H1DualCotangentComplex R S :=
  Extension.coeffH1Cotangent.toHom T _ (Generators.self R T).toExtension <|
    coeffH1Cotangent.map T _ (selfHom R S T) <|
      (coeffH1CotangentEquivHom T _ (Generators.self R S).toExtension).symm
        (TensorProduct.mk S T _ 1)

variable {R S T} {N : Type*} [AddCommGroup N] [Module S N] [Module T N] [IsScalarTower S T N]

/-- For a homomorphism `f` of formally smooth presentations over `S → T`, the map induced by `f`
from `H⁻¹(N ⊗ L)` for `S` to `H⁻¹(N ⊗ L)` for `T` is composition with
`TauCeti.Algebra.H1DualCotangentComplex.toBaseChange`. -/
theorem _root_.Algebra.Extension.coeffH1CotangentEquivHom_map_eq_comp_toBaseChange
    [HasFiniteProjectiveConormal R T] {P : Extension.{w} R S} {Q : Extension.{w'} R T}
    [FormallySmooth R P.Ring] [FormallySmooth R Q.Ring] (f : P.Hom Q)
    (x : P.coeffH1Cotangent T N) :
    Q.coeffH1CotangentEquivHom T N (coeffH1Cotangent.map T N f x) =
      (P.coeffH1CotangentEquivHom T N x).liftBaseChange T ∘ₗ
        Algebra.H1DualCotangentComplex.toBaseChange R S T := by
  -- Both sides are compatible with homomorphisms of presentations, so `f` may be taken to be the
  -- homomorphism of standard presentations.
  obtain ⟨x, rfl⟩ :=
    (coeffH1Cotangent.map_bijective_of_formallySmooth T N P.defaultHom).surjective x
  obtain ⟨h, rfl⟩ := (coeffH1CotangentEquivHom T N _).symm.surjective x
  rw [← coeffH1Cotangent.map_comp_apply, coeffH1Cotangent.map_eq T N (f.comp P.defaultHom)
    (Q.defaultHom.comp (selfHom R S T)), coeffH1Cotangent.map_comp_apply,
    coeffH1CotangentEquivHom_map, coeffH1CotangentEquivHom_map, LinearEquiv.apply_symm_apply]
  -- By naturality in `N`, it is enough to treat the map `x ↦ 1 ⊗ x`.
  have hh : (h.liftBaseChange T).restrictScalars S ∘ₗ TensorProduct.mk S T _ 1 = h := by
    ext
    simp
  conv_lhs => rw [← hh]
  rw [coeffH1CotangentEquivHom_symm_comp, coeffH1Cotangent.map_mapCoeff,
    coeffH1CotangentEquivHom_mapCoeff, LinearMap.restrictScalars_self,
    coeffH1CotangentEquivHom_self_apply, Algebra.H1DualCotangentComplex.toBaseChange]

namespace H1DualCotangentComplex

@[simp]
theorem toBaseChange_self (x : Algebra.H1DualCotangentComplex R S) :
    toBaseChange R S S x = 1 ⊗ₜ x := by
  let P := (Generators.self R S).toExtension
  let h := TensorProduct.mk S S (Algebra.H1DualCotangentComplex R S) 1
  have hP := coeffH1CotangentEquivHom_map_eq_comp_toBaseChange (.id P)
    ((P.coeffH1CotangentEquivHom S _).symm h)
  have hh : h.liftBaseChange S = LinearMap.id := by
    ext
    simp [h]
  rw [coeffH1Cotangent.map_id, LinearMap.id_apply, LinearEquiv.apply_symm_apply, hh,
    LinearMap.id_comp] at hP
  exact (LinearMap.congr_fun hP x).symm

/-- The maps `toBaseChange` are transitive for a tower `S → T → U`. -/
theorem toBaseChange_trans (U : Type*) [CommRing U] [Algebra R U] [Algebra S U] [Algebra T U]
    [IsScalarTower R S U] [IsScalarTower R T U] [IsScalarTower S T U]
    [HasFiniteProjectiveConormal R T] [HasFiniteProjectiveConormal R U]
    (x : Algebra.H1DualCotangentComplex R U) :
    toBaseChange R S U x = AlgebraTensorModule.cancelBaseChange S T U U _
      ((toBaseChange R S T).baseChange U (toBaseChange R T U x)) := by
  let P := (Generators.self R S).toExtension
  let h := TensorProduct.mk S U (Algebra.H1DualCotangentComplex R S) 1
  let y := (P.coeffH1CotangentEquivHom U _).symm h
  -- Compute the image of `y` for `U` directly, and through its image for `T`.
  have hy := coeffH1Cotangent.map_comp_apply U _ (selfHom R S T) (selfHom R T U) y
  rw [← (coeffH1CotangentEquivHom U _ _).injective.eq_iff,
    coeffH1CotangentEquivHom_map_eq_comp_toBaseChange,
    coeffH1CotangentEquivHom_map_eq_comp_toBaseChange,
    ← coeffH1CotangentEquivHom_changeScalars T (Generators.self R T).toExtension,
    coeffH1Cotangent.changeScalars_map, coeffH1CotangentEquivHom_map_eq_comp_toBaseChange,
    coeffH1CotangentEquivHom_changeScalars, LinearEquiv.apply_symm_apply] at hy
  have h₁ : h.liftBaseChange U = LinearMap.id := by
    ext
    simp [h]
  have h₂ : h.liftBaseChange T =
      (AlgebraTensorModule.cancelBaseChange S T U U _).toLinearMap.restrictScalars T ∘ₗ
        TensorProduct.mk T U _ 1 := by
    ext
    simp [h]
  have h₃ : (h.liftBaseChange T ∘ₗ toBaseChange R S T).liftBaseChange U =
      (AlgebraTensorModule.cancelBaseChange S T U U _).toLinearMap ∘ₗ
        (toBaseChange R S T).baseChange U := by
    rw [h₂]
    ext
    simp
  rw [h₁, h₃, LinearMap.id_comp] at hy
  exact LinearMap.congr_fun hy x

variable [Smooth S T]

variable (R S T N) in
private theorem comp_toBaseChange_bijective :
    Function.Bijective fun g : T ⊗[S] Algebra.H1DualCotangentComplex R S →ₗ[T] N ↦
      g ∘ₗ toBaseChange R S T := by
  have := HasFiniteProjectiveConormal.of_smooth R S T
  let eS := coeffH1CotangentEquivHom T N (Generators.self R S).toExtension
  let eT := coeffH1CotangentEquivHom T N (Generators.self R T).toExtension
  have h : (fun g : T ⊗[S] Algebra.H1DualCotangentComplex R S →ₗ[T] N ↦
      g ∘ₗ toBaseChange R S T) = eT ∘ coeffH1Cotangent.map T N (selfHom R S T) ∘ eS.symm ∘
        (LinearMap.liftBaseChangeEquiv T).symm := by
    refine funext fun g ↦ ?_
    simp only [Function.comp_apply, eT, coeffH1CotangentEquivHom_map_eq_comp_toBaseChange, eS,
      LinearEquiv.apply_symm_apply]
  rw [h]
  exact eT.bijective.comp <| (coeffH1Cotangent.map_bijective_of_smooth T _).comp <|
    eS.symm.bijective.comp (LinearEquiv.bijective _)

/-- Let `S` have finite projective conormal module over `R`. If `T` is smooth over `S`, then
`H¹(L^∨)` for `T` is the base change of `H¹(L^∨)` for `S`. -/
theorem toBaseChange_bijective : Function.Bijective (toBaseChange R S T) := by
  -- Composition with the map is bijective on linear maps into any `T`-module.
  obtain ⟨g, hg⟩ := (comp_toBaseChange_bijective R S T _).surjective .id
  refine ⟨LinearMap.injective_of_comp_eq_id _ _ hg, LinearMap.surjective_of_comp_eq_id g _ ?_⟩
  refine (comp_toBaseChange_bijective R S T _).injective ?_
  dsimp only at hg ⊢
  rw [LinearMap.comp_assoc, hg, LinearMap.comp_id, LinearMap.id_comp]

variable (R S T) in
/-- For `S` with finite projective conormal module over `R` and `T` smooth over `S`, the isomorphism
of `H¹(L^∨)` for `T` with the base change of `H¹(L^∨)` for `S`. -/
def equivBaseChange :
    Algebra.H1DualCotangentComplex R T ≃ₗ[T] T ⊗[S] Algebra.H1DualCotangentComplex R S :=
  .ofBijective _ toBaseChange_bijective

@[simp]
theorem equivBaseChange_apply (x : Algebra.H1DualCotangentComplex R T) :
    equivBaseChange R S T x = toBaseChange R S T x :=
  (rfl)

end H1DualCotangentComplex

end SmoothPullback

namespace SingularityAlgebra

variable {R : Type u} {S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S]
  [Algebra S T] [HasFiniteProjectiveConormal R S]

section Points

variable (P : Extension.{w} R S) [FormallySmooth R P.Ring] (A : Type*) [CommRing A] [Algebra S A]

/-- **The functor of points of the singularity algebra.** If `S` has finite projective conormal
module over `R`, then the points of its singularity algebra in an `S`-algebra `A` are the elements
of `H⁻¹(A ⊗ L)`, computed by any formally smooth presentation. -/
def pointsEquiv : (SingularityAlgebra R S →ₐ[S] A) ≃ P.coeffH1Cotangent A A :=
  SymmetricAlgebra.lift.symm.trans (P.coeffH1CotangentEquivHom A A).symm.toEquiv

variable {P A}

/-- The point attached to an element of `H⁻¹(A ⊗ L)`, on the generators. -/
@[simp]
theorem pointsEquiv_symm_apply_ι (x : P.coeffH1Cotangent A A)
    (φ : Algebra.H1DualCotangentComplex R S) :
    (pointsEquiv P A).symm x (SymmetricAlgebra.ι S _ φ) = P.coeffH1CotangentEquivHom A A x φ := by
  simp [pointsEquiv]

/-- The linear map attached to a point is the restriction of the point to the generators. -/
@[simp]
theorem coeffH1CotangentEquivHom_pointsEquiv (f : SingularityAlgebra R S →ₐ[S] A) :
    P.coeffH1CotangentEquivHom A A (pointsEquiv P A f) =
      f.toLinearMap ∘ₗ SymmetricAlgebra.ι S _ := by
  refine LinearMap.ext fun φ ↦ ?_
  rw [← pointsEquiv_symm_apply_ι, Equiv.symm_apply_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply]

/-- The element of `H⁻¹(A ⊗ L)` attached to a point does not depend on the presentation. -/
@[simp]
theorem map_pointsEquiv {P' : Extension.{w'} R S} [FormallySmooth R P'.Ring] (f : P.Hom P')
    (F : SingularityAlgebra R S →ₐ[S] A) :
    coeffH1Cotangent.map A A f (pointsEquiv P A F) = pointsEquiv P' A F := by
  apply (P'.coeffH1CotangentEquivHom A A).injective
  rw [coeffH1CotangentEquivHom_map, coeffH1CotangentEquivHom_pointsEquiv,
    coeffH1CotangentEquivHom_pointsEquiv]

/-- The points of the singularity algebra are natural in the algebra. -/
theorem coe_pointsEquiv_comp {A' : Type*} [CommRing A'] [Algebra S A'] (g : A →ₐ[S] A')
    (f : SingularityAlgebra R S →ₐ[S] A) :
    (pointsEquiv P A' (g.comp f) : A' ⊗[S] P.Cotangent) =
      g.toLinearMap.rTensor P.Cotangent (pointsEquiv P A f) := by
  -- The map `g` is only linear over `S`, so the coefficients are restricted to `S`.
  have h : coeffH1Cotangent.changeScalars S (pointsEquiv P A' (g.comp f)) =
      coeffH1Cotangent.mapCoeff P g.toLinearMap
        (coeffH1Cotangent.changeScalars S (pointsEquiv P A f)) := by
    apply (P.coeffH1CotangentEquivHom S A').injective
    rw [coeffH1CotangentEquivHom_mapCoeff, coeffH1CotangentEquivHom_changeScalars,
      coeffH1CotangentEquivHom_changeScalars, coeffH1CotangentEquivHom_pointsEquiv,
      coeffH1CotangentEquivHom_pointsEquiv, AlgHom.comp_toLinearMap, LinearMap.comp_assoc,
      LinearMap.restrictScalars_self]
  simpa using congrArg Subtype.val h

end Points

section BaseChange

variable [Algebra R T] [IsScalarTower R S T] [Smooth S T]

variable (R S T) in
/-- **Smooth base change of the singularity algebra.** Let `S` have finite projective conormal
module over `R`. If `T` is smooth over `S`, then the singularity algebra of `T` over `R` is the base
change to `T` of that of `S`. -/
def baseChangeEquiv : T ⊗[S] SingularityAlgebra R S ≃ₐ[T] SingularityAlgebra R T :=
  (SymmetricAlgebra.scalarTensorBialgEquiv (k := S) (K := T)).toAlgEquiv.trans
    (SymmetricAlgebra.mapEquiv T (H1DualCotangentComplex.equivBaseChange R S T).symm)

/-- On generators, `baseChangeEquiv` is the inverse of
`TauCeti.Algebra.H1DualCotangentComplex.equivBaseChange`. -/
@[simp]
theorem baseChangeEquiv_tmul_ι (t : T) (φ : Algebra.H1DualCotangentComplex R S) :
    baseChangeEquiv R S T (t ⊗ₜ SymmetricAlgebra.ι S _ φ) =
      SymmetricAlgebra.ι T _ ((H1DualCotangentComplex.equivBaseChange R S T).symm (t ⊗ₜ φ)) := by
  simp [baseChangeEquiv]

/-- On generators, the inverse of `baseChangeEquiv` is the map
`TauCeti.Algebra.H1DualCotangentComplex.toBaseChange`. -/
@[simp]
theorem baseChangeEquiv_symm_ι (φ : Algebra.H1DualCotangentComplex R T) :
    (baseChangeEquiv R S T).symm (SymmetricAlgebra.ι T _ φ) =
      (SymmetricAlgebra.ι S _).baseChange T (H1DualCotangentComplex.toBaseChange R S T φ) := by
  have h : (baseChangeEquiv R S T).toLinearMap ∘ₗ (SymmetricAlgebra.ι S _).baseChange T =
      SymmetricAlgebra.ι T _ ∘ₗ (H1DualCotangentComplex.equivBaseChange R S T).symm := by
    ext
    simp
  obtain ⟨x, rfl⟩ := (H1DualCotangentComplex.equivBaseChange R S T).symm.surjective φ
  rw [AlgEquiv.symm_apply_eq, ← H1DualCotangentComplex.equivBaseChange_apply,
    LinearEquiv.apply_symm_apply]
  exact (LinearMap.congr_fun h x).symm

/-- **Smooth base change on points.** Let `T` be smooth over `S`, and let `A` be a `T`-algebra. A
point `F` in `A` of the singularity algebra of `S` extends to a point of that of `T`. The
corresponding elements of `H⁻¹(A ⊗ L)` for `S` and for `T` are related by the map induced by any
homomorphism `f` of formally smooth presentations over `S → T`. -/
theorem pointsEquiv_lift_comp_baseChangeEquiv_symm [HasFiniteProjectiveConormal R T]
    {P : Extension.{w} R S} {Q : Extension.{w'} R T} [FormallySmooth R P.Ring]
    [FormallySmooth R Q.Ring] (f : P.Hom Q) {A : Type*} [CommRing A] [Algebra S A] [Algebra T A]
    [IsScalarTower S T A] (F : SingularityAlgebra R S →ₐ[S] A) :
    pointsEquiv Q A ((Algebra.TensorProduct.lift (Algebra.ofId T A) F fun _ _ ↦ .all _ _).comp
      (baseChangeEquiv R S T).symm.toAlgHom) = coeffH1Cotangent.map A A f (pointsEquiv P A F) := by
  have h : (Algebra.TensorProduct.lift (Algebra.ofId T A) F fun _ _ ↦ .all _ _).toLinearMap ∘ₗ
      (SymmetricAlgebra.ι S (Algebra.H1DualCotangentComplex R S)).baseChange T =
        (F.toLinearMap ∘ₗ SymmetricAlgebra.ι S _).liftBaseChange T := by
    ext
    simp
  apply (Q.coeffH1CotangentEquivHom A A).injective
  rw [coeffH1CotangentEquivHom_pointsEquiv, ← coeffH1CotangentEquivHom_changeScalars T,
    coeffH1Cotangent.changeScalars_map, coeffH1CotangentEquivHom_map_eq_comp_toBaseChange,
    coeffH1CotangentEquivHom_changeScalars, coeffH1CotangentEquivHom_pointsEquiv, ← h]
  refine LinearMap.ext fun φ ↦ ?_
  simp

end BaseChange

end SingularityAlgebra

end TauCeti.Algebra
