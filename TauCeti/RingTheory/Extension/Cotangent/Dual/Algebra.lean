/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Extension.Basic
public import TauCeti.RingTheory.Extension.Cotangent.Dual.Basic
public import TauCeti.RingTheory.Extension.Cotangent.Projective
public import TauCeti.RingTheory.Extension.Smooth
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.LinearAlgebra.Dual.Transpose

/-!
# The first cohomology of the dual of the naive cotangent complex of an algebra

Let `S` be an algebra over a commutative ring `R`, and let `L` be the naive cotangent complex of `S`
over `R`, which is `I/I² → S ⊗[P] Ω[P⁄R]` for a formally smooth presentation `P → S` with kernel
`I`. This file studies the `S`-module `H¹(L^∨)`, the cokernel of the dual map. It does not depend on
the presentation, and it is zero if `S` is formally smooth over `R`.

Suppose that `S` has a formally smooth presentation over `R` such that `I/I²` is finite projective
(`TauCeti.Algebra.HasFiniteProjectiveConormal`), for instance that `S` is syntomic. Then the linear
maps from `H¹(L^∨)` to an `S`-module `N` are the elements of `H⁻¹(N ⊗ L)`. For an algebra `S → T`
over `R`, this gives a map from `H¹(L^∨)` for `T` to `T ⊗[S] H¹(L^∨)` for `S`. The map is transitive
in towers, and it is bijective if `T` is smooth over `S`.

Here `H⁻¹(N ⊗ L)` is the kernel of `N ⊗ I/I² → N ⊗ (S ⊗[P] Ω[P⁄R])`
(`Algebra.Extension.coeffH1Cotangent`), for any formally smooth presentation. No comparison with the
derived tensor product with the full cotangent complex is made in this file.

## Main definitions

* `TauCeti.Algebra.H1DualCotangentComplex R S`: the module `H¹(L^∨)`.
* `Algebra.Extension.coeffH1CotangentEquivHom`: the isomorphism of `H⁻¹(N ⊗ L)` with the module of
  linear maps `H¹(L^∨) → N`.
* `TauCeti.Algebra.H1DualCotangentComplex.toBaseChange`: the map from `H¹(L^∨)` for `T` to
  `T ⊗[S] H¹(L^∨)` for `S`.
* `TauCeti.Algebra.H1DualCotangentComplex.equivBaseChange`: for `T` smooth over `S`, the
  isomorphism of `H¹(L^∨)` for `T` with `T ⊗[S] H¹(L^∨)` for `S`.

## Main results

* `Algebra.Extension.coeffH1Cotangent.toHom_map_eq_comp_toBaseChange`: the map `toBaseChange`
  computes the pairing on images of elements of `H⁻¹(N ⊗ L)` for `S`.
* `TauCeti.Algebra.H1DualCotangentComplex.toBaseChange_trans`: the maps `toBaseChange` are
  transitive in towers.
* `TauCeti.Algebra.H1DualCotangentComplex.toBaseChange_bijective`: smooth base change.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Definition VIII.2.6](https://arxiv.org/abs/2102.13459)
* D. Arinkin, D. Gaitsgory, *Singular support of coherent sheaves and the geometric Langlands
  conjecture*, Selecta Math. 21 (2015), Section 2.3
-/

public section

noncomputable section

open Module TensorProduct Algebra

universe v v' u w w'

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
  LinearMap.subsingleton_quotient_range_dualMap_of_comp_eq_id hl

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

/-- The isomorphism `equivH1DualCotangentComplex` is compatible with homomorphisms of
presentations. -/
@[simp]
theorem equivH1DualCotangentComplex_map {P : Extension.{w} R S} {P' : Extension.{w'} R S}
    [FormallySmooth R P.Ring] [FormallySmooth R P'.Ring] (f : P.Hom P')
    (x : P'.H1DualCotangentComplex) :
    P.equivH1DualCotangentComplex (H1DualCotangentComplex.map f x) =
      P'.equivH1DualCotangentComplex x := by
  rw [P.equivH1DualCotangentComplex_apply P.defaultHom,
    P'.equivH1DualCotangentComplex_apply (f.comp P.defaultHom),
    H1DualCotangentComplex.map_comp_apply]

/-- The isomorphism `equivH1DualCotangentComplex` is compatible with the comparison isomorphisms of
two formally smooth presentations. -/
@[simp]
theorem equivH1DualCotangentComplex_equivOfFormallySmooth {P : Extension.{w} R S}
    {P' : Extension.{w'} R S} [FormallySmooth R P.Ring] [FormallySmooth R P'.Ring]
    (x : P.H1DualCotangentComplex) :
    P'.equivH1DualCotangentComplex (H1DualCotangentComplex.equivOfFormallySmooth P P' x) =
      P.equivH1DualCotangentComplex x := by
  rw [P'.equivH1DualCotangentComplex_apply P'.defaultHom,
    P.equivH1DualCotangentComplex_apply P.defaultHom,
    H1DualCotangentComplex.map_equivOfFormallySmooth P.defaultHom]

/-- For the standard presentation, `equivH1DualCotangentComplex` is the identity. -/
@[simp]
theorem equivH1DualCotangentComplex_self (x : TauCeti.Algebra.H1DualCotangentComplex R S) :
    (Generators.self R S).toExtension.equivH1DualCotangentComplex x = x := by
  rw [equivH1DualCotangentComplex_apply _ (.id _), H1DualCotangentComplex.map_id,
    LinearMap.id_apply]

variable (T) (N : Type*) [AddCommGroup N] [Module S N] [Module T N] [IsScalarTower S T N]

/-- If `S` has finite projective conormal module over `R`, then `coeffH1Cotangent.toHom` is
bijective for the standard presentation. -/
private theorem toHom_self_bijective [h : HasFiniteProjectiveConormal.{v} R S] :
    Function.Bijective
      (coeffH1Cotangent.toHom T N (Generators.self R S).toExtension) := by
  -- The conormal module of the standard presentation need not be finite, so we compare it with a
  -- presentation whose conormal module is finite projective.
  obtain ⟨P, _, _, _⟩ := h.exists_extension
  let e := P.equivH1DualCotangentComplex
  have h : LinearEquiv.congrLeft N S e.symm ∘ coeffH1Cotangent.toHom T N _ =
      coeffH1Cotangent.toHom T N P ∘ coeffH1Cotangent.map T N P.defaultHom := by
    refine funext fun x ↦ LinearMap.ext fun φ ↦ ?_
    rw [Function.comp_apply, Function.comp_apply, coeffH1Cotangent.toHom_map,
      LinearMap.comp_apply, ← P.equivH1DualCotangentComplex_apply,
      LinearEquiv.congrLeft_apply_apply, LinearEquiv.symm_symm]
  rw [← (LinearEquiv.congrLeft N S e.symm).bijective.of_comp_iff', h]
  exact (coeffH1Cotangent.toHom_bijective T N P).comp
    (coeffH1Cotangent.map_bijective_of_formallySmooth T N P.defaultHom)

variable [hS : HasFiniteProjectiveConormal.{v} R S]

/-- **The universal property of `H¹(L^∨)`.** If `S` has finite projective conormal module over `R`,
then `H⁻¹(N ⊗ L)`, computed by any formally smooth presentation, is the module of `S`-linear maps
`H¹(L^∨) → N`. -/
def coeffH1CotangentEquivHom (P : Extension.{w} R S) [FormallySmooth R P.Ring] :
    P.coeffH1Cotangent T N ≃ₗ[T] TauCeti.Algebra.H1DualCotangentComplex R S →ₗ[S] N :=
  coeffH1Cotangent.equivOfFormallySmooth T N P _ ≪≫ₗ .ofBijective _ (toHom_self_bijective T N)

/-- The isomorphism `coeffH1CotangentEquivHom` does not depend on the universe in
`TauCeti.Algebra.HasFiniteProjectiveConormal`. -/
theorem coeffH1CotangentEquivHom_universe_eq [hS' : HasFiniteProjectiveConormal.{v'} R S]
    (P : Extension.{w} R S) [FormallySmooth R P.Ring] :
    P.coeffH1CotangentEquivHom (hS := hS) T N = P.coeffH1CotangentEquivHom (hS := hS') T N :=
  -- By definition, the instance is only used in a proof.
  (rfl)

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

/-- The isomorphism `coeffH1CotangentEquivHom` is compatible with the comparison isomorphisms of two
formally smooth presentations. -/
@[simp]
theorem coeffH1CotangentEquivHom_equivOfFormallySmooth {P : Extension.{w} R S}
    {P' : Extension.{w'} R S} [FormallySmooth R P.Ring] [FormallySmooth R P'.Ring]
    (x : P.coeffH1Cotangent T N) :
    P'.coeffH1CotangentEquivHom T N (coeffH1Cotangent.equivOfFormallySmooth T N P P' x) =
      P.coeffH1CotangentEquivHom T N x := by
  obtain ⟨y, rfl⟩ :=
    (coeffH1Cotangent.map_bijective_of_formallySmooth T N P.defaultHom).surjective x
  rw [coeffH1Cotangent.equivOfFormallySmooth_map _ P'.defaultHom, coeffH1CotangentEquivHom_map,
    coeffH1CotangentEquivHom_map]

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
  simp

/-- The isomorphism `coeffH1CotangentEquivHom` is natural in the coefficients. -/
@[simp]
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
  [Algebra S T] [Algebra R T] [IsScalarTower R S T] [hS : HasFiniteProjectiveConormal.{v} R S]

/-- The homomorphism of standard presentations over `S → T`. -/
private def selfHom (R S T : Type*) [CommRing R] [CommRing S] [CommRing T] [Algebra R S]
    [Algebra R T] [Algebra S T] [IsScalarTower R S T] :
    (Generators.self R S).toExtension.Hom (Generators.self R T).toExtension :=
  (Generators.defaultHom _ _).toExtensionHom

/-- The canonical map from `H¹(L^∨)` for `T` to `T ⊗[S] H¹(L^∨)` for `S`, dual to the map of
cotangent complexes. It corresponds to the image in `H⁻¹` for `T` of the element of `H⁻¹` for `S`
given by `x ↦ 1 ⊗ x`, both with coefficients in `T ⊗[S] H¹(L^∨)`. It is characterized by
`Algebra.Extension.coeffH1Cotangent.toHom_map_eq_comp_toBaseChange`. -/
def H1DualCotangentComplex.toBaseChange :
    Algebra.H1DualCotangentComplex R T →ₗ[T] T ⊗[S] Algebra.H1DualCotangentComplex R S :=
  Extension.coeffH1Cotangent.toHom T _ (Generators.self R T).toExtension <|
    coeffH1Cotangent.map T _ (selfHom R S T) <|
      (coeffH1CotangentEquivHom T _ (Generators.self R S).toExtension).symm
        (TensorProduct.mk S T _ 1)

/-- The map `toBaseChange` does not depend on the universe in
`TauCeti.Algebra.HasFiniteProjectiveConormal`. -/
theorem H1DualCotangentComplex.toBaseChange_universe_eq
    [hS' : HasFiniteProjectiveConormal.{v'} R S] :
    toBaseChange (hS := hS) R S T = toBaseChange (hS := hS') R S T :=
  -- By definition, the instance is only used in a proof.
  (rfl)

variable {R S T} {A N : Type*} [CommRing A] [Algebra S A] [Algebra T A] [AddCommGroup N]
  [Module S N] [Module T N] [Module A N] [IsScalarTower S T N] [IsScalarTower S A N]
  [IsScalarTower T A N]

/-- The case of `Algebra.Extension.coeffH1Cotangent.toHom_map_eq_comp_toBaseChange` for the
homomorphism of standard presentations. -/
private theorem toHom_map_selfHom (x : (Generators.self R S).toExtension.coeffH1Cotangent A N) :
    coeffH1Cotangent.toHom A N _ (coeffH1Cotangent.map A N (selfHom R S T) x) =
      (coeffH1CotangentEquivHom A N _ x).liftBaseChange T ∘ₗ
        Algebra.H1DualCotangentComplex.toBaseChange R S T := by
  -- Neither side depends on `A`, so `A` may be taken to be `T`.
  rw [← coeffH1Cotangent.toHom_changeScalars T, coeffH1Cotangent.changeScalars_map,
    ← coeffH1CotangentEquivHom_changeScalars T]
  obtain ⟨h, hx⟩ := (coeffH1CotangentEquivHom T N _).symm.surjective
    (coeffH1Cotangent.changeScalars T x)
  rw [← hx, LinearEquiv.apply_symm_apply]
  -- By naturality in `N`, it is enough to treat the map `x ↦ 1 ⊗ x`.
  have hh : (h.liftBaseChange T).restrictScalars S ∘ₗ TensorProduct.mk S T _ 1 = h :=
    LinearMap.ext (LinearMap.liftBaseChange_one_tmul T h)
  conv_lhs => rw [← hh]
  rw [coeffH1CotangentEquivHom_symm_comp, coeffH1Cotangent.map_mapCoeff,
    coeffH1Cotangent.toHom_mapCoeff, LinearMap.restrictScalars_self,
    Algebra.H1DualCotangentComplex.toBaseChange]

omit [IsScalarTower R S T] in
/-- **The characterization of `toBaseChange`.** Let `f` be a homomorphism of formally smooth
presentations over `S → T`, and let `N` be a module over a `T`-algebra `A`. The pairing with the
image under `f` of an element `x` of `H⁻¹(N ⊗ L)` for `S` is the composite of
`TauCeti.Algebra.H1DualCotangentComplex.toBaseChange` and the linear map attached to `x`. -/
theorem _root_.Algebra.Extension.coeffH1Cotangent.toHom_map_eq_comp_toBaseChange
    {P : Extension.{w} R S} {Q : Extension.{w'} R T} [FormallySmooth R P.Ring]
    [FormallySmooth R Q.Ring] (f : P.Hom Q) (x : P.coeffH1Cotangent A N) :
    haveI := f.isScalarTower
    coeffH1Cotangent.toHom A N Q (coeffH1Cotangent.map A N f x) =
      (P.coeffH1CotangentEquivHom A N x).liftBaseChange T ∘ₗ
        Algebra.H1DualCotangentComplex.toBaseChange R S T ∘ₗ
          Q.equivH1DualCotangentComplex.toLinearMap := by
  have := f.isScalarTower
  -- Both sides are compatible with homomorphisms of presentations, so `f` may be taken to be the
  -- homomorphism of standard presentations.
  obtain ⟨x, rfl⟩ :=
    (coeffH1Cotangent.map_bijective_of_formallySmooth A N P.defaultHom).surjective x
  have hf : coeffH1Cotangent.map A N f (coeffH1Cotangent.map A N P.defaultHom x) =
      coeffH1Cotangent.map A N Q.defaultHom (coeffH1Cotangent.map A N (selfHom R S T) x) := by
    rw [← coeffH1Cotangent.map_comp_apply, ← coeffH1Cotangent.map_comp_apply,
      coeffH1Cotangent.map_eq]
  rw [hf, coeffH1Cotangent.toHom_map, toHom_map_selfHom, coeffH1CotangentEquivHom_map]
  exact LinearMap.ext fun φ ↦ by simp [Q.equivH1DualCotangentComplex_apply Q.defaultHom]

omit [IsScalarTower R S T] in
/-- For a homomorphism `f` of formally smooth presentations over `S → T`, the map induced by `f`
from `H⁻¹(N ⊗ L)` for `S` to `H⁻¹(N ⊗ L)` for `T` is composition with
`TauCeti.Algebra.H1DualCotangentComplex.toBaseChange`. -/
theorem _root_.Algebra.Extension.coeffH1CotangentEquivHom_map_eq_comp_toBaseChange
    [HasFiniteProjectiveConormal.{v'} R T] {P : Extension.{w} R S} {Q : Extension.{w'} R T}
    [FormallySmooth R P.Ring] [FormallySmooth R Q.Ring] (f : P.Hom Q)
    (x : P.coeffH1Cotangent A N) :
    haveI := f.isScalarTower
    Q.coeffH1CotangentEquivHom A N (coeffH1Cotangent.map A N f x) =
      (P.coeffH1CotangentEquivHom A N x).liftBaseChange T ∘ₗ
        Algebra.H1DualCotangentComplex.toBaseChange R S T := by
  have := f.isScalarTower
  refine LinearMap.ext fun φ ↦ ?_
  obtain ⟨φ, rfl⟩ := Q.equivH1DualCotangentComplex.surjective φ
  simp [coeffH1Cotangent.toHom_map_eq_comp_toBaseChange]

namespace H1DualCotangentComplex

@[simp]
theorem toBaseChange_self (x : Algebra.H1DualCotangentComplex R S) :
    toBaseChange R S S x = 1 ⊗ₜ x := by
  let P := (Generators.self R S).toExtension
  -- The map `x ↦ 1 ⊗ x`, whose extension to `S ⊗[S] H¹(L^∨)` is the identity.
  let h : Algebra.H1DualCotangentComplex R S →ₗ[S] S ⊗[S] Algebra.H1DualCotangentComplex R S :=
    (LinearMap.liftBaseChangeEquiv S).symm .id
  have hP := coeffH1CotangentEquivHom_map_eq_comp_toBaseChange (.id P)
    ((P.coeffH1CotangentEquivHom S _).symm h)
  have hh : h.liftBaseChange S = LinearMap.id :=
    (LinearMap.liftBaseChangeEquiv S).apply_symm_apply .id
  rw [coeffH1Cotangent.map_id, LinearMap.id_apply, LinearEquiv.apply_symm_apply, hh,
    LinearMap.id_comp] at hP
  exact (LinearMap.congr_fun hP x).symm.trans (LinearMap.liftBaseChangeEquiv_symm_apply S .id x)

/-- The maps `toBaseChange` are transitive for a tower `S → T → U`. -/
theorem toBaseChange_trans (U : Type*) [CommRing U] [Algebra R U] [Algebra S U] [Algebra T U]
    [IsScalarTower R T U] [IsScalarTower S T U]
    [HasFiniteProjectiveConormal.{v'} R T] (x : Algebra.H1DualCotangentComplex R U) :
    haveI : IsScalarTower R S U := .to₁₂₄ R S T U
    toBaseChange R S U x = AlgebraTensorModule.cancelBaseChange S T U U _
      ((toBaseChange R S T).baseChange U (toBaseChange R T U x)) := by
  have : IsScalarTower R S U := .to₁₂₄ R S T U
  -- The map `x ↦ 1 ⊗ x`, whose extension to `U ⊗[S] H¹(L^∨)` is the identity.
  let h : Algebra.H1DualCotangentComplex R S →ₗ[S] U ⊗[S] Algebra.H1DualCotangentComplex R S :=
    (LinearMap.liftBaseChangeEquiv U).symm .id
  obtain ⟨y, hy⟩ :=
    ((Generators.self R S).toExtension.coeffH1CotangentEquivHom U _).surjective h
  -- Compute the pairing with the image of `y` for `U` directly, and through its image for `T`.
  have hx : h.liftBaseChange U (toBaseChange R S U x) =
      (h.liftBaseChange T ∘ₗ toBaseChange R S T).liftBaseChange U (toBaseChange R T U x) := by
    have hU := coeffH1Cotangent.toHom_map_eq_comp_toBaseChange
      ((selfHom R T U).comp (selfHom R S T)) y
    rw [coeffH1Cotangent.map_comp_apply, coeffH1Cotangent.toHom_map_eq_comp_toBaseChange,
      coeffH1CotangentEquivHom_map_eq_comp_toBaseChange, hy] at hU
    simpa using (LinearMap.congr_fun hU x).symm
  have h₁ : h.liftBaseChange U = LinearMap.id :=
    (LinearMap.liftBaseChangeEquiv U).apply_symm_apply .id
  have h₂ : (h.liftBaseChange T).liftBaseChange U =
      (AlgebraTensorModule.cancelBaseChange S T U U _).toLinearMap := by
    ext
    simp [h]
  rwa [LinearMap.liftBaseChange_comp, h₁, h₂] at hx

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

variable (R S T) in
/-- The isomorphism `equivBaseChange` does not depend on the universe in
`TauCeti.Algebra.HasFiniteProjectiveConormal`. -/
theorem equivBaseChange_universe_eq [hS' : HasFiniteProjectiveConormal.{v'} R S] :
    equivBaseChange (hS := hS) R S T = equivBaseChange (hS := hS') R S T :=
  -- By definition, the instance is only used in a proof.
  (rfl)

@[simp]
theorem equivBaseChange_apply (x : Algebra.H1DualCotangentComplex R T) :
    equivBaseChange R S T x = toBaseChange R S T x :=
  (rfl)

@[simp]
theorem equivBaseChange_symm_toBaseChange (x : Algebra.H1DualCotangentComplex R T) :
    (equivBaseChange R S T).symm (toBaseChange R S T x) = x := by
  rw [← equivBaseChange_apply, LinearEquiv.symm_apply_apply]

@[simp]
theorem toBaseChange_equivBaseChange_symm (x : T ⊗[S] Algebra.H1DualCotangentComplex R S) :
    toBaseChange R S T ((equivBaseChange R S T).symm x) = x := by
  rw [← equivBaseChange_apply, LinearEquiv.apply_symm_apply]

end H1DualCotangentComplex

end SmoothPullback

end TauCeti.Algebra
