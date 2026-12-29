/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Extension.Cotangent.BaseChange
import TauCeti.LinearAlgebra.Dimension.BaseChange
import TauCeti.RingTheory.Extension.BaseChange
import TauCeti.RingTheory.Extension.Basic
import TauCeti.RingTheory.Ideal.Cotangent.BaseChange
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Base change of the naive cotangent complex and of the conormal module

Mathlib's `Algebra.tensorH1CotangentOfFlat` is the flat base change of `H¹` of the naive cotangent
complex for the tensor product `T ⊗[R] A`. The first part of this file has the statement for any
pushout `B` of `T` and `A` over `R`, as a property of the canonical map:

* `Algebra.H1Cotangent.liftBaseChange_map_bijective_of_isPushout`: `B ⊗[A] H¹(L_{A/R})` is
  `H¹(L_{B/T})`.

The second part is on the conormal module of a presentation. Let `P → S` be a presentation of an
`R`-algebra `S`, with kernel `I`, and let `T` be an `R`-algebra. The base change
`T ⊗[R] P → T ⊗[R] S` is a presentation over `T`, with kernel `J`. Its cotangent space is always the
base change of the cotangent space of `P`
(`Algebra.Extension.isBaseChange_cotangentSpaceMap_toBaseChange`, from
`Algebra.Extension.tensorCotangentSpace` of Mathlib). For the conormal module, Mathlib has the
isomorphism `T ⊗[R] I/I² ≃ J/J²` when `T` is flat over `R`
(`Algebra.Extension.tensorCotangentOfFlat`).

This part proves it when instead `S` is flat over `R`, for every `T`:

* `Algebra.Extension.isBaseChange_cotangentMap_toBaseChange`: if `S` is flat over `R`, then
  `I/I² → J/J²` exhibits `J/J²` as the base change `(T ⊗[R] S) ⊗[S] I/I²`.

This is the case needed for a flat family `Spec S → Spec R` and an arbitrary change of base, a
fibre for instance. Flatness of `S` gives `T ⊗[R] I ≃ J`
(`Algebra.Extension.Hom.exists_isBaseChange_ker`), and the conormal module is then a cokernel
(`AlgHom.isBaseChange_mapCotangent`).

The statements are given for a homomorphism of presentations `f : P → Q` over a commutative square
of rings from `R → S` to `R' → S'` which is a pushout, `Q.Ring` being the base change of `P.Ring`
(`Algebra.Extension.Hom.isBaseChange_cotangentMap_of_flat`), and then for `Q = T ⊗[R] P`.

The conormal module of `T ⊗[R] P` is finite when that of `P` is. If `S` is flat over `R`, it is
projective when that of `P` is. Independently, and for every `S`, the same two statements hold for
the cotangent spaces of `P` and `T ⊗[R] P`.

## References

* The Stacks Project, Tag 00S0 (the naive cotangent complex; its base change is treated there for
  flat `T`). For a polynomial ring `P`, the conormal module `I/I²` is the term of degree one of
  the naive cotangent complex of the presentation, in homological numbering.
* L. Illusie, *Complexe cotangent et déformations I*, Lecture Notes in Mathematics 239, II 2.2
  (the related derived statement: base change of the cotangent complex of a flat algebra).
-/

public section

open TensorProduct

section H1

namespace Algebra

variable (R T A B : Type*) [CommRing R] [CommRing T] [CommRing A] [CommRing B] [Algebra R T]
  [Algebra R A] [Algebra R B] [Algebra T B] [Algebra A B] [IsScalarTower R T B]
  [IsScalarTower R A B] [Algebra.IsPushout R T A B] [Module.Flat R T]

/-- **Flat base change of `H¹` of the naive cotangent complex.** If `R → T` is flat and
`B = T ⊗[R] A`, then the map `B ⊗[A] H¹(L_{A/R}) ⟶ H¹(L_{B/T})` is bijective. -/
theorem H1Cotangent.liftBaseChange_map_bijective_of_isPushout :
    Function.Bijective ((H1Cotangent.map R T A B).liftBaseChange B) := by
  let := TensorProduct.rightAlgebra (R := R) (A := T) (B := A)
  let e : (T ⊗[R] A) ≃ₐ[T] B := IsPushout.equiv R T A B
  let E := (IsPushout.cancelBaseChange R T A B (H1Cotangent R A)) ≪≫ₗ
    tensorH1CotangentOfFlat R A T ≪≫ₗ H1Cotangent.mapEquiv T (T ⊗[R] A) B e
  have h : ⇑((H1Cotangent.map R T A B).liftBaseChange B) = E := by
    suffices ((H1Cotangent.map R T A B).liftBaseChange B).restrictScalars T ∘ₗ
        (IsPushout.cancelBaseChange R T A B (H1Cotangent R A)).symm.toLinearMap =
        (tensorH1CotangentOfFlat R A T ≪≫ₗ
          H1Cotangent.mapEquiv T (T ⊗[R] A) B e).toLinearMap by
      funext x
      simpa [E] using congr($this (IsPushout.cancelBaseChange R T A B (H1Cotangent R A) x))
    refine TensorProduct.AlgebraTensorModule.curry_injective (LinearMap.ext_ring ?_)
    refine LinearMap.ext fun m ↦ ?_
    -- Both sides are now maps on `H¹` induced by maps of presentations over the same `A ⟶ B`.
    let := e.toRingHom.toAlgebra
    have : IsScalarTower T (T ⊗[R] A) B := .of_algebraMap_eq' e.toAlgHom.comp_algebraMap.symm
    have : IsScalarTower A (T ⊗[R] A) B := .of_algebraMap_eq fun a ↦ by
      rw [TensorProduct.right_algebraMap_apply, RingHom.algebraMap_toAlgebra]
      simp [e, IsPushout.equiv_tmul]
    suffices H1Cotangent.map R T A B m =
        H1Cotangent.map T T (T ⊗[R] A) B (H1Cotangent.map R T A (T ⊗[R] A) m) by
      simpa [tensorH1CotangentOfFlat_tmul]
    rw [H1Cotangent.map, H1Cotangent.map, H1Cotangent.map,
      ← Extension.H1Cotangent.map_comp_apply, Extension.H1Cotangent.map_eq]
  rw [h]
  exact E.bijective

end Algebra

end H1

namespace Algebra.Extension

universe w w' u v u' v'

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
  {P : Extension.{w} R S}

section Hom

variable {R' : Type u'} {S' : Type v'} [CommRing R'] [CommRing S'] [Algebra R' S']
  {Q : Extension.{w'} R' S'}
  [Algebra R R'] [Algebra S S'] [Algebra R S'] [IsScalarTower R R' S']
  [IsScalarTower R S S'] [Algebra.IsPushout R S R' S'] [Module.Flat R S]

/-- **The conormal module of a presentation of a flat algebra commutes with base change.** Let
`S` be a flat `R`-algebra, `S' = R' ⊗[R] S`, and `f : P → Q` a homomorphism from a presentation of
`S` over `R`, with kernel `I`, to a presentation of `S'` over `R'`, with kernel `J`, whose ring is
the base change of the ring of `P`. Then `I / I² → J / J²` exhibits `J / J²` as the base change
`S' ⊗[S] I / I²`. Neither `R'` nor the conormal module is assumed flat. -/
theorem Hom.isBaseChange_cotangentMap_of_flat (f : P.Hom Q)
    (hf : IsBaseChange R' f.toAlgHom.toLinearMap) : IsBaseChange S' (Cotangent.map f) := by
  obtain ⟨ψ, hψ, hbc⟩ := f.exists_isBaseChange_ker hf
  refine .of_restrictScalars (R := R) (R' := R')
    (.restrictScalars_of_isPushout (TensorProduct.isBaseChange S P.Cotangent S')) ?_
  -- `P.Cotangent` is a type synonym of `P.ker.Cotangent`, and `Cotangent.map f` is defined as
  -- `Ideal.mapCotangent` for the kernels, so the square commutes by definition.
  exact (IsBaseChange.iff_of_equiv_comm (P.cotangentEquivCotangentKer.restrictScalars R)
    (Q.cotangentEquivCotangentKer.restrictScalars R') (LinearMap.ext fun x ↦ rfl)).mpr
    (f.toAlgHom.isBaseChange_mapCotangent f.ker_le_comap_ker hψ hbc)

end Hom

section BaseChange

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable (P) (T : Type*) [CommRing T] [Algebra R T]

/-- The cotangent space `(T ⊗[R] S) ⊗ Ω_{T ⊗ P/T}` of the base change of a presentation `P → S`
to an `R`-algebra `T` is the base change to `T ⊗[R] S` of the cotangent space `S ⊗ Ω_{P/R}`. -/
theorem isBaseChange_cotangentSpaceMap_toBaseChange :
    IsBaseChange (T ⊗[R] S) (CotangentSpace.map (P.toBaseChange T)) :=
  .of_restrictScalars (R := R) (R' := T)
    (.restrictScalars_of_isPushout (TensorProduct.isBaseChange S P.CotangentSpace _)) <|
    .of_equiv (P.tensorCotangentSpace T) fun x ↦ by simp

/-- **Base change of the conormal module.** For a presentation `P → S` of a flat `R`-algebra `S`,
with kernel `I`, and any `R`-algebra `T`, the conormal module of the base change `T ⊗[R] P` is the
base change to `T ⊗[R] S` of `I / I²`. -/
theorem isBaseChange_cotangentMap_toBaseChange [Module.Flat R S] :
    IsBaseChange (T ⊗[R] S) (Cotangent.map (P.toBaseChange T)) :=
  -- The ring of `P.baseChange` is `T ⊗[R] P.Ring` by definition, and the map is `x ↦ 1 ⊗ x`. The
  -- term `TensorProduct.isBaseChange R P.Ring T` has this type up to unfolding, but the kernel
  -- times out comparing the two linear maps; `.of_equiv` compares their values instead.
  (P.toBaseChange T).isBaseChange_cotangentMap_of_flat <| .of_equiv
    (LinearEquiv.refl T (T ⊗[R] P.Ring) : T ⊗[R] P.Ring ≃ₗ[T] (P.baseChange (T := T)).Ring)
    fun _ ↦ rfl

variable {P T}

/-- The cotangent space of the base change of a presentation is finite if the cotangent space of
the presentation is. -/
instance finite_cotangentSpace_baseChange [Module.Finite S P.CotangentSpace] :
    Module.Finite (T ⊗[R] S) (P.baseChange (T := T)).CotangentSpace :=
  (P.isBaseChange_cotangentSpaceMap_toBaseChange T).finite

/-- The cotangent space of the base change of a presentation is projective if the cotangent space
of the presentation is. -/
instance projective_cotangentSpace_baseChange [Module.Projective S P.CotangentSpace] :
    Module.Projective (T ⊗[R] S) (P.baseChange (T := T)).CotangentSpace :=
  .of_equiv (P.isBaseChange_cotangentSpaceMap_toBaseChange T).equiv

/-- The conormal module of the base change of a presentation is finite if the conormal module of
the presentation is. -/
instance finite_cotangent_baseChange [Module.Finite S P.Cotangent] :
    Module.Finite (T ⊗[R] S) (P.baseChange (T := T)).Cotangent := by
  -- The kernel of `T ⊗[R] P` is generated by the image of the kernel of `P`.
  have hs : Ideal.span (Set.range fun x : P.ker ↦ (P.toBaseChange T).toRingHom x) =
      (P.baseChange (T := T)).ker := by
    rw [P.ker_baseChange T, Ideal.map, Set.image_eq_range]
    -- Both sides are the span of the `1 ⊗ x`: `P.toBaseChange T` is `includeRight` by definition.
    rfl
  refine .of_surjective ((Cotangent.map (P.toBaseChange T)).liftBaseChange (T ⊗[R] S)) ?_
  rw [← LinearMap.range_eq_top, LinearMap.range_liftBaseChange]
  refine top_le_iff.1 ((Cotangent.span_eq_top_of_span_eq_ker _ hs).ge.trans
    (Submodule.span_mono ?_))
  exact Set.range_subset_iff.2 fun x ↦ ⟨.mk x, Cotangent.map_mk _ x⟩

/-- The conormal module of the base change of a presentation of a flat algebra is projective if
the conormal module of the presentation is. -/
instance projective_cotangent_baseChange [Module.Flat R S] [Module.Projective S P.Cotangent] :
    Module.Projective (T ⊗[R] S) (P.baseChange (T := T)).Cotangent :=
  .of_equiv (P.isBaseChange_cotangentMap_toBaseChange T).equiv

end BaseChange

end Algebra.Extension
