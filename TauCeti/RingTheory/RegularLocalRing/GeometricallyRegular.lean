/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Shrink
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import TauCeti.FieldTheory.PurelyInseparable.TensorProduct
public import TauCeti.RingTheory.RegularLocalRing.Basic
public import TauCeti.RingTheory.Smooth.Regular

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.FieldTheory.Normal.FixedField
import TauCeti.RingTheory.RingHom.FaithfullyFlat
import TauCeti.RingTheory.Flat.Noetherian
import TauCeti.RingTheory.RegularLocalRing.Descent

/-!
# Geometrically regular algebras over a field

An algebra `B` over a field `k` is *geometrically regular* if `B` is Noetherian and the base
change `L ⊗[k] B` is a regular ring for every finite purely inseparable extension `L / k`
(Stacks, Definition 10.166.2, in the form of Lemma 10.166.1). Stacks, Lemma 10.166.1, shows that
this is equivalent to regularity of `L ⊗[k] B` for every finitely generated field extension
`L / k`; that equivalence is not proved here. Geometric regularity of the fibres is the condition
defining regular ring maps, G-rings and excellent rings.

Regularity of `B` itself does not suffice: a nontrivial finite purely inseparable extension `L / k`
is a field, hence regular, but `L ⊗[k] L` is not reduced, so `L` is not geometrically regular over
`k`.

## Main definitions and results

* `TauCeti.Excellence.GeometricallyRegular k B`: `B` is a geometrically regular `k`-algebra.
* `TauCeti.Excellence.GeometricallyRegular.isRegularRing`: a geometrically regular algebra is a
  regular ring.
* `TauCeti.Excellence.GeometricallyRegular.isRegularRing_tensorProduct'`: the base change to a
  finite purely inseparable extension in any universe is a regular ring.
* `TauCeti.Excellence.GeometricallyRegular.isRegularRing_tensorProduct_of_finite`: base change
  to any finite field extension is a regular ring.
* `AlgEquiv.geometricallyRegular`: geometric regularity is invariant under isomorphisms of
  `k`-algebras.
* `TauCeti.Excellence.GeometricallyRegular.of_faithfullyFlat`: geometric regularity descends
  along faithfully flat maps of `k`-algebras, including Noetherianity.
* `TauCeti.Excellence.GeometricallyRegular.of_smooth`: a smooth `k`-algebra is geometrically
  regular; this covers `k` itself, the zero algebra and polynomial rings in finitely many
  variables.
* `TauCeti.Excellence.GeometricallyRegular.of_isSeparable`: a finite separable field extension is
  geometrically regular.
* `TauCeti.Excellence.GeometricallyRegular.surjective_algebraMap_of_algHom`: a nonzero
  geometrically regular `k`-algebra receives no `k`-algebra map from a nontrivial finite purely
  inseparable extension of `k`.
* `TauCeti.Excellence.geometricallyRegular_iff_isSeparable`: a finite purely inseparable extension
  is geometrically regular exactly when it is separable, that is, trivial.
* `TauCeti.Excellence.geometricallyRegular_tensorProduct_iff_of_bijective`: geometric regularity
  is unchanged by base change along an isomorphism of fields `k → K`.
* `TauCeti.Excellence.GeometricallyRegular.of_isLocalization`: a localization of a field is
  geometrically regular.
* `TauCeti.Excellence.GeometricallyRegular.localization`: geometric regularity is preserved by
  localizing the algebra.
* `Ideal.geometricallyRegular_fiber_iff_of_isLocalization`: geometric regularity of the fibre
  is unchanged by localizing the base at a submonoid disjoint from the prime.
* `TauCeti.Excellence.not_geometricallyRegular_trivSqZeroExt`: the dual numbers `k[ε]/(ε²)` are
  not geometrically regular.

## References

* The Stacks Project, Section 10.166 (Geometrically regular algebras), Lemma 10.166.1 and
  Definition 10.166.2.
* The Stacks Project, Lemma 15.42.7, Tag 07NT, for the faithfully flat descent argument.
-/

public section

universe u v w

open TensorProduct

namespace TauCeti.Excellence

/-- An algebra `B` over a field `k` is *geometrically regular* if `B` is Noetherian and
`L ⊗[k] B` is a regular ring for every finite purely inseparable field extension `L / k`
(Stacks, Definition 10.166.2, in the form of Lemma 10.166.1). The extensions `L` range over the
universe of `k`; `GeometricallyRegular.isRegularRing_tensorProduct'` removes that restriction. -/
class GeometricallyRegular (k : Type u) (B : Type v) [Field k] [CommRing B] [Algebra k B] :
    Prop where
  /-- A geometrically regular algebra is Noetherian. -/
  isNoetherianRing : IsNoetherianRing B
  /-- The base change of a geometrically regular algebra to a finite purely inseparable extension
  of the base field is a regular ring. -/
  isRegularRing_tensorProduct (L : Type u) [Field L] [Algebra k L] [Module.Finite k L]
    [IsPurelyInseparable k L] : IsRegularRing (L ⊗[k] B)

attribute [instance] GeometricallyRegular.isRegularRing_tensorProduct

namespace GeometricallyRegular

variable {k : Type u} {B : Type v} {B' : Type w} [Field k] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B']

variable (k) in
/-- A geometrically regular algebra is a regular ring: take `L = k`. -/
theorem isRegularRing [GeometricallyRegular k B] : IsRegularRing B :=
  .of_ringEquiv (Algebra.TensorProduct.lid k B).toRingEquiv

/-- The extensions `L` in the definition range over the universe of `k`, but the base change to a
finite purely inseparable extension `L / k` in any universe is a regular ring: `L` has a copy
`Shrink L` in the universe of `k`. -/
theorem isRegularRing_tensorProduct' [GeometricallyRegular k B] (L : Type*) [Field L]
    [Algebra k L] [Module.Finite k L] [IsPurelyInseparable k L] : IsRegularRing (L ⊗[k] B) := by
  have : Small.{u} L := Module.Finite.small k L
  let e : Shrink.{u} L ≃ₐ[k] L := Shrink.algEquiv k L
  have : Module.Finite k (Shrink.{u} L) := .equiv e.symm.toLinearEquiv
  have : IsPurelyInseparable k (Shrink.{u} L) := e.symm.isPurelyInseparable
  exact .of_ringEquiv (Algebra.TensorProduct.congr e AlgEquiv.refl).toRingEquiv

/-- Base change of a geometrically regular `k`-algebra `B` along a finite field extension
`L / k` is a regular ring (Stacks, Lemma 10.166.1). -/
theorem isRegularRing_tensorProduct_of_finite [GeometricallyRegular k B] (L : Type*)
    [Field L] [Algebra k L] [Module.Finite k L] : IsRegularRing (L ⊗[k] B) := by
  -- In the normal closure, separate the purely inseparable and Galois steps.
  let E := IntermediateField.normalClosure k L (AlgebraicClosure L)
  let M := IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[k] E))
  have : IsPurelyInseparable k M := IntermediateField.isPurelyInseparable_fixedField_top k E
  have : IsGalois M E := IsGalois.of_fixed_field E (⊤ : Subgroup (E ≃ₐ[k] E))
  have : IsRegularRing (M ⊗[k] B) := isRegularRing_tensorProduct' M
  have : Algebra.FormallyEtale M E := .of_isSeparable M E
  have : Algebra.Etale M E :=
    ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  have : IsRegularRing (B ⊗[k] E) := by
    let e := (Algebra.TensorProduct.comm M (M ⊗[k] B) E).trans
      (Algebra.TensorProduct.cancelBaseChange k M M E B)
    -- Select the ring structure for the tensor product of the two algebra modules.
    refine @IsRegularRing.of_ringEquiv _
      (Algebra.TensorProduct.instCommRing (R := M) (A := M ⊗[k] B) (B := E)) _ _
      (e.toRingEquiv.trans (Algebra.TensorProduct.comm k E B).toRingEquiv) ?_
    exact IsRegularRing.of_smooth (R := M ⊗[k] B)
  have hDesc : IsRegularRing (B ⊗[k] L) := IsRegularRing.tensorProduct_of_faithfullyFlat B E
  exact .of_ringEquiv (Algebra.TensorProduct.comm k B L).toRingEquiv

/-- Geometric regularity is invariant under isomorphisms of `k`-algebras. -/
theorem _root_.AlgEquiv.geometricallyRegular (e : B ≃ₐ[k] B') [GeometricallyRegular k B] :
    GeometricallyRegular k B' where
  isNoetherianRing :=
    have := ‹GeometricallyRegular k B›.isNoetherianRing
    isNoetherianRing_of_ringEquiv B e.toRingEquiv
  isRegularRing_tensorProduct L _ _ _ _ :=
    .of_ringEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[k] L) e).toRingEquiv

/-- Geometric regularity descends along a faithfully flat homomorphism of algebras over a
field. Noetherianity of the source algebra follows by descent. -/
theorem of_faithfullyFlat {C : Type*} [CommRing C] [Algebra k C] [Algebra B C]
    [IsScalarTower k B C] [Module.FaithfullyFlat B C] [GeometricallyRegular k C] :
    GeometricallyRegular k B where
  isNoetherianRing := by
    have := (inferInstance : GeometricallyRegular k C).isNoetherianRing
    exact .of_faithfullyFlat C
  isRegularRing_tensorProduct L _ _ _ _ := by
    have hf : (IsScalarTower.toAlgHom k B C).toRingHom.FaithfullyFlat :=
      RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
    let f := Algebra.TensorProduct.lTensor (S := k) L (IsScalarTower.toAlgHom k B C)
    let : Algebra (L ⊗[k] B) (L ⊗[k] C) := f.toAlgebra
    have : Module.FaithfullyFlat (L ⊗[k] B) (L ⊗[k] C) := hf.lTensor (S := k) L
    exact IsRegularRing.of_faithfullyFlat (S := L ⊗[k] C)

/-- A smooth algebra over a field is geometrically regular: its base change to any field is smooth
over that field, hence regular. -/
instance (priority := 100) of_smooth [Algebra.Smooth k B] : GeometricallyRegular k B where
  isNoetherianRing := Algebra.FiniteType.isNoetherianRing k B
  isRegularRing_tensorProduct L _ _ _ _ := IsRegularRing.of_smooth (R := L)

/-- A finite separable field extension is geometrically regular, being étale over the base. -/
instance (priority := 100) of_isSeparable (K : Type v) [Field K] [Algebra k K] [Module.Finite k K]
    [Algebra.IsSeparable k K] : GeometricallyRegular k K :=
  have : Algebra.FormallyEtale k K := .of_isSeparable k K
  have : Algebra.Etale k K :=
    ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  inferInstance

/-- A nonzero geometrically regular `k`-algebra `B` receives no `k`-algebra map from a nontrivial
finite purely inseparable extension `L / k`: if `f : L →ₐ[k] B` exists, then `L = k`. Indeed
`L ⊗[k] L` embeds into the regular, hence reduced, ring `L ⊗[k] B`. -/
theorem surjective_algebraMap_of_algHom [GeometricallyRegular k B] [Nontrivial B] (L : Type u)
    [Field L] [Algebra k L] [Module.Finite k L] [IsPurelyInseparable k L] (f : L →ₐ[k] B) :
    Function.Surjective (algebraMap k L) :=
  have : IsReduced (L ⊗[k] L) :=
    isReduced_of_injective (Algebra.TensorProduct.map (AlgHom.id k L) f)
      (TensorProduct.map_injective_of_flat_flat _ _ Function.injective_id f.toRingHom.injective)
  IsPurelyInseparable.surjective_algebraMap_of_isReduced_tensorProduct k L

/-- Geometrically regular algebras remain geometrically regular after localization. -/
theorem localization [Algebra B B'] [IsScalarTower k B B'] (h : GeometricallyRegular k B)
    (M : Submonoid B) [IsLocalization M B'] : GeometricallyRegular k B' where
  isNoetherianRing := IsLocalization.isNoetherianRing M B' h.isNoetherianRing
  isRegularRing_tensorProduct L _ _ _ _ := by
    let := h
    let f := Algebra.TensorProduct.lTensor (S := L) L (IsScalarTower.toAlgHom k B B')
    let : Algebra (L ⊗[k] B) (L ⊗[k] B') := f.toAlgebra
    have : IsScalarTower L (L ⊗[k] B) (L ⊗[k] B') := .of_algebraMap_eq' f.comp_algebraMap.symm
    have := IsLocalization.tensorProduct_tensorProduct_right k L M B' (by ext b; rfl)
    exact IsRegularRing.of_isLocalization
      (M.map (Algebra.TensorProduct.includeRight (R := k) (A := L))) _

end GeometricallyRegular

/-- A finite purely inseparable extension `L / k` is geometrically regular if and only if it is
separable, that is, if and only if `L = k`. -/
theorem geometricallyRegular_iff_isSeparable {k : Type u} [Field k] (L : Type u) [Field L]
    [Algebra k L] [Module.Finite k L] [IsPurelyInseparable k L] :
    GeometricallyRegular k L ↔ Algebra.IsSeparable k L := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ .of_isSeparable L⟩
  have hs := GeometricallyRegular.surjective_algebraMap_of_algHom L (AlgHom.id k L)
  exact AlgEquiv.Algebra.isSeparable
    (AlgEquiv.ofBijective (Algebra.ofId k L) ⟨(algebraMap k L).injective, hs⟩)

/-- The dual numbers `k[ε]/(ε²)` over a field `k` are not geometrically regular: they are not even
reduced. -/
theorem not_geometricallyRegular_trivSqZeroExt (k : Type u) [Field k] :
    ¬ GeometricallyRegular k (TrivSqZeroExt k k) := by
  intro h
  have := h.isRegularRing k
  have hε : IsNilpotent (TrivSqZeroExt.inr 1 : TrivSqZeroExt k k) :=
    ⟨2, by rw [pow_two, TrivSqZeroExt.inr_mul_inr]⟩
  simpa using congrArg TrivSqZeroExt.snd hε.eq_zero

/-- Geometric regularity does not see an isomorphism of base fields: if `algebraMap k K` is
bijective, then `K ⊗[k] B` is geometrically regular over `K` if and only if `B` is geometrically
regular over `k`. -/
theorem geometricallyRegular_tensorProduct_iff_of_bijective {k : Type u} {K : Type w} [Field k]
    [Field K] [Algebra k K] (h : Function.Bijective (algebraMap k K)) (B : Type v) [CommRing B]
    [Algebra k B] : GeometricallyRegular K (K ⊗[k] B) ↔ GeometricallyRegular k B := by
  let e : k ≃ₐ[k] K := AlgEquiv.ofBijective (Algebra.ofId k K) h
  let φ : K ⊗[k] B ≃ₐ[k] B :=
    (Algebra.TensorProduct.congr e.symm AlgEquiv.refl).trans (Algebra.TensorProduct.lid k B)
  refine ⟨fun hK ↦ ⟨?_, fun L _ _ _ _ ↦ ?_⟩, fun hk ↦ ⟨?_, fun L _ _ _ _ ↦ ?_⟩⟩
  · have := hK.isNoetherianRing
    exact isNoetherianRing_of_ringEquiv _ φ.toRingEquiv
  · -- Make `L` a `K`-algebra through `K ≃ k`, and cancel the base change along `k → K`.
    let : Algebra K L := ((algebraMap k L).comp e.symm.toRingHom).toAlgebra
    have : IsScalarTower k K L := .of_algebraMap_eq fun x ↦
      congrArg (algebraMap k L) (e.symm_apply_apply x).symm
    have : Module.Finite K L := .of_restrictScalars_finite k K L
    have : IsPurelyInseparable K L := .tower_top k K L
    have := GeometricallyRegular.isRegularRing_tensorProduct' (k := K) (B := K ⊗[k] B) L
    exact .of_ringEquiv (Algebra.TensorProduct.cancelBaseChange k K K L B).toRingEquiv
  · have := hk.isNoetherianRing
    exact isNoetherianRing_of_ringEquiv _ φ.symm.toRingEquiv
  · let : Algebra k L := ((algebraMap K L).comp (algebraMap k K)).toAlgebra
    have : IsScalarTower k K L := .of_algebraMap_eq fun _ ↦ rfl
    have : Module.Finite k K := .of_surjective (Algebra.linearMap k K) h.2
    have : Module.Finite k L := .trans K L
    have : IsPurelyInseparable k K := e.isPurelyInseparable
    have : IsPurelyInseparable k L := .trans k K L
    have := GeometricallyRegular.isRegularRing_tensorProduct' (k := k) (B := B) L
    exact .of_ringEquiv (Algebra.TensorProduct.cancelBaseChange k K K L B).symm.toRingEquiv

/-- Over a localization `R'` of the base, the fibre at a prime `p'` is geometrically regular
if and only if the fibre over its contraction to `R` is geometrically regular. -/
theorem _root_.Ideal.geometricallyRegular_fiber_iff_of_isLocalization {R R' B : Type*}
    [CommRing R] [CommRing R'] [CommRing B] [Algebra R R'] [Algebra R B]
    [Algebra R' B] [IsScalarTower R R' B] (p' : Ideal R') [p'.IsPrime]
    (M : Submonoid R) [IsLocalization M R'] :
    GeometricallyRegular p'.ResidueField (p'.Fiber B) ↔
      GeometricallyRegular (p'.under R).ResidueField ((p'.under R).Fiber B) := by
  let p := p'.under R
  let : Algebra p.ResidueField p'.ResidueField :=
    (Ideal.ResidueField.map p p' (algebraMap R R') rfl).toAlgebra
  have : IsScalarTower R p.ResidueField p'.ResidueField := .of_algebraMap_eq fun r ↦
    (IsScalarTower.algebraMap_apply R R' _ r).trans
      (Ideal.ResidueField.map_algebraMap p p' _ rfl r).symm
  have hκ : Function.Bijective (algebraMap p.ResidueField p'.ResidueField) :=
    (RingHom.surjectiveOnStalks_of_isLocalization M R').residueFieldMap_bijective p p' rfl
  have : TensorProduct.CompatibleSMul R R' p'.ResidueField B :=
    IsLocalization.tensorProduct_compatibleSMul M R' _ _
  -- `κ(p') ⊗[κ(p)] (κ(p) ⊗[R] B) ≃ κ(p') ⊗[R] B ≃ κ(p') ⊗[R'] B`.
  let e := (Algebra.TensorProduct.cancelBaseChange R p.ResidueField p'.ResidueField
    p'.ResidueField B).trans (Algebra.TensorProduct.equivOfCompatibleSMul R R'
      p'.ResidueField p'.ResidueField B).symm
  refine ⟨fun _ ↦ ?_, fun h ↦ ?_⟩
  · exact (geometricallyRegular_tensorProduct_iff_of_bijective hκ _).mp
      e.symm.geometricallyRegular
  · have := (geometricallyRegular_tensorProduct_iff_of_bijective hκ _).mpr h
    exact e.geometricallyRegular

/-- A localization of a field `k` is geometrically regular over `k`: it is either zero or `k`
itself, and in both cases smooth over `k`. -/
theorem GeometricallyRegular.of_isLocalization {k : Type u} [Field k] (M : Submonoid k)
    (B : Type v) [CommRing B] [Algebra k B] [IsLocalization M B] : GeometricallyRegular k B := by
  by_cases h0 : (0 : k) ∈ M
  · have := IsLocalization.subsingleton (S := B) h0
    infer_instance
  · have : Algebra.Smooth k B := .of_equiv <| IsLocalization.atUnits k M (S := B) fun x hx ↦
      (isUnit_iff_ne_zero.mpr fun h ↦ h0 (h ▸ hx))
    infer_instance

/-! ### Checks -/

/-- A field is geometrically regular over itself. -/
example (k : Type u) [Field k] : GeometricallyRegular k k := inferInstance

/-- The zero algebra is geometrically regular. -/
example (k : Type u) [Field k] : GeometricallyRegular k (k ⧸ (⊤ : Ideal k)) := inferInstance

/-- Polynomial rings in finitely many variables are geometrically regular. -/
example (k : Type u) [Field k] (n : ℕ) : GeometricallyRegular k (MvPolynomial (Fin n) k) :=
  inferInstance

/-- A finite purely inseparable extension that is not separable is regular, being a field, but is
not geometrically regular. -/
example (k L : Type u) [Field k] [Field L] [Algebra k L] [Module.Finite k L]
    [IsPurelyInseparable k L] (h : ¬ Algebra.IsSeparable k L) : ¬ GeometricallyRegular k L :=
  (geometricallyRegular_iff_isSeparable L).not.mpr h

end TauCeti.Excellence
