/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.RingTheory.Etale.Kaehler
import TauCeti.RingTheory.Derivation.Retraction

/-!
# Derivations along formally étale extensions

Let `R → S → T` be a tower of commutative rings and `N` a `T`-module. If `T` is formally
unramified over `S`, an `R`-derivation `T → N` is determined by its values on the image of `S`:
the difference of two such derivations agreeing on `S` is an `S`-derivation, hence factors through
`Ω[T⁄S]`, which vanishes. If `T` is formally étale over `S`, every `R`-derivation `S → N` extends
to an `R`-derivation `T → N`: the canonical isomorphism `T ⊗[S] Ω[S⁄R] ≃ Ω[T⁄R]`
(`KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale`) turns the `S`-linear map
`Ω[S⁄R] → N` classifying the derivation into a `T`-linear map `Ω[T⁄R] → N`.

The motivating case is a finite separable field extension `T/S`, which is formally étale by
`Algebra.FormallyEtale.of_isSeparable`: every derivation of `S` extends uniquely to `T`, in every
characteristic. Mathlib's `Differential.uniqueDifferentialAlgebraFiniteDimensional` gives this for
finite extensions of differential fields of characteristic zero, by a primitive element; here the
base and extension are arbitrary commutative rings and the derivations are module-valued.

## Main declarations

* `Derivation.eq_of_formallyUnramified`: two derivations of a formally unramified extension
  agreeing on the base are equal;
* `Derivation.apply_algHom_eq_of_formallyUnramified`: an `S`-algebra map out of a formally
  unramified `S`-algebra intertwines compatible derivations;
* `Derivation.extendOfFormallyEtale`: the extension of a derivation to a formally étale
  extension, with `Derivation.extendOfFormallyEtale_algebraMap` stating that it extends and
  `Derivation.extendOfFormallyEtale_algHom_apply` stating its naturality;
* `Derivation.span_range_extendOfFormallyEtale_eq_top_of_surjective`,
  `Derivation.span_range_extendOfFormallyEtale_eq_top`,
  `Derivation.span_range_extendOfFormallyEtale_eq_top_of_projective`: when
  `dualTensorHom S Ω[S⁄R] T` is surjective — in particular when `T` is flat over `S` and `Ω[S⁄R]`
  is finitely presented, or when `Ω[S⁄R]` is finite projective — these extensions span the
  derivations of `T`.
-/

public section

namespace Derivation

section Unramified

variable {R S T N : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R T] [Algebra S T]
  [AddCommGroup N] [Module T N] [Module R N]

/-- **Derivations of a formally unramified extension are determined on the base.** If `T` is
formally unramified over `S`, two `R`-derivations `T → N` that agree on the image of `S` are
equal. -/
theorem eq_of_formallyUnramified [Algebra.FormallyUnramified S T] {δ₁ δ₂ : Derivation R T N}
    (h : ∀ s : S, δ₁ (algebraMap S T s) = δ₂ (algebraMap S T s)) : δ₁ = δ₂ := by
  let : Module S N := Module.compHom N (algebraMap S T)
  have : IsScalarTower S T N := ⟨fun s t n ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  have hS (s : S) (x : T) : (δ₁ - δ₂) (s • x) = s • (δ₁ - δ₂) x := by
    rw [Algebra.smul_def, leibniz, sub_apply _ _ (algebraMap S T s), h, sub_self,
      smul_zero, add_zero, algebraMap_smul]
  -- The difference vanishes on `S`, so it is an `S`-derivation, which factors through
  -- `Ω[T⁄S] = 0`.
  let δ : Derivation S T N :=
    { toFun := δ₁ - δ₂
      map_add' := map_add (δ₁ - δ₂)
      map_smul' := hS
      map_one_eq_zero' := (δ₁ - δ₂).map_one_eq_zero
      leibniz' := (δ₁ - δ₂).leibniz }
  have hδ (x : T) : δ x = 0 := by
    rw [← δ.liftKaehlerDifferential_comp_D, Subsingleton.elim (KaehlerDifferential.D S T x) 0,
      map_zero]
  ext x
  -- `δ x` is `δ₁ x - δ₂ x` by construction of `δ`.
  exact sub_eq_zero.mp (hδ x)

/-- **Algebra homomorphisms intertwine derivations of formally unramified extensions.** If `M` is
formally unramified over `S`, any `S`-algebra homomorphism `φ : M →ₐ[S] L` intertwines
`R`-derivations `δ₁ : M → M` and `δ₂ : L → L` that agree through `φ` on the image of `S`. -/
theorem algHom_apply_of_formallyUnramified
    {R S M L : Type*} [CommRing R] [CommRing S] [CommRing M] [CommRing L]
    [Algebra R S] [Algebra R M] [Algebra S M] [IsScalarTower R S M]
    [Algebra R L] [Algebra S L] [IsScalarTower R S L] [Algebra.FormallyUnramified S M]
    (δ₁ : Derivation R M M) {δ₂ : Derivation R L L} (φ : M →ₐ[S] L)
    (h : ∀ s : S, φ (δ₁ (algebraMap S M s)) = δ₂ (algebraMap S L s)) (x : M) :
    φ (δ₁ x) = δ₂ (φ x) := by
  let : Algebra M L := φ.toRingHom.toAlgebra
  have : IsScalarTower S M L := .of_algebraMap_eq' φ.comp_algebraMap.symm
  have : IsScalarTower R M L := .of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R S M, IsScalarTower.algebraMap_apply R S L,
      ← IsScalarTower.algebraMap_apply S M L]
  have hδ : (Algebra.linearMap M L).compDer δ₁ = δ₂.compAlgebraMap M :=
    eq_of_formallyUnramified (S := S) fun s ↦ by
      simp [RingHom.algebraMap_toAlgebra, h, φ.commutes]
  exact congr($hδ x)

end Unramified

section ApplyAlgHom

variable {R R' S T T' : Type*} [CommSemiring R] [CommSemiring R'] [CommRing S] [CommRing T]
  [CommRing T'] [Algebra R T] [Algebra R' T'] [Algebra S T]
  [Algebra S T'] [Algebra.FormallyUnramified S T]

/-- An `S`-algebra homomorphism out of a formally unramified `S`-algebra intertwines derivations
that are compatible on `S`. -/
theorem apply_algHom_eq_of_formallyUnramified (φ : T →ₐ[S] T')
    {δ : Derivation R T T} {δ' : Derivation R' T' T'}
    (h : ∀ s : S, δ' (algebraMap S T' s) = φ (δ (algebraMap S T s))) (t : T) :
    δ' (φ t) = φ (δ t) := by
  let _ : Algebra T T' := φ.toRingHom.toAlgebra
  let d₁ : Derivation ℤ T T' := (δ'.restrictScalars ℤ).compAlgebraMap T
  let d₂ : Derivation ℤ T T' := (Algebra.linearMap T T').compDer (δ.restrictScalars ℤ)
  have hd : d₁ = d₂ := eq_of_formallyUnramified (S := S) fun s ↦ by
    simpa [d₁, d₂, RingHom.algebraMap_toAlgebra] using (congrArg δ' (φ.commutes s)).trans (h s)
  exact congr($hd t)

/-- In a scalar tower `S → T → T'` with `T/S` formally unramified, derivations of `T` and `T'`
that are compatible on `S` remain compatible along `T → T'`. -/
theorem apply_algebraMap_eq_of_formallyUnramified [Algebra T T'] [IsScalarTower S T T']
    {δ : Derivation R T T} {δ' : Derivation R' T' T'}
    (h : ∀ s : S, δ' (algebraMap S T' s) = algebraMap T T' (δ (algebraMap S T s))) (t : T) :
    δ' (algebraMap T T' t) = algebraMap T T' (δ t) :=
  apply_algHom_eq_of_formallyUnramified (IsScalarTower.toAlgHom S T T') h t

end ApplyAlgHom

section Etale

variable {R S T N : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
  [Algebra S T] [IsScalarTower R S T] [AddCommGroup N] [Module T N] [Module R N] [Module S N]
  [IsScalarTower S T N] [IsScalarTower R S N] [Algebra.FormallyEtale S T]

variable (T) in
/-- The extension of an `R`-derivation `D : S → N` to an `R`-derivation of a formally étale
`S`-algebra `T`, for `N` a `T`-module. It is the `T`-linear extension of the map
`Ω[S⁄R] → N` classifying `D` along `T ⊗[S] Ω[S⁄R] ≃ Ω[T⁄R]`. By
`Derivation.eq_of_formallyUnramified` it is the only derivation of `T` agreeing with `D` on `S`. -/
noncomputable def extendOfFormallyEtale (D : Derivation R S N) : Derivation R T N :=
  extendOfRetraction
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S T).symm.toLinearMap D

/-- The extension of `D` to the formally étale extension `T` agrees with `D` on the image
of `S`. -/
@[simp]
theorem extendOfFormallyEtale_algebraMap (D : Derivation R S N) (s : S) :
    D.extendOfFormallyEtale T (algebraMap S T s) = D s := by
  simp [extendOfFormallyEtale, extendOfRetraction_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

/-- The extension of `D` to `T` is the unique derivation of `T` agreeing with `D` on `S`. -/
theorem eq_extendOfFormallyEtale (D : Derivation R S N) {δ : Derivation R T N}
    (h : ∀ s : S, δ (algebraMap S T s) = D s) : δ = D.extendOfFormallyEtale T :=
  eq_of_formallyUnramified fun s ↦ by rw [h, extendOfFormallyEtale_algebraMap]

/-- Extending a self-derivation of `S` along formally étale `S`-algebras is natural with respect to
`S`-algebra homomorphisms. -/
theorem extendOfFormallyEtale_algHom_apply
    {T' : Type*} [CommRing T'] [Algebra R T'] [Algebra S T'] [IsScalarTower R S T']
    [Algebra.FormallyEtale S T'] (D : Derivation R S S) (φ : T →ₐ[S] T') (t : T) :
    ((Algebra.linearMap S T').compDer D).extendOfFormallyEtale T' (φ t) =
      φ (((Algebra.linearMap S T).compDer D).extendOfFormallyEtale T t) :=
  apply_algHom_eq_of_formallyUnramified φ (fun s ↦ by simp) t

/-- If the canonical map `dualTensorHom S Ω[S⁄R] T` is surjective, the extensions to a formally
étale `S`-algebra `T` of the `R`-derivations of `S` span the `R`-derivations of `T` over `T`. -/
theorem span_range_extendOfFormallyEtale_eq_top_of_surjective
    (h : Function.Surjective (dualTensorHom S Ω[S⁄R] T)) :
    Submodule.span T (Set.range fun D : Derivation R S S ↦
      ((Algebra.linearMap S T).compDer D).extendOfFormallyEtale T) = ⊤ := by
  refine top_le_iff.mp fun E _ ↦ ?_
  let E' : Ω[S⁄R] →ₗ[S] T :=
    (E.liftKaehlerDifferential.restrictScalars S).comp (KaehlerDifferential.map R R S T)
  obtain ⟨ξ, hξ⟩ := h E'
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset ξ
  have hE : E = ∑ p ∈ s, p.2 • ((Algebra.linearMap S T).compDer
      (p.1.compDer (KaehlerDifferential.D R S))).extendOfFormallyEtale T := by
    refine eq_of_formallyUnramified (S := S) fun a ↦ ?_
    have hE' : E (algebraMap S T a) = E' (KaehlerDifferential.D R S a) := by simp [E']
    rw [hE', ← hξ, map_sum]
    simp [dualTensorHom_apply, Algebra.smul_def, mul_comm]
  rw [hE]
  exact Submodule.sum_mem _ fun p _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨p.1.compDer (KaehlerDifferential.D R S), rfl⟩)

open scoped TensorProduct in
/-- If `T` is flat and formally étale over `S` and `Ω[S⁄R]` is finitely presented over `S`, the
extensions to `T` of the `R`-derivations of `S` span the `R`-derivations of `T` over `T`. -/
theorem span_range_extendOfFormallyEtale_eq_top [Module.Flat S T]
    [Module.FinitePresentation S Ω[S⁄R]] :
    Submodule.span T (Set.range fun D : Derivation R S S ↦
      ((Algebra.linearMap S T).compDer D).extendOfFormallyEtale T) = ⊤ := by
  refine span_range_extendOfFormallyEtale_eq_top_of_surjective fun f ↦ ?_
  have hbc := Module.FinitePresentation.isBaseChange_map S Ω[S⁄R] S T
  let g : (T ⊗[S] Ω[S⁄R]) →ₗ[T] (T ⊗[S] S) :=
    (TensorProduct.AlgebraTensorModule.rid S T T).symm.toLinearMap.comp
      (f.liftBaseChange T)
  obtain ⟨ξ, hξ⟩ := hbc.equiv.surjective g
  refine ⟨TensorProduct.comm S T (Module.Dual S Ω[S⁄R]) ξ, LinearMap.ext fun ω ↦ ?_⟩
  have hval : ∀ z : T ⊗[S] Module.Dual S Ω[S⁄R],
      dualTensorHom S Ω[S⁄R] T (TensorProduct.comm S T (Module.Dual S Ω[S⁄R]) z) ω =
        TensorProduct.AlgebraTensorModule.rid S T T (hbc.equiv z (1 ⊗ₜ[S] ω)) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul t φ =>
      simp [dualTensorHom_apply, IsBaseChange.equiv_tmul, LinearMap.baseChangeHom_apply,
        Algebra.smul_def, mul_comm]
    | add x y hx hy => simp [hx, hy]
  rw [hval, hξ]
  simp [g]

/-- If `Ω[S⁄R]` is finite projective, the extensions to a formally étale `S`-algebra `T` of the
`R`-derivations of `S` span the `R`-derivations of `T` over `T` (without assuming flatness). -/
theorem span_range_extendOfFormallyEtale_eq_top_of_projective [Module.Finite S Ω[S⁄R]]
    [Module.Projective S Ω[S⁄R]] :
    Submodule.span T (Set.range fun D : Derivation R S S ↦
      ((Algebra.linearMap S T).compDer D).extendOfFormallyEtale T) = ⊤ :=
  span_range_extendOfFormallyEtale_eq_top_of_surjective (dualTensorHomEquiv S Ω[S⁄R] T).surjective

end Etale

end Derivation
