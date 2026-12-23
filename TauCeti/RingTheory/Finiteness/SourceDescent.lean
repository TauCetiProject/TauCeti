/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# Finiteness conditions descend along faithfully flat extensions of the source

Let `R → A → B` be ring maps with `B` faithfully flat over `A`. If `B` is quasi-finite over `R`,
then so is `A`: the fibres of `A` embed into those of `B`. If `B` is moreover smooth over `A`, and
of finite presentation or of finite type over `R`, then so is `A`. This is the algebraic core of the
fact that being locally of finite presentation, locally of finite type and locally quasi-finite are
local on the source for the étale topology.

For finite presentation and finite type, the proof needs no limit argument for flatness. By
Mathlib's `Algebra.Smooth.exists_subalgebra_fg`, `B ≅ A ⊗[A₀] B₀` for a smooth algebra `B₀` over a
finitely generated `ℤ`-subalgebra `A₀` of `A`. The image of `Spec B₀ → Spec A₀` is open, with closed
complement `V(I)`, so a base change of `B₀` is faithfully flat exactly over the `A₀`-algebras in
which `I` generates the unit ideal (`Ideal.faithfullyFlat_baseChange_iff_map_eq_top`). Since `B` is
faithfully flat over `A`, there is an equation `∑ cᵢ kᵢ = 1` in `A` with `kᵢ ∈ I`. The
`ℤ`-subalgebra `A₁ = A₀[cᵢ]` of `A` is finitely generated, hence of finite presentation over `ℤ`,
and `B₁ = A₁ ⊗[A₀] B₀` is faithfully flat over `A₁` with `A ⊗[A₁] B₁ ≅ B`. Extending scalars to the
finitely presented `R`-algebra `A' = R ⊗[ℤ] A₁`, which maps to `A`, gives a faithfully flat,
smooth `A'`-algebra `T = A' ⊗[A₁] B₁` with `A ⊗[A'] T ≅ B`. As `B` is of finite presentation (or
finite type) over `R`, it is so over `T`, and Mathlib's faithfully flat descent of finite
presentation (`Algebra.FinitePresentation.of_finitePresentation_tensorProduct_of_faithfullyFlat`)
or of finite type (`Algebra.FiniteType.of_finiteType_tensorProduct_of_faithfullyFlat`) shows that
`A` is so over `A'`, hence over `R`.

## Main results

* `Algebra.Smooth.exists_finitePresentation_faithfullyFlat`: a smooth faithfully flat algebra over
  an `R`-algebra `A` is the base change of a smooth faithfully flat algebra over a finitely
  presented `R`-algebra.
* `Algebra.FinitePresentation.of_smooth_of_faithfullyFlat`: if `A → B` is smooth and faithfully
  flat and `B` is of finite presentation over `R`, then `A` is of finite presentation over `R`.
* `Algebra.FiniteType.of_smooth_of_faithfullyFlat`: the same for finite type.
* `Algebra.QuasiFinite.of_faithfullyFlat`: if `A → B` is faithfully flat and `B` is quasi-finite
  over `R`, then `A` is quasi-finite over `R`.

## References

* The Stacks Project, Descent, Section *Properties of morphisms local in the fppf topology on the
  source*, where finite presentation is shown to be fppf local on the source by a limit argument.
-/

public section

open TensorProduct

universe u v w x y

namespace Algebra

variable (R : Type u) {A : Type v} {B : Type w} [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
  [Algebra A B]

/-- Let `B ≅ A ⊗[A₁] B₁` be the base change of a smooth, faithfully flat algebra `B₁` over a ring
`A₁` of finite presentation over `ℤ`, and let `A` be an `R`-algebra. Then `B` is also the base
change of a smooth, faithfully flat algebra over an `R`-algebra of finite presentation, namely over
`R ⊗[ℤ] A₁`. -/
private theorem exists_faithfullyFlat_of_algEquiv_tensorProduct (A₁ : Type x) (B₁ : Type y)
    [CommRing A₁] [CommRing B₁] [Algebra A₁ A] [Algebra A₁ B₁] [FinitePresentation ℤ A₁]
    [Smooth A₁ B₁] [Module.FaithfullyFlat A₁ B₁] (e : B ≃ₐ[A] A ⊗[A₁] B₁) :
    ∃ (A' : Type (max u x)) (T : Type (max u x y)) (_ : CommRing A') (_ : CommRing T)
      (_ : Algebra R A') (_ : Algebra A' A) (_ : Algebra A' T), IsScalarTower R A' A ∧
        FinitePresentation R A' ∧ Smooth A' T ∧ Module.FaithfullyFlat A' T ∧
        Nonempty (B ≃ₐ[A] A ⊗[A'] T) := by
  -- The finitely presented `R`-algebra `A' = R ⊗[ℤ] A₁` maps to `A`.
  let A' := R ⊗[ℤ] A₁
  let : Algebra A₁ A' := TensorProduct.rightAlgebra
  let φ : A' →ₐ[R] A := AlgHom.liftEquiv ℤ R A₁ A (ofId A₁ A |>.restrictScalars ℤ)
  let : Algebra A' A := φ.toAlgebra
  have hφ (a : A₁) : φ (1 ⊗ₜ a) = algebraMap A₁ A a := by
    rw [AlgHom.liftEquiv_tmul, one_smul, AlgHom.restrictScalars_apply, Algebra.ofId_apply]
  -- The structure map `A₁ → A'` of the right algebra structure is `a ↦ 1 ⊗ₜ a` by definition.
  have : IsScalarTower A₁ A' A := .of_algebraMap_eq fun a ↦ (hφ a).symm
  exact ⟨A', A' ⊗[A₁] B₁, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, .of_algHom φ, inferInstance, inferInstance, inferInstance,
    ⟨e.trans (TensorProduct.cancelBaseChange A₁ A' A A B₁).symm⟩⟩

variable (A B) in
/-- **Smooth faithfully flat algebras descend to finitely presented algebras.** Let `A` be an
`R`-algebra and `B` a smooth and faithfully flat `A`-algebra. Then `B` is the base change to `A` of
a smooth and faithfully flat algebra `T` over some `R`-algebra `A'` of finite presentation. -/
theorem Smooth.exists_finitePresentation_faithfullyFlat [Smooth A B] [Module.FaithfullyFlat A B] :
    ∃ (A' T : Type (max u v)) (_ : CommRing A') (_ : CommRing T) (_ : Algebra R A')
      (_ : Algebra A' A) (_ : Algebra A' T), IsScalarTower R A' A ∧ FinitePresentation R A' ∧
        Smooth A' T ∧ Module.FaithfullyFlat A' T ∧ Nonempty (B ≃ₐ[A] A ⊗[A'] T) := by
  classical
  obtain ⟨A₀, B₀, _, _, hA₀, _, ⟨e⟩⟩ := Smooth.exists_subalgebra_fg ℤ A B
  -- The image of `Spec B₀ → Spec A₀` is open, so its complement is `V(I)` for an ideal `I`. Base
  -- changes of `B₀` are faithfully flat exactly over the `A₀`-algebras in which `I` generates the
  -- unit ideal, for instance over `A`.
  have hU : IsOpen (Set.range (PrimeSpectrum.comap (algebraMap A₀ B₀))) := by
    simpa using PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
      (R := A₀) (S := B₀) _ isOpen_univ
  set I := PrimeSpectrum.vanishingIdeal (Set.range (PrimeSpectrum.comap (algebraMap A₀ B₀)))ᶜ
  have hIU : (Set.range (PrimeSpectrum.comap (algebraMap A₀ B₀)))ᶜ =
      PrimeSpectrum.zeroLocus (I : Set A₀) := by
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hU.isClosed_compl.closure_eq]
  have : Module.FaithfullyFlat A (A ⊗[A₀] B₀) := .of_linearEquiv _ _ e.symm.toLinearEquiv
  have hI := (Ideal.faithfullyFlat_baseChange_iff_map_eq_top I hIU).mp this
  -- Write `1 = ∑ cₐ a` in `A` with each `a` the image of some `kₐ ∈ I`; adjoin the `cₐ` to `A₀`.
  rw [Ideal.map, Ideal.span_eq_top_iff_finite] at hI
  obtain ⟨s, hsI, hs⟩ := hI
  choose k hkI hka using hsI
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp (hs ▸ Submodule.mem_top (x := (1 : A)))
  let A₁ : Subalgebra ℤ A := A₀ ⊔ adjoin ℤ (s.image c : Set A)
  have hle : A₀ ≤ A₁ := le_sup_left
  have hcA₁ (a : A) (ha : a ∈ s) : c a ∈ A₁ :=
    le_sup_right (a := A₀) (subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha)))
  have : FinitePresentation ℤ A₁ := FinitePresentation.of_finiteType.mp
    ((Subalgebra.fg_iff_finiteType _).mp (hA₀.sup (Subalgebra.fg_adjoin_finset _)))
  -- `I` generates the unit ideal of `A₁` too, so `A₁ ⊗[A₀] B₀` is faithfully flat over `A₁`; its
  -- base change to `A` is `B`.
  let : Algebra A₀ A₁ := (Subalgebra.inclusion hle).toAlgebra
  have : IsScalarTower A₀ A₁ A := ⟨fun k a x ↦ by
    simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_assoc]⟩
  have : Module.FaithfullyFlat A₁ (A₁ ⊗[A₀] B₀) := by
    refine (Ideal.faithfullyFlat_baseChange_iff_map_eq_top I hIU).mpr
      ((Ideal.eq_top_iff_one _).mpr ?_)
    have h1 : (1 : A₁) =
        ∑ a ∈ s.attach, ⟨c a, hcA₁ a a.property⟩ * algebraMap A₀ A₁ (k a.property) := by
      have hka' (a : A) (ha : a ∈ s) : (k ha : A) = a := hka ha
      ext
      simpa [RingHom.algebraMap_toAlgebra, hka', Finset.sum_attach s (fun a ↦ c a * a)]
        using hc.symm
    rw [h1]
    exact Ideal.sum_mem _ fun a _ ↦
      Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hkI a.property))
  exact exists_faithfullyFlat_of_algEquiv_tensorProduct R A₁ (A₁ ⊗[A₀] B₀)
    (e.trans (TensorProduct.cancelBaseChange A₀ A₁ A A B₀).symm)

variable {R} [Algebra R B] [IsScalarTower R A B]

/-- **Finite presentation descends along smooth faithfully flat extensions.** If `R → A → B` are
ring maps with `B` smooth and faithfully flat over `A` and of finite presentation over `R`, then `A`
is of finite presentation over `R`. -/
theorem FinitePresentation.of_smooth_of_faithfullyFlat [Smooth A B] [Module.FaithfullyFlat A B]
    [FinitePresentation R B] : FinitePresentation R A := by
  obtain ⟨A', T, _, _, _, _, _, _, _, _, _, ⟨e⟩⟩ :=
    Smooth.exists_finitePresentation_faithfullyFlat R A B
  let : Algebra A' B := ((algebraMap A B).comp (algebraMap A' A)).toAlgebra
  have : IsScalarTower A' A B := .of_algebraMap_eq' rfl
  have : IsScalarTower R A' B := .to₁₂₄ R A' A B
  have : FinitePresentation A' B := .of_restrict_scalars_finitePresentation R A' B
  have : FinitePresentation A' (T ⊗[A'] A) :=
    .equiv ((e.restrictScalars A').trans (TensorProduct.comm A' A T))
  have : FinitePresentation T (T ⊗[A'] A) := .of_restrict_scalars_finitePresentation A' _ _
  have : FinitePresentation A' A := .of_finitePresentation_tensorProduct_of_faithfullyFlat T
  exact .trans R A' A

/-- **Finite type descends along smooth faithfully flat extensions.** If `R → A → B` are ring maps
with `B` smooth and faithfully flat over `A` and of finite type over `R`, then `A` is of finite type
over `R`. -/
theorem FiniteType.of_smooth_of_faithfullyFlat [Smooth A B] [Module.FaithfullyFlat A B]
    [FiniteType R B] : FiniteType R A := by
  obtain ⟨A', T, _, _, _, _, _, _, _, _, _, ⟨e⟩⟩ :=
    Smooth.exists_finitePresentation_faithfullyFlat R A B
  let : Algebra A' B := ((algebraMap A B).comp (algebraMap A' A)).toAlgebra
  have : IsScalarTower A' A B := .of_algebraMap_eq' rfl
  have : IsScalarTower R A' B := .to₁₂₄ R A' A B
  have : FiniteType A' B := .of_restrictScalars_finiteType R A' B
  have : FiniteType A' (T ⊗[A'] A) :=
    .equiv ‹_› ((e.restrictScalars A').trans (TensorProduct.comm A' A T))
  have : FiniteType T (T ⊗[A'] A) := .of_restrictScalars_finiteType A' _ _
  have : FiniteType A' A := .of_finiteType_tensorProduct_of_faithfullyFlat T
  exact .trans (S := A') inferInstance inferInstance

variable (B) in
/-- **Quasi-finiteness descends along faithfully flat extensions.** If `R → A → B` are ring maps
with `B` faithfully flat over `A` and quasi-finite over `R`, then `A` is quasi-finite over `R`: the
fibres of `A` over the primes of `R` embed into those of `B`. -/
theorem QuasiFinite.of_faithfullyFlat [Module.FaithfullyFlat A B] [QuasiFinite R B] :
    QuasiFinite R A where
  finite_fiber P _ :=
    have hf : (IsScalarTower.toAlgHom R A B).FaithfullyFlat :=
      (RingHom.faithfullyFlat_algebraMap_iff (R := A) (S := B)).2 inferInstance
    .of_injective (TensorProduct.lTensor (S := P.ResidueField) P.ResidueField
      (IsScalarTower.toAlgHom R A B)).toLinearMap (hf.lTensor (S := P.ResidueField) _).injective

end Algebra
