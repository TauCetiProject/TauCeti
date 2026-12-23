/-
Copyright (c) 2026 GromovWitten Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, Codex
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.OrzechProperty
public import Mathlib.RingTheory.Smooth.Basic

/-!
# Étale slices of formally smooth algebras

A quotient of a formally smooth algebra is formally étale if the differentials of the
defining equations form a basis of the base-changed module of Kähler differentials.
For a finite family, it suffices that the differentials generate and that this module is
admits an independent family of the same size. These are the affine criteria used in
[Stacks, Theorem 101.21.6](https://stacks.math.columbia.edu/tag/06N3).

Adapted from Claude, GromovWitten, `GromovWitten/AlgebraicGeometry/Stacks/EtaleSlice.lean`,
[commit f27f369](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/AlgebraicGeometry/Stacks/EtaleSlice.lean)
(Apache 2.0).
-/

public section

open TensorProduct KaehlerDifferential

namespace Algebra.Extension

universe u v w

variable {A : Type u} {C : Type v} [CommRing A] [CommRing C] [Algebra A C]
variable (P : Extension.{w} A C)

/-- A formally smooth presentation presents a formally étale algebra exactly when its
cotangent complex is bijective. -/
theorem formallyEtale_iff_bijective_cotangentComplex [FormallySmooth A P.Ring] :
    FormallyEtale A C ↔ Function.Bijective P.cotangentComplex := by
  refine ⟨fun h ↦ ?_, fun hbij ↦ ?_⟩
  · have : FormallyEtale A C := h
    refine ⟨P.cotangentComplex_injective_iff.mpr inferInstance, ?_⟩
    intro x
    exact (P.exact_cotangentComplex_toKaehler x).mp (Subsingleton.elim _ _)
  have hzero (x : Ω[C⁄A]) : x = 0 := by
    obtain ⟨y, rfl⟩ := P.toKaehler_surjective x
    obtain ⟨z, rfl⟩ := hbij.2 y
    exact P.exact_cotangentComplex_toKaehler.apply_apply_eq_zero z
  exact ⟨⟨fun x y ↦ (hzero x).trans (hzero y).symm⟩, P.cotangentComplex_injective_iff.mp hbij.1⟩

/-- If the differentials of generators of the kernel of a formally smooth extension form
a basis of its relative cotangent space, the quotient is formally étale. -/
theorem formallyEtale_of_span_eq_ker_of_basis_D [FormallySmooth A P.Ring] {ι : Type*}
    (b : ι → P.Ring) (hker : Ideal.span (Set.range b) = P.ker)
    (bas : Module.Basis ι C P.CotangentSpace)
    (hbas : ∀ i, bas i = (1 : C) ⊗ₜ[P.Ring] D A P.Ring (b i)) :
    FormallyEtale A C := by
  let s : P.CotangentSpace →ₗ[C] P.Cotangent := bas.constr C fun i ↦
    Extension.Cotangent.mk ⟨b i, hker.le (Ideal.subset_span ⟨i, rfl⟩)⟩
  have hs : Function.Surjective s := by
    rw [← LinearMap.range_eq_top, Module.Basis.constr_range]
    exact Extension.Cotangent.span_eq_top_of_span_eq_ker b hker
  have hright : P.cotangentComplex ∘ₗ s = LinearMap.id := by
    apply bas.ext
    intro i
    simp [s, ← hbas]
  have hsection : Function.LeftInverse P.cotangentComplex s := DFunLike.congr_fun hright
  have hbij : Function.Bijective P.cotangentComplex :=
    ⟨(hsection.rightInverse_of_surjective hs).injective, hsection.surjective⟩
  exact P.formallyEtale_iff_bijective_cotangentComplex.mpr hbij

private theorem independent_of_span_eq_top {R M ι : Type*} [Semiring R] [OrzechProperty R]
    [AddCommMonoid M] [Module R M] [Module.Finite R M]
    {v d : ι → M} (hv : LinearIndependent R v)
    (hs : Submodule.span R (Set.range d) = ⊤) : LinearIndependent R d := by
  rw [← Finsupp.range_linearCombination, LinearMap.range_eq_top] at hs
  exact OrzechProperty.injective_of_surjective_of_injective (Finsupp.linearCombination R v) _ hv hs

/-- If the cotangent space contains an independent family as large as the finite family of
defining equations, it suffices that their differentials span the cotangent space. -/
theorem formallyEtale_of_span_eq_ker_of_span_D_eq_top [FormallySmooth A P.Ring] {ι : Type*}
    [Finite ι] (b : ι → P.Ring) (hker : Ideal.span (Set.range b) = P.ker)
    {v : ι → P.CotangentSpace} (hv : LinearIndependent C v)
    (hspan : Submodule.span C
      (Set.range fun i ↦ (1 : C) ⊗ₜ[P.Ring] D A P.Ring (b i)) = ⊤) :
    FormallyEtale A C := by
  have : Module.Finite C P.CotangentSpace :=
    ⟨by rw [← hspan]; exact Submodule.fg_span (Set.finite_range _)⟩
  have hd := independent_of_span_eq_top hv hspan
  exact P.formallyEtale_of_span_eq_ker_of_basis_D b hker (Module.Basis.mk hd hspan.ge)
    fun i ↦ Module.Basis.mk_apply _ _ i

/-- For a smooth presentation, a basis of differentials of defining equations also gives
finite presentation of the quotient, hence étaleness. -/
theorem etale_of_span_eq_ker_of_basis_D [Smooth A P.Ring] {ι : Type*}
    (b : ι → P.Ring) (hker : Ideal.span (Set.range b) = P.ker)
    (bas : Module.Basis ι C P.CotangentSpace)
    (hbas : ∀ i, bas i = (1 : C) ⊗ₜ[P.Ring] D A P.Ring (b i)) : Etale A C := by
  have hfg : P.ker.FG := by
    cases subsingleton_or_nontrivial C with
    | inl h =>
      have hk : P.ker = ⊤ := RingHom.ker_eq_top_of_subsingleton _
      exact hk.symm ▸ Ideal.fg_top _
    | inr h =>
      have : Module.Finite C P.CotangentSpace := Module.Finite.base_change P.Ring C Ω[P.Ring⁄A]
      have : Finite ι := Module.Finite.finite_basis bas
      rw [← hker]
      exact Submodule.fg_span (Set.finite_range b)
  exact ⟨P.formallyEtale_of_span_eq_ker_of_basis_D b hker bas hbas,
    Algebra.FinitePresentation.of_surjective (f := IsScalarTower.toAlgHom A P.Ring C)
      P.algebraMap_surjective hfg⟩

/-- For a smooth presentation, spanning differentials suffice if the cotangent space contains
an independent family indexed by the same set as the defining equations. -/
theorem etale_of_span_eq_ker_of_span_D_eq_top [Smooth A P.Ring] {ι : Type*}
    (b : ι → P.Ring) (hker : Ideal.span (Set.range b) = P.ker)
    {v : ι → P.CotangentSpace} (hv : LinearIndependent C v)
    (hspan : Submodule.span C
      (Set.range fun i ↦ (1 : C) ⊗ₜ[P.Ring] D A P.Ring (b i)) = ⊤) : Etale A C := by
  have : Module.Finite C P.CotangentSpace := Module.Finite.base_change P.Ring C Ω[P.Ring⁄A]
  have hd := independent_of_span_eq_top hv hspan
  exact P.etale_of_span_eq_ker_of_basis_D b hker (Module.Basis.mk hd hspan.ge)
    fun i ↦ Module.Basis.mk_apply _ _ i

end Algebra.Extension

namespace Module.Basis

/-- **The common zero locus of étale coordinates is étale over the base.** If `W` is smooth over
`A` and the differentials of `x : ι → W` form a basis of `Ω[W⁄A]` before base change, then
`W ⧸ (x)` is étale over `A`. This is a special case of
`Algebra.Extension.etale_of_span_eq_ker_of_basis_D`: the basis base-changes to the relative
cotangent space of the quotient presentation, and the family generates the quotient
kernel. -/
theorem etale_quotient_span_range {A W : Type*} [CommRing A] [CommRing W] [Algebra A W]
    [Algebra.Smooth A W] {ι : Type*} {x : ι → W}
    (b : Basis ι W Ω[W⁄A]) (hb : ∀ i, b i = D A W (x i)) :
    Algebra.Etale A (W ⧸ Ideal.span (Set.range x)) := by
  let I := Ideal.span (Set.range x)
  let P : Algebra.Extension A (W ⧸ I) := {
    Ring := W
    σ := Quotient.out
    algebraMap_σ x := by rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.mk_out] }
  have hker : Ideal.span (Set.range x) = P.ker := by
    simp only [P, Algebra.Extension.ker, Ideal.Quotient.algebraMap_eq, Ideal.mk_ker, I]
  let bas : Module.Basis ι (W ⧸ I) P.CotangentSpace := b.baseChange (W ⧸ I)
  have hbas : ∀ i, bas i = (1 : W ⧸ I) ⊗ₜ[W] D A W (x i) := by
    intro i
    dsimp only [bas, P]
    rw [Basis.baseChange_apply, hb]
  exact P.etale_of_span_eq_ker_of_basis_D x hker bas hbas

end Module.Basis
