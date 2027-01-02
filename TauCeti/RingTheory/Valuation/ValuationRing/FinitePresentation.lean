/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Valuation.ValuationRing

import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import TauCeti.Algebra.Module.FinitePresentation
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.RingTheory.Flat.TorsionFree
import TauCeti.RingTheory.MvPolynomial.Homogeneous.FlatQuotient
import TauCeti.RingTheory.MvPolynomial.HomogenizeEquiv

/-!
# Finite presentation of torsion-free algebras and modules over a valuation ring

Let `V` be a valuation ring. A `V`-algebra of finite type which is torsion-free as a `V`-module is
finitely presented (`Algebra.FinitePresentation.of_isTorsionFree_of_valuationRing`). More generally,
a finite module over a `V`-algebra `B` of finite type is finitely presented over `B` if it is
torsion-free over `V`; the algebra `B` itself may have torsion
(`Module.FinitePresentation.of_isTorsionFree_of_valuationRing`). These are the two parts of
[Stacks, Tag 053E], where the hypothesis is that the algebra or the module is flat over `V`. Flat
modules are torsion-free, and over a valuation ring the converse holds. The ring `V` need not be
Noetherian, and then an algebra of finite type with torsion need not be finitely presented: take the
residue field of a valuation ring whose maximal ideal is not finitely generated.

For flat algebras and modules over an arbitrary domain the same conclusions are a theorem of Raynaud
and Gruson, which is not proved here. If torsion-free modules over the domain are not all flat, the
conclusions can fail for the torsion-free ones.

## Proof

It suffices to treat a finite module `M` over a polynomial ring `P = V[xₛ : s ∈ σ]` in finitely many
variables, and to show that the kernel of a `P`-linear map `f : Pⁿ → M` is finitely generated.
Let `S` be the polynomial ring in one more variable `x₀` and `δ : S → P` the map with `x₀ ↦ 1`. Let
`H ⊆ Sⁿ` be the submodule spanned by the vectors of homogeneous polynomials of the same degree
which `f ∘ δ` kills. Homogenization shows that `ker f` is the image of `H`. Since `M` is
torsion-free, so is `Sⁿ ⧸ H`, which is therefore flat over `V`, and
`MvPolynomial.fg_span_of_flat_quotient` shows that `H` is finitely generated.

Homogenizing is necessary. Modulo the maximal ideal, an element of `ker f` of degree `d` is a
combination of finitely many fixed elements of `ker f`, but the terms can have degrees larger than
`d` and cancel only in the reduction. So Nakayama's lemma cannot be applied to the elements of
`ker f` of degree at most `d`, for one `d` at a time. For forms, all terms can be taken of
degree `d`.

## References

* [The Stacks Project, Lemma 15.26.6, Tag 053E](https://stacks.math.columbia.edu/tag/053E)
* M. Raynaud, L. Gruson, *Critères de platitude et de projectivité*, Invent. Math. 13 (1971),
  Corollaire 3.4.7, for flat algebras over a domain.
-/

public section

open DirectSum MvPolynomial

attribute [local instance] gradedAlgebra in
/-- Let `S` be a polynomial ring over a ring `R` and `φ` an `R`-linear map from `Sⁿ` to a module
which is torsion-free over `R`. If `φ` vanishes on the `S`-submodule spanned by the vectors of
homogeneous polynomials of the same degree in its kernel, then the quotient by this submodule is
torsion-free over `R`. -/
private theorem MvPolynomial.isTorsionFree_quotient_span {R τ M : Type*} [CommRing R] {n : ℕ}
    [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M]
    (φ : (Fin n → MvPolynomial τ R) →ₗ[R] M) {T : Set (Fin n → MvPolynomial τ R)}
    (hT : ∀ F, F ∈ T ↔ (∃ d, ∀ i, (F i).IsHomogeneous d) ∧ φ F = 0)
    (hφ : ∀ F ∈ Submodule.span (MvPolynomial τ R) T, φ F = 0) :
    Module.IsTorsionFree R ((Fin n → MvPolynomial τ R) ⧸ Submodule.span (MvPolynomial τ R) T) := by
  classical
  refine (Submodule.isTorsionFree_quotient_iff
    (S := (Submodule.span (MvPolynomial τ R) T).restrictScalars R)).2 fun r F hr hF ↦ ?_
  let 𝒢 (d : ℕ) := Submodule.pi Set.univ fun _ : Fin n ↦ homogeneousSubmodule τ R d
  rw [← sum_support_decompose 𝒢 F]
  -- Every homogeneous component of `F` is killed by `φ`, because its multiple by `r` is.
  refine sum_mem fun d _ ↦ Submodule.subset_span <| (hT _).2
    ⟨⟨d, fun i ↦ (decompose 𝒢 F d).property i trivial⟩, hr.isSMulRegular.right_eq_zero_of_smul ?_⟩
  simpa [DirectSum.smul_apply] using
    hφ _ (isHomogeneous_span_of_forall_isHomogeneous (fun F hF ↦ ((hT F).1 hF).1) d hF)

variable {V : Type*} [CommRing V] [IsDomain V] [ValuationRing V]

/-- Over a valuation ring `V`, the kernel of a linear map from a finite free module over a
polynomial ring in finitely many variables to a module which is torsion-free over `V` is finitely
generated. -/
private theorem MvPolynomial.fg_ker_of_isTorsionFree_of_valuationRing {σ M : Type*} [Finite σ]
    {n : ℕ} [AddCommGroup M] [Module V M] [Module (MvPolynomial σ V) M]
    [IsScalarTower V (MvPolynomial σ V) M] [Module.IsTorsionFree V M]
    (f : (Fin n → MvPolynomial σ V) →ₗ[MvPolynomial σ V] M) : (LinearMap.ker f).FG := by
  -- `δ` sets the additional variable to `1`, and `Δ` does so in every coordinate.
  let δ : MvPolynomial (Option σ) V →ₐ[V] MvPolynomial σ V := aeval (Option.elim' 1 X)
  have : RingHomSurjective δ.toRingHom := ⟨fun p ↦
    ⟨_, aeval_homogenizeEquiv_one_X ⟨p, (mem_restrictTotalDegree σ _ p).2 le_rfl⟩⟩⟩
  let Δ : (Fin n → MvPolynomial (Option σ) V) →ₛₗ[δ.toRingHom] (Fin n → MvPolynomial σ V) :=
    { toFun F i := δ (F i)
      map_add' F G := by ext1; simp
      map_smul' a F := by ext1; simp }
  let φ : (Fin n → MvPolynomial (Option σ) V) →ₗ[V] M :=
    f.restrictScalars V ∘ₗ δ.toLinearMap.compLeft (Fin n)
  let T : Set (Fin n → MvPolynomial (Option σ) V) :=
    {F | (∃ d, ∀ i, (F i).IsHomogeneous d) ∧ φ F = 0}
  have hT : Submodule.span (MvPolynomial (Option σ) V) T ≤ (LinearMap.ker f).comap Δ :=
    Submodule.span_le.2 fun F hF ↦ hF.2
  have := isTorsionFree_quotient_span φ (T := T) (fun _ ↦ Iff.rfl) hT
  -- By homogenization, `ker f` is the image of the span of `T`.
  have hker : LinearMap.ker f = (Submodule.span (MvPolynomial (Option σ) V) T).map Δ := by
    refine le_antisymm (fun F hF ↦ ?_) (Submodule.map_le_iff_le_comap.2 hT)
    obtain ⟨D, hD⟩ := (Set.finite_range fun i ↦ (F i).totalDegree).bddAbove
    let G (i : Fin n) := homogenizeEquiv σ V D
      ⟨F i, (mem_restrictTotalDegree σ D _).2 (hD (Set.mem_range_self i))⟩
    have hG : Δ (fun i ↦ G i) = F := by
      ext1 i
      exact aeval_homogenizeEquiv_one_X _
    exact ⟨fun i ↦ G i, Submodule.subset_span
      ⟨⟨D, fun i ↦ (G i).property⟩, (congrArg f hG).trans hF⟩, hG⟩
  rw [hker]
  exact (fg_span_of_flat_quotient (T := T) fun F hF ↦ hF.1).map Δ

/-- Let `B` be an algebra of finite type over a valuation ring `V`. A finite `B`-module which is
torsion-free over `V`, or equivalently flat over `V`, is finitely presented over `B`
(Stacks, Tag 053E, for modules). -/
theorem Module.FinitePresentation.of_isTorsionFree_of_valuationRing {B M : Type*} [CommRing B]
    [Algebra V B] [Algebra.FiniteType V B] [AddCommGroup M] [Module V M] [Module B M]
    [IsScalarTower V B M] [Module.Finite B M] [Module.IsTorsionFree V M] :
    Module.FinitePresentation B M := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 ‹Algebra.FiniteType V B›
  let P := MvPolynomial (Fin n) V
  let := f.toRingHom.toAlgebra
  let := Module.compHom M f.toRingHom
  have : IsScalarTower P B M := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower V P B := .of_algebraMap_eq' f.comp_algebraMap.symm
  have : IsScalarTower V P M := .of_algebraMap_smul fun v m ↦ by
    rw [← algebraMap_smul B, ← IsScalarTower.algebraMap_apply, algebraMap_smul]
  have : Module.Finite P B := .of_surjective (Algebra.linearMap P B) hf
  have : Module.Finite P M := .trans B M
  obtain ⟨k, g, hg⟩ := Module.Finite.exists_fin' P M
  have : Module.FinitePresentation P M := Module.finitePresentation_of_surjective g hg
    (fg_ker_of_isTorsionFree_of_valuationRing g)
  exact .of_restrictScalars_finitePresentation P B M

/-- An algebra of finite type over a valuation ring `V` which is torsion-free as a `V`-module,
or equivalently flat over `V`, is finitely presented (Stacks, Tag 053E, for algebras). -/
theorem Algebra.FinitePresentation.of_isTorsionFree_of_valuationRing {C : Type*} [CommRing C]
    [Algebra V C] [Algebra.FiniteType V C] [Module.IsTorsionFree V C] :
    Algebra.FinitePresentation V C := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 ‹Algebra.FiniteType V C›
  let := f.toRingHom.toAlgebra
  have : IsScalarTower V (MvPolynomial (Fin n) V) C := .of_algebraMap_eq' f.comp_algebraMap.symm
  have : Module.Finite (MvPolynomial (Fin n) V) C := .of_surjective (Algebra.linearMap _ C) hf
  have : Module.FinitePresentation (MvPolynomial (Fin n) V) C := .of_isTorsionFree_of_valuationRing
    (V := V)
  exact .trans V (MvPolynomial (Fin n) V) C
