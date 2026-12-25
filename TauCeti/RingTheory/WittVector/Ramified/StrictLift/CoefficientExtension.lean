/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.StrictLift.BaseChange
public import TauCeti.RingTheory.WittVector.Ramified.StrictLift.Unramified

import Mathlib.FieldTheory.Finiteness
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.RingTheory.AdicCompletion.Regular.Basis
import TauCeti.RingTheory.Flat.NonZeroDivisors

/-!
# Strict lifts under finite extensions of coefficients

Let `O → O'` be a finite projective extension of local rings with maximal ideals `(π)` and `(π')`,
for instance the rings of integers of a finite extension of nonarchimedean local fields, and let
`k'` be the residue field of `O'`. This file compares strict lifts over `O` and over `O'` without
assumptions on the ramification: if `U`, `S` and `S'` are strict lifts of `k'` over `O`, of a
`k'`-algebra `A` over `O`, and of `A` over `O'`, then there is an isomorphism `O' ⊗[U] S ≃ S'`.
Whenever these strict lifts exist, the rings of ramified Witt vectors `W_π(k')`, `W_π(A)` and
`W_π'(A)` are strict lifts too (`TauCeti.IsStrictLift.isStrictLift_ghostComponent_zero`), and the
isomorphism reads `O' ⊗_{W_π(k')} W_π(A) ≃ W_π'(A)`.

In the first part of the file, `U` is an `O`-algebra with an `O`-algebra map `U → O'`
such that the composite `U → O' → k'` is a strict lift over `O`. For local fields, `U` is the ring
of integers of the maximal unramified subextension. Then `O'` is finite and free over `U`
(`TauCeti.IsStrictLift.free_of_residueField`), and it is totally ramified over `U`, since `U`
surjects onto `k'`. A strict lift `S` of `A` over `O` which is a `U`-algebra compatibly with `A` is
a strict lift over `U`, as `U` is unramified over `O`. The base change of strict lifts along totally
ramified extensions shows that `O' ⊗[U] S` is a strict lift of `A` over `O'`
(`TauCeti.IsStrictLift.baseChange_of_residueField`).

The resulting isomorphism with a given strict lift `S'` of `A` over `O'` sends `a ⊗ s` to
`a * c s`, where `c : S → S'` is the canonical `O`-algebra map
(`TauCeti.IsStrictLift.coefficientEquiv_tmul`). In particular it is compatible with the Frobenius
lifts (`TauCeti.IsStrictLift.coefficientEquiv_tmul_frobenius`).

If `O'` is complete, the maps `U → O'` and `U → S` need not be given in advance: they are the
canonical maps between strict lifts (`TauCeti.IsStrictLift.coefficientAlgebra`,
`TauCeti.IsStrictLift.liftAlgebra`). This gives the comparison for any strict lifts `U` of `k'` and
`S` of `A` over `O` and `S'` of `A` over `O'` (`TauCeti.IsStrictLift.coefficientMapEquiv`).

## Main definitions

* `TauCeti.IsStrictLift.coefficientEquiv`: the isomorphism `O' ⊗[U] S ≃ₐ[O'] S'`, for given
  compatible maps `U → O'` and `U → S`.
* `TauCeti.IsStrictLift.coefficientAlgebra`, `TauCeti.IsStrictLift.liftAlgebra`: the canonical
  algebra structures on `O'` and on `S` over a strict lift `U` of `k'`.
* `TauCeti.IsStrictLift.coefficientMapEquiv`: the isomorphism `O' ⊗[U] S ≃ₐ[O'] S'` for the
  canonical algebra structures.

## Main results

* `TauCeti.IsStrictLift.baseChange_of_residueField`: `O' ⊗[U] S` is a strict lift over `O'`.
* `TauCeti.IsStrictLift.coefficientEquiv_tmul`: the isomorphism on pure tensors.
* `TauCeti.IsStrictLift.isStrictLift_toAlgHom_residueField`: the canonical map `U → O'` satisfies
  the hypotheses of the results above.
* `TauCeti.IsStrictLift.coefficientMapEquiv_tmul`,
  `TauCeti.IsStrictLift.coefficientMapEquiv_tmul_frobenius`: the canonical isomorphism on pure
  tensors, and its compatibility with the Frobenius lifts.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge `p`-adique*,
  Astérisque 406 (2018), §1.2.1.
* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979), Chapter II, §5,
  for the maximal unramified subring of a complete discrete valuation ring.
-/

public section

open IsLocalRing TensorProduct

namespace TauCeti.IsStrictLift

variable {O O' : Type*} [CommRing O] [IsLocalRing O] [CommRing O'] [IsLocalRing O'] [Algebra O O']
  [Module.Finite O O'] [Module.Projective O O'] {π : O} {π' : O'}

section BaseChange

variable {U : Type*} [CommRing U] [Algebra O U] [Algebra U O'] [IsScalarTower O U O']

/-- Let `O'` be a local ring which is finite and projective over `O`, and let `U` be an `O`-algebra
with a map to `O'` such that `U` is a strict lift over `O` of the residue field of `O'`. Then `π` is
a nonzerodivisor of `O`. -/
theorem mem_nonZeroDivisors_of_residueField
    (hU : IsStrictLift π (IsScalarTower.toAlgHom O U (ResidueField O'))) :
    π ∈ nonZeroDivisors O := by
  have := Module.free_of_flat_of_isLocalRing (R := O) (P := O')
  have h : Function.Injective (algebraMap O U) := by
    -- The composite `O → U → O'` is injective, since `O'` is free over `O`.
    refine .of_comp (f := algebraMap U O') ?_
    rw [← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq]
    exact FaithfulSMul.algebraMap_injective O O'
  exact mem_nonZeroDivisors_of_injective h hU.mem_nonZeroDivisors

/-- Let `O'` be a local ring which is finite and projective over `O`, and let `U` be an `O`-algebra
with a map to `O'` such that `U` is a strict lift over `O` of the residue field of `O'`. Then a
generator of the maximal ideal of `O'` is a nonzerodivisor. -/
theorem mem_nonZeroDivisors_of_maximalIdeal_eq_span
    (hU : IsStrictLift π (IsScalarTower.toAlgHom O U (ResidueField O')))
    (hπ' : maximalIdeal O' = Ideal.span {π'}) : π' ∈ nonZeroDivisors O' := by
  have hπ : algebraMap O O' π ∈ nonZeroDivisors O' :=
    Module.Flat.algebraMap_mem_nonZeroDivisors hU.mem_nonZeroDivisors_of_residueField
  -- The generator divides `π`, which is a nonzerodivisor of `O'`.
  obtain ⟨c, hc⟩ : π' ∣ algebraMap O O' π := by
    rw [← Ideal.mem_span_singleton, ← hπ', ← residue_eq_zero_iff, ← ResidueField.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply]
    exact hU.algebraMap_eq_zero
  exact (mul_mem_nonZeroDivisors.1 (hc ▸ hπ)).1

/-- Let `O'` be a local ring which is finite and projective over `O`, and let `U` be an `O`-algebra
with a map to `O'` such that `U` is a strict lift over `O` of the residue field of `O'`. Then `O'`
is free over `U`. -/
theorem free_of_residueField (hU : IsStrictLift π (IsScalarTower.toAlgHom O U (ResidueField O'))) :
    Module.Free U O' := by
  have := hU.isAdicComplete
  have : Module.Finite U O' := .of_restrictScalars_finite O U O'
  have hreg : IsSMulRegular O' (algebraMap O U π) := by
    simpa [IsSMulRegular] using Module.Flat.isSMulRegular_of_nonZeroDivisors (M := O')
      hU.mem_nonZeroDivisors_of_residueField
  refine (Module.free_quotSMulTop_iff_free_of_isHausdorff U O'
    (IsAdicComplete.le_jacobson (Ideal.span {algebraMap O U π})
      (Ideal.mem_span_singleton_self _)) hreg).1 ?_
  have : (Ideal.span {algebraMap O U π}).IsMaximal :=
    hU.ker_eq ▸ RingHom.ker_isMaximal_of_surjective _ hU.surjective
  let := Ideal.Quotient.field (Ideal.span {algebraMap O U π})
  exact Module.Free.of_divisionRing ..

variable {S A : Type*} [CommRing S] [Algebra O S] [Algebra U S] [IsScalarTower O U S]
  [CommRing A] [Algebra O A] [Algebra U A] [IsScalarTower O U A] [Algebra O' A]
  [IsScalarTower U O' A] {ρ : S →ₐ[U] A}

/-- **Strict lifts under finite extensions of coefficients.** Let `O'` be a local ring which is
finite and projective over `O`, whose maximal ideal is generated by `π'`. Let `U` be a strict lift
over `O` of the residue field of `O'`, with a compatible map `U → O'`. If `S` is a strict lift of
`A` over `O`, then `O' ⊗[U] S` is a strict lift of `A` over `O'`. -/
theorem baseChange_of_residueField
    (hU : IsStrictLift π (IsScalarTower.toAlgHom O U (ResidueField O')))
    (hρ : IsStrictLift π (ρ.restrictScalars O))
    (hπ' : maximalIdeal O' = Ideal.span {π'}) :
    IsStrictLift π' (Algebra.TensorProduct.lift (Algebra.ofId O' A) ρ fun _ _ ↦ .all _ _) := by
  have := hU.isLocalRing
  have := hU.free_of_residueField
  have : Module.Finite U O' := .of_restrictScalars_finite O U O'
  have := Module.free_of_flat_of_isLocalRing (R := O) (P := O')
  have : IsLocalHom (algebraMap O O') := Algebra.IsIntegral.isLocalHom O O'
  -- `U` is unramified over `O`, so `S` is a strict lift over `U`.
  have hS : IsStrictLift (algebraMap O U π) ρ :=
    (restrictScalars_iff_of_natCard_eq_pow (.refl _)
      (hU.natCard_residueField.trans (Module.natCard_eq_pow_finrank (K := ResidueField O)))).1 hρ
  exact hS.baseChange hU.maximalIdeal_eq hπ' hU.surjective

variable [Finite (ResidueField O')] [Fact (maximalIdeal O' = Ideal.span {π'})]
  {S' : Type*} [CommRing S'] [Algebra O' S'] {ρ' : S' →ₐ[O'] A}

/-- **Comparison of strict lifts under a finite extension of coefficients.** Let `O'` be finite and
projective over `O`. This is the canonical isomorphism `O' ⊗[U] S ≃ S'`, for strict lifts `S` over
`O` and `S'` over `O'` of the same algebra and a strict lift `U` over `O` of the residue field of
`O'`, with a compatible map `U → O'`. It sends `a ⊗ s` to the product of `a`
and the image of `s` under the canonical map `S → S'` (`coefficientEquiv_tmul`). -/
noncomputable def coefficientEquiv
    (hU : IsStrictLift π (IsScalarTower.toAlgHom O U (ResidueField O')))
    (hρ : IsStrictLift π (ρ.restrictScalars O)) (hρ' : IsStrictLift π' ρ') :
    O' ⊗[U] S ≃ₐ[O'] S' :=
  have : Fact (π' ∈ nonZeroDivisors O') :=
    ⟨hU.mem_nonZeroDivisors_of_maximalIdeal_eq_span Fact.out⟩
  (hU.baseChange_of_residueField hρ Fact.out).algEquiv hρ'

/-- The comparison isomorphism is compatible with the reductions. -/
@[simp]
theorem apply_coefficientEquiv
    (hU : IsStrictLift π (IsScalarTower.toAlgHom O U (ResidueField O')))
    (hρ : IsStrictLift π (ρ.restrictScalars O)) (hρ' : IsStrictLift π' ρ') (t : O' ⊗[U] S) :
    ρ' (hU.coefficientEquiv hρ hρ' t) =
      Algebra.TensorProduct.lift (Algebra.ofId O' A) ρ (fun _ _ ↦ .all _ _) t :=
  have : Fact (π' ∈ nonZeroDivisors O') :=
    ⟨hU.mem_nonZeroDivisors_of_maximalIdeal_eq_span Fact.out⟩
  (hU.baseChange_of_residueField hρ Fact.out).apply_algEquiv hρ' t

variable [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [IsScalarTower O O' A] [Algebra O S'] [IsScalarTower O O' S']

/-- The comparison isomorphism sends `a ⊗ s` to `a * c s`, where `c` is the canonical map `S → S'`
of strict lifts. -/
@[simp]
theorem coefficientEquiv_tmul
    (hU : IsStrictLift π (IsScalarTower.toAlgHom O U (ResidueField O')))
    (hρ : IsStrictLift π (ρ.restrictScalars O)) (hρ' : IsStrictLift π' ρ') (a : O') (s : S) :
    hU.coefficientEquiv hρ hρ' (a ⊗ₜ s) =
      algebraMap O' S' a * hρ.map hρ' (AlgHom.id O A) s := by
  have h : (((hU.coefficientEquiv hρ hρ' : _ →ₐ[O'] S').restrictScalars O).comp
      ((Algebra.TensorProduct.includeRight : S →ₐ[U] O' ⊗[U] S).restrictScalars O)) =
      hρ.map hρ' (AlgHom.id O A) := hρ.eq_map hρ' fun s ↦ by simp
  rw [← mul_one a, ← smul_eq_mul, ← smul_tmul', map_smul, Algebra.smul_def, ← h]
  simp

/-- **Frobenius under a finite extension of coefficients.** Let `q` and `q ^ f` be the numbers of
elements of the residue fields of `O` and `O'`. Under the comparison isomorphism `O' ⊗[U] S ≃ S'`,
the Frobenius lift `σ'` of `S'` is `a ⊗ s ↦ a ⊗ σ ^ f s`, where `σ` is the Frobenius lift of `S`. -/
theorem coefficientEquiv_tmul_frobenius
    (hU : IsStrictLift π (IsScalarTower.toAlgHom O U (ResidueField O')))
    (hρ : IsStrictLift π (ρ.restrictScalars O)) (hρ' : IsStrictLift π' ρ') {σ : S →ₐ[O] S}
    (hσ : ∀ s, ρ (σ s) = ρ s ^ Nat.card (ResidueField O)) {σ' : S' →ₐ[O'] S'}
    (hσ' : ∀ s, ρ' (σ' s) = ρ' s ^ Nat.card (ResidueField O')) {f : ℕ}
    (hf : Nat.card (ResidueField O') = Nat.card (ResidueField O) ^ f) (a : O') (s : S) :
    hU.coefficientEquiv hρ hρ' (a ⊗ₜ σ^[f] s) = σ' (hU.coefficientEquiv hρ hρ' (a ⊗ₜ s)) := by
  rw [coefficientEquiv_tmul, coefficientEquiv_tmul, map_mul, σ'.commutes,
    hρ.map_frobenius hρ' _ hσ hσ' hf]

end BaseChange

section Canonical

variable [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [Finite (ResidueField O')]
  [Fact (maximalIdeal O' = Ideal.span {π'})] [Fact (π' ∈ nonZeroDivisors O')]
  [IsAdicComplete (Ideal.span {π'}) O']
  {U : Type*} [CommRing U] [Algebra O U] {ρU : U →ₐ[O] ResidueField O'}
  {S S' A : Type*} [CommRing S] [Algebra O S] [CommRing S'] [Algebra O' S'] [Algebra O S']
  [IsScalarTower O O' S'] [CommRing A] [Algebra O A] [Algebra O' A] [IsScalarTower O O' A]
  [Algebra (ResidueField O') A] [IsScalarTower O' (ResidueField O') A]
  {ρ : S →ₐ[O] A} {ρ' : S' →ₐ[O'] A}

variable (π') in
/-- The canonical algebra structure on `O'` over a strict lift `U` over `O` of the residue field of
`O'`. Its structure map `U → O'` is the canonical map of strict lifts, `O'` being complete. -/
noncomputable abbrev coefficientAlgebra (hU : IsStrictLift π ρU) : Algebra U O' :=
  (hU.map (isStrictLift_residue Fact.out Fact.out : IsStrictLift π' _)
    (AlgHom.id O (ResidueField O'))).toAlgebra

variable (π') in
omit [Module.Finite O O'] [Module.Projective O O'] in
/-- The canonical map `U → O'` is a map of `O`-algebras. -/
theorem isScalarTower_coefficientAlgebra (hU : IsStrictLift π ρU) :
    letI := hU.coefficientAlgebra π'
    IsScalarTower O U O' :=
  letI := hU.coefficientAlgebra π'
  .of_algebraMap_eq' (AlgHom.comp_algebraMap _).symm

variable (π') in
omit [Module.Finite O O'] [Module.Projective O O'] in
/-- The canonical map `U → O'` lifts the reduction of `U`. -/
theorem residue_algebraMap_coefficientAlgebra (hU : IsStrictLift π ρU) (u : U) :
    letI := hU.coefficientAlgebra π'
    residue O' (algebraMap U O' u) = ρU u := by
  rw [RingHom.algebraMap_toAlgebra]
  have h := hU.apply_map (isStrictLift_residue Fact.out Fact.out : IsStrictLift π' _)
    (AlgHom.id O (ResidueField O')) u
  rwa [Algebra.ofId_apply, ResidueField.algebraMap_eq, AlgHom.id_apply] at h

variable (π') in
omit [Module.Finite O O'] [Module.Projective O O'] in
/-- For the canonical map `U → O'`, the composite `U → O' → k'` is a strict lift over `O` of the
residue field `k'` of `O'`. So `free_of_residueField` and the other results on `O`-algebras `U` with
a map to `O'` apply to the canonical map. -/
theorem isStrictLift_toAlgHom_residueField (hU : IsStrictLift π ρU) :
    letI := hU.coefficientAlgebra π'
    haveI := hU.isScalarTower_coefficientAlgebra π'
    IsStrictLift π (IsScalarTower.toAlgHom O U (ResidueField O')) := by
  let := hU.coefficientAlgebra π'
  have := hU.isScalarTower_coefficientAlgebra π'
  have h : IsScalarTower.toAlgHom O U (ResidueField O') = ρU := AlgHom.ext fun u ↦ by
    rw [IsScalarTower.toAlgHom_apply, IsScalarTower.algebraMap_apply U O' (ResidueField O'),
      ResidueField.algebraMap_eq, hU.residue_algebraMap_coefficientAlgebra π']
  rwa [h]

/-- The canonical algebra structure on a strict lift `S` of `A` over a strict lift `U` of the
residue field `k'` of `O'`, for a `k'`-algebra `A`. Its structure map `U → S` is the lift of
`k' → A`. -/
noncomputable abbrev liftAlgebra (hU : IsStrictLift π ρU) (hρ : IsStrictLift π ρ) : Algebra U S :=
  (hU.map hρ ((IsScalarTower.toAlgHom O' (ResidueField O') A).restrictScalars O)).toAlgebra

omit [Module.Finite O O'] [Module.Projective O O'] [Finite (ResidueField O')] in
/-- The canonical map `U → S` is a map of `O`-algebras. -/
theorem isScalarTower_liftAlgebra (hU : IsStrictLift π ρU) (hρ : IsStrictLift π ρ) :
    letI := hU.liftAlgebra hρ
    IsScalarTower O U S :=
  letI := hU.liftAlgebra hρ
  .of_algebraMap_eq' (AlgHom.comp_algebraMap _).symm

omit [Module.Finite O O'] [Module.Projective O O'] [Finite (ResidueField O')] in
/-- The canonical map `U → S` lifts the structure map `k' → A`. -/
theorem apply_algebraMap_liftAlgebra (hU : IsStrictLift π ρU) (hρ : IsStrictLift π ρ) (u : U) :
    letI := hU.liftAlgebra hρ
    ρ (algebraMap U S u) = algebraMap (ResidueField O') A (ρU u) := by
  rw [RingHom.algebraMap_toAlgebra]
  simp

omit [Module.Finite O O'] [Module.Projective O O'] [Algebra O A] [IsScalarTower O O' A] in
/-- For a `k'`-algebra `A`, the map `U → k' → A` factors through the canonical map `U → O'`. -/
private theorem isScalarTower_compHom (hU : IsStrictLift π ρU) :
    letI := hU.coefficientAlgebra π'
    letI := Algebra.compHom A (ρU : U →+* ResidueField O')
    IsScalarTower U O' A := by
  let := hU.coefficientAlgebra π'
  let := Algebra.compHom A (ρU : U →+* ResidueField O')
  refine .of_algebraMap_eq fun u ↦ ?_
  rw [IsScalarTower.algebraMap_apply O' (ResidueField O') A, ResidueField.algebraMap_eq,
    hU.residue_algebraMap_coefficientAlgebra π', Algebra.compHom_algebraMap_apply, RingHom.coe_coe]

omit [IsLocalRing O] [Module.Finite O O'] [Module.Projective O O'] [Finite (ResidueField O)]
  [Fact (maximalIdeal O = Ideal.span {π})] [Fact (π ∈ nonZeroDivisors O)]
  [Finite (ResidueField O')] in
/-- For a `k'`-algebra `A`, the map `U → k' → A` is a map of `O`-algebras. -/
private theorem isScalarTower_compHom_left :
    letI := Algebra.compHom A (ρU : U →+* ResidueField O')
    IsScalarTower O U A := by
  let := Algebra.compHom A (ρU : U →+* ResidueField O')
  refine .of_algebraMap_eq fun x ↦ ?_
  rw [Algebra.compHom_algebraMap_apply, RingHom.coe_coe, ρU.commutes,
    IsScalarTower.algebraMap_apply O O' (ResidueField O'), ← IsScalarTower.algebraMap_apply O',
    ← IsScalarTower.algebraMap_apply]

/-- The reduction `ρ : S → A`, as a map of algebras over the strict lift `U`, which acts on `A`
through its reduction `U → k'`. -/
private noncomputable def reductionAlgHom (hU : IsStrictLift π ρU) (hρ : IsStrictLift π ρ) :
    letI := hU.liftAlgebra hρ
    letI := Algebra.compHom A (ρU : U →+* ResidueField O')
    S →ₐ[U] A :=
  letI := hU.liftAlgebra hρ
  letI := Algebra.compHom A (ρU : U →+* ResidueField O')
  { (ρ : S →+* A) with
    commutes' := fun u ↦ by
      rw [Algebra.compHom_algebraMap_apply]
      exact hU.apply_algebraMap_liftAlgebra hρ u }

omit [Module.Finite O O'] [Module.Projective O O'] [Finite (ResidueField O')] in
/-- The map `reductionAlgHom` has the same underlying function as `ρ`, by definition. -/
private theorem reductionAlgHom_apply (hU : IsStrictLift π ρU) (hρ : IsStrictLift π ρ) (s : S) :
    letI := hU.liftAlgebra hρ
    letI := Algebra.compHom A (ρU : U →+* ResidueField O')
    hU.reductionAlgHom hρ s = ρ s :=
  rfl

omit [Module.Finite O O'] [Module.Projective O O'] [Finite (ResidueField O')] in
/-- The map `reductionAlgHom` is a strict lift over `O`, as `ρ` is. -/
private theorem isStrictLift_reductionAlgHom (hU : IsStrictLift π ρU) (hρ : IsStrictLift π ρ) :
    letI := hU.liftAlgebra hρ
    letI := Algebra.compHom A (ρU : U →+* ResidueField O')
    haveI := hU.isScalarTower_liftAlgebra hρ
    haveI := isScalarTower_compHom_left (A := A) (ρU := ρU)
    IsStrictLift π ((hU.reductionAlgHom hρ).restrictScalars O) := by
  let := hU.liftAlgebra hρ
  let := Algebra.compHom A (ρU : U →+* ResidueField O')
  have := hU.isScalarTower_liftAlgebra hρ
  have := isScalarTower_compHom_left (A := A) (ρU := ρU)
  rwa [show (hU.reductionAlgHom hρ).restrictScalars O = ρ from
    AlgHom.ext (hU.reductionAlgHom_apply hρ)]

/-- **The canonical comparison of strict lifts under a finite extension of coefficients.** Let `O'`
be complete, and finite and projective over `O`. Let `U`, `S` and `S'` be strict lifts of the
residue field `k'` of `O'` over `O`, of a perfect `k'`-algebra `A` over `O`, and of `A` over `O'`.
For the canonical algebra structures on `O'` and `S` over `U`, this is the isomorphism
`O' ⊗[U] S ≃ S'` given by `a ⊗ s ↦ a * c s`, where `c : S → S'` is the canonical map
(`coefficientMapEquiv_tmul`). -/
noncomputable def coefficientMapEquiv (hU : IsStrictLift π ρU) (hρ : IsStrictLift π ρ)
    (hρ' : IsStrictLift π' ρ') :
    letI := hU.coefficientAlgebra π'
    letI := hU.liftAlgebra hρ
    O' ⊗[U] S ≃ₐ[O'] S' :=
  letI := hU.coefficientAlgebra π'
  letI := hU.liftAlgebra hρ
  letI := Algebra.compHom A (ρU : U →+* ResidueField O')
  haveI := hU.isScalarTower_coefficientAlgebra π'
  haveI := hU.isScalarTower_liftAlgebra hρ
  haveI := hU.isScalarTower_compHom (π' := π') (A := A)
  haveI := isScalarTower_compHom_left (A := A) (ρU := ρU)
  (hU.isStrictLift_toAlgHom_residueField π').coefficientEquiv
    (hU.isStrictLift_reductionAlgHom hρ) hρ'

/-- The canonical comparison isomorphism sends `a ⊗ s` to `a * c s`, where `c` is the canonical map
`S → S'` of strict lifts. -/
@[simp]
theorem coefficientMapEquiv_tmul (hU : IsStrictLift π ρU) (hρ : IsStrictLift π ρ)
    (hρ' : IsStrictLift π' ρ') (a : O') (s : S) :
    letI := hU.coefficientAlgebra π'
    letI := hU.liftAlgebra hρ
    hU.coefficientMapEquiv hρ hρ' (a ⊗ₜ s) =
      algebraMap O' S' a * hρ.map hρ' (AlgHom.id O A) s := by
  have hmap : (hU.isStrictLift_reductionAlgHom hρ).map hρ' (AlgHom.id O A) =
      hρ.map hρ' (AlgHom.id O A) :=
    hρ.eq_map hρ' fun s ↦ by simp [reductionAlgHom_apply]
  simp only [coefficientMapEquiv, coefficientEquiv_tmul, hmap]

/-- **Frobenius under the canonical comparison.** Let `q` and `q ^ f` be the numbers of elements of
the residue fields of `O` and `O'`. Under the canonical isomorphism `O' ⊗[U] S ≃ S'`, the Frobenius
lift `σ'` of `S'` is `a ⊗ s ↦ a ⊗ σ ^ f s`, where `σ` is the Frobenius lift of `S`. -/
theorem coefficientMapEquiv_tmul_frobenius (hU : IsStrictLift π ρU) (hρ : IsStrictLift π ρ)
    (hρ' : IsStrictLift π' ρ') {σ : S →ₐ[O] S}
    (hσ : ∀ s, ρ (σ s) = ρ s ^ Nat.card (ResidueField O)) {σ' : S' →ₐ[O'] S'}
    (hσ' : ∀ s, ρ' (σ' s) = ρ' s ^ Nat.card (ResidueField O')) {f : ℕ}
    (hf : Nat.card (ResidueField O') = Nat.card (ResidueField O) ^ f) (a : O') (s : S) :
    letI := hU.coefficientAlgebra π'
    letI := hU.liftAlgebra hρ
    hU.coefficientMapEquiv hρ hρ' (a ⊗ₜ σ^[f] s) =
      σ' (hU.coefficientMapEquiv hρ hρ' (a ⊗ₜ s)) := by
  rw [coefficientMapEquiv_tmul, coefficientMapEquiv_tmul, map_mul, σ'.commutes,
    hρ.map_frobenius hρ' _ hσ hσ' hf]

end Canonical

end TauCeti.IsStrictLift
