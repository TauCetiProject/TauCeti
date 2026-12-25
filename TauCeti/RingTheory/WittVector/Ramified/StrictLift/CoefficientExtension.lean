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
assumptions on the ramification: for every perfect `k'`-algebra `A` there is an isomorphism
`O' ⊗_{W_π(k')} W_π(A) ≃ W_π'(A)`.

The role of `W_π(k')` is played by an `O`-algebra `U` together with an `O`-algebra map `U → O'`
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
canonical maps between strict lifts. This gives the comparison for any strict lifts `U` of `k'` and
`S` of `A` over `O` (`TauCeti.IsStrictLift.exists_algEquiv_tensorProduct_map`), in particular for
the rings of ramified Witt vectors.

## Main definitions

* `TauCeti.IsStrictLift.coefficientEquiv`: the isomorphism `O' ⊗[U] S ≃ₐ[O'] S'`.

## Main results

* `TauCeti.IsStrictLift.baseChange_of_residueField`: `O' ⊗[U] S` is a strict lift over `O'`.
* `TauCeti.IsStrictLift.coefficientEquiv_tmul`: the isomorphism on pure tensors.
* `TauCeti.IsStrictLift.exists_algEquiv_tensorProduct_map`: the comparison for the canonical
  algebra structures over a strict lift of `k'`.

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

/-- Let `U` be an `O`-algebra with a map to `O'` such that `U` is a strict lift over `O` of the
residue field of `O'`. Then `π` is a nonzerodivisor of `O`, because it is one in `U` and the
composite `O → U → O'` is injective. -/
theorem mem_nonZeroDivisors_of_residueField
    (hU : IsStrictLift π (IsScalarTower.toAlgHom O U (ResidueField O'))) :
    π ∈ nonZeroDivisors O := by
  have := Module.free_of_flat_of_isLocalRing (R := O) (P := O')
  have h : Function.Injective (algebraMap O U) := by
    refine .of_comp (f := algebraMap U O') ?_
    rw [← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq]
    exact FaithfulSMul.algebraMap_injective O O'
  exact mem_nonZeroDivisors_of_injective h hU.mem_nonZeroDivisors

/-- Let `U` be an `O`-algebra with a map to `O'` such that `U` is a strict lift over `O` of the
residue field of `O'`. Then a generator of the maximal ideal of `O'` is a nonzerodivisor, because it
divides `π`. -/
theorem mem_nonZeroDivisors_of_maximalIdeal_eq_span
    (hU : IsStrictLift π (IsScalarTower.toAlgHom O U (ResidueField O')))
    (hπ' : maximalIdeal O' = Ideal.span {π'}) : π' ∈ nonZeroDivisors O' := by
  have hπ : algebraMap O O' π ∈ nonZeroDivisors O' :=
    Module.Flat.algebraMap_mem_nonZeroDivisors hU.mem_nonZeroDivisors_of_residueField
  obtain ⟨c, hc⟩ : π' ∣ algebraMap O O' π := by
    rw [← Ideal.mem_span_singleton, ← hπ', ← residue_eq_zero_iff, ← ResidueField.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply]
    exact hU.algebraMap_eq_zero
  exact (mul_mem_nonZeroDivisors.1 (hc ▸ hπ)).1

/-- Let `U` be an `O`-algebra with a map to `O'` such that `U` is a strict lift over `O` of the
residue field of `O'`. Then `O'` is free over `U`. -/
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

/-- **Comparison of strict lifts under a finite extension of coefficients.** The canonical
isomorphism `O' ⊗[U] S ≃ S'`, for strict lifts `S` over `O` and `S'` over `O'` of the same algebra
and a strict lift `U` over `O` of the residue field of `O'`. It sends `a ⊗ s` to the product of `a`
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

/-- **`W_π'(A)` as a base change of `W_π(A)`.** Let `O'` be complete, and let `U`, `S` and `S'` be
strict lifts of the residue field `k'` of `O'` over `O`, of a perfect `k'`-algebra `A` over `O`, and
of `A` over `O'`. For the algebra structures on `O'` and `S` over `U` given by the canonical maps of
strict lifts, `a ⊗ s ↦ a * c s` is an isomorphism `O' ⊗[U] S ≃ S'`, where `c : S → S'` is the
canonical map. -/
theorem exists_algEquiv_tensorProduct_map (hU : IsStrictLift π ρU) (hρ : IsStrictLift π ρ)
    (hρ' : IsStrictLift π' ρ') :
    letI : Algebra U O' := (hU.map (isStrictLift_residue Fact.out Fact.out : IsStrictLift π' _)
      (AlgHom.id O (ResidueField O'))).toAlgebra
    letI : Algebra U S := (hU.map hρ
      ((IsScalarTower.toAlgHom O' (ResidueField O') A).restrictScalars O)).toAlgebra
    ∃ e : O' ⊗[U] S ≃ₐ[O'] S', ∀ a s,
      e (a ⊗ₜ s) = algebraMap O' S' a * hρ.map hρ' (AlgHom.id O A) s := by
  have hO' : IsStrictLift π' (Algebra.ofId O' (ResidueField O')) :=
    isStrictLift_residue Fact.out Fact.out
  let g := hU.map hO' (AlgHom.id O (ResidueField O'))
  let i : ResidueField O' →ₐ[O] A :=
    (IsScalarTower.toAlgHom O' (ResidueField O') A).restrictScalars O
  let h := hU.map hρ i
  let : Algebra U O' := g.toAlgebra
  let : Algebra U S := h.toAlgebra
  let : Algebra U A := ((algebraMap O' A).comp (algebraMap U O')).toAlgebra
  have : IsScalarTower O U O' := .of_algebraMap_eq fun x ↦ (g.commutes x).symm
  have : IsScalarTower O U S := .of_algebraMap_eq fun x ↦ (h.commutes x).symm
  have : IsScalarTower U O' A := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower O U A := .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply U O' A, ← IsScalarTower.algebraMap_apply O U O',
      ← IsScalarTower.algebraMap_apply]
  have hgU (u : U) : algebraMap O' (ResidueField O') (algebraMap U O' u) = ρU u :=
    hU.apply_map hO' (AlgHom.id O (ResidueField O')) u
  have hU' : IsStrictLift π (IsScalarTower.toAlgHom O U (ResidueField O')) := by
    convert hU
    ext u
    exact (IsScalarTower.algebraMap_apply U O' (ResidueField O') u).trans (hgU u)
  -- The reduction of `S` is `U`-linear.
  let ρ₁ : S →ₐ[U] A :=
    { (ρ : S →+* A) with
      commutes' := fun u ↦ by
        refine (hU.apply_map hρ i u).trans ?_
        rw [← hgU, IsScalarTower.algebraMap_apply U O' A]
        exact (IsScalarTower.algebraMap_apply O' (ResidueField O') A _).symm }
  have hρ₁ : IsStrictLift π (ρ₁.restrictScalars O) := hρ
  exact ⟨hU'.coefficientEquiv hρ₁ hρ', hU'.coefficientEquiv_tmul hρ₁ hρ'⟩

end Canonical

end TauCeti.IsStrictLift
