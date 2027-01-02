/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Finiteness.Cofinite
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# Cofinite submodules and restriction of scalars

For a submodule over a scalar tower, one can test cofiniteness over the base ring
on the original quotient, without first changing the scalars on the submodule.

If a group acts on an algebra over a Noetherian ring through a finite quotient, every ideal with
finite quotient contains an invariant ideal with finite quotient
(`Ideal.exists_le_finite_quotient_forall_map_eq`).

Modulo an ideal with finite quotient every element is a root of a monic polynomial over the base
ring (`Ideal.exists_monic_aeval_mem`).
-/

public section

namespace Submodule

/-- Restriction of scalars gives a co-finitely generated submodule over `R` precisely
when the original quotient is finite over `R`. -/
theorem cofg_restrictScalars_iff_finite_quotient (R : Type*) {A M : Type*}
    [Ring R] [Ring A] [SMul R A] [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] (S : Submodule A M) :
    (S.restrictScalars R).CoFG ↔ Module.Finite R (M ⧸ S) :=
  Module.Finite.equiv_iff (Quotient.restrictScalarsEquiv R S)

end Submodule

/-- Modulo an ideal `𝔞` with quotient finite over `R`, every element is a root of a monic polynomial
over `R`. -/
theorem Ideal.exists_monic_aeval_mem {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (𝔞 : Ideal A) [Module.Finite R (A ⧸ 𝔞)] (a : A) :
    ∃ q : Polynomial R, q.Monic ∧ Polynomial.aeval a q ∈ 𝔞 := by
  obtain ⟨q, hq, hqa⟩ := IsIntegral.of_finite R (Ideal.Quotient.mk 𝔞 a)
  refine ⟨q, hq, Ideal.Quotient.eq_zero_iff_mem.1 ?_⟩
  rwa [← Ideal.Quotient.mkₐ_eq_mk R, ← Polynomial.aeval_algHom_apply]

/-- **Invariant cofinite ideals are cofinal.** Let a group `G` act on an algebra `A` over a
Noetherian ring `R` by algebra automorphisms, through a finite quotient of `G`. Then every ideal `𝔞`
for which `A ⧸ 𝔞` is a finite `R`-module contains a `G`-invariant ideal with this property, the
intersection of the translates of `𝔞`. -/
theorem Ideal.exists_le_finite_quotient_forall_map_eq {R A G : Type*} [CommRing R]
    [IsNoetherianRing R] [CommRing A] [Algebra R A] [Group G] (φ : G →* (A ≃ₐ[R] A))
    [φ.ker.FiniteIndex] (𝔞 : Ideal A) [Module.Finite R (A ⧸ 𝔞)] :
    ∃ 𝔟 ≤ 𝔞, Module.Finite R (A ⧸ 𝔟) ∧ ∀ g, 𝔟.map (φ g) = 𝔟 := by
  have : Finite φ.range := .of_equiv _ (QuotientGroup.quotientKerEquivRange φ).toEquiv
  refine ⟨⨅ g, 𝔞.comap (φ g : A →+* A), (iInf_le _ 1).trans_eq ?_, ?_, fun g ↦ ?_⟩
  · ext; simp
  · rw [← Submodule.cofg_restrictScalars_iff_finite_quotient, Submodule.restrictScalars_iInf,
      ← sInf_range]
    refine Submodule.CoFG.sInf_of_finite ((Set.finite_range fun e : φ.range ↦
      (𝔞.comap ((e : A ≃ₐ[R] A) : A →+* A)).restrictScalars R).subset ?_) ?_
    · rintro _ ⟨g, rfl⟩
      exact ⟨⟨φ g, g, rfl⟩, rfl⟩
    · rintro _ ⟨g, rfl⟩
      rw [Submodule.cofg_restrictScalars_iff_finite_quotient]
      exact .of_injective (Ideal.quotientMapₐ 𝔞 (φ g : A →ₐ[R] A) le_rfl).toLinearMap
        (Ideal.quotientMap_injective (f := (φ g : A →+* A)))
  · have h : (⨅ g, 𝔞.comap (φ g : A →+* A)).comap (φ g : A →+* A) =
        ⨅ g, 𝔞.comap (φ g : A →+* A) := by
      rw [Ideal.comap_iInf]
      refine (Equiv.mulRight g).iInf_congr fun h ↦ ?_
      ext; simp
    nth_rw 1 [← h]
    exact Ideal.map_comap_of_surjective _ (φ g).surjective _
