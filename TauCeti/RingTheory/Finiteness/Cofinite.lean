/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.Finiteness.Cofinite
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Cofinite submodules and restriction of scalars

For a submodule over a scalar tower, one can test cofiniteness over the base ring
on the original quotient, without first changing the scalars on the submodule.

Over a Noetherian base ring, the intersection of finitely many submodules with finite quotient has a
finite quotient (`Submodule.finite_quotient_iInf`). If a group acts on an algebra over a
Noetherian ring through a finite quotient, every ideal with finite quotient contains an invariant
ideal with finite quotient (`Ideal.exists_le_finite_quotient_forall_map_eq`).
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

/-- Over a Noetherian base ring `R`, the intersection of a family of submodules which takes finitely
many values has a finite quotient if every member has one. -/
theorem finite_quotient_iInf {ι : Sort*} {R A M : Type*} [Ring R] [IsNoetherianRing R] [Ring A]
    [SMul R A] [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    {S : ι → Submodule A M} (h : (Set.range S).Finite) (hS : ∀ i, Module.Finite R (M ⧸ S i)) :
    Module.Finite R (M ⧸ ⨅ i, S i) := by
  rw [← cofg_restrictScalars_iff_finite_quotient, restrictScalars_iInf, ← sInf_range]
  refine CoFG.sInf_of_finite ((h.image (restrictScalars R)).subset ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact ⟨S i, ⟨i, rfl⟩, rfl⟩
  · rintro _ ⟨i, rfl⟩
    exact (cofg_restrictScalars_iff_finite_quotient R (S i)).2 (hS i)

end Submodule

/-- For finitely many automorphisms `e` of an algebra over a Noetherian ring and an ideal `𝔞` with
finite quotient, the ideals `e 𝔞` have a common lower bound with finite quotient. -/
theorem Ideal.exists_finite_quotient_forall_le_map {R A : Type*} [CommRing R] [IsNoetherianRing R]
    [CommRing A] [Algebra R A] {S : Set (A ≃ₐ[R] A)} (hS : S.Finite) (𝔞 : Ideal A)
    [Module.Finite R (A ⧸ 𝔞)] :
    ∃ 𝔟 : Ideal A, Module.Finite R (A ⧸ 𝔟) ∧ ∀ e ∈ S, 𝔟 ≤ 𝔞.map (e : A →+* A) := by
  have := hS.to_subtype
  refine ⟨⨅ e : S, 𝔞.map (e.val : A →+* A), Submodule.finite_quotient_iInf (Set.finite_range _)
    fun e ↦ ?_, fun e he ↦ iInf_le (fun e : S ↦ 𝔞.map (e.val : A →+* A)) ⟨e, he⟩⟩
  exact .equiv (Ideal.quotientEquivAlg 𝔞 (𝔞.map (e.val : A →+* A)) e.val rfl).toLinearEquiv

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
  · refine Submodule.finite_quotient_iInf ((Set.finite_range fun e : φ.range ↦
      𝔞.comap ((e : A ≃ₐ[R] A) : A →+* A)).subset ?_) fun g ↦ ?_
    · rintro _ ⟨g, rfl⟩
      exact ⟨⟨φ g, g, rfl⟩, rfl⟩
    · exact .of_injective (Ideal.quotientMapₐ 𝔞 (φ g : A →ₐ[R] A) le_rfl).toLinearMap
        (Ideal.quotientMap_injective (f := (φ g : A →+* A)))
  · have h : (⨅ g, 𝔞.comap (φ g : A →+* A)).comap (φ g : A →+* A) =
        ⨅ g, 𝔞.comap (φ g : A →+* A) := by
      rw [Ideal.comap_iInf]
      refine (Equiv.mulRight g).iInf_congr fun h ↦ ?_
      ext; simp
    nth_rw 1 [← h]
    exact Ideal.map_comap_of_surjective _ (φ g).surjective _
