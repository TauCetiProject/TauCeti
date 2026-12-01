/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.NumberTheory.HeckeRing.CosetSystem.Basic
import TauCeti.RepresentationTheory.Coset

/-!
# A double coset operator on invariants

`HeckeCoset.invariantsHecke` sums a representation over the canonical decomposition of a
double coset into left cosets. `HeckeCoset.invariantsHecke_apply` computes the sum, and
`HeckeCoset.invariantsHecke_eq_sum_of_isCosetSystem` uses `Subgroup.IsCosetSystem.exists_equiv`
to compute it with any finite system of representatives.
-/

public section

open DoubleCoset Representation

namespace HeckeCoset

variable {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]
  {Δ : Submonoid G} {Γ₁ Γ₂ : Subgroup G}

/-- For a finite decomposition `D = ⊔ᵢ bᵢΓ₂`, the Hecke operator sends a `Γ₂`-invariant
vector `v` to the `Γ₁`-invariant sum of `ρ(bᵢ)v`. -/
noncomputable def invariantsHecke (D : HeckeCoset Δ Γ₁ Γ₂)
    [Fintype (DecompQuotient Γ₁ Γ₂ (D.rep : G))] (ρ : Representation R G V) :
    invariants (ρ.comp Γ₂.subtype) →ₗ[R] invariants (ρ.comp Γ₁.subtype) :=
  (∑ i : DecompQuotient Γ₁ Γ₂ (D.rep : G),
    (ρ ((i.out : G) * D.rep)).comp (invariants (ρ.comp Γ₂.subtype)).subtype).codRestrict _
    fun v ↦ (mem_invariants _ _).mpr fun γ ↦ by
      -- Left multiplication by `γ` permutes the cosets.
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, Submodule.subtype_apply,
        MonoidHom.comp_apply, Subgroup.coe_subtype, map_sum]
      refine Fintype.sum_equiv (MulAction.toPerm γ) _ _ fun i ↦ ?_
      rw [MulAction.toPerm_apply, ← mul_apply_eq_comp, ← map_mul, ← mul_assoc]
      apply ρ.apply_eq_apply_of_quotientGroup_mk_eq v.property
      have hmk : QuotientGroup.mk (γ * i.out) = γ • i := MulAction.Quotient.mk_smul_out _ γ i
      have hconj := conj_mem_of_mk_eq (H₂ := Γ₂) (D.rep : G)
        (hmk.trans (QuotientGroup.out_eq' (γ • i)).symm)
      apply QuotientGroup.eq.mpr
      simpa only [Subgroup.coe_mul, mul_inv_rev, mul_assoc] using hconj

variable (D : HeckeCoset Δ Γ₁ Γ₂) [Fintype (DecompQuotient Γ₁ Γ₂ (D.rep : G))]
  (ρ : Representation R G V)

/-- The value of `invariantsHecke` is the sum over the canonical left coset representatives
`i.out * D.rep`. -/
@[simp]
theorem invariantsHecke_apply (v : invariants (ρ.comp Γ₂.subtype)) :
    (D.invariantsHecke ρ v : V) =
      ∑ i : DecompQuotient Γ₁ Γ₂ (D.rep : G), ρ ((i.out : G) * D.rep) (v : V) := by
  rw [invariantsHecke, LinearMap.codRestrict_apply, LinearMap.sum_apply]
  simp only [LinearMap.comp_apply, Submodule.subtype_apply]

/-- The value of `invariantsHecke` can be computed with any finite left coset system for
the double coset represented by `D.rep`. -/
theorem invariantsHecke_eq_sum_of_isCosetSystem {ι : Type*} [Fintype ι]
    {a : ι → G} (ha : Γ₁.IsCosetSystem Γ₂ (D.rep : G) a)
    (v : invariants (ρ.comp Γ₂.subtype)) :
    (D.invariantsHecke ρ v : V) = ∑ i, ρ (a i) (v : V) := by
  obtain ⟨e, he⟩ := (Subgroup.isCosetSystem_out_mul Γ₁ Γ₂ (D.rep : G)).exists_equiv ha
  rw [invariantsHecke_apply]
  exact Fintype.sum_equiv e _ _ fun i ↦
    ρ.apply_eq_apply_of_quotientGroup_mk_eq v.property (he i).symm

end HeckeCoset
