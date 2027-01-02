/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Unramified.Cartan
public import TauCeti.RepresentationTheory.HeckeAlgebra.FunctionAlgebra

/-!
# The spherical Hecke algebra of an unramified group

Let `E` be a nonarchimedean local field, `𝒢` the split simply connected Chevalley group of Dynkin
type `t`, and `F = γ_σ ∘ 𝒢(φ)` the Frobenius of `𝒢(Breve E)` attached to a symmetry `σ` of the
Dynkin diagram. This file proves by Gelfand's trick that the Hecke algebra of the unramified group
`𝒢(Breve E)^F` with respect to its hyperspecial subgroup `𝒢(𝒪[Breve E])^F` is commutative, over
every commutative semiring of coefficients. It is stated for a group `G` with a subgroup `U` which
an isomorphism identifies with this pair.

The Chevalley involution commutes with `F`, so it acts on `G`, and it sends `g⁻¹` into the double
coset `U g U` for every `g ∈ G`
(`TauCeti.DynkinType.exists_chevalleyInvolution_inv_eq_mul_mul_of_chevalleyGraphAut_map_frobenius_eq`).

## Main results

* `TauCeti.DynkinType.isMulCommutative_heckeFunctionAlgebra_of_map_eq_map_fixedSubgroup`: the
  commutativity of the Hecke algebra.

## References

* J. Tits, *Reductive groups over local fields*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 1 (1979), §3.3.
-/

public section

open ValuativeRel

namespace TauCeti.DynkinType

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

open MaxUnramifiedCompletion

variable {t : DynkinType} (ht : t.Valid) {σ : Equiv.Perm (Fin t.rank)}
  (hσ : σ ∈ t.diagramSymmetry)

/-- The Frobenius `γ_σ ∘ 𝒢(φ)` on the points over `A`. -/
local notation "Φ[" A ", " φ "]" => MonoidHom.comp
  (MulEquiv.toMonoidHom (chevalleyGraphAut ht hσ A))
  (GeneralLinear.IntegralPointsPresentation.map (ChevalleyDatum.pointsPresentation
    (scChevalleyDatum t ht) A) (ChevalleyDatum.pointsPresentation (scChevalleyDatum t ht) A)
    (RingHomClass.toRingHom φ))

/-- The map `𝒢(𝒪[Breve E]) → 𝒢(Breve E)`. -/
local notation "ι" => GeneralLinear.IntegralPointsPresentation.map
  (ChevalleyDatum.pointsPresentation (scChevalleyDatum t ht) 𝒪[Breve E])
  (ChevalleyDatum.pointsPresentation (scChevalleyDatum t ht) (Breve E))
  (algebraMap 𝒪[Breve E] (Breve E))

variable {G : Type*} [Group G] {U : Subgroup G}

/-- **The Hecke algebra of a group isomorphic to an unramified group is commutative.** Let `Ψ` be an
isomorphism of `G` with `𝒢(Breve E)^F` which carries `U` onto `𝒢(𝒪[Breve E])^F`. The Hecke algebra
of `(G, U)` is commutative, for every commutative semiring of coefficients. -/
theorem isMulCommutative_heckeFunctionAlgebra_of_map_eq_map_fixedSubgroup
    (Ψ : G ≃* fixedSubgroup Φ[Breve E, MaxUnramifiedCompletion.frobenius E])
    (hU : U.map ((fixedSubgroup Φ[Breve E, MaxUnramifiedCompletion.frobenius E]).subtype.comp
      Ψ.toMonoidHom) = (fixedSubgroup Φ[𝒪[Breve E], integerFrobenius E]).map ι)
    (A : Type*) [CommSemiring A] : IsMulCommutative (U.HeckeFunctionAlgebra A) := by
  let f := (fixedSubgroup Φ[Breve E, MaxUnramifiedCompletion.frobenius E]).subtype.comp
    Ψ.toMonoidHom
  have hf : Function.Injective f := Subtype.val_injective.comp Ψ.injective
  -- Transport the Chevalley involution of the fixed points to `G`.
  let τ := (t.scChevalleyDatum ht).chevalleyInvolution (Breve E)
  have hτ : (τ : _ →* _).comp Φ[Breve E, MaxUnramifiedCompletion.frobenius E] =
      Φ[Breve E, MaxUnramifiedCompletion.frobenius E].comp τ :=
    MonoidHom.ext (t.chevalleyInvolution_chevalleyGraphAut_comp_map ht hσ _)
  let θ := (Ψ.trans (fixedSubgroupCongr τ hτ)).trans Ψ.symm
  have hθ (g) : f (θ g) = τ (f g) := by
    simp only [f, θ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply,
      Ψ.apply_symm_apply, Subgroup.coe_subtype, coe_fixedSubgroupCongr_apply]
  refine ⟨⟨Subgroup.HeckeFunctionAlgebra.commute_of_inv_mem_doubleCoset θ fun g ↦ ?_⟩⟩
  obtain ⟨a, ha, b, hb, h⟩ :=
    t.exists_chevalleyInvolution_inv_eq_mul_mul_of_chevalleyGraphAut_map_frobenius_eq ht hσ
      (Ψ g).property
  rw [← hU] at ha hb
  obtain ⟨a, ha, rfl⟩ := ha
  obtain ⟨b, hb, rfl⟩ := hb
  have hfg : f g = Ψ g := by
    simp only [f, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype]
  exact ⟨a, ha, b, hb, hf (by rw [hθ, map_inv, map_mul, map_mul, hfg]; exact h)⟩

end TauCeti.DynkinType
