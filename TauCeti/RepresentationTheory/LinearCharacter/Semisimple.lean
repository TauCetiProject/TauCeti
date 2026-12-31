/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.WeightSpace
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.LinearCharacter.Intertwining
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Splitting a linear character off a semisimple representation

A semisimple representation `ρ` of a monoid `G` over a field `k` with a nonzero vector `v` on which
`G` acts through a linear character `χ : G →* kˣ` contains the line of `χ` as a direct factor: the
line spanned by `v` is a subrepresentation, isomorphic to the line of `χ`, and semisimplicity gives
it a complementary subrepresentation `σ`, so that `ρ ≃ σ × χ`.

Conversely, a finite-dimensional semisimple representation of a commutative monoid over an
algebraically closed field is a sum of characters: it is spanned by common eigenvectors
(`Representation.span_setOf_forall_apply_eq_smul_eq_top`), and the eigenvalues of a nonzero common
eigenvector form a character `G →* k`, so its weight spaces span and it has a basis of weight
vectors.

## Main results

* `Representation.exists_equiv_prod_ofLinearCharacter`: a semisimple representation with a
  nonzero vector of weight `χ` is the product of a subrepresentation and the line of `χ`.
* `Representation.exists_mem_weightSpace_of_forall_exists_apply_eq_smul`: a nonzero common
  eigenvector of the operators `ρ g` lies in the weight space of its eigenvalue character.
* `Representation.iSup_weightSpace_eq_top`: the weight spaces of a finite-dimensional semisimple
  representation of a commutative monoid over an algebraically closed field span.
* `Representation.exists_basis_mem_weightSpace`: such a representation has a basis of weight
  vectors.
-/

public section

namespace Representation

open scoped Pointwise

variable {K I M : Type*} [CommRing K] [IsDomain K] [Group I] [AddCommGroup M] [Module K M]
  [Module.IsTorsionFree K M]

/-- If each group element moves `ℓ` by a multiple of itself, it acts on `ℓ` by a character. -/
theorem exists_character_of_sub_mem_span_singleton (τ : Representation K I M)
    {ℓ : M} (hτ : ∀ g, ℓ - τ g ℓ ∈ K ∙ ℓ) :
    ∃ χ : I →* K, ∀ g, τ g ℓ = χ g • ℓ := by
  by_cases hℓ : ℓ = 0
  · exact ⟨1, by simp [hℓ]⟩
  have h (g : I) : ∃ a : K, τ g ℓ = a • ℓ := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hτ g)
    exact ⟨1 - c, by rw [sub_smul, one_smul, hc, sub_sub_cancel]⟩
  choose χ hχ using h
  refine ⟨(Units.coeHom K).comp (τ.unitHomOfJointEigenvector χ ℓ hℓ
    fun g ↦ Module.End.mem_eigenspace_iff.mpr (hχ g)), fun g ↦ ?_⟩
  rw [MonoidHom.comp_apply, Units.coeHom_apply, MonoidHom.unitHomOfJointEigenvector_apply, hχ]

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]

/-- **Splitting off a line.** A semisimple representation `ρ` with a nonzero vector on which `G`
acts through the linear character `χ` is the product of a subrepresentation and the line of
`χ`. -/
theorem exists_equiv_prod_ofLinearCharacter {ρ : Representation k G V}
    [ρ.IsSemisimpleRepresentation] {χ : G →* kˣ}
    (h : ρ.weightSpace ((Units.coeHom k).comp χ) ≠ ⊥) :
    ∃ σ : Subrepresentation ρ,
      Nonempty (ρ.Equiv (σ.toRepresentation.prod (ofLinearCharacter χ))) := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  -- the line through `v` is the image of the line of `χ` under `t ↦ t • v`
  let f := (intertwiningMapOfLinearCharacterEquiv χ ρ).symm ⟨v, hv⟩
  have hf : Function.Injective f := fun s t hst ↦
    smul_left_injective k hv0 (by simpa [f] using hst)
  obtain ⟨σ, hσ⟩ := exists_isCompl f.range
  exact ⟨σ, ⟨(Subrepresentation.equivProdOfIsCompl hσ.symm).trans
    ((Equiv.refl _).prodCongr
      (f.equivOfRange hf (IntertwiningMap.range_toSubmodule _ _ f).symm).symm)⟩⟩

/-- A nonzero common eigenvector of the operators `ρ g` is a weight vector: its eigenvalues form a
character `c : G →* k`, and it lies in `ρ.weightSpace c`. -/
theorem exists_mem_weightSpace_of_forall_exists_apply_eq_smul (ρ : Representation k G V) {v : V}
    (hv0 : v ≠ 0) (hv : ∀ g, ∃ c : k, ρ g v = c • v) : ∃ c : G →* k, v ∈ ρ.weightSpace c := by
  choose c hc using hv
  have hmem (g : G) : v ∈ Module.End.eigenspace (ρ g) (c g) :=
    Module.End.mem_eigenspace_iff.mpr (hc g)
  exact ⟨{ toFun := c
           map_one' := MonoidHom.eigenvalue_one_of_jointEigenvector ρ c v hv0 hmem
           map_mul' := MonoidHom.eigenvalue_mul_of_jointEigenvector ρ c v hv0 hmem },
    mem_weightSpace.mpr hc⟩

section IsMulCommutative

variable [IsMulCommutative G] [IsAlgClosed k] [FiniteDimensional k V]

/-- **A semisimple representation of a commutative monoid is the sum of its weight spaces**, over
an algebraically closed field and in finite dimension. -/
theorem iSup_weightSpace_eq_top (ρ : Representation k G V) [ρ.IsSemisimpleRepresentation] :
    ⨆ c : G →* k, ρ.weightSpace c = ⊤ := by
  refine eq_top_iff.mpr ((span_setOf_forall_apply_eq_smul_eq_top ρ).ge.trans
    (Submodule.span_le.mpr fun v hv ↦ ?_))
  rcases eq_or_ne v 0 with rfl | hv0
  · exact zero_mem _
  obtain ⟨c, hc⟩ := exists_mem_weightSpace_of_forall_exists_apply_eq_smul ρ hv0 hv
  exact Submodule.mem_iSup_of_mem c hc

/-- **Weight bases of semisimple representations of commutative monoids**, over an algebraically
closed field and in finite dimension: a basis `b` and characters `c j : G →* k` with
`b j ∈ ρ.weightSpace (c j)`, that is `ρ g (b j) = c j g • b j`. -/
theorem exists_basis_mem_weightSpace (ρ : Representation k G V) [ρ.IsSemisimpleRepresentation] :
    ∃ (b : Module.Basis (Fin (Module.finrank k V)) k V) (c : Fin (Module.finrank k V) → G →* k),
      ∀ j, b j ∈ ρ.weightSpace (c j) := by
  obtain ⟨s, b, hb⟩ := exists_basis_forall_apply_eq_smul ρ
  choose c hc using fun i ↦
    exists_mem_weightSpace_of_forall_exists_apply_eq_smul ρ (b.ne_zero i) (hb i)
  let e := b.indexEquiv (Module.finBasis k V)
  exact ⟨b.reindex e, fun j ↦ c (e.symm j), fun j ↦ by simpa using hc (e.symm j)⟩

end IsMulCommutative

end Representation
