/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.WeightSpace
import Mathlib.LinearAlgebra.Basis.Prod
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

* `Representation.exists_basis_forall_apply_eq_of_sub_mem_span_singleton`: if a semisimple
  action is trivial modulo a line, a generator of that line extends to a basis whose other
  vectors are fixed.
* `Representation.exists_equiv_prod_ofLinearCharacter`: a semisimple representation with a
  nonzero vector of weight `χ` is the product of a subrepresentation and the line of `χ`.
* `Representation.iSup_weightSpace_eq_top`: the weight spaces of a finite-dimensional semisimple
  representation of a commutative monoid over an algebraically closed field span.
* `Representation.exists_basis_mem_weightSpace`: such a representation has a basis of weight
  vectors.
-/

public section

namespace Representation

open scoped Pointwise

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]

open Module in
/-- Let the monoid `I` move every vector by a multiple of `ℓ ≠ 0`. If the action is semisimple,
then `ℓ` belongs to a basis of `M` whose other vectors are fixed by `I`. -/
theorem exists_basis_forall_apply_eq_of_sub_mem_span_singleton
    {n I M : Type*} [Monoid I] [AddCommGroup M] [Module k M]
    (τ : Representation k I M) [IsSemisimpleRepresentation τ] (b₀ : Basis n k M)
    {ℓ : M} (hℓ : ℓ ≠ 0) (hτ : ∀ g m, m - τ g m ∈ k ∙ ℓ) :
    ∃ (b : Basis n k M) (i₀ : n), b i₀ = ℓ ∧ ∀ g, ∀ i ≠ i₀, τ g (b i) = b i := by
  let L : Subrepresentation τ := ⟨k ∙ ℓ, fun g x hx ↦ by
    simpa using (k ∙ ℓ).sub_mem hx (hτ g x)⟩
  -- Semisimplicity gives a stable complement. Displacements in the complement lie in both summands.
  obtain ⟨D, hD⟩ := exists_isCompl L
  let C := D.toSubmodule
  have hc : IsCompl (k ∙ ℓ) C := Subrepresentation.isCompl_toSubmodule.mpr hD
  have hC (g : I) (x : M) (hx : x ∈ C) : τ g x = x :=
    (sub_eq_zero.mp (Submodule.disjoint_def.1 hc.disjoint _ (hτ g x)
      (C.sub_mem hx (D.apply_mem_toSubmodule g hx)))).symm
  let u : k ∙ ℓ := ⟨ℓ, Submodule.mem_span_singleton_self ℓ⟩
  let a := FiniteDimensional.basisSingleton Unit (finrank_span_singleton hℓ) u
    (fun h ↦ hℓ (congrArg Subtype.val h))
  let d := Free.chooseBasis k C
  let b := (a.prod d).map ((k ∙ ℓ).prodEquivOfIsCompl C hc)
  let e := b.indexEquiv b₀
  refine ⟨b.reindex e, e (.inl ()), ?_, fun g i hi ↦ ?_⟩
  · simp [b, Submodule.coe_prodEquivOfIsCompl', a, u]
  obtain ⟨(_ | j), rfl⟩ := e.surjective i
  · exact (hi rfl).elim
  simpa [b, Submodule.coe_prodEquivOfIsCompl'] using hC g _ (d j).property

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

section IsMulCommutative

variable [IsMulCommutative G] [IsAlgClosed k] [FiniteDimensional k V]

/-- **A semisimple representation of a commutative monoid is the sum of its weight spaces**, over
an algebraically closed field and in finite dimension. -/
theorem iSup_weightSpace_eq_top (ρ : Representation k G V) [ρ.IsSemisimpleRepresentation] :
    ⨆ c : G →* k, ρ.weightSpace c = ⊤ := by
  refine eq_top_iff.mpr ((span_setOf_forall_apply_eq_smul_eq_top ρ).ge.trans
    (Submodule.span_le.mpr fun v hv ↦ ?_))
  obtain ⟨c, hc⟩ := exists_mem_weightSpace_of_forall_exists_apply_eq_smul ρ hv
  exact Submodule.mem_iSup_of_mem c hc

/-- **Weight bases of semisimple representations of commutative monoids**, over an algebraically
closed field and in finite dimension: a basis `b` and characters `c j : G →* k` with
`b j ∈ ρ.weightSpace (c j)`, that is `ρ g (b j) = c j g • b j`. -/
theorem exists_basis_mem_weightSpace (ρ : Representation k G V) [ρ.IsSemisimpleRepresentation] :
    ∃ (b : Module.Basis (Fin (Module.finrank k V)) k V) (c : Fin (Module.finrank k V) → G →* k),
      ∀ j, b j ∈ ρ.weightSpace (c j) := by
  obtain ⟨s, b, hb⟩ := exists_basis_forall_apply_eq_smul ρ
  choose c hc using fun i ↦
    exists_mem_weightSpace_of_forall_exists_apply_eq_smul ρ (hb i)
  let e := b.indexEquiv (Module.finBasis k V)
  exact ⟨b.reindex e, fun j ↦ c (e.symm j), fun j ↦ by simpa using hc (e.symm j)⟩

end IsMulCommutative

end Representation
