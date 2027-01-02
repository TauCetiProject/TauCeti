/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
public import TauCeti.Topology.Algebra.Group.SmoothCharacter
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Diagonal

/-!
# Smooth characters of the group of diagonal matrices

For an injective labelling `b` of the indices, `TauCeti.leviSubgroup b R` is the group of invertible
diagonal matrices. Its characters have the form `diag(t) ↦ ∏ i, ψ i (t i)` for characters `ψ i` of
`Rˣ`. Such a character is smooth exactly when all the `ψ i` are.

## Main results

* `TauCeti.isSmoothCharacter_leviSubgroup_iff_forall`: the criterion for diagonal matrices of any
  size.
* `TauCeti.isSmoothCharacter_leviSubgroup_fin_two_iff`: the case of `GL₂`, in terms of
  `TauCeti.GL2Borel.mk`.
-/

public section

open Matrix Topology

namespace TauCeti

variable {m α : Type*} [Fintype m] [DecidableEq m] {b : m → α} {R : Type*} [CommRing R]
  [TopologicalSpace R] [ContinuousMul R] {A : Type*} [CommMonoid A]

/-- **Smooth characters of the diagonal matrices**: the character `diag(t) ↦ ∏ i, ψ i (t i)` is
smooth exactly when every `ψ i` is. -/
theorem isSmoothCharacter_leviSubgroup_iff_forall (hb : Function.Injective b)
    {χ : leviSubgroup b R →* Aˣ} {ψ : m → Rˣ →* Aˣ}
    (h : ∀ t, χ ⟨_, diagGL_mem_leviSubgroup b t⟩ = ∏ i, ψ i (t i)) :
    IsSmoothCharacter χ ↔ ∀ i, IsSmoothCharacter (ψ i) := by
  let f : (m → Rˣ) →* leviSubgroup b R :=
    (GeneralLinearGroup.diagonal (R := R) (n := m)).codRestrict _ (diagGL_mem_leviSubgroup b)
  have hf : IsHomeomorph f := isHomeomorph_iff_isEmbedding_surjective.2
    ⟨isEmbedding_diagGL.codRestrict _ _, fun ⟨g, hg⟩ ↦ by
      obtain ⟨t, rfl⟩ := (leviSubgroup_eq_range_diagonal_of_injective hb R).le hg
      exact ⟨t, rfl⟩⟩
  refine ⟨fun hχ i ↦ ?_, fun hψ ↦ ?_⟩
  · have hi : Continuous (MonoidHom.mulSingle (fun _ : m ↦ Rˣ) i) :=
      continuous_mulSingle (A := fun _ : m ↦ Rˣ) i
    convert (hχ.comp hf.continuous).comp hi
    refine MonoidHom.ext fun a ↦ ((h _).trans ?_).symm
    rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp
  · have hp : IsSmoothCharacter (∏ i, (ψ i).comp (Pi.evalMonoidHom (fun _ ↦ Rˣ) i)) :=
      Finset.prod_induction _ _ (fun _ _ ↦ .mul) isSmoothCharacter_one
        fun i _ ↦ (hψ i).comp (continuous_apply i)
    have hχf : χ.comp f = ∏ i, (ψ i).comp (Pi.evalMonoidHom (fun _ ↦ Rˣ) i) :=
      MonoidHom.ext fun t ↦ (h t).trans (by simp)
    rw [← hχf, isSmoothCharacter_iff, ← MonoidHom.comap_ker, Subgroup.coe_comap] at hp
    exact isSmoothCharacter_iff.2 (hf.isQuotientMap.isOpen_preimage.1 hp)

/-- **Smooth characters of the diagonal matrices in `GL₂`**: the character
`!![a, 0; 0, d] ↦ χ₁ a * χ₂ d` is smooth exactly when `χ₁` and `χ₂` are. -/
theorem isSmoothCharacter_leviSubgroup_fin_two_iff {χ₁ χ₂ : Rˣ →* Aˣ}
    {χ : leviSubgroup (id : Fin 2 → Fin 2) R →* Aˣ}
    (h : ∀ a d (ht : GL2Borel.mk a d 0 ∈ leviSubgroup id R), χ ⟨_, ht⟩ = χ₁ a * χ₂ d) :
    IsSmoothCharacter χ ↔ IsSmoothCharacter χ₁ ∧ IsSmoothCharacter χ₂ := by
  refine (isSmoothCharacter_leviSubgroup_iff_forall Function.injective_id (ψ := ![χ₁, χ₂])
    fun t ↦ ?_).trans Fin.forall_fin_two
  have hd : GeneralLinearGroup.diagonal t = GL2Borel.mk (t 0) (t 1) 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [Fin.prod_univ_two]
  exact (congrArg χ (Subtype.ext hd)).trans (h _ _ (hd ▸ diagGL_mem_leviSubgroup id t))

end TauCeti
