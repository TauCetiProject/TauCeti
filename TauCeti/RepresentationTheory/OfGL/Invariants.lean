/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.RepresentationTheory.OfGL
import TauCeti.RepresentationTheory.Invariants

/-!
# Invariants of a matrix representation

For a homomorphism `ψ : H →* GL_n(A)` the invariants of `Representation.ofGL ψ` are the vectors of
`A^n` fixed by every matrix `ψ h`, that is, the intersection of the kernels of `ψ h - 1`. This file
records the basic description of these invariants. Restricting `ψ` to a subgroup gives the
invariants of that subgroup, such as an inertia or a decomposition group.

## Main results

* `Representation.mem_invariants_ofGL`, `Representation.invariants_ofGL_eq_iInf_ker`: membership
  means that every `ψ h` fixes the vector; equivalently the invariants are the intersection of the
  kernels of `ψ h - 1`.
* `Representation.toMatrix'_averageMap_ofGL`: the matrix of the averaging map onto the invariants is
  the average of the matrices `ψ h`.
* `Representation.invariants_ofGL_eq_top_iff`: the invariants are everything exactly when `ψ` is
  trivial.
* `Representation.invariants_ofGL_conj`: conjugating `ψ` by a matrix `M` moves the invariants by
  `M`.
* `Representation.mem_invariants_ofGL_iff_of_forall_eq_diagonal`,
  `Representation.invariants_ofGL_eq_span_single_one`: if `H` acts through diagonal matrices
  `diag(χ, 1)` and `χ h₀ - 1` is a unit for some `h₀`, the invariants are the line `A e₂`.
-/

public section

open Matrix

namespace Representation

variable {H : Type*} [Group H] {n : Type*} [Fintype n] [DecidableEq n] {A : Type*} [CommRing A]

/-- A vector is invariant under `Representation.ofGL ψ` exactly when every matrix `ψ h` fixes
it. -/
theorem mem_invariants_ofGL {ψ : H →* GL n A} {v : n → A} :
    v ∈ (ofGL ψ).invariants ↔ ∀ h, (ψ h : Matrix n n A) *ᵥ v = v := by
  simp [mem_invariants]

/-- The matrix of the averaging map of `Representation.ofGL ψ`, for a finite group whose order is
invertible, is the average of the matrices `ψ h`. -/
theorem toMatrix'_averageMap_ofGL [Fintype H] [Invertible (Fintype.card H : A)] (ψ : H →* GL n A) :
    LinearMap.toMatrix' (ofGL ψ).averageMap =
      ⅟(Fintype.card H : A) • ∑ h, (ψ h : Matrix n n A) := by
  rw [averageMap_eq_invOf_card_smul_norm]
  simp [Representation.norm]

/-- **The invariants are everything exactly when the representation is trivial.** -/
theorem invariants_ofGL_eq_top_iff {ψ : H →* GL n A} : (ofGL ψ).invariants = ⊤ ↔ ψ = 1 := by
  refine ⟨fun h ↦ MonoidHom.ext fun g ↦ ?_, fun h ↦ eq_top_iff.2 fun v _ ↦ by simp [h]⟩
  rw [one_apply, Units.ext_iff, Units.val_one]
  exact Matrix.ext_iff_mulVec.2 fun v ↦ by
    simpa using mem_invariants_ofGL.1 (h ▸ Submodule.mem_top) g

/-- **Conjugating the representation transports the invariants.** Conjugating `ψ` by an
invertible matrix `M` moves the invariants by `M`. -/
theorem invariants_ofGL_conj (ψ : H →* GL n A) (M : GL n A) :
    (ofGL ((MulAut.conj M : GL n A →* GL n A).comp ψ)).invariants =
      (ofGL ψ).invariants.map (mulVecLin (M : Matrix n n A)) := by
  -- Multiplying by `M` is inverted by multiplying by `M⁻¹`.
  have key : ∀ x y : n → A, (M : Matrix n n A) *ᵥ x = y ↔ x = (↑M⁻¹ : Matrix n n A) *ᵥ y :=
    fun x y ↦ ⟨fun h ↦ by simp [← h, mulVec_mulVec], fun h ↦ by simp [h, mulVec_mulVec]⟩
  ext v
  simp only [Submodule.mem_map, mulVecLin_apply, key, exists_eq_right, mem_invariants_ofGL]
  refine forall_congr' fun g ↦ ?_
  simp only [MonoidHom.comp_apply, MonoidHom.coe_ofClass, MulAut.conj_apply, Units.val_mul,
    ← mulVec_mulVec]
  rw [key]

/-- If `H` acts through diagonal matrices `diag(d h)`, a vector `v` is invariant exactly when
`d h i * v i = v i` for every `h` and every index `i`. -/
theorem mem_invariants_ofGL_iff_of_forall_eq_diagonal {ψ : H →* GL n A} {d : H → n → A}
    (hψ : ∀ h, (ψ h : Matrix n n A) = Matrix.diagonal (d h)) {v : n → A} :
    v ∈ (ofGL ψ).invariants ↔ ∀ h i, d h i * v i = v i := by
  rw [mem_invariants_ofGL]
  refine forall_congr' fun h ↦ ?_
  rw [hψ h, funext_iff]
  simp [mulVec_diagonal]

/-- The invariants of `Representation.ofGL ψ` are the intersection of the kernels of
`ψ h - 1`. -/
theorem invariants_ofGL_eq_iInf_ker (ψ : H →* GL n A) :
    (ofGL ψ).invariants = ⨅ h, LinearMap.ker (mulVecLin (ψ h : Matrix n n A) - LinearMap.id) := by
  ext v
  simp [Submodule.mem_iInf, sub_eq_zero]

/-- **Acting through `diag(χ, 1)` with a unit `χ(h₀) - 1` fixes exactly the line `A e₂`.**
If every `h` acts by a diagonal matrix `diag(χ h, 1)` and `χ h₀ - 1` is a unit for one `h₀`, the
invariants are the free rank-one direct summand spanned by the second basis vector. -/
theorem invariants_ofGL_eq_span_single_one {ψ : H →* GL (Fin 2) A} {χ : H → A}
    (hψ : ∀ h, (ψ h : Matrix (Fin 2) (Fin 2) A) = Matrix.diagonal ![χ h, 1]) {h₀ : H}
    (hu : IsUnit (χ h₀ - 1)) : (ofGL ψ).invariants = A ∙ Pi.single 1 1 := by
  ext v
  rw [mem_invariants_ofGL_iff_of_forall_eq_diagonal hψ, Submodule.mem_span_singleton]
  constructor
  · intro h
    have h₀ : (χ h₀ - 1) * v 0 = 0 := by
      rw [sub_mul, one_mul, sub_eq_zero]
      simpa using h h₀ 0
    refine ⟨v 1, funext fun i ↦ ?_⟩
    fin_cases i
    · simp [(hu.mul_right_eq_zero).1 h₀]
    · simp
  · rintro ⟨a, rfl⟩ h i
    fin_cases i <;> simp

end Representation
