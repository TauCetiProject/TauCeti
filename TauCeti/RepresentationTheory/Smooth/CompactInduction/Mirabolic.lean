/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Mirabolic
public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.RepresentationTheory.Smooth.CompactInduction.CharacterOrbit
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Mirabolic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.RepresentationTheory.Smooth.Coinvariants.CharacterFibres.LocalField

/-!
# The Bernstein–Zelevinsky exact sequence for the mirabolic subgroup

The mirabolic subgroup `P` of `GL (n + 1)` consists of the matrices `[[a, x], [0, 1]]` with `a` in
`GL n` and `x` a column vector. Its unipotent radical `U`, where `a = 1`, is the group of column
vectors. A row `y₀` and a character `ψ` of the base field `F` define the character
`x ↦ ψ (x ⬝ᵥ y₀)` of `U`, and conjugation by `[[a, x], [0, 1]]` replaces `y₀` by `y₀ a`. Hence, for
`y₀ ≠ 0`, the orbit of this character consists of the characters of all nonzero rows, and its
stabilizer `H` consists of the matrices with `y₀ a = y₀`.

Let `F` be a nonarchimedean local field and `ψ` nontrivial and locally constant. We show that every
smooth representation `V` of `P` has an exact sequence

`0 → c-Ind_H^P V_{U,ψ} → V → V_U → 0`,

where `V_{U,ψ}` are the twisted coinvariants for the character of `y₀`. If `y₀` is the last
standard row, then `H` is the semidirect product of `U` with the mirabolic subgroup of `GL n`, and
this is the exact sequence `0 → Φ⁺ Φ⁻ V → V → Ψ⁺ Ψ⁻ V → 0` of Bernstein and Zelevinsky, up to the
normalization of the functors. For `n = 1` we have `H = U`
(`TauCeti.mirabolicGL.rowStabilizer_eq_ker_block`). In this case the sequence lies behind the
description of the Kirillov model of an irreducible infinite-dimensional complex representation of
`GL₂`, where `V_{U,ψ}` has dimension one: the model contains the locally constant functions with
compact support on `Fˣ`, with quotient the Jacquet module.

The coefficients are any commutative ring `A` such that the values of `ψ` other than `1` differ from
`1` by units. This is automatic if `A` is a field, and it implies that the residue characteristic of
`F` is invertible in `A`. It cannot be dropped: for the product of two fields and a character `ψ`
that is trivial in the second, the twisted coinvariants do not see the nontrivial characters of `U`
with values in the second field.

## Main definitions

* `TauCeti.mirabolicGL.compactInductionToRep`: the embedding `c-Ind_H^P V_{U,ψ} → V`.

## Main results

* `TauCeti.mirabolicGL.isOpenCharacterOrbit`: the conjugates of the character of a nonzero row form
  an open orbit. By `TauCeti.mirabolicGL.range_vecMul_block` it consists of the characters of all
  nonzero rows.
* `TauCeti.mirabolicGL.compactInductionToRep_injective`,
  `TauCeti.mirabolicGL.exact_compactInductionToRep_toCoinvariantsMkQ`: the exact sequence.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive `p`-adic groups I*,
  Ann. Sci. École Norm. Sup. (4) 10 (1977), §3.2.
* M. Emerton and D. Helm, *The local Langlands correspondence for `GL_n` in families*, Ann. Sci.
  École Norm. Sup. (4) 47 (2014), §3.1.
* C. Bushnell and G. Henniart, *The local Langlands conjecture for `GL(2)`*, §§8 and 36, for
  `n = 1`.
-/

public section

open Matrix Multiplicative Topology ValuativeRel

namespace TauCeti

namespace mirabolicGL

section Field

variable {F : Type*} [Field F] {n : ℕ}

variable [TopologicalSpace F] [IsTopologicalRing F]

/-- For a nonzero row `y₀`, the characters of the unipotent radical of the mirabolic subgroup that
are conjugate to the character `ψ (x ⬝ᵥ y₀)` are the `ψ (x ⬝ᵥ y)` for `y` in the open orbit
of `y₀`. -/
theorem isOpenCharacterOrbit [IsOpenUnits F] {A : Type*} [CommRing A]
    (ψ : AddChar F Aˣ) {y₀ : Fin n → F} (hy₀ : y₀ ≠ 0) :
    Representation.IsOpenCharacterOrbit (dotProductBilin F F) ψ (unipotentChar ψ y₀)
      (unipotentEquiv F n).toMonoidHom (rowStabilizer y₀)
      fun g ↦ y₀ ᵥ* (block F n g : Matrix (Fin n) (Fin n) F) where
  continuous_hom := continuous_unipotentEquiv
  surjective_hom := (unipotentEquiv F n).surjective
  apply_conjNormal g x := by
    have h : (block F n g : Matrix (Fin n) (Fin n) F) *ᵥ x.toAdd ⬝ᵥ y₀ =
        x.toAdd ⬝ᵥ y₀ ᵥ* (block F n g : Matrix (Fin n) (Fin n) F) := by
      rw [dotProduct_comm, dotProduct_mulVec, dotProduct_comm]
    simp [conjNormal_unipotentEquiv, h]
  continuous_orbit := continuous_const.matrix_vecMul (Units.continuous_val.comp continuous_block)
  isOpenMap_orbit := isOpenMap_vecMul_block hy₀
  orbit_eq_iff g g' := by
    rw [mem_rowStabilizer_iff, map_mul, map_inv, Units.val_mul, ← vecMul_vecMul,
      GeneralLinearGroup.vecMul_eq_iff_eq_vecMul_inv (block F n g')⁻¹, inv_inv]

end Field

section LocalField

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {A : Type*} [CommRing A] {ψ : AddChar F Aˣ}

variable (h0 : {x | ψ x = 1} ∈ 𝓝 (0 : F)) (h1 : ψ ≠ 1)
  (hψ : ∀ r, ψ r ≠ 1 → IsUnit ((ψ r : A) - 1)) {y₀ : Fin n → F} (hy₀ : y₀ ≠ 0)
  {V : Type*} [AddCommGroup V] [Module A V] (ρ : Representation A (mirabolicGL F n) V) [ρ.IsSmooth]

/-- For a smooth representation `V` of the mirabolic subgroup over a nonarchimedean local field, the
embedding into `V` of the compact induction of the twisted coinvariants `V_{U,ψ}` from the
stabilizer of the character of a nonzero row `y₀`. It sends a function `f` to the vector `v` with
zero class in `V_U` and `[ρ g v] = f g` for all `g`. -/
noncomputable def compactInductionToRep :
    (ρ.toTwistedCoinvariants
        (isOpenCharacterOrbit ψ hy₀).apply_conjNormal_of_mem).compactInduction.toRepresentation
      |>.IntertwiningMap ρ :=
  (isOpenCharacterOrbit ψ hy₀).compactInductionToRep ρ
    (Matrix.isAveragingPairing_dotProductBilin h0 h1 hψ) (range_vecMul_block hy₀)

/-- The function `f` in the compact induction is `g ↦ [ρ g v]` for its image `v` in `V`. -/
@[simp]
theorem mk_apply_compactInductionToRep
    (f : (ρ.toTwistedCoinvariants
      (isOpenCharacterOrbit ψ hy₀).apply_conjNormal_of_mem).compactInduction.toSubmodule)
    (g : mirabolicGL F n) :
    Representation.Coinvariants.mk
      (Representation.charTwist (unipotentChar ψ y₀)⁻¹ (ρ.comp (block F n).ker.subtype))
      (ρ g (compactInductionToRep h0 h1 hψ hy₀ ρ f)) = f.val.val g :=
  (isOpenCharacterOrbit ψ hy₀).mk_apply_compactInductionToRep ρ _ _ f g

/-- The embedding of the compact induction `c-Ind_H^P V_{U,ψ}` into `V` is injective. -/
theorem compactInductionToRep_injective :
    Function.Injective (compactInductionToRep h0 h1 hψ hy₀ ρ) :=
  (isOpenCharacterOrbit ψ hy₀).compactInductionToRep_injective ρ _ _

/-- **The Bernstein–Zelevinsky exact sequence of the mirabolic subgroup** over a nonarchimedean
local field: for a smooth representation `V`, the image of `c-Ind_H^P V_{U,ψ}` in `V` is the kernel
of `V → V_U`. -/
theorem exact_compactInductionToRep_toCoinvariantsMkQ :
    Function.Exact (compactInductionToRep h0 h1 hψ hy₀ ρ)
      (ρ.toCoinvariantsMkQ (block F n).ker) :=
  (isOpenCharacterOrbit ψ hy₀).exact_compactInductionToRep_toCoinvariantsMkQ ρ _ _

end LocalField

end mirabolicGL

end TauCeti
