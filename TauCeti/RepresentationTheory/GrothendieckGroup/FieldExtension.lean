/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.LinearAlgebra.Dimension.End
public import TauCeti.RepresentationTheory.GrothendieckGroup.EulerDuality
public import TauCeti.RepresentationTheory.GrothendieckGroup.Semisimple

/-!
# The Cartan and Euler matrices of a finite field extension

Let `K / k` be a finite field extension, and regard `K` as a finite-dimensional `k`-algebra. Its
only indecomposable finitely generated projective module and its only simple module are both `K`
itself, and every `K`-module is projective, so every higher `Ext` group vanishes
(`CategoryTheory.Abelian.Ext.subsingleton_of_projective`). The Cartan matrix is therefore the
one-by-one identity matrix, and the multiplicity pairing of `[K]` with `[K]` is `1`. The
endomorphism algebra `End_K(K) = K` has `k`-dimension `[K : k]`, however, so the Ext-Euler value
`χ(K, K) = dim_k Hom_K(K, K)` is `[K : k]` and the Ext-Euler matrix of the simple module is
`[K : k]`.

When `K ≠ k`, the simple module `K` is not absolutely simple, and this separates the raw Hom
dimension from the multiplicity pairing:

* the general-field identity `Cᵀ * E = diagonal (fun i ↦ dim_k End_A(S i))` of
  `TauCeti.cartanMatrix_transpose_mul_extEulerMatrix_eq_diagonal` reads `[1] * [d] = [d]` with
  `d = [K : k]`, while the unweighted identity `Cᵀ * E = 1` fails;
* the Euler form differs from the multiplicity pairing and is not a perfect pairing over `ℤ`.

For `k = ℝ` and `K = ℂ`: the Cartan matrix is `[1]`, the endomorphism algebra is `ℂ` with
`dim_ℝ ℂ = 2`, the Ext-Euler matrix is `[2]`, and the multiplicity pairing is `[1]`.

## Main results

* `TauCeti.cartanMatrix_field`: the Cartan matrix of a field is `1`.
* `TauCeti.extEulerMatrix_field`: the Ext-Euler matrix of `K` as a `k`-algebra is `[K : k]`.
* `TauCeti.cartanMatrix_transpose_mul_extEulerMatrix_field_ne_one`: `Cᵀ * E ≠ 1` when
  `[K : k] ≠ 1`.
* `TauCeti.projectiveExtEuler_field`: `χ([K], [K]) = [K : k]`.
* `TauCeti.projectiveExtEuler_ne_projectiveSimplePairing_field` and
  `TauCeti.not_isPerfPair_projectiveExtEuler_field`: when `[K : k] ≠ 1`, the Euler form is not the
  multiplicity pairing and is not perfect.
* `TauCeti.extEulerMatrix_complex` and `TauCeti.projectiveExtEuler_complex`: for `ℂ` over `ℝ`,
  the Ext-Euler matrix is `2` and `χ([ℂ], [ℂ]) = 2`.

## References

* Peter Webb, *A Course in Finite Group Representation Theory*, Chapter 7, Section 7.4,
  Proposition 7.4.1 and Corollary 7.4.2, for the factor `dim_k End_A(S)` over a general field.
-/

public section

namespace TauCeti

open CategoryTheory
open scoped Matrix ModuleCat.Algebra

universe u

variable (k : Type*) [Field k] (K : Type u) [Field K]

/-! ### The projective and simple module of a field -/

/-- `K` is, up to isomorphism, the only indecomposable finitely generated projective `K`-module. -/
theorem isExhaustiveIndecomposableProjectiveFamily_field :
    IsExhaustiveIndecomposableProjectiveFamily fun _ : Unit ↦ FiniteProjectiveModules.of K K :=
  isExhaustiveIndecomposableProjectiveFamily_of_isLocalRing _ (LinearEquiv.refl _ _)

/-- `K` is, up to isomorphism, the only simple finitely generated `K`-module. -/
theorem isExhaustiveSimpleFamily_field :
    IsExhaustiveSimpleFamily fun _ : Unit ↦ FGModuleCat.of K K :=
  isExhaustiveSimpleFamily_of_isLocalRing _

/-- **The Cartan matrix of a field is the one-by-one identity matrix**, in the bases given by the
field as a projective and as a simple module over itself. -/
@[simp]
theorem cartanMatrix_field :
    cartanMatrix (fun _ : Unit ↦ FiniteProjectiveModules.of K K) (fun _ : Unit ↦ FGModuleCat.of K K)
      (fun _ ↦ isIndecomposableModule_self K) Subsingleton.pairwise
      (isExhaustiveIndecomposableProjectiveFamily_field K) Subsingleton.pairwise
      (isExhaustiveSimpleFamily_field K) = 1 :=
  cartanMatrix_eq_one_of_isSemisimpleRing _ _ _ _ _ _ _ (f := fun _ ↦ LinearMap.id)
    fun _ ↦ Function.surjective_id

/-! ### Euler values over a subfield -/

variable [Algebra k K] [FiniteDimensional k K]

omit [FiniteDimensional k K] in
/-- A bundled `K`-module isomorphic to `K` has an endomorphism algebra of `k`-dimension `[K : k]`
(`LinearEquiv.finrank_end`). It is stated for a bundled `M` so that the `k`-module structure is
the one that `ModuleCat.Algebra` puts on a bundled `K`-module, which is the structure in the
Ext-Euler lemmas. Stated directly for `FGModuleCat.of K K`, instance search would instead pick
`Algebra.toModule` on the carrier `K`, which is not definitionally equal to it for an abstract
`Algebra k K`. Below it is applied to `M = (FGModuleCat.of K K).obj`, whose carrier is `K` by
definition, so that `LinearEquiv.refl K K` serves as `e`. -/
private theorem finrank_end_of_linearEquiv {M : ModuleCat.{u} K} (e : M ≃ₗ[K] K) :
    Module.finrank k (Module.End K M) = Module.finrank k K :=
  LinearEquiv.finrank_end k e

/-- **The Ext-Euler matrix of a finite field extension.** For `K` as a finite-dimensional
`k`-algebra, the Ext-Euler matrix of its simple module `K` is the one-by-one matrix `[K : k]`:
`χ(K, K) = dim_k End_K(K) = dim_k K`. Euler admissibility holds because every finitely generated
`K`-module is its own finite projective resolution. -/
theorem extEulerMatrix_field :
    extEulerMatrix (ModuleCat.isFG K) (ModuleCat.isFG K)
        (isExtensionClosed_finiteModules K) (isExtensionClosed_finiteModules K)
        (isEulerAdmissibleOn_isFG k (finiteModules_le_admitsFiniteResolution K))
        ((simpleClassBasis (fun _ : Unit ↦ FGModuleCat.of K K) Subsingleton.pairwise
          (isExhaustiveSimpleFamily_field K)).map
            (finiteModulesExactK0Equiv K).toIntLinearEquiv)
        ((simpleClassBasis (fun _ : Unit ↦ FGModuleCat.of K K) Subsingleton.pairwise
          (isExhaustiveSimpleFamily_field K)).map
            (finiteModulesExactK0Equiv K).toIntLinearEquiv) =
      (Module.finrank k K : Matrix Unit Unit ℤ) := by
  rw [extEulerMatrix_eq_diagonal_of_isSemisimpleRing,
    finrank_end_of_linearEquiv k K (LinearEquiv.refl K K)]
  exact Matrix.diagonal_natCast _

/-- **The unweighted Cartan/Ext-Euler identity fails for a proper field extension.** When
`[K : k] ≠ 1`, the simple module `K` is not absolutely simple, and `Cᵀ * E = [K : k]` is not the
identity matrix. Thus the hypothesis `dim_k End_A(S i) = 1` of
`TauCeti.cartanMatrix_transpose_mul_extEulerMatrix_eq_one` cannot be dropped. -/
theorem cartanMatrix_transpose_mul_extEulerMatrix_field_ne_one
    (h : Module.finrank k K ≠ 1) :
    (cartanMatrix (fun _ : Unit ↦ FiniteProjectiveModules.of K K)
        (fun _ : Unit ↦ FGModuleCat.of K K)
        (fun _ ↦ isIndecomposableModule_self K) Subsingleton.pairwise
        (isExhaustiveIndecomposableProjectiveFamily_field K) Subsingleton.pairwise
        (isExhaustiveSimpleFamily_field K))ᵀ *
      extEulerMatrix (ModuleCat.isFG K) (ModuleCat.isFG K)
        (isExtensionClosed_finiteModules K) (isExtensionClosed_finiteModules K)
        (isEulerAdmissibleOn_isFG k (finiteModules_le_admitsFiniteResolution K))
        ((simpleClassBasis (fun _ : Unit ↦ FGModuleCat.of K K) Subsingleton.pairwise
          (isExhaustiveSimpleFamily_field K)).map
            (finiteModulesExactK0Equiv K).toIntLinearEquiv)
        ((simpleClassBasis (fun _ : Unit ↦ FGModuleCat.of K K) Subsingleton.pairwise
          (isExhaustiveSimpleFamily_field K)).map
            (finiteModulesExactK0Equiv K).toIntLinearEquiv) ≠ 1 := by
  rw [cartanMatrix_field, extEulerMatrix_field]
  refine fun h' ↦ h ?_
  simpa [Matrix.natCast_apply] using congrFun (congrFun h' ()) ()

/-- **The Euler form of `K` against itself is `[K : k]`**: `χ([K], [K]) = dim_k Hom_K(K, K)`.
By contrast, the multiplicity pairing of `[K]` with `[K]` is `1`
(`TauCeti.projectiveSimplePairing_basis`). -/
theorem projectiveExtEuler_field :
    projectiveExtEuler k K (ExactK0.of (FiniteProjectiveModules.of K K))
      (ExactK0.of (FGModuleCat.of K K)) = Module.finrank k K := by
  rw [projectiveExtEuler_of_of]
  exact_mod_cast finrank_end_of_linearEquiv k K (LinearEquiv.refl K K)

/-- **The Euler form of a proper field extension is not the multiplicity pairing**: when
`[K : k] ≠ 1`, the simple module `K` is not absolutely simple. -/
theorem projectiveExtEuler_ne_projectiveSimplePairing_field (h : Module.finrank k K ≠ 1) :
    projectiveExtEuler k K ≠
      projectiveSimplePairing (fun _ : Unit ↦ FiniteProjectiveModules.of K K)
        (fun _ : Unit ↦ FGModuleCat.of K K)
        (fun _ ↦ isIndecomposableModule_self K) Subsingleton.pairwise
        (isExhaustiveIndecomposableProjectiveFamily_field K) Subsingleton.pairwise
        (isExhaustiveSimpleFamily_field K) := by
  rw [Ne, projectiveExtEuler_eq_projectiveSimplePairing_iff _ _ _ _ _ _ _
    (f := fun _ ↦ LinearMap.id) fun _ ↦ isProjectiveCover_id]
  exact fun h' ↦ h ((finrank_end_of_linearEquiv k K (LinearEquiv.refl K K)).symm.trans (h' ()))

/-- **The Euler form of a proper field extension is not perfect over `ℤ`**: when `[K : k] ≠ 1`,
every value `χ(x, [K])` is divisible by `[K : k]`, so the coordinate functional of `[K]` is not of
the form `χ(x, -)`. -/
theorem not_isPerfPair_projectiveExtEuler_field (h : Module.finrank k K ≠ 1) :
    ¬ (projectiveExtEuler k K).IsPerfPair := by
  rw [projectiveExtEuler_isPerfPair_iff (fun _ : Unit ↦ FiniteProjectiveModules.of K K)
    (fun _ : Unit ↦ FGModuleCat.of K K)
    (fun _ ↦ isIndecomposableModule_self K) Subsingleton.pairwise
    (isExhaustiveIndecomposableProjectiveFamily_field K) Subsingleton.pairwise
    (isExhaustiveSimpleFamily_field K) (f := fun _ ↦ LinearMap.id) fun _ ↦ isProjectiveCover_id]
  exact fun h' ↦ h ((finrank_end_of_linearEquiv k K (LinearEquiv.refl K K)).symm.trans (h' ()))

/-! ### The complex numbers over the reals -/

/-- **The Ext-Euler matrix of `ℂ` over `ℝ` is `[2]`**, although its Cartan matrix is `[1]`
(`TauCeti.cartanMatrix_field`): the simple module `ℂ` has `End_ℂ(ℂ) = ℂ`, of real dimension
two. -/
theorem extEulerMatrix_complex :
    extEulerMatrix (ModuleCat.isFG ℂ) (ModuleCat.isFG ℂ)
        (isExtensionClosed_finiteModules ℂ) (isExtensionClosed_finiteModules ℂ)
        (isEulerAdmissibleOn_isFG ℝ (finiteModules_le_admitsFiniteResolution ℂ))
        ((simpleClassBasis (fun _ : Unit ↦ FGModuleCat.of ℂ ℂ) Subsingleton.pairwise
          (isExhaustiveSimpleFamily_field ℂ)).map
            (finiteModulesExactK0Equiv ℂ).toIntLinearEquiv)
        ((simpleClassBasis (fun _ : Unit ↦ FGModuleCat.of ℂ ℂ) Subsingleton.pairwise
          (isExhaustiveSimpleFamily_field ℂ)).map
            (finiteModulesExactK0Equiv ℂ).toIntLinearEquiv) = 2 := by
  rw [extEulerMatrix_field, Complex.finrank_real_complex, Nat.cast_ofNat]

/-- **The Euler form of `ℂ` over `ℝ` pairs `[ℂ]` with itself to `2`**, whereas the multiplicity
pairing gives `1` (`TauCeti.projectiveSimplePairing_basis`). -/
theorem projectiveExtEuler_complex :
    projectiveExtEuler ℝ ℂ (ExactK0.of (FiniteProjectiveModules.of ℂ ℂ))
      (ExactK0.of (FGModuleCat.of ℂ ℂ)) = 2 := by
  rw [projectiveExtEuler_field, Complex.finrank_real_complex, Nat.cast_ofNat]

end TauCeti
