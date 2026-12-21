/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.RingTheory.NoncommSymmetricFunction.Basic

/-!
# The grading of noncommutative symmetric functions

The semiring `NSym` of noncommutative symmetric functions is graded with the generator `H_n` in
degree `n`. The degree `n` component is spanned by the `H_α` with `α` a composition of `n`, which
form a basis of it, and an element lies in degree `n` exactly when its coordinates in the basis
`H_α` are supported on the compositions of `n`.

## Main definitions

* `TauCeti.NoncommSymmetricFunction.homogeneousSubmodule R n`: the degree `n` component, spanned
  by the `H_α` with `α` a composition of `n`.
* `TauCeti.NoncommSymmetricFunction.basisHomogeneousSubmodule R n`: the basis `H_α` of the degree
  `n` component.
* `TauCeti.NoncommSymmetricFunction.instGradedAlgebra`: the grading of `NSym`.

## Main results

* `TauCeti.NoncommSymmetricFunction.mem_homogeneousSubmodule_iff`: an element lies in degree `n`
  exactly when its coordinates in the basis `H_α` are supported on the compositions of `n`.
* `TauCeti.NoncommSymmetricFunction.hsymm_mem_homogeneousSubmodule`: `H_n` lies in degree `n`.

## References

* I. M. Gelfand, D. Krob, A. Lascoux, B. Leclerc, V. S. Retakh and J.-Y. Thibon,
  *Noncommutative symmetric functions*, Adv. Math. 112 (1995), 218–348.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356, §5.4.
* The grading is built with `GradedAlgebra.ofAlgHom`, following Mathlib's
  `TensorAlgebra.gradedAlgebra`.
-/

public section

namespace TauCeti

namespace NoncommSymmetricFunction

variable (R : Type*) [CommSemiring R]

/-- The **degree `n` component** of `NSym`: the span of the `H_α` with `α` a composition of `n`. -/
def homogeneousSubmodule (n : ℕ) : Submodule R (NoncommSymmetricFunction R) :=
  Submodule.span R (Set.range (hsymmComposition R (n := n)))

/-- The degree `n` component is the span of the `H_α` with `α` a composition of `n`. -/
theorem homogeneousSubmodule_def (n : ℕ) :
    homogeneousSubmodule R n = Submodule.span R (Set.range (hsymmComposition R (n := n))) := (rfl)

/-- `H_α` lies in degree `n` for `α` a composition of `n`. -/
@[simp]
theorem hsymmComposition_mem_homogeneousSubmodule {n : ℕ} (α : Composition n) :
    hsymmComposition R α ∈ homogeneousSubmodule R n :=
  Submodule.subset_span (Set.mem_range_self α)

/-- **`H_n` lies in degree `n`.** -/
@[simp]
theorem hsymm_mem_homogeneousSubmodule (n : ℕ) : hsymm R n ∈ homogeneousSubmodule R n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa using hsymmComposition_mem_homogeneousSubmodule R (Composition.ones 0)
  · simpa using hsymmComposition_mem_homogeneousSubmodule R (Composition.single n hn)

/-- **Membership in degree `n`**: `x` lies in degree `n` exactly when its coordinates in the basis
`H_α` are supported on the compositions of `n`. -/
theorem mem_homogeneousSubmodule_iff {n : ℕ} {x : NoncommSymmetricFunction R} :
    x ∈ homogeneousSubmodule R n ↔ ∀ α ∈ ((basisHsymm R).repr x).support, α.1 = n := by
  have h : Set.range (hsymmComposition R (n := n)) = basisHsymm R '' {α | α.1 = n} := by
    ext x
    constructor
    · rintro ⟨α, rfl⟩
      exact ⟨⟨n, α⟩, rfl, basisHsymm_apply R _⟩
    · rintro ⟨⟨m, α⟩, rfl : m = n, rfl⟩
      exact ⟨α, (basisHsymm_apply R ⟨m, α⟩).symm⟩
  rw [homogeneousSubmodule_def, h, Module.Basis.mem_span_image]
  rfl

/-- The `H_α` with `α` a composition of `n` are linearly independent. -/
theorem linearIndependent_hsymmComposition (n : ℕ) :
    LinearIndependent R (hsymmComposition R (n := n)) := by
  simpa [Function.comp_def] using
    (basisHsymm R).linearIndependent.comp (Sigma.mk n) sigma_mk_injective

/-- **The basis `H_α` of the degree `n` component**, indexed by the compositions of `n`. -/
noncomputable def basisHomogeneousSubmodule (n : ℕ) :
    Module.Basis (Composition n) R (homogeneousSubmodule R n) :=
  Module.Basis.span (linearIndependent_hsymmComposition R n)

/-- **The basis vector of `TauCeti.NoncommSymmetricFunction.basisHomogeneousSubmodule` at `α` is
`H_α`.** -/
@[simp]
theorem coe_basisHomogeneousSubmodule_apply (n : ℕ) (α : Composition n) :
    (basisHomogeneousSubmodule R n α : NoncommSymmetricFunction R) = hsymmComposition R α :=
  Module.Basis.coe_span_apply _ α

instance : SetLike.GradedMonoid (homogeneousSubmodule R) where
  one_mem := by simpa using hsymm_mem_homogeneousSubmodule R 0
  mul_mem i j x y hx hy := by
    have h : homogeneousSubmodule R i * homogeneousSubmodule R j ≤
        homogeneousSubmodule R (i + j) := by
      rw [homogeneousSubmodule, homogeneousSubmodule, Submodule.span_mul_span,
        Submodule.span_le]
      rintro _ ⟨_, ⟨α, rfl⟩, _, ⟨β, rfl⟩, rfl⟩
      simpa using hsymmComposition_mem_homogeneousSubmodule R (α.append β)
    exact h (Submodule.mul_mem_mul hx hy)

/- The decomposition of `NSym` into its homogeneous components is the algebra homomorphism sending
`H_n` to itself, placed in degree `n`. It is written out in the statements below, rather than
named by a private definition, because the grading instance must not refer to private
declarations. -/

private theorem lift_of_hsymm (n : ℕ) :
    lift (fun r => DirectSum.of (fun i => homogeneousSubmodule R i) (r + 1)
        ⟨hsymm R (r + 1), hsymm_mem_homogeneousSubmodule R (r + 1)⟩) (hsymm R n) =
      DirectSum.of (fun i => homogeneousSubmodule R i) n
        ⟨hsymm R n, hsymm_mem_homogeneousSubmodule R n⟩ :=
  lift_hsymm (fun n => DirectSum.of (fun i => homogeneousSubmodule R i) n
    ⟨hsymm R n, hsymm_mem_homogeneousSubmodule R n⟩)
    (by simp only [hsymm_zero]; exact DirectSum.of_zero_one _) n

/-- **The grading of `NSym`** with `H_n` in degree `n`: the degree `n` component is
`TauCeti.NoncommSymmetricFunction.homogeneousSubmodule R n`. -/
noncomputable instance instGradedAlgebra : GradedAlgebra (homogeneousSubmodule R) :=
  GradedAlgebra.ofAlgHom _
    (lift fun r => DirectSum.of (fun i => homogeneousSubmodule R i) (r + 1)
      ⟨hsymm R (r + 1), hsymm_mem_homogeneousSubmodule R (r + 1)⟩)
    (algHom_ext fun r => by simp)
    fun i x => by
      -- it suffices to compare the two linear maps on the basis `H_α` of the degree `i` component
      refine LinearMap.congr_fun (f := AlgHom.toLinearMap _ ∘ₗ (homogeneousSubmodule R i).subtype)
        (g := DirectSum.lof R ℕ (fun i => homogeneousSubmodule R i) i)
        ((basisHomogeneousSubmodule R i).ext fun α => ?_) x
      -- the lift sends `H_α` to the ordered product of the `H_(a_k)`, each in its own degree
      rw [LinearMap.comp_apply, Submodule.subtype_apply, coe_basisHomogeneousSubmodule_apply,
        AlgHom.toLinearMap_apply, hsymmComposition_def, map_list_prod, List.map_map,
        DirectSum.lof_eq_of]
      simp only [Function.comp_def, lift_of_hsymm]
      refine (DirectSum.ofList_dProd (fun i => homogeneousSubmodule R i) α.blocks id fun j =>
        ⟨hsymm R j, hsymm_mem_homogeneousSubmodule R j⟩).symm.trans ?_
      exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext
        ((List.dProdIndex_eq_map_sum _ _).trans (by simp [α.blocks_sum]) : _ = i)
        (by simp [GradedMonoid.mk, hsymmComposition_def]))

end NoncommSymmetricFunction

end TauCeti
