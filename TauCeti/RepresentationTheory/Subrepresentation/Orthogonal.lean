/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Orthogonal complements of subrepresentations

For a representation `ρ` of a group `G` on an `A`-module `V` and a sesquilinear pairing
`B : V →ₛₗ[σ₁] V →ₛₗ[σ₂] W` preserved by `ρ` up to scalars, `B (ρ g u) (ρ g v) = χ g • B u v` for
some function `χ : G → A`, the left orthogonal complement `{w : V | ∀ v ∈ M, B w v = 0}` of a
subrepresentation `M : Subrepresentation ρ` is again a subrepresentation of `ρ`, with underlying
submodule `M.toSubmodule.orthogonalBilin B.flip`. The invariant case is `χ = 1`; the case of a
form preserved up to a character `χ : G →* Aˣ` (a similitude, such as the Weil pairing on a Tate
module, which the Galois group preserves up to the cyclotomic character) is the reason for
allowing a scalar.

For a nondegenerate bilinear form on a finite-dimensional space over a field the left orthogonal
complement of `M` has complementary dimension. Consequently, a nonzero subrepresentation of
minimal dimension in a representation that is not irreducible has at most half the dimension of
the whole space: its orthogonal complement is a nonzero subrepresentation, so it is at least as
large as `M`. No symmetry of the form is needed.

## Main definitions

* `Subrepresentation.leftOrthogonal`: the left orthogonal complement of a subrepresentation under a
  pairing preserved by `ρ` up to scalars, as a subrepresentation of `ρ`.

## Main results

* `Subrepresentation.toSubmodule_leftOrthogonal`: the underlying submodule of
  `M.leftOrthogonal B hB` is `M.toSubmodule.orthogonalBilin B.flip`.
* `Subrepresentation.mem_leftOrthogonal`: `w ∈ M.leftOrthogonal B hB ↔ ∀ v ∈ M, B w v = 0`.
* `Subrepresentation.finrank_leftOrthogonal`: for a nondegenerate bilinear form, the left
  orthogonal complement of `M` has dimension `finrank V - finrank M`.
* `Subrepresentation.two_mul_finrank_le_finrank_of_ne_top` and
  `Subrepresentation.two_mul_finrank_le_finrank_of_not_isIrreducible`: a nonzero subrepresentation
  of minimal dimension, in a representation that is not irreducible, has at most half its
  dimension.

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*,
  Invent. Math. 221 (2020), proof of Lemma 6.1.
-/

public section

namespace Subrepresentation

section Pairing

variable {A G V W : Type*} [CommSemiring A] [Group G] [AddCommMonoid V] [Module A V]
  [AddCommMonoid W] [Module A W] {ρ : Representation A G V} {σ₁ σ₂ : A →+* A} {χ : G → A}

/-- The left orthogonal complement `{w : V | ∀ v ∈ M, B w v = 0}` of a subrepresentation `M` with
respect to a pairing `B : V →ₛₗ[σ₁] V →ₛₗ[σ₂] W` preserved by `ρ` up to the scalars `χ g`, as a
subrepresentation of `ρ`. -/
def leftOrthogonal (B : V →ₛₗ[σ₁] V →ₛₗ[σ₂] W) (hB : ∀ g u v, B (ρ g u) (ρ g v) = χ g • B u v)
    (M : Subrepresentation ρ) : Subrepresentation ρ where
  toSubmodule := M.toSubmodule.orthogonalBilin B.flip
  apply_mem_toSubmodule g w hw := by
    rw [Submodule.mem_orthogonalBilin] at hw ⊢
    intro v hv
    have h := hw _ (M.apply_mem_toSubmodule g⁻¹ hv)
    rw [LinearMap.flip_apply] at h ⊢
    rw [← Representation.self_inv_apply ρ g v, hB, h, smul_zero]

/-- The underlying submodule of `M.leftOrthogonal B hB` is
`M.toSubmodule.orthogonalBilin B.flip`. -/
@[simp]
theorem toSubmodule_leftOrthogonal (B : V →ₛₗ[σ₁] V →ₛₗ[σ₂] W)
    (hB : ∀ g u v, B (ρ g u) (ρ g v) = χ g • B u v) (M : Subrepresentation ρ) :
    (M.leftOrthogonal B hB).toSubmodule = M.toSubmodule.orthogonalBilin B.flip :=
  (rfl)

/-- A vector lies in `M.leftOrthogonal B hB` if and only if it pairs to zero on the left with every
vector of `M`. -/
@[simp]
theorem mem_leftOrthogonal {B : V →ₛₗ[σ₁] V →ₛₗ[σ₂] W}
    {hB : ∀ g u v, B (ρ g u) (ρ g v) = χ g • B u v} {M : Subrepresentation ρ} {w : V} :
    w ∈ M.leftOrthogonal B hB ↔ ∀ v ∈ M, B w v = 0 :=
  Submodule.mem_orthogonalBilin

end Pairing

section Field

open Module

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V} {χ : G → k} {B : LinearMap.BilinForm k V}

/-- For a nondegenerate bilinear form on a finite-dimensional space, the left orthogonal
complement of a subrepresentation has complementary dimension. -/
theorem finrank_leftOrthogonal [FiniteDimensional k V] (hB : B.Nondegenerate)
    (hρB : ∀ g u v, B (ρ g u) (ρ g v) = χ g • B u v) (M : Subrepresentation ρ) :
    finrank k (M.leftOrthogonal B hρB).toSubmodule = finrank k V - finrank k M.toSubmodule :=
  B.flip.finrank_orthogonal hB.flip M.toSubmodule

/-- **Minimal subrepresentations under a form preserved up to scalars.** Let `B` be a
nondegenerate bilinear form on a representation `ρ`, preserved by `ρ` up to the scalars `χ g`.
If `M` is a proper subrepresentation whose dimension is at most that of every nonzero
subrepresentation, then `M` has at most half the dimension of the whole space. -/
theorem two_mul_finrank_le_finrank_of_ne_top (hB : B.Nondegenerate)
    (hρB : ∀ g u v, B (ρ g u) (ρ g v) = χ g • B u v) {M : Subrepresentation ρ} (hM : M ≠ ⊤)
    (hmin : ∀ N : Subrepresentation ρ, N ≠ ⊥ → finrank k M.toSubmodule ≤ finrank k N.toSubmodule) :
    2 * finrank k M.toSubmodule ≤ finrank k V := by
  by_cases hfin : FiniteDimensional k V
  swap
  · -- In infinite dimension `finrank k V = 0`, and comparing `M` with `⊤` forces `M` to have
    -- `finrank` zero as well.
    have hV : Nontrivial V := not_subsingleton_iff_nontrivial.1 fun _ ↦ hfin inferInstance
    have := hmin ⊤ top_ne_bot
    rw [toSubmodule_top, finrank_top, finrank_of_not_finite hfin] at this
    omega
  have hlt : finrank k M.toSubmodule < finrank k V := by
    refine Submodule.finrank_lt fun h ↦ hM (toSubmodule_injective ?_)
    rw [h, toSubmodule_top]
  have hperp := finrank_leftOrthogonal hB hρB M
  have hne : M.leftOrthogonal B hρB ≠ ⊥ := by
    intro h
    rw [h, toSubmodule_bot, finrank_bot] at hperp
    omega
  have := hmin _ hne
  omega

/-- **Minimal subrepresentations under a form preserved up to scalars**, for a representation that
is not irreducible. Let `B` be a nondegenerate bilinear form on a representation `ρ`, preserved
by `ρ` up to the scalars `χ g`. If `ρ` is not irreducible, then a subrepresentation whose
dimension is at most that of every nonzero subrepresentation has at most half the dimension of
the whole space. -/
theorem two_mul_finrank_le_finrank_of_not_isIrreducible (hB : B.Nondegenerate)
    (hρB : ∀ g u v, B (ρ g u) (ρ g v) = χ g • B u v) (hρ : ¬ ρ.IsIrreducible)
    {M : Subrepresentation ρ}
    (hmin : ∀ N : Subrepresentation ρ, N ≠ ⊥ → finrank k M.toSubmodule ≤ finrank k N.toSubmodule) :
    2 * finrank k M.toSubmodule ≤ finrank k V := by
  by_cases hM : M = ⊤
  · subst hM
    by_cases hfin : FiniteDimensional k V
    swap
    · simp [finrank_of_not_finite hfin]
    by_cases hbot : (⊥ : Subrepresentation ρ) = ⊤
    · rw [← hbot]
      simp
    -- Otherwise every nonzero subrepresentation has full dimension, so `ρ` would be irreducible.
    refine (hρ { exists_pair_ne := ⟨⊥, ⊤, hbot⟩, eq_bot_or_eq_top := fun N ↦ ?_ }).elim
    refine or_iff_not_imp_left.2 fun hN ↦ toSubmodule_injective ?_
    have := hmin N hN
    rw [toSubmodule_top, finrank_top] at this
    rw [toSubmodule_top]
    exact Submodule.eq_top_of_finrank_eq ((Submodule.finrank_le _).antisymm this)
  · exact two_mul_finrank_le_finrank_of_ne_top hB hρB hM hmin

end Field

end Subrepresentation
