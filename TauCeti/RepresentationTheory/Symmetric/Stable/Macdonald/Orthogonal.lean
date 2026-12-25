/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Stable.WeightedHallInner
public import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.Eigenfunction
import TauCeti.RepresentationTheory.Symmetric.Stable.Macdonald.SelfAdjoint

/-!
# Orthogonality of the Macdonald symmetric functions

Let `F` be a field of characteristic zero and let `q t : F` not be roots of unity. The Macdonald
symmetric functions `P_λ(q, t)` (`TauCeti.Macdonald.stableP`) of degree `n` are orthogonal for the
`(q, t)`-scalar product `⟨p_λ, p_μ⟩_(q,t) = δ_(λμ) z_λ ∏ᵢ (1 - q^λᵢ)/(1 - t^λᵢ)`, provided that the
eigenvalues of the operator `D_n^1` at the partitions of `n` are pairwise distinct. Since the `P_λ`
are a basis and the scalar product is nondegenerate, `⟨P_λ, P_λ⟩_(q,t)` is then nonzero, so the
`P_λ` have a dual basis of the form `Q_λ = ⟨P_λ, P_λ⟩_(q,t)⁻¹ P_λ`.

All these conditions hold when `q` and `t` are algebraically independent over `ℚ`: for the
eigenvalues this is `TauCeti.Macdonald.eigenvalue_one_injective`, and a transcendental element is
not a root of unity by `Transcendental.isGenericQuantumParameter`.

## Main results

* `TauCeti.Macdonald.macdonaldHallInner_of_stableP_of_stableP_of_ne`: `⟨P_λ, P_μ⟩_(q,t) = 0` for
  distinct partitions `λ` and `μ` of `n`.
* `TauCeti.Macdonald.macdonaldHallInner_of_stableP_self_ne_zero`: `⟨P_λ, P_λ⟩_(q,t) ≠ 0`.

Macdonald symmetric functions of different degrees are orthogonal by
`TauCeti.SymmetricFunction.macdonaldHallInner_of_of_of_ne`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter VI,
  Section 4, (4.7) and its proof.
-/

public section

namespace TauCeti.Macdonald

open SymmetricFunction

variable {F : Type*} [Field F] [CharZero F] {n : ℕ} {q t : F}

/-- **The Macdonald symmetric functions are orthogonal**: `⟨P_λ, P_μ⟩_(q,t) = 0` for distinct
partitions `λ` and `μ` of `n`, when neither `q` nor `t` is a root of unity and the eigenvalues of
`D_n^1` are pairwise distinct. -/
theorem macdonaldHallInner_of_stableP_of_stableP_of_ne (hq : ∀ k, 0 < k → q ^ k ≠ 1)
    (ht : ∀ k, 0 < k → t ^ k ≠ 1)
    (hinj : Function.Injective (eigenvalue q t n 1 : n.Partition → F))
    {lam μ : n.Partition} (h : lam ≠ μ) :
    macdonaldHallInner F q t (DirectSum.of _ n (stableP q t lam))
      (DirectSum.of _ n (stableP q t μ)) = 0 :=
  macdonaldHallInner_eq_zero_of_difference_eq_mul le_rfl hq ht (hinj.ne h)
    (difference_one_stableSymmetricProj_self_stableP
      fun ν ↦ isUnit_eigenvalue_one_sub_of_injOn hinj.injOn ν.card_parts_le)
    (difference_one_stableSymmetricProj_self_stableP
      fun ν ↦ isUnit_eigenvalue_one_sub_of_injOn hinj.injOn ν.card_parts_le)

/-- **The Macdonald symmetric functions are not isotropic**: `⟨P_λ, P_λ⟩_(q,t) ≠ 0`, when neither
`q` nor `t` is a root of unity and the eigenvalues of `D_n^1` are pairwise distinct. -/
theorem macdonaldHallInner_of_stableP_self_ne_zero (hq : ∀ k, 0 < k → q ^ k ≠ 1)
    (ht : ∀ k, 0 < k → t ^ k ≠ 1)
    (hinj : Function.Injective (eigenvalue q t n 1 : n.Partition → F)) (lam : n.Partition) :
    macdonaldHallInner F q t (DirectSum.of _ n (stableP q t lam))
      (DirectSum.of _ n (stableP q t lam)) ≠ 0 := by
  have hsep (μ ν : n.Partition) (hν : μ.StrictlyDominates ν) :=
    isUnit_eigenvalue_one_sub_of_injOn hinj.injOn ν.card_parts_le hν
  -- The `P_μ` are an orthogonal basis for the scalar product in degree `n`, which is nondegenerate.
  have h := LinearMap.IsOrthoᵢ.not_isOrtho_basis_self_of_separatingLeft (v := stablePBasis hsep)
    (LinearMap.isOrthoᵢ_def.2 fun μ ν hμν ↦ by
      simpa [DirectSum.lof_eq_of] using
        macdonaldHallInner_of_stableP_of_stableP_of_ne hq ht hinj hμν)
    (nondegenerate_macdonaldHallInner_compl₁₂_lof hq ht n).1 lam
  simpa [DirectSum.lof_eq_of] using h

end TauCeti.Macdonald
