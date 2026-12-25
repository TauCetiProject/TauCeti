/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SymmetricAlgebra.BasicInvariants.Basic
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Permutation
import TauCeti.Algebra.MvPolynomial.Eval
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.AlgHom
import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basic

/-!
# Basic invariants of the symmetric group

Let `σ` have `n` elements, and let its symmetric group permute the coordinates of the permutation
module `K[σ]`. The invariant polynomial functions are the symmetric polynomials in the coordinates.
Over every commutative ring `K` the elementary symmetric polynomials `e₁, …, eₙ` are a system of
basic invariants. If `n!` is invertible in `K`, for instance when `K` is a field of characteristic
zero, so are the power sums `p₁, …, pₙ`. The degrees are `1, …, n` in both cases. Over a nontrivial
ring a representation determines the degrees of its basic invariants
(`Representation.IsBasicInvariants.map_univ_eq`), and not the basic invariants themselves: for
`n ≥ 2` the two families are different.

## Main results

* `Representation.isBasicInvariants_esymm_ofMulAction_perm_dual`: the elementary symmetric
  polynomials are a system of basic invariants of degrees `1, …, n`.
* `Representation.isBasicInvariants_psum_ofMulAction_perm_dual`: so are the power sums, if `n!` is
  invertible.
* `Representation.esymm_ne_psum_ofMulAction_perm_dual`: over a nontrivial ring the two families are
  different if `n ≥ 2`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press
  (1995), Chapter I, §2.
-/

public section

open MvPolynomial MonoidAlgebra TauCeti.SymmetricAlgebra

namespace Representation

variable (K σ : Type*) [CommRing K] [Fintype σ] [DecidableEq σ] {n : ℕ}

/-- **The elementary symmetric polynomials are basic invariants of the symmetric group.** If `σ` has
`n` elements, the elementary symmetric polynomials `e₁, …, eₙ` in the coordinates of `K[σ]` are a
system of basic invariants of the group of permutations of the coordinates, of degrees `1, …, n`. -/
theorem isBasicInvariants_esymm_ofMulAction_perm_dual (hn : Fintype.card σ = n) :
    (ofMulAction K (Equiv.Perm σ) σ).dual.IsBasicInvariants
      (fun i : Fin n ↦ esymmSymmetricAlgebraInvariantsEquiv K σ hn (X i)) fun i ↦ i + 1 :=
  (esymmSymmetricAlgebraInvariantsEquiv K σ hn).isBasicInvariants
    (esymmSymmetricAlgebraInvariantsEquiv_X_mem_homogeneousSubmodule K σ hn)

/-- **The power sums are basic invariants of the symmetric group.** If `σ` has `n` elements and `n!`
is invertible in `K`, the power sums `p₁, …, pₙ` in the coordinates of `K[σ]` are a system of basic
invariants of the group of permutations of the coordinates, of degrees `1, …, n`. -/
theorem isBasicInvariants_psum_ofMulAction_perm_dual (hn : Fintype.card σ = n)
    (h : IsUnit (n.factorial : K)) :
    (ofMulAction K (Equiv.Perm σ) σ).dual.IsBasicInvariants
      (fun i : Fin n ↦ (symmetricAlgebraInvariantsPermEquiv K σ).symm
        ⟨psum σ K (i + 1), psum_isSymmetric σ K _⟩) fun i ↦ i + 1 where
  homogeneous i := by
    rw [coe_symmetricAlgebraInvariantsPermEquiv_symm_apply]
    exact SymmetricAlgebra.equivMvPolynomial_symm_mem_homogeneousSubmodule _
      (TauCeti.isHomogeneous_psum K _)
  bijective_aeval := by
    have hp : aeval (R := K) (fun i : Fin n ↦
        (⟨psum σ K (i + 1), psum_isSymmetric σ K _⟩ : symmetricSubalgebra σ K)) =
          TauCeti.psumAlgHom σ K n :=
      algHom_ext fun i ↦ Subtype.ext (by simp)
    refine (bijective_aeval_algEquiv_comp_iff (symmetricAlgebraInvariantsPermEquiv K σ).symm).2 ?_
    rw [hp]
    exact ⟨TauCeti.psumAlgHom_injective hn.ge h.isRegular,
      TauCeti.psumAlgHom_surjective hn.le (hn ▸ h)⟩

/-- Over a nontrivial ring, in `n ≥ 2` coordinates, the family `e₁, …, eₙ` of elementary symmetric
polynomials differs from the family `p₁, …, pₙ` of power sums. When `n!` is invertible, both are
systems of basic invariants of the permutations of the coordinates, so basic invariants are not
unique. -/
theorem esymm_ne_psum_ofMulAction_perm_dual [Nontrivial K] (hn : Fintype.card σ = n) (h2 : 2 ≤ n) :
    (fun i : Fin n ↦ esymmSymmetricAlgebraInvariantsEquiv K σ hn (X i)) ≠
      fun i : Fin n ↦ (symmetricAlgebraInvariantsPermEquiv K σ).symm
        ⟨psum σ K (i + 1), psum_isSymmetric σ K _⟩ := by
  intro h
  have h1 := congrArg Subtype.val (congrFun h ⟨1, h2⟩)
  rw [coe_esymmSymmetricAlgebraInvariantsEquiv_X,
    coe_symmetricAlgebraInvariantsPermEquiv_symm_apply, AlgEquiv.symm_apply_eq,
    AlgEquiv.apply_symm_apply] at h1
  -- At a coordinate vector `e₂ = ∑_{i < j} xᵢ xⱼ` vanishes, and `p₂ = ∑ᵢ xᵢ²` is `1`.
  obtain ⟨j⟩ : Nonempty σ := Fintype.card_pos_iff.1 (by omega)
  have he : eval (Pi.single j 1) (esymm σ K 2) = 0 := by
    simpa [eval_zero] using TauCeti.eval_add_smul_single_esymm_succ (0 : σ → K) j 1 1
  have hp : eval (Pi.single j 1) (psum σ K 2) = 1 := by
    simp [psum, Pi.single_apply]
  exact zero_ne_one (he.symm.trans ((congrArg (eval (Pi.single j 1)) h1).trans hp))

end Representation
