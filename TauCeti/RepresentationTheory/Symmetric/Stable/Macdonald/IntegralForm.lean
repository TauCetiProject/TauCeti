/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.HookLength.Macdonald
public import TauCeti.RepresentationTheory.Symmetric.Stable.Macdonald.Basis
import Mathlib.LinearAlgebra.Basis.SMul

/-!
# The integral-form normalization of Macdonald symmetric functions

Multiply the stable monic Macdonald function by the leg-shifted hook product, as in
I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, second edition, VI §8.
The resulting functions form a basis whenever the monic basis exists by separation
and all the hook products are units. Over a field, algebraic independence suffices.

The name integral form specifies the normalization. The descent criterion below reduces
polynomiality over the integers to the strictly lower monomial coordinates. For columns
we give the polynomial lift explicitly. General integrality remains open here.

The specialization theorem `stableSymmetricMap_eq_stableMacdonaldJ_of_injective`
uses a common coefficient ring in which t is a unit. The eigenvalue gaps need only
be units in the generic and specialized fibers. The proof uses the characterization
`eq_stableMacdonaldJ` without dividing by the hook product.
-/

public section

open Finset YoungDiagram MvPolynomial
open scoped Matrix

namespace TauCeti.Macdonald

variable {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]

/-- The stable Macdonald function in J normalization. At singular parameters this uses
the same choice of monic eigenvector (or zero) as the underlying P function. -/
noncomputable def stableMacdonaldJ (q : R) (t : Rˣ) (lam : n.Partition) :
    stableSymmetricSubmodule R n :=
  (ofPartition lam).macdonaldHook q (t : R) • stableMacdonaldP q t lam

theorem stableMacdonaldJ_def (q : R) (t : Rˣ) (lam : n.Partition) :
    stableMacdonaldJ q t lam =
      (ofPartition lam).macdonaldHook q (t : R) • stableMacdonaldP q t lam :=
  (rfl)

/-- Every monomial coordinate acquires the same hook factor. -/
theorem stableMsymmBasis_repr_stableMacdonaldJ (q : R) (t : Rˣ) (lam μ : n.Partition) :
    (stableMsymmBasis R n).repr (stableMacdonaldJ q t lam) μ =
      (ofPartition lam).macdonaldHook q (t : R) *
        (stableMsymmBasis R n).repr (stableMacdonaldP q t lam) μ := by
  simp [stableMacdonaldJ_def]

/-- The monomial coordinates of J vanish outside the dominance order, even without
eigenvalue separation. -/
theorem stableMsymmBasis_repr_stableMacdonaldJ_eq_zero (q : R) (t : Rˣ) {lam μ : n.Partition}
    (h : ¬ lam.Dominates μ) :
    (stableMsymmBasis R n).repr (stableMacdonaldJ q t lam) μ = 0 := by
  rw [stableMsymmBasis_repr_stableMacdonaldJ,
    stableMsymmBasis_repr_stableMacdonaldP_eq_zero q t h, mul_zero]

/-- The column color is an elementary symmetric function times a polynomial in t alone. -/
@[simp]
theorem stableMacdonaldJ_ones (q : R) (t : Rˣ) (n : ℕ) :
    stableMacdonaldJ q t (Nat.Partition.ones n) =
      (∏ i ∈ range n, (1 - (t : R) ^ (i + 1))) • stableEsymm R n := by
  rw [stableMacdonaldJ_def, stableMacdonaldP_ones,
    macdonaldHook_of_rowLen_le_one q _ (rowLen_ofPartition_ones_le_one n 0), card_ofPartition]

section Separation

variable {q : R} {t : Rˣ} {lam : n.Partition}
  (hsep : ∀ ν, lam.StrictlyDominates ν →
    IsUnit (eigenvalue q (t : R) n 1 lam - eigenvalue q (t : R) n 1 ν))
include hsep

/-- If the eigenvalue gaps to all strictly dominated partitions are units, the diagonal
coefficient of J in the monomial basis is the hook product. -/
theorem stableMsymmBasis_repr_stableMacdonaldJ_self :
    (stableMsymmBasis R n).repr (stableMacdonaldJ q t lam) lam =
      (ofPartition lam).macdonaldHook q (t : R) := by
  rw [stableMsymmBasis_repr_stableMacdonaldJ,
    stableMsymmBasis_repr_stableMacdonaldP_self hsep, mul_one]

/-- In finite rank there are two sources of vanishing under separation. The length
can exceed the rank, or the specialization can kill the normalizing factor. -/
theorem stableSymmetricProj_stableMacdonaldJ_eq_zero_iff (N : ℕ) :
    stableSymmetricProj R n N (stableMacdonaldJ q t lam) = 0 ↔
      (ofPartition lam).macdonaldHook q (t : R) = 0 ∨ N < lam.parts.card := by
  rw [stableMacdonaldJ_def, map_smul, smul_eq_zero,
    stableSymmetricProj_stableMacdonaldP_eq_zero_iff hsep]

/-- Specialization from a domain where the eigenvalue gaps are units commutes with J.
The hook factor need not stay nonzero. -/
theorem stableSymmetricMap_stableMacdonaldJ {S : Type*} [CommRing S] [IsDomain S] (φ : R →+* S) :
    stableSymmetricMap φ n (stableMacdonaldJ q t lam) =
      stableMacdonaldJ (φ q) (Units.map φ t) lam := by
  simp only [stableMacdonaldJ_def, map_smulₛₗ, map_macdonaldHook,
    stableSymmetricMap_stableMacdonaldP hsep, Units.coe_map, MonoidHom.coe_ofClass]

end Separation

section Basis

variable {q : R} {t : Rˣ}
  (hsep : ∀ lam ν : n.Partition, lam.StrictlyDominates ν →
    IsUnit (eigenvalue q (t : R) n 1 lam - eigenvalue q (t : R) n 1 ν))
  (hu : ∀ lam : n.Partition, IsUnit ((ofPartition lam).macdonaldHook q (t : R)))

/-- The basis of J colors obtained by rescaling the stable Macdonald P basis. -/
noncomputable def stableMacdonaldJBasis :
    Module.Basis n.Partition R (stableSymmetricSubmodule R n) :=
  (stableMacdonaldPBasis hsep).unitsSMul fun lam ↦ (hu lam).unit

@[simp]
theorem stableMacdonaldJBasis_apply (lam : n.Partition) :
    stableMacdonaldJBasis hsep hu lam = stableMacdonaldJ q t lam := by
  rw [stableMacdonaldJBasis, Module.Basis.unitsSMul_apply, stableMacdonaldPBasis_apply,
    Units.smul_def, IsUnit.unit_spec, stableMacdonaldJ_def]

end Basis

/-- At independent parameters over a field every homogeneous symmetric function
expands uniquely in the J colors. -/
theorem exists_basis_stableMacdonaldJ {A K : Type*} [CommRing A] [Field K]
    [Algebra A K] {q : K} {t : Kˣ} (hqt : AlgebraicIndependent A ![q, (t : K)]) (n : ℕ) :
    ∃ B : Module.Basis n.Partition K (stableSymmetricSubmodule K n),
      ∀ lam, B lam = stableMacdonaldJ q t lam := by
  have := (algebraMap A K).domain_nontrivial
  have hs := isUnit_eigenvalue_one_sub_of_strictlyDominates
    (eigenvalue_one_injective (n := n) hqt)
  have hu (lam : n.Partition) :=
    isUnit_iff_ne_zero.mpr ((ofPartition lam).macdonaldHook_ne_zero hqt)
  exact ⟨stableMacdonaldJBasis hs hu, stableMacdonaldJBasis_apply hs hu⟩

section Descent

variable {q : R} {t : Rˣ} {lam : n.Partition}

/-- Polynomial descent only needs the strictly lower coefficients. Given a coefficient
map it suffices that its image contain the hook product, as it does when it contains
both parameters.
For integral polynomiality take the evaluation map from the bivariate ring over ℤ. -/
theorem stableMacdonaldJ_mem_range_iff {S : Type*} [CommRing S] (φ : S →+* R)
    (hh : (ofPartition lam).macdonaldHook q (t : R) ∈ φ.range) :
    stableMacdonaldJ q t lam ∈ Set.range (stableSymmetricMap φ n) ↔
      ∀ μ, lam.StrictlyDominates μ →
        (stableMsymmBasis R n).repr (stableMacdonaldJ q t lam) μ ∈ φ.range := by
  constructor
  · rintro ⟨f, hf⟩ μ _
    rw [← hf, stableMsymmBasis_repr_stableSymmetricMap]
    exact RingHom.mem_range_self φ _
  intro h
  have hall (μ : n.Partition) :
      (stableMsymmBasis R n).repr (stableMacdonaldJ q t lam) μ ∈ φ.range := by
    by_cases hd : lam.Dominates μ
    · by_cases he : lam = μ
      · subst μ
        rw [stableMsymmBasis_repr_stableMacdonaldJ]
        rcases stableMacdonaldP_eq_zero_or_repr_self_eq_one q t lam with hz | ho
        · simp [hz]
        rw [ho, mul_one]
        exact hh
      exact h μ (Nat.Partition.strictlyDominates_iff.mpr ⟨hd, he⟩)
    rw [stableMsymmBasis_repr_stableMacdonaldJ_eq_zero q t hd]
    exact zero_mem _
  choose c hc using hall
  refine ⟨∑ μ, c μ • stableMsymm S μ, ?_⟩
  conv_rhs => rw [← (stableMsymmBasis R n).sum_repr (stableMacdonaldJ q t lam)]
  simp [map_smulₛₗ, hc, stableSymmetricMap_stableMsymm]

/-- A polynomial model for every column color, evaluated without inverting any
polynomial in the coefficient ring. -/
theorem stableSymmetricMap_eq_stableMacdonaldJ_ones (q : R) (t : Rˣ) (n : ℕ) :
    stableSymmetricMap (aeval (R := ℤ) ![q, (t : R)]).toRingHom n
      ((∏ i ∈ range n, (1 - (X 1 : MvPolynomial (Fin 2) ℤ) ^ (i + 1))) •
        stableEsymm (MvPolynomial (Fin 2) ℤ) n) =
      stableMacdonaldJ q t (Nat.Partition.ones n) := by
  rw [map_smulₛₗ, stableSymmetricMap_stableEsymm]
  simp

/-- The eigenvector equation survives multiplication by the hook product. -/
theorem stableDifference_stableMacdonaldJ (q : R) (t : Rˣ) (lam : n.Partition) :
    stableDifference q t n (stableMacdonaldJ q t lam) =
      (∑ i ∈ range n, (q ^ (ofPartition lam).rowLen i - 1) * (↑t⁻¹ : R) ^ (i + 1)) •
        stableMacdonaldJ q t lam := by
  rw [stableMacdonaldJ_def, map_smul, stableDifference_stableMacdonaldP, smul_comm]

/-- Characterization by triangularity, diagonal coefficient and the prescribed eigenvalue.
If the eigenvalue gaps to all strictly dominated partitions are units, these conditions
determine J uniquely even when the diagonal hook product vanishes. -/
theorem eq_stableMacdonaldJ
    (hsep : ∀ ν, lam.StrictlyDominates ν →
      IsUnit (eigenvalue q (t : R) n 1 lam - eigenvalue q (t : R) n 1 ν))
    {f : stableSymmetricSubmodule R n}
    (hf : (stableMsymmBasis R n).repr f lam = (ofPartition lam).macdonaldHook q (t : R))
    (hdom : ∀ μ, ¬ lam.Dominates μ → (stableMsymmBasis R n).repr f μ = 0)
    (hE : stableDifference q t n f =
      (∑ i ∈ range n, (q ^ (ofPartition lam).rowLen i - 1) * (↑t⁻¹ : R) ^ (i + 1)) • f) :
    f = stableMacdonaldJ q t lam := by
  -- Correct the diagonal to one without dividing by the hook.
  let a := (ofPartition lam).macdonaldHook q (t : R)
  suffices f + (1 - a) • stableMacdonaldP q t lam = stableMacdonaldP q t lam by
    apply add_right_cancel (b := (1 - a) • stableMacdonaldP q t lam)
    rw [this, stableMacdonaldJ_def, ← add_smul, add_sub_cancel, one_smul]
  refine eq_stableMacdonaldP (c := ∑ i ∈ range n, (q ^ (ofPartition lam).rowLen i - 1) *
    (↑t⁻¹ : R) ^ (i + 1)) (fun ν hν ↦ sub_ne_zero.1 (hsep ν hν).ne_zero) ?_
    (fun μ ↦ not_imp_comm.mp ?_) ?_
  · simp [hf, stableMsymmBasis_repr_stableMacdonaldP_self hsep, a]
  · intro hm
    simp [hdom μ hm, stableMsymmBasis_repr_stableMacdonaldP_eq_zero q t hm]
  · rw [map_add, map_smul, hE, stableDifference_stableMacdonaldP, smul_add]
    exact congrArg (_ + ·) (smul_comm _ _ _)

omit [IsDomain R] in
/-- **Specialization through a common coefficient model.** If the coefficients of a
color in a generic domain lift to R, the same model computes the color after any
specialization with separating eigenvalues. Only the two fibers need separation.
In particular the coefficient model need not invert the eigenvalue gaps. -/
theorem stableSymmetricMap_eq_stableMacdonaldJ_of_injective
    {K S : Type*} [CommRing K] [IsDomain K] [CommRing S] [IsDomain S]
    (ι : R →+* K) (hi : Function.Injective ι) (φ : R →+* S)
    (hK : ∀ ν, lam.StrictlyDominates ν →
      IsUnit (eigenvalue (ι q) (ι ↑t) n 1 lam - eigenvalue (ι q) (ι ↑t) n 1 ν))
    (hS : ∀ ν, lam.StrictlyDominates ν →
      IsUnit (eigenvalue (φ q) (φ ↑t) n 1 lam - eigenvalue (φ q) (φ ↑t) n 1 ν))
    {f : stableSymmetricSubmodule R n}
    (hf : stableSymmetricMap ι n f = stableMacdonaldJ (ι q) (Units.map ι t) lam) :
    stableSymmetricMap φ n f = stableMacdonaldJ (φ q) (Units.map φ t) lam := by
  have := hi.isDomain ι
  refine eq_stableMacdonaldJ hS ?_ ?_ ?_
  · have hd : (stableMsymmBasis R n).repr f lam = (ofPartition lam).macdonaldHook q ↑t := by
      apply hi
      rw [← stableMsymmBasis_repr_stableSymmetricMap, hf, map_macdonaldHook]
      exact stableMsymmBasis_repr_stableMacdonaldJ_self hK
    simp [hd]
  · intro μ hm
    have hz : (stableMsymmBasis R n).repr f μ = 0 := by
      apply hi
      rw [← stableMsymmBasis_repr_stableSymmetricMap, hf,
        stableMsymmBasis_repr_stableMacdonaldJ_eq_zero _ _ hm, map_zero]
    simp [hz]
  · have he : stableDifference q t n f =
        (∑ i ∈ range n, (q ^ (ofPartition lam).rowLen i - 1) * (↑t⁻¹ : R) ^ (i + 1)) • f := by
      apply stableSymmetricMap_injective ι hi
      rw [stableSymmetricMap_stableDifference, map_smulₛₗ, hf, stableDifference_stableMacdonaldJ]
      simp
    rw [← stableSymmetricMap_stableDifference, he, map_smulₛₗ]
    simp

end Descent

end TauCeti.Macdonald
