/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Element.ActsBy
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Molien
public import TauCeti.RepresentationTheory.Weyl.Reflections
import TauCeti.LinearAlgebra.Charpoly.Dual
import TauCeti.LinearAlgebra.RootSystem.Inversions.Length
import TauCeti.RepresentationTheory.SymmetricAlgebra.Degrees
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse

/-!
# Molien's formula for a Weyl group, and degrees from the Cartan matrix

Let `b` be a base of a finite crystallographic root system `P` over a field `K` of characteristic
zero, with Weyl group `W` acting on the weight space `M`. Every `w ∈ W` acts on the simple roots by
an integer matrix `B w` (`RootPairing.Base.weylGroupToMatrix`), its matrix on `M` in the basis of
simple roots. Molien's formula therefore expresses the Hilbert series of the invariant polynomial
functions `Sym(M*)^W` through these integer matrices alone: with the dimensions read in `ℚ`,
`∑ₙ dim (Sym(M*)^W)ₙ tⁿ = |W|⁻¹ ∑_w det(1 - t B w)⁻¹`.

The matrices `B w` are the products of the simple-reflection matrices of the Cartan matrix of `b`
(`RootPairing.Base.exists_weylGroupToMatrix_eq_reindex`). So two root systems over possibly
different fields of characteristic zero, whose bases have the same Cartan matrix up to relabelling,
have invariant algebras of the same dimension in every degree, and hence the same degrees of
basic invariants. Results about the degrees proved over a convenient field such as `ℂ` thereby hold
over every field of characteristic zero.

## Main results

* `RootPairing.mk_finrank_symmetricAlgebraInvariants_inf_homogeneousSubmodule_eq_sum`: Molien's
  formula for the Weyl group in simple-root coordinates, over `ℚ`.
* `RootPairing.finrank_symmetricAlgebraInvariants_inf_homogeneousSubmodule_eq_of_cartanMatrix_eq`:
  root systems whose bases have the same Cartan matrix have invariant algebras of the same
  dimension in every degree.
* `RootPairing.map_univ_eq_of_cartanMatrix_eq`: root systems whose bases have the same Cartan
  matrix have the same multiset of degrees of basic invariants.

## References

* T. Molien, *Über die Invarianten der linearen Substitutionsgruppen*, Sitzungsber. Königl. Preuss.
  Akad. Wiss. (1897), 1152–1156.
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge University Press (1990), §3.9.
-/

public section

open Matrix Polynomial Representation TauCeti TauCeti.SymmetricAlgebra

namespace RootPairing

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] (P : RootPairing ι K M N) [P.IsRootSystem]

/-- **Molien's formula for a Weyl group in simple-root coordinates.** For a base `b` of a root
system with finite Weyl group over a field of characteristic zero, the Hilbert series
`∑ₙ dim (Sym(M*)^W)ₙ tⁿ` of the invariant polynomial functions, with the dimensions read in `ℚ`,
is the average over the Weyl group of `det(1 - t B w)⁻¹`, where `B w` is the integer matrix by
which `w` acts on the simple roots. -/
theorem mk_finrank_symmetricAlgebraInvariants_inf_homogeneousSubmodule_eq_sum [DecidableEq ι]
    [Fintype P.weylGroup] (b : P.Base) :
    PowerSeries.mk (fun n ↦ (Module.finrank K
        ↥(Subalgebra.toSubmodule P.weylGroupRootRep.dual.symmetricAlgebraInvariants ⊓
          homogeneousSubmodule K (Module.Dual K M) n) : ℚ)) =
      (Fintype.card P.weylGroup : ℚ)⁻¹ • ∑ w : P.weylGroup,
        (((b.weylGroupToMatrix ℤ w).charpoly.map (Int.castRingHom ℚ)).reverse :
          PowerSeries ℚ)⁻¹ := by
  have := Module.Finite.of_basis b.toWeightBasis
  have hcard : (Fintype.card P.weylGroup : K) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let := invertibleOfNonzero hcard
  refine PowerSeries.map_injective (algebraMap ℚ K) (algebraMap ℚ K).injective ?_
  have hmolien :=
    mk_finrank_symmetricAlgebraInvariants_inf_homogeneousSubmodule_eq_sum_inv_reverse_charpoly
      P.weylGroupRootRep.dual
  -- The contragredient of `w` has the characteristic polynomial of `w⁻¹`, whose matrix in the
  -- basis of simple roots is `B w⁻¹`.
  have hchar (w : P.weylGroup) : (P.weylGroupRootRep.dual w).charpoly =
      (b.weylGroupToMatrix ℤ w⁻¹).charpoly.map (Int.castRingHom K) := by
    rw [Representation.dual_apply, ← LinearMap.dualMap_def, LinearMap.charpoly_dualMap,
      (b.actsBy_weylGroupToMatrix _).charpoly_weylGroupRootRep]
  simp_rw [hchar] at hmolien
  ext n
  rw [← Equiv.sum_comp (Equiv.inv P.weylGroup)]
  have hcoeff := congrArg (PowerSeries.coeff n) hmolien
  simp only [PowerSeries.coeff_mk, PowerSeries.coeff_smul, map_sum, smul_eq_mul,
    invOf_eq_inv] at hcoeff
  -- Ring homomorphisms out of `ℤ` are unique, so casting an integer matrix to `ℚ` and then to `K`
  -- is casting it to `K`.
  have hcast (A : Matrix b.support b.support ℤ) :
      (A.map (Int.castRingHom ℚ)).map (algebraMap ℚ K) = A.map (Int.castRingHom K) := by
    ext; simp
  have hterm (A : Matrix b.support b.support ℤ) :
      PowerSeries.map (algebraMap ℚ K)
          ((A.charpoly.map (Int.castRingHom ℚ)).reverse : PowerSeries ℚ)⁻¹ =
        ((A.charpoly.map (Int.castRingHom K)).reverse : PowerSeries K)⁻¹ := by
    rw [← charpoly_map, Matrix.map_inv_reverse_charpoly, hcast, charpoly_map]
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk, map_natCast, hcoeff,
    PowerSeries.coeff_smul, smul_eq_mul, map_mul, map_inv₀, map_sum, Equiv.inv_apply]
  congr 1
  exact Finset.sum_congr rfl fun w _ ↦ by rw [← PowerSeries.coeff_map, hterm]

variable [Finite ι] [P.IsCrystallographic] [P.IsReduced] {ι₂ K₂ M₂ N₂ : Type*} [Field K₂]
  [CharZero K₂] [AddCommGroup M₂] [Module K₂ M₂] [AddCommGroup N₂] [Module K₂ N₂]
  {P₂ : RootPairing ι₂ K₂ M₂ N₂} [Finite ι₂] [P₂.IsCrystallographic] [P₂.IsReduced]
  [P₂.IsRootSystem]

/-- **Root systems with the same Cartan matrix have invariant algebras of the same dimensions.**
Let `b` and `b₂` be bases of finite reduced crystallographic root systems `P` and `P₂`, over
possibly different fields of characteristic zero, and let `e` identify their simple roots
compatibly with the Cartan matrices. Then in every degree `n`, the invariant polynomial functions
of degree `n` on the two weight spaces have the same dimension. -/
theorem finrank_symmetricAlgebraInvariants_inf_homogeneousSubmodule_eq_of_cartanMatrix_eq
    (b : P.Base) (b₂ : P₂.Base) (e : b.support ≃ b₂.support)
    (he : ∀ i j, b₂.cartanMatrix (e i) (e j) = b.cartanMatrix i j) (n : ℕ) :
    Module.finrank K ↥(Subalgebra.toSubmodule P.weylGroupRootRep.dual.symmetricAlgebraInvariants ⊓
        homogeneousSubmodule K (Module.Dual K M) n) =
      Module.finrank K₂
        ↥(Subalgebra.toSubmodule P₂.weylGroupRootRep.dual.symmetricAlgebraInvariants ⊓
          homogeneousSubmodule K₂ (Module.Dual K₂ M₂) n) := by
  classical
  have := P.finite_weylGroup_of_isCrystallographic
  have := P₂.finite_weylGroup_of_isCrystallographic
  let := Fintype.ofFinite P.weylGroup
  let := Fintype.ofFinite P₂.weylGroup
  -- After relabelling along `e`, the two Weyl groups act by the same set of integer matrices.
  let B (w : P.weylGroup) := reindexAlgEquiv ℤ ℤ e (b.weylGroupToMatrix ℤ w)
  have hB : Function.Injective B :=
    (reindexAlgEquiv ℤ ℤ e).injective.comp (b.weylGroupToMatrix_injective)
  have himage : Finset.univ.image B = Finset.univ.image (b₂.weylGroupToMatrix ℤ) := by
    refine le_antisymm (fun A hA ↦ ?_) fun A hA ↦ ?_
    · obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hA
      obtain ⟨w₂, hw₂⟩ := b.exists_weylGroupToMatrix_eq_reindex b₂ e he w
      exact Finset.mem_image.2 ⟨w₂, Finset.mem_univ _, hw₂⟩
    · obtain ⟨w₂, -, rfl⟩ := Finset.mem_image.1 hA
      obtain ⟨w, hw⟩ := b₂.exists_weylGroupToMatrix_eq_reindex b e.symm
        (fun i j ↦ by simpa using (he (e.symm i) (e.symm j)).symm) w₂
      refine Finset.mem_image.2 ⟨w, Finset.mem_univ _, ?_⟩
      simp only [B, hw, coe_reindexAlgEquiv, reindex_apply, submatrix_submatrix,
        Equiv.symm_symm, Equiv.self_comp_symm, submatrix_id_id]
  have hcard : Fintype.card P.weylGroup = Fintype.card P₂.weylGroup := by
    rw [← Finset.card_univ, ← Finset.card_image_of_injective _ hB, himage,
      Finset.card_image_of_injective _ b₂.weylGroupToMatrix_injective, Finset.card_univ]
  have hsum : ∑ w, ((((b.weylGroupToMatrix ℤ w).charpoly.map (Int.castRingHom ℚ)).reverse :
      PowerSeries ℚ)⁻¹) = ∑ w₂, ((((b₂.weylGroupToMatrix ℤ w₂).charpoly.map
        (Int.castRingHom ℚ)).reverse : PowerSeries ℚ)⁻¹) := by
    let F (A : Matrix b₂.support b₂.support ℤ) : PowerSeries ℚ :=
      ((A.charpoly.map (Int.castRingHom ℚ)).reverse : PowerSeries ℚ)⁻¹
    calc _ = ∑ w, F (B w) := by simp only [F, B, coe_reindexAlgEquiv, charpoly_reindex]
      _ = ∑ A ∈ Finset.univ.image B, F A := (Finset.sum_image fun _ _ _ _ h ↦ hB h).symm
      _ = ∑ A ∈ Finset.univ.image (b₂.weylGroupToMatrix ℤ), F A := by rw [himage]
      _ = _ := Finset.sum_image fun _ _ _ _ h ↦ b₂.weylGroupToMatrix_injective h
  -- Molien's formula gives both Hilbert series by the same average over these matrices.
  have h : PowerSeries.mk (fun n ↦ (Module.finrank K
        ↥(Subalgebra.toSubmodule P.weylGroupRootRep.dual.symmetricAlgebraInvariants ⊓
          homogeneousSubmodule K (Module.Dual K M) n) : ℚ)) =
      PowerSeries.mk (fun n ↦ (Module.finrank K₂
        ↥(Subalgebra.toSubmodule P₂.weylGroupRootRep.dual.symmetricAlgebraInvariants ⊓
          homogeneousSubmodule K₂ (Module.Dual K₂ M₂) n) : ℚ)) := by
    rw [P.mk_finrank_symmetricAlgebraInvariants_inf_homogeneousSubmodule_eq_sum b, hsum, hcard,
      ← P₂.mk_finrank_symmetricAlgebraInvariants_inf_homogeneousSubmodule_eq_sum b₂]
  simpa only [PowerSeries.coeff_mk, Nat.cast_inj] using congrArg (PowerSeries.coeff n) h

/-- **Root systems with the same Cartan matrix have the same degrees.** Let `b` and `b₂` be bases
of finite reduced crystallographic root systems `P` and `P₂`, over possibly different fields of
characteristic zero, and let `e` identify their simple roots compatibly with the Cartan matrices.
Then any finite homogeneous basic invariant systems of the two Weyl groups, with degrees `d` and
`d₂`, have the same multiset of degrees. -/
theorem map_univ_eq_of_cartanMatrix_eq {κ κ₂ : Type*} [Fintype κ] [Fintype κ₂]
    (b : P.Base) (b₂ : P₂.Base) (e : b.support ≃ b₂.support)
    (he : ∀ i j, b₂.cartanMatrix (e i) (e j) = b.cartanMatrix i j)
    {f : κ → P.weylGroupRootRep.dual.symmetricAlgebraInvariants} {d : κ → ℕ}
    (hf : ∀ k, (f k : SymmetricAlgebra K (Module.Dual K M)) ∈
      homogeneousSubmodule K (Module.Dual K M) (d k))
    (hbij : Function.Bijective (MvPolynomial.aeval (R := K) f))
    {f₂ : κ₂ → P₂.weylGroupRootRep.dual.symmetricAlgebraInvariants} {d₂ : κ₂ → ℕ}
    (hf₂ : ∀ k, (f₂ k : SymmetricAlgebra K₂ (Module.Dual K₂ M₂)) ∈
      homogeneousSubmodule K₂ (Module.Dual K₂ M₂) (d₂ k))
    (hbij₂ : Function.Bijective (MvPolynomial.aeval (R := K₂) f₂)) :
    Finset.univ.val.map d = Finset.univ.val.map d₂ :=
  P.weylGroupRootRep.dual.map_univ_eq_of_finrank_eq P₂.weylGroupRootRep.dual hf hbij hf₂ hbij₂
    (P.finrank_symmetricAlgebraInvariants_inf_homogeneousSubmodule_eq_of_cartanMatrix_eq b b₂ e he)

end RootPairing
