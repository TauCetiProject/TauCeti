/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import TauCeti.RingTheory.Grassmannian.Basic
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
import TauCeti.LinearAlgebra.TensorProduct.Kernel

/-!
# Coordinate subspaces as points of the Grassmannian

Let `R` be a commutative ring, `ι` a finite type and `S` a set of coordinates of `Rᶥ`. The vectors
supported on `S` form a submodule `F_S` of `Rᶥ`, the kernel of the restriction to the complement of
`S`. The quotient is free of rank `#Sᶜ`, so `F_S` is an `R`-point of the Grassmannian of quotients
of rank `#Sᶜ` of `Rᶥ`. The points of this Grassmannian with free kernel and free quotient are the
translates of `F_S` by `GL_ι(R)`. Over a local ring these are all the points.

## Main declarations

* `Module.Grassmannian.coordinateSubspacePoint R S`: the submodule `F_S`, as a point of the
  Grassmannian.
* `Module.Grassmannian.mem_coordinateSubspacePoint_iff` and
  `Module.Grassmannian.mem_baseChange_coordinateSubspacePoint_iff`: a vector lies in `F_S`, or in
  its base change to an `R`-algebra, exactly when it is supported on `S`.
* `Module.Grassmannian.exists_GL_map_coordinateSubspacePoint_eq_of_free`: a point of the
  Grassmannian of quotients of rank `#Sᶜ` with free kernel and free quotient is `g F_S` for some
  `g ∈ GL_ι(R)`.
* `Module.Grassmannian.exists_GL_map_coordinateSubspacePoint_eq`: over a local ring, every point of
  the Grassmannian of quotients of rank `#Sᶜ` is `g F_S` for some `g ∈ GL_ι(R)`.
-/

public section

open Matrix TensorProduct

namespace Module.Grassmannian

variable (R : Type*) [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι)
  {A : Type*} [CommRing A] [Algebra R A]

/-- The coordinate subspace `F_S ⊆ Rᶥ` of the vectors supported on `S`, as a point of the
Grassmannian of quotients of rank `#Sᶜ` of `Rᶥ`: the kernel of the restriction to `Sᶜ`. -/
noncomputable def coordinateSubspacePoint : G(Sᶜ.card, ι → R; R) :=
  ofSurjective (LinearMap.funLeft R R (Subtype.val : {i // i ∉ S} → ι))
    (LinearMap.funLeft_surjective_of_injective R R _ Subtype.val_injective)
    fun p ↦ by
      have : Nontrivial R := p.nontrivial
      simp [Finset.card_compl]

variable {R S} in
/-- A vector lies in `F_S` exactly when it is supported on `S`. -/
@[simp]
theorem mem_coordinateSubspacePoint_iff (v : ι → R) :
    v ∈ (coordinateSubspacePoint R S).toSubmodule ↔ ∀ i ∉ S, v i = 0 := by
  simp [coordinateSubspacePoint, funext_iff]

variable {R S} in
/-- A vector of `A ⊗[R] Rᶥ ≅ Aᶥ` lies in the base change of `F_S` exactly when it is supported on
`S`. -/
@[simp]
theorem mem_baseChange_coordinateSubspacePoint_iff (x : A ⊗[R] (ι → R)) :
    x ∈ (coordinateSubspacePoint R S).toSubmodule.baseChange A ↔
      ∀ i ∉ S, TensorProduct.piScalarRight R A A ι x i = 0 := by
  -- restriction to `Sᶜ` commutes with the identifications of `A ⊗[R] Rᶥ` and
  -- `A ⊗[R] R^(Sᶜ)` with `Aᶥ` and `A^(Sᶜ)`
  have h (i : {i // i ∉ S}) : TensorProduct.piScalarRight R A A _
      ((LinearMap.funLeft R R (Subtype.val : {i // i ∉ S} → ι)).baseChange A x) i =
        TensorProduct.piScalarRight R A A ι x i := by
    induction x with
    | tmul a v => simp
    | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  rw [coordinateSubspacePoint, toSubmodule_ofSurjective,
    ← LinearMap.ker_baseChange_of_surjective A _
      (LinearMap.funLeft_surjective_of_injective R R _ Subtype.val_injective), LinearMap.mem_ker,
    ← (TensorProduct.piScalarRight R A A {i // i ∉ S}).map_eq_zero_iff, funext_iff, Subtype.forall]
  exact forall₂_congr fun i hi ↦ by rw [h, Pi.zero_apply]

/-- **Points of the Grassmannian with free kernel and quotient.** If a point of the Grassmannian of
quotients of rank `#Sᶜ` of `Rᶥ` has free kernel and free quotient, its kernel is `g F_S` for some
`g ∈ GL_ι(R)`. -/
theorem exists_GL_map_coordinateSubspacePoint_eq_of_free {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (S : Finset ι) (N : G(Sᶜ.card, ι → R; R)) [Module.Free R N.toSubmodule]
    [Module.Free R ((ι → R) ⧸ N.toSubmodule)] :
    ∃ g : GL ι R, (coordinateSubspacePoint R S).toSubmodule.map (g : Matrix ι ι R).mulVecLin =
      N.toSubmodule := by
  cases subsingleton_or_nontrivial R
  · exact ⟨1, Subsingleton.elim _ _⟩
  -- A basis of `Rᶥ` whose vectors with index in `S` lie in `N`.
  obtain ⟨c, hc⟩ : ∃ c : Basis ι R (ι → R), ∀ i ∈ S, c i ∈ N.toSubmodule := by
    let u := Module.Free.chooseBasis R N.toSubmodule
    let v := Module.Free.chooseBasis R ((ι → R) ⧸ N.toSubmodule)
    have hv : Fintype.card (Free.ChooseBasisIndex R ((ι → R) ⧸ N.toSubmodule)) = Sᶜ.card := by
      have h := N.rankAtStalk_eq (Classical.arbitrary (PrimeSpectrum R))
      rwa [rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id,
        finrank_eq_card_basis v] at h
    have huv := (finrank_eq_card_basis (u.sumQuot v)).symm.trans (finrank_pi R)
    rw [Fintype.card_sum, hv] at huv
    have hS := S.card_add_card_compl
    let a : Free.ChooseBasisIndex R N.toSubmodule ≃ {i // i ∈ S} :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe]; omega)
    let b : Free.ChooseBasisIndex R ((ι → R) ⧸ N.toSubmodule) ≃ {i // i ∉ S} :=
      Fintype.equivOfCardEq (by rw [hv, Fintype.card_subtype_compl, Fintype.card_coe,
        Finset.card_compl])
    refine ⟨(u.sumQuot v).reindex ((a.sumCongr b).trans (Equiv.sumCompl (· ∈ S))), fun i hi ↦ ?_⟩
    have h : ((a.sumCongr b).trans (Equiv.sumCompl (· ∈ S))).symm i = .inl (a.symm ⟨i, hi⟩) := by
      simp [Equiv.sumCompl_symm_apply_of_pos hi]
    rw [Basis.reindex_apply, h, Basis.sumQuot_inl]
    exact Subtype.property _
  -- The automorphism `e` with `e eᵢ = c i` carries `F_S` into `N`, so onto `N`.
  let e : (ι → R) ≃ₗ[R] ι → R := c.equivFun.symm
  have he : e.grassmannianCongr (coordinateSubspacePoint R S) = N := by
    refine eq_of_le ?_
    rw [LinearEquiv.toSubmodule_grassmannianCongr_apply, Submodule.map_le_iff_le_comap]
    intro x hx
    rw [mem_coordinateSubspacePoint_iff] at hx
    rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, Basis.equivFun_symm_apply]
    refine sum_mem fun i _ ↦ ?_
    by_cases hi : i ∈ S
    · exact N.toSubmodule.smul_mem _ (hc i hi)
    · rw [hx i hi, zero_smul]
      exact zero_mem _
  refine ⟨(Pi.basisFun R ι).toGL e, ?_⟩
  rw [← he, LinearEquiv.toSubmodule_grassmannianCongr_apply]
  congr 1
  ext1 x
  simp

/-- **Points of the Grassmannian over a local ring.** Over a local ring `R`, every quotient of `Rᶥ`
which is finite projective of rank `#Sᶜ` has kernel `g F_S` for some `g ∈ GL_ι(R)`: the general
linear group acts transitively on the points of the Grassmannian. -/
theorem exists_GL_map_coordinateSubspacePoint_eq {R ι : Type*} [CommRing R] [IsLocalRing R]
    [Fintype ι] [DecidableEq ι] (S : Finset ι) (N : G(Sᶜ.card, ι → R; R)) :
    ∃ g : GL ι R, (coordinateSubspacePoint R S).toSubmodule.map (g : Matrix ι ι R).mulVecLin =
      N.toSubmodule :=
  have : Module.Free R N.toSubmodule := Module.free_of_flat_of_isLocalRing
  have : Module.Free R ((ι → R) ⧸ N.toSubmodule) := Module.free_of_flat_of_isLocalRing
  exists_GL_map_coordinateSubspacePoint_eq_of_free S N

end Module.Grassmannian
