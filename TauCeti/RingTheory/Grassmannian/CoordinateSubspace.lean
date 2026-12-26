/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import TauCeti.RingTheory.Grassmannian.Basic
import TauCeti.LinearAlgebra.TensorProduct.Kernel

/-!
# Coordinate subspaces as points of the Grassmannian

Let `R` be a commutative ring, `ι` a finite type and `S` a set of coordinates of `Rᶥ`. The vectors
supported on `S` form a submodule `F_S` of `Rᶥ`, the kernel of the restriction to the complement of
`S`. The quotient is free of rank `#Sᶜ`, so `F_S` is an `R`-point of the Grassmannian of quotients
of rank `#Sᶜ` of `Rᶥ`.

## Main declarations

* `Module.Grassmannian.coordinateSubspacePoint R S`: the submodule `F_S`, as a point of the
  Grassmannian.
* `Module.Grassmannian.mem_coordinateSubspacePoint_iff` and
  `Module.Grassmannian.mem_baseChange_coordinateSubspacePoint_iff`: a vector lies in `F_S`, or in
  its base change to an `R`-algebra, exactly when it is supported on `S`.
-/

public section

open TensorProduct

namespace Module.Grassmannian

variable (R : Type*) [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι)
  {A : Type*} [CommRing A] [Algebra R A]

private theorem rankAtStalk_fun_compl (p : PrimeSpectrum R) :
    rankAtStalk (R := R) ({i // i ∉ S} → R) p = Sᶜ.card := by
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨p⟩
  rw [rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Module.finrank_fintype_fun_eq_card,
    Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_compl, Nat.cast_id]

/-- The coordinate subspace `F_S ⊆ Rᶥ` of the vectors supported on `S`, as a point of the
Grassmannian of quotients of rank `#Sᶜ` of `Rᶥ`: the kernel of the restriction to `Sᶜ`. -/
noncomputable def coordinateSubspacePoint : G(Sᶜ.card, ι → R; R) :=
  ofSurjective (LinearMap.funLeft R R (Subtype.val : {i // i ∉ S} → ι))
    (LinearMap.funLeft_surjective_of_injective R R _ Subtype.val_injective)
    (rankAtStalk_fun_compl R S)

variable {R S} in
/-- A vector lies in `F_S` exactly when it is supported on `S`. -/
@[simp]
theorem mem_coordinateSubspacePoint_iff (v : ι → R) :
    v ∈ (coordinateSubspacePoint R S).toSubmodule ↔ ∀ i ∉ S, v i = 0 := by
  simp [coordinateSubspacePoint, funext_iff]

variable {R S} in
/-- A vector of `A ⊗[R] Rᶥ ≅ Aᶥ` lies in the base change of `F_S` exactly when it is supported on
`S`. -/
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

end Module.Grassmannian
