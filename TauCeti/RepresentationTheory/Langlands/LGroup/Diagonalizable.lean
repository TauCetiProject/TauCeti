/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Automorphism
public import TauCeti.GroupTheory.GroupAction.Involution
public import TauCeti.LinearAlgebra.Basis.IntegralCharacter
public import TauCeti.RepresentationTheory.Langlands.LGroup.Basic
import Mathlib.Tactic.DSimpPercent
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Topology
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Topology

/-!
# L-groups of diagonalizable groups

Let a group `Γ` act on a commutative group `G` through `β : Γ →* MulAut G`, and hence on the
diagonalizable group `D(G)`. The points of `D(G)` in `A` are the homomorphisms `G →* Aˣ`, so the
L-group of this action is `(G →* Aˣ) ⋊ Γ` for the dual action of `Γ`.

If `G` is `Multiplicative Y` for a lattice `Y` with a basis `v`, the points are families of units
indexed by the basis, and the L-group is `(S → Aˣ) ⋊ Γ` for the action on these families that
corresponds to the dual action. We describe this action in two cases. If `Γ` permutes the basis, it
permutes the units. If `Γ` acts through a sign character `ε : Γ →* ℤˣ` and the lattice has rank one,
then `γ` acts on `Aˣ` by `z ↦ z ^ ε(γ)`.

## Main definitions

* `TauCeti.Langlands.LGroup.diagonalizableMulEquiv`: the L-group of `D(G)` as a semidirect product
  with the group of homomorphisms `G →* Aˣ`.
* `TauCeti.Langlands.LGroup.basisMulEquiv`: the L-group for a lattice with a basis, as a semidirect
  product with the group of families of units indexed by the basis.
* `TauCeti.Langlands.LGroup.permutationMulEquiv`: the L-group for a lattice with a permuted basis.
* `TauCeti.Langlands.LGroup.signMulEquiv`: the L-group for a lattice of rank one.

## Main results

* `TauCeti.Langlands.LGroup.continuous_basisMulEquiv`,
  `TauCeti.Langlands.LGroup.continuous_basisMulEquiv_symm`: for a topological ring `A` the L-group
  for a lattice with a basis is `(S → Aˣ) ⋊ Γ` also as a topological group. The same holds for
  `permutationMulEquiv` and `signMulEquiv`.

## References

* A. Borel, *Automorphic L-functions*, §2.
-/

public section

noncomputable section

open Multiplicative SemidirectProduct WithConv TauCeti.CommHopfAlgCat TauCeti.DiagonalizableGroup

namespace TauCeti.Langlands.LGroup

universe u

variable {R : Type u} [CommRing R] {Γ : Type*} [Group Γ]

section General

variable {G : Type u} [CommGroup G] (β : Γ →* MulAut G) (A : Type*) [CommRing A] [Algebra R A]

/-- **The L-group of a diagonalizable group.** If `Γ` acts on the character group `G` through `β`,
the L-group of `D(G)` is `(G →* Aˣ) ⋊ Γ`, where `γ` acts by `χ ↦ χ ∘ (β γ)⁻¹`. -/
def diagonalizableMulEquiv :
    LGroup (β.diagonalizableAction R) A ≃* (G →* Aˣ) ⋊[β.dualAction Aˣ] Γ :=
  SemidirectProduct.congr (pointsMulEquiv (R := R)) (.refl Γ) fun γ ↦
    MulEquiv.ext fun x ↦ by
      rw [MulEquiv.trans_apply, MulEquiv.trans_apply]
      exact β.pointsMulEquiv_pointsAction_diagonalizableAction R γ x

@[simp]
theorem diagonalizableMulEquiv_left (x : LGroup (β.diagonalizableAction R) A) :
    (diagonalizableMulEquiv β A x).left = pointsMulEquiv x.left := (rfl)

@[simp]
theorem diagonalizableMulEquiv_right (x : LGroup (β.diagonalizableAction R) A) :
    (diagonalizableMulEquiv β A x).right = x.right := (rfl)

@[simp]
theorem diagonalizableMulEquiv_symm_left (x : (G →* Aˣ) ⋊[β.dualAction Aˣ] Γ) :
    ((diagonalizableMulEquiv (R := R) β A).symm x).left =
      (pointsMulEquiv (R := R)).symm x.left := (rfl)

@[simp]
theorem diagonalizableMulEquiv_symm_right (x : (G →* Aˣ) ⋊[β.dualAction Aˣ] Γ) :
    ((diagonalizableMulEquiv (R := R) β A).symm x).right = x.right := (rfl)

end General

section Lattice

variable {Y : Type u} [AddCommGroup Y] {S : Type*} (v : Module.Basis S ℤ Y)

variable {β : Γ →* MulAut (Multiplicative Y)} (A : Type*) [CommRing A] [Algebra R A]

section Basis

variable (φ : Γ →* MulAut (S → Aˣ))
  (hφ : ∀ γ χ, v.charEquiv Aˣ (β.dualAction Aˣ γ χ) = φ γ (v.charEquiv Aˣ χ))

/-- **The L-group for a lattice with a basis.** If the action `φ` of `Γ` on `S → Aˣ` corresponds to
the dual action on `Multiplicative Y →* Aˣ` under evaluation on the basis `v`, the L-group is
`(S → Aˣ) ⋊ Γ` for the action `φ`. -/
def basisMulEquiv : LGroup (β.diagonalizableAction R) A ≃* (S → Aˣ) ⋊[φ] Γ :=
  (diagonalizableMulEquiv β A).trans <|
    SemidirectProduct.congr (v.charEquiv Aˣ) (.refl Γ) fun γ ↦ MulEquiv.ext fun χ ↦ by
      simpa only [MulEquiv.trans_apply, MulEquiv.refl_apply] using hφ γ χ

/-- The unit at `s` is the value of the point on the basis vector `v s`. -/
@[simp]
theorem coe_basisMulEquiv_left (x : LGroup (β.diagonalizableAction R) A) (s : S) :
    ((basisMulEquiv v A φ hφ x).left s : A) =
      x.left.ofConv (MonoidAlgebra.single (ofAdd (v s)) 1) := by
  rw [basisMulEquiv, MulEquiv.trans_apply, SemidirectProduct.congr_apply_left,
    diagonalizableMulEquiv_left, Module.Basis.charEquiv_apply, pointsMulEquiv_apply,
    charOfPoint_apply_coe]

@[simp]
theorem basisMulEquiv_right (x : LGroup (β.diagonalizableAction R) A) :
    (basisMulEquiv v A φ hφ x).right = x.right := (rfl)

-- Here and below, `dsimp%` reduces the bundled carrier in the statement, so that `simp` can use it.
/-- The point with prescribed units takes these units on the basis. -/
@[simp]
theorem basisMulEquiv_symm_left_single (x : (S → Aˣ) ⋊[φ] Γ) (s : S) :
    dsimp% only (((basisMulEquiv (R := R) v A φ hφ).symm x).left.ofConv
      (MonoidAlgebra.single (ofAdd (v s)) 1) = x.left s) := by
  rw [← coe_basisMulEquiv_left v A φ hφ, MulEquiv.apply_symm_apply]

@[simp]
theorem basisMulEquiv_symm_right (x : (S → Aˣ) ⋊[φ] Γ) :
    ((basisMulEquiv (R := R) v A φ hφ).symm x).right = x.right := (rfl)

variable [TopologicalSpace Γ] [TopologicalSpace A]

/-- The isomorphism `basisMulEquiv` is continuous. -/
@[fun_prop]
theorem continuous_basisMulEquiv : Continuous (basisMulEquiv (R := R) v A φ hφ) := by
  refine SemidirectProduct.continuous_iff.2 ⟨?_, ?_⟩
  · exact continuous_pi fun s ↦
      ((continuous_pointsMulEquiv_apply (R := R) (A := A) (ofAdd (v s))).comp
        continuous_left).congr fun x ↦ Units.ext (by simp)
  · simpa only [basisMulEquiv_right] using continuous_right

/-- The inverse of the isomorphism `basisMulEquiv` is continuous if `A` is a topological
semiring. -/
@[fun_prop]
theorem continuous_basisMulEquiv_symm [IsTopologicalSemiring A] :
    Continuous (basisMulEquiv (R := R) v A φ hφ).symm := by
  have hv := SplitTorus.isHomeomorph_pointsMulEquiv_trans_charEquiv (R := R) (A := A) v
  refine SemidirectProduct.continuous_iff.2 ⟨?_, ?_⟩
  · refine hv.isInducing.continuous_iff.2 (continuous_left.congr fun x ↦ ?_)
    ext s
    simp
  · simpa only [basisMulEquiv_symm_right] using continuous_right

end Basis

section Permutation

variable [MulAction Γ S] (hβ : ∀ γ s, β γ (ofAdd (v s)) = ofAdd (v (γ • s)))

/-- **The L-group for a permutation lattice.** If `Γ` permutes a basis `v` of the lattice, indexed
by the `Γ`-set `S`, the L-group is `(S → Aˣ) ⋊ Γ` with `Γ` permuting the factors. -/
def permutationMulEquiv :
    LGroup (β.diagonalizableAction R) A ≃* (S → Aˣ) ⋊[mulAutArrow] Γ :=
  basisMulEquiv v A mulAutArrow fun γ χ ↦ by
    ext s
    have hs : (β γ).symm (ofAdd (v s)) = ofAdd (v (γ⁻¹ • s)) := by
      rw [MulEquiv.symm_apply_eq, hβ, smul_inv_smul]
    simp [hs]

/-- The unit at `s` is the value of the point on the basis vector `v s`. -/
@[simp]
theorem coe_permutationMulEquiv_left (x : LGroup (β.diagonalizableAction R) A) (s : S) :
    ((permutationMulEquiv v A hβ x).left s : A) =
      x.left.ofConv (MonoidAlgebra.single (ofAdd (v s)) 1) :=
  coe_basisMulEquiv_left ..

@[simp]
theorem permutationMulEquiv_right (x : LGroup (β.diagonalizableAction R) A) :
    (permutationMulEquiv v A hβ x).right = x.right :=
  basisMulEquiv_right ..

/-- The point with prescribed units takes these units on the basis. -/
@[simp]
theorem permutationMulEquiv_symm_left_single (x : (S → Aˣ) ⋊[mulAutArrow] Γ) (s : S) :
    dsimp% only (((permutationMulEquiv (R := R) v A hβ).symm x).left.ofConv
      (MonoidAlgebra.single (ofAdd (v s)) 1) = x.left s) :=
  basisMulEquiv_symm_left_single ..

@[simp]
theorem permutationMulEquiv_symm_right (x : (S → Aˣ) ⋊[mulAutArrow] Γ) :
    ((permutationMulEquiv (R := R) v A hβ).symm x).right = x.right :=
  basisMulEquiv_symm_right ..

variable [TopologicalSpace Γ] [TopologicalSpace A]

/-- The isomorphism `permutationMulEquiv` is continuous. -/
@[fun_prop]
theorem continuous_permutationMulEquiv : Continuous (permutationMulEquiv (R := R) v A hβ) :=
  continuous_basisMulEquiv ..

/-- The inverse of the isomorphism `permutationMulEquiv` is continuous if `A` is a topological
semiring. -/
@[fun_prop]
theorem continuous_permutationMulEquiv_symm [IsTopologicalSemiring A] :
    Continuous (permutationMulEquiv (R := R) v A hβ).symm :=
  continuous_basisMulEquiv_symm ..

end Permutation

section Sign

variable [Unique S] (ε : Γ →* ℤˣ) (hβ : ∀ γ y, β γ (ofAdd y) = ofAdd ((ε γ : ℤ) • y))

/-- **The L-group for a lattice of rank one.** If `γ` acts on a lattice with a basis of one element
by the sign `ε γ`, the L-group is `Aˣ ⋊ Γ` with `γ` acting by `z ↦ z ^ ε(γ)`. So the elements of
sign `-1` act by inversion. -/
def signMulEquiv :
    LGroup (β.diagonalizableAction R) A ≃* Aˣ ⋊[(zpowMulAut Aˣ).comp ε] Γ :=
  (basisMulEquiv v A ((zpowMulAut (S → Aˣ)).comp ε) fun γ χ ↦ by
    ext s
    have hs : (β γ).symm (ofAdd (v s)) = ofAdd (v s) ^ (ε γ : ℤ) := by
      rw [MulEquiv.symm_apply_eq, ← ofAdd_zsmul, hβ, smul_smul, ← Units.val_mul,
        Int.units_mul_self, Units.val_one, one_smul]
    simp [hs]).trans <|
  SemidirectProduct.congr (.funUnique S Aˣ) (.refl Γ) fun γ ↦ by
    ext
    simp

/-- The unit is the value of the point on the basis vector. -/
@[simp]
theorem coe_signMulEquiv_left (x : LGroup (β.diagonalizableAction R) A) :
    ((signMulEquiv v A ε hβ x).left : A) =
      x.left.ofConv (MonoidAlgebra.single (ofAdd (v default)) 1) := by
  rw [signMulEquiv, MulEquiv.trans_apply, SemidirectProduct.congr_apply_left,
    MulEquiv.funUnique_apply, coe_basisMulEquiv_left]

@[simp]
theorem signMulEquiv_right (x : LGroup (β.diagonalizableAction R) A) :
    (signMulEquiv v A ε hβ x).right = x.right := (rfl)

/-- The point with a prescribed unit takes this unit on the basis vector. -/
@[simp]
theorem signMulEquiv_symm_left_single (x : Aˣ ⋊[(zpowMulAut Aˣ).comp ε] Γ) :
    dsimp% only (((signMulEquiv (R := R) v A ε hβ).symm x).left.ofConv
      (MonoidAlgebra.single (ofAdd (v default)) 1) = x.left) := by
  rw [← coe_signMulEquiv_left v A ε hβ, MulEquiv.apply_symm_apply]

@[simp]
theorem signMulEquiv_symm_right (x : Aˣ ⋊[(zpowMulAut Aˣ).comp ε] Γ) :
    ((signMulEquiv (R := R) v A ε hβ).symm x).right = x.right := (rfl)

variable [TopologicalSpace Γ] [TopologicalSpace A]

/-- The isomorphism `signMulEquiv` is continuous. -/
@[fun_prop]
theorem continuous_signMulEquiv : Continuous (signMulEquiv (R := R) v A ε hβ) := by
  rw [signMulEquiv, MulEquiv.coe_trans]
  refine .comp (SemidirectProduct.continuous_iff.2 ⟨?_, ?_⟩) (continuous_basisMulEquiv ..)
  · simpa [Function.comp_def] using (continuous_apply default).comp continuous_left
  · simpa using continuous_right

/-- The inverse of the isomorphism `signMulEquiv` is continuous if `A` is a topological
semiring. -/
@[fun_prop]
theorem continuous_signMulEquiv_symm [IsTopologicalSemiring A] :
    Continuous (signMulEquiv (R := R) v A ε hβ).symm := by
  rw [signMulEquiv, MulEquiv.symm_trans, MulEquiv.coe_trans]
  refine (continuous_basisMulEquiv_symm ..).comp (SemidirectProduct.continuous_iff.2 ⟨?_, ?_⟩)
  · exact continuous_pi fun _ ↦ by simpa using continuous_left
  · simpa using continuous_right

end Sign

end Lattice

end TauCeti.Langlands.LGroup
