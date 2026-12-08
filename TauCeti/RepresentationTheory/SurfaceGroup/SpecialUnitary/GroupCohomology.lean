/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.SurfaceGroup
public import TauCeti.RepresentationTheory.SurfaceGroup.SpecialUnitary.Deformation

/-!
# The deformation complex of the `SU(r)` relation is surface group cohomology

Let `x = (A₁, B₁, …, A_g, B_g)` be a point of the twisted relation set
`TauCeti.relationSet r ζ g`, so that `[A₁, B₁] ⋯ [A_g, B_g] = ζ • 1` with Mathlib's commutators
`⁅A, B⁆ = A B A⁻¹ B⁻¹`. The closed surface group
`π = S⁺(g, 0) = ⟨a₁, b₁, …, a_g, b_g | a₁⁻¹ b₁⁻¹ a₁ b₁ ⋯ a_g⁻¹ b_g⁻¹ a_g b_g⟩`
(`TauCeti.SurfaceGroup.Orientable g 0`) acts on `𝔰𝔲(r)` through the adjoint action of `x`:

`a_j ↦ Ad(A_j⁻¹)`, `b_j ↦ Ad(B_j⁻¹)`, `Ad_u Y = u Y u⁻¹`

(`TauCeti.SpecialUnitaryDeformation.adjointRepresentation`). This is well defined because the
relator goes to `Ad(ζ • 1) = 1`: the word `a⁻¹ b⁻¹ a b` goes to `⁅A, B⁆` under `a ↦ A⁻¹`,
`b ↦ B⁻¹`, and scalars act trivially. For `ζ = 1` it is the adjoint representation `𝔰𝔲(r)_(Ad ρ)`
of the holonomy representation `ρ : π → SU(r)`, `a_j ↦ A_j⁻¹`, `b_j ↦ B_j⁻¹`; for a nontrivial
twist `ρ` is only a projective representation, but its adjoint representation still is a
representation.

This file shows that the deformation complex
`𝔰𝔲(r) --δ--> 𝔰𝔲(r)^{2g} --L--> 𝔰𝔲(r)` of
`TauCeti.RepresentationTheory.SurfaceGroup.SpecialUnitary.Deformation` computes the group
cohomology of `π` with coefficients in this representation, in degrees zero and one.

* **The Fox map is the linearized relation.** For values `v` at the generators, the Fox map of the
  relator of `π` (`Representation.foxMap`), the value at the relator of the free cocycle with
  values `v`, is minus the linearized relation `L` at the tuple `(v a_j, v b_j)ⱼ`
  (`TauCeti.SpecialUnitaryDeformation.foxMap_adjointRepresentation_orientableRelator`). The
  `j`-th handle contributes the Fox derivative of `a_j⁻¹ b_j⁻¹ a_j b_j`, moved by the prefix
  product `[A₁, B₁] ⋯ [A_(j-1), B_(j-1)]`; these are the four terms of the `j`-th summand of `L`.
* **`Z¹`.** Since a one-cocycle of `π` is its tuple of values at the generators, subject to the
  vanishing of the Fox map of the relator (`Representation.presentedCocyclesEquiv`), evaluation at
  the generators identifies `Z¹(π, 𝔰𝔲(r))` with the kernel of `L`, the space of first-order
  deformations of `x` preserving the commutator product
  (`TauCeti.SpecialUnitaryDeformation.surfaceCocyclesEquiv`).
* **`B¹`.** The degree-zero coboundary `δ` of the deformation complex is the coboundary
  `Y ↦ (h ↦ h • Y - Y)` read at the generators, so the equivalence carries the infinitesimal
  conjugations onto the coboundaries `B¹(π, 𝔰𝔲(r))`
  (`TauCeti.SpecialUnitaryDeformation.coe_surfaceCocyclesEquiv_mem_coboundaries₁_iff`), and it
  descends to a linear equivalence between the first deformation cohomology `Z¹ / B¹`
  (`TauCeti.SpecialUnitaryDeformation.SurfaceH1`) and the group cohomology `H¹(π, 𝔰𝔲(r))`
  (`TauCeti.SpecialUnitaryDeformation.surfaceH1Equiv`).
* **`H⁰`.** The kernel of `δ`, the trace-free infinitesimal centralizer of `x`, is the space of
  invariants of the representation
  (`TauCeti.SpecialUnitaryDeformation.invariants_adjointRepresentation`).

So the kernel of `L` is the Zariski tangent space `Z¹(π₁Σ; 𝔰𝔲(r)_(Ad ρ))` of the framed
representation variety at `x`, as in Goldman's description of the tangent spaces of
`Hom(π₁Σ, K)`, and the dimension formulas proved there by the trace pairing are those of the
group cohomology of surface groups in
`TauCeti.RepresentationTheory.Homological.GroupCohomology.SurfaceGroup`.

## Main definitions

All declarations are in the namespace `TauCeti.SpecialUnitaryDeformation`.

* `adjointRepresentation x`: the representation of `S⁺(g, 0)` on `𝔰𝔲(r)` with `a_j` acting by
  `Ad(A_j⁻¹)` and `b_j` by `Ad(B_j⁻¹)`.
* `surfaceCocyclesEquiv x`: the linear equivalence between the kernel of the linearized relation
  and `Z¹(S⁺(g, 0), 𝔰𝔲(r))`.
* `surfaceH1Equiv x`: the linear equivalence between the first deformation cohomology and
  `H¹(S⁺(g, 0), 𝔰𝔲(r))`.

## Main results

* `foxMap_adjointRepresentation_orientableRelator`: the Fox map of the surface relator is minus
  the linearized relation.
* `coe_surfaceCocyclesEquiv_mem_coboundaries₁_iff`: the equivalence matches infinitesimal
  conjugations with coboundaries.
* `invariants_adjointRepresentation`: the invariants are the kernel of `δ`.

## References

* W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Advances in
  Mathematics 54 (1984), 200–225, §1.2–§1.4 (the Zariski tangent space `Z¹(π; 𝔤_(Ad ρ))` and its
  cohomology) and §3.
* R. H. Fox, *Free differential calculus. I. Derivation in the free group ring*, Annals of
  Mathematics 57 (1953), 547–560.
-/

public section

open Matrix CategoryTheory groupCohomology TauCeti.SurfaceGroup
open scoped commutatorElement

namespace TauCeti

namespace SpecialUnitaryDeformation

variable {r g : ℕ} {ζ : ℂ}

/-! ### The adjoint representation of the surface group -/

/-- The holonomy of a tuple `x` on the free group of the surface: `a_j ↦ A_j⁻¹`, `b_j ↦ B_j⁻¹`. -/
private noncomputable def freeHolonomy
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) :
    FreeGroup (OrientableGenerator g 0) →* specialUnitaryGroup (Fin r) ℂ :=
  FreeGroup.lift fun
    | .a j => (x j).1⁻¹
    | .b j => (x j).2⁻¹
    | .peripheral k => k.elim0

private theorem freeHolonomy_of_a
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) (j : Fin g) :
    freeHolonomy x (FreeGroup.of (.a j)) = (x j).1⁻¹ :=
  FreeGroup.lift_apply_of

private theorem freeHolonomy_of_b
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) (j : Fin g) :
    freeHolonomy x (FreeGroup.of (.b j)) = (x j).2⁻¹ :=
  FreeGroup.lift_apply_of

private theorem freeHolonomy_orientableHandle
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) (j : Fin g) :
    freeHolonomy x (orientableHandle g 0 j) = ⁅(x j).1, (x j).2⁆ := by
  simp [orientableHandle_def, freeHolonomy_of_a, freeHolonomy_of_b, commutatorElement_def]

/-- The holonomy of the product of the first `n` handles is the prefix product of the first `n`
commutators. -/
private theorem freeHolonomy_prod_take
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) (n : ℕ) :
    freeHolonomy x ((List.ofFn (orientableHandle g 0)).take n).prod = commutatorPrefix x n := by
  rw [map_list_prod, List.map_take, List.map_ofFn, commutatorPrefix_def,
    show freeHolonomy x ∘ orientableHandle g 0 = fun j ↦ ⁅(x j).1, (x j).2⁆ from
      funext (freeHolonomy_orientableHandle x)]

/-- The surface word of the inverses `A_j⁻¹`, `B_j⁻¹` is the commutator product of `x`. -/
private theorem orientableWord_inv_eq_commutatorProduct
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) :
    orientableWord (fun j ↦ (x j).1⁻¹) (fun j ↦ (x j).2⁻¹) Fin.elim0 = commutatorProduct r g x := by
  simp [orientableWord_def, commutatorProduct_apply, commutatorElement_def]

/-- **The adjoint representation of the surface group at a point of the relation set.** For
`x = (A₁, B₁, …, A_g, B_g)` with `[A₁, B₁] ⋯ [A_g, B_g] = ζ • 1`, the representation of
`S⁺(g, 0)` on `𝔰𝔲(r)` in which `a_j` acts by `Ad(A_j⁻¹)` and `b_j` by `Ad(B_j⁻¹)`. The relator
acts by `Ad(ζ • 1) = 1`. -/
noncomputable def adjointRepresentation (x : relationSet r ζ g) :
    Representation ℝ (Orientable g 0) (specialUnitaryLieAlgebra (Fin r)) :=
  (Units.coeHom _).comp <| Orientable.lift
    (fun j ↦ (specialUnitaryGroupAdjointRepresentation (Fin r)).toHomUnits (x.val j).1⁻¹)
    (fun j ↦ (specialUnitaryGroupAdjointRepresentation (Fin r)).toHomUnits (x.val j).2⁻¹)
    Fin.elim0 <| by
      rw [Subsingleton.elim Fin.elim0
          ((specialUnitaryGroupAdjointRepresentation (Fin r)).toHomUnits ∘ Fin.elim0),
        Function.comp_def, ← map_orientableWord, orientableWord_inv_eq_commutatorProduct]
      exact Units.ext (specialUnitaryGroupAdjointRepresentation_eq_one_of_coe_eq_smul_one
        (mem_relationSet.mp x.property))

/-- The generator `a_j` acts by `Ad(A_j⁻¹)`. -/
theorem adjointRepresentation_a (x : relationSet r ζ g) (j : Fin g) :
    adjointRepresentation x (Orientable.a g 0 j) =
      specialUnitaryGroupAdjointRepresentation (Fin r) (x.val j).1⁻¹ := by
  rw [adjointRepresentation, MonoidHom.comp_apply, Orientable.lift_a, Units.coeHom_apply,
    MonoidHom.coe_toHomUnits]

/-- The generator `b_j` acts by `Ad(B_j⁻¹)`. -/
theorem adjointRepresentation_b (x : relationSet r ζ g) (j : Fin g) :
    adjointRepresentation x (Orientable.b g 0 j) =
      specialUnitaryGroupAdjointRepresentation (Fin r) (x.val j).2⁻¹ := by
  rw [adjointRepresentation, MonoidHom.comp_apply, Orientable.lift_b, Units.coeHom_apply,
    MonoidHom.coe_toHomUnits]

/-- The inverse `a_j⁻¹` acts by `Ad(A_j)`. -/
theorem adjointRepresentation_inv_a (x : relationSet r ζ g) (j : Fin g) :
    adjointRepresentation x (Orientable.a g 0 j)⁻¹ =
      specialUnitaryGroupAdjointRepresentation (Fin r) (x.val j).1 := by
  rw [adjointRepresentation, MonoidHom.comp_apply, map_inv, Orientable.lift_a, ← map_inv,
    Units.coeHom_apply, MonoidHom.coe_toHomUnits, inv_inv]

/-- The inverse `b_j⁻¹` acts by `Ad(B_j)`. -/
theorem adjointRepresentation_inv_b (x : relationSet r ζ g) (j : Fin g) :
    adjointRepresentation x (Orientable.b g 0 j)⁻¹ =
      specialUnitaryGroupAdjointRepresentation (Fin r) (x.val j).2 := by
  rw [adjointRepresentation, MonoidHom.comp_apply, map_inv, Orientable.lift_b, ← map_inv,
    Units.coeHom_apply, MonoidHom.coe_toHomUnits, inv_inv]

/-- The adjoint representation pulled back to the free group is the adjoint action of the
holonomy. -/
private theorem adjointRepresentation_comp_mk (x : relationSet r ζ g) :
    (adjointRepresentation x).comp (PresentedGroup.mk _) =
      (specialUnitaryGroupAdjointRepresentation (Fin r)).comp (freeHolonomy x.val) :=
  -- `PresentedGroup.mk _ (FreeGroup.of s)` is the generator `PresentedGroup.of s` by definition.
  FreeGroup.ext_hom _ _ fun
    | .a j => (congrArg _ (Orientable.a_def g 0 j).symm).trans <|
        (adjointRepresentation_a x j).trans (congrArg _ (freeHolonomy_of_a x.val j).symm)
    | .b j => (congrArg _ (Orientable.b_def g 0 j).symm).trans <|
        (adjointRepresentation_b x j).trans (congrArg _ (freeHolonomy_of_b x.val j).symm)
    | .peripheral k => k.elim0

private theorem adjointRepresentation_mk (x : relationSet r ζ g)
    (w : FreeGroup (OrientableGenerator g 0)) :
    adjointRepresentation x (PresentedGroup.mk _ w) =
      specialUnitaryGroupAdjointRepresentation (Fin r) (freeHolonomy x.val w) :=
  DFunLike.congr_fun (adjointRepresentation_comp_mk x) w

/-- The generator `a_j` acts on `𝔰𝔲(r)` by `Y ↦ A_j⁻¹ Y A_j`. -/
@[simp]
theorem coe_adjointRepresentation_a_apply (x : relationSet r ζ g) (j : Fin g)
    (Y : specialUnitaryLieAlgebra (Fin r)) :
    (adjointRepresentation x (Orientable.a g 0 j) Y : Matrix (Fin r) (Fin r) ℂ) =
      star ((x.val j).1 : Matrix (Fin r) (Fin r) ℂ) * Y * (x.val j).1 := by
  rw [adjointRepresentation_a, coe_specialUnitaryGroupAdjointRepresentation_apply]
  simp [← Matrix.star_eq_inv]

/-- The generator `b_j` acts on `𝔰𝔲(r)` by `Y ↦ B_j⁻¹ Y B_j`. -/
@[simp]
theorem coe_adjointRepresentation_b_apply (x : relationSet r ζ g) (j : Fin g)
    (Y : specialUnitaryLieAlgebra (Fin r)) :
    (adjointRepresentation x (Orientable.b g 0 j) Y : Matrix (Fin r) (Fin r) ℂ) =
      star ((x.val j).2 : Matrix (Fin r) (Fin r) ℂ) * Y * (x.val j).2 := by
  rw [adjointRepresentation_b, coe_specialUnitaryGroupAdjointRepresentation_apply]
  simp [← Matrix.star_eq_inv]

/-- The inverse `a_j⁻¹` acts on `𝔰𝔲(r)` by `Y ↦ A_j Y A_j⁻¹`. -/
@[simp]
theorem coe_adjointRepresentation_inv_a_apply (x : relationSet r ζ g) (j : Fin g)
    (Y : specialUnitaryLieAlgebra (Fin r)) :
    (adjointRepresentation x (Orientable.a g 0 j)⁻¹ Y : Matrix (Fin r) (Fin r) ℂ) =
      (x.val j).1 * Y * star ((x.val j).1 : Matrix (Fin r) (Fin r) ℂ) := by
  rw [adjointRepresentation_inv_a, coe_specialUnitaryGroupAdjointRepresentation_apply]

/-- The inverse `b_j⁻¹` acts on `𝔰𝔲(r)` by `Y ↦ B_j Y B_j⁻¹`. -/
@[simp]
theorem coe_adjointRepresentation_inv_b_apply (x : relationSet r ζ g) (j : Fin g)
    (Y : specialUnitaryLieAlgebra (Fin r)) :
    (adjointRepresentation x (Orientable.b g 0 j)⁻¹ Y : Matrix (Fin r) (Fin r) ℂ) =
      (x.val j).2 * Y * star ((x.val j).2 : Matrix (Fin r) (Fin r) ℂ) := by
  rw [adjointRepresentation_inv_b, coe_specialUnitaryGroupAdjointRepresentation_apply]

/-! ### The Fox map of the relator -/

/-- The linearized relation as a sum of adjoint actions. -/
private theorem commutatorProductLinearizationSpecialUnitary_eq_sum
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ)
    (w : Fin g → specialUnitaryLieAlgebra (Fin r) × specialUnitaryLieAlgebra (Fin r)) :
    commutatorProductLinearizationSpecialUnitary x w = ∑ j : Fin g,
      (specialUnitaryGroupAdjointRepresentation (Fin r) (commutatorPrefix x j * (x j).1) (w j).1 -
        specialUnitaryGroupAdjointRepresentation (Fin r)
          (commutatorPrefix x j * (x j).1 * (x j).2) (w j).1 +
        specialUnitaryGroupAdjointRepresentation (Fin r)
          (commutatorPrefix x j * (x j).1 * (x j).2) (w j).2 -
        specialUnitaryGroupAdjointRepresentation (Fin r)
          (commutatorPrefix x (j + 1) * (x j).2) (w j).2) := by
  apply Subtype.ext
  simp only [coe_commutatorProductLinearizationSpecialUnitary_apply,
    commutatorProductLinearization_apply, AddSubmonoidClass.coe_finsetSum,
    AddSubgroupClass.coe_sub, AddMemClass.coe_add,
    coe_specialUnitaryGroupAdjointRepresentation_apply]

/-- The Fox derivative of the `j`-th handle `a_j⁻¹ b_j⁻¹ a_j b_j`, for the adjoint
representation. -/
private theorem foxMap_orientableHandle (x : relationSet r ζ g) (j : Fin g)
    (v : OrientableGenerator g 0 → specialUnitaryLieAlgebra (Fin r)) :
    Representation.foxMap ((adjointRepresentation x).comp (PresentedGroup.mk _))
        (orientableHandle g 0 j) v =
      specialUnitaryGroupAdjointRepresentation (Fin r)
          ((x.val j).1 * (x.val j).2 * (x.val j).1⁻¹) (v (.b j)) +
        specialUnitaryGroupAdjointRepresentation (Fin r) ((x.val j).1 * (x.val j).2) (v (.a j)) -
        specialUnitaryGroupAdjointRepresentation (Fin r) ((x.val j).1 * (x.val j).2) (v (.b j)) -
        specialUnitaryGroupAdjointRepresentation (Fin r) (x.val j).1 (v (.a j)) := by
  rw [Representation.foxMap_apply, Representation.freeCocycle_orientableHandle]
  simp only [adjointRepresentation_a, adjointRepresentation_inv_a, adjointRepresentation_inv_b,
    ← mul_apply_eq_comp, ← map_mul, mul_assoc]
  abel

/-- **The Fox map of the surface relator is minus the linearized relation.** For values `v` at
the generators of `S⁺(g, 0)`, the value at the relator `a₁⁻¹ b₁⁻¹ a₁ b₁ ⋯ a_g⁻¹ b_g⁻¹ a_g b_g` of
the free cocycle with values `v`, for the adjoint representation of `x`, is `-L(ξ, η)` with
`ξ_j = v a_j` and `η_j = v b_j`. -/
theorem foxMap_adjointRepresentation_orientableRelator (x : relationSet r ζ g)
    (v : OrientableGenerator g 0 → specialUnitaryLieAlgebra (Fin r)) :
    Representation.foxMap ((adjointRepresentation x).comp (PresentedGroup.mk _))
        (orientableRelator g 0) v =
      -commutatorProductLinearizationSpecialUnitary x.val fun j ↦ (v (.a j), v (.b j)) := by
  -- Expand the relator as the product of the handles and apply the product rule.
  rw [congrArg (fun w ↦ Representation.foxMap _ w v) (orientableRelator_zero_eq_prod g),
    Representation.foxMap_prod_ofFn, commutatorProductLinearizationSpecialUnitary_eq_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MonoidHom.comp_apply, adjointRepresentation_mk, freeHolonomy_prod_take,
    foxMap_orientableHandle]
  -- The last term of `L` is conjugated by `p_(j+1) B_j = p_j A_j B_j A_j⁻¹`.
  have hd : commutatorPrefix x.val (j + 1) * (x.val j).2 =
      commutatorPrefix x.val j * ((x.val j).1 * (x.val j).2 * (x.val j).1⁻¹) := by
    rw [commutatorPrefix_succ, commutatorElement_def]
    group
  simp only [map_add, map_sub, ← mul_apply_eq_comp, ← map_mul, hd, mul_assoc]
  abel

/-! ### One-cocycles -/

/-- The values at the generators `a_j`, `b_j` of `S⁺(g, 0)`, as a tuple of pairs. -/
private def generatorEquiv :
    (OrientableGenerator g 0 → specialUnitaryLieAlgebra (Fin r)) ≃ₗ[ℝ]
      (Fin g → specialUnitaryLieAlgebra (Fin r) × specialUnitaryLieAlgebra (Fin r)) where
  toFun v j := (v (.a j), v (.b j))
  invFun w
    | .a j => (w j).1
    | .b j => (w j).2
    | .peripheral k => k.elim0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := funext fun
    | .a _ => rfl
    | .b _ => rfl
    | .peripheral k => k.elim0
  right_inv _ := rfl

private theorem generatorEquiv_apply
    (v : OrientableGenerator g 0 → specialUnitaryLieAlgebra (Fin r)) (j : Fin g) :
    generatorEquiv v j = (v (.a j), v (.b j)) :=
  (rfl)

private theorem generatorEquiv_symm_apply_a
    (w : Fin g → specialUnitaryLieAlgebra (Fin r) × specialUnitaryLieAlgebra (Fin r)) (j : Fin g) :
    generatorEquiv.symm w (.a j) = (w j).1 :=
  (rfl)

private theorem generatorEquiv_symm_apply_b
    (w : Fin g → specialUnitaryLieAlgebra (Fin r) × specialUnitaryLieAlgebra (Fin r)) (j : Fin g) :
    generatorEquiv.symm w (.b j) = (w j).2 :=
  (rfl)

private theorem ker_foxMap_eq (x : relationSet r ζ g) :
    LinearMap.ker (Representation.foxMap ((adjointRepresentation x).comp (PresentedGroup.mk _))
        (orientableRelator g 0)) =
      (surfaceCocycles x).map ((generatorEquiv (r := r) (g := g)).symm : _ →ₗ[ℝ] _) := by
  ext v
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm, LinearMap.mem_ker,
    foxMap_adjointRepresentation_orientableRelator, neg_eq_zero, LinearMap.mem_ker,
    funext (generatorEquiv_apply v)]

/-- **The first-order deformations of `x` are the one-cocycles of the surface group.** Evaluation
at the generators `a_j`, `b_j` identifies `Z¹(S⁺(g, 0), 𝔰𝔲(r))`, for the adjoint representation of
`x`, with the kernel of the linearized relation `L` on `𝔰𝔲(r)^{2g}`. This is the inverse map,
sending `(ξ, η)` to the cocycle with values `ξ_j` at `a_j` and `η_j` at `b_j`. -/
noncomputable def surfaceCocyclesEquiv (x : relationSet r ζ g) :
    surfaceCocycles x ≃ₗ[ℝ] cocycles₁ (Rep.of (adjointRepresentation x)) :=
  (LinearEquiv.ofSubmodules generatorEquiv.symm _ _ (ker_foxMap_eq x).symm).trans <|
    (LinearEquiv.ofEq _ _ (iInf_singleton (b := orientableRelator g 0)
      (f := fun w ↦ LinearMap.ker (Representation.foxMap
        ((adjointRepresentation x).comp (PresentedGroup.mk _)) w))).symm).trans
      (Representation.presentedCocyclesEquiv (adjointRepresentation x)).symm

/-- The cocycle of a deformation `(ξ, η)` takes the value `ξ_j` at `a_j`. -/
@[simp]
theorem surfaceCocyclesEquiv_apply_a (x : relationSet r ζ g) (w : surfaceCocycles x)
    (j : Fin g) : surfaceCocyclesEquiv x w (Orientable.a g 0 j) = (w.val j).1 := by
  simp [surfaceCocyclesEquiv, Orientable.a_def, generatorEquiv_symm_apply_a]

/-- The cocycle of a deformation `(ξ, η)` takes the value `η_j` at `b_j`. -/
@[simp]
theorem surfaceCocyclesEquiv_apply_b (x : relationSet r ζ g) (w : surfaceCocycles x)
    (j : Fin g) : surfaceCocyclesEquiv x w (Orientable.b g 0 j) = (w.val j).2 := by
  simp [surfaceCocyclesEquiv, Orientable.b_def, generatorEquiv_symm_apply_b]

/-- The deformation of a one-cocycle `f` is the tuple `(f a_j, f b_j)ⱼ` of its values at the
generators. -/
@[simp]
theorem coe_surfaceCocyclesEquiv_symm_apply (x : relationSet r ζ g)
    (f : cocycles₁ (Rep.of (adjointRepresentation x))) (j : Fin g) :
    ((surfaceCocyclesEquiv x).symm f).val j = (f (Orientable.a g 0 j), f (Orientable.b g 0 j)) := by
  conv_rhs => rw [← (surfaceCocyclesEquiv x).apply_symm_apply f]
  rw [surfaceCocyclesEquiv_apply_a, surfaceCocyclesEquiv_apply_b]

/-! ### Coboundaries and first cohomology -/

/-- **Infinitesimal conjugations are coboundaries.** The cocycle of the infinitesimal conjugation
`δ Y` is the coboundary `h ↦ h • Y - Y`. -/
theorem coe_surfaceCocyclesEquiv_surfaceCoboundary (x : relationSet r ζ g)
    (Y : specialUnitaryLieAlgebra (Fin r)) :
    (surfaceCocyclesEquiv x (surfaceCoboundary x Y) : Orientable g 0 → _) =
      (d₀₁ (Rep.of (adjointRepresentation x))).hom Y := by
  suffices h : surfaceCocyclesEquiv x (surfaceCoboundary x Y) =
      ⟨_, d₀₁_apply_mem_cocycles₁ Y⟩ from
    (congrArg DFunLike.coe h).trans (cocycles₁.coe_mk _ _)
  -- Both are cocycles, so it suffices to compare them at the generators.
  refine cocycles₁_ext_of_closure_eq_top (PresentedGroup.closure_range_of _) ?_
  rintro _ ⟨s, rfl⟩
  refine Subtype.ext ?_
  rcases s with j | j | k
  · rw [← Orientable.a_def, surfaceCocyclesEquiv_apply_a, cocycles₁.coe_mk, d₀₁_hom_apply]
    simp
  · rw [← Orientable.b_def, surfaceCocyclesEquiv_apply_b, cocycles₁.coe_mk, d₀₁_hom_apply]
    simp
  · exact k.elim0

/-- **The equivalence matches infinitesimal conjugations with coboundaries**: the cocycle of a
deformation `w` of `x` is a coboundary exactly when `w` is tangent to the conjugation orbit of
`x`. -/
theorem coe_surfaceCocyclesEquiv_mem_coboundaries₁_iff (x : relationSet r ζ g)
    (w : surfaceCocycles x) :
    ⇑(surfaceCocyclesEquiv x w) ∈ coboundaries₁ (Rep.of (adjointRepresentation x)) ↔
      w ∈ LinearMap.range (surfaceCoboundary x) := by
  rw [coboundaries₁, LinearMap.mem_range, LinearMap.mem_range]
  refine exists_congr fun Y ↦ ?_
  rw [← coe_surfaceCocyclesEquiv_surfaceCoboundary, DFunLike.coe_fn_eq,
    (surfaceCocyclesEquiv x).injective.eq_iff]

private theorem ker_H1π_comp_surfaceCocyclesEquiv (x : relationSet r ζ g) :
    LinearMap.ker ((H1π (Rep.of (adjointRepresentation x))).hom ∘ₗ
      (surfaceCocyclesEquiv x).toLinearMap) = LinearMap.range (surfaceCoboundary x) := by
  ext w
  rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, H1π_eq_zero_iff,
    coe_surfaceCocyclesEquiv_mem_coboundaries₁_iff]

private theorem surjective_H1π_comp_surfaceCocyclesEquiv (x : relationSet r ζ g) :
    Function.Surjective ((H1π (Rep.of (adjointRepresentation x))).hom ∘ₗ
      (surfaceCocyclesEquiv x).toLinearMap) := by
  rw [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
  exact ((ModuleCat.epi_iff_surjective _).1 inferInstance).comp (surfaceCocyclesEquiv x).surjective

/-- **The first deformation cohomology is the first cohomology of the surface group.** The
equivalence `TauCeti.SpecialUnitaryDeformation.surfaceCocyclesEquiv` descends to a linear
equivalence between `Z¹ / B¹`, the first-order deformations of `x` modulo infinitesimal
conjugations, and `H¹(S⁺(g, 0), 𝔰𝔲(r))` for the adjoint representation of `x`. -/
noncomputable def surfaceH1Equiv (x : relationSet r ζ g) :
    SurfaceH1 x ≃ₗ[ℝ] H1 (Rep.of (adjointRepresentation x)) :=
  (Submodule.quotEquivOfEq _ _ (ker_H1π_comp_surfaceCocyclesEquiv x).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (surjective_H1π_comp_surfaceCocyclesEquiv x))

@[simp]
theorem surfaceH1Equiv_mk (x : relationSet r ζ g) (w : surfaceCocycles x) :
    surfaceH1Equiv x (Submodule.Quotient.mk w) =
      H1π (Rep.of (adjointRepresentation x)) (surfaceCocyclesEquiv x w) := by
  simp [surfaceH1Equiv]

/-! ### Invariants -/

/-- The infinitesimal conjugation `δ Y` vanishes exactly when the coboundary `h ↦ h • Y - Y`
does. -/
private theorem surfaceCoboundary_eq_zero_iff (x : relationSet r ζ g)
    (Y : specialUnitaryLieAlgebra (Fin r)) :
    surfaceCoboundary x Y = 0 ↔ (d₀₁ (Rep.of (adjointRepresentation x))).hom Y = 0 := by
  rw [← coe_surfaceCocyclesEquiv_surfaceCoboundary, ← cocycles₁.val_eq_coe,
    Submodule.coe_eq_zero, LinearEquiv.map_eq_zero_iff]

/-- **The invariants are the infinitesimal centralizer.** The elements of `𝔰𝔲(r)` fixed by the
adjoint representation of `x` form the kernel of the coboundary `δ`, the trace-free matrices
commuting with every entry of `x` (`TauCeti.mem_ker_commutatorProductCoboundary_iff`). -/
theorem invariants_adjointRepresentation (x : relationSet r ζ g) :
    (adjointRepresentation x).invariants = LinearMap.ker (commutatorProductCoboundary x.val) := by
  ext Y
  rw [← Rep.of_ρ _ (adjointRepresentation x), ← d₀₁_ker_eq_invariants, LinearMap.mem_ker,
    LinearMap.mem_ker, ← surfaceCoboundary_eq_zero_iff, ← Submodule.coe_eq_zero,
    coe_surfaceCoboundary_apply]

end SpecialUnitaryDeformation

end TauCeti
