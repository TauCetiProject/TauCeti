/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Principal
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Torus
public import TauCeti.Topology.VectorBundle.Associated.Circle.Character

/-!
# The lines of the characters of a torus on its finite models

Let `T = (S¹)^ι` be the torus of a finite type `ι`, and let `ETₙ = (S²ⁿ⁺¹)^ι → BTₙ = (CPⁿ)^ι` be
its `n`-th finite model (`TauCeti.ComplexProjectiveSpace.torusModelPrincipalBundle`), on which `T`
acts on the right by `x · t = t⁻¹ • x`. A continuous character `χ : T → U(1)` gives the complex
line bundle `ETₙ ×_χ ℂ` over `(CPⁿ)^ι`, the Borel construction of the weight line `ℂ_χ` over a
point, and with it the class `c₁(ETₙ ×_χ ℂ) ∈ H²((CPⁿ)^ι; ℤ)`
(`TauCeti.PrincipalBundle.characterFirstChernClass`). This file computes these classes in terms of
the first Chern class

`c = c₁(S²ⁿ⁺¹ ×_{U(1)} ℂ) ∈ H²(CPⁿ; ℤ)`

of the line of the Hopf bundle (`TauCeti.ComplexProjectiveSpace.hopfLineFirstChernClass`), on which
`U(1)` acts on the right by scalar multiplication, `v · u = u • v`. This line is the tautological
line `O(-1)`, by `[v, w] ↦ w v`; that identification is not formalized here. Write
`pᵢ : (CPⁿ)^ι → CPⁿ` for the projections and `χᵢ(t) = tᵢ` for the coordinate characters
(`TauCeti.ComplexProjectiveSpace.torusCoordinate`).

The `i`-th coordinate of a point of `ETₙ` is a point of the Hopf sphere over the `i`-th coordinate
of its image, and `(x · t)ᵢ = tᵢ⁻¹ • xᵢ = xᵢ · χᵢ(t)⁻¹`. So the coordinate map identifies
`ETₙ ×_{χᵢ⁻¹} U(1)` with the pullback `pᵢ^* S²ⁿ⁺¹` of the Hopf bundle, and

`c₁(ETₙ ×_{χᵢ⁻¹} ℂ) = pᵢ^* c`, `c₁(ETₙ ×_{χᵢ} ℂ) = -pᵢ^* c`

(`TauCeti.ComplexProjectiveSpace.characterFirstChernClass_torusModel_inv_torusCoordinate`,
`TauCeti.ComplexProjectiveSpace.characterFirstChernClass_torusModel_torusCoordinate`). Since the
class of the line of a character is additive in the character, the character
`t ↦ ∏ᵢ tᵢ ^ aᵢ` of weight `a ∈ ℤ^ι` has the line of class

`c₁(ETₙ ×_{∏ χᵢ ^ aᵢ} ℂ) = -∑ᵢ aᵢ pᵢ^* c`

(`TauCeti.ComplexProjectiveSpace.characterFirstChernClass_torusModel_prod_zpow`). The sign comes
from the convention `x · t = t⁻¹ • x` for the right action of `T` on `ETₙ`, under which the lines
`ETₙ ×_{χᵢ} ℂ` of the coordinate characters are the lines `pᵢ^* O(1)`, dual to the pulled back
tautological lines; for the right action `x · t = t • x` by scalars they would be the tautological
lines themselves. For instance, for the circle (`ι` a point) the line of the character `z ↦ z²`
has class `-2c`, and on the two-torus the character `(z₁, z₂) ↦ z₁ z₂` has class `-p₁^* c - p₂^* c`.

The finite models are compatible: the inclusion `ETₙ → ETₙ₊₁` is equivariant over the
coordinatewise inclusion `(CPⁿ)^ι → (CPⁿ⁺¹)^ι`, so for every character the class on the `n`-th
model is the pullback of the class on the next one
(`TauCeti.ComplexProjectiveSpace.characterFirstChernClass_torusModel_eq_map_inclusion`).

## Main definitions

* `TauCeti.ComplexProjectiveSpace.torusCoordinate i`: the coordinate character `t ↦ tᵢ` of the
  torus `(S¹)^ι`.
* `TauCeti.ComplexProjectiveSpace.hopfLineFirstChernClass n`: the first Chern class of the line of
  the Hopf bundle `S²ⁿ⁺¹ → CPⁿ`.

## Main results

* `TauCeti.ComplexProjectiveSpace.characterFirstChernClass_torusModel_inv_torusCoordinate`: the
  line of `χᵢ⁻¹` on `ETₙ` has class `pᵢ^* c`.
* `TauCeti.ComplexProjectiveSpace.characterFirstChernClass_torusModel_torusCoordinate`: the line of
  `χᵢ` on `ETₙ` has class `-pᵢ^* c`.
* `TauCeti.ComplexProjectiveSpace.characterFirstChernClass_torusModel_prod_zpow`: the line of the
  character of weight `a` has class `-∑ᵢ aᵢ pᵢ^* c`.
* `TauCeti.ComplexProjectiveSpace.characterFirstChernClass_torusModel_eq_map_inclusion`: the
  classes are compatible with the inclusions of the finite models.

## References

* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §2 (equivariant Euler classes of weight lines).
* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 17, §3 (first Chern classes of line bundles).
-/

public section

noncomputable section

open Bundle Metric Module MulOpposite

namespace TauCeti.ComplexProjectiveSpace

variable {ι : Type} {n : ℕ}

/-- The **coordinate character** `t ↦ tᵢ` of the torus `(S¹)^ι`. -/
def torusCoordinate (i : ι) : (ι → sphere (0 : ℂ) 1) →ₜ* Circle where
  toFun t := t i
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_apply i

@[simp]
theorem torusCoordinate_apply (i : ι) (t : ι → sphere (0 : ℂ) 1) : torusCoordinate i t = t i :=
  (rfl)

variable (n) in
/-- The **first Chern class of the Hopf line**: the class `c₁(S²ⁿ⁺¹ ×_{U(1)} ℂ) ∈ H²(CPⁿ; ℤ)` of
the line associated with the Hopf bundle, on which `U(1)` acts on the right by scalar
multiplication. -/
def hopfLineFirstChernClass :
    (TopCat.of (ComplexProjectiveSpace n)).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 :=
  lineFirstChernClass ℂ (AssociatedBundle Circle (MapFiber (mk n)) ℂ) (finrank_self ℂ)

variable (n) in
/-- The first Chern class of the Hopf line is that of the line associated with the Hopf bundle. -/
theorem hopfLineFirstChernClass_def :
    hopfLineFirstChernClass n =
      lineFirstChernClass ℂ (AssociatedBundle Circle (MapFiber (mk n)) ℂ) (finrank_self ℂ) :=
  (rfl)

variable (n) in
/-- The first Chern class of the Hopf line is the class of the line of the identity character of
the Hopf bundle. -/
theorem characterFirstChernClass_hopf_id :
    PrincipalBundle.characterFirstChernClass (MapFiber (mk n)) (ContinuousMonoidHom.id Circle) =
      hopfLineFirstChernClass n :=
  PrincipalBundle.characterFirstChernClass_id _

/-- The `i`-th coordinate of a point of the fibre of the finite torus model over `b`, a point of
the fibre of the Hopf bundle over `b i`. -/
def torusModelCoord (i : ι) (b : ι → ComplexProjectiveSpace n)
    (x : MapFiber (torusModelProj ι n) b) : MapFiber (mk n) (b i) :=
  ⟨(LeftToRightAction.equiv _ _).symm x.val i, (torusModelProj_apply x.val i).symm.trans
    (congrFun x.property i)⟩

@[simp]
theorem coe_torusModelCoord (i : ι) (b : ι → ComplexProjectiveSpace n)
    (x : MapFiber (torusModelProj ι n) b) :
    (torusModelCoord i b x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) =
      (LeftToRightAction.equiv _ _).symm x.val i :=
  (rfl)

/-- The coordinate map turns the right action of the torus into the right action of `U(1)` on the
Hopf sphere through the inverse coordinate character: `(x · t)ᵢ = tᵢ⁻¹ • xᵢ = xᵢ · χᵢ(t)⁻¹`. -/
theorem torusModelCoord_op_smul (i : ι) (b : ι → ComplexProjectiveSpace n)
    (x : MapFiber (torusModelProj ι n) b) (t : ι → sphere (0 : ℂ) 1) :
    torusModelCoord i b (op t • x) = op ((torusCoordinate i)⁻¹ t) • torusModelCoord i b x := by
  apply Subtype.ext
  rw [MapFiber.coe_smul, hopfRightAction_op_smul, coe_torusModelCoord, coe_torusModelCoord,
    coe_torusModelFiberAction_smul, LeftToRightAction.equiv_symm_op_smul]
  -- Both sides are `(t i)⁻¹ • xᵢ`: on the left through the action of `sphere (0 : ℂ) 1`, on the
  -- right through the action of `Circle`, which is that action read through the definitional
  -- equality of `Circle` with `sphere (0 : ℂ) 1` (as in `hopfRightAction`).
  rfl

variable [Finite ι]

/-- The coordinate map is continuous on total spaces, as a map to the pullback of the Hopf bundle
along the `i`-th projection. -/
theorem continuous_torusModelCoord (i : ι) :
    Continuous fun x : TotalSpace (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) ↦
      TotalSpace.mk' Circle (E := ⇑(ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n)
        i) *ᵖ (MapFiber (mk n))) x.proj (torusModelCoord i x.proj x.snd) :=
  (inducing_pullbackTotalSpaceEmbedding _ _ _).continuous_iff.2
    (continuous_prodMk.2 ⟨FiberBundle.continuous_proj _ _, continuous_induced_rng.2 <|
      (continuous_apply i).comp (LeftToRightAction.continuous_equiv_symm.comp
        (continuous_induced_dom (f := fun x : TotalSpace (ι → sphere (0 : ℂ) 1)
          (MapFiber (torusModelProj ι n)) ↦ x.snd.val)))⟩)

/-- **The line of an inverse coordinate character.** On the finite torus model
`(S²ⁿ⁺¹)^ι → (CPⁿ)^ι`, the line of the character `t ↦ tᵢ⁻¹` is the pullback of the Hopf line along
the `i`-th projection, so its first Chern class is `pᵢ^* c`. -/
theorem characterFirstChernClass_torusModel_inv_torusCoordinate (i : ι) :
    PrincipalBundle.characterFirstChernClass (MapFiber (torusModelProj ι n))
        (torusCoordinate i)⁻¹ =
      TopCat.singularCohomologyMap
        (TopCat.ofHom (ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i)) 2
        (hopfLineFirstChernClass n) := by
  have := nonempty_fiber_of_nonempty Circle (MapFiber (mk n))
  rw [PrincipalBundle.characterFirstChernClass_eq_of_equivariant _
      (⇑(ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i) *ᵖ (MapFiber (mk n)))
      (torusCoordinate i)⁻¹ (torusModelCoord i) (torusModelCoord_op_smul i)
      (continuous_torusModelCoord i),
    ← PrincipalBundle.characterFirstChernClass_id,
    PrincipalBundle.characterFirstChernClass_pullback, characterFirstChernClass_hopf_id]

/-- **The line of a coordinate character.** On the finite torus model `(S²ⁿ⁺¹)^ι → (CPⁿ)^ι`, the
line of the coordinate character `t ↦ tᵢ` has first Chern class `-pᵢ^* c`, minus the pullback of the
first Chern class of the Hopf line along the `i`-th projection. -/
theorem characterFirstChernClass_torusModel_torusCoordinate (i : ι) :
    PrincipalBundle.characterFirstChernClass (MapFiber (torusModelProj ι n)) (torusCoordinate i) =
      -TopCat.singularCohomologyMap
        (TopCat.ofHom (ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i)) 2
        (hopfLineFirstChernClass n) := by
  rw [← characterFirstChernClass_torusModel_inv_torusCoordinate,
    PrincipalBundle.characterFirstChernClass_inv, neg_neg]

/-- **The line of a weight.** On the finite torus model `(S²ⁿ⁺¹)^ι → (CPⁿ)^ι`, the line of the
character `t ↦ ∏ᵢ tᵢ ^ aᵢ` of weight `a ∈ ℤ^ι` has first Chern class `-∑ᵢ aᵢ pᵢ^* c`. -/
theorem characterFirstChernClass_torusModel_prod_zpow [Fintype ι] (a : ι → ℤ) :
    PrincipalBundle.characterFirstChernClass (MapFiber (torusModelProj ι n))
        (∏ i, torusCoordinate i ^ a i) =
      -∑ i, a i • TopCat.singularCohomologyMap
        (TopCat.ofHom (ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i)) 2
        (hopfLineFirstChernClass n) := by
  simp [PrincipalBundle.characterFirstChernClass_prod,
    characterFirstChernClass_torusModel_torusCoordinate]

/-- **The finite models are compatible.** For every character `χ` of the torus, the class of the
line of `χ` on the model `(S²ⁿ⁺¹)^ι → (CPⁿ)^ι` is the pullback, along the coordinatewise inclusion
`(CPⁿ)^ι → (CPⁿ⁺¹)^ι`, of the class of the line of `χ` on the next model. -/
theorem characterFirstChernClass_torusModel_eq_map_inclusion
    (χ : (ι → sphere (0 : ℂ) 1) →ₜ* Circle) :
    PrincipalBundle.characterFirstChernClass (MapFiber (torusModelProj ι n)) χ =
      TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.piMap fun _ : ι ↦ inclusion n)) 2
        (PrincipalBundle.characterFirstChernClass (MapFiber (torusModelProj ι (n + 1))) χ) := by
  have := nonempty_fiber_of_nonempty (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι (n + 1)))
  -- Instance search does not find the fibre topologies of this pullback in their `∀ b` form,
  -- although it finds each of them.
  let : ∀ b, TopologicalSpace ((⇑(ContinuousMap.piMap fun _ : ι ↦ inclusion n) *ᵖ
    (MapFiber (torusModelProj ι (n + 1)))) b) := fun _ ↦ inferInstance
  have h := PrincipalBundle.characterFirstChernClass_comp_of_equivariant _
    (⇑(ContinuousMap.piMap fun _ : ι ↦ inclusion n) *ᵖ (MapFiber (torusModelProj ι (n + 1))))
    (ContinuousMonoidHom.id _) χ torusModelInclusionFiber
    (fun b x t ↦ torusModelInclusionFiber_op_smul b x t)
    ((inducing_pullbackTotalSpaceEmbedding _ _ _).continuous_iff.2
      (continuous_prodMk.2 ⟨FiberBundle.continuous_proj _ _, continuous_torusModelInclusionFiber⟩))
  rwa [show χ.comp (ContinuousMonoidHom.id _) = χ from ContinuousMonoidHom.ext fun _ ↦ rfl,
    PrincipalBundle.characterFirstChernClass_pullback] at h

end TauCeti.ComplexProjectiveSpace
