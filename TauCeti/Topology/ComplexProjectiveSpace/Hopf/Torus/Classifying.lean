/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Torus.Character
public import TauCeti.Topology.FiberBundle.Principal.Connectivity
public import TauCeti.Topology.FiberBundle.Principal.MilnorJoin.Bundle
public import TauCeti.Topology.FiberBundle.Principal.MilnorJoin.FiniteCoordinates
import TauCeti.Topology.FiberBundle.Principal.MilnorJoin.WeakContractibility

/-!
# The finite torus models in Milnor's classifying space

Let `T = (S¹)^ι` be the torus of a finite type `ι`, and let `ETₙ = (S²ⁿ⁺¹)^ι → (CPⁿ)^ι` be its
`n`-th finite model (`TauCeti.ComplexProjectiveSpace.torusModelPrincipalBundle`), on which `T` acts
on the right by `x · t = t • x`. This file maps the finite models to Milnor's universal bundle
`ET → BT`, the infinite join of copies of `T` and its orbit space.

For `α : ι → {0, …, n}`, the function `x ↦ ∏ᵢ |(xᵢ)_{αᵢ}|²` on `ETₙ` is invariant under `T`, and
these functions sum to `∏ᵢ ‖xᵢ‖² = 1`. Where the function of index `α` is positive, the
directions `((xᵢ)_{αᵢ} / |(xᵢ)_{αᵢ}|)ᵢ`, the fibre coordinate of the chart
`TauCeti.ComplexProjectiveSpace.torusModelTrivialization α`, form an equivariant map to `T`. These
are the weights and labels of an equivariant map `ETₙ → ET`
(`TauCeti.ComplexProjectiveSpace.torusModelToMilnor`, with coordinates
`TauCeti.ComplexProjectiveSpace.exists_equiv_weight_label_torusModelToMilnor`), which covers a map
`(CPⁿ)^ι → BT` (`TauCeti.ComplexProjectiveSpace.torusModelClassifyingMap`).

Since `ETₙ` is `2n`-connected and `ET` is contractible, the map `(CPⁿ)^ι → BT` is
`(2n + 1)`-connected (`TauCeti.ComplexProjectiveSpace.isNConnected_torusModelClassifyingMap`): the
finite models approximate Milnor's classifying space. The line `ET ×_χ ℂ` of a character `χ` pulls
back to `ETₙ ×_χ ℂ`, so its first Chern class restricts to that of the finite model
(`TauCeti.ComplexProjectiveSpace.characterFirstChernClass_torusModel_eq_map_classifyingMap`).

## References

* J. Milnor, *Construction of universal bundles, II*, Ann. of Math. (2) 63 (1956), 430–436, §3.
* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §2.
-/

public section

noncomputable section

open Bundle Metric MulOpposite Set Topology

universe u

namespace TauCeti.ComplexProjectiveSpace

/-- The total space `(S²ⁿ⁺¹)^ι` of the finite torus model. -/
local notation "ET" ι:max n:max => ι → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1

variable {ι : Type u} {n : ℕ}

/-- The scalar multiplication of `TauCeti.ComplexProjectiveSpace.torusModelRightAction`, found
directly: the search otherwise first looks for actions of the opposite torus on every factor. -/
local instance torusModelRightSMul : SMul (ι → sphere (0 : ℂ) 1)ᵐᵒᵖ (ET ι n) :=
  (torusModelRightAction ι n).toSMul

/-! ### The equivariant map of total spaces -/

section Weight

variable [Fintype ι]

/-- The weight `∏ᵢ |(xᵢ)_{αᵢ}|²` of a point `x` of the finite torus model. -/
private def modelWeight (α : ι → Fin (n + 1)) : C(ET ι n, ℝ) where
  toFun x := ∏ i, ‖(x i : EuclideanSpace ℂ (Fin (n + 1))) (α i)‖ ^ 2
  continuous_toFun := by fun_prop

private theorem modelWeight_apply (α : ι → Fin (n + 1)) (x : ET ι n) :
    modelWeight α x = ∏ i, ‖(x i : EuclideanSpace ℂ (Fin (n + 1))) (α i)‖ ^ 2 := rfl

private theorem modelWeight_nonneg (α : ι → Fin (n + 1)) (x : ET ι n) : 0 ≤ modelWeight α x :=
  Finset.prod_nonneg fun _ _ ↦ sq_nonneg _

private theorem sum_modelWeight [DecidableEq ι] (x : ET ι n) : ∑ α, modelWeight α x = 1 := by
  simp only [modelWeight_apply]
  rw [← Fintype.prod_sum fun i j ↦ ‖(x i : EuclideanSpace ℂ (Fin (n + 1))) j‖ ^ 2]
  exact Finset.prod_eq_one fun i _ ↦ by
    rw [← EuclideanSpace.norm_sq_eq, norm_eq_of_mem_sphere, one_pow]

private theorem modelWeight_op_smul (α : ι → Fin (n + 1)) (t : ι → sphere (0 : ℂ) 1)
    (x : ET ι n) : modelWeight α (op t • x) = modelWeight α x := by
  simp [modelWeight_apply, torusModelRightAction_op_smul]

/-- Where the weight of index `α` is positive, the point lies over the chart of index `α`. -/
private theorem torusModelProj_mem_of_modelWeight_pos {α : ι → Fin (n + 1)} {x : ET ι n}
    (hx : 0 < modelWeight α x) : torusModelProj ι n x ∈ torusModelBaseSet n α := by
  rw [mem_torusModelBaseSet_iff]
  intro i
  rw [torusModelProj_apply, mk_mem_affineOpen_iff]
  intro h
  exact hx.ne' (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h]))

end Weight

section Finite

variable [Finite ι]

/-- An enumeration of the charts of the finite torus model. -/
private def chartEquiv (ι : Type u) [Finite ι] (n : ℕ) :
    Fin (Nat.card (ι → Fin (n + 1))) ≃ (ι → Fin (n + 1)) :=
  (Finite.equivFin _).symm

variable (ι n) in
/-- **The map from the finite torus model to Milnor's universal bundle.** The point
`x ∈ (S²ⁿ⁺¹)^ι` goes to the point of the infinite join of copies of the torus whose weights are the
products `∏ᵢ |(xᵢ)_{αᵢ}|²`, for the finitely many `α : ι → {0, …, n}` in some order, with labels the
directions `((xᵢ)_{αᵢ} / |(xᵢ)_{αᵢ}|)ᵢ`. -/
def torusModelToMilnor : C(ET ι n, MilnorTotalSpace (ι → sphere (0 : ℂ) 1)) :=
  letI := Fintype.ofFinite ι
  letI := Classical.decEq ι
  MilnorTotalSpace.ofFinCoord (fun j ↦ modelWeight (chartEquiv ι n j))
    (fun j x ↦ (torusModelTrivialization (chartEquiv ι n j) x).2)
    (fun _ ↦ modelWeight_nonneg _)
    (fun x ↦ ((chartEquiv ι n).sum_comp fun α ↦ modelWeight α x).trans (sum_modelWeight x))
    fun j ↦ (continuous_snd.comp_continuousOn
      (torusModelTrivialization (chartEquiv ι n j)).continuousOn_toFun).mono fun x hx ↦ by
        rw [Trivialization.source_eq, torusModelTrivialization_baseSet]
        exact torusModelProj_mem_of_modelWeight_pos hx

/-- The map from the finite torus model to Milnor's universal bundle is equivariant. -/
@[simp]
theorem torusModelToMilnor_op_smul (t : ι → sphere (0 : ℂ) 1) (x : ET ι n) :
    torusModelToMilnor ι n (op t • x) = op t • torusModelToMilnor ι n x :=
  letI := Fintype.ofFinite ι
  MilnorTotalSpace.ofFinCoord_op_smul _ _ _ _ _ (fun _ ↦ modelWeight_op_smul _)
    (fun j t x hx ↦ torusModelTrivialization_snd_op_smul _ (by
      rw [torusModelTrivialization_baseSet]
      exact torusModelProj_mem_of_modelWeight_pos hx) t) t x

end Finite

variable (ι n) in
/-- **The coordinates of the map to Milnor's universal bundle**: for some enumeration `e` of the
charts `α : ι → {0, …, n}` of the finite torus model, the weight of
`TauCeti.ComplexProjectiveSpace.torusModelToMilnor` at the index `j` is `∏ᵢ |(xᵢ)_{(e j)ᵢ}|²`,
and where this is positive its label is the fibre coordinate of the chart of index `e j`. -/
theorem exists_equiv_weight_label_torusModelToMilnor [Fintype ι] :
    ∃ e : Fin (Nat.card (ι → Fin (n + 1))) ≃ (ι → Fin (n + 1)),
      (∀ (j : Fin (Nat.card (ι → Fin (n + 1)))) (x : ET ι n),
        MilnorTotalSpace.weight j (torusModelToMilnor ι n x) =
          ∏ i, ‖(x i : EuclideanSpace ℂ (Fin (n + 1))) (e j i)‖ ^ 2) ∧
      ∀ (j : Fin (Nat.card (ι → Fin (n + 1)))) (x : ET ι n),
        0 < MilnorTotalSpace.weight j (torusModelToMilnor ι n x) →
          MilnorTotalSpace.label j (torusModelToMilnor ι n x) =
            (torusModelTrivialization (e j) x).2 := by
  refine ⟨chartEquiv ι n, fun j x ↦ ?_, fun j x hx ↦ ?_⟩
  · refine (MilnorTotalSpace.weight_ofFinCoord _ _ _ _ _ j x).trans ?_
    convert modelWeight_apply (chartEquiv ι n j) x
  · exact MilnorTotalSpace.label_ofFinCoord _ _ _ _ _
      (hx.trans_eq (MilnorTotalSpace.weight_ofFinCoord _ _ _ _ _ j x))

variable [Finite ι]

/-- The weights of the map to Milnor's universal bundle vanish at the indices at least the number
of charts of the finite torus model. -/
theorem weight_torusModelToMilnor_of_le {i : ℕ} (hi : Nat.card (ι → Fin (n + 1)) ≤ i)
    (x : ET ι n) : MilnorTotalSpace.weight i (torusModelToMilnor ι n x) = 0 :=
  MilnorTotalSpace.weight_ofFinCoord_of_le _ _ _ _ _ hi x

/-! ### The classifying map -/

variable (ι n) in
/-- The composite `(S²ⁿ⁺¹)^ι → ET → BT`. -/
private def torusModelToMilnorClassifyingSpace :
    C(ET ι n, MilnorClassifyingSpace (ι → sphere (0 : ℂ) 1)) :=
  ⟨fun x ↦ milnorClassifyingSpaceProj _ (torusModelToMilnor ι n x), by fun_prop⟩

/-- The composite `(S²ⁿ⁺¹)^ι → ET → BT` is constant on the orbits of the torus. -/
private theorem factorsThrough_torusModelToMilnorClassifyingSpace :
    Function.FactorsThrough (torusModelToMilnorClassifyingSpace ι n) (torusModelProj ι n) := by
  intro x y h
  obtain ⟨t, rfl⟩ := (torusModelProj_eq_torusModelProj_iff x y).1 h
  exact ((congrArg _ (torusModelToMilnor_op_smul t x)).trans
    (milnorClassifyingSpaceProj_smul _ _)).symm

variable (ι n) in
/-- **The classifying map of the finite torus model**, `(CPⁿ)^ι → BT`: the map to Milnor's
classifying space of the torus covered by `TauCeti.ComplexProjectiveSpace.torusModelToMilnor`. -/
def torusModelClassifyingMap :
    C(ι → ComplexProjectiveSpace n, MilnorClassifyingSpace (ι → sphere (0 : ℂ) 1)) :=
  Topology.IsQuotientMap.lift (f := ⟨torusModelProj ι n, continuous_torusModelProj ι n⟩)
    (isOpenQuotientMap_torusModelProj ι n).isQuotientMap (torusModelToMilnorClassifyingSpace ι n)
    factorsThrough_torusModelToMilnorClassifyingSpace

/-- The classifying map sends the image of `x ∈ (S²ⁿ⁺¹)^ι` to the image of its class in Milnor's
universal bundle. -/
@[simp]
theorem torusModelClassifyingMap_torusModelProj (x : ET ι n) :
    torusModelClassifyingMap ι n (torusModelProj ι n x) =
      milnorClassifyingSpaceProj _ (torusModelToMilnor ι n x) :=
  DFunLike.congr_fun (Topology.IsQuotientMap.lift_comp
    (f := ⟨torusModelProj ι n, continuous_torusModelProj ι n⟩)
    (isOpenQuotientMap_torusModelProj ι n).isQuotientMap (torusModelToMilnorClassifyingSpace ι n)
    factorsThrough_torusModelToMilnorClassifyingSpace) x

variable (ι n) in
/-- The map of `TauCeti.ComplexProjectiveSpace.torusModelToMilnor`, read on the total spaces of the
fibres. -/
private def torusModelBundleMap
    (x : TotalSpace (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n))) :
    TotalSpace (ι → sphere (0 : ℂ) 1) (MilnorBundleFiber (ι → sphere (0 : ℂ) 1)) :=
  (MilnorBundleFiber.totalSpaceHomeomorph _).symm (torusModelToMilnor ι n x.snd.val)

private theorem continuous_torusModelBundleMap : Continuous (torusModelBundleMap ι n) :=
  (MilnorBundleFiber.totalSpaceHomeomorph _).symm.continuous.comp
    ((torusModelToMilnor ι n).continuous.comp ((MapFiber.totalSpaceHomeomorph
      (ι → sphere (0 : ℂ) 1) (torusModelProj ι n)).continuous.congr
        fun x ↦ MapFiber.totalSpaceHomeomorph_apply x))

private theorem torusModelBundleMap_op_smul (t : ι → sphere (0 : ℂ) 1)
    (x : TotalSpace (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n))) :
    torusModelBundleMap ι n (op t • x) = op t • torusModelBundleMap ι n x := by
  rw [torusModelBundleMap, torusModelBundleMap, MilnorBundleFiber.coe_totalSpaceHomeomorph_symm,
    ← MilnorBundleFiber.totalSpaceEquiv_symm_smul, ← torusModelToMilnor_op_smul]
  exact congrArg (fun y ↦ (MilnorBundleFiber.totalSpaceEquiv _).symm (torusModelToMilnor ι n y))
    (coe_torusModelFiberAction_smul (op t) x.snd)

private theorem torusModelBundleMap_proj
    (x : TotalSpace (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n))) :
    (torusModelBundleMap ι n x).proj = torusModelClassifyingMap ι n x.proj := by
  obtain ⟨b, x, rfl⟩ := x
  rw [torusModelClassifyingMap_torusModelProj, torusModelBundleMap,
    MilnorBundleFiber.coe_totalSpaceHomeomorph_symm, ← MilnorBundleFiber.proj_totalSpaceEquiv_apply,
    Equiv.apply_symm_apply]

variable (ι n) in
/-- **The finite torus models approximate Milnor's classifying space**: the classifying map
`(CPⁿ)^ι → BT` is `(2n + 1)`-connected, since `(S²ⁿ⁺¹)^ι` is `2n`-connected and Milnor's `ET` is
contractible. -/
theorem isNConnected_torusModelClassifyingMap :
    (torusModelClassifyingMap ι n).IsNConnected (2 * n + 1) := by
  let h := MapFiber.totalSpaceHomeomorph (ι → sphere (0 : ℂ) 1) (torusModelProj ι n)
  let h' := MilnorBundleFiber.totalSpaceHomeomorph (ι → sphere (0 : ℂ) 1)
  have : Nonempty (ι → ComplexProjectiveSpace n) :=
    ⟨fun _ ↦ mk n ⟨_, (NormedSpace.sphere_nonempty.2 zero_le_one).some_mem⟩⟩
  refine PrincipalBundle.isNConnected_of_equivariant continuous_torusModelBundleMap
    torusModelBundleMap_op_smul torusModelBundleMap_proj (fun x k hk ↦ ?_) fun x k ↦
      (HomotopyGroup.homeomorphEquiv h' x).subsingleton
  have := subsingleton_homotopyGroup_torusModel_of_lt (N := Fin k) (by simpa using hk) (h x)
  exact (HomotopyGroup.homeomorphEquiv h x).subsingleton

/-- **The line of a character on Milnor's universal bundle restricts to its line on the finite
models**: for every character `χ` of the torus, `c₁(ETₙ ×_χ ℂ)` is the pullback of `c₁(ET ×_χ ℂ)`
along the classifying map `(CPⁿ)^ι → BT`. -/
theorem characterFirstChernClass_torusModel_eq_map_classifyingMap {ι : Type} [Finite ι]
    (χ : (ι → sphere (0 : ℂ) 1) →ₜ* Circle) :
    PrincipalBundle.characterFirstChernClass (MapFiber (torusModelProj ι n)) χ =
      TopCat.singularCohomologyMap (TopCat.ofHom (torusModelClassifyingMap ι n)) 2
        (PrincipalBundle.characterFirstChernClass
          (MilnorBundleFiber (ι → sphere (0 : ℂ) 1)) χ) :=
  PrincipalBundle.characterFirstChernClass_eq_singularCohomologyMap_of_equivariant _ _ χ _
    continuous_torusModelBundleMap torusModelBundleMap_op_smul torusModelBundleMap_proj

end TauCeti.ComplexProjectiveSpace
