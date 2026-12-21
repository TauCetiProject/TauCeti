/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.PiTensorProduct.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.TrivialF2.GradedAlgebra
public import TauCeti.RepresentationTheory.Tensor.Induction.PiResolution
public import TauCeti.RepresentationTheory.Tensor.Induction.TrivialF2.Basic

/-!
# Products of norm classes with trivial `𝔽₂` coefficients

Let `(W i)_{i : Fin k}` be compact open subgroups of finite index in a topological group `H`, and
let `A i` be smooth discrete `W i`-representations killed by `2`. A family of equivariant maps
`f i : Ind⊗_{W i}^H A i → 𝔽₂` multiplies to a map `⨂ i, Ind⊗_{W i}^H A i → 𝔽₂`,
`⊗ i, y i ↦ ∏ i, f i (y i)` (`TauCeti.smoothPiTensorProductTrivialF2Mul`). Pushed forward along
this product, the class of the tensor `⨂ i, (z i ⊗ ⋯ ⊗ z i)` of the diagonal tensors of cocycles
`z i` in the tensor product of the tensor-induced resolutions is the product, in the total
cohomology algebra `TauCeti.gradedCohomF2 H`, of the pushed-forward norm classes
`TauCeti.smoothTensorInducedDiagonalClass` of the `z i`
(`TauCeti.of_coeffMap_smoothPiTensorProductTrivialF2Mul_gradedCohomologyClass`).

The proof is an induction on `k`: the class of a tensor over `Fin (k + 1)` splits off its first
factor as a cup product
(`TauCeti.gradedCohomologyClass_smoothTensorInducedPiResolutionContraction_tprod_tprod_const`), and
the product map turns the prepending pairing into the multiplication of `𝔽₂`
(`TauCeti.smoothPiTensorProductTrivialF2Mul_hom_hom_consPairing`).

This is the step of the double-coset formula for Evens' norm at which the restricted norm, already
written as a class in the tensor product of the tensor-induced resolutions of the Mackey subgroups,
becomes a cup product of norms from those subgroups.

## Main definitions

* `TauCeti.piTensorProductTrivialF2Mul`: the `ZMod 2`-valued product of a family of maps.
* `TauCeti.smoothPiTensorProductTrivialF2Mul`: the same product as a morphism of smooth discrete
  representations to the trivial `𝔽₂` coefficients.

## Main results

* `TauCeti.smoothPiTensorProductTrivialF2Mul_hom_hom_consPairing`: the product map carries the
  prepending pairing to the multiplication of `𝔽₂`.
* `TauCeti.of_coeffMap_smoothPiTensorProductTrivialF2Mul_gradedCohomologyClass`: the pushed-forward
  class of a tensor of diagonal tensors is the product of the pushed-forward norm classes.

## References

* L. Evens, *A generalization of the transfer map in the cohomology of groups*, Trans. Amer.
  Math. Soc. **108** (1963), §6, Proposition 2.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u

-- Instance search would pick `AddCommGroup.toIntModule`, which is not the module structure that
-- the tensor products of discrete representations are formed with.
attribute [local instance 1100] DiscreteRep.module

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

section Mul

variable {ι : Type} [Fintype ι] {X : ι → DiscreteRep.{0, u, u} ℤ H}
  (f : ∀ i, (toSmoothDiscrete ℤ H).obj (X i) ⟶ ⟨trivialF2 H, isSmoothDiscrete_trivialF2 H⟩)

/-- The `ZMod 2`-valued `ℤ`-linear map underlying `f i`. -/
private noncomputable def trivialF2ValueLinearMap (i : ι) : (X i).V →ₗ[ℤ] ZMod 2 where
  toFun x := trivialF2Equiv H ((f i).hom.hom x)
  map_add' x y := (congrArg (trivialF2Equiv H) (map_add (f i).hom.hom x y)).trans (map_add _ _ _)
  map_smul' r x := by
    refine (congrArg (trivialF2Equiv H) ((congrArg (f i).hom.hom (int_smul_eq_zsmul _ r x)).trans
      (map_zsmul (f i).hom.hom r x))).trans ?_
    exact (map_zsmul _ r _).trans (int_smul_eq_zsmul _ r _).symm

/-- **The product of `𝔽₂`-valued maps**, `⊗ i, y i ↦ ∏ i, f i (y i)`, as a `ZMod 2`-valued
linear map on the tensor product. -/
noncomputable def piTensorProductTrivialF2Mul : (⨂[ℤ] i, (X i).V) →ₗ[ℤ] ZMod 2 :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℤ ι (ZMod 2)).compLinearMap
    (trivialF2ValueLinearMap f))

omit [IsTopologicalGroup H] in
/-- On a pure tensor, the product of `𝔽₂`-valued maps multiplies their values. -/
@[simp]
theorem piTensorProductTrivialF2Mul_tprod (x : ∀ i, (X i).V) :
    piTensorProductTrivialF2Mul f (PiTensorProduct.tprod ℤ x) =
      ∏ i, trivialF2Equiv H ((f i).hom.hom (x i)) := by
  simp only [piTensorProductTrivialF2Mul, PiTensorProduct.lift.tprod,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]
  rfl

omit [IsTopologicalGroup H] in
/-- The product of `𝔽₂`-valued maps is invariant: each `f i` is equivariant and the action on
`𝔽₂` is trivial. -/
private theorem piTensorProductTrivialF2Mul_ρ (g : H) (z : ⨂[ℤ] i, (X i).V) :
    piTensorProductTrivialF2Mul f ((DiscreteRep.piTensorProduct X).ρ g z) =
      piTensorProductTrivialF2Mul f z := by
  have h : piTensorProductTrivialF2Mul f ∘ₗ PiTensorProduct.map (fun i ↦ (X i).ρ g) =
      piTensorProductTrivialF2Mul f := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun x ↦ ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, PiTensorProduct.map_tprod,
      piTensorProductTrivialF2Mul_tprod]
    refine Finset.prod_congr rfl fun i _ ↦ congrArg (trivialF2Equiv H) ?_
    exact (TopRep.hom_comm_apply (f i).hom g (x i)).trans (trivialF2_ρ_apply_apply H g _)
  exact (congrArg _ (DiscreteRep.piTensorProduct_ρ_apply X g z)).trans (LinearMap.congr_fun h z)

/-- The product of `𝔽₂`-valued maps as an equivariant map to the trivial `𝔽₂` coefficients. -/
private noncomputable def discretePiTensorProductTrivialF2Mul :
    DiscreteRep.piTensorProduct X ⟶ DiscreteRep.trivialF2 H :=
  letI : Module ℤ (DiscreteRep.trivialF2 H).V := (DiscreteRep.trivialF2 H).module
  (((trivialF2Equiv H).symm.toIntLinearEquiv (modM := AddCommGroup.toIntModule (ZMod 2))
    (modM₂ := (DiscreteRep.trivialF2 H).module)).toLinearMap ∘ₗ
      piTensorProductTrivialF2Mul f).intertwiningMap_of_isIntertwiningMap _ _
    fun g z ↦ by
      have hρ : ∀ y, (DiscreteRep.trivialF2 H).ρ g y = y := trivialF2_ρ_apply_apply H g
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hρ]
      exact congrArg _ (piTensorProductTrivialF2Mul_ρ f g z)

/-- **The product of `𝔽₂`-valued maps** `⊗ i, y i ↦ ∏ i, f i (y i)`, as a morphism of smooth
discrete representations from the tensor product to the trivial `𝔽₂` coefficients. Its values are
given by `TauCeti.trivialF2Equiv_smoothPiTensorProductTrivialF2Mul_hom_hom_apply`. -/
noncomputable def smoothPiTensorProductTrivialF2Mul :
    (toSmoothDiscrete ℤ H).obj (DiscreteRep.piTensorProduct X) ⟶
      ⟨trivialF2 H, isSmoothDiscrete_trivialF2 H⟩ :=
  (toSmoothDiscrete ℤ H).map (discretePiTensorProductTrivialF2Mul f)

/-- The underlying value in `ZMod 2` of the product morphism is the product map. -/
theorem trivialF2Equiv_smoothPiTensorProductTrivialF2Mul_hom_hom_apply (z : ⨂[ℤ] i, (X i).V) :
    trivialF2Equiv H ((smoothPiTensorProductTrivialF2Mul f).hom.hom z) =
      piTensorProductTrivialF2Mul f z :=
  (trivialF2Equiv H).apply_symm_apply _

end Mul

section Cons

variable {k : ℕ} {X : Fin (k + 1) → DiscreteRep.{0, u, u} ℤ H}
  (f : ∀ i, (toSmoothDiscrete ℤ H).obj (X i) ⟶ ⟨trivialF2 H, isSmoothDiscrete_trivialF2 H⟩)

omit [IsTopologicalGroup H] in
/-- The product over `Fin (k + 1)` of a tensor with a prepended first factor is the value of the
first map times the product over the remaining factors. -/
theorem piTensorProductTrivialF2Mul_finConsEquiv (a : (X 0).V)
    (b : ⨂[ℤ] j : Fin k, (X j.succ).V) :
    piTensorProductTrivialF2Mul f (PiTensorProduct.finConsEquiv ℤ (fun i ↦ (X i).V) (a ⊗ₜ b)) =
      trivialF2Equiv H ((f 0).hom.hom a) *
        piTensorProductTrivialF2Mul (fun j : Fin k ↦ f j.succ) b := by
  induction b using PiTensorProduct.induction_on_int with
  | tprod x =>
    rw [PiTensorProduct.finConsEquiv_tmul, piTensorProductTrivialF2Mul_tprod,
      piTensorProductTrivialF2Mul_tprod, Fin.prod_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
  | add b b' hb hb' => rw [TensorProduct.tmul_add, map_add, map_add, hb, hb', map_add, mul_add]
  | neg b hb => rw [TensorProduct.tmul_neg, map_neg, map_neg, hb, map_neg, mul_neg]

/-- **The product map carries the prepending pairing to the multiplication of `𝔽₂`.** -/
theorem smoothPiTensorProductTrivialF2Mul_hom_hom_consPairing
    (a : ((toSmoothDiscrete ℤ H).obj (X 0)).obj.V)
    (b : ((toSmoothDiscrete ℤ H).obj
      (DiscreteRep.piTensorProduct fun j : Fin k ↦ X j.succ)).obj.V) :
    (smoothPiTensorProductTrivialF2Mul f).hom.hom ((smoothPiTensorProductConsPairing X).bil a b) =
      (trivialF2TopPairing H).bil ((f 0).hom.hom a)
        ((smoothPiTensorProductTrivialF2Mul fun j : Fin k ↦ f j.succ).hom.hom b) := by
  apply (trivialF2Equiv H).injective
  refine (trivialF2Equiv_smoothPiTensorProductTrivialF2Mul_hom_hom_apply f _).trans ?_
  refine (congrArg _ (smoothPiTensorProductConsPairing_bil_apply X a b)).trans ?_
  refine (piTensorProductTrivialF2Mul_finConsEquiv f a b).trans ?_
  rw [trivialF2TopPairing_bil_apply, AddEquiv.apply_symm_apply]
  exact congrArg _ (trivialF2Equiv_smoothPiTensorProductTrivialF2Mul_hom_hom_apply _ b).symm

end Cons

/-- The case of no factors: the class of the empty tensor is the unit. -/
private theorem of_coeffMap_smoothPiTensorProductTrivialF2Mul_gradedCohomologyClass_zero
    (W : Fin 0 → Subgroup H) (hW : ∀ i, IsOpen (W i : Set H))
    (t : ∀ i, (W i).LeftTransversal) [∀ i, (W i).FiniteIndex] [∀ i, CompactSpace (W i)]
    [∀ i, Fintype (H ⧸ W i)] (A : ∀ i, SmoothDiscreteTopRep.{0, u, u} ℤ (W i))
    (hA : ∀ i (a : (A i).obj.V), a + a = 0) [∀ i, LinearOrder (H ⧸ W i)]
    (f : ∀ i, (toSmoothDiscrete ℤ H).obj (DiscreteRep.tensorInduced (W i) (hW i) (t i)
      ((ofSmoothDiscrete ℤ (W i)).obj (A i))) ⟶ ⟨trivialF2 H, isSmoothDiscrete_trivialF2 H⟩)
    {n : Fin 0 → ℕ} {z : ∀ i, (A i).obj.gradedResolutionModule}
    (hz : ∀ i, z i ∈ (A i).obj.gradedResolutionPiece (n i))
    (hinv : ∀ i u, (A i).obj.gradedResolutionTopRep.ρ u (z i) = z i)
    (hdz : ∀ i, (A i).obj.gradedResolutionDifferential (z i) = 0) :
    DirectSum.of (cohomF2 H) _ (ContinuousCohomology.coeffMap
        (smoothPiTensorProductTrivialF2Mul f).hom _
        ((smoothTensorInducedPiResolutionContraction W hW t A hA).gradedCohomologyClass _
          (tprod_tprod_const_mem_totalDegreePiece W hW t A hz)
          (piTensorProduct_ρ_tprod_tprod_const W hW t A hinv)
          (smoothPiTensorProductDifferential_tprod_tprod_const_eq_zero W hW t A hdz))) =
      ∏ i, DirectSum.of (cohomF2 H) _ (ContinuousCohomology.coeffMap (f i).hom _
        (smoothTensorInducedDiagonalClass (W i) (hW i) (t i) (A i) (hA i) (z i) (hz i) (hinv i)
          (hdz i))) := by
  rw [Fin.prod_univ_zero]
  -- Over no factors the class has degree `0`; it is the degree-zero class of the empty tensor,
  -- whose product is `1`.
  have hdeg : (0 : ℕ) = ∑ i : Fin 0, Fintype.card (H ⧸ W i) * n i := (Fin.sum_univ_zero _).symm
  have hy := tprod_tprod_const_mem_totalDegreePiece W hW t A hz
  rw [← hdeg] at hy
  refine (congrArg (fun c ↦ DirectSum.of (cohomF2 H) _ (ContinuousCohomology.coeffMap
      (smoothPiTensorProductTrivialF2Mul f).hom _ c))
    ((smoothTensorInducedPiResolutionContraction W hW t A hA).gradedCohomologyClass_degreeCast
      hdeg rfl hy _ (piTensorProduct_ρ_tprod_tprod_const W hW t A hinv) _
      (smoothPiTensorProductDifferential_tprod_tprod_const_eq_zero W hW t A hdz) _)).trans ?_
  rw [ContinuousCohomology.degreeCast_naturality_apply, cohomF2.of_degreeCast]
  refine (congrArg (fun c ↦ DirectSum.of (cohomF2 H) 0 (ContinuousCohomology.coeffMap
      (smoothPiTensorProductTrivialF2Mul f).hom 0 c))
    (TopRep.ResolutionContraction.gradedCohomologyClass_eq_degreeZeroClass
      (smoothTensorInducedPiResolutionContraction W hW t A hA) _ hy _ _)).trans ?_
  rw [ContinuousCohomology.coeffMap_def]
  refine (congrArg (DirectSum.of (cohomF2 H) 0) (ContinuousCohomology.map_degreeZeroClass
    (ContinuousMonoidHom.id H) _ _ _)).trans ?_
  rw [← DirectSum.of_zero_one, ← cohomF2.one_eq_one, cohomF2.one_def]
  refine congrArg _ ((ContinuousCohomology.degreeZeroClass_inj _ _).2
    ((trivialF2Equiv H).injective ?_))
  refine (trivialF2Equiv_smoothPiTensorProductTrivialF2Mul_hom_hom_apply f _).trans ?_
  rw [AddEquiv.apply_symm_apply]
  refine (congrArg _ (smoothPiTensorProductContraction_proj_apply ..)).trans ?_
  -- The retraction acts factorwise on the carrier of the tensor product, which `rw` does not
  -- identify with the carrier of the invariant cochain it is applied to.
  erw [TopRep.gradedCochainComplexInvariant_val, PiTensorProduct.map_tprod]
  exact (piTensorProductTrivialF2Mul_tprod f _).trans (Fin.prod_univ_zero _)

/-- **The pushed-forward class of a tensor of diagonal tensors is a product of norm classes.** Let
`z i` be cocycles of degrees `n i` of the total resolutions of coefficients `A i` killed by `2`,
fixed by `W i`, and let `f i` push the tensor-induced coefficients `Ind⊗_{W i}^H A i` forward to
`𝔽₂`. In the total cohomology algebra `TauCeti.gradedCohomF2 H`, the class of the tensor
`⨂ i, (z i ⊗ ⋯ ⊗ z i)` in the tensor product of the tensor-induced resolutions, pushed forward along
the product `TauCeti.smoothPiTensorProductTrivialF2Mul f`, is the product of the norm classes
`TauCeti.smoothTensorInducedDiagonalClass` of the `z i` pushed forward along the `f i`. -/
theorem of_coeffMap_smoothPiTensorProductTrivialF2Mul_gradedCohomologyClass {k : ℕ}
    (W : Fin k → Subgroup H) (hW : ∀ i, IsOpen (W i : Set H))
    (t : ∀ i, (W i).LeftTransversal) [∀ i, (W i).FiniteIndex] [∀ i, CompactSpace (W i)]
    [∀ i, Fintype (H ⧸ W i)] (A : ∀ i, SmoothDiscreteTopRep.{0, u, u} ℤ (W i))
    (hA : ∀ i (a : (A i).obj.V), a + a = 0) [∀ i, LinearOrder (H ⧸ W i)]
    (f : ∀ i, (toSmoothDiscrete ℤ H).obj (DiscreteRep.tensorInduced (W i) (hW i) (t i)
      ((ofSmoothDiscrete ℤ (W i)).obj (A i))) ⟶ ⟨trivialF2 H, isSmoothDiscrete_trivialF2 H⟩)
    {n : Fin k → ℕ} {z : ∀ i, (A i).obj.gradedResolutionModule}
    (hz : ∀ i, z i ∈ (A i).obj.gradedResolutionPiece (n i))
    (hinv : ∀ i u, (A i).obj.gradedResolutionTopRep.ρ u (z i) = z i)
    (hdz : ∀ i, (A i).obj.gradedResolutionDifferential (z i) = 0) :
    DirectSum.of (cohomF2 H) _ (ContinuousCohomology.coeffMap
        (smoothPiTensorProductTrivialF2Mul f).hom _
        ((smoothTensorInducedPiResolutionContraction W hW t A hA).gradedCohomologyClass _
          (tprod_tprod_const_mem_totalDegreePiece W hW t A hz)
          (piTensorProduct_ρ_tprod_tprod_const W hW t A hinv)
          (smoothPiTensorProductDifferential_tprod_tprod_const_eq_zero W hW t A hdz))) =
      ∏ i, DirectSum.of (cohomF2 H) _ (ContinuousCohomology.coeffMap (f i).hom _
        (smoothTensorInducedDiagonalClass (W i) (hW i) (t i) (A i) (hA i) (z i) (hz i) (hinv i)
          (hdz i))) := by
  induction k with
  | zero =>
    exact of_coeffMap_smoothPiTensorProductTrivialF2Mul_gradedCohomologyClass_zero W hW t A hA f
      hz hinv hdz
  | succ k ih =>
    -- Split off the first factor as a cup product, which the product map turns into the cup
    -- product of `𝔽₂`.
    refine (congrArg (fun c ↦ DirectSum.of (cohomF2 H) _ (ContinuousCohomology.coeffMap
        (smoothPiTensorProductTrivialF2Mul f).hom _ c))
      (gradedCohomologyClass_smoothTensorInducedPiResolutionContraction_tprod_tprod_const W hW t
        A hA hz hinv hdz)).trans ?_
    rw [ContinuousCohomology.degreeCast_naturality_apply, cohomF2.of_degreeCast,
      TopPairing.cup_coeffMap _ (trivialF2TopPairing H) (f 0).hom
        (smoothPiTensorProductTrivialF2Mul fun j : Fin k ↦ f j.succ).hom
        (smoothPiTensorProductTrivialF2Mul f).hom
        (smoothPiTensorProductTrivialF2Mul_hom_hom_consPairing f), ← cohomF2.of_mul_of,
      Fin.prod_univ_succ]
    exact congrArg _ (ih (fun j : Fin k ↦ W j.succ) (fun j ↦ hW j.succ) (fun j ↦ t j.succ)
      (fun j ↦ A j.succ) (fun j ↦ hA j.succ) (fun j ↦ f j.succ) (fun j ↦ hz j.succ)
      (fun j ↦ hinv j.succ) (fun j ↦ hdz j.succ))

end TauCeti
