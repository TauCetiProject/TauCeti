/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorPower.Shuffle
public import TauCeti.RingTheory.DividedPowerAlgebra.Grading
public import TauCeti.RingTheory.DividedPowerAlgebra.SymmetricTensor

/-!
# Divided powers and the shuffle algebra of symmetric tensors

For a module `M` over a commutative semiring `R`, Roby's degree-`d` comparison
`DividedPowerAlgebra.toTensorPower d : Γ^d_R(M) → ⨂[R]^d M` sends `dp R d v` to `v ⊗ ⋯ ⊗ v`, and
its values are symmetric tensors (`DividedPowerAlgebra.symmetricTensorMap`). This file shows that
these maps take the product of `Γ_R(M)` to the shuffle product of tensors
(`DividedPowerAlgebra.toTensorPower_mul`), with no factorial denominator. Together they form a
graded `R`-algebra map `DividedPowerAlgebra.symmetricTensorAlgHom R M` from the divided power
algebra to the commutative algebra `⨁ n, TensorPower.symmetricTensors R M n` of symmetric tensors
under the shuffle product; it sends `dp R n v` to `v^[n] = v ⊗ ⋯ ⊗ v` in degree `n`. For a
projective module it is an isomorphism of `R`-algebras
(`DividedPowerAlgebra.symmetricTensorAlgEquiv`), since each degree-`d` comparison is then bijective.

No hypothesis on `R` or `M` is needed for the algebra map. Over `𝔽₂` it sends `dp R 1 v ^ 2` to
the shuffle square `2 • (v ⊗ v) = 0`, while `dp R 2 v` goes to `v ⊗ v`, which need not vanish.

## Main declarations

* `DividedPowerAlgebra.toTensorPower_mul`, `DividedPowerAlgebra.symmetricTensorMap_mul`: the
  comparison takes a product of homogeneous elements to the shuffle product of their images.
* `DividedPowerAlgebra.symmetricTensorAlgHom R M`: the comparison as an `R`-algebra map into the
  shuffle algebra, homogeneous of degree zero (`DividedPowerAlgebra.symmetricTensorAlgHom_of_mem`)
  and characterized componentwise by `DividedPowerAlgebra.symmetricTensorAlgHom_apply`.
* `DividedPowerAlgebra.symmetricTensorAlgEquiv R M`: for a projective module, the resulting
  `R`-algebra isomorphism.

## Implementation notes

On products of divided powers both sides of `toTensorPower_mul` are sums of pure tensors over
words (`DividedPowerAlgebra.toTensorPower_prod_dp_eq_sum_tprod`): a word in the letters of the two
factors is the shuffle of a word in the letters of each factor
(`TauCeti.sum_sumElim_eq_sum_finShuffles`). Bilinearity and the spanning of the homogeneous pieces
by such products give the general case.

## References

* [N. Roby, *Lois polynômes et lois formelles en théorie des modules* (1963), III §6,
  Proposition III.1, and IV §5, Proposition IV.5][Roby-1963]
* The ambient `DividedPowerAlgebra` is the Mathlib formalization by Antoine Chambert-Loir and
  María Inés de Frutos-Fernández.
-/

public section

noncomputable section

open PiTensorProduct TensorPower Finset
open scoped DirectSum

namespace DividedPowerAlgebra

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The comparison `toTensorPower` takes the product of homogeneous divided powers of degrees `a`
and `b` to the shuffle product of their images. -/
theorem toTensorPower_mul {a b : ℕ} (x : homogeneousSubmodule (R := R) (M := M) a)
    (y : homogeneousSubmodule (R := R) (M := M) b) :
    toTensorPower (a + b) ⟨(x : DividedPowerAlgebra R M) * (y : DividedPowerAlgebra R M),
        mul_mem_homogeneousSubmodule x.property y.property⟩ =
      shuffle (toTensorPower a x) (toTensorPower b y) := by
  classical
  -- both sides are bilinear, so it suffices to compare them on products of divided powers
  suffices h : (DirectSum.gMulLHom R fun i ↦ homogeneousSubmodule (R := R) (M := M) i).compr₂
      (toTensorPower (a + b)) = shuffle.compl₁₂ (toTensorPower a) (toTensorPower b) from
    LinearMap.congr_fun₂ h x y
  refine homogeneousSubmodule_ext_prod_dp fun n m k hk ↦
    homogeneousSubmodule_ext_prod_dp fun n' m' k' hk' ↦ ?_
  set l := Finsupp.equivFunOnFinite.symm k
  set l' := Finsupp.equivFunOnFinite.symm k'
  have hl : ∑ j, l j = a := by simpa [l] using hk
  have hl' : ∑ j, l' j = b := by simpa [l'] using hk'
  have hL : ∑ z, l.sumElim l' z = a + b := by simp [Fintype.sum_sum_type, hl, hl']
  -- the product is the product of the divided powers indexed by the letters of both factors
  have hprod : GradedMonoid.GMul.mul (A := fun i ↦ homogeneousSubmodule (R := R) (M := M) i)
      (⟨∏ j, dp R (k j) (m j), prod_dp_mem_homogeneousSubmodule_of_sum_eq m k hk⟩ :
        homogeneousSubmodule (R := R) (M := M) a)
      ⟨∏ j, dp R (k' j) (m' j), prod_dp_mem_homogeneousSubmodule_of_sum_eq m' k' hk'⟩ =
      ⟨∏ z, dp R (l.sumElim l' z) (Sum.elim m m' z),
        prod_dp_mem_homogeneousSubmodule_of_sum_eq _ _ hL⟩ :=
    Subtype.ext (by simp [SetLike.coe_gMul, Fintype.prod_sum_type, l, l'])
  have hx : (⟨∏ j, dp R (k j) (m j), prod_dp_mem_homogeneousSubmodule_of_sum_eq m k hk⟩ :
      homogeneousSubmodule (R := R) (M := M) a) =
      ⟨∏ j, dp R (l j) (m j), prod_dp_mem_homogeneousSubmodule_of_sum_eq m l hl⟩ :=
    Subtype.ext (by simp [l])
  have hy : (⟨∏ j, dp R (k' j) (m' j), prod_dp_mem_homogeneousSubmodule_of_sum_eq m' k' hk'⟩ :
      homogeneousSubmodule (R := R) (M := M) b) =
      ⟨∏ j, dp R (l' j) (m' j), prod_dp_mem_homogeneousSubmodule_of_sum_eq m' l' hl'⟩ :=
    Subtype.ext (by simp [l'])
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, DirectSum.gMulLHom_apply_apply]
  -- expand all three sides as sums over words, and match the words by shuffles
  rw [hprod, hx, hy, toTensorPower_prod_dp_eq_sum_tprod _ univ _ _ (subset_univ _) hL,
    toTensorPower_prod_dp_eq_sum_tprod _ univ m l (subset_univ _) hl,
    toTensorPower_prod_dp_eq_sum_tprod _ univ m' l' (subset_univ _) hl']
  simp only [Fintype.piFinset_univ]
  rw [TauCeti.sum_sumElim_eq_sum_finShuffles l l' hl, map_sum shuffle, LinearMap.sum_apply]
  simp only [map_sum, shuffle_tprod_tprod]
  refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ sum_congr rfl fun e _ ↦ ?_
  congr 1
  funext t
  simp only [Function.comp_apply]
  cases e.symm t <;> rfl

/-- The comparison `symmetricTensorMap` takes the product of homogeneous divided powers to the
shuffle product of their images. -/
theorem symmetricTensorMap_mul {a b : ℕ} (x : homogeneousSubmodule (R := R) (M := M) a)
    (y : homogeneousSubmodule (R := R) (M := M) b) :
    symmetricTensorMap R M (a + b) ⟨(x : DividedPowerAlgebra R M) * (y : DividedPowerAlgebra R M),
        mul_mem_homogeneousSubmodule x.property y.property⟩ =
      shuffleSymmetricTensors (symmetricTensorMap R M a x) (symmetricTensorMap R M b y) :=
  Subtype.ext (by
    rw [coe_symmetricTensorMap_apply, coe_shuffleSymmetricTensors_apply,
      coe_symmetricTensorMap_apply, coe_symmetricTensorMap_apply, toTensorPower_mul])

/-- The comparison sends the unit of the divided power algebra to the empty tensor. -/
private theorem symmetricTensorMap_gOne :
    symmetricTensorMap R M 0
        (GradedMonoid.GOne.one (A := fun i ↦ homogeneousSubmodule (R := R) (M := M) i)) =
      GradedMonoid.GOne.one (A := fun n ↦ symmetricTensors R M n) := by
  refine Subtype.ext ?_
  rw [coe_symmetricTensorMap_apply, symmetricTensors.coe_gOne]
  have h : (GradedMonoid.GOne.one (A := fun i ↦ homogeneousSubmodule (R := R) (M := M) i)) =
      ⟨dp R 0 (0 : M), dp_mem_homogeneousSubmodule 0 0⟩ :=
    Subtype.ext (by simp [dp_zero])
  rw [h, toTensorPower_dp]
  exact congrArg (tprod R) (funext fun i ↦ i.elim0)

/-- The direct sum of the comparisons `symmetricTensorMap R M d` preserves the unit. -/
private theorem lmap_symmetricTensorMap_one :
    DirectSum.lmap (fun d ↦ symmetricTensorMap R M d) 1 = 1 := by
  rw [DirectSum.one_def, DirectSum.one_def, DirectSum.lmap_of, symmetricTensorMap_gOne]

/-- The direct sum of the comparisons `symmetricTensorMap R M d` is multiplicative. -/
private theorem lmap_symmetricTensorMap_mul
    (x y : ⨁ d, homogeneousSubmodule (R := R) (M := M) d) :
    DirectSum.lmap (fun d ↦ symmetricTensorMap R M d) (x * y) =
      DirectSum.lmap (fun d ↦ symmetricTensorMap R M d) x *
        DirectSum.lmap (fun d ↦ symmetricTensorMap R M d) y := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x x' hx hx' => rw [add_mul, map_add, hx, hx', map_add, add_mul]
  | of i a =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y y' hy hy' => rw [mul_add, map_add, hy, hy', map_add, mul_add]
    | of j b =>
      rw [DirectSum.of_mul_of, DirectSum.lmap_of, DirectSum.lmap_of, DirectSum.lmap_of,
        DirectSum.of_mul_of]
      exact congrArg _ (symmetricTensorMap_mul a b)

variable (R M) in
/-- The direct sum of the comparisons `symmetricTensorMap R M d` as a map of `R`-algebras
`⨁ d, Γ^d_R(M) → ⨁ n, TensorPower.symmetricTensors R M n`. -/
private def directSumAlgHom :
    (⨁ d, homogeneousSubmodule (R := R) (M := M) d) →ₐ[R] ⨁ n, symmetricTensors R M n :=
  AlgHom.ofLinearMap (DirectSum.lmap fun d ↦ symmetricTensorMap R M d)
    lmap_symmetricTensorMap_one lmap_symmetricTensorMap_mul

private theorem directSumAlgHom_apply (x : ⨁ d, homogeneousSubmodule (R := R) (M := M) d) :
    directSumAlgHom R M x = DirectSum.lmap (fun d ↦ symmetricTensorMap R M d) x :=
  AlgHom.ofLinearMap_apply _ _ _ x

variable (R M) in
/-- Roby's comparison of the divided power algebra with the shuffle algebra of symmetric tensors:
the `R`-algebra map sending a homogeneous element `x` of degree `d` to `symmetricTensorMap R M d x`
in degree `d`. It sends `dp R n v` to `v ⊗ ⋯ ⊗ v` in degree `n`. -/
def symmetricTensorAlgHom : DividedPowerAlgebra R M →ₐ[R] ⨁ n, symmetricTensors R M n :=
  (directSumAlgHom R M).comp
    (DirectSum.decomposeAlgEquiv (homogeneousSubmodule (R := R) (M := M))).toAlgHom

/-- The degree-`d` component of the image of `x` is the comparison of the degree-`d` component of
`x`. -/
@[simp]
theorem symmetricTensorAlgHom_apply (x : DividedPowerAlgebra R M) (d : ℕ) :
    symmetricTensorAlgHom R M x d =
      symmetricTensorMap R M d
        (DirectSum.decompose (homogeneousSubmodule (R := R) (M := M)) x d) := by
  rw [symmetricTensorAlgHom, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    DirectSum.decomposeAlgEquiv_apply, directSumAlgHom_apply, DirectSum.lmap_apply]

/-- The comparison is homogeneous of degree zero: a homogeneous element of degree `d` goes to its
image under `symmetricTensorMap R M d` in degree `d`. -/
theorem symmetricTensorAlgHom_of_mem {d : ℕ} {x : DividedPowerAlgebra R M}
    (hx : x ∈ homogeneousSubmodule (R := R) (M := M) d) :
    symmetricTensorAlgHom R M x = DirectSum.of _ d (symmetricTensorMap R M d ⟨x, hx⟩) := by
  rw [symmetricTensorAlgHom, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    DirectSum.decomposeAlgEquiv_apply, DirectSum.decompose_of_mem _ hx, directSumAlgHom_apply,
    DirectSum.lmap_of]

/-- The comparison sends `dp R n v` to the diagonal tensor `v ⊗ ⋯ ⊗ v` in degree `n`. -/
@[simp]
theorem symmetricTensorAlgHom_dp (n : ℕ) (v : M) :
    symmetricTensorAlgHom R M (dp R n v) =
      DirectSum.of _ n ⟨tprod R fun _ ↦ v, tprod_const_mem_symmetricTensors v⟩ := by
  rw [symmetricTensorAlgHom_of_mem (dp_mem_homogeneousSubmodule n v), symmetricTensorMap_dp]

/-- For a projective module, the comparison with the shuffle algebra is bijective. -/
theorem symmetricTensorAlgHom_bijective [Module.Projective R M] :
    Function.Bijective (symmetricTensorAlgHom R M) := by
  have h : Function.Bijective (DirectSum.lmap fun d ↦ symmetricTensorMap R M d) :=
    ⟨(DirectSum.lmap_injective _).mpr fun d ↦ (symmetricTensorMap_bijective d).1,
      (DirectSum.lmap_surjective _).mpr fun d ↦ (symmetricTensorMap_bijective d).2⟩
  rw [symmetricTensorAlgHom, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom]
  exact (show ⇑(directSumAlgHom R M) = _ from funext directSumAlgHom_apply) ▸ h |>.comp
    (DirectSum.decomposeAlgEquiv _).bijective

variable (R M) in
/-- For a projective module `M`, the `R`-algebra isomorphism between the divided power algebra and
the shuffle algebra of symmetric tensors, sending `dp R n v` to `v ⊗ ⋯ ⊗ v` in degree `n`. -/
def symmetricTensorAlgEquiv [Module.Projective R M] :
    DividedPowerAlgebra R M ≃ₐ[R] ⨁ n, symmetricTensors R M n :=
  AlgEquiv.ofBijective (symmetricTensorAlgHom R M) symmetricTensorAlgHom_bijective

/-- The isomorphism with the shuffle algebra is the comparison `symmetricTensorAlgHom`. -/
@[simp]
theorem coe_symmetricTensorAlgEquiv [Module.Projective R M] :
    ⇑(symmetricTensorAlgEquiv R M) = symmetricTensorAlgHom R M :=
  (rfl)

/-- The inverse isomorphism takes a symmetric tensor of degree `d` to its preimage under Roby's
degree-`d` equivalence `symmetricTensorEquiv R M d`. -/
@[simp]
theorem symmetricTensorAlgEquiv_symm_of [Module.Projective R M] (d : ℕ)
    (t : symmetricTensors R M d) :
    (symmetricTensorAlgEquiv R M).symm (DirectSum.of _ d t) =
      ((symmetricTensorEquiv R M d).symm t : DividedPowerAlgebra R M) := by
  rw [AlgEquiv.symm_apply_eq, coe_symmetricTensorAlgEquiv,
    symmetricTensorAlgHom_of_mem (Subtype.property _), ← symmetricTensorEquiv_apply,
    LinearEquiv.apply_symm_apply]

end DividedPowerAlgebra
