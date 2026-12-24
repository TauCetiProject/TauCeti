/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowerAlgebra.Grading
public import TauCeti.RingTheory.PiTensorProduct.FiberwiseMul
public import Mathlib.LinearAlgebra.PiTensorProduct.DirectSum
import TauCeti.RingTheory.PowerSeries.DividedPowerSequence

/-!
# Divided powers of finite direct sums

The divided power algebra of a finite direct sum is the tensor product of the divided
power algebras. In one direction the summand inclusions induce algebra maps, whose images
multiply. In the other direction, the generating series of the divided powers of a vector
is the product of the series for its components. The multiplication law for divided powers
is preserved by this product, even when factorials vanish.

* `directSumEquiv` is the algebra isomorphism.
* `homogeneousDirectSumEquiv` restricts it to each total degree. Its components
  are the tensor products of the homogeneous projections applied after splitting
  the algebra. This description makes the decomposition natural in all factors.

This is the exponential property of divided powers (Roby, *Lois polynômes et lois formelles
en théorie des modules*, Chapter III). We use Mathlib's presentation
`DividedPowerAlgebra.lift'` and the power series method of `DividedPowerAlgebra.baseChangeEquiv`.
-/

public noncomputable section

open scoped TensorProduct DirectSum
open PiTensorProduct PowerSeries

namespace DividedPowerAlgebra

variable (R : Type*) [CommSemiring R] {ι : Type*} [DecidableEq ι]
  (M : ι → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

private def summandSeries (i : ι) (x : M i) : (⨂[R] j, DividedPowerAlgebra R (M j))⟦X⟧ :=
  PowerSeries.mk fun d ↦ singleAlgHom i (dp R d x)

private theorem coeff_summandSeries (i : ι) (x : M i) (d : ℕ) :
    coeff d (summandSeries R M i x) = singleAlgHom i (dp R d x) :=
  coeff_mk _ _

private theorem summandSeries_zero (i : ι) : summandSeries R M i 0 = 1 := by
  ext d
  rw [coeff_summandSeries, dp_null, coeff_one]
  split <;> simp only [map_one, map_zero]

variable [Fintype ι]

private def sumSeries (x : ⨁ i, M i) : (⨂[R] i, DividedPowerAlgebra R (M i))⟦X⟧ :=
  ∏ i, summandSeries R M i (x i)

private theorem sumSeries_of (i : ι) (x : M i) :
    sumSeries R M (DirectSum.of M i x) = summandSeries R M i x := by
  rw [sumSeries, Finset.prod_eq_single i, DirectSum.of_eq_same]
  · intro j _ h
    rw [DirectSum.of_eq_of_ne _ _ _ h, summandSeries_zero]
  · simp

private theorem sumSeries_add (x y : ⨁ i, M i) :
    sumSeries R M (x + y) = sumSeries R M x * sumSeries R M y := by
  unfold sumSeries
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  ext d
  simp only [coeff_summandSeries, DirectSum.add_apply, dp_add, map_sum, map_mul, coeff_mul]

private theorem sumSeries_smul (r : R) (x : ⨁ i, M i) :
    sumSeries R M (r • x) =
      rescale (algebraMap R (⨂[R] i, DividedPowerAlgebra R (M i)) r) (sumSeries R M x) := by
  rw [sumSeries, sumSeries, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  ext d
  rw [coeff_rescale (R := ⨂[R] i, DividedPowerAlgebra R (M i)), coeff_summandSeries,
    coeff_summandSeries, DirectSum.smul_apply, dp_smul, map_smul, Algebra.smul_def, map_pow]

private theorem coeff_sumSeries_mul (x : ⨁ i, M i) (m n : ℕ) :
    coeff m (sumSeries R M x) * coeff n (sumSeries R M x) =
      (m + n).choose m • coeff (m + n) (sumSeries R M x) := by
  induction x using DirectSum.induction_on generalizing m n with
  | zero =>
    have h : sumSeries R M 0 = 1 := by simp [sumSeries, summandSeries_zero]
    simp only [h, coeff_one]
    by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [hm, hn]
  | of i x =>
    rw [sumSeries_of, coeff_summandSeries, coeff_summandSeries, coeff_summandSeries,
      ← map_mul, dp_mul, map_nsmul]
  | add x y hx hy =>
    rw [sumSeries_add]
    exact coeff_mul_coeff_mul_eq_choose_nsmul hx hy (fun i j ↦
      mul_comm (coeff i (sumSeries R M x)) (coeff j (sumSeries R M y))) m n

private def splitSum :
    DividedPowerAlgebra R (⨁ i, M i) →ₐ[R] ⨂[R] i, DividedPowerAlgebra R (M i) :=
  lift' (f := fun p ↦ coeff p.1 (sumSeries R M p.2))
    (fun x ↦ by
      rw [coeff_zero_eq_constantCoeff_apply, sumSeries, map_prod]
      exact Finset.prod_eq_one fun i _ ↦ by
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_summandSeries, dp_zero, map_one])
    (fun n r x ↦ by
      rw [sumSeries_smul, coeff_rescale (R := ⨂[R] i, DividedPowerAlgebra R (M i)),
        Algebra.smul_def, map_pow])
    (fun m n x ↦ coeff_sumSeries_mul R M x m n)
    (fun n x y ↦ by rw [sumSeries_add, coeff_mul])

private theorem splitSum_dp (d : ℕ) (x : ⨁ i, M i) :
    splitSum R M (dp R d x) = coeff d (sumSeries R M x) := by
  rw [splitSum, lift'_apply_dp]

private theorem productMap_splitSum_dp (d : ℕ) (x : ⨁ i, M i) :
    productMap (fun i ↦ map R (DirectSum.lof R ι M i)) (splitSum R M (dp R d x)) =
      dp R d x := by
  induction x using DirectSum.induction_on generalizing d with
  | zero => by_cases hd : d = 0 <;> simp [dp_null, hd]
  | of i x =>
    rw [splitSum_dp, sumSeries_of, coeff_summandSeries, productMap_singleAlgHom,
      map_apply_dp, DirectSum.lof_eq_of]
  | add x y hx hy =>
    rw [dp_add, map_sum, map_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [map_mul, map_mul, hx, hy]

/-- Divided powers send finite direct sums of modules to tensor products of algebras. -/
def directSumEquiv :
    DividedPowerAlgebra R (⨁ i, M i) ≃ₐ[R] ⨂[R] i, DividedPowerAlgebra R (M i) :=
  AlgEquiv.ofAlgHom (splitSum R M) (productMap fun i ↦ map R (DirectSum.lof R ι M i))
    (PiTensorProduct.algHom_ext fun i ↦
      algHom_ext (A := ⨂[R] j, DividedPowerAlgebra R (M j)) fun d x ↦ by
        simp only [AlgHom.comp_apply, productMap_singleAlgHom, map_apply_dp,
          DirectSum.lof_eq_of, splitSum_dp, sumSeries_of, coeff_summandSeries, AlgHom.id_apply])
    (algHom_ext (productMap_splitSum_dp R M))

/-- The inverse multiplies the images of the tensor factors under the summand inclusions. -/
@[simp]
theorem directSumEquiv_symm_tprod (x : ∀ i, DividedPowerAlgebra R (M i)) :
    (directSumEquiv R M).symm (tprod R x) = ∏ i, map R (DirectSum.lof R ι M i) (x i) := by
  rw [directSumEquiv, AlgEquiv.ofAlgHom_symm]
  exact productMap_tprod _ x

/-- The divided power of a sum has one term for each distribution of its degree. -/
theorem directSumEquiv_dp (d : ℕ) (x : ⨁ i, M i) :
    directSumEquiv R M (dp R d x) =
      ∑ p ∈ Finset.univ.finsuppAntidiag d, ⨂ₜ[R] i, dp R (p i) (x i) := by
  rw [directSumEquiv, AlgEquiv.ofAlgHom_apply, splitSum_dp, sumSeries,
    coeff_prod (R := ⨂[R] i, DividedPowerAlgebra R (M i))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [tprod_eq_prod_singleAlgHom]
  simp only [coeff_summandSeries]

/-- The map from a single summand becomes the inclusion of its tensor factor. -/
@[simp]
theorem directSumEquiv_map_lof (i : ι) (x : DividedPowerAlgebra R (M i)) :
    directSumEquiv R M (map R (DirectSum.lof R ι M i) x) = singleAlgHom i x := by
  rw [← AlgEquiv.eq_symm_apply, directSumEquiv, AlgEquiv.ofAlgHom_symm,
    AlgEquiv.ofAlgHom_apply, productMap_singleAlgHom]

variable {R M} {N : ι → Type*} [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]

/-- The exponential isomorphism is natural under maps of the summands. -/
@[simp]
theorem directSumEquiv_map (f : ∀ i, M i →ₗ[R] N i) (x : DividedPowerAlgebra R (⨁ i, M i)) :
    directSumEquiv R N (map R (DirectSum.lmap f) x) =
      mapAlgHom (fun i ↦ map R (f i)) (directSumEquiv R M x) := by
  have h : (directSumEquiv R N).toAlgHom.comp
        ((map R (DirectSum.lmap f)).comp (directSumEquiv R M).symm.toAlgHom) =
      mapAlgHom (fun i ↦ map R (f i)) := by
    refine PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun y ↦ ?_
    have hi : (DirectSum.lmap f).comp (DirectSum.lof R ι M i) =
        (DirectSum.lof R ι N i).comp (f i) := by
      ext z
      simp only [LinearMap.comp_apply, DirectSum.lmap_lof]
    simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, mapAlgHom_singleAlgHom]
    rw [← directSumEquiv_map_lof, AlgEquiv.symm_apply_apply, ← AlgHom.comp_apply,
      ← map_comp, hi, map_comp, AlgHom.comp_apply, directSumEquiv_map_lof]
  simpa only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.symm_apply_apply] using
    DFunLike.congr_fun h (directSumEquiv R M x)

section Grading

variable (R M)

private abbrev pieces (p : ι → ℕ) :=
  ⨂[R] i, homogeneousSubmodule (R := R) (M := M i) (p i)

private abbrev layer (d : ℕ) :=
  ⨁ p : {p : ι → ℕ // ∑ i, p i = d}, pieces R M p.val

-- First distribute the tensor product over all degrees, then group by total degree.
private def allDegrees :
    DividedPowerAlgebra R (⨁ i, M i) ≃ₗ[R] ⨁ d, layer R M d :=
  let e : (⨂[R] i, DividedPowerAlgebra R (M i)) ≃ₗ[R] ⨁ p, pieces R M p :=
    (PiTensorProduct.congr fun i ↦ DirectSum.decomposeLinearEquiv
      (homogeneousSubmodule (R := R) (M := M i))).trans ofDirectSumEquiv
  let σ := Equiv.sigmaFiberEquiv (fun p : ι → ℕ ↦ ∑ i, p i)
  (directSumEquiv R M).toLinearEquiv.trans (e.trans
    ((DirectSum.lequivCongrLeft R σ.symm).trans (DirectSum.sigmaLcurryEquiv R
      (δ := fun d (p : {p : ι → ℕ // ∑ i, p i = d}) ↦ pieces R M p.val))))

private theorem allDegrees_symm_lof_lof_tprod (d : ℕ) (p : {p : ι → ℕ // ∑ i, p i = d})
    (x : ∀ i, homogeneousSubmodule (R := R) (M := M i) (p.val i)) :
    (allDegrees R M).symm
        (DirectSum.lof R _ _ d (DirectSum.lof R _ _ p (tprod R x))) =
      ∏ i, map R (DirectSum.lof R ι M i) (x i) := by
  apply (allDegrees R M).symm_apply_eq.mpr
  rw [← directSumEquiv_symm_tprod, allDegrees, LinearEquiv.trans_apply,
    AlgEquiv.toLinearEquiv_apply, AlgEquiv.apply_symm_apply, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, congr_tprod]
  simp only [DirectSum.decomposeLinearEquiv_apply_coe, ofDirectSumEquiv_tprod_lof]
  -- The reindexing equivalence sends the degree tuple back to the pair (d, p).
  erw [LinearEquiv.trans_apply, DirectSum.lequivCongrLeft_lof R
    (e := (Equiv.sigmaFiberEquiv fun p : ι → ℕ ↦ ∑ i, p i).symm) (M := pieces R M)
    (k := ⟨d, p⟩) rfl (tprod R x) (tprod R x) rfl]
  exact (DirectSum.sigmaCurry_of (δ := fun d (p : {p : ι → ℕ // ∑ i, p i = d}) ↦
    pieces R M p.val) ⟨d, p⟩ _).symm

private theorem allDegrees_symm_lof_mem (d : ℕ) (x : layer R M d) :
    (allDegrees R M).symm (DirectSum.lof R _ _ d x) ∈
      homogeneousSubmodule (R := R) (M := ⨁ i, M i) d := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ hx hy
  | of p x =>
    induction x using PiTensorProduct.induction_on with
    | add x y hx hy =>
      rw [map_add, map_add, map_add]
      exact Submodule.add_mem _ hx hy
    | smul_tprod r x =>
      rw [← DirectSum.lof_eq_of R, map_smul, map_smul, map_smul, allDegrees_symm_lof_lof_tprod]
      apply Submodule.smul_mem
      obtain ⟨q, rfl⟩ := p
      exact SetLike.prod_mem_graded
        (homogeneousSubmodule (R := R) (M := ⨁ i, M i)) q _
        (fun i _ ↦ map_mem_homogeneousSubmodule _ (x i).property)

private def assemble (d : ℕ) : layer R M d →ₗ[R]
    homogeneousSubmodule (R := R) (M := ⨁ i, M i) d :=
  ((allDegrees R M).symm.toLinearMap ∘ₗ DirectSum.lof R _ _ d).codRestrict _
    (allDegrees_symm_lof_mem R M d)

-- The direct sum of the assembly maps is the inverse of the regrouped decomposition.
-- Bijectivity can therefore be read off in every degree.
private theorem assemble_bijective (d : ℕ) : Function.Bijective (assemble R M d) := by
  have h : DirectSum.lmap (assemble R M) =
      ((allDegrees R M).symm.trans (DirectSum.decomposeLinearEquiv
        (homogeneousSubmodule (R := R) (M := ⨁ i, M i)))).toLinearMap := by
    apply DirectSum.linearMap_ext
    refine fun n ↦ LinearMap.ext fun x ↦ ?_
    rw [LinearMap.comp_apply, DirectSum.lmap_lof, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, DirectSum.decomposeLinearEquiv_apply,
      DirectSum.decompose_of_mem _ (allDegrees_symm_lof_mem R M n x)]
    rfl
  have hb : Function.Bijective (DirectSum.lmap (assemble R M)) := by
    rw [h]
    exact LinearEquiv.bijective _
  exact ⟨(DirectSum.lmap_injective _).mp hb.1 d, (DirectSum.lmap_surjective _).mp hb.2 d⟩

/-- The degree-`d` divided powers of a finite direct sum, decomposed by multidegree.
No flatness is required for divided powers. -/
def homogeneousDirectSumEquiv (d : ℕ) :
    homogeneousSubmodule (R := R) (M := ⨁ i, M i) d ≃ₗ[R]
      ⨁ p : {p : ι → ℕ // ∑ i, p i = d},
        ⨂[R] i, homogeneousSubmodule (R := R) (M := M i) (p.val i) :=
  (LinearEquiv.ofBijective (assemble R M d) (assemble_bijective R M d)).symm

/-- Reassembly multiplies the homogeneous elements of the individual summands. -/
@[simp]
theorem coe_homogeneousDirectSumEquiv_symm_lof_tprod (d : ℕ)
    (p : {p : ι → ℕ // ∑ i, p i = d})
    (x : ∀ i, homogeneousSubmodule (R := R) (M := M i) (p.val i)) :
    ((homogeneousDirectSumEquiv R M d).symm (DirectSum.lof R _ _ p (tprod R x)) :
        DividedPowerAlgebra R (⨁ i, M i)) =
      ∏ i, map R (DirectSum.lof R ι M i) (x i) :=
  allDegrees_symm_lof_lof_tprod R M d p x

/-- The component of multidegree `p` is obtained by splitting the algebra and taking the
degree-`p i` projection in each factor. -/
theorem homogeneousDirectSumEquiv_apply (d : ℕ)
    (x : homogeneousSubmodule (R := R) (M := ⨁ i, M i) d)
    (p : {p : ι → ℕ // ∑ i, p i = d}) :
    homogeneousDirectSumEquiv R M d x p =
      PiTensorProduct.map (fun i ↦ TauCeti.homogeneousProj
        (homogeneousSubmodule (R := R) (M := M i)) (p.val i)) (directSumEquiv R M x) := by
  have h : homogeneousDirectSumEquiv R M d x = allDegrees R M x d := by
    obtain ⟨y, rfl⟩ := (homogeneousDirectSumEquiv R M d).symm.surjective x
    have hy : ((homogeneousDirectSumEquiv R M d).symm y : DividedPowerAlgebra R (⨁ i, M i)) =
        (allDegrees R M).symm (DirectSum.lof R _ _ d y) := by
      rw [homogeneousDirectSumEquiv, LinearEquiv.symm_symm, LinearEquiv.ofBijective_apply,
        assemble, LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [LinearEquiv.apply_symm_apply, hy, LinearEquiv.apply_symm_apply, DirectSum.lof_apply]
  rw [h, allDegrees, LinearEquiv.trans_apply, AlgEquiv.toLinearEquiv_apply]
  generalize directSumEquiv R M x.val = z
  induction z using PiTensorProduct.induction_on with
  | add a b ha hb => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, map_add, ha, hb]
  | smul_tprod r y =>
    rw [map_smul, DirectSum.smul_apply, DirectSum.smul_apply, map_smul,
      LinearEquiv.trans_apply, LinearEquiv.trans_apply, congr_tprod, PiTensorProduct.map_tprod]
    -- Regrouping by the degree sum evaluates at the underlying tuple.
    have hproj := ofDirectSumEquiv_tprod_apply (R := R)
      (fun i ↦ DirectSum.decomposeLinearEquiv
        (homogeneousSubmodule (R := R) (M := M i)) (y i)) p.val
    simp only [TauCeti.homogeneousProj_apply, DirectSum.decomposeLinearEquiv_apply]
    simp only [DirectSum.decomposeLinearEquiv_apply] at hproj
    exact congrArg (r • ·) hproj

/-- Every multidegree of a divided power is the tensor of the corresponding divided powers
of the components, with coefficient one. -/
@[simp]
theorem homogeneousDirectSumEquiv_dp (d : ℕ) (x : ⨁ i, M i)
    (p : {p : ι → ℕ // ∑ i, p i = d}) :
    homogeneousDirectSumEquiv R M d ⟨dp R d x, dp_mem_homogeneousSubmodule _ _⟩ p =
      ⨂ₜ[R] i, (⟨dp R (p.val i) (x i), dp_mem_homogeneousSubmodule _ _⟩ :
        homogeneousSubmodule (R := R) (M := M i) (p.val i)) := by
  rw [homogeneousDirectSumEquiv_apply, directSumEquiv_dp, map_sum]
  rw [Finset.sum_eq_single (Finsupp.equivFunOnFinite.symm p.val)]
  · simp only [PiTensorProduct.map_tprod, Finsupp.equivFunOnFinite_symm_apply_apply,
      TauCeti.homogeneousProj_apply_of_mem _ (dp_mem_homogeneousSubmodule _ _)]
  · intro q _ hq
    obtain ⟨i, hi⟩ : ∃ i, p.val i ≠ q i := by
      by_contra! he
      exact hq (Finsupp.ext fun i ↦ (he i).symm)
    rw [PiTensorProduct.map_tprod]
    apply MultilinearMap.map_coord_zero _ i
    exact TauCeti.homogeneousProj_apply_of_mem_ne _ (dp_mem_homogeneousSubmodule _ _) hi.symm
  · simp [Finset.mem_finsuppAntidiag, p.property]

variable {R M}

/-- Taking a multidegree commutes with the maps induced by a family of linear maps. -/
@[simp]
theorem homogeneousDirectSumEquiv_mapHomogeneousSubmodule (f : ∀ i, M i →ₗ[R] N i)
    (d : ℕ) (x : homogeneousSubmodule (R := R) (M := ⨁ i, M i) d)
    (p : {p : ι → ℕ // ∑ i, p i = d}) :
    homogeneousDirectSumEquiv R N d (mapHomogeneousSubmodule (DirectSum.lmap f) d x) p =
      PiTensorProduct.map (fun i ↦ mapHomogeneousSubmodule (f i) (p.val i))
        (homogeneousDirectSumEquiv R M d x p) := by
  rw [homogeneousDirectSumEquiv_apply, coe_mapHomogeneousSubmodule_apply,
    directSumEquiv_map, homogeneousDirectSumEquiv_apply]
  generalize directSumEquiv R M x.val = z
  induction z using PiTensorProduct.induction_on with
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | smul_tprod r y =>
    simp only [map_smul, mapAlgHom_tprod, PiTensorProduct.map_tprod, homogeneousProj_map]

end Grading

end DividedPowerAlgebra
