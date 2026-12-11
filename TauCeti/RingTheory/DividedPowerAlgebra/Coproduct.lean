/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Basic
public import TauCeti.RingTheory.DividedPowerAlgebra.Grading
public import TauCeti.RingTheory.DividedPowerAlgebra.SymmetricTensor
import Mathlib.Algebra.Algebra.Operations
import TauCeti.Algebra.Bialgebra.NatAntidiagonal
import TauCeti.RingTheory.DividedPowerAlgebra.BaseChange
import TauCeti.RingTheory.DividedPowerAlgebra.Exp
import TauCeti.RingTheory.PowerSeries.DividedPowerSequence

/-!
# The coproduct of divided powers and symmetric tensors

The diagonal coproduct on the divided-power algebra sends `γₙ(x)` to
`∑_{a+b=n} γₐ(x) ⊗ γᵦ(x)`. Its bidegree-`(a,b)` component induces the splitting of symmetric
tensors used in the Clebsch–Gordan map of Kings, Loeffler and Zerbes,
*Rankin–Eisenstein classes for modular forms*, §5.1 (arXiv:1501.03289v2).

The construction uses Mathlib's presentation of the divided-power algebra and transports the
homogeneous map through `DividedPowerAlgebra.symmetricTensorEquiv`. The coproduct and augmentation
give a cocommutative bialgebra, and each coproduct on symmetric tensors agrees with splitting
the underlying tensor power into two consecutive blocks.

## References

* [N. Roby, *Lois polynômes et lois formelles en théorie des modules* (1963), III §9,
  Théorème III.4](https://www.numdam.org/item/ASENS_1963_3_80_3_213_0/). The coproduct is induced by
  the diagonal under Roby's identification of the divided powers of a product with the tensor
  product of the two divided-power algebras.
* The ambient `DividedPowerAlgebra` and its universal property `lift'` are the Mathlib
  formalization by Antoine Chambert-Loir and María Inés de Frutos-Fernández.
-/

public section

noncomputable section

open TensorProduct Finset

namespace DividedPowerAlgebra

variable (R : Type*) [CommSemiring R] (M : Type*) [AddCommMonoid M] [Module R M]

local notation "Γ" => DividedPowerAlgebra R M

section PowerSeries

open PowerSeries

/-- The product of the divided-power exponentials in the two tensor factors. -/
private def coproductSeries (x : M) : (Γ ⊗[R] Γ)⟦X⟧ :=
  PowerSeries.map (Algebra.TensorProduct.comm R Γ Γ).toAlgHom.toRingHom
      (exp ((1 : Γ) ⊗ₜ[R] x)) *
    exp ((1 : Γ) ⊗ₜ[R] x)

private theorem coeff_coproductSeries (x : M) (n : ℕ) :
    coeff n (coproductSeries R M x) =
      ∑ p ∈ antidiagonal n, dp R p.1 x ⊗ₜ[R] dp R p.2 x := by
  simp [coproductSeries, coeff_mul, Algebra.TensorProduct.tmul_mul_tmul]

private theorem coeff_coproductSeries_mul (x : M) (m n : ℕ) :
    coeff m (coproductSeries R M x) * coeff n (coproductSeries R M x) =
      (m + n).choose m • coeff (m + n) (coproductSeries R M x) := by
  refine coeff_mul_coeff_mul_eq_choose_nsmul (fun a b ↦ ?_)
    (coeff_exp_mul_coeff_exp ((1 : Γ) ⊗ₜ[R] x)) (fun _ _ ↦ ?_) m n
  · simp only [coeff_map, ← map_mul, coeff_exp_mul_coeff_exp, map_nsmul]
  · exact @mul_comm (Γ ⊗[R] Γ) _ _ _

private theorem coproductSeries_add (x y : M) :
    coproductSeries R M (x + y) = coproductSeries R M x * coproductSeries R M y := by
  simp only [coproductSeries, tmul_add, exp_add, map_mul]
  exact @mul_mul_mul_comm ((Γ ⊗[R] Γ)⟦X⟧) _ _ _ _ _

end PowerSeries

open PowerSeries in
/-- The diagonal coproduct on the divided-power algebra, with the convolution of divided powers
as its value on the generators. -/
def coproduct : Γ →ₐ[R] Γ ⊗[R] Γ :=
  lift' (f := fun p ↦ coeff p.1 (coproductSeries R M p.2))
    (fun x ↦ by simp [coeff_coproductSeries, dp_zero, Algebra.TensorProduct.one_def])
    (fun r n x ↦ by
      simp only [coeff_coproductSeries, dp_smul, smul_tmul', tmul_smul, smul_smul,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [← pow_add, add_comm p.2 p.1, mem_antidiagonal.mp hp])
    (fun m n x ↦ coeff_coproductSeries_mul R M x m n)
    (fun n x y ↦ by rw [coproductSeries_add, coeff_mul])

/-- The coproduct has coefficient one in every bidegree of a divided-power generator. -/
@[simp]
theorem coproduct_dp (n : ℕ) (x : M) :
    coproduct R M (dp R n x) =
      ∑ p ∈ antidiagonal n, dp R p.1 x ⊗ₜ[R] dp R p.2 x := by
  rw [coproduct, lift'_apply_dp, coeff_coproductSeries]

variable {R M} in
/-- The diagonal coproduct commutes with the maps induced by linear maps on the generators. -/
theorem coproduct_comp_map {N : Type*} [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N) :
    (coproduct R N).comp (map R f) =
      (Algebra.TensorProduct.map (map R f) (map R f)).comp (coproduct R M) := by
  apply algHom_ext (R := R) (M := M)
    (A := DividedPowerAlgebra R N ⊗[R] DividedPowerAlgebra R N)
  intro n x
  simp [map_apply_dp, Algebra.TensorProduct.map_tmul]

/-- The diagonal coproduct is coassociative. -/
theorem coproduct_coassoc :
    ((Algebra.TensorProduct.assoc R R R Γ Γ Γ).toAlgHom.comp
        (Algebra.TensorProduct.map (coproduct R M) (AlgHom.id R Γ))).comp (coproduct R M) =
      (Algebra.TensorProduct.map (AlgHom.id R Γ) (coproduct R M)).comp (coproduct R M) := by
  -- Supply the inner instance before searching for the iterated tensor product semiring.
  let : CommSemiring (Γ ⊗[R] Γ) := Algebra.TensorProduct.instCommSemiring
  apply algHom_ext (R := R) (M := M) (A := Γ ⊗[R] (Γ ⊗[R] Γ))
  intro n x
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] using
    TauCeti.Bialgebra.coassoc_apply_of_comul_eq_sum_antidiagonal
      (a := fun n ↦ dp R n x) (coproduct_dp R M · x) n

/-- Interchanging the two tensor factors fixes the diagonal coproduct. -/
theorem coproduct_cocomm :
    (Algebra.TensorProduct.comm R Γ Γ).toAlgHom.comp (coproduct R M) = coproduct R M := by
  apply algHom_ext (R := R) (M := M) (A := Γ ⊗[R] Γ)
  intro n x
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] using
    TauCeti.Bialgebra.comm_comul_apply_of_eq_sum_antidiagonal
      (a := fun n ↦ dp R n x) (coproduct_dp R M · x) n

/-- Augmenting the first factor of the diagonal coproduct recovers the second factor. -/
theorem lid_comp_augmentation_coproduct :
    ((Algebra.TensorProduct.lid R Γ).toAlgHom.comp
      (Algebra.TensorProduct.map (augmentation R M) (AlgHom.id R Γ))).comp (coproduct R M) =
        AlgHom.id R Γ := by
  apply algHom_ext (R := R) (M := M) (A := Γ)
  intro n x
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgHom.id_apply]
  rw [TauCeti.Bialgebra.rTensor_counit_comul_apply_of_eq_sum_antidiagonal
    (a := fun n ↦ dp R n x) (coproduct_dp R M · x) (augmentation_dp · x) n,
    Algebra.TensorProduct.lid_tmul, one_smul]

/-- Augmenting the second factor of the diagonal coproduct recovers the first factor. -/
theorem rid_comp_augmentation_coproduct :
    ((Algebra.TensorProduct.rid R R Γ).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id R Γ) (augmentation R M))).comp (coproduct R M) =
        AlgHom.id R Γ := by
  apply algHom_ext (R := R) (M := M) (A := Γ)
  intro n x
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgHom.id_apply]
  rw [TauCeti.Bialgebra.lTensor_counit_comul_apply_of_eq_sum_antidiagonal
    (a := fun n ↦ dp R n x) (coproduct_dp R M · x) (augmentation_dp · x) n,
    Algebra.TensorProduct.rid_tmul, one_smul]

/-- The diagonal coproduct and augmentation make the divided-power algebra a bialgebra. -/
instance instBialgebra : Bialgebra R Γ :=
  Bialgebra.ofAlgHom (coproduct R M) (augmentation R M)
    (by simpa only [AlgHom.comp_assoc] using coproduct_coassoc R M)
    (by
      refine DFunLike.ext _ _ fun x ↦ ?_
      apply (Algebra.TensorProduct.lid R Γ).injective
      simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgHom.id_apply,
        AlgEquiv.apply_symm_apply] using DFunLike.congr_fun (lid_comp_augmentation_coproduct R M) x)
    (by
      refine DFunLike.ext _ _ fun x ↦ ?_
      apply (Algebra.TensorProduct.rid R R Γ).injective
      simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgHom.id_apply,
        AlgEquiv.apply_symm_apply] using DFunLike.congr_fun (rid_comp_augmentation_coproduct R M) x)

/-- The bialgebra of divided powers is cocommutative. -/
instance instIsCocomm : Coalgebra.IsCocomm R Γ where
  comm_comp_comul := congr(($(coproduct_cocomm R M)).toLinearMap)

/-- The bialgebra comultiplication is the diagonal coproduct. -/
theorem comulAlgHom_eq_coproduct : Bialgebra.comulAlgHom R Γ = coproduct R M := by
  ext x
  rfl

/-- The bialgebra counit is the augmentation. -/
theorem counitAlgHom_eq_augmentation : Bialgebra.counitAlgHom R Γ = augmentation R M := by
  ext x
  rfl

local notation "Γₙ" => homogeneousSubmodule (R := R) (M := M)

open TauCeti in
/-- The bidegree-`(a,b)` component of the coproduct on degree `a+b`. -/
def homogeneousCoproduct (a b : ℕ) : Γₙ (a + b) →ₗ[R] Γₙ a ⊗[R] Γₙ b :=
  TensorProduct.map (homogeneousProj Γₙ a) (homogeneousProj Γₙ b) ∘ₗ
    (coproduct R M).toLinearMap ∘ₗ (Γₙ (a + b)).subtype

open TauCeti in
/-- The coproduct in bidegree `(a,b)` is obtained by projecting each tensor factor. -/
theorem homogeneousCoproduct_apply (a b : ℕ) (z : Γₙ (a + b)) :
    homogeneousCoproduct R M a b z =
      TensorProduct.map (homogeneousProj Γₙ a) (homogeneousProj Γₙ b) (coproduct R M z) := by
  simp only [homogeneousCoproduct, LinearMap.comp_apply, Submodule.subtype_apply,
    AlgHom.toLinearMap_apply]

open TauCeti in
/-- Splitting a single divided power into degrees `a,b` gives the corresponding pure tensor. -/
@[simp]
theorem homogeneousCoproduct_dp (a b : ℕ) (x : M) :
    homogeneousCoproduct R M a b ⟨dp R (a + b) x, dp_mem_homogeneousSubmodule _ _⟩ =
      ⟨dp R a x, dp_mem_homogeneousSubmodule _ _⟩ ⊗ₜ[R]
        ⟨dp R b x, dp_mem_homogeneousSubmodule _ _⟩ := by
  simp only [homogeneousCoproduct_apply, coproduct_dp, map_sum, TensorProduct.map_tmul]
  have hab : (a, b) ∈ antidiagonal (a + b) := mem_antidiagonal.mpr rfl
  rw [Finset.sum_eq_single_of_mem (a, b) hab]
  · simp [homogeneousProj_apply_of_mem _ (dp_mem_homogeneousSubmodule _ _)]
  · intro p hp hne
    have ha : p.1 ≠ a := fun h ↦ hne ((HasAntidiagonal.antidiagonal_congr hp hab).mpr h)
    simp [homogeneousProj_apply_of_mem_ne _ (dp_mem_homogeneousSubmodule _ _) ha]

open scoped Pointwise

/-- Pure tensors of homogeneous elements whose degrees sum to the given degree. -/
private def homogeneousTmul (d : ℕ) : Set (Γ ⊗[R] Γ) :=
  {z | ∃ (a b : ℕ) (x y : Γ), a + b = d ∧ x ∈ Γₙ a ∧ y ∈ Γₙ b ∧ x ⊗ₜ[R] y = z}

private theorem coproduct_mem_span_homogeneousTmul {d : ℕ} {x : Γ} (hx : x ∈ Γₙ d) :
    coproduct R M x ∈ Submodule.span R (homogeneousTmul R M d) := by
  induction hx using homogeneousSubmodule_induction with
  | prod_dp l hl =>
    subst hl
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil, map_one, Algebra.TensorProduct.one_def]
      exact Submodule.subset_span ⟨0, 0, 1, 1, rfl, SetLike.one_mem_graded _,
        SetLike.one_mem_graded _, rfl⟩
    | cons nm l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul]
      refine (Submodule.span_mul_span R (homogeneousTmul R M nm.1) _).le.trans
        (Submodule.span_mono ?_) <|
        Submodule.mul_mem_mul ?_ ih
      · rintro _ ⟨_, ⟨a, b, x, y, h, hx, hy, rfl⟩, _, ⟨c, e, u, v, h', hu, hv, rfl⟩, rfl⟩
        exact ⟨a + c, b + e, x * u, y * v, by omega,
          mul_mem_homogeneousSubmodule hx hu, mul_mem_homogeneousSubmodule hy hv,
          (Algebra.TensorProduct.tmul_mul_tmul x u y v).symm⟩
      · rw [coproduct_dp]
        exact Submodule.sum_mem _ fun p hp ↦ Submodule.subset_span
          ⟨p.1, p.2, _, _, mem_antidiagonal.mp hp, dp_mem_homogeneousSubmodule _ _,
            dp_mem_homogeneousSubmodule _ _, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

open TauCeti in
/-- On a homogeneous element of total degree `d`, summing the included bidegree components
recovers the full coproduct. -/
theorem coproduct_eq_sum_homogeneousCoproduct (d : ℕ) (z : Γₙ d) :
    coproduct R M z =
      ∑ p ∈ (antidiagonal d).attach,
        TensorProduct.map (Γₙ p.val.1).subtype (Γₙ p.val.2).subtype
          (homogeneousCoproduct R M p.val.1 p.val.2
            ⟨z, by rw [mem_antidiagonal.mp p.property]; exact z.property⟩) := by
  classical
  let project : Module.End R (Γ ⊗[R] Γ) :=
    ∑ p ∈ antidiagonal d,
      TensorProduct.map (homogeneousComponent Γₙ p.1) (homogeneousComponent Γₙ p.2)
  have h : coproduct R M z ∈ LinearMap.eqLocus LinearMap.id project := by
    refine Submodule.span_le.mpr ?_ (coproduct_mem_span_homogeneousTmul R M z.property)
    rintro _ ⟨a, b, x, y, hab, hx, hy, rfl⟩
    have hp : (a, b) ∈ antidiagonal d := mem_antidiagonal.mpr hab
    change _ ∈ LinearMap.eqLocus LinearMap.id project
    simp only [LinearMap.mem_eqLocus, LinearMap.id_apply, project, LinearMap.sum_apply,
      TensorProduct.map_tmul]
    rw [Finset.sum_eq_single_of_mem (a, b) hp]
    · simp only [homogeneousComponent_apply_of_mem _ hx, homogeneousComponent_apply_of_mem _ hy]
    · intro p hp' hne
      have ha : a ≠ p.1 :=
        fun he ↦ hne ((HasAntidiagonal.antidiagonal_congr hp' hp).mpr he.symm)
      simp only [homogeneousComponent_apply_of_mem_ne _ hx ha, zero_tmul]
  rw [LinearMap.mem_eqLocus, LinearMap.id_apply] at h
  refine h.trans ?_
  simp only [project, LinearMap.sum_apply]
  rw [← Finset.sum_attach (antidiagonal d)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  obtain ⟨⟨a, b⟩, hp⟩ := p
  obtain rfl : a + b = d := mem_antidiagonal.mp hp
  rw [homogeneousCoproduct_apply, TensorProduct.map_map]
  have hc (i : ℕ) : homogeneousComponent Γₙ i = (Γₙ i).subtype ∘ₗ homogeneousProj Γₙ i := by
    ext : 1
    simp
  rw [hc, hc]

section ScalarExtension

-- The universal divided-power law lets us compare the two splittings on every scalar extension.
open TauCeti PowerSeries
open Algebra.TensorProduct (includeLeft includeRight)

variable {S : Type*} [CommSemiring S] [Algebra R S]

private theorem map_coproduct_exp (x : S ⊗[R] M) :
    PowerSeries.map (Algebra.TensorProduct.map (.id S S) (coproduct R M)).toRingHom (exp x) =
      PowerSeries.map (Algebra.TensorProduct.map (.id S S)
        (includeLeft : Γ →ₐ[R] Γ ⊗[R] Γ)).toRingHom (exp x) *
      PowerSeries.map (Algebra.TensorProduct.map (.id S S)
        (includeRight : Γ →ₐ[R] Γ ⊗[R] Γ)).toRingHom (exp x) := by
  let : CommSemiring (Γ ⊗[R] Γ) := Algebra.TensorProduct.instCommSemiring
  induction x using TensorProduct.inductionOn with
  | tmul s m =>
    ext n
    simp only [coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coeff_exp_tmul,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, coproduct_dp, tmul_sum, coeff_mul,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul, ← pow_add]
    exact Finset.sum_congr rfl fun p hp ↦ by rw [mem_antidiagonal.mp hp]
  | add x y hx hy =>
    simp only [exp_add, map_mul, hx, hy]
    exact @mul_mul_mul_comm (S ⊗[R] (Γ ⊗[R] Γ))⟦X⟧ _ _ _ _ _

private theorem coeff_exp_eq_subtype_baseChange_gamma (n : ℕ) (x : S ⊗[R] M) :
    coeff n (exp x) = (Γₙ n).subtype.baseChange S ((gamma R M n).toFun S x) := by
  let e := baseChangeHomogeneousEquiv R M S n
  let y : homogeneousSubmodule (R := S) (M := S ⊗[R] M) n :=
    ⟨dp S n x, dp_mem_homogeneousSubmodule n x⟩
  have hy : coeff n (exp x) = (Γₙ n).subtype.baseChange S (e.symm y) := by
    apply (baseChangeEquiv R M S).injective
    rw [← baseChangeEquiv_symm_dp, AlgEquiv.apply_symm_apply,
      ← coe_baseChangeHomogeneousEquiv_apply, LinearEquiv.apply_symm_apply]
  rw [gamma_toFun_eq_lTensor_coeff_exp, hy, ← LinearMap.baseChange_eq_lTensor]
  rw [← LinearMap.comp_apply ((homogeneousProj Γₙ n).baseChange S) ((Γₙ n).subtype.baseChange S),
    ← LinearMap.baseChange_comp, homogeneousProj_comp_subtype, LinearMap.baseChange_id,
    LinearMap.id_apply]

variable {A B C D : Type*} [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
  [AddCommMonoid C] [Module R C] [AddCommMonoid D] [Module R D]

/-- Combine the scalars of two base-changed tensor factors. -/
private def scalarTensorPair :
    (S ⊗[R] A) ⊗[R] (S ⊗[R] B) →ₗ[R] S ⊗[R] (A ⊗[R] B) :=
  TensorProduct.map (LinearMap.mul' R S) LinearMap.id ∘ₗ
    (TensorProduct.tensorTensorTensorComm R S A S B).toLinearMap

private theorem scalarTensorPair_tmul (s t : S) (x : A) (y : B) :
    scalarTensorPair R ((s ⊗ₜ[R] x) ⊗ₜ[R] (t ⊗ₜ[R] y)) = (s * t) ⊗ₜ[R] (x ⊗ₜ[R] y) := by
  simp [scalarTensorPair]

private theorem baseChange_map_scalarTensorPair (f : A →ₗ[R] C) (g : B →ₗ[R] D)
    (x : S ⊗[R] A) (y : S ⊗[R] B) :
    (TensorProduct.map f g).baseChange S (scalarTensorPair R (x ⊗ₜ[R] y)) =
      scalarTensorPair R (f.baseChange S x ⊗ₜ[R] g.baseChange S y) := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, add_tmul, hx, hx']
  | tmul s a =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, tmul_add, hy, hy']
    | tmul t b => simp [scalarTensorPair_tmul]

private theorem map_includeLeft_mul_map_includeRight (x y : S ⊗[R] Γ) :
    Algebra.TensorProduct.map (.id S S) (includeLeft : Γ →ₐ[R] Γ ⊗[R] Γ) x *
        Algebra.TensorProduct.map (.id S S) (includeRight : Γ →ₐ[R] Γ ⊗[R] Γ) y =
      scalarTensorPair R (x ⊗ₜ[R] y) := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, add_mul, add_tmul, hx, hx']
  | tmul s x =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, mul_add, tmul_add, hy, hy']
    | tmul t y =>
      simp [scalarTensorPair_tmul, Algebra.TensorProduct.tmul_mul_tmul]

private theorem homogeneousCoproduct_baseChange_gamma (a b : ℕ) (x : S ⊗[R] M) :
    (homogeneousCoproduct R M a b).baseChange S ((gamma R M (a + b)).toFun S x) =
      scalarTensorPair R ((gamma R M a).toFun S x ⊗ₜ[R] (gamma R M b).toFun S x) := by
  have h := congrArg (coeff (a + b)) (map_coproduct_exp R M x)
  simp only [coeff_mul, coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    map_includeLeft_mul_map_includeRight, coeff_exp_eq_subtype_baseChange_gamma] at h
  have hmap : (Algebra.TensorProduct.map (.id S S) (coproduct R M)).toLinearMap =
      ((coproduct R M).toLinearMap).baseChange S := by
    ext : 2
    ext z : 1
    simp
  simp only [homogeneousCoproduct, LinearMap.baseChange_comp, LinearMap.comp_apply]
  rw [← hmap, AlgHom.toLinearMap_apply, h, map_sum]
  simp only [baseChange_map_scalarTensorPair, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
  have hab : (a, b) ∈ antidiagonal (a + b) := mem_antidiagonal.mpr rfl
  rw [Finset.sum_eq_single_of_mem (a, b) hab]
  · simp [homogeneousProj_comp_subtype]
  · intro p hp hne
    have ha : p.1 ≠ a := fun he ↦ hne ((HasAntidiagonal.antidiagonal_congr hp hab).mpr he)
    have hz : homogeneousProj Γₙ a ∘ₗ (Γₙ p.1).subtype = 0 :=
      LinearMap.ext fun z ↦ homogeneousProj_apply_of_mem_ne _ z.property ha
    simp [hz]

private theorem mulEquiv_baseChange_diagonalLaw (a b : ℕ) (x : S ⊗[R] M) :
    (TensorPower.mulEquiv (R := R) (M := M) (n := a) (m := b)).toLinearMap.baseChange S
        (scalarTensorPair R ((TensorPower.diagonalLaw R M a).toFun S x ⊗ₜ[R]
          (TensorPower.diagonalLaw R M b).toFun S x)) =
      (TensorPower.diagonalLaw R M (a + b)).toFun S x := by
  classical
  obtain ⟨n, s, m, rfl⟩ := TensorProduct.exists_sum_tmul_eq x
  simp only [TensorPower.diagonalLaw_toFun_sum_tmul, Fintype.piFinset_univ,
    sum_tmul, tmul_sum, map_sum, scalarTensorPair_tmul, LinearMap.baseChange_tmul,
    LinearEquiv.coe_toLinearMap]
  rw [Finset.sum_comm]
  refine (Fintype.sum_prod_type (fun uv : (Fin a → Fin n) × (Fin b → Fin n) ↦
    ((∏ i, s (uv.1 i)) * ∏ i, s (uv.2 i)) ⊗ₜ[R] TensorPower.mulEquiv
      (PiTensorProduct.tprod R (m ∘ uv.1) ⊗ₜ[R]
        PiTensorProduct.tprod R (m ∘ uv.2)))).symm.trans ?_
  refine Fintype.sum_equiv (Fin.appendEquiv a b) _ _ fun ⟨u, v⟩ ↦ ?_
  have happ : Fin.append (m ∘ u) (m ∘ v) = fun i ↦ m (Fin.append u v i) :=
    funext fun i ↦ Fin.addCases (fun j ↦ by simp) (fun j ↦ by simp) i
  simp only [Fin.appendEquiv_apply, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    ← TensorPower.gMul_def,
    TensorPower.tprod_mul_tprod, happ]

private theorem mulEquiv_map_toTensorPower_homogeneousCoproduct (a b : ℕ) :
    TensorPower.mulEquiv.toLinearMap ∘ₗ TensorProduct.map
          (toTensorPower (R := R) (M := M) a) (toTensorPower b) ∘ₗ
        homogeneousCoproduct R M a b = toTensorPower (a + b) := by
  apply toTensorPower_unique
  intro T _ _ x
  simp only [LinearMap.baseChange_comp, LinearMap.comp_apply, homogeneousCoproduct_baseChange_gamma,
    baseChange_map_scalarTensorPair, toTensorPower_baseChange_gamma]
  exact mulEquiv_baseChange_diagonalLaw R M a b x

end ScalarExtension

section Naturality

open TauCeti

variable {R M} {N : Type*} [AddCommMonoid N] [Module R N]

/-- Splitting homogeneous divided powers commutes with a linear map on the underlying modules. -/
theorem homogeneousCoproduct_comp_map (a b : ℕ) (f : M →ₗ[R] N) :
    homogeneousCoproduct R N a b ∘ₗ mapHomogeneousSubmodule f (a + b) =
      TensorProduct.map (mapHomogeneousSubmodule f a) (mapHomogeneousSubmodule f b) ∘ₗ
        homogeneousCoproduct R M a b := by
  refine LinearMap.ext fun x ↦ ?_
  have h := AlgHom.congr_fun (coproduct_comp_map f) (x : DividedPowerAlgebra R M)
  simp only [AlgHom.comp_apply, ← AlgHom.toLinearMap_apply (Algebra.TensorProduct.map _ _),
    Algebra.TensorProduct.toLinearMap_map, TensorProduct.AlgebraTensorModule.map_eq] at h
  simp only [LinearMap.comp_apply, homogeneousCoproduct_apply, coe_mapHomogeneousSubmodule_apply,
    h, TensorProduct.map_map, homogeneousProj_comp_map]

end Naturality

end DividedPowerAlgebra

namespace TensorPower

open DividedPowerAlgebra

variable (R : Type*) [CommSemiring R] (M : Type*) [AddCommMonoid M] [Module R M]
  [Module.Free R M]

/-- Split a symmetric tensor of degree `a+b` into symmetric tensors of degrees `a` and `b`,
using the homogeneous divided-power coproduct. -/
def symmetricTensorsCoproduct (a b : ℕ) :
    symmetricTensors R M (a + b) →ₗ[R] symmetricTensors R M a ⊗[R] symmetricTensors R M b :=
  LinearEquiv.arrowCongr (symmetricTensorEquiv R M (a + b))
    (TensorProduct.congr (symmetricTensorEquiv R M a) (symmetricTensorEquiv R M b))
    (homogeneousCoproduct R M a b)

/-- The free-module comparison intertwines the coproduct with its symmetric-tensor realization. -/
theorem symmetricTensorsCoproduct_symmetricTensorEquiv (a b : ℕ)
    (z : homogeneousSubmodule (R := R) (M := M) (a + b)) :
    symmetricTensorsCoproduct R M a b (symmetricTensorEquiv R M (a + b) z) =
      TensorProduct.map (symmetricTensorEquiv R M a).toLinearMap
        (symmetricTensorEquiv R M b).toLinearMap (homogeneousCoproduct R M a b z) := by
  rw [symmetricTensorsCoproduct, LinearEquiv.arrowCongr_apply, LinearEquiv.symm_apply_apply]
  simpa only [LinearEquiv.coe_toLinearMap] using
    LinearMap.congr_fun (TensorProduct.toLinearMap_congr
      (symmetricTensorEquiv R M a) (symmetricTensorEquiv R M b))
      (homogeneousCoproduct R M a b z)

/-- Including both symmetric factors in their tensor powers identifies the coproduct with
splitting the ordinary tensor power into its first `a` and last `b` factors. -/
theorem map_subtype_symmetricTensorsCoproduct (a b : ℕ) (t : symmetricTensors R M (a + b)) :
    TensorProduct.map (symmetricTensors R M a).subtype (symmetricTensors R M b).subtype
        (symmetricTensorsCoproduct R M a b t) =
      TensorPower.mulEquiv.symm (t : TensorPower R (a + b) M) := by
  obtain ⟨z, rfl⟩ := (symmetricTensorEquiv R M (a + b)).surjective t
  have h (d : ℕ) :
      (symmetricTensors R M d).subtype ∘ₗ (symmetricTensorEquiv R M d).toLinearMap =
        toTensorPower d := by
    ext : 1
    simp
  apply TensorPower.mulEquiv.injective
  rw [symmetricTensorsCoproduct_symmetricTensorEquiv, TensorProduct.map_map, h, h]
  simp only [LinearEquiv.apply_symm_apply, symmetricTensorEquiv_apply, coe_symmetricTensorMap_apply]
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using
    LinearMap.congr_fun (mulEquiv_map_toTensorPower_homogeneousCoproduct R M a b) z

/-- On a diagonal tensor, splitting the tensor factors has coefficient one. -/
@[simp]
theorem symmetricTensorsCoproduct_tprod_const (a b : ℕ) (x : M) :
    symmetricTensorsCoproduct R M a b
        ⟨PiTensorProduct.tprod R (fun _ ↦ x), tprod_const_mem_symmetricTensors (n := a + b) x⟩ =
      ⟨PiTensorProduct.tprod R (fun _ ↦ x), tprod_const_mem_symmetricTensors (n := a) x⟩ ⊗ₜ[R]
        ⟨PiTensorProduct.tprod R (fun _ ↦ x), tprod_const_mem_symmetricTensors (n := b) x⟩ := by
  have h : symmetricTensorEquiv R M (a + b)
      ⟨dp R (a + b) x, dp_mem_homogeneousSubmodule _ _⟩ =
      ⟨PiTensorProduct.tprod R (fun _ ↦ x), tprod_const_mem_symmetricTensors x⟩ := by
    simpa only [symmetricTensorEquiv_apply] using symmetricTensorMap_dp (R := R) (a + b) x
  rw [← h, symmetricTensorsCoproduct_symmetricTensorEquiv]
  simp only [homogeneousCoproduct_dp, TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap,
    symmetricTensorEquiv_apply, symmetricTensorMap_dp]

variable {R M} in
/-- Splitting symmetric tensors of free modules is natural in the coefficient module. -/
theorem symmetricTensorsCoproduct_comp_map {N : Type*} [AddCommMonoid N] [Module R N]
    [Module.Free R N] (a b : ℕ) (f : M →ₗ[R] N) :
    symmetricTensorsCoproduct R N a b ∘ₗ mapSymmetricTensors f (a + b) =
      TensorProduct.map (mapSymmetricTensors f a) (mapSymmetricTensors f b) ∘ₗ
        symmetricTensorsCoproduct R M a b := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨z, rfl⟩ := (symmetricTensorEquiv R M (a + b)).surjective x
  have h (d : ℕ) :
      (symmetricTensorEquiv R N d).toLinearMap ∘ₗ mapHomogeneousSubmodule f d =
        mapSymmetricTensors f d ∘ₗ (symmetricTensorEquiv R M d).toLinearMap := by
    refine LinearMap.ext fun y ↦ ?_
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, symmetricTensorEquiv_apply] using
      LinearMap.congr_fun (symmetricTensorMap_comp_mapHomogeneousSubmodule d f) y
  have hz := LinearMap.congr_fun (h (a + b)) z
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hz
  have hcop := LinearMap.congr_fun (homogeneousCoproduct_comp_map a b f) z
  simp only [LinearMap.comp_apply] at hcop
  simp only [LinearMap.comp_apply, ← hz, symmetricTensorsCoproduct_symmetricTensorEquiv, hcop,
    TensorProduct.map_map, h]

end TensorPower
