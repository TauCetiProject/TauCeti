/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.SymmetricAlgebra.BaseChange
public import TauCeti.LinearAlgebra.SymmetricAlgebra.BaseChange
public import TauCeti.LinearAlgebra.SymmetricPower.Algebra
public import TauCeti.RingTheory.DividedPowerAlgebra.BaseChange
public import TauCeti.RingTheory.DividedPowerAlgebra.SymmetricTensor

import Mathlib.RingTheory.DividedPowers.RatAlgebra
import TauCeti.Data.Nat.Factorial.NatCast
import TauCeti.LinearAlgebra.SymmetricAlgebra.Powers

/-!
# Rational comparison of divided and symmetric powers

Over a commutative `ℚ`-algebra, the divided-power algebra is isomorphic to the symmetric
algebra, with `dp R n m` corresponding to `ι(m)^n / n!`. The comparison preserves degree,
commutes with scalar extension, and identifies Roby's homogeneous tensor map with unnormalized
symmetrization. The equivalence from invariant tensors to the symmetric power sends a tensor to
its quotient divided by `n!`; its inverse is full symmetrization.

The normalization is the one in Kings–Loeffler–Zerbes,
*Rankin–Eisenstein classes and explicit reciprocity laws*, §2.2, Remark 2.2.1.
The constructions use Mathlib's rational divided powers and Tau Ceti's Roby comparison.
-/

public section

open scoped Pointwise TensorProduct

namespace TauCeti

open _root_.DividedPowerAlgebra

/-- The lift of the degree-one embedding to the symmetric algebra sends the `n`th power
of a generator to `n!` times its divided power. -/
theorem symmetricAlgebraLift_embed_ι_pow {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] (n : ℕ) (m : M) :
    SymmetricAlgebra.lift (embed R M) (SymmetricAlgebra.ι R M m ^ n) =
      n.factorial • dp R n m := by
  rw [map_pow, SymmetricAlgebra.lift_ι_apply, embed_def, nsmul_eq_mul, natFactorial_mul_dp_eq]

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommMonoid M] [Module R M]

private noncomputable def toSymmetricAlgebraAux :
    DividedPowerAlgebra R M →ₐ[R] SymmetricAlgebra R M := by
  classical
  letI : Algebra ℚ (SymmetricAlgebra R M) :=
    ((algebraMap R (SymmetricAlgebra R M)).comp (algebraMap ℚ R)).toAlgebra
  exact lift (DividedPowers.RatAlgebra.dividedPowers ⊤) (SymmetricAlgebra.ι R M)
    (fun _ ↦ Submodule.mem_top)

private theorem toSymmetricAlgebraAux_dp (n : ℕ) (m : M) :
    toSymmetricAlgebraAux (dp R n m) =
      Ring.inverse (n.factorial : R) • SymmetricAlgebra.ι R M m ^ n := by
  classical
  simp only [toSymmetricAlgebraAux, lift_apply_dp, DividedPowers.RatAlgebra.dpow_apply,
    Submodule.mem_top, ite_true]
  rw [Algebra.smul_def, (IsUnit.natCast_factorial_of_algebra ℚ (A := R) n).map_ringInverse,
    map_natCast]

/-- Over a rational algebra, the divided-power algebra is the symmetric algebra, with
`dp R n m` corresponding to `ι(m)^n / n!`. -/
noncomputable def dividedPowerAlgebraEquivSymmetricAlgebra :
    DividedPowerAlgebra R M ≃ₐ[R] SymmetricAlgebra R M :=
  AlgEquiv.ofAlgHom toSymmetricAlgebraAux (SymmetricAlgebra.lift (embed R M))
    (SymmetricAlgebra.algHom_ext (LinearMap.ext fun m ↦ by
      simp [embed_def, toSymmetricAlgebraAux_dp]))
    (algHom_ext fun n m ↦ by
      simp only [AlgHom.comp_apply, toSymmetricAlgebraAux_dp, map_smul,
        symmetricAlgebraLift_embed_ι_pow, AlgHom.id_apply]
      exact inverse_factorial_smul_factorial_nsmul
        (IsUnit.natCast_factorial_of_algebra ℚ n) _)

/-- The rational algebra comparison sends a divided power to the corresponding power
divided by its factorial. -/
@[simp]
theorem dividedPowerAlgebraEquivSymmetricAlgebra_dp (n : ℕ) (m : M) :
    dividedPowerAlgebraEquivSymmetricAlgebra (dp R n m) =
      Ring.inverse (n.factorial : R) • SymmetricAlgebra.ι R M m ^ n := by
  rw [dividedPowerAlgebraEquivSymmetricAlgebra, AlgEquiv.ofAlgHom_apply, toSymmetricAlgebraAux_dp]

/-- The inverse rational comparison takes a power of a generator to the corresponding divided
power multiplied by its factorial. -/
@[simp]
theorem dividedPowerAlgebraEquivSymmetricAlgebra_symm_ι_pow (n : ℕ) (m : M) :
    dividedPowerAlgebraEquivSymmetricAlgebra.symm (SymmetricAlgebra.ι R M m ^ n) =
      (n.factorial : R) • dp R n m := by
  rw [dividedPowerAlgebraEquivSymmetricAlgebra, AlgEquiv.ofAlgHom_symm_apply,
    symmetricAlgebraLift_embed_ι_pow, Nat.cast_smul_eq_nsmul]

/-- The rational algebra comparison commutes with maps of the generating module. -/
@[simp]
theorem dividedPowerAlgebraEquivSymmetricAlgebra_map {N : Type*} [AddCommMonoid N] [Module R N]
    (f : M →ₗ[R] N) (x : DividedPowerAlgebra R M) :
    dividedPowerAlgebraEquivSymmetricAlgebra (map R f x) =
      SymmetricAlgebra.map R f (dividedPowerAlgebraEquivSymmetricAlgebra x) := by
  have h : dividedPowerAlgebraEquivSymmetricAlgebra.toAlgHom.comp (map R f) =
      (SymmetricAlgebra.map R f).comp dividedPowerAlgebraEquivSymmetricAlgebra.toAlgHom := by
    apply algHom_ext
    intro n m
    simp
  exact AlgHom.congr_fun h x

/-- The inverse comparison identifies the degree-one generators. -/
@[simp]
theorem dividedPowerAlgebraEquivSymmetricAlgebra_symm_ι (m : M) :
    dividedPowerAlgebraEquivSymmetricAlgebra.symm (SymmetricAlgebra.ι R M m) = dp R 1 m := by
  simpa only [pow_one, Nat.factorial_one, Nat.cast_one, one_smul] using
    dividedPowerAlgebraEquivSymmetricAlgebra_symm_ι_pow (R := R) 1 m

/-- The inverse algebra comparison is compatible with extension of scalars along any map
of rational algebras. -/
theorem baseChangeEquiv_comp_algebraTensorProductMap_dividedPowerAlgebraEquivSymmetricAlgebra_symm
    (S : Type*) [CommRing S] [Algebra R S] [Algebra ℚ S] :
    (baseChangeEquiv R M S).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id S S)
          dividedPowerAlgebraEquivSymmetricAlgebra.symm.toAlgHom) =
      dividedPowerAlgebraEquivSymmetricAlgebra.symm.toAlgHom.comp
        ((SymmetricAlgebra.scalarTensorBialgEquiv (k := R) (K := S) (M := M)).toAlgEquiv) := by
  apply Algebra.TensorProduct.ext_ring
  apply SymmetricAlgebra.algHom_ext
  refine LinearMap.ext fun m ↦ ?_
  simp

/-- The rational algebra comparison carries each homogeneous divided-power submodule
onto the corresponding homogeneous submodule of the symmetric algebra. -/
theorem map_homogeneousSubmodule_dividedPowerAlgebraEquivSymmetricAlgebra (n : ℕ) :
    (homogeneousSubmodule (R := R) (M := M) n).map
      dividedPowerAlgebraEquivSymmetricAlgebra.toLinearEquiv.toLinearMap =
        TauCeti.SymmetricAlgebra.homogeneousSubmodule R M n := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, homogeneousSubmodule_le_iff]
    intro l hl
    -- The defining monomials map to products of homogeneous powers of the same total degree.
    have hp (k : ℕ) (m : M) :
        dividedPowerAlgebraEquivSymmetricAlgebra (dp R k m) ∈
          TauCeti.SymmetricAlgebra.homogeneousSubmodule R M k := by
      rw [dividedPowerAlgebraEquivSymmetricAlgebra_dp]
      apply Submodule.smul_mem
      simpa using TauCeti.SymmetricAlgebra.prod_map_ι_mem_homogeneousSubmodule R M
        (List.replicate k m)
    rw [Submodule.mem_comap, AlgEquiv.toLinearEquiv_toLinearMap, AlgEquiv.toLinearMap_apply,
      map_list_prod, List.map_map, ← hl]
    exact SetLike.list_prod_map_mem_graded l Prod.fst _ (fun p _ ↦ hp p.1 p.2)
  · rw [← TauCeti.SymmetricAlgebra.span_range_ι_pow R M n
      (IsUnit.natCast_factorial_of_algebra ℚ n), Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    refine ⟨dividedPowerAlgebraEquivSymmetricAlgebra.symm (SymmetricAlgebra.ι R M m ^ n), ?_,
      dividedPowerAlgebraEquivSymmetricAlgebra.apply_symm_apply _⟩
    rw [dividedPowerAlgebraEquivSymmetricAlgebra_symm_ι_pow]
    exact Submodule.smul_mem _ _ (dp_mem_homogeneousSubmodule n m)

/-- The degreewise restriction of the rational algebra comparison, with domain the homogeneous
divided powers and codomain the symmetric quotient of the tensor power. -/
noncomputable def dividedPowerEquivSymmetricPower (n : ℕ) :
    homogeneousSubmodule (R := R) (M := M) n ≃ₗ[R] Sym[R]^n M :=
  ((dividedPowerAlgebraEquivSymmetricAlgebra.toLinearEquiv.submoduleMap _).trans
    (LinearEquiv.ofEq _ _
      (map_homogeneousSubmodule_dividedPowerAlgebraEquivSymmetricAlgebra n))).trans
    (SymmetricPower.equivHomogeneous n).symm

/-- Embedding the degreewise comparison in the symmetric algebra recovers the algebra
comparison on the same homogeneous element. -/
@[simp]
theorem symmetricPowerToSymmetricAlgebra_dividedPowerEquivSymmetricPower (n : ℕ)
    (x : homogeneousSubmodule (R := R) (M := M) n) :
    SymmetricPower.toSymmetricAlgebra R M n (dividedPowerEquivSymmetricPower n x) =
      dividedPowerAlgebraEquivSymmetricAlgebra (x : DividedPowerAlgebra R M) := by
  rw [← SymmetricPower.coe_equivHomogeneous_apply, dividedPowerEquivSymmetricPower]
  simp

/-- The inverse degreewise comparison agrees with the inverse algebra comparison after
embedding the symmetric power in the symmetric algebra. -/
@[simp]
theorem coe_dividedPowerEquivSymmetricPower_symm_apply (n : ℕ) (y : Sym[R]^n M) :
    ((dividedPowerEquivSymmetricPower n).symm y : DividedPowerAlgebra R M) =
      dividedPowerAlgebraEquivSymmetricAlgebra.symm
        (SymmetricPower.toSymmetricAlgebra R M n y) := by
  apply dividedPowerAlgebraEquivSymmetricAlgebra.injective
  rw [AlgEquiv.apply_symm_apply, ← symmetricPowerToSymmetricAlgebra_dividedPowerEquivSymmetricPower,
    LinearEquiv.apply_symm_apply]

/-- The degreewise rational comparison commutes with maps of the generating module. -/
@[simp]
theorem dividedPowerEquivSymmetricPower_mapHomogeneousSubmodule {N : Type*} [AddCommMonoid N]
    [Module R N] (n : ℕ) (f : M →ₗ[R] N) (x : homogeneousSubmodule (R := R) (M := M) n) :
    dividedPowerEquivSymmetricPower n (_root_.DividedPowerAlgebra.mapHomogeneousSubmodule f n x) =
      SymmetricPower.map f (dividedPowerEquivSymmetricPower n x) := by
  apply SymmetricPower.toSymmetricAlgebra_injective n
  simp

/-- In the symmetric quotient, the class of a constant word is divided by the degree factorial
when it comes from a divided-power generator. -/
@[simp]
theorem dividedPowerEquivSymmetricPower_dp (n : ℕ) (m : M) :
    dividedPowerEquivSymmetricPower n ⟨dp R n m, dp_mem_homogeneousSubmodule n m⟩ =
      Ring.inverse (n.factorial : R) • (⨂ₛ[R] _ : Fin n, m) := by
  apply SymmetricPower.toSymmetricAlgebra_injective n
  simp

/-- The inverse degreewise comparison sends a constant symmetric tensor to its divided
power multiplied by the degree factorial. -/
@[simp]
theorem dividedPowerEquivSymmetricPower_symm_tprod_const (n : ℕ) (m : M) :
    (dividedPowerEquivSymmetricPower n).symm (⨂ₛ[R] _ : Fin n, m) =
      (n.factorial : R) • ⟨dp R n m, dp_mem_homogeneousSubmodule n m⟩ := by
  apply Subtype.ext
  simp

/-- The inverse degreewise comparison commutes with extension of scalars, using the
homogeneous symmetric-algebra model of the symmetric power. -/
theorem baseChangeHomogeneousEquiv_comp_baseChange_dividedPowerEquivSymmetricPower_symm
    (S : Type*) [CommRing S] [Algebra R S] [Algebra ℚ S] (n : ℕ) :
    (baseChangeHomogeneousEquiv R M S n).toLinearMap ∘ₗ
        (dividedPowerEquivSymmetricPower (R := R) (M := M) n).symm.toLinearMap.baseChange S =
      (dividedPowerEquivSymmetricPower (R := S) (M := S ⊗[R] M) n).symm.toLinearMap ∘ₗ
        (SymmetricPower.equivHomogeneous n).symm.toLinearMap ∘ₗ
        (TauCeti.SymmetricAlgebra.homogeneousSubmoduleEquivBaseChange n).symm.toLinearMap ∘ₗ
        (SymmetricPower.equivHomogeneous n).toLinearMap.baseChange S := by
  apply LinearMap.restrictScalars_injective R
  apply TensorProduct.ext'
  intro s x
  simp only [LinearMap.restrictScalars_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.baseChange_tmul]
  apply Subtype.ext
  have h := AlgHom.congr_fun
    (baseChangeEquiv_comp_algebraTensorProductMap_dividedPowerAlgebraEquivSymmetricAlgebra_symm
      (R := R) (M := M) S)
    (s ⊗ₜ[R] SymmetricPower.toSymmetricAlgebra R M n x)
  simpa [coe_baseChangeHomogeneousEquiv_apply, ← SymmetricPower.coe_equivHomogeneous_apply] using h

/-- Over a rational algebra, the degree-`n` part is spanned by the individual divided powers
of degree `n`. -/
theorem span_range_dp_eq_homogeneousSubmodule (n : ℕ) :
    Submodule.span R (Set.range (dp R n : M → DividedPowerAlgebra R M)) =
      homogeneousSubmodule n := by
  let e : DividedPowerAlgebra R M ≃ₗ[R] SymmetricAlgebra R M :=
    dividedPowerAlgebraEquivSymmetricAlgebra.toLinearEquiv
  have hn := IsUnit.natCast_factorial_of_algebra ℚ (A := R) n
  apply Submodule.map_injective_of_injective e.injective
  rw [Submodule.map_span, map_homogeneousSubmodule_dividedPowerAlgebraEquivSymmetricAlgebra,
    ← TauCeti.SymmetricAlgebra.span_range_ι_pow R M n hn, ← Set.range_comp]
  simp only [Function.comp_def, LinearEquiv.coe_toLinearMap, e, AlgEquiv.toLinearEquiv_apply,
    dividedPowerAlgebraEquivSymmetricAlgebra_dp, Set.range_smul]
  exact Submodule.span_smul_eq_of_isUnit _ _ hn.ringInverse

/-- The Roby comparison is the rational symmetric-power comparison followed by full
symmetrization, with each permutation counted once. -/
theorem symmetricPowerToTensorPower_comp_dividedPowerEquivSymmetricPower (n : ℕ) :
    SymmetricPower.toTensorPower R (Fin n) M ∘ₗ (dividedPowerEquivSymmetricPower n).toLinearMap =
      (toTensorPower (R := R) (M := M) n) := by
  let p := homogeneousSubmodule (R := R) (M := M) n
  let generator (m : M) : p := ⟨dp R n m, dp_mem_homogeneousSubmodule n m⟩
  have hspan : Submodule.span R (Set.range generator) = ⊤ := by
    apply Submodule.map_injective_of_injective p.subtype_injective
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    exact span_range_dp_eq_homogeneousSubmodule n
  apply LinearMap.ext_on_range hspan
  intro m
  simp only [generator, p, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  simp [Fintype.card_perm,
    inverse_factorial_smul_factorial_nsmul (IsUnit.natCast_factorial_of_algebra ℚ n)]

/-- The rational comparison in the symmetric quotient is the canonical quotient of the
underlying Roby tensor divided by the degree factorial. -/
theorem dividedPowerEquivSymmetricPower_eq_inverse_factorial_smul_symmetricPowerMk (n : ℕ)
    (x : homogeneousSubmodule (R := R) (M := M) n) :
    dividedPowerEquivSymmetricPower n x =
      Ring.inverse (n.factorial : R) •
        SymmetricPower.mk R (Fin n) M (symmetricTensorMap R M n x : ⨂[R]^n M) := by
  have h := LinearMap.congr_fun (SymmetricPower.mk_comp_toTensorPower (R := R)
    (ι := Fin n) (M := M)) (dividedPowerEquivSymmetricPower n x)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, Fintype.card_fin] at h
  rw [coe_symmetricTensorMap_apply,
    ← LinearMap.congr_fun (symmetricPowerToTensorPower_comp_dividedPowerEquivSymmetricPower n) x,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h,
    inverse_factorial_smul_factorial_nsmul (IsUnit.natCast_factorial_of_algebra ℚ n)]

/-- Invariant tensors over a rational algebra identify with the symmetric quotient by
projecting and dividing by the degree factorial. Its inverse is full symmetrization. -/
noncomputable def symmetricTensorsEquivSymmetricPowerOfRatAlgebra (n : ℕ) :
    TensorPower.symmetricTensors R M n ≃ₗ[R] Sym[R]^n M :=
  LinearEquiv.ofLinearMap
    (Ring.inverse (n.factorial : R) •
      (SymmetricPower.mk R (Fin n) M ∘ₗ (TensorPower.symmetricTensors R M n).subtype))
    (symmetricTensorMap R M n ∘ₗ (dividedPowerEquivSymmetricPower n).symm.toLinearMap)
    (LinearMap.ext fun y ↦ by
      simpa using (dividedPowerEquivSymmetricPower_eq_inverse_factorial_smul_symmetricPowerMk n
        ((dividedPowerEquivSymmetricPower n).symm y)).symm)
    (LinearMap.ext fun x ↦ by
      apply Subtype.ext
      have h := LinearMap.congr_fun
        (symmetricPowerToTensorPower_comp_dividedPowerEquivSymmetricPower n)
        ((dividedPowerEquivSymmetricPower n).symm (SymmetricPower.mk R (Fin n) M x))
      have hx := TensorPower.mem_symmetricTensors.mp x.property
      simp [← h, hx, Fintype.card_perm,
        inverse_factorial_smul_factorial_nsmul (IsUnit.natCast_factorial_of_algebra ℚ n)])

/-- The comparison on invariant tensors is the quotient map divided by the degree factorial. -/
@[simp]
theorem symmetricTensorsEquivSymmetricPowerOfRatAlgebra_apply (n : ℕ)
    (x : TensorPower.symmetricTensors R M n) :
    symmetricTensorsEquivSymmetricPowerOfRatAlgebra n x =
      Ring.inverse (n.factorial : R) • SymmetricPower.mk R (Fin n) M x :=
  (rfl)

/-- The inverse comparison on the symmetric quotient is full symmetrization. -/
@[simp]
theorem coe_symmetricTensorsEquivSymmetricPowerOfRatAlgebra_symm_apply (n : ℕ) (y : Sym[R]^n M) :
    ((symmetricTensorsEquivSymmetricPowerOfRatAlgebra n).symm y : ⨂[R]^n M) =
      SymmetricPower.toTensorPower R (Fin n) M y := by
  have h := LinearMap.congr_fun (symmetricPowerToTensorPower_comp_dividedPowerEquivSymmetricPower n)
    ((dividedPowerEquivSymmetricPower n).symm y)
  simpa [symmetricTensorsEquivSymmetricPowerOfRatAlgebra] using h.symm

end TauCeti
