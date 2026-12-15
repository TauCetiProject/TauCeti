/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.IntegralOrder.Ideles.Basic
public import TauCeti.RingTheory.PicardGroup.BaseChange
import Mathlib.Algebra.Algebra.Subalgebra.Pointwise
import TauCeti.Algebra.Algebra.Subalgebra.Span
import TauCeti.Algebra.Module.Lattice
import TauCeti.LinearAlgebra.TensorProduct.Submodule
import TauCeti.RingTheory.QuasiFinite.Basic

/-!
# Finite ideles and the Picard group of an order

For a commutative order `Λ` in an algebra `E` over the fraction field `F` of a Dedekind
domain `A`, a finite idele `α` determines the invertible ideal `E ∩ ∏ᵥ αᵥ Λᵥ`. In particular,
for a transported toral order this uses its own local units, including at the conductor.
The construction works for split algebras as well as fields.

* `TauCeti.OrderIdeles.toInvertibleSubmodule` equips the idele lattice with its action by
  the order and its multiplicative inverse. When `E` is the fraction field of `Λ`, Mathlib's
  `FractionalIdeal.unitsMulEquivSubmodule` identifies the target with the group of invertible
  fractional ideals.
* `TauCeti.OrderIdeles.quotientEquivPic` identifies the quotient by principal and unit ideles
  with `CommRing.Pic Λ`. It uses Mathlib's `Submodule.unitsToPic` and its exact sequence.
  Each invertible ideal admits local generators because the completed orders are semilocal.

## References

* I. Khayutin, *Joint equidistribution of CM points*, Ann. of Math. 189 (2019),
  §2.4.4, Remark 2.7 and Definition 2.8.
-/

public section
noncomputable section

open IsDedekindDomain Submodule
open scoped Pointwise

namespace TauCeti.OrderIdeles

open IntegralOrder

variable {A : Type*} [CommRing A] [IsDedekindDomain A]
  {F : Type*} [Field F] [Algebra A F] [IsFractionRing A F]
  {E : Type*} [CommRing E] [Algebra A E] [Algebra F E] [IsScalarTower A F E]
  {Λ : Subalgebra A E}

private theorem lattice_one_of_span (hΛ : span F (Λ : Set E) = ⊤) :
    lattice F Λ 1 = Λ.toSubmodule := by
  by_cases hA : IsField A
  · have hs := (IsFractionRing.surjective_iff_isField (R := A) (K := F)).mpr hA
    have ht := restrictScalars_span A F hs (Λ.toSubmodule : Set E)
    rw [span_eq, Subalgebra.coe_toSubmodule, hΛ, restrictScalars_top] at ht
    rw [← ht, eq_top_iff]
    exact fun x _ ↦ mem_lattice_iff.mpr fun v ↦
      (Ring.not_isField_of_ne_of_ne v.ne_bot v.isPrime.ne_top hA).elim
  exact lattice_one hA

/-- Multiplication of finite ideles induces multiplication of their intersection lattices. -/
theorem lattice_mul (hΛ : span F (Λ : Set E) = ⊤) (α β : FiniteIdeles F Λ) :
    lattice F Λ (α * β) = lattice F Λ α * lattice F Λ β := by
  by_cases hA : IsField A
  · have h (γ : FiniteIdeles F Λ) : γ = 1 :=
      RestrictedProduct.ext _ _ fun v ↦
        (Ring.not_isField_of_ne_of_ne v.ne_bot v.isPrime.ne_top hA).elim
    rw [h α, h β, one_mul, lattice_one_of_span hΛ]
    exact (Subalgebra.isIdempotentElem_toSubmodule Λ).symm
  rw [eq_iff_forall_baseChange_adicCompletionIntegers_eq F hA]
  intro v
  simp only [baseChange_mul, baseChange_lattice hΛ, RestrictedProduct.mul_apply, Units.smul_def,
    Units.val_mul, ← span_singleton_mul]
  rw [mul_mul_mul_comm, span_mul_span, Set.singleton_mul_singleton,
    (Subalgebra.isIdempotentElem_toSubmodule _).eq]

/-- The invertible `Λ`-submodule of `E` cut out by a finite idele. Its inverse is the
intersection lattice of the inverse idele. -/
def toInvertibleSubmodule (hΛ : span F (Λ : Set E) = ⊤) :
    FiniteIdeles F Λ →* (Submodule Λ E)ˣ :=
  MonoidHom.toHomUnits
    { toFun α :=
        { (lattice F Λ α).toAddSubmonoid with
          smul_mem' := fun a x hx ↦ by
            rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]
            exact mul_mem_lattice hx a.property }
      map_one' := by
        apply restrictScalars_injective A
        rw [Subalgebra.restrictScalars_one]
        exact lattice_one_of_span hΛ
      map_mul' := fun α β ↦ by
        apply restrictScalars_injective A
        rw [restrictScalars_mul]
        exact lattice_mul hΛ α β }

/-- Forgetting the action of the order recovers the intersection lattice. -/
@[simp]
theorem restrictScalars_toInvertibleSubmodule (hΛ : span F (Λ : Set E) = ⊤)
    (α : FiniteIdeles F Λ) :
    (toInvertibleSubmodule hΛ α).val.restrictScalars A = lattice F Λ α := by
  ext
  rfl

/-- Membership of the invertible ideal is the lattice condition at every finite place. -/
@[simp]
theorem mem_toInvertibleSubmodule (hΛ : span F (Λ : Set E) = ⊤)
    {α : FiniteIdeles F Λ} {x : E} :
    x ∈ (toInvertibleSubmodule hΛ α).val ↔ x ∈ lattice F Λ α :=
  Iff.rfl

/-- A principal idele maps to the principal ideal with the same generator. -/
@[simp]
theorem toInvertibleSubmodule_principal (hΛ : span F (Λ : Set E) = ⊤) (b : Eˣ) :
    toInvertibleSubmodule hΛ (principal F Λ hΛ b) =
      Units.map (spanSingleton Λ).toMonoidHom b := by
  apply Units.ext
  apply restrictScalars_injective A
  rw [restrictScalars_toInvertibleSubmodule, ← mul_one (principal F Λ hΛ b),
    lattice_principal_mul hΛ, lattice_one_of_span hΛ, Units.coe_map]
  ext x
  rw [restrictScalars_mem]
  exact (mem_pointwise_smul_iff_inv_smul_mem (g := b)).trans
    (Λ.mem_span_singleton_iff_inv_mul_mem b).symm

/-- Two generators give the same ideal precisely up to local units of the order. -/
theorem ker_toInvertibleSubmodule (hΛ : span F (Λ : Set E) = ⊤) :
    (toInvertibleSubmodule hΛ).ker = unitIdeles F Λ := by
  ext α
  rw [MonoidHom.mem_ker, ← map_one (toInvertibleSubmodule hΛ), eq_comm,
    Units.ext_iff, ← restrictScalars_inj A, restrictScalars_toInvertibleSubmodule,
    restrictScalars_toInvertibleSubmodule, lattice_eq_lattice_iff hΛ, inv_one, one_mul]

/-- An invertible ideal of an order agrees with the order at almost every finite place. -/
theorem eventually_baseChange_eq_of_invertible (hΛ : IsOrder F Λ) (I : (Submodule Λ E)ˣ) :
    ∀ᶠ v : HeightOneSpectrum A in Filter.cofinite,
      (I.val.restrictScalars A).baseChange (v.adicCompletionIntegers F) =
        (Λ.baseChange (v.adicCompletionIntegers F)).toSubmodule := by
  have := hΛ.finite
  have h (J : (Submodule Λ E)ˣ) :=
    eventually_baseChange_le (N := Λ.toSubmodule) ((fg_unit J).restrictScalars (R := A))
      hΛ.span_eq_top
  filter_upwards [h I, h I⁻¹] with v hI hJ
  rw [Subalgebra.toSubmodule_baseChange]
  refine le_antisymm hI ?_
  -- Multiplying the containment for the inverse ideal by the ideal gives the reverse one.
  have hle := Submodule.smul_mono (le_refl
    ((I.val.restrictScalars A).baseChange (v.adicCompletionIntegers F))) hJ
  simpa only [smul_eq_mul, ← baseChange_mul, ← Subalgebra.restrictScalars_one,
    ← restrictScalars_mul, Units.mul_inv, mul_one] using hle

/-- Every invertible ideal has an idelic generator. The components may be chosen independently
because any generator at a place where the ideal equals the order is a local unit. -/
theorem toInvertibleSubmodule_surjective (hΛ : IsOrder F Λ) :
    Function.Surjective (toInvertibleSubmodule hΛ.span_eq_top) := by
  intro I
  by_cases hA : IsField A
  · -- In the field case the order fills the algebra and its only invertible ideal is itself.
    have ht : (1 : Submodule Λ E) = ⊤ := by
      apply restrictScalars_injective A
      rw [Subalgebra.restrictScalars_one, restrictScalars_top, ← lattice_one_of_span hΛ.span_eq_top,
        eq_top_iff]
      exact fun x _ ↦ mem_lattice_iff.mpr fun v ↦
        (Ring.not_isField_of_ne_of_ne v.ne_bot v.isPrime.ne_top hA).elim
    refine ⟨1, ?_⟩
    rw [map_one]
    apply Units.ext
    simpa only [← ht, mul_one, Units.val_one] using
      (mul_top_eq_top_of_mul_eq_one _ _ I.val_inv).symm
  -- Each completed order is a finite algebra over a local ring, hence semilocal.
  have hgen (v : HeightOneSpectrum A) := by
    let S := v.adicCompletionIntegers F
    have : Module.Finite S (Λ.baseChange S) := by
      apply Module.Finite.of_fg (N := (Λ.baseChange S).toSubmodule)
      rw [Subalgebra.toSubmodule_baseChange, baseChange_eq_span]
      exact (((isOrder_iff_isFullLattice.mp hΛ).fg).map _).span
    have : Finite (MaximalSpectrum (Λ.baseChange S)) :=
      finite_maximalSpectrum_of_isIntegral_of_quasiFinite S (B := Λ.baseChange S)
    have : Subsingleton (CommRing.Pic (Λ.baseChange S)) :=
      inferInstanceAs (Subsingleton (@CommRing.Pic (Λ.baseChange S)
        (inferInstance : CommRing (Λ.baseChange S)).toCommSemiring))
    exact Λ.exists_baseChange_eq_smul_of_subsingleton_pic S I
  choose u hu using hgen
  have hu' : ∀ᶠ v in Filter.cofinite,
      u v ∈ (Λ.baseChange (v.adicCompletionIntegers F)).toSubmonoid.units := by
    filter_upwards [eventually_baseChange_eq_of_invertible hΛ I] with v hv
    rw [hu] at hv
    simpa using (Subalgebra.smul_toSubmodule_eq_smul_toSubmodule_iff
      (s := 1) (t := u v)).mp ((one_smul _ _).trans hv.symm)
  refine ⟨.mk u hu', ?_⟩
  apply Units.ext
  apply restrictScalars_injective A
  rw [restrictScalars_toInvertibleSubmodule,
    eq_iff_forall_baseChange_adicCompletionIntegers_eq F hA]
  intro v
  rw [baseChange_lattice hΛ.span_eq_top]
  exact (hu v).symm

/-- The Picard class of the invertible ideal of a finite idele. -/
def toPic (hΛ : span F (Λ : Set E) = ⊤) : FiniteIdeles F Λ →* CommRing.Pic Λ :=
  (unitsToPic Λ E).comp (toInvertibleSubmodule hΛ)

/-- Evaluation of the idele class map on the intersection ideal. -/
theorem toPic_apply (hΛ : span F (Λ : Set E) = ⊤) (α : FiniteIdeles F Λ) :
    toPic hΛ α = unitsToPic Λ E (toInvertibleSubmodule hΛ α) :=
  (rfl)

/-- The principal ideles and the local units of the order generate the kernel. -/
theorem ker_toPic (hΛ : span F (Λ : Set E) = ⊤) :
    (toPic hΛ).ker = (principal F Λ hΛ).range ⊔ unitIdeles F Λ := by
  have h : (toInvertibleSubmodule hΛ).comp (principal F Λ hΛ) =
      Units.map (spanSingleton Λ).toMonoidHom := by
    ext b : 1
    exact toInvertibleSubmodule_principal hΛ b
  rw [toPic, ← MonoidHom.comap_ker, ker_unitsToPic, ← h, ← MonoidHom.map_range,
    Subgroup.comap_map_eq, ker_toInvertibleSubmodule]

/-- Every Picard class of a commutative order is represented by a finite idele. -/
theorem toPic_surjective (hΛ : IsOrder F Λ) : Function.Surjective (toPic hΛ.span_eq_top) := by
  have := isOrder_iff_isFullLattice.mp hΛ
  have := Module.Finite.of_isFullLattice (A := F) Λ.toSubmodule
  have := IsArtinianRing.of_finite F E
  have hs : Function.Surjective (unitsToPic Λ E) := by
    rw [← MonoidHom.range_eq_top, range_unitsToPic, CommRing.relPic_eq_top]
  exact hs.comp (toInvertibleSubmodule_surjective hΛ)

/-- A principal idele has trivial Picard class. -/
@[simp]
theorem toPic_principal (hΛ : span F (Λ : Set E) = ⊤) (b : Eˣ) :
    toPic hΛ (principal F Λ hΛ b) = 1 := by
  rw [← MonoidHom.mem_ker, ker_toPic]
  exact Subgroup.mem_sup_left ⟨b, rfl⟩

/-- Changing an idele by local units of the order does not change its ideal class. -/
@[simp]
theorem toPic_eq_one_of_mem_unitIdeles (hΛ : span F (Λ : Set E) = ⊤) {α : FiniteIdeles F Λ}
    (hα : α ∈ unitIdeles F Λ) : toPic hΛ α = 1 := by
  rw [← MonoidHom.mem_ker, ker_toPic]
  exact Subgroup.mem_sup_right hα

/-- Finite ideles of a commutative algebra commute componentwise. -/
instance : IsMulCommutative (FiniteIdeles F Λ) :=
  IsMulCommutative.of_comm fun a b ↦ mul_comm a b

/-- The quotient of finite ideles by principal ideles and the completed order's units
is the Picard group of the order. -/
def quotientEquivPic (hΛ : IsOrder F Λ) :
    FiniteIdeles F Λ ⧸ ((principal F Λ hΛ.span_eq_top).range ⊔ unitIdeles F Λ) ≃* CommRing.Pic Λ :=
  (QuotientGroup.quotientMulEquivOfEq (ker_toPic hΛ.span_eq_top).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (toPic_surjective hΛ))

/-- The class of an idele corresponds to the class of its intersection ideal. -/
@[simp]
theorem quotientEquivPic_mk (hΛ : IsOrder F Λ) (α : FiniteIdeles F Λ) :
    quotientEquivPic hΛ (QuotientGroup.mk α) = toPic hΛ.span_eq_top α := by
  simp only [quotientEquivPic, MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk,
    QuotientGroup.quotientKerEquivOfSurjective, QuotientGroup.quotientKerEquivOfRightInverse_apply,
    QuotientGroup.kerLift_mk]

end TauCeti.OrderIdeles
