/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module
import Mathlib.RingTheory.Flat.EquationalCriterion
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.BoundedTorsion

/-!
# Regularity and bounded torsion under flat reduction

Suppose `d` is regular and the quotient by `d` has bounded `r`-power torsion. For an
algebra flat modulo every power of `(r, d)`, multiplication by `d` is injective on
the `(r, d)`-adic completion. Indeed, bounded torsion gives a bound on the kernels
at finite levels, and flatness preserves the bound.

More generally, bounded `r`-power torsion modulo an ideal `I` passes to an algebra flat
modulo all powers of `(r) + I` provided its quotient by `I` is derived `r`-complete.
First pass the bound to the separated quotient. Its kernel is then `r`-divisible and
vanishes by derived completeness.
-/

public section

open scoped TensorProduct

variable {A T : Type*} [CommRing A] [CommRing T] [Algebra A T] {r d : A}

/-- Flatness modulo `I` preserves a bound `(I : d) ≤ K` on the kernel of multiplication
by `d` modulo `I`. -/
theorem Ideal.mem_map_of_mul_mem_map_of_flat_quotient {I K : Ideal A}
    [Module.Flat (A ⧸ I) ((A ⧸ I) ⊗[A] T)] (h : ∀ a : A, d * a ∈ I → a ∈ K)
    {x : T} (hx : algebraMap A T d * x ∈ I.map (algebraMap A T)) :
    x ∈ K.map (algebraMap A T) := by
  let S := T ⧸ I.map (algebraMap A T)
  have : Module.Flat (A ⧸ I) S := Module.Flat.of_linearEquiv
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor T I).toLinearEquiv
  have hdx : Ideal.Quotient.mk I d • (Ideal.Quotient.mk (I.map (algebraMap A T)) x) = 0 := by
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_quotient_map_quotient, ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hx
  obtain ⟨k, a, y, hy, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := fun _ : Unit ↦ Ideal.Quotient.mk I d)
    (x := fun _ : Unit ↦ Ideal.Quotient.mk (I.map (algebraMap A T)) x) (by simpa using hdx)
  dsimp only at hy ha
  have hle : I ≤ K := fun a ha ↦ h a (I.mul_mem_left d ha)
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.factor_mk (Ideal.map_mono hle),
    hy (), map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (a () j)
  have hdb : d * b ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, hb]
    simpa using ha j
  rw [← hb, Algebra.smul_def, Ideal.Quotient.algebraMap_quotient_map_quotient, map_mul,
    Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_map_of_mem _ (h b hdb)), zero_mul]

/-- Bounded torsion modulo a regular element controls its kernel at finite levels
of the two-generator adic filtration. -/
theorem IsRegular.mem_pow_of_mul_mem_pow {k : ℕ} (hd : IsRegular d) (n : ℕ)
    (hb : ∀ x : A, d ∣ r ^ (n + k) * x → d ∣ r ^ k * x) (a : A)
    (ha : d * a ∈ (Ideal.span {r} ⊔ Ideal.span {d}) ^ (n + k + (n + 1))) :
    a ∈ (Ideal.span {r} ⊔ Ideal.span {d}) ^ n := by
  obtain ⟨b, hb', c, hc, hbc⟩ := Submodule.mem_sup.mp (Ideal.sup_pow_add_le_pow_sup_pow ha)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hb' hc
  obtain ⟨b, rfl⟩ := hb'
  obtain ⟨c, rfl⟩ := hc
  have hdiv : d ∣ r ^ (n + k) * b := by
    rw [eq_sub_of_add_eq hbc]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero n)) _)
  obtain ⟨z, hz⟩ := hb _ hdiv
  have he : a = r ^ n * z + d ^ n * c := by
    apply hd.left
    dsimp only
    rw [← hbc, pow_add, mul_assoc, hz, pow_succ', mul_add, mul_left_comm (r ^ n), mul_assoc]
  rw [he]
  refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ ?_) (Ideal.mul_mem_right _ _ ?_)
  · exact Ideal.pow_mem_pow (Submodule.mem_sup_left (Ideal.mem_span_singleton_self r)) n
  · exact Ideal.pow_mem_pow (Submodule.mem_sup_right (Ideal.mem_span_singleton_self d)) n

/-- If `d` is regular and the quotient by `d` has bounded `r`-power torsion, then `d`
is regular on the `(r, d)`-adic completion of every algebra flat modulo all powers
of `(r, d)`. -/
theorem IsRegular.adicCompletion_map_of_flat_quotient {k : ℕ} (hd : IsRegular d)
    (hb : ∀ m (x : A), d ∣ r ^ m * x → d ∣ r ^ k * x)
    (hflat : ∀ n : ℕ, Module.Flat (A ⧸ (Ideal.span {r} ⊔ Ideal.span {d}) ^ n)
      ((A ⧸ (Ideal.span {r} ⊔ Ideal.span {d}) ^ n) ⊗[A] T)) :
    IsRegular (algebraMap A
      (AdicCompletion ((Ideal.span {r} ⊔ Ideal.span {d}).map (algebraMap A T)) T) d) := by
  let J := Ideal.span {r} ⊔ Ideal.span {d}
  let K := J.map (algebraMap A T)
  rw [← isLeftRegular_iff_isRegular, isLeftRegular_iff_right_eq_zero_of_mul]
  intro x
  obtain ⟨x, rfl⟩ := AdicCompletion.mk_surjective K T x
  intro hx
  refine AdicCompletion.ext_evalₐ fun n ↦ ?_
  let m := n + k + (n + 1)
  have hnm : n ≤ m := (Nat.le_add_right n k).trans (Nat.le_add_right _ _)
  have hm := congrArg (AdicCompletion.evalₐ K m) hx
  rw [map_mul, AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_mk,
    map_zero, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hm
  rw [AdicCompletion.evalₐ_mk, map_zero, ← AdicCompletion.Ideal.mk_eq_mk K hnm,
    Ideal.Quotient.eq_zero_iff_mem]
  change _ ∈ (J.map (algebraMap A T)) ^ n
  change _ ∈ (J.map (algebraMap A T)) ^ m at hm
  rw [← Ideal.map_pow] at hm ⊢
  have := hflat m
  exact Ideal.mem_map_of_mul_mem_map_of_flat_quotient
    (hd.mem_pow_of_mul_mem_pow n (hb (n + k))) hm

open scoped Pointwise

/-- In a flat reduction modulo `(r^(m+n)) + I`, the bound on `r`-power torsion modulo `I`
gives a bound on the kernel of multiplication by `r^m` after projection to level `n`. -/
theorem Ideal.pow_mul_mem_sup_map {I : Ideal A} {k m n : ℕ}
    (hb : ∀ a : A, r ^ m * a ∈ I → r ^ k * a ∈ I)
    [Module.Flat (A ⧸ (Ideal.span {r} ^ (m + n) ⊔ I))
      ((A ⧸ (Ideal.span {r} ^ (m + n) ⊔ I)) ⊗[A] T)]
    {x : T} (hx : algebraMap A T r ^ m * x ∈
      Ideal.span {algebraMap A T r} ^ (m + n) ⊔ I.map (algebraMap A T)) :
    algebraMap A T r ^ k * x ∈ Ideal.span {algebraMap A T r} ^ n ⊔ I.map (algebraMap A T) := by
  let L := Ideal.span {r} ^ n ⊔ I
  let K := L.colon {r ^ k}
  have hx' : algebraMap A T (r ^ m) * x ∈ (Ideal.span {r} ^ (m + n) ⊔ I).map
      (algebraMap A T) := by
    simpa only [map_pow, Ideal.map_sup, Ideal.map_pow, Ideal.map_span, Set.image_singleton]
      using hx
  have ht : x ∈ K.map (algebraMap A T) := by
    refine Ideal.mem_map_of_mul_mem_map_of_flat_quotient (fun a ha ↦ ?_) hx'
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp ha
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hu
    obtain ⟨c, rfl⟩ := hu
    have hv' : r ^ m * (a - r ^ n * c) ∈ I := by
      rw [mul_sub, ← mul_assoc, ← pow_add, ← huv, add_sub_cancel_left]
      exact hv
    rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm, ← sub_add_cancel a (r ^ n * c),
      mul_add]
    refine add_mem (Submodule.mem_sup_right (hb _ hv')) (Submodule.mem_sup_left ?_)
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hle : Ideal.span {r ^ k} * K ≤ L := by
    rw [Ideal.span_singleton_mul_le_iff]
    intro z hz
    rw [mul_comm]
    exact Submodule.mem_colon_singleton.mp hz
  have hm := Ideal.map_mono (f := algebraMap A T) hle
  rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton, map_pow,
    Ideal.span_singleton_mul_le_iff] at hm
  simpa only [L, Ideal.map_sup, Ideal.map_pow, Ideal.map_span, Set.image_singleton] using hm x ht

/-- Bounded `r`-power torsion modulo `I` passes to an algebra flat modulo every power of
`(r) + I` if its quotient by `I` is derived `r`-complete. -/
theorem Ideal.bounded_torsion_of_flat_quotient {I : Ideal A} {k : ℕ}
    (hb : ∀ m (x : A), r ^ m * x ∈ I → r ^ k * x ∈ I)
    (hflat : ∀ n : ℕ, Module.Flat (A ⧸ (Ideal.span {r} ⊔ I) ^ n)
      ((A ⧸ (Ideal.span {r} ⊔ I) ^ n) ⊗[A] T))
    (hc : TauCeti.IsDerivedComplete (Ideal.span {algebraMap A T r}) (T ⧸ I.map (algebraMap A T))) :
    ∀ m (x : T), algebraMap A T r ^ m * x ∈ I.map (algebraMap A T) →
      algebraMap A T r ^ k * x ∈ I.map (algebraMap A T) := by
  let p := algebraMap A T r
  let L := I.map (algebraMap A T)
  let K := ⨅ n : ℕ, Ideal.span {p} ^ n ⊔ L
  have hL : L ≤ K := le_iInf fun _ ↦ le_sup_right
  have hK (m : ℕ) (x : T) (hx : p ^ m * x ∈ K) : p ^ k * x ∈ K := by
    refine Ideal.mem_iInf.mpr fun n ↦ ?_
    let U := (Ideal.span {r} ⊔ I) ^ (m + n + 1)
    let V := Ideal.span {r} ^ (m + n) ⊔ I
    have hle : U ≤ V := Ideal.sup_pow_add_le_pow_sup_pow.trans (by rw [pow_one])
    let := (Ideal.Quotient.factor hle).toAlgebra
    have : IsScalarTower A (A ⧸ U) (A ⧸ V) :=
      IsScalarTower.of_algebraMap_eq' (Ideal.Quotient.factor_comp_mk hle).symm
    have : Module.Flat (A ⧸ U) ((A ⧸ U) ⊗[A] T) := hflat _
    have : Module.Flat (A ⧸ V) ((A ⧸ V) ⊗[A] T) := Module.Flat.of_linearEquiv
      (TensorProduct.AlgebraTensorModule.cancelBaseChange A (A ⧸ U) (A ⧸ V) (A ⧸ V) T).symm
    exact Ideal.pow_mul_mem_sup_map (hb m) (Ideal.mem_iInf.mp hx (m + n))
  let g := (Ideal.Quotient.factorₐ T hL).toLinearMap
  have hinj : Function.Injective g := by
    refine hc.injective_of_ker_le_of_bounded_torsion (k := k)
      (Ideal.mem_span_singleton_self p) g ?_ ?_
    · intro z hz
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      change Ideal.Quotient.mk K x = 0 at hz
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp
        (Ideal.mem_iInf.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz) (k + 1))
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hu
      obtain ⟨y, rfl⟩ := hu
      refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
        ⟨Ideal.Quotient.mk L y, Submodule.mem_top, ?_⟩
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hv, add_zero]
      rfl
    · intro z hz
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hK _ x (Ideal.Quotient.eq_zero_iff_mem.mp hz))
  intro m x hx
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  apply hinj
  rw [map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hK m x (hL hx))

/-- Completing along a finitely generated ideal preserves flatness of the reductions
modulo its powers, since these reductions do not change. -/
theorem AdicCompletion.flat_quotient_of_flat_quotient {I : Ideal A} (hI : I.FG)
    {n : ℕ} (hflat : Module.Flat (A ⧸ I ^ n) ((A ⧸ I ^ n) ⊗[A] T)) :
    Module.Flat (A ⧸ I ^ n)
      ((A ⧸ I ^ n) ⊗[A] AdicCompletion (I.map (algebraMap A T)) T) := by
  exact Module.Flat.of_linearEquiv (LinearEquiv.extendScalarsOfSurjective
    (Ideal.Quotient.mk_surjective (I := I ^ n))
    ((TensorProduct.quotTensorEquivQuotSMul _ _).trans
      ((AdicCompletion.quotientPowSMulTopEquiv hI n).trans
        (TensorProduct.quotTensorEquivQuotSMul T _).symm)))
