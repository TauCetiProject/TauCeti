/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.AdicCompletion.AlgHom

import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.Algebra.Module.Projective.Vanishing
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Multiplicity
import TauCeti.RingTheory.FiniteType.PointSeparation
import TauCeti.RingTheory.Ideal.Maps

/-!
# Detection by lifts of residue points

Let `R` be a `p`-adically complete ring whose reduction `R ⧸ p` is an algebraically closed field
`k`, for instance the Witt vectors `W(k)`, and let `C` be an `R`-algebra whose special fibre
`k ⊗[R] C` is reduced and of finite type over `k`, for instance the coordinate ring of a smooth
affine scheme over `W(k)`. Write `C^∧` for the `p`-adic completion of `C`. Choose, for every
`k`-point `a` of `C`, an `R`-point `P a` of `C` lifting it. Each `P a` extends to `C^∧` and then to
`C^∧[1/p] → L` for any `R`-algebra `L` into which `R` embeds and in which `p` is a unit, such as the
fraction field of `W(k)`: this is `TauCeti.awaySpecialization`.

These specializations detect the elements of `C^∧[1/p]`
(`TauCeti.eq_zero_of_forall_awaySpecialization_eq_zero`), and more generally of a projective
`C^∧[1/p]`-module such as a finite locally free one: an element whose image in the base change along
every `P a` vanishes is zero (`TauCeti.eq_zero_of_forall_awaySpecialization_one_tmul_eq_zero`). The
lifts are arbitrary; Frobenius-compatible lifts are one choice. So sections of coefficient objects
over the generic fibre of `C^∧` can be compared through their specializations at points.

The proof clears denominators and divides out the largest power of `p`, which exists because `C^∧`
is `p`-adically separated. This leaves an element of `C^∧` with nonzero reduction in
`C^∧ ⧸ p = C ⧸ p`. By the Nullstellensatz for the reduced special fibre it is nonzero at some
`k`-point `a` (`TauCeti.exists_algHom_apply_ne_zero_of_notMem_map_ker`), so its value at `P a` is a
nonzero element of `R` modulo `p`. Algebraic closedness of `k` cannot be dropped: over `k = 𝔽_p` and
`C = W(k)[t]`, the nonzero function `t ^ p - t` vanishes at the Teichmüller lift of each of the
finitely many `𝔽_p`-points.

## Main definitions and results

* `TauCeti.awaySpecialization`: the specialization `C^∧[1/p] → L` at an `R`-point of `C`.
* `TauCeti.eq_zero_of_forall_awaySpecialization_eq_zero`: lifts of all residue points detect the
  elements of `C^∧[1/p]`.
* `TauCeti.eq_zero_of_forall_awaySpecialization_one_tmul_eq_zero` and
  `TauCeti.eq_of_forall_awaySpecialization_one_tmul_eq`: they detect the elements of a projective
  `C^∧[1/p]`-module.

## References

* M. Asakura and K. Miyatani, *Milnor K-theory, F-isocrystals and syntomic regulators*,
  arXiv:2007.14255, Lemma 3.9.
-/

public section

namespace TauCeti

open TensorProduct

variable {R C k : Type*} [CommRing R] [CommRing C] [Algebra R C] [Field k] [Algebra R k]

section Completion

variable (p : ℕ) [IsAdicComplete (Ideal.span {(p : R)}) R]

/-- The specialization `C^∧[1/p] → L` at an `R`-point `P` of `C`, where `C^∧` is the `p`-adic
completion of `C` and `p` is a unit in the `R`-algebra `L`: the extension of `P` to `C^∧`, followed
by `R → L`, extended to `C^∧[1/p]`. -/
noncomputable def awaySpecialization (P : C →ₐ[R] R) {L : Type*} [CommRing L] [Algebra R L]
    (hpL : IsUnit (p : L)) :
    Localization.Away (p : AdicCompletion (Ideal.span {(p : C)}) C) →+* L :=
  IsLocalization.Away.lift (p : AdicCompletion (Ideal.span {(p : C)}) C)
    (g := (algebraMap R L).comp (AdicCompletion.extendₐ P Ideal.span_natCast_le_comap).toRingHom)
    (by simpa using hpL)

variable {L : Type*} [CommRing L] [Algebra R L]

/-- On the `p`-adic completion `C^∧`, the specialization at `P` is the extension of `P` to `C^∧`. -/
theorem awaySpecialization_algebraMap (P : C →ₐ[R] R) (hpL : IsUnit (p : L))
    (hP : Ideal.span {(p : C)} ≤ (Ideal.span {(p : R)}).comap P)
    (z : AdicCompletion (Ideal.span {(p : C)}) C) :
    awaySpecialization p P hpL (algebraMap _ _ z) =
      algebraMap R L (AdicCompletion.extendₐ P hP z) :=
  IsLocalization.Away.lift_eq _ _ z

/-- On `C`, the specialization at `P` is `P`. -/
@[simp]
theorem awaySpecialization_algebraMap_of (P : C →ₐ[R] R) (hpL : IsUnit (p : L)) (y : C) :
    awaySpecialization p P hpL (algebraMap _ _ (AdicCompletion.of (Ideal.span {(p : C)}) C y)) =
      algebraMap R L (P y) :=
  (awaySpecialization_algebraMap p P hpL Ideal.span_natCast_le_comap _).trans
    (congrArg (algebraMap R L) (AdicCompletion.extendₐ_of P _ y))

variable [IsAlgClosed k] [Algebra.FiniteType k (k ⊗[R] C)] [IsReduced (k ⊗[R] C)]

/-- An element of the `p`-adic completion of `C` not divisible by `p` has nonzero residue at the
extension of a lift of some residue point. -/
private theorem exists_algebraMap_extendₐ_ne_zero (hk : Function.Surjective (algebraMap R k))
    (hker : RingHom.ker (algebraMap R k) = Ideal.span {(p : R)}) (P : (C →ₐ[R] k) → C →ₐ[R] R)
    (hP : ∀ a, (Algebra.ofId R k).comp (P a) = a) {z : AdicCompletion (Ideal.span {(p : C)}) C}
    (hz : ¬ (p : AdicCompletion (Ideal.span {(p : C)}) C) ∣ z) :
    ∃ a, ∀ hPa : Ideal.span {(p : C)} ≤ (Ideal.span {(p : R)}).comap (P a),
      algebraMap R k (AdicCompletion.extendₐ (P a) hPa z) ≠ 0 := by
  -- Choose `y : C` congruent to `z` modulo `p`.
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ _ z)
  obtain ⟨w, hw⟩ : (p : AdicCompletion (Ideal.span {(p : C)}) C) ∣ z - algebraMap C _ y := by
    have h₀ : z - algebraMap C _ y ∈
        RingHom.ker (AdicCompletion.evalOneₐ (Ideal.span {(p : C)})).toRingHom := by
      simp [hy, AdicCompletion.algebraMap_apply, AdicCompletion.evalOneₐ_of]
    have h := (AdicCompletion.ker_evalOneₐ_eq_map _ (Submodule.fg_span_singleton _)).le h₀
    rw [Ideal.map_span_natCast] at h
    exact Ideal.mem_span_singleton.mp h
  -- The reduction of `y` is nonzero, so `y` is nonzero at some residue point `a`.
  have hy' : y ∉ (RingHom.ker (algebraMap R k)).map (algebraMap R C) := by
    rw [hker, Ideal.map_span_natCast, Ideal.mem_span_singleton]
    rintro ⟨v, rfl⟩
    exact hz ⟨w + algebraMap C _ v, by rw [mul_add, ← hw, map_mul, map_natCast, sub_add_cancel]⟩
  obtain ⟨a, ha⟩ := exists_algHom_apply_ne_zero_of_notMem_map_ker hk hy'
  have hpk : (p : k) = 0 := by
    simpa using RingHom.mem_ker.mp (hker.ge (Ideal.mem_span_singleton_self (p : R)))
  refine ⟨a, fun hPa ↦ ?_⟩
  rw [← sub_add_cancel z (algebraMap C _ y), hw]
  simpa [hpk, AdicCompletion.algebraMap_apply] using (AlgHom.congr_fun (hP a) y).trans_ne ha

/-- **Detection by lifts.** Let `R` be `p`-adically complete with `R ⧸ p` an algebraically closed
field `k`, and let `C` be an `R`-algebra whose special fibre `k ⊗[R] C` is reduced and of finite
type over `k`. Choose for every `k`-point `a` of `C` an `R`-point `P a` lifting it. Let `L` be an
`R`-algebra into which `R` embeds and in which `p` is a unit. An element of `C^∧[1/p]`, for `C^∧`
the `p`-adic completion of `C`, whose specializations at all `P a` vanish is zero. -/
theorem eq_zero_of_forall_awaySpecialization_eq_zero (hk : Function.Surjective (algebraMap R k))
    (hker : RingHom.ker (algebraMap R k) = Ideal.span {(p : R)})
    (hL : Function.Injective (algebraMap R L)) (hpL : IsUnit (p : L))
    (P : (C →ₐ[R] k) → C →ₐ[R] R) (hP : ∀ a, (Algebra.ofId R k).comp (P a) = a)
    {x : Localization.Away (p : AdicCompletion (Ideal.span {(p : C)}) C)}
    (hx : ∀ a, awaySpecialization p (P a) hpL x = 0) : x = 0 := by
  have : IsHausdorff (Ideal.span {(p : AdicCompletion (Ideal.span {(p : C)}) C)})
      (AdicCompletion (Ideal.span {(p : C)}) C) :=
    (IsHausdorff.span_natCast_iff (R := C) (M := AdicCompletion (Ideal.span {(p : C)}) C)
      (S := AdicCompletion (Ideal.span {(p : C)}) C) p).mp inferInstance
  -- The common kernel of the specializations contracts into `p C^∧`, so it is zero.
  have hker₀ : ⨅ a, RingHom.ker (awaySpecialization p (P a) hpL) = ⊥ := by
    refine IsLocalization.Away.eq_bot_of_comap_le_span_singleton
      (s := (p : AdicCompletion (Ideal.span {(p : C)}) C)) fun z hz ↦ ?_
    rw [Ideal.mem_span_singleton]
    by_contra hpz
    obtain ⟨a, ha⟩ := exists_algebraMap_extendₐ_ne_zero p hk hker P hP hpz
    have hPa : Ideal.span {(p : C)} ≤ (Ideal.span {(p : R)}).comap (P a) :=
      (Ideal.span_singleton_le_iff_mem _).mpr (by simp)
    have hza := RingHom.mem_ker.mp (Ideal.mem_iInf.mp (Ideal.mem_comap.mp hz) a)
    rw [awaySpecialization_algebraMap p (P a) hpL hPa, ← map_zero (algebraMap R L)] at hza
    exact ha hPa (by rw [hL hza, map_zero])
  exact (Submodule.eq_bot_iff _).mp hker₀ x (Ideal.mem_iInf.mpr fun a ↦ hx a)

variable {M : Type*} [AddCommGroup M]
  [Module (Localization.Away (p : AdicCompletion (Ideal.span {(p : C)}) C)) M]
  [Module.Projective (Localization.Away (p : AdicCompletion (Ideal.span {(p : C)}) C)) M]

/-- **Detection by lifts for projective modules.** In the setting of
`TauCeti.eq_zero_of_forall_awaySpecialization_eq_zero`, an element of a projective
`C^∧[1/p]`-module, such as a finite locally free one, whose image in the base change along the
specialization at every lift `P a` vanishes is zero. -/
theorem eq_zero_of_forall_awaySpecialization_one_tmul_eq_zero
    (hk : Function.Surjective (algebraMap R k))
    (hker : RingHom.ker (algebraMap R k) = Ideal.span {(p : R)})
    (hL : Function.Injective (algebraMap R L)) (hpL : IsUnit (p : L))
    (P : (C →ₐ[R] k) → C →ₐ[R] R) (hP : ∀ a, (Algebra.ofId R k).comp (P a) = a) {x : M}
    (hx : ∀ a, letI := (awaySpecialization p (P a) hpL).toAlgebra
      (1 : L) ⊗ₜ[Localization.Away (p : AdicCompletion (Ideal.span {(p : C)}) C)] x = 0) :
    x = 0 :=
  Module.Projective.eq_zero_of_forall_one_tmul_eq_zero (L := fun _ : C →ₐ[R] k ↦ L)
    (alg := fun a ↦ (awaySpecialization p (P a) hpL).toAlgebra)
    (fun _ hb ↦ eq_zero_of_forall_awaySpecialization_eq_zero p hk hker hL hpL P hP hb) hx

/-- Two elements of a projective `C^∧[1/p]`-module with the same images in the base changes along
the specializations at all lifts `P a` are equal. -/
theorem eq_of_forall_awaySpecialization_one_tmul_eq
    (hk : Function.Surjective (algebraMap R k))
    (hker : RingHom.ker (algebraMap R k) = Ideal.span {(p : R)})
    (hL : Function.Injective (algebraMap R L)) (hpL : IsUnit (p : L))
    (P : (C →ₐ[R] k) → C →ₐ[R] R) (hP : ∀ a, (Algebra.ofId R k).comp (P a) = a) {x y : M}
    (hxy : ∀ a, letI := (awaySpecialization p (P a) hpL).toAlgebra
      (1 : L) ⊗ₜ[Localization.Away (p : AdicCompletion (Ideal.span {(p : C)}) C)] x =
        (1 : L) ⊗ₜ y) :
    x = y :=
  sub_eq_zero.mp <| eq_zero_of_forall_awaySpecialization_one_tmul_eq_zero p hk hker hL hpL P hP
    fun a ↦ by simp [tmul_sub, hxy a]

end Completion

end TauCeti
