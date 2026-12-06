/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupHomology.Stability.CoefficientSystem
import TauCeti.LinearAlgebra.ExtendByZero

/-!
# The degree of a coefficient system

Van der Kallen's stability theorem with twisted coefficients holds for strongly central
coefficient systems of finite degree, with a stability range that grows with the degree. The
degree is defined by induction through the map `τ : ρ ⟶ Σρ` of a central system into its shift
(`TauCeti.GLCoefficientSystem.toShift`). The shift *splits* when `τ` is a split monomorphism of
coefficient systems, that is, when `Σρ = τ(ρ) ⊕ ρ'` for a subsystem `ρ'`, which is then
isomorphic to the cokernel `coker τ`. Then:

* `ρ` has degree at most `0` when it is central, its shift splits and `coker τ` is zero, so that
  `τ` is an isomorphism (`TauCeti.GLCoefficientSystem.hasDegreeLE_zero_iff_isIso`);
* `ρ` has degree at most `k + 1` when it is central, its shift splits, and `coker τ` is strongly
  central of degree at most `k`.

This is `TauCeti.GLCoefficientSystem.HasDegreeLE`. A zero system has every degree, and a system of
degree at most `k` has degree at most `l` for every `l ≥ k`
(`TauCeti.GLCoefficientSystem.HasDegreeLE.mono`). For a strongly central system the cokernel of
`τ` is automatically strongly central (`TauCeti.GLCoefficientSystem.IsStronglyCentral.coker`), so
only the splitting and the degree of `coker τ` remain to be checked
(`TauCeti.GLCoefficientSystem.IsStronglyCentral.hasDegreeLE_succ_iff`).

The two basic examples: a constant system has degree `0`, its `τ` being the identity; the standard
system of column vectors `Rⁿ` has degree `1`. For the latter, `(Σρ)_n = Rⁿ⁺¹` with `GL_n(R)`
acting on the last `n` coordinates, `τ_n v = (0; v)` has the retraction `w ↦ (w₁, …, w_n)`
forgetting the first coordinate, and the cokernel of `τ` is the first coordinate, a constant
system in all but name.

## Main definitions

* `TauCeti.GLCoefficientSystem.HasDegreeLE`: a coefficient system has degree at most `k`.

## Main results

* `TauCeti.GLCoefficientSystem.hasDegreeLE_zero_iff_isIso`: a system has degree at most `0`
  exactly when it is central and `τ` is an isomorphism.
* `TauCeti.GLCoefficientSystem.HasDegreeLE.mono`: the degree bound can be raised.
* `TauCeti.GLCoefficientSystem.hasDegreeLE_of_subsingleton`: a zero system has every degree.
* `TauCeti.GLCoefficientSystem.hasDegreeLE_zero_const`: constant systems have degree `0`.
* `TauCeti.GLCoefficientSystem.hasDegreeLE_one_standard`,
  `TauCeti.GLCoefficientSystem.not_hasDegreeLE_zero_standard`: the standard system has degree
  exactly `1` over a nontrivial ring.

## References

* W. van der Kallen, *Homology stability for linear groups*, Invent. Math. 60 (1980), 269–295,
  5.5.
* W. G. Dwyer, *Twisted homological stability for general linear groups*, Ann. of Math. (2) 111
  (1980), 239–251.
-/

public section

noncomputable section

open CategoryTheory Matrix

namespace TauCeti

namespace GLCoefficientSystem

universe u w

variable {R : Type u} [Ring R]

/-- A coefficient system **has degree at most `k`**, after van der Kallen: it is central, the map
`τ : ρ ⟶ Σρ` into its shift is a split monomorphism of coefficient systems, and the cokernel of
`τ` is zero when `k = 0`, and is strongly central of degree at most `k - 1` when `k ≥ 1`. -/
def HasDegreeLE : GLCoefficientSystem.{u, w} R → ℕ → Prop
  | ρ, 0 => ∃ hρ : ρ.IsCentral, IsSplitMono (ρ.toShift hρ) ∧
      ∀ n, Subsingleton ((coker (ρ.toShift hρ)).obj n)
  | ρ, k + 1 => ∃ hρ : ρ.IsCentral, IsSplitMono (ρ.toShift hρ) ∧
      (coker (ρ.toShift hρ)).IsStronglyCentral ∧ (coker (ρ.toShift hρ)).HasDegreeLE k

variable {ρ : GLCoefficientSystem.{u, w} R} {k : ℕ}

/-- A system has degree at most `0` when it is central, its shift splits and `coker τ` is
zero. -/
theorem hasDegreeLE_zero_iff : ρ.HasDegreeLE 0 ↔ ∃ hρ : ρ.IsCentral,
    IsSplitMono (ρ.toShift hρ) ∧ ∀ n, Subsingleton ((coker (ρ.toShift hρ)).obj n) :=
  Iff.rfl

/-- A system has degree at most `k + 1` when it is central, its shift splits and `coker τ` is
strongly central of degree at most `k`. -/
theorem hasDegreeLE_succ_iff : ρ.HasDegreeLE (k + 1) ↔ ∃ hρ : ρ.IsCentral,
    IsSplitMono (ρ.toShift hρ) ∧ (coker (ρ.toShift hρ)).IsStronglyCentral ∧
      (coker (ρ.toShift hρ)).HasDegreeLE k :=
  Iff.rfl

/-- A system of finite degree is central. -/
theorem HasDegreeLE.isCentral (h : ρ.HasDegreeLE k) : ρ.IsCentral := by
  cases k with
  | zero => exact h.1
  | succ k => exact h.1

/-- For a system of finite degree, `τ : ρ ⟶ Σρ` is a split monomorphism. -/
theorem HasDegreeLE.isSplitMono_toShift (h : ρ.HasDegreeLE k) :
    IsSplitMono (ρ.toShift h.isCentral) := by
  cases k with
  | zero => exact h.2.1
  | succ k => exact h.2.1

/-- For a system of finite degree, the maps `τ_n : ρ_n → (Σρ)_n` are injective. -/
theorem HasDegreeLE.toShiftApp_injective (h : ρ.HasDegreeLE k) (n : ℕ) :
    Function.Injective (ρ.toShiftApp n).hom :=
  have := h.isSplitMono_toShift
  toShift_app ρ h.isCentral n ▸ app_hom_injective_of_isSplitMono (ρ.toShift h.isCentral) n

/-- A system has degree at most `0` exactly when it is central and `τ : ρ ⟶ Σρ` is an
isomorphism. -/
theorem hasDegreeLE_zero_iff_isIso :
    ρ.HasDegreeLE 0 ↔ ∃ hρ : ρ.IsCentral, IsIso (ρ.toShift hρ) := by
  refine ⟨fun ⟨hρ, hs, hz⟩ ↦ ⟨hρ, (isIso_iff_bijective _).2 fun n ↦
      ⟨app_hom_injective_of_isSplitMono _ n, (subsingleton_coker_obj_iff _).1 (hz n)⟩⟩,
    fun ⟨hρ, hi⟩ ↦ ⟨hρ, inferInstance, fun n ↦
      (subsingleton_coker_obj_iff _).2 ((isIso_iff_bijective _).1 hi n).2⟩⟩

/-- A system whose terms are all zero has degree at most `0`. -/
theorem hasDegreeLE_zero_of_subsingleton (h : ∀ n, Subsingleton (ρ.obj n)) :
    ρ.HasDegreeLE 0 := by
  have hρ := (isStronglyCentral_of_subsingleton h).toIsCentral
  refine hasDegreeLE_zero_iff_isIso.2 ⟨hρ, (isIso_iff_bijective _).2 fun n ↦ ?_⟩
  have : Subsingleton (ρ.shift.obj n) := h (n + 1)
  exact Function.bijective_of_subsingleton' _

/-- A system of degree at most `k` has degree at most `k + 1`. -/
theorem HasDegreeLE.succ (h : ρ.HasDegreeLE k) : ρ.HasDegreeLE (k + 1) := by
  induction k generalizing ρ with
  | zero =>
    obtain ⟨hρ, hs, hz⟩ := h
    exact ⟨hρ, hs, isStronglyCentral_of_subsingleton hz, hasDegreeLE_zero_of_subsingleton hz⟩
  | succ k ih =>
    obtain ⟨hρ, hs, hc, hk⟩ := h
    exact ⟨hρ, hs, hc, ih hk⟩

/-- A system of degree at most `k` has degree at most `l` for every `l ≥ k`. -/
theorem HasDegreeLE.mono (h : ρ.HasDegreeLE k) {l : ℕ} (hkl : k ≤ l) : ρ.HasDegreeLE l :=
  Nat.le_induction h (fun _ _ ↦ HasDegreeLE.succ) l hkl

/-- A system whose terms are all zero has every degree. -/
theorem hasDegreeLE_of_subsingleton (h : ∀ n, Subsingleton (ρ.obj n)) (k : ℕ) :
    ρ.HasDegreeLE k :=
  (hasDegreeLE_zero_of_subsingleton h).mono k.zero_le

/-- For a strongly central system, the cokernel of `τ` is strongly central, so the degree is at
most `k + 1` exactly when the shift splits and the cokernel of `τ` has degree at most `k`. -/
theorem IsStronglyCentral.hasDegreeLE_succ_iff (hρ : ρ.IsStronglyCentral) :
    ρ.HasDegreeLE (k + 1) ↔ IsSplitMono (ρ.toShift hρ.toIsCentral) ∧
      (GLCoefficientSystem.coker (ρ.toShift hρ.toIsCentral)).HasDegreeLE k :=
  ⟨fun ⟨_, hs, _, hk⟩ ↦ ⟨hs, hk⟩, fun ⟨hs, hk⟩ ↦ ⟨hρ.toIsCentral, hs, hρ.shift.coker _, hk⟩⟩

/-! ### Constant systems -/

/-- A constant system has degree at most `0`: its map `τ` is the identity. -/
theorem hasDegreeLE_zero_const (A : Type w) [AddCommGroup A] :
    (const R A).HasDegreeLE 0 :=
  hasDegreeLE_zero_iff_isIso.2 ⟨(isStronglyCentral_const (R := R) A).toIsCentral,
    (isIso_iff_bijective _).2 fun n ↦ by
      rw [toShift_app, show ⇑((const R A).toShiftApp n).hom = id from
        funext (const_toShiftApp_hom_apply A n)]
      exact Function.bijective_id⟩

end GLCoefficientSystem

/-! ### The standard system -/

section Standard

variable (R : Type u) [CommRing R]

namespace GLCoefficientSystem

/-- The component `(Σρ)_n = Rⁿ⁺¹ → Rⁿ`, `w ↦ (w₁, …, w_n)`, of the retraction of the map `τ` of
the standard system. -/
private def standardShiftTailApp (n : ℕ) : (standard R).shift.obj n ⟶ (standard R).obj n :=
  Rep.ofHom ((LinearMap.funLeft ℤ R Fin.succ).intertwiningMap_of_isIntertwiningMap _ _
    fun g w ↦ by
      ext i
      simp [coe_extendGL_succEmb_mulVec, LinearMap.funLeft_apply, Fin.tail, Matrix.mulVec,
        dotProduct])

/-- The retraction forgets the first coordinate. -/
@[simp]
private theorem standardShiftTailApp_hom_apply {n : ℕ} (w : (standard R).shift.obj n) :
    (standardShiftTailApp R n).hom w = Fin.tail w := (rfl)

/-- The retraction `Σρ ⟶ ρ`, `w ↦ (w₁, …, w_n)`, of the map `τ` of the standard system. The
structure maps of the standard system and of its shift both append a zero last coordinate, which
commutes with `Fin.tail`. -/
private def standardShiftTail : (standard R).shift ⟶ standard R where
  app := standardShiftTailApp R
  comm n w := by
    rw [standardShiftTailApp_hom_apply, standardShiftTailApp_hom_apply, shift_map_apply,
      standard_map_apply, standard_map_apply]
    exact (Function.ExtendByZero.tail_linearMap_castSucc ℤ w).symm

/-- The components of the retraction `standardShiftTail` are `standardShiftTailApp`. -/
@[simp]
private theorem standardShiftTail_app (n : ℕ) :
    (standardShiftTail R).app n = standardShiftTailApp R n := rfl

/-- The map `τ` of the standard system is a split monomorphism, with retraction forgetting the
first coordinate. -/
theorem isSplitMono_toShift_standard :
    IsSplitMono ((standard R).toShift (isStronglyCentral_standard R).toIsCentral) :=
  IsSplitMono.mk' ⟨standardShiftTail R, hom_ext fun n ↦ Rep.hom_ext <|
    Representation.IntertwiningMap.ext <| LinearMap.ext fun v ↦ by
      -- The composite sends `v` to the tail of `τ_n v = (0; v)`.
      simp only [Representation.IntertwiningMap.coe_toLinearMap, comp_app, toShift_app, id_app,
        standardShiftTail_app]
      rw [Rep.comp_apply, Rep.id_apply, standardShiftTailApp_hom_apply,
        standard_toShiftApp_hom_apply, Fin.tail_cons]⟩

/-- A vector of `(Σρ)_n = Rⁿ⁺¹` vanishes in the cokernel of `τ` for the standard system exactly
when its first coordinate vanishes, that is, when it has the form `τ_n v = (0; v)`. -/
private theorem toCoker_toShift_standard_app_hom_eq_zero_iff {n : ℕ}
    (y : (standard R).shift.obj n) :
    ((toCoker ((standard R).toShift (isStronglyCentral_standard R).toIsCentral)).app n).hom y =
      0 ↔ y 0 = 0 := by
  rw [toCoker_app_hom_eq_zero_iff, toShift_app]
  constructor
  · rintro ⟨v, rfl⟩
    rw [standard_toShiftApp_hom_apply]
    exact Fin.cons_zero _ _
  · refine fun h ↦ ⟨Fin.tail y, ?_⟩
    rw [standard_toShiftApp_hom_apply]
    exact (congrArg (Fin.cons · (Fin.tail y)) h.symm).trans (Fin.cons_self_tail y)

/-- On the cokernel of `τ` for the standard system, `τ` sends the class of `w` to the class of
`c_(n+1) • F_n w`. -/
private theorem toShiftApp_coker_toShift_standard_toCoker {n : ℕ}
    (w : (standard R).shift.obj n) :
    ((coker ((standard R).toShift (isStronglyCentral_standard R).toIsCentral)).toShiftApp
        n).hom (((toCoker ((standard R).toShift (isStronglyCentral_standard R).toIsCentral)).app
          n).hom w) =
      ((toCoker ((standard R).toShift (isStronglyCentral_standard R).toIsCentral)).app
        (n + 1)).hom (((standard R).shift.obj (n + 1)).ρ (permutationGL (finRotate (n + 1)))
          ((standard R).shift.map n w)) := by
  rw [toShiftApp_hom_apply, toCoker_app_hom_apply, coker_map_mk, coker_obj_ρ_mk,
    toCoker_app_hom_apply]

/-- The vector `c_(n+1) • F_n w` of `(Σρ)_(n+1)` for the standard system has the first coordinate
of `w`: `F_n` appends a last coordinate and `c_(n+1)` acts through `diag(1, c_(n+1))`. -/
private theorem shift_obj_ρ_finRotate_shift_map_standard_zero {n : ℕ}
    (w : (standard R).shift.obj n) :
    (((standard R).shift.obj (n + 1)).ρ (permutationGL (finRotate (n + 1)))
      ((standard R).shift.map n w)) 0 = w 0 := by
  rw [shift_obj_ρ_apply, shift_map_apply, standardRep_ρ_apply, coe_extendGL_succEmb_mulVec,
    Fin.cons_zero, ← Fin.castSucc_zero]
  exact Function.ExtendByZero.linearMap_apply_of_injective ℤ (Fin.castSucc_injective _) w 0

/-- The standard system `Rⁿ` has degree at most `1`: the map `τ_n v = (0; v)` splits off the
first coordinate, and on its cokernel, the first coordinate, `τ` is bijective. -/
theorem hasDegreeLE_one_standard : (standard R).HasDegreeLE 1 := by
  have hs := isStronglyCentral_standard R
  refine hs.hasDegreeLE_succ_iff.2 ⟨isSplitMono_toShift_standard R, ?_⟩
  refine hasDegreeLE_zero_iff_isIso.2 ⟨(hs.shift.coker _).toIsCentral,
    (isIso_iff_bijective _).2 fun n ↦ ⟨(injective_iff_map_eq_zero _).2 fun a ha ↦ ?_, fun b ↦ ?_⟩⟩
  · obtain ⟨w, rfl⟩ := toCoker_app_surjective _ n a
    rw [toShift_app, toShiftApp_coker_toShift_standard_toCoker] at ha
    exact (toCoker_toShift_standard_app_hom_eq_zero_iff R w).2
      ((shift_obj_ρ_finRotate_shift_map_standard_zero R w).symm.trans
        ((toCoker_toShift_standard_app_hom_eq_zero_iff R _).1 ha))
  · obtain ⟨u, rfl⟩ := toCoker_app_surjective _ (n + 1) b
    obtain ⟨w, hw⟩ : ∃ w : (standard R).shift.obj n, w 0 = u 0 :=
      ⟨Pi.single 0 (u 0), Pi.single_eq_same _ _⟩
    refine ⟨((toCoker _).app n).hom w, ?_⟩
    rw [toShift_app, toShiftApp_coker_toShift_standard_toCoker]
    -- The difference of the two vectors has first coordinate `w 0 - u 0 = 0`.
    exact sub_eq_zero.1 <| (map_sub ((toCoker _).app (n + 1)).hom _ u).symm.trans <|
      (toCoker_toShift_standard_app_hom_eq_zero_iff R _).2
        (sub_eq_zero.2 ((shift_obj_ρ_finRotate_shift_map_standard_zero R w).trans hw))

/-- Over a nontrivial ring the standard system does not have degree `0`: the first basis vector
of `Rⁿ⁺¹` is not of the form `τ_n v = (0; v)`. -/
theorem not_hasDegreeLE_zero_standard [Nontrivial R] : ¬(standard R).HasDegreeLE 0 := by
  intro h
  obtain ⟨hρ, hi⟩ := hasDegreeLE_zero_iff_isIso.1 h
  obtain ⟨v, hv⟩ := ((isIso_iff_bijective _).1 hi 0).2 (Pi.single 0 1 : Fin 1 → R)
  rw [toShift_app, standard_toShiftApp_hom_apply] at hv
  simpa using congrFun hv 0

end GLCoefficientSystem

end Standard

end TauCeti
