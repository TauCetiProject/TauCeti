/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Localization.AtPrime.Basic

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Ideal

/-!
# Local factorization and separation of roots for standard étale pairs

Let `P = (f, g)` be a `StandardEtalePair` over a commutative ring `R`, and let `S` be an
`R`-algebra with a prime ideal `m`. Suppose `y ∈ S` is a root of `f`, `x ∈ S` is congruent to `y`
modulo `m`, and `g` does not vanish modulo `m` at `y` or at `x`. By the binomial expansion of `f`
at `x`, `f(x) = r * (x - y)` with `r ≡ f'(x) (mod m)`, and the standard étale relation
`f' * p₁ + f * p₂ = g ^ n` forces `r ∉ m` (`StandardEtalePair.exists_notMem_aeval_f_eq_mul_sub`).

Consequently, on a principal open neighbourhood `D(a)` of `m` (`a ∉ m`), `g(y)` and `g(x)` are
units and `f(x)` is associated to `x - y` (`StandardEtalePair.exists_notMem_associated_aeval_f`,
`StandardEtalePair.exists_notMem_hasMap_and_associated`). If `x` is also a root of `f`, then `x`
and `y` agree on a principal open neighbourhood of `m`
(`StandardEtalePair.exists_notMem_mul_sub_eq_zero`) and in `Localization.AtPrime m`
(`StandardEtalePair.algebraMap_localization_eq_of_aeval_f_eq_zero`). Over a local ring `S`,
`P.f(x)` is associated to `x - y` in `S` whenever `x - y ∈ IsLocalRing.maximalIdeal S`
(`StandardEtalePair.associated_aeval_f_of_sub_mem_maximalIdeal`).

For points given by ring homomorphisms, `w : AdjoinRoot P.f →+* S` and `ψ : R[X] →+* S` agreeing on
`R` with `ψ X - w (root f) ∈ m`, the same holds near `m` for `x = ψ X` and `y = w (root f)`
(`StandardEtalePair.exists_notMem_isUnit_and_associated`). Given `r₁ ∉ m` and `r₂ ∈ m`, near `m`
every point `w` with `g ∉ m` has a partner `ψ` with `r₁ * (ψ X - w (root f)) = r₂`
(`StandardEtalePair.exists_notMem_forall_exists_associated`).

## References

* [Stacks Project, Tag 00UE](https://stacks.math.columbia.edu/tag/00UE) (standard étale algebras).
* Mathlib's `Mathlib.RingTheory.Etale.StandardEtale`, for `StandardEtalePair` and `HasMap`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/Duality/GoodPairs.lean` (`exists_eq_add_mul_and_sub_derivative_mem`,
`exists_notMem_of_rootPairs`) and, for the two ring-homomorphism forms,
<https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5>
(commit `bc0e48a9c6`), file `src/Lib/PadicComparison/Duality/GoodPairs.lean`
(`New.Variety.isZariskiLocallyTop_range_rootPairsToProdLine_sup`,
`New.Variety.isZariskiLocallyTop_range_rootPairs_snd_sup`).
-/

public section

open Polynomial

namespace StandardEtalePair

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- Near a prime ideal `m` of an `R`-algebra `S`, if `y` is a root of `P.f`, `x - y ∈ m`, and
`P.g` lies outside `m` at `y` or at `x`, then `P.f(x) = r * (x - y)` for some `r ∉ m` with
`r - P.f'(x) ∈ m`. -/
theorem exists_notMem_aeval_f_eq_mul_sub (P : StandardEtalePair R) {m : Ideal S} [m.IsPrime]
    {x y : S} (hy : Polynomial.aeval y P.f = 0) (hxy : x - y ∈ m)
    (hg : Polynomial.aeval y P.g ∉ m ∨ Polynomial.aeval x P.g ∉ m) :
    ∃ r ∉ m, Polynomial.aeval x P.f = r * (x - y) ∧
      r - Polynomial.aeval x P.f.derivative ∈ m := by
  obtain ⟨k, hk⟩ := (P.f.map (algebraMap R S)).binom_expansion x (y - x)
  rw [add_sub_cancel, Polynomial.eval_map_algebraMap, hy, Polynomial.eval_map_algebraMap,
    Polynomial.derivative_map, Polynomial.eval_map_algebraMap] at hk
  refine ⟨Polynomial.aeval x P.f.derivative - k * (x - y), fun hr ↦ ?_,
    by linear_combination -hk, by simpa using m.neg_mem (m.mul_mem_left k hxy)⟩
  have hgx : Polynomial.aeval x P.g ∉ m := hg.elim (fun hgy hgx ↦ hgy <| by
    obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub x y (P.g.map (algebraMap R S))
    rw [Polynomial.eval_map_algebraMap, Polynomial.eval_map_algebraMap] at hc
    exact (m.sub_mem_iff_right hgx).mp (hc ▸ m.mul_mem_right c hxy)) id
  obtain ⟨p₁, p₂, n, hcond⟩ := P.cond
  have hderiv : Polynomial.aeval x P.f.derivative ∈ m := by
    simpa using m.add_mem hr (m.mul_mem_left k hxy)
  have hf : Polynomial.aeval x P.f ∈ m := by
    have heq : Polynomial.aeval x P.f =
        (Polynomial.aeval x P.f.derivative - k * (x - y)) * (x - y) := by linear_combination -hk
    exact heq ▸ m.mul_mem_left _ hxy
  apply hgx
  refine Ideal.IsPrime.mem_of_pow_mem inferInstance n ?_
  rw [← map_pow, ← hcond, map_add, map_mul, map_mul]
  exact m.add_mem (m.mul_mem_right _ hderiv) (m.mul_mem_right _ hf)

/-- Near a prime ideal `m` of an `R`-algebra `S`, if `y` is a root of `P.f`, `x - y ∈ m`, and
`P.g` lies outside `m` at `y` or at `x`, then there is `a ∉ m` such that along every ring
homomorphism `φ` inverting `a`, `φ (P.g(y))` and `φ (P.g(x))` are units and `φ (P.f(x))` is
associated to `φ x - φ y`. -/
theorem exists_notMem_associated_aeval_f (P : StandardEtalePair R) {m : Ideal S} [m.IsPrime]
    {x y : S} (hy : Polynomial.aeval y P.f = 0) (hxy : x - y ∈ m)
    (hg : Polynomial.aeval y P.g ∉ m ∨ Polynomial.aeval x P.g ∉ m) :
    ∃ a ∉ m, ∀ {T : Type*} [CommRing T] (φ : S →+* T), IsUnit (φ a) →
      IsUnit (φ (Polynomial.aeval y P.g)) ∧ IsUnit (φ (Polynomial.aeval x P.g)) ∧
        Associated (φ (Polynomial.aeval x P.f)) (φ x - φ y) := by
  obtain ⟨r, hr_notMem, hr_eq, -⟩ := P.exists_notMem_aeval_f_eq_mul_sub hy hxy hg
  have hg_sub : Polynomial.aeval x P.g - Polynomial.aeval y P.g ∈ m := by
    obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub x y (P.g.map (algebraMap R S))
    rw [Polynomial.eval_map_algebraMap, Polynomial.eval_map_algebraMap] at hc
    exact hc ▸ m.mul_mem_right c hxy
  obtain ⟨hgy, hgx⟩ : Polynomial.aeval y P.g ∉ m ∧ Polynomial.aeval x P.g ∉ m := hg.elim
    (fun h ↦ ⟨h, fun h' ↦ h ((m.sub_mem_iff_right h').mp hg_sub)⟩)
    (fun h ↦ ⟨fun h' ↦ h ((m.sub_mem_iff_left h').mp hg_sub), h⟩)
  refine ⟨Polynomial.aeval y P.g * Polynomial.aeval x P.g * r,
    Ideal.IsPrime.mul_notMem inferInstance
      (Ideal.IsPrime.mul_notMem inferInstance hgy hgx) hr_notMem, fun φ ha ↦ ?_⟩
  simp only [map_mul, IsUnit.mul_iff] at ha
  obtain ⟨⟨huy, hux⟩, hur⟩ := ha
  refine ⟨huy, hux, ?_⟩
  rw [hr_eq, map_mul, map_sub]
  exact associated_unit_mul_left (φ x - φ y) (φ r) hur

omit [Algebra R S] in
/-- Over a prime `m` of a ring `S`, let `w` be a point of `AdjoinRoot f` and `ψ` a point of `R[X]`
that agree on `R`, with `g` outside `m` at `w` or at `ψ` and `ψ X - w (root f) ∈ m`. Then there is
`a ∉ m` such that, along every ring homomorphism `φ` inverting `a`, `g` is a unit at both points
and `f(ψ X)` is associated to `ψ X - w (root f)`. -/
theorem exists_notMem_isUnit_and_associated (P : StandardEtalePair R) {m : Ideal S} [m.IsPrime]
    (w : AdjoinRoot P.f →+* S) (ψ : R[X] →+* S)
    (hw : w (AdjoinRoot.mk P.f P.g) ∉ m ∨ ψ P.g ∉ m)
    (hC : ∀ r : R, w (AdjoinRoot.of P.f r) = ψ (Polynomial.C r))
    (hX : ψ X - w (AdjoinRoot.root P.f) ∈ m) :
    ∃ a ∉ m, ∀ {T : Type*} [CommRing T] (φ : S →+* T), IsUnit (φ a) →
      IsUnit (φ (w (AdjoinRoot.mk P.f P.g))) ∧ IsUnit (φ (ψ P.g)) ∧
        Associated (φ (ψ P.f)) (φ (ψ X) - φ (w (AdjoinRoot.root P.f))) := by
  let : Algebra R S := (w.comp (AdjoinRoot.of P.f)).toAlgebra
  -- A ring homomorphism out of `R[X]` is evaluation at the image of `X`.
  have hψ (p : R[X]) : aeval (ψ X) p = ψ p := by
    rw [aeval_def, show algebraMap R S = ψ.comp C from RingHom.ext hC]
    exact (hom_eval₂ p C ψ X).symm.trans (congrArg ψ (eval₂_C_X (p := p)))
  -- `w (root f)` is the image of `X` under `w ∘ mk f`, whose restriction to `R` is `algebraMap`.
  have hw' (p : R[X]) : aeval (w (AdjoinRoot.root P.f)) p = w (AdjoinRoot.mk P.f p) := by
    rw [aeval_def]
    exact (hom_eval₂ p C (w.comp (AdjoinRoot.mk P.f)) X).symm.trans
      (congrArg (w.comp (AdjoinRoot.mk P.f)) (eval₂_C_X (p := p)))
  have hy : aeval (w (AdjoinRoot.root P.f)) P.f = 0 := by
    rw [hw', AdjoinRoot.mk_self, map_zero]
  have hg : aeval (w (AdjoinRoot.root P.f)) P.g ∉ m ∨ aeval (ψ X) P.g ∉ m := by
    rwa [hw', hψ]
  obtain ⟨a, ha, h⟩ := P.exists_notMem_associated_aeval_f hy hX hg
  refine ⟨a, ha, fun φ hφ ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := h φ hφ
  rw [hw'] at h₁
  rw [hψ] at h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

omit [Algebra R S] in
/-- Over a prime `m` of a ring `S`, let `w` be a point of `AdjoinRoot f` with `g` outside `m` at
`w`, and let `r₁ ∉ m` and `r₂ ∈ m`. Then there is `a ∉ m` such that, along every ring
homomorphism `φ` inverting `a`, there is a point `ψ` of `R[X]` that agrees with `φ ∘ w` on `R`,
with `g` a unit at `ψ`, `f(ψ X)` associated to `ψ X - φ (w (root f))`, and
`φ r₁ * (ψ X - φ (w (root f))) = φ r₂`. -/
theorem exists_notMem_forall_exists_associated (P : StandardEtalePair R) {m : Ideal S}
    [m.IsPrime] (w : AdjoinRoot P.f →+* S) (hw : w (AdjoinRoot.mk P.f P.g) ∉ m)
    {r₁ r₂ : S} (h₁ : r₁ ∉ m) (h₂ : r₂ ∈ m) :
    ∃ a ∉ m, ∀ {T : Type*} [CommRing T] (φ : S →+* T), IsUnit (φ a) →
      ∃ ψ : R[X] →+* T, (∀ r : R, ψ (Polynomial.C r) = φ (w (AdjoinRoot.of P.f r))) ∧
        IsUnit (ψ P.g) ∧ Associated (ψ P.f) (ψ X - φ (w (AdjoinRoot.root P.f))) ∧
          φ r₁ * (ψ X - φ (w (AdjoinRoot.root P.f))) = φ r₂ := by
  -- Over `S[1 / r₁]`, the point `ψ` with `ψ X = w (root f) + r₂ / r₁` becomes `P`-associated to
  -- `w` after inverting some `a' ∉ m S[1 / r₁]`; write `a' = a / r₁ⁿ` and invert `a * r₁`.
  let ι : S →+* Localization.Away r₁ := algebraMap S (Localization.Away r₁)
  let inv : Localization.Away r₁ := IsLocalization.Away.invSelf r₁
  let x : Localization.Away r₁ := ι (w (AdjoinRoot.root P.f)) + ι r₂ * inv
  let ψS : R[X] →+* Localization.Away r₁ := eval₂RingHom (ι.comp (w.comp (AdjoinRoot.of P.f))) x
  have hCS (r : R) : (ι.comp w) (AdjoinRoot.of P.f r) = ψS (Polynomial.C r) := by
    simp only [ψS, coe_eval₂RingHom, eval₂_C, RingHom.comp_apply]
  have hψSX : ψS X = x := by simp only [ψS, coe_eval₂RingHom, eval₂_X]
  let mS : Ideal (Localization.Away r₁) := m.map ι
  have hdisj : Disjoint (Submonoid.powers r₁ : Set S) m := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    exact h₁ (‹m.IsPrime›.mem_of_pow_mem n hn)
  have : mS.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers r₁)
    (Localization.Away r₁) m ‹_› hdisj
  have hX : ψS X - (ι.comp w) (AdjoinRoot.root P.f) ∈ mS := by
    rw [hψSX, RingHom.comp_apply, add_sub_cancel_left]
    exact mS.mul_mem_right _ (Ideal.mem_map_of_mem ι h₂)
  have hwS : (ι.comp w) (AdjoinRoot.mk P.f P.g) ∉ mS := fun h ↦ hw <| by
    rw [← IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers r₁)
      (Localization.Away r₁) ‹m.IsPrime› hdisj]
    exact h
  obtain ⟨a', ha', h⟩ := P.exists_notMem_isUnit_and_associated (ι.comp w) ψS (.inl hwS) hCS hX
  obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj (Submonoid.powers r₁) a'
  have has' : a' * ι s = ι a := has
  have ha : a ∉ m := fun ha ↦ ha' <| by
    refine (‹mS.IsPrime›.mem_or_mem ?_).resolve_right
      (mS.notMem_of_isUnit (IsLocalization.map_units (Localization.Away r₁) s))
    rw [has']
    exact Ideal.mem_map_of_mem ι ha
  refine ⟨a * r₁, ‹m.IsPrime›.mul_notMem ha h₁, fun φ hφ ↦ ?_⟩
  obtain ⟨hφa, hφr⟩ := IsUnit.mul_iff.mp ((map_mul φ a r₁).symm ▸ hφ)
  -- Along `φ`, the map from `S[1 / r₁]` is the lift `φL` of `φ`.
  let φL : Localization.Away r₁ →+* _ := IsLocalization.Away.lift r₁ hφr
  have hφL (z : S) : φL (ι z) = φ z := IsLocalization.Away.lift_eq r₁ hφr z
  have hφa' : IsUnit (φL a') := by
    have h' := congrArg φL has'
    rw [map_mul, hφL, hφL] at h'
    exact isUnit_of_mul_isUnit_left (x := φL a') (y := φ s) (by rw [h']; exact hφa)
  obtain ⟨-, hgψ, hassoc⟩ := h φL hφa'
  rw [RingHom.comp_apply, hφL] at hassoc
  have hinv : φ r₁ * φL inv = 1 := by
    rw [← hφL, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have hψX : φL (ψS X) - φ (w (AdjoinRoot.root P.f)) = φ r₂ * φL inv := by
    rw [hψSX, map_add, map_mul, hφL, hφL, add_sub_cancel_left]
  refine ⟨φL.comp ψS, fun r ↦ ?_, hgψ, hassoc, ?_⟩
  · rw [RingHom.comp_apply, ← hCS, RingHom.comp_apply, hφL]
  · rw [RingHom.comp_apply, hψX, ← mul_assoc, mul_comm (φ r₁), mul_assoc, hinv, mul_one]

/-- `R`-algebra version of `StandardEtalePair.exists_notMem_associated_aeval_f`: along every
`R`-algebra homomorphism `φ` inverting `a`, `φ y` gives a map out of `P.Ring`, `P.g(φ x)` is a
unit, and `P.f(φ x)` is associated to `φ x - φ y`. -/
theorem exists_notMem_hasMap_and_associated (P : StandardEtalePair R) {m : Ideal S} [m.IsPrime]
    {x y : S} (hy : Polynomial.aeval y P.f = 0) (hxy : x - y ∈ m)
    (hg : Polynomial.aeval y P.g ∉ m ∨ Polynomial.aeval x P.g ∉ m) :
    ∃ a ∉ m, ∀ {T : Type*} [CommRing T] [Algebra R T] (φ : S →ₐ[R] T), IsUnit (φ a) →
      P.HasMap (φ y) ∧ IsUnit (Polynomial.aeval (φ x) P.g) ∧
        Associated (Polynomial.aeval (φ x) P.f) (φ x - φ y) := by
  obtain ⟨a, ha, h⟩ := P.exists_notMem_associated_aeval_f hy hxy hg
  refine ⟨a, ha, fun φ hφ ↦ ?_⟩
  obtain ⟨huy, hux, hassoc⟩ := h φ.toRingHom hφ
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simpa [Polynomial.aeval_algHom_apply] using congrArg φ hy
  · simpa [Polynomial.aeval_algHom_apply] using huy
  · simpa [Polynomial.aeval_algHom_apply] using hux
  · simpa [Polynomial.aeval_algHom_apply] using hassoc

/-- The difference of two roots of `P.f` congruent modulo a prime ideal `m`, with `P.g ∉ m` at one
of them, is annihilated by an element outside `m`. -/
theorem exists_notMem_mul_sub_eq_zero (P : StandardEtalePair R) {m : Ideal S} [m.IsPrime]
    {x y : S} (hy : Polynomial.aeval y P.f = 0) (hx : Polynomial.aeval x P.f = 0)
    (hxy : x - y ∈ m) (hg : Polynomial.aeval y P.g ∉ m ∨ Polynomial.aeval x P.g ∉ m) :
    ∃ r ∉ m, r * (x - y) = 0 := by
  obtain ⟨r, hr, heq, -⟩ := P.exists_notMem_aeval_f_eq_mul_sub hy hxy hg
  exact ⟨r, hr, heq.symm.trans hx⟩

/-- Two roots of `P.f` congruent modulo a prime ideal `m`, with `P.g ∉ m` at one of them, become
equal in the localization `Localization.AtPrime m`. -/
theorem algebraMap_localization_eq_of_aeval_f_eq_zero (P : StandardEtalePair R)
    {m : Ideal S} [m.IsPrime] {x y : S} (hy : Polynomial.aeval y P.f = 0)
    (hx : Polynomial.aeval x P.f = 0) (hxy : x - y ∈ m)
    (hg : Polynomial.aeval y P.g ∉ m ∨ Polynomial.aeval x P.g ∉ m) :
    algebraMap S (Localization.AtPrime m) x = algebraMap S (Localization.AtPrime m) y := by
  obtain ⟨r, hr, hmul⟩ := P.exists_notMem_mul_sub_eq_zero hy hx hxy hg
  exact (IsLocalization.eq_iff_exists m.primeCompl _).mpr
    ⟨⟨r, hr⟩, by simpa [mul_sub, sub_eq_zero] using hmul⟩

/-- Over a local ring `S`, if `y` is a root of `P.f`, `x - y` lies in the maximal ideal, and
`P.g` is a unit at `y` or at `x`, then `P.f(x)` is associated to `x - y`. -/
theorem associated_aeval_f_of_sub_mem_maximalIdeal (P : StandardEtalePair R) [IsLocalRing S]
    {x y : S} (hy : Polynomial.aeval y P.f = 0) (hxy : x - y ∈ IsLocalRing.maximalIdeal S)
    (hg : IsUnit (Polynomial.aeval y P.g) ∨ IsUnit (Polynomial.aeval x P.g)) :
    Associated (Polynomial.aeval x P.f) (x - y) := by
  obtain ⟨r, hr, heq, -⟩ := P.exists_notMem_aeval_f_eq_mul_sub hy hxy
    (hg.imp (IsLocalRing.notMem_maximalIdeal.mpr ·) (IsLocalRing.notMem_maximalIdeal.mpr ·))
  rw [heq]
  exact associated_unit_mul_left (x - y) r (IsLocalRing.notMem_maximalIdeal.mp hr)

end StandardEtalePair
