/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Nakayama

/-!
# Multiplication by a ring element on finitely generated modules

Let `M` be a finitely generated torsion-free module over a domain `R`. If multiplication by a
non-unit `r` is surjective on `M`, then `M = 0` (`Module.subsingleton_of_surjective_smul`).
Indeed `M = (r) • M`, so by Nakayama's lemma some `s ≡ 1` modulo `r` kills `M`; and `s ≠ 0`, since
otherwise `r` divides `1`, so `s` acts injectively on the torsion-free module `M`.

The same argument applies to a finitely generated module over a finitely generated commutative
algebra `A` over a Jacobson ring `k`, for instance a field: if every nonzero element of `A` acts
surjectively, then the module is finitely generated over `k`
(`Module.Finite.of_forall_smul_surjective`).

The same lemma cancels a scalar multiple: if `a • ⊤` is finitely generated, then
`a • ⊤ ≤ N ⊔ (a * z) • ⊤` with `z` in the Jacobson radical implies `a • ⊤ ≤ N`
(`Submodule.smul_top_le_of_le_sup_mul_smul_top`).
Adapted from Tau Ceti PR #50400 by sqrt-of-2; it is used for the edge pairing in
lsernau/grh-lean, `grh/src/New/UpperBound/ElementaryDivisors/ElementaryDivisorTheorem.lean`
(revision `72fead1`; Copyright 2026 Anthropic, PBC; Apache 2.0).

Finally, let `r` lie in the Jacobson radical of `R` and let `L = R[1/r]` be a field. A finitely
generated `R`-submodule `N` of a vector space over `L` is separated for the powers of `r`, that is
`⋂ rⁿ • N = 0` (`Submodule.FG.eq_zero_of_forall_mem_pow_smul_of_field`). For a Noetherian ring this
is Krull's intersection theorem (`Submodule.FG.eq_zero_of_forall_mem_pow_smul`, in
`TauCeti.RingTheory.Ideal.KrullIntersection`).
-/

public section

namespace Module

variable {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
  [Module.Finite R M] [IsTorsionFree R M] {r : R}

/-- **A finitely generated torsion-free module over a domain on which a non-unit `r` acts
surjectively is zero.** -/
theorem subsingleton_of_surjective_smul (hr : ¬ IsUnit r)
    (h : Function.Surjective (r • · : M → M)) : Subsingleton M := by
  -- `M = (r) • M`, so Nakayama gives `s ≡ 1` modulo `r` killing `M`.
  obtain ⟨s, hs1, hs⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (Ideal.span {r}) (⊤ : Submodule R M) Module.Finite.fg_top fun m _ ↦ by
      obtain ⟨n, rfl⟩ := h m
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self r) Submodule.mem_top
  -- `s ≠ 0`, since otherwise `-1` is a multiple of `r`.
  have hs0 : s ≠ 0 := by
    rintro rfl
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hs1
    exact hr (IsUnit.of_mul_eq_one (b := -a) (by rw [mul_neg, mul_comm, ha, zero_sub, neg_neg]))
  -- So `s` acts injectively on `M`, and kills it.
  exact ⟨fun x y ↦ (IsRegular.of_ne_zero hs0).isSMulRegular <|
    (hs x Submodule.mem_top).trans (hs y Submodule.mem_top).symm⟩

/-- Let `A` be a finitely generated commutative algebra over a Jacobson ring `k`, for instance over
a field. **A finitely generated `A`-module on which every nonzero element of `A` acts surjectively
is finitely generated over `k`.** If the module is nonzero, then `A` is a field by Nakayama's lemma,
so Zariski's lemma applies. -/
theorem Finite.of_forall_smul_surjective (k A H : Type*) [CommRing k] [IsJacobsonRing k]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [AddCommGroup H] [Module A H]
    [Module k H] [IsScalarTower k A H] [Module.Finite A H]
    (h : ∀ a : A, a ≠ 0 → Function.Surjective (a • · : H → H)) : Module.Finite k H := by
  cases subsingleton_or_nontrivial H
  · infer_instance
  have : Nontrivial A := Module.nontrivial A H
  have hA : IsField A := by
    refine ⟨exists_pair_ne A, mul_comm, fun {a} ha ↦ ?_⟩
    -- `H = (a) • H`, so some `r ≡ 1` modulo `a` kills `H`; it acts surjectively unless `r = 0`.
    obtain ⟨r, hr, hrH⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
      (Ideal.span {a}) (⊤ : Submodule A H) Module.Finite.fg_top fun x _ ↦ by
        obtain ⟨y, rfl⟩ := h a ha x
        exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self a) Submodule.mem_top
    have hr0 : r = 0 := by
      by_contra hr0
      obtain ⟨x, hx⟩ := exists_ne (0 : H)
      obtain ⟨y, rfl⟩ := h r hr0 x
      exact hx (hrH y Submodule.mem_top)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hr0 ▸ hr)
    exact ⟨-c, by linear_combination -hc⟩
  let _ := hA.toField
  have := finite_of_finite_type_of_isJacobsonRing k A
  exact Module.Finite.trans A H

end Module

open scoped Pointwise

namespace Submodule

/-- **Nakayama cancellation for scalar multiples.** If `a • ⊤` is finitely generated and lies in
`N` up to the smaller multiple `(a * z) • ⊤` with `z` in the Jacobson radical, then
`a • ⊤ ≤ N`. -/
theorem smul_top_le_of_le_sup_mul_smul_top {O M : Type*} [CommRing O] [AddCommGroup M]
    [Module O M] (N : Submodule O M) {a z : O} (hfg : (a • (⊤ : Submodule O M)).FG)
    (hz : z ∈ Ring.jacobson O) (h : a • (⊤ : Submodule O M) ≤ N ⊔ (a * z) • ⊤) :
    a • (⊤ : Submodule O M) ≤ N := by
  refine le_of_le_smul_of_le_jacobson (I := Ring.jacobson O) hfg le_rfl
    (h.trans (sup_le_sup_left (fun _ hw ↦ ?_) _))
  obtain ⟨w, -, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hw
  rw [mul_comm, mul_smul]
  exact smul_mem_smul hz (smul_mem_pointwise_smul _ _ _ trivial)

/-- Let the field `L` be the localization of `R` away from an element `r` of its Jacobson radical,
and let `N` be a finitely generated `R`-submodule of a vector space over `L`. A vector that lies in
`r ^ n • N` for all `n` is zero. The ring `R` need not be Noetherian. -/
theorem FG.eq_zero_of_forall_mem_pow_smul_of_field {R : Type*} (L : Type*) {M : Type*} [CommRing R]
    [Field L] [Algebra R L] [AddCommGroup M] [Module R M] [Module L M] [IsScalarTower R L M]
    {N : Submodule R M} (hN : N.FG) {r : R} [IsLocalization.Away r L] (hr : r ∈ Ring.jacobson R)
    {x : M} (hx : ∀ n : ℕ, x ∈ r ^ n • N) : x = 0 := by
  by_contra hx0
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one L hx0
  have hr0 : algebraMap R L r ≠ 0 := (IsLocalization.Away.algebraMap_isUnit r).ne_zero
  -- `N` contains the line `L x`, so its image under `g` is `L`, which is then finitely generated.
  have htop : N.map (g.restrictScalars R) = ⊤ := eq_top_iff.2 fun a _ ↦ by
    obtain ⟨m, b, hb⟩ := IsLocalization.Away.surj r a
    obtain ⟨y, hy, hyx⟩ := (mem_smul_pointwise_iff_exists _ _ _).1 (hx m)
    refine ⟨b • y, N.smul_mem b hy, mul_right_cancel₀ (pow_ne_zero m hr0) ?_⟩
    have hgy : algebraMap R L r ^ m * g y = 1 := by
      rw [← hg, ← hyx, ← algebraMap_smul L (r ^ m) y, map_smul, map_pow, smul_eq_mul]
    rw [LinearMap.coe_restrictScalars, ← algebraMap_smul L b, map_smul, smul_eq_mul, mul_assoc,
      mul_comm (g y), hgy, mul_one, hb]
  -- By Nakayama's lemma `L = 0`.
  have hbot := eq_bot_of_le_smul_of_le_jacobson (Ideal.span {r}) (⊤ : Submodule R L)
    (htop ▸ hN.map (g.restrictScalars R)) (fun a _ ↦ ?_)
    ((Ideal.span_singleton_le_iff_mem _).2 hr)
  · exact one_ne_zero ((mem_bot R).1 (hbot ▸ mem_top : (1 : L) ∈ (⊥ : Submodule R L)))
  · rw [show a = r • ((algebraMap R L r)⁻¹ * a) by rw [Algebra.smul_def, mul_inv_cancel_left₀ hr0]]
    exact smul_mem_smul (Ideal.mem_span_singleton_self r) mem_top

end Submodule
