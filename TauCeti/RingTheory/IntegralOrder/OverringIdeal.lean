/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.LinearCombination

/-!
# Overrings of finite index and ideals

Let `ι : R →+* E` be an injective homomorphism of commutative rings and `n` a natural number
invertible in `E`; the main example is `R` a ring free of finite rank over `ℤ` and `E = R ⊗ ℚ`.
An *overring of index `n`* of `R` is a subring `S` of `E` containing `ι(R)` such that `ι(R)` has
index `n` in `S`. Since `n` kills `S / ι(R)`, such an overring satisfies `n S ⊆ ι(R)`, and
`J = ι⁻¹(n S)` is an ideal of `R` with `n R ⊆ J` and `J * J ⊆ n J`, of index `n` over `n R`.
Conversely every such ideal `J` gives the overring `n⁻¹ ι(J)`. This file proves that these
constructions are inverse to each other (`RingHom.overringEquivIdeal`).

This turns counts of overrings of a given index, as in the count of the overrings of prime index
of a cubic ring by Bhargava, Shankar and Tsimerman, into counts of ideals of `R` itself. The same
correspondence, without the index, underlies the description of maximality at a prime by ideals
in `TauCeti.RingTheory.IntegralOrder.LocalMaximality`.

## Main definitions

* `RingHom.overringEquivIdeal ι hι hn`: the overrings of index `n` of `ι(R)` in `E` correspond to
  the ideals `J` of `R` with `n R ⊆ J`, `J * J ⊆ n J` and `[J : n R] = n`.

## Main results

* `RingHom.mem_overringEquivIdeal_iff`: the ideal attached to `S` consists of the `x` with
  `n⁻¹ ι(x) ∈ S`.
* `RingHom.mem_overringEquivIdeal_symm_iff`: the overring attached to `J` is `n⁻¹ ι(J)`.

## References

* M. Bhargava, A. Shankar and J. Tsimerman, *On the Davenport–Heilbronn theorems and second order
  terms*, Invent. Math. **193** (2013), 439–499, §3.
-/

public section

namespace RingHom

variable {R E : Type*} [CommRing R] [CommRing E] (ι : R →+* E) {n : ℕ} (hn : IsUnit (n : E))

/-- An element of an overring of index `n` becomes integral after multiplication by `n`. -/
private theorem exists_eq_mul_of_relIndex_eq {S : Subring E}
    (hS : ι.range.toAddSubgroup.relIndex S.toAddSubgroup = n) {z : E} (hz : z ∈ S) :
    ∃ x, ι x = n * z := by
  have h := AddSubgroup.nsmul_relIndex_mem ι.range.toAddSubgroup (K := S.toAddSubgroup) hz
  rw [hS, nsmul_eq_mul] at h
  obtain ⟨x, hx⟩ := h
  exact ⟨x, hx⟩

/-- The ideal of the `x ∈ R` with `n⁻¹ ι(x) ∈ S`. -/
private def idealOfOverring (S : Subring E) (hS : ι.range ≤ S) : Ideal R where
  carrier := {x | ↑hn.unit⁻¹ * ι x ∈ S}
  add_mem' {x y} hx hy := by simpa [mul_add] using S.add_mem hx hy
  zero_mem' := by simp
  smul_mem' c x hx := by
    simpa [mul_left_comm] using S.mul_mem (hS ⟨c, rfl⟩) hx

/-- The subring `n⁻¹ ι(J)` of `E`, for an ideal `J` with `n R ⊆ J` and `J * J ⊆ n J`. -/
private def overringOfIdeal (J : Ideal R) (hJ : Ideal.span {(n : R)} ≤ J)
    (hmul : J * J ≤ Ideal.span {(n : R)} * J) : Subring E where
  carrier := {z | ∃ x ∈ J, ↑hn.unit⁻¹ * ι x = z}
  mul_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    obtain ⟨w, hw, hxy⟩ := Ideal.mem_span_singleton_mul.1 (hmul (Ideal.mul_mem_mul hx hy))
    refine ⟨w, hw, ?_⟩
    have h₁ : (↑hn.unit⁻¹ : E) * n = 1 := hn.val_inv_mul
    have h₂ : ι x * ι y = n * ι w := by rw [← map_mul, ← hxy, map_mul, map_natCast]
    linear_combination (-(↑hn.unit⁻¹ * ↑hn.unit⁻¹ : E)) * h₂ - (↑hn.unit⁻¹ * ι w) * h₁
  one_mem' := ⟨n, hJ (Ideal.mem_span_singleton_self _), by simp⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, J.add_mem hx hy, by simp [mul_add]⟩
  zero_mem' := ⟨0, J.zero_mem, by simp⟩
  neg_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, J.neg_mem hx, by simp⟩

/-- The additive map `x ↦ n⁻¹ ι(x)`. -/
private noncomputable def invMul : R →+ E :=
  (AddMonoidHom.mulLeft (↑hn.unit⁻¹ : E)).comp ι.toAddMonoidHom

private theorem invMul_apply (x : R) : invMul ι hn x = ↑hn.unit⁻¹ * ι x := rfl

private theorem invMul_injective (hι : Function.Injective ι) : Function.Injective (invMul ι hn) :=
  fun x y h ↦ hι <| by simpa [invMul_apply] using h

/-- `n⁻¹ ι(n R) = ι(R)`. -/
private theorem map_invMul_span :
    (Ideal.span {(n : R)}).toAddSubgroup.map (invMul ι hn) = ι.range.toAddSubgroup := by
  ext z
  simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup, Ideal.mem_span_singleton',
    Subring.mem_toAddSubgroup, mem_range, invMul_apply]
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨y, by rw [map_mul, map_natCast, ← mul_assoc, mul_comm _ (ι y), mul_assoc,
      hn.val_inv_mul, mul_one]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y * n, ⟨y, rfl⟩, by rw [map_mul, map_natCast, ← mul_assoc, mul_comm _ (ι y),
      mul_assoc, hn.val_inv_mul, mul_one]⟩

/-- An overring of index `n` is `n⁻¹ ι` of the ideal attached to it. -/
private theorem mem_iff_exists_of_relIndex_eq {S : Subring E}
    (hS : ι.range.toAddSubgroup.relIndex S.toAddSubgroup = n) {z : E} :
    z ∈ S ↔ ∃ x, ↑hn.unit⁻¹ * ι x ∈ S ∧ ↑hn.unit⁻¹ * ι x = z := by
  refine ⟨fun hz ↦ ?_, fun ⟨_, hx, hxz⟩ ↦ hxz ▸ hx⟩
  obtain ⟨x, hx⟩ := exists_eq_mul_of_relIndex_eq ι hS hz
  have hxz : ↑hn.unit⁻¹ * ι x = z := by rw [hx, ← mul_assoc, hn.val_inv_mul, one_mul]
  exact ⟨x, hxz ▸ hz, hxz⟩

private theorem mem_idealOfOverring {S : Subring E} (hS : ι.range ≤ S) {x : R} :
    x ∈ idealOfOverring ι hn S hS ↔ ↑hn.unit⁻¹ * ι x ∈ S :=
  Iff.rfl

private theorem mem_overringOfIdeal {J : Ideal R} (hJ : Ideal.span {(n : R)} ≤ J)
    (hmul : J * J ≤ Ideal.span {(n : R)} * J) {z : E} :
    z ∈ overringOfIdeal ι hn J hJ hmul ↔ ∃ x ∈ J, ↑hn.unit⁻¹ * ι x = z :=
  Iff.rfl

/-- The ideal attached to an overring `S` of index `n` contains `n R`, satisfies `J * J ⊆ n J`,
and has index `n` over `n R`. -/
private theorem idealOfOverring_prop (hι : Function.Injective ι) {S : Subring E}
    (hle : ι.range ≤ S) (hS : ι.range.toAddSubgroup.relIndex S.toAddSubgroup = n) :
    Ideal.span {(n : R)} ≤ idealOfOverring ι hn S hle ∧
      idealOfOverring ι hn S hle * idealOfOverring ι hn S hle ≤
        Ideal.span {(n : R)} * idealOfOverring ι hn S hle ∧
      (Ideal.span {(n : R)}).toAddSubgroup.relIndex
        (idealOfOverring ι hn S hle).toAddSubgroup = n := by
  have h₁ : (↑hn.unit⁻¹ : E) * n = 1 := hn.val_inv_mul
  have hmap : (idealOfOverring ι hn S hle).toAddSubgroup.map (invMul ι hn) = S.toAddSubgroup := by
    ext z
    simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup, Subring.mem_toAddSubgroup]
    exact (mem_iff_exists_of_relIndex_eq ι hn hS).symm
  refine ⟨Ideal.span_le.2 ?_, Ideal.mul_le.2 fun x hx y hy ↦ ?_, ?_⟩
  · rintro _ rfl
    simp [mem_idealOfOverring, h₁]
  · obtain ⟨w, hw⟩ := exists_eq_mul_of_relIndex_eq ι hS (S.mul_mem hx hy)
    have hxy : x * y = n * w := hι <| by
      rw [map_mul, map_mul, map_natCast, hw]
      linear_combination (-(ι x * ι y) * (↑hn.unit⁻¹ * n + 1)) * h₁
    rw [hxy]
    refine Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) ?_
    rw [mem_idealOfOverring, hw]
    convert S.mul_mem hx hy using 1
    linear_combination (↑hn.unit⁻¹ * ↑hn.unit⁻¹ * ι x * ι y : E) * h₁
  · rw [← AddSubgroup.relIndex_map_map_of_injective _ _ (invMul_injective ι hn hι),
      map_invMul_span, hmap, hS]

/-- The subring `n⁻¹ ι(J)` contains `ι(R)` with index `[J : n R]`. -/
private theorem overringOfIdeal_prop (hι : Function.Injective ι) {J : Ideal R}
    (hJ : Ideal.span {(n : R)} ≤ J) (hmul : J * J ≤ Ideal.span {(n : R)} * J)
    (hrel : (Ideal.span {(n : R)}).toAddSubgroup.relIndex J.toAddSubgroup = n) :
    ι.range ≤ overringOfIdeal ι hn J hJ hmul ∧
      ι.range.toAddSubgroup.relIndex (overringOfIdeal ι hn J hJ hmul).toAddSubgroup = n := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    refine ⟨y * n, J.mul_mem_left _ (hJ (Ideal.mem_span_singleton_self _)), ?_⟩
    rw [map_mul, map_natCast, ← mul_assoc, mul_comm _ (ι y), mul_assoc, hn.val_inv_mul, mul_one]
  · have hmap : J.toAddSubgroup.map (invMul ι hn) =
        (overringOfIdeal ι hn J hJ hmul).toAddSubgroup := by
      ext z
      simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup, Subring.mem_toAddSubgroup,
        mem_overringOfIdeal, invMul_apply]
    rw [← map_invMul_span ι hn, ← hmap,
      AddSubgroup.relIndex_map_map_of_injective _ _ (invMul_injective ι hn hι), hrel]

/-- **Overrings of index `n` and ideals.** Let `ι : R →+* E` be injective and `n` invertible in
`E`. The subrings `S` of `E` containing `ι(R)` in which `ι(R)` has index `n` correspond to the
ideals `J` of `R` with `n R ⊆ J`, `J * J ⊆ n J` and `[J : n R] = n`, through `J = ι⁻¹(n S)` and
`S = n⁻¹ ι(J)`. -/
noncomputable def overringEquivIdeal (hι : Function.Injective ι) :
    {S : Subring E // ι.range ≤ S ∧ ι.range.toAddSubgroup.relIndex S.toAddSubgroup = n} ≃
      {J : Ideal R // Ideal.span {(n : R)} ≤ J ∧ J * J ≤ Ideal.span {(n : R)} * J ∧
        (Ideal.span {(n : R)}).toAddSubgroup.relIndex J.toAddSubgroup = n} where
  toFun S := ⟨idealOfOverring ι hn S.val S.property.1,
    idealOfOverring_prop ι hn hι S.property.1 S.property.2⟩
  invFun J := ⟨overringOfIdeal ι hn J.val J.property.1 J.property.2.1,
    overringOfIdeal_prop ι hn hι J.property.1 J.property.2.1 J.property.2.2⟩
  left_inv S := Subtype.ext <| by
    obtain ⟨S, hle, hS⟩ := S
    ext z
    exact (mem_iff_exists_of_relIndex_eq ι hn hS).symm
  right_inv J := Subtype.ext <| by
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ invMul_injective ι hn hι hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- The ideal attached to an overring `S` of index `n` consists of the `x ∈ R` with
`n⁻¹ ι(x) ∈ S`. -/
@[simp]
theorem mem_overringEquivIdeal_iff (hι : Function.Injective ι)
    (S : {S : Subring E // ι.range ≤ S ∧ ι.range.toAddSubgroup.relIndex S.toAddSubgroup = n})
    (x : R) : x ∈ (overringEquivIdeal ι hn hι S).val ↔ ↑hn.unit⁻¹ * ι x ∈ S.val :=
  Iff.rfl

/-- The overring attached to an ideal `J` is `n⁻¹ ι(J)`. -/
@[simp]
theorem mem_overringEquivIdeal_symm_iff (hι : Function.Injective ι)
    (J : {J : Ideal R // Ideal.span {(n : R)} ≤ J ∧ J * J ≤ Ideal.span {(n : R)} * J ∧
      (Ideal.span {(n : R)}).toAddSubgroup.relIndex J.toAddSubgroup = n}) (z : E) :
    z ∈ ((overringEquivIdeal ι hn hι).symm J).val ↔ ∃ x ∈ J.val, ↑hn.unit⁻¹ * ι x = z :=
  Iff.rfl

end RingHom
