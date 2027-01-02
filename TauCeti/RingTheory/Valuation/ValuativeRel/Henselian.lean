/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
public import Mathlib.RingTheory.Valuation.ValuativeRel.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
import TauCeti.RingTheory.Valuation.NontrivialComap
import TauCeti.RingTheory.Valuation.ValuativeRel.Discrete
import TauCeti.RingTheory.Valuation.ValuativeRel.Extension

/-!
# Automatic valuation compatibility for Henselian valued fields

Let `K` be a Henselian valued field with nontrivial valuation
(`[HenselianRing 𝒪ᵥ[K] 𝓂ᵥ[K]] [ValuativeRel.IsNontrivial K]`, where
`𝒪ᵥ[K] := Valuation.integer (valuation K)` and `𝓂ᵥ[K] := IsLocalRing.maximalIdeal 𝒪ᵥ[K]`)
and let `R` be a ring carrying a discrete archimedean valuative relation
(`[ValuativeRel.IsDiscrete R] [MulArchimedean (ValueGroupWithZero R)]`, where
`MulArchimedean (ValueGroupWithZero R)` holds in particular whenever `ValuativeRel.IsRankLeOne R`
holds). Every ring homomorphism `f : K →+* R` sends `𝒪ᵥ[K]` into the
subring of elements of valuation at most 1, `(valuation R).integer`: for any `m ∈ 𝓂ᵥ[K]`, Hensel's
lemma (`TauCeti.HenselianRing.exists_le_pow_eq_one_add`) extracts `k`-th roots of `1 + m` in
`𝒪ᵥ[K]` for arbitrarily large `k : ℕ`, so divisibility rigidity in `R`
(`ValuativeRel.valuation_eq_one_of_forall_exists_le_pow_eq`) forces `valuation R (f (1 + m)) = 1`
and hence `valuation R (f m) ≤ 1` by ultrametricity. Multiplying any `x ∈ 𝒪ᵥ[K]` by a nonzero
element `m ∈ 𝓂ᵥ[K]` gives `x ^ n * m ∈ 𝓂ᵥ[K]` for every `n : ℕ`, so the archimedean property of
`ValueGroupWithZero R` forces `valuation R (f x) ≤ 1`.

When `ValueGroupWithZero K` is also archimedean (`[MulArchimedean (ValueGroupWithZero K)]`), the
pullback `(valuation R).comap f` is either trivial or equivalent to `valuation K`. Consequently,
every integral `K`-algebra `R` carrying a nontrivial discrete archimedean valuative relation is
automatically a `ValuativeExtension` of `K` (`ValuativeExtension.of_isIntegral`). For
nonarchimedean local fields `K` and `R`, `IsNonarchimedeanLocalField` and
`TauCeti.henselianLocalRing_integer` supply these hypotheses automatically. For `K` with nontrivial
valuation, archimedean or not, the same holds for every field extension `L` of `K`, algebraic or
not, carrying a discrete archimedean valuative relation with finite residue field
(`ValuativeExtension.of_finite_residueField`).

## Main results

* `RingHom.valuation_map_le_one_of_valuation_lt_one`: for a Henselian valued field `K` and a
  discrete archimedean valued ring `R`, `f : K →+* R` sends elements of valuation strictly less than
  `1` in `K` to elements of valuation at most `1` in `R`.
* `RingHom.valuation_map_le_one_of_valuation_le_one`: when the valuation on `K` is also nontrivial
  (`[ValuativeRel.IsNontrivial K]`), `f : K →+* R` sends elements of valuation at most `1` in `K`
  to elements of valuation at most `1` in `R`.
* `RingHom.valuation_map_eq_one_of_valuation_eq_one`: under the same hypotheses, `f : K →+* R`
  sends elements of valuation `1` in `K` to elements of valuation `1` in `R`.
* `RingHom.isEquiv_comap_valuation_iff_isNontrivial`: when the valuation on `K` is nontrivial
  (`[ValuativeRel.IsNontrivial K]`) and `ValueGroupWithZero K` is archimedean
  (`[MulArchimedean (ValueGroupWithZero K)]`), `(valuation R).comap f` is equivalent to
  `valuation K` if and only if it is nontrivial.
* `RingEquiv.map_vle_map_iff_of_henselianRing`: ring isomorphisms from a Henselian field with
  nontrivial archimedean valuation onto a field with nontrivial discrete archimedean valuation
  preserve and reflect the valuative relations.
* `ValuativeExtension.of_isIntegral`: if `K` is a Henselian valued field with nontrivial archimedean
  valuation (`[ValuativeRel.IsNontrivial K] [MulArchimedean (ValueGroupWithZero K)]`) and `R` is
  an integral `K`-algebra carrying a nontrivial discrete archimedean valuative relation, then `R` is
  a `ValuativeExtension` of `K`.
* `ValuativeExtension.of_finite_residueField`: if `K` is a Henselian valued field with nontrivial
  valuation (`[ValuativeRel.IsNontrivial K]`) and `L` is a field extension of `K` carrying a
  discrete archimedean valuative relation with finite residue field, then `L` is a
  `ValuativeExtension` of `K`.

## Implementation notes

`ValuativeExtension.of_isIntegral` is a `theorem` rather than a global `instance`, matching
`ValuativeExtension.trans`, to avoid firing global backward typeclass search for `Field K`,
`HenselianRing`, `IsDiscrete R`, `MulArchimedean`, and `Algebra.IsIntegral K R` on every
`ValuativeExtension` query.

## References

* F. K. Schmidt, *Mehrfach perfekte Körper*, Math. Ann. 108 (1933), 1–25.
* [A. J. Engler and A. Prestel, *Valued Fields*][engler2005], Corollary 4.1.4.
* J. Neukirch, *Algebraic Number Theory*, Chapter II, §4.
-/

public section
noncomputable section

open ValuativeRel

local notation "𝒪ᵥ[" K "]" => Valuation.integer (valuation K)
local notation "𝓂ᵥ[" K "]" => IsLocalRing.maximalIdeal ↥𝒪ᵥ[K]

section RingHom

variable {K R : Type*} [Field K] [ValuativeRel K] [HenselianRing 𝒪ᵥ[K] 𝓂ᵥ[K]]
  [Ring R] [ValuativeRel R] [IsDiscrete R] [MulArchimedean (ValueGroupWithZero R)]

namespace RingHom

/-- Every homomorphism from a Henselian valued field `K` into a discrete archimedean valued ring
`R` sends elements of valuation strictly less than `1` to elements of valuation at most `1`. -/
theorem valuation_map_le_one_of_valuation_lt_one (f : K →+* R) {m : K}
    (hm : valuation K m < 1) :
    valuation R (f m) ≤ 1 := by
  have h1m : valuation K (1 + m) = 1 := (valuation K).map_one_add_of_lt hm
  have h1m0 : 1 + m ≠ 0 := by rintro h; simp [h] at h1m
  have hf1m0 : valuation R (f (1 + m)) ≠ 0 := by
    simpa only [Valuation.comap_apply] using ((valuation R).comap f).ne_zero_iff.2 h1m0
  have hm' : (⟨m, hm.le⟩ : 𝒪ᵥ[K]) ∈ 𝓂ᵥ[K] :=
    (IsLocalRing.mem_maximalIdeal _).2 (Valuation.Integer.not_isUnit_iff_valuation_lt_one.2 hm)
  have hf1m : valuation R (f (1 + m)) = 1 :=
    valuation_eq_one_of_forall_exists_le_pow_eq hf1m0 fun n ↦ by
      obtain ⟨k, hkn, a, ha⟩ := TauCeti.HenselianRing.exists_le_pow_eq_one_add hm' n
      have ha' := congrArg ((↑) : 𝒪ᵥ[K] → K) ha
      simp only [Subring.coe_pow, Subring.coe_add, Subring.coe_one] at ha'
      exact ⟨k, hkn, f (a : K), by rw [← map_pow, ha']⟩
  by_contra! hgt
  have hlt : valuation R (1 : R) < valuation R (f m) := by rwa [map_one]
  have hadd : valuation R (1 + f m) = 1 := by simpa only [map_add, map_one] using hf1m
  exact hgt.ne' ((valuation R).map_add_eq_of_lt_right hlt ▸ hadd)

/-- **Integers of a Henselian valued field with nontrivial valuation map into the subring of
elements of valuation at most 1, `(valuation R).integer`,** under any homomorphism into a discrete
archimedean valued ring: `valuation K x ≤ 1 → valuation R (f x) ≤ 1`. -/
theorem valuation_map_le_one_of_valuation_le_one [IsNontrivial K] (f : K →+* R) {x : K}
    (hx : valuation K x ≤ 1) :
    valuation R (f x) ≤ 1 := by
  by_contra! hgt
  obtain ⟨γ, hγ0, hγ1⟩ := IsNontrivial.exists_lt_one (R := K)
  obtain ⟨m, rfl⟩ := valuation_surjective γ
  have hm0 : m ≠ 0 := by rintro rfl; simp at hγ0
  have hfm0 : valuation R (f m) ≠ 0 := by
    simpa only [Valuation.comap_apply] using ((valuation R).comap f).ne_zero_iff.2 hm0
  obtain ⟨n, hn⟩ := MulArchimedean.arch (valuation R (f m))⁻¹ hgt
  have hlt : valuation K (x ^ (n + 1) * m) < 1 := by
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hx)).trans_lt hγ1
  have hle := f.valuation_map_le_one_of_valuation_lt_one hlt
  simp only [map_mul, map_pow] at hle
  have hgt' : 1 < valuation R (f x) ^ (n + 1) * valuation R (f m) :=
    calc (1 : ValueGroupWithZero R)
        = (valuation R (f m))⁻¹ * valuation R (f m) := (inv_mul_cancel₀ hfm0).symm
      _ < valuation R (f x) ^ (n + 1) * valuation R (f m) :=
          mul_lt_mul_of_pos_right (hn.trans_lt (pow_lt_pow_right₀ hgt n.lt_succ_self))
            (pos_iff_ne_zero.2 hfm0)
  exact hgt'.not_ge hle

/-- **Elements of valuation `1` keep valuation `1`** under any homomorphism from a Henselian valued
field with nontrivial valuation into a discrete archimedean valued ring:
`valuation K x = 1 → valuation R (f x) = 1`. -/
theorem valuation_map_eq_one_of_valuation_eq_one [IsNontrivial K] (f : K →+* R) {x : K}
    (hx : valuation K x = 1) :
    valuation R (f x) = 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hx_inv : valuation K x⁻¹ ≤ 1 := by
    rw [map_inv₀, hx, inv_one]
  have h1 := f.valuation_map_le_one_of_valuation_le_one hx.le
  have h2 := f.valuation_map_le_one_of_valuation_le_one hx_inv
  have hmul : valuation R (f x) * valuation R (f x⁻¹) = 1 := by
    have h := mul_inv_cancel₀ (((valuation R).comap f).ne_zero_iff.2 hx0)
    rw [← map_inv₀ ((valuation R).comap f) x] at h
    simpa only [Valuation.comap_apply] using h
  exact le_antisymm h1 (hmul ▸ mul_le_of_le_one_right zero_le h2)

/-- **Dichotomy for discrete archimedean valuations pulled back to a Henselian valued field with
nontrivial archimedean valuation.** The pullback of `valuation R` along `f : K →+* R` is equivalent
to `valuation K` if and only if it is nontrivial. -/
theorem isEquiv_comap_valuation_iff_isNontrivial [IsNontrivial K]
    [MulArchimedean (ValueGroupWithZero K)] (f : K →+* R) :
    ((valuation R).comap f).IsEquiv (valuation K) ↔ ((valuation R).comap f).IsNontrivial := by
  refine ⟨fun heq ↦ heq.isNontrivial_iff.2 inferInstance, fun hnt ↦ ?_⟩
  refine Valuation.isEquiv_iff_val_le_one.2 fun {x} ↦
    ⟨fun hx ↦ ?_, fun hx ↦ by
      simpa only [Valuation.comap_apply] using f.valuation_map_le_one_of_valuation_le_one hx⟩
  rw [Valuation.comap_apply] at hx
  by_contra! hvx
  have hx0 : x ≠ 0 := by rintro rfl; simp at hvx
  obtain ⟨y, hy⟩ := hnt.exists_one_lt
  obtain ⟨n, hn⟩ := MulArchimedean.arch (valuation K y) hvx
  have hdiv : valuation K (y / x ^ n) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_one.trans hvx) n)]
    exact hn
  have hle := f.valuation_map_le_one_of_valuation_le_one hdiv
  have hy_eq : y = y / x ^ n * x ^ n := (div_mul_cancel₀ y (pow_ne_zero n hx0)).symm
  rw [Valuation.comap_apply, hy_eq] at hy
  simp only [map_mul, map_pow] at hy
  exact hy.not_ge (mul_le_one hle (pow_le_one hx n))

end RingHom

end RingHom

/-- A ring isomorphism from a Henselian field with nontrivial archimedean valuation onto a field
with nontrivial discrete archimedean valuation preserves and reflects the valuative relations. -/
theorem RingEquiv.map_vle_map_iff_of_henselianRing {K L : Type*} [Field K] [ValuativeRel K]
    [HenselianRing 𝒪ᵥ[K] 𝓂ᵥ[K]] [IsNontrivial K] [MulArchimedean (ValueGroupWithZero K)]
    [Field L] [ValuativeRel L] [IsDiscrete L] [IsNontrivial L]
    [MulArchimedean (ValueGroupWithZero L)] (e : K ≃+* L) (x y : K) :
    e x ≤ᵥ e y ↔ x ≤ᵥ y := by
  have hnt : ((valuation L).comap (e : K →+* L)).IsNontrivial := by
    obtain ⟨x, hx, hx1⟩ := (inferInstance : (valuation L).IsNontrivial).exists_val_nontrivial
    exact ⟨e.symm x, by simpa using hx, by simpa using hx1⟩
  rw [(valuation L).vle_iff_le, (valuation K).vle_iff_le]
  exact (e : K →+* L).isEquiv_comap_valuation_iff_isNontrivial.2 hnt x y

/-- **Automatic valuation compatibility along integral extensions of a Henselian rank-one field.**
If `K` is a Henselian valued field with nontrivial archimedean valuation
(`[ValuativeRel.IsNontrivial K] [MulArchimedean (ValueGroupWithZero K)]`) and `R` is an integral
`K`-algebra carrying a nontrivial discrete archimedean valuative relation, then `R` is a
`ValuativeExtension` of `K`. Over a field `K`, `Algebra.IsAlgebraic K R` and `Module.Finite K R`
synthesize `Algebra.IsIntegral K R`; when both `K` and `R` are nonarchimedean local fields,
`IsNonarchimedeanLocalField` together with `TauCeti.henselianLocalRing_integer` discharges the
remaining valuation hypotheses. -/
theorem ValuativeExtension.of_isIntegral (K R : Type*) [Field K] [ValuativeRel K]
    [HenselianRing 𝒪ᵥ[K] 𝓂ᵥ[K]] [IsNontrivial K] [MulArchimedean (ValueGroupWithZero K)]
    [Ring R] [ValuativeRel R] [IsDiscrete R] [MulArchimedean (ValueGroupWithZero R)]
    [IsNontrivial R] [Algebra K R] [Algebra.IsIntegral K R] :
    ValuativeExtension K R := by
  have hnt : ((valuation R).comap (algebraMap K R)).IsNontrivial :=
    (valuation R).isNontrivial_comap_algebraMap
  exact .of_isEquiv_comap ((algebraMap K R).isEquiv_comap_valuation_iff_isNontrivial.2 hnt)

/-- **Automatic valuation compatibility for finite residue fields.** If `K` is a Henselian valued
field with nontrivial valuation and `L` is a field extension of `K`, algebraic or not, carrying a
discrete archimedean valuative relation with finite residue field, then `L` is a
`ValuativeExtension` of `K`. -/
theorem ValuativeExtension.of_finite_residueField (K L : Type*) [Field K] [ValuativeRel K]
    [HenselianRing 𝒪ᵥ[K] 𝓂ᵥ[K]] [IsNontrivial K]
    [Field L] [ValuativeRel L] [IsDiscrete L] [MulArchimedean (ValueGroupWithZero L)]
    [Finite (IsLocalRing.ResidueField 𝒪ᵥ[L])] [Algebra K L] :
    ValuativeExtension K L := by
  refine .of_isEquiv_comap (Valuation.isEquiv_iff_val_le_one.2 fun {x} ↦
    ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩)
  · rw [Valuation.comap_apply, ← Valuation.mem_integer_iff] at hx
    by_contra! hgt
    -- For `q` the order of the residue field of `L`, the image of `x ^ q - x` in `L` has
    -- valuation less than one. But its inverse has valuation less than one in `K`, so at most
    -- one in `L`.
    set q := Nat.card (IsLocalRing.ResidueField 𝒪ᵥ[L])
    let u : 𝒪ᵥ[L] := ⟨algebraMap K L x, hx⟩
    have hu : u ^ q - u ∈ 𝓂ᵥ[L] :=
      IsLocalRing.pow_natCard_residueField_sub_self_mem_maximalIdeal u
    have hL : valuation L (algebraMap K L (x ^ q - x)) < 1 := by
      simpa only [u, AddSubgroupClass.coe_sub, Subring.coe_pow, ← map_pow, ← map_sub] using
        (valuation L).mem_maximalIdeal_iff.1 hu
    have hlt : valuation K x < valuation K (x ^ q) := by
      rw [map_pow]
      exact lt_self_pow₀ hgt Finite.one_lt_card
    have hK : 1 < valuation K (x ^ q - x) := by
      rw [Valuation.map_sub_eq_of_lt_left _ hlt]
      exact hgt.trans hlt
    have h0 : 0 < valuation L (algebraMap K L (x ^ q - x)) :=
      pos_iff_ne_zero.2 <| (valuation L).ne_zero_iff.2 <| (map_ne_zero _).2 <|
        (valuation K).ne_zero_iff.1 (zero_lt_one.trans hK).ne'
    have hinv := (algebraMap K L).valuation_map_le_one_of_valuation_lt_one
      (m := (x ^ q - x)⁻¹) (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hK)
    rw [map_inv₀, map_inv₀, inv_le_one₀ h0] at hinv
    exact hinv.not_gt hL
  · rw [Valuation.comap_apply]
    exact (algebraMap K L).valuation_map_le_one_of_valuation_le_one hx
