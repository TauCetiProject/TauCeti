/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.ModN
public import Mathlib.RingTheory.Henselian
public import TauCeti.RingTheory.MilnorK.Residue
import TauCeti.LinearAlgebra.FreeModule.ModN
import TauCeti.RingTheory.MilnorK.Divisible
import TauCeti.RingTheory.MilnorK.PrincipalUnits
import TauCeti.RingTheory.Valuation.Henselian

/-!
# Rigidity of the Milnor K-groups of a henselian discretely valued field

Let `v : F → ℤᵐ⁰` be a valuation on a field `F` with valuation ring `𝒪_v`, principal units
`U¹ = 1 + 𝔪_v` and residue field `k`, and let `t ∈ Fˣ` have order one. Suppose that `𝒪_v` is
henselian and that the natural number `q` is invertible in `k`. The valuation ring is henselian
in particular when `F` is complete, that is when `𝒪_v` is `𝔪_v`-adically complete (Mathlib's
instance `IsAdicComplete.henselianRing`). Then modulo `q` the Milnor K-groups of `F` are
determined by those of `k`: Serre's map `d_t = λ_t + ∂_v Π` induces, for every `n`,

`K_nᴹ(F) / q ≃ L(k)_n / q`

(`Valuation.serreMapModNEquiv`), where `A / q` is Mathlib's `ModN A q` and `L(k)_n` is the
degree-`n` piece of Serre's algebra: `L(k)_0 = K_0ᴹ(k)`, and `L(k)_{n+1} = K_{n+1}ᴹ(k) ⊕ K_nᴹ(k) Π`.
In positive degrees this is the isomorphism read off by the specialization `λ_t` and the
residue `∂_v`,

`K_{n+1}ᴹ(F) / q ≃ K_{n+1}ᴹ(k) / q × K_nᴹ(k) / q`, `x ↦ (λ_t x, ∂_v x)`

(`Valuation.milnorSpecializationResidueModNEquiv`). Behind both lies the divisibility criterion:
`x ∈ K_nᴹ(F)` is divisible by `q` in `K_nᴹ(F)` exactly when `d_t x` is divisible by `q` in `L(k)_n`
(`Valuation.exists_nsmul_eq_serreMap_iff`).

The isomorphism holds only modulo `q`, and it needs both hypotheses. Integrally, `(λ_t, ∂_v)`
kills the nonzero class `{a}` of every principal unit `a ≠ 1`. For `F = ℚ_p` with `p` odd and
`q = p`, `K_1ᴹ(F) / p` has order `p²` while `K_1ᴹ(𝔽_p) / p × K_0ᴹ(𝔽_p) / p` has order `p`. For `ℚ`
with the `5`-adic valuation, which is not henselian, and `q = 2`, the principal unit `6` is not a
square, so `{6}` is a nonzero class of `K_1ᴹ(ℚ) / 2` with `λ_5{6} = {1} = 0` and `∂_5{6} = 0`.

## Main definitions

* `Valuation.serreMapModNEquiv`: the isomorphism `K_nᴹ(F) / q ≃ L(k)_n / q` induced by Serre's
  map, in every degree `n`, with values `Valuation.serreMapModNEquiv_mkQ`.
* `Valuation.milnorSpecializationResidueModNEquiv`: the isomorphism
  `K_{n+1}ᴹ(F) / q ≃ K_{n+1}ᴹ(k) / q × K_nᴹ(k) / q` induced by `(λ_t, ∂_v)`, with values
  `Valuation.milnorSpecializationResidueModNEquiv_mkQ`.

## Main results

* `Valuation.exists_nsmul_eq_of_serreMap_eq_zero`: the kernel of `d_t` on `K_{n+1}ᴹ(F)` is divisible
  by `q`.
* `Valuation.exists_nsmul_eq_serreMap_iff`: for `x ∈ K_nᴹ(F)`, `d_t x ∈ q L(k)_n` exactly when
  `x ∈ q K_nᴹ(F)`.

## Implementation notes

Three facts combine. Serre's map sends `K_nᴹ(F)` onto `L(k)_n` (`Valuation.serreMap_surjOn_degree`).
Its kernel on `K_{n+1}ᴹ(F)` is `U¹ · K_nᴹ(F)` (`Valuation.serreMap_eq_zero_iff_of_mem_degree`),
and it is injective on `K_0ᴹ(F) = ℤ`. By Hensel's lemma every principal unit is a `q`-th power
(`ValuationSubring.exists_pow_eq_of_mem_principalUnitGroup`) of a principal unit, so
`U¹ · K_nᴹ(F) ⊆ q (U¹ · K_nᴹ(F))` (`TauCeti.MilnorK.exists_mem_span_mul_nsmul_eq`).

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Corollary III.7.3.1 and its proof.
-/

public section

open TauCeti MilnorK

open scoped WithZero

namespace Valuation

variable {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) (t : Fˣ) (ht : v.ord (t : F) = 1)

/-- Serre's map is injective on `K_0ᴹ(F)`. -/
private theorem eq_zero_of_mem_degree_zero_of_serreMap_eq_zero {w : MilnorK F}
    (hw : w ∈ degree F 0) (h : v.serreMap t ht w = 0) : w = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, (m : MilnorK F) = w :=
    ⟨degreeZeroEquiv.symm ⟨w, hw⟩, by rw [← coe_degreeZeroEquiv, LinearEquiv.apply_symm_apply]⟩
  simpa using congrArg SerreAlgebra.fst h

/-- Serre's map on `K_nᴹ(F)`, reduced modulo `q`: the map `K_nᴹ(F) / q → L(k)_n / q`. -/
private noncomputable def serreMapModN (q n : ℕ) :
    ModN (degree F n) q →ₗ[ZMod q]
      ModN (SerreAlgebra.degree (IsLocalRing.ResidueField v.valuationSubring) n) q :=
  -- `simpa` states the membership proof for `toIntLinearMap` itself rather than for the
  -- underlying map, so that `simp` can rewrite through `LinearMap.restrict`.
  ModN.map ((v.serreMap t ht).toAddMonoidHom.toIntLinearMap.restrict
    fun _ hx ↦ by simpa using v.serreMap_mem_degree t ht hx).toAddMonoidHom q

variable [HenselianRing v.valuationSubring (IsLocalRing.maximalIdeal v.valuationSubring)] {q : ℕ}
  (hq : (q : IsLocalRing.ResidueField v.valuationSubring) ≠ 0)
include hq

/-- **The kernel of Serre's map is `q`-divisible** in positive degrees if the valuation ring of `v`
is henselian and `q` is invertible in the residue field: a class `x ∈ K_{n+1}ᴹ(F)` with `d_t x = 0`
is `q y` for some `y ∈ K_{n+1}ᴹ(F)` with `d_t y = 0`. -/
theorem exists_nsmul_eq_of_serreMap_eq_zero {n : ℕ} {x : MilnorK F} (hxn : x ∈ degree F (n + 1))
    (hx : v.serreMap t ht x = 0) :
    ∃ y ∈ degree F (n + 1), v.serreMap t ht y = 0 ∧ q • y = x := by
  -- The kernel is `U¹ · K_nᴹ(F)`, and every principal unit is the `q`-th power of a principal unit.
  rw [v.serreMap_eq_zero_iff_of_mem_degree t ht hxn] at hx
  obtain ⟨y, hy, hyx⟩ := exists_mem_span_mul_nsmul_eq
    (fun a ha ↦ v.valuationSubring.exists_pow_eq_of_mem_principalUnitGroup hq ha) hx
  have hyn := span_ofUnit_mul_degree_le _ n hy
  exact ⟨y, hyn, (v.serreMap_eq_zero_iff_of_mem_degree t ht hyn).2 hy, hyx⟩

/-- **Rigidity**: if the valuation ring is henselian and `q` is invertible in the residue field,
then `x ∈ K_nᴹ(F)` is divisible by `q` in `K_nᴹ(F)` exactly when its image under Serre's map is
divisible by `q` in the degree-`n` piece `L(k)_n` of Serre's algebra. -/
theorem exists_nsmul_eq_serreMap_iff {n : ℕ} {x : MilnorK F} (hx : x ∈ degree F n) :
    (∃ z ∈ SerreAlgebra.degree _ n, q • z = v.serreMap t ht x) ↔ ∃ y ∈ degree F n, q • y = x := by
  refine ⟨fun ⟨z, hz, hzx⟩ ↦ ?_, fun ⟨y, hy, hyx⟩ ↦
    ⟨_, v.serreMap_mem_degree t ht hy, by rw [← hyx, map_nsmul]⟩⟩
  -- Lift `z` to `y ∈ K_nᴹ(F)`; then `x - q y` lies in the kernel of Serre's map.
  obtain ⟨y, hy, rfl⟩ := v.serreMap_surjOn_degree t ht n hz
  have h0 : v.serreMap t ht (x - q • y) = 0 := by simp [← hzx]
  obtain ⟨w, hw, hwx⟩ : ∃ w ∈ degree F n, q • w = x - q • y := by
    cases n with
    | zero =>
      exact ⟨0, zero_mem _, by rw [smul_zero, v.eq_zero_of_mem_degree_zero_of_serreMap_eq_zero t
        ht (sub_mem hx (nsmul_mem hy q)) h0]⟩
    | succ n =>
      obtain ⟨w, hw, -, hwx⟩ :=
        v.exists_nsmul_eq_of_serreMap_eq_zero t ht hq (sub_mem hx (nsmul_mem hy q)) h0
      exact ⟨w, hw, hwx⟩
  exact ⟨w + y, add_mem hw hy, by rw [smul_add, hwx, sub_add_cancel]⟩

private theorem bijective_serreMapModN (n : ℕ) :
    Function.Bijective (v.serreMapModN t ht q n) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc ↦ ?_, fun c ↦ ?_⟩
  · obtain ⟨x, rfl⟩ : ∃ x, ModN.mkQ q x = c := Submodule.mkQ_surjective _ c
    rw [serreMapModN, ModN.map_mkQ, ModN.mkQ_eq_zero_iff] at hc
    obtain ⟨⟨z, hz⟩, hzx⟩ := hc
    obtain ⟨y, hy, hyx⟩ := (v.exists_nsmul_eq_serreMap_iff t ht hq x.property).1
      ⟨z, hz, by simpa using congrArg Subtype.val hzx⟩
    exact ModN.mkQ_eq_zero_iff.2 ⟨⟨y, hy⟩, Subtype.ext (by simpa using hyx)⟩
  · obtain ⟨z, rfl⟩ : ∃ z, ModN.mkQ q z = c := Submodule.mkQ_surjective _ c
    obtain ⟨x, hx, hxz⟩ := v.serreMap_surjOn_degree t ht n z.property
    exact ⟨ModN.mkQ q ⟨x, hx⟩, by simp [serreMapModN, LinearMap.restrict_apply, hxz]⟩

/-- **Rigidity of Milnor K-theory**, in every degree: if the valuation ring of `v` is henselian,
for instance complete, and `q` is invertible in the residue field `k`, Serre's map induces an
isomorphism `K_nᴹ(F) / q ≃ L(k)_n / q` onto the degree-`n` piece of Serre's algebra, where
`L(k)_0 = K_0ᴹ(k)` and `L(k)_{n+1} = K_{n+1}ᴹ(k) ⊕ K_nᴹ(k) Π`
(`Valuation.serreMapModNEquiv_mkQ`). -/
noncomputable def serreMapModNEquiv (n : ℕ) :
    ModN (degree F n) q ≃ₗ[ZMod q]
      ModN (SerreAlgebra.degree (IsLocalRing.ResidueField v.valuationSubring) n) q :=
  LinearEquiv.ofBijective _ (v.bijective_serreMapModN t ht hq n)

/-- The rigidity isomorphism sends the class of `x ∈ K_nᴹ(F)` to the class of `d_t x`. -/
@[simp]
theorem serreMapModNEquiv_mkQ (n : ℕ) (x : degree F n) :
    v.serreMapModNEquiv t ht hq n (ModN.mkQ q x) =
      ModN.mkQ q ⟨v.serreMap t ht x, v.serreMap_mem_degree t ht x.property⟩ := by
  simp [serreMapModNEquiv, serreMapModN, LinearMap.restrict_apply]

/-- **Rigidity of Milnor K-theory** in positive degrees: if the valuation ring of `v` is
henselian, for instance complete, and `q` is invertible in the residue field `k`, the
specialization `λ_t` and the residue `∂_v` induce an isomorphism
`K_{n+1}ᴹ(F) / q ≃ K_{n+1}ᴹ(k) / q × K_nᴹ(k) / q`
(`Valuation.milnorSpecializationResidueModNEquiv_mkQ`). It is `Valuation.serreMapModNEquiv` in
degree `n + 1`, read through `L(k)_{n+1} ≃ K_{n+1}ᴹ(k) × K_nᴹ(k)`
(`TauCeti.SerreAlgebra.degreeSuccEquiv`). -/
noncomputable def milnorSpecializationResidueModNEquiv (n : ℕ) :
    ModN (degree F (n + 1)) q ≃ₗ[ZMod q]
      ModN (degree (IsLocalRing.ResidueField v.valuationSubring) (n + 1)) q ×
        ModN (degree (IsLocalRing.ResidueField v.valuationSubring) n) q :=
  (v.serreMapModNEquiv t ht hq (n + 1)).trans <|
    (ModN.congr (SerreAlgebra.degreeSuccEquiv n).toAddEquiv q).trans (ModN.prodLinearEquiv _ _ q)

/-- The rigidity isomorphism sends the class of `x ∈ K_{n+1}ᴹ(F)` to the classes of `λ_t x` and
`∂_v x`. -/
@[simp]
theorem milnorSpecializationResidueModNEquiv_mkQ (n : ℕ) (x : degree F (n + 1)) :
    v.milnorSpecializationResidueModNEquiv t ht hq n (ModN.mkQ q x) =
      (ModN.mkQ q ⟨v.milnorSpecialization t ht x,
          v.milnorSpecialization_mem_degree t ht x.property⟩,
        ModN.mkQ q ⟨v.milnorResidue t ht x, v.milnorResidue_mem_degree t ht x.property⟩) := by
  simp only [milnorSpecializationResidueModNEquiv, LinearEquiv.trans_apply, serreMapModNEquiv_mkQ,
    ModN.congr_mkQ, LinearEquiv.coe_toAddEquiv, ModN.prodLinearEquiv_mkQ]
  congr 2 <;> ext <;> simp [milnorSpecialization_apply, milnorResidue_apply]

end Valuation
