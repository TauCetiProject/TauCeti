/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.ModN
public import Mathlib.RingTheory.Henselian
public import TauCeti.RingTheory.MilnorK.Residue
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

(`Valuation.milnorModNEquiv`). Behind both lies the divisibility criterion: `x ∈ K_nᴹ(F)` is
divisible by `q` in `K_nᴹ(F)` exactly when `d_t x` is divisible by `q` in `L(k)_n`
(`Valuation.exists_nsmul_eq_serreMap_iff`).

The isomorphism holds only modulo `q`, and it needs both hypotheses. Integrally, `(λ_t, ∂_v)`
kills the nonzero class `{a}` of every principal unit `a ≠ 1`. For `F = ℚ_p` with `p` odd and
`q = p`, `K_1ᴹ(F) / p` has order `p²` while `K_1ᴹ(𝔽_p) / p × K_0ᴹ(𝔽_p) / p` has order `p`. For `ℚ`
with the `5`-adic valuation, which is not henselian, and `q = 2`, the principal unit `6` is not a
square, so `{6}` is a nonzero class of `K_1ᴹ(ℚ) / 2` with `λ_5{6} = {1} = 0` and `∂_5{6} = 0`.

## Main definitions

* `Valuation.serreMapModNEquiv`: the isomorphism `K_nᴹ(F) / q ≃ L(k)_n / q` induced by Serre's
  map, in every degree `n`, with values `Valuation.serreMapModNEquiv_mkQ`.
* `Valuation.milnorModNEquiv`: the isomorphism `K_{n+1}ᴹ(F) / q ≃ K_{n+1}ᴹ(k) / q × K_nᴹ(k) / q`
  induced by `(λ_t, ∂_v)`, with values `Valuation.milnorModNEquiv_mkQ`.

## Main results

* `Valuation.exists_nsmul_eq_serreMap_iff`: for `x ∈ K_nᴹ(F)`, `d_t x ∈ q L(k)_n` exactly when
  `x ∈ q K_nᴹ(F)`.

## Implementation notes

Three facts combine. Serre's map sends `K_nᴹ(F)` onto `L(k)_n` (`Valuation.serreMap_surjOn_degree`).
Its kernel on `K_{n+1}ᴹ(F)` is `U¹ · K_nᴹ(F)` (`Valuation.serreMap_eq_zero_iff_of_mem_degree`),
and it is injective on `K_0ᴹ(F) = ℤ`. By Hensel's lemma every principal unit is a `q`-th power
(`ValuationSubring.exists_pow_eq_of_mem_principalUnitGroup`), so `U¹ · K_nᴹ(F) ⊆ q K_{n+1}ᴹ(F)`
(`TauCeti.MilnorK.exists_nsmul_eq_of_mem_span_mul`).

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
  -- underlying map, so that `simp` can rewrite through `LinearMap.restrict` below.
  (Submodule.liftQ _ ((Submodule.mkQ _).comp
      ((v.serreMap t ht).toAddMonoidHom.toIntLinearMap.restrict
        fun _ hx ↦ by simpa using v.serreMap_mem_degree t ht hx))
    (by
      rintro _ ⟨x, rfl⟩
      simp [ZModModule.char_nsmul_eq_zero])).toAddMonoidHom.toZModLinearMap q

private theorem serreMapModN_mk (q n : ℕ) (x : degree F n) :
    v.serreMapModN t ht q n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨v.serreMap t ht x, v.serreMap_mem_degree t ht x.property⟩ := by
  simp [serreMapModN, LinearMap.restrict_apply]

/-- The map `K_{n+1}ᴹ(F) / q → K_{n+1}ᴹ(k) / q × K_nᴹ(k) / q` induced by `(λ_t, ∂_v)`. -/
private noncomputable def specializationResidueModN (q n : ℕ) :
    ModN (degree F (n + 1)) q →ₗ[ZMod q]
      ModN (degree (IsLocalRing.ResidueField v.valuationSubring) (n + 1)) q ×
        ModN (degree (IsLocalRing.ResidueField v.valuationSubring) n) q :=
  -- As in `serreMapModN`, `simpa` states the membership proofs for `toIntLinearMap` itself.
  (Submodule.liftQ _
    (((Submodule.mkQ _).comp ((v.milnorSpecialization t ht).toAddMonoidHom.toIntLinearMap.restrict
        fun _ hx ↦ by simpa using v.milnorSpecialization_mem_degree t ht hx)).prod
      ((Submodule.mkQ _).comp ((v.milnorResidue t ht).toIntLinearMap.restrict
        fun _ hx ↦ by simpa using v.milnorResidue_mem_degree t ht hx)))
    (by
      rintro _ ⟨x, rfl⟩
      simp [ZModModule.char_nsmul_eq_zero])).toAddMonoidHom.toZModLinearMap q

private theorem specializationResidueModN_mk (q n : ℕ) (x : degree F (n + 1)) :
    v.specializationResidueModN t ht q n (Submodule.Quotient.mk x) =
      (Submodule.Quotient.mk ⟨v.milnorSpecialization t ht x,
          v.milnorSpecialization_mem_degree t ht x.property⟩,
        Submodule.Quotient.mk ⟨v.milnorResidue t ht x,
          v.milnorResidue_mem_degree t ht x.property⟩) := by
  simp [specializationResidueModN, LinearMap.restrict_apply]

variable [HenselianRing v.valuationSubring (IsLocalRing.maximalIdeal v.valuationSubring)] {q : ℕ}
  (hq : (q : IsLocalRing.ResidueField v.valuationSubring) ≠ 0)
include hq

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
      -- The kernel is `U¹ · K_nᴹ(F)`, and every principal unit is a `q`-th power.
      exact MilnorK.exists_nsmul_eq_of_mem_span_mul
        (fun a ha ↦ (v.valuationSubring.exists_pow_eq_of_mem_principalUnitGroup hq ha).imp
          fun _ hb ↦ hb.2)
        ((v.serreMap_eq_zero_iff_of_mem_degree t ht (sub_mem hx (nsmul_mem hy q))).1 h0)
  exact ⟨w + y, add_mem hw hy, by rw [smul_add, hwx, sub_add_cancel]⟩

private theorem bijective_serreMapModN (n : ℕ) :
    Function.Bijective (v.serreMapModN t ht q n) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc ↦ ?_, fun c ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have hz : ∃ z ∈ SerreAlgebra.degree _ n, q • z = v.serreMap t ht x := by
      simpa [serreMapModN_mk, Submodule.Quotient.mk_eq_zero, Subtype.ext_iff] using hc
    simpa [Submodule.Quotient.mk_eq_zero, Subtype.ext_iff] using
      (v.exists_nsmul_eq_serreMap_iff t ht hq x.property).1 hz
  · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨x, hx, hxz⟩ := v.serreMap_surjOn_degree t ht n z.property
    exact ⟨Submodule.Quotient.mk ⟨x, hx⟩, by simp [serreMapModN_mk, hxz]⟩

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
  simp [serreMapModNEquiv, ModN.mkQ, serreMapModN_mk]

private theorem bijective_specializationResidueModN (n : ℕ) :
    Function.Bijective (v.specializationResidueModN t ht q n) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc ↦ ?_, fun ⟨c₁, c₂⟩ ↦ ?_⟩
  · -- Both components of `d_t x` are divisible by `q`, hence so is `x`.
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have hc' : (∃ a ∈ degree _ (n + 1), q • a = v.milnorSpecialization t ht x) ∧
        ∃ b ∈ degree _ n, q • b = v.milnorResidue t ht x := by
      simpa [specializationResidueModN_mk, Submodule.Quotient.mk_eq_zero, Subtype.ext_iff] using hc
    obtain ⟨⟨a, ha, hax⟩, b, hb, hbx⟩ := hc'
    obtain ⟨y, hy, hyx⟩ := (v.exists_nsmul_eq_serreMap_iff t ht hq x.property).1
      ⟨⟨a, b⟩, SerreAlgebra.mem_degree_succ.2 ⟨ha, hb⟩, by
        ext
        · simpa [← milnorSpecialization_apply] using hax
        · simpa [← milnorResidue_apply] using hbx⟩
    simpa [Submodule.Quotient.mk_eq_zero, Subtype.ext_iff] using ⟨y, hy, hyx⟩
  · obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ c₁
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ c₂
    obtain ⟨x, hx, hxz⟩ := v.serreMap_surjOn_degree t ht (n + 1)
      (SerreAlgebra.mem_degree_succ.2 ⟨a.property, b.property⟩ : (⟨a, b⟩ : SerreAlgebra _) ∈ _)
    refine ⟨Submodule.Quotient.mk ⟨x, hx⟩, ?_⟩
    simp [specializationResidueModN_mk, milnorSpecialization_apply, milnorResidue_apply, hxz]

/-- **Rigidity of Milnor K-theory** in positive degrees: if the valuation ring of `v` is
henselian, for instance complete, and `q` is invertible in the residue field `k`, the
specialization `λ_t` and the residue `∂_v` induce an isomorphism
`K_{n+1}ᴹ(F) / q ≃ K_{n+1}ᴹ(k) / q × K_nᴹ(k) / q` (`Valuation.milnorModNEquiv_mkQ`). -/
noncomputable def milnorModNEquiv (n : ℕ) :
    ModN (degree F (n + 1)) q ≃ₗ[ZMod q]
      ModN (degree (IsLocalRing.ResidueField v.valuationSubring) (n + 1)) q ×
        ModN (degree (IsLocalRing.ResidueField v.valuationSubring) n) q :=
  LinearEquiv.ofBijective _ (v.bijective_specializationResidueModN t ht hq n)

/-- The rigidity isomorphism sends the class of `x ∈ K_{n+1}ᴹ(F)` to the classes of `λ_t x` and
`∂_v x`. -/
@[simp]
theorem milnorModNEquiv_mkQ (n : ℕ) (x : degree F (n + 1)) :
    v.milnorModNEquiv t ht hq n (ModN.mkQ q x) =
      (ModN.mkQ q ⟨v.milnorSpecialization t ht x,
          v.milnorSpecialization_mem_degree t ht x.property⟩,
        ModN.mkQ q ⟨v.milnorResidue t ht x, v.milnorResidue_mem_degree t ht x.property⟩) := by
  simp [milnorModNEquiv, ModN.mkQ, specializationResidueModN_mk]

end Valuation
