/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Parahoric.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Parahoric.Conj

/-!
# Shift operators between parahoric invariants of `GL_m(K)`

Let `K` be a field with valuation subring `A` and maximal ideal `𝔪`, let `m` be a finite linear
order, and let `ϖ : Kˣ` have the largest valuation below `1` (e.g. a uniformizer in the discrete
case). For `a : m`, let `P'_a` be the parahoric subgroup of `GL_m(A)` in which index `a` is moved to
the bottom of the order, and let `Q_a := TauCeti.parahoricSubgroupMinCol 𝔪 a`. For a representation
`ρ` of `GL_m(K)`, the operator `ρ (GeneralLinearGroup.diagonal (Pi.mulSingle a ϖ⁻¹))` carries
`P'_a`-fixed vectors to
`Q_a`-fixed vectors. These are the shift operators consumed by the parahoric descent in
`TauCeti.RepresentationTheory.Iwahori.Parahoric.Descent`.

## Main results

* `Representation.diagGL_mulSingle_inv_mem_invariants_parahoricSubgroupMinCol`: the shift operator
  `ρ (GeneralLinearGroup.diagonal (Pi.mulSingle a ϖ⁻¹))` carries the vectors fixed by `P'_a` to
  vectors fixed by `Q_a`.

## References

* W. Casselman, *The unramified principal series of `p`-adic groups. I. The spherical function*,
  Compositio Math. **40** (1980), 387–406, Proposition 3.6.

## Provenance

Adapted from the shift-operator step of `New.IsExponent.eq_zero_of_eq_zero_on_spherical` in
`src/Lib/LocalGL/Iwahori/SphericalExponents.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), stated for an
arbitrary representation over a commutative ring and an arbitrary valuation subring.
-/

public section

open Matrix

variable {R K V m : Type*} [Field K] [Fintype m] [LinearOrder m]

namespace Representation

variable [CommRing R] [AddCommGroup V] [Module R V]

/-- Let `ϖ` have the largest valuation below `1` in the valuation subring `A`. The shift operator
`ρ (GeneralLinearGroup.diagonal (Pi.mulSingle a ϖ⁻¹))` carries the vectors fixed by the parahoric
subgroup `P'_a`, in
which index `a` is moved to the bottom of the order, to vectors fixed by
`Q_a = parahoricSubgroupMinCol 𝔪 a`. -/
theorem diagGL_mulSingle_inv_mem_invariants_parahoricSubgroupMinCol
    (ρ : Representation R (GL m K) V) {A : ValuationSubring K} (a : m) {ϖ : Kˣ}
    (hϖ : A.valuation (ϖ : K) < 1)
    (hϖ_max : ∀ x : K, A.valuation x < 1 → A.valuation x ≤ A.valuation (ϖ : K)) {z : V}
    (hz : z ∈ invariants ((ρ.comp (GeneralLinearGroup.map (algebraMap A K))).comp
      (TauCeti.parahoricSubgroup
        (Function.update (fun i : m ↦ WithBot.some (OrderDual.toDual (min i a))) a ⊥)
        (IsLocalRing.maximalIdeal A)).subtype)) :
    ρ (GeneralLinearGroup.diagonal (Pi.mulSingle a ϖ⁻¹)) z ∈
      invariants ((ρ.comp (GeneralLinearGroup.map (algebraMap A K))).comp
        (TauCeti.parahoricSubgroupMinCol (IsLocalRing.maximalIdeal A) a).subtype) := by
  intro k
  obtain ⟨hk_min, hk_col⟩ := (TauCeti.mem_parahoricSubgroupMinCol _ _ _).mp k.property
  obtain ⟨k', hk', hk'_eq⟩ := Subgroup.mem_map.mp <|
    A.conj_diagGL_mulSingle_inv_mem_map_parahoricSubgroup a hϖ hϖ_max ⟨k, hk_min, rfl⟩
      fun r hr ↦ (A.valuation_lt_one_iff _).mp (hk_col r hr)
  have hk'_mem := TauCeti.parahoricSubgroup_le_of_lt_imp_lt
    (τ := Function.update (fun j : m ↦ WithBot.some (OrderDual.toDual (min j a))) a ⊥)
    (τ' := Function.update (fun j : m ↦ OrderDual.toDual ((min j a : m) : WithTop m)) a
      (OrderDual.toDual ⊤)) (fun b c hbc ↦ ?_) _ hk'
  · have hfix : ρ (GeneralLinearGroup.map (algebraMap A K) k') z = z := hz ⟨k', hk'_mem⟩
    rw [hk'_eq] at hfix
    conv_rhs => rw [← hfix]
    simp [map_mul, mul_assoc]
  · rcases eq_or_ne b a with rfl | hb <;> rcases eq_or_ne c b with rfl | hc
    · exact absurd hbc (lt_irrefl _)
    · rw [Function.update_self, Function.update_of_ne hc]
      exact WithTop.coe_lt_top _
    · simp [Function.update_of_ne hb] at hbc ⊢
    · rcases eq_or_ne c a with rfl | hca
      · simp [Function.update_of_ne hb] at hbc
      · simpa [Function.update_of_ne hb, Function.update_of_ne hca] using hbc

end Representation
