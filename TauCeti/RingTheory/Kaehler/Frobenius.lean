/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.RingTheory.Derivation.Frobenius.Basic
import TauCeti.Algebra.Field.Subfield.Basic

/-!
# Kähler differentials and Frobenius

When `p`-th powers generate an algebra modulo `p` over its base, the module of relative
differentials is `p`-divisible (`TauCeti.kaehler_eq_smul_of_map_frobeniusImage_eq_top`).

Every derivation out of a field `k` of prime characteristic `p` vanishes on the Frobenius subfield
`k ^ p = (frobenius k p).fieldRange`, so for any base ring `R` whose image in `k` lies in
`k ^ p`, the module of Kähler differentials `Ω[k⁄R]` is canonically `k`-linearly isomorphic to
`Ω[k⁄(frobenius k p).fieldRange]`.

## Main definitions

* `TauCeti.kaehlerEquivFieldRangeFrobenius`: the canonical `k`-linear equivalence
  `Ω[k⁄R] ≃ₗ[k] Ω[k⁄(frobenius k p).fieldRange]`.
-/

public section

noncomputable section

namespace TauCeti

open KaehlerDifferential

open Ideal in
/-- If the `p`-th powers generate the reduction of `S` modulo `p` over `R`, every relative
Kähler differential is divisible by `p`. -/
theorem kaehler_eq_smul_of_map_frobeniusImage_eq_top {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {p : ℕ}
    (hU : (frobeniusImage R S p).map (Ideal.Quotient.mkₐ R (span {(p : S)})) = ⊤) :
    (⊤ : Submodule S Ω[S⁄R]) = span {(p : S)} • (⊤ : Submodule S Ω[S⁄R]) := by
  let f := Ideal.Quotient.mkₐ R (span {(p : S)})
  let U := frobeniusImage R S p
  let W := span {(p : S)} • (⊤ : Submodule S Ω[S⁄R])
  have hp (ω : Ω[S⁄R]) : (p : S) • ω ∈ W :=
    Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top
  have hD : ∀ y ∈ U, D R S y ∈ W := by
    intro y hy
    induction hy using frobeniusImage_induction with
    | pow s =>
      rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul S]
      exact hp _
    | algebraMap => simp
    | add _ _ _ _ hx hy => rw [map_add]; exact W.add_mem hx hy
    | mul _ _ _ _ hx hy =>
      rw [Derivation.leibniz]
      exact W.add_mem (W.smul_mem _ hy) (W.smul_mem _ hx)
  refine (top_unique ?_).symm
  refine (span_range_derivation R S).ge.trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨x, rfl⟩
  have hx : f x ∈ U.map f := hU.ge Algebra.mem_top
  obtain ⟨y, hy, he⟩ := hx
  rw [Ideal.Quotient.mkₐ_eq_mk] at he
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he.symm)
  rw [sub_eq_iff_eq_add.mp hz, map_add, Derivation.leibniz, Derivation.map_natCast,
    smul_zero, add_zero]
  exact W.add_mem (hp _) (hD y hy)

variable (p : ℕ) [Fact p.Prime] (R k : Type*) [CommRing R] [Field k] [ExpChar k p] [Algebra R k]

/-- The canonical `k`-linear equivalence `Ω[k⁄R] ≃ₗ[k] Ω[k⁄k ^ p]` when the image of `R` in `k`
lies in the Frobenius subfield `k ^ p`. -/
def kaehlerEquivFieldRangeFrobenius
    (hR : ∀ r : R, algebraMap R k r ∈ (frobenius k p).fieldRange) :
    Ω[k⁄R] ≃ₗ[k] Ω[k⁄(frobenius k p).fieldRange] :=
  letI := (frobenius k p).fieldRange.restrictAlgebra hR
  haveI := (frobenius k p).fieldRange.isScalarTower_restrictAlgebra hR
  let fwd : Ω[k⁄R] →ₗ[k] Ω[k⁄(frobenius k p).fieldRange] :=
    KaehlerDifferential.map R (frobenius k p).fieldRange k k
  let bwd : Ω[k⁄(frobenius k p).fieldRange] →ₗ[k] Ω[k⁄R] :=
    ((D R k).ofMapAlgebraMap fun c ↦
      (D R k).map_eq_zero_of_mem_fieldRange_frobenius c.property).liftKaehlerDifferential
  LinearEquiv.ofLinearMap fwd bwd
    (Derivation.liftKaehlerDifferential_unique _ _ (by
      ext x
      simp [fwd, bwd]))
    (Derivation.liftKaehlerDifferential_unique _ _ (by
      ext x
      simp [fwd, bwd]))

/-- `kaehlerEquivFieldRangeFrobenius` sends `D R k x` to `D (frobenius k p).fieldRange k x`. -/
@[simp]
theorem kaehlerEquivFieldRangeFrobenius_D
    (hR : ∀ r : R, algebraMap R k r ∈ (frobenius k p).fieldRange) (x : k) :
    kaehlerEquivFieldRangeFrobenius p R k hR (D R k x) = D (frobenius k p).fieldRange k x := by
  let := (frobenius k p).fieldRange.restrictAlgebra hR
  have := (frobenius k p).fieldRange.isScalarTower_restrictAlgebra hR
  rw [kaehlerEquivFieldRangeFrobenius, LinearEquiv.coe_ofLinearMap, KaehlerDifferential.map_D,
    Algebra.algebraMap_self, RingHom.id_apply]

/-- The inverse of `kaehlerEquivFieldRangeFrobenius` sends `D (frobenius k p).fieldRange k x` to
`D R k x`. -/
@[simp]
theorem kaehlerEquivFieldRangeFrobenius_symm_D
    (hR : ∀ r : R, algebraMap R k r ∈ (frobenius k p).fieldRange) (x : k) :
    (kaehlerEquivFieldRangeFrobenius p R k hR).symm (D (frobenius k p).fieldRange k x) =
      D R k x := by
  let := (frobenius k p).fieldRange.restrictAlgebra hR
  have := (frobenius k p).fieldRange.isScalarTower_restrictAlgebra hR
  rw [kaehlerEquivFieldRangeFrobenius, LinearEquiv.symm_ofLinearMap, LinearEquiv.coe_ofLinearMap,
    Derivation.liftKaehlerDifferential_comp_D, Derivation.coe_ofMapAlgebraMap]

end TauCeti

end
