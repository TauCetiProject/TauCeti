/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TorsionClass
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.NumberTheory.NumberField.Ideal.Torsion

/-!
# The number of `I`-torsion points of `(𝔸_f/Ô)ⁿ`

Let `R` be a Dedekind domain with fraction field `K` and `n` a finite type. The `R`-module
`T_n = (𝔸_f/Ô)ⁿ` is isomorphic to `(K/R)ⁿ` (`IsDedekindDomain.FiniteAdeleRing.adelicTorsionEquiv`),
and the elements of a product killed by a set of scalars are the families of elements killed by
it (`Submodule.torsionBySet_pi`). So for every set `s ⊆ R` the `s`-torsion of `T_n` has
`#(K/R)[s] ^ |n|` elements.

For the ring of integers `𝓞_E` of a number field `E` and an ideal `I ≠ 0`, the `I`-torsion of
`E/𝓞_E` is `I⁻¹/𝓞_E`, of size `N(I)` (`Ideal.natCard_torsionBySet_quotient_one`). Hence the
`I`-torsion of `𝔸_f/Ô` has `N(I)` elements and the `I`-torsion of `T_n` has `N(I) ^ |n|` elements.
The counts also hold for `I = 0` with the convention that `Nat.card` of an infinite type is `0`.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.natCard_torsionBySet_pi_adeleQuotient`: the `s`-torsion of
  `(𝔸_f/Ô)ⁿ` has `#(K/R)[s] ^ |n|` elements.
* `IsDedekindDomain.FiniteAdeleRing.natCard_torsionBySet_pi_adeleQuotient_eq_absNorm_pow`: over
  a number field, the `I`-torsion of `(𝔸_f/Ô)ⁿ` has `N(I) ^ |n|` elements.
* `IsDedekindDomain.FiniteAdeleRing.natCard_torsionBySet_adeleQuotient_eq_absNorm`,
  `IsDedekindDomain.FiniteAdeleRing.finite_torsionBySet_adeleQuotient`: over a number field, the
  `I`-torsion of `𝔸_f/Ô` has `N(I)` elements, so it is finite for `I ≠ 0`.
* `IsDedekindDomain.FiniteAdeleRing.natCard_dvd_absNorm_pow_of_forall_smul_eq_zero`: a subgroup
  of `(𝔸_f/Ô)ⁿ` killed by `x ∈ 𝓞_E` has order dividing `N(x) ^ |n|`.
* `IsDedekindDomain.FiniteAdeleRing.natCard_nsmul_eq_zero_pi_adeleQuotient`: the `m`-torsion of
  `(𝔸_f/Ô)ⁿ` has `m ^ ([E : ℚ] · |n|)` elements.
* `IsDedekindDomain.FiniteAdeleRing.exists_apply_eq_of_nsmul_eq_zero`: an injective homomorphism
  from `(𝔸_f/Ô)ⁿ` to an abelian group whose `m`-torsion has `m ^ ([E : ℚ] · |n|)` elements,
  `m ≠ 0`, takes every `m`-torsion element as a value.

## References

* the folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207 (`New.card_torsionBySet_adelicTorsion`; the bound
  `natCard_dvd_absNorm_pow_of_forall_smul_eq_zero` is the first step of
  `New.Variety.coprime_card_of_le_torsionBySet` in
  `Lib/Shimura/IntegralModel/PELDataExistence.lean`).
* `natCard_nsmul_eq_zero_pi_adeleQuotient` and `exists_apply_eq_of_nsmul_eq_zero` are adapted
  from the counting step of `New.ThetaObject.exists_apply_eq_of_torsion` in
  `src/Lib/Shimura/HeckeTower/Model.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  descended from https://github.com/lsernau/grh-lean).
-/

public section

open NumberField Submodule

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

variable (R K) in
/-- **The `s`-torsion of `(𝔸_f/Ô)ⁿ` has `#(K/R)[s] ^ |n|` elements**: for a Dedekind domain `R`
with fraction field `K`, a finite type `n` and a set `s` of scalars, the elements of
`n → AdeleQuotient R K` killed by `s` are as many as the `|n|`-th power of the number of
elements of `K ⧸ R` killed by `s`. -/
theorem natCard_torsionBySet_pi_adeleQuotient (n : Type*) [Fintype n] (s : Set R) :
    Nat.card (torsionBySet R (n → AdeleQuotient R K) s) =
      Nat.card (torsionBySet R (K ⧸ (1 : Submodule R K)) s) ^ Fintype.card n := by
  have he : Nat.card (torsionBySet R (n → K ⧸ (1 : Submodule R K)) s) =
      Nat.card (torsionBySet R (n → AdeleQuotient R K) s) :=
    Nat.card_congr <| (adelicTorsionEquiv R K n).toEquiv.subtypeEquiv fun x ↦ by
      simp only [mem_torsionBySet_iff, LinearEquiv.coe_toEquiv, ← map_smul,
        LinearEquiv.map_eq_zero_iff]
  rw [← he, torsionBySet_pi, ← Nat.card_eq_fintype_card, ← Nat.card_fun]
  exact Nat.card_congr (Equiv.Set.univPi fun _ ↦ _)

/-- **The `I`-torsion of `(𝔸_f/Ô)ⁿ` has `N(I) ^ |n|` elements**, for an ideal `I` of the ring of
integers `𝓞_E` of a number field `E` and a finite type `n`. For `I = 0` and `n` nonempty both
sides are `0`, as `Nat.card` of an infinite type is `0`. -/
theorem natCard_torsionBySet_pi_adeleQuotient_eq_absNorm_pow {E : Type*} [Field E]
    [NumberField E] (n : Type*) [Fintype n] (I : Ideal (𝓞 E)) :
    Nat.card (torsionBySet (𝓞 E) (n → AdeleQuotient (𝓞 E) E) I) =
      Ideal.absNorm I ^ Fintype.card n := by
  rw [natCard_torsionBySet_pi_adeleQuotient, Ideal.natCard_torsionBySet_quotient_one]

/-- **The `I`-torsion of `𝔸_f/Ô` has `N(I)` elements**, for an ideal `I` of the ring of integers
`𝓞_E` of a number field `E`. For `I = 0` both sides are `0`, as `Nat.card` of an infinite type is
`0`. -/
theorem natCard_torsionBySet_adeleQuotient_eq_absNorm {E : Type*} [Field E] [NumberField E]
    (I : Ideal (𝓞 E)) :
    Nat.card (torsionBySet (𝓞 E) (AdeleQuotient (𝓞 E) E) I) = Ideal.absNorm I := by
  rw [← Ideal.natCard_torsionBySet_quotient_one]
  exact Nat.card_congr <| ((quotientEquivQuotientIntegralAdeles (𝓞 E) E).toEquiv.subtypeEquiv
    fun x ↦ by simp only [mem_torsionBySet_iff, LinearEquiv.coe_toEquiv, ← map_smul,
      LinearEquiv.map_eq_zero_iff]).symm

/-- For a nonzero ideal `I` of the ring of integers `𝓞_E` of a number field `E`, the `I`-torsion
of `𝔸_f/Ô` is finite. -/
theorem finite_torsionBySet_adeleQuotient {E : Type*} [Field E] [NumberField E]
    {I : Ideal (𝓞 E)} (hI : I ≠ ⊥) : Finite (torsionBySet (𝓞 E) (AdeleQuotient (𝓞 E) E) I) :=
  Nat.finite_of_card_ne_zero <| by
    rw [natCard_torsionBySet_adeleQuotient_eq_absNorm]
    exact Ideal.absNorm_eq_zero_iff.not.mpr hI

/-- A subgroup of `(𝔸_f/Ô)ⁿ` killed by an integer `x` of a number field `E` has order dividing
`N(x) ^ |n|`, the order of the `x`-torsion. -/
theorem natCard_dvd_absNorm_pow_of_forall_smul_eq_zero {E : Type*} [Field E] [NumberField E]
    {n : Type*} [Fintype n] {T : AddSubgroup (n → AdeleQuotient (𝓞 E) E)} {x : 𝓞 E}
    (hT : ∀ s ∈ T, x • s = 0) :
    Nat.card T ∣ Ideal.absNorm (Ideal.span {x}) ^ Fintype.card n := by
  have hle : T ≤ (torsionBy (𝓞 E) (n → AdeleQuotient (𝓞 E) E) x).toAddSubgroup :=
    fun s hs ↦ (Submodule.mem_torsionBy_iff _ _).mpr (hT s hs)
  refine (AddSubgroup.card_dvd_of_le hle).trans (dvd_of_eq ?_)
  rw [← torsionBySet_span_singleton_eq, ← natCard_torsionBySet_pi_adeleQuotient_eq_absNorm_pow,
    Ideal.submodule_span_eq]
  -- a submodule and its additive subgroup have the same carrier
  rfl

/-- **The `m`-torsion of `(𝔸_f/Ô)ⁿ` has `m ^ ([E : ℚ] · |n|)` elements**, for a number field `E`,
a natural number `m` and a finite type `n`. For `m = 0` and `n` nonempty both sides are `0`. -/
theorem natCard_nsmul_eq_zero_pi_adeleQuotient {E : Type*} [Field E] [NumberField E]
    {n : Type*} [Fintype n] (m : ℕ) :
    Nat.card {l : n → AdeleQuotient (𝓞 E) E // m • l = 0} =
      m ^ (Module.finrank ℚ E * Fintype.card n) := by
  have hN : Ideal.absNorm (Ideal.span {(m : 𝓞 E)}) = m ^ Module.finrank ℚ E := by
    rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 E)),
      Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, Int.natAbs_pow,
      Int.natAbs_natCast]
  have h := natCard_torsionBySet_pi_adeleQuotient_eq_absNorm_pow (E := E) n
    (Ideal.span {(m : 𝓞 E)})
  rw [hN, ← pow_mul] at h
  rw [← h]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun l ↦ ?_)
  rw [← SetLike.mem_coe, torsionBySet_span_singleton_eq, SetLike.mem_coe, mem_torsionBy_iff,
    Nat.cast_smul_eq_nsmul]

/-- **An injection of `(𝔸_f/Ô)ⁿ` meets all torsion of the same size.** Let `f` be an injective
homomorphism from `(𝔸_f/Ô)ⁿ` to an abelian group `G` whose `m`-torsion has
`m ^ ([E : ℚ] · |n|)` elements for some `m ≠ 0`. Then every `y ∈ G` with `m • y = 0` is a value
of `f`. -/
theorem exists_apply_eq_of_nsmul_eq_zero {E : Type*} [Field E] [NumberField E] {n : Type*}
    [Fintype n] {G : Type*} [AddCommGroup G] (f : (n → AdeleQuotient (𝓞 E) E) →+ G)
    (hf : Function.Injective f) {m : ℕ} (hm : m ≠ 0)
    (hG : Nat.card {y : G // m • y = 0} = m ^ (Module.finrank ℚ E * Fintype.card n)) {y : G}
    (hy : m • y = 0) : ∃ l, f l = y := by
  -- `f` maps the `m`-torsion of `(𝔸_f/Ô)ⁿ` injectively into the `m`-torsion of `G`, which has
  -- the same finite number of elements.
  let g : {l : n → AdeleQuotient (𝓞 E) E // m • l = 0} → {y : G // m • y = 0} :=
    fun l ↦ ⟨f l, by rw [← map_nsmul, l.prop, map_zero]⟩
  have hg : Function.Injective g := fun a b hab ↦ Subtype.ext (hf (congrArg Subtype.val hab))
  have : Finite {y : G // m • y = 0} :=
    Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero _ hm)
  obtain ⟨l, hl⟩ := (hg.bijective_of_nat_card_le
    (by rw [natCard_nsmul_eq_zero_pi_adeleQuotient, hG])).2 ⟨y, hy⟩
  exact ⟨l, congrArg Subtype.val hl⟩

end IsDedekindDomain.FiniteAdeleRing
