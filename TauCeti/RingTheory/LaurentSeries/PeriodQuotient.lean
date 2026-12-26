/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.IntegralClosure.PeriodQuotient
public import TauCeti.RingTheory.LaurentSeries.IntegrallyClosed
import TauCeti.RingTheory.RootsOfUnity.IntegrallyClosed

/-!
# Torsion in the multiplicative period quotient of a Laurent series ring

For a domain `R`, if the order of the period is coprime to `n`, every class killed by `n` in
`R⸨X⸩ˣ / q^ℤ` has a unique representative among the constant `n`-th roots of unity. This applies
to every positive index for a uniformizer. Constant units inject whenever the period has nonzero
order, and more generally whenever the period is trivial or nonconstant.

For the period `X ^ M`, a monomial `a X ^ n` is trivial in the quotient exactly when `a = 1` and
`M ∣ n`, and injective maps of coefficients preserve the orders of classes.
-/

public section

open scoped LaurentSeries
namespace Units

variable {R : Type*}

/-- Map a constant unit to its class modulo the powers of the period. -/
noncomputable def periodQuotientConstants [CommSemiring R] (q : R⸨X⸩ˣ) :
    Rˣ →* R⸨X⸩ˣ ⧸ Subgroup.zpowers q :=
  (QuotientGroup.mk' _).comp (Units.map (algebraMap R R⸨X⸩ : R →* R⸨X⸩))

/-- A constant unit maps to the quotient class of its image in the Laurent series ring. -/
@[simp] theorem periodQuotientConstants_apply [CommSemiring R] (q : R⸨X⸩ˣ) (c : Rˣ) :
    q.periodQuotientConstants c =
      QuotientGroup.mk (Units.map (algebraMap R R⸨X⸩ : R →* R⸨X⸩) c) := by
  rw [periodQuotientConstants, MonoidHom.comp_apply, QuotientGroup.mk'_apply]

variable [CommRing R]

section Injectivity

variable [IsIntegrallyClosedIn R R⸨X⸩]

/-- When `R` is integrally closed in `R⸨X⸩`, constants inject into the period quotient
exactly when the period is trivial or nonconstant. -/
theorem periodQuotientConstants_injective_iff (q : R⸨X⸩ˣ) :
    Function.Injective q.periodQuotientConstants ↔
      q = 1 ∨ q ∉ (Units.map (algebraMap R R⸨X⸩ : R →* R⸨X⸩)).range :=
  q.mk_comp_map_injective_iff

/-- A period of nonzero order preserves all constant units in the quotient. -/
theorem periodQuotientConstants_injective (q : R⸨X⸩ˣ) (hq : (q : R⸨X⸩).order ≠ 0) :
    Function.Injective q.periodQuotientConstants := by
  refine q.periodQuotientConstants_injective_iff.mpr (Or.inr ?_)
  rintro ⟨c, rfl⟩
  apply hq
  simp only [Units.coe_map, MonoidHom.coe_ofClass]
  simp only [TauCeti.LaurentSeries.algebraMap_eq_C_comp, RingHom.comp_apply,
    Algebra.algebraMap_self_apply, HahnSeries.order_C]

end Injectivity

variable [IsDomain R]

private theorem exists_const_mul_zpow_of_mk_pow_eq_one (q u : R⸨X⸩ˣ) (n : ℕ) [NeZero n]
    (hq : IsCoprime (n : ℤ) (q : R⸨X⸩).order)
    (hx : (QuotientGroup.mk u : R⸨X⸩ˣ ⧸ Subgroup.zpowers q) ^ n = 1) :
    ∃ (ζ : rootsOfUnity n R) (b : ℤ),
      Units.map (algebraMap R R⸨X⸩ : R →* R⸨X⸩) (ζ : Rˣ) * q ^ b = u := by
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_zpowers_iff] at hx
  obtain ⟨a, ha⟩ := hx
  -- Taking the order of the relation in the unit group also handles negative exponents.
  have ho := congrArg (fun t ↦ (TauCeti.LaurentSeries.unitOrderHom R t).toAdd) ha
  simp only [map_zpow, map_pow, toAdd_zpow, toAdd_pow, zsmul_eq_mul, nsmul_eq_mul,
    Int.cast_id] at ho
  simp only [TauCeti.LaurentSeries.unitOrderHom_apply, toAdd_ofAdd] at ho
  obtain ⟨b, rfl⟩ := hq.dvd_of_dvd_mul_right ⟨_, ho⟩
  have hb : (q ^ b) ^ n = u ^ n := by simpa only [zpow_mul', zpow_natCast] using ha
  have hroot : (u / q ^ b) ^ n = 1 := by rw [div_pow, hb, div_self']
  obtain ⟨ζ, hζ⟩ := TauCeti.exists_rootsOfUnity_algebraMap_eq (R := R)
    (w := ((u / q ^ b : R⸨X⸩ˣ) : R⸨X⸩)) (by simpa using congrArg Units.val hroot)
  have hu : Units.map (algebraMap R R⸨X⸩ : R →* R⸨X⸩) (ζ : Rˣ) = u / q ^ b := Units.ext hζ
  exact ⟨ζ, b, hu ▸ div_mul_cancel u (q ^ b)⟩

/-- If the order of the period is coprime to `n`, a quotient class is killed by `n` exactly when
it has a unique representative among the constant `n`-th roots of unity. -/
theorem pow_eq_one_iff_existsUnique_rootsOfUnity_periodQuotientConstants_eq
    (q : R⸨X⸩ˣ) (n : ℕ) [NeZero n] (hq : IsCoprime (n : ℤ) (q : R⸨X⸩).order)
    (x : R⸨X⸩ˣ ⧸ Subgroup.zpowers q) : x ^ n = 1 ↔
      ∃! ζ : rootsOfUnity n R, q.periodQuotientConstants (ζ : Rˣ) = x := by
  constructor
  · obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
    intro hx
    obtain ⟨ζ, b, hu⟩ := exists_const_mul_zpow_of_mk_pow_eq_one q u n hq hx
    have hc : q.periodQuotientConstants (ζ : Rˣ) = QuotientGroup.mk u := by
      rw [periodQuotientConstants_apply, ← hu, QuotientGroup.mk_mul_of_mem _
        (Subgroup.zpow_mem _ (Subgroup.mem_zpowers q) b)]
    refine ⟨ζ, hc, fun η hη ↦ ?_⟩
    by_cases h : (q : R⸨X⸩).order = 0
    · have hone : n = 1 := by
        simpa [h, isCoprime_zero_right, Int.isUnit_iff_natAbs_eq] using hq
      subst n
      exact Subsingleton.elim (α := rootsOfUnity 1 R) _ _
    · exact Subtype.ext (q.periodQuotientConstants_injective h (hη.trans hc.symm))
  · rintro ⟨ζ, rfl, -⟩
    rw [← map_pow, (mem_rootsOfUnity _ _).mp ζ.property, map_one]

end Units

namespace TauCeti.LaurentSeries

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- A monomial `a X ^ n` is a power of `X ^ M` exactly when `a = 1` and `M ∣ n`. -/
theorem map_algebraMap_mul_unitX_zpow_mem_zpowers_iff [Nontrivial R] {M : ℕ} {a : Rˣ} {n : ℤ} :
    Units.map (algebraMap R R⸨X⸩ : R →* R⸨X⸩) a * unitX ^ n ∈
      Subgroup.zpowers (unitX ^ M : R⸨X⸩ˣ) ↔ a = 1 ∧ (M : ℤ) ∣ n := by
  rw [Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, hk⟩
    replace hk : HahnSeries.single (M * k : ℤ) (1 : R) = HahnSeries.single n (a : R) := by
      simpa [← zpow_natCast, ← zpow_mul, algebraMap_eq_C, -Units.val_zpow_eq_zpow_val]
        using congrArg Units.val hk
    have hn : (M : ℤ) * k = n := by
      by_contra hne
      have := congrArg (fun f ↦ HahnSeries.coeff f (M * k)) hk
      simp [HahnSeries.coeff_single_of_ne hne] at this
    subst hn
    exact ⟨Units.ext (HahnSeries.single_injective _ hk).symm, dvd_mul_right _ _⟩
  · rintro ⟨rfl, k, rfl⟩
    exact ⟨k, by rw [map_one, one_mul, ← zpow_natCast, ← zpow_mul]⟩

/-- An injective map of coefficients preserves orders modulo the powers of `X ^ M`. -/
theorem orderOf_mk_map_mapRingHom {σ : R →+* S} (hσ : Function.Injective σ) (M : ℕ)
    (u : R⸨X⸩ˣ) :
    orderOf (QuotientGroup.mk
      (Units.map ((HahnSeries.mapRingHom σ : R⸨X⸩ →+* S⸨X⸩) : R⸨X⸩ →* S⸨X⸩) u) :
        S⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ M : S⸨X⸩ˣ)) =
      orderOf (u : R⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ M : R⸨X⸩ˣ)) := by
  have hX : Units.map ((HahnSeries.mapRingHom σ : R⸨X⸩ →+* S⸨X⸩) : R⸨X⸩ →* S⸨X⸩)
      (unitX ^ M) = unitX ^ M := by rw [map_pow, map_mapRingHom_unitX]
  refine orderOf_eq_orderOf_iff.mpr fun n ↦ ?_
  rw [← QuotientGroup.mk_pow, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff,
    QuotientGroup.eq_one_iff, ← hX, ← map_pow, ← MonoidHom.map_zpowers]
  exact Subgroup.mem_map_iff_mem (Units.map_injective (HahnSeries.mapRingHom_injective hσ))

end TauCeti.LaurentSeries
