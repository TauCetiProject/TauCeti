/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.LaurentSeries.IntegrallyClosed.Domain
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.IntegralClosure.PeriodQuotient
import TauCeti.RingTheory.RootsOfUnity.IntegrallyClosed

/-!
# Torsion in the multiplicative period quotient of a Laurent series ring

For a domain `R`, if the order of the period is coprime to `n`, every class killed by `n` in
`R⸨X⸩ˣ / q^ℤ` has a unique representative among the constant `n`-th roots of unity. This applies
to every positive index for a uniformizer. Constant units inject whenever the period has nonzero
order, and more generally whenever the period is trivial or nonconstant.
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
    q.periodQuotientConstants c = QuotientGroup.mk (Units.map (algebraMap R R⸨X⸩ : R →* R⸨X⸩) c) :=
  (rfl)

variable [CommRing R] [IsDomain R]

/-- Constants inject into the period quotient exactly when the period is trivial or nonconstant. -/
theorem periodQuotientConstants_injective_iff (q : R⸨X⸩ˣ) :
    Function.Injective q.periodQuotientConstants ↔
      q = 1 ∨ q ∉ (Units.map (algebraMap R R⸨X⸩ : R →* R⸨X⸩)).range :=
  IsIntegrallyClosedIn.injective_mk_comp_units_map_iff q

/-- A period of nonzero order preserves all constant units in the quotient. -/
theorem periodQuotientConstants_injective (q : R⸨X⸩ˣ) (hq : (q : R⸨X⸩).order ≠ 0) :
    Function.Injective q.periodQuotientConstants := by
  refine q.periodQuotientConstants_injective_iff.mpr (Or.inr ?_)
  rintro ⟨c, rfl⟩
  apply hq
  simp only [Units.coe_map, MonoidHom.coe_ofClass]
  rw [TauCeti.LaurentSeries.algebraMap_eq_C_comp, RingHom.comp_apply, HahnSeries.order_C]

private theorem exists_const_mul_zpow_of_mk_pow_eq_one (q u : R⸨X⸩ˣ) (n : ℕ+)
    (hq : IsCoprime (n : ℤ) (q : R⸨X⸩).order)
    (hx : (QuotientGroup.mk u : R⸨X⸩ˣ ⧸ Subgroup.zpowers q) ^ (n : ℕ) = 1) :
    ∃ (ζ : rootsOfUnity n R) (b : ℤ),
      Units.map (algebraMap R R⸨X⸩ : R →* R⸨X⸩) (ζ : Rˣ) * q ^ b = u := by
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_zpowers_iff] at hx
  obtain ⟨a, ha⟩ := hx
  let ord : R⸨X⸩ˣ →* Multiplicative ℤ :=
    { toFun := fun t ↦ Multiplicative.ofAdd (t : R⸨X⸩).order
      map_one' := congrArg Multiplicative.ofAdd HahnSeries.order_one
      map_mul' := fun t v ↦
        congrArg Multiplicative.ofAdd (HahnSeries.order_mul t.ne_zero v.ne_zero) }
  -- Taking the order of the relation in the unit group also handles negative exponents.
  have ho := congrArg (fun t ↦ (ord t).toAdd) ha
  simp only [map_zpow, map_pow, toAdd_zpow, toAdd_pow, zsmul_eq_mul, nsmul_eq_mul,
    Int.cast_id] at ho
  obtain ⟨b, rfl⟩ := hq.dvd_of_dvd_mul_right ⟨_, ho⟩
  have hb : (q ^ b) ^ (n : ℕ) = u ^ (n : ℕ) := by simpa only [zpow_mul', zpow_natCast] using ha
  let η : rootsOfUnity n R⸨X⸩ :=
    ⟨u / q ^ b, (mem_rootsOfUnity _ _).mpr (by rw [div_pow, hb, div_self'])⟩
  let ζ := (TauCeti.rootsOfUnityMulEquiv R R⸨X⸩ n).symm η
  have hζ : Units.map (algebraMap R R⸨X⸩ : R →* R⸨X⸩) (ζ : Rˣ) = u / q ^ b :=
    Units.ext (TauCeti.algebraMap_rootsOfUnityMulEquiv_symm_apply R R⸨X⸩ n η)
  exact ⟨ζ, b, hζ ▸ div_mul_cancel u (q ^ b)⟩

/-- If the order of the period is coprime to `n`, a quotient class is killed by `n` exactly when
it has a unique representative among the constant `n`-th roots of unity. -/
theorem pow_eq_one_iff_existsUnique_rootsOfUnity_periodQuotientConstants_eq
    (q : R⸨X⸩ˣ) (n : ℕ+) (hq : IsCoprime (n : ℤ) (q : R⸨X⸩).order)
    (x : R⸨X⸩ˣ ⧸ Subgroup.zpowers q) : x ^ (n : ℕ) = 1 ↔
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
    · have hone : (n : ℕ) = 1 := by
        simpa [h, isCoprime_zero_right, Int.isUnit_iff_natAbs_eq] using hq
      obtain rfl : n = 1 := PNat.eq hone
      exact Subsingleton.elim (α := rootsOfUnity 1 R) _ _
    · exact Subtype.ext (q.periodQuotientConstants_injective h (hη.trans hc.symm))
  · rintro ⟨ζ, rfl, -⟩
    rw [← map_pow, (mem_rootsOfUnity _ _).mp ζ.property, map_one]

end Units
