/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import TauCeti.RingTheory.LaurentSeries.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Unramified.Finite
import TauCeti.Algebra.Algebra.Hom
import TauCeti.RingTheory.Etale.Lifting
import TauCeti.RingTheory.LaurentSeries.IntegrallyClosed
import TauCeti.RingTheory.PowerSeries.Ideal

/-!
# Étale algebras over power series subrings of Laurent series

Let `R` be a commutative ring, not necessarily reduced, and let `T` be an integral, formally étale
`S`-algebra of finite type, for instance a finite étale one. A ring homomorphism `f : T → R⸨X⸩`
that carries `S` into `R⟦X⟧` carries `T` into `R⟦X⟧`.

If `R` is a domain this only needs integrality, because the power series over a field are integrally
closed. In general an integral element of `R⸨X⸩` is a power series up to a nilpotent, and the
nilpotent correction is removed by the unique infinitesimal lifting property of étale algebras.
Étaleness cannot be weakened to finiteness here: if `R` has characteristic two and `ε ≠ 0` satisfies
`ε ^ 2 = 0`, then `1 + ε X⁻¹` is a root of `Y ^ 2 - 1`, but it is not a power series.

Similarly, if `T` is formally unramified over `S` and `g : T → R⟦X⟧` takes constant values on `S`,
then it takes constant values on `T`. For homomorphisms to `R⸨X⸩` this holds if `T` is formally
étale of finite type over `S`; integrality is not needed.

## Main results

* `RingHom.map_mem_range_ofPowerSeries_of_formallyEtale`: the first statement.
* `RingHom.eq_C_constantCoeff_of_formallyUnramified`: the second statement.
* `RingHom.map_mem_range_C_of_formallyEtale`: the third statement, on homomorphisms to `R⸨X⸩` with
  constant values on `S`.
-/

public section

open scoped LaurentSeries PowerSeries TensorProduct

namespace RingHom

variable {S T R : Type*} [CommRing S] [CommRing T] [Algebra S T] [CommRing R]

/-- A ring homomorphism with values in the range of an injective ring homomorphism factors through
it. -/
private theorem exists_comp_eq_of_forall_mem_range {A B : Type*} [Ring A] [Ring B] {i : A →+* B}
    (hi : Function.Injective i) (f : T →+* B) (hf : ∀ t, f t ∈ i.range) :
    ∃ g : T →+* A, i.comp g = f := by
  obtain ⟨g, hg⟩ := (AlgHom.range_comp_left_of_injective i.toIntAlgHom hi).ge
    (show f.toIntAlgHom ∈ _ from hf)
  exact ⟨g, RingHom.ext (AlgHom.congr_fun hg)⟩

/-- Let `T` be an integral, formally étale `S`-algebra of finite type. A ring homomorphism from `T`
to the Laurent series over any commutative ring that takes power series values on `S` takes power
series values on `T`. -/
theorem map_mem_range_ofPowerSeries_of_formallyEtale [Algebra.FormallyEtale S T]
    [Algebra.FiniteType S T] [Algebra.IsIntegral S T] (f : T →+* R⸨X⸩)
    (hf : ∀ s, f (algebraMap S T s) ∈ (HahnSeries.ofPowerSeries ℤ R).range) (t : T) :
    f t ∈ (HahnSeries.ofPowerSeries ℤ R).range := by
  refine Algebra.FormallyEtale.map_mem_of_forall_exists_isNilpotent_sub f _ hf (fun t ↦ ?_) t
  -- The value `f t` is integral over the power series, since `t` is integral over `S`.
  obtain ⟨φ, hφ⟩ := exists_comp_eq_of_forall_mem_range HahnSeries.ofPowerSeries_injective
    (f.comp (algebraMap S T)) hf
  obtain ⟨g, hg⟩ := TauCeti.LaurentSeries.isIntegral_iff_exists_isNilpotent_sub.1
    ((Algebra.IsIntegral.isIntegral (R := S) t).map_of_comp_eq φ f hφ)
  exact ⟨g, ⟨g, rfl⟩, hg⟩

/-- Let `T` be a formally unramified `S`-algebra. A ring homomorphism from `T` to power series that
takes constant values on `S` takes constant values on `T`. -/
theorem eq_C_constantCoeff_of_formallyUnramified [Algebra.FormallyUnramified S T] (g : T →+* R⟦X⟧)
    (hg : ∀ s, g (algebraMap S T s) = PowerSeries.C (PowerSeries.constantCoeff
      (g (algebraMap S T s)))) (t : T) :
    g t = PowerSeries.C (PowerSeries.constantCoeff (g t)) := by
  let _ : Algebra S R⟦X⟧ := (g.comp (algebraMap S T)).toAlgebra
  let g₁ : T →ₐ[S] R⟦X⟧ := { g with commutes' := fun _ ↦ rfl }
  let g₂ : T →ₐ[S] R⟦X⟧ :=
    { PowerSeries.C.comp (PowerSeries.constantCoeff.comp g) with commutes' := fun s ↦ (hg s).symm }
  have h : g₁ = g₂ := Algebra.FormallyUnramified.ext_of_iInf (Ideal.span {(PowerSeries.X : R⟦X⟧)})
    (by simpa only [Ideal.span_singleton_pow] using PowerSeries.iInf_span_X_pow_eq_bot)
    fun t ↦ by
      rw [Ideal.Quotient.eq, ← PowerSeries.ker_constantCoeff, RingHom.mem_ker, map_sub, sub_eq_zero]
      exact (PowerSeries.constantCoeff_C _).symm
  exact AlgHom.congr_fun h t

/-- Let `T` be a formally unramified `S`-algebra of finite type. If a ring homomorphism from `T` to
the Laurent series over a field takes constant values on `S`, it takes constant values on `T`. -/
private theorem map_mem_range_C_of_field {K : Type*} [Field K] [Algebra.FormallyUnramified S T]
    [Algebra.FiniteType S T] (f : T →+* K⸨X⸩)
    (hf : ∀ s, f (algebraMap S T s) ∈ (HahnSeries.C : K →+* K⸨X⸩).range) (t : T) :
    f t ∈ (HahnSeries.C : K →+* K⸨X⸩).range := by
  obtain ⟨c, hc⟩ := exists_comp_eq_of_forall_mem_range HahnSeries.C_injective
    (f.comp (algebraMap S T)) hf
  let _ : Algebra S K := c.toAlgebra
  let _ : Algebra S K⸨X⸩ := (f.comp (algebraMap S T)).toAlgebra
  let f' : T →ₐ[S] K⸨X⸩ := { f with commutes' := fun _ ↦ rfl }
  -- The scalar actions are written out because the coefficientwise ones would be found by default.
  have : @IsScalarTower S K K⸨X⸩ _ Algebra.toSMul Algebra.toSMul := .of_algebraMap_eq fun s ↦
    (RingHom.congr_fun hc s).symm.trans
      (RingHom.congr_fun (TauCeti.LaurentSeries.algebraMap_eq_C K) (c s)).symm
  -- The base change of `T` to `K` is a finite `K`-algebra, so `f t` is integral over `K`.
  have : Module.Finite K (K ⊗[S] T) := Algebra.FormallyUnramified.finite_of_free K _
  have ht := (Algebra.IsIntegral.isIntegral (R := K) (1 ⊗ₜ[S] t)).map
    (Algebra.TensorProduct.lift (Algebra.ofId K K⸨X⸩) f' fun _ _ ↦ .all _ _)
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul] at ht
  obtain ⟨a, ha⟩ := IsIntegrallyClosedIn.isIntegral_iff.1 ht
  exact ⟨a, (RingHom.congr_fun (TauCeti.LaurentSeries.algebraMap_eq_C K) a).symm.trans ha⟩

/-- Let `T` be a formally étale `S`-algebra of finite type. A ring homomorphism from `T` to the
Laurent series over any commutative ring that takes constant values on `S` takes constant values on
`T`. In contrast to `RingHom.map_mem_range_ofPowerSeries_of_formallyEtale`, `T` need not be integral
over `S`. -/
theorem map_mem_range_C_of_formallyEtale [Algebra.FormallyEtale S T]
    [Algebra.FiniteType S T] (f : T →+* R⸨X⸩)
    (hf : ∀ s, f (algebraMap S T s) ∈ (HahnSeries.C : R →+* R⸨X⸩).range) (t : T) :
    f t ∈ (HahnSeries.C : R →+* R⸨X⸩).range := by
  -- Over the residue fields of `R` the values are constant, so their polar parts are nilpotent.
  have hnil (t : T) : ∀ n < 0, IsNilpotent ((f t).coeff n) := fun n hn ↦
    nilpotent_iff_mem_prime.2 fun p hp ↦ by
      obtain ⟨a, ha⟩ := map_mem_range_C_of_field (S := S)
        ((HahnSeries.mapRingHom (algebraMap R p.ResidueField)).comp f) (fun s ↦ by
          obtain ⟨r, hr⟩ := hf s
          exact ⟨algebraMap R p.ResidueField r, by
            rw [comp_apply, ← hr, HahnSeries.mapRingHom_apply, HahnSeries.map_C]⟩) t
      rw [← p.algebraMap_residueField_eq_zero, ← HahnSeries.coeff_mapRingHom, ← comp_apply, ← ha,
        HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hn.ne]
  -- So the values are power series, and they are constant because `T` is unramified over `S`.
  obtain ⟨g, rfl⟩ := exists_comp_eq_of_forall_mem_range HahnSeries.ofPowerSeries_injective f <|
    Algebra.FormallyEtale.map_mem_of_forall_exists_isNilpotent_sub f _
      (fun s ↦ by
        obtain ⟨r, hr⟩ := hf s
        exact ⟨PowerSeries.C r, (HahnSeries.ofPowerSeries_C r).trans hr⟩)
      fun t ↦ by
        obtain ⟨g, hg⟩ :=
          TauCeti.LaurentSeries.exists_isNilpotent_sub_of_forall_isNilpotent_coeff (hnil t)
        exact ⟨g, ⟨g, rfl⟩, hg⟩
  have hg := g.eq_C_constantCoeff_of_formallyUnramified (S := S) fun s ↦ by
    obtain ⟨r, hr⟩ := hf s
    have : g (algebraMap S T s) = PowerSeries.C r :=
      HahnSeries.ofPowerSeries_injective (Γ := ℤ) <| (hr.symm.trans
        (HahnSeries.ofPowerSeries_C r).symm)
    rw [this, PowerSeries.constantCoeff_C]
  exact ⟨PowerSeries.constantCoeff (g t), by
    rw [comp_apply, hg t, HahnSeries.ofPowerSeries_C, PowerSeries.constantCoeff_C]⟩

end RingHom
