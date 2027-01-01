/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Ideal.GoingUp
import TauCeti.RingTheory.IntegralClosure.Character.Descent
import TauCeti.RingTheory.IntegralClosure.ExtendAlgHom

/-!
# Lifting residual characters to the integral closure in an algebraically closed field

Let `Ω` be an algebraically closed field over a commutative ring `R`, and let `O` be the integral
closure of `R` in `Ω`; for `R = ℤ` and `Ω = ℂ` it is the ring of algebraic integers. Fix an
`R`-algebra map `red : O → k` to a domain, such as the reduction of the algebraic integers modulo
a prime above `ℓ`. This file shows that every character `φ : B → k` of an integral, flat
`R`-algebra `B` lifts through `red`: some `R`-algebra map `ψ : B → O` has `red ∘ ψ = φ`.

For a Hecke algebra `B`, finite and torsion-free over `ℤ`, this turns a system of Hecke
eigenvalues modulo `ℓ` into a system of algebraic-integer eigenvalues reducing to it, with the
reduction `red` of the algebraic integers fixed in advance. This is the characteristic-zero half
of the Deligne–Serre lifting lemma; which lifted characters occur on a given module is a separate
question.

The proof is the Deligne–Serre argument for the ring `D = O ⊗[R] B`, which is integral and flat
over `O`, hence has going down over `O`. The kernel `𝔐` of the character `red ⊗ φ` of `D` is
prime. Going down along `O → D` gives a prime `𝔑 ⊆ 𝔐` of `D` meeting `O` in zero. The domain
`D ⧸ 𝔑` is integral over `O` and contains it, so the inclusion of `O` in `Ω` extends to a map
`D ⧸ 𝔑 → Ω`, which is injective by incomparability. This gives an `O`-algebra map `θ : D → Ω`
with `ker θ ⊆ 𝔐` (`Ideal.exists_algHom_ker_le`). The values of `θ` are integral over `O`, which
is integrally closed in `Ω`, so they lie in `O`. For `d ∈ D` the difference `d - θ d` lies in
`ker θ ⊆ 𝔐`, so `red (θ d)` is the value of `red ⊗ φ` at `d`; at `d = 1 ⊗ b` this is `φ b`.

Flatness cannot be dropped. Take `R = ℤ`, `Ω = ℂ`, `B = ℤ × 𝔽_p`, `k` an algebraic closure of
`𝔽_p`, `red` a reduction of the algebraic integers modulo a prime above `p`, and `φ` the
projection to `𝔽_p` followed by the inclusion into `k`. Every ring map `ψ : B → O` kills `(0, 1)`,
since `p • (0, 1) = 0` and `O` has characteristic zero, while `φ (0, 1) = 1`.

## Main results

* `Ideal.exists_algHom_ker_le`: every prime of an integral algebra with going down over a subring
  of an algebraically closed field contains the kernel of an algebra map to that field.
* `AlgHom.exists_integralClosure_lift`: a character of an integral, flat `R`-algebra with values
  in a domain lifts through any `R`-algebra map from the integral closure of `R` in an
  algebraically closed field.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), 507–530, Lemme 6.11 and its proof.
-/

public section

open TensorProduct

namespace Ideal

/-- **Every prime of an integral algebra with going down contains the kernel of a map to an
algebraically closed field.**
Let `D` be an integral algebra with going down, for instance an integral flat one, over a subring
`A` of an algebraically closed field `Ω`. Every prime `𝔐` of `D` contains the kernel of some
`A`-algebra map `D → Ω`. -/
theorem exists_algHom_ker_le {A D Ω : Type*} [CommRing A] [CommRing D] [Algebra A D] [Field Ω]
    [IsAlgClosed Ω] [Algebra A Ω] [FaithfulSMul A Ω] [Algebra.IsIntegral A D]
    [Algebra.HasGoingDown A D]
    (𝔐 : Ideal D) [𝔐.IsPrime] : ∃ θ : D →ₐ[A] Ω, RingHom.ker (θ : D →+* Ω) ≤ 𝔐 := by
  have := (FaithfulSMul.algebraMap_injective A Ω).isDomain
  -- Going down along `A → D` gives a prime `𝔑 ⊆ 𝔐` over the zero ideal of `A`.
  obtain ⟨𝔑, h𝔑𝔐, h𝔑, h𝔑0⟩ :=
    exists_ideal_le_liesOver_of_le (p := (⊥ : Ideal A)) (q := 𝔐.under A) 𝔐 bot_le
  have hinj : Function.Injective (algebraMap A (D ⧸ 𝔑)) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [IsScalarTower.algebraMap_apply A D (D ⧸ 𝔑), Quotient.algebraMap_eq,
      Quotient.eq_zero_iff_mem, ← mem_comap, ← under_def, ← h𝔑0.over, mem_bot] at hx
    exact hx
  -- The map `A → Ω` extends to the domain `D ⧸ 𝔑`, injectively by incomparability.
  obtain ⟨χ, -⟩ := AlgHom.exists_algHom_comp_eq_of_isIntegral (Algebra.ofId A (D ⧸ 𝔑))
    (Algebra.ofId A Ω) (algebraMap_isIntegral_iff.2 inferInstance)
    (by rw [Algebra.toRingHom_ofId, (RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le)
  have hχ : Function.Injective χ := by
    rw [← AlgHom.coe_toRingHom, RingHom.injective_iff_ker_eq_bot]
    refine eq_bot_of_under_eq_bot (R := A) ?_
    rw [under_def, RingHom.comap_ker, AlgHom.comp_algebraMap]
    exact (RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective A Ω)
  refine ⟨χ.comp (Quotient.mkₐ A 𝔑), fun d hd ↦ h𝔑𝔐 ?_⟩
  rw [RingHom.mem_ker, AlgHom.coe_toRingHom, AlgHom.comp_apply, ← map_zero χ] at hd
  exact Quotient.eq_zero_iff_mem.1 (hχ hd)

end Ideal

namespace AlgHom

variable {R Ω B k : Type*} [CommRing R] [Field Ω] [IsAlgClosed Ω] [Algebra R Ω]
  [CommRing B] [Algebra R B] [CommRing k] [IsDomain k] [Algebra R k]

/-- **Lifting residual characters to the integral closure.** Let `O` be the integral closure of
`R` in an algebraically closed field `Ω`, and `red : O → k` an `R`-algebra map to a domain. Every
character `φ : B → k` of an integral, flat `R`-algebra `B` lifts through `red`: there is an
`R`-algebra map `ψ : B → O` with `red ∘ ψ = φ`. -/
theorem exists_integralClosure_lift [Algebra.IsIntegral R B] [Module.Flat R B]
    (red : integralClosure R Ω →ₐ[R] k) (φ : B →ₐ[R] k) :
    ∃ ψ : B →ₐ[R] integralClosure R Ω, red.comp ψ = φ := by
  -- The character `red ⊗ φ` of `D = O ⊗[R] B`, whose kernel is prime, contains the kernel of an
  -- `O`-algebra map `θ : D → Ω`.
  let Φ : integralClosure R Ω ⊗[R] B →ₐ[R] k :=
    Algebra.TensorProduct.lift red φ fun _ _ ↦ Commute.all _ _
  have : (RingHom.ker (Φ : integralClosure R Ω ⊗[R] B →+* k)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨θ, hθ⟩ := Ideal.exists_algHom_ker_le (A := integralClosure R Ω) (Ω := Ω)
    (RingHom.ker (Φ : integralClosure R Ω ⊗[R] B →+* k))
  -- The values of `θ` are integral over `O`, which is integrally closed in `Ω`: they lie in `O`.
  let ψ : B →ₐ[R] integralClosure R Ω :=
    (θ.codRestrictOfIsIntegrallyClosedIn.restrictScalars R).comp Algebra.TensorProduct.includeRight
  have hψ (b : B) : (ψ b : Ω) = θ (1 ⊗ₜ[R] b) :=
    algebraMap_codRestrictOfIsIntegrallyClosedIn θ _
  refine ⟨ψ, AlgHom.ext fun b ↦ ?_⟩
  -- `1 ⊗ b - ψ b ⊗ 1` is killed by `θ`, hence by `red ⊗ φ`.
  have hmem : (1 : integralClosure R Ω) ⊗ₜ[R] b - ψ b ⊗ₜ[R] (1 : B) ∈
      RingHom.ker (Φ : integralClosure R Ω ⊗[R] B →+* k) := by
    have h := θ.commutes (ψ b)
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      Subalgebra.algebraMap_apply] at h
    refine hθ ?_
    rw [RingHom.mem_ker, AlgHom.coe_toRingHom, map_sub, h, hψ, sub_self]
  rw [RingHom.mem_ker, AlgHom.coe_toRingHom, map_sub, sub_eq_zero] at hmem
  simpa [Φ] using hmem.symm

end AlgHom
