/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Frobenius.PMonomial
public import TauCeti.RingTheory.Kaehler.Coordinates
public import TauCeti.RingTheory.RingHom.Free
public import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Algebra.CharP.Algebra
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.RingTheory.Derivation.Localization
import TauCeti.RingTheory.RegularLocalRing.Kunz

/-!
# Free Frobenius from a quotient of the differentials

Let `R` be a normal local algebra over a perfect ring `k` in prime characteristic `p`, with
fraction field `K`. A surjection `Ω[R⁄k] → Rᵈ`, where `d = dim_K Ω[K⁄k]`, makes Frobenius free.
If `R` is Noetherian, it is therefore regular by Kunz's theorem.

Coordinates dual to derivations exist for any such surjection. Extend the derivations to `K`:
the coordinate differentials remain linearly independent, hence form a basis by the generic
rank hypothesis. The `p`-monomial expansion theorem for normal domains then expresses every
element of `R` uniquely as a sum of `p`-th powers times coordinate monomials. Thus these
monomials are a basis through Frobenius. The argument does not require the coordinates to lie
in the maximal ideal or the residue field to be separable over `k`.

For the local rings of a normal variety over a perfect field, the generic rank is its pure
dimension. This supplies the local algebra in the differential smoothness criterion of Duarte
and Núñez-Betancourt.

## References

* D. Duarte, L. Núñez-Betancourt, *Nash blowups in prime characteristic*, Rev. Mat. Iberoam.
  38 (2022), proof of Theorem 3.10.
* A. Nobile, *Notes on Nash modification*, arXiv:2404.09102, Section 5.
-/

public section

open KaehlerDifferential

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {k R K ι : Type*} [CommRing k] [CommRing R]
  [IsLocalRing R] [Algebra k R] [CharP R p] [IsIntegrallyClosed R]
  [Field K] [Algebra R K] [IsFractionRing R K] [Algebra k K] [IsScalarTower k R K]
  [PerfectRing k p] [FiniteDimensional K Ω[K⁄k]] [Fintype ι]

/-- **A quotient of the differentials of generic rank makes Frobenius free.** Let `R` be a
normal local algebra over a perfect ring `k` in prime characteristic `p`, with fraction field
`K` and finite-dimensional `Ω[K⁄k]`. If `Ω[R⁄k]` surjects onto a finite free module of rank
`dim_K Ω[K⁄k]`, then `R` is free as a module over itself through Frobenius. -/
theorem free_frobenius_of_kaehler_surjection (q : Ω[R⁄k] →ₗ[R] ι → R)
    (hq : Function.Surjective q) (hdim : Fintype.card ι = Module.finrank K Ω[K⁄k]) :
    (frobenius R p).Free := by
  classical
  have : CharP K p := IsFractionRing.charP_of_isFractionRing R p
  obtain ⟨x, δ, hδ, -, -⟩ := exists_coordinates_of_kaehler_surjection q hq
  let δK (i : ι) : Derivation k K K :=
    ((Algebra.linearMap R K).compDer (δ i)).extendOfIsLocalization (nonZeroDivisors R)
  have hdual (i j : ι) : δK i (algebraMap R K (x j)) = if i = j then 1 else 0 := by
    simp [δK, hδ]
  have hlin : LinearIndependent K (fun j ↦ D k K (algebraMap R K (x j))) := by
    apply LinearIndependent.of_pairwise_dual_eq_zero_one _
      (fun i ↦ (δK i).liftKaehlerDifferential)
    · intro i j hij
      simp [hdual, hij]
    · intro i
      simp [hdual]
  have hspan := hlin.span_eq_top_of_card_eq_finrank' hdim
  have hbij := sum_pow_mul_pMonomial_bijective_of_span_D (p := p) hδ hspan
  apply RingHom.Free.of_bijective_sum_mul (pMonomial p x)
  simpa only [frobenius_def, mul_comm] using hbij

include p in
/-- **A quotient of the differentials of generic rank forces regularity.** A Noetherian normal
local algebra over a perfect ring in prime characteristic is regular if its differentials admit
a free quotient of rank equal to the dimension of the differentials of its fraction field. -/
theorem isRegularLocalRing_of_kaehler_surjection [IsNoetherianRing R]
    (q : Ω[R⁄k] →ₗ[R] ι → R) (hq : Function.Surjective q)
    (hdim : Fintype.card ι = Module.finrank K Ω[K⁄k]) : IsRegularLocalRing R :=
  IsRegularLocalRing.of_flat_frobenius p
    (free_frobenius_of_kaehler_surjection (p := p) q hq hdim).flat

end TauCeti
