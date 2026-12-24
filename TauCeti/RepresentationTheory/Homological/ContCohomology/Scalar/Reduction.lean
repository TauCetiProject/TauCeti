/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExactCochains.OpenQuotient
public import TauCeti.RepresentationTheory.Homological.ContCohomology.TopHomologySequence
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RepresentationTheory.Homological.ContCohomology.LowDegree
import Mathlib.RingTheory.Flat.Localization
import Mathlib.Topology.Algebra.Module.Compact
import TauCeti.Algebra.Module.Torsion.EulerQuotient
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RepresentationTheory.BaseChange.Noetherian
import TauCeti.RepresentationTheory.Homological.ContCohomology.Averaging
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Orders of the cohomology of a representation modulo a scalar

Let `G` be a locally compact topological group, let `X` be a topological representation of `G` over
a commutative ring `R`, and let `r : R`. If
`0 → X → X → Y → 0`, with first map multiplication by `r`, is topologically short exact, then the
long exact sequence gives exact sequences
`0 → Hⁿ(G, X)/r → Hⁿ(G, Y) → Hⁿ⁺¹(G, X)[r] → 0`. This file counts along them.
`TopRep.topShortExact_smul_quotientπ` gives such a sequence with `Y = X/rX` for compact Hausdorff
`X` with `X/rX` finite, multiplication by `r` injective on `X` and `G` acting jointly continuously
on `X`.

If `#G` divides `r` in `R`, then `r` kills `Hⁿ⁺¹(G, X)`, so the last term is all of `Hⁿ⁺¹(G, X)`.
In degree `0`, for a finite free `ℤ_p`-module `T` and `r = pⁿ`, this gives
`#(T/pⁿT)^G = p ^ (n rank T^G) * #H¹(G, T)`. For `G` of order two it holds for every `n ≥ 1` and
every prime `p`, and the exponent is `n dim V^G` for `V = ℚ_p ⊗ T`. For the decomposition group
`G_v` of a real place `v` this count is the numerator of the factor
`#H⁰(G_v, T/pⁿT) / p ^ (n rank T)` of `v` in the Euler characteristic of `T/pⁿT` over a number
field.

The divisibility cannot be omitted. For `G` cyclic of order `p ^ 2` and `T = ℤ_p[G]/(N)`, with `N`
the norm element, `T^G = 0` and `H¹(G, T) = ℤ/p²`, while `(T/pT)^G` has order `p`.

## Main results

* `CategoryTheory.ShortComplex.TopShortExact.natCard_continuousCohomology_eq_mul`:
  `#Hⁿ(G, Y) = #(Hⁿ(G, X)/r) * #Hⁿ⁺¹(G, X)[r]`.
* `CategoryTheory.ShortComplex.TopShortExact.natCard_continuousCohomology_eq_mul_of_natCard_dvd`:
  the last factor is `#Hⁿ⁺¹(G, X)` when `#G` divides `r`.
* `TopRep.natCard_invariants_quotient_pow_of_natCard_dvd` and
  `TopRep.natCard_invariants_quotient_pow_of_natCard_eq_two`: the count for lattices over `ℤ_p`.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., Chapter I, Theorem 5.1, for the
  contribution of the archimedean places to the global Euler characteristic.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter II, §7, for
  continuous cohomology of lattices.
-/

public section

open CategoryTheory Submodule
open scoped Pointwise

universe u v

namespace CategoryTheory.ShortComplex.TopShortExact

open TauCeti.ContinuousCohomology TopRep

variable {R : Type u} [CommRing R] [TopologicalSpace R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  {X Y : TopRep.{v} R G} {r : R} {g : X ⟶ Y} {w : (r • 𝟙 X) ≫ g = 0}
  (hS : (ShortComplex.mk (r • 𝟙 X) g w).TopShortExact)
include hS

/-- **The count along multiplication by `r`.** Let `G` be a locally compact topological group. For a
topologically short exact sequence `0 → X → X → Y → 0` with first map multiplication by `r`,
`#Hⁿ(G, Y) = #(Hⁿ(G, X)/r) * #Hⁿ⁺¹(G, X)[r]`. If `Hⁿ(G, Y)` is infinite, both sides are `0`. -/
theorem natCard_continuousCohomology_eq_mul (n : ℕ) :
    Nat.card (continuousCohomology n Y) =
      Nat.card (QuotSMulTop r (continuousCohomology n X)) *
        Nat.card (torsionBy R (continuousCohomology (n + 1) X) r) := by
  -- multiplication by `r` on `X` induces multiplication by `r` on cohomology
  have hmap (m : ℕ) (y : continuousCohomology m X) :
      ((continuousCohomologyFunctor R G m).map (r • 𝟙 X)).hom y = r • y := by
    rw [coeffMap_smul_id, TopModuleCat.hom_smul, _root_.smul_apply]
    exact congrArg (r • ·) (ConcreteCategory.id_apply y)
  refine TauCeti.natCard_eq_natCard_quotSMulTop_mul_natCard_torsionBy r
    (hS.longExact_exact₃ n) ?_ ?_
  · ext x
    refine LinearMap.mem_ker.trans ((hS.longExact_exact₂ n x).trans
      (Iff.trans ?_ (mem_smul_pointwise_iff_exists x r ⊤).symm))
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, mem_top, (hmap n y).symm.trans hy⟩,
      fun ⟨y, _, hy⟩ ↦ ⟨y, (hmap n y).trans hy⟩⟩
  · ext x
    refine LinearMap.mem_range.trans ((hS.longExact_exact₁ n x).symm.trans
      (Iff.trans ?_ (mem_torsionBy_iff r x).symm))
    exact ⟨(hmap (n + 1) x).symm.trans, (hmap (n + 1) x).trans⟩

/-- Let `G` be a locally compact topological group. For a topologically short exact sequence
`0 → X → X → Y → 0` with first map multiplication by a multiple `r` of the order of `G`,
`#Hⁿ(G, Y) = #(Hⁿ(G, X)/r) * #Hⁿ⁺¹(G, X)`. -/
theorem natCard_continuousCohomology_eq_mul_of_natCard_dvd (hr : (Nat.card G : R) ∣ r) (n : ℕ) :
    Nat.card (continuousCohomology n Y) =
      Nat.card (QuotSMulTop r (continuousCohomology n X)) *
        Nat.card (continuousCohomology (n + 1) X) := by
  have htop : torsionBy R (continuousCohomology (n + 1) X) r = ⊤ := by
    refine eq_top_iff.2 fun x _ ↦
      torsionBy_le_torsionBy_of_dvd _ _ hr ((mem_torsionBy_iff _ x).2 ?_)
    rw [Nat.cast_smul_eq_nsmul, X.natCard_nsmul_continuousCohomology_eq_zero n x]
  rw [hS.natCard_continuousCohomology_eq_mul n, htop, Nat.card_congr topEquiv.toEquiv]

/-- **The invariants of a lattice modulo `r`.** Let `G` be a locally compact topological
group, and let `X^G` be a finite free `R`-module. For a topologically short exact sequence
`0 → X → X → Y → 0` with first map multiplication by a multiple `r` of the order of `G`,
`#Y^G = #(R ⧸ (r)) ^ rank X^G * #H¹(G, X)`. -/
theorem natCard_invariants_eq_pow_mul_of_natCard_dvd
    [Module.Free R X.ρ.invariants] [Module.Finite R X.ρ.invariants] (hr : (Nat.card G : R) ∣ r) :
    Nat.card Y.ρ.invariants =
      Nat.card (R ⧸ Ideal.span {r}) ^ Module.finrank R X.ρ.invariants *
        Nat.card (continuousCohomology 1 X) := by
  let eX : continuousCohomology 0 X ≃ₗ[R] X.ρ.invariants :=
    (ContinuousCohomology.zeroIso X).toContinuousLinearEquiv.toLinearEquiv
  let eY : continuousCohomology 0 Y ≃ Y.ρ.invariants :=
    (ContinuousCohomology.zeroIso Y).toContinuousLinearEquiv.toEquiv
  rw [← Nat.card_congr eY, hS.natCard_continuousCohomology_eq_mul_of_natCard_dvd hr 0,
    Nat.card_congr (QuotSMulTop.congr r eX).toEquiv, QuotSMulTop.natCard_eq_pow_finrank]

end CategoryTheory.ShortComplex.TopShortExact

namespace TopRep

section Padic

variable {p : ℕ} [Fact p.Prime] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (T : TopRep.{v} ℤ_[p] G) [Module.Free ℤ_[p] T] [Module.Finite ℤ_[p] T] [T2Space T]
  (hρ : Continuous fun q : G × T ↦ T.ρ q.1 q.2) {n : ℕ}
include hρ

/-- **The invariants of a `ℤ_p`-lattice modulo `pⁿ`.** Let the finite group `G` act continuously on
a finite free Hausdorff topological `ℤ_p`-module `T`, and let `pⁿ` be divisible in `ℤ_p` by the
order of `G`. Then
`#(T/pⁿT)^G = p ^ (n * rank T^G) * #H¹(G, T)`. -/
theorem natCard_invariants_quotient_pow_of_natCard_dvd
    (hG : (Nat.card G : ℤ_[p]) ∣ (p : ℤ_[p]) ^ n) :
    Nat.card (quotient T ((p : ℤ_[p]) ^ n • ⊤) (T.smul_top_stable _)).ρ.invariants =
      p ^ (n * Module.finrank ℤ_[p] T.ρ.invariants) * Nat.card (continuousCohomology 1 T) := by
  have hpn : (p : ℤ_[p]) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.2 (NeZero.ne p))
  have : Finite G := TauCeti.finite_of_natCast_card_ne_zero (ne_zero_of_dvd_ne_zero hpn hG)
  have hcard : Nat.card (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ n}) = p ^ n := by
    rw [Nat.card_congr (PadicInt.quotientSpanPowEquivZMod n).toEquiv, Nat.card_zmod]
  have : CompactSpace T := Module.Finite.compactSpace ℤ_[p] T
  have : Finite (QuotSMulTop ((p : ℤ_[p]) ^ n) T) :=
    TauCeti.finite_of_natCard_eq_pow (pow_ne_zero n (NeZero.ne p))
      (by rw [QuotSMulTop.natCard_eq_pow_finrank, hcard])
  rw [(T.topShortExact_smul_quotientπ (smul_right_injective T hpn)
    hρ).natCard_invariants_eq_pow_mul_of_natCard_dvd hG, hcard, pow_mul]

/-- **The invariants of a `ℤ_p`-lattice modulo `pⁿ`, for a group of order two.** Let a group `G` of
order two act continuously on a finite free Hausdorff topological `ℤ_p`-module `T`, for any prime
`p`, and let `V = ℚ_p ⊗ T`. Then
`#(T/pⁿT)^G = p ^ (n * dim V^G) * #H¹(G, T)` for every `n ≥ 1`. -/
theorem natCard_invariants_quotient_pow_of_natCard_eq_two (hG : Nat.card G = 2) (hn : n ≠ 0) :
    Nat.card (quotient T ((p : ℤ_[p]) ^ n • ⊤) (T.smul_top_stable _)).ρ.invariants =
      p ^ (n * Module.finrank ℚ_[p]
        (Representation.baseChange ℚ_[p] T.ρ.toRepresentation).invariants) *
        Nat.card (continuousCohomology 1 T) := by
  -- the invariants of `T` do not depend on its topology
  have hT : T.ρ.toRepresentation.invariants = T.ρ.invariants := Submodule.ext fun v ↦
    (Representation.mem_invariants _ v).trans (ContRepresentation.mem_invariants v).symm
  have : Module.Flat ℤ_[p] ℚ_[p] := IsLocalization.flat ℚ_[p] (nonZeroDivisors ℤ_[p])
  rw [Representation.finrank_invariants_baseChange, hT]
  refine T.natCard_invariants_quotient_pow_of_natCard_dvd hρ ?_
  rw [hG]
  by_cases hp : p = 2
  · subst hp
    exact dvd_pow_self _ hn
  · simpa using (PadicInt.isUnit_two hp).dvd (a := (p : ℤ_[p]) ^ n)

end Padic

end TopRep
