/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Continuous.TopRep.Subquotients
public import TauCeti.RepresentationTheory.Homological.ContCohomology.TopHomologySequence
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RepresentationTheory.Homological.ContCohomology.LowDegree
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.Module.Compact
import TauCeti.Algebra.Module.Torsion.EulerQuotient
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RepresentationTheory.BaseChange.Invariants
import TauCeti.RepresentationTheory.Homological.ContCohomology.Averaging
import TauCeti.RepresentationTheory.QuotSMulTop
import TauCeti.RingTheory.QuotSMulTop

/-!
# Orders of the cohomology of a representation modulo a scalar

Let `X` be a topological representation of `G` over a commutative ring `R`, and let `r : R`. If
`0 → X → X → Y → 0`, with first map multiplication by `r`, is topologically short exact, then the
long exact sequence gives exact sequences
`0 → Hⁿ(G, X)/r → Hⁿ(G, Y) → Hⁿ⁺¹(G, X)[r] → 0`. This file counts along them.

If `#G` divides `r` in `R`, then `r` kills `Hⁿ⁺¹(G, X)`, so the last term is all of `Hⁿ⁺¹(G, X)`.
In degree `0`, for a finite free `ℤ_p`-module `T` and `r = pⁿ`, this gives
`#(T/pⁿT)^G = p ^ (n rank T^G) * #H¹(G, T)`. For `G` of order two it holds for every `n ≥ 1` and
every prime `p`, and the exponent is `n dim V^G` for `V = ℚ_p ⊗ T`. This is the contribution of a
real place to the Euler characteristic of `T/pⁿT` over a number field.

The divisibility cannot be omitted. For `G` cyclic of order `p ^ 2` and `T = ℤ_p[G]/(N)`, with `N`
the norm element, `T^G = 0` and `H¹(G, T) = ℤ/p²`, while `(T/pT)^G` has order `p`.

## Main results

* `CategoryTheory.ShortComplex.TopShortExact.natCard_continuousCohomology_eq_mul`:
  `#Hⁿ(G, Y) = #(Hⁿ(G, X)/r) * #Hⁿ⁺¹(G, X)[r]`.
* `CategoryTheory.ShortComplex.TopShortExact.natCard_continuousCohomology_eq_mul_of_natCard_dvd`:
  the last factor is `#Hⁿ⁺¹(G, X)` when `#G` divides `r`.
* `TopRep.topShortExact_smul_quotientπ`: `0 → X → X → X/rX → 0` is topologically short exact for
  compact Hausdorff `X` with `X/rX` finite and multiplication by `r` injective.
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

/-- **The count along multiplication by `r`.** For a topologically short exact sequence
`0 → X → X → Y → 0` with first map multiplication by `r`,
`#Hⁿ(G, Y) = #(Hⁿ(G, X)/r) * #Hⁿ⁺¹(G, X)[r]`. If `Hⁿ(G, Y)` is infinite, both sides are `0`. -/
theorem natCard_continuousCohomology_eq_mul (n : ℕ) :
    Nat.card (continuousCohomology n Y) =
      Nat.card (QuotSMulTop r (continuousCohomology n X)) *
        Nat.card (torsionBy R (continuousCohomology (n + 1) X) r) := by
  -- multiplication by `r` on `X` induces multiplication by `r` on cohomology
  have hmap := fun (m : ℕ) (y : continuousCohomology m X) ↦
    ConcreteCategory.congr_hom (coeffMap_smul_id X r m) y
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

/-- For a topologically short exact sequence `0 → X → X → Y → 0` with first map multiplication by
a multiple `r` of the order of `G`, `#Hⁿ(G, Y) = #(Hⁿ(G, X)/r) * #Hⁿ⁺¹(G, X)`. -/
theorem natCard_continuousCohomology_eq_mul_of_natCard_dvd (hr : (Nat.card G : R) ∣ r) (n : ℕ) :
    Nat.card (continuousCohomology n Y) =
      Nat.card (QuotSMulTop r (continuousCohomology n X)) *
        Nat.card (continuousCohomology (n + 1) X) := by
  have htop : torsionBy R (continuousCohomology (n + 1) X) r = ⊤ := by
    obtain ⟨s, hs⟩ := hr
    refine eq_top_iff.2 fun x _ ↦ (mem_torsionBy_iff r x).2 ?_
    rw [hs, mul_comm, mul_smul, Nat.cast_smul_eq_nsmul,
      X.natCard_nsmul_continuousCohomology_eq_zero n x, smul_zero]
  rw [hS.natCard_continuousCohomology_eq_mul n, htop, Nat.card_congr topEquiv.toEquiv]

/-- **The invariants of a lattice modulo `r`.** Let `R` be a principal ideal domain and `X` a finite
free `R`-module. For a topologically short exact sequence `0 → X → X → Y → 0` with first map
multiplication by a multiple `r` of the order of `G`,
`#Y^G = #(R ⧸ (r)) ^ rank X^G * #H¹(G, X)`. -/
theorem natCard_invariants_eq_pow_mul_of_natCard_dvd [IsDomain R] [IsPrincipalIdealRing R]
    [Module.Free R X] [Module.Finite R X] (hr : (Nat.card G : R) ∣ r) :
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

section Quotient

variable {R : Type u} [CommRing R] [TopologicalSpace R] {G : Type v} [Group G]
  (X : TopRep.{v} R G) (r : R)

/-- The endomorphism `r • 𝟙 X` of a topological representation acts as multiplication by `r`. -/
theorem smul_id_apply (x : X) : (r • 𝟙 X : X ⟶ X).hom x = r • x := by
  rw [hom_smul, _root_.smul_apply]
  -- the underlying map of `𝟙 X` is the identity of the carrier
  rfl

/-- The submodule `rX` of a topological representation `X` is invariant. -/
theorem smul_top_stable (g : G) (x : X.V) (hx : x ∈ r • (⊤ : Submodule R X.V)) :
    X.ρ g x ∈ r • (⊤ : Submodule R X.V) :=
  X.ρ.toRepresentation.smul_top_le_comap_smul_top r g hx

/-- The sequence `X → X → X/rX`, with first map multiplication by `r`, is exact. -/
theorem exact_smul_quotientπ :
    Function.Exact (r • 𝟙 X : X ⟶ X).hom (quotientπ X (r • ⊤) (X.smul_top_stable r)).hom :=
  fun x ↦ by
    rw [quotientπ_apply, Quotient.mk_eq_zero, mem_smul_pointwise_iff_exists]
    simp only [mem_top, true_and, Set.mem_range, smul_id_apply]

/-- Multiplication by `r` on `X` followed by the projection to `X/rX` is zero. -/
theorem smul_comp_quotientπ :
    (r • 𝟙 X) ≫ quotientπ X (r • ⊤) (X.smul_top_stable r) = 0 := by
  ext x
  exact (X.exact_smul_quotientπ r).apply_apply_eq_zero x

variable {r}

/-- **Reduction modulo `r` of a compact representation.** If `X` is compact and Hausdorff, `X/rX`
is finite, multiplication by `r` is injective on `X` and `G` acts jointly continuously, then
`0 → X → X → X/rX → 0`, with first map multiplication by `r`, is topologically short exact. -/
theorem topShortExact_smul_quotientπ [TopologicalSpace G] [CompactSpace X] [T2Space X]
    [Finite (QuotSMulTop r X)] (hr : Function.Injective fun x : X ↦ r • x)
    (hρ : Continuous fun p : G × X ↦ X.ρ p.1 p.2) :
    (ShortComplex.mk (r • 𝟙 X) (quotientπ X (r • ⊤) (X.smul_top_stable r))
      (X.smul_comp_quotientπ r)).TopShortExact := by
  have hcont : Continuous fun x : X ↦ r • x := continuous_const_smul r
  -- `rX` is closed, as a compact subset, and of finite index, so it is open
  have hclosed : IsClosed ((r • ⊤ : Submodule R X) : Set X) := by
    convert (isCompact_range hcont).isClosed using 1
    ext x
    exact (mem_smul_pointwise_iff_exists x r ⊤).trans (by simp)
  have : Finite (X ⧸ (r • ⊤ : Submodule R X).toAddSubgroup) := ‹Finite (QuotSMulTop r X)›
  have := (r • ⊤ : Submodule R X).toAddSubgroup.finiteIndex_of_finite_quotient
  have : DiscreteTopology (quotient X (r • ⊤) (X.smul_top_stable r)) :=
    discreteTopology_quotient X _ _
      ((r • ⊤ : Submodule R X).toAddSubgroup.isOpen_of_isClosed_of_finiteIndex hclosed)
  refine .of_discreteTopology ?_ (X.exact_smul_quotientπ r)
    (quotientπ_surjective X _ (X.smul_top_stable r)) hρ
  convert (hcont.isClosedEmbedding hr).isEmbedding using 1
  exact funext (X.smul_id_apply r)

end Quotient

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
  have : Finite G := Nat.finite_of_card_ne_zero fun h ↦
    hpn (zero_dvd_iff.1 (by simpa only [h, Nat.cast_zero] using hG))
  have hcard : Nat.card (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ n}) = p ^ n := by
    rw [Nat.card_congr (PadicInt.quotientSpanPowEquivZMod n).toEquiv, Nat.card_zmod]
  have : CompactSpace T := Module.Finite.compactSpace ℤ_[p] T
  have : Finite (QuotSMulTop ((p : ℤ_[p]) ^ n) T) := Nat.finite_of_card_ne_zero <| by
    rw [QuotSMulTop.natCard_eq_pow_finrank, hcard]
    exact pow_ne_zero _ (pow_ne_zero n (NeZero.ne p))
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
  rw [Representation.finrank_invariants_baseChange_of_isFractionRing, hT]
  refine T.natCard_invariants_quotient_pow_of_natCard_dvd hρ ?_
  rw [hG]
  by_cases hp : p = 2
  · subst hp
    exact dvd_pow_self _ hn
  · exact (PadicInt.isUnit_natCast_of_coprime
      ((Nat.coprime_primes Fact.out Nat.prime_two).2 hp)).dvd

end Padic

end TopRep
