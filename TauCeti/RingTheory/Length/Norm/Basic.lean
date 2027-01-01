/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Norm.Basic
public import TauCeti.RingTheory.Length.Determinant
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.GroupWithZero.Indicator
import Mathlib.Data.ENat.BigOperators
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.Algebra.Module.Torsion.Localization
import TauCeti.RingTheory.Artinian.Torsion
import TauCeti.RingTheory.Ideal.Quotient.Semilocal
import TauCeti.RingTheory.Localization.FiniteDimensional
import TauCeti.RingTheory.Localization.FractionRing
import TauCeti.RingTheory.Localization.LocalizationLocalization
import TauCeti.RingTheory.Norm.NonZeroDivisors
import TauCeti.RingTheory.NormTrace.BaseChange
import TauCeti.RingTheory.OrderOfVanishing.Basic
import TauCeti.RingTheory.QuasiFinite.Basic

/-!
# The order of a norm

Let `A` be a Noetherian domain of Krull dimension at most one with fraction field `K`, and let `B`
be a domain that is a finite `A`-algebra, with fraction field `L`. For a nonzero `b : B`, this
file computes the order of the norm `N_{L/K}(b)` in two steps (Fulton, *Intersection Theory*,
Appendix A.3):

* `TauCeti.ordFrac_norm_eq_coe_of_length_eq`: the order of `N_{L/K}(b)` is the `A`-length of
  `B ⧸ bB`. The norm need not lie in `A`, since `A` need not be integrally closed, so its order is
  Mathlib's `Ring.ordFrac A` on `K`. This is Fulton's determinant lemma (Appendix A.2)
  (`LinearMap.ordFrac_det_eq_coe_of_length_eq`) for multiplication by `b` on the lattice `B ⊆ L`,
  which spans `L` over `K` because `L` is algebraic over `K`
  (`TauCeti.span_range_algebraMap_eq_top`).
* `TauCeti.length_quotient_span_singleton_eq_finsum_ord`: for `A` local, that length is
  `Σ_m ord_{B_m}(b) [κ(B_m) : κ(A)]` over the maximal ideals `m` of `B`.
  It is the principal case of `Ideal.length_quotient_eq_finsum_length_localization`, which
  decomposes the `A`-length of `B ⧸ J` over the localizations of `B` at its maximal ideals.

Together they give `ord_A N_{L/K}(b) = Σ_m [κ(B_m) : κ(A)] ord_{B_m}(b)`, the coefficient identity
behind the pushforward of principal divisors along finite maps (Fulton, Proposition 1.4(b)).
`TauCeti.ordFrac_norm_eq_finprod` states it for every `r` in `L`, multiplicatively in `ℤᵐ⁰`, with
the orders taken in arbitrary localizations `R m` of `B` at its maximal ideals (such as the local
rings of a scheme at the points of a fibre) and the residue degree read as the `A`-length of
`B ⧸ m`. The orders are transported from `B_m` to `R m` by `TauCeti.Ring.ord_ringEquiv`.
`TauCeti.ordFrac_norm_eq_finprod_of_isLocalization` is the same identity when `B` is a localization
of a commutative semiring `B₀` and the orders are taken in localizations of `B₀` at the primes
`m ∩ B₀`.

When `B` is free over `A`, the norm `N_{B/A}(b)` lies in `A` and the first step reads
`length_A (B ⧸ bB) = ord_A N_{B/A}(b)` directly in `A`
(`TauCeti.length_quotient_span_singleton_eq_ord_norm`), with no fraction fields and no
hypothesis that `B` is a domain: `B ⧸ bB` is the cokernel of a matrix of multiplication by `b`.
In the complementary case `N_{B/A}(b) = 0`, over any non-field domain `A`, `B ⧸ bB` has infinite
`A`-length (`TauCeti.length_quotient_span_singleton_eq_top_of_norm_eq_zero`).
-/

public section

namespace TauCeti

variable {A K B L : Type*} [CommRing A] [Field K] [Algebra A K] [CommRing B] [Algebra A B]
  [Field L] [Algebra B L] [IsFractionRing B L] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
  [IsScalarTower A B L]

variable [Nontrivial A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A] [IsFractionRing A K]
  [Module.Finite A B]

/-- **The order of a norm is a length** (Fulton, *Intersection Theory*, Appendix A.3, first step).
Let `A` be a Noetherian domain of dimension at most one with fraction field `K`, and let `B` be a
domain finite over `A`, with fraction field `L`. For nonzero `b : B` with `B ⧸ bB` of `A`-length
`n`, the norm `N_{L/K}(b)` has order `n`. -/
theorem ordFrac_norm_eq_coe_of_length_eq {b : B} (hb : b ≠ 0) {n : ℕ}
    (hn : Module.length A (B ⧸ Ideal.span {b}) = n) :
    Ring.ordFrac A (Algebra.norm K (algebraMap B L b)) = Multiplicative.ofAdd (n : ℤ) := by
  have : IsDomain A := .of_faithfulSMul A K
  -- The lattice `B ⊆ L`, the image of the `A`-linear map `f`.
  let f : B →ₗ[A] L := (IsScalarTower.toAlgHom A B L).toLinearMap
  have hf : Function.Injective f := by simpa [f] using IsFractionRing.injective B L
  let M : Submodule A L := LinearMap.range f
  have : Module.Finite K L := IsFractionRing.finiteDimensional_of_finite A B K L
  have hspan : Submodule.span K (M : Set L) = ⊤ := by
    rw [← span_range_algebraMap_eq_top K (B := B), LinearMap.coe_range,
      AlgHom.coe_toLinearMap, IsScalarTower.coe_toAlgHom']
  -- Multiplication by `b` on `L` preserves the lattice.
  let φ : L →ₗ[K] L := Algebra.lmul K L (algebraMap B L b)
  have hφM : ∀ x ∈ M, φ x ∈ M := by
    rintro _ ⟨y, rfl⟩
    exact ⟨b * y, by simp [φ, f]⟩
  have hb' : algebraMap B L b ≠ 0 := (FaithfulSMul.algebraMap_eq_zero_iff B L).not.2 hb
  have hdet : LinearMap.det φ ≠ 0 := by
    rw [← Algebra.norm_apply]
    exact (Algebra.norm_ne_zero_iff).2 hb'
  rw [Algebra.norm_apply]
  refine LinearMap.ordFrac_det_eq_coe_of_length_eq φ M ?_ hspan hφM hdet ?_
  · exact Module.Finite.iff_fg.1 (Module.Finite.range f)
  -- Under `B ≃ M`, the ideal `bB` is the image of multiplication by `b`.
  let e : B ≃ₗ[A] M := LinearEquiv.ofInjective f hf
  have he : ((Ideal.span {b}).restrictScalars A).map (e : B →ₗ[A] M) =
      LinearMap.range ((φ.restrictScalars A).restrict hφM) := by
    ext ⟨x, hx⟩
    simp only [Submodule.mem_map, Submodule.restrictScalars_mem, Ideal.mem_span_singleton',
      LinearMap.mem_range, Subtype.ext_iff, LinearEquiv.coe_toLinearMap, Subtype.exists]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨f a, ⟨a, rfl⟩, by rw [LinearEquiv.ofInjective_apply]; simp [φ, f, mul_comm]⟩
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨b * a, ⟨a, mul_comm a b⟩, by rw [LinearEquiv.ofInjective_apply]; simp [φ, f]⟩
  rw [← (Submodule.Quotient.equiv _ _ e he).length_eq,
    (Submodule.Quotient.restrictScalarsEquiv A (Ideal.span {b})).length_eq, hn]

section Free

variable {A B : Type*} [CommRing A] [IsDomain A]
  [CommRing B] [Algebra A B] [Module.Free A B] [Module.Finite A B]

open scoped TensorProduct in
/-- For a finite free algebra `B` over a domain `A` that is not a field, if `N_{B/A}(b) = 0` then
`B ⧸ bB` has infinite `A`-length. -/
theorem length_quotient_span_singleton_eq_top_of_norm_eq_zero (hA : ¬ IsField A) {b : B}
    (hb : Algebra.norm A b = 0) :
    Module.length A (B ⧸ Ideal.span {b}) = ⊤ := by
  let K := FractionRing A
  -- `K ⊗[A] (B ⧸ (b))` is nontrivial because `1 ⊗ b` has norm `0` in `K ⊗[A] B`, so it is not a
  -- unit; thus `B ⧸ (b)` is not `A`-torsion.
  have hnot_tors : ¬ Module.IsTorsion A (B ⧸ Ideal.span {b}) := by
    rw [Module.isTorsion_iff_subsingleton_tensorProduct (K := K), not_subsingleton_iff_nontrivial]
    let e := Algebra.TensorProduct.tensorQuotientEquiv (R := A) K B K (Ideal.span {b})
    rw [e.toEquiv.nontrivial_congr, Submodule.Quotient.nontrivial_iff, ne_eq, Ideal.map_span,
      Set.image_singleton, Ideal.span_singleton_eq_top]
    intro hu
    have hdet : IsUnit (Algebra.norm K ((1 : K) ⊗ₜ[A] b)) :=
      (Algebra.isUnit_norm_iff (R := K)).mpr hu
    rw [TauCeti.Algebra.norm_baseChange_tmul, hb, map_zero] at hdet
    exact not_isUnit_zero hdet
  -- Over a non-field domain, a module of finite length is Artinian and therefore torsion.
  by_contra hne
  have : IsArtinian A (B ⧸ Ideal.span {b}) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp hne)).2
  exact hnot_tors (Module.isTorsion_of_isArtinian hA)

/-- **The length of `B ⧸ bB` is the order of the norm**, for a finite free algebra `B` over a
Noetherian domain `A` of dimension at most one: `B ⧸ bB` is the cokernel of multiplication by `b`,
whose determinant is `N_{B/A}(b)`. -/
theorem length_quotient_span_singleton_eq_ord_norm [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
    {b : B} (hb : Algebra.norm A b ≠ 0) :
    Module.length A (B ⧸ Ideal.span {b}) = Ring.ord A (Algebra.norm A b) := by
  classical
  let e := Module.Free.chooseBasis A B
  have hrange : (Ideal.span {b}).restrictScalars A = LinearMap.range (Algebra.lmul A B b) := by
    ext x
    simp [Ideal.mem_span_singleton', mul_comm]
  rw [Algebra.norm_apply, ← LinearMap.det_toMatrix e] at hb ⊢
  rw [← (Submodule.Quotient.restrictScalarsEquiv A (Ideal.span {b})).length_eq, hrange,
    e.length_quotient_range_eq_length_quotient_range_toMatrix,
    Matrix.length_quotient_range_mulVecLin_eq_ord_det _ hb]

end Free

section Fraction

variable {A K B L : Type*} [CommRing A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
  [IsLocalRing A] [Field K] [Algebra A K] [IsFractionRing A K] [CommRing B]
  [Algebra A B] [Module.Finite A B] [Field L] [Algebra B L] [IsFractionRing B L] [Algebra K L]
  [Algebra A L] [IsScalarTower A K L] [IsScalarTower A B L]
  (R : MaximalSpectrum B → Type*) [∀ m, CommRing (R m)] [∀ m, Nontrivial (R m)]
  [∀ m, IsNoetherianRing (R m)] [∀ m, Ring.KrullDimLE 1 (R m)] [∀ m, Algebra B (R m)]
  [∀ m, IsLocalization.AtPrime (R m) m.asIdeal] [∀ m, Algebra (R m) L]
  [∀ m, IsScalarTower B (R m) L] [∀ m, IsFractionRing (R m) L]

/-- **The order of a norm, multiplicative form** (Fulton, *Intersection Theory*, Appendix A.3).
Let `A` be a local Noetherian domain of dimension at most one with fraction field `K`, `B` a domain
finite over `A` with fraction field `L`, and `R m` a localization of `B` at each maximal ideal
`m`. For `b ≠ 0` in `B`, `ord_A N_{L/K}(b) = Σ_m [B ⧸ m : κ(A)] ord_{R m}(b)`, written
multiplicatively in `ℤᵐ⁰`, with the residue degree read as the `A`-length of `B ⧸ m`. -/
theorem ordFrac_norm_algebraMap_eq_finprod {b : B} (hb : b ≠ 0) :
    Ring.ordFrac A (Algebra.norm K (algebraMap B L b)) =
      ∏ᶠ m, Ring.ordFrac (R m) (algebraMap B L b) ^ (Module.length A (B ⧸ m.asIdeal)).toNat := by
  classical
  have : IsDomain A := .of_faithfulSMul A K
  have : IsDomain B := .of_faithfulSMul B L
  have : ∀ m, IsDomain (R m) := fun m ↦ .of_faithfulSMul (R m) L
  set S := (finite_setOf_mem_maximalSpectrum A hb).toFinset
  have hfin : Module.length A (B ⧸ Ideal.span {b}) ≠ ⊤ :=
    Module.length_ne_top_iff.2 (isFiniteLength_quotient_span_singleton hb)
  -- The local lengths of `B ⧸ bB` vanish away from the maximal ideals containing `b`.
  have hlen := length_quotient_span_singleton_eq_finsum_ord (A := A) hb
  rw [finsum_eq_sum_of_support_subset _ (s := S) (by
    simpa only [S, Set.Finite.coe_toFinset] using
      ((Function.support_mul_subset_left _ _).trans (support_ord_subset b)))] at hlen
  have hS : ∀ m ∈ S, Ring.ord (Localization.AtPrime m.asIdeal) (algebraMap B _ b) *
      Module.length A (IsLocalRing.ResidueField (Localization.AtPrime m.asIdeal)) ≠ ⊤ :=
    ENat.sum_ne_top.1 (hlen ▸ hfin)
  rw [ordFrac_norm_eq_coe_of_length_eq (K := K) (L := L) hb (ENat.natCast_toNat hfin).symm,
    finprod_eq_prod_of_mulSupport_subset _ (s := S) (by
      simp only [S, Set.Finite.coe_toFinset]; exact mulSupport_ordFrac_pow_subset R b _),
    hlen, ENat.toNat_sum hS]
  simp only [ordFrac_algebraMap_eq_ofAdd_ord R _ hb, ENat.toNat_mul,
    MaximalSpectrum.length_residueField_localization_eq, ← WithZero.coe_pow, ← ofAdd_nsmul,
    Nat.cast_sum, Nat.cast_mul, nsmul_eq_mul, mul_comm, ofAdd_sum]
  exact map_prod (WithZero.coeMonoidHom (α := Multiplicative ℤ)) _ _

omit [IsNoetherianRing A] [Ring.KrullDimLE 1 A] [IsLocalRing A] in
variable (A) in
/-- The residue rings of a finite `A`-algebra `B` at its maximal ideals have finite length over
`A`. -/
private lemma length_quotient_maximalSpectrum_ne_top (m : MaximalSpectrum B) :
    Module.length A (B ⧸ m.asIdeal) ≠ ⊤ := by
  have : (m.asIdeal.under A).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
      (algebraMap A B) (algebraMap_isIntegral_iff.mpr inferInstance) m.asIdeal
  let := Ideal.Quotient.field (m.asIdeal.under A)
  have : Module.Finite (A ⧸ m.asIdeal.under A) (B ⧸ m.asIdeal) := .of_restrictScalars_finite A _ _
  rw [Module.length_eq_of_surjective (R := A ⧸ m.asIdeal.under A) Ideal.Quotient.mk_surjective]
  exact Module.length_ne_top

omit [IsFractionRing B L] in
/-- **The order of a norm** (Fulton, *Intersection Theory*, Appendix A.3). Let `A` be a local
Noetherian domain of dimension at most one with fraction field `K`, `B` a ring finite over `A`, and
`R m` a localization of `B` at each maximal ideal `m`, all with the same fraction field `L`; then
`B` is a domain with fraction field `L`. For `r` in `L`,
`ord_A N_{L/K}(r) = Σ_m [B ⧸ m : κ(A)] ord_{R m}(r)`, written multiplicatively in `ℤᵐ⁰`, with the
residue degree read as the `A`-length of `B ⧸ m`. This is the coefficient identity behind the
pushforward of principal divisors along finite maps (Fulton, Proposition 1.4(b)). -/
theorem ordFrac_norm_eq_finprod (r : L) :
    Ring.ordFrac A (Algebra.norm K r) =
      ∏ᶠ m, Ring.ordFrac (R m) r ^ (Module.length A (B ⧸ m.asIdeal)).toNat := by
  have : IsDomain A := .of_faithfulSMul A K
  -- `L` is also the fraction field of `B`: an element of `B` that vanishes in `L` vanishes in each
  -- `R m`, so `B` embeds in `L`, and any `R m` is a localization of `B` with fraction field `L`.
  have hB : Function.Injective (algebraMap B L) := (injective_iff_map_eq_zero _).mpr fun b hb ↦
    eq_zero_of_localization b fun J hJ ↦ by
      let m : MaximalSpectrum B := ⟨J, hJ⟩
      rw [IsScalarTower.algebraMap_apply B (R m) L,
        map_eq_zero_iff _ (IsFractionRing.injective (R m) L),
        IsLocalization.map_eq_zero_iff m.asIdeal.primeCompl] at hb
      rwa [IsLocalization.map_eq_zero_iff J.primeCompl]
  have : IsDomain B := hB.isDomain _
  obtain ⟨m⟩ : Nonempty (MaximalSpectrum B) := inferInstance
  have : IsFractionRing B L := IsFractionRing.of_isLocalization_of_isFractionRing
    m.asIdeal.primeCompl (R m) L m.asIdeal.primeCompl_le_nonZeroDivisors
  have : ∀ m, IsDomain (R m) := fun m ↦ .of_faithfulSMul (R m) L
  have : Module.Finite K L := IsFractionRing.finiteDimensional_of_finite A B K L
  rcases eq_or_ne r 0 with rfl | hr
  · -- Both sides are `0`: `B ⧸ m` has finite nonzero length.
    have : Finite (MaximalSpectrum B) := finite_maximalSpectrum_of_isIntegral_of_quasiFinite A
    rw [Algebra.norm_zero, map_zero, finprod_eq_zero _ m _ (Set.toFinite _)]
    rw [map_zero, zero_pow (ENat.toNat_pos Module.length_pos.ne'
      (length_quotient_maximalSpectrum_ne_top A m)).ne']
  obtain ⟨b, c, hc, rfl⟩ := IsFractionRing.div_surjective (A := B) r
  have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
  have hb0 : b ≠ 0 := by rintro rfl; simp at hr
  set d : MaximalSpectrum B → ℕ := fun m ↦ (Module.length A (B ⧸ m.asIdeal)).toNat
  have hfin (x : B) (hx : x ≠ 0) :
      Function.HasFiniteMulSupport fun m ↦ Ring.ordFrac (R m) (algebraMap B L x) ^ d m :=
    (finite_setOf_mem_maximalSpectrum A hx).subset (mulSupport_ordFrac_pow_subset R x d)
  simp_rw [div_eq_mul_inv, map_mul, Algebra.norm_inv, map_inv₀, mul_pow, inv_pow]
  rw [finprod_mul_distrib (hfin b hb0) ?_, finprod_inv_distrib,
    ordFrac_norm_algebraMap_eq_finprod R hb0, ordFrac_norm_algebraMap_eq_finprod R hc0]
  exact (hfin c hc0).inv

end Fraction

section BaseRing

variable {A K B L B₀ : Type*} [CommRing A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
  [IsLocalRing A] [Field K] [Algebra A K] [IsFractionRing A K] [CommRing B]
  [Algebra A B] [Module.Finite A B] [Field L] [Algebra B L] [Algebra K L]
  [Algebra A L] [IsScalarTower A K L] [IsScalarTower A B L] [CommSemiring B₀] [Algebra B₀ B]
  (S : Submonoid B₀) [IsLocalization S B] [Algebra B₀ L] [IsScalarTower B₀ B L]
  (R : MaximalSpectrum B → Type*) [∀ m, CommRing (R m)] [∀ m, Nontrivial (R m)]
  [∀ m, IsNoetherianRing (R m)] [∀ m, Ring.KrullDimLE 1 (R m)] [∀ m, Algebra B₀ (R m)]
  [∀ m, IsLocalization.AtPrime (R m) (m.asIdeal.comap (algebraMap B₀ B))] [∀ m, Algebra (R m) L]
  [∀ m, IsScalarTower B₀ (R m) L] [∀ m, IsFractionRing (R m) L]

include S in
/-- **The order of a norm, over a base ring** (Fulton, *Intersection Theory*, Appendix A.3).
`TauCeti.ordFrac_norm_eq_finprod` when `B` is a localization of a commutative semiring `B₀` and the
orders are taken in localizations `R m` of `B₀` at the primes `m ∩ B₀`, with fraction field `L`
compatibly with the maps from `B₀`. This is the form met on a scheme finite over an affine
neighbourhood of a point: `B₀` is the ring of the affine preimage, `B` its semilocalization over the
point, and `R m` the local rings of the points of the fibre. -/
theorem ordFrac_norm_eq_finprod_of_isLocalization (r : L) :
    Ring.ordFrac A (Algebra.norm K r) =
      ∏ᶠ m, Ring.ordFrac (R m) r ^ (Module.length A (B ⧸ m.asIdeal)).toNat := by
  -- Each `R m` is a localization of `B` at `m`, through `B_m ≃ₐ[B₀] R m`.
  let e (m : MaximalSpectrum B) : Localization.AtPrime m.asIdeal ≃ₐ[B₀] R m :=
    (S.algEquivAtPrimeOfLiesOver (R m) (Localization.AtPrime m.asIdeal)
      (m.asIdeal.under B₀) m.asIdeal).symm
  let (m : MaximalSpectrum B) : Algebra B (R m) :=
    ((e m).toRingHom.comp (algebraMap B (Localization.AtPrime m.asIdeal))).toAlgebra
  have (m : MaximalSpectrum B) : IsLocalization.AtPrime (R m) m.asIdeal :=
    IsLocalization.isLocalization_of_algEquiv m.asIdeal.primeCompl
      (AlgEquiv.ofCommutes (e := (e m).toRingEquiv) fun _ ↦ by
        simp [RingHom.algebraMap_toAlgebra])
  have (m : MaximalSpectrum B) : IsScalarTower B (R m) L := .of_algebraMap_eq' <|
    IsLocalization.ringHom_ext S <| RingHom.ext fun x ↦ by
      simp +zetaDelta [RingHom.algebraMap_toAlgebra, ← IsScalarTower.algebraMap_apply]
  exact ordFrac_norm_eq_finprod R r

end BaseRing

end TauCeti
