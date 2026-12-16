/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralIdeal
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place

/-!
# Finite adelic fractional ideals

For a nonzero fractional ideal `I`, its finite adelic extension `finiteAdelicIdeal I` is the
module `I Ô` over the integral finite adeles. It is defined independently of a generator.
Any finite idele `t` representing `I` gives its usual local divisibility criterion, and exhibits
`I Ô` as the image `t Ô` of the integral finite adeles under multiplication by `t`, and as the
preimage of `Ô` under multiplication by `t⁻¹`; so `I Ô` is open and closed, and compact when the
local integer rings are. A finite adele supported at one place `v` lies in `I Ô` exactly when its
`v`-component has valuation at most `exp (-ord_v I)`
(`IsDedekindDomain.FiniteAdeleRing.single_mem_finiteAdelicIdeal_iff`). Since `I Ô` is open and
`K` is dense in `𝔸_f`, every finite adele differs from some `x ∈ K` by an element of `I Ô`, that
is, `K + I Ô = 𝔸_f`
(`IsDedekindDomain.FiniteAdeleRing.exists_sub_algebraMap_mem_finiteAdelicIdeal`).

## References

* `exists_sub_algebraMap_mem_finiteAdelicIdeal` is based on
  https://github.com/TauCetiProject/TauCeti/pull/47174 by Dharmavati213.
-/

public section
noncomputable section

open IsDedekindDomain HeightOneSpectrum
open scoped nonZeroDivisors

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- The finite adelic extension `I Ô` of a nonzero fractional ideal. Divisibility by every
finite idele representing `I` makes this definition independent of any choice of generator. -/
def finiteAdelicIdeal (I : (FractionalIdeal R⁰ K)ˣ) :
    Submodule (integralAdeles R K) 𝔸ᶠ[R, K] where
  carrier := {x | ∀ t : 𝔸ᶠ[R, K]ˣ, toFractionalIdeal t = I →
    (↑t⁻¹ : 𝔸ᶠ[R, K]) * x ∈ integralAdeles R K}
  zero_mem' := by simp
  add_mem' hx hy t ht := by simpa only [mul_add] using add_mem (hx t ht) (hy t ht)
  smul_mem' a x hx t ht := by
    change (↑t⁻¹ : 𝔸ᶠ[R, K]) * ((a : 𝔸ᶠ[R, K]) * x) ∈ integralAdeles R K -- subtype action
    simpa only [mul_left_comm] using mul_mem a.property (hx t ht)

/-- Any representing finite idele computes membership in the adelic extension. -/
theorem mem_finiteAdelicIdeal_iff {I : (FractionalIdeal R⁰ K)ˣ}
    (t : 𝔸ᶠ[R, K]ˣ) (ht : toFractionalIdeal t = I) {x : 𝔸ᶠ[R, K]} :
    x ∈ finiteAdelicIdeal I ↔ (↑t⁻¹ : 𝔸ᶠ[R, K]) * x ∈ integralAdeles R K := by
  refine ⟨fun hx ↦ hx t ht, fun hx s hs ↦ ?_⟩
  have hu : s⁻¹ * t ∈ integralUnits R K := by
    rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_mul, map_inv, hs, ht, inv_mul_cancel]
  have hint := (mem_integralUnits_iff_val_mem_and_inv_mem.mp hu).1
  convert mul_mem hint hx using 1
  simp only [Units.val_mul, mul_assoc, ← mul_assoc (t : 𝔸ᶠ[R, K]), Units.mul_inv, one_mul]

/-- A finite idele belongs to the adelic extension of the fractional ideal it represents. -/
theorem coe_mem_finiteAdelicIdeal (t : 𝔸ᶠ[R, K]ˣ) :
    (t : 𝔸ᶠ[R, K]) ∈ finiteAdelicIdeal (toFractionalIdeal t) := by
  rw [mem_finiteAdelicIdeal_iff t rfl, Units.inv_mul]
  exact one_mem _

/-- The unit ideal extends to the ring of integral finite adeles. -/
@[simp]
theorem mem_finiteAdelicIdeal_one {x : 𝔸ᶠ[R, K]} :
    x ∈ finiteAdelicIdeal (1 : (FractionalIdeal R⁰ K)ˣ) ↔ x ∈ integralAdeles R K := by
  simpa using mem_finiteAdelicIdeal_iff (1 : 𝔸ᶠ[R, K]ˣ) (map_one _) (x := x)

/-- The diagonal rational points of an adelic ideal recover the original fractional ideal. -/
@[simp]
theorem algebraMap_mem_finiteAdelicIdeal_iff (I : (FractionalIdeal R⁰ K)ˣ) (a : K) :
    algebraMap K 𝔸ᶠ[R, K] a ∈ finiteAdelicIdeal I ↔
      a ∈ (I : FractionalIdeal R⁰ K) := by
  obtain ⟨t, ht⟩ := toFractionalIdeal_surjective I
  rw [mem_finiteAdelicIdeal_iff t ht, mem_integralAdeles]
  simpa [mul_apply, algebraMap_apply, algebraMap_adicCompletion, ht] using
    (mem_toFractionalIdeal_iff t (a := a)).symm

/-- At a point of `K`, the indicator of an adelic ideal `I Ô` is the indicator of `I`. -/
theorem indicator_finiteAdelicIdeal_algebraMap {M : Type*} [Zero M]
    (I : (FractionalIdeal R⁰ K)ˣ) (g : 𝔸ᶠ[R, K] → M) (γ : K) :
    (finiteAdelicIdeal I : Set 𝔸ᶠ[R, K]).indicator g (algebraMap K 𝔸ᶠ[R, K] γ) =
      ((I : FractionalIdeal R⁰ K) : Set K).indicator (fun x ↦ g (algebraMap K 𝔸ᶠ[R, K] x)) γ := by
  classical
  simp only [Set.indicator_apply, SetLike.mem_coe, algebraMap_mem_finiteAdelicIdeal_iff]

/-- The indicator of a coset `y + I Ô` depends only on the coset. -/
theorem indicator_finiteAdelicIdeal_sub_congr {M : Type*} [Zero M] [One M]
    (I : (FractionalIdeal R⁰ K)ˣ) {y y' : 𝔸ᶠ[R, K]} (h : y - y' ∈ finiteAdelicIdeal I)
    (x : 𝔸ᶠ[R, K]) :
    (finiteAdelicIdeal I : Set 𝔸ᶠ[R, K]).indicator (1 : 𝔸ᶠ[R, K] → M) (x - y') =
      (finiteAdelicIdeal I : Set 𝔸ᶠ[R, K]).indicator 1 (x - y) := by
  have hiff : x - y' ∈ finiteAdelicIdeal I ↔ x - y ∈ finiteAdelicIdeal I := by
    rw [← sub_add_sub_cancel x y y', add_mem_cancel_right h]
  classical
  simp only [Set.indicator_apply, SetLike.mem_coe, Pi.one_apply, hiff]

/-- Products of adelic ideal elements lie in the extension of the product ideal. -/
theorem mul_mem_finiteAdelicIdeal {I J : (FractionalIdeal R⁰ K)ˣ} {x y : 𝔸ᶠ[R, K]}
    (hx : x ∈ finiteAdelicIdeal I) (hy : y ∈ finiteAdelicIdeal J) :
    x * y ∈ finiteAdelicIdeal (I * J) := by
  obtain ⟨s, hs⟩ := toFractionalIdeal_surjective I
  obtain ⟨t, ht⟩ := toFractionalIdeal_surjective J
  rw [mem_finiteAdelicIdeal_iff (s * t) (by rw [map_mul, hs, ht])]
  rw [mem_finiteAdelicIdeal_iff s hs] at hx
  rw [mem_finiteAdelicIdeal_iff t ht] at hy
  convert mul_mem hx hy using 1
  simp only [mul_inv_rev, Units.val_mul]
  ring

/-- The finite adelic extension of a fractional ideal is the image of the integral finite adeles
under multiplication by any finite idele representing it. -/
theorem _root_.Units.coe_finiteAdelicIdeal_eq_image (t : 𝔸ᶠ[R, K]ˣ)
    {I : (FractionalIdeal R⁰ K)ˣ} (ht : toFractionalIdeal t = I) :
    (finiteAdelicIdeal I : Set 𝔸ᶠ[R, K]) =
      (fun x : 𝔸ᶠ[R, K] ↦ (t : 𝔸ᶠ[R, K]) * x) '' (integralAdeles R K : Set 𝔸ᶠ[R, K]) :=
  (Set.ext fun _ ↦ mem_finiteAdelicIdeal_iff t ht).trans
    ((Units.mulLeft t).image_eq_preimage_symm _).symm

/-- The finite adelic extension of a fractional ideal is the preimage of the integral finite adeles
under multiplication by the inverse of any finite idele representing it. -/
theorem _root_.Units.coe_finiteAdelicIdeal_eq_preimage (t : 𝔸ᶠ[R, K]ˣ)
    {I : (FractionalIdeal R⁰ K)ˣ} (ht : toFractionalIdeal t = I) :
    (finiteAdelicIdeal I : Set 𝔸ᶠ[R, K]) =
      (fun x ↦ (↑t⁻¹ : 𝔸ᶠ[R, K]) * x) ⁻¹' (integralAdeles R K : Set 𝔸ᶠ[R, K]) :=
  Set.ext fun _ ↦ mem_finiteAdelicIdeal_iff t ht

/-- The finite adelic extension of a fractional ideal is open. -/
theorem isOpen_finiteAdelicIdeal (I : (FractionalIdeal R⁰ K)ˣ) :
    IsOpen (finiteAdelicIdeal I : Set 𝔸ᶠ[R, K]) := by
  obtain ⟨t, ht⟩ := toFractionalIdeal_surjective I
  rw [t.coe_finiteAdelicIdeal_eq_preimage ht]
  exact (isOpen_integralAdeles R K).preimage (continuous_const.mul continuous_id)

/-- The finite adelic extension of a fractional ideal is closed. -/
theorem isClosed_finiteAdelicIdeal (I : (FractionalIdeal R⁰ K)ˣ) :
    IsClosed (finiteAdelicIdeal I : Set 𝔸ᶠ[R, K]) := by
  obtain ⟨t, ht⟩ := toFractionalIdeal_surjective I
  rw [t.coe_finiteAdelicIdeal_eq_preimage ht]
  exact (isClosed_integralAdeles R K).preimage (continuous_const.mul continuous_id)

/-- The finite adelic extension of a fractional ideal is compact when every local integer ring is
compact. -/
theorem _root_.Units.isCompact_finiteAdelicIdeal
    [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)]
    (I : (FractionalIdeal R⁰ K)ˣ) : IsCompact (finiteAdelicIdeal I : Set 𝔸ᶠ[R, K]) := by
  obtain ⟨t, ht⟩ := toFractionalIdeal_surjective I
  rw [t.coe_finiteAdelicIdeal_eq_image ht]
  exact isCompact_integralAdeles.image (continuous_const.mul continuous_id)

/-- The finite adelic extension of a fractional ideal is the closure of its diagonal image. -/
theorem closure_image_algebraMap_fractionalIdeal (I : (FractionalIdeal R⁰ K)ˣ) :
    closure ((algebraMap K 𝔸ᶠ[R, K]) '' (↑(I : FractionalIdeal R⁰ K) : Set K)) =
      (finiteAdelicIdeal I : Set 𝔸ᶠ[R, K]) := by
  have hideal : (↑(I : FractionalIdeal R⁰ K) : Set K) =
      (algebraMap K 𝔸ᶠ[R, K]) ⁻¹' (finiteAdelicIdeal I : Set 𝔸ᶠ[R, K]) :=
    Set.ext fun a ↦ (algebraMap_mem_finiteAdelicIdeal_iff I a).symm
  rw [hideal, Set.image_preimage_eq_inter_range]
  exact le_antisymm (closure_minimal Set.inter_subset_left (isClosed_finiteAdelicIdeal I))
    ((denseRange_algebraMap R K).open_subset_closure_inter (isOpen_finiteAdelicIdeal I))

/-- **Approximation modulo an adelic ideal**: `K + I Ô` is the whole finite adele ring, that is,
every finite adele differs from the diagonal image of some `x ∈ K` by an element of `I Ô`. For
`I = R` this is `exists_sub_algebraMap_mem_integralAdeles`. -/
theorem exists_sub_algebraMap_mem_finiteAdelicIdeal (I : (FractionalIdeal R⁰ K)ˣ)
    (a : 𝔸ᶠ[R, K]) : ∃ x : K, a - algebraMap K 𝔸ᶠ[R, K] x ∈ finiteAdelicIdeal I := by
  have hopen : IsOpen ((fun y : 𝔸ᶠ[R, K] ↦ a - y) ⁻¹' (finiteAdelicIdeal I : Set 𝔸ᶠ[R, K])) :=
    (isOpen_finiteAdelicIdeal I).preimage (continuous_const.sub continuous_id)
  have ha : a ∈ (fun y : 𝔸ᶠ[R, K] ↦ a - y) ⁻¹' (finiteAdelicIdeal I : Set 𝔸ᶠ[R, K]) := by
    rw [Set.mem_preimage, sub_self, SetLike.mem_coe]
    exact zero_mem _
  exact (denseRange_algebraMap R K).exists_mem_open hopen ⟨a, ha⟩

/-- **Local membership in an adelic ideal.** The finite adele supported at the single place `v`
with `v`-component `x` lies in `I Ô` exactly when `x` lies in the `v`-adic completion of `I`, that
is, when `Valued.v x ≤ exp (-ord_v I)`. -/
@[simp]
theorem single_mem_finiteAdelicIdeal_iff (I : (FractionalIdeal R⁰ K)ˣ) (v : HeightOneSpectrum R)
    (x : v.adicCompletion K) :
    single K v x ∈ finiteAdelicIdeal I ↔
      Valued.v x ≤ WithZero.exp (-FractionalIdeal.count K v (I : FractionalIdeal R⁰ K)) := by
  obtain ⟨t, rfl⟩ := toFractionalIdeal_surjective I
  have h0 := valued_coe_units_apply_ne_zero t v
  rw [mem_finiteAdelicIdeal_iff t rfl, ← mul_single, mem_integralAdeles,
    single_mem_integralAdeles_iff, mem_adicCompletionIntegers, map_mul,
    valued_coe_units_inv_apply, count_coe_toFractionalIdeal, adicOrd_def, neg_neg,
    WithZero.exp_log h0, inv_mul_le_one₀ (pos_iff_ne_zero.mpr h0)]

/-- Around any finite adele there is a neighbourhood whose diagonal field points are
pairwise congruent modulo the given nonzero fractional ideal. -/
theorem exists_mem_nhds_sub_mem_fractionalIdeal (z : 𝔸ᶠ[R, K]) (I : (FractionalIdeal R⁰ K)ˣ) :
    ∃ U ∈ nhds z, ∀ x y : K, algebraMap K 𝔸ᶠ[R, K] x ∈ U →
      algebraMap K 𝔸ᶠ[R, K] y ∈ U → x - y ∈ (I : FractionalIdeal R⁰ K) := by
  refine ⟨(· - z) ⁻¹' (finiteAdelicIdeal I : Set _),
    ((isOpen_finiteAdelicIdeal I).preimage (continuous_sub_right z)).mem_nhds
      (by simp), fun x y hx hy ↦ ?_⟩
  rw [← algebraMap_mem_finiteAdelicIdeal_iff, map_sub, ← sub_sub_sub_cancel_right _ _ z]
  exact sub_mem hx hy

end IsDedekindDomain.FiniteAdeleRing
