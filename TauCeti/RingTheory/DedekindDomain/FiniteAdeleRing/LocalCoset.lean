/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FractionalIdeal

/-!
# Local cosets of the finite adelic fractional ideals

Let `R` be a Dedekind domain with fraction field `K`, `𝔸_f` its finite adeles and `Ô` the
integral finite adeles. For a finite idele `t` and a finite adele `y`, the coset `y + t Ô` is the
restricted product of the local cosets `y_v + t_v O_v`
(`IsDedekindDomain.FiniteAdeleRing.localCoset`,
`IsDedekindDomain.FiniteAdeleRing.sub_mem_finiteAdelicIdeal_iff`), and `y_v + t_v O_v = O_v` for
all but finitely many places `v` (`IsDedekindDomain.FiniteAdeleRing.eventually_localCoset_eq`).
So the indicator of `y + t Ô` is the finite product `∏ᶠ v, 1_{y_v + t_v O_v} (x_v)`
(`IsDedekindDomain.FiniteAdeleRing.indicator_finiteAdelicIdeal_sub_eq_finprod`).
The indicator of each local coset is locally constant, with compact support when `O_v` is
compact (`IsDedekindDomain.FiniteAdeleRing.isLocallyConstant_indicator_localCoset`,
`IsDedekindDomain.FiniteAdeleRing.hasCompactSupport_indicator_localCoset`).

For a family of cosets indexed by a finite type `ι`, the product over `i` of their indicators is
the product over the places `v` of the indicators of the boxes `∏ᵢ (yᵢ,v + tᵢ,v O_v)` in `K_v^ι`
(`IsDedekindDomain.FiniteAdeleRing.prod_indicator_finiteAdelicIdeal_sub_eq_finprod`). The
indicator of each box is locally constant, with compact support when `O_v` is compact, and the
box is `O_v^ι` for all but finitely many `v`
(`IsDedekindDomain.FiniteAdeleRing.eventually_pi_localCoset_eq`).

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels
  and A. Fröhlich, eds., *Algebraic Number Theory* (1967), §3.2.
-/

public section
noncomputable section

open Function Set Filter

namespace IsDedekindDomain.FiniteAdeleRing

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- The local coset `y_v + t_v O_v` in `K_v`: the `v`-component of the coset `y + t Ô` of the
finite adeles. -/
def localCoset (t : 𝔸ᶠ[R, K]ˣ) (y : 𝔸ᶠ[R, K]) (v : HeightOneSpectrum R) :
    Set (v.adicCompletion K) :=
  {w | ((t : 𝔸ᶠ[R, K]) v)⁻¹ * (w - y v) ∈ v.adicCompletionIntegers K}

/-- Membership in the local coset `y_v + t_v O_v`. -/
@[simp]
theorem mem_localCoset {t : 𝔸ᶠ[R, K]ˣ} {y : 𝔸ᶠ[R, K]} {v : HeightOneSpectrum R}
    {w : v.adicCompletion K} :
    w ∈ localCoset t y v ↔ ((t : 𝔸ᶠ[R, K]) v)⁻¹ * (w - y v) ∈ v.adicCompletionIntegers K :=
  Iff.rfl

/-- The coset `y + t Ô` is the restricted product of the local cosets `y_v + t_v O_v`. -/
theorem sub_mem_finiteAdelicIdeal_iff (t : 𝔸ᶠ[R, K]ˣ) (y x : 𝔸ᶠ[R, K]) :
    x - y ∈ finiteAdelicIdeal (toFractionalIdeal t) ↔ ∀ v, x v ∈ localCoset t y v := by
  simp [mem_finiteAdelicIdeal_iff t rfl]

/-- The local coset `y_v + t_v O_v` is `O_v` at all but finitely many places. -/
theorem eventually_localCoset_eq (t : 𝔸ᶠ[R, K]ˣ) (y : 𝔸ᶠ[R, K]) :
    ∀ᶠ v in cofinite, localCoset t y v = v.adicCompletionIntegers K := by
  filter_upwards [(t : 𝔸ᶠ[R, K]).cofinite_mem_adicCompletionIntegers,
    (↑t⁻¹ : 𝔸ᶠ[R, K]).cofinite_mem_adicCompletionIntegers,
    y.cofinite_mem_adicCompletionIntegers] with v ht hti hy
  rw [coe_units_inv_apply] at hti
  ext w
  rw [mem_localCoset, SetLike.mem_coe]
  refine ⟨fun hw ↦ ?_, fun hw ↦ mul_mem hti (sub_mem hw hy)⟩
  have h := mul_mem ht hw
  rw [← mul_assoc, mul_inv_cancel₀ (coe_units_apply_ne_zero t v), one_mul] at h
  have h' := add_mem h hy
  rwa [sub_add_cancel] at h'

/-- The local coset `y_v + t_v O_v` is open. -/
theorem isOpen_localCoset (t : 𝔸ᶠ[R, K]ˣ) (y : 𝔸ᶠ[R, K]) (v : HeightOneSpectrum R) :
    IsOpen (localCoset t y v) :=
  (Valued.isOpen_valuationSubring _).preimage (continuous_const.mul (continuous_sub_right _))

/-- The local coset `y_v + t_v O_v` is closed. -/
theorem isClosed_localCoset (t : 𝔸ᶠ[R, K]ˣ) (y : 𝔸ᶠ[R, K]) (v : HeightOneSpectrum R) :
    IsClosed (localCoset t y v) :=
  (Valued.isClosed_valuationSubring _).preimage (continuous_const.mul (continuous_sub_right _))

/-- The local coset `y_v + t_v O_v` is compact when `O_v` is. -/
theorem isCompact_localCoset (t : 𝔸ᶠ[R, K]ˣ) (y : 𝔸ᶠ[R, K]) (v : HeightOneSpectrum R)
    [CompactSpace (v.adicCompletionIntegers K)] : IsCompact (localCoset t y v) := by
  let h := (Homeomorph.subRight (y v)).trans
    (Homeomorph.mulLeft₀ ((t : 𝔸ᶠ[R, K]) v)⁻¹ (inv_ne_zero (coe_units_apply_ne_zero t v)))
  exact h.isCompact_preimage.mpr (isCompact_iff_compactSpace.mpr ‹_›)

/-- The indicator of the local coset `y_v + t_v O_v` is locally constant. -/
theorem isLocallyConstant_indicator_localCoset {M : Type*} [Zero M] [One M]
    (t : 𝔸ᶠ[R, K]ˣ) (y : 𝔸ᶠ[R, K]) (v : HeightOneSpectrum R) :
    IsLocallyConstant ((localCoset t y v).indicator (1 : v.adicCompletion K → M)) :=
  ((LocallyConstant.const _ (1 : M)).indicator
    ⟨isClosed_localCoset t y v, isOpen_localCoset t y v⟩).isLocallyConstant

/-- The indicator of the local coset `y_v + t_v O_v` has compact support when `O_v` is
compact. -/
theorem hasCompactSupport_indicator_localCoset {M : Type*} [Zero M] [One M]
    (t : 𝔸ᶠ[R, K]ˣ) (y : 𝔸ᶠ[R, K]) (v : HeightOneSpectrum R)
    [CompactSpace (v.adicCompletionIntegers K)] :
    HasCompactSupport ((localCoset t y v).indicator (1 : v.adicCompletion K → M)) :=
  .intro (isCompact_localCoset t y v) fun _ hx ↦ indicator_of_notMem hx _

/-- At each finite adele `x`, the local factors `1_{y_v + t_v O_v} (x_v)` are `1` at all but
finitely many places. -/
theorem hasFiniteMulSupport_indicator_localCoset {M : Type*} [Zero M] [One M]
    (t : 𝔸ᶠ[R, K]ˣ) (y x : 𝔸ᶠ[R, K]) :
    HasFiniteMulSupport fun v ↦
      (localCoset t y v).indicator (1 : v.adicCompletion K → M) (x v) := by
  refine (eventually_cofinite.mp ((eventually_localCoset_eq t y).and
    x.cofinite_mem_adicCompletionIntegers)).subset fun v hv ⟨h₁, h₂⟩ ↦ mem_mulSupport.mp hv ?_
  rw [h₁]
  exact indicator_of_mem h₂ 1

/-- **The indicator of a coset of the finite adeles factors over the places.** The indicator of
`y + t Ô` at `x` is the product over all places `v` of the indicators of the local cosets
`y_v + t_v O_v` at `x_v`, all but finitely many of which are `1`. -/
theorem indicator_finiteAdelicIdeal_sub_eq_finprod {M : Type*} [CommMonoidWithZero M]
    (t : 𝔸ᶠ[R, K]ˣ) (y x : 𝔸ᶠ[R, K]) :
    (finiteAdelicIdeal (toFractionalIdeal t) : Set 𝔸ᶠ[R, K]).indicator (1 : 𝔸ᶠ[R, K] → M)
      (x - y) =
      ∏ᶠ v, (localCoset t y v).indicator 1 (x v) := by
  by_cases hx : x - y ∈ finiteAdelicIdeal (toFractionalIdeal t)
  · rw [indicator_of_mem (SetLike.mem_coe.mpr hx), Pi.one_apply, finprod_eq_one_of_forall_eq_one]
    intro v
    rw [indicator_of_mem ((sub_mem_finiteAdelicIdeal_iff t y x).mp hx v), Pi.one_apply]
  · obtain ⟨v, hv⟩ := not_forall.mp fun h ↦ hx ((sub_mem_finiteAdelicIdeal_iff t y x).mpr h)
    rw [indicator_of_notMem (by simpa using hx),
      finprod_eq_zero _ v (indicator_of_notMem hv _) (hasFiniteMulSupport_indicator_localCoset ..)]

/-! ### Boxes of local cosets in `K_v^ι` -/

section Pi

variable {ι : Type*}

/-- The box `∏ᵢ (yᵢ,v + tᵢ,v O_v)` is `O_v^ι` at all but finitely many places. -/
theorem eventually_pi_localCoset_eq [Finite ι] (t : ι → 𝔸ᶠ[R, K]ˣ) (y : ι → 𝔸ᶠ[R, K]) :
    ∀ᶠ v in cofinite, ((univ : Set ι).pi fun i ↦ localCoset (t i) (y i) v) =
      (univ : Set ι).pi fun _ ↦ (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
  filter_upwards [eventually_all.mpr fun i ↦ eventually_localCoset_eq (t i) (y i)] with v hv
  simp_rw [hv]

/-- The indicator of the box `∏ᵢ (yᵢ,v + tᵢ,v O_v)` in `K_v^ι` is locally constant. -/
theorem isLocallyConstant_indicator_pi_localCoset [Finite ι] {M : Type*} [Zero M] [One M]
    (t : ι → 𝔸ᶠ[R, K]ˣ) (y : ι → 𝔸ᶠ[R, K]) (v : HeightOneSpectrum R) :
    IsLocallyConstant (((univ : Set ι).pi fun i ↦ localCoset (t i) (y i) v).indicator
      (1 : (ι → v.adicCompletion K) → M)) :=
  ((LocallyConstant.const _ (1 : M)).indicator
    ⟨isClosed_set_pi fun i _ ↦ isClosed_localCoset (t i) (y i) v,
      isOpen_set_pi finite_univ fun i _ ↦ isOpen_localCoset (t i) (y i) v⟩).isLocallyConstant

/-- The indicator of the box `∏ᵢ (yᵢ,v + tᵢ,v O_v)` in `K_v^ι` has compact support when `O_v` is
compact. -/
theorem hasCompactSupport_indicator_pi_localCoset {M : Type*} [Zero M] [One M]
    (t : ι → 𝔸ᶠ[R, K]ˣ) (y : ι → 𝔸ᶠ[R, K]) (v : HeightOneSpectrum R)
    [CompactSpace (v.adicCompletionIntegers K)] :
    HasCompactSupport (((univ : Set ι).pi fun i ↦ localCoset (t i) (y i) v).indicator
      (1 : (ι → v.adicCompletion K) → M)) :=
  .intro (isCompact_univ_pi fun i ↦ isCompact_localCoset (t i) (y i) v) fun _ hx ↦
    indicator_of_notMem hx _

/-- **Product of coset indicators over the places.** The product over `i` of the indicators of the
cosets `yᵢ + tᵢ Ô` at `xᵢ` is the product over all places `v` of the indicators of the boxes
`∏ᵢ (yᵢ,v + tᵢ,v O_v)` at `x_v`. -/
theorem prod_indicator_finiteAdelicIdeal_sub_eq_finprod [Fintype ι] {M : Type*}
    [CommMonoidWithZero M] (t : ι → 𝔸ᶠ[R, K]ˣ) (y x : ι → 𝔸ᶠ[R, K]) :
    ∏ i, (finiteAdelicIdeal (toFractionalIdeal (t i)) : Set 𝔸ᶠ[R, K]).indicator
        (1 : 𝔸ᶠ[R, K] → M) (x i - y i) =
      ∏ᶠ v, ((univ : Set ι).pi fun i ↦ localCoset (t i) (y i) v).indicator 1
        fun i ↦ x i v := by
  simp_rw [indicator_finiteAdelicIdeal_sub_eq_finprod, ← Finset.coe_univ,
    indicator_pi_one_apply]
  exact prod_finprod_comm _ _ fun i _ ↦ hasFiniteMulSupport_indicator_localCoset ..

end Pi

end IsDedekindDomain.FiniteAdeleRing
