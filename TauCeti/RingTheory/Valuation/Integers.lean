/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.Integers
public import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.GroupTheory.ArchimedeanDensely

/-!
# Rings of integers: domains and perfection

A ring of integers `O` for a valuation `v` on a domain `R` (in the sense of `Valuation.Integers`)
embeds into `R`, so it is a domain, and its nonzero elements are regular on every
torsion-free module.

If `O` is a ring of integers for a valuation `v` on a ring `R` (in the sense of
`Valuation.Integers`) and `R` is perfect, then so is `O`: a `p`-th root of an integral element is
integral, since `v y ^ p ≤ 1` forces `v y ≤ 1`. For instance the ring of integers `𝒪_F` of a
perfect valued field `F` of characteristic `p` is perfect, as is needed to form the Witt vectors
`W(𝒪_F)` with their Teichmüller expansions.

A ring is its own ring of integers for any valuation that is at most `1` everywhere, for instance
a domain for its trivial valuation. So constructions taking a ring of integers, such as the Gauss
valuations on Witt vectors, apply to a perfect field with its trivial valuation.

Multiplication by a unit of valuation one maps the ring of integers `v.integer` onto itself; on a
local field this says that the units of `𝒪[K]` preserve additive Haar measure.
If `v` is at most `1` everywhere, every divisor of an element of valuation `1` has valuation `1`.

For a ring homomorphism `σ : S → R`, the elements `e` of `S` with `σ e` integral form the ring of
integers of the pulled-back valuation `v.comap σ`. A bound `v (f y) ≤ γ` on the values of a
`σ`-semilinear map `f` on a set persists on the span of that set over this ring, by the ultrametric
inequality.

For a valuation `v` on a field, an element of `v.integer` reduces to `0` in the residue field
exactly when its valuation is strictly less than `1`; consequently a pair of elements of
`v.integer` has maximum valuation `1` exactly when its reduction is nonzero. An element `c` with
`v (c ^ n - a) ≤ 1` for some integral `a` and `n ≠ 0` is itself integral.

## Main results

* `Valuation.Integers.isDomain`: the ring of integers of a domain is a domain.
* `Valuation.Integers.isSMulRegular_of_ne_zero`: over the ring of integers of a domain, a
  nonzero scalar is regular on a torsion-free module.
* `Valuation.Integers.equivInteger`: a ring of integers is isomorphic to the integer subring.
* `Valuation.Integers.perfectRing`: the ring of integers of a perfect ring is perfect.
* `Valuation.Integers.isNontrivial_of_ne_zero_of_not_isUnit`: if the ring of integers of a
  valuation on a field contains a nonzero nonunit, the valuation is nontrivial.
* `Valuation.Integers.exists_eq_mul_of_le`: over a field, `v x ≤ v u` implies that `x` is an
  integral multiple of `u`.
* `Valuation.integers_self_iff`: a ring is the ring of integers of a valuation on it iff the
  valuation is at most `1` everywhere.
* `Valuation.units_smul_integer`: a unit of valuation one maps the ring of integers onto itself.
* `Valuation.map_eq_one_of_dvd`: for `v` at most `1` everywhere, a divisor of an element of
  valuation `1` has valuation `1`.
* `Valuation.map_apply_le_of_mem_span_comap_integer`: a valuation bound on the values of a
  semilinear map on a set holds on its span over the pulled-back ring of integers.
* `Valuation.exists_forall_mem_le_of_fg`: the valuations of the coordinates attain a maximum on a
  finitely generated submodule of `ι → K`, over a ring with integral image in `K`.
* `Valuation.eventually_pow_mul_mem_integer`, `Valuation.exists_pow_mul_mem_integer`: for a
  `MulArchimedean` value group, sufficiently high powers of a contracting element clear the
  denominators of an element or finite family.
* `Valuation.eventually_inv_mul_pow_lt`: for a `MulArchimedean` value group, powers of a strictly
  contracting ratio eventually fall below any positive threshold.
* `Valuation.exists_mul_pow_mul_mem_integer_and_not_forall_pow_mul_mem_integer`: a nonintegral
  finite family has a last nonintegral multiple by powers of a contracting element.
* `Valuation.eventually_map_mul_pow_le_one`: for a strictly valuation-increasing tuple `s : m → Rˣ`
  on a finite preordered index type `m` with `[MulArchimedean Γ₀ˣ]`, the conjugated strictly
  upper-triangular entries `(s i)^k * a i j * (s j)⁻ᵏ` (`i < j`) eventually have valuation `≤ 1`.
* `Valuation.map_le_one_of_map_pow_sub_le_one`: if `v (c ^ n - a) ≤ 1` and `v a ≤ 1` with
  `n ≠ 0`, then `v c ≤ 1`.
* `Valuation.integer.residue_eq_zero_iff_valuation_lt_one`: for a valuation on a field, an element
  of `v.integer` reduces to `0` in the residue field iff its valuation is `< 1`.
* `Valuation.integer.prodMap_residue_eq_zero_iff`,
  `Valuation.integer.max_valuation_eq_one_iff_prodMap_residue_ne_zero`: a pair in
  `v.integer × v.integer` reduces to `0` iff the maximum of its valuations is `< 1`, and so has
  maximum valuation `1` iff its reduction is nonzero.

## Provenance

* `Valuation.eventually_map_mul_pow_le_one` is adapted from grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  `New.eventually_v_mul_pow_le_one` in `src/Lib/LocalGL/Iwahori/ParahoricStructure.lean`,
  generalized to `[MulArchimedean Γ₀ˣ]`.
-/

public section

namespace Valuation.Integers

variable {R Γ₀ O : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation R Γ₀}
  [CommRing O] [Algebra O R]

/-- **The ring of integers of a domain is a domain**, as it embeds into it. -/
theorem isDomain [IsDomain R] (hv : v.Integers O) : IsDomain O :=
  Function.Injective.isDomain _ hv.hom_inj

/-- Over the ring of integers of a domain, a nonzero scalar is regular on every torsion-free
module, for instance on every free module. -/
theorem isSMulRegular_of_ne_zero [IsDomain R] (hv : v.Integers O) {M : Type*} [AddCommMonoid M]
    [Module O M] [Module.IsTorsionFree O M] {a : O} (ha : a ≠ 0) : IsSMulRegular M a :=
  have := hv.isDomain
  IsSMulRegular.of_ne_zero ha

/-- A ring of integers for a valuation is isomorphic to its integer subring. -/
noncomputable def equivInteger (hv : v.Integers O) : O ≃+* v.integer := by
  let j := (algebraMap O R).codRestrict v.integer fun x ↦
    (v.mem_integer_iff _).mpr (hv.map_le_one x)
  refine RingEquiv.ofBijective j ⟨RingHom.injective_codRestrict.mpr hv.hom_inj, ?_⟩
  intro y
  obtain ⟨x, hx⟩ := hv.exists_of_le_one y.property
  exact ⟨x, Subtype.ext hx⟩

/-- The integer-subring equivalence induces the structural map into the valued ring. -/
@[simp]
theorem coe_equivInteger_apply (hv : v.Integers O) (x : O) :
    (hv.equivInteger x : R) = algebraMap O R x := by
  unfold equivInteger
  exact (congrArg Subtype.val (RingEquiv.ofBijective_apply _ _ x)).trans
    (RingHom.codRestrict_apply _ _ _ x)

/-- The inverse integer-subring equivalence recovers the underlying element in the valued ring. -/
@[simp]
theorem algebraMap_equivInteger_symm_apply (hv : v.Integers O) (y : v.integer) :
    algebraMap O R (hv.equivInteger.symm y) = (y : R) := by
  rw [← hv.coe_equivInteger_apply, RingEquiv.apply_symm_apply]

/-- **The ring of integers of a perfect ring is perfect.** If `O` is a ring of integers for a
valuation on a ring `R` that is perfect for the exponent `p`, then `O` is perfect for `p`. -/
theorem perfectRing (hv : v.Integers O) (p : ℕ) [PerfectRing R p] : PerfectRing O p := by
  have hR := PerfectRing.bijective_frobenius (R := R) (p := p)
  refine ⟨⟨fun x y hxy ↦ hv.hom_inj <| hR.1 ?_, fun x ↦ ?_⟩⟩
  · simpa only [map_pow] using congrArg (algebraMap O R) hxy
  obtain ⟨y, hy⟩ : ∃ y, y ^ p = algebraMap O R x := hR.2 _
  have hyv : v y ≤ 1 := by
    rcases eq_or_ne p 0 with rfl | hp
    · -- For `p = 0` the injectivity of `x ↦ x ^ 0` forces `y = 1`.
      rw [hR.1 (show y ^ 0 = 1 ^ 0 by simp only [pow_zero]), map_one]
    · rw [← pow_le_one_iff hp, ← map_pow, hy]
      exact hv.map_le_one x
  obtain ⟨z, rfl⟩ := hv.exists_of_le_one hyv
  exact ⟨z, hv.hom_inj (by simpa only [map_pow] using hy)⟩

/-- **A ring of integers of a field with a nonzero nonunit witnesses a nontrivial valuation.**
If `O` is a ring of integers for a valuation `v` on a field `F`, any nonzero nonunit `ϖ : O` maps
to an element of `F` with `0 < v (algebraMap O F ϖ) < 1`. That `F` is a field is needed: by
`Valuation.integers_self_iff`, any domain that is not a field is its own ring of integers for the
trivial valuation. -/
theorem isNontrivial_of_ne_zero_of_not_isUnit {F Γ₀ O : Type*} [Field F]
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation F Γ₀} [CommRing O] [Algebra O F]
    (hv : v.Integers O) {ϖ : O} (hϖ0 : ϖ ≠ 0) (hϖu : ¬ IsUnit ϖ) : v.IsNontrivial where
  exists_val_nontrivial := by
    have hϖF : algebraMap O F ϖ ≠ 0 := (map_ne_zero_iff _ hv.hom_inj).mpr hϖ0
    exact ⟨algebraMap O F ϖ, (Valuation.ne_zero_iff _).mpr hϖF,
      fun h1 ↦ hϖu (hv.isUnit_of_one (isUnit_iff_ne_zero.mpr hϖF) h1)⟩

/-- If `v x ≤ v u` in a valued field, then `x` is a multiple of `u` by an element of the ring of
integers. For `x` and `u` in the ring of integers this is `Valuation.Integers.dvd_of_le`. -/
theorem exists_eq_mul_of_le {K Γ₀ O : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation K Γ₀} [CommRing O] [Algebra O K] (hv : v.Integers O) {x u : K}
    (h : v x ≤ v u) : ∃ z : O, x = u * algebraMap O K z := by
  obtain ⟨z, hz⟩ := hv.exists_of_le_one (r := x / u) (by
    rw [map_div₀]
    exact div_le_one_of_le₀ h zero_le)
  refine ⟨z, ?_⟩
  rw [hz, mul_div_cancel_of_imp']
  rintro rfl
  simpa using h

end Valuation.Integers

namespace Valuation

variable {R Γ₀ : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation R Γ₀}

/-- **A ring is the ring of integers of a valuation on it exactly when the valuation is at most
`1` everywhere.** For instance a domain is the ring of integers of its trivial valuation
(`Valuation.one_apply_le_one`). -/
theorem integers_self_iff : v.Integers R ↔ ∀ x, v x ≤ 1 :=
  ⟨fun hv ↦ hv.map_le_one, fun h ↦ ⟨Function.injective_id, h, fun r _ ↦ ⟨r, rfl⟩⟩⟩

open scoped Pointwise in
/-- **A unit of valuation one maps the ring of integers onto itself.** -/
theorem units_smul_integer {u : Rˣ} (hu : v u = 1) : u • (v.integer : Set R) = v.integer := by
  ext y
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  simp [Units.smul_def, Valuation.mem_integer_iff, hu]

/-- **Divisors of a valuation unit.** Let `v` be at most `1` everywhere on `R`. If `a` divides `y`
and `v y = 1`, then `v a = 1`. -/
theorem map_eq_one_of_dvd (hv : ∀ x, v x ≤ 1) {a y : R} (h : a ∣ y) (hvy : v y = 1) :
    v a = 1 := by
  obtain ⟨c, rfl⟩ := h
  rw [map_mul] at hvy
  exact eq_one_of_one_le_mul_left (hv a) (hv c) hvy.ge

/-- **A valuation bound on the values of a semilinear map persists on spans over the pulled-back
integers.** For `σ : S →+* R` and a `σ`-semilinear `f : M → R`, if `v (f y) ≤ γ` for `y ∈ T`, the
same bound holds on the span of `T` over the ring of `e : S` with `v (σ e) ≤ 1`. -/
theorem map_apply_le_of_mem_span_comap_integer {S M : Type*} [Ring S] [AddCommMonoid M]
    [Module S M] {σ : S →+* R} (f : M →ₛₗ[σ] R) {T : Set M} {γ : Γ₀}
    (hT : ∀ y ∈ T, v (f y) ≤ γ) {y : M} (hy : y ∈ Submodule.span (v.comap σ).integer T) :
    v (f y) ≤ γ := by
  induction hy using Submodule.span_induction with
  | mem y hy => exact hT y hy
  | zero => simp
  | add y z _ _ hy hz =>
    rw [map_add]
    exact (v.map_add _ _).trans (max_le hy hz)
  | smul e y _ hy =>
    have he : v (σ e) ≤ 1 := by
      simpa [Valuation.comap_apply] using (Valuation.mem_integer_iff _ _).mp e.property
    rw [Subring.smul_def, map_smulₛₗ, smul_eq_mul, map_mul]
    exact mul_le_of_le_one_of_le he hy

/-- Let `R` be a ring whose image in `K` is integral. The valuations of the coordinates of the
vectors of a finitely generated `R`-submodule of `ι → K` have a maximum. -/
theorem exists_forall_mem_le_of_fg {R K Γ₀ ι : Type*} [CommRing R] [CommRing K] [Algebra R K]
    [LinearOrderedCommMonoidWithZero Γ₀] [Finite ι] [Nonempty ι] (v : Valuation K Γ₀)
    (hR : ∀ r, v (algebraMap R K r) ≤ 1) {N : Submodule R (ι → K)} (hN : N.FG) :
    ∃ y ∈ N, ∃ j, ∀ z ∈ N, ∀ k, v (z k) ≤ v (y j) := by
  obtain ⟨n, s, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hN
  obtain _ | _ := isEmpty_or_nonempty (Fin n)
  · refine ⟨0, zero_mem _, Classical.arbitrary ι, fun z hz k ↦ ?_⟩
    rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at hz
    rw [hz, Pi.zero_apply, Pi.zero_apply]
  obtain ⟨⟨a, j⟩, h⟩ := Finite.exists_max fun c : Fin n × ι ↦ v (s c.1 c.2)
  refine ⟨s a, Submodule.subset_span ⟨a, rfl⟩, j, fun z hz ↦ ?_⟩
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨b, rfl⟩ := hz
    exact fun k ↦ h (b, k)
  | zero => simp
  | add z w _ _ hz hw => exact fun k ↦ v.map_add_le (hz k) (hw k)
  | smul c z _ hz =>
    intro k
    rw [Pi.smul_apply, Algebra.smul_def, map_mul]
    exact mul_le_of_le_one_of_le (hR c) (hz k)

/-- For a valuation into a `MulArchimedean` value group, multiplying any element `x` by
sufficiently high powers of a contracting element `π` (`v π < 1`) lands in `v.integer`. -/
theorem eventually_pow_mul_mem_integer {K Γ₀ : Type*} [Ring K] [LinearOrderedCommGroupWithZero Γ₀]
    [MulArchimedean Γ₀] (v : Valuation K Γ₀) {π : K} (hπ : v π < 1) (x : K) :
    ∀ᶠ n : ℕ in Filter.atTop, π ^ n * x ∈ v.integer := by
  by_cases h0 : v x = 0
  · exact Filter.Eventually.of_forall fun n ↦ by simp [Valuation.mem_integer_iff, h0]
  · obtain ⟨N, hN⟩ := exists_pow_lt₀ hπ (Units.mk0 (v x)⁻¹ (inv_ne_zero h0))
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    rw [Valuation.mem_integer_iff, map_mul, map_pow]
    calc v π ^ n * v x
        ≤ v π ^ N * v x :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right_of_le_one hπ.le hn) zero_le
      _ ≤ (v x)⁻¹ * v x := mul_le_mul_of_nonneg_right hN.le zero_le
      _ = 1 := inv_mul_cancel₀ h0

/-- A finite family of elements of a ring with a `MulArchimedean` valuation becomes integral after
multiplication by a sufficiently large power of any contracting element (`v π < 1`). -/
theorem exists_pow_mul_mem_integer {K Γ₀ : Type*} [Ring K] [LinearOrderedCommGroupWithZero Γ₀]
    [MulArchimedean Γ₀] (v : Valuation K Γ₀) {ι : Type*} [Finite ι] {π : K}
    (hπ : v π < 1) (x : ι → K) :
    ∃ n : ℕ, ∀ i, π ^ n * x i ∈ v.integer :=
  (Filter.eventually_all.mpr fun i ↦ v.eventually_pow_mul_mem_integer hπ (x i)).exists

/-- For a contracting element `π` (`v π < 1`), a nonintegral finite family `x` has a multiple
`π ^ n * x` by a nonnegative power of `π` which is still nonintegral, while `π * (π ^ n * x)` is
integral. -/
theorem exists_mul_pow_mul_mem_integer_and_not_forall_pow_mul_mem_integer {K Γ₀ : Type*} [Ring K]
    [LinearOrderedCommGroupWithZero Γ₀] [MulArchimedean Γ₀] (v : Valuation K Γ₀)
    {ι : Type*} [Finite ι] {π : K} (hπ : v π < 1) (x : ι → K)
    (hx : ¬ ∀ i, x i ∈ v.integer) :
    ∃ n : ℕ, (∀ i, π * (π ^ n * x i) ∈ v.integer) ∧ ¬ ∀ i, π ^ n * x i ∈ v.integer := by
  obtain ⟨n, hn, hn'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun n ↦ ∀ i, π ^ n * x i ∈ v.integer) (by simpa using hx)
    (v.exists_pow_mul_mem_integer hπ x)
  exact ⟨n, by simpa only [pow_succ', mul_assoc] using hn', hn⟩

/-- If `s : m → Rˣ` has strictly increasing valuations on a finite preordered index type `m` and
`Γ₀ˣ` is multiplicatively Archimedean, then for any `a : m → m → R` the `diag(s^k)`-conjugated
strictly upper-triangular entries `(s i)^k * a i j * (s j)⁻ᵏ` (`i < j`) eventually have valuation
at most `1`. -/
theorem eventually_map_mul_pow_le_one {m : Type*} [Finite m] [Preorder m] {R Γ₀ : Type*} [Ring R]
    [LinearOrderedCommGroupWithZero Γ₀] [MulArchimedean Γ₀ˣ] (v : Valuation R Γ₀) {s : m → Rˣ}
    (hs : StrictMono fun i ↦ v (s i : R)) (a : m → m → R) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ ⦃i j : m⦄, i < j →
      v ((s i : R) ^ k * a i j * ((s j)⁻¹ : Rˣ).val ^ k) ≤ 1 := by
  have : MulArchimedean Γ₀ := Units.mulArchimedean_iff.mp inferInstance
  simp only [Filter.eventually_all]
  intro i j hij
  have hπ : v ((s i : R) * ((s j)⁻¹ : Rˣ).val) < 1 := by
    rw [map_mul, map_units_inv, ← div_eq_mul_inv,
      div_lt_one₀ (pos_iff_ne_zero.mpr ((s j).isUnit.map v).ne_zero)]
    exact hs hij
  filter_upwards [v.eventually_pow_mul_mem_integer hπ (a i j)] with k hk
  rw [Valuation.mem_integer_iff, map_mul, map_pow, map_mul, mul_pow] at hk
  rw [map_mul, map_mul, map_pow, map_pow, mul_right_comm]
  exact hk

/-- If `v (c ^ n - a) ≤ 1` and `v a ≤ 1` for some `n ≠ 0`, then `v c ≤ 1`: by the
ultrametric inequality `c ^ n = (c ^ n - a) + a` has valuation at most `1`, hence so does `c`. -/
theorem map_le_one_of_map_pow_sub_le_one {R : Type*} [Ring R] {v : Valuation R Γ₀} {c a : R}
    {n : ℕ} (hn : n ≠ 0)
    (h : v (c ^ n - a) ≤ 1) (ha : v a ≤ 1) : v c ≤ 1 := by
  rw [← pow_le_one_iff hn, ← map_pow, ← sub_add_cancel (c ^ n) a]
  exact (v.map_add _ _).trans (max_le h ha)

/-- An element of `v.integer` vanishes in the residue field iff its valuation is strictly less
than `1`. -/
theorem integer.residue_eq_zero_iff_valuation_lt_one {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) {a : v.integer} :
    IsLocalRing.residue v.integer a = 0 ↔ v a < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    Integer.not_isUnit_iff_valuation_lt_one]

/-- A pair in `v.integer × v.integer` reduces to `0` in the residue field iff the maximum of the
valuations of its entries is strictly less than `1`. -/
theorem integer.prodMap_residue_eq_zero_iff {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) {u : v.integer × v.integer} :
    Prod.map (IsLocalRing.residue v.integer) (IsLocalRing.residue v.integer) u = 0 ↔
      max (v u.1) (v u.2) < 1 := by
  simp only [Prod.ext_iff, Prod.map_fst, Prod.map_snd, Prod.fst_zero, Prod.snd_zero,
    integer.residue_eq_zero_iff_valuation_lt_one, max_lt_iff]

/-- A pair in `v.integer × v.integer` has maximum valuation `1` iff its reduction in the residue
field is nonzero. -/
theorem integer.max_valuation_eq_one_iff_prodMap_residue_ne_zero {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) {u : v.integer × v.integer} :
    max (v (u.1 : K)) (v (u.2 : K)) = 1 ↔
      Prod.map (IsLocalRing.residue v.integer) (IsLocalRing.residue v.integer) u ≠ 0 := by
  rw [Ne, integer.prodMap_residue_eq_zero_iff, (max_le u.1.property u.2.property).lt_iff_ne,
    not_not]

/-- For `t : m → Rˣ` with `i ↦ v (t i)` strictly increasing over a ring `R` with
`[MulArchimedean Γ₀ˣ]` and any `γ : Γ₀ˣ`, `v ((t i)⁻¹ * t j) ^ k < γ` for all `j < i` and
sufficiently large `k`. -/
theorem eventually_inv_mul_pow_lt {m R Γ₀ : Type*} [Finite m] [Preorder m] [Ring R]
    [LinearOrderedCommGroupWithZero Γ₀] [MulArchimedean Γ₀ˣ] (v : Valuation R Γ₀)
    {t : m → Rˣ} (ht : StrictMono fun i ↦ v (t i : R)) (γ : Γ₀ˣ) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ ⦃i j : m⦄, j < i → v (((t i)⁻¹ * t j : Rˣ) : R) ^ k < γ := by
  have : MulArchimedean Γ₀ := Units.mulArchimedean_iff.mp inferInstance
  simp only [Filter.eventually_all]
  intro i j hji
  have hlt_v : v (((t i)⁻¹ * t j : Rˣ) : R) < 1 := by
    have hpos : (0 : Γ₀) < v (t i : R) :=
      pos_iff_ne_zero.mpr (((t i).isUnit.map v.toMonoidWithZeroHom).ne_zero)
    rw [Units.val_mul, map_mul, ← mul_lt_mul_iff_right₀ hpos, mul_one, ← mul_assoc, ← map_mul,
      Units.mul_inv, map_one, one_mul]
    exact ht hji
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt₀ hlt_v γ
  exact Filter.eventually_atTop.mpr ⟨k₀, fun k hk ↦
    lt_of_le_of_lt (pow_le_pow_right_of_le_one hlt_v.le hk) hk₀⟩

end Valuation
