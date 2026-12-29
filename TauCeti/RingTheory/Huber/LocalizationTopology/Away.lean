/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Henselian.Approximation.LocalizationTopology
public import TauCeti.RingTheory.Huber.Basic
public import TauCeti.RingTheory.Huber.Uniform
public import TauCeti.RingTheory.IntegralClosure.PRootClosure

/-!
# The Tate ring `A₀[1/π]` of an element `π`

Let `A₀` be a commutative ring, `π ∈ A₀`, and `A` a localisation of `A₀` away from `π`. The
*`π`-adic topology* on `A = A₀[1/π]` is the ring topology whose neighbourhoods of zero have basis
the images `πⁿ A₀` of the powers of the ideal `(π)`. The image `A⁺` of `A₀` is then an open
bounded subring on which the topology is the `π`-adic one, and `π` becomes a topologically
nilpotent unit, so `A` is a Tate ring. If `π` is a nonzerodivisor, then `A₀ → A` is injective, and
`A` is Hausdorff, resp. complete, as soon as `A₀` is `π`-adically separated, resp. precomplete.

This is how complete Tate rings are made out of `π`-adically complete rings: the untilt
`W(R⁺)[1/[ϖ]] ⧸ J` of a perfectoid Tate pair `(R, R⁺)` of characteristic `p` along a primitive
ideal `J`, with `A₀ = W(R⁺) ⧸ J` and `π` the class of `[ϖ]`, and more generally the Tate ring
`R₀[1/π]` of an integral perfectoid ring `R₀` with a nonzerodivisor `π`, carry this topology. It
is Wedhorn's localisation topology with numerator `π` and denominator `π` on the `π`-adic ring
`A₀`; here `A₀` need carry no topology, which is the situation of these constructions.

The topology `TauCeti.Huber.awayTopology` is a definition, not an instance, since `A` is an
arbitrary localisation. The results about it are stated for any topology on `A` whose
neighbourhoods of zero have the basis `πⁿ A₀`, so that they apply equally to a carrier with its
own topology instance; `TauCeti.Huber.hasBasis_nhds_zero_awayTopology` supplies the basis for
`awayTopology` itself.

## Main definitions

* `TauCeti.Huber.awayNhd π A n`: the additive subgroup `πⁿ A₀` of `A`.
* `TauCeti.Huber.awayTopology π A`: the ring topology on `A` with basis `πⁿ A₀`.
* `TauCeti.Huber.awayUniformSpace π A`: the additive group uniformity of `awayTopology π A`.

## Main results

* `TauCeti.Huber.isTopologicalRing_awayTopology`, `TauCeti.Huber.nonarchimedeanRing_awayTopology`:
  `awayTopology` is a nonarchimedean ring topology.
* `TauCeti.Huber.awayTopology_eq_localizedTopology_top`: it is the `(π, I)`-adic topology for the
  total ideal `I`.
* `TauCeti.Huber.hasBasis_awayNhd_of_pow_associated`: the `π`-adic and `w`-adic neighbourhood
  bases are cofinal and give the same neighbourhood filter of zero when `π` is associated to
  `w ^ n` with `n ≠ 0`.
* `TauCeti.Huber.algebraMap_mem_awayNhd_iff`,
  `TauCeti.Huber.sModEq_iff_algebraMap_sub_mem_awayNhd`: if `π` is a nonzerodivisor, `πⁿ A₀`
  restricts to the ideal `(πⁿ)` of `A₀`.
* `TauCeti.Huber.isOpen_range_algebraMap_of_hasBasis`,
  `TauCeti.Huber.isBounded_range_algebraMap_of_hasBasis`: the image of `A₀` is open and bounded.
* `TauCeti.Huber.isOpen_subring_of_hasBasis`, `TauCeti.Huber.isBounded_subring_of_hasBasis`: the
  same for a subring `S ⊆ A` with the topology of basis `ϖⁿ S`.
* `TauCeti.Huber.isTopologicallyNilpotent_algebraMap_of_hasBasis`,
  `TauCeti.Huber.isPseudoUniformizer_algebraMap_of_hasBasis`: `π` is topologically nilpotent in any
  `A₀`-algebra with this basis, and a pseudouniformiser of `A = A₀[1/π]`.
* `TauCeti.Huber.isTateRing_of_hasBasis`: `A` is a Tate ring.
* `TauCeti.Huber.t2Space_of_hasBasis`: `A` is Hausdorff if `π` is a nonzerodivisor and `A₀` is
  `π`-adically separated.
* `TauCeti.Huber.completeSpace_of_hasBasis`: `A` is complete if `π` is a nonzerodivisor and `A₀`
  is `π`-adically precomplete.
* `TauCeti.Huber.algebraMap_mul_mem_range_of_isPowerBounded`: `π x ∈ A₀` for every power-bounded
  `x ∈ A`, whenever `π` is a nonzerodivisor with `π ^ p ∣ a ^ p → π ∣ a` (`1 < p`).
* `TauCeti.Huber.isUniform_of_dvd_of_pow_dvd_pow`: `A = A₀[1/π]` is uniform under the same
  hypotheses.
* `TauCeti.Huber.isBounded_rootSaturation_of_hasBasis`: for compatible `p`-power roots `t n` of
  `π = t 0`, the root saturation of `A₀` in any `A₀`-algebra with this basis is bounded.
* `TauCeti.Huber.isPowerBounded_iff_forall_mul_mem_range`: `x ∈ A₀[1/t 0]` is power-bounded iff
  `t n * x ∈ A₀` for every `n`, whenever `p > 1`, `t 0` is a nonzerodivisor and `t 0 ∣ z ^ p` forces
  `t 1 ∣ t n * z` for every `n`.

## References

* P. Scholze, *Étale cohomology of diamonds*, Theorem 3.17 and its proof.
* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, Lemma 3.21.
* [T. Wedhorn, *Adic Spaces*][wedhorn_adic], Proposition and Definition 5.51.
-/

public section

open Filter Topology Uniformity
open scoped nonZeroDivisors

namespace TauCeti.Huber

variable {A₀ : Type*} [CommRing A₀] (π : A₀) (A : Type*) [CommRing A] [Algebra A₀ A]

/-- The additive subgroup `πⁿ A₀` of `A`: the image of the ideal `(πⁿ)` of `A₀`. These are the
basic neighbourhoods of zero of the `π`-adic topology on `A₀[1/π]`. -/
def awayNhd (n : ℕ) : AddSubgroup A :=
  HenselianApproximation.localizedSubgroup π ⊤ A n

variable {π A}

/-- An element of `A` lies in `πⁿ A₀` exactly when it is the image of a multiple of `πⁿ`. -/
@[simp]
theorem mem_awayNhd {n : ℕ} {x : A} :
    x ∈ awayNhd π A n ↔ ∃ a : A₀, algebraMap A₀ A (π ^ n * a) = x := by
  simp only [awayNhd, HenselianApproximation.mem_localizedSubgroup,
    HenselianApproximation.filtrationIdeal_def, Ideal.span_singleton_pow, Ideal.mul_top,
    Ideal.mem_span_singleton']
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, by rw [mul_comm]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, ⟨a, mul_comm _ _⟩, rfl⟩

/-- The subgroups `πⁿ A₀` are the images of the `(π, I)`-adic filtration for the total ideal
`I`. -/
theorem awayNhd_eq_localizedSubgroup_top (n : ℕ) :
    awayNhd π A n = HenselianApproximation.localizedSubgroup π ⊤ A n := (rfl)

/-- The image of `πⁿ a` lies in `πⁿ A₀`. -/
theorem algebraMap_pow_mul_mem_awayNhd (n : ℕ) (a : A₀) :
    algebraMap A₀ A (π ^ n * a) ∈ awayNhd π A n :=
  mem_awayNhd.mpr ⟨a, rfl⟩

/-- The neighbourhood `π⁰ A₀` is the image of `A₀`. -/
theorem coe_awayNhd_zero : (awayNhd π A 0 : Set A) = Set.range (algebraMap A₀ A) := by
  ext x
  simp

/-- The neighbourhoods `πⁿ A₀` decrease. -/
theorem awayNhd_antitone : Antitone (awayNhd π A) := fun m n hmn ↦ by
  simpa only [awayNhd_eq_localizedSubgroup_top] using
    HenselianApproximation.localizedSubgroup_antitone π ⊤ A hmn

/-- Multiplication by the image of `πᵏ a` carries `πⁿ A₀` into `πⁿ⁺ᵏ A₀`. -/
theorem algebraMap_pow_mul_mul_mem_awayNhd {n k : ℕ} (a : A₀) {x : A} (hx : x ∈ awayNhd π A n) :
    algebraMap A₀ A (π ^ k * a) * x ∈ awayNhd π A (n + k) := by
  obtain ⟨b, rfl⟩ := mem_awayNhd.mp hx
  rw [← map_mul, show π ^ k * a * (π ^ n * b) = π ^ (n + k) * (a * b) by ring]
  exact algebraMap_pow_mul_mem_awayNhd _ _

/-- The product of two elements of `πⁿ A₀` lies in `πⁿ A₀`. -/
theorem mul_mem_awayNhd {n : ℕ} {x y : A} (hx : x ∈ awayNhd π A n) (hy : y ∈ awayNhd π A n) :
    x * y ∈ awayNhd π A n := by
  rw [awayNhd_eq_localizedSubgroup_top] at hx hy ⊢
  exact HenselianApproximation.mul_mem_localizedSubgroup hx hy

variable [IsLocalization.Away π A]

variable (π A) in
/-- **The `π`-adic topology on `A₀[1/π]`**: the ring topology on a localisation `A` of `A₀` away
from `π` whose neighbourhoods of zero have basis the images `πⁿ A₀` of the ideals `(πⁿ)`. It is not
an instance; `hasBasis_nhds_zero_awayTopology` is its contract. -/
@[instance_reducible] noncomputable def awayTopology : TopologicalSpace A :=
  HenselianApproximation.localizedTopology π ⊤ A

/-- `awayTopology` is the `(π, I)`-adic topology of `A` for the total ideal `I`. -/
theorem awayTopology_eq_localizedTopology_top :
    awayTopology π A = HenselianApproximation.localizedTopology π ⊤ A := (rfl)

/-- The contract of `awayTopology`: the subgroups `πⁿ A₀` are a basis of neighbourhoods of zero. -/
theorem hasBasis_nhds_zero_awayTopology :
    (@nhds A (awayTopology π A) 0).HasBasis (fun _ : ℕ ↦ True) fun n ↦ (awayNhd π A n : Set A) := by
  simpa only [awayTopology_eq_localizedTopology_top, awayNhd_eq_localizedSubgroup_top, sub_zero,
    SetLike.setOfPred_mem_eq] using
    HenselianApproximation.hasBasis_nhds_localizedTopology π ⊤ A 0

/-- `awayTopology` is a ring topology. -/
theorem isTopologicalRing_awayTopology : @IsTopologicalRing A (awayTopology π A) _ :=
  HenselianApproximation.localizedTopology_isTopologicalRing π ⊤ A

/-- `awayTopology` is nonarchimedean. -/
theorem nonarchimedeanRing_awayTopology : @NonarchimedeanRing A _ (awayTopology π A) :=
  HenselianApproximation.localizedTopology_nonarchimedeanRing π ⊤ A

variable (π A) in
/-- **The `π`-adic uniformity on `A₀[1/π]`**: the additive group uniformity induced by
`awayTopology π A`. It is not a global instance. -/
noncomputable abbrev awayUniformSpace : UniformSpace A :=
  letI : TopologicalSpace A := awayTopology π A
  haveI : IsTopologicalRing A := isTopologicalRing_awayTopology (π := π)
  IsTopologicalAddGroup.rightUniformSpace A

theorem topologicalSpace_awayUniformSpace :
    (awayUniformSpace π A).toTopologicalSpace = awayTopology π A := (rfl)

theorem isUniformAddGroup_awayUniformSpace :
    letI := awayUniformSpace π A
    IsUniformAddGroup A :=
  letI : TopologicalSpace A := awayTopology π A
  haveI : IsTopologicalRing A := isTopologicalRing_awayTopology (π := π)
  isUniformAddGroup_of_addCommGroup

/-- If `π` is a nonzerodivisor, the image of `a ∈ A₀` lies in `πⁿ A₀` exactly when `πⁿ` divides
`a`: the neighbourhoods `πⁿ A₀` restrict to the `π`-adic filtration of `A₀`. -/
theorem algebraMap_mem_awayNhd_iff (hπ : π ∈ A₀⁰) {n : ℕ} {a : A₀} :
    algebraMap A₀ A a ∈ awayNhd π A n ↔ π ^ n ∣ a := by
  refine ⟨fun ha ↦ ?_, fun ⟨b, hb⟩ ↦ hb ▸ algebraMap_pow_mul_mem_awayNhd _ _⟩
  obtain ⟨b, hb⟩ := mem_awayNhd.mp ha
  exact ⟨b, (IsLocalization.injective A (Submonoid.powers_le.mpr hπ) hb).symm⟩

/-- If `π` is a nonzerodivisor, `a ≡ b` modulo `(π)ⁿ` in `A₀` exactly when the image of `a - b`
lies in `πⁿ A₀`. -/
theorem sModEq_iff_algebraMap_sub_mem_awayNhd (hπ : π ∈ A₀⁰) {n : ℕ} {a b : A₀} :
    a ≡ b [SMOD (Ideal.span {π} ^ n • ⊤ : Submodule A₀ A₀)] ↔
      algebraMap A₀ A (a - b) ∈ awayNhd π A n := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, algebraMap_mem_awayNhd_iff hπ]

/-! ### Topologies with basis `πⁿ A₀` -/

section HasBasis

variable [TopologicalSpace A]
  (h : (𝓝 (0 : A)).HasBasis (fun _ : ℕ ↦ True) fun n ↦ (awayNhd π A n : Set A))
include h

omit [IsLocalization.Away π A] in
/-- **The image of `A₀` is open** in `A₀[1/π]` for the `π`-adic topology. -/
theorem isOpen_range_algebraMap_of_hasBasis [SeparatelyContinuousAdd A] :
    IsOpen ((algebraMap A₀ A).range : Set A) := by
  refine AddSubgroup.isOpen_of_mem_nhds (algebraMap A₀ A).range.toAddSubgroup (g := 0) ?_
  rw [Subring.coe_toAddSubgroup, RingHom.coe_range, ← coe_awayNhd_zero]
  exact h.mem_of_mem trivial

omit [IsLocalization.Away π A] in
/-- **The image of `A₀` is bounded** in `A₀[1/π]` for the `π`-adic topology. -/
theorem isBounded_range_algebraMap_of_hasBasis :
    IsBounded ((algebraMap A₀ A).range : Set A) := isBounded_iff.mpr fun U hU ↦ by
  obtain ⟨n, -, hn⟩ := h.mem_iff.mp hU
  refine ⟨_, h.mem_of_mem (i := n) trivial, ?_⟩
  rintro _ ⟨x, hx, _, ⟨a, rfl⟩, rfl⟩
  dsimp only
  rw [mul_comm]
  simpa using hn (algebraMap_pow_mul_mul_mem_awayNhd (k := 0) a hx)

omit [IsLocalization.Away π A] in
/-- **The image of `π` is topologically nilpotent** for the `π`-adic topology, in any
`A₀`-algebra `A`. -/
theorem isTopologicallyNilpotent_algebraMap_of_hasBasis :
    IsTopologicallyNilpotent (algebraMap A₀ A π) :=
  h.tendsto_right_iff.mpr fun n _ ↦ by
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [← map_pow, ← Nat.add_sub_cancel' hm, pow_add]
    exact algebraMap_pow_mul_mem_awayNhd _ _

/-- **`π` is a pseudouniformiser** of `A₀[1/π]` for the `π`-adic topology: it is a unit, and its
powers tend to zero. -/
theorem isPseudoUniformizer_algebraMap_of_hasBasis :
    IsPseudoUniformizer (algebraMap A₀ A π) :=
  isPseudoUniformizer_iff.mpr
    ⟨IsLocalization.Away.algebraMap_isUnit π, isTopologicallyNilpotent_algebraMap_of_hasBasis h⟩

/-- **`A₀[1/π]` is a Tate ring** for the `π`-adic topology, with pair of definition the image of
`A₀` and its ideal generated by `π` (`TauCeti.Huber.PairOfDefinition.ofIsPseudoUniformizer`). -/
theorem isTateRing_of_hasBasis [IsTopologicalRing A] : IsTateRing A :=
  IsTateRing.of_isOpen_isBounded _ (isOpen_range_algebraMap_of_hasBasis h)
    (isBounded_range_algebraMap_of_hasBasis h) (isPseudoUniformizer_algebraMap_of_hasBasis h)

/-- **`A₀[1/π]` is Hausdorff** for the `π`-adic topology when `π` is a nonzerodivisor and `A₀` is
`π`-adically separated. -/
theorem t2Space_of_hasBasis [IsTopologicalAddGroup A] (hπ : π ∈ A₀⁰)
    [IsHausdorff (Ideal.span {π}) A₀] : T2Space A := by
  refine IsTopologicalAddGroup.t2Space_of_zero_sep fun x hx ↦ ?_
  by_contra! hU
  have hmem (n : ℕ) : x ∈ awayNhd π A n := hU _ (h.mem_of_mem trivial)
  obtain ⟨a, rfl⟩ := mem_awayNhd.mp (hmem 0)
  refine hx ?_
  rw [IsHausdorff.haus (I := Ideal.span {π}) inferInstance (π ^ 0 * a) fun n ↦
    (sModEq_iff_algebraMap_sub_mem_awayNhd (A := A) hπ).mpr (by simpa using hmem n), map_zero]

omit [IsLocalization.Away π A] in
/-- If `π` is associated to `w ^ n` with `n ≠ 0`, the `π`-adic and `w`-adic neighbourhood bases of
zero are cofinal and give the same neighbourhood filter of zero on `A`. -/
theorem hasBasis_awayNhd_of_pow_associated {w : A₀} {n : ℕ} (hn : n ≠ 0)
    (hass : Associated π (w ^ n)) :
    (𝓝 (0 : A)).HasBasis (fun _ : ℕ ↦ True) fun k ↦ (awayNhd w A k : Set A) := by
  obtain ⟨u, hu⟩ := hass
  refine h.to_hasBasis (fun k _ ↦ ⟨k * n, trivial, fun x hx ↦ ?_⟩)
    fun k _ ↦ ⟨k, trivial, fun x hx ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := mem_awayNhd.mp hx
    refine mem_awayNhd.mpr ⟨(u : A₀) ^ k * a, ?_⟩
    rw [← mul_assoc, ← mul_pow, hu, ← pow_mul, mul_comm n k]
  · obtain ⟨a, rfl⟩ := mem_awayNhd.mp hx
    refine mem_awayNhd.mpr ⟨w ^ (k * (n - 1)) * ((u⁻¹ : A₀ˣ) : A₀) ^ k * a, ?_⟩
    congr 1
    calc w ^ k * (w ^ (k * (n - 1)) * ((u⁻¹ : A₀ˣ) : A₀) ^ k * a)
      _ = (w ^ n) ^ k * ((u⁻¹ : A₀ˣ) : A₀) ^ k * a := by
          rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_mul]
          congr 3
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
          dsimp only [Nat.add_one_sub_one]
          rw [Nat.succ_eq_add_one]
          ring
      _ = π ^ k * a := by
          rw [← hu, mul_pow, mul_assoc (π ^ k), ← mul_pow, Units.mul_inv, one_pow, mul_one]

omit [TopologicalSpace A] h in
/-- In the image `(algebraMap A₀ A).range` of `A₀` in `A = A₀[1/π]`, if `π` is a nonzerodivisor
satisfying `π ^ p ∣ a ^ p → π ∣ a`, then the same root divisibility holds for the image of `π`. -/
theorem dvd_of_pow_dvd_pow_range_algebraMap {p : ℕ} (hπ : π ∈ A₀⁰)
    (hroot : ∀ a : A₀, π ^ p ∣ a ^ p → π ∣ a) (y : (algebraMap A₀ A).range)
    (hy : (⟨algebraMap A₀ A π, π, rfl⟩ : (algebraMap A₀ A).range) ^ p ∣ y ^ p) :
    (⟨algebraMap A₀ A π, π, rfl⟩ : (algebraMap A₀ A).range) ∣ y := by
  obtain ⟨_, a, rfl⟩ := y
  obtain ⟨⟨_, c, rfl⟩, hc⟩ := hy
  have hca : a ^ p = π ^ p * c := IsLocalization.injective A (Submonoid.powers_le.mpr hπ) <| by
    simpa [map_pow, map_mul] using congrArg Subtype.val hc
  obtain ⟨d, hd⟩ := hroot a ⟨c, hca⟩
  exact ⟨⟨algebraMap A₀ A d, d, rfl⟩, Subtype.ext (by simp [hd])⟩

/-- **`π A° ⊆ A₀`**: in `A = A₀[1/π]` with the `π`-adic topology, if `π` is a nonzerodivisor
satisfying `π ^ p ∣ a ^ p → π ∣ a` for some `p > 1`, then multiplying any power-bounded element of
`A` by `π` lands in the image of `A₀`. -/
theorem algebraMap_mul_mem_range_of_isPowerBounded [IsTopologicalRing A] {p : ℕ} (hp : 1 < p)
    (hπ : π ∈ A₀⁰) (hroot : ∀ a : A₀, π ^ p ∣ a ^ p → π ∣ a)
    {x : A} (hx : IsPowerBounded x) :
    algebraMap A₀ A π * x ∈ (algebraMap A₀ A).range :=
  mul_mem_of_isPowerBounded_of_pow_dvd_pow (B := (algebraMap A₀ A).range)
    (ϖ := ⟨algebraMap A₀ A π, π, rfl⟩) (isOpen_range_algebraMap_of_hasBasis h)
    (isPseudoUniformizer_algebraMap_of_hasBasis h) hp
    (dvd_of_pow_dvd_pow_range_algebraMap hπ hroot) hx

/-- **Uniformity of `A₀[1/π]`**: under the hypotheses of
`algebraMap_mul_mem_range_of_isPowerBounded`, the power-bounded elements lie in `π⁻¹ A₀` and are
therefore bounded, so `A` is uniform. -/
theorem isUniform_of_dvd_of_pow_dvd_pow [IsTopologicalRing A] {p : ℕ} (hp : 1 < p)
    (hπ : π ∈ A₀⁰) (hroot : ∀ a : A₀, π ^ p ∣ a ^ p → π ∣ a) : IsUniform A :=
  isUniform_of_pow_dvd_pow (B := (algebraMap A₀ A).range) (ϖ := ⟨algebraMap A₀ A π, π, rfl⟩)
    (isOpen_range_algebraMap_of_hasBasis h) (isBounded_range_algebraMap_of_hasBasis h)
    (isPseudoUniformizer_algebraMap_of_hasBasis h) hp
    (dvd_of_pow_dvd_pow_range_algebraMap hπ hroot)

end HasBasis

section RootSaturation

variable [TopologicalSpace A] {p : ℕ} {t : ℕ → A₀}
  (h : (𝓝 (0 : A)).HasBasis (fun _ : ℕ ↦ True) fun n ↦ (awayNhd (t 0) A n : Set A))
include h

/-- **The root saturation of `A₀` is bounded** for the `t 0`-adic topology, in any `A₀`-algebra `A`,
because `t 0` multiplies it into the image of `A₀`. -/
theorem isBounded_rootSaturation_of_hasBasis (hp : 1 < p) (ht : ∀ n, t (n + 1) ^ p = t n) :
    IsBounded ((⊥ : Subalgebra A₀ A).rootSaturation hp ht : Set A) := by
  refine isBounded_iff.mpr fun U hU ↦ ?_
  obtain ⟨n, -, hn⟩ := h.mem_iff.mp hU
  refine ⟨_, h.mem_of_mem (i := n + 1) trivial, Set.mul_subset_iff.mpr fun v hv y hy ↦ hn ?_⟩
  obtain ⟨a, rfl⟩ := mem_awayNhd.mp hv
  obtain ⟨b, hb⟩ := Algebra.mem_bot.mp (Subalgebra.mem_rootSaturation.mp hy 0)
  refine mem_awayNhd.mpr ⟨a * b, ?_⟩
  simp only [map_mul, map_pow, hb]
  ring

/-- **The power-bounded elements of `A₀[1/t 0]` along compatible roots.** Let `p > 1` be an integer
and `t` a compatible system of `p`-power roots in `A₀` with `t 0` a nonzerodivisor, such that
`t 0 ∣ z ^ p` implies `t 1 ∣ t n * z` for all `z` and `n`. When `p` is prime and `t 0 ∣ p`, this
says that every `t n` annihilates the kernel of the Frobenius `A₀ ⧸ (t 1) → A₀ ⧸ (t 0)`; neither is
assumed here. Then an element `x` of `A₀[1/t 0]`, with its `t 0`-adic topology, is power-bounded if
and only if `t n * x` lies in `A₀` for every `n`. -/
theorem isPowerBounded_iff_forall_mul_mem_range [IsLocalization.Away (t 0) A] (hp : 1 < p)
    (ht : ∀ n, t (n + 1) ^ p = t n) (h0 : t 0 ∈ A₀⁰)
    (hker : ∀ z, t 0 ∣ z ^ p → ∀ n, t 1 ∣ t n * z) {x : A} :
    IsPowerBounded x ↔ ∀ n, algebraMap A₀ A (t n) * x ∈ (algebraMap A₀ A).range := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ (isBounded_rootSaturation_of_hasBasis h hp ht).isPowerBounded_of_mem
    (Subalgebra.mem_rootSaturation.mpr fun n ↦ Algebra.mem_bot.mpr (hx n))⟩
  obtain ⟨N, hN⟩ := (isPowerBounded_iff.mp hx).exists_pow_mul_subset
    (isTopologicallyNilpotent_algebraMap_of_hasBasis h)
    (h.mem_of_mem (i := 0) trivial)
  have hpow (m : ℕ) : algebraMap A₀ A (t 0) ^ N * x ^ m ∈
      (⊥ : Subalgebra A₀ A).rootSaturation hp ht := by
    exact ((⊥ : Subalgebra A₀ A).rootSaturation hp ht).range_subset
      (coe_awayNhd_zero.subset (hN (Set.mul_mem_mul rfl ⟨m, rfl⟩)))
  have hmem : x ∈ ((⊥ : Subalgebra A₀ A).rootSaturation hp ht).rootSaturation
      hp ht :=
    Subalgebra.mem_rootSaturation.mpr <| (Subalgebra.isPRootClosed_rootSaturation_bot
      hp ht h0 hker).algebraMap_mul_mem_of_forall_pow_mul_pow_mem hp ht hpow
  rw [Subalgebra.rootSaturation_rootSaturation] at hmem
  exact fun n ↦ Algebra.mem_bot.mp (Subalgebra.mem_rootSaturation.mp hmem n)

end RootSaturation

section Subring

/-! ### A subring `S ⊆ A` with `A = S[1/π]`

For a subring `S` of `A` and `π ∈ S`, the image of `S` in `A` is `S` itself, so the results above
say that `S` is open and bounded in `A`. -/

variable [TopologicalSpace A] {S : Subring A} {ϖ : S}
  (h : (𝓝 (0 : A)).HasBasis (fun _ : ℕ ↦ True) fun n ↦ (awayNhd ϖ A n : Set A))
include h

/-- **A subring `S` is open** in `A` for the topology with basis `ϖⁿ S`. -/
theorem isOpen_subring_of_hasBasis [SeparatelyContinuousAdd A] : IsOpen (S : Set A) := by
  rw [← Subring.range_subtype S]
  exact isOpen_range_algebraMap_of_hasBasis h

/-- **A subring `S` is bounded** in `A` for the topology with basis `ϖⁿ S`. -/
theorem isBounded_subring_of_hasBasis : IsBounded (S : Set A) := by
  rw [← Subring.range_subtype S]
  exact isBounded_range_algebraMap_of_hasBasis h

end Subring

/-- **`A₀[1/π]` is complete** for the `π`-adic topology when `π` is a nonzerodivisor and `A₀` is
`π`-adically precomplete. Here `A` carries any uniform structure compatible with its additive group
whose neighbourhoods of zero have basis `πⁿ A₀`. -/
theorem completeSpace_of_hasBasis [UniformSpace A] [IsUniformAddGroup A]
    (h : (𝓝 (0 : A)).HasBasis (fun _ : ℕ ↦ True) fun n ↦ (awayNhd π A n : Set A)) (hπ : π ∈ A₀⁰)
    [IsPrecomplete (Ideal.span {π}) A₀] : CompleteSpace A := by
  -- A Cauchy sequence eventually stays in a coset of the image of `A₀`, where it is the image of a
  -- `π`-adically Cauchy sequence of `A₀`; the image of its limit, translated back, is a limit of
  -- the sequence.
  have hu := h.uniformity_of_nhds_zero
  have : (𝓤 A).IsCountablyGenerated := hu.isCountablyGenerated
  refine UniformSpace.complete_of_cauchySeq_tendsto fun u hcau ↦ ?_
  -- `u n - u m ∈ πⁱ A₀` for all `n, m ≥ N₀ i`; make the thresholds monotone.
  have hN₀ (i : ℕ) : ∃ N, ∀ n ≥ N, u N - u n ∈ awayNhd π A i := hu.cauchySeq_iff'.mp hcau i trivial
  choose N₀ hN₀ using hN₀
  have hsub {i n m : ℕ} (hn : N₀ i ≤ n) (hm : N₀ i ≤ m) : u n - u m ∈ awayNhd π A i := by
    simpa using sub_mem (hN₀ i m hm) (hN₀ i n hn)
  let N (i : ℕ) : ℕ := (Finset.range (i + 1)).sup N₀
  have hN {i j : ℕ} (hij : i ≤ j) : N₀ i ≤ N j :=
    Finset.le_sup (f := N₀) (Finset.mem_range.mpr (Nat.lt_succ_of_le hij))
  -- Write `u (N i) - u (N 0) = f i` with `f i ∈ A₀`; these are `π`-adically Cauchy.
  have hf (i : ℕ) : ∃ a : A₀, algebraMap A₀ A a = u (N i) - u (N 0) := by
    simpa [mem_awayNhd] using hsub (hN (Nat.zero_le i)) (hN le_rfl)
  choose f hf using hf
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := Ideal.span {π}) inferInstance (f := f)
    fun {i j} hij ↦ by
      rw [sModEq_iff_algebraMap_sub_mem_awayNhd (A := A) hπ, map_sub, hf, hf,
        sub_sub_sub_cancel_right]
      exact hsub (hN le_rfl) (hN hij)
  refine ⟨u (N 0) + algebraMap A₀ A L,
    tendsto_sub_nhds_zero_iff.mp (h.tendsto_right_iff.mpr fun i _ ↦ ?_)⟩
  filter_upwards [eventually_ge_atTop (N₀ i)] with n hn
  have hfL : algebraMap A₀ A (f i - L) ∈ awayNhd π A i :=
    (sModEq_iff_algebraMap_sub_mem_awayNhd hπ).mp (hL i)
  have hdecomp : u n - (u (N 0) + algebraMap A₀ A L) =
      (u n - u (N i)) + algebraMap A₀ A (f i - L) := by
    rw [map_sub, hf]
    ring
  rw [hdecomp]
  exact add_mem (hsub hn (hN le_rfl)) hfL

end TauCeti.Huber
