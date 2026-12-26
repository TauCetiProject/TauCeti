/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization

/-!
# Coefficients, lifts and kernels for homogeneous localizations

For a graded ring `A`, an element `f : A` and a ring homomorphism `φ : A →+* R` with `φ f` a unit,
`HomogeneousLocalization.Away.lift 𝒜 φ hf` is the ring homomorphism `A_{(f)} →+* R` sending
`a / fⁿ` to `φ a / (φ f)ⁿ`: the restriction to the degree-zero part `A_{(f)}` of the lift
`A_f →+* R` of `φ`. Geometrically, when `A` is `ℕ`-graded and `f` is homogeneous of positive
degree, `Spec A_{(f)}` is the standard affine chart `D₊(f)` of `Proj A`, and `Spec` of `lift` is
the morphism `Spec R ⟶ D₊(f) ⊆ Proj A` given by the "homogeneous coordinates" `φ`.

For a graded algebra over a coefficient ring, homogeneous localization inherits the
coefficient algebra structure, and fractions with a fixed homogeneous denominator depend
linearly on their numerator. This permits scalar extension of the homogeneous affine charts.

For a graded ring homomorphism `F` and an element `s` homogeneous of degree `d`, the kernel of
the induced map `A_{(s)} →+* B_{(F s)}` consists of the fractions `x / sⁿ` with `n > 0`,
`x` of degree `n • d` and `F x = 0`.
Indeed, if `F x / (F s)ⁿ` vanishes, some power `(F s)ᵏ` kills `F x`. Multiplying numerator and
denominator of `x / sⁿ` by `sᵏ⁺¹` gives such a representative even when `n = k = 0`.

The file also records that the restriction map `A_{(f)} →+* A_{(fg)}` is injective when `g` is a
nonzerodivisor of `A`, and that a homogeneous localization is reduced whenever the corresponding
localization is.

## Main definitions

* `HomogeneousLocalization.Away.mkLinearMap`: the linear numerator map for a fixed denominator.
* `HomogeneousLocalization.Away.promoteNumerator`: raising a numerator to a larger power of the
  denominator.
* `HomogeneousLocalization.Away.lift`: the ring homomorphism `A_{(f)} →+* R` induced by `φ`.
* `HomogeneousLocalization.Away.equivOfEq`: the identification `A_{(f)} ≃ₐ[R] A_{(g)}` along an
  equation `f = g`.

## Main results

* `HomogeneousLocalization.Away.mk_self`: the homogeneous fraction `f / f` is one.
* `HomogeneousLocalization.Away.mk_mul_pow_cancel`: multiplying numerator and denominator of a
  homogeneous fraction `a / fⁿ` by `fᵏ` does not change it.
* `HomogeneousLocalization.Away.mk_eq_zero_iff` characterizes vanishing of a homogeneous
  fraction `x / sⁿ` by the existence of a power of `s` annihilating `x`.
* `HomogeneousLocalization.Away.lift_mk`: `lift` sends `a / fⁿ` to `φ a * ((φ f)ⁿ)⁻¹`.
* `HomogeneousLocalization.Away.lift_algebraMap`: `lift` restricts to `φ` on the degree-zero
  part `𝒜 0`.
* `HomogeneousLocalization.Away.lift_comp_awayMap`: `lift` is compatible with the restriction
  `awayMap` from `A_{(f)}` to `A_{(fg)}`.
* `HomogeneousLocalization.val_map`, `HomogeneousLocalization.Away.val_map`: the maps induced by a
  graded ring homomorphism restrict the ordinary localization maps.
* `HomogeneousLocalization.Away.lift_comp_map`: `lift` is compatible with the map induced by a
  graded ring homomorphism.
* `HomogeneousLocalization.Away.mem_ker_map_iff` describes the kernel of
  `Away.map F s` for homogeneous `s` by representatives `x / sⁿ` with `n > 0` and `F x = 0`.
* `HomogeneousLocalization.Away.ker_map_le_ker_iff` says that a ring homomorphism
  kills this kernel exactly when it kills each such representative.
* `HomogeneousLocalization.Away.map_surjective`: a surjective graded ring homomorphism induces
  surjections of homogeneous localizations at homogeneous elements.
* `HomogeneousLocalization.Away.map_surjective_of_grade_subset_range`: for `ℕ`-graded rings,
  surjectivity onto the elements of positive degree suffices at homogeneous elements of positive
  degree.
* `HomogeneousLocalization.Away.lift_eq_of_forall_mem`: rescaling the homogeneous coordinates,
  so that `ψ a = cⁿ φ a` on the degree-`n` part, does not change `lift`.
* `HomogeneousLocalization.awayMap_injective`: the restriction `awayMap` from `A_{(f)}` to
  `A_{(fg)}` is injective when `g` is a nonzerodivisor of `A`.
* `HomogeneousLocalization.awayMap_pow_bijective`: the restriction `awayMap` from `A_{(f)}` to
  `A_{(fᵃ⁺¹)}` is an isomorphism.
* `HomogeneousLocalization.isReduced`: a homogeneous localization is reduced whenever the
  corresponding localization is, in particular for any reduced graded ring.
* `HomogeneousLocalization.isField_nonZeroDivisors`: the degree-zero part of the fraction field of
  a graded domain is a field.
* `HomogeneousLocalization.awayMap_algebraMap`: the restriction `awayMap` respects the
  coefficients of a graded algebra.
* `HomogeneousLocalization.Away.algHom_ext`: algebra homomorphisms out of `A_{(f)}` are
  determined by their values on the homogeneous fractions `a / fⁿ`.
* `HomogeneousLocalization.Away.mkLinearMap_promoteNumerator`: multiplying numerator and
  denominator by the same power of `f` preserves the fraction given by the linear numerator map.

## Provenance

`HomogeneousLocalization.isReduced` is adapted from AINTLIB (`github.com/CBirkbeck/AINTLIB`,
Apache-2.0) at commit `c3415f32a313e19ace43e05479aeaa0d56ca287a`, file
`projects/ModularCurves/ModularCurves/ForMathlib/ProjIntegral.lean`, declaration
`AlgebraicGeometry.Proj.isReduced_away`, which treats `Away 𝒜 f` for an `ℕ`-graded domain; here
the localization is at any submonoid and only its reducedness is assumed.
-/

public section

namespace HomogeneousLocalization

variable {ι A B R σ τ : Type*} [CommRing A] [CommRing B] [CommRing R] [SetLike σ A]
  [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B] [AddCommMonoid ι] [DecidableEq ι]
  {𝒜 : ι → σ} {ℬ : ι → τ} [GradedRing 𝒜] [GradedRing ℬ]

/-- The homogeneous fraction `f / f` is one. -/
@[simp]
theorem Away.mk_self {f : A} {d : ι} (hf : f ∈ 𝒜 d) (h : f ∈ 𝒜 (1 • d)) :
    Away.mk 𝒜 hf 1 f h = 1 := by
  apply val_injective
  rw [Away.val_mk, val_one]
  simpa only [pow_one] using Localization.mk_self (⟨f ^ 1, 1, rfl⟩ : Submonoid.powers f)

/-- Multiplying the numerator and the denominator of a homogeneous fraction `a / fⁿ` by `fᵏ` does
not change it. -/
theorem Away.mk_mul_pow_cancel {f : A} {d : ι} (hf : f ∈ 𝒜 d) (n k : ℕ) {a : A}
    (ha : a ∈ 𝒜 (n • d)) (hak : a * f ^ k ∈ 𝒜 ((n + k) • d)) :
    Away.mk 𝒜 hf (n + k) (a * f ^ k) hak = Away.mk 𝒜 hf n a ha := by
  apply val_injective
  have hden : (⟨f ^ (n + k), n + k, rfl⟩ : Submonoid.powers f) =
      ⟨f ^ n, n, rfl⟩ * ⟨f ^ k, k, rfl⟩ :=
    Subtype.ext (pow_add f n k)
  rw [Away.val_mk, Away.val_mk, Localization.mk_eq_mk'_apply, Localization.mk_eq_mk'_apply, hden]
  exact IsLocalization.mk'_cancel (S := Localization (Submonoid.powers f)) a _ _

/-- A homogeneous fraction `x / sⁿ` vanishes exactly when some power of `s` annihilates `x`. -/
theorem Away.mk_eq_zero_iff {s : A} {d : ι} (hs : s ∈ 𝒜 d) {n : ℕ} {x : A}
    (hx : x ∈ 𝒜 (n • d)) :
    Away.mk 𝒜 hs n x hx = 0 ↔ ∃ k : ℕ, s ^ k * x = 0 := by
  rw [ext_iff_val, Away.val_mk, val_zero]
  simp [Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff, Submonoid.mem_powers_iff]

variable (𝒜) in
/-- The ring homomorphism `A_{(f)} →+* R`, `a / fⁿ ↦ φ a / (φ f)ⁿ`, induced by a ring
homomorphism `φ : A →+* R` inverting `f`: the restriction of the lift `A_f →+* R` of `φ` to the
degree-zero part `A_{(f)}` of the localization. -/
noncomputable def Away.lift (φ : A →+* R) {f : A} (hf : IsUnit (φ f)) : Away 𝒜 f →+* R :=
  (IsLocalization.Away.lift f hf).comp (algebraMap (Away 𝒜 f) (Localization.Away f))

private theorem Away.lift_apply (φ : A →+* R) {f : A} (hf : IsUnit (φ f)) (z : Away 𝒜 f) :
    Away.lift 𝒜 φ hf z = IsLocalization.Away.lift f hf z.val :=
  (rfl)

/-- `Away.lift` sends `a / fⁿ` to `φ a / (φ f)ⁿ`. -/
@[simp]
theorem Away.lift_mk (φ : A →+* R) {f : A} (hf : IsUnit (φ f)) {d : ι} (hfd : f ∈ 𝒜 d) (n : ℕ)
    (a : A) (ha : a ∈ 𝒜 (n • d)) :
    Away.lift 𝒜 φ hf (Away.mk 𝒜 hfd n a ha) = φ a * ↑(hf.unit ^ n)⁻¹ := by
  have hfn : φ (f ^ n) = ↑(hf.unit ^ n) := by
    rw [map_pow, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
  rw [Away.lift_apply, Away.val_mk, Localization.mk_eq_mk', IsLocalization.Away.lift,
    IsLocalization.lift_mk'_spec, mul_left_comm, hfn, Units.mul_inv, mul_one]

/-- `Away.lift` restricts to `φ` on the degree-zero part `𝒜 0`. -/
@[simp]
theorem Away.lift_algebraMap (φ : A →+* R) {f : A} (hf : IsUnit (φ f)) (a : 𝒜 0) :
    Away.lift 𝒜 φ hf (algebraMap (𝒜 0) (Away 𝒜 f) a) = φ a := by
  rw [Away.lift_apply, ← algebraMap_apply, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply (𝒜 0) A, IsLocalization.Away.lift_eq,
    SetLike.GradeZero.algebraMap_apply]

/-- Changing the value ring of homogeneous coordinates commutes with the chart lift. -/
@[simp]
theorem _root_.RingHom.comp_homogeneousLocalizationAwayLift {S : Type*} [CommRing S]
    (ψ : R →+* S) (φ : A →+* R)
    {f : A} (hf : IsUnit (φ f)) :
    ψ.comp (Away.lift 𝒜 φ hf) = Away.lift 𝒜 (ψ.comp φ) (hf.map ψ) := by
  unfold Away.lift
  rw [← RingHom.comp_assoc]
  congr 1
  apply IsLocalization.ringHom_ext (Submonoid.powers f)
  ext a
  simp [IsLocalization.Away.lift_eq]

/-- `Away.lift` is compatible with the restriction `awayMap : A_{(f)} →+* A_{(fg)}`. -/
theorem Away.lift_comp_awayMap (φ : A →+* R) {e : ι} {f g x : A} (hg : g ∈ 𝒜 e)
    (hx : x = f * g) (hφx : IsUnit (φ x)) (hφf : IsUnit (φ f)) :
    (Away.lift 𝒜 φ hφx).comp (awayMap 𝒜 hg hx) = Away.lift 𝒜 φ hφf := by
  ext z
  rw [RingHom.comp_apply, Away.lift_apply, Away.lift_apply, val_awayMap, ← RingHom.comp_apply]
  congr 1
  refine IsLocalization.ringHom_ext (Submonoid.powers f) (RingHom.ext fun a ↦ ?_)
  simp [IsLocalization.Away.lift_eq]

/-- The homogeneous localization map is the restriction of the ordinary localization map. -/
@[simp]
theorem val_map (g : 𝒜 →+*ᵍ ℬ) {P : Submonoid A} {Q : Submonoid B} (h : P ≤ Q.comap g)
    (z : HomogeneousLocalization 𝒜 P) :
    (map g h z).val = IsLocalization.map (Localization Q) g.toRingHom h z.val := by
  obtain ⟨c, rfl⟩ := mk_surjective z
  simp only [HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk,
    Localization.mk_eq_mk']
  exact (IsLocalization.map_mk' (S := Localization P) (Q := Localization Q) (g := g.toRingHom)
    (M := P) (T := Q) h (c.num : A) ⟨c.den, c.den_mem⟩).symm

/-- The map `A_{(s)} →+* B_{(F s)}` induced by a graded ring homomorphism `F` is the restriction
of the ordinary localization map `A_s →+* B_{F s}`. -/
@[simp]
theorem Away.val_map (F : 𝒜 →+*ᵍ ℬ) (s : A) (z : Away 𝒜 s) :
    (Away.map F s z).val = Localization.awayMap F.toRingHom s z.val :=
  -- `Away.map` and `Localization.awayMap` are by definition `map` and `IsLocalization.map`
  HomogeneousLocalization.val_map F _ z

/-- `Away.lift` is compatible with the map `A_{(s)} →+* B_{(F s)}` induced by a graded ring
homomorphism `F`. -/
@[simp]
theorem Away.lift_comp_map (φ : B →+* R) (F : 𝒜 →+*ᵍ ℬ) {s : A} (hs : IsUnit (φ (F s))) :
    (Away.lift ℬ φ hs).comp (Away.map F s) = Away.lift 𝒜 (φ.comp F.toRingHom) (f := s) hs := by
  ext z
  rw [RingHom.comp_apply, Away.lift_apply, Away.lift_apply, Away.val_map, ← RingHom.comp_apply]
  congr 1
  refine IsLocalization.ringHom_ext (Submonoid.powers s) (RingHom.ext fun a ↦ ?_)
  simp [IsLocalization.Away.lift_eq, IsLocalization.Away.map]

/-- For `s` homogeneous of degree `d`, an element belongs to the kernel of `Away.map φ s`
exactly when it has a representative `x / sⁿ` with `n > 0`, `x` of degree `n • d` and `φ x = 0`. -/
theorem Away.mem_ker_map_iff (φ : 𝒜 →+*ᵍ ℬ) {s : A} {d : ι} (hs : s ∈ 𝒜 d) {z : Away 𝒜 s} :
    z ∈ RingHom.ker (Away.map φ s) ↔
      ∃ n : ℕ, 0 < n ∧ ∃ (x : A) (hx : x ∈ 𝒜 (n • d)), φ x = 0 ∧ z = Away.mk 𝒜 hs n x hx := by
  constructor
  · intro hz
    obtain ⟨n, x, hx, rfl⟩ := Away.mk_surjective 𝒜 hs z
    rw [RingHom.mem_ker, Away.map_mk, Away.mk_eq_zero_iff] at hz
    obtain ⟨k, hk⟩ := hz
    -- The extra factor of s makes the exponent positive even when n = k = 0.
    have hx' : x * s ^ (k + 1) ∈ 𝒜 ((n + (k + 1)) • d) := by
      rw [add_nsmul]
      exact SetLike.mul_mem_graded hx (SetLike.pow_mem_graded _ hs)
    refine ⟨_, Nat.add_pos_right n (Nat.succ_pos k), _, hx', ?_,
      (Away.mk_mul_pow_cancel hs n (k + 1) hx hx').symm⟩
    rw [map_mul, map_pow, mul_comm]
    exact pow_mul_eq_zero_of_le (Nat.le_succ k) hk
  · rintro ⟨n, _, x, hx, hφ, rfl⟩
    simp [Away.mk_eq_zero_iff, hφ]

/-- For `s` homogeneous of degree `d`, the kernel of `Away.map φ s` lies in the kernel of `g`
exactly when `g` kills every fraction `x / sⁿ` with `n > 0`, `x` of degree `n • d` and `φ x = 0`. -/
theorem Away.ker_map_le_ker_iff {D : Type*} [Semiring D] (φ : 𝒜 →+*ᵍ ℬ) {s : A} {d : ι}
    (hs : s ∈ 𝒜 d) (g : Away 𝒜 s →+* D) :
    RingHom.ker (Away.map φ s) ≤ RingHom.ker g ↔
      ∀ (n : ℕ), 0 < n → ∀ (x : A) (hx : x ∈ 𝒜 (n • d)),
        φ x = 0 → g (Away.mk 𝒜 hs n x hx) = 0 := by
  constructor
  · intro h n hn x hx hφ
    exact RingHom.mem_ker.mp (h ((Away.mem_ker_map_iff φ hs).mpr ⟨n, hn, x, hx, hφ, rfl⟩))
  · intro h z hz
    obtain ⟨n, hn, x, hx, hφ, rfl⟩ := (Away.mem_ker_map_iff φ hs).mp hz
    exact RingHom.mem_ker.mpr (h n hn x hx hφ)

/-- A surjective graded ring homomorphism `F` induces a surjection `A_{(s)} →+* B_{(F s)}` for
every homogeneous `s`: a fraction `b / F(s)ⁿ` with `b` of degree `n • d` is the image of
`a / sⁿ`, where `a` is the degree-`n • d` component of any preimage of `b`. -/
theorem Away.map_surjective {F : 𝒜 →+*ᵍ ℬ} (hF : Function.Surjective F) {s : A} {d : ι}
    (hs : s ∈ 𝒜 d) : Function.Surjective (Away.map F s) := by
  intro z
  obtain ⟨n, b, hb, rfl⟩ := Away.mk_surjective ℬ (Graded.map_mem F hs) z
  obtain ⟨a, rfl⟩ := hF b
  refine ⟨Away.mk 𝒜 hs n (DirectSum.decompose 𝒜 a (n • d)) (SetLike.coe_mem _), ?_⟩
  rw [Away.map_mk]
  congr 1
  rw [GradedRingHom.map_directSumDecompose, DirectSum.decompose_of_mem_same ℬ hb]

/-- A graded ring homomorphism `F` of `ℕ`-graded rings whose image contains every homogeneous
element of positive degree induces a surjection `A_{(s)} →+* B_{(F s)}` for every `s` homogeneous
of positive degree. The degree-zero part of `B` need not lie in the image: a fraction
`b / F(s)ⁿ` is also `b F(s) / F(s)ⁿ⁺¹`, whose numerator has positive degree. -/
theorem Away.map_surjective_of_grade_subset_range {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜]
    [GradedRing ℬ] {F : 𝒜 →+*ᵍ ℬ} (hF : ∀ i, 0 < i → (ℬ i : Set B) ⊆ Set.range F) {s : A}
    {d : ℕ} (hs : s ∈ 𝒜 d) (hd : 0 < d) : Function.Surjective (Away.map F s) := by
  intro z
  obtain ⟨n, b, hb, rfl⟩ := Away.mk_surjective ℬ (Graded.map_mem F hs) z
  have hb' : b * F s ∈ ℬ ((n + 1) • d) := by
    rw [succ_nsmul]
    exact SetLike.mul_mem_graded hb (Graded.map_mem F hs)
  obtain ⟨a, ha⟩ := hF _ (by rw [smul_eq_mul]; positivity) hb'
  -- `b / F(s)ⁿ = b F(s) / F(s)ⁿ⁺¹`
  have hz : Away.mk ℬ (Graded.map_mem F hs) n b hb =
      Away.mk ℬ (Graded.map_mem F hs) (n + 1) (b * F s) hb' := by
    simpa only [pow_one] using
      (Away.mk_mul_pow_cancel (Graded.map_mem F hs) n 1 hb (by rwa [pow_one])).symm
  refine ⟨Away.mk 𝒜 hs (n + 1) (DirectSum.decompose 𝒜 a ((n + 1) • d)) (SetLike.coe_mem _), ?_⟩
  rw [hz, Away.map_mk]
  congr 1
  rw [GradedRingHom.map_directSumDecompose, ha, DirectSum.decompose_of_mem_same ℬ hb']

/-- Rescaling homogeneous coordinates does not change `Away.lift`: if `ψ a = cⁿ φ a` for every
`a` of degree `n`, then `φ` and `ψ` induce the same homomorphism `A_{(f)} →+* R`. -/
theorem Away.lift_eq_of_forall_mem {𝒜 : ℕ → σ} [GradedRing 𝒜] (φ ψ : A →+* R) (c : Rˣ)
    (h : ∀ n, ∀ a ∈ 𝒜 n, ψ a = c ^ n * φ a) {f : A} {d : ℕ} (hfd : f ∈ 𝒜 d)
    (hψ : IsUnit (ψ f)) (hφ : IsUnit (φ f)) :
    Away.lift 𝒜 ψ hψ = Away.lift 𝒜 φ hφ := by
  ext z
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hfd z
  rw [Away.lift_mk, Away.lift_mk, Units.eq_mul_inv_iff_mul_eq, mul_assoc, mul_left_comm,
    Units.inv_mul_eq_iff_eq_mul]
  simp only [Units.val_pow_eq_pow_val, IsUnit.unit_spec, h _ _ ha, h _ _ hfd, smul_eq_mul]
  ring

/-- The restriction `awayMap : A_{(f)} →+* A_{(fg)}`, `a / fⁿ ↦ a gⁿ / (fg)ⁿ`, is injective when
`g` is a nonzerodivisor of `A`. -/
theorem awayMap_injective {e : ι} {f g x : A} (hg : g ∈ 𝒜 e) (hx : x = f * g)
    (h : g ∈ nonZeroDivisors A) : Function.Injective (awayMap 𝒜 hg hx) := by
  intro z w hzw
  rw [ext_iff_val, val_awayMap, val_awayMap] at hzw
  -- `awayMap` restricts `A_f →+* A_{fg}`, which is injective if it kills no nonzero `a / 1`
  refine val_injective _ <| IsLocalization.injective_of_map_algebraMap_zero (M := .powers f) _ _
    (fun a ha ↦ ?_) hzw
  -- the image of `a / 1` in `A_{fg}` vanishes, so `(fg)ᵏ a = 0` for some `k`
  rw [IsLocalization.Away.lift_eq] at ha
  obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq x (ha.trans (map_zero _).symm)
  -- as `g` is a nonzerodivisor, `fᵏ a = 0`, so `a / 1` vanishes in `A_f`
  rw [mul_zero, hx, mul_pow, mul_right_comm,
    mul_right_mem_nonZeroDivisors_eq_zero_iff (pow_mem h k)] at hk
  exact (IsLocalization.map_eq_zero_iff (.powers f) _ a).mpr
    ⟨⟨f ^ k, pow_mem (Submonoid.mem_powers f) k⟩, hk⟩

/-- The restriction `awayMap : A_{(f)} →+* A_{(fᵃ⁺¹)}` is an isomorphism: `f` and its positive
powers have the same homogeneous localization. -/
theorem awayMap_pow_bijective {f : A} {d : ι} (hf : f ∈ 𝒜 d) (a : ℕ) :
    Function.Bijective (awayMap 𝒜 (SetLike.pow_mem_graded a hf) (pow_succ' f a)) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_
    obtain ⟨n, x, hx, rfl⟩ := Away.mk_surjective 𝒜 hf z
    rw [awayMap_mk, Away.mk_eq_zero_iff] at hz
    obtain ⟨k, hk⟩ := hz
    refine (Away.mk_eq_zero_iff hf hx).mpr ⟨(a + 1) * k + a * n, ?_⟩
    rw [← hk]
    ring
  · intro z
    obtain ⟨n, x, hx, rfl⟩ := Away.mk_surjective 𝒜 (SetLike.pow_mem_graded (a + 1) hf) z
    -- `x / (fᵃ⁺¹)ⁿ` is the image of `x / f⁽ᵃ⁺¹⁾ⁿ`
    refine ⟨Away.mk 𝒜 hf (n * (a + 1)) x (by rwa [mul_smul]), val_injective _ ?_⟩
    rw [awayMap_mk, Away.val_mk, Away.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul]
    ring

variable (𝒜) in
/-- A homogeneous localization at `x` is reduced whenever the localization at `x` is reduced; in
particular, it is reduced whenever the graded ring is. -/
instance isReduced (x : Submonoid A) [IsReduced (Localization x)] :
    IsReduced (HomogeneousLocalization 𝒜 x) :=
  isReduced_of_injective (algebraMap _ (Localization x)) (val_injective x)

variable (𝒜) in
/-- The degree-zero part of the fraction field of a graded domain is a field: the homogeneous
localization at the nonzero elements, whose elements are the fractions `a / b` with `a` and `b`
homogeneous of the same degree and `b ≠ 0`. The inverse of `a / b` with `a ≠ 0` is `b / a`. -/
theorem isField_nonZeroDivisors [IsDomain A] :
    IsField (HomogeneousLocalization 𝒜 (nonZeroDivisors A)) where
  exists_pair_ne := ⟨0, 1, fun h ↦ (zero_ne_one : (0 : FractionRing A) ≠ 1) (by
    simpa using congrArg val h)⟩
  mul_comm := mul_comm
  mul_inv_cancel := by
    intro f hf
    obtain ⟨⟨d, a, b, hb⟩, rfl⟩ := mk_surjective f
    have ha : (a : A) ∈ nonZeroDivisors A :=
      mem_nonZeroDivisors_of_ne_zero fun h ↦ hf (mk_eq_zero_of_num _ (Subtype.ext h))
    refine ⟨mk ⟨d, b, a, ha⟩, val_injective _ ?_⟩
    rw [val_mul, val_mk, val_mk, val_one, Localization.mk_mul]
    rw [show (a : A) * b = ((⟨b, hb⟩ * ⟨a, ha⟩ : nonZeroDivisors A) : A) from mul_comm _ _]
    exact Localization.mk_self _

variable (𝒜) in
/-- The degree-zero coefficient map sends `a` to the ordinary fraction `a/1`. -/
@[simp]
theorem val_fromZeroRingHom (P : Submonoid A) (a : 𝒜 0) :
    (fromZeroRingHom 𝒜 P a).val = algebraMap A (Localization P) a := by
  rw [← algebraMap_eq, ← algebraMap_apply, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply (𝒜 0) A, SetLike.GradeZero.algebraMap_apply]

variable {ι R A : Type*} [AddCommMonoid ι] [DecidableEq ι]
  [CommRing R] [CommRing A] [Algebra R A]
  (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜] (P : Submonoid A)

/-- Homogeneous localization of a graded algebra is an algebra over its coefficient ring. -/
instance algebra : Algebra R (HomogeneousLocalization 𝒜 P) where
  algebraMap := (fromZeroRingHom 𝒜 P).comp (algebraMap R (𝒜 0))
  commutes' _ _ := mul_comm _ _
  smul_def' r z := by
    apply val_injective P
    simp only [val_smul, Algebra.smul_def, val_mul, RingHom.comp_apply,
      val_fromZeroRingHom, SetLike.GradeZero.coe_algebraMap]
    rw [← IsScalarTower.algebraMap_apply R A (Localization P)]

/-- The coefficient map is the composite through the degree-zero part. -/
theorem algebraMap_eq_comp :
    algebraMap R (HomogeneousLocalization 𝒜 P) =
      (fromZeroRingHom 𝒜 P).comp (algebraMap R (𝒜 0)) := (rfl)

/-- Forgetting homogeneity respects coefficients. -/
@[simp]
theorem val_algebraMap (r : R) :
    (algebraMap R (HomogeneousLocalization 𝒜 P) r).val =
      algebraMap R (Localization P) r := by
  rw [algebraMap_eq_comp, RingHom.comp_apply, val_fromZeroRingHom]
  simp only [SetLike.GradeZero.coe_algebraMap,
    ← IsScalarTower.algebraMap_apply R A (Localization P)]

/-- The coefficient action factors through homogeneous localization into ordinary localization. -/
instance isScalarTower :
    IsScalarTower R (HomogeneousLocalization 𝒜 P) (Localization P) :=
  IsScalarTower.of_algebraMap_eq' (R := R) (S := HomogeneousLocalization 𝒜 P)
    (A := Localization P) (by
    ext r
    exact (val_algebraMap 𝒜 P r).symm)

variable {𝒜}

/-- The restriction `awayMap` from `A_{(f)}` to `A_{(fg)}` respects coefficients. -/
@[simp]
theorem awayMap_algebraMap {e : ι} {f g x : A} (hg : g ∈ 𝒜 e) (hx : x = f * g) (r : R) :
    awayMap 𝒜 hg hx (algebraMap R (Away 𝒜 f) r) = algebraMap R (Away 𝒜 x) r := by
  simp only [algebraMap_eq_comp, RingHom.comp_apply, awayMap_fromZeroRingHom]

/-- A coefficient `r` is the fraction `r / f⁰` with exponent zero. -/
@[simp]
theorem Away.mk_zero_eq_algebraMap {f : A} {d : ι} (hf : f ∈ 𝒜 d) (r : R) :
    Away.mk 𝒜 hf 0 (algebraMap R A r) (by simpa using SetLike.algebraMap_mem_graded 𝒜 r) =
      algebraMap R (Away 𝒜 f) r := by
  apply val_injective
  rw [Away.val_mk, val_algebraMap, IsScalarTower.algebraMap_apply R A (Localization.Away f),
    ← Localization.mk_one_eq_algebraMap]
  exact congrArg _ (Subtype.ext (pow_zero _))

/-- Fractions with a fixed homogeneous denominator depend linearly on the numerator. -/
noncomputable def Away.mkLinearMap {f : A} {d : ι} (hf : f ∈ 𝒜 d) (n : ℕ) :
    𝒜 (n • d) →ₗ[R] Away 𝒜 f where
  toFun a := Away.mk 𝒜 hf n a a.property
  map_add' a b := by
    apply val_injective
    simp only [Away.val_mk, val_add, Submodule.coe_add]
    exact (Localization.add_mk_self _ _ _).symm
  map_smul' r a := by
    apply val_injective
    simp only [Away.val_mk, val_smul, Submodule.coe_smul]
    exact (Localization.smul_mk (S := Submonoid.powers f) r (a : A) _).symm

/-- The linear numerator map forms the homogeneous fraction with the chosen denominator. -/
@[simp]
theorem Away.mkLinearMap_apply {f : A} {d : ι} (hf : f ∈ 𝒜 d) (n : ℕ)
    (a : 𝒜 (n • d)) : Away.mkLinearMap (𝒜 := 𝒜) hf n a = Away.mk 𝒜 hf n a a.property := (rfl)

/-- Two algebra homomorphisms out of `A_{(f)}` agree once they agree on every homogeneous
fraction `a / fⁿ`. -/
theorem Away.algHom_ext {B : Type*} [Semiring B] [Algebra R B] {f : A} {d : ι} (hf : f ∈ 𝒜 d)
    {g₁ g₂ : Away 𝒜 f →ₐ[R] B}
    (h : ∀ (n : ℕ) (a : A) (ha : a ∈ 𝒜 (n • d)),
      g₁ (Away.mk 𝒜 hf n a ha) = g₂ (Away.mk 𝒜 hf n a ha)) :
    g₁ = g₂ :=
  AlgHom.ext fun z ↦ by
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hf z
    exact h n a ha

variable (𝒜) in
/-- Homogeneous localizations away from equal elements agree: the transport of `A_{(f)}` along
an equation `f = g`. -/
def Away.equivOfEq {f g : A} (h : f = g) : Away 𝒜 f ≃ₐ[R] Away 𝒜 g :=
  h ▸ AlgEquiv.refl

/-- Transport along `f = g` keeps the homogeneous fraction `a / fⁿ` unchanged. -/
@[simp]
theorem Away.equivOfEq_mk {f g : A} (h : f = g) {d : ι} (hf : f ∈ 𝒜 d) (n : ℕ) {a : A}
    (ha : a ∈ 𝒜 (n • d)) :
    Away.equivOfEq 𝒜 h (Away.mk 𝒜 hf n a ha) = Away.mk 𝒜 (h ▸ hf) n a ha := by
  subst h
  rfl

/-- The inverse of the transport along `f = g` is the transport along `g = f`. -/
@[simp]
theorem Away.equivOfEq_symm {f g : A} (h : f = g) :
    (Away.equivOfEq 𝒜 h).symm = Away.equivOfEq 𝒜 h.symm := by
  subst h
  rfl

/-- Raise the denominator of a homogeneous fraction without changing the fraction. -/
def Away.promoteNumerator {f : A} {d : ι} (hf : f ∈ 𝒜 d)
    (n N : ℕ) (hnN : n ≤ N) : 𝒜 (n • d) →ₗ[R] 𝒜 (N • d) where
  toFun a := ⟨(a : A) * f ^ (N - n), by
    have h := SetLike.mul_mem_graded a.property (SetLike.pow_mem_graded (N - n) hf)
    convert h using 1
    rw [← add_nsmul, Nat.add_sub_of_le hnN]⟩
  map_add' a b := by
    apply Subtype.ext
    exact add_mul (a : A) b (f ^ (N - n))
  map_smul' r a := by
    apply Subtype.ext
    simp only [Submodule.coe_smul, RingHom.id_apply, Algebra.smul_mul_assoc]

/-- Raising a numerator multiplies it by the added power of the denominator. -/
@[simp]
theorem Away.coe_promoteNumerator {f : A} {d : ι} (hf : f ∈ 𝒜 d)
    (n N : ℕ) (hnN : n ≤ N) (a : 𝒜 (n • d)) :
    (Away.promoteNumerator hf n N hnN a : A) = a * f ^ (N - n) := (rfl)

/-- Raising a numerator and its denominator by the same power does not change a homogeneous
fraction. -/
theorem Away.mkLinearMap_promoteNumerator {f : A} {d : ι} (hf : f ∈ 𝒜 d)
    (n N : ℕ) (hnN : n ≤ N) (a : 𝒜 (n • d)) :
    Away.mkLinearMap hf N (Away.promoteNumerator hf n N hnN a) =
      Away.mkLinearMap hf n a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnN
  simp only [Away.mkLinearMap_apply, Away.coe_promoteNumerator, Nat.add_sub_cancel_left]
  exact Away.mk_mul_pow_cancel hf n k a.property _

end HomogeneousLocalization
