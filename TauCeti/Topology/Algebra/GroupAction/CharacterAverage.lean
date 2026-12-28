/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.TietzeExtension
public import TauCeti.RepresentationTheory.Compact.Averaging
public import TauCeti.Topology.Algebra.GroupAction.Orbit.Trivialization
import Mathlib.Analysis.Complex.Tietze
import TauCeti.Analysis.Fourier.Pontryagin.ClosedSubgroup
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Circle.Normalize
import TauCeti.Topology.TietzeExtension

/-!
# Character averages and local triviality of free torus actions

Let a compact group `T` act continuously on a space `X`. For a character `χ : T → 𝕊¹` and a
function `f : X → ℂ`, the *character average*
`F x = ∫ t, χ(t⁻¹) * f (t • x)`, against normalized Haar measure, is `χ`-equivariant:
`F (g • x) = χ g * F x`. It is continuous when `χ` and `f` are, and `F x = 1` when `f` restricts
to `χ` on the orbit of `x`. Where `F` does not vanish, its phase `F / ‖F‖` is a continuous
`χ`-equivariant map to the circle.

**Orbits with stabilizers.** Let `X` be normal and Hausdorff. A continuous `χ`-equivariant `F`
with `F x₀ ≠ 0` forces `χ` to be trivial on the stabilizer `S` of `x₀`, since
`F x₀ = F (s • x₀) = χ s * F x₀` for `s ∈ S`. Conversely, if `χ` is trivial on `S`, then `χ` is
constant on the cosets `t S`, so `t • x₀ ↦ χ t` is a continuous function on the orbit, which is
closed. Extending it by the Tietze extension theorem and averaging the extension against `χ` gives
such an `F`, with `F x₀ = 1`. Hence the continuous characters of `T` that occur as weights of
equivariant functions not vanishing at `x₀` are exactly those trivial on its stabilizer. By
compactness, a compact set `K` whose points `x` carry characters `χ x` trivial on their stabilizers
is covered by finitely many of the invariant open sets `{F ≠ 0}`, on each of which the phase of `F`
is an equivariant map to the circle of weight `χ x`. For a torus action, choosing at each point
of a compact set without fixed points a nonzero weight trivial on its stabilizer, this is a finite
cover of the set by invariant open sets carrying equivariant circle maps of nonzero weights. Such
covers are where the localization of the equivariant cohomology of a torus action at its fixed
points starts (Atiyah–Bott, §3; Quillen, §§2–4): a first Chern class of weight `χ` vanishes on the
Borel construction of a space with an equivariant circle map of weight `χ`.

When `T` is a torus, given with a continuous isomorphism `T ≃ (ι → 𝕊¹)` for a finite `ι`, and
`X` is normal and Hausdorff, this gives local triviality of the orbit projection near every orbit
with trivial stabilizers.
The orbit of such a point `x₀` is a closed copy of `T`. Extend each coordinate character from it
by the Tietze extension theorem, and average the extension against the same character. The
resulting functions `F_j` are nonzero near `x₀`, and their phases `F_j / |F_j|` assemble to a
continuous equivariant map `u` into `T` on a saturated open neighbourhood of `x₀`. Then
`TauCeti.orbitTrivialization` turns `u` into a principal `T`-bundle chart of `X → X ⧸ T`.
No local compactness of `X` is assumed.

This is the torus case of Gleason's averaging argument for local cross-sections of free actions
of compact Lie groups (A. M. Gleason, *Spaces with a compact Lie group of transformations*,
Proc. Amer. Math. Soc. 1 (1950), 35–43), where matrix coefficients of a faithful representation
are extended from an orbit and averaged; for a torus the coordinate characters suffice.

## Main definitions and results

* `TauCeti.characterAverage`: the character average `x ↦ ∫ t, χ(t⁻¹) * f (t • x)`.
* `TauCeti.characterAverage_smul`, `TauCeti.continuous_characterAverage` and
  `TauCeti.characterAverage_eq_one`: equivariance, continuity and normalization.
* `TauCeti.exists_continuousMap_apply_smul_eq`: a continuous function on a compact group,
  constant on the cosets of the stabilizer of a point, extends from its orbit to the whole normal
  space.
* `TauCeti.nonvanishingSubMulAction`: the invariant set where a function of weight `χ` does not
  vanish.
* `TauCeti.exists_continuousOn_phase_smul_eq_mul`: the phase of a continuous equivariant function
  is a continuous equivariant circle map where the function does not vanish.
* `TauCeti.exists_continuous_smul_eq_mul_ne_zero_iff`: a continuous character is the weight of a
  continuous equivariant function not vanishing at `x₀` exactly when it is trivial on the
  stabilizer of `x₀`.
* `IsCompact.exists_finset_smul_eq_mul_ne_zero`: finitely many such functions have no common zero
  on a compact set.
* `IsCompact.exists_finset_ne_one_smul_eq_mul_ne_zero`: for a compact abelian group moving every
  point of the compact set, the characters can be taken nontrivial.
* `TauCeti.exists_continuousOn_smul_eq_mul_of_stabilizer_eq_bot`: near a point with trivial
  stabilizer, a torus action admits a continuous equivariant map to the torus on a saturated open
  neighbourhood.
* `TauCeti.exists_trivialization_of_stabilizer_eq_bot` and
  `TauCeti.exists_trivialization_of_forall_stabilizer_eq_bot`: the orbit projection of a torus
  action is locally trivial near such points, and everywhere for a free action.

## References

* A. M. Gleason, *Spaces with a compact Lie group of transformations*, Proc. Amer. Math. Soc. 1
  (1950), 35–43.
* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §3.
* D. Quillen, *The spectrum of an equivariant cohomology ring I*, Ann. of Math. 94 (1971),
  549–572, §§2–4.
-/

public section

open Bundle MeasureTheory MulAction Set Topology

namespace TauCeti

section Average

variable {T X : Type*} [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T]
  [MeasurableSpace T] [BorelSpace T] [MulAction T X]

/-- The average of `f` along `T`-orbits, twisted by a character `χ`:
`characterAverage χ f x = ∫ t, χ(t⁻¹) * f (t • x)` against normalized Haar measure on the
compact group `T`. It is `χ`-equivariant (`characterAverage_smul`). -/
noncomputable def characterAverage (χ : T →* Circle) (f : X → ℂ) (x : X) : ℂ :=
  ∫ t, (χ t⁻¹ : ℂ) * f (t • x) ∂haarProb T

/-- The character average is the Haar integral of the twisted function along the orbit. -/
theorem characterAverage_def (χ : T →* Circle) (f : X → ℂ) (x : X) :
    characterAverage χ f x = ∫ t, (χ t⁻¹ : ℂ) * f (t • x) ∂haarProb T :=
  (rfl)

/-- The character average transforms by the character: `F (g • x) = χ g * F x`. -/
@[simp]
theorem characterAverage_smul (χ : T →* Circle) (f : X → ℂ) (g : T) (x : X) :
    characterAverage χ f (g • x) = χ g * characterAverage χ f x := by
  rw [characterAverage_def, characterAverage_def, ← integral_const_mul,
    ← integral_mul_right_eq_self (fun t ↦ (χ g : ℂ) * ((χ t⁻¹ : ℂ) * f (t • x))) g]
  congr 1 with t
  simp [mul_smul, ← mul_assoc]

/-- The character average of `f` is `1` at a point on whose orbit `f` restricts to the
character. -/
theorem characterAverage_eq_one (χ : T →* Circle) {f : X → ℂ} {x : X}
    (hf : ∀ t : T, f (t • x) = χ t) : characterAverage χ f x = 1 := by
  simp [characterAverage_def, hf]

variable [TopologicalSpace X] [ContinuousSMul T X]

/-- The character average of a continuous function by a continuous character is continuous. -/
theorem continuous_characterAverage {χ : T →* Circle} (hχ : Continuous χ) {f : X → ℂ}
    (hf : Continuous f) : Continuous (characterAverage χ f) := by
  let k : C(X × T, ℂ) :=
    ⟨fun p ↦ (χ p.2⁻¹ : ℂ) * f (p.2 • p.1), by fun_prop⟩
  have hk : characterAverage χ f = fun x ↦ haarAverage T (𝕜 := ℂ) (k.curry x) :=
    funext fun x ↦ by simp [characterAverage_def, haarAverage_apply, k]
  rw [hk]
  exact (haarAverage T).continuous.comp k.curry.continuous

end Average

section Extension

universe u v

variable {T : Type*} {X : Type u} {Y : Type v} [Group T] [TopologicalSpace T] [CompactSpace T]
  [TopologicalSpace X] [NormalSpace X] [T2Space X] [MulAction T X] [ContinuousSMul T X]
  [TopologicalSpace Y] [TietzeExtension.{u, v} Y]

/-- A continuous function `h` on a compact group which is constant on the cosets `t S` of the
stabilizer `S` of `x₀` extends from the orbit of `x₀` to the whole normal Hausdorff space:
`f (t • x₀) = h t`. -/
theorem exists_continuousMap_apply_smul_eq {x₀ : X} (h : C(T, Y))
    (hh : ∀ t, ∀ s ∈ stabilizer T x₀, h (t * s) = h t) :
    ∃ f : C(X, Y), ∀ t : T, f (t • x₀) = h t := by
  -- `h` is constant on the fibres `t S` of the orbit map.
  obtain ⟨f, hf⟩ := (ContinuousMap.exists_comp_eq_iff_factorsThrough
    (p := ⟨fun t : T ↦ t • x₀, by fun_prop⟩) (f := h)).2 fun a b hab ↦ by
      have hs : b⁻¹ * a ∈ stabilizer T x₀ := by
        rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
        simpa only [ContinuousMap.coe_mk] using hab
      simpa using hh b _ hs
  exact ⟨f, fun t ↦ by
    simpa only [ContinuousMap.comp_apply, ContinuousMap.coe_mk] using DFunLike.congr_fun hf t⟩

end Extension

section Nonvanishing

variable {T X : Type*} [Monoid T] [MulAction T X] {χ : T →* Circle} {F : X → ℂ}

/-- The invariant set `{F ≠ 0}` of a function `F : X → ℂ` of weight `χ`, that is
`F (g • x) = χ g * F x`, as a `SubMulAction`. -/
def nonvanishingSubMulAction (hFχ : ∀ (g : T) (x : X), F (g • x) = χ g * F x) :
    SubMulAction T X where
  carrier := {x | F x ≠ 0}
  smul_mem' g x hx := by simpa [hFχ] using hx

@[simp]
theorem mem_nonvanishingSubMulAction (hFχ : ∀ (g : T) (x : X), F (g • x) = χ g * F x) {x : X} :
    x ∈ nonvanishingSubMulAction hFχ ↔ F x ≠ 0 :=
  Iff.rfl

@[simp]
theorem coe_nonvanishingSubMulAction (hFχ : ∀ (g : T) (x : X), F (g • x) = χ g * F x) :
    (nonvanishingSubMulAction hFχ : Set X) = {x | F x ≠ 0} :=
  Set.ext fun _ ↦ mem_nonvanishingSubMulAction hFχ

end Nonvanishing

section Phase

variable {T X : Type*} [Monoid T] [MulAction T X] [TopologicalSpace X]

/-- The phase `F / ‖F‖` of a continuous `χ`-equivariant function `F : X → ℂ` is a circle-valued
map which is continuous and `χ`-equivariant on the set where `F` does not vanish. That set is
open, and invariant by the equivariance of `F`. -/
theorem exists_continuousOn_phase_smul_eq_mul {χ : T →* Circle} {F : X → ℂ} (hF : Continuous F)
    (hFχ : ∀ (g : T) (x : X), F (g • x) = χ g * F x) :
    ∃ u : X → Circle, ContinuousOn u {x | F x ≠ 0} ∧
      (∀ x, F x ≠ 0 → (u x : ℂ) = F x / ‖F x‖) ∧
      ∀ (g : T) (x : X), F x ≠ 0 → u (g • x) = χ g * u x := by
  let w := ContinuousMap.normalizeToCircle
    (⟨fun x : {x | F x ≠ 0} ↦ F x, hF.comp continuous_subtypeVal⟩ : C({x | F x ≠ 0}, ℂ))
    fun x ↦ x.property
  let u (x : X) : Circle := if hx : F x = 0 then 1 else w ⟨x, hx⟩
  have hu_eq (x : X) (hx : F x ≠ 0) : (u x : ℂ) = F x / ‖F x‖ := by
    simp [u, w, hx]
  refine ⟨u, ?_, hu_eq, fun g x hx ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact w.continuous.congr fun x ↦ by simp [u, domRestrict, x.property.out]
  · have hgx : F (g • x) ≠ 0 := by simp [hFχ, hx]
    ext
    rw [hu_eq _ hgx, Circle.coe_mul, hu_eq x hx, hFχ]
    simp only [norm_mul, Circle.norm_coe, one_mul, mul_div_assoc]

end Phase

section Stabilizer

variable {T X : Type*} [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T]
  [TopologicalSpace X] [NormalSpace X] [T2Space X] [MulAction T X] [ContinuousSMul T X]

/-- Let `χ` be a continuous character of a compact group which is trivial on the stabilizer of
`x₀`. Then some continuous function `f` on the whole normal Hausdorff space has character average
`1` at `x₀`. -/
theorem exists_continuousMap_characterAverage_eq_one [MeasurableSpace T] [BorelSpace T]
    {χ : T →* Circle} (hχ : Continuous χ) {x₀ : X} (hx₀ : ∀ s ∈ stabilizer T x₀, χ s = 1) :
    ∃ f : C(X, ℂ), characterAverage χ f x₀ = 1 := by
  obtain ⟨f, hf⟩ := exists_continuousMap_apply_smul_eq (x₀ := x₀)
    ⟨fun t ↦ (χ t : ℂ), continuous_subtypeVal.comp hχ⟩
    fun t s hs ↦ by simp only [ContinuousMap.coe_mk, map_mul, hx₀ s hs, mul_one]
  exact ⟨f, characterAverage_eq_one χ hf⟩

/-- A continuous character `χ` of a compact group is the weight of a continuous equivariant
function `F : X → ℂ`, `F (g • x) = χ g * F x`, which does not vanish at `x₀` exactly when `χ` is
trivial on the stabilizer of `x₀`. -/
theorem exists_continuous_smul_eq_mul_ne_zero_iff {χ : T →* Circle} (hχ : Continuous χ)
    {x₀ : X} :
    (∃ F : X → ℂ, Continuous F ∧ (∀ (g : T) (x : X), F (g • x) = χ g * F x) ∧ F x₀ ≠ 0) ↔
      ∀ s ∈ stabilizer T x₀, χ s = 1 := by
  refine ⟨fun ⟨F, _, hF, hF₀⟩ s hs ↦ ?_, fun hx₀ ↦ ?_⟩
  · have h := hF s x₀
    rw [mem_stabilizer_iff.1 hs, eq_comm, mul_eq_right₀ hF₀] at h
    exact Circle.ext (by simpa using h)
  · borelize T
    obtain ⟨f, hf⟩ := exists_continuousMap_characterAverage_eq_one hχ hx₀
    exact ⟨characterAverage χ f, continuous_characterAverage hχ f.continuous,
      characterAverage_smul χ f, by simp [hf]⟩

/-- **Finite covers by weight functions.** Let `K` be a compact subset of a normal Hausdorff
space with a continuous action of a compact group, and attach to each point `x ∈ K` a continuous
character `χ x` trivial on the stabilizer of `x`. Then there are finitely many points `x ∈ s`
of `K` and continuous `χ x`-equivariant functions `F x : X → ℂ` which have no common zero on
`K`. The sets where the `F x` do not vanish are invariant open sets covering `K`, and on each
of them the phase of `F x` is an equivariant map to the circle
(`TauCeti.exists_continuousOn_phase_smul_eq_mul`). -/
theorem _root_.IsCompact.exists_finset_smul_eq_mul_ne_zero {K : Set X} (hK : IsCompact K)
    {χ : X → T →* Circle} (hχ : ∀ x ∈ K, Continuous (χ x))
    (hχK : ∀ x ∈ K, ∀ s ∈ stabilizer T x, χ x s = 1) :
    ∃ (s : Finset X) (F : X → C(X, ℂ)), ↑s ⊆ K ∧
      (∀ x ∈ s, ∀ (g : T) (y : X), F x (g • y) = χ x g * F x y) ∧
      ∀ y ∈ K, ∃ x ∈ s, F x y ≠ 0 := by
  have hF (x : X) : ∃ F : C(X, ℂ),
      x ∈ K → (∀ (g : T) (y : X), F (g • y) = χ x g * F y) ∧ F x ≠ 0 := by
    by_cases hx : x ∈ K
    · obtain ⟨F, hFc, hF, hF₀⟩ :=
        (exists_continuous_smul_eq_mul_ne_zero_iff (hχ x hx)).2 (hχK x hx)
      exact ⟨⟨F, hFc⟩, fun _ ↦ ⟨hF, hF₀⟩⟩
    · exact ⟨0, fun h ↦ (hx h).elim⟩
  choose F hF using hF
  obtain ⟨s, hsK, hKs⟩ := hK.elim_nhds_subcover (fun x ↦ {y | F x y ≠ 0}) fun x hx ↦
    (isOpen_ne_fun (F x).continuous continuous_const).mem_nhds (hF x hx).2
  refine ⟨s, F, hsK, fun x hx ↦ (hF x (hsK x hx)).1, fun y hy ↦ ?_⟩
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (hKs hy)
  exact ⟨x, hx, hxy⟩

/-- **Finite covers by functions of nontrivial weights.** Let a compact abelian group `A` act
continuously on a normal Hausdorff space, and let `K` be a compact set no point of which is fixed
by `A`. Then there are finitely many nontrivial continuous characters `χ x` of `A`, `x ∈ s`, and
continuous functions `F x : X → ℂ` of weights `χ x`, which have no common zero on `K`: the
stabilizer of each point of `K` is a proper closed subgroup, hence is annihilated by a nontrivial
character. -/
theorem _root_.IsCompact.exists_finset_ne_one_smul_eq_mul_ne_zero {A : Type*} [CommGroup A]
    [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [MulAction A X]
    [ContinuousSMul A X] {K : Set X} (hK : IsCompact K) (hKfix : ∀ x ∈ K, ∃ a : A, a • x ≠ x) :
    ∃ (s : Finset X) (χ : X → A →ₜ* Circle) (F : X → C(X, ℂ)), (∀ x ∈ s, χ x ≠ 1) ∧
      (∀ x ∈ s, ∀ (a : A) (y : X), F x (a • y) = χ x a * F x y) ∧
      ∀ y ∈ K, ∃ x ∈ s, F x y ≠ 0 := by
  have hχ (x : X) : ∃ χ : A →ₜ* Circle, x ∈ K → χ ≠ 1 ∧ ∀ a ∈ stabilizer A x, χ a = 1 := by
    by_cases hx : x ∈ K
    · obtain ⟨a, ha⟩ := hKfix x hx
      have hclosed : IsClosed (stabilizer A x : Set A) :=
        isClosed_stabilizer (continuous_id.smul continuous_const)
      obtain ⟨χ, hχ, hχa⟩ :=
        Subgroup.exists_mem_pontryaginAnnihilator_apply_ne_one hclosed (x := a) (by simpa using ha)
      exact ⟨χ, fun _ ↦ ⟨fun h ↦ hχa (DFunLike.congr_fun h a),
        Subgroup.mem_pontryaginAnnihilator.1 hχ⟩⟩
    · exact ⟨1, fun h ↦ (hx h).elim⟩
  choose χ hχ using hχ
  obtain ⟨s, F, hsK, hFχ, hcover⟩ := hK.exists_finset_smul_eq_mul_ne_zero
    (χ := fun x ↦ (χ x : A →* Circle)) (fun x _ ↦ (χ x).continuous) fun x hx ↦ (hχ x hx).2
  exact ⟨s, χ, F, fun x hx ↦ (hχ x (hsK hx)).1, hFχ, hcover⟩

end Stabilizer

section Torus

variable {T X ι : Type*} [Group T] [TopologicalSpace T] [TopologicalSpace X] [MulAction T X]
  [ContinuousSMul T X] [Finite ι]

/-- Near a point `x₀` with trivial stabilizer, a continuous action of a torus
`T ≃ₜ* (ι → Circle)` on a normal Hausdorff space admits a continuous equivariant map `u` to `T`
on a `T`-invariant open neighbourhood `V` of `x₀`, normalized by `u x₀ = 1`. -/
theorem exists_continuousOn_smul_eq_mul_of_stabilizer_eq_bot [NormalSpace X] [T2Space X]
    (e : T ≃ₜ* (ι → Circle)) {x₀ : X} (hx₀ : stabilizer T x₀ = ⊥) :
    ∃ V : Set X, IsOpen V ∧ x₀ ∈ V ∧ (∀ g : T, ∀ x ∈ V, g • x ∈ V) ∧
      ∃ u : X → T, ContinuousOn u V ∧ u x₀ = 1 ∧ ∀ g : T, ∀ x ∈ V, u (g • x) = g * u x := by
  have : CompactSpace T := e.toHomeomorph.symm.compactSpace
  have : IsTopologicalGroup T := e.isInducing.isTopologicalGroup e.toMonoidHom
  borelize T
  -- The coordinate characters of the torus, extended from the orbit of `x₀` and averaged.
  let χ (j : ι) : T →* Circle := (Pi.evalMonoidHom (fun _ : ι ↦ Circle) j).comp (e : T →* _)
  have hχ (j : ι) : Continuous (χ j) := (continuous_apply j).comp e.continuous
  choose f hf using fun j ↦ exists_continuousMap_characterAverage_eq_one (hχ j) (x₀ := x₀)
    fun s hs ↦ by rw [hx₀, Subgroup.mem_bot] at hs; rw [hs, map_one]
  let F (j : ι) : X → ℂ := characterAverage (χ j) (f j)
  have hF (j : ι) : Continuous (F j) := continuous_characterAverage (hχ j) (f j).continuous
  have hF₀ (j : ι) : F j x₀ = 1 := hf j
  -- The phases `F j / ‖F j‖` of the averages assemble to the equivariant map.
  choose v hv hv_eq hv_smul using fun j ↦
    exists_continuousOn_phase_smul_eq_mul (hF j) (characterAverage_smul (χ j) (f j))
  let V : Set X := {x | ∀ j, F j x ≠ 0}
  have hV : V = ⋂ j, {x | F j x ≠ 0} := by ext; simp [V]
  have hVsmul (g : T) (x : X) (hx : x ∈ V) : g • x ∈ V := fun j ↦ by
    simpa [F, characterAverage_smul] using hx j
  refine ⟨V, hV ▸ isOpen_iInter_of_finite fun j ↦ isOpen_ne_fun (hF j) continuous_const,
    fun j ↦ by simp [hF₀], hVsmul, fun x ↦ e.symm fun j ↦ v j x, ?_, ?_, ?_⟩
  · exact e.symm.continuous.comp_continuousOn
      (continuousOn_pi.2 fun j ↦ (hv j).mono fun x hx ↦ hx j)
  · rw [map_eq_one_iff _ e.symm.injective]
    ext j
    simp [hv_eq j x₀ (by simp [hF₀]), hF₀]
  · intro g x hx
    apply e.injective
    ext1 j
    simp [hv_smul j g x (hx j), χ]

/-- Near a point with trivial stabilizer, the orbit projection of a continuous torus action on a
normal Hausdorff space is locally trivial: it has a principal `T`-bundle chart whose base
contains the orbit of the point. -/
theorem exists_trivialization_of_stabilizer_eq_bot [NormalSpace X] [T2Space X]
    (e : T ≃ₜ* (ι → Circle)) {x₀ : X} (hx₀ : stabilizer T x₀ = ⊥) :
    ∃ φ : Trivialization T (Quotient.mk (orbitRel T X)), Quotient.mk _ x₀ ∈ φ.baseSet ∧
      ∀ g : T, ∀ x ∈ φ.source, φ (g • x) = ((φ x).1, g * (φ x).2) := by
  have : IsTopologicalGroup T := e.isInducing.isTopologicalGroup e.toMonoidHom
  obtain ⟨V, hVo, hx₀V, hVsmul, u, hu, -, hu_smul⟩ :=
    exists_continuousOn_smul_eq_mul_of_stabilizer_eq_bot e hx₀
  have hV : Quotient.mk (orbitRel T X) ⁻¹' (Quotient.mk _ '' V) = V := by
    refine Subset.antisymm (fun x ⟨y, hy, hyx⟩ ↦ ?_) (subset_preimage_image _ _)
    obtain ⟨g, rfl⟩ : ∃ g : T, g • x = y := Quotient.exact hyx
    simpa using hVsmul g⁻¹ _ hy
  refine ⟨orbitTrivialization (Quotient.mk _ '' V) (isOpenMap_quotient_mk'_mul V hVo) u
    (by rwa [hV]) (by rwa [hV]), ?_, fun g x hx ↦ orbitTrivialization_apply_smul g ?_⟩
  · rw [orbitTrivialization_baseSet]
    exact mem_image_of_mem _ hx₀V
  · rwa [Trivialization.mem_source, orbitTrivialization_baseSet] at hx

/-- The orbit projection of a free continuous torus action on a normal Hausdorff space is
locally trivial: every orbit lies in the base of a principal `T`-bundle chart. -/
theorem exists_trivialization_of_forall_stabilizer_eq_bot [NormalSpace X] [T2Space X]
    (e : T ≃ₜ* (ι → Circle)) (hfree : ∀ x : X, stabilizer T x = ⊥)
    (y : Quotient (orbitRel T X)) :
    ∃ φ : Trivialization T (Quotient.mk (orbitRel T X)), y ∈ φ.baseSet ∧
      ∀ g : T, ∀ x ∈ φ.source, φ (g • x) = ((φ x).1, g * (φ x).2) := by
  obtain ⟨φ, hφ, hφ_smul⟩ := exists_trivialization_of_stabilizer_eq_bot e (hfree y.out)
  exact ⟨φ, by rwa [Quotient.out_eq] at hφ, hφ_smul⟩

end Torus

end TauCeti
