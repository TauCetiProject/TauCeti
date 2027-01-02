/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.TraceDistribution.Exact
import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Module

/-!
# Values of the character of a smooth representation

The character of an infinite-dimensional smooth representation `ρ` of a group `G` is a
distribution, `f ↦ tr (∫ f(h) ρ(h) dμ(h))`. For the group of points of a reductive group over a
nonarchimedean local field of characteristic zero and an admissible complex representation `ρ` of
finite length, Harish-Chandra proved that on the regular semisimple elements this distribution is
given by a locally constant function `Θ_ρ`. This file defines the value of `Θ_ρ` at one element, for
general coefficients and without assuming that theorem: `ρ` **has character value `c` at `g`** when

`tr.dist(ρ)(f, μ) = c · ∫ f dμ`

for every test function `f` supported near `g` and every Haar measure `μ`. The value is unique if it
exists. It is a class function of `g` and locally constant in `g`, it is additive along short exact
sequences, and a twist by a character `χ` multiplies it by `χ g`. For a representation on a finite
projective module it exists at every `g` and is the trace of `ρ g`.

This is the form in which characters enter the local Jacquet–Langlands correspondence, which
compares the characters of two groups at matching elements.

## Main definitions

* `Representation.HasCharacterValueAt ρ hG g c`: the character of `ρ` has the value `c` at `g`.

## Main results

* `Representation.HasCharacterValueAt.unique`: the value is unique.
* `Representation.HasCharacterValueAt.eventually`: the value is locally constant.
* `Representation.hasCharacterValueAt_conj_iff`: the value is a class function.
* `Representation.HasCharacterValueAt.add_of_exact`,
  `Representation.HasCharacterValueAt.sub_of_exact`: short exact sequences.
* `Representation.HasCharacterValueAt.mul_of_apply_eq_smul`: translation by an element that acts as
  a scalar multiplies the value by this scalar.
* `Representation.HasCharacterValueAt.charTwist`: the value of a twist.
* `Representation.hasCharacterValueAt_projectiveTrace`: for a representation on a finite projective
  module the value is the trace.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §56.1.
* H. Jacquet, R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer (1970), §7.
-/

public section

open Function Filter Topology TopologicalSpace LocallyConstant TauCeti
  TauCeti.HaarMeasureWithValues
open scoped Pointwise

namespace Representation

variable {A G W V U : Type*} [CommRing A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [AddCommGroup W] [Module A W] [AddCommGroup V] [Module A V] [AddCommGroup U]
  [Module A U]

section Defs

variable (ρ : Representation A G V) [ρ.IsSmooth] [ρ.HasFiniteProjectiveInvariants]
  (hG : HasCofinalUnitProOrder A G)

/-- The character of `ρ` **has the value `c` at `g`** when `tr.dist(ρ)(f, μ) = c · ∫ f dμ` for every
test function `f` supported in some fixed neighbourhood of `g` and every Haar measure `μ`. So near
`g` the trace distribution is the constant function `c`. -/
def HasCharacterValueAt (g : G) (c : A) : Prop :=
  ∃ U ∈ 𝓝 g, ∀ f : compactlySupported A G A, support f.val ⊆ U →
    ∀ μ : HaarMeasureWithValues A G, ρ.traceDistribution hG f μ = c * μ.integral f

theorem hasCharacterValueAt_iff {g : G} {c : A} :
    ρ.HasCharacterValueAt hG g c ↔
      ∃ U ∈ 𝓝 g, ∀ f : compactlySupported A G A, support f.val ⊆ U →
        ∀ μ : HaarMeasureWithValues A G, ρ.traceDistribution hG f μ = c * μ.integral f :=
  .rfl

end Defs

variable {σ : Representation A G W} {ρ : Representation A G V} {τ : Representation A G U}
  [σ.IsSmooth] [ρ.IsSmooth] [τ.IsSmooth] [σ.HasFiniteProjectiveInvariants]
  [ρ.HasFiniteProjectiveInvariants] [τ.HasFiniteProjectiveInvariants]
  {hG : HasCofinalUnitProOrder A G} {g : G} {c c₁ c₂ : A}

namespace HasCharacterValueAt

/-- The character of a representation has at most one value at `g`. -/
theorem unique (h₁ : ρ.HasCharacterValueAt hG g c₁) (h₂ : ρ.HasCharacterValueAt hG g c₂) :
    c₁ = c₂ := by
  obtain ⟨U₁, hU₁, h₁⟩ := h₁
  obtain ⟨U₂, hU₂, h₂⟩ := h₂
  -- Test with the indicator of a small coset `gK` of volume one.
  obtain ⟨K, hKc, hKu, hK⟩ := hG.exists_openSubgroup_subset (s := (g * ·) ⁻¹' (U₁ ∩ U₂))
    ((continuous_const_mul g).continuousAt.preimage_mem_nhds
      (by simpa using inter_mem hU₁ hU₂))
  let L : CompactOpens G := g • K.toCompactOpens hKc
  let f : compactlySupported A G A :=
    ⟨compactOpenIndicator L 1, compactOpenIndicator_mem_compactlySupported L 1⟩
  have hf : support f.val ⊆ U₁ ∩ U₂ := by
    rw [coe_compactOpenIndicator]
    refine Set.support_indicator_subset.trans ?_
    rintro _ ⟨k, hk, rfl⟩
    exact hK (by simpa using hk)
  have hμ : (normalized A K hKc hKu).integral f = 1 := by
    simp [f, L, CompactOpensAddContent.integral_compactOpenIndicator]
  simpa [hμ] using (h₁ f (hf.trans Set.inter_subset_left) (normalized A K hKc hKu)).symm.trans
    (h₂ f (hf.trans Set.inter_subset_right) (normalized A K hKc hKu))

/-- The character is locally constant where it has a value. -/
theorem eventually (h : ρ.HasCharacterValueAt hG g c) :
    ∀ᶠ g' in 𝓝 g, ρ.HasCharacterValueAt hG g' c := by
  obtain ⟨U, hU, h⟩ := h
  filter_upwards [eventually_mem_nhds_iff.2 hU] with g' hg' using ⟨U, hg', h⟩

/-- **Conjugate elements have the same character values.** -/
theorem conj (h : ρ.HasCharacterValueAt hG g c) (x : G) :
    ρ.HasCharacterValueAt hG (x * g * x⁻¹) c := by
  obtain ⟨U, hU, h⟩ := h
  refine ⟨(fun y ↦ x⁻¹ * y * x) ⁻¹' U,
    ContinuousAt.preimage_mem_nhds (by fun_prop) (by simpa [mul_assoc] using hU), fun f hf μ ↦ ?_⟩
  -- Conjugate the test function and the measure back by `x⁻¹`; neither side changes.
  rw [← traceDistribution_conj ρ hG x⁻¹ f μ, h, integral_rightTranslation]
  · congr 1
    rw [← μ.integral_compactlySupportedRep x⁻¹ f]
    congr 1
    ext y
    simp [ConjAct.smul_def, mul_assoc]
  · intro y hy
    have : x⁻¹ * (x * y * x⁻¹) * x ∈ U := hf (by simpa [ConjAct.smul_def] using hy)
    simpa [mul_assoc] using this

/-- Along a short exact sequence `0 → W → V → U → 0` character values add up. -/
theorem add_of_exact (h₁ : σ.HasCharacterValueAt hG g c₁) (h₂ : τ.HasCharacterValueAt hG g c₂)
    (i : σ.IntertwiningMap ρ) (p : ρ.IntertwiningMap τ) (hi : Injective i) (hp : Surjective p)
    (hip : Exact i p) : ρ.HasCharacterValueAt hG g (c₁ + c₂) := by
  obtain ⟨U₁, hU₁, h₁⟩ := h₁
  obtain ⟨U₂, hU₂, h₂⟩ := h₂
  refine ⟨U₁ ∩ U₂, inter_mem hU₁ hU₂, fun f hf μ ↦ ?_⟩
  rw [traceDistribution_eq_add_of_exact hG i p hi hp hip, LinearMap.add_apply, LinearMap.add_apply,
    h₁ f (hf.trans Set.inter_subset_left), h₂ f (hf.trans Set.inter_subset_right), add_mul]

/-- The character value of a quotient `U = V / W` is the difference of those of `V` and `W`. -/
theorem sub_of_exact (h : ρ.HasCharacterValueAt hG g c) (h₁ : σ.HasCharacterValueAt hG g c₁)
    (i : σ.IntertwiningMap ρ) (p : ρ.IntertwiningMap τ) (hi : Injective i) (hp : Surjective p)
    (hip : Exact i p) : τ.HasCharacterValueAt hG g (c - c₁) := by
  obtain ⟨U₁, hU₁, h⟩ := h
  obtain ⟨U₂, hU₂, h₁⟩ := h₁
  refine ⟨U₁ ∩ U₂, inter_mem hU₁ hU₂, fun f hf μ ↦ ?_⟩
  have key := h f (hf.trans Set.inter_subset_left) μ
  rw [traceDistribution_eq_add_of_exact hG i p hi hp hip, LinearMap.add_apply, LinearMap.add_apply,
    h₁ f (hf.trans Set.inter_subset_right)] at key
  linear_combination key

/-- Equivalent representations have the same character values. -/
theorem congr (h : ρ.HasCharacterValueAt hG g c) (e : ρ.Equiv τ) :
    τ.HasCharacterValueAt hG g c := by
  rwa [HasCharacterValueAt, ← traceDistribution_congr hG e]

/-- **Translation by an element that acts as a scalar**, for instance a central element with a
central character: if `ρ z = d`, then the character has the value `d * c` at `z * g`. -/
theorem mul_of_apply_eq_smul (h : ρ.HasCharacterValueAt hG g c) {z : G} {d : A}
    (hz : ∀ v, ρ z v = d • v) : ρ.HasCharacterValueAt hG (z * g) (d * c) := by
  obtain ⟨U, hU, h⟩ := h
  refine ⟨(z⁻¹ * ·) ⁻¹' U, ContinuousAt.preimage_mem_nhds (by fun_prop) (by simpa using hU),
    fun f hf μ ↦ ?_⟩
  have hf' : support (compactlySupportedRep A G G A z⁻¹ f).val ⊆ U := fun x hx ↦ by
    have : z * x ∈ support f.val := by simpa using hx
    simpa using hf this
  have hT : ρ.traceDistribution hG f μ =
      d * ρ.traceDistribution hG (compactlySupportedRep A G G A z⁻¹ f) μ := by
    rw [traceDistribution_apply, traceDistribution_apply, ← smul_eq_mul, ← map_smul]
    congr 1
    ext v
    simp [integratedAction_compactlySupportedRep, ← hz]
  rw [hT, h _ hf', integral_compactlySupportedRep, mul_assoc]

end HasCharacterValueAt

/-- **The character is a class function**: it has the value `c` at `x g x⁻¹` exactly when it has the
value `c` at `g`. -/
@[simp]
theorem hasCharacterValueAt_conj_iff {x : G} :
    ρ.HasCharacterValueAt hG (x * g * x⁻¹) c ↔ ρ.HasCharacterValueAt hG g c :=
  ⟨fun h ↦ by simpa [mul_assoc] using h.conj x⁻¹, fun h ↦ h.conj x⟩

/-! ### Twists -/

section Twist

variable {χ : G →* Aˣ}

/-- **Character of a twist.** If the character of `ρ` has the value `c` at `g`, then the character
of the twist `χ ⊗ ρ` has the value `χ g * c` there. -/
theorem HasCharacterValueAt.charTwist (h : ρ.HasCharacterValueAt hG g c)
    (hχ : IsSmoothCharacter χ) :
    haveI := hχ.isSmooth_charTwist ρ
    haveI := HasFiniteProjectiveInvariants.charTwist (ρ := ρ) hχ
    (Representation.charTwist χ ρ).HasCharacterValueAt hG g (χ g * c) := by
  have := hχ.isSmooth_charTwist ρ
  have := HasFiniteProjectiveInvariants.charTwist (ρ := ρ) hχ
  obtain ⟨U, hU, h⟩ := h
  refine ⟨U ∩ χ ⁻¹' {χ g}, inter_mem hU
    ((isSmoothCharacter_iff_isLocallyConstant.1 hχ).isOpen_fiber (χ g) |>.mem_nhds rfl),
    fun f hf μ ↦ ?_⟩
  -- On the support of `f` the character `χ` is constant, so the operators differ by `χ g`.
  have hact (v : V) : μ.integratedAction (Representation.charTwist χ ρ) f v =
      (χ g : A) • μ.integratedAction ρ f v := by
    rw [← map_smul]
    refine integratedAction_congr μ fun x hx ↦ ?_
    have : χ x = χ g := (hf hx).2
    simp [this]
  obtain ⟨K, hKc, hKu, hK, hfK⟩ := (compactlySupportedRep A G G A).exists_le_mem_invariants hG
    ⟨χ.ker, isSmoothCharacter_iff.1 hχ⟩ f
  obtain ⟨_, _, htr⟩ := ρ.traceDistribution_eq_projectiveTrace_of_isCompact hG hKc hKu hfK μ
  obtain ⟨_, _, htr'⟩ := (Representation.charTwist χ ρ)
    |>.traceDistribution_eq_projectiveTrace_of_isCompact hG hKc hKu hfK μ
  let e := LinearEquiv.ofEq (invariants ((Representation.charTwist χ ρ).comp
    (K : Subgroup G).subtype)) (invariants (ρ.comp (K : Subgroup G).subtype))
    (by rw [charTwist_comp_subtype_of_le_ker χ ρ hK])
  rw [mul_assoc, ← h f (hf.trans Set.inter_subset_left) μ, htr, htr',
    ← LinearMap.projectiveTrace_conj _ e, ← smul_eq_mul, ← map_smul]
  congr 1
  ext v
  simp [e, LinearEquiv.conj_apply, hact]

end Twist

/-! ### Finite projective representations -/

/-- **The character of a representation on a finite projective module is its trace.** -/
theorem hasCharacterValueAt_projectiveTrace [Module.Finite A V] [Module.Projective A V]
    (hG : HasCofinalUnitProOrder A G) (g : G) :
    ρ.HasCharacterValueAt hG g (LinearMap.projectiveTrace A V (ρ g)) := by
  have hρ := MonoidHom.isLocallyConstant_of_isOpen_ker ρ IsSmooth.isOpen_ker
  refine ⟨ρ ⁻¹' {ρ g}, (hρ.isOpen_fiber (ρ g)).mem_nhds rfl, fun f hf μ ↦ ?_⟩
  rw [traceDistribution_eq_projectiveTrace_integratedAction, mul_comm, ← smul_eq_mul, ← map_smul]
  congr 1
  ext v
  -- On the support of `f` the vector `ρ x v` is `ρ g v`, so the integral is `(∫ f dμ) • ρ g v`.
  rw [LinearMap.smul_apply, ← integratedAction_trivial]
  refine integratedAction_congr μ fun x hx ↦ ?_
  have : ρ x = ρ g := hf hx
  simp [this]

end Representation
