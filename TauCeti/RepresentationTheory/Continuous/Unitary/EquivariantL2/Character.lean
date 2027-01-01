/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Unitary.EquivariantL2.RightTranslation
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Quotient
import TauCeti.MeasureTheory.Group.QuotientMeasure.Subgroup

/-!
# One-dimensional subrepresentations of `L²(H \ G, ω)`

Let `H` be a closed subgroup of a second countable locally compact Hausdorff group `G`, let `ω` be a
unitary character of `H`, and let `ρ` be a right invariant measure on `H \ G`, finite on compact
sets. If `ρ` is finite, then a measurable unitary character `χ` of `G` that restricts to `ω` on `H`
is itself an element of `L²(H \ G, ω; ρ)`, on which `G` acts by right translation through `χ`. This
file shows that these are the only one-dimensional subrepresentations, and that each has
multiplicity one: the vectors on which `G` acts through `χ` are the multiples of `χ` if `χ`
restricts to `ω`, and otherwise there are none but zero. If `ρ` is not finite, there are no
one-dimensional subrepresentations.

If `G` acts on the class of `f` through `χ`, then `f (x g) = χ g * f x` for each `g` and almost
every `x`. By Fubini's theorem there is an `x` for which this holds for almost every `g`, so `f` is
almost everywhere a multiple of `χ`.

## Main results

* `TauCeti.isEquivariantL2_character`: a character that extends `ω` lies in the space.
* `TauCeti.EquivariantL2.toEquivariantL2_character_ne_zero`: it is nonzero if `ρ` is.
* `TauCeti.EquivariantL2.continuous_of_forall_rightTranslation_apply_eq_smul`: a character through
  which `G` acts on a nonzero vector is continuous.
* `TauCeti.EquivariantL2.apply_coe_eq_of_forall_rightTranslation_apply_eq_smul`: a character
  through which `G` acts on a nonzero vector extends `ω`.
* `TauCeti.EquivariantL2.isFiniteMeasure_of_forall_rightTranslation_apply_eq_smul`: such a character
  exists only if `ρ` is finite.
* `TauCeti.EquivariantL2.mem_span_character_iff`: the vectors on which `G` acts through a character
  `χ` that extends `ω` are its multiples. So `χ` has multiplicity one, for `ρ` finite and nonzero.
* `TauCeti.EquivariantL2.exists_character_eq_span_of_finrank_eq_one`: every one-dimensional
  invariant subspace is spanned by a continuous character that extends `ω`.
-/

public section

open MeasureTheory Measure MulAction Set
open scoped InnerProductSpace Topology

namespace TauCeti

variable {𝕜 G : Type*} [RCLike 𝕜] [Group G] [MeasurableSpace G] {H : Subgroup G}
  {ω : H →* unitary 𝕜} {ρ : Measure (orbitRel.Quotient H G)} {χ : G →* unitary 𝕜}

/-- A measurable unitary character of `G` that restricts to `ω` on `H` lies in the space
`L²(H \ G, ω; ρ)`, for `ρ` finite. -/
theorem isEquivariantL2_character [IsFiniteMeasure ρ] (hχ : Measurable fun g ↦ (χ g : 𝕜))
    (h : ∀ h : H, χ h = ω h) : IsEquivariantL2 ω ρ fun g ↦ (χ g : 𝕜) where
  stronglyMeasurable := hχ.stronglyMeasurable
  map_smul k x := by simp [Subgroup.smul_def, h]
  memLp_norm := by simpa only [CStarRing.norm_coe_unitary] using memLp_const 1

namespace EquivariantL2

/-- For `ρ ≠ 0`, a unitary character of `G` that lies in `L²(H \ G, ω; ρ)` is a nonzero element. So
it spans a one-dimensional subspace. -/
theorem toEquivariantL2_character_ne_zero [NeZero ρ]
    (hχ : IsEquivariantL2 ω ρ fun g ↦ (χ g : 𝕜)) : hχ.toEquivariantL2 ≠ 0 := fun h ↦ by
  obtain ⟨q, hq⟩ := (hχ.toEquivariantL2_eq_zero_iff.1 h).exists
  simpa using congrArg norm hq

variable [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient H G) ρ]

/-- `G` acts on the class of the character `χ` through `χ`. -/
theorem rightTranslation_character [MeasurableMul G]
    (hχ : IsEquivariantL2 ω ρ fun g ↦ (χ g : 𝕜)) (g : G) :
    rightTranslation G 𝕜 ω ρ g hχ.toEquivariantL2 = (χ g : 𝕜) • hχ.toEquivariantL2 := by
  rw [rightTranslation_toEquivariantL2, ← hχ.toEquivariantL2_const_smul]
  congr 1
  ext x
  simp [mul_comm]

variable [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [BorelSpace G] [IsClosed (H : Set G)]
  [IsFiniteMeasureOnCompacts ρ]

omit [T2Space G] [IsClosed (H : Set G)] [IsFiniteMeasureOnCompacts ρ] in
/-- If `G` acts through `χ` on the class of a function `f` that does not vanish, then `f` is almost
everywhere a nonzero multiple of `χ`, for Haar measure and for any measure on `G` with image `ρ`. -/
private theorem exists_ae_eq_mul_character {m : Measure G} [SFinite m]
    (hm : MeasurePreserving (Quotient.mk (orbitRel H G)) m ρ)
    (hχ : Measurable fun g ↦ (χ g : 𝕜)) {f : G → 𝕜} (hf : IsEquivariantL2 ω ρ f)
    (hf0 : hf.toEquivariantL2 ≠ 0)
    (h : ∀ g, rightTranslation G 𝕜 ω ρ g hf.toEquivariantL2 = (χ g : 𝕜) • hf.toEquivariantL2) :
    ∃ c : 𝕜, c ≠ 0 ∧ (∀ᵐ x ∂(haar : Measure G), f x = c * χ x) ∧ ∀ᵐ x ∂m, f x = c * χ x := by
  have hχ0 (g : G) : (χ g : 𝕜) ≠ 0 := norm_ne_zero_iff.1 (by simp)
  -- For almost every `x`, the equation `f (x g) = χ g * f x` holds for almost every `g`.
  have h₁ (g : G) : ∀ᵐ x ∂m, f (x * g) = χ g * f x := by
    have h' := congrArg (toLp hm) (h g)
    rw [rightTranslation_toEquivariantL2, ← hf.toEquivariantL2_const_smul, toLp_toEquivariantL2,
      toLp_toEquivariantL2, MemLp.toLp_eq_toLp_iff] at h'
    filter_upwards [h'] with x hx
    simpa only [op_smul_eq_mul, Pi.smul_apply, smul_eq_mul] using hx
  have h₂ : ∀ᵐ x ∂m, ∀ᵐ g ∂(haar : Measure G), f (x * g) = χ g * f x := by
    refine (ae_ae_comm ?_).1 (ae_of_all _ h₁)
    exact measurableSet_eq_fun
      (hf.stronglyMeasurable.measurable.comp (measurable_snd.mul measurable_fst))
      ((hχ.comp measurable_fst).mul (hf.stronglyMeasurable.measurable.comp measurable_snd))
  obtain ⟨x₀, hx₀, hfx₀⟩ : ∃ x₀, f x₀ ≠ 0 ∧ ∀ᵐ g ∂(haar : Measure G), f (x₀ * g) = χ g * f x₀ := by
    by_contra! h0
    refine hf0 ((map_eq_zero_iff _ (toLp hm).injective).1 ?_)
    rw [toLp_toEquivariantL2, ← (MemLp.zero (ε := 𝕜) (p := 2) (μ := m)).toLp_zero,
      MemLp.toLp_eq_toLp_iff]
    filter_upwards [h₂] with x hx
    by_contra hfx
    exact h0 x hfx (hx.mono fun _ ↦ not_not.2)
  have h₃ : ∀ᵐ x ∂(haar : Measure G), f x = (χ x₀⁻¹ : 𝕜) * f x₀ * χ x := by
    filter_upwards [(measurePreserving_mul_left haar x₀⁻¹).quasiMeasurePreserving.ae hfx₀] with x hx
    rw [mul_inv_cancel_left] at hx
    rw [hx, map_mul, Submonoid.coe_mul]
    ring
  refine ⟨_, mul_ne_zero (hχ0 _) hx₀, h₃, ?_⟩
  filter_upwards [h₂] with x hx
  obtain ⟨g, hg, hg'⟩ := (hx.and
    ((measurePreserving_mul_left haar x).quasiMeasurePreserving.ae h₃)).exists
  refine mul_left_cancel₀ (hχ0 g) ?_
  rw [← hg, hg', map_mul, Submonoid.coe_mul]
  ring

/-- A unitary character through which `G` acts on a nonzero vector of `L²(H \ G, ω; ρ)` is
continuous, since right translation is strongly continuous. -/
theorem continuous_of_forall_rightTranslation_apply_eq_smul {u : EquivariantL2 ω ρ 𝕜} (hu : u ≠ 0)
    (h : ∀ g, rightTranslation G 𝕜 ω ρ g u = (χ g : 𝕜) • u) : Continuous χ :=
  continuous_induced_rng.2 <| (isClosedEmbedding_smul_left hu).isInducing.continuous_iff.2 <|
    (continuous_rightTranslation_apply_of_isClosed u).congr h

/-- If `G` acts on a nonzero vector of `L²(H \ G, ω; ρ)` through the character `χ`, then `χ`
restricts to `ω` on `H`. -/
theorem apply_coe_eq_of_forall_rightTranslation_apply_eq_smul {u : EquivariantL2 ω ρ 𝕜}
    (hu : u ≠ 0) (h : ∀ g, rightTranslation G 𝕜 ω ρ g u = (χ g : 𝕜) • u) (k : H) :
    χ k = ω k := by
  have hχ := (continuous_subtypeVal.comp
    (continuous_of_forall_rightTranslation_apply_eq_smul hu h)).measurable
  induction u using induction_on with | h f hf => ?_
  obtain ⟨m, _, hm⟩ := H.exists_measurePreserving_quotient_mk ρ
  obtain ⟨c, hc, hfc, -⟩ := exists_ae_eq_mul_character hm hχ hf hu h
  obtain ⟨x, hx, hx'⟩ :=
    (hfc.and ((measurePreserving_mul_left haar (k : G)).quasiMeasurePreserving.ae hfc)).exists
  have hχx : (χ x : 𝕜) ≠ 0 := norm_ne_zero_iff.1 (by simp)
  have hk := hf.map_smul k x
  rw [Subgroup.smul_def, smul_eq_mul, smul_eq_mul, hx', hx, map_mul, Submonoid.coe_mul] at hk
  refine Subtype.ext (mul_right_cancel₀ (mul_ne_zero hc hχx) ?_)
  linear_combination hk

/-- If `G` acts on a nonzero vector of `L²(H \ G, ω; ρ)` through a unitary character, then `ρ` is
finite: the vector is a function of constant absolute value. -/
theorem isFiniteMeasure_of_forall_rightTranslation_apply_eq_smul {u : EquivariantL2 ω ρ 𝕜}
    (hu : u ≠ 0) (h : ∀ g, rightTranslation G 𝕜 ω ρ g u = (χ g : 𝕜) • u) : IsFiniteMeasure ρ := by
  have hχ := (continuous_subtypeVal.comp
    (continuous_of_forall_rightTranslation_apply_eq_smul hu h)).measurable
  induction u using induction_on with | h f hf => ?_
  obtain ⟨m, _, hm⟩ := H.exists_measurePreserving_quotient_mk ρ
  obtain ⟨c, hc, -, hfc⟩ := exists_ae_eq_mul_character hm hχ hf hu h
  have hρ : ∀ᵐ q ∂ρ, ‖f q.out‖ = ‖c‖ := by
    rw [← hm.map_eq, ae_map_iff hm.aemeasurable (measurableSet_eq_fun
      (hf.stronglyMeasurable.norm.comp_out_of_smul_invariant hf.norm_map_smul).measurable
      measurable_const)]
    filter_upwards [hfc] with x hx
    rw [hf.norm_apply_out_mk, hx, norm_mul, CStarRing.norm_coe_unitary, mul_one]
  refine ((memLp_const_iff ENNReal.ofNat_ne_top).1
    ((memLp_congr_ae hρ).1 hf.memLp_norm)).elim (fun h0 ↦ (hc (norm_eq_zero.1 h0)).elim)
      fun hlt ↦ ⟨hlt⟩

/-- **Multiplicity at most one**, and exactly one if `ρ ≠ 0`, by
`TauCeti.EquivariantL2.toEquivariantL2_character_ne_zero`. Let `χ` be a unitary character of `G`
that lies in `L²(H \ G, ω; ρ)`. The vectors of this space on which `G` acts through `χ` are the
multiples of `χ`. -/
theorem mem_span_character_iff (hχ : IsEquivariantL2 ω ρ fun g ↦ (χ g : 𝕜))
    {u : EquivariantL2 ω ρ 𝕜} :
    u ∈ Submodule.span 𝕜 {hχ.toEquivariantL2} ↔
      ∀ g, rightTranslation G 𝕜 ω ρ g u = (χ g : 𝕜) • u := by
  refine ⟨fun hu g ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
    rw [map_smul, rightTranslation_character, smul_comm]
  · obtain rfl | hu := eq_or_ne u 0
    · exact zero_mem _
    induction u using induction_on with | h f hf => ?_
    obtain ⟨m, _, hm⟩ := H.exists_measurePreserving_quotient_mk ρ
    obtain ⟨c, -, -, hfc⟩ :=
      exists_ae_eq_mul_character hm hχ.stronglyMeasurable.measurable hf hu h
    refine Submodule.mem_span_singleton.2 ⟨c, (toLp hm).injective ?_⟩
    rw [← hχ.toEquivariantL2_const_smul, toLp_toEquivariantL2, toLp_toEquivariantL2,
      MemLp.toLp_eq_toLp_iff]
    filter_upwards [hfc] with x hx using hx.symm

/-- **One-dimensional subrepresentations of `L²(H \ G, ω)`.** Every one-dimensional invariant
subspace of `L²(H \ G, ω; ρ)` is spanned by a continuous unitary character of `G` that restricts to
`ω` on `H`. -/
theorem exists_character_eq_span_of_finrank_eq_one
    {W : Submodule 𝕜 (EquivariantL2 ω ρ 𝕜)}
    (hW : Module.finrank 𝕜 W = 1) (hinv : ∀ g, ∀ u ∈ W, rightTranslation G 𝕜 ω ρ g u ∈ W) :
    ∃ χ : G →* unitary 𝕜, Continuous χ ∧ (∀ k : H, χ k = ω k) ∧
      ∃ hχ : IsEquivariantL2 ω ρ fun g ↦ (χ g : 𝕜),
        W = Submodule.span 𝕜 {hχ.toEquivariantL2} := by
  obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.1 hW
  -- `G` acts on `W` by scalars, hence through a unitary character `χ`.
  obtain ⟨ψ, hψ⟩ := ContRepresentation.hasUnitaryCentralCharacter_iff.1 <|
    (isUnitary_rightTranslation.subrepresentation hinv).hasUnitaryCentralCharacter
      (Z := ⊤) fun g _ ↦ by
      obtain ⟨c, hc⟩ := hspan ((rightTranslation G 𝕜 ω ρ).subrepresentation W hinv g v)
      refine ⟨c, fun w ↦ ?_⟩
      obtain ⟨d, rfl⟩ := hspan w
      rw [map_smul, ← hc, smul_comm]
  let χ : G →* unitary 𝕜 := ψ.comp Subgroup.topEquiv.symm.toMonoidHom
  have hχW (g : G) (w : W) :
      rightTranslation G 𝕜 ω ρ g w = (χ g : 𝕜) • (w : EquivariantL2 ω ρ 𝕜) := by
    -- `χ g` is `ψ ⟨g, _⟩` by definition.
    simpa using! congrArg Subtype.val (hψ ⟨g, Subgroup.mem_top g⟩ w)
  have hv0 : (v : EquivariantL2 ω ρ 𝕜) ≠ 0 := by simpa using hv
  have hcont := continuous_of_forall_rightTranslation_apply_eq_smul hv0 fun g ↦ hχW g v
  have hω := apply_coe_eq_of_forall_rightTranslation_apply_eq_smul hv0 fun g ↦ hχW g v
  have := isFiniteMeasure_of_forall_rightTranslation_apply_eq_smul hv0 fun g ↦ hχW g v
  have hχ := isEquivariantL2_character (ρ := ρ) (continuous_subtypeVal.comp hcont).measurable hω
  refine ⟨χ, hcont, hω, hχ, Submodule.eq_of_le_of_finrank_le
    (fun w hw ↦ (mem_span_character_iff hχ).2 fun g ↦ hχW g ⟨w, hw⟩) ?_⟩
  exact (finrank_span_le_card _).trans (by simp [hW])

end EquivariantL2

end TauCeti
