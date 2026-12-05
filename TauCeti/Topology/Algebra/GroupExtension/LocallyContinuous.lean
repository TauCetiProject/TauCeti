/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.LocallyContinuous
public import TauCeti.Topology.Algebra.GroupExtension.Cohomology
public import TauCeti.Topology.Constructions.TypeTags

/-!
# Locally continuous factor sets and their classes

Let `G` be a topological group acting on a commutative topological group `M`, written
multiplicatively. A factor set `α : FactorSet G M` is a normalized multiplicative `2`-cocycle; for
`M` the circle group it is the multiplier of a projective unitary representation, with
`U g * U h = α (g, h) • U (g * h)`, and with the circle acted on through a grading `G → ℤ/2` it is
the multiplier of a representation by unitary and antiunitary operators. Such multipliers can in
general only be chosen continuous near the identity. This file reads a factor set into the locally
continuous cohomology of `TauCeti/RepresentationTheory/Homological/ContCohomology/
LocallyContinuous.lean`.

A factor set is *locally continuous* (`TauCeti.FactorSet.IsLocallyContinuous`) when it is
continuous at every point of a neighbourhood of `(1, 1)` and, for every `g`, the function
`h ↦ α (g, h) / α (g * h * g⁻¹, g)` is continuous at every point of a neighbourhood of `1`. Read
additively it is then a locally continuous `2`-cocycle
(`TauCeti.FactorSet.isLocallyContinuous_iff_ofMul_mem_LCZ2`) and has a class in
`H²_lc(G, M)` (`TauCeti.FactorSet.locContCohomologyClass`). Two locally continuous factor sets have
the same class exactly when their quotient is the coboundary `(g, h) ↦ g • x h / x (g * h) * x g`
of a function `x` continuous near `1` (`TauCeti.FactorSet.locContCohomologyClass_eq_iff`); in
particular the class vanishes exactly when the factor set itself is such a coboundary
(`TauCeti.FactorSet.locContCohomologyClass_eq_zero_iff`), as it is for the trivial factor set
(`TauCeti.FactorSet.locContCohomologyClass_trivial`). Every class is the class of a locally
continuous factor set (`TauCeti.FactorSet.exists_locContCohomologyClass_eq`), and the comparison
map from continuous cohomology sends the continuous class of a continuous factor set to its locally
continuous class (`TauCeti.FactorSet.H2ToLCH2_contCohomologyClass`). Over a connected group the
second condition is automatic (`TauCeti.FactorSet.isLocallyContinuous_iff_of_preconnected`).

For an extension of topological groups `1 → M → E → G → 1` with `M` embedded, the factor set of a
normalized section continuous at every point of a neighbourhood of `1` is locally continuous
(`TauCeti.GroupExtension.isLocallyContinuous_factorSet`), by the pointwise statements
`TauCeti.GroupExtension.continuousAt_factorSet` and
`TauCeti.GroupExtension.continuousAt_factorSet_conj`.

## Main definitions

* `TauCeti.FactorSet.IsLocallyContinuous`: local continuity of a factor set.
* `TauCeti.FactorSet.locContCohomologyClass`: the class of a locally continuous factor set in
  `H²_lc(G, M)`.

## References

* K.-H. Neeb, *Abelian extensions of infinite-dimensional Lie groups*, Travaux mathématiques 15
  (2004), 69–194, Section II.
-/

public section

namespace TauCeti

universe u v

open ContCohomology Filter Topology

variable {G : Type u} {M : Type v} [Group G] [TopologicalSpace G] [CommGroup M]
  [TopologicalSpace M] [MulDistribMulAction G M]

namespace FactorSet

/-- A factor set is **locally continuous** when it is continuous at every point of a neighbourhood
of `(1, 1)` and, for every `g`, its conjugation function `h ↦ α (g, h) / α (g * h * g⁻¹, g)` is
continuous at every point of a neighbourhood of `1`. -/
def IsLocallyContinuous (α : FactorSet G M) : Prop :=
  (∀ᶠ p in 𝓝 1, ContinuousAt α p) ∧
    ∀ g : G, ∀ᶠ h in 𝓝 1, ContinuousAt (fun k => α (g, k) / α (g * k * g⁻¹, g)) h

/-- The two conditions defining `TauCeti.FactorSet.IsLocallyContinuous`, unfolded. -/
theorem isLocallyContinuous_iff (α : FactorSet G M) :
    α.IsLocallyContinuous ↔ (∀ᶠ p in 𝓝 1, ContinuousAt α p) ∧
      ∀ g : G, ∀ᶠ h in 𝓝 1, ContinuousAt (fun k => α (g, k) / α (g * k * g⁻¹, g)) h :=
  Iff.rfl

/-- A locally continuous factor set is continuous at `(1, 1)`. -/
theorem IsLocallyContinuous.continuousAt_one {α : FactorSet G M} (hα : α.IsLocallyContinuous) :
    ContinuousAt α 1 :=
  hα.1.self_of_nhds

/-- The conjugation functions of a locally continuous factor set are continuous at `1`. -/
theorem IsLocallyContinuous.continuousAt_conj {α : FactorSet G M} (hα : α.IsLocallyContinuous)
    (g : G) : ContinuousAt (fun h => α (g, h) / α (g * h * g⁻¹, g)) 1 :=
  (hα.2 g).self_of_nhds

variable [IsTopologicalGroup M]

/-- **Local continuity of a factor set is membership of the locally continuous complex.** Read
additively, a factor set is a locally continuous `2`-cocycle in the sense of
`TauCeti.ContCohomology.LCZ2` exactly when it is locally continuous. -/
theorem isLocallyContinuous_iff_ofMul_mem_LCZ2 (α : FactorSet G M) :
    α.IsLocallyContinuous ↔
      (fun p : G × G => Additive.ofMul (α p)) ∈ LCZ2 G (Additive M) := by
  simp only [isLocallyContinuous_iff, mem_LCZ2_iff, mem_LC2_iff', ← ofMul_div,
    continuousAt_ofMul_iff]
  exact ⟨fun h => ⟨h, α.isCocycle₂_ofMul⟩, And.left⟩

/-- A locally continuous factor set, read additively, as a locally continuous `2`-cocycle. -/
def toLCZ2 (α : FactorSet G M) (hα : α.IsLocallyContinuous) : LCZ2 G (Additive M) :=
  ⟨fun p => Additive.ofMul (α p), (isLocallyContinuous_iff_ofMul_mem_LCZ2 α).1 hα⟩

@[simp]
theorem coe_toLCZ2 (α : FactorSet G M) (hα : α.IsLocallyContinuous) :
    (α.toLCZ2 hα : G × G → Additive M) = fun p => Additive.ofMul (α p) :=
  (rfl)

/-- A continuous factor set is locally continuous. -/
theorem IsLocallyContinuous.of_continuous [IsTopologicalGroup G] {α : FactorSet G M}
    (hα : Continuous ⇑α) : α.IsLocallyContinuous :=
  (isLocallyContinuous_iff_ofMul_mem_LCZ2 α).2
    (Z2_le_LCZ2 G (Additive M) ((ofMul_mem_Z2_iff α).2 hα))

/-- **Over a connected group a factor set is locally continuous as soon as it is continuous near
`(1, 1)`**: the conjugation condition is automatic, by
`TauCeti.ContCohomology.conjugationCochain_mem_LC1_of_preconnected`. -/
theorem isLocallyContinuous_iff_of_preconnected [IsTopologicalGroup G] [ContinuousSMul G M]
    [PreconnectedSpace G] (α : FactorSet G M) :
    α.IsLocallyContinuous ↔ ∀ᶠ p in 𝓝 1, ContinuousAt α p := by
  rw [isLocallyContinuous_iff_ofMul_mem_LCZ2, mem_LCZ2_iff_of_preconnected, mem_LC1_iff]
  simp only [continuousAt_ofMul_iff, α.isCocycle₂_ofMul, and_true]

variable [IsTopologicalGroup G] [ContinuousSMul G M]

/-- **The class of a locally continuous factor set** in the locally continuous cohomology group
`H²_lc(G, M)`. -/
def locContCohomologyClass (α : FactorSet G M) (hα : α.IsLocallyContinuous) :
    LCH2 G (Additive M) :=
  LCH2pi G (Additive M) (α.toLCZ2 hα)

theorem locContCohomologyClass_def (α : FactorSet G M) (hα : α.IsLocallyContinuous) :
    α.locContCohomologyClass hα = LCH2pi G (Additive M) (α.toLCZ2 hα) :=
  (rfl)

/-- **Two locally continuous factor sets have the same class exactly when their quotient is the
coboundary of a function continuous near `1`.** -/
theorem locContCohomologyClass_eq_iff (α β : FactorSet G M) (hα : α.IsLocallyContinuous)
    (hβ : β.IsLocallyContinuous) :
    α.locContCohomologyClass hα = β.locContCohomologyClass hβ ↔
      ∃ x : G → M, (∀ᶠ g in 𝓝 1, ContinuousAt x g) ∧
        ∀ g h : G, g • x h / x (g * h) * x g = α (g, h) / β (g, h) := by
  rw [locContCohomologyClass_def, locContCohomologyClass_def, LCH2pi, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.mk'_apply, LCH2pi_eq_iff, mem_LCB2_iff]
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨fun g => (c g).toMul, (mem_LC1_iff.1 hc).mono fun g hg =>
      continuousAt_toMul_iff.2 hg, fun g k => ?_⟩
    simpa [d1_apply, toMul_add, toMul_sub] using congrArg Additive.toMul (congrFun h (g, k))
  · rintro ⟨x, hx, h⟩
    refine ⟨fun g => Additive.ofMul (x g), mem_LC1_iff.2 (hx.mono fun g hg =>
      continuousAt_ofMul_iff.2 hg), funext fun ⟨g, k⟩ => ?_⟩
    simp only [d1_apply, coe_toLCZ2, Pi.sub_apply, ← ofMul_div, ← h g k]
    simp [ofMul_div, ofMul_mul]

@[simp]
theorem locContCohomologyClass_trivial (h : (trivial G M).IsLocallyContinuous) :
    (trivial G M).locContCohomologyClass h = 0 := by
  have hz : (trivial G M).toLCZ2 h = 0 := Subtype.ext (funext fun _ => by simp)
  rw [locContCohomologyClass_def, hz, map_zero]

/-- **The class of a locally continuous factor set vanishes exactly when it is the coboundary of a
function continuous near `1`.** -/
theorem locContCohomologyClass_eq_zero_iff (α : FactorSet G M) (hα : α.IsLocallyContinuous) :
    α.locContCohomologyClass hα = 0 ↔
      ∃ x : G → M, (∀ᶠ g in 𝓝 1, ContinuousAt x g) ∧
        ∀ g h : G, g • x h / x (g * h) * x g = α (g, h) := by
  rw [← locContCohomologyClass_trivial (.of_continuous continuous_trivial),
    locContCohomologyClass_eq_iff]
  simp

/-- The comparison map `H²(G, M) → H²_lc(G, M)` sends the continuous class of a continuous factor
set to its locally continuous class. -/
@[simp]
theorem H2ToLCH2_contCohomologyClass (α : FactorSet G M) (hα : Continuous ⇑α) :
    H2ToLCH2 G (Additive M) (α.contCohomologyClass hα) =
      α.locContCohomologyClass (.of_continuous hα) := by
  rw [contCohomologyClass_def, H2pi, QuotientAddGroup.mk'_apply, H2ToLCH2_mk,
    locContCohomologyClass_def, LCH2pi, QuotientAddGroup.mk'_apply]
  exact congrArg _ (Subtype.ext (by simp))

/-- **Every class in `H²_lc(G, M)` is the class of a locally continuous factor set.** -/
theorem exists_locContCohomologyClass_eq (c : LCH2 G (Additive M)) :
    ∃ (α : FactorSet G M) (hα : α.IsLocallyContinuous), α.locContCohomologyClass hα = c := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective _ c
  -- normalize `z` by the coboundary of the constant `1`-cochain at `z (1, 1)`
  set b : G × G → Additive M := d1 G (Additive M) fun _ => (z : G × G → Additive M) (1, 1)
    with hb_def
  have hb : b ∈ LCB2 G (Additive M) :=
    mem_LCB2_iff.2 ⟨_, C1_le_LC1 G (Additive M) (mem_C1_iff.2 continuous_const), rfl⟩
  have hz' : (z : G × G → Additive M) - b ∈ LCZ2 G (Additive M) :=
    (LCZ2 G (Additive M)).sub_mem z.property (LCB2_le_LCZ2 G (Additive M) hb)
  let α : FactorSet G M := ofIsCocycle₂ (mem_LCZ2_iff.1 hz').2 (by simp [hb_def, d1_apply])
  have hαz : (fun p => Additive.ofMul (α p)) = (z : G × G → Additive M) - b :=
    funext fun p => by simp [α]
  have hα : α.IsLocallyContinuous := (isLocallyContinuous_iff_ofMul_mem_LCZ2 α).2 (hαz ▸ hz')
  refine ⟨α, hα, ?_⟩
  rw [locContCohomologyClass_def, LCH2pi, QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply,
    LCH2pi_eq_iff, coe_toLCZ2, hαz, sub_sub_cancel_left]
  exact neg_mem hb

end FactorSet

namespace GroupExtension

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup G] [IsTopologicalGroup E]
  {S : _root_.GroupExtension M E G} (σ : S.Section) (hσ : σ 1 = 1) (hact : S.InducesAction)

/-- When the copy of `M` is embedded, the factor set of a section is continuous at `(g, h)` as soon
as the section is continuous at `g`, at `h` and at `g * h`. -/
theorem continuousAt_factorSet (hinl : IsInducing S.inl) {p : G × G} (h₁ : ContinuousAt σ p.1)
    (h₂ : ContinuousAt σ p.2) (h₃ : ContinuousAt σ (p.1 * p.2)) :
    ContinuousAt (factorSet σ hσ hact) p := by
  have e : ⇑S.inl ∘ ⇑(factorSet σ hσ hact) = fun p : G × G => σ p.1 * σ p.2 * (σ (p.1 * p.2))⁻¹ :=
    funext fun p => inl_factorSet σ hσ hact p.1 p.2
  rw [hinl.continuousAt_iff, e]
  exact ((h₁.comp continuousAt_fst).mul (h₂.comp continuousAt_snd)).mul
    (h₃.comp (f := fun p : G × G => p.1 * p.2) continuous_mul.continuousAt).inv

/-- When the copy of `M` is embedded, the conjugation function
`k ↦ α (g, k) / α (g * k * g⁻¹, g)` of the factor set `α` of a section is continuous at `k` as soon
as the section is continuous at `k` and at `g * k * g⁻¹`. -/
theorem continuousAt_factorSet_conj (hinl : IsInducing S.inl) (g : G) {k : G}
    (h₁ : ContinuousAt σ k) (h₂ : ContinuousAt σ (g * k * g⁻¹)) :
    ContinuousAt (fun k => factorSet σ hσ hact (g, k) / factorSet σ hσ hact (g * k * g⁻¹, g))
      k := by
  have e : ⇑S.inl ∘ (fun k => factorSet σ hσ hact (g, k) / factorSet σ hσ hact (g * k * g⁻¹, g)) =
      fun k => σ g * σ k * (σ g)⁻¹ * (σ (g * k * g⁻¹))⁻¹ := by
    funext k
    simp only [Function.comp_apply, map_div, inl_factorSet,
      inv_mul_cancel_right]
    simp only [div_eq_mul_inv]
    group
  rw [hinl.continuousAt_iff, e]
  exact ((continuousAt_const.mul h₁).mul continuousAt_const).mul
    (h₂.comp (f := fun k => g * k * g⁻¹) (IsTopologicalGroup.continuous_conj g).continuousAt).inv

/-- **The factor set of a section continuous near the identity is locally continuous.** If the copy
of `M` is embedded and `σ` is a normalized section, continuous at every point of a neighbourhood of
`1`, inducing the given action of `G` on `M`, then the factor set of `σ` is locally continuous. -/
theorem isLocallyContinuous_factorSet (hinl : IsInducing S.inl)
    (hσc : ∀ᶠ g in 𝓝 1, ContinuousAt σ g) : (factorSet σ hσ hact).IsLocallyContinuous := by
  rw [FactorSet.isLocallyContinuous_iff]
  constructor
  · have hmul : Tendsto (fun p : G × G => p.1 * p.2) (𝓝 1) (𝓝 1) := by
      simpa using continuous_mul.tendsto (1 : G × G)
    filter_upwards [(continuous_fst.tendsto (1 : G × G)).eventually hσc,
      (continuous_snd.tendsto (1 : G × G)).eventually hσc, hmul.eventually hσc] with p h₁ h₂ h₃
    exact continuousAt_factorSet σ hσ hact hinl h₁ h₂ h₃
  · intro g
    have hconj : Tendsto (fun k : G => g * k * g⁻¹) (𝓝 1) (𝓝 1) := by
      simpa using (IsTopologicalGroup.continuous_conj g).tendsto 1
    filter_upwards [hσc, hconj.eventually hσc] with k h₁ h₂
    exact continuousAt_factorSet_conj σ hσ hact hinl g h₁ h₂

end GroupExtension

end TauCeti
