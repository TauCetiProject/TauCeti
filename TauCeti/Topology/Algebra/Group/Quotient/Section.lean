/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.GroupTheory.Coset.Basic
import TauCeti.Topology.Compactness.LocallyCompact

/-!
# Continuous right-coset factorizations

For a topological group `G`, a continuous section `s` of `G → G ⧸ H` gives the continuous map
`g ↦ (s (g H))⁻¹ * g` to `H`. It can be normalized to send the identity coset to `1`, and it gives
continuous maps `w : G → H` and `r : G → G` with `g = w g * r g`, where `w` is `H`-equivariant, `r`
is constant on right cosets, and `w 1 = 1`. For an open subgroup the quotient is discrete, so
`Quotient.out` supplies such a section. The same factorization `g = φ (w g) * σ (p g)` exists
along an embedding `φ : J → G` onto the kernel of a continuous homomorphism `p : G → Q` with a
continuous section `σ`, such as the determinant `GL_n(R) → Rˣ` with kernel `SL_n(R)`.

If a continuous map `φ : J → H` into a locally compact space `H` admits a continuous
`J`-equivariant map `w : H → J` with `w (φ j * h) = j * w h`, then `h ↦ w h * (w 1)⁻¹` is a
continuous left inverse to `φ`, so `J` is locally compact
(`TauCeti.locallyCompactSpace_of_equivariant_map`).

## Main results

* `QuotientGroup.continuous_sectionOffset`: the offset `(s (g H))⁻¹ * g` of `g` from a section `s`
  is continuous in `g` if `q ↦ (s q)⁻¹` is continuous.
* `Subgroup.exists_continuous_section_one_eq_one_of_section`: a continuous section of the quotient
  map can be normalized at the identity coset.
* `Subgroup.exists_continuous_rightCosetFactorization_of_section`: factorization from any
  continuous section of the quotient map.
* `Subgroup.exists_continuous_rightCosetFactorization_of_isOpen`: factorization for an open
  subgroup of any topological group.
* `MonoidHom.exists_continuous_rightCosetFactorization_of_range_eq_ker`: factorization along an
  embedding onto the kernel of a continuous homomorphism with a continuous section.
* `TauCeti.locallyCompactSpace_of_equivariant_map`: local compactness transfers back along a
  continuous map admitting a continuous equivariant map.
-/

public section

/-- The offset `(s (g H))⁻¹ * g` of `g` from a section `s` of `G → G ⧸ H` is continuous in `g` if
the inverses of the representatives are continuous. For a topological group this is continuity of
`s`; for `H` open it holds without continuity of inversion on `G`. -/
@[to_additive /-- The offset `-s (g + H) + g` of `g` from a section `s` of `G → G ⧸ H` is continuous
in `g` if the negatives of the representatives are continuous. For a topological group this is
continuity of `s`; for `H` open it holds without continuity of negation on `G`. -/]
theorem QuotientGroup.continuous_sectionOffset {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] {H : Subgroup G} {s : G ⧸ H → G} (hs : ∀ q, (s q : G ⧸ H) = q)
    (hs_inv : Continuous fun q => (s q)⁻¹) : Continuous (sectionOffset s hs) :=
  continuous_induced_rng.2 <| ((hs_inv.comp QuotientGroup.continuous_mk).mul continuous_id).congr
    fun g => (coe_sectionOffset s hs g).symm

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- **Normalizing a continuous section.** If `s` is a continuous section of `G → G ⧸ H`, then so is
`t x = s x * (s ⟦1⟧)⁻¹`, and `t ⟦1⟧ = 1`. -/
theorem exists_continuous_section_one_eq_one_of_section [ContinuousMul G]
    (H : Subgroup G) (s : G ⧸ H → G) (hs_cont : Continuous s)
    (hs_sec : ∀ x : G ⧸ H, (QuotientGroup.mk (s x) : G ⧸ H) = x) :
    ∃ t : G ⧸ H → G, Continuous t ∧ (∀ x : G ⧸ H, (QuotientGroup.mk (t x) : G ⧸ H) = x) ∧
      t (QuotientGroup.mk 1) = 1 := by
  have hs₁ : s (QuotientGroup.mk 1) ∈ H := by
    simpa using QuotientGroup.eq.mp (hs_sec (QuotientGroup.mk 1))
  exact ⟨fun x => s x * (s (QuotientGroup.mk 1))⁻¹, hs_cont.mul continuous_const,
    fun x => by rw [QuotientGroup.mk_mul_of_mem _ (H.inv_mem hs₁), hs_sec], mul_inv_cancel _⟩

variable [IsTopologicalGroup G]

/-- **The right-coset factorization from a continuous section.** If `s` is a continuous section of
`G → G ⧸ H`, then every `g : G` factors as `g = w g * r g` with `w g ∈ H`, where `w` is
`H`-equivariant, `r g` depends only on the right coset `H * g`, both `w` and `r` are continuous, and
the factorization is normalized: `w 1 = 1`. -/
theorem exists_continuous_rightCosetFactorization_of_section (H : Subgroup G)
    (s : G ⧸ H → G) (hs_cont : Continuous s)
    (hs_sec : ∀ x : G ⧸ H, (QuotientGroup.mk (s x) : G ⧸ H) = x) :
    ∃ (w : G → H) (r : G → G), Continuous w ∧ Continuous r ∧
      (∀ g : G, (w g : G) * r g = g) ∧
      (∀ (h : H) (g : G), w ((h : G) * g) = h * w g) ∧
      (∀ (h : H) (g : G), r ((h : G) * g) = r g) ∧ w 1 = 1 := by
  -- Normalize `s` to a section `t` with `t ⟦1⟧ = 1`, then take `w g = g * t ⟦g⁻¹⟧` and
  -- `r g = (t ⟦g⁻¹⟧)⁻¹`: inverting exchanges left and right cosets, so `r g` lies in `H * g` and
  -- depends only on that right coset.
  obtain ⟨t, ht_cont, ht_sec, ht_one⟩ :=
    H.exists_continuous_section_one_eq_one_of_section s hs_cont hs_sec
  have hmem (g : G) : g * t (QuotientGroup.mk g⁻¹) ∈ H := by
    simpa using QuotientGroup.eq.mp (ht_sec (QuotientGroup.mk g⁻¹)).symm
  have hcoset (h : H) (g : G) :
      (QuotientGroup.mk ((h : G) * g)⁻¹ : G ⧸ H) = QuotientGroup.mk g⁻¹ := by
    rw [mul_inv_rev, QuotientGroup.mk_mul_of_mem _ (H.inv_mem h.property)]
  have hcont : Continuous fun g : G => t (QuotientGroup.mk g⁻¹) :=
    ht_cont.comp (QuotientGroup.continuous_mk.comp continuous_inv)
  refine ⟨fun g => ⟨g * t (QuotientGroup.mk g⁻¹), hmem g⟩, fun g => (t (QuotientGroup.mk g⁻¹))⁻¹,
    continuous_induced_rng.2 (continuous_id.mul hcont), hcont.inv, fun g => by simp,
    fun h g => Subtype.ext ?_, fun h g => by simp only [hcoset], Subtype.ext (by simp [ht_one])⟩
  simp only [hcoset, mul_assoc, Subgroup.coe_mul]

/-- **The right-coset factorization for an open subgroup.** For an open subgroup `H` of a
topological group `G`, every `g : G` factors as `g = w g * r g` with `w g ∈ H`, where `w` is
`H`-equivariant, `r g` depends only on the right coset `H * g`, both `w` and `r` are continuous, and
`w 1 = 1`. No compactness is needed: the coset space `G ⧸ H` is discrete, so the choice of
representatives `Quotient.out` is already a continuous section. -/
theorem exists_continuous_rightCosetFactorization_of_isOpen (H : Subgroup G)
    (hH : IsOpen (H : Set G)) :
    ∃ (w : G → H) (r : G → G), Continuous w ∧ Continuous r ∧
      (∀ g : G, (w g : G) * r g = g) ∧
      (∀ (h : H) (g : G), w ((h : G) * g) = h * w g) ∧
      (∀ (h : H) (g : G), r ((h : G) * g) = r g) ∧ w 1 = 1 :=
  have := QuotientGroup.discreteTopology hH
  H.exists_continuous_rightCosetFactorization_of_section Quotient.out
    continuous_of_discreteTopology QuotientGroup.out_eq'

end Subgroup

namespace MonoidHom

variable {J G Q : Type*} [Group J] [TopologicalSpace J] [Group G] [TopologicalSpace G]
  [ContinuousMul G] [ContinuousInv G] [Group Q] [TopologicalSpace Q]

/-- **The right-coset factorization along an extension with a continuous section.** Let
`φ : J →* G` be a topological embedding whose range is the kernel of a continuous homomorphism
`p : G →* Q`, and let `σ : Q → G` be a continuous map, not necessarily a homomorphism, with
`p (σ (p g)) = p g` for every `g`, for instance a continuous right inverse of `p`. Then every
`g : G` factors as `g = φ (w g) * σ (p g)`, where `w : G → J` is continuous and `J`-equivariant:
`w (φ j * g) = j * w g`. -/
theorem exists_continuous_rightCosetFactorization_of_range_eq_ker (φ : J →* G)
    (hφ : Topology.IsEmbedding φ) (p : G →* Q) (hp : Continuous p) (hφp : φ.range = p.ker)
    (σ : Q → G) (hσ : Continuous σ) (hpσ : ∀ g, p (σ (p g)) = p g) :
    ∃ w : G → J, Continuous w ∧ (∀ (j : J) (g : G), w (φ j * g) = j * w g) ∧
      ∀ g, φ (w g) * σ (p g) = g := by
  -- `g * (σ (p g))⁻¹` lies in the kernel of `p`, which is the range of the embedding `φ`
  have hmem (g : G) : g * (σ (p g))⁻¹ ∈ Set.range φ := by
    rw [← MonoidHom.coe_range, hφp, SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, hpσ,
      mul_inv_cancel]
  let w : G → J := fun g ↦ hφ.toHomeomorph.symm ⟨g * (σ (p g))⁻¹, hmem g⟩
  have hφw (g : G) : φ (w g) = g * (σ (p g))⁻¹ :=
    congrArg Subtype.val (hφ.toHomeomorph.apply_symm_apply ⟨g * (σ (p g))⁻¹, hmem g⟩)
  have hpφ (j : J) : p (φ j) = 1 := by
    rw [← MonoidHom.mem_ker, ← hφp]
    exact ⟨j, rfl⟩
  refine ⟨w, hφ.toHomeomorph.symm.continuous.comp
    ((continuous_id.mul (hσ.comp hp).inv).subtype_mk hmem), fun j g ↦ hφ.injective ?_,
    fun g ↦ by rw [hφw, inv_mul_cancel_right]⟩
  rw [hφw, map_mul, map_mul, hφw, hpφ, one_mul, mul_assoc]

end MonoidHom

namespace TauCeti

/-- If `φ : J → H` is continuous into a locally compact space `H` with `1` and multiplication,
and admits a continuous `J`-equivariant map `w : H → J` with `w (φ j * h) = j * w h`, then `J`
is locally compact (since `h ↦ w h * (w 1)⁻¹` is a continuous left inverse to `φ`). -/
theorem locallyCompactSpace_of_equivariant_map
    {J H : Type*} [Group J] [TopologicalSpace J] [ContinuousMul J]
    [MulOneClass H] [TopologicalSpace H] [LocallyCompactSpace H]
    {φ : J → H} (hφ : Continuous φ) {w : H → J} (hwc : Continuous w)
    (hw : ∀ (j : J) (h : H), w (φ j * h) = j * w h) :
    LocallyCompactSpace J :=
  locallyCompactSpace_of_leftInverse hφ (hwc.mul continuous_const) fun j ↦ by
    simpa [mul_one] using congrArg (· * (w 1)⁻¹) (hw j 1)

end TauCeti
