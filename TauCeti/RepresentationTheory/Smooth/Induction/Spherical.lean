/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced.Spherical
public import TauCeti.RepresentationTheory.Smooth.Hecke.Action

/-!
# Smooth spherical vectors and Hecke eigenvalues on smooth induced representations

Building on the algebraic Iwasawa results in `TauCeti.RepresentationTheory.Coinduced.Spherical`,
this file treats smooth vectors and the integrated Hecke action when `H * K = G`:

* if `K` is an open subgroup, the unique `K`-fixed extension of any `(H ∩ K)`-fixed vector `w : W`
  to `σ.coind H.subtype` lies in `(σ.coind H.subtype).smoothVectors`;
* for a one-dimensional representation `σ : Representation A H A` and a Haar measure `μ` on `G`,
  if a `K`-fixed smooth vector `v₀` with `v₀ 1 = 1` exists (for instance when `K` is open and `σ`
  is trivial on `H ∩ K`), then every left-`K`-invariant test function `φ ∈ C_c^∞(G, A)` acts on
  `v₀` by the scalar `(φ · v₀) 1`, and for every `G`-equivariant map `Υ` from a smooth
  representation `ρ` and every `K`-fixed vector `x`, `(Υ (φ · x)) 1 = ((φ · v₀) 1) * (Υ x 1)`.

## Main results

* `Representation.existsUnique_smoothVectors_coind_le_stabilizer_val_one_eq`: when `K` is open
  and `H * K = G`, every `(H ∩ K)`-fixed vector `w : W` extends uniquely to a `K`-fixed smooth
  vector of `σ.coind H.subtype`.
* `TauCeti.HaarMeasureWithValues.integratedAction_smoothVectors_coind_eq_smul`: a left-`K`-invariant
  test function `φ` acts on a normalized `K`-fixed smooth vector `v₀` by the scalar `(φ · v₀) 1`.
* `Representation.IntertwiningMap.val_one_integratedAction_eq_mul`: for a `G`-equivariant map
  `Υ`, a `K`-fixed vector `x`, and a left-`K`-invariant test function `φ`,
  `(Υ (φ · x)) 1 = ((φ · v₀) 1) * (Υ x 1)`.

## References

* W. Casselman, *The unramified principal series of `p`-adic groups I. The spherical function*,
  Compositio Math. **40** (1980), 387–406.
* C. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §§2.4, 4.2.
-/

public section

open LocallyConstant TauCeti TauCeti.HaarMeasureWithValues

namespace Representation

section Smooth

variable {A G W : Type*} [Semiring A] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommMonoid W] [Module A W] {H K : Subgroup G} {σ : Representation A H W}

/-- **Existence and uniqueness of `K`-fixed smooth vectors in coinduction.** Under `H * K = G`,
if `K` is an open subgroup, every `(H ∩ K)`-fixed vector `w : W` extends uniquely to a `K`-fixed
vector in `(σ.coind H.subtype).smoothVectors`. -/
theorem existsUnique_smoothVectors_coind_le_stabilizer_val_one_eq
    (hHK : ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k) (hK : IsOpen (K : Set G)) {w : W}
    (hw : ∀ h : H, (h : G) ∈ K → σ h w = w) :
    ∃! f : (σ.coind H.subtype).smoothVectors.toSubmodule,
      K ≤ (σ.coind H.subtype).smoothVectors.toRepresentation.stabilizer f ∧ f.val.val 1 = w := by
  obtain ⟨f, ⟨hf, h1⟩, huniq⟩ := existsUnique_coindV_le_stabilizer_val_one_eq hHK hw
  have hsm : f ∈ (σ.coind H.subtype).smoothVectors :=
    mem_smoothVectors_iff_exists_openSubgroup.2 ⟨⟨K, hK⟩, hf⟩
  refine ⟨⟨f, hsm⟩, ⟨by simpa [Subrepresentation.stabilizer_toRepresentation] using hf, h1⟩,
    fun g ⟨hg, hg1⟩ ↦ Subtype.ext (huniq g.val
      ⟨by simpa [Subrepresentation.stabilizer_toRepresentation] using hg, hg1⟩)⟩

end Smooth

end Representation

namespace TauCeti.HaarMeasureWithValues

section HeckeAction

variable {A G : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [T2Space G]
  [SeparatelyContinuousMul G] {H K : Subgroup G} {σ : Representation A H A}

/-- **Spherical Hecke eigenaction on a normalized spherical vector.** Under `H * K = G`, a
left-`K`-invariant test function `φ` acts on a normalized `K`-fixed smooth vector `v₀` by the
scalar `(φ · v₀) 1`. -/
theorem integratedAction_smoothVectors_coind_eq_smul (μ : HaarMeasureWithValues A G)
    (hHK : ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k)
    {v₀ : (σ.coind H.subtype).smoothVectors.toSubmodule}
    (hv₀ : K ≤ (σ.coind H.subtype).smoothVectors.toRepresentation.stabilizer v₀)
    (hv₀1 : v₀.val.val 1 = 1) {φ : compactlySupported A G A}
    (hφ : ∀ k ∈ K, compactlySupportedRep A G G A k φ = φ) :
    integratedAction μ (σ.coind H.subtype).smoothVectors.toRepresentation φ v₀ =
      (integratedAction μ (σ.coind H.subtype).smoothVectors.toRepresentation φ v₀).val.val 1 •
        v₀ := by
  have hstab := le_stabilizer_integratedAction (μ := μ)
    (ρ := (σ.coind H.subtype).smoothVectors.toRepresentation) hφ v₀
  exact Subtype.ext <| Representation.coind_eq_smul_of_val_one_eq_one hHK
    (by simpa [Subrepresentation.stabilizer_toRepresentation] using hv₀) hv₀1
    (by simpa [Subrepresentation.stabilizer_toRepresentation] using hstab)

end HeckeAction

end TauCeti.HaarMeasureWithValues

namespace Representation

section HeckeAction

variable {A G : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [T2Space G]
  [SeparatelyContinuousMul G] {H K : Subgroup G} {σ : Representation A H A}

/-- **Hecke eigenvalue through an intertwiner.** Under `H * K = G`, for a `K`-fixed smooth vector
`v₀` of `σ.coind H.subtype` with `v₀ 1 = 1`, a `G`-equivariant map `Υ` from a smooth
representation `ρ` into `(σ.coind H.subtype).smoothVectors`, a `K`-fixed vector `x`, and a
left-`K`-invariant test function `φ`, `(Υ (φ · x)) 1 = ((φ · v₀) 1) * (Υ x 1)`. -/
theorem IntertwiningMap.val_one_integratedAction_eq_mul {V : Type*} [AddCommMonoid V] [Module A V]
    {ρ : Representation A G V} [ρ.IsSmooth]
    (Υ : ρ.IntertwiningMap (σ.coind H.subtype).smoothVectors.toRepresentation)
    (μ : HaarMeasureWithValues A G) (hHK : ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k)
    {v₀ : (σ.coind H.subtype).smoothVectors.toSubmodule}
    (hv₀ : K ≤ (σ.coind H.subtype).smoothVectors.toRepresentation.stabilizer v₀)
    (hv₀1 : v₀.val.val 1 = 1) {x : V} (hx : K ≤ ρ.stabilizer x)
    {φ : compactlySupported A G A} (hφ : ∀ k ∈ K, compactlySupportedRep A G G A k φ = φ) :
    (Υ (integratedAction μ ρ φ x)).val.val 1 =
      (integratedAction μ (σ.coind H.subtype).smoothVectors.toRepresentation φ v₀).val.val 1 *
        (Υ x).val.val 1 := by
  have hΥx : Υ x = (Υ x).val.val 1 • v₀ := Subtype.ext <| coind_eq_smul_of_val_one_eq_one hHK
    (by simpa [Subrepresentation.stabilizer_toRepresentation] using hv₀) hv₀1
    (by simpa [Subrepresentation.stabilizer_toRepresentation] using hx.trans (Υ.stabilizer_le x))
  rw [map_integratedAction, hΥx, map_smul,
    integratedAction_smoothVectors_coind_eq_smul μ hHK hv₀ hv₀1 hφ]
  simp [hv₀1, mul_comm]

end HeckeAction

end Representation
