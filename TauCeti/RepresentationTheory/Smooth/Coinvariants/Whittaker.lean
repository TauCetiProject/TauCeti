/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced.Reciprocity
public import TauCeti.RepresentationTheory.Coinvariants.Whittaker
public import TauCeti.RepresentationTheory.Smooth.Character
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.RepresentationTheory.Smooth.Coinvariants.Exact

/-!
# Whittaker coinvariants of smooth representations

Let `V` be a smooth representation of a topological group `G`, and `ψ` a character of a group `H`
with a homomorphism `H → G`, such as the unipotent radical of a Borel subgroup of a reductive group.
By Frobenius reciprocity the linear forms on the Whittaker coinvariants `V_{H,ψ}`
(`Representation.WhittakerCoinvariants`) are the maps from `V` to the smoothly induced
representation of `ψ`.

Whittaker coinvariants are right exact. If `ψ` is a smooth character and `H = G` is a directed union
of compact subgroups with pro-order invertible in the ring of coefficients, they are exact on smooth
representations.

## Main definitions

* `Representation.WhittakerCoinvariants.dualEquivSmoothVectorsCoind`: for a smooth
  representation of `G` and a character `ψ` of a group `H` mapping to `G`, the linear forms on
  `V_{H,ψ}` are the intertwining maps from `V` to the smooth induction of `ψ`.

## Main results

* `Representation.WhittakerCoinvariants.map_injective_of_isSmooth`: for a smooth character `ψ`, left
  exactness on smooth representations.
* `Representation.instIsSmoothToWhittakerCoinvariants`: for a normal subgroup, the Whittaker
  coinvariants are a smooth representation of every subgroup which fixes the character.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive `p`-adic groups I*,
  Ann. Sci. École Norm. Sup. (4) 10 (1977), 441–472, §1.8.
-/

public section

open Module TauCeti

namespace Representation

variable {k G V W ι : Type*} [CommRing k] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : Representation k G V} {σ : Representation k G W}
  {K : ι → Subgroup G} [∀ i, CompactSpace (K i)]

/-- **Whittaker coinvariants are left exact on smooth representations.** Let `U` be the union of a
directed family of compact subgroups with pro-order invertible in `k`, and let `ψ` be a smooth
character of `U`. An injective map into a smooth representation of `U` is injective on Whittaker
coinvariants. -/
theorem WhittakerCoinvariants.map_injective_of_isSmooth [IsSmooth σ] {ψ : G →* kˣ}
    (hψ : IsSmoothCharacter ψ) {f : IntertwiningMap ρ σ} (hf : Function.Injective f)
    (hK : Directed (· ≤ ·) K) (hU : ⨆ i, K i = ⊤) (hk : ∀ i, HasUnitProOrder k (K i)) :
    Function.Injective (map ψ f) := by
  have : IsSmooth ρ := .of_injective f hf
  have := hψ.inv.isSmooth_charTwist ρ
  have := hψ.inv.isSmooth_charTwist σ
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective _ x
  have htop : Function.Surjective (⊤ : Subgroup G).subtype := fun g ↦ ⟨⟨g, Subgroup.mem_top g⟩, rfl⟩
  have h := (IntertwiningMap.charTwistLinearEquiv ψ⁻¹ f).apply_mem_coinvariantsKer_iff_of_injective
    (by simpa using hf) hK hU.symm hk (v := v)
  rw [coinvariantsKer_comp_of_surjective _ _ htop, coinvariantsKer_comp_of_surjective _ _ htop,
    IntertwiningMap.coe_charTwistLinearEquiv] at h
  rw [map_mk, Coinvariants.mk_eq_zero, h] at hx
  exact (Coinvariants.mk_eq_zero _).2 hx

/-- The Whittaker coinvariants of a smooth representation, for a character of a normal subgroup, are
a smooth representation of every subgroup which fixes the character. -/
instance instIsSmoothToWhittakerCoinvariants [IsSmooth ρ] {N : Subgroup G} [N.Normal] {θ : N →* kˣ}
    {H : Subgroup G} (hθ : ∀ h ∈ H, ∀ n, θ (MulAut.conjNormal h n) = θ n) :
    IsSmooth (ρ.toWhittakerCoinvariants hθ) :=
  have : IsSmooth (ρ.comp H.subtype) := IsSmooth.comp continuous_subtypeVal
  IsSmooth.of_surjective _ (ρ.toWhittakerCoinvariantsMkQ_surjective hθ)

/-- **Frobenius reciprocity for the Whittaker coinvariants.** Let `ρ` be a smooth representation of
`G`, let `φ : H → G` be a homomorphism, such as the inclusion of a subgroup, and `ψ` a character of
`H`. The linear forms on the Whittaker coinvariants `V_{H,ψ}` are the intertwining maps from `ρ` to
the smooth induction of `ψ` along `φ`, the space of smooth functions `f` on `G` with
`f (φ h * g) = ψ h * f g`. The form `ℓ` corresponds to `v ↦ (g ↦ ℓ [ρ g v])`. -/
def WhittakerCoinvariants.dualEquivSmoothVectorsCoind (ρ : Representation k G V) [IsSmooth ρ]
    {H : Type*} [Monoid H] (φ : H →* G) (ψ : H →* kˣ) :
    Dual k (WhittakerCoinvariants (ρ.comp φ) ψ) ≃ₗ[k]
      IntertwiningMap ρ ((ofLinearCharacter ψ).coind φ).smoothVectors.toRepresentation :=
  dualEquiv _ ψ ≪≫ₗ coindLiftEquiv φ ρ (ofLinearCharacter ψ) ≪≫ₗ
    IntertwiningMap.liftSmoothVectorsEquiv ρ _

/-- The function on `G` attached to a linear form `ℓ` on `V_{H,ψ}` and a vector `v` is
`g ↦ ℓ [ρ g v]`. -/
@[simp]
theorem WhittakerCoinvariants.dualEquivSmoothVectorsCoind_apply_apply_val_val
    (ρ : Representation k G V) [IsSmooth ρ] {H : Type*} [Monoid H] (φ : H →* G) (ψ : H →* kˣ)
    (ℓ : Dual k (WhittakerCoinvariants (ρ.comp φ) ψ)) (v : V) (g : G) :
    (dualEquivSmoothVectorsCoind ρ φ ψ ℓ v).val.val g = ℓ (mk _ ψ (ρ g v)) := by
  simp [dualEquivSmoothVectorsCoind]

/-- The linear form on `V_{H,ψ}` attached to an intertwining map `Φ` from `ρ` to the smooth
induction of `ψ` sends the class of `v` to the value of `Φ v` at `1`. -/
@[simp]
theorem WhittakerCoinvariants.dualEquivSmoothVectorsCoind_symm_apply_mk (ρ : Representation k G V)
    [IsSmooth ρ] {H : Type*} [Monoid H] (φ : H →* G) (ψ : H →* kˣ)
    (Φ : IntertwiningMap ρ ((ofLinearCharacter ψ).coind φ).smoothVectors.toRepresentation) (v : V) :
    (dualEquivSmoothVectorsCoind ρ φ ψ).symm Φ (mk _ ψ v) = (Φ v).val.val 1 := by
  obtain ⟨ℓ, rfl⟩ := (dualEquivSmoothVectorsCoind ρ φ ψ).surjective Φ
  simp

end Representation
