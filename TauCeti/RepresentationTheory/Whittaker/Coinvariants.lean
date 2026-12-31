/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinvariants.Whittaker
public import TauCeti.RepresentationTheory.Smooth.Character
public import TauCeti.RepresentationTheory.Whittaker.Model
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.RepresentationTheory.Smooth.Coinvariants.Exact

/-!
# Whittaker coinvariants of smooth representations and of `GLₙ`

Let `U` be the unipotent radical of a Borel subgroup of a reductive group `G`, let `ψ` be a
nondegenerate character of `U` and `V` a smooth representation of `G`. The linear forms on the
Whittaker coinvariants `V_{U,ψ}` (`Representation.WhittakerCoinvariants`) are the Whittaker
functionals of `V`, and by Frobenius reciprocity they are the maps from `V` to the smoothly induced
representation of `ψ`. This file proves the reciprocity for a character of any subgroup, and the
comparison with the Whittaker functionals for `GLₙ₊₁`.

Whittaker coinvariants are right exact. If `ψ` is a smooth character and `U` is a directed union of
compact subgroups with pro-order invertible in the ring of coefficients, they are exact on smooth
representations.

## Main definitions

* `Representation.WhittakerCoinvariants.dualEquivCoind`: for a smooth representation of `G` and a
  character `ψ` of a subgroup `H`, the linear forms on `V_{H,ψ}` are the intertwining maps from `V`
  to the smooth induction of `ψ`.
* `Representation.whittakerFunctionalsEquivDual`: the Whittaker functionals of a
  representation of `GLₙ₊₁(R)` are the linear forms on its Whittaker coinvariants.

## Main results

* `Representation.WhittakerCoinvariants.map_injective_of_isSmooth`: for a smooth character `ψ`, left
  exactness on smooth representations.
* `Representation.isWhittakerGeneric_iff_nontrivial_whittakerCoinvariants`: over a field, a
  representation of `GLₙ₊₁(R)` is generic exactly when its Whittaker coinvariants are nonzero.
* `Representation.finrank_whittakerFunctionals`: over a field, the spaces of Whittaker functionals
  and of Whittaker coinvariants have the same `finrank`, which is `0` in infinite dimension.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive `p`-adic groups I*,
  Ann. Sci. École Norm. Sup. (4) 10 (1977), 441–472, §1.8.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer (2006), §8 and §36.
-/

public section

open Module TauCeti

namespace Representation

section Smooth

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

/-- **Frobenius reciprocity for the Whittaker coinvariants.** Let `ρ` be a smooth representation of
`G` and `ψ` a character of a subgroup `H`. The linear forms on the Whittaker coinvariants `V_{H,ψ}`
are the intertwining maps from `ρ` to the smooth induction of `ψ`, the space of smooth functions `f`
on `G` with `f (h g) = ψ h * f g`. The form `ℓ` corresponds to `v ↦ (g ↦ ℓ [ρ g v])`. -/
def WhittakerCoinvariants.dualEquivCoind (ρ : Representation k G V) [IsSmooth ρ] {H : Subgroup G}
    (ψ : H →* kˣ) :
    Dual k (WhittakerCoinvariants (ρ.comp H.subtype) ψ) ≃ₗ[k]
      IntertwiningMap ρ
        ((ofLinearCharacter ψ).coind H.subtype).smoothVectors.toRepresentation :=
  ((dualEquiv _ ψ).trans (coindLiftEquiv H.subtype ρ (ofLinearCharacter ψ))).trans
    { toFun f := f.liftSmoothVectors
      invFun f := (Subrepresentation.subtype _).comp f
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp
      left_inv f := f.subtype_comp_liftSmoothVectors
      right_inv f := (IntertwiningMap.liftSmoothVectors_unique _ f rfl).symm }

/-- The function on `G` attached to a linear form `ℓ` on `V_{H,ψ}` and a vector `v` is
`g ↦ ℓ [ρ g v]`. -/
@[simp]
theorem WhittakerCoinvariants.dualEquivCoind_apply_apply_val_val (ρ : Representation k G V)
    [IsSmooth ρ] {H : Subgroup G} (ψ : H →* kˣ)
    (ℓ : Dual k (WhittakerCoinvariants (ρ.comp H.subtype) ψ)) (v : V) (g : G) :
    (dualEquivCoind ρ ψ ℓ v).val.val g = ℓ (mk _ ψ (ρ g v)) := by
  simp [dualEquivCoind]

/-- The linear form on `V_{H,ψ}` attached to an intertwining map `Φ` from `ρ` to the smooth
induction of `ψ` sends the class of `v` to the value of `Φ v` at `1`. -/
@[simp]
theorem WhittakerCoinvariants.dualEquivCoind_symm_apply_mk (ρ : Representation k G V)
    [IsSmooth ρ] {H : Subgroup G} (ψ : H →* kˣ)
    (Φ : IntertwiningMap ρ
      ((ofLinearCharacter ψ).coind H.subtype).smoothVectors.toRepresentation) (v : V) :
    (dualEquivCoind ρ ψ).symm Φ (mk _ ψ v) = (Φ v).val.val 1 := by
  obtain ⟨ℓ, rfl⟩ := (dualEquivCoind ρ ψ).surjective Φ
  simp

end Smooth

section GeneralLinearGroup

variable {R k V : Type*} [Ring R] {n : ℕ}

open UpperUnitriangularGroup

/-- **Whittaker functionals are the linear forms on the Whittaker coinvariants**, for a
representation of `GLₙ₊₁(R)` and an additive character `ψ` of `R`. The coinvariants are those of
the group of upper unitriangular matrices for the character `u ↦ ψ (∑ᵢ uᵢ,ᵢ₊₁)`. -/
def whittakerFunctionalsEquivDual [CommRing k] [AddCommGroup V] [Module k V]
    (ρ : Representation k (GL (Fin (n + 1)) R) V) (ψ : AddChar R kˣ) :
    ρ.whittakerFunctionals ψ ≃ₗ[k]
      Dual k (WhittakerCoinvariants (ρ.comp (upperUnitriangularGroup (Fin (n + 1)) R).subtype)
        (adjacentChar ψ 1)) :=
  (whittakerFunctionalsIntertwiningMapEquiv ρ ψ).trans (WhittakerCoinvariants.dualEquiv _ _).symm

/-- The linear form of a Whittaker functional `ℓ` sends the class of `v` to `ℓ v`. -/
@[simp]
theorem whittakerFunctionalsEquivDual_apply_mk [CommRing k] [AddCommGroup V] [Module k V]
    (ρ : Representation k (GL (Fin (n + 1)) R) V) (ψ : AddChar R kˣ)
    (ℓ : ρ.whittakerFunctionals ψ) (v : V) :
    ρ.whittakerFunctionalsEquivDual ψ ℓ (WhittakerCoinvariants.mk _ _ v) = (ℓ : Dual k V) v := by
  simp [whittakerFunctionalsEquivDual]

/-- The Whittaker functional of a linear form `f` on the Whittaker coinvariants sends `v` to the
value of `f` at the class of `v`. -/
@[simp]
theorem coe_whittakerFunctionalsEquivDual_symm_apply [CommRing k] [AddCommGroup V] [Module k V]
    (ρ : Representation k (GL (Fin (n + 1)) R) V) (ψ : AddChar R kˣ)
    (f : Dual k (WhittakerCoinvariants
      (ρ.comp (upperUnitriangularGroup (Fin (n + 1)) R).subtype) (adjacentChar ψ 1))) (v : V) :
    ((ρ.whittakerFunctionalsEquivDual ψ).symm f : Dual k V) v =
      f (WhittakerCoinvariants.mk _ _ v) := by
  simp [whittakerFunctionalsEquivDual]

variable [Field k] [AddCommGroup V] [Module k V]
  {ρ : Representation k (GL (Fin (n + 1)) R) V} {ψ : AddChar R kˣ}

/-- Over a field, a representation of `GLₙ₊₁(R)` is generic exactly when its Whittaker coinvariants
are nonzero. -/
theorem isWhittakerGeneric_iff_nontrivial_whittakerCoinvariants :
    ρ.IsWhittakerGeneric ψ ↔
      Nontrivial (WhittakerCoinvariants
        (ρ.comp (upperUnitriangularGroup (Fin (n + 1)) R).subtype) (adjacentChar ψ 1)) := by
  rw [isWhittakerGeneric_iff_ne_bot, ← Submodule.nontrivial_iff_ne_bot,
    (ρ.whittakerFunctionalsEquivDual ψ).toEquiv.nontrivial_congr, nontrivial_dual_iff]

variable (ρ ψ) in
/-- Over a field, the spaces of Whittaker functionals and of Whittaker coinvariants have the same
`finrank`. If the coinvariants are finite-dimensional, this is an equality of dimensions. Otherwise
both sides are `0` by convention, although the space of functionals, being the dual of the
coinvariants, has the larger dimension. -/
theorem finrank_whittakerFunctionals :
    finrank k (ρ.whittakerFunctionals ψ) =
      finrank k (WhittakerCoinvariants
        (ρ.comp (upperUnitriangularGroup (Fin (n + 1)) R).subtype) (adjacentChar ψ 1)) := by
  rw [(ρ.whittakerFunctionalsEquivDual ψ).finrank_eq, Subspace.dual_finrank_eq]

end GeneralLinearGroup

end Representation
