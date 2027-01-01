/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Topology
public import TauCeti.RepresentationTheory.Langlands.ContinuousParameter.Basic
public import TauCeti.Topology.Algebra.Group.NoSmallSubgroups
import TauCeti.FieldTheory.KrullTopology
import TauCeti.GroupTheory.CrossedCocycle.Continuous
import TauCeti.Topology.Algebra.Nonarchimedean.Basic

/-!
# Weil parameters and Galois parameters over a topological ring

Let the absolute Galois group `Γ_F` of a field `F` act on an affine group `G` over `k` through a
homomorphism `ρ`, for example on the dual group of a reductive group over `F`, and let `Λ` be a
topological `k`-algebra. A *Galois parameter* over `Λ` is a continuous homomorphism
`Γ_F → G(Λ) ⋊ Γ_F` over `Γ_F`. If `F` is a nonarchimedean local field with Weil group `W_F`, a
*Weil parameter* over `Λ` is a continuous homomorphism `W_F → G(Λ) ⋊ W_F` over `W_F`. No
semisimplicity is required.

A Galois parameter of a local field restricts to a Weil parameter. Since `W_F` is dense in `Γ_F`, no
information is lost if `Λ` is Hausdorff. Not every Weil parameter is such a restriction, because the
image of a Galois parameter is compact.

The size of the image of inertia in `G(Λ)` depends on `Λ`. Let the action of the Weil group on `G`
have open kernel. If `G(Λ)` has no small subgroups, for example if `Λ = ℂ` and `G` is of finite type
(`TauCeti.PointTopology.hasNoSmallSubgroups`), then the `G(Λ)`-coordinate of a Weil parameter takes
finitely many values on inertia. This fails for `Λ = ℚ_ℓ` with `ℓ` different from the residue
characteristic.

If `ρ` has open kernel, then so does its restriction to the Weil group, and the Weil form
`G(Λ) ⋊ W_F` of the L-group is a topological group by `TauCeti.Langlands.LGroup.isTopologicalGroup`.
So `G(Λ)` acts on Weil parameters by conjugation.

## Main definitions

* `TauCeti.Langlands.GaloisParameter ρ Λ` and `TauCeti.Langlands.WeilParameter ρ Λ`.
* `TauCeti.Langlands.GaloisParameter.toWeilParameter`: restriction to the Weil group.

## Main results

* `TauCeti.Langlands.GaloisParameter.toWeilParameter_injective`: a Galois parameter is determined by
  its restriction to the Weil group.
* `TauCeti.Langlands.ContinuousParameter.finite_range_inertia`: the finiteness of the
  `G(Λ)`-coordinate on inertia.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.1.
* J. Tate, *Number theoretic background*, §§1, 4.
-/

public section

noncomputable section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat TauCeti.ClassFieldTheory

namespace TauCeti.Langlands

universe u

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k}

/-- The **Galois parameters** over `Λ` of a field `F`, for an action `ρ` of the absolute Galois
group of `F` on an affine group `G`: the continuous homomorphisms `Γ_F → G(Λ) ⋊ Γ_F` over `Γ_F`. -/
abbrev GaloisParameter {F : Type*} [Field F] (ρ : Field.absoluteGaloisGroup F →* Aut H)
    (Λ : Type*) [CommRing Λ] [Algebra k Λ] [TopologicalSpace Λ] : Type _ :=
  ContinuousParameter ρ Λ

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {Λ : Type*} [CommRing Λ] [Algebra k Λ] [TopologicalSpace Λ]

/-- The **Weil parameters** over `Λ` of a nonarchimedean local field `F`, for an action `ρ` of the
absolute Galois group of `F` on an affine group `G`: the continuous homomorphisms
`W_F → G(Λ) ⋊ W_F` over the Weil group `W_F`. -/
abbrev WeilParameter (ρ : Field.absoluteGaloisGroup F →* Aut H) (Λ : Type*) [CommRing Λ]
    [Algebra k Λ] [TopologicalSpace Λ] : Type _ :=
  ContinuousParameter (ρ.comp (weilToAbsolute F)) Λ

namespace GaloisParameter

variable {ρ : Field.absoluteGaloisGroup F →* Aut H}

/-- The restriction of a Galois parameter of a local field to the Weil group. -/
def toWeilParameter (φ : GaloisParameter ρ Λ) : WeilParameter ρ Λ :=
  -- The coercion of `⟨weilToAbsolute F, _⟩` to a homomorphism of groups is `weilToAbsolute F` by
  -- definition, but not syntactically. So here and below the lemmas on `comap` are used as terms.
  φ.comap ⟨weilToAbsolute F, continuous_weilToAbsolute F⟩

@[simp]
theorem toWeilParameter_apply (φ : GaloisParameter ρ Λ) (w : WeilGroup F) :
    φ.toWeilParameter w = ⟨(φ (weilToAbsolute F w)).left, w⟩ :=
  φ.comap_apply ⟨weilToAbsolute F, continuous_weilToAbsolute F⟩ w

/-- The class of the restriction to the Weil group is the restriction of the class. -/
theorem mk_toWeilParameter (φ : GaloisParameter ρ Λ) :
    ContinuousParameterClass.mk φ.toWeilParameter =
      ContinuousParameterClass.comap ⟨weilToAbsolute F, continuous_weilToAbsolute F⟩ (.mk φ) :=
  (ContinuousParameterClass.comap_mk ⟨weilToAbsolute F, continuous_weilToAbsolute F⟩ φ).symm

/-- Restriction to the Weil group commutes with change of coefficients. -/
@[simp]
theorem toWeilParameter_map {Λ' : Type*} [CommRing Λ'] [Algebra k Λ'] [TopologicalSpace Λ']
    (φ : GaloisParameter ρ Λ) (f : Λ →A[k] Λ') :
    toWeilParameter (φ.map f) = φ.toWeilParameter.map f :=
  φ.comap_map _ f

/-- Restriction to the Weil group is compatible with conjugation. -/
@[simp]
theorem toWeilParameter_smul [SeparatelyContinuousMul (LGroup ρ Λ)]
    [SeparatelyContinuousMul (LGroup (ρ.comp (weilToAbsolute F)) Λ)] (g : WithConv (H →ₐ[k] Λ))
    (φ : GaloisParameter ρ Λ) : toWeilParameter (g • φ) = g • φ.toWeilParameter :=
  ContinuousParameter.comap_smul ⟨weilToAbsolute F, continuous_weilToAbsolute F⟩ g φ

/-- **A Galois parameter over a Hausdorff ring is determined by its restriction to the Weil
group.** -/
theorem toWeilParameter_injective [T2Space Λ] :
    Function.Injective (toWeilParameter (ρ := ρ) (Λ := Λ)) :=
  ContinuousParameter.comap_injective (f := ⟨weilToAbsolute F, continuous_weilToAbsolute F⟩)
    (denseRange_weilToAbsolute F)

end GaloisParameter

/-- **Finiteness on inertia.** If `G(Λ)` has no small subgroups, for example if `Λ = ℂ` and `G` is
of finite type, and an open subgroup of inertia acts trivially on `G(Λ)`, for example if the action
of the Weil group on `G` has open kernel, then the `G(Λ)`-coordinate of a Weil parameter takes
finitely many values on inertia. -/
theorem ContinuousParameter.finite_range_inertia {σ : WeilGroup F →* Aut H}
    (hσ : IsOpen (((pointsAction σ Λ).comp (inertiaToWeil F)).ker : Set (inertiaSubgroup F)))
    (hG : HasNoSmallSubgroups (WithConv (H →ₐ[k] Λ))) (φ : ContinuousParameter σ Λ) :
    (Set.range fun τ : inertiaSubgroup F ↦ (φ (inertiaToWeil F τ)).left).Finite := by
  have : NonarchimedeanGroup (Field.absoluteGaloisGroup F) := krullTopology.instNonarchimedeanGroup
  have : CompactSpace (inertiaSubgroup F) :=
    isCompact_iff_compactSpace.1 (isClosed_inertiaSubgroup F).isCompact
  -- The restriction of the crossed cocycle to the profinite group `I_F` is locally constant.
  let c := φ.toCrossedCocycle.comap (inertiaToWeil F)
  have hc : IsLocallyConstant c := CrossedCocycle.isLocallyConstant_of_isOpen_of_hasNoSmallSubgroups
    (CrossedCocycle.continuous_comap φ.continuous_toCrossedCocycle
      (isOpenEmbedding_inertiaToWeil F).continuous) hG hσ
    fun τ hτ τ' _ ↦ by rw [c.apply_mul, MonoidHom.mem_ker.1 hτ, MulAut.one_apply]
  have hcφ : ⇑c = fun τ ↦ (φ (inertiaToWeil F τ)).left := funext fun τ ↦ by simp [c]
  exact hcφ ▸ hc.range_finite

end TauCeti.Langlands
