/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Center.Distribution
public import TauCeti.RepresentationTheory.Smooth.CompactSupport.Distribution

/-!
# The smooth centre is the space of essentially compact invariant distributions

Let `G` be a topological group and `A` a commutative ring. A distribution `D` on `G`, an
`A`-linear map `C_c^∞(G, A) → A` (`TauCeti.LocallyConstantDistribution`), convolves a test
function `f` into the function `(D * f)(x) = D(g ↦ f(g⁻¹ x))`
(`TauCeti.LocallyConstantDistribution.convolution`). The conjugation invariant, essentially
compact distributions form the `A`-submodule
`TauCeti.LocallyConstantDistribution.essentiallyCompactInvariant A G A`; this general theory is in
`TauCeti.RepresentationTheory.Smooth.CompactSupport.Distribution`.

The distribution `z(f) = (z * f^∨)(1)` of an element `z` of the smooth centre `Z(G, A)`
(`TauCeti.SmoothCenter.toDistribution`) is conjugation invariant and essentially compact, since
`toDistribution z * f` is the test function `z * f`
(`TauCeti.SmoothCenter.convolution_toDistribution`). The main result is the converse, for a
locally profinite group `G` and any commutative ring `A`: the realization identifies the smooth
centre with the essentially compact invariant distributions
(`TauCeti.SmoothCenter.range_toDistribution`, `TauCeti.SmoothCenter.toDistributionEquiv`),

`Z(G, A) ≃ {D | D conjugation invariant and essentially compact}`.

The inverse (`TauCeti.SmoothCenter.ofDistribution`) is Bernstein's formula. For a compact open
subgroup `K`, essential compactness makes `x ↦ D(1_{xK})` finitely supported on `G ⧸ K`, giving the
element `∑_{xK} D(1_{xK}) [xK]` of `A[G ⧸ K]`
(`TauCeti.LocallyConstantDistribution.cosetValues`). On a vector `v` fixed by `K` the element of
the centre attached to `D` acts as

`z_V(v) = ∑_{xK ∈ G ⧸ K} D(1_{xK}) x v`

(`TauCeti.SmoothCenter.ofDistribution_app_apply`). Three facts make this a well-defined element of
the centre (`TauCeti.SmoothCenter.ofCosetFamily`).

* On a test function `F` fixed by `K` under left translation, `D * F = ∑_{xK} D(1_{xK}) λ_x F`
  (`TauCeti.LocallyConstantDistribution.convolution_eq_cosetLift`), because `g ↦ F(g⁻¹ y)` is
  constant on the cosets `gK`. This needs only linearity of `D`.
* Conjugation invariance makes `D * ·` commute with left translation
  (`TauCeti.LocallyConstantDistribution.IsConjInvariant.convolution_compactlySupportedRep`).
* Applying both to the coset indicators shows that the coset elements of a smaller level `K'` map
  to those of `K`, compatibly with translation
  (`TauCeti.LocallyConstantDistribution.cosetLift_cosetValues`), so the formula does not depend on
  `K`, and it is `G`-equivariant.

No invertibility of pro-orders in `A` is needed, in contrast to the description of `Z(G, A)` as an
inverse limit of centres of Hecke algebras (`TauCeti.SmoothCenter.levelCenterEquiv`).

## Main definitions

* `TauCeti.SmoothCenter.ofDistribution`: the element of the smooth centre attached to an
  essentially compact invariant distribution.
* `TauCeti.SmoothCenter.toDistributionEquiv`: the isomorphism of `Z(G, A)` with the essentially
  compact invariant distributions.

## Main results

* `TauCeti.SmoothCenter.convolution_toDistribution`: `toDistribution z * f = z * f`.
* `TauCeti.SmoothCenter.ofDistribution_app_apply`: `z_V(v) = ∑_{xK} D(1_{xK}) x v` for `v` fixed
  by `K`.
* `TauCeti.SmoothCenter.convolution_ofDistribution`,
  `TauCeti.SmoothCenter.toDistribution_ofDistribution`: the element attached to `D` convolves by
  `D` and has distribution `D`.
* `TauCeti.SmoothCenter.range_toDistribution`: the image of the distribution realization is the
  submodule of essentially compact invariant distributions.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §1.8, p. 8 (the centre as essentially compact invariant
  distributions).
* D. Hansen, *Excursion operators and the stable Bernstein center*, Forum of Mathematics, Pi 14
  (2026), e10, §1.1, pp. 1–2 (the smooth Bernstein centre realized as essentially compact
  invariant distributions, with the convention `z(f) = (z * f^∨)(1)`).
-/

public section

noncomputable section

open CategoryTheory Representation LocallyConstant MonoidAlgebra

universe u v

namespace TauCeti

variable {A : Type u} {G : Type v} [Group G] [TopologicalSpace G]

namespace SmoothCenter

open LocallyConstantDistribution

variable [CommRing A]

/-! ### The distribution of a central element is invariant and essentially compact -/

section TopologicalGroup

variable [IsTopologicalGroup G]

/-- **The convolution of the distribution of `z` is central convolution by `z`**:
`toDistribution z * f = z * f`. -/
@[simp]
theorem convolution_toDistribution (z : SmoothCenter.{max u v} A G)
    (f : compactlySupported A G A) :
    (toDistribution z).convolution f = ⇑(convolution z f : LocallyConstant G A) :=
  funext fun x ↦ by
    rw [LocallyConstantDistribution.convolution_apply]
    exact (convolution_apply_eq_toDistribution z f x fun g ↦ by simp).symm

/-- The distribution of an element of the smooth centre is conjugation invariant. -/
theorem isConjInvariant_toDistribution (z : SmoothCenter.{max u v} A G) :
    (toDistribution z).IsConjInvariant :=
  isConjInvariant_iff.2 (toDistribution_conj z)

/-- The distribution of an element of the smooth centre is essentially compact. -/
theorem isEssentiallyCompact_toDistribution (z : SmoothCenter.{max u v} A G) :
    (toDistribution z).IsEssentiallyCompact := isEssentiallyCompact_iff.2 fun f ↦ by
  rw [convolution_toDistribution]
  exact mem_compactlySupported.1 (convolution z f).property

end TopologicalGroup

/-! ### The element of the centre attached to an invariant essentially compact distribution -/

section OfDistribution

variable [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G]
  {D : LocallyConstantDistribution A G A} (hconj : D.IsConjInvariant) (hD : D.IsEssentiallyCompact)

/-- **The element of the smooth centre attached to an invariant essentially compact
distribution** `D`: on a vector `v` fixed by a compact open subgroup `K` it acts as
`∑_{xK} D(1_{xK}) x v` (`TauCeti.SmoothCenter.ofDistribution_app_apply`). Its distribution is `D`
(`TauCeti.SmoothCenter.toDistribution_ofDistribution`). -/
def ofDistribution : SmoothCenter.{max u v} A G :=
  ofCosetFamily (𝒦 := {K | IsCompact (K : Set G)})
    (fun U ↦ (Subgroup.isOpen_iff_exists_isCompact_openSubgroup_le (U : Subgroup G)).1 U.isOpen)
    (fun _ hK ↦ D.cosetValues hK hD)
    fun _ hK _ hK' _ g hg ↦ cosetLift_cosetValues hK hD hconj hK' g hg

/-- **Bernstein's formula for the action of a distribution**: on a vector `v` fixed by a compact
open subgroup `K`, the element of the centre attached to `D` acts as `∑_{xK} D(1_{xK}) x v`, the
image of the coset values of `D` under `A[G ⧸ K] → V`, `xK ↦ x v`. -/
theorem ofDistribution_app_apply (V : SmoothRep.{max u v} A G) {K : OpenSubgroup G}
    (hK : IsCompact (K : Set G)) {v : V.obj} (hv : (K : Subgroup G) ≤ V.obj.ρ.stabilizer v) :
    ((ofDistribution hconj hD).app V).hom.hom v =
      V.obj.ρ.cosetLift _ v hv (D.cosetValues hK hD) :=
  ofCosetFamily_app_apply _ _ _ V hK hv

/-- **The element of the centre attached to `D` convolves by `D`**: `ofDistribution D * f = D * f`.
-/
@[simp]
theorem convolution_ofDistribution (f : compactlySupported A G A) :
    ⇑(convolution (ofDistribution hconj hD) f : LocallyConstant G A) = D.convolution f := by
  obtain ⟨K, hK, hf⟩ := mem_smoothVectors_iff_exists_isCompact_openSubgroup.1
    (IsSmooth.mem_smoothVectors (ρ := compactlySupportedRep A G G A) f)
  rw [convolution_apply, ofDistribution_app_apply hconj hD _ hK hf,
    convolution_eq_cosetLift hK hD hf]

/-- **The distribution of the element of the centre attached to `D` is `D`.** -/
@[simp]
theorem toDistribution_ofDistribution : toDistribution (ofDistribution hconj hD) = D :=
  LocallyConstantDistribution.ext fun f ↦ by
    rw [toDistribution_apply, convolution_ofDistribution]
    exact D.convolution_apply_of_forall_eq fun g ↦ by simp

/-- The element of the centre attached to the distribution of `z` is `z`. -/
@[simp]
theorem ofDistribution_toDistribution (z : SmoothCenter.{max u v} A G) :
    ofDistribution (isConjInvariant_toDistribution z) (isEssentiallyCompact_toDistribution z) =
      z :=
  toDistribution_injective (toDistribution_ofDistribution _ _)

end OfDistribution

/-! ### The image of the distribution realization -/

section Range

variable [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G]

/-- **The smooth centre is the space of essentially compact invariant distributions**: on a locally
profinite group, the distributions of the elements of `Z(G, A)` are exactly the conjugation
invariant, essentially compact distributions. -/
theorem range_toDistribution :
    LinearMap.range (toDistribution (A := A) (G := G)) = essentiallyCompactInvariant A G A :=
  le_antisymm
    (LinearMap.range_le_iff_comap.2 <| Submodule.eq_top_iff'.2 fun z ↦
      mem_essentiallyCompactInvariant.2
        ⟨isConjInvariant_toDistribution z, isEssentiallyCompact_toDistribution z⟩)
    fun _ hD ↦ ⟨ofDistribution (mem_essentiallyCompactInvariant.1 hD).1
      (mem_essentiallyCompactInvariant.1 hD).2, toDistribution_ofDistribution _ _⟩

variable (A G) in
/-- **The distribution realization of the smooth centre**: on a locally profinite group, `z ↦ z(·)`,
`z(f) = (z * f^∨)(1)`, is an isomorphism from `Z(G, A)` onto the conjugation invariant,
essentially compact distributions on `G`. Its inverse is `TauCeti.SmoothCenter.ofDistribution`. -/
def toDistributionEquiv :
    SmoothCenter.{max u v} A G ≃ₗ[A] essentiallyCompactInvariant A G A :=
  (LinearEquiv.ofInjective _ toDistribution_injective).trans
    (LinearEquiv.ofEq _ _ range_toDistribution)

/-- `toDistributionEquiv` sends `z` to its distribution. -/
@[simp]
theorem coe_toDistributionEquiv_apply (z : SmoothCenter.{max u v} A G) :
    (toDistributionEquiv A G z : LocallyConstantDistribution A G A) = toDistribution z :=
  (rfl)

/-- The inverse of `toDistributionEquiv` attaches to `D` its element of the centre. -/
@[simp]
theorem toDistributionEquiv_symm_apply (D : essentiallyCompactInvariant A G A) :
    (toDistributionEquiv A G).symm D =
      ofDistribution (mem_essentiallyCompactInvariant.1 D.property).1
        (mem_essentiallyCompactInvariant.1 D.property).2 :=
  (toDistributionEquiv A G).symm_apply_eq.2 <| Subtype.ext
    (toDistribution_ofDistribution _ _).symm

end Range

end SmoothCenter

end TauCeti
