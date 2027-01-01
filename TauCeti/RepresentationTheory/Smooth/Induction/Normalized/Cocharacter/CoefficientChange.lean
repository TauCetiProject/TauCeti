/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CoefficientChange
public import TauCeti.RepresentationTheory.Smooth.Induction.Normalized.Cocharacter.Basic
import Mathlib.Topology.Algebra.ProperAction.Basic
import TauCeti.RepresentationTheory.Smooth.Induction.Normalized.CoefficientChange
import TauCeti.Topology.Algebra.Group.Profinite.Section

/-!
# Change of coefficients for normalized parabolic induction along a cocharacter

Let `G` be an affine group over a nonarchimedean local field `K` with residue field of order `q`,
such that `G(K)` is locally compact, for instance because `G` is of finite type. Let `λ` be a
cocharacter of `G` such that `U(λ)` is smooth and `G(K) ⧸ P(λ)(K)` is compact, for instance because
`G` is smooth and `P(λ)` is a parabolic subgroup. Let `B` be a commutative algebra over `A`, and let
`r` be a unit of `A` with `r² = q`. For a smooth representation `σ` of `Z(λ)(K)` over `A`,

`B ⊗_A i_{P(λ)}^G(σ) ≅ i_{P(λ)}^G(B ⊗_A σ)`

by `b ⊗ f ↦ (g ↦ b ⊗ f(g))`, where the functor over `A` is normalized by `r` and the functor over
`B` by the image of `r` in `B`. This is the general comparison
`TauCeti.SmoothRep.normalizedParabolicIndExtendScalarsIso`: the group `G(K)` is locally profinite,
and `P(λ)(K)` is closed with compact quotient. The file is modelled on
`TauCeti.RepresentationTheory.Smooth.Induction.Normalized.GeneralLinear.CoefficientChange`, which
treats the standard parabolic subgroups of `GL m F`.

## Main definitions

* `TauCeti.SmoothRep.normalizedParabolicIndCocharacterExtendScalarsIso`: the natural isomorphism.

## References

* M.-F. Vignéras, *Représentations `l`-modulaires d'un groupe réductif `p`-adique avec `l ≠ p`*,
  Progress in Mathematics 137, Birkhäuser (1996), Ch. I §5, for
  smooth and compact induction over general coefficient rings.
-/

public section

open CategoryTheory Representation TauCeti.Cocharacter TauCeti.PointTopology
open scoped TensorProduct

namespace TauCeti.SmoothRep

universe a b u w

variable {A : Type a} [CommRing A] (B : Type b) [CommRing B] [Algebra A B] {K H : Type u} [Field K]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing H]
  [HopfAlgebra K H] [WeaklyLocallyCompactSpace (WithConv (H →ₐ[K] K))]
  (l : H →ₐc[K] LaurentPolynomial K)

variable [Algebra.Smooth K (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)]
  [CompactSpace (WithConv (H →ₐ[K] K) ⧸ parabolic K l)] (r : Aˣ)

/-- **Normalized parabolic induction for a cocharacter commutes with scalar extension** if
`G(K)` is locally compact and `G(K) ⧸ P(λ)(K)` is compact: the isomorphisms
`B ⊗_A i_{P(λ)}^G(σ) ≅ i_{P(λ)}^G(B ⊗_A σ)`, natural in the smooth representation `σ` of `Z(λ)(K)`.
The functor over `A` is normalized by `r`, which stands for a square root of the order of the
residue field, and the functor over `B` by the image of `r` in `B`. The algebra `B` need not be flat
over `A`. -/
noncomputable def normalizedParabolicIndCocharacterExtendScalarsIso :
    normalizedParabolicIndCocharacter.{a, u, max b w} A l r ⋙ extendScalars.{max u w} B ≅
      extendScalars.{max u w} B ⋙ normalizedParabolicIndCocharacter.{b, u, max b w} B l
        (Units.map (algebraMap A B : A →* B) r) :=
  have hP := l.isClosed_parabolic (A := K)
  normalizedParabolicIndExtendScalarsIso.{a, b, u, u, w} B
    (((parabolic K l).exists_continuous_section_of_weaklyLocallyCompactSpace hP).imp
      fun _ h ↦ ⟨h.1, h.2.1⟩)
    (continuousLimitToLevi K l) _ _ _ r

variable {l} (W : SmoothRep.{max b u w} A (levi K l)) (c : B)
  (f : ((normalizedParabolicIndCocharacter.{a, u, max b w} A l r).obj W).obj)

-- As for `indFunctor`, the evaluation lemmas are not `@[simp]`: `simp` first normalizes the functor
-- objects in the types of their left sides.

/-- The comparison for normalized parabolic induction along a cocharacter sends `c ⊗ f` to
`g ↦ c ⊗ f(g)`. -/
theorem normalizedParabolicIndCocharacterExtendScalarsIso_hom_app_hom_hom_apply_tmul_val_val
    (g : WithConv (H →ₐ[K] K)) :
    (((normalizedParabolicIndCocharacterExtendScalarsIso.{a, b, u, w} B l r).hom.app W).hom.hom
      (c ⊗ₜ[A] f)).val.val g = c ⊗ₜ[A] f.val.val g := by
  -- This makes `G(K) ⧸ P(λ)(K)` Hausdorff by instance search.
  have := l.isClosed_parabolic (A := K)
  unfold normalizedParabolicIndCocharacterExtendScalarsIso
  exact normalizedParabolicIndExtendScalarsIso_hom_app_hom_hom_apply_tmul_val_val.{a, b, u, u, w} B
    _ (continuousLimitToLevi K l) _ _ _ r W c f g

/-- The inverse of the comparison for normalized parabolic induction along a cocharacter sends the
function `g ↦ c ⊗ f(g)` to `c ⊗ f`. -/
theorem normalizedParabolicIndCocharacterExtendScalarsIso_inv_app_hom_hom_apply_eq
    (F : ((normalizedParabolicIndCocharacter.{b, u, max b w} B l
      (Units.map (algebraMap A B : A →* B) r)).obj ((extendScalars.{max u w} B).obj W)).obj)
    (hF : ∀ g, F.val.val g = c ⊗ₜ[A] f.val.val g) :
    ((normalizedParabolicIndCocharacterExtendScalarsIso.{a, b, u, w} B l r).inv.app W).hom.hom F =
      c ⊗ₜ[A] f := by
  -- This makes `G(K) ⧸ P(λ)(K)` Hausdorff by instance search.
  have := l.isClosed_parabolic (A := K)
  unfold normalizedParabolicIndCocharacterExtendScalarsIso
  exact normalizedParabolicIndExtendScalarsIso_inv_app_hom_hom_apply_eq.{a, b, u, u, w} B _
    (continuousLimitToLevi K l) _ _ _ r W c f F hF

end TauCeti.SmoothRep
