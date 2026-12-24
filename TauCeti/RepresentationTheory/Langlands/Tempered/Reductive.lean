/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Action
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.RepresentationTheory.Langlands.Tempered.Basic
public import TauCeti.Topology.Algebra.PointTopology.Group
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.AlgebraicGroup.Center.GeometricPoints
import TauCeti.Algebra.AlgebraicGroup.Center.Isomorphism
import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.CentralSubgroup
import TauCeti.Algebra.AlgebraicGroup.RealCharacterSpace.Central
import TauCeti.Algebra.AlgebraicGroup.Reductive.CenterQuotient
import TauCeti.Algebra.AlgebraicGroup.Reductive.CompleteReducibility
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# Essentially tempered parameters of complex reductive groups

Let `G = Spec H` be a connected reductive group over `ℂ` and let `W` act on `G` by automorphisms.
Continuous crossed cocycles `c : W → G(ℂ)` are the parameters `W → G(ℂ) ⋊ W`, for instance those of
the L-group of a reductive group over a local field, with `W` its Weil group. This file proves the
central-twist criterion for such parameters: `c` is relatively compact modulo the centre of `G(ℂ)`
if and only if some continuous crossed cocycle `a` with values in that centre makes `a * c`
relatively compact. The quotient of `G(ℂ)` here is by its centre as an abstract group.

The proof supplies the projection required by
`TauCeti.CrossedCocycle.isEssentiallyTempered_iff_exists_isTempered_centralTwist`. The centre `Z`
of `G` is diagonalizable, a positive power of every character of `Z` extends to `G`, and a
character of `G` trivial on `Z` is trivial. So the homomorphism `z ↦ exp (log z)` from `Z(ℂ)` to
its positive real points extends to a continuous homomorphism `G(ℂ) → Z(ℂ)` which commutes with
all automorphisms of `G`, and its kernel in `Z(ℂ)` is compact.

## Main results

* `TauCeti.reductiveCommHopfAlgProperty.exists_continuous_monoidHom_center`: the projection to the
  positive part of the centre.
* `TauCeti.reductiveCommHopfAlgProperty.isEssentiallyTempered_iff_exists_isTempered_centralTwist`:
  **the central-twist criterion** for reductive groups.
* `TauCeti.CrossedCocycle.isTempered_smul_iff_of_finite_range` and
  `TauCeti.CrossedCocycle.isEssentiallyTempered_smul_iff_of_finite_range`: invariance under
  conjugation by `G(ℂ)`, when `W` acts through finitely many automorphisms.

## References

* A. Borel, *Automorphic L-functions*, §§8, 10.
* J. Arthur, *The endoscopic classification of representations*.
-/

public section

open CategoryTheory Set WithConv
open _root_.CommHopfAlgCat TauCeti.CommHopfAlgCat TauCeti.PointTopology

universe u

namespace TauCeti

section Reductive

variable {H : FiniteTypeCommHopfAlgCat.{0, 0} ℂ}

/-- **The projection to the positive part of the centre.** Let `G = Spec H` be a connected
reductive group over `ℂ`. There is a continuous homomorphism `e` from `G(ℂ)` to its centre which
commutes with every automorphism of `G`, is idempotent on the centre, and has compact kernel
there. -/
theorem reductiveCommHopfAlgProperty.exists_continuous_monoidHom_center
    (hH : reductiveCommHopfAlgProperty ℂ H) :
    ∃ e : WithConv (H.obj →ₐ[ℂ] ℂ) →* Subgroup.center (WithConv (H.obj →ₐ[ℂ] ℂ)),
      Continuous e ∧
      (∀ (φ : H.obj ≅ H.obj) (x), (e (BialgHom.mapDomain φ.hom.hom x)).val =
        BialgHom.mapDomain φ.hom.hom (e x).val) ∧
      (∀ z : Subgroup.center (WithConv (H.obj →ₐ[ℂ] ℂ)), e (e z) = e z) ∧
      IsCompact {z : Subgroup.center (WithConv (H.obj →ₐ[ℂ] ℂ)) | e z = 1} := by
  have : IsReduced H.obj := HopfAlgebra.isReduced_of_charZero ℂ H.obj
  set I := centerDefiningIdeal H.obj
  have hI : I.IsCentral := isCentral_centerDefiningIdeal H.obj
  have hC : Submodule.span ℂ
      (range (GroupLike.val (R := ℂ) (A := _root_.CommHopfAlgCat.quotient H.obj I))) = ⊤ :=
    Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.1
      (hI.groupLikeSetSpan_quotient_eq_top hH.linearlyReductive)
  let f := mkQuotient H.obj I
  have hf : Function.Surjective f.hom := mkQuotient_surjective H.obj I
  obtain ⟨e, he, heφ, hez⟩ :=
    RealCharacterSpace.exists_continuous_monoidHom_mapDomain_eq_expPoint_logNorm ℂ f.hom hf
      (by simpa only [f, hom_mkQuotient, HopfIdeal.kerOfSurjective_mkBialgHom] using hI) hC
      fun χ hχ ↦ (map_eq_one_iff _
        hH.mapGroupLike_mkQuotient_centerDefiningIdeal_injective).1 hχ ▸ IsOfFinOrder.one
  -- The points of the centre of `G` are the centre of the group of points of `G`.
  have hrange := range_mapDomain_mkQuotient_centerDefiningIdeal H.obj
  let ζ : WithConv (_root_.CommHopfAlgCat.quotient H.obj I →ₐ[ℂ] ℂ) →*
      Subgroup.center (WithConv (H.obj →ₐ[ℂ] ℂ)) :=
    (BialgHom.mapDomain f.hom).codRestrict _ fun z ↦ hrange ▸ ⟨z, rfl⟩
  have hζ : Continuous ζ := (BialgHom.continuous_mapDomain f.hom).subtype_mk _
  have hζs : Function.Surjective ζ := fun ⟨z, hz⟩ ↦ by
    obtain ⟨y, hy⟩ := hrange.symm ▸ hz
    exact ⟨y, Subtype.ext hy⟩
  have hζi : Function.Injective ζ := fun x y hxy ↦
    BialgHom.mapDomain_injective_of_surjective f.hom hf
      congr(($hxy : WithConv (H.obj →ₐ[ℂ] ℂ)))
  have hζe (z) : e (ζ z) = RealCharacterSpace.expPoint ℂ hC (RealCharacterSpace.logNorm _ _ _ z) :=
    hez z
  refine ⟨ζ.comp e, hζ.comp he, fun φ x ↦ ?_, fun z ↦ ?_, ?_⟩
  · have hφ : (centerCoordinateMap φ).hom.comp f.hom = f.hom.comp φ.hom.hom := by
      simpa only [_root_.CommHopfAlgCat.hom_comp] using
        congrArg _root_.CommHopfAlgCat.Hom.hom (mkQuotient_comp_centerCoordinateMap φ)
    have hcomp := congr(BialgHom.mapDomain (A := ℂ) $hφ (e x))
    rw [BialgHom.mapDomain_comp, BialgHom.mapDomain_comp] at hcomp
    exact congr(BialgHom.mapDomain f.hom $(heφ _ _ hφ x)).trans hcomp
  · obtain ⟨z, rfl⟩ := hζs z
    simp only [MonoidHom.comp_apply, hζe, RealCharacterSpace.logNorm_expPoint]
  · convert (RealCharacterSpace.isCompact_setOf_logNorm_eq_one (K := ℂ) hC).image hζ using 1
    ext z
    obtain ⟨z, rfl⟩ := hζs z
    rw [hζi.mem_set_image, mem_ofPred_eq, mem_ofPred_eq, MonoidHom.comp_apply, hζe,
      map_eq_one_iff ζ hζi, map_eq_one_iff _ (RealCharacterSpace.expPoint_injective ℂ hC)]

/-- **The central-twist criterion.** Let `W` act by automorphisms on a connected reductive group
`G = Spec H` over `ℂ`. A continuous crossed cocycle `W → G(ℂ)` is essentially tempered if and only
if some continuous central twist of it is tempered. -/
theorem reductiveCommHopfAlgProperty.isEssentiallyTempered_iff_exists_isTempered_centralTwist
    (hH : reductiveCommHopfAlgProperty ℂ H) {W : Type*} [Monoid W] [TopologicalSpace W]
    {ρ : W →* Aut H.obj} {c : CrossedCocycle (pointsAction ρ ℂ)} (hc : Continuous c) :
    c.IsEssentiallyTempered ↔
      ∃ a : CrossedCocycle (CrossedCocycle.centerAction (pointsAction ρ ℂ)),
        Continuous a ∧ (c.centralTwist a).IsTempered := by
  obtain ⟨e, he, heφ, hee, hK⟩ := hH.exists_continuous_monoidHom_center
  refine CrossedCocycle.isEssentiallyTempered_iff_exists_isTempered_centralTwist hc he
    (fun w x ↦ Subtype.ext ?_) hee hK
  rw [pointsAction_apply, heφ, ← pointsAction_apply, MonoidHom.comp_apply,
    MulAut.characteristic_apply_apply_coe]

end Reductive

namespace CrossedCocycle

variable {H : _root_.CommHopfAlgCat.{u} ℂ} {W : Type*} [Monoid W] {ρ : W →* Aut H}
  {c : CrossedCocycle (pointsAction ρ ℂ)}

/-- An orbit of `W` on `G(ℂ)` is finite if `W` acts through finitely many automorphisms. -/
private theorem finite_range_pointsAction (hρ : (range ρ).Finite) (h : WithConv (H →ₐ[ℂ] ℂ)) :
    (range fun w ↦ pointsAction ρ ℂ w h).Finite := by
  refine (hρ.image fun θ ↦ BialgHom.mapDomain (θ⁻¹).asIso.hom.hom h).subset ?_
  rintro _ ⟨w, rfl⟩
  exact ⟨ρ w, mem_range_self w, (pointsAction_apply ρ w h).symm⟩

/-- Temperedness is invariant under conjugation by `G(ℂ)`, if `W` acts through finitely many
automorphisms of `G`. -/
theorem isTempered_smul_iff_of_finite_range (hρ : (range ρ).Finite)
    (h : WithConv (H →ₐ[ℂ] ℂ)) : (h • c).IsTempered ↔ c.IsTempered :=
  isTempered_smul_iff (finite_range_pointsAction hρ h).isCompact.closure

/-- Essential temperedness is invariant under conjugation by `G(ℂ)`, if `W` acts through finitely
many automorphisms of `G`. -/
theorem isEssentiallyTempered_smul_iff_of_finite_range (hρ : (range ρ).Finite)
    (h : WithConv (H →ₐ[ℂ] ℂ)) : (h • c).IsEssentiallyTempered ↔ c.IsEssentiallyTempered := by
  refine isEssentiallyTempered_smul_iff (Set.Finite.isCompact ?_).closure
  exact ((finite_range_pointsAction hρ h).image (QuotientGroup.mk (s := Subgroup.center _))).subset
    (range_comp _ _).subset

end CrossedCocycle

end TauCeti
