/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.Lie.Basic

/-!
# Homomorphisms of formal Lie groups

A `FormalLieGroup.Hom` is an origin-preserving tuple of series compatible with the
laws of two `FormalLieGroup`s. The coordinate variables give `FormalLieGroup.Hom.id`,
and `MvPowerSeries.subst` gives `FormalLieGroup.Hom.comp`. Use `FormalLieGroup.Hom.ext`
to compare maps coordinatewise.

## References

* J. Stix, *A course on finite flat group schemes and p-divisible groups* (2012), §10.2.2.
-/

public section

open MvPowerSeries

namespace TauCeti.FormalLieGroup

variable {R : Type*} [CommRing R]

/-- A homomorphism of formal Lie groups over `R` is a tuple of series with zero
constant term satisfying `f(F(X, Y)) = G(f(X), f(Y))` coordinatewise. -/
structure Hom (F G : FormalLieGroup R) where
  /-- One series in the source variables for each target coordinate. -/
  toPowerSeries : Fin G.dimension → MvPowerSeries (Fin F.dimension) R
  /-- Each coordinate of the map sends the origin to zero. -/
  constantCoeff_eq_zero (i : Fin G.dimension) : (toPowerSeries i).constantCoeff = 0
  /-- The coordinate equation `f(F(X, Y)) = G(f(X), f(Y))`. -/
  map_law (i : Fin G.dimension) :
    (toPowerSeries i).subst F.law =
      (G.law i).subst
        (Sum.elim (fun j ↦ rename Sum.inl (toPowerSeries j))
          (fun j ↦ rename Sum.inr (toPowerSeries j)))

namespace Hom

variable {F G H : FormalLieGroup R}

/-- Two homomorphisms are equal if they agree in each coordinate series. -/
@[ext]
theorem ext {f g : Hom F G} (h : ∀ i, f.toPowerSeries i = g.toPowerSeries i) : f = g := by
  cases f
  cases g
  cases funext h
  rfl

/-- The coordinate family of a homomorphism admits formal substitution. -/
theorem hasSubst (f : Hom F G) : HasSubst f.toPowerSeries :=
  hasSubst_of_constantCoeff_zero f.constantCoeff_eq_zero

/-- The renamed copies of a homomorphism coordinate family admit substitution. -/
theorem hasSubst_sumElim_rename (f : Hom F G) :
    HasSubst (Sum.elim (fun j ↦ rename Sum.inl (f.toPowerSeries j))
      (fun j ↦ rename Sum.inr (f.toPowerSeries j))) :=
  (f.hasSubst.rename Sum.inl).sumElim (f.hasSubst.rename Sum.inr)

/-- The homomorphism equation after substituting an admissible family `a`
for both blocks of source variables. -/
theorem map_law_subst (f : Hom F G) {σ : Type*}
    {a : Fin F.dimension ⊕ Fin F.dimension → MvPowerSeries σ R} (ha : HasSubst a)
    (i : Fin G.dimension) :
    (f.toPowerSeries i).subst (fun j ↦ (F.law j).subst a) =
      (G.law i).subst (Sum.elim (fun j ↦ (f.toPowerSeries j).subst (a ∘ Sum.inl))
        (fun j ↦ (f.toPowerSeries j).subst (a ∘ Sum.inr))) := by
  let b := Sum.elim (fun j ↦ rename Sum.inl (f.toPowerSeries j))
    (fun j ↦ rename Sum.inr (f.toPowerSeries j))
  have hb : HasSubst b := f.hasSubst_sumElim_rename
  have hright : (fun j ↦ subst a (b j)) =
      Sum.elim (fun j ↦ (f.toPowerSeries j).subst (a ∘ Sum.inl))
        (fun j ↦ (f.toPowerSeries j).subst (a ∘ Sum.inr)) := by
    simp only [b, ← Function.comp_def (subst a), Sum.comp_elim]
    simp only [Function.comp_def (subst a), subst_rename _ _ ha]
  have h : ((f.toPowerSeries i).subst F.law).subst a = ((G.law i).subst b).subst a :=
    congrArg (subst a) (f.map_law i)
  simpa only [subst_comp_subst_apply F.hasSubst_law ha, subst_comp_subst_apply hb ha, hright]
    using h

/-- The identity on `F` has the corresponding variable as each coordinate series. -/
noncomputable def id (F : FormalLieGroup R) : Hom F F where
  toPowerSeries := X
  constantCoeff_eq_zero := constantCoeff_X
  map_law i := by
    have hX :
        Sum.elim (fun j ↦ rename Sum.inl (X (R := R) j))
          (fun j ↦ rename Sum.inr (X j)) = (X : _ → MvPowerSeries
            (Fin F.dimension ⊕ Fin F.dimension) R) := by
      simpa only [rename_X, Function.comp_def] using
        (Sum.elim_comp_inl_inr (X : Fin F.dimension ⊕ Fin F.dimension → _))
    rw [subst_X F.hasSubst_law, hX, subst_self, Function.id_def]

/-- The coordinate series of `Hom.id` is the corresponding variable. -/
@[simp]
theorem id_toPowerSeries (F : FormalLieGroup R) :
    (id F).toPowerSeries = X := by rfl

/-- Composition `g.comp f` substitutes the series of `f` into each coordinate of `g`. -/
noncomputable def comp (g : Hom G H) (f : Hom F G) : Hom F H where
  toPowerSeries i := (g.toPowerSeries i).subst f.toPowerSeries
  constantCoeff_eq_zero i :=
    constantCoeff_subst_eq_zero f.hasSubst f.constantCoeff_eq_zero (g.constantCoeff_eq_zero i)
  map_law i := by
    let a := Sum.elim (fun j ↦ rename Sum.inl (f.toPowerSeries j))
      (fun j ↦ rename Sum.inr (f.toPowerSeries j))
    have ha : HasSubst a := f.hasSubst_sumElim_rename
    rw [subst_comp_subst_apply f.hasSubst F.hasSubst_law]
    simp_rw [f.map_law]
    simpa only [a, Sum.elim_comp_inl, Sum.elim_comp_inr, rename_subst _ _ f.hasSubst]
      using g.map_law_subst ha i

/-- The coordinate series of `g.comp f` is obtained by substitution. -/
@[simp]
theorem comp_toPowerSeries (g : Hom G H) (f : Hom F G) :
    (g.comp f).toPowerSeries = fun i ↦ (g.toPowerSeries i).subst f.toPowerSeries := by rfl

/-- Composing with the identity on the target leaves a homomorphism unchanged. -/
@[simp]
theorem id_comp (f : Hom F G) : (id G).comp f = f := by
  apply ext
  intro i
  simp only [comp_toPowerSeries, id_toPowerSeries, subst_X f.hasSubst]

/-- Composing with the identity on the source leaves a homomorphism unchanged. -/
@[simp]
theorem comp_id (f : Hom F G) : f.comp (id F) = f := by
  apply ext
  intro i
  simp only [comp_toPowerSeries, id_toPowerSeries, subst_self, id_eq]

/-- Composition of formal Lie group homomorphisms is associative. -/
theorem comp_assoc {K : FormalLieGroup R} (h : Hom H K) (g : Hom G H)
    (f : Hom F G) : (h.comp g).comp f = h.comp (g.comp f) := by
  apply ext
  intro i
  simp only [comp_toPowerSeries]
  exact subst_comp_subst_apply g.hasSubst f.hasSubst (h.toPowerSeries i)

end Hom

end TauCeti.FormalLieGroup
