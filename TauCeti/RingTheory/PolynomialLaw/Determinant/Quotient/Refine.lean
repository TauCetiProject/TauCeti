/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.QuotientGroup.Map
public import TauCeti.RingTheory.PolynomialLaw.Determinant.Quotient.Group
import TauCeti.Algebra.MonoidAlgebra.MapDomain

/-!
# Refining the group quotient of a determinant

Let `G` be a group, `A` a commutative ring and `V ≤ U` normal subgroups of `G`. A determinant `D`
on `A[G ⧸ U]` pulls back along the algebra map `A[G ⧸ V] → A[G ⧸ U]` induced by the projection
`G ⧸ V → G ⧸ U` to a determinant `D.refineQuotient hVU` on `A[G ⧸ V]` of the same dimension. Its
characteristic polynomial at the class of `g ∈ G` is that of `D` at the class of `g`.

Refinement is the identity for `V = U`, it is transitive, and it is compatible with the pullbacks
to `A[G]`: `D` and its refinement restrict to the same determinant on `A[G]`. Refinement is
injective, and a determinant on `A[G ⧸ V]` is a refinement of one on `A[G ⧸ U]` exactly when its
characteristic polynomial is constant on the classes of the cosets of `U`.

No topology, finiteness or index hypothesis enters. For a profinite group, a continuous
determinant over a discrete ring factors through `A[G ⧸ U]` for some open normal subgroup `U`
(`TauCeti.Determinant.isContinuous_iff_exists_openNormalSubgroup_comap_eq`); when several such
determinants are compared, as for the reductions of a compatible family of determinants over the
quotients of a coefficient ring, refinement moves them to the group algebra of a common finite
quotient `G ⧸ (U₁ ⊓ ⋯ ⊓ Uₙ)`.

## Main declarations

* `TauCeti.Determinant.refineQuotient`: the refinement of a determinant on `A[G ⧸ U]` to
  `A[G ⧸ V]`, for `V ≤ U`.
* `TauCeti.Determinant.charpoly_refineQuotient_of`: its characteristic polynomial at the class
  of `g` is that of `D` at the class of `g`.
* `TauCeti.Determinant.refineQuotient_self`, `TauCeti.Determinant.refineQuotient_refineQuotient`:
  refinement to the same subgroup is the identity, and refinements compose.
* `TauCeti.Determinant.comap_mk'_refineQuotient`: refinement commutes with the pullbacks to
  `A[G]`.
* `TauCeti.Determinant.exists_refineQuotient_eq_iff`: a determinant on `A[G ⧸ V]` is a
  refinement exactly when its characteristic polynomial is constant on the classes of the cosets
  of `U`; the determinant it refines is unique (`TauCeti.Determinant.refineQuotient_injective`).

## References

* [G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, Lemma 2.33](https://arxiv.org/abs/0809.0415), for
  the factorization of a continuous determinant through a finite quotient of the group
-/

public section

noncomputable section

universe u

namespace TauCeti.Determinant

variable {G : Type*} [Group G] {d : ℕ} {U V W : Subgroup G} [U.Normal] [V.Normal] [W.Normal]

section CommSemiring

variable {A : Type u} [CommSemiring A]

/-- The **refinement** of a determinant `D` on `A[G ⧸ U]` to `A[G ⧸ V]`, for normal subgroups
`V ≤ U`: the restriction of `D` along the algebra map `A[G ⧸ V] → A[G ⧸ U]` induced by the
projection `G ⧸ V → G ⧸ U` (`TauCeti.QuotientGroup.mapOfLE`). -/
def refineQuotient (hVU : V ≤ U) (D : Determinant A (MonoidAlgebra A (G ⧸ U)) d) :
    Determinant A (MonoidAlgebra A (G ⧸ V)) d :=
  D.comap (MonoidAlgebra.mapDomainAlgHom A A (QuotientGroup.mapOfLE hVU))

/-- The refinement is the restriction along the algebra map induced by `G ⧸ V → G ⧸ U`. -/
theorem refineQuotient_eq_comap (hVU : V ≤ U) (D : Determinant A (MonoidAlgebra A (G ⧸ U)) d) :
    D.refineQuotient hVU =
      D.comap (MonoidAlgebra.mapDomainAlgHom A A (QuotientGroup.mapOfLE hVU)) :=
  (rfl)

/-- The value of the refinement at `x` is the value of `D` at the image of `x` in `A[G ⧸ U]`. -/
@[simp]
theorem refineQuotient_apply (hVU : V ≤ U) (D : Determinant A (MonoidAlgebra A (G ⧸ U)) d)
    (x : MonoidAlgebra A (G ⧸ V)) :
    D.refineQuotient hVU x = D (MonoidAlgebra.mapDomainAlgHom A A (QuotientGroup.mapOfLE hVU) x) :=
  comap_apply ..

/-- The characteristic coefficients of the refinement at `x` are those of `D` at the image of `x`
in `A[G ⧸ U]`. -/
@[simp]
theorem charCoeff_refineQuotient (hVU : V ≤ U) (D : Determinant A (MonoidAlgebra A (G ⧸ U)) d)
    (i : ℕ) (x : MonoidAlgebra A (G ⧸ V)) :
    (D.refineQuotient hVU).charCoeff i x =
      D.charCoeff i (MonoidAlgebra.mapDomainAlgHom A A (QuotientGroup.mapOfLE hVU) x) :=
  charCoeff_comap ..

/-- The value of the refinement at the class of `g` is the value of `D` at the class of `g`. -/
theorem refineQuotient_apply_of (hVU : V ≤ U) (D : Determinant A (MonoidAlgebra A (G ⧸ U)) d)
    (g : G) :
    D.refineQuotient hVU (MonoidAlgebra.of A (G ⧸ V) g) = D (MonoidAlgebra.of A (G ⧸ U) g) := by
  rw [refineQuotient_apply, MonoidAlgebra.mapDomainAlgHom_of, QuotientGroup.mapOfLE_mk]

/-- The characteristic coefficients of the refinement at the class of `g` are those of `D` at the
class of `g`. -/
theorem charCoeff_refineQuotient_of (hVU : V ≤ U) (D : Determinant A (MonoidAlgebra A (G ⧸ U)) d)
    (i : ℕ) (g : G) :
    (D.refineQuotient hVU).charCoeff i (MonoidAlgebra.of A (G ⧸ V) g) =
      D.charCoeff i (MonoidAlgebra.of A (G ⧸ U) g) := by
  rw [charCoeff_refineQuotient, MonoidAlgebra.mapDomainAlgHom_of,
    QuotientGroup.mapOfLE_mk]

/-- **Refinement is compatible with the pullbacks to `A[G]`.** The refinement of `D` and `D`
restrict to the same determinant on `A[G]`. -/
@[simp]
theorem comap_mk'_refineQuotient (hVU : V ≤ U) (D : Determinant A (MonoidAlgebra A (G ⧸ U)) d) :
    (D.refineQuotient hVU).comap (MonoidAlgebra.mapDomainAlgHom A A (QuotientGroup.mk' V)) =
      D.comap (MonoidAlgebra.mapDomainAlgHom A A (QuotientGroup.mk' U)) := by
  rw [refineQuotient_eq_comap, ← comap_comp, ← MonoidAlgebra.mapDomainAlgHom_comp,
    QuotientGroup.mapOfLE_comp_mk']

/-- Refinement to the same subgroup is the identity. -/
@[simp]
theorem refineQuotient_self (D : Determinant A (MonoidAlgebra A (G ⧸ U)) d) :
    D.refineQuotient le_rfl = D := by
  rw [refineQuotient_eq_comap, QuotientGroup.mapOfLE_refl, MonoidAlgebra.mapDomainAlgHom_id,
    comap_id]

/-- Refining from `U` to `V` and then from `V` to `W` is refining from `U` to `W`. -/
@[simp]
theorem refineQuotient_refineQuotient (hVU : V ≤ U) (hWV : W ≤ V)
    (D : Determinant A (MonoidAlgebra A (G ⧸ U)) d) :
    (D.refineQuotient hVU).refineQuotient hWV = D.refineQuotient (hWV.trans hVU) := by
  rw [refineQuotient_eq_comap, refineQuotient_eq_comap, refineQuotient_eq_comap, ← comap_comp,
    ← MonoidAlgebra.mapDomainAlgHom_comp, QuotientGroup.mapOfLE_comp]

end CommSemiring

section CommRing

variable {A : Type u} [CommRing A]

/-- The characteristic polynomial of the refinement at `x` is that of `D` at the image of `x` in
`A[G ⧸ U]`. -/
@[simp]
theorem charpoly_refineQuotient (hVU : V ≤ U) (D : Determinant A (MonoidAlgebra A (G ⧸ U)) d)
    (x : MonoidAlgebra A (G ⧸ V)) :
    (D.refineQuotient hVU).charpoly x =
      D.charpoly (MonoidAlgebra.mapDomainAlgHom A A (QuotientGroup.mapOfLE hVU) x) :=
  charpoly_comap ..

/-- **The characteristic polynomial of a refinement.** At the class of `g ∈ G` in `G ⧸ V`, the
characteristic polynomial of the refinement of `D` is that of `D` at the class of `g` in
`G ⧸ U`. -/
theorem charpoly_refineQuotient_of (hVU : V ≤ U) (D : Determinant A (MonoidAlgebra A (G ⧸ U)) d)
    (g : G) :
    (D.refineQuotient hVU).charpoly (MonoidAlgebra.of A (G ⧸ V) g) =
      D.charpoly (MonoidAlgebra.of A (G ⧸ U) g) := by
  rw [charpoly_refineQuotient, MonoidAlgebra.mapDomainAlgHom_of, QuotientGroup.mapOfLE_mk]

/-- A determinant on `A[G ⧸ U]` is determined by its restriction to `A[G]`. -/
private theorem comap_mk'_injective :
    Function.Injective fun D : Determinant A (MonoidAlgebra A (G ⧸ U)) d ↦
      D.comap (MonoidAlgebra.mapDomainAlgHom A A (QuotientGroup.mk' U)) :=
  comap_injective (MonoidAlgebra.mapDomainAlgHom_surjective (QuotientGroup.mk'_surjective U))

/-- Refinement is injective: a determinant on `A[G ⧸ U]` is determined by its refinement. -/
theorem refineQuotient_injective (hVU : V ≤ U) :
    Function.Injective (refineQuotient (A := A) (d := d) hVU) :=
  comap_injective (MonoidAlgebra.mapDomainAlgHom_surjective (QuotientGroup.mapOfLE_surjective hVU))

/-- Two determinants on `A[G ⧸ U]` are equal exactly when their refinements are. -/
@[simp]
theorem refineQuotient_inj (hVU : V ≤ U) {D₁ D₂ : Determinant A (MonoidAlgebra A (G ⧸ U)) d} :
    D₁.refineQuotient hVU = D₂.refineQuotient hVU ↔ D₁ = D₂ :=
  (refineQuotient_injective hVU).eq_iff

/-- **A determinant on `A[G ⧸ V]` is a refinement from `A[G ⧸ U]`** exactly when its
characteristic polynomial is constant on the classes of the cosets of `U`:
`χ_E(gh, X) = χ_E(g, X)` at the classes of `gh` and `g` in `G ⧸ V`, for all `g ∈ G` and
`h ∈ U`. The refined determinant is then unique (`TauCeti.Determinant.refineQuotient_injective`).
-/
theorem exists_refineQuotient_eq_iff (hVU : V ≤ U)
    (E : Determinant A (MonoidAlgebra A (G ⧸ V)) d) :
    (∃ D : Determinant A (MonoidAlgebra A (G ⧸ U)) d, D.refineQuotient hVU = E) ↔
      ∀ g, ∀ h ∈ U, E.charpoly (MonoidAlgebra.of A (G ⧸ V) ↑(g * h)) =
        E.charpoly (MonoidAlgebra.of A (G ⧸ V) g) := by
  refine ⟨?_, fun hE ↦ ?_⟩
  · rintro ⟨D, rfl⟩ g h hh
    rw [charpoly_refineQuotient_of, charpoly_refineQuotient_of, QuotientGroup.mk_mul_of_mem g hh]
  -- Pull `E` back to `A[G]`, factor it through `A[G ⧸ U]`, and compare the pullbacks.
  obtain ⟨D, hD⟩ := (exists_comap_mapDomainAlgHom_eq_iff
      (E.comap (MonoidAlgebra.mapDomainAlgHom A A (QuotientGroup.mk' V)))).2 fun g h hh ↦ by
    simpa only [charpoly_comap, MonoidAlgebra.mapDomainAlgHom_of, QuotientGroup.mk'_apply]
      using hE g h hh
  exact ⟨D, comap_mk'_injective <| (comap_mk'_refineQuotient hVU D).trans hD⟩

end CommRing

end TauCeti.Determinant
