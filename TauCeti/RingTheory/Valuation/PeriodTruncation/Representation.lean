/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.RingTheory.Valuation.PeriodTruncation.Descent

/-!
# The Galois representation on Fontaine's period solutions

Let `p` be a prime and let `F / K` be a field extension with a valuation `w` on `F` preserved by the
`K`-automorphisms, with `0 < w p < 1`. Let `r < p - 1`, let `σ` be a lift of the `p`-power Frobenius
to a commutative ring `Λ` that acts on the integers of `w` through elements fixed by these
automorphisms, and let `M` be a filtered Frobenius module over `(Λ, σ, p)`. The period solutions
`J(M, F)`, that is the filtered Frobenius morphisms from `M` into Fontaine's truncation `A(F)`, form
an `𝔽ₚ`-vector space on which the automorphisms act `𝔽ₚ`-linearly.

Suppose that `p` generates a maximal ideal of `Λ`, as in `W(k)`, that `w` is henselian, and that
`M` is finite, generating, killed by `p` and supported in `[0, r]`. Then the period solutions are
the reductions of exact solutions of Fontaine's integral equations
(`Valuation.PeriodTruncation.exists_exactPeriodSolutions_bijective`), and reduction is equivariant.
This identifies the kernel of the representation with the kernel of the permutation action on exact
solutions. When `F / K` is moreover Galois, the field cut out by the representation is therefore the
field generated over `K` by the coordinates of the exact solutions
(`Valuation.fixedField_ker_exactPeriodSolutionsPerm`).

## Main definitions

* `Valuation.PeriodTruncation.homRepresentation`: the representation of `Gal(F / K)` on `J(M, F)`.

## Main results

* `Valuation.PeriodTruncation.homRepresentation_apply_eq_apply_exactPeriodSolutionsPerm`:
  reduction of exact solutions to period solutions is equivariant.
* `Valuation.PeriodTruncation.ker_homRepresentation_eq`: if reduction is bijective, an automorphism
  acts trivially on the period solutions exactly when it fixes all exact solutions.

## References

* J.-M. Fontaine, *Schémas propres et lisses sur Z*, Proceedings of the Indo-French Conference on
  Geometry (Bombay, 1989), Hindustan Book Agency (1993), 43–56; §§3.4–3.6.
-/

public section

open CategoryTheory TauCeti FilteredFrobeniusModule IntermediateField

universe u

namespace Valuation.PeriodTruncation

variable {K : Type*} {F : Type u} {Δ : Type*} [Field K] [Field F] [Algebra K F]
  [LinearOrderedCommGroupWithZero Δ] {w : Valuation F Δ} {p r : ℕ} [Fact p.Prime]
  {Λ : Type*} [CommRing Λ] [Algebra Λ w.integer] {σ : Λ →+* Λ}
  (hσ : DeltaRing.IsFrobeniusLift p σ) (hp0 : (p : F) ≠ 0) (hp1 : w (p : F) < 1)
  (hr : r + 1 < p)
  (hw : ∀ g : F ≃ₐ[K] F, (w.comap (g : F →+* F)).IsEquiv w)
  (hΛ : ∀ (g : F ≃ₐ[K] F) (c : Λ), g (algebraMap Λ w.integer c) = algebraMap Λ w.integer c)
  (M : FilteredFrobeniusModule.{u} σ (p : Λ))

/-- **The Galois representation on period solutions.** The group of `K`-automorphisms of `F`, when
it preserves the valuation `w` and fixes the image of `Λ`, acts on the `𝔽ₚ`-vector space
`J(M, F)` of filtered Frobenius morphisms from `M` into the truncation `A(F)`, by composition with
the induced automorphisms of `A(F)`. -/
noncomputable def homRepresentation : Representation (ZMod p) (F ≃ₐ[K] F)
    (M ⟶ filteredFrobeniusModule w p r hσ hp0 hp1 hr) where
  toFun g := AddMonoidHom.toZModLinearMap p
    (Preadditive.rightComp M
      (filteredFrobeniusModuleMap hσ hp0 hp1 hr hp0 hp1 (g : F →+* F) (hw g) (hΛ g)))
  map_one' := by
    have h1 : ((1 : F ≃ₐ[K] F) : F →+* F) = RingHom.id F := by ext; simp
    ext f : 1
    simp only [AddMonoidHom.coe_toZModLinearMap, Preadditive.rightComp, AddMonoidHom.mk'_apply,
      one_apply_eq_self, h1, filteredFrobeniusModuleMap_id, Category.comp_id]
  map_mul' g h := by
    have hgh : ((g * h : F ≃ₐ[K] F) : F →+* F) = (g : F →+* F).comp (h : F →+* F) := by ext; simp
    ext f : 1
    simp only [AddMonoidHom.coe_toZModLinearMap, Preadditive.rightComp, AddMonoidHom.mk'_apply,
      mul_apply_eq_comp, hgh, Category.assoc]
    rw [filteredFrobeniusModuleMap_comp hσ hp0 hp1 hr hp0 hp1 hp0 hp1 (hw h) (hw g) _ (hΛ h) (hΛ g)]

/-- An automorphism acts on a period solution by composition with the induced map of `A(F)`. -/
theorem homRepresentation_apply (g : F ≃ₐ[K] F)
    (f : M ⟶ filteredFrobeniusModule w p r hσ hp0 hp1 hr) :
    homRepresentation hσ hp0 hp1 hr hw hΛ M g f =
      f ≫ filteredFrobeniusModuleMap hσ hp0 hp1 hr hp0 hp1 (g : F →+* F) (hw g) (hΛ g) :=
  (rfl)

/-- On values, an automorphism acts by the induced ring automorphism of `A(F)`. -/
@[simp]
theorem homRepresentation_apply_hom_apply (g : F ≃ₐ[K] F)
    (f : M ⟶ filteredFrobeniusModule w p r hσ hp0 hp1 hr) (m : M) :
    (homRepresentation hσ hp0 hp1 hr hw hΛ M g f).hom m =
      map p r (g : F →+* F) (hw g) (f.hom m) := by
  rw [homRepresentation_apply, FilteredFrobeniusModule.hom_comp, LinearMap.comp_apply]
  -- `hΛ g` is stated for `g` itself, and the lemma for its coercion to a ring homomorphism. The two
  -- have the same underlying function by definition, but `rw` does not see through the coercion.
  exact filteredFrobeniusModuleMap_hom_apply hσ hp0 hp1 hr hp0 hp1 (g : F →+* F) (hw g) (hΛ g) _

section Kernel

variable {ι : Type*} [Fintype ι] {wt : ι → ℕ} {L : Matrix ι ι w.integer}
  (hL : ∀ (g : F ≃ₐ[K] F) s t, g (L s t) = (L s t : F))

variable {M} in
/-- **Reduction is equivariant.** Let `Φ` send exact solutions of Fontaine's equations, with
coefficients fixed by the automorphisms, to period solutions whose values on a family `e` spanning
`M` are the classes of the coordinates. Then `Φ` carries the permutation action on exact solutions
to the representation on period solutions. In particular, if `Φ` is injective, an automorphism fixes
an exact solution exactly when it fixes its reduction. -/
theorem homRepresentation_apply_eq_apply_exactPeriodSolutionsPerm {e : ι → M}
    (he : Submodule.span Λ (Set.range e) = ⊤)
    {Φ : w.exactPeriodSolutions p wt L → (M ⟶ filteredFrobeniusModule w p r hσ hp0 hp1 hr)}
    (hΦe : ∀ x t, (Φ x).hom (e t) = Ideal.Quotient.mk (w.periodIdeal p r) (x.val t))
    (g : F ≃ₐ[K] F) (x : w.exactPeriodSolutions p wt L) :
    homRepresentation hσ hp0 hp1 hr hw hΛ M g (Φ x) =
      Φ (exactPeriodSolutionsPerm (fun g _ ha => (hw g).le_one_iff_le_one.2 ha) hL g x) := by
  refine hom_ext_of_span_range_eq_top he fun t => ?_
  rw [homRepresentation_apply_hom_apply, hΦe, hΦe]
  exact (map_mk (hw g) _).trans (congrArg _ (Subtype.ext
    (exactPeriodSolutionsPerm_apply _ hL g x t).symm))

variable {M} in
/-- **Exact solutions compute the kernel of the representation.** Suppose that reduction
identifies the exact solutions of Fontaine's equations, with coefficients fixed by the
automorphisms, with the period solutions, where the values on a family `e` spanning `M` are the
classes of the coordinates. Then an automorphism acts trivially on period solutions exactly when
it permutes the exact solutions trivially. -/
theorem ker_homRepresentation_eq {e : ι → M} (he : Submodule.span Λ (Set.range e) = ⊤)
    {Φ : w.exactPeriodSolutions p wt L → (M ⟶ filteredFrobeniusModule w p r hσ hp0 hp1 hr)}
    (hΦ : Function.Bijective Φ)
    (hΦe : ∀ x t, (Φ x).hom (e t) = Ideal.Quotient.mk (w.periodIdeal p r) (x.val t)) :
    (homRepresentation hσ hp0 hp1 hr hw hΛ M).ker =
      (exactPeriodSolutionsPerm (p := p) (w := wt)
        (fun g _ ha => (hw g).le_one_iff_le_one.2 ha) hL).ker := by
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, LinearMap.ext_iff, Equiv.Perm.ext_iff,
    hΦ.surjective.forall]
  simp only [homRepresentation_apply_eq_apply_exactPeriodSolutionsPerm hσ hp0 hp1 hr hw hΛ hL he
    hΦe, one_apply_eq_self, Equiv.Perm.one_apply, hΦ.injective.eq_iff]

end Kernel

end Valuation.PeriodTruncation
