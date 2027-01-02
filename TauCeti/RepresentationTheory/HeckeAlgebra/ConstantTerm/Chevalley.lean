/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.BruhatTits.Dominance
public import TauCeti.RepresentationTheory.HeckeAlgebra.ConstantTerm.Triangular
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import TauCeti.Algebra.AlgebraicGroup.Chevalley.BruhatTits.Cartan.Basic
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Positive.Blocks
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Weyl
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Commensurator
import TauCeti.Algebra.Group.Subgroup.Conjugates
import TauCeti.Algebra.Group.Units.Hom
import TauCeti.GroupTheory.Commensurable
import TauCeti.GroupTheory.DoubleCoset.Inv

/-!
# Triangularity of the constant terms of spherical functions on a Chevalley group

Let `D` be a Chevalley datum with group scheme `𝒢` over `ℤ`, torus `T` and positive unipotent
subgroup `U`. Let `O` be a discrete valuation ring with fraction field `K` and uniformizer `π`, and
let `f` be a spherical function on `𝒢(K)`, that is, a Hecke function of level `𝒢(O)`, with values in
a commutative semiring `A`. Its constant term at `π^{-l}`, for a cocharacter `l` of `T`, is the
finite sum

`∑ f (π^{-l} u)`, over `u` in `U(K) ⧸ U(O)`,

a coefficient of the unnormalized Satake transform of `f`.

By the Cartan decomposition, `f` is determined by its values `f (π^{-m})` at the *dominant*
cocharacters `m`. The matrix from values to constant terms is triangular for the dominance order:
the constant term at `π^{-l}` only involves the values `f (π^{-m})` with `m` dominant and above `l`,
and for dominant `l` the coefficient of `f (π^{-l})` is `1`. Only finitely many constant terms of
`f` are nonzero, and if addition in `A` is cancellative, then those at dominant cocharacters
determine `f`. If the residue field is finite and `A` is a commutative ring, they identify the
spherical Hecke algebra, as an `A`-module, with the finitely supported functions on dominant
cocharacters.

The sign matters. For dominant `l` the group `π^{-l} U(O) π^l` contains `U(O)`. If the residue field
is finite, then the index is finite, a power of the residue cardinality, and it is the coefficient
of `f (π^l)` in the constant term at `π^l`. With the sign chosen here this power does not have to be
inverted.

## Main definitions

* `TauCeti.DynkinType.ChevalleyDatum.constantTermDominantEquiv`: the linear equivalence from the
  spherical Hecke algebra to the finitely supported functions on dominant cocharacters.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.isTriangularFamily_torusPoints_zpow_inv`: the triangularity.
  The general consequences are in the namespace `Subgroup.IsTriangularFamily`.
* `TauCeti.DynkinType.ChevalleyDatum.finite_support_constantTerm`: finiteness of the support.
* `TauCeti.DynkinType.ChevalleyDatum.eq_of_constantTerm_eq`: if addition in the coefficients is
  cancellative, the constant terms at dominant cocharacters determine a spherical function.

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over `p`-adic fields*,
  Publ. Math. IHÉS 18 (1963), 5–69.
* P. Cartier, *Representations of `p`-adic groups: a survey*, Proc. Sympos. Pure Math. 33 (1979),
  part 1, §4.2, for the triangularity argument.
-/

public section

open DoubleCoset Subgroup Subgroup.HeckeFunctionAlgebra
open scoped Matrix Pointwise

namespace TauCeti.DynkinType.ChevalleyDatum

universe v w

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
  {O : Type w} {K : Type v} [CommRing O]

/-- The map `𝒢(O) → 𝒢(K)`. -/
local notation "φ" => GeneralLinear.IntegralPointsPresentation.map (D.pointsPresentation O)
  (D.pointsPresentation K) (algebraMap O K)

section CommRing

variable [CommRing K] [Algebra O K]

/-- If `T(s)⁻¹ u` lies in the double coset of `T(s')⁻¹`, then `T(s) (T(s)⁻¹ u⁻¹ T(s))` lies in the
double coset of `T(s')`. -/
private theorem torusPoints_mul_conj_mem_doubleCoset {s s' : Fin t.rank → Kˣ} {u : D.points K}
    (h : (D.torusPoints K s)⁻¹ * u ∈
      doubleCoset (D.torusPoints K s')⁻¹ (φ).range (φ).range) :
    D.torusPoints K s * ((D.torusPoints K s)⁻¹ * u⁻¹ * D.torusPoints K s) ∈
      doubleCoset (D.torusPoints K s') (φ).range (φ).range := by
  simpa only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using
    inv_mem_doubleCoset_inv_iff.mpr h

/-- Only finitely many of the constant terms of a spherical function at the points `π^{-l}`, for `l`
an arbitrary cocharacter, are nonzero. Here `O → K` is a homomorphism of commutative rings, and `π`
is a unit of `K` that comes from `O` while `π⁻¹` does not. -/
theorem finite_support_constantTerm {A : Type*} [CommSemiring A] {p : O} {π : Kˣ}
    (hπ : (π : K) = algebraMap O K p) (hπ' : (↑π⁻¹ : K) ∉ Set.range (algebraMap O K))
    (f : (φ).range.HeckeFunctionAlgebra A) :
    (Function.support fun l : Fin t.rank → ℤ ↦
      constantTerm (D.positivePoints K) f (D.torusPoints K fun i ↦ π ^ l i)⁻¹).Finite := by
  refine finite_support_constantTerm_comp _ (fun l m u u' hu hu' h ↦ ?_) f
  obtain ⟨k, hk⟩ := h
  -- `T(π^(l - m))` is integral up to `U(K)`, so its diagonal entries come from `O`.
  obtain ⟨u₁, hu₁, hs⟩ := D.exists_mem_subsystemPoints_torusPoints_mul_eq
    ((D.positivePoints_def K).le hu') fun i ↦ π ^ (l - m) i
  rw [← positivePoints_def] at hu₁
  have hT : D.torusPoints K (fun i ↦ π ^ (l - m) i) =
      D.torusPoints K (fun i ↦ π ^ l i) * (D.torusPoints K fun i ↦ π ^ m i)⁻¹ := by
    rw [← map_inv, ← map_mul]
    exact congrArg _ (funext fun i ↦ by simp [zpow_sub])
  replace hk : φ k = u⁻¹ * u₁ * D.torusPoints K (fun i ↦ π ^ (l - m) i) := by
    rw [mul_assoc, ← hs, hT, hk]
    group
  have hnonneg (j : Fin D.dim) : 0 ≤ (l - m) ⬝ᵥ D.coordinateWeight j := by
    have h := D.coe_mul_torusPoints_apply_self K (t.weightDegree ht)
      (fun _ hγ ↦ t.weightDegree_root_pos ht hγ)
      ((D.positivePoints_def K).le (mul_mem (inv_mem hu) hu₁)) (fun i ↦ π ^ (l - m) i) j
    rw [← hk, GeneralLinear.IntegralPointsPresentation.coe_map_apply, torusCharacter_zpow] at h
    exact le_of_val_zpow_mul_map_eq hπ.symm hπ' isUnit_one (.all _ _)
      (by simpa [dotProduct] using h.symm)
  -- The weights sum to zero, so all these exponents vanish, and the weights span.
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnonneg j).mp (by
    rw [← dotProduct_sum, sum_coordinateWeight, dotProduct_zero])
  have hlm : dotProductEquiv ℤ _ (l - m) = 0 :=
    LinearMap.ext_on_range D.span_range_coordinateWeight_eq_top fun j ↦ by
      simpa using hzero j (Finset.mem_univ j)
  exact sub_eq_zero.mp ((dotProductEquiv ℤ _).map_eq_zero_iff.mp hlm)

end CommRing

variable [Field K] [Algebra O K] [IsFractionRing O K] [IsDomain O] [IsDiscreteValuationRing O]
  {p : O} {π : Kˣ}

/-- **Triangularity of the constant terms along `U`.** The points `π^{-l}`, for `l` a dominant
cocharacter, represent the double cosets of `𝒢(O)` in `𝒢(K)`. If `π^{-l} U(K)` meets the double
coset of `π^{-m}`, with `m` dominant, then `l` is below `m` in the dominance order. If moreover
`l = m`, they meet only in the coset of `π^{-l}`. -/
theorem isTriangularFamily_torusPoints_zpow_inv (hp : Irreducible p)
    (hπ : (π : K) = algebraMap O K p) :
    IsTriangularFamily (φ).range (D.positivePoints K) D.DominanceLE D.dominantCocharacters
      fun l ↦ (D.torusPoints K fun i ↦ π ^ l i)⁻¹ where
  exists_mem_doubleCoset g := by
    obtain ⟨⟨l, hl⟩, h, -⟩ := D.existsUnique_dominantCocharacters_mem_doubleCoset hp hπ g⁻¹
    exact ⟨l, hl, inv_inv g ▸ inv_mem_doubleCoset_inv_iff.mpr h⟩
  rel_of_mem_doubleCoset hm _ hu h :=
    D.dominanceLE_of_torusPoints_zpow_mul_mem_doubleCoset hπ
      ((IsFractionRing.injective O K).val_inv_notMem_range hp.not_isUnit hπ.symm) hm
      ((D.inv_torusPoints_mul_mul_mem_positivePoints_iff _).mpr (inv_mem hu))
      (D.torusPoints_mul_conj_mem_doubleCoset h)
  mem_of_mem_doubleCoset {l} hl u hu h := by
    have h := (D.torusPoints_zpow_mul_mem_doubleCoset_self_iff hπ hl
      ((D.inv_torusPoints_mul_mul_mem_positivePoints_iff _).mpr (inv_mem hu))).mp
        (D.torusPoints_mul_conj_mem_doubleCoset h)
    rwa [← mul_assoc, mul_inv_cancel_right, mul_inv_cancel_left, inv_mem_iff] at h
  trans _ _ _ := DominanceLE.trans
  antisymm _ _ := DominanceLE.antisymm

/-- **Injectivity of the unnormalized Satake transform.** If addition in the coefficient semiring is
cancellative, a spherical function is determined by its constant terms at the points `π^{-l}`, for
`l` dominant. The residue field may be infinite, and its cardinality need not be invertible in the
coefficients. -/
theorem eq_of_constantTerm_eq {A : Type*} [CommSemiring A] [IsCancelAdd A] (hp : Irreducible p)
    (hπ : (π : K) = algebraMap O K p) {f f' : (φ).range.HeckeFunctionAlgebra A}
    (h : ∀ l ∈ D.dominantCocharacters,
      constantTerm (D.positivePoints K) f (D.torusPoints K fun i ↦ π ^ l i)⁻¹ =
        constantTerm (D.positivePoints K) f' (D.torusPoints K fun i ↦ π ^ l i)⁻¹) : f = f' :=
  (D.isTriangularFamily_torusPoints_zpow_inv hp hπ).eq_of_constantTerm_eq fun l hl ↦
    h l (SetLike.mem_coe.mp hl)

section Ring

variable {A : Type*} [CommRing A] [Ring.HasFiniteQuotients O]

/-- **The unnormalized Satake isomorphism for a split semisimple Chevalley group, on underlying
modules.** Over a discrete valuation ring with finite quotients and any commutative ring `A` of
coefficients, sending a spherical function to its constant terms at the points `π^{-l}`, for `l`
dominant, is an `A`-linear equivalence from the spherical Hecke algebra to the finitely supported
functions on dominant cocharacters. -/
noncomputable def constantTermDominantEquiv (hp : Irreducible p)
    (hπ : (π : K) = algebraMap O K p) :
    (φ).range.HeckeFunctionAlgebra A ≃ₗ[A] (D.dominantCocharacters →₀ A) :=
  ((D.isTriangularFamily_torusPoints_zpow_inv hp hπ).constantTermEquiv
    (fun l _ ↦ D.finite_setOf_dominanceLE_mem_dominantCocharacters l)
    fun _ _ ↦ by
      rw [Subgroup.toConjAct_smul_eq_mulAut_conj_smul]
      exact Commensurable.commensurator_eq_top_iff.mp
        ((D.pointsPresentation O).commensurator_range_map_eq_top (D.pointsPresentation K)) _).trans
    (Finsupp.domLCongr (Equiv.subtypeEquivRight fun _ ↦ SetLike.mem_coe))

/-- The value of `constantTermDominantEquiv` at `l` is the constant term at `π^{-l}`. -/
@[simp]
theorem constantTermDominantEquiv_apply (hp : Irreducible p) (hπ : (π : K) = algebraMap O K p)
    (f : (φ).range.HeckeFunctionAlgebra A) (l : D.dominantCocharacters) :
    D.constantTermDominantEquiv hp hπ f l =
      constantTerm (D.positivePoints K) f
        (D.torusPoints K fun i ↦ π ^ (l : Fin t.rank → ℤ) i)⁻¹ := by
  rw [constantTermDominantEquiv, LinearEquiv.trans_apply, Finsupp.domLCongr_apply,
    Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, IsTriangularFamily.constantTermEquiv_apply,
    Equiv.subtypeEquivRight_symm_apply_coe]

end Ring

end TauCeti.DynkinType.ChevalleyDatum
