/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Product
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.AbelianScheme.FaltingsMetric.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.AbelianScheme.Lattice.Product

/-!
# The Faltings metric of a product

For abelian schemes `A` and `B` over `Spec ℂ` of relative dimensions `m` and `n`, the top exterior
power of the cotangent space of `A × B` at zero is spanned by the products `p^* α ∧ q^* β` of pulled
back top-degree elements, for the projections `p` and `q`. This file proves

`⟨p^* α ∧ q^* β, p^* α' ∧ q^* β'⟩ = ⟨α, α'⟩ ⟨β, β'⟩`

for the Faltings metrics: the period lattice of `A × B` is the product of the period lattices.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianScheme.faltingsForm_prod`: the Faltings metric of a product.

## References

* G. Faltings, C.-L. Chai, *Degeneration of Abelian Varieties*, Chapter V, Definition 4.1.
-/

public section

open CategoryTheory AlgebraicGeometry Module exteriorPower ZLattice
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianScheme

open TauCeti.SchemePointTopology

variable {A B : AbelianScheme (Spec (.of ℂ))}

/-- The exterior powers of the cotangent space vanish above the relative dimension. -/
private theorem eq_zero_of_relativeDimension_lt {n : ℕ}
    (hn : A.relativeDimension (IsLocalRing.closedPoint ℂ) < n)
    (α : ⋀[ℂ]^n A.toAbelianVariety.CotangentSpace) : α = 0 :=
  eq_zero_of_finrank_lt n (by
    rwa [AbelianVariety.finrank_cotangentSpace, finrank_tangentSpace_toAbelianVariety]) α

/-- In degrees other than the relative dimensions, both sides of the product formula are zero. -/
private theorem faltingsForm_prod_of_ne {m n : ℕ}
    (hmn : ¬(A.relativeDimension (IsLocalRing.closedPoint ℂ) = m ∧
      B.relativeDimension (IsLocalRing.closedPoint ℂ) = n))
    (α α' : ⋀[ℂ]^m A.toAbelianVariety.CotangentSpace)
    (β β' : ⋀[ℂ]^n B.toAbelianVariety.CotangentSpace) :
    (A.prod B).faltingsForm (m + n)
        (wedge ℂ _ m n
          (map m (AbelianVariety.cotangentSpaceMap (toAbelianVarietyHom (prod.fst A B))) α)
          (map n (AbelianVariety.cotangentSpaceMap (toAbelianVarietyHom (prod.snd A B))) β))
        (wedge ℂ _ m n
          (map m (AbelianVariety.cotangentSpaceMap (toAbelianVarietyHom (prod.fst A B))) α')
          (map n (AbelianVariety.cotangentSpaceMap (toAbelianVarietyHom (prod.snd A B))) β')) =
      A.faltingsForm m α α' * B.faltingsForm n β β' := by
  have hr : A.faltingsForm m α α' * B.faltingsForm n β β' = 0 := by
    rcases not_and_or.1 hmn with h | h <;> simp [faltingsForm_eq_zero h]
  rw [hr]
  by_cases hs : (A.prod B).relativeDimension (IsLocalRing.closedPoint ℂ) = m + n
  · have hd := (relativeDimension_prod A B _).symm.trans hs
    -- One of the two degrees exceeds the relative dimension, so one of the factors is zero.
    rcases lt_or_ge (A.relativeDimension (IsLocalRing.closedPoint ℂ)) m with h | h
    · rw [eq_zero_of_relativeDimension_lt h α, map_zero, map_zero, LinearMap.zero_apply, map_zero,
        LinearMap.zero_apply]
    · rw [eq_zero_of_relativeDimension_lt (by omega) β, map_zero, map_zero, map_zero,
        LinearMap.zero_apply]
  · simp [faltingsForm_eq_zero hs]

/-- **The Faltings metric of a product of abelian schemes**: for the two projections `p` and `q`,
one has `⟨p^* α ∧ q^* β, p^* α' ∧ q^* β'⟩ = ⟨α, α'⟩ ⟨β, β'⟩`. This holds in all degrees `m` and `n`,
and both sides are zero unless these are the relative dimensions of the two factors. -/
theorem faltingsForm_prod {m n : ℕ}
    (α α' : ⋀[ℂ]^m A.toAbelianVariety.CotangentSpace)
    (β β' : ⋀[ℂ]^n B.toAbelianVariety.CotangentSpace) :
    (A.prod B).faltingsForm (m + n)
        (wedge ℂ _ m n
          (map m (AbelianVariety.cotangentSpaceMap (toAbelianVarietyHom (prod.fst A B))) α)
          (map n (AbelianVariety.cotangentSpaceMap (toAbelianVarietyHom (prod.snd A B))) β))
        (wedge ℂ _ m n
          (map m (AbelianVariety.cotangentSpaceMap (toAbelianVarietyHom (prod.fst A B))) α')
          (map n (AbelianVariety.cotangentSpaceMap (toAbelianVarietyHom (prod.snd A B))) β')) =
      A.faltingsForm m α α' * B.faltingsForm n β β' := by
  by_cases hmn : A.relativeDimension (IsLocalRing.closedPoint ℂ) = m ∧
      B.relativeDimension (IsLocalRing.closedPoint ℂ) = n
  swap
  · exact faltingsForm_prod_of_ne hmn α α' β β'
  obtain ⟨rfl, rfl⟩ := hmn
  have hA := A.isUniformization_uniformization
  have hB := B.isUniformization_uniformization
  have h := (A.prod B).isUniformization_uniformization
  obtain ⟨F, hΛ, h₁, h₂⟩ := exists_linearEquiv_periodLattice_prod (A := A) (B := B)
  let T := toAbelianVarietyTangentSpaceEquiv h
  let b := Pi.basisFun ℂ (Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)))
  let b' := Pi.basisFun ℂ (Fin (B.relativeDimension (IsLocalRing.closedPoint ℂ)))
  -- The value of the form of `p^* x ∧ q^* y` on the product basis.
  have hval (x : ⋀[ℂ]^_ A.toAbelianVariety.CotangentSpace)
      (y : ⋀[ℂ]^_ B.toAbelianVariety.CotangentSpace) :
      ((uniformizationFormEquiv h _ (wedge ℂ _ _ _
        (map _ (AbelianVariety.cotangentSpaceMap (toAbelianVarietyHom (prod.fst A B))) x)
        (map _ (AbelianVariety.cotangentSpaceMap (toAbelianVarietyHom (prod.snd A B))) y))
          ).compLinearMap F.symm.toLinearMap)
          (Sum.elim (fun i ↦ (b i, 0)) (fun i ↦ (0, b' i)) ∘ finSumFinEquiv.symm) =
        uniformizationFormEquiv hA _ x b * uniformizationFormEquiv hB _ y b' := by
    have hv : (fun i ↦ T (F.symm ((Sum.elim (fun i ↦ (b i, 0)) (fun i ↦ (0, b' i)) ∘
        finSumFinEquiv.symm) i))) =
          Fin.append (fun i ↦ T (F.symm (b i, 0))) fun i ↦ T (F.symm (0, b' i)) := by
      ext i : 1
      induction i using Fin.addCases <;> simp
    rw [AlternatingMap.compLinearMap_apply, uniformizationFormEquiv_apply]
    refine (congrArg _ hv).trans ?_
    rw [AbelianVariety.exteriorPowerCotangentEquiv_wedge_map_append _ _ _ _ _
        fun j ↦ (h₁ _).trans (map_zero _),
      AbelianVariety.exteriorPowerCotangentEquiv_map,
      AbelianVariety.exteriorPowerCotangentEquiv_map, AlternatingMap.compLinearMap_apply,
      AlternatingMap.compLinearMap_apply, uniformizationFormEquiv_apply,
      uniformizationFormEquiv_apply]
    simp only [T, h₁, h₂]
  have hΛ' : A.periodLattice.prod B.periodLattice =
      (A.prod B).periodLattice.comap (F.symm.toLinearMap.restrictScalars ℤ) := by
    ext z
    exact ((hΛ (F.symm z)).trans (by rw [F.apply_symm_apply])).symm
  have := (A.prod B).discreteTopology_periodLattice
  have := (A.prod B).isZLattice_periodLattice
  rw [faltingsForm_def, faltingsForm_def, faltingsForm_def,
    ← topFormInner_compLinearMap_of_eq F.symm hΛ',
    topFormInner_prod _ finSumFinEquiv (hval α β) (hval α' β')]

end TauCeti.AlgebraicGeometry.AbelianScheme
