/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.HomExt
public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Standard.SingletonStrata

/-!
# Hom and first extensions for quasihereditary orders

Specializing the criteria on strata to the identity map gives Mazorchuk's
description using standards and its dual using ordinary costandards.

## References

* J. Külshammer, [Towards bound quivers for exact categories](https://arxiv.org/abs/2312.13205),
  Lemma 43 (Mazorchuk).
-/

public section

open CategoryTheory CategoryTheory.Abelian Relation

namespace TauCeti.StratifiedAlgebras

universe t u v w

variable {I : Type w} [PartialOrder I]
variable {R : Type u} [Ring R] {D : LabelledCovers.{u, v} R I}
  {E : I → ModuleCat.{v} R} {ι : ∀ i, D.L i ⟶ E i}

variable [HasExt.{t} (ModuleCat.{v} R)] [∀ i, Injective (E i)]

/-- Mazorchuk's description of the essential order by the first two degrees
of the extension algebra of standards. -/
theorem IsQuasihereditary.essentialLE_eq_reflTransGen_homExtStep_standardQuotient
    (h : IsQuasihereditary D) (hι : ∀ i, IsEssentialMono (ι i)) :
    essentialLE D E = ReflTransGen (fun i j ↦
      homExtStep.{t} (standardQuotient D.P i) (standardQuotient D.P j)) := by
  obtain ⟨hs, hd⟩ := (isQuasihereditary_def D).mp h
  rw [← hd.stratumEssentialLE_id hι,
    hs.stratumEssentialLE_eq_reflTransGen_homExtStep_standardQuotient hι id, map_id_id]

/-- The essential order can also be read from costandards, in the opposite direction. -/
theorem IsQuasihereditary.essentialLE_eq_reflTransGen_homExtStep_costandard
    [∀ i, IsNoetherian R (standardQuotient D.P i)]
    [∀ i, IsArtinian R (standardQuotient D.P i)]
    [∀ i, IsNoetherian R (costandard E i)]
    [∀ i, IsArtinian R (costandard E i)]
    (h : IsQuasihereditary D) (hι : ∀ i, IsEssentialMono (ι i)) :
    essentialLE D E = ReflTransGen (fun i j ↦
      homExtStep.{t} (costandard E j) (costandard E i)) := by
  obtain ⟨hs, hd⟩ := (isQuasihereditary_def D).mp h
  let e := hd.properCostandardIsoCostandard hι
  let : ∀ i, IsNoetherian R (properCostandard ι i) :=
    fun i ↦ isNoetherian_of_linearEquiv (e i).symm.toLinearEquiv
  let : ∀ i, IsArtinian R (properCostandard ι i) :=
    fun i ↦ isArtinian_of_linearEquiv (e i).symm.toLinearEquiv
  rw [← hd.stratumEssentialLE_id hι,
    hs.stratumEssentialLE_eq_reflTransGen_homExtStep_properCostandard hι id, map_id_id]
  apply congrArg ReflTransGen
  funext i j
  apply propext
  exact Iso.homExtStep_congr (e j) (e i)

end TauCeti.StratifiedAlgebras
