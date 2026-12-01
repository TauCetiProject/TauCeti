/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralGL
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Local integrality of finite adelic matrices

The image of the integral general linear group is determined place by place. In particular,
a change of basis at finitely many places can be tested locally without constructing the
entries of a global inverse over the integral adeles.
-/

public section

open Matrix

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The integral projection of a matrix gives its adelic component after inclusion into
the completion. -/
@[simp] theorem map_subtype_map_integralProj (v : HeightOneSpectrum R)
    (g : GL ι (integralAdeles R K)) :
    GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype
      (GeneralLinearGroup.map (integralProj K v) g) =
    GeneralLinearGroup.map (proj K v) (integralGL K ι g) := by
  apply Units.ext
  ext i j
  simp [GeneralLinearGroup.map_apply]

/-- An invertible adelic matrix lies in the image of the integral general linear group if
and only if every local component belongs to the general linear group of the local integers. -/
theorem mem_range_integralGL_iff_forall_place {g : GL ι (FiniteAdeleRing R K)} :
    g ∈ (integralGL K ι).range ↔ ∀ v : HeightOneSpectrum R,
      GeneralLinearGroup.map (proj K v) g ∈
        (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype).range := by
  constructor
  · rintro ⟨g, rfl⟩ v
    exact ⟨GeneralLinearGroup.map (integralProj K v) g, map_subtype_map_integralProj v g⟩
  · intro h
    have he (v : HeightOneSpectrum R) := (GeneralLinearGroup.mem_range_map_subtype_iff
      (v.adicCompletionIntegers K).toSubring).mp (h v)
    rw [mem_range_integralGL_iff]
    constructor <;> intro i j <;> apply mem_integralAdeles.mpr <;> intro v
    · simpa only [GeneralLinearGroup.map_apply, RingHom.coe_coe, proj_apply,
        ValuationSubring.mem_toSubring] using (he v).1 i j
    · simpa only [← map_inv, GeneralLinearGroup.map_apply, RingHom.coe_coe, proj_apply,
        ValuationSubring.mem_toSubring] using (he v).2 i j

end IsDedekindDomain.FiniteAdeleRing
