/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.GradedPair.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Direct sums of graded pairs

The binary direct sum of finite graded spaces is presented by concatenating their coordinate
degrees. Its carrier is identified with the product of the two carriers by
`TauCeti.GradedCoordSpace.prodEquiv`. Under this identification, each grade is the product of
the corresponding grades and the operator of `TauCeti.GradedPair.prod` acts componentwise.
Graded intertwining equivalences can be summed using `TauCeti.GradedPairEquiv.prodCongr`.

These constructions realize direct sums of interval operators as actual graded operators,
retaining separate coordinates even when the summands have identical degrees.

## References

* H. Atobe, S. Kondo, S. Yasuda, *Local newforms for the general linear groups over a
  non-archimedean local field*, Forum of Mathematics, Pi 10 (2022), e24, §3.1.
-/

public section

namespace TauCeti

namespace GradedCoordSpace

variable (S T : GradedCoordSpace)

/-- The binary direct sum, with the coordinate degrees of `S` followed by those of `T`. -/
abbrev prod : GradedCoordSpace :=
  ⟨S.n + T.n, fun i ↦ Sum.elim S.degree T.degree (finSumFinEquiv.symm i)⟩

@[simp]
theorem n_prod : (S.prod T).n = S.n + T.n :=
  (rfl)

/-- Splitting the concatenated coordinates identifies the direct sum carrier with a product. -/
def prodEquiv : (S.prod T).Carrier ≃ₗ[ℂ] S.Carrier × T.Carrier :=
  (LinearEquiv.funCongrLeft ℂ ℂ finSumFinEquiv).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin S.n) (Fin T.n) ℂ ℂ)

@[simp]
theorem prodEquiv_apply_fst (v : (S.prod T).Carrier) (i : Fin S.n) :
    (S.prodEquiv T v).1 i = v (Fin.castAdd T.n i) :=
  (rfl)

@[simp]
theorem prodEquiv_apply_snd (v : (S.prod T).Carrier) (i : Fin T.n) :
    (S.prodEquiv T v).2 i = v (Fin.natAdd S.n i) :=
  (rfl)

@[simp]
theorem prodEquiv_symm_apply_castAdd (v : S.Carrier × T.Carrier) (i : Fin S.n) :
    (S.prodEquiv T).symm v (Fin.castAdd T.n i) = v.1 i := by
  rw [← prodEquiv_apply_fst S T ((S.prodEquiv T).symm v) i, LinearEquiv.apply_symm_apply]

@[simp]
theorem prodEquiv_symm_apply_natAdd (v : S.Carrier × T.Carrier) (i : Fin T.n) :
    (S.prodEquiv T).symm v (Fin.natAdd S.n i) = v.2 i := by
  rw [← prodEquiv_apply_snd S T ((S.prodEquiv T).symm v) i, LinearEquiv.apply_symm_apply]

/-- Splitting coordinates preserves and reflects membership in each grade. -/
@[simp]
theorem mem_grade_prod_iff {a : ℤ} {v : (S.prod T).Carrier} :
    v ∈ (S.prod T).grade a ↔
      (S.prodEquiv T v).1 ∈ S.grade a ∧ (S.prodEquiv T v).2 ∈ T.grade a := by
  simp only [mem_grade_iff]
  rw [← finSumFinEquiv.forall_congr_right]
  simp

/-- Each grade of a binary direct sum is the product of the two grades. -/
theorem map_grade_prod (a : ℤ) :
    ((S.prod T).grade a).map (S.prodEquiv T).toLinearMap =
      (S.grade a).prod (T.grade a) := by
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (mem_grade_prod_iff S T).1 hw
  · intro hv
    refine ⟨(S.prodEquiv T).symm v, ?_, by simp⟩
    exact (mem_grade_prod_iff S T).2 (by simpa using hv)

/-- The dimension of each grade adds under a binary direct sum. -/
theorem finrank_grade_prod (a : ℤ) :
    Module.finrank ℂ ((S.prod T).grade a) =
      Module.finrank ℂ (S.grade a) + Module.finrank ℂ (T.grade a) := by
  rw [← (S.prodEquiv T).finrank_map_eq, map_grade_prod,
    ((S.grade a).prodEquiv (T.grade a)).finrank_eq, Module.finrank_prod]

end GradedCoordSpace

namespace GradedPair

variable {S T : GradedCoordSpace} {d : StepDirection}

/-- The direct sum of two pairs in the same direction, with componentwise operator. -/
def prod (P : GradedPair S d) (Q : GradedPair T d) : GradedPair (S.prod T) d where
  operator := (S.prodEquiv T).symm.toLinearMap.comp
    ((P.operator.prodMap Q.operator).comp (S.prodEquiv T).toLinearMap)
  isHomogeneous := by
    rw [LinearMap.isHomogeneous_def]
    intro a v hv
    have h := (GradedCoordSpace.mem_grade_prod_iff S T).1 hv
    rw [GradedCoordSpace.mem_grade_prod_iff]
    simpa using And.intro (P.isHomogeneous.map_mem h.1) (Q.isHomogeneous.map_mem h.2)

/-- Splitting coordinates turns the direct sum operator into the two component operators. -/
@[simp]
theorem prodEquiv_operator_prod (P : GradedPair S d) (Q : GradedPair T d)
    (v : (S.prod T).Carrier) :
    S.prodEquiv T ((P.prod Q).operator v) =
      (P.operator (S.prodEquiv T v).1, Q.operator (S.prodEquiv T v).2) := by
  simp [prod]

end GradedPair

namespace GradedPairEquiv

variable {S T S' T' : GradedCoordSpace} {d : StepDirection}
  {P : GradedPair S d} {Q : GradedPair T d}
  {P' : GradedPair S' d} {Q' : GradedPair T' d}

/-- The direct sum of two graded intertwining equivalences. -/
def prodCongr (e : GradedPairEquiv P P') (f : GradedPairEquiv Q Q') :
    GradedPairEquiv (P.prod Q) (P'.prod Q') where
  toLinearEquiv := ((S.prodEquiv T).trans (e.toLinearEquiv.prodCongr f.toLinearEquiv)).trans
    (S'.prodEquiv T').symm
  mem_grade_iff' a v := by
    simp only [LinearEquiv.trans_apply, GradedCoordSpace.mem_grade_prod_iff,
      LinearEquiv.apply_symm_apply, LinearEquiv.prodCongr_apply, coe_toLinearEquiv,
      mem_grade_iff]
  map_operator' v := by
    apply (S'.prodEquiv T').injective
    simp [GradedPair.prodEquiv_operator_prod, map_operator]

/-- The direct sum equivalence acts by its two given equivalences after splitting coordinates. -/
@[simp]
theorem prodEquiv_prodCongr (e : GradedPairEquiv P P') (f : GradedPairEquiv Q Q')
    (v : (S.prod T).Carrier) :
    S'.prodEquiv T' (e.prodCongr f v) = (e (S.prodEquiv T v).1, f (S.prodEquiv T v).2) := by
  simp [prodCongr]

end GradedPairEquiv

end TauCeti
