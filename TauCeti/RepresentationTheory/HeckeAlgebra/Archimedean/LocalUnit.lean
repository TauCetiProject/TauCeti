/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.HeckeAlgebra.Idempotent
public import TauCeti.RepresentationTheory.HeckeAlgebra.Archimedean.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Local units of the archimedean Hecke algebra

Let `K` be a compact subgroup of a real Lie group `G`. Multiplication by the normalized Haar measure
of `K` maps the Hecke algebra `R(K)` of representative functions to the algebra `H(𝔤, K)` of
`K`-finite distributions on `G` supported on `K`. In particular a finite set `S` of irreducible
types of `K` gives an idempotent `e_S` of `H(𝔤, K)`.

These idempotents form a directed local identity: finitely many elements `T` of `H(𝔤, K)` satisfy
`e_S * T = T = T * e_S` for a common `S`. So `H(𝔤, K)`, which need not have a unit, is an
idempotented algebra. On either side the reason is that `T`, being finite under translation by `K`,
is fixed by the density of some `a` in `R(K)`, and that `a = e_S * a = a * e_S` for some `S`.

## Main definitions

* `TauCeti.archimedeanHeckeAlgebra.ofCompact`: the homomorphism `R(K) → H(𝔤, K)`, `a ↦ a · dk`.

## Main results

* `TauCeti.archimedeanHeckeAlgebra.exists_finiteTypeIdempotent_forall_mul_eq_self`: finitely many
  elements of `H(𝔤, K)` have a common two-sided local unit `e_S`.
* `TauCeti.archimedeanHeckeAlgebra.instIsIdempotented`: `H(𝔤, K)` is idempotented.

## References

* D. Flath, *Decomposition of representations into tensor products*, Proc. Sympos. Pure Math. 33,
  Part 1 (1979), 179–183, §3.
* A. W. Knapp and D. A. Vogan, *Cohomological Induction and Unitary Representations*, Princeton
  University Press (1995), Chapter I.
-/

public section

noncomputable section

open WithConv
open scoped ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [SigmaCompactSpace G] {K : Subgroup G}

open CompactlySupportedDistribution CompactHeckeAlgebra

variable [IsTopologicalGroup G] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

namespace archimedeanHeckeAlgebra

variable (I K) in
/-- The homomorphism `R(K) → H(𝔤, K)` which sends a representative function `a` on `K` to the
distribution `a · dk`. -/
def ofCompact : CompactHeckeAlgebra ℂ K →ₙₐ[ℂ] archimedeanHeckeAlgebra I K where
  toFun a := ⟨haarDensity I K (toContinuousMap ℂ K a),
    haarDensity_mem_archimedeanHeckeAlgebra a.toContinuousMap_mem⟩
  map_smul' c a := Subtype.ext <| by simp
  map_zero' := Subtype.ext <| by simp
  map_add' a b := Subtype.ext <| by simp
  map_mul' a b := Subtype.ext <| by simp [haarDensity_mul_haarDensity]

@[simp]
theorem coe_ofCompact (a : CompactHeckeAlgebra ℂ K) :
    (ofCompact I K a : CompactlySupportedDistribution I G) =
      haarDensity I K (toContinuousMap ℂ K a) :=
  (rfl)

/-- Every `T` in the Hecke algebra has a left unit `e_S`. -/
private theorem exists_finiteTypeIdempotent_mul_eq_self {ι : Type*} {models : ι → IrrepModel ℂ K}
    (h : IsIrrepSkeleton models) (T : archimedeanHeckeAlgebra I K) :
    ∃ S, ofCompact I K (finiteTypeIdempotent models S) * T = T := by
  obtain ⟨a, ha, haT⟩ :=
    exists_haarDensity_mul_eq_self (mem_archimedeanHeckeAlgebra_iff.1 T.property).2.1
  let b : CompactHeckeAlgebra ℂ K := toConv ⟨a, ha⟩
  have hb : ofCompact I K b * T = T := Subtype.ext (by simpa [b] using haT)
  obtain ⟨S, hS⟩ := CompactHeckeAlgebra.exists_finiteTypeIdempotent_mul_eq_self h b
  refine ⟨S, ?_⟩
  rw [← hb, ← mul_assoc, ← map_mul, hS]

/-- Every `T` in the Hecke algebra has a right unit `e_S`. -/
private theorem exists_mul_finiteTypeIdempotent_eq_self {ι : Type*} {models : ι → IrrepModel ℂ K}
    (h : IsIrrepSkeleton models) (T : archimedeanHeckeAlgebra I K) :
    ∃ S, T * ofCompact I K (finiteTypeIdempotent models S) = T := by
  obtain ⟨a, ha, haT⟩ :=
    exists_mul_haarDensity_eq_self (mem_archimedeanHeckeAlgebra_iff.1 T.property).2.2
  let b : CompactHeckeAlgebra ℂ K := toConv ⟨a, ha⟩
  have hb : T * ofCompact I K b = T := Subtype.ext (by simpa [b] using haT)
  obtain ⟨S, hS⟩ := CompactHeckeAlgebra.exists_finiteTypeIdempotent_mul_eq_self h b
  refine ⟨S, ?_⟩
  rw [← hb, mul_assoc, ← map_mul, ← (commute_finiteTypeIdempotent models S b).eq, hS]

/-- **The idempotents `e_S` are two-sided local units of `H(𝔤, K)`**: for a skeleton of the unitary
dual of `K`, finitely many elements of the Hecke algebra are fixed on both sides by a common
`e_S`. -/
theorem exists_finiteTypeIdempotent_forall_mul_eq_self {ι : Type*} {models : ι → IrrepModel ℂ K}
    (h : IsIrrepSkeleton models) (s : Finset (archimedeanHeckeAlgebra I K)) :
    ∃ S, ∀ T ∈ s, ofCompact I K (finiteTypeIdempotent models S) * T = T ∧
      T * ofCompact I K (finiteTypeIdempotent models S) = T := by
  classical
  choose L hL using exists_finiteTypeIdempotent_mul_eq_self (I := I) h
  choose R hR using exists_mul_finiteTypeIdempotent_eq_self (I := I) h
  -- a common local unit in `R(K)` of the one-sided units of the elements of `s`
  obtain ⟨S, hS⟩ := CompactHeckeAlgebra.exists_finiteTypeIdempotent_forall_mul_eq_self h
    (s.image (fun T ↦ finiteTypeIdempotent models (L T)) ∪
      s.image fun T ↦ finiteTypeIdempotent models (R T))
  refine ⟨S, fun T hT ↦ ⟨?_, ?_⟩⟩
  · nth_rw 1 [← hL T]
    rw [← mul_assoc, ← map_mul,
      hS _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hT)), hL]
  · nth_rw 1 [← hR T]
    rw [mul_assoc, ← map_mul, ← (commute_finiteTypeIdempotent models S _).eq,
      hS _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hT)), hR]

omit [IsTopologicalGroup G] [MeasurableSpace K] [BorelSpace K] in
/-- **The archimedean Hecke algebra is idempotented.** -/
instance instIsIdempotented : IsIdempotented (archimedeanHeckeAlgebra I K) where
  exists_isIdempotentElem s := by
    have := topologicalGroup_of_lieGroup I ∞ (G := G)
    let _ : MeasurableSpace K := borel K
    have : BorelSpace K := ⟨rfl⟩
    have h := isIrrepSkeleton_model ℂ K
    obtain ⟨S, hS⟩ := exists_finiteTypeIdempotent_forall_mul_eq_self h s
    exact ⟨_, (isIdempotentElem_finiteTypeIdempotent h.pairwise_isEmpty_equiv S).map _, hS⟩

end archimedeanHeckeAlgebra

end TauCeti
