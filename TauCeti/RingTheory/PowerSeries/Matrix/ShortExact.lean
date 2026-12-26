/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MulVec.ShortExact
public import TauCeti.RingTheory.PowerSeries.Matrix.Jet
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Short exact sequences over the formal disc

For matrices over a power series ring, short exactness can be checked on the tower
of finite jets. The composite vanishes if it does so at every level. With that
condition in hand, short exactness at the constant term suffices. In particular,
there is no need to choose compatible splittings on the jet rings.

`PowerSeries.shortExact_map_iff_forall_map_jet` performs this comparison after
changing coefficients at each level of the tower.
-/

public section

namespace PowerSeries

open Function
open Matrix

variable {R m n p : Type*} [CommRing R] [Fintype m] [Fintype n]
    {A : Matrix n m R⟦X⟧} {B : Matrix p n R⟦X⟧}

/-- A complex of finite free modules over the power series ring is short exact if and
only if its reduction modulo the variable is. -/
theorem shortExact_iff_map_constantCoeff (h : B * A = 0) :
    A.ShortExact B ↔ (A.map constantCoeff).ShortExact (B.map constantCoeff) := by
  refine ⟨fun hs ↦ hs.map constantCoeff, fun hs ↦ ?_⟩
  rcases subsingleton_or_nontrivial R with ht | ht
  · exact .of_subsingleton _ _
  have := finite_of_mulVec_surjective _ hs.surjective
  cases nonempty_fintype p
  obtain ⟨D, hd, he⟩ := hs.exists_bijective_fromCols_mulVec
  have hc : (D.map C).map constantCoeff = D := by ext; simp
  have hb : Bijective (B * D.map C).mulVec := by
    rw [mulVec_bijective_iff_mulVec_map_constantCoeff_bijective, Matrix.map_mul, hc]
    exact hd
  rw [shortExact_iff_bijective_fromCols_mulVec h hb,
    mulVec_bijective_iff_mulVec_map_constantCoeff_bijective, fromCols_map, hc]
  exact he

/-- Short exactness on every jet is equivalent to short exactness over the power series
ring, without any prior assumption on the composite. -/
theorem shortExact_iff_forall_map_jet :
    A.ShortExact B ↔ ∀ N, (A.map (jet R N)).ShortExact (B.map (jet R N)) := by
  refine ⟨fun h N ↦ h.map _, fun h ↦ ?_⟩
  have hz : B * A = 0 := by
    apply matrix_eq_iff_forall_map_jet_eq.mpr
    intro N
    rw [Matrix.map_mul, (h N).mul_eq_zero, Matrix.map_zero _ (map_zero _)]
  rw [shortExact_iff_map_constantCoeff hz]
  simpa [Matrix.map_map, Function.comp_def] using (h 1).map (jetConstantCoeff R 0)

open scoped Polynomial in
/-- After a coefficient change, short exactness on the formal disc is equivalent to
short exactness on all the scalar extensions of the original jets. -/
theorem shortExact_map_iff_forall_map_jet {S : Type*} [CommRing S] (φ : R →+* S) :
    (A.map (map φ)).ShortExact (B.map (map φ)) ↔ ∀ N,
      ((A.map (jet R N)).map (AdjoinRoot.map φ (Polynomial.X ^ N : R[X])
        (Polynomial.X ^ N : S[X]) (by simp))).ShortExact
      ((B.map (jet R N)).map (AdjoinRoot.map φ (Polynomial.X ^ N : R[X])
        (Polynomial.X ^ N : S[X]) (by simp))) := by
  rw [shortExact_iff_forall_map_jet]
  simp only [Matrix.map_map, Function.comp_def, map_jet]

end PowerSeries
