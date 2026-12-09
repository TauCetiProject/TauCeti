/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Subalgebra.Center.Basic
public import TauCeti.RepresentationTheory.Smooth.Center.Level

/-!
# Finiteness over the effective centre at a level

Let `G` be a topological group and `A` a commutative ring. The level Hecke algebra, in its raw
endomorphism model, is `Module.End (MonoidAlgebra A G) (ofMulAction A G (G ⧸ K)).asModule`
(`TauCeti.SmoothCenter.EndLevel`). The component of the smooth centre there is transported to the
centre of this `A`-algebra (`TauCeti.SmoothCenter.levelCenterEnd`). Its range
(`TauCeti.SmoothCenter.effectiveCenter`) is the relevant effective categorical centre at level
`K`, rather than the full smooth centre, which can be an infinite product of Bernstein block
centres and need not be finite type.

Two statements package the algebraic endpoint of Bernstein–Deligne's finiteness argument. If an
`A`-algebra `B` is finite type and `A` is Noetherian, then module-finiteness over `φ.range` in that
centre gives both the module-finiteness and finite-type conclusions for the raw endomorphism algebra
and its centre (`TauCeti.SmoothCenter.finite_end_over_center_and_finiteType_center`). In particular
it suffices for the effective centre itself to be finite type and for the corner to be finite over
it (`TauCeti.SmoothCenter.finite_over_center_of_effectiveCenter`).

## Main definitions

* `TauCeti.SmoothCenter.EndLevel`: the raw endomorphism carrier `End_A[G](A[G ⧸ K])`.
* `TauCeti.SmoothCenter.levelCenterEnd`: the component `Z(G, A) → Z(End_A[G](A[G ⧸ K]))`.
* `TauCeti.SmoothCenter.effectiveCenter`: the range of the preceding component.

## References

* J. Bernstein and P. Deligne, *Le « centre » de Bernstein*, Hermann 1984, §§3.1–3.4,
  in particular Proposition 3.3 and Corollaire 3.4.
-/

public section
noncomputable section

open CategoryTheory Representation

universe u v w

namespace TauCeti.SmoothCenter

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]

/-- The raw endomorphism model of the level Hecke algebra `End_A[G](A[G ⧸ K])`. -/
abbrev EndLevel (A : Type u) (G : Type v) [CommRing A] [Group G] (U : Subgroup G) :=
  Module.End (MonoidAlgebra A G) (ofMulAction A G (G ⧸ U)).asModule

/-- The component of the smooth centre at `K`, in the raw endomorphism model. -/
def levelCenterEnd (K : OpenSubgroup G) :
    SmoothCenter.{max u v} A G →ₐ[A] Subalgebra.center A (EndLevel A G (K : Subgroup G)) :=
  (Subalgebra.centerCongr
    (IntertwiningMap.equivAlgEnd (ofMulAction A G (G ⧸ (K : Subgroup G))))).toAlgHom.comp
      (levelCenter K)

/-- The effective categorical centre at level `K`: the range of `levelCenterEnd`, inside the centre
of the raw endomorphism algebra. Only this quotient can be expected to be finite type. -/
def effectiveCenter (K : OpenSubgroup G) :
    Subalgebra A (Subalgebra.center A (EndLevel A G (K : Subgroup G))) :=
  (levelCenterEnd K).range

variable {B : Type w} [CommRing B] [Algebra A B]

omit [SeparatelyContinuousMul G] in
/-- The raw-endomorphism form of the effective-centre reduction. Finiteness over the range of a
finite-type algebra in the centre gives both finiteness conclusions over the whole centre. -/
theorem finite_end_over_center_and_finiteType_center [IsNoetherianRing A]
    (K : OpenSubgroup G)
    (φ : B →ₐ[A] Subalgebra.center A (EndLevel A G (K : Subgroup G)))
    [Algebra.FiniteType A B] [Module.Finite φ.range (EndLevel A G (K : Subgroup G))] :
    Module.Finite (Subalgebra.center A (EndLevel A G (K : Subgroup G)))
        (EndLevel A G (K : Subgroup G)) ∧
      Algebra.FiniteType A (Subalgebra.center A (EndLevel A G (K : Subgroup G))) := by
  let E := EndLevel A G (K : Subgroup G)
  change Module.Finite (Subalgebra.center A E) E ∧ Algebra.FiniteType A (Subalgebra.center A E)
  exact Subalgebra.finite_over_center_and_finiteType_center_of_range (A := E) φ

/-- **The finiteness theorem at a level, reduced to its representation-theoretic inputs.**
If the effective categorical centre is finite type and the raw endomorphism algebra is finite over
it, then the algebra is finite over its centre, which is finite type over the base. -/
theorem finite_over_center_of_effectiveCenter [IsNoetherianRing A] (K : OpenSubgroup G)
    [Algebra.FiniteType A (effectiveCenter (A := A) (G := G) K)]
    [Module.Finite (effectiveCenter (A := A) (G := G) K) (EndLevel A G (K : Subgroup G))] :
    let R := EndLevel A G (K : Subgroup G)
    Module.Finite (Subalgebra.center A R) R ∧ Algebra.FiniteType A (Subalgebra.center A R) := by
  let E := EndLevel A G (K : Subgroup G)
  change Module.Finite (Subalgebra.center A E) E ∧ Algebra.FiniteType A (Subalgebra.center A E)
  exact Subalgebra.finite_over_center_and_finiteType_center_of_finite (R := A) (A := E)
    (effectiveCenter K)

end TauCeti.SmoothCenter
