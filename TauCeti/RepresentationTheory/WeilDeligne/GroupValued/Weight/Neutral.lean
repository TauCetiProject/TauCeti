/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.WeightCocharacter.Tangent
public import TauCeti.Algebra.Lie.Sl2.TripleOrZero.Basic
public import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.Pure
import TauCeti.Algebra.AlgebraicGroup.Representation.Kernel
import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation.Equivariance
import TauCeti.LinearAlgebra.End.MonodromyFiltration.Sl2
import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.Sl2Triple

/-!
# The weight element of a pure parameter

Let `(φ, N)` be a pure Weil–Deligne parameter with values in an affine group `G`
(`TauCeti.GroupWeilDeligneParameter.IsPure`), and let `Φ` be a geometric Frobenius lift. Then `φ(Φ)`
is mixed, and on every representation `ρ` of `G` its weight parts are a monodromy grading of
`dρ(N)`. If `(h, e, N)` is an `sl₂` triple in the Lie algebra of `G`, then the eigenspaces of
`dρ(h)` are another one. Two monodromy gradings of the same operator have pieces of the same
dimensions, so **the weights of `φ(Φ)` have the multiplicities of `h`**
(`TauCeti.GroupWeilDeligneParameter.IsPure.count_weightMultiset_eq_finrank_eigenspace`).

The same holds for every parameter `(φ₁, N₁)` such that the semisimple parts of `φ₁(Φ)` and `φ(Φ)`
are conjugate
(`TauCeti.GroupWeilDeligneParameter.IsPure.count_weightMultiset_eq_finrank_eigenspace_of_isConj`).

If moreover `Ad(φ(Φ))` fixes `h`, then the two gradings are equal, so **the weight element of `φ(Φ)`
is `h`** (`TauCeti.GroupWeilDeligneParameter.IsPure.weightElement_eq`). If the cotangent space of
`G` is finite-dimensional, then such a triple exists, so the weight element is the neutral element
of a triple with lowering element `N`
(`TauCeti.GroupWeilDeligneParameter.IsPure.exists_isSl2TripleOrZero`). In other words, the real part
of the semisimple part of `φ(Φ)` is then `h / 2`, the central point of the nilpotent orbit of `N`.
The statements include the case `N = 0`, with the zero triple (`TauCeti.IsSl2TripleOrZero`).

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §10.2, proof of Theorem 10.3.
* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.6.
-/

public section

open Module TauCeti.HopfAlgebra WithConv

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

universe u

namespace GroupWeilDeligneParameter

variable {E H : Type u} {W : Type*} [Field E] [Algebra ℚ E] [Group W] [TopologicalSpace W]
  [SeparatelyContinuousMul W] [CommRing H] [_root_.HopfAlgebra E H] {deg : W →* Multiplicative ℤ}
  {q : ℕ} {D D' : GroupWeilDeligneParameter E W H deg q} {Φ : W}
  {h e : Derivation E H (Bialgebra.CounitAlgebra E H E)}

/-- **The weights of a pure parameter.** Let `(φ, N)` be pure, let `Φ` be a geometric Frobenius
lift, and let `h` be the neutral element of an `sl₂` triple `(h, e, N)`, or `0` if `N = 0`. On every
representation, the multiplicity of the weight `i` of `φ(Φ)` is the dimension of the eigenspace of
`h` at `i`. It is not assumed that `Ad(φ(Φ))` fixes `h`. -/
theorem IsPure.count_weightMultiset_eq_finrank_eigenspace (hD : D.IsPure)
    (hΦ : deg Φ = Multiplicative.ofAdd (-1)) (t : IsSl2TripleOrZero h e D.N)
    (M : Type*) [AddCommGroup M] [Module E M] [Comodule E H M] [FiniteDimensional E M] (i : ℤ) :
    (weightMultiset q (Comodule.basePointsRepresentation (R := E) (H := H) M (D.φ Φ))).count i =
      finrank E ((Comodule.differential (R := E) (H := H) (M := M) h).eigenspace (i : E)) := by
  have : CharZero E := algebraRat.charZero E
  have hG := (hD.isPure_algebraicComp M).isMonodromyGrading hΦ
  rw [algebraicComp_N, algebraicComp_r] at hG
  rw [count_weightMultiset ((hD.isMixedPoint hΦ).isMixed_basePointsRepresentation M)]
  exact hG.finrank_eq (t.map _).isMonodromyGrading_eigenspace i

variable [IsAlgClosed E]

/-- **The weights of a parameter with the semisimplification of a pure parameter.** Let `(φ', N')`
be a pure parameter and `h` the neutral element of an `sl₂` triple `(h, e, N')`, or `0` if `N' = 0`.
If the semisimple parts of `φ'(Φ)` and `φ(Φ)` are conjugate, for a geometric Frobenius lift `Φ`,
then the multiplicity of the weight `i` of `φ(Φ)` on every representation is the dimension of the
eigenspace of `h` at `i`. -/
theorem IsPure.count_weightMultiset_eq_finrank_eigenspace_of_isConj (hD' : D'.IsPure)
    (hΦ : deg Φ = Multiplicative.ofAdd (-1)) (t : IsSl2TripleOrZero h e D'.N)
    (hconj : IsConj (Point.semisimplePart E H E (D'.φ Φ)) (Point.semisimplePart E H E (D.φ Φ)))
    (M : Type u) [AddCommGroup M] [Module E M] [Comodule E H M] [FiniteDimensional E M] (i : ℤ) :
    (weightMultiset q (Comodule.basePointsRepresentation (R := E) (H := H) M (D.φ Φ))).count i =
      finrank E ((Comodule.differential (R := E) (H := H) (M := M) h).eigenspace (i : E)) := by
  have hmix' := hD'.isMixedPoint hΦ
  have hmix := (isMixedPoint_iff_of_isConj_semisimplePart hconj).1 hmix'
  obtain ⟨x, hx⟩ :=
    hmix'.exists_adjointRepresentation_weightElement_eq_of_isConj_semisimplePart hmix hconj
  rw [hmix.count_weightMultiset_eq_finrank_eigenspace, ← hx,
    Comodule.finrank_eigenspace_differential_adjointRepresentation,
    ← hmix'.count_weightMultiset_eq_finrank_eigenspace,
    hD'.count_weightMultiset_eq_finrank_eigenspace hΦ t]

/-- **The weight element of a pure parameter is a neutral element.** Let `(φ, N)` be pure, let `Φ`
be a geometric Frobenius lift, and let `h` be the neutral element of an `sl₂` triple `(h, e, N)`, or
`0` if `N = 0`. If `Ad(φ(Φ))` fixes `h`, then `h` is the weight element of `φ(Φ)`. -/
theorem IsPure.weightElement_eq (hD : D.IsPure) (hΦ : deg Φ = Multiplicative.ofAdd (-1))
    (t : IsSl2TripleOrZero h e D.N)
    (hh : Derivation.adjointRepresentation E H E (D.φ Φ) h = h) :
    (hD.isMixedPoint hΦ).weightElement = h := by
  have : CharZero E := algebraRat.charZero E
  have hmix := hD.isMixedPoint hΦ
  refine sub_eq_zero.1 ((Derivation.eq_zero_iff_forall_differential_eq_zero _).2
    fun M _ _ _ _ ↦ ?_)
  -- Both the weight parts of `φ(Φ)` and the eigenspaces of `h` are monodromy gradings of `N`, and
  -- `φ(Φ)` preserves the eigenspaces of `h`, so the two gradings agree.
  have hG := (hD.isPure_algebraicComp M).isMonodromyGrading hΦ
  rw [algebraicComp_N, algebraicComp_r] at hG
  have hG' :=
    (t.map (Comodule.differential (R := E) (H := H) (M := M))).isMonodromyGrading_eigenspace
  have hcomm : Commute (Comodule.basePointsRepresentation (R := E) (H := H) M (D.φ Φ))
      (Comodule.differential (R := E) (H := H) (M := M) h) := by
    rw [commute_iff_eq, Comodule.basePointsRepresentation_mul_differential,
      Derivation.adDerivation_pointsMulEquiv_symm, hh]
  have heq := hG.eq_of_le_iSup_inf hG' fun j ↦
    (hmix.isMixed_basePointsRepresentation M).le_iSup_inf_weightPart fun _ hv ↦
      Module.End.mapsTo_genEigenspace_of_comm hcomm.symm _ _ hv
  -- The weight element and `h` act by the same scalars on the pieces of this grading.
  rw [map_sub, sub_eq_zero, ← LinearMap.eqLocus_eq_top, eq_top_iff,
    ← hG'.isInternal.submodule_iSup_eq_top]
  refine iSup_le fun j v hv ↦ ?_
  have hv' := hv
  rw [congrFun heq j, ← hmix.eigenspace_differential_weightElement M j] at hv'
  exact (Module.End.mem_eigenspace_iff.1 hv').trans (Module.End.mem_eigenspace_iff.1 hv).symm

/-- **The weight element of a pure parameter belongs to a triple.** Let `(φ, N)` be a pure parameter
with values in an affine group with finite-dimensional cotangent space, and let `Φ` be a geometric
Frobenius lift. Then `N` is the lowering element of an `sl₂` triple, zero if `N = 0`, whose neutral
element is the weight element of `φ(Φ)`. -/
theorem IsPure.exists_isSl2TripleOrZero [Module.Finite E (Bialgebra.CotangentSpace E H)]
    (hD : D.IsPure) (hΦ : deg Φ = Multiplicative.ofAdd (-1)) :
    ∃ e, IsSl2TripleOrZero (hD.isMixedPoint hΦ).weightElement e D.N := by
  rcases eq_or_ne D.N 0 with hN | hN
  · have t : IsSl2TripleOrZero 0 0 D.N := hN.symm ▸ isSl2TripleOrZero_zero
    exact ⟨0, (hD.weightElement_eq hΦ t (map_zero _)).symm ▸ t⟩
  · obtain ⟨h, e, t, hh⟩ := hD.exists_isSl2Triple hN hΦ
    rw [Derivation.adDerivation_pointsMulEquiv_symm] at hh
    exact ⟨e, (hD.weightElement_eq hΦ t.isSl2TripleOrZero hh).symm ▸ t.isSl2TripleOrZero⟩

end GroupWeilDeligneParameter

end TauCeti
