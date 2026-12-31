/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
public import TauCeti.NumberTheory.WeilNumber.Weight.IotaDecomposition
public import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.Adjoint
public import TauCeti.RepresentationTheory.WeilDeligne.Local.Basic
public import TauCeti.RepresentationTheory.WeilDeligne.Pure
import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.MonodromyUnique
import TauCeti.RepresentationTheory.WeilDeligne.MonodromyUnique

/-!
# Pure Weil–Deligne parameters of a local field are determined by their Weil action

Let `K` be a nonarchimedean local field, with local Weil group `W_K`, and let `E` be a field of
characteristic zero. This file specializes the uniqueness of the monodromy operator of a pure
parameter (`TauCeti.WeilDeligneParameter.IsPure.nonempty_iso_iff`) to the parameters `(V, r, N)` of
`W_K`: a pure parameter is determined up to isomorphism by the representation `r` of `W_K`, and so
is its weight when the space is nonzero. Finiteness of the inertia image and the existence of a
geometric Frobenius lift, which are hypotheses for a general group with a degree, hold for `W_K`.
The representation `r` need not be semisimple.

The same holds for the parameters `(φ, N)` of `W_K` with values in an affine group `G` of finite
type over an algebraically closed field: if the adjoint composite is pure of weight `0`, then `φ`
determines `N` up to conjugation. For an L-group the conjugating point can be taken in the dual
group, and in general in any closed subgroup with the full Lie algebra.

## Main results

* `TauCeti.LocalWeilDeligneParameter.eq_of_isPure_of_equiv`: pure parameters on nonzero spaces with
  isomorphic Weil actions have the same weight.
* `TauCeti.LocalWeilDeligneParameter.exists_equiv_apply_N_of_isPure`: two monodromy operators
  completing the same representation of `W_K` to a pure parameter are conjugate by an automorphism
  of that representation.
* `TauCeti.LocalWeilDeligneParameter.nonempty_iso_iff_of_isPure`: two pure parameters are isomorphic
  exactly when their Weil actions are.
* `TauCeti.ClassFieldTheory.exists_conj_eq_of_isPure_adjointComp_weilGroup`: two parameters with
  values in an affine group, with the same `φ` and with adjoint composites pure of weight `0`, are
  conjugate.
* `TauCeti.ClassFieldTheory.exists_conj_eq_of_isMonodromyGrading_iotaWeightPart_weilGroup`: the same
  for the weights at one embedding of the coefficient field into `ℂ` for each parameter.
* `TauCeti.ClassFieldTheory.exists_conj_eq_iff_of_isPure_adjointComp_weilGroup`: two such parameters
  are conjugate exactly when their homomorphisms are.

## References

* R. Taylor, T. Yoshida, *Compatibility of local and global Langlands correspondences*, J. Amer.
  Math. Soc. 20 (2007), Lemma 1.4 (4), for semisimple `r`.
* W. T. Gan, M. Harris, W. Sawin, *Local parameters of supercuspidal representations*, §3.1,
  Lemma 3.5, for parameters with values in an L-group.
-/

public section

namespace TauCeti.LocalWeilDeligneParameter

open ClassFieldTheory

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {E V V' : Type*} [Field E] [Algebra ℚ E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
  [AddCommGroup V'] [Module E V'] [FiniteDimensional E V'] {w w' : ℤ}
  {D : LocalWeilDeligneParameter K E V}

/-- **The weight of a pure parameter of a local field on a nonzero space is determined by its Weil
action.** -/
theorem eq_of_isPure_of_equiv [Nontrivial V] {D' : LocalWeilDeligneParameter K E V'}
    (h : D.IsPure w) (h' : D'.IsPure w') (e : D.r.Equiv D'.r) : w = w' := by
  obtain ⟨Φ, hΦ⟩ := surjective_weilDegree K (Multiplicative.ofAdd (-1))
  exact h.eq_of_equiv h' e hΦ

/-- **The monodromy operator of a pure parameter of a local field is unique**: if two pure
parameters on the same space have the same Weil action, an automorphism of this action conjugates
one monodromy operator to the other. -/
theorem exists_equiv_apply_N_of_isPure {D' : LocalWeilDeligneParameter K E V} (h : D.IsPure w)
    (h' : D'.IsPure w') (hr : D'.r = D.r) :
    ∃ e : D.r.Equiv D.r, ∀ v, e (D.N v) = D'.N (e v) := by
  obtain ⟨Φ, hΦ⟩ := surjective_weilDegree K (Multiplicative.ofAdd (-1))
  exact h.exists_equiv_apply_N h' hr D.finite_image_ker hΦ

/-- **A pure Weil–Deligne parameter of a local field is determined by its Weil action**: two pure
parameters are isomorphic exactly when their Weil actions are isomorphic representations. -/
theorem nonempty_iso_iff_of_isPure {D' : LocalWeilDeligneParameter K E V'} (h : D.IsPure w)
    (h' : D'.IsPure w') :
    Nonempty (WeilDeligneParameter.Iso D D') ↔ Nonempty (D.r.Equiv D'.r) := by
  obtain ⟨Φ, hΦ⟩ := surjective_weilDegree K (Multiplicative.ofAdd (-1))
  exact h.nonempty_iso_iff h' D.finite_image_ker hΦ

end TauCeti.LocalWeilDeligneParameter

namespace TauCeti.ClassFieldTheory

open GroupWeilDeligneParameter
open _root_.ValuativeRel

universe u

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {E H : Type u} [Field E] [IsAlgClosed E] [CommRing H] [HopfAlgebra E H] [Algebra.FiniteType E H]
  {D D' : GroupWeilDeligneParameter E (WeilGroup K) H (weilDegree K) (Nat.card 𝓀[K])}
  {J : HopfIdeal E H}

/-- **The monodromy of a parameter of a local field with pure adjoint composite is unique.** Two
parameters of `W_K` with values in an affine group, with the same homomorphism and with adjoint
composites pure of weight `0`, are conjugate by a point of any closed subgroup with the full Lie
algebra. -/
theorem exists_conj_eq_of_isPure_adjointComp_weilGroup [Algebra ℚ E] (h : D.adjointComp.IsPure 0)
    (h' : D'.adjointComp.IsPure 0) (hφ : D'.φ = D.φ) (hJ : J.lieSubalgebra (B := E) = ⊤) :
    ∃ g ∈ CommHopfAlgCat.quotientPointsSubgroup (.of E H) J (CommAlgCat.of E E),
      D.conj g = D' := by
  obtain ⟨Φ, hΦ⟩ := surjective_weilDegree K (Multiplicative.ofAdd (-1))
  exact GroupWeilDeligneParameter.exists_conj_eq_of_isPure_adjointComp h h' hφ
    (finite_image_ker_weilDegree D.φ D.isOpen_ker) hΦ hJ

/-- **The monodromy of a parameter of a local field is unique for weights at embeddings.** Let
`ι` and `ι'` be embeddings of the coefficient field into `ℂ`, and let `Φ` be a geometric Frobenius
lift. Let `(φ, N)` and `(φ, N')` be parameters of `W_K` with the same homomorphism `φ`. If the
`ι`-weight parts of `Ad(φ(Φ))` are a monodromy grading centred at `0` of `ad N`, and the `ι'`-weight
parts are one of `ad N'`, then the parameters are conjugate by a point of any closed subgroup with
the full Lie algebra. -/
theorem exists_conj_eq_of_isMonodromyGrading_iotaWeightPart_weilGroup (ι ι' : E →+* ℂ)
    {Φ : WeilGroup K} (hΦ : weilDegree K Φ = Multiplicative.ofAdd (-1))
    (h : D.adjointComp.N.IsMonodromyGrading 0
      fun k ↦ iotaWeightPart ι (Nat.card 𝓀[K] : ℝ) (k : ℝ) (D.adjointComp.r Φ))
    (h' : D'.adjointComp.N.IsMonodromyGrading 0
      fun k ↦ iotaWeightPart ι' (Nat.card 𝓀[K] : ℝ) (k : ℝ) (D'.adjointComp.r Φ))
    (hφ : D'.φ = D.φ) (hJ : J.lieSubalgebra (B := E) = ⊤) :
    ∃ g ∈ CommHopfAlgCat.quotientPointsSubgroup (.of E H) J (CommAlgCat.of E E),
      D.conj g = D' :=
  GroupWeilDeligneParameter.exists_conj_eq_of_isMonodromyGrading_iotaWeightPart ι ι'
    Finite.one_lt_card.ne' h h' hφ (finite_image_ker_weilDegree D.φ D.isOpen_ker) hΦ hJ

/-- **A parameter of a local field with pure adjoint composite is determined by its Weil part.** Two
parameters of `W_K` with values in an affine group, with adjoint composites pure of weight `0`, are
conjugate by a point of a closed subgroup with the full Lie algebra exactly when their homomorphisms
are. This applies in particular to pure parameters
(`TauCeti.GroupWeilDeligneParameter.IsPure.isPure_adjointComp`). -/
theorem exists_conj_eq_iff_of_isPure_adjointComp_weilGroup [Algebra ℚ E]
    (h : D.adjointComp.IsPure 0) (h' : D'.adjointComp.IsPure 0)
    (hJ : J.lieSubalgebra (B := E) = ⊤) :
    (∃ g ∈ CommHopfAlgCat.quotientPointsSubgroup (.of E H) J (CommAlgCat.of E E),
      D.conj g = D') ↔
    ∃ g ∈ CommHopfAlgCat.quotientPointsSubgroup (.of E H) J (CommAlgCat.of E E),
      ∀ w, D'.φ w = g * D.φ w * g⁻¹ := by
  obtain ⟨Φ, hΦ⟩ := surjective_weilDegree K (Multiplicative.ofAdd (-1))
  exact GroupWeilDeligneParameter.exists_conj_eq_iff_of_isPure_adjointComp h h'
    (finite_image_ker_weilDegree D.φ D.isOpen_ker) hΦ hJ

end TauCeti.ClassFieldTheory
