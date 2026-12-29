/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.WeightExcess
public import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.Weight.Array
public import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.Weight.Neutral
import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation.Equivariance

/-!
# Elimination of extraneous points

Let `G` be a linearly reductive affine group over an algebraically closed field `E` of
characteristic zero, for example the dual group of a split semisimple group over an algebraic
closure of `ℚ_ℓ`. Consider a lisse sheaf with a weight filtration on a curve over a finite field,
defined by a homomorphism to `G(E)` and a faithful representation `V` of `G`, through

* the image `γ` of a Frobenius element at a place where the sheaf is unramified. It is pure of
  weight `i` on the step `F i ⧸ F (i - 1)` of the filtration;
* the Weil–Deligne parameter `(φ, N)` at a missing place `u`. For it, the graded pieces of `F` are
  pure in the sense of the monodromy filtration.

Suppose that the semisimplification of `(φ, N)` is known: at a geometric Frobenius lift `Φ`, the
semisimple part of `φ(Φ)` is conjugate to that of `φ'(Φ)`, for a **pure** parameter `(φ', N')`. Let
`h` be the neutral element of an `sl₂` triple `(h, e, N')`, or `0` if `N' = 0`. This is the
situation of Ciubotaru and Harris, where the local component at `u` of an automorphic representation
is the Aubert dual of a discrete series representation with parameter `(φ', N')`.

The weight element of `γ` (`TauCeti.HopfAlgebra.IsMixedPoint.weightElement`) is twice the real part
of `γ`. The question is whether it is conjugate to `h`, so that the real part of `γ` is the central
point `h / 2` of the nilpotent orbit of `N'`. A priori there may be other candidates, for instance
from the classification of unitary spherical representations. A candidate `z` is **extraneous** if
it has a weight excess over `h` (`Derivation.HasWeightExcess`): on some representation, the greatest
weight at which the multiplicities for `z` and `h` differ is more frequent for `z`. This file proves
that **extraneous candidates do not occur**
(`TauCeti.GroupWeilDeligneParameter.exists_adjointRepresentation_weightElement_eq`).

The proof compares the two places. By purity of `(φ', N')`, the weights of `φ(Φ)` on every
representation have the multiplicities of `h`. The weight filtration has pure graded pieces at `u`,
so the greatest weight at which the multiplicities for `γ` and `φ(Φ)` differ is less frequent for
`γ` (`TauCeti.GroupWeilDeligneParameter.count_weightMultiset_le`).

If the weight element of `γ` is conjugate to `h`, then the multiplicities at the two places agree.
It follows that the monodromy of `(φ, N)` vanishes on all graded pieces, so that `φ(Φ)` is pure on
them, and that the weight elements at all other places are conjugate to `h`.

Excesses in the adjoint representation are computed in `TauCeti.finrank_eigenspace_ad_F4_B3` and the
other theorems of that file, for the exceptional groups. For the classical groups, the candidates
are hyperbolic shifts `h + y`, and
`TauCeti.GroupWeilDeligneParameter.eq_zero_of_isHyperbolicShift` says that `y = 0`. If `N' = 0`,
every nonzero element is extraneous, and no list of candidates is needed
(`TauCeti.GroupWeilDeligneParameter.weightElement_eq_zero_of_N_eq_zero`).

## Main results

* `TauCeti.GroupWeilDeligneParameter.not_hasWeightExcess_weightElement`: the weight element of `γ`
  has no weight excess over `h`.
* `TauCeti.GroupWeilDeligneParameter.exists_adjointRepresentation_weightElement_eq`: if it is
  conjugate to `h` or to an extraneous element, then it is conjugate to `h`.
* `TauCeti.GroupWeilDeligneParameter.eq_zero_of_isHyperbolicShift`: if it is conjugate to a
  hyperbolic shift `h + y`, then `y = 0`.
* `TauCeti.GroupWeilDeligneParameter.gradedPiece_N_eq_zero_of_weightElement` and
  `TauCeti.GroupWeilDeligneParameter.gradedPiece_biSup_weightPart_N_eq_zero_of_weightElement`: if it
  is conjugate to `h`, the monodromy of `(φ, N)` vanishes on the graded pieces of `V`, and of every
  representation.
* `TauCeti.GroupWeilDeligneParameter.exists_adjointRepresentation_weightElement_eq_of_isGradedPure`:
  if it is conjugate to `h`, then so are the weight elements at all other places.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §8.2 and §10.2, Theorem 10.3 and Remark 10.7.
* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.8.
-/

public section

open Module TauCeti.HopfAlgebra WithConv

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.GroupWeilDeligneParameter

universe u

variable {E H V : Type u} {W : Type*} [Field E] [Algebra ℚ E] [IsAlgClosed E] [Group W]
  [TopologicalSpace W] [SeparatelyContinuousMul W] [CommRing H] [_root_.HopfAlgebra E H]
  [AddCommGroup V] [Module E V] [Comodule E H V] [FiniteDimensional E V]
  {deg : W →* Multiplicative ℤ} {q : ℕ} {D D' : GroupWeilDeligneParameter E W H deg q} {Φ : W}
  {h e : Derivation E H (Bialgebra.CounitAlgebra E H E)}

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

section Point

variable {q' : ℝ} {F : ℤ → Submodule E V} {a₀ b₀ : ℤ} {γ : WithConv (H →ₐ[E] E)}
  (hmix : IsMixedPoint q' γ)

/-! ### Elimination -/

section Elimination

variable (hH : Coalgebra.IsLinearlyReductive.{u, u, u} E H)
  (hV : Comodule.IsFaithful (k := E) (H := H) (V := V)) (hF : Monotone F) (ha₀ : F a₀ = ⊥)
  (hb₀ : F b₀ = ⊤) (hγ : IsGradedPure q' 0 F (Comodule.basePointsRepresentation V γ))
  (hD : (D.algebraicComp V).HasPureGradedPieces F) (hD' : D'.IsPure)
  (hΦ : deg Φ = Multiplicative.ofAdd (-1))
  (hconj : IsConj (Point.semisimplePart E H E (D'.φ Φ)) (Point.semisimplePart E H E (D.φ Φ)))

include hH hV hF ha₀ hb₀ hγ hD hD' hΦ hconj

/-- **The weight element at an unramified place has no weight excess.** Let `γ` be pure on the
graded pieces of a finite increasing filtration of a faithful representation, and let the graded
pieces be pure for a parameter `(φ, N)` too. If the semisimple part of `φ(Φ)` is conjugate to that
of `φ'(Φ)` for a pure parameter `(φ', N')`, and `h` is the neutral element of an `sl₂` triple
`(h, e, N')`, or `0` if `N' = 0`, then the weight element of `γ` has no weight excess over `h`. -/
theorem not_hasWeightExcess_weightElement (t : IsSl2TripleOrZero h e D'.N) :
    ¬ Derivation.HasWeightExcess h hmix.weightElement := by
  refine Derivation.not_hasWeightExcess_iff.2 fun M _ _ _ _ i₀ heq ↦ ?_
  have hu := hD'.count_weightMultiset_eq_finrank_eigenspace_of_isConj hΦ t hconj M
  simp only [← hmix.count_weightMultiset_eq_finrank_eigenspace, ← hu] at heq ⊢
  exact count_weightMultiset_le hH (hD'.one_lt hΦ) hV hF ha₀ hb₀ hγ hD hΦ M heq

/-- **Elimination of extraneous points.** In the situation of
`TauCeti.GroupWeilDeligneParameter.not_hasWeightExcess_weightElement`, suppose that the weight
element of `γ`, which is twice its real part, is conjugate to `h` or to an element of a set `Z` of
extraneous points, that is, of elements with a weight excess over `h`. Then it is conjugate
to `h`. -/
theorem exists_adjointRepresentation_weightElement_eq (t : IsSl2TripleOrZero h e D'.N)
    {Z : Set (Derivation E H (Bialgebra.CounitAlgebra E H E))}
    (hZ : ∀ z ∈ Z, Derivation.HasWeightExcess h z)
    (hcand : ∃ x, Derivation.adjointRepresentation E H E x hmix.weightElement ∈ insert h Z) :
    ∃ x, Derivation.adjointRepresentation E H E x hmix.weightElement = h := by
  refine hcand.imp fun x hx ↦ (Set.mem_insert_iff.1 hx).resolve_right fun hx ↦ ?_
  exact not_hasWeightExcess_weightElement hmix hH hV hF ha₀ hb₀ hγ hD hD' hΦ hconj t
    ((Derivation.hasWeightExcess_adjointRepresentation_right_iff x).1 (hZ _ hx))

/-- **Elimination of hyperbolic shifts.** In the situation of
`TauCeti.GroupWeilDeligneParameter.not_hasWeightExcess_weightElement`, let `M` be a representation
with injective differential, such as the standard representation of a symplectic group.
Suppose that the weight element of `γ` is conjugate to `h + y`, where `y` acts on `M` as a
hyperbolic shift of the triple `(h, e, N')`. Then `y = 0`. -/
theorem eq_zero_of_isHyperbolicShift (t : IsSl2TripleOrZero h e D'.N) {M : Type u}
    [AddCommGroup M] [Module E M] [Comodule E H M] [FiniteDimensional E M]
    (hM : Function.Injective (Comodule.differential (R := E) (H := H) (M := M)))
    {y : Derivation E H (Bialgebra.CounitAlgebra E H E)} {J : Finset ℕ} {x : WithConv (H →ₐ[E] E)}
    (hx : Derivation.adjointRepresentation E H E x hmix.weightElement = h + y)
    (s : IsHyperbolicShift E M (Comodule.differential (R := E) (H := H) (M := M) h)
      (Comodule.differential (R := E) (H := H) (M := M) e)
      (Comodule.differential (R := E) (H := H) (M := M) D'.N)
      (Comodule.differential (R := E) (H := H) (M := M) y) J) : y = 0 := by
  have : CharZero E := algebraRat.charZero E
  have tM := t.map (Comodule.differential (R := E) (H := H) (M := M))
  obtain rfl : J = ∅ := by
    by_contra hJ
    have hex := Derivation.hasWeightExcess_add_of_isHyperbolicShift tM s
      (Finset.ne_empty_iff_nonempty.1 hJ)
    rw [← hx, Derivation.hasWeightExcess_adjointRepresentation_right_iff] at hex
    exact not_hasWeightExcess_weightElement hmix hH hV hF ha₀ hb₀ hγ hD hD' hΦ hconj t hex
  exact (injective_iff_map_eq_zero _).1 hM y (LinearMap.ext fun m ↦ s.lie_eq_zero tM m)

/-- **The case of the zero orbit.** In the situation of
`TauCeti.GroupWeilDeligneParameter.not_hasWeightExcess_weightElement`, suppose that `N' = 0`. Then
the weight element of `γ` is zero: all eigenvalues of `γ` on all representations have weight `0`. -/
theorem weightElement_eq_zero_of_N_eq_zero (hN : D'.N = 0) : hmix.weightElement = 0 := by
  have t : IsSl2TripleOrZero 0 0 D'.N := hN.symm ▸ isSl2TripleOrZero_zero
  by_contra h₀
  exact not_hasWeightExcess_weightElement hmix hH hV hF ha₀ hb₀ hγ hD hD' hΦ hconj t
    (hmix.hasWeightExcess_zero_weightElement h₀)

end Elimination

/-! ### Consequences of a central real part -/

section Central

variable (hcentral : ∃ x, Derivation.adjointRepresentation E H E x hmix.weightElement = h)

include hcentral

section Monodromy

variable (hD' : D'.IsPure) (hΦ : deg Φ = Multiplicative.ofAdd (-1))
  (hconj : IsConj (Point.semisimplePart E H E (D'.φ Φ)) (Point.semisimplePart E H E (D.φ Φ)))
  (t : IsSl2TripleOrZero h e D'.N)

include hD' hΦ hconj t

/-- Let `h` be the neutral element of an `sl₂` triple through the monodromy of a pure parameter with
the same semisimplification as `(φ, N)`. If the weight element of `γ` is conjugate to `h`, then `γ`
and `φ(Φ)` have the same weights on every representation. -/
theorem count_weightMultiset_eq_of_weightElement (M : Type u) [AddCommGroup M] [Module E M]
    [Comodule E H M] [FiniteDimensional E M] (i : ℤ) :
    (weightMultiset q' (Comodule.basePointsRepresentation (R := E) (H := H) M γ)).count i =
      (weightMultiset q
        (Comodule.basePointsRepresentation (R := E) (H := H) M (D.φ Φ))).count i := by
  obtain ⟨x, hx⟩ := hcentral
  rw [hD'.count_weightMultiset_eq_finrank_eigenspace_of_isConj hΦ t hconj, ← hx,
    Comodule.finrank_eigenspace_differential_adjointRepresentation,
    hmix.count_weightMultiset_eq_finrank_eigenspace]

/-- The monodromy vanishes on the graded pieces of a filtration `Fil` of a representation `M` with
pure graded pieces, whose dimensions are the multiplicities of the weights of `γ`. -/
private theorem gradedPiece_N_eq_zero_of_finrank_eq {M : Type u} [AddCommGroup M] [Module E M]
    [Comodule E H M] [FiniteDimensional E M] {Fil : ℤ → Submodule E M} (hFil : Monotone Fil)
    {a b : ℤ} (ha : Fil a = ⊥) (hb : Fil b = ⊤) (hM : (D.algebraicComp M).HasPureGradedPieces Fil)
    (hrow : ∀ i, finrank E (GradedPiece Fil i) =
      (weightMultiset q' (Comodule.basePointsRepresentation (R := E) (H := H) M γ)).count i)
    (i : ℤ) : ((D.algebraicComp M).gradedPiece Fil hM.le_comap_r hM.le_comap_N i).N = 0 := by
  refine (WeilDeligneParameter.forall_gradedPiece_N_eq_zero_iff_forall_finrank_eq hFil ha hb
    hM.isPure_gradedPiece hΦ).2 (fun i ↦ ?_) i
  rw [hrow, algebraicComp_r]
  exact count_weightMultiset_eq_of_weightElement hmix hcentral hD' hΦ hconj t M i

/-- **The monodromy vanishes on the graded pieces of every representation.** Let `h` be the neutral
element of an `sl₂` triple through the monodromy of a pure parameter with the same
semisimplification as `(φ, N)`. If the weight element of `γ` is conjugate to `h`, then the monodromy
of `(φ, N)` is zero on the graded pieces of the filtration of a representation `M` by the weights of
`γ`. These graded pieces are pure for every `M` if they are for one faithful representation, by
`TauCeti.GroupWeilDeligneParameter.hasPureGradedPieces_biSup_weightPart`. -/
theorem gradedPiece_biSup_weightPart_N_eq_zero_of_weightElement {M : Type u} [AddCommGroup M]
    [Module E M] [Comodule E H M] [FiniteDimensional E M]
    (hM : (D.algebraicComp M).HasPureGradedPieces fun i ↦
      ⨆ n ≤ i, weightPart q' n (Comodule.basePointsRepresentation M γ)) (i : ℤ) :
    ((D.algebraicComp M).gradedPiece _ hM.le_comap_r hM.le_comap_N i).N = 0 := by
  let ρ := Comodule.basePointsRepresentation (R := E) (H := H) M γ
  have hγM : IsMixed q' ρ := hmix.isMixed_basePointsRepresentation M
  obtain ⟨a, ha⟩ := (eventually_biSup_weightPart_eq_bot (q := q') (φ := ρ)).exists
  obtain ⟨b, hb⟩ := hγM.eventually_biSup_weightPart_eq_top.exists
  have hmono : Monotone fun i ↦ ⨆ n ≤ i, weightPart q' n ρ := fun _ _ hij ↦
    biSup_mono fun _ hk ↦ hk.trans hij
  exact gradedPiece_N_eq_zero_of_finrank_eq hmix hcentral hD' hΦ hconj t hmono ha hb hM
    hγM.finrank_gradedPiece_biSup_weightPart i

variable (hF : Monotone F) (ha₀ : F a₀ = ⊥) (hb₀ : F b₀ = ⊤)
  (hγ : IsGradedPure q' 0 F (Comodule.basePointsRepresentation V γ))
  (hD : (D.algebraicComp V).HasPureGradedPieces F)

include hF ha₀ hb₀ hγ

/-- **The monodromy vanishes on the graded pieces.** Let `h` be the neutral element of an `sl₂`
triple through the monodromy of a pure parameter with the same semisimplification as `(φ, N)`. If
the weight element of `γ` is conjugate to `h`, then the monodromy of `(φ, N)` is zero on the graded
pieces of the weight filtration. -/
theorem gradedPiece_N_eq_zero_of_weightElement (i : ℤ) :
    ((D.algebraicComp V).gradedPiece F hD.le_comap_r hD.le_comap_N i).N = 0 :=
  gradedPiece_N_eq_zero_of_finrank_eq hmix hcentral hD' hΦ hconj t hF ha₀ hb₀ hD
    (fun i ↦ by rw [← hγ.count_weightMultiset_add hF ha₀ hb₀ i, zero_add]) i

include hD

/-- **Purity at the missing place.** Let `h` be the neutral element of an `sl₂` triple through the
monodromy of a pure parameter with the same semisimplification as `(φ, N)`. If the weight element of
`γ` is conjugate to `h`, then `φ(Φ)`, like `γ`, is pure on the graded pieces of the weight
filtration. -/
theorem isGradedPure_φ_of_weightElement :
    IsGradedPure q 0 F (Comodule.basePointsRepresentation (R := E) (H := H) V (D.φ Φ)) := by
  rw [← algebraicComp_r]
  exact hD.isGradedPure_of_forall_N_eq_zero
    (gradedPiece_N_eq_zero_of_weightElement hmix hcentral hD' hΦ hconj t hF ha₀ hb₀ hγ hD) hΦ

end Monodromy

/-- **Propagation to all places.** Let `γ` and `γ'` be pure on the graded pieces of one finite
increasing filtration of a faithful representation, relative to `q'` and `q''`. If the weight
element of `γ` is conjugate to `h`, then so is that of `γ'`. -/
theorem exists_adjointRepresentation_weightElement_eq_of_isGradedPure
    (hV : Comodule.IsFaithful (k := E) (H := H) (V := V)) (hF : Monotone F) (ha₀ : F a₀ = ⊥)
    (hb₀ : F b₀ = ⊤) (hγ : IsGradedPure q' 0 F (Comodule.basePointsRepresentation V γ)) {q'' : ℝ}
    {γ' : WithConv (H →ₐ[E] E)} (hmix' : IsMixedPoint q'' γ')
    (hγ' : IsGradedPure q'' 0 F (Comodule.basePointsRepresentation V γ')) :
    ∃ x, Derivation.adjointRepresentation E H E x hmix'.weightElement = h := by
  obtain ⟨x, rfl⟩ := hcentral
  obtain ⟨y, hy⟩ := hmix'.exists_adjointRepresentation_weightElement_eq_of_isGradedPure hmix hV hF
    ha₀ hb₀ hγ' hγ
  exact ⟨x * y, by rw [map_mul, mul_apply_eq_comp, hy]⟩

end Central

end Point

end TauCeti.GroupWeilDeligneParameter
