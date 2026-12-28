/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Adjoint
public import TauCeti.Algebra.AlgebraicGroup.Semisimple.Basic
public import TauCeti.GroupTheory.Subgroup.Elliptic
public import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.Pure
public import TauCeti.RepresentationTheory.WeilDeligne.Subquotient
import TauCeti.Algebra.AlgebraicGroup.EllipticSubgroup.Purity
import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.FiniteIndex
import TauCeti.Algebra.AlgebraicGroup.Representation.MixedPoint
import TauCeti.Algebra.AlgebraicGroup.Semisimple.LinearlyReductive
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero

/-!
# Purity of the Weil–Deligne parameters of an elliptic global parameter

Let `J` be an affine group over a field `E` of characteristic zero, let `V` be a faithful
finite-dimensional representation of `J`, and let `F` be a finite increasing filtration of `V`. In
the motivating example `J` is the `L`-group of a semisimple group `G` over the function field of a
curve over a finite field, `V` is obtained by composition from a parameter `σ` with values in `J`,
and `F` is the weight filtration of Weil II of the corresponding lisse sheaf on an open subset `U`
of the curve.

Consider two kinds of places.

* At a closed point of `U` the image `γ` of a Frobenius element is pure of weight `w + a` on
  `F a ⧸ F (a - 1)`.
* At every place `σ` has a Weil–Deligne parameter `D` with values in `J`. Let `q` be the number of
  elements of the residue field. By Deligne's local monodromy theorem, the composite of `D` with
  `F a ⧸ F (a - 1)` is pure of weight `w + a`, in the sense that the weights along the monodromy
  filtration are `w + a + i`.

These facts are hypotheses here, and so is that `F` is stable under `D`. **If `J` is linearly
reductive, `q ≥ 2` and `γ` is itself pure of weight `0` on `V`, then `D` is pure**
(`TauCeti.GroupWeilDeligneParameter.isPure_of_isPure_gradedPiece`): the filtration `F` has only one
step, so that `V` is one of its own graded pieces.

**For `E` algebraically closed and `q ≥ 2`, the conditions on `J` and `γ` hold if the image of `σ`
is elliptic** in the dual group, acts semisimply on its Lie algebra and preserves `F`, where the
dual group is semisimple and of finite index in `J`
(`TauCeti.GroupWeilDeligneParameter.isPure_of_isEllipticIn`). In fact `J` is then linearly
reductive, because its semisimple subgroup of finite index is, and `γ` is pure of weight `0` by
`Subgroup.IsEllipticIn.isPure_zero`. So for such a `σ`, graded purity of a Frobenius element at one
closed point of `U`, together with purity of the graded pieces of `D` at a given place, gives purity
of `D` at that place, which may be ramified.

## References

* W. T. Gan, M. Harris, W. Sawin, R. Beuzart-Plessis, *Local parameters of supercuspidal
  representations*, Forum Math. Pi (2024), §3.2, Lemma 3.6, Remark 3.7 and Corollary 3.8.
* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §§1.8 and 3.4.
-/

public section

open WithConv

namespace TauCeti.GroupWeilDeligneParameter

universe u

variable {E V : Type u} [Field E] [Algebra ℚ E] {W : Type*} [Group W] [TopologicalSpace W]
  [SeparatelyContinuousMul W] {deg : W →* Multiplicative ℤ} {q : ℕ} [AddCommGroup V] [Module E V]
  [FiniteDimensional E V] {q' : ℝ} {w a₀ b₀ : ℤ} {F : ℤ → Submodule E V}

/-- **Purity from pure graded pieces.** Let `q ≥ 2`, let `J` be linearly reductive, let `V` be a
faithful finite-dimensional representation of `J`, and let `F` be a finite increasing filtration of
`V` by subspaces stable under the parameter `D`, whose graded pieces of degree `a` are pure of
weight `w + a`. If some point `γ` of `J` is pure of weight `w + a` on `F a ⧸ F (a - 1)` for all `a`,
for example a Frobenius element at another place, and is also pure of weight `0` on `V`, then `D` is
pure. -/
theorem isPure_of_isPure_gradedPiece {H : Type u} [CommRing H] [HopfAlgebra E H] [Comodule E H V]
    {D : GroupWeilDeligneParameter E W H deg q}
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} E H) (hq : 1 < q)
    (hV : Comodule.IsFaithful (k := E) (H := H) (V := V)) (hF : Monotone F) (ha₀ : F a₀ = ⊥)
    (hb₀ : F b₀ = ⊤) {γ : WithConv (H →ₐ[E] E)}
    (hγ : IsGradedPure q' w F (Comodule.basePointsRepresentation (R := E) (H := H) V γ))
    (hγ₀ : TauCeti.IsPure q' 0 (Comodule.basePointsRepresentation (R := E) (H := H) V γ))
    (hr : ∀ g a, F a ≤ (F a).comap ((D.algebraicComp V).r g))
    (hN : ∀ a, F a ≤ (F a).comap (D.algebraicComp V).N)
    (hD : ∀ a, ((D.algebraicComp V).gradedPiece F hr hN a).IsPure (w + a)) : D.IsPure := by
  -- The filtration jumps from `0` to `V` at the step `-w`.
  obtain ⟨hbot, htop⟩ :=
    hγ.eq_bot_and_eq_top_of_isPure hF ha₀ hb₀ (c := -w) (by rwa [add_neg_cancel])
  rw [isPure_iff_of_isFaithful hH hq hV, ← add_neg_cancel w]
  exact ((D.algebraicComp V).gradedPieceIsoOfEqBotOfEqTop hr hN (hbot _ (by omega))
    (htop _ le_rfl)).isPure_iff.mpr (hD (-w))

/-- **Purity from an elliptic subgroup.** Let `E` be algebraically closed of characteristic zero and
let `q ≥ 2`. Let `N` be a semisimple normal closed subgroup of finite index in the affine group `J`
of finite type over `E`, and let the subgroup `Γ` of `J(E)` be elliptic in `N`, with semisimple
action on `Lie N`. Let `F` be a finite increasing filtration of a faithful finite-dimensional
representation `V` of `J` that `Γ` preserves, and let some point `γ` of `J` be pure of weight
`w + a` on `F a ⧸ F (a - 1)` for all `a`. Let `D` be a Weil–Deligne parameter with values in `J`
that preserves `F`, such that the graded piece of degree `a` of its composite with `V` is pure of
weight `w + a`. Then `D` is pure. Linear reductivity of `J` is not a hypothesis, because it follows
from that of `N`.

If `Γ` is the image of a parameter `σ`, and `D` is attached to `σ` at some place, then `D` preserves
`F` because `Γ` does. The Weil action of `D` is not the restriction of `σ` if the monodromy operator
`d` of `D` is not zero, but it is this restriction corrected by exponentials of multiples of `d`,
and a nonzero multiple of `d` is the logarithm of some `σ(g)`. -/
theorem isPure_of_isEllipticIn [IsAlgClosed E] {H : FiniteTypeCommHopfAlgCat.{u, u} E}
    [Comodule E H V] {I : HopfIdeal E H} {Γ : Subgroup (WithConv (H →ₐ[E] E))}
    [(CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of E E)).FiniteIndex]
    {D : GroupWeilDeligneParameter E W H deg q} (hq : 1 < q) (hI : I.IsNormal)
    (hN : semisimpleCommHopfAlgProperty E (FiniteTypeCommHopfAlgCat.quotient H I))
    (hΓ : Representation.IsSemisimpleRepresentation ((hI.adjointRepresentation E).comp Γ.subtype))
    (h : Subgroup.IsEllipticIn Γ
      (CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of E E)))
    (hV : Comodule.IsFaithful (k := E) (H := H) (V := V)) (hF : Monotone F) (ha₀ : F a₀ = ⊥)
    (hb₀ : F b₀ = ⊤) {γ : WithConv (H →ₐ[E] E)}
    (hγ : IsGradedPure q' w F (Comodule.basePointsRepresentation (R := E) (H := H) V γ))
    (hΓF : ∀ g ∈ Γ, ∀ a,
      Set.MapsTo (Comodule.basePointsRepresentation (R := E) (H := H) V g) (F a) (F a))
    (hr : ∀ g a, F a ≤ (F a).comap ((D.algebraicComp V).r g))
    (hNF : ∀ a, F a ≤ (F a).comap (D.algebraicComp V).N)
    (hD : ∀ a, ((D.algebraicComp V).gradedPiece F hr hNF a).IsPure (w + a)) : D.IsPure := by
  have : CharZero E := algebraRat.charZero E
  have : IsReduced H.obj := HopfAlgebra.isReduced_of_charZero E H.obj
  have hγ₀ : TauCeti.IsPure q' 0 (Comodule.basePointsRepresentation (R := E) (H := H) V γ) := by
    rcases subsingleton_or_nontrivial V with _ | _
    · exact isPure_of_subsingleton
    · exact h.isPure_zero (hγ.isMixedPoint_of_isFaithful_of_nontrivial hV hF ha₀ hb₀).one_lt
        hI hN hΓ hV hF ha₀ hb₀ hγ hΓF V
  refine isPure_of_isPure_gradedPiece ?_ hq hV hF ha₀ hb₀ hγ hγ₀ hr hNF hD
  -- The group `J` is linearly reductive, because its subgroup `N` of finite index is.
  exact (linearlyReductiveCommHopfAlgProperty_iff E H.obj).mp <|
    .of_quotient_finiteIndex (H := H.obj) I
      (Nat.cast_ne_zero.mpr Subgroup.FiniteIndex.index_ne_zero) hN.linearlyReductive

end TauCeti.GroupWeilDeligneParameter
