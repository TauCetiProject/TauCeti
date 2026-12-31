/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.PNat.Defs
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.RealPart.Point
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Basic
public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
public import TauCeti.GroupTheory.Subgroup.Elliptic
public import TauCeti.RepresentationTheory.Semisimplification
public import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.Tempered

import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.RealPart.Eigenvalue
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Faithful
import TauCeti.Algebra.AlgebraicGroup.EllipticSubgroup.Purity
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Adjoint
import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Eigenvalue
import TauCeti.RepresentationTheory.PunctualWeight.Iota
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple
import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.IntegralWeight

/-!
# Punctual `ι`-weights of a group-valued parameter

Let `J` be an affine group of finite type over an algebraically closed field `k`, with an embedding
`ι : k → ℂ`, and let `σ : G → J(k)` be a homomorphism. In the motivating example `k` is an algebraic
closure of `ℚ_ℓ`, `J` is the `L`-group of a reductive group over the function field of a curve over
a finite field with `q` elements, `G` is the Weil group of an open subset of the curve, and `σ` is a
global Langlands parameter. Let `Φ x ∈ G` be elements of degrees `d x`, such as geometric Frobenius
elements at the closed points of the open subset. The `ι`-weights of `σ (Φ x)` on a representation
`M` of `J` are taken relative to `q ^ d x`.

Suppose that each irreducible constituent of `M ∘ σ` is punctually `ι`-pure of some real weight. For
a lisse sheaf on a curve this is a theorem of L. Lafforgue, which is a hypothesis here. We combine
the results of `TauCeti.RepresentationTheory.PunctualWeight.Iota` on the representation `M ∘ σ` with
three facts about points and parameters with values in `J`.

**A tempered place.** Let `φ ∈ G` be the image of a lift of Frobenius at a place of degree `e`,
which may be ramified, and suppose that the local parameter `D` of `σ` at this place is tempered at
`ι`. By Deligne's theorem on local monodromy, which is also a hypothesis, the eigenvalues of `φ` on
a constituent of weight `β` have `ι`-weights in `β + ℤ`. Then `σ (Φ x)` has integral `ι`-weights on
`M` for every `x`. In terms of the real part `ν` of `σ (Φ x)`, this says that `2 ν` takes
integral values at the weights of `M`. We only assume that `D` takes values in the target `J₁` of an
isogeny from `J` to `J₁` and that `D` has the image of `σ φ` as its value at some `w`. For the
identity of `J` this is the statement about `σ` itself, and in general it applies to the lifts of a
parameter through an isogeny.

**An unramified tempered place.** If `σ (Φ x₀)` has `ι`-weight zero on a faithful representation for
one `x₀`, then the real part of `σ (Φ x)` vanishes for every `x`.

**Elliptic parameters.** Let `N` be a subgroup of finite index in `J(k)`, such as the group of
points of the dual group, with only finitely many elements that are central in `J(k)`. If the image
of `σ` is elliptic in `N` and acts semisimply on a faithful representation of `J`, then `σ (Φ x)` is
`ι`-pure of weight zero on every representation of `J`, for every `x`. Compared with
`Subgroup.IsEllipticIn.isIotaPure_zero`, neither stability of a weight filtration nor semisimplicity
of the action on a Lie algebra is assumed. The first follows from purity of the constituents and the
second from semisimplicity on the faithful representation. Semisimplicity itself cannot be omitted:
the upper triangular subgroup of `SL₂` is elliptic, because its centralizer consists of `± 1`, but
`diag(q, q⁻¹)` has the weights `± 2` on the standard representation.

## Main results

* `TauCeti.GroupWeilDeligneParameter.IsTempered.exists_isIotaPure_intCast_of_constituents`,
  `TauCeti.GroupWeilDeligneParameter.IsTempered.exists_two_mul_realPart_eq_intCast_of_constituents`:
  integral `ι`-weights and half-integral real parts from a tempered place.
* `TauCeti.DiagonalizableGroup.HasRealPart.eq_zero_of_constituents`: weight zero at one place makes
  the real part vanish at every place.
* `Subgroup.IsEllipticIn.isIotaPure_zero_of_constituents`,
  `Subgroup.IsEllipticIn.eq_zero_of_hasRealPart_of_constituents`: weight zero for elliptic
  parameters.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §5, proof of Theorem 5.4.
* W. Sawin, N. Templier, *On the Ramanujan conjecture for automorphic forms over function fields I.
  Geometry*, J. Amer. Math. Soc. 34 (2021), arXiv:1805.12231v4, §11, Lemmas 11.4 and 11.5.
* L. Lafforgue, *Chtoucas de Drinfeld et correspondance de Langlands*, Invent. Math. 147 (2002),
  Théorème VII.6 and Corollaire VII.8.
* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §§1.2 and 1.8.
-/

public section

open CategoryTheory Module TauCeti TauCeti.HopfAlgebra WithConv

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {G X : Type*} {ι : k →+* ℂ} {Φ : X → G} {d : X → ℕ+}

/-! ### Integral weights from a tempered place -/

namespace TauCeti.GroupWeilDeligneParameter.IsTempered

variable [Monoid G] {H₁ H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H₁]
  {σ : G →* WithConv (H →ₐ[k] k)} {q : ℕ} {φ : G} {e : ℕ+} {M : Type u} [AddCommGroup M]
  [Module k M] [Comodule k H M] [FiniteDimensional k M] {W : Type*} [Group W] [TopologicalSpace W]
  {deg : W →* Multiplicative ℤ} {D : GroupWeilDeligneParameter k W H₁ deg (q ^ (e : ℕ))}
  {f : H₁ ⟶ H} {w : W}

/-- **A tempered place makes all `ι`-weights integral.** Let `σ` be a homomorphism from `G` to the
points of an affine group `J`, and let `φ` be an element of `G` of degree `e`. Suppose that the
image of `σ φ` under an isogeny from `J` is a value `D.φ w` of a parameter `D` tempered at `ι`.
Let `M` be a finite-dimensional representation of `J` such that each irreducible constituent of
`M ∘ σ` is punctually `ι`-pure of some real weight `β` and has at `φ` eigenvalues of `ι`-weights in
`β + ℤ`. Then on `M` the eigenvalues of every `σ (Φ x)` have integral `ι`-weights. -/
theorem exists_isIotaPure_intCast_of_constituents (hD : D.IsTempered ι)
    (hf : CommHopfAlgCat.IsIsogeny f) (hφ : BialgHom.mapDomain f.hom (σ φ) = D.φ w)
    (h : ∀ τ : Subrepresentation (Representation.semisimplification
        ((Comodule.basePointsRepresentation (R := k) (H := H) M).comp σ)),
      τ.toRepresentation.IsIrreducible → ∃ β,
        (∀ x α, End.HasEigenvalue (τ.toRepresentation (Φ x)) α →
          IsIotaPure ι ((q : ℝ) ^ (d x : ℕ)) β α) ∧
        ∀ α, End.HasEigenvalue (τ.toRepresentation φ) α →
          ∃ n : ℤ, IsIotaPure ι ((q : ℝ) ^ (e : ℕ)) (β + n) α) {x : X} {α : k}
    (hα : End.HasEigenvalue
      (Comodule.basePointsRepresentation (R := k) (H := H) M (σ (Φ x))) α) :
    ∃ n : ℤ, IsIotaPure ι ((q : ℝ) ^ (d x : ℕ)) n α := by
  refine Representation.exists_isIotaPure_intCast_of_apply h (fun α hα ↦ ?_) hα
  -- The powers of `σ φ` lift the powers of `D.φ w`.
  simpa using hD.exists_isIotaPure_intCast_of_isIsogeny hf (deg' := deg.comp (zpowersHom W w))
    (n := 1) (j := zpowersHom W w) (by simp) (φ' := zpowersHom _ (σ φ)) (w := .ofAdd 1)
    (fun m ↦ by rw [zpowersHom_apply, zpowersHom_apply, map_zpow, map_zpow, hφ])
    (M := M) (α := α) (by simpa using hα)

/-- **A tempered place makes all real parts half-integral.** In the situation of
`TauCeti.GroupWeilDeligneParameter.IsTempered.exists_isIotaPure_intCast_of_constituents`, let a
conjugate of the semisimple part of `σ (Φ x)` have real part `ν` along a diagonalizable group `S`
with a homomorphism to `J`. Then `2 ν(t)` is an integer for every weight `t` of `S` on `M`. -/
theorem exists_two_mul_realPart_eq_intCast_of_constituents (hD : D.IsTempered ι)
    (hf : CommHopfAlgCat.IsIsogeny f) (hφ : BialgHom.mapDomain f.hom (σ φ) = D.φ w)
    (h : ∀ τ : Subrepresentation (Representation.semisimplification
        ((Comodule.basePointsRepresentation (R := k) (H := H) M).comp σ)),
      τ.toRepresentation.IsIrreducible → ∃ β,
        (∀ x α, End.HasEigenvalue (τ.toRepresentation (Φ x)) α →
          IsIotaPure ι ((q : ℝ) ^ (d x : ℕ)) β α) ∧
        ∀ α, End.HasEigenvalue (τ.toRepresentation φ) α →
          ∃ n : ℤ, IsIotaPure ι ((q : ℝ) ^ (e : ℕ)) (β + n) α)
    {T : Type*} [CommGroup T] {π : H →ₐc[k] MonoidAlgebra k T} {x : X}
    {y : WithConv (H →ₐ[k] k)} {ν : Additive T →+ ℝ}
    (hν : DiagonalizableGroup.HasRealPart ι ((q : ℝ) ^ (d x : ℕ)) π
      (y * Point.semisimplePart k H k (σ (Φ x)) * y⁻¹) ν) {t : T}
    (ht : DiagonalizableGroup.weightSpace M π.toCoalgHom t ≠ ⊥) :
    ∃ n : ℤ, 2 * ν (.ofMul t) = n :=
  hν.forall_exists_isIotaPure_intCast_iff.1 (fun _ hμ ↦
    hD.exists_isIotaPure_intCast_of_constituents hf hφ h
      ((hasEigenvalue_basePointsRepresentation_conj_semisimplePart_iff _ _ _ y).1 hμ)) t ht

end TauCeti.GroupWeilDeligneParameter.IsTempered

/-! ### Weight zero -/

variable {H : Type u} [CommRing H] [_root_.HopfAlgebra k H] {q : ℝ} {V : Type u} [AddCommGroup V]
  [Module k V] [Comodule k H V]

/-- **Weight zero at one place makes the real parts vanish at all places.** Let `σ` be a
homomorphism from `G` to the points of an affine group `J`, and let `V` be a faithful representation
of `J` such that each irreducible constituent of `V ∘ σ` is punctually `ι`-pure of some real weight.
Suppose that `σ (Φ x₀)` is `ι`-pure of weight zero on `V` for one `x₀`. If a conjugate of the
semisimple part of some `σ (Φ x)` has real part `ν` along a closed diagonalizable subgroup of `J`,
then `ν = 0`. -/
theorem TauCeti.DiagonalizableGroup.HasRealPart.eq_zero_of_constituents [Monoid G]
    {σ : G →* WithConv (H →ₐ[k] k)} [FiniteDimensional k V] {T : Type*} [CommGroup T]
    {π : H →ₐc[k] MonoidAlgebra k T} {x : X} {y : WithConv (H →ₐ[k] k)} {ν : Additive T →+ ℝ}
    (hν : HasRealPart ι (q ^ (d x : ℕ)) π (y * Point.semisimplePart k H k (σ (Φ x)) * y⁻¹) ν)
    (hπ : Function.Surjective π) (hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
    (h : ∀ τ : Subrepresentation (Representation.semisimplification
        ((Comodule.basePointsRepresentation (R := k) (H := H) V).comp σ)),
      τ.toRepresentation.IsIrreducible → ∃ β, ∀ x α,
        End.HasEigenvalue (τ.toRepresentation (Φ x)) α → IsIotaPure ι (q ^ (d x : ℕ)) β α)
    {x₀ : X} (h₀ : ∀ α, End.HasEigenvalue (Comodule.basePointsRepresentation (R := k) (H := H) V
      (σ (Φ x₀))) α → IsIotaPure ι (q ^ (d x₀ : ℕ)) 0 α) : ν = 0 := by
  refine (hν.forall_isIotaPure_zero_iff_eq_zero
    (hV.closure_setOf_weightSpace_ne_bot_eq_top hπ)).1 fun μ hμ ↦ ?_
  rw [hasEigenvalue_basePointsRepresentation_conj_semisimplePart_iff] at hμ
  exact ⟨Comodule.ne_zero_of_hasEigenvalue_basePointsRepresentation hμ,
    Representation.iotaWeight_of_forall_hasEigenvalue (P := (· = 0)) h
      (fun α hα ↦ (h₀ α hα).iotaWeight_eq) hμ⟩

namespace Subgroup.IsEllipticIn

variable [Group G] {σ : G →* WithConv (H →ₐ[k] k)} {N : Subgroup (WithConv (H →ₐ[k] k))}

omit [IsAlgClosed k] in
/-- If `σ` acts semisimply on a faithful representation, then its image acts semisimply on the Lie
algebra of the group. -/
private theorem isSemisimpleRepresentation_adjointRepresentation_range [CharZero k]
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
    (hσ : Representation.IsSemisimpleRepresentation
      ((Comodule.basePointsRepresentation (R := k) (H := H) V).comp σ)) :
    Representation.IsSemisimpleRepresentation
      ((HopfIdeal.isNormal_bot.adjointRepresentation k).comp σ.range.subtype) := by
  refine HopfIdeal.isNormal_bot.isSemisimpleRepresentation_adjointRepresentation_comp_of_isFaithful
    hV ?_
  rw [← σ.rangeRestrict.isSemisimpleRepresentation_comp_surjective_iff σ.rangeRestrict_surjective,
    MonoidHom.comp_assoc, MonoidHom.subtype_comp_rangeRestrict]
  exact hσ

omit [IsAlgClosed k] in
/-- Let `Γ` be elliptic in a subgroup `N` of finite index with only finitely many central elements.
Then the same holds for the whole group in place of `N`. -/
private theorem isEllipticIn_and_finite_quotientPointsSubgroup_bot
    {Γ : Subgroup (WithConv (H →ₐ[k] k))} [N.FiniteIndex] (hell : IsEllipticIn Γ N)
    (hZ : Finite ↥(center (WithConv (H →ₐ[k] k)) ⊓ N)) :
    IsEllipticIn Γ (CommHopfAlgCat.quotientPointsSubgroup (.of k H) ⊥ (CommAlgCat.of k k)) ∧
      Finite ↥(center (WithConv (H →ₐ[k] k)) ⊓
        CommHopfAlgCat.quotientPointsSubgroup (.of k H) ⊥ (CommAlgCat.of k k)) := by
  rw [CommHopfAlgCat.quotientPointsSubgroup_bot, ← finite_centralizer_iff,
    finite_centralizer_iff (N := N)]
  exact ⟨hell, hZ⟩

/-- If `V ∘ σ` is semisimple with punctually `ι`-pure irreducible subrepresentations, then the image
of `σ` preserves the filtration of `σ (Φ x)` by `ι`-weights. -/
private theorem mapsTo_weightFiltration_range [FiniteDimensional k V]
    (hσ : Representation.IsSemisimpleRepresentation
      ((Comodule.basePointsRepresentation (R := k) (H := H) V).comp σ))
    (h : ∀ τ : Subrepresentation ((Comodule.basePointsRepresentation (R := k) (H := H) V).comp σ),
      τ.toRepresentation.IsIrreducible → ∃ β, ∀ x α,
        End.HasEigenvalue (τ.toRepresentation (Φ x)) α → IsIotaPure ι (q ^ (d x : ℕ)) β α) (x : X) :
    ∀ g ∈ σ.range, ∀ r, Set.MapsTo (Comodule.basePointsRepresentation (R := k) (H := H) V g)
      ((Comodule.basePointsRepresentation (R := k) (H := H) V (σ (Φ x))).weightFiltration
        (iotaWeight ι (q ^ (d x : ℕ))) r)
      ((Comodule.basePointsRepresentation (R := k) (H := H) V (σ (Φ x))).weightFiltration
        (iotaWeight ι (q ^ (d x : ℕ))) r) := by
  rintro _ ⟨g, rfl⟩ r
  simpa only [MonoidHom.comp_apply] using
    Representation.mapsTo_weightFiltration_iotaWeight h g x r

/-- **Elliptic parameters are `ι`-pure of weight zero.** Let `J` be an affine group and `N` a
subgroup of finite index in `J(k)` with only finitely many elements that are central in `J(k)`. Let
`σ` be a homomorphism from a group `G` to `J(k)` whose image is elliptic in `N`, and let `V` be a
faithful representation of `J` such that `V ∘ σ` is semisimple and each of its irreducible
subrepresentations is punctually `ι`-pure of some real weight. Then every `σ (Φ x)` is `ι`-pure of
weight zero on every representation of `J`. -/
theorem isIotaPure_zero_of_constituents [N.FiniteIndex]
    (hell : IsEllipticIn σ.range N) (hZ : Finite ↥(center (WithConv (H →ₐ[k] k)) ⊓ N))
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
    (hσ : Representation.IsSemisimpleRepresentation
      ((Comodule.basePointsRepresentation (R := k) (H := H) V).comp σ))
    (h : ∀ τ : Subrepresentation ((Comodule.basePointsRepresentation (R := k) (H := H) V).comp σ),
      τ.toRepresentation.IsIrreducible → ∃ β, ∀ x α,
        End.HasEigenvalue (τ.toRepresentation (Φ x)) α → IsIotaPure ι (q ^ (d x : ℕ)) β α)
    {M : Type u} [AddCommGroup M] [Module k M] [Comodule k H M] {x : X} {μ : k}
    (hμ : End.HasEigenvalue
      (Comodule.basePointsRepresentation (R := k) (H := H) M (σ (Φ x))) μ) :
    IsIotaPure ι (q ^ (d x : ℕ)) 0 μ :=
  have : CharZero k := ι.charZero
  have : FiniteDimensional k V := hV.finite
  have := hV.finiteType
  have : (CommHopfAlgCat.quotientPointsSubgroup (.of k H) ⊥ (CommAlgCat.of k k)).FiniteIndex := by
    rw [CommHopfAlgCat.quotientPointsSubgroup_bot]
    infer_instance
  have ⟨hell', hZ'⟩ := isEllipticIn_and_finite_quotientPointsSubgroup_bot hell hZ
  hell'.isIotaPure_zero (H := .of k H) HopfIdeal.isNormal_bot hZ'
    (isSemisimpleRepresentation_adjointRepresentation_range hV hσ) hV
    (mapsTo_weightFiltration_range hσ h x) hμ

/-- **Elliptic parameters have vanishing real parts.** In the situation of
`Subgroup.IsEllipticIn.isIotaPure_zero_of_constituents`, if a conjugate of the semisimple part of
`σ (Φ x)` has real part `ν` along a closed diagonalizable subgroup of `J`, then `ν = 0`. -/
theorem eq_zero_of_hasRealPart_of_constituents [N.FiniteIndex]
    (hell : IsEllipticIn σ.range N) (hZ : Finite ↥(center (WithConv (H →ₐ[k] k)) ⊓ N))
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
    (hσ : Representation.IsSemisimpleRepresentation
      ((Comodule.basePointsRepresentation (R := k) (H := H) V).comp σ))
    (h : ∀ τ : Subrepresentation ((Comodule.basePointsRepresentation (R := k) (H := H) V).comp σ),
      τ.toRepresentation.IsIrreducible → ∃ β, ∀ x α,
        End.HasEigenvalue (τ.toRepresentation (Φ x)) α → IsIotaPure ι (q ^ (d x : ℕ)) β α)
    {T : Type*} [CommGroup T] {π : H →ₐc[k] MonoidAlgebra k T} (hπ : Function.Surjective π) {x : X}
    {y : WithConv (H →ₐ[k] k)} {ν : Additive T →+ ℝ}
    (hν : DiagonalizableGroup.HasRealPart ι (q ^ (d x : ℕ)) π
      (y * Point.semisimplePart k H k (σ (Φ x)) * y⁻¹) ν) : ν = 0 :=
  have : CharZero k := ι.charZero
  have : FiniteDimensional k V := hV.finite
  have := hV.finiteType
  have : (CommHopfAlgCat.quotientPointsSubgroup (.of k H) ⊥ (CommAlgCat.of k k)).FiniteIndex := by
    rw [CommHopfAlgCat.quotientPointsSubgroup_bot]
    infer_instance
  have ⟨hell', hZ'⟩ := isEllipticIn_and_finite_quotientPointsSubgroup_bot hell hZ
  hell'.eq_zero_of_hasRealPart (H := .of k H) HopfIdeal.isNormal_bot hZ'
    (isSemisimpleRepresentation_adjointRepresentation_range hV hσ) hV
    (mapsTo_weightFiltration_range hσ h x) hπ hν

end Subgroup.IsEllipticIn
