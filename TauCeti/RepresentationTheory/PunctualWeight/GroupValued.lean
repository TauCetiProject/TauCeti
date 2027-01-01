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
public import TauCeti.RepresentationTheory.Semisimplification
public import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.Tempered

import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.RealPart.Eigenvalue
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Faithful
import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Eigenvalue
import TauCeti.RepresentationTheory.PunctualWeight.Iota
import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.Semisimplification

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
facts about points and parameters with values in `J`.

**A tempered place.** Let `φ ∈ G` be the image of a lift of Frobenius at a place of degree `e`,
which may be ramified, and suppose that the local parameter `D` of `σ` at this place is tempered at
`ι`. By Deligne's theorem on local monodromy, which is also a hypothesis, the eigenvalues of `φ` on
a constituent of weight `β` have `ι`-weights in `β + ℤ`. Then `σ (Φ x)` has integral `ι`-weights on
`M` for every `x`. In terms of the real part `ν` of `σ (Φ x)`, this says that `2 ν` takes
integral values at the weights of `M`. We only assume that `D` takes values in the target `J₁` of an
isogeny from `J` to `J₁` and that the image of `σ φ` in `J₁` has, up to conjugation, the semisimple
part of the value of `D` at some `w`. So `D` may be the semisimplification of the local parameter of
`σ`. For the identity of `J` this is the statement about `σ` itself, and in general it applies to
the lifts of a parameter through an isogeny. If such a lift is defined only over a finite extension
of the local field, of residue degree `n`, then `D` may be the parameter over the smaller field.

**An unramified tempered place.** If `σ (Φ x₀)` has `ι`-weight zero on a faithful representation for
one `x₀`, then the real part of `σ (Φ x)` vanishes for every `x`.

## Main results

* `TauCeti.GroupWeilDeligneParameter.IsTempered.exists_isIotaPure_intCast_of_constituents`,
  `TauCeti.GroupWeilDeligneParameter.IsTempered.exists_two_mul_realPart_eq_intCast_of_constituents`:
  integral `ι`-weights and half-integral real parts from a tempered place.
* `TauCeti.DiagonalizableGroup.HasRealPart.eq_zero_of_constituents`: weight zero at one place makes
  the real part vanish at every place.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §5, proof of Theorem 5.4.
* W. Sawin, N. Templier, *On the Ramanujan conjecture for automorphic forms over function fields I.
  Geometry*, J. Amer. Math. Soc. 34 (2021), arXiv:1805.12231v4, §11, Lemma 11.4.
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
  {σ : G →* WithConv (H →ₐ[k] k)} {q q₀ n : ℕ} {φ : G} {e : ℕ+} {W : Type*} [Group W]
  [TopologicalSpace W] {deg : W →* Multiplicative ℤ}
  {D : GroupWeilDeligneParameter k W H₁ deg q₀} {f : H₁ ⟶ H} {w : W}

/-- **A tempered place makes all `ι`-weights integral.** Let `σ` be a homomorphism from `G` to the
points of an affine group `J`, and let `φ` be an element of `G` of degree `e`. Suppose that the
image of `σ φ` under an isogeny from `J` has, up to conjugation, the semisimple part of a value
`D.φ w` of a parameter `D` tempered at `ι`. Here `D` is relative to `q₀` with `q₀ ^ n = q ^ e`, and
`n` divides the degree of `w`. One can take `n = 1`, and in general `n` is the residue degree of an
extension of local fields over which `σ` is defined. Let `M` be a finite-dimensional representation
of `J` such that each irreducible constituent of `M ∘ σ` is punctually `ι`-pure of some real weight
`β` and has at `φ` eigenvalues of `ι`-weights in `β + ℤ`. Then on `M` the eigenvalues of every
`σ (Φ x)` have integral `ι`-weights. -/
theorem exists_isIotaPure_intCast_of_constituents {M : Type*} [AddCommGroup M] [Module k M]
    [Comodule k H M] [FiniteDimensional k M] (hD : D.IsTempered ι)
    (hf : CommHopfAlgCat.IsIsogeny f) (hq : q₀ ^ n = q ^ (e : ℕ)) (hw : (n : ℤ) ∣ (deg w).toAdd)
    (hφ : IsConj (Point.semisimplePart k H₁ k (BialgHom.mapDomain f.hom (σ φ)))
      (Point.semisimplePart k H₁ k (D.φ w)))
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
  have h := hD.exists_isIotaPure_intCast_of_isConj hf hw hφ hα
  rwa [← Nat.cast_pow, hq, Nat.cast_pow] at h

/-- **A tempered place makes all real parts half-integral.** In the situation of
`TauCeti.GroupWeilDeligneParameter.IsTempered.exists_isIotaPure_intCast_of_constituents`, let a
conjugate of the semisimple part of `σ (Φ x)` have real part `ν` along a diagonalizable group `S`
with a homomorphism to `J`. Then `2 ν(t)` is an integer for every weight `t` of `S` on `M`. -/
theorem exists_two_mul_realPart_eq_intCast_of_constituents {M : Type u} [AddCommGroup M]
    [Module k M] [Comodule k H M] [FiniteDimensional k M] (hD : D.IsTempered ι)
    (hf : CommHopfAlgCat.IsIsogeny f) (hq : q₀ ^ n = q ^ (e : ℕ)) (hw : (n : ℤ) ∣ (deg w).toAdd)
    (hφ : IsConj (Point.semisimplePart k H₁ k (BialgHom.mapDomain f.hom (σ φ)))
      (Point.semisimplePart k H₁ k (D.φ w)))
    (h : ∀ τ : Subrepresentation (Representation.semisimplification
        ((Comodule.basePointsRepresentation (R := k) (H := H) M).comp σ)),
      τ.toRepresentation.IsIrreducible → ∃ β,
        (∀ x α, End.HasEigenvalue (τ.toRepresentation (Φ x)) α →
          IsIotaPure ι ((q : ℝ) ^ (d x : ℕ)) β α) ∧
        ∀ α, End.HasEigenvalue (τ.toRepresentation φ) α →
          ∃ n : ℤ, IsIotaPure ι ((q : ℝ) ^ (e : ℕ)) (β + n) α)
    {T : Type*} [Group T] {π : H →ₐc[k] MonoidAlgebra k T} {x : X}
    {y : WithConv (H →ₐ[k] k)} {ν : Additive T →+ ℝ}
    (hν : DiagonalizableGroup.HasRealPart ι ((q : ℝ) ^ (d x : ℕ)) π
      (y * Point.semisimplePart k H k (σ (Φ x)) * y⁻¹) ν) {t : T}
    (ht : DiagonalizableGroup.weightSpace M π.toCoalgHom t ≠ ⊥) :
    ∃ n : ℤ, 2 * ν (.ofMul t) = n := by
  refine (hν.forall_hasEigenvalue_iff fun c ↦ ∃ n : ℤ, 2 * c = n).1 (fun μ hμ ↦ ?_) t ht
  rw [hasEigenvalue_basePointsRepresentation_conj_semisimplePart_iff] at hμ
  simpa only [iotaWeight_def] using
    (hD.exists_isIotaPure_intCast_of_constituents hf hq hw hφ h hμ).imp fun _ hn ↦ hn.iotaWeight_eq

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
