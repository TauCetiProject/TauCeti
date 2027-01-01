/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.WittSection

/-!
# `δ`-structures on polynomial rings

Let `A` be a `δ`-ring and `σ` a type. A `δ`-structure on the polynomial ring `A[X_i | i ∈ σ]` for
which `A → A[X_i]` is a `δ`-map is the same as a family `q : σ → A[X_i]`, the values
`q i = δ (X i)`, and every family occurs. There is no hypothesis on the `p`-torsion of `A`: the
`δ`-structure attached to `q` is the ring section `A[X_i] → W₂(A[X_i])` extending the Witt section
`a ↦ (a, δ a)` of `A` by `X i ↦ (X i, q i)`.

For instance, `q = 0` gives the `δ`-structure with `φ (X i) = X i ^ p`, and the free `δ`-rings and
free `δ_log`-rings are polynomial rings with a suitable choice of `q`.

## Main definitions

* `TauCeti.DeltaRing.mvPolynomial q`: the `δ`-structure on `MvPolynomial σ A` with `δ (X i) = q i`.
* `TauCeti.DeltaRing.mvPolynomialEquiv`: `δ`-structures on `MvPolynomial σ A` over `A` are
  equivalent to families `σ → MvPolynomial σ A`.

## Main results

* `TauCeti.DeltaRing.isDeltaMap_mvPolynomial_iff`: a ring map out of `MvPolynomial σ A` is a
  `δ`-map as soon as it is one on `A` and commutes with `δ` on the variables.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Remark 2.4 and Lemma 2.11.
-/

public section

open MvPolynomial

namespace TauCeti.DeltaRing

variable {p : ℕ} {A σ : Type*} [CommRing A] [DeltaRing p A]

/-- Let `A[X_i]` carry a `δ`-structure over that of `A`. A ring homomorphism out of `A[X_i]` is a
`δ`-map if and only if its restriction to `A` is a `δ`-map and it commutes with `δ` on the
variables. -/
theorem isDeltaMap_mvPolynomial_iff [DeltaRing p (MvPolynomial σ A)]
    (hC : IsDeltaMap p (C : A →+* MvPolynomial σ A)) {B : Type*} [CommRing B] [DeltaRing p B]
    {f : MvPolynomial σ A →+* B} :
    IsDeltaMap p f ↔ IsDeltaMap p (f.comp C) ∧ ∀ i, f (delta p (X i)) = delta p (f (X i)) := by
  refine ⟨fun hf ↦ ⟨hf.comp hC, fun i ↦ hf.map_delta _⟩, fun ⟨hA, hX⟩ ↦ ?_⟩
  have hs : Subring.closure (Set.range (C : A → MvPolynomial σ A) ∪ Set.range X) = ⊤ := by
    rw [← algebraMap_eq, ← Algebra.adjoin_eq_ring_closure, adjoin_range_X]
    exact Algebra.top_toSubring
  refine isDeltaMap_of_closure_eq_top hs f ?_
  rintro _ (⟨a, rfl⟩ | ⟨i, rfl⟩)
  · rw [← hC.map_delta]
    exact hA.map_delta a
  · exact hX i

variable [Fact p.Prime] (q : σ → MvPolynomial σ A)

/-- The ring homomorphism `A[X_i] → W₂(A[X_i])` extending the Witt section of `A` by
`X i ↦ (X i, q i)`. -/
private noncomputable def mvPolynomialWittSection :
    MvPolynomial σ A →+* TruncatedWittVector p 2 (MvPolynomial σ A) :=
  eval₂Hom ((TruncatedWittVector.map 2 C).comp (wittSection p A))
    fun i ↦ TruncatedWittVector.mk p ![X i, q i]

private theorem constantCoeff_comp_mvPolynomialWittSection :
    TruncatedWittVector.constantCoeff.comp (mvPolynomialWittSection (p := p) q) =
      RingHom.id _ := by
  refine ringHom_ext (fun a ↦ ?_) fun i ↦ ?_ <;>
  simp [mvPolynomialWittSection, TruncatedWittVector.constantCoeff_apply]

/-- The `δ`-structure on `A[X_i]` for which `A → A[X_i]` is a `δ`-map and `δ (X i) = q i`, for an
arbitrary family `q` of polynomials. It is the only such `δ`-structure (`eq_mvPolynomial`). -/
@[instance_reducible]
noncomputable def mvPolynomial : DeltaRing p (MvPolynomial σ A) :=
  ofWittSection (mvPolynomialWittSection q) (constantCoeff_comp_mvPolynomialWittSection q)

/-- The inclusion of the constants is a `δ`-map for `mvPolynomial q`. -/
theorem isDeltaMap_C_mvPolynomial :
    @IsDeltaMap p A _ (MvPolynomial σ A) _ _ (mvPolynomial q) C :=
  letI := mvPolynomial (p := p) q
  ⟨fun a ↦ by simp [delta_ofWittSection, mvPolynomialWittSection]⟩

/-- `δ` of a constant polynomial is the constant `δ a`, for the `δ`-structure `mvPolynomial q`. -/
@[simp]
theorem delta_mvPolynomial_C (a : A) : (mvPolynomial (p := p) q).delta (C a) = C (delta p a) :=
  letI := mvPolynomial (p := p) q
  ((isDeltaMap_C_mvPolynomial q).map_delta a).symm

/-- `δ (X i) = q i` for the `δ`-structure `mvPolynomial q`. -/
@[simp]
theorem delta_mvPolynomial_X (i : σ) : (mvPolynomial (p := p) q).delta (X i) = q i := by
  simp [delta_ofWittSection, mvPolynomialWittSection]

/-- The Frobenius of `mvPolynomial q` on the variables: `φ (X i) = X i ^ p + p * q i`. -/
@[simp]
theorem frobenius_mvPolynomial_X (i : σ) :
    @frobenius p (MvPolynomial σ A) _ _ (mvPolynomial q) (X i) =
      X i ^ p + (p : MvPolynomial σ A) * q i := by
  let := mvPolynomial (p := p) q
  rw [frobenius_apply, delta_mvPolynomial_X]

variable {q}

/-- A `δ`-structure on `A[X_i]` for which `A → A[X_i]` is a `δ`-map and `δ (X i) = q i` is
`mvPolynomial q`. -/
theorem eq_mvPolynomial (d : DeltaRing p (MvPolynomial σ A))
    (hC : @IsDeltaMap p A _ (MvPolynomial σ A) _ _ d C) (hX : ∀ i, d.delta (X i) = q i) :
    d = mvPolynomial q := by
  have hid : @IsDeltaMap p _ _ _ _ d (mvPolynomial q) (RingHom.id (MvPolynomial σ A)) :=
    (@isDeltaMap_mvPolynomial_iff p A σ _ _ d hC _ _ (mvPolynomial q) _).mpr
      ⟨isDeltaMap_C_mvPolynomial q, fun i ↦ (hX i).trans (delta_mvPolynomial_X q i).symm⟩
  exact DeltaRing.ext (funext (@IsDeltaMap.map_delta p _ _ _ _ d (mvPolynomial q) _ hid))

variable (p A σ) in
/-- `δ`-structures on `A[X_i]` for which `A → A[X_i]` is a `δ`-map are equivalent to families
`σ → A[X_i]`, by `q i = δ (X i)`. -/
noncomputable def mvPolynomialEquiv :
    {d : DeltaRing p (MvPolynomial σ A) // @IsDeltaMap p A _ (MvPolynomial σ A) _ _ d C} ≃
      (σ → MvPolynomial σ A) where
  toFun d i := d.val.delta (X i)
  invFun q := ⟨mvPolynomial q, isDeltaMap_C_mvPolynomial q⟩
  left_inv d := Subtype.ext (eq_mvPolynomial d.val d.property fun _ ↦ rfl).symm
  right_inv q := funext (delta_mvPolynomial_X q)

@[simp]
theorem mvPolynomialEquiv_apply
    (d : {d : DeltaRing p (MvPolynomial σ A) // @IsDeltaMap p A _ (MvPolynomial σ A) _ _ d C})
    (i : σ) : mvPolynomialEquiv p A σ d i = d.val.delta (X i) :=
  (rfl)

@[simp]
theorem coe_mvPolynomialEquiv_symm_apply (q : σ → MvPolynomial σ A) :
    ((mvPolynomialEquiv p A σ).symm q : DeltaRing p (MvPolynomial σ A)) = mvPolynomial q :=
  (rfl)

end TauCeti.DeltaRing
