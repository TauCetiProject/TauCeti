/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Filtered

-- The identity and composition laws compute transport across the restricted datum.
import all TauCeti.LinearAlgebra.Matrix.Cartan.Symmetrizable
import all TauCeti.RepresentationTheory.KLR.Parameters.Basic

/-!
# Restriction of quiver Hecke parameters

Restrict a parameter family along an embedding of colour types, using the restricted Cartan
datum. Both relation polynomials are unchanged on the retained colours. Thus passing to a
finite set containing the colours of a word preserves its quadratic and braid relations.
This is the parameter part of reducing a fixed-content quiver Hecke algebra to finitely
many colours; no finiteness assumption on the original colour type is needed.

Restriction composes, commutes with coefficient change and with taking homogeneous parts,
and preserves homogeneous parameters. The leading units and bounded lower coefficients
are retained exactly, including for disconnected colours and over rings with zero divisors.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2–3.2.3.
-/

public section

namespace TauCeti.KLR

variable {I J L k k' : Type*} [CommRing k] [CommRing k']
  {A : SymmetrizableDatum I}

/-- Restriction of the Cartan datum preserves the leading exponents. -/
@[simp]
theorem edgeDegree_restrict (f : J ↪ I) (i j : J) :
    edgeDegree (A.restrict f) i j = edgeDegree A (f i) (f j) := by
  simp [edgeDegree_def]

namespace Parameters

variable (P : Parameters A k)

/-- Retain the parameters on an embedded set of colours, with its restricted Cartan datum. -/
def restrict (f : J ↪ I) : Parameters (A.restrict f) k where
  t i j h := P.t (f i) (f j) (f.injective.ne h)
  t_symm i j h hz := P.t_symm (f i) (f j) (f.injective.ne h) (by simpa using hz)
  s i j h p q := P.s (f i) (f j) (f.injective.ne h)
    (Fin.cast (edgeDegree_restrict f i j) p) (Fin.cast (edgeDegree_restrict f j i) q)
  s_symm i j h p q := P.s_symm (f i) (f j) (f.injective.ne h) _ _

@[simp]
theorem restrict_t (f : J ↪ I) (i j : J) (h : i ≠ j) :
    (P.restrict f).t i j h = P.t (f i) (f j) (f.injective.ne h) := (rfl)

@[simp]
theorem restrict_s (f : J ↪ I) (i j : J) (h : i ≠ j) (p q) :
    (P.restrict f).s i j h p q = P.s (f i) (f j) (f.injective.ne h)
      (Fin.cast (edgeDegree_restrict f i j) p) (Fin.cast (edgeDegree_restrict f j i) q) := (rfl)

/-- Restricting along the identity embedding retains the original family. -/
@[simp]
theorem restrict_refl :
    cast (congrArg (fun B => Parameters B k) A.restrict_refl)
      (P.restrict (Function.Embedding.refl I)) = P := by
  ext <;> rfl

/-- Successive restrictions agree with restriction along the composite embedding. -/
@[simp]
theorem restrict_restrict (f : J ↪ I) (g : L ↪ J) :
    cast (congrArg (fun B => Parameters B k) (A.restrict_restrict f g))
      ((P.restrict f).restrict g) = P.restrict (g.trans f) := by
  ext <;> rfl

/-- Restriction of colours commutes with change of coefficients. -/
@[simp]
theorem restrict_map (f : J ↪ I) (φ : k →+* k') :
    (P.map φ).restrict f = (P.restrict f).map φ := by
  ext <;> simp only [restrict_t, restrict_s, map_t, map_s]

/-- Restriction preserves a specified equality after coefficient change. -/
theorem map_restrict_of_map_eq {P' : Parameters A k'} (φ : k →+* k')
    (hP : P.map φ = P') (f : J ↪ I) :
    (P.restrict f).map φ = P'.restrict f :=
  (P.restrict_map f φ).symm.trans (congrArg (fun Q => Q.restrict f) hP)

/-- Restricting the colours of rescaled parameters restricts the dot and crossing scales. -/
@[simp]
theorem restrict_rescale (f : J ↪ I) (μ : I → kˣ)
    (κ : ∀ i j : I, i ≠ j → kˣ) :
    (P.rescale μ κ).restrict f =
      (P.restrict f).rescale (μ ∘ f) (fun i j h ↦ κ (f i) (f j) (f.injective.ne h)) := by
  ext
  · simp only [restrict_t, rescale_t, edgeDegree_restrict, Function.comp_apply]
  · simp only [restrict_s, rescale_s, Fin.val_cast, Function.comp_apply]

/-- A rescaling of parameters restricts to a rescaling of the restricted parameters. -/
theorem rescale_restrict_of_rescale_eq {P P' : Parameters A k} (f : J ↪ I) {μ : I → kˣ}
    {κ : ∀ i j : I, i ≠ j → kˣ} (hP : P.rescale μ κ = P') :
    (P.restrict f).rescale (μ ∘ f) (fun i j h ↦ κ (f i) (f j) (f.injective.ne h)) =
      P'.restrict f := by
  rw [← restrict_rescale, hP]

/-- The quadratic relation polynomial is unchanged on retained colours. -/
@[simp]
theorem Q_restrict (f : J ↪ I) (i j : J) :
    (P.restrict f).Q i j = P.Q (f i) (f j) := by
  classical
  by_cases h : i = j
  · subst j; simp
  have hf := f.injective.ne h
  by_cases hz : A.cartan (f i) (f j) = 0
  · rw [(P.restrict f).Q_of_cartan_eq_zero h (by simpa using hz),
      P.Q_of_cartan_eq_zero hf hz, restrict_t]
  have hz' : (A.restrict f).cartan i j ≠ 0 := by simpa using hz
  simp only [Q_of_cartan_ne_zero _ h hz', Q_of_cartan_ne_zero _ hf hz,
    restrict_t, restrict_s]
  simp only [edgeDegree_restrict]
  refine congrArg (fun s : MvPolynomial (Fin 2) k => _ + s + _) ?_
  refine Fintype.sum_equiv (finCongr (edgeDegree_restrict f i j)) _ _ fun p => ?_
  refine Fintype.sum_equiv (finCongr (edgeDegree_restrict f j i)) _ _ fun q => ?_
  simp only [finCongr_apply, Fin.val_cast]

/-- The braid defect polynomial is unchanged on retained colours. -/
@[simp]
theorem braidPolynomial_restrict (f : J ↪ I) (i j : J) :
    (P.restrict f).braidPolynomial i j = P.braidPolynomial (f i) (f j) := by
  simp only [braidPolynomial_def, Q_restrict]

/-- A homogeneous family remains homogeneous after restricting colours. -/
theorem IsHomogeneous.restrict {P : Parameters A k} (hP : P.IsHomogeneous) (f : J ↪ I) :
    (P.restrict f).IsHomogeneous := by
  rw [isHomogeneous_iff]
  intro i j h p q hw
  rw [restrict_s]
  apply hP.s_eq_zero
  simpa only [SymmetrizableDatum.restrict_symmetrizer, Function.comp_apply,
    Fin.val_cast, edgeDegree_restrict] using hw

/-- Restricting homogeneous parameters preserves their homogeneity instance. -/
instance [Fact P.IsHomogeneous] (f : J ↪ I) : Fact (P.restrict f).IsHomogeneous :=
  ⟨(Fact.out : P.IsHomogeneous).restrict f⟩

/-- A filtered family remains filtered after restricting colours. -/
theorem IsFiltered.restrict {P : Parameters A k} (hP : P.IsFiltered) (f : J ↪ I) :
    (P.restrict f).IsFiltered := by
  refine (isFiltered_iff _).mpr fun i j h p q hs ↦ ?_
  rw [restrict_s] at hs
  simpa only [SymmetrizableDatum.restrict_symmetrizer, Function.comp_apply,
    Fin.val_cast, edgeDegree_restrict] using (isFiltered_iff _).mp hP _ _ _ _ _ hs

/-- Taking the homogeneous part commutes with restricting colours. -/
@[simp]
theorem homogeneousPart_restrict (f : J ↪ I) :
    (P.restrict f).homogeneousPart = P.homogeneousPart.restrict f := by
  ext
  · simp only [homogeneousPart_t, restrict_t]
  · simp only [homogeneousPart_s, restrict_s, SymmetrizableDatum.restrict_symmetrizer,
      Function.comp_apply, Fin.val_cast, edgeDegree_restrict]

end Parameters

end TauCeti.KLR
