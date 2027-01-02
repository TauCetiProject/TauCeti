/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.RingTheory.FilteredAlgebra.AssociatedGraded.Functoriality
public import TauCeti.RingTheory.Prismatic.NygaardSymbolEquiv

import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Naturality of the graded divided Frobenius symbol

For a morphism intertwining the two endomorphisms and taking `d` to `c * e`, the
map on polynomial symbols applies the induced residue homomorphism and substitutes
`c X` for `X`. The scalar need not be a unit. This records the action on the twists
in the oriented comparison of Bhatt and Scholze, Theorem 12.2.
-/

public section

namespace TauCeti.Prismatic.Nygaard

open Ideal Polynomial

variable {A B : Type*} [CommRing A] [CommRing B] {φ : A →+* A} {ψ : B →+* B}
  {d : A} {e c : B} (hd : IsRegular d) (he : IsRegular e)
  {f : A →+* B} (hf : f.comp φ = ψ.comp f) (hc : f d = c * e)

include hc in
/-- Sending one generator to a multiple of the other preserves the corresponding ideals. -/
theorem span_le_comap_of_mul : span {d} ≤ (span {e}).comap f := by
  rw [span_singleton_le_iff_mem, mem_comap, hc, mem_span_singleton]
  exact dvd_mul_left _ _

include hf hc in
/-- Under a filtered map the comparison in degree `n` acquires the factor `cⁿ`. -/
theorem dividedFrobenius_map_mul {n : ℕ} {x : A}
    (hx : x ∈ fil φ (span {d}) n) (hx' : f x ∈ fil ψ (span {e}) n) :
    dividedFrobenius ψ he n ⟨f x, hx'⟩ =
      c ^ n * f (dividedFrobenius φ hd n ⟨x, hx⟩) := by
  rw [dividedFrobenius_eq_iff, ← mul_assoc, mul_comm (e ^ n), ← mul_pow, ← hc,
    ← map_pow, ← map_mul, pow_mul_dividedFrobenius]
  exact DFunLike.congr_fun hf x

variable (F : AlgFiltration A) (G : AlgFiltration B)
  (hF : ∀ i, F.ideal i ≤ fil φ (span {d}) i) (hG : ∀ i, G.ideal i ≤ fil ψ (span {e}) i)
  (hfg : ∀ i, F.ideal i ≤ (G.ideal i).comap f)

local notation "ρ" => Ideal.quotientMap (span {(e : B)}) f (span_le_comap_of_mul hc)
local notation "π" => Ideal.Quotient.mk (span {(e : B)})

include hf in
private theorem comparison_mapGradedPiece (n : ℕ) (x : F.GradedPiece n) :
    grDividedFrobeniusOfLE ψ he G.ideal hG n (F.mapGradedPiece G f hfg n x) =
      ρ (grDividedFrobeniusOfLE φ hd F.ideal hF n x) * π c ^ n := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [AlgFiltration.mapGradedPiece_mk]
  change grDividedFrobeniusOfLE ψ he G.ideal hG n
    (Submodule.Quotient.mk (⟨f a, hfg n a.property⟩ : G.ideal n)) =
      ρ (grDividedFrobeniusOfLE φ hd F.ideal hF n (Submodule.Quotient.mk a)) * π c ^ n
  rw [grDividedFrobeniusOfLE_mk, grDividedFrobeniusOfLE_mk, Ideal.Quotient.mk_eq_mk,
    Ideal.Quotient.mk_eq_mk, quotientMap_mk,
    dividedFrobenius_map_mul hd he hf hc (hF n a.property), map_mul, map_pow, mul_comm]

include hf in
/-- The polynomial comparison is natural for filtered maps, including the effect
of the image of the chosen generator. -/
theorem gradedSymbol_mapGraded (x : F.AssociatedGraded) :
    gradedSymbol ψ he G hG (F.mapGraded G f hfg x) =
      ((gradedSymbol φ hd F hF x).map ρ).comp (C (π c) * X) := by
  ext n
  rw [Polynomial.comp_C_mul_X_coeff, coeff_map, coeff_gradedSymbol, coeff_gradedSymbol,
    AlgFiltration.mapGraded_apply]
  exact comparison_mapGradedPiece hd he hf hc F G hF hG hfg n (x n)

variable {I : Ideal A} {J : Ideal B} (hIJ : I.map f ≤ J)

include hf hIJ in
/-- Any endomorphism-equivariant homomorphism carrying one ideal into another
preserves the corresponding Nygaard filtrations. -/
theorem filtration_le_comap (n : ℕ) :
    (filtration φ I).ideal n ≤ ((filtration ψ J).ideal n).comap f := by
  rw [filtration_ideal, filtration_ideal]
  exact fil_le_comap_fil hf hIJ n

/-- Functoriality of the associated graded ring of Nygaard, without orientations. -/
noncomputable def mapAssociatedGraded :
    (filtration φ I).AssociatedGraded →+* (filtration ψ J).AssociatedGraded :=
  (filtration φ I).mapGraded (filtration ψ J) f (filtration_le_comap hf hIJ)

@[simp]
theorem mapAssociatedGraded_id (φ : A →+* A) (I : Ideal A) :
    mapAssociatedGraded (φ := φ) (ψ := φ) (f := RingHom.id A) (I := I) (J := I)
      (by rfl) (by simp) = RingHom.id (filtration φ I).AssociatedGraded :=
  AlgFiltration.mapGraded_id _

/-- The polynomial presentation is natural for morphisms carrying one regular
generator to a multiple of the other. -/
theorem symbol_mapAssociatedGraded (x : (filtration φ (span {d})).AssociatedGraded) :
    symbol ψ he
      (mapAssociatedGraded hf (Ideal.map_le_iff_le_comap.mpr (span_le_comap_of_mul hc)) x) =
        ((symbol φ hd x).map ρ).comp (C (π c) * X) :=
  gradedSymbol_mapGraded hd he hf hc _ _ (fun _ ↦ by rw [filtration_ideal])
    (fun _ ↦ by rw [filtration_ideal])
    (filtration_le_comap hf (Ideal.map_le_iff_le_comap.mpr (span_le_comap_of_mul hc))) x

/-- Compatible maps of rings act covariantly on the associated Nygaard graded rings. -/
theorem mapAssociatedGraded_comp {D : Type*} [CommRing D] {χ : D →+* D}
    {g : B →+* D} {K : Ideal D} (hg : g.comp ψ = χ.comp g) (hJK : J.map g ≤ K) :
    mapAssociatedGraded (φ := φ) (ψ := χ) (f := g.comp f) (I := I) (J := K)
      (by rw [RingHom.comp_assoc, hf, ← RingHom.comp_assoc, hg, RingHom.comp_assoc])
      (by rw [← Ideal.map_map]; exact (Ideal.map_mono hIJ).trans hJK) =
      (mapAssociatedGraded hg hJK).comp (mapAssociatedGraded hf hIJ) :=
  AlgFiltration.mapGraded_comp _ _ f (filtration_le_comap hf hIJ) _ g
    (filtration_le_comap hg hJK)

end TauCeti.Prismatic.Nygaard
