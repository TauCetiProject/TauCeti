/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Quotient
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.LeviDecomposition.Differential
public import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.Basic

/-!
# The limit of a Weil–Deligne parameter along a cocharacter

Let `l : 𝔾ₘ → G` be a cocharacter of an affine group `G = Spec H` over a field `E`, with dynamic
parabolic `P(l)` and dynamic Levi `Z(l)`. The limit `g ↦ lim_{t → 0} l(t) g l(t)⁻¹` is a
homomorphism `P(l) → Z(l)`. Let `(φ, N)` be a Weil–Deligne parameter with values in `G`
(`TauCeti.GroupWeilDeligneParameter`) such that every `φ(w)` is a point of `P(l)` and `N` lies in
`Lie P(l)`. Then `(φ, N)` is a parameter with values in `P(l)`, and its image under the limit is a
parameter with values in `Z(l)`. For `G = GLₙ` this is the passage from a filtered representation to
its associated graded: `P(l)` is the stabilizer of a filtration, and `Z(l)` is the group of
automorphisms of a grading that splits it.

## Main definitions

* `TauCeti.GroupWeilDeligneParameter.parabolicCodRestrict`: the parameter, with values in `P(l)`.
* `TauCeti.GroupWeilDeligneParameter.leviLimit`: its limit, with values in `Z(l)`.
* `TauCeti.GroupWeilDeligneParameter.limit`: its limit, with values in `G`.

## Main results

* `TauCeti.GroupWeilDeligneParameter.limit_φ`, `TauCeti.GroupWeilDeligneParameter.limit_N`: the
  limit is given by the limits of the points `φ(w)` and by the image of `N` under the differential
  of the limit homomorphism.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1, for `P(l)`, `Z(l)` and the
  limit.
-/

public section

open BialgHom Module TauCeti.Cocharacter WithConv

namespace TauCeti

universe u

namespace GroupWeilDeligneParameter

variable {E H : Type u} {W : Type*} [Field E] [Group W] [TopologicalSpace W] [CommRing H]
  [HopfAlgebra E H] {deg : W →* Multiplicative ℤ} {q : ℕ}

section LeviLimit

variable [SeparatelyContinuousMul W] (D : GroupWeilDeligneParameter E W H deg q)
  (l : H →ₐc[E] LaurentPolynomial E)
  (hφ : ∀ w, D.φ w ∈ parabolic E l)
  (hN : D.N ∈ (parabolicDefiningHopfIdeal l).lieSubalgebra (B := E))

/-- A parameter `(φ, N)` with every `φ(w)` in the dynamic parabolic `P(l)` and `N` in `Lie P(l)`, as
a parameter with values in `P(l)`. -/
noncomputable def parabolicCodRestrict :
    GroupWeilDeligneParameter E W (H ⧸ (parabolicDefiningHopfIdeal l).toIdeal) deg q :=
  D.codRestrict (f := Bialgebra.Quotient.mkBialgHom (parabolicDefiningHopfIdeal l).toIdeal)
    Ideal.Quotient.mk_surjective
    (fun w ↦ by
      have h := hφ w
      rw [← quotientPointsSubgroup_parabolicDefiningHopfIdeal,
        CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at h
      exact (HopfIdeal.mem_range_mapDomain_mkBialgHom_iff _).2 h)
    (by
      rw [HopfIdeal.lieSubalgebra_eq_range, LieHom.mem_range] at hN
      obtain ⟨d, hd⟩ := hN
      exact ⟨d, by rw [← hd, HopfIdeal.quotientLieHom_apply]⟩)

-- This is not a `simp` lemma: `BialgHom.mapDomain_apply` rewrites the left-hand side first.
/-- In `G`, the homomorphism of the parameter with values in `P(l)` has the values of `D`. -/
theorem mapDomain_parabolicCodRestrict_φ (w : W) :
    mapDomain (Bialgebra.Quotient.mkBialgHom (parabolicDefiningHopfIdeal l).toIdeal)
      ((D.parabolicCodRestrict l hφ hN).φ w) = D.φ w :=
  mapDomain_codRestrict_φ _ _ _ _ w

/-- In `Lie G`, the monodromy of the parameter with values in `P(l)` is the monodromy of `D`. -/
@[simp]
theorem derivationComp_parabolicCodRestrict_N :
    derivationComp (Bialgebra.Quotient.mkBialgHom (parabolicDefiningHopfIdeal l).toIdeal)
      (D.parabolicCodRestrict l hφ hN).N = D.N :=
  derivationComp_codRestrict_N _ _ _ _

/-- The image in `G` of the parameter with values in `P(l)` is the parameter itself. -/
@[simp]
theorem map_parabolicCodRestrict :
    (D.parabolicCodRestrict l hφ hN).map
      (Bialgebra.Quotient.mkBialgHom (parabolicDefiningHopfIdeal l).toIdeal) = D :=
  map_codRestrict _ _ _ _

/-- The image of a parameter with values in `P(l)` under the limit `P(l) → Z(l)`, a parameter with
values in the dynamic Levi `Z(l)`. -/
noncomputable def leviLimit :
    GroupWeilDeligneParameter E W (H ⧸ (leviDefiningHopfIdeal l).toIdeal) deg q :=
  (D.parabolicCodRestrict l hφ hN).map (parabolicLimitToLeviCoordinateMap l).hom

/-- The **limit** along the cocharacter `l` of a parameter with values in `P(l)`, as a parameter
with values in `G`. -/
noncomputable def limit : GroupWeilDeligneParameter E W H deg q :=
  (D.leviLimit l hφ hN).map (Bialgebra.Quotient.mkBialgHom (leviDefiningHopfIdeal l).toIdeal)

/-- The image in `G` of the limit with values in `Z(l)` is the limit with values in `G`. -/
@[simp]
theorem map_leviLimit :
    (D.leviLimit l hφ hN).map
      (Bialgebra.Quotient.mkBialgHom (leviDefiningHopfIdeal l).toIdeal) = D.limit l hφ hN :=
  (rfl)

/-- The homomorphism of the limit sends `w` to the limit of the point `φ(w)`. -/
@[simp]
theorem limit_φ (w : W) : (D.limit l hφ hN).φ w = Cocharacter.limit E l ⟨D.φ w, hφ w⟩ := by
  refine WithConv.ext (AlgHom.ext fun h ↦ ?_)
  rw [limit_apply_eq_coeff_conjugate, coeff_conjugate, Subtype.coe_mk,
    ← D.mapDomain_parabolicCodRestrict_φ l hφ hN w, limit, leviLimit]
  have h₀ := l.parabolicLimitToLeviCoordinateMap_mk h
  rw [CommHopfAlgCat.hom_mkQuotient, CommHopfAlgCat.hom_mkQuotient] at h₀
  simp only [map_φ, mapDomain_apply_apply]
  rw [h₀]

/-- The monodromy of the limit is the image of `N` under the differential of the limit
homomorphism. -/
@[simp]
theorem limit_N : (D.limit l hφ hN).N = parabolicLimitLieHom l ⟨D.N, hN⟩ := by
  refine Derivation.ext fun h ↦ ?_
  rw [parabolicLimitLieHom_apply_apply, Subtype.coe_mk,
    ← D.derivationComp_parabolicCodRestrict_N l hφ hN, limit, leviLimit]
  have h₀ := l.parabolicLimitToLeviCoordinateMap_mk h
  rw [CommHopfAlgCat.hom_mkQuotient, CommHopfAlgCat.hom_mkQuotient] at h₀
  simp only [map_N, derivationComp_apply, BialgHom.coe_toAlgHom]
  exact congrArg _ h₀

-- This is not a `simp` lemma: `BialgHom.mapDomain_apply` rewrites the left-hand side first.
/-- In `G`, the homomorphism of the limit with values in `Z(l)` sends `w` to the limit of the point
`φ(w)`. -/
theorem mapDomain_leviLimit_φ (w : W) :
    mapDomain (Bialgebra.Quotient.mkBialgHom (leviDefiningHopfIdeal l).toIdeal)
      ((D.leviLimit l hφ hN).φ w) = Cocharacter.limit E l ⟨D.φ w, hφ w⟩ := by
  rw [← map_φ, map_leviLimit, limit_φ]

/-- In `Lie G`, the monodromy of the limit with values in `Z(l)` is the image of `N` under the
differential of the limit homomorphism. -/
@[simp]
theorem derivationComp_leviLimit_N :
    derivationComp (Bialgebra.Quotient.mkBialgHom (leviDefiningHopfIdeal l).toIdeal)
      (D.leviLimit l hφ hN).N = parabolicLimitLieHom l ⟨D.N, hN⟩ := by
  rw [← map_N, map_leviLimit, limit_N]

end LeviLimit

end GroupWeilDeligneParameter

end TauCeti
