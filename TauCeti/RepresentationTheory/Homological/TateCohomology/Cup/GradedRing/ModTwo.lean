/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.ToDirectSum
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.GradedRing.Basic
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.ModTwo
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# The mod-two Tate cohomology ring of a group of order two

For a group `G` of order two, the Tate cohomology ring with coefficients in `𝔽₂` is the Laurent
polynomial ring

`Ĥ*(G, 𝔽₂) ≃+* 𝔽₂[s, s⁻¹]`, `|s| = -1`

(`TauCeti.TateCohomology.modTwoTateRingEquiv`), where `s ∈ Ĥ⁻¹(G, 𝔽₂)` is the class of `1`, inverse
to the nonzero class of degree one. The isomorphism collects the coordinates
`TauCeti.TateCohomology.modTwoCoeff` of the individual Tate groups: the coefficient of `s ^ m` in
the image of `x` is the coordinate of the component of `x` of degree `-m`.

## Main definitions

* `TauCeti.TateCohomology.modTwoTateRingEquiv`: the isomorphism `Ĥ*(G, 𝔽₂) ≃+* (ZMod 2)[T;T⁻¹]`.

## Main results

* `TauCeti.TateCohomology.coeff_modTwoTateRingEquiv`: its coefficients.
* `TauCeti.TateCohomology.modTwoTateRingEquiv_zmodNormKernelClass`: it sends `s` to `T`.

## References

* A. Hatcher, *Algebraic Topology*, §3.E.
* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Acta Math. 221 (2018), §IV.1.
-/

public noncomputable section

open LaurentPolynomial (C T)
open scoped DirectSum LaurentPolynomial

namespace TauCeti.TateCohomology

variable {G : Type} [Group G] [Fintype G] (hG : Nat.card G = 2)

/-- **The mod-two Tate cohomology ring of a group of order two is `𝔽₂[s, s⁻¹]`**: the Laurent
variable is the class `s ∈ Ĥ⁻¹` of `1`. -/
def modTwoTateRingEquiv : TateRing ℤ G (ZMod 2) ≃+* (ZMod 2)[T;T⁻¹] :=
  -- The coordinates give an isomorphism to `⨁ r : ℤ, 𝔽₂`, the Laurent polynomial ring in `s⁻¹`.
  (({ DirectSum.congrAddEquiv fun r ↦ (modTwoCoeff hG r).toAddEquiv with
      map_mul' := TauCeti.DirectSum.map_mul_of_forall_gMul _ fun x y ↦
        modTwoCoeff_cupMul hG rfl x y } :
    TateRing ℤ G (ZMod 2) ≃+* ⨁ _ : ℤ, ZMod 2).trans
      addMonoidAlgebraRingEquivDirectSum.symm).trans LaurentPolynomial.invert.toRingEquiv

/-- The coefficient of `s ^ m` is the coordinate of the component of degree `-m`. -/
@[simp]
theorem coeff_modTwoTateRingEquiv (x : TateRing ℤ G (ZMod 2)) (m : ℤ) :
    (modTwoTateRingEquiv hG x).coeff m = modTwoCoeff hG (-m) (x (-m)) :=
  -- The coefficients of `DirectSum.toAddMonoidAlgebra` are the components by definition; Mathlib
  -- has no lemma stating this.
  LaurentPolynomial.invert_apply _ m

/-- A class of degree `r` with coordinate `a` corresponds to `a s ^ (-r)`. -/
@[simp]
theorem modTwoTateRingEquiv_of (r : ℤ) (x : tateCohomology (Rep.trivial ℤ G (ZMod 2)) r) :
    modTwoTateRingEquiv hG (ofTateRing r x) = C (modTwoCoeff hG r x) * T (-r) := by
  refine LaurentPolynomial.ext fun m ↦ ?_
  rw [coeff_modTwoTateRingEquiv, LaurentPolynomial.coeff_C_mul_T]
  split_ifs with h
  · obtain rfl : r = -m := by omega
    rw [DirectSum.of_eq_same]
  · rw [DirectSum.of_eq_of_ne _ _ _ (by omega), map_zero]

/-- The inverse isomorphism sends `a s ^ m` to the class of degree `-m` with coordinate `a`. -/
@[simp]
theorem modTwoTateRingEquiv_symm_C_mul_T (a : ZMod 2) (m : ℤ) :
    (modTwoTateRingEquiv hG).symm (C a * T m) =
      ofTateRing (-m) ((modTwoCoeff hG (-m)).symm a) := by
  rw [RingEquiv.symm_apply_eq, modTwoTateRingEquiv_of, LinearEquiv.apply_symm_apply, neg_neg]

/-- The class `s ∈ Ĥ⁻¹` of `1` corresponds to the Laurent variable. -/
theorem modTwoTateRingEquiv_zmodNormKernelClass :
    modTwoTateRingEquiv hG (ofTateRing (-1) (zmodNormKernelClass hG.symm.dvd)) = T 1 := by
  simp

end TauCeti.TateCohomology
