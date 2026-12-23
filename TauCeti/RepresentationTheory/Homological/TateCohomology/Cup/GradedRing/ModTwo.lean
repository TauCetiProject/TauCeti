/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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
open scoped LaurentPolynomial

namespace TauCeti.TateCohomology

variable {G : Type} [Group G] [Fintype G] (hG : Nat.card G = 2)

/-- The component of the isomorphism `TauCeti.TateCohomology.modTwoTateRingEquiv` in degree `r`: the
class with coordinate `a` goes to `a s ^ (-r)`. -/
private def modTwoTateRingComponent (r : ℤ) :
    tateCohomology (Rep.trivial ℤ G (ZMod 2)) r →+ (ZMod 2)[T;T⁻¹] :=
  (AddMonoidAlgebra.singleAddHom (-r)).comp (modTwoCoeff hG r).toAddEquiv.toAddMonoidHom

private theorem modTwoTateRingComponent_apply (r : ℤ)
    (x : tateCohomology (Rep.trivial ℤ G (ZMod 2)) r) :
    modTwoTateRingComponent hG r x = C (modTwoCoeff hG r x) * T (-r) :=
  LaurentPolynomial.single_eq_C_mul_T _ _

private theorem modTwoTateRingComponent_one :
    modTwoTateRingComponent hG 0 (GradedMonoid.GOne.one
      (A := fun r : ℤ ↦ (tateCohomology (Rep.trivial ℤ G (ZMod 2)) r : Type))) = 1 := by
  rw [trivialGRing_one, modTwoTateRingComponent_apply, modTwoCoeff_trivialOne, map_one, one_mul,
    neg_zero, LaurentPolynomial.T_zero]

private theorem modTwoTateRingComponent_mul {p q : ℤ}
    (x : tateCohomology (Rep.trivial ℤ G (ZMod 2)) p)
    (y : tateCohomology (Rep.trivial ℤ G (ZMod 2)) q) :
    modTwoTateRingComponent hG (p + q) (GradedMonoid.GMul.mul
      (A := fun r : ℤ ↦ (tateCohomology (Rep.trivial ℤ G (ZMod 2)) r : Type)) x y) =
      modTwoTateRingComponent hG p x * modTwoTateRingComponent hG q y := by
  rw [trivialGRing_mul, modTwoTateRingComponent_apply, modTwoTateRingComponent_apply,
    modTwoTateRingComponent_apply, modTwoCoeff_cupMul, map_mul, neg_add, LaurentPolynomial.T_add,
    mul_mul_mul_comm]

/-- `TauCeti.TateCohomology.modTwoTateRingEquiv` as a ring homomorphism. -/
private def modTwoTateRingHom : TateRing ℤ G (ZMod 2) →+* (ZMod 2)[T;T⁻¹] :=
  DirectSum.toSemiring (modTwoTateRingComponent hG) (modTwoTateRingComponent_one hG)
    (modTwoTateRingComponent_mul hG)

private theorem modTwoTateRingHom_of (r : ℤ) (x : tateCohomology (Rep.trivial ℤ G (ZMod 2)) r) :
    modTwoTateRingHom hG (ofTateRing r x) = C (modTwoCoeff hG r x) * T (-r) := by
  rw [modTwoTateRingHom, DirectSum.toSemiring_of, modTwoTateRingComponent_apply]

private theorem coeff_modTwoTateRingHom (x : TateRing ℤ G (ZMod 2)) (m : ℤ) :
    (modTwoTateRingHom hG x).coeff m = modTwoCoeff hG (-m) (x (-m)) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, _root_.add_apply, DirectSum.add_apply, hx, hy]
  | of s x =>
    rw [modTwoTateRingHom_of, LaurentPolynomial.coeff_C_mul_T]
    split_ifs with h
    · obtain rfl : s = -m := by omega
      rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ (by omega), map_zero]

private theorem modTwoTateRingHom_bijective : Function.Bijective (modTwoTateRingHom hG) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ DFinsupp.ext fun r ↦ ?_
    obtain ⟨m, rfl⟩ : ∃ m, r = -m := ⟨-r, (neg_neg r).symm⟩
    exact (modTwoCoeff hG _).map_eq_zero_iff.1
      ((coeff_modTwoTateRingHom hG x m).symm.trans (by simp [hx]))
  · rw [← RingHom.range_eq_top, Subring.eq_top_iff']
    intro f
    induction f using LaurentPolynomial.induction_on' with
    | add p q hp hq => exact add_mem hp hq
    | C_mul_T m a =>
      refine ⟨ofTateRing _ ((modTwoCoeff hG (-m)).symm a), ?_⟩
      rw [modTwoTateRingHom_of, LinearEquiv.apply_symm_apply, neg_neg]

/-- **The mod-two Tate cohomology ring of a group of order two is `𝔽₂[s, s⁻¹]`**: the Laurent
variable is the class `s ∈ Ĥ⁻¹` of `1`. -/
def modTwoTateRingEquiv : TateRing ℤ G (ZMod 2) ≃+* (ZMod 2)[T;T⁻¹] :=
  RingEquiv.ofBijective (modTwoTateRingHom hG) (modTwoTateRingHom_bijective hG)

/-- A class of degree `r` with coordinate `a` corresponds to `a s ^ (-r)`. -/
@[simp]
theorem modTwoTateRingEquiv_of (r : ℤ) (x : tateCohomology (Rep.trivial ℤ G (ZMod 2)) r) :
    modTwoTateRingEquiv hG (ofTateRing r x) = C (modTwoCoeff hG r x) * T (-r) :=
  modTwoTateRingHom_of hG r x

/-- The coefficient of `s ^ m` is the coordinate of the component of degree `-m`. -/
@[simp]
theorem coeff_modTwoTateRingEquiv (x : TateRing ℤ G (ZMod 2)) (m : ℤ) :
    (modTwoTateRingEquiv hG x).coeff m = modTwoCoeff hG (-m) (x (-m)) :=
  coeff_modTwoTateRingHom hG x m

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
