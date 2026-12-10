/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.SingleColour
public import TauCeti.Algebra.NilHecke.DividedPower
public import TauCeti.RingTheory.Idempotents.DirectPower
public import TauCeti.RingTheory.MvPolynomial.OrderedEval
public import TauCeti.GroupTheory.Perm.LongestElement

/-!
# Divided-power idempotents of quiver Hecke algebras

Fix a colour `c` and write `cⁿ` for the constant colour sequence of length `n`. The corner
`e(cⁿ) Rₙ e(cⁿ)` of the finite-colour quiver Hecke algebra is the fixed-content algebra
`R(nα_c)`, and it is isomorphic to the nilHecke algebra `NHₙ`, with dots going to dots and
crossings to negative divided differences
(`TauCeti.KLR.QuiverHeckeAlgebra.cornerNilHeckeEquiv`). The divided-power idempotent
`e(c^(n))` (`TauCeti.KLR.QuiverHeckeAlgebra.dividedPowerIdempotent`) is the image of the
nilHecke idempotent `eₙ = x₁^(n-1) ⋯ xₙ₋₁ ∂_(w₀)`. Along a reduced word for the longest
permutation `w₀` it is

`e(c^(n)) = (-1)^(n(n-1)/2) y₁^(n-1) y₂^(n-2) ⋯ yₙ₋₁ ψ_(w₀) e(cⁿ)`,

the sign coming from `ψᵣ ↦ -∂ᵣ`; on two strands `e(c^(2)) = -y₁ψ₁e(cc)`. The sign is needed:
`(y₁ψ₁e(cc))² = -y₁ψ₁e(cc)`.

The projective module `Rₙ e(c^(n))` is the divided-power projective `P(c^(n))`, up to a grading
shift. Transporting the decomposition of the regular nilHecke module into `n!` copies of
`NHₙ eₙ`, the left ideal `Rₙ e(cⁿ)` is isomorphic to `n!` copies of `Rₙ e(c^(n))`
(`TauCeti.KLR.QuiverHeckeAlgebra.nonempty_linearEquiv_pi_span_dividedPowerIdempotent`). This is
the ungraded statement `P(cⁿ) ≅ P(c^(n))^(⊕ n!)` behind divided powers in the categorification of
quantum groups. Everything holds over every commutative ring, for all parameters.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2 and Proposition 2.13 (divided powers in `R(nαᵢ)`).
* R. Rouquier, *2-Kac–Moody algebras*, §4.1.1.
* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §6 (divided-power functors).
-/

public section

noncomputable section

open MvPolynomial

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (n : ℕ) (c : I)

/-- The divided-power idempotent `e(c^(n))` of the constant sequence `cⁿ`: the image in
`e(cⁿ) Rₙ e(cⁿ)` of the nilHecke idempotent `eₙ`. Along a reduced word for the longest
permutation it is `(-1)^(n choose 2) y₁^(n-1) ⋯ yₙ₋₁ ψ_(w₀) e(cⁿ)`
(`TauCeti.KLR.QuiverHeckeAlgebra.dividedPowerIdempotent_eq`). -/
def dividedPowerIdempotent : QuiverHeckeAlgebra P n :=
  ((cornerNilHeckeEquiv P n c).symm (NilHeckeAlgebra.dividedPowerIdempotent k n)).val

theorem dividedPowerIdempotent_def :
    dividedPowerIdempotent P n c =
      ((cornerNilHeckeEquiv P n c).symm (NilHeckeAlgebra.dividedPowerIdempotent k n)).val :=
  (rfl)

/-- The quotient map onto the nilHecke algebra sends `e(c^(n))` to `eₙ`. -/
@[simp]
theorem toNilHecke_dividedPowerIdempotent :
    toNilHecke P n c (dividedPowerIdempotent P n c) =
      NilHeckeAlgebra.dividedPowerIdempotent k n := by
  rw [dividedPowerIdempotent_def, ← cornerNilHeckeEquiv_apply, AlgEquiv.apply_symm_apply]

/-- `e(c^(n))` lies under `e(cⁿ)` on the left. -/
@[simp]
theorem e_mul_dividedPowerIdempotent :
    e (fun _ => c) * dividedPowerIdempotent P n c = dividedPowerIdempotent P n c :=
  IsIdempotentElem.mul_corner_val _ _

/-- `e(c^(n))` lies under `e(cⁿ)` on the right. -/
@[simp]
theorem dividedPowerIdempotent_mul_e :
    dividedPowerIdempotent P n c * e (fun _ => c) = dividedPowerIdempotent P n c :=
  IsIdempotentElem.corner_val_mul _ _

/-- The divided-power idempotent `e(c^(n))` is an idempotent. -/
theorem isIdempotentElem_dividedPowerIdempotent :
    IsIdempotentElem (dividedPowerIdempotent P n c) := by
  rw [IsIdempotentElem, dividedPowerIdempotent_def, ← IsIdempotentElem.Corner.val_mul, ← map_mul,
    (NilHeckeAlgebra.isIdempotentElem_dividedPowerIdempotent k n).eq]

/-- The corner isomorphism sends a dot to the compression of a dot. -/
private theorem cornerNilHeckeEquiv_symm_x (r : Fin n) :
    (cornerNilHeckeEquiv P n c).symm (NilHeckeAlgebra.x r) =
      (isIdempotentElem_e P n fun _ => c).compressAlgHom k (isMulCentral_e_const P n c) (y r) :=
  Subtype.ext (by rw [val_cornerNilHeckeEquiv_symm_x, IsIdempotentElem.val_compressAlgHom])

/-- The corner isomorphism sends a divided difference to the compression of a negative
crossing. -/
private theorem cornerNilHeckeEquiv_symm_d (r : Fin (n - 1)) :
    (cornerNilHeckeEquiv P n c).symm (NilHeckeAlgebra.d r) =
      (isIdempotentElem_e P n fun _ => c).compressAlgHom k (isMulCentral_e_const P n c)
        (-psi r) :=
  Subtype.ext (by
    rw [val_cornerNilHeckeEquiv_symm_d, IsIdempotentElem.val_compressAlgHom, mul_neg])

/-- **The explicit divided-power idempotent.** For every reduced word `ω` of the longest
permutation, `e(c^(n)) = (-1)^(n choose 2) y₁^(n-1) y₂^(n-2) ⋯ yₙ₋₁ ψ_ω e(cⁿ)`, the dots being
the descending staircase monomial. -/
theorem dividedPowerIdempotent_eq (ω : List (Fin (n - 1)))
    (hω : (permCoxeterSystem n).IsReduced ω)
    (hw : (permCoxeterSystem n).wordProd ω = Fin.revPerm) :
    dividedPowerIdempotent P n c =
      (-1) ^ n.choose 2 * (orderedProdEval y (∏ i : Fin n, X i ^ (n - (i.val + 1)) :
        MvPolynomial (Fin n) k) * (ω.map psi).prod * e fun _ => c) := by
  set φ := (isIdempotentElem_e P n fun _ => c).compressAlgHom k (isMulCentral_e_const P n c)
  have hlen : ω.length = n.choose 2 := by
    rw [← permCoxeterSystem_length_revPerm, ← hw, hω.eq]
  -- The staircase monomial in the nilHecke dots is its ordered evaluation.
  have hpoly (p : MvPolynomial (Fin n) k) :
      NilHeckeAlgebra.polynomialMap k n p = orderedProdEval NilHeckeAlgebra.x p := by
    conv_lhs => rw [← aeval_X_left_apply p, ← orderedProdEval_eq_aeval,
      AlgHom.map_orderedProdEval]
    simp only [Function.comp_def, NilHeckeAlgebra.polynomialMap_X]
  have hprod : ((ω.map NilHeckeAlgebra.d).map (cornerNilHeckeEquiv P n c).symm) =
      ((ω.map (psi (P := P))).map Neg.neg).map φ := by
    simp only [List.map_map, Function.comp_def, cornerNilHeckeEquiv_symm_d, φ]
  rw [dividedPowerIdempotent_def, NilHeckeAlgebra.dividedPowerIdempotent_def,
    ← hw, NilHeckeAlgebra.dPerm_wordProd ω hω, hpoly, map_mul, map_list_prod, hprod,
    ← map_list_prod, ← AlgEquiv.toAlgHom_apply, AlgHom.map_orderedProdEval]
  have hx : (cornerNilHeckeEquiv P n c).symm.toAlgHom ∘ NilHeckeAlgebra.x = φ ∘ y (P := P) :=
    funext fun r => cornerNilHeckeEquiv_symm_x P n c r
  rw [hx, ← AlgHom.map_orderedProdEval, ← map_mul, IsIdempotentElem.val_compressAlgHom,
    List.prod_map_neg, List.length_map, hlen, ((isMulCentral_e_const P n c).comm _).eq,
    ((Commute.neg_one_left _).pow_left _).symm.left_comm, mul_assoc]

/-- On two strands, `e(c^(2)) = -y₁ψ₁e(cc)`. -/
theorem dividedPowerIdempotent_two :
    dividedPowerIdempotent P 2 c = -(y 0 * psi 0 * e fun _ => c) := by
  have hc := isMulCentral_e_const P 2 c
  rw [dividedPowerIdempotent_def, NilHeckeAlgebra.dividedPowerIdempotent_two, map_mul,
    IsIdempotentElem.Corner.val_mul, val_cornerNilHeckeEquiv_symm_x,
    val_cornerNilHeckeEquiv_symm_d, mul_neg, (hc.comm (y 0)).eq, mul_assoc (y 0),
    ← mul_assoc (e _), (isIdempotentElem_e P 2 _).eq, (hc.comm (psi 0)).eq, mul_assoc]

/-- **`P(cⁿ) ≅ P(c^(n))^(⊕ n!)`.** The left ideal `Rₙ e(cⁿ)` is a direct sum of `n!` copies of
the divided-power projective `Rₙ e(c^(n))`, indexed by the Artin exponents. This holds over every
commutative ring and for all parameters, as ungraded left `Rₙ`-modules. -/
theorem nonempty_linearEquiv_pi_span_dividedPowerIdempotent :
    Nonempty ((Ideal.span {e (P := P) fun _ : Fin n => c} : Ideal (QuiverHeckeAlgebra P n)) ≃ₗ[
      QuiverHeckeAlgebra P n] (ArtinExponent n →
        (Ideal.span {dividedPowerIdempotent P n c} : Ideal (QuiverHeckeAlgebra P n)))) := by
  -- The decomposition of the regular nilHecke module, read as elements of `NHₙ`.
  obtain ⟨g, t, hg, -, htg, hgt⟩ := exists_mul_eq_ite_and_sum_mul_eq_of_linearEquiv
    IsIdempotentElem.one (NilHeckeAlgebra.isIdempotentElem_dividedPowerIdempotent k n)
    (((LinearEquiv.ofEq _ _ Ideal.span_singleton_one).trans Submodule.topEquiv).trans
      (NilHeckeAlgebra.regularModuleEquivDividedPower k n))
  -- Transport them into the corner `e(cⁿ) Rₙ e(cⁿ)`.
  have hval (z w : NilHeckeAlgebra k n) : ((cornerNilHeckeEquiv P n c).symm (z * w)).val =
      ((cornerNilHeckeEquiv P n c).symm z).val * ((cornerNilHeckeEquiv P n c).symm w).val := by
    rw [map_mul, IsIdempotentElem.Corner.val_mul]
  refine ⟨piSpanSingletonLinearEquiv (g := fun a => ((cornerNilHeckeEquiv P n c).symm (g a)).val)
    (t := fun a => ((cornerNilHeckeEquiv P n c).symm (t a)).val) (fun a => ?_) (fun a b => ?_) ?_
    (fun a => IsIdempotentElem.corner_val_mul _ _)
    (isIdempotentElem_dividedPowerIdempotent P n c)⟩
  · rw [dividedPowerIdempotent_def, ← hval, hg]
  · rw [← hval, htg]
    split_ifs
    · exact (dividedPowerIdempotent_def P n c).symm
    · rw [map_zero, IsIdempotentElem.Corner.val_zero]
  · have h := congrArg (fun z => (isIdempotentElem_e P n fun _ => c).cornerValLinearMap (R := k)
      ((cornerNilHeckeEquiv P n c).symm z)) hgt
    simpa only [map_sum, hval, IsIdempotentElem.cornerValLinearMap_apply, map_one,
      IsIdempotentElem.Corner.val_one] using h

end TauCeti.KLR.QuiverHeckeAlgebra
