/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Content.Basic
public import TauCeti.RepresentationTheory.KLR.Scalars
public import TauCeti.RepresentationTheory.KLR.Spanning
public import TauCeti.RingTheory.MvPolynomial.Symmetric.ArtinBasis
public import TauCeti.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

/-!
# Quiver Hecke algebras are finite over their central symmetric polynomials

The symmetric polynomials in the dots are central in the finite-colour quiver Hecke algebra
`Rₙ`, which is therefore an algebra over `Λₙ = k[y₁, …, yₙ]^(Sₙ)`. This file shows that `Rₙ` is a
finite `Λₙ`-module, and hence a finite module over the larger central subalgebra of invariant
polynomial families, the product of the rings `Z(ν)` over all contents `ν`.

When `k` is Noetherian, so is `Λₙ`, being a polynomial ring in the elementary symmetric
polynomials. Since `Λₙ` is central, left and right ideals of `Rₙ` are `Λₙ`-submodules, so `Rₙ`
is left and right Noetherian, and so is each fixed-content algebra `R(ν) = e(ν) Rₙ e(ν)`, a
quotient of `Rₙ` by a central idempotent.

The proof uses only the spanning half of the basis theorem: the elements `ψ_(ω w) p(y) e(i)`, for
`ω w` a fixed reduced expression of a permutation `w`, span `Rₙ`, and polynomials are finite over
symmetric polynomials. No polynomial representation, field or homogeneity assumption is used,
so the results hold over every commutative ring and for all parameters.

## Main results

* `TauCeti.KLR.QuiverHeckeAlgebra.instFiniteSymmetricSubalgebra`: `Rₙ` is a finite module over
  the symmetric polynomials in the dots.
* `TauCeti.KLR.QuiverHeckeAlgebra.instFiniteInvariantPolynomialFamilies`: `Rₙ` is a finite
  module over the invariant polynomial families.
* `TauCeti.KLR.QuiverHeckeAlgebra.instIsNoetherianRing` and
  `TauCeti.KLR.QuiverHeckeAlgebra.instIsNoetherianRingMulOpposite`: over a Noetherian ring,
  `Rₙ` is left and right Noetherian; the same holds for every fixed-content algebra.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2, for the central symmetric
  polynomials and the finiteness of the algebra over its centre.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.3.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

open _root_.MvPolynomial

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ}

/-- Evaluation at the dots, as a linear map over the symmetric polynomials. -/
private def dotEval :
    MvPolynomial (Fin n) k →ₗ[symmetricSubalgebra (Fin n) k] QuiverHeckeAlgebra P n where
  toFun := orderedProdEval y
  map_add' := map_add _
  map_smul' c p := by
    rw [Subalgebra.smul_def, smul_eq_mul, orderedProdEval_y_mul, RingHom.id_apply,
      Algebra.smul_def, algebraMap_symmetricSubalgebra_apply]

/-- The map `p ↦ ψ_ω p(y) e(i)`, linear over the symmetric polynomials. -/
private def crossingDotMap (ω : List (Fin (n - 1))) (i : Fin n → I) :
    MvPolynomial (Fin n) k →ₗ[symmetricSubalgebra (Fin n) k] QuiverHeckeAlgebra P n :=
  (LinearMap.mulRight _ (e i)).comp
    ((LinearMap.mulLeft _ ((ω.map psi).prod)).comp (dotEval (P := P)))

private theorem iSup_range_crossingDotMap_eq_top
    (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ w, (permCoxeterSystem n).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem n).wordProd (ω w) = w) :
    (⨆ (w : Equiv.Perm (Fin n)) (i : Fin n → I),
      (crossingDotMap (P := P) (ω w) i).range) = ⊤ := by
  let S := ⨆ (w : Equiv.Perm (Fin n)) (i : Fin n → I), (crossingDotMap (P := P) (ω w) i).range
  rw [Submodule.eq_top_iff']
  intro a
  have hmem : a ∈ Submodule.span k (Set.range fun x :
      Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × (Fin n → I) =>
      ((ω x.1).map (psi (P := P))).prod * orderedProdEval (y (P := P)) (monomial x.2.1 (1 : k)) *
        e x.2.2) :=
    span_psi_mul_monomial_mul_e_eq_top (P := P) ω hω hprod ▸ Submodule.mem_top
  induction hmem using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨⟨w, d, i⟩, rfl⟩ := ha
    exact Submodule.mem_iSup_of_mem w (Submodule.mem_iSup_of_mem i
      ⟨monomial d 1, by simp [crossingDotMap, dotEval, mul_assoc]⟩)
  | zero => exact S.zero_mem
  | add a b _ _ ha hb => exact S.add_mem ha hb
  | smul r a _ ha => exact S.smul_of_tower_mem r ha

variable (P n)

/-- The quiver Hecke algebra is a finite module over the symmetric polynomials in its dots. -/
instance instFiniteSymmetricSubalgebra :
    Module.Finite (symmetricSubalgebra (Fin n) k) (QuiverHeckeAlgebra P n) := by
  classical
  choose ω hω hprod using (permCoxeterSystem n).exists_isReduced
  apply Module.Finite.of_fg_top
  rw [← iSup_range_crossingDotMap_eq_top ω hω (fun w => (hprod w).symm)]
  exact Submodule.fg_iSup _ fun w => Submodule.fg_iSup _ fun i => Submodule.fg_range _

/-- The quiver Hecke algebra is a finite module over the central invariant polynomial
families. -/
instance instFiniteInvariantPolynomialFamilies :
    Module.Finite (invariantPolynomialFamilies I (Fin n) k) (QuiverHeckeAlgebra P n) :=
  .of_restrictScalars_finite (symmetricSubalgebra (Fin n) k) _ _

/-- Over a Noetherian ring, the quiver Hecke algebra is left Noetherian. -/
instance instIsNoetherianRing [IsNoetherianRing k] : IsNoetherianRing (QuiverHeckeAlgebra P n) :=
  .of_finite (symmetricSubalgebra (Fin n) k) _

/-- Over a Noetherian ring, the quiver Hecke algebra is right Noetherian. -/
instance instIsNoetherianRingMulOpposite [IsNoetherianRing k] :
    IsNoetherianRing (QuiverHeckeAlgebra P n)ᵐᵒᵖ :=
  .of_finite (symmetricSubalgebra (Fin n) k) _

variable {P n}

/-- Over a Noetherian ring, each fixed-content quiver Hecke algebra is left Noetherian. -/
instance [IsNoetherianRing k] (ν : I →₀ ℕ) :
    IsNoetherianRing (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner :=
  isNoetherianRing_of_surjective _ _
    ((isIdempotentElem_contentIdempotent ν).compressAlgHom k
      (isMulCentral_contentIdempotent ν)).toRingHom
    (IsIdempotentElem.compressAlgHom_surjective _ _ _)

/-- Over a Noetherian ring, each fixed-content quiver Hecke algebra is right Noetherian. -/
instance [IsNoetherianRing k] (ν : I →₀ ℕ) :
    IsNoetherianRing (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Cornerᵐᵒᵖ :=
  isNoetherianRing_of_surjective _ _
    (RingHom.op ((isIdempotentElem_contentIdempotent ν).compressAlgHom k
      (isMulCentral_contentIdempotent ν)).toRingHom)
    fun x => by
      obtain ⟨a, ha⟩ := IsIdempotentElem.compressAlgHom_surjective _ k
        (isMulCentral_contentIdempotent ν) x.unop
      exact ⟨MulOpposite.op a, congrArg MulOpposite.op ha⟩

end TauCeti.KLR.QuiverHeckeAlgebra
