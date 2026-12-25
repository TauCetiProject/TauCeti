/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.SingleColour.Basic
public import TauCeti.Algebra.NilHecke.DividedPower.Basic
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
`NHₙ eₙ` writes `e(cⁿ)` as a sum of `n!` orthogonal idempotents, each equivalent to `e(c^(n))`
(`TauCeti.KLR.QuiverHeckeAlgebra.exists_mul_eq_ite_and_sum_mul_eq_e`). These elements transport
along every ring homomorphism `φ` out of `Rₙ`, for instance onto the last `n` strands of a larger
quiver Hecke algebra or of a cyclotomic quotient. Hence the left ideal `B φ(e(cⁿ))` is
isomorphic to `n!` copies of `B φ(e(c^(n)))`
(`TauCeti.KLR.QuiverHeckeAlgebra.exists_linearEquiv_pi_span_map_dividedPowerIdempotent`), and for
every `B`-module `M` the piece `φ(e(cⁿ))M` is isomorphic to `n!` copies of `φ(e(c^(n)))M`
(`TauCeti.KLR.QuiverHeckeAlgebra.exists_linearEquiv_pi_smul_top_map_dividedPowerIdempotent`),
compatibly with everything commuting with the image of `φ`. For `φ` the identity the first is the
ungraded statement `P(cⁿ) ≅ P(c^(n))^(⊕ n!)` behind divided powers in the categorification of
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
open scoped Pointwise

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
  rw [IsIdempotentElem, dividedPowerIdempotent_def, ← val_cornerNilHeckeEquiv_symm_mul,
    (NilHeckeAlgebra.isIdempotentElem_dividedPowerIdempotent k n).eq]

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
  have hprod : ((ω.map NilHeckeAlgebra.d).map (cornerNilHeckeEquiv P n c).symm) =
      ((ω.map (psi (P := P))).map Neg.neg).map φ := by
    simp only [List.map_map, Function.comp_def, cornerNilHeckeEquiv_symm_d, φ]
  have hx : (cornerNilHeckeEquiv P n c).symm.toAlgHom ∘ NilHeckeAlgebra.x = φ ∘ y (P := P) :=
    funext fun r => cornerNilHeckeEquiv_symm_x P n c r
  rw [dividedPowerIdempotent_def, NilHeckeAlgebra.dividedPowerIdempotent_def,
    ← hw, NilHeckeAlgebra.dPerm_wordProd ω hω, NilHeckeAlgebra.polynomialMap_eq_orderedProdEval,
    map_mul, map_list_prod, hprod, ← map_list_prod, ← AlgEquiv.toAlgHom_apply,
    AlgHom.map_orderedProdEval, hx, ← AlgHom.map_orderedProdEval, ← map_mul,
    IsIdempotentElem.val_compressAlgHom, List.prod_map_neg, List.length_map, hlen]
  have hc := isMulCentral_e_const P n c
  -- Move `e(cⁿ)` to the right, then the central sign to the front.
  simp only [(hc.comm _).eq, mul_assoc]
  exact ((Commute.neg_one_left _).pow_left _).symm.left_comm _

/-- On two strands, `e(c^(2)) = -y₁ψ₁e(cc)`. -/
theorem dividedPowerIdempotent_two :
    dividedPowerIdempotent P 2 c = -(y 0 * psi 0 * e fun _ => c) := by
  have hc := isMulCentral_e_const P 2 c
  rw [dividedPowerIdempotent_def, NilHeckeAlgebra.dividedPowerIdempotent_two,
    val_cornerNilHeckeEquiv_symm_mul, val_cornerNilHeckeEquiv_symm_x,
    val_cornerNilHeckeEquiv_symm_d]
  simp only [mul_neg, (hc.comm _).eq, mul_assoc, (isIdempotentElem_e P 2 _).eq]

/-- Right multiplication by a crossing kills `e(c^(n))`. -/
@[simp]
theorem dividedPowerIdempotent_mul_psi (r : Fin (n - 1)) :
    dividedPowerIdempotent P n c * psi r = 0 := by
  have h := val_cornerNilHeckeEquiv_symm_mul P n c (NilHeckeAlgebra.dividedPowerIdempotent k n)
    (NilHeckeAlgebra.d r)
  rw [NilHeckeAlgebra.dividedPowerIdempotent_mul_d, map_zero, IsIdempotentElem.Corner.val_zero,
    val_cornerNilHeckeEquiv_symm_d, ← dividedPowerIdempotent_def, mul_neg, ← mul_assoc,
    dividedPowerIdempotent_mul_e] at h
  exact neg_eq_zero.mp h.symm

/-- `e(c^(n))` is a left multiple of every crossing. -/
theorem exists_dividedPowerIdempotent_eq_mul_psi (r : Fin (n - 1)) :
    ∃ w, dividedPowerIdempotent P n c = w * psi r := by
  obtain ⟨w, hw⟩ := NilHeckeAlgebra.exists_dividedPowerIdempotent_eq_mul_d (R := k) (n := n) r
  refine ⟨-(((cornerNilHeckeEquiv P n c).symm w).val * e fun _ => c), ?_⟩
  rw [dividedPowerIdempotent_def, hw, val_cornerNilHeckeEquiv_symm_mul,
    val_cornerNilHeckeEquiv_symm_d, mul_neg, neg_mul, mul_assoc]

/-- **Absorption of the divided-power idempotent.** Along a ring homomorphism `φ` out of `Rₙ`, the
elements absorbing `φ(e(c^(n)))` on the right are those absorbing `φ(e(cⁿ))` and killed by the image
of every crossing. -/
theorem mul_map_dividedPowerIdempotent_eq_self_iff {B F : Type*} [Ring B]
    [FunLike F (QuiverHeckeAlgebra P n) B] [RingHomClass F (QuiverHeckeAlgebra P n) B] (φ : F)
    {x : B} :
    x * φ (dividedPowerIdempotent P n c) = x ↔
      x * φ (e fun _ => c) = x ∧ ∀ r, x * φ (psi r) = 0 := by
  refine ⟨fun h => ⟨?_, fun r => ?_⟩, fun ⟨he, hψ⟩ => ?_⟩
  · rw [← h, mul_assoc, ← map_mul, dividedPowerIdempotent_mul_e]
  · rw [← h, mul_assoc, ← map_mul, dividedPowerIdempotent_mul_psi, map_zero, mul_zero]
  · let Z : NilHeckeAlgebra k n →+ B :=
      (AddMonoidHom.mulLeft x).comp ((φ : QuiverHeckeAlgebra P n →+ B).comp
        (((isIdempotentElem_e P n fun _ => c).cornerValLinearMap (R := k)).toAddMonoidHom.comp
          (cornerNilHeckeEquiv P n c).symm.toLinearMap.toAddMonoidHom))
    have hZ (z) : Z z = x * φ ((cornerNilHeckeEquiv P n c).symm z).val := by simp [Z]
    have h := NilHeckeAlgebra.map_dividedPowerIdempotent_eq_map_one Z fun r a => by
      rw [hZ, val_cornerNilHeckeEquiv_symm_mul, val_cornerNilHeckeEquiv_symm_d, map_mul,
        map_neg, map_mul, neg_mul, mul_neg, ← mul_assoc, ← mul_assoc, he, hψ, zero_mul, neg_zero]
    rw [hZ, hZ, map_one, IsIdempotentElem.Corner.val_one, he, ← dividedPowerIdempotent_def] at h
    exact h

/-- On at most one strand there are no crossings, and `e(c^(n))` is the sequence idempotent. -/
theorem dividedPowerIdempotent_of_le_one (hn : n ≤ 1) :
    dividedPowerIdempotent P n c = e fun _ => c := by
  have h := (mul_map_dividedPowerIdempotent_eq_self_iff P n c (RingHom.id _)
    (x := e fun _ => c)).mpr ⟨(isIdempotentElem_e P n _).eq, fun r => absurd r.isLt (by omega)⟩
  rwa [RingHom.id_apply, e_mul_dividedPowerIdempotent] at h

/-- **Transporting a nilHecke splitting into the corner.** Elements `gₐ ∈ NHₙeₙ` and `tₐ` with
`tₐ g_b = δ_(ab) eₙ` and `∑ₐ gₐ tₐ = 1` are carried by `e(cⁿ) Rₙ e(cⁿ) ≅ NHₙ` to elements of
`Rₙ` with `Gₐ e(c^(n)) = Gₐ`, `Tₐ G_b = δ_(ab) e(c^(n))` and `∑ₐ Gₐ Tₐ = e(cⁿ)`. -/
theorem val_cornerNilHeckeEquiv_symm_mul_eq_ite_and_sum_mul_eq {ι : Type*} [Fintype ι]
    [DecidableEq ι] {g t : ι → NilHeckeAlgebra k n}
    (hg : ∀ a, g a * NilHeckeAlgebra.dividedPowerIdempotent k n = g a)
    (htg : ∀ a b, t a * g b = if a = b then NilHeckeAlgebra.dividedPowerIdempotent k n else 0)
    (hgt : ∑ a, g a * t a = 1) :
    (∀ a, ((cornerNilHeckeEquiv P n c).symm (g a)).val * dividedPowerIdempotent P n c =
      ((cornerNilHeckeEquiv P n c).symm (g a)).val) ∧
    (∀ a b, ((cornerNilHeckeEquiv P n c).symm (t a)).val *
      ((cornerNilHeckeEquiv P n c).symm (g b)).val =
        if a = b then dividedPowerIdempotent P n c else 0) ∧
    ∑ a, ((cornerNilHeckeEquiv P n c).symm (g a)).val *
      ((cornerNilHeckeEquiv P n c).symm (t a)).val = e fun _ => c := by
  refine ⟨fun a => ?_, fun a b => ?_, ?_⟩
  · rw [dividedPowerIdempotent_def, ← val_cornerNilHeckeEquiv_symm_mul, hg]
  · rw [← val_cornerNilHeckeEquiv_symm_mul, htg]
    split_ifs
    · exact (dividedPowerIdempotent_def P n c).symm
    · rw [map_zero, IsIdempotentElem.Corner.val_zero]
  · have h := congrArg (fun z => (isIdempotentElem_e P n fun _ => c).cornerValLinearMap (R := k)
      ((cornerNilHeckeEquiv P n c).symm z)) hgt
    simpa only [map_sum, val_cornerNilHeckeEquiv_symm_mul,
      IsIdempotentElem.cornerValLinearMap_apply, map_one, IsIdempotentElem.Corner.val_one] using h

/-- **The divided-power decomposition of `e(cⁿ)`.** There are elements `gₐ ∈ Rₙ e(c^(n))` and
`tₐ ∈ Rₙ e(cⁿ)`, indexed by the `n!` Artin exponents, with `tₐ g_b = δ_(ab) e(c^(n))` and
`∑ₐ gₐ tₐ = e(cⁿ)`. Thus `e(cⁿ)` is the sum of the `n!` orthogonal idempotents `gₐ tₐ`, each
equivalent to `e(c^(n))`. These are the images of the elements splitting the regular nilHecke
module into `n!` copies of `NHₙ eₙ`. -/
theorem exists_mul_eq_ite_and_sum_mul_eq_e :
    ∃ g t : ArtinExponent n → QuiverHeckeAlgebra P n,
      (∀ a, g a * dividedPowerIdempotent P n c = g a) ∧ (∀ a, t a * e (fun _ => c) = t a) ∧
      (∀ a b, t a * g b = if a = b then dividedPowerIdempotent P n c else 0) ∧
      ∑ a, g a * t a = e fun _ => c := by
  -- The decomposition of the regular nilHecke module, read as elements of `NHₙ`.
  obtain ⟨g, t, hg, -, htg, hgt⟩ := exists_mul_eq_ite_and_sum_mul_eq_of_linearEquiv
    IsIdempotentElem.one (NilHeckeAlgebra.isIdempotentElem_dividedPowerIdempotent k n)
    ((LinearEquiv.ofTop _ Ideal.span_singleton_one).trans
      (NilHeckeAlgebra.regularModuleEquivDividedPower k n))
  -- Transport them into the corner `e(cⁿ) Rₙ e(cⁿ)`.
  obtain ⟨hG, hTG, hGT⟩ := val_cornerNilHeckeEquiv_symm_mul_eq_ite_and_sum_mul_eq P n c hg htg hgt
  exact ⟨_, _, hG, fun a => IsIdempotentElem.corner_val_mul _ _, hTG, hGT⟩

section Map

variable {B F : Type*} [Semiring B] [FunLike F (QuiverHeckeAlgebra P n) B]
  [RingHomClass F (QuiverHeckeAlgebra P n) B] (φ : F)

/-- The splitting elements of `exists_mul_eq_ite_and_sum_mul_eq_e` keep their relations under
every ring homomorphism `φ : Rₙ → B`: `φ(gₐ) ∈ B φ(e(c^(n)))`, `φ(tₐ) ∈ B φ(e(cⁿ))`,
`φ(tₐ) φ(g_b) = δ_(ab) φ(e(c^(n)))` and `∑ₐ φ(gₐ) φ(tₐ) = φ(e(cⁿ))`. -/
theorem exists_map_mul_eq_ite_and_sum_mul_eq_e :
    ∃ g t : ArtinExponent n → QuiverHeckeAlgebra P n,
      (∀ a, φ (g a) * φ (dividedPowerIdempotent P n c) = φ (g a)) ∧
      (∀ a, φ (t a) * φ (e fun _ => c) = φ (t a)) ∧
      (∀ a b, φ (t a) * φ (g b) = if a = b then φ (dividedPowerIdempotent P n c) else 0) ∧
      ∑ a, φ (g a) * φ (t a) = φ (e fun _ => c) := by
  obtain ⟨g, t, hg, ht, htg, hgt⟩ := exists_mul_eq_ite_and_sum_mul_eq_e P n c
  exact ⟨g, t, fun a => by rw [← map_mul, hg], fun a => by rw [← map_mul, ht],
    fun a b => by rw [← map_mul, htg, apply_ite φ, map_zero],
    by simp only [← map_mul, ← map_sum, hgt]⟩

/-- **`P(cⁿ) ≅ P(c^(n))^(⊕ n!)` along a ring homomorphism.** For every ring homomorphism
`φ : Rₙ → B`, the left ideal `B φ(e(cⁿ))` is a direct sum of `n!` copies of `B φ(e(c^(n)))`,
indexed by the Artin exponents. The isomorphism of left `B`-modules commutes with right
multiplication by every element of `B` commuting with the image of `φ`. For `φ` the identity this
is the ungraded statement `P(cⁿ) ≅ P(c^(n))^(⊕ n!)` in `Rₙ`, over every commutative ring and for
all parameters. -/
theorem exists_linearEquiv_pi_span_map_dividedPowerIdempotent :
    ∃ Φ : (Ideal.span {φ (e fun _ => c)} : Ideal B) ≃ₗ[B]
        (ArtinExponent n → (Ideal.span {φ (dividedPowerIdempotent P n c)} : Ideal B)),
      ∀ b : B, (∀ z, Commute b (φ z)) → ∀ (x : (Ideal.span {φ (e fun _ => c)} : Ideal B))
        (hx : (x : B) * b ∈ (Ideal.span {φ (e fun _ => c)} : Ideal B)) (a : ArtinExponent n),
        (Φ ⟨(x : B) * b, hx⟩ a : B) = (Φ x a : B) * b := by
  obtain ⟨g, t, hg, ht, htg, hgt⟩ := exists_map_mul_eq_ite_and_sum_mul_eq_e P n c φ
  refine ⟨piSpanSingletonLinearEquiv (g := fun a => φ (g a)) (t := fun a => φ (t a))
    hg htg hgt ht ((isIdempotentElem_dividedPowerIdempotent P n c).map φ), fun b hb x hx a => ?_⟩
  simp only [coe_piSpanSingletonLinearEquiv_apply, mul_assoc, (hb (g a)).eq]

/-- **`e(cⁿ)M ≅ (e(c^(n))M)^(n!)` along a ring homomorphism.** For every ring homomorphism
`φ : Rₙ → B` and every left `B`-module `M`, the piece `φ(e(cⁿ)) M` is isomorphic to `n!` copies
of the piece `φ(e(c^(n))) M`, indexed by the Artin exponents. The isomorphism is linear over every
ring `S` acting on `M` compatibly with `B`, and it commutes with the action of every element of
`B` commuting with the image of `φ`. The splitting elements are chosen once for all modules;
the forward map is the action of `φ(tₐ)` and the inverse is the sum of the actions of
`φ(gₐ)`. In particular these formulas commute with every `B`-linear map. -/
theorem exists_linearEquiv_pi_smul_top_map_dividedPowerIdempotent :
    ∃ g t : ArtinExponent n → QuiverHeckeAlgebra P n,
      ∀ (S M : Type*) [Semiring S] [AddCommMonoid M] [Module B M] [Module S M]
        [SMulCommClass B S M], ∃ Φ : ↥(φ (e fun _ => c) • (⊤ : Submodule S M)) ≃ₗ[S]
        (ArtinExponent n → ↥(φ (dividedPowerIdempotent P n c) • (⊤ : Submodule S M))),
      (∀ (x : ↥(φ (e fun _ => c) • (⊤ : Submodule S M))) (a : ArtinExponent n),
        (Φ x a : M) = φ (t a) • (x : M)) ∧
      (∀ x, (Φ.symm x : M) = ∑ a, φ (g a) • (x a : M)) ∧
      ∀ b : B, (∀ z, Commute b (φ z)) → ∀ (x : ↥(φ (e fun _ => c) • (⊤ : Submodule S M)))
        (hx : b • (x : M) ∈ φ (e fun _ => c) • (⊤ : Submodule S M)) (a : ArtinExponent n),
        (Φ ⟨b • (x : M), hx⟩ a : M) = b • (Φ x a : M) := by
  obtain ⟨g, t, hg, ht, htg, hgt⟩ := exists_map_mul_eq_ite_and_sum_mul_eq_e P n c φ
  refine ⟨g, t, ?_⟩
  intro S M _ _ _ _ _
  refine ⟨smulTopPiLinearEquiv (g := fun a => φ (g a)) (t := fun a => φ (t a))
    hg htg hgt ht ((isIdempotentElem_dividedPowerIdempotent P n c).map φ),
    (fun x a => coe_smulTopPiLinearEquiv_apply ..),
    (fun x => coe_smulTopPiLinearEquiv_symm_apply ..), fun b hb x hx a => ?_⟩
  simp only [coe_smulTopPiLinearEquiv_apply, smul_smul, (hb (t a)).eq]

end Map

end TauCeti.KLR.QuiverHeckeAlgebra
