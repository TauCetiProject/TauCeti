/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.SatakeParameter.SplitAlgebra
public import TauCeti.RepresentationTheory.Langlands.TwistString.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Group.Hom.Lift
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.LinearAlgebra.Matrix.Charpoly.Semisimple
import TauCeti.LinearAlgebra.Matrix.Charpoly.Smul
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Commutator
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.DeterminantCharacter
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Satake parameters of the characters of `GL_n(K)`

Let `R` be a discrete valuation ring with finite residue field of cardinality `q` and with fraction
field `K`. For a character `χ` of `Kˣ`, the one-dimensional representation `χ ∘ det` of
`GL_{n + 1}(K)` has a Satake parameter exactly if `χ` is trivial on `Rˣ`, and the eigenvalues of the
parameter are then

  `χ(ϖ) q^{n / 2 - j}`, `0 ≤ j ≤ n`.

Every character of `GL_{n + 1}(K)` is of this form, so the parameters of a one-dimensional
representation always have eigenvalues `c q^{n / 2 - j}` for some `c`. The same holds for the unit
group of an algebra isomorphic to `M_{n + 1}(K)`.

## Main results

* `Representation.hasSatakeParameter_ofLinearCharacter_comp_det_iff`: the Satake parameters of
  `χ ∘ det`.
* `Representation.HasSatakeParameter.exists_roots_charpoly_eq`,
  `Representation.HasSplitSatakeParameter.exists_roots_charpoly_eq`: the shape of the parameters of
  a one-dimensional representation of `GL_{n + 1}(K)`, or of `Aˣ` for a split algebra `A`.
-/

public section

open HeckeRing.GLn IsLocalRing Matrix Polynomial TauCeti TauCeti.Langlands

namespace Representation

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Finite (ResidueField R)] [Field K] [Algebra R K] [IsFractionRing R K] {n : ℕ}
  {t : GL (Fin (n + 1)) ℂ}

/-- If `χ ∘ det` has the Satake parameter `t`, then the eigenvalues of `t` are
`χ(ϖ) q ^ (n / 2 - j)`. -/
private theorem roots_charpoly_eq_of_hasSatakeParameter {χ : Kˣ →* ℂˣ} {ϖ : R} {π : Kˣ}
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (h : (ofLinearCharacter
      (χ.comp (GeneralLinearGroup.det (n := Fin (n + 1))))).HasSatakeParameter R t) :
    t.val.charpoly.roots =
      (twistString n).map fun k ↦ (χ π : ℂ) * (√(Nat.card (ResidueField R)) : ℂ) ^ k := by
  have hq : (√(Nat.card (ResidueField R)) : ℂ) ≠ 0 :=
    Complex.ofReal_sqrt_ne_zero (Nat.cast_pos.2 Nat.card_pos)
  have hker := exists_hasSatakeParameter_ofLinearCharacter_iff.1 ⟨t, h⟩
  obtain ⟨-, θ, hθ, hP⟩ := (hasSatakeParameter_iff hϖ hπ).1 h
  rw [hθ.glnHeckePolynomial_det hker hϖ hπ, Nat.add_sub_cancel, charpoly_smul_eq_scaleRoots] at hP
  -- compare the roots of both sides, which are those of `t` multiplied by `√q ^ n`
  have hroots := congrArg Polynomial.roots hP
  rw [roots_scaleRoots _ (pow_ne_zero n hq).isUnit, roots_prod_X_sub_C_map] at hroots
  have key := congrArg (Multiset.map fun z ↦ (χ π : ℂ) * z) (map_pow_mul_zpow_twistString hq n)
  simp only [Multiset.map_map, Function.comp_def, mul_left_comm (χ π : ℂ),
    Complex.sq_ofReal_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast] at key
  refine Multiset.map_injective (mul_right_injective₀ (pow_ne_zero n hq)) (hroots.symm.trans ?_)
  rw [Finset.range_val, ← key, Multiset.map_map]
  -- the two sides differ by the evaluation of a composite
  rfl

/-- **The Satake parameters of `χ ∘ det`.** For a character `χ` of `Kˣ`, the representation
`χ ∘ det` of `GL_{n + 1}(K)` has the Satake parameter `t` exactly if it is trivial on
`GL_{n + 1}(R)`, that is, `χ` is trivial on `Rˣ` (`HeckeRing.GLn.integralGL_le_ker_comp_det_iff`),
and `t` is semisimple with eigenvalues `χ(ϖ) q ^ (n / 2 - j)`, for `0 ≤ j ≤ n` and any uniformizer
`ϖ`. -/
theorem hasSatakeParameter_ofLinearCharacter_comp_det_iff {χ : Kˣ →* ℂˣ} {ϖ : R} {π : Kˣ}
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) :
    (ofLinearCharacter
        (χ.comp (GeneralLinearGroup.det (n := Fin (n + 1))))).HasSatakeParameter R t ↔
      integralGL R K (Fin (n + 1)) ≤ (χ.comp GeneralLinearGroup.det).ker ∧
        Module.End.IsSemisimple t.val.mulVecLin ∧ t.val.charpoly.roots =
          (twistString n).map fun k ↦ (χ π : ℂ) * (√(Nat.card (ResidueField R)) : ℂ) ^ k := by
  rw [← exists_hasSatakeParameter_ofLinearCharacter_iff]
  refine ⟨fun h ↦ ⟨⟨t, h⟩, h.isSemisimple, roots_charpoly_eq_of_hasSatakeParameter hϖ hπ h⟩,
    fun ⟨⟨s, hs⟩, ht, hroots⟩ ↦ ?_⟩
  refine hs.congr_isConj ((GeneralLinearGroup.isConj_iff_charpoly_eq_of_isSemisimple s
    hs.isSemisimple ht).2 ?_)
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (charpoly_monic s.val),
    (IsAlgClosed.splits _).eq_prod_roots_of_monic (charpoly_monic t.val), hroots,
    roots_charpoly_eq_of_hasSatakeParameter hϖ hπ hs]

/-- **The Satake parameters of a character of `GL_{n + 1}(K)`** have eigenvalues
`c q ^ (n / 2 - j)`, `0 ≤ j ≤ n`, for some number `c`. -/
theorem HasSatakeParameter.exists_roots_charpoly_eq {ψ : GL (Fin (n + 1)) K →* ℂˣ}
    (h : (ofLinearCharacter ψ).HasSatakeParameter R t) :
    ∃ c : ℂ, t.val.charpoly.roots =
      (twistString n).map fun k ↦ c * (√(Nat.card (ResidueField R)) : ℂ) ^ k := by
  obtain ⟨ϖ, π, hϖ, hπ⟩ := IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit R K
  have hπ1 : (π : K) ≠ 1 := fun h1 ↦ hϖ.ne_one <|
    IsFractionRing.injective R K (hπ.trans (h1.trans (map_one _).symm))
  -- the commutator subgroup is the kernel of the determinant, so `ψ` factors through `det`
  obtain ⟨χ, rfl, -⟩ := (MonoidHom.existsUnique_comp_eq_iff_ker_le ψ GeneralLinearGroup.det
    GeneralLinearGroup.det_surjective).2 <| by
      rw [← GeneralLinearGroup.commutator_eq_ker_det π.ne_zero hπ1]
      exact Group.Abelianization.commutator_le_ker ψ
  exact ⟨χ π, roots_charpoly_eq_of_hasSatakeParameter hϖ hπ h⟩

/-- **The Satake parameters of a character of `Aˣ`**, for a `K`-algebra `A` isomorphic to
`M_{n + 1}(K)`, have eigenvalues `c q ^ (n / 2 - j)`, `0 ≤ j ≤ n`, for some number `c`. -/
theorem HasSplitSatakeParameter.exists_roots_charpoly_eq {A : Type*} [Semiring A] [Algebra K A]
    {ψ : Aˣ →* ℂˣ} (h : (ofLinearCharacter ψ).HasSplitSatakeParameter R K t) :
    ∃ c : ℂ, t.val.charpoly.roots =
      (twistString n).map fun k ↦ c * (√(Nat.card (ResidueField R)) : ℂ) ^ k := by
  obtain ⟨e, h⟩ := hasSplitSatakeParameter_iff.1 h
  rw [ofLinearCharacter_comp] at h
  exact h.exists_roots_charpoly_eq

end Representation
