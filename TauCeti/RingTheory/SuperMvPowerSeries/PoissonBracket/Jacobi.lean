/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.SuperMvPowerSeries.PoissonBracket.Basic
import TauCeti.Data.ZMod.Two

/-!
# The Jacobi identity for the graded Poisson bracket

This file proves the graded Jacobi identity for the Poisson bracket
`TauCeti.SuperMvPowerSeries.poissonBracket` of power series in supercommuting variables `p_γ`
over a supercommutative coefficient algebra, when the coefficient derivations `D γ = ∂/∂q_γ`
supercommute: `D γ ∘ D η = (-1) ^ (par γ * par η) • D η ∘ D γ`. In derivation form, for `f` and
`g` of parities `i` and `j`,

`{f, {g, h}} = {{f, g}, h} + (-1) ^ (i * j) {g, {f, h}}`,

so that the Hamiltonian operator `{f, -}` is a graded derivation of the bracket
(`TauCeti.SuperMvPowerSeries.leibniz_poissonBracket`), and in cyclic form
`TauCeti.SuperMvPowerSeries.poissonBracket_jacobi`. For an odd series `h`, this gives
`2 {h, {h, x}} = {{h, h}, x}`
(`TauCeti.SuperMvPowerSeries.two_smul_poissonBracket_poissonBracket`), so that over the rationals
the Hamiltonian operator `{h, -}` of a series with `{h, h} = 0` squares to zero; this is the
algebraic core of the differential of rational symplectic field theory
(Eliashberg–Givental–Hofer, §2.2; Latschev, §2.1).

The commutation hypothesis is needed: the bracket of `p_γ`, `p_η` and a coefficient `a` has
Jacobiator `κ_γ κ_η (D γ (D η a) - (-1) ^ (par γ * par η) D η (D γ a))`.

## Method

The bracket is the graded antisymmetrization of the pairing
`⟨f, g⟩ = ∑_γ κ_γ (∂f/∂p_γ) (∂g/∂q_γ)` (`TauCeti.SuperMvPowerSeries.pqPairing`). The pairing is not
associative, but its associator splits as the difference of a term with the second derivatives
`∂²f/∂p_η ∂p_γ`, graded symmetric in `g` and `h`, and a term with the second derivatives
`∂²h/∂q_γ ∂q_η`, graded symmetric in `f` and `g`; the mixed terms with `∂²g/∂q_γ ∂p_η` agree in
`⟨⟨f, g⟩, h⟩` and `⟨f, ⟨g, h⟩⟩`. A product with this property is Lie-admissible: its graded
commutator satisfies the Jacobi identity. The double sums over pairs of labels are coefficientwise
sums over `Γ × Γ`, which may be reindexed freely
(`TauCeti.SuperMvPowerSeries.coeffwiseSum_comp_equiv`).

## Main results

* `TauCeti.SuperMvPowerSeries.leibniz_poissonBracket`: the Jacobi identity in derivation
  form.
* `TauCeti.SuperMvPowerSeries.poissonBracket_jacobi`: the Jacobi identity in cyclic form.
* `TauCeti.SuperMvPowerSeries.two_smul_poissonBracket_poissonBracket`: for odd `h`,
  `2 • {h, {h, x}} = {{h, h}, x}`.

## References

* Y. Eliashberg, A. Givental and H. Hofer, *Introduction to symplectic field theory*, Geom. Funct.
  Anal. (2000), Special Volume, Part II, 560–673, §2.2.
* J. Latschev, *Remarks on the rational SFT formalism*, arXiv:2212.01814, §2.1.
-/

public section

noncomputable section

namespace TauCeti

namespace SuperMvPowerSeries

variable {Γ : Type*} [LinearOrder Γ] {par : Γ → ZMod 2} {R Q : Type*} [CommSemiring R] [Ring Q]
  [Algebra R Q] {𝒬 : ZMod 2 → Submodule R Q} [GradedAlgebra 𝒬] {κ : Γ → R} {D : Γ → Q →ₗ[R] Q}

/-! ### The associator of the pairing -/

section Associator

variable (κ D) in
/-- The summand of the second-order term
`∑_{η, γ} κ_η κ_γ (∂²x/∂p_η ∂p_γ) (∂y/∂q_γ) (∂z/∂q_η)` of `⟨⟨x, y⟩, z⟩`, for `y` of parity `j`, at
the pair `(η, γ)`. -/
private def hessPSummand (j : ZMod 2)
    (x y z : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)) (p : Γ × Γ) :
    SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q) :=
  (κ p.1 * κ p.2) • (((-1 : ℤˣ) ^ (par p.1 * (j + par p.2))) •
    (pderiv par _ p.1 (pderiv par _ p.2 x) * mapCoeffs par _ (D p.2) y * mapCoeffs par _ (D p.1) z))

variable (κ D) in
/-- The summand of the second-order term
`∑_{γ, η} κ_γ κ_η (∂x/∂p_γ) (∂y/∂p_η) (∂²z/∂q_γ ∂q_η)` of `⟨x, ⟨y, z⟩⟩`, for `y` of parity `j`, at
the pair `(γ, η)`. -/
private def hessQSummand (j : ZMod 2)
    (x y z : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)) (p : Γ × Γ) :
    SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q) :=
  (κ p.1 * κ p.2) • (((-1 : ℤˣ) ^ (par p.1 * (j + par p.2))) •
    (pderiv par _ p.1 x *
      (pderiv par _ p.2 y * mapCoeffs par _ (D p.1) (mapCoeffs par _ (D p.2) z))))

variable (κ D) in
/-- The summand of the mixed term `∑_{γ, η} κ_γ κ_η (∂x/∂p_γ) (∂²y/∂q_γ ∂p_η) (∂z/∂q_η)`,
common to `⟨⟨x, y⟩, z⟩` and `⟨x, ⟨y, z⟩⟩`, at the pair `(γ, η)`. -/
private def mixedSummand (x y z : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q))
    (p : Γ × Γ) : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q) :=
  (κ p.1 * κ p.2) •
    (pderiv par _ p.1 x *
      (mapCoeffs par _ (D p.1) (pderiv par _ p.2 y) * mapCoeffs par _ (D p.2) z))

variable (hD : ∀ a, Function.HasFiniteSupport fun γ => D γ a)
include hD

omit [LinearOrder Γ] in
/-- At each monomial only finitely many labels `η` have `∂z/∂q_η` with a nonzero coefficient. -/
private theorem finite_setOf_coeff_mapCoeffs_ne_zero
    (z : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)) (L : Γ →₀ ℕ) :
    {η : Γ | ∃ _γ : Γ, (mapCoeffs par _ (D η) z).coeff L ≠ 0}.Finite :=
  (hD (z.coeff L)).subset fun _ ⟨_, h⟩ =>
    Function.mem_support.mpr (by simpa only [coeff_mapCoeffs] using h)

private theorem coeffwiseSummable_hessPSummand (j : ZMod 2)
    (x y z : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)) :
    CoeffwiseSummable (hessPSummand κ D j x y z) := by
  refine CoeffwiseSummable.of_rows (fun η => ?_) fun J => ?_
  · simp only [hessPSummand]
    exact ((((coeffwiseSummable_mapCoeffs hD y).mul_left _).mul_right _).smul _).smul _
  · refine (finite_setOf_exists_coeff_mul_ne_zero
      (x := fun p => pderiv par _ p.1 (pderiv par _ p.2 x) * mapCoeffs par _ (D p.2) y)
      (y := fun p => mapCoeffs par _ (D p.1) z) (finite_setOf_coeff_mapCoeffs_ne_zero hD z)
      J).subset fun η ⟨γ, hγ⟩ => ⟨γ, fun h0 => hγ ?_⟩
    simp only [hessPSummand, coeff_smul, h0, smul_zero]

/-- The mixed summands, indexed by `(η, γ)` as they arise in `⟨⟨x, y⟩, z⟩`, are summable. -/
private theorem coeffwiseSummable_mixedSummand_swap
    (x y z : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)) :
    CoeffwiseSummable fun p : Γ × Γ => mixedSummand κ D x y z p.swap := by
  refine CoeffwiseSummable.of_rows (fun η => ?_) fun J => ?_
  · simp only [mixedSummand, Prod.swap_prod_mk]
    exact (((coeffwiseSummable_mapCoeffs hD _).mul_right _).mul_left _).smul _
  · have hfin := finite_setOf_exists_coeff_mul_ne_zero
      (x := fun p : Γ × Γ => mapCoeffs par _ (D p.2) (pderiv par _ p.1 y))
      (y := fun p => mapCoeffs par _ (D p.1) z) (finite_setOf_coeff_mapCoeffs_ne_zero hD z)
    refine (finite_setOf_exists_coeff_mul_ne_zero (x := fun p => pderiv par _ p.2 x)
      (y := fun p => mapCoeffs par _ (D p.2) (pderiv par _ p.1 y) * mapCoeffs par _ (D p.1) z) hfin
      J).subset fun η ⟨γ, hγ⟩ => ⟨γ, fun h0 => hγ ?_⟩
    simp only [mixedSummand, Prod.swap_prod_mk, coeff_smul, h0, smul_zero]

private theorem coeffwiseSummable_mixedSummand
    (x y z : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)) :
    CoeffwiseSummable (mixedSummand κ D x y z) :=
  (coeffwiseSummable_mixedSummand_swap hD x y z).comp_injective Prod.swap_injective

private theorem coeffwiseSummable_hessQSummand (j : ZMod 2)
    (x y z : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)) :
    CoeffwiseSummable (hessQSummand κ D j x y z) := by
  refine CoeffwiseSummable.of_rows (fun γ => ?_) fun J => ?_
  · simp only [hessQSummand]
    exact (((((coeffwiseSummable_mapCoeffs hD z).mapCoeffs (D γ)).mul_left _).mul_left
      _).smul _).smul _
  · -- Only finitely many `γ` have `D γ (D η a) ≠ 0` for some `η`, at each coefficient `a` of `z`.
    have hfin : ∀ L, {γ : Γ | ∃ η : Γ,
        (mapCoeffs par _ (D γ) (mapCoeffs par _ (D η) z)).coeff L ≠ 0}.Finite := fun L =>
      ((hD (z.coeff L)).biUnion fun η _ => hD (D η (z.coeff L))).subset fun γ ⟨η, hη⟩ => by
        simp only [coeff_mapCoeffs] at hη
        refine Set.mem_biUnion (x := η) (fun h => hη ?_) hη
        rw [show D η (z.coeff L) = 0 from h, map_zero]
    have hfin' := finite_setOf_exists_coeff_mul_ne_zero
      (x := fun p : Γ × Γ => pderiv par _ p.2 y)
      (y := fun p => mapCoeffs par _ (D p.1) (mapCoeffs par _ (D p.2) z)) hfin
    refine (finite_setOf_exists_coeff_mul_ne_zero (x := fun p => pderiv par _ p.1 x)
      (y := fun p => pderiv par _ p.2 y * mapCoeffs par _ (D p.1) (mapCoeffs par _ (D p.2) z))
      hfin' J).subset fun γ ⟨η, hη⟩ => ⟨η, fun h0 => hη ?_⟩
    simp only [hessQSummand, coeff_smul, h0, smul_zero]

/-- **The pairing with a pairing on the left**: for `y` of parity `j`, `⟨⟨x, y⟩, z⟩` is the mixed
term plus the second-order term in the derivatives of `x` in the variables `p`. -/
private theorem pqPairing_pqPairing_left {j : ZMod 2}
    (x : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q))
    {y : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)} (hy : y ∈ parityPiece par 𝒬 j)
    (hdeg : ∀ γ, LinearMap.IsHomogeneous (D γ) 𝒬 𝒬 (par γ))
    (z : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)) :
    pqPairing par _ κ D hD (pqPairing par _ κ D hD x y) z =
      coeffwiseSum (mixedSummand κ D x y z) + coeffwiseSum (hessPSummand κ D j x y z) := by
  have hs := coeffwiseSummable_pqPairing_summand (κ := κ) hD x y
  -- Expand the `η`-th summand of the outer pairing as a sum over `γ`.
  have key : ∀ η, κ η • (pderiv par _ η (pqPairing par _ κ D hD x y) * mapCoeffs par _ (D η) z) =
      coeffwiseSum fun γ => mixedSummand κ D x y z (γ, η) + hessPSummand κ D j x y z (η, γ) := by
    intro η
    rw [pqPairing_apply, pderiv_coeffwiseSum hs, coeffwiseSum_mul (hs.pderiv η),
      ← coeffwiseSum_smul _ ((hs.pderiv η).mul_right _)]
    congr 1
    funext γ
    rw [map_smul, pderiv_mul_of_mem η _ ((isHomogeneous_mapCoeffs (hdeg γ)).map_mem hy),
      pderiv_mapCoeffs]
    simp only [mixedSummand, hessPSummand, smul_mul_assoc, add_mul, smul_add, smul_smul, mul_assoc,
      mul_comm (κ γ)]
  have h₁ := coeffwiseSummable_mixedSummand_swap (κ := κ) hD x y z
  have h₂ := coeffwiseSummable_hessPSummand (κ := κ) hD j x y z
  -- Reindex the mixed term along `(γ, η) ↦ (η, γ)` and merge the two sums into a double sum.
  rw [pqPairing_apply, funext key,
    ← coeffwiseSum_comp_equiv (Equiv.prodComm Γ Γ) (mixedSummand κ D x y z)]
  simp only [Equiv.prodComm_apply]
  rw [← coeffwiseSum_add h₁ h₂, ← coeffwiseSum_coeffwiseSum (x := fun p =>
    mixedSummand κ D x y z p.swap + hessPSummand κ D j x y z p) (h₁.add h₂)]
  simp only [Prod.swap_prod_mk]

/-- **The pairing with a pairing on the right**: for `y` of parity `j`, `⟨x, ⟨y, z⟩⟩` is the mixed
term plus the second-order term in the derivatives of `z` in the variables `q`. -/
private theorem pqPairing_pqPairing_right {j : ZMod 2}
    (x : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q))
    {y : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)} (hy : y ∈ parityPiece par 𝒬 j)
    (hdeg : ∀ γ, LinearMap.IsHomogeneous (D γ) 𝒬 𝒬 (par γ))
    (hleib : ∀ γ {i : ZMod 2} {a : Q}, a ∈ 𝒬 i → ∀ b : Q,
      D γ (a * b) = D γ a * b + ((-1 : ℤˣ) ^ (par γ * i)) • (a * D γ b))
    (z : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)) :
    pqPairing par _ κ D hD x (pqPairing par _ κ D hD y z) =
      coeffwiseSum (mixedSummand κ D x y z) + coeffwiseSum (hessQSummand κ D j x y z) := by
  have hs := coeffwiseSummable_pqPairing_summand (κ := κ) hD y z
  -- Expand the `γ`-th summand of the outer pairing as a sum over `η`.
  have key : ∀ γ, κ γ • (pderiv par _ γ x * mapCoeffs par _ (D γ) (pqPairing par _ κ D hD y z)) =
      coeffwiseSum fun η => mixedSummand κ D x y z (γ, η) + hessQSummand κ D j x y z (γ, η) := by
    intro γ
    rw [pqPairing_apply, mapCoeffs_coeffwiseSum hs, mul_coeffwiseSum (hs.mapCoeffs _),
      ← coeffwiseSum_smul _ ((hs.mapCoeffs _).mul_left _)]
    congr 1
    funext η
    rw [map_smul, mapCoeffs_mul_of_mem (hdeg γ) (hleib γ) (pderiv_mem_parityPiece η hy)]
    simp only [mixedSummand, hessQSummand, mul_smul_comm, mul_add, smul_add, smul_smul]
  rw [pqPairing_apply, funext key]
  have h₁ := coeffwiseSummable_mixedSummand (κ := κ) hD x y z
  have h₂ := coeffwiseSummable_hessQSummand (κ := κ) hD j x y z
  refine (coeffwiseSum_coeffwiseSum (x := fun p =>
    mixedSummand κ D x y z p + hessQSummand κ D j x y z p) (h₁.add h₂)).trans ?_
  rw [coeffwiseSum_add h₁ h₂]

/-- **The second-order term in `p` is graded symmetric** in `y` and `z`. -/
private theorem coeffwiseSum_hessPSummand_swap
    (h𝒬 : ∀ {i j : ZMod 2} {a b : Q}, a ∈ 𝒬 i → b ∈ 𝒬 j → a * b = ((-1 : ℤˣ) ^ (i * j)) • (b * a))
    (hdeg : ∀ γ, LinearMap.IsHomogeneous (D γ) 𝒬 𝒬 (par γ)) {j k : ZMod 2}
    (x : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q))
    {y z : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)}
    (hy : y ∈ parityPiece par 𝒬 j) (hz : z ∈ parityPiece par 𝒬 k) :
    coeffwiseSum (hessPSummand κ D j x y z) =
      ((-1 : ℤˣ) ^ (j * k)) • coeffwiseSum (hessPSummand κ D k x z y) := by
  rw [← coeffwiseSum_smul _ (coeffwiseSummable_hessPSummand hD k x z y),
    ← coeffwiseSum_comp_equiv (Equiv.prodComm Γ Γ)]
  congr 1
  funext ⟨γ, η⟩
  have hy' := (isHomogeneous_mapCoeffs (hdeg γ)).map_mem hy
  have hz' := (isHomogeneous_mapCoeffs (hdeg η)).map_mem hz
  simp only [hessPSummand, Equiv.prodComm_apply, Prod.swap_prod_mk, mul_assoc]
  rw [pderiv_pderiv_comm γ η x, mul_eq_uzpow_smul_mul h𝒬 hz' hy', smul_comm _ (κ γ * κ η),
    mul_comm (κ γ)]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← uzpow_add]
  congr 2
  have key : ∀ c e j k : ZMod 2,
      e * (j + c) = j * k + (c * (k + e) + ((k + e) * (j + c) + c * e)) := by decide
  rw [key (par γ) (par η) j k]

/-- **The second-order term in `q` is graded symmetric** in `x` and `y` when the coefficient
derivations supercommute. -/
private theorem coeffwiseSum_hessQSummand_swap
    (h𝒬 : ∀ {i j : ZMod 2} {a b : Q}, a ∈ 𝒬 i → b ∈ 𝒬 j → a * b = ((-1 : ℤˣ) ^ (i * j)) • (b * a))
    (hcomm : ∀ γ η a, D γ (D η a) = ((-1 : ℤˣ) ^ (par γ * par η)) • D η (D γ a)) {i j : ZMod 2}
    {x y : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)}
    (hx : x ∈ parityPiece par 𝒬 i) (hy : y ∈ parityPiece par 𝒬 j)
    (z : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)) :
    coeffwiseSum (hessQSummand κ D j x y z) =
      ((-1 : ℤˣ) ^ (i * j)) • coeffwiseSum (hessQSummand κ D i y x z) := by
  rw [← coeffwiseSum_smul _ (coeffwiseSummable_hessQSummand hD i y x z),
    ← coeffwiseSum_comp_equiv (Equiv.prodComm Γ Γ)]
  congr 1
  funext ⟨γ, η⟩
  have hQQ : mapCoeffs par _ (D γ) (mapCoeffs par _ (D η) z) =
      ((-1 : ℤˣ) ^ (par γ * par η)) • mapCoeffs par _ (D η) (mapCoeffs par _ (D γ) z) := by
    ext J
    rw [coeff_smul, coeff_mapCoeffs, coeff_mapCoeffs, coeff_mapCoeffs, coeff_mapCoeffs, hcomm]
  simp only [hessQSummand, Equiv.prodComm_apply, Prod.swap_prod_mk, ← mul_assoc]
  rw [hQQ, mul_eq_uzpow_smul_mul h𝒬 (pderiv_mem_parityPiece γ hy) (pderiv_mem_parityPiece η hx),
    smul_comm _ (κ γ * κ η), mul_comm (κ γ)]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← uzpow_add, mul_assoc]
  congr 2
  have key : ∀ c e i j : ZMod 2,
      e * (j + c) = i * j + (c * (i + e) + (c * e + (j + c) * (i + e))) := by decide
  rw [key (par γ) (par η) i j]

end Associator

/-! ### The Jacobi identity -/

section Jacobi

variable (hD : ∀ a, Function.HasFiniteSupport fun γ => D γ a)
  (h𝒬 : ∀ {i j : ZMod 2} {a b : Q}, a ∈ 𝒬 i → b ∈ 𝒬 j → a * b = ((-1 : ℤˣ) ^ (i * j)) • (b * a))
  (hdeg : ∀ γ, LinearMap.IsHomogeneous (D γ) 𝒬 𝒬 (par γ))
  (hleib : ∀ γ {i : ZMod 2} {a : Q}, a ∈ 𝒬 i → ∀ b : Q,
    D γ (a * b) = D γ a * b + ((-1 : ℤˣ) ^ (par γ * i)) • (a * D γ b))
  (hcomm : ∀ γ η a, D γ (D η a) = ((-1 : ℤˣ) ^ (par γ * par η)) • D η (D γ a))
include hD h𝒬 hdeg hleib hcomm

/-- The Jacobi identity in derivation form for homogeneous series. -/
private theorem leibniz_poissonBracket_of_mem {i j k : ZMod 2}
    {f g h : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)}
    (hf : f ∈ parityPiece par 𝒬 i) (hg : g ∈ parityPiece par 𝒬 j) (hh : h ∈ parityPiece par 𝒬 k) :
    poissonBracket par 𝒬 κ D hD f (poissonBracket par 𝒬 κ D hD g h) =
      poissonBracket par 𝒬 κ D hD (poissonBracket par 𝒬 κ D hD f g) h +
        ((-1 : ℤˣ) ^ (i * j)) •
          poissonBracket par 𝒬 κ D hD g (poissonBracket par 𝒬 κ D hD f h) := by
  -- Expand the brackets into pairings.
  rw [poissonBracket_apply_of_mem hD hf (poissonBracket_mem_parityPiece hD hdeg hg hh),
    poissonBracket_apply_of_mem hD (poissonBracket_mem_parityPiece hD hdeg hf hg) hh,
    poissonBracket_apply_of_mem hD hg (poissonBracket_mem_parityPiece hD hdeg hf hh),
    poissonBracket_apply_of_mem hD hg hh, poissonBracket_apply_of_mem hD hf hg,
    poissonBracket_apply_of_mem hD hf hh]
  simp only [map_sub, map_zsmul_unit, LinearMap.sub_apply, LinearMap.smul_apply]
  -- Split each pairing of a pairing into the mixed term and a second-order term.
  rw [pqPairing_pqPairing_right hD f hg hdeg hleib h,
    pqPairing_pqPairing_right hD f hh hdeg hleib g,
    pqPairing_pqPairing_left hD g hh hdeg f, pqPairing_pqPairing_left hD h hg hdeg f,
    pqPairing_pqPairing_left hD f hg hdeg h, pqPairing_pqPairing_left hD g hf hdeg h,
    pqPairing_pqPairing_right hD h hf hdeg hleib g, pqPairing_pqPairing_right hD h hg hdeg hleib f,
    pqPairing_pqPairing_right hD g hf hdeg hleib h, pqPairing_pqPairing_right hD g hh hdeg hleib f,
    pqPairing_pqPairing_left hD f hh hdeg g, pqPairing_pqPairing_left hD h hf hdeg g]
  -- Bring the second-order terms to a normal form using their graded symmetries.
  rw [coeffwiseSum_hessPSummand_swap hD h𝒬 hdeg g hh hf,
    coeffwiseSum_hessPSummand_swap hD h𝒬 hdeg h hg hf,
    coeffwiseSum_hessPSummand_swap hD h𝒬 hdeg f hh hg,
    coeffwiseSum_hessQSummand_swap hD h𝒬 hcomm hg hf h,
    coeffwiseSum_hessQSummand_swap hD h𝒬 hcomm hh hf g,
    coeffwiseSum_hessQSummand_swap hD h𝒬 hcomm hh hg f]
  -- What remains is a signed identity between twelve atoms, checked parity by parity.
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  rcases i.eq_zero_or_eq_one with rfl | rfl <;> rcases j.eq_zero_or_eq_one with rfl | rfl <;>
    rcases k.eq_zero_or_eq_one with rfl | rfl <;>
    simp only [h11, mul_zero, mul_one, zero_add, add_zero, uzpow_zero, uzpow_one, one_smul,
      Units.neg_smul, smul_sub, smul_add, smul_neg, neg_neg] <;>
    abel

/-- **The Jacobi identity** for the graded Poisson bracket, in derivation form: for `f` and `g` of
parities `i` and `j`, `{f, {g, h}} = {{f, g}, h} + (-1) ^ (i * j) {g, {f, h}}`, so that `{f, -}`
is a graded derivation of the bracket. The coefficients are supercommutative, and the coefficient
derivations `D γ` are derivations of parity `par γ` that supercommute with each other. -/
theorem leibniz_poissonBracket {i j : ZMod 2}
    {f g : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)}
    (hf : f ∈ parityPiece par 𝒬 i) (hg : g ∈ parityPiece par 𝒬 j)
    (h : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)) :
    poissonBracket par 𝒬 κ D hD f (poissonBracket par 𝒬 κ D hD g h) =
      poissonBracket par 𝒬 κ D hD (poissonBracket par 𝒬 κ D hD f g) h +
        ((-1 : ℤˣ) ^ (i * j)) •
          poissonBracket par 𝒬 κ D hD g (poissonBracket par 𝒬 κ D hD f h) := by
  induction h using DirectSum.Decomposition.inductionOn (parityPiece par 𝒬) with
  | zero => simp
  | homogeneous h =>
    exact leibniz_poissonBracket_of_mem hD h𝒬 hdeg hleib hcomm hf hg h.property
  | add h h' ih ih' => simp only [map_add, ih, ih', smul_add]; abel

/-- **The graded Jacobi identity** for the Poisson bracket, in cyclic form: for `f`, `g` and `h` of
parities `i`, `j` and `k`,
`(-1) ^ (i * k) {f, {g, h}} + (-1) ^ (j * i) {g, {h, f}} + (-1) ^ (k * j) {h, {f, g}} = 0`. -/
theorem poissonBracket_jacobi {i j k : ZMod 2}
    {f g h : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)}
    (hf : f ∈ parityPiece par 𝒬 i) (hg : g ∈ parityPiece par 𝒬 j) (hh : h ∈ parityPiece par 𝒬 k) :
    ((-1 : ℤˣ) ^ (i * k)) • poissonBracket par 𝒬 κ D hD f (poissonBracket par 𝒬 κ D hD g h) +
        ((-1 : ℤˣ) ^ (j * i)) • poissonBracket par 𝒬 κ D hD g (poissonBracket par 𝒬 κ D hD h f) +
        ((-1 : ℤˣ) ^ (k * j)) • poissonBracket par 𝒬 κ D hD h (poissonBracket par 𝒬 κ D hD f g) =
      0 := by
  rw [poissonBracket_swap hD hf hh,
    poissonBracket_swap hD (poissonBracket_mem_parityPiece hD hdeg hf hg) hh,
    leibniz_poissonBracket hD h𝒬 hdeg hleib hcomm hf hg]
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  rcases i.eq_zero_or_eq_one with rfl | rfl <;> rcases j.eq_zero_or_eq_one with rfl | rfl <;>
    rcases k.eq_zero_or_eq_one with rfl | rfl <;>
    simp only [h11, map_neg, mul_zero, mul_one, zero_add, add_zero, uzpow_zero, uzpow_one, one_smul,
      Units.neg_smul, smul_add, smul_neg, neg_neg] <;>
    abel

/-- **The square of an odd Hamiltonian operator**: for `h` odd, `2 • {h, {h, x}} = {{h, h}, x}`.
Over the rationals, the operator `{h, -}` of an odd series with `{h, h} = 0` thus squares to
zero. -/
theorem two_smul_poissonBracket_poissonBracket
    {h : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)} (hh : h ∈ parityPiece par 𝒬 1)
    (x : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)) :
    2 • poissonBracket par 𝒬 κ D hD h (poissonBracket par 𝒬 κ D hD h x) =
      poissonBracket par 𝒬 κ D hD (poissonBracket par 𝒬 κ D hD h h) x := by
  have hJ := leibniz_poissonBracket (κ := κ) hD h𝒬 hdeg hleib hcomm hh hh x
  rw [mul_one, uzpow_one, Units.neg_smul, one_smul] at hJ
  rw [two_smul]
  nth_rw 1 [hJ]
  abel

end Jacobi

end SuperMvPowerSeries

end TauCeti
