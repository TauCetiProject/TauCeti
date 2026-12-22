/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.SuperMvPowerSeries.MapCoeffs
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Data.ZMod.Two

/-!
# The graded Poisson bracket of power series in supercommuting variables

Let `Q` be a parity-graded algebra of coefficients, let the variables `p_γ` pass coefficients
through its grade involution, and let `D γ : Q → Q`, for each label `γ`, be a linear map of the
coefficients, thought of as the left partial derivative `∂/∂q_γ` in a variable `q_γ` of the
coefficients. Given weights `κ γ` in the base ring, this file constructs the graded Poisson bracket
of rational symplectic field theory on the power series ring `SuperMvPowerSeries par σ`,

`{f, g} = ∑_γ κ_γ ((∂f/∂p_γ) (∂g/∂q_γ) - (-1) ^ (|f| |g|) (∂g/∂p_γ) (∂f/∂q_γ))`

for `f` and `g` of parities `|f|` and `|g|`, where `∂/∂p_γ` is the right partial derivative
`TauCeti.SuperMvPowerSeries.pderiv` and `∂/∂q_γ` is the coefficientwise map
`TauCeti.SuperMvPowerSeries.mapCoeffs (D γ)`.

The sum over all labels is a coefficientwise sum (`TauCeti.SuperMvPowerSeries.coeffwiseSum`). It is
finite at each monomial as soon as every coefficient `a` has only finitely many nonzero derivatives
`D γ a`: the coefficient at `p^J` of `(∂f/∂p_γ) (∂g/∂q_γ)` only involves the derivatives of the
coefficients of `g` below `J`. The coefficients are not completed in the variables `q_γ`, and the
labels may be infinite in number.

The first summand is the pairing `TauCeti.SuperMvPowerSeries.pqPairing`,
`⟨f, g⟩ = ∑_γ κ_γ (∂f/∂p_γ) (∂g/∂q_γ)`, and the bracket
`TauCeti.SuperMvPowerSeries.poissonBracket` is its graded antisymmetrization, extended bilinearly
through the parity decomposition of `g` (`TauCeti.SuperMvPowerSeries.poissonBracket_apply_of_mem`).
When the `D γ` are derivations of parity `par γ` of a supercommutative coefficient algebra, the
bracket is

* graded antisymmetric (`TauCeti.SuperMvPowerSeries.poissonBracket_swap`) and even
  (`TauCeti.SuperMvPowerSeries.poissonBracket_mem_parityPiece`);
* a graded derivation in each argument
  (`TauCeti.SuperMvPowerSeries.poissonBracket_mul_right`,
  `TauCeti.SuperMvPowerSeries.poissonBracket_mul_left`);
* given on the generators by `{p_γ, g} = κ_γ ∂g/∂q_γ`
  (`TauCeti.SuperMvPowerSeries.poissonBracket_X_left`), so that `{p_γ, p_η} = 0`,
  `{p_γ, a} = κ_γ D_γ(a)` and `{a, b} = 0` for coefficients `a` and `b`.

In rational symplectic field theory, `Γ` is the set of good Reeb orbits, `κ_γ` their covering
multiplicities, `Q` the free supercommutative algebra on the variables `q_γ` and `D γ` the partial
derivative `∂/∂q_γ`, so that `{p_γ, q_η} = δ_γη κ_γ` (Eliashberg–Givental–Hofer, §2.2;
Latschev, §2.1).

## Main definitions

* `TauCeti.SuperMvPowerSeries.pqPairing par σ κ D hD`: the bilinear pairing
  `⟨f, g⟩ = ∑_γ κ_γ (∂f/∂p_γ) (∂g/∂q_γ)`.
* `TauCeti.SuperMvPowerSeries.poissonBracket par 𝒬 κ D hD`: the graded Poisson bracket.

## Main results

* `TauCeti.SuperMvPowerSeries.poissonBracket_apply_of_mem`: the bracket of homogeneous series.
* `TauCeti.SuperMvPowerSeries.poissonBracket_swap`: graded antisymmetry.
* `TauCeti.SuperMvPowerSeries.poissonBracket_X_left`,
  `TauCeti.SuperMvPowerSeries.poissonBracket_X_C`, `TauCeti.SuperMvPowerSeries.poissonBracket_X_X`,
  `TauCeti.SuperMvPowerSeries.poissonBracket_C_C`:
  the bracket on the generators.
* `TauCeti.SuperMvPowerSeries.poissonBracket_mul_right`,
  `TauCeti.SuperMvPowerSeries.poissonBracket_mul_left`: the graded Leibniz rules.

## References

* Y. Eliashberg, A. Givental and H. Hofer, *Introduction to symplectic field theory*, Geom. Funct.
  Anal. (2000), Special Volume, Part II, 560–673, §2.2.
* J. Latschev, *Remarks on the rational SFT formalism*, arXiv:2212.01814, §2.1.
-/

public section

noncomputable section

open Function

namespace TauCeti

namespace SuperMvPowerSeries

variable {Γ : Type*} [LinearOrder Γ] {par : Γ → ZMod 2} {R Q : Type*} [CommSemiring R] [Ring Q]
  [Algebra R Q]

/-! ### The pairing `⟨f, g⟩ = ∑_γ κ_γ (∂f/∂p_γ) (∂g/∂q_γ)` -/

section Pairing

variable {σ : Q →ₐ[R] Q} {κ : Γ → R} {D : Γ → Q →ₗ[R] Q}

/-- The summands of the pairing form a coefficientwise summable family. -/
private theorem coeffwiseSummable_pqPairing_summand (hD : ∀ a, HasFiniteSupport fun γ => D γ a)
    (f g : SuperMvPowerSeries par σ) :
    CoeffwiseSummable fun γ => κ γ • (pderiv par σ γ f * mapCoeffs par σ (D γ) g) :=
  ((coeffwiseSummable_mapCoeffs hD g).mul_left _).smul κ

variable (par σ κ D) in
/-- The **pairing** `⟨f, g⟩ = ∑_γ κ_γ (∂f/∂p_γ) (∂g/∂q_γ)` of the right derivatives in the
variables `p_γ` of `f` with the coefficientwise maps `D γ` of `g`, a coefficientwise sum over all
labels. It is finite at each monomial since every coefficient has only finitely many nonzero images
`D γ a`. -/
def pqPairing (hD : ∀ a, HasFiniteSupport fun γ => D γ a) :
    SuperMvPowerSeries par σ →ₗ[R] SuperMvPowerSeries par σ →ₗ[R] SuperMvPowerSeries par σ :=
  LinearMap.mk₂ R
    (fun f g => coeffwiseSum fun γ => κ γ • (pderiv par σ γ f * mapCoeffs par σ (D γ) g))
    (fun f f' g => by
      simp only [map_add, add_mul, smul_add]
      exact coeffwiseSum_add (coeffwiseSummable_pqPairing_summand hD f g)
        (coeffwiseSummable_pqPairing_summand hD f' g))
    (fun r f g => by
      simp only [map_smul, smul_mul_assoc, smul_comm (κ _) r]
      exact coeffwiseSum_smul r (coeffwiseSummable_pqPairing_summand hD f g))
    (fun f g g' => by
      simp only [map_add, mul_add, smul_add]
      exact coeffwiseSum_add (coeffwiseSummable_pqPairing_summand hD f g)
        (coeffwiseSummable_pqPairing_summand hD f g'))
    (fun r f g => by
      simp only [map_smul, mul_smul_comm, smul_comm (κ _) r]
      exact coeffwiseSum_smul r (coeffwiseSummable_pqPairing_summand hD f g))

variable (hD : ∀ a, HasFiniteSupport fun γ => D γ a)

theorem pqPairing_apply (f g : SuperMvPowerSeries par σ) :
    pqPairing par σ κ D hD f g =
      coeffwiseSum fun γ => κ γ • (pderiv par σ γ f * mapCoeffs par σ (D γ) g) :=
  (rfl)

/-- `⟨p_γ, g⟩ = κ_γ ∂g/∂q_γ`. -/
@[simp]
theorem pqPairing_X_left (γ : Γ) (g : SuperMvPowerSeries par σ) :
    pqPairing par σ κ D hD (X par σ γ) g = κ γ • mapCoeffs par σ (D γ) g := by
  rw [pqPairing_apply, coeffwiseSum_eq_single γ fun η hη => by
    rw [pderiv_X_of_ne hη.symm, zero_mul, smul_zero], pderiv_X_self, one_mul]

/-- A coefficient pairs trivially with everything: `⟨a, g⟩ = 0`. -/
@[simp]
theorem pqPairing_C_left (a : Q) (g : SuperMvPowerSeries par σ) :
    pqPairing par σ κ D hD (C par σ a) g = 0 := by
  simp [pqPairing_apply]

/-- `⟨f, p_η⟩ = 0` when the `D γ` annihilate `1`, as derivations do. -/
theorem pqPairing_X_right (hD1 : ∀ γ, D γ 1 = 0) (f : SuperMvPowerSeries par σ) (η : Γ) :
    pqPairing par σ κ D hD f (X par σ η) = 0 := by
  simp [pqPairing_apply, mapCoeffs_X (hD1 _)]

end Pairing

/-! ### The parity-graded pairing -/

section Parity

variable {𝒬 : ZMod 2 → Submodule R Q} [GradedAlgebra 𝒬] {κ : Γ → R} {D : Γ → Q →ₗ[R] Q}
  (hD : ∀ a, HasFiniteSupport fun γ => D γ a)

/-- **The pairing is even** when each `D γ` has the parity of `p_γ`. -/
theorem pqPairing_mem_parityPiece (hdeg : ∀ γ, LinearMap.IsHomogeneous (D γ) 𝒬 𝒬 (par γ))
    {i j : ZMod 2} {f g : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)}
    (hf : f ∈ parityPiece par 𝒬 i) (hg : g ∈ parityPiece par 𝒬 j) :
    pqPairing par _ κ D hD f g ∈ parityPiece par 𝒬 (i + j) :=
  coeffwiseSum_mem_parityPiece fun γ => Submodule.smul_mem _ _ (by
    have h := mul_mem_parityPiece (pderiv_mem_parityPiece γ hf)
      ((isHomogeneous_mapCoeffs (hdeg γ)).map_mem hg)
    rwa [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero] at h)

/-- **The Leibniz rule of the pairing in its second argument**: for `f` of parity `i` and `g` of
parity `j`, `⟨f, g h⟩ = ⟨f, g⟩ h + (-1) ^ (i * j) g ⟨f, h⟩`. -/
theorem pqPairing_mul_right
    (h𝒬 : ∀ {i j : ZMod 2} {a b : Q}, a ∈ 𝒬 i → b ∈ 𝒬 j → a * b = ((-1 : ℤˣ) ^ (i * j)) • (b * a))
    (hdeg : ∀ γ, LinearMap.IsHomogeneous (D γ) 𝒬 𝒬 (par γ))
    (hleib : ∀ γ {i : ZMod 2} {a : Q}, a ∈ 𝒬 i → ∀ b : Q,
      D γ (a * b) = D γ a * b + ((-1 : ℤˣ) ^ (par γ * i)) • (a * D γ b))
    {i j : ZMod 2} {f g : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)}
    (hf : f ∈ parityPiece par 𝒬 i) (hg : g ∈ parityPiece par 𝒬 j)
    (h : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)) :
    pqPairing par _ κ D hD f (g * h) =
      pqPairing par _ κ D hD f g * h +
        ((-1 : ℤˣ) ^ (i * j)) • (g * pqPairing par _ κ D hD f h) := by
  have hs := coeffwiseSummable_pqPairing_summand (par := par)
    (σ := (gradeInvolution 𝒬 : Q →ₐ[R] Q)) (κ := κ) hD
  -- Each summand obeys the Leibniz rule: moving `g` past `∂f/∂p_γ` and past `∂/∂q_γ` costs
  -- `(-1) ^ ((i + par γ) * j)` and `(-1) ^ (par γ * j)`.
  have key : ∀ γ, κ γ • (pderiv par _ γ f * mapCoeffs par _ (D γ) (g * h)) =
      κ γ • (pderiv par _ γ f * mapCoeffs par _ (D γ) g) * h +
        ((-1 : ℤˣ) ^ (i * j)) • (g * (κ γ • (pderiv par _ γ f * mapCoeffs par _ (D γ) h))) := by
    intro γ
    have hcomm : pderiv par _ γ f * (g * mapCoeffs par _ (D γ) h) =
        ((-1 : ℤˣ) ^ ((i + par γ) * j)) • (g * (pderiv par _ γ f * mapCoeffs par _ (D γ) h)) := by
      rw [← mul_assoc, mul_eq_uzpow_smul_mul h𝒬 (pderiv_mem_parityPiece γ hf) hg, smul_mul_assoc,
        mul_assoc]
    have hsign : (-1 : ℤˣ) ^ (par γ * j) * (-1) ^ ((i + par γ) * j) = (-1) ^ (i * j) := by
      have key : ∀ a b c : ZMod 2, a * b + (c + a) * b = c * b := by decide
      rw [← uzpow_add, key]
    rw [mapCoeffs_mul_of_mem (hdeg γ) (hleib γ) hg]
    simp only [mul_add, smul_add, mul_smul_comm, smul_mul_assoc, mul_assoc, hcomm, smul_smul, hsign,
      smul_comm (κ γ)]
  rw [pqPairing_apply, pqPairing_apply, pqPairing_apply, funext key,
    coeffwiseSum_add ((hs f g).mul_right fun _ => h) (((hs f h).mul_left fun _ => g).const_smul _),
    coeffwiseSum_mul (hs f g), coeffwiseSum_smul _ ((hs f h).mul_left fun _ => g),
    mul_coeffwiseSum (hs f h)]

/-- **The Leibniz rule of the pairing in its first argument**: for `h` of parity `k` and `f` of
parity `i`, `⟨g h, f⟩ = g ⟨h, f⟩ + (-1) ^ (k * i) ⟨g, f⟩ h`. -/
theorem pqPairing_mul_left
    (h𝒬 : ∀ {i j : ZMod 2} {a b : Q}, a ∈ 𝒬 i → b ∈ 𝒬 j → a * b = ((-1 : ℤˣ) ^ (i * j)) • (b * a))
    (hdeg : ∀ γ, LinearMap.IsHomogeneous (D γ) 𝒬 𝒬 (par γ))
    {i k : ZMod 2} (g : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q))
    {h f : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)}
    (hh : h ∈ parityPiece par 𝒬 k) (hf : f ∈ parityPiece par 𝒬 i) :
    pqPairing par _ κ D hD (g * h) f =
      g * pqPairing par _ κ D hD h f +
        ((-1 : ℤˣ) ^ (k * i)) • (pqPairing par _ κ D hD g f * h) := by
  have hs := coeffwiseSummable_pqPairing_summand (par := par)
    (σ := (gradeInvolution 𝒬 : Q →ₐ[R] Q)) (κ := κ) hD
  -- Each summand obeys the Leibniz rule: moving `h` past `∂/∂p_γ` and past `∂f/∂q_γ` costs
  -- `(-1) ^ (par γ * k)` and `(-1) ^ (k * (i + par γ))`.
  have key : ∀ γ, κ γ • (pderiv par _ γ (g * h) * mapCoeffs par _ (D γ) f) =
      g * (κ γ • (pderiv par _ γ h * mapCoeffs par _ (D γ) f)) +
        ((-1 : ℤˣ) ^ (k * i)) • (κ γ • (pderiv par _ γ g * mapCoeffs par _ (D γ) f) * h) := by
    intro γ
    have hcomm : pderiv par _ γ g * (h * mapCoeffs par _ (D γ) f) =
        ((-1 : ℤˣ) ^ (k * (i + par γ))) • (pderiv par _ γ g * (mapCoeffs par _ (D γ) f * h)) := by
      rw [mul_eq_uzpow_smul_mul h𝒬 hh ((isHomogeneous_mapCoeffs (hdeg γ)).map_mem hf),
        mul_smul_comm]
    have hsign : (-1 : ℤˣ) ^ (par γ * k) * (-1) ^ (k * (i + par γ)) = (-1) ^ (k * i) := by
      have key : ∀ a b c : ZMod 2, a * b + b * (c + a) = b * c := by decide
      rw [← uzpow_add, key]
    rw [pderiv_mul_of_mem γ g hh]
    simp only [add_mul, smul_add, mul_smul_comm, smul_mul_assoc, mul_assoc, hcomm, smul_smul, hsign,
      smul_comm (κ γ)]
  rw [pqPairing_apply, pqPairing_apply, pqPairing_apply, funext key,
    coeffwiseSum_add ((hs h f).mul_left fun _ => g) (((hs g f).mul_right fun _ => h).const_smul _),
    mul_coeffwiseSum (hs h f), coeffwiseSum_smul _ ((hs g f).mul_right fun _ => h),
    coeffwiseSum_mul (hs g f)]

end Parity

/-! ### The graded Poisson bracket -/

section Bracket

variable {𝒬 : ZMod 2 → Submodule R Q} [GradedAlgebra 𝒬] {κ : Γ → R} {D : Γ → Q →ₗ[R] Q}

variable (par 𝒬 κ D) in
/-- The **graded Poisson bracket** `{f, g} = ∑_γ κ_γ ((∂f/∂p_γ) (∂g/∂q_γ) - (-1) ^ (|f| |g|)
(∂g/∂p_γ) (∂f/∂q_γ))` of power series in supercommuting variables over parity-graded coefficients,
where `∂/∂q_γ` acts on the coefficients through `D γ`. It is the graded antisymmetrization
`⟨f, g⟩ - ⟨g₀, f⟩ - ⟨g₁, twist f⟩` of the pairing `TauCeti.SuperMvPowerSeries.pqPairing`, where
`g₀` and `g₁` are the even and odd parts of `g`; for homogeneous `f` and `g` this is
`⟨f, g⟩ - (-1) ^ (|f| |g|) ⟨g, f⟩` (`TauCeti.SuperMvPowerSeries.poissonBracket_apply_of_mem`). -/
def poissonBracket (hD : ∀ a, HasFiniteSupport fun γ => D γ a) :
    SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q) →ₗ[R]
      SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q) →ₗ[R]
        SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q) :=
  pqPairing par _ κ D hD -
    (pqPairing par _ κ D hD).flip.compl₂ (GradedAlgebra.proj (parityPiece par 𝒬) 0) -
    (pqPairing par _ κ D hD).flip.compl₁₂ (twist par _).toLinearMap
      (GradedAlgebra.proj (parityPiece par 𝒬) 1)

variable (hD : ∀ a, HasFiniteSupport fun γ => D γ a)

theorem poissonBracket_apply (f g : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)) :
    poissonBracket par 𝒬 κ D hD f g =
      pqPairing par _ κ D hD f g -
        pqPairing par _ κ D hD (GradedAlgebra.proj (parityPiece par 𝒬) 0 g) f -
        pqPairing par _ κ D hD (GradedAlgebra.proj (parityPiece par 𝒬) 1 g) (twist par _ f) :=
  (rfl)

/-- The bracket of homogeneous power series: for `f` of parity `i` and `g` of parity `j`,
`{f, g} = ⟨f, g⟩ - (-1) ^ (i * j) ⟨g, f⟩`. -/
theorem poissonBracket_apply_of_mem {i j : ZMod 2}
    {f g : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)}
    (hf : f ∈ parityPiece par 𝒬 i) (hg : g ∈ parityPiece par 𝒬 j) :
    poissonBracket par 𝒬 κ D hD f g =
      pqPairing par _ κ D hD f g - ((-1 : ℤˣ) ^ (i * j)) • pqPairing par _ κ D hD g f := by
  rw [poissonBracket_apply, GradedAlgebra.proj_apply, GradedAlgebra.proj_apply]
  rcases j.eq_zero_or_eq_one with rfl | rfl
  · rw [DirectSum.decompose_of_mem_same _ hg, DirectSum.decompose_of_mem_ne _ hg (by decide)]
    simp
  · rw [DirectSum.decompose_of_mem_same _ hg, DirectSum.decompose_of_mem_ne _ hg (by decide),
      twist_apply_of_mem hf, map_zsmul_unit]
    simp

/-- **The bracket is graded antisymmetric**: for `f` of parity `i` and `g` of parity `j`,
`{g, f} = -(-1) ^ (i * j) {f, g}`. -/
theorem poissonBracket_swap {i j : ZMod 2}
    {f g : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)}
    (hf : f ∈ parityPiece par 𝒬 i) (hg : g ∈ parityPiece par 𝒬 j) :
    poissonBracket par 𝒬 κ D hD g f =
      -(((-1 : ℤˣ) ^ (i * j)) • poissonBracket par 𝒬 κ D hD f g) := by
  rw [poissonBracket_apply_of_mem hD hg hf, poissonBracket_apply_of_mem hD hf hg, mul_comm j i,
    smul_sub, smul_smul, Int.units_mul_self, one_smul, neg_sub]

/-- **The bracket is even** when each `D γ` has the parity of `p_γ`: the bracket of series of
parities `i` and `j` has parity `i + j`. -/
theorem poissonBracket_mem_parityPiece (hdeg : ∀ γ, LinearMap.IsHomogeneous (D γ) 𝒬 𝒬 (par γ))
    {i j : ZMod 2} {f g : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)}
    (hf : f ∈ parityPiece par 𝒬 i) (hg : g ∈ parityPiece par 𝒬 j) :
    poissonBracket par 𝒬 κ D hD f g ∈ parityPiece par 𝒬 (i + j) := by
  rw [poissonBracket_apply_of_mem hD hf hg]
  refine DirectSum.Decomposition.sub_mem (pqPairing_mem_parityPiece hD hdeg hf hg) ?_
  rw [add_comm, Units.smul_def]
  exact DirectSum.Decomposition.zsmul_mem (pqPairing_mem_parityPiece hD hdeg hg hf) _

/-! #### The bracket on generators -/

/-- **The bracket with a variable**: `{p_γ, g} = κ_γ ∂g/∂q_γ` when the `D η` annihilate `1`, as
derivations do. -/
theorem poissonBracket_X_left (hD1 : ∀ γ, D γ 1 = 0) (γ : Γ)
    (g : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)) :
    poissonBracket par 𝒬 κ D hD (X par _ γ) g = κ γ • mapCoeffs par _ (D γ) g := by
  have hX : twist par (gradeInvolution 𝒬 : Q →ₐ[R] Q) (X par _ γ) =
      ((-1 : ℤˣ) ^ par γ) • X par _ γ :=
    twist_apply_of_mem (X_mem_parityPiece γ)
  rw [poissonBracket_apply, hX, map_zsmul_unit, pqPairing_X_left, pqPairing_X_right hD hD1,
    pqPairing_X_right hD hD1, smul_zero, sub_zero, sub_zero]

/-- `{p_γ, a} = κ_γ D_γ(a)` for a coefficient `a`; in symplectic field theory,
`{p_γ, q_η} = δ_γη κ_γ`. -/
theorem poissonBracket_X_C (hD1 : ∀ γ, D γ 1 = 0) (γ : Γ) (a : Q) :
    poissonBracket par 𝒬 κ D hD (X par _ γ) (C par _ a) = κ γ • C par _ (D γ a) := by
  rw [poissonBracket_X_left hD hD1, mapCoeffs_C]

/-- The variables `p_γ` Poisson-commute: `{p_γ, p_η} = 0`. -/
theorem poissonBracket_X_X (hD1 : ∀ γ, D γ 1 = 0) (γ η : Γ) :
    poissonBracket par 𝒬 κ D hD (X par _ γ) (X par _ η) = 0 := by
  rw [poissonBracket_X_left hD hD1, mapCoeffs_X (hD1 γ), smul_zero]

/-- The coefficients Poisson-commute: `{a, b} = 0`; in symplectic field theory, `{q_γ, q_η} = 0`. -/
@[simp]
theorem poissonBracket_C_C (a b : Q) :
    poissonBracket par 𝒬 κ D hD (C par _ a) (C par _ b) = 0 := by
  induction a using DirectSum.Decomposition.inductionOn 𝒬 with
  | zero => simp
  | @homogeneous i a =>
    induction b using DirectSum.Decomposition.inductionOn 𝒬 with
    | zero => simp
    | @homogeneous j b =>
      rw [poissonBracket_apply_of_mem hD (C_mem_parityPiece a.property)
        (C_mem_parityPiece b.property)]
      simp
    | add b b' hb hb' => rw [map_add, map_add, hb, hb', add_zero]
  | add a a' ha ha' => rw [map_add, map_add, LinearMap.add_apply, ha, ha', add_zero]

/-! #### The Leibniz rules -/

/-- **The Leibniz rule of the bracket in its second argument**: for `f` and `g` of parities `i`
and `j`, `{f, g h} = {f, g} h + (-1) ^ (i * j) g {f, h}`. -/
theorem poissonBracket_mul_right
    (h𝒬 : ∀ {i j : ZMod 2} {a b : Q}, a ∈ 𝒬 i → b ∈ 𝒬 j → a * b = ((-1 : ℤˣ) ^ (i * j)) • (b * a))
    (hdeg : ∀ γ, LinearMap.IsHomogeneous (D γ) 𝒬 𝒬 (par γ))
    (hleib : ∀ γ {i : ZMod 2} {a : Q}, a ∈ 𝒬 i → ∀ b : Q,
      D γ (a * b) = D γ a * b + ((-1 : ℤˣ) ^ (par γ * i)) • (a * D γ b))
    {i j : ZMod 2} {f g : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)}
    (hf : f ∈ parityPiece par 𝒬 i) (hg : g ∈ parityPiece par 𝒬 j)
    (h : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)) :
    poissonBracket par 𝒬 κ D hD f (g * h) =
      poissonBracket par 𝒬 κ D hD f g * h +
        ((-1 : ℤˣ) ^ (i * j)) • (g * poissonBracket par 𝒬 κ D hD f h) := by
  induction h using DirectSum.Decomposition.inductionOn (parityPiece par 𝒬) with
  | zero => simp
  | @homogeneous k h =>
    rw [poissonBracket_apply_of_mem hD hf (mul_mem_parityPiece hg h.property),
      poissonBracket_apply_of_mem hD hf hg, poissonBracket_apply_of_mem hD hf h.property,
      pqPairing_mul_right hD h𝒬 hdeg hleib hf hg, pqPairing_mul_left hD h𝒬 hdeg g h.property hf,
      mul_add, uzpow_add, mul_comm k i]
    -- Collect the four terms, using `((-1) ^ (i * k)) ^ 2 = 1`.
    simp only [sub_mul, mul_sub, smul_sub, smul_add, smul_smul, smul_mul_assoc, mul_smul_comm,
      mul_assoc, Int.units_mul_self, mul_one]
    abel
  | add h h' ih ih' => rw [mul_add, map_add, ih, ih', map_add, mul_add, mul_add, smul_add]; abel

/-- **The Leibniz rule of the bracket in its first argument**: for `g` and `h` of parities `j`
and `k`, `{f g, h} = f {g, h} + (-1) ^ (j * k) {f, h} g`. -/
theorem poissonBracket_mul_left
    (h𝒬 : ∀ {i j : ZMod 2} {a b : Q}, a ∈ 𝒬 i → b ∈ 𝒬 j → a * b = ((-1 : ℤˣ) ^ (i * j)) • (b * a))
    (hdeg : ∀ γ, LinearMap.IsHomogeneous (D γ) 𝒬 𝒬 (par γ))
    (hleib : ∀ γ {i : ZMod 2} {a : Q}, a ∈ 𝒬 i → ∀ b : Q,
      D γ (a * b) = D γ a * b + ((-1 : ℤˣ) ^ (par γ * i)) • (a * D γ b))
    {j k : ZMod 2} (f : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q))
    {g h : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)}
    (hg : g ∈ parityPiece par 𝒬 j) (hh : h ∈ parityPiece par 𝒬 k) :
    poissonBracket par 𝒬 κ D hD (f * g) h =
      f * poissonBracket par 𝒬 κ D hD g h +
        ((-1 : ℤˣ) ^ (j * k)) • (poissonBracket par 𝒬 κ D hD f h * g) := by
  induction f using DirectSum.Decomposition.inductionOn (parityPiece par 𝒬) with
  | zero => simp
  | @homogeneous i f =>
    rw [poissonBracket_swap hD hh (mul_mem_parityPiece f.property hg),
      poissonBracket_mul_right hD h𝒬 hdeg hleib hh f.property g,
      poissonBracket_swap hD f.property hh, poissonBracket_swap hD hg hh, mul_add, uzpow_add,
      mul_comm k i, mul_comm k j]
    -- With `a = (-1) ^ (i * k)` and `b = (-1) ^ (j * k)`, the signs are `a * b * a = b` and
    -- `a * b * (a * b) = 1`.
    have hsign : ((-1 : ℤˣ) ^ (i * k)) * (-1) ^ (j * k) * (-1) ^ (i * k) = (-1) ^ (j * k) := by
      rw [mul_right_comm, Int.units_mul_self, one_mul]
    simp only [neg_mul, mul_neg, smul_neg, neg_neg, smul_add, neg_add, smul_smul, smul_mul_assoc,
      mul_smul_comm, hsign, Int.units_mul_self, one_smul]
    abel
  | add f f' ih ih' =>
    rw [add_mul, map_add, LinearMap.add_apply, ih, ih', add_mul, map_add, LinearMap.add_apply,
      add_mul, smul_add]
    abel

end Bracket

end SuperMvPowerSeries

end TauCeti
