/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.RingTheory.Perfectoid.AMax.Action
public import TauCeti.RingTheory.Perfectoid.Chart.BMaxPlus
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.PadicComplex

import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Algebra.Prime.Basic
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Basic
import TauCeti.RingTheory.Perfectoid.Ainf
import TauCeti.RingTheory.Perfectoid.AMax.PeriodDescent
import TauCeti.RingTheory.Perfectoid.Chart.Divisibility
import TauCeti.RingTheory.Regular.Pair

/-!
# Period matrices over a chart and their bases

Let `c` be a chart in `A_inf = W(A♭)` (`TauCeti.Perfectoid.Chart`) with ring `S = c.S`, `z = c.z`
and `E = c.E`, let `ε ∈ A♭` with `μ = [ε] - 1` and `τ = φ⁻¹(μ)`, and let `S_B ⊆ B⁺_max` be the ring
`c.SB ε`. Let a monoid `G` act on `A` by ring endomorphisms; in the main example `A` is the ring of
integers of `ℂ_p` and `G = Gal(PadicAlgCl p / ℚ_[p])`.

A *period matrix* of height `h` is a square matrix `U` over `B⁺_max` that divides `(E τ) ^ h`, whose
Frobenius is `v U F` with a unit `v` of `A_inf` and a matrix `F` over `S_B` that is left invertible
over `B⁺_max`, on which the elements of `G` fixing the chart act through matrices over `A_inf`, and
such that the condition `E ^ h ∣ U y` is preserved when the extension to `B⁺_max` of an `S`-linear
endomorphism of `A_inf` is applied to the coordinates of `y`. Such matrices arise from bases of
invariant periods of crystalline lattices, and the vectors `x` over `A_inf` with `U y = E ^ h x` for
some `y` over `S_B` are the candidates for the elements of the Breuil–Kisin module of the lattice.

The main result is that these vectors form a free `S`-module whose rank is the size of `U`: there
are a matrix `Q` over `A_inf` with `det Q ≠ 0` and a matrix `Z` over `S_B` with `U Z = E ^ h Q` such
that the vectors in question are the `Q s` with `s` over `S`. Moreover `Q` controls the
divisibility of the solutions `x` for which `y` is only defined over `B⁺_max`.

For the proof, the solutions `w` of `U y = E ^ h w` obtained from solutions over `A_inf` by applying
extended endomorphisms have bounded denominators: this holds in `A_max` because `U` divides a power
of `μ`, and Frobenius carries the family of these solutions into itself, so the contraction
principle brings them into `A_inf` after multiplication by one power of `p`. The expansion of `y` in
the extended coordinates of the chart then approximates `p ^ N x` by `A_inf`-combinations of the
columns of `Q`. If a row `l` killed `Q`, then all powers of `z` would divide `τ ^ h l · x` for
every `x`, so `l = 0`.

## Main definitions

* `TauCeti.Perfectoid.Chart.IsPeriodMatrix`: period matrices of height `h` with Frobenius factor
  `v`.
* `TauCeti.Perfectoid.Chart.IsPeriodBasis`: the bases `(Q, Z)` of a period matrix.

## Main results

* `TauCeti.Perfectoid.Chart.IsPeriodMatrix.mulVec_injective`: a period matrix is injective on
  vectors over `B⁺_max`.
* `TauCeti.Perfectoid.Chart.IsPeriodMatrix.exists_isPeriodBasis`: every period matrix over a
  `p`-adically complete valuation ring of rank one has a basis.
* `TauCeti.Perfectoid.Chart.IsPeriodMatrix.exists_isPeriodBasis_padicComplexInt`: the case of
  `𝓞_ℂ_[p]` with the action of `Gal(PadicAlgCl p / ℚ_[p])`.

## Provenance

Adapted from the community Riemann Hypothesis project
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descending from `grh-lean`, https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC),
`src/Lib/PadicHodge/Kisin/PeriodMatrixBasis.lean` (`New.Lift.Chart.IsPeriodMatrix`,
`New.Lift.Chart.IsPeriodBasis`, `New.Lift.Chart.IsPeriodMatrix.exists_spanning_matrix`,
`New.Lift.Chart.IsPeriodMatrix.exists_basis` and the lemmas leading to them), where `A = O_C` for
`C = ℂ_p` and `G` is the Galois group of `ℚ_p`.

## References

* M. Kisin, *Crystalline representations and F-crystals*, Progr. Math. 253 (2006).
-/

public section

open _root_.WittVector Matrix

namespace TauCeti.Perfectoid.Chart

variable {p : ℕ} [Fact p.Prime] {f : ℕ} {d : Type*} [Fintype d]

/-- A right inverse of a matrix up to a scalar, read on vectors. -/
private theorem mulVec_mulVec_eq_smul [DecidableEq d] {R : Type*} [CommRing R] {U W : Matrix d d R}
    {a : R} (hW : U * W = a • (1 : Matrix d d R)) (x : d → R) : U *ᵥ (W *ᵥ x) = a • x := by
  rw [mulVec_mulVec, hW, smul_mulVec, one_mulVec]

variable {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)] [IsAdicComplete (Ideal.span {(p : A)}) A]
  (c : Chart p A f) {ε : PreTilt A p}

/-- The map `A_inf → B⁺_max`. -/
local notation "ι" => algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε)

/-- The element `τ = φ⁻¹(μ)` of `A_inf`. -/
local notation "τ" => RingEquiv.symm (frobeniusEquiv p (PreTilt A p)) (mu p ε)

section Defs

variable [DecidableEq d]

/-- A square matrix `U` over `B⁺_max` is a *period matrix of height `h` with Frobenius factor `v`*,
for a chart `c` and a monoid `G` acting on `A` (through `hG`, also on `B⁺_max`), if it divides
`(E τ) ^ h` with `τ = φ⁻¹(μ)`, its Frobenius is `v U F` with `F` over `S_B` left invertible over
`B⁺_max`, the elements of `G` fixing the chart act on it through matrices over `A_inf`, and the
extensions to `B⁺_max` of the `S`-linear endomorphisms of `A_inf` preserve the vectors `y` with
`E ^ h ∣ U y`. -/
structure IsPeriodMatrix {G : Type*} [Monoid G] [MulSemiringAction G A]
    (hG : ∀ g : G, g • xi p ε ∈ Ideal.span {(p : WittVector p (PreTilt A p)), xi p ε})
    (U : Matrix d d (BMaxPlus p ε)) (h : ℕ) (v : (WittVector p (PreTilt A p))ˣ) : Prop where
  /-- `U` divides the scalar matrix `(E τ) ^ h`. -/
  exists_mul_eq : ∃ W : Matrix d d (BMaxPlus p ε),
    U * W = ι (c.E * τ) ^ h • (1 : Matrix d d _)
  /-- `φ(U) = v U F` for a matrix `F` over `S_B` with a left inverse over `B⁺_max`. -/
  exists_map_frobenius_eq : ∃ F F' : Matrix d d (BMaxPlus p ε), (∀ i j, F i j ∈ c.SB ε) ∧
    F' * F = 1 ∧ U.map (BMaxPlus.frobenius p ε) = ι (v : WittVector p (PreTilt A p)) • (U * F)
  /-- If `g` fixes the constants of the chart and `θ(z)` (over `𝓞_ℂ_[p]` this is
  `TauCeti.PadicComplexInt.FixesConstAndThetaZ`), then `U = R g(U)` with `R` over `A_inf`. -/
  exists_eq_mul_map (g : G)
    (hconst : ∀ x : frobeniusFixedSubring (PreTilt A p) p f, g • (x : PreTilt A p) = x)
    (hz : g • fontaineTheta A p c.z = fontaineTheta A p c.z) :
    ∃ R : Matrix d d (WittVector p (PreTilt A p)),
      U = R.map ι * U.map (BMaxPlus.mapMonoidHom hG g)
  /-- If `T` is the extension to `B⁺_max` of an `S`-linear endomorphism of `A_inf` and `E ^ h`
  divides `U y`, then it divides `U T(y)`, where `T` is applied to each coordinate. -/
  dvd_mulVec_comp (g : Module.End c.S (WittVector p (PreTilt A p)))
    (T : Module.End c.S (BMaxPlus p ε))
    (hT : Set.MapsTo T (Set.range (algebraMap (AMax p ε) (BMaxPlus p ε)))
      (Set.range (algebraMap (AMax p ε) (BMaxPlus p ε))))
    (hTg : ∀ a, T (ι a) = ι (g a)) (y : d → BMaxPlus p ε)
    (hy : ∀ i, ι c.E ^ h ∣ (U *ᵥ y) i) (i : d) : ι c.E ^ h ∣ (U *ᵥ (T ∘ y)) i

/-- Matrices `Q` over `A_inf` and `Z` over `B⁺_max` form a *basis* of the matrix `U` of height `h`
if `Q` is nonsingular, `Z` has its entries in `S_B` and `U Z = E ^ h Q`, the vectors `x` over
`A_inf` with `U y = E ^ h x` for some `y` over `S_B` are `S`-combinations of the columns of `Q`,
and every `δ` prime to `p` that divides a row `l Q` divides `l · x` for the solutions `x` of
`U y = E ^ h x` with `y` over `B⁺_max`. -/
structure IsPeriodBasis (U : Matrix d d (BMaxPlus p ε)) (h : ℕ)
    (Q : Matrix d d (WittVector p (PreTilt A p))) (Z : Matrix d d (BMaxPlus p ε)) : Prop where
  /-- `Q` is nonsingular. -/
  det_ne_zero : Q.det ≠ 0
  /-- The entries of `Z` lie in `S_B`. -/
  mem_SB (i j : d) : Z i j ∈ c.SB ε
  /-- `U Z = E ^ h Q` over `B⁺_max`. -/
  mul_eq : U * Z = ι c.E ^ h • Q.map ι
  /-- If `U y = E ^ h x` with `x` over `A_inf` and `y` over `S_B`, then `x = Q s` with `s` over
  `S`. -/
  exists_mulVec_eq (x : d → WittVector p (PreTilt A p)) (y : d → BMaxPlus p ε)
    (hy : ∀ i, y i ∈ c.SB ε) (h : U *ᵥ y = ι c.E ^ h • (ι ∘ x)) :
    ∃ s : d → c.S, (Q *ᵥ fun i ↦ (s i : WittVector p (PreTilt A p))) = x
  /-- If `U y = E ^ h x` with `y` over `B⁺_max`, `p ∤ δ` and `l Q = δ g`, then `δ ∣ l · x`. -/
  dvd_dotProduct (x : d → WittVector p (PreTilt A p)) (y : d → BMaxPlus p ε)
    (h : U *ᵥ y = ι c.E ^ h • (ι ∘ x)) (δ : WittVector p (PreTilt A p))
    (l g : d → WittVector p (PreTilt A p)) (hδ : ¬(p : WittVector p (PreTilt A p)) ∣ δ)
    (hl : l ᵥ* Q = δ • g) : δ ∣ l ⬝ᵥ x

end Defs

/-! ### Solutions of `U y = E ^ h x` -/

section Solutions

variable {c} {U : Matrix d d (BMaxPlus p ε)} {h : ℕ}
  (hξ : IsSMulRegular (WittVector p (PreTilt A p) ⧸
    Ideal.span {(p : WittVector p (PreTilt A p))}) (xi p ε))
  (hE : Associated c.E (xi p ε))

include hξ hE in
/-- The image of `E` in `B⁺_max` is regular. -/
private theorem isRegular_algebraMap_E : IsRegular (ι c.E) := by
  obtain ⟨u, hu⟩ := hE
  have h1 := isRegular_iff_mem_nonZeroDivisors.mpr
    (BMaxPlus.algebraMap_xi_mem_nonZeroDivisors p ε hξ)
  rw [← hu, map_mul] at h1
  exact (isRegular_mul_iff.mp h1).1

include hξ in
/-- If `F` has a left inverse and `F φ(a) = φ(r) y` whenever `U a = r x`, then `U y' = E ^ h x` has
a solution `y'`: for `U W = (E τ) ^ h`, the entries of `W x` are divisible by `τ ^ h`, because
their Frobenius is divisible by `φ(τ) ^ h`. -/
private theorem exists_mulVec_eq_of_frobenius [DecidableEq d]
    (hτ : ∀ b : BMaxPlus p ε, BMaxPlus.frobenius p ε (ι τ) ^ h ∣ BMaxPlus.frobenius p ε b →
      ι τ ^ h ∣ b)
    {W F F' : Matrix d d (BMaxPlus p ε)} {x : d → WittVector p (PreTilt A p)}
    {y : d → BMaxPlus p ε}
    (hW : U * W = ι (c.E * τ) ^ h • 1)
    (hF : F' * F = 1)
    (hφ : ∀ {r : BMaxPlus p ε} {a : d → BMaxPlus p ε}, U *ᵥ a = r • (ι ∘ x) →
      F *ᵥ (BMaxPlus.frobenius p ε ∘ a) = BMaxPlus.frobenius p ε r • y) :
    ∃ y' : d → BMaxPlus p ε, U *ᵥ y' = ι c.E ^ h • (ι ∘ x) := by
  have hdvd (i : d) : ι τ ^ h ∣ (W *ᵥ (ι ∘ x)) i := by
    have h1 := congrFun (congrArg (F' *ᵥ ·) (hφ (mulVec_mulVec_eq_smul hW (ι ∘ x)))) i
    refine hτ _ ⟨BMaxPlus.frobenius p ε (ι c.E) ^ h * (F' *ᵥ y) i, ?_⟩
    simp only [mulVec_mulVec, hF, one_mulVec, mulVec_smul, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply, map_pow, map_mul] at h1
    rw [h1]
    ring
  choose y' hy' using hdvd
  refine ⟨y', funext fun i ↦ ?_⟩
  refine ((isRegular_iff_mem_nonZeroDivisors.mpr
    (BMaxPlus.algebraMap_frobeniusEquiv_symm_mu_mem_nonZeroDivisors p ε hξ)).pow h).left ?_
  have h2 := congrFun (mulVec_mulVec_eq_smul hW (ι ∘ x)) i
  have h3 : W *ᵥ (ι ∘ x) = ι τ ^ h • y' := funext hy'
  rw [h3, mulVec_smul] at h2
  simp only [Pi.smul_apply, smul_eq_mul, map_mul] at h2 ⊢
  rw [h2]
  ring

namespace IsPeriodMatrix

variable [DecidableEq d] {G : Type*} [Monoid G] [MulSemiringAction G A]
  {hG : ∀ g : G, g • xi p ε ∈ Ideal.span {(p : WittVector p (PreTilt A p)), xi p ε}}
  {v : (WittVector p (PreTilt A p))ˣ} (hU : c.IsPeriodMatrix hG U h v)

include hU hξ hE

/-- A period matrix is injective on vectors over `B⁺_max`. -/
theorem mulVec_injective : Function.Injective U.mulVec := by
  obtain ⟨W, hW⟩ := hU.exists_mul_eq
  refine mulVec_injective_of_mul_eq_smul_one (IsRegular.pow h ?_).left hW
  rw [map_mul]
  exact (isRegular_algebraMap_E hξ hE).mul (isRegular_iff_mem_nonZeroDivisors.mpr
    (BMaxPlus.algebraMap_frobeniusEquiv_symm_mu_mem_nonZeroDivisors p ε hξ))

/-- One power `p ^ m` puts into the image of `A_max` all `w` with `U ĝ(y) = E ^ h w`, where `y`
solves `U y = E ^ h x` with `x` over `A_inf` and `ĝ` is the extension of an `S`-linear endomorphism
of `A_inf`. -/
private theorem exists_natCast_pow_mul_mem_range :
    ∃ m : ℕ, ∀ {x : d → WittVector p (PreTilt A p)} {y w : d → BMaxPlus p ε}
      {g : Module.End c.S (WittVector p (PreTilt A p))}, U *ᵥ y = ι c.E ^ h • (ι ∘ x) →
      U *ᵥ (c.extendToBMaxPlus hξ hE g ∘ y) = ι c.E ^ h • w →
      ∀ i, (p : BMaxPlus p ε) ^ m * w i ∈ (algebraMap (AMax p ε) (BMaxPlus p ε)).range := by
  obtain ⟨W, hW⟩ := hU.exists_mul_eq
  have hμ := (c.associated_E_mul_frobeniusEquiv_symm_mu hE).dvd
  obtain ⟨n, hn⟩ :=
    BMaxPlus.exists_forall_natCast_pow_mul_mem_range_of_mulVec_eq p ε hξ W hμ h
  obtain ⟨k, hk⟩ := BMaxPlus.exists_forall_natCast_pow_mul_mem_range_of_mulVec_eq p ε hξ U
    (dvd_of_mul_right_dvd hμ) h
  refine ⟨k + n, fun {x y w g} hy hw i ↦ ?_⟩
  -- `W` inverts `U` up to `(E τ) ^ h`, so `p ^ n y` is integral, and so is its image under `ĝ`
  have hWU : W *ᵥ (U *ᵥ y) = ι (c.E * τ) ^ h • y :=
    hU.mulVec_injective hξ hE (by rw [mulVec_mulVec_eq_smul hW, mulVec_smul])
  have hUy (j : d) : (U *ᵥ y) j ∈ (algebraMap (AMax p ε) (BMaxPlus p ε)).range := by
    rw [hy]
    exact ⟨algebraMap _ _ (c.E ^ h * x j), by simp [← IsScalarTower.algebraMap_apply]⟩
  have hgy (j : d) : (p : BMaxPlus p ε) ^ n * c.extendToBMaxPlus hξ hE g (y j) ∈
      (algebraMap (AMax p ε) (BMaxPlus p ε)).range := by
    rw [← c.extendToBMaxPlus_apply_mul_of_mem_SB hξ hE g (pow_mem (natCast_mem _ p) n)]
    exact c.extendToBMaxPlus_mapsTo hξ hE g (hn hWU hUy j)
  rw [pow_add, mul_assoc]
  exact hk (y := (p : BMaxPlus p ε) ^ n • (c.extendToBMaxPlus hξ hE g ∘ y))
    (w := (p : BMaxPlus p ε) ^ n • w) (by rw [mulVec_smul, hw, smul_comm]) hgy i

/-- If `φ(U) = v U F`, `U y = E ^ h x` and `φ(x') = v E ^ h x`, then `U a = r x'` implies
`F φ(a) = φ(r) y`. -/
private theorem mulVec_frobenius_eq_smul {F : Matrix d d (BMaxPlus p ε)}
    (hUF : U.map (BMaxPlus.frobenius p ε) = ι (v : WittVector p (PreTilt A p)) • (U * F))
    {x x' : d → WittVector p (PreTilt A p)} {y a : d → BMaxPlus p ε} {r : BMaxPlus p ε}
    (hx' : ∀ i, frobeniusEquiv p (PreTilt A p) (x' i) = v * c.E ^ h * x i)
    (hy : U *ᵥ y = ι c.E ^ h • (ι ∘ x)) (ha : U *ᵥ a = r • (ι ∘ x')) :
    F *ᵥ (BMaxPlus.frobenius p ε ∘ a) = BMaxPlus.frobenius p ε r • y := by
  refine hU.mulVec_injective hξ hE (funext fun i ↦ (v.isUnit.map ι).isRegular.left ?_)
  -- cancel `v` in `v U F φ(a) = φ(r) v E ^ h x = φ(r) v U y`
  have h1 := congrArg (BMaxPlus.frobenius p ε) (congrFun ha i)
  have h2 := congrFun hy i
  rw [RingHom.map_mulVec, hUF, smul_mulVec, ← mulVec_mulVec] at h1
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_mul, map_pow, mulVec_smul,
    BMaxPlus.frobenius_algebraMap_wittVector, hx'] at h1 h2 ⊢
  rw [h1, h2]
  ring

/-- **Descent along Frobenius.** Let `U y = E ^ h x` with `x` over `A_inf`, and let
`U ĝ(y) = E ^ h w` for the extension `ĝ` of an `S`-linear endomorphism. Then there are `x'`, `y'`,
`g'`, `w'` satisfying the same equations with `φ(w') = v E ^ h w`: take `x' = φ⁻¹(v E ^ h x)` and
`g' = φ⁻¹ g φ`. -/
private theorem exists_frobenius_preimage [IsDomain (PreTilt A p)]
    (hτ : ∀ b : BMaxPlus p ε, BMaxPlus.frobenius p ε (ι τ) ^ h ∣ BMaxPlus.frobenius p ε b →
      ι τ ^ h ∣ b)
    {x : d → WittVector p (PreTilt A p)} {y w : d → BMaxPlus p ε}
    {g : Module.End c.S (WittVector p (PreTilt A p))} (hy : U *ᵥ y = ι c.E ^ h • (ι ∘ x))
    (hw : U *ᵥ (c.extendToBMaxPlus hξ hE g ∘ y) = ι c.E ^ h • w) :
    ∃ (x' : d → WittVector p (PreTilt A p)) (y' w' : d → BMaxPlus p ε)
      (g' : Module.End c.S (WittVector p (PreTilt A p))), U *ᵥ y' = ι c.E ^ h • (ι ∘ x') ∧
      U *ᵥ (c.extendToBMaxPlus hξ hE g' ∘ y') = ι c.E ^ h • w' ∧
      ∀ i, BMaxPlus.frobenius p ε (w' i) = ι v * ι c.E ^ h * w i := by
  obtain ⟨W, hW⟩ := hU.exists_mul_eq
  obtain ⟨F, F', hF, hF', hUF⟩ := hU.exists_map_frobenius_eq
  let x' (i : d) := (frobeniusEquiv p (PreTilt A p)).symm (v * c.E ^ h * x i)
  have hx' (i : d) : frobeniusEquiv p (PreTilt A p) (x' i) = v * c.E ^ h * x i :=
    RingEquiv.apply_symm_apply _ _
  obtain ⟨y', hy'⟩ := exists_mulVec_eq_of_frobenius hξ hτ hW hF'
    (hU.mulVec_frobenius_eq_smul hξ hE hUF hx' hy)
  obtain ⟨g', hg'⟩ := c.exists_frobenius_extendToBMaxPlus_eq hξ hE g
  choose w' hw' using hU.dvd_mulVec_comp g' _ (c.extendToBMaxPlus_mapsTo hξ hE g')
    (c.extendToBMaxPlus_apply hξ hE g') y' fun i ↦ ⟨ι (x' i), by simp [hy']⟩
  refine ⟨x', y', w', g', hy', funext hw', fun i ↦ ?_⟩
  -- `ĝ` is linear over `S_B`, which contains the entries of `F` and `φ(E)`
  have hφE : BMaxPlus.frobenius p ε (ι c.E ^ h) ∈ c.SB ε := by
    rw [map_pow]
    exact pow_mem (c.frobenius_mem_SB hξ hE (c.algebraMap_E_mem_SB ε)) h
  have hgF : F *ᵥ (c.extendToBMaxPlus hξ hE g ∘ BMaxPlus.frobenius p ε ∘ y') =
      BMaxPlus.frobenius p ε (ι c.E ^ h) • (c.extendToBMaxPlus hξ hE g ∘ y) := by
    ext j
    have h1 := congrArg (c.extendToBMaxPlus hξ hE g)
      (congrFun (hU.mulVec_frobenius_eq_smul hξ hE hUF hx' hy hy') j)
    simpa only [mulVec, dotProduct, map_sum, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      c.extendToBMaxPlus_apply_mul_of_mem_SB hξ hE g (hF _ _),
      c.extendToBMaxPlus_apply_mul_of_mem_SB hξ hE g hφE] using h1
  -- apply `φ` to the equation of `w'` and cancel the unit `φ(E) ^ h`
  have hunit : IsUnit (BMaxPlus.frobenius p ε (ι c.E ^ h)) := by
    rw [map_pow, BMaxPlus.frobenius_algebraMap_wittVector, WittVector.frobeniusEquiv_apply]
    exact (c.isUnit_algebraMap_frobenius_E hE).pow h
  have hcomm : BMaxPlus.frobenius p ε ∘ c.extendToBMaxPlus hξ hE g' ∘ y' =
      c.extendToBMaxPlus hξ hE g ∘ BMaxPlus.frobenius p ε ∘ y' := funext fun j ↦ hg' (y' j)
  have h2 := congrArg (BMaxPlus.frobenius p ε) (hw' i)
  rw [RingHom.map_mulVec, hcomm, hUF, smul_mulVec, ← mulVec_mulVec, hgF, mulVec_smul, hw,
    map_mul] at h2
  refine hunit.isRegular.left ?_
  simp only [Pi.smul_apply, smul_eq_mul] at h2 ⊢
  rw [← h2]
  ring

/-- **Bounded denominators.** Let `A_inf` be `(p, ξ)`-adically complete. One power `p ^ N` puts into
the image of `A_inf` all `w` with `U ĝ(y) = E ^ h w`, where `y` solves `U y = E ^ h x` with `x` over
`A_inf` and `ĝ` is the extension of an `S`-linear endomorphism of `A_inf`. -/
private theorem exists_algebraMap_eq_natCast_pow_mul [IsDomain (PreTilt A p)]
    [IsPrecomplete (Ideal.span {(p : WittVector p (PreTilt A p)), xi p ε})
      (WittVector p (PreTilt A p))]
    (hτ : ∀ b : BMaxPlus p ε, BMaxPlus.frobenius p ε (ι τ) ^ h ∣ BMaxPlus.frobenius p ε b →
      ι τ ^ h ∣ b) :
    ∃ N : ℕ, ∀ {x : d → WittVector p (PreTilt A p)} {y w : d → BMaxPlus p ε}
      {g : Module.End c.S (WittVector p (PreTilt A p))}, U *ᵥ y = ι c.E ^ h • (ι ∘ x) →
      U *ᵥ (c.extendToBMaxPlus hξ hE g ∘ y) = ι c.E ^ h • w →
      ∀ i, ∃ a, ι a = (p : BMaxPlus p ε) ^ N * w i := by
  obtain ⟨m, hm⟩ := hU.exists_natCast_pow_mul_mem_range hξ hE
  obtain ⟨η, hη⟩ := hE.dvd
  -- the contraction principle applies to the multiples `p ^ m w i` of the entries of all such `w`
  let V : Set (BMaxPlus p ε) := {b | ∃ (x : d → WittVector p (PreTilt A p))
    (y w : d → BMaxPlus p ε) (g : Module.End c.S (WittVector p (PreTilt A p))) (i : d),
    U *ᵥ y = ι c.E ^ h • (ι ∘ x) ∧ U *ᵥ (c.extendToBMaxPlus hξ hE g ∘ y) = ι c.E ^ h • w ∧
      (p : BMaxPlus p ε) ^ m * w i = b}
  have hV : V ⊆ Set.range (algebraMap (AMax p ε) (BMaxPlus p ε)) := by
    rintro _ ⟨x, y, w, g, i, hy, hw, rfl⟩
    exact hm hy hw i
  have hVφ : ∀ b ∈ V, ∃ b' ∈ V, ι (xi p ε) ^ h * b =
      ι (η ^ h * ↑v⁻¹) * BMaxPlus.frobenius p ε b' := by
    rintro _ ⟨x, y, w, g, i, hy, hw, rfl⟩
    obtain ⟨x', y', w', g', hy', hw', hφ⟩ := hU.exists_frobenius_preimage hξ hE hτ hy hw
    refine ⟨_, ⟨x', y', w', g', i, hy', hw', rfl⟩, ?_⟩
    have hv : ι (↑v⁻¹ : WittVector p (PreTilt A p)) * ι v = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    simp only [hη, map_mul, map_pow, map_natCast, hφ]
    linear_combination (-(ι η ^ h * (p : BMaxPlus p ε) ^ m * ι c.E ^ h * w i)) * hv
  refine ⟨h + 1 + m, fun {x y w g} hy hw i ↦ ?_⟩
  obtain ⟨a, ha⟩ := BMaxPlus.exists_algebraMap_eq_natCast_pow_mul_of_frobenius p ε hξ hV hVφ
    ⟨x, y, w, g, i, hy, hw, rfl⟩
  exact ⟨a, by rw [ha, pow_add _ _ m, mul_assoc]⟩

end IsPeriodMatrix

end Solutions

/-! ### The module of solutions over `S_B` -/

section Module

variable [IsDomain (PreTilt A p)]

/-- The `x` over `A_inf` for which `U y = E ^ h x` has a solution `y` over `S_B`. -/
private def solutions (U : Matrix d d (BMaxPlus p ε)) (h : ℕ) :
    Submodule c.S (d → WittVector p (PreTilt A p)) where
  carrier := {x | ∃ y : d → BMaxPlus p ε, (∀ i, y i ∈ c.SB ε) ∧ U *ᵥ y = ι c.E ^ h • (ι ∘ x)}
  add_mem' := by
    rintro _ _ ⟨y₁, h₁, e₁⟩ ⟨y₂, h₂, e₂⟩
    refine ⟨y₁ + y₂, fun i ↦ add_mem (h₁ i) (h₂ i), funext fun i ↦ ?_⟩
    simp [mulVec_add, e₁, e₂, mul_add]
  zero_mem' := ⟨0, fun _ ↦ zero_mem _, funext fun i ↦ by simp⟩
  smul_mem' s x := by
    rintro ⟨y, hy, e⟩
    refine ⟨ι (s : WittVector p (PreTilt A p)) • y,
      fun i ↦ mul_mem (c.algebraMap_mem_SB ε s.property) (hy i), funext fun i ↦ ?_⟩
    simp only [mulVec_smul, e, Subring.smul_def, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      map_mul]
    ring

variable {c} {U : Matrix d d (BMaxPlus p ε)} {h : ℕ}
  (hξ : IsSMulRegular (WittVector p (PreTilt A p) ⧸
    Ideal.span {(p : WittVector p (PreTilt A p))}) (xi p ε))
  (hE : Associated c.E (xi p ε)) (hinj : Function.Injective U.mulVec)

include hξ hE

include hinj in
/-- The rank over `S` of the module of solutions is at most the size of `U`: the extended
coordinates turn a linear relation over `A_inf` between solutions into relations over `S`. -/
private theorem rank_solutions_le
    [IsHausdorff (Ideal.span {(p : WittVector p (PreTilt A p)), xi p ε})
      (WittVector p (PreTilt A p))] :
    Module.rank c.S (c.solutions U h) ≤ Fintype.card d := by
  have hϖ := c.uniformizer_ne_zero_of_associated hξ hE
  choose y hy hUy using fun x : c.solutions U h ↦ x.property
  have hsum (b : Finset (c.solutions U h)) (a : b → WittVector p (PreTilt A p)) :
      U *ᵥ (∑ j, ι (a j) • y j) =
        ι c.E ^ h • (ι ∘ ∑ j, a j • ((j : c.solutions U h) : d → WittVector p (PreTilt A p))) := by
    ext i
    simp only [mulVec_sum, mulVec_smul, hUy, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply, map_sum, map_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _
  refine rank_le fun b hb ↦ ?_
  have hb' : LinearIndependent (WittVector p (PreTilt A p))
      fun j : b ↦ ((j : c.solutions U h) : d → WittVector p (PreTilt A p)) := by
    refine Fintype.linearIndependent_iff.mpr fun a ha j ↦
      (c.adicBasis hϖ).eq_zero_of_forall_coord_eq_zero fun i ↦ ?_
    refine Fintype.linearIndependent_iff.mp hb (fun j ↦ (c.adicBasis hϖ).coord i (a j)) ?_ j
    -- the relation holds between the `y j`, and then the coordinates of its coefficients
    have h1 : ∑ j, ι (a j) • y j = 0 := hinj (by rw [hsum, ha]; ext; simp)
    have h2 : ∑ j, ι ((c.adicBasis hϖ).coord i (a j) : WittVector p (PreTilt A p)) • y j = 0 := by
      ext k
      have h3 := congrArg (c.extendedCoord hξ hE hϖ i) (congrFun h1 k)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, Pi.zero_apply, map_zero,
        mul_comm _ (y _ k), c.extendedCoord_mul_of_mem_SB hξ hE hϖ i (hy _ _),
        c.extendedCoord_algebraMap] at h3 ⊢
      exact h3
    have h4 := hsum b fun j ↦ (c.adicBasis hϖ).coord i (a j)
    rw [h2, mulVec_zero] at h4
    refine Subtype.ext (funext fun k ↦ BMaxPlus.algebraMap_wittVector_injective p ε hξ
      (((isRegular_algebraMap_E hξ hE).pow h).left ?_))
    simpa [Subring.smul_def] using (congrFun h4 k).symm
  simpa using hb'.fintype_card_le_finrank

/-- The solutions are saturated for `p`, so `z` is regular on the module of solutions modulo
`p`. -/
private theorem isSMulRegular_quotSMulTop_solutions :
    IsSMulRegular (QuotSMulTop (p : c.S) (c.solutions U h)) (⟨c.z, c.z_mem_S⟩ : c.S) := by
  have hz := isSMulRegular_quotSMulTop_iff.mp
    (c.isSMulRegular_quotSMulTop_z (c.uniformizer_ne_zero_of_associated hξ hE))
  refine isSMulRegular_quotSMulTop_iff.mpr fun ⟨x, y, hy, hUy⟩ b hb ↦ ?_
  -- `p` divides `x` over `A_inf`, and `1 / p` lies in `S_B`
  have hx (i : d) : ∃ w, (p : c.S) • w = x i := by
    obtain ⟨w, -, hw⟩ := hz (x i) ((b : d → WittVector p (PreTilt A p)) i)
      (congrFun (congrArg Subtype.val hb) i)
    exact ⟨w, hw⟩
  choose w hw using hx
  have hp := (BMaxPlus.isUnit_natCast p ε).unit.inv_mul
  rw [IsUnit.unit_spec] at hp
  refine ⟨⟨w, _, fun i ↦ mul_mem (c.inv_natCast_mem_SB ε) (hy i), ?_⟩, Submodule.mem_top,
    Subtype.ext (funext hw)⟩
  have hs : (fun i ↦ ↑(BMaxPlus.isUnit_natCast p ε).unit⁻¹ * y i) =
      (↑(BMaxPlus.isUnit_natCast p ε).unit⁻¹ : BMaxPlus p ε) • y := rfl
  rw [hs, mulVec_smul, hUy]
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, ← hw i, Subring.smul_def,
    Subring.coe_natCast, map_mul, map_natCast]
  linear_combination ι c.E ^ h * ι (w i) * hp

include hinj in
/-- The solutions `x` of `U y = E ^ h x` with `y` over `S_B` are the `S`-combinations of the columns
of a square matrix `Q` over `A_inf`, for which `U Z = E ^ h Q` with `Z` over `S_B`. -/
private theorem exists_spanning_matrix
    [IsHausdorff (Ideal.span {(p : WittVector p (PreTilt A p)), xi p ε})
      (WittVector p (PreTilt A p))] :
    ∃ (Q : Matrix d d (WittVector p (PreTilt A p))) (Z : Matrix d d (BMaxPlus p ε)),
      (∀ i j, Z i j ∈ c.SB ε) ∧ U * Z = ι c.E ^ h • Q.map ι ∧
      ∀ (x : d → WittVector p (PreTilt A p)) (y : d → BMaxPlus p ε), (∀ i, y i ∈ c.SB ε) →
        U *ᵥ y = ι c.E ^ h • (ι ∘ x) →
        ∃ s : d → c.S, (Q *ᵥ fun i ↦ (s i : WittVector p (PreTilt A p))) = x := by
  have hrank := rank_solutions_le (h := h) hξ hE hinj
  have hcomplete : IsAdicComplete (IsLocalRing.maximalIdeal c.S) c.S :=
    c.maximalIdeal_S ▸ c.isAdicComplete_S
  have hp : IsSMulRegular (c.solutions U h) (p : c.S) := fun a b hab ↦
    Subtype.ext (funext fun i ↦ WittVector.isSMulRegular_p_of_isReduced (R := PreTilt A p) c.S
      (congrFun (congrArg Subtype.val hab) i))
  obtain ⟨_, _⟩ := free_and_finite_of_isAdicComplete_of_rank_lt_aleph0 c.maximalIdeal_S (.inr hp)
    (isSMulRegular_quotSMulTop_solutions hξ hE) (hrank.trans_lt (Cardinal.natCast_lt_aleph0))
  -- pad a basis of the solutions to a spanning family indexed by `d`
  let b := Module.finBasis c.S (c.solutions U h)
  obtain ⟨e⟩ : Nonempty (Fin (Module.finrank c.S (c.solutions U h)) ↪ d) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_fin]
    exact Module.finrank_le_of_rank_le hrank
  obtain ⟨q, hq⟩ := e.injective.surjective_comp_right b
  choose y hy hUy using fun x : c.solutions U h ↦ x.property
  refine ⟨of fun i j ↦ (q j : d → WittVector p (PreTilt A p)) i, of fun i j ↦ y (q j) i,
    fun i j ↦ hy _ _, ?_, fun x y₀ hy₀ hx ↦ ?_⟩
  · ext i j
    exact congrFun (hUy (q j)) i
  · have hmem : (⟨x, y₀, hy₀, hx⟩ : c.solutions U h) ∈ Submodule.span c.S (Set.range q) :=
      Submodule.span_mono (hq ▸ Set.range_comp_subset_range e q) (b.mem_span _)
    obtain ⟨s, hs⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hmem
    refine ⟨s, funext fun k ↦ ?_⟩
    have h1 := congrFun (congrArg Subtype.val hs) k
    simpa [mulVec, dotProduct, Subring.smul_def, mul_comm] using h1

end Module

/-! ### Existence of a basis -/

section Basis

variable [DecidableEq d] {c} {G : Type*} [Monoid G] [MulSemiringAction G A]
  {hG : ∀ g : G, g • xi p ε ∈ Ideal.span {(p : WittVector p (PreTilt A p)), xi p ε}}
  {U : Matrix d d (BMaxPlus p ε)} {h : ℕ} {v : (WittVector p (PreTilt A p))ˣ}

omit [DecidableEq d] in
/-- If `p ^ k` clears the denominators of the solutions of `U y = E ^ h w` with `y` over `A_max`,
and `U (p ^ (N + (m + k)) r) = E ^ h t` with `r` over `A_max` and `t` over `A_inf`, then `t` lies in
`(p, ξ) ^ m`. -/
private theorem mem_span_pow_of_mulVec_eq
    (hξ : IsSMulRegular (WittVector p (PreTilt A p) ⧸
      Ideal.span {(p : WittVector p (PreTilt A p))}) (xi p ε)) {k N m : ℕ}
    (hk : ∀ {y w : d → BMaxPlus p ε}, U *ᵥ y = ι c.E ^ h • w →
      (∀ i, y i ∈ (algebraMap (AMax p ε) (BMaxPlus p ε)).range) →
      ∀ i, (p : BMaxPlus p ε) ^ k * w i ∈ (algebraMap (AMax p ε) (BMaxPlus p ε)).range)
    {t : d → WittVector p (PreTilt A p)} {r : d → AMax p ε}
    (ht : U *ᵥ ((p : BMaxPlus p ε) ^ (N + (m + k)) •
      (algebraMap (AMax p ε) (BMaxPlus p ε) ∘ r)) = ι c.E ^ h • (ι ∘ t)) (i : d) :
    t i ∈ Ideal.span {(p : WittVector p (PreTilt A p)), xi p ε} ^ m := by
  let u : BMaxPlus p ε := ↑(BMaxPlus.isUnit_natCast p ε).unit⁻¹
  have hu (n : ℕ) : u ^ n * (p : BMaxPlus p ε) ^ n = 1 := by
    rw [← mul_pow, IsUnit.val_inv_mul, one_pow]
  -- divide the solution by `p ^ (m + k)`
  obtain ⟨a, ha⟩ := hk (y := (p : BMaxPlus p ε) ^ N • (algebraMap (AMax p ε) (BMaxPlus p ε) ∘ r))
    (w := u ^ (m + k) • (ι ∘ t)) (by
      rw [smul_comm, ← ht, ← mulVec_smul, smul_smul, pow_add _ N, mul_left_comm, hu, mul_one])
    (fun j ↦ ⟨(p : AMax p ε) ^ N * r j, by simp⟩) i
  refine (AMax.natCast_pow_dvd_algebraMap_iff p ε hξ).mp ⟨a, BMaxPlus.algebraMap_injective p ε ?_⟩
  rw [← IsScalarTower.algebraMap_apply, map_mul, map_pow, map_natCast, ha]
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]
  linear_combination (-(ι (t i))) * hu (m + k)

namespace IsPeriodMatrix

variable [IsDomain (PreTilt A p)] (hU : c.IsPeriodMatrix hG U h v)
  (hξ : IsSMulRegular (WittVector p (PreTilt A p) ⧸
    Ideal.span {(p : WittVector p (PreTilt A p))}) (xi p ε))
  (hE : Associated c.E (xi p ε))
  {Q : Matrix d d (WittVector p (PreTilt A p))}
  (hQ : ∀ (x : d → WittVector p (PreTilt A p)) (y : d → BMaxPlus p ε), (∀ i, y i ∈ c.SB ε) →
    U *ᵥ y = algebraMap _ (BMaxPlus p ε) c.E ^ h • (algebraMap _ (BMaxPlus p ε) ∘ x) →
    ∃ s : d → c.S, (Q *ᵥ fun i ↦ (s i : WittVector p (PreTilt A p))) = x)

include hU hξ hE hQ

/-- Let `Q` span the solutions over `S_B`, let `U y = E ^ h x` with `x` over `A_inf`, and let
`p ^ N` clear the denominators of the solutions obtained from extended endomorphisms. Then `p ^ N`
times the `i`-th extended coordinate of `y` solves `U y' = E ^ h (Q s)` for some vector `s`. -/
private theorem exists_extendedCoord_span (hϖ : c.uniformizer ≠ 0)
    {x : d → WittVector p (PreTilt A p)}
    {y : d → BMaxPlus p ε} (hy : U *ᵥ y = ι c.E ^ h • (ι ∘ x)) {N : ℕ}
    (hN : ∀ {x : d → WittVector p (PreTilt A p)} {y w : d → BMaxPlus p ε}
      {g : Module.End c.S (WittVector p (PreTilt A p))}, U *ᵥ y = ι c.E ^ h • (ι ∘ x) →
      U *ᵥ (c.extendToBMaxPlus hξ hE g ∘ y) = ι c.E ^ h • w →
      ∀ i, ∃ a, ι a = (p : BMaxPlus p ε) ^ N * w i) (i : c.adicBasisIndex hϖ) :
    ∃ s : d → WittVector p (PreTilt A p), (p : BMaxPlus p ε) ^ N •
      (U *ᵥ (c.extendedCoord hξ hE hϖ i ∘ y)) = ι c.E ^ h • (ι ∘ (Q *ᵥ s)) := by
  rw [extendedCoord_def]
  choose w hw using hU.dvd_mulVec_comp _ _ (c.extendToBMaxPlus_mapsTo hξ hE
    (Algebra.linearMap c.S (WittVector p (PreTilt A p)) ∘ₗ (c.adicBasis hϖ).coord i))
    (c.extendToBMaxPlus_apply hξ hE _) y fun j ↦ ⟨ι (x j), by simp [hy]⟩
  choose x' hx' using hN hy (funext hw)
  have hUx' : U *ᵥ ((p : BMaxPlus p ε) ^ N • (c.extendedCoord hξ hE hϖ i ∘ y)) =
      ι c.E ^ h • (ι ∘ x') := by
    rw [mulVec_smul, extendedCoord_def, funext hw]
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, hx']
    ring
  obtain ⟨s, hs⟩ := hQ x' _ (fun j ↦ mul_mem (pow_mem (natCast_mem _ p) N)
    (c.extendedCoord_mem_SB hξ hE hϖ i (y j))) hUx'
  exact ⟨_, by rw [hs, ← hUx', mulVec_smul, extendedCoord_def]⟩

/-- **Approximation.** Let `Q` span the solutions over `S_B`, let `U y = E ^ h x` with `x` over
`A_inf` and `y` over `B⁺_max`, and let `l Q = δ g`. Then for some `N`, the element `l · p ^ N x`
lies in `(δ) + (p, ξ) ^ m` for every `m`. -/
private theorem exists_natCast_pow_mul_dotProduct_sub_mem
    [IsPrecomplete (Ideal.span {(p : WittVector p (PreTilt A p)), xi p ε})
      (WittVector p (PreTilt A p))]
    (hτ : ∀ b : BMaxPlus p ε, BMaxPlus.frobenius p ε (ι τ) ^ h ∣ BMaxPlus.frobenius p ε b →
      ι τ ^ h ∣ b)
    {x : d → WittVector p (PreTilt A p)} {y : d → BMaxPlus p ε}
    (hy : U *ᵥ y = ι c.E ^ h • (ι ∘ x)) {δ : WittVector p (PreTilt A p)}
    {l g : d → WittVector p (PreTilt A p)} (hl : l ᵥ* Q = δ • g) :
    ∃ N : ℕ, ∀ m : ℕ, ∃ a, (p : WittVector p (PreTilt A p)) ^ N * (l ⬝ᵥ x) - δ * a ∈
      Ideal.span {(p : WittVector p (PreTilt A p)), xi p ε} ^ m := by
  have hϖ := c.uniformizer_ne_zero_of_associated hξ hE
  obtain ⟨N, hN⟩ := hU.exists_algebraMap_eq_natCast_pow_mul hξ hE hτ
  obtain ⟨k, hk⟩ := BMaxPlus.exists_forall_natCast_pow_mul_mem_range_of_mulVec_eq p ε hξ U
    (dvd_of_mul_right_dvd (c.associated_E_mul_frobeniusEquiv_symm_mu hE).dvd) h
  choose s hs using hU.exists_extendedCoord_span hξ hE hQ hϖ hy hN
  refine ⟨N, fun m ↦ ?_⟩
  -- expand `y` in the extended coordinates up to `p ^ (m + k)`
  obtain ⟨J, hJ⟩ := (Filter.eventually_all.mpr fun j ↦
    c.eventually_exists_sub_sum_extendedCoord_eq_natCast_pow_mul hξ hE hϖ (y j) (m + k)).exists
  choose r hr using hJ
  -- the error vector `t` satisfies `U (p ^ N p ^ (m + k) r) = E ^ h t`
  let t := (p : WittVector p (PreTilt A p)) ^ N • x - Q *ᵥ ∑ j ∈ J, (c.adicBasis hϖ).b j • s j
  have hUt : U *ᵥ ((p : BMaxPlus p ε) ^ (N + (m + k)) •
      (algebraMap (AMax p ε) (BMaxPlus p ε) ∘ r)) = ι c.E ^ h • (ι ∘ t) := by
    have hr' : (p : BMaxPlus p ε) ^ (m + k) • (algebraMap (AMax p ε) (BMaxPlus p ε) ∘ r) =
        y - ∑ j ∈ J, ι ((c.adicBasis hϖ).b j) • (c.extendedCoord hξ hE hϖ j ∘ y) :=
      funext fun i ↦ by simpa [Algebra.smul_def] using (hr i).symm
    have ht : ι ∘ t = (p : BMaxPlus p ε) ^ N • (ι ∘ x) -
        ∑ j ∈ J, ι ((c.adicBasis hϖ).b j) • (ι ∘ (Q *ᵥ s j)) := by
      ext i
      simp only [t, mulVec_sum, mulVec_smul, Function.comp_apply, Pi.sub_apply, Pi.smul_apply,
        Finset.sum_apply, smul_eq_mul, map_sub, map_mul, map_sum, map_pow, map_natCast]
    rw [pow_add, mul_smul, mulVec_smul, hr', ht, mulVec_sub, hy, mulVec_sum, smul_sub, smul_sub,
      Finset.smul_sum, Finset.smul_sum, smul_comm]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by
      rw [mulVec_smul, smul_comm, hs, smul_comm])
  refine ⟨g ⬝ᵥ ∑ j ∈ J, (c.adicBasis hϖ).b j • s j, ?_⟩
  have hlt : (p : WittVector p (PreTilt A p)) ^ N * (l ⬝ᵥ x) -
      δ * (g ⬝ᵥ ∑ j ∈ J, (c.adicBasis hϖ).b j • s j) = l ⬝ᵥ t := by
    rw [dotProduct_sub, dotProduct_mulVec, hl, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]
  rw [hlt]
  exact sum_mem fun i _ ↦ Ideal.mul_mem_left _ _ (mem_span_pow_of_mulVec_eq hξ hk hUt i)

omit hQ in
/-- If every `δ` prime to `p` that divides `l Q` divides `l · x` for the solutions `x` of
`U y = E ^ h x` over `B⁺_max`, then `Q` is nonsingular: if `l Q = 0`, then all powers of `z` divide
`τ ^ h l · x` for every `x`, so `l = 0`. -/
private theorem det_ne_zero_of_dvd_dotProduct
    [IsHausdorff (Ideal.span {(p : WittVector p (PreTilt A p)), xi p ε})
      (WittVector p (PreTilt A p))]
    (hdvd : ∀ (x : d → WittVector p (PreTilt A p)) (y : d → BMaxPlus p ε),
      U *ᵥ y = ι c.E ^ h • (ι ∘ x) → ∀ (δ : WittVector p (PreTilt A p))
        (l g : d → WittVector p (PreTilt A p)), ¬(p : WittVector p (PreTilt A p)) ∣ δ →
        l ᵥ* Q = δ • g → δ ∣ l ⬝ᵥ x) : Q.det ≠ 0 := by
  have hpp : Prime (p : WittVector p (PreTilt A p)) := prime_p_iff_isDomain.mpr inferInstance
  have hpz : ¬(p : WittVector p (PreTilt A p)) ∣ c.z := fun hdvd ↦ by
    rw [← WittVector.coeff_zero_eq_zero_iff_p_dvd p (surjective_frobenius _ p), c.z_def,
      teichmuller_coeff_zero] at hdvd
    exact c.uniformizer_ne_zero_of_associated hξ hE hdvd
  obtain ⟨W, hW⟩ := hU.exists_mul_eq
  rw [Ne, ← exists_vecMul_eq_zero_iff]
  rintro ⟨l, hl0, hl⟩
  refine hl0 (dotProduct_eq_zero_iff.mp fun x ↦ BMaxPlus.algebraMap_wittVector_injective p ε hξ ?_)
  -- `W x` solves `U y = E ^ h (τ ^ h x)`
  have hsol : U *ᵥ (W *ᵥ (ι ∘ x)) =
      ι c.E ^ h • (ι ∘ (τ ^ h • x)) := by
    rw [mulVec_mulVec_eq_smul hW]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_mul, map_pow]
    ring
  have hz := c.eq_zero_of_forall_z_pow_dvd hξ hE fun n ↦ by
    rw [← map_pow]
    exact map_dvd ι (hdvd _ _ hsol (c.z ^ n) l 0 (fun h ↦ hpz (hpp.dvd_of_dvd_pow h))
      (by rw [hl, smul_zero]))
  rw [dotProduct_smul, smul_eq_mul, map_mul, map_pow] at hz
  rw [map_zero]
  exact (mul_right_mem_nonZeroDivisors_eq_zero_iff (pow_mem
    (BMaxPlus.algebraMap_frobeniusEquiv_symm_mu_mem_nonZeroDivisors p ε hξ) h)).mp
      (by rwa [mul_comm])

end IsPeriodMatrix

end Basis

section RankOne

variable {V : Type*} [CommRing V] [IsDomain V] [ValuationRing V] [Fact ¬IsUnit (p : V)]
  [IsAdicComplete (Ideal.span {(p : V)}) V] {c : Chart p V f} {ε : PreTilt V p} [DecidableEq d]
  {G : Type*} [Monoid G] [MulSemiringAction G V]
  {hG : ∀ g : G, g • xi p ε ∈ Ideal.span {(p : WittVector p (PreTilt V p)), xi p ε}}
  {U : Matrix d d (BMaxPlus p ε)} {h : ℕ} {v : (WittVector p (PreTilt V p))ˣ}

/-- **Every period matrix has a basis.** Let `V` be a `p`-adically complete valuation ring with
`p ≠ 0` in which every nonzero element divides some power of every nonunit, for instance the ring of
integers of `ℂ_p`, and let `ξ` generate the kernel of `θ : A_inf → V`. For every period matrix `U`
of height `h` over a chart there are `Q` over `A_inf` with `det Q ≠ 0` and `Z` over `S_B` with
`U Z = E ^ h Q` such that the columns of `Q` span over `S` the `x` for which `U y = E ^ h x` has a
solution `y` over `S_B`, and such that every `δ` prime to `p` dividing `l Q` divides `l · x`
whenever `U y = E ^ h x` with `y` over `B⁺_max`. -/
theorem IsPeriodMatrix.exists_isPeriodBasis (hU : c.IsPeriodMatrix hG U h v)
    (hV : ∀ ⦃x d : V⦄, ¬IsUnit x → d ≠ 0 → ∃ n, d ∣ x ^ n) (hp : (p : V) ≠ 0)
    (hker : RingHom.ker (fontaineTheta V p) = Ideal.span {xi p ε}) :
    ∃ Q Z, c.IsPeriodBasis U h Q Z := by
  have hξ := PreTilt.isSMulRegular_xi_of_ker hp hker
  have hE := c.associated_E_xi_of_ker hker
  have hθξ := PreTilt.fontaineTheta_xi_eq_zero_of_ker hker
  have hε : PreTilt.IsPrimitiveRootSystem ε :=
    ⟨PreTilt.untilt_eq_one_of_fontaineTheta_xi_eq_zero hθξ,
      PreTilt.untilt_frobeniusEquiv_symm_ne_one_of_ker hp hker⟩
  have hnp : ¬IsUnit (p : WittVector p (PreTilt V p)) := fun h ↦
    (Fact.out : ¬IsUnit (p : V)) (by simpa using h.map (fontaineTheta V p))
  have hnξ : ¬IsUnit (xi p ε) := fun h ↦ not_isUnit_zero
    (hθξ ▸ h.map (fontaineTheta V p))
  have := PreTilt.isAdicComplete_span_pair_of_not_isUnit hV hp hnp hnξ
  have hpp : Prime (p : WittVector p (PreTilt V p)) := prime_p_iff_isDomain.mpr inferInstance
  obtain ⟨Q, Z, hZ, hUZ, hQ⟩ := exists_spanning_matrix (h := h) hξ hE (hU.mulVec_injective hξ hE)
  have hdvd (x : d → WittVector p (PreTilt V p)) (y : d → BMaxPlus p ε)
      (hy : U *ᵥ y = algebraMap _ (BMaxPlus p ε) c.E ^ h • (algebraMap _ (BMaxPlus p ε) ∘ x))
      (δ : WittVector p (PreTilt V p)) (l g : d → WittVector p (PreTilt V p))
      (hδ : ¬(p : WittVector p (PreTilt V p)) ∣ δ) (hl : l ᵥ* Q = δ • g) : δ ∣ l ⬝ᵥ x := by
    obtain ⟨N, hN⟩ := hU.exists_natCast_pow_mul_dotProduct_sub_mem hξ hE hQ
      (fun _ ↦ BMaxPlus.algebraMap_frobeniusEquiv_symm_mu_pow_dvd_of_frobenius_pow_dvd_frobenius
        hV ε hker hε.isPrimitiveRoot_untilt_frobeniusEquiv_symm) hy hl
    exact hpp.dvd_of_dvd_pow_mul_of_not_dvd WittVector.isRegular_natCast.left hδ
      (PreTilt.dvd_of_forall_exists_sub_mem_span_pow hV hnp hnξ hδ hN)
  exact ⟨Q, Z, hU.det_ne_zero_of_dvd_dotProduct hξ hE hdvd, hZ, hUZ, hQ, hdvd⟩

end RankOne

section PadicComplex

open scoped PadicComplex

/-- **Every period matrix over a chart in `W(𝓞_ℂ_p♭)` has a basis**, for a primitive system `ε` of
`p`-power roots of unity and the action of `Gal(PadicAlgCl p / ℚ_[p])` on `𝓞_ℂ_p`. -/
theorem IsPeriodMatrix.exists_isPeriodBasis_padicComplexInt [DecidableEq d]
    {c : Chart p 𝓞_ℂ_[p] f} {ε : PreTilt 𝓞_ℂ_[p] p} (hε : ε.IsPrimitiveRootSystem)
    {U : Matrix d d (BMaxPlus p ε)} {h : ℕ} {v : (WittVector p (PreTilt 𝓞_ℂ_[p] p))ˣ}
    (hU : c.IsPeriodMatrix (G := PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
      (smul_xi_mem_span_pair (PadicComplexInt.ker_fontaineTheta_eq_span_xi hε)) U h v) :
    ∃ Q Z, c.IsPeriodBasis U h Q Z :=
  hU.exists_isPeriodBasis
    (fun _ _ ↦
      (_root_.PadicComplexInt.integers_normedFieldValuation p).exists_dvd_pow_of_not_isUnit)
    (NeZero.ne _) (PadicComplexInt.ker_fontaineTheta_eq_span_xi hε)

end PadicComplex

end TauCeti.Perfectoid.Chart
