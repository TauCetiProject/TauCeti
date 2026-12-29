/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.RingTheory.Perfectoid.Chart.BMaxPlus
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.PadicComplex

import TauCeti.Algebra.Prime.Basic
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.LinearIndependent.ExtendedCoordinates
import TauCeti.LinearAlgebra.Matrix.Determinant.LeftKernel
import TauCeti.LinearAlgebra.Matrix.MulVec.Solution
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Basic
import TauCeti.RingTheory.Perfectoid.Ainf
import TauCeti.RingTheory.Perfectoid.AMax.IdealEnvelope.Divisibility
import TauCeti.RingTheory.Perfectoid.AMax.IdealEnvelope.FrobeniusEquation
import TauCeti.RingTheory.Perfectoid.AMax.IdealEnvelope.Mu.Principal
import TauCeti.RingTheory.Perfectoid.PeriodRing.Period.Descent
import TauCeti.RingTheory.Regular.Pair

/-!
# Period matrices over a chart and their bases

Let `c` be a chart in `A_inf = W(A♭)` (`TauCeti.Perfectoid.Chart`) with ring `S = c.S`, `z = c.z`
and `E = c.E`, let `ε ∈ A♭` with `μ = [ε] - 1` and `τ = φ⁻¹(μ)`, and let `S_B ⊆ B⁺_max` be the ring
`c.SB`. Let a monoid `G` act on `A` by ring endomorphisms; in the main example `A` is the ring of
integers of `ℂ_p` and `G = Gal(PadicAlgCl p / ℚ_[p])`. The results suppose that `p, E` is
weakly regular in `A_inf` and that the map `θ : A_inf → A` kills `ξ = xi p ε`. The first condition
holds if `p` is a nonzerodivisor of `A` (`TauCeti.Perfectoid.Chart.isWeaklyRegular_natCast_E`), and
the second makes `ξ` a unit multiple of `E`
(`TauCeti.Perfectoid.Chart.associated_E_xi_of_fontaineTheta_xi_eq_zero`).

A *period matrix* of height `h` is a square matrix `U` over `B⁺_max` that divides `(E τ) ^ h`, whose
Frobenius is `v U F` with a unit `v` of `A_inf` and a matrix `F` over `S_B` that is left invertible
over `B⁺_max`, on which the elements of `G` fixing the chart act through matrices over `A_inf`, and
such that the condition `E ^ h ∣ U y` is preserved when the extension to `B⁺_max` of an `S`-linear
endomorphism of `A_inf` is applied to the coordinates of `y`. Such matrices arise from bases of
invariant periods of crystalline lattices, and the vectors `x` over `A_inf` with `U y = E ^ h x` for
some `y` over `S_B` are the candidates for the elements of the Breuil–Kisin module of the lattice.

The main result is that, if `A` is a valuation ring of rank one with `p ≠ 0` and `ξ` generates
`ker θ`, these vectors form a free `S`-module whose rank is the size of `U`: there are a matrix `Q`
over `A_inf` with `det Q ≠ 0` and a matrix `Z` over `S_B` with `U Z = E ^ h Q` such that the vectors
in question are the `Q s` with `s` over `S`. Moreover `Q` controls the divisibility of the solutions
`x` for which `y` is only defined over `B⁺_max`.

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

* `TauCeti.Perfectoid.Chart.IsPeriodMatrix.mulVec_injective`: if `p, E` is weakly regular and `θ`
  kills `ξ`, a period matrix is injective on vectors over `B⁺_max`.
* `TauCeti.Perfectoid.Chart.IsPeriodMatrix.dvd_mulVec_extendToBMaxPlus_comp`: if `p, E` is weakly
  regular, `E ^ h ∣ U y` implies `E ^ h ∣ U ĝ(y)` for the extension `ĝ` of an `S`-linear
  endomorphism `g` of `A_inf`.
* `TauCeti.Perfectoid.Chart.IsPeriodMatrix.exists_isPeriodBasis`: if `ξ` generates `ker θ`, every
  period matrix over a `p`-adically complete valuation ring of rank one with `p ≠ 0` has a basis.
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

open _root_.WittVector Matrix RingTheory.Sequence TauCeti.periodMaxEnvelopeOfIdeal
open scoped TauCeti.Perfectoid.ACris

namespace TauCeti.Perfectoid.Chart

variable {p : ℕ} [Fact p.Prime] {f : ℕ} {d : Type*} [Fintype d]

variable {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)] [IsAdicComplete (Ideal.span {(p : A)}) A]
  (c : Chart p A f) {ε : PreTilt A p}

/-- The map `A_inf → B⁺_max`. -/
local notation "ι" => algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A)

/-- The element `τ = φ⁻¹(μ)` of `A_inf`. -/
local notation "τ" => RingEquiv.symm (frobeniusEquiv p (PreTilt A p)) (mu p ε)

/-- The Frobenius of `B⁺_max` commutes with the product of a matrix and a vector. -/
private theorem frobenius_mulVec {l : Type*} (M : Matrix l d (BMaxPlus p A)) (y : d → BMaxPlus p A)
    (i : l) : BMaxPlus.frobenius p A ((M *ᵥ y) i) =
      (M.map (BMaxPlus.frobenius p A) *ᵥ (BMaxPlus.frobenius p A ∘ y)) i :=
  RingHom.map_mulVec (BMaxPlus.frobenius p A : BMaxPlus p A →+* BMaxPlus p A) M y i

section Kernel

variable
  (hpE : IsWeaklyRegular (WittVector p (PreTilt A p)) [(p : WittVector p (PreTilt A p)), c.E])
  (hξ : fontaineTheta A p (xi p ε) = 0)

include c hξ

/-- If `θ` kills `ξ`, then `ξ` generates the kernel of `θ`. -/
private theorem ker_fontaineTheta_eq_span_xi :
    RingHom.ker (fontaineTheta A p) = Ideal.span {xi p ε} := by
  obtain ⟨u, hu⟩ := c.associated_E_xi_of_fontaineTheta_xi_eq_zero hξ
  rw [c.ker_fontaineTheta_eq_span_E, ← hu, Ideal.span_singleton_mul_right_unit u.isUnit]

/-- If `θ` kills `ξ`, then `ker θ + (p) = (p, ξ)`. -/
private theorem ker_sup_span_natCast :
    RingHom.ker (fontaineTheta A p) ⊔ Ideal.span {(p : WittVector p (PreTilt A p))} =
      Ideal.span {(p : WittVector p (PreTilt A p)), xi p ε} := by
  rw [c.ker_fontaineTheta_eq_span_xi hξ, sup_comm, ← Ideal.span_insert]

include hpE

/-- If `p, E` is weakly regular and `θ` kills `ξ`, then `ξ` is regular modulo `p`. -/
private theorem isSMulRegular_xi : IsSMulRegular (WittVector p (PreTilt A p) ⧸
    Ideal.span {(p : WittVector p (PreTilt A p))}) (xi p ε) := by
  have hdvd := (c.associated_E_xi_of_fontaineTheta_xi_eq_zero hξ).symm.dvd
  have h := (hpE.of_dvd_right hdvd).isSMulRegular_quotient_pow_smul_top_left 1
  rwa [pow_one, smul_eq_mul, Ideal.mul_top] at h

/-- If `p, E` is weakly regular, `θ` kills `ξ` and `A_inf` is `(p, ξ)`-adically separated, then
`A_inf` embeds in `B⁺_max`. -/
private theorem algebraMap_bMaxPlus_injective
    [IsHausdorff (Ideal.span {(p : WittVector p (PreTilt A p)), xi p ε})
      (WittVector p (PreTilt A p))] :
    Function.Injective (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A)) := by
  have : IsHausdorff (RingHom.ker (fontaineTheta A p) ⊔
      Ideal.span {(p : WittVector p (PreTilt A p))}) (WittVector p (PreTilt A p)) :=
    c.ker_sup_span_natCast hξ ▸ inferInstance
  rw [IsScalarTower.algebraMap_eq _ (AMax p A)]
  exact (BMaxPlus.algebraMap_injective p A).comp (Completion.algebraMap_injective
    (ξ := ⟨c.E, c.fontaineTheta_E⟩) c.ker_fontaineTheta_eq_span_E hpE)

end Kernel

section Defs

variable [DecidableEq d]

variable (ε) in
/-- A square matrix `U` over `B⁺_max` is a *period matrix of height `h` with Frobenius factor `v`*,
for a chart `c`, an element `ε` of `A♭` and a monoid `G` acting on `A`, and hence on `B⁺_max`, if it
divides `(E τ) ^ h` with `τ = φ⁻¹(μ)`, its Frobenius is `v U F` with `F` over `S_B` left invertible
over `B⁺_max`, the elements of `G` fixing the chart act on it through matrices over `A_inf`, and the
extensions to `B⁺_max` of the `S`-linear endomorphisms of `A_inf` preserve the vectors `y` with
`E ^ h ∣ U y`. -/
structure IsPeriodMatrix (G : Type*) [Monoid G] [MulSemiringAction G A]
    (U : Matrix d d (BMaxPlus p A)) (h : ℕ) (v : (WittVector p (PreTilt A p))ˣ) : Prop where
  /-- `U` divides the scalar matrix `(E τ) ^ h`. -/
  exists_mul_eq : ∃ W : Matrix d d (BMaxPlus p A),
    U * W = ι (c.E * τ) ^ h • (1 : Matrix d d _)
  /-- `φ(U) = v U F` for a matrix `F` over `S_B` with a left inverse over `B⁺_max`. -/
  exists_map_frobenius_eq : ∃ F F' : Matrix d d (BMaxPlus p A), (∀ i j, F i j ∈ c.SB) ∧
    F' * F = 1 ∧ U.map (BMaxPlus.frobenius p A) = ι (v : WittVector p (PreTilt A p)) • (U * F)
  /-- If `g` fixes the constants of the chart and `θ(z)` (over `𝓞_ℂ_[p]` this is
  `TauCeti.PadicComplexInt.FixesConstAndThetaZ`), then `U = R g(U)` with `R` over `A_inf`. -/
  exists_eq_mul_map (g : G)
    (hconst : ∀ x : frobeniusFixedSubring (PreTilt A p) p f, g • (x : PreTilt A p) = x)
    (hz : g • fontaineTheta A p c.z = fontaineTheta A p c.z) :
    ∃ R : Matrix d d (WittVector p (PreTilt A p)),
      U = R.map ι * U.map (g • ·)
  /-- If `T` is the extension to `B⁺_max` of an `S`-linear endomorphism of `A_inf` and `E ^ h`
  divides `U y`, then it divides `U T(y)`, where `T` is applied to each coordinate. -/
  dvd_mulVec_comp (g : Module.End c.S (WittVector p (PreTilt A p)))
    (T : Module.End c.S (BMaxPlus p A))
    (hT : Set.MapsTo T (Set.range (algebraMap (AMax p A) (BMaxPlus p A)))
      (Set.range (algebraMap (AMax p A) (BMaxPlus p A))))
    (hTg : ∀ a, T (ι a) = ι (g a)) (y : d → BMaxPlus p A)
    (hy : ∀ i, ι c.E ^ h ∣ (U *ᵥ y) i) (i : d) : ι c.E ^ h ∣ (U *ᵥ (T ∘ y)) i

/-- Matrices `Q` over `A_inf` and `Z` over `B⁺_max` form a *basis* of the matrix `U` of height `h`
if `Q` is nonsingular, `Z` has its entries in `S_B` and `U Z = E ^ h Q`, the vectors `x` over
`A_inf` with `U y = E ^ h x` for some `y` over `S_B` are `S`-combinations of the columns of `Q`,
and every `δ` prime to `p` that divides a row `l Q` divides `l · x` for the solutions `x` of
`U y = E ^ h x` with `y` over `B⁺_max`. -/
structure IsPeriodBasis (U : Matrix d d (BMaxPlus p A)) (h : ℕ)
    (Q : Matrix d d (WittVector p (PreTilt A p))) (Z : Matrix d d (BMaxPlus p A)) : Prop where
  /-- `Q` is nonsingular. -/
  det_ne_zero : Q.det ≠ 0
  /-- The entries of `Z` lie in `S_B`. -/
  mem_SB (i j : d) : Z i j ∈ c.SB
  /-- `U Z = E ^ h Q` over `B⁺_max`. -/
  mul_eq : U * Z = ι c.E ^ h • Q.map ι
  /-- If `U y = E ^ h x` with `x` over `A_inf` and `y` over `S_B`, then `x = Q s` with `s` over
  `S`. -/
  exists_mulVec_eq (x : d → WittVector p (PreTilt A p)) (y : d → BMaxPlus p A)
    (hy : ∀ i, y i ∈ c.SB) (h : U *ᵥ y = ι c.E ^ h • (ι ∘ x)) :
    ∃ s : d → c.S, (Q *ᵥ fun i ↦ (s i : WittVector p (PreTilt A p))) = x
  /-- If `U y = E ^ h x` with `y` over `B⁺_max`, `p ∤ δ` and `l Q = δ g`, then `δ ∣ l · x`. -/
  dvd_dotProduct (x : d → WittVector p (PreTilt A p)) (y : d → BMaxPlus p A)
    (h : U *ᵥ y = ι c.E ^ h • (ι ∘ x)) (δ : WittVector p (PreTilt A p))
    (l g : d → WittVector p (PreTilt A p)) (hδ : ¬(p : WittVector p (PreTilt A p)) ∣ δ)
    (hl : l ᵥ* Q = δ • g) : δ ∣ l ⬝ᵥ x

end Defs

/-! ### Solutions of `U y = E ^ h x` -/

section Solutions

variable {c} {U : Matrix d d (BMaxPlus p A)} {h : ℕ}
  (hpE : IsWeaklyRegular (WittVector p (PreTilt A p)) [(p : WittVector p (PreTilt A p)), c.E])
  (hξ : fontaineTheta A p (xi p ε) = 0)

namespace IsPeriodMatrix

variable [DecidableEq d] {G : Type*} [Monoid G] [MulSemiringAction G A]
  {v : (WittVector p (PreTilt A p))ˣ} (hU : c.IsPeriodMatrix ε G U h v)

include hU hpE

/-- If `E ^ h` divides `U y` for a period matrix `U` of height `h`, then it divides `U ĝ(y)` for the
extension `ĝ` to `B⁺_max` of an `S`-linear endomorphism `g` of `A_inf`, applied to each
coordinate. -/
theorem dvd_mulVec_extendToBMaxPlus_comp (g : Module.End c.S (WittVector p (PreTilt A p)))
    {y : d → BMaxPlus p A} (hy : ∀ i, ι c.E ^ h ∣ (U *ᵥ y) i) (i : d) :
    ι c.E ^ h ∣ (U *ᵥ (c.extendToBMaxPlus hpE g ∘ y)) i :=
  hU.dvd_mulVec_comp g _ (c.extendToBMaxPlus_mapsTo hpE g) (c.extendToBMaxPlus_apply hpE g)
    y hy i

include hξ

/-- If `p, E` is weakly regular and `θ` kills `ξ`, then a period matrix is injective on vectors over
`B⁺_max`. -/
theorem mulVec_injective : Function.Injective U.mulVec := by
  obtain ⟨W, hW⟩ := hU.exists_mul_eq
  refine mulVec_injective_of_mul_eq_smul_one (IsRegular.pow h ?_).left hW
  rw [map_mul]
  exact (c.isRegular_algebraMap_E hpE).mul (isRegular_iff_mem_nonZeroDivisors.mpr
    (Completion.algebraMap_frobeniusEquiv_symm_mu_mem_nonZeroDivisors
      (c.ker_fontaineTheta_eq_span_xi hξ) (c.isSMulRegular_xi hpE hξ)))

/-- One power `p ^ m` puts into the image of `A_max` all `w` with `U ĝ(y) = E ^ h w`, where `y`
solves `U y = E ^ h x` with `x` over `A_inf` and `ĝ` is the extension of an `S`-linear endomorphism
of `A_inf`. -/
private theorem exists_natCast_pow_mul_mem_range :
    ∃ m : ℕ, ∀ {x : d → WittVector p (PreTilt A p)} {y w : d → BMaxPlus p A}
      {g : Module.End c.S (WittVector p (PreTilt A p))}, U *ᵥ y = ι c.E ^ h • (ι ∘ x) →
      U *ᵥ (c.extendToBMaxPlus hpE g ∘ y) = ι c.E ^ h • w →
      ∀ i, (p : BMaxPlus p A) ^ m * w i ∈ (algebraMap (AMax p A) (BMaxPlus p A)).range := by
  obtain ⟨W, hW⟩ := hU.exists_mul_eq
  have hμ := (c.associated_E_mul_frobeniusEquiv_symm_mu
    (c.associated_E_xi_of_fontaineTheta_xi_eq_zero hξ)).dvd
  obtain ⟨n, hn⟩ :=
    Completion.exists_forall_natCast_pow_mul_mem_range_of_mulVec_eq
      (c.ker_fontaineTheta_eq_span_xi hξ) (c.isSMulRegular_xi hpE hξ) W hμ h
  obtain ⟨k, hk⟩ := Completion.exists_forall_natCast_pow_mul_mem_range_of_mulVec_eq
      (c.ker_fontaineTheta_eq_span_xi hξ) (c.isSMulRegular_xi hpE hξ) U
    (dvd_of_mul_right_dvd hμ) h
  refine ⟨k + n, fun {x y w g} hy hw i ↦ ?_⟩
  -- `W` inverts `U` up to `(E τ) ^ h`, so `p ^ n y` is integral, and so is its image under `ĝ`
  have hWU : W *ᵥ (U *ᵥ y) = ι (c.E * τ) ^ h • y :=
    hU.mulVec_injective hpE hξ (by rw [mulVec_mulVec_eq_smul_of_mul_eq_smul hW, mulVec_smul])
  have hUy (j : d) : (U *ᵥ y) j ∈ (algebraMap (AMax p A) (BMaxPlus p A)).range := by
    rw [hy]
    exact ⟨algebraMap _ _ (c.E ^ h * x j), by simp [← IsScalarTower.algebraMap_apply]⟩
  have hgy (j : d) : (p : BMaxPlus p A) ^ n * c.extendToBMaxPlus hpE g (y j) ∈
      (algebraMap (AMax p A) (BMaxPlus p A)).range := by
    rw [← c.extendToBMaxPlus_apply_mul_of_mem_SB hpE g (pow_mem (natCast_mem _ p) n)]
    exact c.extendToBMaxPlus_mapsTo hpE g (hn hWU hUy j)
  rw [pow_add, mul_assoc]
  exact hk (y := (p : BMaxPlus p A) ^ n • (c.extendToBMaxPlus hpE g ∘ y))
    (w := (p : BMaxPlus p A) ^ n • w) (by rw [mulVec_smul, hw, smul_comm]) hgy i

/-- If `φ(U) = v U F`, `U y = E ^ h x` and `φ(x') = v E ^ h x`, then `U a = r x'` implies
`F φ(a) = φ(r) y`. -/
private theorem mulVec_frobenius_eq_smul {F : Matrix d d (BMaxPlus p A)}
    (hUF : U.map (BMaxPlus.frobenius p A) = ι (v : WittVector p (PreTilt A p)) • (U * F))
    {x x' : d → WittVector p (PreTilt A p)} {y a : d → BMaxPlus p A} {r : BMaxPlus p A}
    (hx' : ∀ i, WittVector.frobenius (x' i) = v * c.E ^ h * x i)
    (hy : U *ᵥ y = ι c.E ^ h • (ι ∘ x)) (ha : U *ᵥ a = r • (ι ∘ x')) :
    F *ᵥ (BMaxPlus.frobenius p A ∘ a) = BMaxPlus.frobenius p A r • y := by
  refine hU.mulVec_injective hpE hξ (funext fun i ↦ (v.isUnit.map ι).isRegular.left ?_)
  -- cancel `v` in `v U F φ(a) = φ(r) v E ^ h x = φ(r) v U y`
  have h1 := congrArg (BMaxPlus.frobenius p A) (congrFun ha i)
  have h2 := congrFun hy i
  rw [frobenius_mulVec, hUF, smul_mulVec, ← mulVec_mulVec] at h1
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_mul, map_pow, mulVec_smul,
    BMaxPlus.frobenius_algebraMap_wittVector, hx'] at h1 h2 ⊢
  rw [h1, h2]
  ring

/-- **Descent along Frobenius.** Let `U y = E ^ h x` with `x` over `A_inf`, and let
`U ĝ(y) = E ^ h w` for the extension `ĝ` of an `S`-linear endomorphism. Then there are `x'`, `y'`,
`g'`, `w'` satisfying the same equations with `φ(w') = v E ^ h w`: take `x' = φ⁻¹(v E ^ h x)` and
`g' = φ⁻¹ g φ`. -/
private theorem exists_frobenius_preimage [IsDomain (PreTilt A p)]
    (hτ : ∀ b : BMaxPlus p A, BMaxPlus.frobenius p A (ι τ) ^ h ∣ BMaxPlus.frobenius p A b →
      ι τ ^ h ∣ b)
    {x : d → WittVector p (PreTilt A p)} {y w : d → BMaxPlus p A}
    {g : Module.End c.S (WittVector p (PreTilt A p))} (hy : U *ᵥ y = ι c.E ^ h • (ι ∘ x))
    (hw : U *ᵥ (c.extendToBMaxPlus hpE g ∘ y) = ι c.E ^ h • w) :
    ∃ (x' : d → WittVector p (PreTilt A p)) (y' w' : d → BMaxPlus p A)
      (g' : Module.End c.S (WittVector p (PreTilt A p))), U *ᵥ y' = ι c.E ^ h • (ι ∘ x') ∧
      U *ᵥ (c.extendToBMaxPlus hpE g' ∘ y') = ι c.E ^ h • w' ∧
      ∀ i, BMaxPlus.frobenius p A (w' i) = ι v * ι c.E ^ h * w i := by
  obtain ⟨W, hW⟩ := hU.exists_mul_eq
  obtain ⟨F, F', hF, hF', hUF⟩ := hU.exists_map_frobenius_eq
  let x' (i : d) := (frobeniusEquiv p (PreTilt A p)).symm (v * c.E ^ h * x i)
  have hx' i : WittVector.frobenius (x' i) = v * c.E ^ h * x i := by
    rw [← WittVector.frobeniusEquiv_apply, RingEquiv.apply_symm_apply]
  -- the entries of `W x'` are divisible by `τ ^ h`, since `U W = (E τ) ^ h`
  rw [map_mul, mul_pow] at hW
  have hWx := mulVec_mulVec_eq_smul_of_mul_eq_smul hW (ι ∘ x')
  obtain ⟨y', hy'⟩ := exists_mulVec_eq_smul_of_map_mulVec hWx hF'
    (fun b hb ↦ hτ b (by rwa [← map_pow]))
    (pow_mem (Completion.algebraMap_frobeniusEquiv_symm_mu_mem_nonZeroDivisors
      (c.ker_fontaineTheta_eq_span_xi hξ) (c.isSMulRegular_xi hpE hξ)) h)
    (hU.mulVec_frobenius_eq_smul hpE hξ hUF hx' hy hWx)
  obtain ⟨g', -, hg'⟩ := c.exists_frobenius_extendToBMaxPlus_eq hpE g
  choose w' hw' using hU.dvd_mulVec_extendToBMaxPlus_comp hpE g' (y := y')
    fun i ↦ ⟨ι (x' i), by simp [hy']⟩
  refine ⟨x', y', w', g', hy', funext hw', fun i ↦ ?_⟩
  -- `ĝ` is linear over `S_B`, which contains the entries of `F` and `φ(E)`
  have hφE : BMaxPlus.frobenius p A (ι c.E ^ h) ∈ c.SB := by
    rw [map_pow]
    exact pow_mem (c.frobenius_mem_SB hpE (c.algebraMap_E_mem_SB)) h
  have hgF : F *ᵥ (c.extendToBMaxPlus hpE g ∘ BMaxPlus.frobenius p A ∘ y') =
      BMaxPlus.frobenius p A (ι c.E ^ h) • (c.extendToBMaxPlus hpE g ∘ y) := by
    ext j
    have h1 := congrArg (c.extendToBMaxPlus hpE g)
      (congrFun (hU.mulVec_frobenius_eq_smul hpE hξ hUF hx' hy hy') j)
    simpa only [mulVec, dotProduct, map_sum, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      c.extendToBMaxPlus_apply_mul_of_mem_SB hpE g (hF _ _),
      c.extendToBMaxPlus_apply_mul_of_mem_SB hpE g hφE] using h1
  -- apply `φ` to the equation of `w'` and cancel the unit `φ(E) ^ h`
  have hunit : IsUnit (BMaxPlus.frobenius p A (ι c.E ^ h)) := by
    rw [map_pow, BMaxPlus.frobenius_algebraMap_wittVector]
    exact (c.isUnit_algebraMap_frobenius_E).pow h
  have hcomm : BMaxPlus.frobenius p A ∘ c.extendToBMaxPlus hpE g' ∘ y' =
      c.extendToBMaxPlus hpE g ∘ BMaxPlus.frobenius p A ∘ y' := funext fun j ↦ hg' (y' j)
  have h2 := congrArg (BMaxPlus.frobenius p A) (hw' i)
  rw [frobenius_mulVec, hcomm, hUF, smul_mulVec, ← mulVec_mulVec, hgF, mulVec_smul, hw,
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
    (hτ : ∀ b : BMaxPlus p A, BMaxPlus.frobenius p A (ι τ) ^ h ∣ BMaxPlus.frobenius p A b →
      ι τ ^ h ∣ b) :
    ∃ N : ℕ, ∀ {x : d → WittVector p (PreTilt A p)} {y w : d → BMaxPlus p A}
      {g : Module.End c.S (WittVector p (PreTilt A p))}, U *ᵥ y = ι c.E ^ h • (ι ∘ x) →
      U *ᵥ (c.extendToBMaxPlus hpE g ∘ y) = ι c.E ^ h • w →
      ∀ i, ∃ a, ι a = (p : BMaxPlus p A) ^ N * w i := by
  obtain ⟨m, hm⟩ := hU.exists_natCast_pow_mul_mem_range hpE hξ
  obtain ⟨η, hη⟩ := (c.associated_E_xi_of_fontaineTheta_xi_eq_zero hξ).dvd
  -- the contraction principle applies to the multiples `p ^ m w i` of the entries of all such `w`
  let V : Set (BMaxPlus p A) := {b | ∃ (x : d → WittVector p (PreTilt A p))
    (y w : d → BMaxPlus p A) (g : Module.End c.S (WittVector p (PreTilt A p))) (i : d),
    U *ᵥ y = ι c.E ^ h • (ι ∘ x) ∧ U *ᵥ (c.extendToBMaxPlus hpE g ∘ y) = ι c.E ^ h • w ∧
      (p : BMaxPlus p A) ^ m * w i = b}
  have hV : V ⊆ Set.range (algebraMap (AMax p A) (BMaxPlus p A)) := by
    rintro _ ⟨x, y, w, g, i, hy, hw, rfl⟩
    exact hm hy hw i
  have hVφ : ∀ b ∈ V, ∃ b' ∈ V, ι (xi p ε) ^ h * b =
      ι (η ^ h * ↑v⁻¹) * BMaxPlus.frobenius p A b' := by
    rintro _ ⟨x, y, w, g, i, hy, hw, rfl⟩
    obtain ⟨x', y', w', g', hy', hw', hφ⟩ := hU.exists_frobenius_preimage hpE hξ hτ hy hw
    refine ⟨_, ⟨x', y', w', g', i, hy', hw', rfl⟩, ?_⟩
    have hv : ι (↑v⁻¹ : WittVector p (PreTilt A p)) * ι v = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    simp only [hη, map_mul, map_pow, map_natCast, hφ]
    linear_combination (-(ι η ^ h * (p : BMaxPlus p A) ^ m * ι c.E ^ h * w i)) * hv
  refine ⟨h + 1 + m, fun {x y w g} hy hw i ↦ ?_⟩
  obtain ⟨a, ha⟩ := Completion.exists_algebraMap_eq_natCast_pow_mul_of_frobenius
    (c.ker_fontaineTheta_eq_span_xi hξ) (φ := (AMax.frobenius p A : AMax p A →+* AMax p A))
    (AMax.frobenius_algebraMap p) (c.isSMulRegular_xi hpE hξ) hV
    (by simpa only [BMaxPlus.frobenius_def, Localization.coe_awayNatCastMapₐ] using hVφ)
    ⟨x, y, w, g, i, hy, hw, rfl⟩
  exact ⟨a, by rw [ha, pow_add _ _ m, mul_assoc]⟩

end IsPeriodMatrix

end Solutions

/-! ### The module of solutions over `S_B` -/

section Module

variable [IsDomain (PreTilt A p)]

/-- The `x` over `A_inf` for which `U y = E ^ h x` has a solution `y` over `S_B`. -/
private def solutions (U : Matrix d d (BMaxPlus p A)) (h : ℕ) :
    Submodule c.S (d → WittVector p (PreTilt A p)) where
  carrier := {x | ∃ y : d → c.SB, (U *ᵥ fun i ↦ (y i : BMaxPlus p A)) = ι c.E ^ h • (ι ∘ x)}
  add_mem' := by
    rintro _ _ ⟨y₁, e₁⟩ ⟨y₂, e₂⟩
    refine ⟨y₁ + y₂, (mulVec_add U _ _).trans (funext fun i ↦ ?_)⟩
    simp [e₁, e₂, mul_add]
  zero_mem' := ⟨0, funext fun i ↦ by simp [mulVec, dotProduct]⟩
  smul_mem' s x := by
    rintro ⟨y, e⟩
    refine ⟨s • y, (mulVec_smul U s _).trans (funext fun i ↦ ?_)⟩
    simp only [e, Pi.smul_apply, Function.comp_apply]
    simp only [Algebra.smul_def, algebraMap_S_eq, map_mul, Algebra.algebraMap_ofSubsemiring_apply]
    ring

variable {c} {U : Matrix d d (BMaxPlus p A)} {h : ℕ}
  (hpE : IsWeaklyRegular (WittVector p (PreTilt A p)) [(p : WittVector p (PreTilt A p)), c.E])
  (hξ : fontaineTheta A p (xi p ε) = 0) (hinj : Function.Injective U.mulVec)

include hpE hξ

include hinj in
/-- The rank over `S` of the module of solutions is at most the size of `U`, because the
coordinates of the chart extend to `B⁺_max` and `x` and `y` satisfy the same relations. -/
private theorem rank_solutions_le
    [IsHausdorff (Ideal.span {(p : WittVector p (PreTilt A p)), xi p ε})
      (WittVector p (PreTilt A p))] :
    Module.rank c.S (c.solutions U h) ≤ Fintype.card d := by
  have hϖ := c.uniformizer_ne_zero_of_isWeaklyRegular hpE
  choose y hy using fun x : c.solutions U h ↦ x.property
  refine rank_le_card_of_extended_coordinates (c.adicBasis hϖ).coord (c.extendedCoord hpE hϖ)
    (fun _ ↦ (c.adicBasis hϖ).eq_zero_of_forall_coord_eq_zero)
    (fun i a ↦ by rw [c.extendedCoord_algebraMap, algebraMap_S_eq])
    (fun i _ hb ↦ c.extendedCoord_mul_of_mem_SB hpE hϖ i hb) y fun {b a} ↦ ?_
  have hsum : U *ᵥ (∑ j : b, a j • fun k ↦ (y j k : BMaxPlus p A)) =
      ι c.E ^ h • (ι ∘ ∑ j : b, a j • (j.val : d → WittVector p (PreTilt A p))) := by
    ext i
    simp only [mulVec_sum, mulVec_smul, hy, Finset.sum_apply, Pi.smul_apply, Function.comp_apply,
      map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Algebra.smul_def, map_mul]
    exact mul_left_comm _ _ _
  rw [← hinj.eq_iff, hsum, mulVec_zero]
  refine ⟨fun h0 ↦ funext fun k ↦ c.algebraMap_bMaxPlus_injective hpE hξ
    (((c.isRegular_algebraMap_E hpE).pow h).left ?_), fun h0 ↦ by rw [h0]; ext; simp⟩
  simpa using congrFun h0 k

omit hξ in
/-- The solutions are saturated for `p`, so `z` is regular on the module of solutions modulo
`p`. -/
private theorem isSMulRegular_quotSMulTop_solutions :
    IsSMulRegular (QuotSMulTop (p : c.S) (c.solutions U h)) (⟨c.z, c.z_mem_S⟩ : c.S) := by
  have hz := isSMulRegular_quotSMulTop_iff.mp
    (c.isSMulRegular_quotSMulTop_z (c.uniformizer_ne_zero_of_isWeaklyRegular hpE))
  have hcop (a a' : WittVector p (PreTilt A p)) (h : algebraMap c.S _ ⟨c.z, c.z_mem_S⟩ * a =
      algebraMap c.S _ (p : c.S) * a') : algebraMap c.S _ (p : c.S) ∣ a := by
    obtain ⟨w, -, hw⟩ := hz a a' h.symm
    exact ⟨w, hw.symm⟩
  refine isSMulRegular_quotSMulTop_iff.mpr fun ⟨x, y, hy⟩ b hb ↦ ?_
  obtain ⟨w, yw, hw, hxw⟩ := exists_eq_smul_of_mem_subalgebra_of_smul_eq_smul
    (c.inv_natCast_mem_SB) (by rw [map_natCast, IsUnit.val_inv_mul]) hcop hy
    (congrArg Subtype.val hb).symm
  exact ⟨⟨w, yw, hw⟩, Submodule.mem_top, Subtype.ext hxw.symm⟩

include hinj in
/-- The solutions `x` of `U y = E ^ h x` with `y` over `S_B` are the `S`-combinations of the columns
of a square matrix `Q` over `A_inf`, for which `U Z = E ^ h Q` with `Z` over `S_B`. -/
private theorem exists_spanning_matrix
    [IsHausdorff (Ideal.span {(p : WittVector p (PreTilt A p)), xi p ε})
      (WittVector p (PreTilt A p))] :
    ∃ (Q : Matrix d d (WittVector p (PreTilt A p))) (Z : Matrix d d (BMaxPlus p A)),
      (∀ i j, Z i j ∈ c.SB) ∧ U * Z = ι c.E ^ h • Q.map ι ∧
      ∀ (x : d → WittVector p (PreTilt A p)) (y : d → BMaxPlus p A), (∀ i, y i ∈ c.SB) →
        U *ᵥ y = ι c.E ^ h • (ι ∘ x) →
        ∃ s : d → c.S, (Q *ᵥ fun i ↦ (s i : WittVector p (PreTilt A p))) = x := by
  have hrank := rank_solutions_le (h := h) hpE hξ hinj
  have hcomplete : IsAdicComplete (IsLocalRing.maximalIdeal c.S) c.S :=
    c.maximalIdeal_S ▸ c.isAdicComplete_S
  have hp : IsSMulRegular (c.solutions U h) (p : c.S) := fun a b hab ↦
    Subtype.ext (funext fun i ↦ WittVector.isSMulRegular_p_of_isReduced (R := PreTilt A p) c.S
      (congrFun (congrArg Subtype.val hab) i))
  obtain ⟨_, _⟩ := free_and_finite_of_isAdicComplete_of_rank_lt_aleph0 c.maximalIdeal_S (.inr hp)
    (isSMulRegular_quotSMulTop_solutions hpE) (hrank.trans_lt (Cardinal.natCast_lt_aleph0))
  let b := Module.finBasis c.S (c.solutions U h)
  obtain ⟨Q, Z, hZ, hUZ, hQ⟩ :=
    b.exists_spanning_matrix_of_mulVec_eq_smul hrank fun k ↦ (b k).property
  exact ⟨Q, Z, hZ, hUZ, fun x y hy hx ↦ hQ x ⟨fun i ↦ ⟨y i, hy i⟩, hx⟩⟩

end Module

/-! ### Existence of a basis -/

section Basis

variable [DecidableEq d] {c} {G : Type*} [Monoid G] [MulSemiringAction G A]
  {U : Matrix d d (BMaxPlus p A)} {h : ℕ} {v : (WittVector p (PreTilt A p))ˣ}

omit [DecidableEq d] in
/-- If `p ^ k` clears the denominators of the solutions of `U y = E ^ h w` with `y` over `A_max`,
and `U (p ^ (N + (m + k)) r) = E ^ h t` with `r` over `A_max` and `t` over `A_inf`, then `t` lies in
`(p, ξ) ^ m`. -/
private theorem mem_span_pow_of_mulVec_eq
    (hpE : IsWeaklyRegular (WittVector p (PreTilt A p)) [(p : WittVector p (PreTilt A p)), c.E])
    (hξ : fontaineTheta A p (xi p ε) = 0) {k N m : ℕ}
    (hk : ∀ {y w : d → BMaxPlus p A}, U *ᵥ y = ι c.E ^ h • w →
      (∀ i, y i ∈ (algebraMap (AMax p A) (BMaxPlus p A)).range) →
      ∀ i, (p : BMaxPlus p A) ^ k * w i ∈ (algebraMap (AMax p A) (BMaxPlus p A)).range)
    {t : d → WittVector p (PreTilt A p)} {r : d → AMax p A}
    (ht : U *ᵥ ((p : BMaxPlus p A) ^ (N + (m + k)) •
      (algebraMap (AMax p A) (BMaxPlus p A) ∘ r)) = ι c.E ^ h • (ι ∘ t)) (i : d) :
    t i ∈ Ideal.span {(p : WittVector p (PreTilt A p)), xi p ε} ^ m := by
  let u : BMaxPlus p A := ↑(BMaxPlus.isUnit_natCast p A).unit⁻¹
  have hu (n : ℕ) : u ^ n * (p : BMaxPlus p A) ^ n = 1 := by
    rw [← mul_pow, IsUnit.val_inv_mul, one_pow]
  -- divide the solution by `p ^ (m + k)`
  obtain ⟨a, ha⟩ := hk (y := (p : BMaxPlus p A) ^ N • (algebraMap (AMax p A) (BMaxPlus p A) ∘ r))
    (w := u ^ (m + k) • (ι ∘ t)) (by
      rw [smul_comm, ← ht, ← mulVec_smul, smul_smul, pow_add _ N, mul_left_comm, hu, mul_one])
    (fun j ↦ ⟨(p : AMax p A) ^ N * r j, by simp⟩) i
  rw [← c.ker_sup_span_natCast hξ]
  refine (Completion.natCast_pow_dvd_algebraMap_iff (ξ := ⟨c.E, c.fontaineTheta_E⟩)
    c.ker_fontaineTheta_eq_span_E hpE).mp ⟨a, BMaxPlus.algebraMap_injective p A ?_⟩
  rw [← IsScalarTower.algebraMap_apply, map_mul, map_pow, map_natCast, ha]
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]
  linear_combination (-(ι (t i))) * hu (m + k)

namespace IsPeriodMatrix

variable [IsDomain (PreTilt A p)] (hU : c.IsPeriodMatrix ε G U h v)
  (hpE : IsWeaklyRegular (WittVector p (PreTilt A p)) [(p : WittVector p (PreTilt A p)), c.E])
  (hξ : fontaineTheta A p (xi p ε) = 0)
  {Q : Matrix d d (WittVector p (PreTilt A p))}
  (hQ : ∀ (x : d → WittVector p (PreTilt A p)) (y : d → BMaxPlus p A), (∀ i, y i ∈ c.SB) →
    U *ᵥ y = algebraMap _ (BMaxPlus p A) c.E ^ h • (algebraMap _ (BMaxPlus p A) ∘ x) →
    ∃ s : d → c.S, (Q *ᵥ fun i ↦ (s i : WittVector p (PreTilt A p))) = x)

include hU hpE hξ hQ

omit hξ in
/-- Let `Q` span the solutions over `S_B`, let `U y = E ^ h x` with `x` over `A_inf`, and let
`p ^ N` clear the denominators of the solutions obtained from extended endomorphisms. Then `p ^ N`
times the `i`-th extended coordinate of `y` solves `U y' = E ^ h (Q s)` for some vector `s`. -/
private theorem exists_extendedCoord_span (hϖ : c.uniformizer ≠ 0)
    {x : d → WittVector p (PreTilt A p)}
    {y : d → BMaxPlus p A} (hy : U *ᵥ y = ι c.E ^ h • (ι ∘ x)) {N : ℕ}
    (hN : ∀ {x : d → WittVector p (PreTilt A p)} {y w : d → BMaxPlus p A}
      {g : Module.End c.S (WittVector p (PreTilt A p))}, U *ᵥ y = ι c.E ^ h • (ι ∘ x) →
      U *ᵥ (c.extendToBMaxPlus hpE g ∘ y) = ι c.E ^ h • w →
      ∀ i, ∃ a, ι a = (p : BMaxPlus p A) ^ N * w i) (i : c.adicBasisIndex hϖ) :
    ∃ s : d → WittVector p (PreTilt A p), (p : BMaxPlus p A) ^ N •
      (U *ᵥ (c.extendedCoord hpE hϖ i ∘ y)) = ι c.E ^ h • (ι ∘ (Q *ᵥ s)) := by
  rw [extendedCoord_def]
  choose w hw using hU.dvd_mulVec_extendToBMaxPlus_comp hpE
    (Algebra.linearMap c.S (WittVector p (PreTilt A p)) ∘ₗ (c.adicBasis hϖ).coord i) (y := y)
    fun j ↦ ⟨ι (x j), by simp [hy]⟩
  choose x' hx' using hN hy (funext hw)
  have hUx' : U *ᵥ ((p : BMaxPlus p A) ^ N • (c.extendedCoord hpE hϖ i ∘ y)) =
      ι c.E ^ h • (ι ∘ x') := by
    rw [mulVec_smul, extendedCoord_def, funext hw]
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, hx']
    ring
  obtain ⟨s, hs⟩ := hQ x' _ (fun j ↦ mul_mem (pow_mem (natCast_mem _ p) N)
    (c.extendedCoord_mem_SB hpE hϖ i (y j))) hUx'
  exact ⟨_, by rw [hs, ← hUx', mulVec_smul, extendedCoord_def]⟩

/-- **Approximation.** Let `Q` span the solutions over `S_B`, let `U y = E ^ h x` with `x` over
`A_inf` and `y` over `B⁺_max`, and let `l Q = δ g`. Then for some `N`, the element `l · p ^ N x`
lies in `(δ) + (p, ξ) ^ m` for every `m`. -/
private theorem exists_natCast_pow_mul_dotProduct_sub_mem
    [IsPrecomplete (Ideal.span {(p : WittVector p (PreTilt A p)), xi p ε})
      (WittVector p (PreTilt A p))]
    (hτ : ∀ b : BMaxPlus p A, BMaxPlus.frobenius p A (ι τ) ^ h ∣ BMaxPlus.frobenius p A b →
      ι τ ^ h ∣ b)
    {x : d → WittVector p (PreTilt A p)} {y : d → BMaxPlus p A}
    (hy : U *ᵥ y = ι c.E ^ h • (ι ∘ x)) {δ : WittVector p (PreTilt A p)}
    {l g : d → WittVector p (PreTilt A p)} (hl : l ᵥ* Q = δ • g) :
    ∃ N : ℕ, ∀ m : ℕ, ∃ a, (p : WittVector p (PreTilt A p)) ^ N * (l ⬝ᵥ x) - δ * a ∈
      Ideal.span {(p : WittVector p (PreTilt A p)), xi p ε} ^ m := by
  have hϖ := c.uniformizer_ne_zero_of_isWeaklyRegular hpE
  obtain ⟨N, hN⟩ := hU.exists_algebraMap_eq_natCast_pow_mul hpE hξ hτ
  obtain ⟨k, hk⟩ := Completion.exists_forall_natCast_pow_mul_mem_range_of_mulVec_eq
      (c.ker_fontaineTheta_eq_span_xi hξ) (c.isSMulRegular_xi hpE hξ) U
    (dvd_of_mul_right_dvd (c.associated_E_mul_frobeniusEquiv_symm_mu
    (c.associated_E_xi_of_fontaineTheta_xi_eq_zero hξ)).dvd) h
  choose s hs using hU.exists_extendedCoord_span hpE hQ hϖ hy hN
  refine ⟨N, fun m ↦ ?_⟩
  -- expand `y` in the extended coordinates up to `p ^ (m + k)`
  obtain ⟨J, hJ⟩ := (Filter.eventually_all.mpr fun j ↦
    c.eventually_exists_sub_sum_extendedCoord_eq_natCast_pow_mul hpE hϖ (y j) (m + k)).exists
  choose r hr using hJ
  -- the error vector `t` satisfies `U (p ^ N p ^ (m + k) r) = E ^ h t`
  let t := (p : WittVector p (PreTilt A p)) ^ N • x - Q *ᵥ ∑ j ∈ J, (c.adicBasis hϖ).b j • s j
  have hUt : U *ᵥ ((p : BMaxPlus p A) ^ (N + (m + k)) •
      (algebraMap (AMax p A) (BMaxPlus p A) ∘ r)) = ι c.E ^ h • (ι ∘ t) := by
    have hr' : (p : BMaxPlus p A) ^ (m + k) • (algebraMap (AMax p A) (BMaxPlus p A) ∘ r) =
        y - ∑ j ∈ J, ι ((c.adicBasis hϖ).b j) • (c.extendedCoord hpE hϖ j ∘ y) :=
      funext fun i ↦ by simpa [Algebra.smul_def] using (hr i).symm
    have ht : ι ∘ t = (p : BMaxPlus p A) ^ N • (ι ∘ x) -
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
  exact sum_mem fun i _ ↦ Ideal.mul_mem_left _ _ (mem_span_pow_of_mulVec_eq hpE hξ hk hUt i)

omit hQ hξ in
/-- If every `δ` prime to `p` that divides `l Q` divides `l · x` for the solutions `x` of
`U y = E ^ h x` over `B⁺_max`, then `Q` is nonsingular: if `l Q = 0`, then all powers of `z` divide
`l · τ ^ h x` for every `x`, so `l = 0`. -/
private theorem det_ne_zero_of_dvd_dotProduct (hτ0 : τ ≠ 0)
    (hdvd : ∀ (x : d → WittVector p (PreTilt A p)) (y : d → BMaxPlus p A),
      U *ᵥ y = ι c.E ^ h • (ι ∘ x) → ∀ (δ : WittVector p (PreTilt A p))
        (l g : d → WittVector p (PreTilt A p)), ¬(p : WittVector p (PreTilt A p)) ∣ δ →
        l ᵥ* Q = δ • g → δ ∣ l ⬝ᵥ x) : Q.det ≠ 0 := by
  have hpp : Prime (p : WittVector p (PreTilt A p)) := prime_p_iff_isDomain.mpr inferInstance
  have hpz : ¬(p : WittVector p (PreTilt A p)) ∣ c.z := fun hdvd ↦ by
    rw [← WittVector.coeff_zero_eq_zero_iff_p_dvd p (surjective_frobenius _ p), c.z_def,
      teichmuller_coeff_zero] at hdvd
    exact c.uniformizer_ne_zero_of_isWeaklyRegular hpE hdvd
  obtain ⟨W, hW⟩ := hU.exists_mul_eq
  refine det_ne_zero_of_forall_pow_dvd (z := c.z) (pow_ne_zero h hτ0) fun l hl x n ↦ ?_
  -- `W x` solves `U y = E ^ h (τ ^ h x)`
  have hsol : U *ᵥ (W *ᵥ (ι ∘ x)) = ι c.E ^ h • (ι ∘ (τ ^ h • x)) := by
    rw [mulVec_mulVec_eq_smul_of_mul_eq_smul hW]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_mul, map_pow]
    ring
  exact hdvd _ _ hsol (c.z ^ n) l 0 (fun h ↦ hpz (hpp.dvd_of_dvd_pow h)) (by rw [hl, smul_zero])

end IsPeriodMatrix

end Basis

section RankOne

variable {V : Type*} [CommRing V] [IsDomain V] [ValuationRing V] [Fact ¬IsUnit (p : V)]
  [IsAdicComplete (Ideal.span {(p : V)}) V] {c : Chart p V f} {ε : PreTilt V p} [DecidableEq d]
  {G : Type*} [Monoid G] [MulSemiringAction G V]
  {U : Matrix d d (BMaxPlus p V)} {h : ℕ} {v : (WittVector p (PreTilt V p))ˣ}

/-- **Every period matrix has a basis.** Let `V` be a `p`-adically complete valuation ring with
`p ≠ 0` in which every nonzero element divides some power of every nonunit, for instance the ring of
integers of `ℂ_p`, and let `ξ` generate the kernel of `θ : A_inf → V`. For every period matrix `U`
of height `h` over a chart there are `Q` over `A_inf` with `det Q ≠ 0` and `Z` over `S_B` with
`U Z = E ^ h Q` such that the columns of `Q` span over `S` the `x` for which `U y = E ^ h x` has a
solution `y` over `S_B`, and such that every `δ` prime to `p` dividing `l Q` divides `l · x`
whenever `U y = E ^ h x` with `y` over `B⁺_max`. -/
theorem IsPeriodMatrix.exists_isPeriodBasis (hU : c.IsPeriodMatrix ε G U h v)
    (hV : ∀ ⦃x d : V⦄, ¬IsUnit x → d ≠ 0 → ∃ n, d ∣ x ^ n) (hp : (p : V) ≠ 0)
    (hker : RingHom.ker (fontaineTheta V p) = Ideal.span {xi p ε}) :
    ∃ Q Z, c.IsPeriodBasis U h Q Z := by
  have hθξ := PreTilt.fontaineTheta_xi_eq_zero_of_ker hker
  have hpE := c.isWeaklyRegular_natCast_E (IsRegular.of_ne_zero hp).left.isSMulRegular
  have hε : PreTilt.IsPrimitiveRootSystem ε :=
    ⟨PreTilt.untilt_eq_one_of_fontaineTheta_xi_eq_zero hθξ,
      PreTilt.untilt_frobeniusEquiv_symm_ne_one_of_ker hp hker⟩
  have hnp : ¬IsUnit (p : WittVector p (PreTilt V p)) := fun h ↦
    (Fact.out : ¬IsUnit (p : V)) (by simpa using h.map (fontaineTheta V p))
  have hnξ : ¬IsUnit (xi p ε) := fun h ↦ not_isUnit_zero
    (hθξ ▸ h.map (fontaineTheta V p))
  have := PreTilt.isAdicComplete_span_pair_of_not_isUnit hV hp hnp hnξ
  have hpp : Prime (p : WittVector p (PreTilt V p)) := prime_p_iff_isDomain.mpr inferInstance
  obtain ⟨Q, Z, hZ, hUZ, hQ⟩ :=
    exists_spanning_matrix (h := h) hpE hθξ (hU.mulVec_injective hpE hθξ)
  have hdvd (x : d → WittVector p (PreTilt V p)) (y : d → BMaxPlus p V)
      (hy : U *ᵥ y = algebraMap _ (BMaxPlus p V) c.E ^ h • (algebraMap _ (BMaxPlus p V) ∘ x))
      (δ : WittVector p (PreTilt V p)) (l g : d → WittVector p (PreTilt V p))
      (hδ : ¬(p : WittVector p (PreTilt V p)) ∣ δ) (hl : l ᵥ* Q = δ • g) : δ ∣ l ⬝ᵥ x := by
    obtain ⟨N, hN⟩ := hU.exists_natCast_pow_mul_dotProduct_sub_mem hpE hθξ hQ
      (fun _ hb ↦ BMaxPlus.algebraMap_frobeniusEquiv_symm_mu_pow_dvd
        hV ε hker hε.isPrimitiveRoot_untilt_frobeniusEquiv_symm
        (by rwa [BMaxPlus.frobenius_algebraMap_wittVector, ← WittVector.frobeniusEquiv_apply,
          RingEquiv.apply_symm_apply] at hb)) hy hl
    exact hpp.dvd_of_dvd_pow_mul_of_not_dvd WittVector.isRegular_natCast.left hδ
      (PreTilt.dvd_of_forall_exists_sub_mem_span_pow hV hnp hnξ hδ hN)
  have hτ0 := ne_zero_of_map (PreTilt.fontaineTheta_frobeniusEquiv_symm_mu_ne_zero ε
    (PreTilt.untilt_frobeniusEquiv_symm_ne_one_of_ker hp hker))
  exact ⟨Q, Z, hU.det_ne_zero_of_dvd_dotProduct hpE hτ0 hdvd, hZ, hUZ, hQ, hdvd⟩

end RankOne

section PadicComplex

open scoped _root_.PadicComplex

/-- **Every period matrix over a chart in `W(𝓞_ℂ_p♭)` has a basis**, for a primitive system `ε` of
`p`-power roots of unity and the action of `Gal(PadicAlgCl p / ℚ_[p])` on `𝓞_ℂ_p`. -/
theorem IsPeriodMatrix.exists_isPeriodBasis_padicComplexInt [DecidableEq d]
    {c : Chart p 𝓞_ℂ_[p] f} {ε : PreTilt 𝓞_ℂ_[p] p} (hε : ε.IsPrimitiveRootSystem)
    {U : Matrix d d (BMaxPlus p 𝓞_ℂ_[p])} {h : ℕ} {v : (WittVector p (PreTilt 𝓞_ℂ_[p] p))ˣ}
    (hU : c.IsPeriodMatrix ε (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) U h v) :
    ∃ Q Z, c.IsPeriodBasis U h Q Z :=
  hU.exists_isPeriodBasis
    (fun _ _ ↦
      (_root_.PadicComplexInt.integers_normedFieldValuation p).exists_dvd_pow_of_not_isUnit)
    (NeZero.ne _) (PadicComplexInt.ker_fontaineTheta_eq_span_xi hε)

end PadicComplex

end TauCeti.Perfectoid.Chart
