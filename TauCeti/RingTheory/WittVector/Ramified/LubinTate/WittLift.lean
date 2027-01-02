/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.LubinTate.Interpolation
public import TauCeti.RingTheory.WittVector.Ramified.DworkLift
public import TauCeti.RingTheory.WittVector.Ramified.Twisted.Teichmuller
public import TauCeti.RingTheory.WittVector.Ramified.Distinguished
import TauCeti.Algebra.Polynomial.IterateComp
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Dvd
import TauCeti.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.WittVector.Ramified.Diagonal
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The distinguished element of a Lubin–Tate series

Let `O` be a local ring with finite residue field of cardinality `q` and regular uniformizer `π`,
and let `g ∈ O⟦X⟧` be a Lubin–Tate series for `π` and `q`. Substitution of `g` is an endomorphism of
`O⟦X⟧` which lifts the `q`-power map modulo `π`. By Dwork's criterion, every homomorphism of
`O`-algebras `ε : O⟦X⟧ → A` lifts to a homomorphism `λ : O⟦X⟧ → W_π(A)`
(`TauCeti.IsLubinTateSeries.wittLift`) with zeroth coordinate `ε` and with

`F(λ(p)) = λ(p(g(X)))`.

If `g` is a polynomial `Q`, then `λ(X)` is the `Q`-Teichmüller representative `[ε(X)]_Q` of Fargues
and Fontaine. In general `λ` is attached to the homomorphism `ε`, which need not be determined by
`ε(X)`. Neither a topology on `A` nor one on `W_π(A)` is needed here.

Write `g = X k`. Then `u = λ(X)` and `ξ = λ(k)` satisfy `F(u) = u ξ`. The element `ξ`
(`TauCeti.IsLubinTateSeries.distinguishedElement`) is distinguished, for every `ε`. To see this,
apply the constant coefficient `O⟦X⟧ → O`, which is a local homomorphism, to the universal case
`A = O⟦X⟧`: it maps `ξ` to `π`, because `k(0) = π`. If `π = 0` in `A`, then
`ξ₀ = ε(X) ^ (q - 1)`.

For example, let `O = ℤ_p`, `π = p`, `g = (1 + X) ^ p - 1` and `ε(X) = x - 1`. Then `u = [x] - 1`
and `ξ = 1 + [x] + ⋯ + [x] ^ (p - 1)`.

## Main definitions

* `TauCeti.IsLubinTateSeries.wittLift`: the lift `λ` of `ε`.
* `TauCeti.IsLubinTateSeries.distinguishedElement`: the element `ξ = λ(g / X)`.

## Main results

* `TauCeti.IsLubinTateSeries.frobenius_wittLift`: `F(λ(p)) = λ(p(g(X)))`.
* `TauCeti.IsLubinTateSeries.eq_wittLift`: `λ` is the only lift of `ε` with this property, if `π` is
  a nonzerodivisor of `W_π(A)`.
* `TauCeti.IsLubinTateSeries.distinguishedElement_eq_wittLift`: `ξ = λ(k)` if `g = X k`.
* `TauCeti.IsLubinTateSeries.frobenius_wittLift_X`: `F(u) = u ξ`.
* `TauCeti.IsLubinTateSeries.isDistinguished_distinguishedElement`: `ξ` is distinguished.
* `TauCeti.IsLubinTateSeries.coeff_zero_distinguishedElement`: `ξ₀ = ε(X) ^ (q - 1)` if `π = 0`.
* `TauCeti.IsLubinTateSeries.wittLift_X_eq_twistedTeichmuller`: `λ(X) = [ε(X)]_Q`.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge `p`-adique*,
  Astérisque 406 (2018), §1.2.
-/

public section

noncomputable section

open IsLocalRing PowerSeries TauCeti.RamifiedWittVector

namespace TauCeti.IsLubinTateSeries

/-- A Lubin–Tate series is `X` times the series with shifted coefficients. -/
private theorem X_mul_mk_coeff_succ {O : Type*} [CommRing O] [IsLocalRing O]
    {π : O} {n : ℕ} {g : O⟦X⟧} (hg : IsLubinTateSeries π n g) :
    X * PowerSeries.mk (fun i ↦ coeff (i + 1) g) = g := by
  rw [← sub_const_eq_X_mul_shift, hg.constantCoeff_eq_zero, map_zero, sub_zero]

variable {O : Type*} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)] {π : O}
  [Fact (maximalIdeal O = Ideal.span {π})] [Fact (π ∈ nonZeroDivisors O)] {g : O⟦X⟧}
  (hg : IsLubinTateSeries π (Nat.card (ResidueField O)) g)
  {A B : Type*} [CommRing A] [Algebra O A] [CommRing B] [Algebra O B]

local notation "q" => Nat.card (ResidueField O)
local notation "W" => RamifiedWittVector π

/-- The lift of the identity of `O⟦X⟧`, from Dwork's criterion for the substitution of `g`. -/
private def universalWittLift : O⟦X⟧ →ₐ[O] W O⟦X⟧ :=
  dworkLift (algebraMap_eq (R := O) ▸ C_mem_nonZeroDivisors_iff.2 Fact.out)
    (substAlgHom hg.hasSubst) fun p ↦ by
      rw [coe_substAlgHom, algebraMap_eq]
      exact hg.C_dvd_subst_sub_pow (Fact.out : maximalIdeal O = _).le p

/-- **The lift of `ε : O⟦X⟧ → A` to ramified Witt vectors** attached to a Lubin–Tate series `g`: the
homomorphism `λ : O⟦X⟧ → W_π(A)` with ghost components `w_n(λ(p)) = ε(p(g(g(⋯))))`, where `g` is
substituted `n` times. It is the image under `W_π(ε)` of the lift for the identity of `O⟦X⟧`. -/
def wittLift (ε : O⟦X⟧ →ₐ[O] A) : O⟦X⟧ →ₐ[O] W A :=
  (RamifiedWittVector.map ε).comp hg.universalWittLift

variable (ε : O⟦X⟧ →ₐ[O] A)

/-- The lift is natural in the coefficient algebra. -/
@[simp]
theorem map_wittLift (φ : A →ₐ[O] B) (p : O⟦X⟧) :
    RamifiedWittVector.map φ (hg.wittLift ε p) = hg.wittLift (φ.comp ε) p := by
  simp [wittLift, RamifiedWittVector.map_comp]

/-- The ghost components of the lift are the values of the iterated substitutions of `g`. -/
@[simp]
theorem ghostComponent_wittLift (n : ℕ) (p : O⟦X⟧) :
    ghostComponent n (hg.wittLift ε p) = ε ((subst g)^[n] p) := by
  simp [wittLift, universalWittLift, ghostComponent_map, AlgHom.coe_pow, coe_substAlgHom]

/-- The zeroth coordinate of the lift of `ε` is `ε`. -/
@[simp]
theorem coeff_zero_wittLift (p : O⟦X⟧) : (hg.wittLift ε p).coeff 0 = ε p := by
  simp [← ghostComponent_zero]

/-- **The Frobenius acts on the lift by substituting `g`.** -/
@[simp]
theorem frobenius_wittLift (p : O⟦X⟧) :
    frobenius (hg.wittLift ε p) = hg.wittLift ε (p.subst g) := by
  rw [wittLift, AlgHom.comp_apply, ← map_frobenius, universalWittLift, frobenius_dworkLift,
    coe_substAlgHom, AlgHom.comp_apply]

/-- **Uniqueness of the lift.** If `π` is a nonzerodivisor of `W_π(A)`, then `λ` is the only
homomorphism of `O`-algebras `u : O⟦X⟧ → W_π(A)` with zeroth coordinate `ε` and with
`F(u(p)) = u(p(g(X)))`. -/
theorem eq_wittLift (hA : algebraMap O (W A) π ∈ nonZeroDivisors (W A)) {u : O⟦X⟧ →ₐ[O] W A}
    (h₀ : ∀ p, (u p).coeff 0 = ε p) (hF : ∀ p, frobenius (u p) = u (p.subst g)) :
    u = hg.wittLift ε := by
  have hε : (ghostComponent 0).comp u = ε := AlgHom.ext fun p ↦ by
    rw [AlgHom.comp_apply, ghostComponent_zero, h₀]
  ext1 p
  rw [wittLift, AlgHom.comp_apply, universalWittLift, ← hε,
    map_ghostComponent_zero_comp_dworkLift hA]
  exact fun p ↦ by rw [hF, coe_substAlgHom]

/-- The constant coefficient maps the universal lift of `p` to the constant `p(0)`. -/
private theorem map_constantCoeff_universalWittLift (p : O⟦X⟧) :
    RamifiedWittVector.map (constantCoeffAlgHom O) (hg.universalWittLift p) =
      algebraMap O (W O) (constantCoeff p) := by
  refine ghostMap_injective (by simpa using (Fact.out : π ∈ nonZeroDivisors O)) <| funext fun n ↦ ?_
  have hn : constantCoeff ((subst g)^[n] p) = constantCoeff p := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply',
        constantCoeff_subst_of_constantCoeff_zero' hg.constantCoeff_eq_zero, ih,
        Algebra.algebraMap_self_apply]
  simpa [universalWittLift, ghostMap_apply, ghostComponent_map, AlgHom.coe_pow,
    coe_substAlgHom] using hn

/-- The lift of a series with constant coefficient `π` is distinguished. -/
theorem isDistinguished_wittLift {k : O⟦X⟧} (hk : constantCoeff k = π) :
    (hg.wittLift ε k).IsDistinguished := by
  have : IsLocalHom (constantCoeffAlgHom (S := O) O) :=
    ⟨fun p hp ↦ PowerSeries.isUnit_iff_constantCoeff.2 (constantCoeffAlgHom_apply (A := O) p ▸ hp)⟩
  rw [wittLift, AlgHom.comp_apply]
  refine .map ?_ ε
  rw [← isDistinguished_map_iff (constantCoeffAlgHom O), map_constantCoeff_universalWittLift, hk]
  exact isDistinguished_algebraMap

/-- **The distinguished element of a Lubin–Tate series** `g = X k` and of a homomorphism
`ε : O⟦X⟧ → A`: the lift `ξ = λ(k)` of `k`. It satisfies `F(u) = u ξ` for `u = λ(X)`
(`frobenius_wittLift_X`). -/
def distinguishedElement : W A :=
  hg.wittLift ε (PowerSeries.mk fun n ↦ coeff (n + 1) g)

/-- If `g = X k`, then `ξ = λ(k)`. -/
theorem distinguishedElement_eq_wittLift {k : O⟦X⟧} (hk : g = X * k) :
    hg.distinguishedElement ε = hg.wittLift ε k := by
  have h : PowerSeries.mk (fun n ↦ coeff (n + 1) g) = k :=
    PowerSeries.ext fun n ↦ by rw [PowerSeries.coeff_mk, hk, coeff_succ_X_mul]
  rw [distinguishedElement, h]

/-- The element `ξ` satisfies `F(u) = u ξ` for `u = λ(X)`. -/
theorem frobenius_wittLift_X :
    frobenius (hg.wittLift ε X) = hg.wittLift ε X * hg.distinguishedElement ε := by
  rw [frobenius_wittLift, subst_X hg.hasSubst, distinguishedElement, ← map_mul,
    hg.X_mul_mk_coeff_succ]

/-- The element `ξ` is distinguished, for every `ε`. -/
theorem isDistinguished_distinguishedElement : (hg.distinguishedElement ε).IsDistinguished := by
  rw [distinguishedElement]
  exact hg.isDistinguished_wittLift ε
    (by simpa [← coeff_zero_eq_constantCoeff_apply] using hg.coeff_one)

/-- The element `ξ` is natural in the coefficient algebra. -/
@[simp]
theorem map_distinguishedElement (φ : A →ₐ[O] B) :
    RamifiedWittVector.map φ (hg.distinguishedElement ε) =
      hg.distinguishedElement (φ.comp ε) := by
  rw [distinguishedElement, map_wittLift, distinguishedElement]

/-- If `π = 0` in `A`, then `ξ₀ = ε(X) ^ (q - 1)`, since `g / X ≡ X ^ (q - 1)` modulo `π`. -/
theorem coeff_zero_distinguishedElement (hπ : algebraMap O A π = 0) :
    (hg.distinguishedElement ε).coeff 0 = ε X ^ (q - 1) := by
  rw [distinguishedElement, coeff_zero_wittLift, ← sub_eq_zero, ← map_pow, ← map_sub]
  have h : C π ∣ PowerSeries.mk (fun n ↦ coeff (n + 1) g) - X ^ (q - 1) := by
    have h := hg.C_dvd_subst_sub_pow (Fact.out : maximalIdeal O = Ideal.span {π}).le X
    rw [subst_X hg.hasSubst, ← mul_pow_sub_one Nat.card_pos.ne'] at h
    nth_rw 1 [← hg.X_mul_mk_coeff_succ] at h
    rw [← mul_sub, C_dvd_iff_dvd_coeff] at h
    exact (C_dvd_iff_dvd_coeff _ _).2 fun n ↦ by simpa only [coeff_succ_X_mul] using h (n + 1)
  obtain ⟨w, hw⟩ := h
  rw [hw, map_mul, ← algebraMap_eq, AlgHom.commutes, hπ, zero_mul]

/-- **Comparison with the `Q`-Teichmüller representative.** If the Lubin–Tate series is a polynomial
`Q`, then the lift of `X` is `[ε(X)]_Q`. -/
theorem wittLift_X_eq_twistedTeichmuller {Q : Polynomial O}
    [Fact (Q.map (Ideal.Quotient.mk (Ideal.span {π})) = Polynomial.X ^ Nat.card (ResidueField O))]
    (hQ : IsLubinTateSeries π (Nat.card (ResidueField O)) (Q : O⟦X⟧)) :
    hQ.wittLift ε X = twistedTeichmuller Q (ε X) := by
  have hsub : (subst (Q : O⟦X⟧) : O⟦X⟧ → O⟦X⟧) X = Polynomial.aeval X Q := by
    rw [subst_X hQ.hasSubst, ← subst_coe HasSubst.X', ← map_algebraMap_eq_subst_X,
      Algebra.algebraMap_self, PowerSeries.map_id, id]
  have h : hQ.universalWittLift X = twistedTeichmuller Q X :=
    eq_twistedTeichmuller_of_ghostComponent
      (algebraMap_eq (R := O) ▸ C_mem_nonZeroDivisors_iff.2 Fact.out) fun n ↦ by
      rw [universalWittLift, ghostComponent_dworkLift, AlgHom.coe_pow, coe_substAlgHom]
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, ← coe_substAlgHom hQ.hasSubst,
          Polynomial.algHom_iterate_aeval, coe_substAlgHom, hsub, Function.iterate_succ_apply]
  rw [wittLift, AlgHom.comp_apply, h, map_twistedTeichmuller]

end TauCeti.IsLubinTateSeries
