/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NewtonPolygon.OreExtension
public import TauCeti.RingTheory.Derivation.SpectralNorm
public import TauCeti.RingTheory.Derivation.TwistedPolynomial
import TauCeti.Analysis.Normed.Algebra.GelfandRadius
import TauCeti.Analysis.Normed.Module.FiniteDimension
import TauCeti.NumberTheory.NewtonPolygon.GaussNorm

/-!
# The Christol–Dwork theorem

Let `F` be a complete nonarchimedean field with a derivation `a ↦ a′` bounded by `c`,
`‖a′‖ ≤ c * ‖a‖` (for instance `c = |∂|_F`, the operator norm of the derivation), and let `(V, D)`
be a differential module over `F` with a cyclic vector `v` of rank `n`. Then `V ≅ F{T} ⧸ F{T} P`
for the cyclic relation `P = Tⁿ + ∑_{i < n} aᵢ Tⁱ` of `v`
(`TauCeti.IsCyclicVector.twistedQuotientEquiv`). The *Christol–Dwork theorem* computes the spectral
norm `|D|_sp` of `D` (the Gelfand radius of `D` acting on any norm on `V`, see
`TauCeti.IsDifferentialModuleMap.gelfandRadius_toNormedAddGroupHom_eq`) from the coefficients of
`P`, as long as it exceeds `c`. Put `λ_P = max_{i < n} ‖aᵢ‖ ^ (1 / (n - i))`. Then

`max c |D|_sp = max c λ_P`

(`TauCeti.IsCyclicVector.max_gelfandRadius_eq_max_iSup_norm_coeff_rpow`). In particular
`|D|_sp = λ_P` whenever `c < λ_P`.

In terms of Newton polygons: if `‖x‖ = b ^ (-w x)` for an additive valuation `w` and `1 < b`, and
`σ` is the greatest finite slope of the Newton polygon of `P` (whose points are `(i, w aᵢ)`), then
`λ_P = b ^ σ` (`Polynomial.rpow_eq_iSup_norm_coeff_div_rpow_of_mem_newtonSlopes`), so that
`max c |D|_sp = max c (b ^ σ)`. Sources plotting the points at `(-i, w aᵢ)` state this with the
least slope `r = -σ`, as `max |∂|_F |D|_sp = e ^ (-r)` for `b = e`. If the polygon has no finite
slope, as for `P = Tⁿ`, then `|D|_sp ≤ c`.

## Main results

* `TauCeti.IsCyclicVector.max_gelfandRadius_eq_max_iSup_norm_coeff_rpow`: the Christol–Dwork
  theorem, `max c |D|_sp = max c λ_P`.
* `TauCeti.IsCyclicVector.gelfandRadius_eq_iSup_norm_coeff_rpow`: `|D|_sp = λ_P` when `c < λ_P`.
* `TauCeti.IsCyclicVector.gelfandRadius_eq_of_norm_coeff_twistedRelation_le`: if `c < λ`,
  `‖aᵢ‖ ≤ λⁿ⁻ⁱ` for all `i` and equality holds for some `i`, then `|D|_sp = λ`.
* `TauCeti.IsCyclicVector.max_gelfandRadius_eq_max_rpow_of_mem_newtonSlopes`,
  `TauCeti.IsCyclicVector.gelfandRadius_eq_rpow_of_mem_newtonSlopes`: the Newton polygon form,
  with the greatest finite slope `σ` of `P`.
* `TauCeti.IsCyclicVector.gelfandRadius_le_of_newtonSlopes_eq_zero`: without finite slopes,
  `|D|_sp ≤ c`.
* `TauCeti.IsCyclicVector.max_gelfandRadius_eq_max_norm_of_apply_eq_smul`: in rank one, with
  `D e = f • e`, `max c |D|_sp = max c ‖f‖`.

## Implementation notes

The proof works with the coordinates `xᵢ` of `x` in the basis `v, D v, …, Dⁿ⁻¹ v`, weighted by `μⁱ`.
The coordinates of `D x` are `xᵢ′ - xₙ₋₁ aᵢ + xᵢ₋₁`.
* If `c ≤ μ` and `‖aᵢ‖ ≤ μⁿ⁻ⁱ` for all `i`, then `D` multiplies the largest weighted coordinate by
  at most `μ`, so `|D|_sp ≤ μ`
  (`TauCeti.IsCyclicVector.gelfandRadius_le_of_norm_coeff_twistedRelation_le`).
* If moreover `c < μ` and `‖aⱼ‖ = μⁿ⁻ʲ` for some `j`, take `j` least. If the largest weighted
  coordinate of `x` is attained at an index `≥ j` and at no index `< j`, then the same holds for
  `D x`, and its largest weighted coordinate is exactly `μ` times that of `x`. Starting from
  `x = Dⁿ⁻¹ v`, this shows `|D|_sp ≥ μ`
  (`TauCeti.IsCyclicVector.le_gelfandRadius_of_norm_coeff_twistedRelation_le`).

## References

* G. Christol, B. Dwork, *Modules différentiels sur des couronnes*, Ann. Inst. Fourier 44 (1994),
  Théorème 1.5.
* K. S. Kedlaya, *p-adic Differential Equations*, Cambridge Studies in Advanced Mathematics 125,
  Cambridge University Press, 2010, Theorem 6.5.3.
* K. S. Kedlaya, *Swan conductors for p-adic differential modules, I: A local construction*,
  Algebra Number Theory 1 (2007), Proposition 1.1.9.
* K. S. Kedlaya, L. Xiao, *Differential modules on p-adic polyannuli*, J. Inst. Math. Jussieu 9
  (2010), Proposition 1.3.2.
-/

public section

open Finset Module
open scoped Differential

namespace TauCeti

open OreExtension

namespace IsCyclicVector

variable {F V : Type*} [NontriviallyNormedField F] [Differential F] [NormedAddCommGroup V]
  [NormedSpace F V] {D : NormedAddGroupHom V V} {n m : ℕ} {v : V}

/-- The coordinates of `D x` in the basis `v, D v, …, Dᵐ v` of a cyclic vector of rank `m + 1`:
writing `Dᵐ⁺¹ v = ∑ cᵢ Dⁱ v`, the `i`-th coordinate of `D x` is `xᵢ′ + xₘ cᵢ + xᵢ₋₁`, where the
last term is absent for `i = 0`. -/
private theorem repr_apply (hD : IsDifferentialModuleMap F D.toAddMonoidHom)
    (hv : IsCyclicVector F D.toAddMonoidHom (m + 1) v) (x : V) (i : Fin (m + 1)) :
    hv.basis.repr (D x) i = (hv.basis.repr x i)′ +
      (hv.basis.repr x (Fin.last m) * hv.basis.repr ((⇑D)^[m + 1] v) i +
        Fin.cases 0 (fun k : Fin m ↦ hv.basis.repr x k.castSucc) i) := by
  -- The coercions of `D` to a function as an element of `AddMonoid.End V` and as a bounded
  -- additive map agree by definition.
  have hb (j : Fin (m + 1)) : hv.basis j = (⇑D)^[j] v := congrFun hv.coe_basis_eq_iterate j
  set b := hv.basis
  set c := b.repr ((⇑D)^[m + 1] v)
  have hDb (k : Fin m) : D (b k.castSucc) = b k.succ := by
    rw [hb, hb, Fin.val_succ, Fin.val_castSucc, Function.iterate_succ_apply']
  have hDl : D (b (Fin.last m)) = ∑ i, c i • b i := by
    rw [b.sum_repr, hb, Fin.val_last, Function.iterate_succ_apply']
  have hx : D x = ∑ i, ((b.repr x i)′ + (b.repr x (Fin.last m) * c i +
      Fin.cases 0 (fun k : Fin m ↦ b.repr x k.castSucc) i)) • b i := by
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum]
    simp_rw [← NormedAddGroupHom.coe_toAddMonoidHom, hD.leibniz,
      NormedAddGroupHom.coe_toAddMonoidHom]
    rw [sum_add_distrib, Fin.sum_univ_castSucc (f := fun i ↦ b.repr x i • D (b i))]
    simp only [hDb, hDl, add_smul, sum_add_distrib, mul_smul, ← smul_sum,
      Fin.sum_univ_succ (f := fun i ↦ (Fin.cases 0 (fun k : Fin m ↦ b.repr x k.castSucc) i :
        F) • b i), Fin.cases_zero, Fin.cases_succ, zero_smul, zero_add]
    abel
  rw [hx, b.repr_sum_self]

/-- The coefficients of the cyclic relation `P` below the rank are, up to sign, the coordinates of
`Dⁿ v`. -/
private theorem norm_coeff_twistedRelation (hD : IsDifferentialModuleMap F D.toAddMonoidHom)
    (hv : IsCyclicVector F D.toAddMonoidHom n v) (i : Fin n) :
    ‖coeff (hv.twistedRelation hD) i‖ = ‖hv.basis.repr ((⇑D)^[n] v) i‖ := by
  rw [coeff_twistedRelation_fin, norm_neg]
  -- The coercions of `D` to a function as an element of `AddMonoid.End V` and as a bounded
  -- additive map agree by definition.
  rfl

/-- A derivative is small against the weights: if `c < λ` bounds the derivation and
`‖a‖ * w ≤ M` with `0 < M`, then `‖a′‖ * w < λ * M`. -/
private theorem norm_deriv_mul_lt {c l M w : ℝ} (hc : ∀ a : F, ‖a′‖ ≤ c * ‖a‖) (hcl : c < l)
    (hM : 0 < M) (hw : 0 ≤ w) {a : F} (ha : ‖a‖ * w ≤ M) : ‖a′‖ * w < l * M := by
  have hc0 : 0 ≤ c := by simpa using (norm_nonneg _).trans (hc 1)
  calc ‖a′‖ * w ≤ c * (‖a‖ * w) := by rw [← mul_assoc]; gcongr; exact hc a
    _ ≤ c * M := by gcongr
    _ < l * M := by gcongr

omit [Differential F] in
/-- The previous-coordinate term `xᵢ₋₁` of `D x` at `i = k + 1`, against the weights `λⁱ`, is `λ`
times the weighted coordinate `k` of `x`. -/
private theorem norm_cases_succ_mul_pow (l : ℝ) (x : Fin (m + 1) → F) (k : Fin m) :
    ‖(Fin.cases 0 (fun k : Fin m ↦ x k.castSucc) k.succ : F)‖ * l ^ (k.succ : ℕ) =
      l * (‖x k.castSucc‖ * l ^ (k.castSucc : ℕ)) := by
  rw [Fin.cases_succ, Fin.val_succ, Fin.val_castSucc, pow_succ]
  ring

omit [Differential F] in
/-- The previous-coordinate term of `D x` is small against the weights `λⁱ` when the previous
weighted coordinate of `x` is. -/
private theorem norm_cases_mul_pow_lt {l M : ℝ} (hl : 0 < l) (hM : 0 < M) {x : Fin (m + 1) → F}
    {i : Fin (m + 1)} (hi : ∀ k : Fin m, k.succ = i → ‖x k.castSucc‖ * l ^ (k.castSucc : ℕ) < M) :
    ‖(Fin.cases 0 (fun k : Fin m ↦ x k.castSucc) i : F)‖ * l ^ (i : ℕ) < l * M := by
  cases i using Fin.cases with
  | zero => simpa using mul_pos hl hM
  | succ k => rw [norm_cases_succ_mul_pow]; exact mul_lt_mul_of_pos_left (hi k rfl) hl

omit [Differential F] in
/-- The last-coordinate term `xₘ cᵢ` of `D x`, against the weights `λⁱ`, is at most `λ` times the
weighted coordinate `m` of `x` when `‖cᵢ‖ ≤ λᵐ⁺¹⁻ⁱ`. -/
private theorem norm_mul_mul_pow_le {l : ℝ} (hl : 0 ≤ l) {y e : F} {i : ℕ} (hi : i ≤ m + 1)
    (he : ‖e‖ ≤ l ^ (m + 1 - i)) : ‖y * e‖ * l ^ i ≤ l * (‖y‖ * l ^ m) := by
  calc ‖y * e‖ * l ^ i ≤ ‖y‖ * (l ^ (m + 1 - i) * l ^ i) := by rw [norm_mul, mul_assoc]; gcongr
    _ = l * (‖y‖ * l ^ m) := by rw [← pow_add, Nat.sub_add_cancel hi, pow_succ]; ring

omit [Differential F] in
/-- The strict form of `norm_mul_mul_pow_le`, for `y ≠ 0` and `‖cᵢ‖ < λᵐ⁺¹⁻ⁱ`. -/
private theorem norm_mul_mul_pow_lt {l : ℝ} (hl : 0 < l) {y e : F} (hy : y ≠ 0) {i : ℕ}
    (hi : i ≤ m + 1) (he : ‖e‖ < l ^ (m + 1 - i)) : ‖y * e‖ * l ^ i < l * (‖y‖ * l ^ m) := by
  calc ‖y * e‖ * l ^ i < ‖y‖ * (l ^ (m + 1 - i) * l ^ i) := by
        rw [norm_mul, mul_assoc]; gcongr
    _ = l * (‖y‖ * l ^ m) := by rw [← pow_add, Nat.sub_add_cancel hi, pow_succ]; ring

section Ultrametric

variable [IsUltrametricDist F]

omit [Differential F] in
/-- In an ultrametric field, a sum `a + (z + b)` of terms of weighted norm at most `T` has weighted
norm at most `T`. -/
private theorem norm_add_add_mul_le {a z b : F} {w T : ℝ} (hw : 0 ≤ w) (ha : ‖a‖ * w ≤ T)
    (hz : ‖z‖ * w ≤ T) (hb : ‖b‖ * w ≤ T) : ‖a + (z + b)‖ * w ≤ T := by
  refine (mul_le_mul_of_nonneg_right ((IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le_max le_rfl (IsUltrametricDist.norm_add_le_max _ _))) hw).trans ?_
  rw [max_mul_of_nonneg _ _ hw, max_mul_of_nonneg _ _ hw]
  exact max_le ha (max_le hz hb)

omit [Differential F] in
/-- In an ultrametric field, a sum `a + (z + b)` of terms of weighted norm less than `T` has
weighted norm less than `T`. -/
private theorem norm_add_add_mul_lt {a z b : F} {w T : ℝ} (hw : 0 ≤ w) (ha : ‖a‖ * w < T)
    (hz : ‖z‖ * w < T) (hb : ‖b‖ * w < T) : ‖a + (z + b)‖ * w < T := by
  refine (mul_le_mul_of_nonneg_right ((IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le_max le_rfl (IsUltrametricDist.norm_add_le_max _ _))) hw).trans_lt ?_
  rw [max_mul_of_nonneg _ _ hw, max_mul_of_nonneg _ _ hw]
  exact max_lt ha (max_lt hz hb)

omit [Differential F] in
/-- In an ultrametric field, if `z` has weighted norm `T` and `a`, `b` have smaller weighted norms,
then `a + (z + b)` has weighted norm `T`. -/
private theorem norm_add_add_mul_eq {a z b : F} {w T : ℝ} (hw : 0 < w) (hz : ‖z‖ * w = T)
    (ha : ‖a‖ * w < T) (hb : ‖b‖ * w < T) : ‖a + (z + b)‖ * w = T := by
  have hb' : ‖b‖ < ‖z‖ := lt_of_mul_lt_mul_right (hb.trans_eq hz.symm) hw.le
  have hzb : ‖z + b‖ = ‖z‖ := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hb'.ne', max_eq_left hb'.le]
  have ha' : ‖a‖ < ‖z + b‖ := hzb ▸ lt_of_mul_lt_mul_right (ha.trans_eq hz.symm) hw.le
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm ha'.ne, max_eq_right ha'.le, hzb, hz]

/-- One step of the upper bound: for the weights `μⁱ`, if `μ` bounds the derivation and
`‖cᵢ‖ ≤ μᵐ⁺¹⁻ⁱ`, then `D` multiplies the largest weighted coordinate by at most `μ`. -/
private theorem norm_repr_apply_mul_pow_le (hD : IsDifferentialModuleMap F D.toAddMonoidHom)
    (hv : IsCyclicVector F D.toAddMonoidHom (m + 1) v) {c μ M : ℝ}
    (hc : ∀ a : F, ‖a′‖ ≤ c * ‖a‖) (hcμ : c ≤ μ) (hμ : 0 ≤ μ)
    (hcoef : ∀ i : Fin (m + 1), ‖hv.basis.repr ((⇑D)^[m + 1] v) i‖ ≤ μ ^ (m + 1 - i))
    {x : V} (hx : ∀ i, ‖hv.basis.repr x i‖ * μ ^ (i : ℕ) ≤ M) (i : Fin (m + 1)) :
    ‖hv.basis.repr (D x) i‖ * μ ^ (i : ℕ) ≤ μ * M := by
  set b := hv.basis
  have hM : 0 ≤ M := (by positivity : 0 ≤ ‖b.repr x 0‖ * μ ^ ((0 : Fin (m + 1)) : ℕ)).trans (hx 0)
  rw [repr_apply hD hv]
  refine norm_add_add_mul_le (by positivity) ?_ ?_ ?_
  · calc ‖(b.repr x i)′‖ * μ ^ (i : ℕ) ≤ c * (‖b.repr x i‖ * μ ^ (i : ℕ)) := by
          rw [← mul_assoc]; gcongr; exact hc _
      _ ≤ μ * M := by gcongr; exact hx i
  · exact (norm_mul_mul_pow_le hμ (by omega) (hcoef i)).trans
      (by gcongr; simpa using hx (Fin.last m))
  · cases i using Fin.cases with
    | zero => simpa using mul_nonneg hμ hM
    | succ k => rw [norm_cases_succ_mul_pow]; gcongr; exact hx _

/-- The upper bound for the iterates: `Dˢ` multiplies the largest weighted coordinate by at most
`μˢ`. -/
private theorem norm_repr_iterate_mul_pow_le (hD : IsDifferentialModuleMap F D.toAddMonoidHom)
    (hv : IsCyclicVector F D.toAddMonoidHom (m + 1) v) {c μ : ℝ}
    (hc : ∀ a : F, ‖a′‖ ≤ c * ‖a‖) (hcμ : c ≤ μ) (hμ : 0 ≤ μ)
    (hcoef : ∀ i : Fin (m + 1), ‖hv.basis.repr ((⇑D)^[m + 1] v) i‖ ≤ μ ^ (m + 1 - i))
    (s : ℕ) {x : V} {M : ℝ} (hx : ∀ i, ‖hv.basis.repr x i‖ * μ ^ (i : ℕ) ≤ M) (i : Fin (m + 1)) :
    ‖hv.basis.repr ((⇑D)^[s] x) i‖ * μ ^ (i : ℕ) ≤ μ ^ s * M := by
  induction s generalizing i with
  | zero => simpa using hx i
  | succ s ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact norm_repr_apply_mul_pow_le hD hv hc hcμ hμ hcoef ih i

/-- The upper bound with a positive weight, in terms of the coordinates of `Dᵐ⁺¹ v`. -/
private theorem gelfandRadius_le_of_norm_repr_le [CompleteSpace F]
    (hD : IsDifferentialModuleMap F D.toAddMonoidHom)
    (hv : IsCyclicVector F D.toAddMonoidHom (m + 1) v) {c μ : ℝ}
    (hc : ∀ a : F, ‖a′‖ ≤ c * ‖a‖) (hcμ : c ≤ μ) (hμ : 0 < μ)
    (hcoef : ∀ i : Fin (m + 1), ‖hv.basis.repr ((⇑D)^[m + 1] v) i‖ ≤ μ ^ (m + 1 - i)) :
    gelfandRadius D ≤ μ := by
  set b := hv.basis
  set K := ‖(b.equivFunL : V →L[F] Fin (m + 1) → F)‖
  set S := ∑ j : Fin (m + 1), K * μ ^ (j : ℕ)
  have hS : 0 ≤ S := sum_nonneg fun _ _ ↦ by positivity
  have hB : 0 ≤ ∑ i : Fin (m + 1), ‖b i‖ / μ ^ (i : ℕ) := sum_nonneg fun _ _ ↦ by positivity
  refine gelfandRadius_le_of_bound (C := (∑ i : Fin (m + 1), ‖b i‖ / μ ^ (i : ℕ)) * S) hμ.le
    fun s ↦ NormedAddGroupHom.opNorm_le_bound _ (mul_nonneg (mul_nonneg hB hS) (by positivity))
      fun x ↦ ?_
  have hx (i : Fin (m + 1)) : ‖b.repr x i‖ * μ ^ (i : ℕ) ≤ S * ‖x‖ := by
    calc ‖b.repr x i‖ * μ ^ (i : ℕ) ≤ K * ‖x‖ * μ ^ (i : ℕ) := by
          gcongr; exact b.norm_repr_le_opNorm_equivFunL_mul i x
      _ = K * μ ^ (i : ℕ) * ‖x‖ := by ring
      _ ≤ S * ‖x‖ := by
          gcongr
          exact single_le_sum (f := fun j : Fin (m + 1) ↦ K * μ ^ (j : ℕ))
            (fun _ _ ↦ by positivity) (mem_univ i)
  rw [pow_apply_eq_iterate]
  conv_lhs => rw [← b.sum_repr ((⇑D)^[s] x)]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖b.repr ((⇑D)^[s] x) i • b i‖
        ≤ ∑ i : Fin (m + 1), μ ^ s * (S * ‖x‖) / μ ^ (i : ℕ) * ‖b i‖ := by
        refine sum_le_sum fun i _ ↦ ?_
        rw [norm_smul]
        gcongr
        rw [le_div_iff₀ (by positivity)]
        exact norm_repr_iterate_mul_pow_le hD hv hc hcμ hμ.le hcoef s hx i
    _ = ∑ i : Fin (m + 1), ‖b i‖ / μ ^ (i : ℕ) * (S * μ ^ s * ‖x‖) :=
        sum_congr rfl fun i _ ↦ by ring
    _ = (∑ i : Fin (m + 1), ‖b i‖ / μ ^ (i : ℕ)) * S * μ ^ s * ‖x‖ := by
        rw [← sum_mul]; ring

/-- The first half of one step of the lower bound: if `c < λ` bounds the derivation, the
coefficient bounds `‖cᵢ‖ < λᵐ⁺¹⁻ⁱ` are strict below `j`, and the weighted coordinates of `x` (for
the weights `λⁱ`) are at most `M > 0`, strictly so below `j`, then the weighted coordinates of
`D x` below `j` are less than `λ M`. -/
private theorem norm_repr_apply_mul_pow_lt (hD : IsDifferentialModuleMap F D.toAddMonoidHom)
    (hv : IsCyclicVector F D.toAddMonoidHom (m + 1) v) {c l M : ℝ}
    (hc : ∀ a : F, ‖a′‖ ≤ c * ‖a‖) (hcl : c < l) (hM : 0 < M) {j : Fin (m + 1)}
    (hlt : ∀ i < j, ‖hv.basis.repr ((⇑D)^[m + 1] v) i‖ < l ^ (m + 1 - i))
    {x : V} (hx : ∀ i, ‖hv.basis.repr x i‖ * l ^ (i : ℕ) ≤ M)
    (hlo : ∀ i < j, ‖hv.basis.repr x i‖ * l ^ (i : ℕ) < M) {i : Fin (m + 1)} (hi : i < j) :
    ‖hv.basis.repr (D x) i‖ * l ^ (i : ℕ) < l * M := by
  have hl : 0 < l := ((by simpa using (norm_nonneg _).trans (hc 1)) : 0 ≤ c).trans_lt hcl
  rw [repr_apply hD hv]
  refine norm_add_add_mul_lt (by positivity) (norm_deriv_mul_lt hc hcl hM (by positivity) (hx i))
    ?_ (norm_cases_mul_pow_lt hl hM fun k hk ↦ hlo _ (Fin.castSucc_lt_succ.trans (hk ▸ hi)))
  rcases eq_or_ne (hv.basis.repr x (Fin.last m)) 0 with h0 | h0
  · simpa [h0] using mul_pos hl hM
  · exact (norm_mul_mul_pow_lt hl h0 (by omega) (hlt i hi)).trans_le
      (by gcongr; simpa using hx (Fin.last m))

/-- The second half of one step of the lower bound. Suppose that `c < λ` bounds the derivation and
that `‖cᵢ‖ ≤ λᵐ⁺¹⁻ⁱ` for all `i`, with equality at `j`. If the weighted coordinates of `x` (for the
weights `λⁱ`) are at most `M > 0`, strictly so below `j`, and `M` is attained at an index `≥ j`,
then `λ M` is attained by a weighted coordinate of `D x` at an index `≥ j`. -/
private theorem exists_norm_repr_apply_mul_pow_eq
    (hD : IsDifferentialModuleMap F D.toAddMonoidHom)
    (hv : IsCyclicVector F D.toAddMonoidHom (m + 1) v) {c l M : ℝ}
    (hc : ∀ a : F, ‖a′‖ ≤ c * ‖a‖) (hcl : c < l) (hM : 0 < M)
    (hcoef : ∀ i : Fin (m + 1), ‖hv.basis.repr ((⇑D)^[m + 1] v) i‖ ≤ l ^ (m + 1 - i))
    {j : Fin (m + 1)} (heq : ‖hv.basis.repr ((⇑D)^[m + 1] v) j‖ = l ^ (m + 1 - j))
    {x : V} (hx : ∀ i, ‖hv.basis.repr x i‖ * l ^ (i : ℕ) ≤ M)
    (hlo : ∀ i < j, ‖hv.basis.repr x i‖ * l ^ (i : ℕ) < M)
    (hhi : ∃ i, j ≤ i ∧ ‖hv.basis.repr x i‖ * l ^ (i : ℕ) = M) :
    ∃ i, j ≤ i ∧ ‖hv.basis.repr (D x) i‖ * l ^ (i : ℕ) = l * M := by
  have hl : 0 < l := ((by simpa using (norm_nonneg _).trans (hc 1)) : 0 ≤ c).trans_lt hcl
  by_cases hL : ‖hv.basis.repr x (Fin.last m)‖ * l ^ (Fin.last m : ℕ) = M
  · -- the last coordinate is dominant: then so is the coordinate `j` of `D x`
    refine ⟨j, le_rfl, ?_⟩
    rw [repr_apply hD hv]
    refine norm_add_add_mul_eq (by positivity) ?_
      (norm_deriv_mul_lt hc hcl hM (by positivity) (hx j))
      (norm_cases_mul_pow_lt hl hM fun k hk ↦ hlo _ (hk ▸ Fin.castSucc_lt_succ))
    rw [norm_mul, mul_assoc, heq, ← pow_add, Nat.sub_add_cancel (by omega), pow_succ', ← hL,
      Fin.val_last]
    ring
  · -- otherwise a coordinate `k < m` with `j ≤ k` is dominant, and then so is `k + 1` in `D x`
    obtain ⟨i, hji, hi⟩ := hhi
    obtain ⟨k, rfl⟩ : ∃ k : Fin m, k.castSucc = i :=
      Fin.exists_castSucc_eq.mpr fun h ↦ hL (by rwa [h] at hi)
    refine ⟨k.succ, hji.trans Fin.castSucc_lt_succ.le, ?_⟩
    rw [repr_apply hD hv, add_comm (hv.basis.repr x (Fin.last m) * _)]
    refine norm_add_add_mul_eq (by positivity) (by rw [norm_cases_succ_mul_pow, hi])
      (norm_deriv_mul_lt hc hcl hM (by positivity) (hx _)) ?_
    have hLlt : ‖hv.basis.repr x (Fin.last m)‖ * l ^ m < M :=
      lt_of_le_of_ne (by simpa using hx (Fin.last m)) (by simpa using hL)
    exact (norm_mul_mul_pow_le hl.le (by omega) (hcoef _)).trans_lt
      (mul_lt_mul_of_pos_left hLlt hl)

/-- The lower bound for the iterates on the last basis vector `Dᵐ v`: the largest weighted
coordinate of `Dˢ (Dᵐ v)` is `λˢ λᵐ`, and it is attained at an index `≥ j`. -/
private theorem exists_norm_repr_iterate_mul_pow_eq
    (hD : IsDifferentialModuleMap F D.toAddMonoidHom)
    (hv : IsCyclicVector F D.toAddMonoidHom (m + 1) v) {c l : ℝ}
    (hc : ∀ a : F, ‖a′‖ ≤ c * ‖a‖) (hcl : c < l)
    (hcoef : ∀ i : Fin (m + 1), ‖hv.basis.repr ((⇑D)^[m + 1] v) i‖ ≤ l ^ (m + 1 - i))
    {j : Fin (m + 1)} (hlt : ∀ i < j, ‖hv.basis.repr ((⇑D)^[m + 1] v) i‖ < l ^ (m + 1 - i))
    (heq : ‖hv.basis.repr ((⇑D)^[m + 1] v) j‖ = l ^ (m + 1 - j)) (s : ℕ) :
    (∀ i, ‖hv.basis.repr ((⇑D)^[s] (hv.basis (Fin.last m))) i‖ * l ^ (i : ℕ) ≤ l ^ s * l ^ m) ∧
      (∀ i < j, ‖hv.basis.repr ((⇑D)^[s] (hv.basis (Fin.last m))) i‖ * l ^ (i : ℕ) <
        l ^ s * l ^ m) ∧
      ∃ i, j ≤ i ∧
        ‖hv.basis.repr ((⇑D)^[s] (hv.basis (Fin.last m))) i‖ * l ^ (i : ℕ) = l ^ s * l ^ m := by
  have hc0 : 0 ≤ c := by simpa using (norm_nonneg _).trans (hc 1)
  have hl : 0 < l := hc0.trans_lt hcl
  induction s with
  | zero =>
    have hrepr (i : Fin (m + 1)) : ‖hv.basis.repr (hv.basis (Fin.last m)) i‖ * l ^ (i : ℕ) =
        if i = Fin.last m then l ^ m else 0 := by
      rw [hv.basis.repr_self, Finsupp.single_apply]
      split_ifs with h <;> simp_all
    simp only [Function.iterate_zero, id, pow_zero, one_mul, hrepr]
    refine ⟨fun i ↦ by split_ifs <;> first | exact le_rfl | positivity, fun i hi ↦ ?_,
      Fin.last m, Fin.le_last j, by simp⟩
    simpa [(hi.trans_le (Fin.le_last j)).ne] using pow_pos hl m
  | succ s ih =>
    obtain ⟨hle, hlo, hhi⟩ := ih
    simp only [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact ⟨norm_repr_apply_mul_pow_le hD hv hc hcl.le hl.le hcoef hle,
      fun i hi ↦ norm_repr_apply_mul_pow_lt hD hv hc hcl (by positivity) hlt hle hlo hi,
      exists_norm_repr_apply_mul_pow_eq hD hv hc hcl (by positivity) hcoef heq hle hlo hhi⟩

end Ultrametric

section Complete

variable [CompleteSpace F] [IsUltrametricDist F]

/-- **Upper bound for the spectral norm.** Let `v` be a cyclic vector of rank `n` with cyclic
relation `P = ∑ aᵢ Tⁱ`, over a complete nonarchimedean differential field whose derivation is
bounded by `c`, `‖a′‖ ≤ c * ‖a‖`. If `c ≤ μ` and `‖aᵢ‖ ≤ μⁿ⁻ⁱ` for all `i < n`, then
`|D|_sp ≤ μ`. -/
theorem gelfandRadius_le_of_norm_coeff_twistedRelation_le
    (hD : IsDifferentialModuleMap F D.toAddMonoidHom)
    (hv : IsCyclicVector F D.toAddMonoidHom n v) {c μ : ℝ} (hc : ∀ a : F, ‖a′‖ ≤ c * ‖a‖)
    (hcμ : c ≤ μ) (h : ∀ i : Fin n, ‖coeff (hv.twistedRelation hD) i‖ ≤ μ ^ (n - i)) :
    gelfandRadius D ≤ μ := by
  have hc0 : 0 ≤ c := by simpa using (norm_nonneg _).trans (hc 1)
  have hμ : 0 ≤ μ := hc0.trans hcμ
  cases n with
  | zero =>
    have hV (x : V) : x = 0 := by simpa using (hv.basis.sum_repr x).symm
    refine (gelfandRadius_le_norm D).trans (le_trans ?_ hμ)
    exact NormedAddGroupHom.opNorm_le_bound _ le_rfl fun x ↦ by simp [hV (D x)]
  | succ m =>
    refine le_of_forall_gt_imp_ge_of_dense fun μ' hμ' ↦ ?_
    refine gelfandRadius_le_of_norm_repr_le hD hv hc (hcμ.trans hμ'.le) (hμ.trans_lt hμ')
      fun i ↦ ?_
    rw [← norm_coeff_twistedRelation hD hv]
    exact (h i).trans (pow_le_pow_left₀ hμ hμ'.le _)

/-- **Lower bound for the spectral norm.** Let `v` be a cyclic vector of rank `n` with cyclic
relation `P = ∑ aᵢ Tⁱ`, over a complete nonarchimedean differential field whose derivation is
bounded by `c`, `‖a′‖ ≤ c * ‖a‖`. If `c < λ`, `‖aᵢ‖ ≤ λⁿ⁻ⁱ` for all `i < n`, with equality for
some `i`, then `λ ≤ |D|_sp`. -/
theorem le_gelfandRadius_of_norm_coeff_twistedRelation_le
    (hD : IsDifferentialModuleMap F D.toAddMonoidHom)
    (hv : IsCyclicVector F D.toAddMonoidHom n v) {c l : ℝ} (hc : ∀ a : F, ‖a′‖ ≤ c * ‖a‖)
    (hcl : c < l) (h : ∀ i : Fin n, ‖coeff (hv.twistedRelation hD) i‖ ≤ l ^ (n - i))
    (hj : ∃ j : Fin n, ‖coeff (hv.twistedRelation hD) j‖ = l ^ (n - j)) :
    l ≤ gelfandRadius D := by
  classical
  obtain ⟨j, hj⟩ := hj
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero j.pos.ne'
  have hc0 : 0 ≤ c := by simpa using (norm_nonneg _).trans (hc 1)
  have hl : 0 < l := hc0.trans_lt hcl
  simp only [norm_coeff_twistedRelation hD hv] at h hj
  -- the least index at which the bound on the coefficients is attained
  set S := univ.filter fun i : Fin (m + 1) ↦
    ‖hv.basis.repr ((⇑D)^[m + 1] v) i‖ = l ^ (m + 1 - i)
  have hS : S.Nonempty := ⟨j, by simpa [S] using hj⟩
  have hmin : ‖hv.basis.repr ((⇑D)^[m + 1] v) (S.min' hS)‖ = l ^ (m + 1 - S.min' hS) := by
    simpa [S] using S.min'_mem hS
  have hlt (i : Fin (m + 1)) (hi : i < S.min' hS) :
      ‖hv.basis.repr ((⇑D)^[m + 1] v) i‖ < l ^ (m + 1 - i) :=
    (h i).lt_of_ne fun he ↦ (S.min'_le i (by simpa [S] using he)).not_gt hi
  -- `‖Dˢ‖` grows at least like `λˢ`, by the dominant coordinates of `Dˢ (Dᵐ v)`
  set b := hv.basis
  set K := ‖(b.equivFunL : V →L[F] Fin (m + 1) → F)‖
  set y := b (Fin.last m)
  have hpow (s : ℕ) : ‖l ^ s‖ ≤ K * ‖y‖ * max 1 l ^ m / l ^ m * ‖D ^ s‖ := by
    obtain ⟨i, -, hi⟩ := (exists_norm_repr_iterate_mul_pow_eq hD hv hc hcl h hlt hmin s).2.2
    rw [Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc l ^ s * l ^ m = ‖b.repr ((⇑D)^[s] y) i‖ * l ^ (i : ℕ) := hi.symm
      _ ≤ K * (‖D ^ s‖ * ‖y‖) * max 1 l ^ m := by
        gcongr
        · rw [← pow_apply_eq_iterate]
          exact (b.norm_repr_le_opNorm_equivFunL_mul i _).trans
            (by gcongr; exact NormedAddGroupHom.le_opNorm _ _)
        · exact (pow_le_pow_left₀ hl.le (le_max_right 1 l) _).trans
            (pow_le_pow_right₀ (le_max_left 1 l) (Nat.lt_succ_iff.mp i.isLt))
      _ = K * ‖y‖ * max 1 l ^ m * ‖D ^ s‖ := by ring
  calc l = gelfandRadius l := by
        rw [IsPowMul.gelfandRadius_eq_norm (fun a n _ ↦ norm_pow a n), Real.norm_of_nonneg hl.le]
    _ ≤ gelfandRadius D := gelfandRadius_le_of_norm_pow_le _ hpow

/-- **The spectral norm of a pure cyclic presentation.** If `c < λ`, `‖aᵢ‖ ≤ λⁿ⁻ⁱ` for all `i < n`
with equality for some `i`, then `|D|_sp = λ`. -/
theorem gelfandRadius_eq_of_norm_coeff_twistedRelation_le
    (hD : IsDifferentialModuleMap F D.toAddMonoidHom)
    (hv : IsCyclicVector F D.toAddMonoidHom n v) {c l : ℝ} (hc : ∀ a : F, ‖a′‖ ≤ c * ‖a‖)
    (hcl : c < l) (h : ∀ i : Fin n, ‖coeff (hv.twistedRelation hD) i‖ ≤ l ^ (n - i))
    (hj : ∃ j : Fin n, ‖coeff (hv.twistedRelation hD) j‖ = l ^ (n - j)) :
    gelfandRadius D = l :=
  (gelfandRadius_le_of_norm_coeff_twistedRelation_le hD hv hc hcl.le h).antisymm
    (le_gelfandRadius_of_norm_coeff_twistedRelation_le hD hv hc hcl h hj)

/-- **The Christol–Dwork theorem.** Let `F` be a complete nonarchimedean differential field whose
derivation is bounded by `c`, `‖a′‖ ≤ c * ‖a‖`, and let `v` be a cyclic vector of rank `n` for
the differential module `(V, D)`, with cyclic relation `P = Tⁿ + ∑_{i < n} aᵢ Tⁱ`, so that
`V ≅ F{T} ⧸ F{T} P`. Then `max c |D|_sp = max c λ_P`, where
`λ_P = max_{i < n} ‖aᵢ‖ ^ (1 / (n - i))`. -/
theorem max_gelfandRadius_eq_max_iSup_norm_coeff_rpow
    (hD : IsDifferentialModuleMap F D.toAddMonoidHom)
    (hv : IsCyclicVector F D.toAddMonoidHom n v) {c : ℝ} (hc : ∀ a : F, ‖a′‖ ≤ c * ‖a‖) :
    max c (gelfandRadius D) =
      max c (⨆ i : Fin n, ‖coeff (hv.twistedRelation hD) i‖ ^ (((n - i : ℕ) : ℝ)⁻¹)) := by
  set f := fun i : Fin n ↦ ‖coeff (hv.twistedRelation hD) i‖ ^ (((n - i : ℕ) : ℝ)⁻¹)
  have hc0 : 0 ≤ c := by simpa using (norm_nonneg _).trans (hc 1)
  have hL0 : 0 ≤ ⨆ i, f i := Real.iSup_nonneg fun _ ↦ by positivity
  have hne (i : Fin n) : n - i ≠ 0 := by have := i.isLt; omega
  have hle (i : Fin n) {μ : ℝ} (hμ : ⨆ i, f i ≤ μ) (hμ0 : 0 ≤ μ) :
      ‖coeff (hv.twistedRelation hD) i‖ ≤ μ ^ (n - i) := by
    have hpos : (0 : ℝ) < ((n - i : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (hne i)
    have := (le_ciSup (Set.finite_range f).bddAbove i).trans hμ
    rwa [Real.rpow_inv_le_iff_of_pos (norm_nonneg _) hμ0 hpos, Real.rpow_natCast] at this
  refine le_antisymm (max_le (le_max_left _ _) ?_) (max_le (le_max_left _ _) ?_)
  · exact gelfandRadius_le_of_norm_coeff_twistedRelation_le hD hv hc (le_max_left _ _)
      fun i ↦ hle i (le_max_right _ _) (hc0.trans (le_max_left _ _))
  rcases le_or_gt (⨆ i, f i) c with hLc | hcL
  · exact hLc.trans (le_max_left _ _)
  refine le_max_of_le_right (le_gelfandRadius_of_norm_coeff_twistedRelation_le hD hv hc hcL
    (fun i ↦ hle i le_rfl hL0) ?_)
  have : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Real.iSup_of_isEmpty] at hcL
    exact hcL.not_ge hc0
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := f)
  exact ⟨j, by rw [← hj, Real.rpow_inv_natCast_pow (norm_nonneg _) (hne j)]⟩

/-- **The Christol–Dwork theorem, beyond the derivation.** If
`λ_P = max_{i < n} ‖aᵢ‖ ^ (1 / (n - i))` exceeds the bound `c` on the derivation, then the spectral
norm of `D` is `λ_P`. -/
theorem gelfandRadius_eq_iSup_norm_coeff_rpow
    (hD : IsDifferentialModuleMap F D.toAddMonoidHom)
    (hv : IsCyclicVector F D.toAddMonoidHom n v) {c : ℝ} (hc : ∀ a : F, ‖a′‖ ≤ c * ‖a‖)
    (hcL : c < ⨆ i : Fin n, ‖coeff (hv.twistedRelation hD) i‖ ^ (((n - i : ℕ) : ℝ)⁻¹)) :
    gelfandRadius D =
      ⨆ i : Fin n, ‖coeff (hv.twistedRelation hD) i‖ ^ (((n - i : ℕ) : ℝ)⁻¹) := by
  have h := max_gelfandRadius_eq_max_iSup_norm_coeff_rpow hD hv hc
  rw [max_eq_right hcL.le, max_eq_iff] at h
  exact (h.resolve_left fun h' ↦ hcL.ne h'.1).1

/-- **The Christol–Dwork theorem, Newton polygon form.** Let the norm of `F` be
`‖x‖ = b ^ (-w x)` for an additive valuation `w` and `1 < b`, and suppose the derivation is
bounded by `c`, `‖a′‖ ≤ c * ‖a‖`. If `σ` is the greatest finite slope of the Newton polygon of the
cyclic relation `P` of `v` (whose points are `(i, w aᵢ)`), then `max c |D|_sp = max c (b ^ σ)`. -/
theorem max_gelfandRadius_eq_max_rpow_of_mem_newtonSlopes
    (hD : IsDifferentialModuleMap F D.toAddMonoidHom)
    (hv : IsCyclicVector F D.toAddMonoidHom n v) {c : ℝ} (hc : ∀ a : F, ‖a′‖ ≤ c * ‖a‖)
    {w : AddValuation F (WithTop ℝ)} {b : ℝ} (hb : 1 < b)
    (hw : ∀ x ≠ 0, ‖x‖ = b ^ (-(w x).untop₀)) {σ : ℝ}
    (hσ : σ ∈ (hv.twistedRelation hD).newtonSlopes w)
    (hle : ∀ s ∈ (hv.twistedRelation hD).newtonSlopes w, s ≤ σ) :
    max c (gelfandRadius D) = max c (b ^ σ) := by
  rw [newtonSlopes_def] at hσ hle
  have h := Polynomial.rpow_eq_iSup_norm_coeff_div_rpow_of_mem_newtonSlopes hb hw hσ hle
  rw [natDegree_toPolynomial, leadingCoeff_toPolynomial, natDegree_twistedRelation,
    leadingCoeff_twistedRelation, norm_one] at h
  simp only [div_one, coeff_toPolynomial] at h
  rw [max_gelfandRadius_eq_max_iSup_norm_coeff_rpow hD hv hc, h]

/-- **The Christol–Dwork theorem, Newton polygon form, beyond the derivation.** If the greatest
finite slope `σ` of the Newton polygon of the cyclic relation satisfies `c < b ^ σ`, then
`|D|_sp = b ^ σ`. -/
theorem gelfandRadius_eq_rpow_of_mem_newtonSlopes
    (hD : IsDifferentialModuleMap F D.toAddMonoidHom)
    (hv : IsCyclicVector F D.toAddMonoidHom n v) {c : ℝ} (hc : ∀ a : F, ‖a′‖ ≤ c * ‖a‖)
    {w : AddValuation F (WithTop ℝ)} {b : ℝ} (hb : 1 < b)
    (hw : ∀ x ≠ 0, ‖x‖ = b ^ (-(w x).untop₀)) {σ : ℝ}
    (hσ : σ ∈ (hv.twistedRelation hD).newtonSlopes w)
    (hle : ∀ s ∈ (hv.twistedRelation hD).newtonSlopes w, s ≤ σ) (hcσ : c < b ^ σ) :
    gelfandRadius D = b ^ σ := by
  have h := max_gelfandRadius_eq_max_rpow_of_mem_newtonSlopes hD hv hc hb hw hσ hle
  rw [max_eq_right hcσ.le, max_eq_iff] at h
  exact (h.resolve_left fun h' ↦ hcσ.ne h'.1).1

/-- **The Christol–Dwork theorem without finite slopes.** If the Newton polygon of the cyclic
relation has no finite slopes, as for `P = Tⁿ`, then `|D|_sp ≤ c` for every bound `c` on the
derivation, `‖a′‖ ≤ c * ‖a‖`. -/
theorem gelfandRadius_le_of_newtonSlopes_eq_zero
    (hD : IsDifferentialModuleMap F D.toAddMonoidHom)
    (hv : IsCyclicVector F D.toAddMonoidHom n v) {c : ℝ} (hc : ∀ a : F, ‖a′‖ ≤ c * ‖a‖)
    {w : AddValuation F (WithTop ℝ)} (h : (hv.twistedRelation hD).newtonSlopes w = 0) :
    gelfandRadius D ≤ c := by
  rw [newtonSlopes_def] at h
  have h0 := Polynomial.iSup_norm_coeff_div_rpow_eq_zero_of_newtonSlopes_eq_zero h
  rw [natDegree_toPolynomial, leadingCoeff_toPolynomial, natDegree_twistedRelation,
    leadingCoeff_twistedRelation, norm_one] at h0
  simp only [div_one, coeff_toPolynomial] at h0
  have hc0 : 0 ≤ c := by simpa using (norm_nonneg _).trans (hc 1)
  have := max_gelfandRadius_eq_max_iSup_norm_coeff_rpow hD hv hc
  rw [h0, max_eq_left hc0] at this
  exact this ▸ le_max_right c _

/-- **The Christol–Dwork theorem in rank one.** If `e` spans `V` and `D e = f • e`, so that
`V ≅ F{T} ⧸ F{T} (T - f)`, then `max c |D|_sp = max c ‖f‖` for every bound `c` on the derivation,
`‖a′‖ ≤ c * ‖a‖`. -/
theorem max_gelfandRadius_eq_max_norm_of_apply_eq_smul
    (hD : IsDifferentialModuleMap F D.toAddMonoidHom) {e : V}
    (he : IsCyclicVector F D.toAddMonoidHom 1 e) {f : F} (hDe : D e = f • e) {c : ℝ}
    (hc : ∀ a : F, ‖a′‖ ≤ c * ‖a‖) :
    max c (gelfandRadius D) = max c ‖f‖ := by
  rw [max_gelfandRadius_eq_max_iSup_norm_coeff_rpow hD he hc, he.twistedRelation_eq_X_sub_C hD hDe]
  simp

end Complete

end IsCyclicVector

end TauCeti
