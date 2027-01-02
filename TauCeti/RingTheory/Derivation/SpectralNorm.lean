/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Analysis.Normed.Group.HomRing
public import TauCeti.RingTheory.Derivation.CyclicVector
import Mathlib.Analysis.Normed.Ring.Ultra
import TauCeti.Analysis.Normed.Algebra.GelfandRadius
import TauCeti.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.SpecificLimits.RootTest

/-!
# The spectral norm of a differential module

Let `F` be a normed field with a derivation `a ↦ a′` and let `(V, D)` be a differential module over
`F`, with `V` normed compatibly with `F`. When `D` is bounded, its *spectral norm* is
`|D|_sp = lim ‖Dˢ‖ ^ (1 / s)`, the limit of the `s`-th roots of the operator norms of its iterates.
The operator `D` is additive but linear only over the constants, so we view it as an element of
the normed ring `NormedAddGroupHom V V` of bounded additive endomorphisms; its spectral norm is
then Mathlib's `gelfandRadius D`, and Mathlib's `tendsto_gelfandRadius` says that the limit
exists. The spectral norm `|∂|_{F,sp}` of the field is the case `V = F`, `D = ∂`. These are the
invariants from which the generic radius of convergence of a differential module over `F` is
defined. The Christol–Dwork theorem computes `max |∂|_F |D|_sp`, where `|∂|_F` is the operator
norm of the derivation, from the Newton polygon of a cyclic presentation of `V`.

If `F` is complete, `V` is finite-dimensional and the derivation is bounded, then `D` is bounded
for every norm on `V` (`TauCeti.IsDifferentialModuleMap.exists_norm_le`), and the spectral norm
does not depend on the norm, nor on `V` up to isomorphism of differential modules
(`TauCeti.IsDifferentialModuleMap.gelfandRadius_toNormedAddGroupHom_eq`). When the norm of `F` is
nonarchimedean (the norm of `V` need not be):

* `|∂|_{F,sp} ≤ |D|_sp` whenever `V ≠ 0`
  (`TauCeti.IsDifferentialModuleMap.gelfandRadius_le_gelfandRadius`). By the inverse Leibniz
  rule, multiplication by `a⁽ˢ⁾` is `∑ (-1)ʲ (s choose i) Dⁱ ∘ a ∘ Dʲ`, a sum of `s + 1` terms
  whose binomial coefficients have norm at most one.
* For a basis `b` of `V`, let `Dₛ` be the matrix of `Dˢ`, with entries `b.repr (Dˢ (b j)) i`.
  Then `max |∂|_{F,sp} |D|_sp = max |∂|_{F,sp} (limsup ‖Dₛ‖ ^ (1 / s))`, where `‖Dₛ‖` is the
  largest norm of an entry (`TauCeti.IsDifferentialModuleMap.max_gelfandRadius_eq_max_limsup`).
  In particular the right-hand side does not depend on the basis, and when `V ≠ 0` the spectral
  norm is `max |∂|_{F,sp} (limsup ‖Dₛ‖ ^ (1 / s))`
  (`TauCeti.IsDifferentialModuleMap.gelfandRadius_eq_max_limsup`).
* In rank one, if `D e = f • e` and `‖a′‖ ≤ c * ‖a‖` for some `c` with `c < ‖f‖`, then
  `|D|_sp = ‖f‖`
  (`TauCeti.IsDifferentialModuleMap.gelfandRadius_eq_norm_of_apply_eq_smul`). For every such `c`,
  `max c |D|_sp = max c ‖f‖`
  (`TauCeti.IsDifferentialModuleMap.max_gelfandRadius_eq_max_norm_of_apply_eq_smul`).

The spectral norm and the operator norm differ: if `K` is a complete nonarchimedean field of
characteristic `0` and residue characteristic `p > 0`, then on the completion of `K(t)` for the
`ρ`-Gauss norm, `d/dt` has operator norm `ρ⁻¹` and spectral norm `‖p‖ ^ (1 / (p - 1)) * ρ⁻¹`
(see Kedlaya's *p-adic Differential Equations* below). When the residue characteristic is `0`,
the two agree.

## Main definitions

* `TauCeti.IsDifferentialModuleMap.toNormedAddGroupHom`: a differential operator on a
  finite-dimensional normed space over a complete field with bounded derivation, as a bounded
  additive endomorphism.

## References

* K. S. Kedlaya, *Swan conductors for p-adic differential modules, I: A local construction*,
  Algebra Number Theory 1 (2007), Definition 1.1.7.
* G. Christol, B. Dwork, *Modules différentiels sur des couronnes*, Ann. Inst. Fourier 44 (1994),
  Proposition 1.3.
* K. S. Kedlaya, *p-adic Differential Equations*, Cambridge Studies in Advanced Mathematics 125,
  Chapter 6.
-/

public section

open Filter Finset Module
open scoped Differential Topology

namespace TauCeti

namespace IsDifferentialModuleMap

section NormedField

variable {F V : Type*} [NormedField F] [Differential F] [NormedAddCommGroup V] [NormedSpace F V]
  {D : NormedAddGroupHom V V}

/-- The iterates of a bounded additive map representing the derivation of `F` are the iterates
of the derivation. -/
private theorem pow_apply_eq_iterate_deriv {d : NormedAddGroupHom F F} (hd : ∀ a, d a = a′)
    (s : ℕ) (a : F) : (d ^ s) a = (⇑(Differential.deriv : Derivation ℤ F F))^[s] a := by
  rw [pow_apply_eq_iterate]
  congr 1
  exact funext hd

/-- **The spectral norm of a differential module dominates that of the field**,
`|∂|_{F,sp} ≤ |D|_sp`, for a nonzero differential module over a nonarchimedean field. -/
theorem gelfandRadius_le_gelfandRadius [Nontrivial V] [IsUltrametricDist F]
    (hD : IsDifferentialModuleMap F D.toAddMonoidHom) {d : NormedAddGroupHom F F}
    (hd : ∀ a, d a = a′) : gelfandRadius d ≤ gelfandRadius D := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  obtain ⟨C, hC, hDC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt D hr
  have hr0 : 0 ≤ r := (gelfandRadius_nonneg D).trans hr.le
  refine gelfandRadius_le_of_norm_pow_le_succ_mul (C := C * C) hr0 fun s ↦
    NormedAddGroupHom.opNorm_le_bound _ (by positivity) fun a ↦ ?_
  refine le_of_mul_le_mul_right ?_ hv0
  rw [← norm_smul, pow_apply_eq_iterate_deriv hd, hD.iterate_deriv_smul_eq_sum]
  -- each of the `s + 1` summands is at most `C * C * r ^ s * ‖a‖ * ‖v‖`
  refine (norm_sum_le _ _).trans <| (sum_le_sum (g := fun _ ↦ C * C * r ^ s * ‖a‖ * ‖v‖)
    fun ij hij ↦ ?_).trans_eq ?_
  swap
  · rw [sum_const, Nat.card_antidiagonal, nsmul_eq_mul]
    push_cast
    ring
  -- integers have norm at most one in `F`
  rw [← Int.cast_smul_eq_zsmul F, norm_smul]
  refine (mul_le_of_le_one_left (norm_nonneg _)
    (IsUltrametricDist.norm_intCast_le_one F _)).trans ?_
  rw [NormedAddGroupHom.coe_toAddMonoidHom, ← pow_apply_eq_iterate, ← pow_apply_eq_iterate]
  calc ‖(D ^ ij.1) (a • (D ^ ij.2) v)‖ ≤ ‖D ^ ij.1‖ * (‖a‖ * (‖D ^ ij.2‖ * ‖v‖)) := by
        refine (NormedAddGroupHom.le_opNorm _ _).trans ?_
        rw [norm_smul]
        gcongr
        exact NormedAddGroupHom.le_opNorm _ _
    _ ≤ C * r ^ ij.1 * (‖a‖ * (C * r ^ ij.2 * ‖v‖)) := by gcongr <;> exact hDC _
    _ = C * C * r ^ s * ‖a‖ * ‖v‖ := by rw [← mem_antidiagonal.1 hij, pow_add]; ring

/-- In rank one, with `D e = f • e`, the operator `D` maps `a • e` to `(a′ + a f) • e`. -/
private theorem apply_smul_eq_of_apply_eq_smul (hD : IsDifferentialModuleMap F D.toAddMonoidHom)
    {e : V} {f : F} (hDe : D e = f • e) (a : F) : D (a • e) = (a′ + a * f) • e := by
  rw [← NormedAddGroupHom.coe_toAddMonoidHom, hD.leibniz, NormedAddGroupHom.coe_toAddMonoidHom,
    hDe, smul_smul, add_smul]

/-- **The spectral norm in rank one.** Over a nonarchimedean field, if `V` is a line spanned by
`e` with `D e = f • e`, and the derivation satisfies `‖a′‖ ≤ c * ‖a‖` for some `c` with
`c < ‖f‖`, then the spectral norm of `D` is `‖f‖`. This is the case `P = T - f` of the
Christol–Dwork theorem, when `‖f‖` exceeds the bound `c` on the derivation. -/
theorem gelfandRadius_eq_norm_of_apply_eq_smul [IsUltrametricDist F]
    (hD : IsDifferentialModuleMap F D.toAddMonoidHom) {e : V} (he : e ≠ 0) (h1 : finrank F V = 1)
    {f : F} (hDe : D e = f • e) {c : ℝ} (hc : ∀ a : F, ‖a′‖ ≤ c * ‖a‖) (hcf : c < ‖f‖) :
    gelfandRadius D = ‖f‖ := by
  refine NormedAddGroupHom.gelfandRadius_eq_of_forall_norm_apply_eq ⟨e, norm_ne_zero_iff.2 he⟩
    fun v ↦ ?_
  obtain ⟨a, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' e he).1 h1 v
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hlt : ‖a′‖ < ‖a * f‖ := by
    rw [norm_mul]
    calc ‖a′‖ ≤ c * ‖a‖ := hc a
      _ < ‖f‖ * ‖a‖ := by gcongr
      _ = ‖a‖ * ‖f‖ := mul_comm _ _
  rw [apply_smul_eq_of_apply_eq_smul hD hDe, norm_smul,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne, max_eq_right hlt.le, norm_smul,
    norm_mul]
  ring

/-- **The Christol–Dwork theorem in rank one.** Over a nonarchimedean field, if `V` is a line
spanned by `e` with `D e = f • e`, so that `V ≅ F{T} ⧸ F{T} (T - f)`, then
`max c |D|_sp = max c ‖f‖` for every bound `c` on the derivation, `‖a′‖ ≤ c * ‖a‖`. -/
theorem max_gelfandRadius_eq_max_norm_of_apply_eq_smul [IsUltrametricDist F]
    (hD : IsDifferentialModuleMap F D.toAddMonoidHom) {e : V} (he : e ≠ 0) (h1 : finrank F V = 1)
    {f : F} (hDe : D e = f • e) {c : ℝ} (hc : ∀ a : F, ‖a′‖ ≤ c * ‖a‖) :
    max c (gelfandRadius D) = max c ‖f‖ := by
  rcases le_or_gt ‖f‖ c with hfc | hcf
  · have hc0 : 0 ≤ c := by simpa using (norm_nonneg _).trans (hc 1)
    rw [max_eq_left hfc, max_eq_left_iff]
    refine (gelfandRadius_le_norm D).trans (NormedAddGroupHom.opNorm_le_bound _ hc0 fun v ↦ ?_)
    obtain ⟨a, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' e he).1 h1 v
    rw [apply_smul_eq_of_apply_eq_smul hD hDe, norm_smul, norm_smul, ← mul_assoc]
    gcongr
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hc a) ?_)
    rw [norm_mul, mul_comm]
    gcongr
  · rw [gelfandRadius_eq_norm_of_apply_eq_smul hD he h1 hDe hc hcf]

end NormedField

section Complete

variable {F V : Type*} [NontriviallyNormedField F] [CompleteSpace F] [Differential F]
  [NormedAddCommGroup V] [NormedSpace F V]

/-- **A differential operator on a finite-dimensional space is bounded.** Over a complete field
whose derivation is bounded, `‖a′‖ ≤ c * ‖a‖`, every differential operator on a
finite-dimensional normed space is bounded, whatever the norm. -/
theorem exists_norm_le [FiniteDimensional F V] {D : V →+ V} (hD : IsDifferentialModuleMap F D)
    (hF : ∃ c, ∀ a : F, ‖a′‖ ≤ c * ‖a‖) : ∃ C, ∀ v, ‖D v‖ ≤ C * ‖v‖ := by
  obtain ⟨c, hc⟩ := hF
  have hc0 : 0 ≤ c := by simpa using (norm_nonneg _).trans (hc 1)
  let b := Module.finBasis F V
  set K := ‖(b.equivFunL : V →L[F] Fin (finrank F V) → F)‖
  refine ⟨∑ i, K * (c * ‖b i‖ + ‖D (b i)‖), fun v ↦ ?_⟩
  conv_lhs => rw [← b.sum_repr v]
  rw [map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [hD.leibniz]
  calc ‖(b.repr v i)′ • b i + b.repr v i • D (b i)‖
      ≤ ‖b.repr v i‖ * (c * ‖b i‖ + ‖D (b i)‖) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, mul_add, ← mul_assoc, mul_comm ‖b.repr v i‖ c]
        gcongr
        exact hc _
    _ ≤ K * ‖v‖ * (c * ‖b i‖ + ‖D (b i)‖) := by
        gcongr
        exact b.norm_repr_le_opNorm_equivFunL_mul i v
    _ = _ := by ring

variable [FiniteDimensional F V] {D : V →+ V}

/-- A differential operator on a finite-dimensional normed space over a complete field with
bounded derivation, as a bounded additive endomorphism
(`TauCeti.IsDifferentialModuleMap.exists_norm_le`). Its Gelfand radius is the spectral norm
of `D`. -/
noncomputable def toNormedAddGroupHom (hD : IsDifferentialModuleMap F D)
    (hF : ∃ c, ∀ a : F, ‖a′‖ ≤ c * ‖a‖) : NormedAddGroupHom V V :=
  D.mkNormedAddGroupHom _ (hD.exists_norm_le hF).choose_spec

@[simp]
theorem coe_toNormedAddGroupHom (hD : IsDifferentialModuleMap F D)
    (hF : ∃ c, ∀ a : F, ‖a′‖ ≤ c * ‖a‖) : ⇑(hD.toNormedAddGroupHom hF) = D := (rfl)

@[simp]
theorem toAddMonoidHom_toNormedAddGroupHom (hD : IsDifferentialModuleMap F D)
    (hF : ∃ c, ∀ a : F, ‖a′‖ ≤ c * ‖a‖) : (hD.toNormedAddGroupHom hF).toAddMonoidHom = D := (rfl)

/-- **The spectral norm is an invariant of the differential module.** If a linear isomorphism
`e : V ≃ₗ[F] W` of finite-dimensional normed spaces intertwines the differential operators, they
have the same spectral norm. Taking `W` to be `V` with another norm (and `e` the identity) shows
that the spectral norm does not depend on the choice of norm on `V`. -/
theorem gelfandRadius_toNormedAddGroupHom_eq {W : Type*} [NormedAddCommGroup W] [NormedSpace F W]
    [FiniteDimensional F W] {E : W →+ W} (hD : IsDifferentialModuleMap F D)
    (hE : IsDifferentialModuleMap F E) (hF : ∃ c, ∀ a : F, ‖a′‖ ≤ c * ‖a‖) (e : V ≃ₗ[F] W)
    (he : ∀ v, e (D v) = E (e v)) :
    gelfandRadius (hD.toNormedAddGroupHom hF) = gelfandRadius (hE.toNormedAddGroupHom hF) :=
  NormedAddGroupHom.gelfandRadius_eq_of_conj e.toContinuousLinearEquiv he

end Complete

section Matrix

/-! ### The spectral norm from the matrices of the iterates -/

variable {F V ι : Type*} [NontriviallyNormedField F] [CompleteSpace F] [Differential F]
  [NormedAddCommGroup V] [NormedSpace F V] [Finite ι] (b : Basis ι F V)
  {D : NormedAddGroupHom V V}

omit [Differential F] in
/-- Every entry of the matrix of `Dˢ` in the basis `b` is bounded by a constant multiple of
`‖Dˢ‖`, uniformly in `s`. -/
private theorem iSup_norm_repr_le [Fintype ι] (s : ℕ) :
    ⨆ i, ⨆ j, ‖b.repr ((D ^ s) (b j)) i‖ ≤
      ‖(b.equivFunL : V →L[F] ι → F)‖ * (∑ j, ‖b j‖) * ‖D ^ s‖ := by
  refine Real.iSup_le (fun i ↦ Real.iSup_le (fun j ↦ ?_) (by positivity)) (by positivity)
  calc ‖b.repr ((D ^ s) (b j)) i‖ ≤ ‖(b.equivFunL : V →L[F] ι → F)‖ * (‖D ^ s‖ * ‖b j‖) :=
        (b.norm_repr_le_opNorm_equivFunL_mul i _).trans
          (by gcongr; exact NormedAddGroupHom.le_opNorm _ _)
    _ ≤ ‖(b.equivFunL : V →L[F] ι → F)‖ * (‖D ^ s‖ * ∑ j, ‖b j‖) := by
        gcongr
        exact single_le_sum (f := fun j ↦ ‖b j‖) (fun _ _ ↦ norm_nonneg _) (mem_univ j)
    _ = _ := by ring

omit [CompleteSpace F] [Finite ι] [Differential F] in
private theorem iSup_norm_repr_nonneg (s : ℕ) : 0 ≤ ⨆ i, ⨆ j, ‖b.repr ((D ^ s) (b j)) i‖ :=
  Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _

/-- The converse estimate: if the entries of the matrices of `Dˢ` and the iterates of the
derivation are both `O(rˢ)`, then the operator norms of the iterates of `D` are `O(s rˢ)`. -/
private theorem exists_norm_pow_le_mul_pow [IsUltrametricDist F]
    (hD : IsDifferentialModuleMap F D.toAddMonoidHom) {d : NormedAddGroupHom F F}
    (hd : ∀ a, d a = a′) {r C₁ C₂ : ℝ} (hr : 0 ≤ r) (hC₂ : 0 ≤ C₂)
    (h₁ : ∀ s, ⨆ i, ⨆ j, ‖b.repr ((D ^ s) (b j)) i‖ ≤ C₁ * r ^ s)
    (h₂ : ∀ s, ‖d ^ s‖ ≤ C₂ * r ^ s) :
    ∃ C, ∀ s : ℕ, ‖D ^ s‖ ≤ (s + 1) * C * r ^ s := by
  have := Fintype.ofFinite ι
  set K := ‖(b.equivFunL : V →L[F] ι → F)‖
  set B := ∑ i, ‖b i‖ with hB_def
  have hC₁ : 0 ≤ C₁ := by simpa using (iSup_norm_repr_nonneg b (D := D) 0).trans (h₁ 0)
  -- the columns of the matrices: `‖Dˡ (b j)‖ ≤ C₁ * B * rˡ`
  have hcol (l : ℕ) (j : ι) : ‖(D ^ l) (b j)‖ ≤ C₁ * r ^ l * B := by
    conv_lhs => rw [← b.sum_repr ((D ^ l) (b j))]
    refine (norm_sum_le _ _).trans ?_
    rw [hB_def, mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    rw [norm_smul]
    gcongr
    exact (le_ciSup ((Set.finite_range _).bddAbove) j).trans
      ((le_ciSup ((Set.finite_range _).bddAbove) i).trans (h₁ l))
  refine ⟨Fintype.card ι * (C₂ * K * (C₁ * B)), fun s ↦
    NormedAddGroupHom.opNorm_le_bound _ (by positivity) fun v ↦ ?_⟩
  conv_lhs => rw [← b.sum_repr v]
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j, ‖(D ^ s) (b.repr v j • b j)‖
      ≤ ∑ _j : ι, ∑ _kl ∈ antidiagonal s, C₂ * K * (C₁ * B) * r ^ s * ‖v‖ := by
        refine sum_le_sum fun j _ ↦ ?_
        rw [pow_apply_eq_iterate, ← NormedAddGroupHom.coe_toAddMonoidHom,
          hD.iterate_smul_eq_sum]
        refine (norm_sum_le _ _).trans (sum_le_sum fun kl hkl ↦ ?_)
        -- natural numbers have norm at most one in `F`
        rw [← Nat.cast_smul_eq_nsmul F, norm_smul]
        refine (mul_le_of_le_one_left (norm_nonneg _)
          (IsUltrametricDist.norm_natCast_le_one F _)).trans ?_
        rw [norm_smul, ← pow_apply_eq_iterate_deriv hd, NormedAddGroupHom.coe_toAddMonoidHom,
          ← pow_apply_eq_iterate]
        calc ‖(d ^ kl.1) (b.repr v j)‖ * ‖(D ^ kl.2) (b j)‖
            ≤ (C₂ * r ^ kl.1 * (K * ‖v‖)) * (C₁ * r ^ kl.2 * B) := by
              gcongr
              · exact (NormedAddGroupHom.le_opNorm _ _).trans
                  (by gcongr; exacts [h₂ _, b.norm_repr_le_opNorm_equivFunL_mul j v])
              · exact hcol _ _
          _ = C₂ * K * (C₁ * B) * r ^ s * ‖v‖ := by
              rw [← mem_antidiagonal.1 hkl, pow_add]; ring
    _ = _ := by
        rw [sum_const, sum_const, card_univ, Nat.card_antidiagonal, nsmul_eq_mul, nsmul_eq_mul]
        push_cast
        ring

/-- **The spectral norm from the matrices of the iterates** (Christol–Dwork). Let `Dₛ` be the
matrix of `Dˢ` in a basis `b` of `V`, with entries `b.repr (Dˢ (b j)) i`, and `‖Dₛ‖` the largest
norm of an entry. Then `max |∂|_{F,sp} |D|_sp = max |∂|_{F,sp} (limsup ‖Dₛ‖ ^ (1 / s))`. In
particular the right-hand side does not depend on the basis. -/
theorem max_gelfandRadius_eq_max_limsup [IsUltrametricDist F]
    (hD : IsDifferentialModuleMap F D.toAddMonoidHom) {d : NormedAddGroupHom F F}
    (hd : ∀ a, d a = a′) :
    max (gelfandRadius d) (gelfandRadius D) = max (gelfandRadius d)
      (limsup (fun s : ℕ ↦ (⨆ i, ⨆ j, ‖b.repr ((D ^ s) (b j)) i‖) ^ (s : ℝ)⁻¹) atTop) := by
  have := Fintype.ofFinite ι
  have hbdd := isBoundedUnder_rpow_inv_of_le_mul_norm_pow (iSup_norm_repr_nonneg b)
    (iSup_norm_repr_le b (D := D))
  have hle := limsup_rpow_inv_le_gelfandRadius_of_le_mul_norm_pow (iSup_norm_repr_nonneg b)
    (iSup_norm_repr_le b (D := D))
  refine le_antisymm (max_le (le_max_left _ _) ?_) (max_le_max le_rfl hle)
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  have hr0 : 0 < r := (gelfandRadius_nonneg d).trans_lt ((le_max_left _ _).trans_lt hr)
  obtain ⟨C₁, hC₁⟩ := exists_le_mul_pow_of_limsup_lt (iSup_norm_repr_nonneg b) hbdd
    ((le_max_right _ _).trans_lt hr)
  obtain ⟨C₂, hC₂, h₂⟩ :=
    norm_pow_le_mul_pow_of_gelfandRadius_lt d ((le_max_left _ _).trans_lt hr)
  obtain ⟨C, hC⟩ := exists_norm_pow_le_mul_pow b hD hd hr0.le hC₂.le hC₁ h₂
  exact gelfandRadius_le_of_norm_pow_le_succ_mul hr0.le hC

/-- For a nonzero differential module, the spectral norm of `D` is
`max |∂|_{F,sp} (limsup ‖Dₛ‖ ^ (1 / s))`, where `‖Dₛ‖` is the largest norm of an entry of the
matrix of `Dˢ` in any basis. -/
theorem gelfandRadius_eq_max_limsup [Nontrivial V] [IsUltrametricDist F]
    (hD : IsDifferentialModuleMap F D.toAddMonoidHom) {d : NormedAddGroupHom F F}
    (hd : ∀ a, d a = a′) :
    gelfandRadius D = max (gelfandRadius d)
      (limsup (fun s : ℕ ↦ (⨆ i, ⨆ j, ‖b.repr ((D ^ s) (b j)) i‖) ^ (s : ℝ)⁻¹) atTop) := by
  rw [← max_gelfandRadius_eq_max_limsup b hD hd,
    max_eq_right (gelfandRadius_le_gelfandRadius hD hd)]

end Matrix

end IsDifferentialModuleMap

end TauCeti
