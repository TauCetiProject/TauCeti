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
defined, and the Christol–Dwork theorem reads them off a cyclic presentation.

If `F` is complete, `V` is finite-dimensional and the derivation is bounded, then `D` is bounded
for every norm on `V` (`TauCeti.IsDifferentialModuleMap.exists_norm_le`), and the spectral norm
does not depend on the norm, nor on `V` up to isomorphism of differential modules
(`TauCeti.IsDifferentialModuleMap.gelfandRadius_toNormedAddGroupHom_eq`). In the nonarchimedean
case:

* `|∂|_{F,sp} ≤ |D|_sp` whenever `V ≠ 0`
  (`TauCeti.IsDifferentialModuleMap.gelfandRadius_le_gelfandRadius`). By the inverse Leibniz
  rule, multiplication by `a⁽ˢ⁾` is `∑ (-1)ʲ (s choose i) Dⁱ ∘ a ∘ Dʲ`, and the binomial
  coefficients have norm at most one.
* For a basis `b` of `V`, let `Dₛ` be the matrix of `Dˢ`, with entries `b.repr (Dˢ (b j)) i`.
  Then `max |∂|_{F,sp} |D|_sp = max |∂|_{F,sp} (limsup ‖Dₛ‖ ^ (1 / s))`, where `‖Dₛ‖` is the
  largest norm of an entry (`TauCeti.IsDifferentialModuleMap.max_gelfandRadius_eq_max_limsup`).
  In particular the right-hand side does not depend on the basis, and when `V ≠ 0` the spectral
  norm is `max |∂|_{F,sp} (limsup ‖Dₛ‖ ^ (1 / s))`
  (`TauCeti.IsDifferentialModuleMap.gelfandRadius_eq_max_limsup`).
* In rank one, if `D e = f • e` and `‖a′‖ ≤ c * ‖a‖` with `c < ‖f‖`, then `|D|_sp = ‖f‖`
  (`TauCeti.IsDifferentialModuleMap.gelfandRadius_eq_norm_of_apply_eq_smul`).

The spectral norm and the operator norm differ: on the completion of `K(t)` for the `ρ`-Gauss
norm, `d/dt` has operator norm `ρ⁻¹` and spectral norm `p ^ (-1 / (p - 1)) * ρ⁻¹`.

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
`|∂|_{F,sp} ≤ |D|_sp`, for a nonzero differential module with an ultrametric norm. -/
theorem gelfandRadius_le_gelfandRadius [Nontrivial V] [IsUltrametricDist V]
    (hD : IsDifferentialModuleMap F D.toAddMonoidHom) {d : NormedAddGroupHom F F}
    (hd : ∀ a, d a = a′) : gelfandRadius d ≤ gelfandRadius D := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  obtain ⟨C, hC, hDC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt D hr
  have hr0 : 0 ≤ r := (gelfandRadius_nonneg D).trans hr.le
  refine gelfandRadius_le_of_bound (C := C * C) hr0 fun s ↦
    NormedAddGroupHom.opNorm_le_bound _ (by positivity) fun a ↦ ?_
  refine le_of_mul_le_mul_right ?_ hv0
  rw [← norm_smul, pow_apply_eq_iterate_deriv hd, hD.iterate_deriv_smul_eq_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun ij hij ↦ ?_
  refine (IsUltrametricDist.norm_zsmul_le _ _).trans ?_
  rw [NormedAddGroupHom.coe_toAddMonoidHom, ← pow_apply_eq_iterate, ← pow_apply_eq_iterate]
  calc ‖(D ^ ij.1) (a • (D ^ ij.2) v)‖ ≤ ‖D ^ ij.1‖ * (‖a‖ * (‖D ^ ij.2‖ * ‖v‖)) := by
        refine (NormedAddGroupHom.le_opNorm _ _).trans ?_
        rw [norm_smul]
        gcongr
        exact NormedAddGroupHom.le_opNorm _ _
    _ ≤ C * r ^ ij.1 * (‖a‖ * (C * r ^ ij.2 * ‖v‖)) := by gcongr <;> exact hDC _
    _ = C * C * r ^ s * ‖a‖ * ‖v‖ := by rw [← mem_antidiagonal.1 hij, pow_add]; ring

/-- **The spectral norm in rank one.** If `V` is a line spanned by `e` with `D e = f • e`, and the
derivation satisfies `‖a′‖ ≤ c * ‖a‖` for some `c < ‖f‖`, then `‖D v‖ = ‖f‖ * ‖v‖` for every `v`,
so the spectral norm of `D` is `‖f‖`. This is the case `P = T - f` of the Christol–Dwork theorem,
when the slope of `P` is below the derivation bound. -/
theorem gelfandRadius_eq_norm_of_apply_eq_smul [IsUltrametricDist V]
    (hD : IsDifferentialModuleMap F D.toAddMonoidHom) {e : V} (he : e ≠ 0) (h1 : finrank F V = 1)
    {f : F} (hDe : D e = f • e) {c : ℝ} (hc : ∀ a : F, ‖a′‖ ≤ c * ‖a‖) (hcf : c < ‖f‖) :
    gelfandRadius D = ‖f‖ := by
  refine NormedAddGroupHom.gelfandRadius_eq_of_forall_norm_apply_eq ⟨e, norm_ne_zero_iff.2 he⟩
    fun v ↦ ?_
  obtain ⟨a, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' e he).1 h1 v
  have hDa : D (a • e) = a′ • e + (a * f) • e := by
    rw [← NormedAddGroupHom.coe_toAddMonoidHom, hD.leibniz, NormedAddGroupHom.coe_toAddMonoidHom,
      hDe, smul_smul]
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hlt : ‖a′ • e‖ < ‖(a * f) • e‖ := by
    rw [norm_smul, norm_smul, norm_mul]
    gcongr ?_ * _
    · calc ‖a′‖ ≤ c * ‖a‖ := hc a
        _ < ‖f‖ * ‖a‖ := by gcongr
        _ = ‖a‖ * ‖f‖ := mul_comm _ _
  rw [hDa, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne, max_eq_right hlt.le,
    norm_smul, norm_smul, norm_mul]
  ring

end NormedField

section Complete

variable {F V : Type*} [NontriviallyNormedField F] [CompleteSpace F] [Differential F]
  [NormedAddCommGroup V] [NormedSpace F V]

omit [Differential F] in
/-- The coordinates of a vector in a finite basis are bounded by its norm, uniformly. -/
private theorem norm_repr_le {ι : Type*} [Fintype ι] (b : Basis ι F V) (i : ι) (v : V) :
    ‖b.repr v i‖ ≤ ‖(b.equivFunL : V →L[F] ι → F)‖ * ‖v‖ :=
  (norm_le_pi_norm (b.equivFunL v) i).trans ((b.equivFunL : V →L[F] ι → F).le_opNorm v)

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
        exact norm_repr_le b i v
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
    gelfandRadius (hD.toNormedAddGroupHom hF) = gelfandRadius (hE.toNormedAddGroupHom hF) := by
  let e' := e.toContinuousLinearEquiv
  refine le_antisymm (NormedAddGroupHom.gelfandRadius_le_of_semiconj (e := e')
      (c := ‖(e'.symm : W →L[F] V)‖) (C := ‖(e' : V →L[F] W)‖) (fun v ↦ ?_)
      (fun v ↦ (e' : V →L[F] W).le_opNorm v) fun v ↦ by simpa [e'] using he v)
    (NormedAddGroupHom.gelfandRadius_le_of_semiconj (e := e'.symm)
      (c := ‖(e' : V →L[F] W)‖) (C := ‖(e'.symm : W →L[F] V)‖) (fun w ↦ ?_)
      (fun w ↦ (e'.symm : W →L[F] V).le_opNorm w) fun w ↦ ?_)
  · simpa using (e'.symm : W →L[F] V).le_opNorm (e' v)
  · simpa using (e' : V →L[F] W).le_opNorm (e'.symm w)
  · apply e'.injective
    simp [e', he]

end Complete

section Matrix

/-! ### The spectral norm from the matrices of the iterates -/

/-- If `0 ≤ u s ≤ M * ‖aˢ‖` for every `s`, then the `s`-th roots of `u s` are bounded above, and
their `limsup` is at most the Gelfand radius of `a`. -/
private theorem limsup_rpow_inv_le_gelfandRadius {A : Type*} [SeminormedRing A] {a : A}
    {u : ℕ → ℝ} {M : ℝ} (hu0 : ∀ s, 0 ≤ u s) (hu : ∀ s, u s ≤ M * ‖a ^ s‖) :
    IsBoundedUnder (· ≤ ·) atTop (fun s : ℕ ↦ u s ^ (s : ℝ)⁻¹) ∧
      limsup (fun s : ℕ ↦ u s ^ (s : ℝ)⁻¹) atTop ≤ gelfandRadius a := by
  have hM : 0 < max M 1 := by positivity
  have hlim : Tendsto (fun s : ℕ ↦ max M 1 ^ (s : ℝ)⁻¹ * ‖a ^ s‖ ^ (s : ℝ)⁻¹) atTop
      (𝓝 (gelfandRadius a)) := by
    simpa using (((Real.continuous_const_rpow hM.ne').tendsto' 0 1 (Real.rpow_zero _)).comp
      tendsto_inv_atTop_nhds_zero_nat).mul (tendsto_gelfandRadius a)
  have hle : ∀ᶠ s : ℕ in atTop,
      u s ^ (s : ℝ)⁻¹ ≤ max M 1 ^ (s : ℝ)⁻¹ * ‖a ^ s‖ ^ (s : ℝ)⁻¹ := .of_forall fun s ↦ by
    rw [← Real.mul_rpow hM.le (norm_nonneg _)]
    gcongr
    · exact hu0 s
    · exact (hu s).trans (by gcongr; exact le_max_left _ _)
  have hbdd := hlim.isBoundedUnder_le.mono_le hle
  refine ⟨hbdd, ?_⟩
  rw [← hlim.limsup_eq]
  exact limsup_le_limsup hle (isCoboundedUnder_le_of_le atTop fun s ↦
    Real.rpow_nonneg (hu0 s) _) hlim.isBoundedUnder_le

/-- If the `limsup` of the `s`-th roots of a nonnegative sequence `u` is less than `r`, then
`u s ≤ C * r ^ s` for some `C` and all `s`. -/
private theorem exists_le_mul_pow_of_limsup_lt {u : ℕ → ℝ} {r : ℝ} (hu0 : ∀ s, 0 ≤ u s)
    (hbdd : IsBoundedUnder (· ≤ ·) atTop (fun s : ℕ ↦ u s ^ (s : ℝ)⁻¹))
    (hr : limsup (fun s : ℕ ↦ u s ^ (s : ℝ)⁻¹) atTop < r) (hr0 : 0 < r) :
    ∃ C, ∀ s, u s ≤ C * r ^ s := by
  have h : ∀ᶠ s : ℕ in atTop, u s / r ^ s ≤ 1 := by
    filter_upwards [eventually_lt_of_limsup_lt hr hbdd, eventually_ne_atTop 0] with s hs hs0
    rw [div_le_one (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_inv_le_iff_of_pos (hu0 s) hr0.le (by positivity)]
    exact hs.le
  obtain ⟨C, hC⟩ := (isBoundedUnder_of_eventually_le h).bddAbove_range
  exact ⟨C, fun s ↦ by rw [← div_le_iff₀ (by positivity)]; exact hC ⟨s, rfl⟩⟩

variable {F V ι : Type*} [NontriviallyNormedField F] [CompleteSpace F] [Differential F]
  [NormedAddCommGroup V] [NormedSpace F V] [Finite ι] (b : Basis ι F V)
  {D : NormedAddGroupHom V V}

omit [Differential F] in
/-- Every entry of the matrix of `Dˢ` in the basis `b` is bounded by a constant multiple of
`‖Dˢ‖`, uniformly in `s`. -/
private theorem iSup_norm_repr_le [Fintype ι] (s : ℕ) :
    ⨆ i, ⨆ j, ‖b.repr ((D ^ s) (b j)) i‖ ≤
      ‖(b.equivFunL : V →L[F] ι → F)‖ * (∑ j, ‖b j‖) * ‖D ^ s‖ := by
  have hB : 0 ≤ ∑ j, ‖b j‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
  refine Real.iSup_le (fun i ↦ Real.iSup_le (fun j ↦ ?_) (by positivity)) (by positivity)
  calc ‖b.repr ((D ^ s) (b j)) i‖ ≤ ‖(b.equivFunL : V →L[F] ι → F)‖ * (‖D ^ s‖ * ‖b j‖) :=
        (norm_repr_le b i _).trans (by gcongr; exact NormedAddGroupHom.le_opNorm _ _)
    _ ≤ ‖(b.equivFunL : V →L[F] ι → F)‖ * (‖D ^ s‖ * ∑ j, ‖b j‖) := by
        gcongr
        exact single_le_sum (f := fun j ↦ ‖b j‖) (fun _ _ ↦ norm_nonneg _) (mem_univ j)
    _ = _ := by ring

omit [CompleteSpace F] [Finite ι] [Differential F] in
private theorem iSup_norm_repr_nonneg (s : ℕ) : 0 ≤ ⨆ i, ⨆ j, ‖b.repr ((D ^ s) (b j)) i‖ :=
  Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _

/-- The converse estimate: if the entries of the matrices of `Dˢ` and the iterates of the
derivation are both `O(rˢ)`, then so are the operator norms of the iterates of `D`. -/
private theorem exists_norm_pow_le_mul_pow [IsUltrametricDist V]
    (hD : IsDifferentialModuleMap F D.toAddMonoidHom) {d : NormedAddGroupHom F F}
    (hd : ∀ a, d a = a′) {r C₁ C₂ : ℝ} (hr : 0 ≤ r) (hC₂ : 0 ≤ C₂)
    (h₁ : ∀ s, ⨆ i, ⨆ j, ‖b.repr ((D ^ s) (b j)) i‖ ≤ C₁ * r ^ s)
    (h₂ : ∀ s, ‖d ^ s‖ ≤ C₂ * r ^ s) :
    ∃ C, ∀ s, ‖D ^ s‖ ≤ C * r ^ s := by
  have := Fintype.ofFinite ι
  set K := ‖(b.equivFunL : V →L[F] ι → F)‖
  set B := ∑ i, ‖b i‖ with hB_def
  have hB : 0 ≤ B := sum_nonneg fun _ _ ↦ norm_nonneg _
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
  calc ∑ j, ‖(D ^ s) (b.repr v j • b j)‖ ≤ ∑ _j : ι, C₂ * K * (C₁ * B) * r ^ s * ‖v‖ := by
        refine sum_le_sum fun j _ ↦ ?_
        rw [pow_apply_eq_iterate, ← NormedAddGroupHom.coe_toAddMonoidHom,
          hD.iterate_smul_eq_sum]
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
          fun kl hkl ↦ ?_
        refine (IsUltrametricDist.norm_nsmul_le _ _).trans ?_
        rw [norm_smul, ← pow_apply_eq_iterate_deriv hd, NormedAddGroupHom.coe_toAddMonoidHom,
          ← pow_apply_eq_iterate]
        calc ‖(d ^ kl.1) (b.repr v j)‖ * ‖(D ^ kl.2) (b j)‖
            ≤ (C₂ * r ^ kl.1 * (K * ‖v‖)) * (C₁ * r ^ kl.2 * B) := by
              gcongr
              · exact (NormedAddGroupHom.le_opNorm _ _).trans
                  (by gcongr; exacts [h₂ _, norm_repr_le b j v])
              · exact hcol _ _
          _ = C₂ * K * (C₁ * B) * r ^ s * ‖v‖ := by
              rw [← mem_antidiagonal.1 hkl, pow_add]; ring
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-- **The spectral norm from the matrices of the iterates** (Christol–Dwork). Let `Dₛ` be the
matrix of `Dˢ` in a basis `b` of `V`, with entries `b.repr (Dˢ (b j)) i`, and `‖Dₛ‖` the largest
norm of an entry. Then `max |∂|_{F,sp} |D|_sp = max |∂|_{F,sp} (limsup ‖Dₛ‖ ^ (1 / s))`. In
particular the right-hand side does not depend on the basis. -/
theorem max_gelfandRadius_eq_max_limsup [IsUltrametricDist V]
    (hD : IsDifferentialModuleMap F D.toAddMonoidHom) {d : NormedAddGroupHom F F}
    (hd : ∀ a, d a = a′) :
    max (gelfandRadius d) (gelfandRadius D) = max (gelfandRadius d)
      (limsup (fun s : ℕ ↦ (⨆ i, ⨆ j, ‖b.repr ((D ^ s) (b j)) i‖) ^ (s : ℝ)⁻¹) atTop) := by
  have := Fintype.ofFinite ι
  obtain ⟨hbdd, hle⟩ := limsup_rpow_inv_le_gelfandRadius (iSup_norm_repr_nonneg b)
    (iSup_norm_repr_le b)
  refine le_antisymm (max_le (le_max_left _ _) ?_) (max_le_max le_rfl hle)
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  have hr0 : 0 < r := (gelfandRadius_nonneg d).trans_lt ((le_max_left _ _).trans_lt hr)
  obtain ⟨C₁, hC₁⟩ := exists_le_mul_pow_of_limsup_lt (iSup_norm_repr_nonneg b) hbdd
    ((le_max_right _ _).trans_lt hr) hr0
  obtain ⟨C₂, hC₂, h₂⟩ :=
    norm_pow_le_mul_pow_of_gelfandRadius_lt d ((le_max_left _ _).trans_lt hr)
  obtain ⟨C, hC⟩ := exists_norm_pow_le_mul_pow b hD hd hr0.le hC₂.le hC₁ h₂
  exact gelfandRadius_le_of_bound hr0.le hC

/-- For a nonzero differential module, the spectral norm of `D` is
`max |∂|_{F,sp} (limsup ‖Dₛ‖ ^ (1 / s))`, where `‖Dₛ‖` is the largest norm of an entry of the
matrix of `Dˢ` in any basis. -/
theorem gelfandRadius_eq_max_limsup [Nontrivial V] [IsUltrametricDist V]
    (hD : IsDifferentialModuleMap F D.toAddMonoidHom) {d : NormedAddGroupHom F F}
    (hd : ∀ a, d a = a′) :
    gelfandRadius D = max (gelfandRadius d)
      (limsup (fun s : ℕ ↦ (⨆ i, ⨆ j, ‖b.repr ((D ^ s) (b j)) i‖) ^ (s : ℝ)⁻¹) atTop) := by
  rw [← max_gelfandRadius_eq_max_limsup b hD hd,
    max_eq_right (gelfandRadius_le_gelfandRadius hD hd)]

end Matrix

end IsDifferentialModuleMap

end TauCeti
