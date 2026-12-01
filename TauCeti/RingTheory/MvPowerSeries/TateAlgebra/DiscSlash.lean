/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Sigma0.Disc
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.WeightCharacter

/-!
# Slash actions on functions analytic on residue discs

Let `O` be a commutative ring (the integers `𝒪_v` of a local field), `I` an ideal in its Jacobson
radical, and `A` a restricted automorphy factor for `Σ₀(I)` on the unit Tate algebra
`R⟨z₁, …, z_k⟩` (`TauCeti.MvPowerSeries.RestrictedAutomorphyFactor`), for instance the automorphy
factor of an analytic weight (`TauCeti.MvPowerSeries.AnalyticWeight.automorphyFactor`). Its slash
operators `f ↦ f|γ = j γ · f(w γ)` act on functions analytic on the closed unit polydisc.

Fix a regular `π ∈ O` and a centre `s(D) ∈ O` of each residue disc `D ∈ O ⧸ (π)`. A function
analytic on each disc of radius `|π|` is a family `(f_D)_D` of elements of `R⟨z⟩`, with `f_D` the
function in the coordinate `w` of the chart `z = s(D) + π w` of `D`; for `O = 𝒪_v` and `π = ϖ_vˢ`
this models the functions analytic on the union of the polydiscs of radius `|ϖ_v|ˢ` about the
points of `𝒪_v`, as a finite product of Tate algebras. In these coordinates `γ ∈ Σ₀(I)` maps the
disc `D` into the disc `γ D` by the local matrix `γ_D` (`TauCeti.Matrix.sigma0DiscMatrix`), and
the slash action is

`(f|γ)_D = f_{γ D} | γ_D`

(`TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.discSlash`). The cocycle law of the local
matrices makes it a right action of `Σ₀(I)` by continuous `R`-linear maps. An element `γ` with
unit determinant maps distinct discs to distinct discs, while one with determinant in `(π)` maps
them all into one (`TauCeti.Matrix.sigma0DiscMap_eq_of_det_mem`); then each `f_D|γ` reads the
single factor `f_{γ D}`, and the operator is not a permutation of the factors.

The slash operators of the charts `g_D = !![π, s(D); 0, 1]` restrict a function on the unit
polydisc to the discs (`TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.toDiscs`); for an analytic
weight the chart factors are one and this is the substitution `z = s(D) + π w`. Restriction is
equivariant (`TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.toDiscs_slash`). Likewise the
refinement of the discs of `π` to the discs of `π π'`
(`TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.refineDiscs`) is equivariant and compatible
with restriction: the slash actions commute with change of radius and refinement of the disc cover.

## Main definitions

* `TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.discSlash`: the right action of `Σ₀(I)` on
  the functions analytic on each residue disc of radius `|π|`.
* `TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.toDiscs`: restriction from the unit polydisc
  to the residue discs.
* `TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.refineDiscs`: restriction from the discs of
  `π` to the discs of `π π'`.

## Main results

* `TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.discSlash_apply`: `(f|γ)_D = f_{γ D} | γ_D`.
* `TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.discSlash_mul_apply`: the right action law.
* `TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.norm_discSlash_apply_le`: the bound by the
  norms of the local factors.
* `TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.toDiscs_slash`,
  `TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.refineDiscs_discSlash`,
  `TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.refineDiscs_toDiscs`: equivariance and
  compatibility of the restrictions.
* `TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.factor_sigma0DiscMatrix`: when the chart factors
  are one, the factor of `γ_D` is the factor of `γ` restricted to `D`.
* `TauCeti.MvPowerSeries.AnalyticWeight.factor_sigma0Chart`,
  `TauCeti.MvPowerSeries.AnalyticWeight.automorphyFactor_subst_sigma0Chart`: for an analytic weight
  the charts act by the substitution `zᵢ = σᵢ(x) + σᵢ(π) wᵢ` with factor one.

## References

* K. Buzzard, *Eigenvarieties*, in *L-functions and Galois representations*, LMS Lecture Note
  Ser. 320 (2007), 59–120, §10.
-/

public section

open MvPowerSeries MulOpposite TauCeti.Matrix

namespace TauCeti.MvPowerSeries

variable {O : Type*} [CommRing O] {I : Ideal O} {hI : I ≤ Ring.jacobson O}
  {R : Type*} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R] {k : ℕ}

namespace RestrictedAutomorphyFactor

variable (A : RestrictedAutomorphyFactor (sigma0Submonoid I hI) R k)

section DiscSlash

variable {π : O} (hπ : IsRegular π) (s : O ⧸ Ideal.span {π} → O)
  (hs : ∀ a, Ideal.Quotient.mk (Ideal.span {π}) (s a) = a)

/-- The **slash action on functions analytic on the residue discs** of radius `|π|`: for a family
`f = (f_D)_D` of functions on the discs `D ∈ O ⧸ (π)`, each in the coordinate of the chart
`z = s(D) + π w`, `(f|γ)_D = f_{γ D} | γ_D`, where `γ_D` is the local matrix of `γ` at `D`
(`TauCeti.Matrix.sigma0DiscMatrix`). It is a right action of `Σ₀(I)` by continuous `R`-linear
maps, written as a monoid homomorphism out of `Σ₀(I)ᵐᵒᵖ`. -/
noncomputable def discSlash :
    (sigma0Submonoid I hI)ᵐᵒᵖ →*
      ((O ⧸ Ideal.span {π} → IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) →L[R]
        (O ⧸ Ideal.span {π} → IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ))) where
  toFun γ := ContinuousLinearMap.pi fun a ↦
    (A.slash (op (sigma0DiscMatrix π s hs (unop γ) a))).comp
      (ContinuousLinearMap.proj (sigma0DiscMap _ (unop γ) a))
  map_one' := ContinuousLinearMap.ext fun f ↦ funext fun a ↦ by
    simp [sigma0DiscMatrix_one s hs hπ]
  map_mul' γ δ := ContinuousLinearMap.ext fun f ↦ funext fun a ↦ by
    simp [sigma0DiscMap_mul, sigma0DiscMatrix_mul s hs hπ]

/-- **The slash formula on residue discs** `(f|γ)_D = f_{γ D} | γ_D`. -/
@[simp]
theorem discSlash_apply (γ : sigma0Submonoid I hI)
    (f : O ⧸ Ideal.span {π} → IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ))
    (a : O ⧸ Ideal.span {π}) :
    A.discSlash hπ s hs (op γ) f a =
      A.slash (op (sigma0DiscMatrix π s hs γ a)) (f (sigma0DiscMap _ γ a)) :=
  (rfl)

/-- **The right action law** `(f|γ)|δ = f|(γ δ)` on residue discs. -/
theorem discSlash_mul_apply (γ δ : sigma0Submonoid I hI)
    (f : O ⧸ Ideal.span {π} → IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :
    A.discSlash hπ s hs (op (γ * δ)) f =
      A.discSlash hπ s hs (op δ) (A.discSlash hπ s hs (op γ) f) := by
  rw [op_mul, MonoidHom.map_mul, mul_apply_eq_comp]

/-- The slash operators on finitely many residue discs are bounded by the norms of the local
factors: if every `‖j(γ_D)‖ ≤ C`, then `‖f|γ‖ ≤ C ‖f‖`. -/
theorem norm_discSlash_apply_le [Fintype (O ⧸ Ideal.span {π})] (γ : sigma0Submonoid I hI)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ a, ‖A.factor (sigma0DiscMatrix π s hs γ a)‖ ≤ C)
    (f : O ⧸ Ideal.span {π} → IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :
    ‖A.discSlash hπ s hs (op γ) f‖ ≤ C * ‖f‖ :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg f))).2 fun a ↦ by
    rw [discSlash_apply]
    exact (A.norm_slash_apply_le _ _).trans
      (mul_le_mul (h a) (norm_le_pi_norm f _) (norm_nonneg _) hC)

end DiscSlash

section ToDiscs

variable {π : O} (s : O ⧸ Ideal.span {π} → O)

/-- **Restriction to the residue discs** of radius `|π|`: a function `f` on the closed unit polydisc
is sent to the family `(f|g_D)_D` of its slashes by the charts `g_D = !![π, s(D); 0, 1]`. When the
chart factors are one, as for an analytic weight, `f|g_D` is the substitution `z = s(D) + π w`
(`TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.toDiscs_apply_of_factor_sigma0Chart`). -/
noncomputable def toDiscs :
    (IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) →L[R]
      (O ⧸ Ideal.span {π} → IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :=
  ContinuousLinearMap.pi fun a ↦ A.slash (op (sigma0Chart π (s a)))

@[simp]
theorem toDiscs_apply (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ))
    (a : O ⧸ Ideal.span {π}) :
    A.toDiscs s f a = A.slash (op (sigma0Chart π (s a))) f :=
  (rfl)

/-- When the factor of a chart is one, restriction to its disc is the substitution by the chart. -/
theorem toDiscs_apply_of_factor_sigma0Chart {a : O ⧸ Ideal.span {π}}
    (h : A.factor (sigma0Chart π (s a)) = 1)
    (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :
    A.toDiscs s f a =
      restrictedAnalyticSubst (A.subst (sigma0Chart π (s a))) (A.norm_subst_le _) f := by
  rw [toDiscs_apply, slash_apply, h, one_mul]

/-- **Restriction to the residue discs is equivariant**: `(f|γ)|_D = (f|_{γ D})|γ_D`. -/
theorem toDiscs_slash (hπ : IsRegular π)
    (hs : ∀ a, Ideal.Quotient.mk (Ideal.span {π}) (s a) = a) (γ : sigma0Submonoid I hI)
    (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :
    A.toDiscs s (A.slash (op γ) f) = A.discSlash hπ s hs (op γ) (A.toDiscs s f) :=
  funext fun a ↦ by
    rw [discSlash_apply, toDiscs_apply, toDiscs_apply, ← slash_mul_apply, ← slash_mul_apply,
      sigma0Chart_mul_sigma0DiscMatrix]

/-- Restriction to finitely many residue discs is bounded by the norms of the chart factors. -/
theorem norm_toDiscs_apply_le [Fintype (O ⧸ Ideal.span {π})] {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a, ‖A.factor (sigma0Chart π (s a))‖ ≤ C)
    (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :
    ‖A.toDiscs s f‖ ≤ C * ‖f‖ :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg f))).2 fun a ↦ by
    rw [toDiscs_apply]
    exact (A.norm_slash_apply_le _ _).trans (mul_le_mul_of_nonneg_right (h a) (norm_nonneg f))

/-- **The factor of a local matrix** is the factor of `γ` restricted to the disc: when the chart
factors are one, `j(γ_D)(w) = j(γ)(s(D) + π w)`. -/
theorem factor_sigma0DiscMatrix (hπ : IsRegular π)
    (hs : ∀ a, Ideal.Quotient.mk (Ideal.span {π}) (s a) = a)
    (h : ∀ x, A.factor (sigma0Chart π x) = 1) (γ : sigma0Submonoid I hI)
    (a : O ⧸ Ideal.span {π}) :
    A.factor (sigma0DiscMatrix π s hs γ a) = A.toDiscs s (A.factor γ) a := by
  have key := congrFun (A.toDiscs_slash s hπ hs γ 1) a
  have hone : A.toDiscs s 1 = 1 := funext fun b ↦ by
    rw [A.toDiscs_apply_of_factor_sigma0Chart s (h _), map_one, Pi.one_apply]
  -- slashing the constant function `1` recovers the factor, on both sides of `key`
  rwa [slash_apply_one, hone, discSlash_apply, Pi.one_apply, slash_apply_one, eq_comm] at key

end ToDiscs

section Refine

variable {π : O} (π' : O) (s : O ⧸ Ideal.span {π} → O)
  (hs : ∀ a, Ideal.Quotient.mk (Ideal.span {π}) (s a) = a)
  (s' : O ⧸ Ideal.span {π * π'} → O)
  (hs' : ∀ b, Ideal.Quotient.mk (Ideal.span {π * π'}) (s' b) = b)

/-- **Refinement of the disc cover**: a family of functions on the residue discs of radius `|π|` is
restricted to the residue discs of radius `|π π'|`, the function on a disc `E` being that on the
disc `D ⊇ E` slashed by the refining chart of `E` in `D` (`TauCeti.Matrix.sigma0RefineChart`). -/
noncomputable def refineDiscs :
    (O ⧸ Ideal.span {π} → IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) →L[R]
      (O ⧸ Ideal.span {π * π'} → IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :=
  ContinuousLinearMap.pi fun b ↦
    (A.slash (op (sigma0RefineChart π π' s hs s' hs' b))).comp
      (ContinuousLinearMap.proj (Ideal.Quotient.factor
        (Ideal.span_singleton_le_span_singleton.2 (dvd_mul_right π π')) b))

@[simp]
theorem refineDiscs_apply
    (f : O ⧸ Ideal.span {π} → IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ))
    (b : O ⧸ Ideal.span {π * π'}) :
    A.refineDiscs π' s hs s' hs' f b =
      A.slash (op (sigma0RefineChart π π' s hs s' hs' b))
        (f (Ideal.Quotient.factor
          (Ideal.span_singleton_le_span_singleton.2 (dvd_mul_right π π')) b)) :=
  (rfl)

/-- Restricting to the discs of `π` and then refining is restricting to the discs of `π π'`. -/
theorem refineDiscs_toDiscs (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :
    A.refineDiscs π' s hs s' hs' (A.toDiscs s f) = A.toDiscs s' f :=
  funext fun b ↦ by
    rw [refineDiscs_apply, toDiscs_apply, toDiscs_apply, ← slash_mul_apply,
      sigma0Chart_mul_sigma0RefineChart]

/-- **Refinement of the disc cover is equivariant** for the slash actions on the discs of `π` and
of `π π'`. -/
theorem refineDiscs_discSlash (hπ : IsRegular π) (hπ' : IsRegular π')
    (γ : sigma0Submonoid I hI)
    (f : O ⧸ Ideal.span {π} → IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :
    A.refineDiscs π' s hs s' hs' (A.discSlash hπ s hs (op γ) f) =
      A.discSlash (hπ.mul hπ') s' hs' (op γ) (A.refineDiscs π' s hs s' hs' f) :=
  funext fun b ↦ by
    rw [refineDiscs_apply, discSlash_apply, discSlash_apply, refineDiscs_apply,
      ← slash_mul_apply, ← slash_mul_apply,
      sigma0DiscMatrix_mul_sigma0RefineChart π' s hs s' hs' hπ, factor_sigma0DiscMap]

end Refine

end RestrictedAutomorphyFactor

namespace AnalyticWeight

variable {σ : Fin k → O →+* R} {r : Fin k → ℝ} [∀ i, Fact (0 < r i)] (κ : AnalyticWeight R σ r)
  (hσ : ∀ i x, ‖σ i x‖ ≤ 1) (hσI : ∀ i, ∀ y ∈ I, ‖σ i y‖ ≤ r i) (hr : ∀ i, r i < 1)

omit [NormOneClass R] in
/-- The analytic factor of a chart `!![π, x; 0, 1]` is one. -/
@[simp]
theorem factor_sigma0Chart (π x : O) : κ.factor hσI (sigma0Chart (hI := hI) π x) = 1 := by
  rw [κ.factor_eq_algebraMap_of_lowerLeft_eq_zero hσI (by simp)]
  have hu : sigma0LowerRightUnit (sigma0Chart (hI := hI) π x) = 1 := Units.ext (by simp)
  rw [hu, map_one, map_one]

/-- The substitution of a chart `!![π, x; 0, 1]` is the affine map `zᵢ = σᵢ(x) + σᵢ(π) wᵢ`. -/
theorem automorphyFactor_subst_sigma0Chart (π x : O) (i : Fin k) :
    (κ.automorphyFactor (hI := hI) hσ hσI hr).subst (sigma0Chart π x) i =
      σ i π • ⟨X i, isRestricted_monomial _ (Finsupp.single i 1) 1⟩ + algebraMap R _ (σ i x) := by
  rw [automorphyFactor_subst, moebius_eq_moebiusNum_of_eq_zero_of_eq_one i (by simp) (by simp),
    moebiusNum_def]
  simp

/-- For an analytic weight, restriction to the residue discs does not increase norms. -/
theorem norm_automorphyFactor_toDiscs_apply_le {π : O} [Fintype (O ⧸ Ideal.span {π})]
    (s : O ⧸ Ideal.span {π} → O) (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :
    ‖(κ.automorphyFactor (hI := hI) hσ hσI hr).toDiscs s f‖ ≤ ‖f‖ := by
  simpa using (κ.automorphyFactor (hI := hI) hσ hσI hr).norm_toDiscs_apply_le s zero_le_one
    (fun a ↦ by simp) f

/-- For an analytic weight whose character is bounded by `C`, the slash operators on finitely many
residue discs are bounded by `C ‖N‖`, where `N` is the expansion of the weight. -/
theorem norm_automorphyFactor_discSlash_apply_le {π : O} [Fintype (O ⧸ Ideal.span {π})]
    (hπ : IsRegular π) (s : O ⧸ Ideal.span {π} → O)
    (hs : ∀ a, Ideal.Quotient.mk (Ideal.span {π}) (s a) = a) {C : ℝ} (hn : ∀ u, ‖κ.char u‖ ≤ C)
    (γ : sigma0Submonoid I hI)
    (f : O ⧸ Ideal.span {π} → IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :
    ‖(κ.automorphyFactor hσ hσI hr).discSlash hπ s hs (op γ) f‖ ≤ C * ‖κ.expansion‖ * ‖f‖ :=
  (κ.automorphyFactor hσ hσI hr).norm_discSlash_apply_le hπ s hs γ
    (mul_nonneg ((norm_nonneg _).trans (hn 1)) (norm_nonneg _))
    (fun a ↦ by
      rw [automorphyFactor_factor]
      exact (κ.norm_factor_le hσI _).trans (mul_le_mul_of_nonneg_right (hn _) (norm_nonneg _))) f

end AnalyticWeight

end TauCeti.MvPowerSeries
