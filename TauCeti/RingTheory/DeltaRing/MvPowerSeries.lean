/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.MvPowerSeries.Expand
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import TauCeti.RingTheory.DeltaRing.Distinguished
import TauCeti.RingTheory.DeltaRing.Quotient
import TauCeti.RingTheory.MvPowerSeries.Adic.Complete
import TauCeti.RingTheory.MvPowerSeries.Dvd
import TauCeti.RingTheory.MvPowerSeries.Expand
import TauCeti.RingTheory.MvPowerSeries.Ideal.Basic
import TauCeti.RingTheory.MvPowerSeries.Units

/-!
# The `δ`-structure on power series in several variables

Let `A` be a `δ`-ring on which `p` is a nonzerodivisor, with Frobenius `φ`. The power series ring
`A⟦X_σ⟧` in a family of variables carries the `δ`-structure `TauCeti.DeltaRing.mvPowerSeries` whose
Frobenius applies `φ` to the coefficients and sends each variable `X i` to `X i ^ p`. It extends the
`δ`-structure of `A`, and `δ (X i) = 0`. In finitely many variables these two properties determine
it (`TauCeti.DeltaRing.ext_mvPowerSeries`), without any assumption of continuity.

The constants `A → A⟦X_σ⟧`, the constant coefficient `A⟦X_σ⟧ → A`, the renaming of variables along a
map `σ → τ` with finite fibres and the coefficientwise application of a `δ`-map `A → B` are
`δ`-maps. In finitely many variables, a ring map from `A⟦X_σ⟧` to a `δ`-ring `B` which sends the
variables into an ideal for which `B` is Hausdorff is a `δ`-map exactly when it is one on constants
and commutes with `δ` on the variables (`TauCeti.DeltaRing.isDeltaMap_mvPowerSeries_iff`).

The case of one variable is `TauCeti.DeltaRing.powerSeries`. For `A = W(k)` with `k` perfect, the
rings `W(k)⟦z₀, …, zₙ⟧` with `δ(zᵢ) = 0` are the terms of the completed Amitsur complex of
`W(k) → W(k)[z]`, along which the prismatic cohomology of a quotient of the ring of integers of a
`p`-adic field descends from the Breuil–Kisin prism.

## Main definitions

* `TauCeti.DeltaRing.mvPowerSeries`: the `δ`-structure on `A⟦X_σ⟧` with `δ (X i) = 0`.

## Main results

* `TauCeti.DeltaRing.IsFrobeniusLift.mvPowerSeries`: applying a Frobenius lift to the coefficients
  and sending `X i` to `X i ^ p` is a Frobenius lift.
* `TauCeti.DeltaRing.isDeltaMap_rename_mvPowerSeries`,
  `TauCeti.DeltaRing.isDeltaMap_map_mvPowerSeries`: functoriality in the variables and in the
  coefficients.
* `TauCeti.DeltaRing.isDeltaMap_mvPowerSeries_iff`: the `δ`-maps out of `A⟦X_σ⟧`.
* `TauCeti.DeltaRing.ext_mvPowerSeries`, `TauCeti.DeltaRing.eq_mvPowerSeries`: uniqueness of the
  `δ`-structure.
* `TauCeti.DeltaRing.isDistinguished_mvPowerSeries_iff`: a power series is distinguished exactly
  when its constant coefficient is.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022), §2.
* B. Antieau, A. Krause, T. Nikolaus, *On the K-theory of `ℤ/pⁿ`*,
  [arXiv:2405.04329](https://arxiv.org/abs/2405.04329), §2.3.
-/

public section

open Filter (TendstoCofinite)

namespace TauCeti.DeltaRing

variable {p : ℕ} [hp : Fact p.Prime] {σ τ A B : Type*} [CommRing A] [CommRing B]

/-- If `φ` is a Frobenius lift on `A`, then applying `φ` to the coefficients and sending each
variable `X i` to `X i ^ p` is a Frobenius lift on `A⟦X_σ⟧`. -/
theorem IsFrobeniusLift.mvPowerSeries {φ : A →+* A} (hφ : IsFrobeniusLift p φ) :
    IsFrobeniusLift p ((MvPowerSeries.map φ).comp
      (MvPowerSeries.expand p hp.out.ne_zero :
        MvPowerSeries σ A →ₐ[A] MvPowerSeries σ A).toRingHom) := by
  refine (isFrobeniusLift_iff _).mpr fun f ↦ ?_
  simpa [dvd_sub_comm] using MvPowerSeries.natCast_dvd_pow_sub_expand_map 1
    (by simpa using (isFrobeniusLift_iff φ).mp hφ) f

variable [DeltaRing p A] [DeltaRing p B]

variable (p σ A) in
/-- **The `δ`-structure on power series in several variables** over a `δ`-ring `A` on which `p` is a
nonzerodivisor: its Frobenius applies the Frobenius of `A` to the coefficients and sends each
variable `X i` to `X i ^ p`. It extends the `δ`-structure of `A` by `δ (X i) = 0`. -/
@[instance_reducible]
noncomputable def mvPowerSeries (hA : IsRegular (p : A)) : DeltaRing p (MvPowerSeries σ A) :=
  ofFrobeniusLift (MvPowerSeries.isRegular_natCast_iff.mpr hA) _
    (isFrobeniusLift_frobenius p A).mvPowerSeries

variable (hA : IsRegular (p : A))

/-- The Frobenius of `TauCeti.DeltaRing.mvPowerSeries` applies the Frobenius of `A` to the
coefficients and substitutes `X i ^ p` for each variable `X i`. -/
theorem frobenius_mvPowerSeries :
    letI := mvPowerSeries p σ A hA
    frobenius p (MvPowerSeries σ A) = (MvPowerSeries.map (frobenius p A)).comp
      (MvPowerSeries.expand p hp.out.ne_zero :
        MvPowerSeries σ A →ₐ[A] MvPowerSeries σ A).toRingHom :=
  frobenius_ofFrobeniusLift _ _ _

/-- The Frobenius of `TauCeti.DeltaRing.mvPowerSeries` sends `X i` to `X i ^ p`. -/
theorem frobenius_X_mvPowerSeries (i : σ) :
    letI := mvPowerSeries p σ A hA
    frobenius p (MvPowerSeries σ A) (MvPowerSeries.X i) = MvPowerSeries.X i ^ p := by
  rw [frobenius_mvPowerSeries hA]
  simp

/-- For `TauCeti.DeltaRing.mvPowerSeries`, `δ (X i) = 0`. -/
theorem delta_X_mvPowerSeries (i : σ) :
    letI := mvPowerSeries p σ A hA
    delta p (MvPowerSeries.X i : MvPowerSeries σ A) = 0 := by
  let := mvPowerSeries p σ A hA
  rw [← (MvPowerSeries.isRegular_natCast_iff.mpr hA).left.mul_left_eq_zero_iff, ← frobenius_sub_pow,
    frobenius_X_mvPowerSeries, sub_self]

/-- The constants `A → A⟦X_σ⟧` form a `δ`-map for `TauCeti.DeltaRing.mvPowerSeries`. -/
theorem isDeltaMap_C_mvPowerSeries :
    letI := mvPowerSeries p σ A hA
    IsDeltaMap p (MvPowerSeries.C (σ := σ) (R := A)) := by
  let := mvPowerSeries p σ A hA
  rw [isDeltaMap_iff_comp_frobenius (MvPowerSeries.isRegular_natCast_iff.mpr hA),
    frobenius_mvPowerSeries]
  ext a : 1
  simp [MvPowerSeries.expand_C]

/-- The constant coefficient `A⟦X_σ⟧ → A` is a `δ`-map for `TauCeti.DeltaRing.mvPowerSeries`. -/
theorem isDeltaMap_constantCoeff_mvPowerSeries :
    letI := mvPowerSeries p σ A hA
    IsDeltaMap p (MvPowerSeries.constantCoeff (σ := σ) (R := A)) := by
  let := mvPowerSeries p σ A hA
  rw [isDeltaMap_iff_comp_frobenius hA, frobenius_mvPowerSeries]
  ext f : 1
  simp

/-- For `TauCeti.DeltaRing.mvPowerSeries`, the constant coefficient of `δ f` is `δ` of the constant
coefficient of `f`. -/
theorem constantCoeff_delta_mvPowerSeries (f : MvPowerSeries σ A) :
    letI := mvPowerSeries p σ A hA
    MvPowerSeries.constantCoeff (delta p f) = delta p (MvPowerSeries.constantCoeff f) := by
  let := mvPowerSeries p σ A hA
  exact (isDeltaMap_constantCoeff_mvPowerSeries hA).map_delta f

/-- **Renaming variables is a `δ`-map** `A⟦X_σ⟧ → A⟦X_τ⟧` for `TauCeti.DeltaRing.mvPowerSeries`, for
every map `σ → τ` with finite fibres. -/
theorem isDeltaMap_rename_mvPowerSeries (e : σ → τ) [TendstoCofinite e] :
    letI := mvPowerSeries p σ A hA
    letI := mvPowerSeries p τ A hA
    IsDeltaMap p
      (MvPowerSeries.rename e : MvPowerSeries σ A →ₐ[A] MvPowerSeries τ A).toRingHom := by
  let := mvPowerSeries p σ A hA
  let := mvPowerSeries p τ A hA
  rw [isDeltaMap_iff_comp_frobenius (MvPowerSeries.isRegular_natCast_iff.mpr hA),
    frobenius_mvPowerSeries, frobenius_mvPowerSeries]
  ext f : 1
  simp [MvPowerSeries.rename_map]

/-- **Coefficientwise application of a `δ`-map** `A → B` is a `δ`-map `A⟦X_σ⟧ → B⟦X_σ⟧` for
`TauCeti.DeltaRing.mvPowerSeries`. -/
theorem isDeltaMap_map_mvPowerSeries (hB : IsRegular (p : B)) {f : A →+* B} (hf : IsDeltaMap p f) :
    letI := mvPowerSeries p σ A hA
    letI := mvPowerSeries p σ B hB
    IsDeltaMap p (MvPowerSeries.map (σ := σ) f) := by
  let := mvPowerSeries p σ A hA
  let := mvPowerSeries p σ B hB
  rw [isDeltaMap_iff_comp_frobenius (MvPowerSeries.isRegular_natCast_iff.mpr hB),
    frobenius_mvPowerSeries, frobenius_mvPowerSeries]
  ext g : 1
  simp [MvPowerSeries.map_map, hf.comp_frobenius]

omit hp in
/-- **The `δ`-maps out of a power series ring.** Let `B` be a `δ`-ring which is Hausdorff for an
ideal `J`, and let `g : A⟦X_σ⟧ → B` be a ring map, in finitely many variables, with `g (X i) ∈ J`
for all `i`. For any `δ`-structure on `A⟦X_σ⟧` that extends that of `A` and for which each `δ (X i)`
lies in the ideal generated by the variables, for instance `TauCeti.DeltaRing.mvPowerSeries`, the
map `g` is a `δ`-map exactly when its restriction to the constants is one and it commutes with `δ`
on the variables. Neither ring need be `p`-torsion free. -/
theorem isDeltaMap_mvPowerSeries_iff [Finite σ] [DeltaRing p (MvPowerSeries σ A)]
    (hC : IsDeltaMap p (MvPowerSeries.C (σ := σ) (R := A)))
    (hX : ∀ i, delta p (MvPowerSeries.X i : MvPowerSeries σ A) ∈
      Ideal.span (Set.range MvPowerSeries.X))
    {J : Ideal B} [IsHausdorff J B] {g : MvPowerSeries σ A →+* B}
    (hJ : ∀ i, g (MvPowerSeries.X i) ∈ J) :
    IsDeltaMap p g ↔
      IsDeltaMap p (g.comp MvPowerSeries.C) ∧
        ∀ i, g (delta p (MvPowerSeries.X i)) = delta p (g (MvPowerSeries.X i)) := by
  refine ⟨fun hg ↦ ⟨hg.comp hC, fun i ↦ hg.map_delta _⟩, fun ⟨hgC, hgX⟩ ↦ ?_⟩
  -- `g` commutes with `δ` on polynomials, by the sum and product rules
  have hpoly (P : MvPolynomial σ A) : g (delta p (P : MvPowerSeries σ A)) = delta p (g P) := by
    induction P using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.coe_C, ← hC.map_delta]
      exact hgC.map_delta a
    | add P Q hP hQ => simp [delta_add, hP, hQ]
    | mul_X P i hP => simp [delta_mul, hP, hgX]
  -- the ideals generated by the variables and by their images are stable under `δ`
  let K : Ideal (MvPowerSeries σ A) := Ideal.span (Set.range MvPowerSeries.X)
  have hK : ∀ x ∈ K, delta p x ∈ K :=
    forall_delta_mem_span_iff.mpr (Set.forall_mem_range.mpr hX)
  have hgK : ∀ y ∈ K.map g, delta p y ∈ K.map g := by
    rw [Ideal.map_span, forall_delta_mem_span_iff]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [← hgX, ← Ideal.map_span]
    exact Ideal.mem_map_of_mem g (hX i)
  have hKJ : K.map g ≤ J := Ideal.map_le_iff_le_comap.mpr <|
    Ideal.span_le.mpr (Set.range_subset_iff.mpr hJ)
  -- so `g (δ f)` and `δ (g f)` only change modulo `J ^ n` when `f` is truncated in degree `n`
  refine ⟨fun f ↦ IsHausdorff.eq_iff_smodEq (I := J) |>.mpr fun n ↦ ?_⟩
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  have hT := MvPowerSeries.sub_truncTotal_mem_pow_span_range_X n f
  have h₁ := Ideal.mem_map_of_mem g ((delta_sub_mem_iff hT).mp (delta_mem_pow hK n _ hT))
  have h₂ := Ideal.mem_map_of_mem g hT
  rw [Ideal.map_pow, map_sub] at h₁ h₂
  have h₃ := (delta_sub_mem_iff h₂).mp (delta_mem_pow hgK n _ h₂)
  rw [hpoly] at h₁
  simpa using Ideal.pow_right_mono hKJ n (sub_mem h₁ h₃)

omit hp in
/-- **Uniqueness of the `δ`-structure on power series.** In finitely many variables, two
`δ`-structures on `A⟦X_σ⟧` that extend the one of `A` and have the same values `δ (X i)` are equal,
if these values lie in the ideal generated by the variables. No continuity is assumed, and `A` may
have `p`-torsion. -/
theorem ext_mvPowerSeries [Finite σ] {d₁ d₂ : DeltaRing p (MvPowerSeries σ A)}
    (hC₁ : letI := d₁; IsDeltaMap p (MvPowerSeries.C (σ := σ) (R := A)))
    (hX₁ : ∀ i, d₁.delta (MvPowerSeries.X i) ∈ Ideal.span (Set.range MvPowerSeries.X))
    (hC₂ : letI := d₂; IsDeltaMap p (MvPowerSeries.C (σ := σ) (R := A)))
    (hX : ∀ i, d₁.delta (MvPowerSeries.X i) = d₂.delta (MvPowerSeries.X i)) : d₁ = d₂ := by
  have := MvPowerSeries.isHausdorff_comap_constantCoeff (σ := σ) (⊥ : Ideal A)
  -- the identity is a `δ`-map from `d₁` to `d₂`
  have h := (@isDeltaMap_mvPowerSeries_iff p σ A (MvPowerSeries σ A) _ _ _ d₂ _ d₁ hC₁ hX₁
    ((⊥ : Ideal A).comap MvPowerSeries.constantCoeff) _ (RingHom.id _) fun i ↦ by simp).mpr
      ⟨hC₂, hX⟩
  exact @eq_of_isDeltaMap_of_surjective p _ _ _ _ d₁ _ Function.surjective_id d₁ d₂
    (@isDeltaMap_id p _ _ d₁) h

/-- In finitely many variables, `TauCeti.DeltaRing.mvPowerSeries` is the only `δ`-structure on
`A⟦X_σ⟧` that extends the one of `A` and satisfies `δ (X i) = 0` for all `i`. -/
theorem eq_mvPowerSeries [Finite σ] {d : DeltaRing p (MvPowerSeries σ A)}
    (hC : IsDeltaMap p (MvPowerSeries.C (σ := σ) (R := A)))
    (hX : ∀ i, delta p (MvPowerSeries.X i : MvPowerSeries σ A) = 0) :
    d = mvPowerSeries p σ A hA :=
  ext_mvPowerSeries hC (fun i ↦ by simp [hX]) (isDeltaMap_C_mvPowerSeries hA) fun i ↦
    (hX i).trans (delta_X_mvPowerSeries hA i).symm

/-- **Distinguished power series.** For `TauCeti.DeltaRing.mvPowerSeries`, a power series is
distinguished exactly when its constant coefficient is. -/
theorem isDistinguished_mvPowerSeries_iff (f : MvPowerSeries σ A) :
    letI := mvPowerSeries p σ A hA
    IsDistinguished p f ↔ IsDistinguished p (MvPowerSeries.constantCoeff f) := by
  let := mvPowerSeries p σ A hA
  exact (isDistinguished_map_iff (isDeltaMap_constantCoeff_mvPowerSeries hA)).symm

end TauCeti.DeltaRing
