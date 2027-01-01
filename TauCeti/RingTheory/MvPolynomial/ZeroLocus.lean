/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.LinearAlgebra.AffineSpace.AffineMap
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.RingTheory.MvPolynomial.Line.Restriction

/-!
# Zero loci as level sets and roots in one variable

The common zero set of a family of polynomials `p : ι → R[X_σ]` is presented as the level set
`TauCeti.affineZeroLocus p` of the evaluation map `x ↦ (pᵢ(x))ᵢ` at `0`, the form on which
implicit-function charts are built.

Let `k` be a field and `K` a field that is a `k`-algebra. The level-set zero locus in `K^σ` of a
family of polynomials over `k` is Mathlib's `MvPolynomial.zeroLocus` of the ideal the family
generates, so the two presentations of an affine algebraic set agree. The points of an ideal `I`
of `MvPolynomial σ k` over `K` are the `k`-algebra maps from the quotient by `I` to `K`.

In one variable, the points of a principal ideal `(f)` over an extension `L` are the roots of
the univariate polynomial `uniqueAlgEquiv K σ f`.

Over an infinite field `K`, the affine line through `p` in the direction `v` lies in the zero set
of a polynomial `P` exactly when the restriction `P(p + t v)` is the zero polynomial; so it lies in
the zero set of a product `P Q` exactly when it lies in the zero set of `P` or in that of `Q`.
For an extension `K` of an infinite field `k`, a line of `σ → K` spanned by a line of `σ → k` lies
in the zero set of a polynomial over `K` as soon as the polynomial vanishes at the points of the
line of `σ → k`.
Likewise a polynomial `L` of total degree one divides `P` exactly when `P` vanishes on the
hyperplane `L = 0`.

## Main definitions

* `TauCeti.affineZeroLocus`: the common zero set of a family of polynomials, as the fibre over
  `0` of its evaluation map.
* `Ideal.zeroLocusEquivAlgHom`: the points of an ideal `I` over `K` are the `k`-algebra
  maps `MvPolynomial σ k ⧸ I →ₐ[k] K`.

## Main results

* `TauCeti.affineZeroLocus_def`, `TauCeti.mem_affineZeroLocus`: the fibre and pointwise
  descriptions of the level-set zero locus.
* `TauCeti.affineZeroLocus_map_eq_zeroLocus`: the level-set zero locus in `K^σ` of a family of
  polynomials over `k` is the zero locus of the ideal it generates.
* `TauCeti.zeroLocus_subset_singleton_zero_of_pow_idealOfVars_le`: if an ideal contains a power
  of the ideal of the variables, every common zero over any field extension is zero.
* `Ideal.card_algHom_quotient_eq_ncard_zeroLocus`: the algebra maps from the quotient by `I` with a
  property of their values are counted by the points of `I` whose evaluation has it.
* `Ideal.finite_zeroLocus`: an ideal with finite-dimensional quotient has finitely many points.
* `Ideal.finite_zeroLocus_of_algHom`: if there are finitely many points over `K`, there are
  finitely many over any field admitting a `k`-algebra embedding into `K`.
* `MvPolynomial.zeroLocus_span_singleton`: in one variable, the points of `(f)` over an
  extension `L` are the roots of `uniqueAlgEquiv K σ f`.
* `Ideal.zeroLocus_comap_linearSubst`, `Ideal.card_zeroLocus_comap_linearSubst`: after an
  invertible linear change of variables `M`, the points of the pulled-back ideal are the images
  under `M` of the points of the original ideal, and there are as many of them.
* `MvPolynomial.line_subset_zeroLocus_iff`, `MvPolynomial.line_subset_zeroLocus_mul_iff`: an
  affine line lies in a zero set exactly when the restriction to it vanishes, and it lies in the
  zero set of a product exactly when it lies in the zero set of a factor.
* `MvPolynomial.mk'_algebraMap_comp_subset_zeroLocus_iff`: over an extension of an infinite field
  `k`, a line spanned by a line of `σ → k` lies in a zero set exactly when its points with
  coordinates in `k` do.
* `MvPolynomial.zeroLocus_span_singleton_subset_iff_dvd`: over an infinite field, a polynomial of
  total degree at most one divides `P` exactly when its zero set lies in that of `P`.
-/

public section

open MvPolynomial Set

namespace MvPolynomial

variable {σ K L : Type*} [Unique σ] [Field K] [Field L] [Algebra K L]

/-- Evaluation at a point kills the whole principal ideal exactly when its coordinate is a root
of the corresponding univariate polynomial. -/
@[simp]
theorem forall_mem_span_singleton_aeval_eq_zero (f : MvPolynomial σ K) (a : σ → L) :
    (∀ p ∈ Ideal.span {f}, aeval a p = 0) ↔
      Polynomial.aeval (a default) (uniqueAlgEquiv K σ f) = 0 := by
  rw [← mem_zeroLocus_iff, zeroLocus_span, Polynomial.aeval_def, eval₂_uniqueAlgEquiv]
  simp [aeval_def]

/-- In one variable, a point belongs to the zero locus of `(f)` exactly when its coordinate
is a root of the corresponding univariate polynomial. -/
theorem mem_zeroLocus_span_singleton (f : MvPolynomial σ K) (a : σ → L) :
    a ∈ zeroLocus L (Ideal.span {f}) ↔
      Polynomial.aeval (a default) (uniqueAlgEquiv K σ f) = 0 :=
  mem_zeroLocus_iff.trans (forall_mem_span_singleton_aeval_eq_zero f a)

/-- In one variable, the points of `(f)` over an extension `L` are the roots of the
corresponding univariate polynomial. -/
theorem zeroLocus_span_singleton (f : MvPolynomial σ K) (L : Type*) [Field L] [Algebra K L] :
    zeroLocus L (Ideal.span {f}) =
      {a | Polynomial.aeval (a default) (uniqueAlgEquiv K σ f) = 0} :=
  Set.ext (mem_zeroLocus_span_singleton f)

end MvPolynomial

namespace TauCeti

section CommSemiring

variable {R σ ι : Type*} [CommSemiring R]

/-- The common zero set in `R^σ` of a family of polynomials, presented as the level set of
their evaluation map `x ↦ (pᵢ(x))ᵢ` at `0`. Over a field it agrees with `MvPolynomial.zeroLocus`
of the ideal generated by the family (`TauCeti.affineZeroLocus_map_eq_zeroLocus`); the level-set
presentation is the one on which implicit-function charts are built. -/
@[expose] def affineZeroLocus (p : ι → MvPolynomial σ R) : Set (σ → R) :=
  (fun x i ↦ eval x (p i)) ⁻¹' {0}

variable {p : ι → MvPolynomial σ R}

/-- The level-set zero locus is the fibre over `0` of the evaluation map `x ↦ (pᵢ(x))ᵢ`. -/
theorem affineZeroLocus_def : affineZeroLocus p = (fun x i ↦ eval x (p i)) ⁻¹' {0} :=
  rfl

/-- A point lies in the level-set zero locus of a family of polynomials exactly when every
polynomial of the family vanishes at it. -/
@[simp]
theorem mem_affineZeroLocus {x : σ → R} : x ∈ affineZeroLocus p ↔ ∀ i, eval x (p i) = 0 := by
  simp only [affineZeroLocus_def, mem_preimage, mem_singleton_iff, funext_iff, Pi.zero_apply]

end CommSemiring

/-- The level-set zero locus in `K^σ` of a family of polynomials over a subfield `k`, mapped to
`K`, is Mathlib's zero locus of the ideal the family generates. -/
theorem affineZeroLocus_map_eq_zeroLocus {k K σ ι : Type*} [Field k] [Field K] [Algebra k K]
    {p : ι → MvPolynomial σ k} :
    affineZeroLocus (fun i ↦ map (algebraMap k K) (p i)) =
      zeroLocus K (Ideal.span (range p)) := by
  rw [zeroLocus_span]
  ext x
  simp [aeval_def, eval_map]

/-- If an ideal contains a power of the ideal of the variables, every common zero over
any field extension is zero. -/
theorem zeroLocus_subset_singleton_zero_of_pow_idealOfVars_le
    {k σ K : Type*} [Field k] [Field K] [Algebra k K]
    {I : Ideal (MvPolynomial σ k)} {r : ℕ} (hr : idealOfVars σ k ^ r ≤ I) :
    zeroLocus K I ⊆ {0} := by
  intro v hv
  refine Set.mem_singleton_iff.mpr (funext fun i ↦ ?_)
  have hX : (X i : MvPolynomial σ k) ^ r ∈ I :=
    hr (X_pow_mem_pow_idealOfVars_iff.mpr le_rfl)
  have hrad : X i ∈ I.radical := ⟨r, hX⟩
  simpa only [Pi.zero_apply, aeval_X] using
    radical_le_vanishingIdeal_zeroLocus (K := K) I hrad v hv

end TauCeti

namespace Ideal

variable {σ k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The points of an ideal `I` of `MvPolynomial σ k` over a field `K` are the `k`-algebra maps
from the quotient by `I` to `K`: a point `a` corresponds to evaluation at `a`, and a map `φ` to
the point whose coordinates are the images `φ xᵢ` of the classes of the variables. -/
noncomputable def zeroLocusEquivAlgHom (I : Ideal (MvPolynomial σ k)) :
    zeroLocus K I ≃ (MvPolynomial σ k ⧸ I →ₐ[k] K) where
  toFun a := Ideal.Quotient.liftₐ I (aeval a.val) a.property
  invFun φ := ⟨fun i ↦ φ (Ideal.Quotient.mk I (X i)), fun p hp ↦ by
    have : aeval (fun i ↦ φ (Ideal.Quotient.mk I (X i))) = φ.comp (Ideal.Quotient.mkₐ k I) := by
      ext; simp
    rw [this, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hp,
      map_zero]⟩
  left_inv a := by
    ext i
    exact congr($(Ideal.Quotient.liftₐ_comp I (aeval a.val) a.property) (X i)).trans (aeval_X _ _)
  right_inv φ := by
    refine Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun i ↦ ?_)
    exact congr($(Ideal.Quotient.liftₐ_comp I _ _) (X i)).trans (by simp)

/-- The algebra map of a point `a` sends the class of `p` to the value of `p` at `a`. -/
@[simp]
theorem zeroLocusEquivAlgHom_apply_mk (I : Ideal (MvPolynomial σ k)) (a : zeroLocus K I)
    (p : MvPolynomial σ k) : zeroLocusEquivAlgHom I a (Ideal.Quotient.mk I p) = aeval a.val p :=
  congr($(Ideal.Quotient.liftₐ_comp I (aeval a.val) a.property) p)

/-- The coordinates of the point of an algebra map `φ` are the images under `φ` of the classes of
the variables. -/
@[simp]
theorem coe_zeroLocusEquivAlgHom_symm_apply (I : Ideal (MvPolynomial σ k))
    (φ : MvPolynomial σ k ⧸ I →ₐ[k] K) (i : σ) :
    ((zeroLocusEquivAlgHom I).symm φ : σ → K) i = φ (Ideal.Quotient.mk I (X i)) :=
  (rfl)

/-- The `k`-algebra maps `φ` from the quotient by `I` to `K` with a property of the values
`p ↦ φ (mk p)` are as many as the points `a` of `I` over `K` whose evaluation `p ↦ aeval a p` has
this property. -/
theorem card_algHom_quotient_eq_ncard_zeroLocus (I : Ideal (MvPolynomial σ k))
    (P : (MvPolynomial σ k → K) → Prop) :
    Nat.card {φ : MvPolynomial σ k ⧸ I →ₐ[k] K // P fun p ↦ φ (Ideal.Quotient.mk I p)} =
      {a ∈ zeroLocus K I | P fun p ↦ aeval a p}.ncard := by
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_congr ((Equiv.Set.sep _ _).trans ?_).symm
  refine (zeroLocusEquivAlgHom I).subtypeEquiv fun a ↦ ?_
  simp only [Set.mem_ofPred_eq, zeroLocusEquivAlgHom_apply_mk]

variable (K) in
/-- An ideal of `MvPolynomial σ k` with finite-dimensional quotient has finitely many points over
`K`, since its points are the `k`-algebra maps from the quotient to `K`, of which there are
finitely many (`Finite.algHom`). -/
theorem finite_zeroLocus (I : Ideal (MvPolynomial σ k))
    [Module.Finite k (MvPolynomial σ k ⧸ I)] : (zeroLocus K I).Finite :=
  Set.finite_coe_iff.mp (Finite.of_equiv _ (zeroLocusEquivAlgHom I).symm)

/-- If `L` embeds into `K` over `k` and `I` has finitely many points over `K`, then it has
finitely many points over `L`. -/
theorem finite_zeroLocus_of_algHom (I : Ideal (MvPolynomial σ k)) {L : Type*} [Field L]
    [Algebra k L] (φ : L →ₐ[k] K) (h : (zeroLocus K I).Finite) : (zeroLocus L I).Finite := by
  have := (I.zeroLocusEquivAlgHom (K := K)).finite_iff.mp h.to_subtype
  apply Set.finite_coe_iff.mp
  apply I.zeroLocusEquivAlgHom.finite_iff.mpr
  exact Finite.of_injective (fun ψ ↦ φ.comp ψ) fun _ _ ↦ (AlgHom.cancel_left φ.injective).mp

section LinearSubst

variable [Fintype σ] [DecidableEq σ]

open Matrix

/-- The points over `K` of the pullback of an ideal `I` along the linear change of variables by
an invertible matrix `M` are the images under `M` of the points of `I`. -/
theorem zeroLocus_comap_linearSubst (I : Ideal (MvPolynomial σ k)) (M : GL σ k) :
    zeroLocus K (I.comap (linearSubst M.val : MvPolynomial σ k →+* MvPolynomial σ k)) =
      (M.val.map (algebraMap k K)).mulVec '' zeroLocus K I := by
  have hinv : M.val.map (algebraMap k K) * M⁻¹.val.map (algebraMap k K) = 1 := by
    rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  ext y
  constructor
  · intro hy
    refine ⟨M⁻¹.val.map (algebraMap k K) *ᵥ y, mem_zeroLocus_iff.mpr fun p hp ↦ ?_, ?_⟩
    · obtain ⟨q, rfl⟩ := linearSubst_surjective M p
      rw [aeval_linearSubst, mulVec_mulVec, hinv, one_mulVec]
      exact mem_zeroLocus_iff.mp hy q (Ideal.mem_comap.mpr hp)
    · rw [mulVec_mulVec, hinv, one_mulVec]
  · rintro ⟨z, hz, rfl⟩
    exact mem_zeroLocus_iff.mpr fun p hp ↦
      (aeval_linearSubst M.val z p).symm.trans (mem_zeroLocus_iff.mp hz _ (Ideal.mem_comap.mp hp))

/-- An invertible linear change of variables preserves the number of points of an ideal. -/
theorem card_zeroLocus_comap_linearSubst (I : Ideal (MvPolynomial σ k)) (M : GL σ k) :
    Nat.card (zeroLocus K (I.comap (linearSubst M.val : MvPolynomial σ k →+* MvPolynomial σ k))) =
      Nat.card (zeroLocus K I) := by
  rw [zeroLocus_comap_linearSubst]
  exact Nat.card_image_of_injective
    (mulVec_injective_iff_isUnit.mpr (M.isUnit.map (RingHom.mapMatrix (algebraMap k K)))) _

end LinearSubst

end Ideal

namespace MvPolynomial

variable {σ K : Type*} [Field K] [Infinite K]

/-- Over an infinite field, the affine line through `p` in the direction `v` lies in the zero set
of `P` exactly when the restriction `P(p + t v)` of `P` to it is the zero polynomial. For `v = 0`
the line degenerates to the point `p`. -/
theorem line_subset_zeroLocus_iff (P : MvPolynomial σ K) (p v : σ → K) :
    (AffineSubspace.mk' p (K ∙ v) : Set (σ → K)) ⊆ zeroLocus K (Ideal.span {P}) ↔
      aeval (fun i ↦ Polynomial.C (p i) + Polynomial.C (v i) * Polynomial.X) P = 0 := by
  rw [aeval_C_add_C_mul_X_eq_zero_iff, zeroLocus_span]
  simp only [Set.subset_def, SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_span_singleton,
    Set.mem_singleton_iff, forall_eq, Set.mem_ofPred_eq, vsub_eq_sub, aeval_eq_eval]
  refine ⟨fun h t ↦ h _ ⟨t, by abel⟩, ?_⟩
  rintro h x ⟨t, ht⟩
  obtain rfl : x = p + t • v := by
    rw [ht]
    abel
  exact h t

/-- Over an infinite field, an affine line lies in the zero set of a product `P Q` exactly when it
lies in the zero set of `P` or in that of `Q`. -/
theorem line_subset_zeroLocus_mul_iff (P Q : MvPolynomial σ K) (p v : σ → K) :
    (AffineSubspace.mk' p (K ∙ v) : Set (σ → K)) ⊆ zeroLocus K (Ideal.span {P * Q}) ↔
      (AffineSubspace.mk' p (K ∙ v) : Set (σ → K)) ⊆ zeroLocus K (Ideal.span {P}) ∨
        (AffineSubspace.mk' p (K ∙ v) : Set (σ → K)) ⊆ zeroLocus K (Ideal.span {Q}) := by
  simp only [line_subset_zeroLocus_iff, map_mul, mul_eq_zero]

/-- The case of finitely many variables of the forward direction of
`MvPolynomial.zeroLocus_span_singleton_subset_iff_dvd`, for `L` written as an affine functional. -/
private theorem toMvPolynomial_dvd_of_forall_eval_eq_zero [Fintype σ] [DecidableEq σ]
    (ℓ : (σ → K) →ᵃ[K] K) {P : MvPolynomial σ K} (h : ∀ x, ℓ x = 0 → eval x P = 0) :
    ℓ.toMvPolynomial ∣ P := by
  by_cases hlin : ℓ.linear = 0
  · -- If `ℓ` is constant, then its polynomial is a unit or `0`.
    obtain ⟨c, rfl⟩ := ℓ.linear_eq_zero_iff_exists_const.1 hlin
    rw [AffineMap.toMvPolynomial_const]
    rcases eq_or_ne c 0 with rfl | hc
    · rw [C_0, zero_dvd_iff]
      exact MvPolynomial.funext fun x ↦ by simpa using h x rfl
    · exact (hc.isUnit.map C).dvd
  · obtain ⟨v, hv⟩ := LinearMap.surjective hlin 1
    -- The projection `g x = x - ℓ x • v` onto the hyperplane `ℓ = 0` along `v` kills `P`.
    let g : (σ → K) →ᵃ[K] (σ → K) :=
      AffineMap.id K (σ → K) - (LinearMap.toSpanSingleton K (σ → K) v).toAffineMap.comp ℓ
    have hg (x : σ → K) : g x = x - ℓ x • v := by simp [g]
    have hP : g.compMvPolynomial P = 0 := MvPolynomial.funext fun x ↦ by
      have hgx : ℓ (g x) = 0 := by
        rw [hg, sub_eq_add_neg, ← neg_smul, ℓ.map_add_smul, hv, smul_eq_mul, mul_one,
          add_neg_cancel]
      simpa using h (g x) hgx
    simpa [hP] using AffineMap.toMvPolynomial_dvd_sub_compMvPolynomial ℓ v hg P

/-- Over an infinite field, a polynomial `L` of total degree at most one divides `P` exactly when
`P` vanishes on the zero set of `L`. For `L` of total degree one this zero set is a hyperplane. -/
theorem zeroLocus_span_singleton_subset_iff_dvd {L : MvPolynomial σ K}
    (hL : L.totalDegree ≤ 1) (P : MvPolynomial σ K) :
    zeroLocus K (Ideal.span {L}) ⊆ zeroLocus K (Ideal.span {P}) ↔ L ∣ P := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ zeroLocus_anti_mono (Ideal.span_singleton_le_span_singleton.2 h)⟩
  -- Only finitely many variables occur in `L` and `P`; extend points by `0` in the others.
  obtain ⟨s, L, P, rfl, rfl⟩ := exists_finset_rename₂ L P
  rw [totalDegree_rename_of_injective Subtype.val_injective] at hL
  obtain ⟨ℓ, rfl⟩ := AffineMap.exists_toMvPolynomial_eq_of_totalDegree_le_one hL
  have key : ℓ.toMvPolynomial ∣ P := toMvPolynomial_dvd_of_forall_eval_eq_zero ℓ fun x hx ↦ by
    simpa [zeroLocus_span, eval_rename, Subtype.val_injective.extend_comp, hx] using
      @h (Function.extend (↑) x 0)
  exact map_dvd (rename (R := K) ((↑) : s → σ)) key

end MvPolynomial

namespace MvPolynomial

variable {σ k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Let `K` be an extension of an infinite field `k`. The line of `σ → K` through the image of a
point `p` of `σ → k`, in the direction of the image of `v`, lies in the zero set of a polynomial
`P` over `K` exactly when `P` vanishes at the images of the points of the line of `σ → k` through
`p` in the direction `v`. -/
theorem mk'_algebraMap_comp_subset_zeroLocus_iff [Infinite k]
    (P : MvPolynomial σ K) (p v : σ → k) :
    (AffineSubspace.mk' (algebraMap k K ∘ p) (K ∙ (algebraMap k K ∘ v)) : Set (σ → K)) ⊆
        zeroLocus K (Ideal.span {P}) ↔
      ∀ x ∈ AffineSubspace.mk' p (k ∙ v), eval (algebraMap k K ∘ x) P = 0 := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ?_⟩
  · have := h (AffineSubspace.algebraMap_comp_mem_mk'_span_singleton_iff.mpr hx)
    simpa [zeroLocus_span] using this
  -- The restriction of `P` to the line over `K` vanishes at the infinitely many points of `k`.
  have : Infinite K := .of_injective _ (algebraMap k K).injective
  rw [line_subset_zeroLocus_iff]
  refine Polynomial.eq_zero_of_infinite_isRoot _
    (Set.infinite_of_injective_forall_mem (algebraMap k K).injective fun s ↦ ?_)
  have hs := h (s • v + p) (AffineSubspace.mem_mk'_span_singleton_iff.mpr ⟨s, rfl⟩)
  rw [Set.mem_ofPred_eq, Polynomial.IsRoot, eval_aeval_C_add_C_mul_X, ← hs]
  congr 2
  funext i
  simp [Algebra.smul_def, add_comm]

end MvPolynomial
