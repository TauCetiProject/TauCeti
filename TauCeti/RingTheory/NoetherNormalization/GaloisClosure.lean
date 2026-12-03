/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Invariant.Defs
public import TauCeti.RingTheory.NoetherNormalization.Cone
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.RingTheory.IntegralClosure.ExtendAlgHom
import TauCeti.RingTheory.IntegralClosure.FiniteInvariantSubalgebra
import TauCeti.RingTheory.Invariant.Basic

/-!
# Galois closure of a Noether normalization of a cone

A *Galois closure* (`TauCeti.IsNoetherNormalization.GaloisClosure`) of a Noether normalization `Λ`
of `g : ι → L` (`TauCeti.IsNoetherNormalization`) consists of a finite group `G`, a finite
injective `k`-algebra `f : MvPolynomial κ k →ₐ[k] B`, and tuples `b : G → ι → B` on the cone of `g`
sent by `Λ` to `f ∘ X` and permuted up to scalar multiples by `G` on algebraically closed points.

## Main definitions
* `TauCeti.IsNoetherNormalization.GaloisClosure`: Galois closure data for a Noether normalization.

## Main results
* `TauCeti.IsNoetherNormalization.isIntegral_of_mem_range`: integrality over a map covering `Λ(v)`.
* `TauCeti.LiesOnCone.exists_shift_of_isInvariant`: scaling `f (X j)` shifts the tuples by `G`.
* `TauCeti.IsNoetherNormalization.nonempty_galoisClosure`: existence in characteristic zero.

## Provenance
Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic,
PBC), `src/Lib/Cohomology/PointClass/NoetherNormalization.lean`
(`New.Variety.CutsOutLocus.IsNoetherNormalization.GaloisClosure`, `.nonempty_galoisClosure`).
-/

public section

open MvPolynomial IsScalarTower

namespace TauCeti

/-- If `Λ` is a Noether normalization of `g`, `v` lies on the cone of `g` in a field `K`, and
every `∑ i, Λ j i • v i` lies in `φ.range`, then each `v i` is integral over `R`. -/
theorem IsNoetherNormalization.isIntegral_of_mem_range.{u} {k κ ι R : Type*} {L K : Type u}
    [CommRing k] [Fintype ι] [CommRing R] [Algebra k R] [CommRing L] [Algebra k L] [Field K]
    [Algebra k K] [Algebra R K] {Λ : κ → ι → k} {g : ι → L}
    (hΛ : IsNoetherNormalization.{u} k Λ g) {φ : R →ₐ[k] K} (hφ : φ.toRingHom = algebraMap R K)
    {v : ι → K} (hv : LiesOnCone k g v) (hmem : ∀ j, ∑ i, Λ j i • v i ∈ φ.range) (i : ι) :
    IsIntegral R (v i) := by
  let : Algebra R φ.range := φ.rangeRestrict.toAlgebra
  have : IsScalarTower R φ.range K := IsScalarTower.of_algebraMap_eq' hφ.symm
  have : Algebra.IsIntegral R φ.range := ⟨fun x ↦ x.property.elim fun r hr ↦
    (Subtype.ext hr.symm : x = algebraMap R φ.range r) ▸ isIntegral_algebraMap⟩
  exact isIntegral_trans _ ((isNoetherNormalization_iff.mp hΛ).right K v hv φ.range hmem i)

/-- Over an invariant finite `MvPolynomial κ k`-algebra `B` with a `G`-equivariant family `b`
embedded by `j : B →ₐ[k] Ω` with `t⁻¹ * j (b σ i)` integral over `L` for transcendental `t : Ω`,
two maps `φ ψ : B →ₐ[k] K` differing by `u` on `X l` differ on `b` by `u` and a shift in `G`. -/
theorem LiesOnCone.exists_shift_of_isInvariant {k κ ι G B K L Ω : Type*} [CommRing k] [Fintype ι]
    [Group G] [Finite G] [CommRing B] [Algebra k B] [Algebra (MvPolynomial κ k) B]
    [IsScalarTower k (MvPolynomial κ k) B] [MulSemiringAction G B]
    [Algebra.IsInvariant (MvPolynomial κ k) B G] [Field K] [IsAlgClosed K] [Algebra k K] [Field L]
    [Algebra k L] [Field Ω] [Algebra k Ω] [Algebra L Ω] [IsScalarTower k L Ω] {Λ : κ → ι → k}
    {t : Ω} (ht : Transcendental L t) (ht_ne : t ≠ 0) (j : B →ₐ[k] Ω) (hj : Function.Injective j)
    (b : G → ι → B) (hb_smul : ∀ (τ σ : G) (i : ι), τ • b σ i = b (τ * σ) i)
    (hw_int : ∀ (σ : G) (i : ι), IsIntegral L (t⁻¹ * j (b σ i)))
    (hfin : (IsScalarTower.toAlgHom k (MvPolynomial κ k) B).toRingHom.Finite)
    (hΛb : ∀ l, ∑ i, Λ l i • b 1 i = algebraMap (MvPolynomial κ k) B (X l))
    (φ ψ : B →ₐ[k] K) (u : K) (hu : ∀ l, u * φ (algebraMap (MvPolynomial κ k) B (X l)) =
      ψ (algebraMap (MvPolynomial κ k) B (X l))) :
    ∃ τ : G, ∀ (σ : G) (i : ι), ψ (b σ i) = u * φ (b (τ * σ) i) := by
  let w : G × ι → integralClosure L Ω := fun p ↦ ⟨t⁻¹ * j (b p.fst p.snd), hw_int p.fst p.snd⟩
  have h_eq : t • algebraMap (integralClosure L Ω) Ω ∘ w = j ∘ Function.uncurry b :=
    funext fun p ↦ mul_inv_cancel_left₀ ht_ne _
  have hwb : LiesOnCone k w (Function.uncurry b) := (h_eq ▸ ((liesOnCone_refl w).map
    (IsScalarTower.toAlgHom k _ Ω)).smul_right t).of_ker (AlgHom.id k B) fun _ h ↦ hj (by simpa)
  have hker : RingHom.ker (aeval (R := k) (Function.uncurry b)) ≤
      RingHom.ker (aeval (R := k) (u • φ ∘ Function.uncurry b)) := fun F hF ↦
    ((hwb.map φ).smul_right u).aeval_eq_zero_of_transcendental ht.integralClosure <| by
      rw [h_eq, Function.comp_def, ← comp_aeval_apply, RingHom.mem_ker.mp hF, map_zero]
  have hint_b : (aeval (R := k) (Function.uncurry b)).toRingHom.IsIntegral := by
    let θ : MvPolynomial κ k →ₐ[k] MvPolynomial (G × ι) k := aeval fun l ↦ ∑ i, C (Λ l i) * X (1, i)
    have hfac : (aeval (R := k) (Function.uncurry b)).comp θ = IsScalarTower.toAlgHom k _ B :=
      algHom_ext fun l ↦ by simpa [θ, Algebra.smul_def] using hΛb l
    exact RingHom.IsIntegral.tower_top θ.toRingHom _
      (by simpa [← AlgHom.comp_toRingHom, hfac] using hfin.to_isIntegral)
  obtain ⟨χ, hχ⟩ := (aeval (R := k) (Function.uncurry b)).exists_algHom_comp_eq_of_isIntegral
    (aeval (u • φ ∘ Function.uncurry b)) hint_b hker
  have hχb (σ : G) (i : ι) : χ (b σ i) = u * φ (b σ i) := by
    simpa [Function.uncurry] using DFunLike.congr_fun hχ (X (σ, i))
  have h_alg : χ.comp (IsScalarTower.toAlgHom k (MvPolynomial κ k) B) =
      ψ.comp (IsScalarTower.toAlgHom k (MvPolynomial κ k) B) := algHom_ext fun l ↦ by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', ← hu l, ← hΛb l,
      map_sum, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [hχb 1 i, Algebra.smul_def, mul_left_comm]
  obtain ⟨τ, hτ⟩ := TauCeti.Algebra.IsInvariant.exists_comp_eq_of_comp_algebraMap_eq
    (MvPolynomial κ k) G χ.toRingHom ψ.toRingHom (congrArg AlgHom.toRingHom h_alg)
  exact ⟨τ, fun σ i ↦ (RingHom.congr_fun hτ (b σ i)).symm.trans
    (by simpa [hb_smul] using hχb (τ * σ) i)⟩

/-- A Galois closure of a Noether normalization `Λ` of a finite tuple `g` over `k`. -/
structure IsNoetherNormalization.GaloisClosure.{u, w} (k : Type*) {κ ι : Type*} {L : Type u}
    [CommRing k] [Fintype ι] [CommRing L] [Algebra k L] (Λ : κ → ι → k) (g : ι → L) where
  G : Type u
  [group : Group G]
  [finiteG : Finite G]
  B : Type u
  [commRingB : CommRing B]
  [algebraB : Algebra k B]
  f : MvPolynomial κ k →ₐ[k] B
  b : G → ι → B
  liesOnCone (σ : G) : LiesOnCone k g (b σ)
  eval_forms (σ : G) (j : κ) : ∑ i, Λ j i • b σ i = f (X j)
  finite : f.toRingHom.Finite
  injective : Function.Injective f
  exists_shift {K : Type w} [Field K] [IsAlgClosed K] [Algebra k K] (φ ψ : B →ₐ[k] K) (u : K)
    (h : ∀ j, u * φ (f (X j)) = ψ (f (X j))) :
    ∃ τ : G, ∀ (σ : G) (i : ι), ψ (b σ i) = u * φ (b (τ * σ) i)

/-- Every Noether normalization `Λ` of a finite tuple `g` over a field `k` of characteristic zero
admits a Galois closure (`TauCeti.IsNoetherNormalization.GaloisClosure`). -/
theorem IsNoetherNormalization.nonempty_galoisClosure.{u, w} {k κ ι : Type*} {L : Type u}
    [Field k] [CharZero k] [Fintype ι] [Field L] [Algebra k L] {Λ : κ → ι → k} {g : ι → L}
    (hΛ : IsNoetherNormalization.{u} k Λ g) :
    Nonempty (IsNoetherNormalization.GaloisClosure.{u, w} k Λ g) := by
  classical
  let Ω : Type u := AlgebraicClosure (RatFunc L)
  let inc : L →ₐ[k] Ω := IsScalarTower.toAlgHom k L Ω
  let A := MvPolynomial κ k
  let t : Ω := algebraMap (RatFunc L) Ω RatFunc.X
  have ht : Transcendental L t := (transcendental_algebraMap_iff
    (algebraMap (RatFunc L) Ω).injective).mpr RatFunc.transcendental_X
  have ht_ne : t ≠ 0 := fun h0 ↦ ht ⟨Polynomial.X, Polynomial.X_ne_zero, by simp [h0]⟩
  let tg : ι → Ω := t • inc ∘ g
  have h_tg : LiesOnCone k g tg := ((liesOnCone_refl g).map inc).smul_right t
  have h_lin : (fun j ↦ ∑ i, Λ j i • tg i) = t • algebraMap L Ω ∘ fun j ↦ ∑ i, Λ j i • g i := by
    ext j; simp [tg, inc, Algebra.smul_def, Finset.mul_sum, mul_left_comm, algebraMap_apply k L Ω]
  let α : A →ₐ[k] Ω := aeval fun j ↦ ∑ i, Λ j i • tg i
  algebraize [α.toRingHom]
  have : FaithfulSMul A Ω := (faithfulSMul_iff_algebraMap_injective A Ω).mpr <|
    (injective_iff_map_eq_zero _).mpr fun F hF ↦ by
      have hX : LiesOnCone k (fun j ↦ ∑ i, Λ j i • g i) (X : κ → A) := liesOnCone_iff.mpr fun P n hP
        h ↦ by rw [aeval_X_left_apply]; exact (isNoetherNormalization_iff.mp hΛ).left P n hP h
      simpa [aeval_X_left_apply] using hX.aeval_eq_zero_of_transcendental ht
        (by rw [← h_lin]; simpa [α, RingHom.algebraMap_toAlgebra] using hF)
  obtain ⟨B, hsub, hfin, _, _⟩ :=
    (Set.finite_range tg).exists_subalgebra_finite_isInvariant_of_isIntegral (A := A) fun _ ⟨i, h⟩ ↦
      h ▸ hΛ.isIntegral_of_mem_range (φ := α) rfl h_tg (fun j ↦ ⟨X j, aeval_X _ j⟩) i
  let : Algebra k B := ((algebraMap A B).comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq' rfl
  let j : B →ₐ[k] Ω := B.val.restrictScalars k
  let f : A →ₐ[k] B := IsScalarTower.toAlgHom k A B
  let b (σ : B ≃ₐ[A] B) (i : ι) : B := σ ⟨tg i, hsub ⟨i, rfl⟩⟩
  have hb (σ : B ≃ₐ[A] B) : LiesOnCone k g (b σ) :=
    (h_tg.of_ker (φ := j) (.id k B) fun _ h ↦ Subtype.ext h).map (σ.toAlgHom.restrictScalars k)
  have hΛb (σ : B ≃ₐ[A] B) (l : κ) : ∑ i, Λ l i • b σ i = f (X l) := by
    simpa [b, map_sum, map_smul, f] using congrArg (σ.restrictScalars k) (Subtype.ext (by
      refine Eq.trans ?_ (aeval_X (R := k) (fun j ↦ ∑ i, Λ j i • tg i) l).symm
      simp [b, α, Algebra.smul_def, RingHom.algebraMap_toAlgebra]) : ∑ i, Λ l i • b 1 i = f (X l))
  have hw_int (σ : B ≃ₐ[A] B) (i : ι) : IsIntegral L (t⁻¹ * j (b σ i)) :=
    hΛ.isIntegral_of_mem_range (φ := inc) rfl (((hb σ).map j).smul_right t⁻¹)
      (fun l ↦ ⟨∑ i, Λ l i • g i, by
        have hsum : ∑ i, Λ l i • (t⁻¹ * j (b σ i)) = t⁻¹ * j (f (X l)) := by
          rw [← hΛb σ l, map_sum, Finset.mul_sum]; simp [Algebra.smul_def, mul_left_comm]
        have hfX : j (f (X l)) = t * inc _ := (aeval_X _ l).trans (congrFun h_lin l)
        simp [hsum, hfX, inv_mul_cancel_left₀ ht_ne]⟩) i
  refine ⟨⟨B ≃ₐ[A] B, B, f, b, hb, hΛb, RingHom.finite_algebraMap.mpr hfin,
    fun _ _ h ↦ FaithfulSMul.algebraMap_injective A Ω (congrArg j h), fun φ ψ u hu ↦
      LiesOnCone.exists_shift_of_isInvariant ht ht_ne j Subtype.val_injective b (fun _ _ _ ↦ rfl)
        hw_int (RingHom.finite_algebraMap.mpr hfin) (hΛb 1) φ ψ u hu⟩⟩

end TauCeti
