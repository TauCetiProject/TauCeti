/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.Smooth
public import TauCeti.RingTheory.JetAlgebra.Etale
public import TauCeti.RingTheory.JetAlgebra.WeilRestriction
import Mathlib.RingTheory.PowerSeries.CoeffMulMem
import TauCeti.RingTheory.Polynomial.Truncated.Truncation
import TauCeti.RingTheory.WeilRestriction.Smooth

/-!
# Smoothness of jet and arc algebras

Let `A` be an algebra over a commutative ring `R`. This file shows that jet schemes and arc spaces
inherit smoothness from `X = Spec A`:

* if `A` is formally smooth over `R`, so is the algebra of Hasse–Schmidt derivations of `A` of every
  order `n ∈ ℕ ∪ {∞}`: both the jet algebras and the arc algebra are formally smooth. If `A` is
  smooth over `R`, so are its jet algebras, being moreover of finite presentation;
* if `A` is formally smooth over `R`, the truncations `J_{m'}(X) → J_m(X)` are formally smooth for
  `m ≤ m'`, and smooth if `A` is smooth over `R`.

For jets, the first point holds because the jet algebra is a Weil restriction
(`TauCeti.JetAlgebra.weilRestrictionAlgEquiv`), and Weil restriction along the finite free algebra
`R[u]/(u^{m+1})` preserves formal smoothness. For arcs, a lifting problem for the arc algebra along
a square-zero extension `B → B/I` is, through the universal property, a lifting problem for `A`
along `B⟦u⟧ → (B/I)⟦u⟧`, whose kernel is again square-zero.

For the truncation, a lifting problem along a surjection `B → C` consists of a
`B[u]/(u^{m+1})`-point and a `C[u]/(u^{m'+1})`-point of `Spec A` with the same image in
`C[u]/(u^{m+1})`; that is, of a point of `Spec A` with values in the fibre product
`P = B[u]/(u^{m+1}) ×_{C[u]/(u^{m+1})} C[u]/(u^{m'+1})`. The map `B[u]/(u^{m'+1}) → P` is
surjective, and its kernel is contained in the nilpotent ideal `(u^{m+1})`, so the point lifts to
`B[u]/(u^{m'+1})` when `A` is formally smooth over `R`. This holds for every surjection `B → C`,
not only for square-zero extensions.

## Main results

* `TauCeti.HasseSchmidtAlgebra.instFormallySmooth`: jet and arc algebras of a formally smooth
  algebra are formally smooth.
* `TauCeti.JetAlgebra.instSmooth`: jet algebras of a smooth algebra are smooth.
* `TauCeti.JetAlgebra.exists_comp_truncation_eq_and_comp_eq`: the lifting property of the
  truncations of jet algebras of a formally smooth algebra, against every surjection.
* `TauCeti.JetAlgebra.formallySmooth_truncation`, `TauCeti.JetAlgebra.smooth_truncation`: the
  truncations of jet algebras of a formally smooth (resp. smooth) algebra are formally smooth
  (resp. smooth).

The unramified and étale analogues are in `TauCeti.RingTheory.JetAlgebra.Etale`.
-/

public section

noncomputable section

open Algebra Polynomial

namespace TauCeti

namespace HasseSchmidtAlgebra

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] (n : ℕ∞)

/-- Reduction of coefficients `B⟦u⟧ → (B/I)⟦u⟧` is surjective. -/
private theorem mapAlgHom_mkₐ_surjective {B : Type*} [CommRing B] [Algebra R B] (I : Ideal B) :
    Function.Surjective (PowerSeries.mapAlgHom (Ideal.Quotient.mkₐ R I)) := fun y ↦ by
  obtain ⟨x, hx⟩ := PowerSeries.map_surjective (Ideal.Quotient.mkₐ R I : B →+* B ⧸ I)
    (Ideal.Quotient.mkₐ_surjective R I) y
  exact ⟨x, by rwa [PowerSeries.mapAlgHom_apply]⟩

/-- If `I` is square-zero, so is the kernel of `B⟦u⟧ → (B/I)⟦u⟧`, which consists of the power series
with coefficients in `I`. -/
private theorem ker_mapAlgHom_mkₐ_sq_eq_bot {B : Type*} [CommRing B] [Algebra R B] {I : Ideal B}
    (hI : I ^ 2 = ⊥) :
    RingHom.ker (PowerSeries.mapAlgHom (Ideal.Quotient.mkₐ R I) :
      PowerSeries B →+* PowerSeries (B ⧸ I)) ^ 2 = ⊥ := by
  have hmem {x : PowerSeries B} (hx : x ∈ RingHom.ker
      (PowerSeries.mapAlgHom (Ideal.Quotient.mkₐ R I) : PowerSeries B →+* PowerSeries (B ⧸ I)))
      (k : ℕ) : PowerSeries.coeff k x ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simpa [PowerSeries.mapAlgHom_apply] using congr(PowerSeries.coeff k $hx)
  refine eq_bot_iff.2 ((sq _).trans_le (Ideal.mul_le.2 fun x hx y hy ↦ ?_))
  rw [Ideal.mem_bot]
  ext k
  have := PowerSeries.coeff_mul_mem_ideal_mul_ideal_of_coeff_mem_ideal' (hmem hx) (hmem hy) k
  rwa [← sq, hI, Ideal.mem_bot] at this

/-- **The arc algebra of a formally smooth algebra is formally smooth.** A lifting problem for the
arc algebra along a square-zero extension `B → B/I` is a lifting problem for `A` along
`B⟦u⟧ → (B/I)⟦u⟧`. -/
private theorem formallySmooth_arcAlgebra [FormallySmooth R A] :
    FormallySmooth R (ArcAlgebra R A) := by
  refine FormallySmooth.of_comp_surjective fun B _ _ I hI f ↦ ?_
  let q := PowerSeries.mapAlgHom (Ideal.Quotient.mkₐ R I)
  have hq : Function.Surjective q := mapAlgHom_mkₐ_surjective R I
  have hker : IsNilpotent (RingHom.ker (q : PowerSeries B →+* PowerSeries (B ⧸ I))) :=
    ⟨2, ker_mapAlgHom_mkₐ_sq_eq_bot R hI⟩
  let g := FormallySmooth.liftOfSurjective (ArcAlgebra.homEquiv R A (B ⧸ I) f) q hq hker
  refine ⟨(ArcAlgebra.homEquiv R A B).symm g, (ArcAlgebra.homEquiv R A (B ⧸ I)).injective ?_⟩
  rw [ArcAlgebra.homEquiv_comp, Equiv.apply_symm_apply]
  exact FormallySmooth.comp_liftOfSurjective _ q hq hker

/-- **Jet and arc algebras of a formally smooth algebra are formally smooth**: if `A` is formally
smooth over `R`, so is `HasseSchmidtAlgebra R A n` for every `n ∈ ℕ ∪ {∞}`. For finite `n` this is
inherited from the Weil restriction (`TauCeti.JetAlgebra.weilRestrictionAlgEquiv`). -/
instance instFormallySmooth [FormallySmooth R A] :
    FormallySmooth R (HasseSchmidtAlgebra R A n) := by
  induction n using ENat.recTopCoe with
  | top => exact formallySmooth_arcAlgebra R A
  | coe m => exact .of_equiv (JetAlgebra.weilRestrictionAlgEquiv R A m).symm

end HasseSchmidtAlgebra

namespace JetAlgebra

open HasseSchmidtAlgebra

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] (m : ℕ)

/-- **Jet algebras of a smooth algebra are smooth**: they are formally smooth
(`TauCeti.HasseSchmidtAlgebra.instFormallySmooth`) and of finite presentation
(`TauCeti.JetAlgebra.instFinitePresentation`). -/
instance instSmooth [Smooth R A] : Smooth R (JetAlgebra R A m) where

variable {R A m} {m' : ℕ}

/-! ### Truncations -/

/-- **The lifting property of the truncation of jets of a formally smooth algebra.** Let `A` be
formally smooth over `R`, let `m ≤ m'` and let `π : B → C` be a surjection of `R`-algebras. Given
`f₀ : JetAlgebra R A m → B` and `f : JetAlgebra R A m' → C` agreeing on `JetAlgebra R A m`, some
`g : JetAlgebra R A m' → B` extends `f₀` and lifts `f`. On points: a `B[u]/(u^{m+1})`-point and a
`C[u]/(u^{m'+1})`-point of `Spec A` with the same image in `C[u]/(u^{m+1})` come from a
`B[u]/(u^{m'+1})`-point. No condition on the kernel of `π` is needed. -/
theorem exists_comp_truncation_eq_and_comp_eq [FormallySmooth R A] (h : m ≤ m')
    {B C : Type*} [CommRing B] [Algebra R B] [CommRing C] [Algebra R C] {π : B →ₐ[R] C}
    (hπ : Function.Surjective π) (f₀ : JetAlgebra R A m →ₐ[R] B)
    (f : JetAlgebra R A m' →ₐ[R] C) (hf : f.comp (truncation (Nat.cast_le.2 h)) = π.comp f₀) :
    ∃ g : JetAlgebra R A m' →ₐ[R] B, g.comp (truncation (Nat.cast_le.2 h)) = f₀ ∧ π.comp g = f := by
  -- The points `γ` and `δ` of `Spec A`, and the four maps of truncated polynomial algebras.
  let γ := homEquiv R A m B f₀
  let δ := homEquiv R A m' C f
  have hmm : m + 1 ≤ m' + 1 := by omega
  let τ := AdjoinRoot.algHomOfDvd R (X ^ (m' + 1) : B[X]) (X ^ (m + 1)) (pow_dvd_pow X hmm)
  let ρ := AdjoinRoot.mapAlgHom π (X ^ (m' + 1) : B[X]) (X ^ (m' + 1)) (by simp)
  let α := AdjoinRoot.mapAlgHom π (X ^ (m + 1) : B[X]) (X ^ (m + 1)) (by simp)
  let β := AdjoinRoot.algHomOfDvd R (X ^ (m' + 1) : C[X]) (X ^ (m + 1)) (pow_dvd_pow X hmm)
  -- The fibre product `P`, and the maps to it from `A` and from `B[u]/(u^{m'+1})`.
  let P := AlgHom.equalizer (α.comp (AlgHom.fst R _ _)) (β.comp (AlgHom.snd R _ _))
  have hγδ (a : A) : γ.prod δ a ∈ P := by
    have h₁ := congr($(congr(homEquiv R A m C $hf)) a)
    rw [homEquiv_comp_truncation_apply h, homEquiv_comp_apply] at h₁
    rw [AlgHom.mem_equalizer, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.prod_apply]
    -- The reductions `C[u]/(u^{m'+1}) → C[u]/(u^{m+1})` over `R` and over `C` are the same map.
    exact h₁.symm
  let Ψ : A →ₐ[R] P := (γ.prod δ).codRestrict P hγδ
  let Φ : AdjoinRoot (X ^ (m' + 1) : B[X]) →ₐ[R] P := (τ.prod ρ).codRestrict P fun z ↦ by
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective z
    rw [AlgHom.mem_equalizer]
    simp [τ, ρ, α, β]
  have hΦ₁ (z) : (Φ z).val.1 = τ z := by
    simp only [Φ, AlgHom.coe_codRestrict, AlgHom.prod_apply]
  have hΦ₂ (z) : (Φ z).val.2 = ρ z := by
    simp only [Φ, AlgHom.coe_codRestrict, AlgHom.prod_apply]
  have hΦ : Function.Surjective Φ := by
    rintro ⟨⟨x, y⟩, hxy⟩
    obtain ⟨z, hz₁, hz₂⟩ := AdjoinRoot.exists_algHomOfDvd_X_pow_eq_and_mapAlgHom_eq hπ hmm x y hxy
    exact ⟨z, Subtype.ext (Prod.ext ((hΦ₁ z).trans hz₁) ((hΦ₂ z).trans hz₂))⟩
  -- The kernel of `Φ` lies in the kernel of `τ`, which is nilpotent.
  have hΦker : IsNilpotent (RingHom.ker (Φ : AdjoinRoot (X ^ (m' + 1) : B[X]) →+* P)) := by
    refine ⟨m' + 1, eq_bot_iff.2 ((Ideal.pow_right_mono (fun z hz ↦ ?_) _).trans
      (AdjoinRoot.ker_algHomOfDvd_X_pow_pow_eq_bot (R := R) (S := B) hmm
        (Nat.le_mul_of_pos_left _ m.succ_pos)).le)⟩
    rw [RingHom.mem_ker, RingHom.coe_coe] at hz ⊢
    simpa only [ZeroMemClass.coe_zero, Prod.fst_zero, hΦ₁] using congr(($hz).val.1)
  -- Lift the point of `Spec A` with values in `P` to `B[u]/(u^{m'+1})`.
  let ε := FormallySmooth.liftOfSurjective Ψ Φ hΦ hΦker
  have hε (a : A) : τ (ε a) = γ a ∧ ρ (ε a) = δ a := by
    simp only [← hΦ₁, ← hΦ₂, ε, FormallySmooth.liftOfSurjective_apply, Ψ, AlgHom.coe_codRestrict,
      AlgHom.prod_apply, and_self]
  refine ⟨(homEquiv R A m' B).symm ε, (homEquiv R A m B).injective (AlgHom.ext fun a ↦ ?_),
    (homEquiv R A m' C).injective (AlgHom.ext fun a ↦ ?_)⟩
  · rw [homEquiv_comp_truncation_apply h, Equiv.apply_symm_apply]
    exact (hε a).1
  · rw [homEquiv_comp_apply, Equiv.apply_symm_apply]
    exact (hε a).2

/-- **The truncations of jets of a formally smooth algebra are formally smooth**: if `A` is
formally smooth over `R`, then for `m ≤ m'` the truncation `JetAlgebra R A m → JetAlgebra R A m'`,
inducing `π_{m',m} : J_{m'}(Spec A) → J_m(Spec A)`, is formally smooth. -/
theorem formallySmooth_truncation [FormallySmooth R A] (h : m ≤ m') :
    (truncation (R := R) (A := A) (Nat.cast_le.2 h)).toRingHom.FormallySmooth := by
  algebraize [(truncation (R := R) (A := A) (Nat.cast_le.2 h)).toRingHom]
  refine FormallySmooth.of_comp_surjective fun B _ _ I _ f ↦ ?_
  -- Regard `B` as an `R`-algebra through `JetAlgebra R A m`, and apply the lifting property of the
  -- truncation to the structure map `JetAlgebra R A m → B` and to `f`.
  let : Algebra R B := ((algebraMap (JetAlgebra R A m) B).comp (algebraMap R _)).toAlgebra
  have : IsScalarTower R (JetAlgebra R A m) B := .of_algebraMap_eq fun _ ↦ rfl
  -- The structure map of `JetAlgebra R A m'` as a `JetAlgebra R A m`-algebra is the truncation.
  have halg (x : JetAlgebra R A m) : algebraMap (JetAlgebra R A m) (JetAlgebra R A m') x =
      truncation (Nat.cast_le.2 h) x := by
    rw [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have : IsScalarTower R (JetAlgebra R A m) (JetAlgebra R A m') :=
    .of_algebraMap_eq fun r ↦ by rw [halg, AlgHom.commutes]
  obtain ⟨g, hg₁, hg₂⟩ := exists_comp_truncation_eq_and_comp_eq h
    (Ideal.Quotient.mkₐ_surjective R I) (IsScalarTower.toAlgHom R (JetAlgebra R A m) B)
    (f.restrictScalars R) (AlgHom.ext fun x ↦ by
      rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply, ← halg, f.commutes, AlgHom.comp_apply,
        IsScalarTower.toAlgHom_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.mk_algebraMap])
  have hg (x : JetAlgebra R A m) : g (algebraMap _ (JetAlgebra R A m') x) = algebraMap _ B x := by
    rw [halg, ← AlgHom.comp_apply, hg₁, IsScalarTower.toAlgHom_apply]
  refine ⟨{ toRingHom := g.toRingHom, commutes' := hg }, AlgHom.ext fun x ↦ ?_⟩
  rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, ← AlgHom.restrictScalars_apply R f, ← hg₂,
    AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgHom.coe_mk, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe]

/-- **The truncations of jets of a smooth algebra are smooth**: if `A` is smooth over `R`, then
for `m ≤ m'` the truncation `JetAlgebra R A m → JetAlgebra R A m'` is smooth. -/
theorem smooth_truncation [Smooth R A] (h : m ≤ m') :
    (truncation (R := R) (A := A) (Nat.cast_le.2 h)).toRingHom.Smooth := by
  have hfs := formallySmooth_truncation (R := R) (A := A) h
  algebraize [(truncation (R := R) (A := A) (Nat.cast_le.2 h)).toRingHom]
  -- The structure map of `JetAlgebra R A m'` as a `JetAlgebra R A m`-algebra is the truncation.
  have halg (x : JetAlgebra R A m) : algebraMap (JetAlgebra R A m) (JetAlgebra R A m') x =
      truncation (Nat.cast_le.2 h) x := by
    rw [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have : IsScalarTower R (JetAlgebra R A m) (JetAlgebra R A m') :=
    .of_algebraMap_eq fun r ↦ by rw [halg, AlgHom.commutes]
  exact { formallySmooth := hfs
          finitePresentation := .of_restrict_scalars_finitePresentation R _ _ }

end JetAlgebra

end TauCeti

end
