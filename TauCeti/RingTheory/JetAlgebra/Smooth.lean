/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.Smooth
public import TauCeti.RingTheory.JetAlgebra.Etale
public import TauCeti.RingTheory.JetAlgebra.WeilRestriction
import TauCeti.RingTheory.AdjoinRoot.Truncation
import TauCeti.RingTheory.WeilRestriction.Smooth

/-!
# Smoothness of jet and arc algebras

Let `A` be an algebra over a commutative ring `R`. This file shows that jet schemes and arc spaces
inherit the infinitesimal properties of `X = Spec A`:

* if `A` is formally smooth over `R`, so is the algebra of Hasse–Schmidt derivations of `A` of every
  order `n ∈ ℕ ∪ {∞}`: both the jet algebras and the arc algebra are formally smooth. If `A` is
  smooth over `R`, so are its jet algebras, being moreover of finite presentation;
* if `A` is formally unramified (resp. formally étale, étale) over `R`, so is the algebra of
  Hasse–Schmidt derivations of every order, since it is then isomorphic to `A`
  (`TauCeti.HasseSchmidtAlgebra.projectionEquivOfFormallyUnramified`);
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
* `TauCeti.HasseSchmidtAlgebra.instFormallyUnramified`,
  `TauCeti.HasseSchmidtAlgebra.instFormallyEtale`, `TauCeti.HasseSchmidtAlgebra.instEtale`: the
  same for formally unramified, formally étale and étale algebras.
* `TauCeti.JetAlgebra.exists_comp_truncation_eq_and_comp_eq`: the lifting property of the
  truncations of jet algebras of a formally smooth algebra, against every surjection.
* `TauCeti.JetAlgebra.formallySmooth_truncation`, `TauCeti.JetAlgebra.smooth_truncation`: the
  truncations of jet algebras of a formally smooth (resp. smooth) algebra are formally smooth
  (resp. smooth).

## References

* P. Vojta, *Jets via Hasse–Schmidt derivations*, in *Diophantine geometry*, CRM Series 4,
  Ed. Norm., Pisa (2007), 335–361, Lemma 3.3.
-/

public section

noncomputable section

open Algebra Polynomial

namespace TauCeti

namespace HasseSchmidtAlgebra

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] (n : ℕ∞)

/-- **The arc algebra of a formally smooth algebra is formally smooth.** A lifting problem for the
arc algebra along a square-zero extension `B → B/I` is a lifting problem for `A` along
`B⟦u⟧ → (B/I)⟦u⟧`. -/
private theorem formallySmooth_arcAlgebra [FormallySmooth R A] :
    FormallySmooth R (ArcAlgebra R A) := by
  refine FormallySmooth.of_comp_surjective fun B _ _ I hI f ↦ ?_
  let q := PowerSeries.mapAlgHom (Ideal.Quotient.mkₐ R I)
  have hq : Function.Surjective q := fun y ↦ by
    obtain ⟨x, hx⟩ := PowerSeries.map_surjective (Ideal.Quotient.mkₐ R I : B →+* B ⧸ I)
      (Ideal.Quotient.mkₐ_surjective R I) y
    exact ⟨x, by rwa [PowerSeries.mapAlgHom_apply]⟩
  -- The kernel of `B⟦u⟧ → (B/I)⟦u⟧` consists of the power series with coefficients in `I`.
  have hker : RingHom.ker (q : PowerSeries B →+* PowerSeries (B ⧸ I)) ^ 2 = ⊥ := by
    have hmem {x : PowerSeries B} (hx : x ∈ RingHom.ker (q : PowerSeries B →+* PowerSeries (B ⧸ I)))
        (k : ℕ) :
        PowerSeries.coeff k x ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simpa [q, PowerSeries.mapAlgHom_apply] using congr(PowerSeries.coeff k $hx)
    refine eq_bot_iff.2 ((sq _).trans_le (Ideal.mul_le.2 fun x hx y hy ↦ ?_))
    rw [Ideal.mem_bot]
    ext k
    rw [PowerSeries.coeff_mul, map_zero]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have := Ideal.mul_mem_mul (hmem hx p.1) (hmem hy p.2)
    rwa [← sq, hI, Ideal.mem_bot] at this
  let g := FormallySmooth.liftOfSurjective (ArcAlgebra.homEquiv R A (B ⧸ I) f) q hq ⟨2, hker⟩
  refine ⟨(ArcAlgebra.homEquiv R A B).symm g, (ArcAlgebra.homEquiv R A (B ⧸ I)).injective ?_⟩
  rw [ArcAlgebra.homEquiv_comp, Equiv.apply_symm_apply]
  exact FormallySmooth.comp_liftOfSurjective _ q hq ⟨2, hker⟩

/-- **Jet and arc algebras of a formally smooth algebra are formally smooth**: if `A` is formally
smooth over `R`, so is `HasseSchmidtAlgebra R A n` for every `n ∈ ℕ ∪ {∞}`. For finite `n` this is
inherited from the Weil restriction (`TauCeti.JetAlgebra.weilRestrictionAlgEquiv`). -/
instance instFormallySmooth [FormallySmooth R A] :
    FormallySmooth R (HasseSchmidtAlgebra R A n) := by
  induction n using ENat.recTopCoe with
  | top => exact formallySmooth_arcAlgebra R A
  | coe m => exact .of_equiv (JetAlgebra.weilRestrictionAlgEquiv R A m).symm

/-- **Jets and arcs of a formally unramified algebra are formally unramified**, since the
projection `A → HasseSchmidtAlgebra R A n` is then an isomorphism (Vojta, Lemma 3.3). -/
instance instFormallyUnramified [FormallyUnramified R A] :
    FormallyUnramified R (HasseSchmidtAlgebra R A n) :=
  .of_equiv (projectionEquivOfFormallyUnramified R A n)

/-- **Jets and arcs of a formally étale algebra are formally étale**, since the projection
`A → HasseSchmidtAlgebra R A n` is then an isomorphism (Vojta, Lemma 3.3). -/
instance instFormallyEtale [FormallyEtale R A] : FormallyEtale R (HasseSchmidtAlgebra R A n) :=
  .of_equiv (projectionEquivOfFormallyUnramified R A n)

/-- **Jets and arcs of an étale algebra are étale**, since the projection
`A → HasseSchmidtAlgebra R A n` is then an isomorphism (Vojta, Lemma 3.3). -/
instance instEtale [Etale R A] : Etale R (HasseSchmidtAlgebra R A n) :=
  .of_equiv (projectionEquivOfFormallyUnramified R A n)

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
  have hγδ (a : A) : α (γ a) = β (δ a) := by
    have h₁ := congr($(congr(homEquiv R A m C $hf)) a)
    rw [homEquiv_comp_truncation_apply h, homEquiv_comp_apply] at h₁
    exact h₁.symm
  let Ψ : A →ₐ[R] P := (γ.prod δ).codRestrict P hγδ
  let Φ : AdjoinRoot (X ^ (m' + 1) : B[X]) →ₐ[R] P := (τ.prod ρ).codRestrict P fun z ↦ by
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective z
    rw [AlgHom.mem_equalizer]
    simp [τ, ρ, α, β]
  have hΦ : Function.Surjective Φ := by
    rintro ⟨⟨x, y⟩, hxy⟩
    obtain ⟨z, hz₁, hz₂⟩ := AdjoinRoot.exists_algHomOfDvd_X_pow_eq_and_mapAlgHom_eq hπ hmm x y hxy
    exact ⟨z, Subtype.ext (Prod.ext hz₁ hz₂)⟩
  -- The kernel of `Φ` lies in the kernel of `τ`, which is nilpotent.
  have hΦker : IsNilpotent (RingHom.ker (Φ : AdjoinRoot (X ^ (m' + 1) : B[X]) →+* P)) := by
    obtain ⟨k, hk⟩ := AdjoinRoot.isNilpotent_ker_algHomOfDvd_X_pow (R := R) (S := B)
      m.succ_pos hmm
    refine ⟨k, eq_bot_iff.2 ((Ideal.pow_right_mono (fun z hz ↦ ?_) k).trans hk.le)⟩
    rw [RingHom.mem_ker] at hz ⊢
    exact congr_arg (fun w : P ↦ w.val.1) hz
  -- Lift the point of `Spec A` with values in `P` to `B[u]/(u^{m'+1})`.
  let ε := FormallySmooth.liftOfSurjective Ψ Φ hΦ hΦker
  have hε (a : A) : τ (ε a) = γ a ∧ ρ (ε a) = δ a :=
    Prod.ext_iff.1 (congr_arg Subtype.val (FormallySmooth.liftOfSurjective_apply Ψ Φ hΦ hΦker a))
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
  have : IsScalarTower R (JetAlgebra R A m) (JetAlgebra R A m') :=
    .of_algebraMap_eq fun r ↦ ((truncation (Nat.cast_le.2 h)).commutes r).symm
  obtain ⟨g, hg₁, hg₂⟩ := exists_comp_truncation_eq_and_comp_eq h
    (Ideal.Quotient.mkₐ_surjective R I) (IsScalarTower.toAlgHom R (JetAlgebra R A m) B)
    (f.restrictScalars R) (AlgHom.ext f.commutes)
  exact ⟨{ toRingHom := g.toRingHom, commutes' := fun x ↦ congr($hg₁ x) },
    AlgHom.ext fun x ↦ congr($hg₂ x)⟩

/-- **The truncations of jets of a smooth algebra are smooth**: if `A` is smooth over `R`, then
for `m ≤ m'` the truncation `JetAlgebra R A m → JetAlgebra R A m'` is smooth. -/
theorem smooth_truncation [Smooth R A] (h : m ≤ m') :
    (truncation (R := R) (A := A) (Nat.cast_le.2 h)).toRingHom.Smooth := by
  have hfs := formallySmooth_truncation (R := R) (A := A) h
  algebraize [(truncation (R := R) (A := A) (Nat.cast_le.2 h)).toRingHom]
  have : IsScalarTower R (JetAlgebra R A m) (JetAlgebra R A m') :=
    .of_algebraMap_eq fun r ↦ ((truncation (Nat.cast_le.2 h)).commutes r).symm
  exact { formallySmooth := hfs
          finitePresentation := .of_restrict_scalars_finitePresentation R _ _ }

end JetAlgebra

end TauCeti

end
