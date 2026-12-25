/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.RingTheory.NoetherNormalization.Cone.Basic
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

Let `k` be a field of characteristic zero, `L` a field over `k`, `g : ι → L` a finite tuple and
`Λ` a Noether normalization of `g` by linear forms (`TauCeti.IsNoetherNormalization`). A *Galois
closure* of `Λ` (`TauCeti.IsNoetherNormalization.GaloisClosure`) consists of a finite group `G`,
a finite injective `k`-algebra map `f : MvPolynomial κ k →ₐ[k] B` and tuples `b σ : ι → B`,
`σ ∈ G`, on the cone of `g` (`TauCeti.LiesOnCone`) that the forms take to the variables,
`∑ i, Λ j i • b σ i = f (X j)`, such that: whenever two `k`-algebra maps `φ ψ : B →ₐ[k] K` to an
algebraically closed field satisfy `ψ (f (X j)) = u * φ (f (X j))` for all `j`, there is `τ ∈ G`
with `ψ (b σ i) = u * φ (b (τ * σ) i)` for all `σ` and `i`.

Every Noether normalization in characteristic zero has a Galois closure
(`TauCeti.IsNoetherNormalization.nonempty_galoisClosure`). For `t` transcendental over `L`, the
values of the forms at `t • g` embed `A = MvPolynomial κ k` in an algebraically closed field `Ω`
over `L`, and the entries of `t • g` are integral over `A`. One takes for `B` a finite
`A`-subalgebra of `Ω` containing them with finite automorphism group `G = B ≃ₐ[A] B` and invariant
ring `A` (`Set.Finite.exists_subalgebra_finite_isInvariant_of_isIntegral`), and for `b σ` the
conjugates `σ (t • g)`. The shift property comes from lifting `u • φ` along the integral map
`aeval b` (`AlgHom.exists_algHom_comp_eq_of_isIntegral`) and from the transitivity of `G` on the
maps out of `B` that agree on `A`
(`TauCeti.Algebra.IsInvariant.exists_comp_eq_of_comp_algebraMap_eq`).

## Main definitions

* `TauCeti.IsNoetherNormalization.GaloisClosure k Λ g`: Galois closures of the Noether
  normalization `Λ` of `g`.

## Main results

* `TauCeti.IsNoetherNormalization.GaloisClosure.evalForms_comp_b`: the forms take the image of a
  tuple `b σ` under a `k`-algebra map `v` to the values `v (f (X j))`.
* `TauCeti.IsNoetherNormalization.nonempty_galoisClosure`: in characteristic zero, every Noether
  normalization has a Galois closure.

## Provenance

Ported from `New.Variety.CutsOutLocus.IsNoetherNormalization.GaloisClosure` and
`New.Variety.CutsOutLocus.IsNoetherNormalization.nonempty_galoisClosure`, with their helper
lemmas, in `src/Lib/Cohomology/PointClass/NoetherNormalization.lean` (lines 246 to 443) of
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), restated on
Tau Ceti's `LiesOnCone` and `IsNoetherNormalization`. The formulation follows the closed Tau Ceti
PR https://github.com/TauCetiProject/TauCeti/pull/51930.
-/

public section

open MvPolynomial IsScalarTower

namespace TauCeti

/-- Over an invariant finite `MvPolynomial κ k`-algebra `B` with a `G`-equivariant family `b`
embedded by an injective map `j : B →ₐ[k] Ω` such that `t⁻¹ * j (b σ i)` is integral over `L` for
transcendental `t : Ω` and `Λ` sends `b 1` to `algebraMap (MvPolynomial κ k) B (X l)`, any two
maps `φ ψ : B →ₐ[k] K` into an algebraically closed field `K` differing by `u` on the images of
`X l` in `B` differ on `b` by `u` and a left shift in `G`. -/
private theorem exists_shift_of_isInvariant {k κ ι G B K L Ω : Type*} [CommRing k] [Fintype ι]
    [Group G] [Finite G] [CommRing B] [Algebra k B] [Algebra (MvPolynomial κ k) B]
    [IsScalarTower k (MvPolynomial κ k) B] [MulSemiringAction G B]
    [Algebra.IsInvariant (MvPolynomial κ k) B G] [Field K] [IsAlgClosed K] [Algebra k K] [Field L]
    [Algebra k L] [Field Ω] [Algebra k Ω] [Algebra L Ω] [IsScalarTower k L Ω] {Λ : κ → ι → k}
    {t : Ω} (ht : Transcendental L t) (j : B →ₐ[k] Ω) (hj : Function.Injective j)
    (b : G → ι → B) (hb_smul : ∀ (τ σ : G) (i : ι), τ • b σ i = b (τ * σ) i)
    (hw_int : ∀ (σ : G) (i : ι), IsIntegral L (t⁻¹ * j (b σ i)))
    (hfin : (IsScalarTower.toAlgHom k (MvPolynomial κ k) B).toRingHom.Finite)
    (hΛb : ∀ l, ∑ i, Λ l i • b 1 i = algebraMap (MvPolynomial κ k) B (X l))
    (φ ψ : B →ₐ[k] K) (u : K) (hu : ∀ l, u * φ (algebraMap (MvPolynomial κ k) B (X l)) =
      ψ (algebraMap (MvPolynomial κ k) B (X l))) :
    ∃ τ : G, ∀ (σ : G) (i : ι), ψ (b σ i) = u * φ (b (τ * σ) i) := by
  let w : G × ι → integralClosure L Ω := fun p ↦ ⟨t⁻¹ * j (b p.fst p.snd), hw_int p.fst p.snd⟩
  have h_eq : t • algebraMap (integralClosure L Ω) Ω ∘ w = j ∘ Function.uncurry b :=
    funext fun ⟨σ, i⟩ ↦ by simp [w, mul_inv_cancel_left₀ ht.ne_zero]
  have hwb : LiesOnCone k w (Function.uncurry b) := by
    have h1 := ((liesOnCone_refl w).map (IsScalarTower.toAlgHom k _ Ω)).smul_right t
    rw [IsScalarTower.coe_toAlgHom', h_eq] at h1
    exact h1.of_ker (AlgHom.id k B) fun _ h ↦ hj (by simpa)
  have hker : RingHom.ker (aeval (R := k) (Function.uncurry b) : MvPolynomial (G × ι) k →+* B) ≤
      RingHom.ker (aeval (R := k) (u • φ ∘ Function.uncurry b) : MvPolynomial (G × ι) k →+* K) :=
    fun F hF ↦
    ((hwb.map φ).smul_right u).aeval_eq_zero_of_transcendental ht.integralClosure <| by
      rw [h_eq, Function.comp_def, ← comp_aeval_apply,
        show aeval (Function.uncurry b) F = 0 from RingHom.mem_ker.mp hF, map_zero]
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
    simpa [← hΛb l, hχb, Finset.mul_sum, mul_smul_comm] using hu l
  obtain ⟨τ, hτ⟩ := TauCeti.Algebra.IsInvariant.exists_comp_eq_of_comp_algebraMap_eq
    (MvPolynomial κ k) G χ.toRingHom ψ.toRingHom (congrArg AlgHom.toRingHom h_alg)
  exact ⟨τ, fun σ i ↦ (RingHom.congr_fun hτ (b σ i)).symm.trans
    (by simpa [hb_smul] using hχb (τ * σ) i)⟩

/-- A *Galois closure* of a Noether normalization `Λ` of a finite tuple `g` over `k`: a finite
group `G`, a finite injective `k`-algebra map `f : MvPolynomial κ k →ₐ[k] B`, and a `G`-indexed
family of tuples `b : G → ι → B` lying on the cone of `g` whose images under `Λ` are `f ∘ X`, with
the Galois shift property that any two `k`-algebra maps `B →ₐ[k] K` into an algebraically closed
field `K : Type w` differing by a scalar `u` on `f (X j)` differ on `b` by `u` and a left shift in
`G`. -/
structure IsNoetherNormalization.GaloisClosure.{u, w} (k : Type*) {κ ι : Type*} {L : Type u}
    [CommRing k] [Fintype ι] [CommRing L] [Algebra k L] (Λ : κ → ι → k) (g : ι → L) where
  /-- A finite group indexing the cone tuples (no action on `B` is recorded). -/
  G : Type u
  /-- The group structure on `G`. -/
  [group : Group G]
  /-- Finiteness of the group `G`. -/
  [finiteG : Finite G]
  /-- The `k`-algebra receiving the finite injective map `f`. -/
  B : Type u
  /-- The commutative ring structure on `B`. -/
  [commRingB : CommRing B]
  /-- The `k`-algebra structure on `B`. -/
  [algebraB : Algebra k B]
  /-- The finite injective structure map from the polynomial ring in the linear forms. -/
  f : MvPolynomial κ k →ₐ[k] B
  /-- The `G`-indexed family of tuples in `B` lying on the cone of `g`. -/
  b : G → ι → B
  /-- Each tuple `b σ` lies on the cone of `g` over `k`. -/
  liesOnCone (σ : G) : LiesOnCone k g (b σ)
  /-- Applying the linear forms `Λ` to any tuple `b σ` recovers `f (X j)`. -/
  eval_forms (σ : G) (j : κ) : ∑ i, Λ j i • b σ i = f (X j)
  /-- The algebra map `f` is finite. -/
  finite : f.toRingHom.Finite
  /-- The algebra map `f` is injective. -/
  injective : Function.Injective f
  /-- Two `k`-algebra maps into an algebraically closed field `K : Type w` that agree up to a
  scalar `u` on `f (X j)` agree on the tuples `b` up to `u` and a left shift by some `τ : G`. -/
  exists_shift {K : Type w} [Field K] [IsAlgClosed K] [Algebra k K] (φ ψ : B →ₐ[k] K) (u : K)
    (h : ∀ j, u * φ (f (X j)) = ψ (f (X j))) :
    ∃ τ : G, ∀ (σ : G) (i : ι), ψ (b σ i) = u * φ (b (τ * σ) i)

attribute [instance] IsNoetherNormalization.GaloisClosure.group
  IsNoetherNormalization.GaloisClosure.finiteG
  IsNoetherNormalization.GaloisClosure.commRingB
  IsNoetherNormalization.GaloisClosure.algebraB

/-- The forms take the tuple `v ∘ Γ.b σ` to the images `v (Γ.f (X j))` of the variables. -/
theorem IsNoetherNormalization.GaloisClosure.evalForms_comp_b.{u, w} {k κ ι A : Type*} {L : Type u}
    [CommRing k] [Fintype ι] [CommRing L] [Algebra k L] {Λ : κ → ι → k} {g : ι → L}
    (Γ : IsNoetherNormalization.GaloisClosure.{u, w} k Λ g) [CommRing A] [Algebra k A]
    (v : Γ.B →ₐ[k] A) (σ : Γ.G) : evalForms Λ (v ∘ Γ.b σ) = fun j ↦ v (Γ.f (X j)) := by
  ext j
  rw [evalForms_comp, Function.comp_apply, evalForms_apply, Γ.eval_forms]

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
  let tg : ι → Ω := t • inc ∘ g
  have h_tg : LiesOnCone k g tg := ((liesOnCone_refl g).map inc).smul_right t
  have h_lin : (fun j ↦ ∑ i, Λ j i • tg i) = t • algebraMap L Ω ∘ fun j ↦ ∑ i, Λ j i • g i := by
    ext j
    simp only [tg, inc, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Finset.mul_sum, map_sum,
      IsScalarTower.coe_toAlgHom']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← IsScalarTower.coe_toAlgHom' k, map_smul, mul_smul_comm]
  let α : A →ₐ[k] Ω := aeval fun j ↦ ∑ i, Λ j i • tg i
  algebraize [α.toRingHom]
  -- `algebraize [α.toRingHom]` defines `algebraMap A Ω` as `α.toRingHom`.
  have hα : (algebraMap A Ω : A → Ω) = α := rfl
  have hαX (l : κ) : algebraMap A Ω (X l) = ∑ i, Λ l i • tg i := (congrFun hα _).trans (aeval_X _ l)
  have : IsScalarTower k A Ω := IsScalarTower.of_algebraMap_eq' α.comp_algebraMap.symm
  have : FaithfulSMul A Ω := (faithfulSMul_iff_algebraMap_injective A Ω).mpr <| by
    rw [hα]; simpa [α, h_lin] using hΛ.injective_aeval_smul ht
  obtain ⟨B, hsub, hfin, _, _⟩ :=
    (Set.finite_range tg).exists_subalgebra_finite_isInvariant_of_isIntegral (A := A) <| by
      rintro _ ⟨i, rfl⟩
      exact hΛ.isIntegral_of_mem_range h_tg (fun j ↦ ⟨X j, hαX j⟩) i
  let : Algebra k B := ((algebraMap A B).comp (algebraMap k A)).toAlgebra
  -- The `k`-algebra structure on `B` was just defined as the composite through `A`.
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq' rfl
  let j : B →ₐ[k] Ω := B.val.restrictScalars k
  let f : A →ₐ[k] B := IsScalarTower.toAlgHom k A B
  let b (σ : B ≃ₐ[A] B) (i : ι) : B := σ ⟨tg i, hsub ⟨i, rfl⟩⟩
  have hb (σ : B ≃ₐ[A] B) : LiesOnCone k g (b σ) :=
    (h_tg.of_ker (φ := j) (.id k B) fun _ h ↦ Subtype.ext h).map (σ.toAlgHom.restrictScalars k)
  have hfX (l : κ) : j (f (X l)) = ∑ i, Λ l i • tg i := by simpa [j, f] using hαX l
  have hΛb1 (l : κ) : ∑ i, Λ l i • b 1 i = f (X l) :=
    Subtype.ext <| ((map_sum j _ _).trans (by simp [b, j])).trans (hfX l).symm
  have hΛb (σ : B ≃ₐ[A] B) (l : κ) : ∑ i, Λ l i • b σ i = f (X l) := by
    simpa [b, f, map_sum, map_smul] using congrArg (σ.restrictScalars k) (hΛb1 l)
  have hw_int (σ : B ≃ₐ[A] B) (i : ι) : IsIntegral L (t⁻¹ * j (b σ i)) :=
    hΛ.isIntegral_inv_mul ((hb σ).map j) (fun l ↦ by
      simpa [← hΛb σ l, map_sum, map_smul] using (hfX l).trans (congrFun h_lin l)) i
  refine ⟨⟨B ≃ₐ[A] B, B, f, b, hb, hΛb, RingHom.finite_algebraMap.mpr hfin,
    fun _ _ h ↦ FaithfulSMul.algebraMap_injective A Ω (congrArg j h), fun φ ψ u hu ↦
      exists_shift_of_isInvariant ht j Subtype.val_injective b
        (fun τ σ i ↦ by simp [b, AlgEquiv.smul_def, AlgEquiv.mul_apply]) hw_int
        (RingHom.finite_algebraMap.mpr hfin) hΛb1 φ ψ u hu⟩⟩

end TauCeti
