/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.TameCoordinate
public import TauCeti.RepresentationTheory.WeilDeligne.CocycleExponential
public import TauCeti.RepresentationTheory.WeilDeligne.Local.Crossed
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.GroupTheory.CrossedCocycle.Cyclic

/-!
# Weil–Deligne parameters of a local field and `ℓ`-adic crossed cocycles

Let `K` be a nonarchimedean local field with residue field of cardinality `q`, and let `ℓ` be a
prime different from the residue characteristic. Let `G = Spec H` be an affine group with
finite-dimensional Lie algebra over a field `k` of characteristic zero, for example the dual group
of a reductive group over `K`. Let the Weil group `W_K` act on `G` through a continuous homomorphism
`η : W_K → Q` to a discrete group `Q`. Let `Λ` be a commutative algebra over `k` and over `ℚ_ℓ`. An
isomorphism `T : ℤ_ℓ(1) ≃ ℤ_ℓ` and an element `Φ` of degree one in `W_K` give the tame coordinate
`τ : W_K → ℤ_ℓ` (`TauCeti.ClassFieldTheory.weilTameCoordinate`).

This file shows that `(c, N) ↦ (w ↦ exp (τ w • N) * c w)` is a bijection from the Weil–Deligne
parameters of `K` with values in `G(Λ)` onto the crossed cocycles of `W_K` in `G(Λ)` that are of the
form `exp (t σ • N)` on an open subgroup of inertia, for a `Λ`-point `N` of the nilpotent cone and
the tame coordinate `t` of inertia. The bijection is equivariant for the gauge action of `G(Λ)` and
natural in `Λ`. The monodromy `N` does not depend on `Φ`, and is rescaled by a unit of `ℤ_ℓ` if `T`
changes. The parameter depends on `Φ` only up to gauge by a point `exp (-b • N)`.

## Main declarations

* `TauCeti.CrossedCocycle.hasExpMonodromy_weilTameCoordinate_iff`: exponential monodromy is a
  condition on inertia.
* `TauCeti.CrossedCocycle.hasExpMonodromy_weilTameCoordinate_congr` and
  `TauCeti.CrossedCocycle.hasExpMonodromy_weilTameCoordinate_iff_smul`: the dependence of the
  monodromy on `Φ` and on `T`.
* `TauCeti.CrossedCocycle.HasExpMonodromy.eq_smul_of_apply_eq_nilpotentConeExp`: if `σ ∈ I_K` fixes
  `c σ` and `c σ = exp z`, then `z = t σ • N`. If `τ` fixes `c τ` and `t τ ≠ 0`, this gives
  `N = (m * t τ)⁻¹ • log (c (τ ^ m))` for each `m > 0` for which the logarithm exists.
* `TauCeti.LocalCrossedWeilDeligneParameter.tameCocycle`: the crossed cocycle of a parameter.
* `TauCeti.LocalCrossedWeilDeligneParameter.tameCocycleEquiv`: **the bijection.**
* `TauCeti.LocalCrossedWeilDeligneParameter.tameCocycle_smul` and
  `TauCeti.LocalCrossedWeilDeligneParameter.tameCocycle_mapAlgHom`: gauge and change of
  coefficients.
* `TauCeti.LocalCrossedWeilDeligneParameter.tameCocycle_nilpotentConeExp_smul`: the dependence of
  the crossed cocycle on `Φ`.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition VIII.2.5](https://arxiv.org/abs/2102.13459)
* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §8.4.2 and §8.4.3.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct
open _root_.ValuativeRel
open scoped TensorProduct

namespace TauCeti

open ClassFieldTheory GaloisRep PadicTateTwist _root_.TauCeti.CommHopfAlgCat

universe u

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ.Coprime (ringChar 𝓀[K]))
  (T : PadicTateTwist ℓ (AlgebraicClosure K) ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ])
  {Φ : WeilGroup K} (hΦ : weilDegree K Φ = .ofAdd 1)
  {k : Type u} [Field k] [CharZero k]
  {H : _root_.CommHopfAlgCat.{u} k} [Module.Finite k (Bialgebra.CotangentSpace k H)]
  {Λ : Type*} [CommRing Λ] [Algebra k Λ] [Algebra ℚ_[ℓ] Λ]

namespace CrossedCocycle

variable {α : WeilGroup K →* MulAut (WithConv (H →ₐ[k] Λ))} {c : CrossedCocycle α}
  {N : Λ ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k H)}

/-- **The monodromy is read on inertia.** A crossed cocycle `c` of the Weil group has exponential
monodromy `N` for the tame coordinate exactly when `c σ = exp (t(σ) N)` for all `σ` in an open
subgroup of inertia, where `t` is the tame coordinate of inertia. -/
theorem hasExpMonodromy_weilTameCoordinate_iff :
    c.HasExpMonodromy (fun w ↦ algebraMap ℚ_[ℓ] Λ (weilTameCoordinate hℓ T hΦ w)) N ↔
      ∃ hN : N ∈ nilpotentConePoints k H Λ, ∃ U : OpenSubgroup (inertiaSubgroup K), ∀ σ ∈ U,
        c (inertiaToWeil K σ) = nilpotentConeExp
          (algebraMap ℚ_[ℓ] Λ (inertiaTameCoordinate K hℓ T σ).toAdd • N)
          (smul_mem_nilpotentConePoints _ hN) := by
  rw [hasExpMonodromy_iff]
  refine exists_congr fun hN ↦ ?_
  rw [exists_openSubgroup_forall_iff_inertia]
  simp only [weilTameCoordinate_inertiaToWeil]

/-- The monodromy of a crossed cocycle does not depend on the element `Φ` of degree one. -/
theorem hasExpMonodromy_weilTameCoordinate_congr {Φ' : WeilGroup K}
    (hΦ' : weilDegree K Φ' = .ofAdd 1) :
    c.HasExpMonodromy (fun w ↦ algebraMap ℚ_[ℓ] Λ (weilTameCoordinate hℓ T hΦ w)) N ↔
      c.HasExpMonodromy (fun w ↦ algebraMap ℚ_[ℓ] Λ (weilTameCoordinate hℓ T hΦ' w)) N := by
  rw [hasExpMonodromy_weilTameCoordinate_iff, hasExpMonodromy_weilTameCoordinate_iff]

/-- **The dependence on `T`**: if the isomorphism `T : ℤ_ℓ(1) ≃ ℤ_ℓ` is replaced by `T'`, then the
monodromy for `T` is the multiple by the unit `T' (T⁻¹ 1)` of `ℤ_ℓ` of the monodromy for `T'`. -/
theorem hasExpMonodromy_weilTameCoordinate_iff_smul
    (T' : PadicTateTwist ℓ (AlgebraicClosure K) ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ]) :
    c.HasExpMonodromy (fun w ↦ algebraMap ℚ_[ℓ] Λ (weilTameCoordinate hℓ T' hΦ w)) N ↔
      c.HasExpMonodromy (fun w ↦ algebraMap ℚ_[ℓ] Λ (weilTameCoordinate hℓ T hΦ w))
        (algebraMap ℚ_[ℓ] Λ (T' (T.symm 1) : ℤ_[ℓ]) • N) := by
  have hu : IsUnit (algebraMap ℚ_[ℓ] Λ (T' (T.symm 1) : ℤ_[ℓ])) := by
    refine (IsUnit.mk0 _ (PadicInt.coe_ne_zero.2 fun h ↦ ?_)).map (algebraMap ℚ_[ℓ] Λ)
    simp at h
  obtain ⟨a, ha⟩ := hu
  rw [← ha, ← hasExpMonodromy_mul_iff]
  simp only [weilTameCoordinate_eq_mul hℓ T hΦ T', PadicInt.coe_mul, map_mul, ha]

/-- **The monodromy is a rescaled logarithm.** Let the crossed cocycle `c` have exponential
monodromy `N`. If `σ ∈ I_K` fixes the value `c σ` and `c σ = exp z` for a point `z` of the
nilpotent cone, then `z = t σ • N` for the tame coordinate `t` of inertia. For an element `τ` that
fixes `c τ`, with `t τ ≠ 0`, this gives `N = (m * t τ)⁻¹ • log (c (τ ^ m))` for all `m > 0` for
which the logarithm exists, so the right-hand side does not depend on `m`. The condition on `σ`
holds if `σ` acts trivially on `G(Λ)`. -/
theorem HasExpMonodromy.eq_smul_of_apply_eq_nilpotentConeExp
    (hc : c.HasExpMonodromy (fun w ↦ algebraMap ℚ_[ℓ] Λ (weilTameCoordinate hℓ T hΦ w)) N)
    {σ : inertiaSubgroup K}
    (hσ : α (inertiaToWeil K σ) (c (inertiaToWeil K σ)) = c (inertiaToWeil K σ))
    {z : Λ ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k H)} (hz : z ∈ nilpotentConePoints k H Λ)
    (h : c (inertiaToWeil K σ) = nilpotentConeExp z hz) :
    z = algebraMap ℚ_[ℓ] Λ (inertiaTameCoordinate K hℓ T σ).toAdd • N := by
  obtain ⟨hN, U, hU⟩ := (hasExpMonodromy_weilTameCoordinate_iff hℓ T hΦ).1 hc
  have : CompactSpace (inertiaSubgroup K) :=
    isCompact_iff_compactSpace.1 (isClosed_inertiaSubgroup K).isCompact
  have : Finite (inertiaSubgroup K ⧸ U.toSubgroup) :=
    U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  -- Compare the two exponentials at a power of `σ` in `U`.
  obtain ⟨n, hn, -, hσn⟩ :=
    Subgroup.exists_pow_mem_of_index_ne_zero U.toSubgroup.index_ne_zero_of_finite σ
  have hexp : n • z =
      algebraMap ℚ_[ℓ] Λ (inertiaTameCoordinate K hℓ T (σ ^ n)).toAdd • N := by
    refine (nilpotentConeExp_inj (nsmul_mem_nilpotentConePoints n hz)
      (smul_mem_nilpotentConePoints _ hN)).1 ?_
    rw [nilpotentConeExp_nsmul hz, ← h,
      ← MonoidHom.twistedNorm_eq_pow_of_apply_eq_self (α (inertiaToWeil K σ) : _ →* _) hσ,
      ← c.apply_pow_eq_twistedNorm, ← map_pow, hU _ hσn]
  -- The tame coordinate of `σ ^ n` is `n` times the one of `σ`, and `n` is invertible in `Λ`.
  refine (isUnit_natCast_of_ne_zero (A := Λ) k hn.ne').smul_left_cancel.1 ?_
  simpa [mul_smul, Nat.cast_smul_eq_nsmul] using hexp

end CrossedCocycle

namespace LocalCrossedWeilDeligneParameter

variable {Q : Type*} [Group Q] [TopologicalSpace Q] {ρ : Q →* Aut H} {η : WeilGroup K →ₜ* Q}

/-- Each open subgroup contains an element at which the tame coordinate is a unit. -/
private theorem exists_isUnit_tame (U : OpenSubgroup (WeilGroup K)) :
    ∃ w ∈ U, IsUnit (algebraMap ℚ_[ℓ] Λ (weilTameCoordinate hℓ T hΦ w)) :=
  (exists_isUnit_algebraMap_weilTameCoordinate hℓ T hΦ Λ U.toSubgroup U.isOpen).imp
    fun _ hw ↦ ⟨hw.1, hw.2.2⟩

/-- The crossed cocycle `w ↦ exp (τ(w) N) * c w` of a Weil–Deligne parameter `(c, N)`, for the tame
coordinate `τ` of the Weil group. -/
def tameCocycle (D : LocalCrossedWeilDeligneParameter K ρ η Λ) :
    CrossedCocycle ((pointsAction ρ Λ).comp (η : WeilGroup K →* Q)) :=
  CrossedWeilDeligneParameter.expCocycle
    (τ := fun w ↦ algebraMap ℚ_[ℓ] Λ (weilTameCoordinate hℓ T hΦ w))
    (algebraMap_weilTameCoordinate_mul_eq_add_weilUnramifiedHom_mul hℓ T hΦ k Λ) D

variable (D : LocalCrossedWeilDeligneParameter K ρ η Λ)

@[simp]
theorem tameCocycle_apply (w : WeilGroup K) : D.tameCocycle hℓ T hΦ w =
    nilpotentConeExp (algebraMap ℚ_[ℓ] Λ (weilTameCoordinate hℓ T hΦ w) • D.monodromy)
      (smul_mem_nilpotentConePoints _ D.monodromy_mem) * D.cocycle w := by
  rw [tameCocycle, CrossedWeilDeligneParameter.expCocycle_apply]

/-- The crossed cocycle of a parameter `(c, N)` has exponential monodromy `N`. -/
theorem hasExpMonodromy_tameCocycle : (D.tameCocycle hℓ T hΦ).HasExpMonodromy
    (fun w ↦ algebraMap ℚ_[ℓ] Λ (weilTameCoordinate hℓ T hΦ w)) D.monodromy := by
  rw [tameCocycle]
  exact CrossedWeilDeligneParameter.hasExpMonodromy_expCocycle _ D

/-- The crossed cocycle of a parameter `(c, 0)` is `c`. -/
@[simp]
theorem tameCocycle_ofCocycle (c : CrossedCocycle ((pointsAction ρ Λ).comp η.toMonoidHom))
    (hc : ∃ U : OpenSubgroup (inertiaSubgroup K), ∀ σ ∈ U, c (inertiaToWeil K σ) = 1) :
    (ofCocycle c hc).tameCocycle hℓ T hΦ = c := by
  ext1 w
  simp

/-- **Equivariance for gauge**: the crossed cocycle of `h • D` is `h • c` for the crossed cocycle
`c` of `D`. -/
@[simp]
theorem tameCocycle_smul [DiscreteTopology Q] (h : WithConv (H →ₐ[k] Λ)) :
    (h • D).tameCocycle hℓ T hΦ = h • D.tameCocycle hℓ T hΦ := by
  rw [smul_eq_gauge, tameCocycle, tameCocycle, CrossedWeilDeligneParameter.expCocycle_gauge]

/-- **Naturality in the coefficient algebra**, for a homomorphism `f` that is linear over `k` and
over `ℚ_ℓ`. -/
theorem tameCocycle_mapAlgHom {Λ' : Type*} [CommRing Λ'] [Algebra k Λ'] [Algebra ℚ_[ℓ] Λ']
    (f : Λ →ₐ[k] Λ') (hf : ∀ x : ℚ_[ℓ], f (algebraMap ℚ_[ℓ] Λ x) = algebraMap ℚ_[ℓ] Λ' x) :
    (D.mapAlgHom f).tameCocycle hℓ T hΦ = (D.tameCocycle hℓ T hΦ).map (AlgHom.mapValue f)
      fun w ↦ mapValue_pointsAction ρ f (η w) := by
  ext1 w
  simp only [tameCocycle_apply, CrossedCocycle.map_apply, map_mul, AlgHom.mapValue_nilpotentConeExp,
    cocycle_mapAlgHom, monodromy_mapAlgHom, AlgHom.rTensor_toLinearMap_apply_smul, hf]

variable [DiscreteTopology Q]

/-- **The dependence on `Φ`.** Let `Φ'` be another element of degree one. The crossed cocycle of
`D = (c, N)` for `Φ` is the one of `exp (-b • N) • D` for `Φ'`, where `b = τ_{Φ'}(Φ) / (1 - q)`. -/
theorem tameCocycle_nilpotentConeExp_smul {Φ' : WeilGroup K} (hΦ' : weilDegree K Φ' = .ofAdd 1) :
    (nilpotentConeExp
        (-algebraMap ℚ_[ℓ] Λ (weilTameCoordinate hℓ T hΦ' Φ / (1 - Nat.card 𝓀[K])) • D.monodromy)
        (smul_mem_nilpotentConePoints _ D.monodromy_mem) • D).tameCocycle hℓ T hΦ' =
      D.tameCocycle hℓ T hΦ := by
  rw [smul_eq_gauge, tameCocycle, tameCocycle]
  refine CrossedWeilDeligneParameter.expCocycle_gauge_nilpotentConeExp _ D _ fun w ↦ ?_
  rw [coe_weilTameCoordinate_eq_add hℓ T hΦ hΦ', weilUnramifiedHom_apply,
    coe_residueCardUnit_zpow K k Λ ℚ_[ℓ], map_add, map_mul, map_sub, map_one]

variable (Λ ρ η) in
/-- **Weil–Deligne parameters of a local field are the crossed cocycles with exponential
monodromy**, by `(c, N) ↦ (w ↦ exp (τ(w) N) * c w)` for the tame coordinate `τ`. The Weil group acts
through a continuous homomorphism `η` to a discrete group `Q`. -/
def tameCocycleEquiv : LocalCrossedWeilDeligneParameter K ρ η Λ ≃
    {c : CrossedCocycle ((pointsAction ρ Λ).comp (η : WeilGroup K →* Q)) //
      ∃ N, c.HasExpMonodromy
        (fun w ↦ algebraMap ℚ_[ℓ] Λ (weilTameCoordinate hℓ T hΦ w)) N} :=
  CrossedWeilDeligneParameter.expCocycleEquiv Λ ρ η
    (τ := fun w ↦ algebraMap ℚ_[ℓ] Λ (weilTameCoordinate hℓ T hΦ w))
    (algebraMap_weilTameCoordinate_mul_eq_add_weilUnramifiedHom_mul hℓ T hΦ k Λ)
    (exists_isUnit_tame hℓ T hΦ)

@[simp]
theorem coe_tameCocycleEquiv_apply :
    (tameCocycleEquiv hℓ T hΦ Λ ρ η D : CrossedCocycle _) = D.tameCocycle hℓ T hΦ := by
  rw [tameCocycleEquiv, tameCocycle, CrossedWeilDeligneParameter.coe_expCocycleEquiv_apply]

/-- The parameter of a crossed cocycle with exponential monodromy `N` has monodromy `N`. This is not
a `simp` lemma: `N` occurs on the left side only in a proof, so `simp` cannot find it. -/
theorem monodromy_tameCocycleEquiv_symm_mk
    {c : CrossedCocycle ((pointsAction ρ Λ).comp (η : WeilGroup K →* Q))}
    {N : Λ ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k H)}
    (h : c.HasExpMonodromy (fun w ↦ algebraMap ℚ_[ℓ] Λ (weilTameCoordinate hℓ T hΦ w)) N) :
    ((tameCocycleEquiv hℓ T hΦ Λ ρ η).symm ⟨c, N, h⟩).monodromy = N := by
  rw [tameCocycleEquiv, CrossedWeilDeligneParameter.expCocycleEquiv_symm_mk]
  exact CrossedWeilDeligneParameter.monodromy_ofExpMonodromy _ _ h

/-- The cocycle of the parameter of a crossed cocycle `c` with exponential monodromy `N` is
`w ↦ exp (-τ(w) N) * c w`. It is trivial on an open subgroup of inertia. -/
theorem cocycle_tameCocycleEquiv_symm_mk_apply
    {c : CrossedCocycle ((pointsAction ρ Λ).comp (η : WeilGroup K →* Q))}
    {N : Λ ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k H)}
    (h : c.HasExpMonodromy (fun w ↦ algebraMap ℚ_[ℓ] Λ (weilTameCoordinate hℓ T hΦ w)) N)
    (w : WeilGroup K) :
    ((tameCocycleEquiv hℓ T hΦ Λ ρ η).symm ⟨c, N, h⟩).cocycle w =
      nilpotentConeExp (-algebraMap ℚ_[ℓ] Λ (weilTameCoordinate hℓ T hΦ w) • N)
        (smul_mem_nilpotentConePoints _ h.mem_nilpotentConePoints) * c w := by
  rw [tameCocycleEquiv, CrossedWeilDeligneParameter.expCocycleEquiv_symm_mk]
  exact CrossedWeilDeligneParameter.cocycle_ofExpMonodromy_apply _ _ h w

end LocalCrossedWeilDeligneParameter

end TauCeti
