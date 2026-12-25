/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.ConeExponential
public import TauCeti.RepresentationTheory.WeilDeligne.Crossed
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Weil–Deligne parameters and crossed cocycles with exponential monodromy

Let `G = Spec H` be an affine group over a field `k` of characteristic zero, with an action `ρ` of a
group `Q`, and let `Λ` be a commutative `k`-algebra. Let `W` be a topological group with a
homomorphism `η : W → Q`, a character `χ : W → Λˣ` and a function `τ : W → Λ` such that

`τ (w * w') = τ w + χ w * τ w'`.

A crossed cocycle `c` of `W` in `G(Λ)` has *exponential monodromy* `N` if `N` is a `Λ`-point of the
nilpotent cone and `c w = exp (τ w • N)` for all `w` in an open subgroup. This file compares such
crossed cocycles with Weil–Deligne parameters `(c₀, N)`. These consist of a crossed cocycle `c₀`
that is trivial on an open subgroup, and a `Λ`-point `N` of the nilpotent cone with
`Ad (c₀ w) (w • N) = χ w • N`. The main result is that the map

`(c₀, N) ↦ (w ↦ exp (τ w • N) * c₀ w)`

is a bijection onto the crossed cocycles with exponential monodromy
(`TauCeti.CrossedWeilDeligneParameter.expCocycleEquiv`), if `Q` is discrete and each open subgroup
of `W` contains an element `w` such that `τ w` is a unit. The equation between the
elements of `W` and `N` is then a consequence of exponential monodromy. The bijection is equivariant
for gauge, and a change of `τ` by a coboundary changes it by gauge.

For the Weil group of a local field, `τ` is the tame coordinate and `χ` is the character
`w ↦ q ^ deg w`; see `TauCeti.RepresentationTheory.WeilDeligne.Local.CocycleExponential`. The
construction for representations on a vector space is in
`TauCeti.RepresentationTheory.WeilDeligne.Exponential`.

## Main declarations

* `TauCeti.CrossedCocycle.HasExpMonodromy`: a crossed cocycle with exponential monodromy.
* `TauCeti.CrossedCocycle.HasExpMonodromy.unique`: the monodromy is unique.
* `TauCeti.CrossedCocycle.hasExpMonodromy_mul_iff`: a multiple of `τ` rescales the monodromy.
* `TauCeti.CrossedCocycle.HasExpMonodromy.map` and `TauCeti.CrossedCocycle.HasExpMonodromy.smul`:
  change of coefficients and gauge.
* `TauCeti.CrossedCocycle.HasExpMonodromy.semidirectAdjoint_eq_smul`: the equation
  `Ad (c w) (w • N) = χ w • N`.
* `TauCeti.CrossedCocycle.expTwist`: the crossed cocycle `w ↦ exp (τ w • N) * c w`.
* `TauCeti.CrossedWeilDeligneParameter.expCocycle` and
  `TauCeti.CrossedWeilDeligneParameter.ofExpMonodromy`: the two constructions.
* `TauCeti.CrossedWeilDeligneParameter.expCocycleEquiv`: **the bijection.**
* `TauCeti.CrossedWeilDeligneParameter.expCocycle_gauge` and
  `TauCeti.CrossedWeilDeligneParameter.expCocycle_gauge_nilpotentConeExp`: equivariance for gauge,
  and independence of `τ` in its cohomology class.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition VIII.2.5](https://arxiv.org/abs/2102.13459)
* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §8.4.2 and §8.4.3.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct
open scoped TensorProduct

namespace TauCeti

open _root_.TauCeti.CommHopfAlgCat

universe u

variable {W Q Λ : Type*} [Group W] [Group Q] {k : Type u} [Field k]
  [CharZero k] {H : _root_.CommHopfAlgCat.{u} k} [Module.Finite k (Bialgebra.CotangentSpace k H)]
  [CommRing Λ] [Algebra k Λ]

local notation "𝔤" => Module.Dual k (Bialgebra.CotangentSpace k H)
local notation "𝒩" => nilpotentConePoints k H Λ

namespace CrossedCocycle

/-! ### Exponential monodromy -/

section HasExpMonodromy

variable [TopologicalSpace W]

/-- A crossed cocycle `c` of `W` in `G(Λ)` has **exponential monodromy** `N` for the function
`τ : W → Λ` if `N` is a `Λ`-point of the nilpotent cone and `c w = exp (τ w • N)` for all `w` in an
open subgroup. -/
def HasExpMonodromy {α : W →* MulAut (WithConv (H →ₐ[k] Λ))} (c : CrossedCocycle α) (τ : W → Λ)
    (N : Λ ⊗[k] 𝔤) : Prop :=
  ∃ hN : N ∈ 𝒩, ∃ U : OpenSubgroup W, ∀ w ∈ U,
    c w = nilpotentConeExp (τ w • N) (smul_mem_nilpotentConePoints _ hN)

variable {α : W →* MulAut (WithConv (H →ₐ[k] Λ))} {c : CrossedCocycle α} {τ : W → Λ}
  {N N' : Λ ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k H)}

theorem hasExpMonodromy_iff : c.HasExpMonodromy τ N ↔
    ∃ hN : N ∈ 𝒩, ∃ U : OpenSubgroup W, ∀ w ∈ U,
      c w = nilpotentConeExp (τ w • N) (smul_mem_nilpotentConePoints _ hN) :=
  Iff.rfl

/-- The monodromy lies on the nilpotent cone. -/
theorem HasExpMonodromy.mem_nilpotentConePoints (h : c.HasExpMonodromy τ N) : N ∈ 𝒩 :=
  h.1

/-- **For a commutative group the monodromy is zero**, for example for the dual group of a torus.
The ring `Λ` can have nilpotent elements. -/
theorem HasExpMonodromy.eq_zero_of_isCocomm [Coalgebra.IsCocomm k H]
    (h : c.HasExpMonodromy τ N) : N = 0 := by
  simpa [nilpotentConePoints_eq_singleton_zero_of_isCocomm] using h.mem_nilpotentConePoints

/-- **Uniqueness of the monodromy.** If `τ` has a unit value on each open subgroup, then a crossed
cocycle has at most one exponential monodromy. -/
theorem HasExpMonodromy.unique (h : c.HasExpMonodromy τ N) (h' : c.HasExpMonodromy τ N')
    (hτ0 : ∀ U : OpenSubgroup W, ∃ w ∈ U, IsUnit (τ w)) : N = N' := by
  obtain ⟨hN, U, hU⟩ := h
  obtain ⟨hN', U', hU'⟩ := h'
  obtain ⟨w, hw, hwτ⟩ := hτ0 (U ⊓ U')
  have hw := OpenSubgroup.mem_inf.mp hw
  exact hwτ.smul_left_cancel.mp <|
    (nilpotentConeExp_inj _ _).mp ((hU w hw.1).symm.trans (hU' w hw.2))

/-- The monodromy is zero exactly when the crossed cocycle is trivial on an open subgroup. -/
@[simp]
theorem hasExpMonodromy_zero_iff :
    c.HasExpMonodromy τ 0 ↔ ∃ U : OpenSubgroup W, ∀ w ∈ U, c w = 1 := by
  simp [hasExpMonodromy_iff]

/-- **Rescaling.** A multiple of the function `τ` by a unit `a` rescales the monodromy by `a`. -/
theorem hasExpMonodromy_mul_iff (a : Λˣ) :
    c.HasExpMonodromy (fun w ↦ a * τ w) N ↔ c.HasExpMonodromy τ ((a : Λ) • N) := by
  have hiff : N ∈ 𝒩 ↔ (a : Λ) • N ∈ 𝒩 := ⟨smul_mem_nilpotentConePoints _, fun h ↦ by
    simpa [smul_smul] using smul_mem_nilpotentConePoints (↑a⁻¹ : Λ) h⟩
  simp only [hasExpMonodromy_iff, hiff, smul_smul, mul_comm (τ _)]

/-- **Exponential monodromy is natural in the coefficient algebra.** -/
theorem HasExpMonodromy.map {Λ' : Type*} [CommRing Λ'] [Algebra k Λ']
    {α' : W →* MulAut (WithConv (H →ₐ[k] Λ'))} (h : c.HasExpMonodromy τ N) (f : Λ →ₐ[k] Λ')
    (hf : ∀ w x, AlgHom.mapValue f (α w x) = α' w (AlgHom.mapValue f x)) :
    (c.map (AlgHom.mapValue f) hf).HasExpMonodromy (fun w ↦ f (τ w))
      (f.toLinearMap.rTensor 𝔤 N) := by
  obtain ⟨hN, U, hU⟩ := h
  refine ⟨f.rTensor_mem_nilpotentConePoints hN, U, fun w hw ↦ ?_⟩
  rw [CrossedCocycle.map_apply, hU w hw, AlgHom.mapValue_nilpotentConeExp]
  have hsmul : f.toLinearMap.rTensor 𝔤 (τ w • N) = f (τ w) • f.toLinearMap.rTensor 𝔤 N := by
    rw [LinearMap.rTensor_def, AlgHom.tensorProduct_map_smul]
  simp only [hsmul]

end HasExpMonodromy

/-! ### The exponential twist of a crossed cocycle -/

section Twist

variable {ρ : Q →* Aut H} {η : W →* Q} {χ : W →* Λˣ} {τ : W → Λ}
  (hτ : ∀ w w', τ (w * w') = τ w + χ w * τ w')

/-- A point `exp (a • N)` fixes `N`. -/
private theorem semidirectAdjoint_inl_exp_smul {N : Λ ⊗[k] 𝔤} (hN : N ∈ 𝒩) (a : Λ) :
    semidirectAdjoint ρ Λ (inl (nilpotentConeExp (a • N) (smul_mem_nilpotentConePoints a hN))) N =
      N := by
  refine (nilpotentConeExp_inj (mapsTo_semidirectAdjoint_nilpotentConePoints ρ _ hN) hN).mp ?_
  apply inl_injective (φ := pointsAction ρ Λ)
  rw [inl_nilpotentConeExp_semidirectAdjoint ρ _ hN, ← map_mul, ← map_inv, ← map_mul]
  congr 1
  have h := nilpotentConeExp_add_smul hN a 1
  rw [add_comm, nilpotentConeExp_add_smul hN 1 a] at h
  simp only [one_smul] at h
  rw [← h, mul_inv_cancel_right]

variable (c : CrossedCocycle ((pointsAction ρ Λ).comp η))
  {N : Λ ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k H)} (hN : N ∈ nilpotentConePoints k H Λ)
  (hc : ∀ w, semidirectAdjoint ρ Λ (c.toSemidirectHom w) N = (χ w : Λ) • N)

include hc in
/-- Conjugation by `(c w, η w)` multiplies the parameter of `a ↦ exp (a • N)` by `χ w`. -/
private theorem mul_pointsAction_exp_smul (w : W) (a : Λ) :
    c w * pointsAction ρ Λ (η w)
        (nilpotentConeExp (a • N) (smul_mem_nilpotentConePoints a hN)) =
      nilpotentConeExp ((χ w * a) • N) (smul_mem_nilpotentConePoints _ hN) * c w := by
  have h := inl_nilpotentConeExp_semidirectAdjoint ρ (c.toSemidirectHom w)
    (smul_mem_nilpotentConePoints a hN)
  simp only [_root_.map_smul, hc, smul_smul, mul_comm a] at h
  have h' := congrArg SemidirectProduct.left (eq_mul_inv_iff_mul_eq.mp h)
  simpa using h'.symm

/-- **The exponential twist** `w ↦ exp (τ w • N) * c w` of a crossed cocycle `c`, for a point `N` of
the nilpotent cone with `Ad (c w) (w • N) = χ w • N` and a function `τ` with
`τ (w * w') = τ w + χ w * τ w'`. -/
def expTwist : CrossedCocycle ((pointsAction ρ Λ).comp η) where
  toFun w := nilpotentConeExp (τ w • N) (smul_mem_nilpotentConePoints _ hN) * c w
  map_mul' w w' := by
    have h := mul_pointsAction_exp_smul c hN hc w (τ w')
    simp only [hτ, nilpotentConeExp_add_smul hN, c.apply_mul, MonoidHom.comp_apply, map_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (c w), h, mul_assoc]

@[simp]
theorem expTwist_apply (w : W) : c.expTwist hτ hN hc w =
    nilpotentConeExp (τ w • N) (smul_mem_nilpotentConePoints _ hN) * c w :=
  (rfl)

/-- The exponential twist satisfies the same equation as `c`. -/
theorem semidirectAdjoint_toSemidirectHom_expTwist (w : W) :
    semidirectAdjoint ρ Λ ((c.expTwist hτ hN hc).toSemidirectHom w) N = (χ w : Λ) • N := by
  have h : (c.expTwist hτ hN hc).toSemidirectHom w =
      inl (nilpotentConeExp (τ w • N) (smul_mem_nilpotentConePoints _ hN)) *
        c.toSemidirectHom w := by
    ext <;> simp
  rw [h, map_mul, mul_apply_eq_comp, hc, _root_.map_smul, semidirectAdjoint_inl_exp_smul hN]

end Twist

/-! ### Gauge, and the relation between the elements of `W` and the monodromy -/

section Relation

variable [TopologicalSpace W] [TopologicalSpace Q] [DiscreteTopology Q] [SeparatelyContinuousMul W]
  {ρ : Q →* Aut H} {η : W →ₜ* Q} {χ : W →* Λˣ} {τ : W → Λ}

omit [SeparatelyContinuousMul W] in
/-- **Gauge.** If `c` has exponential monodromy `N`, then `h • c` has exponential monodromy
`Ad h N`. -/
theorem HasExpMonodromy.smul {c : CrossedCocycle ((pointsAction ρ Λ).comp (η : W →* Q))}
    {N : Λ ⊗[k] 𝔤} (h : c.HasExpMonodromy τ N) (g : WithConv (H →ₐ[k] Λ)) :
    (g • c).HasExpMonodromy τ (semidirectAdjoint ρ Λ (inl g) N) := by
  obtain ⟨hN, U, hU⟩ := h
  obtain ⟨V, hV⟩ := η.exists_openSubgroup_map_eq_one
  refine ⟨mapsTo_semidirectAdjoint_nilpotentConePoints ρ _ hN, U ⊓ V, fun w hw ↦ ?_⟩
  have hw := OpenSubgroup.mem_inf.mp hw
  have hexp := inl_nilpotentConeExp_semidirectAdjoint ρ (inl g)
    (smul_mem_nilpotentConePoints (τ w) hN)
  simp only [_root_.map_smul, ← map_mul, ← map_inv, inl_inj] at hexp
  rw [CrossedCocycle.smul_apply, hU w hw.1, hexp]
  simp [hV w hw.2]

/-- **The relation `Ad (c w) (w • N) = χ w • N` is a consequence of exponential monodromy.** Let `Q`
be discrete, let `τ (w * w') = τ w + χ w * τ w'`, and let each open subgroup contain an element `x`
such that `τ x` is a unit. If a crossed cocycle `c` has exponential monodromy `N`, then
`(c w, η w)` scales `N` by `χ w`. -/
theorem HasExpMonodromy.semidirectAdjoint_eq_smul
    {c : CrossedCocycle ((pointsAction ρ Λ).comp (η : W →* Q))} {N : Λ ⊗[k] 𝔤}
    (h : c.HasExpMonodromy τ N) (hτ : ∀ w w', τ (w * w') = τ w + χ w * τ w')
    (hτ0 : ∀ U : OpenSubgroup W, ∃ w ∈ U, IsUnit (τ w)) (w : W) :
    semidirectAdjoint ρ Λ (c.toSemidirectHom w) N = (χ w : Λ) • N := by
  obtain ⟨hN, U, hU⟩ := h
  obtain ⟨V, hV⟩ := η.exists_openSubgroup_map_eq_one
  -- Choose `x` near `1` such that `w * x * w⁻¹` is also near `1`.
  obtain ⟨U', hU'⟩ : ∃ U' : OpenSubgroup W, ∀ x ∈ U', w * x * w⁻¹ ∈ U := by
    refine ⟨⟨U.toSubgroup.comap (MulAut.conj w).toMonoidHom, U.isOpen.preimage ?_⟩, fun x hx ↦ hx⟩
    exact (continuous_mul_const w⁻¹).comp (continuous_const_mul w)
  obtain ⟨x, hx, hxτ⟩ := hτ0 (U ⊓ V ⊓ U')
  simp only [OpenSubgroup.mem_inf] at hx
  -- On `U` the crossed cocycle is `exp (τ • N)`, so `τ` is additive there up to the annihilator of
  -- `N`. Hence `χ x` fixes `N`.
  have hχ : (χ x : Λ) • N = N := by
    have hxx : c (x * x) = c x * c x := by simp [c.apply_mul, hV x hx.1.2]
    rw [hU _ (mul_mem hx.1.1 hx.1.1), hU x hx.1.1, ← nilpotentConeExp_add_smul hN,
      nilpotentConeExp_inj, hτ] at hxx
    have h := congrArg (fun y ↦ -τ x • N + y) hxx
    simp only [← add_smul, neg_add_cancel_left, mul_comm (χ x : Λ), mul_smul] at h
    exact hxτ.smul_left_cancel.mp h
  have hτx : τ (w * x * w⁻¹) • N = (χ w * τ x) • N := by
    have h1 := hτ (w * x * w⁻¹) w
    rw [inv_mul_cancel_right, hτ w x, map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel,
      one_mul] at h1
    have h2 : τ (w * x * w⁻¹) = χ w * τ x + τ w + -τ w * χ x := by linear_combination -h1
    rw [h2, add_smul _ (-τ w * χ x), mul_smul (-τ w), hχ, ← add_smul, add_neg_cancel_right]
  have hs {y : W} (hy : y ∈ U) (hηy : η y = 1) : c.toSemidirectHom y =
      inl (nilpotentConeExp (τ y • N) (smul_mem_nilpotentConePoints _ hN)) := by
    rw [← hU y hy]
    ext <;> simp [hηy]
  have hη : η (w * x * w⁻¹) = 1 := by simp [hV x hx.1.2]
  have hconj := inl_nilpotentConeExp_semidirectAdjoint ρ (c.toSemidirectHom w)
    (smul_mem_nilpotentConePoints (τ x) hN)
  rw [← hs hx.1.1 (hV x hx.1.2), ← map_mul, ← map_inv, ← map_mul, hs (hU' x hx.2) hη] at hconj
  have := (nilpotentConeExp_inj _ _).mp (inl_injective hconj)
  rw [_root_.map_smul, hτx, mul_comm, mul_smul] at this
  exact hxτ.smul_left_cancel.mp this

end Relation

end CrossedCocycle

namespace CrossedWeilDeligneParameter

open CrossedCocycle

variable [TopologicalSpace W] [TopologicalSpace Q] {ρ : Q →* Aut H} {η : W →ₜ* Q}
  {χ : W →* Λˣ} {τ : W → Λ}

section ExpCocycle

variable (hτ : ∀ w w', τ (w * w') = τ w + χ w * τ w')

/-- The crossed cocycle `w ↦ exp (τ w • N) * c w` of a Weil–Deligne parameter `(c, N)`. -/
def expCocycle (D : CrossedWeilDeligneParameter (pointsAction ρ Λ) η (semidirectAdjoint ρ Λ)
    (nilpotentConePoints k H Λ) χ) : CrossedCocycle ((pointsAction ρ Λ).comp (η : W →* Q)) :=
  D.cocycle.expTwist hτ D.monodromy_mem D.apply_monodromy

variable (D : CrossedWeilDeligneParameter (pointsAction ρ Λ) η (semidirectAdjoint ρ Λ)
    (nilpotentConePoints k H Λ) χ)

@[simp]
theorem expCocycle_apply (w : W) : D.expCocycle hτ w =
    nilpotentConeExp (τ w • D.monodromy) (smul_mem_nilpotentConePoints _ D.monodromy_mem) *
      D.cocycle w :=
  (rfl)

/-- The crossed cocycle of a parameter `(c, N)` has exponential monodromy `N`. -/
theorem hasExpMonodromy_expCocycle : (D.expCocycle hτ).HasExpMonodromy τ D.monodromy := by
  obtain ⟨U, hU⟩ := D.exists_openSubgroup
  exact ⟨D.monodromy_mem, U, fun w hw ↦ by rw [expCocycle_apply, hU w hw, mul_one]⟩

/-- **Gauge.** The crossed cocycle of `h • (c, N)` is the gauge transform by `h` of the crossed
cocycle of `(c, N)`. -/
@[simp]
theorem expCocycle_gauge [DiscreteTopology Q] (h : WithConv (H →ₐ[k] Λ)) :
    (D.gauge (fun h ↦ mapsTo_semidirectAdjoint_nilpotentConePoints ρ (inl h)) h).expCocycle hτ =
      h • D.expCocycle hτ := by
  ext1 w
  have hexp := inl_nilpotentConeExp_semidirectAdjoint ρ (inl h)
    (smul_mem_nilpotentConePoints (τ w) D.monodromy_mem)
  simp only [_root_.map_smul, ← map_mul, ← map_inv, inl_inj] at hexp
  simp only [expCocycle_apply, monodromy_gauge, cocycle_gauge, hexp, CrossedCocycle.smul_apply]
  simp only [mul_assoc, inv_mul_cancel_left, MonoidHom.comp_apply,
    ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass]

/-- **Independence of the function `τ` in its cohomology class.** Let
`τ' w = τ w + (1 - χ w) * b`. The crossed cocycle of `(c, N)` for `τ` is the one of the gauge
transform of `(c, N)` by `exp (-b • N)` for `τ'`. -/
theorem expCocycle_gauge_nilpotentConeExp [DiscreteTopology Q] {τ' : W → Λ}
    (hτ' : ∀ w w', τ' (w * w') = τ' w + χ w * τ' w') {b : Λ}
    (hb : ∀ w, τ' w = τ w + (1 - χ w) * b) :
    (D.gauge (fun h ↦ mapsTo_semidirectAdjoint_nilpotentConePoints ρ (inl h))
      (nilpotentConeExp (-b • D.monodromy)
        (smul_mem_nilpotentConePoints _ D.monodromy_mem))).expCocycle hτ' = D.expCocycle hτ := by
  have hN := D.monodromy_mem
  ext1 w
  have hw := mul_pointsAction_exp_smul D.cocycle hN D.apply_monodromy w (-b)
  simp only [expCocycle_apply, monodromy_gauge, cocycle_gauge, CrossedCocycle.smul_apply,
    semidirectAdjoint_inl_exp_smul hN]
  rw [← mul_assoc, mul_inv_eq_iff_eq_mul, ← mul_assoc, ← nilpotentConeExp_add_smul hN, mul_assoc]
  refine Eq.trans ?_ (congrArg _ hw).symm
  rw [← mul_assoc, ← nilpotentConeExp_add_smul hN]
  congr 2
  rw [hb]
  ring_nf

end ExpCocycle

/-! ### The parameter of a crossed cocycle -/

section OfExpMonodromy

variable [DiscreteTopology Q] [SeparatelyContinuousMul W]
  (hτ : ∀ w w', τ (w * w') = τ w + χ w * τ w')
  (hτ0 : ∀ U : OpenSubgroup W, ∃ w ∈ U, IsUnit (τ w))
  {c : CrossedCocycle ((pointsAction ρ Λ).comp (η : W →* Q))}
  {N : Λ ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k H)}

/-- **The Weil–Deligne parameter** `(w ↦ exp (-τ w • N) * c w, N)` of a crossed cocycle `c` with
exponential monodromy `N`. -/
def ofExpMonodromy (h : c.HasExpMonodromy τ N) :
    CrossedWeilDeligneParameter (pointsAction ρ Λ) η (semidirectAdjoint ρ Λ)
      (nilpotentConePoints k H Λ) χ where
  cocycle := c.expTwist (τ := fun w ↦ -τ w) (fun w w' ↦ by rw [hτ]; ring) h.mem_nilpotentConePoints
    (h.semidirectAdjoint_eq_smul hτ hτ0)
  exists_openSubgroup := by
    obtain ⟨hN, U, hU⟩ := h
    refine ⟨U, fun w hw ↦ ?_⟩
    rw [expTwist_apply, hU w hw, ← nilpotentConeExp_add_smul hN]
    simp
  monodromy := N
  monodromy_mem := h.mem_nilpotentConePoints
  apply_monodromy := semidirectAdjoint_toSemidirectHom_expTwist _ _ _ _

@[simp]
theorem cocycle_ofExpMonodromy_apply (h : c.HasExpMonodromy τ N) (w : W) :
    (ofExpMonodromy hτ hτ0 h).cocycle w =
      nilpotentConeExp (-τ w • N) (smul_mem_nilpotentConePoints _ h.mem_nilpotentConePoints) *
        c w :=
  (rfl)

@[simp]
theorem monodromy_ofExpMonodromy (h : c.HasExpMonodromy τ N) :
    (ofExpMonodromy hτ hτ0 h).monodromy = N :=
  (rfl)

/-- The crossed cocycle of the parameter of `c` is `c`. -/
@[simp]
theorem expCocycle_ofExpMonodromy (h : c.HasExpMonodromy τ N) :
    (ofExpMonodromy hτ hτ0 h).expCocycle hτ = c := by
  ext1 w
  simp only [expCocycle_apply, monodromy_ofExpMonodromy, cocycle_ofExpMonodromy_apply]
  rw [← mul_assoc, ← nilpotentConeExp_add_smul h.mem_nilpotentConePoints]
  simp

/-- The parameter of the crossed cocycle of `D` is `D`, for each witness `h` of the exponential
monodromy. -/
@[simp]
theorem ofExpMonodromy_expCocycle
    (D : CrossedWeilDeligneParameter (pointsAction ρ Λ) η (semidirectAdjoint ρ Λ)
      (nilpotentConePoints k H Λ) χ) (h : (D.expCocycle hτ).HasExpMonodromy τ N) :
    ofExpMonodromy hτ hτ0 h = D := by
  obtain rfl : N = D.monodromy := h.unique (D.hasExpMonodromy_expCocycle hτ)
    hτ0
  refine CrossedWeilDeligneParameter.ext (CrossedCocycle.ext fun w ↦ ?_) rfl
  rw [cocycle_ofExpMonodromy_apply, expCocycle_apply, ← mul_assoc,
    ← nilpotentConeExp_add_smul D.monodromy_mem]
  simp

variable (Λ ρ η) in
/-- **Weil–Deligne parameters are the crossed cocycles with exponential monodromy**, by
`(c, N) ↦ (w ↦ exp (τ w • N) * c w)`. -/
def expCocycleEquiv :
    CrossedWeilDeligneParameter (pointsAction ρ Λ) η (semidirectAdjoint ρ Λ)
      (nilpotentConePoints k H Λ) χ ≃
    {c : CrossedCocycle ((pointsAction ρ Λ).comp (η : W →* Q)) // ∃ N, c.HasExpMonodromy τ N} where
  toFun D := ⟨D.expCocycle hτ, D.monodromy, D.hasExpMonodromy_expCocycle hτ⟩
  invFun c := ofExpMonodromy hτ hτ0 c.property.choose_spec
  left_inv D := ofExpMonodromy_expCocycle hτ hτ0 D _
  right_inv c := Subtype.ext (expCocycle_ofExpMonodromy hτ hτ0 c.property.choose_spec)

@[simp]
theorem coe_expCocycleEquiv_apply
    (D : CrossedWeilDeligneParameter (pointsAction ρ Λ) η (semidirectAdjoint ρ Λ)
      (nilpotentConePoints k H Λ) χ) :
    (expCocycleEquiv Λ ρ η hτ hτ0 D : CrossedCocycle _) = D.expCocycle hτ :=
  (rfl)

/-- The inverse of `expCocycleEquiv` is `ofExpMonodromy`, for each witness `h`. This is not a `simp`
lemma: `N` occurs on the left side only in the proof `h`, so `simp` cannot find it. -/
theorem expCocycleEquiv_symm_mk (h : c.HasExpMonodromy τ N) :
    (expCocycleEquiv Λ ρ η hτ hτ0).symm ⟨c, N, h⟩ = ofExpMonodromy hτ hτ0 h := by
  rw [Equiv.symm_apply_eq]
  exact Subtype.ext (expCocycle_ofExpMonodromy hτ hτ0 h).symm

end OfExpMonodromy

end CrossedWeilDeligneParameter

end TauCeti
