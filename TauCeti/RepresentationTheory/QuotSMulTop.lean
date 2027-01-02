/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.Algebra.Module.LinearMap.EndQuotient
public import TauCeti.RepresentationTheory.RestrictScalars
public import TauCeti.RepresentationTheory.Subrepresentation.Quotient
public import TauCeti.RingTheory.QuotSMulTop

/-!
# Reducing a representation modulo a scalar

For a representation `ρ` of a monoid `G` on a module `V` over a commutative ring `k` and an
element `r : k`, every operator `ρ g` is `k`-linear and so preserves `r • V`. The representation
therefore descends to the quotient `QuotSMulTop r V = V ⧸ r • V`; this is
`Representation.quotSMulTop`, whose operators are Mathlib's `QuotSMulTop.map r` applied to those
of `ρ`. It is Mathlib's `Representation.quotient` by the `G`-stable submodule `r • ⊤`.

Reducing the regular representation `k[G]` modulo `r` gives, up to isomorphism, the regular
representation of `G` over `k ⧸ (r)`. Such reductions are the graded pieces of filtrations
`V ⊇ r • V ⊇ r ^ 2 • V ⊇ ⋯` of a representation, and of the multiplicative filtrations of unit
groups modelled on them. More generally a representation descends to `V ⧸ I • V` for an ideal `I`
of `k`, and reductions modulo the powers `Iⁿ` describe its `I`-adic topology.

## Main definitions

* `Representation.quotSMulTop`: the representation induced by `ρ` on `V ⧸ r • V`.
* `Representation.quotSMulTopMkQ`: the reduction map `V → V ⧸ r • V` as an intertwining map.
* `Representation.IntertwiningMap.quotSMulTop`: the reduction modulo `r` of an intertwining map,
  compatible with the reduction maps
  (`Representation.IntertwiningMap.quotSMulTop_comp_quotSMulTopMkQ`).
* `Representation.smulTopSubrepresentation`: the subrepresentation `I • V` for an ideal `I`.
* `Representation.quotientSMulTop`, `Representation.quotientSMulTopMkQ`,
  `Representation.IntertwiningMap.quotientSMulTop`: the reductions modulo an ideal `I`, on
  `V ⧸ I • V`, and the reduction map.
* `Representation.reduceModIdeal`: the action on `V ⧸ I • V` over the quotient ring `k ⧸ I`.
* `Representation.quotientSMulTopSpanSingletonEquiv`: reduction modulo the ideal `(r)` is
  reduction modulo `r`.
* `Representation.quotSMulTopMulPow`, `Representation.quotSMulTopFactor`: multiplication by `xⁿ`
  from `V ⧸ x • V` to `V ⧸ xⁿ⁺¹ • V` (`QuotSMulTop.mulPow`), and for `a ∣ b` the reduction from
  `V ⧸ b • V` to `V ⧸ a • V`. Their exactness is `QuotSMulTop.mulPow_injective` and
  `QuotSMulTop.exact_mulPow`.

## Main statements

* `Representation.smul_top_le_comap_smul_top`: each operator `ρ g` preserves `r • V`.
* `Representation.algebraMap_intertwiningMap_surjective_of_isTorsionBy`: Schur's lemma modulo
  `r` lifts to a module killed by a power of `r` whose subrepresentations not inside `r • V` are
  all of `V`. An intertwining endomorphism `ψ` with image in `rʲ • V` induces, after dividing by
  `rʲ`, an endomorphism of `V ⧸ r • V`, which is a scalar `b`, so `ψ - rʲ b` has image in
  `rʲ⁺¹ • V`; subtracting one scalar per power of `r` reaches `rⁿ • V = 0`.
* `Representation.quotSMulTop_forall_eq_sum`: if the identity of `ρ` is a norm
  `x ↦ ∑ g, ρ g (φ (ρ g⁻¹ x))`, then so is the identity of `ρ.quotSMulTop r`.
-/

public section

open scoped Pointwise

namespace Representation

variable {k G V : Type*} [CommRing k] [Monoid G] [AddCommGroup V] [Module k V]

/-- **`r • V` is `G`-stable**: each operator `ρ g` is `k`-linear, so it preserves `r • V`. -/
theorem smul_top_le_comap_smul_top (ρ : Representation k G V) (r : k) (g : G) :
    r • (⊤ : Submodule k V) ≤ (r • (⊤ : Submodule k V)).comap (ρ g) := by
  simpa only [Submodule.ideal_span_singleton_smul] using
    Submodule.smul_top_le_comap_smul_top (Ideal.span {r}) (ρ g)

/-- The representation induced by `ρ` on the reduction `V ⧸ r • V` of `V` modulo `r`: Mathlib's
quotient representation `Representation.quotient` by the `G`-stable submodule `r • ⊤`
(`Representation.smul_top_le_comap_smul_top`). Its operators are `QuotSMulTop.map r (ρ g)`
(`Representation.quotSMulTop_apply`). -/
noncomputable def quotSMulTop (ρ : Representation k G V) (r : k) :
    Representation k G (QuotSMulTop r V) :=
  ρ.quotient (r • ⊤) (ρ.smul_top_le_comap_smul_top r)

/-- The operators of `ρ.quotSMulTop r` are the reductions `QuotSMulTop.map r (ρ g)`. -/
@[simp]
theorem quotSMulTop_apply (ρ : Representation k G V) (r : k) (g : G) :
    ρ.quotSMulTop r g = QuotSMulTop.map r (ρ g) :=
  (rfl)

/-- `ρ.quotSMulTop r g` sends the class of `x` to the class of `ρ g x`. -/
theorem quotSMulTop_apply_mk (ρ : Representation k G V) (r : k) (g : G) (x : V) :
    ρ.quotSMulTop r g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (ρ g x) :=
  (rfl)

/-- The reduction map `V → V ⧸ r • V`, as an intertwining map from `ρ` to `ρ.quotSMulTop r`: the
quotient map `Subrepresentation.mkQ` by the subrepresentation `r • V`. -/
noncomputable def quotSMulTopMkQ (ρ : Representation k G V) (r : k) :
    IntertwiningMap ρ (ρ.quotSMulTop r) :=
  Subrepresentation.mkQ ⟨r • ⊤, fun g _ h ↦ ρ.smul_top_le_comap_smul_top r g h⟩

/-- `ρ.quotSMulTopMkQ r` sends `x` to its class modulo `r • V`. -/
@[simp]
theorem quotSMulTopMkQ_apply (ρ : Representation k G V) (r : k) (x : V) :
    ρ.quotSMulTopMkQ r x = Submodule.Quotient.mk x :=
  congrFun (Subrepresentation.coe_mkQ _) x

/-- The linear map underlying `ρ.quotSMulTopMkQ r` is the quotient map `Submodule.mkQ`. -/
@[simp]
theorem toLinearMap_quotSMulTopMkQ (ρ : Representation k G V) (r : k) :
    (ρ.quotSMulTopMkQ r).toLinearMap = (r • ⊤ : Submodule k V).mkQ :=
  Subrepresentation.toLinearMap_mkQ _

/-- The reduction map `V → V ⧸ r • V` is surjective. -/
theorem quotSMulTopMkQ_surjective (ρ : Representation k G V) (r : k) :
    Function.Surjective (ρ.quotSMulTopMkQ r) :=
  Subrepresentation.mkQ_surjective _

namespace IntertwiningMap

variable {W : Type*} [AddCommGroup W] [Module k W] {ρ : Representation k G V}
  {σ : Representation k G W}

/-- **Reduction of an intertwining map modulo `r`**: `QuotSMulTop.map r f : V ⧸ rV → W ⧸ rW`
intertwines `ρ.quotSMulTop r` and `σ.quotSMulTop r`. -/
noncomputable def quotSMulTop (f : IntertwiningMap ρ σ) (r : k) :
    IntertwiningMap (ρ.quotSMulTop r) (σ.quotSMulTop r) where
  toLinearMap := QuotSMulTop.map r f.toLinearMap
  isIntertwining' g := by
    simp only [quotSMulTop_apply, ← QuotSMulTop.map_comp, f.isIntertwining']

/-- The linear map underlying the reduction of an intertwining map is `QuotSMulTop.map`. -/
@[simp]
theorem toLinearMap_quotSMulTop (f : IntertwiningMap ρ σ) (r : k) :
    (f.quotSMulTop r).toLinearMap = QuotSMulTop.map r f.toLinearMap :=
  (rfl)

/-- Reducing an intertwining map modulo `r` is compatible with the reduction maps: the square
formed by `f`, `f.quotSMulTop r` and the two maps `quotSMulTopMkQ r` commutes. -/
theorem quotSMulTop_comp_quotSMulTopMkQ (f : IntertwiningMap ρ σ) (r : k) :
    (f.quotSMulTop r).comp (ρ.quotSMulTopMkQ r) = (σ.quotSMulTopMkQ r).comp f :=
  IntertwiningMap.ext (LinearMap.ext fun _ ↦ by simp)

end IntertwiningMap

/-! ### Reduction modulo an ideal -/

section SMulTopSubrepresentation

variable {A W : Type*} [Semiring A] [AddCommMonoid W] [Module A W]

/-- The subrepresentation `I • W` of a representation `ρ` on `W`, for an ideal `I` of the
scalars: every operator `ρ g` is linear and so preserves `I • W`. -/
def smulTopSubrepresentation (ρ : Representation A G W) (I : Ideal A) : Subrepresentation ρ where
  toSubmodule := I • ⊤
  apply_mem_toSubmodule g _ hw := Submodule.smul_top_le_comap_smul_top I (ρ g) hw

/-- The underlying submodule of `ρ.smulTopSubrepresentation I` is `I • ⊤`. -/
@[simp]
theorem toSubmodule_smulTopSubrepresentation (ρ : Representation A G W) (I : Ideal A) :
    (ρ.smulTopSubrepresentation I).toSubmodule = I • ⊤ :=
  (rfl)

end SMulTopSubrepresentation

/-- The representation induced by `ρ` on the reduction `V ⧸ I • V` of `V` modulo an ideal `I`:
Mathlib's quotient representation `Representation.quotient` by the `G`-stable submodule
`I • ⊤`. -/
def quotientSMulTop (ρ : Representation k G V) (I : Ideal k) :
    Representation k G (V ⧸ I • (⊤ : Submodule k V)) :=
  ρ.quotient (I • ⊤) fun g ↦ Submodule.smul_top_le_comap_smul_top I (ρ g)

theorem quotientSMulTop_def (ρ : Representation k G V) (I : Ideal k) :
    ρ.quotientSMulTop I =
      ρ.quotient (I • ⊤) fun g ↦ Submodule.smul_top_le_comap_smul_top I (ρ g) :=
  (rfl)

/-- `ρ.quotientSMulTop I g` sends the class of `x` to the class of `ρ g x`. -/
@[simp]
theorem quotientSMulTop_apply_mk (ρ : Representation k G V) (I : Ideal k) (g : G) (x : V) :
    ρ.quotientSMulTop I g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (ρ g x) :=
  (rfl)

section Reduction

variable (ρ : Representation k G V) (I : Ideal k)

/-- The action on the quotient by `IV`, linear over the quotient ring. -/
noncomputable def reduceModIdeal : Representation (k ⧸ I) G (V ⧸ I • (⊤ : Submodule k V)) :=
  (I.endMapQuot V).toMonoidHom.comp ρ

theorem reduceModIdeal_apply (g : G) :
    ρ.reduceModIdeal I g = I.endMapQuot V (ρ g) :=
  (rfl)

@[simp]
theorem reduceModIdeal_apply_mk (g : G) (v : V) :
    ρ.reduceModIdeal I g (Submodule.Quotient.mk v) = Submodule.Quotient.mk (ρ g v) := by
  simp [reduceModIdeal_apply, Ideal.endMapQuot_eq_mapQSMulTop]

/-- Forgetting quotient-ring linearity recovers the quotient representation over `k`. -/
@[simp]
theorem restrictScalars_reduceModIdeal :
    (ρ.reduceModIdeal I).restrictScalars k = ρ.quotientSMulTop I := by
  ext g v
  simp

end Reduction

/-- The reduction map `V → V ⧸ I • V`, as an intertwining map from `ρ` to `ρ.quotientSMulTop I`: the
quotient map `Subrepresentation.mkQ` by the subrepresentation `I • V`. -/
def quotientSMulTopMkQ (ρ : Representation k G V) (I : Ideal k) :
    IntertwiningMap ρ (ρ.quotientSMulTop I) :=
  (ρ.smulTopSubrepresentation I).mkQ

/-- `ρ.quotientSMulTopMkQ I` sends `x` to its class modulo `I • V`. -/
@[simp]
theorem quotientSMulTopMkQ_apply (ρ : Representation k G V) (I : Ideal k) (x : V) :
    ρ.quotientSMulTopMkQ I x = Submodule.Quotient.mk x :=
  congrFun (Subrepresentation.coe_mkQ _) x

/-- The linear map underlying `ρ.quotientSMulTopMkQ I` is the quotient map `Submodule.mkQ`. -/
@[simp]
theorem toLinearMap_quotientSMulTopMkQ (ρ : Representation k G V) (I : Ideal k) :
    (ρ.quotientSMulTopMkQ I).toLinearMap = (I • ⊤ : Submodule k V).mkQ :=
  Subrepresentation.toLinearMap_mkQ _

/-- The reduction map `V → V ⧸ I • V` is surjective. -/
theorem quotientSMulTopMkQ_surjective (ρ : Representation k G V) (I : Ideal k) :
    Function.Surjective (ρ.quotientSMulTopMkQ I) :=
  Subrepresentation.mkQ_surjective _

/-- Reduction modulo the ideal `(r)` is reduction modulo `r`. -/
noncomputable def quotientSMulTopSpanSingletonEquiv (ρ : Representation k G V) (r : k) :
    (ρ.quotientSMulTop (Ideal.span {r})).Equiv (ρ.quotSMulTop r) :=
  .mk (Submodule.quotEquivOfEq _ _ (Submodule.ideal_span_singleton_smul r ⊤)) fun g ↦ by
    ext x
    simp

/-- The equivalence `quotientSMulTopSpanSingletonEquiv` sends a class to the class of the same
vector. -/
@[simp]
theorem quotientSMulTopSpanSingletonEquiv_apply_mk (ρ : Representation k G V) (r : k) (x : V) :
    ρ.quotientSMulTopSpanSingletonEquiv r (Submodule.Quotient.mk x) = Submodule.Quotient.mk x :=
  (rfl)

namespace IntertwiningMap

variable {W : Type*} [AddCommGroup W] [Module k W] {ρ : Representation k G V}
  {σ : Representation k G W}

/-- **Reduction of an intertwining map modulo an ideal**: the map `V ⧸ I • V → W ⧸ I • W`
induced by `f` intertwines `ρ.quotientSMulTop I` and `σ.quotientSMulTop I`. -/
noncomputable def quotientSMulTop (f : IntertwiningMap ρ σ) (I : Ideal k) :
    IntertwiningMap (ρ.quotientSMulTop I) (σ.quotientSMulTop I) where
  toLinearMap :=
    Submodule.mapQ _ _ f.toLinearMap (Submodule.smul_top_le_comap_smul_top I f.toLinearMap)
  isIntertwining' g := by
    ext x
    simp [f.isIntertwining]

/-- The linear map underlying the reduction of an intertwining map is `Submodule.mapQ`. -/
@[simp]
theorem toLinearMap_quotientSMulTop (f : IntertwiningMap ρ σ) (I : Ideal k) :
    (f.quotientSMulTop I).toLinearMap =
      Submodule.mapQ _ _ f.toLinearMap (Submodule.smul_top_le_comap_smul_top I f.toLinearMap) :=
  (rfl)

/-- The reduction of `f` modulo `I` sends the class of `x` to the class of `f x`. -/
@[simp]
theorem quotientSMulTop_apply_mk (f : IntertwiningMap ρ σ) (I : Ideal k) (x : V) :
    f.quotientSMulTop I (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x) :=
  (rfl)

/-- Reducing an intertwining map modulo `I` is compatible with the reduction maps: the square
formed by `f`, `f.quotientSMulTop I` and the two maps `quotientSMulTopMkQ I` commutes. -/
theorem quotientSMulTop_comp_quotientSMulTopMkQ (f : IntertwiningMap ρ σ) (I : Ideal k) :
    (f.quotientSMulTop I).comp (ρ.quotientSMulTopMkQ I) = (σ.quotientSMulTopMkQ I).comp f :=
  IntertwiningMap.ext (LinearMap.ext fun _ ↦ by simp)

/-- Reduction modulo an ideal sends the identity to the identity. -/
@[simp]
theorem quotientSMulTop_id (I : Ideal k) :
    (IntertwiningMap.id ρ).quotientSMulTop I = IntertwiningMap.id (ρ.quotientSMulTop I) := by
  ext x
  simp

/-- Reduction modulo an ideal is compatible with composition. -/
@[simp]
theorem quotientSMulTop_comp {U : Type*} [AddCommGroup U] [Module k U]
    {τ : Representation k G U} (g : IntertwiningMap σ τ) (f : IntertwiningMap ρ σ)
    (I : Ideal k) :
    (g.comp f).quotientSMulTop I = (g.quotientSMulTop I).comp (f.quotientSMulTop I) := by
  ext x
  simp

end IntertwiningMap

/-! ### Multiplication and reduction between reductions modulo scalars -/

section MulPow

variable (ρ : Representation k G V)

/-- Multiplication by `xⁿ`, `QuotSMulTop.mulPow`, as an intertwining map
`V ⧸ x • V → V ⧸ xⁿ⁺¹ • V`. -/
noncomputable def quotSMulTopMulPow (x : k) (n : ℕ) :
    (ρ.quotSMulTop x).IntertwiningMap (ρ.quotSMulTop (x ^ (n + 1))) where
  toLinearMap := QuotSMulTop.mulPow V x n
  isIntertwining' g := by
    ext v
    simp

/-- The linear map underlying `ρ.quotSMulTopMulPow x n` is `QuotSMulTop.mulPow`. -/
@[simp]
theorem toLinearMap_quotSMulTopMulPow (x : k) (n : ℕ) :
    (ρ.quotSMulTopMulPow x n).toLinearMap = QuotSMulTop.mulPow V x n :=
  (rfl)

/-- `ρ.quotSMulTopMulPow x n` sends the class of `v` to the class of `xⁿ • v`. -/
@[simp]
theorem quotSMulTopMulPow_apply_mk (x : k) (n : ℕ) (v : V) :
    ρ.quotSMulTopMulPow x n (Submodule.Quotient.mk v) = Submodule.Quotient.mk (x ^ n • v) :=
  QuotSMulTop.mulPow_mk x n v

/-- For `a ∣ b`, the reduction `V ⧸ b • V → V ⧸ a • V`, as an intertwining map. -/
noncomputable def quotSMulTopFactor {a b : k} (h : a ∣ b) :
    (ρ.quotSMulTop b).IntertwiningMap (ρ.quotSMulTop a) where
  toLinearMap := Submodule.factor (Submodule.smul_top_le_smul_top_of_dvd h)
  isIntertwining' g := by
    ext v
    simp

/-- The linear map underlying `ρ.quotSMulTopFactor h` is `Submodule.factor`. -/
@[simp]
theorem toLinearMap_quotSMulTopFactor {a b : k} (h : a ∣ b) :
    (ρ.quotSMulTopFactor h).toLinearMap =
      Submodule.factor (Submodule.smul_top_le_smul_top_of_dvd h) :=
  (rfl)

/-- `ρ.quotSMulTopFactor h` sends the class of `v` to the class of `v`. -/
@[simp]
theorem quotSMulTopFactor_apply_mk {a b : k} (h : a ∣ b) (v : V) :
    ρ.quotSMulTopFactor h (Submodule.Quotient.mk v) = Submodule.Quotient.mk v :=
  (rfl)

end MulPow

/-! ### Lifting Schur's lemma from the reduction modulo `ϖ` -/

section Lifting

variable {ρ : Representation k G V} {ϖ : k}

/-- **Division by `ϖ ^ j` modulo `ϖ`.** Suppose that multiplication by `ϖ ^ j` is injective from
`V / ϖ V` to `V / ϖ ^ (j + 1) V`. Then an intertwining endomorphism `ψ` with image in `ϖ ^ j V` is
`ϖ ^ j` times an intertwining endomorphism `θ` of `V / ϖ V`, modulo `ϖ ^ (j + 1) V`. -/
private theorem exists_mulPow_intertwiningMap_eq {j : ℕ}
    (hinj : Function.Injective (ρ.quotSMulTopMulPow ϖ j)) (ψ : IntertwiningMap ρ ρ)
    (hψ : ∀ x, ψ x ∈ ϖ ^ j • (⊤ : Submodule k V)) :
    ∃ θ : IntertwiningMap (ρ.quotSMulTop ϖ) (ρ.quotSMulTop ϖ), ∀ x,
      ρ.quotSMulTopMulPow ϖ j (θ (Submodule.Quotient.mk x)) = Submodule.Quotient.mk (ψ x) := by
  let μ := ρ.quotSMulTopMulPow ϖ j
  -- `ν` is the reduction of `ψ`, from `V / ϖ V` to `V / ϖ ^ (j + 1) V`.
  have hν : ϖ • (⊤ : Submodule k V) ≤
      (ϖ ^ (j + 1) • ⊤ : Submodule k V).comap ψ.toLinearMap := by
    rintro _ hx
    obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    obtain ⟨z, -, hz⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (hψ y)
    rw [Submodule.mem_comap, map_smul, IntertwiningMap.toLinearMap_apply, ← hz, smul_smul,
      ← pow_succ']
    exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
  let ν := Submodule.mapQ _ _ _ hν
  have hrange : LinearMap.range ν ≤ LinearMap.range μ.toLinearMap := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (hψ x)
    exact ⟨Submodule.Quotient.mk y, by simp [μ, ν, hy]⟩
  let e := LinearEquiv.ofInjective μ.toLinearMap hinj
  let θ : QuotSMulTop ϖ V →ₗ[k] QuotSMulTop ϖ V :=
    e.symm.toLinearMap ∘ₗ ν.codRestrict (LinearMap.range μ.toLinearMap) fun v ↦ hrange ⟨v, rfl⟩
  have hθ (v : QuotSMulTop ϖ V) : μ (θ v) = ν v := by
    rw [← IntertwiningMap.toLinearMap_apply]
    simp [θ, e]
  -- `ν` commutes with `ρ`, so `θ` does too, because `μ` is injective and intertwining.
  have hνg (g : G) (v : QuotSMulTop ϖ V) :
      ν (ρ.quotSMulTop ϖ g v) = ρ.quotSMulTop (ϖ ^ (j + 1)) g (ν v) := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    simp [ν, ψ.isIntertwining]
  have hθg (g : G) (v : QuotSMulTop ϖ V) :
      θ (ρ.quotSMulTop ϖ g v) = ρ.quotSMulTop ϖ g (θ v) :=
    hinj (by rw [hθ, μ.isIntertwining, hθ, hνg])
  exact ⟨⟨θ, fun g ↦ LinearMap.ext (hθg g)⟩, fun x ↦ hθ (Submodule.Quotient.mk x)⟩

/-- **One step of the lifting argument.** Suppose that every subrepresentation not contained in
`ϖ V` is all of `V` and that every intertwining endomorphism of `V / ϖ V` is a scalar. If an
intertwining endomorphism `ψ` has image in `ϖ ^ j V`, then `ψ - ϖ ^ j b` has image in
`ϖ ^ (j + 1) V` for some scalar `b`. -/
private theorem exists_sub_pow_mul_smul_mem
    (hW : ∀ W : Subrepresentation ρ, ¬W.toSubmodule ≤ ϖ • ⊤ → W = ⊤)
    (hS : Function.Surjective (algebraMap k (IntertwiningMap (ρ.quotSMulTop ϖ)
      (ρ.quotSMulTop ϖ))))
    (ψ : IntertwiningMap ρ ρ) {j : ℕ} (hψ : ∀ x, ψ x ∈ ϖ ^ j • (⊤ : Submodule k V)) :
    ∃ b : k, ∀ x, ψ x - (ϖ ^ j * b) • x ∈ ϖ ^ (j + 1) • (⊤ : Submodule k V) := by
  -- `L` is the preimage of `ϖ ^ (j + 1) V` under multiplication by `ϖ ^ j`; it contains `ϖ V`.
  let L : Subrepresentation ρ :=
    { toSubmodule := (ϖ ^ (j + 1) • ⊤ : Submodule k V).comap ((ϖ ^ j) • LinearMap.id)
      apply_mem_toSubmodule := fun g x hx ↦ by
        simp only [Submodule.mem_comap, LinearMap.smul_apply, LinearMap.id_apply] at hx ⊢
        rw [← map_smul]
        exact smul_top_le_comap_smul_top ρ _ g hx }
  by_cases hL : L.toSubmodule ≤ ϖ • ⊤
  swap
  · -- `L` is everything, so `ϖ ^ j V = ϖ ^ (j + 1) V` contains the image of `ψ`.
    have hL' := congrArg Subrepresentation.toSubmodule (hW L hL)
    refine ⟨0, fun x ↦ ?_⟩
    obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (hψ x)
    have : y ∈ L.toSubmodule := hL' ▸ Submodule.mem_top
    simpa [L, hy] using this
  -- Otherwise `L = ϖ V`, multiplication by `ϖ ^ j` is injective on `V / ϖ V`, and `ψ / ϖ ^ j`
  -- is a scalar `b` modulo `ϖ`.
  have hinj : Function.Injective (ρ.quotSMulTopMulPow ϖ j) := by
    rw [← IntertwiningMap.coe_toLinearMap, ← LinearMap.ker_eq_bot, eq_bot_iff]
    intro v hv
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    rw [LinearMap.mem_ker, IntertwiningMap.toLinearMap_apply, quotSMulTopMulPow_apply_mk,
      Submodule.Quotient.mk_eq_zero] at hv
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    exact hL (by simpa [L] using hv)
  obtain ⟨θ, hθ⟩ := exists_mulPow_intertwiningMap_eq hinj ψ hψ
  obtain ⟨b, rfl⟩ := hS θ
  refine ⟨b, fun x ↦ ?_⟩
  rw [← neg_mem_iff, neg_sub, mul_smul, ← Submodule.Quotient.eq]
  simpa [← Submodule.Quotient.mk_smul] using hθ x

/-- **Lifting Schur's lemma.** Let `ϖ ^ n` kill `V`. Suppose that every subrepresentation of `V`
not contained in `ϖ V` is all of `V`, and that every intertwining endomorphism of the reduction
`V / ϖ V` is a scalar. Then every intertwining endomorphism of `V` is a scalar: subtracting
scalars one power of `ϖ` at a time pushes its image into `ϖ ^ n V = 0`. -/
theorem algebraMap_intertwiningMap_surjective_of_isTorsionBy {n : ℕ}
    (hn : Module.IsTorsionBy k V (ϖ ^ n))
    (hW : ∀ W : Subrepresentation ρ, ¬W.toSubmodule ≤ ϖ • ⊤ → W = ⊤)
    (hS : Function.Surjective (algebraMap k (IntertwiningMap (ρ.quotSMulTop ϖ)
      (ρ.quotSMulTop ϖ)))) :
    Function.Surjective (algebraMap k (IntertwiningMap ρ ρ)) := by
  intro f
  have key (j : ℕ) : ∃ a : k, ∀ x, f x - a • x ∈ ϖ ^ j • (⊤ : Submodule k V) := by
    induction j with
    | zero => exact ⟨0, fun x ↦ by simp⟩
    | succ j ih =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨b, hb⟩ := exists_sub_pow_mul_smul_mem hW hS (f - algebraMap k _ a) (j := j)
        (by simpa using ha)
      exact ⟨a + ϖ ^ j * b, fun x ↦ by simpa [add_smul, sub_sub] using hb x⟩
  obtain ⟨a, ha⟩ := key n
  refine ⟨a, IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_)⟩
  have hx := ha x
  rw [hn.smul_top_eq_bot, Submodule.mem_bot, sub_eq_zero] at hx
  simpa using hx.symm

end Lifting

section Group

variable {G : Type*} [Group G] [Fintype G] {ρ : Representation k G V}

/-- If the identity of `ρ` is the norm `x ↦ ∑ g, ρ g (φ (ρ g⁻¹ x))` of a `k`-linear map `φ`, then
the identity of `ρ.quotSMulTop r` is the norm of the reduction `QuotSMulTop.map r φ`. -/
theorem quotSMulTop_forall_eq_sum (φ : V →ₗ[k] V) (hφ : ∀ x, x = ∑ g : G, ρ g (φ (ρ g⁻¹ x)))
    (r : k) : ∀ x : QuotSMulTop r V,
      x = ∑ g : G, ρ.quotSMulTop r g (QuotSMulTop.map r φ (ρ.quotSMulTop r g⁻¹ x)) := by
  intro x
  induction x using Submodule.Quotient.induction_on with | H x => ?_
  conv_lhs => rw [hφ x, ← Submodule.mkQ_apply, map_sum]
  simp

end Group

end Representation
