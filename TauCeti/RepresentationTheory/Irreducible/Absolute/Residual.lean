/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Irreducible.Absolute
public import TauCeti.RepresentationTheory.QuotSMulTop
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.LinearAlgebra.TensorProduct.Hom

/-!
# Residually absolutely irreducible representations

Let `A` be a commutative local ring with residue field `κ` and `ρ` a representation of a monoid
`G` on an `A`-module `V`. The representation is *residually absolutely irreducible* when its
reduction `κ ⊗_A V` is absolutely irreducible
(`(ρ.baseChange (ResidueField A)).IsAbsolutelyIrreducible`).

When `V` is finite free, Nakayama's lemma shows that the operators `ρ g` then span `End_A(V)` over
`A`, because their reductions span `End_κ(κ ⊗_A V) ≅ κ ⊗_A End_A(V)`. Consequently every
endomorphism of `V` commuting with `ρ` is a scalar. No completeness or Henselian hypothesis is
needed. Residual absolute irreducibility of a finite free `V` is the hypothesis under which Skinner
and Urban's polarizations of the middle constituent of their lattice construction are unique up to
a scalar and symmetric or skew-symmetric
(`Representation.IsPolarization.exists_eq_smul_of_isIntertwiningMap`,
`Representation.IsPolarization.flip_eq_or_flip_eq_neg`), which take the surjectivity of
`algebraMap A (IntertwiningMap ρ ρ)` as a hypothesis.

The remaining results drop freeness. The reduction still controls `V` modulo `𝔪 V`. If
`κ ⊗_A V` is irreducible and `V` is finite, a subrepresentation not contained in `𝔪 V` reduces to
a nonzero subrepresentation, so it is all of `V` by Nakayama's lemma. If `κ ⊗_A V` is absolutely
irreducible, every endomorphism of `V` commuting with `ρ` agrees with a scalar modulo `𝔪 V`.

Finally, over an arbitrary commutative ring `A`, Schur's lemma for the reduction modulo an element
`ϖ` lifts to a module `V` killed by a power of `ϖ`, provided every subrepresentation not inside
`ϖ V` is all of `V`. An endomorphism `ψ` with image in `ϖ ^ j V` induces, after dividing by
`ϖ ^ j`, an endomorphism of `V / ϖ V`, which is a scalar `b`, so `ψ - ϖ ^ j b` has image in
`ϖ ^ (j + 1) V`; subtracting one scalar per power of `ϖ` reaches `ϖ ^ n V = 0`. This needs no
freeness either.

## Main results

* `Subrepresentation.eq_top_of_isIrreducible_baseChange`: a subrepresentation of a finite module
  with irreducible reduction is everything unless it lies in `𝔪 V`.
* `Representation.IntertwiningMap.exists_sub_smul_mem_of_isAbsolutelyIrreducible_baseChange`: an
  endomorphism commuting with a representation with absolutely irreducible reduction is a scalar
  modulo `𝔪 V`.
* `Representation.algebraMap_intertwiningMap_surjective_of_isTorsionBy`: Schur's lemma modulo
  `ϖ` lifts to a module killed by a power of `ϖ` whose subrepresentations not inside `ϖ V` are
  all of `V`.
* `Representation.span_range_eq_top_of_isAbsolutelyIrreducible_baseChange`: the image of a
  residually absolutely irreducible representation spans the endomorphisms.
* `Representation.algebraMap_intertwiningMap_surjective_of_isAbsolutelyIrreducible_baseChange`:
  every endomorphism commuting with a residually absolutely irreducible representation is a
  scalar.

## References

* C. Skinner, E. Urban, *The Iwasawa main conjectures for GL₂*, Invent. Math. 195 (2014), §4.2.2
  and §4.2.3(3).
-/

public section

open IsLocalRing TensorProduct

namespace Representation

/-! ### Lifting Schur's lemma from the reduction modulo `ϖ` -/

section Lifting

open scoped Pointwise

variable {A G V : Type*} [CommRing A] [Monoid G] [AddCommGroup V] [Module A V]
  {ρ : Representation A G V} {ϖ : A}

/-- **Division by `ϖ ^ j` modulo `ϖ`.** Suppose that multiplication by `ϖ ^ j` is injective from
`V / ϖ V` to `V / ϖ ^ (j + 1) V`. Then an intertwining endomorphism `ψ` with image in `ϖ ^ j V` is
`ϖ ^ j` times an intertwining endomorphism `θ` of `V / ϖ V`, modulo `ϖ ^ (j + 1) V`. -/
private theorem exists_mulPow_intertwiningMap_eq {j : ℕ}
    (hinj : Function.Injective (ρ.quotSMulTopMulPow ϖ j)) (ψ : IntertwiningMap ρ ρ)
    (hψ : ∀ x, ψ x ∈ ϖ ^ j • (⊤ : Submodule A V)) :
    ∃ θ : IntertwiningMap (ρ.quotSMulTop ϖ) (ρ.quotSMulTop ϖ), ∀ x,
      ρ.quotSMulTopMulPow ϖ j (θ (Submodule.Quotient.mk x)) = Submodule.Quotient.mk (ψ x) := by
  let μ := ρ.quotSMulTopMulPow ϖ j
  -- `ν` is the reduction of `ψ`, from `V / ϖ V` to `V / ϖ ^ (j + 1) V`.
  have hν : ϖ • (⊤ : Submodule A V) ≤
      (ϖ ^ (j + 1) • ⊤ : Submodule A V).comap ψ.toLinearMap := by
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
  let θ : QuotSMulTop ϖ V →ₗ[A] QuotSMulTop ϖ V :=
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
    (hS : Function.Surjective (algebraMap A (IntertwiningMap (ρ.quotSMulTop ϖ)
      (ρ.quotSMulTop ϖ))))
    (ψ : IntertwiningMap ρ ρ) {j : ℕ} (hψ : ∀ x, ψ x ∈ ϖ ^ j • (⊤ : Submodule A V)) :
    ∃ b : A, ∀ x, ψ x - (ϖ ^ j * b) • x ∈ ϖ ^ (j + 1) • (⊤ : Submodule A V) := by
  -- `L` is the preimage of `ϖ ^ (j + 1) V` under multiplication by `ϖ ^ j`; it contains `ϖ V`.
  let L : Subrepresentation ρ :=
    { toSubmodule := (ϖ ^ (j + 1) • ⊤ : Submodule A V).comap ((ϖ ^ j) • LinearMap.id)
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
    (hn : Module.IsTorsionBy A V (ϖ ^ n))
    (hW : ∀ W : Subrepresentation ρ, ¬W.toSubmodule ≤ ϖ • ⊤ → W = ⊤)
    (hS : Function.Surjective (algebraMap A (IntertwiningMap (ρ.quotSMulTop ϖ)
      (ρ.quotSMulTop ϖ)))) :
    Function.Surjective (algebraMap A (IntertwiningMap ρ ρ)) := by
  intro f
  have key (j : ℕ) : ∃ a : A, ∀ x, f x - a • x ∈ ϖ ^ j • (⊤ : Submodule A V) := by
    induction j with
    | zero => exact ⟨0, fun x ↦ by simp⟩
    | succ j ih =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨b, hb⟩ := exists_sub_pow_mul_smul_mem hW hS (f - algebraMap A _ a) (j := j)
        (by simpa using ha)
      exact ⟨a + ϖ ^ j * b, fun x ↦ by simpa [add_smul, sub_sub] using hb x⟩
  obtain ⟨a, ha⟩ := key n
  refine ⟨a, IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_)⟩
  have hx := ha x
  rw [hn.smul_top_eq_bot, Submodule.mem_bot, sub_eq_zero] at hx
  simpa using hx.symm

end Lifting

end Representation

variable {A G V : Type*} [CommRing A] [IsLocalRing A] [Monoid G] [AddCommGroup V] [Module A V]
  {ρ : Representation A G V}

/-- **Nakayama's lemma for subrepresentations.** If the reduction of `ρ` to the residue field of
the local ring `A` is irreducible and `V` is finite, a subrepresentation not contained in `𝔪 V` is
all of `V`: its reduction is a nonzero subrepresentation of `κ ⊗_A V`, hence everything. -/
theorem Subrepresentation.eq_top_of_isIrreducible_baseChange [Module.Finite A V]
    (h : (ρ.baseChange (ResidueField A)).IsIrreducible) (W : Subrepresentation ρ)
    (hW : ¬W.toSubmodule ≤ maximalIdeal A • ⊤) : W = ⊤ := by
  have hker : LinearMap.ker (TensorProduct.mk A (ResidueField A) V 1) = maximalIdeal A • ⊤ :=
    LinearMap.ker_tensorProductMk V
  let X : Set (ResidueField A ⊗[A] V) := TensorProduct.mk A (ResidueField A) V 1 '' W.toSubmodule
  have hX : (Submodule.span (ResidueField A) X).restrictScalars A =
      W.toSubmodule.map (TensorProduct.mk A (ResidueField A) V 1) := by
    rw [Submodule.restrictScalars_span A (ResidueField A) residue_surjective, Submodule.span_image,
      Submodule.span_eq]
  -- The reduction of `W` is the span of `X`, a subrepresentation of `κ ⊗_A V`.
  let W' : Subrepresentation (ρ.baseChange (ResidueField A)) :=
    { toSubmodule := Submodule.span (ResidueField A) X
      apply_mem_toSubmodule := fun g ↦ by
        suffices Submodule.span (ResidueField A) X ≤
            (Submodule.span (ResidueField A) X).comap (ρ.baseChange (ResidueField A) g) from
          fun v hv ↦ this hv
        rw [Submodule.span_le]
        rintro _ ⟨w, hw, rfl⟩
        exact Submodule.subset_span ⟨ρ g w, W.apply_mem_toSubmodule g hw, by
          simp [Representation.baseChange_apply]⟩ }
  rcases IsSimpleOrder.eq_bot_or_eq_top W' with h0 | h1
  · refine absurd (fun w hw ↦ ?_) hW
    rw [← hker, LinearMap.mem_ker, TensorProduct.mk_apply]
    have : (1 : ResidueField A) ⊗ₜ[A] w ∈ W'.toSubmodule := Submodule.subset_span ⟨w, hw, rfl⟩
    rwa [h0] at this
  · apply Subrepresentation.toSubmodule_injective
    refine (map_tensorProduct_mk_eq_top (R := A) (N := W.toSubmodule)).mp ?_
    rw [← hX]
    exact congrArg (Submodule.restrictScalars A ∘ Subrepresentation.toSubmodule) h1

namespace Representation

/-- **Schur's lemma modulo the maximal ideal.** If the reduction of `ρ` to the residue field of the
local ring `A` is absolutely irreducible, every intertwining endomorphism of `ρ` agrees with a
scalar modulo `𝔪 V`. Unlike
`Representation.algebraMap_intertwiningMap_surjective_of_isAbsolutelyIrreducible_baseChange`,
this needs no freeness of `V`. -/
theorem IntertwiningMap.exists_sub_smul_mem_of_isAbsolutelyIrreducible_baseChange
    (h : (ρ.baseChange (ResidueField A)).IsAbsolutelyIrreducible) (f : IntertwiningMap ρ ρ) :
    ∃ a : A, ∀ v, f v - a • v ∈ maximalIdeal A • (⊤ : Submodule A V) := by
  have hker : LinearMap.ker (TensorProduct.mk A (ResidueField A) V 1) = maximalIdeal A • ⊤ :=
    LinearMap.ker_tensorProductMk V
  obtain ⟨c, hc⟩ := exists_smul_eq_of_commute_of_span_range_eq_top h.span_range_eq_top
    (f := (f.baseChange (ResidueField A)).toLinearMap)
    fun g ↦ (f.baseChange (ResidueField A)).isIntertwining' g
  obtain ⟨a, rfl⟩ := residue_surjective c
  refine ⟨a, fun v ↦ ?_⟩
  rw [← hker, LinearMap.mem_ker, TensorProduct.mk_apply, tmul_sub, sub_eq_zero]
  simpa [← ResidueField.algebraMap_eq, ← tmul_smul] using
    congr($hc ((1 : ResidueField A) ⊗ₜ[A] v)).symm

variable [Module.Free A V] [Module.Finite A V]

/-- **Residual absolute irreducibility spans the endomorphisms.** If the reduction of `ρ` to the
residue field is absolutely irreducible, then the operators `ρ g` span `End_A(V)` over the local
ring `A` (Nakayama's lemma). -/
theorem span_range_eq_top_of_isAbsolutelyIrreducible_baseChange
    (h : (ρ.baseChange (ResidueField A)).IsAbsolutelyIrreducible) :
    Submodule.span A (Set.range ρ) = ⊤ := by
  -- Reduce to the image in `κ ⊗_A End_A(V)`, which is identified with `End_κ(κ ⊗_A V)`.
  rw [← map_tensorProduct_mk_eq_top, Submodule.map_span, ← Set.range_comp,
    ← Submodule.restrictScalars_span A (ResidueField A) residue_surjective,
    Submodule.restrictScalars_eq_top_iff]
  let e := (LinearMap.isBaseChange_baseChangeHom A (ResidueField A) V V).equiv
  have he : ∀ g, e.symm ((ρ.baseChange (ResidueField A)) g) = 1 ⊗ₜ ρ g := fun g ↦ by
    rw [LinearEquiv.symm_apply_eq, IsBaseChange.equiv_tmul, one_smul, baseChange_apply,
      LinearMap.baseChangeHom_apply]
  have hrange : (TensorProduct.mk A (ResidueField A) (Module.End A V) 1) ∘ ρ =
      e.symm ∘ ρ.baseChange (ResidueField A) := funext fun g ↦ (he g).symm
  have key := Submodule.map_span e.symm.toLinearMap (Set.range (ρ.baseChange (ResidueField A)))
  rw [h.span_range_eq_top, Submodule.map_top, LinearEquiv.range] at key
  rw [hrange, Set.range_comp]
  exact key.symm

/-- **Endomorphisms commuting with a residually absolutely irreducible representation are
scalars.** If the reduction of `ρ` to the residue field of the local ring `A` is absolutely
irreducible, every intertwining endomorphism of `ρ` is multiplication by an element of `A`. -/
theorem algebraMap_intertwiningMap_surjective_of_isAbsolutelyIrreducible_baseChange
    (h : (ρ.baseChange (ResidueField A)).IsAbsolutelyIrreducible) :
    Function.Surjective (algebraMap A (IntertwiningMap ρ ρ)) := by
  intro f
  obtain ⟨a, ha⟩ := exists_smul_eq_of_commute_of_span_range_eq_top
    (span_range_eq_top_of_isAbsolutelyIrreducible_baseChange h) (f := f.toLinearMap)
    fun g ↦ f.isIntertwining' g
  refine ⟨a, IntertwiningMap.ext (LinearMap.ext fun v ↦ ?_)⟩
  simpa using congr($ha v)

end Representation
