/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.BaseChange.Along
public import TauCeti.RepresentationTheory.Smooth.Admissible
import Mathlib.RingTheory.Finiteness.Descent

/-!
# Change of coefficients for smooth representations

Let `A → B` be a homomorphism of commutative rings and `ρ` a representation of a topological group
`G` on an `A`-module `V`. The base change `B ⊗_A V` (`Representation.baseChange`) of a smooth
representation is smooth: the stabilizer of `b ⊗ v` contains the open stabilizer of `v`.

For a compact group `G` and `B` flat over `A`, the comparison map `B ⊗_A V^G → (B ⊗_A V)^G`
(`Representation.invariantsBaseChangeMap`) of a smooth representation is bijective, and hence so is
the map `B ⊗_A V^U → (B ⊗_A V)^U` for a compact subgroup `U` of any topological group. Injectivity
is flatness alone. For surjectivity, an invariant vector of `B ⊗_A V` is a finite sum `∑ bₖ ⊗ vₖ`,
and the `vₖ` are fixed by an open subgroup `W`, which has finite index in the compact group `G`. A
vector of `V^W` is invariant as soon as it is fixed by representatives of the finitely many cosets
of `W`, and flat base change preserves vectors cut out by finitely many elements
(`Representation.mem_range_lTensor_subtype_of_finite`). Consequently flat base change preserves
admissibility.

If `B` is faithfully flat over `A`, for instance for an extension of fields, then `B ⊗_A V` is
smooth, respectively admissible, exactly when `V` is.

## Main results

* `Representation.stabilizer_le_stabilizer_baseChange_tmul`: the stabilizer of `b ⊗ v` contains
  the stabilizer of `v`.
* `Representation.isSmooth_baseChange`: base change preserves smoothness.
* `Representation.isSmooth_restrictScalars`: restriction of scalars preserves smoothness.
* `Representation.exists_isOpen_mem_range_lTensor_invariants`: every vector of `M ⊗_A V` comes from
  the invariants of an open subgroup.
* `Representation.invariantsBaseChangeMap_bijective_of_compactSpace`: for a compact group `G` and
  flat `B`, `B ⊗_A V^G → (B ⊗_A V)^G` is bijective.
* `Representation.invariantsBaseChangeMap_comp_subtype_bijective_of_isCompact`: for a compact
  subgroup `U` and flat `B`, `B ⊗_A V^U → (B ⊗_A V)^U` is bijective.
* `Representation.isAdmissible_baseChange`: flat base change preserves admissibility.
* `Representation.isSmooth_baseChange_iff`, `Representation.isAdmissible_baseChange_iff`:
  faithfully flat base change preserves and reflects smoothness and admissibility;
  `Representation.isSmooth_baseChangeAlong_iff` and
  `Representation.isAdmissible_baseChangeAlong_iff` are the forms for a homomorphism from a field to
  a nontrivial commutative ring.
-/

public section

open TensorProduct

namespace Representation

/-! ### Smoothness of the base change -/

section Smooth

variable {A B G V : Type*} [CommSemiring A] [Semiring B] [Algebra A B] [Group G]
  [AddCommMonoid V] [Module A V] {ρ : Representation A G V}

/-- The stabilizer of `b ⊗ v` in the base change contains the stabilizer of `v`. -/
theorem stabilizer_le_stabilizer_baseChange_tmul (b : B) (v : V) :
    ρ.stabilizer v ≤ (baseChange B ρ).stabilizer (b ⊗ₜ[A] v) := fun g hg ↦ by
  rw [mem_stabilizer, baseChange_apply, LinearMap.baseChange_tmul, mem_stabilizer.1 hg]

variable [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- **Base change preserves smoothness.** -/
instance isSmooth_baseChange [IsSmooth ρ] : IsSmooth (baseChange B ρ) := by
  rw [isSmooth_iff_forall_mem_smoothVectors]
  intro x
  induction x with
  | add x y hx hy => exact (baseChange B ρ).smoothVectors.toSubmodule.add_mem hx hy
  | tmul b v =>
    exact mem_smoothVectors_iff.2 (Subgroup.isOpen_mono
      (stabilizer_le_stabilizer_baseChange_tmul b v) (IsSmooth.isOpen_stabilizer v))

/-- Restriction of scalars preserves smoothness: the operators do not change. -/
instance isSmooth_restrictScalars {W : Type*} [AddCommMonoid W] [Module A W] [Module B W]
    [LinearMap.CompatibleSMul W W A B] {σ : Representation B G W} [IsSmooth σ] :
    IsSmooth (σ.restrictScalars A) := by
  refine ⟨fun w ↦ ?_⟩
  have h : (σ.restrictScalars A).stabilizer w = σ.stabilizer w := by
    ext
    simp [mem_stabilizer]
  exact h ▸ IsSmooth.isOpen_stabilizer w

end Smooth

/-! ### Invariants of a compact subgroup -/

section Invariants

variable {A G V : Type*} [CommRing A] [Group G] [AddCommGroup V] [Module A V]
  {ρ : Representation A G V}

/-- **Every vector of `M ⊗_A V` comes from the invariants of an open subgroup**, when `V` is
smooth: a finite sum `∑ mₖ ⊗ vₖ` lies in `M ⊗_A V^W` for `W` the intersection of the stabilizers of
the `vₖ`. -/
theorem exists_isOpen_mem_range_lTensor_invariants {M : Type*} [AddCommMonoid M] [Module A M]
    [TopologicalSpace G] [IsSmooth ρ] (x : M ⊗[A] V) :
    ∃ W : Subgroup G, IsOpen (W : Set G) ∧
      x ∈ LinearMap.range ((invariants (ρ.comp W.subtype)).subtype.lTensor M) := by
  classical
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset x
  refine ⟨⨅ p ∈ S, ρ.stabilizer p.2, ?_, ?_⟩
  · simp only [Subgroup.coe_iInf]
    exact isOpen_biInter_finset fun p _ ↦ IsSmooth.isOpen_stabilizer p.2
  · refine Submodule.sum_mem _ fun p hp ↦ ⟨p.1 ⊗ₜ ⟨p.2, fun w ↦ ?_⟩, rfl⟩
    have hw := w.property
    simp only [Subgroup.mem_iInf] at hw
    simpa using mem_stabilizer.1 (hw p hp)

variable {B : Type*} [CommRing B] [Algebra A B] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [Module.Flat A B] [IsSmooth ρ]

/-- For a compact group `G` and `B` flat over `A`, the comparison map `B ⊗_A V^G → (B ⊗_A V)^G` of
a smooth representation is surjective. -/
theorem invariantsBaseChangeMap_surjective_of_compactSpace [CompactSpace G] :
    Function.Surjective (invariantsBaseChangeMap (A := B) ρ) := by
  intro x
  obtain ⟨W, hW, hx⟩ := exists_isOpen_mem_range_lTensor_invariants (ρ := ρ) (x : B ⊗[A] V)
  have := Subgroup.quotient_finite_of_isOpen W hW
  -- A vector fixed by `W` and by representatives of the finitely many cosets of `W` is invariant.
  obtain ⟨y, hy⟩ := ρ.mem_range_lTensor_subtype_of_finite (P := ρ.invariants)
    (Set.finite_range (Quotient.out : G ⧸ W → G)) (fun v hv h ↦ (mem_invariants _ _).2 fun g ↦ by
      obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul W g
      have hg : ρ (g * w) v = v := hw ▸ h _ ⟨(g : G ⧸ W), rfl⟩
      have hwv : ρ w v = v := by simpa using (mem_invariants _ _).1 hv w
      rwa [map_mul, mul_apply_eq_comp, hwv] at hg)
    hx fun t _ ↦ (mem_invariants _ _).1 x.property t
  exact ⟨y, Subtype.ext ((ρ.coe_invariantsBaseChangeMap y).trans hy)⟩

/-- **Flat change of coefficients commutes with the invariants of a compact group.** For a smooth
representation `V` of a compact group `G` and `B` flat over `A`, the comparison map
`B ⊗_A V^G → (B ⊗_A V)^G` is bijective. -/
theorem invariantsBaseChangeMap_bijective_of_compactSpace [CompactSpace G] :
    Function.Bijective (invariantsBaseChangeMap (A := B) ρ) :=
  ⟨invariantsBaseChangeMap_injective _, invariantsBaseChangeMap_surjective_of_compactSpace⟩

variable {U : Subgroup G}

/-- For a compact subgroup `U` and `B` flat over `A`, the comparison map
`B ⊗_A V^U → (B ⊗_A V)^U` of a smooth representation is surjective. -/
theorem invariantsBaseChangeMap_comp_subtype_surjective_of_isCompact (hU : IsCompact (U : Set G)) :
    Function.Surjective (invariantsBaseChangeMap (A := B) (ρ.comp U.subtype)) :=
  have : CompactSpace U := isCompact_iff_compactSpace.mp hU
  have : SeparatelyContinuousMul U := U.toSubmonoid.separatelyContinuousMul
  invariantsBaseChangeMap_surjective_of_compactSpace

/-- **Flat change of coefficients commutes with the invariants of a compact subgroup.** For a
smooth representation `V`, a compact subgroup `U` and `B` flat over `A`, the comparison map
`B ⊗_A V^U → (B ⊗_A V)^U` is bijective. -/
theorem invariantsBaseChangeMap_comp_subtype_bijective_of_isCompact (hU : IsCompact (U : Set G)) :
    Function.Bijective (invariantsBaseChangeMap (A := B) (ρ.comp U.subtype)) :=
  ⟨invariantsBaseChangeMap_injective _,
    invariantsBaseChangeMap_comp_subtype_surjective_of_isCompact hU⟩

end Invariants

/-! ### Admissibility of the base change -/

section Admissible

variable {A B G V : Type*} [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B] [Group G]
  [TopologicalSpace G] [SeparatelyContinuousMul G] [AddCommGroup V] [Module A V]
  {ρ : Representation A G V}

/-- **Flat scalar extension preserves admissibility.** -/
instance isAdmissible_baseChange [IsAdmissible ρ] : IsAdmissible (baseChange B ρ) where
  finite_invariants U hU := by
    rw [← baseChange_comp]
    have := IsAdmissible.finite_invariants (ρ := ρ) U hU
    exact Module.Finite.of_surjective _
      (invariantsBaseChangeMap_comp_subtype_surjective_of_isCompact (B := B) (ρ := ρ) hU)

end Admissible

/-! ### Faithfully flat base change -/

section FaithfullyFlat

variable {A : Type*} (B : Type*) {G V : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [Module.FaithfullyFlat A B] [Group G] [AddCommGroup V] [Module A V] [TopologicalSpace G]
  [SeparatelyContinuousMul G]

/-- **Faithfully flat base change preserves and reflects smoothness.** -/
@[simp]
theorem isSmooth_baseChange_iff (ρ : Representation A G V) :
    IsSmooth (ρ.baseChange B) ↔ IsSmooth ρ := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  -- The map `v ↦ 1 ⊗ v` is injective and equivariant.
  let f : ρ.IntertwiningMap ((ρ.baseChange B).restrictScalars A) :=
    ⟨TensorProduct.mk A B V 1, fun g ↦ by ext v; simp⟩
  exact IsSmooth.of_injective f (Module.FaithfullyFlat.tensorProduct_mk_injective V)

/-- **Faithfully flat base change preserves and reflects admissibility.** -/
@[simp]
theorem isAdmissible_baseChange_iff (ρ : Representation A G V) :
    IsAdmissible (ρ.baseChange B) ↔ IsAdmissible ρ := by
  rw [isAdmissible_iff, isAdmissible_iff, isSmooth_baseChange_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun U hU ↦ ?_
  have e := LinearEquiv.ofBijective _
    (invariantsBaseChangeMap_comp_subtype_bijective_of_isCompact (ρ := ρ) (B := B) hU)
  rw [← baseChange_comp, ← Module.Finite.equiv_iff e]
  exact ⟨fun _ ↦ .of_finite_tensorProduct_of_faithfullyFlat B, fun _ ↦ inferInstance⟩

/-- Extension of scalars along a homomorphism from a field to a nontrivial commutative ring
preserves and reflects smoothness. -/
@[simp]
theorem isSmooth_baseChangeAlong_iff {k L W : Type*} [Field k] [CommRing L] [Nontrivial L]
    [AddCommGroup W] [Module k W] (φ : k →+* L) (ρ : Representation k G W) :
    IsSmooth (ρ.baseChangeAlong φ) ↔ IsSmooth ρ :=
  -- The structure homomorphism of the `k`-algebra `L` is `φ` by definition.
  letI := φ.toAlgebra
  (ρ.baseChangeEquivBaseChangeAlongAlgebraMap (B := L)).isSmooth_iff.symm.trans
    (isSmooth_baseChange_iff L ρ)

/-- Extension of scalars along a homomorphism from a field to a nontrivial commutative ring
preserves and reflects admissibility. -/
@[simp]
theorem isAdmissible_baseChangeAlong_iff {k L W : Type*} [Field k] [CommRing L] [Nontrivial L]
    [AddCommGroup W] [Module k W] (φ : k →+* L) (ρ : Representation k G W) :
    IsAdmissible (ρ.baseChangeAlong φ) ↔ IsAdmissible ρ :=
  -- The structure homomorphism of the `k`-algebra `L` is `φ` by definition.
  letI := φ.toAlgebra
  (ρ.baseChangeEquivBaseChangeAlongAlgebraMap (B := L)).isAdmissible_iff.symm.trans
    (isAdmissible_baseChange_iff L ρ)

end FaithfullyFlat

end Representation
