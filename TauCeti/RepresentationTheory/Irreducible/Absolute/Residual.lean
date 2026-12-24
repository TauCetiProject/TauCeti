/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Irreducible.Absolute
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import TauCeti.LinearAlgebra.TensorProduct.Hom
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.Irreducible.Absolute.Independence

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
`algebraMap A (IntertwiningMap ρ ρ)` as a hypothesis. The same argument applies to finitely many
residually absolutely irreducible representations on free modules (necessarily of finite rank)
whose reductions are pairwise inequivalent: Jacobson density over `κ` and Nakayama's lemma show
that `A[G]` maps onto the product of their endomorphism algebras.

The remaining results drop freeness. The reduction still controls `V` modulo `𝔪 V`. If
`κ ⊗_A V` is irreducible and `V` is finite, a subrepresentation not contained in `𝔪 V` reduces to
a nonzero subrepresentation, so it is all of `V` by Nakayama's lemma. If `κ ⊗_A V` is absolutely
irreducible, every endomorphism of `V` commuting with `ρ` agrees with a scalar modulo `𝔪 V`.

## Main results

* `Subrepresentation.eq_top_of_isIrreducible_baseChange`: a subrepresentation of a finite module
  with irreducible reduction is everything unless it lies in `𝔪 V`.
* `Representation.IntertwiningMap.exists_sub_smul_mem_of_isAbsolutelyIrreducible_baseChange`: an
  endomorphism commuting with a representation with absolutely irreducible reduction is a scalar
  modulo `𝔪 V`.
* `Representation.span_range_eq_top_of_isAbsolutelyIrreducible_baseChange`: the image of a
  residually absolutely irreducible representation spans the endomorphisms.
* `Representation.algebraMap_intertwiningMap_surjective_of_isAbsolutelyIrreducible_baseChange`:
  every endomorphism commuting with a residually absolutely irreducible representation is a
  scalar.
* `Representation.exists_forall_asAlgebraHom_eq_of_isAbsolutelyIrreducible_baseChange`: `A[G]`
  maps onto `∏ i, End_A(W i)` for residually absolutely irreducible representations on free
  modules with pairwise inequivalent reductions.

## References

* C. Skinner, E. Urban, *The Iwasawa main conjectures for GL₂*, Invent. Math. 195 (2014), §4.2.2
  and §4.2.3(3).
* G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group, and
  pseudorepresentations over arbitrary rings*, arXiv:0809.0415v2, proof of Theorem 2.22, p. 34.
-/

public section

open IsLocalRing TensorProduct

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
    rwa [h0, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at this
  · have h1' : W'.toSubmodule = ⊤ := by rw [h1, Subrepresentation.toSubmodule_top]
    rw [← Subrepresentation.toSubmodule_injective.eq_iff, Subrepresentation.toSubmodule_top,
      ← map_tensorProduct_mk_eq_top, ← hX, show Submodule.span (ResidueField A) X = ⊤ from h1',
      Submodule.restrictScalars_top]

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

open scoped MonoidAlgebra in
/-- The `i`-th coordinate of the lift of `MonoidHom.pi σ` is the action of `R[G]` through `σ i`. -/
private theorem lift_pi_apply {R ι : Type*} [CommRing R] {U : ι → Type*}
    [∀ i, AddCommGroup (U i)] [∀ i, Module R (U i)] (σ : ∀ i, Representation R G (U i)) (a : R[G])
    (i : ι) :
    MonoidAlgebra.lift R (∀ i, Module.End R (U i)) G (MonoidHom.pi σ) a i =
      (σ i).asAlgebraHom a := by
  induction a using MonoidAlgebra.induction_on with
  | of g => simp
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | smul r x hx => simp only [map_smul, Pi.smul_apply, hx]

open scoped MonoidAlgebra in
/-- **Jacobson density for residually absolutely irreducible representations.** Let `ρ i` be
finitely many representations of a monoid `G` on free modules over a local ring `A`, whose
reductions to the residue field are absolutely irreducible and pairwise inequivalent. Then the
monoid algebra `A[G]` maps onto `∏ i, End_A(W i)`: every family of endomorphisms is the action of
one element of `A[G]`. -/
theorem exists_forall_asAlgebraHom_eq_of_isAbsolutelyIrreducible_baseChange {ι : Type*}
    [Finite ι] {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module A (W i)]
    [∀ i, Module.Free A (W i)] (ρ : ∀ i, Representation A G (W i))
    (hρ : ∀ i, ((ρ i).baseChange (ResidueField A)).IsAbsolutelyIrreducible)
    (h : Pairwise fun i j ↦
      IsEmpty (((ρ i).baseChange (ResidueField A)).Equiv ((ρ j).baseChange (ResidueField A))))
    (f : ∀ i, Module.End A (W i)) :
    ∃ a : A[G], ∀ i, (ρ i).asAlgebraHom a = f i := by
  -- Each `W i` has finite rank, since a basis of `W i` gives one of `κ ⊗_A W i`.
  have (i : ι) : Module.Finite A (W i) := by
    have := (hρ i).finiteDimensional
    have := Module.Finite.finite_basis
      (Algebra.TensorProduct.basis (ResidueField A) (Module.Free.chooseBasis A (W i)))
    exact Module.Finite.of_basis (Module.Free.chooseBasis A (W i))
  suffices hspan : Submodule.span A (Set.range (MonoidHom.pi ρ)) = ⊤ by
    have hf : f ∈ Subalgebra.toSubmodule
        (MonoidAlgebra.lift A (∀ i, Module.End A (W i)) G (MonoidHom.pi ρ)).range := by
      rw [MonoidAlgebra.toSubmodule_range_lift, hspan]
      exact Submodule.mem_top
    obtain ⟨a, ha⟩ := hf
    exact ⟨a, fun i ↦ (lift_pi_apply ρ a i).symm.trans congr($ha i)⟩
  -- Over the residue field, the reductions of the `ρ i` span `∏ i, End(κ ⊗_A W i)`.
  have hspanκ : Submodule.span (ResidueField A)
      (Set.range (MonoidHom.pi fun i ↦ (ρ i).baseChange (ResidueField A))) = ⊤ := by
    rw [← MonoidAlgebra.toSubmodule_range_lift, Algebra.toSubmodule_eq_top, AlgHom.range_eq_top]
    intro T
    obtain ⟨a, ha⟩ := exists_forall_asAlgebraHom_eq_of_isAbsolutelyIrreducible _ hρ h T
    exact ⟨a, funext fun i ↦ (lift_pi_apply _ a i).trans (ha i)⟩
  -- Nakayama's lemma lifts this to `A`, through `κ ⊗_A ∏ i, End_A(W i) ≃ ∏ i, End(κ ⊗_A W i)`.
  rw [← map_tensorProduct_mk_eq_top, Submodule.map_span, ← Set.range_comp,
    ← Submodule.restrictScalars_span A (ResidueField A) residue_surjective,
    Submodule.restrictScalars_eq_top_iff]
  let e := (IsBaseChange.pi _ fun i ↦
    LinearMap.isBaseChange_baseChangeHom A (ResidueField A) (W i) (W i)).equiv
  have hrange : TensorProduct.mk A (ResidueField A) (∀ i, Module.End A (W i)) 1 ∘
      MonoidHom.pi ρ = e.symm ∘ MonoidHom.pi fun i ↦ (ρ i).baseChange (ResidueField A) := by
    funext g
    rw [Function.comp_apply, Function.comp_apply, eq_comm, LinearEquiv.symm_apply_eq]
    ext i : 1
    simp [e, IsBaseChange.equiv_tmul, baseChange_apply]
  have key := Submodule.map_span e.symm.toLinearMap
    (Set.range (MonoidHom.pi fun i ↦ (ρ i).baseChange (ResidueField A)))
  rw [hspanκ, Submodule.map_top, LinearEquiv.range] at key
  rw [hrange, Set.range_comp]
  exact key.symm

end Representation
