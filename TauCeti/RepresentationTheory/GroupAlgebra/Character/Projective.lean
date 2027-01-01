/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.AsModule.Projective.BaseChange
public import TauCeti.RepresentationTheory.BaseChange
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Algebra.Polynomial.Eval.Coeff
import TauCeti.LinearAlgebra.Charpoly.Trace
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import TauCeti.RepresentationTheory.AsModule.Projective
import TauCeti.RepresentationTheory.BaseChange.Charpoly
import TauCeti.RepresentationTheory.BaseChange.Intertwiner
import TauCeti.RepresentationTheory.Charpoly
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Cartan.Injective

/-!
# Projective modules over `O[G]` are determined by their characters

Let `O` be a local ring and `G` a finite group, and let `ρ` and `σ` be representations of `G` on
finitely generated `O`-modules, projective over `O[G]`. This file proves that `ρ` and `σ` are
equivalent as soon as they have the same characteristic polynomials, and, when `O` has no additive
torsion, as soon as they have the same traces. If `K` is a field of characteristic zero with a ring
homomorphism `O → K`, two projective `O[G]`-modules are isomorphic exactly when their characters
over `K` are equal. The main case is that of a discrete valuation ring `O` in its fraction field
`K`.

For lattices that are not projective this fails: over `O = ℤ₂`, the group `C₂` acts on `ℤ₂ ⊕ ℤ₂` by
the swap and by `diag (1, -1)`, with the same character `1 + sgn`, but the two lattices are not
isomorphic.

## Proof

Let `k` be the residue field of `O`. The reductions `k ⊗ ρ` and `k ⊗ σ` are projective over `k[G]`
and have the same characteristic polynomials, so they are equivalent
(`Representation.nonempty_equiv_iff_charpoly_eq_of_projective`, which rests on the nonsingularity of
the Cartan matrix). Since `ρ` is projective, an equivalence `k ⊗ ρ ≃ k ⊗ σ` is the reduction of an
intertwining map `ρ → σ`, which is an equivalence by Nakayama's lemma. Completeness of `O` is not
needed. Equal characters over `K` give equal characteristic polynomials over `K`, hence over `k`,
since the kernel of `O → K` lies in the maximal ideal.

## Main results

* `Representation.nonempty_equiv_baseChange_residueField_iff`: projective representations over `O`
  are equivalent if and only if their reductions are.
* `Representation.nonempty_equiv_iff_charpoly_eq_of_projective_of_isLocalRing`: projective
  representations over `O` are equivalent if and only if they have the same characteristic
  polynomials.
* `Representation.nonempty_equiv_iff_trace_eq_of_projective`: the same for traces, if `O` has no
  additive torsion.
* `Representation.nonempty_equiv_iff_character_baseChange_eq_of_projective`: projective
  representations over `O` are equivalent if and only if their characters over `K` are equal.
* `Representation.nonempty_equiv_baseChange_iff_of_projective`: projective representations over `O`
  are equivalent if and only if their extensions to `K` are.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge University Press (2016),
  Corollary 10.3.3.
* J.-P. Serre, *Linear Representations of Finite Groups*, Springer GTM 42 (1977), §16.1.
-/

public section

open scoped MonoidAlgebra TensorProduct
open IsLocalRing (ResidueField)

namespace Representation

section Monoid

variable {O G V W : Type*} [CommRing O] [IsLocalRing O] [Monoid G]
  [AddCommGroup V] [Module O V] [Module.Finite O V] [AddCommGroup W] [Module O W]
  [Module.Finite O W] (ρ : Representation O G V) (σ : Representation O G W)
  [Module.Projective O[G] ρ.asModule] [Module.Projective O[G] σ.asModule]

omit [Module.Projective O[G] σ.asModule] in
/-- A surjective intertwining map from a projective reduction lifts to a surjective intertwining
map. -/
private theorem exists_surjective_of_surjective_residueField
    (F : IntertwiningMap (baseChange (ResidueField O) ρ) (baseChange (ResidueField O) σ))
    (hF : Function.Surjective F) : ∃ f : IntertwiningMap ρ σ, Function.Surjective f := by
  have : Module.Finite O[G] ρ.asModule := .of_restrictScalars_finite O _ _
  obtain ⟨t, rfl⟩ := (intertwiningMapBaseChangeEquivOfProjective ρ σ).surjective F
  obtain ⟨f, rfl⟩ := TensorProduct.mk_surjective O _ _ IsLocalRing.residue_surjective t
  refine ⟨f, ?_⟩
  rw [TensorProduct.mk_apply, intertwiningMapBaseChangeEquivOfProjective_tmul, one_smul] at hF
  have hrange : (LinearMap.range f.toLinearMap).map
      (TensorProduct.mk O (ResidueField O) W 1) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun y ↦ ?_
    obtain ⟨x, rfl⟩ := hF y
    obtain ⟨v, rfl⟩ := TensorProduct.mk_surjective O _ _ IsLocalRing.residue_surjective x
    exact ⟨f v, ⟨v, rfl⟩, by simp⟩
  exact LinearMap.range_eq_top.mp (IsLocalRing.map_tensorProduct_mk_eq_top.mp hrange)

/-- **Projective representations are determined by their reductions.** Over a local ring `O`, two
representations on finitely generated modules that are projective over `O[G]` are equivalent if and
only if their reductions to the residue field are. -/
theorem nonempty_equiv_baseChange_residueField_iff :
    Nonempty ((baseChange (ResidueField O) ρ).Equiv (baseChange (ResidueField O) σ)) ↔
      Nonempty (ρ.Equiv σ) := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨e⟩ ↦ ⟨e.baseChange (ResidueField O)⟩⟩
  obtain ⟨f, hf⟩ := exists_surjective_of_surjective_residueField ρ σ e.toIntertwiningMap
    e.surjective
  obtain ⟨g, hg⟩ := exists_surjective_of_surjective_residueField σ ρ e.symm.toIntertwiningMap
    e.symm.surjective
  have hgf : Function.Injective (g.toLinearMap ∘ₗ f.toLinearMap) :=
    OrzechProperty.injective_of_surjective_endomorphism _ (hg.comp hf)
  exact ⟨f.ofBijective ⟨Function.Injective.of_comp hgf, hf⟩⟩

end Monoid

section Group

universe u

variable {O G : Type u} [CommRing O] [IsLocalRing O] {V W : Type*} [Group G] [Finite G]
  [AddCommGroup V] [Module O V] [Module.Finite O V] [AddCommGroup W] [Module O W]
  [Module.Finite O W] (ρ : Representation O G V) (σ : Representation O G W)
  [Module.Projective O[G] ρ.asModule] [Module.Projective O[G] σ.asModule]

/-- **Projective representations over a local ring are determined by their characteristic
polynomials.** The modules are automatically free over the local ring, by
`Representation.free_of_projective_asModule`; freeness is assumed so that characteristic polynomials
make sense. -/
theorem nonempty_equiv_iff_charpoly_eq_of_projective_of_isLocalRing [Module.Free O V]
    [Module.Free O W] : Nonempty (ρ.Equiv σ) ↔ ∀ g, (ρ g).charpoly = (σ g).charpoly := by
  refine ⟨fun ⟨e⟩ ↦ e.charpoly_apply_eq, fun h ↦ ?_⟩
  rw [← nonempty_equiv_baseChange_residueField_iff, nonempty_equiv_iff_charpoly_eq_of_projective]
  exact fun g ↦ by rw [charpoly_baseChange_apply, charpoly_baseChange_apply, h]

/-- **Projective representations over a local ring without additive torsion are determined by their
traces.** -/
theorem nonempty_equiv_iff_trace_eq_of_projective [IsAddTorsionFree O] :
    Nonempty (ρ.Equiv σ) ↔
      ∀ g, LinearMap.trace O V (ρ g) = LinearMap.trace O W (σ g) := by
  have := ρ.free_of_projective_asModule
  have := σ.free_of_projective_asModule
  rw [nonempty_equiv_iff_charpoly_eq_of_projective_of_isLocalRing]
  refine ⟨fun h g ↦ LinearMap.trace_eq_of_charpoly_eq (h g), fun h g ↦
    LinearMap.charpoly_eq_of_trace_pow_eq ?_ fun j _ _ ↦ ?_⟩
  · have : CharZero O := ⟨fun m n hmn ↦ IsAddTorsionFree.nsmul_left_injective
      (one_ne_zero (α := O)) (by simpa using hmn)⟩
    have := h 1
    rwa [map_one ρ, map_one σ, LinearMap.trace_one, LinearMap.trace_one, Nat.cast_inj] at this
  · rw [← map_pow, ← map_pow, h]

variable (K : Type*) [Field K] [CharZero K] [Algebra O K]

/-- **Projective `O[G]`-modules are determined by their characters** (Webb, Corollary 10.3.3). Let
`O` be a local ring, `K` a field of characteristic zero that is an `O`-algebra, for instance the
fraction field of a discrete valuation ring of characteristic zero, and `G` a finite group. Two
representations of `G` on finitely generated `O`-modules, projective over `O[G]`, are equivalent if
and only if their scalar extensions to `K` have the same character. -/
theorem nonempty_equiv_iff_character_baseChange_eq_of_projective :
    Nonempty (ρ.Equiv σ) ↔ (baseChange K ρ).character = (baseChange K σ).character := by
  refine ⟨fun ⟨e⟩ ↦ char_iso (e.baseChange K), fun h ↦ ?_⟩
  have := ρ.free_of_projective_asModule
  have := σ.free_of_projective_asModule
  rw [← nonempty_equiv_baseChange_residueField_iff, nonempty_equiv_iff_charpoly_eq_of_projective]
  intro g
  have hK : (baseChange K ρ g).charpoly = (baseChange K σ g).charpoly := by
    refine LinearMap.charpoly_eq_of_trace_pow_eq ?_ fun j _ _ ↦ ?_
    · have h1 := congrFun h 1
      rwa [char_one, char_one, Nat.cast_inj] at h1
    · rw [← map_pow, ← map_pow]
      exact congrFun h (g ^ j)
  rw [charpoly_baseChange_apply, charpoly_baseChange_apply] at hK ⊢
  ext i
  have hi := congrArg (fun P : Polynomial K ↦ P.coeff i) hK
  simp only [Polynomial.coeff_map] at hi ⊢
  -- The kernel of `O → K` lies in the maximal ideal.
  rw [← sub_eq_zero, ← map_sub] at hi ⊢
  exact (IsLocalRing.residue_eq_zero_iff _).mpr
    (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top (algebraMap O K)) hi)

/-- **Projective `O[G]`-modules are determined by their extensions to `K`.** In the setting of
`Representation.nonempty_equiv_iff_character_baseChange_eq_of_projective`, two projective
representations over `O` are equivalent if and only if their scalar extensions to `K` are. -/
theorem nonempty_equiv_baseChange_iff_of_projective :
    Nonempty ((baseChange K ρ).Equiv (baseChange K σ)) ↔ Nonempty (ρ.Equiv σ) :=
  ⟨fun ⟨e⟩ ↦ (nonempty_equiv_iff_character_baseChange_eq_of_projective ρ σ K).mpr (char_iso e),
    fun ⟨e⟩ ↦ ⟨e.baseChange K⟩⟩

end Group

end Representation
