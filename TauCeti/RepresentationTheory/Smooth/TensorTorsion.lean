/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.RepresentationTheory.QuotSMulTop
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.TorsionBy
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import TauCeti.LinearAlgebra.TensorProduct.Torsion
import TauCeti.RingTheory.Flat.Hom.Torsion

/-!
# Tensor products of a representation with a torsion coefficient module

Let `ρ` be a representation of a topological group `G` on an `A`-module `V`, let `I` be an ideal of
`A` and let `N` be an `A`-module on which `G` acts trivially. This file studies the
representation `ρ ⊗ N` (`Representation.tprod ρ (Representation.trivial A G N)`) when `N` is
`I`-power torsion. These representations are the reductions of the completed tensor products of
an `I`-adically admissible representation with a coefficient module.

* If every reduction `V ⧸ Iⁿ V` is smooth and every element of `N` is killed by a power of `I`,
  then `ρ ⊗ N` is smooth (`Representation.isSmooth_tprod_trivial_of_primaryComponent_eq_top`).
  Indeed `v ⊗ y` only depends on the class of `v` modulo `Iⁿ V` when `Iⁿ` kills `y`.
* If `V ⧸ I V` is admissible and `W` is a finite free module over `A ⧸ I`, then `ρ ⊗ W` is
  admissible (`Representation.isAdmissible_tprod_trivial`), being a finite direct sum of copies
  of `V ⧸ I V`.
* If moreover `V` is flat, `I` is a maximal ideal and `A` is noetherian, the vectors of `ρ ⊗ N`
  killed by `I` form an admissible representation of `G` over the residue field `A ⧸ I` as soon as
  `N[I]` is finitely generated (`Representation.isAdmissible_torsionByIdeal_tprod_trivial`). By
  flatness they are the vectors of `ρ ⊗ N[I]` (`LinearMap.range_lTensor_subtype_torsionBySet`).

## References

* M. Emerton, *Local-global compatibility in the p-adic Langlands programme for GL₂/ℚ*,
  draft of 23 March 2011, proof of Lemma 3.1.16.
-/

public section

open Submodule TauCeti

open scoped TensorProduct

namespace Representation

variable {A G V N : Type*} [CommRing A] [Group G] [TopologicalSpace G] [AddCommGroup V]
  [Module A V] [AddCommGroup N] [Module A N]

/-- **Tensoring with an `I`-power torsion module preserves smoothness.** If every reduction
`V ⧸ Iⁿ V` of `ρ` is smooth and every element of `N` is killed by a power of `I`, then `ρ ⊗ N`, with
`G` acting trivially on `N`, is smooth. -/
theorem isSmooth_tprod_trivial_of_primaryComponent_eq_top [SeparatelyContinuousMul G]
    (ρ : Representation A G V) (I : Ideal A) (hρ : ∀ n : ℕ, IsSmooth (ρ.quotientSMulTop (I ^ n)))
    (hN : I.primaryComponent N = ⊤) : IsSmooth (ρ.tprod (trivial A G N)) := by
  refine ⟨fun t ↦ ?_⟩
  induction t with
  | tmul v y =>
    obtain ⟨n, hn⟩ := (I.primaryComponent_mem N y).1 (hN ▸ mem_top)
    -- The stabilizer of `v ⊗ y` contains that of the class of `v` modulo `Iⁿ V`.
    refine Subgroup.isOpen_mono (fun g hg ↦ ?_)
      ((hρ n).isOpen_stabilizer (Submodule.Quotient.mk v : V ⧸ (I ^ n • ⊤ : Submodule A V)))
    rw [mem_stabilizer, quotientSMulTop_apply_mk, Submodule.Quotient.eq] at hg
    rw [mem_stabilizer, tprod_apply, TensorProduct.map_tmul, trivial_apply, ← sub_eq_zero,
      ← TensorProduct.sub_tmul]
    exact tmul_eq_zero_of_mem_smul_top_of_mem_torsionBySet hg hn
  | add s t hs ht => exact Subgroup.isOpen_mono (le_stabilizer_add _ s t) (hs.inter ht)

/-- **Tensoring with a finite free module over `A ⧸ I` preserves admissibility of the reduction.**
If `V ⧸ I V` is admissible and `W` is a finite free module over `A ⧸ I`, then `ρ ⊗ W`, with `G`
acting trivially on `W`, is admissible: it is a finite direct sum of copies of `V ⧸ I V`. -/
theorem isAdmissible_tprod_trivial (ρ : Representation A G V) (I : Ideal A)
    [IsAdmissible (ρ.quotientSMulTop I)] (W : Type*) [AddCommGroup W] [Module A W]
    [Module (A ⧸ I) W] [IsScalarTower A (A ⧸ I) W] [Module.Free (A ⧸ I) W]
    [Module.Finite (A ⧸ I) W] : IsAdmissible (ρ.tprod (trivial A G W)) := by
  let b := Module.Free.chooseBasis (A ⧸ I) W
  -- A basis of `W` identifies `V ⊗ W` with a finite product of copies of `V ⧸ I V`.
  let e : V ⊗[A] W ≃ₗ[A] (Module.Free.ChooseBasisIndex (A ⧸ I) W → V ⧸ (I • ⊤ : Submodule A V)) :=
    (b.equivFun.restrictScalars A).lTensor V ≪≫ₗ TensorProduct.piRight A A V _ ≪≫ₗ
      LinearEquiv.piCongrRight fun _ ↦ TensorProduct.tensorQuotEquivQuotSMul V I
  have he (v : V) (w : W) (i : Module.Free.ChooseBasisIndex (A ⧸ I) W) (a : A)
      (ha : Ideal.Quotient.mk I a = b.repr w i) :
      e (v ⊗ₜ w) i = Submodule.Quotient.mk (a • v) := by
    simp [e, ← ha, TensorProduct.tensorQuotEquivQuotSMul_tmul_mk]
  let E : (ρ.tprod (trivial A G W)).Equiv (pi fun _ ↦ ρ.quotientSMulTop I) :=
    .mk e fun g ↦ TensorProduct.ext' fun v w ↦ funext fun i ↦ by
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (b.repr w i)
      simp only [LinearMap.comp_apply, tprod_apply, TensorProduct.map_tmul, trivial_apply,
        LinearEquiv.coe_toLinearMap, pi_apply, he _ _ _ _ ha, quotientSMulTop_apply_mk, map_smul]
  exact (E.isAdmissible_iff).2 inferInstance

/-- **Admissibility of the `I`-torsion of a flat tensor product.** Let `I` be a finitely generated
maximal ideal of `A` and `ρ` a representation on a flat `A`-module `V` whose reduction `V ⧸ I V` is
admissible. If the elements of `N` killed by `I` form a finitely generated module, then the vectors
of `ρ ⊗ N` killed by `I` form an admissible representation over the residue field `A ⧸ I`. -/
theorem isAdmissible_torsionByIdeal_tprod_trivial (ρ : Representation A G V) [Module.Flat A V]
    {I : Ideal A} [I.IsMaximal] (hI : I.FG) [IsAdmissible (ρ.quotientSMulTop I)]
    [Module.Finite A (torsionBySet A N I)] :
    IsAdmissible ((ρ.tprod (trivial A G N)).torsionByIdeal I) := by
  let := Ideal.Quotient.field I
  have : Module.Finite (A ⧸ I) (torsionBySet A N I) :=
    Module.Finite.of_restrictScalars_finite A _ _
  have := isAdmissible_tprod_trivial ρ I (torsionBySet A N I)
  -- The ideal `I` kills `V ⊗ N[I]`.
  have hann : I ≤ Module.annihilator A (V ⊗[A] torsionBySet A N I) := fun a ha ↦
    Module.mem_annihilator.2 (isTorsionBy_tensorProduct_right fun y ↦
      Subtype.ext ((mem_torsionBySet_iff _ _).1 y.property ⟨a, ha⟩))
  rw [← isAdmissible_torsionByIdeal_iff I hann] at this
  -- By flatness the inclusion `V ⊗ N[I] → V ⊗ N` identifies the `I`-torsion of both sides.
  let f : (ρ.tprod (trivial A G (torsionBySet A N I))).IntertwiningMap
      (ρ.tprod (trivial A G N)) :=
    ⟨(torsionBySet A N I).subtype.lTensor V, fun g ↦ TensorProduct.ext' fun v y ↦ by simp⟩
  have hf : Function.Bijective (f.torsionByIdeal I) := by
    refine ⟨fun s t hst ↦ Subtype.ext (Module.Flat.lTensor_preserves_injective_linearMap _
      (torsionBySet A N I).injective_subtype ?_), fun z ↦ ?_⟩
    · simpa [f] using congrArg Subtype.val hst
    obtain ⟨t, ht⟩ := (LinearMap.range_lTensor_subtype_torsionBySet V N hI).ge z.property
    refine ⟨⟨t, (torsionBySet_eq_top_of_subset_annihilator hann).ge mem_top⟩, Subtype.ext ?_⟩
    simpa [f] using ht
  exact ((f.torsionByIdeal I).ofBijective hf).isAdmissible_iff.1 this

end Representation
