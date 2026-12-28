/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import TauCeti.RingTheory.TensorProduct.PartitionQuotient
import Mathlib.LinearAlgebra.Quotient.Pi
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import TauCeti.Algebra.Algebra.Pi
import TauCeti.Algebra.Module.Submodule.Pi
import TauCeti.RingTheory.TensorProduct.PartitionQuotient.Monogenic

/-!
# Partition quotients of a finite product of algebras

Let `B = Π i, B i` be a finite product of `A`-algebras and let `C` be an `A`-algebra that is a
domain. Every embedding `B →ₐ[A] C` factors through exactly one projection `B → B i`
(`AlgHom.sigmaEquivPi`), so the embeddings of `B` are the disjoint union of those of the factors,
and a set `Υ` of embeddings of `B` restricts to the set
`Υ_i = {ψ : B i →ₐ[A] C | ψ ∘ pr_i ∈ Υ}` on each factor. Under the identification
`C ⊗[A] Π i, B i ≃ Π i, C ⊗[A] B i` (`TensorProduct.piRight`), the partition kernel of `Υ` is
the product of the partition kernels of the `Υ_i` (`TauCeti.partitionKernel_pi`), and the
partition quotient of `C ⊗[A] Π i, B i` along `Υ` is the product of the partition quotients of
the `C ⊗[A] B i` along the `Υ_i` (`TauCeti.PartitionQuotient.piEquiv`). In particular its length
is the sum of the lengths over the factors (`TauCeti.PartitionQuotient.length_pi`).

Combined with the computation for a monogenic algebra
(`TauCeti.PartitionQuotient.length_eq_sum_ord`), this computes the partition length of a product of
monogenic algebras without a generator of the whole product: if `π i` generates `B i` for every
`i`, the partition quotient along `Υ` has length

`Σ_i Σ_{ψ ∈ Υ_i} Σ_{ψ' ∉ Υ_i} ord_C (ψ (π i) - ψ' (π i))`

(`TauCeti.PartitionQuotient.length_pi_eq_sum_ord`, and
`TauCeti.PartitionQuotient.length_pi_eq_sum_addVal` over a discrete valuation ring). Only pairs of
embeddings of the same factor contribute: a pair of embeddings separated by `Υ` but factoring
through different projections contributes nothing.

## Main results

* `TauCeti.partitionKernel_pi`: the partition kernel of a product is the product of the
  partition kernels of the factors.
* `TauCeti.PartitionQuotient.piEquiv`: the partition quotient of a product is the product of the
  partition quotients of the factors.
* `TauCeti.PartitionQuotient.length_pi`: its length is the sum of their lengths.
* `TauCeti.PartitionQuotient.length_pi_eq_sum_ord`,
  `TauCeti.PartitionQuotient.length_pi_eq_sum_addVal`: the length of the partition quotient of a
  product of monogenic algebras.

## References

* F. Andreatta, E. Z. Goren, B. Howard and K. Madapusi Pera, *Faltings heights of abelian
  varieties with complex multiplication*, Ann. of Math. 187 (2018), §9.4, Lemma 9.4.4, where the
  length is computed on each factor of the decomposition of `B`.
-/

public section

open TensorProduct

namespace TauCeti

variable {A C ι : Type*} [CommRing A] [CommRing C] [Algebra A C] {B : ι → Type*}
  [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)]

/-- **The embedding kernel of a product along a factor embedding.** A tensor in
`C ⊗[A] Π i, B i` vanishes at the embedding `ψ ∘ pr_i` exactly when its `i`-th component in
`C ⊗[A] B i` vanishes at `ψ`. -/
theorem mem_embeddingKernel_comp_piEvalAlgHom_iff {i : ι} {ψ : B i →ₐ[A] C}
    {x : C ⊗[A] Π i, B i} :
    x ∈ embeddingKernel (Π i, B i) (ψ.comp (Pi.evalAlgHom A B i)) ↔
      piRightHom A C C B x i ∈ embeddingKernel (B i) ψ := by
  rw [mem_embeddingKernel_self_iff, mem_embeddingKernel_self_iff]
  suffices Algebra.TensorProduct.liftEquivRight A C (Π i, B i) C (ψ.comp (Pi.evalAlgHom A B i)) x =
      Algebra.TensorProduct.liftEquivRight A C (B i) C ψ (piRightHom A C C B x i) by rw [this]
  induction x using TensorProduct.inductionOn with
  | tmul c f => simp
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

variable [IsDomain C]

/-- **The partition kernel of a finite product.** If `C` is a domain, a tensor in
`C ⊗[A] Π i, B i` lies in the partition kernel of a set `Υ` of embeddings exactly when, for every
`i`, its `i`-th component lies in the partition kernel of the embeddings `ψ` of `B i` with
`ψ ∘ pr_i ∈ Υ`. -/
theorem partitionKernel_pi [Finite ι] (Υ : Set ((Π i, B i) →ₐ[A] C)) :
    partitionKernel (Π i, B i) Υ =
      (Submodule.pi Set.univ fun i ↦
        partitionKernel (B i) ((·.comp (Pi.evalAlgHom A B i)) ⁻¹' Υ)).comap
        (piRightHom A C C B) := by
  ext x
  simp only [mem_partitionKernel_iff, Submodule.mem_comap, Submodule.mem_pi, Set.mem_univ,
    true_implies, Set.mem_preimage]
  refine ⟨fun h i ψ hψ ↦ mem_embeddingKernel_comp_piEvalAlgHom_iff.1 (h _ hψ), fun h η hη ↦ ?_⟩
  obtain ⟨i, ψ, rfl⟩ := η.exists_eq_comp_piEvalAlgHom
  exact mem_embeddingKernel_comp_piEvalAlgHom_iff.2 (h i ψ hη)

namespace PartitionQuotient

variable [Fintype ι]

/-- The identification `C ⊗[A] Π i, B i ≃ Π i, C ⊗[A] B i` carries the kernel of the projection
onto the partition quotient along `Υ` to the product of the kernels of the projections onto the
partition quotients of the factors. -/
private theorem map_piRight_partitionKernel_sup [DecidableEq ι]
    (Υ : Set ((Π i, B i) →ₐ[A] C)) :
    (partitionKernel (Π i, B i) Υ ⊔ partitionKernel (Π i, B i) Υᶜ).map
        (TensorProduct.piRight A C C B : C ⊗[A] (Π i, B i) →ₗ[C] Π i, C ⊗[A] B i) =
      Submodule.pi Set.univ fun i ↦
        partitionKernel (B i) ((·.comp (Pi.evalAlgHom A B i)) ⁻¹' Υ) ⊔
          partitionKernel (B i) ((·.comp (Pi.evalAlgHom A B i)) ⁻¹' Υ)ᶜ := by
  have hcoe : (TensorProduct.piRight A C C B : C ⊗[A] (Π i, B i) →ₗ[C] Π i, C ⊗[A] B i) =
      piRightHom A C C B :=
    LinearMap.ext fun x ↦ TensorProduct.piRight_apply A C C B x
  rw [Submodule.map_sup, partitionKernel_pi, partitionKernel_pi, Submodule.pi_sup, ← hcoe,
    Submodule.map_comap_eq_of_surjective (TensorProduct.piRight A C C B).surjective,
    Submodule.map_comap_eq_of_surjective (TensorProduct.piRight A C C B).surjective]
  simp only [Set.preimage_compl]

/-- **The partition quotient of a finite product.** If `C` is a domain, the partition quotient of
`C ⊗[A] Π i, B i` along a set `Υ` of embeddings is the product over `i` of the partition quotients
of `C ⊗[A] B i` along the embeddings `ψ` of `B i` with `ψ ∘ pr_i ∈ Υ`. -/
noncomputable def piEquiv [DecidableEq ι] (Υ : Set ((Π i, B i) →ₐ[A] C)) :
    PartitionQuotient (Π i, B i) Υ ≃ₗ[C]
      Π i, PartitionQuotient (B i) ((·.comp (Pi.evalAlgHom A B i)) ⁻¹' Υ) :=
  (Submodule.Quotient.equiv _ _ (TensorProduct.piRight A C C B)
    (map_piRight_partitionKernel_sup Υ)).trans (Submodule.quotientPi _)

/-- The `i`-th component of the class of `x` is the class of the `i`-th component of `x`. -/
@[simp]
theorem piEquiv_mk [DecidableEq ι] (Υ : Set ((Π i, B i) →ₐ[A] C))
    (x : C ⊗[A] Π i, B i) (i : ι) :
    piEquiv Υ (mk (Π i, B i) Υ x) i = mk (B i) _ (piRightHom A C C B x i) := by
  simp [piEquiv, mk_apply]

/-- The inverse of `TauCeti.PartitionQuotient.piEquiv` sends the family of classes of `y i` to the
class of the tensor with components `y i`. -/
@[simp]
theorem piEquiv_symm_mk [DecidableEq ι] (Υ : Set ((Π i, B i) →ₐ[A] C))
    (y : Π i, C ⊗[A] B i) :
    (piEquiv Υ).symm (fun i ↦ mk (B i) _ (y i)) =
      mk (Π i, B i) Υ ((TensorProduct.piRight A C C B).symm y) := by
  rw [LinearEquiv.symm_apply_eq]
  ext i
  simp [← TensorProduct.piRight_apply]

/-- **The length of the partition quotient of a finite product.** If `C` is a domain, the
`C`-length of the partition quotient of `C ⊗[A] Π i, B i` along `Υ` is the sum over `i` of the
lengths of the partition quotients of `C ⊗[A] B i` along the embeddings `ψ` of `B i` with
`ψ ∘ pr_i ∈ Υ`. -/
theorem length_pi (Υ : Set ((Π i, B i) →ₐ[A] C)) :
    Module.length C (PartitionQuotient (Π i, B i) Υ) =
      ∑ i, Module.length C (PartitionQuotient (B i) ((·.comp (Pi.evalAlgHom A B i)) ⁻¹' Υ)) := by
  classical
  rw [(piEquiv Υ).length_eq, Module.length_pi_of_fintype]

variable [∀ i, Fintype (B i →ₐ[A] C)]

/-- **The length of the partition quotient of a product of monogenic algebras.** Let `C` be a
domain, and let `π i` generate `B i` over `A` for every `i`, with finitely many embeddings
`B i →ₐ[A] C`. The partition quotient of `C ⊗[A] Π i, B i` along `Υ` has length
`Σ_i Σ_{ψ ∈ Υ_i} Σ_{ψ' ∉ Υ_i} ord_C (ψ (π i) - ψ' (π i))`, where `Υ_i` is the set of embeddings
`ψ` of `B i` with `ψ ∘ pr_i ∈ Υ`. No generator of the whole product is needed, and pairs of
embeddings through different factors do not contribute. -/
theorem length_pi_eq_sum_ord {π : Π i, B i} (hπ : ∀ i, Algebra.adjoin A {π i} = ⊤)
    (Υ : Set ((Π i, B i) →ₐ[A] C)) [DecidablePred (· ∈ Υ)] :
    Module.length C (PartitionQuotient (Π i, B i) Υ) =
      ∑ i, ∑ ψ : B i →ₐ[A] C with ψ.comp (Pi.evalAlgHom A B i) ∈ Υ,
        ∑ ψ' : B i →ₐ[A] C with ψ'.comp (Pi.evalAlgHom A B i) ∉ Υ,
          Ring.ord C (ψ (π i) - ψ' (π i)) :=
  (length_pi Υ).trans <| Finset.sum_congr rfl fun i _ ↦ by
    classical
    -- The sums filter by membership in the preimage, decided by a different instance.
    convert length_eq_sum_ord (hπ i) ((AlgHom.comp · (Pi.evalAlgHom A B i)) ⁻¹' Υ) <;>
      simp only [Set.mem_preimage]

/-- **The length of the partition quotient of a product of monogenic algebras over a discrete
valuation ring.** Let `C` be a discrete valuation ring, and let `π i` generate `B i` over `A` for
every `i`, with finitely many embeddings `B i →ₐ[A] C`. The partition quotient of
`C ⊗[A] Π i, B i` along `Υ` has length `Σ_i Σ_{ψ ∈ Υ_i} Σ_{ψ' ∉ Υ_i} v_C (ψ (π i) - ψ' (π i))`,
for the normalized valuation `v_C` of `C`, where `Υ_i` is the set of embeddings `ψ` of `B i` with
`ψ ∘ pr_i ∈ Υ`. -/
theorem length_pi_eq_sum_addVal [IsDiscreteValuationRing C] {π : Π i, B i}
    (hπ : ∀ i, Algebra.adjoin A {π i} = ⊤) (Υ : Set ((Π i, B i) →ₐ[A] C))
    [DecidablePred (· ∈ Υ)] :
    Module.length C (PartitionQuotient (Π i, B i) Υ) =
      ∑ i, ∑ ψ : B i →ₐ[A] C with ψ.comp (Pi.evalAlgHom A B i) ∈ Υ,
        ∑ ψ' : B i →ₐ[A] C with ψ'.comp (Pi.evalAlgHom A B i) ∉ Υ,
          IsDiscreteValuationRing.addVal C (ψ (π i) - ψ' (π i)) := by
  simp [length_pi_eq_sum_ord hπ, Ring.ord_eq_addVal]

end PartitionQuotient

end TauCeti
