/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Tensor.Pi.LinearCharacter
public import TauCeti.RepresentationTheory.Tensor.Pi.Unitarizable
public import TauCeti.RepresentationTheory.Tensor.Restricted
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
public import TauCeti.Topology.Algebra.RestrictedProduct.Finite
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.Tensor.Pi.Invariants
import TauCeti.RepresentationTheory.Tensor.Restricted.Flath

/-!
# Irreducible admissible representations of a finite product of groups

Over a finite index type a restricted product of groups is the plain product, and a restricted
tensor product of representations is their external tensor product
(`Representation.restrictedTensorFiniteEquiv`). So Flath's theorem for restricted products
(`Representation.localTensorEquiv`) gives the factorization of irreducible admissible
representations of a finite product `∏ i, G i` of topological groups with compact open subgroups.
The factors are irreducible and admissible, and they are unique up to equivalence
(`Representation.nonempty_equiv_piExternalTensor_iff`).

Over `ℂ`, such a representation has a nonzero vector fixed by a product `∏ i, H i` of subgroups
exactly when each factor has one fixed by `H i`. It is unitarizable exactly when its factors are,
and it has a nonzero functional transforming by a product of characters, for instance a Whittaker
functional, exactly when its factors do. This reduces questions about spherical representations of
a product of groups, such as an adjoint group, to its factors.

## Main definitions

* `Representation.restrictedTensorFiniteEquiv`: a restricted tensor product over a finite index type
  is the external tensor product.

## Main results

* `Representation.IsIrreducible.exists_equiv_piExternalTensor_of_isAdmissible`: irreducible
  admissible representations of a finite product are external tensor products.
* `Representation.IsIrreducible.exists_equiv_piExternalTensor_isUnitarizable_iff`: for a complex
  representation, the factors detect fixed vectors of products of subgroups, unitarizability and
  equivariant functionals.

## References

* D. Flath, *Decomposition of representations into tensor products*, in *Automorphic forms,
  representations and L-functions*, Proc. Sympos. Pure Math. **33**, Part 1 (1979), §2.
-/

public section

noncomputable section

universe w

open Filter TauCeti
open scoped RestrictedProduct TensorProduct

namespace Representation

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]

/-- **A restricted tensor product over a finite index type is the external tensor product**, as a
representation of the restricted product, which is then the plain product. The reference vectors
`w i` play no role. -/
def restrictedTensorFiniteEquiv [Fintype ι] [DecidableEq ι] {R : Type*} [CommSemiring R]
    {K : ∀ i, Subgroup (G i)} {W : ι → Type*} [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)]
    (ρ : ∀ i, Representation R (G i) (W i)) (w : ∀ i, W i)
    (hw : ∀ᶠ i in cofinite, ∀ g ∈ K i, ρ i g (w i) = w i) :
    (restrictedTensor ρ w hw).Equiv
      ((piExternalTensor ρ).comp (restrictedProductOfFinite K).toMonoidHom) :=
  .mk (RestrictedTensor.finiteEquiv R W w) fun g ↦ RestrictedTensor.hom_ext_tprod fun f hf ↦ by
    simp

/-- The identification with the external tensor product sends pure tensors to pure tensors. -/
@[simp]
theorem restrictedTensorFiniteEquiv_tprod [Fintype ι] [DecidableEq ι] {R : Type*} [CommSemiring R]
    {K : ∀ i, Subgroup (G i)} {W : ι → Type*} [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)]
    (ρ : ∀ i, Representation R (G i) (W i)) (w : ∀ i, W i)
    (hw : ∀ᶠ i in cofinite, ∀ g ∈ K i, ρ i g (w i) = w i) (f : ∀ i, W i)
    (hf : {i | f i ≠ w i}.Finite) :
    restrictedTensorFiniteEquiv ρ w hw (RestrictedTensor.tprod R w f hf) =
      PiTensorProduct.tprod R f :=
  RestrictedTensor.finiteEquiv_tprod ..

variable [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]

/-- **Factorization of irreducible admissible representations of a finite product of groups.** Let
`K i` be compact open subgroups of `G i` of pro-order invertible in the algebraically closed field
`k`. Every irreducible admissible representation of `∏ i, G i` over `k` is the external tensor
product of irreducible admissible representations of the `G i`. -/
theorem IsIrreducible.exists_equiv_piExternalTensor_of_isAdmissible [Finite ι] {k V : Type*}
    [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V] {τ : Representation k (∀ i, G i) V}
    (hτ : τ.IsIrreducible) [IsAdmissible τ] {K : ∀ i, Subgroup (G i)}
    (hKo : ∀ i, IsOpen (K i : Set (G i))) (hKc : ∀ i, IsCompact (K i : Set (G i)))
    (hK : ∀ i, HasUnitProOrder k (K i)) :
    ∃ (W : ι → Submodule k V) (σ : ∀ i, Representation k (G i) (W i)),
      (∀ i, (σ i).IsIrreducible ∧ IsAdmissible (σ i)) ∧
        Nonempty (τ.Equiv (piExternalTensor σ)) := by
  classical
  have := Fintype.ofFinite ι
  let e : (Πʳ i, [G i, K i]) ≃ₜ* (∀ i, G i) :=
    { restrictedProductOfFinite K with
      continuous_toFun := continuous_restrictedProductOfFinite K
      continuous_invFun := continuous_restrictedProductOfFinite_symm K }
  let τ' : Representation k (Πʳ i, [G i, K i]) V :=
    τ.comp (restrictedProductOfFinite K).toMonoidHom
  have : IsAdmissible τ' := (isAdmissible_comp_continuousMulEquiv_iff e).2 ‹_›
  have : τ'.IsIrreducible := ((restrictedProductOfFinite K).isIrreducible_comp_equiv_iff τ).2 hτ
  let E := (localTensorEquiv τ' hKo hKc hK).symm.trans (restrictedTensorFiniteEquiv _ _ _)
  refine ⟨fun i ↦ (localFactor τ' i).toSubmodule, fun i ↦ (localFactor τ' i).toRepresentation,
    fun i ↦ ⟨isIrreducible_localFactor τ' hKo hKc hK i, isAdmissible_localFactor τ' hKo hKc i⟩,
    ⟨.mk E.toLinearEquiv fun g ↦ ?_⟩⟩
  obtain ⟨g, rfl⟩ := e.surjective g
  exact E.toIntertwiningMap.isIntertwining' g

/-- **Unitarity, genericity and fixed vectors are tested on the tensor factors.** Let `τ` be an
irreducible admissible complex representation of `∏ i, G i`, where the `G i` have compact open
subgroups. Then `τ` is the external tensor product of irreducible admissible representations `σ i`
of the `G i`, with the following properties.

* For subgroups `H i` of `G i`, there is a nonzero vector of `τ` fixed by `∏ i, H i` exactly when
  each `σ i` has a nonzero vector fixed by `H i`. So if `τ` is spherical, then so are the `σ i`.
* `τ` is unitarizable exactly when each `σ i` is.
* For homomorphisms `φ i : N i →* G i` and characters `χ i` of `N i`, there is a nonzero functional
  on `τ` transforming under `∏ i, N i` by the product of the `χ i` exactly when each `σ i` has a
  nonzero functional transforming under `N i` by `χ i`. If the `(N i, χ i)` are Whittaker data, this
  says that `τ` is generic exactly when each `σ i` is. -/
theorem IsIrreducible.exists_equiv_piExternalTensor_isUnitarizable_iff [Fintype ι] {V : Type*}
    [AddCommGroup V] [Module ℂ V] {τ : Representation ℂ (∀ i, G i) V} (hτ : τ.IsIrreducible)
    [IsAdmissible τ] {K : ∀ i, Subgroup (G i)} (hKo : ∀ i, IsOpen (K i : Set (G i)))
    (hKc : ∀ i, IsCompact (K i : Set (G i))) :
    ∃ (W : ι → Submodule ℂ V) (σ : ∀ i, Representation ℂ (G i) (W i)),
      (∀ i, (σ i).IsIrreducible ∧ IsAdmissible (σ i)) ∧ Nonempty (τ.Equiv (piExternalTensor σ)) ∧
      (∀ H : ∀ i, Subgroup (G i),
        invariants (τ.comp (MonoidHom.piMap fun i ↦ (H i).subtype)) ≠ ⊥ ↔
          ∀ i, invariants ((σ i).comp (H i).subtype) ≠ ⊥) ∧
      (τ.IsUnitarizable ↔ ∀ i, (σ i).IsUnitarizable) ∧
      ∀ {N : ι → Type w} [∀ i, Monoid (N i)] (φ : ∀ i, N i →* G i) (χ : ∀ i, N i →* ℂˣ),
        Nontrivial (IntertwiningMap (τ.comp (MonoidHom.piMap φ))
          (ofLinearCharacter (∏ i, (χ i).comp (Pi.evalMonoidHom N i)))) ↔
        ∀ i, Nontrivial (IntertwiningMap ((σ i).comp (φ i)) (ofLinearCharacter (χ i))) := by
  have (i : ι) : CompactSpace (K i) := isCompact_iff_compactSpace.1 (hKc i)
  obtain ⟨W, σ, hσ, ⟨e⟩⟩ := hτ.exists_equiv_piExternalTensor_of_isAdmissible hKo hKc
    fun i ↦ hasUnitProOrder_of_algebra ℚ
  have (i : ι) : Nontrivial (W i) := (hσ i).1.nontrivial
  refine ⟨W, σ, hσ, ⟨e⟩, fun H ↦ ?_, e.isUnitarizable_iff.trans isUnitarizable_piExternalTensor_iff,
    fun φ χ ↦ ?_⟩
  · have e' := (e.res (MonoidHom.piMap fun i ↦ (H i).subtype)).invariantsLinearEquiv
    rw [← invariants_piExternalTensor_ne_bot_iff, ← piExternalTensor_comp_piMap,
      ← Submodule.nontrivial_iff_ne_bot, ← Submodule.nontrivial_iff_ne_bot,
      e'.toEquiv.nontrivial_congr]
  · rw [(Equiv.intertwiningMapCongr (e.res (MonoidHom.piMap φ))
      (.refl _)).toEquiv.nontrivial_congr, piExternalTensor_comp_piMap,
      nontrivial_intertwiningMap_piExternalTensor_ofLinearCharacter_iff]

end Representation
