/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Commute.Pairwise
public import TauCeti.RepresentationTheory.Pi.Restrict
public import TauCeti.RepresentationTheory.Subrepresentation
public import TauCeti.RepresentationTheory.Tensor.Pi.External
import TauCeti.LinearAlgebra.PiTensorProduct.Restricted.Commute

/-!
# Reassembling a representation of a finite product from its cyclic factors

Let `τ` be a representation of a finite product of monoids `∏ i, G i` on `V`, and let `u : V`. The
translates of `u` under the factor `G i` span a representation of `G i`, its **cyclic factor**
`Representation.piCyclicFactor τ u i`. The factors commute with each other, so

`⨂ i, τ (g i) u ↦ τ g u`

defines an intertwining map from the external tensor product of the cyclic factors to `τ`
(`Representation.piCyclicFactorsMap`). If `τ` is irreducible and `u ≠ 0`, it is surjective, and it
is bijective when the cyclic factors are irreducible and all but at most one of them have only
scalar endomorphisms (`Representation.piCyclicFactorsMap_bijective`).

This is the analogue for monoids and finite products of `Representation.cyclicFactorsMap`, which
concerns smooth representations of a restricted product of groups. It applies to operators which do
not form a group, such as those of a Lie algebra.

## Main definitions

* `Representation.piCyclicFactor`: the subspace spanned by the translates of `u` under `G i`.
* `Representation.piCyclicFactorsMap`: the intertwining map from their external tensor product.

## References

* D. Flath, *Decomposition of representations into tensor products*, in *Automorphic forms,
  representations and L-functions*, Proc. Sympos. Pure Math. **33**, Part 1 (1979), §2.
-/

public section

open scoped TensorProduct

namespace Representation

variable {ι : Type*} [DecidableEq ι] {k V : Type*} {G : ι → Type*} [∀ i, Monoid (G i)]

section Semiring

variable [CommSemiring k] [AddCommMonoid V] [Module k V]
  (τ : Representation k (∀ i, G i) V) (u : V)

/-- **The cyclic factor at `i`**: for a representation `τ` of a product of monoids and a vector `u`,
the subspace spanned by the translates of `u` under the factor `G i`, as a subrepresentation of the
restriction of `τ` to `G i`. -/
noncomputable def piCyclicFactor (i : ι) : Subrepresentation (τ.comp (MonoidHom.mulSingle G i)) :=
  cyclicSubrepresentation _ u

theorem piCyclicFactor_def (i : ι) :
    piCyclicFactor τ u i = cyclicSubrepresentation (τ.comp (MonoidHom.mulSingle G i)) u :=
  (rfl)

/-- The cyclic factor is spanned by the translates of `u` under `G i`. -/
theorem toSubmodule_piCyclicFactor (i : ι) :
    (piCyclicFactor τ u i).toSubmodule =
      Submodule.span k (Set.range fun g ↦ τ (Pi.mulSingle i g) u) := by
  simpa [piCyclicFactor_def] using
    toSubmodule_cyclicSubrepresentation (ρ := τ.comp (MonoidHom.mulSingle G i)) u

/-- The vector `u` lies in each of its cyclic factors. -/
@[simp]
theorem mem_piCyclicFactor_self (i : ι) : u ∈ piCyclicFactor τ u i :=
  mem_cyclicSubrepresentation_self u

variable {τ}

open scoped MonoidAlgebra in
variable {u} in
/-- The vectors of the cyclic factor at `i` are the images of `u` under the monoid algebra of
`G i`. -/
theorem mem_piCyclicFactor_iff {i : ι} {w : V} :
    w ∈ piCyclicFactor τ u i ↔
      ∃ a : k[G i], asAlgebraHom (τ.comp (MonoidHom.mulSingle G i)) a u = w :=
  mem_cyclicSubrepresentation_iff_exists_asAlgebraHom

/-- The cyclic factor at `i` is the least subrepresentation of the restriction to `G i` which
contains `u`. -/
@[simp]
theorem piCyclicFactor_le_iff {i : ι} {S : Subrepresentation (τ.comp (MonoidHom.mulSingle G i))} :
    piCyclicFactor τ u i ≤ S ↔ u ∈ S :=
  cyclicSubrepresentation_le_iff

variable [Fintype ι]

private noncomputable def piCyclicFactorsLinearMap :
    (⨂[k] i, (piCyclicFactor τ u i).toSubmodule) →ₗ[k] V :=
  TauCeti.RestrictedTensor.ofCommute pairwise_commute_range_asAlgebraHom_comp_mulSingle
      (fun i _ hw ↦ exists_mem_range_asAlgebraHom_apply_eq ((piCyclicFactor_def τ u i).le hw))
      (w := fun i ↦ ⟨u, mem_piCyclicFactor_self τ u i⟩) (fun _ ↦ rfl) ∘ₗ
    (TauCeti.RestrictedTensor.finiteEquiv k _ _).symm.toLinearMap

private theorem piCyclicFactorsLinearMap_tprod {f : ∀ i, (piCyclicFactor τ u i).toSubmodule}
    {a : ι → Module.End k V}
    (ha : ∀ i, a i ∈ (asAlgebraHom (τ.comp (MonoidHom.mulSingle G i))).range)
    (haf : ∀ i, a i u = f i) :
    piCyclicFactorsLinearMap u (PiTensorProduct.tprod k f) =
      Finset.univ.noncommProd a
        (pairwise_commute_range_asAlgebraHom_comp_mulSingle.pairwise_commute_of_mem ha _) u := by
  rw [piCyclicFactorsLinearMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    TauCeti.RestrictedTensor.finiteEquiv_symm_tprod]
  exact TauCeti.RestrictedTensor.ofCommute_tprod _ _ _ _ (by simp) ha fun i _ ↦ haf i

variable (τ) in
/-- **The map from the external tensor product of the cyclic factors** of a vector `u` of a
representation `τ` of a finite product of monoids, which sends `⨂ i, τ (g i) u` to `τ g u`. -/
noncomputable def piCyclicFactorsMap :
    IntertwiningMap (piExternalTensor fun i ↦ (piCyclicFactor τ u i).toRepresentation) τ :=
  (piCyclicFactorsLinearMap u).intertwiningMap_of_isIntertwiningMap _ _ fun g x ↦ by
    refine LinearMap.congr_fun (f := piCyclicFactorsLinearMap u ∘ₗ piExternalTensor _ g)
      (g := τ g ∘ₗ piCyclicFactorsLinearMap u)
      (PiTensorProduct.ext <| MultilinearMap.ext fun f ↦ ?_) x
    choose a ha haf using fun i ↦
      exists_mem_range_asAlgebraHom_apply_eq ((piCyclicFactor_def τ u i).le (f i).property)
    have hg (i : ι) : τ (Pi.mulSingle i (g i)) ∈
        (asAlgebraHom (τ.comp (MonoidHom.mulSingle G i))).range :=
      ⟨MonoidAlgebra.of k (G i) (g i), by simp⟩
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      piExternalTensor_apply_tprod]
    rw [piCyclicFactorsLinearMap_tprod u (a := fun i ↦ τ (Pi.mulSingle i (g i)) * a i)
      (fun i ↦ mul_mem (hg i) (ha i)) fun i ↦ ?_, piCyclicFactorsLinearMap_tprod u ha haf,
      apply_eq_noncommProd g, ← mul_apply_eq_comp]
    · exact LinearMap.congr_fun (Finset.noncommProd_mul_distrib _ _ _ _ fun i _ j _ hij ↦
        pairwise_commute_range_asAlgebraHom_comp_mulSingle hij _ (ha i) _ (hg j)) u
    · rw [mul_apply_eq_comp, haf]
      exact ((piCyclicFactor τ u i).coe_toRepresentation_apply (g i) (f i)).symm

/-- **The map on pure tensors**: if the vector `f i` of the cyclic factor at `i` is `a i u`, for an
operator `a i` in the image of the monoid algebra of `G i`, then `⨂ i, f i` is sent to
`(∏ i, a i) u`. Such operators exist by `Representation.mem_piCyclicFactor_iff`. -/
theorem piCyclicFactorsMap_tprod {f : ∀ i, (piCyclicFactor τ u i).toSubmodule}
    {a : ι → Module.End k V}
    (ha : ∀ i, a i ∈ (asAlgebraHom (τ.comp (MonoidHom.mulSingle G i))).range)
    (haf : ∀ i, a i u = f i) :
    piCyclicFactorsMap τ u (PiTensorProduct.tprod k f) =
      Finset.univ.noncommProd a
        (pairwise_commute_range_asAlgebraHom_comp_mulSingle.pairwise_commute_of_mem ha _) u :=
  (LinearMap.toIntertwiningMap ..).trans (piCyclicFactorsLinearMap_tprod u ha haf)

/-- The map sends the pure tensor with all entries `u` to `u`. -/
@[simp]
theorem piCyclicFactorsMap_tprod_self :
    piCyclicFactorsMap τ u
      (PiTensorProduct.tprod k fun i ↦ ⟨u, mem_piCyclicFactor_self τ u i⟩) = u :=
  (piCyclicFactorsMap_tprod u (a := fun _ ↦ 1) (fun _ ↦ one_mem _) fun _ ↦ rfl).trans <| by
    rw [Finset.noncommProd_eq_pow_card _ _ _ 1 fun _ _ ↦ rfl, one_pow, one_apply_eq_self]

variable {u} in
/-- The map from the external tensor product of the cyclic factors of a nonzero vector is
nonzero. -/
theorem piCyclicFactorsMap_ne_zero (hu : u ≠ 0) : piCyclicFactorsMap τ u ≠ 0 := fun h ↦ hu <| by
  rw [← piCyclicFactorsMap_tprod_self (τ := τ) u, h, IntertwiningMap.coe_zero, Pi.zero_apply]

/-- **The map on pure tensors of translates**: `⨂ i, τ (g i) u` is sent to `τ g u`. -/
theorem piCyclicFactorsMap_tprod_apply_self (g : ∀ i, G i) :
    piCyclicFactorsMap τ u (PiTensorProduct.tprod k fun i ↦
      (piCyclicFactor τ u i).toRepresentation (g i) ⟨u, mem_piCyclicFactor_self τ u i⟩) =
        τ g u := by
  rw [← piExternalTensor_apply_tprod, (piCyclicFactorsMap τ u).isIntertwining,
    piCyclicFactorsMap_tprod_self]

end Semiring

section Field

variable [Fintype ι] [Field k] [AddCommGroup V] [Module k V] {τ : Representation k (∀ i, G i) V}
  [τ.IsIrreducible] {u : V}

/-- A nonzero vector of an irreducible representation of a finite product of monoids exhibits it as
a quotient of the external tensor product of its cyclic factors. -/
theorem piCyclicFactorsMap_surjective (hu : u ≠ 0) :
    Function.Surjective (piCyclicFactorsMap τ u) :=
  (IsIrreducible.surjective_or_eq_zero _).resolve_right (piCyclicFactorsMap_ne_zero hu)

/-- **Reassembling a representation from its cyclic factors.** If the cyclic factors of a nonzero
vector `u` of an irreducible representation `τ` of a finite product of monoids are irreducible, and
all but at most one of them have only scalar endomorphisms, then `τ` is the external tensor product
of the cyclic factors. -/
theorem piCyclicFactorsMap_bijective (hu : u ≠ 0)
    (hirr : ∀ i, (piCyclicFactor τ u i).toRepresentation.IsIrreducible)
    (hEnd : Set.Subsingleton {i | ¬ Function.Surjective (algebraMap k (IntertwiningMap
      (piCyclicFactor τ u i).toRepresentation (piCyclicFactor τ u i).toRepresentation))}) :
    Function.Bijective (piCyclicFactorsMap τ u) := by
  have := isIrreducible_piExternalTensor_of_algebraMap_intertwiningMap_surjective _ hirr hEnd
  exact (IsIrreducible.bijective_or_eq_zero _).resolve_right (piCyclicFactorsMap_ne_zero hu)

end Field

end Representation
