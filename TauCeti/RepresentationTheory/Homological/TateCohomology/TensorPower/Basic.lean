/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.TateCohomology.Permutation.Monomial
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Basic
import TauCeti.GroupTheory.GroupAction.Orbit.PrimeOrder
import TauCeti.RepresentationTheory.Homological.TateCohomology.CyclicTrivial

/-!
# Tate cohomology of a tensor power for a group of prime order

Let a group `G` act on a finite set `ι`, and let it permute the factors of the tensor power
`⨂[k] _ : ι, M` of a `k`-module `M`. If `G` has prime order and permutes `ι` transitively, for
instance if `G` is cyclic of order `p` and permutes `p` factors cyclically, then the Tate
cohomology of the tensor power of a free module is that of `M` with the trivial action.

For the proof, let `b` be a basis of `M`. The tensors `⨂ₜ i, b (w i)`, for the words `w` in the
index set of `b`, form a basis of the tensor power which `G` permutes. The constant words are fixed,
and because `G` has prime order it acts freely on the others, which therefore do not contribute to
Tate cohomology (`TauCeti.TateCohomology.isIso_map_of_monomialBasis`). The span of the constant
words is a copy of `M`, through the linear map `b j ↦ ⨂ₜ i, b j`. This map depends on the basis; it
is not `m ↦ ⨂ₜ i, m`, which is not additive.

## Main definitions

* `TauCeti.factorPermRep k G ι M`: the representation of `G` on `⨂[k] _ : ι, M`.
* `TauCeti.factorPermMap`: the morphism of tensor powers induced by a linear map.
* `TauCeti.factorPermDiagonal`: for a basis `b` of `M`, the morphism `M ⟶ ⨂[k] _ : ι, M` from the
  trivial representation with `b j ↦ ⨂ₜ i, b j`.
* `TauCeti.factorPermRetraction`: the retraction of the diagonal which kills the tensors of the
  nonconstant words.

## Main results

* `TauCeti.TateCohomology.isIso_map_factorPermDiagonal`: for `G` of prime order acting
  transitively on `ι`, the diagonal of a basis induces isomorphisms on Tate cohomology. So does its
  retraction (`TauCeti.TateCohomology.isIso_map_factorPermRetraction`).
* `TauCeti.TateCohomology.finrank_factorPermRep`: if moreover the order of `G` vanishes in `k`,
  every Tate cohomology group of the tensor power has the rank of `M`.

## References

* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Acta Math. **221** (2018), §III.1,
  for the Tate diagonal, whose algebraic form this computation is.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits MulAction Module
open scoped TensorProduct

namespace TauCeti

variable (k G ι M : Type u) [CommRing k] [Group G] [MulAction G ι] [AddCommGroup M] [Module k M]

/-- The tensor power `⨂[k] _ : ι, M` as a representation of a group `G` acting on `ι`: `g` moves
the factor in the slot `i` to the slot `g • i`. -/
abbrev factorPermRep : Rep.{u} k G :=
  Rep.of ((PiTensorProduct.reindexRepresentation k M ι).comp (toPermHom G ι))

variable {M}

/-- A group element permutes the factors of a pure tensor. -/
theorem factorPermRep_ρ_tprod (g : G) (x : ι → M) :
    (factorPermRep k G ι M).ρ g (⨂ₜ[k] i, x i) = ⨂ₜ[k] i, x (g⁻¹ • i) := by
  rw [Rep.of_ρ, MonoidHom.comp_apply, PiTensorProduct.reindexRepresentation_apply,
    LinearEquiv.coe_toLinearMap, PiTensorProduct.reindex_tprod]
  simp only [toPermHom_apply, toPerm_symm_apply]

/-- A diagonal tensor is invariant. -/
theorem factorPermRep_ρ_tprod_const (g : G) (m : M) :
    (factorPermRep k G ι M).ρ g (⨂ₜ[k] _ : ι, m) = ⨂ₜ[k] _ : ι, m :=
  factorPermRep_ρ_tprod k G ι g _

variable {k}

section Map

variable {N P : Type u} [AddCommGroup N] [Module k N] [AddCommGroup P] [Module k P]

/-- The map of tensor powers induced by a linear map, as a morphism of representations. -/
def factorPermMap (f : M →ₗ[k] N) : factorPermRep k G ι M ⟶ factorPermRep k G ι N :=
  Rep.ofHom <| (PiTensorProduct.map fun _ : ι ↦ f).intertwiningMap_of_isIntertwiningMap _ _
    fun g z ↦ by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, PiTensorProduct.reindexRepresentation_apply,
        PiTensorProduct.reindexRepresentation_apply]
      exact PiTensorProduct.map_reindex (f := fun _ : ι ↦ f) (toPerm g) z

/-- The morphism `factorPermMap f` applies `f` in every factor. -/
@[simp]
theorem factorPermMap_hom_apply (f : M →ₗ[k] N) (z : ⨂[k] _ : ι, M) :
    (factorPermMap G ι f).hom z = PiTensorProduct.map (fun _ : ι ↦ f) z :=
  (rfl)

/-- The map of tensor powers induced by the identity is the identity. -/
@[simp]
theorem factorPermMap_id : factorPermMap G ι (LinearMap.id : M →ₗ[k] M) = 𝟙 _ := by
  ext z
  exact LinearMap.congr_fun PiTensorProduct.map_id (⨂ₜ[k] i, z i)

/-- The map of tensor powers induced by a composite is the composite. -/
@[reassoc]
theorem factorPermMap_comp (g : N →ₗ[k] P) (f : M →ₗ[k] N) :
    factorPermMap G ι (g ∘ₗ f) = factorPermMap G ι f ≫ factorPermMap G ι g := by
  ext z
  exact LinearMap.congr_fun (PiTensorProduct.map_comp (fun _ : ι ↦ g) fun _ : ι ↦ f)
    (⨂ₜ[k] i, z i)

end Map

variable {J : Type*} (b : Basis J k M)

/-- **The diagonal of a basis.** For a basis `b` of `M`, the morphism from `M` with the trivial
action to its tensor power which sends `b j` to `⨂ₜ i, b j`. -/
def factorPermDiagonal : Rep.trivial k G M ⟶ factorPermRep k G ι M :=
  Rep.ofHom <| (b.constr k fun j ↦ ⨂ₜ[k] _ : ι, b j).intertwiningMap_of_isIntertwiningMap _ _
    fun g v ↦ by
      have h : (factorPermRep k G ι M).ρ g ∘ₗ b.constr k (fun j ↦ ⨂ₜ[k] _ : ι, b j) =
          b.constr k fun j ↦ ⨂ₜ[k] _ : ι, b j :=
        b.ext fun j ↦ by
          rw [LinearMap.comp_apply, Basis.constr_basis, factorPermRep_ρ_tprod]
      exact (LinearMap.congr_fun h v).symm

/-- The diagonal sends the basis vector `b j` to the diagonal tensor `⨂ₜ i, b j`. -/
@[simp]
theorem factorPermDiagonal_hom_basis (j : J) :
    (factorPermDiagonal G ι b).hom (b j) = ⨂ₜ[k] _ : ι, b j :=
  b.constr_basis k _ j

variable [Finite ι]

private theorem factorPermDiagonal_hom_eq_piTensorProduct (j : J) :
    (factorPermDiagonal G ι b).hom (b j) =
      Basis.piTensorProduct (fun _ : ι ↦ b) (Function.const ι j) := by
  rw [factorPermDiagonal_hom_basis, Basis.piTensorProduct_apply]
  simp only [Function.const_apply]

private theorem exists_ρ_piTensorProduct (g : G) (w : ι → J) :
    letI := arrowAction (G := G) (A := ι) (B := J)
    ∃ u : k, (factorPermRep k G ι M).ρ g (Basis.piTensorProduct (fun _ : ι ↦ b) w) =
      u • Basis.piTensorProduct (fun _ : ι ↦ b) (g • w) := by
  let := arrowAction (G := G) (A := ι) (B := J)
  refine ⟨1, ?_⟩
  rw [one_smul, Basis.piTensorProduct_apply, Basis.piTensorProduct_apply, factorPermRep_ρ_tprod]
  simp only [arrowAction_smul_apply]

variable [Nonempty ι]

/-- **The retraction onto the constant words.** For a basis `b` of `M`, the morphism from the tensor
power to `M` with the trivial action which sends `⨂ₜ i, b j` to `b j` and the tensors of the
nonconstant words in `b` to zero. -/
def factorPermRetraction : factorPermRep k G ι M ⟶ Rep.trivial k G M :=
  letI := arrowAction (G := G) (A := ι) (B := J)
  TateCohomology.monomialRetraction (factorPermDiagonal G ι b) b
    (Basis.piTensorProduct fun _ : ι ↦ b) Function.const_injective
    (factorPermDiagonal_hom_eq_piTensorProduct G ι b) (exists_ρ_piTensorProduct G ι b)

/-- The retraction onto the constant words is a retraction of the diagonal. -/
@[reassoc (attr := simp)]
theorem factorPermDiagonal_comp_factorPermRetraction :
    factorPermDiagonal G ι b ≫ factorPermRetraction G ι b = 𝟙 _ := by
  let := arrowAction (G := G) (A := ι) (B := J)
  exact TateCohomology.comp_monomialRetraction ..

/-- The coordinates of the retraction are the coordinates at the constant words. -/
theorem repr_factorPermRetraction_hom (z : ⨂[k] _ : ι, M) (j : J) :
    b.repr ((factorPermRetraction G ι b).hom z) j =
      (Basis.piTensorProduct fun _ : ι ↦ b).repr z (Function.const ι j) := by
  classical
  let := arrowAction (G := G) (A := ι) (B := J)
  have h : b.coord j ∘ₗ (factorPermRetraction G ι b).hom.toLinearMap =
      (Basis.piTensorProduct fun _ : ι ↦ b).coord (Function.const ι j) := by
    refine (Basis.piTensorProduct fun _ : ι ↦ b).ext fun w ↦ ?_
    rw [Basis.coord_apply, Basis.repr_self, LinearMap.comp_apply, Basis.coord_apply]
    by_cases hw : w ∈ Set.range (Function.const ι)
    · obtain ⟨j', rfl⟩ := hw
      refine (congrArg (b.repr · j) (TateCohomology.monomialRetraction_hom_of_mem ..)).trans ?_
      simp [Finsupp.single_apply, Function.const_inj]
    · refine (congrArg (b.repr · j)
        (TateCohomology.monomialRetraction_hom_of_notMem (hx := hw) ..)).trans ?_
      rw [Finsupp.single_eq_of_ne fun h ↦ hw ⟨j, h⟩, map_zero, zero_apply]
  exact LinearMap.congr_fun h z

namespace TateCohomology

variable [Fintype G] [IsPretransitive G ι]

omit [Finite ι] in
/-- **Tate cohomology of a tensor power for a group of prime order.** Let `G` be a group of prime
order which permutes a nonempty set `ι` transitively, and let `b` be a basis of `M`. The diagonal
`b j ↦ ⨂ₜ i, b j` induces an isomorphism from the Tate cohomology of `M` with the trivial action to
that of the tensor power `⨂[k] _ : ι, M`, in every degree. -/
theorem isIso_map_factorPermDiagonal (hG : (Nat.card G).Prime) (n : ℤ) :
    IsIso ((tateCohomologyFunctor n).map (factorPermDiagonal G ι b)) := by
  have : Finite ι := Finite.of_surjective _ (surjective_smul G (Classical.arbitrary ι))
  let := arrowAction (G := G) (A := ι) (B := J)
  exact isIso_map_of_monomialBasis _ b (Basis.piTensorProduct fun _ : ι ↦ b)
    Function.const_injective (factorPermDiagonal_hom_eq_piTensorProduct G ι b)
    (exists_ρ_piTensorProduct G ι b)
    (fun w hw ↦ stabilizer_arrowAction_eq_bot_of_prime_card hG hw) n

/-- For `G` of prime order permuting `ι` transitively, the retraction onto the constant words
induces isomorphisms on Tate cohomology. -/
theorem isIso_map_factorPermRetraction (hG : (Nat.card G).Prime) (n : ℤ) :
    IsIso ((tateCohomologyFunctor n).map (factorPermRetraction G ι b)) := by
  have := isIso_map_factorPermDiagonal G ι b hG n
  refine IsIso.of_isIso_fac_left (f := (tateCohomologyFunctor n).map (factorPermDiagonal G ι b))
    (h := 𝟙 _) ?_
  rw [← Functor.map_comp, factorPermDiagonal_comp_factorPermRetraction,
    CategoryTheory.Functor.map_id]

variable (k M)

omit [Finite ι] in
/-- If the order of `G` is a prime which vanishes in `k`, and `G` permutes `ι` transitively, then
every Tate cohomology group of the tensor power `⨂[k] _ : ι, M` of a free module has the rank
of `M`. -/
theorem finrank_factorPermRep [Module.Free k M] (hG : (Nat.card G).Prime)
    (hk : (Nat.card G : k) = 0) (n : ℤ) :
    finrank k (tateCohomology (factorPermRep k G ι M) n) = finrank k M := by
  have : Fact (Nat.card G).Prime := ⟨hG⟩
  have := isCyclic_of_prime_card (α := G) rfl
  have := isIso_map_factorPermDiagonal G ι (Free.chooseBasis k M) hG n
  rw [← (asIso ((tateCohomologyFunctor n).map
    (factorPermDiagonal G ι (Free.chooseBasis k M)))).toLinearEquiv.finrank_eq]
  exact Rep.FiniteCyclicGroup.finrank_tateCohomology_trivial_of_isTorsionBy k M
    (fun m ↦ by rw [hk, zero_smul]) n

end TateCohomology

end TauCeti
