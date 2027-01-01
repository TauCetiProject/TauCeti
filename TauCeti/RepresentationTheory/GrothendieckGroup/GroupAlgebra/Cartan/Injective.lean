/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.AsModule
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Cartan.Nonsingular
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Artinian
import TauCeti.Algebra.Module.ProjectiveCover.LabelledCovers
import TauCeti.RepresentationTheory.AsModule.Projective
import TauCeti.RepresentationTheory.BrauerNesbitt
import TauCeti.RepresentationTheory.GrothendieckGroup.Cartan.ProjectiveCover
import TauCeti.RepresentationTheory.GrothendieckGroup.CompositionFactors

/-!
# Projective modules over a finite group algebra are determined by their composition factors

Let `k` be a field and `G` a finite group. The Cartan matrix of `k[G]` has nonzero determinant
(`TauCeti.det_cartanMatrix_ne_zero`), so the Cartan map `K₀(proj k[G]) → G₀(k[G])` is injective.
Hence two finitely generated projective `k[G]`-modules with the same composition factors, counted
with multiplicity, are isomorphic. By the Brauer–Nesbitt theorem this also holds for two projective
representations with the same characteristic polynomials.

Projectivity cannot be dropped: if `p` divides `|G|` and `k` has characteristic `p`, then `k[G]` is
not semisimple, and a module that is not semisimple has the composition factors of its
semisimplification. The injectivity is special to group algebras: over a general finite-dimensional
algebra the Cartan matrix may be singular.

## Main results

* `TauCeti.cartanMap_injective`: the Cartan map of `k[G]` is injective.
* `TauCeti.nonempty_linearEquiv_iff_jordanHolderMultiplicity_eq_of_projective`: finitely generated
  projective `k[G]`-modules are isomorphic if and only if they have the same composition factors.
* `Representation.nonempty_equiv_iff_charpoly_eq_of_projective`: projective representations over `k`
  are equivalent if and only if they have the same characteristic polynomials.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Springer GTM 42 (1977), §16.1.
* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge University Press (2016),
  Section 10.3.
-/

public section

open CategoryTheory
open scoped MonoidAlgebra

namespace TauCeti

universe u

variable {k G : Type u} [Field k] [Group G] [Finite G]

/-- **The Cartan map of a finite group algebra is injective**, over any field. -/
theorem cartanMap_injective : Function.Injective (cartanMap k[G]) := by
  have : IsArtinianRing k[G] := .of_finite k _
  obtain ⟨n, ⟨D⟩⟩ := LabelledCovers.exists_fin.{u, u} k[G]
  let S (i : Fin n) : FGModuleCat.{u} k[G] := .of k[G] (D.L i)
  let P (i : Fin n) : (finiteProjectiveModules k[G]).FullSubcategory :=
    ⟨D.P i, finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩⟩
  have hS (i : Fin n) : IsSimpleModule k[G] (S i) := inferInstanceAs (IsSimpleModule k[G] (D.L i))
  have hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[G]] S j) :=
    fun i j hij ↦ ⟨fun e ↦ hij (D.distinct i j ⟨e.toModuleIso⟩)⟩
  have hSexhaustive : IsExhaustiveSimpleFamily S := (isExhaustiveSimpleFamily_iff S).mpr fun M hM ↦
    have : Simple (ModuleCat.of k[G] M) := inferInstance
    (D.complete (ModuleCat.of k[G] M)).imp fun _ ⟨e⟩ ↦ ⟨e.toLinearEquiv⟩
  have hf (i : Fin n) : IsProjectiveCover (P := (P i).obj) (M := S i) (D.projection i).hom :=
    D.cover i
  have hind (i : Fin n) : IsIndecomposableModule k[G] (P i).obj := (hf i).isIndecomposableModule
  have hPnoniso :=
    pairwise_isEmpty_linearEquiv_of_isProjectiveCover (P := P) hSnoniso hSexhaustive hf
  have hPexhaustive :=
    isExhaustiveIndecomposableProjectiveFamily_of_isProjectiveCover (P := P) hSnoniso hSexhaustive
      hf
  have hdet := det_cartanMatrix_ne_zero P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive
  rw [cartanMatrix_eq_toMatrix] at hdet
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  have h := LinearMap.toMatrix_mulVec_repr
    (indecomposableProjectiveClassBasis P hind hPnoniso hPexhaustive)
    (simpleClassBasis S hSnoniso hSexhaustive) (cartanMap k[G]).toIntLinearMap x
  rw [AddMonoidHom.coe_toIntLinearMap, hx, map_zero, FunLike.coe_zero] at h
  exact (EmbeddingLike.map_eq_zero_iff (f := Module.Basis.repr _)).mp
    (DFunLike.coe_injective (Matrix.eq_zero_of_mulVec_eq_zero hdet h))

/-- **Projective modules are determined by their composition factors.** Two finitely generated
projective modules over the group algebra of a finite group over a field are isomorphic if and only
if every simple module has the same multiplicity as a composition factor of both. -/
theorem nonempty_linearEquiv_iff_jordanHolderMultiplicity_eq_of_projective {P Q : Type*}
    [AddCommGroup P] [Module k[G] P] [Module.Finite k[G] P] [Module.Projective k[G] P]
    [AddCommGroup Q] [Module k[G] Q] [Module.Finite k[G] Q] [Module.Projective k[G] Q] :
    Nonempty (P ≃ₗ[k[G]] Q) ↔ ∀ (S : Type u) [AddCommGroup S] [Module k[G] S]
      [IsSimpleModule k[G] S],
        jordanHolderMultiplicity k[G] P S = jordanHolderMultiplicity k[G] Q S := by
  have : IsArtinianRing k[G] := .of_finite k _
  refine ⟨fun ⟨e⟩ S _ _ _ ↦ jordanHolderMultiplicity_eq_of_linearEquiv e S, fun h ↦ ?_⟩
  have := Module.Finite.small.{u} k[G] P
  have := Module.Finite.small.{u} k[G] Q
  let eP := Shrink.linearEquiv.{u} k[G] P
  let eQ := Shrink.linearEquiv.{u} k[G] Q
  have := Module.Finite.equiv eP.symm
  have := Module.Finite.equiv eQ.symm
  have := Module.Projective.of_equiv eP.symm
  have := Module.Projective.of_equiv eQ.symm
  let P' : (finiteProjectiveModules k[G]).FullSubcategory :=
    ⟨ModuleCat.of k[G] (Shrink.{u} P), finiteProjectiveModules_iff.mpr ⟨‹_›, ‹_›⟩⟩
  let Q' : (finiteProjectiveModules k[G]).FullSubcategory :=
    ⟨ModuleCat.of k[G] (Shrink.{u} Q), finiteProjectiveModules_iff.mpr ⟨‹_›, ‹_›⟩⟩
  have hPQ : (ExactK0.of.{u} P' : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) =
      ExactK0.of.{u} Q' := by
    apply cartanMap_injective
    rw [cartanMap_of, cartanMap_of]
    refine (ExactK0.of_eq_of_iff_jordanHolderMultiplicity_eq
      (FGModuleCat.of k[G] (Shrink.{u} P)) (FGModuleCat.of k[G] (Shrink.{u} Q))).mpr fun S hS ↦ ?_
    exact (jordanHolderMultiplicity_eq_of_linearEquiv eP S).trans
      ((h S).trans (jordanHolderMultiplicity_eq_of_linearEquiv eQ.symm S))
  obtain ⟨e⟩ := ExactK0.of_eq_of_iff_nonempty_linearEquiv.mp hPQ
  exact ⟨eP.symm.trans (e.trans eQ)⟩

end TauCeti

namespace Representation

universe u

section SameUniverse

variable {k G : Type u} [Field k] [Group G] [Finite G] {V W : Type*}
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]

/-- `Representation.nonempty_equiv_iff_charpoly_eq_of_projective` for a group in the universe of
`k`. -/
private theorem nonempty_equiv_iff_charpoly_eq_of_projective_aux (ρ : Representation k G V)
    (σ : Representation k G W) [Module.Projective k[G] ρ.asModule]
    [Module.Projective k[G] σ.asModule] :
    Nonempty (ρ.Equiv σ) ↔ ∀ g, (ρ g).charpoly = (σ g).charpoly := by
  refine ⟨fun ⟨e⟩ ↦ e.charpoly_apply_eq, fun h ↦ ?_⟩
  rw [TauCeti.Representation.nonempty_equiv_iff,
    TauCeti.nonempty_linearEquiv_iff_jordanHolderMultiplicity_eq_of_projective,
    ← TauCeti.nonempty_linearEquiv_semisimplification_iff_jordanHolderMultiplicity_eq,
    TauCeti.nonempty_linearEquiv_semisimplification_iff_charpoly_eq (k := k)]
  intro a
  rw [charpoly_lsmul_asModule, charpoly_lsmul_asModule,
    charpoly_asAlgebraHom_eq_of_charpoly_eq ρ σ h]

end SameUniverse

variable {k : Type u} {G : Type*} [Field k] [Group G] [Finite G] {V W : Type*}
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]

/-- **Projective representations are determined by their characteristic polynomials**, over any
field. In characteristic `p` the characters alone do not suffice: they vanish on a sum of `p` copies
of a module. -/
theorem nonempty_equiv_iff_charpoly_eq_of_projective (ρ : Representation k G V)
    (σ : Representation k G W) [Module.Projective k[G] ρ.asModule]
    [Module.Projective k[G] σ.asModule] :
    Nonempty (ρ.Equiv σ) ↔ ∀ g, (ρ g).charpoly = (σ g).charpoly := by
  refine ⟨fun ⟨e⟩ ↦ e.charpoly_apply_eq, fun h ↦ ?_⟩
  -- Restrict along an isomorphism onto `G` from a group in the universe of `k`.
  let φ : Shrink.{u} G ≃* G := Shrink.mulEquiv
  have : Finite (Shrink.{u} G) := .of_equiv G (equivShrink.{u} G)
  have := ρ.moduleProjective_asModule_comp_of_injective φ.toMonoidHom φ.injective
  have := σ.moduleProjective_asModule_comp_of_injective φ.toMonoidHom φ.injective
  obtain ⟨e⟩ := (nonempty_equiv_iff_charpoly_eq_of_projective_aux (ρ.comp φ.toMonoidHom)
    (σ.comp φ.toMonoidHom)).mpr fun g ↦ h (φ g)
  exact ⟨.mk e.toLinearEquiv fun g ↦ by simpa using e.isIntertwining' (φ.symm g)⟩

end Representation
