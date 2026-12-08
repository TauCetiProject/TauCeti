/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.InverseTranslate.Tensor
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.StandardResolution
import TauCeti.CategoryTheory.Abelian.GlobalDimension
import TauCeti.RingTheory.GlobalDimension.MulOpposite
import TauCeti.RingTheory.MatlisDuality.Semilocal

/-!
# The inverse Auslander–Reiten translate of a path algebra

Let `Q` be a quiver with finitely many paths, that is a finite quiver without oriented cycles, and
`k` a field, so that the path algebra `kQ` is a finite-dimensional hereditary algebra
(`TauCeti.hasProjectiveDimensionLT_two_pathAlgebra`). With the duality `D = Hom_k(-, k)`, the dual
`D(kQ)` of the regular module has a projective resolution `0 → P₁ → P₀ → D(kQ) → 0` by finitely
generated projective modules, and the inverse Auslander–Reiten translate of every finitely
generated `kQ`-module `M` is

`τ⁻ M ≃ Ext¹_{kQ}(D(kQ), M) ≃ Tr (D(kQ)) ⊗_{kQ} M`,

where `Tr (D(kQ)) ≃ Ext¹_{kQ}(D(kQ), kQ)` is the Auslander–Reiten transpose of the resolution
(`TauCeti.PathAlgebra.exists_forall_nonempty_linearEquiv_arInverseTranslate_balancedTensorProduct`).
These are `k`-linear equivalences constructed for each `M` separately. They are a step towards the
hereditary description `τ⁻ ≅ Ext¹_{kQ}(D(kQ), kQ) ⊗_{kQ} -` of the inverse translate as a functor,
through which the preprojective algebra of `Q` is the tensor algebra of the bimodule
`Ext¹_{kQ}(D(kQ), kQ)`.

## References

* J. Grant, *The Nakayama automorphism of a self-injective preprojective algebra*,
  https://arxiv.org/abs/1906.11817, Proposition 2.5.
* W. Crawley-Boevey, *Preprojective algebras, differential operators and a Conze embedding for
  deformations of Kleinian singularities*, Comment. Math. Helv. 74 (1999), Lemma 2.2.
* C. M. Ringel, *The preprojective algebra of a quiver*, in *Algebras and modules II*, CMS Conf.
  Proc. 24 (1998), 467--480.
-/

public section

namespace TauCeti.PathAlgebra

open CategoryTheory
open scoped ModuleCat.Algebra

universe u v w t

attribute [local instance] ModuleCat.moduleOfAlgebra ModuleCat.isScalarTower_moduleOfAlgebra

variable (k : Type u) (Q : Type v) [Field k] [Quiver.{w} Q] [Finite (Quiver.TotalPath Q)]

/-- **The inverse Auslander–Reiten translate of a path algebra is a tensor product.** For a quiver
`Q` with finitely many paths and a field `k`, the dual `D(kQ)` of the regular module has a finite
projective resolution `0 → P₁ → P₀ → D(kQ) → 0`, and for every finitely generated `kQ`-module `M`
the inverse translate `τ⁻ M` is `k`-linearly equivalent to the tensor product with `M` of the
Auslander–Reiten transpose `Tr (D(kQ)) = Ext¹_{kQ}(D(kQ), kQ)` of this resolution. -/
theorem exists_forall_nonempty_linearEquiv_arInverseTranslate_balancedTensorProduct :
    ∃ P : FiniteProjectivePresentation (ModuleCat.matlisDualOpObj k k
        (ModuleCat.of (pathAlgebra k Q)ᵐᵒᵖ (ULift.{max u v w t} (pathAlgebra k Q)))),
      Function.Injective P.p ∧ ∀ (M : ModuleCat.{max u v w t} (pathAlgebra k Q))
        [Module.Finite (pathAlgebra k Q) M],
        Nonempty (ModuleCat.arInverseTranslate.{u, max u v w, max u v w t} k k M ≃ₗ[k]
          BalancedTensorProduct k (pathAlgebra k Q) (AuslanderReitenTranspose P.p) M) := by
  have hl (N : ModuleCat.{max u v w t} (pathAlgebra k Q)) : HasProjectiveDimensionLE N 1 :=
    hasProjectiveDimensionLT_two_pathAlgebra N
  -- Right modules have projective dimension at most one too, by Auslander's equality of left and
  -- right global dimension.
  have hA : globalDimension.{max u v w t} (pathAlgebra k Q)ᵐᵒᵖ ≤ 1 := by
    rw [globalDimension_mulOpposite_of_moduleFinite.{max u v w t} k (pathAlgebra k Q)]
    exact (Abelian.globalDimension_le_iff_hasProjectiveDimensionLE _ 1).2 hl
  have := (Abelian.globalDimension_le_iff_hasProjectiveDimensionLE _ 1).1 hA
  obtain ⟨P, hP⟩ :=
    ModuleCat.exists_finiteProjectivePresentation_matlisDualOpObj_injective_p.{max u v w t, u}
      k k (A := pathAlgebra k Q)
  exact ⟨P, hP, fun M _ ↦
    ModuleCat.nonempty_linearEquiv_arInverseTranslate_balancedTensorProduct.{max u v w t, u}
      k k P hP M (length_quotient_linearMap_self_eq_one k)⟩

end TauCeti.PathAlgebra
