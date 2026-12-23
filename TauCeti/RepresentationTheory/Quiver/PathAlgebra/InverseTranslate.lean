/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.InverseTranslate.Tensor
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.StandardResolution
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

where `Tr (D(kQ))` is the Auslander–Reiten transpose of the resolution
(`TauCeti.PathAlgebra.exists_forall_nonempty_linearEquiv_arInverseTranslate_balancedTensorProduct`).
Without a choice of resolution, `τ⁻ M ≃ Ext¹_{kQ}(D(kQ), kQ) ⊗_{kQ} M`, where `kQ` acts on the
right of `Ext¹_{kQ}(D(kQ), kQ)` through right multiplication on the regular module
(`TauCeti.PathAlgebra.nonempty_linearEquiv_arInverseTranslate_regularExtTensor`).
Using also the left action of `kQ` on `Ext¹_{kQ}(D(kQ), kQ)` by precomposition through the right
`kQ`-module structure of `D(kQ)`, this is an isomorphism of `kQ`-modules
`τ⁻ M ≅ Ext¹_{kQ}(D(kQ), kQ) ⊗_{kQ} M` with the value at `M` of the tensor functor of the
`kQ`-bimodule `Ext¹_{kQ}(D(kQ), kQ)`
(`TauCeti.PathAlgebra.nonempty_iso_arInverseTranslate_bimodLeftFunctor_obj`). The isomorphisms
with `τ⁻ M` are still chosen for each `M` separately. They are a step towards the hereditary
description `τ⁻ ≅ Ext¹_{kQ}(D(kQ), kQ) ⊗_{kQ} -` of the inverse translate as a functor, through
which the preprojective algebra of `Q` is the tensor algebra of the bimodule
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

open CategoryTheory CategoryTheory.Abelian ModuleCat
open scoped ModuleCat.Algebra

universe u v w t

attribute [local instance] ModuleCat.moduleOfAlgebra ModuleCat.isScalarTower_moduleOfAlgebra

variable (k : Type u) (Q : Type v) [Field k] [Quiver.{w} Q] [Finite (Quiver.TotalPath Q)]

/-- **The inverse Auslander–Reiten translate of a path algebra is a tensor product.** For a quiver
`Q` with finitely many paths and a field `k`, the dual `D(kQ)` of the regular module has a finite
projective resolution `0 → P₁ → P₀ → D(kQ) → 0`, and for every finitely generated `kQ`-module `M`
the inverse translate `τ⁻ M` is `k`-linearly equivalent to the tensor product with `M` of the
Auslander–Reiten transpose `Tr (D(kQ))` of this resolution. -/
theorem exists_forall_nonempty_linearEquiv_arInverseTranslate_balancedTensorProduct :
    ∃ P : FiniteProjectivePresentation (ModuleCat.matlisDualOpObj k k
        (ModuleCat.of (pathAlgebra k Q)ᵐᵒᵖ (ULift.{max u v w t} (pathAlgebra k Q)))),
      Function.Injective P.p ∧ ∀ (M : ModuleCat.{max u v w t} (pathAlgebra k Q))
        [Module.Finite (pathAlgebra k Q) M],
        Nonempty (ModuleCat.arInverseTranslate.{u, max u v w, max u v w t} k k M ≃ₗ[k]
          BalancedTensorProduct k (pathAlgebra k Q) (AuslanderReitenTranspose P.p) M) := by
  have (N : ModuleCat.{max u v w t} (pathAlgebra k Q)) : HasProjectiveDimensionLE N 1 :=
    hasProjectiveDimensionLT_two_pathAlgebra N
  exact exists_forall_nonempty_linearEquiv_arInverseTranslate_balancedTensorProduct_of_hereditary
    k k (length_quotient_linearMap_self_eq_one k)

open scoped ModuleCat.LeftRegularExt in
/-- **The inverse Auslander–Reiten translate of a path algebra is tensoring with
`Ext¹_{kQ}(D(kQ), kQ)`.** For a quiver `Q` with finitely many paths and a field `k`, the inverse
translate `τ⁻ M` of every finitely generated `kQ`-module `M` is `k`-linearly equivalent to
`Ext¹_{kQ}(D(kQ), kQ) ⊗_{kQ} M`, where `kQ` acts on the right of `Ext¹_{kQ}(D(kQ), kQ)` through
right multiplication on the regular module. -/
theorem nonempty_linearEquiv_arInverseTranslate_regularExtTensor
    (M : ModuleCat.{max u v w t} (pathAlgebra k Q)) [Module.Finite (pathAlgebra k Q) M] :
    Nonempty (ModuleCat.arInverseTranslate.{u, max u v w, max u v w t} k k M ≃ₗ[k]
      BalancedTensorProduct k (pathAlgebra k Q)
        (Ext (ModuleCat.matlisDualOpObj k k
            (ModuleCat.of (pathAlgebra k Q)ᵐᵒᵖ (ULift.{max u v w t} (pathAlgebra k Q))))
          (ModuleCat.of (pathAlgebra k Q) (ULift.{max u v w t} (pathAlgebra k Q))) 1) M) := by
  have (N : ModuleCat.{max u v w t} (pathAlgebra k Q)) : HasProjectiveDimensionLE N 1 :=
    hasProjectiveDimensionLT_two_pathAlgebra N
  exact ModuleCat.nonempty_linearEquiv_arInverseTranslate_regularExtTensor_of_hereditary k k M
    (length_quotient_linearMap_self_eq_one k)

open scoped ModuleCat.LeftRegularExt in
/-- **The inverse Auslander–Reiten translate of a path algebra is tensoring with the bimodule
`Ext¹_{kQ}(D(kQ), kQ)`.** For a quiver `Q` with finitely many paths and a field `k`, the inverse
translate `τ⁻ M` of every finitely generated `kQ`-module `M` is isomorphic, as a `kQ`-module, to
`Ext¹_{kQ}(D(kQ), kQ) ⊗_{kQ} M`, the value at `M` of
`TauCeti.BalancedTensorProduct.bimodLeftFunctor` for the `kQ`-bimodule `Ext¹_{kQ}(D(kQ), kQ)`.
Here `kQ` acts on the left of `Ext¹_{kQ}(D(kQ), kQ)` through the right `kQ`-module structure of
`D(kQ)` and on the right through right multiplication on the regular module. -/
theorem nonempty_iso_arInverseTranslate_bimodLeftFunctor_obj
    (M : ModuleCat.{max u v w t} (pathAlgebra k Q)) [Module.Finite (pathAlgebra k Q) M] :
    Nonempty (ModuleCat.arInverseTranslate.{u, max u v w, max u v w t} k k M ≅
      (BalancedTensorProduct.bimodLeftFunctor (pathAlgebra k Q) (pathAlgebra k Q)
        (Abelian.ExtWithSourceAction
          (matlisDualRightRegularEnd.{max u v w t, u, u, max u v w} k k
            (A := pathAlgebra k Q))
          (ModuleCat.of (pathAlgebra k Q) (ULift.{max u v w t} (pathAlgebra k Q))) 1)).obj M) := by
  have (N : ModuleCat.{max u v w t} (pathAlgebra k Q)) : HasProjectiveDimensionLE N 1 :=
    hasProjectiveDimensionLT_two_pathAlgebra N
  exact ModuleCat.nonempty_iso_arInverseTranslate_bimodLeftFunctor_obj_of_hereditary k k M
    (length_quotient_linearMap_self_eq_one k)

end TauCeti.PathAlgebra
