/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Relative.Resolution
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.CategoryTheory.Exact.Resolution.Unbounded.Comparison
public import TauCeti.RingTheory.HochschildHomology.Bar.Resolution

/-!
# The bar complex is a relatively projective resolution

Let `A` be an algebra over a commutative ring `k`, with enveloping algebra `Aᵉ = A ⊗[k] Aᵐᵒᵖ`. The
bar complex `B•(A)` is a projective resolution of `A` over `Aᵉ` when `A` is projective over `k`
(`TauCeti.hochschildBarResolution`). With no hypothesis on `A` it is still a relatively projective
resolution: its terms `Aᵉ ⊗[k] A^{⊗n}` are extended from `k`, hence projective relative to `k`, and
it is contractible over `k`. So it can be compared with every other relatively projective
resolution of `A`, over every `k`.

## Main definitions

* `TauCeti.hochschildBarRelativeResolution`: the bar complex, as a projective resolution for the
  relative exact structure of `k → Aᵉ`.
* `TauCeti.hochschildBarRelativeResolutionComplexIso`,
  `TauCeti.hochschildBarRelativeResolutionZIso`: its complex is the bar complex, and it resolves
  `A`.
* `TauCeti.hochschildBarHomotopyEquiv`: a relatively projective resolution of `A` is homotopy
  equivalent to the bar complex over `Aᵉ`.

## References

* G. Hochschild, *Relative homological algebra*, Transactions of the American Mathematical
  Society **82** (1956), 246--269.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u

variable (k A : Type u) [CommRing k] [Ring A] [Algebra k A]

-- The action `(c ⊗ op d) • a = c * a * d` of the enveloping algebra on `A`.
attribute [local instance] instModuleTensorProductMop

/-- The bar chains are projective relative to `k`, with no hypothesis on `A`. -/
theorem isProjective_hochschildBarChains (n : ℕ) :
    (algebraMap k (A ⊗[k] Aᵐᵒᵖ)).relativeExactStructure.isProjective
      ((hochschildBarComplex k A).X n) :=
  ObjectProperty.prop_of_iso _ (hochschildBarChainsEquiv k A n).symm.toModuleIso
    (ModuleCat.isProjective_relativeExactStructure_tensorProduct k (A ⊗[k] Aᵐᵒᵖ) (⨂[k]^n A))

/-- The contracting homotopy of the bar complex, between its terms as `k`-modules. -/
private noncomputable def contraction (n : ℕ) :
    (ModuleCat.restrictScalars (algebraMap k (A ⊗[k] Aᵐᵒᵖ))).obj ((hochschildBarComplex k A).X n) ⟶
      (ModuleCat.restrictScalars (algebraMap k (A ⊗[k] Aᵐᵒᵖ))).obj
        ((hochschildBarComplex k A).X (n + 1)) :=
  ModuleCat.ofHomRestrictScalarsAlgebraMap _ (hochschildBarHomotopy k A n)

private theorem contraction_hom_apply (n : ℕ) (x : hochschildBarChains k A n) :
    (contraction k A n).hom x = hochschildBarHomotopy k A n x :=
  ModuleCat.ofHomRestrictScalarsAlgebraMap_hom_apply (S := A ⊗[k] Aᵐᵒᵖ)
    (hochschildBarHomotopy k A n) x

/-- In positive degrees, the contracting homotopy satisfies `h b' + b' h = 1`. -/
private theorem map_hochschildBarComplex_d_comp_contraction_add (n : ℕ) :
    (ModuleCat.restrictScalars (algebraMap k (A ⊗[k] Aᵐᵒᵖ))).map
          ((hochschildBarComplex k A).d (n + 1) n) ≫ contraction k A n +
      contraction k A (n + 1) ≫ (ModuleCat.restrictScalars (algebraMap k (A ⊗[k] Aᵐᵒᵖ))).map
          ((hochschildBarComplex k A).d (n + 2) (n + 1)) = 𝟙 _ := by
  rw [hochschildBarComplex_d, hochschildBarComplex_d]
  refine ModuleCat.hom_ext (LinearMap.ext fun (x : hochschildBarChains k A (n + 1)) ↦ ?_)
  -- The composites in `ModuleCat k` are definitionally composites of the underlying maps.
  exact (add_comm _ _).trans <|
    (congrArg₂ (fun y z : hochschildBarChains k A (n + 1) ↦ y + z)
      (congrArg (hochschildBarBoundary k A (n + 1)) (contraction_hom_apply k A (n + 1) x))
      (contraction_hom_apply k A n (hochschildBarBoundary k A n x))).trans
        (hochschildBarBoundary_hochschildBarHomotopy_add_hochschildBarHomotopy x)

/-- **The bar complex as a relatively projective resolution** of `A` over its enveloping algebra,
for every algebra `A` over every commutative ring `k`. -/
noncomputable def hochschildBarRelativeResolution :
    (algebraMap k (A ⊗[k] Aᵐᵒᵖ)).relativeExactStructure.ProjectiveResolution :=
  (algebraMap k (A ⊗[k] Aᵐᵒᵖ)).relativeProjectiveResolution (hochschildBarComplex k A)
    (isProjective_hochschildBarChains k A) (contraction k A)
    (map_hochschildBarComplex_d_comp_contraction_add k A)

/-- The complex of the relatively projective bar resolution is the bar complex. -/
noncomputable def hochschildBarRelativeResolutionComplexIso :
    (hochschildBarRelativeResolution k A).complex ≅ hochschildBarComplex k A :=
  (algebraMap k (A ⊗[k] Aᵐᵒᵖ)).relativeProjectiveResolutionComplexIso _ _
    (map_hochschildBarComplex_d_comp_contraction_add k A)

/-- The relatively projective bar resolution resolves `A`. -/
noncomputable def hochschildBarRelativeResolutionZIso :
    (hochschildBarRelativeResolution k A).Z 0 ≅ ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) A :=
  (algebraMap k (A ⊗[k] Aᵐᵒᵖ)).relativeProjectiveResolutionZIso _ _
    (map_hochschildBarComplex_d_comp_contraction_add k A) (hochschildBarπ k A)

/-- Under these identifications, the first deflation of the relatively projective bar resolution is
the multiplication `A ⊗ A → A`. -/
theorem π_zero_comp_hochschildBarRelativeResolutionZIso_hom :
    (hochschildBarRelativeResolution k A).π 0 ≫ (hochschildBarRelativeResolutionZIso k A).hom =
      (hochschildBarRelativeResolutionComplexIso k A).hom.f 0 ≫ (hochschildBarπ k A).f 0 :=
  (algebraMap k (A ⊗[k] Aᵐᵒᵖ)).π_zero_comp_relativeProjectiveResolutionZIso_hom _ _
    (map_hochschildBarComplex_d_comp_contraction_add k A) (hochschildBarπ k A)

variable {k A}

/-- Every relatively projective resolution of `A` over its enveloping algebra is homotopy equivalent
to the bar complex. -/
noncomputable def hochschildBarHomotopyEquiv
    (r : (algebraMap k (A ⊗[k] Aᵐᵒᵖ)).relativeExactStructure.ProjectiveResolution)
    (e : r.Z 0 ≅ ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) A) :
    HomotopyEquiv r.complex (hochschildBarComplex k A) :=
  (r.homotopyEquiv _ (e ≪≫ (hochschildBarRelativeResolutionZIso k A).symm)).trans
    (.ofIso (hochschildBarRelativeResolutionComplexIso k A))

/-- The comparison with the bar complex is compatible with the augmentations to `A`. By
`TauCeti.ExactStructure.ProjectiveResolution.liftHomotopy`, this determines it up to homotopy. -/
theorem hochschildBarHomotopyEquiv_hom_f_zero_comp_hochschildBarπ
    (r : (algebraMap k (A ⊗[k] Aᵐᵒᵖ)).relativeExactStructure.ProjectiveResolution)
    (e : r.Z 0 ≅ ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) A) :
    (hochschildBarHomotopyEquiv r e).hom.f 0 ≫ (hochschildBarπ k A).f 0 = r.π 0 ≫ e.hom := by
  let e' := e ≪≫ (hochschildBarRelativeResolutionZIso k A).symm
  have h : (hochschildBarHomotopyEquiv r e).hom =
      r.lift (hochschildBarRelativeResolution k A) e'.hom ≫
        (hochschildBarRelativeResolutionComplexIso k A).hom :=
    congrArg (· ≫ (hochschildBarRelativeResolutionComplexIso k A).hom)
      (r.homotopyEquiv_hom (hochschildBarRelativeResolution k A) e')
  rw [h, HomologicalComplex.comp_f, Category.assoc,
    ← π_zero_comp_hochschildBarRelativeResolutionZIso_hom,
    ExactStructure.ProjectiveResolution.lift_f_zero_comp_π_assoc]
  simp [e']

end TauCeti
