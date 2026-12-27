/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RepresentationTheory.Rep.Iso
public import Mathlib.RepresentationTheory.Rep.Res
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic
import TauCeti.Algebra.MonoidAlgebra.Exactness
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.OfMulAction

/-!
# The augmentation ideal and the augmentation sequence

For a monoid `G` and a ring `k`, the **augmentation** `k[G] ⟶ k` sends a monoid ring element to
the sum of its coefficients, and its kernel `I_G` is the **augmentation ideal**, here taken as a
representation of `G`. The **augmentation sequence** `0 ⟶ I_G ⟶ k[G] ⟶ k ⟶ 0` is short exact, and
stays short exact after restriction along any monoid homomorphism. The comparison with the
module-theoretic kernel and the action of `k[G]` on `I_G` take `k` commutative, and only the
spanning statement `TauCeti.AugmentationIdeal.span_range_singleSub_eq_top` takes `G` a group.

Nothing here mentions cohomology: the cohomological consequences live in
`TauCeti.RepresentationTheory.Homological.TateCohomology.Augmentation`, which imports this file.

## Main definitions

* `Rep.augmentation`: the augmentation `k[G] ⟶ k`.
* `Rep.augmentationIdeal`: the augmentation ideal `I_G`, the kernel of the augmentation.
* `Rep.augmentationSES`: the short exact sequence `I_G ⟶ k[G] ⟶ k`.
* `Rep.augmentationιIsKernel`: the augmentation ideal is a kernel of the augmentation.
* `Rep.augmentationKerIso`: the module-theoretic kernel of the monoid-ring augmentation is the
  categorical augmentation ideal.

## Main statements

* `Rep.augmentationSES_shortExact`, `Rep.augmentationSES_res_shortExact`: the augmentation
  sequence is short exact, also after restriction along a monoid homomorphism.
* `Rep.projective_augmentationSES_X₂`: its middle term is projective when `k[G]` is, for
  example when `G` is a group.
* `Representation.augmentationToTrivial`, `Representation.ker_augmentationToTrivial`: the
  augmentation `k[G] → k` as a surjection of `k[G]`-modules onto the trivial module, with kernel
  the augmentation ideal.
* `TauCeti.AugmentationIdeal.exact_augmentationι_augmentation`: the augmentation sequence is
  exact on underlying elements.
* `TauCeti.AugmentationIdeal.singleSub`, `TauCeti.AugmentationIdeal.ι_singleSub`:
  an element mapping to
  `[g] a - [1] a` and its image under the inclusion.
* `TauCeti.AugmentationIdeal.ρ_singleSub`, `TauCeti.AugmentationIdeal.singleSub_one`:
  the action of `G` and the value at the identity.
* `TauCeti.AugmentationIdeal.ι_asAlgebraHom_singleSub`: the action of `r ∈ k[G]` on
  `[g] a - [1] a`, computed in `k[G]`.
* `TauCeti.AugmentationIdeal.span_range_singleSub_eq_top`: if the `σ i` generate `G`, the
  elements `[σ i] - 1` span `I_G` as a `k[G]`-module.
* `TauCeti.AugmentationIdeal.sum_smul_singleSub`,
  `TauCeti.AugmentationIdeal.span_range_singleSub_one_eq_top`: for any monoid `G`, an element of
  `I_G` with coefficients `y_g` in `k[G]` is `∑_g y_g • ([g] - 1)`, so the `[g] - 1` span `I_G`
  over `k`.
* `Rep.augmentationι_comp_augmentation_apply`, `Rep.augmentationι_hom_mem_ker`: the augmentation
  vanishes on the augmentation ideal, which lies in the kernel of the coefficient sum.
* `TauCeti.AugmentationIdeal.sum_coeff_augmentationι`: the coefficients of an augmentation-ideal
  element sum to zero.

## References

* J. S. Milne, *Class Field Theory*, Chapter II, proof of Theorem 3.11.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, (3.1.4).
* The same construction appears in `ClassFieldTheory/Cohomology/AugmentationModule.lean` in
  `kbuzzard/ClassFieldTheory`, commit `ccc3323c6750abca25b49b35106f54eb3a398509` (Apache-2.0);
  it is reimplemented here on Mathlib's `Rep` API rather than copied.
-/

public noncomputable section

universe u

open CategoryTheory Limits

namespace Rep

section Monoid

variable (k G : Type u) [Monoid G]

section Ring

variable [Ring k]

/-- The **augmentation** `k[G] ⟶ k`, the map of representations sending a monoid ring element to
the sum of its coefficients; it is the map out of the left regular representation attached to
`1 : k`. -/
abbrev augmentation : leftRegular k G ⟶ trivial k G k := leftRegularHom (trivial k G k) 1

/-- The augmentation of representations is the coefficient sum
`MonoidAlgebra.augmentation`. -/
theorem augmentation_hom_apply (w : MonoidAlgebra k G) :
    (augmentation k G).hom w = MonoidAlgebra.augmentation k G w := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single g r => simp [MonoidAlgebra.augmentation_single]

/-- The augmentation is surjective. -/
instance augmentation_epi : Epi (augmentation k G) :=
  (epi_iff_surjective _).2 fun r ↦ ⟨.single 1 r, by simp⟩

/-- The **augmentation ideal** `I_G`, the kernel of the augmentation `k[G] ⟶ k`, as a
representation of `G`. The body is exposed because the endpoints of the connecting homomorphism
built from `augmentationSES` appear in downstream statement types. -/
@[expose] def augmentationIdeal : Rep k G := kernel (augmentation k G)

/-- The inclusion of the augmentation ideal into the left regular representation. -/
def augmentationι : augmentationIdeal k G ⟶ leftRegular k G := kernel.ι (augmentation k G)

/-- The inclusion of the augmentation ideal is a monomorphism. -/
instance augmentationι_mono : Mono (augmentationι k G) :=
  inferInstanceAs (Mono (kernel.ι (augmentation k G)))

/-- The inclusion of the augmentation ideal followed by the augmentation is zero. -/
@[reassoc (attr := simp)]
theorem augmentationι_comp_augmentation : augmentationι k G ≫ augmentation k G = 0 :=
  kernel.condition (augmentation k G)

/-- The augmentation vanishes on the augmentation ideal, pointwise. -/
theorem augmentationι_comp_augmentation_apply (x : augmentationIdeal k G) :
    (augmentation k G).hom ((augmentationι k G).hom x) = 0 := by
  rw [← Representation.IntertwiningMap.comp_apply, ← hom_comp, augmentationι_comp_augmentation,
    zero_hom, Representation.IntertwiningMap.coe_zero, Pi.zero_apply]

/-- The inclusion of the augmentation ideal lands in the kernel of the coefficient sum
`MonoidAlgebra.augmentation`. -/
theorem augmentationι_hom_mem_ker (x : augmentationIdeal k G) :
    (augmentationι k G).hom x ∈ RingHom.ker (MonoidAlgebra.augmentation k G) := by
  rw [RingHom.mem_ker, ← augmentation_hom_apply, augmentationι_comp_augmentation_apply]

/-- The inclusion of the augmentation ideal is a kernel of the augmentation. -/
def augmentationιIsKernel :
    IsLimit (KernelFork.ofι (augmentationι k G) (augmentationι_comp_augmentation k G)) :=
  kernelIsKernel (augmentation k G)

/-- The **augmentation sequence** `I_G ⟶ k[G] ⟶ k`. The body is exposed for the same reason as
`augmentationIdeal`: downstream statements name the endpoints of its connecting homomorphism. -/
@[expose] def augmentationSES : ShortComplex (Rep k G) :=
  ShortComplex.kernelSequence (augmentation k G)

/-- The augmentation sequence has maps the inclusion of the augmentation ideal and the
augmentation. -/
theorem augmentationSES_def :
    augmentationSES k G = ShortComplex.mk (augmentationι k G) (augmentation k G)
      (augmentationι_comp_augmentation k G) :=
  (rfl)

/-- The first term of the augmentation sequence is the augmentation ideal. -/
@[simp]
theorem augmentationSES_X₁ : (augmentationSES k G).X₁ = augmentationIdeal k G := (rfl)

/-- The middle term of the augmentation sequence is the left regular representation. -/
@[simp]
theorem augmentationSES_X₂ : (augmentationSES k G).X₂ = leftRegular k G := (rfl)

/-- The last term of the augmentation sequence is the trivial representation on `k`. -/
@[simp]
theorem augmentationSES_X₃ : (augmentationSES k G).X₃ = trivial k G k := (rfl)

/-- The first map of the augmentation sequence is the inclusion of the augmentation ideal. -/
@[simp]
theorem augmentationSES_f : (augmentationSES k G).f = augmentationι k G := (rfl)

/-- The second map of the augmentation sequence is the augmentation. -/
@[simp]
theorem augmentationSES_g : (augmentationSES k G).g = augmentation k G := (rfl)

/-- The augmentation sequence is short exact. -/
theorem augmentationSES_shortExact : (augmentationSES k G).ShortExact where
  exact := ShortComplex.kernelSequence_exact (augmentation k G)
  mono_f := augmentationι_mono k G
  epi_g := augmentation_epi k G

/-- The augmentation sequence stays short exact after restriction along any monoid homomorphism
`f : H →* G`. -/
theorem augmentationSES_res_shortExact {H : Type*} [Monoid H] (f : H →* G) :
    ((augmentationSES k G).map (resFunctor f)).ShortExact :=
  (augmentationSES_shortExact k G).map_of_exact (resFunctor f)

end Ring

section CommRing

variable [CommRing k]

/-- The inclusion `I_G → k[G]` of the module-theoretic augmentation kernel, as a morphism to the
left regular representation. -/
private def augmentationKerToLeftRegular :
    ofModuleMonoidAlgebra.obj (ModuleCat.of (MonoidAlgebra k G)
      (RingHom.ker (MonoidAlgebra.augmentation k G))) ⟶ leftRegular k G :=
  ConcreteCategory.ofHom
  { toFun x := ((RestrictScalars.addEquiv k (MonoidAlgebra k G) _ x :
      RingHom.ker (MonoidAlgebra.augmentation k G)) : MonoidAlgebra k G)
    map_add' _ _ := rfl
    map_smul' r x := (congrArg Subtype.val
      (RestrictScalars.addEquiv_map_smul k (MonoidAlgebra k G)
        (RingHom.ker (MonoidAlgebra.augmentation k G)) r x)).trans
      (Algebra.smul_def r _).symm
    -- Both actions are left multiplication by `single h 1`; the closing `rfl`s identify the
    -- representations `ofModule I_G` and `ofMulAction k G G` with the actions of the objects
    -- `ofModuleMonoidAlgebra.obj I_G` and `leftRegular k G`, which are these by definition.
    isIntertwining' h := LinearMap.ext fun x ↦
      (congrArg (fun y ↦ ((RestrictScalars.addEquiv k (MonoidAlgebra k G) _ y :
          RingHom.ker (MonoidAlgebra.augmentation k G)) : MonoidAlgebra k G))
        ((Representation.ofModule_asAlgebraHom_apply_apply
          (RingHom.ker (MonoidAlgebra.augmentation k G)) (MonoidAlgebra.single h 1)
            x).symm.trans
          (by rw [Representation.asAlgebraHom_single_one]; rfl))).symm.trans
      (Representation.leftRegular_apply_eq_single_mul h _).symm }

/-- The representation attached to the module-theoretic augmentation kernel of `k[G]` is the
categorical augmentation ideal `Rep.augmentationIdeal k G`. -/
def augmentationKerIso :
    ofModuleMonoidAlgebra.obj (ModuleCat.of (MonoidAlgebra k G)
      (RingHom.ker (MonoidAlgebra.augmentation k G))) ≅ augmentationIdeal k G :=
  let l := KernelFork.IsLimit.lift' (augmentationιIsKernel k G)
    (augmentationKerToLeftRegular k G) (by
    ext x
    exact (augmentation_hom_apply k G _).trans
      (RestrictScalars.addEquiv k (MonoidAlgebra k G) _ x).property)
  have : Mono (augmentationKerToLeftRegular k G) := (Rep.mono_iff_injective _).2 fun x y h ↦
    (RestrictScalars.addEquiv k (MonoidAlgebra k G) _).injective (Subtype.ext h)
  have : Mono l.val := mono_of_mono_fac l.property
  have : Epi l.val := (Rep.epi_iff_surjective _).2 fun y ↦
    ⟨(RestrictScalars.addEquiv k (MonoidAlgebra k G)
      (RingHom.ker (MonoidAlgebra.augmentation k G))).symm ⟨_, augmentationι_hom_mem_ker k G y⟩,
      (Rep.mono_iff_injective (augmentationι k G)).1 inferInstance <|
        (ConcreteCategory.comp_apply l.val (augmentationι k G) _).symm.trans
          (ConcreteCategory.congr_hom l.property _)⟩
  have : IsIso l.val := isIso_of_mono_of_epi _
  asIso l.val

/-- The augmentation-kernel isomorphism is compatible with the inclusions into the monoid ring. -/
@[simp]
theorem augmentationι_augmentationKerIso_hom_apply
    (x : (ofModuleMonoidAlgebra.obj (ModuleCat.of (MonoidAlgebra k G)
      (RingHom.ker (MonoidAlgebra.augmentation k G)))).V) :
    (augmentationι k G).hom ((augmentationKerIso k G).hom x) =
      ((RestrictScalars.addEquiv k (MonoidAlgebra k G)
        (RingHom.ker (MonoidAlgebra.augmentation k G)) x :
          RingHom.ker (MonoidAlgebra.augmentation k G)) : MonoidAlgebra k G) := by
  simp only [augmentationKerIso, asIso_hom]
  have hzero : augmentationKerToLeftRegular k G ≫ augmentation k G = 0 := by
    ext y
    exact (augmentation_hom_apply k G _).trans
      (RestrictScalars.addEquiv k (MonoidAlgebra k G) _ y).property
  have h := (KernelFork.IsLimit.lift' (augmentationιIsKernel k G)
    (augmentationKerToLeftRegular k G) hzero).property
  have h' : (KernelFork.IsLimit.lift' (augmentationιIsKernel k G)
      (augmentationKerToLeftRegular k G) hzero).val ≫ augmentationι k G =
      augmentationKerToLeftRegular k G := by
    simpa only [Fork.ι_ofι] using h
  exact (ConcreteCategory.comp_apply _ _ x).symm.trans
    ((ConcreteCategory.congr_hom h' x).trans rfl)

end CommRing

end Monoid

/-- The middle term of the augmentation sequence is projective if the left regular representation
is projective, for example for a group. -/
instance projective_augmentationSES_X₂ (k G : Type u) [Ring k] [Monoid G]
    [Projective (leftRegular k G)] : Projective (augmentationSES k G).X₂ :=
  inferInstanceAs (Projective (leftRegular k G))

end Rep

namespace Representation

variable {k G : Type*} [CommSemiring k] [Monoid G]

section Augmentation

variable (k G)

/-- The augmentation `k[G] → k` as a map of `k[G]`-modules onto the module of the trivial
representation on `k`, `x ↦ x • 1`. -/
def augmentationToTrivial : MonoidAlgebra k G →ₗ[MonoidAlgebra k G] (trivial k G k).asModule :=
  LinearMap.toSpanSingleton _ _ ((trivial k G k).asModuleEquiv.symm 1)

/-- `Representation.augmentationToTrivial` is the augmentation on the underlying space `k`. -/
theorem asModuleEquiv_augmentationToTrivial (x : MonoidAlgebra k G) :
    (trivial k G k).asModuleEquiv (augmentationToTrivial k G x) =
      MonoidAlgebra.augmentation k G x := by
  simp [augmentationToTrivial, trivial_asModule_smul]

/-- The augmentation onto the trivial module is surjective. -/
theorem augmentationToTrivial_surjective : Function.Surjective (augmentationToTrivial k G) :=
  fun v ↦ ⟨MonoidAlgebra.single 1 ((trivial k G k).asModuleEquiv v),
    (trivial k G k).asModuleEquiv.injective (by simp [asModuleEquiv_augmentationToTrivial])⟩

/-- The kernel of the augmentation onto the trivial module is the augmentation ideal, the kernel
of the ring homomorphism `MonoidAlgebra.augmentation`. -/
theorem ker_augmentationToTrivial :
    LinearMap.ker (augmentationToTrivial k G) = RingHom.ker (MonoidAlgebra.augmentation k G) := by
  ext x
  rw [LinearMap.mem_ker, RingHom.mem_ker, ← (trivial k G k).asModuleEquiv.map_eq_zero_iff,
    asModuleEquiv_augmentationToTrivial]

end Augmentation

end Representation

namespace TauCeti.AugmentationIdeal

open _root_.Rep

section Monoid

variable (k G : Type u) [Ring k] [Monoid G]

/-- The augmentation sequence `I_G → k[G] → k` is exact on underlying elements: an element of
`k[G]` has coefficient sum zero exactly when it lies in the image of the augmentation ideal. -/
theorem exact_augmentationι_augmentation :
    Function.Exact (augmentationι k G).hom (augmentation k G).hom := by
  have h := (augmentationSES_shortExact k G).exact.map (forget₂ (Rep k G) (ModuleCat k))
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at h
  exact h

private theorem augmentation_single_sub (a : k) (g : G) :
    (augmentation k G).hom (MonoidAlgebra.single g a - MonoidAlgebra.single 1 a) = 0 := by
  rw [map_sub]
  simp

/-- The element of the augmentation ideal whose image in `k[G]` is `[g] a - [1] a`. -/
def singleSub (a : k) (g : G) : augmentationIdeal k G :=
  Classical.choose <|
    (exact_augmentationι_augmentation k G _).1 (augmentation_single_sub k G a g)

/-- The image of `singleSub a g` under the inclusion into `k[G]`. -/
@[simp]
theorem ι_singleSub (a : k) (g : G) :
    (augmentationι k G).hom (singleSub k G a g) =
      MonoidAlgebra.single g a - MonoidAlgebra.single 1 a :=
  Classical.choose_spec <|
    (exact_augmentationι_augmentation k G _).1 (augmentation_single_sub k G a g)

/-- The inclusion of the augmentation ideal into `k[G]` is injective. -/
theorem augmentationι_injective : Function.Injective (augmentationι k G).hom :=
  (Rep.mono_iff_injective _).1 inferInstance

/-- The action of `G` on an augmentation ideal element `[g] a - [1] a`. -/
theorem ρ_singleSub (a : k) (x y : G) :
    (augmentationIdeal k G).ρ x (singleSub k G a y) =
      singleSub k G a (x * y) - singleSub k G a x := by
  apply augmentationι_injective k G
  rw [hom_comm_apply, map_sub, ι_singleSub, ι_singleSub, ι_singleSub, map_sub]
  simp

/-- The augmentation ideal element `[1] a - [1] a` is zero. -/
@[simp]
theorem singleSub_one (a : k) : singleSub k G a (1 : G) = 0 := by
  apply augmentationι_injective k G
  rw [ι_singleSub, sub_self, map_zero]

/-- The coefficients of an element of the augmentation ideal sum to zero after inclusion in the
monoid ring. -/
@[simp]
theorem sum_coeff_augmentationι (x : augmentationIdeal k G) :
    ((augmentationι k G).hom x).coeff.sum (fun _ a ↦ a) = 0 := by
  rw [Finsupp.sum, ← MonoidAlgebra.augmentation_eq_sum_coeff, ← augmentation_hom_apply]
  exact augmentationι_comp_augmentation_apply k G x

/-- Every element `y` of the augmentation ideal is the combination `∑_g y_g • ([g] - [1])` of the
elements `singleSub k G 1 g`, whose coefficients `y_g` are those of its image in `k[G]`. -/
theorem sum_smul_singleSub (y : augmentationIdeal k G) :
    ((augmentationι k G).hom y).coeff.sum (fun g a ↦ a • singleSub k G 1 g) = y := by
  apply augmentationι_injective k G
  have hsum := augmentationι_comp_augmentation_apply k G y
  rw [augmentation_hom_apply, MonoidAlgebra.augmentation_eq_sum_coeff] at hsum
  have hι (a : k) (g : G) : (augmentationι k G).hom (a • singleSub k G 1 g) =
      a • MonoidAlgebra.single g 1 - a • MonoidAlgebra.single 1 1 := by
    rw [map_smul, ι_singleSub, smul_sub]
  rw [Finsupp.sum, map_sum]
  simp only [hι]
  -- The terms `a • [1]` add up to the augmentation times `[1]`, which is zero.
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, zero_smul, sub_zero]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single ((augmentationι k G).hom y)]
  simp [Finsupp.sum]

/-- The elements `[g] - [1]`, `g ∈ G`, span the augmentation ideal `I_G` over `k`. -/
theorem span_range_singleSub_one_eq_top :
    Submodule.span k (Set.range (singleSub k G (1 : k))) = ⊤ :=
  eq_top_iff.2 fun y _ ↦ sum_smul_singleSub k G y ▸
    Submodule.sum_mem _ fun _ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end Monoid

section CommRing

variable (k G : Type u) [CommRing k] [Monoid G]

/-- The inclusion `I_G → k[G]` sends the action of `r ∈ k[G]` on the element `[g] a - [1] a` of
the augmentation ideal to the product `r * ([g] a - [1] a)`. -/
theorem ι_asAlgebraHom_singleSub (r : MonoidAlgebra k G) (a : k) (g : G) :
    (augmentationι k G).hom ((augmentationIdeal k G).ρ.asAlgebraHom r (singleSub k G a g)) =
      r * (MonoidAlgebra.single g a - MonoidAlgebra.single 1 a) := by
  rw [Representation.IntertwiningMap.apply_asAlgebraHom, ι_singleSub]
  -- The action of `k[G]` on `k[G]` extends that of the basis elements `[h] c` linearly.
  induction r using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, LinearMap.zero_apply, zero_mul]
  | add r s hr hs => rw [map_add, LinearMap.add_apply, hr, hs, add_mul]
  | single h c =>
    rw [Representation.asAlgebraHom_single, LinearMap.smul_apply,
      TauCeti.single_mul_eq_smul_ofMulAction]

end CommRing

variable (k G : Type u) [CommRing k] [Group G]

/-- If the `σ i` generate `G`, the elements `[σ i] - 1` span the augmentation ideal `I_G` as a
`k[G]`-module. -/
theorem span_range_singleSub_eq_top {ι : Type*} {σ : ι → G}
    (hσ : Subgroup.closure (Set.range σ) = ⊤) :
    Submodule.span (MonoidAlgebra k G) (Set.range fun i ↦
      (augmentationIdeal k G).ρ.asModuleEquiv.symm (singleSub k G 1 (σ i))) = ⊤ := by
  classical
  refine eq_top_iff.2 fun y _ ↦ ?_
  -- The image of `y` in `k[G]` is a combination of the `[σ i] - 1`.
  have hmem := augmentationι_hom_mem_ker k G ((augmentationIdeal k G).ρ.asModuleEquiv y)
  rw [TauCeti.MonoidAlgebra.ker_augmentation_eq_span_of_closure_eq_top k hσ, ← Set.range_comp]
    at hmem
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hmem
  have hy : y = ∑ i ∈ c.support,
      c i • (augmentationIdeal k G).ρ.asModuleEquiv.symm (singleSub k G 1 (σ i)) := by
    apply (augmentationIdeal k G).ρ.asModuleEquiv.injective
    apply augmentationι_injective k G
    rw [← hc, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply,
      ι_asAlgebraHom_singleSub, MonoidAlgebra.one_def]
    rfl
  rw [hy]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end TauCeti.AugmentationIdeal
