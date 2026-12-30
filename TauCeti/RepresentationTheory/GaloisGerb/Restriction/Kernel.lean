/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import TauCeti.RepresentationTheory.GaloisGerb.Kernel
public import TauCeti.RepresentationTheory.GaloisGerb.Restriction.Functor

/-!
# Restriction of gerb representations preserves kernels

Under the hypotheses of `gerbRepRestrictFunctor`, the instances
`gerbRepRestrictFunctor_additive` and `gerbRepRestrictFunctor_preservesKernel`
give additivity and preservation of each kernel fork.

Restriction keeps the underlying linear maps. The restricted kernel and the kernel of
the restricted map have the same vectors and action. The mapped inclusion preserves
weights, so the identity on kernel vectors gives a graded isomorphism even when
restriction merges weights.

## References

* R. Kottwitz, *B(G) for all local and global fields* (2014), §2.8.
* `GroupExtension.GerbRep.isLimitKernelFork` and `CategoryTheory.Limits.Fork.ext`.
-/

public section

open CategoryTheory CategoryTheory.Limits GroupExtension

namespace Representation.IntertwiningMap

universe v

variable {F K X Y E D : Type*} [Field F] [Field K] [Algebra F K]
    [AddCommGroup X] [AddCommGroup Y] [Group E] [Group D] [DecidableEq X] [DecidableEq Y]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    {T : GroupExtension (Multiplicative Y →* Kˣ) D (K ≃ₐ[F] K)}
    {ρ : Representation ℤ (K ≃ₐ[F] K) X} {τ : Representation ℤ (K ≃ₐ[F] K) Y}
    (f : Representation.IntertwiningMap τ ρ) (φ : E →* D)
    (hq : ∀ a, T.rightHom (φ a) = S.rightHom a)
    (hb : ∀ d, φ (S.inl d) = T.inl (d.comp f.toLinearMap.toAddMonoidHom.toMultiplicative))

/-- Restriction is additive because it leaves the linear maps unchanged. -/
instance gerbRepRestrictFunctor_additive : (gerbRepRestrictFunctor.{v} f φ hq hb).Additive where
  map_add := by
    intro V W u w
    -- Restriction and addition both act on the same underlying maps.
    ext
    rfl

/-- Restriction preserves the kernel of each morphism of gerb representations. -/
instance gerbRepRestrictFunctor_preservesKernel {V W : GerbRep.{_, _, _, _, v} T τ}
    (u : V ⟶ W) : PreservesLimit (parallelPair u 0) (gerbRepRestrictFunctor f φ hq hb) := by
  let := MulSemiringAction.compHom K T.rightHom
  let := MulSemiringAction.compHom K S.rightHom
  let R := gerbRepRestrictFunctor.{v} f φ hq hb
  have hι (x : (R.obj (GerbRep.kernel u)).toEquivariant) :
      (R.map (GerbRep.kernelι u)).hom.hom x = (GerbRep.kernelι (R.map u)).hom.hom x := by
    exact (gerbRepRestrictFunctor_map_hom_hom_apply f φ hq hb (GerbRep.kernelι u) x).trans
      ((GerbRep.kernelι_apply u x).trans (GerbRep.kernelι_apply (R.map u) x).symm)
  apply preservesLimit_of_preserves_limit_cone (GerbRep.isLimitKernelFork u)
  refine (isLimitMapConeForkEquiv' R (GerbRep.kernelι_comp u)).symm ?_
  -- Both carriers reduce to the same linear kernel. Restriction leaves its vectors
  -- unchanged and acts on both subtypes through φ.
  refine IsLimit.ofIsoLimit (GerbRep.isLimitKernelFork (R.map u)) (Fork.ext
    (GerbRep.gradedIsoOfSymm (A := GerbRep.kernel (R.map u)) (B := R.obj (GerbRep.kernel u))
      (LinearEquiv.refl K _) (fun _ _ ↦ rfl) ?_) ?_)
  · apply LinearMap.isHomogeneous_def.mpr
    intro i x hx
    rw [add_zero, GerbRep.mem_kernel_piece_iff]
    -- Both inclusions send a kernel vector to its value.
    have hx' : (R.map (GerbRep.kernelι u)).hom.hom x ∈ (R.obj V).grading.piece i :=
      (R.map (GerbRep.kernelι u)).mapsTo i hx
    rw [hι] at hx'
    exact hx'
  · simp only [KernelFork.ι_ofι]
    apply GerbRep.hom_ext
    rw [GerbRep.comp_hom]
    apply TauCeti.EquivariantModuleCat.hom_ext
    rw [TauCeti.EquivariantModuleCat.comp_hom]
    -- Matching the public projection lemma needs both kernel carriers to reduce
    -- to the same subtype. Ordinary rewriting keeps the restriction opaque.
    erw [GerbRep.gradedIsoOfSymm_hom_hom_hom]
    exact LinearMap.ext hι

end Representation.IntertwiningMap
