/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.UnipotentRadical
public import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.Construction
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
public import TauCeti.RepresentationTheory.FinitelyGenerated
public import TauCeti.RepresentationTheory.Smooth.Character
public import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.Algebra.AlgebraicGroup.Parabolic.Solvable
import TauCeti.Algebra.AlgebraicGroup.Torus.SolvableRadical
import TauCeti.Algebra.AlgebraicGroup.Unipotent.CompactExhaustion
import TauCeti.RepresentationTheory.Smooth.Coinvariants.Exact

/-!
# Quasi-cuspidal and cuspidal representations

Let `G` be an affine group of finite type over a field `F` with a topology, such as a reductive
group over a nonarchimedean local field. A smooth representation `V` of `G(F)` over a commutative
ring `A` is *quasi-cuspidal* if its coinvariants `V_N` under `N(F)` are zero for the unipotent
radical `N` of every proper parabolic `F`-subgroup of `G`. It is *cuspidal* if it is moreover
finitely generated. This file defines both notions and proves their closure properties.

A closed subgroup of `G` is given by a Hopf ideal of the coordinate Hopf algebra. Larger ideals cut
out smaller subgroups, and the zero ideal `⊥` cuts out `G`. So `I ≠ ⊥` says that the subgroup is
proper, and `J ≤ I` says that the subgroup of `I` is contained in the subgroup of `J`.

## Main definitions

* `Representation.IsQuasiCuspidal`: quasi-cuspidal representations.
* `Representation.IsCuspidal`: cuspidal representations.

## Main results

* `Representation.IsQuasiCuspidal.of_surjective`, `Representation.IsQuasiCuspidal.of_exact` and
  `Representation.IsQuasiCuspidal.directSum`: quotients, smooth extensions and arbitrary direct sums
  of quasi-cuspidal representations are quasi-cuspidal.
* `Representation.IsQuasiCuspidal.of_injective`: over a nonarchimedean local field whose residue
  characteristic is invertible in `A`, subrepresentations of quasi-cuspidal representations are
  quasi-cuspidal.
* `Representation.isQuasiCuspidal_iff_of_exact`: under the same hypothesis, the middle term of a
  short exact sequence of smooth representations is quasi-cuspidal if and only if the outer two are.
* `TauCeti.IsSmoothCharacter.isQuasiCuspidal_charTwist_iff` and
  `TauCeti.IsSmoothCharacter.isCuspidal_charTwist_iff`: invariance under twists by smooth
  characters that are trivial on the unipotent radicals of the proper parabolic subgroups. Over a
  nonarchimedean local field, this covers the characters that are trivial on every compact subgroup,
  by `TauCeti.HopfIdeal.unipotentRadicalPoints_le_generatedByCompactSubgroups`.
* `Representation.subsingleton_coinvariants_unipotentRadicalPoints_conjugate_iff`: whether a Jacquet
  module is zero depends only on the conjugacy class of the closed subgroup.
* `Representation.isQuasiCuspidal_iff_forall_mem_of_forall_exists_conjugate_le`: it suffices to test
  a set of proper parabolic subgroups such that every proper parabolic subgroup is contained in a
  conjugate of a member.
* `Representation.IsQuasiCuspidal.of_solvableRadicalDefiningIdeal_eq_bot` and
  `Representation.IsQuasiCuspidal.of_torus`: every smooth representation of a smooth connected
  solvable group, such as a torus, is quasi-cuspidal.
* `Representation.isQuasiCuspidal_iff_of_isTrivial`: a nonzero trivial representation is
  quasi-cuspidal if and only if `G` has no proper parabolic subgroup.
* `Representation.IsQuasiCuspidal.isCuspidal`: an irreducible quasi-cuspidal representation is
  cuspidal.
* `Representation.IsCuspidal.of_forall_mem_coinvariantsKer`: an irreducible smooth representation is
  cuspidal if one nonzero vector maps to zero in `V_N` for every proper parabolic subgroup.

## References

* J. N. Bernstein, *Representations of `p`-adic groups* (lectures at Harvard University, written by
  K. E. Rumelhart, 1992), Chapter II, §1.3 and §3, Definitions 14 and 16.
* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §5.1.
-/

public section

open CategoryTheory Function TauCeti
open scoped MonoidAlgebra TauCeti.PointTopology ValuativeRel

namespace Representation

universe u

/-! ### Definitions -/

section Defs

variable {F : Type u} [Field F] [TopologicalSpace F] {G : FiniteTypeCommHopfAlgCat.{u, u} F}
  {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V]
  (ρ : Representation A (WithConv (G →ₐ[F] F)) V)

/-- A smooth representation of the group of rational points `G(F)` is *quasi-cuspidal* when, for
every proper parabolic `F`-subgroup `P` of `G` with unipotent radical `N`, the space `V_N` of
`N(F)`-coinvariants is zero, that is, when all its proper Jacquet modules are zero. Closed subgroups
are given by Hopf ideals, and the zero ideal cuts out the whole group. -/
@[mk_iff]
class IsQuasiCuspidal : Prop extends IsSmooth ρ where
  subsingleton_coinvariants {I : HopfIdeal F G} (hI : I.IsParabolic F G.obj) (hI' : I ≠ ⊥) :
    Subsingleton (Coinvariants (ρ.comp I.unipotentRadicalPoints.subtype))

/-- A representation of `G(F)` is *cuspidal* when it is quasi-cuspidal and finitely generated. -/
@[mk_iff]
class IsCuspidal : Prop extends IsQuasiCuspidal ρ where
  finite : Module.Finite A[WithConv (G →ₐ[F] F)] ρ.asModule

attribute [instance] IsCuspidal.finite

variable {ρ}

/-- Quasi-cuspidality in terms of the submodules `V(N)` spanned by the vectors `n v - v` with
`n ∈ N(F)`: they must be all of `V`. -/
theorem isQuasiCuspidal_iff_coinvariantsKer_eq_top :
    IsQuasiCuspidal ρ ↔ IsSmooth ρ ∧ ∀ I : HopfIdeal F G, I.IsParabolic F G.obj → I ≠ ⊥ →
      Coinvariants.ker (ρ.comp I.unipotentRadicalPoints.subtype) = ⊤ := by
  simp only [isQuasiCuspidal_iff, Coinvariants.subsingleton_iff]

/-- For a quasi-cuspidal representation, the submodule `V(N)` spanned by the vectors `n v - v` with
`n ∈ N(F)` is all of `V`, for the unipotent radical `N` of each proper parabolic subgroup. -/
theorem IsQuasiCuspidal.coinvariantsKer_eq_top [IsQuasiCuspidal ρ] {I : HopfIdeal F G}
    (hI : I.IsParabolic F G.obj) (hI' : I ≠ ⊥) :
    Coinvariants.ker (ρ.comp I.unipotentRadicalPoints.subtype) = ⊤ :=
  (isQuasiCuspidal_iff_coinvariantsKer_eq_top.mp inferInstance).2 I hI hI'

end Defs

/-! ### Quotients, extensions and direct sums -/

section RightExact

variable {F : Type u} [Field F] [TopologicalSpace F] {G : FiniteTypeCommHopfAlgCat.{u, u} F}
  {A V W X : Type*} [CommRing A] [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
  [AddCommGroup X] [Module A X]
  {ρ : Representation A (WithConv (G →ₐ[F] F)) V} {σ : Representation A (WithConv (G →ₐ[F] F)) W}
  {τ : Representation A (WithConv (G →ₐ[F] F)) X}

/-- A representation that is the sum of the images of quasi-cuspidal representations is
quasi-cuspidal. -/
theorem IsQuasiCuspidal.of_iSup_range_eq_top {ι : Type*} {U : ι → Type*}
    [∀ i, AddCommGroup (U i)] [∀ i, Module A (U i)]
    {π : ∀ i, Representation A (WithConv (G →ₐ[F] F)) (U i)} [∀ i, IsQuasiCuspidal (π i)]
    (f : ∀ i, (π i).IntertwiningMap ρ) (hf : ⨆ i, LinearMap.range (f i).toLinearMap = ⊤) :
    IsQuasiCuspidal ρ := by
  refine isQuasiCuspidal_iff_coinvariantsKer_eq_top.mpr
    ⟨isSmooth_of_iSup_range_eq_top f hf, fun I hI hI' ↦ ?_⟩
  refine top_le_iff.mp (hf ▸ iSup_le fun i ↦ ?_)
  rw [LinearMap.range_eq_map, ← IsQuasiCuspidal.coinvariantsKer_eq_top (ρ := π i) hI hI']
  exact coinvariantsKer_map_le (k := A) (K := A) _ id _
    fun n x ↦ (f i).isIntertwining _ _ (n : WithConv (G →ₐ[F] F)) x

/-- A quotient of a quasi-cuspidal representation is quasi-cuspidal. -/
theorem IsQuasiCuspidal.of_surjective [IsQuasiCuspidal ρ] (f : ρ.IntertwiningMap σ)
    (hf : Surjective f) : IsQuasiCuspidal σ :=
  .of_iSup_range_eq_top (fun _ : Unit ↦ f) (by rw [iSup_const, LinearMap.range_eq_top.mpr hf])

/-- Quasi-cuspidality is invariant under equivalence of representations. -/
theorem Equiv.isQuasiCuspidal_iff (e : ρ.Equiv σ) : IsQuasiCuspidal ρ ↔ IsQuasiCuspidal σ :=
  ⟨fun _ ↦ .of_surjective e.toIntertwiningMap e.surjective,
    fun _ ↦ .of_surjective e.symm.toIntertwiningMap e.symm.surjective⟩

/-- A direct sum of quasi-cuspidal representations, over an arbitrary index set, is
quasi-cuspidal. -/
instance IsQuasiCuspidal.directSum {ι : Type*} {U : ι → Type*} [∀ i, AddCommGroup (U i)]
    [∀ i, Module A (U i)] (π : ∀ i, Representation A (WithConv (G →ₐ[F] F)) (U i))
    [∀ i, IsQuasiCuspidal (π i)] : IsQuasiCuspidal (Representation.directSum π) := by
  classical
  refine .of_iSup_range_eq_top (IntertwiningMap.lof π) ?_
  simp only [IntertwiningMap.lof_toLinearMap]
  -- `DirectSum.lof` is by definition `DFinsupp.lsingle`.
  exact DFinsupp.iSup_range_lsingle

/-- **Extensions of quasi-cuspidal representations.** Let `V → W → X → 0` be an exact sequence of
representations of `G(F)` with `W` smooth. If `V` and `X` are quasi-cuspidal, so is `W`. -/
theorem IsQuasiCuspidal.of_exact [IsQuasiCuspidal ρ] [IsQuasiCuspidal τ] [IsSmooth σ]
    {i : ρ.IntertwiningMap σ} {f : σ.IntertwiningMap τ} (hif : Exact i f) (hf : Surjective f) :
    IsQuasiCuspidal σ where
  subsingleton_coinvariants {I} hI hI' := by
    let N := I.unipotentRadicalPoints
    have := IsQuasiCuspidal.subsingleton_coinvariants (ρ := ρ) hI hI'
    have := IsQuasiCuspidal.subsingleton_coinvariants (ρ := τ) hI hI'
    exact subsingleton_of_exact <|
      IntertwiningMap.exact_coinvariantsMap (i := i.res N.subtype) (f := f.res N.subtype)
        (by rwa [IntertwiningMap.coe_res, IntertwiningMap.coe_res])
        (by rwa [IntertwiningMap.coe_res])

/-- The direct sum of two quasi-cuspidal representations is quasi-cuspidal. -/
instance IsQuasiCuspidal.prod [IsQuasiCuspidal ρ] [IsQuasiCuspidal σ] :
    IsQuasiCuspidal (ρ.prod σ) :=
  .of_exact (i := .inl A ρ σ) (f := .snd A ρ σ) Exact.inl_snd Prod.snd_surjective

/-- A quotient of a cuspidal representation is cuspidal. -/
theorem IsCuspidal.of_surjective [IsCuspidal ρ] (f : ρ.IntertwiningMap σ) (hf : Surjective f) :
    IsCuspidal σ where
  toIsQuasiCuspidal := .of_surjective f hf
  finite := finite_asModule_of_surjective f hf

/-- Cuspidality is invariant under equivalence of representations. -/
theorem Equiv.isCuspidal_iff (e : ρ.Equiv σ) : IsCuspidal ρ ↔ IsCuspidal σ :=
  ⟨fun _ ↦ .of_surjective e.toIntertwiningMap e.surjective,
    fun _ ↦ .of_surjective e.symm.toIntertwiningMap e.symm.surjective⟩

/-- An extension of cuspidal representations is cuspidal, if it is smooth. -/
theorem IsCuspidal.of_exact [IsCuspidal ρ] [IsCuspidal τ] [IsSmooth σ]
    {i : ρ.IntertwiningMap σ} {f : σ.IntertwiningMap τ} (hif : Exact i f) (hf : Surjective f) :
    IsCuspidal σ where
  toIsQuasiCuspidal := .of_exact hif hf
  finite := finite_asModule_of_exact hif hf

/-- The direct sum of two cuspidal representations is cuspidal. -/
instance IsCuspidal.prod [IsCuspidal ρ] [IsCuspidal σ] : IsCuspidal (ρ.prod σ) :=
  .of_exact (i := .inl A ρ σ) (f := .snd A ρ σ) Exact.inl_snd Prod.snd_surjective

/-- A finite direct sum of cuspidal representations is cuspidal. -/
instance IsCuspidal.directSum {ι : Type*} [Finite ι] {U : ι → Type*} [∀ i, AddCommGroup (U i)]
    [∀ i, Module A (U i)] (π : ∀ i, Representation A (WithConv (G →ₐ[F] F)) (U i))
    [∀ i, IsCuspidal (π i)] : IsCuspidal (Representation.directSum π) where
  finite := finite_asModule_directSum π

/-- An irreducible quasi-cuspidal representation is cuspidal: it is generated by each of its nonzero
vectors. -/
theorem IsQuasiCuspidal.isCuspidal [IsQuasiCuspidal ρ] [IsSimpleOrder (Subrepresentation ρ)] :
    IsCuspidal ρ where
  finite :=
    have : IsSimpleModule A[WithConv (G →ₐ[F] F)] ρ.asModule := (isSimpleModule_iff _ _).mpr
      (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ).isSimpleOrder_iff.mp ‹_›)
    inferInstance

end RightExact

/-! ### Which parabolic subgroups to test -/

section Reduction

variable {F : Type u} [Field F] [TopologicalSpace F] {G : FiniteTypeCommHopfAlgCat.{u, u} F}
  {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V]
  {ρ : Representation A (WithConv (G →ₐ[F] F)) V}

omit [TopologicalSpace F] in
/-- The Jacquet module of a representation of `G(F)` for a closed subgroup `P` of `G` is zero
exactly when the one for a `G(F)`-conjugate of `P` is. -/
theorem subsingleton_coinvariants_unipotentRadicalPoints_conjugate_iff (I : HopfIdeal F G)
    (g : WithConv (G →ₐ[F] F)) :
    Subsingleton (Coinvariants (ρ.comp (I.conjugate g).unipotentRadicalPoints.subtype)) ↔
      Subsingleton (Coinvariants (ρ.comp I.unipotentRadicalPoints.subtype)) := by
  rw [Coinvariants.subsingleton_iff, Coinvariants.subsingleton_iff,
    HopfIdeal.unipotentRadicalPoints_conjugate, coinvariantsKer_comp_conj_smul_eq_top_iff]

/-- **It suffices to test large parabolic subgroups, up to conjugation.** Let `S` be a set of proper
parabolic `F`-subgroups such that every proper parabolic `F`-subgroup is contained in a
`G(F)`-conjugate of a member of `S`. Then a smooth representation is quasi-cuspidal as soon as `V_N`
is zero for the unipotent radicals `N` of the members of `S`. For a reductive group, the maximal
standard parabolic subgroups form such a set. -/
theorem isQuasiCuspidal_iff_forall_mem_of_forall_exists_conjugate_le {S : Set (HopfIdeal F G)}
    (hS : ∀ J ∈ S, J.IsParabolic F G.obj ∧ J ≠ ⊥)
    (h : ∀ I : HopfIdeal F G, I.IsParabolic F G.obj → I ≠ ⊥ →
      ∃ J ∈ S, ∃ g : WithConv (G →ₐ[F] F), J.conjugate g ≤ I) :
    IsQuasiCuspidal ρ ↔ IsSmooth ρ ∧
      ∀ J ∈ S, Subsingleton (Coinvariants (ρ.comp J.unipotentRadicalPoints.subtype)) := by
  refine ⟨fun _ ↦ ⟨inferInstance, fun J hJ ↦
    IsQuasiCuspidal.subsingleton_coinvariants (hS J hJ).1 (hS J hJ).2⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  refine isQuasiCuspidal_iff_coinvariantsKer_eq_top.mpr ⟨h₁, fun I hI hI' ↦ top_le_iff.mp ?_⟩
  obtain ⟨J, hJ, g, hg⟩ := h I hI hI'
  rw [← (Coinvariants.subsingleton_iff _).mp
    ((subsingleton_coinvariants_unipotentRadicalPoints_conjugate_iff J g).mpr (h₂ J hJ))]
  exact coinvariantsKer_comp_le (ρ.comp I.unipotentRadicalPoints.subtype)
    (Subgroup.inclusion (hI.unipotentRadicalPoints_le_unipotentRadicalPoints hg))

/-- **For an irreducible representation it suffices to test one nonzero vector.** If a nonzero
vector of an irreducible smooth representation `V` maps to zero in `V_N` for the unipotent radical
`N` of every proper parabolic subgroup, then `V` is cuspidal. The vectors with this property form a
subrepresentation, since `G(F)` permutes the proper parabolic subgroups by conjugation. -/
theorem IsCuspidal.of_forall_mem_coinvariantsKer [IsSmooth ρ] [IsSimpleOrder (Subrepresentation ρ)]
    {v : V} (hv : v ≠ 0) (h : ∀ I : HopfIdeal F G, I.IsParabolic F G.obj → I ≠ ⊥ →
      v ∈ Coinvariants.ker (ρ.comp I.unipotentRadicalPoints.subtype)) : IsCuspidal ρ := by
  let S : Subrepresentation ρ :=
    { toSubmodule := ⨅ (I : HopfIdeal F G) (_ : I.IsParabolic F G.obj) (_ : I ≠ ⊥),
        Coinvariants.ker (ρ.comp I.unipotentRadicalPoints.subtype)
      apply_mem_toSubmodule := fun g x hx ↦ by
        simp only [Submodule.mem_iInf] at hx ⊢
        intro I hI hI'
        have hg := Submodule.mem_map_of_mem (f := ρ g)
          (hx (I.conjugate g⁻¹) (hI.conjugate g⁻¹) (mt HopfIdeal.conjugate_eq_bot_iff.mp hI'))
        rwa [map_coinvariantsKer_comp_subtype, ← HopfIdeal.unipotentRadicalPoints_conjugate,
          HopfIdeal.conjugate_conjugate_inv] at hg }
  have hvS : v ∈ S := Subrepresentation.mem_toSubmodule.mp (by simpa only [S, Submodule.mem_iInf])
  have hS : S = ⊤ := (eq_bot_or_eq_top S).resolve_left fun hS ↦
    hv (Subrepresentation.mem_bot.mp (hS ▸ hvS))
  have : IsQuasiCuspidal ρ := isQuasiCuspidal_iff_coinvariantsKer_eq_top.mpr
    ⟨inferInstance, fun I hI hI' ↦ top_le_iff.mp <| by
      rw [← Subrepresentation.toSubmodule_top (ρ := ρ), ← hS]
      exact iInf_le_of_le I (iInf₂_le hI hI')⟩
  exact IsQuasiCuspidal.isCuspidal

/-- If `G` has no proper parabolic `F`-subgroup, for instance if `G` is reductive and anisotropic
modulo its centre, then every smooth representation of `G(F)` is quasi-cuspidal. -/
theorem IsQuasiCuspidal.of_forall_isParabolic_eq_bot
    (h : ∀ I : HopfIdeal F G, I.IsParabolic F G.obj → I = ⊥) [IsSmooth ρ] : IsQuasiCuspidal ρ :=
  ⟨fun hI hI' ↦ (hI' (h _ hI)).elim⟩

/-- **Every smooth representation of a smooth connected solvable group is quasi-cuspidal**, since
such a group has no proper parabolic subgroup. The hypothesis says that the solvable radical of `G`
is the whole group. -/
theorem IsQuasiCuspidal.of_solvableRadicalDefiningIdeal_eq_bot
    (hG : FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal G = ⊥) [IsSmooth ρ] :
    IsQuasiCuspidal ρ :=
  .of_forall_isParabolic_eq_bot fun _ ↦
    (HopfIdeal.isParabolic_iff_eq_bot_of_solvableRadicalDefiningIdeal_eq_bot hG).mp

/-- **Every smooth representation of a torus is quasi-cuspidal.** -/
theorem IsQuasiCuspidal.of_torus (hG : torusCommHopfAlgProperty F G) [IsSmooth ρ] :
    IsQuasiCuspidal ρ :=
  .of_solvableRadicalDefiningIdeal_eq_bot hG.solvableRadicalDefiningIdeal_eq_bot

/-- **A nonzero trivial representation is quasi-cuspidal exactly when `G` has no proper parabolic
`F`-subgroup.** -/
theorem isQuasiCuspidal_iff_of_isTrivial [ρ.IsTrivial] [Nontrivial V] :
    IsQuasiCuspidal ρ ↔ ∀ I : HopfIdeal F G, I.IsParabolic F G.obj → I = ⊥ := by
  refine ⟨fun _ I hI ↦ by_contra fun hI' ↦ ?_, fun h ↦ .of_forall_isParabolic_eq_bot h⟩
  have := IsQuasiCuspidal.subsingleton_coinvariants (ρ := ρ) hI hI'
  exact not_subsingleton V (coinvariantsEquivOfIsTrivial
    (ρ.comp I.unipotentRadicalPoints.subtype)).symm.toEquiv.subsingleton

end Reduction

/-! ### Twists -/

section Twist

variable {F : Type u} [Field F] [TopologicalSpace F] {G : FiniteTypeCommHopfAlgCat.{u, u} F}
  {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V]
  {ρ : Representation A (WithConv (G →ₐ[F] F)) V} {χ : WithConv (G →ₐ[F] F) →* Aˣ}

/-- Twisting by a smooth character that is trivial on the unipotent radicals of the proper parabolic
subgroups preserves and reflects quasi-cuspidality. -/
theorem _root_.TauCeti.IsSmoothCharacter.isQuasiCuspidal_charTwist_iff (hχ : IsSmoothCharacter χ)
    (h : ∀ I : HopfIdeal F G, I.IsParabolic F G.obj → I ≠ ⊥ →
      ∀ g ∈ I.unipotentRadicalPoints, χ g = 1) :
    IsQuasiCuspidal (charTwist χ ρ) ↔ IsQuasiCuspidal ρ := by
  rw [isQuasiCuspidal_iff, isQuasiCuspidal_iff, hχ.isSmooth_charTwist_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun I ↦ forall₂_congr fun hI hI' ↦ ?_
  rw [charTwist_comp_subtype_of_le_ker χ ρ (h I hI hI')]

/-- Twisting by a smooth character that is trivial on the unipotent radicals of the proper parabolic
subgroups preserves and reflects cuspidality. -/
theorem _root_.TauCeti.IsSmoothCharacter.isCuspidal_charTwist_iff (hχ : IsSmoothCharacter χ)
    (h : ∀ I : HopfIdeal F G, I.IsParabolic F G.obj → I ≠ ⊥ →
      ∀ g ∈ I.unipotentRadicalPoints, χ g = 1) :
    IsCuspidal (charTwist χ ρ) ↔ IsCuspidal ρ := by
  rw [isCuspidal_iff, isCuspidal_iff, hχ.isQuasiCuspidal_charTwist_iff h,
    finite_asModule_charTwist_iff]

end Twist

/-! ### Subrepresentations -/

section LocalField

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {p : ℕ} [CharP 𝓀[F] p] {G : FiniteTypeCommHopfAlgCat.{u, u} F}
  {A V W X : Type*} [CommRing A] [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
  [AddCommGroup X] [Module A X] {ρ : Representation A (WithConv (G →ₐ[F] F)) V}
  {σ : Representation A (WithConv (G →ₐ[F] F)) W} {τ : Representation A (WithConv (G →ₐ[F] F)) X}

/-- **A subrepresentation of a quasi-cuspidal representation is quasi-cuspidal**, over a
nonarchimedean local field whose residue characteristic is a unit in the coefficient ring. This is
where the exactness of the Jacquet functors is used. -/
theorem IsQuasiCuspidal.of_injective (hp : IsUnit (p : A)) [IsQuasiCuspidal σ]
    (f : ρ.IntertwiningMap σ) (hf : Injective f) : IsQuasiCuspidal ρ := by
  have hsmooth : IsSmooth ρ := .of_injective f hf
  refine isQuasiCuspidal_iff_coinvariantsKer_eq_top.mpr ⟨hsmooth, fun I hI hI' ↦ ?_⟩
  obtain ⟨K, hmono, hK, h⟩ :=
    I.exists_monotone_compactSpace_hasUnitProOrder_unipotentRadicalPoints_eq_iSup hp
  have := fun i ↦ (h i).1
  refine eq_top_iff.mpr fun v _ ↦ ?_
  rw [← f.apply_mem_coinvariantsKer_iff_of_injective hf hmono.directed_le hK fun i ↦ (h i).2,
    IsQuasiCuspidal.coinvariantsKer_eq_top hI hI']
  exact Submodule.mem_top

/-- For a short exact sequence `0 → V → W → X → 0` with `W` smooth, over a nonarchimedean local
field whose residue characteristic is a unit in the coefficient ring, `W` is quasi-cuspidal if and
only if `V` and `X` are. -/
theorem isQuasiCuspidal_iff_of_exact (hp : IsUnit (p : A)) [IsSmooth σ] {i : ρ.IntertwiningMap σ}
    {f : σ.IntertwiningMap τ} (hi : Injective i) (hif : Exact i f) (hf : Surjective f) :
    IsQuasiCuspidal σ ↔ IsQuasiCuspidal ρ ∧ IsQuasiCuspidal τ :=
  ⟨fun _ ↦ ⟨.of_injective hp i hi, .of_surjective f hf⟩, fun ⟨_, _⟩ ↦ .of_exact hif hf⟩

end LocalField

end Representation
