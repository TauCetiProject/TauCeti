/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Jacquet.Normalized.GL2
public import TauCeti.RepresentationTheory.Smooth.Induction.Normalized.GL2.Whittaker
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Adjunction.Additive
import TauCeti.Algebra.Group.Subgroup.SubgroupOf
import TauCeti.CategoryTheory.Simple.Extension
import TauCeti.FieldTheory.Finite.Card
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Block
import TauCeti.NumberTheory.LocalField.UpperUnitriangular
import TauCeti.RepresentationTheory.Coinvariants.Quotient
import TauCeti.RepresentationTheory.Simple.Basic
import TauCeti.RepresentationTheory.Smooth.Coinvariants.Exact
import TauCeti.RepresentationTheory.Smooth.Res.Exact
import TauCeti.RepresentationTheory.Whittaker.GL2
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Bruhat
import TauCeti.Topology.Algebra.AddChar
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# The constituents of a principal series of `GL₂`

Let `F` be a nonarchimedean local field with residue field of order `q`, let `W` be a
one-dimensional smooth complex representation of the diagonal matrices `T` in `GL₂(F)`, and let
`V = i_B W` be the normalized induced representation. This file shows that the Jacquet functor of
the Borel subgroup `B = T N` kills no nonzero subquotient of `V`. So taking images in the Jacquet
module `V_N`, which is two-dimensional, is strictly monotone on subrepresentations, and the length
of `V` is at most two, the order of the Weyl group. Every irreducible subquotient of `V` embeds in
`i_B W` or in `i_B W^w`, where `W^w` is the representation `t ↦ W(w t w⁻¹)` for the Weyl
element `w`.

The nonvanishing does not follow from the exactness of the Jacquet functor alone, and no
irreducibility criterion is used. Suppose that `S < S'` are subrepresentations with the same image
in `V_N`. Then `N` acts nontrivially on `S' / S`, so `S' / S` has a Whittaker functional for some
nontrivial character of `N`. The space of these functionals on `V` has dimension one, so `S` and
`V / S'` have none, and `SL₂(F)` acts trivially on both. For a diagonal matrix `t` of determinant
one it follows that `(t - 1)²` is zero on `V_N`. But `V_N` is an extension of two characters, on
which `t = diag(ϖ, ϖ⁻¹)` has two eigenvalues with product `q⁻²`, so they are not both `1`.

The argument needs `q² ≠ 1` in the field of coefficients.

## Main results

* `Representation.apply_eq_self_and_apply_sub_mem_of_le_sup_coinvariantsKer`: if a smooth
  representation of `GL₂(F)` has one Whittaker functional for each nontrivial character, and
  `S < S'` have the same image in the Jacquet module, then `SL₂(F)` acts trivially on `S` and on the
  quotient by `S'`.

In the namespace `TauCeti.SmoothRep`, for one-dimensional `W`:

* `strictMono_map_coinvariantsMk_normalizedParabolicIndGL_fin_two`: a subrepresentation of `i_B W`
  is detected by its image in the Jacquet module.
* `length_normalizedParabolicIndGL_fin_two_le`: the length of `i_B W` is at most two.
* `nontrivial_normalizedJacquetFunctorGL_fin_two_of_mono_of_epi`: the nonzero subquotients of
  `i_B W` have a nonzero Jacquet module.
* `exists_injective_hom_normalizedParabolicIndGL_fin_two_of_mono_of_epi`: the irreducible
  subquotients of `i_B W` embed in `i_B W` or in `i_B W^w`.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for `GL(2)`*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §9.
* I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive `p`-adic groups I*,
  Ann. Sci. École Norm. Sup. (4) 10 (1977), 441–472, Corollary 2.13 and Theorem 2.8.
* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), Corollaries 7.2.2 and 7.2.3.
-/

public section

open CategoryTheory Limits Matrix Module Representation TauCeti TauCeti.UpperUnitriangularGroup
  ValuativeRel
open TauCeti.ContinuousMonoidHom (subgroupInclusion)
open scoped Pointwise

namespace Representation

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GL (Fin 2) F) V} [IsSmooth ρ]
  {S T : Subrepresentation ρ}

/-- The Whittaker coinvariants of a subquotient for a smooth character of the upper unitriangular
matrices vanish, if the two subrepresentations have the same image in those of the
representation. -/
private theorem subsingleton_whittakerCoinvariants_subquotient (hST : S ≤ T)
    {θ : upperUnitriangularGroup (Fin 2) F →* ℂˣ} (hθ : IsSmoothCharacter θ)
    (h : T.toSubmodule ≤ S.toSubmodule ⊔ LinearMap.ker (WhittakerCoinvariants.mk
      (ρ.comp (upperUnitriangularGroup (Fin 2) F).subtype) θ)) :
    Subsingleton (WhittakerCoinvariants ((S.comap T.subtype).quotient.comp
      (upperUnitriangularGroup (Fin 2) F).subtype) θ) := by
  obtain ⟨p, hp⟩ := CharP.exists 𝓀[F]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (CharP.char_ne_zero_of_finite 𝓀[F] p)
  obtain ⟨K, hK, htop, hKc⟩ :=
    exists_monotone_isOpen_compactSpace_hasUnitProOrder_iSup_eq_top_of_upperUnitriangular
      (F := F) (p := p) (A := ℂ) (f := (upperUnitriangularGroup (Fin 2) F).subtype)
      (IsClosed.isClosedEmbedding_subtypeVal inferInstance) (fun u ↦ u.property)
      hp0.isUnit
  have (i : ℕ) : CompactSpace (K i) := (hKc i).2.1
  exact WhittakerCoinvariants.subsingleton_subquotient_of_le_sup hθ hK.directed_le htop
    (fun i ↦ (hKc i).2.2) hST h

/-- If `S ≤ T` have the same image in the Whittaker coinvariants for a nontrivial smooth character
`φ` of `F`, then `T ⧸ S` is not generic, so the matrices of determinant one act trivially on it. -/
private theorem apply_sub_mem_of_le_sup_ker_mk (hST : S ≤ T) {φ : AddChar F ℂˣ}
    (hφ : IsSmoothCharacter φ.toMonoidHom) (h1 : φ ≠ 1)
    (h : T.toSubmodule ≤ S.toSubmodule ⊔ LinearMap.ker (WhittakerCoinvariants.mk
      (ρ.comp (upperUnitriangularGroup (Fin 2) F).subtype) (adjacentChar (n := 1) φ 1)))
    {g : GL (Fin 2) F} (hg : g.det = 1) {v : V} (hv : v ∈ T) : ρ g v - v ∈ S := by
  have hs := subsingleton_whittakerCoinvariants_subquotient hST
    (isSmoothCharacter_adjacentChar hφ 1) h
  obtain ⟨ψ, hψ, rfl⟩ := exists_continuous_circleToUnits_compAddChar_eq hφ
  rw [← not_nontrivial_iff_subsingleton,
    ← isWhittakerGeneric_iff_nontrivial_whittakerCoinvariants (n := 1),
    isWhittakerGeneric_iff_exists_det_eq_one_and_apply_ne_one hψ
      (AddChar.circleToUnits_compAddChar_eq_one_iff.not.1 h1)] at hs
  have hQ : (S.comap T.subtype).quotient g = 1 := by_contra fun hne ↦ hs ⟨g, hg, hne⟩
  let t : T.toSubmodule := ⟨v, hv⟩
  refine (Subrepresentation.mkQ_comap_subtype_eq_zero_iff (T.toRepresentation g t - t)).1 ?_
  rw [map_sub, IntertwiningMap.isIntertwining, hQ, one_apply_eq_self, sub_self]

/-- If `S ≤ T` have the same image in the coinvariants of the upper unitriangular matrices, and
these act trivially on `T ⧸ S`, then `S = T`. -/
private theorem le_of_le_sup_coinvariantsKer (hST : S ≤ T)
    (h : T.toSubmodule ≤ S.toSubmodule ⊔
      Coinvariants.ker (ρ.comp (upperUnitriangularGroup (Fin 2) F).subtype))
    (hN : ∀ g ∈ upperUnitriangularGroup (Fin 2) F, ∀ v ∈ T, ρ g v - v ∈ S) : T ≤ S := by
  intro v hv
  let q := (S.comap T.subtype).mkQ
  have hq (x : T.toSubmodule) : q x = 0 ↔ (x : V) ∈ S :=
    Subrepresentation.mkQ_comap_subtype_eq_zero_iff x
  -- The coinvariants of `T ⧸ S` are the Whittaker coinvariants for the trivial character.
  have hs := subsingleton_whittakerCoinvariants_subquotient hST (θ := 1) isSmoothCharacter_one
    (h.trans <| sup_le_sup_left (fun x hx ↦ LinearMap.mem_ker.2 <|
      (WhittakerCoinvariants.mk_one_eq_mk_one_iff.2 <| by
        rw [(Coinvariants.mk_eq_zero _).2 hx, map_zero]).trans (map_zero _)) _)
  -- They are `T ⧸ S`, because the action is trivial.
  have h0 := (WhittakerCoinvariants.mk_eq_zero_iff _ _).1 (Subsingleton.elim
    (WhittakerCoinvariants.mk ((S.comap T.subtype).quotient.comp
      (upperUnitriangularGroup (Fin 2) F).subtype) 1 (q ⟨v, hv⟩)) 0)
  refine (hq ⟨v, hv⟩).1 ((Submodule.mem_bot ℂ).1 (Submodule.span_le.2 ?_ h0))
  rintro _ ⟨⟨u, y⟩, rfl⟩
  obtain ⟨t, rfl⟩ := (S.comap T.subtype).mkQ_surjective y
  have ht := (hq (T.toRepresentation u t - t)).2 (hN u u.property t t.property)
  rw [map_sub, IntertwiningMap.isIntertwining] at ht
  simpa only [MonoidHom.comp_apply, Subgroup.subtype_apply, one_apply, Units.val_one, one_smul,
    SetLike.mem_coe, Submodule.mem_bot] using ht

/-- Let `ρ` be a smooth complex representation of `GL₂(F)` with one Whittaker functional up to
scalars for every nontrivial smooth character of `F`, and let `S < T` be subrepresentations with the
same image in the coinvariants of the upper unitriangular matrices. Then the matrices of determinant
one act trivially on `S` and on the quotient of `ρ` by `T`. -/
theorem apply_eq_self_and_apply_sub_mem_of_le_sup_coinvariantsKer
    (hρ : ∀ φ : AddChar F ℂˣ, IsSmoothCharacter φ.toMonoidHom → φ ≠ 1 →
      finrank ℂ (ρ.whittakerFunctionals (n := 1) φ) = 1)
    (hST : S < T) (h : T.toSubmodule ≤ S.toSubmodule ⊔
      Coinvariants.ker (ρ.comp (upperUnitriangularGroup (Fin 2) F).subtype))
    {g : GL (Fin 2) F} (hg : g.det = 1) :
    (∀ v ∈ S, ρ g v = v) ∧ ∀ v, ρ g v - v ∈ T := by
  -- A matrix of determinant one acts nontrivially on `T ⧸ S`, so `T ⧸ S` is generic for some `φ`.
  obtain ⟨g₀, hg₀, v₀, hv₀, hne⟩ : ∃ g₀ : GL (Fin 2) F, g₀.det = 1 ∧ ∃ v ∈ T, ρ g₀ v - v ∉ S := by
    by_contra! hcon
    exact hST.not_ge <| le_of_le_sup_coinvariantsKer hST.le h fun u hu ↦ hcon u (det_coe ⟨u, hu⟩)
  have hQ : (S.comap T.subtype).quotient g₀ ≠ 1 := fun hQ ↦ hne <| by
    let t : T.toSubmodule := ⟨v₀, hv₀⟩
    refine (Subrepresentation.mkQ_comap_subtype_eq_zero_iff (T.toRepresentation g₀ t - t)).1 ?_
    rw [map_sub, IntertwiningMap.isIntertwining, hQ, one_apply_eq_self, sub_self]
  obtain ⟨φ, hφ, h1, hgen⟩ := exists_isWhittakerGeneric_of_det_eq_one_of_apply_ne_one hg₀ hQ
  set π := WhittakerCoinvariants.mk (ρ.comp (upperUnitriangularGroup (Fin 2) F).subtype)
    (adjacentChar (n := 1) φ 1)
  have hST' : ¬ T.toSubmodule ≤ S.toSubmodule ⊔ LinearMap.ker π := fun hle ↦ by
    have := subsingleton_whittakerCoinvariants_subquotient hST.le
      (isSmoothCharacter_adjacentChar hφ 1) hle
    exact not_nontrivial _ (isWhittakerGeneric_iff_nontrivial_whittakerCoinvariants.1 hgen)
  -- The Whittaker coinvariants of `ρ` are a line, so `S` has image `0` and `T` has image `⊤`.
  have hfin := hρ φ hφ h1
  rw [finrank_whittakerFunctionals] at hfin
  have := isSimpleModule_iff_finrank_eq_one.2 hfin
  rw [← Submodule.comap_map_eq, ← Submodule.map_le_iff_le_comap] at hST'
  have hS : S.toSubmodule.map π = ⊥ :=
    (eq_bot_or_eq_top _).resolve_right fun hS ↦ hST' (hS ▸ le_top)
  have hT : T.toSubmodule.map π = ⊤ :=
    (eq_bot_or_eq_top _).resolve_left fun hT ↦ hST' (hT ▸ bot_le)
  constructor
  · intro v hv
    have hle : S.toSubmodule ≤ (⊥ : Subrepresentation ρ).toSubmodule ⊔ LinearMap.ker π :=
      (Submodule.map_le_iff_le_comap.1 hS.le).trans le_sup_right
    exact sub_eq_zero.1 <| (Submodule.mem_bot ℂ).1 <|
      apply_sub_mem_of_le_sup_ker_mk bot_le hφ h1 hle hg hv
  · intro v
    have hle : (⊤ : Subrepresentation ρ).toSubmodule ≤ T.toSubmodule ⊔ LinearMap.ker π := by
      rw [← Submodule.comap_map_eq, hT, Submodule.comap_top]
      exact le_top
    exact apply_sub_mem_of_le_sup_ker_mk le_top hφ h1 hle hg (Submodule.mem_top (R := ℂ))

end Representation

namespace TauCeti.SmoothRep

universe v w

variable {F : Type v} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- If `D` acts on `e ≠ 0` by the scalar `c` and `(D - 1)² e = 0`, then `c = 1`. -/
private theorem eq_one_of_apply_sub_apply_sub_eq_zero {k E : Type*} [Field k] [AddCommGroup E]
    [Module k E] {D : E →ₗ[k] E} {e : E} {c : k} (he : e ≠ 0) (hc : D e = c • e)
    (h : D (D e - e) - (D e - e) = 0) : c = 1 := by
  have h' : ((c - 1) ^ 2) • e = 0 := by
    rw [hc, map_sub, map_smul, hc] at h
    rw [← h]
    module
  simpa [he, sub_eq_zero] using h'

/-- The diagonal matrix `t = diag(ϖ, ϖ⁻¹)` has determinant one, it is inverted by the Weyl element,
and the value of the modulus character at `t` is not `1`. -/
private theorem exists_gl2WeylConj_eq_inv {r : ℂˣ} (hr : (r : ℂ) ^ 2 = Nat.card 𝓀[F]) :
    ∃ t : leviSubgroup (id : Fin 2 → Fin 2) F, (t : GL (Fin 2) F).det = 1 ∧
      gl2WeylConj F t = t⁻¹ ∧ (blockModulusChar F (id : Fin 2 → Fin 2) r
        (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup t) : ℂ) ^ 2 ≠ 1 := by
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := F) (.ofAdd 1)
  let a : Fin 2 → ℤ := ![1, -1]
  refine ⟨⟨_, diagGL_mem_leviSubgroup id fun i ↦ ϖ ^ a i⟩, by simp [a, det_diagGL],
    Subtype.ext ?_, fun hc ↦ ?_⟩
  · rw [coe_gl2WeylConj_apply, gl2WeylElement_eq_permutationGL_swap,
      permutationGL_mul_diagGL_mul_inv, Subgroup.coe_inv, ← map_inv]
    congr 1
    ext i
    fin_cases i <;> simp [a]
  · -- The value at `t` is `r⁻²`, so its square is `q⁻²`.
    have h01 : (Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun p ↦ p.1 < p.2) = {(0, 1)} := by
      decide
    rw [Units.blockModulusChar_id_diagGL r hϖ a, h01, Finset.sum_singleton] at hc
    have hq : (Nat.card 𝓀[F] : ℂ) ^ 2 = 1 := by
      have h1 : (r ^ 2) ^ 2 * (r ^ (-(a 0 - a 1))) ^ 2 = 1 := by
        simp only [a, cons_val_zero, cons_val_one]
        group
      have h2 := congrArg Units.val h1
      push_cast at h2 hc
      rwa [hc, mul_one, hr] at h2
    have hq' : Nat.card 𝓀[F] ^ 2 = 1 := by exact_mod_cast hq
    exact (one_lt_natCard_residueField (K := F) (R := ℕ)).ne' (by simpa using hq')

/-- If `(t - 1)²` maps a smooth representation `V` of `GL₂(F)` to `V(N)`, for a diagonal matrix `t`,
then it is zero on the Jacquet module of `V`. On the normalized Jacquet module, the operator induced
by `t` is the action of `t` times the value at `t` of the square root of the modulus character. -/
private theorem smul_apply_sub_apply_sub_eq_zero (r : ℂˣ) {V : SmoothRep.{w} ℂ (GL (Fin 2) F)}
    {t : leviSubgroup (id : Fin 2 → Fin 2) F}
    (h : ∀ f : V.obj, V.obj.ρ t (V.obj.ρ t f - f) - (V.obj.ρ t f - f) ∈
      Coinvariants.ker (V.obj.ρ.comp (unitriangularSubgroup (id : Fin 2 → Fin 2) F).subtype))
    {D : Module.End ℂ
      ((normalizedJacquetFunctorGL.{0, v, 0, w} ℂ (id : Fin 2 → Fin 2) r).obj V).obj}
    (hD : D = (blockModulusChar F (id : Fin 2 → Fin 2) r
      (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup t) : ℂ) •
        ((normalizedJacquetFunctorGL.{0, v, 0, w} ℂ (id : Fin 2 → Fin 2) r).obj V).obj.ρ t)
    (y : ((normalizedJacquetFunctorGL.{0, v, 0, w} ℂ (id : Fin 2 → Fin 2) r).obj V).obj) :
    D (D y - y) - (D y - y) = 0 := by
  let m : V.obj →ₗ[ℂ] ((normalizedJacquetFunctorGL.{0, v, 0, w} ℂ (id : Fin 2 → Fin 2) r).obj
    V).obj := Coinvariants.mk (((resBlockTriangular ℂ (id : Fin 2 → Fin 2)).obj V).obj.ρ.comp
      ((unitriangularSubgroup id F).subgroupOf (blockTriangularGroup F id)).subtype)
  obtain ⟨v, rfl⟩ : ∃ v, m v = y := Coinvariants.mk_surjective _ y
  have hm (v : V.obj) : D (m v) = m (V.obj.ρ t v) := by
    rw [hD, LinearMap.smul_apply]
    refine (congrArg (_ • ·) (normalizedJacquetFunctorGL_obj_obj_ρ_apply_mk r V t v :
      _ = _ • m (V.obj.ρ t v))).trans ?_
    exact smul_inv_smul (blockModulusChar F (id : Fin 2 → Fin 2) r
      (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup t)) (m (V.obj.ρ t v))
  have hm0 : m (V.obj.ρ t (V.obj.ρ t v - v) - (V.obj.ρ t v - v)) = 0 :=
    ((Coinvariants.mk_comp_subtype_subgroupOf_eq_iff V.obj.ρ
      (unitriangularSubgroup_le_blockTriangularGroup _)).2
        (((Coinvariants.mk_eq_zero _).2 (h v)).trans (map_zero _).symm)).trans (map_zero _)
  rwa [map_sub, ← hm, map_sub, ← hm] at hm0

/-- Let `V = i_B W` for a one-dimensional `W`. Then some diagonal matrix `t` of determinant one acts
on the Jacquet module of `V` without `(t - 1)²` being zero there: for `t = diag(ϖ, ϖ⁻¹)` the two
eigenvalues have product `q⁻² ≠ 1`. -/
private theorem exists_apply_sub_apply_sub_notMem_coinvariantsKer {r : ℂˣ}
    (hr : (r : ℂ) ^ 2 = Nat.card 𝓀[F])
    {W : SmoothRep.{max v w} ℂ (leviSubgroup (id : Fin 2 → Fin 2) F)} (hW : finrank ℂ W.obj = 1)
    {V : SmoothRep.{max v w} ℂ (GL (Fin 2) F)}
    (hV : V = (normalizedParabolicIndGL.{0, v, 0, w} ℂ (id : Fin 2 → Fin 2) r).obj W) :
    ∃ t : leviSubgroup (id : Fin 2 → Fin 2) F, (t : GL (Fin 2) F).det = 1 ∧ ∃ f : V.obj,
      V.obj.ρ t (V.obj.ρ t f - f) - (V.obj.ρ t f - f) ∉
        Coinvariants.ker (V.obj.ρ.comp (unitriangularSubgroup (id : Fin 2 → Fin 2) F).subtype) := by
  obtain ⟨t, htdet, hwt, hc⟩ := exists_gl2WeylConj_eq_inv hr
  refine ⟨t, htdet, ?_⟩
  by_contra! h
  let J := (normalizedJacquetFunctorGL.{0, v, 0, max v w} ℂ (id : Fin 2 → Fin 2) r).obj V
  set c : ℂˣ := blockModulusChar F (id : Fin 2 → Fin 2) r
    (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup t)
  let D : J.obj →ₗ[ℂ] J.obj := (c : ℂ) • J.obj.ρ t
  have hD (y : J.obj) : D (D y - y) - (D y - y) = 0 := smul_apply_sub_apply_sub_eq_zero r h rfl y
  subst hV
  -- On the line `W` the matrices `t` and `t⁻¹` act by inverse scalars `β` and `β'`.
  have := nontrivial_of_finrank_eq_succ hW
  obtain ⟨x, hx⟩ := exists_ne (0 : W.obj)
  obtain ⟨β, hβ⟩ := (finrank_eq_one_iff_of_ne_zero' x hx).1 hW (W.obj.ρ t x)
  obtain ⟨β', hβ'⟩ := (finrank_eq_one_iff_of_ne_zero' x hx).1 hW (W.obj.ρ t⁻¹ x)
  have hββ' : β * β' = 1 := by
    have h1 : W.obj.ρ t (W.obj.ρ t⁻¹ x) = x := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    rw [← hβ', map_smul, ← hβ, smul_smul, mul_comm] at h1
    exact smul_left_injective ℂ hx (h1.trans (one_smul ℂ x).symm)
  obtain ⟨U, hUN, ho, hc', -⟩ :=
    exists_le_unitriangularSubgroup_isOpen_isCompact_hasUnitProOrder (F := F) (id : Fin 2 → Fin 2)
      (FiniteField.isUnit_natCast_natCard_iff.1 (hr ▸ r.isUnit.pow 2))
  have hex := shortExact_gl2NormalizedBigCellHom_counit.{0, v, w} hUN ho hc' hr W
  let i := (gl2NormalizedBigCellHom.{0, v, w} hUN ho hc' hr).app W
  let p := (normalizedJacquetAdjunctionGL.{0, v, 0, w} ℂ id r).counit.app W
  let i' : W.obj →ₗ[ℂ] J.obj := i.hom.hom.toLinearMap
  let p' : J.obj →ₗ[ℂ] W.obj := p.hom.hom.toLinearMap
  have hi (z : W.obj) : D (i' z) = (c : ℂ) • i' (W.obj.ρ t⁻¹ z) :=
    (congrArg ((c : ℂ) • ·) (Rep.hom_comm_apply i.hom t z).symm).trans
      (congrArg (fun s ↦ (c : ℂ) • i' (W.obj.ρ s z)) hwt)
  have hp (z : J.obj) : p' (D z) = ((c : ℂ) • W.obj.ρ t) (p' z) :=
    (map_smul p' (c : ℂ) (J.obj.ρ t z)).trans
      (congrArg ((c : ℂ) • ·) (Rep.hom_comm_apply p.hom t z))
  -- So `t` has the eigenvalues `c β'` and `c β`, which are both `1`.
  have h₁ : (c : ℂ) * β' = 1 := by
    have hinj : Function.Injective i' := (mono_iff_injective _).1 hex.mono_f
    refine eq_one_of_apply_sub_apply_sub_eq_zero (e := i' x) ?_ ?_ (hD _)
    · exact (map_ne_zero_iff i' hinj).2 hx
    · rw [hi, ← hβ', map_smul, smul_smul]
  have h₂ : (c : ℂ) * β = 1 := by
    obtain ⟨y, hy⟩ : ∃ y, p' y = x := (epi_iff_surjective _).1 hex.epi_g x
    refine eq_one_of_apply_sub_apply_sub_eq_zero (D := (c : ℂ) • W.obj.ρ t) hx ?_ ?_
    · rw [LinearMap.smul_apply, ← hβ, smul_smul]
    · simpa only [map_sub, hp, map_zero, hy] using congrArg p' (hD y)
  exact hc (by linear_combination (c : ℂ) * β * h₁ + h₂ - (c : ℂ) ^ 2 * hββ')

variable {r : ℂˣ} (hr : (r : ℂ) ^ 2 = Nat.card 𝓀[F])
  {W : SmoothRep.{max v w} ℂ (leviSubgroup (id : Fin 2 → Fin 2) F)} (hW : finrank ℂ W.obj = 1)

include hr hW

/-- **The Jacquet module detects the subrepresentations of a principal series of `GL₂(F)`**: for a
one-dimensional `W`, the map that sends a subrepresentation `S` of `i_B W` to its image in the
coinvariants of the upper unitriangular matrices is strictly monotone. -/
theorem strictMono_map_coinvariantsMk_normalizedParabolicIndGL_fin_two :
    StrictMono fun S : Subrepresentation
        ((normalizedParabolicIndGL.{0, v, 0, w} ℂ (id : Fin 2 → Fin 2) r).obj W).obj.ρ ↦
      S.toSubmodule.map (Coinvariants.mk
        (((normalizedParabolicIndGL.{0, v, 0, w} ℂ (id : Fin 2 → Fin 2) r).obj W).obj.ρ.comp
          (unitriangularSubgroup (id : Fin 2 → Fin 2) F).subtype)) := by
  generalize hV : (normalizedParabolicIndGL.{0, v, 0, w} ℂ (id : Fin 2 → Fin 2) r).obj W = V
  intro S T hST
  refine lt_of_le_not_ge (Submodule.map_mono hST.le) fun hle ↦ ?_
  rw [Submodule.map_le_iff_le_comap, Submodule.comap_map_eq, Coinvariants.ker_mk] at hle
  obtain ⟨t, ht, f, hf⟩ := exists_apply_sub_apply_sub_notMem_coinvariantsKer hr hW hV.symm
  have := V.property
  have hρ (φ : AddChar F ℂˣ) (hφ : IsSmoothCharacter φ.toMonoidHom) (h1 : φ ≠ 1) :
      finrank ℂ (V.obj.ρ.whittakerFunctionals (n := 1) φ) = 1 := by
    subst hV
    exact (finrank_whittakerFunctionals_normalizedParabolicIndGL_fin_two hφ h1 W).trans hW
  obtain ⟨hS, hT⟩ := apply_eq_self_and_apply_sub_mem_of_le_sup_coinvariantsKer hρ hST
    (by rwa [upperUnitriangularGroup_eq_unitriangularSubgroup_id]) ht
  -- The vector `t f - f` of `T` is `s + n` with `s ∈ S` fixed by `t`, and `t` normalizes `N`.
  obtain ⟨s, hs, n, hn, hsn⟩ := Submodule.mem_sup.1 (hle (hT f))
  refine hf ?_
  have htn : V.obj.ρ t n ∈
      Coinvariants.ker (V.obj.ρ.comp (unitriangularSubgroup (id : Fin 2 → Fin 2) F).subtype) := by
    have htN : (t : GL (Fin 2) F) ∈ Subgroup.normalizer
        (unitriangularSubgroup (id : Fin 2 → Fin 2) F : Set (GL (Fin 2) F)) :=
      blockTriangularGroup_le_normalizer_unitriangularSubgroup F id
        (leviSubgroup_le_blockTriangularGroup t.property)
    have hmap := map_coinvariantsKer_comp_subtype V.obj.ρ t
      (unitriangularSubgroup (id : Fin 2 → Fin 2) F)
    rw [show MulAut.conj (t : GL (Fin 2) F) • unitriangularSubgroup (id : Fin 2 → Fin 2) F = _ from
      Subgroup.mem_normalizer_iff_map_conj_eq.1 htN] at hmap
    exact hmap.le (Submodule.mem_map_of_mem hn)
  rw [← hsn, map_add, hS s hs, add_sub_add_left_eq_sub]
  exact Submodule.sub_mem _ htn hn

/-- **The length of a principal series of `GL₂(F)`** is at most two, the order of the Weyl group:
for a one-dimensional `W`, chains of subrepresentations of `i_B W` have length at most two. -/
theorem length_normalizedParabolicIndGL_fin_two_le :
    Module.length (MonoidAlgebra ℂ (GL (Fin 2) F))
      ((normalizedParabolicIndGL.{0, v, 0, w} ℂ (id : Fin 2 → Fin 2) r).obj W).obj.ρ.asModule ≤
        2 := by
  set V := (normalizedParabolicIndGL.{0, v, 0, w} ℂ (id : Fin 2 → Fin 2) r).obj W
  let N := unitriangularSubgroup (id : Fin 2 → Fin 2) F
  have hfin : finrank ℂ (Coinvariants (V.obj.ρ.comp N.subtype)) = 2 := by
    have h := finrank_normalizedJacquetFunctorGL_normalizedParabolicIndGL_fin_two.{0, v, w} (r := r)
      (hr ▸ r.isUnit.pow 2) W
    rw [hW, mul_one] at h
    exact (Submodule.quotEquivOfEq _ _ (coinvariantsKer_comp_subtype_subgroupOf V.obj.ρ
      (unitriangularSubgroup_le_blockTriangularGroup _))).finrank_eq.symm.trans h
  have := Module.finite_of_finrank_eq_succ hfin
  have hmono := (strictMono_map_coinvariantsMk_normalizedParabolicIndGL_fin_two hr hW).comp
    (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := V.obj.ρ)).symm.strictMono
  have hle := Order.krullDim_le_of_strictMono _ hmono
  rw [← Module.coe_length, ← Module.coe_length, Module.length_eq_finrank, hfin] at hle
  exact_mod_cast hle

/-- **No constituent of a principal series of `GL₂(F)` is killed by the Jacquet functor**: for a
one-dimensional `W`, every nonzero quotient `π` of a subrepresentation `T` of `i_B W` has a nonzero
Jacquet module. -/
theorem nontrivial_normalizedJacquetFunctorGL_fin_two_of_mono_of_epi
    {T π : SmoothRep.{max v w} ℂ (GL (Fin 2) F)}
    (j : T ⟶ (normalizedParabolicIndGL.{0, v, 0, w} ℂ (id : Fin 2 → Fin 2) r).obj W) [Mono j]
    (e : T ⟶ π) [Epi e] [Nontrivial π.obj] :
    Nontrivial ((normalizedJacquetFunctorGL.{0, v, 0, max v w} ℂ (id : Fin 2 → Fin 2) r).obj
      π).obj := by
  by_contra hπ
  rw [not_nontrivial_iff_subsingleton] at hπ
  let N := unitriangularSubgroup (id : Fin 2 → Fin 2) F
  have he : Function.Surjective e.hom.hom := (epi_iff_surjective e).1 ‹_›
  have hj : Function.Injective j.hom.hom := (mono_iff_injective j).1 ‹_›
  -- The Jacquet module of `π` is zero, so `T` is the sum of `ker e` and of `T(N)`.
  have hker : Coinvariants.ker (π.obj.ρ.comp N.subtype) = ⊤ :=
    (coinvariantsKer_comp_subtype_subgroupOf π.obj.ρ
      (unitriangularSubgroup_le_blockTriangularGroup _)).symm.trans
        ((Coinvariants.subsingleton_iff _).1 hπ)
  have hT (x : T.obj) :
      x ∈ LinearMap.ker e.hom.hom.toLinearMap ⊔ Coinvariants.ker (T.obj.ρ.comp N.subtype) := by
    have hsup := (e.hom.hom.res N.subtype).ker_coinvariantsMk_comp_of_surjective
      (by rwa [IntertwiningMap.coe_res])
    rw [IntertwiningMap.toLinearMap_res] at hsup
    exact hsup.le ((Coinvariants.mk_eq_zero _).2 (hker ▸ Submodule.mem_top))
  let S' := (j.hom.hom.comp e.hom.hom.ker.subtype).range
  have hS' {v} : v ∈ S' ↔ ∃ z, e.hom.hom z = 0 ∧ j.hom.hom z = v := by
    rw [IntertwiningMap.mem_range]
    simp only [IntertwiningMap.comp_apply, Subrepresentation.coe_subtype, Subtype.exists,
      Subrepresentation.mem_toSubmodule, IntertwiningMap.mem_ker, exists_prop]
  obtain ⟨y, hy⟩ := exists_ne (0 : π.obj)
  obtain ⟨x, rfl⟩ := he y
  have hlt : S' < j.hom.hom.range := by
    refine lt_of_le_of_ne ?_ fun heq ↦ hy ?_
    · intro v hv
      obtain ⟨z, -, rfl⟩ := hS'.1 hv
      exact ⟨z, rfl⟩
    · obtain ⟨z, hz, hzx⟩ := hS'.1 (heq ▸ ⟨x, rfl⟩ : j.hom.hom x ∈ S')
      exact hj hzx ▸ hz
  refine (strictMono_map_coinvariantsMk_normalizedParabolicIndGL_fin_two hr hW hlt).not_ge ?_
  rw [Submodule.map_le_iff_le_comap, Submodule.comap_map_eq, Coinvariants.ker_mk]
  rintro _ ⟨x, rfl⟩
  obtain ⟨z, hz, n, hn, rfl⟩ := Submodule.mem_sup.1 (hT x)
  rw [map_add]
  exact Submodule.add_mem_sup (hS'.2 ⟨z, hz, rfl⟩) <|
    (Representation.coinvariantsKer_map_le (T.obj.ρ.comp N.subtype)
      (ρ' := ((normalizedParabolicIndGL.{0, v, 0, w} ℂ id r).obj W).obj.ρ.comp N.subtype)
        _root_.id j.hom.hom.toLinearMap fun n ↦ Rep.hom_comm_apply j.hom (n : GL (Fin 2) F))
          (Submodule.mem_map_of_mem hn)

omit hr hW in
/-- The normalized Jacquet functor of the Borel subgroup of `GL₂(F)` preserves monomorphisms of
smooth complex representations. -/
private theorem mono_normalizedJacquetFunctorGL_fin_two_map (r : ℂˣ)
    {T V : SmoothRep.{w} ℂ (GL (Fin 2) F)} (j : T ⟶ V) [Mono j] :
    Mono ((normalizedJacquetFunctorGL.{0, v, 0, w} ℂ (id : Fin 2 → Fin 2) r).map j) := by
  have hq : (Nat.card 𝓀[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  obtain ⟨K, hK, hNK, hKi⟩ :=
    exists_monotone_isOpen_isCompact_hasUnitProOrder_unitriangularSubgroup_eq_iSup (F := F)
      (id : Fin 2 → Fin 2) (FiniteField.isUnit_natCast_natCard_iff.1 hq.isUnit)
  have (i : ℕ) : CompactSpace (K i) := isCompact_iff_compactSpace.1 (hKi i).2.1
  have hKP (i : ℕ) : K i ≤ blockTriangularGroup F (id : Fin 2 → Fin 2) :=
    (le_iSup K i).trans (hNK ▸ unitriangularSubgroup_le_blockTriangularGroup id)
  have (i : ℕ) : CompactSpace ((K i).subgroupOf (blockTriangularGroup F id)) :=
    (Subgroup.subgroupOfContinuousMulEquivOfLe (hKP i)).symm.toHomeomorph.compactSpace
  let J := normalizedJacquetFunctor.{0, v, v, w} ℂ
    (subgroupInclusion leviSubgroup_le_blockTriangularGroup :
      leviSubgroup (id : Fin 2 → Fin 2) F →ₜ* blockTriangularGroup F id)
    (blockTriangularGroup_le_normalizer_unitriangularSubgroup F id)
    (one_lt_natCard_residueField (K := F) (R := ℕ))
    (fun p ↦ ⟨_, conjModulus_unitriangularSubgroup_eq_zpow p⟩) r
  have : J.PreservesHomology :=
    preservesHomology_normalizedJacquetFunctor_of_hasUnitProOrder _ _ _ _ _
      (K := fun i ↦ (K i).subgroupOf (blockTriangularGroup F id))
      (Monotone.directed_le fun _ _ hij ↦ Subgroup.subgroupOf_mono _ (hK hij))
      ((congrArg (Subgroup.subgroupOf · _) hNK).trans (Subgroup.subgroupOf_iSup hKP))
      fun i ↦ (Subgroup.hasUnitProOrder_subgroupOf_iff (hKP i)).2 (hKi i).2.2
  have := J.preservesFiniteLimits_of_preservesHomology
  exact inferInstanceAs (Mono (J.map ((resBlockTriangular ℂ id).map j)))

/-- **The constituents of a principal series of `GL₂(F)` embed in the principal series of the Weyl
conjugates**: for a one-dimensional `W`, every irreducible quotient `π` of a subrepresentation `T`
of `i_B W` embeds in `i_B W` or in `i_B W^w`, where `W^w` is the representation `t ↦ W(w t w⁻¹)` of
the diagonal matrices. -/
theorem exists_injective_hom_normalizedParabolicIndGL_fin_two_of_mono_of_epi
    {T π : SmoothRep.{max v w} ℂ (GL (Fin 2) F)}
    (j : T ⟶ (normalizedParabolicIndGL.{0, v, 0, w} ℂ (id : Fin 2 → Fin 2) r).obj W) [Mono j]
    (e : T ⟶ π) [Epi e] [hπ : π.obj.ρ.IsIrreducible] :
    (∃ f : π ⟶ (normalizedParabolicIndGL.{0, v, 0, w} ℂ (id : Fin 2 → Fin 2) r).obj W,
      Function.Injective f.hom.hom) ∨
    ∃ f : π ⟶ (normalizedParabolicIndGL.{0, v, 0, w} ℂ (id : Fin 2 → Fin 2) r).obj
      ((resFunctor ℂ (gl2WeylConj F)).obj W), Function.Injective f.hom.hom := by
  let rB := normalizedJacquetFunctorGL.{0, v, 0, max v w} ℂ (F := F) (id : Fin 2 → Fin 2) r
  let adj := normalizedJacquetAdjunctionGL.{0, v, 0, w} ℂ (F := F) (id : Fin 2 → Fin 2) r
  have := hπ.nontrivial
  have hnt := nontrivial_normalizedJacquetFunctorGL_fin_two_of_mono_of_epi hr hW j e
  -- By Frobenius reciprocity a nonzero map from the Jacquet module gives an embedding.
  have key {X : SmoothRep.{max v w} ℂ (leviSubgroup (id : Fin 2 → Fin 2) F)}
      (h : ∃ f : rB.obj π ⟶ X, f ≠ 0) :
      ∃ f : π ⟶ (normalizedParabolicIndGL.{0, v, 0, w} ℂ (id : Fin 2 → Fin 2) r).obj X,
        Function.Injective f.hom.hom := by
    obtain ⟨f, hf⟩ := h
    refine ⟨adj.homEquiv π X f, (IsIrreducible.injective_or_eq_zero _).resolve_right fun h0 ↦ hf ?_⟩
    have h0' : adj.homEquiv π X f = 0 := ObjectProperty.hom_ext _ (Rep.hom_ext h0)
    exact (adj.homEquiv π X).injective (h0'.trans (adj.homAddEquiv_zero π X).symm)
  have := mono_normalizedJacquetFunctorGL_fin_two_map r j
  have := Functor.preservesEpimorphisms_of_adjunction adj
  -- The lines `W` and `W^w` are simple objects.
  have hs (X : SmoothRep.{max v w} ℂ (leviSubgroup (id : Fin 2 → Fin 2) F))
      (hX : finrank ℂ X.obj = 1) : Simple X :=
    have : Simple ((ι ℂ _).obj X) :=
      (Rep.simple_iff_isIrreducible _).2 (isIrreducible_of_finrank_eq_one _ hX)
    (ι ℂ _).simple_of_simple_obj X
  have : Simple ((𝟭 (SmoothRep.{max v w} ℂ (leviSubgroup (id : Fin 2 → Fin 2) F))).obj W) :=
    hs W hW
  have := hs ((resFunctor ℂ (gl2WeylConj F)).obj W) hW
  obtain ⟨U, hUN, ho, hc, -⟩ :=
    exists_le_unitriangularSubgroup_isOpen_isCompact_hasUnitProOrder (F := F) (id : Fin 2 → Fin 2)
      (FiniteField.isUnit_natCast_natCard_iff.1 (hr ▸ r.isUnit.pow 2))
  have hex := shortExact_gl2NormalizedBigCellHom_counit.{0, v, w} hUN ho hc hr W
  refine (hex.exists_ne_zero_of_mono_of_epi (rB.map j) (rB.map e) fun h0 ↦ ?_).symm.imp key key
  obtain ⟨y, hy⟩ := exists_ne (0 : (rB.obj π).obj)
  exact hy (congrArg (fun f : rB.obj π ⟶ rB.obj π ↦ f.hom.hom y) ((IsZero.iff_id_eq_zero _).1 h0))

end TauCeti.SmoothRep
