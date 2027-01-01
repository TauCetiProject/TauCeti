/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Smooth.Jacquet.BlockExponent
public import TauCeti.RepresentationTheory.Smooth.Jacquet.Normalized.GeneralLinear
public import TauCeti.RepresentationTheory.Smooth.Jacquet.Steinberg.BigCell
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.LocalField
import TauCeti.LinearAlgebra.LinearMap.Ker
import TauCeti.Topology.Instances.Matrix

/-!
# The Jacquet module of the Steinberg representation of `GL₂`

Let `F` be a nonarchimedean local field whose residue field has order `q`, let `B = T N` be the
upper triangular subgroup of `GL₂(F)`, and let `St` be the Steinberg representation with
coefficients in an `R`-module `M`, the space of locally constant functions on the projective line
`GL₂(F) ⧸ B` modulo the constant functions. Assume that `q` is a unit of `R`. Integration over the
big cell identifies the `N`-coinvariants of `St` with `M`, and `T` acts on them by the modulus
character `δ_B` (`TauCeti.GL2.steinbergIntegral`). This file draws three consequences.

* If `M ≠ 0` is torsion-free over the domain `R`, then along every parabolic subgroup `P` which
  contains `T` the only exponent of `St` is the modulus character `δ_P`.
* If `r² = q` in `R`, the normalized Jacquet module `r_B(St)` is `M`, on which `T` acts by the
  square root `δ_B^{1/2}` of the modulus character defined by `r`.
* If `R = M = k` is a field and `St` is irreducible, for instance if `k` has characteristic `0`,
  then by Frobenius reciprocity `St` embeds into the normalized parabolic induction
  `i_B(δ_B^{1/2})`.

## Main definitions

* `TauCeti.GL2.normalizedJacquetSteinbergEquiv μ`: the isomorphism of `r_B(St)` with `M`, for a
  Haar measure `μ` on `N`.

## Main results

* `TauCeti.GL2.isBlockExponent_generalizedSteinberg_empty_iff`: the exponents of `St`.
* `TauCeti.GL2.nonempty_normalizedJacquetSteinbergEquiv`: `r_B(St)` is isomorphic to `M` with the
  action of `T` by `δ_B^{1/2}`.
* `TauCeti.GL2.exists_injective_steinberg_hom_normalizedParabolicIndGL`: `St` embeds into
  `i_B(δ_B^{1/2})`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §8.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §9.
-/

public section

noncomputable section

open CategoryTheory Matrix Representation ValuativeRel

namespace TauCeti.GL2

universe u v w

section Coefficients

variable {R : Type u} {F : Type v} {M : Type w} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CommRing R] [AddCommGroup M] [Module R M]

/-- The upper unitriangular subgroup of `GL₂(F)`. -/
local notation "𝓝" => unitriangularSubgroup (id : Fin 2 → Fin 2) F

/-- The Steinberg representation of `GL₂(F)` with coefficients in `M`, the locally constant
functions on the projective line modulo the constant functions. -/
local notation "𝓢t" => TitsSystem.generalizedSteinberg (glTitsSystem F 1) R M ∅

/-- The character `δ_B^{1/2}` of the diagonal torus of `GL₂(F)`, for a square root `r` of `q`. -/
local notation "δ½" r => MonoidHom.comp (blockModulusChar F (id : Fin 2 → Fin 2) r)
  (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup)

section Exponent

/-- If the order of the residue field is a unit of `R`, then `N` has a Haar measure with values in
`R` which takes the value `1` on a compact open subgroup. -/
private theorem exists_haarMeasureWithValues (hq : IsUnit (Nat.card 𝓀[F] : R)) :
    ∃ (μ : HaarMeasureWithValues R 𝓝) (U : OpenSubgroup 𝓝) (hU : IsCompact (U : Set 𝓝)),
      μ (U.toCompactOpens hU) = 1 := by
  obtain ⟨K, hKc, hK, -⟩ :=
    (GeneralLinear.hasCofinalUnitProOrder F (Fin 2) hq).exists_openSubgroup_subset Filter.univ_mem
  have hN : IsClosed (𝓝 : Set (GL (Fin 2) F)) := by
    convert (isClosed_setOfPred_forall_apply_eq (fun i j : Fin 2 ↦ j ≤ i)
      (1 : Matrix _ _ F)).preimage Units.continuous_val
    ext g
    simp [mem_unitriangularSubgroup, blockUnitriangular_iff_forall_le]
  have hU := OpenSubgroup.isCompact_comap_subtype hKc hN
  exact ⟨.normalized R _ hU (hK.comap_subtype hKc _), _, hU,
    HaarMeasureWithValues.normalized_apply_self _ _⟩

/-- The linear form `λ` identifies the unnormalized Jacquet module for a ranking `b` which defines
the upper triangular subgroup, and the block-scalar matrices act on it by the modulus character. So
the exponents along `b` are determined by this action. -/
private theorem isBlockExponent_iff_of_strictMono [IsDomain R] [Module.IsTorsionFree R M]
    [Nontrivial M] {α : Type*} [LinearOrder α] {b : Fin 2 → α} (hb : StrictMono b) {q : Rˣ}
    (hq : (q : R) = Nat.card 𝓀[F]) {χ : (α → Fˣ) →* Rˣ} :
    IsBlockExponent 𝓢t b χ ↔
      χ = (blockModulusChar F b q).comp (BlockTriangularGroup.blockScalar b) := by
  obtain ⟨μ, U, hU, hμ⟩ := exists_haarMeasureWithValues (F := F) (hq ▸ q.isUnit)
  have hN : unitriangularSubgroup b F = 𝓝 := Subgroup.ext fun g ↦ by
    simp [mem_unitriangularSubgroup, blockUnitriangular_iff_forall_le, hb.le_iff_le]
  have hker : Coinvariants.ker (((𝓢t).comp (blockTriangularGroup F b).subtype).comp
      (BlockTriangularGroup.diagBlocks F b).ker.subtype) =
        LinearMap.ker (steinbergIntegral M μ) := by
    rw [ker_steinbergIntegral hU (hμ ▸ isUnit_one), BlockTriangularGroup.ker_diagBlocks,
      coinvariantsKer_comp_subtype_subgroupOf _ (unitriangularSubgroup_le_blockTriangularGroup b),
      hN]
  -- `λ(a v) = δ_B(a) λ(v)` for a block-scalar matrix `a`.
  have hact (a : α → Fˣ) (v) : steinbergIntegral M μ
      (((𝓢t).comp (blockTriangularGroup F b).subtype) (BlockTriangularGroup.blockScalar b a) v) =
        (blockModulusChar F b q (BlockTriangularGroup.blockScalar b a) : R) •
          steinbergIntegral M μ v := by
    let t : leviSubgroup (id : Fin 2 → Fin 2) F := ⟨_, diagGL_mem_leviSubgroup id (a ∘ b)⟩
    have h := steinbergIntegral_apply_of_mem_leviSubgroup μ hq t v
    have h' : Subgroup.inclusion leviSubgroup_le_blockTriangularGroup t =
        BlockTriangularGroup.blockScalar id (a ∘ b) :=
      Subtype.ext (BlockTriangularGroup.coe_blockScalar _).symm
    have h'' : ((BlockTriangularGroup.blockScalar b a : blockTriangularGroup F b) :
        GL (Fin 2) F) = t := BlockTriangularGroup.coe_blockScalar _
    rw [MonoidHom.comp_apply, Subgroup.subtype_apply, h'', h, h']
    simp only [Units.blockModulusChar_apply, blockRadicalAdDet_blockScalar, hb.lt_iff_lt, id,
      Function.comp_apply]
  simp only [isBlockExponent_def, isJacquetExponent_iff_exists_notMem_ker, hker, LinearMap.mem_ker,
    map_sub, map_smul, hact, ← sub_smul]
  constructor
  · rintro ⟨v, hv, h⟩
    refine MonoidHom.ext fun a ↦ Units.ext (sub_eq_zero.1 ?_).symm
    exact (smul_eq_zero.1 (h a)).resolve_right hv
  · rintro rfl
    obtain ⟨m, hm⟩ := exists_ne (0 : M)
    obtain ⟨v, rfl⟩ := steinbergIntegral_surjective hU (hμ ▸ isUnit_one) m
    exact ⟨v, hm, fun a ↦ by simp⟩

/-- Along a constant ranking, whose parabolic subgroup is `GL₂(F)`, the only exponent is trivial. -/
private theorem isBlockExponent_const_iff [IsDomain R] [Module.IsTorsionFree R M] [Nontrivial M]
    {α : Type*} [LinearOrder α] {x : α} (hq : IsUnit (Nat.card 𝓀[F] : R))
    {χ : (α → Fˣ) →* Rˣ} : IsBlockExponent 𝓢t (fun _ ↦ x) χ ↔ χ = 1 := by
  constructor
  · intro h
    have : IsTrivial (((𝓢t).comp (blockTriangularGroup F fun _ : Fin 2 ↦ x).subtype).comp
        (BlockTriangularGroup.diagBlocks F fun _ : Fin 2 ↦ x).ker.subtype) := ⟨fun n ↦ by
      have hn : ((n : blockTriangularGroup F fun _ : Fin 2 ↦ x) : GL (Fin 2) F) = 1 :=
        Units.ext (Matrix.ext fun i j ↦
          BlockTriangularGroup.mem_ker_diagBlocks_iff.1 n.property i j rfl)
      simp [hn, Module.End.one_eq_id]⟩
    rw [isBlockExponent_def, isJacquetExponent_iff_exists_notMem_ker, coinvariantsKer_eq_bot] at h
    obtain ⟨v, hv, h⟩ := h
    obtain ⟨n, hn⟩ : ∃ n, (steinbergBigCellEquiv R F M v).val n ≠ 0 := by
      by_contra! h0
      refine hv ((Submodule.mem_bot _).2 ((steinbergBigCellEquiv R F M).injective ?_))
      rw [map_zero]
      exact LocallyConstant.compactlySupported.ext h0
    refine MonoidHom.ext fun a ↦ Units.ext ?_
    have ha := h a
    rw [MonoidHom.comp_apply, Subgroup.subtype_apply, BlockTriangularGroup.coe_blockScalar,
      diagGL_const, generalizedSteinberg_empty_scalar_apply, Submodule.mem_bot, sub_eq_zero] at ha
    have hn' : (1 : R) • (steinbergBigCellEquiv R F M v).val n =
        (χ a : R) • (steinbergBigCellEquiv R F M v).val n := by
      simpa using congrArg (fun w ↦ (steinbergBigCellEquiv R F M w).val n) ha
    exact (smul_left_injective R hn hn').symm
  · rintro rfl
    obtain ⟨μ, U, hU, hμ⟩ := exists_haarMeasureWithValues (F := F) hq
    have := (steinbergIntegral_surjective (M := M) hU (hμ ▸ isUnit_one)).nontrivial
    exact isBlockExponent_const (ω := 1) (by simp) x

/-- **The exponents of the Steinberg representation of `GL₂(F)`**: along every ranking `b` of the
two indices there is exactly one, the modulus character `δ_P` of the parabolic subgroup `P` which
`b` defines. Here `q` is the order of the residue field, a unit of `R`. If `b` is constant, `P` is
`GL₂(F)` and the exponent is trivial. -/
theorem isBlockExponent_generalizedSteinberg_empty_iff [IsDomain R] [Module.IsTorsionFree R M]
    [Nontrivial M] {α : Type*} [LinearOrder α] {b : Fin 2 → α} {q : Rˣ}
    (hq : (q : R) = Nat.card 𝓀[F]) {χ : (α → Fˣ) →* Rˣ} :
    IsBlockExponent 𝓢t b χ ↔
      χ = (blockModulusChar F b q).comp (BlockTriangularGroup.blockScalar b) := by
  rcases lt_trichotomy (b 0) (b 1) with h | h | h
  · exact isBlockExponent_iff_of_strictMono (Fin.strictMono_iff_lt_succ.2 <| by simpa) hq
  · obtain ⟨x, rfl⟩ : ∃ x, b = fun _ ↦ x := ⟨b 0, funext <| Fin.forall_fin_two.2 ⟨rfl, h.symm⟩⟩
    rw [isBlockExponent_const_iff (hq ▸ q.isUnit)]
    refine Eq.congr_right (MonoidHom.ext fun a ↦ ?_)
    simp [Units.blockModulusChar_apply, blockRadicalAdDet_blockScalar]
  · -- Exchanging the two indices reduces to the first case.
    rw [← isBlockExponent_comp_symm_iff (Equiv.swap 0 1), isBlockExponent_iff_of_strictMono
      (Fin.strictMono_iff_lt_succ.2 <| by simpa) hq]
    refine Eq.congr_right (MonoidHom.ext fun a ↦ ?_)
    simp only [MonoidHom.comp_apply, Units.blockModulusChar_apply,
      blockRadicalAdDet_blockScalar_comp_symm]

end Exponent

section Normalized

/-- The linear form `λ` induces an isomorphism of the coinvariants of the Steinberg representation
under `N`, as a subgroup of the upper triangular subgroup, with `M`. -/
private def coinvariantsLinearEquiv (μ : HaarMeasureWithValues R 𝓝)
    {U : OpenSubgroup 𝓝} (hU : IsCompact (U : Set 𝓝)) (hμ : IsUnit (μ (U.toCompactOpens hU))) :
    Coinvariants (((𝓢t).comp (blockTriangularGroup F id).subtype).comp
      ((𝓝).subgroupOf (blockTriangularGroup F id)).subtype) ≃ₗ[R] M :=
  (Coinvariants.mk _).equivOfSurjectiveOfKerEq (steinbergIntegral M μ)
    (Coinvariants.mk_surjective _) (steinbergIntegral_surjective hU hμ) <| by
      rw [Coinvariants.ker_mk, ker_steinbergIntegral hU hμ,
        coinvariantsKer_comp_subtype_subgroupOf _
          (unitriangularSubgroup_le_blockTriangularGroup id)]

private theorem coinvariantsLinearEquiv_mk (μ : HaarMeasureWithValues R 𝓝)
    {U : OpenSubgroup 𝓝} (hU : IsCompact (U : Set 𝓝)) (hμ : IsUnit (μ (U.toCompactOpens hU))) (v) :
    coinvariantsLinearEquiv (M := M) μ hU hμ (Coinvariants.mk _ v) = steinbergIntegral M μ v :=
  LinearMap.equivOfSurjectiveOfKerEq_apply _ _ _ _ _ v

/-- **The normalized Jacquet module of the Steinberg representation of `GL₂(F)`** is the module `M`
of coefficients, on which the diagonal torus acts by `δ_B^{1/2}`. The isomorphism sends the class
of `v` to `∫_N (v(n w B) - v(B)) dμ(n)`, for a Haar measure `μ` on `N` which takes an invertible
value on a compact open subgroup. -/
def normalizedJacquetSteinbergEquiv (μ : HaarMeasureWithValues R 𝓝)
    {U : OpenSubgroup 𝓝} (hU : IsCompact (U : Set 𝓝))
    (hμ : IsUnit (μ (U.toCompactOpens hU))) {r : Rˣ} (hr : (r : R) ^ 2 = Nat.card 𝓀[F]) :
    Representation.Equiv
      ((SmoothRep.normalizedJacquetFunctorGL R id r).obj (SmoothRep.of 𝓢t)).obj.ρ
      (charTwist (δ½ r) (trivial R _ M)) :=
  .mk (coinvariantsLinearEquiv μ hU hμ) fun g ↦ LinearMap.ext fun x ↦ by
    obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective
      (((𝓢t).comp (blockTriangularGroup F id).subtype).comp
        ((𝓝).subgroupOf (blockTriangularGroup F id)).subtype) x
    have hq : ((r ^ 2 : Rˣ) : R) = Nat.card 𝓀[F] := by rw [Units.val_pow_eq_pow_val, hr]
    have h := (coinvariantsLinearEquiv_mk μ hU hμ _).trans
      (steinbergIntegral_apply_of_mem_leviSubgroup (M := M) μ hq g v)
    -- `δ_B^{-1/2} δ_B = δ_B^{1/2}`
    refine ((congrArg (coinvariantsLinearEquiv μ hU hμ)
      (SmoothRep.normalizedJacquetFunctorGL_obj_obj_ρ_apply_mk r (SmoothRep.of 𝓢t) g v)).trans
        ((LinearEquiv.map_smul _ (_ : R) _).trans (congrArg _ h))).trans ?_
    refine Eq.trans ?_ (congrArg (charTwist (δ½ r) (trivial R _ M) g)
      (coinvariantsLinearEquiv_mk μ hU hμ v)).symm
    rw [charTwist_apply_apply, trivial_apply, Units.blockModulusChar_pow, smul_smul]
    simp [sq]

/-- The isomorphism `normalizedJacquetSteinbergEquiv` sends the class of `v` to
`∫_N (v(n w B) - v(B)) dμ(n)`. This is not a `simp` lemma, because `simp` rewrites the restriction
of `St` to `B` in the left side. -/
theorem normalizedJacquetSteinbergEquiv_apply_mk (μ : HaarMeasureWithValues R 𝓝)
    {U : OpenSubgroup 𝓝} (hU : IsCompact (U : Set 𝓝))
    (hμ : IsUnit (μ (U.toCompactOpens hU))) {r : Rˣ} (hr : (r : R) ^ 2 = Nat.card 𝓀[F]) (v) :
    normalizedJacquetSteinbergEquiv (M := M) μ hU hμ hr (Coinvariants.mk
      (((SmoothRep.resBlockTriangular R id).obj (SmoothRep.of 𝓢t)).obj.ρ.comp
        ((𝓝).subgroupOf (blockTriangularGroup F id)).subtype) v) = steinbergIntegral M μ v :=
  coinvariantsLinearEquiv_mk μ hU hμ v

/-- **`r_B(St) ≅ δ_B^{1/2}`**: the normalized Jacquet module of the Steinberg representation of
`GL₂(F)` is isomorphic to the module `M` of coefficients, on which the diagonal torus acts by
`δ_B^{1/2}`. -/
theorem nonempty_normalizedJacquetSteinbergEquiv {r : Rˣ} (hr : (r : R) ^ 2 = Nat.card 𝓀[F]) :
    Nonempty (Representation.Equiv
      ((SmoothRep.normalizedJacquetFunctorGL R id r).obj (SmoothRep.of 𝓢t)).obj.ρ
      (charTwist (δ½ r) (trivial R _ M))) := by
  obtain ⟨μ, U, hU, hμ⟩ := exists_haarMeasureWithValues (F := F) (hr ▸ r.isUnit.pow 2)
  exact ⟨normalizedJacquetSteinbergEquiv μ hU (hμ ▸ isUnit_one) hr⟩

end Normalized

end Coefficients

section Embedding

variable {F : Type v} {k : Type (max v w)} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field k]

/-- **The Steinberg representation of `GL₂(F)` embeds into `i_B(δ_B^{1/2})`**, the normalized
parabolic induction of the square root of the modulus character of the upper triangular
subgroup `B`, for a square root `r` of the order `q` of the residue field, if it is irreducible. By
`TauCeti.GL2.isIrreducible_generalizedSteinberg_empty` it is irreducible if the pro-order of
`GL₂(𝒪)` is invertible in `k`, for instance if `k` has characteristic `0`. -/
theorem exists_injective_steinberg_hom_normalizedParabolicIndGL
    [(TitsSystem.generalizedSteinberg (glTitsSystem F 1) k k ∅).IsIrreducible]
    {r : kˣ} (hr : (r : k) ^ 2 = Nat.card 𝓀[F]) :
    ∃ f : SmoothRep.of (TitsSystem.generalizedSteinberg (glTitsSystem F 1) k k ∅) ⟶
      (SmoothRep.normalizedParabolicIndGL.{max v w, v, 0, w} k (id : Fin 2 → Fin 2) r).obj
        (Units.isSmoothCharacter_blockModulusChar_comp_inclusion r).smoothRep,
      Function.Injective f.hom.hom := by
  obtain ⟨e⟩ := nonempty_normalizedJacquetSteinbergEquiv (M := k) hr
  let e' : (SmoothRep.normalizedJacquetFunctorGL.{max v w, v, 0, max v w} k id r).obj
      (SmoothRep.of (TitsSystem.generalizedSteinberg (glTitsSystem F 1) k k ∅)) ≅
        (Units.isSmoothCharacter_blockModulusChar_comp_inclusion r).smoothRep :=
    SmoothRep.mkIso e.toLinearEquiv fun g ↦ by
      rw [IsSmoothCharacter.smoothRep_obj_ρ, ← charTwist_trivial]
      exact e.toIntertwiningMap.isIntertwining' g
  let adj := SmoothRep.normalizedJacquetAdjunctionGL.{max v w, v, 0, w} k (F := F)
    (id : Fin 2 → Fin 2) r
  refine ⟨adj.homEquiv _ _ e'.hom, (IsIrreducible.injective_or_eq_zero _).resolve_right fun h0 ↦ ?_⟩
  -- At `v` and `1 ∈ GL₂(F)`, the map takes the value `e [v]`.
  obtain ⟨x, hx⟩ := e.surjective 1
  obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective _ x
  have h1 := SmoothRep.normalizedJacquetAdjunctionGL_homEquiv_apply_hom_hom_apply_val_val.{
    max v w, v, 0, w} r e'.hom v 1
  rw [map_one, h0] at h1
  -- So it is not the zero map.
  exact one_ne_zero (α := k) (hx.symm.trans h1.symm)

end Embedding

end TauCeti.GL2
