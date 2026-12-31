/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Topology.Algebra.PointTopology.Group
import Mathlib.RingTheory.RingHom.Etale
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell.OpenImmersion
import TauCeti.Topology.Algebra.PointTopology.HopfIdeal
import TauCeti.Topology.Algebra.PointTopology.Smooth.Group.LocalField

/-!
# The point topology on dynamic subgroups

Let `λ` be a cocharacter of an affine group `G = Spec H` over a commutative semiring `R`, and let
`A` be a commutative `R`-algebra with a topology. A point of `G(A)` lies in the dynamic unipotent
subgroup `U(λ)` if its values at the coefficients of universal conjugation of negative degree are
zero, and those at the constant coefficients are given by the counit. Evaluation of points is
continuous, so `U(λ)(A)` is closed in `G(A)` if `A` is T1. Over rings, `U(λ)` is a closed subgroup
scheme, and `U(λ)(A)` is locally compact if the space of `A`-points of this scheme is.

For a point `g` of the dynamic parabolic subgroup `P(λ)(A)` the conjugates `λ(s) g λ(s)⁻¹` are
polynomial in `s`. So over a topological ring they extend to a family parametrized by all `s` in
`A`, continuous in `s` and `g` together. At `s = 0` it is trivial on `U(λ)(A)`, which gives the
contraction of `U(λ)(A)` by `λ(t)` for `t → 0`; at `g = 1` it is trivial for all `s`, which gives a
uniform bound on the conjugates of a point of `P(λ)(A)` close to `1`. No integral model of `G` is
needed. Over a nonarchimedean local field, the product of `U(λ)(E)` and a neighbourhood of `1` in
`P(-λ)(E)` is a neighbourhood of `1` in `G(E)`, because multiplication `U(λ) × P(-λ) → G` is étale.

## Main results

* `BialgHom.isClosed_unipotent`: `U(λ)(A)` is closed in `G(A)`.
* `BialgHom.locallyCompactSpace_unipotent`: `U(λ)(A)` is locally compact if the points of the
  coordinate ring of `U(λ)` are.
* `BialgHom.continuous_aeval_comp_extend`: the family `λ(s) g λ(s)⁻¹` for `g` in `P(λ)(A)`, extended
  to all `s` in `A`, is continuous in `s` and `g`.
* `BialgHom.tendsto_pointsHom_mul_mul_inv_nhds_one`: `λ(t) u λ(t)⁻¹ → 1` for `u` in `U(λ)(A)`, as
  `t → 0`.
* `BialgHom.eventually_forall_pointsHom_mul_mul_inv_mem`: the conjugates by `λ(t)`, for `t` in a
  compact set, of a point of `P(λ)(A)` close to `1` are uniformly close to `1`.
* `BialgHom.unipotent_mul_parabolic_inter_mem_nhds_one`: the big cell is a neighbourhood of `1`.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, 2nd ed. (2015), §2.1.
-/

public section

open Filter TauCeti TauCeti.Cocharacter TauCeti.PointTopology Topology WithConv
open scoped Pointwise TensorProduct

namespace BialgHom

/-- The points of the dynamic unipotent subgroup with values in a T1 algebra are closed in the
points of the ambient group. -/
theorem isClosed_unipotent {R H A : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
    [CommSemiring A] [Algebra R A] [TopologicalSpace A] [T1Space A]
    (l : H →ₐc[R] LaurentPolynomial R) :
    IsClosed (unipotent A l : Set (WithConv (H →ₐ[R] A))) := by
  have h_eq : (unipotent A l : Set (WithConv (H →ₐ[R] A))) =
      {g | (∀ h : H, ∀ n < 0, g.ofConv ((conjugationAlgHom l h).coeff n) = 0) ∧
        ∀ h : H, g.ofConv ((conjugationAlgHom l h).coeff 0) =
          algebraMap R A (Coalgebra.counit h)} := by
    ext g
    simp only [SetLike.mem_coe, mem_unipotent_iff, limit_eq_one_iff_coeff_conjugate,
      mem_parabolic_iff_forall_coeff_conjugate_eq_zero, coeff_conjugate, exists_prop,
      Set.mem_ofPred_eq]
  have h_fiber (a : H) (b : A) : IsClosed {g : WithConv (H →ₐ[R] A) | g.ofConv a = b} :=
    isClosed_singleton.preimage (continuous_eval_ofConv a)
  simp only [h_eq, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    h_fiber _ _).inter (isClosed_iInter fun _ ↦ h_fiber _ _)

/-- The points of a dynamic unipotent subgroup are a locally compact subgroup of the ambient points
if the points of its coordinate ring are a locally compact space. This holds, for example, over a
locally compact T1 topological ring if the dynamic unipotent subgroup is of finite type. The ambient
group need not be of finite type. -/
instance locallyCompactSpace_unipotent {R H A : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
    [CommRing A] [Algebra R A] [TopologicalSpace A] (l : H →ₐc[R] LaurentPolynomial R)
    [LocallyCompactSpace (WithConv ((H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) →ₐ[R] A))] :
    LocallyCompactSpace (unipotent A l) := by
  rw [← quotientPointsSubgroup_unipotentDefiningHopfIdeal]
  exact locallyCompactSpace_quotientPointsSubgroup A (.of R H) l.unipotentDefiningHopfIdeal

section Contraction

variable {R H A : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing A] [Algebra R A]
  [TopologicalSpace A] [IsTopologicalSemiring A] (l : H →ₐc[R] LaurentPolynomial R)

/-- **Conjugation by `λ(s)` extends continuously to `s = 0` on `P(λ)`.** For a point `g` of
`P(λ)(A)` the family `λ(s) g λ(s)⁻¹` is polynomial in `s`, so it has a value at every `s` in `A`,
and this value is jointly continuous in `s` and `g`. -/
theorem continuous_aeval_comp_extend :
    Continuous fun x : A × parabolic A l ↦
      toConv (((Polynomial.aeval x.1).restrictScalars R).comp (extend A l x.2).ofConv) := by
  refine continuous_withConv_iff.2 fun h ↦ ?_
  -- The degree of `h(l(T) g l(T)⁻¹)` in `T` is bounded independently of `g`.
  obtain ⟨N, hN⟩ := ((conjugationAlgHom l h).coeff.support.image Int.toNat).bddAbove
  have hdeg (g : parabolic A l) : ((extend A l g).ofConv h).natDegree < N + 1 := by
    refine Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn ↦ ?_)
    rw [coeff_extend, conjugationCoeff_apply]
    by_contra h0
    refine hn.not_ge (hN (Finset.mem_coe.2 (Finset.mem_image.2 ⟨n, ?_, Int.toNat_natCast n⟩)))
    exact Finsupp.mem_support_iff.2 fun h1 ↦ h0 (by rw [h1, map_zero])
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
    Polynomial.aeval_eq_sum_range' (hdeg _), coeff_extend, smul_eq_mul]
  exact continuous_finsetSum _ fun n _ ↦ .mul ((continuous_eval_ofConv _).comp
    (continuous_subtypeVal.comp continuous_snd)) (continuous_fst.pow n)

variable {l}

/-- **Conjugation by `λ(t)` contracts `U(λ)(A)` to the identity as `t` tends to `0`**, for any
topological ring `A`. For example `t i` can be the powers of a topologically nilpotent unit. -/
theorem tendsto_pointsHom_mul_mul_inv_nhds_one {ι : Type*} {f : Filter ι} {t : ι → Aˣ}
    (ht : Tendsto (fun i ↦ (t i : A)) f (𝓝 0)) {u : WithConv (H →ₐ[R] A)}
    (hu : u ∈ unipotent A l) :
    Tendsto (fun i ↦ pointsHom A l (t i) * u * (pointsHom A l (t i))⁻¹) f (𝓝 1) := by
  obtain ⟨hp, hlim⟩ := mem_unipotent_iff.1 hu
  have h := ((continuous_aeval_comp_extend l).comp (.prodMk_left (⟨u, hp⟩ : parabolic A l))).tendsto
    (0 : A) |>.comp ht
  have h0 : toConv (((Polynomial.aeval (0 : A)).restrictScalars R).comp
      (extend A l ⟨u, hp⟩).ofConv) = 1 := by
    rw [← hlim, limit_apply, evalZeroPoint_apply]
  simp only [Function.comp_def, h0, toConv_aeval_unit_comp_extend] at h
  exact h

variable (l) in
/-- **Conjugation by `λ(t)` is equicontinuous at the identity of `P(λ)(A)` for `t` in a compact
set.** The compact set `C` may contain `0`, so this applies to all the powers of a topologically
nilpotent unit at once: for every neighbourhood `W` of `1`, the conjugates by `λ(t)` with `t ∈ C` of
each point of `P(λ)(A)` close to `1` lie in `W`. -/
theorem eventually_forall_pointsHom_mul_mul_inv_mem {C : Set A} (hC : IsCompact C)
    {W : Set (WithConv (H →ₐ[R] A))} (hW : W ∈ 𝓝 1) :
    ∀ᶠ g in 𝓝 (1 : WithConv (H →ₐ[R] A)), g ∈ parabolic A l → ∀ t : Aˣ, (t : A) ∈ C →
      pointsHom A l t * g * (pointsHom A l t)⁻¹ ∈ W := by
  have h1 (s : A) : toConv (((Polynomial.aeval s).restrictScalars R).comp
      (extend A l 1).ofConv) = 1 := by
    rw [map_one]
    ext h
    simp
  have h : ∀ᶠ g in 𝓝 (1 : parabolic A l), ∀ s ∈ C,
      toConv (((Polynomial.aeval s).restrictScalars R).comp (extend A l g).ofConv) ∈ W := by
    refine hC.eventually_forall_of_forall_eventually fun s _ ↦ ?_
    have h := (continuous_aeval_comp_extend l).tendsto (s, 1)
    rw [h1] at h
    exact (continuous_swap.tendsto (1, s)).eventually (h.eventually hW)
  rw [nhds_subtype_eq_comap, eventually_comap] at h
  filter_upwards [h] with g hg hgp t ht
  rw [← toConv_aeval_unit_comp_extend ⟨g, hgp⟩]
  exact hg ⟨g, hgp⟩ rfl t ht

end Contraction

/-- **The big cell is a neighbourhood of the identity.** Let `λ` be a cocharacter of a smooth affine
group over a ring `R`, and `E` an `R`-algebra which is a nonarchimedean local field. The products of
a point of `U(λ)(E)` and a point of `P(-λ)(E)` close to `1` form a neighbourhood of `1` in
`G(E)`. -/
theorem unipotent_mul_parabolic_inter_mem_nhds_one {R H E : Type*} [CommRing R] [CommRing H]
    [HopfAlgebra R H] [Algebra.Smooth R H] [Field E] [Algebra R E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] (l : H →ₐc[R] LaurentPolynomial R)
    {W : Set (WithConv (H →ₐ[R] E))} (hW : W ∈ 𝓝 1) :
    (unipotent E l : Set (WithConv (H →ₐ[R] E))) *
      ((parabolic E l.oppositeCocharacter : Set (WithConv (H →ₐ[R] E))) ∩ W) ∈ 𝓝 1 := by
  have hopen : IsOpenMap fun f : _ →ₐ[R] E ↦ f.comp l.bigCellCoordinateMap :=
    l.bigCellCoordinateMap.isOpenMap_comap_of_smooth_of_isNonarchimedeanLocalField
      ((RingHom.etale_iff_formallyUnramified_and_smooth _).1 l.etale_bigCellCoordinateMap).2
  let I := l.unipotentDefiningHopfIdeal.toIdeal
  let J := (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal
  let f₀ : (H ⧸ I) ⊗[R] (H ⧸ J) →ₐ[R] E := (Algebra.ofId R E).comp (Bialgebra.counitAlgHom R _)
  have h₁ : toConv ((f₀.comp Algebra.TensorProduct.includeLeft).comp
      (Ideal.Quotient.mkₐ R I)) = 1 := by
    ext h
    simp [f₀]
  have h₂ : toConv ((f₀.comp Algebra.TensorProduct.includeRight).comp
      (Ideal.Quotient.mkₐ R J)) = 1 := by
    ext h
    simp [f₀]
  have hf₀ : toConv (f₀.comp l.bigCellCoordinateMap) = 1 := by
    rw [toConv_comp_bigCellCoordinateMap, h₁, h₂, one_mul]
  have hcont : Continuous fun f : (H ⧸ I) ⊗[R] (H ⧸ J) →ₐ[R] E ↦
      toConv ((f.comp Algebra.TensorProduct.includeRight).comp (Ideal.Quotient.mkₐ R J)) :=
    continuous_withConv_iff.2 fun h ↦ continuous_eval _
  have hO := hopen.image_mem_nhds (hcont.continuousAt.preimage_mem_nhds (h₂.symm ▸ hW))
  rw [← hf₀]
  refine mem_of_superset (isHomeomorph_ofConv.continuous.continuousAt.preimage_mem_nhds hO) ?_
  rintro g ⟨f, hf, hfg⟩
  obtain rfl : toConv (f.comp l.bigCellCoordinateMap) = g := congrArg toConv hfg
  exact ⟨_, l.toConv_comp_mkₐ_mem_unipotent _, _, ⟨toConv_comp_mkₐ_mem_parabolic _ _, hf⟩,
    (l.toConv_comp_bigCellCoordinateMap f).symm⟩

end BialgHom
