/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Deformation.RimSchlessinger
public import TauCeti.RingTheory.Deformation.TangentMap
public import TauCeti.Topology.Algebra.Group.Profinite.MazurFiniteness
import TauCeti.RepresentationTheory.Homological.ContCohomology.UniformVanishing
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Finite tangent spaces of the lifting and deformation functors under `Φ_p`

Let `ρbar : G →* GL n k` be a residual representation, continuous for the discrete topology on
`k`. A lift `ρ` of `ρbar` to the dual numbers `k[ε]` is `ρ(g) = ρbar(g) + ε Y(g)` for a unique
matrix-valued function `Y`, its *`ε`-coefficient* `TauCeti.Deformation.Lift.epsCoeffMatrix`, and
multiplicativity of `ρ` reads `Y(gh) = ρbar(g) Y(h) + Y(g) ρbar(h)`. The vector space structure
on the tangent space `Lift_ρbar(k[ε])` of the framed lifting functor is the pointwise one on
these coefficients, so taking `ε`-coefficients is an injective `k`-linear map
`TauCeti.Deformation.liftTangentEpsCoeff` from the tangent space to the functions `G → Mₙ(k)`.

Suppose now that `G` is a compact topological group, `k` has characteristic `p`, and `G`
satisfies Mazur's finiteness condition `Φ_p` (`TauCeti.MazurFiniteness`). On the open kernel
`U` of `ρbar`, the coefficient `Y` of every lift is a continuous homomorphism to `Mₙ(k)`, a
discrete group killed by `p`. By the uniform vanishing of such homomorphisms
(`TauCeti.exists_openNormalSubgroup_forall_apply_eq_zero`), there is one open normal subgroup
`N ≤ U` on which the coefficients of *all* lifts vanish, so every coefficient factors through
the finite quotient `G ⧸ N`. In characteristic zero no finiteness condition is needed: `U` is
compact, so `Y(U)` is a finite subgroup of the torsion-free group `Mₙ(k)`, and `N = U` works.

Hence the tangent spaces of `Lift_ρbar` and of the deformation functor `Def_ρbar` are
finite-dimensional. This is Schlessinger's condition (H3) for these functors, the finiteness
input that, together with the gluing conditions of
`TauCeti.Deformation.isDeformationFunctor_liftPredeformationFunctor` and
`TauCeti.Deformation.satisfiesH2_strictClassPredeformationFunctor`, Schlessinger's theorem turns
into a hull of `Def_ρbar` and the prorepresentability of `Lift_ρbar` when `Λ → k` is surjective
(Mazur, §1.2, Proposition 1); that theorem is not proved here.
The condition must be imposed on every open subgroup, not just on `G`: the open kernel `U` is
where the coefficients are homomorphisms.

## Main definitions

* `TauCeti.Deformation.Lift.epsCoeffMatrix`: the `ε`-coefficient `Y` of a lift
  `ρ = ρbar + εY` to the dual numbers.
* `TauCeti.Deformation.liftTangentEpsCoeff`: the `ε`-coefficient, as an injective `k`-linear map
  from the tangent space of `Lift_ρbar` to the functions `G → Mₙ(k)`.

## Main results

* `TauCeti.Deformation.Lift.epsCoeffMatrix_mul`: the coefficient of a lift satisfies
  `Y(gh) = ρbar(g) Y(h) + Y(g) ρbar(h)`.
* `TauCeti.Deformation.Lift.epsCoeffMatrix_injective`: a lift to `k[ε]` is determined by its
  coefficient.
* `TauCeti.Deformation.Lift.exists_openNormalSubgroup_epsCoeffMatrix_eq_zero`: under `Φ_p`, the
  coefficients of all lifts vanish on one open normal subgroup contained in the kernel of
  `ρbar`.
* `TauCeti.Deformation.finiteDimensional_tangentSpace_liftPredeformationFunctor`: under `Φ_p`,
  the tangent space of the framed lifting functor is finite-dimensional.
* `TauCeti.Deformation.finiteDimensional_tangentSpace_strictClassPredeformationFunctor`: under
  `Φ_p`, the tangent space of the deformation functor is finite-dimensional.

## References

* B. Mazur, *Deforming Galois representations*, in *Galois groups over `ℚ`*, MSRI Publ. 16
  (1989), 385–437, §1.1 and §1.2, Proposition 1 and its proof.
* T. Gee, *Modularity lifting theorems*, Essent. Number Theory 1 (2022), §3.1.
* M. Kisin, *Lectures on deformations of Galois representations*, Lecture 1, (1.2).
* M. Schlessinger, *Functors of Artin rings*, Trans. Amer. Math. Soc. 130 (1968), 208–222.
-/

public section

open CategoryTheory Matrix

universe u v w x

namespace TauCeti.Deformation

open ArtinLocalAlg PredeformationFunctor

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
  {n : Type x} [Fintype n] [DecidableEq n]

namespace Lift

section Monoid

variable {G : Type w} [Monoid G] [TopologicalSpace G] {ρbar : G →* GL n k}

/-- The *`ε`-coefficient* `Y(g)` of a lift `ρ` of `ρbar` to the dual numbers `k[ε]`: the matrix
with `ρ(g) = ρbar(g) + ε Y(g)`. -/
def epsCoeffMatrix (ρ : Lift ρbar (dualNumbers Λ k)) (g : G) : Matrix n n k :=
  Matrix.of fun i j ↦ epsCoeff (ρ g i j)

/-- The entries of the `ε`-coefficient of a lift are the `ε`-coefficients of its entries. -/
@[simp]
theorem epsCoeffMatrix_apply (ρ : Lift ρbar (dualNumbers Λ k)) (g : G) (i j : n) :
    ρ.epsCoeffMatrix g i j = epsCoeff (ρ g i j) :=
  (rfl)

/-- A lift to the dual numbers is determined by its `ε`-coefficient: its constant term is
`ρbar`. -/
theorem epsCoeffMatrix_injective :
    Function.Injective (epsCoeffMatrix : Lift ρbar (dualNumbers Λ k) → G → Matrix n n k) := by
  intro ρ ρ' h
  refine Lift.ext fun g ↦ Units.ext <| Matrix.ext fun i j ↦ dualNumbers_ext ?_ (congrFun₃ h g i j)
  rw [augmentation_apply_apply, augmentation_apply_apply]

/-- **The coefficient of a lift is a twisted derivation.** If `ρ = ρbar + εY` is
multiplicative, then `Y(gh) = ρbar(g) Y(h) + Y(g) ρbar(h)`. -/
theorem epsCoeffMatrix_mul (ρ : Lift ρbar (dualNumbers Λ k)) (g h : G) :
    ρ.epsCoeffMatrix (g * h) =
      (ρbar g : Matrix n n k) * ρ.epsCoeffMatrix h + ρ.epsCoeffMatrix g * ρbar h := by
  ext i j
  simp only [epsCoeffMatrix_apply, map_mul, Units.val_mul, Matrix.mul_apply, Matrix.add_apply,
    ← Finset.sum_add_distrib, epsCoeff_sum, epsCoeff_mul, augmentation_apply_apply]

/-- On the kernel of `ρbar`, the coefficient of a lift is additive. -/
theorem epsCoeffMatrix_mul_of_eq_one (ρ : Lift ρbar (dualNumbers Λ k)) {g h : G}
    (hg : ρbar g = 1) (hh : ρbar h = 1) :
    ρ.epsCoeffMatrix (g * h) = ρ.epsCoeffMatrix g + ρ.epsCoeffMatrix h := by
  rw [epsCoeffMatrix_mul, hg, hh, Units.val_one, one_mul, mul_one, add_comm]

/-- The `ε`-coefficient of a lift is continuous for the discrete topology on `Mₙ(k)`. -/
theorem isLocallyConstant_epsCoeffMatrix (ρ : Lift ρbar (dualNumbers Λ k)) :
    IsLocallyConstant ρ.epsCoeffMatrix :=
  ρ.isLocallyConstant.comp fun a ↦ Matrix.of fun i j ↦ epsCoeff (a i j)

/-- Pushing a lift forward along the scaling `ε ↦ cε` scales its coefficient by `c`. -/
@[simp]
theorem epsCoeffMatrix_map_dualNumbersSMul (c : k) (ρ : Lift ρbar (dualNumbers Λ k)) :
    (ρ.map (dualNumbersSMul Λ k c)).epsCoeffMatrix = c • ρ.epsCoeffMatrix := by
  ext g i j
  simp

/-- Pushing a lift to `k[ε] ×_k k[ε]` forward along the addition map adds the coefficients of
its two projections. -/
@[simp]
theorem epsCoeffMatrix_map_dualNumbersAdd (ρ : Lift ρbar (dualNumbersPullback Λ k)) :
    (ρ.map (dualNumbersAdd Λ k)).epsCoeffMatrix =
      (ρ.map (pullbackFst _ _ _)).epsCoeffMatrix + (ρ.map (pullbackSnd _ _ _)).epsCoeffMatrix := by
  ext g i j
  simp

end Monoid

end Lift

section Tangent

variable {G : Type w} [Monoid G] [TopologicalSpace G] {ρbar : G →* GL n k}

variable (Λ) in
/-- The `ε`-coefficient on the tangent space `Lift_ρbar(k[ε])` of the framed lifting functor, as a
`k`-linear map to the functions `G → Mₙ(k)`: the vector space structure on the tangent space is
the pointwise one on the coefficients. -/
def liftTangentEpsCoeff (hρ : IsLocallyConstant ρbar) :
    (liftPredeformationFunctor Λ ρbar hρ).TangentSpace →ₗ[k] G → Matrix n n k where
  toFun := Lift.epsCoeffMatrix
  map_add' v w := by
    obtain ⟨hv, hw⟩ := Prod.ext_iff.mp
      (((liftPredeformationFunctor Λ ρbar hρ).prodEquiv _).apply_symm_apply (v, w))
    rw [PredeformationFunctor.prodEquiv_apply] at hv hw
    -- The values and maps of `liftPredeformationFunctor` are lifts and their pushforwards.
    exact (Lift.epsCoeffMatrix_map_dualNumbersAdd
      (((liftPredeformationFunctor Λ ρbar hρ).prodEquiv _).symm (v, w))).trans
        (congrArg₂ (· + ·) (congrArg Lift.epsCoeffMatrix hv) (congrArg Lift.epsCoeffMatrix hw))
  map_smul' c v := by
    rw [smul_def]
    exact Lift.epsCoeffMatrix_map_dualNumbersSMul c v

variable (Λ) in
/-- The `ε`-coefficient map on the tangent space of the framed lifting functor takes a lift to
its coefficient. -/
@[simp]
theorem liftTangentEpsCoeff_apply (hρ : IsLocallyConstant ρbar)
    (v : (liftPredeformationFunctor Λ ρbar hρ).TangentSpace) :
    liftTangentEpsCoeff Λ hρ v = Lift.epsCoeffMatrix (ρbar := ρbar) v :=
  (rfl)

variable (Λ) in
/-- A tangent vector of the framed lifting functor is determined by its `ε`-coefficient. -/
theorem liftTangentEpsCoeff_injective (hρ : IsLocallyConstant ρbar) :
    Function.Injective (liftTangentEpsCoeff Λ hρ) :=
  Lift.epsCoeffMatrix_injective

end Tangent

namespace Lift

section Group

variable {G : Type w} [Group G] [TopologicalSpace G] {ρbar : G →* GL n k}

/-- In characteristic zero, on a compact group, the coefficients of all lifts vanish on the
kernel of `ρbar`: they are additive there, with finitely many values in a torsion-free group. -/
private theorem epsCoeffMatrix_eq_zero_of_eq_one [CompactSpace G] [CharZero k]
    (ρ : Lift ρbar (dualNumbers Λ k)) {g : G} (hg : ρbar g = 1) : ρ.epsCoeffMatrix g = 0 := by
  have hpow : ∀ m : ℕ, ρ.epsCoeffMatrix (g ^ m) = m • ρ.epsCoeffMatrix g := by
    intro m
    induction m with
    | zero =>
      have h := ρ.epsCoeffMatrix_mul_of_eq_one (map_one ρbar) (map_one ρbar)
      rw [mul_one, left_eq_add] at h
      rw [pow_zero, h, zero_smul]
    | succ m ih =>
      rw [pow_succ, ρ.epsCoeffMatrix_mul_of_eq_one (by rw [map_pow, hg, one_pow]) hg, ih,
        succ_nsmul]
  -- Two powers of `g` have the same coefficient, since the coefficient takes finitely many values.
  obtain ⟨a, -, b, -, hab, he⟩ := Set.Infinite.exists_ne_map_eq_of_mapsTo Set.infinite_univ
    (fun m _ ↦ Set.mem_range_self (g ^ m)) ρ.isLocallyConstant_epsCoeffMatrix.range_finite
  rw [hpow, hpow, ← Nat.cast_smul_eq_nsmul k, ← Nat.cast_smul_eq_nsmul k, ← sub_eq_zero,
    ← sub_smul, smul_eq_zero, sub_eq_zero, Nat.cast_inj] at he
  exact he.resolve_left hab

/-- **Uniform vanishing of the coefficients of lifts under `Φ_p`.** Let `G` be a compact group
satisfying Mazur's condition `Φ_p`, where `p` is the characteristic of `k`, and `ρbar` continuous
for the discrete topology on `k`. There is one open normal subgroup `N` contained in the kernel of
`ρbar` on which the coefficients of all lifts of `ρbar` to `k[ε]` vanish. In characteristic zero
the kernel of `ρbar` itself works, and `Φ_p` is not used. -/
theorem exists_openNormalSubgroup_epsCoeffMatrix_eq_zero [IsTopologicalGroup G] [CompactSpace G]
    {p : ℕ} [CharP k p] (hG : MazurFiniteness p G) (hρ : IsLocallyConstant ρbar) :
    ∃ N : OpenNormalSubgroup G, N.toSubgroup ≤ ρbar.ker ∧
      ∀ ρ : Lift ρbar (dualNumbers Λ k), ∀ g ∈ N, ρ.epsCoeffMatrix g = 0 := by
  -- The kernel of `ρbar` is the fibre of `ρbar` over `1`, open since `ρbar` is locally constant.
  let U : OpenSubgroup G := ⟨ρbar.ker, hρ.isOpen_fiber 1⟩
  rcases CharP.char_is_prime_or_zero k p with hp | rfl
  · -- The coefficients are continuous homomorphisms on `U` into a discrete group killed by `p`.
    have : NeZero p := ⟨hp.ne_zero⟩
    have : Finite (continuousZModDual p U.toSubgroup) := mazurFiniteness_iff_forall_finite.1 hG U
    have : U.toSubgroup.FiniteIndex := OpenSubgroup.finiteIndex_toSubgroup U
    obtain ⟨N, hNU, hN⟩ :=
      exists_openNormalSubgroup_forall_apply_eq_zero.{w, max v x} (U := U.toSubgroup) U.isOpen p
    refine ⟨N, hNU, fun ρ g hg ↦ ?_⟩
    let : TopologicalSpace (Matrix n n k) := ⊥
    have : DiscreteTopology (Matrix n n k) := ⟨rfl⟩
    refine hN (Matrix n n k) (fun M ↦ ?_) ρ.epsCoeffMatrix
      ρ.isLocallyConstant_epsCoeffMatrix.continuous
      (fun _ hg _ hh ↦ ρ.epsCoeffMatrix_mul_of_eq_one hg hh) g hg
    rw [← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero, zero_smul]
  · have := CharP.charP_to_charZero k
    exact ⟨⟨U, ρbar.normal_ker⟩, le_rfl, fun ρ g hg ↦ ρ.epsCoeffMatrix_eq_zero_of_eq_one hg⟩

end Group

end Lift

section Finite

variable {G : Type w} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {ρbar : G →* GL n k} {p : ℕ} [CharP k p]

variable (Λ) in
/-- **Schlessinger's condition (H3) for the framed lifting functor.** If the compact group `G`
satisfies Mazur's condition `Φ_p`, where `p` is the characteristic of `k`, then the tangent space
`Lift_ρbar(k[ε])` of the framed lifting functor is finite-dimensional. The coefficients of all
lifts factor through one finite quotient `G ⧸ N`. -/
theorem finiteDimensional_tangentSpace_liftPredeformationFunctor (hG : MazurFiniteness p G)
    (hρ : IsLocallyConstant ρbar) :
    FiniteDimensional k (liftPredeformationFunctor Λ ρbar hρ).TangentSpace := by
  obtain ⟨N, hNk, hN⟩ := Lift.exists_openNormalSubgroup_epsCoeffMatrix_eq_zero (Λ := Λ) hG hρ
  have hcoset (ρ : Lift ρbar (dualNumbers Λ k)) (g : G) {m : G} (hm : m ∈ N) :
      ρ.epsCoeffMatrix (g * m) = ρ.epsCoeffMatrix g := by
    rw [Lift.epsCoeffMatrix_mul, hN ρ m hm, MonoidHom.mem_ker.mp (hNk hm), Units.val_one,
      mul_zero, zero_add, mul_one]
  -- A coefficient is determined by its values at representatives of the finite quotient `G ⧸ N`.
  let L := LinearMap.funLeft k (Matrix n n k) (Quotient.out : G ⧸ N.toSubgroup → G) ∘ₗ
    liftTangentEpsCoeff Λ hρ
  have : Finite (G ⧸ N.toSubgroup) :=
    have := OpenSubgroup.finiteIndex_toSubgroup N.toOpenSubgroup
    Subgroup.finite_quotient_of_finiteIndex
  refine FiniteDimensional.of_injective L fun v w hvw ↦
    liftTangentEpsCoeff_injective Λ hρ (funext fun g ↦ ?_)
  obtain ⟨m, hm⟩ := QuotientGroup.mk_out_eq_mul N.toSubgroup g
  have h := congrFun hvw (g : G ⧸ N.toSubgroup)
  simp only [L, LinearMap.comp_apply, LinearMap.funLeft_apply, hm] at h
  exact (hcoset v g m.property).symm.trans (h.trans (hcoset w g m.property))

variable (Λ) in
/-- **Schlessinger's condition (H3) for the deformation functor.** If the compact group `G`
satisfies Mazur's condition `Φ_p`, where `p` is the characteristic of `k`, then the tangent space
`Def_ρbar(k[ε])` of the deformation functor of strict classes is finite-dimensional: it is a
quotient of the tangent space of the framed lifting functor. No Schur hypothesis is needed. -/
theorem finiteDimensional_tangentSpace_strictClassPredeformationFunctor
    (hG : MazurFiniteness p G) (hρ : IsLocallyConstant ρbar) :
    FiniteDimensional k (strictClassPredeformationFunctor Λ ρbar hρ).TangentSpace := by
  have := finiteDimensional_tangentSpace_liftPredeformationFunctor Λ hG hρ
  -- The differential of the quotient map from lifts to their strict classes.
  let f := tangentMap (ObjectProperty.homMk (toStrictClass Λ ρbar) :
    liftPredeformationFunctor Λ ρbar hρ ⟶ strictClassPredeformationFunctor Λ ρbar hρ)
  have hf : ⇑f = StrictClass.mk := by
    simp only [f, coe_tangentMap]
    funext ρ
    exact toStrictClass_app_apply Λ ρbar _ ρ
  exact Module.Finite.of_surjective f (hf ▸ StrictClass.mk_surjective)

end Finite

end TauCeti.Deformation
