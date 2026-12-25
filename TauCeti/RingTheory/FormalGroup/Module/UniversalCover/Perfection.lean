/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.Module.UniversalCover.Basic
public import TauCeti.Topology.Algebra.Perfection

/-!
# The universal cover of a formal module and the perfection

Let `T` be a complete Hausdorff linearly topologised ring of characteristic `p`, and let `ρ` be a
formal `A`-module over an `A`-algebra `R` acting on `T`. If the series `[a](X)` becomes
`X ^ (p ^ f)` over `T`, with `f` positive, then multiplication by `a` on the topologically nilpotent
points over `T` is the `f`-th power of Frobenius. So the coordinates of a point of the universal
cover along `a` are a compatible system of `p ^ f`-power roots, and the `T`-points of the universal
cover are the topologically nilpotent elements of the inverse limit perfection of `T`. The
identification is one of topological spaces, under which `a` acts as the `f`-th power of Frobenius;
the addition of the universal cover is not compared with that of the perfection.

## Main definitions

* `TauCeti.FormalModule.universalCoverHomeomorphTopNilpotentPerfection`: the `T`-points of the
  universal cover as topologically nilpotent elements of the perfection, when `[a](X)` is
  `X ^ (p ^ f)` over `T` with `f` positive.

## Main results

* `TauCeti.FormalModule.coeff_universalCoverHomeomorphTopNilpotentPerfection`: the `n`-th coordinate
  in the universal cover is the coordinate of index `n * f` in the perfection.
* `TauCeti.FormalModule.coe_universalCoverHomeomorphTopNilpotentPerfection_smul`: the scalar `a`
  acts as the `f`-th power of Frobenius on the perfection.
* `TauCeti.FormalModule.coe_universalCoverHomeomorphTopNilpotentPerfection_mapUniversalCover`: the
  identification is natural in `T`.

## References

* P. Scholze and J. Weinstein, *Moduli of p-divisible groups*, Camb. J. Math. 1 (2013),
  Proposition 3.1.3.
-/

public section

noncomputable section

open FormalGroup Perfection

namespace TauCeti

namespace FormalModule

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] {F : FormalGroup R}
variable (ρ : FormalModule A F) {a : A}
variable {T : Type*} [CommRing T] [Algebra R T] [UniformSpace T] [IsUniformAddGroup T]
  [CompleteSpace T] [T2Space T] [IsTopologicalRing T] [IsLinearTopology T T]
variable {p f : ℕ} [Fact p.Prime] [CharP T p]
  (h : (ρ.act a).toPowerSeries.map (algebraMap R T) = PowerSeries.X ^ (p ^ f))

/-- The coordinates of a point of the universal cover, as a compatible system of `p ^ f`-power
roots. -/
private def toPerfectionPow (x : ρ.universalCover a T) : Perfection T (p ^ f) :=
  ⟨fun n ↦ ((x : ℕ → F.TopNilpotentPoint T) n).val, fun n ↦ by
    rw [← ρ.val_smul_of_map_act_eq_X_pow h, smul_universalCover_coe_succ]⟩

omit [Fact p.Prime] [CharP T p] in
private theorem coeffMonoidHom_toPerfectionPow (x : ρ.universalCover a T) (n : ℕ) :
    coeffMonoidHom T (p ^ f) n (ρ.toPerfectionPow h x) =
      ((x : ℕ → F.TopNilpotentPoint T) n).val :=
  coeffMonoidHom_mk _ _ n

/-- If the series of the scalar `a` becomes `X ^ (p ^ f)` over a ring `T` of characteristic `p`,
with `f` positive, then the `T`-points of the universal cover along `a` are the topologically
nilpotent elements of the perfection of `T`. The `n`-th coordinate of a point of the universal
cover is the coordinate of index `n * f` in the perfection. -/
def universalCoverHomeomorphTopNilpotentPerfection (hf : f ≠ 0) :
    ρ.universalCover a T ≃ₜ {x : Perfection T p // IsTopologicallyNilpotent x} where
  toFun x := ⟨(powIndexEquiv hf).symm (ρ.toPerfectionPow h x), by
    rw [isTopologicallyNilpotent_iff_coeff_zero, ← zero_mul f, ← coeffMonoidHom_eq_coeff,
      coeffMonoidHom_mul_powIndexEquiv_symm, coeffMonoidHom_toPerfectionPow]
    exact ((x : ℕ → F.TopNilpotentPoint T) 0).hasEval⟩
  invFun y := ⟨fun n ↦ ⟨coeff T p (n * f) y, y.property.map (continuous_coeff _)⟩,
    ρ.mem_universalCover.2 fun n ↦ TopNilpotentPoint.ext <| by
      rw [ρ.val_smul_of_map_act_eq_X_pow h]
      simpa only [Nat.succ_mul, coeffMonoidHom_eq_coeff] using
        coeffMonoidHom_pow_p_pow' (y : Perfection T p) (n * f) f⟩
  left_inv x := universalCover_ext 0 fun n _ ↦
    (coeffMonoidHom_mul_powIndexEquiv_symm hf _ n).trans (ρ.coeffMonoidHom_toPerfectionPow h x n)
  right_inv y := Subtype.ext <| (powIndexEquiv hf).symm_apply_eq.2 <| extMonoid fun n ↦
    (ρ.coeffMonoidHom_toPerfectionPow h _ n).trans
      (coeffMonoidHom_powIndexEquiv hf (y : Perfection T p) n).symm
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    simp only [← powIndexHomeomorph_symm_apply]
    refine (powIndexHomeomorph hf).symm.continuous.comp <| continuous_iff.2 fun n ↦ ?_
    simpa only [coeffMonoidHom_toPerfectionPow, id_eq] using
      continuous_universalCover_iff.1 continuous_id n
  continuous_invFun := continuous_universalCover_iff.2 fun n ↦
    (continuous_coeff (n * f)).comp continuous_subtypeVal

/-- The coordinate of index `n * f` in the perfection is the `n`-th coordinate of the point of the
universal cover. -/
@[simp]
theorem coeff_universalCoverHomeomorphTopNilpotentPerfection (hf : f ≠ 0)
    (x : ρ.universalCover a T) (n : ℕ) :
    coeff T p (n * f) (ρ.universalCoverHomeomorphTopNilpotentPerfection h hf x) =
      ((x : ℕ → F.TopNilpotentPoint T) n).val :=
  -- The homeomorphism is by definition `toPerfectionPow` followed by the inverse resampling map.
  (coeffMonoidHom_mul_powIndexEquiv_symm hf _ n).trans (ρ.coeffMonoidHom_toPerfectionPow h x n)

/-- The `n`-th coordinate of the point of the universal cover attached to an element of the
perfection is the coordinate of index `n * f` of that element. -/
@[simp]
theorem val_universalCoverHomeomorphTopNilpotentPerfection_symm (hf : f ≠ 0)
    (y : {x : Perfection T p // IsTopologicallyNilpotent x}) (n : ℕ) :
    (((ρ.universalCoverHomeomorphTopNilpotentPerfection h hf).symm y :
      ℕ → F.TopNilpotentPoint T) n).val =
      coeff T p (n * f) y :=
  (rfl)

/-- Under the identification with topologically nilpotent elements of the perfection, the scalar `a`
acts as the `f`-th power of Frobenius. -/
theorem coe_universalCoverHomeomorphTopNilpotentPerfection_smul (hf : f ≠ 0)
    (x : ρ.universalCover a T) :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule T
    (ρ.universalCoverHomeomorphTopNilpotentPerfection h hf (a • x) : Perfection T p) =
      (ρ.universalCoverHomeomorphTopNilpotentPerfection h hf x : Perfection T p) ^ p ^ f := by
  let _ := ρ.isComm
  let _ := ρ.topNilpotentPointModule T
  refine ext_coeffMonoidHom_mul hf fun n ↦ ?_
  simp only [coeffMonoidHom_eq_coeff, map_pow, coeff_universalCoverHomeomorphTopNilpotentPerfection,
    Submodule.coe_smul, Pi.smul_apply, ρ.val_smul_of_map_act_eq_X_pow h]

/-- The identification with topologically nilpotent elements of the perfection is natural in `T`. -/
theorem coe_universalCoverHomeomorphTopNilpotentPerfection_mapUniversalCover (hf : f ≠ 0)
    {T' : Type*} [CommRing T'] [Algebra R T'] [UniformSpace T'] [IsUniformAddGroup T']
    [CompleteSpace T'] [T2Space T'] [IsTopologicalRing T'] [IsLinearTopology T' T'] [CharP T' p]
    (h' : (ρ.act a).toPowerSeries.map (algebraMap R T') = PowerSeries.X ^ (p ^ f))
    (ψ : T →A[R] T') (x : ρ.universalCover a T) :
    (ρ.universalCoverHomeomorphTopNilpotentPerfection h' hf (ρ.mapUniversalCover a ψ x) :
      Perfection T' p) =
      Perfection.map p (ψ : T →+* T') (ρ.universalCoverHomeomorphTopNilpotentPerfection h hf x) :=
  ext_coeffMonoidHom_mul hf fun n ↦ by
    simp only [coeffMonoidHom_eq_coeff, coeff_map, RingHom.coe_coe, coe_mapUniversalCover,
      coeff_universalCoverHomeomorphTopNilpotentPerfection, TopNilpotentPoint.val_map]

end FormalModule

end TauCeti
