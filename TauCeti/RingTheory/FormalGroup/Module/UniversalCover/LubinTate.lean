/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.LubinTate.FormalModule
public import TauCeti.RingTheory.FormalGroup.Module.UniversalCover.Reduction
public import TauCeti.Topology.Algebra.Perfection

/-!
# The universal cover of a Lubin–Tate formal module and the perfection

Let `T` be a complete Hausdorff linearly topologised ring of characteristic `p`, and let `ρ` be a
formal `A`-module over an `A`-algebra `R` acting on `T`. If the series `[a](X)` becomes
`X ^ (p ^ f)` over `T`, with `f` positive, then multiplication by `a` on the topologically nilpotent
points over `T` is the `f`-th power of Frobenius. So the coordinates of a point of the universal
cover along `a` are a compatible system of `p ^ f`-power roots, and the `T`-points of the universal
cover are the topologically nilpotent elements of the inverse limit perfection of `T`.

This applies to the Lubin–Tate formal module of a series `g` for a uniformizer `π` of a discrete
valuation ring `O` with residue field of cardinality `q = p ^ f`, over every `O`-algebra in which
`π = 0`, since `[π] = g` reduces to `X ^ q`. Since the universal cover is insensitive to reduction
(`TauCeti.FormalModule.universalCoverReductionEquiv`), its points over a complete `O`-algebra `S`
are the topologically nilpotent elements of the perfection of a quotient `T` of `S` in which
`π = 0`. For a `π`-adically complete `S` and `T = S/π` these are the topologically nilpotent
elements of the tilt of `S`. The identification is one of topological spaces, under which `π` acts
as the `f`-th power of Frobenius; the addition of the universal cover is not compared with that of
the perfection.

## Main definitions

* `TauCeti.FormalModule.universalCoverHomeomorphTopNilpotentPerfection`: the `T`-points of the
  universal cover as topologically nilpotent elements of the perfection, when `[a](X)` is
  `X ^ (p ^ f)` over `T` with `f` positive.
* `TauCeti.IsLubinTateSeries.universalCoverHomeomorphTopNilpotentPerfection`: the `S`-points of the
  universal cover of a Lubin–Tate formal module, as topologically nilpotent elements of the
  perfection of a quotient of `S` killed by the uniformizer.

## Main results

* `TauCeti.IsLubinTateSeries.coeff_universalCoverHomeomorphTopNilpotentPerfection`: the coordinate
  of index `n * f` in the perfection is the reduction of the `n`-th coordinate in the universal
  cover.
* `TauCeti.IsLubinTateSeries.coe_universalCoverHomeomorphTopNilpotentPerfection_smul`: the
  uniformizer acts as the `f`-th power of Frobenius on the perfection.

## References

* P. Scholze and J. Weinstein, *Moduli of p-divisible groups*, Camb. J. Math. 1 (2013),
  Proposition 3.1.3.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition II.2.2.
-/

public section

noncomputable section

open FormalGroup IsLocalRing Perfection Topology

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

@[simp]
theorem coeff_universalCoverHomeomorphTopNilpotentPerfection (hf : f ≠ 0)
    (x : ρ.universalCover a T) (n : ℕ) :
    coeff T p (n * f) (ρ.universalCoverHomeomorphTopNilpotentPerfection h hf x) =
      ((x : ℕ → F.TopNilpotentPoint T) n).val :=
  -- The homeomorphism is by definition `toPerfectionPow` followed by the inverse resampling map.
  (coeffMonoidHom_mul_powIndexEquiv_symm hf _ n).trans (ρ.coeffMonoidHom_toPerfectionPow h x n)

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
  ext_coeffMonoidHom_mul hf fun n ↦ by simp [coeffMonoidHom_eq_coeff]

end FormalModule

namespace IsLubinTateSeries

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {π : O}
  {g : PowerSeries O}
  (hg : IsLubinTateSeries π (Nat.card (ResidueField O)) g) (hπ : Irreducible π)
variable {S T : Type*} [CommRing S] [Algebra O S] [UniformSpace S] [IsUniformAddGroup S]
  [CompleteSpace S] [T2Space S] [IsTopologicalRing S] [IsLinearTopology S S]
  [CommRing T] [Algebra O T] [UniformSpace T] [IsUniformAddGroup T]
  [CompleteSpace T] [T2Space T] [IsTopologicalRing T] [IsLinearTopology T T]
variable {p f : ℕ} [Fact p.Prime] [CharP T p] (hq : Nat.card (ResidueField O) = p ^ f)
  (φ : S →A[O] T) (hT : algebraMap O T π = 0)
  (hker : ∀ U ∈ 𝓝 (0 : S), ∃ n : ℕ, ((RingHom.ker (φ : S →+* T) ^ n : Ideal S) : Set S) ⊆ U)
  (hφ : IsOpenMap φ) (hφs : Function.Surjective φ)

omit [UniformSpace T] [IsUniformAddGroup T] [CompleteSpace T] [T2Space T] [IsTopologicalRing T]
  [IsLinearTopology T T] [Fact p.Prime] [CharP T p] in
include hq hT in
private theorem map_act_uniformizer_eq_X_pow :
    ((hg.formalModule hπ).act π).toPowerSeries.map (algebraMap O T) =
      PowerSeries.X ^ (p ^ f) := by
  rw [formalModule_act_uniformizer, hg.map_eq_X_pow, hq]
  rwa [hπ.maximalIdeal_eq, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]

omit [Fact p.Prime] in
include hq in
private theorem residueDegree_ne_zero : f ≠ 0 := by
  rintro rfl
  have := (Nat.card_eq_one_iff_unique.1 (hq.trans (pow_zero p))).1
  exact not_subsingleton (ResidueField O) this

/-- Let `π` be a uniformizer of a discrete valuation ring `O` with residue field of cardinality
`p ^ f`, and let `φ : S → T` be an open surjective map of complete `O`-algebras such that `π = 0`
in `T` and every neighbourhood of zero in `S` contains a power of the kernel of `φ`. Then the
`S`-points of the universal cover along `π` of a Lubin–Tate formal module for `π` are the
topologically nilpotent elements of the perfection of `T`. -/
def universalCoverHomeomorphTopNilpotentPerfection :
    (hg.formalModule hπ).universalCover π S ≃ₜ
      {x : Perfection T p // IsTopologicallyNilpotent x} :=
  letI := (hg.formalModule hπ).isComm
  letI := (hg.formalModule hπ).topNilpotentPointModule S
  letI := (hg.formalModule hπ).topNilpotentPointModule T
  ((hg.formalModule hπ).universalCoverReductionEquiv φ
      (by rw [Algebra.algebraMap_self_apply]; exact (φ.commutes π).trans hT)
      hker hφ hφs).toHomeomorph.trans <|
    (hg.formalModule hπ).universalCoverHomeomorphTopNilpotentPerfection
      (hg.map_act_uniformizer_eq_X_pow hπ hq hT) (residueDegree_ne_zero hq)

/-- The homeomorphism is reduction along `φ` followed by the identification over `T`. -/
private theorem universalCoverHomeomorphTopNilpotentPerfection_apply
    (x : (hg.formalModule hπ).universalCover π S) :
    hg.universalCoverHomeomorphTopNilpotentPerfection hπ hq φ hT hker hφ hφs x =
      (hg.formalModule hπ).universalCoverHomeomorphTopNilpotentPerfection
        (hg.map_act_uniformizer_eq_X_pow hπ hq hT) (residueDegree_ne_zero hq)
        ((hg.formalModule hπ).mapUniversalCover π φ x) := by
  simp only [universalCoverHomeomorphTopNilpotentPerfection, Homeomorph.trans_apply,
    ContinuousLinearEquiv.coe_toHomeomorph, FormalModule.universalCoverReductionEquiv_apply]

/-- The coordinate of index `n * f` in the perfection is the reduction of the `n`-th coordinate of
the point of the universal cover. -/
@[simp]
theorem coeff_universalCoverHomeomorphTopNilpotentPerfection
    (x : (hg.formalModule hπ).universalCover π S) (n : ℕ) :
    coeff T p (n * f)
        (hg.universalCoverHomeomorphTopNilpotentPerfection hπ hq φ hT hker hφ hφs x) =
      φ ((x : ℕ → (hg.formalGroup hπ).TopNilpotentPoint S) n).val := by
  simp [universalCoverHomeomorphTopNilpotentPerfection_apply]

/-- The reduction of the `n`-th coordinate of the point of the universal cover attached to an
element of the perfection is the coordinate of index `n * f` of that element. -/
@[simp]
theorem map_val_universalCoverHomeomorphTopNilpotentPerfection_symm
    (y : {x : Perfection T p // IsTopologicallyNilpotent x}) (n : ℕ) :
    φ (((hg.universalCoverHomeomorphTopNilpotentPerfection hπ hq φ hT hker hφ hφs).symm y :
      ℕ → (hg.formalGroup hπ).TopNilpotentPoint S) n).val = coeff T p (n * f) y := by
  rw [← hg.coeff_universalCoverHomeomorphTopNilpotentPerfection hπ hq φ hT hker hφ hφs,
    Homeomorph.apply_symm_apply]

/-- Under the identification with topologically nilpotent elements of the perfection, the
uniformizer acts as the `f`-th power of Frobenius, where the residue field has cardinality
`p ^ f`. -/
theorem coe_universalCoverHomeomorphTopNilpotentPerfection_smul
    (x : (hg.formalModule hπ).universalCover π S) :
    letI := (hg.formalModule hπ).isComm
    letI := (hg.formalModule hπ).topNilpotentPointModule S
    (hg.universalCoverHomeomorphTopNilpotentPerfection hπ hq φ hT hker hφ hφs (π • x) :
      Perfection T p) =
      (hg.universalCoverHomeomorphTopNilpotentPerfection hπ hq φ hT hker hφ hφs x :
        Perfection T p) ^ p ^ f := by
  let _ := (hg.formalModule hπ).isComm
  let _ := (hg.formalModule hπ).topNilpotentPointModule S
  let _ := (hg.formalModule hπ).topNilpotentPointModule T
  simp only [universalCoverHomeomorphTopNilpotentPerfection_apply, map_smul,
    FormalModule.coe_universalCoverHomeomorphTopNilpotentPerfection_smul]

end IsLubinTateSeries

end TauCeti
