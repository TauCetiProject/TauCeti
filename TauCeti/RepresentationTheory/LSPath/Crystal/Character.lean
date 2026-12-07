/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Crystal.WeylDenominator
public import TauCeti.RepresentationTheory.LSPath.Crystal.Normal
public import TauCeti.RepresentationTheory.LSPath.WallHit
import TauCeti.LinearAlgebra.Dual.BaseChange
import TauCeti.RepresentationTheory.LSPath.SimpleRootString

/-!
# Littelmann's character formula for path crystals

Let `B` be a finite normal crystal over a finite reduced root datum, realized by piecewise-linear
paths: a map `ψ` from `B` to paths in a compatible realization `(f, F)` that carries the crystal
raising and lowering operators to Littelmann's root operators. Then
(`TauCeti.NormalCrystal.weylDenominator_mul_formalCharacter_of_raise_of_lower`)

`Δ · char B = ∑_{x highest} J(e^{wt x})`,

where `Δ = ∏_{α > 0} (1 - e^{-α})` is the Weyl denominator and `J` the dot alternatization,
`J(e^μ) = ∑_{w ∈ W} sgn(w) e^{w(μ + ρ) - ρ}`. The string index is the first wall of the shifted
dominant chamber met by `ρ + ψ(x)`: some simple coroot height of `ψ(x)` reaches `-1` at the first
wall hit of `TauCeti.PLPath.wallHit`, and root operators along that wall do not change the path
before it.

For the crystal `B(λ)` of Lakshmibai–Seshadri paths of a dominant shape `λ`, the straight path
is the only highest element, so `Δ · char B(λ) = J(e^λ)`
(`TauCeti.LSPath.weylDenominator_mul_formalCharacter_crystal`,
`TauCeti.LSPath.weylDenominator_mul_finsum_single_eq_dotAlternatization`). The exponents
`w(λ + ρ) - ρ` lie in the weight lattice even when `ρ` does not, as for `PGL₂`. This is
Littelmann's form `∑_w sgn(w) e^{wρ} · char B(λ) = ∑_w sgn(w) e^{w(λ + ρ)}` divided by `e^ρ`.

## References

* P. Littelmann, *Paths and root operators in representation theory*, Ann. of Math. 142 (1995),
  499--525, Theorem 9.1.
-/

public section

open AddMonoidAlgebra Module RootPairing TauCeti.PLPath

namespace TauCeti.NormalCrystal

variable {ι X Y B 𝕜 V : Type*} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y} {b : P.Base} {c : NormalCrystal P b B}
  [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup V] [Module 𝕜 V]
  {f : X →+ V} {F : b.support → Dual 𝕜 V} {ψ : B → PLPath 𝕜 V}

/-- A simple root whose height is `-1` at the point `p`, if any. -/
private noncomputable def wallIndex (F : b.support → Dual 𝕜 V) (p : V) : Option b.support :=
  if h : ∃ i, F i p = -1 then some h.choose else none

omit [IsStrictOrderedRing 𝕜] in
private theorem apply_eq_neg_one_of_wallIndex_eq_some {p : V} {i : b.support}
    (h : wallIndex F p = some i) : F i p = -1 := by
  rw [wallIndex] at h
  split_ifs at h with hp
  rw [← Option.some_inj.mp h]
  exact hp.choose_spec

/-- The string index of a path realization: the first wall met by the shifted path. -/
private noncomputable def pathStringIndex (F : b.support → Dual 𝕜 V) (ψ : B → PLPath 𝕜 V)
    (x : B) : Option b.support :=
  (wallHit F (ψ x)).bind (wallIndex F)

private theorem exists_of_pathStringIndex_eq_some {x : B} {i : b.support}
    (h : pathStringIndex F ψ x = some i) : ∃ p, wallHit F (ψ x) = some p ∧ F i p = -1 := by
  obtain ⟨p, hp, hi⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨p, hp, apply_eq_neg_one_of_wallIndex_eq_some hi⟩

private theorem pathStringIndex_eq_of_wallHit_eq {x y : B}
    (h : wallHit F (ψ y) = wallHit F (ψ x)) :
    pathStringIndex F ψ y = pathStringIndex F ψ x := by
  rw [pathStringIndex, pathStringIndex, h]

/-- In a path realization, raising is defined exactly when the height of the path reaches `-1`. -/
private theorem e_ne_none_iff_minHeight_le_neg_one
    (he : ∀ i x, raise (F i) (f (P.root i)) (ψ x) = (c.e i x).map ψ) {x : B} {i : b.support} :
    c.e i x ≠ none ↔ (ψ x).minHeight (F i) ≤ -1 := by
  rw [ne_eq, ← Option.map_eq_none_iff (f := ψ), ← he, raise_eq_none_iff, not_lt]

/-- The first wall met by the shifted path is a string index for a path realization. -/
private theorem isStringIndex_pathStringIndex (hF : ∀ i, F i (f (P.root i)) = 2)
    (he : ∀ i x, raise (F i) (f (P.root i)) (ψ x) = (c.e i x).map ψ)
    (hf : ∀ i x, lower (F i) (f (P.root i)) (ψ x) = (c.f i x).map ψ) :
    c.IsStringIndex (pathStringIndex F ψ) where
  exists_eq_some_of_e_ne_none x := by
    rintro ⟨i, hi⟩
    have hmin := (e_ne_none_iff_minHeight_le_neg_one he).mp hi
    obtain ⟨p, hp⟩ : ∃ p, wallHit F (ψ x) = some p := by
      refine Option.ne_none_iff_exists'.mp fun h ↦ ?_
      have := wallHit_eq_none_iff.mp h i
      linarith
    obtain ⟨j, hj⟩ := exists_apply_eq_neg_one_of_wallHit_eq_some hp
    have hex : ∃ i, F i p = -1 := ⟨j, hj⟩
    have hidx : pathStringIndex F ψ x = some hex.choose := by
      simp only [pathStringIndex, hp, Option.bind_some, wallIndex, hex, ↓reduceDIte]
    refine ⟨_, hidx, (e_ne_none_iff_minHeight_le_neg_one he).mpr ?_⟩
    have hle := minHeight_le_apply_of_wallHit_eq_some hp hex.choose
    rwa [hex.choose_spec] at hle
  eq_of_f_eq_some {x y i} hx hxy := by
    obtain ⟨p, hp, hi⟩ := exists_of_pathStringIndex_eq_some hx
    rw [← hx]
    refine pathStringIndex_eq_of_wallHit_eq ?_
    rw [hp]
    exact wallHit_eq_of_lower_eq_some hp hi (by rw [hf, hxy, Option.map_some])
  eq_of_e_eq_some {x y i} hx hxy hy := by
    obtain ⟨p, hp, hi⟩ := exists_of_pathStringIndex_eq_some hx
    have hraise : raise (F i) (f (P.root i)) (ψ x) = some (ψ y) := by rw [he, hxy, Option.map_some]
    have hy' := (e_ne_none_iff_minHeight_le_neg_one he).mp hy
    rw [minHeight_of_raise_eq_some (hF i) hraise] at hy'
    rw [← hx]
    refine pathStringIndex_eq_of_wallHit_eq ?_
    rw [hp]
    exact wallHit_eq_of_raise_eq_some hp hi (by linarith) hraise

variable [Finite ι] [P.IsReduced] [Fintype P.weylGroup] [Fintype B]

open Finset in
/-- **Littelmann's character formula for path crystals.** If a finite normal crystal is realized
by piecewise-linear paths, so that its raising and lowering operators are Littelmann's root
operators for height forms `F i` with `F i (αᵢ) = 2`, then the Weyl denominator times its
character is the sum of the dot alternatizations of the weights of its highest elements:

`Δ · char B = ∑_{x highest} J(e^{wt x})`.

Compatible realizations, `F i (f x) = ⟨x, αᵢ^∨⟩`, satisfy `F i (αᵢ) = 2` by
`TauCeti.PLPath.apply_root_eq_two`. -/
theorem weylDenominator_mul_formalCharacter_of_raise_of_lower (hF : ∀ i, F i (f (P.root i)) = 2)
    (he : ∀ i x, raise (F i) (f (P.root i)) (ψ x) = (c.e i x).map ψ)
    (hf : ∀ i x, lower (F i) (f (P.root i)) (ψ x) = (c.f i x).map ψ) :
    weylDenominator P b * c.formalCharacter =
      ∑ x ∈ univ.filter (fun x ↦ ∀ i, c.e i x = none),
        dotAlternatization P b (single (c.wt x) 1) :=
  c.weylDenominator_mul_formalCharacter_of_isStringIndex
    (isStringIndex_pathStringIndex hF he hf)

end TauCeti.NormalCrystal

namespace TauCeti.LSPath

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y} {b : P.Base} [Finite ι] [P.IsReduced] [Fintype P.weylGroup] {lam : X}
  (hlam : lam ∈ dominantChamber P b)

include hlam

/-- **Littelmann's character formula** (Littelmann 1995, Theorem 9.1): the Weyl denominator times
the character of the crystal `B(λ)` of Lakshmibai–Seshadri paths of dominant shape `λ` is the dot
alternatization of `e^λ`, `Δ · char B(λ) = J(e^λ)`. -/
theorem weylDenominator_mul_formalCharacter_crystal [Fintype (LSPath P b lam)] :
    weylDenominator P b * (crystal hlam).formalCharacter =
      dotAlternatization P b (AddMonoidAlgebra.single lam 1) := by
  classical
  have hF : ∀ (i : b.support) (x : X), Dual.baseChange ℚ (P.coroot' i)
      ((TensorProduct.mk ℤ ℚ X 1).toAddMonoidHom x) = (P.coroot' i x : ℚ) :=
    fun i ↦ Dual.baseChange_apply_toAddMonoidHom_mk_one (P.coroot' i)
  rw [(crystal hlam).weylDenominator_mul_formalCharacter_of_raise_of_lower (apply_root_eq_two hF)
    (ψ := (·.toPLPath ℚ (TensorProduct.mk ℤ ℚ X 1).toAddMonoidHom))
    (fun i π ↦ raise_toPLPath hlam _ i _ (hF i) π) (fun i π ↦ lower_toPLPath hlam _ i _ (hF i) π)]
  have hfilter : Finset.univ.filter (fun π ↦ ∀ i, (crystal hlam).e i π = none) =
      {straight lam} := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact forall_crystal_e_eq_none_iff hlam π
  rw [hfilter, Finset.sum_singleton, crystal_wt, weight_straight]

omit [Fintype P.weylGroup] in
/-- The sum of `e^{wt π}` over the Lakshmibai–Seshadri paths `π` of dominant shape `λ` is the
formal character of the crystal `B(λ)`. -/
theorem finsum_single_weight_eq_formalCharacter_crystal [Fintype (LSPath P b lam)] :
    ∑ᶠ π : LSPath P b lam, AddMonoidAlgebra.single π.weight (1 : ℤ) =
      (crystal hlam).formalCharacter := by
  simp only [finsum_eq_sum_of_fintype, NormalCrystal.formalCharacter_def, crystal_wt]

/-- **Littelmann's character formula on lattice weights**: summing `e^{wt π}` over the
Lakshmibai–Seshadri paths `π` of dominant shape `λ`, `Δ · ∑_π e^{wt π} = J(e^λ)`. -/
theorem weylDenominator_mul_finsum_single_eq_dotAlternatization :
    weylDenominator P b * ∑ᶠ π : LSPath P b lam, AddMonoidAlgebra.single π.weight (1 : ℤ) =
      dotAlternatization P b (AddMonoidAlgebra.single lam 1) := by
  have := finite hlam
  have := Fintype.ofFinite (LSPath P b lam)
  rw [finsum_single_weight_eq_formalCharacter_crystal hlam,
    weylDenominator_mul_formalCharacter_crystal hlam]

end TauCeti.LSPath
